module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Probability.Concentration.MatrixBernstein.Classic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Rank-One Quadratic Discrepancy, Subspace Reduction, and Rademacher Tail Bounds

Core structural ingredients for Oliveira's rank-aware (`min n d`) concentration inequality:

1. **Empirical quadratic discrepancy and sub-exponential layer-cake integration**:
   `ProbabilityTheory.empiricalQuadDiscrepancy` and
   `ProbabilityTheory.integral_le_of_measureReal_gt_le_exp`.
2. **Isometric `min (2 * n) d` subspace reduction and Rademacher rank-one difference tail**:
   `ProbabilityTheory.rademacher_rankOne_diff_tail`.
3. **Outer-product mean operators, measurable unit-ball witnesses, and directional Chebyshev**:
   `ProbabilityTheory.rankOneOuterMatrix`, `ProbabilityTheory.rankOneOuterMean`,
   `ProbabilityTheory.empiricalQuadDiscrepancy_pi_eq_norm`,
   `ProbabilityTheory.exists_measurable_unitBall_witness`, and
   `ProbabilityTheory.rankOne_cheb_fixed_dir`.

## Main declarations

* `ProbabilityTheory.empiricalQuadDiscrepancy`, `ProbabilityTheory.empiricalQuadDiscrepancy_def`
* `ProbabilityTheory.empiricalQuadDiscrepancy_nonneg`
* `ProbabilityTheory.abs_empirical_quadForm_sub_le_empiricalQuadDiscrepancy`
* `ProbabilityTheory.integral_le_of_measureReal_gt_le_exp`
* `ProbabilityTheory.rademacher_rankOne_diff_tail`
* `ProbabilityTheory.rankOneOuterMatrix`, `ProbabilityTheory.rankOneOuterMean`
* `ProbabilityTheory.empiricalQuadDiscrepancy_pi_eq_norm`
* `ProbabilityTheory.exists_measurable_unitBall_witness`, `ProbabilityTheory.rankOne_cheb_fixed_dir`

## References

* Tomas Vaškevičius, Nikita Zhivotovskiy, *Suboptimality of Constrained Least Squares and
  Improvements via Non-Linear Predictors*, arXiv:2009.09304 (2020) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section

open Filter Finset MeasureTheory Real Set Topology
open scoped BigOperators ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator NNReal
  ProbabilityTheory RealInnerProductSpace

namespace ProbabilityTheory

section DiscrepancyAndLayerCake

/-- Worst-case empirical-to-population quadratic-form discrepancy over the Euclidean closed unit
ball for a tuple of random vectors `W : Fin n → Ω → EuclideanSpace ℝ (Fin d)`. -/
def empiricalQuadDiscrepancy {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (W : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (μ : Measure Ω) (ω : Ω) : ℝ :=
  sSup ((fun v : EuclideanSpace ℝ (Fin d) ↦
    |(n : ℝ)⁻¹ * ∑ i : Fin n, ⟪W i ω, v⟫ ^ 2 -
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω', ⟪W i ω', v⟫ ^ 2 ∂μ|) '' Metric.closedBall 0 1)

/-- Definitional unfolding of `empiricalQuadDiscrepancy`. -/
theorem empiricalQuadDiscrepancy_def {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (W : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (μ : Measure Ω) (ω : Ω) :
    empiricalQuadDiscrepancy W μ ω =
      sSup ((fun v : EuclideanSpace ℝ (Fin d) ↦
        |(n : ℝ)⁻¹ * ∑ i : Fin n, ⟪W i ω, v⟫ ^ 2 -
          (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω', ⟪W i ω', v⟫ ^ 2 ∂μ|) '' Metric.closedBall 0 1) := (rfl)

/-- Rank-one outer-product matrix `u uᵀ` for `u : EuclideanSpace ℝ (Fin d)`. -/
@[expose]
def rankOneOuterMatrix {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.vecMulVec u.ofLp u.ofLp

/-- Entrywise formula for `rankOneOuterMatrix u`. -/
@[simp]
lemma rankOneOuterMatrix_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (j k : Fin d) :
    rankOneOuterMatrix u j k = u.ofLp j * u.ofLp k := rfl

/-- `rankOneOuterMatrix u` is symmetric. -/
lemma isSymm_rankOneOuterMatrix {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    (rankOneOuterMatrix u).IsSymm := by
  ext j k; simp [rankOneOuterMatrix, Matrix.transpose_apply, Matrix.vecMulVec_apply, mul_comm]

/-- `rankOneOuterMatrix` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
lemma continuous_rankOneOuterMatrix {d : ℕ} :
    Continuous (rankOneOuterMatrix : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) := by
  refine continuous_matrix fun j k ↦ ?_
  change Continuous fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp j * u.ofLp k; fun_prop

/-- Action of `(rankOneOuterMatrix u).toEuclideanLin` on `v`. -/
lemma toEuclideanLin_rankOneOuterMatrix_apply {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    (rankOneOuterMatrix u).toEuclideanLin v = ⟪u, v⟫ • u := by
  ext j
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, rankOneOuterMatrix_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Quadratic form of `rankOneOuterMatrix u` equals `⟪u, v⟫ ^ 2`. -/
lemma inner_toEuclideanLin_rankOneOuterMatrix {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, (rankOneOuterMatrix u).toEuclideanLin v⟫ = ⟪u, v⟫ ^ 2 := by
  rw [toEuclideanLin_rankOneOuterMatrix_apply, real_inner_smul_right, real_inner_comm v u, sq]

/-- `ℓ²` operator norm bound `‖rankOneOuterMatrix u‖ ≤ ‖u‖ ^ 2`. -/
lemma norm_rankOneOuterMatrix_le {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    ‖rankOneOuterMatrix u‖ ≤ ‖u‖ ^ 2 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg ‖u‖) fun v ↦ ?_
  change ‖(rankOneOuterMatrix u).toEuclideanLin v‖ ≤ ‖u‖ ^ 2 * ‖v‖
  rw [toEuclideanLin_rankOneOuterMatrix_apply, norm_smul, Real.norm_eq_abs]
  calc |⟪u, v⟫| * ‖u‖ ≤ (‖u‖ * ‖v‖) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm u v) (norm_nonneg u)
    _ = ‖u‖ ^ 2 * ‖v‖ := by ring

/-- Quadratic form bound `|⟪v, A.toEuclideanLin v⟫| ≤ ‖A‖ * ‖v‖ ^ 2`. -/
lemma abs_inner_toEuclideanLin_le_norm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    |⟪v, A.toEuclideanLin v⟫| ≤ ‖A‖ * ‖v‖ ^ 2 := by
  have h2 := (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm v
  rw [Matrix.l2_opNorm_toEuclideanCLM] at h2
  change ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ at h2
  calc |⟪v, A.toEuclideanLin v⟫|
      ≤ ‖v‖ * (‖A‖ * ‖v‖) :=
        (abs_real_inner_le_norm v _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg v))
    _ = ‖A‖ * ‖v‖ ^ 2 := by ring

/-- Spectral characterization of `‖A‖` for symmetric `A` over `Metric.closedBall 0 1`. -/
lemma sSup_abs_inner_closedBall_eq_norm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) :
    sSup ((fun v : EuclideanSpace ℝ (Fin d) ↦ |⟪v, A.toEuclideanLin v⟫|) ''
      Metric.closedBall 0 1) = ‖A‖ := by
  have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.closedBall 0 1 := by simp
  have hub : ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
      |⟪v, A.toEuclideanLin v⟫| ≤ ‖A‖ := fun v hv ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hv
    exact (abs_inner_toEuclideanLin_le_norm A v).trans
      ((mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg v) hv) (norm_nonneg A)).trans_eq
        (mul_one _))
  have hbdd : BddAbove ((fun v : EuclideanSpace ℝ (Fin d) ↦ |⟪v, A.toEuclideanLin v⟫|) ''
      Metric.closedBall 0 1) := ⟨‖A‖, by rintro _ ⟨v, hv, rfl⟩; exact hub v hv⟩
  refine le_antisymm (csSup_le ⟨0, ⟨0, h0_mem, by simp⟩⟩
      (by rintro _ ⟨v, hv, rfl⟩; exact hub v hv)) ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Subsingleton.elim A 0, norm_zero]
    exact le_csSup_of_le hbdd ⟨0, h0_mem, by simp⟩ le_rfl
  · have _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
    rw [hH.l2_opNorm_eq_norm_eigenvalues, pi_norm_le_iff_of_nonneg
      (le_csSup_of_le hbdd ⟨0, h0_mem, by simp⟩ le_rfl)]
    intro j
    let e := hH.eigenvectorBasis j
    have he_ball : e ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, hH.eigenvectorBasis.orthonormal.1 j]
    have he_quad : |⟪e, A.toEuclideanLin e⟫| = ‖hH.eigenvalues j‖ := by
      rw [hH.toEuclideanLin_eigenvectorBasis, RCLike.ofReal_real_eq_id, id_eq,
        real_inner_smul_right, real_inner_self_eq_norm_sq,
        hH.eigenvectorBasis.orthonormal.1 j, one_pow, mul_one, Real.norm_eq_abs]
    exact he_quad ▸ le_csSup hbdd ⟨e, he_ball, rfl⟩

/-- Operator norm bound for symmetric `A` from quadratic form bounds. -/
lemma norm_symm_le_of_abs_inner_le {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : EuclideanSpace ℝ (Fin d), |⟪v, A.toEuclideanLin v⟫| ≤ C * ‖v‖ ^ 2) :
    ‖A‖ ≤ C := by
  rw [← sSup_abs_inner_closedBall_eq_norm hA]
  refine csSup_le ⟨0, ⟨0, by simp, by simp⟩⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hv
  exact (h v).trans ((mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg v) hv) hC).trans_eq
    (mul_one C))

/-- `empiricalQuadDiscrepancy` is always nonnegative. -/
theorem empiricalQuadDiscrepancy_nonneg {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (W : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (μ : Measure Ω) (ω : Ω) :
    0 ≤ empiricalQuadDiscrepancy W μ ω := by
  rw [empiricalQuadDiscrepancy_def]
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦
    |(n : ℝ)⁻¹ * ∑ i : Fin n, ⟪W i ω, v⟫ ^ 2 -
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω', ⟪W i ω', v⟫ ^ 2 ∂μ|
  change 0 ≤ sSup (f '' Metric.closedBall 0 1)
  by_cases hbdd : BddAbove (f '' Metric.closedBall 0 1)
  · exact le_csSup_of_le hbdd ⟨0, by simp, by simp [f]⟩ le_rfl
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Whenever the population second moments along `W` are bounded by `C * ‖v‖ ^ 2` (`0 ≤ C`), every
directional quadratic deviation is bounded by `empiricalQuadDiscrepancy W μ ω * ‖v‖ ^ 2`. -/
theorem abs_empirical_quadForm_sub_le_empiricalQuadDiscrepancy {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} (W : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (μ : Measure Ω)
    {C : ℝ} (hC : 0 ≤ C)
    (hpop : ∀ v : EuclideanSpace ℝ (Fin d),
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω', ⟪W i ω', v⟫ ^ 2 ∂μ ≤ C * ‖v‖ ^ 2)
    (ω : Ω) (v : EuclideanSpace ℝ (Fin d)) :
    |(n : ℝ)⁻¹ * ∑ i : Fin n, ⟪W i ω, v⟫ ^ 2 -
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω', ⟪W i ω', v⟫ ^ 2 ∂μ| ≤
      empiricalQuadDiscrepancy W μ ω * ‖v‖ ^ 2 := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦
    |(n : ℝ)⁻¹ * ∑ i : Fin n, ⟪W i ω, u⟫ ^ 2 -
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω', ⟪W i ω', u⟫ ^ 2 ∂μ|
  have hbdd : BddAbove (g '' Metric.closedBall 0 1) := by
    refine ⟨(n : ℝ)⁻¹ * (∑ i : Fin n, ‖W i ω‖ ^ 2) + C, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    have hemp_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪W i ω, u⟫ ^ 2 :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hemp_le : (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪W i ω, u⟫ ^ 2 ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, ‖W i ω‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
        (inv_nonneg.mpr (Nat.cast_nonneg n))
      have hcs := (abs_real_inner_le_norm (W i ω) u).trans
        (mul_le_of_le_one_right (norm_nonneg _) hu)
      simpa only [sq_abs] using sq_le_sq.mpr (hcs.trans_eq (abs_of_nonneg (norm_nonneg _)).symm)
    have hpop_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω', ⟪W i ω', u⟫ ^ 2 ∂μ :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    have hpop_le := (hpop u).trans (mul_le_of_le_one_right hC (pow_le_one₀ (norm_nonneg u) hu))
    dsimp only [g]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  rcases eq_or_ne ‖v‖ 0 with hv0 | hv_ne
  · rw [norm_eq_zero.mp hv0]; simp
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv_ne)
    let u : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
    have hu_mem : u ∈ Metric.closedBall 0 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos hv_pos, inv_mul_cancel₀ hv_ne]
    have hscale : g v = g u * ‖v‖ ^ 2 := by
      dsimp only [g, u]
      have h1 : ∀ x : EuclideanSpace ℝ (Fin d), ⟪x, ‖v‖⁻¹ • v⟫ ^ 2 = (‖v‖ ^ 2)⁻¹ * ⟪x, v⟫ ^ 2 :=
        fun x ↦ by rw [real_inner_smul_right]; ring
      have hs1 : ∑ i : Fin n, ⟪W i ω, ‖v‖⁻¹ • v⟫ ^ 2 = (‖v‖ ^ 2)⁻¹ * ∑ i : Fin n, ⟪W i ω, v⟫ ^ 2 :=
        by simp_rw [h1, ← Finset.mul_sum]
      have hs2 : ∑ i : Fin n, (∫ ω', ⟪W i ω', ‖v‖⁻¹ • v⟫ ^ 2 ∂μ) =
          (‖v‖ ^ 2)⁻¹ * ∑ i : Fin n, ∫ ω', ⟪W i ω', v⟫ ^ 2 ∂μ := by
        simp_rw [h1, integral_const_mul, ← Finset.mul_sum]
      rw [hs1, hs2]
      have h2 : (n : ℝ)⁻¹ * ((‖v‖ ^ 2)⁻¹ * ∑ i : Fin n, ⟪W i ω, v⟫ ^ 2) -
          (n : ℝ)⁻¹ * ((‖v‖ ^ 2)⁻¹ * ∑ i : Fin n, ∫ ω', ⟪W i ω', v⟫ ^ 2 ∂μ) =
          (‖v‖ ^ 2)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪W i ω, v⟫ ^ 2 -
            (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω', ⟪W i ω', v⟫ ^ 2 ∂μ) := by ring
      have hv2_ne : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 hv_ne
      calc |(n : ℝ)⁻¹ * ∑ i : Fin n, ⟪W i ω, v⟫ ^ 2 -
              (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω', ⟪W i ω', v⟫ ^ 2 ∂μ|
          = (‖v‖ ^ 2)⁻¹ * |(n : ℝ)⁻¹ * ∑ i : Fin n, ⟪W i ω, v⟫ ^ 2 -
              (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω', ⟪W i ω', v⟫ ^ 2 ∂μ| * ‖v‖ ^ 2 := by
            field_simp [hv2_ne]
        _ = |(n : ℝ)⁻¹ * ((‖v‖ ^ 2)⁻¹ * ∑ i : Fin n, ⟪W i ω, v⟫ ^ 2) -
              (n : ℝ)⁻¹ * ((‖v‖ ^ 2)⁻¹ * ∑ i : Fin n, ∫ ω', ⟪W i ω', v⟫ ^ 2 ∂μ)| * ‖v‖ ^ 2 := by
            rw [h2, abs_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hv_pos))]
    change g v ≤ sSup (g '' Metric.closedBall 0 1) * ‖v‖ ^ 2
    rw [hscale]
    exact mul_le_mul_of_nonneg_right (le_csSup hbdd ⟨u, hu_mem, rfl⟩) (sq_nonneg _)

/-- **Sub-exponential layer-cake tail integration**: if a nonnegative `μ`-integrable random
variable `Z` satisfies `μ.real {ω | A * (B + Real.log (1 / δ)) < Z ω} ≤ δ` for all `δ ∈ (0, 1]`
with `0 ≤ A` and `0 ≤ B`, then `∫ ω, Z ω ∂μ ≤ A * (B + 1)`. -/
theorem integral_le_of_measureReal_gt_le_exp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ}
    (hZ_int : Integrable Z μ) (hZ_nn : 0 ≤ᵐ[μ] Z)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (htail : ∀ δ ∈ Set.Ioc (0 : ℝ) 1, μ.real {ω | A * (B + Real.log (1 / δ)) < Z ω} ≤ δ) :
    ∫ ω, Z ω ∂μ ≤ A * (B + 1) := by
  rcases hA.eq_or_lt with rfl | hA_pos
  · simp only [zero_mul] at htail ⊢
    have hmeas0 : μ.real {ω | 0 < Z ω} ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
        fun k ↦ htail _ ⟨by positivity, div_le_one_of_le₀
          (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)⟩
    have hnull : μ {ω | 0 < Z ω} = 0 :=
      (measureReal_eq_zero_iff (h := measure_ne_top μ _)).mp
        (le_antisymm hmeas0 measureReal_nonneg)
    have hle0 : ∀ᵐ ω ∂μ, Z ω ≤ 0 := by rw [ae_iff]; simpa only [not_le] using hnull
    have hae0 : Z =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hZ_nn, hle0] with ω hnn hnp using le_antisymm hnp hnn
    rw [integral_congr_ae hae0]; simp
  · rw [hZ_int.integral_eq_integral_meas_lt hZ_nn]
    let u₀ : ℝ := A * B
    have hu₀ : 0 ≤ u₀ := mul_nonneg hA_pos.le hB
    let g : ℝ → ℝ := fun u ↦ if u ≤ u₀ then 1 else Real.exp (-(u - u₀) / A)
    have hg_le : ∀ u > (0 : ℝ), μ.real {ω | u < Z ω} ≤ g u := fun u _ ↦ by
      dsimp only [g]; split_ifs with hu
      · exact measureReal_le_one
      · push Not at hu
        let δ : ℝ := Real.exp (-(u - u₀) / A)
        have hneg : -(u - u₀) / A < 0 := div_neg_of_neg_of_pos (by linarith) hA_pos
        have harg : A * (B + Real.log (1 / δ)) = u := by
          dsimp only [δ, u₀]; rw [one_div, Real.log_inv, Real.log_exp]
          field_simp [hA_pos.ne']; ring
        simpa only [harg] using htail δ ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr hneg.le⟩
    have hg_Ioc : IntegrableOn g (Set.Ioc 0 u₀) volume :=
      IntegrableOn.congr_fun (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (fun u hu ↦ (ite_eq_left_iff.mpr fun h ↦ absurd hu.2 h).symm) measurableSet_Ioc
    have hexp_Ioi : IntegrableOn (fun u ↦ Real.exp (-(u - u₀) / A)) (Set.Ioi u₀) volume ∧
        ∫ u in Set.Ioi u₀, Real.exp (-(u - u₀) / A) = A := by
      have heq : (fun u : ℝ ↦ Real.exp (-(u - u₀) / A)) =
          fun u ↦ Real.exp (u₀ / A) * Real.exp (-A⁻¹ * u) := by
        ext u; rw [← Real.exp_add]; congr 1; field_simp [hA_pos.ne']; ring
      rw [heq]
      refine ⟨(integrableOn_exp_mul_Ioi (neg_neg_of_pos (inv_pos.mpr hA_pos)) u₀).const_mul _, ?_⟩
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos (inv_pos.mpr hA_pos)) u₀]
      have hsum : u₀ / A + (-A⁻¹ * u₀) = 0 := by field_simp [hA_pos.ne']; ring
      calc Real.exp (u₀ / A) * (-Real.exp (-A⁻¹ * u₀) / -A⁻¹)
          = A * (Real.exp (u₀ / A) * Real.exp (-A⁻¹ * u₀)) := by field_simp [hA_pos.ne']
        _ = A * Real.exp 0 := by rw [← Real.exp_add, hsum]
        _ = A := by simp
    have hg_Ioi_u₀ : IntegrableOn g (Set.Ioi u₀) volume :=
      hexp_Ioi.1.congr_fun (fun u (hu : u₀ < u) ↦ (ite_eq_right_iff.mpr fun h ↦
        absurd h (not_le.mpr hu)).symm) measurableSet_Ioi
    have hg_Ioi : IntegrableOn g (Set.Ioi 0) volume := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi hu₀]; exact hg_Ioc.union hg_Ioi_u₀
    have hf_meas : AEStronglyMeasurable (fun u ↦ μ.real {ω | u < Z ω})
        (volume.restrict (Set.Ioi 0)) :=
      (Antitone.measurable fun _ _ hst ↦
        measureReal_mono fun _ h ↦ lt_of_le_of_lt hst h).aestronglyMeasurable
    have hf_int : IntegrableOn (fun u ↦ μ.real {ω | u < Z ω}) (Set.Ioi 0) volume :=
      hg_Ioi.mono' hf_meas (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact hg_le u hu)
    calc ∫ u in Set.Ioi (0 : ℝ), μ.real {ω | u < Z ω}
        ≤ ∫ u in Set.Ioi (0 : ℝ), g u :=
          setIntegral_mono_on hf_int hg_Ioi measurableSet_Ioi fun u hu ↦ hg_le u hu
      _ = (∫ u in Set.Ioc 0 u₀, g u) + ∫ u in Set.Ioi u₀, g u := by
          rw [← Set.Ioc_union_Ioi_eq_Ioi hu₀,
            setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hg_Ioc hg_Ioi_u₀]
      _ = u₀ + A := by
          rw [setIntegral_congr_fun measurableSet_Ioc
              (fun u hu ↦ ite_eq_left_iff.mpr fun h ↦ absurd hu.2 h),
            setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hu₀, smul_eq_mul, mul_one,
            setIntegral_congr_fun measurableSet_Ioi
              (fun u (hu : u₀ < u) ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hu)),
            hexp_Ioi.2]
      _ = A * (B + 1) := by dsimp only [u₀]; ring

end DiscrepancyAndLayerCake

/-! ### 2. Subspace Isometric Reduction and Rademacher Conditional Matrix Bernstein -/

section SubspaceAndRademacher

private lemma exists_span_isometric_reduction {k d : ℕ}
    (z : Fin k → EuclideanSpace ℝ (Fin d)) :
    ∃ (r : ℕ) (_ : r ≤ min k d)
      (y : Fin k → EuclideanSpace ℝ (Fin r))
      (J : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin r))
      (K : EuclideanSpace ℝ (Fin r) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)),
      (∀ v : EuclideanSpace ℝ (Fin d), ‖J v‖ ≤ ‖v‖) ∧
      (∀ j : Fin k, ‖y j‖ = ‖z j‖) ∧
      (∀ j : Fin k, ∀ v : EuclideanSpace ℝ (Fin d), ⟪z j, v⟫ = ⟪y j, J v⟫) ∧
      (∀ j : Fin k, ∀ u : EuclideanSpace ℝ (Fin r), ⟪y j, u⟫ = ⟪z j, K u⟫) := by
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ ((Finset.univ.image z : Finset (EuclideanSpace ℝ (Fin d))) :
      Set (EuclideanSpace ℝ (Fin d)))
  let r : ℕ := Module.finrank ℝ U
  have hr_le_k : r ≤ k := (finrank_span_finset_le_card _).trans
    (Finset.card_image_le.trans_eq (Finset.card_fin k))
  have hr_le_d : r ≤ d := (U.finrank_le).trans_eq (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d))
  let bU : OrthonormalBasis (Fin r) ℝ U := stdOrthonormalBasis ℝ U
  let P_U : EuclideanSpace ℝ (Fin d) →L[ℝ] U := U.orthogonalProjectionOnto
  let J : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    bU.repr.toLinearIsometry.toContinuousLinearMap.comp P_U
  let K : EuclideanSpace ℝ (Fin r) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    U.subtypeₗᵢ.comp bU.repr.symm.toLinearIsometry
  have hz_mem : ∀ j : Fin k, z j ∈ U := fun j ↦
    Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem z (Finset.mem_univ j)))
  let y : Fin k → EuclideanSpace ℝ (Fin r) := fun j ↦ bU.repr ⟨z j, hz_mem j⟩
  refine ⟨r, le_min hr_le_k hr_le_d, y, J, K, fun v ↦ ?_, fun j ↦ ?_, fun j v ↦ ?_, fun j u ↦ ?_⟩
  · dsimp only [J, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
    rw [LinearIsometry.norm_map]
    exact U.norm_orthogonalProjectionOnto_apply_le v
  · dsimp only [y]
    exact bU.repr.norm_map ⟨z j, hz_mem j⟩
  · dsimp only [J, y, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry]
    rw [bU.repr.inner_map_map]
    exact (U.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨z j, hz_mem j⟩ v).symm
  · dsimp only [K, y, LinearIsometry.comp_apply, Submodule.coe_subtypeₗᵢ,
      LinearIsometryEquiv.coe_toLinearIsometry]
    change ⟪bU.repr ⟨z j, hz_mem j⟩, u⟫ = ⟪(⟨z j, hz_mem j⟩ : U), bU.repr.symm u⟫
    rw [← bU.repr.inner_map_map, bU.repr.apply_symm_apply]

private lemma norm_rankOneOuterMatrix_sub_le {r : ℕ} (a b : EuclideanSpace ℝ (Fin r))
    {M : ℝ} (_hM : 0 ≤ M) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) :
    ‖rankOneOuterMatrix a - rankOneOuterMatrix b‖ ≤ M ^ 2 := by
  refine norm_symm_le_of_abs_inner_le
    ((isSymm_rankOneOuterMatrix a).sub (isSymm_rankOneOuterMatrix b)) (sq_nonneg M) fun u ↦ ?_
  rw [map_sub, LinearMap.sub_apply, inner_sub_right,
    inner_toEuclideanLin_rankOneOuterMatrix, inner_toEuclideanLin_rankOneOuterMatrix]
  have ha_le : ⟪a, u⟫ ^ 2 ≤ M ^ 2 * ‖u‖ ^ 2 := by
    have h1 : |⟪a, u⟫| ≤ M * ‖u‖ :=
      (abs_real_inner_le_norm a u).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg u))
    calc ⟪a, u⟫ ^ 2 = |⟪a, u⟫| ^ 2 := (sq_abs _).symm
      _ ≤ (M * ‖u‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = M ^ 2 * ‖u‖ ^ 2 := mul_pow _ _ 2
  have hb_le : ⟪b, u⟫ ^ 2 ≤ M ^ 2 * ‖u‖ ^ 2 := by
    have h1 : |⟪b, u⟫| ≤ M * ‖u‖ :=
      (abs_real_inner_le_norm b u).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg u))
    calc ⟪b, u⟫ ^ 2 = |⟪b, u⟫| ^ 2 := (sq_abs _).symm
      _ ≤ (M * ‖u‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = M ^ 2 * ‖u‖ ^ 2 := mul_pow _ _ 2
  exact abs_le.mpr ⟨by linarith [sq_nonneg ⟪a, u⟫], by linarith [sq_nonneg ⟪b, u⟫]⟩

private lemma dotProduct_rankOneOuterMatrix_sub_sq_le {r : ℕ} (a b : EuclideanSpace ℝ (Fin r))
    {M : ℝ} (_hM : 0 ≤ M) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (u : Fin r → ℝ) :
    let w : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 u
    star u ⬝ᵥ (((rankOneOuterMatrix a - rankOneOuterMatrix b) ^ 2) *ᵥ u) ≤
      2 * M ^ 2 * (⟪a, w⟫ ^ 2 + ⟪b, w⟫ ^ 2) := by
  intro w
  let A : Matrix (Fin r) (Fin r) ℝ := rankOneOuterMatrix a - rankOneOuterMatrix b
  have hA_symm : A.IsSymm := (isSymm_rankOneOuterMatrix a).sub (isSymm_rankOneOuterMatrix b)
  have hdot : star u ⬝ᵥ ((A ^ 2) *ᵥ u) = ‖A.toEuclideanLin w‖ ^ 2 := by
    have h1 : star u ⬝ᵥ ((A ^ 2) *ᵥ u) = (A *ᵥ u) ⬝ᵥ (A *ᵥ u) := by
      rw [sq, ← Matrix.mulVec_mulVec, star_trivial, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hA_symm.eq]
    rw [h1, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.toLpLin_apply, w, Real.norm_eq_abs, sq]
  rw [hdot]
  have hlin : A.toEuclideanLin w = ⟪a, w⟫ • a - ⟪b, w⟫ • b := by
    dsimp only [A]
    rw [map_sub, LinearMap.sub_apply, toEuclideanLin_rankOneOuterMatrix_apply,
      toEuclideanLin_rankOneOuterMatrix_apply]
  have htri : ‖⟪a, w⟫ • a - ⟪b, w⟫ • b‖ ≤ |⟪a, w⟫| * ‖a‖ + |⟪b, w⟫| * ‖b‖ :=
    (norm_sub_le _ _).trans_eq (by simp [norm_smul, Real.norm_eq_abs])
  have ha2 : ‖a‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg a) ha 2
  have hb2 : ‖b‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg b) hb 2
  rw [hlin]
  calc ‖⟪a, w⟫ • a - ⟪b, w⟫ • b‖ ^ 2
      ≤ (|⟪a, w⟫| * ‖a‖ + |⟪b, w⟫| * ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ 2 * (|⟪a, w⟫| ^ 2 * ‖a‖ ^ 2 + |⟪b, w⟫| ^ 2 * ‖b‖ ^ 2) := by
        nlinarith [sq_nonneg (|⟪a, w⟫| * ‖a‖ - |⟪b, w⟫| * ‖b‖)]
    _ = 2 * (⟪a, w⟫ ^ 2 * ‖a‖ ^ 2 + ⟪b, w⟫ ^ 2 * ‖b‖ ^ 2) := by rw [sq_abs, sq_abs]
    _ ≤ 2 * M ^ 2 * (⟪a, w⟫ ^ 2 + ⟪b, w⟫ ^ 2) := by
        nlinarith [sq_nonneg ⟪a, w⟫, sq_nonneg ⟪b, w⟫]

/-- **Rank-aware Rademacher tail for rank-one outer-product differences**. -/
theorem rademacher_rankOne_diff_tail {n d : ℕ} (hn : 0 < n) (_hd : 0 < d)
    (w w' : Fin n → EuclideanSpace ℝ (Fin d))
    {M : ℝ} (hM : 0 < M) (hw : ∀ i, ‖w i‖ ≤ M) (hw' : ∀ i, ‖w' i‖ ≤ M)
    {S_op τ : ℝ} (hS_op : 0 ≤ S_op) (hτ : 0 < τ)
    (hpool : ∀ v : EuclideanSpace ℝ (Fin d),
      (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, (⟪w i, v⟫ ^ 2 + ⟪w' i, v⟫ ^ 2) ≤ S_op * ‖v‖ ^ 2) :
    let ν := TauCeti.Probability.rademacherMeasure
    (Measure.pi fun _ : Fin n ↦ ν).real
      {ε : Fin n → ℝ | τ ≤ ‖(n : ℝ)⁻¹ • ∑ i : Fin n,
        ε i • (rankOneOuterMatrix (w i) - rankOneOuterMatrix (w' i))‖} ≤
      4 * (min n d : ℝ) *
        Real.exp (-((n : ℝ) * τ ^ 2 / 2) / (M ^ 2 * (4 * S_op + τ / 3))) := by
  intro ν
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let z : Fin (2 * n) → EuclideanSpace ℝ (Fin d) := fun j ↦
    if h : j.val < n then w ⟨j.val, h⟩ else w' ⟨j.val - n, by omega⟩
  obtain ⟨r, hr_le_min, y, J, K, hJ_norm, hy_norm, hz_inner, hy_inner⟩ :=
    exists_span_isometric_reduction z
  have hr_le_2min : (r : ℝ) ≤ 2 * (min n d : ℝ) := by
    have hnat : r ≤ 2 * min n d := hr_le_min.trans (by omega)
    exact_mod_cast hnat
  let y1 : Fin n → EuclideanSpace ℝ (Fin r) := fun i ↦ y ⟨i.val, by omega⟩
  let y2 : Fin n → EuclideanSpace ℝ (Fin r) := fun i ↦ y ⟨n + i.val, by omega⟩
  have hy1_norm : ∀ i, ‖y1 i‖ ≤ M := fun i ↦ by
    dsimp only [y1]; rw [hy_norm]; simp [z, i.isLt, hw i]
  have hy2_norm : ∀ i, ‖y2 i‖ ≤ M := fun i ↦ by
    dsimp only [y2]; rw [hy_norm]
    have hnot : ¬ (n + i.val < n) := by omega
    have hsub : n + i.val - n = i.val := by omega
    simp [z, hnot, hsub, hw' i]
  have hy1_J : ∀ i (v : EuclideanSpace ℝ (Fin d)), ⟪w i, v⟫ = ⟪y1 i, J v⟫ := fun i v ↦ by
    have h := hz_inner ⟨i.val, by omega⟩ v
    simpa [z, i.isLt, y1] using h
  have hy2_J : ∀ i (v : EuclideanSpace ℝ (Fin d)), ⟪w' i, v⟫ = ⟪y2 i, J v⟫ := fun i v ↦ by
    have h := hz_inner ⟨n + i.val, by omega⟩ v
    have hnot : ¬ (n + i.val < n) := by omega
    have hsub : n + i.val - n = i.val := by omega
    simpa [z, hnot, hsub, y2] using h
  have hy1_K : ∀ i (u : EuclideanSpace ℝ (Fin r)), ⟪y1 i, u⟫ = ⟪w i, K u⟫ := fun i u ↦ by
    have h := hy_inner ⟨i.val, by omega⟩ u
    simpa [z, i.isLt, y1] using h
  have hy2_K : ∀ i (u : EuclideanSpace ℝ (Fin r)), ⟪y2 i, u⟫ = ⟪w' i, K u⟫ := fun i u ↦ by
    have h := hy_inner ⟨n + i.val, by omega⟩ u
    have hnot : ¬ (n + i.val < n) := by omega
    have hsub : n + i.val - n = i.val := by omega
    simpa [z, hnot, hsub, y2] using h
  have hnorm_le : ∀ ε : Fin n → ℝ,
      ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ε i • (rankOneOuterMatrix (w i) - rankOneOuterMatrix (w' i))‖ ≤
        (n : ℝ)⁻¹ *
          ‖∑ i : Fin n, ε i • (rankOneOuterMatrix (y1 i) - rankOneOuterMatrix (y2 i))‖ :=
    fun ε ↦ by
      let Ad : Matrix (Fin d) (Fin d) ℝ :=
        (n : ℝ)⁻¹ • ∑ i : Fin n, ε i • (rankOneOuterMatrix (w i) - rankOneOuterMatrix (w' i))
      let Ar : Matrix (Fin r) (Fin r) ℝ :=
        ∑ i : Fin n, ε i • (rankOneOuterMatrix (y1 i) - rankOneOuterMatrix (y2 i))
      have hAd_symm : Ad.IsSymm := by
        dsimp only [Ad]
        exact Matrix.IsSymm.smul
          (Finset.sum_induction _ Matrix.IsSymm (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.isSymm_zero
            fun i _ ↦
              ((isSymm_rankOneOuterMatrix (w i)).sub (isSymm_rankOneOuterMatrix (w' i))).smul _)
          _
      refine norm_symm_le_of_abs_inner_le hAd_symm (by positivity) fun v ↦ ?_
      have hquad_eq : ⟪v, Ad.toEuclideanLin v⟫ = (n : ℝ)⁻¹ * ⟪J v, Ar.toEuclideanLin (J v)⟫ := by
        dsimp only [Ad, Ar]
        simp only [map_smul, map_sum, map_sub, LinearMap.smul_apply, LinearMap.sum_apply,
          LinearMap.sub_apply, real_inner_smul_right, inner_sum, inner_sub_right,
          inner_toEuclideanLin_rankOneOuterMatrix, hy1_J, hy2_J]
      rw [hquad_eq, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
      calc (n : ℝ)⁻¹ * |⟪J v, Ar.toEuclideanLin (J v)⟫|
          ≤ (n : ℝ)⁻¹ * (‖Ar‖ * ‖J v‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (abs_inner_toEuclideanLin_le_norm Ar (J v))
              (inv_nonneg.mpr hn_pos.le)
        _ ≤ (n : ℝ)⁻¹ * (‖Ar‖ * ‖v‖ ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hJ_norm v) 2)
                (norm_nonneg Ar))
              (inv_nonneg.mpr hn_pos.le)
        _ = ((n : ℝ)⁻¹ * ‖Ar‖) * ‖v‖ ^ 2 := by ring
  let Pn_rad : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ ν
  let Ar_i : Fin n → Matrix (Fin r) (Fin r) ℝ :=
    fun i ↦ rankOneOuterMatrix (y1 i) - rankOneOuterMatrix (y2 i)
  let Z : Fin n → (Fin n → ℝ) → Matrix (Fin r) (Fin r) ℝ := fun i ε ↦ ε i • Ar_i i
  have hsub_ev :
      {ε : Fin n → ℝ | τ ≤ ‖(n : ℝ)⁻¹ • ∑ i : Fin n,
        ε i • (rankOneOuterMatrix (w i) - rankOneOuterMatrix (w' i))‖} ⊆
      {ε : Fin n → ℝ | (n : ℝ) * τ ≤ ‖∑ i : Fin n, Z i ε‖} := fun ε hε ↦ by
    change (n : ℝ) * τ ≤ ‖∑ i : Fin n, Z i ε‖
    rw [mul_comm]
    exact (le_inv_mul_iff₀' hn_pos).mp (hε.trans (hnorm_le ε))
  have hZ_ind : iIndepFun Z Pn_rad :=
    (iIndepFun_pi (μ := fun _ : Fin n ↦ ν) (fun _ ↦ aemeasurable_id)).comp
      (fun i s ↦ s • Ar_i i) (fun _ ↦ Continuous.measurable (by fun_prop))
  have hZ_meas : ∀ i, AEMeasurable (Z i) Pn_rad := fun i ↦
    ((Continuous.measurable (by fun_prop) : Measurable fun s : ℝ ↦ s • Ar_i i).comp
      (measurable_pi_apply i)).aemeasurable
  have hZ_symm : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ ε ∂Pn_rad, (Z i ε).IsSymm :=
    fun i _ ↦ ae_of_all _ fun _ ↦
      ((isSymm_rankOneOuterMatrix (y1 i)).sub (isSymm_rankOneOuterMatrix (y2 i))).smul _
  have hZ_mean : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∫ ε, Z i ε ∂Pn_rad = 0 := fun i _ ↦ by
    have hlaw : HasLaw (fun ε : Fin n → ℝ ↦ ε i) ν Pn_rad :=
      (measurePreserving_eval (fun _ : Fin n ↦ ν) i).hasLaw
    change ∫ ε, ((fun s : ℝ ↦ s • Ar_i i) ∘ fun ε : Fin n → ℝ ↦ ε i) ε ∂Pn_rad = 0
    rw [hlaw.integral_comp (Continuous.aestronglyMeasurable (by fun_prop))]
    dsimp only [ν]
    rw [TauCeti.Probability.integral_rademacherMeasure]
    simp
  have hrad_ae : ∀ i : Fin n, ∀ᵐ ε ∂Pn_rad, |ε i| = 1 := fun i ↦ by
    have hsingle : ∀ᵐ s ∂ν, |s| = 1 := by
      dsimp only [ν]
      rw [ae_iff, TauCeti.Probability.rademacherMeasure_eq]
      simp
    exact (measurePreserving_eval (fun _ : Fin n ↦ ν) i).quasiMeasurePreserving.ae hsingle
  have hZ_bdd : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ ε ∂Pn_rad, ‖Z i ε‖ ≤ M ^ 2 :=
    fun i _ ↦ by
      filter_upwards [hrad_ae i] with ε hε
      dsimp only [Z, Ar_i]
      rw [norm_smul, Real.norm_eq_abs, hε, one_mul]
      exact norm_rankOneOuterMatrix_sub_le (y1 i) (y2 i) hM.le (hy1_norm i) (hy2_norm i)
  let V : Matrix (Fin r) (Fin r) ℝ := (4 * (n : ℝ) * M ^ 2 * S_op) • 1
  have hV_norm : ‖V‖ ≤ 4 * (n : ℝ) * M ^ 2 * S_op := by
    dsimp only [V]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le (by positivity)).trans_eq (mul_one _)
  have hV_le : ∑ i ∈ (Finset.univ : Finset (Fin n)), ∫ ε, (Z i ε) ^ 2 ∂Pn_rad ≤ V := by
    have hsq_eq : ∀ i : Fin n, ∫ ε, (Z i ε) ^ 2 ∂Pn_rad = (Ar_i i) ^ 2 := fun i ↦ by
      have hlaw : HasLaw (fun ε : Fin n → ℝ ↦ ε i) ν Pn_rad :=
        (measurePreserving_eval (fun _ : Fin n ↦ ν) i).hasLaw
      change ∫ ε, ((fun s : ℝ ↦ (s • Ar_i i) ^ 2) ∘ fun ε : Fin n → ℝ ↦ ε i) ε ∂Pn_rad =
        (Ar_i i) ^ 2
      rw [hlaw.integral_comp (Continuous.aestronglyMeasurable (by fun_prop))]
      dsimp only [ν]
      rw [TauCeti.Probability.integral_rademacherMeasure]
      norm_num
      rw [← add_smul]
      norm_num
    simp_rw [hsq_eq]
    rw [Matrix.le_iff]
    have hdiff_herm : (V - ∑ i : Fin n, (Ar_i i) ^ 2).IsHermitian := by
      refine Matrix.isHermitian_iff_isSymm.mpr (Matrix.IsSymm.sub ?_ ?_)
      · exact Matrix.isSymm_one.smul _
      · exact Finset.sum_induction _ Matrix.IsSymm (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.isSymm_zero
          fun i _ ↦ by
            rw [sq, Matrix.IsSymm, Matrix.transpose_mul,
              ((isSymm_rankOneOuterMatrix (y1 i)).sub (isSymm_rankOneOuterMatrix (y2 i))).eq]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hdiff_herm fun u ↦ ?_
    let u_lp : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 u
    have hu_norm : ‖u_lp‖ ^ 2 = star u ⬝ᵥ u := by
      rw [EuclideanSpace.norm_sq_eq]; simp [u_lp, dotProduct, Real.norm_eq_abs, sq]
    rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg, Matrix.sum_mulVec, dotProduct_sum]
    have hsum_le : ∑ i : Fin n, star u ⬝ᵥ (((Ar_i i) ^ 2) *ᵥ u) ≤
        4 * (n : ℝ) * M ^ 2 * S_op * ‖u_lp‖ ^ 2 := by
      calc ∑ i : Fin n, star u ⬝ᵥ (((Ar_i i) ^ 2) *ᵥ u)
          ≤ ∑ i : Fin n, 2 * M ^ 2 * (⟪y1 i, u_lp⟫ ^ 2 + ⟪y2 i, u_lp⟫ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦
              dotProduct_rankOneOuterMatrix_sub_sq_le (y1 i) (y2 i) hM.le
                (hy1_norm i) (hy2_norm i) u
        _ = 2 * M ^ 2 * ∑ i : Fin n, (⟪w i, K u_lp⟫ ^ 2 + ⟪w' i, K u_lp⟫ ^ 2) := by
            rw [← Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hy1_K, hy2_K]
        _ = 4 * (n : ℝ) * M ^ 2 *
            ((2 * (n : ℝ))⁻¹ * ∑ i : Fin n, (⟪w i, K u_lp⟫ ^ 2 + ⟪w' i, K u_lp⟫ ^ 2)) := by
            field_simp [hn_pos.ne']; ring
        _ ≤ 4 * (n : ℝ) * M ^ 2 * (S_op * ‖K u_lp‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hpool (K u_lp)) (by positivity)
        _ = 4 * (n : ℝ) * M ^ 2 * S_op * ‖u_lp‖ ^ 2 := by rw [K.norm_map]; ring
    have hv_dot : star u ⬝ᵥ (V *ᵥ u) = 4 * (n : ℝ) * M ^ 2 * S_op * ‖u_lp‖ ^ 2 := by
      dsimp only [V]
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hu_norm]
    linarith
  have hmb := Matrix.matrix_bernstein_norm_of_pos hZ_ind hZ_meas (sq_nonneg M)
    hZ_symm hZ_mean hZ_bdd hV_le (mul_pos hn_pos hτ)
  calc Pn_rad.real {ε : Fin n → ℝ | τ ≤ ‖(n : ℝ)⁻¹ • ∑ i : Fin n,
          ε i • (rankOneOuterMatrix (w i) - rankOneOuterMatrix (w' i))‖}
      ≤ Pn_rad.real {ε : Fin n → ℝ | (n : ℝ) * τ ≤ ‖∑ i : Fin n, Z i ε‖} :=
        measureReal_mono hsub_ev
    _ ≤ 2 * (Fintype.card (Fin r) : ℝ) *
        Real.exp (-(((n : ℝ) * τ) ^ 2 / 2) / (‖V‖ + M ^ 2 * ((n : ℝ) * τ) / 3)) := hmb
    _ ≤ 4 * (min n d : ℝ) *
        Real.exp (-((n : ℝ) * τ ^ 2 / 2) / (M ^ 2 * (4 * S_op + τ / 3))) := by
        rw [Fintype.card_fin]
        have hpref : 2 * (r : ℝ) ≤ 4 * (min n d : ℝ) := by linarith
        have hexp_le : Real.exp (-(((n : ℝ) * τ) ^ 2 / 2) / (‖V‖ + M ^ 2 * ((n : ℝ) * τ) / 3)) ≤
            Real.exp (-((n : ℝ) * τ ^ 2 / 2) / (M ^ 2 * (4 * S_op + τ / 3))) := by
          apply Real.exp_le_exp.mpr
          have hden1 : 0 < ‖V‖ + M ^ 2 * ((n : ℝ) * τ) / 3 := by positivity
          have hden2 : 0 < (n : ℝ) * M ^ 2 * (4 * S_op + τ / 3) := by positivity
          have hden_le : ‖V‖ + M ^ 2 * ((n : ℝ) * τ) / 3 ≤
              (n : ℝ) * M ^ 2 * (4 * S_op + τ / 3) := by linarith [hV_norm]
          have hdiv1 : (((n : ℝ) * τ) ^ 2 / 2) / ((n : ℝ) * M ^ 2 * (4 * S_op + τ / 3)) ≤
              (((n : ℝ) * τ) ^ 2 / 2) / (‖V‖ + M ^ 2 * ((n : ℝ) * τ) / 3) :=
            div_le_div_of_nonneg_left (by positivity) hden1 hden_le
          have hsimp : -(((n : ℝ) * τ) ^ 2 / 2) / ((n : ℝ) * M ^ 2 * (4 * S_op + τ / 3)) =
              -((n : ℝ) * τ ^ 2 / 2) / (M ^ 2 * (4 * S_op + τ / 3)) := by
            field_simp [hn_pos.ne', hM.ne']
          rw [neg_div, ← hsimp, neg_div]
          linarith
        calc 2 * (r : ℝ) * Real.exp (-(((n : ℝ) * τ) ^ 2 / 2) / (‖V‖ + M ^ 2 * ((n : ℝ) * τ) / 3))
            ≤ (4 * (min n d : ℝ)) *
                Real.exp (-(((n : ℝ) * τ) ^ 2 / 2) / (‖V‖ + M ^ 2 * ((n : ℝ) * τ) / 3)) :=
              mul_le_mul_of_nonneg_right hpref (Real.exp_pos _).le
          _ ≤ (4 * (min n d : ℝ)) *
                Real.exp (-((n : ℝ) * τ ^ 2 / 2) / (M ^ 2 * (4 * S_op + τ / 3))) :=
              mul_le_mul_of_nonneg_left hexp_le (by positivity)

end SubspaceAndRademacher

/-! ### 3. Ghost-Sample Symmetrization, Downward Induction, and Rank-One Concentration -/

section GhostSymmetrizationAndInduction

/-- Empirical average of `rankOneOuterMatrix (w i)` over `i : Fin n`. -/
@[expose]
def rankOneOuterMean {n d : ℕ} (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, rankOneOuterMatrix (w i)

/-- `rankOneOuterMean w` is symmetric. -/
lemma isSymm_rankOneOuterMean {n d : ℕ} (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    (rankOneOuterMean w).IsSymm :=
  (Finset.sum_induction _ Matrix.IsSymm (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.isSymm_zero
    fun i _ ↦ isSymm_rankOneOuterMatrix (w i)).smul _

/-- `rankOneOuterMean` is continuous. -/
lemma continuous_rankOneOuterMean {n d : ℕ} :
    Continuous
      (rankOneOuterMean : (Fin n → EuclideanSpace ℝ (Fin d)) → Matrix (Fin d) (Fin d) ℝ) := by
  unfold rankOneOuterMean
  have h1 : ∀ i : Fin n,
      Continuous fun w : Fin n → EuclideanSpace ℝ (Fin d) ↦ rankOneOuterMatrix (w i) :=
    fun i ↦ continuous_rankOneOuterMatrix.comp (continuous_apply i)
  fun_prop

/-- Quadratic form of `rankOneOuterMean w` equals `(n : ℝ)⁻¹ * ∑ i, ⟪w i, v⟫ ^ 2`. -/
lemma inner_rankOneOuterMean {n d : ℕ} (w : Fin n → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, (rankOneOuterMean w).toEuclideanLin v⟫ = (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪w i, v⟫ ^ 2 := by
  simp [rankOneOuterMean, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply,
    real_inner_smul_right, inner_sum, inner_toEuclideanLin_rankOneOuterMatrix]

/-- Product-measure identification of `empiricalQuadDiscrepancy` with
`‖rankOneOuterMean w - popMat‖`. -/
lemma empiricalQuadDiscrepancy_pi_eq_norm {n d : ℕ}
    (P_i : Fin n → Measure (EuclideanSpace ℝ (Fin d))) [∀ i, IsProbabilityMeasure (P_i i)]
    {M : ℝ} (hP_supp : ∀ i, ∀ᵐ x ∂P_i i, ‖x‖ ≤ M) :
    let popMat : Matrix (Fin d) (Fin d) ℝ :=
      (n : ℝ)⁻¹ • ∑ i : Fin n, ∫ x, rankOneOuterMatrix x ∂P_i i
    popMat.IsSymm ∧
    (∀ v : EuclideanSpace ℝ (Fin d),
      ⟪v, popMat.toEuclideanLin v⟫ = (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ x, ⟪x, v⟫ ^ 2 ∂P_i i) ∧
    (∀ w : Fin n → EuclideanSpace ℝ (Fin d),
      empiricalQuadDiscrepancy (fun i w ↦ w i) (Measure.pi P_i) w =
        ‖rankOneOuterMean w - popMat‖) := by
  intro popMat
  have houter_int : ∀ i : Fin n, Integrable rankOneOuterMatrix (P_i i) := fun i ↦
    Integrable.of_bound continuous_rankOneOuterMatrix.aestronglyMeasurable (M ^ 2) (by
      filter_upwards [hP_supp i] with x hx
      exact (norm_rankOneOuterMatrix_le x).trans (pow_le_pow_left₀ (norm_nonneg x) hx 2))
  have hPop_quad : ∀ v : EuclideanSpace ℝ (Fin d),
      ⟪v, popMat.toEuclideanLin v⟫ = (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ x, ⟪x, v⟫ ^ 2 ∂P_i i := fun v ↦ by
    dsimp only [popMat]
    simp only [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply,
      real_inner_smul_right, inner_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    let L_v : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ ⟪v, A.toEuclideanLin v⟫
        map_add' := fun A B ↦ by simp [map_add, inner_add_right]
        map_smul' := fun c A ↦ by simp [map_smul, real_inner_smul_right] }
    simpa [L_v, inner_toEuclideanLin_rankOneOuterMatrix] using
      (L_v.integral_comp_comm (houter_int i)).symm
  have hPop_symm : popMat.IsSymm := by
    dsimp only [popMat]
    refine (Finset.sum_induction _ Matrix.IsSymm (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.isSymm_zero
      fun i _ ↦ ?_).smul _
    ext j k
    let proj_jk : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ A j k - A k j
        map_add' := fun A B ↦ by simp; ring
        map_smul' := fun c A ↦ by simp; ring }
    have h0 : ∫ x, proj_jk (rankOneOuterMatrix x) ∂P_i i = 0 := by
      simp [proj_jk, rankOneOuterMatrix_apply, mul_comm]
    have hcomm := (proj_jk.integral_comp_comm (houter_int i)).symm
    rw [h0] at hcomm
    dsimp [proj_jk, Matrix.transpose_apply] at hcomm ⊢; linarith
  refine ⟨hPop_symm, hPop_quad, fun w ↦ ?_⟩
  rw [empiricalQuadDiscrepancy_def, ← sSup_abs_inner_closedBall_eq_norm
    ((isSymm_rankOneOuterMean w).sub hPop_symm)]
  congr 1; refine congrArg (· '' Metric.closedBall 0 1) (funext fun v ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, inner_sub_right, inner_rankOneOuterMean, hPop_quad]
  congr 2; refine congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hlaw := (measurePreserving_eval P_i i).hasLaw
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, v⟫ ^ 2) (P_i i) :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop))
      (M ^ 2 * ‖v‖ ^ 2) (by
        filter_upwards [hP_supp i] with x hx
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hcs := (abs_real_inner_le_norm x v).trans
          (mul_le_mul_of_nonneg_right hx (norm_nonneg v))
        calc ⟪x, v⟫ ^ 2 = |⟪x, v⟫| ^ 2 := (sq_abs _).symm
          _ ≤ (M * ‖v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
          _ = M ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ 2)
  change ∫ w', ((fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, v⟫ ^ 2) ∘ fun w' ↦ w' i) w'
    ∂Measure.pi P_i = _
  exact hlaw.integral_comp hint.1

/-- Evaluation of `A.toEuclideanLin v` is continuous in `A`. -/
lemma continuous_toEuclideanLin_eval {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Continuous fun A : Matrix (Fin d) (Fin d) ℝ ↦ A.toEuclideanLin v := by
  have hcont_pi : Continuous fun A : Matrix (Fin d) (Fin d) ℝ ↦ fun j : Fin d ↦
      (A.toEuclideanLin v).ofLp j := continuous_pi fun j ↦ by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]; fun_prop
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp hcont_pi

/-- Measurable unit-ball selector witnessing
`u < |⟪v_star B, (B - A₀).toEuclideanLin (v_star B)⟫|`. -/
lemma exists_measurable_unitBall_witness {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℝ}
    (hA₀ : A₀.IsSymm) (u : ℝ) :
    ∃ v_star : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d),
      Measurable v_star ∧
      (∀ B, ‖v_star B‖ ≤ 1) ∧
      (∀ B : Matrix (Fin d) (Fin d) ℝ, B.IsSymm → u < ‖B - A₀‖ →
        u < |⟪v_star B, ((B - A₀).toEuclideanLin) (v_star B)⟫|) := by
  classical
  let B_unit : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 1
  have _ : Nonempty B_unit := ⟨⟨0, by simp [B_unit]⟩⟩
  let seq : ℕ → B_unit := TopologicalSpace.denseSeq B_unit
  have hdense : DenseRange seq := TopologicalSpace.denseRange_denseSeq B_unit
  let P : ℕ → Matrix (Fin d) (Fin d) ℝ → Prop := fun k B ↦
    u < |⟪(seq k).val, ((B - A₀).toEuclideanLin) (seq k).val⟫|
  have hP_meas : ∀ k, MeasurableSet {B : Matrix (Fin d) (Fin d) ℝ | P k B} := fun k ↦ by
    have hcont : Continuous fun B : Matrix (Fin d) (Fin d) ℝ ↦
        |⟪(seq k).val, ((B - A₀).toEuclideanLin) (seq k).val⟫| :=
      continuous_abs.comp (continuous_const.inner
        ((continuous_toEuclideanLin_eval (seq k).val).comp (continuous_id.sub continuous_const)))
    exact measurableSet_lt measurable_const hcont.measurable
  let v_star : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) := fun B ↦
    if h : ∃ k : ℕ, P k B then (seq (Nat.find h)).val else 0
  have hv_meas : Measurable v_star := by
    intro s hs
    have hpre : v_star ⁻¹' s =
        (⋃ k : ℕ, (if (seq k).val ∈ s then
          {B | P k B} \ ⋃ j < k, {B | P j B} else ∅)) ∪
        (if (0 : EuclideanSpace ℝ (Fin d)) ∈ s then (⋃ k : ℕ, {B | P k B})ᶜ else ∅) := by
      ext B
      simp only [Set.mem_preimage, v_star]
      by_cases hex : ∃ k : ℕ, P k B
      · simp only [Set.mem_union, Set.mem_iUnion]
        have hv_eq : (if h : ∃ k : ℕ, P k B then (seq (Nat.find h)).val else 0) =
            (seq (Nat.find hex)).val := by split_ifs; rfl
        rw [hv_eq]
        have hnot_compl : B ∉ (if (0 : EuclideanSpace ℝ (Fin d)) ∈ s then
            (⋃ k : ℕ, {B | P k B})ᶜ else ∅) := by
          split_ifs with h0
          · simp [hex]
          · simp
        rw [or_iff_left hnot_compl]
        constructor
        · intro hmem
          refine ⟨Nat.find hex, ?_⟩
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
          refine ⟨Nat.find_spec hex, ?_⟩
          simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
          intro j hj
          exact Nat.find_min hex hj
        · rintro ⟨k, hk⟩
          by_cases hks : (seq k).val ∈ s
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hks h] at hk
            have heq : k = Nat.find hex := by
              refine le_antisymm ?_ (Nat.find_min' hex hk.1)
              by_contra hlt
              push Not at hlt
              exact hk.2 (Set.mem_iUnion₂.mpr ⟨Nat.find hex, hlt, Nat.find_spec hex⟩)
            rwa [← heq]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hks] at hk
            exact False.elim hk
      · simp only [Set.mem_union]
        have hv_eq : (if h : ∃ k : ℕ, P k B then (seq (Nat.find h)).val else 0) = 0 :=
          dite_eq_right_iff.mpr fun h ↦ absurd h hex
        rw [hv_eq]
        have hnot_left : B ∉ ⋃ k : ℕ, (if (seq k).val ∈ s then
            {B | P k B} \ ⋃ j < k, {B | P j B} else ∅) := by
          intro hB
          rcases Set.mem_iUnion.mp hB with ⟨k, hk⟩
          split_ifs at hk
          · exact hex ⟨k, hk.1⟩
          · exact hk
        rw [or_iff_right hnot_left]
        split_ifs with h0
        · simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists]
          exact iff_of_true h0 fun k hk ↦ hex ⟨k, hk⟩
        · simp [h0]
    rw [hpre]
    refine MeasurableSet.union (MeasurableSet.iUnion fun k ↦ ?_) ?_
    · split_ifs
      · exact (hP_meas k).diff
          (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ hP_meas j)
      · exact MeasurableSet.empty
    · split_ifs
      · exact (MeasurableSet.iUnion hP_meas).compl
      · exact MeasurableSet.empty
  refine ⟨v_star, hv_meas, fun B ↦ ?_, fun B hB hu ↦ ?_⟩
  · dsimp only [v_star]
    split_ifs with hex
    · have hmem := (seq (Nat.find hex)).property
      rwa [Metric.mem_closedBall, dist_zero_right] at hmem
    · simp
  · have hsymm : (B - A₀).IsSymm := hB.sub hA₀
    rw [← sSup_abs_inner_closedBall_eq_norm hsymm] at hu
    have hne : ((fun v : EuclideanSpace ℝ (Fin d) ↦
        |⟪v, ((B - A₀).toEuclideanLin) v⟫|) '' B_unit).Nonempty :=
      ⟨0, ⟨0, by simp [B_unit], by simp⟩⟩
    obtain ⟨_, ⟨v, hv_mem, rfl⟩, hv_gt⟩ := exists_lt_of_lt_csSup hne hu
    have hcont_v : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
        |⟪x, ((B - A₀).toEuclideanLin) x⟫| :=
      continuous_abs.comp (continuous_id.inner
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (B - A₀)).continuous)
    have hopen : IsOpen {x : B_unit | u < |⟪x.val, ((B - A₀).toEuclideanLin) x.val⟫|} :=
      isOpen_lt continuous_const (hcont_v.comp continuous_subtypeVal)
    obtain ⟨k, hk⟩ := hdense.exists_mem_open hopen ⟨⟨v, hv_mem⟩, hv_gt⟩
    have hex : ∃ k : ℕ, P k B := ⟨k, hk⟩
    dsimp only [v_star]
    have hv_eq : (if h : ∃ k : ℕ, P k B then (seq (Nat.find h)).val else 0) =
        (seq (Nat.find hex)).val := by split_ifs; rfl
    change u < |⟪if h : ∃ k : ℕ, P k B then (seq (Nat.find h)).val else 0,
      ((B - A₀).toEuclideanLin)
        (if h : ∃ k : ℕ, P k B then (seq (Nat.find h)).val else 0)⟫|
    rw [hv_eq]
    exact Nat.find_spec hex

/-- Fixed-direction Chebyshev bound `≤ 1 / 4` for the empirical quadratic deviation. -/
lemma rankOne_cheb_fixed_dir {n d : ℕ} (hn : 0 < n)
    {P_i : Fin n → Measure (EuclideanSpace ℝ (Fin d))}
    [∀ i, IsProbabilityMeasure (P_i i)]
    {M σ u : ℝ} (hM : 0 < M) (hσ : 0 ≤ σ) (hu_pos : 0 < u)
    (hsupp : ∀ i, ∀ᵐ x ∂P_i i, ‖x‖ ≤ M)
    (hpop : ∀ v : EuclideanSpace ℝ (Fin d),
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ x, ⟪x, v⟫ ^ 2 ∂P_i i ≤ σ ^ 2 * ‖v‖ ^ 2)
    (hu_cheb : 8 * M * σ / Real.sqrt (n : ℝ) ≤ u)
    (hPop_quad : ∀ v : EuclideanSpace ℝ (Fin d),
      ⟪v, ((n : ℝ)⁻¹ • ∑ i : Fin n, ∫ x, rankOneOuterMatrix x ∂P_i i).toEuclideanLin v⟫ =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ x, ⟪x, v⟫ ^ 2 ∂P_i i)
    (v : EuclideanSpace ℝ (Fin d)) (hv1 : ‖v‖ ≤ 1) :
    (Measure.pi P_i).real
      {w' | u / 4 < |⟪v, ((rankOneOuterMean w' -
        (n : ℝ)⁻¹ • ∑ i : Fin n, ∫ x, rankOneOuterMatrix x ∂P_i i).toEuclideanLin) v⟫|} ≤
      (4⁻¹ : ℝ) := by
  let Pn : Measure (Fin n → EuclideanSpace ℝ (Fin d)) := Measure.pi P_i
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let popMat : Matrix (Fin d) (Fin d) ℝ := (n : ℝ)⁻¹ • ∑ i : Fin n, ∫ x, rankOneOuterMatrix x ∂P_i i
  let f_i : Fin n → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦ (n : ℝ)⁻¹ * ⟪x, v⟫ ^ 2
  have hfi_lp2 : ∀ i : Fin n, MemLp (f_i i) 2 (P_i i) := fun i ↦ by
    refine MemLp.of_bound (Continuous.aestronglyMeasurable (by dsimp [f_i]; fun_prop))
      ((n : ℝ)⁻¹ * M ^ 2) ?_
    filter_upwards [hsupp i] with x hx
    rw [Real.norm_of_nonneg (by dsimp [f_i]; positivity)]
    dsimp only [f_i]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
    have hcs : |⟪x, v⟫| ≤ M :=
      (abs_real_inner_le_norm x v).trans
        ((mul_le_mul_of_nonneg_left hv1 (norm_nonneg x)).trans_eq (mul_one _) |>.trans hx)
    calc ⟪x, v⟫ ^ 2 = |⟪x, v⟫| ^ 2 := (sq_abs _).symm
      _ ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
  let S_fn : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := ∑ i : Fin n, fun w' ↦ f_i i (w' i)
  have hS_lp2 : MemLp S_fn 2 Pn :=
    Finset.sum_induction _ (fun g ↦ MemLp g 2 Pn) (fun _ _ h₁ h₂ ↦ h₁.add h₂)
      MemLp.zero fun i _ ↦ (hfi_lp2 i).comp_measurePreserving (measurePreserving_eval P_i i)
  have hS_mean : ∫ w', S_fn w' ∂Pn = ⟪v, popMat.toEuclideanLin v⟫ := by
    rw [hPop_quad v]
    have hsum_int : ∀ s : Finset (Fin n),
        Integrable (∑ i ∈ s, fun w' : Fin n → EuclideanSpace ℝ (Fin d) ↦ f_i i (w' i)) Pn ∧
        ∫ w', (∑ i ∈ s, fun w' : Fin n → EuclideanSpace ℝ (Fin d) ↦ f_i i (w' i)) w' ∂Pn =
          ∑ i ∈ s, ∫ w', f_i i (w' i) ∂Pn := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have ha_int : Integrable (fun w' : Fin n → EuclideanSpace ℝ (Fin d) ↦ f_i a (w' a)) Pn :=
          ((hfi_lp2 a).comp_measurePreserving (measurePreserving_eval P_i a)).integrable
            (by norm_num)
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        refine ⟨ha_int.add ih.1, ?_⟩
        simpa [Pi.add_apply] using (integral_add ha_int ih.1).trans (by rw [ih.2])
    rw [(hsum_int Finset.univ).2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlaw := (measurePreserving_eval P_i i).hasLaw
    change ∫ w', ((f_i i) ∘ fun w' : Fin n → EuclideanSpace ℝ (Fin d) ↦ w' i) w' ∂Pn = _
    rw [hlaw.integral_comp (hfi_lp2 i).aestronglyMeasurable, integral_const_mul]
  have hS_var : variance S_fn Pn ≤ M ^ 2 * σ ^ 2 / (n : ℝ) := by
    have hvp : variance S_fn Pn = ∑ i : Fin n, variance (f_i i) (P_i i) :=
      variance_sum_pi hfi_lp2
    rw [hvp]
    have hvi : ∀ i : Fin n,
        variance (f_i i) (P_i i) ≤ ((n : ℝ) ^ 2)⁻¹ * M ^ 2 * ∫ x, ⟪x, v⟫ ^ 2 ∂P_i i := fun i ↦ by
      have hv_le := variance_le_expectation_sq (hfi_lp2 i).aestronglyMeasurable
      refine hv_le.trans ?_
      have hint_rhs : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
          ((n : ℝ) ^ 2)⁻¹ * M ^ 2 * ⟪x, v⟫ ^ 2) (P_i i) := by
        have hsq_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, v⟫ ^ 2) (P_i i) := by
          have h := (hfi_lp2 i).integrable (by norm_num)
          simpa [f_i, hn_pos.ne'] using h.const_mul (n : ℝ)
        exact hsq_int.const_mul _
      refine (integral_mono_ae ((hfi_lp2 i).integrable_sq) hint_rhs ?_).trans_eq
        (integral_const_mul _ _)
      filter_upwards [hsupp i] with x hx
      simp only [f_i]
      have hcs : |⟪x, v⟫| ≤ M :=
        (abs_real_inner_le_norm x v).trans
          ((mul_le_mul_of_nonneg_left hv1 (norm_nonneg x)).trans_eq (mul_one _) |>.trans hx)
      have hsq : ⟪x, v⟫ ^ 2 ≤ M ^ 2 := by
        calc ⟪x, v⟫ ^ 2 = |⟪x, v⟫| ^ 2 := (sq_abs _).symm
          _ ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      calc ((n : ℝ)⁻¹ * ⟪x, v⟫ ^ 2) ^ 2
          = ((n : ℝ) ^ 2)⁻¹ * ⟪x, v⟫ ^ 2 * ⟪x, v⟫ ^ 2 := by ring
        _ ≤ ((n : ℝ) ^ 2)⁻¹ * M ^ 2 * ⟪x, v⟫ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (sq_nonneg (n : ℝ))))
              (sq_nonneg ⟪x, v⟫)
    calc ∑ i : Fin n, variance (f_i i) (P_i i)
        ≤ ∑ i : Fin n, ((n : ℝ) ^ 2)⁻¹ * M ^ 2 * ∫ x, ⟪x, v⟫ ^ 2 ∂P_i i :=
          Finset.sum_le_sum fun i _ ↦ hvi i
      _ = ((n : ℝ)⁻¹ * M ^ 2) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ x, ⟪x, v⟫ ^ 2 ∂P_i i) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ ((n : ℝ)⁻¹ * M ^ 2) * (σ ^ 2 * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hpop v) (by positivity)
      _ ≤ ((n : ℝ)⁻¹ * M ^ 2) * (σ ^ 2 * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg v) hv1) (sq_nonneg σ))
            (by positivity)
      _ = M ^ 2 * σ ^ 2 / (n : ℝ) := by ring
  have hsub_cheb : {w' | u / 4 < |⟪v, ((rankOneOuterMean w' - popMat).toEuclideanLin) v⟫|} ⊆
      {w' | u / 4 ≤ |S_fn w' - ∫ y, S_fn y ∂Pn|} := fun w' hw' ↦ by
    change u / 4 < _ at hw'
    change u / 4 ≤ _
    rw [hS_mean]
    have hval : S_fn w' = ⟪v, (rankOneOuterMean w').toEuclideanLin v⟫ := by
      simp [S_fn, f_i, inner_rankOneOuterMean, Finset.mul_sum]
    rw [hval, ← inner_sub_right, ← LinearMap.sub_apply, ← map_sub]
    exact hw'.le
  have hmeas_cheb := meas_ge_le_variance_div_sq hS_lp2 (by positivity : 0 < u / 4)
  have hreal_cheb : Pn.real {w' | u / 4 ≤ |S_fn w' - ∫ y, S_fn y ∂Pn|} ≤
      variance S_fn Pn / (u / 4) ^ 2 := by
    rw [Measure.real_def]
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg S_fn Pn) (sq_nonneg _))
      hmeas_cheb
  have h64 : 64 * M ^ 2 * σ ^ 2 ≤ (n : ℝ) * u ^ 2 := by
    have h1 : 8 * M * σ ≤ u * Real.sqrt (n : ℝ) :=
      (div_le_iff₀ (Real.sqrt_pos.mpr hn_pos)).mp hu_cheb
    have h2 : (8 * M * σ) ^ 2 ≤ (u * Real.sqrt (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hn_pos.le] at h2
    linarith
  calc Pn.real {w' | u / 4 < |⟪v, ((rankOneOuterMean w' - popMat).toEuclideanLin) v⟫|}
      ≤ Pn.real {w' | u / 4 ≤ |S_fn w' - ∫ y, S_fn y ∂Pn|} := measureReal_mono hsub_cheb
    _ ≤ variance S_fn Pn / (u / 4) ^ 2 := hreal_cheb
    _ ≤ (M ^ 2 * σ ^ 2 / (n : ℝ)) / (u / 4) ^ 2 :=
        div_le_div_of_nonneg_right hS_var (sq_nonneg _)
    _ = 16 * M ^ 2 * σ ^ 2 / ((n : ℝ) * u ^ 2) := by field_simp [hn_pos.ne', hu_pos.ne']; ring
    _ ≤ (4⁻¹ : ℝ) := by rw [div_le_iff₀ (by positivity)]; linarith

/-- `rankOneOuterMatrix 0 = 0`. -/
@[simp]
lemma rankOneOuterMatrix_zero (d : ℕ) :
    rankOneOuterMatrix (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext j k; simp [rankOneOuterMatrix_apply]

/-- `rankOneOuterMean` vanishes on the zero tuple. -/
@[simp]
lemma rankOneOuterMean_zero (n d : ℕ) :
    rankOneOuterMean (fun _ : Fin n ↦ (0 : EuclideanSpace ℝ (Fin d))) = 0 := by
  dsimp only [rankOneOuterMean]
  simp [rankOneOuterMatrix_zero]

/-- Difference of two `rankOneOuterMean` values as an average of differences. -/
lemma rankOneOuterMean_sub_eq {n d : ℕ} (w₁ w₂ : Fin n → EuclideanSpace ℝ (Fin d)) :
    rankOneOuterMean w₁ - rankOneOuterMean w₂ =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (rankOneOuterMatrix (w₁ i) - rankOneOuterMatrix (w₂ i)) := by
  dsimp only [rankOneOuterMean]
  rw [← smul_sub, ← Finset.sum_sub_distrib]

/-- Coordinatewise sign-swap invariance of `rankOneOuterMean w₁ + rankOneOuterMean w₂`. -/
lemma rankOneOuterMean_add_swap_eq {n d : ℕ} (ε : Fin n → ℝ)
    (w₁ w₂ : Fin n → EuclideanSpace ℝ (Fin d)) :
    rankOneOuterMean (fun i ↦ if 0 ≤ ε i then w₁ i else w₂ i) +
        rankOneOuterMean (fun i ↦ if 0 ≤ ε i then w₂ i else w₁ i) =
      rankOneOuterMean w₁ + rankOneOuterMean w₂ := by
  dsimp only [rankOneOuterMean]
  rw [← smul_add, ← smul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine congrArg ((n : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  split_ifs
  · rfl
  · exact add_comm _ _

/-- Coordinatewise sign-swap formula for `rankOneOuterMean` differences. -/
lemma rankOneOuterMean_sub_swap_eq {n d : ℕ} (ε : Fin n → ℝ) (hε : ∀ i, |ε i| = 1)
    (w₁ w₂ : Fin n → EuclideanSpace ℝ (Fin d)) :
    rankOneOuterMean (fun i ↦ if 0 ≤ ε i then w₁ i else w₂ i) -
        rankOneOuterMean (fun i ↦ if 0 ≤ ε i then w₂ i else w₁ i) =
      (n : ℝ)⁻¹ • ∑ i : Fin n,
        ε i • (rankOneOuterMatrix (w₁ i) - rankOneOuterMatrix (w₂ i)) := by
  dsimp only [rankOneOuterMean]
  rw [← smul_sub, ← Finset.sum_sub_distrib]
  refine congrArg ((n : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rcases abs_eq (zero_le_one' ℝ) |>.mp (hε i) with hi_pos | hi_neg
  · simp only [hi_pos, zero_le_one, ↓reduceIte, one_smul]
  · simp only [hi_neg, show ¬ (0 : ℝ) ≤ -1 by norm_num, ↓reduceIte, neg_one_smul, neg_sub]

/-- Operator norm bound `‖rankOneOuterMean w‖ ≤ M ^ 2` when `‖w i‖ ≤ M`. -/
lemma norm_rankOneOuterMean_le {n d : ℕ} (hn : 0 < n) {w : Fin n → EuclideanSpace ℝ (Fin d)}
    {M : ℝ} (_hM : 0 ≤ M) (hw : ∀ i, ‖w i‖ ≤ M) :
    ‖rankOneOuterMean w‖ ≤ M ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  dsimp only [rankOneOuterMean]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, rankOneOuterMatrix (w i)‖
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖rankOneOuterMatrix (w i)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, M ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦
            (norm_rankOneOuterMatrix_le (w i)).trans (pow_le_pow_left₀ (norm_nonneg _) (hw i) 2))
          (inv_nonneg.mpr hn_pos.le)
    _ = M ^ 2 := by simp [hn_pos.ne']

/-- Quadratic form of `(2⁻¹ : ℝ) • (rankOneOuterMean w₁ + rankOneOuterMean w₂)`. -/
lemma inner_half_add_rankOneOuterMean {n d : ℕ} (w₁ w₂ : Fin n → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, (⟪w₁ i, v⟫ ^ 2 + ⟪w₂ i, v⟫ ^ 2) =
      ⟪v, ((2⁻¹ : ℝ) • (rankOneOuterMean w₁ + rankOneOuterMean w₂)).toEuclideanLin v⟫ := by
  rw [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
    real_inner_smul_right, inner_add_right, inner_rankOneOuterMean, inner_rankOneOuterMean,
    Finset.sum_add_distrib]
  ring

/-- Rademacher symmetrization bound for ghost-pair rank-one outer-mean deviations. -/
lemma rankOne_symm_rademacher_bound {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (P_i : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsProbabilityMeasure (P_i i)]
    {M σ u : ℝ} (hM : 0 < M) (_hσ : 0 ≤ σ) (hu_pos : 0 < u) :
    let Pn := Measure.pi P_i
    let B_norm : Set (Fin n → EuclideanSpace ℝ (Fin d)) := {w | ∀ i : Fin n, ‖w i‖ ≤ M}
    let S_mat : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → EuclideanSpace ℝ (Fin d)) →
        Matrix (Fin d) (Fin d) ℝ :=
      fun w w' ↦ (2⁻¹ : ℝ) • (rankOneOuterMean w + rankOneOuterMean w')
    let τ_fn : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun w w' ↦ max (3 * u / 4) ((2⁻¹ : ℝ) * (‖S_mat w w'‖ - σ ^ 2 - u))
    let H_sym : Set ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d))) :=
      {p | p.1 ∈ B_norm ∧ p.2 ∈ B_norm ∧
        τ_fn p.1 p.2 < ‖rankOneOuterMean p.1 - rankOneOuterMean p.2‖}
    (Pn.prod Pn).real H_sym ≤
      4 * (min n d : ℝ) * Real.exp (-((n : ℝ) * u ^ 2) / (38 * M ^ 2 * (σ ^ 2 + u))) := by
  intro Pn B_norm S_mat τ_fn H_sym
  have hB_meas : MeasurableSet B_norm := by
    rw [show B_norm = ⋂ i : Fin n, {w | ‖w i‖ ≤ M} by ext w; simp [B_norm]]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_le (continuous_norm.comp (continuous_apply i)).measurable measurable_const
  have hH_meas : MeasurableSet H_sym := by
    have hH_eq : H_sym = (Prod.fst ⁻¹' B_norm) ∩ ((Prod.snd ⁻¹' B_norm) ∩
        {p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d)) |
          τ_fn p.1 p.2 < ‖rankOneOuterMean p.1 - rankOneOuterMean p.2‖}) := rfl
    rw [hH_eq]
    refine (hB_meas.preimage measurable_fst).inter ((hB_meas.preimage measurable_snd).inter ?_)
    have hS_cont : Continuous fun p :
        (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
        ‖S_mat p.1 p.2‖ := by
      dsimp only [S_mat]
      exact continuous_norm.comp
        (((continuous_rankOneOuterMean.comp continuous_fst).add
          (continuous_rankOneOuterMean.comp continuous_snd)).const_smul (2⁻¹ : ℝ))
    have hτ_cont : Continuous fun p :
        (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
        τ_fn p.1 p.2 :=
      continuous_const.max (continuous_const.mul ((hS_cont.sub continuous_const).sub
        continuous_const))
    have hdiff_cont : Continuous fun p :
        (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
        ‖rankOneOuterMean p.1 - rankOneOuterMean p.2‖ :=
      continuous_norm.comp ((continuous_rankOneOuterMean.comp continuous_fst).sub
        (continuous_rankOneOuterMean.comp continuous_snd))
    exact measurableSet_lt hτ_cont.measurable hdiff_cont.measurable
  let ν := TauCeti.Probability.rademacherMeasure
  let Pn_rad : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ ν
  let swapSign : (Fin n → ℝ) →
      (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d)) →
      (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d)) :=
    fun ε p ↦
      (fun i ↦ if 0 ≤ ε i then p.1 i else p.2 i,
       fun i ↦ if 0 ≤ ε i then p.2 i else p.1 i)
  have hswap_mp : ∀ ε : Fin n → ℝ, MeasurePreserving (swapSign ε) (Pn.prod Pn) (Pn.prod Pn) :=
    fun ε ↦ by
      let e_pair := MeasurableEquiv.arrowProdEquivProdArrow
        (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) (Fin n)
      have hmp_e : MeasurePreserving e_pair (Measure.pi fun i ↦ (P_i i).prod (P_i i))
          (Pn.prod Pn) :=
        measurePreserving_arrowProdEquivProdArrow _ _ _ P_i P_i
      let coordMap : ∀ _ : Fin n,
          EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
            EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
        fun i q ↦ if 0 ≤ ε i then q else q.swap
      have hmp_coord : ∀ i : Fin n,
          MeasurePreserving (coordMap i) ((P_i i).prod (P_i i)) ((P_i i).prod (P_i i)) :=
        fun i ↦ by
          dsimp only [coordMap]
          split_ifs
          · exact MeasurePreserving.id _
          · exact Measure.measurePreserving_swap
      have hmp_pi := measurePreserving_pi (fun i ↦ (P_i i).prod (P_i i))
        (fun i ↦ (P_i i).prod (P_i i)) hmp_coord
      have heq_fn : swapSign ε = e_pair ∘ (fun a i ↦ coordMap i (a i)) ∘ e_pair.symm := by
        funext p
        refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
        · dsimp only [Function.comp_apply, swapSign]
          simp only [e_pair, MeasurableEquiv.arrowProdEquivProdArrow, MeasurableEquiv.coe_mk,
            Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
            MeasurableEquiv.symm_mk, coordMap]
          split_ifs <;> rfl
        · dsimp only [Function.comp_apply, swapSign]
          simp only [e_pair, MeasurableEquiv.arrowProdEquivProdArrow, MeasurableEquiv.coe_mk,
            Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
            MeasurableEquiv.symm_mk, coordMap]
          split_ifs <;> rfl
      rw [heq_fn]
      exact hmp_e.comp (hmp_pi.comp hmp_e.symm)
  have hH_swap : ∀ (ε : Fin n → ℝ)
      (p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d))),
      (∀ i, |ε i| = 1) →
      (swapSign ε p ∈ H_sym ↔
        p.1 ∈ B_norm ∧ p.2 ∈ B_norm ∧
          τ_fn p.1 p.2 <
            ‖(n : ℝ)⁻¹ • ∑ i : Fin n,
              ε i • (rankOneOuterMatrix (p.1 i) - rankOneOuterMatrix (p.2 i))‖) := by
    intro ε p hε1
    have hB_iff : (swapSign ε p).1 ∈ B_norm ∧ (swapSign ε p).2 ∈ B_norm ↔
        p.1 ∈ B_norm ∧ p.2 ∈ B_norm := by
      simp only [B_norm, Set.mem_ofPred_eq, swapSign]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
        · have hi1 := h1 i; have hi2 := h2 i; split_ifs at hi1 hi2 <;> assumption
        · have hi1 := h1 i; have hi2 := h2 i; split_ifs at hi1 hi2 <;> assumption
      · rintro ⟨h1, h2⟩
        refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
        · split_ifs
          exacts [h1 i, h2 i]
        · split_ifs
          exacts [h2 i, h1 i]
    have hS_eq : S_mat (swapSign ε p).1 (swapSign ε p).2 = S_mat p.1 p.2 := by
      dsimp only [S_mat, swapSign]
      rw [rankOneOuterMean_add_swap_eq]
    have hτ_eq : τ_fn (swapSign ε p).1 (swapSign ε p).2 = τ_fn p.1 p.2 := by
      dsimp only [τ_fn]; rw [hS_eq]
    have hdiff_eq : rankOneOuterMean (swapSign ε p).1 - rankOneOuterMean (swapSign ε p).2 =
        (n : ℝ)⁻¹ • ∑ i : Fin n,
          ε i • (rankOneOuterMatrix (p.1 i) - rankOneOuterMatrix (p.2 i)) :=
      rankOneOuterMean_sub_swap_eq ε hε1 p.1 p.2
    dsimp only [H_sym, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h12 := hB_iff.mp ⟨h1, h2⟩
      exact ⟨h12.1, h12.2, by rwa [← hτ_eq, ← hdiff_eq]⟩
    · rintro ⟨h1, h2, h3⟩
      have h12 := hB_iff.mpr ⟨h1, h2⟩
      exact ⟨h12.1, h12.2, by rwa [hτ_eq, hdiff_eq]⟩
  have hrad_all : ∀ᵐ ε ∂Pn_rad, ∀ i : Fin n, |ε i| = 1 :=
    eventually_all.mpr fun i ↦ by
      have hsingle : ∀ᵐ s ∂ν, |s| = 1 := by
        dsimp only [ν]; rw [ae_iff, TauCeti.Probability.rademacherMeasure_eq]; simp
      exact (measurePreserving_eval (fun _ : Fin n ↦ ν) i).quasiMeasurePreserving.ae hsingle
  let K_set : Set ((Fin n → ℝ) ×
      ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d)))) :=
    {q | q.2.1 ∈ B_norm ∧ q.2.2 ∈ B_norm ∧
      τ_fn q.2.1 q.2.2 ≤
        ‖(n : ℝ)⁻¹ • ∑ i : Fin n,
          q.1 i • (rankOneOuterMatrix (q.2.1 i) - rankOneOuterMatrix (q.2.2 i))‖}
  have hK_meas : MeasurableSet K_set := by
    have hK_eq : K_set = ((Prod.fst ∘ Prod.snd) ⁻¹' B_norm) ∩ (((Prod.snd ∘ Prod.snd) ⁻¹' B_norm) ∩
        {q : (Fin n → ℝ) ×
            ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d))) |
          τ_fn q.2.1 q.2.2 ≤
            ‖(n : ℝ)⁻¹ • ∑ i : Fin n,
              q.1 i • (rankOneOuterMatrix (q.2.1 i) - rankOneOuterMatrix (q.2.2 i))‖}) := rfl
    rw [hK_eq]
    refine (hB_meas.preimage (measurable_fst.comp measurable_snd)).inter
      ((hB_meas.preimage (measurable_snd.comp measurable_snd)).inter ?_)
    have hS_cont : Continuous fun q : (Fin n → ℝ) ×
        ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d))) ↦
        ‖S_mat q.2.1 q.2.2‖ := by
      dsimp only [S_mat]
      exact continuous_norm.comp (((continuous_rankOneOuterMean.comp
        (continuous_fst.comp continuous_snd)).add
          (continuous_rankOneOuterMean.comp (continuous_snd.comp continuous_snd))).const_smul
            (2⁻¹ : ℝ))
    have hτ_cont : Continuous fun q : (Fin n → ℝ) ×
        ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d))) ↦
        τ_fn q.2.1 q.2.2 :=
      continuous_const.max (continuous_const.mul ((hS_cont.sub continuous_const).sub
        continuous_const))
    have hrad_cont : Continuous fun q : (Fin n → ℝ) ×
        ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d))) ↦
        ‖(n : ℝ)⁻¹ • ∑ i : Fin n,
          q.1 i • (rankOneOuterMatrix (q.2.1 i) - rankOneOuterMatrix (q.2.2 i))‖ := by
      have hterm : ∀ i : Fin n, Continuous fun q : (Fin n → ℝ) ×
          ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d))) ↦
          q.1 i • (rankOneOuterMatrix (q.2.1 i) - rankOneOuterMatrix (q.2.2 i)) := fun i ↦
        ((continuous_apply i).comp continuous_fst).smul
          ((continuous_rankOneOuterMatrix.comp
            ((continuous_apply i).comp (continuous_fst.comp continuous_snd))).sub
            (continuous_rankOneOuterMatrix.comp
              ((continuous_apply i).comp (continuous_snd.comp continuous_snd))))
      fun_prop
    exact measurableSet_le hτ_cont.measurable hrad_cont.measurable
  have hH_le_K : (Pn.prod Pn).real H_sym ≤ (Pn_rad.prod (Pn.prod Pn)).real K_set := by
    have hprod_left : (Pn_rad.prod (Pn.prod Pn)).real K_set =
        ∫ ε, (Pn.prod Pn).real (Prod.mk ε ⁻¹' K_set) ∂Pn_rad := by
      rw [Measure.real_def, Measure.prod_apply hK_meas,
        ← integral_toReal (Measurable.aemeasurable (measurable_measure_prodMk_left hK_meas))
          (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
      rfl
    rw [hprod_left]
    have hconst_int : Integrable (fun _ : Fin n → ℝ ↦ (Pn.prod Pn).real H_sym) Pn_rad :=
      integrable_const _
    have hslice_int : Integrable (fun ε ↦ (Pn.prod Pn).real (Prod.mk ε ⁻¹' K_set)) Pn_rad :=
      Integrable.of_bound
        ((ENNReal.measurable_toReal.comp
          (measurable_measure_prodMk_left hK_meas)).aestronglyMeasurable) 1
        (ae_of_all _ fun _ ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    have hae_le : ∀ᵐ ε ∂Pn_rad,
        (Pn.prod Pn).real H_sym ≤ (Pn.prod Pn).real (Prod.mk ε ⁻¹' K_set) := by
      filter_upwards [hrad_all] with ε hε
      have hmp_real : (Pn.prod Pn).real H_sym = (Pn.prod Pn).real (swapSign ε ⁻¹' H_sym) := by
        rw [Measure.real_def, Measure.real_def,
          (hswap_mp ε).measure_preimage hH_meas.nullMeasurableSet]
      rw [hmp_real]
      refine measureReal_mono fun p hp ↦ ?_
      have hp' := (hH_swap ε p hε).mp hp
      exact ⟨hp'.1, hp'.2.1, hp'.2.2.le⟩
    simpa using integral_mono_ae hconst_int hslice_int hae_le
  let rhs_val : ℝ :=
    4 * (min n d : ℝ) * Real.exp (-((n : ℝ) * u ^ 2) / (38 * M ^ 2 * (σ ^ 2 + u)))
  have hK_right : (Pn_rad.prod (Pn.prod Pn)).real K_set ≤ rhs_val := by
    have hswap_prod : (Pn_rad.prod (Pn.prod Pn)).real K_set =
        ∫ p, Pn_rad.real {ε | (ε, p) ∈ K_set} ∂(Pn.prod Pn) := by
      rw [Measure.real_def, Measure.prod_apply_symm hK_meas,
        ← integral_toReal (Measurable.aemeasurable (measurable_measure_prodMk_right hK_meas))
          (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
      rfl
    rw [hswap_prod]
    have hf_int : Integrable (fun p ↦ Pn_rad.real {ε | (ε, p) ∈ K_set}) (Pn.prod Pn) :=
      Integrable.of_bound
        ((ENNReal.measurable_toReal.comp
          (measurable_measure_prodMk_right hK_meas)).aestronglyMeasurable) 1
        (ae_of_all _ fun _ ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    refine (integral_mono hf_int (integrable_const rhs_val) fun p ↦ ?_).trans_eq (by simp)
    by_cases hpB : p.1 ∈ B_norm ∧ p.2 ∈ B_norm
    · have hset_eq : {ε : Fin n → ℝ | (ε, p) ∈ K_set} =
          {ε : Fin n → ℝ | τ_fn p.1 p.2 ≤
            ‖(n : ℝ)⁻¹ • ∑ i : Fin n,
              ε i • (rankOneOuterMatrix (p.1 i) - rankOneOuterMatrix (p.2 i))‖} := by
        ext ε; simp [K_set, hpB]
      rw [hset_eq]
      let τ : ℝ := τ_fn p.1 p.2
      have hτ_ge : 3 * u / 4 ≤ τ := le_max_left _ _
      have hτ_pos : 0 < τ := by positivity
      let S_op : ℝ := σ ^ 2 + 10 * τ / 3
      have hS_op_nn : 0 ≤ S_op := by positivity
      have hS_norm_le : ‖S_mat p.1 p.2‖ ≤ S_op := by
        have hmax : (2⁻¹ : ℝ) * (‖S_mat p.1 p.2‖ - σ ^ 2 - u) ≤ τ := le_max_right _ _
        dsimp only [S_op]
        linarith
      have hpool : ∀ v : EuclideanSpace ℝ (Fin d),
          (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, (⟪p.1 i, v⟫ ^ 2 + ⟪p.2 i, v⟫ ^ 2) ≤ S_op * ‖v‖ ^ 2 :=
        fun v ↦ by
          rw [inner_half_add_rankOneOuterMean]
          exact (le_abs_self _).trans
            ((abs_inner_toEuclideanLin_le_norm (S_mat p.1 p.2) v).trans
              (mul_le_mul_of_nonneg_right hS_norm_le (sq_nonneg ‖v‖)))
      have hrad := rademacher_rankOne_diff_tail hn hd p.1 p.2 hM hpB.1 hpB.2 hS_op_nn hτ_pos hpool
      refine hrad.trans ?_
      dsimp only [rhs_val]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hden1 : 0 < M ^ 2 * (4 * S_op + τ / 3) := by positivity
      have hden2 : 0 < 38 * M ^ 2 * (σ ^ 2 + u) := by positivity
      rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ hden2 hden1]
      dsimp only [S_op]
      have hcore : u ^ 2 * (12 * σ ^ 2 + 41 * τ) ≤ 57 * τ ^ 2 * (σ ^ 2 + u) := by
        have hd1 : 0 ≤ τ - 3 * u / 4 := by linarith
        nlinarith [sq_nonneg σ, mul_nonneg (sq_nonneg σ) hd1,
          mul_nonneg hd1 hd1, mul_nonneg (by positivity : 0 ≤ u) hd1]
      have hmul := mul_le_mul_of_nonneg_left hcore (by positivity : 0 ≤ (n : ℝ) * M ^ 2 / 3)
      linarith
    · have hempty : {ε : Fin n → ℝ | (ε, p) ∈ K_set} = ∅ := by
        ext ε
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, K_set]
        rintro ⟨h1, h2, _⟩
        exact hpB ⟨h1, h2⟩
      rw [hempty, measureReal_empty]
      dsimp only [rhs_val]; positivity
  exact hH_le_K.trans hK_right


end GhostSymmetrizationAndInduction

end ProbabilityTheory
