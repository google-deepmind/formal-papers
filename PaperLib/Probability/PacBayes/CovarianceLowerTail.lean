module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.Probability.PacBayes.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Basic
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Sample-Covariance Lower Tails under Marginal `L⁴`–`L²` Hypercontractivity

Uniform non-asymptotic lower-tail concentration for empirical second-moment quadratic forms
`(n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i ω, v⟫ ^ 2` on `EuclideanSpace ℝ (Fin d)` via Gaussian PAC-Bayes
variational bounds on symmetrized truncated directional squares (Oliveira 2016):

1. **Symmetrized quadratic truncation and isotropic fourth-moment norm bounds**:
   `ProbabilityTheory.half_min_add_sq_add_min_sub_sq_le` bounds symmetrized shifts inside a concave
   quadratic truncation, and
   `ProbabilityTheory.integral_norm_pow_four_le_of_isotropic_fourth_moment` controls fourth
   Euclidean norm moments from coordinate fourth moments.
2. **Uniform sample-covariance lower tail for general (possibly singular) covariance laws**:
   combining Gaussian Donsker–Varadhan smoothing over `Q_u = 𝒩(u, r⁻¹ I_r)`, importance-weighted
   Bernstein control of the Gaussian truncation remainder, and spectral whitening on the positive
   eigenspace yields `ProbabilityTheory.oliveira_sampleCov_lower_tail_pi`,
   `ProbabilityTheory.oliveira_sampleCov_lower_tail`, and
   `ProbabilityTheory.oliveira_sampleCov_lower_tail_linear`.
3. **Planar spiky sharpness witness**:
   `ProbabilityTheory.exists_fin_two_spiky_lowerTail_counterexample` exhibits a centered isotropic
   law on `EuclideanSpace ℝ (Fin 2)` with bounded support and directional fourth moment `2 * n`
   whose empirical covariance is singular with probability at least `1 / 2`, demonstrating necessity
   of bounded `L⁴`–`L²` moment ratios.

## Main declarations

* `ProbabilityTheory.half_min_add_sq_add_min_sub_sq_le`
* `ProbabilityTheory.integral_norm_pow_four_le_of_isotropic_fourth_moment`
* `ProbabilityTheory.oliveira_sampleCov_lower_tail_pi`
* `ProbabilityTheory.oliveira_sampleCov_lower_tail`
* `ProbabilityTheory.oliveira_sampleCov_lower_tail_linear`
* `ProbabilityTheory.exists_fin_two_spiky_lowerTail_counterexample`

## References

* Tomas Vaškevičius, Nikita Zhivotovskiy, *Suboptimality of Constrained Least Squares and
  Improvements via Non-Linear Predictors*, arXiv:2009.09304 (2020) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section

open Filter Finset InformationTheory MeasureTheory Real Set Topology
open scoped BigOperators ENNReal MatrixOrder NNReal ProbabilityTheory RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Symmetrized Quadratic Truncation and Truncated Exponential Moments -/

section SampleCovarianceLowerTail

private lemma integrable_of_nonneg_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {B : ℝ}
    (h0 : ∀ x, 0 ≤ f x) (hB : ∀ x, f x ≤ B) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun x ↦ (Real.norm_of_nonneg (h0 x)).trans_le (hB x))

private def outerMat {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.vecMulVec u.ofLp u.ofLp

private lemma isSymm_outerMat {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    (outerMat u).IsSymm := by
  ext j k; simp [outerMat, Matrix.transpose_apply, Matrix.vecMulVec_apply, mul_comm]

private lemma inner_toEuclideanLin_outerMat {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, (outerMat u).toEuclideanLin v⟫ = ⟪u, v⟫ ^ 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, outerMat, Matrix.vecMulVec_apply, sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Symmetrized quadratic truncation inequality**: for all `a b T : ℝ`,
`2⁻¹ * min ((a + b) ^ 2) T + 2⁻¹ * min ((a - b) ^ 2) T ≤ a ^ 2 + min (b ^ 2) T`. -/
theorem half_min_add_sq_add_min_sub_sq_le (a b T : ℝ) :
    2⁻¹ * min ((a + b) ^ 2) T + 2⁻¹ * min ((a - b) ^ 2) T ≤ a ^ 2 + min (b ^ 2) T := by
  by_cases hb : b ^ 2 ≤ T
  · rw [min_eq_left hb]; linarith [min_le_left ((a + b) ^ 2) T, min_le_left ((a - b) ^ 2) T]
  · rw [min_eq_right (le_of_not_ge hb)]
    nlinarith [sq_nonneg a, min_le_right ((a + b) ^ 2) T, min_le_right ((a - b) ^ 2) T]

private lemma sub_min_le_sq_div_four {y T : ℝ} (hT : 0 < T) :
    y - min y T ≤ y ^ 2 / (4 * T) := by
  by_cases h : y ≤ T
  · rw [min_eq_left h, sub_self]; positivity
  · rw [min_eq_right (le_of_not_ge h), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (y - 2 * T)]

private lemma exp_neg_le_one_sub_add_sq_div_two {w : ℝ} (hw : 0 ≤ w) :
    Real.exp (-w) ≤ (1 - w) + (w ^ 2 / 2) := by
  linarith [Real.exp_le_one_add_add_sq_div_of_le (c := 0) (by linarith : -w ≤ 0) le_rfl
    (by norm_num : (0 : ℝ) < 3)]

private lemma norm_pow_four_le_card_mul_sum_pow_four {r : ℕ} (z : EuclideanSpace ℝ (Fin r)) :
    ‖z‖ ^ 4 ≤ (r : ℝ) * ∑ j : Fin r, (z.ofLp j) ^ 4 := by
  have hnorm2 : ‖z‖ ^ 2 = ∑ j : Fin r, 1 * (z.ofLp j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  rw [show ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 by ring, hnorm2]
  have hcs : (∑ j : Fin r, 1 * (z.ofLp j) ^ 2) ^ 2 ≤
      (∑ _ : Fin r, (1 : ℝ)) * ∑ j : Fin r, (z.ofLp j) ^ 4 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (fun _ _ ↦ zero_le_one)
      (fun _ _ ↦ by positivity) (fun _ _ ↦ le_of_eq (by ring))
  simpa [Finset.sum_const, Finset.card_fin] using hcs

private lemma memLp_two_of_memLp_four {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] (hP : MemLp id 4 P) :
    MemLp id 2 P :=
  hP.mono_exponent (by norm_num)

private lemma integrable_inner_sq_of_memLp_two {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : MemLp id 2 P)
    (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, v⟫ ^ 2) P := by
  simpa only [innerSL_apply_apply, id_eq, real_inner_comm v] using
    (hP.continuousLinearMap_comp (innerSL ℝ v)).integrable_sq

private lemma integrable_inner_pow_four_of_memLp_four {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d))}
    (hP : MemLp id 4 P) (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, v⟫ ^ 4) P := by
  have hnorm4 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 4) P := by
    simpa only [id_eq] using hP.integrable_norm_pow (p := (4 : ℕ)) (by decide)
  refine (hnorm4.mul_const (‖v‖ ^ 4)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  calc ⟪x, v⟫ ^ 4 = |⟪x, v⟫| ^ 4 := by
        rw [show ⟪x, v⟫ ^ 4 = (⟪x, v⟫ ^ 2) ^ 2 by ring,
          show |⟪x, v⟫| ^ 4 = (|⟪x, v⟫| ^ 2) ^ 2 by ring, sq_abs]
    _ ≤ (‖x‖ * ‖v‖) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x v) 4
    _ = ‖x‖ ^ 4 * ‖v‖ ^ 4 := mul_pow _ _ 4

/-- **Isotropic fourth-moment norm bound**: if `P_Z` on `EuclideanSpace ℝ (Fin r)` has finite fourth
moment (`MemLp id 4 P_Z`) and coordinate fourth moments bounded by `c` (`0 ≤ c`), then
`∫ z, ‖z‖ ^ 4 ∂P_Z ≤ c * r ^ 2`. -/
theorem integral_norm_pow_four_le_of_isotropic_fourth_moment {r : ℕ}
    {P_Z : Measure (EuclideanSpace ℝ (Fin r))}
    (hZ_lp : MemLp id 4 P_Z) {c : ℝ} (_hc : 0 ≤ c)
    (hcoord : ∀ j : Fin r, ∫ z, (z.ofLp j) ^ 4 ∂P_Z ≤ c) :
    ∫ z, ‖z‖ ^ 4 ∂P_Z ≤ c * (r : ℝ) ^ 2 := by
  have hnorm4 : Integrable (fun z : EuclideanSpace ℝ (Fin r) ↦ ‖z‖ ^ 4) P_Z := by
    simpa only [id_eq] using hZ_lp.integrable_norm_pow (p := (4 : ℕ)) (by decide)
  have hj_int : ∀ j : Fin r, Integrable (fun z : EuclideanSpace ℝ (Fin r) ↦ (z.ofLp j) ^ 4) P_Z :=
    fun j ↦ by
      rw [show (fun z : EuclideanSpace ℝ (Fin r) ↦ (z.ofLp j) ^ 4) =
          fun z ↦ ⟪z, EuclideanSpace.single j (1 : ℝ)⟫ ^ 4 by
        ext z; simp]
      exact integrable_inner_pow_four_of_memLp_four hZ_lp _
  calc ∫ z, ‖z‖ ^ 4 ∂P_Z
      ≤ ∫ z, ((r : ℝ) * ∑ j : Fin r, (z.ofLp j) ^ 4) ∂P_Z :=
        integral_mono hnorm4 ((integrable_finsetSum Finset.univ fun j _ ↦ hj_int j).const_mul _)
          norm_pow_four_le_card_mul_sum_pow_four
    _ = (r : ℝ) * ∑ j : Fin r, ∫ z, (z.ofLp j) ^ 4 ∂P_Z := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hj_int j]
    _ ≤ (r : ℝ) * ∑ _ : Fin r, c :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hcoord j) (Nat.cast_nonneg r)
    _ = c * (r : ℝ) ^ 2 := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

private lemma multivariateGaussian_smul_one_eq_map_stdGaussian {r : ℕ}
    (u : EuclideanSpace ℝ (Fin r)) {β : ℝ} (hβ : 0 ≤ β) :
    multivariateGaussian u (β • (1 : Matrix (Fin r) (Fin r) ℝ)) =
      (stdGaussian (EuclideanSpace ℝ (Fin r))).map (fun g ↦ u + Real.sqrt β • g) := by
  have hsqrt : CFC.sqrt (β • (1 : Matrix (Fin r) (Fin r) ℝ)) =
      Real.sqrt β • (1 : Matrix (Fin r) (Fin r) ℝ) :=
    (CFC.sqrt_eq_iff _ _ (Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one.smul hβ))
      (Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one.smul (Real.sqrt_nonneg β)))).mpr
      (by rw [smul_mul_smul_comm, one_mul, Real.mul_self_sqrt hβ])
  rw [multivariateGaussian, hsqrt]; congr 1; ext g i; simp

private lemma integral_min_sq_multivariateGaussian_le {r : ℕ}
    (z u : EuclideanSpace ℝ (Fin r)) {β T : ℝ} (hβ : 0 ≤ β) (hT : 0 ≤ T) :
    ∫ θ, min (⟪z, θ⟫ ^ 2) T ∂multivariateGaussian u (β • (1 : Matrix (Fin r) (Fin r) ℝ)) ≤
      ⟪z, u⟫ ^ 2 +
        ∫ g, min (β * ⟪z, g⟫ ^ 2) T ∂stdGaussian (EuclideanSpace ℝ (Fin r)) := by
  let γ : Measure (EuclideanSpace ℝ (Fin r)) := stdGaussian (EuclideanSpace ℝ (Fin r))
  rw [multivariateGaussian_smul_one_eq_map_stdGaussian u hβ,
    integral_map (Measurable.aemeasurable (by fun_prop))
      (Continuous.aestronglyMeasurable (by fun_prop))]
  have hneg : γ.map (fun g : EuclideanSpace ℝ (Fin r) ↦ -g) = γ :=
    IsGaussian.map_neg_eq_self γ integral_id_stdGaussian
  let fpos : EuclideanSpace ℝ (Fin r) → ℝ := fun g ↦ min (⟪z, u + Real.sqrt β • g⟫ ^ 2) T
  let fneg : EuclideanSpace ℝ (Fin r) → ℝ := fun g ↦ min (⟪z, u + Real.sqrt β • (-g)⟫ ^ 2) T
  have hfpos_cont : Continuous fpos := by
    change Continuous (fun g : EuclideanSpace ℝ (Fin r) ↦ min (⟪z, u + Real.sqrt β • g⟫ ^ 2) T)
    fun_prop
  have hfneg_cont : Continuous fneg := by
    change Continuous (fun g : EuclideanSpace ℝ (Fin r) ↦ min (⟪z, u + Real.sqrt β • (-g)⟫ ^ 2) T)
    fun_prop
  have hfpos_int := integrable_of_nonneg_le hfpos_cont.measurable
    (fun _ ↦ le_min (sq_nonneg _) hT) (fun _ ↦ min_le_right _ _) (μ := γ)
  have hfneg_int := integrable_of_nonneg_le hfneg_cont.measurable
    (fun _ ↦ le_min (sq_nonneg _) hT) (fun _ ↦ min_le_right _ _) (μ := γ)
  have heq_neg : ∫ g, fneg g ∂γ = ∫ g, fpos g ∂γ :=
    (integral_map measurable_neg.aemeasurable hfpos_cont.aestronglyMeasurable).symm.trans
      (by rw [hneg])
  have havg : ∫ g, fpos g ∂γ = ∫ g, (2⁻¹ * fpos g + 2⁻¹ * fneg g) ∂γ := by
    rw [integral_add (hfpos_int.const_mul _) (hfneg_int.const_mul _),
      integral_const_mul, integral_const_mul, heq_neg]; ring
  have hmin_int := integrable_of_nonneg_le (f := fun g : EuclideanSpace ℝ (Fin r) ↦
      min (β * ⟪z, g⟫ ^ 2) T) (by fun_prop)
    (fun _ ↦ le_min (by positivity) hT) (fun _ ↦ min_le_right _ _) (μ := γ)
  change ∫ g, fpos g ∂γ ≤ _
  rw [havg]
  calc ∫ g, (2⁻¹ * fpos g + 2⁻¹ * fneg g) ∂γ
      ≤ ∫ g, (⟪z, u⟫ ^ 2 + min (β * ⟪z, g⟫ ^ 2) T) ∂γ := by
        refine integral_mono ((hfpos_int.const_mul _).add (hfneg_int.const_mul _))
          ((integrable_const _).add hmin_int) fun g ↦ ?_
        dsimp only [fpos, fneg]
        rw [inner_add_right, real_inner_smul_right, inner_add_right, smul_neg, inner_neg_right,
          real_inner_smul_right, ← sub_eq_add_neg,
          ← show (Real.sqrt β * ⟪z, g⟫) ^ 2 = β * ⟪z, g⟫ ^ 2 by rw [mul_pow, Real.sq_sqrt hβ]]
        exact half_min_add_sq_add_min_sub_sq_le _ _ _
    _ = ⟪z, u⟫ ^ 2 + ∫ g, min (β * ⟪z, g⟫ ^ 2) T ∂γ := by
        rw [integral_add (integrable_const _) hmin_int, integral_const, probReal_univ, one_smul]

private lemma integral_inner_sq_stdGaussian {r : ℕ} (z : EuclideanSpace ℝ (Fin r)) :
    ∫ g : EuclideanSpace ℝ (Fin r), ⟪z, g⟫ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin r)) =
      ‖z‖ ^ 2 := by
  have h := InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add
    (P := stdGaussian (EuclideanSpace ℝ (Fin r))) IsGaussian.memLp_two_id
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_outerMat z)) 0
  have hcov : TauCeti.covMatrix (stdGaussian (EuclideanSpace ℝ (Fin r))) = 1 := by
    rw [← multivariateGaussian_zero_one,
      TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one]
  have htr : (outerMat z * 1).trace = ‖z‖ ^ 2 := by
    rw [Matrix.mul_one, Matrix.trace, EuclideanSpace.norm_sq_eq]
    simp [Matrix.diag, outerMat, Matrix.vecMulVec_apply, Real.norm_eq_abs, sq]
  simp only [sub_zero, inner_toEuclideanLin_outerMat, hcov, htr, integral_id_stdGaussian,
    map_zero, inner_zero_right, add_zero] at h
  exact h

private lemma integrable_and_integral_norm_pow_four_multivariateGaussian_le {r : ℕ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin r)} (hu : ‖u‖ = 1) :
    let Q := multivariateGaussian u ((r : ℝ)⁻¹ • (1 : Matrix (Fin r) (Fin r) ℝ))
    Integrable (fun θ ↦ ‖θ‖ ^ 4) Q ∧ ∫ θ, ‖θ‖ ^ 4 ∂Q ≤ 32 := by
  intro Q
  let β : ℝ := (r : ℝ)⁻¹
  have hβ_pos : 0 < β := inv_pos.mpr (Nat.cast_pos.mpr hr)
  let γ : Measure (EuclideanSpace ℝ (Fin r)) := stdGaussian (EuclideanSpace ℝ (Fin r))
  have hγ_lp4 : MemLp id 4 γ := IsGaussian.memLp_id γ 4 (by simp)
  have hQ_int : Integrable (fun θ : EuclideanSpace ℝ (Fin r) ↦ ‖θ‖ ^ 4) Q := by
    simpa only [id_eq] using (IsGaussian.memLp_id Q 4 (by simp)).integrable_norm_pow
      (p := (4 : ℕ)) (by decide)
  have hγ_int : Integrable (fun g : EuclideanSpace ℝ (Fin r) ↦ ‖g‖ ^ 4) γ := by
    simpa only [id_eq] using hγ_lp4.integrable_norm_pow (p := (4 : ℕ)) (by decide)
  have hγ_coord : ∀ j : Fin r, ∫ g : EuclideanSpace ℝ (Fin r), (g.ofLp j) ^ 4 ∂γ = 3 := fun j ↦ by
    dsimp only [γ]
    rw [(map_pi_eq_stdGaussian (ι := Fin r)).symm,
      integral_map (Measurable.aemeasurable (by fun_prop))
        (Continuous.aestronglyMeasurable (by fun_prop))]
    have hlaw : HasLaw (fun x : Fin r → ℝ ↦ x j) (gaussianReal 0 1)
        (Measure.pi fun _ : Fin r ↦ gaussianReal 0 1) :=
      (measurePreserving_eval (fun _ : Fin r ↦ gaussianReal 0 1) j).hasLaw
    rw [show (fun x : Fin r → ℝ ↦ ((WithLp.toLp 2 x).ofLp j) ^ 4) =
        (fun t : ℝ ↦ (t - 0) ^ 4) ∘ (fun x : Fin r → ℝ ↦ x j) by ext x; simp,
      hlaw.integral_comp (Continuous.aestronglyMeasurable (by fun_prop)),
      TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1]
    norm_num
  have hγ_bd : ∫ g, ‖g‖ ^ 4 ∂γ ≤ 3 * (r : ℝ) ^ 2 :=
    integral_norm_pow_four_le_of_isotropic_fourth_moment hγ_lp4 (by norm_num)
      fun j ↦ (hγ_coord j).le
  refine ⟨hQ_int, ?_⟩
  have hQ_eq : Q = γ.map (fun g ↦ u + Real.sqrt β • g) :=
    multivariateGaussian_smul_one_eq_map_stdGaussian u hβ_pos.le
  have hpt : ∀ g : EuclideanSpace ℝ (Fin r),
      ‖u + Real.sqrt β • g‖ ^ 4 ≤ 8 * ‖u‖ ^ 4 + 8 * β ^ 2 * ‖g‖ ^ 4 := fun g ↦ by
    have htri : ‖u + Real.sqrt β • g‖ ≤ ‖u‖ + Real.sqrt β * ‖g‖ :=
      (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg β)])
    have hsq1 : (‖u‖ + Real.sqrt β * ‖g‖) ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * β * ‖g‖ ^ 2 := by
      have h : (Real.sqrt β * ‖g‖) ^ 2 = β * ‖g‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hβ_pos.le]
      nlinarith [sq_nonneg (‖u‖ - Real.sqrt β * ‖g‖)]
    calc ‖u + Real.sqrt β • g‖ ^ 4
        ≤ ((‖u‖ + Real.sqrt β * ‖g‖) ^ 2) ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _) htri 4).trans_eq (by ring)
      _ ≤ (2 * ‖u‖ ^ 2 + 2 * β * ‖g‖ ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hsq1 2
      _ ≤ 8 * ‖u‖ ^ 4 + 8 * β ^ 2 * ‖g‖ ^ 4 := by
          nlinarith [sq_nonneg (2 * ‖u‖ ^ 2 - 2 * β * ‖g‖ ^ 2)]
  have hcomp_int : Integrable (fun g : EuclideanSpace ℝ (Fin r) ↦ ‖u + Real.sqrt β • g‖ ^ 4) γ :=
    (integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop))
      (Measurable.aemeasurable (by fun_prop))).mp (hQ_eq ▸ hQ_int)
  rw [hQ_eq, integral_map (Measurable.aemeasurable (by fun_prop))
    (Continuous.aestronglyMeasurable (by fun_prop))]
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  calc ∫ g, ‖u + Real.sqrt β • g‖ ^ 4 ∂γ
      ≤ ∫ g, (8 * ‖u‖ ^ 4 + 8 * β ^ 2 * ‖g‖ ^ 4) ∂γ :=
        integral_mono hcomp_int ((integrable_const _).add (hγ_int.const_mul _)) hpt
    _ = 8 * ‖u‖ ^ 4 + 8 * β ^ 2 * ∫ g, ‖g‖ ^ 4 ∂γ := by
        rw [integral_add (integrable_const _) (hγ_int.const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul]
    _ ≤ 8 * 1 ^ 4 + 8 * β ^ 2 * (3 * (r : ℝ) ^ 2) := by rw [hu]; gcongr
    _ = 32 := by dsimp only [β]; field_simp [hr_ne]; norm_num

private lemma integral_exp_trunc_quadForm_pi_le_one {r n : ℕ} (hn : 0 < n)
    {P_Z : Measure (EuclideanSpace ℝ (Fin r))} [IsProbabilityMeasure P_Z]
    (hZ_lp : MemLp id 4 P_Z)
    (hZ_iso : ∀ u : EuclideanSpace ℝ (Fin r), ∫ z, ⟪z, u⟫ ^ 2 ∂P_Z = ‖u‖ ^ 2)
    {c : ℝ} (_hc : 1 ≤ c)
    (hZ_l4 : ∀ u : EuclideanSpace ℝ (Fin r), ∫ z, ⟪z, u⟫ ^ 4 ∂P_Z ≤ c * ‖u‖ ^ 4)
    {lam T : ℝ} (hlam : 0 < lam) (hT : 0 < T) (θ : EuclideanSpace ℝ (Fin r)) :
    let α : ℝ := lam * c / (4 * T) + lam ^ 2 * c / (2 * (n : ℝ))
    ∫ z : Fin n → EuclideanSpace ℝ (Fin r),
      Real.exp (lam * ‖θ‖ ^ 2 - α * ‖θ‖ ^ 4 -
        (lam / (n : ℝ)) * ∑ i : Fin n, min (⟪z i, θ⟫ ^ 2) T)
      ∂(Measure.pi fun _ : Fin n ↦ P_Z) ≤ 1 := by
  intro α
  let Pn : Measure (Fin n → EuclideanSpace ℝ (Fin r)) := Measure.pi fun _ : Fin n ↦ P_Z
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hsingle : ∫ z, Real.exp (-(lam / (n : ℝ)) * min (⟪z, θ⟫ ^ 2) T) ∂P_Z ≤
      Real.exp (-(lam / (n : ℝ)) * ‖θ‖ ^ 2 + (α / (n : ℝ)) * ‖θ‖ ^ 4) := by
    let h : EuclideanSpace ℝ (Fin r) → ℝ := fun z ↦ min (⟪z, θ⟫ ^ 2) T
    have hh_cont : Continuous h := by
      change Continuous (fun z : EuclideanSpace ℝ (Fin r) ↦ min (⟪z, θ⟫ ^ 2) T); fun_prop
    have hh_nn : ∀ z, 0 ≤ h z := fun _ ↦ le_min (sq_nonneg _) hT.le
    have hh_bdd : ∀ z, h z ≤ T := fun _ ↦ min_le_right _ _
    have hh_int := integrable_of_nonneg_le hh_cont.measurable hh_nn hh_bdd (μ := P_Z)
    have hh2_int := integrable_of_nonneg_le (hh_cont.pow 2).measurable (fun _ ↦ sq_nonneg _)
      (fun z ↦ pow_le_pow_left₀ (hh_nn z) (hh_bdd z) 2) (μ := P_Z)
    have hexp_int := integrable_of_nonneg_le
      (Real.continuous_exp.comp (continuous_const.mul hh_cont)).measurable
      (fun _ ↦ (Real.exp_pos _).le)
      (fun z ↦ Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (div_nonneg hlam.le hn_pos.le)) (hh_nn z))) (μ := P_Z)
    have hq2_int := integrable_inner_sq_of_memLp_two (memLp_two_of_memLp_four hZ_lp) θ
    have hq4_int := integrable_inner_pow_four_of_memLp_four hZ_lp θ
    have hmin_ge : ‖θ‖ ^ 2 - c * ‖θ‖ ^ 4 / (4 * T) ≤ ∫ z, h z ∂P_Z := by
      have hsub_le : ∫ z, (⟪z, θ⟫ ^ 2 - h z) ∂P_Z ≤ c * ‖θ‖ ^ 4 / (4 * T) :=
        (integral_mono (hq2_int.sub hh_int) (hq4_int.div_const _) fun z ↦
          (sub_min_le_sq_div_four (y := ⟪z, θ⟫ ^ 2) hT).trans_eq (by ring)).trans
          ((integral_div _ _).trans_le (div_le_div_of_nonneg_right (hZ_l4 θ) (by positivity)))
      rw [integral_sub hq2_int hh_int, hZ_iso θ] at hsub_le; linarith
    have hh2_le : ∫ z, (h z) ^ 2 ∂P_Z ≤ c * ‖θ‖ ^ 4 :=
      (integral_mono hh2_int hq4_int fun z ↦
        (pow_le_pow_left₀ (hh_nn z) (min_le_left _ _) 2).trans_eq (by ring)).trans (hZ_l4 θ)
    let s : ℝ := lam / (n : ℝ)
    have hs_pos : 0 < s := div_pos hlam hn_pos
    have h1_int : Integrable (fun z ↦ 1 - s * h z) P_Z :=
      (integrable_const (1 : ℝ)).sub (hh_int.const_mul s)
    have h2_int : Integrable (fun z ↦ (s ^ 2 / 2) * (h z) ^ 2) P_Z :=
      hh2_int.const_mul (s ^ 2 / 2)
    calc ∫ z, Real.exp (-s * h z) ∂P_Z
        ≤ ∫ z, ((1 - s * h z) + (s ^ 2 / 2) * (h z) ^ 2) ∂P_Z :=
          integral_mono hexp_int (h1_int.add h2_int) fun z ↦ by
            rw [show -s * h z = -(s * h z) by ring]
            linarith [exp_neg_le_one_sub_add_sq_div_two (mul_nonneg hs_pos.le (hh_nn z)),
              show (s * h z) ^ 2 / 2 = (s ^ 2 / 2) * (h z) ^ 2 by ring]
      _ = 1 - s * (∫ z, h z ∂P_Z) + (s ^ 2 / 2) * (∫ z, (h z) ^ 2 ∂P_Z) := by
          rw [integral_add h1_int h2_int,
            integral_sub (integrable_const (1 : ℝ)) (hh_int.const_mul s),
            integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
      _ ≤ 1 - s * (‖θ‖ ^ 2 - c * ‖θ‖ ^ 4 / (4 * T)) + (s ^ 2 / 2) * (c * ‖θ‖ ^ 4) := by
          linarith [mul_le_mul_of_nonneg_left hmin_ge hs_pos.le,
            mul_le_mul_of_nonneg_left hh2_le (by positivity : 0 ≤ s ^ 2 / 2)]
      _ = 1 + (-(lam / (n : ℝ)) * ‖θ‖ ^ 2 + (α / (n : ℝ)) * ‖θ‖ ^ 4) := by
          dsimp only [s, α]; field_simp [hn_ne, hT.ne']; ring
      _ ≤ Real.exp (-(lam / (n : ℝ)) * ‖θ‖ ^ 2 + (α / (n : ℝ)) * ‖θ‖ ^ 4) := by
          linarith [Real.add_one_le_exp (-(lam / (n : ℝ)) * ‖θ‖ ^ 2 + (α / (n : ℝ)) * ‖θ‖ ^ 4)]
  let φ : EuclideanSpace ℝ (Fin r) → ℝ := fun x ↦ -min (⟪x, θ⟫ ^ 2) T
  have hφ_meas : Measurable φ := by dsimp only [φ]; fun_prop
  let Y : Fin n → (Fin n → EuclideanSpace ℝ (Fin r)) → ℝ := fun i z ↦ φ (z i)
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ hφ_meas.comp (measurable_pi_apply i)
  have hind : iIndepFun Y Pn :=
    (iIndepFun_pi (μ := fun _ : Fin n ↦ P_Z) (fun _ ↦ aemeasurable_id)).comp
      (fun _ ↦ φ) (fun _ ↦ hφ_meas)
  have hid : ∀ i : Fin n, IdentDistrib (Y i) φ Pn P_Z := fun i ↦
    ⟨(hY_meas i).aemeasurable, hφ_meas.aemeasurable,
      (Measure.map_map hφ_meas (measurable_pi_apply i)).symm.trans
        (by rw [(measurePreserving_eval (fun _ : Fin n ↦ P_Z) i).map_eq])⟩
  have hprod_le : mgf (∑ i : Fin n, Y i) Pn (lam / (n : ℝ)) ≤
      Real.exp (-lam * ‖θ‖ ^ 2 + α * ‖θ‖ ^ 4) := by
    rw [iIndepFun.mgf_sum hind hY_meas Finset.univ]
    calc ∏ i : Fin n, mgf (Y i) Pn (lam / (n : ℝ))
        ≤ ∏ _ : Fin n, Real.exp (-(lam / (n : ℝ)) * ‖θ‖ ^ 2 + (α / (n : ℝ)) * ‖θ‖ ^ 4) := by
          gcongr with i _
          · exact fun _ _ ↦ mgf_nonneg
          · rw [mgf_congr_of_identDistrib (Y i) φ (hid i)]
            simpa only [mgf, φ, mul_neg, neg_mul] using hsingle
      _ = Real.exp (-lam * ‖θ‖ ^ 2 + α * ‖θ‖ ^ 4) := by
          rw [Finset.prod_const, Finset.card_fin, ← exp_natCast_mul]; congr 1; field_simp [hn_ne]
  have hrew : (fun z : Fin n → EuclideanSpace ℝ (Fin r) ↦
      Real.exp (lam * ‖θ‖ ^ 2 - α * ‖θ‖ ^ 4 -
        (lam / (n : ℝ)) * ∑ i : Fin n, min (⟪z i, θ⟫ ^ 2) T)) =
      fun z ↦ Real.exp (lam * ‖θ‖ ^ 2 - α * ‖θ‖ ^ 4) *
        Real.exp ((lam / (n : ℝ)) * (∑ i : Fin n, Y i) z) := by
    ext z; rw [← Real.exp_add, Finset.sum_apply]; congr 1
    simp only [Y, φ, Finset.sum_neg_distrib]; ring
  rw [hrew, integral_const_mul]
  change Real.exp (lam * ‖θ‖ ^ 2 - α * ‖θ‖ ^ 4) * mgf (∑ i : Fin n, Y i) Pn (lam / (n : ℝ)) ≤ 1
  exact (mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add]; convert Real.exp_zero; ring)

/-! ### 2. Uniform Sample-Covariance Lower Tail via Gaussian PAC-Bayes Smoothing -/

private lemma oliveira_isotropic_lower_tail_pi {r n : ℕ} (hr : 0 < r) (hn : 0 < n)
    {P_Z : Measure (EuclideanSpace ℝ (Fin r))} [IsProbabilityMeasure P_Z]
    (hZ_lp : MemLp id 4 P_Z)
    (hZ_iso : ∀ u : EuclideanSpace ℝ (Fin r), ∫ z, ⟪z, u⟫ ^ 2 ∂P_Z = ‖u‖ ^ 2)
    {c : ℝ} (hc : 1 ≤ c)
    (hZ_l4 : ∀ u : EuclideanSpace ℝ (Fin r), ∫ z, ⟪z, u⟫ ^ 4 ∂P_Z ≤ c * ‖u‖ ^ 4)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ E : Set (Fin n → EuclideanSpace ℝ (Fin r)), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P_Z).real E ∧
      ∀ z ∈ E, ∀ u : EuclideanSpace ℝ (Fin r),
        (1 - 16 * Real.sqrt c *
            Real.sqrt (((r : ℝ) + 2 * Real.log (4 / δ)) / (n : ℝ))) * ‖u‖ ^ 2 ≤
          (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪z i, u⟫ ^ 2 := by
  let Pn : Measure (Fin n → EuclideanSpace ℝ (Fin r)) := Measure.pi fun _ : Fin n ↦ P_Z
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
  let L₀ : ℝ := Real.log (4 / δ)
  have hL₀_pos : 0 < L₀ := by
    have h4 : (4 : ℝ) ≤ 4 / δ := (le_div_iff₀ hδ0).mpr (by linarith)
    have hexp1 : Real.exp 1 < 4 / δ := by linarith [exp_le_one_add_add_sq (le_refl (1 : ℝ))]
    exact zero_lt_one.trans (by rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hexp1)
  let ε : ℝ := Real.sqrt (((r : ℝ) + 2 * L₀) / (n : ℝ))
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (by positivity)
  have hε_sq : ε ^ 2 = ((r : ℝ) + 2 * L₀) / (n : ℝ) := Real.sq_sqrt (by positivity)
  by_cases hreg : 1 ≤ 16 * Real.sqrt c * ε
  · refine ⟨Set.univ, MeasurableSet.univ, by rw [probReal_univ]; linarith, fun z _ u ↦ ?_⟩
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)).trans
      (mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  · push Not at hreg
    let β : ℝ := (r : ℝ)⁻¹
    have hβ_pos : 0 < β := inv_pos.mpr hr_pos
    let T : ℝ := Real.sqrt c / ε
    have hT_pos : 0 < T := div_pos hsc_pos hε_pos
    let lam : ℝ := (n : ℝ) * ε / (4 * Real.sqrt c)
    have hlam_pos : 0 < lam := div_pos (mul_pos hn_pos hε_pos) (mul_pos (by norm_num) hsc_pos)
    let α : ℝ := lam * c / (4 * T) + lam ^ 2 * c / (2 * (n : ℝ))
    have hα_pos : 0 < α := by positivity
    let S_cov : Matrix (Fin r) (Fin r) ℝ := β • 1
    have hS_pd : S_cov.PosDef := Matrix.PosDef.one.smul hβ_pos
    let P_prior : Measure (EuclideanSpace ℝ (Fin r)) := multivariateGaussian 0 S_cov
    let F : EuclideanSpace ℝ (Fin r) → (Fin n → EuclideanSpace ℝ (Fin r)) → ℝ :=
      fun θ z ↦ lam * ‖θ‖ ^ 2 - α * ‖θ‖ ^ 4 -
        (lam / (n : ℝ)) * ∑ i : Fin n, min (⟪z i, θ⟫ ^ 2) T
    have hF_meas : Measurable (Function.uncurry F) := by
      change Measurable fun p : EuclideanSpace ℝ (Fin r) × (Fin n → EuclideanSpace ℝ (Fin r)) ↦
        lam * ‖p.1‖ ^ 2 - α * ‖p.1‖ ^ 4 -
          (lam / (n : ℝ)) * ∑ i : Fin n, min (⟪p.2 i, p.1⟫ ^ 2) T
      refine ((measurable_const.mul (measurable_norm.comp measurable_fst |>.pow_const 2)).sub
        (measurable_const.mul (measurable_norm.comp measurable_fst |>.pow_const 4))).sub ?_
      exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
        (((Continuous.inner ((continuous_apply i).comp continuous_snd)
          continuous_fst).measurable.pow_const 2).min measurable_const))
    have hF_upper : ∀ θ z, F θ z ≤ lam ^ 2 / (4 * α) := fun θ z ↦ by
      have hmin_nn : 0 ≤ (lam / (n : ℝ)) * ∑ i : Fin n, min (⟪z i, θ⟫ ^ 2) T :=
        mul_nonneg (div_nonneg hlam_pos.le hn_pos.le)
          (Finset.sum_nonneg fun _ _ ↦ le_min (sq_nonneg _) hT_pos.le)
      have hquad : lam * ‖θ‖ ^ 2 - α * ‖θ‖ ^ 4 ≤ lam ^ 2 / (4 * α) :=
        (le_div_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (2 * α * ‖θ‖ ^ 2 - lam)])
      dsimp only [F]; linarith
    let g_exp : EuclideanSpace ℝ (Fin r) × (Fin n → EuclideanSpace ℝ (Fin r)) → ℝ :=
      fun p ↦ Real.exp (F p.1 p.2)
    have hg_int := integrable_of_nonneg_le (f := g_exp) hF_meas.exp
      (fun _ ↦ (Real.exp_pos _).le) (fun p ↦ Real.exp_le_exp.mpr (hF_upper p.1 p.2))
      (μ := P_prior.prod Pn)
    let Z_part : (Fin n → EuclideanSpace ℝ (Fin r)) → ℝ := fun z ↦ ∫ θ, Real.exp (F θ z) ∂P_prior
    have hZ_meas : Measurable Z_part :=
      (StronglyMeasurable.integral_prod_left hF_meas.exp.stronglyMeasurable).measurable
    have hZ_int : Integrable Z_part Pn := hg_int.integral_prod_right
    have hZ_pos : ∀ z, 0 < Z_part z := fun z ↦
      integral_exp_pos (integrable_of_nonneg_le
        ((hF_meas.comp (measurable_id.prodMk measurable_const)).exp)
        (fun _ ↦ (Real.exp_pos _).le) (fun θ ↦ Real.exp_le_exp.mpr (hF_upper θ z)))
    have hZ_le1 : ∫ z, Z_part z ∂Pn ≤ 1 := by
      rw [← integral_integral_swap hg_int]
      exact (integral_mono hg_int.integral_prod_left (integrable_const 1)
        (integral_exp_trunc_quadForm_pi_le_one hn hZ_lp hZ_iso hc hZ_l4 hlam_pos hT_pos)).trans_eq
        (by simp)
    let E₁ : Set (Fin n → EuclideanSpace ℝ (Fin r)) := {z | Z_part z ≤ 2 / δ}
    have hE₁_meas : MeasurableSet E₁ := measurableSet_le hZ_meas measurable_const
    have hE₁_compl : Pn.real E₁ᶜ ≤ δ / 2 := by
      rw [show E₁ᶜ = {z | 2 / δ < Z_part z} by ext z; simp [E₁, not_le]]
      have h1 : Pn.real {z | 2 / δ < Z_part z} ≤ Pn.real {z | 2 / δ ≤ Z_part z} :=
        measureReal_mono fun _ (h : 2 / δ < Z_part _) ↦ le_of_lt h
      refine h1.trans (le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 / δ))
      exact ((mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun z ↦ (hZ_pos z).le) hZ_int
        (2 / δ)).trans hZ_le1).trans_eq (by field_simp [hδ0.ne'])
    let γ : Measure (EuclideanSpace ℝ (Fin r)) := stdGaussian (EuclideanSpace ℝ (Fin r))
    let K_U : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r) → ℝ :=
      fun z g ↦ min (β * ⟪z, g⟫ ^ 2) T
    have hKU_meas : Measurable (Function.uncurry K_U) := by
      change Measurable (fun p : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r) ↦
        min (β * ⟪p.1, p.2⟫ ^ 2) T)
      exact Continuous.measurable (by fun_prop)
    let U : EuclideanSpace ℝ (Fin r) → ℝ := fun z ↦ ∫ g, K_U z g ∂γ
    have hU_meas : Measurable U :=
      (StronglyMeasurable.integral_prod_right hKU_meas.stronglyMeasurable).measurable
    have hU_nn : ∀ z, 0 ≤ U z := fun _ ↦ integral_nonneg fun _ ↦ le_min (by positivity) hT_pos.le
    have hKU_int : ∀ z, Integrable (fun g ↦ K_U z g) γ := fun z ↦
      integrable_of_nonneg_le
        (Continuous.measurable (by change Continuous fun g ↦ min (β * ⟪z, g⟫ ^ 2) T; fun_prop))
        (fun _ ↦ le_min (by positivity) hT_pos.le) (fun _ ↦ min_le_right _ _)
    have hU_le_T : ∀ z, U z ≤ T := fun z ↦
      (integral_mono (hKU_int z) (integrable_const T) fun _ ↦ min_le_right _ _).trans_eq (by simp)
    have hU_le_norm : ∀ z, U z ≤ β * ‖z‖ ^ 2 := fun z ↦ by
      have hsq_int : Integrable (fun g : EuclideanSpace ℝ (Fin r) ↦ β * ⟪z, g⟫ ^ 2) γ :=
        ((IsGaussian.memLp_two_id.continuousLinearMap_comp (innerSL ℝ z)).integrable_sq).const_mul β
      exact (integral_mono (hKU_int z) hsq_int fun _ ↦ min_le_left _ _).trans_eq
        (by rw [integral_const_mul, integral_inner_sq_stdGaussian])
    let m_U : ℝ := ∫ z, U z ∂P_Z
    have hlp2 := memLp_two_of_memLp_four hZ_lp
    have hm_U_le1 : m_U ≤ 1 := by
      have hsum_iso : ∫ z, ‖z‖ ^ 2 ∂P_Z = (r : ℝ) := by
        rw [show (fun z : EuclideanSpace ℝ (Fin r) ↦ ‖z‖ ^ 2) =
            fun z ↦ ∑ j : Fin r, ⟪z, EuclideanSpace.single j (1 : ℝ)⟫ ^ 2 by
          ext z; rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [Real.norm_eq_abs, sq_abs],
          integral_finsetSum Finset.univ fun j _ ↦ integrable_inner_sq_of_memLp_two hlp2 _]
        simp_rw [hZ_iso, PiLp.norm_single, norm_one, one_pow]; simp
      calc m_U ≤ ∫ z, (β * ‖z‖ ^ 2) ∂P_Z :=
            integral_mono (integrable_of_nonneg_le hU_meas hU_nn hU_le_T)
              ((hlp2.integrable_norm_pow (p := (2 : ℕ)) (by decide)).const_mul β) hU_le_norm
        _ = β * (r : ℝ) := by rw [integral_const_mul, hsum_iso]
        _ = 1 := inv_mul_cancel₀ hr_pos.ne'
    have hU2_le_c : ∫ z, (U z) ^ 2 ∂P_Z ≤ c := by
      have hU2_int := integrable_of_nonneg_le (hU_meas.pow_const 2) (fun _ ↦ sq_nonneg _)
        (fun z ↦ pow_le_pow_left₀ (hU_nn z) (hU_le_T z) 2) (μ := P_Z)
      have hnorm4_int : Integrable (fun z : EuclideanSpace ℝ (Fin r) ↦ β ^ 2 * ‖z‖ ^ 4) P_Z :=
        (by simpa only [id_eq] using hZ_lp.integrable_norm_pow (p := (4 : ℕ)) (by decide) :
          Integrable (fun z : EuclideanSpace ℝ (Fin r) ↦ ‖z‖ ^ 4) P_Z).const_mul (β ^ 2)
      have hcoord4 : ∀ j : Fin r, ∫ z, (z.ofLp j) ^ 4 ∂P_Z ≤ c := fun j ↦ by
        rw [show (fun z : EuclideanSpace ℝ (Fin r) ↦ (z.ofLp j) ^ 4) =
            fun z ↦ ⟪z, EuclideanSpace.single j (1 : ℝ)⟫ ^ 4 by
          ext z; simp]
        simpa [PiLp.norm_single] using hZ_l4 (EuclideanSpace.single j (1 : ℝ))
      calc ∫ z, (U z) ^ 2 ∂P_Z
          ≤ ∫ z, (β ^ 2 * ‖z‖ ^ 4) ∂P_Z := integral_mono hU2_int hnorm4_int fun z ↦
              (pow_le_pow_left₀ (hU_nn z) (hU_le_norm z) 2).trans_eq (by ring)
        _ = β ^ 2 * ∫ z, ‖z‖ ^ 4 ∂P_Z := integral_const_mul _ _
        _ ≤ β ^ 2 * (c * (r : ℝ) ^ 2) := mul_le_mul_of_nonneg_left
            (integral_norm_pow_four_le_of_isotropic_fourth_moment hZ_lp hc_pos.le hcoord4)
            (sq_nonneg β)
        _ = c := by dsimp only [β]; field_simp [hr_pos.ne']
    let lam_U : ℝ := Real.sqrt ((n : ℝ) * L₀ / c)
    have hlamU_pos : 0 < lam_U := Real.sqrt_pos.mpr (by positivity)
    have hlamU_le : lam_U ≤ (n : ℝ) / T := by
      have hsq : lam_U ^ 2 ≤ ((n : ℝ) / T) ^ 2 := by
        rw [Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) * L₀ / c)]
        dsimp only [T]
        rw [div_div_eq_mul_div, div_pow, mul_pow, hε_sq, Real.sq_sqrt hc_pos.le]
        have h2 : (n : ℝ) ^ 2 * (((r : ℝ) + 2 * L₀) / (n : ℝ)) / c =
            (n : ℝ) * ((r : ℝ) + 2 * L₀) / c := by field_simp [hn_pos.ne', hc_pos.ne']
        rw [h2]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) hn_pos.le) hc_pos.le
      nlinarith [div_pos hn_pos hT_pos]
    obtain ⟨E₂, hE₂_meas, hE₂_prob, hE₂_bd⟩ :=
      pacBayes_importance_bernstein_fixed_temp (P := Measure.dirac (() : Unit)) (P_X := P_Z)
        hU_meas hU_nn hT_pos hU_le_T hU2_le_c
        (L := fun _ _ ↦ (1 : ℝ)) measurable_const (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩)
        hn hlamU_pos hlamU_le (half_pos hδ0)
    refine ⟨E₁ ∩ E₂, hE₁_meas.inter hE₂_meas, ?_, ?_⟩
    · have hc2 : Pn.real E₂ᶜ ≤ δ / 2 := by
        rw [measureReal_compl hE₂_meas, probReal_univ]; linarith
      have hcompl : Pn.real (E₁ ∩ E₂)ᶜ ≤ δ := by
        rw [Set.compl_inter]
        exact (measureReal_union_le _ _).trans ((add_le_add hE₁_compl hc2).trans_eq (add_halves δ))
      rw [measureReal_compl (hE₁_meas.inter hE₂_meas), probReal_univ] at hcompl; linarith
    · rintro z ⟨hz₁, hz₂⟩ v
      have hE₂_z : (n : ℝ)⁻¹ * (∑ i : Fin n, U (z i)) - m_U ≤ 2 * Real.sqrt c * ε := by
        have hbd := hE₂_bd z hz₂ (Measure.dirac (() : Unit)) (by simp)
        simp only [integral_dirac, mul_one, klDiv_self, ENNReal.toReal_zero, zero_add,
          empiricalExpectation_def, Fintype.card_fin] at hbd
        rw [show 2 / (δ / 2) = 4 / δ by ring, abs_sub_comm] at hbd
        have hsq : L₀ / lam_U + lam_U * c / (n : ℝ) = 2 * Real.sqrt (c * L₀ / (n : ℝ)) := by
          have hlam_sq : lam_U ^ 2 = (n : ℝ) * L₀ / c := Real.sq_sqrt (by positivity)
          have hprod : lam_U * Real.sqrt (c * L₀ / (n : ℝ)) = L₀ := by
            dsimp only [lam_U]; rw [← Real.sqrt_mul (by positivity)]
            rw [show ((n : ℝ) * L₀ / c) * (c * L₀ / (n : ℝ)) = L₀ ^ 2 by
              field_simp [hn_pos.ne', hc_pos.ne'], Real.sqrt_sq hL₀_pos.le]
          apply mul_left_cancel₀ hlamU_pos.ne'
          have hl1 : lam_U * (L₀ / lam_U + lam_U * c / (n : ℝ)) = 2 * L₀ := by
            rw [show lam_U * (L₀ / lam_U + lam_U * c / (n : ℝ)) = L₀ + lam_U ^ 2 * c / (n : ℝ) by
              field_simp [hlamU_pos.ne'], hlam_sq]
            field_simp [hc_pos.ne', hn_pos.ne']; ring
          linarith [hprod]
        have hrhs : L₀ / lam_U + lam_U * c / (n : ℝ) ≤ 2 * Real.sqrt c * ε := by
          rw [hsq, show 2 * Real.sqrt c * ε =
            2 * Real.sqrt (c * (((r : ℝ) + 2 * L₀) / (n : ℝ))) by
              dsimp only [ε]; rw [Real.sqrt_mul hc_pos.le]; ring]
          refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (by linarith) hn_pos.le) hc_pos.le
        exact (le_abs_self _).trans (hbd.trans hrhs)
      rcases eq_or_ne ‖v‖ 0 with hv0 | hv_ne
      · rw [norm_eq_zero.mp hv0]; simp
      · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv_ne)
        let u : EuclideanSpace ℝ (Fin r) := ‖v‖⁻¹ • v
        have hu_norm : ‖u‖ = 1 := by
          dsimp only [u]
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_pos, inv_mul_cancel₀ hv_ne]
        let Q_u : Measure (EuclideanSpace ℝ (Fin r)) := multivariateGaussian u S_cov
        have hkl_val : (klDiv Q_u P_prior).toReal = (r : ℝ) / 2 := by
          rw [InformationTheory.toReal_klDiv_multivariateGaussian_same_cov u 0 hS_pd]
          have hinv : S_cov⁻¹ = (r : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ) :=
            Matrix.inv_eq_right_inv (by
              dsimp only [S_cov, β]
              rw [smul_mul_smul_comm, one_mul, inv_mul_cancel₀ hr_pos.ne', one_smul])
          rw [zero_sub, map_neg, inner_neg_left, inner_neg_right, neg_neg, hinv]
          have hlin : ((r : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ)).toEuclideanLin u =
              (r : ℝ) • u := by ext k; simp
          rw [hlin, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm]; ring
        obtain ⟨hQ_int4, hQ_bd4⟩ :=
          integrable_and_integral_norm_pow_four_multivariateGaussian_le hr hu_norm
        have hQ_int2 : Integrable (fun θ : EuclideanSpace ℝ (Fin r) ↦ ‖θ‖ ^ 2) Q_u := by
          simpa only [id_eq] using
            (IsGaussian.memLp_two_id (μ := Q_u)).integrable_norm_pow (p := (2 : ℕ)) (by decide)
        have hQ_val2 : ∫ θ, ‖θ‖ ^ 2 ∂Q_u = 2 := by
          have h := InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add
            (P := Q_u) IsGaussian.memLp_two_id (Matrix.isHermitian_one (n := Fin r) (α := ℝ)) 0
          have hcov : TauCeti.covMatrix Q_u = S_cov :=
            TauCeti.Probability.covMatrix_multivariateGaussian u hS_pd.posSemidef
          have htr : S_cov.trace = 1 := by
            dsimp only [S_cov, β]
            rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
              smul_eq_mul, inv_mul_cancel₀ hr_pos.ne']
          have hm : ∫ y, y ∂Q_u = u := integral_id_multivariateGaussian
          simp only [sub_zero, Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq,
            Matrix.one_mul, hcov, htr, hm, hu_norm] at h
          linarith
        have hmin_i_int : ∀ i : Fin n,
            Integrable (fun θ : EuclideanSpace ℝ (Fin r) ↦ min (⟪z i, θ⟫ ^ 2) T) Q_u := fun i ↦
          integrable_of_nonneg_le (Continuous.measurable (by fun_prop))
            (fun _ ↦ le_min (sq_nonneg _) hT_pos.le) (fun _ ↦ min_le_right _ _)
        have hF_part1 : Integrable (fun θ : EuclideanSpace ℝ (Fin r) ↦
            lam * ‖θ‖ ^ 2 - α * ‖θ‖ ^ 4) Q_u :=
          (hQ_int2.const_mul lam).sub (hQ_int4.const_mul α)
        have hF_part2 : Integrable (fun θ : EuclideanSpace ℝ (Fin r) ↦
            (lam / (n : ℝ)) * ∑ i : Fin n, min (⟪z i, θ⟫ ^ 2) T) Q_u :=
          (integrable_finsetSum Finset.univ fun i _ ↦ hmin_i_int i).const_mul (lam / (n : ℝ))
        have hF_Q_int : Integrable (fun θ ↦ F θ z) Q_u := hF_part1.sub hF_part2
        have hexp_P_int : Integrable (fun θ ↦ Real.exp (F θ z)) P_prior :=
          integrable_of_nonneg_le ((hF_meas.comp (measurable_id.prodMk measurable_const)).exp)
            (fun _ ↦ (Real.exp_pos _).le) (fun θ ↦ Real.exp_le_exp.mpr (hF_upper θ z))
        have hdv := donskerVaradhan_integral_le hF_Q_int hexp_P_int
          (klDiv_multivariateGaussian_ne_top hS_pd hS_pd)
        have hlogZ : Real.log (Z_part z) ≤ L₀ :=
          (Real.log_le_log (hZ_pos z) hz₁).trans
            (Real.log_le_log (by positivity)
              (div_le_div_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 4) hδ0.le))
        have hint_F : ∫ θ, F θ z ∂Q_u =
            2 * lam - α * (∫ θ, ‖θ‖ ^ 4 ∂Q_u) -
              (lam / (n : ℝ)) * ∑ i : Fin n, ∫ θ, min (⟪z i, θ⟫ ^ 2) T ∂Q_u := by
          change ∫ θ, ((lam * ‖θ‖ ^ 2 - α * ‖θ‖ ^ 4) -
            (lam / (n : ℝ)) * ∑ i : Fin n, min (⟪z i, θ⟫ ^ 2) T) ∂Q_u = _
          rw [integral_sub hF_part1 hF_part2,
            integral_sub (hQ_int2.const_mul lam) (hQ_int4.const_mul α),
            integral_const_mul, integral_const_mul, integral_const_mul, hQ_val2,
            integral_finsetSum Finset.univ fun i _ ↦ hmin_i_int i]; ring
        rw [hint_F, hkl_val] at hdv
        have hstep1 : 2 - (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ θ, min (⟪z i, θ⟫ ^ 2) T ∂Q_u ≤
            14 * Real.sqrt c * ε := by
          have hdiv_lam : 2 - (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ θ, min (⟪z i, θ⟫ ^ 2) T ∂Q_u ≤
              (α / lam) * 32 + ((r : ℝ) / 2 + L₀) / lam := by
            refine le_of_mul_le_mul_left ?_ hlam_pos
            have hlhs_eq : lam * (2 - (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ θ, min (⟪z i, θ⟫ ^ 2) T ∂Q_u) =
                2 * lam - (lam / (n : ℝ)) * ∑ i : Fin n, ∫ θ, min (⟪z i, θ⟫ ^ 2) T ∂Q_u := by ring
            have hrhs_eq : lam * ((α / lam) * 32 + ((r : ℝ) / 2 + L₀) / lam) =
                α * 32 + ((r : ℝ) / 2 + L₀) := by field_simp [hlam_pos.ne']
            change ∫ θ, ‖θ‖ ^ 4 ∂Q_u ≤ 32 at hQ_bd4
            linarith [mul_le_mul_of_nonneg_left hQ_bd4 hα_pos.le]
          refine hdiv_lam.trans_eq ?_
          rw [show (r : ℝ) / 2 + L₀ = (n : ℝ) * ε ^ 2 / 2 by rw [hε_sq]; field_simp [hn_pos.ne']]
          dsimp only [α, lam, T]
          field_simp [hε_pos.ne', hsc_pos.ne', hn_pos.ne']
          rw [Real.sq_sqrt hc_pos.le]; ring
        have hsymm_sum : (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ θ, min (⟪z i, θ⟫ ^ 2) T ∂Q_u ≤
            (n : ℝ)⁻¹ * (∑ i : Fin n, ⟪z i, u⟫ ^ 2) + (n : ℝ)⁻¹ * ∑ i : Fin n, U (z i) := by
          rw [← mul_add, ← Finset.sum_add_distrib]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            integral_min_sq_multivariateGaussian_le (z i) u hβ_pos.le hT_pos.le)
            (inv_nonneg.mpr hn_pos.le)
        have hunit_bd : 1 - 16 * Real.sqrt c * ε ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪z i, u⟫ ^ 2 := by
          linarith [hm_U_le1, hstep1, hsymm_sum, hE₂_z]
        have hscale : (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪z i, v⟫ ^ 2 =
            ((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪z i, u⟫ ^ 2) * ‖v‖ ^ 2 := by
          dsimp only [u]; rw [mul_assoc, Finset.sum_mul]
          refine congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
          rw [real_inner_smul_right]; field_simp [hv_ne]
        rw [hscale]
        exact mul_le_mul_of_nonneg_right hunit_bd (sq_nonneg ‖v‖)

/-- **Oliveira's sample-covariance lower-tail inequality (product-measure form)**: if `P_X` on
`EuclideanSpace ℝ (Fin d)` satisfies `MemLp id 4 P_X` and marginal `L⁴`–`L²` moment equivalence
`∫ x, ⟪x, v⟫ ^ 4 ∂P_X ≤ c * (∫ x, ⟪x, v⟫ ^ 2 ∂P_X) ^ 2` with `1 ≤ c`, then for every sample size
`0 < n` and confidence `δ ∈ (0, 1]`, with probability at least `1 - δ` over `x ~ P_X^⊗n`,
simultaneously for all `v : EuclideanSpace ℝ (Fin d)`,
`(1 - 16 * √c * √((d + 2 * log (4 / δ)) / n)) * ∫ y, ⟪y, v⟫ ^ 2 ∂P_X ≤ n⁻¹ * ∑ i, ⟪x i, v⟫ ^ 2`.
Handles general (including singular) population second-moment matrices via spectral whitening. -/
theorem oliveira_sampleCov_lower_tail_pi {d n : ℕ} (hn : 0 < n)
    (P_X : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P_X]
    (h_lp : MemLp id 4 P_X) {c : ℝ} (hc : 1 ≤ c)
    (h_l4l2 : ∀ v : EuclideanSpace ℝ (Fin d),
      ∫ x, ⟪x, v⟫ ^ 4 ∂P_X ≤ c * (∫ x, ⟪x, v⟫ ^ 2 ∂P_X) ^ 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ E : Set (Fin n → EuclideanSpace ℝ (Fin d)), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P_X).real E ∧
      ∀ x ∈ E, ∀ v : EuclideanSpace ℝ (Fin d),
        (1 - 16 * Real.sqrt c *
            Real.sqrt (((d : ℝ) + 2 * Real.log (4 / δ)) / (n : ℝ))) *
          (∫ y, ⟪y, v⟫ ^ 2 ∂P_X) ≤
          (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪x i, v⟫ ^ 2 := by
  classical
  have h_lp2 : MemLp id 2 P_X := memLp_two_of_memLp_four h_lp
  let M : Matrix (Fin d) (Fin d) ℝ := fun j k ↦ ∫ x, x.ofLp j * x.ofLp k ∂P_X
  have hcoord_int : ∀ j k : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp j * x.ofLp k) P_X := fun j k ↦ by
    have hproj : ∀ l : Fin d, MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp l) 2 P_X := fun l ↦
      by simpa only [id_eq, EuclideanSpace.coe_proj] using
        h_lp2.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) l)
    exact (hproj j).integrable_mul (hproj k)
  have hM_quad : ∀ v : EuclideanSpace ℝ (Fin d),
      ⟪v, M.toEuclideanLin v⟫ = ∫ x, ⟪x, v⟫ ^ 2 ∂P_X := fun v ↦ by
    have hexp : ∀ x : EuclideanSpace ℝ (Fin d),
        ⟪x, v⟫ ^ 2 = ∑ j : Fin d, ∑ k : Fin d, v.ofLp j * v.ofLp k * (x.ofLp j * x.ofLp k) :=
      fun x ↦ by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sq, Finset.sum_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hexp]
    rw [integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ (hcoord_int j k).const_mul _]
    have hinner_M : ⟪v, M.toEuclideanLin v⟫ =
        ∑ j : Fin d, ∑ k : Fin d, v.ofLp j * v.ofLp k * M j k := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hinner_M]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun k _ ↦ (hcoord_int j k).const_mul _]
    exact Finset.sum_congr rfl fun k _ ↦ (integral_const_mul _ _).symm
  have hM_herm : M.IsHermitian := by
    ext j k; dsimp only [M, Matrix.conjTranspose_apply, star_trivial]
    exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm (x.ofLp k) (x.ofLp j))
  let b := hM_herm.eigenvectorBasis
  let μ_eig := hM_herm.eigenvalues
  have hμ_eq : ∀ j : Fin d, μ_eig j = ∫ x, ⟪x, b j⟫ ^ 2 ∂P_X := fun j ↦ by
    have h1 := hM_quad (b j)
    rw [hM_herm.toEuclideanLin_eigenvectorBasis, RCLike.ofReal_real_eq_id, id_eq,
      real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow, mul_one] at h1
    exact h1
  have hμ_nn : ∀ j : Fin d, 0 ≤ μ_eig j := fun j ↦
    (hμ_eq j).symm ▸ integral_nonneg fun _ ↦ sq_nonneg _
  let I_pos := {j : Fin d // 0 < μ_eig j}
  let r : ℕ := Fintype.card I_pos
  have hr_le_d : r ≤ d := by
    simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun j : Fin d ↦ 0 < μ_eig j)
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · refine ⟨Set.univ, MeasurableSet.univ, by rw [probReal_univ]; linarith, fun x _ v ↦ ?_⟩
    have hempty : IsEmpty I_pos := Fintype.card_eq_zero_iff.mp hr0
    have hμ0 : ∀ j : Fin d, μ_eig j = 0 := fun j ↦
      le_antisymm (not_lt.mp fun hj ↦ hempty.false ⟨j, hj⟩) (hμ_nn j)
    have hquad0 : ∫ y, ⟪y, v⟫ ^ 2 ∂P_X = 0 := by
      rw [← hM_quad v, ← b.sum_repr' v, hM_herm.inner_toEuclideanLin_sum_smul_eigenvectorBasis]
      simp [μ_eig, hμ0]
    rw [hquad0, mul_zero]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · let e_idx : Fin r ≃ I_pos := (Fintype.equivFin I_pos).symm
    let W_lin : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun x ↦ WithLp.toLp 2 fun k : Fin r ↦
            (Real.sqrt (μ_eig (e_idx k).val))⁻¹ * ⟪x, b (e_idx k).val⟫
          map_add' := fun x y ↦ by ext k; simp [inner_add_left, mul_add]
          map_smul' := fun s x ↦ by ext k; simp [real_inner_smul_left, mul_left_comm] }
    let P_Z : Measure (EuclideanSpace ℝ (Fin r)) := P_X.map W_lin
    have _ : IsProbabilityMeasure P_Z :=
      ⟨by rw [Measure.map_apply W_lin.continuous.measurable MeasurableSet.univ]; simp⟩
    have hZ_lp : MemLp id 4 P_Z := by
      rw [memLp_map_measure_iff aestronglyMeasurable_id W_lin.continuous.measurable.aemeasurable]
      exact h_lp.continuousLinearMap_comp W_lin
    let dualVec : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin d) := fun u ↦
      ∑ k : Fin r, (u.ofLp k * (Real.sqrt (μ_eig (e_idx k).val))⁻¹) • b (e_idx k).val
    have hinner_W : ∀ (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin r)),
        ⟪W_lin x, u⟫ = ⟪x, dualVec u⟫ := fun x u ↦ by
      have hrhs : ⟪x, dualVec u⟫ =
          ∑ k : Fin r, (u.ofLp k * (Real.sqrt (μ_eig (e_idx k).val))⁻¹) * ⟪x, b (e_idx k).val⟫ := by
        dsimp only [dualVec]; rw [inner_sum]; simp_rw [real_inner_smul_right]
      rw [hrhs]; dsimp only [W_lin]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hdual_quad : ∀ u : EuclideanSpace ℝ (Fin r),
        ∫ x, ⟪x, dualVec u⟫ ^ 2 ∂P_X = ‖u‖ ^ 2 := fun u ↦ by
      rw [← hM_quad (dualVec u)]
      have hexp_du : dualVec u =
          ∑ j : Fin d, (∑ k : Fin r, if j = (e_idx k).val then
            u.ofLp k * (Real.sqrt (μ_eig (e_idx k).val))⁻¹ else 0) • b j := by
        dsimp only [dualVec]; simp_rw [Finset.sum_smul, ite_smul, zero_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ _) h]
      rw [hexp_du, hM_herm.inner_toEuclideanLin_sum_smul_eigenvectorBasis]
      simp only [RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, sq_abs]
      rw [← Fintype.sum_subtype_add_sum_subtype (fun j : Fin d ↦ 0 < μ_eig j)]
      have hz0 : ∑ j : {j : Fin d // ¬ 0 < μ_eig j}, hM_herm.eigenvalues j.val *
          (∑ k : Fin r, if j.val = (e_idx k).val then
            u.ofLp k * (Real.sqrt (μ_eig (e_idx k).val))⁻¹ else 0) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          change μ_eig j.val * _ =
              0; rw [le_antisymm (not_lt.mp j.property) (hμ_nn j.val), zero_mul]
      rw [hz0, add_zero, ← e_idx.sum_comp, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hinj : ∀ l : Fin r, ((e_idx k).val = (e_idx l).val) ↔ l = k := fun l ↦
        ⟨fun h ↦ (e_idx.injective (Subtype.ext h)).symm, fun h ↦ by rw [h]⟩
      simp_rw [hinj, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; dsimp only [μ_eig]
      have hpos_k : 0 < hM_herm.eigenvalues (e_idx k).val := (e_idx k).property
      rw [Real.norm_eq_abs, sq_abs]; field_simp [(Real.sqrt_pos.mpr hpos_k).ne']
      rw [Real.sq_sqrt hpos_k.le]; ring
    have hZ_iso : ∀ u : EuclideanSpace ℝ (Fin r), ∫ z, ⟪z, u⟫ ^ 2 ∂P_Z = ‖u‖ ^ 2 := fun u ↦ by
      rw [integral_map W_lin.continuous.measurable.aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))]
      simp_rw [hinner_W]; exact hdual_quad u
    have hZ_l4 : ∀ u : EuclideanSpace ℝ (Fin r), ∫ z, ⟪z, u⟫ ^ 4 ∂P_Z ≤ c * ‖u‖ ^ 4 := fun u ↦ by
      rw [integral_map W_lin.continuous.measurable.aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))]
      simp_rw [hinner_W]; exact (h_l4l2 (dualVec u)).trans_eq (by rw [hdual_quad u]; ring)
    obtain ⟨E_Z, hEZ_meas, hEZ_prob, hEZ_bd⟩ :=
      oliveira_isotropic_lower_tail_pi hr_pos hn hZ_lp hZ_iso hc hZ_l4 hδ0 hδ1
    have hae_ker : ∀ j : Fin d, ¬ 0 < μ_eig j → ∀ᵐ x ∂P_X, ⟪x, b j⟫ = 0 := fun j hj ↦ by
      have hae_sq : (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, b j⟫ ^ 2) =ᵐ[P_X] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
          (integrable_inner_sq_of_memLp_two h_lp2 (b j))).mp
          ((hμ_eq j).symm.trans (le_antisymm (not_lt.mp hj) (hμ_nn j)))
      filter_upwards [hae_sq] with x hx using sq_eq_zero_iff.mp hx
    let A₀ : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ j : Fin d, ¬ 0 < μ_eig j → ⟪x, b j⟫ = 0}
    have hA₀_meas : MeasurableSet A₀ := by
      rw [show A₀ = ⋂ j : Fin d, {x | ¬ 0 < μ_eig j → ⟪x, b j⟫ = 0} by ext x; simp [A₀]]
      refine MeasurableSet.iInter fun j ↦ ?_
      by_cases hj : 0 < μ_eig j
      · simp [hj]
      · simp only [hj, not_false_eq_true, true_implies]
        exact measurableSet_eq_fun (Continuous.measurable (by fun_prop)) measurable_const
    have hA₀_ae : ∀ᵐ x ∂P_X, x ∈ A₀ :=
      eventually_all.mpr fun j ↦ by
        by_cases hj : 0 < μ_eig j
        · exact ae_of_all _ fun _ h ↦ absurd hj h
        · filter_upwards [hae_ker j hj] with x hx _ using hx
    let Φ : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → EuclideanSpace ℝ (Fin r)) :=
      fun x i ↦ W_lin (x i)
    have hΦ_meas : Measurable Φ := Measurable.of_eval fun i ↦
      W_lin.continuous.measurable.comp (measurable_pi_apply i)
    have hΦ_map : (Measure.pi fun _ : Fin n ↦ P_X).map Φ = Measure.pi fun _ : Fin n ↦ P_Z := by
      have _ : ∀ _ : Fin n, SigmaFinite (P_X.map W_lin) := fun _ ↦ inferInstance
      exact Measure.pi_map_pi fun _ ↦ W_lin.continuous.measurable.aemeasurable
    let E_ker : Set (Fin n → EuclideanSpace ℝ (Fin d)) := {x | ∀ i : Fin n, x i ∈ A₀}
    have hE_ker_meas : MeasurableSet E_ker := by
      rw [show E_ker = ⋂ i : Fin n, (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' A₀ by
        ext x; simp [E_ker]]
      exact MeasurableSet.iInter fun i ↦ hA₀_meas.preimage (measurable_pi_apply i)
    have hE_ker_ae : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ P_X), x ∈ E_ker :=
      eventually_all.mpr fun i ↦
        (measurePreserving_eval (fun _ : Fin n ↦ P_X) i).quasiMeasurePreserving.ae hA₀_ae
    let E : Set (Fin n → EuclideanSpace ℝ (Fin d)) := (Φ ⁻¹' E_Z) ∩ E_ker
    refine ⟨E, (hEZ_meas.preimage hΦ_meas).inter hE_ker_meas, ?_, ?_⟩
    · have hpre_real : (Measure.pi fun _ : Fin n ↦ P_X).real (Φ ⁻¹' E_Z) =
          (Measure.pi fun _ : Fin n ↦ P_Z).real E_Z := by
        rw [Measure.real_def, Measure.real_def, ← Measure.map_apply hΦ_meas hEZ_meas, hΦ_map]
      have hdiff : (Measure.pi fun _ : Fin n ↦ P_X).real E =
          (Measure.pi fun _ : Fin n ↦ P_X).real (Φ ⁻¹' E_Z) := by
        refine measureReal_congr ?_; filter_upwards [hE_ker_ae] with x hx; simp [E, hx]
      rw [hdiff, hpre_real]; exact hEZ_prob
    · rintro x ⟨hx_Z, hx_ker⟩ v
      let u_v : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 fun k : Fin r ↦
        Real.sqrt (μ_eig (e_idx k).val) * ⟪b (e_idx k).val, v⟫
      have hinner_eq : ∀ i : Fin n, ⟪x i, v⟫ = ⟪W_lin (x i), u_v⟫ := fun i ↦ by
        conv_lhs => rw [← b.sum_repr' v, inner_sum]
        simp_rw [real_inner_smul_right]
        rw [← Fintype.sum_subtype_add_sum_subtype (fun j : Fin d ↦ 0 < μ_eig j)]
        have hzero_part : ∑ j : {j : Fin d // ¬ 0 < μ_eig j}, ⟪b j.val, v⟫ * ⟪x i, b j.val⟫ = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [hx_ker i j.val j.property, mul_zero]
        rw [hzero_part, add_zero, ← e_idx.sum_comp]
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, u_v, W_lin,
          LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
        exact Finset.sum_congr rfl fun k _ ↦ by field_simp [(Real.sqrt_pos.mpr
            (e_idx k).property).ne']
      have hu_norm_sq : ‖u_v‖ ^ 2 = ∫ y, ⟪y, v⟫ ^ 2 ∂P_X := by
        rw [← hM_quad v]
        conv_rhs => rw [← b.sum_repr' v, hM_herm.inner_toEuclideanLin_sum_smul_eigenvectorBasis]
        simp only [RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, sq_abs]
        rw [← Fintype.sum_subtype_add_sum_subtype (fun j : Fin d ↦ 0 < μ_eig j)]
        have hzero_part : ∑ j : {j : Fin d // ¬ 0 < μ_eig j},
            hM_herm.eigenvalues j.val * ⟪b j.val, v⟫ ^ 2 = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            change μ_eig j.val * _ =
                0; rw [le_antisymm (not_lt.mp j.property) (hμ_nn j.val), zero_mul]
        rw [hzero_part, add_zero, ← e_idx.sum_comp, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [u_v, μ_eig]; simp only [Real.norm_eq_abs, sq_abs, mul_pow]
        have hpos_k : 0 < hM_herm.eigenvalues (e_idx k).val := (e_idx k).property
        rw [Real.sq_sqrt hpos_k.le]
      have hiso := hEZ_bd (Φ x) hx_Z u_v
      simp_rw [Φ, ← hinner_eq, hu_norm_sq] at hiso
      have hmon : Real.sqrt (((r : ℝ) + 2 * Real.log (4 / δ)) / (n : ℝ)) ≤
          Real.sqrt (((d : ℝ) + 2 * Real.log (4 / δ)) / (n : ℝ)) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
          (by linarith [show (r : ℝ) ≤ (d : ℝ) from Nat.cast_le.mpr hr_le_d]) (Nat.cast_nonneg n))
      refine (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ ↦ sq_nonneg _)).trans hiso
      linarith [mul_le_mul_of_nonneg_left hmon (by positivity : 0 ≤ 16 * Real.sqrt c)]

/-- **Oliveira's sample-covariance lower-tail inequality (`iIndepFun` + `HasLaw` form)**: for any
mutually independent sequence `X : Fin n → Ω → EuclideanSpace ℝ (Fin d)` (`0 < n`) with common law
`P_X` satisfying `MemLp id 4 P_X` and marginal `L⁴`–`L²` hypercontractivity with constant `1 ≤ c`,
for every `δ ∈ (0, 1]` there exists a measurable event `E : Set Ω` with `1 - δ ≤ μ.real E` on which
`(1 - 16 * √c * √((d + 2 * log (4 / δ)) / n)) * ∫ y, ⟪y, v⟫ ^ 2 ∂P_X ≤ n⁻¹ * ∑ i, ⟪X i ω, v⟫ ^ 2`
holds simultaneously for all `v : EuclideanSpace ℝ (Fin d)`. -/
theorem oliveira_sampleCov_lower_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P_X]
    (hX_ind : iIndepFun X μ) (hX_law : ∀ i : Fin n, HasLaw (X i) P_X μ)
    (h_lp : MemLp id 4 P_X) {c : ℝ} (hc : 1 ≤ c)
    (h_l4l2 : ∀ v : EuclideanSpace ℝ (Fin d),
      ∫ x, ⟪x, v⟫ ^ 4 ∂P_X ≤ c * (∫ x, ⟪x, v⟫ ^ 2 ∂P_X) ^ 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ v : EuclideanSpace ℝ (Fin d),
        (1 - 16 * Real.sqrt c *
            Real.sqrt (((d : ℝ) + 2 * Real.log (4 / δ)) / (n : ℝ))) *
          (∫ y, ⟪y, v⟫ ^ 2 ∂P_X) ≤
          (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i ω, v⟫ ^ 2 := by
  let X_mk : Fin n → Ω → EuclideanSpace ℝ (Fin d) := fun i ↦ (hX_law i).aemeasurable.mk (X i)
  have hmk_meas : ∀ i, Measurable (X_mk i) := fun i ↦ (hX_law i).aemeasurable.measurable_mk
  have hmk_ae : ∀ i, X i =ᵐ[μ] X_mk i := fun i ↦ (hX_law i).aemeasurable.ae_eq_mk
  have hpi_law : HasLaw (fun ω i ↦ X_mk i ω) (Measure.pi fun _ : Fin n ↦ P_X) μ :=
    (hX_ind.congr hmk_ae).hasLaw_pi fun i ↦ (hX_law i).congr (hmk_ae i).symm
  obtain ⟨E_pi, hE_pi_meas, hE_pi_prob, hE_pi_bd⟩ :=
    oliveira_sampleCov_lower_tail_pi hn P_X h_lp hc h_l4l2 hδ0 hδ1
  obtain ⟨S_ae, hS_sub, hS_meas, hS_compl0⟩ := exists_measurable_superset_of_null
    (ae_iff.mp (eventually_all.mpr hmk_ae))
  let T_map : Ω → Fin n → EuclideanSpace ℝ (Fin d) := fun ω i ↦ X_mk i ω
  have hT_meas : Measurable T_map := Measurable.of_eval hmk_meas
  let E : Set Ω := (T_map ⁻¹' E_pi) \ S_ae
  refine ⟨E, (hE_pi_meas.preimage hT_meas).diff hS_meas, ?_, ?_⟩
  · have hpre : μ.real (T_map ⁻¹' E_pi) = (Measure.pi fun _ : Fin n ↦ P_X).real E_pi := by
      rw [Measure.real_def, Measure.real_def,
        ← Measure.map_apply hT_meas hE_pi_meas, hpi_law.map_eq]
    have hdiff : μ.real E = μ.real (T_map ⁻¹' E_pi) := by
      refine measureReal_congr ?_
      filter_upwards [compl_mem_ae_iff.mpr hS_compl0] with ω hω using and_iff_left hω
    rw [hdiff, hpre]; exact hE_pi_prob
  · rintro ω ⟨hω_pi, hω_notS⟩ v
    have hω_eq : ∀ i : Fin n, X i ω = X_mk i ω := by
      by_contra hnot; exact hω_notS (hS_sub hnot)
    simp_rw [hω_eq]; exact hE_pi_bd (T_map ω) hω_pi v

/-- Linear-in-`c` corollary of `oliveira_sampleCov_lower_tail` (using `1 ≤ c → √c ≤ c`). -/
theorem oliveira_sampleCov_lower_tail_linear {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P_X]
    (hX_ind : iIndepFun X μ) (hX_law : ∀ i : Fin n, HasLaw (X i) P_X μ)
    (h_lp : MemLp id 4 P_X) {c : ℝ} (hc : 1 ≤ c)
    (h_l4l2 : ∀ v : EuclideanSpace ℝ (Fin d),
      ∫ x, ⟪x, v⟫ ^ 4 ∂P_X ≤ c * (∫ x, ⟪x, v⟫ ^ 2 ∂P_X) ^ 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ v : EuclideanSpace ℝ (Fin d),
        (1 - 16 * c *
            Real.sqrt (((d : ℝ) + 2 * Real.log (4 / δ)) / (n : ℝ))) *
          (∫ y, ⟪y, v⟫ ^ 2 ∂P_X) ≤
          (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i ω, v⟫ ^ 2 := by
  obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ :=
    oliveira_sampleCov_lower_tail hn hX_ind hX_law h_lp hc h_l4l2 hδ0 hδ1
  refine ⟨E, hE_meas, hE_prob, fun ω hω v ↦ ?_⟩
  have hsc_le : Real.sqrt c ≤ c :=
    (Real.sqrt_le_sqrt (by nlinarith : c ≤ c ^ 2)).trans_eq (Real.sqrt_sq (zero_le_one.trans hc))
  refine (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ ↦ sq_nonneg _)).trans (hE_bd ω hω v)
  have hm : 16 * Real.sqrt c * Real.sqrt (((d : ℝ) + 2 * Real.log (4 / δ)) / (n : ℝ)) ≤
      16 * c * Real.sqrt (((d : ℝ) + 2 * Real.log (4 / δ)) / (n : ℝ)) := by gcongr
  linarith

end SampleCovarianceLowerTail

/-! ### 3. Planar Spiky Sharpness Counterexample for Non-Hypercontractive Laws -/

section SpikySharpness

private def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

private lemma vec2_ofLp_zero (x y : ℝ) : (vec2 x y).ofLp 0 = x := rfl

private lemma vec2_ofLp_one (x y : ℝ) : (vec2 x y).ofLp 1 = y := rfl

private lemma inner_vec2 (x y : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪vec2 x y, v⟫ = x * v.ofLp 0 + y * v.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [vec2_ofLp_zero, vec2_ofLp_one, mul_comm]

/-- **Spiky isotropic planar sharpness witness for sample-covariance lower tails**: for every
sample size `0 < n`, there exists a Borel probability measure `P_n` on `EuclideanSpace ℝ (Fin 2)`
satisfying `MemLp id 4 P_n`, zero mean `∫ x, x ∂P_n = 0`, exact isotropy
`∫ x, ⟪x, v⟫ ^ 2 ∂P_n = ‖v‖ ^ 2` for all `v`, fourth moment
`∫ x, ⟪x, EuclideanSpace.single 0 (1 : ℝ)⟫ ^ 4 ∂P_n = 2 * n` growing linearly in `n`, and a
measurable event `E₀` of `P_n^⊗n`-probability at least `1 / 2` on which the empirical covariance
annihilates a unit vector (`‖v‖ = 1` and `n⁻¹ * ∑ i, ⟪x i, v⟫ ^ 2 = 0`). -/
theorem exists_fin_two_spiky_lowerTail_counterexample {n : ℕ} (hn : 0 < n) :
    ∃ P_n : Measure (EuclideanSpace ℝ (Fin 2)), ∃ _ : IsProbabilityMeasure P_n,
      MemLp id 4 P_n ∧
      (∫ x, x ∂P_n = 0) ∧
      (∀ v : EuclideanSpace ℝ (Fin 2), ∫ x, ⟪x, v⟫ ^ 2 ∂P_n = ‖v‖ ^ 2) ∧
      (∫ x, ⟪x, EuclideanSpace.single 0 (1 : ℝ)⟫ ^ 4 ∂P_n = 2 * (n : ℝ)) ∧
      ∃ E₀ : Set (Fin n → EuclideanSpace ℝ (Fin 2)), MeasurableSet E₀ ∧
        (2⁻¹ : ℝ) ≤ (Measure.pi fun _ : Fin n ↦ P_n).real E₀ ∧
        ∀ x ∈ E₀, ∃ v : EuclideanSpace ℝ (Fin 2), ‖v‖ = 1 ∧
          (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪x i, v⟫ ^ 2 = 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  let p : ℝ := (2 * (n : ℝ))⁻¹
  have hp_pos : 0 < p := by positivity
  have hp_le_half : p ≤ 2⁻¹ := by
    dsimp only [p]; rw [inv_le_inv₀ (by positivity) (by norm_num)]; linarith
  have h1mp_nn : 0 ≤ 1 - p := by linarith
  let a : ℝ := Real.sqrt (2 * (n : ℝ))
  have ha_sq : a ^ 2 = 2 * (n : ℝ) := Real.sq_sqrt (by positivity)
  let pts : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
    ![vec2 0 1, vec2 0 (-1), vec2 a 1, vec2 a (-1), vec2 (-a) 1, vec2 (-a) (-1)]
  let w₀ : ℝ≥0 := ((1 - p) / 2).toNNReal
  let w₁ : ℝ≥0 := (p / 4).toNNReal
  have hw₀ : (w₀ : ℝ) = (1 - p) / 2 := Real.coe_toNNReal _ (by positivity)
  have hw₁ : (w₁ : ℝ) = p / 4 := Real.coe_toNNReal _ (by positivity)
  let μ₀ : Measure (Fin 6) :=
    (w₀ : ℝ≥0∞) • Measure.dirac 0 + (w₀ : ℝ≥0∞) • Measure.dirac 1 +
    (w₁ : ℝ≥0∞) • Measure.dirac 2 + (w₁ : ℝ≥0∞) • Measure.dirac 3 +
    (w₁ : ℝ≥0∞) • Measure.dirac 4 + (w₁ : ℝ≥0∞) • Measure.dirac 5
  have hμ₀_prob : IsProbabilityMeasure μ₀ := by
    refine ⟨?_⟩
    simp only [μ₀, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    have hsum : w₀ + w₀ + w₁ + w₁ + w₁ + w₁ = 1 := by
      ext; simp only [NNReal.coe_add, NNReal.coe_one, hw₀, hw₁]; ring
    simp only [← ENNReal.coe_add, hsum, ENNReal.coe_one]
  let P_n : Measure (EuclideanSpace ℝ (Fin 2)) := μ₀.map pts
  have hpts_meas : Measurable pts := measurable_of_finite pts
  have hprob : IsProbabilityMeasure P_n :=
    ⟨by rw [Measure.map_apply hpts_meas MeasurableSet.univ]; simp⟩
  classical
  have hμ₀_apply : ∀ s : Set (Fin 6),
      μ₀.real s =
        (if (0 : Fin 6) ∈ s then (w₀ : ℝ) else 0) +
        (if (1 : Fin 6) ∈ s then (w₀ : ℝ) else 0) +
        (if (2 : Fin 6) ∈ s then (w₁ : ℝ) else 0) +
        (if (3 : Fin 6) ∈ s then (w₁ : ℝ) else 0) +
        (if (4 : Fin 6) ∈ s then (w₁ : ℝ) else 0) +
        (if (5 : Fin 6) ∈ s then (w₁ : ℝ) else 0) := fun s ↦ by
    rw [Measure.real_def]
    simp only [μ₀, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ (MeasurableSet.of_discrete), smul_eq_mul]
    simp only [Set.indicator_apply, Pi.one_apply, mul_ite, mul_one, mul_zero]
    repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [apply_ite ENNReal.toReal, ENNReal.coe_toReal, ENNReal.toReal_zero]
  have hint_sum : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
      (f : EuclideanSpace ℝ (Fin 2) → E), Continuous f →
      ∫ x, f x ∂P_n =
        (w₀ : ℝ) • f (vec2 0 1) + (w₀ : ℝ) • f (vec2 0 (-1)) +
        (w₁ : ℝ) • f (vec2 a 1) + (w₁ : ℝ) • f (vec2 a (-1)) +
        (w₁ : ℝ) • f (vec2 (-a) 1) + (w₁ : ℝ) • f (vec2 (-a) (-1)) := by
    intro E _ _ _ _ _ _ f hf
    rw [integral_map hpts_meas.aemeasurable hf.aestronglyMeasurable,
      integral_fintype (f := fun k ↦ f (pts k)) Integrable.of_finite, Fin.sum_univ_six]
    simp only [hμ₀_apply]
    have h0 : pts 0 = vec2 0 1 := rfl
    have h1 : pts 1 = vec2 0 (-1) := rfl
    have h2 : pts 2 = vec2 a 1 := rfl
    have h3 : pts 3 = vec2 a (-1) := rfl
    have h4 : pts 4 = vec2 (-a) 1 := rfl
    have h5 : pts 5 = vec2 (-a) (-1) := rfl
    rw [h0, h1, h2, h3, h4, h5]
    norm_num
  have hlp4 : MemLp id 4 P_n := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id hpts_meas.aemeasurable]
    exact MemLp.of_bound (Measurable.of_discrete.aestronglyMeasurable)
      (∑ k : Fin 6, ‖pts k‖) (ae_of_all _ fun k ↦
        Finset.single_le_sum (fun j _ ↦ norm_nonneg (pts j)) (Finset.mem_univ k))
  have hmean : ∫ x, x ∂P_n = 0 := by
    rw [hint_sum (fun x ↦ x) continuous_id]
    ext j
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, hw₀, hw₁]
    fin_cases j <;> simp [vec2_ofLp_zero, vec2_ofLp_one]
  have hiso : ∀ v : EuclideanSpace ℝ (Fin 2), ∫ x, ⟪x, v⟫ ^ 2 ∂P_n = ‖v‖ ^ 2 := fun v ↦ by
    rw [hint_sum (fun x ↦ ⟪x, v⟫ ^ 2) (by fun_prop), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [smul_eq_mul, inner_vec2, Real.norm_eq_abs, sq_abs, hw₀, hw₁]
    have hpa : p * a ^ 2 = 1 := by rw [ha_sq]; dsimp only [p]; field_simp [hn_pos.ne']
    linear_combination (v.ofLp 0) ^ 2 * hpa
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hl4 : ∫ x, ⟪x, e₀⟫ ^ 4 ∂P_n = 2 * (n : ℝ) := by
    rw [hint_sum (fun x ↦ ⟪x, e₀⟫ ^ 4) (by fun_prop)]
    have he₀_0 : e₀.ofLp 0 = 1 := by simp [e₀]
    have he₀_1 : e₀.ofLp 1 = 0 := by simp [e₀]
    simp only [smul_eq_mul, inner_vec2, he₀_0, he₀_1, mul_one, mul_zero, add_zero, hw₀, hw₁]
    have ha4 : p * a ^ 4 = 2 * (n : ℝ) := by
      rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, ha_sq]; dsimp only [p]; field_simp [hn_pos.ne']
    linarith
  let S₀ : Set (EuclideanSpace ℝ (Fin 2)) := {x | ⟪x, e₀⟫ = 0}
  have hS₀_meas : MeasurableSet S₀ :=
    measurableSet_eq_fun (Continuous.measurable (by fun_prop)) measurable_const
  have hS₀_prob : 1 - p ≤ P_n.real S₀ := by
    have he₀_0 : e₀.ofLp 0 = 1 := by simp [e₀]
    have he₀_1 : e₀.ofLp 1 = 0 := by simp [e₀]
    have hpre_sub : ({0, 1} : Set (Fin 6)) ⊆ pts ⁻¹' S₀ := by
      intro k hk
      rcases hk with rfl | rfl <;> simp [S₀, pts, inner_vec2, he₀_0, he₀_1]
    have hpair : μ₀.real ({0, 1} : Set (Fin 6)) = 1 - p := by
      rw [hμ₀_apply]
      norm_num [hw₀]
    calc 1 - p = μ₀.real ({0, 1} : Set (Fin 6)) := hpair.symm
      _ ≤ μ₀.real (pts ⁻¹' S₀) := measureReal_mono hpre_sub
      _ = P_n.real S₀ := by
          rw [Measure.real_def, Measure.real_def, Measure.map_apply hpts_meas hS₀_meas]
  let E₀ : Set (Fin n → EuclideanSpace ℝ (Fin 2)) := Set.univ.pi fun _ : Fin n ↦ S₀
  have hE₀_meas : MeasurableSet E₀ := MeasurableSet.univ_pi fun _ ↦ hS₀_meas
  have hE₀_prob : (2⁻¹ : ℝ) ≤ (Measure.pi fun _ : Fin n ↦ P_n).real E₀ := by
    have hpi : (Measure.pi fun _ : Fin n ↦ P_n).real E₀ = (P_n.real S₀) ^ n := by
      rw [Measure.real_def, Measure.pi_pi, ENNReal.toReal_prod]
      simp [Measure.real_def]
    rw [hpi]
    have hpow : (1 - p) ^ n ≤ (P_n.real S₀) ^ n := pow_le_pow_left₀ h1mp_nn hS₀_prob n
    have hbern : 1 + (n : ℝ) * (-p) ≤ (1 - p) ^ n := by
      simpa only [sub_eq_add_neg] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -p) n
    have hhalf : (2⁻¹ : ℝ) = 1 + (n : ℝ) * (-p) := by
      dsimp only [p]; field_simp [hn_pos.ne']; ring
    linarith
  refine ⟨P_n, hprob, hlp4, hmean, hiso, hl4, E₀, hE₀_meas, hE₀_prob, fun x hx ↦ ?_⟩
  refine ⟨e₀, he₀_norm, ?_⟩
  have hsum0 : ∑ i : Fin n, ⟪x i, e₀⟫ ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      have hi : ⟪x i, e₀⟫ = 0 := hx i (Set.mem_univ i)
      rw [hi, sq, mul_zero]
  rw [hsum0, mul_zero]

end SpikySharpness

end ProbabilityTheory
