module

public import PaperLib.Probability.CentralLimitTheorem.ProductWeakLaw
public import PaperLib.Probability.GaussianComparison.Gordon
public import PaperLib.Probability.RandomMatrix.GaussianComparison

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Concentration.Poincare.Gaussian.Basic
import TauCeti.Probability.Concentration.Poincare.Lipschitz
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Gaussian Operator-Norm Tails and Uniform $\ell_1$ Small-Ball Bounds

This module proves three unconditional high-probability bounds for standard Gaussian random
matrices under standard Lean axioms:

1. `ProbabilityTheory.opNorm_stdGaussianMatrix_gt_three_tendsto`: when `p n / n → γ < 1`, the
   event `‖G‖_op > 3 √n` has vanishing probability as `n → ∞`, combining Gaussian Poincaré
   variance control for the 1-Lipschitz operator norm with the Gordon–Chevet expectation bound.
2. `ProbabilityTheory.gordon_ellOne_smallBall_tendsto`: when `m n → ∞` and `1 ≤ m n` with
   `p n ≤ θ * m n` (`0 ≤ θ < 1`), there exists `c₀ > 0` such that the event
   `∃ h ∈ sphere 0 1, (m n)⁻¹ ∑ i, |(G h)_i| < c₀` has probability tending to `0`, proved via
   compact Gordon min-max comparison, clipped Gaussian integration by parts, the weak law of large
   numbers, and Poincaré variance control on the auxiliary Gaussian norm.
3. `ProbabilityTheory.measureReal_stdGaussianMatrix_submatrix_ellOne_eq`: arbitrary `m`-row
   submatrices selected by an injection `ι : Fin m ↪ Fin k` have the exact same $\ell_1$
   small-ball event probability as `stdGaussianMatrix m p`.
4. `ProbabilityTheory.ellOne_smallBall_zero_cols`: boundary case `p = 0`, where the unit sphere
   is empty and the small-ball event is empty with probability `0`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Operator-norm Frobenius bound and Gaussian tail concentration -/

section OperatorNormTail

private lemma opNorm_toEuclideanLin_le_frobenius {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖WithLp.toLp 2 (fun q : Fin m × Fin n ↦ A q.1 q.2)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  have hsq : ‖A.toEuclideanLin.toContinuousLinearMap v‖ ^ 2 ≤
      (‖WithLp.toLp 2 (fun q : Fin m × Fin n ↦ A q.1 q.2)‖ * ‖v‖) ^ 2 := by
    have hv_sq : ∑ j : Fin n, v j ^ 2 = ‖v‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq]
    have hA_sq : ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2 =
        ‖WithLp.toLp 2 (fun q : Fin m × Fin n ↦ A q.1 q.2)‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    calc ‖A.toEuclideanLin.toContinuousLinearMap v‖ ^ 2
        = ∑ i : Fin m, (∑ j : Fin n, A i j * v j) ^ 2 := by
          change ‖A.toEuclideanLin v‖ ^ 2 = _
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      _ ≤ ∑ i : Fin m, (∑ j : Fin n, A i j ^ 2) * ∑ j : Fin n, v j ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) v
      _ = (∑ i : Fin m, ∑ j : Fin n, A i j ^ 2) * ∑ j : Fin n, v j ^ 2 := by
          rw [← Finset.sum_mul]
      _ = (‖WithLp.toLp 2 (fun q : Fin m × Fin n ↦ A q.1 q.2)‖ * ‖v‖) ^ 2 := by
          rw [hA_sq, hv_sq, mul_pow]
  nlinarith [norm_nonneg (A.toEuclideanLin.toContinuousLinearMap v),
    mul_nonneg (norm_nonneg (WithLp.toLp 2 (fun q : Fin m × Fin n ↦ A q.1 q.2)))
      (norm_nonneg v)]

private lemma lipschitzWith_opNorm_of_euclidean (m n : ℕ) :
    LipschitzWith 1 (fun W : EuclideanSpace ℝ (Fin m × Fin n) ↦
      ‖(Matrix.of fun i j ↦ W (i, j)).toEuclideanLin.toContinuousLinearMap‖) := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun W₁ W₂ ↦ ?_
  let A₁ : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ W₁ (i, j)
  let A₂ : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ W₂ (i, j)
  have hsub : A₁.toEuclideanLin.toContinuousLinearMap -
      A₂.toEuclideanLin.toContinuousLinearMap =
      (A₁ - A₂).toEuclideanLin.toContinuousLinearMap := by
    ext v i; simp [A₁, A₂, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Finset.sum_sub_distrib, sub_mul]
  have hdiff : WithLp.toLp 2 (fun q : Fin m × Fin n ↦ (A₁ - A₂) q.1 q.2) = W₁ - W₂ := by
    ext q; simp [A₁, A₂]
  rw [Real.dist_eq, NNReal.coe_one, one_mul]
  calc |‖A₁.toEuclideanLin.toContinuousLinearMap‖ -
        ‖A₂.toEuclideanLin.toContinuousLinearMap‖|
      ≤ ‖A₁.toEuclideanLin.toContinuousLinearMap -
          A₂.toEuclideanLin.toContinuousLinearMap‖ := abs_norm_sub_norm_le _ _
    _ = ‖(A₁ - A₂).toEuclideanLin.toContinuousLinearMap‖ := by rw [hsub]
    _ ≤ ‖WithLp.toLp 2 (fun q : Fin m × Fin n ↦ (A₁ - A₂) q.1 q.2)‖ :=
        opNorm_toEuclideanLin_le_frobenius (A₁ - A₂)
    _ = dist W₁ W₂ := by rw [hdiff, dist_eq_norm]

private lemma memLp_opNorm_stdGaussian (m n : ℕ) :
    MemLp (fun W : EuclideanSpace ℝ (Fin m × Fin n) ↦
        ‖(Matrix.of fun i j ↦ W (i, j)).toEuclideanLin.toContinuousLinearMap‖) 2
      (stdGaussian (EuclideanSpace ℝ (Fin m × Fin n))) := by
  refine (IsGaussian.memLp_two_id (μ := stdGaussian _)).norm.mono'
    (lipschitzWith_opNorm_of_euclidean m n).continuous.aestronglyMeasurable
    (ae_of_all _ fun W ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  change _ ≤ ‖W‖
  have hW : WithLp.toLp 2 (fun q : Fin m × Fin n ↦ (Matrix.of fun i j ↦ W (i, j)) q.1 q.2) =
      W := by
    ext q; rfl
  exact (opNorm_toEuclideanLin_le_frobenius _).trans_eq (congrArg norm hW)

private lemma opNorm_one_toEuclideanLin_le (d : ℕ) :
    ‖(1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  have hv : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin v = v := by
    ext i; simp
  change ‖(1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin v‖ ≤ 1 * ‖v‖
  rw [hv, one_mul]

private lemma integral_opNorm_stdGaussianMatrix_le (m n : ℕ) :
    ∫ G : Matrix (Fin m) (Fin n) ℝ, ‖G.toEuclideanLin.toContinuousLinearMap‖
        ∂(TauCeti.Probability.stdGaussianMatrix m n) ≤ √(n : ℝ) + √(m : ℝ) := by
  have hgc := TauCeti.Probability.integral_opNorm_mul_mul_stdGaussianMatrix_le
    (1 : Matrix (Fin m) (Fin m) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)
  have hid_m := opNorm_one_toEuclideanLin_le m
  have hid_n := opNorm_one_toEuclideanLin_le n
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.transpose_one, Matrix.trace_one,
    Fintype.card_fin, mul_one] at hgc
  calc ∫ G, ‖G.toEuclideanLin.toContinuousLinearMap‖ ∂(TauCeti.Probability.stdGaussianMatrix m n)
      ≤ ‖(1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin.toContinuousLinearMap‖ * √(n : ℝ) +
          √(m : ℝ) * ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap‖ := hgc
    _ ≤ 1 * √(n : ℝ) + √(m : ℝ) * 1 := by gcongr
    _ = √(n : ℝ) + √(m : ℝ) := by ring

/-- High-probability operator-norm concentration for rectangular standard Gaussian matrices:
if `p n / n → γ < 1`, then `ℙ(‖G‖_op > 3 √n) → 0` as `n → ∞`. -/
theorem opNorm_stdGaussianMatrix_gt_three_tendsto
    {p : ℕ → ℕ} {γ : ℝ} (hγ : γ < 1)
    (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ)) :
    Tendsto (fun n : ℕ ↦
      (TauCeti.Probability.stdGaussianMatrix n (p n)).real
        {G : Matrix (Fin n) (Fin (p n)) ℝ |
          3 * √(n : ℝ) < ‖G.toEuclideanLin.toContinuousLinearMap‖})
      atTop (𝓝 0) := by
  have hle1 : ∀ᶠ n : ℕ in atTop, (p n : ℝ) / (n : ℝ) ≤ 1 :=
    hp.eventually (ge_mem_nhds hγ)
  have hbound : ∀ᶠ n : ℕ in atTop,
      (TauCeti.Probability.stdGaussianMatrix n (p n)).real
        {G : Matrix (Fin n) (Fin (p n)) ℝ |
          3 * √(n : ℝ) < ‖G.toEuclideanLin.toContinuousLinearMap‖} ≤ 1 / (n : ℝ) := by
    filter_upwards [Ici_mem_atTop 1, hle1] with n (hn : 1 ≤ n) hpn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hp_le_n : (p n : ℝ) ≤ (n : ℝ) := (div_le_one hn_pos).mp hpn
    let μ := stdGaussian (EuclideanSpace ℝ (Fin n × Fin (p n)))
    let f : EuclideanSpace ℝ (Fin n × Fin (p n)) → ℝ := fun W ↦
      ‖(Matrix.of fun i j ↦ W (i, j)).toEuclideanLin.toContinuousLinearMap‖
    have hf_lip := lipschitzWith_opNorm_of_euclidean n (p n)
    have hf_mem := memLp_opNorm_stdGaussian n (p n)
    have hvar : Var[f; μ] ≤ 1 := by
      have hpoinc := TauCeti.Probability.poincareInequality_stdGaussian
        (EuclideanSpace ℝ (Fin n × Fin (p n)))
      simpa using hpoinc.variance_le_of_lipschitzWith zero_le_one hf_lip hf_mem
    let toEuc : Matrix (Fin n) (Fin (p n)) ℝ → EuclideanSpace ℝ (Fin n × Fin (p n)) :=
      fun G ↦ WithLp.toLp 2 fun q : Fin n × Fin (p n) ↦ G q.1 q.2
    have hmp := TauCeti.Probability.measurePreserving_toEuclidean_stdGaussianMatrix n (p n)
    have hcomp : ∀ G : Matrix (Fin n) (Fin (p n)) ℝ,
        f (toEuc G) = ‖G.toEuclideanLin.toContinuousLinearMap‖ := fun G ↦ by
      dsimp only [f, toEuc]
      have hG : Matrix.of (fun i j ↦ (WithLp.toLp 2 fun q : Fin n × Fin (p n) ↦ G q.1 q.2) (i, j)) =
          G := by ext i j; rfl
      rw [hG]
    have hexp_eq : ∫ W, f W ∂μ =
        ∫ G : Matrix (Fin n) (Fin (p n)) ℝ, ‖G.toEuclideanLin.toContinuousLinearMap‖
          ∂(TauCeti.Probability.stdGaussianMatrix n (p n)) := by
      dsimp only [μ]
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        hf_lip.continuous.aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ hcomp)
    have hexp_le : ∫ W, f W ∂μ ≤ 2 * √(n : ℝ) := by
      rw [hexp_eq]
      calc ∫ G, ‖G.toEuclideanLin.toContinuousLinearMap‖
            ∂(TauCeti.Probability.stdGaussianMatrix n (p n))
          ≤ √(p n : ℝ) + √(n : ℝ) := integral_opNorm_stdGaussianMatrix_le n (p n)
        _ ≤ √(n : ℝ) + √(n : ℝ) := by gcongr
        _ = 2 * √(n : ℝ) := by ring
    let S : Set (EuclideanSpace ℝ (Fin n × Fin (p n))) :=
      {W | √(n : ℝ) ≤ |f W - μ[f]|}
    have hS_meas : MeasurableSet S :=
      measurableSet_le measurable_const
        (continuous_abs.measurable.comp (hf_lip.continuous.measurable.sub measurable_const))
    have hsub : {G : Matrix (Fin n) (Fin (p n)) ℝ |
        3 * √(n : ℝ) < ‖G.toEuclideanLin.toContinuousLinearMap‖} ⊆ toEuc ⁻¹' S := by
      intro G hG
      simp only [mem_preimage, mem_ofPred_eq, S] at hG ⊢
      rw [hcomp G]
      have hdiff : √(n : ℝ) < ‖G.toEuclideanLin.toContinuousLinearMap‖ - μ[f] := by
        linarith
      exact hdiff.le.trans (le_abs_self _)
    have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hf_mem (Real.sqrt_pos.mpr hn_pos)
    have hcheb_real : μ.real S ≤ Var[f; μ] / (√(n : ℝ)) ^ 2 := by
      rw [Measure.real_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
        (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)))
    calc (TauCeti.Probability.stdGaussianMatrix n (p n)).real
          {G | 3 * √(n : ℝ) < ‖G.toEuclideanLin.toContinuousLinearMap‖}
        ≤ (TauCeti.Probability.stdGaussianMatrix n (p n)).real (toEuc ⁻¹' S) :=
          measureReal_mono hsub
      _ = μ.real S := hmp.measureReal_preimage hS_meas.nullMeasurableSet
      _ ≤ Var[f; μ] / (√(n : ℝ)) ^ 2 := hcheb_real
      _ = Var[f; μ] / (n : ℝ) := by rw [Real.sq_sqrt hn_pos.le]
      _ ≤ 1 / (n : ℝ) := div_le_div_of_nonneg_right hvar hn_pos.le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_one_div_atTop_nhds_zero_nat (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound

end OperatorNormTail

/-! ### 2. Boundary case `p = 0` and uniform `ℓ₁` small-ball lower bound -/

section EllOneSmallBall

/-- Boundary case `p = 0`: the unit sphere in `EuclideanSpace ℝ (Fin 0)` is empty, so the
`ℓ₁` small-ball failure event is empty and has standard Gaussian matrix probability `0`. -/
theorem ellOne_smallBall_zero_cols (m : ℕ) (c : ℝ) :
    {G : Matrix (Fin m) (Fin 0) ℝ |
      ∃ h ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1,
        (m : ℝ)⁻¹ * ∑ i : Fin m, |(G.toEuclideanLin h) i| < c} = ∅ ∧
    (TauCeti.Probability.stdGaussianMatrix m 0).real
      {G : Matrix (Fin m) (Fin 0) ℝ |
        ∃ h ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1,
          (m : ℝ)⁻¹ * ∑ i : Fin m, |(G.toEuclideanLin h) i| < c} = 0 := by
  have hempty : {G : Matrix (Fin m) (Fin 0) ℝ |
      ∃ h ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1,
        (m : ℝ)⁻¹ * ∑ i : Fin m, |(G.toEuclideanLin h) i| < c} = ∅ := by
    ext G
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
    intro h hh
    rw [Metric.mem_sphere, dist_zero_right, Subsingleton.elim h 0, norm_zero] at hh
    exact absurd hh zero_ne_one
  exact ⟨hempty, by rw [hempty, measureReal_empty]⟩

private lemma integrable_clip_sq {t : ℝ} :
    Integrable (fun z : ℝ ↦ (max (-t) (min t z)) ^ 2) (gaussianReal 0 1) := by
  rcases le_total 0 t with ht | ht
  · refine (integrable_const (t ^ 2)).mono'
      (((continuous_const.max (continuous_const.min continuous_id)).pow 2).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (max _ _), ← sq_abs t]
    have hbd : |max (-t) (min t z)| ≤ t := by
      rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    exact pow_le_pow_left₀ (abs_nonneg _) (hbd.trans (le_abs_self _)) 2
  · refine (integrable_const ((-t) ^ 2)).mono'
      (((continuous_const.max (continuous_const.min continuous_id)).pow 2).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    have hconst : max (-t) (min t z) = -t :=
      max_eq_left ((min_le_left _ _).trans (by linarith))
    simp [hconst]

private lemma integrable_clip_mul_id {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun z : ℝ ↦ max (-t) (min t z) * z) (gaussianReal 0 1) := by
  refine ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul t).mono'
    (((continuous_const.max (continuous_const.min continuous_id)).mul
      continuous_id).aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hbd : |max (-t) (min t z)| ≤ t := by
    rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  exact mul_le_mul_of_nonneg_right hbd (abs_nonneg z)

private lemma clip_sq_le_clip_mul {t : ℝ} (ht : 0 ≤ t) (z : ℝ) :
    (max (-t) (min t z)) ^ 2 ≤ max (-t) (min t z) * z := by
  rcases le_total z (-t) with hz1 | hz1
  · have hmin : min t z = z := min_eq_right (by linarith)
    have hmax : max (-t) z = -t := max_eq_left hz1
    rw [hmin, hmax]
    nlinarith
  · rcases le_total z t with hz2 | hz2
    · rw [min_eq_right hz2, max_eq_right hz1]; ring_nf; rfl
    · rw [min_eq_left hz2, max_eq_right (by linarith)]
      nlinarith

private lemma gaussian_clip_ibp {t : ℝ} (ht : 0 ≤ t) :
    ∫ z : ℝ, max (-t) (min t z) * z ∂(gaussianReal 0 1) =
      (gaussianReal 0 1).real {z : ℝ | |z| ≤ t} := by
  have h1ne : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  have hint_pdf :
      Integrable (fun z : ℝ ↦ gaussianPDFReal 0 1 z * (max (-t) (min t z) * z)) :=
    (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul h1ne).1
      (integrable_clip_mul_id ht)
  rw [integral_gaussianReal_eq_integral_smul h1ne]
  simp only [smul_eq_mul]
  have hpdf_cont : Continuous (gaussianPDFReal 0 1) := by
    rw [gaussianPDFReal_def]; fun_prop
  have hR_int (R : ℝ) (hR : t ≤ R) :
      ∫ z in (-R)..R, gaussianPDFReal 0 1 z * (max (-t) (min t z) * z) =
        (∫ z in (-t)..t, gaussianPDFReal 0 1 z) -
          t * gaussianPDFReal 0 1 (-R) - t * gaussianPDFReal 0 1 R := by
    have hf_cont :
        Continuous (fun z : ℝ ↦ gaussianPDFReal 0 1 z * (max (-t) (min t z) * z)) := by
      fun_prop
    have hI1 : ∫ z in (-R)..(-t), gaussianPDFReal 0 1 z * (max (-t) (min t z) * z) =
        t * gaussianPDFReal 0 1 (-t) - t * gaussianPDFReal 0 1 (-R) := by
      have hcongr : ∫ z in (-R)..(-t), gaussianPDFReal 0 1 z * (max (-t) (min t z) * z) =
          ∫ z in (-R)..(-t), t * (-z * gaussianPDFReal 0 1 z) := by
        refine intervalIntegral.integral_congr fun z hz ↦ ?_
        have hzt : z ≤ -t := by
          rw [Set.uIcc_of_le (by linarith)] at hz; exact hz.2
        rw [min_eq_right (by linarith), max_eq_left hzt]; ring
      rw [hcongr]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -R) (b := -t)
        (f := fun x ↦ t * gaussianPDFReal 0 1 x)
        (f' := fun x ↦ t * (-x * gaussianPDFReal 0 1 x))
        (fun x _ ↦ by
          simpa [sub_zero, NNReal.coe_one, div_one] using
            (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x).const_mul t)
        ((continuous_const.mul (continuous_neg.mul hpdf_cont)).intervalIntegrable _ _)
    have hI2 : ∫ z in (-t)..t, gaussianPDFReal 0 1 z * (max (-t) (min t z) * z) =
        (∫ z in (-t)..t, gaussianPDFReal 0 1 z) -
          t * gaussianPDFReal 0 1 t - t * gaussianPDFReal 0 1 (-t) := by
      have hcongr : ∫ z in (-t)..t, gaussianPDFReal 0 1 z * (max (-t) (min t z) * z) =
          ∫ z in (-t)..t, gaussianPDFReal 0 1 z * z ^ 2 := by
        refine intervalIntegral.integral_congr fun z hz ↦ ?_
        rw [Set.uIcc_of_le (by linarith)] at hz
        rw [min_eq_right hz.2, max_eq_right hz.1]; ring
      rw [hcongr]
      have hint1 : IntervalIntegrable (fun x ↦ gaussianPDFReal 0 1 x * x ^ 2) volume (-t) t :=
        (hpdf_cont.mul (continuous_pow 2)).intervalIntegrable (-t) t
      have hint2 : IntervalIntegrable (gaussianPDFReal 0 1) volume (-t) t :=
        hpdf_cont.intervalIntegrable (-t) t
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -t) (b := t)
        (f := fun x ↦ -x * gaussianPDFReal 0 1 x)
        (f' := fun x ↦ gaussianPDFReal 0 1 x * x ^ 2 - gaussianPDFReal 0 1 x)
        (fun x _ ↦ ((hasDerivAt_neg x).mul
          (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x)).congr_deriv
            (by simp only [sub_zero, NNReal.coe_one, div_one]; ring))
        (hint1.sub hint2)
      rw [intervalIntegral.integral_sub hint1 hint2] at hftc
      linarith
    have hI3 : ∫ z in t..R, gaussianPDFReal 0 1 z * (max (-t) (min t z) * z) =
        t * gaussianPDFReal 0 1 t - t * gaussianPDFReal 0 1 R := by
      have hcongr : ∫ z in t..R, gaussianPDFReal 0 1 z * (max (-t) (min t z) * z) =
          ∫ z in t..R, (-t) * (-z * gaussianPDFReal 0 1 z) := by
        refine intervalIntegral.integral_congr fun z hz ↦ ?_
        have htz : t ≤ z := by
          rw [Set.uIcc_of_le hR] at hz; exact hz.1
        rw [min_eq_left htz, max_eq_right (by linarith)]; ring
      rw [hcongr]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t) (b := R)
        (f := fun x ↦ -t * gaussianPDFReal 0 1 x)
        (f' := fun x ↦ (-t) * (-x * gaussianPDFReal 0 1 x))
        (fun x _ ↦ by
          simpa [sub_zero, NNReal.coe_one, div_one] using
            (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x).const_mul (-t))
        ((continuous_const.mul (continuous_neg.mul hpdf_cont)).intervalIntegrable _ _)
      linarith
    have hadj1 :
        (∫ z in (-R)..(-t), gaussianPDFReal 0 1 z * (max (-t) (min t z) * z)) +
          ∫ z in (-t)..t, gaussianPDFReal 0 1 z * (max (-t) (min t z) * z) =
        ∫ z in (-R)..t, gaussianPDFReal 0 1 z * (max (-t) (min t z) * z) :=
      intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)
    have hadj2 :
        (∫ z in (-R)..t, gaussianPDFReal 0 1 z * (max (-t) (min t z) * z)) +
          ∫ z in t..R, gaussianPDFReal 0 1 z * (max (-t) (min t z) * z) =
        ∫ z in (-R)..R, gaussianPDFReal 0 1 z * (max (-t) (min t z) * z) :=
      intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)
    linarith
  have hlim_int : Tendsto
      (fun R : ℝ ↦ ∫ z in (-R)..R, gaussianPDFReal 0 1 z * (max (-t) (min t z) * z))
      atTop (𝓝 (∫ z : ℝ, gaussianPDFReal 0 1 z * (max (-t) (min t z) * z))) :=
    intervalIntegral_tendsto_integral hint_pdf tendsto_neg_atTop_atBot tendsto_id
  have hpdf_atTop : Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) := by
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have hsq : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num)
      exact (tendsto_neg_atTop_atBot.comp (hsq.atTop_div_const two_pos))
    simpa only [mul_zero] using (hexp.const_mul (√(2 * Real.pi))⁻¹).congr fun x ↦
      (TauCeti.Probability.gaussianPDFReal_zero_one x).symm
  have hpdf_neg_atTop : Tendsto (fun R : ℝ ↦ gaussianPDFReal 0 1 (-R)) atTop (𝓝 0) := by
    refine hpdf_atTop.congr fun R ↦ ?_
    exact (TauCeti.Probability.gaussianPDFReal_zero_neg 1 R).symm
  have hlim_rhs : Tendsto
      (fun R : ℝ ↦ (∫ z in (-t)..t, gaussianPDFReal 0 1 z) -
        t * gaussianPDFReal 0 1 (-R) - t * gaussianPDFReal 0 1 R)
      atTop (𝓝 (∫ z in (-t)..t, gaussianPDFReal 0 1 z)) := by
    simpa using ((tendsto_const_nhds.sub (hpdf_neg_atTop.const_mul t)).sub
      (hpdf_atTop.const_mul t))
  have heq_int : ∫ z : ℝ, gaussianPDFReal 0 1 z * (max (-t) (min t z) * z) =
      ∫ z in (-t)..t, gaussianPDFReal 0 1 z := by
    refine tendsto_nhds_unique hlim_int (hlim_rhs.congr' ?_)
    filter_upwards [Ici_mem_atTop t] with R hR
    exact (hR_int R hR).symm
  have hset : {z : ℝ | |z| ≤ t} = Icc (-t) t := by ext z; simp [abs_le]
  have hprob : (gaussianReal 0 1).real {z : ℝ | |z| ≤ t} =
      ∫ z in (-t)..t, gaussianPDFReal 0 1 z := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc, ← hset,
      Measure.real, gaussianReal_apply_eq_integral 0 h1ne,
      ENNReal.toReal_ofReal (integral_nonneg fun z ↦ gaussianPDFReal_nonneg 0 1 z)]
  rw [heq_int, hprob]

private lemma exists_nat_pos_gaussianReal_abs_le_gt {L : ℝ} (hL : L < 1) :
    ∃ t : ℕ, 1 ≤ t ∧ L < (gaussianReal 0 1).real {z : ℝ | |z| ≤ (t : ℝ)} := by
  let S : ℕ → Set ℝ := fun k ↦ {z : ℝ | |z| ≤ (k : ℝ)}
  have hS_mono : Monotone S := fun a b hab z hz ↦ by
    simp only [S, mem_ofPred_eq] at hz ⊢
    exact hz.trans (Nat.cast_le.mpr hab)
  have hS_union : (⋃ k : ℕ, S k) = univ := by
    ext z
    simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true, S]
    exact exists_nat_ge |z|
  have hlim : Tendsto (fun k : ℕ ↦ (gaussianReal 0 1).real (S k)) atTop (𝓝 1) := by
    have hm := MeasureTheory.tendsto_measure_iUnion_atTop (μ := gaussianReal 0 1) hS_mono
    rw [hS_union, measure_univ] at hm
    simpa [Measure.real_def, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hm
  have hev : ∀ᶠ k : ℕ in atTop, 1 ≤ k ∧ L < (gaussianReal 0 1).real (S k) :=
    (eventually_ge_atTop 1).and (hlim.eventually (lt_mem_nhds hL))
  exact hev.exists

private lemma isCompact_ellOne_dual_box (m : ℕ) :
    IsCompact {y : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, |y i| ≤ (m : ℝ)⁻¹} := by
  let S : Set (EuclideanSpace ℝ (Fin m)) := {y | ∀ i : Fin m, |y i| ≤ (m : ℝ)⁻¹}
  have hclosed : IsClosed S := by
    have heq : S = ⋂ i : Fin m, {y : EuclideanSpace ℝ (Fin m) | |y i| ≤ (m : ℝ)⁻¹} := by
      ext y; simp [S]
    rw [heq]
    refine isClosed_iInter fun i ↦ isClosed_le ?_ continuous_const
    exact continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i)
  have hbdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin m))]
    refine ⟨√(m : ℝ) * (m : ℝ)⁻¹, fun y hy ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖y‖ ^ 2 ≤ (√(m : ℝ) * (m : ℝ)⁻¹) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin m, ‖y i‖ ^ 2
          ≤ ∑ _ : Fin m, ((m : ℝ)⁻¹) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs]
            exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hy i)
        _ = (m : ℝ) * ((m : ℝ)⁻¹) ^ 2 := by simp
        _ = (√(m : ℝ) * (m : ℝ)⁻¹) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    nlinarith [norm_nonneg y, mul_nonneg (Real.sqrt_nonneg m) (inv_nonneg.mpr (Nat.cast_nonneg m))]
  exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed, hbdd⟩

private lemma gordonPrimalVal_le_ellOne_of_mem {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p)
    {G : Matrix (Fin m) (Fin p) ℝ} {c₀ : ℝ}
    (hG : ∃ h ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
      (m : ℝ)⁻¹ * ∑ i : Fin m, |(G.toEuclideanLin h) i| < c₀) :
    gordonPrimalVal (Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1)
        {y : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, |y i| ≤ (m : ℝ)⁻¹}
        (fun _ _ ↦ (0 : ℝ)) G ≤ c₀ := by
  let S_x : Set (EuclideanSpace ℝ (Fin p)) := Metric.sphere 0 1
  let S_y : Set (EuclideanSpace ℝ (Fin m)) := {y | ∀ i : Fin m, |y i| ≤ (m : ℝ)⁻¹}
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hSx_ne : S_x.Nonempty :=
    ⟨EuclideanSpace.single ⟨0, hp⟩ (1 : ℝ), by simp [S_x]⟩
  have hSy_ne : S_y.Nonempty :=
    ⟨0, fun i ↦ by simp [inv_nonneg.mpr hm_pos.le]⟩
  obtain ⟨h, hh, hlt⟩ := hG
  have hbd_y (x : S_x) : BddAbove (Set.range fun y : S_y ↦
      gordonPrimalKernel (fun _ _ ↦ (0 : ℝ)) G x.val y.val) := by
    refine ⟨(m : ℝ)⁻¹ * ∑ i : Fin m, |(G.toEuclideanLin x.val) i|, ?_⟩
    rintro _ ⟨y, rfl⟩
    dsimp only
    rw [gordonPrimalKernel_def, add_zero, PiLp.inner_apply]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, Matrix.toLpLin_apply]
    calc ∑ i : Fin m, (G *ᵥ x.val.ofLp) i * y.val i
        ≤ ∑ i : Fin m, |(G *ᵥ x.val.ofLp) i * y.val i| :=
          Finset.sum_le_sum fun i _ ↦ le_abs_self _
      _ = ∑ i : Fin m, |y.val i| * |(G *ᵥ x.val.ofLp) i| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [abs_mul, mul_comm]
      _ ≤ ∑ i : Fin m, (m : ℝ)⁻¹ * |(G *ᵥ x.val.ofLp) i| := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (y.property i) (abs_nonneg _)
      _ = (m : ℝ)⁻¹ * ∑ i : Fin m, |(G.toEuclideanLin x.val) i| := by
          rw [← Finset.mul_sum]; rfl
  have hbd_x : BddBelow (Set.range fun x : S_x ↦
      ⨆ y : S_y, gordonPrimalKernel (fun _ _ ↦ (0 : ℝ)) G x.val y.val) := by
    have : Nonempty S_y := hSy_ne.to_subtype
    refine ⟨-((m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin p, |G i j|), ?_⟩
    rintro _ ⟨x, rfl⟩
    refine le_ciSup_of_le (hbd_y x) ⟨0, fun i ↦ by simp [inv_nonneg.mpr hm_pos.le]⟩ ?_
    rw [gordonPrimalKernel_def]
    simp only [inner_zero_left, add_zero]
    exact neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr hm_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have hsup_le :
      (⨆ y : S_y, gordonPrimalKernel (fun _ _ ↦ (0 : ℝ)) G h y.val) ≤
        (m : ℝ)⁻¹ * ∑ i : Fin m, |(G.toEuclideanLin h) i| := by
    have : Nonempty S_y := hSy_ne.to_subtype
    refine ciSup_le fun y ↦ ?_
    rw [gordonPrimalKernel_def, add_zero, PiLp.inner_apply]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, Matrix.toLpLin_apply]
    calc ∑ i : Fin m, (G *ᵥ h.ofLp) i * y.val i
        ≤ ∑ i : Fin m, |(G *ᵥ h.ofLp) i * y.val i| :=
          Finset.sum_le_sum fun i _ ↦ le_abs_self _
      _ = ∑ i : Fin m, |y.val i| * |(G *ᵥ h.ofLp) i| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [abs_mul, mul_comm]
      _ ≤ ∑ i : Fin m, (m : ℝ)⁻¹ * |(G *ᵥ h.ofLp) i| := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (y.property i) (abs_nonneg _)
      _ = (m : ℝ)⁻¹ * ∑ i : Fin m, |(G.toEuclideanLin h) i| := by
          rw [← Finset.mul_sum]; rfl
  rw [gordonPrimalVal_def, gordonMinMax_def]
  exact ((ciInf_le hbd_x ⟨h, hh⟩).trans hsup_le).trans hlt.le

private lemma gordonAuxVal_gt_of_good {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p)
    {θ t c₀ η : ℝ} (ht : 1 ≤ t) (hη0 : 0 < η)
    (hc₀ : c₀ < t⁻¹ * ((1 + √θ) / 2 - (√θ + η) * (1 + η)))
    {g : Fin m → ℝ} {h_p : Fin p → ℝ}
    (hA : (1 + √θ) / 2 ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, max (-t) (min t (g i)) * g i)
    (hB : (m : ℝ)⁻¹ * ∑ i : Fin m, (max (-t) (min t (g i))) ^ 2 ≤ 1 + η)
    (hH : ‖WithLp.toLp 2 h_p‖ / √(m : ℝ) ≤ √θ + η) :
    c₀ < gordonAuxVal (Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1)
      {y : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, |y i| ≤ (m : ℝ)⁻¹}
      (fun _ _ ↦ (0 : ℝ)) g h_p := by
  let S_x : Set (EuclideanSpace ℝ (Fin p)) := Metric.sphere 0 1
  let S_y : Set (EuclideanSpace ℝ (Fin m)) := {y | ∀ i : Fin m, |y i| ≤ (m : ℝ)⁻¹}
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ht_pos : (0 : ℝ) < t := by linarith
  let clip : ℝ → ℝ := fun z ↦ max (-t) (min t z)
  have hclip_abs (z : ℝ) : |clip z| ≤ t := by
    dsimp [clip]; rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  let y₀ : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun i : Fin m ↦ ((m : ℝ) * t)⁻¹ * clip (g i)
  have hy₀_mem : y₀ ∈ S_y := fun i ↦ by
    change |((m : ℝ) * t)⁻¹ * clip (g i)| ≤ (m : ℝ)⁻¹
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (mul_nonneg hm_pos.le ht_pos.le)), mul_inv]
    calc ((m : ℝ)⁻¹ * t⁻¹) * |clip (g i)|
        ≤ ((m : ℝ)⁻¹ * t⁻¹) * t := mul_le_mul_of_nonneg_left (hclip_abs (g i)) (by positivity)
      _ = (m : ℝ)⁻¹ := by rw [mul_assoc, inv_mul_cancel₀ ht_pos.ne', mul_one]
  let B_m : ℝ := (m : ℝ)⁻¹ * ∑ i : Fin m, (clip (g i)) ^ 2
  have hB_nn : 0 ≤ B_m :=
    mul_nonneg (inv_nonneg.mpr hm_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hy₀_norm : ‖y₀‖ = t⁻¹ * (√(m : ℝ))⁻¹ * √B_m := by
    have hsq : ‖y₀‖ ^ 2 = (t⁻¹ * (√(m : ℝ))⁻¹ * √B_m) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : ∑ i : Fin m, ‖y₀ i‖ ^ 2 =
          ((m : ℝ) * t)⁻¹ ^ 2 * ∑ i : Fin m, (clip (g i)) ^ 2 := by
        simp only [y₀, Real.norm_eq_abs, sq_abs, mul_pow, ← Finset.mul_sum]
      have hB_sq : (√B_m) ^ 2 = B_m := Real.sq_sqrt hB_nn
      have hsq_m : (√(m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
      rw [h1, mul_pow, mul_pow, inv_pow, inv_pow, inv_pow, hB_sq, hsq_m]
      dsimp only [B_m]
      field_simp [hm_pos.ne', ht_pos.ne']
    nlinarith [norm_nonneg y₀,
      mul_nonneg (mul_nonneg (inv_nonneg.mpr ht_pos.le) (inv_nonneg.mpr (Real.sqrt_nonneg m)))
        (Real.sqrt_nonneg B_m)]
  have hsqrtB : √B_m ≤ 1 + η := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    have : B_m ≤ 1 + η := hB
    nlinarith [sq_nonneg η]
  have hprod_le : (‖WithLp.toLp 2 h_p‖ / √(m : ℝ)) * √B_m ≤ (√θ + η) * (1 + η) :=
    mul_le_mul hH hsqrtB (Real.sqrt_nonneg B_m) (by positivity)
  have hSx_ne : S_x.Nonempty := ⟨EuclideanSpace.single ⟨0, hp⟩ (1 : ℝ), by simp [S_x]⟩
  have hSy_ne : S_y.Nonempty := ⟨y₀, hy₀_mem⟩
  have : Nonempty S_x := hSx_ne.to_subtype
  have : Nonempty S_y := hSy_ne.to_subtype
  have hpt (x : EuclideanSpace ℝ (Fin p)) (hx : x ∈ S_x) :
      t⁻¹ * ((1 + √θ) / 2 - (√θ + η) * (1 + η)) ≤
        gordonAuxKernel (fun _ _ ↦ (0 : ℝ)) g h_p x y₀ := by
    have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    rw [gordonAuxKernel_def, add_zero, hx_norm, one_mul]
    have hterm1 : ⟪y₀, WithLp.toLp 2 g⟫ =
        t⁻¹ * ((m : ℝ)⁻¹ * ∑ i : Fin m, clip (g i) * g i) := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, y₀]
      have hrewrite : ∑ i : Fin m, g i * (((m : ℝ) * t)⁻¹ * clip (g i)) =
          t⁻¹ * ((m : ℝ)⁻¹ * ∑ i : Fin m, clip (g i) * g i) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_inv]; ring
      exact hrewrite
    have hcs : -‖WithLp.toLp 2 h_p‖ ≤ ⟪x, WithLp.toLp 2 h_p⟫ := by
      have h := abs_real_inner_le_norm x (WithLp.toLp 2 h_p)
      rw [hx_norm, one_mul] at h
      exact neg_le_of_abs_le h
    have hterm2 : -(t⁻¹ * (‖WithLp.toLp 2 h_p‖ / √(m : ℝ)) * √B_m) ≤
        ‖y₀‖ * ⟪x, WithLp.toLp 2 h_p⟫ := by
      rw [hy₀_norm]
      calc -(t⁻¹ * (‖WithLp.toLp 2 h_p‖ / √(m : ℝ)) * √B_m)
          = (t⁻¹ * (√(m : ℝ))⁻¹ * √B_m) * (-‖WithLp.toLp 2 h_p‖) := by
            rw [div_eq_mul_inv]; ring
        _ ≤ (t⁻¹ * (√(m : ℝ))⁻¹ * √B_m) * ⟪x, WithLp.toLp 2 h_p⟫ :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
    calc t⁻¹ * ((1 + √θ) / 2 - (√θ + η) * (1 + η))
        ≤ t⁻¹ * (((m : ℝ)⁻¹ * ∑ i : Fin m, clip (g i) * g i) -
            (‖WithLp.toLp 2 h_p‖ / √(m : ℝ)) * √B_m) := by
          gcongr
      _ = t⁻¹ * ((m : ℝ)⁻¹ * ∑ i : Fin m, clip (g i) * g i) -
            t⁻¹ * (‖WithLp.toLp 2 h_p‖ / √(m : ℝ)) * √B_m := by ring
      _ ≤ ⟪y₀, WithLp.toLp 2 g⟫ + ‖y₀‖ * ⟪x, WithLp.toLp 2 h_p⟫ := by
          linarith [hterm1, hterm2]
  have hbd_y (x : S_x) : BddAbove (Set.range fun y : S_y ↦
      gordonAuxKernel (fun _ _ ↦ (0 : ℝ)) g h_p x.val y.val) := by
    have hx_norm : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
    refine ⟨(∑ i : Fin m, (m : ℝ)⁻¹ * |g i|) + (√(m : ℝ) * (m : ℝ)⁻¹) * ‖WithLp.toLp 2 h_p‖, ?_⟩
    rintro _ ⟨y, rfl⟩
    dsimp only
    rw [gordonAuxKernel_def, add_zero, hx_norm, one_mul, PiLp.inner_apply]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    have h1 : ∑ i : Fin m, g i * y.val i ≤ ∑ i : Fin m, (m : ℝ)⁻¹ * |g i| :=
      Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans <| by
        rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (y.property i) (abs_nonneg _)
    have hy_norm : ‖y.val‖ ≤ √(m : ℝ) * (m : ℝ)⁻¹ := by
      have hsq : ‖y.val‖ ^ 2 ≤ (√(m : ℝ) * (m : ℝ)⁻¹) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin m, ‖y.val i‖ ^ 2
            ≤ ∑ _ : Fin m, ((m : ℝ)⁻¹) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              rw [Real.norm_eq_abs]
              exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (y.property i)
          _ = (√(m : ℝ) * (m : ℝ)⁻¹) ^ 2 := by
              simp [mul_pow, Real.sq_sqrt hm_pos.le]
      nlinarith [norm_nonneg y.val, mul_nonneg (Real.sqrt_nonneg m) (inv_nonneg.mpr hm_pos.le)]
    have h2 : ‖y.val‖ * ⟪x.val, WithLp.toLp 2 h_p⟫ ≤
        (√(m : ℝ) * (m : ℝ)⁻¹) * ‖WithLp.toLp 2 h_p‖ := by
      have hinner : ⟪x.val, WithLp.toLp 2 h_p⟫ ≤ ‖WithLp.toLp 2 h_p‖ :=
        (real_inner_le_norm _ _).trans_eq (by rw [hx_norm, one_mul])
      exact (mul_le_mul_of_nonneg_left hinner (norm_nonneg y.val)).trans
        (mul_le_mul_of_nonneg_right hy_norm (norm_nonneg _))
    exact add_le_add h1 h2
  rw [gordonAuxVal_def, gordonMinMax_def]
  refine lt_of_lt_of_le hc₀ (le_ciInf fun x ↦ ?_)
  exact (hpt x.val x.property).trans (le_ciSup (hbd_y x) ⟨y₀, hy₀_mem⟩)

private lemma measureReal_pi_norm_div_sqrt_gt_le {m p : ℕ} (hm : 1 ≤ m) {θ η : ℝ}
    (hθ0 : 0 ≤ θ) (hη : 0 < η) (hmp : (p : ℝ) ≤ θ * (m : ℝ)) :
    (Measure.pi fun _ : Fin p ↦ gaussianReal 0 1).real
        {h_p : Fin p → ℝ | √θ + η < ‖WithLp.toLp 2 h_p‖ / √(m : ℝ)} ≤
      1 / (η ^ 2 * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let ν := Measure.pi fun _ : Fin p ↦ gaussianReal 0 1
  let μ := stdGaussian (EuclideanSpace ℝ (Fin p))
  let normFun : EuclideanSpace ℝ (Fin p) → ℝ := fun x ↦ ‖x‖
  have hlip : LipschitzWith 1 normFun := lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm]
    exact abs_norm_sub_norm_le x y
  have hmem : MemLp normFun 2 μ := IsGaussian.memLp_two_id.norm
  have hvar : Var[normFun; μ] ≤ 1 := by
    have hpoinc := TauCeti.Probability.poincareInequality_stdGaussian (EuclideanSpace ℝ (Fin p))
    simpa using hpoinc.variance_le_of_lipschitzWith zero_le_one hlip hmem
  have hmap : ν.map (WithLp.toLp 2) = μ := ProbabilityTheory.map_pi_eq_stdGaussian
  have hmp_toLp : MeasurePreserving (WithLp.toLp 2 : (Fin p → ℝ) → EuclideanSpace ℝ (Fin p)) ν μ :=
    ⟨(PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).measurable, hmap⟩
  have hexp_le_sqrt_p : ∫ x, normFun x ∂μ ≤ √(p : ℝ) := by
    have hgc := TauCeti.Probability.integral_norm_toEuclideanLin_pi_gaussianReal_le_sqrt_trace
      (1 : Matrix (Fin p) (Fin p) ℝ)
    have htr : ((1 : Matrix (Fin p) (Fin p) ℝ)ᵀ * 1).trace = (p : ℝ) := by simp [Matrix.trace]
    have hlin (g : Fin p → ℝ) :
        (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin (WithLp.toLp 2 g) = WithLp.toLp 2 g := by
      ext i; simp
    simp_rw [hlin, htr] at hgc
    rw [← hmap, integral_map (PiLp.continuous_toLp 2 _).measurable.aemeasurable
      continuous_norm.aestronglyMeasurable]
    exact hgc
  have hexp_le : ∫ x, normFun x ∂μ ≤ √θ * √(m : ℝ) := by
    calc ∫ x, normFun x ∂μ
        ≤ √(p : ℝ) := hexp_le_sqrt_p
      _ ≤ √(θ * (m : ℝ)) := Real.sqrt_le_sqrt hmp
      _ = √θ * √(m : ℝ) := Real.sqrt_mul hθ0 (m : ℝ)
  let S : Set (EuclideanSpace ℝ (Fin p)) := {x | η * √(m : ℝ) ≤ |normFun x - μ[normFun]|}
  have hS_meas : MeasurableSet S :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp (continuous_norm.measurable.sub measurable_const))
  have hsub : {h_p : Fin p → ℝ | √θ + η < ‖WithLp.toLp 2 h_p‖ / √(m : ℝ)} ⊆
      (WithLp.toLp 2) ⁻¹' S := by
    intro h_p hh_p
    simp only [mem_preimage, mem_ofPred_eq, S, normFun] at hh_p ⊢
    have hlt : (√θ + η) * √(m : ℝ) < ‖WithLp.toLp 2 h_p‖ :=
      (lt_div_iff₀ (Real.sqrt_pos.mpr hm_pos)).mp hh_p
    have hdiff : η * √(m : ℝ) < ‖WithLp.toLp 2 h_p‖ - μ[normFun] := by
      linarith [hexp_le]
    exact hdiff.le.trans (le_abs_self _)
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hmem
    (mul_pos hη (Real.sqrt_pos.mpr hm_pos))
  have hcheb_real : μ.real S ≤ Var[normFun; μ] / (η * √(m : ℝ)) ^ 2 := by
    rw [Measure.real_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)))
  calc ν.real {h_p : Fin p → ℝ | √θ + η < ‖WithLp.toLp 2 h_p‖ / √(m : ℝ)}
      ≤ ν.real ((WithLp.toLp 2) ⁻¹' S) := measureReal_mono hsub
    _ = μ.real S := hmp_toLp.measureReal_preimage hS_meas.nullMeasurableSet
    _ ≤ Var[normFun; μ] / (η * √(m : ℝ)) ^ 2 := hcheb_real
    _ = Var[normFun; μ] / (η ^ 2 * (m : ℝ)) := by rw [mul_pow, Real.sq_sqrt hm_pos.le]
    _ ≤ 1 / (η ^ 2 * (m : ℝ)) :=
        div_le_div_of_nonneg_right hvar (mul_nonneg (sq_nonneg η) hm_pos.le)

/-- Uniform $\ell_1$ small-ball lower bound for tall standard Gaussian matrices:
if `m n → ∞` and `1 ≤ m n` with `p n ≤ θ * m n` (`0 ≤ θ < 1`), there exists `c₀ > 0`
such that `ℙ(∃ h ∈ S^{p_n - 1}, (m n)⁻¹ ∑ i, |(G h)_i| < c₀) → 0` as `n → ∞`. -/
theorem gordon_ellOne_smallBall_tendsto
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    {m p : ℕ → ℕ}
    (hm : Tendsto m atTop atTop)
    (hmp : ∀ᶠ n : ℕ in atTop, 1 ≤ m n ∧ (p n : ℝ) ≤ θ * (m n : ℝ)) :
    ∃ c₀ > (0 : ℝ), Tendsto (fun n : ℕ ↦
      (TauCeti.Probability.stdGaussianMatrix (m n) (p n)).real
        {G : Matrix (Fin (m n)) (Fin (p n)) ℝ |
          ∃ h ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (p n))) 1,
            (m n : ℝ)⁻¹ * ∑ i : Fin (m n), |(G.toEuclideanLin h) i| < c₀})
      atTop (𝓝 0) := by
  have hsqrtθ_lt : √θ < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hθ1)
  have hL_lt : (1 + √θ) / 2 < 1 := by linarith
  obtain ⟨t, ht1, ht_prob⟩ := exists_nat_pos_gaussianReal_abs_le_gt hL_lt
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
  let c₀ : ℝ := (1 - √θ) / (8 * (t : ℝ))
  have hc₀_pos : 0 < c₀ := div_pos (sub_pos.mpr hsqrtθ_lt) (by positivity)
  refine ⟨c₀, hc₀_pos, ?_⟩
  let η : ℝ := (1 - √θ) / 16
  have hη0 : 0 < η := by dsimp [η]; linarith
  have hη1 : η ≤ 1 := by
    have hsqrt_nn : 0 ≤ √θ := Real.sqrt_nonneg θ
    dsimp [η]; linarith
  have hc₀_lt : c₀ < (t : ℝ)⁻¹ * ((1 + √θ) / 2 - (√θ + η) * (1 + η)) := by
    have hpoly : (√θ + η) * (1 + η) ≤ √θ + 3 * η := by
      have h1 : √θ * η ≤ η := mul_le_of_le_one_left hη0.le hsqrtθ_lt.le
      have h2 : η * η ≤ η := mul_le_of_le_one_right hη0.le hη1
      nlinarith
    have hgap : (1 - √θ) / 8 < (1 + √θ) / 2 - (√θ + η) * (1 + η) := by
      dsimp [η] at hpoly ⊢; linarith
    calc c₀ = (t : ℝ)⁻¹ * ((1 - √θ) / 8) := by dsimp [c₀]; ring
      _ < (t : ℝ)⁻¹ * ((1 + √θ) / 2 - (√θ + η) * (1 + η)) :=
          mul_lt_mul_of_pos_left hgap (inv_pos.mpr ht_pos)
  let clip : ℝ → ℝ := fun z ↦ max (-(t : ℝ)) (min (t : ℝ) z)
  let fA : ℝ → ℝ := fun z ↦ clip z * z
  let fB : ℝ → ℝ := fun z ↦ (clip z) ^ 2
  have hfA_meas : Measurable fA :=
    ((continuous_const.max (continuous_const.min continuous_id)).mul continuous_id).measurable
  have hfB_meas : Measurable fB :=
    ((continuous_const.max (continuous_const.min continuous_id)).pow 2).measurable
  have hfA_int : Integrable fA (gaussianReal 0 1) := integrable_clip_mul_id ht_pos.le
  have hfB_int : Integrable fB (gaussianReal 0 1) := integrable_clip_sq
  have hmeanA : (1 + √θ) / 2 < ∫ z, fA z ∂(gaussianReal 0 1) := by
    rw [gaussian_clip_ibp ht_pos.le]; exact ht_prob
  have hmeanB : ∫ z, fB z ∂(gaussianReal 0 1) < 1 + η := by
    have hle1 : ∫ z, fB z ∂(gaussianReal 0 1) ≤ ∫ z, fA z ∂(gaussianReal 0 1) :=
      integral_mono hfB_int hfA_int (clip_sq_le_clip_mul ht_pos.le)
    have hle2 : ∫ z, fA z ∂(gaussianReal 0 1) ≤ 1 := by
      rw [gaussian_clip_ibp ht_pos.le]
      exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    linarith
  have hT1 : Tendsto (fun n : ℕ ↦
      (Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1).real
        {g : Fin (m n) → ℝ | (m n : ℝ)⁻¹ * ∑ i : Fin (m n), fA (g i) < (1 + √θ) / 2})
      atTop (𝓝 0) :=
    (measureReal_pi_avg_lt_tendsto_zero (gaussianReal 0 1) hfA_meas hfA_int hmeanA).comp hm
  have hT2 : Tendsto (fun n : ℕ ↦
      (Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1).real
        {g : Fin (m n) → ℝ | 1 + η < (m n : ℝ)⁻¹ * ∑ i : Fin (m n), fB (g i)})
      atTop (𝓝 0) :=
    (measureReal_pi_avg_gt_tendsto_zero (gaussianReal 0 1) hfB_meas hfB_int hmeanB).comp hm
  have hT3 : Tendsto (fun n : ℕ ↦ 1 / (η ^ 2 * (m n : ℝ))) atTop (𝓝 0) := by
    have h_inv : Tendsto (fun k : ℕ ↦ (1 / η ^ 2) * (1 / (k : ℝ))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ (1 / η ^ 2) * (1 / (k : ℝ))) atTop (𝓝 ((1 / η ^ 2) * 0)) :=
        tendsto_one_div_atTop_nhds_zero_nat.const_mul (1 / η ^ 2)
      simpa using h0
    refine (h_inv.comp hm).congr fun n ↦ ?_
    dsimp only [Function.comp_apply]; ring_nf
  let rhs : ℕ → ℝ := fun n ↦
    2 * ((Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1).real
        {g : Fin (m n) → ℝ | (m n : ℝ)⁻¹ * ∑ i : Fin (m n), fA (g i) < (1 + √θ) / 2} +
      (Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1).real
        {g : Fin (m n) → ℝ | 1 + η < (m n : ℝ)⁻¹ * ∑ i : Fin (m n), fB (g i)} +
      1 / (η ^ 2 * (m n : ℝ)))
  have hrhs_tend : Tendsto rhs atTop (𝓝 0) := by
    simpa [rhs] using ((hT1.add hT2).add hT3).const_mul 2
  have hle_rhs : ∀ᶠ n : ℕ in atTop,
      (TauCeti.Probability.stdGaussianMatrix (m n) (p n)).real
        {G : Matrix (Fin (m n)) (Fin (p n)) ℝ |
          ∃ h ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (p n))) 1,
            (m n : ℝ)⁻¹ * ∑ i : Fin (m n), |(G.toEuclideanLin h) i| < c₀} ≤ rhs n := by
    filter_upwards [hmp] with n ⟨hm_n, hmp_n⟩
    by_cases hp0 : p n = 0
    · have hz : (TauCeti.Probability.stdGaussianMatrix (m n) (p n)).real
          {G : Matrix (Fin (m n)) (Fin (p n)) ℝ |
            ∃ h ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (p n))) 1,
              (m n : ℝ)⁻¹ * ∑ i : Fin (m n), |(G.toEuclideanLin h) i| < c₀} = 0 := by
        rw [hp0]; exact (ellOne_smallBall_zero_cols (m n) c₀).2
      rw [hz]
      have h3_nn : 0 ≤ 1 / (η ^ 2 * (m n : ℝ)) := by positivity
      exact mul_nonneg two_pos.le (add_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg)
        h3_nn)
    · have hp_n : 1 ≤ p n := Nat.pos_of_ne_zero hp0
      let S_x : Set (EuclideanSpace ℝ (Fin (p n))) := Metric.sphere 0 1
      let S_y : Set (EuclideanSpace ℝ (Fin (m n))) :=
        {y | ∀ i : Fin (m n), |y i| ≤ (m n : ℝ)⁻¹}
      have hSx_c : IsCompact S_x := isCompact_sphere 0 1
      have hSx_ne : S_x.Nonempty := ⟨EuclideanSpace.single ⟨0, hp_n⟩ (1 : ℝ), by simp [S_x]⟩
      have hSy_c : IsCompact S_y := isCompact_ellOne_dual_box (m n)
      have hSy_ne : S_y.Nonempty :=
        ⟨0, fun i ↦ by simp [show (0 : ℝ) ≤ (m n : ℝ)⁻¹ by positivity]⟩
      have hprimal_sub :
          {G : Matrix (Fin (m n)) (Fin (p n)) ℝ |
            ∃ h ∈ S_x, (m n : ℝ)⁻¹ * ∑ i : Fin (m n), |(G.toEuclideanLin h) i| < c₀} ⊆
          {G | gordonPrimalVal S_x S_y (fun _ _ ↦ (0 : ℝ)) G ≤ c₀} :=
        fun _ hG ↦ gordonPrimalVal_le_ellOne_of_mem hm_n hp_n hG
      have hgordon := gordon_compact_measureReal_le_le hSx_c hSx_ne hSy_c hSy_ne
        (ψ := fun _ _ ↦ (0 : ℝ)) continuousOn_const c₀
      let μm := Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1
      let μp := Measure.pi fun _ : Fin (p n) ↦ gaussianReal 0 1
      let E₁ : Set (Fin (m n) → ℝ) :=
        {g | (m n : ℝ)⁻¹ * ∑ i : Fin (m n), fA (g i) < (1 + √θ) / 2}
      let E₂ : Set (Fin (m n) → ℝ) :=
        {g | 1 + η < (m n : ℝ)⁻¹ * ∑ i : Fin (m n), fB (g i)}
      let E₃ : Set (Fin (p n) → ℝ) :=
        {h_p | √θ + η < ‖WithLp.toLp 2 h_p‖ / √(m n : ℝ)}
      have haux_sub :
          {q : (Fin (m n) → ℝ) × (Fin (p n) → ℝ) |
            gordonAuxVal S_x S_y (fun _ _ ↦ (0 : ℝ)) q.1 q.2 ≤ c₀} ⊆
          (E₁ ×ˢ univ) ∪ (E₂ ×ˢ univ) ∪ (univ ×ˢ E₃) := by
        intro ⟨g, h_p⟩ hq
        by_contra hnot
        simp only [mem_union, mem_prod, mem_univ, and_true, true_and, not_or, E₁, E₂, E₃,
          mem_ofPred_eq, not_lt] at hnot
        have hgt := gordonAuxVal_gt_of_good hm_n hp_n
          (by exact_mod_cast ht1) hη0 hc₀_lt hnot.1.1 hnot.1.2 hnot.2
        exact absurd (hq : gordonAuxVal S_x S_y (fun _ _ ↦ (0 : ℝ)) g h_p ≤ c₀) (not_le.mpr hgt)
      have hunion :
          (μm.prod μp).real ((E₁ ×ˢ univ) ∪ (E₂ ×ˢ univ) ∪ (univ ×ˢ E₃)) ≤
            μm.real E₁ + μm.real E₂ + μp.real E₃ := by
        have hprod1 : (μm.prod μp).real (E₁ ×ˢ (univ : Set (Fin (p n) → ℝ))) = μm.real E₁ := by
          simp [Measure.real_def, Measure.prod_prod]
        have hprod2 : (μm.prod μp).real (E₂ ×ˢ (univ : Set (Fin (p n) → ℝ))) = μm.real E₂ := by
          simp [Measure.real_def, Measure.prod_prod]
        have hprod3 : (μm.prod μp).real ((univ : Set (Fin (m n) → ℝ)) ×ˢ E₃) = μp.real E₃ := by
          simp [Measure.real_def, Measure.prod_prod]
        calc (μm.prod μp).real ((E₁ ×ˢ univ) ∪ (E₂ ×ˢ univ) ∪ (univ ×ˢ E₃))
            ≤ (μm.prod μp).real ((E₁ ×ˢ univ) ∪ (E₂ ×ˢ univ)) +
                (μm.prod μp).real (univ ×ˢ E₃) := measureReal_union_le _ _
          _ ≤ (μm.prod μp).real (E₁ ×ˢ univ) + (μm.prod μp).real (E₂ ×ˢ univ) +
                (μm.prod μp).real (univ ×ˢ E₃) := by
              gcongr; exact measureReal_union_le _ _
          _ = μm.real E₁ + μm.real E₂ + μp.real E₃ := by
              rw [hprod1, hprod2, hprod3]
      have hE3 := measureReal_pi_norm_div_sqrt_gt_le hm_n hθ0 hη0 hmp_n
      calc (TauCeti.Probability.stdGaussianMatrix (m n) (p n)).real
            {G | ∃ h ∈ S_x, (m n : ℝ)⁻¹ * ∑ i : Fin (m n), |(G.toEuclideanLin h) i| < c₀}
          ≤ (TauCeti.Probability.stdGaussianMatrix (m n) (p n)).real
              {G | gordonPrimalVal S_x S_y (fun _ _ ↦ (0 : ℝ)) G ≤ c₀} :=
            measureReal_mono hprimal_sub
        _ ≤ 2 * (μm.prod μp).real
              {q | gordonAuxVal S_x S_y (fun _ _ ↦ (0 : ℝ)) q.1 q.2 ≤ c₀} := hgordon
        _ ≤ 2 * (μm.prod μp).real ((E₁ ×ˢ univ) ∪ (E₂ ×ˢ univ) ∪ (univ ×ˢ E₃)) := by
            have hmono := measureReal_mono (μ := μm.prod μp) haux_sub (measure_ne_top _ _)
            gcongr
        _ ≤ 2 * (μm.real E₁ + μm.real E₂ + μp.real E₃) := by gcongr
        _ ≤ rhs n := by dsimp only [rhs]; gcongr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tend
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hle_rhs

end EllOneSmallBall

/-! ### 3. Arbitrary `m`-row submatrix reduction -/

section SubmatrixReduction

private lemma measurableSet_ellOne_smallBall (m p : ℕ) (c : ℝ) :
    MeasurableSet
      {G : Matrix (Fin m) (Fin p) ℝ |
        ∃ h ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
          (m : ℝ)⁻¹ * ∑ j : Fin m, |(G.toEuclideanLin h) j| < c} := by
  by_cases hp0 : p = 0
  · subst hp0
    rw [(ellOne_smallBall_zero_cols m c).1]
    exact MeasurableSet.empty
  · have hp_pos : 0 < p := Nat.pos_of_ne_zero hp0
    let S_x : Set (EuclideanSpace ℝ (Fin p)) := Metric.sphere 0 1
    have : Nonempty S_x := ⟨⟨EuclideanSpace.single ⟨0, hp_pos⟩ (1 : ℝ), by simp [S_x]⟩⟩
    let F : Matrix (Fin m) (Fin p) ℝ → EuclideanSpace ℝ (Fin p) → ℝ :=
      fun G h ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, |(G.toEuclideanLin h) j|
    let mInf : Matrix (Fin m) (Fin p) ℝ → ℝ := fun G ↦ ⨅ h : S_x, F G h
    have hF_nonneg (G : Matrix (Fin m) (Fin p) ℝ) (h : S_x) : 0 ≤ F G h.val := by
      dsimp only [F]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hF_bdd (G : Matrix (Fin m) (Fin p) ℝ) :
        BddBelow (Set.range fun h : S_x ↦ F G h.val) :=
      ⟨0, Set.forall_mem_range.mpr (hF_nonneg G)⟩
    have hset :
        {G : Matrix (Fin m) (Fin p) ℝ |
          ∃ h ∈ S_x, (m : ℝ)⁻¹ * ∑ j : Fin m, |(G.toEuclideanLin h) j| < c} =
        mInf ⁻¹' Set.Iio c := by
      ext G
      simp only [mem_ofPred_eq, mem_preimage, mem_Iio, mInf]
      rw [ciInf_lt_iff (hF_bdd G)]
      exact ⟨fun ⟨h, hh, hlt⟩ ↦ ⟨⟨h, hh⟩, hlt⟩, fun ⟨h, hlt⟩ ↦ ⟨h.val, h.property, hlt⟩⟩
    have hmInf_cont : Continuous mInf := by
      refine continuous_iff_continuousAt.mpr fun G₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      have hδ_cont : Continuous (fun G : Matrix (Fin m) (Fin p) ℝ ↦
          (m : ℝ)⁻¹ * ∑ j : Fin m, ∑ r : Fin p, |G j r - G₀ j r|) := by fun_prop
      refine ((hδ_cont.tendsto G₀).eventually (by simpa using gt_mem_nhds hε)).mono fun G hG ↦ ?_
      have hpt (h : S_x) :
          |F G h.val - F G₀ h.val| ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, ∑ r : Fin p, |G j r - G₀ j r| := by
        have hnorm : ‖h.val‖ = 1 := mem_sphere_zero_iff_norm.mp h.property
        dsimp only [F]
        rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg m))
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
        have hdiff : (G.toEuclideanLin h.val) j - (G₀.toEuclideanLin h.val) j =
            ∑ r : Fin p, (G j r - G₀ j r) * h.val r := by
          simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib,
            sub_mul]
        rw [hdiff]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
        rw [abs_mul]
        have hr : |h.val r| ≤ 1 := by
          simpa [Real.norm_eq_abs, hnorm] using PiLp.norm_apply_le h.val r
        exact mul_le_of_le_one_right (abs_nonneg _) hr
      have hle (A B : Matrix (Fin m) (Fin p) ℝ)
          (hAB : ∀ h : S_x, F A h.val ≤ F B h.val +
            (m : ℝ)⁻¹ * ∑ j : Fin m, ∑ r : Fin p, |G j r - G₀ j r|) :
          mInf A - mInf B ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, ∑ r : Fin p, |G j r - G₀ j r| := by
        have hlow : mInf A - (m : ℝ)⁻¹ * ∑ j : Fin m, ∑ r : Fin p, |G j r - G₀ j r| ≤ mInf B :=
          le_ciInf fun h ↦ sub_le_iff_le_add.mpr ((ciInf_le (hF_bdd A) h).trans (hAB h))
        linarith
      rw [Real.dist_eq]
      refine (abs_sub_le_iff.mpr ⟨hle G G₀ fun h ↦ ?_, hle G₀ G fun h ↦ ?_⟩).trans_lt hG
      · linarith [(abs_le.mp (hpt h)).2]
      · linarith [(abs_le.mp (hpt h)).1]
    rw [hset]
    exact hmInf_cont.measurable measurableSet_Iio

/-- Submatrix reduction for uniform $\ell_1$ small-ball events: for any injective index map
`ι : Fin m ↪ Fin k`, the `m`-row submatrix `(i, j) ↦ G (ι i) j` of `G ~ stdGaussianMatrix k p`
has the exact same $\ell_1$ small-ball probability as `G' ~ stdGaussianMatrix m p`. -/
theorem measureReal_stdGaussianMatrix_submatrix_ellOne_eq
    {m k p : ℕ} (ι : Fin m ↪ Fin k) (c : ℝ) :
    (TauCeti.Probability.stdGaussianMatrix k p).real
        {G : Matrix (Fin k) (Fin p) ℝ |
          ∃ h ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
            (m : ℝ)⁻¹ * ∑ j : Fin m, |(G.toEuclideanLin h) (ι j)| < c} =
      (TauCeti.Probability.stdGaussianMatrix m p).real
        {G' : Matrix (Fin m) (Fin p) ℝ |
          ∃ h ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
            (m : ℝ)⁻¹ * ∑ j : Fin m, |(G'.toEuclideanLin h) j| < c} := by
  classical
  let Q : Matrix (Fin k) (Fin m) ℝ := Matrix.of fun i j ↦ if i = ι j then 1 else 0
  have hQ : Qᵀ * Q = 1 := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Q, Matrix.one_apply]
    have hsum : ∑ i : Fin k, (if i = ι j₁ then (1 : ℝ) else 0) * (if i = ι j₂ then 1 else 0) =
        if ι j₁ = ι j₂ then 1 else 0 := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [hsum, ι.injective.eq_iff]
  have hmp := TauCeti.Probability.measurePreserving_transpose_mul_stdGaussianMatrix (n := p) hQ
  let S_tgt : Set (Matrix (Fin m) (Fin p) ℝ) :=
    {G' | ∃ h ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
      (m : ℝ)⁻¹ * ∑ j : Fin m, |(G'.toEuclideanLin h) j| < c}
  have hS_meas : MeasurableSet S_tgt := measurableSet_ellOne_smallBall m p c
  have hpre :
      {G : Matrix (Fin k) (Fin p) ℝ |
        ∃ h ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
          (m : ℝ)⁻¹ * ∑ j : Fin m, |(G.toEuclideanLin h) (ι j)| < c} =
      (fun G : Matrix (Fin k) (Fin p) ℝ ↦ Qᵀ * G) ⁻¹' S_tgt := by
    ext G
    have hlin (h : EuclideanSpace ℝ (Fin p)) (j : Fin m) :
        ((Qᵀ * G).toEuclideanLin h) j = (G.toEuclideanLin h) (ι j) := by
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.of_apply, Q, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [mem_ofPred_eq, mem_preimage, S_tgt]
    refine exists_congr fun h ↦ and_congr_right fun _ ↦ ?_
    simp_rw [hlin h]
  rw [hpre]
  exact hmp.measureReal_preimage hS_meas.nullMeasurableSet

end SubmatrixReduction

end ProbabilityTheory

end
