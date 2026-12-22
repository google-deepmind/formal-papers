module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Concentration.HansonWright.Basic
import PaperLib.Statistics.Whitening.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Euclidean Norm Moment Bounds and Sample Covariance Concentration

This module establishes two fundamental non-asymptotic results for centered multivariate Gaussian
vectors in `ℝ^d` under standard Lean axioms:

1. **Euclidean norm first-moment bounds**: for a centered Gaussian vector `Z ~ N(0, K)` with
   positive semidefinite covariance `K ∈ ℝ^{d × d}`,
   `√((2 / π) · tr(K)) ≤ 𝔼[‖Z‖] ≤ √(tr(K))`,
   proved via the spectral decomposition `K = U Λ Uᵀ`, exact second-moment evaluation
   `𝔼[‖Z‖²] = tr(K)`, Cauchy–Schwarz/Jensen, and concavity of the square root on the simplex.
2. **Sample covariance operator-norm concentration**: for i.i.d. centered Gaussian vectors
   `X₁, …, Xₙ ~ N(0, K)` (`n ≥ 1`) with positive semidefinite covariance `K ∈ ℝ^{d × d}` and
   empirical covariance `K̂ₙ = n⁻¹ ∑_{k=1}^n Xₖ Xₖᵀ`, there is an absolute constant `c₀ > 0` such
   that for every `u > 0`,
   `ℙ(‖K̂ₙ - K‖ > c₀ ‖K‖ max(√((d + u) / n), (d + u) / n)) ≤ 2 exp(-u)`,
   proved via whitening reduction to `N(0, I_d)`, a `1/4`-net covering argument on the unit
   sphere of cardinality at most `9^d`, and two-sided sub-gamma concentration for chi-squared
   deviations.

## Main declarations

* `ProbabilityTheory.integral_norm_multivariateGaussian_le_sqrt_trace`: upper bound
  `∫ ω, ‖Z ω‖ ∂P ≤ Real.sqrt K.trace` for `Z ~ N(0, K)`.
* `ProbabilityTheory.sqrt_two_div_pi_mul_trace_le_integral_norm_multivariateGaussian`: lower bound
  `Real.sqrt ((2 / Real.pi) * K.trace) ≤ ∫ ω, ‖Z ω‖ ∂P` for `Z ~ N(0, K)`.
* `ProbabilityTheory.subgaussian_sampleCovariance_opNorm_bound`: non-asymptotic `L²` operator-norm
  concentration bound for the empirical covariance matrix of i.i.d. centered Gaussian vectors.

## References

* Ulysse Naepels, Paul Freulon, Victor M. Panaretos, *Graphical Modeling from Marginal
  Information via Optimal Transport*, arXiv:2610.40070 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Matrix MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Gaussian Euclidean norm moment bounds -/

section NormMoments

private lemma norm_toEuclideanLin_unitary {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖(U : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, ContinuousLinearMap.coe_coe,
    Matrix.inner_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    ← star_eq_conjTranspose, Matrix.mulVec_mulVec, Unitary.coe_star_mul_self, Matrix.one_mulVec]
  rfl

private lemma multivariateGaussian_zero_eq_map_pi {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosSemidef) :
    multivariateGaussian 0 K =
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map
        (fun y : Fin d → ℝ ↦
          ((hK.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
            Matrix.diagonal (fun i ↦ Real.sqrt (hK.isHermitian.eigenvalues i))).toEuclideanLin
              (WithLp.toLp 2 y)) := by
  set U : Matrix (Fin d) (Fin d) ℝ := ↑hK.isHermitian.eigenvectorUnitary
  set lam : Fin d → ℝ := hK.isHermitian.eigenvalues
  set D : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun i ↦ Real.sqrt (lam i))
  have hUD : (U * D) * (1 : Matrix (Fin d) (Fin d) ℝ) * (U * D)ᵀ = K := by
    rw [Matrix.mul_one, Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc U D Dᵀ]
    have hDD : D * Dᵀ = Matrix.diagonal lam := by
      rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
      ext i j; simp only [Matrix.diagonal_apply]
      split_ifs with hij
      · subst hij; exact Real.mul_self_sqrt (hK.eigenvalues_nonneg i)
      · rfl
    rw [hDD]
    simpa [U, lam, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
      hK.isHermitian.spectral_theorem.symm
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosSemidef.one (U * D) 0
  simp only [map_zero, add_zero, hUD] at haff
  rw [← haff, TauCeti.Probability.multivariateGaussian_one_eq_map_pi, Measure.map_map]
  · rfl
  · exact ((U * D).toEuclideanLin.toContinuousLinearMap.continuous).measurable
  · exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable

private lemma norm_spectral_map_eq_sqrt_sum {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosSemidef) (y : Fin d → ℝ) :
    ‖((hK.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
      Matrix.diagonal (fun i ↦ Real.sqrt (hK.isHermitian.eigenvalues i))).toEuclideanLin
        (WithLp.toLp 2 y)‖ =
      Real.sqrt (∑ i : Fin d, hK.isHermitian.eigenvalues i * y i ^ 2) := by
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, ContinuousLinearMap.coe_coe, map_mul,
    mul_apply_eq_comp, ← ContinuousLinearMap.coe_coe,
    Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, norm_toEuclideanLin_unitary,
    EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_toLp, Matrix.mulVec_diagonal,
    Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hK.eigenvalues_nonneg i)]

private lemma integral_norm_multivariateGaussian_eq_pi {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosSemidef) :
    ∫ x, ‖x‖ ∂(multivariateGaussian 0 K) =
      ∫ y : Fin d → ℝ, Real.sqrt (∑ i : Fin d, hK.isHermitian.eigenvalues i * y i ^ 2)
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  let L := ((hK.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
    Matrix.diagonal (fun i ↦ Real.sqrt (hK.isHermitian.eigenvalues i))).toEuclideanLin
  rw [multivariateGaussian_zero_eq_map_pi hK, integral_map]
  · exact integral_congr_ae (Filter.Eventually.of_forall (norm_spectral_map_eq_sqrt_sum hK))
  · exact (L.toContinuousLinearMap.continuous.comp
      (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))).aemeasurable
  · exact continuous_norm.aestronglyMeasurable

private lemma trace_eq_sum_eigenvalues_real {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosSemidef) :
    K.trace = ∑ i : Fin d, hK.isHermitian.eigenvalues i := by
  simpa using hK.isHermitian.trace_eq_sum_eigenvalues

private lemma integrable_and_integral_sq_norm_multivariateGaussian {d : ℕ}
    {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosSemidef) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) (multivariateGaussian 0 K) ∧
      ∫ x, ‖x‖ ^ 2 ∂(multivariateGaussian 0 K) = K.trace := by
  let μ₀ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  let lam : Fin d → ℝ := hK.isHermitian.eigenvalues
  let L := ((hK.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
    Matrix.diagonal (fun i ↦ Real.sqrt (lam i))).toEuclideanLin
  have hg_meas : AEMeasurable (fun y : Fin d → ℝ ↦ L (WithLp.toLp 2 y)) μ₀ :=
    (L.toContinuousLinearMap.continuous.comp
      (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))).aemeasurable
  have hint_coord (i : Fin d) : Integrable (fun y : Fin d → ℝ ↦ y i ^ 2) μ₀ :=
    (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i).hasLaw.integrable_comp
      (f := fun t : ℝ ↦ t ^ 2) ((memLp_id_gaussianReal 2).integrable_sq)
  have hint_sum : Integrable (fun y : Fin d → ℝ ↦ ∑ i : Fin d, lam i * y i ^ 2) μ₀ :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hint_coord i).const_mul (lam i)
  have hsq_eq (y : Fin d → ℝ) :
      ‖L (WithLp.toLp 2 y)‖ ^ 2 = ∑ i : Fin d, lam i * y i ^ 2 := by
    rw [norm_spectral_map_eq_sqrt_sum hK y, Real.sq_sqrt]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hK.eigenvalues_nonneg i) (sq_nonneg _)
  refine ⟨?_, ?_⟩
  · rw [multivariateGaussian_zero_eq_map_pi hK, integrable_map_measure]
    · exact hint_sum.congr (Filter.Eventually.of_forall fun y ↦ (hsq_eq y).symm)
    · exact (continuous_norm.pow 2).aestronglyMeasurable
    · exact hg_meas
  · have heval_sq (i : Fin d) : ∫ y : Fin d → ℝ, y i ^ 2 ∂μ₀ = 1 := by
      have h1 := (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i).hasLaw.integral_comp
        (by fun_prop : Continuous fun t : ℝ ↦ t ^ 2).aestronglyMeasurable
      have hvar := variance_id_gaussianReal (μ := 0) (v := 1)
      have h0 := integral_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_eq_sub (memLp_id_gaussianReal 2)] at hvar
      simp only [Pi.pow_apply, id_eq, NNReal.coe_one] at hvar h0
      rw [h0] at hvar
      change ∫ y : Fin d → ℝ, y i ^ 2 ∂μ₀ = ∫ t : ℝ, t ^ 2 ∂(gaussianReal 0 1) at h1
      linarith
    rw [multivariateGaussian_zero_eq_map_pi hK, integral_map]
    · rw [integral_congr_ae (Filter.Eventually.of_forall hsq_eq),
        integral_finsetSum _ fun i _ ↦ (hint_coord i).const_mul (lam i)]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (trace_eq_sum_eigenvalues_real hK).symm
      rw [integral_const_mul, heval_sq, mul_one]
    · exact hg_meas
    · exact (continuous_norm.pow 2).aestronglyMeasurable

private lemma sq_integral_le_integral_sq_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Integrable f P)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) :
    (∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P := by
  set c : ℝ := ∫ ω, f ω ∂P
  have hnonneg : 0 ≤ ∫ ω, (f ω - c) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hrew : (fun ω ↦ (f ω - c) ^ 2) = fun ω ↦ (f ω ^ 2 - 2 * c * f ω) + c ^ 2 := by
    ext ω; ring
  have hint1 : Integrable (fun ω ↦ f ω ^ 2 - 2 * c * f ω) P := hf2.sub (hf.const_mul (2 * c))
  rw [hrew, integral_add hint1 (integrable_const (c ^ 2)),
    integral_sub hf2 (hf.const_mul (2 * c)), integral_const_mul, integral_const,
    probReal_univ, one_smul] at hnonneg
  change 0 ≤ (∫ ω, f ω ^ 2 ∂P) - 2 * c * c + c ^ 2 at hnonneg
  linarith

private lemma sqrt_sum_nonneg_le_sum_sqrt {d : ℕ} (s : Finset (Fin d)) {g : Fin d → ℝ}
    (hg : ∀ i ∈ s, 0 ≤ g i) :
    Real.sqrt (∑ i ∈ s, g i) ≤ ∑ i ∈ s, Real.sqrt (g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk]
      have hgk : 0 ≤ g k := hg k (Finset.mem_insert_self k s)
      have hgs : ∀ i ∈ s, 0 ≤ g i := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
      have hsum : 0 ≤ ∑ i ∈ s, g i := Finset.sum_nonneg hgs
      have hadd : Real.sqrt (g k + ∑ i ∈ s, g i) ≤ Real.sqrt (g k) + Real.sqrt (∑ i ∈ s, g i) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by
          nlinarith [Real.sq_sqrt hgk, Real.sq_sqrt hsum,
            Real.sqrt_nonneg (g k), Real.sqrt_nonneg (∑ i ∈ s, g i)]⟩
      exact hadd.trans (add_le_add le_rfl (ih hgs))

private lemma integrable_sqrt_finset_sum_gaussian {d : ℕ} (s : Finset (Fin d))
    {w : Fin d → ℝ} (hw0 : ∀ i ∈ s, 0 ≤ w i) :
    Integrable (fun y : Fin d → ℝ ↦ Real.sqrt (∑ i ∈ s, w i * y i ^ 2))
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  let μ₀ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hint_coord (i : Fin d) : Integrable (fun y : Fin d → ℝ ↦ |y i|) μ₀ :=
    (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i).hasLaw.integrable_comp
      (f := fun t : ℝ ↦ |t|) (((memLp_id_gaussianReal 1).integrable le_rfl).norm)
  refine Integrable.mono'
    (integrable_finsetSum s fun i _ ↦ (hint_coord i).const_mul (Real.sqrt (w i)))
    (Continuous.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact (sqrt_sum_nonneg_le_sum_sqrt s fun i hi ↦ mul_nonneg (hw0 i hi) (sq_nonneg _)).trans_eq
    (Finset.sum_congr rfl fun i hi ↦ by rw [Real.sqrt_mul (hw0 i hi), Real.sqrt_sq_eq_abs])

private lemma sqrt_two_div_pi_le_integral_sqrt_finset_sum {d : ℕ} (s : Finset (Fin d))
    {w : Fin d → ℝ} (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) :
    Real.sqrt (2 / Real.pi) ≤
      ∫ y : Fin d → ℝ, Real.sqrt (∑ i ∈ s, w i * y i ^ 2)
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  let μ₀ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hsingle (k : Fin d) :
      ∫ y : Fin d → ℝ, Real.sqrt (y k ^ 2) ∂μ₀ = Real.sqrt (2 / Real.pi) := by
    have h1 := (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) k).hasLaw.integral_comp
      (by fun_prop : Continuous fun t : ℝ ↦ Real.sqrt (t ^ 2)).aestronglyMeasurable
    change ∫ y : Fin d → ℝ, Real.sqrt (y k ^ 2) ∂μ₀ =
      ∫ t : ℝ, Real.sqrt (t ^ 2) ∂(gaussianReal 0 1) at h1
    simp_rw [Real.sqrt_sq_eq_abs] at h1 ⊢
    rw [h1, TauCeti.Probability.integral_abs_gaussianReal 1]
    simp
  induction s using Finset.induction_on generalizing w with
  | empty => simp at hw1
  | @insert k s hk ih =>
      rw [Finset.sum_insert hk] at hw1
      have hwk : 0 ≤ w k := hw0 k (Finset.mem_insert_self k s)
      have hws0 : ∀ i ∈ s, 0 ≤ w i := fun i hi ↦ hw0 i (Finset.mem_insert_of_mem hi)
      set r : ℝ := ∑ i ∈ s, w i
      have hr0 : 0 ≤ r := Finset.sum_nonneg hws0
      rcases eq_or_ne r 0 with hr_eq | hr_ne
      · have hwi0 : ∀ i ∈ s, w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hws0).mp hr_eq
        have hwk1 : w k = 1 := by linarith
        have heq : (fun y : Fin d → ℝ ↦ Real.sqrt (∑ i ∈ insert k s, w i * y i ^ 2)) =
            fun y : Fin d → ℝ ↦ Real.sqrt (y k ^ 2) := by
          ext y
          rw [Finset.sum_insert hk, Finset.sum_eq_zero fun i hi ↦ by simp [hwi0 i hi],
            hwk1, one_mul, add_zero]
        rw [heq, hsingle k]
      · let w' : Fin d → ℝ := fun i ↦ w i / r
        have hw'0 : ∀ i ∈ s, 0 ≤ w' i := fun i hi ↦ div_nonneg (hws0 i hi) hr0
        have hw'1 : ∑ i ∈ s, w' i = 1 := by simp only [w', ← Finset.sum_div]; exact div_self hr_ne
        have hconc := StrictConcaveOn.concaveOn Real.strictConcaveOn_sqrt
        have hptwise (y : Fin d → ℝ) :
            w k * Real.sqrt (y k ^ 2) + r * Real.sqrt (∑ i ∈ s, w' i * y i ^ 2) ≤
              Real.sqrt (∑ i ∈ insert k s, w i * y i ^ 2) := by
          have hsum_eq : ∑ i ∈ insert k s, w i * y i ^ 2 =
              w k * y k ^ 2 + r * (∑ i ∈ s, w' i * y i ^ 2) := by
            rw [Finset.sum_insert hk]; congr 1
            simp only [w', Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by field_simp
          rw [hsum_eq]
          exact hconc.2 (Set.mem_Ici.mpr (sq_nonneg _))
            (Set.mem_Ici.mpr (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw'0 i hi) (sq_nonneg _)))
            hwk hr0 hw1
        have hk_int : Integrable (fun y : Fin d → ℝ ↦ Real.sqrt (y k ^ 2)) μ₀ := by
          simpa using integrable_sqrt_finset_sum_gaussian ({k} : Finset (Fin d))
            (w := fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
        calc
          Real.sqrt (2 / Real.pi)
            = w k * Real.sqrt (2 / Real.pi) + r * Real.sqrt (2 / Real.pi) := by
                rw [← add_mul, hw1, one_mul]
          _ ≤ w k * (∫ y : Fin d → ℝ, Real.sqrt (y k ^ 2) ∂μ₀) +
                r * (∫ y : Fin d → ℝ, Real.sqrt (∑ i ∈ s, w' i * y i ^ 2) ∂μ₀) := by
              rw [hsingle k]; gcongr; exact ih hw'0 hw'1
          _ = ∫ y : Fin d → ℝ,
                (w k * Real.sqrt (y k ^ 2) + r * Real.sqrt (∑ i ∈ s, w' i * y i ^ 2)) ∂μ₀ := by
              rw [integral_add (hk_int.const_mul (w k))
                ((integrable_sqrt_finset_sum_gaussian s hw'0).const_mul r),
                integral_const_mul, integral_const_mul]
          _ ≤ ∫ y : Fin d → ℝ, Real.sqrt (∑ i ∈ insert k s, w i * y i ^ 2) ∂μ₀ :=
              integral_mono ((hk_int.const_mul (w k)).add
                ((integrable_sqrt_finset_sum_gaussian s hw'0).const_mul r))
                (integrable_sqrt_finset_sum_gaussian (insert k s) hw0) hptwise

/-- **Integrability of the Euclidean norm of a centered Gaussian vector**: if `Z` has law
`multivariateGaussian 0 K` for a positive semidefinite covariance matrix `K`, then `‖Z‖` is
integrable. -/
theorem integrable_norm_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosSemidef)
    {Z : Ω → EuclideanSpace ℝ (Fin d)} (hZ : HasLaw Z (multivariateGaussian 0 K) P) :
    Integrable (fun ω ↦ ‖Z ω‖) P := by
  let _ := hZ.isProbabilityMeasure
  obtain ⟨hint2, _⟩ := integrable_and_integral_sq_norm_multivariateGaussian hK
  have hint1 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖)
      (multivariateGaussian 0 K) :=
    ((memLp_two_iff_integrable_sq continuous_norm.aestronglyMeasurable).mpr hint2).integrable
      one_le_two
  exact hZ.integrable_comp hint1

/-- **Upper bound on the expected Euclidean norm of a centered Gaussian vector**: if `Z` has law
`multivariateGaussian 0 K` for a positive semidefinite covariance matrix `K`, then
`𝔼[‖Z‖] ≤ √(tr(K))`. -/
theorem integral_norm_multivariateGaussian_le_sqrt_trace {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosSemidef)
    {Z : Ω → EuclideanSpace ℝ (Fin d)} (hZ : HasLaw Z (multivariateGaussian 0 K) P) :
    ∫ ω, ‖Z ω‖ ∂P ≤ Real.sqrt K.trace := by
  let _ := hZ.isProbabilityMeasure
  obtain ⟨hint2, hint2_eq⟩ := integrable_and_integral_sq_norm_multivariateGaussian hK
  have hint1 : Integrable (fun ω ↦ ‖Z ω‖) P := integrable_norm_multivariateGaussian hK hZ
  have h2 : ∫ ω, ‖Z ω‖ ^ 2 ∂P = K.trace := by
    have hcomp := hZ.integral_comp (f := fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)
      (continuous_norm.pow 2).aestronglyMeasurable
    change ∫ ω, ‖Z ω‖ ^ 2 ∂P = ∫ x, ‖x‖ ^ 2 ∂(multivariateGaussian 0 K) at hcomp
    rw [hcomp, hint2_eq]
  have hsq : (∫ ω, ‖Z ω‖ ∂P) ^ 2 ≤ K.trace :=
    h2 ▸ sq_integral_le_integral_sq_prob hint1 (hZ.integrable_comp hint2)
  rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

/-- **Lower bound on the expected Euclidean norm of a centered Gaussian vector**: if `Z` has law
`multivariateGaussian 0 K` for a positive semidefinite covariance matrix `K`, then
`√((2 / π) · tr(K)) ≤ 𝔼[‖Z‖]`. -/
theorem sqrt_two_div_pi_mul_trace_le_integral_norm_multivariateGaussian {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosSemidef) {Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : HasLaw Z (multivariateGaussian 0 K) P) :
    Real.sqrt ((2 / Real.pi) * K.trace) ≤ ∫ ω, ‖Z ω‖ ∂P := by
  have hcomp := hZ.integral_comp (f := fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖)
    continuous_norm.aestronglyMeasurable
  change ∫ ω, ‖Z ω‖ ∂P = ∫ x, ‖x‖ ∂(multivariateGaussian 0 K) at hcomp
  rw [hcomp, integral_norm_multivariateGaussian_eq_pi hK]
  have htr_nonneg : 0 ≤ K.trace := by
    rw [trace_eq_sum_eigenvalues_real hK]
    exact Finset.sum_nonneg fun i _ ↦ hK.eigenvalues_nonneg i
  rcases htr_nonneg.eq_or_lt with htr0 | htr_pos
  · rw [← htr0, mul_zero, Real.sqrt_zero]
    exact integral_nonneg fun _ ↦ Real.sqrt_nonneg _
  · let lam := hK.isHermitian.eigenvalues
    let w : Fin d → ℝ := fun i ↦ lam i / K.trace
    have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 ≤ w i := fun i _ ↦
      div_nonneg (hK.eigenvalues_nonneg i) htr_pos.le
    have hw1 : ∑ i : Fin d, w i = 1 := by
      simp only [w, ← Finset.sum_div]
      rw [← trace_eq_sum_eigenvalues_real hK]
      exact div_self htr_pos.ne'
    have hfactor :
        (∫ y : Fin d → ℝ, Real.sqrt (∑ i : Fin d, lam i * y i ^ 2)
          ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)) =
          Real.sqrt K.trace *
            (∫ y : Fin d → ℝ, Real.sqrt (∑ i : Fin d, w i * y i ^ 2)
              ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      have hsum : ∑ i : Fin d, lam i * y i ^ 2 = K.trace * ∑ i : Fin d, w i * y i ^ 2 := by
        simp only [w, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by field_simp
      dsimp only
      rw [hsum, Real.sqrt_mul htr_pos.le]
    rw [hfactor, mul_comm (2 / Real.pi) K.trace, Real.sqrt_mul htr_pos.le]
    exact mul_le_mul_of_nonneg_left
      (sqrt_two_div_pi_le_integral_sqrt_finset_sum Finset.univ hw0 hw1) (Real.sqrt_nonneg _)

end NormMoments

/-! ### 2. Sample covariance operator-norm concentration -/

section SampleCovariance

open scoped Matrix.Norms.L2Operator

private lemma inner_toEuclideanCLM_symm {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.IsSymm)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) R y⟫ = ⟪y, Matrix.toEuclideanCLM (𝕜 := ℝ) R x⟫ := by
  simp only [Matrix.inner_toEuclideanCLM, dotProduct, mulVec]
  calc
    ∑ i, x.ofLp i * ∑ j, R i j * y.ofLp j
      = ∑ i, ∑ j, x.ofLp i * (R i j * y.ofLp j) := by simp_rw [Finset.mul_sum]
    _ = ∑ j, ∑ i, y.ofLp j * (R j i * x.ofLp i) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
            rw [hR.apply i j]; ring
    _ = ∑ j, y.ofLp j * ∑ i, R j i * x.ofLp i := by simp_rw [Finset.mul_sum]

private lemma symm_l2_opNorm_le_of_sphere_quad {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R.IsSymm) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 →
      |⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) R x⟫| ≤ M) :
    ‖R‖ ≤ M := by
  have hunit_norm (z : EuclideanSpace ℝ (Fin d)) (hz : z ≠ 0) : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hquad (w : EuclideanSpace ℝ (Fin d)) :
      |⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) R w⟫| ≤ M * ‖w‖ ^ 2 := by
    rcases eq_or_ne w 0 with rfl | hw0
    · simp
    · have hscale : ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) R w⟫ =
          ‖w‖ ^ 2 * ⟪‖w‖⁻¹ • w, Matrix.toEuclideanCLM (𝕜 := ℝ) R (‖w‖⁻¹ • w)⟫ := by
        simp only [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
        field_simp
      rw [hscale, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm (‖w‖ ^ 2)]
      exact mul_le_mul_of_nonneg_right (hM _ (hunit_norm w hw0)) (sq_nonneg _)
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hM0 fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · set x₀ : EuclideanSpace ℝ (Fin d) := ‖x‖⁻¹ • x
    have hx₀ : ‖x₀‖ = 1 := hunit_norm x hx0
    suffices hunit : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) R x₀‖ ≤ M by
      have hx_eq : x = ‖x‖ • x₀ := by
        simp [x₀, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx0)]
      calc
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) R x‖
          = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) R (‖x‖ • x₀)‖ := by rw [← hx_eq]
        _ = ‖x‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) R x₀‖ := by
              rw [map_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
        _ ≤ M * ‖x‖ := (mul_le_mul_of_nonneg_left hunit (norm_nonneg _)).trans_eq (mul_comm _ _)
    set y := Matrix.toEuclideanCLM (𝕜 := ℝ) R x₀
    rcases eq_or_ne y 0 with hy0 | hy0
    · simp [hy0, hM0]
    · set u : EuclideanSpace ℝ (Fin d) := ‖y‖⁻¹ • y
      have hu : ‖u‖ = 1 := hunit_norm y hy0
      have hpol : 4 * ⟪u, y⟫ =
          ⟪u + x₀, Matrix.toEuclideanCLM (𝕜 := ℝ) R (u + x₀)⟫ -
            ⟪u - x₀, Matrix.toEuclideanCLM (𝕜 := ℝ) R (u - x₀)⟫ := by
        simp only [y, map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
          inner_sub_right]
        rw [inner_toEuclideanCLM_symm hR x₀ u]; ring
      have huy : ⟪u, y⟫ = ‖y‖ := by
        simp only [u, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
        have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
        field_simp
      have h4 : 4 * ‖y‖ ≤ 4 * M := by
        calc
          4 * ‖y‖ = |4 * ⟪u, y⟫| := by rw [huy, abs_of_nonneg (by positivity)]
          _ ≤ |⟪u + x₀, Matrix.toEuclideanCLM (𝕜 := ℝ) R (u + x₀)⟫| +
                |⟪u - x₀, Matrix.toEuclideanCLM (𝕜 := ℝ) R (u - x₀)⟫| := by
              rw [hpol]; exact abs_sub _ _
          _ ≤ M * (‖u + x₀‖ ^ 2 + ‖u - x₀‖ ^ 2) :=
              (add_le_add (hquad _) (hquad _)).trans_eq (by ring)
          _ = 4 * M := by rw [parallelogram_law_with_norm ℝ u x₀, hu, hx₀]; ring
      linarith

private lemma symm_l2_opNorm_le_two_mul_of_isCover {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R.IsSymm) {N : Finset (EuclideanSpace ℝ (Fin d))}
    (hN_sub : (N : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.sphere 0 1)
    (hN_cov : Metric.IsCover (1 / 4 : ℝ≥0) (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) N)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ v ∈ N, |⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) R v⟫| ≤ B) :
    ‖R‖ ≤ 2 * B := by
  have hle : ‖R‖ ≤ B + (1 / 2 : ℝ) * ‖R‖ := by
    refine symm_l2_opNorm_le_of_sphere_quad hR (by positivity) fun x hx ↦ ?_
    obtain ⟨v, hvN, hxv⟩ := hN_cov (by simpa [Metric.mem_sphere] using hx)
    have hv_norm : ‖v‖ = 1 := by have := hN_sub hvN; simpa [Metric.mem_sphere] using this
    have hxv_norm : ‖x - v‖ ≤ 1 / 4 := by
      rw [← dist_eq_norm, ← ENNReal.ofReal_le_ofReal_iff (by norm_num), ← edist_dist]
      simpa using hxv
    have hdiff : ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) R x⟫ -
        ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) R v⟫ =
        ⟪x - v, Matrix.toEuclideanCLM (𝕜 := ℝ) R (x + v)⟫ := by
      simp only [map_add, inner_sub_left, inner_add_right]
      rw [inner_toEuclideanCLM_symm hR v x]; ring
    have hrem : |⟪x - v, Matrix.toEuclideanCLM (𝕜 := ℝ) R (x + v)⟫| ≤ (1 / 2 : ℝ) * ‖R‖ := by
      calc
        |⟪x - v, Matrix.toEuclideanCLM (𝕜 := ℝ) R (x + v)⟫|
          ≤ ‖x - v‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) R (x + v)‖ :=
              abs_real_inner_le_norm _ _
        _ ≤ ‖x - v‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) R‖ * ‖x + v‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (1 / 4 : ℝ) * (‖R‖ * 2) := by
              rw [Matrix.l2_opNorm_toEuclideanCLM]
              refine mul_le_mul hxv_norm
                (mul_le_mul_of_nonneg_left
                  ((norm_add_le x v).trans_eq (by rw [hx, hv_norm]; norm_num))
                  (norm_nonneg _))
                (by positivity) (by norm_num)
        _ = (1 / 2 : ℝ) * ‖R‖ := by ring
    calc
      |⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) R x⟫|
        = |⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) R v⟫ +
            ⟪x - v, Matrix.toEuclideanCLM (𝕜 := ℝ) R (x + v)⟫| := by rw [← hdiff]; ring_nf
      _ ≤ |⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) R v⟫| +
            |⟪x - v, Matrix.toEuclideanCLM (𝕜 := ℝ) R (x + v)⟫| := abs_add_le _ _
      _ ≤ B + (1 / 2 : ℝ) * ‖R‖ := add_le_add (hB v hvN) hrem
  linarith

private lemma vecMulVec_mulVec_mul {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    Matrix.vecMulVec (S *ᵥ v) (S *ᵥ v) = S * Matrix.vecMulVec v v * Sᵀ := by
  ext i j
  simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma inner_toEuclideanCLM_vecMulVec {d : ℕ} (v w : EuclideanSpace ℝ (Fin d)) :
    ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.vecMulVec w.ofLp w.ofLp) v⟫ = ⟪v, w⟫ ^ 2 := by
  rw [Matrix.inner_toEuclideanCLM]
  simp only [dotProduct, mulVec, Matrix.vecMulVec_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma hasLaw_inner_of_multivariateGaussian_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : HasLaw Z (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) P)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    HasLaw (fun ω ↦ ⟪v, Z ω⟫) (gaussianReal 0 1) P := by
  let L : Matrix (Fin 1) (Fin d) ℝ := Matrix.of fun _ j ↦ v.ofLp j
  have hL : L * (1 : Matrix (Fin d) (Fin d) ℝ) * Lᵀ = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.mul_one, Matrix.mul_apply, L, Matrix.of_apply, Matrix.transpose_apply,
      Matrix.one_apply_eq]
    have hnorm := congrArg (· ^ 2) hv
    rw [EuclideanSpace.norm_sq_eq] at hnorm
    simpa [Real.norm_eq_abs, sq_abs, sq] using hnorm
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosSemidef.one L 0
  simp only [map_zero, add_zero, hL] at haff
  have heval := measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin 1))) (S := (1 : Matrix (Fin 1) (Fin 1) ℝ))
    Matrix.PosSemidef.one (i := 0)
  simp only [PiLp.zero_apply, Matrix.one_apply_eq, Real.toNNReal_one] at heval
  have hm1 : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ L.toEuclideanLin x) :=
    L.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  have hrew : (fun ω ↦ ⟪v, Z ω⟫) =
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (L.toEuclideanLin x) 0) ∘ Z := by
    ext ω
    simp only [Function.comp_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hrew]
  exact (heval.hasLaw.comp ⟨hm1.aemeasurable, haff⟩).comp hZ

private lemma log_nine_le_four : Real.log 9 ≤ 4 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  calc
    (9 : ℝ) ≤ (2 : ℝ) ^ 4 := by norm_num
    _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he 4
    _ = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num

private lemma isotropic_sampleCovariance_opNorm_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d n : ℕ} {Z : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hindep : iIndepFun Z P)
    (hZ : ∀ k, HasLaw (Z k) (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) P)
    (hn : 0 < n) {u : ℝ} (hu : 0 < u) :
    P {ω | 24 * max (Real.sqrt (((d : ℝ) + u) / (n : ℝ))) (((d : ℝ) + u) / (n : ℝ)) <
        ‖((1 / (n : ℝ)) • ∑ k : Fin n,
          Matrix.vecMulVec (Z k ω).ofLp (Z k ω).ofLp) - 1‖} ≤
      ENNReal.ofReal (2 * Real.exp (-u)) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let _ := (hZ ⟨0, hn⟩).isProbabilityMeasure
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set δ : ℝ := max (Real.sqrt (((d : ℝ) + u) / (n : ℝ))) (((d : ℝ) + u) / (n : ℝ))
  have hdu_pos : 0 < ((d : ℝ) + u) / (n : ℝ) := by positivity
  have hδ_pos : 0 < δ := lt_of_lt_of_le hdu_pos (le_max_right _ _)
  let η : ℝ≥0 := (1 : ℝ≥0) / 4
  obtain ⟨N, hN_sub, hN_cov, hN_card⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin d)) (by norm_num [η] : η ≠ 0)
  rw [finrank_euclideanSpace_fin] at hN_card
  have hN_card' : (N.card : ℝ) ≤ (9 : ℝ) ^ d := by
    have hη_val : (1 + 2 / (η : ℝ)) = 9 := by norm_num [η]
    rwa [hη_val] at hN_card
  let R : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω ↦
    ((1 / (n : ℝ)) • ∑ k : Fin n, Matrix.vecMulVec (Z k ω).ofLp (Z k ω).ofLp) - 1
  have hR_symm (ω : Ω) : (R ω).IsSymm := by
    dsimp only [R]
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one]
    congr 2; ext i j
    simp [Matrix.sum_apply, Matrix.vecMulVec_apply, mul_comm]
  have hsub_union : {ω | 24 * δ < ‖R ω‖} ⊆
      ⋃ v ∈ N, {ω | 12 * δ < |⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (R ω) v⟫|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, mem_iUnion] at hω ⊢
    by_contra! hall
    have hnorm := symm_l2_opNorm_le_two_mul_of_isCover (hR_symm ω) hN_sub hN_cov
      (by positivity) hall
    linarith
  set s : ℝ := (d : ℝ) * Real.log 9 + u
  have hs_nonneg : 0 ≤ s := add_nonneg
    (mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by norm_num))) hu.le
  have hs_le : s ≤ 4 * ((d : ℝ) + u) := by
    have := mul_le_mul_of_nonneg_left log_nine_le_four (Nat.cast_nonneg d)
    linarith
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hquant_le : Real.sqrt (2 * (2 / (n : ℝ)) * s) + (2 / (n : ℝ)) * s ≤ 12 * δ := by
    have hsn : s / (n : ℝ) ≤ 4 * δ :=
      (div_le_div_of_nonneg_right hs_le hn_pos.le).trans
        (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
    have hsqrt_sn : Real.sqrt (s / (n : ℝ)) ≤ 2 * δ := by
      calc
        Real.sqrt (s / (n : ℝ))
          ≤ Real.sqrt (4 * (((d : ℝ) + u) / (n : ℝ))) :=
              Real.sqrt_le_sqrt
                (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hs_le hn_pos.le)
        _ = 2 * Real.sqrt (((d : ℝ) + u) / (n : ℝ)) := by
              rw [Real.sqrt_mul (by norm_num), hsqrt4]
        _ ≤ 2 * δ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
    rw [show 2 * (2 / (n : ℝ)) * s = 4 * (s / (n : ℝ)) by ring, Real.sqrt_mul (by norm_num),
      hsqrt4, show (2 / (n : ℝ)) * s = 2 * (s / (n : ℝ)) by ring]
    linarith
  have hv_bound (v : EuclideanSpace ℝ (Fin d)) (hvN : v ∈ N) :
      P {ω | 12 * δ < |⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (R ω) v⟫|} ≤
        ENNReal.ofReal (2 * Real.exp (-s)) := by
    have hv_norm : ‖v‖ = 1 := by have := hN_sub hvN; simpa [Metric.mem_sphere] using this
    let W : Fin n → Ω → ℝ := fun k ω ↦ ⟪v, Z k ω⟫ ^ 2 - 1
    have hindepW : iIndepFun W P :=
      hindep.comp (fun _ x ↦ ⟪v, x⟫ ^ 2 - 1) fun _ ↦
        ((continuous_const.inner continuous_id).pow 2 |>.sub continuous_const).measurable
    have hsum_sg := HasTwoSidedSubGammaMGF.sum_of_iIndepFun hindepW (s := Finset.univ)
      fun k _ ↦ hasTwoSidedSubGammaMGF_sq_sub_one_gaussianReal
        (hasLaw_inner_of_multivariateGaussian_one (hZ k) hv_norm)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sup_const (Finset.univ_nonempty (α := Fin n))] at hsum_sg
    have havg_sg := hsum_sg.const_mul (1 / (n : ℝ))
    have hquad_eq (ω : Ω) :
        ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (R ω) v⟫ = (1 / (n : ℝ)) * ∑ k : Fin n, W k ω := by
      dsimp only [R, W]
      rw [map_sub, map_smul, map_sum, map_one, sub_apply, smul_apply, sum_apply,
        one_apply_eq_self, inner_sub_right, inner_smul_right, inner_sum]
      simp_rw [inner_toEuclideanCLM_vecMulVec]
      rw [real_inner_self_eq_norm_sq, hv_norm, one_pow, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      field_simp
    set v_sg : ℝ≥0 := ‖1 / (n : ℝ)‖₊ ^ 2 * ((n : ℝ≥0) * 2)
    set c_sg : ℝ≥0 := ‖1 / (n : ℝ)‖₊ * 2
    have hv_coef : (v_sg : ℝ) = 2 / (n : ℝ) := by
      simp only [v_sg, NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm, NNReal.coe_natCast,
        NNReal.coe_ofNat, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ))]
      field_simp
    have hc_coef : (c_sg : ℝ) = 2 / (n : ℝ) := by
      simp only [c_sg, NNReal.coe_mul, coe_nnNorm, NNReal.coe_ofNat, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ))]
      ring
    have hq_sub :
        {ω | 12 * δ < |⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (R ω) v⟫|} ⊆
          {ω | √(2 * (v_sg : ℝ) * s) + (c_sg : ℝ) * s <
            |(1 / (n : ℝ)) * ∑ k : Fin n, W k ω|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [hquad_eq] at hω
      rw [hv_coef, hc_coef]
      exact lt_of_le_of_lt hquant_le hω
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal
      ((measureReal_mono hq_sub).trans (havg_sg.measureReal_abs_gt_quantile_le hs_nonneg))
  calc
    P {ω | 24 * δ < ‖R ω‖}
      ≤ P (⋃ v ∈ N, {ω | 12 * δ < |⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (R ω) v⟫|}) :=
          measure_mono hsub_union
    _ ≤ ∑ v ∈ N, P {ω | 12 * δ < |⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (R ω) v⟫|} :=
          measure_biUnion_finset_le _ _
    _ ≤ ∑ _v ∈ N, ENNReal.ofReal (2 * Real.exp (-s)) := Finset.sum_le_sum hv_bound
    _ = (N.card : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-s)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal ((9 : ℝ) ^ d) * ENNReal.ofReal (2 * Real.exp (-s)) :=
          mul_le_mul_of_nonneg_right
            ((ENNReal.ofReal_natCast N.card).symm ▸ ENNReal.ofReal_le_ofReal hN_card') zero_le
    _ = ENNReal.ofReal (2 * Real.exp (-u)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have h9 : (9 : ℝ) ^ d = Real.exp ((d : ℝ) * Real.log 9) := by
            rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
          rw [h9]
          dsimp only [s]
          rw [show Real.exp ((d : ℝ) * Real.log 9) * (2 * Real.exp (-((d : ℝ) * Real.log 9 + u))) =
            2 * (Real.exp ((d : ℝ) * Real.log 9) * Real.exp (-((d : ℝ) * Real.log 9 + u))) by ring,
            ← Real.exp_add]
          congr 2; ring

universe u in
/-- **Non-asymptotic sample covariance operator-norm concentration for Gaussian vectors**:
there exists an absolute constant `c₀ > 0` such that for any i.i.d. centered multivariate Gaussian
sample `X₀, …, X_{n-1} ~ N(0, K)` (`n ≥ 1`) in `ℝ^d` with positive semidefinite covariance `K` and
any `u > 0`, the empirical covariance matrix `K̂ₙ = n⁻¹ ∑_{k=0}^{n-1} Xₖ Xₖᵀ` satisfies
`ℙ(‖K̂ₙ - K‖ > c₀ ‖K‖ max(√((d + u) / n), (d + u) / n)) ≤ 2 exp(-u)`. -/
theorem subgaussian_sampleCovariance_opNorm_bound :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {d n : ℕ}
        {K : Matrix (Fin d) (Fin d) ℝ} (_ : K.PosSemidef)
        {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)},
        iIndepFun X P → (∀ k, HasLaw (X k) (multivariateGaussian 0 K) P) →
        0 < n → ∀ {u : ℝ}, 0 < u →
          P {ω | c₀ * ‖K‖ *
              max (Real.sqrt (((d : ℝ) + u) / (n : ℝ))) (((d : ℝ) + u) / (n : ℝ)) <
            ‖((1 / (n : ℝ)) • ∑ k : Fin n,
              Matrix.vecMulVec (X k ω).ofLp (X k ω).ofLp) - K‖} ≤
            ENNReal.ofReal (2 * Real.exp (-u)) := by
  refine ⟨24, by norm_num, ?_⟩
  intro Ω _ P d n K hK X hindep hX hn u hu
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let _ := (hX ⟨0, hn⟩).isProbabilityMeasure
  set δ : ℝ := max (Real.sqrt (((d : ℝ) + u) / (n : ℝ))) (((d : ℝ) + u) / (n : ℝ))
  let emp : (Fin n → EuclideanSpace ℝ (Fin d)) → Matrix (Fin d) (Fin d) ℝ := fun xs ↦
    (1 / (n : ℝ)) • ∑ k : Fin n, Matrix.vecMulVec (xs k).ofLp (xs k).ofLp
  let S : Matrix (Fin d) (Fin d) ℝ := Matrix.covSqrt K
  have hS_symm : S.IsSymm := Matrix.isSymm_covSqrt K
  have hSS : S * Sᵀ = K := by rw [hS_symm.eq]; exact hK.covSqrt_mul_self
  have hS_norm : ‖S‖ * ‖S‖ = ‖K‖ := by
    calc
      ‖S‖ * ‖S‖ = ‖Sᴴ * S‖ := (Matrix.l2_opNorm_conjTranspose_mul_self S).symm
      _ = ‖S * Sᵀ‖ := by rw [Matrix.conjTranspose_eq_transpose_of_trivial, hS_symm.eq]
      _ = ‖K‖ := by rw [hSS]
  let Ω₀ := Fin n → EuclideanSpace ℝ (Fin d)
  let P₀ : Measure Ω₀ := Measure.pi fun _ : Fin n ↦
    multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)
  let Z : Fin n → Ω₀ → EuclideanSpace ℝ (Fin d) := fun k z ↦ z k
  let Y : Fin n → Ω₀ → EuclideanSpace ℝ (Fin d) := fun k z ↦ S.toEuclideanLin (Z k z)
  have hZ_indep : iIndepFun Z P₀ := iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hZ_law (k : Fin n) :
      HasLaw (Z k) (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) P₀ :=
    (measurePreserving_eval (fun _ : Fin n ↦
      multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) k).hasLaw
  have hY_indep : iIndepFun Y P₀ :=
    hZ_indep.comp (fun _ x ↦ S.toEuclideanLin x) fun _ ↦
      S.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  have hY_law (k : Fin n) : HasLaw (Y k) (multivariateGaussian 0 K) P₀ := by
    have haff := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosSemidef.one S 0
    simp only [map_zero, add_zero, Matrix.mul_one] at haff
    rw [← hSS]
    have hm : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ S.toEuclideanLin x) :=
      S.toEuclideanLin.toContinuousLinearMap.continuous.measurable
    exact (⟨hm.aemeasurable, haff⟩ : HasLaw (fun x ↦ S.toEuclideanLin x)
      (multivariateGaussian 0 (S * Sᵀ)) (multivariateGaussian 0 1)).comp (hZ_law k)
  have hset_meas : MeasurableSet {xs : Ω₀ | 24 * ‖K‖ * δ < ‖emp xs - K‖} :=
    measurableSet_lt measurable_const
      (by fun_prop : Continuous fun xs : Ω₀ ↦ ‖emp xs - K‖).measurable
  have htransfer : P {ω | 24 * ‖K‖ * δ < ‖emp (fun k ↦ X k ω) - K‖} =
      P₀ {z | 24 * ‖K‖ * δ < ‖emp (fun k ↦ Y k z) - K‖} := by
    rw [(hindep.hasLaw_pi hX).measure_eq hset_meas,
      (hY_indep.hasLaw_pi hY_law).measure_eq hset_meas]
  rw [show {ω | 24 * ‖K‖ * δ < ‖((1 / (n : ℝ)) • ∑ k : Fin n,
      Matrix.vecMulVec (X k ω).ofLp (X k ω).ofLp) - K‖} =
      {ω | 24 * ‖K‖ * δ < ‖emp (fun k ↦ X k ω) - K‖} from rfl, htransfer]
  rcases (norm_nonneg K).eq_or_lt with hK0 | hK_pos
  · have hemp_zero (z : Ω₀) : ‖emp (fun k ↦ Y k z) - K‖ = 0 := by
      have hK_eq : K = 0 := norm_eq_zero.mp hK0.symm
      have hS_eq : S = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg S])
      simp [emp, Y, hS_eq, hK_eq]
    have hempty : {z : Ω₀ | 24 * ‖K‖ * δ < ‖emp (fun k ↦ Y k z) - K‖} = ∅ := by
      ext z; simp [← hK0, hemp_zero]
    rw [hempty, measure_empty]; exact zero_le
  · have hsub_iso : {z : Ω₀ | 24 * ‖K‖ * δ < ‖emp (fun k ↦ Y k z) - K‖} ⊆
        {z : Ω₀ | 24 * δ < ‖emp (fun k ↦ Z k z) - 1‖} := by
      intro z hz
      simp only [Set.mem_ofPred_eq] at hz ⊢
      have hconj : emp (fun k ↦ Y k z) - K = S * (emp (fun k ↦ Z k z) - 1) * Sᵀ := by
        have hempY : emp (fun k ↦ Y k z) = S * emp (fun k ↦ Z k z) * Sᵀ := by
          simp only [emp, Y, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
            ContinuousLinearMap.coe_coe, Matrix.ofLp_toEuclideanCLM, vecMulVec_mulVec_mul,
            ← Finset.sum_mul, ← Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
        rw [hempY, ← hSS, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      have hbound : ‖emp (fun k ↦ Y k z) - K‖ ≤ ‖K‖ * ‖emp (fun k ↦ Z k z) - 1‖ := by
        rw [hconj]
        calc
          ‖S * (emp (fun k ↦ Z k z) - 1) * Sᵀ‖
            ≤ ‖S * (emp (fun k ↦ Z k z) - 1)‖ * ‖Sᵀ‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ (‖S‖ * ‖emp (fun k ↦ Z k z) - 1‖) * ‖S‖ := by
              rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
              exact mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
          _ = ‖K‖ * ‖emp (fun k ↦ Z k z) - 1‖ := by rw [← hS_norm]; ring
      exact lt_of_mul_lt_mul_left (by linarith : ‖K‖ * (24 * δ) < ‖K‖ * ‖emp (fun k ↦ Z k z) - 1‖)
        hK_pos.le
    exact (measure_mono hsub_iso).trans
      (isotropic_sampleCovariance_opNorm_bound hZ_indep hZ_law hn hu)

end SampleCovariance

end ProbabilityTheory
