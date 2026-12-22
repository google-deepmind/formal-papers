module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Composition.Comp

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Multivariate Affine Ornstein–Uhlenbeck Semigroups and Transition Kernels

This module develops the matrix-exponential propagator, affine drift semigroup, finite-horizon
Gramian covariance matrices solving the differential Lyapunov equation, strict positive
definiteness under nondegenerate noise, Markov Gaussian transition kernels, Chapman–Kolmogorov
composition, exact first and second moments, dimension-free fourth-moment bounds, and scalar
specializations for $\mathrm{d}X_t = (-M X_t + b)\,\mathrm{d}t + \sigma_0\,\mathrm{d}B_t$ on
`EuclideanSpace ℝ ι` under standard Lean axioms.

## Main declarations
* `ProbabilityTheory.multivariateOUPropagator`, `ProbabilityTheory.multivariateOUMean`:
  matrix propagator $\exp(-t M)$ and affine drift flow $m(t, x_0)$.
* `ProbabilityTheory.multivariateOUCov`: finite-horizon Gramian covariance $\Sigma_t$ with
  symmetry, positive semidefiniteness, strict positive definiteness (`σ₀ ≠ 0`, `0 < t`),
  differential Lyapunov equation, trace derivative, and semigroup cocycle identity.
* `ProbabilityTheory.multivariateOUKernel`,
  `ProbabilityTheory.integral_norm_pow_four_multivariateGaussian_zero_le`: Markov Gaussian
  transition kernel family with Chapman–Kolmogorov law and first, second, and fourth moments.
* `ProbabilityTheory.multivariateOUPropagator_fin_one`,
  `ProbabilityTheory.multivariateOUMean_fin_one`, `ProbabilityTheory.multivariateOUCov_fin_one`:
  one-dimensional closed-form specialization on `Fin 1` and coupled `Fin 2` nondegeneracy checks.

## References

* Sriram Nagaraj, *Joint Lyapunov Certificates for K-Agent Generative AI Governance: Stochastic
  Stability, Emergent Ensemble Risk, and Zero-Knowledge Governance Attestation*,
  arXiv:2608.09087 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped NNReal ENNReal Topology InnerProductSpace

namespace ProbabilityTheory

/-- Rational normed-algebra structure on Euclidean space endomorphisms. -/
local instance instNormedAlgebraRatEuclideanCLM {ι : Type*} [Fintype ι] :
    NormedAlgebra ℚ (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
  NormedAlgebra.restrictScalars ℚ ℝ _

private lemma intervalIntegrable_and_integral_finset_sum {α E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset α) {f : α → ℝ → E} {a b : ℝ}
    (hf : ∀ k ∈ s, IntervalIntegrable (f k) volume a b) :
    IntervalIntegrable (fun u ↦ ∑ k ∈ s, f k u) volume a b ∧
      (∫ u in a..b, ∑ k ∈ s, f k u) = ∑ k ∈ s, ∫ u in a..b, f k u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hks ih =>
    obtain ⟨hs_int, hs_eq⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hk := hf k (Finset.mem_insert_self k s)
    simp_rw [Finset.sum_insert hks]
    exact ⟨hk.add hs_int, by rw [intervalIntegral.integral_add hk hs_int, hs_eq]⟩

private lemma integrable_and_integral_finset_sum {α Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} (s : Finset α) {f : α → Ω → E}
    (hf : ∀ k ∈ s, Integrable (f k) μ) :
    Integrable (fun ω ↦ ∑ k ∈ s, f k ω) μ ∧
      (∫ ω, ∑ k ∈ s, f k ω ∂μ) = ∑ k ∈ s, ∫ ω, f k ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hks ih =>
    obtain ⟨hs_int, hs_eq⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hk := hf k (Finset.mem_insert_self k s)
    simp_rw [Finset.sum_insert hks]
    exact ⟨hk.add hs_int, by rw [integral_add hk hs_int, hs_eq]⟩

private lemma continuous_finset_sum' {α X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset α) {f : α → X → E}
    (hf : ∀ k ∈ s, Continuous (f k)) : Continuous fun x ↦ ∑ k ∈ s, f k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert k s hks ih =>
    simp_rw [Finset.sum_insert hks]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

section MeanAndCovariance
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma commute_smul_toEuclideanCLM (M : Matrix ι ι ℝ) (s t : ℝ) :
    Commute (s • toEuclideanCLM (𝕜 := ℝ) M) (t • toEuclideanCLM (𝕜 := ℝ) M) := by
  change (s • toEuclideanCLM (𝕜 := ℝ) M) * (t • toEuclideanCLM (𝕜 := ℝ) M) =
    (t • toEuclideanCLM (𝕜 := ℝ) M) * (s • toEuclideanCLM (𝕜 := ℝ) M)
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_comm s t]

private lemma exp_neg_add_toEuclideanCLM (M : Matrix ι ι ℝ) (s t : ℝ) :
    NormedSpace.exp (-(s + t) • toEuclideanCLM (𝕜 := ℝ) M) =
      NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) M) *
        NormedSpace.exp (-t • toEuclideanCLM (𝕜 := ℝ) M) := by
  rw [show -(s + t) = -s + -t by ring, add_smul]
  exact NormedSpace.exp_add_of_commute (commute_smul_toEuclideanCLM M (-s) (-t))

private lemma continuous_exp_neg_toEuclideanCLM (M : Matrix ι ι ℝ) :
    Continuous fun t : ℝ ↦ NormedSpace.exp (-t • toEuclideanCLM (𝕜 := ℝ) M) :=
  NormedSpace.exp_continuous.comp (continuous_neg.smul continuous_const)

private lemma hasDerivAt_exp_neg_toEuclideanCLM (M : Matrix ι ι ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (-u • toEuclideanCLM (𝕜 := ℝ) M))
      (-toEuclideanCLM (𝕜 := ℝ) M * NormedSpace.exp (-t • toEuclideanCLM (𝕜 := ℝ) M)) t := by
  have h := hasDerivAt_exp_smul_const' (-toEuclideanCLM (𝕜 := ℝ) M) t
  simp only [smul_neg, ← neg_smul, neg_mul] at h; exact h

/-- Matrix representation of the Ornstein–Uhlenbeck propagator $\exp(-t M)$. -/
noncomputable def multivariateOUPropagator (M : Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  (toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm (NormedSpace.exp (-t • toEuclideanCLM (𝕜 := ℝ) M))

/-- Unapplied definitional equality for `ProbabilityTheory.multivariateOUPropagator`. -/
theorem multivariateOUPropagator_def (M : Matrix ι ι ℝ) :
    multivariateOUPropagator M = fun t ↦ (toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm
      (NormedSpace.exp (-t • toEuclideanCLM (𝕜 := ℝ) M)) := by rfl

/-- Operator representation of `ProbabilityTheory.multivariateOUPropagator`. -/
@[simp, grind =] theorem toEuclideanCLM_multivariateOUPropagator (M : Matrix ι ι ℝ) (t : ℝ) :
    toEuclideanCLM (𝕜 := ℝ) (multivariateOUPropagator M t) =
      NormedSpace.exp (-t • toEuclideanCLM (𝕜 := ℝ) M) :=
  (toEuclideanCLM (n := ι) (𝕜 := ℝ)).apply_symm_apply _

/-- Identity value of `ProbabilityTheory.multivariateOUPropagator` at $t = 0$. -/
@[simp] theorem multivariateOUPropagator_zero (M : Matrix ι ι ℝ) :
    multivariateOUPropagator M 0 = 1 := by simp [multivariateOUPropagator]

/-- Semigroup law $\exp(-(s + t) M) = \exp(-s M)\exp(-t M)$ for `multivariateOUPropagator`. -/
theorem multivariateOUPropagator_add (M : Matrix ι ι ℝ) (s t : ℝ) :
    multivariateOUPropagator M (s + t) =
      multivariateOUPropagator M s * multivariateOUPropagator M t := by
  suffices toEuclideanCLM (𝕜 := ℝ) (multivariateOUPropagator M (s + t)) =
      toEuclideanCLM (𝕜 := ℝ) (multivariateOUPropagator M s * multivariateOUPropagator M t) from
    (toEuclideanCLM (n := ι) (𝕜 := ℝ)).injective this
  rw [map_mul, toEuclideanCLM_multivariateOUPropagator, toEuclideanCLM_multivariateOUPropagator,
    toEuclideanCLM_multivariateOUPropagator, exp_neg_add_toEuclideanCLM]

/-- Entrywise representation of `ProbabilityTheory.multivariateOUPropagator`. -/
theorem multivariateOUPropagator_entry (M : Matrix ι ι ℝ) (t : ℝ) (i j : ι) :
    multivariateOUPropagator M t i j =
      (NormedSpace.exp (-t • toEuclideanCLM (𝕜 := ℝ) M) (EuclideanSpace.single j 1)) i := by
  rw [← toEuclideanCLM_multivariateOUPropagator, toEuclideanCLM_apply_apply]; simp

/-- Deterministic mean trajectory $m(t, x_0)$ of the affine Ornstein–Uhlenbeck process. -/
noncomputable def multivariateOUMean (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (t : ℝ) (x₀ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  NormedSpace.exp (-t • toEuclideanCLM (𝕜 := ℝ) M) x₀ +
    ∫ s in (0 : ℝ)..t, NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) M) b

/-- Unapplied definitional equality for `ProbabilityTheory.multivariateOUMean`. -/
theorem multivariateOUMean_def (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) :
    multivariateOUMean M b = fun t x₀ ↦ NormedSpace.exp (-t • toEuclideanCLM (𝕜 := ℝ) M) x₀ +
      ∫ s in (0 : ℝ)..t, NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) M) b := by rfl

/-- Pointwise Duhamel formula for `ProbabilityTheory.multivariateOUMean`. -/
@[simp, grind =] theorem multivariateOUMean_apply (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (t : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    multivariateOUMean M b t x₀ = NormedSpace.exp (-t • toEuclideanCLM (𝕜 := ℝ) M) x₀ +
      ∫ s in (0 : ℝ)..t, NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) M) b := by rfl

/-- Initial condition $m(0, x_0) = x_0$ for `ProbabilityTheory.multivariateOUMean`. -/
theorem multivariateOUMean_zero (M : Matrix ι ι ℝ) (b x₀ : EuclideanSpace ℝ ι) :
    multivariateOUMean M b 0 x₀ = x₀ := by simp [multivariateOUMean]

/-- Differential equation $\frac{\mathrm{d}}{\mathrm{d}t} m(t, x_0) = -M m(t, x_0) + b$. -/
theorem hasDerivAt_multivariateOUMean (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (t : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    HasDerivAt (fun u ↦ multivariateOUMean M b u x₀)
      (-M.toEuclideanLin (multivariateOUMean M b t x₀) + b) t := by
  let A := toEuclideanCLM (𝕜 := ℝ) M
  have hcb : Continuous fun s : ℝ ↦ NormedSpace.exp (-s • A) b :=
    (continuous_exp_neg_toEuclideanCLM M).clm_apply continuous_const
  have hd_v (v : EuclideanSpace ℝ ι) (s : ℝ) :
      HasDerivAt (fun u ↦ NormedSpace.exp (-u • A) v) ((-A) (NormedSpace.exp (-s • A) v)) s :=
    ((hasDerivAt_exp_neg_toEuclideanCLM M s).clm_apply (hasDerivAt_const s v)).congr_deriv
      (by simp [A])
  have hd_int : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, NormedSpace.exp (-s • A) b)
      (NormedSpace.exp (-t • A) b) t :=
    (intervalIntegral.integral_hasStrictDerivAt_right (hcb.intervalIntegrable 0 t)
      (hcb.stronglyMeasurableAtFilter volume _) hcb.continuousAt).hasDerivAt
  have hftc : (-A) (∫ s in (0 : ℝ)..t, NormedSpace.exp (-s • A) b) =
      NormedSpace.exp (-t • A) b - b := by
    rw [← (-A).intervalIntegral_comp_comm (hcb.intervalIntegrable 0 t),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd_v b s)
        (((-A).continuous.comp hcb).intervalIntegrable 0 t)]
    simp [A]
  refine ((hd_v x₀ t).add hd_int).congr_deriv ?_
  rw [multivariateOUMean_apply, ← toEuclideanCLM_apply (𝕜 := ℝ) M]
  change (-A) (NormedSpace.exp (-t • A) x₀) + NormedSpace.exp (-t • A) b =
    -(A (NormedSpace.exp (-t • A) x₀ + ∫ s in (0 : ℝ)..t, NormedSpace.exp (-s • A) b)) + b
  rw [neg_apply, map_add, neg_add, sub_eq_iff_eq_add.mp hftc.symm, neg_apply, add_assoc]

/-- Affine flow semigroup identity $m(s + t, x_0) = m(t, m(s, x_0))$. -/
theorem multivariateOUMean_add (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (s t : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    multivariateOUMean M b (s + t) x₀ =
      multivariateOUMean M b t (multivariateOUMean M b s x₀) := by
  let A := toEuclideanCLM (𝕜 := ℝ) M
  have hcb : Continuous fun u : ℝ ↦ NormedSpace.exp (-u • A) b :=
    (continuous_exp_neg_toEuclideanCLM M).clm_apply continuous_const
  simp only [multivariateOUMean_apply, map_add]
  have hx (u : ℝ) (v : EuclideanSpace ℝ ι) : NormedSpace.exp (-(u + t) • A) v =
      NormedSpace.exp (-t • A) (NormedSpace.exp (-u • A) v) := by
    dsimp only [A]
    rw [add_comm u t, exp_neg_add_toEuclideanCLM, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply]
  have hpush : NormedSpace.exp (-t • A) (∫ u in (0 : ℝ)..s, NormedSpace.exp (-u • A) b) =
      ∫ w in t..(s + t), NormedSpace.exp (-w • A) b := by
    rw [← (NormedSpace.exp (-t • A)).intervalIntegral_comp_comm (hcb.intervalIntegrable 0 s),
      intervalIntegral.integral_congr fun u _ ↦ (hx u b).symm,
      intervalIntegral.integral_comp_add_right (fun w ↦ NormedSpace.exp (-w • A) b) t, zero_add]
  rw [hx s x₀, hpush, add_assoc, add_comm (∫ w in t..(s + t), _) (∫ u in (0 : ℝ)..t, _),
    intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcb.intervalIntegrable 0 t) (hcb.intervalIntegrable t (s + t))]

/-- Finite-horizon Gramian covariance matrix $\Sigma_t$ ($0$ for $t < 0$). -/
noncomputable def multivariateOUCov (M : Matrix ι ι ℝ) (σ₀ t : ℝ) : Matrix ι ι ℝ :=
  if 0 ≤ t then Matrix.of fun i j ↦ σ₀ ^ 2 * ∫ s in (0 : ℝ)..t, ∑ k : ι,
    (NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) M) (EuclideanSpace.single k 1)) i *
      (NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) M) (EuclideanSpace.single k 1)) j
  else 0

/-- Unapplied definitional equality for `ProbabilityTheory.multivariateOUCov`. -/
theorem multivariateOUCov_def (M : Matrix ι ι ℝ) (σ₀ : ℝ) :
    multivariateOUCov M σ₀ = fun t ↦ if 0 ≤ t then
      Matrix.of fun i j ↦ σ₀ ^ 2 * ∫ s in (0 : ℝ)..t, ∑ k : ι,
        (NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) M) (EuclideanSpace.single k 1)) i *
          (NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) M) (EuclideanSpace.single k 1)) j
    else 0 := by rfl

/-- Evaluation of `ProbabilityTheory.multivariateOUCov` for $t \ge 0$. -/
theorem multivariateOUCov_of_nonneg (M : Matrix ι ι ℝ) (σ₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    multivariateOUCov M σ₀ t = Matrix.of fun i j ↦ σ₀ ^ 2 * ∫ s in (0 : ℝ)..t, ∑ k : ι,
      (NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) M) (EuclideanSpace.single k 1)) i *
        (NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) M) (EuclideanSpace.single k 1)) j :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Vanishing of `ProbabilityTheory.multivariateOUCov` for $t < 0$. -/
theorem multivariateOUCov_of_neg (M : Matrix ι ι ℝ) (σ₀ : ℝ) {t : ℝ} (ht : t < 0) :
    multivariateOUCov M σ₀ t = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)

/-- Vanishing of `ProbabilityTheory.multivariateOUCov` at $t = 0$. -/
@[simp] theorem multivariateOUCov_zero (M : Matrix ι ι ℝ) (σ₀ : ℝ) :
    multivariateOUCov M σ₀ 0 = 0 := by rw [multivariateOUCov_of_nonneg M σ₀ le_rfl]; ext i j; simp

/-- Vanishing of `ProbabilityTheory.multivariateOUCov` when $\sigma_0 = 0$. -/
@[simp] theorem multivariateOUCov_zero_vol (M : Matrix ι ι ℝ) (t : ℝ) :
    multivariateOUCov M 0 t = 0 := by
  by_cases ht : 0 ≤ t
  · rw [multivariateOUCov_of_nonneg M 0 ht]; ext i j; simp
  · exact multivariateOUCov_of_neg M 0 (not_le.mp ht)

/-- Entrywise Gramian integral representation of `multivariateOUCov` for $t \ge 0$. -/
theorem multivariateOUCov_apply_of_nonneg (M : Matrix ι ι ℝ) (σ₀ : ℝ) {t : ℝ}
    (ht : 0 ≤ t) (i j : ι) :
    multivariateOUCov M σ₀ t i j = σ₀ ^ 2 * ∫ s in (0 : ℝ)..t,
      (multivariateOUPropagator M s * (multivariateOUPropagator M s)ᵀ) i j := by
  rw [multivariateOUCov_of_nonneg M σ₀ ht, Matrix.of_apply]; congr 1

private lemma continuous_covIntegrand (M : Matrix ι ι ℝ) (i j : ι) :
    Continuous fun s : ℝ ↦
      (multivariateOUPropagator M s * (multivariateOUPropagator M s)ᵀ) i j := by
  have hent (p q : ι) : Continuous fun s : ℝ ↦ multivariateOUPropagator M s p q := by
    simp_rw [multivariateOUPropagator_entry]
    exact (PiLp.continuous_apply 2 _ p).comp
      ((continuous_exp_neg_toEuclideanCLM M).clm_apply continuous_const)
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
  exact continuous_finset_sum' Finset.univ fun k _ ↦ (hent i k).mul (hent j k)

/-- Symmetry of `ProbabilityTheory.multivariateOUCov` for all $t \in \mathbb{R}$. -/
theorem isSymm_multivariateOUCov (M : Matrix ι ι ℝ) (σ₀ t : ℝ) :
    (multivariateOUCov M σ₀ t).IsSymm := by
  ext i j; by_cases ht : 0 ≤ t
  · simp only [multivariateOUCov_of_nonneg M σ₀ ht, Matrix.transpose_apply, Matrix.of_apply,
      mul_comm]
  · simp [multivariateOUCov_of_neg M σ₀ (not_le.mp ht)]

private lemma isHermitian_multivariateOUCov (M : Matrix ι ι ℝ) (σ₀ t : ℝ) :
    (multivariateOUCov M σ₀ t).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact isSymm_multivariateOUCov M σ₀ t

private lemma norm_sq_adjoint_exp_eq (M : Matrix ι ι ℝ) (s : ℝ) (ξ : EuclideanSpace ℝ ι) :
    ‖(NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) M)).adjoint ξ‖ ^ 2 = ∑ i : ι, ∑ j : ι,
      ξ i * ξ j * (multivariateOUPropagator M s * (multivariateOUPropagator M s)ᵀ) i j := by
  rw [EuclideanSpace.norm_sq_eq]
  have hcoord (k : ι) : ((NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) M)).adjoint ξ) k =
      ∑ i : ι, ξ i * multivariateOUPropagator M s i k := by
    rw [show ((NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) M)).adjoint ξ) k =
        ⟪EuclideanSpace.single k 1,
          (NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) M)).adjoint ξ⟫_ℝ by
        rw [PiLp.inner_apply]; simp,
      ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [RCLike.inner_apply, conj_trivial, ← multivariateOUPropagator_entry, mul_comm]
  simp_rw [hcoord, Real.norm_eq_abs, sq_abs, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Quadratic form identity for `multivariateOUCov` when $t \ge 0$. -/
theorem dotProduct_multivariateOUCov_mulVec (M : Matrix ι ι ℝ) (σ₀ : ℝ) {t : ℝ}
    (ht : 0 ≤ t) (ξ : EuclideanSpace ℝ ι) :
    ξ.ofLp ⬝ᵥ multivariateOUCov M σ₀ t *ᵥ ξ.ofLp = σ₀ ^ 2 * ∫ s in (0 : ℝ)..t,
      ‖(NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) M)).adjoint ξ‖ ^ 2 := by
  simp_rw [norm_sq_adjoint_exp_eq]
  rw [(intervalIntegrable_and_integral_finset_sum Finset.univ fun i _ ↦
    (intervalIntegrable_and_integral_finset_sum Finset.univ fun j _ ↦
      ((continuous_covIntegrand M i j).const_mul (ξ i * ξ j)).intervalIntegrable 0 t).1).2]
  simp only [dotProduct, Matrix.mulVec, multivariateOUCov_apply_of_nonneg M σ₀ ht, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(intervalIntegrable_and_integral_finset_sum Finset.univ fun j _ ↦
    ((continuous_covIntegrand M i j).const_mul (ξ i * ξ j)).intervalIntegrable 0 t).2,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [intervalIntegral.integral_const_mul]; ring

/-- Positive semidefiniteness of `ProbabilityTheory.multivariateOUCov`. -/
theorem posSemidef_multivariateOUCov (M : Matrix ι ι ℝ) (σ₀ t : ℝ) :
    (multivariateOUCov M σ₀ t).PosSemidef := by
  by_cases ht : 0 ≤ t
  · refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨isHermitian_multivariateOUCov M σ₀ t, fun x ↦ ?_⟩
    rw [star_trivial, show x ⬝ᵥ multivariateOUCov M σ₀ t *ᵥ x =
      (WithLp.toLp 2 x).ofLp ⬝ᵥ multivariateOUCov M σ₀ t *ᵥ (WithLp.toLp 2 x).ofLp from rfl,
      dotProduct_multivariateOUCov_mulVec M σ₀ ht (WithLp.toLp 2 x)]
    exact mul_nonneg (sq_nonneg σ₀) (intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _)
  · rw [multivariateOUCov_of_neg M σ₀ (not_le.mp ht)]; exact Matrix.PosSemidef.zero

/-- Strict positive definiteness of `multivariateOUCov` when $\sigma_0 \ne 0$ and $t > 0$. -/
theorem posDef_multivariateOUCov_of_pos (M : Matrix ι ι ℝ) {σ₀ t : ℝ} (hσ : σ₀ ≠ 0)
    (ht : 0 < t) : (multivariateOUCov M σ₀ t).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_multivariateOUCov M σ₀ t, fun x hx ↦ ?_⟩
  let ξ : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have hξ : ξ ≠ 0 := fun h0 ↦ hx (congrArg WithLp.ofLp h0)
  rw [star_trivial]
  change 0 < ξ.ofLp ⬝ᵥ multivariateOUCov M σ₀ t *ᵥ ξ.ofLp
  rw [dotProduct_multivariateOUCov_mulVec M σ₀ ht.le ξ]
  have hcont : Continuous fun s : ℝ ↦
      ‖(NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) M)).adjoint ξ‖ ^ 2 := by
    simp_rw [norm_sq_adjoint_exp_eq]
    exact continuous_finset_sum' Finset.univ fun i _ ↦
      continuous_finset_sum' Finset.univ fun j _ ↦
        continuous_const.mul (continuous_covIntegrand M i j)
  refine mul_pos (sq_pos_of_ne_zero hσ)
    (intervalIntegral.integral_pos ht hcont.continuousOn (fun _ _ ↦ sq_nonneg _)
      ⟨0, left_mem_Icc.mpr ht.le, ?_⟩)
  rw [neg_zero, zero_smul, NormedSpace.exp_zero, ContinuousLinearMap.one_def,
    ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hξ)

/-- Nonnegativity of $\mathrm{tr}(\Sigma_t)$ for all $t \in \mathbb{R}$. -/
theorem trace_multivariateOUCov_nonneg (M : Matrix ι ι ℝ) (σ₀ t : ℝ) :
    0 ≤ (multivariateOUCov M σ₀ t).trace := (posSemidef_multivariateOUCov M σ₀ t).trace_nonneg

/-- Differential Lyapunov equation for `multivariateOUCov` on `Ici 0`. -/
theorem hasDerivWithinAt_multivariateOUCov (M : Matrix ι ι ℝ) (σ₀ : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (i j : ι) : HasDerivWithinAt (fun u ↦ multivariateOUCov M σ₀ u i j)
      ((-M * multivariateOUCov M σ₀ t - multivariateOUCov M σ₀ t * Mᵀ + σ₀ ^ 2 • 1) i j)
      (Ici 0) t := by
  let G : ℝ → Matrix ι ι ℝ := fun s ↦
    multivariateOUPropagator M s * (multivariateOUPropagator M s)ᵀ
  let g : ℝ → ℝ := fun u ↦ σ₀ ^ 2 * ∫ s in (0 : ℝ)..u, G s i j
  have hg_eq : ∀ u ∈ Ici (0 : ℝ), multivariateOUCov M σ₀ u i j = g u :=
    fun u hu ↦ multivariateOUCov_apply_of_nonneg M σ₀ hu i j
  have hg_deriv : HasDerivAt g (σ₀ ^ 2 * G t i j) t :=
    ((intervalIntegral.integral_hasStrictDerivAt_right
      ((continuous_covIntegrand M i j).intervalIntegrable 0 t)
      ((continuous_covIntegrand M i j).stronglyMeasurableAtFilter volume _)
      (continuous_covIntegrand M i j).continuousAt).hasDerivAt).const_mul (σ₀ ^ 2)
  have hd_entry (p q : ι) (s : ℝ) : HasDerivAt (fun u ↦ multivariateOUPropagator M u p q)
      ((-M * multivariateOUPropagator M s) p q) s := by
    have hfun : (fun u ↦ multivariateOUPropagator M u p q) = fun u ↦
        (EuclideanSpace.proj (𝕜 := ℝ) p)
          (NormedSpace.exp (-u • toEuclideanCLM (𝕜 := ℝ) M) (EuclideanSpace.single q 1)) := by
      ext u; simp [multivariateOUPropagator_entry]
    rw [hfun]
    refine ((EuclideanSpace.proj (𝕜 := ℝ) p).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_exp_neg_toEuclideanCLM M s).clm_apply
        (hasDerivAt_const s (EuclideanSpace.single q 1)))).congr_deriv ?_
    have hm : (-toEuclideanCLM (𝕜 := ℝ) M *
          NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) M)) (EuclideanSpace.single q 1) =
        toEuclideanCLM (𝕜 := ℝ) (-M * multivariateOUPropagator M s)
          (EuclideanSpace.single q 1) := by congr 1; simp [neg_mul]
    rw [map_zero, add_zero, hm, show ∀ v : EuclideanSpace ℝ ι,
      EuclideanSpace.proj (𝕜 := ℝ) p v = v p from fun _ ↦ rfl, toEuclideanCLM_apply_apply]; simp
  let gram' : ℝ → ℝ := fun s ↦ (-M * G s - G s * Mᵀ) i j
  have hd_gram (s : ℝ) : HasDerivAt (fun u ↦ G u i j) (gram' s) s := by
    dsimp only [G]; simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
    refine (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
      (hd_entry i k s).mul (hd_entry j k s)).congr_deriv ?_
    dsimp only [gram', G]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.neg_apply, Matrix.transpose_apply,
      Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, neg_mul, mul_neg,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1 <;> rw [Finset.sum_comm] <;>
      exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcont_L : Continuous fun s : ℝ ↦ ∑ k : ι, -M i k * G s k j :=
    continuous_finset_sum' Finset.univ fun k _ ↦
      continuous_const.mul (continuous_covIntegrand M k j)
  have hcont_R : Continuous fun s : ℝ ↦ ∑ k : ι, G s i k * M j k :=
    continuous_finset_sum' Finset.univ fun k _ ↦
      (continuous_covIntegrand M i k).mul continuous_const
  have hgram'_eq : gram' = fun s ↦ (∑ k : ι, -M i k * G s k j) - ∑ k : ι, G s i k * M j k := by
    ext s; simp [gram', Matrix.mul_apply]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd_gram s)
    ((by rw [hgram'_eq]; exact hcont_L.sub hcont_R : Continuous gram').intervalIntegrable 0 t)
  have hlhs : (-M * multivariateOUCov M σ₀ t - multivariateOUCov M σ₀ t * Mᵀ) i j =
      σ₀ ^ 2 * ∫ s in (0 : ℝ)..t, gram' s := by
    rw [hgram'_eq, intervalIntegral.integral_sub (hcont_L.intervalIntegrable 0 t)
        (hcont_R.intervalIntegrable 0 t),
      (intervalIntegrable_and_integral_finset_sum Finset.univ fun k _ ↦
        ((continuous_covIntegrand M k j).const_mul (-M i k)).intervalIntegrable 0 t).2,
      (intervalIntegrable_and_integral_finset_sum Finset.univ fun k _ ↦
        ((continuous_covIntegrand M i k).mul_const (M j k)).intervalIntegrable 0 t).2,
      Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.neg_apply, Matrix.transpose_apply,
      multivariateOUCov_apply_of_nonneg M σ₀ ht, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_mul_const, mul_sub, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by ring
  refine (hg_deriv.hasDerivWithinAt.congr hg_eq (hg_eq t ht)).congr_deriv ?_
  rw [Matrix.add_apply, hlhs, hftc]; dsimp only [G]; rw [multivariateOUPropagator_zero]
  simp only [Matrix.smul_apply, smul_eq_mul, transpose_one, mul_one]; ring

/-- Interior differential Lyapunov equation for $t > 0$. -/
theorem hasDerivAt_multivariateOUCov (M : Matrix ι ι ℝ) (σ₀ : ℝ) {t : ℝ} (ht : 0 < t) (i j : ι) :
    HasDerivAt (fun u ↦ multivariateOUCov M σ₀ u i j)
      ((-M * multivariateOUCov M σ₀ t - multivariateOUCov M σ₀ t * Mᵀ + σ₀ ^ 2 • 1) i j) t :=
  (hasDerivWithinAt_multivariateOUCov M σ₀ ht.le i j).hasDerivAt (Ici_mem_nhds ht)

/-- Right-hand trace differential Lyapunov identity on $[0, \infty)$. -/
theorem hasDerivWithinAt_trace_multivariateOUCov (M : Matrix ι ι ℝ) (σ₀ : ℝ) {t : ℝ}
    (ht : 0 ≤ t) : HasDerivWithinAt (fun u ↦ (multivariateOUCov M σ₀ u).trace)
      (-2 * (M * multivariateOUCov M σ₀ t).trace + (Fintype.card ι : ℝ) * σ₀ ^ 2) (Ici 0) t := by
  change HasDerivWithinAt (fun u ↦ ∑ i : ι, multivariateOUCov M σ₀ u i i) _ (Ici 0) t
  refine (HasDerivWithinAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    hasDerivWithinAt_multivariateOUCov M σ₀ ht i i).congr_deriv ?_
  have htr : (multivariateOUCov M σ₀ t * Mᵀ).trace = (M * multivariateOUCov M σ₀ t).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      (isSymm_multivariateOUCov M σ₀ t).eq]
  change (-M * multivariateOUCov M σ₀ t - multivariateOUCov M σ₀ t * Mᵀ + σ₀ ^ 2 • 1).trace = _
  rw [Matrix.trace_add, Matrix.trace_sub, Matrix.neg_mul, Matrix.trace_neg, htr,
    Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]; ring

/-- Interior trace differential Lyapunov identity for $t > 0$. -/
theorem hasDerivAt_trace_multivariateOUCov (M : Matrix ι ι ℝ) (σ₀ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u ↦ (multivariateOUCov M σ₀ u).trace)
      (-2 * (M * multivariateOUCov M σ₀ t).trace + (Fintype.card ι : ℝ) * σ₀ ^ 2) t :=
  (hasDerivWithinAt_trace_multivariateOUCov M σ₀ ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Semigroup cocycle identity for `multivariateOUCov` when $s, t \ge 0$. -/
theorem multivariateOUCov_add (M : Matrix ι ι ℝ) (σ₀ : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    multivariateOUCov M σ₀ (s + t) = multivariateOUCov M σ₀ t +
      multivariateOUPropagator M t * multivariateOUCov M σ₀ s *
        (multivariateOUPropagator M t)ᵀ := by
  let G : ℝ → Matrix ι ι ℝ := fun v ↦
    multivariateOUPropagator M v * (multivariateOUPropagator M v)ᵀ
  ext i j
  rw [Matrix.add_apply, multivariateOUCov_apply_of_nonneg M σ₀ (add_nonneg hs ht) i j,
    multivariateOUCov_apply_of_nonneg M σ₀ ht i j,
    ← intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((continuous_covIntegrand M i j).intervalIntegrable 0 t)
      ((continuous_covIntegrand M i j).intervalIntegrable t (s + t)), mul_add]
  congr 1
  have hcomp := intervalIntegral.integral_comp_add_right (fun u ↦ G u i j) t (a := 0) (b := s)
  rw [zero_add] at hcomp; change σ₀ ^ 2 * ∫ x in t..(s + t), G x i j = _; rw [← hcomp]
  have hshift (u : ℝ) : G (u + t) i j = ∑ q : ι, ∑ p : ι,
      multivariateOUPropagator M t i p * G u p q * multivariateOUPropagator M t j q := by
    have hmul : G (u + t) = multivariateOUPropagator M t * G u *
        (multivariateOUPropagator M t)ᵀ := by
      dsimp only [G]; rw [add_comm u t, multivariateOUPropagator_add, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun q _ ↦ by
      rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  simp_rw [hshift]
  have hint (p q : ι) : IntervalIntegrable
      (fun u ↦ multivariateOUPropagator M t i p * G u p q *
        multivariateOUPropagator M t j q) volume 0 s :=
    (((continuous_covIntegrand M p q).const_mul _).mul_const _).intervalIntegrable 0 s
  rw [(intervalIntegrable_and_integral_finset_sum Finset.univ fun q _ ↦
    (intervalIntegrable_and_integral_finset_sum Finset.univ fun p _ ↦ hint p q).1).2,
    Finset.mul_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [(intervalIntegrable_and_integral_finset_sum Finset.univ fun p _ ↦ hint p q).2,
    Finset.mul_sum, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [multivariateOUCov_apply_of_nonneg M σ₀ hs p q]
  change σ₀ ^ 2 * ∫ u in (0 : ℝ)..s,
      multivariateOUPropagator M t i p * G u p q * multivariateOUPropagator M t j q =
    multivariateOUPropagator M t i p * (σ₀ ^ 2 * ∫ u in (0 : ℝ)..s, G u p q) *
      multivariateOUPropagator M t j q
  simp only [mul_assoc, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  ring
end MeanAndCovariance

section TransitionKernel
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Markov Gaussian kernel $P_t(x, \cdot) = \mathcal{N}(m(\max(t, 0), x), \Sigma_t)$. -/
noncomputable def multivariateOUKernel (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (σ₀ t : ℝ) : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) where
  toFun x := multivariateGaussian (multivariateOUMean M b (max t 0) x) (multivariateOUCov M σ₀ t)
  measurable' := measurable_multivariateGaussian.comp
    ((((NormedSpace.exp (-(max t 0) • toEuclideanCLM (𝕜 := ℝ) M)).continuous.add
      continuous_const)).prodMk continuous_const).measurable

/-- Unapplied definitional equality for `ProbabilityTheory.multivariateOUKernel`. -/
theorem multivariateOUKernel_def (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (σ₀ t : ℝ) :
    ⇑(multivariateOUKernel M b σ₀ t) = fun x ↦
      multivariateGaussian (multivariateOUMean M b (max t 0) x)
        (multivariateOUCov M σ₀ t) := by rfl

/-- Pointwise Gaussian law of `ProbabilityTheory.multivariateOUKernel`. -/
@[simp, grind =] theorem multivariateOUKernel_apply (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (σ₀ t : ℝ) (x : EuclideanSpace ℝ ι) :
    multivariateOUKernel M b σ₀ t x =
      multivariateGaussian (multivariateOUMean M b (max t 0) x)
        (multivariateOUCov M σ₀ t) := by rfl

/-- Evaluation of `ProbabilityTheory.multivariateOUKernel` for $t \ge 0$. -/
theorem multivariateOUKernel_of_nonneg (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (σ₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ ι) :
    multivariateOUKernel M b σ₀ t x =
      multivariateGaussian (multivariateOUMean M b t x) (multivariateOUCov M σ₀ t) := by
  rw [multivariateOUKernel_apply, max_eq_left ht]

/-- Markov property of `ProbabilityTheory.multivariateOUKernel`. -/
instance instIsMarkovKernelMultivariateOUKernel (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (σ₀ t : ℝ) : IsMarkovKernel (multivariateOUKernel M b σ₀ t) :=
  ⟨fun _ ↦ by rw [multivariateOUKernel_apply]; infer_instance⟩

/-- Identity transition kernel $P_0 = \mathrm{id}$ at $t = 0$. -/
@[simp] theorem multivariateOUKernel_zero (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (σ₀ : ℝ) :
    multivariateOUKernel M b σ₀ 0 = Kernel.id := by
  ext x : 1
  rw [multivariateOUKernel_apply, max_self, multivariateOUMean_zero, multivariateOUCov_zero,
    Kernel.id_apply]
  apply Measure.ext_of_charFun; ext ξ
  rw [charFun_multivariateGaussian Matrix.PosSemidef.zero ξ, charFun_dirac]
  simp [real_inner_comm]

/-- **Chapman–Kolmogorov semigroup property** $P_{s + t} = P_t \circ_k P_s$ for $s, t \ge 0$. -/
theorem multivariateOUKernel_add (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (σ₀ : ℝ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    multivariateOUKernel M b σ₀ (s + t) =
      multivariateOUKernel M b σ₀ t ∘ₖ multivariateOUKernel M b σ₀ s := by
  ext x₀ : 1; apply Measure.ext_of_charFun; ext ξ
  let A := toEuclideanCLM (𝕜 := ℝ) M; let E_t := NormedSpace.exp (-t • A)
  let c_t : EuclideanSpace ℝ ι := ∫ u in (0 : ℝ)..t, NormedSpace.exp (-u • A) b
  have hchar_int : Integrable (fun z : EuclideanSpace ℝ ι ↦ Complex.exp (⟪z, ξ⟫_ℝ * Complex.I))
      ((multivariateOUKernel M b σ₀ t ∘ₖ multivariateOUKernel M b σ₀ s) x₀) :=
    Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun _ ↦ by simp [mul_comm])
  symm; rw [charFun_apply, Kernel.integral_comp hchar_int]
  have hinner_t (y : EuclideanSpace ℝ ι) :
      ∫ z, Complex.exp (⟪z, ξ⟫_ℝ * Complex.I) ∂multivariateOUKernel M b σ₀ t y =
        Complex.exp (⟪ξ, c_t⟫_ℝ * Complex.I -
            (ξ.ofLp ⬝ᵥ multivariateOUCov M σ₀ t *ᵥ ξ.ofLp : ℝ) / 2) *
          Complex.exp (⟪y, E_t.adjoint ξ⟫_ℝ * Complex.I) := by
    rw [← charFun_apply, multivariateOUKernel_of_nonneg M b σ₀ ht y,
      charFun_multivariateGaussian (posSemidef_multivariateOUCov M σ₀ t) ξ,
      multivariateOUMean_apply, inner_add_right, ← ContinuousLinearMap.adjoint_inner_left,
      real_inner_comm (E_t.adjoint ξ) y, ← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hinner_t]
  rw [integral_const_mul, ← charFun_apply, multivariateOUKernel_of_nonneg M b σ₀ hs x₀,
    charFun_multivariateGaussian (posSemidef_multivariateOUCov M σ₀ s) (E_t.adjoint ξ),
    ← Complex.exp_add, multivariateOUKernel_of_nonneg M b σ₀ (add_nonneg hs ht) x₀,
    charFun_multivariateGaussian (posSemidef_multivariateOUCov M σ₀ (s + t)) ξ]; congr 1
  have hmean : ⟪E_t.adjoint ξ, multivariateOUMean M b s x₀⟫_ℝ + ⟪ξ, c_t⟫_ℝ =
      ⟪ξ, multivariateOUMean M b (s + t) x₀⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_left, multivariateOUMean_add M b s t x₀,
      multivariateOUMean_apply M b t, inner_add_right]
  have hquad : (ξ.ofLp ⬝ᵥ multivariateOUCov M σ₀ t *ᵥ ξ.ofLp) +
      ((E_t.adjoint ξ).ofLp ⬝ᵥ multivariateOUCov M σ₀ s *ᵥ (E_t.adjoint ξ).ofLp) =
      ξ.ofLp ⬝ᵥ multivariateOUCov M σ₀ (s + t) *ᵥ ξ.ofLp := by
    rw [multivariateOUCov_add M σ₀ hs ht, Matrix.add_mulVec, dotProduct_add]; congr 1
    have hadj_vec : (E_t.adjoint ξ).ofLp = (multivariateOUPropagator M t)ᵀ *ᵥ ξ.ofLp := by
      rw [show E_t.adjoint = toEuclideanCLM (𝕜 := ℝ) (multivariateOUPropagator M t)ᵀ by
        rw [← conjTranspose_eq_transpose_of_trivial, ← adjoint_toEuclideanCLM,
          toEuclideanCLM_multivariateOUPropagator], ofLp_toEuclideanCLM]
    rw [hadj_vec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec ξ.ofLp (multivariateOUPropagator M t),
      ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose]
  have hmeanC := congrArg (fun r : ℝ ↦ (r : ℂ) * Complex.I) hmean
  have hquadC := congrArg (fun r : ℝ ↦ (r : ℂ) / 2) hquad
  push_cast at hmeanC hquadC ⊢; linear_combination hmeanC - hquadC

/-- First moment $\int y\,\mathrm{d}P_t(x, y) = m(t, x)$ for $t \ge 0$. -/
theorem integral_id_multivariateOUKernel (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (σ₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ ι) :
    ∫ y, y ∂(multivariateOUKernel M b σ₀ t x) = multivariateOUMean M b t x := by
  rw [multivariateOUKernel_of_nonneg M b σ₀ ht x, integral_id_multivariateGaussian]

/-- Exact second moment of `multivariateOUKernel` for $t \ge 0$. -/
theorem integral_norm_sq_multivariateOUKernel (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (σ₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ ι) :
    ∫ y, ‖y‖ ^ 2 ∂(multivariateOUKernel M b σ₀ t x) =
      ‖multivariateOUMean M b t x‖ ^ 2 + (multivariateOUCov M σ₀ t).trace := by
  let μ := multivariateOUMean M b t x; let S := multivariateOUCov M σ₀ t
  have hS : S.PosSemidef := posSemidef_multivariateOUCov M σ₀ t
  rw [multivariateOUKernel_of_nonneg M b σ₀ ht x]
  simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  have hG : HasGaussianLaw (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      (multivariateGaussian μ S) := IsGaussian.hasGaussianLaw_id
  have hmem (i : ι) : MemLp (fun y : EuclideanSpace ℝ ι ↦ y i) 2 (multivariateGaussian μ S) :=
    (hG.map_fun (EuclideanSpace.proj (𝕜 := ℝ) i)).memLp_two
  rw [(integrable_and_integral_finset_sum Finset.univ fun i _ ↦ (hmem i).integrable_sq).2]
  have hcoord (i : ι) : (∫ y : EuclideanSpace ℝ ι, y i ^ 2 ∂multivariateGaussian μ S) =
      μ i ^ 2 + S i i := by
    have hvar := variance_eq_sub (hmem i); rw [variance_eval_multivariateGaussian hS i] at hvar
    have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hG.integrable
    dsimp only [id] at hcomm; rw [integral_id_multivariateGaussian] at hcomm
    rw [show (∫ y : EuclideanSpace ℝ ι, y i ∂multivariateGaussian μ S) = μ i from hcomm] at hvar
    change (∫ y : EuclideanSpace ℝ ι, y i ^ 2 ∂multivariateGaussian μ S) = μ i ^ 2 + S i i
    linarith [show (∫ y : EuclideanSpace ℝ ι, ((fun z : EuclideanSpace ℝ ι ↦ z i) ^ 2) y
      ∂multivariateGaussian μ S) = ∫ y, y i ^ 2 ∂multivariateGaussian μ S from rfl]
  simp_rw [hcoord, Finset.sum_add_distrib]; rfl

/-- Dimension-free centered fourth-moment bound for `multivariateGaussian`. -/
theorem integral_norm_sub_pow_four_multivariateGaussian_le (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    ∫ y, ‖y - μ‖ ^ 4 ∂multivariateGaussian μ S ≤ 3 * S.trace ^ 2 := by
  let P := multivariateGaussian μ S
  have hG : HasGaussianLaw (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) P :=
    IsGaussian.hasGaussianLaw_id
  have hint4 (i : ι) : Integrable (fun y : EuclideanSpace ℝ ι ↦ (y i - μ i) ^ 4) P := by
    refine (((hG.map_fun (EuclideanSpace.proj (𝕜 := ℝ) i)).memLp (by norm_num)).sub
      (memLp_const (μ i)) |>.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)).congr
      (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp; rw [show |y i - μ i| ^ 4 = (|y i - μ i| ^ 2) ^ 2 by ring, sq_abs]; ring
  have hmom4 (i : ι) : (∫ y : EuclideanSpace ℝ ι, (y i - μ i) ^ 4 ∂P) = 3 * S i i ^ 2 := by
    have hmp := measurePreserving_eval_multivariateGaussian (μ := μ) hS (i := i)
    rw [← integral_map hmp.measurable.aemeasurable
        (by fun_prop : Continuous fun z : ℝ ↦ (z - μ i) ^ 4).aestronglyMeasurable,
      hmp.map_eq, TauCeti.Probability.integral_sub_pow_four_gaussianReal,
      Real.coe_toNNReal (S i i) hS.diag_nonneg]
  have hint22 (i j : ι) :
      Integrable (fun y : EuclideanSpace ℝ ι ↦ (y i - μ i) ^ 2 * (y j - μ j) ^ 2) P := by
    refine (((hint4 i).add (hint4 j)).div_const 2).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    nlinarith [sq_nonneg ((y i - μ i) ^ 2 - (y j - μ j) ^ 2)]
  have hpair (i j : ι) :
      (∫ y : EuclideanSpace ℝ ι, (y i - μ i) ^ 2 * (y j - μ j) ^ 2 ∂P) ≤ 3 * S i i * S j j := by
    have hε (ε : ℝ) (hε : 0 < ε) :
        (∫ y : EuclideanSpace ℝ ι, (y i - μ i) ^ 2 * (y j - μ j) ^ 2 ∂P) ≤
          3 * (S i i + ε) * (S j j + ε) := by
      let a := S i i + ε; let b := S j j + ε
      have ha : 0 < a := add_pos_of_nonneg_of_pos hS.diag_nonneg hε
      have hb : 0 < b := add_pos_of_nonneg_of_pos hS.diag_nonneg hε
      have hrhs : Integrable
          (fun y : EuclideanSpace ℝ ι ↦ b ^ 2 * (y i - μ i) ^ 4 + a ^ 2 * (y j - μ j) ^ 4) P :=
        ((hint4 i).const_mul (b ^ 2)).add ((hint4 j).const_mul (a ^ 2))
      have hm := integral_mono ((hint22 i j).const_mul (2 * a * b)) hrhs fun y ↦ by
        nlinarith [sq_nonneg (b * (y i - μ i) ^ 2 - a * (y j - μ j) ^ 2)]
      rw [integral_const_mul, integral_add ((hint4 i).const_mul _) ((hint4 j).const_mul _),
        integral_const_mul, integral_const_mul, hmom4 i, hmom4 j] at hm
      have h1 : S i i ^ 2 ≤ a ^ 2 := by dsimp [a]; nlinarith [hS.diag_nonneg (i := i)]
      have h2 : S j j ^ 2 ≤ b ^ 2 := by dsimp [b]; nlinarith [hS.diag_nonneg (i := j)]
      exact le_of_mul_le_mul_left
        (by nlinarith [sq_nonneg a, sq_nonneg b] : _ ≤ (2 * a * b) * (3 * a * b)) (by positivity)
    have htend : Tendsto (fun ε : ℝ ↦ 3 * (S i i + ε) * (S j j + ε)) (𝓝[>] 0)
        (𝓝 (3 * (S i i + 0) * (S j j + 0))) :=
      (by fun_prop : Continuous fun ε : ℝ ↦ 3 * (S i i + ε) * (S j j + ε)).continuousAt.tendsto
        |>.mono_left nhdsWithin_le_nhds
    simpa using ge_of_tendsto htend
      (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall hε))
  have hnorm4 (y : EuclideanSpace ℝ ι) :
      ‖y - μ‖ ^ 4 = ∑ i : ι, ∑ j : ι, (y i - μ i) ^ 2 * (y j - μ j) ^ 2 := by
    have h2 : ‖y - μ‖ ^ 2 = ∑ i : ι, (y i - μ i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    rw [show ‖y - μ‖ ^ 4 = (‖y - μ‖ ^ 2) ^ 2 by ring, h2, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  simp_rw [hnorm4]
  rw [(integrable_and_integral_finset_sum Finset.univ
    fun i _ ↦ (integrable_and_integral_finset_sum Finset.univ fun j _ ↦ hint22 i j).1).2]
  calc (∑ i : ι, ∫ y, ∑ j : ι, (y i - μ i) ^ 2 * (y j - μ j) ^ 2 ∂P)
      = ∑ i : ι, ∑ j : ι, ∫ y, (y i - μ i) ^ 2 * (y j - μ j) ^ 2 ∂P :=
        Finset.sum_congr rfl fun i _ ↦
          (integrable_and_integral_finset_sum Finset.univ fun j _ ↦ hint22 i j).2
    _ ≤ ∑ i : ι, ∑ j : ι, 3 * S i i * S j j :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair i j
    _ = 3 * S.trace ^ 2 := by
        change ∑ i : ι, ∑ j : ι, 3 * S i i * S j j = 3 * (∑ i : ι, S i i) ^ 2
        rw [sq, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Zero-mean fourth-moment bound for `multivariateGaussian`. -/
theorem integral_norm_pow_four_multivariateGaussian_zero_le {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) : ∫ y, ‖y‖ ^ 4 ∂multivariateGaussian 0 S ≤ 3 * S.trace ^ 2 := by
  simpa using integral_norm_sub_pow_four_multivariateGaussian_le 0 hS

/-- Centered fourth-moment bound for `multivariateOUKernel` ($t \ge 0$). -/
theorem integral_norm_sub_pow_four_multivariateOUKernel_le (M : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) (σ₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ ι) :
    ∫ y, ‖y - multivariateOUMean M b t x‖ ^ 4 ∂(multivariateOUKernel M b σ₀ t x) ≤
      3 * (multivariateOUCov M σ₀ t).trace ^ 2 := by
  rw [multivariateOUKernel_of_nonneg M b σ₀ ht x]
  exact integral_norm_sub_pow_four_multivariateGaussian_le _ (posSemidef_multivariateOUCov M σ₀ t)

/-- Uncentered fourth-moment bound for `multivariateOUKernel` ($t \ge 0$). -/
theorem integral_norm_pow_four_multivariateOUKernel_le (M : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) (σ₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ ι) :
    ∫ y, ‖y‖ ^ 4 ∂(multivariateOUKernel M b σ₀ t x) ≤
      8 * ‖multivariateOUMean M b t x‖ ^ 4 + 24 * (multivariateOUCov M σ₀ t).trace ^ 2 := by
  let μ := multivariateOUMean M b t x; let S := multivariateOUCov M σ₀ t
  rw [multivariateOUKernel_of_nonneg M b σ₀ ht x]
  have hint_y : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 4) (multivariateGaussian μ S) :=
    (IsGaussian.hasGaussianLaw_id.memLp (by norm_num)).integrable_norm_pow (by norm_num)
  have hint_sub : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y - μ‖ ^ 4)
      (multivariateGaussian μ S) :=
    ((IsGaussian.hasGaussianLaw_id.memLp (by norm_num)).sub (memLp_const μ)).integrable_norm_pow
      (by norm_num)
  have hrhs : Integrable (fun y : EuclideanSpace ℝ ι ↦ 8 * ‖y - μ‖ ^ 4 + 8 * ‖μ‖ ^ 4)
      (multivariateGaussian μ S) := (hint_sub.const_mul 8).add (integrable_const (8 * ‖μ‖ ^ 4))
  have hmono := integral_mono hint_y hrhs fun y ↦ by
    have htri : ‖y‖ ≤ ‖y - μ‖ + ‖μ‖ := by simpa using norm_add_le (y - μ) μ
    have h1 : ‖y‖ ^ 2 ≤ 2 * (‖y - μ‖ ^ 2 + ‖μ‖ ^ 2) := by
      nlinarith [norm_nonneg y, norm_nonneg (y - μ), norm_nonneg μ, sq_nonneg (‖y - μ‖ - ‖μ‖)]
    nlinarith [sq_nonneg (‖y - μ‖ ^ 2 - ‖μ‖ ^ 2), sq_nonneg ‖y‖]
  rw [integral_add (hint_sub.const_mul 8) (integrable_const (8 * ‖μ‖ ^ 4)), integral_const_mul,
    integral_const] at hmono
  simp only [probReal_univ, one_smul] at hmono
  linarith [integral_norm_sub_pow_four_multivariateGaussian_le μ
    (posSemidef_multivariateOUCov M σ₀ t)]
end TransitionKernel

section ScalarAndCoupledSpecialization
private lemma matrix_of_fin_one (γ : ℝ) :
    (Matrix.of fun (_ _ : Fin 1) ↦ γ) = γ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j; fin_cases i; fin_cases j; simp

/-- Scalar-multiple drift specialization $\exp(-t (\gamma I)) = e^{-\gamma t} I$. -/
theorem multivariateOUPropagator_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] (γ t : ℝ) :
    multivariateOUPropagator (γ • (1 : Matrix ι ι ℝ)) t = Real.exp (-γ * t) • 1 := by
  suffices toEuclideanCLM (𝕜 := ℝ) (multivariateOUPropagator (γ • (1 : Matrix ι ι ℝ)) t) =
      toEuclideanCLM (𝕜 := ℝ) (Real.exp (-γ * t) • (1 : Matrix ι ι ℝ)) from
    (toEuclideanCLM (n := ι) (𝕜 := ℝ)).injective this
  rw [toEuclideanCLM_multivariateOUPropagator, map_smul, map_one, map_smul, map_one, smul_smul,
    show -t * γ = -γ * t by ring, ← Algebra.algebraMap_eq_smul_one,
    ← NormedSpace.algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ, Algebra.algebraMap_eq_smul_one]

/-- Scalar-multiple homogeneous drift specialization $m(t, x_0) = e^{-\gamma t} x_0$ for
$(M, b) = (\gamma I, 0)$. -/
theorem multivariateOUMean_smul_one_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ t : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    multivariateOUMean (γ • (1 : Matrix ι ι ℝ)) 0 t x₀ = Real.exp (-γ * t) • x₀ := by
  rw [multivariateOUMean_apply, ← toEuclideanCLM_multivariateOUPropagator,
    multivariateOUPropagator_smul_one, map_smul, map_one]
  simp

/-- Scalar-multiple drift covariance specialization
$\Sigma_t = \frac{\sigma_0^2}{2\gamma}(1 - e^{-2\gamma t}) I$ for $M = \gamma I$,
$\gamma \ne 0$, and $t \ge 0$. -/
theorem multivariateOUCov_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {γ : ℝ} (hγ : γ ≠ 0) (σ₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    multivariateOUCov (γ • (1 : Matrix ι ι ℝ)) σ₀ t =
      ((σ₀ ^ 2 / (2 * γ)) * (1 - Real.exp (-2 * γ * t))) • (1 : Matrix ι ι ℝ) := by
  ext i j
  rw [multivariateOUCov_apply_of_nonneg _ σ₀ ht i j, Matrix.smul_apply, smul_eq_mul]
  have hgram (s : ℝ) :
      (multivariateOUPropagator (γ • (1 : Matrix ι ι ℝ)) s *
        (multivariateOUPropagator (γ • (1 : Matrix ι ι ℝ)) s)ᵀ) i j =
        if i = j then Real.exp (-2 * γ * s) else 0 := by
    rw [multivariateOUPropagator_smul_one, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, ← Real.exp_add]
    split_ifs <;> simp
    ring
  simp_rw [hgram]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Matrix.one_apply_eq, mul_one]
    have hd (s : ℝ) : HasDerivAt (fun u ↦ -Real.exp (-2 * γ * u) / (2 * γ))
        (Real.exp (-2 * γ * s)) s :=
      ((((hasDerivAt_id s).const_mul (-2 * γ)).exp.neg).div_const (2 * γ)).congr_deriv
        (by dsimp; field_simp [hγ])
    have hint : IntervalIntegrable (fun s ↦ Real.exp (-2 * γ * s)) volume 0 t :=
      (by fun_prop : Continuous fun s ↦ Real.exp (-2 * γ * s)).intervalIntegrable 0 t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s) hint]
    simp only [mul_zero, Real.exp_zero]; ring
  · simp [hij]

/-- One-dimensional specialization of `multivariateOUPropagator` on `Fin 1`. -/
theorem multivariateOUPropagator_fin_one (γ t : ℝ) :
    multivariateOUPropagator (Matrix.of fun (_ _ : Fin 1) ↦ γ) t 0 0 = Real.exp (-γ * t) := by
  rw [matrix_of_fin_one, multivariateOUPropagator_smul_one]; simp

/-- One-dimensional closed-form specialization of `multivariateOUMean` on `Fin 1`. -/
theorem multivariateOUMean_fin_one (γ μ t : ℝ) (x₀ : EuclideanSpace ℝ (Fin 1)) :
    multivariateOUMean (Matrix.of fun (_ _ : Fin 1) ↦ γ)
        (EuclideanSpace.single 0 (γ * μ)) t x₀ 0 = μ + Real.exp (-γ * t) * (x₀ 0 - μ) := by
  have hexp (s : ℝ) :
      NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) (Matrix.of fun (_ _ : Fin 1) ↦ γ)) =
        Real.exp (-γ * s) • 1 := by
    rw [← toEuclideanCLM_multivariateOUPropagator, matrix_of_fin_one,
      multivariateOUPropagator_smul_one, map_smul, map_one]
  rw [multivariateOUMean_apply]; simp_rw [hexp]
  have hcont : Continuous fun s : ℝ ↦
      (Real.exp (-γ * s) • (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)))
        (EuclideanSpace.single 0 (γ * μ)) := by fun_prop
  have heval : (∫ s in (0 : ℝ)..t,
        (Real.exp (-γ * s) • (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)))
          (EuclideanSpace.single 0 (γ * μ))) 0 =
      ∫ s in (0 : ℝ)..t, Real.exp (-γ * s) * (γ * μ) := by
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).intervalIntegral_comp_comm
      (hcont.intervalIntegrable (μ := volume) 0 t)
    dsimp only [EuclideanSpace.coe_proj, Function.eval] at hproj
    rw [← hproj]; simp [ContinuousLinearMap.one_def]
  rw [PiLp.add_apply, heval]
  simp only [smul_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
    PiLp.smul_apply, smul_eq_mul]
  by_cases hγ : γ = 0
  · subst hγ; simp
  · have hd (s : ℝ) : HasDerivAt (fun u ↦ -μ * Real.exp (-γ * u))
        (Real.exp (-γ * s) * (γ * μ)) s :=
      (((hasDerivAt_id s).const_mul (-γ)).exp.const_mul (-μ)).congr_deriv (by dsimp; ring)
    have hint : IntervalIntegrable (fun s ↦ Real.exp (-γ * s) * (γ * μ)) volume 0 t :=
      (by fun_prop : Continuous fun s ↦ Real.exp (-γ * s) * (γ * μ)).intervalIntegrable 0 t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s) hint]
    simp only [mul_zero, Real.exp_zero, mul_one]; ring

/-- One-dimensional closed-form specialization of `multivariateOUCov` on `Fin 1`. -/
theorem multivariateOUCov_fin_one {γ : ℝ} (hγ : γ ≠ 0) (σ₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    multivariateOUCov (Matrix.of fun (_ _ : Fin 1) ↦ γ) σ₀ t 0 0 =
      (σ₀ ^ 2 / (2 * γ)) * (1 - Real.exp (-2 * γ * t)) := by
  rw [matrix_of_fin_one, multivariateOUCov_smul_one hγ σ₀ ht]; simp

/-- Strictly positive scalar covariance at $(\gamma, \sigma_0, t) = (1, 1, 1)$ on `Fin 1`. -/
theorem multivariateOUCov_fin_one_pos :
    0 < multivariateOUCov (Matrix.of fun (_ _ : Fin 1) ↦ (1 : ℝ)) 1 1 0 0 := by
  rw [multivariateOUCov_fin_one one_ne_zero 1 zero_le_one]
  have hpos : 0 < 1 - Real.exp (-2 * (1 : ℝ) * 1) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  positivity

/-- Positive definiteness of `multivariateOUCov` for a coupled `Fin 2` drift. -/
theorem posDef_multivariateOUCov_coupled_fin_two :
    (multivariateOUCov (Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else -1) 1 1).PosDef :=
  posDef_multivariateOUCov_of_pos _ one_ne_zero zero_lt_one

/-- Degeneracy contrast on `Fin 2`: when $\sigma_0 = 0$, `multivariateOUCov` is not `PosDef`. -/
theorem not_posDef_multivariateOUCov_zero_vol_fin_two :
    ¬ (multivariateOUCov
      (Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else -1) 0 1).PosDef := by
  rw [multivariateOUCov_zero_vol]; intro h0
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp h0).2
    (x := fun _ : Fin 2 ↦ (1 : ℝ)) (fun h ↦ one_ne_zero (congrFun h 0))
  simp at hpos
end ScalarAndCoupledSpecialization
end ProbabilityTheory
