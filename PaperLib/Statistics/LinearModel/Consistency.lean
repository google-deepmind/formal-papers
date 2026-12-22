module

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.StrongLaw

import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Instances.Matrix

/-!
# Consistency of Multivariate and Clustered Ordinary Least Squares Estimators

Asymptotic consistency (almost surely and in probability) of pooled and cluster-sampled ordinary
least squares (OLS) estimators as the number of clusters $N \to \infty$, together with the
stacked-design algebraic equivalence and consistency of identifiable linear functionals under
rank-deficient linear reparameterizations.

## Main declarations

- `ProbabilityTheory.sampleGramMatrix`, `ProbabilityTheory.sampleMomentVec`,
  `ProbabilityTheory.pooledOlsEstimate`: cluster-averaged empirical Gram matrix
  $N^{-1} \sum_{s=0}^{N-1} X_s^{\mathsf{T}} X_s$, empirical cross-moment vector
  $N^{-1} \sum_{s=0}^{N-1} X_s^{\mathsf{T}} y_s$, and pooled OLS estimator, with `_def`, `_apply`,
  `sampleGramMatrix_isSymm`, and `sampleGramMatrix_posSemidef` APIs.
- `ProbabilityTheory.stackedDesignMatrix`, `ProbabilityTheory.stackedResponseVec`,
  `ProbabilityTheory.gramMatrix_stackedDesignMatrix`,
  `ProbabilityTheory.transpose_mulVec_stackedDesignMatrix`,
  `ProbabilityTheory.multipleOlsEstimate_stackedDesignMatrix_eq_pooledOlsEstimate`: stacked-design
  bridge identifying `multipleOlsEstimate` on the stacked `(Fin N × ι) × κ` design with
  `pooledOlsEstimate` for all `0 < N`.
- `ProbabilityTheory.tendsto_matrix_inv_of_isUnit`,
  `ProbabilityTheory.pooledOlsEstimate_eq_add_error`,
  `ProbabilityTheory.tendsto_pooledOlsEstimate_of_tendsto`: entrywise continuity of matrix
  inversion at invertible limits, finite-sample linear-noise error decomposition, and deterministic
  OLS consistency.
- `ProbabilityTheory.aestronglyMeasurable_pooledOlsEstimate`,
  `ProbabilityTheory.tendsto_ae_pooledOlsEstimate`,
  `ProbabilityTheory.tendstoInMeasure_pooledOlsEstimate_of_aestronglyMeasurable`,
  `ProbabilityTheory.tendstoInMeasure_pooledOlsEstimate`: Etemadi strong-law almost-sure and
  in-probability consistency of `pooledOlsEstimate` under pairwise independent identically
  distributed cluster second moments with nonsingular limit and orthogonal disturbances.
- `ProbabilityTheory.mulVec_eq_multipleOlsEstimate_of_mul_rightInv`,
  `ProbabilityTheory.tendsto_ae_linear_functional_of_reparam`,
  `ProbabilityTheory.tendstoInMeasure_linear_functional_of_reparam`: almost-sure and
  in-probability consistency of every identifiable linear functional
  $(R^{\mathsf{T}} w) \cdot \hat{\theta}$ for arbitrary normal-equation solutions under a
  surjective linear reparameterization $X = Z R$.
- `ProbabilityTheory.pooledOls_bernoulli_consistency_witness`: concrete `[Nontrivial]` infinite
  product Bernoulli cluster witness with diagonal positive-definite population Gram matrix.

## References

* Cyrille Yetuyetu Kesiku, Begonya Garcia-Zapirain, *How Quantum Circuits Actually Learn: A
  Causal Identification of Genuine Quantum Contributions*, arXiv:2603.16321 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped Matrix Topology ProbabilityTheory ENNReal

namespace ProbabilityTheory

private lemma tendsto_finsetSum {α β M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset β) {f : β → α → M} {l : Filter α} {a : β → M}
    (hf : ∀ b ∈ s, Tendsto (f b) l (𝓝 (a b))) :
    Tendsto (fun x ↦ ∑ b ∈ s, f b x) l (𝓝 (∑ b ∈ s, a b)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

/-! ### Sample Gram Matrix, Sample Moment Vector, and Pooled OLS Estimator -/

section SampleMomentDefs

variable {ι κ : Type*} [Fintype ι]

/-- Empirical cluster-averaged Gram matrix
$\hat{Q}_N(X) = N^{-1} \sum_{s=0}^{N-1} X_s^{\mathsf{T}} X_s \in \mathbb{R}^{\kappa \times \kappa}$
for a sequence of cluster design matrices `X : ℕ → Matrix ι κ ℝ`. -/
noncomputable def sampleGramMatrix (X : ℕ → Matrix ι κ ℝ) (N : ℕ) : Matrix κ κ ℝ :=
  (N : ℝ)⁻¹ • ∑ s ∈ Finset.range N, gramMatrix (X s)

lemma sampleGramMatrix_def (X : ℕ → Matrix ι κ ℝ) (N : ℕ) :
    sampleGramMatrix X N = (N : ℝ)⁻¹ • ∑ s ∈ Finset.range N, gramMatrix (X s) := rfl

@[simp, grind =]
lemma sampleGramMatrix_apply (X : ℕ → Matrix ι κ ℝ) (N : ℕ) (j k : κ) :
    sampleGramMatrix X N j k = (N : ℝ)⁻¹ * ∑ s ∈ Finset.range N, gramMatrix (X s) j k := by
  simp only [sampleGramMatrix_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]

/-- The empirical cluster-averaged Gram matrix `sampleGramMatrix X N` is symmetric. -/
lemma sampleGramMatrix_isSymm (X : ℕ → Matrix ι κ ℝ) (N : ℕ) :
    (sampleGramMatrix X N).IsSymm := by
  rw [Matrix.IsSymm, sampleGramMatrix_def, Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1
  exact Finset.sum_congr rfl fun s _ ↦ gramMatrix_isSymm (X s)

/-- The empirical cluster-averaged Gram matrix `sampleGramMatrix X N` is positive semidefinite. -/
theorem sampleGramMatrix_posSemidef [Finite κ] (X : ℕ → Matrix ι κ ℝ) (N : ℕ) :
    (sampleGramMatrix X N).PosSemidef := by
  rw [sampleGramMatrix_def]
  refine Matrix.PosSemidef.smul ?_ (inv_nonneg.mpr (Nat.cast_nonneg N))
  exact Matrix.posSemidef_sum (Finset.range N) fun s _ ↦ gramMatrix_posSemidef (X s)

/-- Empirical cluster-averaged cross-moment vector
$\hat{m}_N(X, y) = N^{-1} \sum_{s=0}^{N-1} X_s^{\mathsf{T}} y_s \in \mathbb{R}^\kappa$. -/
noncomputable def sampleMomentVec (X : ℕ → Matrix ι κ ℝ) (y : ℕ → ι → ℝ) (N : ℕ) : κ → ℝ :=
  (N : ℝ)⁻¹ • ∑ s ∈ Finset.range N, (X s)ᵀ *ᵥ (y s)

lemma sampleMomentVec_def (X : ℕ → Matrix ι κ ℝ) (y : ℕ → ι → ℝ) (N : ℕ) :
    sampleMomentVec X y N = (N : ℝ)⁻¹ • ∑ s ∈ Finset.range N, (X s)ᵀ *ᵥ (y s) := rfl

@[simp, grind =]
lemma sampleMomentVec_apply (X : ℕ → Matrix ι κ ℝ) (y : ℕ → ι → ℝ) (N : ℕ) (j : κ) :
    sampleMomentVec X y N j = (N : ℝ)⁻¹ * ∑ s ∈ Finset.range N, ((X s)ᵀ *ᵥ (y s)) j := by
  simp only [sampleMomentVec_def, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]

end SampleMomentDefs

section PooledEstimatorDefs

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Pooled multivariate OLS estimator across `N` clusters:
$\hat{\theta}_N(X, y) = \hat{Q}_N(X)^{-1} \hat{m}_N(X, y)$. -/
noncomputable def pooledOlsEstimate (X : ℕ → Matrix ι κ ℝ) (y : ℕ → ι → ℝ) (N : ℕ) : κ → ℝ :=
  (sampleGramMatrix X N)⁻¹ *ᵥ sampleMomentVec X y N

lemma pooledOlsEstimate_def (X : ℕ → Matrix ι κ ℝ) (y : ℕ → ι → ℝ) (N : ℕ) :
    pooledOlsEstimate X y N = (sampleGramMatrix X N)⁻¹ *ᵥ sampleMomentVec X y N := rfl

@[simp, grind =]
lemma pooledOlsEstimate_apply (X : ℕ → Matrix ι κ ℝ) (y : ℕ → ι → ℝ) (N : ℕ) (j : κ) :
    pooledOlsEstimate X y N j = ((sampleGramMatrix X N)⁻¹ *ᵥ sampleMomentVec X y N) j := rfl

end PooledEstimatorDefs

/-! ### Stacked-Design Bridge -/

section StackedDesignBridge

variable {ι κ : Type*}

/-- Stacked cluster design matrix of dimension `(Fin N × ι) × κ` formed by stacking the first `N`
cluster design matrices `X 0, ..., X (N - 1)`. -/
def stackedDesignMatrix (X : ℕ → Matrix ι κ ℝ) (N : ℕ) : Matrix (Fin N × ι) κ ℝ :=
  Matrix.of fun p j ↦ X p.1 p.2 j

lemma stackedDesignMatrix_def (X : ℕ → Matrix ι κ ℝ) (N : ℕ) :
    stackedDesignMatrix X N = Matrix.of fun p j ↦ X p.1 p.2 j := rfl

@[simp, grind =]
lemma stackedDesignMatrix_apply (X : ℕ → Matrix ι κ ℝ) (N : ℕ) (p : Fin N × ι) (j : κ) :
    stackedDesignMatrix X N p j = X p.1 p.2 j := rfl

/-- Stacked cluster response vector on `Fin N × ι` formed from `y 0, ..., y (N - 1)`. -/
def stackedResponseVec (y : ℕ → ι → ℝ) (N : ℕ) : (Fin N × ι) → ℝ :=
  fun p ↦ y p.1 p.2

lemma stackedResponseVec_def (y : ℕ → ι → ℝ) (N : ℕ) :
    stackedResponseVec y N = fun p ↦ y p.1 p.2 := rfl

@[simp, grind =]
lemma stackedResponseVec_apply (y : ℕ → ι → ℝ) (N : ℕ) (p : Fin N × ι) :
    stackedResponseVec y N p = y p.1 p.2 := rfl

private lemma stackedDesignMatrix_mul {κ₀ : Type*} [Fintype κ₀]
    (Z : ℕ → Matrix ι κ₀ ℝ) (R : Matrix κ₀ κ ℝ) (N : ℕ) :
    stackedDesignMatrix (fun s ↦ Z s * R) N = stackedDesignMatrix Z N * R := by
  ext p j
  simp [Matrix.mul_apply]

/-- For `0 < N`, the Gram matrix of `stackedDesignMatrix X N` equals `N • sampleGramMatrix X N`. -/
theorem gramMatrix_stackedDesignMatrix [Fintype ι] (X : ℕ → Matrix ι κ ℝ)
    {N : ℕ} (hN : 0 < N) :
    gramMatrix (stackedDesignMatrix X N) = (N : ℝ) • sampleGramMatrix X N := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  ext j k
  rw [gramMatrix_apply, Fintype.sum_prod_type]
  simp only [stackedDesignMatrix_apply, Matrix.smul_apply, sampleGramMatrix_apply, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul]
  rw [Fin.sum_univ_eq_sum_range (fun s ↦ ∑ i : ι, X s i j * X s i k) N]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [gramMatrix_apply]

/-- For `0 < N`, the cross-moment vector `(stackedDesignMatrix X N)ᵀ *ᵥ stackedResponseVec y N`
equals `N • sampleMomentVec X y N`. -/
theorem transpose_mulVec_stackedDesignMatrix [Fintype ι] (X : ℕ → Matrix ι κ ℝ)
    (y : ℕ → ι → ℝ) {N : ℕ} (hN : 0 < N) :
    (stackedDesignMatrix X N)ᵀ *ᵥ stackedResponseVec y N = (N : ℝ) • sampleMomentVec X y N := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  ext j
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [Matrix.transpose_apply, stackedDesignMatrix_apply, stackedResponseVec_apply,
    Pi.smul_apply, sampleMomentVec_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul]
  rw [Fin.sum_univ_eq_sum_range (fun s ↦ ∑ i : ι, X s i j * y s i) N]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp [Matrix.mulVec, dotProduct]

private lemma matrix_smul_inv [Fintype κ] [DecidableEq κ] (c : ℝ) (A : Matrix κ κ ℝ) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hc : c = 0
  · subst hc
    simp
  · by_cases hA : IsUnit A.det
    · change ((Units.mk0 c hc : ℝˣ) • A)⁻¹ = (Units.mk0 c hc)⁻¹ • A⁻¹
      exact Matrix.inv_smul' A (Units.mk0 c hc) hA
    · have hcA : ¬ IsUnit (c • A).det := by
        rw [Matrix.det_smul]
        intro hmul
        exact hA (IsUnit.mul_iff.mp hmul).2
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hA, Matrix.nonsing_inv_apply_not_isUnit _ hcA,
        smul_zero]

/-- For `0 < N`, the multivariate OLS estimator on the stacked cluster design coincides with
`pooledOlsEstimate X y N`. -/
theorem multipleOlsEstimate_stackedDesignMatrix_eq_pooledOlsEstimate
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : ℕ → Matrix ι κ ℝ) (y : ℕ → ι → ℝ) {N : ℕ} (hN : 0 < N) :
    multipleOlsEstimate (stackedDesignMatrix X N) (stackedResponseVec y N) =
      pooledOlsEstimate X y N := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [multipleOlsEstimate_def, gramMatrix_stackedDesignMatrix X hN,
    transpose_mulVec_stackedDesignMatrix X y hN, matrix_smul_inv, Matrix.smul_mulVec,
    Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hN_ne, one_smul, pooledOlsEstimate_def]

end StackedDesignBridge

/-! ### Matrix Inversion Continuity and Pooled OLS Linear-Noise Decomposition -/

section MatrixInversionAndDecomposition

variable {ι κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Entrywise convergence of square matrices `A n` to a nonsingular matrix `Q` (`IsUnit Q.det`)
implies entrywise convergence of `(A n)⁻¹` to `Q⁻¹`. -/
theorem tendsto_matrix_inv_of_isUnit {A : ℕ → Matrix κ κ ℝ} {Q : Matrix κ κ ℝ}
    (hA : ∀ j k, Tendsto (fun n ↦ A n j k) atTop (𝓝 (Q j k)))
    (hQ : IsUnit Q.det) :
    ∀ j k, Tendsto (fun n ↦ (A n)⁻¹ j k) atTop (𝓝 (Q⁻¹ j k)) := by
  have hA_mat : Tendsto A atTop (𝓝 Q) :=
    tendsto_pi_nhds.2 fun j ↦ tendsto_pi_nhds.2 (hA j)
  have h_ring_inv : ContinuousAt Ring.inverse Q.det := by
    have h_eq : (Ring.inverse : ℝ → ℝ) = Inv.inv := Ring.inverse_eq_inv'
    rw [h_eq]
    exact continuousAt_inv₀ hQ.ne_zero
  have h_inv_mat : Tendsto (fun n ↦ (A n)⁻¹) atTop (𝓝 Q⁻¹) :=
    (continuousAt_matrix_inv Q h_ring_inv).tendsto.comp hA_mat
  intro j k
  exact (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h_inv_mat j) k)

/-- Linear-noise decomposition for `pooledOlsEstimate`: when `y s = X s *ᵥ θ₀ + u s` for all `s`
and `IsUnit (sampleGramMatrix X N).det`, the estimation error equals
`(sampleGramMatrix X N)⁻¹ *ᵥ ((N : ℝ)⁻¹ • ∑ s ∈ Finset.range N, (X s)ᵀ *ᵥ (u s))`. -/
theorem pooledOlsEstimate_eq_add_error [Fintype ι]
    {X : ℕ → Matrix ι κ ℝ} {y u : ℕ → ι → ℝ} {θ₀ : κ → ℝ} {N : ℕ}
    (hy : ∀ s, y s = X s *ᵥ θ₀ + u s)
    (hG : IsUnit (sampleGramMatrix X N).det) :
    pooledOlsEstimate X y N =
      θ₀ + (sampleGramMatrix X N)⁻¹ *ᵥ ((N : ℝ)⁻¹ • ∑ s ∈ Finset.range N, (X s)ᵀ *ᵥ (u s)) := by
  have hmom : sampleMomentVec X y N = sampleGramMatrix X N *ᵥ θ₀ + sampleMomentVec X u N := by
    rw [sampleMomentVec_def, sampleGramMatrix_def, sampleMomentVec_def, Matrix.smul_mulVec,
      ← smul_add]
    congr 1
    have hterm : ∀ s ∈ Finset.range N,
        (X s)ᵀ *ᵥ y s = gramMatrix (X s) *ᵥ θ₀ + (X s)ᵀ *ᵥ u s := fun s _ ↦ by
      rw [hy s, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← gramMatrix_def]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Matrix.sum_mulVec]
  rw [pooledOlsEstimate_def, hmom, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hG, Matrix.one_mulVec, sampleMomentVec_def]

/-- Deterministic consistency of `pooledOlsEstimate`: if `sampleGramMatrix X N` converges
entrywise to `Q` with `IsUnit Q.det` and `sampleMomentVec X u N` converges entrywise to `0`,
then `pooledOlsEstimate X y N` converges entrywise to `θ₀`. -/
theorem tendsto_pooledOlsEstimate_of_tendsto [Fintype ι]
    {X : ℕ → Matrix ι κ ℝ} {y u : ℕ → ι → ℝ} {θ₀ : κ → ℝ} {Q : Matrix κ κ ℝ}
    (hy : ∀ s, y s = X s *ᵥ θ₀ + u s)
    (hG : ∀ j k, Tendsto (fun N ↦ sampleGramMatrix X N j k) atTop (𝓝 (Q j k)))
    (hQ : IsUnit Q.det)
    (hXu : ∀ j, Tendsto (fun N ↦ sampleMomentVec X u N j) atTop (𝓝 0)) :
    ∀ j, Tendsto (fun N ↦ pooledOlsEstimate X y N j) atTop (𝓝 (θ₀ j)) := by
  have hG_mat : Tendsto (fun N ↦ sampleGramMatrix X N) atTop (𝓝 Q) :=
    tendsto_pi_nhds.2 fun j ↦ tendsto_pi_nhds.2 (hG j)
  have h_det : Tendsto (fun N ↦ (sampleGramMatrix X N).det) atTop (𝓝 Q.det) :=
    (continuous_id.matrix_det.continuousAt).tendsto.comp hG_mat
  have h_ev_unit : ∀ᶠ N in atTop, IsUnit (sampleGramMatrix X N).det := by
    filter_upwards [h_det.eventually_ne hQ.ne_zero] with N hne
    exact isUnit_iff_ne_zero.mpr hne
  have h_inv := tendsto_matrix_inv_of_isUnit hG hQ
  intro j
  have h_err : Tendsto (fun N ↦
      ((sampleGramMatrix X N)⁻¹ *ᵥ sampleMomentVec X u N) j) atTop (𝓝 0) := by
    have hsum : Tendsto (fun N ↦
        ∑ k : κ, (sampleGramMatrix X N)⁻¹ j k * sampleMomentVec X u N k) atTop
        (𝓝 (∑ _k : κ, Q⁻¹ j _k * (0 : ℝ))) :=
      tendsto_finsetSum Finset.univ fun k _ ↦ (h_inv j k).mul (hXu k)
    simpa [Matrix.mulVec, dotProduct] using hsum
  have h_add : Tendsto (fun N ↦
      θ₀ j + ((sampleGramMatrix X N)⁻¹ *ᵥ sampleMomentVec X u N) j) atTop (𝓝 (θ₀ j)) := by
    simpa using tendsto_const_nhds.add h_err
  refine h_add.congr' ?_
  filter_upwards [h_ev_unit] with N hunit
  have heq := pooledOlsEstimate_eq_add_error hy hunit
  rw [← sampleMomentVec_def] at heq
  exact (congrFun heq j).symm

end MatrixInversionAndDecomposition

/-! ### Almost Sure and In-Probability Consistency of Pooled OLS -/

section ProbabilisticConsistency

private lemma aemeasurable_finsetSum {Ω β : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (s : Finset β) (f : β → Ω → ℝ) (hf : ∀ b ∈ s, AEMeasurable (f b) P) :
    AEMeasurable (fun ω ↦ ∑ b ∈ s, f b ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

private lemma aestronglyMeasurable_finsetSum {Ω β : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (s : Finset β) (f : β → Ω → ℝ) (hf : ∀ b ∈ s, AEStronglyMeasurable (f b) P) :
    AEStronglyMeasurable (fun ω ↦ ∑ b ∈ s, f b ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aestronglyMeasurable_const
  | @insert b s hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

private lemma aemeasurable_finsetProd {Ω β : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (s : Finset β) (f : β → Ω → ℝ) (hf : ∀ b ∈ s, AEMeasurable (f b) P) :
    AEMeasurable (fun ω ↦ ∏ b ∈ s, f b ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    simp_rw [Finset.prod_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).mul
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

private lemma aemeasurable_det_of_entries
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Ω → Matrix κ κ ℝ) (hA : ∀ j k, AEMeasurable (fun ω ↦ A ω j k) P) :
    AEMeasurable (fun ω ↦ (A ω).det) P := by
  have h_eq : (fun ω ↦ (A ω).det) =
      fun ω ↦ ∑ σ : Equiv.Perm κ, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k : κ, A ω (σ k) k := by
    ext ω
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul]
  rw [h_eq]
  refine aemeasurable_finsetSum Finset.univ _ fun σ _ ↦ ?_
  exact (aemeasurable_finsetProd Finset.univ _ fun k _ ↦ hA (σ k) k).const_mul _

private lemma aemeasurable_sampleGramMatrix_entry
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ι κ : Type*} [Fintype ι]
    (X : ℕ → Ω → Matrix ι κ ℝ) (hX : ∀ s i j, AEMeasurable (fun ω ↦ X s ω i j) P)
    (N : ℕ) (j k : κ) :
    AEMeasurable (fun ω ↦ sampleGramMatrix (X · ω) N j k) P := by
  simp_rw [sampleGramMatrix_apply, gramMatrix_apply]
  refine (aemeasurable_finsetSum (Finset.range N) _ fun s _ ↦ ?_).const_mul _
  exact aemeasurable_finsetSum Finset.univ _ fun i _ ↦ (hX s i j).mul (hX s i k)

private lemma aemeasurable_sampleMomentVec_entry
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ι κ : Type*} [Fintype ι]
    (X : ℕ → Ω → Matrix ι κ ℝ) (y : ℕ → Ω → ι → ℝ)
    (hX : ∀ s i j, AEMeasurable (fun ω ↦ X s ω i j) P)
    (hy : ∀ s i, AEMeasurable (fun ω ↦ y s ω i) P)
    (N : ℕ) (j : κ) :
    AEMeasurable (fun ω ↦ sampleMomentVec (X · ω) (y · ω) N j) P := by
  simp_rw [sampleMomentVec_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  refine (aemeasurable_finsetSum (Finset.range N) _ fun s _ ↦ ?_).const_mul _
  exact aemeasurable_finsetSum Finset.univ _ fun i _ ↦ (hX s i j).mul (hy s i)

/-- Entrywise `AEMeasurable` entries of `X` and `y` guarantee `AEStronglyMeasurable` coordinates
of `pooledOlsEstimate (X · ω) (y · ω) N`. -/
theorem aestronglyMeasurable_pooledOlsEstimate
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : ℕ → Ω → Matrix ι κ ℝ) (y : ℕ → Ω → ι → ℝ)
    (hX : ∀ s i j, AEMeasurable (fun ω ↦ X s ω i j) P)
    (hy : ∀ s i, AEMeasurable (fun ω ↦ y s ω i) P) (N : ℕ) (j : κ) :
    AEStronglyMeasurable (fun ω ↦ pooledOlsEstimate (X · ω) (y · ω) N j) P := by
  have hG : ∀ a b, AEMeasurable (fun ω ↦ sampleGramMatrix (X · ω) N a b) P :=
    aemeasurable_sampleGramMatrix_entry X hX N
  have hdet : AEMeasurable (fun ω ↦ (sampleGramMatrix (X · ω) N).det) P :=
    aemeasurable_det_of_entries (fun ω ↦ sampleGramMatrix (X · ω) N) hG
  have hdet_inv : AEMeasurable (fun ω ↦ Ring.inverse (sampleGramMatrix (X · ω) N).det) P := by
    have h_eq : (Ring.inverse : ℝ → ℝ) = Inv.inv := Ring.inverse_eq_inv'
    simp_rw [h_eq]
    exact measurable_inv.comp_aemeasurable hdet
  have hadj : ∀ a b, AEMeasurable (fun ω ↦ (sampleGramMatrix (X · ω) N).adjugate a b) P := by
    intro a b
    have hadj_eq : (fun ω ↦ (sampleGramMatrix (X · ω) N).adjugate a b) =
        fun ω ↦ ((sampleGramMatrix (X · ω) N).updateRow b (Pi.single a 1)).det := by
      ext ω
      exact Matrix.adjugate_apply (sampleGramMatrix (X · ω) N) a b
    rw [hadj_eq]
    refine aemeasurable_det_of_entries _ fun r c ↦ ?_
    by_cases hr : r = b
    · subst hr
      simp only [Matrix.updateRow_self]
      exact aemeasurable_const
    · simp only [Matrix.updateRow_ne hr]
      exact hG r c
  have hinv : ∀ a b, AEMeasurable (fun ω ↦ (sampleGramMatrix (X · ω) N)⁻¹ a b) P := by
    intro a b
    have hinv_eq : (fun ω ↦ (sampleGramMatrix (X · ω) N)⁻¹ a b) =
        fun ω ↦ Ring.inverse (sampleGramMatrix (X · ω) N).det *
          (sampleGramMatrix (X · ω) N).adjugate a b := by
      ext ω
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]
    rw [hinv_eq]
    exact hdet_inv.mul (hadj a b)
  have hmom := aemeasurable_sampleMomentVec_entry X y hX hy N
  have hest : (fun ω ↦ pooledOlsEstimate (X · ω) (y · ω) N j) =
      fun ω ↦ ∑ k : κ, (sampleGramMatrix (X · ω) N)⁻¹ j k *
        sampleMomentVec (X · ω) (y · ω) N k := by
    ext ω
    simp [pooledOlsEstimate_apply, Matrix.mulVec, dotProduct]
  rw [hest]
  exact (aemeasurable_finsetSum Finset.univ _ fun k _ ↦
    (hinv j k).mul (hmom k)).aestronglyMeasurable

/-- **Strong Consistency of Pooled OLS**: on a probability space `(Ω, mΩ, P)`, if the cluster
second-moment entries `gramMatrix (X s ω) j k` are pairwise independent, identically distributed,
and integrable with invertible population second-moment matrix `Q`, and the cross-moments
`((X s ω)ᵀ *ᵥ u s ω) j` are pairwise independent, identically distributed, integrable, and mean
zero, then `pooledOlsEstimate (X · ω) (y · ω) N` converges almost surely to `θ₀`. -/
theorem tendsto_ae_pooledOlsEstimate
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : ℕ → Ω → Matrix ι κ ℝ) (u : ℕ → Ω → ι → ℝ) (θ₀ : κ → ℝ)
    (y : ℕ → Ω → ι → ℝ) (hy : ∀ s ω, y s ω = X s ω *ᵥ θ₀ + u s ω)
    (hG_indep : ∀ j k, Pairwise fun a b ↦
      IndepFun (fun ω ↦ gramMatrix (X a ω) j k) (fun ω ↦ gramMatrix (X b ω) j k) P)
    (hG_ident : ∀ j k s,
      IdentDistrib (fun ω ↦ gramMatrix (X s ω) j k) (fun ω ↦ gramMatrix (X 0 ω) j k) P P)
    (hG_int : ∀ j k, Integrable (fun ω ↦ gramMatrix (X 0 ω) j k) P)
    (hQ : IsUnit (Matrix.of fun j k ↦ ∫ ω, gramMatrix (X 0 ω) j k ∂P).det)
    (hXu_indep : ∀ j, Pairwise fun a b ↦
      IndepFun (fun ω ↦ ((X a ω)ᵀ *ᵥ u a ω) j) (fun ω ↦ ((X b ω)ᵀ *ᵥ u b ω) j) P)
    (hXu_ident : ∀ j s,
      IdentDistrib (fun ω ↦ ((X s ω)ᵀ *ᵥ u s ω) j) (fun ω ↦ ((X 0 ω)ᵀ *ᵥ u 0 ω) j) P P)
    (hXu_int : ∀ j, Integrable (fun ω ↦ ((X 0 ω)ᵀ *ᵥ u 0 ω) j) P)
    (hXu_mean : ∀ j, ∫ ω, ((X 0 ω)ᵀ *ᵥ u 0 ω) j ∂P = 0) :
    ∀ᵐ ω ∂P, ∀ j, Tendsto (fun N ↦ pooledOlsEstimate (X · ω) (y · ω) N j) atTop (𝓝 (θ₀ j)) := by
  let Q : Matrix κ κ ℝ := Matrix.of fun j k ↦ ∫ ω, gramMatrix (X 0 ω) j k ∂P
  have h_gram : ∀ᵐ ω ∂P, ∀ j k,
      Tendsto (fun N ↦ sampleGramMatrix (X · ω) N j k) atTop (𝓝 (Q j k)) := by
    rw [ae_all_iff]
    intro j
    rw [ae_all_iff]
    intro k
    have hslln := strong_law_ae_real (fun s ω ↦ gramMatrix (X s ω) j k)
      (hG_int j k) (hG_indep j k) (hG_ident j k)
    filter_upwards [hslln] with ω hω
    simpa [sampleGramMatrix_apply, div_eq_inv_mul, Q] using hω
  have h_mom : ∀ᵐ ω ∂P, ∀ j,
      Tendsto (fun N ↦ sampleMomentVec (X · ω) (u · ω) N j) atTop (𝓝 0) := by
    rw [ae_all_iff]
    intro j
    have hslln := strong_law_ae_real (fun s ω ↦ ((X s ω)ᵀ *ᵥ u s ω) j)
      (hXu_int j) (hXu_indep j) (hXu_ident j)
    rw [hXu_mean j] at hslln
    filter_upwards [hslln] with ω hω
    simpa [sampleMomentVec_apply, div_eq_inv_mul] using hω
  filter_upwards [h_gram, h_mom] with ω hω_gram hω_mom
  exact tendsto_pooledOlsEstimate_of_tendsto (fun s ↦ hy s ω) hω_gram hQ hω_mom

/-- **Weak Consistency of Pooled OLS** (given `AEStronglyMeasurable` coordinates): under the
second-moment and exogeneity hypotheses of `tendsto_ae_pooledOlsEstimate`, every coordinate of
`pooledOlsEstimate` converges in probability (`TendstoInMeasure`) to `θ₀`. -/
theorem tendstoInMeasure_pooledOlsEstimate_of_aestronglyMeasurable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : ℕ → Ω → Matrix ι κ ℝ) (u : ℕ → Ω → ι → ℝ) (θ₀ : κ → ℝ)
    (y : ℕ → Ω → ι → ℝ) (hy : ∀ s ω, y s ω = X s ω *ᵥ θ₀ + u s ω)
    (hG_indep : ∀ j k, Pairwise fun a b ↦
      IndepFun (fun ω ↦ gramMatrix (X a ω) j k) (fun ω ↦ gramMatrix (X b ω) j k) P)
    (hG_ident : ∀ j k s,
      IdentDistrib (fun ω ↦ gramMatrix (X s ω) j k) (fun ω ↦ gramMatrix (X 0 ω) j k) P P)
    (hG_int : ∀ j k, Integrable (fun ω ↦ gramMatrix (X 0 ω) j k) P)
    (hQ : IsUnit (Matrix.of fun j k ↦ ∫ ω, gramMatrix (X 0 ω) j k ∂P).det)
    (hXu_indep : ∀ j, Pairwise fun a b ↦
      IndepFun (fun ω ↦ ((X a ω)ᵀ *ᵥ u a ω) j) (fun ω ↦ ((X b ω)ᵀ *ᵥ u b ω) j) P)
    (hXu_ident : ∀ j s,
      IdentDistrib (fun ω ↦ ((X s ω)ᵀ *ᵥ u s ω) j) (fun ω ↦ ((X 0 ω)ᵀ *ᵥ u 0 ω) j) P P)
    (hXu_int : ∀ j, Integrable (fun ω ↦ ((X 0 ω)ᵀ *ᵥ u 0 ω) j) P)
    (hXu_mean : ∀ j, ∫ ω, ((X 0 ω)ᵀ *ᵥ u 0 ω) j ∂P = 0)
    (h_meas : ∀ N j, AEStronglyMeasurable (fun ω ↦ pooledOlsEstimate (X · ω) (y · ω) N j) P) :
    ∀ j, TendstoInMeasure P
      (fun N ω ↦ pooledOlsEstimate (X · ω) (y · ω) N j) atTop (fun _ ↦ θ₀ j) := by
  have hae := tendsto_ae_pooledOlsEstimate X u θ₀ y hy hG_indep hG_ident hG_int hQ
    hXu_indep hXu_ident hXu_int hXu_mean
  intro j
  refine tendstoInMeasure_of_tendsto_ae (fun N ↦ h_meas N j) ?_
  filter_upwards [hae] with ω hω
  exact hω j

/-- **Weak Consistency of Pooled OLS**: under entrywise `AEMeasurable` cluster designs `X` and
disturbances `u` satisfying the second-moment and exogeneity conditions, every coordinate of
`pooledOlsEstimate` converges in probability (`TendstoInMeasure`) to `θ₀`. -/
theorem tendstoInMeasure_pooledOlsEstimate
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : ℕ → Ω → Matrix ι κ ℝ) (u : ℕ → Ω → ι → ℝ) (θ₀ : κ → ℝ)
    (y : ℕ → Ω → ι → ℝ) (hy : ∀ s ω, y s ω = X s ω *ᵥ θ₀ + u s ω)
    (hG_indep : ∀ j k, Pairwise fun a b ↦
      IndepFun (fun ω ↦ gramMatrix (X a ω) j k) (fun ω ↦ gramMatrix (X b ω) j k) P)
    (hG_ident : ∀ j k s,
      IdentDistrib (fun ω ↦ gramMatrix (X s ω) j k) (fun ω ↦ gramMatrix (X 0 ω) j k) P P)
    (hG_int : ∀ j k, Integrable (fun ω ↦ gramMatrix (X 0 ω) j k) P)
    (hQ : IsUnit (Matrix.of fun j k ↦ ∫ ω, gramMatrix (X 0 ω) j k ∂P).det)
    (hXu_indep : ∀ j, Pairwise fun a b ↦
      IndepFun (fun ω ↦ ((X a ω)ᵀ *ᵥ u a ω) j) (fun ω ↦ ((X b ω)ᵀ *ᵥ u b ω) j) P)
    (hXu_ident : ∀ j s,
      IdentDistrib (fun ω ↦ ((X s ω)ᵀ *ᵥ u s ω) j) (fun ω ↦ ((X 0 ω)ᵀ *ᵥ u 0 ω) j) P P)
    (hXu_int : ∀ j, Integrable (fun ω ↦ ((X 0 ω)ᵀ *ᵥ u 0 ω) j) P)
    (hXu_mean : ∀ j, ∫ ω, ((X 0 ω)ᵀ *ᵥ u 0 ω) j ∂P = 0)
    (hX_meas : ∀ s i j, AEMeasurable (fun ω ↦ X s ω i j) P)
    (hu_meas : ∀ s i, AEMeasurable (fun ω ↦ u s ω i) P) :
    ∀ j, TendstoInMeasure P
      (fun N ω ↦ pooledOlsEstimate (X · ω) (y · ω) N j) atTop (fun _ ↦ θ₀ j) := by
  have hy_meas : ∀ s i, AEMeasurable (fun ω ↦ y s ω i) P := by
    intro s i
    have hy_eq : (fun ω ↦ y s ω i) =
        fun ω ↦ (∑ k : κ, X s ω i k * θ₀ k) + u s ω i := by
      ext ω
      simp [hy s ω, Matrix.mulVec, dotProduct]
    rw [hy_eq]
    exact (aemeasurable_finsetSum Finset.univ _ fun k _ ↦
      (hX_meas s i k).mul_const _).add (hu_meas s i)
  exact tendstoInMeasure_pooledOlsEstimate_of_aestronglyMeasurable X u θ₀ y hy
    hG_indep hG_ident hG_int hQ hXu_indep hXu_ident hXu_int hXu_mean
    (aestronglyMeasurable_pooledOlsEstimate X y hX_meas hy_meas)

end ProbabilisticConsistency

/-! ### Rank-Deficient Reparameterization Consistency -/

section ReparameterizationConsistency

/-- Algebraic reduction of normal equations under right-invertible reparameterization: if
`R * R_right = 1`, `IsUnit (gramMatrix Z).det`, and `θ_hat` satisfies the normal equations for
`Z * R`, then `R *ᵥ θ_hat = multipleOlsEstimate Z y`. -/
theorem mulVec_eq_multipleOlsEstimate_of_mul_rightInv
    {ι κ₀ κ : Type*} [Fintype ι] [Fintype κ₀] [Fintype κ] [DecidableEq κ₀]
    {Z : Matrix ι κ₀ ℝ} {R : Matrix κ₀ κ ℝ} {R_right : Matrix κ κ₀ ℝ}
    (hR : R * R_right = 1) (hZ : IsUnit (gramMatrix Z).det)
    {y : ι → ℝ} {θ_hat : κ → ℝ}
    (h_norm : gramMatrix (Z * R) *ᵥ θ_hat = (Z * R)ᵀ *ᵥ y) :
    R *ᵥ θ_hat = multipleOlsEstimate Z y := by
  have hR_left : R_rightᵀ * Rᵀ = 1 := by
    rw [← Matrix.transpose_mul, hR, Matrix.transpose_one]
  have h_reduced : Rᵀ *ᵥ (gramMatrix Z *ᵥ (R *ᵥ θ_hat)) = Rᵀ *ᵥ (Zᵀ *ᵥ y) := by
    have hlhs : gramMatrix (Z * R) *ᵥ θ_hat = Rᵀ *ᵥ (gramMatrix Z *ᵥ (R *ᵥ θ_hat)) := by
      rw [gramMatrix_def, Matrix.transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc Zᵀ Z R, ← gramMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hrhs : (Z * R)ᵀ *ᵥ y = Rᵀ *ᵥ (Zᵀ *ᵥ y) := by
      rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
    rw [← hlhs, ← hrhs, h_norm]
  have h_normZ : gramMatrix Z *ᵥ (R *ᵥ θ_hat) = Zᵀ *ᵥ y := by
    calc gramMatrix Z *ᵥ (R *ᵥ θ_hat)
        = (R_rightᵀ * Rᵀ * gramMatrix Z) *ᵥ (R *ᵥ θ_hat) := by
            rw [hR_left, Matrix.one_mul]
      _ = R_rightᵀ *ᵥ (Rᵀ *ᵥ (gramMatrix Z *ᵥ (R *ᵥ θ_hat))) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = R_rightᵀ *ᵥ (Rᵀ *ᵥ (Zᵀ *ᵥ y)) := by
            rw [h_reduced]
      _ = (R_rightᵀ * Rᵀ) *ᵥ (Zᵀ *ᵥ y) := by
            rw [Matrix.mulVec_mulVec]
      _ = Zᵀ *ᵥ y := by
            rw [hR_left, Matrix.one_mulVec]
  rw [← isMinOn_olsObjective_iff_eq_multipleOlsEstimate hZ, isMinOn_olsObjective_iff_normalEq]
  exact h_normZ

private lemma isUnit_det_gramMatrix_stacked_of_sample
    {ι κ₀ : Type*} [Fintype ι] [Fintype κ₀] [DecidableEq κ₀]
    {Z : ℕ → Matrix ι κ₀ ℝ} {N : ℕ} (hN : 0 < N)
    (hG : IsUnit (sampleGramMatrix Z N).det) :
    IsUnit (gramMatrix (stackedDesignMatrix Z N)).det := by
  rw [gramMatrix_stackedDesignMatrix Z hN, Matrix.det_smul]
  exact ((Ne.isUnit (Nat.cast_ne_zero.mpr hN.ne')).pow (Fintype.card κ₀)).mul hG

private lemma dotProduct_transpose_mulVec_eq
    {κ₀ κ : Type*} [Fintype κ₀] [Fintype κ]
    (R : Matrix κ₀ κ ℝ) (w : κ₀ → ℝ) (v : κ → ℝ) :
    (Rᵀ *ᵥ w) ⬝ᵥ v = w ⬝ᵥ (R *ᵥ v) := by
  rw [dotProduct_comm (Rᵀ *ᵥ w) v, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    dotProduct_comm]

/-- **Almost Sure Consistency of Identifiable Linear Functionals under Rank-Deficient
Reparameterization**: suppose `X s ω = Z s ω * R` where `Z` has nonsingular population second
moment `Q₀` and orthogonal disturbances `u`, and `R` has a right inverse `R * R_right = 1`. Then
for any normal-equation solution `θ_hat N ω` on the stacked design `X`, every identifiable linear
functional `(Rᵀ *ᵥ w) ⬝ᵥ θ_hat N ω` converges almost surely to `(Rᵀ *ᵥ w) ⬝ᵥ θ₀`. -/
theorem tendsto_ae_linear_functional_of_reparam
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ι κ₀ κ : Type*} [Fintype ι] [Fintype κ₀] [Fintype κ] [DecidableEq κ₀]
    (Z : ℕ → Ω → Matrix ι κ₀ ℝ) (R : Matrix κ₀ κ ℝ) (R_right : Matrix κ κ₀ ℝ)
    (hR : R * R_right = 1)
    (X : ℕ → Ω → Matrix ι κ ℝ) (hX : ∀ s ω, X s ω = Z s ω * R)
    (u : ℕ → Ω → ι → ℝ) (θ₀ : κ → ℝ)
    (y : ℕ → Ω → ι → ℝ) (hy : ∀ s ω, y s ω = X s ω *ᵥ θ₀ + u s ω)
    (hG_indep : ∀ j k, Pairwise fun a b ↦
      IndepFun (fun ω ↦ gramMatrix (Z a ω) j k) (fun ω ↦ gramMatrix (Z b ω) j k) P)
    (hG_ident : ∀ j k s,
      IdentDistrib (fun ω ↦ gramMatrix (Z s ω) j k) (fun ω ↦ gramMatrix (Z 0 ω) j k) P P)
    (hG_int : ∀ j k, Integrable (fun ω ↦ gramMatrix (Z 0 ω) j k) P)
    (hQ₀ : IsUnit (Matrix.of fun j k ↦ ∫ ω, gramMatrix (Z 0 ω) j k ∂P).det)
    (hZu_indep : ∀ j, Pairwise fun a b ↦
      IndepFun (fun ω ↦ ((Z a ω)ᵀ *ᵥ u a ω) j) (fun ω ↦ ((Z b ω)ᵀ *ᵥ u b ω) j) P)
    (hZu_ident : ∀ j s,
      IdentDistrib (fun ω ↦ ((Z s ω)ᵀ *ᵥ u s ω) j) (fun ω ↦ ((Z 0 ω)ᵀ *ᵥ u 0 ω) j) P P)
    (hZu_int : ∀ j, Integrable (fun ω ↦ ((Z 0 ω)ᵀ *ᵥ u 0 ω) j) P)
    (hZu_mean : ∀ j, ∫ ω, ((Z 0 ω)ᵀ *ᵥ u 0 ω) j ∂P = 0)
    (θ_hat : ℕ → Ω → κ → ℝ)
    (h_norm : ∀ N ω, gramMatrix (stackedDesignMatrix (X · ω) N) *ᵥ θ_hat N ω =
      (stackedDesignMatrix (X · ω) N)ᵀ *ᵥ stackedResponseVec (y · ω) N)
    (w : κ₀ → ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ (Rᵀ *ᵥ w) ⬝ᵥ θ_hat N ω) atTop (𝓝 ((Rᵀ *ᵥ w) ⬝ᵥ θ₀)) := by
  let φ₀ : κ₀ → ℝ := R *ᵥ θ₀
  have hyZ : ∀ s ω, y s ω = Z s ω *ᵥ φ₀ + u s ω := fun s ω ↦ by
    rw [hy s ω, hX s ω, ← Matrix.mulVec_mulVec]
  let Q₀ : Matrix κ₀ κ₀ ℝ := Matrix.of fun j k ↦ ∫ ω, gramMatrix (Z 0 ω) j k ∂P
  have h_gram : ∀ᵐ ω ∂P, ∀ j k,
      Tendsto (fun N ↦ sampleGramMatrix (Z · ω) N j k) atTop (𝓝 (Q₀ j k)) := by
    rw [ae_all_iff]
    intro j
    rw [ae_all_iff]
    intro k
    have hslln := strong_law_ae_real (fun s ω ↦ gramMatrix (Z s ω) j k)
      (hG_int j k) (hG_indep j k) (hG_ident j k)
    filter_upwards [hslln] with ω hω
    simpa [sampleGramMatrix_apply, div_eq_inv_mul, Q₀] using hω
  have h_est := tendsto_ae_pooledOlsEstimate Z u φ₀ y hyZ
    hG_indep hG_ident hG_int hQ₀ hZu_indep hZu_ident hZu_int hZu_mean
  filter_upwards [h_gram, h_est] with ω hω_gram hω_est
  have hG_mat : Tendsto (fun N ↦ sampleGramMatrix (Z · ω) N) atTop (𝓝 Q₀) :=
    tendsto_pi_nhds.2 fun j ↦ tendsto_pi_nhds.2 (hω_gram j)
  have h_det : Tendsto (fun N ↦ (sampleGramMatrix (Z · ω) N).det) atTop (𝓝 Q₀.det) :=
    (continuous_id.matrix_det.continuousAt).tendsto.comp hG_mat
  have h_ev_unit : ∀ᶠ N in atTop, IsUnit (sampleGramMatrix (Z · ω) N).det := by
    filter_upwards [h_det.eventually_ne hQ₀.ne_zero] with N hne
    exact isUnit_iff_ne_zero.mpr hne
  have h_dot_est : Tendsto (fun N ↦ w ⬝ᵥ pooledOlsEstimate (Z · ω) (y · ω) N) atTop
      (𝓝 (w ⬝ᵥ φ₀)) := by
    simp_rw [dotProduct]
    exact tendsto_finsetSum Finset.univ fun k _ ↦ tendsto_const_nhds.mul (hω_est k)
  rw [dotProduct_transpose_mulVec_eq]
  refine h_dot_est.congr' ?_
  filter_upwards [h_ev_unit, eventually_gt_atTop 0] with N hunit hN
  have hX_stack : stackedDesignMatrix (X · ω) N = stackedDesignMatrix (Z · ω) N * R := by
    have hX_fun : (fun s ↦ X s ω) = fun s ↦ Z s ω * R := funext fun s ↦ hX s ω
    rw [hX_fun, stackedDesignMatrix_mul]
  have h_norm' : gramMatrix (stackedDesignMatrix (Z · ω) N * R) *ᵥ θ_hat N ω =
      (stackedDesignMatrix (Z · ω) N * R)ᵀ *ᵥ stackedResponseVec (y · ω) N := by
    simpa only [hX_stack] using h_norm N ω
  have hZ_stack := isUnit_det_gramMatrix_stacked_of_sample hN hunit
  have hRθ := mulVec_eq_multipleOlsEstimate_of_mul_rightInv hR hZ_stack h_norm'
  rw [multipleOlsEstimate_stackedDesignMatrix_eq_pooledOlsEstimate (Z · ω) (y · ω) hN] at hRθ
  rw [dotProduct_transpose_mulVec_eq, hRθ]

/-- **Weak Consistency of Identifiable Linear Functionals under Rank-Deficient
Reparameterization**: under the assumptions of `tendsto_ae_linear_functional_of_reparam` plus
entrywise `AEMeasurable` entries of `Z` and `u`, every identifiable linear functional
`(Rᵀ *ᵥ w) ⬝ᵥ θ_hat N ω` converges in probability (`TendstoInMeasure`) to `(Rᵀ *ᵥ w) ⬝ᵥ θ₀` for
any (not necessarily measurable) normal-equation solution `θ_hat`. -/
theorem tendstoInMeasure_linear_functional_of_reparam
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ι κ₀ κ : Type*} [Fintype ι] [Fintype κ₀] [Fintype κ] [DecidableEq κ₀]
    (Z : ℕ → Ω → Matrix ι κ₀ ℝ) (R : Matrix κ₀ κ ℝ) (R_right : Matrix κ κ₀ ℝ)
    (hR : R * R_right = 1)
    (X : ℕ → Ω → Matrix ι κ ℝ) (hX : ∀ s ω, X s ω = Z s ω * R)
    (u : ℕ → Ω → ι → ℝ) (θ₀ : κ → ℝ)
    (y : ℕ → Ω → ι → ℝ) (hy : ∀ s ω, y s ω = X s ω *ᵥ θ₀ + u s ω)
    (hG_indep : ∀ j k, Pairwise fun a b ↦
      IndepFun (fun ω ↦ gramMatrix (Z a ω) j k) (fun ω ↦ gramMatrix (Z b ω) j k) P)
    (hG_ident : ∀ j k s,
      IdentDistrib (fun ω ↦ gramMatrix (Z s ω) j k) (fun ω ↦ gramMatrix (Z 0 ω) j k) P P)
    (hG_int : ∀ j k, Integrable (fun ω ↦ gramMatrix (Z 0 ω) j k) P)
    (hQ₀ : IsUnit (Matrix.of fun j k ↦ ∫ ω, gramMatrix (Z 0 ω) j k ∂P).det)
    (hZu_indep : ∀ j, Pairwise fun a b ↦
      IndepFun (fun ω ↦ ((Z a ω)ᵀ *ᵥ u a ω) j) (fun ω ↦ ((Z b ω)ᵀ *ᵥ u b ω) j) P)
    (hZu_ident : ∀ j s,
      IdentDistrib (fun ω ↦ ((Z s ω)ᵀ *ᵥ u s ω) j) (fun ω ↦ ((Z 0 ω)ᵀ *ᵥ u 0 ω) j) P P)
    (hZu_int : ∀ j, Integrable (fun ω ↦ ((Z 0 ω)ᵀ *ᵥ u 0 ω) j) P)
    (hZu_mean : ∀ j, ∫ ω, ((Z 0 ω)ᵀ *ᵥ u 0 ω) j ∂P = 0)
    (hZ_meas : ∀ s i j, AEMeasurable (fun ω ↦ Z s ω i j) P)
    (hu_meas : ∀ s i, AEMeasurable (fun ω ↦ u s ω i) P)
    (θ_hat : ℕ → Ω → κ → ℝ)
    (h_norm : ∀ N ω, gramMatrix (stackedDesignMatrix (X · ω) N) *ᵥ θ_hat N ω =
      (stackedDesignMatrix (X · ω) N)ᵀ *ᵥ stackedResponseVec (y · ω) N)
    (w : κ₀ → ℝ) :
    TendstoInMeasure P (fun N ω ↦ (Rᵀ *ᵥ w) ⬝ᵥ θ_hat N ω) atTop
      (fun _ ↦ (Rᵀ *ᵥ w) ⬝ᵥ θ₀) := by
  let φ₀ : κ₀ → ℝ := R *ᵥ θ₀
  have hyZ : ∀ s ω, y s ω = Z s ω *ᵥ φ₀ + u s ω := fun s ω ↦ by
    rw [hy s ω, hX s ω, ← Matrix.mulVec_mulVec]
  let Q₀ : Matrix κ₀ κ₀ ℝ := Matrix.of fun j k ↦ ∫ ω, gramMatrix (Z 0 ω) j k ∂P
  have hy_meas : ∀ s i, AEMeasurable (fun ω ↦ y s ω i) P := by
    intro s i
    have hy_eq : (fun ω ↦ y s ω i) =
        fun ω ↦ (∑ k₀ : κ₀, Z s ω i k₀ * φ₀ k₀) + u s ω i := by
      ext ω
      simp [hyZ s ω, Matrix.mulVec, dotProduct]
    rw [hy_eq]
    exact (aemeasurable_finsetSum Finset.univ _ fun k₀ _ ↦
      (hZ_meas s i k₀).mul_const _).add (hu_meas s i)
  have h_est_ae := tendsto_ae_pooledOlsEstimate Z u φ₀ y hyZ
    hG_indep hG_ident hG_int hQ₀ hZu_indep hZu_ident hZu_int hZu_mean
  have h_dot_inMeas : TendstoInMeasure P
      (fun N ω ↦ w ⬝ᵥ pooledOlsEstimate (Z · ω) (y · ω) N) atTop (fun _ ↦ w ⬝ᵥ φ₀) := by
    refine tendstoInMeasure_of_tendsto_ae (fun N ↦ ?_) ?_
    · simp_rw [dotProduct]
      exact aestronglyMeasurable_finsetSum Finset.univ _ fun k₀ _ ↦
        (aestronglyMeasurable_pooledOlsEstimate Z y hZ_meas hy_meas N k₀).const_mul _
    · filter_upwards [h_est_ae] with ω hω
      simp_rw [dotProduct]
      exact tendsto_finsetSum Finset.univ fun k₀ _ ↦ tendsto_const_nhds.mul (hω k₀)
  let E : ℕ → Set Ω := fun N ↦ {ω | IsUnit (sampleGramMatrix (Z · ω) N).det}
  have h_gram_ae : ∀ᵐ ω ∂P, ∀ j k,
      Tendsto (fun N ↦ sampleGramMatrix (Z · ω) N j k) atTop (𝓝 (Q₀ j k)) := by
    rw [ae_all_iff]
    intro j
    rw [ae_all_iff]
    intro k
    have hslln := strong_law_ae_real (fun s ω ↦ gramMatrix (Z s ω) j k)
      (hG_int j k) (hG_indep j k) (hG_ident j k)
    filter_upwards [hslln] with ω hω
    simpa [sampleGramMatrix_apply, div_eq_inv_mul, Q₀] using hω
  let χ : ℕ → Ω → ℝ := fun N ↦ (E N)ᶜ.indicator (fun _ ↦ (1 : ℝ))
  have hχ_inMeas : TendstoInMeasure P χ atTop (fun _ ↦ (0 : ℝ)) := by
    refine tendstoInMeasure_of_tendsto_ae (fun N ↦ ?_) ?_
    · have hdet_meas : AEMeasurable (fun ω ↦ (sampleGramMatrix (Z · ω) N).det) P :=
        aemeasurable_det_of_entries (fun ω ↦ sampleGramMatrix (Z · ω) N)
          (aemeasurable_sampleGramMatrix_entry Z hZ_meas N)
      have hnull : NullMeasurableSet (E N)ᶜ P := by
        have hset : (E N)ᶜ = (fun ω ↦ (sampleGramMatrix (Z · ω) N).det) ⁻¹' {0} := by
          ext ω
          simp [E, isUnit_iff_ne_zero]
        rw [hset]
        exact hdet_meas.nullMeasurable (measurableSet_singleton (0 : ℝ))
      exact aestronglyMeasurable_const.indicator₀ hnull
    · filter_upwards [h_gram_ae] with ω hω_gram
      have hG_mat : Tendsto (fun N ↦ sampleGramMatrix (Z · ω) N) atTop (𝓝 Q₀) :=
        tendsto_pi_nhds.2 fun j ↦ tendsto_pi_nhds.2 (hω_gram j)
      have h_det : Tendsto (fun N ↦ (sampleGramMatrix (Z · ω) N).det) atTop (𝓝 Q₀.det) :=
        (continuous_id.matrix_det.continuousAt).tendsto.comp hG_mat
      have h_ev : ∀ᶠ N in atTop, χ N ω = 0 := by
        filter_upwards [h_det.eventually_ne hQ₀.ne_zero] with N hne
        have hmem : ω ∈ E N := isUnit_iff_ne_zero.mpr hne
        simp [χ, hmem]
      exact tendsto_const_nhds.congr' (h_ev.mono fun _ h ↦ h.symm)
  have hE_compl_tendsto : Tendsto (fun N ↦ P (E N)ᶜ) atTop (𝓝 0) := by
    have h12 := (tendstoInMeasure_iff_dist.1 hχ_inMeas) (1 / 2) (by norm_num)
    have hset_eq : ∀ N, {ω | (1 / 2 : ℝ) ≤ dist (χ N ω) 0} = (E N)ᶜ := fun N ↦ by
      ext ω
      by_cases hmem : ω ∈ E N <;> simp [χ, hmem]
      norm_num
    simpa only [hset_eq] using h12
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have h_dot_eps : Tendsto
      (fun N ↦ P {ω | ε ≤ dist (w ⬝ᵥ pooledOlsEstimate (Z · ω) (y · ω) N) (w ⬝ᵥ φ₀)})
      atTop (𝓝 0) :=
    (tendstoInMeasure_iff_dist.1 h_dot_inMeas) ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hE_compl_tendsto.add h_dot_eps)
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have h_sub : {ω | ε ≤ dist ((Rᵀ *ᵥ w) ⬝ᵥ θ_hat N ω) ((Rᵀ *ᵥ w) ⬝ᵥ θ₀)} ⊆
      (E N)ᶜ ∪ {ω | ε ≤ dist (w ⬝ᵥ pooledOlsEstimate (Z · ω) (y · ω) N) (w ⬝ᵥ φ₀)} := by
    intro ω hω
    by_cases hmem : ω ∈ E N
    · right
      have hX_stack : stackedDesignMatrix (X · ω) N = stackedDesignMatrix (Z · ω) N * R := by
        have hX_fun : (fun s ↦ X s ω) = fun s ↦ Z s ω * R := funext fun s ↦ hX s ω
        rw [hX_fun, stackedDesignMatrix_mul]
      have h_norm' : gramMatrix (stackedDesignMatrix (Z · ω) N * R) *ᵥ θ_hat N ω =
          (stackedDesignMatrix (Z · ω) N * R)ᵀ *ᵥ stackedResponseVec (y · ω) N := by
        simpa only [hX_stack] using h_norm N ω
      have hZ_stack := isUnit_det_gramMatrix_stacked_of_sample hN hmem
      have hRθ := mulVec_eq_multipleOlsEstimate_of_mul_rightInv hR hZ_stack h_norm'
      rw [multipleOlsEstimate_stackedDesignMatrix_eq_pooledOlsEstimate
        (Z · ω) (y · ω) hN] at hRθ
      simpa [dotProduct_transpose_mulVec_eq, hRθ, φ₀] using hω
    · exact Or.inl hmem
  exact (measure_mono h_sub).trans (measure_union_le _ _)

end ReparameterizationConsistency

/-! ### Nontrivial Bernoulli Product Witness -/

section ConsistencyWitness

private noncomputable def bernoulliClusterMeasure : Measure (Bool × Bool) :=
  (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩).prod
    (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩)

private lemma bernoulliClusterMeasure_def :
    bernoulliClusterMeasure =
      (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩).prod
        (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩) := rfl

private noncomputable def bernoulliClusterSampleMeasure : Measure (ℕ → Bool × Bool) :=
  Measure.infinitePi fun _ ↦ bernoulliClusterMeasure

private lemma bernoulliClusterSampleMeasure_def :
    bernoulliClusterSampleMeasure = Measure.infinitePi fun _ ↦ bernoulliClusterMeasure := rfl

private def bernoulliWitnessDesign (s : ℕ) (ω : ℕ → Bool × Bool) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![if (ω s).1 then (1 : ℝ) else 2, if (ω s).1 then 2 else 1]

private lemma bernoulliWitnessDesign_apply (s : ℕ) (ω : ℕ → Bool × Bool) (i j : Fin 2) :
    bernoulliWitnessDesign s ω i j =
      Matrix.diagonal ![if (ω s).1 then (1 : ℝ) else 2, if (ω s).1 then 2 else 1] i j := rfl

private def bernoulliWitnessDisturbance (s : ℕ) (ω : ℕ → Bool × Bool) : Fin 2 → ℝ :=
  fun _ ↦ if (ω s).2 then 1 else -1

private lemma bernoulliWitnessDisturbance_apply (s : ℕ) (ω : ℕ → Bool × Bool) (i : Fin 2) :
    bernoulliWitnessDisturbance s ω i = if (ω s).2 then 1 else -1 := rfl

private lemma integral_bernoulliClusterMeasure (f : Bool × Bool → ℝ) :
    ∫ z, f z ∂bernoulliClusterMeasure =
      (1 / 4 : ℝ) * (f (true, true) + f (true, false) + f (false, true) + f (false, false)) := by
  have hμ₀ : IsProbabilityMeasure bernoulliClusterMeasure := by
    rw [bernoulliClusterMeasure_def]
    infer_instance
  have hf : Integrable f bernoulliClusterMeasure := Integrable.of_finite
  rw [bernoulliClusterMeasure_def, integral_prod f hf]
  simp only [integral_bernoulliMeasure, smul_eq_mul]
  ring

/-- Concrete `[Nontrivial]` infinite-product Bernoulli cluster witness verifying all hypotheses of
`tendstoInMeasure_pooledOlsEstimate` with diagonal positive-definite population second-moment
matrix `Matrix.diagonal ![5 / 2, 5 / 2]`. -/
theorem pooledOls_bernoulli_consistency_witness (θ₀ : Fin 2 → ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X : ℕ → Ω → Matrix (Fin 2) (Fin 2) ℝ) (u : ℕ → Ω → Fin 2 → ℝ),
      Nontrivial Ω ∧
      IsProbabilityMeasure P ∧
      (Matrix.of fun j k : Fin 2 ↦ ∫ ω, gramMatrix (X 0 ω) j k ∂P) =
        Matrix.diagonal ![(5 / 2 : ℝ), 5 / 2] ∧
      IsUnit (Matrix.diagonal ![(5 / 2 : ℝ), 5 / 2]).det ∧
      (∀ s ω, u s ω ≠ 0) ∧
      ∀ j : Fin 2, TendstoInMeasure P
        (fun N ω ↦ pooledOlsEstimate (X · ω) (fun s ↦ X s ω *ᵥ θ₀ + u s ω) N j)
        atTop (fun _ ↦ θ₀ j) := by
  have hμ₀ : IsProbabilityMeasure bernoulliClusterMeasure := by
    rw [bernoulliClusterMeasure_def]
    infer_instance
  have hP : IsProbabilityMeasure bernoulliClusterSampleMeasure := by
    rw [bernoulliClusterSampleMeasure_def]
    infer_instance
  have h_coord_meas : ∀ s, Measurable (fun ω : ℕ → Bool × Bool ↦ ω s) :=
    fun s ↦ measurable_pi_apply s
  have h_eval : ∀ s,
      bernoulliClusterSampleMeasure.map (fun ω : ℕ → Bool × Bool ↦ ω s) =
        bernoulliClusterMeasure := by
    intro s
    rw [bernoulliClusterSampleMeasure_def]
    exact Measure.infinitePi_map_eval (fun _ ↦ bernoulliClusterMeasure) s
  have hmp : ∀ s, MeasurePreserving (fun ω : ℕ → Bool × Bool ↦ ω s)
      bernoulliClusterSampleMeasure bernoulliClusterMeasure :=
    fun s ↦ ⟨h_coord_meas s, h_eval s⟩
  have h_indep_coord : Pairwise fun a b ↦
      IndepFun (fun ω : ℕ → Bool × Bool ↦ ω a) (fun ω ↦ ω b) bernoulliClusterSampleMeasure := by
    intro a b hab
    rw [bernoulliClusterSampleMeasure_def]
    exact (iIndepFun_infinitePi (P := fun _ : ℕ ↦ bernoulliClusterMeasure)
      (X := fun (_ : ℕ) (z : Bool × Bool) ↦ z) (fun _ ↦ measurable_id)).indepFun hab
  let g : Fin 2 → Fin 2 → Bool × Bool → ℝ := fun j k z ↦
    gramMatrix (Matrix.diagonal ![if z.1 then (1 : ℝ) else 2, if z.1 then 2 else 1]) j k
  let h : Fin 2 → Bool × Bool → ℝ := fun j z ↦
    ((Matrix.diagonal ![if z.1 then (1 : ℝ) else 2, if z.1 then 2 else 1])ᵀ *ᵥ
      (fun _ ↦ if z.2 then (1 : ℝ) else -1)) j
  have hQ_eq : (Matrix.of fun j k : Fin 2 ↦
      ∫ ω, gramMatrix (bernoulliWitnessDesign 0 ω) j k ∂bernoulliClusterSampleMeasure) =
      Matrix.diagonal ![(5 / 2 : ℝ), 5 / 2] := by
    ext j k
    have hmap : ∫ ω, gramMatrix (bernoulliWitnessDesign 0 ω) j k ∂bernoulliClusterSampleMeasure =
        ∫ z : Bool × Bool, g j k z ∂bernoulliClusterMeasure := by
      rw [← (hmp 0).map_eq,
        integral_map (h_coord_meas 0).aemeasurable
          (measurable_of_countable (g j k)).aestronglyMeasurable]
      rfl
    rw [Matrix.of_apply, hmap, integral_bernoulliClusterMeasure]
    fin_cases j <;> fin_cases k <;> simp [g, gramMatrix_apply] <;> norm_num
  have hQ_unit : IsUnit (Matrix.diagonal ![(5 / 2 : ℝ), 5 / 2]).det := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two, isUnit_iff_ne_zero]
    norm_num
  have hu_ne : ∀ s (ω : ℕ → Bool × Bool), bernoulliWitnessDisturbance s ω ≠ 0 := by
    intro s ω h0
    have h00 := congrFun h0 0
    simp only [bernoulliWitnessDisturbance_apply, Pi.zero_apply] at h00
    cases hω : (ω s).2 <;> simp [hω] at h00
  refine ⟨ℕ → Bool × Bool, inferInstance, bernoulliClusterSampleMeasure, bernoulliWitnessDesign,
    bernoulliWitnessDisturbance, inferInstance, hP, hQ_eq, hQ_unit, hu_ne, ?_⟩
  refine tendstoInMeasure_pooledOlsEstimate bernoulliWitnessDesign bernoulliWitnessDisturbance θ₀
    (fun s ω ↦ bernoulliWitnessDesign s ω *ᵥ θ₀ + bernoulliWitnessDisturbance s ω)
    (fun _ _ ↦ rfl) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro j k a b hab
    exact (h_indep_coord hab).comp (measurable_of_countable (g j k))
      (measurable_of_countable (g j k))
  · intro j k s
    have hg : Measurable (g j k) := measurable_of_countable (g j k)
    refine ⟨(hg.comp (h_coord_meas s)).aemeasurable,
      (hg.comp (h_coord_meas 0)).aemeasurable, ?_⟩
    change bernoulliClusterSampleMeasure.map (g j k ∘ fun ω ↦ ω s) =
      bernoulliClusterSampleMeasure.map (g j k ∘ fun ω ↦ ω 0)
    rw [← Measure.map_map hg (h_coord_meas s), ← Measure.map_map hg (h_coord_meas 0),
      h_eval s, h_eval 0]
  · intro j k
    exact (hmp 0).integrable_comp_of_integrable (Integrable.of_finite (f := g j k))
  · rw [hQ_eq]
    exact hQ_unit
  · intro j a b hab
    exact (h_indep_coord hab).comp (measurable_of_countable (h j))
      (measurable_of_countable (h j))
  · intro j s
    have hh : Measurable (h j) := measurable_of_countable (h j)
    refine ⟨(hh.comp (h_coord_meas s)).aemeasurable,
      (hh.comp (h_coord_meas 0)).aemeasurable, ?_⟩
    change bernoulliClusterSampleMeasure.map (h j ∘ fun ω ↦ ω s) =
      bernoulliClusterSampleMeasure.map (h j ∘ fun ω ↦ ω 0)
    rw [← Measure.map_map hh (h_coord_meas s), ← Measure.map_map hh (h_coord_meas 0),
      h_eval s, h_eval 0]
  · intro j
    exact (hmp 0).integrable_comp_of_integrable (Integrable.of_finite (f := h j))
  · intro j
    have hmap : ∫ ω, ((bernoulliWitnessDesign 0 ω)ᵀ *ᵥ
        bernoulliWitnessDisturbance 0 ω) j ∂bernoulliClusterSampleMeasure =
        ∫ z : Bool × Bool, h j z ∂bernoulliClusterMeasure := by
      rw [← (hmp 0).map_eq,
        integral_map (h_coord_meas 0).aemeasurable
          (measurable_of_countable (h j)).aestronglyMeasurable]
      rfl
    rw [hmap, integral_bernoulliClusterMeasure]
    fin_cases j <;> simp [h, Matrix.mulVec, dotProduct]
  · intro s i j
    let f : Bool × Bool → ℝ := fun z ↦
      (Matrix.diagonal ![if z.1 then (1 : ℝ) else 2, if z.1 then 2 else 1] :
        Matrix (Fin 2) (Fin 2) ℝ) i j
    exact ((measurable_of_countable f).comp (h_coord_meas s)).aemeasurable
  · intro s i
    let f : Bool × Bool → ℝ := fun z ↦ if z.2 then (1 : ℝ) else -1
    exact ((measurable_of_countable f).comp (h_coord_meas s)).aemeasurable

end ConsistencyWitness

end ProbabilityTheory
