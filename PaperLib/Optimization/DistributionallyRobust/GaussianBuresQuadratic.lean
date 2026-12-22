module

public import PaperLib.MeasureTheory.OptimalTransport.GaussianBures
public import PaperLib.Optimization.Conic.Duality
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Optimization.Stochastic.MomentChance.MeanCovariance

import PaperLib.Optimization.Conic.SProcedure
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Gelbrich–Bures Covariance Ambiguity Balls, Frobenius Bounds, and Quadratic Strong Duality

Reusable distributionally robust optimization infrastructure over Gelbrich–Bures covariance and
mean–covariance ambiguity balls on finite-dimensional Euclidean space `EuclideanSpace ℝ ι`:

1. **Bures–Frobenius upper bound (Masarotto–Panaretos–Zemel 2019, Proposition 3)**:
   `Matrix.gaussianWassersteinSq_le_frobenius_norm_sq` and
   `Matrix.sqrt_gaussianWassersteinSq_le_frobenius`, showing
   `TauCeti.gaussianWassersteinSq 0 0 S₁ S₂ ≤ ‖CFC.sqrt S₁ - CFC.sqrt S₂‖_F ^ 2` for arbitrary
   positive-semidefinite matrices `S₁, S₂`, together with the `W_2` distance bound.
2. **Gelbrich covariance and mean–covariance ambiguity balls**:
   `ChanceConstrained.gelbrichCovBall S rho` and
   `ChanceConstrained.gelbrichMeanCovAmbiguitySet m S rho`, monotonicity in `rho`, self-membership,
   Frobenius covariance-factor containment, trace-boundedness of `gelbrichCovBall`, and exact
   mean–covariance compression for quadratic expectations
   `∫ x, ⟪Q.toEuclideanLin x, x⟫_ℝ ∂ν = (Q * TauCeti.covMatrix ν).trace`.
3. **Gelbrich quadratic expectation strong duality (Nguyen–Kuhn–Esfahani 2021, Theorem 6)**:
   for any symmetric matrix `Q`, nominal positive-definite covariance `S`, radius `rho > 0`, and
   threshold `tau : ℝ`, exact equivalence between
   `(∀ ν ∈ gelbrichMeanCovAmbiguitySet 0 S rho, ∫ x, ⟪Q.toEuclideanLin x, x⟫_ℝ ∂ν ≤ tau)`
   and the semidefinite feasibility system
   `∃ gam ≥ 0, ∃ Z, Z.PosSemidef ∧ (fromBlocks (gam • 1 - Q) (gam • CFC.sqrt S) ... Z).PosSemidef`
   with `gam * (rho ^ 2 - S.trace) + Z.trace ≤ tau`, proved via conic Slater strong duality
   (`ProperCone.HasPrimalSlater.exists_isDualOptimal_of_bot_lt_primalOptVal`).
4. **Non-vacuity and sharpness witnesses (`Fin 2`)**: strict vs exact Bures–Frobenius comparison
   and positive/negative Gelbrich quadratic duality witnesses.

## Main declarations

- `Matrix.gaussianWassersteinSq_mul_transpose_le_frobenius`,
  `Matrix.gaussianWassersteinSq_le_frobenius_norm_sq`,
  `Matrix.sqrt_gaussianWassersteinSq_le_frobenius`,
  `MeasureTheory.wassersteinEDist_toReal_le_frobenius_sqrt`.
- `ChanceConstrained.gelbrichCovBall`, `ChanceConstrained.gelbrichMeanCovAmbiguitySet`,
  `ChanceConstrained.self_mem_gelbrichCovBall`,
  `ChanceConstrained.multivariateGaussian_mem_gelbrichMeanCovAmbiguitySet`,
  `ChanceConstrained.mul_transpose_mem_gelbrichCovBall_of_frobenius_le`,
  `ChanceConstrained.trace_le_of_mem_gelbrichCovBall`,
  `ChanceConstrained.forall_gelbrichMeanCovAmbiguitySet_quad_le_iff_gelbrichCovBall`.
- `ChanceConstrained.forall_gelbrichCovBall_trace_mul_le_iff_exists_lmi`,
  `ChanceConstrained.forall_gelbrichMeanCovAmbiguitySet_quad_le_iff_exists_lmi`,
  `ChanceConstrained.forall_gelbrichMeanCovAmbiguitySet_inv_quad_le_iff_exists_schur_lmi`.
- `ChanceConstrained.bures_frobenius_strict_and_tight_fin_two`,
  `ChanceConstrained.gelbrich_quadratic_duality_fin_two_witness`.

## References

* Marta Fochesato, Han Wang, Antonis Papachristodoulou, Paul Goulart, *Synthesis of safety
  certificates for discrete-time uncertain systems via convex optimization*, arXiv:2505.08559
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped MatrixOrder RealInnerProductSpace

/-! ### 1. Bures–Frobenius Upper Bound (Masarotto–Panaretos–Zemel) -/

section BuresFrobenius

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Matrix.Norms.Frobenius in
/-- **Bures–Frobenius inequality for square factors**:
`TauCeti.gaussianWassersteinSq 0 0 (L * Lᵀ) (M * Mᵀ) ≤ ‖L - M‖_F ^ 2`. -/
theorem Matrix.gaussianWassersteinSq_mul_transpose_le_frobenius (L M : Matrix ι ι ℝ) :
    TauCeti.gaussianWassersteinSq 0 0 (L * Lᵀ) (M * Mᵀ) ≤ ‖L - M‖ ^ 2 := by
  have hleast := Matrix.isLeast_frobenius_sub_sq_orthogonal_eq_gaussianWassersteinSq L M
  have hmem : ‖L - M‖ ^ 2 ∈
      (fun Q ↦ ‖L - M * Q‖ ^ 2) '' {Q : Matrix ι ι ℝ | Qᵀ * Q = 1} :=
    ⟨1, by simp, by simp⟩
  exact hleast.2 hmem

open scoped Matrix.Norms.Frobenius in
/-- **Bures–Frobenius inequality for positive-semidefinite matrices**:
`TauCeti.gaussianWassersteinSq 0 0 S₁ S₂ ≤ ‖CFC.sqrt S₁ - CFC.sqrt S₂‖_F ^ 2`. -/
theorem Matrix.gaussianWassersteinSq_le_frobenius_norm_sq {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    TauCeti.gaussianWassersteinSq 0 0 S₁ S₂ ≤ ‖CFC.sqrt S₁ - CFC.sqrt S₂‖ ^ 2 := by
  have h1 : CFC.sqrt S₁ * (CFC.sqrt S₁)ᵀ = S₁ := hS₁.sqrt_mul_transpose_sqrt
  have h2 : CFC.sqrt S₂ * (CFC.sqrt S₂)ᵀ = S₂ := hS₂.sqrt_mul_transpose_sqrt
  simpa only [h1, h2] using
    Matrix.gaussianWassersteinSq_mul_transpose_le_frobenius (CFC.sqrt S₁) (CFC.sqrt S₂)

open scoped Matrix.Norms.Frobenius in
/-- **Square-root Bures–Frobenius inequality** (Masarotto–Panaretos–Zemel 2019, Prop. 3):
`√(TauCeti.gaussianWassersteinSq 0 0 S₁ S₂) ≤ ‖CFC.sqrt S₁ - CFC.sqrt S₂‖_F`. -/
theorem Matrix.sqrt_gaussianWassersteinSq_le_frobenius {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    Real.sqrt (TauCeti.gaussianWassersteinSq 0 0 S₁ S₂) ≤ ‖CFC.sqrt S₁ - CFC.sqrt S₂‖ :=
  Real.sqrt_le_iff.mpr ⟨norm_nonneg _, Matrix.gaussianWassersteinSq_le_frobenius_norm_sq hS₁ hS₂⟩

open scoped Matrix.Norms.Frobenius in
/-- **Centered Gaussian `W_2` Frobenius bound**:
`(TauCeti.wassersteinEDist 2 N(0, S₁) N(0, S₂)).toReal ≤ ‖CFC.sqrt S₁ - CFC.sqrt S₂‖_F`. -/
theorem MeasureTheory.wassersteinEDist_toReal_le_frobenius_sqrt {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    (TauCeti.wassersteinEDist 2 (multivariateGaussian 0 S₁)
      (multivariateGaussian 0 S₂)).toReal ≤ ‖CFC.sqrt S₁ - CFC.sqrt S₂‖ := by
  rw [MeasureTheory.wassersteinEDist_two_multivariateGaussian_of_posSemidef hS₁ hS₂,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  exact Matrix.sqrt_gaussianWassersteinSq_le_frobenius hS₁ hS₂

end BuresFrobenius

/-! ### 2. Gelbrich Covariance and Mean–Covariance Ambiguity Balls -/

namespace ChanceConstrained

section GelbrichBalls

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **Gelbrich covariance ball** of radius `rho` centered at `S : Matrix ι ι ℝ`:
`{Σ | Σ.PosSemidef ∧ TauCeti.gaussianWassersteinSq 0 0 S Σ ≤ rho ^ 2}`. -/
def gelbrichCovBall (S : Matrix ι ι ℝ) (rho : ℝ) : Set (Matrix ι ι ℝ) :=
  {Sigma | Sigma.PosSemidef ∧ TauCeti.gaussianWassersteinSq 0 0 S Sigma ≤ rho ^ 2}

/-- Definitional unfolding of `ChanceConstrained.gelbrichCovBall`. -/
lemma gelbrichCovBall_def (S : Matrix ι ι ℝ) (rho : ℝ) :
    gelbrichCovBall S rho =
      {Sigma | Sigma.PosSemidef ∧ TauCeti.gaussianWassersteinSq 0 0 S Sigma ≤ rho ^ 2} :=
  rfl

/-- Membership characterization for `ChanceConstrained.gelbrichCovBall`. -/
@[simp, grind =]
lemma mem_gelbrichCovBall_iff {S Sigma : Matrix ι ι ℝ} {rho : ℝ} :
    Sigma ∈ gelbrichCovBall S rho ↔
      Sigma.PosSemidef ∧ TauCeti.gaussianWassersteinSq 0 0 S Sigma ≤ rho ^ 2 :=
  Iff.rfl

/-- The nominal positive-semidefinite covariance `S` always belongs to `gelbrichCovBall S rho`. -/
theorem self_mem_gelbrichCovBall {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (rho : ℝ) :
    S ∈ gelbrichCovBall S rho := by
  refine ⟨hS, ?_⟩
  rw [MeasureTheory.gaussianWassersteinSq_self hS]
  exact sq_nonneg rho

/-- Monotonicity of `ChanceConstrained.gelbrichCovBall` in nonnegative radius `rho`. -/
theorem gelbrichCovBall_mono {S : Matrix ι ι ℝ} {rho₁ rho₂ : ℝ} (h0 : 0 ≤ rho₁)
    (h12 : rho₁ ≤ rho₂) :
    gelbrichCovBall S rho₁ ⊆ gelbrichCovBall S rho₂ := fun _ h ↦
  ⟨h.1, h.2.trans (sq_le_sq' (by linarith) h12)⟩

open scoped Matrix.Norms.Frobenius in
/-- Every factorized covariance `L * Lᵀ` whose factor lies within Frobenius distance `rho` of
`CFC.sqrt S` belongs to `ChanceConstrained.gelbrichCovBall S rho`. -/
theorem mul_transpose_mem_gelbrichCovBall_of_frobenius_le {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {L : Matrix ι ι ℝ} {rho : ℝ}
    (hF : ‖CFC.sqrt S - L‖ ≤ rho) :
    L * Lᵀ ∈ gelbrichCovBall S rho := by
  have hL : (L * Lᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose L
  refine ⟨hL, ?_⟩
  have h1 : CFC.sqrt S * (CFC.sqrt S)ᵀ = S := hS.sqrt_mul_transpose_sqrt
  have hle := Matrix.gaussianWassersteinSq_mul_transpose_le_frobenius (CFC.sqrt S) L
  rw [h1] at hle
  exact hle.trans (sq_le_sq' (by linarith [norm_nonneg (CFC.sqrt S - L)]) hF)

open scoped Matrix.Norms.Frobenius in
/-- Every positive-semidefinite covariance `Sigma` satisfying
`‖CFC.sqrt S - CFC.sqrt Sigma‖_F ≤ rho` belongs to `ChanceConstrained.gelbrichCovBall S rho`. -/
theorem mem_gelbrichCovBall_of_frobenius_sqrt_le {S Sigma : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hSigma : Sigma.PosSemidef) {rho : ℝ}
    (hF : ‖CFC.sqrt S - CFC.sqrt Sigma‖ ≤ rho) :
    Sigma ∈ gelbrichCovBall S rho := by
  have hsq : CFC.sqrt Sigma * (CFC.sqrt Sigma)ᵀ = Sigma := hSigma.sqrt_mul_transpose_sqrt
  simpa only [hsq] using mul_transpose_mem_gelbrichCovBall_of_frobenius_le hS hF

/-- **Trace bound on Gelbrich covariance balls**: every `Sigma ∈ gelbrichCovBall S rho`
(`0 ≤ rho`, `S.PosSemidef`) satisfies `Sigma.trace ≤ (Real.sqrt S.trace + rho) ^ 2`. -/
theorem trace_le_of_mem_gelbrichCovBall {S Sigma : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {rho : ℝ} (hrho : 0 ≤ rho) (hmem : Sigma ∈ gelbrichCovBall S rho) :
    Sigma.trace ≤ (Real.sqrt S.trace + rho) ^ 2 := by
  let L : Matrix ι ι ℝ := CFC.sqrt S
  let M : Matrix ι ι ℝ := CFC.sqrt Sigma
  have hL : L * Lᵀ = S := hS.sqrt_mul_transpose_sqrt
  have hM : M * Mᵀ = Sigma := hmem.1.sqrt_mul_transpose_sqrt
  have hS_tr_nn : 0 ≤ S.trace := hS.trace_nonneg
  have hSig_tr_nn : 0 ≤ Sigma.trace := hmem.1.trace_nonneg
  obtain ⟨Q, hQ, hQmax⟩ := Matrix.exists_orthogonal_mem_traceMaximizerSet (Lᵀ * M)
  have hQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have hnuc_eq : Matrix.nuclearNorm (Lᵀ * M) = (Lᵀ * (M * Q)).trace := by
    have hmax := (Matrix.mem_traceMaximizerSet_iff.mp hQmax).2
    rw [← hmax, Matrix.mul_assoc]
  have hcs : ((Lᵀ * (M * Q)).trace) ^ 2 ≤ S.trace * Sigma.trace := by
    have hsum_cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
      (fun p ↦ L p.1 p.2) (fun p ↦ (M * Q) p.1 p.2)
    have htr_eq : (Lᵀ * (M * Q)).trace = ∑ p : ι × ι, L p.1 p.2 * (M * Q) p.1 p.2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_comm]
    have hL_sum : ∑ p : ι × ι, L p.1 p.2 ^ 2 = S.trace := by
      rw [← hL]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Fintype.sum_prod_type, sq]
    have hMQ_sum : ∑ p : ι × ι, (M * Q) p.1 p.2 ^ 2 = Sigma.trace := by
      have hMQ_tr : ((M * Q)ᵀ * (M * Q)).trace = Sigma.trace := by
        calc ((M * Q)ᵀ * (M * Q)).trace
            = (Qᵀ * (Mᵀ * M) * Q).trace := by
                rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
          _ = (Q * Qᵀ * (Mᵀ * M)).trace := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
          _ = (Mᵀ * M).trace := by rw [hQt, Matrix.one_mul]
          _ = (M * Mᵀ).trace := Matrix.trace_mul_comm Mᵀ M
          _ = Sigma.trace := by rw [hM]
      rw [← hMQ_tr]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Fintype.sum_prod_type, sq]
      rw [Finset.sum_comm]
    rw [← htr_eq, hL_sum, hMQ_sum] at hsum_cs
    exact hsum_cs
  have hnuc_le : Matrix.nuclearNorm (Lᵀ * M) ≤ Real.sqrt S.trace * Real.sqrt Sigma.trace := by
    rw [hnuc_eq, ← Real.sqrt_mul hS_tr_nn]
    exact Real.le_sqrt_of_sq_le hcs
  have hbw : TauCeti.gaussianWassersteinSq 0 0 S Sigma =
      S.trace + Sigma.trace - 2 * Matrix.nuclearNorm (Lᵀ * M) := by
    rw [← hL, ← hM, Matrix.gaussianWassersteinSq_zero_eq_frobenius_sub_nuclearNorm]
    open scoped Matrix.Norms.Frobenius in
    rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self,
      Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self,
      Matrix.trace_mul_comm L Lᵀ, Matrix.trace_mul_comm M Mᵀ]
  have hgb := hmem.2
  rw [hbw] at hgb
  have hdiff_sq : (Real.sqrt Sigma.trace - Real.sqrt S.trace) ^ 2 ≤ rho ^ 2 := by
    have h1 : (Real.sqrt Sigma.trace - Real.sqrt S.trace) ^ 2 =
        S.trace + Sigma.trace - 2 * (Real.sqrt S.trace * Real.sqrt Sigma.trace) := by
      rw [sub_sq, Real.sq_sqrt hSig_tr_nn, Real.sq_sqrt hS_tr_nn]; ring
    linarith
  have hdiff_le : Real.sqrt Sigma.trace - Real.sqrt S.trace ≤ rho :=
    (abs_le_of_sq_le_sq' hdiff_sq hrho).2
  have hsqrt_le : Real.sqrt Sigma.trace ≤ Real.sqrt S.trace + rho := by linarith
  have hsq_le := sq_le_sq' (by linarith [Real.sqrt_nonneg Sigma.trace, Real.sqrt_nonneg S.trace])
    hsqrt_le
  rwa [Real.sq_sqrt hSig_tr_nn] at hsq_le

/-- The **Gelbrich mean–covariance ambiguity set** of fixed-mean `L^2` probability laws:
`{ν | IsProbabilityMeasure ν ∧ MemLp id 2 ν ∧ ∫ x, x ∂ν = m ∧ Cov(ν) ∈ gelbrichCovBall S rho}`.
-/
def gelbrichMeanCovAmbiguitySet (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (rho : ℝ) :
    Set (Measure (EuclideanSpace ℝ ι)) :=
  {ν | IsProbabilityMeasure ν ∧ MemLp id 2 ν ∧ ∫ x, x ∂ν = m ∧
    TauCeti.covMatrix ν ∈ gelbrichCovBall S rho}

/-- Definitional unfolding of `ChanceConstrained.gelbrichMeanCovAmbiguitySet`. -/
lemma gelbrichMeanCovAmbiguitySet_def (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (rho : ℝ) :
    gelbrichMeanCovAmbiguitySet m S rho =
      {ν | IsProbabilityMeasure ν ∧ MemLp id 2 ν ∧ ∫ x, x ∂ν = m ∧
        TauCeti.covMatrix ν ∈ gelbrichCovBall S rho} :=
  rfl

/-- Membership characterization for `ChanceConstrained.gelbrichMeanCovAmbiguitySet`. -/
@[simp, grind =]
lemma mem_gelbrichMeanCovAmbiguitySet_iff {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} {rho : ℝ}
    {ν : Measure (EuclideanSpace ℝ ι)} :
    ν ∈ gelbrichMeanCovAmbiguitySet m S rho ↔
      IsProbabilityMeasure ν ∧ MemLp id 2 ν ∧ ∫ x, x ∂ν = m ∧
        TauCeti.covMatrix ν ∈ gelbrichCovBall S rho :=
  Iff.rfl

/-- Every multivariate Gaussian `N(m, Sigma)` with `Sigma ∈ gelbrichCovBall S rho` belongs to
`ChanceConstrained.gelbrichMeanCovAmbiguitySet m S rho`. -/
theorem multivariateGaussian_mem_gelbrichMeanCovAmbiguitySet (m : EuclideanSpace ℝ ι)
    {S Sigma : Matrix ι ι ℝ} {rho : ℝ} (hSigma : Sigma ∈ gelbrichCovBall S rho) :
    multivariateGaussian m Sigma ∈ gelbrichMeanCovAmbiguitySet m S rho := by
  have hG := PaperLib.ChanceConstrained.multivariateGaussian_mem_meanCovAmbiguitySet m hSigma.1
  rw [PaperLib.ChanceConstrained.mem_meanCovAmbiguitySet_iff] at hG
  exact ⟨hG.1, hG.2.1, hG.2.2.1, by rw [hG.2.2.2]; exact hSigma⟩

/-- **Exact quadratic compression to Gelbrich covariance space**: for any matrix `Q` and
centered laws in `gelbrichMeanCovAmbiguitySet 0 S rho`, worst-case expected quadratic loss equals
worst-case matrix trace `(Q * Sigma).trace` over `Sigma ∈ gelbrichCovBall S rho`. -/
theorem forall_gelbrichMeanCovAmbiguitySet_quad_le_iff_gelbrichCovBall
    (S Q : Matrix ι ι ℝ) (rho tau : ℝ) :
    (∀ ν ∈ gelbrichMeanCovAmbiguitySet 0 S rho, ∫ x, ⟪Q.toEuclideanLin x, x⟫ ∂ν ≤ tau) ↔
      ∀ Sigma ∈ gelbrichCovBall S rho, (Q * Sigma).trace ≤ tau := by
  constructor
  · intro h νcov hmem
    have hG := multivariateGaussian_mem_gelbrichMeanCovAmbiguitySet (0 : EuclideanSpace ℝ ι) hmem
    have hle := h (multivariateGaussian 0 νcov) hG
    have hmean : ∫ y : EuclideanSpace ℝ ι, y ∂multivariateGaussian 0 νcov = 0 :=
      integral_id_multivariateGaussian
    have hcov : TauCeti.covMatrix (multivariateGaussian 0 νcov) = νcov :=
      TauCeti.Probability.covMatrix_multivariateGaussian 0 hmem.1
    have htr := TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix
      (multivariateGaussian 0 νcov) (mem_gelbrichMeanCovAmbiguitySet_iff.mp hG).2.1 Q
    simp only [hmean, sub_zero, hcov] at htr
    rwa [← htr]
  · intro h ν hν
    rcases hν with ⟨hprob, hL2, hmean, hcov⟩
    have htr := TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix ν hL2 Q
    simp only [hmean, sub_zero] at htr
    rw [htr]
    exact h (TauCeti.covMatrix ν) hcov

end GelbrichBalls

/-! ### 3. Gelbrich Quadratic Expectation Strong Duality (Nguyen–Kuhn–Esfahani) -/

section GelbrichQuadraticDuality

private lemma posSemidef_submatrix_sumComm_iff {ι : Type*} {A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} :
    (A.submatrix (Equiv.sumComm ι ι) (Equiv.sumComm ι ι)).PosSemidef ↔ A.PosSemidef := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.submatrix (Equiv.sumComm ι ι)⟩
  convert h.submatrix (Equiv.sumComm ι ι) using 1
  ext (i | i) (j | j) <;> rfl

private lemma trace_fromBlocks {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ) :
    (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₂₂]

private lemma abs_entry_le_trace_of_posSemidef {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef) (i j : ι) : |P i j| ≤ P.trace := by
  classical
  have hdiag (k : ι) : 0 ≤ P k k := by
    have h0 := hP.dotProduct_mulVec_nonneg (Pi.single k (1 : ℝ))
    simpa only [star_trivial, dotProduct, mulVec, Pi.single_apply, ite_mul, one_mul, zero_mul,
      mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using h0
  have hsum_pair : ∀ k l : ι, k ≠ l → P k k + P l l ≤ P.trace := by
    intro k l hkl
    have hsub : Finset.sum {k, l} (fun m ↦ P m m) ≤ Finset.sum Finset.univ (fun m ↦ P m m) :=
      Finset.sum_le_univ_sum_of_nonneg fun m ↦ hdiag m
    rw [Finset.sum_pair hkl] at hsub
    exact hsub
  have hle_diag : P i i ≤ P.trace := by
    have hsub : Finset.sum {i} (fun m ↦ P m m) ≤ Finset.sum Finset.univ (fun m ↦ P m m) :=
      Finset.sum_le_univ_sum_of_nonneg fun m ↦ hdiag m
    simpa [Matrix.trace] using hsub
  have hsym : P j i = P i j := by
    exact (congrFun (congrFun hP.isHermitian j) i).symm
  have hpos_test : 0 ≤ P i i + P j j + 2 * P i j := by
    have h0 := hP.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))
    simp only [star_trivial, dotProduct, mulVec, Pi.add_apply, Pi.single_apply, add_mul, mul_add,
      ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at h0
    linarith
  have hneg_test : 0 ≤ P i i + P j j - 2 * P i j := by
    have h0 := hP.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))
    simp only [star_trivial, dotProduct, mulVec, Pi.sub_apply, Pi.single_apply, sub_mul, mul_sub,
      ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at h0
    linarith
  by_cases hij : i = j
  · subst hij
    rw [abs_of_nonneg (hdiag i)]
    exact hle_diag
  · have hsum := hsum_pair i j hij
    rw [abs_le]
    constructor <;> linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Weak duality for quadratic expectations over a Gelbrich covariance ball** (valid for
arbitrary positive-semidefinite nominal covariance `S` and radius `rho : ℝ`). -/
theorem trace_mul_le_of_gelbrich_lmi {S Q : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {rho gam : ℝ} (hgam : 0 ≤ gam) {Z : Matrix ι ι ℝ}
    (hLMI : (Matrix.fromBlocks (gam • (1 : Matrix ι ι ℝ) - Q) (gam • CFC.sqrt S)
      (gam • CFC.sqrt S) Z).PosSemidef)
    {Sigma : Matrix ι ι ℝ} (hSigma : Sigma ∈ gelbrichCovBall S rho) :
    (Q * Sigma).trace ≤ gam * (rho ^ 2 - S.trace) + Z.trace := by
  let L : Matrix ι ι ℝ := CFC.sqrt S
  let M : Matrix ι ι ℝ := CFC.sqrt Sigma
  have hL : L * Lᵀ = S := hS.sqrt_mul_transpose_sqrt
  have hM : M * Mᵀ = Sigma := hSigma.1.sqrt_mul_transpose_sqrt
  have hL_symm : Lᵀ = L := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
  have hM_symm : Mᵀ = M := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Sigma)).isHermitian.eq
  obtain ⟨U, hU, hUmax⟩ := Matrix.exists_orthogonal_mem_traceMaximizerSet (Lᵀ * M)
  let V : Matrix (ι ⊕ ι) ι ℝ := Matrix.of (Sum.elim M (-Uᵀ))
  have hX_psd : (V * Vᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose V
  have hV1 (i k : ι) : V (Sum.inl i) k = M i k := rfl
  have hV2 (i k : ι) : V (Sum.inr i) k = -U k i := rfl
  have hX_eq : V * Vᵀ = Matrix.fromBlocks Sigma (-(M * U)) (-(Uᵀ * M)) (1 : Matrix ι ι ℝ) := by
    ext (i | i) (j | j)
    · simpa [Matrix.mul_apply, Matrix.transpose_apply, hV1] using
        congrFun (congrFun hM i) j
    · simp [Matrix.mul_apply, Matrix.transpose_apply, hV1, hV2]
    · have hUM := congrFun (congrFun (show -(Uᵀ * Mᵀ) = -(Uᵀ * M) by rw [hM_symm]) i) j
      simpa [Matrix.mul_apply, Matrix.transpose_apply, hV1, hV2,
        neg_mul, Finset.sum_neg_distrib] using hUM
    · simpa [Matrix.mul_apply, Matrix.transpose_apply, hV2, neg_mul, mul_neg] using
        congrFun (congrFun hU i) j
  rw [hX_eq] at hX_psd
  let A_lmi : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
    Matrix.fromBlocks (gam • (1 : Matrix ι ι ℝ) - Q) (gam • L) (gam • L) Z
  let B_blk : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
    Matrix.fromBlocks Sigma (-(M * U)) (-(Uᵀ * M)) (1 : Matrix ι ι ℝ)
  have htr_nonneg : 0 ≤ (A_lmi * B_blk).trace := hLMI.trace_mul_nonneg hX_psd
  have htr_calc : (A_lmi * B_blk).trace =
      gam * Sigma.trace - (Q * Sigma).trace - 2 * gam * Matrix.nuclearNorm (Lᵀ * M) + Z.trace := by
    have hmul : A_lmi * B_blk = Matrix.fromBlocks
        ((gam • 1 - Q) * Sigma - (gam • L) * (Uᵀ * M))
        (-(gam • 1 - Q) * (M * U) + gam • L)
        ((gam • L) * Sigma - Z * (Uᵀ * M))
        (-(gam • L) * (M * U) + Z) := by
      dsimp [A_lmi, B_blk]
      rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_neg, Matrix.mul_one, sub_eq_add_neg, Matrix.neg_mul]
    rw [hmul, trace_fromBlocks]
    have hmax : (Lᵀ * M * U).trace = Matrix.nuclearNorm (Lᵀ * M) :=
      (Matrix.mem_traceMaximizerSet_iff.mp hUmax).2
    have h1 : (gam • L * (Uᵀ * M)).trace = gam * Matrix.nuclearNorm (Lᵀ * M) := by
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      congr 1
      rw [← hmax, ← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hM_symm, hL_symm, Matrix.trace_mul_comm (M * U) L,
        ← Matrix.mul_assoc L M U]
    have h2 : (-(gam • L) * (M * U)).trace = -(gam * Matrix.nuclearNorm (Lᵀ * M)) := by
      rw [Matrix.neg_mul, Matrix.trace_neg, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        ← hmax, hL_symm, Matrix.mul_assoc]
    rw [Matrix.trace_sub, Matrix.trace_add, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, h1, h2]
    ring
  have hbw : TauCeti.gaussianWassersteinSq 0 0 S Sigma =
      S.trace + Sigma.trace - 2 * Matrix.nuclearNorm (Lᵀ * M) := by
    rw [← hL, ← hM, Matrix.gaussianWassersteinSq_zero_eq_frobenius_sub_nuclearNorm]
    open scoped Matrix.Norms.Frobenius in
    rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self,
      Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self,
      Matrix.trace_mul_comm L Lᵀ, Matrix.trace_mul_comm M Mᵀ]
  have hgb := hSigma.2
  rw [hbw] at hgb
  have hmul_le : gam * (Sigma.trace - 2 * Matrix.nuclearNorm (Lᵀ * M)) ≤
      gam * (rho ^ 2 - S.trace) :=
    mul_le_mul_of_nonneg_left (by linarith) hgam
  linarith

private noncomputable def symmBlock₁₁ (X : Matrix.SymmFrobenius (ι ⊕ ι)) :
    Matrix.SymmFrobenius ι :=
  Matrix.SymmFrobenius.ofIsSymm (X.toMatrix.submatrix Sum.inl Sum.inl)
    (by
      ext i j
      simpa only [Matrix.transpose_apply, Matrix.submatrix_apply] using
        X.toMatrix_apply_comm (Sum.inl j) (Sum.inl i))

private noncomputable def symmBlock₂₂ (Q : Matrix.SymmFrobenius ι) :
    Matrix.SymmFrobenius (ι ⊕ ι) :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.fromBlocks 0 0 0 Q.toMatrix)
    (by
      ext a b
      rcases a with _ | i <;> rcases b with _ | j
      · rfl
      · rfl
      · rfl
      · simp [Q.toMatrix_apply_comm])

private noncomputable def gelbrichPrimalMap :
    WithLp 2 (Matrix.SymmFrobenius (ι ⊕ ι) × EuclideanSpace ℝ Unit) →L[ℝ]
      WithLp 2 (Matrix.SymmFrobenius ι × ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦
        WithLp.toLp 2
          (symmBlock₁₁ z.fst,
            (z.fst.toMatrix.submatrix Sum.inr Sum.inr).trace -
              (z.fst.toMatrix.submatrix Sum.inl Sum.inr).trace -
              (z.fst.toMatrix.submatrix Sum.inr Sum.inl).trace + z.snd.ofLp ())
      map_add' := fun x y ↦ by
        apply (WithLp.equiv 2 (Matrix.SymmFrobenius ι × ℝ)).injective
        apply Prod.ext
        · ext i j; rfl
        · change ((x.fst.toMatrix + y.fst.toMatrix).submatrix Sum.inr Sum.inr).trace -
              ((x.fst.toMatrix + y.fst.toMatrix).submatrix Sum.inl Sum.inr).trace -
              ((x.fst.toMatrix + y.fst.toMatrix).submatrix Sum.inr Sum.inl).trace +
              (x.snd.ofLp () + y.snd.ofLp ()) =
            ((x.fst.toMatrix.submatrix Sum.inr Sum.inr).trace -
                (x.fst.toMatrix.submatrix Sum.inl Sum.inr).trace -
                (x.fst.toMatrix.submatrix Sum.inr Sum.inl).trace + x.snd.ofLp ()) +
              ((y.fst.toMatrix.submatrix Sum.inr Sum.inr).trace -
                (y.fst.toMatrix.submatrix Sum.inl Sum.inr).trace -
                (y.fst.toMatrix.submatrix Sum.inr Sum.inl).trace + y.snd.ofLp ())
          simp [Matrix.submatrix_add, Matrix.trace_add]; ring
      map_smul' := fun r x ↦ by
        apply (WithLp.equiv 2 (Matrix.SymmFrobenius ι × ℝ)).injective
        apply Prod.ext
        · ext i j; rfl
        · simp only [RingHom.id_apply]
          change ((r • x.fst.toMatrix).submatrix Sum.inr Sum.inr).trace -
              ((r • x.fst.toMatrix).submatrix Sum.inl Sum.inr).trace -
              ((r • x.fst.toMatrix).submatrix Sum.inr Sum.inl).trace + r * x.snd.ofLp () =
            r * ((x.fst.toMatrix.submatrix Sum.inr Sum.inr).trace -
              (x.fst.toMatrix.submatrix Sum.inl Sum.inr).trace -
              (x.fst.toMatrix.submatrix Sum.inr Sum.inl).trace + x.snd.ofLp ())
          simp [Matrix.submatrix_smul, Matrix.trace_smul]; ring }

/-- **Strong duality for quadratic expectations over a Gelbrich covariance ball**:
for symmetric `Q`, positive-definite `S`, `0 < rho`, and `tau : ℝ`,
`∀ Sigma ∈ gelbrichCovBall S rho, (Q * Sigma).trace ≤ tau` holds if and only if there exist
`gam ≥ 0` and `Z.PosSemidef` satisfying the dual LMI
`(fromBlocks (gam • 1 - Q) (gam • CFC.sqrt S) (gam • CFC.sqrt S) Z).PosSemidef` and
`gam * (rho ^ 2 - S.trace) + Z.trace ≤ tau`. -/
theorem forall_gelbrichCovBall_trace_mul_le_iff_exists_lmi {S Q : Matrix ι ι ℝ}
    (hS : S.PosDef) (hQ : Q.IsSymm) {rho : ℝ} (hrho : 0 < rho) (tau : ℝ) :
    (∀ Sigma ∈ gelbrichCovBall S rho, (Q * Sigma).trace ≤ tau) ↔
      ∃ (gam : ℝ) (Z : Matrix ι ι ℝ), 0 ≤ gam ∧ Z.PosSemidef ∧
        (Matrix.fromBlocks (gam • (1 : Matrix ι ι ℝ) - Q) (gam • CFC.sqrt S)
          (gam • CFC.sqrt S) Z).PosSemidef ∧
        gam * (rho ^ 2 - S.trace) + Z.trace ≤ tau := by
  refine ⟨fun hprimal ↦ ?_, ?_⟩
  · by_cases hι : IsEmpty ι
    · refine ⟨0, 0, le_rfl, Matrix.PosSemidef.zero, ?_, ?_⟩
      · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨?_, fun x ↦ ?_⟩
        · rw [Matrix.isHermitian_iff_isSymm]
          ext (i | i) (j | j) <;> exact isEmptyElim i
        · simp [dotProduct]
      · have h0mem : (0 : Matrix ι ι ℝ) ∈ gelbrichCovBall S rho := by
          refine ⟨Matrix.PosSemidef.zero, ?_⟩
          have hS0 : S = 0 := by ext i; exact isEmptyElim i
          rw [hS0, MeasureTheory.gaussianWassersteinSq_self Matrix.PosSemidef.zero]
          exact sq_nonneg rho
        have hle := hprimal 0 h0mem
        simp only [Matrix.mul_zero, Matrix.trace_zero] at hle
        simpa using hle
    · rw [not_isEmpty_iff] at hι
      let S_sf : Matrix.SymmFrobenius ι :=
        Matrix.SymmFrobenius.ofIsSymm S (Matrix.isHermitian_iff_isSymm.mp hS.isHermitian)
      let Q_sf : Matrix.SymmFrobenius ι := Matrix.SymmFrobenius.ofIsSymm Q hQ
      let K : ProperCone ℝ (WithLp 2 (Matrix.SymmFrobenius (ι ⊕ ι) × EuclideanSpace ℝ Unit)) :=
        (ProperCone.psdCone (ι ⊕ ι)).prodLp (ProperCone.nonnegOrthant Unit)
      let A := gelbrichPrimalMap (ι := ι)
      let b : WithLp 2 (Matrix.SymmFrobenius ι × ℝ) := WithLp.toLp 2 (S_sf, rho ^ 2 - S.trace)
      let c : WithLp 2 (Matrix.SymmFrobenius (ι ⊕ ι) × EuclideanSpace ℝ Unit) :=
        WithLp.toLp 2 (symmBlock₂₂ (-Q_sf), 0)
      have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
      let delta : ℝ := rho ^ 2 / (2 * (Fintype.card ι : ℝ))
      have hdelta_pos : 0 < delta := div_pos (sq_pos_of_pos hrho) (mul_pos two_pos hcard_pos)
      let X0_mat : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
        Matrix.fromBlocks S S S (S + delta • (1 : Matrix ι ι ℝ))
      have hX0_symm : X0_mat.IsSymm := by
        have hSs : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
        ext (i | i) (j | j) <;>
          simp [X0_mat, hSs.apply, Matrix.one_apply, eq_comm]
      have hX0_pd : X0_mat.PosDef := by
        rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨Matrix.isHermitian_iff_isSymm.mpr hX0_symm, fun x hx ↦ ?_⟩
        let u : ι → ℝ := fun i ↦ x (Sum.inl i)
        let v : ι → ℝ := fun i ↦ x (Sum.inr i)
        have hquad : star x ⬝ᵥ X0_mat *ᵥ x =
            star (u + v) ⬝ᵥ S *ᵥ (u + v) + delta * (v ⬝ᵥ v) := by
          simp only [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type, X0_mat,
            Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
            Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
            smul_eq_mul, Pi.add_apply, u, v]
          have hSsym : ∀ i j, S i j = S j i :=
            fun i j ↦ (Matrix.isHermitian_iff_isSymm.mp hS.isHermitian).apply j i
          have hcross : ∑ i, u i * ∑ j, S i j * v j = ∑ i, v i * ∑ j, S i j * u j := by
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hSsym i j]; ring
          have hdiag2 : ∑ i, v i * ∑ j, (delta * (if i = j then 1 else 0)) * v j =
              delta * ∑ i, v i * v i := by
            simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
              Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
          have hdiag : ∑ i, v i * ∑ j, (S i j + delta * (if i = j then 1 else 0)) * v j =
              (∑ i, v i * ∑ j, S i j * v j) + delta * ∑ i, v i * v i := by
            simp only [add_mul, Finset.sum_add_distrib, mul_add]
            rw [hdiag2]
          simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add, add_mul] at hcross hdiag ⊢
          dsimp only [u, v] at hcross hdiag
          linarith
        rw [hquad]
        by_cases hv : v = 0
        · have hu : u ≠ 0 := by
            intro hu0
            apply hx
            ext (i | i) <;> [exact congrFun hu0 i; exact congrFun hv i]
          have huv : u + v ≠ 0 := by rwa [hv, add_zero]
          have hpos := hS.dotProduct_mulVec_pos huv
          have hvv : 0 ≤ delta * (v ⬝ᵥ v) :=
            mul_nonneg hdelta_pos.le (dotProduct_self_star_nonneg v)
          simp only [star_trivial] at hpos ⊢
          linarith
        · have h1 : 0 ≤ star (u + v) ⬝ᵥ S *ᵥ (u + v) :=
            hS.posSemidef.dotProduct_mulVec_nonneg (u + v)
          have hvv : 0 < v ⬝ᵥ v :=
            lt_of_le_of_ne (dotProduct_self_star_nonneg v)
              (Ne.symm (mt dotProduct_self_eq_zero.mp hv))
          linarith [mul_pos hdelta_pos hvv]
      let X0_sf : Matrix.SymmFrobenius (ι ⊕ ι) := Matrix.SymmFrobenius.ofIsSymm X0_mat hX0_symm
      let s0 : EuclideanSpace ℝ Unit := WithLp.toLp 2 (fun _ ↦ rho ^ 2 / 2)
      have hSlater : K.HasPrimalSlater A b := by
        refine ⟨WithLp.toLp 2 (X0_sf, s0), ?_, ?_⟩
        · rw [ProperCone.mem_interior_prodLp_iff, ProperCone.mem_interior_psdCone_iff,
            ProperCone.mem_interior_nonnegOrthant_iff]
          exact ⟨hX0_pd, fun _ ↦ div_pos (sq_pos_of_pos hrho) zero_lt_two⟩
        · apply (WithLp.equiv 2 (Matrix.SymmFrobenius ι × ℝ)).injective
          apply Prod.ext
          · ext i j; rfl
          · change (S + delta • (1 : Matrix ι ι ℝ)).trace - S.trace - S.trace + rho ^ 2 / 2 =
              rho ^ 2 - S.trace
            rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
            have hdt : delta * (Fintype.card ι : ℝ) = rho ^ 2 / 2 := by
              dsimp [delta]; field_simp
            linarith
      let B_bound : ℝ := (∑ i : ι, ∑ j : ι, |Q i j|) * (Real.sqrt S.trace + rho) ^ 2
      have hbot : ((-B_bound : ℝ) : EReal) ≤ K.primalOptVal A b c := by
        rw [ProperCone.le_primalOptVal_iff]
        rintro z ⟨hzK, hzEq⟩
        rw [ProperCone.mem_prodLp_iff, ProperCone.mem_psdCone_iff,
          ProperCone.mem_nonnegOrthant_iff] at hzK
        have hz_eq' := congrArg (WithLp.equiv 2 (Matrix.SymmFrobenius ι × ℝ)) hzEq
        have h11 : z.fst.toMatrix.submatrix Sum.inl Sum.inl = S := by
          have h := congrArg (fun p ↦ p.fst.toMatrix) hz_eq'
          change z.fst.toMatrix.submatrix Sum.inl Sum.inl = S at h
          exact h
        have htr_eq : (z.fst.toMatrix.submatrix Sum.inr Sum.inr).trace -
            (z.fst.toMatrix.submatrix Sum.inl Sum.inr).trace -
            (z.fst.toMatrix.submatrix Sum.inr Sum.inl).trace + z.snd.ofLp () =
            rho ^ 2 - S.trace :=
          congrArg Prod.snd hz_eq'
        let Sigma := z.fst.toMatrix.submatrix Sum.inr Sum.inr
        let C := z.fst.toMatrix.submatrix Sum.inl Sum.inr
        have hCt : z.fst.toMatrix.submatrix Sum.inr Sum.inl = Cᵀ := by
          ext i j
          simpa [C] using z.fst.toMatrix_apply_comm (Sum.inr i) (Sum.inl j)
        have hX_blk : z.fst.toMatrix = Matrix.fromBlocks S C Cᵀ Sigma := by
          ext (i | i) (j | j)
          · exact congrFun (congrFun h11 i) j
          · rfl
          · exact congrFun (congrFun hCt i) j
          · rfl
        have hX_psd : (Matrix.fromBlocks S C Cᵀ Sigma).PosSemidef := hX_blk ▸ hzK.1
        have hSigma_psd : Sigma.PosSemidef := by
          convert hzK.1.submatrix Sum.inr using 1
        have hCtr := MeasureTheory.abs_trace_le_trace_sqrt_of_posSemidef_fromBlocks hX_psd
        have hC_le : C.trace ≤
            (CFC.sqrt (CFC.sqrt S * Sigma * CFC.sqrt S)).trace := (le_abs_self _).trans hCtr
        have htr_C : Cᵀ.trace = C.trace := Matrix.trace_transpose C
        have hSig_mem : Sigma ∈ gelbrichCovBall S rho := by
          refine ⟨hSigma_psd, ?_⟩
          rw [TauCeti.gaussianWassersteinSq_def]
          have hs0 : 0 ≤ z.snd.ofLp () := hzK.2 ()
          rw [hCt, htr_C] at htr_eq
          simp only [sub_zero, norm_zero, zero_pow two_ne_zero, zero_add]
          linarith
        have hSig_tr : Sigma.trace ≤ (Real.sqrt S.trace + rho) ^ 2 :=
          trace_le_of_mem_gelbrichCovBall hS.posSemidef hrho.le hSig_mem
        have hQSig_le : (Q * Sigma).trace ≤ B_bound := by
          calc (Q * Sigma).trace
              = ∑ i : ι, ∑ j : ι, Q i j * Sigma j i := by
                  simp [Matrix.trace, Matrix.mul_apply]
            _ ≤ ∑ i : ι, ∑ j : ι, |Q i j| * |Sigma j i| :=
                  Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
                    (le_abs_self _).trans_eq (abs_mul (Q i j) (Sigma j i))
            _ ≤ ∑ i : ι, ∑ j : ι, |Q i j| * Sigma.trace :=
                  Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
                    mul_le_mul_of_nonneg_left (abs_entry_le_trace_of_posSemidef hSigma_psd j i)
                      (abs_nonneg _)
            _ ≤ ∑ i : ι, ∑ j : ι, |Q i j| * (Real.sqrt S.trace + rho) ^ 2 :=
                  Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
                    mul_le_mul_of_nonneg_left hSig_tr (abs_nonneg _)
            _ = B_bound := by
                  simp [B_bound, Finset.sum_mul]
        have hinner : inner ℝ c z = -(Q * Sigma).trace := by
          rw [WithLp.prod_inner_apply]
          have h1 : inner ℝ c.ofLp.1 z.ofLp.1 = -(Q * Sigma).trace := by
            rw [Matrix.SymmFrobenius.inner_eq_trace_mul]
            change ((symmBlock₂₂ (-Q_sf)).toMatrix * z.fst.toMatrix).trace = -(Q * Sigma).trace
            rw [hX_blk]
            have hblk : (symmBlock₂₂ (-Q_sf)).toMatrix * Matrix.fromBlocks S C Cᵀ Sigma =
                Matrix.fromBlocks 0 0 (-Q * Cᵀ) (-Q * Sigma) := by
              change Matrix.fromBlocks 0 0 0 (-Q) * Matrix.fromBlocks S C Cᵀ Sigma = _
              rw [Matrix.fromBlocks_multiply]
              simp
            rw [hblk, trace_fromBlocks, Matrix.trace_zero, zero_add, Matrix.neg_mul,
              Matrix.trace_neg]
          have h2 : inner ℝ c.ofLp.2 z.ofLp.2 = 0 := by
            change inner ℝ (0 : EuclideanSpace ℝ Unit) z.snd = 0
            exact inner_zero_left _
          rw [h1, h2, add_zero]
        rw [hinner]
        exact EReal.coe_le_coe_iff.mpr (by linarith)
      have hfin : ⊥ < K.primalOptVal A b c :=
        lt_of_lt_of_le (EReal.bot_lt_coe (-B_bound)) hbot
      obtain ⟨y, hyOpt, hyEq⟩ := hSlater.exists_isDualOptimal_of_bot_lt_primalOptVal hfin
      let Y : Matrix ι ι ℝ := y.fst.toMatrix
      let gam_raw : ℝ := y.snd
      have h_adj (x : WithLp 2 (Matrix.SymmFrobenius (ι ⊕ ι) × EuclideanSpace ℝ Unit)) :
          inner ℝ (A.adjoint y) x =
            (Matrix.fromBlocks Y (-(gam_raw • (1 : Matrix ι ι ℝ)))
              (-(gam_raw • (1 : Matrix ι ι ℝ))) (gam_raw • (1 : Matrix ι ι ℝ)) *
              x.fst.toMatrix).trace +
            gam_raw * x.snd.ofLp () := by
        rw [ContinuousLinearMap.adjoint_inner_left, WithLp.prod_inner_apply]
        have hfst : inner ℝ y.ofLp.1 (A x).ofLp.1 =
            (Y * x.fst.toMatrix.submatrix Sum.inl Sum.inl).trace := by
          change inner ℝ y.fst (A x).fst = _
          rw [Matrix.SymmFrobenius.inner_eq_trace_mul]; rfl
        have hsnd : inner ℝ y.ofLp.2 (A x).ofLp.2 =
            gam_raw * ((x.fst.toMatrix.submatrix Sum.inr Sum.inr).trace -
              (x.fst.toMatrix.submatrix Sum.inl Sum.inr).trace -
              (x.fst.toMatrix.submatrix Sum.inr Sum.inl).trace + x.snd.ofLp ()) := by
          change inner ℝ y.snd (A x).snd = _
          simp [A, gelbrichPrimalMap, gam_raw, mul_comm]
        rw [hfst, hsnd]
        let X11 := x.fst.toMatrix.submatrix Sum.inl Sum.inl
        let X12 := x.fst.toMatrix.submatrix Sum.inl Sum.inr
        let X21 := x.fst.toMatrix.submatrix Sum.inr Sum.inl
        let X22 := x.fst.toMatrix.submatrix Sum.inr Sum.inr
        have hx_blk : x.fst.toMatrix = Matrix.fromBlocks X11 X12 X21 X22 := by
          ext (i | i) (j | j) <;> rfl
        conv_rhs => rw [hx_blk, Matrix.fromBlocks_multiply, trace_fromBlocks]
        simp only [Matrix.neg_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add,
          Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]
        ring
      have hgam_nonneg : 0 ≤ -gam_raw := by
        let x0 : WithLp 2 (Matrix.SymmFrobenius (ι ⊕ ι) × EuclideanSpace ℝ Unit) :=
          WithLp.toLp 2 (0, WithLp.toLp 2 (fun _ ↦ 1))
        have hx0_mem : x0 ∈ K := ⟨(ProperCone.psdCone _).zero_mem, fun _ ↦ zero_le_one⟩
        have h0 := (ProperCone.mem_innerDual.mp hyOpt.1) hx0_mem
        have hcalc : inner ℝ x0 (c - A.adjoint y) = -gam_raw := by
          rw [inner_sub_right, real_inner_comm c x0, real_inner_comm (A.adjoint y) x0, h_adj]
          simp [x0, c, WithLp.prod_inner_apply]
        rw [hcalc] at h0
        exact h0
      have hmat_psd : (Matrix.fromBlocks (-Y) (gam_raw • (1 : Matrix ι ι ℝ))
          (gam_raw • (1 : Matrix ι ι ℝ)) (-Q - gam_raw • (1 : Matrix ι ι ℝ))).PosSemidef := by
        have hM_symm : (Matrix.fromBlocks (-Y) (gam_raw • (1 : Matrix ι ι ℝ))
            (gam_raw • (1 : Matrix ι ι ℝ)) (-Q - gam_raw • (1 : Matrix ι ι ℝ))).IsSymm := by
          have hY_symm : Y.IsSymm := y.fst.isSymm_toMatrix
          ext (i | i) (j | j)
          · simp [hY_symm.apply]
          · simp [Matrix.one_apply, eq_comm]
          · simp [Matrix.one_apply, eq_comm]
          · simp [hQ.apply, Matrix.one_apply, eq_comm]
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨Matrix.isHermitian_iff_isSymm.mpr hM_symm, fun v ↦ ?_⟩
        · let V_sf : Matrix.SymmFrobenius (ι ⊕ ι) :=
            Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 v)
          let xV : WithLp 2 (Matrix.SymmFrobenius (ι ⊕ ι) × EuclideanSpace ℝ Unit) :=
            WithLp.toLp 2 (V_sf, 0)
          have hV_mem : xV ∈ K :=
            ⟨ProperCone.outerSelf_mem_psdCone _, fun _ ↦ le_rfl⟩
          have hpair : 0 ≤ inner ℝ xV (c - A.adjoint y) :=
            (ProperCone.mem_innerDual.mp hyOpt.1) hV_mem
          have hV_calc : inner ℝ xV (c - A.adjoint y) =
              star v ⬝ᵥ Matrix.fromBlocks (-Y) (gam_raw • (1 : Matrix ι ι ℝ))
                (gam_raw • (1 : Matrix ι ι ℝ)) (-Q - gam_raw • (1 : Matrix ι ι ℝ)) *ᵥ v := by
            rw [inner_sub_right, real_inner_comm (A.adjoint y) xV, h_adj]
            have h1 : inner ℝ xV c =
                (Matrix.fromBlocks 0 0 0 (-Q) * V_sf.toMatrix).trace := by
              rw [real_inner_comm, WithLp.prod_inner_apply]
              have h1a : inner ℝ c.ofLp.1 xV.ofLp.1 =
                  (Matrix.fromBlocks 0 0 0 (-Q) * V_sf.toMatrix).trace := by
                change inner ℝ (symmBlock₂₂ (-Q_sf)) V_sf = _
                rw [Matrix.SymmFrobenius.inner_eq_trace_mul]; rfl
              have h1b : inner ℝ c.ofLp.2 xV.ofLp.2 = 0 := by
                change inner ℝ (0 : EuclideanSpace ℝ Unit) (0 : EuclideanSpace ℝ Unit) = 0
                exact inner_zero_left _
              rw [h1a, h1b, add_zero]
            have h2 : (Matrix.fromBlocks (-Y) (gam_raw • (1 : Matrix ι ι ℝ))
                  (gam_raw • (1 : Matrix ι ι ℝ)) (-Q - gam_raw • (1 : Matrix ι ι ℝ)) *
                V_sf.toMatrix).trace =
                (Matrix.fromBlocks 0 0 0 (-Q) * V_sf.toMatrix).trace -
                (Matrix.fromBlocks Y (-(gam_raw • (1 : Matrix ι ι ℝ)))
                  (-(gam_raw • (1 : Matrix ι ι ℝ))) (gam_raw • (1 : Matrix ι ι ℝ)) *
                  V_sf.toMatrix).trace := by
              rw [← Matrix.trace_sub, ← Matrix.sub_mul]
              congr 2
              ext (i | i) (j | j) <;> simp [sub_eq_add_neg]
            have h3 : (Matrix.fromBlocks (-Y) (gam_raw • (1 : Matrix ι ι ℝ))
                  (gam_raw • (1 : Matrix ι ι ℝ)) (-Q - gam_raw • (1 : Matrix ι ι ℝ)) *
                V_sf.toMatrix).trace =
                star v ⬝ᵥ Matrix.fromBlocks (-Y) (gam_raw • (1 : Matrix ι ι ℝ))
                  (gam_raw • (1 : Matrix ι ι ℝ)) (-Q - gam_raw • (1 : Matrix ι ι ℝ)) *ᵥ v := by
              let M_sf := Matrix.SymmFrobenius.ofIsSymm _ hM_symm
              rw [show Matrix.fromBlocks (-Y) (gam_raw • (1 : Matrix ι ι ℝ))
                    (gam_raw • (1 : Matrix ι ι ℝ)) (-Q - gam_raw • (1 : Matrix ι ι ℝ)) =
                  M_sf.toMatrix from rfl,
                ← Matrix.SymmFrobenius.inner_eq_trace_mul,
                Matrix.SymmFrobenius.inner_outerSelf_right M_sf (WithLp.toLp 2 v),
                WithLp.ofLp_toLp, star_trivial]
            dsimp only [xV] at h1 ⊢
            rw [show (WithLp.toLp 2 (V_sf, (0 : EuclideanSpace ℝ Unit))).fst = V_sf from rfl,
              show (WithLp.toLp 2 (V_sf, (0 : EuclideanSpace ℝ Unit))).snd.ofLp () = 0 from rfl,
              mul_zero, add_zero]
            linarith
          rwa [← hV_calc]
      let gam : ℝ := -gam_raw
      let L : Matrix ι ι ℝ := CFC.sqrt S
      have hL_symm : Lᵀ = L := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
      have hL_sq : L * L = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
      let Z : Matrix ι ι ℝ := L * (-Y) * L
      refine ⟨gam, Z, hgam_nonneg, ?_, ?_, ?_⟩
      · have hC_psd : (Matrix.fromBlocks L 0 0 1 *
            Matrix.fromBlocks (-Y) (gam_raw • (1 : Matrix ι ι ℝ))
              (gam_raw • (1 : Matrix ι ι ℝ)) (-Q - gam_raw • (1 : Matrix ι ι ℝ)) *
            (Matrix.fromBlocks L 0 0 1)ᵀ).PosSemidef := by
          simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
            hmat_psd.mul_mul_conjTranspose_same (Matrix.fromBlocks L 0 0 1)
        have hbt : (Matrix.fromBlocks L 0 0 (1 : Matrix ι ι ℝ))ᵀ = Matrix.fromBlocks L 0 0 1 := by
          ext (i | i) (j | j)
          · exact congrFun (congrFun hL_symm i) j
          · simp
          · simp
          · simp [Matrix.one_apply, eq_comm]
        have hZ_sub := hC_psd.submatrix Sum.inl
        convert hZ_sub using 1
        rw [hbt, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
        ext i j
        simp [Z]
      · have hC_psd : (Matrix.fromBlocks (-L) 0 0 1 *
            Matrix.fromBlocks (-Y) (gam_raw • (1 : Matrix ι ι ℝ))
              (gam_raw • (1 : Matrix ι ι ℝ)) (-Q - gam_raw • (1 : Matrix ι ι ℝ)) *
            (Matrix.fromBlocks (-L) 0 0 1)ᵀ).PosSemidef := by
          simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
            hmat_psd.mul_mul_conjTranspose_same (Matrix.fromBlocks (-L) 0 0 1)
        have hbt : (Matrix.fromBlocks (-L) 0 0 (1 : Matrix ι ι ℝ))ᵀ =
            Matrix.fromBlocks (-L) 0 0 1 := by
          ext (i | i) (j | j)
          · simpa only [Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁, Matrix.neg_apply,
              neg_inj] using congrFun (congrFun hL_symm i) j
          · simp
          · simp
          · simp [Matrix.one_apply, eq_comm]
        have hC_eq : Matrix.fromBlocks (-L) 0 0 1 *
            Matrix.fromBlocks (-Y) (gam_raw • (1 : Matrix ι ι ℝ))
              (gam_raw • (1 : Matrix ι ι ℝ)) (-Q - gam_raw • (1 : Matrix ι ι ℝ)) *
            (Matrix.fromBlocks (-L) 0 0 1)ᵀ =
            Matrix.fromBlocks Z (gam • L) (gam • L) (gam • (1 : Matrix ι ι ℝ) - Q) := by
          rw [hbt, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
          congr 1 <;>
            simp [Z, gam, smul_neg, neg_smul, sub_eq_add_neg, add_comm]
        rw [hC_eq] at hC_psd
        rw [← posSemidef_submatrix_sumComm_iff]
        convert hC_psd using 1
        ext (i | i) (j | j) <;> rfl
      · have hle_primal : ((-tau : ℝ) : EReal) ≤ K.primalOptVal A b c := by
          rw [ProperCone.le_primalOptVal_iff]
          rintro z ⟨hzK, hzEq⟩
          rw [ProperCone.mem_prodLp_iff, ProperCone.mem_psdCone_iff,
            ProperCone.mem_nonnegOrthant_iff] at hzK
          have hz_eq' := congrArg (WithLp.equiv 2 (Matrix.SymmFrobenius ι × ℝ)) hzEq
          have h11 : z.fst.toMatrix.submatrix Sum.inl Sum.inl = S := by
            have h := congrArg (fun p ↦ p.fst.toMatrix) hz_eq'
            change z.fst.toMatrix.submatrix Sum.inl Sum.inl = S at h
            exact h
          have htr_eq : (z.fst.toMatrix.submatrix Sum.inr Sum.inr).trace -
              (z.fst.toMatrix.submatrix Sum.inl Sum.inr).trace -
              (z.fst.toMatrix.submatrix Sum.inr Sum.inl).trace + z.snd.ofLp () =
              rho ^ 2 - S.trace :=
            congrArg Prod.snd hz_eq'
          let Sigma := z.fst.toMatrix.submatrix Sum.inr Sum.inr
          let C := z.fst.toMatrix.submatrix Sum.inl Sum.inr
          have hCt : z.fst.toMatrix.submatrix Sum.inr Sum.inl = Cᵀ := by
            ext i j
            simpa [C] using z.fst.toMatrix_apply_comm (Sum.inr i) (Sum.inl j)
          have hX_blk : z.fst.toMatrix = Matrix.fromBlocks S C Cᵀ Sigma := by
            ext (i | i) (j | j)
            · exact congrFun (congrFun h11 i) j
            · rfl
            · exact congrFun (congrFun hCt i) j
            · rfl
          have hX_psd : (Matrix.fromBlocks S C Cᵀ Sigma).PosSemidef := hX_blk ▸ hzK.1
          have hSigma_psd : Sigma.PosSemidef := by
            convert hzK.1.submatrix Sum.inr using 1
          have hCtr := MeasureTheory.abs_trace_le_trace_sqrt_of_posSemidef_fromBlocks hX_psd
          have hC_le : C.trace ≤
              (CFC.sqrt (CFC.sqrt S * Sigma * CFC.sqrt S)).trace := (le_abs_self _).trans hCtr
          have htr_C : Cᵀ.trace = C.trace := Matrix.trace_transpose C
          have hSig_mem : Sigma ∈ gelbrichCovBall S rho := by
            refine ⟨hSigma_psd, ?_⟩
            rw [TauCeti.gaussianWassersteinSq_def]
            have hs0 : 0 ≤ z.snd.ofLp () := hzK.2 ()
            rw [hCt, htr_C] at htr_eq
            simp only [sub_zero, norm_zero, zero_pow two_ne_zero, zero_add]
            linarith
          have hQSig_le : (Q * Sigma).trace ≤ tau := hprimal Sigma hSig_mem
          have hinner : inner ℝ c z = -(Q * Sigma).trace := by
            rw [WithLp.prod_inner_apply]
            have h1 : inner ℝ c.ofLp.1 z.ofLp.1 = -(Q * Sigma).trace := by
              rw [Matrix.SymmFrobenius.inner_eq_trace_mul]
              change ((symmBlock₂₂ (-Q_sf)).toMatrix * z.fst.toMatrix).trace = -(Q * Sigma).trace
              rw [hX_blk]
              have hblk : (symmBlock₂₂ (-Q_sf)).toMatrix * Matrix.fromBlocks S C Cᵀ Sigma =
                  Matrix.fromBlocks 0 0 (-Q * Cᵀ) (-Q * Sigma) := by
                change Matrix.fromBlocks 0 0 0 (-Q) * Matrix.fromBlocks S C Cᵀ Sigma = _
                rw [Matrix.fromBlocks_multiply]
                simp
              rw [hblk, trace_fromBlocks, Matrix.trace_zero, zero_add, Matrix.neg_mul,
                Matrix.trace_neg]
            have h2 : inner ℝ c.ofLp.2 z.ofLp.2 = 0 := by
              change inner ℝ (0 : EuclideanSpace ℝ Unit) z.snd = 0
              exact inner_zero_left _
            rw [h1, h2, add_zero]
          rw [hinner]
          exact EReal.coe_le_coe_iff.mpr (by linarith)
        have hby_ge : -tau ≤ inner ℝ b y :=
          EReal.coe_le_coe_iff.mp (hle_primal.trans hyEq.symm.le)
        have hby_calc : inner ℝ b y = -(gam * (rho ^ 2 - S.trace) + Z.trace) := by
          rw [WithLp.prod_inner_apply]
          have hfst : inner ℝ b.ofLp.1 y.ofLp.1 = (S * Y).trace := by
            change inner ℝ b.fst y.fst = _
            rw [Matrix.SymmFrobenius.inner_eq_trace_mul]; rfl
          have hsnd : inner ℝ b.ofLp.2 y.ofLp.2 = (rho ^ 2 - S.trace) * gam_raw := by
            simp [b, gam_raw, mul_comm]
          have hZ_tr : Z.trace = -(S * Y).trace := by
            dsimp [Z]
            rw [Matrix.trace_mul_cycle, hL_sq, Matrix.mul_neg, Matrix.trace_neg]
          rw [hfst, hsnd, ← neg_neg (S * Y).trace, ← hZ_tr]
          dsimp [gam]
          ring
        linarith
  · rintro ⟨gam, Z, hgam, _, hLMI, htau⟩ Sigma hSigma
    exact (trace_mul_le_of_gelbrich_lmi hS.posSemidef hgam hLMI hSigma).trans htau

/-- **Strong duality for quadratic expectations over the centered Gelbrich mean–covariance
ambiguity set**: for symmetric `Q`, positive-definite `S`, `0 < rho`, and `tau : ℝ`,
`∀ ν ∈ gelbrichMeanCovAmbiguitySet 0 S rho, ∫ x, ⟪Q.toEuclideanLin x, x⟫ ∂ν ≤ tau`
holds if and only if there exist `gam ≥ 0` and `Z.PosSemidef` satisfying the dual LMI. -/
theorem forall_gelbrichMeanCovAmbiguitySet_quad_le_iff_exists_lmi {S Q : Matrix ι ι ℝ}
    (hS : S.PosDef) (hQ : Q.IsSymm) {rho : ℝ} (hrho : 0 < rho) (tau : ℝ) :
    (∀ ν ∈ gelbrichMeanCovAmbiguitySet 0 S rho, ∫ x, ⟪Q.toEuclideanLin x, x⟫ ∂ν ≤ tau) ↔
      ∃ (gam : ℝ) (Z : Matrix ι ι ℝ), 0 ≤ gam ∧ Z.PosSemidef ∧
        (Matrix.fromBlocks (gam • (1 : Matrix ι ι ℝ) - Q) (gam • CFC.sqrt S)
          (gam • CFC.sqrt S) Z).PosSemidef ∧
        gam * (rho ^ 2 - S.trace) + Z.trace ≤ tau := by
  rw [forall_gelbrichMeanCovAmbiguitySet_quad_le_iff_gelbrichCovBall,
    forall_gelbrichCovBall_trace_mul_le_iff_exists_lmi hS hQ hrho]

/-- **Auxiliary-matrix Schur-complement form of Gelbrich quadratic strong duality**:
for positive-definite `S` and `Omega`, `0 < rho`, and `tau : ℝ`,
`∀ ν ∈ gelbrichMeanCovAmbiguitySet 0 S rho, ∫ x, ⟪Omega⁻¹.toEuclideanLin x, x⟫ ∂ν ≤ tau`
holds if and only if there exist `gam ≥ 0`, symmetric `Q`, and `Z.PosSemidef` with
`(fromBlocks Q 1 1 Omega).PosSemidef`,
`(fromBlocks (gam • 1 - Q) (gam • CFC.sqrt S) (gam • CFC.sqrt S) Z).PosSemidef`, and
`gam * (rho ^ 2 - S.trace) + Z.trace ≤ tau`. -/
theorem forall_gelbrichMeanCovAmbiguitySet_inv_quad_le_iff_exists_schur_lmi
    {S Omega : Matrix ι ι ℝ} (hS : S.PosDef) (hOmega : Omega.PosDef) {rho : ℝ} (hrho : 0 < rho)
    (tau : ℝ) :
    (∀ ν ∈ gelbrichMeanCovAmbiguitySet 0 S rho,
        ∫ x, ⟪Omega⁻¹.toEuclideanLin x, x⟫ ∂ν ≤ tau) ↔
      ∃ (gam : ℝ) (Q Z : Matrix ι ι ℝ), 0 ≤ gam ∧ Q.IsSymm ∧ Z.PosSemidef ∧
        (Matrix.fromBlocks Q (1 : Matrix ι ι ℝ) (1 : Matrix ι ι ℝ) Omega).PosSemidef ∧
        (Matrix.fromBlocks (gam • (1 : Matrix ι ι ℝ) - Q) (gam • CFC.sqrt S)
          (gam • CFC.sqrt S) Z).PosSemidef ∧
        gam * (rho ^ 2 - S.trace) + Z.trace ≤ tau := by
  have hOinv_symm : (Omega⁻¹).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hOmega.inv.isHermitian
  rw [forall_gelbrichMeanCovAmbiguitySet_quad_le_iff_exists_lmi hS hOinv_symm hrho]
  constructor
  · rintro ⟨gam, Z, hgam, hZ, hLMI, htau⟩
    refine ⟨gam, Omega⁻¹, Z, hgam, hOinv_symm, hZ, ?_, hLMI, htau⟩
    rw [← neg_neg (Matrix.fromBlocks (Omega⁻¹) 1 1 Omega)]
    have hle : Matrix.fromBlocks (-Omega⁻¹) (-1) (-1) (-Omega) ≤ 0 := by
      have := (Matrix.fromBlocks_le_zero_iff_of_posDef₂₂ (-Omega⁻¹) (-1 : Matrix ι ι ℝ) hOmega).mpr
      have heq : ((-1 : Matrix ι ι ℝ)ᵀ : Matrix ι ι ℝ) = -1 := by
        rw [Matrix.transpose_neg, Matrix.transpose_one]
      have hschur : -Omega⁻¹ + (-1 : Matrix ι ι ℝ) * Omega⁻¹ * (-1 : Matrix ι ι ℝ)ᵀ ≤ 0 := by
        simp [heq]
      have hblk := this hschur
      rwa [heq] at hblk
    rw [Matrix.le_iff, zero_sub] at hle
    simpa [Matrix.fromBlocks_neg] using hle
  · rintro ⟨gam, Q, Z, hgam, hQ, hZ, hSchur, hLMI, htau⟩
    have hQge : Omega⁻¹ ≤ Q := by
      have hle : Matrix.fromBlocks (-Q) (-1 : Matrix ι ι ℝ) (-1 : Matrix ι ι ℝ) (-Omega) ≤ 0 := by
        rw [Matrix.le_iff, zero_sub]
        convert hSchur using 1
        ext (i | i) (j | j) <;> simp
      have heq : ((-1 : Matrix ι ι ℝ)ᵀ : Matrix ι ι ℝ) = -1 := by
        rw [Matrix.transpose_neg, Matrix.transpose_one]
      have hschur := (Matrix.fromBlocks_le_zero_iff_of_posDef₂₂ (-Q) (-1 : Matrix ι ι ℝ) hOmega).mp
        (by rwa [heq])
      rw [heq, Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul, Matrix.mul_one, neg_neg] at hschur
      exact sub_nonpos.mp (by simpa [sub_eq_add_neg, add_comm] using hschur)
    have hdiff : (Matrix.fromBlocks (Q - Omega⁻¹) (0 : Matrix ι ι ℝ) 0 0).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x ↦ ?_⟩
      · rw [Matrix.isHermitian_iff_isSymm]
        ext a b
        rcases a with i | _ <;> rcases b with j | _ <;> simp [hQ.apply, hOinv_symm.apply]
      · have hsub : (Q - Omega⁻¹).PosSemidef := Matrix.le_iff.mp hQge
        have hdot := hsub.dotProduct_mulVec_nonneg (fun i ↦ x (Sum.inl i))
        simpa [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type] using hdot
    refine ⟨gam, Z, hgam, hZ, ?_, htau⟩
    have hadd := hLMI.add hdiff
    convert hadd using 1
    ext (i | i) (j | j) <;> simp

end GelbrichQuadraticDuality

/-! ### 4. Non-Vacuity and Sharpness Witnesses (`Fin 2`) -/

section FinTwoWitnesses

open scoped Matrix.Norms.Frobenius in
/-- **Bures–Frobenius equality and strictness witness on `Fin 2`**:
for commuting diagonal matrices `1` and `diagonal ![4, 9]`, Bures–Wasserstein squared distance
equals the Frobenius distance between square roots (`5`), whereas for non-commuting rank-1
projectors `diagonal ![1, 0]` and `(1 / 2) • of (fun _ _ ↦ 1)` strict inequality holds
(`2 - √2 < 1`). -/
theorem bures_frobenius_strict_and_tight_fin_two :
    let S₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 9]
    let D₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let e2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
    D₁.PosSemidef ∧ e2.PosSemidef ∧
    TauCeti.gaussianWassersteinSq 0 0 S₁ S₂ = ‖CFC.sqrt S₁ - CFC.sqrt S₂‖ ^ 2 ∧
    TauCeti.gaussianWassersteinSq 0 0 D₁ e2 < ‖CFC.sqrt D₁ - CFC.sqrt e2‖ ^ 2 := by
  intro S₁ S₂ D₁ e2
  have hD₁ : D₁.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have he2 : e2.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by rw [Matrix.isHermitian_iff_isSymm]; ext i j; simp [e2], fun x ↦ ?_⟩
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, e2, Matrix.of_apply]
    nlinarith [sq_nonneg (x 0 + x 1)]
  have hsq_e2 : e2 * e2 = e2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e2, Matrix.mul_apply]
  have hsqrt_e2 : CFC.sqrt e2 = e2 := by
    conv_lhs => rw [← hsq_e2, ← pow_two]
    exact CFC.sqrt_sq e2 he2.nonneg
  have hsq_D₁ : D₁ * D₁ = D₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D₁, Matrix.mul_apply]
  have hsqrt_D₁ : CFC.sqrt D₁ = D₁ := by
    conv_lhs => rw [← hsq_D₁, ← pow_two]
    exact CFC.sqrt_sq D₁ hD₁.nonneg
  have hsqrt_S₁ : CFC.sqrt S₁ = 1 := by simp [S₁]
  have h23 : (Matrix.diagonal (![2, 3] : Fin 2 → ℝ)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hsqrt_S₂ : CFC.sqrt S₂ = Matrix.diagonal ![2, 3] := by
    have hsq : Matrix.diagonal (![2, 3] : Fin 2 → ℝ) *
        Matrix.diagonal (![2, 3] : Fin 2 → ℝ) = S₂ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S₂, Matrix.mul_apply] <;> norm_num
    conv_lhs => rw [← hsq, ← pow_two]
    exact CFC.sqrt_sq (Matrix.diagonal (![2, 3] : Fin 2 → ℝ)) h23.nonneg
  have hS₁_sq : S₁ = (1 : Matrix (Fin 2) (Fin 2) ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
    simp [S₁]
  have hS₂_sq : S₂ = (Matrix.diagonal (![2, 3] : Fin 2 → ℝ)) *
      (Matrix.diagonal (![2, 3] : Fin 2 → ℝ))ᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S₂, Matrix.mul_apply] <;> norm_num
  have heq_bw : TauCeti.gaussianWassersteinSq 0 0 S₁ S₂ = 5 := by
    conv_lhs => rw [hS₁_sq, hS₂_sq]
    rw [Matrix.gaussianWassersteinSq_zero_eq_frobenius_sub_nuclearNorm,
      Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self,
      Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self]
    have hnuc : Matrix.nuclearNorm ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
        Matrix.diagonal (![2, 3] : Fin 2 → ℝ)) = 5 := by
      rw [Matrix.transpose_one, Matrix.one_mul, Matrix.nuclearNorm_diagonal, Fin.sum_univ_two]
      norm_num
    rw [hnuc]
    simp [Matrix.trace_one, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Fin.sum_univ_two]
    norm_num
  have heq_fr : ‖CFC.sqrt S₁ - CFC.sqrt S₂‖ ^ 2 = 5 := by
    rw [hsqrt_S₁, hsqrt_S₂, Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self]
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hD₁_sq : D₁ = D₁ * D₁ᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D₁, Matrix.mul_apply]
  have he2_sq : e2 = e2 * e2ᵀ := by
    have he2t : e2ᵀ = e2 := by ext i j; simp [e2]
    rw [he2t, hsq_e2]
  have hlt_bw : TauCeti.gaussianWassersteinSq 0 0 D₁ e2 = 2 - Real.sqrt 2 := by
    conv_lhs => rw [hD₁_sq, he2_sq]
    rw [Matrix.gaussianWassersteinSq_zero_eq_frobenius_sub_nuclearNorm,
      Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self,
      Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self]
    have hnuc : Matrix.nuclearNorm (D₁ᵀ * e2) = Real.sqrt (1 / 2) := by
      rw [Matrix.nuclearNorm_eq_trace_sqrt_transpose_mul_self]
      have hprod : (D₁ᵀ * e2)ᵀ * (D₁ᵀ * e2) = (1 / 2 : ℝ) • e2 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [D₁, e2, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hprod]
      have hsq' : (Real.sqrt (1 / 2) • e2) ^ 2 = (1 / 2 : ℝ) • e2 := by
        rw [pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Real.mul_self_sqrt (by norm_num), hsq_e2]
      have hpsd' : (Real.sqrt (1 / 2) • e2).PosSemidef := he2.smul (Real.sqrt_nonneg _)
      have hsqrt' : CFC.sqrt ((1 / 2 : ℝ) • e2) = Real.sqrt (1 / 2) • e2 := by
        rw [← hsq']
        exact CFC.sqrt_sq (Real.sqrt (1 / 2) • e2) hpsd'.nonneg
      rw [hsqrt', Matrix.trace_smul, smul_eq_mul]
      simp [e2, Matrix.trace]
    rw [hnuc]
    have htrD : (D₁ᵀ * D₁).trace = 1 := by
      simp [D₁, Matrix.trace, Fin.sum_univ_two]
    have htre : (e2ᵀ * e2).trace = 1 := by
      simp [e2, Matrix.trace, Matrix.mul_apply, Function.swap]
    rw [htrD, htre]
    have hsq2 : Real.sqrt (1 / 2) = Real.sqrt 2 / 2 := by
      rw [← sq_eq_sq₀ (by positivity) (by positivity), Real.sq_sqrt (by norm_num), div_pow,
        Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hsq2]; ring
  have hlt_fr : ‖CFC.sqrt D₁ - CFC.sqrt e2‖ ^ 2 = 1 := by
    rw [hsqrt_D₁, hsqrt_e2, Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self]
    simp [D₁, e2, Matrix.trace, Matrix.mul_apply, Function.swap, Fin.sum_univ_two]; norm_num
  have hsqrt2_gt : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  refine ⟨hD₁, he2, by rw [heq_bw, heq_fr], ?_⟩
  linarith

/-- **Gelbrich quadratic strong-duality witness on `Fin 2`**: for nominal covariance `S = 1`,
quadratic matrix `Q = diagonal ![1, 0]`, and radius `rho = 1`, the dual certificate
`(gam = 2, Z = diagonal ![4, 2])` proves worst-case expectation `≤ 4`, whereas `tau = 3` fails
since `diagonal ![4, 1] ∈ gelbrichCovBall 1 1` achieves trace `4`. -/
theorem gelbrich_quadratic_duality_fin_two_witness :
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let rho : ℝ := 1
    (∀ ν ∈ gelbrichMeanCovAmbiguitySet 0 S rho, ∫ x, ⟪Q.toEuclideanLin x, x⟫ ∂ν ≤ 4) ∧
    ¬ (∀ ν ∈ gelbrichMeanCovAmbiguitySet 0 S rho, ∫ x, ⟪Q.toEuclideanLin x, x⟫ ∂ν ≤ 3) := by
  intro S Q rho
  have hS : S.PosDef := Matrix.PosDef.one
  have hQ : Q.IsSymm := Matrix.isSymm_diagonal _
  refine ⟨?_, ?_⟩
  · rw [forall_gelbrichMeanCovAmbiguitySet_quad_le_iff_exists_lmi hS hQ zero_lt_one]
    refine ⟨2, Matrix.diagonal ![4, 2], by norm_num,
      Matrix.PosSemidef.diagonal (fun i ↦ by fin_cases i <;> norm_num), ?_, ?_⟩
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x ↦ ?_⟩
      · rw [Matrix.isHermitian_iff_isSymm]
        ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [S, Q]
      · simp only [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          S, Q, Matrix.diagonal_apply, smul_eq_mul, Fin.sum_univ_two, Fin.isValue, CFC.sqrt_one]
        norm_num
        nlinarith [sq_nonneg (x (Sum.inl 0) + 2 * x (Sum.inr 0)),
          sq_nonneg (x (Sum.inl 1) + x (Sum.inr 1))]
    · simp [S, Matrix.trace_one, Matrix.trace_diagonal, Fin.sum_univ_two]; norm_num
  · intro h
    rw [forall_gelbrichMeanCovAmbiguitySet_quad_le_iff_gelbrichCovBall] at h
    let Sigma : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    have hSig_psd : Sigma.PosSemidef :=
      Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
    have hSig_mem : Sigma ∈ gelbrichCovBall S rho := by
      refine ⟨hSig_psd, ?_⟩
      have h1 : S = (1 : Matrix (Fin 2) (Fin 2) ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
        simp [S]
      have h2 : Sigma = Matrix.diagonal (![2, 1] : Fin 2 → ℝ) *
          (Matrix.diagonal (![2, 1] : Fin 2 → ℝ))ᵀ := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Sigma, Matrix.mul_apply]; norm_num
      conv_lhs => rw [h1, h2]
      rw [Matrix.gaussianWassersteinSq_zero_eq_frobenius_sub_nuclearNorm,
        Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self,
        Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self]
      have hnuc : Matrix.nuclearNorm ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
          Matrix.diagonal (![2, 1] : Fin 2 → ℝ)) = 3 := by
        rw [Matrix.transpose_one, Matrix.one_mul, Matrix.nuclearNorm_diagonal, Fin.sum_univ_two]
        norm_num
      rw [hnuc]
      simp [rho, Matrix.trace_one, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
        Matrix.trace_diagonal, Fin.sum_univ_two]; norm_num
    have hle := h Sigma hSig_mem
    simp [Q, Sigma, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two] at hle
    norm_num at hle

end FinTwoWitnesses

end ChanceConstrained

end
