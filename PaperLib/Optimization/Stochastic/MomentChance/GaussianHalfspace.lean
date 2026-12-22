module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Quantile

import PaperLib.Optimization.Conic.SymmFrobenius
import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# Gaussian Affine Halfspaces and Block-Bordered Semidefinite Duality

This module develops the exact deterministic second-order cone reformulation of affine chance
constraints under multivariate Gaussian measures and the block-bordered semidefinite programming
duality for the directional standard deviation penalty $\kappa \lVert S^{1/2} v \rVert$:

1. **Gaussian reliability index and matrix square-root geometry**: the negated standard Gaussian
   lower quantile `PaperLib.ChanceConstrained.gaussianReliabilityIndex`, its cumulative
   distribution inversion, median vanishing, sign thresholds, and strict antitonicity on
   $(0, 1)$, together with Euclidean norm and kernel characterizations of the
   positive-semidefinite matrix square root `(CFC.sqrt S).toEuclideanLin v`.
2. **Exact second-order cone equivalence for Gaussian halfspaces**: across all thresholds
   $\varepsilon \in (0, 1)$ and all positive-semidefinite covariance matrices $S$ (including
   singular covariances and zero-variance directions), the affine chance constraint
   $\gamma_{m, S}(\{\zeta : c + \langle v, \zeta \rangle \le 0\}) \ge 1 - \varepsilon$ is
   equivalent to $c + \langle v, m \rangle + \kappa_{\mathrm{G}}(\varepsilon)
   \lVert S^{1/2} v \rVert \le 0$.
3. **Block-bordered semidefinite duality, rank-one attainment, and singular sharpness**: the
   $(I \sqcup \{*\}) \times (I \sqcup \{*\})$ bordered matrix
   `PaperLib.ChanceConstrained.stdDevBorderedMatrix`, feasibility predicate
   `PaperLib.ChanceConstrained.IsStdDevSDPFeasible`, linear trace objective
   `PaperLib.ChanceConstrained.stdDevSDPObj`, weak duality for $\kappa \ge 0$, universal
   infimum identity for $\kappa > 0$, explicit rank-one optimal attainment when
   $S^{1/2} v \ne 0$ or $v = 0$ (hence unconditionally when $S$ is positive definite), and
   strict non-attainment when $S^{1/2} v = 0$ with $v \ne 0$.

## Main declarations

- `PaperLib.ChanceConstrained.gaussianReliabilityIndex`,
  `PaperLib.ChanceConstrained.cdf_neg_gaussianReliabilityIndex`,
  `PaperLib.ChanceConstrained.cdf_gaussianReliabilityIndex`,
  `PaperLib.ChanceConstrained.gaussianReliabilityIndex_inv_two`,
  `PaperLib.ChanceConstrained.gaussianReliabilityIndex_one_half`,
  `PaperLib.ChanceConstrained.gaussianReliabilityIndex_pos_iff`,
  `PaperLib.ChanceConstrained.gaussianReliabilityIndex_nonneg_iff`,
  `PaperLib.ChanceConstrained.gaussianReliabilityIndex_neg_iff`,
  `PaperLib.ChanceConstrained.strictAntiOn_gaussianReliabilityIndex`.
- `PaperLib.ChanceConstrained.norm_sqrt_toEuclideanLin_sq`,
  `PaperLib.ChanceConstrained.norm_sqrt_toEuclideanLin_eq_sqrt_inner`,
  `PaperLib.ChanceConstrained.sqrt_toEuclideanLin_eq_zero_iff`,
  `PaperLib.ChanceConstrained.sqrt_toEuclideanLin_eq_zero_iff_of_posDef`.
- `PaperLib.ChanceConstrained.multivariateGaussian_halfspace_ge_iff`.
- `PaperLib.ChanceConstrained.stdDevBorderedMatrix`,
  `PaperLib.ChanceConstrained.IsStdDevSDPFeasible`,
  `PaperLib.ChanceConstrained.stdDevSDPObj`,
  `PaperLib.ChanceConstrained.stdDevOptMatrix`,
  `PaperLib.ChanceConstrained.stdDevOptSlack`.
- `PaperLib.ChanceConstrained.mul_norm_sqrt_le_stdDevSDPObj`,
  `PaperLib.ChanceConstrained.nonempty_stdDevSDPObj_set`,
  `PaperLib.ChanceConstrained.bddBelow_stdDevSDPObj_set`,
  `PaperLib.ChanceConstrained.sInf_stdDevSDPObj_eq`,
  `PaperLib.ChanceConstrained.exists_isLeast_stdDevSDPObj_of_ne_zero_or_eq_zero`,
  `PaperLib.ChanceConstrained.exists_isLeast_stdDevSDPObj_of_posDef`,
  `PaperLib.ChanceConstrained.z_pos_and_stdDevSDPObj_pos_of_sqrt_eq_zero`,
  `PaperLib.ChanceConstrained.not_exists_stdDevSDPObj_eq_zero_of_sqrt_eq_zero`,
  `PaperLib.ChanceConstrained.sInf_eq_zero_and_not_exists_stdDevSDPObj_eq_zero_fin_two`.

## References

- Stephen P. Boyd and Lieven Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  DOI `10.1017/cbo9780511804441`.
- Giuseppe C. Calafiore and Laurent El Ghaoui, "On Distributionally Robust Chance-Constrained
  Linear Programs", *Journal of Optimization Theory and Applications*, 2006,
  DOI `10.1007/s10957-006-9084-x`.
- Alexander Shapiro, Darinka Dentcheva, and Andrzej Ruszczyński,
  *Lectures on Stochastic Programming*, Society for Industrial and Applied Mathematics, 2009,
  DOI `10.1137/1.9780898718751`.
* Yoshihiro Kanno, *Structural reliability under uncertainty in moments: distributionally-robust
  reliability-based design optimization*, arXiv:2106.08490 (2021) (source licensed under CC BY
  4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix NNReal

namespace PaperLib.ChanceConstrained

/-! ### Gaussian reliability index -/

section ReliabilityIndex

/-- The Gaussian reliability index $\kappa_{\mathrm{G}}(\varepsilon) =
-q_{\mathcal{N}(0,1)}(\varepsilon)$ at risk tolerance $\varepsilon \in \mathbb{R}$, defined as the
negated lower quantile of the standard Gaussian measure `ProbabilityTheory.gaussianReal 0 1`. -/
@[expose]
noncomputable def gaussianReliabilityIndex (ε : ℝ) : ℝ :=
  -(ProbabilityTheory.gaussianReal 0 1).quantile ε

/-- Definitional expansion of `gaussianReliabilityIndex`. -/
theorem gaussianReliabilityIndex_def (ε : ℝ) :
    gaussianReliabilityIndex ε = -(ProbabilityTheory.gaussianReal 0 1).quantile ε := rfl

private lemma continuous_cdf_gaussianReal_zero_one :
    Continuous (cdf (gaussianReal 0 1)) :=
  continuous_iff_continuousAt.mpr fun x ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0) x).continuousAt

/-- For every interior risk level `ε ∈ Set.Ioo 0 1`, the standard Gaussian cumulative distribution
function evaluated at `-gaussianReliabilityIndex ε` recovers `ε`. -/
theorem cdf_neg_gaussianReliabilityIndex {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-gaussianReliabilityIndex ε) =
      ε := by
  rw [gaussianReliabilityIndex_def, neg_neg]
  exact Measure.cdf_quantile (gaussianReal 0 1) continuous_cdf_gaussianReal_zero_one hε.1 hε.2

/-- For every interior risk level `ε ∈ Set.Ioo 0 1`, the standard Gaussian cumulative distribution
function evaluated at `gaussianReliabilityIndex ε` equals `1 - ε`. -/
theorem cdf_gaussianReliabilityIndex {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (gaussianReliabilityIndex ε) =
      1 - ε := by
  have hsymm := TauCeti.Probability.cdf_gaussianReal_zero_one_neg (-gaussianReliabilityIndex ε)
  rw [neg_neg, cdf_neg_gaussianReliabilityIndex hε] at hsymm
  exact hsymm

/-- At the median risk level `2⁻¹`, the Gaussian reliability index vanishes. -/
@[simp, grind =]
theorem gaussianReliabilityIndex_inv_two : gaussianReliabilityIndex 2⁻¹ = 0 := by
  have h12 : (2⁻¹ : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  have hcdf : cdf (gaussianReal 0 1) (-gaussianReliabilityIndex 2⁻¹) =
      cdf (gaussianReal 0 1) 0 := by
    rw [cdf_neg_gaussianReliabilityIndex h12,
      TauCeti.Probability.cdf_gaussianReal_self 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)]
    norm_num
  have hinj := (TauCeti.Probability.strictMono_cdf_gaussianReal 0
    (one_ne_zero : (1 : ℝ≥0) ≠ 0)).injective hcdf
  linarith

/-- At the median risk level `1 / 2`, the Gaussian reliability index vanishes. -/
@[grind =]
theorem gaussianReliabilityIndex_one_half : gaussianReliabilityIndex (1 / 2) = 0 := by
  simp

/-- For `ε ∈ Set.Ioo 0 1`, `gaussianReliabilityIndex ε` is strictly positive if and only if
`ε < 1 / 2`. -/
theorem gaussianReliabilityIndex_pos_iff {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    0 < gaussianReliabilityIndex ε ↔ ε < 1 / 2 := by
  have hmono := TauCeti.Probability.strictMono_cdf_gaussianReal 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  rw [← neg_lt_zero, ← hmono.lt_iff_lt, cdf_neg_gaussianReliabilityIndex hε,
    TauCeti.Probability.cdf_gaussianReal_self 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)]

/-- For `ε ∈ Set.Ioo 0 1`, `gaussianReliabilityIndex ε` is nonnegative if and only if
`ε ≤ 1 / 2`. -/
theorem gaussianReliabilityIndex_nonneg_iff {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    0 ≤ gaussianReliabilityIndex ε ↔ ε ≤ 1 / 2 := by
  have hmono := TauCeti.Probability.strictMono_cdf_gaussianReal 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  rw [← neg_nonpos, ← hmono.le_iff_le, cdf_neg_gaussianReliabilityIndex hε,
    TauCeti.Probability.cdf_gaussianReal_self 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)]

/-- For `ε ∈ Set.Ioo 0 1`, `gaussianReliabilityIndex ε` is strictly negative if and only if
`1 / 2 < ε`. -/
theorem gaussianReliabilityIndex_neg_iff {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    gaussianReliabilityIndex ε < 0 ↔ 1 / 2 < ε := by
  rw [← not_le, gaussianReliabilityIndex_nonneg_iff hε, not_le]

/-- On `Set.Ioo 0 1`, larger risk tolerances strictly decrease `gaussianReliabilityIndex`. -/
theorem gaussianReliabilityIndex_lt_gaussianReliabilityIndex {ε₁ ε₂ : ℝ}
    (h₁ : ε₁ ∈ Set.Ioo 0 1) (h₂ : ε₂ ∈ Set.Ioo 0 1) (h : ε₁ < ε₂) :
    gaussianReliabilityIndex ε₂ < gaussianReliabilityIndex ε₁ := by
  have hmono := TauCeti.Probability.strictMono_cdf_gaussianReal 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  rw [← cdf_neg_gaussianReliabilityIndex h₁, ← cdf_neg_gaussianReliabilityIndex h₂] at h
  exact neg_lt_neg_iff.mp (hmono.lt_iff_lt.mp h)

/-- `gaussianReliabilityIndex` is strictly antitone on the open unit interval `Set.Ioo 0 1`. -/
theorem strictAntiOn_gaussianReliabilityIndex :
    StrictAntiOn gaussianReliabilityIndex (Set.Ioo 0 1) :=
  fun _ h₁ _ h₂ h ↦ gaussianReliabilityIndex_lt_gaussianReliabilityIndex h₁ h₂ h

end ReliabilityIndex

/-! ### Positive-semidefinite matrix square root and directional variance -/

section MatrixSqrt

open scoped MatrixOrder RealInnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a positive-semidefinite matrix `S`, the squared Euclidean norm of
`(CFC.sqrt S).toEuclideanLin v` equals the quadratic form `⟪v, S.toEuclideanLin v⟫`. -/
theorem norm_sqrt_toEuclideanLin_sq {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (v : EuclideanSpace ℝ ι) :
    ‖(CFC.sqrt S).toEuclideanLin v‖ ^ 2 = ⟪v, S.toEuclideanLin v⟫ := by
  let R := CFC.sqrt S
  have hR : R.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian
  rw [← real_inner_self_eq_norm_sq]
  calc ⟪R.toEuclideanLin v, R.toEuclideanLin v⟫
    _ = ⟪v, LinearMap.adjoint R.toEuclideanLin (R.toEuclideanLin v)⟫ :=
        (LinearMap.adjoint_inner_right R.toEuclideanLin v (R.toEuclideanLin v)).symm
    _ = ⟪v, Rᴴ.toEuclideanLin (R.toEuclideanLin v)⟫ := by
        rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    _ = ⟪v, R.toEuclideanLin (R.toEuclideanLin v)⟫ := by rw [hR.eq]
    _ = ⟪v, (R * R).toEuclideanLin v⟫ := by simp [Matrix.toEuclideanLin]
    _ = ⟪v, S.toEuclideanLin v⟫ := by rw [CFC.sqrt_mul_sqrt_self S hS.nonneg]

/-- For a positive-semidefinite matrix `S`, the Euclidean norm of `(CFC.sqrt S).toEuclideanLin v`
equals `√⟪v, S.toEuclideanLin v⟫`. -/
theorem norm_sqrt_toEuclideanLin_eq_sqrt_inner {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (v : EuclideanSpace ℝ ι) :
    ‖(CFC.sqrt S).toEuclideanLin v‖ = √⟪v, S.toEuclideanLin v⟫ := by
  rw [← norm_sqrt_toEuclideanLin_sq hS v, Real.sqrt_sq (norm_nonneg _)]

/-- For a positive-semidefinite matrix `S`, `(CFC.sqrt S).toEuclideanLin v` vanishes if and only if
`S.toEuclideanLin v` vanishes. -/
theorem sqrt_toEuclideanLin_eq_zero_iff {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (v : EuclideanSpace ℝ ι) :
    (CFC.sqrt S).toEuclideanLin v = 0 ↔ S.toEuclideanLin v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul : S.toEuclideanLin v =
        (CFC.sqrt S).toEuclideanLin ((CFC.sqrt S).toEuclideanLin v) := by
      conv_lhs => rw [← CFC.sqrt_mul_sqrt_self S hS.nonneg]
      simp [Matrix.toEuclideanLin]
    rw [hmul, h, map_zero]
  · have hsq : ‖(CFC.sqrt S).toEuclideanLin v‖ ^ 2 = 0 := by
      rw [norm_sqrt_toEuclideanLin_sq hS v, h, inner_zero_right]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- For a positive-definite matrix `S`, `(CFC.sqrt S).toEuclideanLin v` vanishes if and only if
`v = 0`. -/
theorem sqrt_toEuclideanLin_eq_zero_iff_of_posDef {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (v : EuclideanSpace ℝ ι) :
    (CFC.sqrt S).toEuclideanLin v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun hv ↦ by rw [hv, map_zero]⟩
  by_contra hv
  have hv' : v.ofLp ≠ 0 := fun h0 ↦ hv ((WithLp.ofLp_eq_zero 2).mp h0)
  have hpos : 0 < star v.ofLp ⬝ᵥ (S *ᵥ v.ofLp) := hS.dotProduct_mulVec_pos hv'
  have hinner : ⟪v, S.toEuclideanLin v⟫ = star v.ofLp ⬝ᵥ (S *ᵥ v.ofLp) := by
    simp [PiLp.inner_apply, dotProduct, Matrix.mulVec, Matrix.toEuclideanLin, mul_comm]
  have hzero : ⟪v, S.toEuclideanLin v⟫ = 0 := by
    rw [← norm_sqrt_toEuclideanLin_sq hS.posSemidef v, h, norm_zero, sq, mul_zero]
  linarith

end MatrixSqrt

/-! ### Exact second-order cone equivalence for Gaussian affine chance constraints -/

section GaussianHalfspace

open scoped MatrixOrder RealInnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Under a multivariate Gaussian law `ProbabilityTheory.multivariateGaussian m S` with
positive-semidefinite covariance `S` and risk level `ε ∈ Set.Ioo 0 1`, the affine halfspace event
`{ζ | c + ⟪v, ζ⟫ ≤ 0}` has probability at least `1 - ε` if and only if
`c + ⟪v, m⟫ + gaussianReliabilityIndex ε * ‖(CFC.sqrt S).toEuclideanLin v‖ ≤ 0`. This holds across
singular covariance matrices and zero-variance directions. -/
theorem multivariateGaussian_halfspace_ge_iff (m v : EuclideanSpace ℝ ι) (c : ℝ)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    1 - ε ≤ (ProbabilityTheory.multivariateGaussian m S).real {ζ | c + ⟪v, ζ⟫ ≤ 0} ↔
      c + ⟪v, m⟫ + gaussianReliabilityIndex ε * ‖(CFC.sqrt S).toEuclideanLin v‖ ≤ 0 := by
  have h1ε : 1 - ε ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hε.2, sub_lt_self 1 hε.1⟩
  have hevent : {ζ : EuclideanSpace ℝ ι | c + ⟪v, ζ⟫ ≤ 0} =
      (fun ζ : EuclideanSpace ℝ ι ↦ ⟪v, ζ⟫) ⁻¹' Set.Iic (-c) := by
    ext ζ
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  let μ : Measure ℝ := (multivariateGaussian m S).map (fun ζ ↦ ⟪v, ζ⟫)
  have hreal : (multivariateGaussian m S).real {ζ | c + ⟪v, ζ⟫ ≤ 0} = cdf μ (-c) := by
    rw [hevent, cdf_eq_real, Measure.real, Measure.real,
      Measure.map_apply (by fun_prop) measurableSet_Iic]
  have hq01 : (gaussianReal 0 1).quantile (1 - ε) = gaussianReliabilityIndex ε := by
    refine Measure.quantile_eq_of_cdf_eq (gaussianReal 0 1)
      ((TauCeti.Probability.strictMono_cdf_gaussianReal 0
        (one_ne_zero : (1 : ℝ≥0) ≠ 0)).strictMonoOn _)
      (cdf_gaussianReliabilityIndex hε) h1ε
  have hqμ : μ.quantile (1 - ε) =
      ⟪v, m⟫ + gaussianReliabilityIndex ε * ‖(CFC.sqrt S).toEuclideanLin v‖ := by
    rw [EuclideanSpace.quantile_map_inner_multivariateGaussian m v hS h1ε, hq01,
      ← norm_sqrt_toEuclideanLin_eq_sqrt_inner hS v, mul_comm]
  rw [hreal, ← Measure.quantile_le_iff μ h1ε.1 h1ε.2, hqμ]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end GaussianHalfspace

/-! ### Block-bordered semidefinite dual for directional standard deviation -/

section BorderedMatrix

variable {ι : Type*}

/-- The `(ι ⊕ Unit) × (ι ⊕ Unit)` block-bordered symmetric matrix
`[[Λ, (1/2) v], [(1/2) vᵀ, z]]` associated with a matrix variable `Λ : Matrix ι ι ℝ`, direction
`v : EuclideanSpace ℝ ι`, and scalar variable `z : ℝ`. -/
@[expose]
noncomputable def stdDevBorderedMatrix (Λ : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) (z : ℝ) :
    Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  Matrix.fromBlocks Λ (Matrix.replicateCol Unit ((2⁻¹ : ℝ) • v.ofLp))
    (Matrix.replicateRow Unit ((2⁻¹ : ℝ) • v.ofLp)) (Matrix.of fun _ _ ↦ z)

/-- Definitional block representation of `stdDevBorderedMatrix`. -/
theorem stdDevBorderedMatrix_def (Λ : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) (z : ℝ) :
    stdDevBorderedMatrix Λ v z =
      Matrix.fromBlocks Λ (Matrix.replicateCol Unit ((2⁻¹ : ℝ) • v.ofLp))
        (Matrix.replicateRow Unit ((2⁻¹ : ℝ) • v.ofLp)) (Matrix.of fun _ _ ↦ z) := rfl

@[simp, grind =]
theorem stdDevBorderedMatrix_apply_inl_inl (Λ : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) (z : ℝ)
    (i j : ι) :
    stdDevBorderedMatrix Λ v z (Sum.inl i) (Sum.inl j) = Λ i j := rfl

@[simp, grind =]
theorem stdDevBorderedMatrix_apply_inl_inr (Λ : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) (z : ℝ)
    (i : ι) (u : Unit) :
    stdDevBorderedMatrix Λ v z (Sum.inl i) (Sum.inr u) = 2⁻¹ * v.ofLp i := rfl

@[simp, grind =]
theorem stdDevBorderedMatrix_apply_inr_inl (Λ : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) (z : ℝ)
    (u : Unit) (j : ι) :
    stdDevBorderedMatrix Λ v z (Sum.inr u) (Sum.inl j) = 2⁻¹ * v.ofLp j := rfl

@[simp, grind =]
theorem stdDevBorderedMatrix_apply_inr_inr (Λ : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) (z : ℝ)
    (u u' : Unit) :
    stdDevBorderedMatrix Λ v z (Sum.inr u) (Sum.inr u') = z := rfl

@[simp, grind =]
theorem submatrix_inl_stdDevBorderedMatrix (Λ : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) (z : ℝ) :
    (stdDevBorderedMatrix Λ v z).submatrix Sum.inl Sum.inl = Λ := by
  ext i j
  rfl

@[simp, grind =]
theorem stdDevBorderedMatrix_zero :
    stdDevBorderedMatrix (0 : Matrix ι ι ℝ) 0 0 = 0 := by
  ext (i | u) (j | u') <;> simp

/-- Block-bordered semidefinite feasibility of `(Λ, z)` for the directional standard deviation
along `v`, requiring `(stdDevBorderedMatrix Λ v z).PosSemidef`. -/
@[expose]
def IsStdDevSDPFeasible (v : EuclideanSpace ℝ ι) (Λ : Matrix ι ι ℝ) (z : ℝ) : Prop :=
  (stdDevBorderedMatrix Λ v z).PosSemidef

/-- Definitional characterization of `IsStdDevSDPFeasible`. -/
theorem isStdDevSDPFeasible_def (v : EuclideanSpace ℝ ι) (Λ : Matrix ι ι ℝ) (z : ℝ) :
    IsStdDevSDPFeasible v Λ z ↔ (stdDevBorderedMatrix Λ v z).PosSemidef := Iff.rfl

@[simp, grind =]
theorem isStdDevSDPFeasible_iff {v : EuclideanSpace ℝ ι} {Λ : Matrix ι ι ℝ} {z : ℝ} :
    IsStdDevSDPFeasible v Λ z ↔ (stdDevBorderedMatrix Λ v z).PosSemidef := Iff.rfl

/-- Top-left block positivity: if `IsStdDevSDPFeasible v Λ z`, then `Λ` is positive semidefinite. -/
theorem IsStdDevSDPFeasible.posSemidef_topLeft {v : EuclideanSpace ℝ ι} {Λ : Matrix ι ι ℝ} {z : ℝ}
    (h : IsStdDevSDPFeasible v Λ z) : Λ.PosSemidef := by
  simpa using h.submatrix Sum.inl

/-- Symmetry of the top-left matrix variable: if `IsStdDevSDPFeasible v Λ z`, then `Λ.IsSymm`. -/
theorem IsStdDevSDPFeasible.isSymm {v : EuclideanSpace ℝ ι} {Λ : Matrix ι ι ℝ} {z : ℝ}
    (h : IsStdDevSDPFeasible v Λ z) : Λ.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp h.posSemidef_topLeft.isHermitian

/-- Nonnegativity of the bottom-right scalar variable: if `IsStdDevSDPFeasible v Λ z`, then
`0 ≤ z`. -/
theorem IsStdDevSDPFeasible.z_nonneg {v : EuclideanSpace ℝ ι} {Λ : Matrix ι ι ℝ} {z : ℝ}
    (h : IsStdDevSDPFeasible v Λ z) : 0 ≤ z := by
  simpa using h.diag_nonneg (i := Sum.inr ())

/-- The zero pair `(0, 0)` is standard-deviation SDP feasible for the zero direction `0`. -/
theorem isStdDevSDPFeasible_zero : IsStdDevSDPFeasible (0 : EuclideanSpace ℝ ι) 0 0 := by
  simp [Matrix.PosSemidef.zero]

end BorderedMatrix

section FiniteBordered

variable {ι : Type*} [Finite ι]

omit [Finite ι] in
private lemma isStdDevSDPFeasible_smul_vecMulVec (v : EuclideanSpace ℝ ι) {α β : ℝ}
    (hαβ : α * β = 2⁻¹) :
    IsStdDevSDPFeasible v ((α ^ 2) • Matrix.vecMulVec v.ofLp v.ofLp) (β ^ 2) := by
  let w : ι ⊕ Unit → ℝ := Sum.elim (α • v.ofLp) (fun _ ↦ β)
  have heq : stdDevBorderedMatrix ((α ^ 2) • Matrix.vecMulVec v.ofLp v.ofLp) v (β ^ 2) =
      Matrix.vecMulVec w (star w) := by
    ext (i | u) (j | u')
    · simp only [stdDevBorderedMatrix_apply_inl_inl, Matrix.smul_apply, Matrix.vecMulVec_apply,
        smul_eq_mul, star_trivial, w, Sum.elim_inl, Pi.smul_apply]
      ring
    · simp only [stdDevBorderedMatrix_apply_inl_inr, Matrix.vecMulVec_apply, star_trivial, w,
        Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
      rw [← hαβ]
      ring
    · simp only [stdDevBorderedMatrix_apply_inr_inl, Matrix.vecMulVec_apply, star_trivial, w,
        Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
      rw [← hαβ]
      ring
    · simp only [stdDevBorderedMatrix_apply_inr_inr, Matrix.vecMulVec_apply, star_trivial, w,
        Sum.elim_inr, sq]
  rw [isStdDevSDPFeasible_iff, heq]
  exact Matrix.posSemidef_vecMulVec_self_star w

end FiniteBordered

section SDPObj

variable {ι : Type*} [Fintype ι]

/-- Linear semidefinite objective `(S * Λ).trace + κ ^ 2 * z` for the directional standard
deviation dual problem with covariance matrix `S` and safety factor `κ`. -/
@[expose]
def stdDevSDPObj (S : Matrix ι ι ℝ) (κ : ℝ) (Λ : Matrix ι ι ℝ) (z : ℝ) : ℝ :=
  (S * Λ).trace + κ ^ 2 * z

/-- Definitional formula for `stdDevSDPObj`. -/
theorem stdDevSDPObj_def (S : Matrix ι ι ℝ) (κ : ℝ) (Λ : Matrix ι ι ℝ) (z : ℝ) :
    stdDevSDPObj S κ Λ z = (S * Λ).trace + κ ^ 2 * z := rfl

@[simp, grind =]
theorem stdDevSDPObj_zero_right (S : Matrix ι ι ℝ) (κ : ℝ) :
    stdDevSDPObj S κ 0 0 = 0 := by
  simp [stdDevSDPObj]

@[simp, grind =]
theorem stdDevSDPObj_zero_left (κ : ℝ) (Λ : Matrix ι ι ℝ) (z : ℝ) :
    stdDevSDPObj (0 : Matrix ι ι ℝ) κ Λ z = κ ^ 2 * z := by
  simp [stdDevSDPObj]

@[simp, grind =]
theorem stdDevSDPObj_zero_kappa (S Λ : Matrix ι ι ℝ) (z : ℝ) :
    stdDevSDPObj S 0 Λ z = (S * Λ).trace := by
  simp [stdDevSDPObj]

private lemma dotProduct_stdDevBorderedMatrix_mulVec (Λ : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι)
    (z : ℝ) (a : ι → ℝ) (b : ℝ) :
    Sum.elim a (fun _ : Unit ↦ b) ⬝ᵥ
        (stdDevBorderedMatrix Λ v z *ᵥ Sum.elim a (fun _ : Unit ↦ b)) =
      a ⬝ᵥ (Λ *ᵥ a) + b * (a ⬝ᵥ v.ofLp) + b ^ 2 * z := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.univ_unique,
    PUnit.default_eq_unit, Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr,
    stdDevBorderedMatrix_apply_inl_inl, stdDevBorderedMatrix_apply_inl_inr,
    stdDevBorderedMatrix_apply_inr_inl, stdDevBorderedMatrix_apply_inr_inr, mul_add,
    Finset.sum_add_distrib]
  have hcross1 : (∑ x : ι, a x * (2⁻¹ * v.ofLp x * b)) = 2⁻¹ * b * ∑ x : ι, a x * v.ofLp x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  have hcross2 : b * ∑ x : ι, 2⁻¹ * v.ofLp x * a x = 2⁻¹ * b * ∑ x : ι, a x * v.ofLp x := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hcross1, hcross2]
  ring

/-- For every `S`, `κ`, and `v`, the set of feasible standard-deviation SDP objective values is
nonempty. -/
theorem nonempty_stdDevSDPObj_set (S : Matrix ι ι ℝ) (κ : ℝ) (v : EuclideanSpace ℝ ι) :
    {val : ℝ | ∃ (Λ : Matrix ι ι ℝ) (z : ℝ),
      IsStdDevSDPFeasible v Λ z ∧ stdDevSDPObj S κ Λ z = val}.Nonempty := by
  refine ⟨_, (2⁻¹ ^ 2 : ℝ) • Matrix.vecMulVec v.ofLp v.ofLp, 1 ^ 2,
    isStdDevSDPFeasible_smul_vecMulVec v (mul_one (2⁻¹ : ℝ)), rfl⟩

/-- Whenever `S` is positive semidefinite, the set of feasible standard-deviation SDP objective
values is bounded below (in particular, nonnegative). -/
theorem bddBelow_stdDevSDPObj_set {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (κ : ℝ)
    (v : EuclideanSpace ℝ ι) :
    BddBelow {val : ℝ | ∃ (Λ : Matrix ι ι ℝ) (z : ℝ),
      IsStdDevSDPFeasible v Λ z ∧ stdDevSDPObj S κ Λ z = val} := by
  refine ⟨0, ?_⟩
  rintro val ⟨Λ, z, hfeas, rfl⟩
  exact add_nonneg (hS.trace_mul_nonneg hfeas.posSemidef_topLeft)
    (mul_nonneg (sq_nonneg κ) hfeas.z_nonneg)

end SDPObj

section FiniteStrictPos

variable {ι : Type*} [Finite ι]

/-- For any nonzero direction `v ≠ 0`, every feasible pair `(Λ, z)` satisfying
`IsStdDevSDPFeasible v Λ z` has strictly positive bottom-right scalar `0 < z`. -/
theorem IsStdDevSDPFeasible.z_pos_of_ne_zero {v : EuclideanSpace ℝ ι} (hv : v ≠ 0)
    {Λ : Matrix ι ι ℝ} {z : ℝ} (hfeas : IsStdDevSDPFeasible v Λ z) : 0 < z := by
  classical
  cases nonempty_fintype ι
  refine lt_of_le_of_ne hfeas.z_nonneg fun hz0 ↦ ?_
  have hv' : v.ofLp ≠ 0 := fun h0 ↦ hv ((WithLp.ofLp_eq_zero 2).mp h0)
  obtain ⟨i, hi⟩ : ∃ i : ι, v.ofLp i ≠ 0 := Function.ne_iff.mp hv'
  let s : ℝ := -(Λ i i + 1) / v.ofLp i
  have hquad : 0 ≤ Sum.elim (Pi.single i (1 : ℝ)) (fun _ : Unit ↦ s) ⬝ᵥ
      (stdDevBorderedMatrix Λ v z *ᵥ Sum.elim (Pi.single i (1 : ℝ)) (fun _ : Unit ↦ s)) := by
    simpa only [star_trivial] using
      hfeas.dotProduct_mulVec_nonneg (Sum.elim (Pi.single i (1 : ℝ)) (fun _ : Unit ↦ s))
  rw [dotProduct_stdDevBorderedMatrix_mulVec, ← hz0, mul_zero, add_zero] at hquad
  have h1 : Pi.single i (1 : ℝ) ⬝ᵥ (Λ *ᵥ Pi.single i (1 : ℝ)) = Λ i i := by
    simp [Matrix.mulVec_single]
  have h2 : Pi.single i (1 : ℝ) ⬝ᵥ v.ofLp = v.ofLp i := by
    simp
  rw [h1, h2] at hquad
  have hsv : s * v.ofLp i = -(Λ i i + 1) := div_mul_cancel₀ (-(Λ i i + 1)) hi
  linarith

end FiniteStrictPos

section SDPObjStrictPos

variable {ι : Type*} [Fintype ι]

/-- For positive-semidefinite `S`, `0 < κ`, and nonzero `v ≠ 0`, every standard-deviation SDP
feasible pair `(Λ, z)` has strictly positive objective value `0 < stdDevSDPObj S κ Λ z`. -/
theorem stdDevSDPObj_pos_of_ne_zero {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {κ : ℝ} (hκ : 0 < κ)
    {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) {Λ : Matrix ι ι ℝ} {z : ℝ}
    (hfeas : IsStdDevSDPFeasible v Λ z) : 0 < stdDevSDPObj S κ Λ z :=
  add_pos_of_nonneg_of_pos (hS.trace_mul_nonneg hfeas.posSemidef_topLeft)
    (mul_pos (sq_pos_of_pos hκ) (hfeas.z_pos_of_ne_zero hv))

/-- For positive-semidefinite `S`, `0 < κ`, and nonzero `v ≠ 0`, no standard-deviation SDP feasible
pair `(Λ, z)` achieves objective value `0`. -/
theorem not_exists_stdDevSDPObj_eq_zero_of_ne_zero {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {κ : ℝ} (hκ : 0 < κ) {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) :
    ¬ ∃ (Λ : Matrix ι ι ℝ) (z : ℝ), IsStdDevSDPFeasible v Λ z ∧ stdDevSDPObj S κ Λ z = 0 := by
  rintro ⟨Λ, z, hfeas, h0⟩
  exact (stdDevSDPObj_pos_of_ne_zero hS hκ hv hfeas).ne' h0

end SDPObjStrictPos

/-! ### Block-bordered semidefinite duality, rank-one attainment, and singular sharpness -/

section SDPDuality

open scoped MatrixOrder RealInnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma trace_mul_vecMulVec_self (S : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    (S * Matrix.vecMulVec v.ofLp v.ofLp).trace = ⟪v, S.toEuclideanLin v⟫ := by
  have heq : (S.toEuclideanLin v).ofLp = S *ᵥ v.ofLp := rfl
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, heq, Matrix.mulVec, dotProduct]
  calc ∑ i : ι, ∑ j : ι, S i j * (v.ofLp j * v.ofLp i)
    _ = ∑ i : ι, ∑ j : ι, (S i j * v.ofLp j) * v.ofLp i :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i : ι, (∑ j : ι, S i j * v.ofLp j) * v.ofLp i :=
        Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm

private lemma abs_mul_norm_sqrt_le_stdDevSDPObj {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (κ : ℝ)
    {v : EuclideanSpace ℝ ι} {Λ : Matrix ι ι ℝ} {z : ℝ} (hfeas : IsStdDevSDPFeasible v Λ z) :
    |κ| * ‖(CFC.sqrt S).toEuclideanLin v‖ ≤ stdDevSDPObj S κ Λ z := by
  let u : EuclideanSpace ℝ ι := (CFC.sqrt S).toEuclideanLin v
  change |κ| * ‖u‖ ≤ (S * Λ).trace + κ ^ 2 * z
  by_cases hu0 : u = 0
  · rw [hu0, norm_zero, mul_zero]
    exact add_nonneg (hS.trace_mul_nonneg hfeas.posSemidef_topLeft)
      (mul_nonneg (sq_nonneg κ) hfeas.z_nonneg)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hu_ne : ‖u‖ ≠ 0 := hu_pos.ne'
  let R : Matrix ι ι ℝ := CFC.sqrt S
  have hR_symm : R.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian
  have hΛ_symm : Λ.IsSymm := hfeas.isSymm
  let a : ι → ι → ℝ := fun i k ↦ R i k
  let b : ι → ℝ := fun i ↦ -(|κ| / ‖u‖) * u.ofLp i
  have hsum_nonneg :
      0 ≤ ∑ i : ι, (a i ⬝ᵥ (Λ *ᵥ a i) + b i * (a i ⬝ᵥ v.ofLp) + b i ^ 2 * z) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [← dotProduct_stdDevBorderedMatrix_mulVec Λ v z (a i) (b i)]
    simpa only [star_trivial] using
      hfeas.dotProduct_mulVec_nonneg (Sum.elim (a i) (fun _ : Unit ↦ b i))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_nonneg
  have hsum1 : (∑ i : ι, a i ⬝ᵥ (Λ *ᵥ a i)) = (S * Λ).trace := by
    simp only [a, dotProduct, Matrix.mulVec, Finset.mul_sum]
    have hswap : (∑ i : ι, ∑ k : ι, ∑ l : ι, R i k * (Λ k l * R i l)) =
        ∑ k : ι, ∑ l : ι, (∑ i : ι, R k i * R i l) * Λ l k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hR_symm.apply i k, hΛ_symm.apply k l]
      ring
    rw [hswap]
    have hRR : ∀ k l : ι, (∑ i : ι, R k i * R i l) = S k l := fun k l ↦ by
      change (R * R) k l = S k l
      rw [CFC.sqrt_mul_sqrt_self S hS.nonneg]
    simp only [hRR, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hnorm_u : (∑ i : ι, u.ofLp i ^ 2) = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  have hsum2 : (∑ i : ι, b i * (a i ⬝ᵥ v.ofLp)) = -(|κ| * ‖u‖) := by
    have hav : ∀ i : ι, a i ⬝ᵥ v.ofLp = u.ofLp i := fun i ↦ rfl
    simp only [hav, b]
    calc ∑ i : ι, -(|κ| / ‖u‖) * u.ofLp i * u.ofLp i
      _ = -(|κ| / ‖u‖) * ∑ i : ι, u.ofLp i ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = -(|κ| / ‖u‖) * ‖u‖ ^ 2 := by rw [hnorm_u]
      _ = -(|κ| * ‖u‖) := by
          field_simp [hu_ne]
  have hsum3 : (∑ i : ι, b i ^ 2 * z) = κ ^ 2 * z := by
    simp only [b]
    calc ∑ i : ι, (-(|κ| / ‖u‖) * u.ofLp i) ^ 2 * z
      _ = (|κ| / ‖u‖) ^ 2 * (∑ i : ι, u.ofLp i ^ 2) * z := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (|κ| ^ 2 / ‖u‖ ^ 2) * ‖u‖ ^ 2 * z := by rw [hnorm_u, div_pow]
      _ = κ ^ 2 * z := by
          rw [sq_abs]
          field_simp [hu_ne]
  linarith

/-- **Weak block-bordered semidefinite duality**: for every positive-semidefinite covariance `S`,
nonnegative safety factor `0 ≤ κ`, and feasible pair `IsStdDevSDPFeasible v Λ z`, the objective
`stdDevSDPObj S κ Λ z` bounds `κ * ‖(CFC.sqrt S).toEuclideanLin v‖` from above. -/
theorem mul_norm_sqrt_le_stdDevSDPObj {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {κ : ℝ} (hκ : 0 ≤ κ)
    {v : EuclideanSpace ℝ ι} {Λ : Matrix ι ι ℝ} {z : ℝ} (hfeas : IsStdDevSDPFeasible v Λ z) :
    κ * ‖(CFC.sqrt S).toEuclideanLin v‖ ≤ stdDevSDPObj S κ Λ z := by
  have habs := abs_mul_norm_sqrt_le_stdDevSDPObj hS κ hfeas
  rwa [abs_of_nonneg hκ] at habs

/-- Rank-one matrix variable `(κ / (2 * ‖(CFC.sqrt S).toEuclideanLin v‖)) • (v vᵀ)` attaining the
standard-deviation SDP infimum whenever `(CFC.sqrt S).toEuclideanLin v ≠ 0` or `v = 0`. -/
@[expose]
noncomputable def stdDevOptMatrix (S : Matrix ι ι ℝ) (κ : ℝ) (v : EuclideanSpace ℝ ι) :
    Matrix ι ι ℝ :=
  (κ / (2 * ‖(CFC.sqrt S).toEuclideanLin v‖)) • Matrix.vecMulVec v.ofLp v.ofLp

/-- Definitional formula for `stdDevOptMatrix`. -/
theorem stdDevOptMatrix_def (S : Matrix ι ι ℝ) (κ : ℝ) (v : EuclideanSpace ℝ ι) :
    stdDevOptMatrix S κ v =
      (κ / (2 * ‖(CFC.sqrt S).toEuclideanLin v‖)) • Matrix.vecMulVec v.ofLp v.ofLp := rfl

@[simp, grind =]
theorem stdDevOptMatrix_zero (S : Matrix ι ι ℝ) (κ : ℝ) :
    stdDevOptMatrix S κ 0 = 0 := by
  simp [stdDevOptMatrix]

/-- Optimal bottom-right scalar variable `‖(CFC.sqrt S).toEuclideanLin v‖ / (2 * κ)` attaining the
standard-deviation SDP infimum whenever `(CFC.sqrt S).toEuclideanLin v ≠ 0` or `v = 0`. -/
@[expose]
noncomputable def stdDevOptSlack (S : Matrix ι ι ℝ) (κ : ℝ) (v : EuclideanSpace ℝ ι) : ℝ :=
  ‖(CFC.sqrt S).toEuclideanLin v‖ / (2 * κ)

/-- Definitional formula for `stdDevOptSlack`. -/
theorem stdDevOptSlack_def (S : Matrix ι ι ℝ) (κ : ℝ) (v : EuclideanSpace ℝ ι) :
    stdDevOptSlack S κ v = ‖(CFC.sqrt S).toEuclideanLin v‖ / (2 * κ) := rfl

@[simp, grind =]
theorem stdDevOptSlack_zero (S : Matrix ι ι ℝ) (κ : ℝ) :
    stdDevOptSlack S κ 0 = 0 := by
  simp [stdDevOptSlack]

/-- Feasibility of the rank-one pair `(stdDevOptMatrix S κ v, stdDevOptSlack S κ v)` whenever
`0 < κ` and `(CFC.sqrt S).toEuclideanLin v ≠ 0 ∨ v = 0`. -/
theorem isStdDevSDPFeasible_stdDevOpt (S : Matrix ι ι ℝ) {κ : ℝ} (hκ : 0 < κ)
    {v : EuclideanSpace ℝ ι} (hv : (CFC.sqrt S).toEuclideanLin v ≠ 0 ∨ v = 0) :
    IsStdDevSDPFeasible v (stdDevOptMatrix S κ v) (stdDevOptSlack S κ v) := by
  rcases hv with hu | rfl
  · let u := (CFC.sqrt S).toEuclideanLin v
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let α : ℝ := √(κ / (2 * ‖u‖))
    let β : ℝ := √(‖u‖ / (2 * κ))
    have hα_sq : α ^ 2 = κ / (2 * ‖u‖) := Real.sq_sqrt (by positivity)
    have hβ_sq : β ^ 2 = ‖u‖ / (2 * κ) := Real.sq_sqrt (by positivity)
    have hαβ : α * β = 2⁻¹ := by
      rw [← Real.sqrt_mul (by positivity)]
      have hprod : (κ / (2 * ‖u‖)) * (‖u‖ / (2 * κ)) = (2⁻¹ : ℝ) ^ 2 := by
        have hκ_ne : κ ≠ 0 := hκ.ne'
        have hu_ne : ‖u‖ ≠ 0 := hu_pos.ne'
        field_simp [hκ_ne, hu_ne]
      rw [hprod, Real.sqrt_sq (by positivity)]
    have hfeas := isStdDevSDPFeasible_smul_vecMulVec v hαβ
    rwa [hα_sq, hβ_sq] at hfeas
  · rw [stdDevOptMatrix_zero, stdDevOptSlack_zero]
    exact isStdDevSDPFeasible_zero

/-- Exact objective evaluation at `(stdDevOptMatrix S κ v, stdDevOptSlack S κ v)` whenever `S` is
positive semidefinite, `0 < κ`, and `(CFC.sqrt S).toEuclideanLin v ≠ 0 ∨ v = 0`. -/
theorem stdDevSDPObj_stdDevOpt {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {κ : ℝ} (hκ : 0 < κ)
    {v : EuclideanSpace ℝ ι} (hv : (CFC.sqrt S).toEuclideanLin v ≠ 0 ∨ v = 0) :
    stdDevSDPObj S κ (stdDevOptMatrix S κ v) (stdDevOptSlack S κ v) =
      κ * ‖(CFC.sqrt S).toEuclideanLin v‖ := by
  rcases hv with hu | rfl
  · let u := (CFC.sqrt S).toEuclideanLin v
    have hu_ne : ‖u‖ ≠ 0 := (norm_pos_iff.mpr hu).ne'
    have hκ_ne : κ ≠ 0 := hκ.ne'
    rw [stdDevSDPObj_def, stdDevOptMatrix_def, stdDevOptSlack_def, Matrix.mul_smul,
      Matrix.trace_smul, trace_mul_vecMulVec_self, ← norm_sqrt_toEuclideanLin_sq hS v,
      smul_eq_mul]
    change (κ / (2 * ‖u‖)) * ‖u‖ ^ 2 + κ ^ 2 * (‖u‖ / (2 * κ)) = κ * ‖u‖
    field_simp [hu_ne, hκ_ne]
    ring
  · simp

/-- Existence of a feasible pair `(Λ, z)` attaining objective value
`κ * ‖(CFC.sqrt S).toEuclideanLin v‖` whenever `S` is positive semidefinite, `0 < κ`, and
`(CFC.sqrt S).toEuclideanLin v ≠ 0 ∨ v = 0`. -/
theorem exists_stdDevSDPObj_eq_of_ne_zero_or_eq_zero {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {κ : ℝ} (hκ : 0 < κ) {v : EuclideanSpace ℝ ι}
    (hv : (CFC.sqrt S).toEuclideanLin v ≠ 0 ∨ v = 0) :
    ∃ (Λ : Matrix ι ι ℝ) (z : ℝ),
      IsStdDevSDPFeasible v Λ z ∧
        stdDevSDPObj S κ Λ z = κ * ‖(CFC.sqrt S).toEuclideanLin v‖ :=
  ⟨stdDevOptMatrix S κ v, stdDevOptSlack S κ v, isStdDevSDPFeasible_stdDevOpt S hκ hv,
    stdDevSDPObj_stdDevOpt hS hκ hv⟩

/-- `κ * ‖(CFC.sqrt S).toEuclideanLin v‖` is the least element of the feasible objective set
whenever `S` is positive semidefinite, `0 < κ`, and `(CFC.sqrt S).toEuclideanLin v ≠ 0 ∨ v = 0`. -/
theorem isLeast_stdDevSDPObj_of_ne_zero_or_eq_zero {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {κ : ℝ} (hκ : 0 < κ) {v : EuclideanSpace ℝ ι}
    (hv : (CFC.sqrt S).toEuclideanLin v ≠ 0 ∨ v = 0) :
    IsLeast {val : ℝ | ∃ (Λ : Matrix ι ι ℝ) (z : ℝ),
        IsStdDevSDPFeasible v Λ z ∧ stdDevSDPObj S κ Λ z = val}
      (κ * ‖(CFC.sqrt S).toEuclideanLin v‖) := by
  refine ⟨exists_stdDevSDPObj_eq_of_ne_zero_or_eq_zero hS hκ hv, ?_⟩
  rintro val ⟨Λ, z, hfeas, rfl⟩
  exact mul_norm_sqrt_le_stdDevSDPObj hS hκ.le hfeas

/-- **Rank-one SDP attainment**: whenever `S` is positive semidefinite, `0 < κ`, and
`(CFC.sqrt S).toEuclideanLin v ≠ 0 ∨ v = 0`, there exists a feasible pair attaining
`κ * ‖(CFC.sqrt S).toEuclideanLin v‖`, which is the least feasible objective value. -/
theorem exists_isLeast_stdDevSDPObj_of_ne_zero_or_eq_zero {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {κ : ℝ} (hκ : 0 < κ) {v : EuclideanSpace ℝ ι}
    (hv : (CFC.sqrt S).toEuclideanLin v ≠ 0 ∨ v = 0) :
    (∃ (Λ : Matrix ι ι ℝ) (z : ℝ),
      IsStdDevSDPFeasible v Λ z ∧
        stdDevSDPObj S κ Λ z = κ * ‖(CFC.sqrt S).toEuclideanLin v‖) ∧
      IsLeast {val : ℝ | ∃ (Λ : Matrix ι ι ℝ) (z : ℝ),
          IsStdDevSDPFeasible v Λ z ∧ stdDevSDPObj S κ Λ z = val}
        (κ * ‖(CFC.sqrt S).toEuclideanLin v‖) :=
  ⟨exists_stdDevSDPObj_eq_of_ne_zero_or_eq_zero hS hκ hv,
    isLeast_stdDevSDPObj_of_ne_zero_or_eq_zero hS hκ hv⟩

/-- Unconditional existence of an optimal feasible pair attaining
`κ * ‖(CFC.sqrt S).toEuclideanLin v‖` when `S` is positive definite and `0 < κ`. -/
theorem exists_stdDevSDPObj_eq_of_posDef {S : Matrix ι ι ℝ} (hS : S.PosDef) {κ : ℝ} (hκ : 0 < κ)
    (v : EuclideanSpace ℝ ι) :
    ∃ (Λ : Matrix ι ι ℝ) (z : ℝ),
      IsStdDevSDPFeasible v Λ z ∧
        stdDevSDPObj S κ Λ z = κ * ‖(CFC.sqrt S).toEuclideanLin v‖ := by
  have hv : (CFC.sqrt S).toEuclideanLin v ≠ 0 ∨ v = 0 := by
    by_cases h0 : v = 0
    · exact .inr h0
    · exact .inl fun hu ↦ h0 ((sqrt_toEuclideanLin_eq_zero_iff_of_posDef hS v).mp hu)
  exact exists_stdDevSDPObj_eq_of_ne_zero_or_eq_zero hS.posSemidef hκ hv

/-- Unconditional `IsLeast` attainment of `κ * ‖(CFC.sqrt S).toEuclideanLin v‖` when `S` is
positive definite and `0 < κ`. -/
theorem isLeast_stdDevSDPObj_of_posDef {S : Matrix ι ι ℝ} (hS : S.PosDef) {κ : ℝ} (hκ : 0 < κ)
    (v : EuclideanSpace ℝ ι) :
    IsLeast {val : ℝ | ∃ (Λ : Matrix ι ι ℝ) (z : ℝ),
        IsStdDevSDPFeasible v Λ z ∧ stdDevSDPObj S κ Λ z = val}
      (κ * ‖(CFC.sqrt S).toEuclideanLin v‖) := by
  have hv : (CFC.sqrt S).toEuclideanLin v ≠ 0 ∨ v = 0 := by
    by_cases h0 : v = 0
    · exact .inr h0
    · exact .inl fun hu ↦ h0 ((sqrt_toEuclideanLin_eq_zero_iff_of_posDef hS v).mp hu)
  exact isLeast_stdDevSDPObj_of_ne_zero_or_eq_zero hS.posSemidef hκ hv

/-- **Unconditional SDP attainment for positive-definite covariance**: when `S` is positive
definite and `0 < κ`, every direction `v` admits a feasible pair attaining the least objective
value `κ * ‖(CFC.sqrt S).toEuclideanLin v‖`. -/
theorem exists_isLeast_stdDevSDPObj_of_posDef {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {κ : ℝ} (hκ : 0 < κ) (v : EuclideanSpace ℝ ι) :
    (∃ (Λ : Matrix ι ι ℝ) (z : ℝ),
      IsStdDevSDPFeasible v Λ z ∧
        stdDevSDPObj S κ Λ z = κ * ‖(CFC.sqrt S).toEuclideanLin v‖) ∧
      IsLeast {val : ℝ | ∃ (Λ : Matrix ι ι ℝ) (z : ℝ),
          IsStdDevSDPFeasible v Λ z ∧ stdDevSDPObj S κ Λ z = val}
        (κ * ‖(CFC.sqrt S).toEuclideanLin v‖) :=
  ⟨exists_stdDevSDPObj_eq_of_posDef hS hκ v, isLeast_stdDevSDPObj_of_posDef hS hκ v⟩

/-- **Universal block-bordered semidefinite infimum identity**: for every positive-semidefinite
covariance `S`, strictly positive `0 < κ`, and direction `v`, the infimum of `stdDevSDPObj S κ Λ z`
over all feasible pairs `(Λ, z)` equals `κ * ‖(CFC.sqrt S).toEuclideanLin v‖`. -/
theorem sInf_stdDevSDPObj_eq {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {κ : ℝ} (hκ : 0 < κ)
    (v : EuclideanSpace ℝ ι) :
    sInf {val : ℝ | ∃ (Λ : Matrix ι ι ℝ) (z : ℝ),
        IsStdDevSDPFeasible v Λ z ∧ stdDevSDPObj S κ Λ z = val} =
      κ * ‖(CFC.sqrt S).toEuclideanLin v‖ := by
  by_cases hu : (CFC.sqrt S).toEuclideanLin v = 0
  · refine le_antisymm ?_ ?_
    · rw [hu, norm_zero, mul_zero]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      let δ : ℝ := ε / κ ^ 2
      have hδ_pos : 0 < δ := div_pos hε (sq_pos_of_pos hκ)
      let α : ℝ := (2 * √δ)⁻¹
      let β : ℝ := √δ
      have hsqrt_ne : √δ ≠ 0 := (Real.sqrt_pos.mpr hδ_pos).ne'
      have hαβ : α * β = 2⁻¹ := by
        change (2 * √δ)⁻¹ * √δ = 2⁻¹
        field_simp [hsqrt_ne]
      have hfeas := isStdDevSDPFeasible_smul_vecMulVec v hαβ
      have hSv : S.toEuclideanLin v = 0 := (sqrt_toEuclideanLin_eq_zero_iff hS v).mp hu
      have hobj : stdDevSDPObj S κ ((α ^ 2) • Matrix.vecMulVec v.ofLp v.ofLp) (β ^ 2) = ε := by
        rw [stdDevSDPObj_def, Matrix.mul_smul, Matrix.trace_smul, trace_mul_vecMulVec_self,
          hSv, inner_zero_right, smul_zero, zero_add]
        have hβ2 : β ^ 2 = δ := Real.sq_sqrt hδ_pos.le
        rw [hβ2]
        exact mul_div_cancel₀ ε (sq_pos_of_pos hκ).ne'
      exact csInf_le (bddBelow_stdDevSDPObj_set hS κ v) ⟨_, _, hfeas, hobj⟩
    · refine le_csInf (nonempty_stdDevSDPObj_set S κ v) ?_
      rintro val ⟨Λ, z, hfeas, rfl⟩
      exact mul_norm_sqrt_le_stdDevSDPObj hS hκ.le hfeas
  · exact (isLeast_stdDevSDPObj_of_ne_zero_or_eq_zero hS hκ (.inl hu)).csInf_eq

/-- **Singular strict positivity and strict duality gap**: when `S` is positive semidefinite,
`0 < κ`, `(CFC.sqrt S).toEuclideanLin v = 0`, and `v ≠ 0`, every standard-deviation SDP feasible
pair `(Λ, z)` satisfies `0 < z`, `0 < stdDevSDPObj S κ Λ z`, and the strict inequality
`κ * ‖(CFC.sqrt S).toEuclideanLin v‖ < stdDevSDPObj S κ Λ z`. -/
theorem z_pos_and_stdDevSDPObj_pos_of_sqrt_eq_zero {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {κ : ℝ} (hκ : 0 < κ) {v : EuclideanSpace ℝ ι} (hu : (CFC.sqrt S).toEuclideanLin v = 0)
    (hv : v ≠ 0) {Λ : Matrix ι ι ℝ} {z : ℝ} (hfeas : IsStdDevSDPFeasible v Λ z) :
    0 < z ∧ 0 < stdDevSDPObj S κ Λ z ∧
      κ * ‖(CFC.sqrt S).toEuclideanLin v‖ < stdDevSDPObj S κ Λ z := by
  have hz : 0 < z := hfeas.z_pos_of_ne_zero hv
  have hobj : 0 < stdDevSDPObj S κ Λ z := stdDevSDPObj_pos_of_ne_zero hS hκ hv hfeas
  refine ⟨hz, hobj, ?_⟩
  rw [hu, norm_zero, mul_zero]
  exact hobj

/-- **Singular non-attainment of `IsLeast`**: when `S` is positive semidefinite, `0 < κ`,
`(CFC.sqrt S).toEuclideanLin v = 0`, and `v ≠ 0`, the feasible standard-deviation SDP objective set
has no least element. -/
theorem not_exists_isLeast_stdDevSDPObj_of_sqrt_eq_zero {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {κ : ℝ} (hκ : 0 < κ) {v : EuclideanSpace ℝ ι} (hu : (CFC.sqrt S).toEuclideanLin v = 0)
    (hv : v ≠ 0) :
    ¬ ∃ a : ℝ, IsLeast {val : ℝ | ∃ (Λ : Matrix ι ι ℝ) (z : ℝ),
      IsStdDevSDPFeasible v Λ z ∧ stdDevSDPObj S κ Λ z = val} a := by
  rintro ⟨a, ha⟩
  have ha_eq : a = 0 := by
    have hinf := sInf_stdDevSDPObj_eq hS hκ v
    rw [hu, norm_zero, mul_zero] at hinf
    exact ha.csInf_eq.symm.trans hinf
  rw [ha_eq] at ha
  exact not_exists_stdDevSDPObj_eq_zero_of_ne_zero hS hκ hv ha.1

/-- **Singular non-attainment sharpness**: when `S` is positive semidefinite, `0 < κ`,
`(CFC.sqrt S).toEuclideanLin v = 0`, and `v ≠ 0`, no feasible pair achieves objective value `0` and
the feasible objective set has no least element. -/
theorem not_exists_stdDevSDPObj_eq_zero_of_sqrt_eq_zero {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {κ : ℝ} (hκ : 0 < κ) {v : EuclideanSpace ℝ ι} (hu : (CFC.sqrt S).toEuclideanLin v = 0)
    (hv : v ≠ 0) :
    (¬ ∃ (Λ : Matrix ι ι ℝ) (z : ℝ), IsStdDevSDPFeasible v Λ z ∧ stdDevSDPObj S κ Λ z = 0) ∧
      ¬ ∃ a : ℝ, IsLeast {val : ℝ | ∃ (Λ : Matrix ι ι ℝ) (z : ℝ),
        IsStdDevSDPFeasible v Λ z ∧ stdDevSDPObj S κ Λ z = val} a :=
  ⟨not_exists_stdDevSDPObj_eq_zero_of_ne_zero hS hκ hv,
    not_exists_isLeast_stdDevSDPObj_of_sqrt_eq_zero hS hκ hu hv⟩

/-- Concrete two-dimensional singular benchmark on `Fin 2`: for the rank-one positive-semidefinite
covariance `S = diag(1, 0)`, kernel direction `v = EuclideanSpace.single 1 1`, and `κ = 1`, the
standard-deviation SDP infimum equals `0`, yet no feasible pair achieves `0` and no least element
exists. -/
theorem sInf_eq_zero_and_not_exists_stdDevSDPObj_eq_zero_fin_two :
    sInf {val : ℝ | ∃ (Λ : Matrix (Fin 2) (Fin 2) ℝ) (z : ℝ),
        IsStdDevSDPFeasible (EuclideanSpace.single 1 1) Λ z ∧
          stdDevSDPObj (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) 1 Λ z =
            val} = 0 ∧
      (¬ ∃ (Λ : Matrix (Fin 2) (Fin 2) ℝ) (z : ℝ),
        IsStdDevSDPFeasible (EuclideanSpace.single 1 1) Λ z ∧
          stdDevSDPObj (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) 1 Λ z =
            0) ∧
      ¬ ∃ a : ℝ, IsLeast {val : ℝ | ∃ (Λ : Matrix (Fin 2) (Fin 2) ℝ) (z : ℝ),
        IsStdDevSDPFeasible (EuclideanSpace.single 1 1) Λ z ∧
          stdDevSDPObj (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) 1 Λ z =
            val} a := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 1 else 0
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hS : S.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by
    split_ifs <;> norm_num
  have hSv : S.toEuclideanLin v = 0 := by
    ext i
    fin_cases i <;> simp [S, v, Matrix.toEuclideanLin, Matrix.mulVec_diagonal]
  have hu : (CFC.sqrt S).toEuclideanLin v = 0 :=
    (sqrt_toEuclideanLin_eq_zero_iff hS v).mpr hSv
  have hv : v ≠ 0 := by
    intro h0
    have h1 : v.ofLp 1 = 0 := by rw [h0]; rfl
    simp [v] at h1
  have hinf : sInf {val : ℝ | ∃ (Λ : Matrix (Fin 2) (Fin 2) ℝ) (z : ℝ),
      IsStdDevSDPFeasible v Λ z ∧ stdDevSDPObj S 1 Λ z = val} = 0 := by
    rw [sInf_stdDevSDPObj_eq hS zero_lt_one v, hu, norm_zero, mul_zero]
  exact ⟨hinf, not_exists_stdDevSDPObj_eq_zero_of_sqrt_eq_zero hS zero_lt_one hu hv⟩

end SDPDuality

end PaperLib.ChanceConstrained
