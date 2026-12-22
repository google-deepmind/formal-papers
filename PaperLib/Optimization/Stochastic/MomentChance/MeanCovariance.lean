module

public import PaperLib.Optimization.Stochastic.MomentChance.GaussianHalfspace
public import TauCeti.Probability.Moments.Covariance.Basic
public import TauCeti.Probability.Moments.Covariance.InfiniteMeasure

import PaperLib.Probability.Moments.Cantelli
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Mean–Covariance Ambiguity Sets and the El Ghaoui–Oks–Oustry Halfspace Theorem

This module develops distributionally robust affine chance constraints over mean–covariance
ambiguity sets on finite-dimensional Euclidean spaces:

1. **Mean–covariance ambiguity set and Cantelli reliability index**: the set
   `PaperLib.ChanceConstrained.meanCovAmbiguitySet m S` of Borel probability measures `P` on
   `EuclideanSpace ℝ ι` with `MemLp id 2 P`, Bochner expectation `m`, and coordinate covariance
   matrix `TauCeti.covMatrix P = S`, together with the Cantelli reliability index
   `PaperLib.ChanceConstrained.cantelliReliabilityIndex ε = √((1 - ε) / ε)`, its positivity,
   squared inversion on `(0, 1]`, and strict antitonicity on `(0, 1)`.
2. **Nonemptiness and directional projection moments**: multivariate Gaussian membership for
   positive-semidefinite `S`, necessity of `S.PosSemidef`, the characterization
   `(meanCovAmbiguitySet m S).Nonempty ↔ S.PosSemidef`, Dirac membership at zero covariance, and
   `L^2` integrability, expectation `⟪v, m⟫`, and variance `⟪v, S.toEuclideanLin v⟫ =
   ‖(CFC.sqrt S).toEuclideanLin v‖ ^ 2` of linear projections `ζ ↦ ⟪v, ζ⟫`.
3. **Extremal two-point–Rademacher lift**: explicit finite-support probability measure
   `PaperLib.ChanceConstrained.extremalMeanCovMeasure m S w s` constructed over
   `Bool × (ι → Bool)` by combining a two-point Cantelli law along a unit direction `w` with an
   orthogonal Rademacher projection and pushing through `m + S^{1/2} ·`, proving membership in
   `meanCovAmbiguitySet m S` and upper-branch halfspace tail control `≤ s ^ 2 / (1 + s ^ 2)`.
4. **El Ghaoui–Oks–Oustry exact second-order cone reformulation and Gaussian comparison**: exact
   equivalence between worst-case halfspace satisfaction at level `1 - ε` across
   `meanCovAmbiguitySet m S` and the deterministic second-order cone inequality
   `c + ⟪v, m⟫ + cantelliReliabilityIndex ε * ‖(CFC.sqrt S).toEuclideanLin v‖ ≤ 0` for all
   positive-semidefinite `S` and `ε ∈ (0, 1)`, domination
   `gaussianReliabilityIndex ε ≤ cantelliReliabilityIndex ε`, and a concrete two-dimensional
   witness on `Fin 2` demonstrating strict conservatism over the Gaussian law at `ε = 1 / 2`.

## Main declarations

- `PaperLib.ChanceConstrained.meanCovAmbiguitySet`,
  `PaperLib.ChanceConstrained.mem_meanCovAmbiguitySet_iff`.
- `PaperLib.ChanceConstrained.cantelliReliabilityIndex`,
  `PaperLib.ChanceConstrained.cantelliReliabilityIndex_nonneg`,
  `PaperLib.ChanceConstrained.cantelliReliabilityIndex_pos`,
  `PaperLib.ChanceConstrained.cantelliReliabilityIndex_one`,
  `PaperLib.ChanceConstrained.cantelliReliabilityIndex_inv_two`,
  `PaperLib.ChanceConstrained.cantelliReliabilityIndex_one_half`,
  `PaperLib.ChanceConstrained.sq_cantelliReliabilityIndex`,
  `PaperLib.ChanceConstrained.cantelliReliabilityIndex_lt_cantelliReliabilityIndex`,
  `PaperLib.ChanceConstrained.strictAntiOn_cantelliReliabilityIndex`.
- `PaperLib.ChanceConstrained.multivariateGaussian_mem_meanCovAmbiguitySet`,
  `PaperLib.ChanceConstrained.posSemidef_of_mem_meanCovAmbiguitySet`,
  `PaperLib.ChanceConstrained.nonempty_meanCovAmbiguitySet_iff`,
  `PaperLib.ChanceConstrained.dirac_mem_meanCovAmbiguitySet_zero`,
  `PaperLib.ChanceConstrained.memLp_inner_of_mem_meanCovAmbiguitySet`,
  `PaperLib.ChanceConstrained.integral_inner_of_mem_meanCovAmbiguitySet`,
  `PaperLib.ChanceConstrained.variance_inner_of_mem_meanCovAmbiguitySet`,
  `PaperLib.ChanceConstrained.variance_inner_eq_norm_sqrt_sq_of_mem_meanCovAmbiguitySet`.
- `PaperLib.ChanceConstrained.extremalTwoPointVal`,
  `PaperLib.ChanceConstrained.rademacherSignVec`,
  `PaperLib.ChanceConstrained.extremalAtomWeight`,
  `PaperLib.ChanceConstrained.extremalLiftStdVec`,
  `PaperLib.ChanceConstrained.inner_extremalLiftStdVec`,
  `PaperLib.ChanceConstrained.extremalLiftMap`,
  `PaperLib.ChanceConstrained.extremalMeanCovMeasure`,
  `PaperLib.ChanceConstrained.extremalMeanCovMeasure_mem_meanCovAmbiguitySet`,
  `PaperLib.ChanceConstrained.extremalMeanCovMeasure_halfspace_le`.
- `PaperLib.ChanceConstrained.forall_mem_meanCovAmbiguitySet_halfspace_ge_iff`,
  `PaperLib.ChanceConstrained.gaussianReliabilityIndex_le_cantelliReliabilityIndex`,
  `PaperLib.ChanceConstrained.gaussianReliabilityIndex_lt_cantelliReliabilityIndex_of_ge_one_half`,
`PaperLib.ChanceConstrained.gaussianReliabilityIndex_one_half_lt_cantelliReliabilityIndex_one_half`,
  `PaperLib.ChanceConstrained.multivariateGaussian_halfspace_ge_and_not_forall_meanCov_fin_two`.

## References

- Dimitris Bertsimas and Ioana Popescu, "Optimal Inequalities in Probability Theory: A Convex
  Optimization Approach", *SIAM Journal on Optimization*, 2005, DOI `10.1137/s1052623401399903`.
- Stephen P. Boyd and Lieven Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  DOI `10.1017/cbo9780511804441`.
- Giuseppe C. Calafiore and Laurent El Ghaoui, "On Distributionally Robust Chance-Constrained
  Linear Programs", *Journal of Optimization Theory and Applications*, 2006,
  DOI `10.1007/s10957-006-9084-x`.
- Laurent El Ghaoui, Maksim Oks, and François Oustry, "Worst-Case Value-At-Risk and Robust
  Portfolio Optimization: A Conic Programming Approach", *Operations Research*, 2003,
  DOI `10.1287/opre.51.4.543.16101`.
- Alexander Shapiro, Darinka Dentcheva, and Andrzej Ruszczyński,
  *Lectures on Stochastic Programming*, Society for Industrial and Applied Mathematics, 2009,
  DOI `10.1137/1.9780898718751`.
* Yoshihiro Kanno, *Structural reliability under uncertainty in moments: distributionally-robust
  reliability-based design optimization*, arXiv:2106.08490 (2021) (source licensed under CC BY
  4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix MatrixOrder NNReal ProbabilityTheory RealInnerProductSpace

namespace PaperLib.ChanceConstrained

/-! ### Mean–covariance ambiguity set and Cantelli reliability index -/

section AmbiguitySetDefs

/-- The mean–covariance ambiguity set `𝒫(m, S)` of Borel probability measures `P` on
`EuclideanSpace ℝ ι` having finite second moment (`MemLp id 2 P`), Bochner expectation `m`, and
coordinate covariance matrix `TauCeti.covMatrix P = S`. -/
@[expose]
def meanCovAmbiguitySet {ι : Type*} [Fintype ι] (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    Set (Measure (EuclideanSpace ℝ ι)) :=
  {P | IsProbabilityMeasure P ∧ MemLp id 2 P ∧ (∫ ζ, ζ ∂P) = m ∧ TauCeti.covMatrix P = S}

/-- Definitional expansion of `meanCovAmbiguitySet`. -/
theorem meanCovAmbiguitySet_def {ι : Type*} [Fintype ι] (m : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) :
    meanCovAmbiguitySet m S =
      {P | IsProbabilityMeasure P ∧ MemLp id 2 P ∧ (∫ ζ, ζ ∂P) = m ∧ TauCeti.covMatrix P = S} :=
  rfl

/-- Membership in `meanCovAmbiguitySet m S` holds if and only if `P` is a probability measure with
finite second moment, expectation `m`, and covariance matrix `S`. -/
@[grind =]
theorem mem_meanCovAmbiguitySet_iff {ι : Type*} [Fintype ι] {m : EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} {P : Measure (EuclideanSpace ℝ ι)} :
    P ∈ meanCovAmbiguitySet m S ↔
      IsProbabilityMeasure P ∧ MemLp id 2 P ∧ (∫ ζ, ζ ∂P) = m ∧ TauCeti.covMatrix P = S :=
  Iff.rfl

/-- The Cantelli reliability index `κ_C(ε) = √((1 - ε) / ε)` governing exact worst-case affine
halfspace chance constraints over mean–covariance ambiguity sets. -/
@[expose]
noncomputable def cantelliReliabilityIndex (ε : ℝ) : ℝ :=
  √((1 - ε) / ε)

/-- Definitional formula for `cantelliReliabilityIndex`. -/
theorem cantelliReliabilityIndex_def (ε : ℝ) :
    cantelliReliabilityIndex ε = √((1 - ε) / ε) := rfl

/-- `cantelliReliabilityIndex ε` is nonnegative for every `ε : ℝ`. -/
theorem cantelliReliabilityIndex_nonneg (ε : ℝ) : 0 ≤ cantelliReliabilityIndex ε :=
  Real.sqrt_nonneg _

/-- For every interior risk tolerance `ε ∈ Set.Ioo 0 1`, `cantelliReliabilityIndex ε` is strictly
positive. -/
theorem cantelliReliabilityIndex_pos {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    0 < cantelliReliabilityIndex ε :=
  Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hε.2) hε.1)

/-- At unit risk tolerance `ε = 1`, `cantelliReliabilityIndex 1` vanishes. -/
@[simp, grind =]
theorem cantelliReliabilityIndex_one : cantelliReliabilityIndex 1 = 0 := by
  rw [cantelliReliabilityIndex_def]
  norm_num

/-- At the median risk tolerance `2⁻¹`, `cantelliReliabilityIndex 2⁻¹` equals `1`. -/
@[simp, grind =]
theorem cantelliReliabilityIndex_inv_two : cantelliReliabilityIndex 2⁻¹ = 1 := by
  rw [cantelliReliabilityIndex_def]
  norm_num

/-- At the median risk tolerance `1 / 2`, `cantelliReliabilityIndex (1 / 2)` equals `1`. -/
@[grind =]
theorem cantelliReliabilityIndex_one_half : cantelliReliabilityIndex (1 / 2) = 1 := by
  simp

/-- For `ε ∈ Set.Ioc 0 1`, squaring `cantelliReliabilityIndex ε` recovers `(1 - ε) / ε`. -/
theorem sq_cantelliReliabilityIndex {ε : ℝ} (hε : ε ∈ Set.Ioc 0 1) :
    cantelliReliabilityIndex ε ^ 2 = (1 - ε) / ε := by
  rw [cantelliReliabilityIndex_def]
  exact Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hε.2) hε.1.le)

/-- On `Set.Ioo 0 1`, larger risk tolerances strictly decrease `cantelliReliabilityIndex`. -/
theorem cantelliReliabilityIndex_lt_cantelliReliabilityIndex {ε₁ ε₂ : ℝ}
    (h₁ : ε₁ ∈ Set.Ioo 0 1) (h₂ : ε₂ ∈ Set.Ioo 0 1) (h : ε₁ < ε₂) :
    cantelliReliabilityIndex ε₂ < cantelliReliabilityIndex ε₁ := by
  rw [cantelliReliabilityIndex_def, cantelliReliabilityIndex_def]
  refine Real.sqrt_lt_sqrt (div_nonneg (sub_nonneg.mpr h₂.2.le) h₂.1.le) ?_
  have h1 : (1 - ε₁) / ε₁ = ε₁⁻¹ - 1 := by
    field_simp [h₁.1.ne']
  have h2 : (1 - ε₂) / ε₂ = ε₂⁻¹ - 1 := by
    field_simp [h₂.1.ne']
  rw [h1, h2]
  linarith [inv_strictAnti₀ h₁.1 h]

/-- `cantelliReliabilityIndex` is strictly antitone on the open unit interval `Set.Ioo 0 1`. -/
theorem strictAntiOn_cantelliReliabilityIndex :
    StrictAntiOn cantelliReliabilityIndex (Set.Ioo 0 1) :=
  fun _ h₁ _ h₂ h ↦ cantelliReliabilityIndex_lt_cantelliReliabilityIndex h₁ h₂ h

end AmbiguitySetDefs

/-! ### Nonemptiness and directional projection moments -/

section BasicPropsDecidableGaussian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For positive-semidefinite `S`, the multivariate Gaussian law `multivariateGaussian m S` belongs
to `meanCovAmbiguitySet m S`. -/
theorem multivariateGaussian_mem_meanCovAmbiguitySet (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    multivariateGaussian m S ∈ meanCovAmbiguitySet m S := by
  rw [mem_meanCovAmbiguitySet_iff]
  exact ⟨inferInstance, IsGaussian.memLp_two_id, integral_id_multivariateGaussian,
    TauCeti.Probability.covMatrix_multivariateGaussian m hS⟩

end BasicPropsDecidableGaussian

section BasicPropsNoDecidable

variable {ι : Type*} [Fintype ι]

/-- Every covariance matrix admitting a measure `P ∈ meanCovAmbiguitySet m S` is positive
semidefinite. -/
theorem posSemidef_of_mem_meanCovAmbiguitySet {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    {P : Measure (EuclideanSpace ℝ ι)} (hP : P ∈ meanCovAmbiguitySet m S) : S.PosSemidef := by
  rcases mem_meanCovAmbiguitySet_iff.mp hP with ⟨hprob, hLp, _, rfl⟩
  exact TauCeti.posSemidef_covMatrix P hLp

/-- `meanCovAmbiguitySet m S` is nonempty if and only if `S` is positive semidefinite. -/
@[simp, grind =]
theorem nonempty_meanCovAmbiguitySet_iff {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} :
    (meanCovAmbiguitySet m S).Nonempty ↔ S.PosSemidef := by
  classical
  exact ⟨fun ⟨_, hP⟩ ↦ posSemidef_of_mem_meanCovAmbiguitySet hP,
    fun hS ↦ ⟨_, multivariateGaussian_mem_meanCovAmbiguitySet m hS⟩⟩

/-- The Dirac measure `Measure.dirac m` belongs to `meanCovAmbiguitySet m 0`. -/
theorem dirac_mem_meanCovAmbiguitySet_zero (m : EuclideanSpace ℝ ι) :
    Measure.dirac m ∈ meanCovAmbiguitySet m 0 := by
  rw [mem_meanCovAmbiguitySet_iff]
  refine ⟨inferInstance, memLp_dirac (by simp), integral_dirac id m, ?_⟩
  ext i j
  rw [TauCeti.covMatrix_apply, covariance, integral_dirac, integral_dirac, integral_dirac,
    sub_self, zero_mul, Matrix.zero_apply]

/-- For every `P ∈ meanCovAmbiguitySet m S` and direction `v : EuclideanSpace ℝ ι`, the linear
projection `ζ ↦ ⟪v, ζ⟫` belongs to `L^2(P)`. -/
theorem memLp_inner_of_mem_meanCovAmbiguitySet {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    {P : Measure (EuclideanSpace ℝ ι)} (hP : P ∈ meanCovAmbiguitySet m S)
    (v : EuclideanSpace ℝ ι) :
    MemLp (fun ζ ↦ ⟪v, ζ⟫) 2 P :=
  (innerSL ℝ v).comp_memLp' (mem_meanCovAmbiguitySet_iff.mp hP).2.1

/-- For every `P ∈ meanCovAmbiguitySet m S` and direction `v : EuclideanSpace ℝ ι`, the expectation
of `ζ ↦ ⟪v, ζ⟫` under `P` equals `⟪v, m⟫`. -/
theorem integral_inner_of_mem_meanCovAmbiguitySet {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    {P : Measure (EuclideanSpace ℝ ι)} (hP : P ∈ meanCovAmbiguitySet m S)
    (v : EuclideanSpace ℝ ι) :
    (∫ ζ, ⟪v, ζ⟫ ∂P) = ⟪v, m⟫ := by
  rcases mem_meanCovAmbiguitySet_iff.mp hP with ⟨hprob, hLp, hmean, _⟩
  simpa [hmean] using (innerSL ℝ v).integral_comp_comm (hLp.integrable one_le_two)

end BasicPropsNoDecidable

section BasicPropsDecidableVariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For every `P ∈ meanCovAmbiguitySet m S` and direction `v : EuclideanSpace ℝ ι`, the variance of
`ζ ↦ ⟪v, ζ⟫` under `P` equals the quadratic form `⟪v, S.toEuclideanLin v⟫`. -/
theorem variance_inner_of_mem_meanCovAmbiguitySet {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    {P : Measure (EuclideanSpace ℝ ι)} (hP : P ∈ meanCovAmbiguitySet m S)
    (v : EuclideanSpace ℝ ι) :
    variance (fun ζ ↦ ⟪v, ζ⟫) P = ⟪v, S.toEuclideanLin v⟫ := by
  rcases mem_meanCovAmbiguitySet_iff.mp hP with ⟨hprob, hLp, _, rfl⟩
  rw [← covarianceBilin_self hLp v, TauCeti.covarianceBilin_eq_covMatrix P hLp v v]

/-- For every `P ∈ meanCovAmbiguitySet m S` and direction `v : EuclideanSpace ℝ ι`, the variance of
`ζ ↦ ⟪v, ζ⟫` under `P` equals `‖(CFC.sqrt S).toEuclideanLin v‖ ^ 2`. -/
theorem variance_inner_eq_norm_sqrt_sq_of_mem_meanCovAmbiguitySet {m : EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} {P : Measure (EuclideanSpace ℝ ι)} (hP : P ∈ meanCovAmbiguitySet m S)
    (v : EuclideanSpace ℝ ι) :
    variance (fun ζ ↦ ⟪v, ζ⟫) P = ‖(CFC.sqrt S).toEuclideanLin v‖ ^ 2 := by
  rw [variance_inner_of_mem_meanCovAmbiguitySet hP v,
    ← norm_sqrt_toEuclideanLin_sq (posSemidef_of_mem_meanCovAmbiguitySet hP) v]

end BasicPropsDecidableVariance

/-! ### Extremal two-point–Rademacher lift in `meanCovAmbiguitySet m S` -/

section ExtremalLiftCoords

/-- Two-point scalar random variable `ξ` on `Bool` taking value `s` at `true` and `-s⁻¹` at
`false`. -/
@[expose]
noncomputable def extremalTwoPointVal (s : ℝ) (a : Bool) : ℝ :=
  if a then s else -s⁻¹

/-- Definitional formula for `extremalTwoPointVal`. -/
theorem extremalTwoPointVal_def (s : ℝ) (a : Bool) :
    extremalTwoPointVal s a = if a then s else -s⁻¹ := rfl

@[simp, grind =]
theorem extremalTwoPointVal_true (s : ℝ) : extremalTwoPointVal s true = s := rfl

@[simp, grind =]
theorem extremalTwoPointVal_false (s : ℝ) : extremalTwoPointVal s false = -s⁻¹ := rfl

/-- Rademacher sign vector in `EuclideanSpace ℝ ι` sending `η : ι → Bool` to the `±1`-valued
vector `i ↦ if η i then 1 else -1`. -/
@[expose]
def rademacherSignVec {ι : Type*} (η : ι → Bool) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ if η i then (1 : ℝ) else -1

/-- Definitional formula for `rademacherSignVec`. -/
theorem rademacherSignVec_def {ι : Type*} (η : ι → Bool) :
    rademacherSignVec η = WithLp.toLp 2 fun i ↦ if η i then (1 : ℝ) else -1 := rfl

@[simp, grind =]
theorem rademacherSignVec_apply {ι : Type*} (η : ι → Bool) (i : ι) :
    (rademacherSignVec η).ofLp i = if η i then (1 : ℝ) else -1 := rfl

/-- Product probability weight on `Bool × (ι → Bool)` assigning mass
`((1 + s ^ 2)⁻¹` at `true`, `s ^ 2 / (1 + s ^ 2)` at `false)` times `(2⁻¹) ^ Fintype.card ι`. -/
@[expose]
noncomputable def extremalAtomWeight (ι : Type*) [Fintype ι] (s : ℝ)
    (ω : Bool × (ι → Bool)) : ℝ≥0 :=
  Real.toNNReal (if ω.1 then (1 + s ^ 2)⁻¹ else s ^ 2 / (1 + s ^ 2)) *
    (2⁻¹ : ℝ≥0) ^ Fintype.card ι

/-- Definitional formula for `extremalAtomWeight`. -/
theorem extremalAtomWeight_def {ι : Type*} [Fintype ι] (s : ℝ) (ω : Bool × (ι → Bool)) :
    extremalAtomWeight ι s ω =
      Real.toNNReal (if ω.1 then (1 + s ^ 2)⁻¹ else s ^ 2 / (1 + s ^ 2)) *
        (2⁻¹ : ℝ≥0) ^ Fintype.card ι :=
  rfl

private lemma memLp_finset_sum_smul_dirac {α X E : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [NormedAddCommGroup E] (t : Finset α) (c : α → ℝ≥0)
    (x : α → X) (f : X → E) (p : ℝ≥0∞) :
    MemLp f p (∑ a ∈ t, ((c a : ℝ≥0) : ℝ≥0∞) • Measure.dirac (x a)) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact memLp_measure_zero
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, memLp_add_measure]
    exact ⟨(memLp_dirac (by simp)).smul_measure ENNReal.coe_ne_top, ih⟩

end ExtremalLiftCoords

section ExtremalLiftStdVec

variable {ι : Type*} [Fintype ι]

/-- Standardized extremal lift vector `Z(a, η) = ξ(a) • w + (η - ⟪w, η⟫ • w)` on
`Bool × (ι → Bool)`, combining `extremalTwoPointVal s a` along `w` with the orthogonal projection
of `rademacherSignVec η` onto `wᗮ`. -/
@[expose]
noncomputable def extremalLiftStdVec (w : EuclideanSpace ℝ ι) (s : ℝ)
    (ω : Bool × (ι → Bool)) : EuclideanSpace ℝ ι :=
  extremalTwoPointVal s ω.1 • w + (rademacherSignVec ω.2 - ⟪w, rademacherSignVec ω.2⟫ • w)

/-- Definitional formula for `extremalLiftStdVec`. -/
theorem extremalLiftStdVec_def (w : EuclideanSpace ℝ ι) (s : ℝ) (ω : Bool × (ι → Bool)) :
    extremalLiftStdVec w s ω =
      extremalTwoPointVal s ω.1 • w +
        (rademacherSignVec ω.2 - ⟪w, rademacherSignVec ω.2⟫ • w) :=
  rfl

/-- For every unit vector `w` (`‖w‖ = 1`) and outcome `ω : Bool × (ι → Bool)`, the projection of
`extremalLiftStdVec w s ω` onto `w` equals `extremalTwoPointVal s ω.1`. -/
theorem inner_extremalLiftStdVec {w : EuclideanSpace ℝ ι} (hw : ‖w‖ = 1) (s : ℝ)
    (ω : Bool × (ι → Bool)) :
    ⟪w, extremalLiftStdVec w s ω⟫ = extremalTwoPointVal s ω.1 := by
  have hww : ⟪w, w⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hw, one_pow]
  rw [extremalLiftStdVec_def, inner_add_right, inner_sub_right, inner_smul_right,
    inner_smul_right, hww]
  ring

private lemma coe_extremalAtomWeight (s : ℝ) (ω : Bool × (ι → Bool)) :
    (extremalAtomWeight ι s ω : ℝ) =
      (if ω.1 then (1 + s ^ 2)⁻¹ else s ^ 2 / (1 + s ^ 2)) * (2⁻¹ : ℝ) ^ Fintype.card ι := by
  rw [extremalAtomWeight_def, NNReal.coe_mul, Real.coe_toNNReal _ (by split_ifs <;> positivity),
    NNReal.coe_pow]
  norm_num

end ExtremalLiftStdVec

section ExtremalLiftMeasure

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma sum_rademacher_uniform_const :
    (∑ _η : ι → Bool, (2⁻¹ : ℝ) ^ Fintype.card ι) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  rw [← mul_pow]
  norm_num

private lemma sum_branch_prob (s : ℝ) :
    (∑ a : Bool, if a then (1 + s ^ 2)⁻¹ else s ^ 2 / (1 + s ^ 2)) = 1 := by
  rw [Fintype.sum_bool]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  have hden : 1 + s ^ 2 ≠ 0 := by positivity
  field_simp [hden]

private lemma sum_coe_extremalAtomWeight (s : ℝ) :
    (∑ ω : Bool × (ι → Bool), (extremalAtomWeight ι s ω : ℝ)) = 1 := by
  simp_rw [coe_extremalAtomWeight]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ a : Bool,
      (∑ _η : ι → Bool,
        (if a then (1 + s ^ 2)⁻¹ else s ^ 2 / (1 + s ^ 2)) * (2⁻¹ : ℝ) ^ Fintype.card ι) =
        if a then (1 + s ^ 2)⁻¹ else s ^ 2 / (1 + s ^ 2) := fun a ↦ by
    rw [← Finset.mul_sum, sum_rademacher_uniform_const, mul_one]
  rw [Finset.sum_congr rfl fun a _ ↦ hinner a, sum_branch_prob]

private lemma sum_branch_mul_extremalTwoPointVal {s : ℝ} (hs : s ≠ 0) :
    (∑ a : Bool,
      (if a then (1 + s ^ 2)⁻¹ else s ^ 2 / (1 + s ^ 2)) * extremalTwoPointVal s a) = 0 := by
  rw [Fintype.sum_bool, extremalTwoPointVal_true, extremalTwoPointVal_false]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  have hden : 1 + s ^ 2 ≠ 0 := by positivity
  field_simp [hs, hden]
  ring

private lemma sum_branch_mul_extremalTwoPointVal_sq {s : ℝ} (hs : s ≠ 0) :
    (∑ a : Bool,
      (if a then (1 + s ^ 2)⁻¹ else s ^ 2 / (1 + s ^ 2)) * extremalTwoPointVal s a ^ 2) = 1 := by
  rw [Fintype.sum_bool, extremalTwoPointVal_true, extremalTwoPointVal_false]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  have hden : 1 + s ^ 2 ≠ 0 := by positivity
  field_simp [hs, hden]
  ring

private def flipCoordEquiv (i : ι) : (ι → Bool) ≃ (ι → Bool) where
  toFun η := Function.update η i (!η i)
  invFun η := Function.update η i (!η i)
  left_inv η := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  right_inv η := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]

private lemma sum_rademacherSignVec_coord (i : ι) :
    (∑ η : ι → Bool, (rademacherSignVec η).ofLp i) = 0 := by
  have hflip : (∑ η : ι → Bool, (rademacherSignVec η).ofLp i) =
      -(∑ η : ι → Bool, (rademacherSignVec η).ofLp i) := by
    conv_lhs => rw [← Equiv.sum_comp (flipCoordEquiv i)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    simp only [flipCoordEquiv, Equiv.coe_fn_mk, rademacherSignVec_apply, Function.update_self]
    cases η i <;> norm_num
  linarith

private lemma sum_rademacherSignVec :
    (∑ η : ι → Bool, rademacherSignVec η) = 0 := by
  ext i
  have hsum : (∑ η : ι → Bool, rademacherSignVec η).ofLp i =
      ∑ η : ι → Bool, (rademacherSignVec η).ofLp i := by
    simp
  rw [hsum, sum_rademacherSignVec_coord i]
  rfl

private lemma sum_rademacherSignVec_coord_mul (i j : ι) :
    (2⁻¹ : ℝ) ^ Fintype.card ι *
        (∑ η : ι → Bool, (rademacherSignVec η).ofLp i * (rademacherSignVec η).ofLp j) =
      if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    have hsq : ∀ η : ι → Bool,
        (rademacherSignVec η).ofLp i * (rademacherSignVec η).ofLp i = 1 := fun η ↦ by
      rw [rademacherSignVec_apply]
      cases η i <;> norm_num
    simp only [↓reduceIte, hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, nsmul_eq_mul, mul_one]
    push_cast
    rw [← mul_pow]
    norm_num
  · simp only [hij, ↓reduceIte]
    have hzero :
        (∑ η : ι → Bool, (rademacherSignVec η).ofLp i * (rademacherSignVec η).ofLp j) = 0 := by
      have hflip :
          (∑ η : ι → Bool, (rademacherSignVec η).ofLp i * (rademacherSignVec η).ofLp j) =
            -(∑ η : ι → Bool, (rademacherSignVec η).ofLp i * (rademacherSignVec η).ofLp j) := by
        conv_lhs => rw [← Equiv.sum_comp (flipCoordEquiv i)]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun η _ ↦ ?_
        have hji : j ≠ i := Ne.symm hij
        simp only [flipCoordEquiv, Equiv.coe_fn_mk, rademacherSignVec_apply, Function.update_self,
          Function.update_of_ne hji]
        cases η i <;> cases η j <;> norm_num
      linarith
    rw [hzero, mul_zero]

private lemma sum_inner_rademacherSignVec_mul (u v : EuclideanSpace ℝ ι) :
    (2⁻¹ : ℝ) ^ Fintype.card ι *
        (∑ η : ι → Bool, ⟪u, rademacherSignVec η⟫ * ⟪v, rademacherSignVec η⟫) =
      ⟪u, v⟫ := by
  have hinner : ∀ (x : EuclideanSpace ℝ ι) (η : ι → Bool),
      ⟪x, rademacherSignVec η⟫ = ∑ i : ι, x.ofLp i * (rademacherSignVec η).ofLp i := fun x η ↦ by
    simp [PiLp.inner_apply, mul_comm]
  simp_rw [hinner, Finset.sum_mul]
  have hexpand :
      (∑ η : ι → Bool, ∑ i : ι,
          (u.ofLp i * (rademacherSignVec η).ofLp i) *
            ∑ j : ι, v.ofLp j * (rademacherSignVec η).ofLp j) =
        ∑ i : ι, ∑ j : ι,
          u.ofLp i * v.ofLp j *
            ∑ η : ι → Bool, (rademacherSignVec η).ofLp i * (rademacherSignVec η).ofLp j := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr rfl fun η _ ↦ by ring
  rw [hexpand, Finset.mul_sum]
  have hdiag : ∀ i : ι,
      (2⁻¹ : ℝ) ^ Fintype.card ι *
          (∑ j : ι, u.ofLp i * v.ofLp j *
            ∑ η : ι → Bool, (rademacherSignVec η).ofLp i * (rademacherSignVec η).ofLp j) =
        u.ofLp i * v.ofLp i := fun i ↦ by
    rw [Finset.mul_sum]
    have hterm : ∀ j : ι,
        (2⁻¹ : ℝ) ^ Fintype.card ι *
            (u.ofLp i * v.ofLp j *
              ∑ η : ι → Bool, (rademacherSignVec η).ofLp i * (rademacherSignVec η).ofLp j) =
          if i = j then u.ofLp i * v.ofLp j else 0 := fun j ↦ by
      rw [← mul_left_comm (u.ofLp i * v.ofLp j), sum_rademacherSignVec_coord_mul i j]
      split_ifs <;> ring
    simp_rw [hterm]
    simp
  simp_rw [hdiag]
  simp [PiLp.inner_apply, mul_comm]

private lemma sum_extremalAtomWeight_smul_stdVec (w : EuclideanSpace ℝ ι) {s : ℝ} (hs : s ≠ 0) :
    (∑ ω : Bool × (ι → Bool), (extremalAtomWeight ι s ω : ℝ) • extremalLiftStdVec w s ω) = 0 := by
  simp_rw [coe_extremalAtomWeight, extremalLiftStdVec_def]
  rw [Fintype.sum_prod_type]
  have horth_sum :
      (∑ η : ι → Bool, (rademacherSignVec η - ⟪w, rademacherSignVec η⟫ • w)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, ← inner_sum, sum_rademacherSignVec,
      inner_zero_right, zero_smul, sub_zero]
  have hsplit : ∀ a : Bool,
      (∑ η : ι → Bool,
          ((if a then (1 + s ^ 2)⁻¹ else s ^ 2 / (1 + s ^ 2)) * (2⁻¹ : ℝ) ^ Fintype.card ι) •
            (extremalTwoPointVal s a • w +
              (rademacherSignVec η - ⟪w, rademacherSignVec η⟫ • w))) =
        ((if a then (1 + s ^ 2)⁻¹ else s ^ 2 / (1 + s ^ 2)) * extremalTwoPointVal s a) • w :=
      fun a ↦ by
    rw [← Finset.smul_sum, Finset.sum_add_distrib, horth_sum, add_zero, ← Finset.sum_smul,
      smul_smul]
    congr 1
    calc (if a then (1 + s ^ 2)⁻¹ else s ^ 2 / (1 + s ^ 2)) * (2⁻¹ : ℝ) ^ Fintype.card ι *
          ∑ _η : ι → Bool, extremalTwoPointVal s a
      _ = (if a then (1 + s ^ 2)⁻¹ else s ^ 2 / (1 + s ^ 2)) * extremalTwoPointVal s a *
            ∑ _η : ι → Bool, (2⁻¹ : ℝ) ^ Fintype.card ι := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (if a then (1 + s ^ 2)⁻¹ else s ^ 2 / (1 + s ^ 2)) * extremalTwoPointVal s a := by
          rw [sum_rademacher_uniform_const, mul_one]
  simp_rw [hsplit]
  rw [← Finset.sum_smul, sum_branch_mul_extremalTwoPointVal hs, zero_smul]

private lemma sum_extremalAtomWeight_inner_stdVec_mul {w : EuclideanSpace ℝ ι} (hw : ‖w‖ = 1)
    {s : ℝ} (hs : s ≠ 0) (x y : EuclideanSpace ℝ ι) :
    (∑ ω : Bool × (ι → Bool),
      (extremalAtomWeight ι s ω : ℝ) *
        (⟪x, extremalLiftStdVec w s ω⟫ * ⟪y, extremalLiftStdVec w s ω⟫)) =
      ⟪x, y⟫ := by
  let px : EuclideanSpace ℝ ι := x - ⟪w, x⟫ • w
  let py : EuclideanSpace ℝ ι := y - ⟪w, y⟫ • w
  have hww : ⟪w, w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
  have horth_inner : ∀ (u : EuclideanSpace ℝ ι) (η : ι → Bool),
      ⟪u, rademacherSignVec η - ⟪w, rademacherSignVec η⟫ • w⟫ =
        ⟪u - ⟪w, u⟫ • w, rademacherSignVec η⟫ := fun u η ↦ by
    rw [inner_sub_right, inner_smul_right, inner_sub_left, inner_smul_left]
    simp only [conj_trivial]
    rw [real_inner_comm u w]
    ring
  have hpxpy : ⟪px, py⟫ = ⟪x, y⟫ - ⟪x, w⟫ * ⟪y, w⟫ := by
    dsimp [px, py]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, hww]
    simp only [conj_trivial]
    rw [real_inner_comm w x, real_inner_comm w y]
    ring
  have hlin : ∀ u : EuclideanSpace ℝ ι, (∑ η : ι → Bool, ⟪u, rademacherSignVec η⟫) = 0 := fun u ↦ by
    rw [← inner_sum, sum_rademacherSignVec, inner_zero_right]
  simp_rw [coe_extremalAtomWeight, extremalLiftStdVec_def, inner_add_right, inner_smul_right,
    horth_inner x, horth_inner y]
  rw [Fintype.sum_prod_type]
  have dinner : ∀ a : Bool,
      (∑ η : ι → Bool,
        (if a then (1 + s ^ 2)⁻¹ else s ^ 2 / (1 + s ^ 2)) * (2⁻¹ : ℝ) ^ Fintype.card ι *
          ((extremalTwoPointVal s a * ⟪x, w⟫ + ⟪px, rademacherSignVec η⟫) *
            (extremalTwoPointVal s a * ⟪y, w⟫ + ⟪py, rademacherSignVec η⟫))) =
      (if a then (1 + s ^ 2)⁻¹ else s ^ 2 / (1 + s ^ 2)) * extremalTwoPointVal s a ^ 2 *
          (⟪x, w⟫ * ⟪y, w⟫) +
        (if a then (1 + s ^ 2)⁻¹ else s ^ 2 / (1 + s ^ 2)) * ⟪px, py⟫ := fun a ↦ by
    let p : ℝ := if a then (1 + s ^ 2)⁻¹ else s ^ 2 / (1 + s ^ 2)
    let c : ℝ := (2⁻¹ : ℝ) ^ Fintype.card ι
    have hrew : ∀ η : ι → Bool,
        p * c *
            ((extremalTwoPointVal s a * ⟪x, w⟫ + ⟪px, rademacherSignVec η⟫) *
              (extremalTwoPointVal s a * ⟪y, w⟫ + ⟪py, rademacherSignVec η⟫)) =
          (p * extremalTwoPointVal s a ^ 2 * (⟪x, w⟫ * ⟪y, w⟫)) * c +
            (p * c * extremalTwoPointVal s a * ⟪x, w⟫) * ⟪py, rademacherSignVec η⟫ +
            (p * c * extremalTwoPointVal s a * ⟪y, w⟫) * ⟪px, rademacherSignVec η⟫ +
            p * (c * (⟪px, rademacherSignVec η⟫ * ⟪py, rademacherSignVec η⟫)) := fun η ↦ by
      ring
    have h1 : (∑ _η : ι → Bool, (p * extremalTwoPointVal s a ^ 2 * (⟪x, w⟫ * ⟪y, w⟫)) * c) =
        p * extremalTwoPointVal s a ^ 2 * (⟪x, w⟫ * ⟪y, w⟫) := by
      rw [← Finset.mul_sum, sum_rademacher_uniform_const, mul_one]
    have h2 : (∑ η : ι → Bool,
        (p * c * extremalTwoPointVal s a * ⟪x, w⟫) * ⟪py, rademacherSignVec η⟫) = 0 := by
      rw [← Finset.mul_sum, hlin py, mul_zero]
    have h3 : (∑ η : ι → Bool,
        (p * c * extremalTwoPointVal s a * ⟪y, w⟫) * ⟪px, rademacherSignVec η⟫) = 0 := by
      rw [← Finset.mul_sum, hlin px, mul_zero]
    have h4 : (∑ η : ι → Bool,
        p * (c * (⟪px, rademacherSignVec η⟫ * ⟪py, rademacherSignVec η⟫))) = p * ⟪px, py⟫ := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, sum_inner_rademacherSignVec_mul px py]
    rw [Finset.sum_congr rfl fun η _ ↦ hrew η, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, h1, h2, h3, h4]
    ring
  rw [Finset.sum_congr rfl fun a _ ↦ dinner a, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, sum_branch_mul_extremalTwoPointVal_sq hs, sum_branch_prob s, one_mul,
    one_mul, hpxpy]
  ring

/-- Affine covariance-shaping lift map `Ψ(a, η) = m + S^{1/2} Z(a, η)` into
`EuclideanSpace ℝ ι`. -/
@[expose]
noncomputable def extremalLiftMap (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (w : EuclideanSpace ℝ ι) (s : ℝ) (ω : Bool × (ι → Bool)) : EuclideanSpace ℝ ι :=
  m + (CFC.sqrt S).toEuclideanLin (extremalLiftStdVec w s ω)

/-- Definitional formula for `extremalLiftMap`. -/
theorem extremalLiftMap_def (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (w : EuclideanSpace ℝ ι) (s : ℝ) (ω : Bool × (ι → Bool)) :
    extremalLiftMap m S w s ω =
      m + (CFC.sqrt S).toEuclideanLin (extremalLiftStdVec w s ω) :=
  rfl

/-- Explicit finitely supported probability measure on `EuclideanSpace ℝ ι` pushing the product
two-point–Rademacher weights `extremalAtomWeight ι s` through `extremalLiftMap m S w s`. -/
@[expose]
noncomputable def extremalMeanCovMeasure (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (w : EuclideanSpace ℝ ι) (s : ℝ) : Measure (EuclideanSpace ℝ ι) :=
  ∑ ω : Bool × (ι → Bool),
    ((extremalAtomWeight ι s ω : ℝ≥0) : ℝ≥0∞) • Measure.dirac (extremalLiftMap m S w s ω)

/-- Definitional expansion of `extremalMeanCovMeasure` as a finite sum of weighted Dirac masses. -/
theorem extremalMeanCovMeasure_def (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (w : EuclideanSpace ℝ ι) (s : ℝ) :
    extremalMeanCovMeasure m S w s =
      ∑ ω : Bool × (ι → Bool),
        ((extremalAtomWeight ι s ω : ℝ≥0) : ℝ≥0∞) •
          Measure.dirac (extremalLiftMap m S w s ω) :=
  rfl

/-- `extremalMeanCovMeasure m S w s` is a probability measure on `EuclideanSpace ℝ ι` for all
parameters `m`, `S`, `w`, and `s`. -/
scoped instance instIsProbabilityMeasureExtremalMeanCovMeasure (m : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) (w : EuclideanSpace ℝ ι) (s : ℝ) :
    IsProbabilityMeasure (extremalMeanCovMeasure m S w s) := by
  refine ⟨?_⟩
  rw [extremalMeanCovMeasure_def, sum_apply]
  simp only [smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
  have hnn : (∑ ω : Bool × (ι → Bool), extremalAtomWeight ι s ω) = 1 := by
    ext
    rw [NNReal.coe_sum, NNReal.coe_one]
    exact sum_coe_extremalAtomWeight s
  exact_mod_cast hnn

private lemma integral_extremalMeanCovMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (w : EuclideanSpace ℝ ι)
    (s : ℝ) (f : EuclideanSpace ℝ ι → E) :
    ∫ ζ, f ζ ∂extremalMeanCovMeasure m S w s =
      ∑ ω : Bool × (ι → Bool),
        (extremalAtomWeight ι s ω : ℝ) • f (extremalLiftMap m S w s ω) := by
  rw [extremalMeanCovMeasure_def, integral_finsetSum_measure
    (fun ω _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top)]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [integral_smul_measure, integral_dirac]
  rfl

/-- **Extremal two-point–Rademacher lift membership**: for every positive-semidefinite covariance
matrix `S`, unit direction `w` (`‖w‖ = 1`), and `0 < s`, the finite-support measure
`extremalMeanCovMeasure m S w s` belongs to `meanCovAmbiguitySet m S`. -/
theorem extremalMeanCovMeasure_mem_meanCovAmbiguitySet (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {w : EuclideanSpace ℝ ι} (hw : ‖w‖ = 1)
    {s : ℝ} (hs : 0 < s) :
    extremalMeanCovMeasure m S w s ∈ meanCovAmbiguitySet m S := by
  rw [mem_meanCovAmbiguitySet_iff]
  have hLp : MemLp id 2 (extremalMeanCovMeasure m S w s) := by
    rw [extremalMeanCovMeasure_def]
    exact memLp_finset_sum_smul_dirac Finset.univ _ _ id 2
  have hmean : (∫ ζ, ζ ∂extremalMeanCovMeasure m S w s) = m := by
    rw [integral_extremalMeanCovMeasure]
    simp_rw [extremalLiftMap_def, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
      sum_coe_extremalAtomWeight, one_smul, ← map_smul, ← map_sum,
      sum_extremalAtomWeight_smul_stdVec w hs.ne', map_zero, add_zero]
  refine ⟨inferInstance, hLp, hmean, ?_⟩
  let R : Matrix ι ι ℝ := CFC.sqrt S
  have hR_symm : R.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian
  ext i j
  rw [TauCeti.covMatrix_apply, covariance]
  have hcoord_mean : ∀ k : ι,
      (∫ ζ : EuclideanSpace ℝ ι, ζ.ofLp k ∂extremalMeanCovMeasure m S w s) = m.ofLp k := fun k ↦ by
    simpa [hmean] using
      (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm (hLp.integrable one_le_two)
  rw [hcoord_mean i, hcoord_mean j, integral_extremalMeanCovMeasure]
  let ri : EuclideanSpace ℝ ι := WithLp.toLp 2 (R i)
  let rj : EuclideanSpace ℝ ι := WithLp.toLp 2 (R j)
  have hshift : ∀ (k : ι) (ω : Bool × (ι → Bool)),
      (extremalLiftMap m S w s ω).ofLp k - m.ofLp k =
        ⟪WithLp.toLp 2 (R k), extremalLiftStdVec w s ω⟫ := fun k ω ↦ by
    rw [extremalLiftMap_def, PiLp.add_apply, add_sub_cancel_left]
    change (R *ᵥ (extremalLiftStdVec w s ω).ofLp) k =
      ⟪WithLp.toLp 2 (R k), extremalLiftStdVec w s ω⟫
    simp [Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm]
  simp_rw [hshift i, hshift j, smul_eq_mul]
  rw [sum_extremalAtomWeight_inner_stdVec_mul hw hs.ne' ri rj]
  have hrij : ⟪ri, rj⟫ = (R * R) i j := by
    simp only [ri, rj, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hR_symm.apply j k, mul_comm]
  rw [hrij, CFC.sqrt_mul_sqrt_self S hS.nonneg]

/-- **Upper-branch halfspace tail bound for `extremalMeanCovMeasure`**: when
`w = ‖(CFC.sqrt S).toEuclideanLin v‖⁻¹ • (CFC.sqrt S).toEuclideanLin v` with
`0 < ‖(CFC.sqrt S).toEuclideanLin v‖` and `0 < c + ⟪v, m⟫ + s * ‖(CFC.sqrt S).toEuclideanLin v‖`,
the upper (`true`) branch escapes the halfspace `{ζ | c + ⟪v, ζ⟫ ≤ 0}` and the halfspace
probability under `extremalMeanCovMeasure m S w s` is at most `s ^ 2 / (1 + s ^ 2)`. -/
theorem extremalMeanCovMeasure_halfspace_le (m v : EuclideanSpace ℝ ι) (c : ℝ)
    (S : Matrix ι ι ℝ) {w : EuclideanSpace ℝ ι} {s : ℝ}
    (hw : w = ‖(CFC.sqrt S).toEuclideanLin v‖⁻¹ • (CFC.sqrt S).toEuclideanLin v)
    (hu : 0 < ‖(CFC.sqrt S).toEuclideanLin v‖)
    (hc : 0 < c + ⟪v, m⟫ + s * ‖(CFC.sqrt S).toEuclideanLin v‖) :
    (extremalMeanCovMeasure m S w s).real {ζ | c + ⟪v, ζ⟫ ≤ 0} ≤ s ^ 2 / (1 + s ^ 2) := by
  let u : EuclideanSpace ℝ ι := (CFC.sqrt S).toEuclideanLin v
  let E : Set (EuclideanSpace ℝ ι) := {ζ | c + ⟪v, ζ⟫ ≤ 0}
  have hE : MeasurableSet E := measurableSet_le (by fun_prop) measurable_const
  have hw_norm : ‖w‖ = 1 := by
    rw [hw, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu), inv_mul_cancel₀ hu.ne']
  have hu_eq : u = ‖u‖ • w := by
    rw [hw, smul_smul, mul_inv_cancel₀ hu.ne', one_smul]
  let R : Matrix ι ι ℝ := CFC.sqrt S
  have hR_herm : R.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian
  have hnotMem_true : ∀ η : ι → Bool, extremalLiftMap m S w s (true, η) ∉ E := fun η ↦ by
    simp only [E, mem_ofPred_eq, not_le]
    have hadj : ⟪v, R.toEuclideanLin (extremalLiftStdVec w s (true, η))⟫ =
        ⟪u, extremalLiftStdVec w s (true, η)⟫ := by
      rw [← LinearMap.adjoint_inner_left R.toEuclideanLin _ v,
        ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hR_herm.eq]
    rw [extremalLiftMap_def, inner_add_right, hadj, hu_eq, inner_smul_left,
      inner_extremalLiftStdVec hw_norm s (true, η), extremalTwoPointVal_true]
    simp only [conj_trivial]
    linarith
  have hreal_sum :
      (extremalMeanCovMeasure m S w s).real E =
        ∑ ω : Bool × (ι → Bool),
          (extremalAtomWeight ι s ω : ℝ) * (Measure.dirac (extremalLiftMap m S w s ω)).real E := by
    rw [measureReal_def, extremalMeanCovMeasure_def, sum_apply]
    simp only [smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_sum (fun ω _ ↦ ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [ENNReal.toReal_mul, measureReal_def]
    rfl
  rw [hreal_sum, Fintype.sum_prod_type, Fintype.sum_bool]
  have htrue_zero :
      (∑ η : ι → Bool,
        (extremalAtomWeight ι s (true, η) : ℝ) *
          (Measure.dirac (extremalLiftMap m S w s (true, η))).real E) = 0 := by
    refine Finset.sum_eq_zero fun η _ ↦ ?_
    rw [measureReal_def, Measure.dirac_apply' _ hE, indicator_of_notMem (hnotMem_true η),
      ENNReal.toReal_zero, mul_zero]
  have hfalse_le :
      (∑ η : ι → Bool,
        (extremalAtomWeight ι s (false, η) : ℝ) *
          (Measure.dirac (extremalLiftMap m S w s (false, η))).real E) ≤
        s ^ 2 / (1 + s ^ 2) := by
    calc (∑ η : ι → Bool,
          (extremalAtomWeight ι s (false, η) : ℝ) *
            (Measure.dirac (extremalLiftMap m S w s (false, η))).real E)
      _ ≤ ∑ η : ι → Bool, (extremalAtomWeight ι s (false, η) : ℝ) * 1 := by
          refine Finset.sum_le_sum fun η _ ↦ mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
          have hle := measureReal_mono (subset_univ E)
            (measure_ne_top (Measure.dirac (extremalLiftMap m S w s (false, η))) univ)
          rwa [probReal_univ] at hle
      _ = s ^ 2 / (1 + s ^ 2) * ∑ _η : ι → Bool, (2⁻¹ : ℝ) ^ Fintype.card ι := by
          simp_rw [mul_one, coe_extremalAtomWeight]
          simp only [Bool.false_eq_true, ite_false]
          rw [← Finset.mul_sum]
      _ = s ^ 2 / (1 + s ^ 2) := by rw [sum_rademacher_uniform_const, mul_one]
  linarith

end ExtremalLiftMeasure

/-! ### El Ghaoui–Oks–Oustry exact halfspace theorem and strict conservatism over Gaussian laws -/

section ElGhaoui

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **El Ghaoui–Oks–Oustry Exact Mean–Covariance Halfspace Theorem**: for every
positive-semidefinite covariance matrix `S`, mean vector `m`, direction `v`, offset `c`, and risk
tolerance `ε ∈ Set.Ioo 0 1`, the affine halfspace event `{ζ | c + ⟪v, ζ⟫ ≤ 0}` has probability at
least `1 - ε` under every `P ∈ meanCovAmbiguitySet m S` if and only if
`c + ⟪v, m⟫ + cantelliReliabilityIndex ε * ‖(CFC.sqrt S).toEuclideanLin v‖ ≤ 0`. -/
theorem forall_mem_meanCovAmbiguitySet_halfspace_ge_iff (m v : EuclideanSpace ℝ ι) (c : ℝ)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    (∀ P ∈ meanCovAmbiguitySet m S, 1 - ε ≤ P.real {ζ | c + ⟪v, ζ⟫ ≤ 0}) ↔
      c + ⟪v, m⟫ + cantelliReliabilityIndex ε * ‖(CFC.sqrt S).toEuclideanLin v‖ ≤ 0 := by
  let σ : ℝ := ‖(CFC.sqrt S).toEuclideanLin v‖
  let κ : ℝ := cantelliReliabilityIndex ε
  have hσ_nn : 0 ≤ σ := norm_nonneg _
  have hκ_pos : 0 < κ := cantelliReliabilityIndex_pos hε
  have hκ_sq : κ ^ 2 = (1 - ε) / ε := sq_cantelliReliabilityIndex ⟨hε.1, hε.2.le⟩
  refine ⟨fun hall ↦ ?_, fun hsoc P hP ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    change 0 < c + ⟪v, m⟫ + κ * σ at hnot
    rcases eq_or_lt_of_le hσ_nn with hσ0 | hσ_pos
    · rw [← hσ0, mul_zero, add_zero] at hnot
      have hgauss := hall _ (multivariateGaussian_mem_meanCovAmbiguitySet m hS)
      have hle := (multivariateGaussian_halfspace_ge_iff m v c hS hε).mp hgauss
      change c + ⟪v, m⟫ + gaussianReliabilityIndex ε * σ ≤ 0 at hle
      rw [← hσ0, mul_zero, add_zero] at hle
      linarith
    · let w : EuclideanSpace ℝ ι := σ⁻¹ • (CFC.sqrt S).toEuclideanLin v
      have hw : ‖w‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hσ_pos),
          inv_mul_cancel₀ hσ_pos.ne']
      have hdiv_lt : -(c + ⟪v, m⟫) / σ < κ := by
        rw [div_lt_iff₀ hσ_pos]
        linarith
      let r : ℝ := max 0 (-(c + ⟪v, m⟫) / σ)
      let s : ℝ := (r + κ) / 2
      have hr_nn : 0 ≤ r := le_max_left _ _
      have hr_lt_κ : r < κ := max_lt hκ_pos hdiv_lt
      have hs_pos : 0 < s := by dsimp [s]; linarith
      have hr_lt_s : r < s := by dsimp [s]; linarith
      have hs_lt_κ : s < κ := by dsimp [s]; linarith
      have hdiv_lt_s : -(c + ⟪v, m⟫) / σ < s := (le_max_right 0 _).trans_lt hr_lt_s
      have hc_s : 0 < c + ⟪v, m⟫ + s * σ := by
        have h1 : -(c + ⟪v, m⟫) < s * σ := (div_lt_iff₀ hσ_pos).mp hdiv_lt_s
        linarith
      have hmem := extremalMeanCovMeasure_mem_meanCovAmbiguitySet m hS hw hs_pos
      have hge := hall _ hmem
      have hle := extremalMeanCovMeasure_halfspace_le m v c S rfl hσ_pos hc_s
      have hs2_lt : s ^ 2 < κ ^ 2 := pow_lt_pow_left₀ hs_lt_κ hs_pos.le (by norm_num)
      have htail_lt : s ^ 2 / (1 + s ^ 2) < 1 - ε := by
        have hden : 0 < 1 + s ^ 2 := by positivity
        rw [div_lt_iff₀ hden]
        have hε_mul : ε * s ^ 2 < (1 - ε) := by
          have h1 := mul_lt_mul_of_pos_left hs2_lt hε.1
          rwa [hκ_sq, mul_div_cancel₀ _ hε.1.ne'] at h1
        linarith
      linarith
  · have hprob : IsProbabilityMeasure P := (mem_meanCovAmbiguitySet_iff.mp hP).1
    let X : EuclideanSpace ℝ ι → ℝ := fun ζ ↦ ⟪v, ζ⟫
    have hX_Lp : MemLp X 2 P := memLp_inner_of_mem_meanCovAmbiguitySet hP v
    have hX_mean : P[X] = ⟪v, m⟫ := integral_inner_of_mem_meanCovAmbiguitySet hP v
    have hX_var : variance X P = σ ^ 2 :=
      variance_inner_eq_norm_sqrt_sq_of_mem_meanCovAmbiguitySet hP v
    rcases eq_or_lt_of_le hσ_nn with hσ0 | hσ_pos
    · have hc_le : c + ⟪v, m⟫ ≤ 0 := by
        change c + ⟪v, m⟫ + κ * σ ≤ 0 at hsoc
        rw [← hσ0, mul_zero, add_zero] at hsoc
        exact hsoc
      have hvar0 : variance X P = 0 := by
        rw [hX_var, ← hσ0, sq, mul_zero]
      have hae_eq := ae_eq_integral_of_variance_eq_zero hX_Lp hvar0
      let E : Set (EuclideanSpace ℝ ι) := {ζ | c + ⟪v, ζ⟫ ≤ 0}
      have hE : MeasurableSet E := measurableSet_le (by fun_prop) measurable_const
      have hae_mem : ∀ᵐ ζ ∂P, ζ ∈ E := by
        filter_upwards [hae_eq] with ζ hζ
        simp only [E, mem_ofPred_eq]
        rw [show ⟪v, ζ⟫ = X ζ from rfl, hζ, hX_mean]
        exact hc_le
      have hcompl_zero : P Eᶜ = 0 := ae_iff.mp hae_mem
      have hreal_one : P.real E = 1 := by
        have h1 := probReal_compl_eq_one_sub hE (μ := P)
        rw [measureReal_def, hcompl_zero, ENNReal.toReal_zero] at h1
        linarith [show P.real E = (P E).toReal from rfl]
      rw [hreal_one]
      linarith [hε.1]
    · let t : ℝ := -(c + ⟪v, m⟫)
      have hκσ_le : κ * σ ≤ t := by
        change c + ⟪v, m⟫ + κ * σ ≤ 0 at hsoc
        linarith
      have ht_pos : 0 < t := (mul_pos hκ_pos hσ_pos).trans_le hκσ_le
      have hcant := div_le_measureReal_sub_integral_gt_neg hX_Lp.neg ht_pos
      rw [variance_neg, hX_var] at hcant
      have hsub : {ζ | -t < (-X) ζ - P[-X]} ⊆ {ζ | c + ⟪v, ζ⟫ ≤ 0} := by
        intro ζ hζ
        simp only [mem_ofPred_eq, Pi.neg_apply, integral_neg, hX_mean] at hζ ⊢
        dsimp [X, t] at hζ
        linarith
      have hmono := measureReal_mono hsub (measure_ne_top P _)
      have hbound : 1 - ε ≤ t ^ 2 / (σ ^ 2 + t ^ 2) := by
        have hden : 0 < σ ^ 2 + t ^ 2 := by positivity
        rw [le_div_iff₀ hden]
        have hsq : (κ * σ) ^ 2 ≤ t ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hκ_pos.le hσ_pos.le) hκσ_le 2
        have hε_sq : (1 - ε) * σ ^ 2 ≤ ε * t ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_left hsq hε.1.le
          rw [mul_pow, hκ_sq, ← mul_assoc, mul_div_cancel₀ _ hε.1.ne'] at hmul
          exact hmul
        linarith
      exact hbound.trans (hcant.trans hmono)

end ElGhaoui

section GaussianComparison

/-- For every interior risk tolerance `ε ∈ Set.Ioo 0 1`, the Gaussian reliability index does not
exceed the Cantelli reliability index: `gaussianReliabilityIndex ε ≤ cantelliReliabilityIndex ε`. -/
theorem gaussianReliabilityIndex_le_cantelliReliabilityIndex {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    gaussianReliabilityIndex ε ≤ cantelliReliabilityIndex ε := by
  let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let S : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hS : S.PosSemidef := Matrix.PosSemidef.one
  have hv_norm : ‖(CFC.sqrt S).toEuclideanLin v‖ = 1 := by
    rw [norm_sqrt_toEuclideanLin_eq_sqrt_inner hS v]
    simp [S, v]
  have hsoc : -cantelliReliabilityIndex ε + ⟪v, (0 : EuclideanSpace ℝ (Fin 1))⟫ +
      cantelliReliabilityIndex ε * ‖(CFC.sqrt S).toEuclideanLin v‖ ≤ 0 := by
    rw [inner_zero_right, hv_norm]
    linarith
  have hall := (forall_mem_meanCovAmbiguitySet_halfspace_ge_iff 0 v (-cantelliReliabilityIndex ε)
    hS hε).mpr hsoc
  have hgauss := hall _ (multivariateGaussian_mem_meanCovAmbiguitySet 0 hS)
  have hle := (multivariateGaussian_halfspace_ge_iff 0 v (-cantelliReliabilityIndex ε) hS hε).mp
    hgauss
  rw [inner_zero_right, hv_norm] at hle
  linarith

/-- At the median risk tolerance `1 / 2`, the Gaussian reliability index is strictly smaller than
the Cantelli reliability index (`0 < 1`). -/
theorem gaussianReliabilityIndex_one_half_lt_cantelliReliabilityIndex_one_half :
    gaussianReliabilityIndex (1 / 2) < cantelliReliabilityIndex (1 / 2) := by
  rw [gaussianReliabilityIndex_one_half, cantelliReliabilityIndex_one_half]
  exact zero_lt_one

/-- Whenever `ε ∈ Set.Ioo 0 1` satisfies `1 / 2 ≤ ε`, `gaussianReliabilityIndex ε` is strictly
smaller than `cantelliReliabilityIndex ε`. -/
theorem gaussianReliabilityIndex_lt_cantelliReliabilityIndex_of_ge_one_half {ε : ℝ}
    (hε : ε ∈ Set.Ioo 0 1) (hge : 1 / 2 ≤ ε) :
    gaussianReliabilityIndex ε < cantelliReliabilityIndex ε := by
  rcases eq_or_lt_of_le hge with rfl | hgt
  · exact gaussianReliabilityIndex_one_half_lt_cantelliReliabilityIndex_one_half
  · exact ((gaussianReliabilityIndex_neg_iff hε).mpr hgt).trans (cantelliReliabilityIndex_pos hε)

/-- Concrete two-dimensional benchmark on `Fin 2` at risk tolerance `ε = 1 / 2`:
`gaussianReliabilityIndex (1 / 2) = 0 < 1 = cantelliReliabilityIndex (1 / 2)`, and for the
isotropic mean–covariance ambiguity set `meanCovAmbiguitySet 0 1` on `EuclideanSpace ℝ (Fin 2)`,
the affine halfspace `{ζ | -(1 / 2) + ⟪EuclideanSpace.single 0 1, ζ⟫ ≤ 0}` satisfies the Gaussian
chance constraint under `multivariateGaussian 0 1` yet fails the distributionally robust chance
constraint over `meanCovAmbiguitySet 0 1`. -/
theorem multivariateGaussian_halfspace_ge_and_not_forall_meanCov_fin_two :
    gaussianReliabilityIndex (1 / 2) = 0 ∧
      cantelliReliabilityIndex (1 / 2) = 1 ∧
      gaussianReliabilityIndex (1 / 2) < cantelliReliabilityIndex (1 / 2) ∧
      1 - (1 / 2 : ℝ) ≤
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1).real
          {ζ | -(1 / 2 : ℝ) + ⟪EuclideanSpace.single 0 1, ζ⟫ ≤ 0} ∧
      ¬ ∀ P ∈ meanCovAmbiguitySet (0 : EuclideanSpace ℝ (Fin 2)) 1,
        1 - (1 / 2 : ℝ) ≤ P.real {ζ | -(1 / 2 : ℝ) + ⟪EuclideanSpace.single 0 1, ζ⟫ ≤ 0} := by
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let S : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hS : S.PosSemidef := Matrix.PosSemidef.one
  have hε : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  have hv_norm : ‖(CFC.sqrt S).toEuclideanLin v‖ = 1 := by
    rw [norm_sqrt_toEuclideanLin_eq_sqrt_inner hS v]
    simp [S, v]
  refine ⟨gaussianReliabilityIndex_one_half, cantelliReliabilityIndex_one_half,
    gaussianReliabilityIndex_one_half_lt_cantelliReliabilityIndex_one_half, ?_, ?_⟩
  · rw [multivariateGaussian_halfspace_ge_iff 0 v (-(1 / 2 : ℝ)) hS hε, inner_zero_right,
      gaussianReliabilityIndex_one_half, hv_norm]
    norm_num
  · rw [forall_mem_meanCovAmbiguitySet_halfspace_ge_iff 0 v (-(1 / 2 : ℝ)) hS hε,
      inner_zero_right, cantelliReliabilityIndex_one_half, hv_norm]
    norm_num

end GaussianComparison

end PaperLib.ChanceConstrained
