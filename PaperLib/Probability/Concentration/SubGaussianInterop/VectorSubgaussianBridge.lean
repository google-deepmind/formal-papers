module

public import PaperLib.Probability.Concentration.SubGaussianInterop.ScalarSubgaussianEquiv
public import PaperLib.Probability.Concentration.SubgaussianQuadraticForm.SubgaussianTail
public import PaperLib.Statistics.HighDimensional.SubgaussianProcess
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Probability.Moments.CovarianceBilin

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Vector Sub-Gaussian Interoperability Bridge and Concentration

Exact bidirectional interoperability between the vector sub-Gaussian carriers across `PaperLib`
and `Mathlib` under standard Lean axioms:

1. Exact equivalence uniting `PaperLib.ProbabilityTheory.HasSubgaussianVectorMGF`,
   `ProbabilityTheory.IsSubgaussianVec`, and directional scalar
   `ProbabilityTheory.HasSubgaussianMGF` (as well as directional $L^p$ moment bounds and tails
   for centered random vectors via `ScalarSubgaussianEquiv`),
2. Transfer stability under continuous linear maps between real Hilbert spaces (via Hilbert
   adjoints), orthogonal projections `Submodule.starProjection`, and finite independent vector
   sums with additive variance proxies,
3. Sharp covariance operator-norm bounds `‖covarianceOperator (P.map Z)‖ ≤ c` and
   `‖covarianceBilin (P.map X)‖ ≤ c` (resp. `≤ σ ^ 2`),
4. $\varepsilon$-net Euclidean norm tail concentration
   `P.real {ω | 4 * √c * (√d + t) ≤ ‖Z ω‖} ≤ 2 * exp (-t ^ 2)` and its centered
   `HasSubgaussianVectorMGF` counterpart,
5. Non-degenerate Gaussian, Rademacher, and negative witnesses.

## Main declarations

* `ProbabilityTheory.SubgaussianInterop.hasSubgaussianVectorMGF_iff_isSubgaussianVec`
* `ProbabilityTheory.SubgaussianInterop.isSubgaussianVec_iff_hasSubgaussianVectorMGF`
* `ProbabilityTheory.SubgaussianInterop.isSubgaussianVec_iff_inner_hasSubgaussianMGF`
* `ProbabilityTheory.SubgaussianInterop.isSubgaussianVec_iff_inner_momentBounded_of_centered`
* `ProbabilityTheory.SubgaussianInterop.isSubgaussianVec_linearMap_pushforward`
* `ProbabilityTheory.SubgaussianInterop.hasSubgaussianVectorMGF_linearMap_pushforward`
* `ProbabilityTheory.SubgaussianInterop.isSubgaussianVec_orthogonalProjection`
* `ProbabilityTheory.SubgaussianInterop.isSubgaussianVec_indepSum_varianceProxy`
* `ProbabilityTheory.SubgaussianInterop.hasSubgaussianVectorMGF_indepSum`
* `ProbabilityTheory.SubgaussianInterop.integral_inner_eq_zero_of_isSubgaussianVec`
* `ProbabilityTheory.SubgaussianInterop.integral_sq_inner_le_of_isSubgaussianVec`
* `ProbabilityTheory.SubgaussianInterop.opNorm_covarianceOperator_le_of_isSubgaussianVec`
* `ProbabilityTheory.SubgaussianInterop.opNorm_covarianceBilin_le_of_isSubgaussianVec`
* `ProbabilityTheory.SubgaussianInterop.opNorm_covarianceBilin_le_of_hasSubgaussianVectorMGF`
* `ProbabilityTheory.SubgaussianInterop.isSubgaussianVec_norm_max_tail`
* `ProbabilityTheory.SubgaussianInterop.hasSubgaussianVectorMGF_norm_sub_tail`
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal RealInnerProductSpace

namespace ProbabilityTheory.SubgaussianInterop

open PaperLib.ProbabilityTheory (HasSubgaussianVectorMGF
  hasSubgaussianVectorMGF_iff_hasSubgaussianMGF
  exists_hasSubgaussianVectorMGF_and_not_hasSubgaussianVectorMGF
  IsSubgaussianMomentBounded HasSubgaussianMGF.isSubgaussianMomentBounded)

/-! ### 1. Exact Bidirectional Vector Sub-Gaussian Equivalences -/

section VectorEquiv

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Exact bridge `HasSubgaussianVectorMGF ↔ IsSubgaussianVec`**: a random vector
$X : \Omega \to \mathbb{R}^n$ satisfies `HasSubgaussianVectorMGF X μ σ P` if and only if
$\sigma \ge 0$ and the centered vector $X - \mu$ satisfies `IsSubgaussianVec` with variance
proxy $\sigma^2$. -/
theorem hasSubgaussianVectorMGF_iff_isSubgaussianVec {n : Type*} [Fintype n]
    {X : Ω → EuclideanSpace ℝ n} {μ : EuclideanSpace ℝ n} {σ : ℝ} {P : Measure Ω} :
    HasSubgaussianVectorMGF X μ σ P ↔
      0 ≤ σ ∧ IsSubgaussianVec (fun ω ↦ X ω - μ) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) P := by
  rw [hasSubgaussianVectorMGF_iff_hasSubgaussianMGF]
  refine and_congr_right fun _ ↦ ?_
  rw [isSubgaussianVec_iff]
  refine forall_congr' fun α ↦ ?_
  have hparam : (⟨‖α‖ ^ 2 * σ ^ 2, mul_nonneg (sq_nonneg _) (sq_nonneg _)⟩ : ℝ≥0) =
      ‖α‖₊ ^ 2 * NNReal.mk (σ ^ 2) (sq_nonneg σ) :=
    NNReal.coe_injective (show ‖α‖ ^ 2 * σ ^ 2 = (‖α‖₊ : ℝ) ^ 2 * σ ^ 2 by simp)
  exact hparam ▸ Iff.rfl

/-- **Converse bridge `IsSubgaussianVec ↔ HasSubgaussianVectorMGF`**: a random vector
$Z : \Omega \to \mathbb{R}^n$ satisfies `IsSubgaussianVec Z c P` if and only if
`HasSubgaussianVectorMGF Z 0 (√c) P`. -/
theorem isSubgaussianVec_iff_hasSubgaussianVectorMGF {n : Type*} [Fintype n]
    {Z : Ω → EuclideanSpace ℝ n} {c : ℝ≥0} {P : Measure Ω} :
    IsSubgaussianVec Z c P ↔ HasSubgaussianVectorMGF Z 0 (Real.sqrt (c : ℝ)) P := by
  rw [hasSubgaussianVectorMGF_iff_isSubgaussianVec]
  have hsq : NNReal.mk (Real.sqrt (c : ℝ) ^ 2) (sq_nonneg _) = c :=
    NNReal.coe_injective (by simp [Real.sq_sqrt c.coe_nonneg])
  rw [hsq]
  simp [Real.sqrt_nonneg]

/-- **Directional scalar MGF characterization**: in any real inner product space $E$,
`IsSubgaussianVec (fun ω ↦ X ω - μ) c P` holds if and only if every directional projection
$\langle u, X - \mu \rangle$ satisfies Mathlib's `HasSubgaussianMGF` with proxy $\|u\|^2 c$. -/
theorem isSubgaussianVec_iff_inner_hasSubgaussianMGF {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X : Ω → E} {μ : E} {c : ℝ≥0} {P : Measure Ω} :
    IsSubgaussianVec (fun ω ↦ X ω - μ) c P ↔
      ∀ u : E, HasSubgaussianMGF (fun ω ↦ inner ℝ u (X ω - μ)) (‖u‖₊ ^ 2 * c) P :=
  isSubgaussianVec_iff

/-- **Unit-ball directional MGF characterization**: on a zero or probability measure space,
`IsSubgaussianVec (fun ω ↦ X ω - μ) c P` is equivalent to `HasSubgaussianMGF` with proxy $c$
along every direction $\|u\| \le 1$. -/
theorem isSubgaussianVec_iff_unit_inner_hasSubgaussianMGF {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X : Ω → E} {μ : E} {c : ℝ≥0} {P : Measure Ω}
    [IsZeroOrProbabilityMeasure P] :
    IsSubgaussianVec (fun ω ↦ X ω - μ) c P ↔
      ∀ u : E, ‖u‖ ≤ 1 → HasSubgaussianMGF (fun ω ↦ inner ℝ u (X ω - μ)) c P :=
  isSubgaussianVec_iff_forall_norm_le_one

/-- **Directional $L^p$ moment characterization of centered sub-Gaussian vectors**: on a
probability space, a directionally centered random vector $X - \mu$ is sub-Gaussian
(`∃ c, IsSubgaussianVec (fun ω ↦ X ω - μ) c P`) if and only if its directional projections
satisfy a uniform $L^p$ sub-Gaussian moment bound across the unit ball $\|u\| \le 1$. -/
theorem isSubgaussianVec_iff_inner_momentBounded_of_centered {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X : Ω → E} {μ : E} {P : Measure Ω} [IsProbabilityMeasure P]
    (hmean : ∀ u : E, ∫ ω, inner ℝ u (X ω - μ) ∂P = 0) :
    (∃ c : ℝ≥0, IsSubgaussianVec (fun ω ↦ X ω - μ) c P) ↔
      ∃ B : ℝ, 0 ≤ B ∧ ∀ u : E, ‖u‖ ≤ 1 →
        IsSubgaussianMomentBounded (fun ω ↦ inner ℝ u (X ω - μ)) P B := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨2 * Real.sqrt (c : ℝ), by positivity, fun u hu ↦ ?_⟩
    exact HasSubgaussianMGF.isSubgaussianMomentBounded
      (hc.hasSubgaussianMGF_inner_of_norm_le_one hu)
  · rintro ⟨B, _, hB⟩
    refine ⟨⟨32 * B ^ 2, by positivity⟩, isSubgaussianVec_iff_forall_norm_le_one.mpr fun u hu ↦ ?_⟩
    exact hasSubgaussianMGF_of_centered_momentBounded (hB u hu) (hmean u)

/-- **Directional tail characterization of centered sub-Gaussian vectors**: on a probability
space, a directionally centered random vector $X - \mu$ is sub-Gaussian if and only if its
directional projections satisfy a uniform two-sided sub-Gaussian tail bound on the unit ball. -/
theorem isSubgaussianVec_iff_inner_tail_of_centered {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X : Ω → E} {μ : E} {P : Measure Ω} [IsProbabilityMeasure P]
    (hmean : ∀ u : E, ∫ ω, inner ℝ u (X ω - μ) ∂P = 0) :
    (∃ c : ℝ≥0, IsSubgaussianVec (fun ω ↦ X ω - μ) c P) ↔
      ∃ K : ℝ, 0 ≤ K ∧ ∀ u : E, ‖u‖ ≤ 1 →
        HasSubgaussianTail (fun ω ↦ inner ℝ u (X ω - μ)) K P := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨Real.sqrt (2 * (c : ℝ)), Real.sqrt_nonneg _, fun u hu ↦ ?_⟩
    exact chernoffTail_of_hasSubgaussianMGF (hc.hasSubgaussianMGF_inner_of_norm_le_one hu)
  · rintro ⟨K, _, hK⟩
    refine ⟨⟨128 * K ^ 2, by positivity⟩,
      isSubgaussianVec_iff_forall_norm_le_one.mpr fun u hu ↦ ?_⟩
    exact hasSubgaussianMGF_of_centered_chernoffTail (hK u hu) (hmean u)

end VectorEquiv

/-! ### 2. Linear Maps, Orthogonal Projections, and Independent Vector Sums -/

section TransferStability

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Continuous linear map pushforward**: if $T : E \to_L F$ is a bounded linear operator between
real Hilbert spaces and $Z : \Omega \to E$ is $c$-sub-Gaussian, then $T \circ Z$ is
$(\|T\|^2 c)$-sub-Gaussian. -/
theorem isSubgaussianVec_linearMap_pushforward {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {Z : Ω → E} {c : ℝ≥0} {P : Measure Ω} (hZ : IsSubgaussianVec Z c P) (T : E →L[ℝ] F) :
    IsSubgaussianVec (fun ω ↦ T (Z ω)) (‖T‖₊ ^ 2 * c) P := by
  intro v
  have hv := hZ (T.adjoint v)
  have hnorm : ‖T.adjoint v‖₊ ≤ ‖T‖₊ * ‖v‖₊ := by
    have h1 : ‖T.adjoint v‖ ≤ ‖T.adjoint‖ * ‖v‖ := T.adjoint.le_opNorm v
    rw [ContinuousLinearMap.adjoint.norm_map T] at h1
    exact h1
  have hsq : ‖T.adjoint v‖₊ ^ 2 * c ≤ ‖v‖₊ ^ 2 * (‖T‖₊ ^ 2 * c) := by
    have h2 : ‖T.adjoint v‖₊ ^ 2 ≤ (‖T‖₊ * ‖v‖₊) ^ 2 := pow_le_pow_left' hnorm 2
    calc ‖T.adjoint v‖₊ ^ 2 * c
        ≤ (‖T‖₊ * ‖v‖₊) ^ 2 * c := mul_le_mul_of_nonneg_right h2 (zero_le : (0 : ℝ≥0) ≤ c)
      _ = ‖v‖₊ ^ 2 * (‖T‖₊ ^ 2 * c) := by ring
  exact (hv.mono hsq).congr (ae_of_all P fun ω ↦ by
    dsimp only
    rw [real_inner_comm (Z ω) (T.adjoint v), ContinuousLinearMap.adjoint_inner_right,
      real_inner_comm])

/-- **Linear pushforward for `HasSubgaussianVectorMGF`**: a continuous linear map
$T : \mathbb{R}^n \to_L \mathbb{R}^m$ maps a $\sigma$-sub-Gaussian vector centered at $\mu$ to
a $(\|T\|\sigma)$-sub-Gaussian vector centered at $T \mu$. -/
theorem hasSubgaussianVectorMGF_linearMap_pushforward {m n : Type*} [Fintype m] [Fintype n]
    {X : Ω → EuclideanSpace ℝ n} {μ : EuclideanSpace ℝ n} {σ : ℝ} {P : Measure Ω}
    (hX : HasSubgaussianVectorMGF X μ σ P)
    (T : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m) :
    HasSubgaussianVectorMGF (fun ω ↦ T (X ω)) (T μ) (‖T‖ * σ) P := by
  rw [hasSubgaussianVectorMGF_iff_isSubgaussianVec] at hX ⊢
  refine ⟨mul_nonneg (norm_nonneg T) hX.1, ?_⟩
  have hpush := isSubgaussianVec_linearMap_pushforward hX.2 T
  have hparam : ‖T‖₊ ^ 2 * NNReal.mk (σ ^ 2) (sq_nonneg σ) =
      NNReal.mk ((‖T‖ * σ) ^ 2) (sq_nonneg _) :=
    NNReal.coe_injective (by simp [mul_pow])
  rw [hparam] at hpush
  exact hpush.congr (ae_of_all P fun ω ↦ by simp [map_sub])

/-- **Orthogonal projection contraction**: for any closed subspace $K$ admitting an orthogonal
projection in a real inner product space $E$, `K.starProjection ∘ Z` preserves the sub-Gaussian
variance proxy $c$ without inflation. -/
theorem isSubgaussianVec_orthogonalProjection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    {Z : Ω → E} {c : ℝ≥0} {P : Measure Ω} (hZ : IsSubgaussianVec Z c P) :
    IsSubgaussianVec (fun ω ↦ K.starProjection (Z ω)) c P := by
  intro u
  have hu := hZ (K.starProjection u)
  have hnorm : ‖K.starProjection u‖₊ ≤ ‖u‖₊ := K.norm_starProjection_apply_le u
  have hsq : ‖K.starProjection u‖₊ ^ 2 * c ≤ ‖u‖₊ ^ 2 * c :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left' hnorm 2) (zero_le : (0 : ℝ≥0) ≤ c)
  exact (hu.mono hsq).congr (ae_of_all P fun ω ↦ by
    dsimp only
    exact K.inner_starProjection_left_eq_right u (Z ω))

/-- **Independent vector sum variance-proxy additivity**: the finite sum of mutually independent
sub-Gaussian random vectors $(Z_i)_{i \in s}$ with variance proxies $c_i$ is sub-Gaussian with
variance proxy $\sum_{i \in s} c_i$. -/
theorem isSubgaussianVec_indepSum_varianceProxy {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {Z : ι → Ω → E} {c : ι → ℝ≥0} {P : Measure Ω}
    (hindep : iIndepFun Z P) {s : Finset ι} (hZ : ∀ i ∈ s, IsSubgaussianVec (Z i) (c i) P) :
    IsSubgaussianVec (fun ω ↦ ∑ i ∈ s, Z i ω) (∑ i ∈ s, c i) P :=
  IsSubgaussianVec.sum_of_iIndepFun hindep hZ

/-- **Independent sum stability for `HasSubgaussianVectorMGF`**: the finite sum of mutually
independent vectors satisfying `HasSubgaussianVectorMGF (X i) (μ i) (σ i) P` satisfies
`HasSubgaussianVectorMGF` centered at $\sum_{i \in s} \mu_i$ with parameter
$\sqrt{\sum_{i \in s} \sigma_i^2}$. -/
theorem hasSubgaussianVectorMGF_indepSum {ι n : Type*} [Fintype n]
    {X : ι → Ω → EuclideanSpace ℝ n} {μ : ι → EuclideanSpace ℝ n} {σ : ι → ℝ} {P : Measure Ω}
    (hindep : iIndepFun X P) {s : Finset ι}
    (hX : ∀ i ∈ s, HasSubgaussianVectorMGF (X i) (μ i) (σ i) P) :
    HasSubgaussianVectorMGF (fun ω ↦ ∑ i ∈ s, X i ω) (∑ i ∈ s, μ i)
      (Real.sqrt (∑ i ∈ s, σ i ^ 2)) P := by
  rw [hasSubgaussianVectorMGF_iff_isSubgaussianVec]
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  have hindep_cent : iIndepFun (fun i ω ↦ X i ω - μ i) P :=
    hindep.comp (fun i z ↦ z - μ i) fun i ↦ measurable_id.sub measurable_const
  have hvec : ∀ i ∈ s,
      IsSubgaussianVec (fun ω ↦ X i ω - μ i) (NNReal.mk (σ i ^ 2) (sq_nonneg (σ i))) P :=
    fun i hi ↦ (hasSubgaussianVectorMGF_iff_isSubgaussianVec.mp (hX i hi)).2
  have hsum := isSubgaussianVec_indepSum_varianceProxy hindep_cent hvec
  have hparam : (∑ i ∈ s, NNReal.mk (σ i ^ 2) (sq_nonneg (σ i))) =
      NNReal.mk (Real.sqrt (∑ i ∈ s, σ i ^ 2) ^ 2) (sq_nonneg _) :=
    NNReal.coe_injective (by
      push_cast
      rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (σ i))])
  rw [hparam] at hsum
  exact hsum.congr (ae_of_all P fun ω ↦ by simp [Finset.sum_sub_distrib])

end TransferStability

/-! ### 3. Covariance Operator-Norm Bounds -/

section CovarianceOpNorm

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Every directional projection of an `IsSubgaussianVec` random vector on a probability space
has zero expectation. -/
theorem integral_inner_eq_zero_of_isSubgaussianVec {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Z : Ω → E} {c : ℝ≥0} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : IsSubgaussianVec Z c P) (u : E) :
    ∫ ω, inner ℝ u (Z ω) ∂P = 0 :=
  integral_eq_zero_of_hasSubgaussianMGF (hZ u)

/-- Every directional projection of a $c$-sub-Gaussian random vector on a probability space has
second moment bounded by $c \|u\|^2$. -/
theorem integral_sq_inner_le_of_isSubgaussianVec {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Z : Ω → E} {c : ℝ≥0} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : IsSubgaussianVec Z c P) (u : E) :
    ∫ ω, (inner ℝ u (Z ω)) ^ 2 ∂P ≤ (c : ℝ) * ‖u‖ ^ 2 := by
  have hsq := integral_sq_le_of_hasSubgaussianMGF (hZ u)
  refine hsq.trans_eq ?_
  push_cast
  ring

/-- Every directional projection of a centered $c$-sub-Gaussian random vector has variance bounded
by $c \|u\|^2$. -/
theorem variance_inner_le_of_isSubgaussianVec {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X : Ω → E} {μ : E} {c : ℝ≥0} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsSubgaussianVec (fun ω ↦ X ω - μ) c P) (u : E) :
    Var[fun ω ↦ inner ℝ u (X ω); P] ≤ (c : ℝ) * ‖u‖ ^ 2 := by
  have hvar := variance_le_of_hasSubgaussianMGF (hX u)
  have hmeas : AEStronglyMeasurable (fun ω ↦ ⟪u, X ω⟫) P := by
    have hfun : (fun ω ↦ ⟪u, X ω⟫) = fun ω ↦ ⟪u, X ω - μ⟫ + ⟪u, μ⟫ := by
      ext ω
      rw [inner_sub_right, sub_add_cancel]
    rw [hfun]
    exact (hX u).aestronglyMeasurable.add aestronglyMeasurable_const
  have hshift : Var[fun ω ↦ inner ℝ u (X ω - μ); P] = Var[fun ω ↦ inner ℝ u (X ω); P] := by
    have hfun : (fun ω ↦ inner ℝ u (X ω - μ)) = fun ω ↦ inner ℝ u (X ω) + (-inner ℝ u μ) := by
      ext ω
      rw [inner_sub_right, sub_eq_add_neg]
    rw [hfun, variance_add_const hmeas]
  rw [hshift] at hvar
  refine hvar.trans_eq ?_
  push_cast
  ring

private lemma abs_symm_posSemidef_le_sqrt_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hsymm : ∀ x y, B x y = B y x) (hpos : ∀ x, 0 ≤ B x x) (x y : E) :
    |B x y| ≤ Real.sqrt (B x x) * Real.sqrt (B y y) := by
  have hdisc : (B x y) ^ 2 ≤ B x x * B y y := by
    by_cases hy : B y y = 0
    · have hlin : ∀ t : ℝ, 0 ≤ B x x + 2 * t * B x y := fun t ↦ by
        have h := hpos (x + t • y)
        simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsymm y x, hy] at h
        linarith
      have hzero : B x y = 0 := by
        by_contra hne
        have h := hlin (-(B x x + 1) / (2 * B x y))
        have hmul : 2 * (-(B x x + 1) / (2 * B x y)) * B x y = -(B x x + 1) := by
          field_simp [hne]
        linarith
      rw [hzero, hy]
      norm_num
    · have hypos : 0 < B y y := lt_of_le_of_ne (hpos y) (Ne.symm hy)
      have h := hpos (x + (-(B x y) / B y y) • y)
      simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsymm y x] at h
      have hmul : 0 ≤ B x x * B y y - (B x y) ^ 2 := by
        have h' := mul_nonneg h hypos.le
        have heq : (B x x + -(B x y) / B y y * B x y +
            -(B x y) / B y y * (B x y + -(B x y) / B y y * B y y)) * B y y =
            B x x * B y y - (B x y) ^ 2 := by
          field_simp [hypos.ne']
          ring
        linarith
      linarith
  have hsq : |B x y| ^ 2 ≤ (Real.sqrt (B x x) * Real.sqrt (B y y)) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt (hpos x), Real.sq_sqrt (hpos y)]
    exact hdisc
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp hsq

/-- **Covariance operator-norm bound (`covarianceOperator`)**: for any $c$-sub-Gaussian random
vector $Z : \Omega \to E$ in a real Hilbert space on a probability space, the operator
norm of Mathlib's `covarianceOperator (P.map Z)` is at most $c$. -/
theorem opNorm_covarianceOperator_le_of_isSubgaussianVec {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {Z : Ω → E} {c : ℝ≥0} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZmeas : AEMeasurable Z P) (hZ : IsSubgaussianVec Z c P) :
    ‖ProbabilityTheory.covarianceOperator (P.map Z)‖ ≤ (c : ℝ) := by
  by_cases hLp : MemLp id 2 (P.map Z)
  · refine ContinuousLinearMap.opNorm_le_bound _ c.coe_nonneg fun x ↦ ?_
    set T := ProbabilityTheory.covarianceOperator (P.map Z)
    have hquad : ∀ u : E, ⟪T u, u⟫ ≤ (c : ℝ) * ‖u‖ ^ 2 := fun u ↦ by
      rw [covarianceOperator_inner hLp u u]
      have hmap : ∫ z, ⟪u, z⟫ * ⟪u, z⟫ ∂(P.map Z) = ∫ ω, (⟪u, Z ω⟫) ^ 2 ∂P := by
        rw [integral_map hZmeas ((continuous_const.inner continuous_id).mul
          (continuous_const.inner continuous_id)).aestronglyMeasurable]
        simp_rw [sq]
      rw [hmap]
      exact integral_sq_inner_le_of_isSubgaussianVec hZ u
    have hinner_le : ∀ u v : E, |⟪T u, v⟫| ≤ (c : ℝ) * ‖u‖ * ‖v‖ := fun u v ↦ by
      have hsymm : ∀ a b : E, ⟪T a, b⟫ = ⟪T b, a⟫ := fun a b ↦ by
        rw [covarianceOperator_inner hLp, covarianceOperator_inner hLp]
        simp_rw [mul_comm]
      have hnonneg : ∀ a : E, 0 ≤ ⟪T a, a⟫ := fun a ↦ by
        rw [covarianceOperator_inner hLp]
        exact integral_nonneg fun _ ↦ mul_self_nonneg _
      have hcs : |⟪T u, v⟫| ≤ Real.sqrt ⟪T u, u⟫ * Real.sqrt ⟪T v, v⟫ := by
        have hdisc : ⟪T u, v⟫ ^ 2 ≤ ⟪T u, u⟫ * ⟪T v, v⟫ := by
          by_cases hv0 : ⟪T v, v⟫ = 0
          · have hlin : ∀ t : ℝ, 0 ≤ ⟪T u, u⟫ + 2 * t * ⟪T u, v⟫ := fun t ↦ by
              have h := hnonneg (u + t • v)
              simp only [map_add, map_smul, inner_add_left, inner_add_right,
                real_inner_smul_left, real_inner_smul_right, hsymm v u, hv0] at h
              linarith
            have hzero : ⟪T u, v⟫ = 0 := by
              by_contra hne
              have h := hlin (-(⟪T u, u⟫ + 1) / (2 * ⟪T u, v⟫))
              have hmul : 2 * (-(⟪T u, u⟫ + 1) / (2 * ⟪T u, v⟫)) * ⟪T u, v⟫ =
                  -(⟪T u, u⟫ + 1) := by field_simp [hne]
              linarith
            rw [hzero, hv0]; norm_num
          · have hvpos : 0 < ⟪T v, v⟫ := lt_of_le_of_ne (hnonneg v) (Ne.symm hv0)
            have h := hnonneg (u + (-⟪T u, v⟫ / ⟪T v, v⟫) • v)
            simp only [map_add, map_smul, inner_add_left, inner_add_right,
              real_inner_smul_left, real_inner_smul_right, hsymm v u] at h
            have h' := mul_nonneg h hvpos.le
            have heq : (⟪T u, u⟫ + -⟪T u, v⟫ / ⟪T v, v⟫ * ⟪T u, v⟫ +
                (-⟪T u, v⟫ / ⟪T v, v⟫ * ⟪T u, v⟫ +
                  -⟪T u, v⟫ / ⟪T v, v⟫ * (-⟪T u, v⟫ / ⟪T v, v⟫ * ⟪T v, v⟫))) * ⟪T v, v⟫ =
                ⟪T u, u⟫ * ⟪T v, v⟫ - ⟪T u, v⟫ ^ 2 := by
              field_simp [hvpos.ne']
              ring
            linarith
        have hsq : |⟪T u, v⟫| ^ 2 ≤ (Real.sqrt ⟪T u, u⟫ * Real.sqrt ⟪T v, v⟫) ^ 2 := by
          rw [sq_abs, mul_pow, Real.sq_sqrt (hnonneg u), Real.sq_sqrt (hnonneg v)]
          exact hdisc
        exact (sq_le_sq₀ (abs_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp hsq
      calc |⟪T u, v⟫|
          ≤ Real.sqrt ⟪T u, u⟫ * Real.sqrt ⟪T v, v⟫ := hcs
        _ ≤ Real.sqrt ((c : ℝ) * ‖u‖ ^ 2) * Real.sqrt ((c : ℝ) * ‖v‖ ^ 2) :=
            mul_le_mul (Real.sqrt_le_sqrt (hquad u)) (Real.sqrt_le_sqrt (hquad v))
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = (Real.sqrt (c : ℝ) * ‖u‖) * (Real.sqrt (c : ℝ) * ‖v‖) := by
            rw [Real.sqrt_mul c.coe_nonneg, Real.sqrt_mul c.coe_nonneg,
              Real.sqrt_sq (norm_nonneg u), Real.sqrt_sq (norm_nonneg v)]
        _ = (Real.sqrt (c : ℝ) * Real.sqrt (c : ℝ)) * ‖u‖ * ‖v‖ := by ring
        _ = (c : ℝ) * ‖u‖ * ‖v‖ := by rw [Real.mul_self_sqrt c.coe_nonneg]
    have hself := hinner_le x (T x)
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg ‖T x‖)] at hself
    by_cases h0 : ‖T x‖ = 0
    · rw [h0]
      positivity
    · have hpos : 0 < ‖T x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  · rw [covarianceOperator_of_not_memLp hLp, norm_zero]
    exact c.coe_nonneg

/-- **Centered covariance bilinear-form norm bound (`covarianceBilin`)**: for any random vector
$X : \Omega \to E$ in a real Hilbert space such that $X - \mu$ is $c$-sub-Gaussian,
the operator norm of Mathlib's `covarianceBilin (P.map X)` is at most $c$. -/
theorem opNorm_covarianceBilin_le_of_isSubgaussianVec {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {X : Ω → E} {μ : E} {c : ℝ≥0} {P : Measure Ω} [IsProbabilityMeasure P]
    (hXmeas : AEMeasurable X P) (hX : IsSubgaussianVec (fun ω ↦ X ω - μ) c P) :
    ‖ProbabilityTheory.covarianceBilin (P.map X)‖ ≤ (c : ℝ) := by
  by_cases hLp : MemLp id 2 (P.map X)
  · have : IsProbabilityMeasure (P.map X) :=
      ⟨by rw [Measure.map_apply_of_aemeasurable hXmeas MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
    have hdiag : ∀ x : E, covarianceBilin (P.map X) x x ≤ (c : ℝ) * ‖x‖ ^ 2 := fun x ↦ by
      rw [covarianceBilin_self hLp x]
      have hvar_map : Var[fun u : E ↦ ⟪x, u⟫; P.map X] = Var[fun ω ↦ ⟪x, X ω⟫; P] :=
        variance_map (continuous_const.inner continuous_id).aemeasurable hXmeas
      rw [hvar_map]
      exact variance_inner_le_of_isSubgaussianVec hX x
    refine ContinuousLinearMap.opNorm_le_bound _ c.coe_nonneg fun x ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg c.coe_nonneg (norm_nonneg x)) fun y ↦ ?_
    rw [Real.norm_eq_abs]
    calc |covarianceBilin (P.map X) x y|
        ≤ Real.sqrt (covarianceBilin (P.map X) x x) *
            Real.sqrt (covarianceBilin (P.map X) y y) :=
          abs_symm_posSemidef_le_sqrt_mul covarianceBilin_comm covarianceBilin_self_nonneg x y
      _ ≤ Real.sqrt ((c : ℝ) * ‖x‖ ^ 2) * Real.sqrt ((c : ℝ) * ‖y‖ ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt (hdiag x)) (Real.sqrt_le_sqrt (hdiag y))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = (Real.sqrt (c : ℝ) * ‖x‖) * (Real.sqrt (c : ℝ) * ‖y‖) := by
          rw [Real.sqrt_mul c.coe_nonneg, Real.sqrt_mul c.coe_nonneg,
            Real.sqrt_sq (norm_nonneg x), Real.sqrt_sq (norm_nonneg y)]
      _ = (Real.sqrt (c : ℝ) * Real.sqrt (c : ℝ)) * ‖x‖ * ‖y‖ := by ring
      _ = (c : ℝ) * ‖x‖ * ‖y‖ := by rw [Real.mul_self_sqrt c.coe_nonneg]
  · rw [covarianceBilin_of_not_memLp hLp, norm_zero]
    exact c.coe_nonneg

/-- **Covariance norm bound for `HasSubgaussianVectorMGF`**: on a probability space, every
random vector satisfying `HasSubgaussianVectorMGF X μ σ P` satisfies
`‖covarianceBilin (P.map X)‖ ≤ σ ^ 2`. -/
theorem opNorm_covarianceBilin_le_of_hasSubgaussianVectorMGF {n : Type*} [Fintype n]
    {X : Ω → EuclideanSpace ℝ n} {μ : EuclideanSpace ℝ n} {σ : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : HasSubgaussianVectorMGF X μ σ P) :
    ‖ProbabilityTheory.covarianceBilin (P.map X)‖ ≤ σ ^ 2 := by
  have hvec := (hasSubgaussianVectorMGF_iff_isSubgaussianVec.mp hX).2
  exact opNorm_covarianceBilin_le_of_isSubgaussianVec hX.aemeasurable hvec

end CovarianceOpNorm

/-! ### 4. $\varepsilon$-Net Euclidean Norm Concentration -/

section NormConcentration

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma five_pow_le_exp_two_mul (d : ℕ) : (5 : ℝ) ^ d ≤ Real.exp (2 * (d : ℝ)) := by
  have h5 : (5 : ℝ) ≤ Real.exp 2 := by
    have he : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hsq]
    nlinarith
  calc (5 : ℝ) ^ d ≤ (Real.exp 2) ^ d := pow_le_pow_left₀ (by norm_num) h5 d
    _ = Real.exp (2 * (d : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- **$\varepsilon$-net Euclidean norm tail bound for `IsSubgaussianVec`**: for every dimension
$d \in \mathbb{N}$, positive variance proxy $c > 0$, $c$-sub-Gaussian random vector
$Z : \Omega \to \mathbb{R}^d$, and deviation $t \ge 0$,
$$P^{\mathrm{real}}\bigl(\{\|Z\|_2 \ge 4 \sqrt{c}\,(\sqrt{d} + t)\}\bigr) \le 2 e^{-t^2}.$$ -/
theorem isSubgaussianVec_norm_max_tail {d : ℕ} {Z : Ω → EuclideanSpace ℝ (Fin d)}
    {c : ℝ≥0} {P : Measure Ω} (hZ : IsSubgaussianVec Z c P) (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | 4 * Real.sqrt (c : ℝ) * (Real.sqrt d + t) ≤ ‖Z ω‖} ≤ 2 * Real.exp (-t ^ 2) := by
  set r : ℝ := 4 * Real.sqrt (c : ℝ) * (Real.sqrt d + t)
  have hr : 0 ≤ r := by positivity
  have hbase := hZ.measure_norm_ge_le_five_pow_mul_exp hc hr
  have hcpos : (0 : ℝ) < (c : ℝ) := hc
  have hquad : 2 * (d : ℝ) + t ^ 2 ≤ r ^ 2 / (8 * (c : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hsq : r ^ 2 = 16 * (c : ℝ) * ((d : ℝ) + 2 * Real.sqrt d * t + t ^ 2) := by
      dsimp [r]
      rw [mul_pow, mul_pow, Real.sq_sqrt hcpos.le]
      have hdsq : (Real.sqrt d + t) ^ 2 = (d : ℝ) + 2 * Real.sqrt d * t + t ^ 2 := by
        have := Real.sq_sqrt (Nat.cast_nonneg d)
        ring_nf
        linarith
      rw [hdsq]
      ring
    rw [hsq]
    have hcross : 0 ≤ Real.sqrt d * t := mul_nonneg (Real.sqrt_nonneg _) ht
    nlinarith
  have hexp : (5 : ℝ) ^ d * Real.exp (-r ^ 2 / (8 * (c : ℝ))) ≤ Real.exp (-t ^ 2) := by
    calc (5 : ℝ) ^ d * Real.exp (-r ^ 2 / (8 * (c : ℝ)))
        ≤ Real.exp (2 * (d : ℝ)) * Real.exp (-(2 * (d : ℝ) + t ^ 2)) :=
          mul_le_mul (five_pow_le_exp_two_mul d)
            (Real.exp_le_exp.mpr (by rw [neg_div]; linarith))
            (Real.exp_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (-t ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  have htwo : Real.exp (-t ^ 2) ≤ 2 * Real.exp (-t ^ 2) := by linarith [Real.exp_pos (-t ^ 2)]
  exact (hbase.trans hexp).trans htwo

/-- **$\varepsilon$-net Euclidean norm tail bound for `HasSubgaussianVectorMGF`**: for every
$d \in \mathbb{N}$, $\sigma > 0$, vector $X$ satisfying `HasSubgaussianVectorMGF X μ σ P`, and
$t \ge 0$,
$$P^{\mathrm{real}}\bigl(\{\|X - \mu\|_2 \ge 4 \sigma\,(\sqrt{d} + t)\}\bigr)
  \le 2 e^{-t^2}.$$ -/
theorem hasSubgaussianVectorMGF_norm_sub_tail {d : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} {μ : EuclideanSpace ℝ (Fin d)} {σ : ℝ} {P : Measure Ω}
    (hX : HasSubgaussianVectorMGF X μ σ P) (hσ : 0 < σ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | 4 * σ * (Real.sqrt d + t) ≤ ‖X ω - μ‖} ≤ 2 * Real.exp (-t ^ 2) := by
  have hvec := (hasSubgaussianVectorMGF_iff_isSubgaussianVec.mp hX).2
  have hc : (0 : ℝ≥0) < NNReal.mk (σ ^ 2) (sq_nonneg σ) := by
    change (0 : ℝ) < σ ^ 2
    positivity
  have h := isSubgaussianVec_norm_max_tail hvec hc ht
  have hsqrt : Real.sqrt ((NNReal.mk (σ ^ 2) (sq_nonneg σ) : ℝ≥0) : ℝ) = σ := by
    change Real.sqrt (σ ^ 2) = σ
    exact Real.sqrt_sq hσ.le
  rwa [hsqrt] at h

end NormConcentration

/-! ### 5. Non-Vacuity Witnesses and Negative Examples -/

section Witnesses

/-- Standard Gaussian witness: the identity vector on $\mathbb{R}^2$ under
`stdGaussian (EuclideanSpace ℝ (Fin 2))` satisfies `IsSubgaussianVec` with variance proxy $1$
via the `HasSubgaussianVectorMGF ↔ IsSubgaussianVec` bridge. -/
theorem isSubgaussianVec_stdGaussian_fin_two :
    IsSubgaussianVec (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 1
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
  have hgauss := exists_hasSubgaussianVectorMGF_and_not_hasSubgaussianVectorMGF.1
  have h := (hasSubgaussianVectorMGF_iff_isSubgaussianVec.mp hgauss).2
  have h1 : NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1) = (1 : ℝ≥0) := NNReal.coe_injective (by norm_num)
  rw [h1] at h
  simpa using h

/-- Rademacher vector witness: `rademacherEuclideanVec (Fin 2)` satisfies
`HasSubgaussianVectorMGF` centered at $0$ with parameter $1$. -/
theorem hasSubgaussianVectorMGF_rademacherEuclideanVec :
    HasSubgaussianVectorMGF (rademacherEuclideanVec (Fin 2)) 0 1
      (rademacherProductMeasure (Fin 2)) := by
  have h := isSubgaussianVec_iff_hasSubgaussianVectorMGF.mp
    (isSubgaussianVec_rademacherEuclideanVec (Fin 2))
  simpa using h

/-- Covariance operator-norm witness on the 2-dimensional Rademacher vector:
`‖covarianceOperator (P.map Z)‖ ≤ 1`. -/
theorem opNorm_covarianceOperator_rademacherEuclideanVec_le :
    ‖ProbabilityTheory.covarianceOperator
      ((rademacherProductMeasure (Fin 2)).map (rademacherEuclideanVec (Fin 2)))‖ ≤ 1 := by
  have hmeas : AEMeasurable (rademacherEuclideanVec (Fin 2)) (rademacherProductMeasure (Fin 2)) :=
    hasSubgaussianVectorMGF_rademacherEuclideanVec.aemeasurable
  simpa using opNorm_covarianceOperator_le_of_isSubgaussianVec hmeas
    (isSubgaussianVec_rademacherEuclideanVec (Fin 2))

/-- Non-degeneracy of the 2-dimensional Rademacher covariance witness: the pushforward law lies in
$L^2$ and its covariance operator is nonzero (with $\langle \Sigma e_0, e_0 \rangle = 1$). -/
theorem covarianceOperator_rademacherEuclideanVec_ne_zero :
    ProbabilityTheory.covarianceOperator
      ((rademacherProductMeasure (Fin 2)).map (rademacherEuclideanVec (Fin 2))) ≠ 0 := by
  set P := rademacherProductMeasure (Fin 2)
  set Z := rademacherEuclideanVec (Fin 2)
  have hZmeas : AEMeasurable Z P := hasSubgaussianVectorMGF_rademacherEuclideanVec.aemeasurable
  have hprob : IsProbabilityMeasure (P.map Z) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hZmeas MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hbound : ∀ᵐ x ∂(P.map Z), ‖x‖ ≤ Real.sqrt 2 := by
    rw [ae_map_iff hZmeas (measurableSet_le continuous_norm.measurable measurable_const)]
    refine ae_of_all P fun ω ↦ ?_
    simp [Z]
  have hLp : MemLp id 2 (P.map Z) :=
    MemLp.of_bound aestronglyMeasurable_id (Real.sqrt 2) hbound
  set e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hinner : ⟪ProbabilityTheory.covarianceOperator (P.map Z) e0, e0⟫ = 1 := by
    rw [covarianceOperator_inner hLp e0 e0]
    rw [integral_map hZmeas ((continuous_const.inner continuous_id).mul
      (continuous_const.inner continuous_id)).aestronglyMeasurable]
    have hsq1 : ∀ ω, ⟪e0, Z ω⟫ * ⟪e0, Z ω⟫ = (1 : ℝ) := fun ω ↦ by
      have hval : ⟪e0, Z ω⟫ = Z ω 0 := by
        simp [e0, EuclideanSpace.inner_single_left]
      rw [hval]
      change rademacherEuclideanVec (Fin 2) ω 0 * rademacherEuclideanVec (Fin 2) ω 0 = 1
      rw [rademacherEuclideanVec_apply]
      cases ω 0 <;> norm_num
    simp [hsq1, probReal_univ]
  intro hzero
  rw [hzero] at hinner
  simp at hinner

/-- Negative vector witness: the nonzero deterministic constant vector $e_0$ under the
2-dimensional Rademacher measure fails `HasSubgaussianVectorMGF` centered at $0$ for every
parameter $\sigma$. -/
theorem not_hasSubgaussianVectorMGF_const_single_fin_two (σ : ℝ) :
    ¬ HasSubgaussianVectorMGF
      (fun _ : Fin 2 → Bool ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 σ
      (rademacherProductMeasure (Fin 2)) := by
  intro h
  have hvec := (hasSubgaussianVectorMGF_iff_isSubgaussianVec.mp h).2
  exact not_isSubgaussianVec_const_single_fin_two
    (NNReal.mk (σ ^ 2) (sq_nonneg σ)) (by simpa using hvec)

end Witnesses

end ProbabilityTheory.SubgaussianInterop
