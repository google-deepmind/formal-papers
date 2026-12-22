module

public import PaperLib.Probability.Moments.SecondMomentMatrix
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Kernel.IndepFun

import PaperLib.Probability.Independence.ConditionalFactorization
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Kernel.Condexp

/-!
# Sliced Inverse Regression and the Central Subspace

Foundational definitions and main subspace-recovery theorem for **sliced inverse regression**
(SIR; Li 1991, *J. Amer. Statist. Assoc.* 86(414), 316–327):

1. **Linear dimension-reduction subspaces (`IsLinearDRS`) and central subspace**:
   A subspace `S ⊆ ℝ^ι` is a linear dimension-reduction subspace for `(X, Y)` under `P` if `Y`
   and `X` are conditionally independent given `S.starProjection ∘ X`. The full space `⊤` is
   always a linear DRS (`isLinearDRS_top`), and `centralSubspace` is the infimum of all linear
   DRSs (`centralSubspace_le_of_isLinearDRS`).
2. **Linearity condition (`IsLinearCondExp`)**:
   For some spanning family `β : Fin d → S`, the conditional expectation
   `E[X | ⟪β₁, X⟫, …, ⟪β_d, X⟫]` is almost surely an affine function of
   `(⟪β₁, X⟫, …, ⟪β_d, X⟫)`.
3. **Slice moments and law of total covariance**:
   Conditional slice means `condSliceMean`, conditional slice covariances `condSliceCov`, pooled
   within-slice covariance `pooledSliceCov`, and the law of total covariance across slices
   (`covMatrix_eq_pooledSliceCov_add_between`).
4. **SIR fundamental subspace theorem (`sir_centered_slice_mean_mem_cov_range`)**:
   Under `IsLinearDRS` and `IsLinearCondExp`, for every measurable slicing map `slice : β → Fin H`
   and every non-null slice `h`, the centered slice mean `E[X | slice(Y) = h] - E[X]` belongs to
   the range of `Cov(X)` restricted to `S`.

## Main declarations

- `IsLinearDRS`, `isLinearDRS_def`
- `centralSubspace`, `centralSubspace_def`, `centralSubspace_le_of_isLinearDRS`, `isLinearDRS_top`
- `IsLinearCondExp`, `isLinearCondExp_def`
- `condSliceMean`, `condSliceMean_def`, `condSliceMean_apply`
- `condSliceCov`, `condSliceCov_def`, `condSliceCov_apply`
- `pooledSliceCov`, `pooledSliceCov_def`, `pooledSliceCov_apply`
- `covMatrix_eq_pooledSliceCov_add_between`
- `sir_centered_slice_mean_mem_cov_range`

## References

* Derik T. Boonstra, Rakheon Kim, Dean M. Young, *Subspace Ordering for Maximum Response
  Preservation in Sufficient Dimension Reduction*, arXiv:2510.27593 (2025) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Matrix WithLp
open scoped ENNReal InnerProductSpace NNReal ProbabilityTheory RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Section 1: Linear dimension-reduction subspaces and central subspace -/

private lemma condIndepFun_of_measurable_left' {Ω α γ : Type*} {m' mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] [MeasurableSpace α] [MeasurableSpace γ] (hm' : m' ≤ mΩ)
    {P : Measure[mΩ] Ω} [IsFiniteMeasure P] {Y : Ω → α} (hY : @Measurable Ω α m' _ Y)
    {X : Ω → γ} (hX : @Measurable Ω γ mΩ _ X) : CondIndepFun m' hm' Y X P := by
  rw [condIndepFun_iff_condIndep,
    condIndep_iff (hm₁ := Measurable.comap_le fun _ hs ↦ hm' _ (hY hs))
      (hm₂ := Measurable.comap_le hX)]
  intro t1 t2 ht1 ht2
  have ht1' : MeasurableSet[m'] t1 := Measurable.comap_le hY t1 ht1
  have ht1_m : MeasurableSet[mΩ] t1 := hm' t1 ht1'
  have ht2_m : MeasurableSet[mΩ] t2 := Measurable.comap_le hX t2 ht2
  have hsm1 : StronglyMeasurable[m'] (t1.indicator (fun _ ↦ (1 : ℝ))) :=
    (stronglyMeasurable_const (b := (1 : ℝ))).indicator ht1'
  have hint2 : Integrable (t2.indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator ht2_m
  have hind : (t1 ∩ t2).indicator (fun _ ↦ (1 : ℝ)) =
      t1.indicator (fun _ ↦ (1 : ℝ)) * t2.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; by_cases h1 : ω ∈ t1 <;> by_cases h2 : ω ∈ t2 <;> simp [h1, h2]
  have hce1 : condExp m' P (t1.indicator (fun _ ↦ (1 : ℝ))) = t1.indicator (fun _ ↦ (1 : ℝ)) :=
    condExp_of_stronglyMeasurable hm' hsm1 ((integrable_const (1 : ℝ)).indicator ht1_m)
  rw [hind, hce1]
  exact condExp_mul_of_stronglyMeasurable_left hsm1
    (hint2.bdd_mul (c := 1) (hsm1.mono hm').aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by by_cases h : ω ∈ t1 <;> simp [h])) hint2

section CentralSubspace

variable {Ω ι β : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Fintype ι]
  [MeasurableSpace β]

/-- A subspace `S ⊆ ℝ^ι` is a **linear dimension-reduction subspace** (linear DRS) for `(X, Y)`
under `P` if `Y` and `X` are conditionally independent given the orthogonal projection
`S.starProjection ∘ X`. -/
@[expose] def IsLinearDRS (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → EuclideanSpace ℝ ι)
    (hX : Measurable X) (Y : Ω → β) (S : Submodule ℝ (EuclideanSpace ℝ ι)) : Prop :=
  CondIndepFun (MeasurableSpace.comap (fun ω ↦ S.starProjection (X ω)) inferInstance)
    (Measurable.comap_le (S.starProjection.continuous.measurable.comp hX)) Y X P

theorem isLinearDRS_def (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → EuclideanSpace ℝ ι)
    (hX : Measurable X) (Y : Ω → β) (S : Submodule ℝ (EuclideanSpace ℝ ι)) :
    IsLinearDRS P X hX Y S ↔
      CondIndepFun (MeasurableSpace.comap (fun ω ↦ S.starProjection (X ω)) inferInstance)
        (Measurable.comap_le (S.starProjection.continuous.measurable.comp hX)) Y X P :=
  Iff.rfl

/-- The **central subspace** of `Y` given `X` under `P`, defined as the infimum (intersection) of
all linear dimension-reduction subspaces. -/
@[expose] def centralSubspace (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → EuclideanSpace ℝ ι)
    (hX : Measurable X) (Y : Ω → β) : Submodule ℝ (EuclideanSpace ℝ ι) :=
  sInf {S : Submodule ℝ (EuclideanSpace ℝ ι) | IsLinearDRS P X hX Y S}

theorem centralSubspace_def (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → EuclideanSpace ℝ ι)
    (hX : Measurable X) (Y : Ω → β) :
    centralSubspace P X hX Y =
      sInf {S : Submodule ℝ (EuclideanSpace ℝ ι) | IsLinearDRS P X hX Y S} := rfl

/-- Every linear dimension-reduction subspace contains the central subspace. -/
theorem centralSubspace_le_of_isLinearDRS {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} {hX : Measurable X} {Y : Ω → β}
    {S : Submodule ℝ (EuclideanSpace ℝ ι)} (hS : IsLinearDRS P X hX Y S) :
    centralSubspace P X hX Y ≤ S := sInf_le hS

/-- The ambient space `⊤` is always a linear dimension-reduction subspace. -/
theorem isLinearDRS_top (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → EuclideanSpace ℝ ι)
    (hX : Measurable X) {Y : Ω → β} (hY : Measurable Y) : IsLinearDRS P X hX Y ⊤ := by
  rw [isLinearDRS_def]
  have hm_eq : MeasurableSpace.comap
      (fun ω ↦ (⊤ : Submodule ℝ (EuclideanSpace ℝ ι)).starProjection (X ω)) inferInstance =
      MeasurableSpace.comap X inferInstance := by simp [Submodule.starProjection_top']
  simp_rw [hm_eq]
  exact (condIndepFun_of_measurable_left' (P := P) (Measurable.comap_le hX)
    (comap_measurable X) hY).symm

end CentralSubspace

/-! ### Section 2: Linearity condition and slice moments -/

section SliceMoments

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- **Linearity condition**: for some spanning family `β : Fin d → S`, the conditional
expectation `E[X | ⟪β₁, X⟫, …, ⟪β_d, X⟫]` is almost surely an affine function of
`(⟪β₁, X⟫, …, ⟪β_d, X⟫)`. -/
@[expose] def IsLinearCondExp [Fintype ι] (P : Measure Ω) (X : Ω → EuclideanSpace ℝ ι)
    (S : Submodule ℝ (EuclideanSpace ℝ ι)) : Prop :=
  ∃ (d : ℕ) (β : Fin d → EuclideanSpace ℝ ι) (a : EuclideanSpace ℝ ι)
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ ι),
    Submodule.span ℝ (Set.range β) = S ∧
    ∀ᵐ ω ∂P, P[X | MeasurableSpace.comap
      (fun ω' ↦ WithLp.toLp 2 (fun k ↦ ⟪β k, X ω'⟫)) inferInstance] ω =
      a + L (WithLp.toLp 2 (fun k ↦ ⟪β k, X ω⟫))

theorem isLinearCondExp_def [Fintype ι] (P : Measure Ω) (X : Ω → EuclideanSpace ℝ ι)
    (S : Submodule ℝ (EuclideanSpace ℝ ι)) :
    IsLinearCondExp P X S ↔
      ∃ (d : ℕ) (β : Fin d → EuclideanSpace ℝ ι) (a : EuclideanSpace ℝ ι)
        (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ ι),
        Submodule.span ℝ (Set.range β) = S ∧
        ∀ᵐ ω ∂P, P[X | MeasurableSpace.comap
          (fun ω' ↦ WithLp.toLp 2 (fun k ↦ ⟪β k, X ω'⟫)) inferInstance] ω =
          a + L (WithLp.toLp 2 (fun k ↦ ⟪β k, X ω⟫)) := Iff.rfl

/-- Conditional mean `E[X | Ỹ = h]` of `X` in slice `h`. -/
@[expose] def condSliceMean [Fintype ι] (P : Measure Ω) (X : Ω → EuclideanSpace ℝ ι) {H : ℕ}
    (Ytilde : Ω → Fin H) (h : Fin H) : EuclideanSpace ℝ ι :=
  ∫ ω, X ω ∂(P[|{ω | Ytilde ω = h}])

theorem condSliceMean_def [Fintype ι] (P : Measure Ω) (X : Ω → EuclideanSpace ℝ ι) {H : ℕ}
    (Ytilde : Ω → Fin H) (h : Fin H) :
    condSliceMean P X Ytilde h = ∫ ω, X ω ∂(P[|{ω | Ytilde ω = h}]) := rfl

@[simp] theorem condSliceMean_apply [Fintype ι] (P : Measure Ω) (X : Ω → EuclideanSpace ℝ ι) {H : ℕ}
    (Ytilde : Ω → Fin H) (h : Fin H) (i : ι) :
    condSliceMean P X Ytilde h i = (∫ ω, X ω ∂(P[|{ω | Ytilde ω = h}])) i := rfl

/-- Conditional covariance matrix `Cov(X | Ỹ = h)` of `X` in slice `h`. -/
@[expose] def condSliceCov (P : Measure Ω) (X : Ω → EuclideanSpace ℝ ι) {H : ℕ}
    (Ytilde : Ω → Fin H) (h : Fin H) : Matrix ι ι ℝ :=
  TauCeti.covMatrix ((P[|{ω | Ytilde ω = h}]).map X)

theorem condSliceCov_def (P : Measure Ω) (X : Ω → EuclideanSpace ℝ ι) {H : ℕ}
    (Ytilde : Ω → Fin H) (h : Fin H) :
    condSliceCov P X Ytilde h = TauCeti.covMatrix ((P[|{ω | Ytilde ω = h}]).map X) := rfl

@[simp] theorem condSliceCov_apply (P : Measure Ω) (X : Ω → EuclideanSpace ℝ ι) {H : ℕ}
    (Ytilde : Ω → Fin H) (h : Fin H) (i j : ι) :
    condSliceCov P X Ytilde h i j = TauCeti.covMatrix ((P[|{ω | Ytilde ω = h}]).map X) i j := rfl

/-- Pooled within-slice covariance matrix `∑_h P(Ỹ = h) Cov(X | Ỹ = h)`. -/
@[expose] def pooledSliceCov (P : Measure Ω) (X : Ω → EuclideanSpace ℝ ι) {H : ℕ}
    (Ytilde : Ω → Fin H) : Matrix ι ι ℝ :=
  ∑ h : Fin H, P.real {ω | Ytilde ω = h} • condSliceCov P X Ytilde h

theorem pooledSliceCov_def (P : Measure Ω) (X : Ω → EuclideanSpace ℝ ι) {H : ℕ}
    (Ytilde : Ω → Fin H) :
    pooledSliceCov P X Ytilde =
      ∑ h : Fin H, P.real {ω | Ytilde ω = h} • condSliceCov P X Ytilde h := rfl

theorem pooledSliceCov_apply (P : Measure Ω) (X : Ω → EuclideanSpace ℝ ι) {H : ℕ}
    (Ytilde : Ω → Fin H) (i j : ι) :
    pooledSliceCov P X Ytilde i j =
      ∑ h : Fin H, P.real {ω | Ytilde ω = h} * condSliceCov P X Ytilde h i j := by
  simp only [pooledSliceCov_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

end SliceMoments

/-! ### Section 3: Law of total covariance across slices -/

section LawOfTotalCovariance

private lemma isProbabilityMeasure_cond_of_real_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Set Ω} (hpos : 0 < P.real A) :
    IsProbabilityMeasure (P[|A]) := by
  have hne : P A ≠ 0 := by intro h0; simp [Measure.real, h0] at hpos
  exact ⟨by simp [ProbabilityTheory.cond, ENNReal.inv_mul_cancel hne (measure_ne_top P A)]⟩

private lemma memLp_cond_of_real_pos {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} {A : Set Ω}
    (hpos : 0 < P.real A) {X : Ω → E} (hX : MemLp X 2 P) : MemLp X 2 (P[|A]) := by
  have hne : P A ≠ 0 := by intro h0; simp [Measure.real, h0] at hpos
  change MemLp X 2 ((P A)⁻¹ • P.restrict A)
  exact (hX.restrict A).smul_measure (ENNReal.inv_ne_top.mpr hne)

private lemma real_smul_integral_cond {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure Ω}
    {A : Set Ω} (hpos : 0 < P.real A) (f : Ω → E) :
    P.real A • ∫ ω, f ω ∂(P[|A]) = ∫ ω in A, f ω ∂P := by
  change P.real A • ∫ ω, f ω ∂((P A)⁻¹ • P.restrict A) = ∫ ω in A, f ω ∂P
  rw [integral_smul_measure, ENNReal.toReal_inv, ← Measure.real]
  exact smul_inv_smul₀ hpos.ne' _

/-- **Law of total covariance across slices**: the total covariance matrix decomposes into the
pooled within-slice covariance plus the between-slice covariance of conditional slice means. -/
theorem covMatrix_eq_pooledSliceCov_add_between {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ ι}
    (hXL2 : MemLp X 2 P) {H : ℕ} {Ytilde : Ω → Fin H}
    (hYtilde : Measurable Ytilde) (hpos : ∀ h : Fin H, 0 < P.real {ω | Ytilde ω = h}) :
    TauCeti.covMatrix (P.map X) =
      pooledSliceCov P X Ytilde +
        ∑ h : Fin H, P.real {ω | Ytilde ω = h} •
          Matrix.vecMulVec (condSliceMean P X Ytilde h - ∫ ω, X ω ∂P).ofLp
            (condSliceMean P X Ytilde h - ∫ ω, X ω ∂P).ofLp := by
  let A : Fin H → Set Ω := fun h ↦ {ω | Ytilde ω = h}
  have hA_meas : ∀ h, MeasurableSet (A h) := fun h ↦ hYtilde (measurableSet_singleton h)
  have hA_disj : Pairwise (Function.onFun Disjoint A) := fun h₁ h₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2; exact hne (h1.symm.trans h2)
  have hA_union : (⋃ h : Fin H, A h) = Set.univ := by ext ω; simp [A]
  have hprob_h : ∀ h, IsProbabilityMeasure (P[|A h]) :=
    fun h ↦ isProbabilityMeasure_cond_of_real_pos (hpos h)
  have hXL2_h : ∀ h, MemLp X 2 (P[|A h]) := fun h ↦ memLp_cond_of_real_pos (hpos h) hXL2
  have hsum_w : ∑ h : Fin H, P.real (A h) = 1 := by
    rw [← measureReal_iUnion_fintype hA_disj hA_meas, hA_union, probReal_univ]
  have hsum_mean : ∑ h : Fin H, P.real (A h) • condSliceMean P X Ytilde h = ∫ ω, X ω ∂P := by
    have hXint : Integrable X P := hXL2.integrable one_le_two
    calc ∑ h : Fin H, P.real (A h) • condSliceMean P X Ytilde h
        = ∑ h : Fin H, ∫ ω in A h, X ω ∂P :=
          Finset.sum_congr rfl fun h _ ↦ real_smul_integral_cond (hpos h) X
      _ = ∫ ω in ⋃ h : Fin H, A h, X ω ∂P :=
          (integral_iUnion_fintype hA_meas hA_disj fun _ ↦ hXint.integrableOn).symm
      _ = ∫ ω, X ω ∂P := by rw [hA_union, setIntegral_univ]
  have hsum_sm : secondMomentMatrix P X =
      ∑ h : Fin H, P.real (A h) • secondMomentMatrix (P[|A h]) X := by
    ext i j
    have hi : MemLp (fun ω ↦ X ω i) 2 P := by
      simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
        (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hXL2
    have hj : MemLp (fun ω ↦ X ω j) 2 P := by
      simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
        (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hXL2
    have hij : Integrable (fun ω ↦ X ω i * X ω j) P := hi.integrable_mul hj
    simp only [secondMomentMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    calc ∫ ω, X ω i * X ω j ∂P
        = ∫ ω in ⋃ h : Fin H, A h, X ω i * X ω j ∂P := by rw [hA_union, setIntegral_univ]
      _ = ∑ h : Fin H, ∫ ω in A h, X ω i * X ω j ∂P :=
          integral_iUnion_fintype hA_meas hA_disj fun _ ↦ hij.integrableOn
      _ = ∑ h : Fin H, P.real (A h) * ∫ ω, X ω i * X ω j ∂(P[|A h]) :=
          Finset.sum_congr rfl fun h _ ↦ (real_smul_integral_cond (hpos h) _).symm
  have htot := secondMomentMatrix_eq_covMatrix_add_outer hXL2
  have hsub (h : Fin H) :=
    @secondMomentMatrix_eq_covMatrix_add_outer Ω ι _ _ (P[|A h]) (hprob_h h) X (hXL2_h h)
  rw [htot] at hsum_sm
  simp_rw [hsub] at hsum_sm
  ext i j
  have hij := congrArg (fun M : Matrix ι ι ℝ ↦ M i j) hsum_sm
  have hmi : ∑ h : Fin H, P.real (A h) * (condSliceMean P X Ytilde h).ofLp i =
      (∫ ω, X ω ∂P).ofLp i := by
    simpa [Finset.sum_apply] using congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp i) hsum_mean
  have hmj : ∑ h : Fin H, P.real (A h) * (condSliceMean P X Ytilde h).ofLp j =
      (∫ ω, X ω ∂P).ofLp j := by
    simpa [Finset.sum_apply] using congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp j) hsum_mean
  simp only [condSliceMean_def] at hmi hmj
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    PiLp.sub_apply, smul_eq_mul, condSliceCov_def, pooledSliceCov_def, condSliceMean_def]
    at hij ⊢
  have hexp : ∑ h : Fin H, P.real (A h) *
      (((∫ ω, X ω ∂P[|A h]).ofLp i - (∫ ω, X ω ∂P).ofLp i) *
        ((∫ ω, X ω ∂P[|A h]).ofLp j - (∫ ω, X ω ∂P).ofLp j)) =
      (∑ h : Fin H, P.real (A h) *
        ((∫ ω, X ω ∂P[|A h]).ofLp i * (∫ ω, X ω ∂P[|A h]).ofLp j)) -
      (∑ h : Fin H, P.real (A h) * (∫ ω, X ω ∂P[|A h]).ofLp i) *
        (∫ ω, X ω ∂P).ofLp j -
      (∫ ω, X ω ∂P).ofLp i *
        (∑ h : Fin H, P.real (A h) * (∫ ω, X ω ∂P[|A h]).ofLp j) +
      (∑ h : Fin H, P.real (A h)) *
        ((∫ ω, X ω ∂P).ofLp i * (∫ ω, X ω ∂P).ofLp j) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun h _ ↦ by ring
  rw [hexp, hmi, hmj, hsum_w]
  simp_rw [mul_add, Finset.sum_add_distrib] at hij
  linarith

end LawOfTotalCovariance

/-! ### Section 4: Fundamental subspace theorem of Sliced Inverse Regression -/

section MainTheorem

private lemma comap_proj_eq_comap_inner {Ω ι : Type*} [Fintype ι]
    (X : Ω → EuclideanSpace ℝ ι) {S : Submodule ℝ (EuclideanSpace ℝ ι)} {d : ℕ}
    (β : Fin d → EuclideanSpace ℝ ι) (hspan : Submodule.span ℝ (Set.range β) = S) :
    MeasurableSpace.comap (fun ω ↦ S.starProjection (X ω)) inferInstance =
      MeasurableSpace.comap (fun ω ↦ WithLp.toLp 2 (fun k ↦ ⟪β k, X ω⟫)) inferInstance := by
  let T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun k ↦ ⟪β k, x⟫)
      map_add' := fun x y ↦ by ext k; simp [inner_add_right]
      map_smul' := fun c x ↦ by ext k; simp [inner_smul_right] }
  have hT_proj : ∀ x, T (S.starProjection x) = T x := by
    intro x; ext k
    have hβk : β k ∈ S := hspan ▸ Submodule.subset_span (Set.mem_range_self k)
    change ⟪β k, S.starProjection x⟫ = ⟪β k, x⟫
    rw [← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hβk]
  have hker : LinearMap.ker (T.domRestrict S) = ⊥ := by
    rw [LinearMap.ker_eq_bot']; intro s hs
    have hs_orth : (s : EuclideanSpace ℝ ι) ∈ Sᗮ := by
      rw [Submodule.mem_orthogonal]; intro u hu; rw [← hspan] at hu
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ h1 h2 ↦ by simp [inner_add_left, h1, h2])
        (fun c _ _ h1 ↦ by simp [inner_smul_left, h1]) hu
      rintro _ ⟨k, rfl⟩
      have hsk : T (s : EuclideanSpace ℝ ι) k = 0 := congrArg (fun v ↦ v k) hs
      simpa [T, real_inner_comm] using hsk
    have hbot : (s : EuclideanSpace ℝ ι) ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ ι)) := by
      rw [← Submodule.inf_orthogonal_eq_bot S]; exact ⟨s.property, hs_orth⟩
    rw [Submodule.mem_bot] at hbot; exact Subtype.ext hbot
  obtain ⟨G, hG⟩ := LinearMap.exists_leftInverse_of_injective (T.domRestrict S) hker
  let G' : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ ι := S.subtype.comp G
  have hG'_proj : ∀ x, G' (T x) = S.starProjection x := by
    intro x; rw [← hT_proj x]
    exact congrArg Subtype.val
      (LinearMap.congr_fun hG ⟨S.starProjection x, S.starProjection_apply_mem x⟩)
  apply le_antisymm
  · have hG'_meas : Measurable G' := G'.continuous_of_finiteDimensional.measurable
    rintro s ⟨U, hU, rfl⟩
    refine ⟨G' ⁻¹' U, hG'_meas hU, ?_⟩
    ext ω; exact (congrArg (· ∈ U) (hG'_proj (X ω))).to_iff
  · have hT_meas : Measurable T := T.continuous_of_finiteDimensional.measurable
    rintro s ⟨U, hU, rfl⟩
    refine ⟨T ⁻¹' U, hT_meas hU, ?_⟩
    ext ω; exact (congrArg (· ∈ U) (hT_proj (X ω))).to_iff

private lemma condExp_inner_sub_mean_ae_zero {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ ι}
    (hX : Measurable X) (hXL2 : MemLp X 2 P) {S : Submodule ℝ (EuclideanSpace ℝ ι)}
    (hLin : IsLinearCondExp P X S) {w : EuclideanSpace ℝ ι}
    (hw : w ∈ (LinearMap.range ((TauCeti.covMatrix (P.map X)).toEuclideanLin.domRestrict S))ᗮ) :
    P[fun ω ↦ ⟪w, X ω - ∫ ω', X ω' ∂P⟫ |
      MeasurableSpace.comap (fun ω ↦ S.starProjection (X ω)) inferInstance] =ᵐ[P] 0 := by
  rcases hLin with ⟨d, β, a, L, hspan, hce⟩
  have hmS : MeasurableSpace.comap (fun ω ↦ S.starProjection (X ω)) inferInstance ≤
      ‹MeasurableSpace Ω› :=
    Measurable.comap_le (S.starProjection.continuous.measurable.comp hX)
  have hm_eq := comap_proj_eq_comap_inner X β hspan
  let φ : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ ⟪w, L (WithLp.toLp 2 (fun k ↦ ⟪β k, y⟫))⟫
      map_add' := fun x y ↦ by
        have h : (WithLp.toLp 2 fun k ↦ ⟪β k, x + y⟫) =
            (WithLp.toLp 2 fun k ↦ ⟪β k, x⟫) + WithLp.toLp 2 fun k ↦ ⟪β k, y⟫ := by
          ext k; simp [inner_add_right]
        rw [h, map_add, inner_add_right]
      map_smul' := fun c x ↦ by
        have h : (WithLp.toLp 2 fun k ↦ ⟪β k, c • x⟫) =
            c • WithLp.toLp 2 fun k ↦ ⟪β k, x⟫ := by
          ext k; simp [inner_smul_right]
        rw [h, map_smul, inner_smul_right]; rfl }
  let s₀ : EuclideanSpace ℝ ι :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm φ.toContinuousLinearMap
  have hs₀_apply : ∀ y, ⟪s₀, y⟫ = ⟪w, L (WithLp.toLp 2 (fun k ↦ ⟪β k, y⟫))⟫ := fun y ↦ by
    change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) s₀) y = φ y
    rw [LinearIsometryEquiv.apply_symm_apply]; rfl
  have hs₀_mem : s₀ ∈ S := by
    rw [← Submodule.orthogonal_orthogonal S, Submodule.mem_orthogonal]; intro z hz
    rw [real_inner_comm, hs₀_apply]
    have h0 : (WithLp.toLp 2 fun k ↦ ⟪β k, z⟫) = 0 := by
      ext k
      have hβk : β k ∈ S := hspan ▸ Submodule.subset_span (Set.mem_range_self k)
      change ⟪β k, z⟫ = 0
      exact hz (β k) hβk
    rw [h0, map_zero, inner_zero_right]
  set μ : EuclideanSpace ℝ ι := ∫ ω', X ω' ∂P
  have hXint : Integrable X P := hXL2.integrable one_le_two
  have hce_w : P[fun ω ↦ ⟪w, X ω⟫ |
      MeasurableSpace.comap (fun ω ↦ S.starProjection (X ω)) inferInstance] =ᵐ[P]
      fun ω ↦ ⟪w, a⟫ + ⟪s₀, X ω⟫ := by
    have hcomp := ((innerSL ℝ w).comp_condExp_comm
      (m := MeasurableSpace.comap (fun ω ↦ S.starProjection (X ω)) inferInstance) hXint).symm
    rw [hm_eq] at hcomp ⊢
    filter_upwards [hcomp, hce] with ω h1 h2
    have h1' : P[fun ω' ↦ ⟪w, X ω'⟫ |
        MeasurableSpace.comap (fun ω' ↦ WithLp.toLp 2 (fun k ↦ ⟪β k, X ω'⟫)) inferInstance] ω =
        ⟪w, P[X | MeasurableSpace.comap
          (fun ω' ↦ WithLp.toLp 2 (fun k ↦ ⟪β k, X ω'⟫)) inferInstance] ω⟫ := h1
    rw [h1', h2, inner_add_right, hs₀_apply]
  have hint_eq : ⟪w, μ⟫ = ⟪w, a⟫ + ⟪s₀, μ⟫ := by
    calc ⟪w, μ⟫ = ∫ ω, ⟪w, X ω⟫ ∂P := by simpa using ((innerSL ℝ w).integral_comp_comm hXint).symm
      _ = ∫ ω, P[fun ω' ↦ ⟪w, X ω'⟫ |
            MeasurableSpace.comap (fun ω' ↦ S.starProjection (X ω')) inferInstance] ω ∂P :=
          (integral_condExp hmS).symm
      _ = ∫ ω, (⟪w, a⟫ + ⟪s₀, X ω⟫) ∂P := integral_congr_ae hce_w
      _ = ⟪w, a⟫ + ⟪s₀, μ⟫ := by
          rw [integral_add (f := fun _ ↦ ⟪w, a⟫) (g := fun ω ↦ ⟪s₀, X ω⟫)
            (integrable_const _) ((innerSL ℝ s₀).integrable_comp hXint),
            integral_const, probReal_univ, one_smul]
          simpa using (innerSL ℝ s₀).integral_comp_comm hXint
  let g : Ω → ℝ := fun ω ↦ ⟪w, X ω - μ⟫
  let hs : Ω → ℝ := fun ω ↦ ⟪s₀, X ω - μ⟫
  have hf_eq : P[g | MeasurableSpace.comap (fun ω ↦ S.starProjection (X ω)) inferInstance] =ᵐ[P]
      hs := by
    have hsub : P[g | MeasurableSpace.comap (fun ω ↦ S.starProjection (X ω)) inferInstance] =ᵐ[P]
        P[fun ω ↦ ⟪w, X ω⟫ |
          MeasurableSpace.comap (fun ω ↦ S.starProjection (X ω)) inferInstance] -
        P[fun _ ↦ ⟪w, μ⟫ |
          MeasurableSpace.comap (fun ω ↦ S.starProjection (X ω)) inferInstance] := by
      rw [show g = (fun ω ↦ ⟪w, X ω⟫) - (fun _ ↦ ⟪w, μ⟫) from
        funext fun ω ↦ inner_sub_right w (X ω) μ]
      exact condExp_sub ((innerSL ℝ w).integrable_comp hXint) (integrable_const _) _
    have hconst : P[fun _ ↦ ⟪w, μ⟫ |
        MeasurableSpace.comap (fun ω ↦ S.starProjection (X ω)) inferInstance] =
        fun _ ↦ ⟪w, μ⟫ := condExp_const hmS _
    filter_upwards [hsub, hce_w] with ω h1 h2
    simp only [Pi.sub_apply, hconst] at h1
    change P[g | MeasurableSpace.comap (fun ω' ↦ S.starProjection (X ω')) inferInstance] ω =
      ⟪s₀, X ω - μ⟫
    rw [h1, h2, inner_sub_right]; linarith
  have hgL2 : MemLp g 2 P := (innerSL ℝ w).comp_memLp' (hXL2.sub (memLp_const μ))
  have hsL2 : MemLp hs 2 P := (innerSL ℝ s₀).comp_memLp' (hXL2.sub (memLp_const μ))
  have hfL2 := hgL2.condExp (m := MeasurableSpace.comap (fun ω ↦ S.starProjection (X ω))
    inferInstance) one_le_two
  have hs_sm : StronglyMeasurable[MeasurableSpace.comap
      (fun ω ↦ S.starProjection (X ω)) inferInstance] hs := by
    have hs_eq : hs = (fun z ↦ ⟪s₀, z - μ⟫) ∘ (fun ω ↦ S.starProjection (X ω)) := by
      ext ω; simp only [hs, Function.comp_apply, inner_sub_right]
      rw [← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr hs₀_mem]
    rw [hs_eq]
    exact (((innerSL ℝ s₀).continuous.comp (continuous_id.sub continuous_const)).measurable.comp
      (comap_measurable _)).stronglyMeasurable
  have hcov_zero : ∫ ω, hs ω * g ω ∂P = 0 := by
    have hXm : AEMeasurable X P := hX.aemeasurable
    have hmapL2 : MemLp id 2 (P.map X) :=
      (memLp_map_measure_iff aestronglyMeasurable_id hXm).2 hXL2
    have hmean_map : ∫ z, id z ∂(P.map X) = μ := integral_map hXm aestronglyMeasurable_id
    have hbilin := covarianceBilin_apply hmapL2 w s₀
    have hmap_int : ∫ z, ⟪w, z - μ⟫ * ⟪s₀, z - μ⟫ ∂(P.map X) =
        ∫ ω, ⟪w, X ω - μ⟫ * ⟪s₀, X ω - μ⟫ ∂P :=
      integral_map hXm
        (((innerSL ℝ w).continuous.comp (continuous_id.sub continuous_const)).mul
          ((innerSL ℝ s₀).continuous.comp
            (continuous_id.sub continuous_const))).aestronglyMeasurable
    rw [hmean_map, hmap_int] at hbilin
    have hcomm : ∫ ω, hs ω * g ω ∂P = covarianceBilin (P.map X) w s₀ := by
      rw [hbilin]; exact integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm _ _)
    rw [hcomm, TauCeti.covarianceBilin_eq_covMatrix (P.map X) hmapL2 w s₀, real_inner_comm]
    rw [Submodule.mem_orthogonal] at hw
    exact hw _ ⟨⟨s₀, hs₀_mem⟩, rfl⟩
  have hsq_zero : ∫ ω,
      (P[g | MeasurableSpace.comap (fun ω' ↦ S.starProjection (X ω')) inferInstance] ω) ^ 2 ∂P =
      0 := by
    have hpull := condExp_mul_of_stronglyMeasurable_left hs_sm (hsL2.integrable_mul hgL2)
      (hgL2.integrable one_le_two)
    calc ∫ ω,
          (P[g | MeasurableSpace.comap (fun ω' ↦ S.starProjection (X ω')) inferInstance] ω) ^ 2 ∂P
        = ∫ ω, hs ω *
            P[g | MeasurableSpace.comap (fun ω' ↦ S.starProjection (X ω')) inferInstance] ω ∂P :=
          integral_congr_ae (by filter_upwards [hf_eq] with ω hω; rw [sq, ← hω])
      _ = ∫ ω, P[fun ω' ↦ hs ω' * g ω' |
            MeasurableSpace.comap (fun ω' ↦ S.starProjection (X ω')) inferInstance] ω ∂P :=
          integral_congr_ae hpull.symm
      _ = ∫ ω, hs ω * g ω ∂P := integral_condExp hmS
      _ = 0 := hcov_zero
  have hsq_ae :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hfL2.integrable_sq).mp hsq_zero
  filter_upwards [hsq_ae] with ω hω
  exact sq_eq_zero_iff.mp hω

/-- **Li (1991), Theorem 3.1**: Under the linear dimension-reduction condition `IsLinearDRS` and
the linearity condition `IsLinearCondExp` on `S`, for every measurable slicing map
`slice : β → Fin H` and every slice `h` of positive probability, the centered slice mean
`E[X | slice(Y) = h] - E[X]` lies in the range of `Cov(X)` restricted to `S`. -/
theorem sir_centered_slice_mean_mem_cov_range {Ω ι β : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Fintype ι] [DecidableEq ι] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ ι}
    (hX : Measurable X) (hXL2 : MemLp X 2 P) {Y : Ω → β} (hY : Measurable Y)
    {S : Submodule ℝ (EuclideanSpace ℝ ι)} (hDRS : IsLinearDRS P X hX Y S)
    (hLin : IsLinearCondExp P X S) {H : ℕ} {slice : β → Fin H} (hslice : Measurable slice)
    (h : Fin H) (hpos : 0 < P.real {ω | slice (Y ω) = h}) :
    condSliceMean P X (slice ∘ Y) h - ∫ ω, X ω ∂P ∈
      LinearMap.range ((TauCeti.covMatrix (P.map X)).toEuclideanLin.domRestrict S) := by
  rw [← Submodule.orthogonal_orthogonal
    (LinearMap.range ((TauCeti.covMatrix (P.map X)).toEuclideanLin.domRestrict S)),
    Submodule.mem_orthogonal]
  intro w hw
  set μ : EuclideanSpace ℝ ι := ∫ ω, X ω ∂P
  have hmS : MeasurableSpace.comap (fun ω ↦ S.starProjection (X ω)) inferInstance ≤
      ‹MeasurableSpace Ω› :=
    Measurable.comap_le (S.starProjection.continuous.measurable.comp hX)
  let A : Set Ω := {ω | slice (Y ω) = h}
  have hA : MeasurableSet A := (hslice.comp hY) (measurableSet_singleton h)
  let indA : Ω → ℝ := A.indicator 1
  let g : Ω → ℝ := fun ω ↦ ⟪w, X ω - μ⟫
  have hindA_meas : Measurable indA := measurable_const.indicator hA
  have hg_meas : Measurable g :=
    (innerSL ℝ w).continuous.measurable.comp (hX.sub measurable_const)
  have hDRS_ind_g : CondIndepFun
      (MeasurableSpace.comap (fun ω ↦ S.starProjection (X ω)) inferInstance) hmS indA g P := by
    have h2 : indA = ({h} : Set (Fin H)).indicator 1 ∘ (slice ∘ Y) := by
      ext ω; simp [indA, A, Set.indicator_apply, Pi.single_apply]
    have h3 : g = (fun x ↦ ⟪w, x - μ⟫) ∘ X := rfl
    rw [h2, h3]
    exact (hDRS.comp hslice measurable_id).comp
      (measurable_const.indicator (measurableSet_singleton h))
      ((innerSL ℝ w).continuous.measurable.comp (measurable_id.sub measurable_const))
  have hg_int : Integrable g P :=
    ((innerSL ℝ w).comp_memLp' (hXL2.sub (memLp_const μ))).integrable one_le_two
  have hprod_int : Integrable (indA * g) P :=
    hg_int.bdd_mul (c := 1) hindA_meas.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ A <;> simp [indA, hω])
  have hfact := hDRS_ind_g.condExp_mul_ae_eq hindA_meas hg_meas
    ((integrable_const (1 : ℝ)).indicator hA) hg_int hprod_int
  have hce_g := condExp_inner_sub_mean_ae_zero hX hXL2 hLin hw
  have hprod_ae_zero :
      P[indA * g | MeasurableSpace.comap (fun ω ↦ S.starProjection (X ω)) inferInstance] =ᵐ[P]
      0 := by
    filter_upwards [hfact, hce_g] with ω h1 h2
    simp only [Pi.mul_apply, Pi.zero_apply] at h1 h2 ⊢; rw [h1, h2, mul_zero]
  have hint_prod_zero : ∫ ω, indA ω * g ω ∂P = 0 := by
    calc ∫ ω, indA ω * g ω ∂P
        = ∫ ω, P[indA * g |
            MeasurableSpace.comap (fun ω' ↦ S.starProjection (X ω')) inferInstance] ω ∂P :=
          (integral_condExp hmS).symm
      _ = ∫ _, (0 : ℝ) ∂P := integral_congr_ae hprod_ae_zero
      _ = 0 := integral_zero _ _
  have hXint_h : Integrable X (P[|A]) :=
    (memLp_cond_of_real_pos hpos hXL2).integrable one_le_two
  have hslice_eq : P.real A * ⟪w, condSliceMean P X (slice ∘ Y) h - μ⟫ = 0 := by
    calc P.real A * ⟪w, condSliceMean P X (slice ∘ Y) h - μ⟫
        = P.real A * (⟪w, condSliceMean P X (slice ∘ Y) h⟫ - ⟪w, μ⟫) := by rw [inner_sub_right]
      _ = P.real A * ∫ ω, g ω ∂(P[|A]) := by
          congr 1
          have hw_comm : ∫ ω, ⟪w, X ω⟫ ∂(P[|A]) = ⟪w, condSliceMean P X (slice ∘ Y) h⟫ := by
            simpa [condSliceMean] using (innerSL ℝ w).integral_comp_comm hXint_h
          have hprob_h : IsProbabilityMeasure (P[|A]) := isProbabilityMeasure_cond_of_real_pos hpos
          simp_rw [g, inner_sub_right]
          rw [integral_sub (f := fun ω ↦ ⟪w, X ω⟫) (g := fun _ ↦ ⟪w, μ⟫)
            ((innerSL ℝ w).integrable_comp hXint_h) (integrable_const _),
            hw_comm, integral_const, probReal_univ, one_smul]
      _ = ∫ ω in A, g ω ∂P := real_smul_integral_cond hpos g
      _ = ∫ ω, indA ω * g ω ∂P := by
          rw [← integral_indicator hA]
          exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
            by_cases hω : ω ∈ A <;> simp [indA, hω])
      _ = 0 := hint_prod_zero
  exact (mul_eq_zero.mp hslice_eq).resolve_left hpos.ne'

end MainTheorem

end ProbabilityTheory
