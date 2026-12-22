module

public import PaperLib.Statistics.Semiparametric.TangentSpace.Basic
public import PaperLib.Statistics.Semiparametric.TangentSpace.Nonparametric
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Multivariate Score Operators, Fisher Information Forms, Operators, and Matrices

This module develops directional quadratic-mean differentiability and continuous linear score
operators for statistical models indexed by general real normed spaces, together with the induced
Fisher information continuous bilinear form, Hilbert-space Fisher information operator, and
finite-dimensional coordinate Fisher information matrix:

- Directional quadratic-mean scores (`HasDirectionalScoreAt`) and continuous linear score operators
  (`HasLinearScoreOpAt`) for parametric families `P : E → Measure Ω` on a real normed space `E`,
  with uniqueness, zero-mean properties, scalar homogeneity, constant-model scores, functoriality
  under continuous linear reparametrization, and semiparametric tangent-space inclusion.
- The Fisher information continuous bilinear form `fisherBilin S : E →L[ℝ] E →L[ℝ] ℝ` sending
  `(v, w)` to `⟪S v, S w⟫_ℝ`, its symmetry, positive semidefiniteness, Cauchy–Schwarz inequality,
  isotropic kernel characterization, and contravariant reparametrization.
- The self-adjoint positive Hilbert-space Fisher operator `fisherOperator S = S.adjoint.comp S` on
  a complete real inner product space `E`, and the coordinate Fisher information matrix
  `fisherMatrix S : Matrix ι ι ℝ` on `ι → ℝ`, including `posSemidef_fisherMatrix`, the exact
  nondegeneracy criterion `posDef_fisherMatrix_iff_injective`, and matrix congruence
  `fisherMatrix_comp_mulVecLin`.

## Main declarations

- `InformationTheory.HasDirectionalScoreAt`, `InformationTheory.HasLinearScoreOpAt`,
  `InformationTheory.exists_not_hasDirectionalScoreAt_bool`: directional scores, continuous linear
  score operators for `P : E → Measure Ω`, and a `[Nontrivial]` negative witness on `Bool`.
- `InformationTheory.fisherBilin`: the continuous bilinear Fisher information form
  `(v, w) ↦ ⟪S v, S w⟫_ℝ`.
- `InformationTheory.fisherOperator`: the self-adjoint positive Riesz Fisher operator
  `S.adjoint.comp S : E →L[ℝ] E`.
- `InformationTheory.fisherMatrix`: the coordinate Fisher information matrix on `ι → ℝ`, with
  `posSemidef_fisherMatrix`, `posDef_fisherMatrix_iff_injective`, and
  `fisherMatrix_comp_mulVecLin`.

## References

* Petr Taborsky, Lars Kai Hansen, *Generalization by design: Shortcuts to Generalization in Deep
  Learning*, arXiv:2107.02253 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace Matrix

namespace InformationTheory

/-! ### Directional Scores and Continuous Linear Score Operators -/

section DirectionalScore

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Directional differentiability in quadratic mean of `P : E → Measure Ω` at `θ : E` along
direction `v : E` with directional score `u : Lp ℝ 2 (P θ)`. -/
def HasDirectionalScoreAt (P : E → Measure Ω) (θ v : E) (u : Lp ℝ 2 (P θ)) : Prop :=
  IsProbabilityMeasure (P θ) ∧
    (∀ᶠ t in 𝓝 (0 : ℝ), IsProbabilityMeasure (P (θ + t • v))) ∧
    Tendsto (fun t : ℝ ↦ t⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq (P θ) (P (θ + t • v)) t u)
      (𝓝[≠] 0) (𝓝 0)

/-- Definitional unfolding of `HasDirectionalScoreAt`. -/
lemma hasDirectionalScoreAt_def (P : E → Measure Ω) (θ v : E) (u : Lp ℝ 2 (P θ)) :
    HasDirectionalScoreAt P θ v u =
      (IsProbabilityMeasure (P θ) ∧
        (∀ᶠ t in 𝓝 (0 : ℝ), IsProbabilityMeasure (P (θ + t • v))) ∧
        Tendsto (fun t : ℝ ↦ t⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq (P θ) (P (θ + t • v)) t u)
          (𝓝[≠] 0) (𝓝 0)) := by rfl

/-- Characterization of `HasDirectionalScoreAt P θ v u` by local probability-measure conditions
and directional quadratic-mean remainder convergence. -/
@[simp, grind =]
theorem hasDirectionalScoreAt_iff {P : E → Measure Ω} {θ v : E} {u : Lp ℝ 2 (P θ)} :
    HasDirectionalScoreAt P θ v u ↔
      IsProbabilityMeasure (P θ) ∧
        (∀ᶠ t in 𝓝 (0 : ℝ), IsProbabilityMeasure (P (θ + t • v))) ∧
        Tendsto (fun t : ℝ ↦ t⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq (P θ) (P (θ + t • v)) t u)
          (𝓝[≠] 0) (𝓝 0) := Iff.rfl

/-- Under `IsProbabilityMeasure (P θ)`, `HasDirectionalScoreAt P θ v u` is equivalent to
`MeasureTheory.HasDQMScoreAt` along `t ↦ P (θ + t • v)`. -/
theorem hasDirectionalScoreAt_iff_hasDQMScoreAt {P : E → Measure Ω} {θ v : E}
    [IsProbabilityMeasure (P θ)] {u : Lp ℝ 2 (P θ)} :
    HasDirectionalScoreAt P θ v u ↔
      MeasureTheory.HasDQMScoreAt (fun t : ℝ ↦ P (θ + t • v)) (P θ) u := by
  rw [hasDirectionalScoreAt_iff, MeasureTheory.hasDQMScoreAt_iff]
  exact ⟨fun h ↦ ⟨by simp, h.2.1, h.2.2⟩, fun h ↦ ⟨inferInstance, h.2.1, h.2.2⟩⟩

/-- If `P` admits a directional score at `θ` along `v`, then `P θ` is a probability measure. -/
theorem HasDirectionalScoreAt.isProbabilityMeasure {P : E → Measure Ω} {θ v : E}
    {u : Lp ℝ 2 (P θ)} (h : HasDirectionalScoreAt P θ v u) :
    IsProbabilityMeasure (P θ) := h.1

/-- Extract `MeasureTheory.HasDQMScoreAt` along `t ↦ P (θ + t • v)` from
`HasDirectionalScoreAt P θ v u`. -/
theorem HasDirectionalScoreAt.hasDQMScoreAt {P : E → Measure Ω} {θ v : E}
    [IsProbabilityMeasure (P θ)] {u : Lp ℝ 2 (P θ)} (h : HasDirectionalScoreAt P θ v u) :
    MeasureTheory.HasDQMScoreAt (fun t : ℝ ↦ P (θ + t • v)) (P θ) u :=
  hasDirectionalScoreAt_iff_hasDQMScoreAt.mp h

/-- Uniqueness of the directional score in `Lp ℝ 2 (P θ)`. -/
theorem HasDirectionalScoreAt.unique {P : E → Measure Ω} {θ v : E}
    {u₁ u₂ : Lp ℝ 2 (P θ)} (h₁ : HasDirectionalScoreAt P θ v u₁)
    (h₂ : HasDirectionalScoreAt P θ v u₂) : u₁ = u₂ := by
  have : IsProbabilityMeasure (P θ) := h₁.1
  exact h₁.hasDQMScoreAt.unique h₂.hasDQMScoreAt

/-- Along the zero direction `0 : E`, any family `P` with `IsProbabilityMeasure (P θ)` admits
directional score `0`. -/
theorem HasDirectionalScoreAt.zero_right (P : E → Measure Ω) (θ : E)
    [IsProbabilityMeasure (P θ)] : HasDirectionalScoreAt P θ 0 0 := by
  rw [hasDirectionalScoreAt_iff_hasDQMScoreAt]
  simpa using MeasureTheory.HasDQMScoreAt.const (P θ)

/-- A constant family of probability measures has directional score `0` everywhere. -/
theorem HasDirectionalScoreAt.const (P₀ : Measure Ω) [IsProbabilityMeasure P₀] (θ v : E) :
    HasDirectionalScoreAt (fun _ : E ↦ P₀) θ v 0 := by
  rw [hasDirectionalScoreAt_iff_hasDQMScoreAt]
  exact MeasureTheory.HasDQMScoreAt.const P₀

/-- Scalar homogeneity of directional scores along `c • v` for `c : ℝ`. -/
theorem HasDirectionalScoreAt.smul {P : E → Measure Ω} {θ v : E} {u : Lp ℝ 2 (P θ)}
    (h : HasDirectionalScoreAt P θ v u) (c : ℝ) :
    HasDirectionalScoreAt P θ (c • v) (c • u) := by
  have : IsProbabilityMeasure (P θ) := h.1
  rw [hasDirectionalScoreAt_iff_hasDQMScoreAt]
  have hrep := h.hasDQMScoreAt.reparam c
  have hpath : (fun s : ℝ ↦ P (θ + (c * s) • v)) = fun s : ℝ ↦ P (θ + s • (c • v)) := by
    ext s; rw [mul_comm c s, mul_smul]
  rwa [hpath] at hrep

/-- Every directional score has expectation zero under `P θ`. -/
theorem HasDirectionalScoreAt.integral_eq_zero {P : E → Measure Ω} {θ v : E}
    {u : Lp ℝ 2 (P θ)} (h : HasDirectionalScoreAt P θ v u) : ∫ x, u x ∂(P θ) = 0 := by
  have : IsProbabilityMeasure (P θ) := h.1
  exact h.hasDQMScoreAt.integral_eq_zero

/-- Every directional score belongs to `MeasureTheory.zeroMeanL2 (P θ)`. -/
theorem HasDirectionalScoreAt.mem_zeroMeanL2 {P : E → Measure Ω} {θ v : E}
    [IsFiniteMeasure (P θ)] {u : Lp ℝ 2 (P θ)} (h : HasDirectionalScoreAt P θ v u) :
    u ∈ MeasureTheory.zeroMeanL2 (P θ) :=
  MeasureTheory.mem_zeroMeanL2_iff.mpr h.integral_eq_zero

/-- Existence of a continuous linear score operator `S : E →L[ℝ] Lp ℝ 2 (P θ)` for `P` at `θ`:
along every direction `v : E`, `P` admits directional quadratic-mean score `S v` at `θ`. -/
def HasLinearScoreOpAt (P : E → Measure Ω) (θ : E) (S : E →L[ℝ] Lp ℝ 2 (P θ)) : Prop :=
  ∀ v : E, HasDirectionalScoreAt P θ v (S v)

/-- Definitional unfolding of `HasLinearScoreOpAt`. -/
lemma hasLinearScoreOpAt_def (P : E → Measure Ω) (θ : E) (S : E →L[ℝ] Lp ℝ 2 (P θ)) :
    HasLinearScoreOpAt P θ S = ∀ v : E, HasDirectionalScoreAt P θ v (S v) := by rfl

/-- Characterization of `HasLinearScoreOpAt P θ S` via directional scores along all `v : E`. -/
@[simp, grind =]
theorem hasLinearScoreOpAt_iff {P : E → Measure Ω} {θ : E} {S : E →L[ℝ] Lp ℝ 2 (P θ)} :
    HasLinearScoreOpAt P θ S ↔ ∀ v : E, HasDirectionalScoreAt P θ v (S v) := Iff.rfl

/-- If `P` admits a continuous linear score operator at `θ`, then `P θ` is a probability
measure. -/
theorem HasLinearScoreOpAt.isProbabilityMeasure {P : E → Measure Ω} {θ : E}
    {S : E →L[ℝ] Lp ℝ 2 (P θ)} (h : HasLinearScoreOpAt P θ S) :
    IsProbabilityMeasure (P θ) := (h 0).isProbabilityMeasure

/-- Uniqueness of the continuous linear score operator at `θ`. -/
theorem HasLinearScoreOpAt.unique {P : E → Measure Ω} {θ : E}
    {S₁ S₂ : E →L[ℝ] Lp ℝ 2 (P θ)} (h₁ : HasLinearScoreOpAt P θ S₁)
    (h₂ : HasLinearScoreOpAt P θ S₂) : S₁ = S₂ :=
  ContinuousLinearMap.ext fun v ↦ (h₁ v).unique (h₂ v)

/-- Every directional score `S v` has zero expectation under `P θ`. -/
theorem HasLinearScoreOpAt.integral_eq_zero {P : E → Measure Ω} {θ : E}
    {S : E →L[ℝ] Lp ℝ 2 (P θ)} (h : HasLinearScoreOpAt P θ S) (v : E) :
    ∫ x, (S v) x ∂(P θ) = 0 := (h v).integral_eq_zero

/-- Every directional score `S v` lies in `MeasureTheory.zeroMeanL2 (P θ)`. -/
theorem HasLinearScoreOpAt.mem_zeroMeanL2 {P : E → Measure Ω} {θ : E}
    [IsFiniteMeasure (P θ)] {S : E →L[ℝ] Lp ℝ 2 (P θ)}
    (h : HasLinearScoreOpAt P θ S) (v : E) :
    S v ∈ MeasureTheory.zeroMeanL2 (P θ) := (h v).mem_zeroMeanL2

/-- The range of a linear score operator at `θ` lies in `MeasureTheory.zeroMeanL2 (P θ)`. -/
theorem HasLinearScoreOpAt.range_le_zeroMeanL2 {P : E → Measure Ω} {θ : E}
    [IsFiniteMeasure (P θ)] {S : E →L[ℝ] Lp ℝ 2 (P θ)} (h : HasLinearScoreOpAt P θ S) :
    LinearMap.range S.toLinearMap ≤ MeasureTheory.zeroMeanL2 (P θ) := by
  rintro _ ⟨v, rfl⟩; exact h.mem_zeroMeanL2 v

/-- A constant family of probability measures admits `0` as its linear score operator. -/
theorem HasLinearScoreOpAt.const (P₀ : Measure Ω) [IsProbabilityMeasure P₀] (θ : E) :
    HasLinearScoreOpAt (fun _ : E ↦ P₀) θ 0 :=
  fun v ↦ HasDirectionalScoreAt.const P₀ θ v

/-- The range of `S` lies in `MeasureTheory.semiparametricTangentSpace (Set.range P) (P θ)`. -/
theorem HasLinearScoreOpAt.range_le_semiparametricTangentSpace_range {P : E → Measure Ω}
    {θ : E} [IsProbabilityMeasure (P θ)] {S : E →L[ℝ] Lp ℝ 2 (P θ)}
    (h : HasLinearScoreOpAt P θ S) :
    LinearMap.range S.toLinearMap ≤
      MeasureTheory.semiparametricTangentSpace (Set.range P) (P θ) := by
  rintro _ ⟨v, rfl⟩
  refine MeasureTheory.mem_semiparametricTangentSpace_of_mem_tangentSet ?_
  rw [MeasureTheory.mem_tangentSet_iff]
  exact ⟨fun t : ℝ ↦ P (θ + t • v), MeasureTheory.hasModelDQMScoreAt_iff.mpr
    ⟨Eventually.of_forall fun t ↦ ⟨θ + t • v, rfl⟩, (h v).hasDQMScoreAt⟩⟩

end DirectionalScore

section DirectionalScoreReparam

variable {Ω E F : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Continuous linear reparametrization of directional scores along `A : F →L[ℝ] E`. -/
theorem HasDirectionalScoreAt.comp_continuousLinearMap {P : E → Measure Ω} (A : F →L[ℝ] E)
    {η w : F} {u : Lp ℝ 2 (P (A η))} (h : HasDirectionalScoreAt P (A η) (A w) u) :
    HasDirectionalScoreAt (P ∘ A) η w u := by
  rw [hasDirectionalScoreAt_iff] at h ⊢
  have hpath : ∀ t : ℝ, (P ∘ A) (η + t • w) = P (A η + t • A w) := fun t ↦ by
    simp [Function.comp_apply, map_add, map_smul]
  simp_rw [hpath]; exact h

/-- Chain rule for continuous linear score operators under continuous linear reparametrization:
if `P` admits linear score operator `S` at `A η` for `A : F →L[ℝ] E`, then `P ∘ A` admits linear
score operator `S.comp A` at `η`. -/
theorem HasLinearScoreOpAt.comp_continuousLinearMap {P : E → Measure Ω} {A : F →L[ℝ] E}
    {η : F} {S : E →L[ℝ] Lp ℝ 2 (P (A η))} (h : HasLinearScoreOpAt P (A η) S) :
    HasLinearScoreOpAt (P ∘ A) η (S.comp A) :=
  fun w ↦ (h (A w)).comp_continuousLinearMap A

end DirectionalScoreReparam

/-! ### Fisher Information Bilinear Form -/

section FisherBilin

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Fisher information continuous bilinear form `ℐ_S : E →L[ℝ] E →L[ℝ] ℝ` associated to
`S : E →L[ℝ] Lp ℝ 2 μ`, sending `(v, w)` to `⟪S v, S w⟫_ℝ`. -/
noncomputable def fisherBilin (S : E →L[ℝ] Lp ℝ 2 μ) : E →L[ℝ] E →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp S S

/-- Definitional unfolding of `fisherBilin`. -/
lemma fisherBilin_def (S : E →L[ℝ] Lp ℝ 2 μ) :
    fisherBilin S = (innerSL ℝ).bilinearComp S S := by rfl

/-- Evaluation of `fisherBilin S` on directions `v` and `w`. -/
@[simp, grind =]
theorem fisherBilin_apply (S : E →L[ℝ] Lp ℝ 2 μ) (v w : E) :
    fisherBilin S v w = ⟪S v, S w⟫_ℝ := by rfl

/-- Integral representation `fisherBilin S v w = ∫ x, (S v) x * (S w) x ∂μ`. -/
theorem fisherBilin_apply_eq_integral (S : E →L[ℝ] Lp ℝ 2 μ) (v w : E) :
    fisherBilin S v w = ∫ x, (S v) x * (S w) x ∂μ := by
  rw [fisherBilin_apply, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [mul_comm])

/-- Symmetry of the Fisher information bilinear form. -/
theorem fisherBilin_comm (S : E →L[ℝ] Lp ℝ 2 μ) (v w : E) :
    fisherBilin S v w = fisherBilin S w v := by
  rw [fisherBilin_apply, fisherBilin_apply, real_inner_comm]

/-- Diagonal identity `fisherBilin S v v = ‖S v‖ ^ 2`. -/
theorem fisherBilin_self_eq_norm_sq (S : E →L[ℝ] Lp ℝ 2 μ) (v : E) :
    fisherBilin S v v = ‖S v‖ ^ 2 := by
  rw [fisherBilin_apply, real_inner_self_eq_norm_sq]

/-- Nonnegativity `0 ≤ fisherBilin S v v`. -/
theorem fisherBilin_self_nonneg (S : E →L[ℝ] Lp ℝ 2 μ) (v : E) :
    0 ≤ fisherBilin S v v := by
  rw [fisherBilin_self_eq_norm_sq]; positivity

/-- Positive semidefiniteness of the algebraic bilinear form underlying `fisherBilin S`. -/
theorem isPosSemidef_fisherBilin (S : E →L[ℝ] Lp ℝ 2 μ) :
    (fisherBilin S).toBilinForm.IsPosSemidef where
  eq := fisherBilin_comm S
  nonneg := fisherBilin_self_nonneg S

/-- Cauchy–Schwarz inequality `(fisherBilin S v w) ^ 2 ≤ fisherBilin S v v * fisherBilin S w w`. -/
theorem sq_fisherBilin_le (S : E →L[ℝ] Lp ℝ 2 μ) (v w : E) :
    (fisherBilin S v w) ^ 2 ≤ fisherBilin S v v * fisherBilin S w w := by
  rw [fisherBilin_self_eq_norm_sq, fisherBilin_self_eq_norm_sq, ← mul_pow,
    ← sq_abs (fisherBilin S v w), fisherBilin_apply]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (S v) (S w)) 2

/-- Isotropic directions of `fisherBilin S` coincide with the kernel of `S`. -/
@[grind =]
theorem fisherBilin_self_eq_zero_iff (S : E →L[ℝ] Lp ℝ 2 μ) (v : E) :
    fisherBilin S v v = 0 ↔ S v = 0 := by
  rw [fisherBilin_apply, inner_self_eq_zero]

/-- The zero score operator induces the zero Fisher information bilinear form. -/
@[simp]
theorem fisherBilin_zero : fisherBilin (0 : E →L[ℝ] Lp ℝ 2 μ) = 0 := by
  ext v w; simp

/-- `fisherBilin S` vanishes if and only if the score operator `S` is zero. -/
@[simp]
theorem fisherBilin_eq_zero_iff (S : E →L[ℝ] Lp ℝ 2 μ) :
    fisherBilin S = 0 ↔ S = 0 := by
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun v ↦ ?_, fun h ↦ by simp [h]⟩
  have hv0 : fisherBilin S v v = 0 := by rw [h]; rfl
  exact ((fisherBilin_self_eq_zero_iff S v).mp hv0).trans rfl

end FisherBilin

section FisherBilinComp

variable {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Reparametrization formula `fisherBilin (S.comp A) w₁ w₂ = fisherBilin S (A w₁) (A w₂)`. -/
theorem fisherBilin_comp (S : E →L[ℝ] Lp ℝ 2 μ) (A : F →L[ℝ] E) (w₁ w₂ : F) :
    fisherBilin (S.comp A) w₁ w₂ = fisherBilin S (A w₁) (A w₂) := by rfl

end FisherBilinComp

/-! ### Hilbert-Space Fisher Information Operator -/

section FisherOperator

variable {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The Fisher information operator `𝒥_S = S.adjoint.comp S : E →L[ℝ] E` on a complete real
inner product space `E`. -/
noncomputable def fisherOperator (S : E →L[ℝ] Lp ℝ 2 μ) : E →L[ℝ] E :=
  S.adjoint.comp S

/-- Definitional unfolding of `fisherOperator`. -/
lemma fisherOperator_def (S : E →L[ℝ] Lp ℝ 2 μ) :
    fisherOperator S = S.adjoint.comp S := by rfl

/-- Evaluation of `fisherOperator S` on `v : E`. -/
@[simp, grind =]
theorem fisherOperator_apply (S : E →L[ℝ] Lp ℝ 2 μ) (v : E) :
    fisherOperator S v = S.adjoint (S v) := by rfl

/-- Riesz characterization `⟪fisherOperator S v, w⟫_ℝ = fisherBilin S v w`. -/
theorem inner_fisherOperator_left (S : E →L[ℝ] Lp ℝ 2 μ) (v w : E) :
    ⟪fisherOperator S v, w⟫_ℝ = fisherBilin S v w := by
  rw [fisherOperator_apply, S.adjoint_inner_left, fisherBilin_apply]

/-- Right-slot Riesz characterization `⟪v, fisherOperator S w⟫_ℝ = fisherBilin S v w`. -/
theorem inner_fisherOperator_right (S : E →L[ℝ] Lp ℝ 2 μ) (v w : E) :
    ⟪v, fisherOperator S w⟫_ℝ = fisherBilin S v w := by
  rw [fisherOperator_apply, S.adjoint_inner_right, fisherBilin_apply]

/-- Quadratic form identity `⟪fisherOperator S v, v⟫_ℝ = ‖S v‖ ^ 2`. -/
theorem inner_fisherOperator_self (S : E →L[ℝ] Lp ℝ 2 μ) (v : E) :
    ⟪fisherOperator S v, v⟫_ℝ = ‖S v‖ ^ 2 := by
  rw [inner_fisherOperator_left, fisherBilin_self_eq_norm_sq]

/-- Nonnegativity of the quadratic form `⟪fisherOperator S v, v⟫_ℝ`. -/
theorem inner_fisherOperator_self_nonneg (S : E →L[ℝ] Lp ℝ 2 μ) (v : E) :
    0 ≤ ⟪fisherOperator S v, v⟫_ℝ := by
  rw [inner_fisherOperator_self]; positivity

/-- The Fisher operator `fisherOperator S` is self-adjoint. -/
theorem isSelfAdjoint_fisherOperator (S : E →L[ℝ] Lp ℝ 2 μ) :
    IsSelfAdjoint (fisherOperator S) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', fisherOperator_def,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

/-- The Fisher operator `fisherOperator S` is a positive continuous linear operator on `E`. -/
theorem isPositive_fisherOperator (S : E →L[ℝ] Lp ℝ 2 μ) :
    (fisherOperator S).IsPositive :=
  ContinuousLinearMap.isPositive_adjoint_comp_self S

/-- In the Loewner partial order on `E →L[ℝ] E`, `0 ≤ fisherOperator S`. -/
theorem fisherOperator_nonneg (S : E →L[ℝ] Lp ℝ 2 μ) :
    0 ≤ fisherOperator S :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_fisherOperator S)

/-- The zero score operator induces the zero Fisher information operator. -/
@[simp]
theorem fisherOperator_zero : fisherOperator (0 : E →L[ℝ] Lp ℝ 2 μ) = 0 := by
  ext v; simp

/-- `fisherOperator S` vanishes if and only if the score operator `S` is zero. -/
@[simp]
theorem fisherOperator_eq_zero_iff (S : E →L[ℝ] Lp ℝ 2 μ) :
    fisherOperator S = 0 ↔ S = 0 :=
  ContinuousLinearMap.adjoint_comp_self_eq_zero_iff

/-- `fisherOperator S` is injective if and only if `S` is injective. -/
theorem injective_fisherOperator_iff (S : E →L[ℝ] Lp ℝ 2 μ) :
    Function.Injective (fisherOperator S) ↔ Function.Injective S := by
  rw [fisherOperator_def, ContinuousLinearMap.coe_comp, S.adjoint_comp_self_injective_iff]

/-- Congruence law for `fisherOperator` under continuous linear reparametrization `A : F →L[ℝ] E`:
`fisherOperator (S.comp A) = A.adjoint.comp ((fisherOperator S).comp A)`. -/
theorem fisherOperator_comp [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (S : E →L[ℝ] Lp ℝ 2 μ) (A : F →L[ℝ] E) :
    fisherOperator (S.comp A) = A.adjoint.comp ((fisherOperator S).comp A) := by
  rw [fisherOperator_def, fisherOperator_def, ContinuousLinearMap.adjoint_comp]; rfl

end FisherOperator

/-! ### Finite-Dimensional Fisher Information Matrix -/

section FisherMatrixBasic

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [DecidableEq ι]

/-- The Fisher information matrix `I_S : Matrix ι ι ℝ` associated to a coordinate score operator
`S : (ι → ℝ) →L[ℝ] Lp ℝ 2 μ`, with `(i, j)` entry `⟪S (Pi.single i 1), S (Pi.single j 1)⟫_ℝ`. -/
noncomputable def fisherMatrix (S : (ι → ℝ) →L[ℝ] Lp ℝ 2 μ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ⟪S (Pi.single i 1), S (Pi.single j 1)⟫_ℝ

/-- Definitional unfolding of `fisherMatrix`. -/
lemma fisherMatrix_def (S : (ι → ℝ) →L[ℝ] Lp ℝ 2 μ) :
    fisherMatrix S = Matrix.of fun i j ↦ ⟪S (Pi.single i 1), S (Pi.single j 1)⟫_ℝ := by rfl

/-- Evaluation of the `(i, j)` entry of `fisherMatrix S`. -/
@[simp, grind =]
theorem fisherMatrix_apply (S : (ι → ℝ) →L[ℝ] Lp ℝ 2 μ) (i j : ι) :
    fisherMatrix S i j = ⟪S (Pi.single i 1), S (Pi.single j 1)⟫_ℝ := by rfl

/-- Integral representation of the `(i, j)` entry of `fisherMatrix S`. -/
theorem fisherMatrix_apply_eq_integral (S : (ι → ℝ) →L[ℝ] Lp ℝ 2 μ) (i j : ι) :
    fisherMatrix S i j = ∫ x, (S (Pi.single i 1)) x * (S (Pi.single j 1)) x ∂μ := by
  rw [fisherMatrix_apply, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [mul_comm])

/-- The zero coordinate score operator induces the zero Fisher information matrix. -/
@[simp]
theorem fisherMatrix_zero : fisherMatrix (0 : (ι → ℝ) →L[ℝ] Lp ℝ 2 μ) = 0 := by
  ext i j; simp

/-- Transpose invariance of `fisherMatrix S`. -/
@[simp]
theorem fisherMatrix_transpose (S : (ι → ℝ) →L[ℝ] Lp ℝ 2 μ) :
    (fisherMatrix S)ᵀ = fisherMatrix S := by
  ext i j; simp [real_inner_comm]

/-- The Fisher information matrix `fisherMatrix S` is symmetric. -/
theorem isSymm_fisherMatrix (S : (ι → ℝ) →L[ℝ] Lp ℝ 2 μ) :
    (fisherMatrix S).IsSymm := fisherMatrix_transpose S

/-- Over `ℝ`, the Fisher information matrix `fisherMatrix S` is Hermitian. -/
theorem isHermitian_fisherMatrix (S : (ι → ℝ) →L[ℝ] Lp ℝ 2 μ) :
    (fisherMatrix S).IsHermitian := by
  simpa [Matrix.isHermitian_iff_isSymm] using isSymm_fisherMatrix S

/-- The Fisher information matrix `fisherMatrix S` is positive semidefinite for any index type. -/
theorem posSemidef_fisherMatrix (S : (ι → ℝ) →L[ℝ] Lp ℝ 2 μ) :
    (fisherMatrix S).PosSemidef := by
  refine ⟨isHermitian_fisherMatrix S, fun x ↦ ?_⟩
  let u : Lp ℝ 2 μ := ∑ i ∈ x.support, x i • S (Pi.single i 1)
  have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * fisherMatrix S i j * xj) =
      ⟪u, u⟫_ℝ := by
    simp only [Finsupp.sum, star_trivial, fisherMatrix_apply, u, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm]; ring
  rw [hsum]; exact real_inner_self_nonneg

end FisherMatrixBasic

section FisherMatrixFintype

variable {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype ι] [DecidableEq ι]

/-- Coordinate expansion `v ⬝ᵥ (fisherMatrix S *ᵥ w) = fisherBilin S v w` for `v w : ι → ℝ`. -/
theorem dotProduct_mulVec_fisherMatrix (S : (ι → ℝ) →L[ℝ] Lp ℝ 2 μ) (v w : ι → ℝ) :
    v ⬝ᵥ (fisherMatrix S *ᵥ w) = fisherBilin S v w := by
  have hbasis : ∀ z : ι → ℝ, S z = ∑ i : ι, z i • S (Pi.single i 1) := fun z ↦ by
    have hz : z = ∑ i : ι, z i • Pi.single i 1 := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hz]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul S (z i) (Pi.single i 1)
  rw [fisherBilin_apply, hbasis v, hbasis w, sum_inner]
  simp only [dotProduct, Matrix.mulVec, fisherMatrix_apply, inner_sum, real_inner_smul_left,
    real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Quadratic form identity `v ⬝ᵥ (fisherMatrix S *ᵥ v) = ‖S v‖ ^ 2`. -/
theorem dotProduct_mulVec_fisherMatrix_self (S : (ι → ℝ) →L[ℝ] Lp ℝ 2 μ) (v : ι → ℝ) :
    v ⬝ᵥ (fisherMatrix S *ᵥ v) = ‖S v‖ ^ 2 := by
  rw [dotProduct_mulVec_fisherMatrix, fisherBilin_self_eq_norm_sq]

/-- Congruence law under linear coordinate reparametrization: for any matrix `M : Matrix ι κ ℝ`,
`fisherMatrix (S.comp (Matrix.mulVecLin M).toContinuousLinearMap) = Mᵀ * fisherMatrix S * M`. -/
theorem fisherMatrix_comp_mulVecLin [Fintype κ] [DecidableEq κ]
    (S : (ι → ℝ) →L[ℝ] Lp ℝ 2 μ) (M : Matrix ι κ ℝ) :
    fisherMatrix (S.comp (Matrix.mulVecLin M).toContinuousLinearMap) =
      Mᵀ * fisherMatrix S * M := by
  ext a b
  have hL : fisherMatrix (S.comp (Matrix.mulVecLin M).toContinuousLinearMap) a b =
      (M *ᵥ Pi.single a 1) ⬝ᵥ (fisherMatrix S *ᵥ (M *ᵥ Pi.single b 1)) := by
    rw [dotProduct_mulVec_fisherMatrix]; rfl
  rw [hL]
  simp only [dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.mul_apply, Matrix.transpose_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

end FisherMatrixFintype

section FisherMatrixFinite

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Finite ι] [DecidableEq ι]

/-- Nondegeneracy criterion: on a finite coordinate space, `fisherMatrix S` is strictly positive
definite if and only if `S : (ι → ℝ) →L[ℝ] Lp ℝ 2 μ` is injective. -/
theorem posDef_fisherMatrix_iff_injective (S : (ι → ℝ) →L[ℝ] Lp ℝ 2 μ) :
    (fisherMatrix S).PosDef ↔ Function.Injective S := by
  have := Fintype.ofFinite ι
  rw [Matrix.posDef_iff_dotProduct_mulVec, and_iff_right (isHermitian_fisherMatrix S),
    injective_iff_map_eq_zero]
  constructor
  · intro hpos v hv
    by_contra hv0
    have hlt := hpos hv0
    rw [star_trivial, dotProduct_mulVec_fisherMatrix_self, hv, norm_zero, zero_pow two_ne_zero]
      at hlt
    exact lt_irrefl 0 hlt
  · intro hinj v hv0
    rw [star_trivial, dotProduct_mulVec_fisherMatrix_self]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun h0 ↦ hv0 (hinj v h0))

/-- On a finite coordinate space, `fisherMatrix S` vanishes if and only if `S` is zero. -/
@[simp]
theorem fisherMatrix_eq_zero_iff (S : (ι → ℝ) →L[ℝ] Lp ℝ 2 μ) :
    fisherMatrix S = 0 ↔ S = 0 := by
  have := Fintype.ofFinite ι
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun v ↦ ?_, fun h ↦ by simp [h]⟩
  have hsq : ‖S v‖ ^ 2 = 0 := by
    rw [← dotProduct_mulVec_fisherMatrix_self, h, Matrix.zero_mulVec, dotProduct_zero]
  exact (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)).trans rfl

end FisherMatrixFinite

section DirectionalScoreWitness

/-- Negative `[Nontrivial]` witness on `Fin 2 → ℝ` and `Bool`: there exist a family of
probability measures `P : (Fin 2 → ℝ) → Measure Bool`, a parameter `θ`, and a nonzero direction
`v` such that `P` admits no directional quadratic-mean score at `θ` along `v`. -/
theorem exists_not_hasDirectionalScoreAt_bool :
    ∃ (P : (Fin 2 → ℝ) → Measure Bool) (θ v : Fin 2 → ℝ),
      (∀ x, IsProbabilityMeasure (P x)) ∧ v ≠ 0 ∧
        ¬ ∃ u : Lp ℝ 2 (P θ), HasDirectionalScoreAt P θ v u := by
  let P : (Fin 2 → ℝ) → Measure Bool :=
    fun x ↦ if x 0 = 0 then Measure.dirac false else Measure.dirac true
  let v : Fin 2 → ℝ := Pi.single 0 1
  have hprob : ∀ x : Fin 2 → ℝ, IsProbabilityMeasure (P x) := fun x ↦ by
    dsimp [P]; split_ifs <;> infer_instance
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have h0 := congrFun hv0 0
    simp [v] at h0
  refine ⟨P, 0, v, hprob, hv_ne, fun ⟨u, hu⟩ ↦ ?_⟩
  have : IsProbabilityMeasure (P 0) := hprob 0
  have hsing := hu.hasDQMScoreAt.tendsto_singular_mass
  have hrn_zero :
      ((Measure.dirac false : Measure Bool).rnDeriv
        (Measure.dirac false + Measure.dirac true) true).toReal = 0 := by
    let μ : Measure Bool := Measure.dirac false + Measure.dirac true
    have hPμ : (Measure.dirac false : Measure Bool) ≪ μ :=
      Measure.AbsolutelyContinuous.rfl.add_right (Measure.dirac true)
    have hlint := Measure.setLIntegral_rnDeriv hPμ {true}
    rw [lintegral_singleton] at hlint
    have hμ_true : μ {true} = 1 := by simp [μ]
    have hP_true : (Measure.dirac false : Measure Bool) {true} = 0 := by simp
    rw [hμ_true, mul_one, hP_true] at hlint
    rw [hlint, ENNReal.toReal_zero]
  have hreal_one : ∀ t : ℝ, t ≠ 0 →
      (P (0 + t • v)).real
        {x | ((P 0).rnDeriv (P 0 + P (0 + t • v)) x).toReal = 0} = 1 := by
    intro t ht
    have hP0 : P 0 = Measure.dirac false := by simp [P]
    have hPt : P (0 + t • v) = Measure.dirac true := by simp [P, v, ht]
    rw [hP0, hPt]
    simp [Measure.real, hrn_zero]
  have hge1 : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      (1 : ℝ) ≤ t⁻¹ ^ 2 * (P (0 + t • v)).real
        {x | ((P 0).rnDeriv (P 0 + P (0 + t • v)) x).toReal = 0} := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one),
      self_mem_nhdsWithin] with t ht_ball ht_ne
    have ht0 : t ≠ 0 := ht_ne
    rw [hreal_one t ht0, mul_one]
    have habs : |t| < 1 := by simpa [Real.dist_eq] using ht_ball
    have hsq_le : t ^ 2 ≤ 1 := by
      rw [← sq_abs t]
      nlinarith [abs_nonneg t]
    rw [inv_pow]
    exact one_le_inv₀ (sq_pos_of_ne_zero ht0) |>.mpr hsq_le
  have h10 : (1 : ℝ) ≤ 0 := ge_of_tendsto hsing hge1
  norm_num at h10

end DirectionalScoreWitness

end InformationTheory
