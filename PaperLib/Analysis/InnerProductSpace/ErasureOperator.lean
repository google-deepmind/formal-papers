module

public import PaperLib.Analysis.InnerProductSpace.FiniteFrame
public import PaperLib.Analysis.Spectral.CompactInvariance
public import PaperLib.Analysis.Normed.ComplexificationSpectrum
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula

import Mathlib.Analysis.Complex.Basic

/-!
# Bounded Analysis, Synthesis, and Erasure Operators on Inner Product Spaces

Bounded analysis (`analysisCLM`) and synthesis (`synthesisCLM`) operators for arbitrary finite
families on inner product spaces (without completeness or finite-dimensionality), diagonal
erasure coordinate masks (`erasureDiag`), erasure error operators (`erasureErrorOp`), complex
principal square roots (`principalSqrt`), and exact Gelfand spectral radius formulas for rank-one
and rank-two erasure error operators.

## Main declarations

* `ContinuousLinearMap.analysisCLM`, `ContinuousLinearMap.synthesisCLM`,
  `ContinuousLinearMap.opNorm_analysisCLM_le`, `ContinuousLinearMap.opNorm_synthesisCLM_le`,
  `ContinuousLinearMap.synthesisCLM_comp_analysisCLM`,
  `ContinuousLinearMap.adjoint_analysisCLM`, `ContinuousLinearMap.adjoint_synthesisCLM`:
  continuous analysis and synthesis operators of a finite family and their adjoint duality.
* `ContinuousLinearMap.erasureDiag`, `ContinuousLinearMap.adjoint_erasureDiag`,
  `ContinuousLinearMap.isSelfAdjoint_erasureDiag`,
  `ContinuousLinearMap.isIdempotentElem_erasureDiag`, `ContinuousLinearMap.erasureDiag_empty`,
  `ContinuousLinearMap.erasureDiag_univ`, `ContinuousLinearMap.opNorm_erasureDiag_le_one`:
  diagonal coordinate-mask projections on `EuclideanSpace 𝕜 ι`.
* `ContinuousLinearMap.erasureErrorOp`, `ContinuousLinearMap.adjoint_erasureErrorOp`,
  `ContinuousLinearMap.erasureErrorOp_empty`, `ContinuousLinearMap.erasureErrorOp_singleton`,
  `ContinuousLinearMap.opNorm_erasureErrorOp_singleton`,
  `ContinuousLinearMap.erasureErrorOp_pair`,
  `ContinuousLinearMap.erasureErrorOp_map_linearIsometryEquiv`,
  `ContinuousLinearMap.opNorm_erasureErrorOp_map_unitary`,
  `ContinuousLinearMap.gelfandRadius_erasureErrorOp_map_unitary`:
  erasure error operators and their isometric and unitary invariances.
* `ContinuousLinearMap.gelfandRadius_adjoint`, `ContinuousLinearMap.gelfandRadius_rankOne`,
  `ContinuousLinearMap.gelfandRadius_erasureErrorOp_singleton`,
  `ContinuousLinearMap.principalSqrt`,
  `ContinuousLinearMap.gelfandRadius_erasureErrorOp_pair_of_sq`,
  `ContinuousLinearMap.gelfandRadius_erasureErrorOp_pair`,
  `ContinuousLinearMap.gelfandRadius_erasureErrorOp_pair_of_diag_eq`:
  exact Gelfand spectral radius formulas for rank-one and rank-two erasure error operators.
* `ContinuousLinearMap.rankOneErasureFinTwo_witness`,
  `ContinuousLinearMap.rankTwoSkewErasureFinTwo_witness`,
  `ContinuousLinearMap.rankTwoSplitErasureFinTwo_witness`:
  concrete non-vacuity and spectral-radius witnesses on `EuclideanSpace ℝ (Fin 2)`.

## References

* Shankhadeep Mondal, Deguang Han, R. N. Mohapatra, *Optimal K dual frames and pairs in the
  presence of erasures*, arXiv:2508.01964 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Module (finrank)
open scoped InnerProductSpace InnerProduct ComplexConjugate Matrix

namespace ContinuousLinearMap

/-! ### Bounded Analysis and Synthesis Operators -/

section AnalysisSynthesis

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

variable (𝕜) in
/-- Pointwise norm bound for `TauCeti.analysisMap 𝕜 F`. -/
theorem norm_analysisMap_le (F : ι → E) (x : E) :
    ‖TauCeti.analysisMap 𝕜 F x‖ ≤ Real.sqrt (∑ i, ‖F i‖ ^ 2) * ‖x‖ := by
  have hsq : ‖TauCeti.analysisMap 𝕜 F x‖ ^ 2 ≤ (Real.sqrt (∑ i, ‖F i‖ ^ 2) * ‖x‖) ^ 2 := by
    rw [TauCeti.norm_analysisMap_sq, mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (F i) x) 2
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

variable (𝕜) in
/-- Pointwise norm bound for `TauCeti.synthesisMap 𝕜 F`. -/
theorem norm_synthesisMap_le (F : ι → E) (c : EuclideanSpace 𝕜 ι) :
    ‖TauCeti.synthesisMap 𝕜 F c‖ ≤ Real.sqrt (∑ i, ‖F i‖ ^ 2) * ‖c‖ := by
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ ‖F i‖
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ ‖c i‖
  have hu : ‖u‖ = Real.sqrt (∑ i, ‖F i‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg u), EuclideanSpace.norm_sq_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp [u]
  have hv : ‖v‖ = ‖c‖ := by
    rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_sq (norm_nonneg c),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp [v]
  have hcs : ∑ i, ‖c i‖ * ‖F i‖ ≤ Real.sqrt (∑ i, ‖F i‖ ^ 2) * ‖c‖ := by
    have hinner : ∑ i, ‖c i‖ * ‖F i‖ = ⟪u, v⟫_ℝ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [u, v, mul_comm]
    rw [hinner, ← hu, ← hv]
    exact (Real.le_norm_self _).trans (norm_inner_le_norm u v)
  calc ‖TauCeti.synthesisMap 𝕜 F c‖ = ‖∑ i, c i • F i‖ := by rw [TauCeti.synthesisMap_apply]
    _ ≤ ∑ i, ‖c i • F i‖ := norm_sum_le _ _
    _ = ∑ i, ‖c i‖ * ‖F i‖ := by simp_rw [norm_smul]
    _ ≤ Real.sqrt (∑ i, ‖F i‖ ^ 2) * ‖c‖ := hcs

variable (𝕜) in
/-- Bounded analysis operator `x ↦ (⟪F i, x⟫_𝕜)_i` from `E` to `EuclideanSpace 𝕜 ι`. -/
def analysisCLM (F : ι → E) : E →L[𝕜] EuclideanSpace 𝕜 ι :=
  (TauCeti.analysisMap 𝕜 F).mkContinuous (Real.sqrt (∑ i, ‖F i‖ ^ 2)) (norm_analysisMap_le 𝕜 F)

variable (𝕜) in
/-- Definitional equation for `ContinuousLinearMap.analysisCLM`. -/
theorem analysisCLM_def (F : ι → E) :
    analysisCLM 𝕜 F =
      (TauCeti.analysisMap 𝕜 F).mkContinuous (Real.sqrt (∑ i, ‖F i‖ ^ 2))
        (norm_analysisMap_le 𝕜 F) := rfl

/-- Coordinate evaluation of `ContinuousLinearMap.analysisCLM`. -/
@[simp, grind =]
theorem analysisCLM_apply (F : ι → E) (x : E) (i : ι) :
    analysisCLM 𝕜 F x i = ⟪F i, x⟫_𝕜 := by
  simp [analysisCLM]

/-- The underlying linear map of `analysisCLM 𝕜 F` is `TauCeti.analysisMap 𝕜 F`. -/
@[simp]
theorem toLinearMap_analysisCLM (F : ι → E) :
    (analysisCLM 𝕜 F).toLinearMap = TauCeti.analysisMap 𝕜 F := rfl

/-- Operator norm bound `‖analysisCLM 𝕜 F‖ ≤ √(∑ i, ‖F i‖ ^ 2)`. -/
theorem opNorm_analysisCLM_le (F : ι → E) :
    ‖analysisCLM 𝕜 F‖ ≤ Real.sqrt (∑ i, ‖F i‖ ^ 2) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) (norm_analysisMap_le 𝕜 F)

variable (𝕜) in
/-- Bounded synthesis operator `c ↦ ∑ i, c i • F i` from `EuclideanSpace 𝕜 ι` to `E`. -/
def synthesisCLM (F : ι → E) : EuclideanSpace 𝕜 ι →L[𝕜] E :=
  (TauCeti.synthesisMap 𝕜 F).mkContinuous (Real.sqrt (∑ i, ‖F i‖ ^ 2)) (norm_synthesisMap_le 𝕜 F)

variable (𝕜) in
/-- Definitional equation for `ContinuousLinearMap.synthesisCLM`. -/
theorem synthesisCLM_def (F : ι → E) :
    synthesisCLM 𝕜 F =
      (TauCeti.synthesisMap 𝕜 F).mkContinuous (Real.sqrt (∑ i, ‖F i‖ ^ 2))
        (norm_synthesisMap_le 𝕜 F) := rfl

/-- Evaluation of `ContinuousLinearMap.synthesisCLM`. -/
@[simp, grind =]
theorem synthesisCLM_apply (F : ι → E) (c : EuclideanSpace 𝕜 ι) :
    synthesisCLM 𝕜 F c = ∑ i, c i • F i := by
  simp [synthesisCLM]

/-- The underlying linear map of `synthesisCLM 𝕜 F` is `TauCeti.synthesisMap 𝕜 F`. -/
@[simp]
theorem toLinearMap_synthesisCLM (F : ι → E) :
    (synthesisCLM 𝕜 F).toLinearMap = TauCeti.synthesisMap 𝕜 F := rfl

/-- Operator norm bound `‖synthesisCLM 𝕜 F‖ ≤ √(∑ i, ‖F i‖ ^ 2)`. -/
theorem opNorm_synthesisCLM_le (F : ι → E) :
    ‖synthesisCLM 𝕜 F‖ ≤ Real.sqrt (∑ i, ‖F i‖ ^ 2) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) (norm_synthesisMap_le 𝕜 F)

/-- Composing synthesis with analysis yields the continuous frame operator `FiniteFrame.frameOp`.
-/
@[simp]
theorem synthesisCLM_comp_analysisCLM (F : ι → E) :
    synthesisCLM 𝕜 F ∘L analysisCLM 𝕜 F = FiniteFrame.frameOp 𝕜 F := by
  ext x
  simp [FiniteFrame.frameOp_apply]

section Complete

variable [CompleteSpace E]

/-- On a complete inner product space, the adjoint of `analysisCLM 𝕜 F` is `synthesisCLM 𝕜 F`. -/
@[simp]
theorem adjoint_analysisCLM (F : ι → E) :
    (analysisCLM 𝕜 F).adjoint = synthesisCLM 𝕜 F := by
  refine ((eq_adjoint_iff (synthesisCLM 𝕜 F) (analysisCLM 𝕜 F)).mpr fun c x ↦ ?_).symm
  have ha : analysisCLM 𝕜 F x = TauCeti.analysisMap 𝕜 F x := by
    apply PiLp.ext
    intro i
    simp [TauCeti.analysisMap_apply]
  have hs : synthesisCLM 𝕜 F c = TauCeti.synthesisMap 𝕜 F c := by
    simp [TauCeti.synthesisMap_apply]
  rw [ha, hs]
  exact TauCeti.inner_synthesisMap_left F c x

/-- On a complete inner product space, the adjoint of `synthesisCLM 𝕜 F` is `analysisCLM 𝕜 F`. -/
@[simp]
theorem adjoint_synthesisCLM (F : ι → E) :
    (synthesisCLM 𝕜 F).adjoint = analysisCLM 𝕜 F := by
  rw [← adjoint_analysisCLM, adjoint_adjoint]

end Complete

end AnalysisSynthesis

/-! ### Erasure Diagonal Mask and Error Operators -/

section Erasure

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

variable (𝕜) in
/-- Pointwise norm contraction bound for the diagonal erasure coordinate mask on `Λ`. -/
theorem norm_erasureDiag_apply_le (Λ : Finset ι) (c : EuclideanSpace 𝕜 ι) :
    ‖WithLp.toLp 2 (fun i ↦ @ite 𝕜 (i ∈ Λ) (Classical.propDecidable _) (c i) 0)‖ ≤ 1 * ‖c‖ := by
  have hsq :
      ‖WithLp.toLp 2 (fun i ↦ @ite 𝕜 (i ∈ Λ) (Classical.propDecidable _) (c i) 0)‖ ^ 2 ≤
        (1 * ‖c‖) ^ 2 := by
    rw [one_mul, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i ∈ Λ
    · simp [hi]
    · simp [hi]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

variable (𝕜) in
/-- Diagonal coordinate-mask projection on `EuclideanSpace 𝕜 ι` retaining coordinates in `Λ`. -/
def erasureDiag (Λ : Finset ι) : EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι :=
  LinearMap.mkContinuous
    { toFun := fun c ↦
        WithLp.toLp 2 fun i ↦ @ite 𝕜 (i ∈ Λ) (Classical.propDecidable _) (c i) 0
      map_add' := fun c d ↦ by
        ext i
        simp only [PiLp.add_apply]
        by_cases hi : i ∈ Λ <;> simp [hi]
      map_smul' := fun a c ↦ by
        ext i
        simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]
        by_cases hi : i ∈ Λ <;> simp [hi] }
    1 (norm_erasureDiag_apply_le 𝕜 Λ)

variable (𝕜) in
/-- Definitional formula for `ContinuousLinearMap.erasureDiag`. -/
theorem erasureDiag_def (Λ : Finset ι) (c : EuclideanSpace 𝕜 ι) :
    erasureDiag 𝕜 Λ c =
      WithLp.toLp 2 fun i ↦ @ite 𝕜 (i ∈ Λ) (Classical.propDecidable _) (c i) 0 := rfl

/-- Coordinatewise evaluation of `ContinuousLinearMap.erasureDiag`. -/
@[simp, grind =]
theorem erasureDiag_apply (Λ : Finset ι) (c : EuclideanSpace 𝕜 ι) (i : ι) :
    erasureDiag 𝕜 Λ c i = @ite 𝕜 (i ∈ Λ) (Classical.propDecidable _) (c i) 0 := rfl

/-- Coordinate evaluation of `erasureDiag` at a retained index `i ∈ Λ`. -/
theorem erasureDiag_apply_of_mem {Λ : Finset ι} (c : EuclideanSpace 𝕜 ι) {i : ι} (hi : i ∈ Λ) :
    erasureDiag 𝕜 Λ c i = c i := by
  rw [erasureDiag_apply]
  simp [hi]

/-- Coordinate evaluation of `erasureDiag` at an erased index `i ∉ Λ`. -/
theorem erasureDiag_apply_of_notMem {Λ : Finset ι} (c : EuclideanSpace 𝕜 ι) {i : ι}
    (hi : i ∉ Λ) : erasureDiag 𝕜 Λ c i = 0 := by
  rw [erasureDiag_apply]
  simp [hi]

/-- The diagonal erasure mask is self-adjoint: `(erasureDiag 𝕜 Λ).adjoint = erasureDiag 𝕜 Λ`. -/
@[simp]
theorem adjoint_erasureDiag (Λ : Finset ι) :
    (erasureDiag 𝕜 Λ).adjoint = erasureDiag 𝕜 Λ := by
  classical
  refine ((eq_adjoint_iff (erasureDiag 𝕜 Λ) (erasureDiag 𝕜 Λ)).mpr fun c d ↦ ?_).symm
  simp only [PiLp.inner_apply, erasureDiag_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-- Every diagonal erasure mask is self-adjoint. -/
theorem isSelfAdjoint_erasureDiag (Λ : Finset ι) : IsSelfAdjoint (erasureDiag 𝕜 Λ) :=
  adjoint_erasureDiag Λ

/-- Every diagonal erasure mask is idempotent. -/
theorem isIdempotentElem_erasureDiag (Λ : Finset ι) : IsIdempotentElem (erasureDiag 𝕜 Λ) := by
  ext c i
  change erasureDiag 𝕜 Λ (erasureDiag 𝕜 Λ c) i = erasureDiag 𝕜 Λ c i
  by_cases hi : i ∈ Λ <;> simp [hi]

/-- Retaining no coordinates yields the zero operator. -/
@[simp]
theorem erasureDiag_empty : erasureDiag 𝕜 (∅ : Finset ι) = 0 := by
  ext c i
  simp

/-- Retaining all coordinates yields the identity operator. -/
@[simp]
theorem erasureDiag_univ : erasureDiag 𝕜 (Finset.univ : Finset ι) = 1 := by
  ext c i
  simp

/-- Every diagonal erasure mask has operator norm at most `1`. -/
theorem opNorm_erasureDiag_le_one (Λ : Finset ι) : ‖erasureDiag 𝕜 Λ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one (norm_erasureDiag_apply_le 𝕜 Λ)

variable (𝕜) in
/-- The erasure error operator `E_Λ = T_G ∘ D_Λ ∘ T_F*` mapping `x` to
`∑ i ∈ Λ, ⟪F i, x⟫_𝕜 • G i`. -/
def erasureErrorOp (F G : ι → E) (Λ : Finset ι) : E →L[𝕜] E :=
  synthesisCLM 𝕜 G ∘L erasureDiag 𝕜 Λ ∘L analysisCLM 𝕜 F

variable (𝕜) in
/-- Definitional equation for `ContinuousLinearMap.erasureErrorOp`. -/
theorem erasureErrorOp_def (F G : ι → E) (Λ : Finset ι) :
    erasureErrorOp 𝕜 F G Λ = synthesisCLM 𝕜 G ∘L erasureDiag 𝕜 Λ ∘L analysisCLM 𝕜 F := rfl

private lemma sum_ite_mem_eq {M α : Type*} [AddCommMonoid M] [Fintype α]
    (Λ : Finset α) (f : α → M) :
    ∑ i : α, @ite M (i ∈ Λ) (Classical.propDecidable _) (f i) 0 = ∑ i ∈ Λ, f i := by
  symm
  calc ∑ i ∈ Λ, f i
      = ∑ i ∈ Λ, @ite M (i ∈ Λ) (Classical.propDecidable _) (f i) 0 :=
        Finset.sum_congr rfl fun i hi ↦ by simp [hi]
    _ = ∑ i ∈ Finset.univ, @ite M (i ∈ Λ) (Classical.propDecidable _) (f i) 0 :=
        Finset.sum_subset (Finset.subset_univ Λ) fun i _ hi ↦ by simp [hi]

/-- Pointwise evaluation of `erasureErrorOp`:
`erasureErrorOp 𝕜 F G Λ x = ∑ i ∈ Λ, ⟪F i, x⟫_𝕜 • G i`. -/
@[simp, grind =]
theorem erasureErrorOp_apply (F G : ι → E) (Λ : Finset ι) (x : E) :
    erasureErrorOp 𝕜 F G Λ x = ∑ i ∈ Λ, ⟪F i, x⟫_𝕜 • G i := by
  simp only [erasureErrorOp_def, comp_apply, synthesisCLM_apply, erasureDiag_apply,
    analysisCLM_apply, ← sum_ite_mem_eq Λ fun i ↦ ⟪F i, x⟫_𝕜 • G i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ Λ <;> simp [hi]

/-- On a complete inner product space, taking the adjoint swaps the analysis and synthesis families
of `erasureErrorOp`. -/
@[simp]
theorem adjoint_erasureErrorOp [CompleteSpace E] (F G : ι → E) (Λ : Finset ι) :
    (erasureErrorOp 𝕜 F G Λ).adjoint = erasureErrorOp 𝕜 G F Λ := by
  simp [erasureErrorOp_def, comp_assoc]

/-- The erasure error operator on the empty set vanishes identically. -/
@[simp]
theorem erasureErrorOp_empty (F G : ι → E) : erasureErrorOp 𝕜 F G ∅ = 0 := by
  ext x
  simp

/-- A single-erasure error operator equals the rank-one operator `rankOne 𝕜 (G i) (F i)`. -/
@[simp]
theorem erasureErrorOp_singleton (F G : ι → E) (i : ι) :
    erasureErrorOp 𝕜 F G {i} = InnerProductSpace.rankOne 𝕜 (G i) (F i) := by
  ext x
  simp

/-- Exact operator norm of a single-erasure error operator:
`‖erasureErrorOp 𝕜 F G {i}‖ = ‖F i‖ * ‖G i‖`. -/
theorem opNorm_erasureErrorOp_singleton (F G : ι → E) (i : ι) :
    ‖erasureErrorOp 𝕜 F G {i}‖ = ‖F i‖ * ‖G i‖ := by
  rw [erasureErrorOp_singleton, InnerProductSpace.norm_rankOne, mul_comm]

/-- A two-erasure error operator (`i ≠ j`) splits as the sum of two rank-one operators. -/
theorem erasureErrorOp_pair [DecidableEq ι] (F G : ι → E) {i j : ι} (hij : i ≠ j) :
    erasureErrorOp 𝕜 F G {i, j} =
      InnerProductSpace.rankOne 𝕜 (G i) (F i) + InnerProductSpace.rankOne 𝕜 (G j) (F j) := by
  ext x
  simp [Finset.sum_pair hij]

/-- Pointwise evaluation of a two-erasure error operator (`i ≠ j`). -/
theorem erasureErrorOp_pair_apply [DecidableEq ι] (F G : ι → E) {i j : ι} (hij : i ≠ j)
    (x : E) :
    erasureErrorOp 𝕜 F G {i, j} x = ⟪F i, x⟫_𝕜 • G i + ⟪F j, x⟫_𝕜 • G j := by
  rw [erasureErrorOp_pair F G hij]
  simp

/-- Conjugation of `erasureErrorOp` by a linear isometric equivalence `U : E ≃ₗᵢ[𝕜] E'`. -/
theorem erasureErrorOp_map_linearIsometryEquiv {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace 𝕜 E'] (U : E ≃ₗᵢ[𝕜] E') (F G : ι → E) (Λ : Finset ι) :
    erasureErrorOp 𝕜 (fun i ↦ U (F i)) (fun i ↦ U (G i)) Λ =
      U.toContinuousLinearEquiv.toContinuousLinearMap ∘L erasureErrorOp 𝕜 F G Λ ∘L
        U.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  ext x
  simp only [erasureErrorOp_apply, comp_apply, LinearIsometryEquiv.coe_coe'',
    LinearIsometryEquiv.toContinuousLinearEquiv_symm, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [U.inner_map_eq_flip]
  rfl

private lemma opNorm_conj_linearIsometryEquiv {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace 𝕜 E'] (U : E ≃ₗᵢ[𝕜] E') (T : E →L[𝕜] E) :
    ‖U.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
      U.symm.toContinuousLinearEquiv.toContinuousLinearMap‖ = ‖T‖ := by
  let e := U.toContinuousLinearEquiv.toContinuousLinearMap
  let eInv := U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  refine le_antisymm ?_ ?_
  · refine opNorm_le_bound _ (norm_nonneg T) fun y ↦ ?_
    change ‖U (T (U.symm y))‖ ≤ ‖T‖ * ‖y‖
    rw [U.norm_map, ← U.symm.norm_map y]
    exact T.le_opNorm (U.symm y)
  · refine opNorm_le_bound _ (norm_nonneg (e ∘L T ∘L eInv)) fun x ↦ ?_
    have hx : T x = U.symm ((e ∘L T ∘L eInv) (U x)) := by
      change T x = U.symm (U (T (U.symm (U x))))
      simp
    rw [hx, U.symm.norm_map, ← U.norm_map x]
    exact (e ∘L T ∘L eInv).le_opNorm (U x)

private lemma pow_conj_linearIsometryEquiv {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace 𝕜 E'] (U : E ≃ₗᵢ[𝕜] E') (T : E →L[𝕜] E) (n : ℕ) :
    (U.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
      U.symm.toContinuousLinearEquiv.toContinuousLinearMap) ^ n =
      U.toContinuousLinearEquiv.toContinuousLinearMap ∘L (T ^ n) ∘L
        U.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  induction n with
  | zero =>
    ext y
    change y = U (U.symm y)
    simp
  | succ n ih =>
    rw [pow_succ', pow_succ', ih]
    ext y
    change U (T (U.symm (U ((T ^ n) (U.symm y))))) = U (T ((T ^ n) (U.symm y)))
    simp

/-- A linear isometric equivalence preserves the operator norm of `erasureErrorOp`. -/
theorem opNorm_erasureErrorOp_map_linearIsometryEquiv {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace 𝕜 E'] (U : E ≃ₗᵢ[𝕜] E') (F G : ι → E) (Λ : Finset ι) :
    ‖erasureErrorOp 𝕜 (fun i ↦ U (F i)) (fun i ↦ U (G i)) Λ‖ =
      ‖erasureErrorOp 𝕜 F G Λ‖ := by
  rw [erasureErrorOp_map_linearIsometryEquiv, opNorm_conj_linearIsometryEquiv]

/-- A linear isometric equivalence preserves the Gelfand spectral radius of `erasureErrorOp`. -/
theorem gelfandRadius_erasureErrorOp_map_linearIsometryEquiv {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace 𝕜 E'] (U : E ≃ₗᵢ[𝕜] E') (F G : ι → E) (Λ : Finset ι) :
    gelfandRadius (erasureErrorOp 𝕜 (fun i ↦ U (F i)) (fun i ↦ U (G i)) Λ) =
      gelfandRadius (erasureErrorOp 𝕜 F G Λ) := by
  rw [erasureErrorOp_map_linearIsometryEquiv]
  refine gelfandRadius_eq_of_norm_pow_eq fun n ↦ ?_
  rw [pow_conj_linearIsometryEquiv, opNorm_conj_linearIsometryEquiv]

/-- Unitary operators on a complete inner product space preserve the operator norm of
`erasureErrorOp`. -/
theorem opNorm_erasureErrorOp_map_unitary [CompleteSpace E] (U : unitary (E →L[𝕜] E))
    (F G : ι → E) (Λ : Finset ι) :
    ‖erasureErrorOp 𝕜 (fun i ↦ (U : E →L[𝕜] E) (F i))
      (fun i ↦ (U : E →L[𝕜] E) (G i)) Λ‖ = ‖erasureErrorOp 𝕜 F G Λ‖ :=
  opNorm_erasureErrorOp_map_linearIsometryEquiv (Unitary.linearIsometryEquiv U) F G Λ

/-- Unitary operators on a complete inner product space preserve the Gelfand spectral radius of
`erasureErrorOp`. -/
theorem gelfandRadius_erasureErrorOp_map_unitary [CompleteSpace E] (U : unitary (E →L[𝕜] E))
    (F G : ι → E) (Λ : Finset ι) :
    gelfandRadius (erasureErrorOp 𝕜 (fun i ↦ (U : E →L[𝕜] E) (F i))
      (fun i ↦ (U : E →L[𝕜] E) (G i)) Λ) = gelfandRadius (erasureErrorOp 𝕜 F G Λ) :=
  gelfandRadius_erasureErrorOp_map_linearIsometryEquiv (Unitary.linearIsometryEquiv U) F G Λ

end Erasure

/-! ### Rank-One Spectral Radius and Complex Principal Square Root -/

section RankOneSpectralRadius

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- On a complete inner product space, taking the Hilbert adjoint preserves the Gelfand spectral
radius identically. -/
theorem gelfandRadius_adjoint [CompleteSpace E] (T : E →L[𝕜] E) :
    gelfandRadius T.adjoint = gelfandRadius T := by
  refine gelfandRadius_eq_of_norm_pow_eq fun n ↦ ?_
  rw [← star_eq_adjoint, ← star_pow, star_eq_adjoint, adjoint.norm_map]

/-- The Gelfand spectral radius of the rank-one operator `rankOne 𝕜 u v` equals `‖⟪v, u⟫_𝕜‖`. -/
theorem gelfandRadius_rankOne (u v : E) :
    gelfandRadius (InnerProductSpace.rankOne 𝕜 u v) = ‖⟪v, u⟫_𝕜‖ := by
  rw [InnerProductSpace.rankOne_def', gelfandRadius_comp_comm]
  have hcomp : innerSL 𝕜 v ∘L toSpanSingleton 𝕜 u = ⟪v, u⟫_𝕜 • (1 : 𝕜 →L[𝕜] 𝕜) := by
    ext
    simp
  rw [hcomp, gelfandRadius_smul, gelfandRadius_one, mul_one]

/-- The Gelfand spectral radius of a single-erasure error operator equals `‖⟪F i, G i⟫_𝕜‖`. -/
theorem gelfandRadius_erasureErrorOp_singleton [Fintype ι] (F G : ι → E) (i : ι) :
    gelfandRadius (erasureErrorOp 𝕜 F G {i}) = ‖⟪F i, G i⟫_𝕜‖ := by
  rw [erasureErrorOp_singleton, gelfandRadius_rankOne]

end RankOneSpectralRadius

section PrincipalSqrt

/-- Algebraic principal square root of `z : ℂ`, lying in the closed right half-plane
`0 ≤ (principalSqrt z).re`. -/
def principalSqrt (z : ℂ) : ℂ :=
  ⟨Real.sqrt ((‖z‖ + z.re) / 2),
    (if 0 ≤ z.im then (1 : ℝ) else -1) * Real.sqrt ((‖z‖ - z.re) / 2)⟩

/-- Definitional formula for `ContinuousLinearMap.principalSqrt`. -/
theorem principalSqrt_def (z : ℂ) :
    principalSqrt z =
      ⟨Real.sqrt ((‖z‖ + z.re) / 2),
        (if 0 ≤ z.im then (1 : ℝ) else -1) * Real.sqrt ((‖z‖ - z.re) / 2)⟩ := rfl

private lemma nonneg_norm_add_re_div_two (z : ℂ) : 0 ≤ (‖z‖ + z.re) / 2 := by
  linarith [neg_le.mp (abs_le.mp (Complex.abs_re_le_norm z)).1]

private lemma nonneg_norm_sub_re_div_two (z : ℂ) : 0 ≤ (‖z‖ - z.re) / 2 := by
  linarith [(abs_le.mp (Complex.abs_re_le_norm z)).2]

/-- Squaring `principalSqrt z` recovers `z`. -/
@[simp]
theorem principalSqrt_sq (z : ℂ) : principalSqrt z ^ 2 = z := by
  have h1 : 0 ≤ (‖z‖ + z.re) / 2 := nonneg_norm_add_re_div_two z
  have h2 : 0 ≤ (‖z‖ - z.re) / 2 := nonneg_norm_sub_re_div_two z
  have hnsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hprod : ((‖z‖ + z.re) / 2) * ((‖z‖ - z.re) / 2) = (z.im / 2) ^ 2 := by
    nlinarith [hnsq]
  have hsqrt_prod :
      Real.sqrt ((‖z‖ + z.re) / 2) * Real.sqrt ((‖z‖ - z.re) / 2) = |z.im / 2| := by
    rw [← Real.sqrt_mul h1, hprod, Real.sqrt_sq_eq_abs]
  have hsgn_sq : (if 0 ≤ z.im then (1 : ℝ) else -1) ^ 2 = 1 := by
    split_ifs <;> norm_num
  have hsgn_abs : (if 0 ≤ z.im then (1 : ℝ) else -1) * |z.im| = z.im := by
    split_ifs with him
    · rw [one_mul, abs_of_nonneg him]
    · rw [neg_one_mul, abs_of_neg (not_le.mp him), neg_neg]
  apply Complex.ext
  · rw [sq, Complex.mul_re, principalSqrt_def]
    dsimp only
    calc Real.sqrt ((‖z‖ + z.re) / 2) * Real.sqrt ((‖z‖ + z.re) / 2) -
          ((if 0 ≤ z.im then (1 : ℝ) else -1) * Real.sqrt ((‖z‖ - z.re) / 2)) *
            ((if 0 ≤ z.im then (1 : ℝ) else -1) * Real.sqrt ((‖z‖ - z.re) / 2))
        = Real.sqrt ((‖z‖ + z.re) / 2) ^ 2 -
            (if 0 ≤ z.im then (1 : ℝ) else -1) ^ 2 * Real.sqrt ((‖z‖ - z.re) / 2) ^ 2 := by ring
      _ = (‖z‖ + z.re) / 2 - 1 * ((‖z‖ - z.re) / 2) := by
            rw [Real.sq_sqrt h1, Real.sq_sqrt h2, hsgn_sq]
      _ = z.re := by ring
  · rw [sq, Complex.mul_im, principalSqrt_def]
    dsimp only
    calc Real.sqrt ((‖z‖ + z.re) / 2) *
            ((if 0 ≤ z.im then (1 : ℝ) else -1) * Real.sqrt ((‖z‖ - z.re) / 2)) +
          ((if 0 ≤ z.im then (1 : ℝ) else -1) * Real.sqrt ((‖z‖ - z.re) / 2)) *
            Real.sqrt ((‖z‖ + z.re) / 2)
        = 2 * (if 0 ≤ z.im then (1 : ℝ) else -1) *
            (Real.sqrt ((‖z‖ + z.re) / 2) * Real.sqrt ((‖z‖ - z.re) / 2)) := by ring
      _ = 2 * (if 0 ≤ z.im then (1 : ℝ) else -1) * |z.im / 2| := by rw [hsqrt_prod]
      _ = (if 0 ≤ z.im then (1 : ℝ) else -1) * |z.im| := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            ring
      _ = z.im := hsgn_abs

/-- The real part of `principalSqrt z` is always nonnegative. -/
theorem principalSqrt_re_nonneg (z : ℂ) : 0 ≤ (principalSqrt z).re :=
  Real.sqrt_nonneg _

/-- On nonnegative reals, `principalSqrt (r : ℂ)` equals `Real.sqrt r`. -/
theorem principalSqrt_ofReal_nonneg {r : ℝ} (hr : 0 ≤ r) :
    principalSqrt (r : ℂ) = Real.sqrt r := by
  apply Complex.ext
  · simp [principalSqrt_def, Complex.norm_real, Real.norm_of_nonneg hr]
  · simp [principalSqrt_def, Complex.norm_real, Real.norm_of_nonneg hr]

/-- On negative reals, `principalSqrt (r : ℂ)` equals `Real.sqrt (-r) * Complex.I`. -/
theorem principalSqrt_ofReal_neg {r : ℝ} (hr : r < 0) :
    principalSqrt (r : ℂ) = Real.sqrt (-r) * Complex.I := by
  apply Complex.ext
  · simp [principalSqrt_def, Complex.norm_real, Real.norm_of_nonpos hr.le]
  · calc (principalSqrt (r : ℂ)).im
        = (if 0 ≤ (r : ℂ).im then (1 : ℝ) else -1) *
            Real.sqrt ((‖(r : ℂ)‖ - (r : ℂ).re) / 2) := rfl
      _ = Real.sqrt ((-r - r) / 2) := by
            simp [Complex.norm_real, Real.norm_of_nonpos hr.le]
      _ = Real.sqrt (-r) := by rw [show (-r - r) / 2 = -r by ring]
      _ = (Real.sqrt (-r) * Complex.I).im := by simp

/-- For `r ≥ 0` and `w.re ≥ 0`, `‖(r : ℂ) - w‖ ≤ ‖(r : ℂ) + w‖`. -/
theorem norm_ofReal_sub_le_norm_ofReal_add {r : ℝ} (hr : 0 ≤ r) {w : ℂ} (hw : 0 ≤ w.re) :
    ‖(r : ℂ) - w‖ ≤ ‖(r : ℂ) + w‖ := by
  have hsq : ‖(r : ℂ) - w‖ ^ 2 ≤ ‖(r : ℂ) + w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub,
      Complex.add_re, Complex.add_im, zero_add]
    nlinarith [mul_nonneg hr hw]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- For `r ≥ 0`, the larger modulus among `(r : ℂ) ± principalSqrt z` is
`(r : ℂ) + principalSqrt z`. -/
theorem max_norm_ofReal_add_sub_principalSqrt {r : ℝ} (hr : 0 ≤ r) (z : ℂ) :
    max ‖(r : ℂ) + principalSqrt z‖ ‖(r : ℂ) - principalSqrt z‖ =
      ‖(r : ℂ) + principalSqrt z‖ :=
  max_eq_left (norm_ofReal_sub_le_norm_ofReal_add hr (principalSqrt_re_nonneg z))

end PrincipalSqrt

/-! ### Rank-Two Erasure Error Spectral Radius -/

section RankTwoSpectralRadius

private noncomputable def op2x2 (𝕜 : Type*) [RCLike 𝕜] (a b c d : 𝕜) :
    EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2
        (fun k : Fin 2 ↦ if k = 0 then a * x 0 + b * x 1 else c * x 0 + d * x 1)
      map_add' := fun x y ↦ by
        ext k
        fin_cases k <;> simp <;> ring
      map_smul' := fun r x ↦ by
        ext k
        fin_cases k <;> simp <;> ring }

private lemma op2x2_apply {𝕜 : Type*} [RCLike 𝕜] (a b c d : 𝕜) (x : EuclideanSpace 𝕜 (Fin 2))
    (k : Fin 2) :
    op2x2 𝕜 a b c d x k = if k = 0 then a * x 0 + b * x 1 else c * x 0 + d * x 1 := rfl

private lemma op2x2_sub {𝕜 : Type*} [RCLike 𝕜] (μ a b c d : 𝕜) :
    algebraMap 𝕜 (EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2)) μ - op2x2 𝕜 a b c d =
      op2x2 𝕜 (μ - a) (-b) (-c) (μ - d) := by
  ext x k
  rw [sub_apply, algebraMap_apply, PiLp.sub_apply, op2x2_apply, op2x2_apply]
  fin_cases k <;> simp <;> ring

private lemma op2x2_mul {𝕜 : Type*} [RCLike 𝕜] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : 𝕜) :
    op2x2 𝕜 a₁ b₁ c₁ d₁ * op2x2 𝕜 a₂ b₂ c₂ d₂ =
      op2x2 𝕜 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext x k
  fin_cases k <;> simp [op2x2_apply] <;> ring

private lemma smul_op2x2 {𝕜 : Type*} [RCLike 𝕜] (r a b c d : 𝕜) :
    r • op2x2 𝕜 a b c d = op2x2 𝕜 (r * a) (r * b) (r * c) (r * d) := by
  ext x k
  fin_cases k <;> simp [op2x2_apply] <;> ring

private lemma op2x2_one (𝕜 : Type*) [RCLike 𝕜] :
    op2x2 𝕜 1 0 0 1 = (1 : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2)) := by
  ext x k
  fin_cases k <;> simp [op2x2_apply]

private lemma spectrum_op2x2 {a b c d w : ℂ} (hw : w ^ 2 = (a - d) ^ 2 + 4 * b * c) :
    spectrum ℂ (op2x2 ℂ a b c d) = {(a + d + w) / 2, (a + d - w) / 2} := by
  set lam1 : ℂ := (a + d + w) / 2
  set lam2 : ℂ := (a + d - w) / 2
  have hdet (μ : ℂ) : (μ - a) * (μ - d) - b * c = (μ - lam1) * (μ - lam2) := by
    calc (μ - a) * (μ - d) - b * c
        = μ ^ 2 - (a + d) * μ + ((a + d) ^ 2 - ((a - d) ^ 2 + 4 * b * c)) / 4 := by ring
      _ = μ ^ 2 - (a + d) * μ + ((a + d) ^ 2 - w ^ 2) / 4 := by rw [hw]
      _ = (μ - lam1) * (μ - lam2) := by dsimp [lam1, lam2]; ring
  ext μ
  rw [Set.mem_insert_iff, Set.mem_singleton_iff, spectrum.mem_iff]
  refine ⟨fun hnot ↦ ?_, fun hmem ↦ ?_⟩
  · by_contra hne
    push Not at hne
    have hΔ : (μ - a) * (μ - d) - b * c ≠ 0 := by
      rw [hdet]
      exact mul_ne_zero (sub_ne_zero.mpr hne.1) (sub_ne_zero.mpr hne.2)
    let N : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      ((μ - a) * (μ - d) - b * c)⁻¹ • op2x2 ℂ (μ - d) b c (μ - a)
    have hMN : (algebraMap ℂ _ μ - op2x2 ℂ a b c d) * N = 1 := by
      rw [op2x2_sub, mul_smul_comm, op2x2_mul]
      have h0 : (μ - a) * (μ - d) + (-b) * c = (μ - a) * (μ - d) - b * c := by ring
      have h1 : (μ - a) * b + (-b) * (μ - a) = 0 := by ring
      have h2 : (-c) * (μ - d) + (μ - d) * c = 0 := by ring
      have h3 : (-c) * b + (μ - d) * (μ - a) = (μ - a) * (μ - d) - b * c := by ring
      rw [h0, h1, h2, h3, smul_op2x2, inv_mul_cancel₀ hΔ, mul_zero, op2x2_one]
    have hNM : N * (algebraMap ℂ _ μ - op2x2 ℂ a b c d) = 1 := by
      rw [op2x2_sub, smul_mul_assoc, op2x2_mul]
      have h1 : (μ - d) * (μ - a) + b * (-c) = (μ - a) * (μ - d) - b * c := by ring
      have h2 : (μ - d) * (-b) + b * (μ - d) = 0 := by ring
      have h3 : c * (μ - a) + (μ - a) * (-c) = 0 := by ring
      have h4 : c * (-b) + (μ - a) * (μ - d) = (μ - a) * (μ - d) - b * c := by ring
      rw [h1, h2, h3, h4, smul_op2x2, inv_mul_cancel₀ hΔ, mul_zero, op2x2_one]
    exact hnot ⟨⟨algebraMap ℂ _ μ - op2x2 ℂ a b c d, N, hMN, hNM⟩, rfl⟩
  · have hΔ0 : (μ - a) * (μ - d) - b * c = 0 := by
      rw [hdet]
      rcases hmem with rfl | rfl <;> simp
    have hker : ∃ v : EuclideanSpace ℂ (Fin 2), v ≠ 0 ∧
        (algebraMap ℂ _ μ - op2x2 ℂ a b c d) v = 0 := by
      by_cases h1 : μ - a ≠ 0 ∨ b ≠ 0
      · refine ⟨WithLp.toLp 2 fun k : Fin 2 ↦ if k = 0 then b else μ - a, ?_, ?_⟩
        · intro h0
          rcases h1 with ha | hb
          · exact ha (by simpa using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h0)
          · exact hb (by simpa using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h0)
        · rw [op2x2_sub]
          ext k
          fin_cases k <;> simp [op2x2_apply]
          · ring
          · linear_combination hΔ0
      · push Not at h1
        by_cases h2 : μ - d ≠ 0 ∨ c ≠ 0
        · refine ⟨WithLp.toLp 2 fun k : Fin 2 ↦ if k = 0 then μ - d else c, ?_, ?_⟩
          · intro h0
            rcases h2 with hd | hc
            · exact hd (by simpa using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h0)
            · exact hc (by simpa using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h0)
          · rw [op2x2_sub]
            ext k
            fin_cases k <;> simp [op2x2_apply, h1.1, h1.2]
            ring
        · push Not at h2
          refine ⟨WithLp.toLp 2 fun k : Fin 2 ↦ if k = 0 then 1 else 0, ?_, ?_⟩
          · intro h0
            have := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h0
            simp at this
          · rw [op2x2_sub]
            ext k
            fin_cases k <;> simp [op2x2_apply, h1.1, h1.2, h2.1, h2.2]
    obtain ⟨v, hv0, hvker⟩ := hker
    rintro ⟨u, hu⟩
    have hmul := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦ T v)
      u.inv_mul
    rw [hu] at hmul
    change (↑u⁻¹ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      ((algebraMap ℂ _ μ - op2x2 ℂ a b c d) v) = v at hmul
    rw [hvker, map_zero] at hmul
    exact hv0 hmul.symm

private lemma gelfandRadius_op2x2_complex {a b c d w : ℂ}
    (hw : w ^ 2 = (a - d) ^ 2 + 4 * b * c) :
    gelfandRadius (op2x2 ℂ a b c d) = max ‖(a + d + w) / 2‖ ‖(a + d - w) / 2‖ := by
  set M := op2x2 ℂ a b c d
  set lam1 : ℂ := (a + d + w) / 2
  set lam2 : ℂ := (a + d - w) / 2
  have hspec : spectrum ℂ M = {lam1, lam2} := spectrum_op2x2 hw
  have hsr : spectralRadius ℂ M = max (‖lam1‖₊ : ENNReal) (‖lam2‖₊ : ENNReal) := by
    rw [spectralRadius_eq_of_unital, hspec]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun μ hμ ↦ ?_
      rcases hμ with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    · refine max_le ?_ ?_
      · exact le_iSup₂ (f := fun μ (_ : μ ∈ ({lam1, lam2} : Set ℂ)) ↦ (‖μ‖₊ : ENNReal))
          lam1 (by simp)
      · exact le_iSup₂ (f := fun μ (_ : μ ∈ ({lam1, lam2} : Set ℂ)) ↦ (‖μ‖₊ : ENNReal))
          lam2 (by simp)
  rw [spectrum.spectralRadius_eq_gelfandRadius] at hsr
  have heq : ∀ z : ℂ, (‖z‖₊ : ENNReal) = ENNReal.ofReal ‖z‖ := fun z ↦ by
    rw [ENNReal.ofReal, Real.toNNReal_of_nonneg (norm_nonneg z)]
    rfl
  have hmax :
      max (‖lam1‖₊ : ENNReal) (‖lam2‖₊ : ENNReal) = ENNReal.ofReal (max ‖lam1‖ ‖lam2‖) := by
    rw [heq, heq, ENNReal.ofReal_max]
  rw [hmax] at hsr
  exact (ENNReal.ofReal_eq_ofReal_iff (gelfandRadius_nonneg M) (by positivity)).mp hsr

private lemma gelfandRadius_eq_of_conj_maps {𝕜₁ 𝕜₂ X Y : Type*}
    [NontriviallyNormedField 𝕜₁] [NontriviallyNormedField 𝕜₂]
    [NormedAddCommGroup X] [NormedSpace 𝕜₁ X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜₂ Y]
    (e : X → Y) (f : Y → X) (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (he : ∀ x, ‖e x‖ ≤ C₁ * ‖x‖) (hf : ∀ y, ‖f y‖ ≤ C₂ * ‖y‖)
    (hfe : ∀ x, f (e x) = x) (hef : ∀ y, e (f y) = y)
    {T : X →L[𝕜₁] X} {S : Y →L[𝕜₂] Y} (hTS : ∀ x, e (T x) = S (e x)) :
    gelfandRadius T = gelfandRadius S := by
  have hpow : ∀ n x, e ((T ^ n) x) = (S ^ n) (e x) := fun n ↦ by
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [pow_succ', pow_succ']
      change e (T ((T ^ n) x)) = S ((S ^ n) (e x))
      rw [hTS, ih]
  have hpow_symm : ∀ n y, f ((S ^ n) y) = (T ^ n) (f y) := fun n y ↦ by
    rw [← hfe ((T ^ n) (f y)), hpow, hef]
  refine le_antisymm ?_ ?_
  · refine gelfandRadius_le_of_norm_pow_le (C₂ * C₁) fun n ↦ ?_
    refine opNorm_le_bound _ (by positivity) fun x ↦ ?_
    calc ‖(T ^ n) x‖ = ‖f ((S ^ n) (e x))‖ := by rw [← hpow, hfe]
      _ ≤ C₂ * ‖(S ^ n) (e x)‖ := hf _
      _ ≤ C₂ * (‖S ^ n‖ * ‖e x‖) := mul_le_mul_of_nonneg_left ((S ^ n).le_opNorm _) hC₂
      _ ≤ C₂ * (‖S ^ n‖ * (C₁ * ‖x‖)) := by gcongr; exact he x
      _ = C₂ * C₁ * ‖S ^ n‖ * ‖x‖ := by ring
  · refine gelfandRadius_le_of_norm_pow_le (C₁ * C₂) fun n ↦ ?_
    refine opNorm_le_bound _ (by positivity) fun y ↦ ?_
    calc ‖(S ^ n) y‖ = ‖e ((T ^ n) (f y))‖ := by rw [← hpow_symm, hef]
      _ ≤ C₁ * ‖(T ^ n) (f y)‖ := he _
      _ ≤ C₁ * (‖T ^ n‖ * ‖f y‖) := mul_le_mul_of_nonneg_left ((T ^ n).le_opNorm _) hC₁
      _ ≤ C₁ * (‖T ^ n‖ * (C₂ * ‖y‖)) := by gcongr; exact hf y
      _ = C₁ * C₂ * ‖T ^ n‖ * ‖y‖ := by ring

private lemma gelfandRadius_op2x2 {𝕜 : Type*} [RCLike 𝕜] (a b c d : 𝕜) {w : ℂ}
    (hw : w ^ 2 = (RCLike.map 𝕜 ℂ a - RCLike.map 𝕜 ℂ d) ^ 2 +
      4 * RCLike.map 𝕜 ℂ b * RCLike.map 𝕜 ℂ c) :
    gelfandRadius (op2x2 𝕜 a b c d) =
      max ‖(RCLike.map 𝕜 ℂ a + RCLike.map 𝕜 ℂ d + w) / 2‖
        ‖(RCLike.map 𝕜 ℂ a + RCLike.map 𝕜 ℂ d - w) / 2‖ := by
  obtain hI | hI := RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜)
  · let e𝕜 : 𝕜 ≃ₗᵢ[ℝ] ℝ := RCLike.realLinearIsometryEquiv hI
    let r𝕜 : 𝕜 ≃+* ℝ := RCLike.realRingEquiv hI
    have he_eq : ∀ z : 𝕜, (r𝕜 z : ℂ) = RCLike.map 𝕜 ℂ z := fun z ↦ by
      simp [r𝕜, RCLike.map_apply, RCLike.im_eq_zero hI]
    let eReal : EuclideanSpace 𝕜 (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 fun k ↦ r𝕜 (x k)
    let fReal : EuclideanSpace ℝ (Fin 2) → EuclideanSpace 𝕜 (Fin 2) :=
      fun y ↦ WithLp.toLp 2 fun k ↦ r𝕜.symm (y k)
    have heReal_norm : ∀ x, ‖eReal x‖ ≤ 1 * ‖x‖ := fun x ↦ by
      rw [one_mul]
      have hsq : ‖eReal x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hnm : ‖r𝕜 (x k)‖ = ‖x k‖ := e𝕜.norm_map (x k)
        simp [eReal, hnm]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hfReal_norm : ∀ y, ‖fReal y‖ ≤ 1 * ‖y‖ := fun y ↦ by
      rw [one_mul]
      have hsq : ‖fReal y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hnm : ‖r𝕜.symm (y k)‖ = ‖y k‖ := e𝕜.symm.norm_map (y k)
        simp [fReal, hnm]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    let Tℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      op2x2 ℝ (r𝕜 a) (r𝕜 b) (r𝕜 c) (r𝕜 d)
    have hTℝ : ∀ x, eReal (op2x2 𝕜 a b c d x) = Tℝ (eReal x) := fun x ↦ by
      ext k
      fin_cases k <;> simp [eReal, Tℝ, op2x2_apply, r𝕜.map_add, r𝕜.map_mul]
    have hgr1 : gelfandRadius (op2x2 𝕜 a b c d) = gelfandRadius Tℝ :=
      gelfandRadius_eq_of_conj_maps eReal fReal 1 1 zero_le_one zero_le_one
        heReal_norm hfReal_norm (fun x ↦ by ext k; simp [eReal, fReal])
        (fun y ↦ by ext k; simp [eReal, fReal]) hTℝ
    let eC : TauCeti.Complexification (EuclideanSpace ℝ (Fin 2)) ≃L[ℂ]
        EuclideanSpace ℂ (Fin 2) :=
      (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).complexify.trans
        (TauCeti.Complexification.equivPi (Fin 2))).trans
          (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ ℂ)).symm)
    let Tℂ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      op2x2 ℂ (r𝕜 a : ℂ) (r𝕜 b : ℂ) (r𝕜 c : ℂ) (r𝕜 d : ℂ)
    have hTℂ : ∀ z, eC (Tℝ.complexify z) = Tℂ (eC z) := fun z ↦ by
      ext k
      fin_cases k <;> apply Complex.ext <;>
        simp [eC, Tℂ, Tℝ, op2x2_apply]
    have hgr2 : gelfandRadius Tℝ.complexify = gelfandRadius Tℂ :=
      gelfandRadius_eq_of_conj_maps eC eC.symm ‖eC.toContinuousLinearMap‖
        ‖eC.symm.toContinuousLinearMap‖ (norm_nonneg _) (norm_nonneg _)
        (fun z ↦ eC.toContinuousLinearMap.le_opNorm z)
        (fun z ↦ eC.symm.toContinuousLinearMap.le_opNorm z)
        eC.symm_apply_apply eC.apply_symm_apply hTℂ
    have hw' : w ^ 2 = ((r𝕜 a : ℂ) - (r𝕜 d : ℂ)) ^ 2 + 4 * (r𝕜 b : ℂ) * (r𝕜 c : ℂ) := by
      simpa only [← he_eq] using hw
    rw [hgr1, ← gelfandRadius_complexify Tℝ, hgr2, gelfandRadius_op2x2_complex hw']
    simp only [← he_eq]
  · let e𝕜 : 𝕜 ≃ₗᵢ[ℝ] ℂ := RCLike.complexLinearIsometryEquiv hI
    let r𝕜 : 𝕜 ≃+* ℂ := RCLike.complexRingEquiv hI
    have he_eq : ∀ z : 𝕜, r𝕜 z = RCLike.map 𝕜 ℂ z := fun z ↦ rfl
    let eC : EuclideanSpace 𝕜 (Fin 2) → EuclideanSpace ℂ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 fun k ↦ r𝕜 (x k)
    let fC : EuclideanSpace ℂ (Fin 2) → EuclideanSpace 𝕜 (Fin 2) :=
      fun y ↦ WithLp.toLp 2 fun k ↦ r𝕜.symm (y k)
    have heC_norm : ∀ x, ‖eC x‖ ≤ 1 * ‖x‖ := fun x ↦ by
      rw [one_mul]
      have hsq : ‖eC x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hnm : ‖r𝕜 (x k)‖ = ‖x k‖ := e𝕜.norm_map (x k)
        simp [eC, hnm]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hfC_norm : ∀ y, ‖fC y‖ ≤ 1 * ‖y‖ := fun y ↦ by
      rw [one_mul]
      have hsq : ‖fC y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hnm : ‖r𝕜.symm (y k)‖ = ‖y k‖ := e𝕜.symm.norm_map (y k)
        simp [fC, hnm]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    let Tℂ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      op2x2 ℂ (r𝕜 a) (r𝕜 b) (r𝕜 c) (r𝕜 d)
    have hTℂ : ∀ x, eC (op2x2 𝕜 a b c d x) = Tℂ (eC x) := fun x ↦ by
      ext k
      fin_cases k <;> simp [eC, Tℂ, op2x2_apply, r𝕜.map_add, r𝕜.map_mul]
    have hgr : gelfandRadius (op2x2 𝕜 a b c d) = gelfandRadius Tℂ :=
      gelfandRadius_eq_of_conj_maps eC fC 1 1 zero_le_one zero_le_one
        heC_norm hfC_norm (fun x ↦ by ext k; simp [eC, fC])
        (fun y ↦ by ext k; simp [eC, fC]) hTℂ
    have hw' : w ^ 2 = (r𝕜 a - r𝕜 d) ^ 2 + 4 * r𝕜 b * r𝕜 c := by
      simpa only [he_eq] using hw
    rw [hgr, gelfandRadius_op2x2_complex hw', he_eq, he_eq]

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Fintype ι] [DecidableEq ι]

/-- Exact Gelfand spectral radius of a rank-two erasure error operator `erasureErrorOp 𝕜 F G {i, j}`
(`i ≠ j`), for any complex root `w` of the discriminant
`(α i i - α j j) ^ 2 + 4 * α i j * α j i` where `α a b = RCLike.map 𝕜 ℂ ⟪F a, G b⟫_𝕜`. -/
theorem gelfandRadius_erasureErrorOp_pair_of_sq (F G : ι → E) {i j : ι} (hij : i ≠ j) {w : ℂ}
    (hw : w ^ 2 = (RCLike.map 𝕜 ℂ ⟪F i, G i⟫_𝕜 - RCLike.map 𝕜 ℂ ⟪F j, G j⟫_𝕜) ^ 2 +
      4 * RCLike.map 𝕜 ℂ ⟪F i, G j⟫_𝕜 * RCLike.map 𝕜 ℂ ⟪F j, G i⟫_𝕜) :
    gelfandRadius (erasureErrorOp 𝕜 F G {i, j}) =
      max ‖(RCLike.map 𝕜 ℂ ⟪F i, G i⟫_𝕜 + RCLike.map 𝕜 ℂ ⟪F j, G j⟫_𝕜 + w) / 2‖
        ‖(RCLike.map 𝕜 ℂ ⟪F i, G i⟫_𝕜 + RCLike.map 𝕜 ℂ ⟪F j, G j⟫_𝕜 - w) / 2‖ := by
  let fPair : Fin 2 → E := fun k ↦ if k = 0 then F i else F j
  let gPair : Fin 2 → E := fun k ↦ if k = 0 then G i else G j
  have hfac : erasureErrorOp 𝕜 F G {i, j} = synthesisCLM 𝕜 gPair ∘L analysisCLM 𝕜 fPair := by
    ext x
    rw [erasureErrorOp_pair_apply F G hij x, comp_apply, synthesisCLM_apply, Fin.sum_univ_two]
    simp [fPair, gPair]
  have hop : analysisCLM 𝕜 fPair ∘L synthesisCLM 𝕜 gPair =
      op2x2 𝕜 ⟪F i, G i⟫_𝕜 ⟪F i, G j⟫_𝕜 ⟪F j, G i⟫_𝕜 ⟪F j, G j⟫_𝕜 := by
    ext c k
    rw [comp_apply, analysisCLM_apply, synthesisCLM_apply, Fin.sum_univ_two, op2x2_apply]
    fin_cases k <;> simp [fPair, gPair, inner_add_right, inner_smul_right, mul_comm]
  rw [hfac, gelfandRadius_comp_comm, hop]
  exact gelfandRadius_op2x2 ⟪F i, G i⟫_𝕜 ⟪F i, G j⟫_𝕜 ⟪F j, G i⟫_𝕜 ⟪F j, G j⟫_𝕜 hw

/-- Exact Gelfand spectral radius of a rank-two erasure error operator `erasureErrorOp 𝕜 F G {i, j}`
(`i ≠ j`) in terms of `principalSqrt` of the discriminant. -/
theorem gelfandRadius_erasureErrorOp_pair (F G : ι → E) {i j : ι} (hij : i ≠ j) :
    gelfandRadius (erasureErrorOp 𝕜 F G {i, j}) =
      max ‖(RCLike.map 𝕜 ℂ ⟪F i, G i⟫_𝕜 + RCLike.map 𝕜 ℂ ⟪F j, G j⟫_𝕜 +
            principalSqrt ((RCLike.map 𝕜 ℂ ⟪F i, G i⟫_𝕜 - RCLike.map 𝕜 ℂ ⟪F j, G j⟫_𝕜) ^ 2 +
              4 * RCLike.map 𝕜 ℂ ⟪F i, G j⟫_𝕜 * RCLike.map 𝕜 ℂ ⟪F j, G i⟫_𝕜)) / 2‖
        ‖(RCLike.map 𝕜 ℂ ⟪F i, G i⟫_𝕜 + RCLike.map 𝕜 ℂ ⟪F j, G j⟫_𝕜 -
            principalSqrt ((RCLike.map 𝕜 ℂ ⟪F i, G i⟫_𝕜 - RCLike.map 𝕜 ℂ ⟪F j, G j⟫_𝕜) ^ 2 +
              4 * RCLike.map 𝕜 ℂ ⟪F i, G j⟫_𝕜 * RCLike.map 𝕜 ℂ ⟪F j, G i⟫_𝕜)) / 2‖ :=
  gelfandRadius_erasureErrorOp_pair_of_sq F G hij (principalSqrt_sq _)

/-- Equal-diagonal specialization of `gelfandRadius_erasureErrorOp_pair`: when
`⟪F i, G i⟫_𝕜 = ⟪F j, G j⟫_𝕜` is real and nonnegative,
`gelfandRadius (erasureErrorOp 𝕜 F G {i, j}) = ‖α i i + principalSqrt (α i j * α j i)‖`. -/
theorem gelfandRadius_erasureErrorOp_pair_of_diag_eq (F G : ι → E) {i j : ι} (hij : i ≠ j)
    (hdiag : RCLike.map 𝕜 ℂ ⟪F i, G i⟫_𝕜 = RCLike.map 𝕜 ℂ ⟪F j, G j⟫_𝕜)
    (hre : 0 ≤ (RCLike.map 𝕜 ℂ ⟪F i, G i⟫_𝕜).re)
    (him : (RCLike.map 𝕜 ℂ ⟪F i, G i⟫_𝕜).im = 0) :
    gelfandRadius (erasureErrorOp 𝕜 F G {i, j}) =
      ‖RCLike.map 𝕜 ℂ ⟪F i, G i⟫_𝕜 +
        principalSqrt (RCLike.map 𝕜 ℂ ⟪F i, G j⟫_𝕜 * RCLike.map 𝕜 ℂ ⟪F j, G i⟫_𝕜)‖ := by
  set αii : ℂ := RCLike.map 𝕜 ℂ ⟪F i, G i⟫_𝕜
  set αij : ℂ := RCLike.map 𝕜 ℂ ⟪F i, G j⟫_𝕜
  set αji : ℂ := RCLike.map 𝕜 ℂ ⟪F j, G i⟫_𝕜
  set w : ℂ := 2 * principalSqrt (αij * αji)
  have hw : w ^ 2 = (αii - RCLike.map 𝕜 ℂ ⟪F j, G j⟫_𝕜) ^ 2 + 4 * αij * αji := by
    rw [← hdiag]
    calc w ^ 2 = 4 * principalSqrt (αij * αji) ^ 2 := by dsimp [w]; ring
      _ = 4 * (αij * αji) := by rw [principalSqrt_sq]
      _ = (αii - αii) ^ 2 + 4 * αij * αji := by ring
  have hgr := gelfandRadius_erasureErrorOp_pair_of_sq F G hij hw
  have h1 : (αii + RCLike.map 𝕜 ℂ ⟪F j, G j⟫_𝕜 + w) / 2 = αii + principalSqrt (αij * αji) := by
    rw [← hdiag]; dsimp [w]; ring
  have h2 : (αii + RCLike.map 𝕜 ℂ ⟪F j, G j⟫_𝕜 - w) / 2 = αii - principalSqrt (αij * αji) := by
    rw [← hdiag]; dsimp [w]; ring
  have hαii : αii = (αii.re : ℂ) := Complex.ext rfl him
  rw [hgr, h1, h2, hαii]
  exact max_norm_ofReal_add_sub_principalSqrt hre (αij * αji)

end RankTwoSpectralRadius

/-! ### Concrete Non-Vacuity and Spectral Radius Witnesses -/

section Witnesses

private def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun k : Fin 2 ↦ if k = 0 then x else y)

private lemma inner_vec2 (x y u v : ℝ) : ⟪vec2 x y, vec2 u v⟫_ℝ = x * u + y * v := by
  simp [vec2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  ring

private lemma norm_vec2 (x y : ℝ) : ‖vec2 x y‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [vec2]

/-- Rank-one erasure witness on `EuclideanSpace ℝ (Fin 2)`: `F = (2 e₀, e₁)` and
`G = (e₀ + 2 e₁, e₁)` satisfy `‖erasureErrorOp ℝ F G {0}‖ = 2 * √5` while
`gelfandRadius (erasureErrorOp ℝ F G {0}) = 2`. -/
theorem rankOneErasureFinTwo_witness :
    ∃ F G : Fin 2 → EuclideanSpace ℝ (Fin 2),
      ‖erasureErrorOp ℝ F G {0}‖ = 2 * Real.sqrt 5 ∧
      gelfandRadius (erasureErrorOp ℝ F G {0}) = 2 ∧
      gelfandRadius (erasureErrorOp ℝ F G {0}) < ‖erasureErrorOp ℝ F G {0}‖ := by
  let F : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦ if k = 0 then vec2 2 0 else vec2 0 1
  let G : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦ if k = 0 then vec2 1 2 else vec2 0 1
  have hnorm : ‖erasureErrorOp ℝ F G {0}‖ = 2 * Real.sqrt 5 := by
    rw [opNorm_erasureErrorOp_singleton]
    have hF0 : ‖F 0‖ = 2 := by
      simp only [F, ↓reduceIte, norm_vec2]
      norm_num
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hG0 : ‖G 0‖ = Real.sqrt 5 := by
      simp only [G, ↓reduceIte, norm_vec2]
      norm_num
    rw [hF0, hG0]
  have hgr : gelfandRadius (erasureErrorOp ℝ F G {0}) = 2 := by
    rw [gelfandRadius_erasureErrorOp_singleton]
    have hin : ⟪F 0, G 0⟫_ℝ = 2 := by
      simp only [F, G, ↓reduceIte, inner_vec2]
      norm_num
    rw [hin]
    norm_num
  have hlt : 2 < 2 * Real.sqrt 5 := by
    have h1 : (1 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    linarith
  exact ⟨F, G, hnorm, hgr, by rw [hgr, hnorm]; exact hlt⟩

/-- Rank-two skew-coupled erasure witness on `EuclideanSpace ℝ (Fin 2)`: `F = (e₀, e₁)` and
`G = (2 e₀ + e₁, -e₀ + 2 e₁)` satisfy `⟪F 0, G 1⟫ * ⟪F 1, G 0⟫ = -1 < 0`, yielding complex
conjugate eigenvalues `2 ± i` and
`gelfandRadius (erasureErrorOp ℝ F G {0, 1}) = √(2 ^ 2 - (-1)) = √5`. -/
theorem rankTwoSkewErasureFinTwo_witness :
    ∃ F G : Fin 2 → EuclideanSpace ℝ (Fin 2),
      ⟪F 0, G 0⟫_ℝ = 2 ∧ ⟪F 1, G 1⟫_ℝ = 2 ∧ ⟪F 0, G 1⟫_ℝ * ⟪F 1, G 0⟫_ℝ = -1 ∧
      gelfandRadius (erasureErrorOp ℝ F G {0, 1}) = Real.sqrt 5 := by
  let F : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦ if k = 0 then vec2 1 0 else vec2 0 1
  let G : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦ if k = 0 then vec2 2 1 else vec2 (-1) 2
  have h00 : ⟪F 0, G 0⟫_ℝ = 2 := by simp [F, G, inner_vec2]
  have h11 : ⟪F 1, G 1⟫_ℝ = 2 := by simp [F, G, inner_vec2]
  have h01 : ⟪F 0, G 1⟫_ℝ = -1 := by simp [F, G, inner_vec2]
  have h10 : ⟪F 1, G 0⟫_ℝ = 1 := by simp [F, G, inner_vec2]
  have hgr := gelfandRadius_erasureErrorOp_pair_of_diag_eq (𝕜 := ℝ) F G
    (by decide : (0 : Fin 2) ≠ 1) (by simp [h00, h11]) (by simp [h00]) (by simp)
  have hcalc : gelfandRadius (erasureErrorOp ℝ F G {0, 1}) = Real.sqrt 5 := by
    rw [hgr]
    simp only [RCLike.map_from_real, RCLike.ofRealCLM_apply, h00, h01, h10]
    norm_num
    rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num,
      principalSqrt_ofReal_neg (by norm_num : (-1 : ℝ) < 0),
      ← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    norm_num
  exact ⟨F, G, h00, h11, by rw [h01, h10]; norm_num, hcalc⟩

/-- Rank-two positive-coupled erasure witness on `EuclideanSpace ℝ (Fin 2)`: `F = (e₀, e₁)` and
`G = (3 e₀ + e₁, 4 e₀ + 3 e₁)` satisfy `⟪F 0, G 1⟫ * ⟪F 1, G 0⟫ = 4 > 0`, yielding real
eigenvalues `3 ± 2` and `gelfandRadius (erasureErrorOp ℝ F G {0, 1}) = 3 + √4 = 5`. -/
theorem rankTwoSplitErasureFinTwo_witness :
    ∃ F G : Fin 2 → EuclideanSpace ℝ (Fin 2),
      ⟪F 0, G 0⟫_ℝ = 3 ∧ ⟪F 1, G 1⟫_ℝ = 3 ∧ ⟪F 0, G 1⟫_ℝ * ⟪F 1, G 0⟫_ℝ = 4 ∧
      gelfandRadius (erasureErrorOp ℝ F G {0, 1}) = 5 := by
  let F : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦ if k = 0 then vec2 1 0 else vec2 0 1
  let G : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦ if k = 0 then vec2 3 1 else vec2 4 3
  have h00 : ⟪F 0, G 0⟫_ℝ = 3 := by simp [F, G, inner_vec2]
  have h11 : ⟪F 1, G 1⟫_ℝ = 3 := by simp [F, G, inner_vec2]
  have h01 : ⟪F 0, G 1⟫_ℝ = 4 := by simp [F, G, inner_vec2]
  have h10 : ⟪F 1, G 0⟫_ℝ = 1 := by simp [F, G, inner_vec2]
  have hgr := gelfandRadius_erasureErrorOp_pair_of_diag_eq (𝕜 := ℝ) F G
    (by decide : (0 : Fin 2) ≠ 1) (by simp [h00, h11]) (by simp [h00]) (by simp)
  have hcalc : gelfandRadius (erasureErrorOp ℝ F G {0, 1}) = 5 := by
    rw [hgr]
    simp only [RCLike.map_from_real, RCLike.ofRealCLM_apply, h00, h01, h10]
    norm_num
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
      principalSqrt_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 4),
      show ((3 : ℂ) + (Real.sqrt 4 : ℂ)) = ((3 + Real.sqrt 4 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  exact ⟨F, G, h00, h11, by rw [h01, h10]; norm_num, hcalc⟩

end Witnesses

end ContinuousLinearMap

end
