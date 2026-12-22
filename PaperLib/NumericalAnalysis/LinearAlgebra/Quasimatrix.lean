module

public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import TauCeti.Analysis.InnerProductSpace.Frame.Basic
import TauCeti.Analysis.InnerProductSpace.Frame.Examples
import TauCeti.Analysis.InnerProductSpace.Frame.Function
import TauCeti.Analysis.InnerProductSpace.Frame.Map
import TauCeti.Analysis.InnerProductSpace.Frame.Multiplicity
import TauCeti.Analysis.InnerProductSpace.Frame.RankBound
import TauCeti.Analysis.InnerProductSpace.Frame.Restriction
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Analysis.InnerProductSpace.RangeProjection

/-!
# Continuous Quasimatrices, Hilbert-Space Range Projectors, and Exact `Hutch++` Trace Splitting

This module develops finite-column Hilbert-space quasimatrices, orthogonal range projectors,
reduced quasimatrix QR factorizations, exact Hilbert-space `Hutch++` trace splitting, and
Hilbert–Schmidt residual contraction:

1. **Hilbert-space quasimatrices and range projectors** (`HilbertQuasimatrix`): for a finite column
   family `B : ι → H` in a real Hilbert space `H`, the Gram matrix
   `gramMatrix B := Matrix.of fun i j ↦ ⟪B i, B j⟫_ℝ`, synthesis operator
   `synthesisCLM B : EuclideanSpace ℝ ι →L[ℝ] H`, adjoint analysis operator `analysisCLM B`,
   column span `colSpan B`, orthogonal range projector `rangeProj B := (colSpan B).starProjection`,
   complementary projector `complRangeProj B := id - rangeProj B`, operator-quasimatrix
   composition API, and reduced quasimatrix QR decomposition via Gram–Schmidt.
2. **Exact Hilbert-space `Hutch++` trace splitting and residual contraction**: for any positive
   trace-class operator `F : H →L[ℝ] H` and orthogonal projection `P : H →L[ℝ] H`
   (`P.IsSymmetric`, `P ∘L P = P`), both `P ∘L F ∘L P` and `(1 - P) ∘L F ∘L (1 - P)` are
   positive trace-class, `F.operatorTrace` splits as
   `(P ∘L F ∘L P).operatorTrace + ((1 - P) ∘L F ∘L (1 - P)).operatorTrace`,
   `(P ∘L F ∘L P).operatorTrace = ∑ i, ⟪Q i, F (Q i)⟫_ℝ` for orthonormal `Q` spanning
   `P`, and the Hilbert–Schmidt residual contracts:
   `((1 - P) ∘L F ∘L (1 - P)).hilbertSchmidtNorm ≤ ((1 - P) ∘L F).hilbertSchmidtNorm`.
3. **Concrete `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)`**: explicit positive and
   negative quasimatrix, QR, and Hilbert-space `Hutch++` trace-splitting witnesses.

## Main declarations

- `HilbertQuasimatrix.gramMatrix`, `HilbertQuasimatrix.synthesisCLM`,
  `HilbertQuasimatrix.analysisCLM`, `HilbertQuasimatrix.colSpan`, `HilbertQuasimatrix.rangeProj`,
  `HilbertQuasimatrix.complRangeProj`, `HilbertQuasimatrix.exists_orthonormal_colSpan_eq`,
  `HilbertQuasimatrix.exists_qr_of_linearIndependent`,
  `HilbertQuasimatrix.exists_orthonormal_colSpan_le_of_le_rank`.
- `ContinuousLinearMap.operatorTrace_comp_proj_add_compl`,
  `ContinuousLinearMap.operatorTrace_comp_proj_eq_sum_of_orthonormal`,
  `ContinuousLinearMap.operatorTrace_comp_proj_eq_matrix_trace_of_orthonormal`,
  `ContinuousLinearMap.hilbertSchmidtEnergy_compl_comp_compl_le`,
  `ContinuousLinearMap.hilbertSchmidtNorm_compl_comp_compl_le`,
  `ContinuousLinearMap.IsHilbertSchmidt.hilbertSchmidtNorm_compl_comp_compl_le`.
- `HilbertQuasimatrix.exists_quasimatrix_hutchPP_witness_fin_two`.

## References

* Jennifer Zvonek, Andrew Horning, Alex Townsend, *ContHutch++: Stochastic trace estimation for
  implicit integral operators*, arXiv:2311.07035 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Real Set TauCeti
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

/-! ### 1. Quasimatrices, Orthogonal Range Projectors, and Reduced QR -/

namespace HilbertQuasimatrix

section Core

variable {ι : Type*}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- The Gram matrix `(⟪B i, B j⟫_ℝ)_{i,j}` of a column quasimatrix `B : ι → H`. -/
noncomputable def gramMatrix (B : ι → H) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ⟪B i, B j⟫_ℝ

theorem gramMatrix_def (B : ι → H) :
    gramMatrix B = Matrix.of fun i j ↦ ⟪B i, B j⟫_ℝ := rfl

@[simp, grind =]
theorem gramMatrix_apply (B : ι → H) (i j : ι) :
    gramMatrix B i j = ⟪B i, B j⟫_ℝ := rfl

theorem gramMatrix_eq_gram (B : ι → H) : gramMatrix B = Matrix.gram ℝ B := rfl

theorem gramMatrix_isSymm (B : ι → H) : (gramMatrix B).IsSymm :=
  Matrix.isHermitian_gram ℝ B

theorem gramMatrix_posSemidef [Finite ι] (B : ι → H) : (gramMatrix B).PosSemidef :=
  Matrix.posSemidef_gram ℝ B

theorem gramMatrix_posDef_iff_linearIndependent [Finite ι] (B : ι → H) :
    (gramMatrix B).PosDef ↔ LinearIndependent ℝ B :=
  Matrix.posDef_gram_iff_linearIndependent

theorem orthonormal_iff_gramMatrix_eq_one [DecidableEq ι] (B : ι → H) :
    Orthonormal ℝ B ↔ gramMatrix B = 1 :=
  Matrix.gram_eq_one_iff_orthonormal.symm

/-- Synthesis operator `EuclideanSpace ℝ ι →L[ℝ] H` sending `c ↦ ∑ i, c i • B i`. -/
noncomputable def synthesisCLM [Fintype ι] (B : ι → H) : EuclideanSpace ℝ ι →L[ℝ] H :=
  (TauCeti.synthesisMap ℝ B).toContinuousLinearMap

@[simp, grind =]
theorem synthesisCLM_apply [Fintype ι] (B : ι → H) (c : EuclideanSpace ℝ ι) :
    synthesisCLM B c = ∑ i, c i • B i :=
  TauCeti.synthesisMap_apply B c

/-- Analysis operator `H →L[ℝ] EuclideanSpace ℝ ι` sending `u ↦ (⟪B i, u⟫_ℝ)_i`. -/
noncomputable def analysisCLM [Fintype ι] (B : ι → H) : H →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.mkContinuous (TauCeti.analysisMap ℝ B) (√(∑ i : ι, ‖B i‖ ^ 2)) fun u ↦ by
    have hsq :
        ‖TauCeti.analysisMap ℝ B u‖ ^ 2 ≤ (∑ i : ι, ‖B i‖ ^ 2) * ‖u‖ ^ 2 := by
      rw [TauCeti.norm_analysisMap_sq, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, ← sq_abs ⟪B i, u⟫_ℝ]
      exact (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (B i) u) 2).trans_eq
        (mul_pow _ _ 2)
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg u),
      ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Real.sqrt_le_sqrt hsq

@[simp, grind =]
theorem analysisCLM_apply [Fintype ι] (B : ι → H) (u : H) (i : ι) :
    analysisCLM B u i = ⟪B i, u⟫_ℝ := by
  simp [analysisCLM]

theorem inner_synthesisCLM_left [Fintype ι] (B : ι → H) (c : EuclideanSpace ℝ ι) (u : H) :
    ⟪synthesisCLM B c, u⟫_ℝ = ⟪c, analysisCLM B u⟫_ℝ := by
  change ⟪TauCeti.synthesisMap ℝ B c, u⟫_ℝ = ⟪c, TauCeti.analysisMap ℝ B u⟫_ℝ
  exact TauCeti.inner_synthesisMap_left B c u

theorem inner_synthesisCLM_right [Fintype ι] (B : ι → H) (u : H) (c : EuclideanSpace ℝ ι) :
    ⟪u, synthesisCLM B c⟫_ℝ = ⟪analysisCLM B u, c⟫_ℝ := by
  rw [real_inner_comm, inner_synthesisCLM_left, real_inner_comm]

theorem adjoint_analysisCLM [Fintype ι] [CompleteSpace H] (B : ι → H) :
    ContinuousLinearMap.adjoint (analysisCLM B) = synthesisCLM B := by
  ext c : 1
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_synthesisCLM_left]

theorem adjoint_synthesisCLM [Fintype ι] [CompleteSpace H] (B : ι → H) :
    ContinuousLinearMap.adjoint (synthesisCLM B) = analysisCLM B := by
  ext u : 1
  refine ext_inner_right ℝ fun c ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_synthesisCLM_right]

theorem analysisCLM_comp_synthesisCLM [Fintype ι] [DecidableEq ι] (B : ι → H) :
    analysisCLM B ∘L synthesisCLM B = Matrix.toEuclideanCLM (𝕜 := ℝ) (gramMatrix B) := by
  ext c i
  simp only [ContinuousLinearMap.comp_apply, analysisCLM_apply, synthesisCLM_apply,
    inner_sum, inner_smul_right, Matrix.toEuclideanCLM_apply_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

theorem synthesisCLM_comp [Fintype ι] (F : H →L[ℝ] H₂) (B : ι → H) :
    synthesisCLM (F ∘ B) = F ∘L synthesisCLM B := by
  ext c
  simp only [synthesisCLM_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
    map_sum, map_smul]

theorem analysisCLM_comp [Fintype ι] [CompleteSpace H] [CompleteSpace H₂]
    (F : H →L[ℝ] H₂) (B : ι → H) :
    analysisCLM (F ∘ B) = analysisCLM B ∘L ContinuousLinearMap.adjoint F := by
  ext u i
  simp only [analysisCLM_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]

/-- Finite-dimensional column span `Submodule.span ℝ (Set.range B)` of a quasimatrix `B`. -/
def colSpan (B : ι → H) : Submodule ℝ H :=
  Submodule.span ℝ (Set.range B)

theorem colSpan_def (B : ι → H) : colSpan B = Submodule.span ℝ (Set.range B) := rfl

instance finiteDimensional_colSpan [Finite ι] (B : ι → H) : FiniteDimensional ℝ (colSpan B) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range B)

theorem mem_colSpan_self (B : ι → H) (i : ι) : B i ∈ colSpan B :=
  Submodule.subset_span ⟨i, rfl⟩

theorem colSpan_eq_range_synthesisCLM [Fintype ι] (B : ι → H) :
    colSpan B = LinearMap.range (synthesisCLM B : EuclideanSpace ℝ ι →ₗ[ℝ] H) := by
  rw [colSpan_def, ← TauCeti.range_synthesisMap B]
  rfl

theorem colSpan_comp (F : H →L[ℝ] H₂) (B : ι → H) :
    colSpan (F ∘ B) = (colSpan B).map (F : H →ₗ[ℝ] H₂) := by
  rw [colSpan_def, colSpan_def, Set.range_comp, Submodule.map_span]
  rfl

/-- Orthogonal projection onto `colSpan B` in a Hilbert space `H`. -/
noncomputable def rangeProj [Finite ι] (B : ι → H) : H →L[ℝ] H :=
  (colSpan B).starProjection

theorem rangeProj_def [Finite ι] (B : ι → H) :
    rangeProj B = (colSpan B).starProjection := rfl

/-- Complementary orthogonal projection `id - rangeProj B` onto `(colSpan B)ᗮ`. -/
noncomputable def complRangeProj [Finite ι] (B : ι → H) : H →L[ℝ] H :=
  ContinuousLinearMap.id ℝ H - rangeProj B

theorem complRangeProj_def [Finite ι] (B : ι → H) :
    complRangeProj B = ContinuousLinearMap.id ℝ H - rangeProj B := rfl

section Projections

variable [Finite ι]

theorem complRangeProj_eq_orthogonal_starProjection (B : ι → H) :
    complRangeProj B = (colSpan B)ᗮ.starProjection := by
  rw [complRangeProj_def, rangeProj_def, Submodule.starProjection_orthogonal']
  rfl

@[simp]
theorem rangeProj_add_complRangeProj (B : ι → H) :
    rangeProj B + complRangeProj B = ContinuousLinearMap.id ℝ H :=
  add_sub_cancel _ _

@[simp]
theorem complRangeProj_add_rangeProj (B : ι → H) :
    complRangeProj B + rangeProj B = ContinuousLinearMap.id ℝ H := by
  rw [add_comm, rangeProj_add_complRangeProj]

theorem isSymmetric_rangeProj (B : ι → H) : (rangeProj B : H →ₗ[ℝ] H).IsSymmetric :=
  (colSpan B).starProjection_isSymmetric

theorem isSymmetric_complRangeProj (B : ι → H) :
    (complRangeProj B : H →ₗ[ℝ] H).IsSymmetric := by
  rw [complRangeProj_eq_orthogonal_starProjection]
  exact (colSpan B)ᗮ.starProjection_isSymmetric

@[simp]
theorem adjoint_rangeProj [CompleteSpace H] (B : ι → H) :
    ContinuousLinearMap.adjoint (rangeProj B) = rangeProj B :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 (isSymmetric_rangeProj B)).adjoint_eq

@[simp]
theorem adjoint_complRangeProj [CompleteSpace H] (B : ι → H) :
    ContinuousLinearMap.adjoint (complRangeProj B) = complRangeProj B :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 (isSymmetric_complRangeProj B)).adjoint_eq

@[simp]
theorem rangeProj_comp_rangeProj (B : ι → H) : rangeProj B ∘L rangeProj B = rangeProj B := by
  ext x
  exact Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _)

@[simp]
theorem complRangeProj_comp_complRangeProj (B : ι → H) :
    complRangeProj B ∘L complRangeProj B = complRangeProj B := by
  ext x
  rw [complRangeProj_eq_orthogonal_starProjection, ContinuousLinearMap.comp_apply]
  exact Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _)

@[simp]
theorem rangeProj_comp_complRangeProj (B : ι → H) :
    rangeProj B ∘L complRangeProj B = 0 := by
  rw [complRangeProj_def, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id,
    rangeProj_comp_rangeProj, sub_self]

@[simp]
theorem complRangeProj_comp_rangeProj (B : ι → H) :
    complRangeProj B ∘L rangeProj B = 0 := by
  rw [complRangeProj_def, ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp,
    rangeProj_comp_rangeProj, sub_self]

theorem isPositive_rangeProj (B : ι → H) : (rangeProj B).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨isSymmetric_rangeProj B, fun x ↦ ?_⟩
  rw [rangeProj_def]
  exact (colSpan B).re_inner_starProjection_nonneg x

theorem isPositive_complRangeProj (B : ι → H) : (complRangeProj B).IsPositive := by
  rw [complRangeProj_eq_orthogonal_starProjection, ContinuousLinearMap.isPositive_iff]
  refine ⟨(colSpan B)ᗮ.starProjection_isSymmetric, fun x ↦ ?_⟩
  exact (colSpan B)ᗮ.re_inner_starProjection_nonneg x

theorem norm_rangeProj_le_one (B : ι → H) : ‖rangeProj B‖ ≤ 1 :=
  (colSpan B).starProjection_norm_le

theorem norm_complRangeProj_le_one (B : ι → H) : ‖complRangeProj B‖ ≤ 1 := by
  rw [complRangeProj_eq_orthogonal_starProjection]
  exact (colSpan B)ᗮ.starProjection_norm_le

@[simp]
theorem rangeProj_apply_col (B : ι → H) (i : ι) : rangeProj B (B i) = B i :=
  Submodule.starProjection_eq_self_iff.2 (mem_colSpan_self B i)

@[simp]
theorem complRangeProj_apply_col (B : ι → H) (i : ι) : complRangeProj B (B i) = 0 := by
  simp [complRangeProj_def]

theorem rangeProj_comp_eq_self_of_colSpan_le {κ : Type*} [Finite κ] {B : ι → H} {C : κ → H}
    (hBC : colSpan B ≤ colSpan C) :
    rangeProj C ∘L rangeProj B = rangeProj B := by
  ext u
  exact Submodule.starProjection_eq_self_iff.2 (hBC (Submodule.starProjection_apply_mem _ _))

theorem complRangeProj_comp_rangeProj_eq_zero_of_colSpan_le {κ : Type*} [Finite κ]
    {B : ι → H} {C : κ → H} (hBC : colSpan B ≤ colSpan C) :
    complRangeProj C ∘L rangeProj B = 0 := by
  ext u
  simp [complRangeProj_def, rangeProj_def,
    Submodule.starProjection_eq_self_iff.2 (hBC (Submodule.starProjection_apply_mem _ _))]

theorem complRangeProj_sub_rangeProj {B : ι → H} (u : H) (w : H) (hw : w ∈ colSpan B) :
    complRangeProj B (u - w) = complRangeProj B u := by
  rw [map_sub, complRangeProj_eq_orthogonal_starProjection,
    Submodule.starProjection_orthogonal_apply_eq_zero hw, sub_zero]

end Projections

section OrthonormalProjections

variable [Fintype ι]

theorem rangeProj_eq_sum_rankOne_of_orthonormal {B : ι → H} (hB : Orthonormal ℝ B) :
    rangeProj B = ∑ i, InnerProductSpace.rankOne ℝ (B i) (B i) := by
  ext u
  rw [rangeProj_def, hB.starProjection_apply_eq_sum (colSpan_def B).symm]
  simp [InnerProductSpace.rankOne_apply]

theorem rangeProj_apply_eq_sum_of_orthonormal {B : ι → H} (hB : Orthonormal ℝ B) (u : H) :
    rangeProj B u = ∑ i : ι, ⟪B i, u⟫_ℝ • B i := by
  rw [rangeProj_eq_sum_rankOne_of_orthonormal hB]
  simp [InnerProductSpace.rankOne_apply]

theorem rangeProj_eq_synthesisCLM_comp_analysisCLM_of_orthonormal {B : ι → H}
    (hB : Orthonormal ℝ B) :
    rangeProj B = synthesisCLM B ∘L analysisCLM B := by
  ext u
  simp [rangeProj_apply_eq_sum_of_orthonormal hB]

end OrthonormalProjections

section QR

private lemma rangeProj_eq_of_colSpan_eq {ι κ : Type*} [Finite ι] [Finite κ]
    {B : ι → H} {C : κ → H} (h : colSpan B = colSpan C) :
    rangeProj B = rangeProj C := by
  ext x
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (h ▸ Submodule.starProjection_apply_mem _ _) fun y hy ↦ ?_
  rw [real_inner_comm]
  exact Submodule.starProjection_inner_eq_zero x y (h.symm ▸ hy)

/-- Every finite quasimatrix `Y : ι → H` admits an orthonormal family spanning the exact same
subspace `colSpan Y` (and hence having the same `rangeProj`). -/
theorem exists_orthonormal_colSpan_eq [Finite ι] (Y : ι → H) :
    ∃ (r : ℕ) (Q : Fin r → H), Orthonormal ℝ Q ∧ colSpan Q = colSpan Y ∧
      rangeProj Q = rangeProj Y := by
  classical
  let := Fintype.ofFinite ι
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let Yf : Fin (Fintype.card ι) → H := Y ∘ e
  let G : Fin (Fintype.card ι) → H := InnerProductSpace.gramSchmidtNormed ℝ Yf
  let s : Finset (Fin (Fintype.card ι)) := Finset.univ.filter fun i ↦ G i ≠ 0
  let r : ℕ := s.card
  let Q : Fin r → H := fun j ↦ G (s.orderEmbOfFin rfl j)
  have hG_orth := InnerProductSpace.gramSchmidtNormed_orthonormal' (𝕜 := ℝ) Yf
  have hQ_orth : Orthonormal ℝ Q := by
    refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩
    · have hj_mem : s.orderEmbOfFin rfl j ∈ s := Finset.orderEmbOfFin_mem s rfl j
      exact hG_orth.1 ⟨s.orderEmbOfFin rfl j, (Finset.mem_filter.1 hj_mem).2⟩
    · refine hG_orth.2 (i := ⟨s.orderEmbOfFin rfl i,
          (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem s rfl i)).2⟩)
        (j := ⟨s.orderEmbOfFin rfl j,
          (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem s rfl j)).2⟩) ?_
      intro h
      exact hij ((s.orderEmbOfFin rfl).injective (by simpa using congrArg Subtype.val h))
  have hspan : colSpan Q = colSpan Y := by
    have hYf_span : colSpan Yf = colSpan Y := by
      rw [colSpan_def, colSpan_def, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
    rw [← hYf_span, colSpan_def, colSpan_def, ← InnerProductSpace.span_gramSchmidt ℝ Yf,
      ← InnerProductSpace.span_gramSchmidtNormed_range (𝕜 := ℝ) Yf]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨_, rfl⟩
    · rintro _ ⟨i, rfl⟩
      by_cases hi : G i = 0
      · change G i ∈ Submodule.span ℝ (Set.range Q)
        rw [hi]
        exact Submodule.zero_mem _
      · have his : i ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
        have himem : i ∈ Set.range (s.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin s rfl]
          exact his
        obtain ⟨j, hj⟩ := himem
        exact Submodule.subset_span ⟨j, by dsimp [Q]; rw [hj]⟩
  exact ⟨r, Q, hQ_orth, hspan, rangeProj_eq_of_colSpan_eq hspan⟩

/-- Reduced quasimatrix QR decomposition for linearly independent columns `Y : Fin n → H`:
there exist `Q : Fin n → H` with `Orthonormal ℝ Q` and an upper-triangular matrix
`R : Matrix (Fin n) (Fin n) ℝ` with strictly positive diagonal such that
`Y j = ∑ i, R i j • Q i` for every `j`, and `rangeProj Q = rangeProj Y`. -/
theorem exists_qr_of_linearIndependent {n : ℕ} {Y : Fin n → H}
    (hY : LinearIndependent ℝ Y) :
    ∃ (Q : Fin n → H) (R : Matrix (Fin n) (Fin n) ℝ),
      Orthonormal ℝ Q ∧
      (∀ i j : Fin n, j < i → R i j = 0) ∧
      (∀ i : Fin n, 0 < R i i) ∧
      (∀ j : Fin n, Y j = ∑ i : Fin n, R i j • Q i) ∧
      colSpan Q = colSpan Y ∧
      rangeProj Q = rangeProj Y := by
  let Q : Fin n → H := InnerProductSpace.gramSchmidtNormed ℝ Y
  let R : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ ⟪Q i, Y j⟫_ℝ
  have hQ_orth : Orthonormal ℝ Q :=
    InnerProductSpace.gramSchmidtNormed_orthonormal (𝕜 := ℝ) hY
  have hQ_span : colSpan Q = colSpan Y := by
    rw [colSpan_def, colSpan_def, InnerProductSpace.span_gramSchmidtNormed_range,
      InnerProductSpace.span_gramSchmidt]
  have hR_tri (i j : Fin n) (hij : j < i) : R i j = 0 := by
    simp only [R, Matrix.of_apply, Q, InnerProductSpace.gramSchmidtNormed, inner_smul_left]
    rw [InnerProductSpace.gramSchmidt_inv_triangular ℝ Y hij, mul_zero]
  have hR_diag (i : Fin n) : 0 < R i i := by
    simp only [R, Matrix.of_apply, Q]
    rw [InnerProductSpace.inner_gramSchmidtNormed_eq_norm]
    exact norm_pos_iff.2 (InnerProductSpace.gramSchmidt_ne_zero i hY)
  have hQR (j : Fin n) : Y j = ∑ i : Fin n, R i j • Q i := by
    have hj_mem : Y j ∈ colSpan Q := hQ_span.symm ▸ mem_colSpan_self Y j
    have hproj := Submodule.starProjection_eq_self_iff.2 hj_mem
    rw [← rangeProj_def, rangeProj_apply_eq_sum_of_orthonormal hQ_orth] at hproj
    simpa [R] using hproj.symm
  exact ⟨Q, R, hQ_orth, hR_tri, hR_diag, hQR, hQ_span, rangeProj_eq_of_colSpan_eq hQ_span⟩

/-- Every Hilbert basis of a real Hilbert space `H` has cardinality at least `n` whenever
`(n : Cardinal) ≤ Module.rank ℝ H`. -/
theorem le_card_of_hilbertBasis {ι' : Type*} (b : HilbertBasis ι' ℝ H) {n : ℕ}
    (hn : (n : Cardinal) ≤ Module.rank ℝ H) : (n : Cardinal) ≤ Cardinal.mk ι' := by
  by_cases hfin : Finite ι'
  · have := Fintype.ofFinite ι'
    let S := Submodule.span ℝ (Set.range (b : ι' → H))
    have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    have hsp : S = ⊤ := by
      rw [← S.isClosed_of_finiteDimensional.submodule_topologicalClosure_eq]; exact b.dense_span
    have hfin_r : Finite (Set.range (b : ι' → H)) := Set.finite_range _
    have := Fintype.ofFinite (Set.range (b : ι' → H))
    have hrank : Module.rank ℝ H ≤ (Fintype.card ι' : Cardinal) := by
      rw [← rank_top ℝ H, ← hsp]
      refine (rank_span_le _).trans ?_
      rw [Cardinal.mk_fintype]
      exact_mod_cast Fintype.card_range_le (b : ι' → H)
    have hle_nat : n ≤ Fintype.card ι' := Nat.cast_le.1 (hn.trans hrank)
    rw [Cardinal.mk_fintype]
    exact_mod_cast hle_nat
  · have := not_finite_iff_infinite.1 hfin
    exact (Cardinal.natCast_lt_aleph0 (n := n)).le.trans (Cardinal.aleph0_le_mk _)

/-- When `(n : Cardinal) ≤ Module.rank ℝ H`, any `Y : Fin n → H` lies in the span of an
orthonormal `n`-column quasimatrix `Q : Fin n → H` (rectangular QR with padded orthonormal
columns). -/
theorem exists_orthonormal_colSpan_le_of_le_rank [CompleteSpace H] {n : ℕ}
    (hn : (n : Cardinal) ≤ Module.rank ℝ H) (Y : Fin n → H) :
    ∃ Q : Fin n → H, Orthonormal ℝ Q ∧ colSpan Y ≤ colSpan Q := by
  classical
  obtain ⟨r, Q₀, hQ₀, hspan, -⟩ := exists_orthonormal_colSpan_eq Y
  have hr_le : r ≤ n := by
    have hfin : Module.finrank ℝ (colSpan Y) ≤ n := by
      rw [colSpan_def]
      exact (finrank_range_le_card (R := ℝ) Y).trans_eq (Fintype.card_fin n)
    have hr_eq : Module.finrank ℝ (colSpan Q₀) = r := by
      rw [colSpan_def, finrank_span_eq_card hQ₀.linearIndependent, Fintype.card_fin]
    rw [hspan] at hr_eq
    omega
  have hQ₀_inj : Function.Injective Q₀ := hQ₀.linearIndependent.injective
  have hset : Orthonormal ℝ ((↑) : Set.range Q₀ → H) :=
    (orthonormal_subtype_range hQ₀_inj).2 hQ₀
  obtain ⟨B, b, hsub, hb_coe⟩ := hset.exists_hilbertBasis_extension
  have hcard_le : (n : Cardinal) ≤ Cardinal.mk B := le_card_of_hilbertBasis b hn
  let s₀ : Finset B := Finset.univ.image fun j : Fin r ↦ ⟨Q₀ j, hsub ⟨j, rfl⟩⟩
  have hs₀_card : s₀.card = r := by
    rw [Finset.card_image_of_injective _ fun i j h ↦ hQ₀_inj (congrArg Subtype.val h),
      Finset.card_fin]
  have h_emb : Nonempty (Fin (n - r) ↪ {x : B // x ∉ s₀}) := by
    by_cases hfinB : Finite B
    · have := Fintype.ofFinite B
      have hnB : n ≤ Fintype.card B := by simpa using hcard_le
      have hcard_c : Fintype.card {x : B // x ∉ s₀} = Fintype.card B - r := by
        have hsum := Fintype.card_subtype_compl (fun x : B ↦ x ∈ s₀)
        have hmem : Fintype.card {x : B // x ∈ s₀} = r := by simp [hs₀_card]
        omega
      have hle_nat : n - r ≤ Fintype.card {x : B // x ∉ s₀} := by omega
      refine Cardinal.lift_mk_le'.1 ?_
      rw [Cardinal.mk_fintype, Cardinal.mk_fintype, Fintype.card_fin,
        Cardinal.lift_natCast, Cardinal.lift_natCast]
      exact Nat.cast_le.2 hle_nat
    · have hinfB : Infinite B := not_finite_iff_infinite.1 hfinB
      have hinf_c : Infinite {x : B // x ∉ s₀} :=
        (Set.Finite.infinite_compl (Finset.finite_toSet s₀)).to_subtype
      exact ⟨⟨fun k ↦ Infinite.natEmbedding {x : B // x ∉ s₀} k.val,
        fun i j hij ↦ Fin.ext ((Infinite.natEmbedding _).injective hij)⟩⟩
  obtain ⟨emb⟩ := h_emb
  let idx : Fin n → B := fun j ↦
    if hj : (j : ℕ) < r then ⟨Q₀ ⟨j.val, hj⟩, hsub ⟨_, rfl⟩⟩
    else (emb ⟨j.val - r, by omega⟩).val
  have hidx_inj : Function.Injective idx := fun i j hij ↦ by
    by_cases hi : (i : ℕ) < r <;> by_cases hj : (j : ℕ) < r
    · simp only [idx, hi, hj, ↓reduceDIte] at hij
      have hfin : (⟨i.val, hi⟩ : Fin r) = ⟨j.val, hj⟩ := hQ₀_inj (congrArg Subtype.val hij)
      exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) hfin)
    · exfalso
      have hm1 : idx i ∈ s₀ := by
        simp only [idx, hi, ↓reduceDIte]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hm2 : idx j ∉ s₀ := by
        simp only [idx, hj, ↓reduceDIte]
        exact (emb ⟨j.val - r, by omega⟩).property
      exact hm2 (hij ▸ hm1)
    · exfalso
      have hm1 : idx j ∈ s₀ := by
        simp only [idx, hj, ↓reduceDIte]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hm2 : idx i ∉ s₀ := by
        simp only [idx, hi, ↓reduceDIte]
        exact (emb ⟨i.val - r, by omega⟩).property
      exact hm2 (hij.symm ▸ hm1)
    · simp only [idx, hi, hj, ↓reduceDIte] at hij
      have h1 := congrArg Fin.val (emb.injective (Subtype.ext hij))
      dsimp at h1
      exact Fin.ext (by omega)
  let Q : Fin n → H := b ∘ idx
  refine ⟨Q, b.orthonormal.comp _ hidx_inj, ?_⟩
  rw [← hspan, colSpan_def, colSpan_def, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  refine Submodule.subset_span ⟨⟨j.val, lt_of_lt_of_le j.isLt hr_le⟩, ?_⟩
  simp [Q, idx, j.isLt, hb_coe]

end QR

end Core

end HilbertQuasimatrix

/-! ### 2. Exact Hilbert-Space `Hutch++` Trace Splitting and Residual Contraction -/

namespace ContinuousLinearMap

section HilbertHutchPP

variable {H H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

omit [CompleteSpace H] in
/-- If `F : H →L[ℝ] H` is positive and `P : H →L[ℝ] H` is symmetric, then `P ∘L F ∘L P`
is positive. -/
theorem IsPositive.comp_symmetric_conj {F P : H →L[ℝ] H}
    (hF : F.IsPositive) (hP : (P : H →ₗ[ℝ] H).IsSymmetric) :
    (P ∘L F ∘L P).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · calc ⟪(P ∘L F ∘L P) x, y⟫_ℝ = ⟪F (P x), P y⟫_ℝ := hP (F (P x)) y
      _ = ⟪P x, F (P y)⟫_ℝ := hF.isSymmetric (P x) (P y)
      _ = ⟪x, (P ∘L F ∘L P) y⟫_ℝ := hP x (F (P y))
  · calc 0 ≤ ⟪F (P x), P x⟫_ℝ := hF.inner_nonneg_left (P x)
      _ = ⟪(P ∘L F ∘L P) x, x⟫_ℝ := (hP (F (P x)) x).symm

omit [CompleteSpace H] in
/-- If `F : H →L[ℝ] H` is trace-class (`F.nuclearENorm < ⊤`) and `P, Q : H →L[ℝ] H` are
bounded, then `(P ∘L F ∘L Q).nuclearENorm < ⊤`. -/
theorem nuclearENorm_comp_comp_lt_top {F : H →L[ℝ] H} (hF : F.nuclearENorm < ⊤)
    (P Q : H →L[ℝ] H) :
    (P ∘L F ∘L Q).nuclearENorm < ⊤ :=
  (nuclearENorm_comp_comp_le P F Q).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hF) eNorm_lt_top)

/-- **Exact Hilbert-space `Hutch++` trace splitting.** For any positive trace-class operator
`F : H →L[ℝ] H` and any orthogonal projection `P : H →L[ℝ] H` (`P.IsSymmetric`,
`P ∘L P = P`), both `P ∘L F ∘L P` and `(id - P) ∘L F ∘L (id - P)` are positive
trace-class, and `F.operatorTrace` equals the sum of their traces. -/
theorem operatorTrace_comp_proj_add_compl {F P : H →L[ℝ] H}
    (hF_pos : F.IsPositive) (hF_fin : F.nuclearENorm < ⊤)
    (hP_symm : (P : H →ₗ[ℝ] H).IsSymmetric) (hP_idem : P ∘L P = P) :
    (P ∘L F ∘L P).IsPositive ∧
      (P ∘L F ∘L P).nuclearENorm < ⊤ ∧
      ((ContinuousLinearMap.id ℝ H - P) ∘L F ∘L
        (ContinuousLinearMap.id ℝ H - P)).IsPositive ∧
      ((ContinuousLinearMap.id ℝ H - P) ∘L F ∘L
        (ContinuousLinearMap.id ℝ H - P)).nuclearENorm < ⊤ ∧
      F.operatorTrace =
        (P ∘L F ∘L P).operatorTrace +
          ((ContinuousLinearMap.id ℝ H - P) ∘L F ∘L
            (ContinuousLinearMap.id ℝ H - P)).operatorTrace := by
  let Q := ContinuousLinearMap.id ℝ H - P
  have hQ_symm : (Q : H →ₗ[ℝ] H).IsSymmetric := fun x y ↦ by
    change ⟪x - P x, y⟫_ℝ = ⟪x, y - P y⟫_ℝ
    simp only [inner_sub_left, inner_sub_right]
    congr 1
    exact hP_symm x y
  have hQ_idem : Q ∘L Q = Q := by
    simp only [Q, comp_sub, sub_comp, id_comp, comp_id, hP_idem]
    abel
  have hPFP_pos := hF_pos.comp_symmetric_conj hP_symm
  have hQFQ_pos := hF_pos.comp_symmetric_conj hQ_symm
  have hPFP_fin := nuclearENorm_comp_comp_lt_top hF_fin P P
  have hQFQ_fin := nuclearENorm_comp_comp_lt_top hF_fin Q Q
  have hFP_fin : (F ∘L P).nuclearENorm < ⊤ := by
    simpa only [id_comp] using nuclearENorm_comp_comp_lt_top hF_fin (ContinuousLinearMap.id ℝ H) P
  have hFQ_fin : (F ∘L Q).nuclearENorm < ⊤ := by
    simpa only [id_comp] using nuclearENorm_comp_comp_lt_top hF_fin (ContinuousLinearMap.id ℝ H) Q
  have hmem (T : H →L[ℝ] H) (hT : T.nuclearENorm < ⊤) :
      T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule := by
    rwa [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass]
  have htr1 : (P ∘L F ∘L P).operatorTrace = (F ∘L P).operatorTrace := by
    rw [operatorTrace_comp_comm hFP_fin P]
    simp only [comp_assoc, hP_idem]
  have htr2 : (Q ∘L F ∘L Q).operatorTrace = (F ∘L Q).operatorTrace := by
    rw [operatorTrace_comp_comm hFQ_fin Q]
    simp only [comp_assoc, hQ_idem]
  have hsum_op : F ∘L P + F ∘L Q = F := by
    rw [← comp_add]
    simp [Q]
  refine ⟨hPFP_pos, hPFP_fin, hQFQ_pos, hQFQ_fin, ?_⟩
  rw [htr1, htr2,
    ← operatorTrace_add_of_mem_traceClass (hmem _ hFP_fin) (hmem _ hFQ_fin), hsum_op]

/-- **Orthonormal compression formula for `Hutch++` projected trace.** If `Q : ι → H` is
orthonormal (`Orthonormal ℝ Q`) and `F : H →L[ℝ] H` is trace-class, then writing
`P := HilbertQuasimatrix.rangeProj Q`,
`(P ∘L F ∘L P).operatorTrace = ∑ i, ⟪Q i, F (Q i)⟫_ℝ`. -/
theorem operatorTrace_comp_proj_eq_sum_of_orthonormal {ι : Type*} [Fintype ι]
    {Q : ι → H} (hQ : Orthonormal ℝ Q) {F : H →L[ℝ] H} (hF_fin : F.nuclearENorm < ⊤) :
    (HilbertQuasimatrix.rangeProj Q ∘L F ∘L HilbertQuasimatrix.rangeProj Q).operatorTrace =
      ∑ i : ι, ⟪Q i, F (Q i)⟫_ℝ := by
  let P := HilbertQuasimatrix.rangeProj Q
  have hP_sum : P = ∑ i : ι, InnerProductSpace.rankOne ℝ (Q i) (Q i) :=
    HilbertQuasimatrix.rangeProj_eq_sum_rankOne_of_orthonormal hQ
  have hP_idem : P ∘L P = P := HilbertQuasimatrix.rangeProj_comp_rangeProj Q
  have hFP_fin : (F ∘L P).nuclearENorm < ⊤ := by
    simpa only [id_comp] using nuclearENorm_comp_comp_lt_top hF_fin (ContinuousLinearMap.id ℝ H) P
  have htr1 : (P ∘L F ∘L P).operatorTrace = (F ∘L P).operatorTrace := by
    rw [operatorTrace_comp_comm hFP_fin P]
    simp only [comp_assoc, hP_idem]
  have hcomp_sum :
      F ∘L ∑ i : ι, InnerProductSpace.rankOne ℝ (Q i) (Q i) =
        ∑ i : ι, InnerProductSpace.rankOne ℝ (F (Q i)) (Q i) := by
    ext x
    simp [sum_apply, InnerProductSpace.rankOne_apply]
  rw [htr1, hP_sum, hcomp_sum]
  have hmem_term (i : ι) :
      InnerProductSpace.rankOne ℝ (F (Q i)) (Q i) ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule :=
    rankOne_mem_traceClass (F (Q i)) (Q i)
  have hsum_eq :
      (∑ i : ι, InnerProductSpace.rankOne ℝ (F (Q i)) (Q i)).operatorTrace =
        ∑ i : ι, (InnerProductSpace.rankOne ℝ (F (Q i)) (Q i)).operatorTrace := by
    classical
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        operatorTrace_add_of_mem_traceClass (hmem_term a)
          (Submodule.sum_mem _ fun i _ ↦ hmem_term i), ih]
  rw [hsum_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact operatorTrace_rankOne (F (Q i)) (Q i)

/-- Matrix-trace variant of `operatorTrace_comp_proj_eq_sum_of_orthonormal`. -/
theorem operatorTrace_comp_proj_eq_matrix_trace_of_orthonormal {ι : Type*} [Fintype ι]
    {Q : ι → H} (hQ : Orthonormal ℝ Q) {F : H →L[ℝ] H} (hF_fin : F.nuclearENorm < ⊤) :
    (HilbertQuasimatrix.rangeProj Q ∘L F ∘L HilbertQuasimatrix.rangeProj Q).operatorTrace =
      (Matrix.of fun i j ↦ ⟪Q i, F (Q j)⟫_ℝ).trace := by
  rw [operatorTrace_comp_proj_eq_sum_of_orthonormal hQ hF_fin]
  rfl

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- **Hilbert–Schmidt energy contraction for the two-sided `Hutch++` residual.** For any
`T : H₁ →L[ℝ] H₂`, right-composing by `R : H₁ →L[ℝ] H₁` (`‖R‖ ≤ 1`) contracts the Hilbert–Schmidt
energy. -/
theorem hilbertSchmidtEnergy_comp_le_of_opNorm_le_one {ι : Type*}
    (T : H₁ →L[ℝ] H₂) {R : H₁ →L[ℝ] H₁} (hR : ‖R‖ ≤ 1)
    (b : HilbertBasis ι ℝ H₁) :
    (T ∘L R).hilbertSchmidtEnergy b ≤ T.hilbertSchmidtEnergy b := by
  have hRe : ‖R‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 hR
  calc (T ∘L R).hilbertSchmidtEnergy b
      ≤ T.hilbertSchmidtEnergy b * ‖R‖ₑ ^ 2 := hilbertSchmidtEnergy_comp_le_right T R b b
    _ ≤ T.hilbertSchmidtEnergy b * 1 ^ 2 := by gcongr
    _ = T.hilbertSchmidtEnergy b := by simp

omit [CompleteSpace H] in
/-- **Hilbert–Schmidt residual contraction for `Hutch++`.** For any `F : H →L[ℝ] H` and
orthogonal projection `P = U.starProjection` (for any closed submodule `U`, e.g., `colSpan Y`),
`((id - P) ∘L F ∘L (id - P)).hilbertSchmidtEnergy b` is bounded by
`((id - P) ∘L F).hilbertSchmidtEnergy b`. -/
theorem hilbertSchmidtEnergy_compl_comp_compl_le {ι : Type*}
    (F : H →L[ℝ] H) (U : Submodule ℝ H) [U.HasOrthogonalProjection]
    (b : HilbertBasis ι ℝ H) :
    ((ContinuousLinearMap.id ℝ H - U.starProjection) ∘L F ∘L
        (ContinuousLinearMap.id ℝ H - U.starProjection)).hilbertSchmidtEnergy b ≤
      ((ContinuousLinearMap.id ℝ H - U.starProjection) ∘L F).hilbertSchmidtEnergy b := by
  have hnorm : ‖ContinuousLinearMap.id ℝ H - U.starProjection‖ ≤ 1 := by
    rw [show ContinuousLinearMap.id ℝ H - U.starProjection = Uᗮ.starProjection from
      (Submodule.starProjection_orthogonal' U).symm]
    exact Uᗮ.starProjection_norm_le
  simpa only [comp_assoc] using
    hilbertSchmidtEnergy_comp_le_of_opNorm_le_one
      ((ContinuousLinearMap.id ℝ H - U.starProjection) ∘L F) hnorm b

/-- Hilbert–Schmidt norm contraction for `Hutch++` under `((id - P) ∘L F).IsHilbertSchmidt`
(in particular whenever `F.IsHilbertSchmidt` or `F.nuclearENorm < ⊤`). -/
theorem hilbertSchmidtNorm_compl_comp_compl_le
    {F : H →L[ℝ] H} (U : Submodule ℝ H) [U.HasOrthogonalProjection]
    (hPF : ((ContinuousLinearMap.id ℝ H - U.starProjection) ∘L F).IsHilbertSchmidt) :
    ((ContinuousLinearMap.id ℝ H - U.starProjection) ∘L F ∘L
        (ContinuousLinearMap.id ℝ H - U.starProjection)).hilbertSchmidtNorm ≤
      ((ContinuousLinearMap.id ℝ H - U.starProjection) ∘L F).hilbertSchmidtNorm := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ H
  have hfin :
      ((ContinuousLinearMap.id ℝ H - U.starProjection) ∘L F).hilbertSchmidtEnergy b ≠ ⊤ :=
    (isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b).1 hPF
  rw [hilbertSchmidtNorm_eq_sqrt _ b, hilbertSchmidtNorm_eq_sqrt _ b]
  exact Real.sqrt_le_sqrt
    (ENNReal.toReal_mono hfin (hilbertSchmidtEnergy_compl_comp_compl_le F U b))

/-- Unconditional Hilbert–Schmidt norm contraction for `Hutch++` whenever `F.IsHilbertSchmidt`
(and in particular when `F.nuclearENorm < ⊤`). -/
theorem IsHilbertSchmidt.hilbertSchmidtNorm_compl_comp_compl_le
    {F : H →L[ℝ] H} (hF : F.IsHilbertSchmidt)
    (U : Submodule ℝ H) [U.HasOrthogonalProjection] :
    ((ContinuousLinearMap.id ℝ H - U.starProjection) ∘L F ∘L
        (ContinuousLinearMap.id ℝ H - U.starProjection)).hilbertSchmidtNorm ≤
      ((ContinuousLinearMap.id ℝ H - U.starProjection) ∘L F).hilbertSchmidtNorm :=
  ContinuousLinearMap.hilbertSchmidtNorm_compl_comp_compl_le U
    (hF.comp_left (ContinuousLinearMap.id ℝ H - U.starProjection))

end HilbertHutchPP

end ContinuousLinearMap

/-! ### 3. Concrete `[Nontrivial]` Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

namespace HilbertQuasimatrix

open scoped Matrix

/-- Concrete `[Nontrivial]` positive and negative witnesses for quasimatrix QR and Hilbert-space
`Hutch++` trace splitting on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_quasimatrix_hutchPP_witness_fin_two :
    ∃ (Y : Fin 1 → EuclideanSpace ℝ (Fin 2)) (Q : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (R : Matrix (Fin 1) (Fin 1) ℝ)
      (F : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      Orthonormal ℝ Q ∧ R.IsUpperTriangular ∧ (∀ i, 0 < R i i) ∧
        synthesisCLM Y = synthesisCLM Q ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) R ∧
        F.IsPositive ∧ F.nuclearENorm < ⊤ ∧
        F.operatorTrace = 5 ∧
        (rangeProj Q ∘L F ∘L rangeProj Q).operatorTrace = 4 ∧
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - rangeProj Q) ∘L F ∘L
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
            rangeProj Q)).operatorTrace = 1 ∧
        ¬ Orthonormal ℝ Y := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let Y : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ (2 : ℝ) • e0
  let Q : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e0
  let R : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
  let F : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (4 : ℝ) • InnerProductSpace.rankOne ℝ e0 e0 +
      (1 : ℝ) • InnerProductSpace.rankOne ℝ e1 e1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have he1 : ‖e1‖ = 1 := by simp [e1]
  have he01 : ⟪e0, e1⟫_ℝ = 0 := by
    simp [e0, e1, EuclideanSpace.inner_single_left]
  have hQ : Orthonormal ℝ Q := orthonormal_iff_ite.2 fun i j ↦ by
    fin_cases i; fin_cases j; simp [Q, he0]
  have hY_not : ¬ Orthonormal ℝ Y := fun h ↦ by
    have h0 := h.1 0
    simp [Y, norm_smul, he0] at h0
  have hF_pos : F.IsPositive := by
    rw [ContinuousLinearMap.isPositive_iff]
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · change ⟪F x, y⟫_ℝ = ⟪x, F y⟫_ℝ
      simp only [F, add_apply, smul_apply, InnerProductSpace.rankOne_apply, inner_add_left,
        inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      rw [real_inner_comm x e0, real_inner_comm x e1]
      ring
    · change 0 ≤ ⟪F x, x⟫_ℝ
      simp only [F, add_apply, smul_apply, InnerProductSpace.rankOne_apply, inner_add_left,
        inner_smul_left, RCLike.conj_to_real]
      rw [real_inner_comm x e0, real_inner_comm x e1, ← sq, ← sq]
      positivity
  have hF_fin : F.nuclearENorm < ⊤ := by
    have h1 := ContinuousLinearMap.rankOne_mem_traceClass (𝕜 := ℝ) e0 e0
    have h2 := ContinuousLinearMap.rankOne_mem_traceClass (𝕜 := ℝ) e1 e1
    have hmem : F ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
        (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))).finiteSubmodule :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)
    rwa [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass] at hmem
  have hF_tr : F.operatorTrace = 5 := by
    have h1 := ContinuousLinearMap.rankOne_mem_traceClass (𝕜 := ℝ) e0 e0
    have h2 := ContinuousLinearMap.rankOne_mem_traceClass (𝕜 := ℝ) e1 e1
    rw [show F = (4 : ℝ) • InnerProductSpace.rankOne ℝ e0 e0 +
        (1 : ℝ) • InnerProductSpace.rankOne ℝ e1 e1 from rfl,
      ContinuousLinearMap.operatorTrace_add_of_mem_traceClass (Submodule.smul_mem _ _ h1)
        (Submodule.smul_mem _ _ h2),
      ContinuousLinearMap.operatorTrace_smul, ContinuousLinearMap.operatorTrace_smul,
      ContinuousLinearMap.operatorTrace_rankOne, ContinuousLinearMap.operatorTrace_rankOne,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he0, he1]
    norm_num
  have h_split := ContinuousLinearMap.operatorTrace_comp_proj_add_compl hF_pos hF_fin
    (isSymmetric_rangeProj Q) (rangeProj_comp_rangeProj Q)
  have h_proj_tr : (rangeProj Q ∘L F ∘L rangeProj Q).operatorTrace = 4 := by
    rw [ContinuousLinearMap.operatorTrace_comp_proj_eq_sum_of_orthonormal hQ hF_fin]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Q, F,
      add_apply, smul_apply, InnerProductSpace.rankOne_apply, real_inner_self_eq_norm_sq, he0,
      one_pow, one_smul]
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, he0,
      real_inner_comm e0 e1, he01]
    norm_num
  refine ⟨Y, Q, R, F, hQ, fun i j hij ↦ by fin_cases i; fin_cases j; omega,
    fun i ↦ by simp [R], ?_, hF_pos, hF_fin, hF_tr, h_proj_tr, by linarith [h_split.2.2.2.2],
    hY_not⟩
  ext c i
  simp [Y, Q, R, Matrix.mulVec, dotProduct, smul_smul, mul_comm]

end HilbertQuasimatrix
