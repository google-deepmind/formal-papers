/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.MeasureTheory.VectorMeasure.Uniqueness

/-!
# Vector-Valued Functions of Bounded Variation and Bounded Deformation

Let `Ω ⊆ ℝⁿ` be an open subset (`Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))`). This
module develops the foundational theory of matrix-valued Radon measures with respect to the
Frobenius norm (`Matrix.Norms.Frobenius`), vector-valued functions of bounded variation
`BV(Ω; ℝᴺ)`, and functions of bounded deformation `BD(Ω)`.

For an integrable vector field `u : ℝⁿ → ℝᴺ`, a matrix-valued vector measure
`Du : VectorMeasure Ω (Matrix (Fin N) (Fin n) ℝ)` is the distributional derivative of `u` on `Ω`
(`MeasureTheory.HasDistributionalDeriv`) if
`∫ x in Ω, u x k * ∂_{e_j} φ x = - ∫ᵛ x : Ω, φ x ∂[mul ℝ ℝ; Du_{kj}]`
for every `φ ∈ 𝓓^{1}(Ω, ℝ)` and all indices `k : Fin N`, `j : Fin n`.
For `N = n`, a symmetric matrix-valued vector measure
`Eu : VectorMeasure Ω (Matrix (Fin n) (Fin n) ℝ)` is the symmetric distributional derivative of
`u` on `Ω` (`MeasureTheory.HasSymmDeriv`) if
`(1 / 2) * ∫ x in Ω, (u x j * ∂_{e_k} φ x + u x k * ∂_{e_j} φ x) =`
`- ∫ᵛ x : Ω, φ x ∂[mul ℝ ℝ; Eu_{jk}]`
for every `φ ∈ 𝓓^{1}(Ω, ℝ)` and all `j, k : Fin n`.

## Main declarations

* `Matrix.frobeniusENormedAddCommMonoid`: scoped `ENormedAddCommMonoid` instance in
  `Matrix.Norms.Frobenius` aligned with the product topology on `Matrix m n E`, enabling
  `VectorMeasure.variation` on matrix-valued vector measures.
* `MeasureTheory.VectorMeasure.matrixEntry`, `MeasureTheory.VectorMeasure.matrixTranspose`,
  `MeasureTheory.VectorMeasure.matrixSymmPart`: coordinate signed measures, transposition, and
  symmetric part of a matrix-valued vector measure, with Frobenius variation bounds
  `MeasureTheory.VectorMeasure.variation_matrixTranspose`,
  `MeasureTheory.VectorMeasure.variation_matrixSymmPart_le`, and
  `MeasureTheory.VectorMeasure.isFiniteMeasure_variation_matrix`.
* `MeasureTheory.VectorMeasure.variation_withDensityᵥ_const`,
  `MeasureTheory.VectorMeasure.matrixEntry_withDensityᵥ`,
  `MeasureTheory.VectorMeasure.withDensityᵥ_restrict`,
  `MeasureTheory.VectorMeasure.restrict_withDensityᵥ`: variation, entry extraction, and
  restriction identities for vector measures with densities.
* `MeasureTheory.VectorMeasure.eq_zero_of_forall_testFunction_integral_eq_zero`,
  `MeasureTheory.VectorMeasure.ext_of_forall_testFunction_integral_eq`: uniqueness of signed Borel
  measures on an open subset of `ℝⁿ` tested against smooth compactly supported test functions
  `𝓓(Ω, ℝ)`.
* `MeasureTheory.HasDistributionalDeriv`, `MeasureTheory.hasDistributionalDeriv_iff_testFunction`,
  `MeasureTheory.MemBVVec`, `MeasureTheory.distributionalDeriv`: vector-valued `BV(Ω; ℝᴺ)` with
  uniqueness and vector-space closure.
* `MeasureTheory.HasSymmDeriv`, `MeasureTheory.hasSymmDeriv_iff_testFunction`,
  `MeasureTheory.MemBD`, `MeasureTheory.symmDeriv`, `MeasureTheory.bdNorm`: functions of bounded
  deformation `BD(Ω)`, seminorm properties, inclusion `BV(Ω; ℝⁿ) ⊆ BD(Ω)`
  (`MeasureTheory.HasDistributionalDeriv.hasSymmDeriv`, `MeasureTheory.MemBVVec.memBD`,
  `MeasureTheory.symmDeriv_variation_le_distributionalDeriv_variation`), and nontrivial witnesses.

## References

* Panu Lahti, Quoc-Hung Nguyen, *Functions of bounded variation are not dense in the Strong BD
  Norm*, arXiv:2610.21343 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-- Frobenius `ENormedAddCommMonoid` instance aligned with `Matrix`'s default product topology,
registered as a scoped instance in `Matrix.Norms.Frobenius` so `VectorMeasure.variation` works
directly on matrix-valued vector measures. -/
@[expose, instance_reducible]
noncomputable def frobeniusENormedAddCommMonoid {m n E : Type*} [Fintype m] [Fintype n]
    [NormedAddCommGroup E] : ENormedAddCommMonoid (Matrix m n E) :=
  @NormedAddCommGroup.toENormedAddCommMonoid (Matrix m n E) Matrix.frobeniusNormedAddCommGroup

namespace Norms.Frobenius
attribute [scoped instance] Matrix.frobeniusENormedAddCommMonoid
end Norms.Frobenius

end Matrix

open MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Matrix Matrix.Norms.Frobenius Distributions CompactlySupported

namespace MeasureTheory

/-! ### Matrix-valued vector measures and Frobenius variation -/

namespace VectorMeasure

section MatrixOps

variable {α : Type*} [MeasurableSpace α] {N n : ℕ}

private noncomputable def matrixEntryCLM (k : Fin N) (j : Fin n) :
    Matrix (Fin N) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A k j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun A ↦ by rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm A k j

private noncomputable def matrixTransposeCLM :
    Matrix (Fin N) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin N) ℝ :=
  LinearMap.mkContinuous
    { toFun := Matrix.transpose
      map_add' := Matrix.transpose_add
      map_smul' := Matrix.transpose_smul }
    1 fun A ↦ by rw [one_mul]; exact (Matrix.frobenius_norm_transpose A).le

/-- The `(k, j)` coordinate signed measure of a matrix-valued vector measure `μ`. -/
noncomputable def matrixEntry (μ : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ))
    (k : Fin N) (j : Fin n) : SignedMeasure α :=
  mapRangeL (matrixEntryCLM k j) μ

@[simp, grind =]
theorem matrixEntry_apply (μ : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ))
    (k : Fin N) (j : Fin n) (s : Set α) : μ.matrixEntry k j s = μ s k j := by rfl

@[simp]
theorem matrixEntry_zero (k : Fin N) (j : Fin n) :
    (0 : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ)).matrixEntry k j = 0 := by
  ext s; simp

@[simp]
theorem matrixEntry_add (μ ν : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ))
    (k : Fin N) (j : Fin n) :
    (μ + ν).matrixEntry k j = μ.matrixEntry k j + ν.matrixEntry k j := by
  ext s; simp

@[simp]
theorem matrixEntry_sub (μ ν : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ))
    (k : Fin N) (j : Fin n) :
    (μ - ν).matrixEntry k j = μ.matrixEntry k j - ν.matrixEntry k j := by
  ext s; simp

@[simp]
theorem matrixEntry_neg (μ : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ))
    (k : Fin N) (j : Fin n) : (-μ).matrixEntry k j = -μ.matrixEntry k j := by
  ext s; simp

@[simp]
theorem matrixEntry_smul (c : ℝ) (μ : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ))
    (k : Fin N) (j : Fin n) : (c • μ).matrixEntry k j = c • μ.matrixEntry k j := by
  ext s; simp

/-- Two matrix-valued vector measures are equal if all of their coordinate signed measures agree. -/
theorem ext_matrixEntry {μ ν : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ)}
    (h : ∀ k j, μ.matrixEntry k j = ν.matrixEntry k j) : μ = ν := by
  ext s _ k j
  exact congr_fun (congr_arg DFunLike.coe (h k j)) s

/-- The variation of each coordinate signed measure is bounded by the Frobenius variation of `μ`. -/
theorem variation_matrixEntry_le (μ : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ))
    (k : Fin N) (j : Fin n) : (μ.matrixEntry k j).variation ≤ μ.variation :=
  variation_le_of_forall_eNorm_le fun s _ ↦
    (eNorm_le_iff_norm_le.2 (Matrix.norm_apply_le_frobenius_norm (μ s) k j)).trans
      (eNorm_measure_le_variation μ s)

/-- Entrywise transpose of a matrix-valued vector measure. -/
noncomputable def matrixTranspose (μ : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ)) :
    VectorMeasure α (Matrix (Fin n) (Fin N) ℝ) :=
  mapRangeL matrixTransposeCLM μ

@[simp, grind =]
theorem matrixTranspose_apply (μ : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ)) (s : Set α) :
    μ.matrixTranspose s = (μ s)ᵀ := by rfl

@[simp]
theorem matrixEntry_matrixTranspose (μ : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ))
    (j : Fin n) (k : Fin N) : μ.matrixTranspose.matrixEntry j k = μ.matrixEntry k j := by
  ext s; simp

/-- Transposition preserves the Frobenius variation of a matrix-valued vector measure. -/
@[simp]
theorem variation_matrixTranspose (μ : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ)) :
    μ.matrixTranspose.variation = μ.variation := by
  refine le_antisymm ?_ ?_
  · refine variation_le_of_forall_eNorm_le fun s _ ↦ ?_
    rw [matrixTranspose_apply, eNorm_eq_nnNorm, Matrix.frobenius_nnNorm_transpose,
      ← eNorm_eq_nnNorm]
    exact eNorm_measure_le_variation μ s
  · refine variation_le_of_forall_eNorm_le fun s _ ↦ ?_
    have hnorm : ‖μ s‖ₑ = ‖μ.matrixTranspose s‖ₑ := by
      rw [matrixTranspose_apply, eNorm_eq_nnNorm, eNorm_eq_nnNorm,
        Matrix.frobenius_nnNorm_transpose]
    rw [hnorm]
    exact eNorm_measure_le_variation μ.matrixTranspose s

/-- The symmetric part `(1 / 2) • (μ + μᵀ)` of a square matrix-valued vector measure. -/
noncomputable def matrixSymmPart (μ : VectorMeasure α (Matrix (Fin n) (Fin n) ℝ)) :
    VectorMeasure α (Matrix (Fin n) (Fin n) ℝ) :=
  (1 / 2 : ℝ) • (μ + μ.matrixTranspose)

/-- Definitional unfolding of `VectorMeasure.matrixSymmPart`. -/
theorem matrixSymmPart_def (μ : VectorMeasure α (Matrix (Fin n) (Fin n) ℝ)) :
    μ.matrixSymmPart = (1 / 2 : ℝ) • (μ + μ.matrixTranspose) := by rfl

@[simp, grind =]
theorem matrixSymmPart_apply (μ : VectorMeasure α (Matrix (Fin n) (Fin n) ℝ)) (s : Set α) :
    μ.matrixSymmPart s = (1 / 2 : ℝ) • (μ s + (μ s)ᵀ) := by rfl

@[simp]
theorem matrixEntry_matrixSymmPart (μ : VectorMeasure α (Matrix (Fin n) (Fin n) ℝ))
    (j k : Fin n) :
    μ.matrixSymmPart.matrixEntry j k = (1 / 2 : ℝ) • (μ.matrixEntry j k + μ.matrixEntry k j) := by
  ext s; simp [mul_add]

/-- Every set value of `μ.matrixSymmPart` is a symmetric matrix. -/
theorem matrixSymmPart_isSymm (μ : VectorMeasure α (Matrix (Fin n) (Fin n) ℝ)) (s : Set α) :
    (μ.matrixSymmPart s).IsSymm := by
  change ((1 / 2 : ℝ) • (μ s + (μ s)ᵀ))ᵀ = (1 / 2 : ℝ) • (μ s + (μ s)ᵀ)
  rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]

/-- Taking the symmetric part does not increase the Frobenius variation. -/
theorem variation_matrixSymmPart_le (μ : VectorMeasure α (Matrix (Fin n) (Fin n) ℝ)) :
    μ.matrixSymmPart.variation ≤ μ.variation := by
  refine variation_le_of_forall_eNorm_le fun s _ ↦
    (eNorm_le_iff_norm_le.2 ?_).trans (eNorm_measure_le_variation μ s)
  calc ‖μ.matrixSymmPart s‖
      = (1 / 2 : ℝ) * ‖μ s + (μ s)ᵀ‖ := by
        rw [matrixSymmPart_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    _ ≤ (1 / 2 : ℝ) * (‖μ s‖ + ‖(μ s)ᵀ‖) := by gcongr; exact norm_add_le _ _
    _ = ‖μ s‖ := by rw [Matrix.frobenius_norm_transpose]; ring

/-- Negation preserves the Frobenius variation of a matrix-valued vector measure. -/
@[simp]
theorem variation_neg_matrix (μ : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ)) :
    (-μ).variation = μ.variation := by
  refine le_antisymm ?_ ?_
  · refine variation_le_of_forall_eNorm_le fun s _ ↦ ?_
    have hnorm : ‖(-μ) s‖ₑ = ‖μ s‖ₑ := by
      change ‖-(μ s)‖ₑ = ‖μ s‖ₑ
      rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, nnNorm_neg]
    rw [hnorm]
    exact eNorm_measure_le_variation μ s
  · refine variation_le_of_forall_eNorm_le fun s _ ↦ ?_
    have hnorm : ‖μ s‖ₑ = ‖(-μ) s‖ₑ := by
      change ‖μ s‖ₑ = ‖-(μ s)‖ₑ
      rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, nnNorm_neg]
    rw [hnorm]
    exact eNorm_measure_le_variation (-μ) s

/-- If the Frobenius variation of `μ₁ - μ₂` vanishes on `s`, then `μ₁` and `μ₂` have equal
Frobenius variation on `s`. -/
theorem variation_eq_of_variation_sub_eq_zero
    {μ₁ μ₂ : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ)} {s : Set α}
    (h : (μ₁ - μ₂).variation s = 0) :
    μ₁.variation s = μ₂.variation s := by
  have h1 : μ₁.variation s ≤ μ₂.variation s := by
    calc μ₁.variation s
        = (μ₂ + (μ₁ - μ₂)).variation s := by rw [add_sub_cancel]
      _ ≤ (μ₂.variation + (μ₁ - μ₂).variation) s := variation_add_le s
      _ = μ₂.variation s := by simp [h]
  have h2 : μ₂.variation s ≤ μ₁.variation s := by
    calc μ₂.variation s
        = (μ₁ + -(μ₁ - μ₂)).variation s := by rw [← sub_eq_add_neg, sub_sub_cancel]
      _ ≤ (μ₁.variation + (-(μ₁ - μ₂)).variation) s := variation_add_le s
      _ = μ₁.variation s := by rw [variation_neg_matrix]; simp [h]
  exact le_antisymm h1 h2

/-- If the Frobenius variation of `μ₂` vanishes on `s`, then adding `μ₂` leaves the Frobenius
variation of `μ₁` on `s` unchanged. -/
theorem variation_add_eq_of_variation_eq_zero
    {μ₁ μ₂ : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ)} {s : Set α}
    (h : μ₂.variation s = 0) :
    (μ₁ + μ₂).variation s = μ₁.variation s :=
  variation_eq_of_variation_sub_eq_zero (by rwa [add_sub_cancel_left])

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ x ∈ s, f x :=
      Finset.sum_nonneg fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    have hih := ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    nlinarith

private lemma frobenius_norm_le_sum_abs (A : Matrix (Fin N) (Fin n) ℝ) :
    ‖A‖ ≤ ∑ k : Fin N, ∑ j : Fin n, ‖A k j‖ := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, ?_⟩
  simp_rw [Real.rpow_two]
  calc ∑ k : Fin N, ∑ j : Fin n, ‖A k j‖ ^ 2
      ≤ ∑ k : Fin N, (∑ j : Fin n, ‖A k j‖) ^ 2 :=
        Finset.sum_le_sum fun k _ ↦
          sum_sq_le_sq_sum Finset.univ (fun j ↦ ‖A k j‖) fun _ _ ↦ norm_nonneg _
    _ ≤ (∑ k : Fin N, ∑ j : Fin n, ‖A k j‖) ^ 2 :=
        sum_sq_le_sq_sum Finset.univ (fun k ↦ ∑ j : Fin n, ‖A k j‖) fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Every real matrix-valued vector measure has finite Frobenius variation. -/
instance isFiniteMeasure_variation_matrix (μ : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ)) :
    IsFiniteMeasure μ.variation := by
  refine isFiniteMeasure_of_le (∑ k : Fin N, ∑ j : Fin n, (μ.matrixEntry k j).variation) ?_
  refine variation_le_of_forall_eNorm_le fun s _ ↦ ?_
  calc ‖μ s‖ₑ
      = ENNReal.ofReal ‖μ s‖ := (ofReal_norm (μ s)).symm
    _ ≤ ENNReal.ofReal (∑ k : Fin N, ∑ j : Fin n, ‖μ s k j‖) :=
        ENNReal.ofReal_le_ofReal (frobenius_norm_le_sum_abs (μ s))
    _ = ∑ k : Fin N, ∑ j : Fin n, ‖μ s k j‖ₑ := by
        rw [ENNReal.ofReal_sum_of_nonneg (f := fun k ↦ ∑ j : Fin n, ‖μ s k j‖)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ENNReal.ofReal_sum_of_nonneg (f := fun j ↦ ‖μ s k j‖) fun _ _ ↦ norm_nonneg _]
        simp_rw [ofReal_norm]
    _ ≤ ∑ k : Fin N, ∑ j : Fin n, (μ.matrixEntry k j).variation s :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦
          eNorm_measure_le_variation (μ.matrixEntry k j) s
    _ = (∑ k : Fin N, ∑ j : Fin n, (μ.matrixEntry k j).variation) s := by simp only [sum_apply]

end MatrixOps

section WithDensity

variable {α E : Type*} [MeasurableSpace α]

/-- The variation of a constant vector density `P` with respect to a finite measure `ν` is
`‖P‖ₑ • ν`. -/
theorem variation_withDensityᵥ_const [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ν : Measure α) [IsFiniteMeasure ν] (P : E) :
    (ν.withDensityᵥ (fun _ ↦ P)).variation = ‖P‖ₑ • ν := by
  rw [Measure.variation_withDensityᵥ (integrable_const P), withDensity_const]

/-- Extracting a matrix entry commutes with `Measure.withDensityᵥ` for integrable matrix
densities. -/
theorem matrixEntry_withDensityᵥ {N n : ℕ} {ν : Measure α}
    {H : α → Matrix (Fin N) (Fin n) ℝ} (hH : Integrable H ν) (k : Fin N) (j : Fin n) :
    (ν.withDensityᵥ H).matrixEntry k j = ν.withDensityᵥ (fun x ↦ H x k j) := by
  have hkj : Integrable (fun x ↦ H x k j) ν := (matrixEntryCLM k j).integrable_comp hH
  ext s hs
  change (ν.withDensityᵥ H) s k j = (ν.withDensityᵥ fun x ↦ H x k j) s
  rw [withDensityᵥ_apply hH hs, withDensityᵥ_apply hkj hs]
  exact ((matrixEntryCLM k j).integral_comp_comm hH.integrableOn).symm

/-- Integrating a density against a restricted measure `ν.restrict s` is the same as integrating
the indicator `s.indicator f` against `ν`. -/
theorem withDensityᵥ_restrict [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Measure α) (f : α → E) {s : Set α} (hs : MeasurableSet s) :
    (ν.restrict s).withDensityᵥ f = ν.withDensityᵥ (s.indicator f) := by
  by_cases hf : IntegrableOn f s ν
  · have hfi : Integrable (s.indicator f) ν := (MeasureTheory.integrable_indicator_iff hs).2 hf
    ext t ht
    rw [withDensityᵥ_apply hf ht, withDensityᵥ_apply hfi ht,
      MeasureTheory.setIntegral_indicator hs, Measure.restrict_restrict ht, Set.inter_comm]
  · have hfi : ¬ Integrable (s.indicator f) ν := by rwa [MeasureTheory.integrable_indicator_iff hs]
    simp only [Measure.withDensityᵥ, IntegrableOn] at hf ⊢
    rw [dite_eq_right hf, dite_eq_right hfi]

/-- Restricting `ν.withDensityᵥ f` to a measurable set `s` agrees with forming the density measure
with respect to `ν.restrict s` whenever `f` is `ν`-integrable. -/
theorem restrict_withDensityᵥ [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : Measure α} {f : α → E} (hf : Integrable f ν) {s : Set α} (hs : MeasurableSet s) :
    (ν.withDensityᵥ f).restrict s = (ν.restrict s).withDensityᵥ f := by
  ext t ht
  rw [VectorMeasure.restrict_apply _ hs ht, withDensityᵥ_apply hf (ht.inter hs),
    withDensityᵥ_apply hf.integrableOn ht, Measure.restrict_restrict ht]

end WithDensity

section Uniqueness

variable {n : ℕ}

private lemma eq_of_norm_sub_le_mul_pos {a b C : ℝ} (hC : 0 ≤ C)
    (h : ∀ ε > 0, ‖a - b‖ ≤ C * ε) : a = b := by
  refine sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm ?_ (norm_nonneg _)))
  by_contra hpos
  push Not at hpos
  have hle := h (‖a - b‖ / (2 * (C + 1))) (by positivity)
  have hstrict : C * (‖a - b‖ / (2 * (C + 1))) < ‖a - b‖ := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < 2 * (C + 1))]
    nlinarith
  linarith

private lemma integrable_testFunction_signed {m : ℕ∞}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (σ : SignedMeasure Ω) (φ : 𝓓^{m}(Ω, ℝ)) :
    σ.Integrable (fun x : Ω ↦ φ x) := by
  have h := φ.toCompactlySupportedContinuousMap.integrable (μ := σ.variation)
  have heq : (⇑φ.toCompactlySupportedContinuousMap : Ω → ℝ) = fun x : Ω ↦ φ x :=
    funext fun x ↦ TestFunction.toCompactlySupportedContinuousMap_apply φ x
  rwa [heq] at h

private lemma exists_continuous_extension_of_compactlySupported
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (f : C_c(Ω, ℝ)) :
    ∃ (g : EuclideanSpace ℝ (Fin n) → ℝ) (K : Set (EuclideanSpace ℝ (Fin n))),
      Continuous g ∧ IsCompact K ∧ tsupport g ⊆ K ∧ K ⊆ Ω ∧ ∀ x : Ω, g x = f x := by
  classical
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ if hx : x ∈ Ω then f ⟨x, hx⟩ else 0
  let K : Set (EuclideanSpace ℝ (Fin n)) := Subtype.val '' tsupport (f : Ω → ℝ)
  have hK : IsCompact K := f.hasCompactSupport.isCompact.image continuous_subtypeVal
  have hKΩ : K ⊆ Ω := by rintro _ ⟨x, -, rfl⟩; exact x.property
  have hg_eq : ∀ x : Ω, g x = f x := fun x ↦ by simp [g, x.property]
  have hg_zero : ∀ x ∉ K, g x = 0 := fun x hx ↦ by
    by_cases hxΩ : x ∈ Ω
    · simp only [g, hxΩ, ↓reduceDIte]
      exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hx ⟨⟨x, hxΩ⟩, hmem, rfl⟩
    · simp [g, hxΩ]
  have hg_supp : tsupport g ⊆ K :=
    closure_minimal (fun x hx ↦ by_contra fun hnot ↦ hx (hg_zero x hnot)) hK.isClosed
  have hg_cont : Continuous g := continuous_iff_continuousAt.2 fun x ↦ by
    by_cases hxΩ : x ∈ Ω
    · have hcontOn : ContinuousOn g Ω := by
        rw [continuousOn_iff_continuous_domRestrict]
        have heq : (Ω : Set (EuclideanSpace ℝ (Fin n))).domRestrict g = fun y : Ω ↦ f y :=
          funext hg_eq
        rw [heq]
        exact f.continuous
      exact hcontOn.continuousAt (Ω.isOpen.mem_nhds hxΩ)
    · have hev : g =ᶠ[nhds x] (0 : EuclideanSpace ℝ (Fin n) → ℝ) := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun hx ↦ hxΩ (hKΩ hx)] with y hy
        exact hg_zero y hy
      exact continuousAt_const.congr hev.symm
  exact ⟨g, K, hg_cont, hK, hg_supp, hKΩ, hg_eq⟩

/-- **Uniqueness of signed Borel measures tested against smooth test functions.** On an open
subset `Ω ⊆ ℝⁿ`, a signed Borel measure whose integral vanishes on every `φ ∈ 𝓓(Ω, ℝ)` is zero. -/
theorem eq_zero_of_forall_testFunction_integral_eq_zero
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (σ : SignedMeasure Ω)
    (h : ∀ φ : 𝓓(Ω, ℝ), ∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; σ] = 0) :
    σ = 0 := by
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  refine eq_zero_of_integral_eq_zero_on_compactlySupported σ fun f ↦ ?_
  obtain ⟨g, K, hg_cont, hK, hgK, hKΩ, hg_eq⟩ :=
    exists_continuous_extension_of_compactlySupported f
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_cthickening_subset_open Ω.isOpen hKΩ
  refine eq_of_norm_sub_le_mul_pos (C := ‖ContinuousLinearMap.mul ℝ ℝ‖ * σ.variation.real Set.univ)
    (mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg) fun ε hε ↦ ?_
  obtain ⟨φ, -, hdist⟩ := hg_cont.exists_testFunction_dist_le hK hgK hδ hthick hε
  have hsub : ∫ᵛ x : Ω, f x ∂[ContinuousLinearMap.mul ℝ ℝ; σ] =
      ∫ᵛ x : Ω, (f x - φ x) ∂[ContinuousLinearMap.mul ℝ ℝ; σ] := by
    have hdiff := integral_sub (B := ContinuousLinearMap.mul ℝ ℝ) (μ := σ)
      f.integrable (integrable_testFunction_signed σ φ)
    simp only [Pi.sub_apply] at hdiff
    rw [hdiff, h φ, sub_zero]
  dsimp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [sub_zero, hsub]
  refine (norm_integral_le_of_norm_le_const (C := ε)
    (Filter.Eventually.of_forall fun x ↦ ?_)).trans_eq (by ring)
  have hx := hdist x.val
  rw [hg_eq x, dist_comm, Real.dist_eq] at hx
  simpa [Real.norm_eq_abs] using hx

/-- Two signed Borel measures on an open subset `Ω ⊆ ℝⁿ` that agree on every smooth test function
`φ ∈ 𝓓(Ω, ℝ)` are equal. -/
theorem ext_of_forall_testFunction_integral_eq
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {σ₁ σ₂ : SignedMeasure Ω}
    (h : ∀ φ : 𝓓(Ω, ℝ),
      ∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; σ₁] =
        ∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; σ₂]) :
    σ₁ = σ₂ :=
  sub_eq_zero.1 <| eq_zero_of_forall_testFunction_integral_eq_zero (σ₁ - σ₂) fun φ ↦ by
    rw [integral_sub_vectorMeasure (integrable_testFunction_signed σ₁ φ)
      (integrable_testFunction_signed σ₂ φ), h φ, sub_self]

end Uniqueness

end VectorMeasure

/-! ### Shared `C¹` test-function approximation helpers -/

section Helpers

variable {n N : ℕ}

private noncomputable def testFunctionToC1 {Ω : Opens (EuclideanSpace ℝ (Fin n))} (φ : 𝓓(Ω, ℝ)) :
    𝓓^{1}(Ω, ℝ) :=
  ⟨φ, φ.contDiff.of_le (by simp), φ.hasCompactSupport, φ.tsupport_subset⟩

private lemma integrableOn_coord_mul_lineDeriv {m : ℕ∞}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
    (hu : IntegrableOn u Ω volume) (φ : 𝓓^{m}(Ω, ℝ)) (k : Fin N)
    (v : EuclideanSpace ℝ (Fin n)) (hm : 1 ≤ m := by simp) :
    IntegrableOn
      (fun x ↦ u x k * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x v) Ω volume := by
  have hm0 : (m : WithTop ℕ∞) ≠ 0 := by
    intro h0
    have hm' : m = 0 := WithTop.coe_eq_zero.1 h0
    subst hm'
    simp at hm
  have hline : ∀ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x v =
      fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x v :=
    fun x ↦ (φ.contDiff.differentiable hm0 x).lineDeriv_eq_fderiv
  simp_rw [hline]
  have hcont : Continuous (fun x ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x v) :=
    (φ.contDiff.continuous_fderiv hm0).clm_apply continuous_const
  have hcs : HasCompactSupport (fun x ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x v) :=
    (φ.hasCompactSupport.fderiv ℝ).comp_left
      (g := fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L v) (zero_apply v)
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hcs
  have huk : IntegrableOn (fun x ↦ u x k) Ω volume :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin N ↦ ℝ) k).integrable_comp hu
  refine Integrable.mono' (huk.norm.const_mul C)
    (huk.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)

private lemma norm_sub_integral_coord_mul_lineDeriv_le
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
    (hu : IntegrableOn u Ω volume) (ψ : 𝓓^{1}(Ω, ℝ)) (φ : 𝓓(Ω, ℝ))
    (k : Fin N) (j : Fin n) {ε : ℝ}
    (hDf : ∀ x, dist (fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x)
      (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x) ≤ ε) :
    ‖(∫ x in Ω, u x k *
        lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single j 1)) -
      (∫ x in Ω, u x k *
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single j 1))‖ ≤
      ε * ∫ x in Ω, ‖u x‖ := by
  set v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
  have hv : ‖v‖ = 1 := by simp [v]
  rw [← integral_sub (integrableOn_coord_mul_lineDeriv hu ψ k v)
    (integrableOn_coord_mul_lineDeriv hu φ k v)]
  calc ‖∫ x in Ω, (u x k * lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x v -
          u x k * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x v)‖
      ≤ ∫ x in Ω, ‖u x k * lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x v -
          u x k * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x v‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x in Ω, ε * ‖u x‖ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hu.norm.const_mul ε) (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [← mul_sub, norm_mul,
          (ψ.contDiff.differentiable one_ne_zero x).lineDeriv_eq_fderiv,
          (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, ← sub_apply]
        have hder : ‖(fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x -
            fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) v‖ ≤ ε := by
          calc ‖(fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x -
                  fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) v‖
              ≤ ‖fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x -
                  fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ * ‖v‖ :=
                ContinuousLinearMap.le_opNorm _ v
            _ = dist (fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x)
                  (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x) := by
                rw [hv, mul_one, dist_comm, dist_eq_norm]
            _ ≤ ε := hDf x
        rw [mul_comm ε]
        exact mul_le_mul (PiLp.norm_apply_le (u x) k) hder (norm_nonneg _) (norm_nonneg _)
    _ = ε * ∫ x in Ω, ‖u x‖ := integral_const_mul ε _

private lemma norm_sub_vectorMeasure_integral_testFunction_le
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (σ : SignedMeasure Ω)
    (ψ : 𝓓^{1}(Ω, ℝ)) (φ : 𝓓(Ω, ℝ)) {ε : ℝ}
    (hf : ∀ x, dist (φ x) (ψ x) ≤ ε) :
    ‖(∫ᵛ x : Ω, ψ x ∂[ContinuousLinearMap.mul ℝ ℝ; σ]) -
      (∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; σ])‖ ≤
      ε * ‖ContinuousLinearMap.mul ℝ ℝ‖ * σ.variation.real Set.univ := by
  rw [← VectorMeasure.integral_sub
    (VectorMeasure.integrable_testFunction_signed σ ψ)
    (VectorMeasure.integrable_testFunction_signed σ φ)]
  refine VectorMeasure.norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun x ↦ ?_)
  have hx := hf x.val
  rw [dist_comm, Real.dist_eq] at hx
  simpa [Real.norm_eq_abs] using hx

end Helpers

/-! ### Vector-valued functions of bounded variation (`BV(Ω; ℝᴺ)`) -/

section BVVec

variable {n N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {u v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
  {Du Du₁ Du₂ : VectorMeasure Ω (Matrix (Fin N) (Fin n) ℝ)}

/-- A matrix-valued vector measure `Du` is the distributional derivative of `u : ℝⁿ → ℝᴺ` on the
open set `Ω` if `u` is integrable on `Ω` and every coordinate satisfies integration by parts
against all `C¹` compactly supported test functions `φ ∈ 𝓓^{1}(Ω, ℝ)`. -/
def HasDistributionalDeriv (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (Du : VectorMeasure Ω (Matrix (Fin N) (Fin n) ℝ)) : Prop :=
  IntegrableOn u Ω volume ∧
    ∀ (φ : 𝓓^{1}(Ω, ℝ)) (k : Fin N) (j : Fin n),
      ∫ x in Ω, u x k *
          lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single j 1) =
        - ∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; Du.matrixEntry k j]

/-- Definitional unfolding of `MeasureTheory.HasDistributionalDeriv`. -/
theorem hasDistributionalDeriv_def :
    HasDistributionalDeriv Ω u Du ↔
      IntegrableOn u Ω volume ∧
        ∀ (φ : 𝓓^{1}(Ω, ℝ)) (k : Fin N) (j : Fin n),
          ∫ x in Ω, u x k *
              lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single j 1) =
            - ∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; Du.matrixEntry k j] :=
  Iff.rfl

/-- Testing `HasDistributionalDeriv` against `C¹` test functions `𝓓^{1}(Ω, ℝ)` is equivalent to
testing against smooth test functions `𝓓(Ω, ℝ)`. -/
theorem hasDistributionalDeriv_iff_testFunction :
    HasDistributionalDeriv Ω u Du ↔
      IntegrableOn u Ω volume ∧
        ∀ (φ : 𝓓(Ω, ℝ)) (k : Fin N) (j : Fin n),
          ∫ x in Ω, u x k *
              lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single j 1) =
            - ∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; Du.matrixEntry k j] := by
  refine ⟨fun ⟨hu, h⟩ ↦ ⟨hu, fun φ k j ↦ h (testFunctionToC1 φ) k j⟩, fun ⟨hu, h⟩ ↦ ⟨hu, ?_⟩⟩
  intro ψ k j
  obtain ⟨δ, hδ, hthick⟩ :=
    ψ.hasCompactSupport.exists_cthickening_subset_open Ω.isOpen ψ.tsupport_subset
  set C := (∫ x in Ω, ‖u x‖) +
    ‖ContinuousLinearMap.mul ℝ ℝ‖ * (Du.matrixEntry k j).variation.real Set.univ
  have hC : 0 ≤ C := add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
    (mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg)
  refine VectorMeasure.eq_of_norm_sub_le_mul_pos hC fun ε hε ↦ ?_
  obtain ⟨φ, -, happrox⟩ := ψ.contDiff.exists_testFunction_dist_le_and_dist_fderiv_le
    ψ.hasCompactSupport subset_rfl hδ hthick hε
  have h1 := norm_sub_integral_coord_mul_lineDeriv_le hu ψ φ k j fun x ↦ (happrox x).2
  have h2 := norm_sub_vectorMeasure_integral_testFunction_le (Du.matrixEntry k j) ψ φ
    fun x ↦ (happrox x).1
  have htri :
      (∫ x in Ω, u x k *
          lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single j 1)) -
        (- ∫ᵛ x : Ω, ψ x ∂[ContinuousLinearMap.mul ℝ ℝ; Du.matrixEntry k j]) =
      ((∫ x in Ω, u x k *
          lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single j 1)) -
        (∫ x in Ω, u x k *
          lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single j 1))) +
      ((∫ᵛ x : Ω, ψ x ∂[ContinuousLinearMap.mul ℝ ℝ; Du.matrixEntry k j]) -
        (∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; Du.matrixEntry k j])) := by
    rw [h φ k j]; ring
  rw [htri]
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ ε * (∫ x in Ω, ‖u x‖) +
        ε * ‖ContinuousLinearMap.mul ℝ ℝ‖ * (Du.matrixEntry k j).variation.real Set.univ :=
      add_le_add h1 h2
    _ = C * ε := by simp only [C]; ring

/-- The distributional derivative of `u` on `Ω` is unique. -/
theorem HasDistributionalDeriv.unique (h₁ : HasDistributionalDeriv Ω u Du₁)
    (h₂ : HasDistributionalDeriv Ω u Du₂) : Du₁ = Du₂ := by
  refine VectorMeasure.ext_matrixEntry fun k j ↦
    VectorMeasure.ext_of_forall_testFunction_integral_eq fun φ ↦ ?_
  have e₁ := (hasDistributionalDeriv_iff_testFunction.1 h₁).2 φ k j
  have e₂ := (hasDistributionalDeriv_iff_testFunction.1 h₂).2 φ k j
  linarith

/-- The zero function has distributional derivative `0`. -/
theorem HasDistributionalDeriv.zero (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    HasDistributionalDeriv Ω (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) 0 :=
  ⟨integrableOn_zero, fun _ _ _ ↦ by simp⟩

theorem HasDistributionalDeriv.add (h₁ : HasDistributionalDeriv Ω u Du₁)
    (h₂ : HasDistributionalDeriv Ω v Du₂) : HasDistributionalDeriv Ω (u + v) (Du₁ + Du₂) := by
  refine ⟨h₁.1.add h₂.1, fun φ k j ↦ ?_⟩
  have hlhs : ∫ x in Ω, (u + v) x k *
      lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single j 1) =
    (∫ x in Ω, u x k *
      lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single j 1)) +
    (∫ x in Ω, v x k *
      lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single j 1)) := by
    simp_rw [Pi.add_apply, WithLp.ofLp_add, Pi.add_apply, add_mul]
    exact integral_add (integrableOn_coord_mul_lineDeriv h₁.1 φ k _)
      (integrableOn_coord_mul_lineDeriv h₂.1 φ k _)
  rw [hlhs, h₁.2 φ k j, h₂.2 φ k j, VectorMeasure.matrixEntry_add,
    VectorMeasure.integral_add_vectorMeasure
      (VectorMeasure.integrable_testFunction_signed (Du₁.matrixEntry k j) φ)
      (VectorMeasure.integrable_testFunction_signed (Du₂.matrixEntry k j) φ)]
  ring

theorem HasDistributionalDeriv.neg (h : HasDistributionalDeriv Ω u Du) :
    HasDistributionalDeriv Ω (-u) (-Du) := by
  refine ⟨h.1.neg, fun φ k j ↦ ?_⟩
  have hlhs : ∫ x in Ω, (-u) x k *
      lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single j 1) =
    - ∫ x in Ω, u x k *
      lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single j 1) := by
    simp_rw [Pi.neg_apply, WithLp.ofLp_neg, Pi.neg_apply, neg_mul]
    exact integral_neg _
  rw [hlhs, h.2 φ k j, VectorMeasure.matrixEntry_neg, VectorMeasure.integral_neg_vectorMeasure]

theorem HasDistributionalDeriv.sub (h₁ : HasDistributionalDeriv Ω u Du₁)
    (h₂ : HasDistributionalDeriv Ω v Du₂) : HasDistributionalDeriv Ω (u - v) (Du₁ - Du₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h₁.add h₂.neg

theorem HasDistributionalDeriv.smul (c : ℝ) (h : HasDistributionalDeriv Ω u Du) :
    HasDistributionalDeriv Ω (c • u) (c • Du) := by
  refine ⟨h.1.smul c, fun φ k j ↦ ?_⟩
  have hlhs : ∫ x in Ω, (c • u) x k *
      lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single j 1) =
    c * ∫ x in Ω, u x k *
      lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single j 1) := by
    simp_rw [Pi.smul_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact integral_const_mul c _
  rw [hlhs, h.2 φ k j, VectorMeasure.matrixEntry_smul,
    VectorMeasure.integral_smul_vectorMeasure_mul, mul_neg]

theorem HasDistributionalDeriv.congr_ae (h : HasDistributionalDeriv Ω u Du)
    (huv : u =ᵐ[volume.restrict Ω] v) : HasDistributionalDeriv Ω v Du := by
  refine ⟨h.1.congr huv, fun φ k j ↦ ?_⟩
  rw [← h.2 φ k j]
  exact integral_congr_ae (huv.mono fun x hx ↦ by simp only [hx])

/-- `u : ℝⁿ → ℝᴺ` belongs to `BV(Ω; ℝᴺ)` if it admits a distributional derivative measure on `Ω`. -/
def MemBVVec (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) : Prop :=
  ∃ Du, HasDistributionalDeriv Ω u Du

theorem memBVVec_def : MemBVVec Ω u ↔ ∃ Du, HasDistributionalDeriv Ω u Du := Iff.rfl

/-- Canonical distributional derivative measure of `u` on `Ω` when `u ∈ BV(Ω; ℝᴺ)`, else `0`. -/
noncomputable def distributionalDeriv (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) :
    VectorMeasure Ω (Matrix (Fin N) (Fin n) ℝ) := by
  classical exact if h : MemBVVec Ω u then h.choose else 0

theorem HasDistributionalDeriv.memBVVec (h : HasDistributionalDeriv Ω u Du) : MemBVVec Ω u :=
  ⟨Du, h⟩

theorem MemBVVec.hasDistributionalDeriv (h : MemBVVec Ω u) :
    HasDistributionalDeriv Ω u (distributionalDeriv Ω u) := by
  classical simpa only [distributionalDeriv, dite_eq_left h] using h.choose_spec

theorem MemBVVec.integrableOn (h : MemBVVec Ω u) : IntegrableOn u Ω volume :=
  h.hasDistributionalDeriv.1

/-- If `Du` is a distributional derivative of `u` on `Ω`, then `distributionalDeriv Ω u = Du`. -/
theorem distributionalDeriv_eq (h : HasDistributionalDeriv Ω u Du) :
    distributionalDeriv Ω u = Du :=
  h.memBVVec.hasDistributionalDeriv.unique h

theorem distributionalDeriv_of_not_memBVVec (h : ¬ MemBVVec Ω u) :
    distributionalDeriv Ω u = 0 := by
  classical simp [distributionalDeriv, h]

theorem MemBVVec.zero (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    MemBVVec Ω (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) :=
  (HasDistributionalDeriv.zero Ω).memBVVec

theorem MemBVVec.add (hu : MemBVVec Ω u) (hv : MemBVVec Ω v) : MemBVVec Ω (u + v) :=
  (hu.hasDistributionalDeriv.add hv.hasDistributionalDeriv).memBVVec

theorem MemBVVec.neg (hu : MemBVVec Ω u) : MemBVVec Ω (-u) :=
  hu.hasDistributionalDeriv.neg.memBVVec

theorem MemBVVec.sub (hu : MemBVVec Ω u) (hv : MemBVVec Ω v) : MemBVVec Ω (u - v) :=
  (hu.hasDistributionalDeriv.sub hv.hasDistributionalDeriv).memBVVec

theorem MemBVVec.smul (c : ℝ) (hu : MemBVVec Ω u) : MemBVVec Ω (c • u) :=
  (hu.hasDistributionalDeriv.smul c).memBVVec

theorem MemBVVec.congr_ae (hu : MemBVVec Ω u) (huv : u =ᵐ[volume.restrict Ω] v) :
    MemBVVec Ω v :=
  (hu.hasDistributionalDeriv.congr_ae huv).memBVVec

@[simp]
theorem distributionalDeriv_zero (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    distributionalDeriv Ω (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) = 0 :=
  distributionalDeriv_eq (HasDistributionalDeriv.zero Ω)

theorem distributionalDeriv_add (hu : MemBVVec Ω u) (hv : MemBVVec Ω v) :
    distributionalDeriv Ω (u + v) = distributionalDeriv Ω u + distributionalDeriv Ω v :=
  distributionalDeriv_eq (hu.hasDistributionalDeriv.add hv.hasDistributionalDeriv)

theorem distributionalDeriv_neg (hu : MemBVVec Ω u) :
    distributionalDeriv Ω (-u) = -distributionalDeriv Ω u :=
  distributionalDeriv_eq hu.hasDistributionalDeriv.neg

theorem distributionalDeriv_sub (hu : MemBVVec Ω u) (hv : MemBVVec Ω v) :
    distributionalDeriv Ω (u - v) = distributionalDeriv Ω u - distributionalDeriv Ω v :=
  distributionalDeriv_eq (hu.hasDistributionalDeriv.sub hv.hasDistributionalDeriv)

theorem distributionalDeriv_smul (c : ℝ) (hu : MemBVVec Ω u) :
    distributionalDeriv Ω (c • u) = c • distributionalDeriv Ω u :=
  distributionalDeriv_eq (hu.hasDistributionalDeriv.smul c)

end BVVec

/-! ### Functions of bounded deformation (`BD(Ω)`) -/

section BD

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {u v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {Eu Eu₁ Eu₂ : VectorMeasure Ω (Matrix (Fin n) (Fin n) ℝ)}

/-- A symmetric matrix-valued vector measure `Eu` is the symmetric distributional derivative of
`u : ℝⁿ → ℝⁿ` on `Ω` if `u` is integrable on `Ω`, `Eu` takes symmetric matrix values, and every
entry satisfies symmetric integration by parts against all `φ ∈ 𝓓^{1}(Ω, ℝ)`. -/
def HasSymmDeriv (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Eu : VectorMeasure Ω (Matrix (Fin n) (Fin n) ℝ)) : Prop :=
  IntegrableOn u Ω volume ∧ (∀ s, (Eu s).IsSymm) ∧
    ∀ (φ : 𝓓^{1}(Ω, ℝ)) (j k : Fin n),
      (1 / 2 : ℝ) * ∫ x in Ω,
          (u x j * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single k 1) +
            u x k * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single j 1)) =
        - ∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; Eu.matrixEntry j k]

theorem hasSymmDeriv_def :
    HasSymmDeriv Ω u Eu ↔
      IntegrableOn u Ω volume ∧ (∀ s, (Eu s).IsSymm) ∧
        ∀ (φ : 𝓓^{1}(Ω, ℝ)) (j k : Fin n),
          (1 / 2 : ℝ) * ∫ x in Ω,
              (u x j * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x
                  (EuclideanSpace.single k 1) +
                u x k * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x
                  (EuclideanSpace.single j 1)) =
            - ∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; Eu.matrixEntry j k] :=
  Iff.rfl

/-- Testing `HasSymmDeriv` against `C¹` test functions `𝓓^{1}(Ω, ℝ)` is equivalent to testing
against smooth test functions `𝓓(Ω, ℝ)`. -/
theorem hasSymmDeriv_iff_testFunction :
    HasSymmDeriv Ω u Eu ↔
      IntegrableOn u Ω volume ∧ (∀ s, (Eu s).IsSymm) ∧
        ∀ (φ : 𝓓(Ω, ℝ)) (j k : Fin n),
          (1 / 2 : ℝ) * ∫ x in Ω,
              (u x j * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x
                  (EuclideanSpace.single k 1) +
                u x k * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x
                  (EuclideanSpace.single j 1)) =
            - ∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; Eu.matrixEntry j k] := by
  refine ⟨fun ⟨hu, hs, h⟩ ↦ ⟨hu, hs, fun φ j k ↦ h (testFunctionToC1 φ) j k⟩,
    fun ⟨hu, hs, h⟩ ↦ ⟨hu, hs, fun ψ j k ↦ ?_⟩⟩
  obtain ⟨δ, hδ, hthick⟩ :=
    ψ.hasCompactSupport.exists_cthickening_subset_open Ω.isOpen ψ.tsupport_subset
  set C := (∫ x in Ω, ‖u x‖) +
    ‖ContinuousLinearMap.mul ℝ ℝ‖ * (Eu.matrixEntry j k).variation.real Set.univ
  have hC : 0 ≤ C := add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
    (mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg)
  refine VectorMeasure.eq_of_norm_sub_le_mul_pos hC fun ε hε ↦ ?_
  obtain ⟨φ, -, happrox⟩ := ψ.contDiff.exists_testFunction_dist_le_and_dist_fderiv_le
    ψ.hasCompactSupport subset_rfl hδ hthick hε
  have hj := norm_sub_integral_coord_mul_lineDeriv_le hu ψ φ j k fun x ↦ (happrox x).2
  have hk := norm_sub_integral_coord_mul_lineDeriv_le hu ψ φ k j fun x ↦ (happrox x).2
  have hvm := norm_sub_vectorMeasure_integral_testFunction_le (Eu.matrixEntry j k) ψ φ
    fun x ↦ (happrox x).1
  have hψ_split := integral_add
    (integrableOn_coord_mul_lineDeriv hu ψ j (EuclideanSpace.single k 1))
    (integrableOn_coord_mul_lineDeriv hu ψ k (EuclideanSpace.single j 1))
  have hφ_split := integral_add
    (integrableOn_coord_mul_lineDeriv hu φ j (EuclideanSpace.single k 1))
    (integrableOn_coord_mul_lineDeriv hu φ k (EuclideanSpace.single j 1))
  set A₁ := (∫ x in Ω, u x j *
      lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single k 1)) -
    (∫ x in Ω, u x j *
      lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single k 1))
  set A₂ := (∫ x in Ω, u x k *
      lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single j 1)) -
    (∫ x in Ω, u x k *
      lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single j 1))
  set B := (∫ᵛ x : Ω, ψ x ∂[ContinuousLinearMap.mul ℝ ℝ; Eu.matrixEntry j k]) -
    (∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; Eu.matrixEntry j k])
  have hdecomp :
      ((1 / 2 : ℝ) * ∫ x in Ω,
          (u x j * lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single k 1) +
            u x k * lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x
              (EuclideanSpace.single j 1))) -
        (- ∫ᵛ x : Ω, ψ x ∂[ContinuousLinearMap.mul ℝ ℝ; Eu.matrixEntry j k]) =
      (1 / 2 : ℝ) * (A₁ + A₂) + B := by
    have hφ_eq := h φ j k
    rw [hφ_split] at hφ_eq
    rw [hψ_split]; simp only [A₁, A₂, B]; linarith
  rw [hdecomp]
  calc ‖(1 / 2 : ℝ) * (A₁ + A₂) + B‖
      ≤ ‖(1 / 2 : ℝ) * (A₁ + A₂)‖ + ‖B‖ := norm_add_le _ _
    _ = (1 / 2 : ℝ) * ‖A₁ + A₂‖ + ‖B‖ := by
        rw [norm_mul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    _ ≤ (1 / 2 : ℝ) * (‖A₁‖ + ‖A₂‖) + ‖B‖ := by gcongr; exact norm_add_le _ _
    _ ≤ (1 / 2 : ℝ) * (ε * (∫ x in Ω, ‖u x‖) + ε * (∫ x in Ω, ‖u x‖)) +
        ε * ‖ContinuousLinearMap.mul ℝ ℝ‖ * (Eu.matrixEntry j k).variation.real Set.univ := by
        gcongr
    _ = C * ε := by simp only [C]; ring

/-- To prove `HasSymmDeriv Ω u Eu`, it suffices to check integrability of `u` and the symmetric
integration-by-parts identity against `𝓓(Ω, ℝ)`; symmetry of `Eu` follows automatically by
uniqueness of signed measures on `𝓓(Ω, ℝ)`. -/
theorem hasSymmDeriv_of_forall_testFunction
    (hu : IntegrableOn u Ω volume)
    (h : ∀ (φ : 𝓓(Ω, ℝ)) (j k : Fin n),
      (1 / 2 : ℝ) * ∫ x in Ω,
          (u x j * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single k 1) +
            u x k * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single j 1)) =
        -∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; Eu.matrixEntry j k]) :
    HasSymmDeriv Ω u Eu := by
  refine hasSymmDeriv_iff_testFunction.2 ⟨hu, fun s ↦ ?_, h⟩
  have hentry : ∀ j k : Fin n, Eu.matrixEntry k j = Eu.matrixEntry j k := fun j k ↦
    VectorMeasure.ext_of_forall_testFunction_integral_eq fun φ ↦ by
      have hkj := h φ k j; have hjk := h φ j k
      have hcomm :
          ∫ x in Ω, (u x k * lineDeriv ℝ (⇑φ) x (EuclideanSpace.single j 1) +
              u x j * lineDeriv ℝ (⇑φ) x (EuclideanSpace.single k 1)) =
          ∫ x in Ω, (u x j * lineDeriv ℝ (⇑φ) x (EuclideanSpace.single k 1) +
              u x k * lineDeriv ℝ (⇑φ) x (EuclideanSpace.single j 1)) := by
        congr 1 with x; ring
      linarith
  ext j k
  rw [Matrix.transpose_apply, ← VectorMeasure.matrixEntry_apply,
    ← VectorMeasure.matrixEntry_apply, hentry j k]

/-- The symmetric distributional derivative of `u` on `Ω` is unique. -/
theorem HasSymmDeriv.unique (h₁ : HasSymmDeriv Ω u Eu₁) (h₂ : HasSymmDeriv Ω u Eu₂) :
    Eu₁ = Eu₂ := by
  refine VectorMeasure.ext_matrixEntry fun j k ↦
    VectorMeasure.ext_of_forall_testFunction_integral_eq fun φ ↦ ?_
  have e₁ := (hasSymmDeriv_iff_testFunction.1 h₁).2.2 φ j k
  have e₂ := (hasSymmDeriv_iff_testFunction.1 h₂).2.2 φ j k
  linarith

theorem HasSymmDeriv.zero (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    HasSymmDeriv Ω (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 0 :=
  ⟨integrableOn_zero, fun _ ↦ Matrix.isSymm_zero, fun _ _ _ ↦ by simp⟩

theorem HasSymmDeriv.add (h₁ : HasSymmDeriv Ω u Eu₁) (h₂ : HasSymmDeriv Ω v Eu₂) :
    HasSymmDeriv Ω (u + v) (Eu₁ + Eu₂) := by
  refine ⟨h₁.1.add h₂.1, fun s ↦ (h₁.2.1 s).add (h₂.2.1 s), fun φ j k ↦ ?_⟩
  have hsum := integral_add
    ((integrableOn_coord_mul_lineDeriv h₁.1 φ j (EuclideanSpace.single k 1)).add
      (integrableOn_coord_mul_lineDeriv h₁.1 φ k (EuclideanSpace.single j 1)))
    ((integrableOn_coord_mul_lineDeriv h₂.1 φ j (EuclideanSpace.single k 1)).add
      (integrableOn_coord_mul_lineDeriv h₂.1 φ k (EuclideanSpace.single j 1)))
  simp only [Pi.add_apply] at hsum
  have hlhs : ∫ x in Ω, ((u + v) x j *
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single k 1) +
      (u + v) x k *
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single j 1)) = _ :=
    (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      simp only [Pi.add_apply, WithLp.ofLp_add]; ring)).trans hsum
  rw [hlhs, mul_add, h₁.2.2 φ j k, h₂.2.2 φ j k, VectorMeasure.matrixEntry_add,
    VectorMeasure.integral_add_vectorMeasure
      (VectorMeasure.integrable_testFunction_signed (Eu₁.matrixEntry j k) φ)
      (VectorMeasure.integrable_testFunction_signed (Eu₂.matrixEntry j k) φ)]
  ring

theorem HasSymmDeriv.neg (h : HasSymmDeriv Ω u Eu) : HasSymmDeriv Ω (-u) (-Eu) := by
  refine ⟨h.1.neg, fun s ↦ (h.2.1 s).neg, fun φ j k ↦ ?_⟩
  have hlhs : ∫ x in Ω, ((-u) x j *
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single k 1) +
      (-u) x k *
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single j 1)) =
      - ∫ x in Ω, (u x j *
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single k 1) +
      u x k * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single j 1)) := by
    rw [← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      simp only [Pi.neg_apply, WithLp.ofLp_neg]; ring)
  rw [hlhs, mul_neg, h.2.2 φ j k, VectorMeasure.matrixEntry_neg,
    VectorMeasure.integral_neg_vectorMeasure]

theorem HasSymmDeriv.sub (h₁ : HasSymmDeriv Ω u Eu₁) (h₂ : HasSymmDeriv Ω v Eu₂) :
    HasSymmDeriv Ω (u - v) (Eu₁ - Eu₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h₁.add h₂.neg

theorem HasSymmDeriv.smul (c : ℝ) (h : HasSymmDeriv Ω u Eu) :
    HasSymmDeriv Ω (c • u) (c • Eu) := by
  refine ⟨h.1.smul c, fun s ↦ (h.2.1 s).smul c, fun φ j k ↦ ?_⟩
  have hlhs : ∫ x in Ω, ((c • u) x j *
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single k 1) +
      (c • u) x k *
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single j 1)) =
      c * ∫ x in Ω, (u x j *
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single k 1) +
      u x k * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single j 1)) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      simp only [Pi.smul_apply, WithLp.ofLp_smul, smul_eq_mul]; ring)
  rw [hlhs, mul_left_comm, h.2.2 φ j k, VectorMeasure.matrixEntry_smul,
    VectorMeasure.integral_smul_vectorMeasure_mul, mul_neg]

theorem HasSymmDeriv.congr_ae (h : HasSymmDeriv Ω u Eu) (huv : u =ᵐ[volume.restrict Ω] v) :
    HasSymmDeriv Ω v Eu := by
  refine ⟨h.1.congr huv, h.2.1, fun φ j k ↦ ?_⟩
  rw [← h.2.2 φ j k]; congr 1
  exact integral_congr_ae (huv.mono fun x hx ↦ by simp only [hx])

/-- `u : ℝⁿ → ℝⁿ` belongs to `BD(Ω)` if it admits a symmetric distributional derivative on `Ω`. -/
def MemBD (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ Eu, HasSymmDeriv Ω u Eu

theorem memBD_def : MemBD Ω u ↔ ∃ Eu, HasSymmDeriv Ω u Eu := Iff.rfl

/-- Canonical symmetric distributional derivative of `u` on `Ω` when `u ∈ BD(Ω)`, else `0`. -/
noncomputable def symmDeriv (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    VectorMeasure Ω (Matrix (Fin n) (Fin n) ℝ) := by
  classical exact if h : MemBD Ω u then h.choose else 0

theorem HasSymmDeriv.memBD (h : HasSymmDeriv Ω u Eu) : MemBD Ω u := ⟨Eu, h⟩

theorem MemBD.hasSymmDeriv (h : MemBD Ω u) : HasSymmDeriv Ω u (symmDeriv Ω u) := by
  classical simpa only [symmDeriv, dite_eq_left h] using h.choose_spec

theorem MemBD.integrableOn (h : MemBD Ω u) : IntegrableOn u Ω volume := h.hasSymmDeriv.1

/-- If `Eu` is a symmetric distributional derivative of `u` on `Ω`, then `symmDeriv Ω u = Eu`. -/
theorem symmDeriv_eq (h : HasSymmDeriv Ω u Eu) : symmDeriv Ω u = Eu :=
  h.memBD.hasSymmDeriv.unique h

theorem symmDeriv_of_not_memBD (h : ¬ MemBD Ω u) : symmDeriv Ω u = 0 := by
  classical simp [symmDeriv, h]

/-- Every set value of `symmDeriv Ω u` is a symmetric matrix. -/
theorem symmDeriv_isSymm (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (s : Set Ω) :
    (symmDeriv Ω u s).IsSymm := by
  by_cases h : MemBD Ω u
  · exact h.hasSymmDeriv.2.1 s
  · rw [symmDeriv_of_not_memBD h]; exact Matrix.isSymm_zero

theorem MemBD.zero (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    MemBD Ω (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
  (HasSymmDeriv.zero Ω).memBD

theorem MemBD.add (hu : MemBD Ω u) (hv : MemBD Ω v) : MemBD Ω (u + v) :=
  (hu.hasSymmDeriv.add hv.hasSymmDeriv).memBD

theorem MemBD.neg (hu : MemBD Ω u) : MemBD Ω (-u) := hu.hasSymmDeriv.neg.memBD

theorem MemBD.sub (hu : MemBD Ω u) (hv : MemBD Ω v) : MemBD Ω (u - v) :=
  (hu.hasSymmDeriv.sub hv.hasSymmDeriv).memBD

theorem MemBD.smul (c : ℝ) (hu : MemBD Ω u) : MemBD Ω (c • u) :=
  (hu.hasSymmDeriv.smul c).memBD

theorem MemBD.congr_ae (hu : MemBD Ω u) (huv : u =ᵐ[volume.restrict Ω] v) : MemBD Ω v :=
  (hu.hasSymmDeriv.congr_ae huv).memBD

@[simp]
theorem symmDeriv_zero (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    symmDeriv Ω (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = 0 :=
  symmDeriv_eq (HasSymmDeriv.zero Ω)

theorem symmDeriv_add (hu : MemBD Ω u) (hv : MemBD Ω v) :
    symmDeriv Ω (u + v) = symmDeriv Ω u + symmDeriv Ω v :=
  symmDeriv_eq (hu.hasSymmDeriv.add hv.hasSymmDeriv)

theorem symmDeriv_neg (hu : MemBD Ω u) : symmDeriv Ω (-u) = -symmDeriv Ω u :=
  symmDeriv_eq hu.hasSymmDeriv.neg

theorem symmDeriv_sub (hu : MemBD Ω u) (hv : MemBD Ω v) :
    symmDeriv Ω (u - v) = symmDeriv Ω u - symmDeriv Ω v :=
  symmDeriv_eq (hu.hasSymmDeriv.sub hv.hasSymmDeriv)

theorem symmDeriv_smul (c : ℝ) (hu : MemBD Ω u) : symmDeriv Ω (c • u) = c • symmDeriv Ω u :=
  symmDeriv_eq (hu.hasSymmDeriv.smul c)

/-- The `BD(Ω)` norm `‖u‖_{BD(Ω)} = ‖u‖_{L¹(Ω)} + |Eu|(Ω)`. -/
noncomputable def bdNorm (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∫ x in Ω, ‖u x‖) + ((symmDeriv Ω u).variation Set.univ).toReal

theorem bdNorm_def :
    bdNorm Ω u = (∫ x in Ω, ‖u x‖) + ((symmDeriv Ω u).variation Set.univ).toReal := by rfl

@[simp]
theorem bdNorm_zero (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    bdNorm Ω (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = 0 := by simp [bdNorm]

theorem bdNorm_nonneg (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : 0 ≤ bdNorm Ω u :=
  add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) ENNReal.toReal_nonneg

theorem bdNorm_ge_variation (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    ((symmDeriv Ω u).variation Set.univ).toReal ≤ bdNorm Ω u :=
  le_add_of_nonneg_left (integral_nonneg fun _ ↦ norm_nonneg _)

/-- Subadditivity of `bdNorm` on `BD(Ω)`. -/
theorem bdNorm_add_le (hu : MemBD Ω u) (hv : MemBD Ω v) :
    bdNorm Ω (u + v) ≤ bdNorm Ω u + bdNorm Ω v := by
  have hint : (∫ x in Ω, ‖(u + v) x‖) ≤ (∫ x in Ω, ‖u x‖) + (∫ x in Ω, ‖v x‖) :=
    (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hu.integrableOn.norm.add hv.integrableOn.norm)
      (Filter.Eventually.of_forall fun x ↦ norm_add_le (u x) (v x))).trans_eq
      (integral_add hu.integrableOn.norm hv.integrableOn.norm)
  have hvar : ((symmDeriv Ω (u + v)).variation Set.univ).toReal ≤
      ((symmDeriv Ω u).variation Set.univ).toReal +
        ((symmDeriv Ω v).variation Set.univ).toReal := by
    rw [symmDeriv_add hu hv, ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      (VectorMeasure.variation_add_le Set.univ)
  rw [bdNorm_def, bdNorm_def, bdNorm_def]; linarith

/-- Absolute homogeneity of `bdNorm` under real scalar multiplication. -/
theorem bdNorm_smul (c : ℝ) (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    bdNorm Ω (c • u) = |c| * bdNorm Ω u := by
  have hint : (∫ x in Ω, ‖(c • u) x‖) = |c| * ∫ x in Ω, ‖u x‖ := by
    simp_rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]; exact integral_const_mul |c| _
  have hvar : ((symmDeriv Ω (c • u)).variation Set.univ).toReal =
      |c| * ((symmDeriv Ω u).variation Set.univ).toReal := by
    by_cases hu : MemBD Ω u
    · have hsmul : (c • symmDeriv Ω u).variation = ‖c‖₊ • (symmDeriv Ω u).variation :=
        VectorMeasure.variation_smul
      rw [symmDeriv_smul c hu, hsmul, smul_apply, ENNReal.smul_def, smul_eq_mul,
        ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnNorm, Real.norm_eq_abs]
    · rcases eq_or_ne c 0 with rfl | hc
      · simp
      · have hcu : ¬ MemBD Ω (c • u) := fun h ↦ hu <| by
          have := h.smul c⁻¹; rwa [inv_smul_smul₀ hc] at this
        rw [symmDeriv_of_not_memBD hcu, symmDeriv_of_not_memBD hu]; simp
  rw [bdNorm_def, bdNorm_def, hint, hvar, mul_add]

theorem bdNorm_neg (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    bdNorm Ω (-u) = bdNorm Ω u := by
  simpa using bdNorm_smul (Ω := Ω) (-1) u

theorem bdNorm_sub_comm (u v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    bdNorm Ω (u - v) = bdNorm Ω (v - u) := by
  rw [← neg_sub v u, bdNorm_neg]

/-! ### Inclusion `BV(Ω; ℝⁿ) ⊆ BD(Ω)` -/

/-- If `u : ℝⁿ → ℝⁿ` has distributional derivative `Du` on `Ω`, then its symmetric distributional
derivative is `Du.matrixSymmPart`. -/
theorem HasDistributionalDeriv.hasSymmDeriv
    {Du : VectorMeasure Ω (Matrix (Fin n) (Fin n) ℝ)}
    (h : HasDistributionalDeriv Ω u Du) : HasSymmDeriv Ω u Du.matrixSymmPart := by
  refine ⟨h.1, Du.matrixSymmPart_isSymm, fun φ j k ↦ ?_⟩
  rw [integral_add (integrableOn_coord_mul_lineDeriv h.1 φ j _)
      (integrableOn_coord_mul_lineDeriv h.1 φ k _),
    h.2 φ j k, h.2 φ k j, VectorMeasure.matrixEntry_matrixSymmPart,
    VectorMeasure.integral_smul_vectorMeasure_mul,
    VectorMeasure.integral_add_vectorMeasure
      (VectorMeasure.integrable_testFunction_signed (Du.matrixEntry j k) φ)
      (VectorMeasure.integrable_testFunction_signed (Du.matrixEntry k j) φ)]
  ring

/-- Every vector field in `BV(Ω; ℝⁿ)` belongs to `BD(Ω)`. -/
theorem MemBVVec.memBD (h : MemBVVec Ω u) : MemBD Ω u :=
  h.hasDistributionalDeriv.hasSymmDeriv.memBD

/-- For `u ∈ BV(Ω; ℝⁿ)`, `symmDeriv Ω u` equals the symmetric part of `distributionalDeriv Ω u`. -/
theorem symmDeriv_eq_matrixSymmPart_distributionalDeriv (h : MemBVVec Ω u) :
    symmDeriv Ω u = (distributionalDeriv Ω u).matrixSymmPart :=
  symmDeriv_eq h.hasDistributionalDeriv.hasSymmDeriv

/-- For `u ∈ BV(Ω; ℝⁿ)`, the Frobenius variation of `Eu` is bounded above by the Frobenius
variation of `Du`. -/
theorem symmDeriv_variation_le_distributionalDeriv_variation (h : MemBVVec Ω u) :
    (symmDeriv Ω u).variation ≤ (distributionalDeriv Ω u).variation := by
  rw [symmDeriv_eq_matrixSymmPart_distributionalDeriv h]
  exact VectorMeasure.variation_matrixSymmPart_le (distributionalDeriv Ω u)

end BD

/-! ### Non-vacuity and separation witnesses on `ℝ²` -/

section Witnesses

/-- Positive witness for `MemBVVec` on `EuclideanSpace ℝ (Fin 2)`: the nonzero constant field `e₀`
on the open unit ball belongs to `BV(B(0, 1); ℝ²)` with zero distributional derivative. -/
theorem exists_memBVVec_finTwo :
    ∃ (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
      (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)), u ≠ 0 ∧ MemBVVec Ω u := by
  let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let c : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  refine ⟨Ω, fun _ ↦ c, fun h0 ↦ (by simp [c] : c ≠ 0) (congr_fun h0 0),
    ⟨0, hasDistributionalDeriv_iff_testFunction.2 ⟨?_, fun φ k j ↦ ?_⟩⟩⟩
  · exact integrableOn_const (by
      change volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ≠ ∞
      exact measure_ball_lt_top.ne)
  · simp only [VectorMeasure.matrixEntry_zero, VectorMeasure.integral_zero_vectorMeasure, neg_zero]
    rw [integral_const_mul]
    have hset :
        ∫ x in Ω, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single j 1) =
          ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single j 1) := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      have h0 : (φ : EuclideanSpace ℝ (Fin 2) → ℝ) =ᶠ[nhds x] fun _ ↦ 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds
          fun hmem ↦ hx (φ.tsupport_subset hmem)] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      exact (((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq h0).hasLineDerivAt _).lineDeriv
    rw [hset, TestFunction.integral_lineDeriv_eq_zero φ le_top (EuclideanSpace.single j 1),
      mul_zero]

/-- Positive witness for `MemBD` on `EuclideanSpace ℝ (Fin 2)`: there is a nonzero field in `BD`
(inherited from `BV ⊆ BD`). -/
theorem exists_memBD_finTwo :
    ∃ (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
      (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)), u ≠ 0 ∧ MemBD Ω u :=
  let ⟨Ω, u, hu, hbv⟩ := exists_memBVVec_finTwo
  ⟨Ω, u, hu, hbv.memBD⟩

/-- Negative witness for `MemBD` on `EuclideanSpace ℝ (Fin 2)`: the constant unit vector field on
`Ω = ⊤` is not integrable on `ℝ²`, hence does not belong to `BD(ℝ²)`. -/
theorem exists_not_memBD_finTwo :
    ∃ u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ¬ MemBD (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) u := by
  let c : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  refine ⟨fun _ ↦ c, fun h ↦ ?_⟩
  have hint : IntegrableOn (fun _ ↦ c) (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) volume :=
    h.integrableOn
  rw [integrableOn_univ, integrable_const_iff] at hint
  rcases hint with hc | hvol
  · exact (by simp [c] : c ≠ 0) hc
  · exact hvol.measure_univ_lt_top.ne (by simp)

/-- Negative witness for `MemBVVec` on `EuclideanSpace ℝ (Fin 2)`: there is a field not in
`BV(ℝ²; ℝ²)`. -/
theorem exists_not_memBVVec_finTwo :
    ∃ u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ¬ MemBVVec (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) u :=
  let ⟨u, hu⟩ := exists_not_memBD_finTwo
  ⟨u, fun h ↦ hu h.memBD⟩

end Witnesses

end MeasureTheory
