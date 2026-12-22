/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BoundedDeformation.StrainMeasure
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace
import TauCeti.MeasureTheory.VectorMeasure.Uniqueness
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Structural Operations on Functions of Bounded Deformation

This module develops cutoff and affine operations on symmetric distributional derivatives
(`MeasureTheory.HasSymmDeriv`) and functions of bounded deformation (`MeasureTheory.MemBD`):

1. **Symmetric tensor product (`MeasureTheory.symmTensor`)**: `(a ⊙ b)_{jk} = (a_j b_k + a_k b_j)/2`
   with Frobenius norm bound `‖a ⊙ b‖ ≤ ‖a‖ * ‖b‖`.
2. **Smooth cutoff product rule and extension by zero**: scalar multiplication of matrix-valued
   vector measures (`MeasureTheory.VectorMeasure.mulScalar`),
   `MeasureTheory.HasSymmDeriv.smul_testFunction`, `MeasureTheory.HasSymmDeriv.extendByZero`,
   and `MeasureTheory.HasSymmDeriv.smul_testFunction_extend`.
3. **Affine change of variables**: `MeasureTheory.affineHomeo` (`z ↦ x₀ + r • z`, `r > 0`),
   `MeasureTheory.HasSymmDeriv.comp_affine`, and `MeasureTheory.variation_smul_map_affine`.

## Main declarations

* `MeasureTheory.symmTensor`, `MeasureTheory.norm_symmTensor_le`
* `MeasureTheory.VectorMeasure.matrixEntryCLM`, `MeasureTheory.VectorMeasure.singleMatrixCLM`,
  `MeasureTheory.VectorMeasure.mulScalar`, `MeasureTheory.VectorMeasure.withDensityᵥ_mulScalar`,
  `MeasureTheory.VectorMeasure.variation_mulScalar_eq_of_eq_one`
* `MeasureTheory.lineDeriv_testFunction_comp_eq`, `MeasureTheory.integrable_testFunction_signed`,
  `MeasureTheory.integrableOn_coord_mul_lineDeriv`
* `MeasureTheory.HasSymmDeriv.smul_testFunction`, `MeasureTheory.HasSymmDeriv.extendByZero`,
  `MeasureTheory.HasSymmDeriv.smul_testFunction_extend`
* `MeasureTheory.affineHomeo`, `MeasureTheory.HasSymmDeriv.comp_affine`,
  `MeasureTheory.variation_smul_map_affine`

## References

* Panu Lahti, Quoc-Hung Nguyen, *Functions of bounded variation are not dense in the Strong BD
  Norm*, arXiv:2610.21343 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Matrix Matrix.Norms.Frobenius Distributions CompactlySupported

namespace MeasureTheory

/-! ### 1. Symmetric tensor product of Euclidean vectors -/

section SymmTensor

variable {n : ℕ}

/-- Symmetric tensor product `a ⊙ b` of two vectors `a, b ∈ ℝⁿ`, with `(j, k)`-entry
`(1 / 2) * (a j * b k + a k * b j)`. -/
noncomputable def symmTensor (a b : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k ↦ (1 / 2 : ℝ) * (a j * b k + a k * b j)

theorem symmTensor_def (a b : EuclideanSpace ℝ (Fin n)) :
    symmTensor a b = Matrix.of fun j k ↦ (1 / 2 : ℝ) * (a j * b k + a k * b j) := by rfl

@[simp, grind =]
theorem symmTensor_apply (a b : EuclideanSpace ℝ (Fin n)) (j k : Fin n) :
    symmTensor a b j k = (1 / 2 : ℝ) * (a j * b k + a k * b j) := by rfl

@[simp]
theorem symmTensor_isSymm (a b : EuclideanSpace ℝ (Fin n)) : (symmTensor a b).IsSymm := by
  ext j k; simp [Matrix.transpose_apply, add_comm]

/-- The symmetric tensor product is commutative. -/
theorem symmTensor_comm (a b : EuclideanSpace ℝ (Fin n)) :
    symmTensor a b = symmTensor b a := by
  ext j k; simp only [symmTensor_apply]; ring

@[simp]
theorem symmTensor_zero_left (b : EuclideanSpace ℝ (Fin n)) : symmTensor 0 b = 0 := by
  ext j k; simp

@[simp]
theorem symmTensor_zero_right (a : EuclideanSpace ℝ (Fin n)) : symmTensor a 0 = 0 := by
  ext j k; simp

/-- The Frobenius norm of `symmTensor a b` is at most `‖a‖ * ‖b‖`. -/
theorem norm_symmTensor_le (a b : EuclideanSpace ℝ (Fin n)) :
    ‖symmTensor a b‖ ≤ ‖a‖ * ‖b‖ := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j k ↦ a j * b k
  have hsymm : symmTensor a b = (1 / 2 : ℝ) • (M + Mᵀ) := by
    ext j k; simp [M, mul_add]
  have hM : ‖M‖ = ‖a‖ * ‖b‖ := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    have hsq : ∑ j : Fin n, ∑ k : Fin n, ‖M j k‖ ^ (2 : ℝ) = (‖a‖ * ‖b‖) ^ 2 := by
      simp_rw [Real.rpow_two, M, Matrix.of_apply, norm_mul]
      calc ∑ j : Fin n, ∑ k : Fin n, (‖a j‖ * ‖b k‖) ^ 2
          = ∑ j : Fin n, ∑ k : Fin n, ‖a j‖ ^ 2 * ‖b k‖ ^ 2 :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (∑ j : Fin n, ‖a j‖ ^ 2) * (∑ k : Fin n, ‖b k‖ ^ 2) := by rw [Finset.sum_mul_sum]
        _ = (‖a‖ * ‖b‖) ^ 2 := by
            rw [mul_pow, ← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq]
    rw [hsq, Real.sqrt_sq (mul_nonneg (norm_nonneg a) (norm_nonneg b))]
  calc ‖symmTensor a b‖
      = (1 / 2 : ℝ) * ‖M + Mᵀ‖ := by
        rw [hsymm, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    _ ≤ (1 / 2 : ℝ) * (‖M‖ + ‖Mᵀ‖) := by gcongr; exact norm_add_le M Mᵀ
    _ = ‖a‖ * ‖b‖ := by rw [Matrix.frobenius_norm_transpose, hM]; ring

private lemma continuous_symmTensor :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      symmTensor p.1 p.2) := by
  refine continuous_matrix fun j k ↦ ?_
  simp only [symmTensor_apply]
  exact continuous_const.mul
    ((((PiLp.continuous_apply 2 _ j).comp continuous_fst).mul
        ((PiLp.continuous_apply 2 _ k).comp continuous_snd)).add
      (((PiLp.continuous_apply 2 _ k).comp continuous_fst).mul
        ((PiLp.continuous_apply 2 _ j).comp continuous_snd)))

end SymmTensor

/-! ### 2. Scalar multiplication of matrix-valued vector measures -/

namespace VectorMeasure

section MatrixMulScalar

variable {α : Type*} [MeasurableSpace α] {N n : ℕ}

/-- Continuous linear map extracting the `(k, j)` entry of a Frobenius-normed matrix. -/
noncomputable def matrixEntryCLM (k : Fin N) (j : Fin n) :
    Matrix (Fin N) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A k j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun A ↦ by rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm A k j

@[simp]
theorem matrixEntryCLM_apply (k : Fin N) (j : Fin n) (A : Matrix (Fin N) (Fin n) ℝ) :
    matrixEntryCLM k j A = A k j := by rfl

/-- Each scalar entry of an integrable matrix-valued function is integrable. -/
theorem integrable_matrixEntry {ν : Measure α} {H : α → Matrix (Fin N) (Fin n) ℝ}
    (hH : MeasureTheory.Integrable H ν) (k : Fin N) (j : Fin n) :
    MeasureTheory.Integrable (fun x ↦ H x k j) ν :=
  (matrixEntryCLM k j).integrable_comp hH

/-- Continuous linear map embedding a real scalar into the `(k, j)` entry of a Frobenius-normed
matrix. -/
noncomputable def singleMatrixCLM (k : Fin N) (j : Fin n) :
    ℝ →L[ℝ] Matrix (Fin N) (Fin n) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ Matrix.single k j c
      map_add' := fun a b ↦ Matrix.single_add k j a b
      map_smul' := fun r a ↦ (Matrix.smul_single r k j a).symm }
    1 fun c ↦ by
      rw [one_mul, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
      refine Real.sqrt_le_iff.2 ⟨norm_nonneg c, ?_⟩
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; simp_rw [Real.rpow_two]
      have hsum : ∑ k' : Fin N, ∑ j' : Fin n, ‖Matrix.single k j c k' j'‖ ^ 2 = ‖c‖ ^ 2 := by
        rw [Finset.sum_eq_single k, Finset.sum_eq_single j]
        · simp
        · intro j' _ hj'
          rw [Matrix.single_apply_of_col_ne k k hj'.symm c, norm_zero, sq, mul_zero]
        · intro hj; exact False.elim (hj (Finset.mem_univ j))
        · intro k' _ hk'
          refine Finset.sum_eq_zero fun j' _ ↦ ?_
          rw [Matrix.single_apply_of_row_ne hk'.symm j j' c, norm_zero, sq, mul_zero]
        · intro hk; exact False.elim (hk (Finset.mem_univ k))
      rw [hsum]

@[simp]
theorem singleMatrixCLM_apply (k : Fin N) (j : Fin n) (c : ℝ) :
    singleMatrixCLM k j c = Matrix.single k j c := by rfl

private noncomputable def ofMatrixEntries (σ : Fin N → Fin n → SignedMeasure α) :
    VectorMeasure α (Matrix (Fin N) (Fin n) ℝ) :=
  ∑ k : Fin N, ∑ j : Fin n, mapRangeL (singleMatrixCLM k j) (σ k j)

@[simp]
private theorem matrixEntry_ofMatrixEntries (σ : Fin N → Fin n → SignedMeasure α)
    (k : Fin N) (j : Fin n) : (ofMatrixEntries σ).matrixEntry k j = σ k j := by
  ext s; rw [matrixEntry_apply]
  simp only [ofMatrixEntries, sum_apply, Matrix.sum_apply, mapRangeL_apply]
  rw [Finset.sum_eq_single k, Finset.sum_eq_single j]
  · exact Matrix.single_apply_same k j (σ k j s)
  · intro j' _ hj'; exact Matrix.single_apply_of_col_ne k k hj' (σ k j' s)
  · intro hj; exact False.elim (hj (Finset.mem_univ j))
  · intro k' _ hk'
    exact Finset.sum_eq_zero fun j' _ ↦ Matrix.single_apply_of_row_ne hk' j' j (σ k' j' s)
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

/-- Multiplication of a matrix-valued vector measure `μ` by a scalar function `g : α → ℝ`, formed
entrywise via `(μ.matrixEntry k j).withDensity g (ContinuousLinearMap.mul ℝ ℝ)` when `g` is
integrable against `μ.variation`, and `0` otherwise. -/
noncomputable def mulScalar (μ : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ)) (g : α → ℝ) :
    VectorMeasure α (Matrix (Fin N) (Fin n) ℝ) := by
  classical
  exact if MeasureTheory.Integrable g μ.variation then
    ofMatrixEntries fun k j ↦ (μ.matrixEntry k j).withDensity g (ContinuousLinearMap.mul ℝ ℝ)
  else 0

/-- Entry extraction on `μ.mulScalar g` when `g` is integrable with respect to `μ.variation`. -/
theorem matrixEntry_mulScalar {μ : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ)} {g : α → ℝ}
    (hg : MeasureTheory.Integrable g μ.variation) (k : Fin N) (j : Fin n) :
    (μ.mulScalar g).matrixEntry k j =
      (μ.matrixEntry k j).withDensity g (ContinuousLinearMap.mul ℝ ℝ) := by
  classical simp [mulScalar, hg]

theorem mulScalar_of_not_integrable {μ : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ)} {g : α → ℝ}
    (hg : ¬ MeasureTheory.Integrable g μ.variation) : μ.mulScalar g = 0 := by
  classical simp [mulScalar, hg]

@[simp]
theorem mulScalar_zero_measure (g : α → ℝ) :
    (0 : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ)).mulScalar g = 0 := by
  have hg : MeasureTheory.Integrable g
      (0 : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ)).variation := by
    rw [variation_zero]; exact integrable_zero_measure
  refine ext_matrixEntry fun k j ↦ ?_
  rw [matrixEntry_mulScalar hg, matrixEntry_zero, withDensity_zero_vectorMeasure]

@[simp]
theorem mulScalar_zero (μ : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ)) : μ.mulScalar 0 = 0 := by
  have hg : MeasureTheory.Integrable (0 : α → ℝ) μ.variation := integrable_zero _ _ _
  refine ext_matrixEntry fun k j ↦ ?_
  rw [matrixEntry_mulScalar hg, withDensity_zero, matrixEntry_zero]

@[simp]
theorem mulScalar_one (μ : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ)) :
    μ.mulScalar (fun _ ↦ 1) = μ := by
  have hg : MeasureTheory.Integrable (fun _ : α ↦ (1 : ℝ)) μ.variation := integrable_const 1
  refine ext_matrixEntry fun k j ↦ ?_
  rw [matrixEntry_mulScalar hg, withDensity_const_mul, one_smul]

/-- Additivity of `mulScalar` in the measure when `g` is integrable against both variations. -/
theorem mulScalar_add {μ ν : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ)} {g : α → ℝ}
    (hμ : MeasureTheory.Integrable g μ.variation) (hν : MeasureTheory.Integrable g ν.variation) :
    (μ + ν).mulScalar g = μ.mulScalar g + ν.mulScalar g := by
  have hsum : MeasureTheory.Integrable g (μ + ν).variation :=
    (hμ.add_measure hν).mono_measure variation_add_le
  refine ext_matrixEntry fun k j ↦ ?_
  have hμkj : (μ.matrixEntry k j).Integrable g := hμ.mono_measure (variation_matrixEntry_le μ k j)
  have hνkj : (ν.matrixEntry k j).Integrable g := hν.mono_measure (variation_matrixEntry_le ν k j)
  have hsumkj : (μ.matrixEntry k j + ν.matrixEntry k j).Integrable g :=
    (hμkj.add_measure hνkj).mono_measure variation_add_le
  rw [matrixEntry_mulScalar hsum, matrixEntry_add, matrixEntry_add,
    matrixEntry_mulScalar hμ, matrixEntry_mulScalar hν]
  ext s hs
  rw [withDensity_apply hsumkj, add_apply, withDensity_apply hμkj, withDensity_apply hνkj,
    restrict_add, integral_add_vectorMeasure hμkj.restrict hνkj.restrict]

@[simp]
theorem matrixEntry_restrict (μ : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ)) (s : Set α)
    (k : Fin N) (j : Fin n) :
    (μ.restrict s).matrixEntry k j = (μ.matrixEntry k j).restrict s := by
  by_cases hs : MeasurableSet s
  · ext t ht; simp [restrict_apply, hs, ht]
  · simp [restrict_not_measurable, hs]

@[simp]
theorem matrixEntry_map {β : Type*} [MeasurableSpace β]
    (μ : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ)) (f : α → β) (k : Fin N) (j : Fin n) :
    (μ.map f).matrixEntry k j = (μ.matrixEntry k j).map f := by
  by_cases hf : Measurable f
  · ext s hs; simp [map_apply, hf, hs]
  · simp [map_not_measurable, hf]

/-- Restricting `μ.mulScalar g` to a measurable set `s` on which `g = 1` recovers `μ.restrict s`. -/
theorem restrict_mulScalar_eq_of_eq_one {μ : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ)}
    {g : α → ℝ} (hg : MeasureTheory.Integrable g μ.variation) {s : Set α} (hs : MeasurableSet s)
    (h1 : ∀ x ∈ s, g x = 1) :
    (μ.mulScalar g).restrict s = μ.restrict s := by
  refine ext_matrixEntry fun k j ↦ ?_
  have hgkj : (μ.matrixEntry k j).Integrable g := hg.mono_measure (variation_matrixEntry_le μ k j)
  rw [matrixEntry_restrict, matrixEntry_mulScalar hg, restrict_withDensity hgkj,
    matrixEntry_restrict]
  have hae : g =ᵐ[((μ.matrixEntry k j).restrict s).variation] fun _ ↦ (1 : ℝ) := by
    rw [variation_restrict hs]
    exact (ae_restrict_iff' hs).2 (Filter.Eventually.of_forall h1)
  rw [withDensity_congr hae, withDensity_const_mul, one_smul]

/-- On a measurable set `s` where `g = 1`, `μ.mulScalar g` has the same Frobenius variation as
`μ`. -/
theorem variation_mulScalar_eq_of_eq_one {μ : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ)}
    {g : α → ℝ} (hg : MeasureTheory.Integrable g μ.variation) {s : Set α} (hs : MeasurableSet s)
    (h1 : ∀ x ∈ s, g x = 1) :
    (μ.mulScalar g).variation s = μ.variation s := by
  rw [← Measure.restrict_apply_univ, ← variation_restrict hs,
    restrict_mulScalar_eq_of_eq_one hg hs h1, variation_restrict hs, Measure.restrict_apply_univ]

/-- Multiplying a matrix density measure `ν.withDensityᵥ f` by an a.e. strongly measurable scalar
function `g` yields `ν.withDensityᵥ (fun x ↦ g x • f x)` whenever `f` is `ν`-integrable. -/
theorem withDensityᵥ_mulScalar {ν : Measure α} {f : α → Matrix (Fin N) (Fin n) ℝ} {g : α → ℝ}
    (hf : MeasureTheory.Integrable f ν) (hg : AEStronglyMeasurable g ν) :
    ((ν.withDensityᵥ f : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ))).mulScalar g =
      ν.withDensityᵥ (fun x ↦ g x • f x) := by
  let μf : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ) := ν.withDensityᵥ f
  have hvar : μf.variation = ν.withDensity (fun x ↦ ‖f x‖ₑ) := Measure.variation_withDensityᵥ hf
  have hlin : (∫⁻ x, ‖‖f x‖ₑ.toReal • g x‖ₑ ∂ν) = ∫⁻ x, ‖g x • f x‖ₑ ∂ν := by
    refine lintegral_congr fun x ↦ ?_
    rw [eNorm_smul, eNorm_smul, toReal_eNorm, Real.eNorm_eq_ofReal (norm_nonneg (f x)),
      ofReal_norm, mul_comm]
  have hfin_iff : HasFiniteIntegral (fun x ↦ ‖f x‖ₑ.toReal • g x) ν ↔
      HasFiniteIntegral (fun x ↦ g x • f x) ν := by simp only [HasFiniteIntegral, hlin]
  have hiff : MeasureTheory.Integrable g μf.variation ↔
      MeasureTheory.Integrable (fun x ↦ g x • f x) ν := by
    rw [hvar, integrable_withDensity_iff_integrable_smul₀' hf.1.eNorm
      (Filter.Eventually.of_forall fun _ ↦ eNorm_lt_top)]
    exact ⟨fun h ↦ ⟨hg.smul hf.1, hfin_iff.1 h.2⟩,
      fun h ↦ ⟨hf.1.norm.smul hg, hfin_iff.2 h.2⟩⟩
  by_cases hgi : MeasureTheory.Integrable g μf.variation
  · have hfg : MeasureTheory.Integrable (fun x ↦ g x • f x) ν := hiff.1 hgi
    refine ext_matrixEntry fun k j ↦ ?_
    have hfkj : MeasureTheory.Integrable (fun x ↦ f x k j) ν :=
      (matrixEntryCLM k j).integrable_comp hf
    have hfgkj : MeasureTheory.Integrable (fun x ↦ (g x • f x) k j) ν :=
      (matrixEntryCLM k j).integrable_comp hfg
    have hg_fkj : (ν.withDensityᵥ (fun x ↦ f x k j)).Integrable g := by
      rw [← matrixEntry_withDensityᵥ hf k j]
      exact hgi.mono_measure (variation_matrixEntry_le μf k j)
    rw [matrixEntry_mulScalar hgi, matrixEntry_withDensityᵥ hf k j,
      matrixEntry_withDensityᵥ hfg k j]
    ext s hs
    rw [withDensity_apply hg_fkj, withDensityᵥ_apply hfgkj hs]
    rw [restrict_withDensityᵥ hfkj hs, integral_mul_withDensityᵥ hfkj.integrableOn]; rfl
  · have hfg : ¬ MeasureTheory.Integrable (fun x ↦ g x • f x) ν := mt hiff.2 hgi
    have h0' : ν.withDensityᵥ (fun x ↦ g x • f x) = 0 := by
      rw [Measure.withDensityᵥ]; split_ifs with h
      · exact absurd h hfg
      · rfl
    ext s hs; rw [mulScalar_of_not_integrable hgi, h0']; rfl

end MatrixMulScalar

end VectorMeasure

/-! ### 3. Smooth cutoff product rule and extension by zero (`prop:bd-cutoff-product`) -/

section CutoffAndExtend

variable {n : ℕ}

/-- Chain rule for directional derivatives of a test function composed with a differentiable map. -/
theorem lineDeriv_testFunction_comp_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (φ : 𝓓(Ω, ℝ)) {g : E → EuclideanSpace ℝ (Fin n)}
    {L : E →L[ℝ] EuclideanSpace ℝ (Fin n)} {x v : E} (hg : HasFDerivAt g L x) :
    lineDeriv ℝ (⇑φ ∘ g) x v = lineDeriv ℝ (⇑φ) (g x) (L v) := by
  have hdφ := (φ.contDiff.differentiable (by simp) (g x)).hasFDerivAt
  rw [((hdφ.comp x hg).hasLineDerivAt v).lineDeriv,
    (hdφ.hasLineDerivAt (L v)).lineDeriv, ContinuousLinearMap.comp_apply]

private lemma integrable_smul_of_bound {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {g : α → ℝ} {f : α → E}
    (hg : AEStronglyMeasurable g μ) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) (hf : Integrable f μ) :
    Integrable (fun x ↦ g x • f x) μ :=
  Integrable.mono' (hf.norm.const_mul C) (hg.smul hf.1)
    (Filter.Eventually.of_forall fun x ↦ by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))

/-- Every smooth compactly supported test function on `Ω` is integrable with respect to any signed
Borel measure on `Ω`. -/
theorem integrable_testFunction_signed
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (σ : SignedMeasure Ω) (φ : 𝓓(Ω, ℝ)) :
    σ.Integrable (fun x : Ω ↦ φ x) := by
  have h := φ.toCompactlySupportedContinuousMap.integrable (μ := σ.variation)
  have heq : (⇑φ.toCompactlySupportedContinuousMap : Ω → ℝ) = fun x : Ω ↦ φ x :=
    funext fun x ↦ TestFunction.toCompactlySupportedContinuousMap_apply φ x
  rwa [heq] at h

/-- If `u ∈ L¹(Ω; ℝⁿ)` and `φ ∈ 𝓓(Ω, ℝ)`, then `x ↦ u x k * ∂_v φ x` is integrable on `Ω`. -/
theorem integrableOn_coord_mul_lineDeriv
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : IntegrableOn u Ω volume) (φ : 𝓓(Ω, ℝ)) (k : Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    IntegrableOn (fun x ↦ u x k * lineDeriv ℝ (⇑φ) x v) Ω volume := by
  have hline : ∀ x, lineDeriv ℝ (⇑φ) x v = fderiv ℝ (⇑φ) x v :=
    fun x ↦ (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
  simp_rw [hline]
  have hcont : Continuous (fun x ↦ fderiv ℝ (⇑φ) x v) :=
    (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcs : HasCompactSupport (fun x ↦ fderiv ℝ (⇑φ) x v) :=
    (φ.hasCompactSupport.fderiv ℝ).comp_left
      (g := fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L v) (zero_apply v)
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hcs
  have huk : IntegrableOn (fun x ↦ u x k) Ω volume :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin n ↦ ℝ) k).integrable_comp hu
  exact (integrable_smul_of_bound hcont.aestronglyMeasurable hC huk).congr
    (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)

private lemma integrable_opens_comap_iff {α E : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [OpensMeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α} (Ω : Opens α) {f : α → E} :
    Integrable (fun x : Ω ↦ f x.val) (μ.comap Subtype.val) ↔ IntegrableOn f Ω μ := by
  change Integrable (fun x : (Ω : Set α) ↦ f x.val) (μ.comap Subtype.val) ↔ IntegrableOn f Ω μ
  rw [IntegrableOn, ← map_comap_subtypeVal Ω.isOpen.measurableSet,
    (MeasurableEmbedding.subtypeVal Ω.isOpen.measurableSet).integrable_map_iff]; rfl

private lemma map_comap_opens_coe {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [OpensMeasurableSpace α] (Ω : Opens α) (μ : Measure α) :
    (μ.comap (Subtype.val : Ω → α)).map (Subtype.val : Ω → α) = μ.restrict Ω :=
  map_comap_subtypeVal Ω.isOpen.measurableSet μ

private lemma integral_opens_comap {α E : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [OpensMeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Opens α) (f : α → E) {μ : Measure α} :
    ∫ x : Ω, f x.val ∂(μ.comap Subtype.val) = ∫ x in Ω, f x ∂μ :=
  integral_subtype_comap Ω.isOpen.measurableSet f

private lemma measurableEmbedding_inclusion {α : Type*} [MeasurableSpace α] {s t : Set α}
    (hs : MeasurableSet s) (hst : s ⊆ t) : MeasurableEmbedding (Set.inclusion hst) where
  injective := Set.inclusion_injective hst
  measurable := measurable_inclusion hst
  measurableSet_image' u hu := by
    have himg : Set.inclusion hst '' u = (Subtype.val : t → α) ⁻¹' (Subtype.val '' u) := by
      ext ⟨y, hy⟩; simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨⟨x, hx⟩, hxu, hxy⟩
        have heq : x = y := congr_arg Subtype.val hxy
        subst heq; exact ⟨⟨x, hx⟩, hxu, rfl⟩
      · rintro ⟨⟨x, hx⟩, hxu, rfl⟩; exact ⟨⟨x, hx⟩, hxu, rfl⟩
    rw [himg]
    exact ((MeasurableEmbedding.subtypeVal hs).measurableSet_image.2 hu).preimage
      measurable_subtypeVal

private noncomputable def mulTestFunction {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (φ η : 𝓓(Ω, ℝ)) : 𝓓(Ω, ℝ) :=
  ⟨fun x ↦ φ x * η x, φ.contDiff.mul η.contDiff, φ.hasCompactSupport.mul_right,
    (tsupport_mul_subset_left (f := φ) (g := η)).trans φ.tsupport_subset⟩

private noncomputable def gradTestFunction {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (η : 𝓓(Ω, ℝ)) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦ lineDeriv ℝ (⇑η) x (EuclideanSpace.single j 1)

private lemma continuous_and_compactSupport_gradTestFunction
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (η : 𝓓(Ω, ℝ)) :
    Continuous (gradTestFunction η) ∧ HasCompactSupport (gradTestFunction η) := by
  refine ⟨(PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_),
    HasCompactSupport.of_support_subset_isCompact η.hasCompactSupport fun x hx ↦ ?_⟩
  · have hline : (fun x ↦ lineDeriv ℝ (⇑η) x (EuclideanSpace.single j 1)) =
        fun x ↦ fderiv ℝ (⇑η) x (EuclideanSpace.single j 1) :=
      funext fun x ↦ (η.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
    rw [hline]; exact (η.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  · by_contra hnot; refine hx ?_; ext j
    simpa [gradTestFunction] using TauCeti.lineDeriv_of_notMem_tsupport hnot _

/-- Multiplying a vector field `u` by `η ∈ 𝓓(Ω, ℝ)` produces a compactly supported function. -/
theorem hasCompactSupport_smul_testFunction {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (η : 𝓓(Ω, ℝ)) (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    HasCompactSupport (fun x ↦ η x • u x) :=
  η.hasCompactSupport.smul_right

/-- The topological support of `fun x ↦ η x • u x` for `η ∈ 𝓓(Ω, ℝ)` lies inside `Ω`. -/
theorem tsupport_smul_testFunction_subset {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (η : 𝓓(Ω, ℝ)) (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    tsupport (fun x ↦ η x • u x) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
  (tsupport_smul_subset_left η u).trans η.tsupport_subset

/-- If `u` is continuous on `Ω` and `η ∈ 𝓓(Ω, ℝ)`, then `fun x ↦ η x • u x` is continuous. -/
theorem continuous_smul_testFunction_of_continuousOn {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (η : 𝓓(Ω, ℝ)) {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : ContinuousOn u Ω) :
    Continuous (fun x ↦ η x • u x) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  by_cases hx : x ∈ Ω
  · exact η.continuous.continuousAt.smul (hu.continuousAt (Ω.isOpen.mem_nhds hx))
  · have hev : (fun y ↦ η y • u y) =ᶠ[nhds x] 0 := by
      filter_upwards [(isClosed_tsupport (⇑η)).isOpen_compl.mem_nhds
        fun hmem ↦ hx (η.tsupport_subset hmem)] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
    exact continuousAt_const.congr hev.symm

/-- **Distributional product rule for `BD(Ω)` (`prop:bd-cutoff-product`).** -/
theorem HasSymmDeriv.smul_testFunction {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Eu : VectorMeasure Ω (Matrix (Fin n) (Fin n) ℝ)}
    (hu : HasSymmDeriv Ω u Eu) (η : 𝓓(Ω, ℝ)) :
    HasSymmDeriv Ω (fun x ↦ η x • u x)
      (Eu.mulScalar (fun x ↦ η x) +
        (volume.comap Subtype.val).withDensityᵥ (fun x ↦
          symmTensor (u x.val) (WithLp.toLp 2 fun j ↦
            lineDeriv ℝ (⇑η) x.val (EuclideanSpace.single j 1)))) := by
  obtain ⟨hu_int, -, hu_test⟩ := hasSymmDeriv_iff_testFunction.1 hu
  obtain ⟨hgrad_cont, hgrad_cs⟩ := continuous_and_compactSupport_gradTestFunction η
  obtain ⟨C₀, hC₀⟩ := η.continuous.bounded_above_of_compact_support η.hasCompactSupport
  obtain ⟨C₁, hC₁⟩ := hgrad_cont.bounded_above_of_compact_support hgrad_cs
  have hηu_int : IntegrableOn (fun x ↦ η x • u x) Ω volume :=
    integrable_smul_of_bound η.continuous.aestronglyMeasurable hC₀ hu_int
  have hsymm_int_on : IntegrableOn (fun x ↦ symmTensor (u x) (gradTestFunction η x)) Ω volume :=
    Integrable.mono' (hu_int.norm.const_mul C₁)
      (continuous_symmTensor.comp_aestronglyMeasurable
        (hu_int.aestronglyMeasurable.prodMk hgrad_cont.aestronglyMeasurable))
      (Filter.Eventually.of_forall fun x ↦
        (norm_symmTensor_le _ _).trans
          (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hC₁ x) (norm_nonneg _)))
  have hsymm_int : Integrable (fun x : Ω ↦ symmTensor (u x.val) (gradTestFunction η x.val))
      (volume.comap Subtype.val) := (integrable_opens_comap_iff Ω).2 hsymm_int_on
  have hη_int : Integrable (fun x : Ω ↦ η x) Eu.variation :=
    Integrable.of_bound (η.continuous.comp continuous_subtypeVal).aestronglyMeasurable C₀
      (Filter.Eventually.of_forall fun x ↦ hC₀ x.val)
  refine hasSymmDeriv_of_forall_testFunction hηu_int fun φ j k ↦ ?_
  let ψ : 𝓓(Ω, ℝ) := mulTestFunction φ η
  have hleib : ∀ (x : EuclideanSpace ℝ (Fin n)) (m : Fin n),
      lineDeriv ℝ (⇑ψ) x (EuclideanSpace.single m 1) =
        η x * lineDeriv ℝ (⇑φ) x (EuclideanSpace.single m 1) +
          φ x * lineDeriv ℝ (⇑η) x (EuclideanSpace.single m 1) := by
    intro x m
    have hdφ := (φ.contDiff.differentiable (by simp) x).hasFDerivAt
    have hdη := (η.contDiff.differentiable (by simp) x).hasFDerivAt
    have hmul := (hdφ.mul hdη).hasLineDerivAt (EuclideanSpace.single m 1)
    change lineDeriv ℝ (⇑φ * ⇑η) x (EuclideanSpace.single m 1) = _
    rw [hmul.lineDeriv, (hdφ.hasLineDerivAt _).lineDeriv, (hdη.hasLineDerivAt _).lineDeriv]
    simp only [add_apply, smul_apply, smul_eq_mul]; ring
  have hsplit_pt : ∀ x : EuclideanSpace ℝ (Fin n),
      (η x • u x) j * lineDeriv ℝ (⇑φ) x (EuclideanSpace.single k 1) +
        (η x • u x) k * lineDeriv ℝ (⇑φ) x (EuclideanSpace.single j 1) =
      (u x j * lineDeriv ℝ (⇑ψ) x (EuclideanSpace.single k 1) +
        u x k * lineDeriv ℝ (⇑ψ) x (EuclideanSpace.single j 1)) -
      2 * (φ x * symmTensor (u x) (gradTestFunction η x) j k) := fun x ↦ by
    rw [hleib x k, hleib x j]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, symmTensor_apply, gradTestFunction]
    ring
  have hint_ψ : IntegrableOn (fun x ↦
      u x j * lineDeriv ℝ (⇑ψ) x (EuclideanSpace.single k 1) +
        u x k * lineDeriv ℝ (⇑ψ) x (EuclideanSpace.single j 1)) Ω volume :=
    (integrableOn_coord_mul_lineDeriv hu_int ψ j _).add
      (integrableOn_coord_mul_lineDeriv hu_int ψ k _)
  have hsymm_jk_on : IntegrableOn (fun x ↦ symmTensor (u x) (gradTestFunction η x) j k) Ω volume :=
    (VectorMeasure.matrixEntryCLM j k).integrable_comp hsymm_int_on
  obtain ⟨Cφ, hCφ⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hint_φsymm : IntegrableOn
      (fun x ↦ φ x * symmTensor (u x) (gradTestFunction η x) j k) Ω volume :=
    integrable_smul_of_bound φ.continuous.aestronglyMeasurable hCφ hsymm_jk_on
  have hint_lhs :
      ∫ x in Ω, ((η x • u x) j * lineDeriv ℝ (⇑φ) x (EuclideanSpace.single k 1) +
        (η x • u x) k * lineDeriv ℝ (⇑φ) x (EuclideanSpace.single j 1)) =
      (∫ x in Ω, (u x j * lineDeriv ℝ (⇑ψ) x (EuclideanSpace.single k 1) +
        u x k * lineDeriv ℝ (⇑ψ) x (EuclideanSpace.single j 1))) -
      2 * ∫ x in Ω, φ x * symmTensor (u x) (gradTestFunction η x) j k := by
    simp_rw [hsplit_pt]; rw [integral_sub hint_ψ (hint_φsymm.const_mul 2), integral_const_mul]
  have hψ_eq := hu_test ψ j k
  have hterm1 : ∫ᵛ x : Ω, ψ x ∂[ContinuousLinearMap.mul ℝ ℝ; Eu.matrixEntry j k] =
      ∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ;
        (Eu.mulScalar (fun x ↦ η x)).matrixEntry j k] := by
    rw [VectorMeasure.matrixEntry_mulScalar hη_int j k,
      VectorMeasure.integral_withDensity_mul
        (hη_int.mono_measure (VectorMeasure.variation_matrixEntry_le Eu j k))]; rfl
  let νW : VectorMeasure Ω (Matrix (Fin n) (Fin n) ℝ) :=
    (volume.comap Subtype.val).withDensityᵥ
      (fun x : Ω ↦ symmTensor (u x.val) (gradTestFunction η x.val))
  have hterm2 : ∫ x in Ω, φ x * symmTensor (u x) (gradTestFunction η x) j k =
      ∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; νW.matrixEntry j k] := by
    have hsymm_jk : Integrable (fun x : Ω ↦ symmTensor (u x.val) (gradTestFunction η x.val) j k)
        (volume.comap Subtype.val) := (integrable_opens_comap_iff Ω).2 hsymm_jk_on
    rw [show νW.matrixEntry j k =
        (volume.comap Subtype.val).withDensityᵥ
          (fun x : Ω ↦ symmTensor (u x.val) (gradTestFunction η x.val) j k)
      from VectorMeasure.matrixEntry_withDensityᵥ hsymm_int j k,
      VectorMeasure.integral_mul_withDensityᵥ hsymm_jk]
    exact (integral_opens_comap Ω
      (fun x ↦ φ x * symmTensor (u x) (gradTestFunction η x) j k)).symm
  change (1 / 2 : ℝ) * _ =
    -∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ;
      (Eu.mulScalar (fun x ↦ η x) + νW).matrixEntry j k]
  rw [hint_lhs, VectorMeasure.matrixEntry_add,
    VectorMeasure.integral_add_vectorMeasure
      (integrable_testFunction_signed _ φ) (integrable_testFunction_signed _ φ),
    ← hterm1, ← hterm2]
  linarith

private lemma variation_compl_tsupport_eq_zero {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ev : VectorMeasure Ω (Matrix (Fin n) (Fin n) ℝ)}
    (hv : HasSymmDeriv Ω v Ev) (j k : Fin n) :
    (Ev.matrixEntry j k).variation {x : Ω | x.val ∉ tsupport v} = 0 := by
  let U : Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \ tsupport v, Ω.isOpen.sdiff (isClosed_tsupport v)⟩
  have hU : (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω := Set.sdiff_subset
  let ι : U → Ω := Set.inclusion hU
  have hι : MeasurableEmbedding ι := measurableEmbedding_inclusion U.isOpen.measurableSet hU
  let σ : SignedMeasure Ω := Ev.matrixEntry j k
  let μp : Measure Ω := σ.toJordanDecomposition.posPart
  let μn : Measure Ω := σ.toJordanDecomposition.negPart
  have : IsFiniteMeasure (μp.comap ι) := ⟨by rw [hι.comap_apply]; exact measure_lt_top μp _⟩
  have : IsFiniteMeasure (μn.comap ι) := ⟨by rw [hι.comap_apply]; exact measure_lt_top μn _⟩
  let σU : SignedMeasure U := (μp.comap ι).toSignedMeasure - (μn.comap ι).toSignedMeasure
  have hmap_eq : σU.map ι = σ.restrict (Set.range ι) := by
    have hmap_toSigned : ∀ (ν : Measure Ω) [IsFiniteMeasure ν] [IsFiniteMeasure (ν.comap ι)],
        (ν.comap ι).toSignedMeasure.map ι = ν.toSignedMeasure.restrict (Set.range ι) := by
      intro ν _ _; rw [VectorMeasure.restrict_toSignedMeasure hι.measurableSet_range]; ext s hs
      rw [VectorMeasure.map_apply _ hι.measurable hs,
        Measure.toSignedMeasure_apply_measurable (hι.measurable hs),
        Measure.toSignedMeasure_apply_measurable hs, Measure.real, Measure.real,
        hι.comap_apply, Measure.restrict_apply hs, Set.image_preimage_eq_inter_range]
    have hsub : σU.map ι =
        (μp.comap ι).toSignedMeasure.map ι - (μn.comap ι).toSignedMeasure.map ι := by
      ext s hs; simp [σU, VectorMeasure.map_apply, hι.measurable, hs]
    rw [hsub, hmap_toSigned μp, hmap_toSigned μn, ← VectorMeasure.restrict_sub]
    exact congr_arg (fun τ : SignedMeasure Ω ↦ τ.restrict (Set.range ι))
      (by rw [← JordanDecomposition.toSignedMeasure, σ.toSignedMeasure_toJordanDecomposition])
  have hσU_zero : σU = 0 := by
    refine VectorMeasure.eq_zero_of_forall_testFunction_integral_eq_zero σU fun ψ ↦ ?_
    let ψ' : 𝓓(Ω, ℝ) := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans hU⟩
    have hcompl : ∫ᵛ x : Ω, ψ' x ∂[ContinuousLinearMap.mul ℝ ℝ; σ.restrict (Set.range ι)ᶜ] = 0 := by
      have hae : (fun x : Ω ↦ ψ' x) =ᵐ[(σ.restrict (Set.range ι)ᶜ).variation] fun _ ↦ (0 : ℝ) := by
        rw [VectorMeasure.variation_restrict hι.measurableSet_range.compl]
        exact (ae_restrict_iff' hι.measurableSet_range.compl).2 (Filter.Eventually.of_forall
          fun x hx ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦
            hx ⟨⟨x.val, ψ.tsupport_subset hmem⟩, rfl⟩)
      rw [VectorMeasure.integral_congr_ae hae, VectorMeasure.integral_zero]
    have hψ_int : ∫ᵛ y : U, ψ y ∂[ContinuousLinearMap.mul ℝ ℝ; σU] =
        ∫ᵛ x : Ω, ψ' x ∂[ContinuousLinearMap.mul ℝ ℝ; σ] := by
      refine (hι.integral_map_vectorMeasure (f := fun x : Ω ↦ ψ' x)).symm.trans ?_
      rw [hmap_eq]
      conv_rhs => rw [(σ.restrict_add_restrict_compl hι.measurableSet_range).symm]
      rw [VectorMeasure.integral_add_vectorMeasure
        (integrable_testFunction_signed _ ψ') (integrable_testFunction_signed _ ψ'), hcompl,
        add_zero]
    rw [hψ_int]
    have hvψ := (hasSymmDeriv_iff_testFunction.1 hv).2.2 ψ' j k
    have hlhs : ∫ x in Ω, (v x j * lineDeriv ℝ (⇑ψ') x (EuclideanSpace.single k 1) +
        v x k * lineDeriv ℝ (⇑ψ') x (EuclideanSpace.single j 1)) = 0 := by
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ tsupport v
      · have hnot : x ∉ tsupport (⇑ψ') := fun hmem ↦ (ψ.tsupport_subset hmem).2 hx
        simp [TauCeti.lineDeriv_of_notMem_tsupport hnot]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    rw [hlhs, mul_zero] at hvψ; linarith
  have hrange : Set.range ι = {x : Ω | x.val ∉ tsupport v} := by
    ext x; simp only [Set.mem_range, Set.mem_ofPred_eq]
    exact ⟨fun ⟨y, hy⟩ ↦ congr_arg Subtype.val hy ▸ y.property.2, fun hx ↦ ⟨⟨x.val, x.property,
        hx⟩, rfl⟩⟩
  have hres_zero : σ.restrict {x : Ω | x.val ∉ tsupport v} = 0 := by
    rw [← hrange, ← hmap_eq, hσU_zero, VectorMeasure.map_zero]
  have hmeas : MeasurableSet {x : Ω | x.val ∉ tsupport v} := hrange ▸ hι.measurableSet_range
  rw [← Measure.restrict_apply_univ, ← VectorMeasure.variation_restrict hmeas, hres_zero,
    VectorMeasure.variation_zero, FunLike.coe_zero, Pi.zero_apply]

/-- **Extension by zero of `BD` fields across open inclusions (`prop:bd-cutoff-product`).** -/
theorem HasSymmDeriv.extendByZero {Ω Ω' : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : Ω ≤ Ω')
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ev : VectorMeasure Ω (Matrix (Fin n) (Fin n) ℝ)}
    (hv : HasSymmDeriv Ω v Ev)
    (htsupp : tsupport v ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    HasSymmDeriv Ω' v (Ev.map (Set.inclusion hΩ)) := by
  obtain ⟨hv_int_on, -, hv_test⟩ := hasSymmDeriv_iff_testFunction.1 hv
  have hsupp : Function.support v ⊆ Ω := (subset_tsupport v).trans htsupp
  have hv_int : Integrable v volume :=
    (integrableOn_iff_integrable_of_support_subset hsupp).1 hv_int_on
  let incl : Ω → Ω' := Set.inclusion hΩ
  have hincl : MeasurableEmbedding incl := measurableEmbedding_inclusion Ω.isOpen.measurableSet hΩ
  refine hasSymmDeriv_of_forall_testFunction hv_int.integrableOn fun φ j k ↦ ?_
  obtain ⟨χ, hχ, -, hχ1, hχc, hχΩ⟩ :=
    (φ.hasCompactSupport.inter_left (isClosed_tsupport v)).exists_contDiff_cutoff_eventuallyEq_one
      Ω.isOpen (Set.inter_subset_left.trans htsupp)
  let ψ : 𝓓(Ω, ℝ) := ⟨fun x ↦ χ x * φ x, hχ.mul φ.contDiff, hχc.mul_right,
    (tsupport_mul_subset_left (f := χ) (g := φ)).trans hχΩ⟩
  have hlhs :
      ∫ x in Ω', (v x j * lineDeriv ℝ (⇑φ) x (EuclideanSpace.single k 1) +
        v x k * lineDeriv ℝ (⇑φ) x (EuclideanSpace.single j 1)) =
      ∫ x in Ω, (v x j * lineDeriv ℝ (⇑ψ) x (EuclideanSpace.single k 1) +
        v x k * lineDeriv ℝ (⇑ψ) x (EuclideanSpace.single j 1)) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [Function.notMem_support.1 fun hm ↦ hx (hΩ (hsupp hm))],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [Function.notMem_support.1 fun hm ↦ hx (hsupp hm)]]
    congr 1 with x
    by_cases hxv : x ∈ tsupport v
    · by_cases hxφ : x ∈ tsupport (⇑φ)
      · have hev : (⇑ψ : EuclideanSpace ℝ (Fin n) → ℝ) =ᶠ[nhds x] φ := by
          filter_upwards [hχ1 x ⟨hxv, hxφ⟩] with y hy; simp [ψ, hy]
        have hdφ := (φ.contDiff.differentiable (by simp) x).hasFDerivAt
        rw [((hdφ.congr_of_eventuallyEq hev).hasLineDerivAt (EuclideanSpace.single k 1)).lineDeriv,
          (hdφ.hasLineDerivAt (EuclideanSpace.single k 1)).lineDeriv,
          ((hdφ.congr_of_eventuallyEq hev).hasLineDerivAt (EuclideanSpace.single j 1)).lineDeriv,
          (hdφ.hasLineDerivAt (EuclideanSpace.single j 1)).lineDeriv]
      · have hxψ : x ∉ tsupport (⇑ψ) := fun hm ↦ hxφ (tsupport_mul_subset_right hm)
        simp [TauCeti.lineDeriv_of_notMem_tsupport hxφ, TauCeti.lineDeriv_of_notMem_tsupport hxψ]
    · simp [image_eq_zero_of_notMem_tsupport hxv]
  have hrhs : ∫ᵛ y : Ω', φ y ∂[ContinuousLinearMap.mul ℝ ℝ; (Ev.map incl).matrixEntry j k] =
      ∫ᵛ x : Ω, ψ x ∂[ContinuousLinearMap.mul ℝ ℝ; Ev.matrixEntry j k] := by
    rw [VectorMeasure.matrixEntry_map, hincl.integral_map_vectorMeasure]
    refine VectorMeasure.integral_congr_ae ?_
    change ∀ᵐ x ∂(Ev.matrixEntry j k).variation, φ (incl x) = ψ x
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (variation_compl_tsupport_eq_zero hv j k)
    intro hxv; refine hx ?_; change φ x.val = ψ x.val
    by_cases hxφ : x.val ∈ tsupport (⇑φ)
    · simp [ψ, (hχ1 x.val ⟨hxv, hxφ⟩).self_of_nhds]
    · simp [ψ, image_eq_zero_of_notMem_tsupport hxφ]
  change (1 / 2 : ℝ) * _ = -∫ᵛ y : Ω', φ y ∂[ContinuousLinearMap.mul ℝ ℝ;
    (Ev.map incl).matrixEntry j k]
  rw [hlhs, hrhs, hv_test ψ j k]

/-- Pushing forward along `Set.inclusion hΩ` preserves Frobenius variation on measurable sets. -/
theorem variation_map_inclusion {Ω Ω' : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : Ω ≤ Ω')
    (Ev : VectorMeasure Ω (Matrix (Fin n) (Fin n) ℝ)) {s : Set Ω} (hs : MeasurableSet s) :
    (Ev.map (Set.inclusion hΩ)).variation (Set.inclusion hΩ '' s) = Ev.variation s := by
  let incl : Ω → Ω' := Set.inclusion hΩ
  have hincl : MeasurableEmbedding incl := measurableEmbedding_inclusion Ω.isOpen.measurableSet hΩ
  change (Ev.map incl).variation (incl '' s) = Ev.variation s
  rw [hincl.variation_map, Measure.map_apply hincl.measurable (hincl.measurableSet_image.2 hs),
    Set.preimage_image_eq _ hincl.injective]

/-- **Combined smooth cutoff and extension by zero (`prop:bd-cutoff-product`).** -/
theorem HasSymmDeriv.smul_testFunction_extend {Ω Ω' : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Ω ≤ Ω') {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Eu : VectorMeasure Ω (Matrix (Fin n) (Fin n) ℝ)}
    (hu : HasSymmDeriv Ω u Eu) (η : 𝓓(Ω, ℝ)) :
    HasSymmDeriv Ω' (fun x ↦ η x • u x)
      ((Eu.mulScalar (fun x ↦ η x) +
        (volume.comap Subtype.val).withDensityᵥ (fun x ↦
          symmTensor (u x.val) (WithLp.toLp 2 fun j ↦
            lineDeriv ℝ (⇑η) x.val (EuclideanSpace.single j 1)))).map (Set.inclusion hΩ)) :=
  (hu.smul_testFunction η).extendByZero hΩ (tsupport_smul_testFunction_subset η u)

end CutoffAndExtend

/-! ### 4. Affine change of variables (`prop:bd-affine-change`) -/

section AffineChange

variable {n : ℕ}

/-- Invertible dilation-translation homeomorphism `z ↦ x₀ + r • z` on `ℝⁿ` (`r > 0`), with inverse
`y ↦ r⁻¹ • (y - x₀)`. -/
noncomputable def affineHomeo (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 < r) :
    EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) where
  toFun z := x₀ + r • z
  invFun y := r⁻¹ • (y - x₀)
  left_inv z := by simp [smul_smul, inv_mul_cancel₀ hr.ne']
  right_inv y := by simp [smul_smul, mul_inv_cancel₀ hr.ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp, grind =]
theorem affineHomeo_apply (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 < r)
    (z : EuclideanSpace ℝ (Fin n)) : affineHomeo x₀ r hr z = x₀ + r • z := by rfl

@[simp, grind =]
theorem affineHomeo_symm_apply (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 < r)
    (y : EuclideanSpace ℝ (Fin n)) : (affineHomeo x₀ r hr).symm y = r⁻¹ • (y - x₀) := by rfl

@[simp]
theorem affineHomeo_zero_one :
    affineHomeo (0 : EuclideanSpace ℝ (Fin n)) 1 zero_lt_one =
      Homeomorph.refl (EuclideanSpace ℝ (Fin n)) := by ext z; simp

/-- Continuity of `fun y ↦ v ((affineHomeo x₀ r hr).symm y)` when `v` is continuous. -/
theorem continuous_comp_affineHomeo_symm (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 < r)
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hv : Continuous v) :
    Continuous (fun y ↦ v ((affineHomeo x₀ r hr).symm y)) :=
  hv.comp (affineHomeo x₀ r hr).symm.continuous

/-- Compact support of `fun y ↦ v ((affineHomeo x₀ r hr).symm y)` when `v` has compact support. -/
theorem hasCompactSupport_comp_affineHomeo_symm (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (hr : 0 < r) {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv : HasCompactSupport v) :
    HasCompactSupport (fun y ↦ v ((affineHomeo x₀ r hr).symm y)) :=
  hv.comp_homeomorph (affineHomeo x₀ r hr).symm

/-- If `tsupport v ⊆ Ω` and `affineHomeo x₀ r hr '' Ω ⊆ Ω'`, then
`tsupport (fun y ↦ v ((affineHomeo x₀ r hr).symm y)) ⊆ Ω'`. -/
theorem tsupport_comp_affineHomeo_symm_subset (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 < r)
    {Ω Ω' : Opens (EuclideanSpace ℝ (Fin n))}
    (hsub : affineHomeo x₀ r hr '' (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω')
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (htsupp : tsupport v ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    tsupport (fun y ↦ v ((affineHomeo x₀ r hr).symm y)) ⊆
      (Ω' : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [show (fun y ↦ v ((affineHomeo x₀ r hr).symm y)) = v ∘ (affineHomeo x₀ r hr).symm from rfl,
    tsupport_comp_eq_preimage v (affineHomeo x₀ r hr).symm]
  exact fun y hy ↦ hsub ⟨_, htsupp hy, (affineHomeo x₀ r hr).apply_symm_apply y⟩

private lemma measurableEmbedding_affineIncl (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 < r)
    {Ω Ω' : Opens (EuclideanSpace ℝ (Fin n))}
    (hsub : affineHomeo x₀ r hr '' (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω') :
    MeasurableEmbedding
      (fun z : Ω ↦ (⟨affineHomeo x₀ r hr z.val, hsub ⟨z.val, z.property, rfl⟩⟩ : Ω')) where
  injective := fun _ _ h ↦
    Subtype.ext ((affineHomeo x₀ r hr).injective (congr_arg Subtype.val h))
  measurable :=
    (Continuous.subtype_mk ((affineHomeo x₀ r hr).continuous.comp continuous_subtypeVal)
      fun z ↦ hsub ⟨z.val, z.property, rfl⟩).measurable
  measurableSet_image' s hs := by
    let T := affineHomeo x₀ r hr
    have hT : MeasurableEmbedding T := T.isClosedEmbedding.measurableEmbedding
    have hcoe : MeasurableEmbedding (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) :=
      MeasurableEmbedding.subtypeVal Ω.isOpen.measurableSet
    have himg : (fun z : Ω ↦ (⟨T z.val, hsub ⟨z.val, z.property, rfl⟩⟩ : Ω')) '' s =
        (Subtype.val : Ω' → EuclideanSpace ℝ (Fin n)) ⁻¹' (T '' (Subtype.val '' s)) := by
      ext ⟨y, hy⟩; simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨z, hzs, hzy⟩; cases hzy; exact ⟨z.val, ⟨z, hzs, rfl⟩, rfl⟩
      · rintro ⟨w, ⟨z, hzs, rfl⟩, hzw⟩; cases hzw; exact ⟨z, hzs, rfl⟩
    rw [himg]
    exact (hT.measurableSet_image.2 (hcoe.measurableSet_image.2 hs)).preimage measurable_subtypeVal

/-- **Affine change of variables for `BD` (`prop:bd-affine-change`).** -/
theorem HasSymmDeriv.comp_affine (hn : 1 ≤ n) (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 < r)
    {Ω Ω' : Opens (EuclideanSpace ℝ (Fin n))}
    (hsub : affineHomeo x₀ r hr '' (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω')
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ev : VectorMeasure Ω (Matrix (Fin n) (Fin n) ℝ)}
    (hv : HasSymmDeriv Ω v Ev)
    (htsupp : tsupport v ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    HasSymmDeriv Ω' (fun y ↦ v ((affineHomeo x₀ r hr).symm y))
      ((r ^ (n - 1 : ℕ)) •
        Ev.map (fun z : Ω ↦ ⟨affineHomeo x₀ r hr z.val, hsub ⟨z.val, z.property, rfl⟩⟩)) := by
  obtain ⟨hv_int_on, -, _⟩ := hasSymmDeriv_iff_testFunction.1 hv
  let T := affineHomeo x₀ r hr
  let U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ v (T.symm y)
  let incl : Ω → Ω' := fun z ↦ ⟨T z.val, hsub ⟨z.val, z.property, rfl⟩⟩
  have hincl : MeasurableEmbedding incl := measurableEmbedding_affineIncl x₀ r hr hsub
  have hv_supp : Function.support v ⊆ Ω := (subset_tsupport v).trans htsupp
  have hv_int : Integrable v volume :=
    (integrableOn_iff_integrable_of_support_subset hv_supp).1 hv_int_on
  have hU_int : Integrable U volume :=
    (hv_int.comp_smul (inv_ne_zero hr.ne')).comp_sub_right x₀
  have hU_supp : Function.support U ⊆ Ω' :=
    (subset_tsupport U).trans (tsupport_comp_affineHomeo_symm_subset x₀ r hr hsub htsupp)
  have hsub_top : (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _) := Set.subset_univ _
  have hv_top : HasSymmDeriv ⊤ v (Ev.map (Set.inclusion hsub_top)) :=
    hv.extendByZero (le_top : Ω ≤ ⊤) htsupp
  refine hasSymmDeriv_of_forall_testFunction hU_int.integrableOn fun φ j k ↦ ?_
  have hT_smooth : ContDiff ℝ (⊤ : ℕ∞) T := contDiff_const.add (contDiff_id.const_smul r)
  let ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) :=
    ⟨fun z ↦ φ (T z), φ.contDiff.comp hT_smooth, φ.hasCompactSupport.comp_homeomorph T,
      Set.subset_univ _⟩
  have hchain : ∀ (z : EuclideanSpace ℝ (Fin n)) (m : Fin n),
      lineDeriv ℝ (⇑φ) (T z) (EuclideanSpace.single m 1) =
        r⁻¹ * lineDeriv ℝ (⇑ψ) z (EuclideanSpace.single m 1) := by
    intro z m
    have hdT : HasFDerivAt T (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) z := by
      convert (hasFDerivAt_const (𝕜 := ℝ) x₀ z).add ((hasFDerivAt_id z).const_smul r) using 1
      · rfl
      · simp
    have hd := lineDeriv_testFunction_comp_eq φ (v := EuclideanSpace.single m 1) hdT
    change lineDeriv ℝ (⇑ψ) z (EuclideanSpace.single m 1) = _ at hd
    have hdφ := (φ.contDiff.differentiable (by simp) (T z)).hasFDerivAt
    rw [hd, smul_apply, ContinuousLinearMap.id_apply,
      (hdφ.hasLineDerivAt (r • EuclideanSpace.single m 1)).lineDeriv,
      (hdφ.hasLineDerivAt (EuclideanSpace.single m 1)).lineDeriv,
      map_smul, smul_eq_mul, inv_mul_cancel_left₀ hr.ne']
  let G : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦
    v z j * lineDeriv ℝ (⇑φ) (T z) (EuclideanSpace.single k 1) +
      v z k * lineDeriv ℝ (⇑φ) (T z) (EuclideanSpace.single j 1)
  have hG_comp : ∀ y : EuclideanSpace ℝ (Fin n),
      U y j * lineDeriv ℝ (⇑φ) y (EuclideanSpace.single k 1) +
        U y k * lineDeriv ℝ (⇑φ) y (EuclideanSpace.single j 1) =
        G (r⁻¹ • (y - x₀)) := fun y ↦ by
    change U y j * _ + U y k * _ = G (T.symm y); simp only [G, U, T.apply_symm_apply]
  have hG_eq : ∀ z : EuclideanSpace ℝ (Fin n),
      G z = r⁻¹ * (v z j * lineDeriv ℝ (⇑ψ) z (EuclideanSpace.single k 1) +
        v z k * lineDeriv ℝ (⇑ψ) z (EuclideanSpace.single j 1)) := fun z ↦ by
    simp only [G, hchain z k, hchain z j]; ring
  have hlhs_univ :
      ∫ y in Ω', (U y j * lineDeriv ℝ (⇑φ) y (EuclideanSpace.single k 1) +
        U y k * lineDeriv ℝ (⇑φ) y (EuclideanSpace.single j 1)) =
      (r ^ (n - 1 : ℕ)) * ∫ z in (⊤ : Opens (EuclideanSpace ℝ (Fin n))),
        (v z j * lineDeriv ℝ (⇑ψ) z (EuclideanSpace.single k 1) +
          v z k * lineDeriv ℝ (⇑ψ) z (EuclideanSpace.single j 1)) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      simp [Function.notMem_support.1 fun hm ↦ hy (hU_supp hm)]]
    simp_rw [hG_comp]
    rw [integral_sub_right_eq_self (fun y ↦ G (r⁻¹ • y)) x₀,
      Measure.integral_comp_inv_smul_of_nonneg volume G hr.le,
      finrank_euclideanSpace_fin, smul_eq_mul]
    simp_rw [hG_eq]
    rw [integral_const_mul, ← mul_assoc, Opens.coe_top, Measure.restrict_univ]
    congr 1; conv_lhs => rw [(Nat.sub_add_cancel hn).symm, pow_succ]
    exact mul_inv_cancel_right₀ hr.ne' (r ^ (n - 1))
  have hv_top_eq := (hasSymmDeriv_iff_testFunction.1 hv_top).2.2 ψ j k
  have hincl_top : MeasurableEmbedding (Set.inclusion hsub_top) :=
    measurableEmbedding_inclusion Ω.isOpen.measurableSet hsub_top
  have hrhs_eq :
      ∫ᵛ w : (⊤ : Opens (EuclideanSpace ℝ (Fin n))), ψ w
        ∂[ContinuousLinearMap.mul ℝ ℝ; (Ev.map (Set.inclusion hsub_top)).matrixEntry j k] =
      ∫ᵛ y : Ω', φ y ∂[ContinuousLinearMap.mul ℝ ℝ; (Ev.map incl).matrixEntry j k] := by
    rw [VectorMeasure.matrixEntry_map, VectorMeasure.matrixEntry_map,
      hincl.integral_map_vectorMeasure]
    exact hincl_top.integral_map_vectorMeasure (f := fun w : (⊤ : Opens _) ↦ ψ w)
  rw [hrhs_eq] at hv_top_eq
  change (1 / 2 : ℝ) * _ = -∫ᵛ y : Ω', φ y ∂[ContinuousLinearMap.mul ℝ ℝ;
    ((r ^ (n - 1 : ℕ)) • Ev.map incl).matrixEntry j k]
  rw [hlhs_univ, VectorMeasure.matrixEntry_smul, VectorMeasure.integral_smul_vectorMeasure_mul,
    mul_left_comm (1 / 2 : ℝ) (r ^ (n - 1 : ℕ)), hv_top_eq, mul_neg]

/-- **Variation scaling under `affineHomeo` (`prop:bd-affine-change`).** -/
theorem variation_smul_map_affine (hn : 1 ≤ n) (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 < r)
    {Ω Ω' : Opens (EuclideanSpace ℝ (Fin n))}
    (hsub : affineHomeo x₀ r hr '' (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω')
    (Ev : VectorMeasure Ω (Matrix (Fin n) (Fin n) ℝ)) {s : Set Ω} (hs : MeasurableSet s) :
    (((r ^ (n - 1 : ℕ)) •
        Ev.map (fun z : Ω ↦ ⟨affineHomeo x₀ r hr z.val, hsub ⟨z.val, z.property, rfl⟩⟩)).variation
      ((fun z : Ω ↦ (⟨affineHomeo x₀ r hr z.val, hsub ⟨z.val, z.property, rfl⟩⟩ : Ω')) '' s)) =
      ENNReal.ofReal (r ^ ((n : ℤ) - 1)) * Ev.variation s := by
  let incl : Ω → Ω' := fun z ↦ ⟨affineHomeo x₀ r hr z.val, hsub ⟨z.val, z.property, rfl⟩⟩
  have hincl : MeasurableEmbedding incl := measurableEmbedding_affineIncl x₀ r hr hsub
  have hsmul : ((r ^ (n - 1 : ℕ)) • Ev.map incl).variation =
      ‖r ^ (n - 1 : ℕ)‖₊ • (Ev.map incl).variation := VectorMeasure.variation_smul
  have hpow : r ^ (n - 1 : ℕ) = r ^ ((n : ℤ) - 1) := by
    rw [← zpow_natCast, Nat.cast_sub hn, Nat.cast_one]
  change ((r ^ (n - 1 : ℕ)) • Ev.map incl).variation (incl '' s) = _
  rw [hsmul, hincl.variation_map, smul_apply, ENNReal.smul_def, smul_eq_mul,
    Measure.map_apply hincl.measurable (hincl.measurableSet_image.2 hs),
    Set.preimage_image_eq _ hincl.injective, ← eNorm_eq_nnNorm,
    Real.eNorm_eq_ofReal (pow_nonneg hr.le _), hpow]

end AffineChange

end MeasureTheory
