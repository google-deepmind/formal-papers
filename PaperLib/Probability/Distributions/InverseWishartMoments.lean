module

public import TauCeti.Probability.Distributions.MatrixNormal.Basic
public import TauCeti.Probability.Distributions.Wishart.Inverse.Moments

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic
import TauCeti.LinearAlgebra.Matrix.Cholesky.Coordinates
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Integrable
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Wishart.Agreement
import TauCeti.Probability.Distributions.Wishart.Bartlett

/-!
# Second and Trace Moments of Inverse-Wishart Distributions

Exact first and second entrywise and trace moments, sharp degree-of-freedom integrability
thresholds, and standard matrix-normal sample-Gram corollaries for the real inverse-Wishart
family `TauCeti.Probability.inverseWishartMeasure ν S` on
`selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)`, proved under standard Lean axioms.

## Main declarations

* First trace moment & sharp `p + 1 < ν` threshold: `integrable_trace_inverseWishartMeasure`,
  `integral_trace_inverseWishartMeasure`, `integral_trace_inverseWishartMeasure_one`,
  `not_integrable_trace_inverseWishartMeasure`.
* Second-moment integrability & sharp `p + 3 < ν` threshold:
  `integrable_mul_coe_apply_inverseWishartMeasure`,
  `integrable_sq_coe_apply_inverseWishartMeasure`, `integrable_trace_sq_inverseWishartMeasure`,
  `integrable_sq_trace_inverseWishartMeasure`,
  `not_integrable_sq_coe_apply_diag_inverseWishartMeasure`,
  `not_integrable_trace_sq_inverseWishartMeasure`,
  `not_integrable_sq_trace_inverseWishartMeasure`.
* Standard-scale & general-scale second moments:
  `integral_sq_coe_apply_diag_inverseWishartMeasure_one`,
  `integral_sq_coe_apply_offDiag_inverseWishartMeasure_one`,
  `integral_mul_coe_apply_diag_inverseWishartMeasure_one`,
  `integral_trace_sq_inverseWishartMeasure`, `integral_sq_trace_inverseWishartMeasure`,
  `integral_trace_sq_inverseWishartMeasure_one`, `integral_sq_trace_inverseWishartMeasure_one`.
* Matrix-normal inverted sample-Gram corollaries & witness:
  `HasLaw.integral_trace_inv_mul_transpose_matrixNormal_zero_one`,
  `HasLaw.integral_trace_sq_inv_mul_transpose_matrixNormal_zero_one`,
  `HasLaw.integral_sq_trace_inv_mul_transpose_matrixNormal_zero_one`,
  `HasLaw.not_integrable_trace_inv_mul_transpose_matrixNormal_zero_one`,
  `HasLaw.not_integrable_trace_sq_inv_mul_transpose_matrixNormal_zero_one`,
  `HasLaw.not_integrable_sq_trace_inv_mul_transpose_matrixNormal_zero_one`,
  `inverseWishartMoments_fin_two_six_witness`.

## References

* Karthik Duraisamy, *Finite Sample Analysis and Bounds of Generalization Error of Gradient
  Descent in In-Context Linear Regression*, arXiv:2405.02462 (2024) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

namespace ProbabilityTheory

private abbrev SymMat (p : ℕ) := selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)

/-! ### Internal congruence helpers -/

private theorem iw_eq_map_congr {p : ℕ} {ν : ℝ} {S : Matrix (Fin p) (Fin p) ℝ}
    {C : Matrix.GeneralLinearGroup (Fin p) ℝ}
    (hC : (C : Matrix (Fin p) (Fin p) ℝ) * (C : Matrix (Fin p) (Fin p) ℝ)ᵀ = S) :
    TauCeti.Probability.inverseWishartMeasure ν S =
      (TauCeti.Probability.inverseWishartMeasure ν (1 : Matrix (Fin p) (Fin p) ℝ)).map
        (Matrix.GeneralLinearGroup.symmetricCongruence C) := by
  rw [TauCeti.Probability.map_symmetricCongruence_inverseWishartMeasure, Matrix.mul_one, hC]

private theorem integral_orthogonal_iw_one {p : ℕ} {ν : ℝ}
    {C : Matrix.GeneralLinearGroup (Fin p) ℝ}
    (hC : (C : Matrix (Fin p) (Fin p) ℝ) * (C : Matrix (Fin p) (Fin p) ℝ)ᵀ = 1)
    {f : SymMat p → ℝ} (hf : Measurable f) :
    (∫ B : SymMat p, f (Matrix.GeneralLinearGroup.symmetricCongruence C B)
        ∂TauCeti.Probability.inverseWishartMeasure ν 1) =
      ∫ B : SymMat p, f B ∂TauCeti.Probability.inverseWishartMeasure ν 1 := by
  have hm := integral_map
    (μ := TauCeti.Probability.inverseWishartMeasure ν (1 : Matrix (Fin p) (Fin p) ℝ))
    (φ := Matrix.GeneralLinearGroup.symmetricCongruence C) (f := f)
    (Matrix.GeneralLinearGroup.symmetricCongruence C).continuous.measurable.aemeasurable
    hf.aestronglyMeasurable
  rw [← iw_eq_map_congr hC] at hm
  exact hm.symm

private theorem coe_congr_swap_apply {p : ℕ} (i j a b : Fin p) (B : SymMat p) :
    (Matrix.GeneralLinearGroup.symmetricCongruence (Matrix.GeneralLinearGroup.swap ℝ i j) B :
        Matrix (Fin p) (Fin p) ℝ) a b =
      (B : Matrix (Fin p) (Fin p) ℝ) (Equiv.swap i j a) (Equiv.swap i j b) := by
  rw [Matrix.GeneralLinearGroup.coe_symmetricCongruence_apply,
    Matrix.GeneralLinearGroup.val_swap, Matrix.transpose_swap, Matrix.swap,
    PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  simp

private theorem diagonal_sign_mul_self {p : ℕ} (k : Fin p) :
    (Matrix.diagonal fun j : Fin p ↦ if j = k then (-1 : ℝ) else 1) *
      (Matrix.diagonal fun j : Fin p ↦ if j = k then (-1 : ℝ) else 1) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact congrArg Matrix.diagonal (by funext j; by_cases h : j = k <;> simp [h])

private def signCongruence {p : ℕ} (k : Fin p) : Matrix.GeneralLinearGroup (Fin p) ℝ :=
  ⟨Matrix.diagonal fun j ↦ if j = k then -1 else 1,
    Matrix.diagonal fun j ↦ if j = k then -1 else 1,
    diagonal_sign_mul_self k, diagonal_sign_mul_self k⟩

private theorem coe_signCongruence {p : ℕ} (k : Fin p) :
    (signCongruence k : Matrix (Fin p) (Fin p) ℝ) =
      Matrix.diagonal fun j ↦ if j = k then -1 else 1 := rfl

private theorem signCongruence_mul_transpose {p : ℕ} (k : Fin p) :
    (signCongruence k : Matrix (Fin p) (Fin p) ℝ) *
      (signCongruence k : Matrix (Fin p) (Fin p) ℝ)ᵀ = 1 := by
  rw [coe_signCongruence, Matrix.diagonal_transpose]; exact diagonal_sign_mul_self k

private theorem coe_congr_sign_apply {p : ℕ} (k a b : Fin p) (B : SymMat p) :
    (Matrix.GeneralLinearGroup.symmetricCongruence (signCongruence k) B :
        Matrix (Fin p) (Fin p) ℝ) a b =
      (if a = k then -1 else 1) * (B : Matrix (Fin p) (Fin p) ℝ) a b *
        (if b = k then -1 else 1) := by
  rw [Matrix.GeneralLinearGroup.coe_symmetricCongruence_apply, coe_signCongruence,
    Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]

private theorem map_coe_apply_diag_iw {p : ℕ} {ν : ℝ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (hν : (p : ℝ) - 1 < ν) (i : Fin p) :
    (TauCeti.Probability.inverseWishartMeasure ν S).map
        (fun B : SymMat p ↦ (B : Matrix (Fin p) (Fin p) ℝ) i i) =
      (TauCeti.Probability.inverseGammaMeasure ((ν - (p : ℝ) + 1) / 2) (1 / 2)).map
        (fun x : ℝ ↦ S i i * x) := by
  obtain ⟨C, j, hC, hzero⟩ := hS.exists_generalLinearGroup_mul_transpose_eq_and_apply_eq_zero i
  have hSii : S i i = (C : Matrix (Fin p) (Fin p) ℝ) i j ^ 2 := by
    have h := congrFun (congrFun hC i) i
    rw [Matrix.mul_apply, Finset.sum_eq_single j] at h
    · rw [Matrix.transpose_apply, ← sq] at h; exact h.symm
    · intro a _ haj; rw [hzero a haj, zero_mul]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  have hrow : ∀ B : SymMat p,
      (Matrix.GeneralLinearGroup.symmetricCongruence C B : Matrix (Fin p) (Fin p) ℝ) i i =
        S i i * (B : Matrix (Fin p) (Fin p) ℝ) j j := fun B ↦ by
    rw [Matrix.GeneralLinearGroup.coe_symmetricCongruence_apply, Matrix.mul_apply,
      Finset.sum_eq_single j]
    · rw [Matrix.transpose_apply, Matrix.mul_apply, Finset.sum_eq_single j]
      · rw [hSii]; ring
      · intro a _ haj; rw [hzero a haj, zero_mul]
      · exact fun hj ↦ absurd (Finset.mem_univ j) hj
    · intro a _ haj; rw [Matrix.transpose_apply, hzero a haj, mul_zero]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  rw [iw_eq_map_congr hC, Measure.map_map (selfAdjoint.measurable_coe_apply i i)
    (Matrix.GeneralLinearGroup.symmetricCongruence C).continuous.measurable,
    show ((fun B : SymMat p ↦ (B : Matrix (Fin p) (Fin p) ℝ) i i) ∘
      Matrix.GeneralLinearGroup.symmetricCongruence C) =
      (fun x : ℝ ↦ S i i * x) ∘ (fun B : SymMat p ↦ (B : Matrix (Fin p) (Fin p) ℝ) j j) from
      funext hrow,
    ← Measure.map_map (by fun_prop) (selfAdjoint.measurable_coe_apply j j),
    TauCeti.Probability.map_coe_apply_inverseWishartMeasure_one hν j]

/-! ### 1. First trace moment and sharp threshold -/

/-- The trace `B ↦ B.trace` is integrable under `inverseWishartMeasure ν S` for positive-definite
`S` and `p + 1 < ν`. -/
theorem integrable_trace_inverseWishartMeasure {p : ℕ} {ν : ℝ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (hν : (p : ℝ) + 1 < ν) :
    Integrable (fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        (B : Matrix (Fin p) (Fin p) ℝ).trace)
      (TauCeti.Probability.inverseWishartMeasure ν S) := by
  have hentry := TauCeti.integrable_iff_integrable_coe_apply.1
    (TauCeti.Probability.integrable_id_inverseWishartMeasure hS hν)
  simpa only [Matrix.trace, Matrix.diag_apply] using
    integrable_finsetSum Finset.univ fun i _ ↦ hentry i i

/-- **First trace moment of an inverse-Wishart distribution.** For positive-definite `S` and
`p + 1 < ν`, `∫ B, B.trace ∂inverseWishartMeasure ν S = S.trace / (ν - p - 1)`. -/
theorem integral_trace_inverseWishartMeasure {p : ℕ} {ν : ℝ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (hν : (p : ℝ) + 1 < ν) :
    ∫ B, (B : Matrix (Fin p) (Fin p) ℝ).trace
        ∂TauCeti.Probability.inverseWishartMeasure ν S = S.trace / (ν - (p : ℝ) - 1) := by
  let trCLM : SymMat p →L[ℝ] ℝ :=
    ((Matrix.traceLinearMap (Fin p) ℝ ℝ).comp (Submodule.subtype _)).toContinuousLinearMap
  have hcomm := trCLM.integral_comp_comm
    (TauCeti.Probability.integrable_id_inverseWishartMeasure hS hν)
  rw [TauCeti.Probability.integral_id_inverseWishartMeasure hS hν] at hcomm
  simpa [trCLM, div_eq_inv_mul] using hcomm

/-- At standard scale `S = 1` and `p + 1 < ν`, `∫ B, B.trace ∂inverseWishartMeasure ν 1 =`
`p / (ν - p - 1)`. -/
theorem integral_trace_inverseWishartMeasure_one {p : ℕ} {ν : ℝ} (hν : (p : ℝ) + 1 < ν) :
    ∫ B, (B : Matrix (Fin p) (Fin p) ℝ).trace
        ∂TauCeti.Probability.inverseWishartMeasure ν (1 : Matrix (Fin p) (Fin p) ℝ) =
      (p : ℝ) / (ν - (p : ℝ) - 1) := by
  simpa [Matrix.trace_one] using integral_trace_inverseWishartMeasure Matrix.PosDef.one hν

/-- **Sharpness of `p + 1 < ν` for `B.trace`.** For `0 < p`, positive-definite `S`, and
`p - 1 < ν ≤ p + 1`, `B.trace` is not integrable under `inverseWishartMeasure ν S`. -/
theorem not_integrable_trace_inverseWishartMeasure {p : ℕ} {ν : ℝ}
    {S : Matrix (Fin p) (Fin p) ℝ} (hp : 0 < p) (hS : S.PosDef)
    (hν : (p : ℝ) - 1 < ν) (hν' : ν ≤ (p : ℝ) + 1) :
    ¬ Integrable (fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        (B : Matrix (Fin p) (Fin p) ℝ).trace)
      (TauCeti.Probability.inverseWishartMeasure ν S) := by
  intro hint
  let i₀ : Fin p := ⟨0, hp⟩
  have hdiag : Integrable (fun B : SymMat p ↦ (B : Matrix (Fin p) (Fin p) ℝ) i₀ i₀)
      (TauCeti.Probability.inverseWishartMeasure ν S) := by
    refine hint.mono' (selfAdjoint.measurable_coe_apply i₀ i₀).aestronglyMeasurable ?_
    filter_upwards [TauCeti.Probability.ae_posDef_inverseWishartMeasure ν S] with B hB
    simp only [Real.norm_of_nonneg hB.posSemidef.diag_nonneg, Matrix.trace, Matrix.diag_apply]
    exact Finset.single_le_sum (f := fun i : Fin p ↦ (B : Matrix (Fin p) (Fin p) ℝ) i i)
      (fun _ _ ↦ hB.posSemidef.diag_nonneg) (Finset.mem_univ i₀)
  have hmap : Integrable id
      ((TauCeti.Probability.inverseWishartMeasure ν S).map
        (fun B : SymMat p ↦ (B : Matrix (Fin p) (Fin p) ℝ) i₀ i₀)) :=
    (integrable_map_measure aestronglyMeasurable_id
      (selfAdjoint.measurable_coe_apply i₀ i₀).aemeasurable).2 hdiag
  rw [map_coe_apply_diag_iw hS hν i₀, integrable_map_measure aestronglyMeasurable_id
    (by fun_prop)] at hmap
  have hgamma : Integrable id
      (TauCeti.Probability.inverseGammaMeasure ((ν - (p : ℝ) + 1) / 2) (1 / 2)) :=
    (hmap.const_mul (S i₀ i₀)⁻¹).congr
      (Filter.Eventually.of_forall fun x ↦ by dsimp; field_simp [hS.diag_pos.ne'])
  exact TauCeti.Probability.not_integrable_id_inverseGammaMeasure (by linarith) (by norm_num)
    (by linarith) hgamma

/-! ### 2. Second-moment integrability and sharp threshold -/

private theorem integrable_sq_iw_one {p : ℕ} {ν : ℝ} (hν : (p : ℝ) + 3 < ν) (i j : Fin p) :
    Integrable (fun B : SymMat p ↦ ((B : Matrix (Fin p) (Fin p) ℝ) i j) ^ 2)
      (TauCeti.Probability.inverseWishartMeasure ν 1) := by
  have hdiag : ∀ k : Fin p, Integrable (fun B : SymMat p ↦
      ((B : Matrix (Fin p) (Fin p) ℝ) k k) ^ 2)
      (TauCeti.Probability.inverseWishartMeasure ν 1) := fun k ↦ by
    have hint : Integrable (fun x : ℝ ↦ x ^ 2)
        (TauCeti.Probability.inverseGammaMeasure ((ν - (p : ℝ) + 1) / 2) (1 / 2)) :=
      (TauCeti.Probability.integrable_pow_inverseGammaMeasure_iff
        (by linarith) (by norm_num) 2).2 (by norm_num; linarith)
    rw [← TauCeti.Probability.map_coe_apply_inverseWishartMeasure_one (by linarith) k] at hint
    exact (integrable_map_measure (measurable_id.pow_const 2).aestronglyMeasurable
      (selfAdjoint.measurable_coe_apply k k).aemeasurable).1 hint
  refine Integrable.mono' (((hdiag i).add (hdiag j)).div_const 2)
    ((selfAdjoint.measurable_coe_apply i j).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [TauCeti.Probability.ae_posDef_inverseWishartMeasure ν
    (1 : Matrix (Fin p) (Fin p) ℝ)] with B hB
  have hcs : ((B : Matrix (Fin p) (Fin p) ℝ) i j) ^ 2 ≤
      (B : Matrix (Fin p) (Fin p) ℝ) i i * (B : Matrix (Fin p) (Fin p) ℝ) j j := by
    simpa [RCLike.normSq_apply, sq] using hB.posSemidef.normSq_le i j
  simp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg ((B : Matrix (Fin p) (Fin p) ℝ) i i -
    (B : Matrix (Fin p) (Fin p) ℝ) j j)]

private theorem integrable_mul_iw_one {p : ℕ} {ν : ℝ} (hν : (p : ℝ) + 3 < ν)
    (i j k l : Fin p) :
    Integrable (fun B : SymMat p ↦
        (B : Matrix (Fin p) (Fin p) ℝ) i j * (B : Matrix (Fin p) (Fin p) ℝ) k l)
      (TauCeti.Probability.inverseWishartMeasure ν 1) := by
  refine Integrable.mono'
    (((integrable_sq_iw_one hν i j).add (integrable_sq_iw_one hν k l)).div_const 2)
    ((selfAdjoint.measurable_coe_apply i j).mul
      (selfAdjoint.measurable_coe_apply k l)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun B ↦ ?_)
  simp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_abs ((B : Matrix (Fin p) (Fin p) ℝ) i j),
    sq_abs ((B : Matrix (Fin p) (Fin p) ℝ) k l),
    sq_nonneg (|(B : Matrix (Fin p) (Fin p) ℝ) i j| -
      |(B : Matrix (Fin p) (Fin p) ℝ) k l|)]

/-- Above `p + 3 < ν`, every pairwise entry product `B i j * B k l` is integrable under
`inverseWishartMeasure ν S` for positive-definite `S`. -/
theorem integrable_mul_coe_apply_inverseWishartMeasure {p : ℕ} {ν : ℝ}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) (hν : (p : ℝ) + 3 < ν) (i j k l : Fin p) :
    Integrable (fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        (B : Matrix (Fin p) (Fin p) ℝ) i j * (B : Matrix (Fin p) (Fin p) ℝ) k l)
      (TauCeti.Probability.inverseWishartMeasure ν S) := by
  obtain ⟨C, hC⟩ := hS.exists_generalLinearGroup_mul_transpose_eq
  have hm : Measurable fun B : SymMat p ↦
      (B : Matrix (Fin p) (Fin p) ℝ) i j * (B : Matrix (Fin p) (Fin p) ℝ) k l :=
    (selfAdjoint.measurable_coe_apply i j).mul (selfAdjoint.measurable_coe_apply k l)
  rw [iw_eq_map_congr hC]
  refine (integrable_map_measure hm.aestronglyMeasurable
    (Matrix.GeneralLinearGroup.symmetricCongruence C).continuous.measurable.aemeasurable).2 ?_
  set M : Matrix (Fin p) (Fin p) ℝ := (C : Matrix (Fin p) (Fin p) ℝ)
  have hexpand : ((fun B : SymMat p ↦
        (B : Matrix (Fin p) (Fin p) ℝ) i j * (B : Matrix (Fin p) (Fin p) ℝ) k l) ∘
        Matrix.GeneralLinearGroup.symmetricCongruence C) =
      fun B : SymMat p ↦ ∑ d : Fin p, ∑ c : Fin p, ∑ b : Fin p, ∑ a : Fin p,
        (M i a * M j b * M k c * M l d) *
          ((B : Matrix (Fin p) (Fin p) ℝ) a b * (B : Matrix (Fin p) (Fin p) ℝ) c d) := by
    funext B
    simp only [Function.comp_apply, Matrix.GeneralLinearGroup.coe_symmetricCongruence_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by dsimp only [M]; ring
  rw [hexpand]
  exact integrable_finsetSum _ fun d _ ↦ integrable_finsetSum _ fun c _ ↦
    integrable_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun a _ ↦
      (integrable_mul_iw_one hν a b c d).const_mul _

/-- Above `p + 3 < ν`, every squared entry `(B i j) ^ 2` is integrable under
`inverseWishartMeasure ν S` for positive-definite `S`. -/
theorem integrable_sq_coe_apply_inverseWishartMeasure {p : ℕ} {ν : ℝ}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) (hν : (p : ℝ) + 3 < ν) (i j : Fin p) :
    Integrable (fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        ((B : Matrix (Fin p) (Fin p) ℝ) i j) ^ 2)
      (TauCeti.Probability.inverseWishartMeasure ν S) := by
  simpa only [sq] using integrable_mul_coe_apply_inverseWishartMeasure hS hν i j i j

/-- Above `p + 3 < ν`, `(B * B).trace` is integrable under `inverseWishartMeasure ν S` for
positive-definite `S`. -/
theorem integrable_trace_sq_inverseWishartMeasure {p : ℕ} {ν : ℝ}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) (hν : (p : ℝ) + 3 < ν) :
    Integrable (fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        ((B : Matrix (Fin p) (Fin p) ℝ) * (B : Matrix (Fin p) (Fin p) ℝ)).trace)
      (TauCeti.Probability.inverseWishartMeasure ν S) := by
  simpa only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply] using
    integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      integrable_mul_coe_apply_inverseWishartMeasure hS hν i j j i

/-- Above `p + 3 < ν`, `B.trace ^ 2` is integrable under `inverseWishartMeasure ν S` for
positive-definite `S`. -/
theorem integrable_sq_trace_inverseWishartMeasure {p : ℕ} {ν : ℝ}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) (hν : (p : ℝ) + 3 < ν) :
    Integrable (fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        ((B : Matrix (Fin p) (Fin p) ℝ).trace) ^ 2)
      (TauCeti.Probability.inverseWishartMeasure ν S) := by
  have hexpand : (fun B : SymMat p ↦ ((B : Matrix (Fin p) (Fin p) ℝ).trace) ^ 2) =
      fun B : SymMat p ↦ ∑ i : Fin p, ∑ j : Fin p,
        (B : Matrix (Fin p) (Fin p) ℝ) i i * (B : Matrix (Fin p) (Fin p) ℝ) j j := by
    funext B; simp [Matrix.trace, sq, Finset.sum_mul_sum]
  rw [hexpand]
  exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      integrable_mul_coe_apply_inverseWishartMeasure hS hν i i j j

/-- **Sharpness of `p + 3 < ν` for diagonal second moments.** For positive-definite `S`,
`p - 1 < ν ≤ p + 3`, and `i : Fin p`, `(B i i) ^ 2` is not integrable under
`inverseWishartMeasure ν S`. -/
theorem not_integrable_sq_coe_apply_diag_inverseWishartMeasure {p : ℕ} {ν : ℝ}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    (hν : (p : ℝ) - 1 < ν) (hν' : ν ≤ (p : ℝ) + 3) (i : Fin p) :
    ¬ Integrable (fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        ((B : Matrix (Fin p) (Fin p) ℝ) i i) ^ 2)
      (TauCeti.Probability.inverseWishartMeasure ν S) := by
  intro hint
  have hmap : Integrable (fun x : ℝ ↦ x ^ 2)
      ((TauCeti.Probability.inverseWishartMeasure ν S).map
        (fun B : SymMat p ↦ (B : Matrix (Fin p) (Fin p) ℝ) i i)) :=
    (integrable_map_measure (continuous_pow 2).measurable.aestronglyMeasurable
      (selfAdjoint.measurable_coe_apply i i).aemeasurable).2 hint
  rw [map_coe_apply_diag_iw hS hν i,
    integrable_map_measure (continuous_pow 2).measurable.aestronglyMeasurable (by fun_prop)] at hmap
  have hSii : (S i i) ^ 2 ≠ 0 := pow_ne_zero 2 hS.diag_pos.ne'
  have hgamma : Integrable (fun x : ℝ ↦ x ^ 2)
      (TauCeti.Probability.inverseGammaMeasure ((ν - (p : ℝ) + 1) / 2) (1 / 2)) :=
    (hmap.const_mul ((S i i) ^ 2)⁻¹).congr
      (Filter.Eventually.of_forall fun x ↦ by dsimp; field_simp [hS.diag_pos.ne'])
  exact TauCeti.Probability.not_integrable_sq_inverseGammaMeasure (by linarith) (by norm_num)
    (by linarith) hgamma

/-- **Sharpness of `p + 3 < ν` for `(B * B).trace`.** For `0 < p`, positive-definite `S`, and
`p - 1 < ν ≤ p + 3`, `(B * B).trace` is not integrable under `inverseWishartMeasure ν S`. -/
theorem not_integrable_trace_sq_inverseWishartMeasure {p : ℕ} {ν : ℝ}
    {S : Matrix (Fin p) (Fin p) ℝ} (hp : 0 < p) (hS : S.PosDef)
    (hν : (p : ℝ) - 1 < ν) (hν' : ν ≤ (p : ℝ) + 3) :
    ¬ Integrable (fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        ((B : Matrix (Fin p) (Fin p) ℝ) * (B : Matrix (Fin p) (Fin p) ℝ)).trace)
      (TauCeti.Probability.inverseWishartMeasure ν S) := by
  intro hint
  let i₀ : Fin p := ⟨0, hp⟩
  refine not_integrable_sq_coe_apply_diag_inverseWishartMeasure hS hν hν' i₀
    (hint.mono' ((selfAdjoint.measurable_coe_apply i₀ i₀).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun B ↦ ?_))
  have htr : ((B : Matrix (Fin p) (Fin p) ℝ) * (B : Matrix (Fin p) (Fin p) ℝ)).trace =
      ∑ k : Fin p, ∑ l : Fin p, ((B : Matrix (Fin p) (Fin p) ℝ) k l) ^ 2 := by
    simp [Matrix.trace, Matrix.mul_apply, selfAdjoint.coe_apply_comm, sq]
  rw [Real.norm_of_nonneg (sq_nonneg _), htr]
  exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)).trans
    (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i₀))

/-- **Sharpness of `p + 3 < ν` for `B.trace ^ 2`.** For `0 < p`, positive-definite `S`, and
`p - 1 < ν ≤ p + 3`, `B.trace ^ 2` is not integrable under `inverseWishartMeasure ν S`. -/
theorem not_integrable_sq_trace_inverseWishartMeasure {p : ℕ} {ν : ℝ}
    {S : Matrix (Fin p) (Fin p) ℝ} (hp : 0 < p) (hS : S.PosDef)
    (hν : (p : ℝ) - 1 < ν) (hν' : ν ≤ (p : ℝ) + 3) :
    ¬ Integrable (fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        ((B : Matrix (Fin p) (Fin p) ℝ).trace) ^ 2)
      (TauCeti.Probability.inverseWishartMeasure ν S) := by
  intro hint
  let i₀ : Fin p := ⟨0, hp⟩
  refine not_integrable_sq_coe_apply_diag_inverseWishartMeasure hS hν hν' i₀
    (hint.mono' ((selfAdjoint.measurable_coe_apply i₀ i₀).pow_const 2).aestronglyMeasurable ?_)
  filter_upwards [TauCeti.Probability.ae_posDef_inverseWishartMeasure ν S] with B hB
  simp only [Real.norm_of_nonneg (sq_nonneg _), Matrix.trace, Matrix.diag_apply]
  exact pow_le_pow_left₀ hB.posSemidef.diag_nonneg
    (Finset.single_le_sum (f := fun i : Fin p ↦ (B : Matrix (Fin p) (Fin p) ℝ) i i)
      (fun _ _ ↦ hB.posSemidef.diag_nonneg) (Finset.mem_univ i₀)) 2

/-! ### 3. Entrywise and trace second moments -/

/-- **Second moment of a diagonal entry at standard scale.** For `p + 3 < ν` and `i : Fin p`,
`∫ B, (B i i) ^ 2 ∂inverseWishartMeasure ν 1 = 1 / ((ν - p - 1) * (ν - p - 3))`. -/
theorem integral_sq_coe_apply_diag_inverseWishartMeasure_one {p : ℕ} {ν : ℝ}
    (hν : (p : ℝ) + 3 < ν) (i : Fin p) :
    ∫ B, ((B : Matrix (Fin p) (Fin p) ℝ) i i) ^ 2
        ∂TauCeti.Probability.inverseWishartMeasure ν (1 : Matrix (Fin p) (Fin p) ℝ) =
      1 / ((ν - (p : ℝ) - 1) * (ν - (p : ℝ) - 3)) := by
  have hmap := integral_map
    (μ := TauCeti.Probability.inverseWishartMeasure ν (1 : Matrix (Fin p) (Fin p) ℝ))
    (φ := fun B : SymMat p ↦ (B : Matrix (Fin p) (Fin p) ℝ) i i) (f := fun x : ℝ ↦ x ^ 2)
    (selfAdjoint.measurable_coe_apply i i).aemeasurable (by fun_prop)
  rw [TauCeti.Probability.map_coe_apply_inverseWishartMeasure_one (by linarith) i] at hmap
  rw [← hmap, TauCeti.Probability.integral_sq_inverseGammaMeasure (by norm_num) (by linarith),
    show (ν - (p : ℝ) + 1) / 2 - 1 = (ν - (p : ℝ) - 1) / 2 by ring,
    show (ν - (p : ℝ) + 1) / 2 - 2 = (ν - (p : ℝ) - 3) / 2 by ring]
  have h1 : ν - (p : ℝ) - 1 ≠ 0 := by linarith
  have h3 : ν - (p : ℝ) - 3 ≠ 0 := by linarith
  field_simp [h1, h3]

private theorem inv_coe_lowerTriangleGram_apply_last_castSucc {q : ℕ}
    {x : TauCeti.lowerTriangle (q + 1) → ℝ} (hx : x ∈ TauCeti.posDiagLowerRegion (q + 1))
    (j₀ : Fin q) :
    ((TauCeti.lowerTriangleGram (q + 1) x : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)⁻¹)
        (Fin.last q) j₀.castSucc =
      -(x ⟨(Fin.last q, Fin.last q), le_rfl⟩ ^ 2)⁻¹ *
        ∑ k : Fin q, x ⟨(Fin.last q, k.castSucc), Fin.le_last _⟩ *
          (TauCeti.lowerTriangleMatrix q (fun ij ↦ x ⟨(ij.val.1.castSucc, ij.val.2.castSucc),
            Fin.castSucc_le_castSucc_iff.2 ij.property⟩))⁻¹ k j₀ := by
  set x₀ : TauCeti.lowerTriangle q → ℝ := fun ij ↦
    x ⟨(ij.val.1.castSucc, ij.val.2.castSucc), Fin.castSucc_le_castSucc_iff.2 ij.property⟩
  set L := TauCeti.lowerTriangleMatrix (q + 1) x with hLdef
  set L₀ := TauCeti.lowerTriangleMatrix q x₀ with hL₀def
  have htri : L.IsLowerTriangular := TauCeti.isLowerTriangular_lowerTriangleMatrix x
  have hpos : ∀ i : Fin (q + 1), 0 < L i i := fun i ↦ by
    rw [hLdef, TauCeti.lowerTriangleMatrix_apply_of_le x le_rfl]
    exact (TauCeti.mem_posDiagLowerRegion _).1 hx i
  have hdet : IsUnit L.det := by
    rw [Matrix.det_of_isLowerTriangular L htri, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦ (hpos i).ne'
  have hdet₀ : IsUnit L₀.det := by
    rw [Matrix.det_of_isLowerTriangular L₀ (TauCeti.isLowerTriangular_lowerTriangleMatrix x₀),
      isUnit_iff_ne_zero]
    refine Finset.prod_ne_zero_iff.2 fun i _ ↦ ?_
    rw [hL₀def, TauCeti.lowerTriangleMatrix_apply_of_le x₀ le_rfl]
    exact ((TauCeti.mem_posDiagLowerRegion _).1 hx i.castSucc).ne'
  have hinvtri : L⁻¹.IsLowerTriangular := by
    let _ : Invertible L := Matrix.invertibleOfIsUnitDet L hdet
    exact Matrix.blockTriangular_inv_of_blockTriangular htri
  have hinv_last : L⁻¹ (Fin.last q) (Fin.last q) = (L (Fin.last q) (Fin.last q))⁻¹ := by
    have h := congrFun (congrFun (Matrix.nonsing_inv_mul L hdet) (Fin.last q)) (Fin.last q)
    rw [Matrix.mul_apply_diag_of_isLowerTriangular hinvtri htri, Matrix.one_apply_eq] at h
    exact eq_inv_of_mul_eq_one_left h
  let N : Matrix (Fin q) (Fin q) ℝ := Matrix.of fun a b ↦ L⁻¹ a.castSucc b.castSucc
  have hL₀N : L₀ * N = 1 := by
    ext a b
    have h := congrFun (congrFun (Matrix.mul_nonsing_inv L hdet) a.castSucc) b.castSucc
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc,
      htri (by simp [Fin.castSucc_lt_last a]), zero_mul, add_zero,
      show (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) a.castSucc b.castSucc =
        (1 : Matrix (Fin q) (Fin q) ℝ) a b by simp [Matrix.one_apply, Fin.castSucc_inj]] at h
    have hsub : ∀ k : Fin q, L a.castSucc k.castSucc = L₀ a k := fun k ↦ by
      rw [hLdef, hL₀def]
      by_cases hka : k ≤ a
      · rw [TauCeti.lowerTriangleMatrix_apply_of_le x (Fin.castSucc_le_castSucc_iff.2 hka),
          TauCeti.lowerTriangleMatrix_apply_of_le x₀ hka]
      · rw [TauCeti.lowerTriangleMatrix_apply_of_lt x
            (Fin.castSucc_lt_castSucc_iff.2 (not_le.1 hka)),
          TauCeti.lowerTriangleMatrix_apply_of_lt x₀ (not_le.1 hka)]
    simpa [N, Matrix.mul_apply, hsub] using h
  have hN_eq : N = L₀⁻¹ :=
    calc N = L₀⁻¹ * (L₀ * N) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul L₀ hdet₀, Matrix.one_mul]
      _ = L₀⁻¹ := by rw [hL₀N, Matrix.mul_one]
  have hrow := congrFun (congrFun (Matrix.mul_nonsing_inv L hdet) (Fin.last q)) j₀.castSucc
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc,
    Matrix.one_apply_ne (Fin.castSucc_ne_last j₀).symm] at hrow
  have hlast_row : L⁻¹ (Fin.last q) j₀.castSucc = -(L (Fin.last q) (Fin.last q))⁻¹ *
      ∑ k : Fin q, x ⟨(Fin.last q, k.castSucc), Fin.le_last _⟩ * L₀⁻¹ k j₀ := by
    have hsum : (∑ k : Fin q, L (Fin.last q) k.castSucc * L⁻¹ k.castSucc j₀.castSucc) =
        ∑ k : Fin q, x ⟨(Fin.last q, k.castSucc), Fin.le_last _⟩ * L₀⁻¹ k j₀ :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [hLdef, TauCeti.lowerTriangleMatrix_apply_of_le x (Fin.le_last _),
          ← congrFun (congrFun hN_eq k) j₀]; rfl
    rw [hsum] at hrow; field_simp [(hpos _).ne']; linarith
  have hgram : (TauCeti.lowerTriangleGram (q + 1) x :
      Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)⁻¹ = L⁻¹ᵀ * L⁻¹ := by
    rw [TauCeti.coe_lowerTriangleGram, ← hLdef, Matrix.mul_inv_rev,
      ← Matrix.transpose_nonsing_inv]
  rw [hgram, Matrix.mul_apply, Finset.sum_eq_single (Fin.last q)]
  · rw [Matrix.transpose_apply, hinv_last, hlast_row, hLdef,
      TauCeti.lowerTriangleMatrix_apply_of_le x le_rfl]; ring
  · intro r _ hr
    rw [Matrix.transpose_apply,
      hinvtri (by simpa using lt_of_le_of_ne (Fin.le_last r) hr), zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private def choleskySplitEmbedding (q : ℕ) :
    (TauCeti.lowerTriangle q ⊕ Fin q ⊕ Unit) ↪ TauCeti.lowerTriangle (q + 1) where
  toFun
    | Sum.inl ij => ⟨(ij.val.1.castSucc, ij.val.2.castSucc),
      Fin.castSucc_le_castSucc_iff.2 ij.property⟩
    | Sum.inr (Sum.inl k) => ⟨(Fin.last q, k.castSucc), Fin.le_last _⟩
    | Sum.inr (Sum.inr ()) => ⟨(Fin.last q, Fin.last q), le_rfl⟩
  inj' a b hab := by
    rcases a with ij₁ | (k₁ | ⟨⟩) <;> rcases b with ij₂ | (k₂ | ⟨⟩)
    · exact congrArg Sum.inl (Subtype.ext (Prod.ext
        (Fin.castSucc_inj.1 (congrArg (fun z : TauCeti.lowerTriangle (q + 1) ↦ z.val.1) hab))
        (Fin.castSucc_inj.1 (congrArg (fun z : TauCeti.lowerTriangle (q + 1) ↦ z.val.2) hab))))
    · exact absurd (congrArg (·.val.1) hab) (Fin.castSucc_ne_last _)
    · exact absurd (congrArg (·.val.1) hab) (Fin.castSucc_ne_last _)
    · exact absurd (congrArg (·.val.1) hab) (Fin.castSucc_ne_last _).symm
    · exact congrArg (Sum.inr ∘ Sum.inl)
        (Fin.castSucc_inj.1 (congrArg (fun z : TauCeti.lowerTriangle (q + 1) ↦ z.val.2) hab))
    · exact absurd (congrArg (·.val.2) hab) (Fin.castSucc_ne_last _)
    · exact absurd (congrArg (·.val.1) hab) (Fin.castSucc_ne_last _).symm
    · exact absurd (congrArg (·.val.2) hab) (Fin.castSucc_ne_last _).symm
    · rfl

private theorem measurePreserving_choleskySplit {q : ℕ} {ν : ℝ}
    (hν : ((q + 1 : ℕ) : ℝ) - 1 < ν) :
    MeasurePreserving
      (fun x : TauCeti.lowerTriangle (q + 1) → ℝ ↦
        (fun ij : TauCeti.lowerTriangle q ↦
            x ⟨(ij.val.1.castSucc, ij.val.2.castSucc), Fin.castSucc_le_castSucc_iff.2 ij.property⟩,
          fun k : Fin q ↦ x ⟨(Fin.last q, k.castSucc), Fin.le_last _⟩,
          x ⟨(Fin.last q, Fin.last q), le_rfl⟩))
      (Measure.pi (TauCeti.Probability.bartlettCoordinateMeasure (p := q + 1) ν))
      ((Measure.pi (TauCeti.Probability.bartlettCoordinateMeasure (p := q) ν)).prod
        ((Measure.pi fun _ : Fin q ↦ gaussianReal 0 1).prod
          (TauCeti.Probability.bartlettCoordinateMeasure (p := q + 1) ν
            ⟨(Fin.last q, Fin.last q), le_rfl⟩))) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_bartlettCoordinateMeasure (p := q + 1) hν
  have hemb := TauCeti.measurePreserving_pi_comp_embedding
    (TauCeti.Probability.bartlettCoordinateMeasure (p := q + 1) ν) (choleskySplitEmbedding q)
  have hsum₁ := measurePreserving_sumPiEquivProdPi
    (fun s ↦ TauCeti.Probability.bartlettCoordinateMeasure (p := q + 1) ν
      (choleskySplitEmbedding q s))
  have hsum₂ := measurePreserving_sumPiEquivProdPi
    (fun s ↦ TauCeti.Probability.bartlettCoordinateMeasure (p := q + 1) ν
      (choleskySplitEmbedding q (Sum.inr s)))
  have hunit := measurePreserving_piUnique
    (fun u ↦ TauCeti.Probability.bartlettCoordinateMeasure (p := q + 1) ν
      (choleskySplitEmbedding q (Sum.inr (Sum.inr u))))
  have hcomp := ((MeasurePreserving.id _).prod
    (((MeasurePreserving.id _).prod hunit).comp hsum₂)).comp (hsum₁.comp hemb)
  have hμ₀ : (fun ij : TauCeti.lowerTriangle q ↦
        TauCeti.Probability.bartlettCoordinateMeasure (p := q + 1) ν
          (choleskySplitEmbedding q (Sum.inl ij))) =
      TauCeti.Probability.bartlettCoordinateMeasure (p := q) ν := by
    funext ij
    have hinl : choleskySplitEmbedding q (Sum.inl ij) =
        ⟨(ij.val.1.castSucc, ij.val.2.castSucc), Fin.castSucc_le_castSucc_iff.2 ij.property⟩ := rfl
    rw [hinl]
    by_cases h : ij.val.1 = ij.val.2
    · rw [TauCeti.Probability.bartlettCoordinateMeasure_of_eq ν (congrArg Fin.castSucc h),
        TauCeti.Probability.bartlettCoordinateMeasure_of_eq ν h]
      simp [Fin.val_castSucc]
    · rw [TauCeti.Probability.bartlettCoordinateMeasure_of_ne ν (Fin.castSucc_inj.not.2 h),
        TauCeti.Probability.bartlettCoordinateMeasure_of_ne ν h]
  have hμv : (fun k : Fin q ↦ TauCeti.Probability.bartlettCoordinateMeasure (p := q + 1) ν
        (choleskySplitEmbedding q (Sum.inr (Sum.inl k)))) = fun _ ↦ gaussianReal 0 1 :=
    funext fun k ↦ TauCeti.Probability.bartlettCoordinateMeasure_of_ne ν
      (Fin.castSucc_ne_last k).symm
  have hμt : choleskySplitEmbedding q (Sum.inr (Sum.inr default)) =
      ⟨(Fin.last q, Fin.last q), le_rfl⟩ := rfl
  rw [hμ₀, hμv, hμt] at hcomp
  exact hcomp.congr ((measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _).prodMk
    ((measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _).prodMk (measurable_pi_apply _)))
    (Filter.Eventually.of_forall fun _ ↦ rfl)

private theorem integrable_pair_pi_gaussianReal {q : ℕ} (k l : Fin q) :
    Integrable (fun v : Fin q → ℝ ↦ v k * v l)
      (Measure.pi fun _ : Fin q ↦ gaussianReal 0 1) := by
  have hsq : ∀ r : Fin q, Integrable (fun v : Fin q → ℝ ↦ v r ^ 2)
      (Measure.pi fun _ : Fin q ↦ gaussianReal 0 1) := fun r ↦ by
    have h1 : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) :=
      (memLp_two_iff_integrable_sq aestronglyMeasurable_id).1
        (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top)
    rw [← (measurePreserving_eval (fun _ : Fin q ↦ gaussianReal 0 1) r).map_eq] at h1
    exact (integrable_map_measure (aestronglyMeasurable_id.pow 2)
      (measurable_pi_apply r).aemeasurable).1 h1
  refine Integrable.mono' (((hsq k).add (hsq l)).div_const 2) (by fun_prop)
    (Filter.Eventually.of_forall fun v ↦ ?_)
  simp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_abs (v k), sq_abs (v l), sq_nonneg (|v k| - |v l|)]

private theorem integrable_sq_sum_mul_pi_gaussianReal {q : ℕ} (a : Fin q → ℝ) :
    Integrable (fun v : Fin q → ℝ ↦ (∑ k : Fin q, v k * a k) ^ 2)
      (Measure.pi fun _ : Fin q ↦ gaussianReal 0 1) := by
  have hexp : (fun v : Fin q → ℝ ↦ (∑ k : Fin q, v k * a k) ^ 2) =
      fun v ↦ ∑ k : Fin q, ∑ l : Fin q, (a k * a l) * (v k * v l) := by
    funext v; simp only [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp]
  exact integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦
    (integrable_pair_pi_gaussianReal k l).const_mul _

private theorem integral_sq_sum_mul_pi_gaussianReal {q : ℕ} (a : Fin q → ℝ) :
    ∫ v : Fin q → ℝ, (∑ k : Fin q, v k * a k) ^ 2
        ∂(Measure.pi fun _ : Fin q ↦ gaussianReal 0 1) = ∑ k : Fin q, a k ^ 2 := by
  set μ := Measure.pi fun _ : Fin q ↦ gaussianReal 0 1
  have hpair_val : ∀ k l : Fin q,
      (∫ v : Fin q → ℝ, v k * v l ∂μ) = if k = l then 1 else 0 := fun k l ↦ by
    rcases eq_or_ne k l with rfl | hkl
    · simp only [↓reduceIte, ← sq]
      have hmp := measurePreserving_eval (fun _ : Fin q ↦ gaussianReal 0 1) k
      have hm := integral_map (μ := μ) (φ := Function.eval k) (f := fun z : ℝ ↦ z ^ 2)
        hmp.measurable.aemeasurable (measurable_id.pow_const 2).aestronglyMeasurable
      rw [hmp.map_eq] at hm
      simpa only [Function.eval, TauCeti.Probability.integral_sq_gaussianReal,
        NNReal.coe_one, zero_pow two_ne_zero, add_zero] using hm.symm
    · simp only [hkl, ↓reduceIte]
      have hmp := TauCeti.measurePreserving_eval_pair (fun _ : Fin q ↦ gaussianReal 0 1) hkl
      have hm := integral_map (μ := μ) (φ := fun v : Fin q → ℝ ↦ (v k, v l))
        (f := fun z : ℝ × ℝ ↦ z.1 * z.2) hmp.measurable.aemeasurable
        (measurable_fst.mul measurable_snd).aestronglyMeasurable
      rw [hmp.map_eq] at hm
      rw [← hm, integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
        (fun x : ℝ ↦ x) (fun y : ℝ ↦ y)]
      simp [integral_id_gaussianReal]
  have hexp : (fun v : Fin q → ℝ ↦ (∑ k : Fin q, v k * a k) ^ 2) =
      fun v ↦ ∑ k : Fin q, ∑ l : Fin q, (a k * a l) * (v k * v l) := by
    funext v; simp only [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, integral_finsetSum _ fun k _ ↦
    integrable_finsetSum _ fun l _ ↦ (integrable_pair_pi_gaussianReal k l).const_mul _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum _ fun l _ ↦ (integrable_pair_pi_gaussianReal k l).const_mul _]
  have hinner : ∀ l : Fin q,
      (∫ v : Fin q → ℝ, (a k * a l) * (v k * v l) ∂μ) =
        (a k * a l) * if k = l then 1 else 0 := fun l ↦ by
    rw [integral_const_mul, hpair_val k l]
  refine (Finset.sum_congr rfl fun l _ ↦ hinner l).trans ?_
  rw [Finset.sum_eq_single k]
  · simp only [↓reduceIte, mul_one, sq]
  · intro l _ hlk; simp only [hlk.symm, ↓reduceIte, mul_zero]
  · exact fun hk ↦ absurd (Finset.mem_univ k) hk

private theorem integral_sum_sq_last_offDiag_iw_one {q : ℕ} {ν : ℝ}
    (hν : ((q + 1 : ℕ) : ℝ) + 3 < ν) :
    ∫ B : SymMat (q + 1),
        (∑ j₀ : Fin q,
          ((B : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (Fin.last q) j₀.castSucc) ^ 2)
        ∂TauCeti.Probability.inverseWishartMeasure ν 1 =
      (q : ℝ) / ((ν - ((q + 1 : ℕ) : ℝ) - 3) * (ν - ((q + 1 : ℕ) : ℝ) - 1) *
        (ν - ((q + 1 : ℕ) : ℝ))) := by
  have hν_valid : ((q + 1 : ℕ) : ℝ) - 1 < ν := by linarith
  have hν_q : (q : ℝ) + 1 < ν := by push_cast at hν; linarith
  set μ := Measure.pi (TauCeti.Probability.bartlettCoordinateMeasure (p := q + 1) ν)
  set μ₀ := Measure.pi (TauCeti.Probability.bartlettCoordinateMeasure (p := q) ν)
  set μv := Measure.pi fun _ : Fin q ↦ gaussianReal 0 1
  set μt := TauCeti.Probability.bartlettCoordinateMeasure (p := q + 1) ν
    ⟨(Fin.last q, Fin.last q), le_rfl⟩
  have hIW : TauCeti.Probability.inverseWishartMeasure ν
        (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) =
      μ.map (TauCeti.symmetricInv ∘ TauCeti.lowerTriangleGram (q + 1)) := by
    rw [TauCeti.Probability.inverseWishartMeasure_def, inv_one,
      TauCeti.Probability.nonsingularWishartMeasure_one_eq_map_lowerTriangleGram hν_valid,
      Measure.map_map TauCeti.measurable_symmetricInv (TauCeti.measurable_lowerTriangleGram _)]
  set F : SymMat (q + 1) → ℝ := fun B ↦ ∑ j₀ : Fin q,
    ((B : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (Fin.last q) j₀.castSucc) ^ 2
  have hF_meas : Measurable F := Finset.measurable_sum _ fun j₀ _ ↦
    (selfAdjoint.measurable_coe_apply (Fin.last q) j₀.castSucc).pow_const 2
  have hF_int : Integrable F
      (TauCeti.Probability.inverseWishartMeasure ν (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)) :=
    integrable_finsetSum _ fun j₀ _ ↦ integrable_sq_iw_one hν (Fin.last q) j₀.castSucc
  set G : (TauCeti.lowerTriangle q → ℝ) × (Fin q → ℝ) × ℝ → ℝ := fun w ↦
    (∑ j₀ : Fin q, (∑ k : Fin q, w.2.1 k * (TauCeti.lowerTriangleMatrix q w.1)⁻¹ k j₀) ^ 2) *
      ((w.2.2 ^ 2)⁻¹) ^ 2
  have hG_meas : Measurable G := by
    have hL₀ : Measurable fun w : (TauCeti.lowerTriangle q → ℝ) × (Fin q → ℝ) × ℝ ↦
        (TauCeti.lowerTriangleMatrix q w.1)⁻¹ :=
      TauCeti.measurable_matrix_inv.comp
        (TauCeti.continuous_lowerTriangleMatrix.measurable.comp measurable_fst)
    refine (Finset.measurable_sum _ fun j₀ _ ↦ (Finset.measurable_sum _ fun k _ ↦ ?_).pow_const
      2).mul (by fun_prop)
    exact ((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)).mul
      (hL₀.eval_matrix (i := k) (j := j₀))
  set Φ : (TauCeti.lowerTriangle (q + 1) → ℝ) →
      (TauCeti.lowerTriangle q → ℝ) × (Fin q → ℝ) × ℝ := fun x ↦
    (fun ij ↦ x ⟨(ij.val.1.castSucc, ij.val.2.castSucc),
      Fin.castSucc_le_castSucc_iff.2 ij.property⟩,
      fun k ↦ x ⟨(Fin.last q, k.castSucc), Fin.le_last _⟩, x ⟨(Fin.last q, Fin.last q), le_rfl⟩)
  have hΦ : MeasurePreserving Φ μ (μ₀.prod (μv.prod μt)) :=
    measurePreserving_choleskySplit hν_valid
  have hae_eq : ∀ᵐ x ∂μ,
      F (TauCeti.symmetricInv (TauCeti.lowerTriangleGram (q + 1) x)) = G (Φ x) := by
    filter_upwards [ae_iff.2
      TauCeti.Probability.pi_bartlettCoordinateMeasure_compl_posDiagLowerRegion] with x hx
    simp only [F, G, Φ, TauCeti.coe_symmetricInv]
    simp_rw [inv_coe_lowerTriangleGram_apply_last_castSucc hx]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hG_int : Integrable G (μ₀.prod (μv.prod μt)) := by
    rw [hIW] at hF_int
    have h1 := (integrable_map_measure hF_meas.aestronglyMeasurable
      (TauCeti.measurable_symmetricInv.comp
        (TauCeti.measurable_lowerTriangleGram _)).aemeasurable).1 hF_int
    rw [← hΦ.map_eq]
    exact (integrable_map_measure hG_meas.aestronglyMeasurable hΦ.measurable.aemeasurable).2
      (h1.congr hae_eq)
  have hstep1 : ∫ B, F B ∂TauCeti.Probability.inverseWishartMeasure ν 1 =
      ∫ w, G w ∂(μ₀.prod (μv.prod μt)) := by
    rw [hIW, integral_map (TauCeti.measurable_symmetricInv.comp
      (TauCeti.measurable_lowerTriangleGram _)).aemeasurable hF_meas.aestronglyMeasurable]
    have hmapΦ := integral_map (μ := μ) (φ := Φ) (f := G)
      hΦ.measurable.aemeasurable hG_meas.aestronglyMeasurable
    rw [hΦ.map_eq] at hmapΦ
    exact (integral_congr_ae hae_eq).trans hmapΦ.symm
  have hIt : ∫ t, ((t ^ 2)⁻¹) ^ 2 ∂μt =
      1 / ((ν - ((q + 1 : ℕ) : ℝ) - 1) * (ν - ((q + 1 : ℕ) : ℝ) - 3)) := by
    have hk : 0 < ν - (q : ℝ) := by linarith
    have hmap_t : μt.map (fun t : ℝ ↦ (t ^ 2)⁻¹) =
        TauCeti.Probability.inverseGammaMeasure ((ν - (q : ℝ)) / 2) (1 / 2) := by
      have hsq : (fun t : ℝ ↦ (t ^ 2)⁻¹) = Inv.inv ∘ fun t : ℝ ↦ t ^ 2 := rfl
      rw [show μt = _ from TauCeti.Probability.bartlettCoordinateMeasure_of_eq ν rfl,
        hsq, ← Measure.map_map measurable_inv (by fun_prop)]
      simp only [Fin.val_last]
      rw [TauCeti.Probability.map_sq_withDensity_eq_chiSquaredMeasure hk,
        TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hk,
        TauCeti.Probability.inverseGammaMeasure_of_pos (by linarith) (by norm_num)]
    have hm := integral_map (μ := μt) (φ := fun t : ℝ ↦ (t ^ 2)⁻¹) (f := fun y : ℝ ↦ y ^ 2)
      (by fun_prop) (by fun_prop)
    rw [hmap_t] at hm
    rw [← hm, TauCeti.Probability.integral_sq_inverseGammaMeasure (by norm_num)
      (by push_cast at hν; linarith),
      show (ν - (q : ℝ)) / 2 - 1 = (ν - ((q + 1 : ℕ) : ℝ) - 1) / 2 by push_cast; ring,
      show (ν - (q : ℝ)) / 2 - 2 = (ν - ((q + 1 : ℕ) : ℝ) - 3) / 2 by push_cast; ring]
    have h1 : ν - ((q + 1 : ℕ) : ℝ) - 1 ≠ 0 := by linarith
    have h3 : ν - ((q + 1 : ℕ) : ℝ) - 3 ≠ 0 := by linarith
    field_simp [h1, h3]
  have hae_x₀ : ∀ᵐ x₀ ∂μ₀,
      (∫ vt : (Fin q → ℝ) × ℝ, G (x₀, vt) ∂(μv.prod μt)) =
        ((TauCeti.symmetricInv (TauCeti.lowerTriangleGram q x₀) :
            Matrix (Fin q) (Fin q) ℝ).trace) *
          (1 / ((ν - ((q + 1 : ℕ) : ℝ) - 1) * (ν - ((q + 1 : ℕ) : ℝ) - 3))) := by
    by_cases hq0 : q = 0
    · subst hq0; exact Filter.Eventually.of_forall fun _ ↦ by simp [G, Matrix.trace]
    · filter_upwards [hG_int.prod_right_ae] with x₀ hx₀_int
      rw [integral_prod _ hx₀_int]
      have ht_int : ∀ v : Fin q → ℝ, (∫ t : ℝ, G (x₀, v, t) ∂μt) =
          (∑ j₀ : Fin q, (∑ k : Fin q, v k *
            (TauCeti.lowerTriangleMatrix q x₀)⁻¹ k j₀) ^ 2) *
          (1 / ((ν - ((q + 1 : ℕ) : ℝ) - 1) * (ν - ((q + 1 : ℕ) : ℝ) - 3))) := fun v ↦ by
        dsimp only [G]; rw [integral_const_mul, hIt]
      simp_rw [ht_int]
      rw [integral_mul_const,
        integral_finsetSum _ fun j₀ _ ↦ integrable_sq_sum_mul_pi_gaussianReal _]
      simp_rw [integral_sq_sum_mul_pi_gaussianReal]
      congr 1
      set L₀ := TauCeti.lowerTriangleMatrix q x₀ with hL₀
      have hgram₀ : (TauCeti.symmetricInv (TauCeti.lowerTriangleGram q x₀) :
          Matrix (Fin q) (Fin q) ℝ) = L₀⁻¹ᵀ * L₀⁻¹ := by
        rw [TauCeti.coe_symmetricInv, TauCeti.coe_lowerTriangleGram, ← hL₀, Matrix.mul_inv_rev,
          ← Matrix.transpose_nonsing_inv]
      rw [hgram₀]; simp [Matrix.trace, Matrix.mul_apply, sq]
  rw [hstep1, integral_prod G hG_int, integral_congr_ae hae_x₀, integral_mul_const]
  have hIW₀ : TauCeti.Probability.inverseWishartMeasure ν (1 : Matrix (Fin q) (Fin q) ℝ) =
      μ₀.map (TauCeti.symmetricInv ∘ TauCeti.lowerTriangleGram q) := by
    by_cases hq0 : q = 0
    · subst hq0; dsimp only [μ₀]
      rw [TauCeti.Probability.inverseWishartMeasure_zero (by linarith) _,
        Measure.pi_of_empty _ 0, Measure.map_dirac]
      exact congrArg Measure.dirac (Subsingleton.elim _ _)
    · rw [TauCeti.Probability.inverseWishartMeasure_def, inv_one,
        TauCeti.Probability.nonsingularWishartMeasure_one_eq_map_lowerTriangleGram (by linarith),
        Measure.map_map TauCeti.measurable_symmetricInv (TauCeti.measurable_lowerTriangleGram _)]
  have htr₀ := integral_trace_inverseWishartMeasure_one (p := q) hν_q
  rw [hIW₀, integral_map
    (TauCeti.measurable_symmetricInv.comp (TauCeti.measurable_lowerTriangleGram _)).aemeasurable
    (continuous_subtypeVal.matrix_trace.measurable.aestronglyMeasurable)] at htr₀
  change (∫ x₀, ((TauCeti.symmetricInv ∘ TauCeti.lowerTriangleGram q) x₀ :
    Matrix (Fin q) (Fin q) ℝ).trace ∂μ₀) * _ = _
  rw [htr₀, show ν - (q : ℝ) - 1 = ν - ((q + 1 : ℕ) : ℝ) by push_cast; ring]
  have h1 : ν - ((q + 1 : ℕ) : ℝ) - 1 ≠ 0 := by linarith
  have h3 : ν - ((q + 1 : ℕ) : ℝ) - 3 ≠ 0 := by linarith
  have h0 : ν - ((q + 1 : ℕ) : ℝ) ≠ 0 := by linarith
  field_simp [h1, h3, h0]

/-- **Second moment of an off-diagonal entry at standard scale.** For `p + 3 < ν` and `i ≠ j` in
`Fin p`,
`∫ B, (B i j) ^ 2 ∂inverseWishartMeasure ν 1 = 1 / ((ν - p - 3) * (ν - p - 1) * (ν - p))`. -/
theorem integral_sq_coe_apply_offDiag_inverseWishartMeasure_one {p : ℕ} {ν : ℝ}
    (hν : (p : ℝ) + 3 < ν) {i j : Fin p} (hij : i ≠ j) :
    ∫ B, ((B : Matrix (Fin p) (Fin p) ℝ) i j) ^ 2
        ∂TauCeti.Probability.inverseWishartMeasure ν (1 : Matrix (Fin p) (Fin p) ℝ) =
      1 / ((ν - (p : ℝ) - 3) * (ν - (p : ℝ) - 1) * (ν - (p : ℝ))) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := i.pos; omega⟩
  have hswap_eq : ∀ a b σ_i σ_j : Fin (q + 1),
      (∫ B : SymMat (q + 1),
          ((B : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)
            (Equiv.swap σ_i σ_j a) (Equiv.swap σ_i σ_j b)) ^ 2
          ∂TauCeti.Probability.inverseWishartMeasure ν 1) =
        ∫ B : SymMat (q + 1), ((B : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) a b) ^ 2
          ∂TauCeti.Probability.inverseWishartMeasure ν 1 := fun a b σ_i σ_j ↦ by
    have horth : (Matrix.GeneralLinearGroup.swap ℝ σ_i σ_j :
          Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) *
        (Matrix.GeneralLinearGroup.swap ℝ σ_i σ_j :
          Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)ᵀ = 1 := by
      rw [Matrix.GeneralLinearGroup.val_swap, Matrix.transpose_swap]
      exact Matrix.swap_mul_self σ_i σ_j
    have hm := integral_orthogonal_iw_one (ν := ν) horth
      (f := fun B : SymMat (q + 1) ↦ ((B : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) a b) ^ 2)
      ((selfAdjoint.measurable_coe_apply a b).pow_const 2)
    simpa only [coe_congr_swap_apply] using hm
  set j' : Fin (q + 1) := Equiv.swap i (Fin.last q) j
  have hj'_ne : j' ≠ Fin.last q := fun h ↦
    hij ((Equiv.swap i (Fin.last q)).injective
      (h.trans (Equiv.swap_apply_left i (Fin.last q)).symm)).symm
  set j₀ : Fin q := j'.castPred hj'_ne
  have hj₀ : j₀.castSucc = j' := Fin.castSucc_castPred j' hj'_ne
  have hred₁ : (∫ B : SymMat (q + 1), ((B : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) i j) ^ 2
        ∂TauCeti.Probability.inverseWishartMeasure ν 1) =
      ∫ B : SymMat (q + 1),
        ((B : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (Fin.last q) j₀.castSucc) ^ 2
        ∂TauCeti.Probability.inverseWishartMeasure ν 1 := by
    have h := hswap_eq (Fin.last q) j' i (Fin.last q)
    rwa [Equiv.swap_apply_right, Equiv.swap_apply_self, ← hj₀] at h
  have hconst : ∀ k : Fin q,
      (∫ B : SymMat (q + 1),
          ((B : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (Fin.last q) k.castSucc) ^ 2
          ∂TauCeti.Probability.inverseWishartMeasure ν 1) =
        ∫ B : SymMat (q + 1),
          ((B : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (Fin.last q) j₀.castSucc) ^ 2
          ∂TauCeti.Probability.inverseWishartMeasure ν 1 := fun k ↦ by
    have h := hswap_eq (Fin.last q) j₀.castSucc j₀.castSucc k.castSucc
    rwa [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _).symm
      (Fin.castSucc_ne_last _).symm, Equiv.swap_apply_left] at h
  have hsum := integral_sum_sq_last_offDiag_iw_one hν
  rw [integral_finsetSum _ fun k _ ↦ integrable_sq_iw_one hν (Fin.last q) k.castSucc] at hsum
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 j₀.pos)
  rw [hred₁]
  have h1 : ν - ((q + 1 : ℕ) : ℝ) - 1 ≠ 0 := by linarith
  have h3 : ν - ((q + 1 : ℕ) : ℝ) - 3 ≠ 0 := by linarith
  have h0 : ν - ((q + 1 : ℕ) : ℝ) ≠ 0 := by linarith
  exact mul_left_cancel₀ hq_ne (hsum.trans (by field_simp [h1, h3, h0]))

private lemma sum_eq_add_of_ne {p : ℕ} {i j : Fin p} (hij : i ≠ j) {f : Fin p → ℝ}
    (hf : ∀ k, k ≠ i → k ≠ j → f k = 0) : ∑ k : Fin p, f k = f i + f j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩),
    Finset.sum_eq_zero fun k hk ↦ hf k (Finset.mem_erase.1 (Finset.mem_of_mem_erase hk)).1
      (Finset.mem_erase.1 hk).1, add_zero]

/-- **Product moment of two distinct diagonal entries at standard scale.** For `p + 3 < ν` and
`i ≠ j` in `Fin p`, `∫ B, B i i * B j j ∂inverseWishartMeasure ν 1 =`
`(ν - p - 2) / ((ν - p - 3) * (ν - p - 1) * (ν - p))`. -/
theorem integral_mul_coe_apply_diag_inverseWishartMeasure_one {p : ℕ} {ν : ℝ}
    (hν : (p : ℝ) + 3 < ν) {i j : Fin p} (hij : i ≠ j) :
    ∫ B, (B : Matrix (Fin p) (Fin p) ℝ) i i * (B : Matrix (Fin p) (Fin p) ℝ) j j
        ∂TauCeti.Probability.inverseWishartMeasure ν (1 : Matrix (Fin p) (Fin p) ℝ) =
      (ν - (p : ℝ) - 2) / ((ν - (p : ℝ) - 3) * (ν - (p : ℝ) - 1) * (ν - (p : ℝ))) := by
  set s : ℝ := (Real.sqrt 2)⁻¹
  have hs2 : s ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  let M : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun a b ↦
    if a = i then (if b = i then s else if b = j then s else 0)
    else if a = j then (if b = i then -s else if b = j then s else 0)
    else if a = b then 1 else 0
  have hMMt : M * Mᵀ = 1 := by
    ext a c; rw [Matrix.mul_apply]
    by_cases hai : a = i
    · rw [hai, sum_eq_add_of_ne hij fun k hki hkj ↦ by simp [M, hki, hkj]]
      by_cases hci : c = i
      · rw [hci]; simp only [M, Matrix.transpose_apply, Matrix.of_apply, ↓reduceIte, hij.symm,
          Matrix.one_apply_eq]; nlinarith [hs2]
      · by_cases hcj : c = j
        · rw [hcj]; simp only [M, Matrix.transpose_apply, Matrix.of_apply, ↓reduceIte,
            hij.symm, Matrix.one_apply_ne hij]; ring
        · simp only [M, Matrix.transpose_apply, Matrix.of_apply, ↓reduceIte, hij.symm, hci, hcj,
            Matrix.one_apply_ne (Ne.symm hci)]; ring
    · by_cases haj : a = j
      · rw [haj, sum_eq_add_of_ne hij fun k hki hkj ↦ by simp [M, hij.symm, hki, hkj]]
        by_cases hci : c = i
        · rw [hci]; simp only [M, Matrix.transpose_apply, Matrix.of_apply, ↓reduceIte,
            hij.symm, Matrix.one_apply_ne hij.symm]; ring
        · by_cases hcj : c = j
          · rw [hcj]; simp only [M, Matrix.transpose_apply, Matrix.of_apply, ↓reduceIte, hij.symm,
              Matrix.one_apply_eq]; nlinarith [hs2]
          · simp only [M, Matrix.transpose_apply, Matrix.of_apply, ↓reduceIte, hij.symm, hci, hcj,
              Matrix.one_apply_ne (Ne.symm hcj)]; ring
      · rw [Finset.sum_eq_single a]
        · by_cases hac : a = c
          · rw [← hac]; simp [M, hai, haj]
          · simp [M, hai, haj, hac, Ne.symm hac]
        · intro b _ hba; simp [M, hai, haj, Ne.symm hba]
        · exact fun ha ↦ absurd (Finset.mem_univ a) ha
  let R : Matrix.GeneralLinearGroup (Fin p) ℝ := ⟨M, Mᵀ, hMMt, mul_eq_one_comm.1 hMMt⟩
  have hR_ii : ∀ B : SymMat p,
      (Matrix.GeneralLinearGroup.symmetricCongruence R B : Matrix (Fin p) (Fin p) ℝ) i i =
        ((B : Matrix (Fin p) (Fin p) ℝ) i i + (B : Matrix (Fin p) (Fin p) ℝ) j j +
          2 * (B : Matrix (Fin p) (Fin p) ℝ) i j) / 2 := fun B ↦ by
    rw [Matrix.GeneralLinearGroup.coe_symmetricCongruence_apply]
    change (M * (B : Matrix (Fin p) (Fin p) ℝ) * Mᵀ) i i = _
    rw [Matrix.mul_apply, sum_eq_add_of_ne hij fun k hki hkj ↦ by simp [M, hki, hkj]]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [sum_eq_add_of_ne hij fun k hki hkj ↦ by simp [M, hki, hkj],
      sum_eq_add_of_ne hij fun k hki hkj ↦ by simp [M, hki, hkj]]
    simp only [M, Matrix.of_apply, ↓reduceIte, hij.symm, selfAdjoint.coe_apply_comm B j i]
    calc (s * (B : Matrix (Fin p) (Fin p) ℝ) i i + s * (B : Matrix (Fin p) (Fin p) ℝ) i j) * s +
          (s * (B : Matrix (Fin p) (Fin p) ℝ) i j + s * (B : Matrix (Fin p) (Fin p) ℝ) j j) * s
        = s ^ 2 * ((B : Matrix (Fin p) (Fin p) ℝ) i i + (B : Matrix (Fin p) (Fin p) ℝ) j j +
            2 * (B : Matrix (Fin p) (Fin p) ℝ) i j) := by ring
      _ = _ := by rw [hs2]; ring
  have hodd : ∫ B : SymMat p,
      ((B : Matrix (Fin p) (Fin p) ℝ) i i + (B : Matrix (Fin p) (Fin p) ℝ) j j) *
        (B : Matrix (Fin p) (Fin p) ℝ) i j
      ∂TauCeti.Probability.inverseWishartMeasure ν 1 = 0 := by
    have hm := integral_orthogonal_iw_one (ν := ν) (signCongruence_mul_transpose j)
      (f := fun B : SymMat p ↦
        ((B : Matrix (Fin p) (Fin p) ℝ) i i + (B : Matrix (Fin p) (Fin p) ℝ) j j) *
          (B : Matrix (Fin p) (Fin p) ℝ) i j)
      (((selfAdjoint.measurable_coe_apply i i).add
        (selfAdjoint.measurable_coe_apply j j)).mul (selfAdjoint.measurable_coe_apply i j))
    have hneg : (fun B : SymMat p ↦
        ((Matrix.GeneralLinearGroup.symmetricCongruence (signCongruence j) B :
            Matrix (Fin p) (Fin p) ℝ) i i +
          (Matrix.GeneralLinearGroup.symmetricCongruence (signCongruence j) B :
            Matrix (Fin p) (Fin p) ℝ) j j) *
          (Matrix.GeneralLinearGroup.symmetricCongruence (signCongruence j) B :
            Matrix (Fin p) (Fin p) ℝ) i j) =
        fun B : SymMat p ↦ -(((B : Matrix (Fin p) (Fin p) ℝ) i i +
          (B : Matrix (Fin p) (Fin p) ℝ) j j) * (B : Matrix (Fin p) (Fin p) ℝ) i j) := by
      funext B; simp only [coe_congr_sign_apply, hij, ↓reduceIte]; ring
    rw [hneg, integral_neg] at hm; linarith
  have hrot := integral_orthogonal_iw_one (ν := ν) (C := R) hMMt
    (f := fun B : SymMat p ↦ ((B : Matrix (Fin p) (Fin p) ℝ) i i) ^ 2)
    ((selfAdjoint.measurable_coe_apply i i).pow_const 2)
  simp_rw [hR_ii] at hrot
  let term : Fin 5 → SymMat p → ℝ :=
    ![fun B ↦ ((B : Matrix (Fin p) (Fin p) ℝ) i i) ^ 2,
      fun B ↦ ((B : Matrix (Fin p) (Fin p) ℝ) j j) ^ 2,
      fun B ↦ 2 * ((B : Matrix (Fin p) (Fin p) ℝ) i i * (B : Matrix (Fin p) (Fin p) ℝ) j j),
      fun B ↦ 4 * ((B : Matrix (Fin p) (Fin p) ℝ) i j) ^ 2,
      fun B ↦ 4 * (((B : Matrix (Fin p) (Fin p) ℝ) i i + (B : Matrix (Fin p) (Fin p) ℝ) j j) *
        (B : Matrix (Fin p) (Fin p) ℝ) i j)]
  have hterm_int : ∀ m : Fin 5, Integrable (term m)
      (TauCeti.Probability.inverseWishartMeasure ν 1) := by
    intro m; fin_cases m
    · exact integrable_sq_iw_one hν i i
    · exact integrable_sq_iw_one hν j j
    · exact (integrable_mul_iw_one hν i i j j).const_mul 2
    · exact (integrable_sq_iw_one hν i j).const_mul 4
    · have hsum : (fun B : SymMat p ↦
          ((B : Matrix (Fin p) (Fin p) ℝ) i i + (B : Matrix (Fin p) (Fin p) ℝ) j j) *
            (B : Matrix (Fin p) (Fin p) ℝ) i j) =
          fun B : SymMat p ↦
            (B : Matrix (Fin p) (Fin p) ℝ) i i * (B : Matrix (Fin p) (Fin p) ℝ) i j +
              (B : Matrix (Fin p) (Fin p) ℝ) j j * (B : Matrix (Fin p) (Fin p) ℝ) i j := by
        funext B; ring
      refine Integrable.const_mul ?_ 4
      rw [hsum]
      exact (integrable_mul_iw_one hν i i i j).add (integrable_mul_iw_one hν j j i j)
  have hsplit : (fun B : SymMat p ↦
        (((B : Matrix (Fin p) (Fin p) ℝ) i i + (B : Matrix (Fin p) (Fin p) ℝ) j j +
          2 * (B : Matrix (Fin p) (Fin p) ℝ) i j) / 2) ^ 2) =
      fun B : SymMat p ↦ (∑ m : Fin 5, term m B) / 4 := by
    funext B; simp [term, Fin.sum_univ_five]; ring
  rw [hsplit, integral_div, integral_finsetSum _ fun m _ ↦ hterm_int m, Fin.sum_univ_five] at hrot
  simp only [term, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    integral_const_mul, hodd] at hrot
  have hrel : ∫ B : SymMat p,
        (B : Matrix (Fin p) (Fin p) ℝ) i i * (B : Matrix (Fin p) (Fin p) ℝ) j j
        ∂TauCeti.Probability.inverseWishartMeasure ν 1 =
      (1 / ((ν - (p : ℝ) - 1) * (ν - (p : ℝ) - 3))) -
        2 * (1 / ((ν - (p : ℝ) - 3) * (ν - (p : ℝ) - 1) * (ν - (p : ℝ)))) := by
    linarith [hrot, integral_sq_coe_apply_diag_inverseWishartMeasure_one hν i,
      integral_sq_coe_apply_diag_inverseWishartMeasure_one hν j,
      integral_sq_coe_apply_offDiag_inverseWishartMeasure_one hν hij]
  rw [hrel]
  have h1 : ν - (p : ℝ) - 1 ≠ 0 := by linarith
  have h3 : ν - (p : ℝ) - 3 ≠ 0 := by linarith
  have h0 : ν - (p : ℝ) ≠ 0 := by linarith
  field_simp [h1, h3, h0]

private theorem exists_spectral_congruence_factor {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) :
    ∃ (C : Matrix.GeneralLinearGroup (Fin p) ℝ) (lam : Fin p → ℝ),
      (C : Matrix (Fin p) (Fin p) ℝ) * (C : Matrix (Fin p) (Fin p) ℝ)ᵀ = S ∧
      S.trace = ∑ i, lam i ∧ (S * S).trace = ∑ i, lam i ^ 2 ∧
      (∀ B : SymMat p, (Matrix.GeneralLinearGroup.symmetricCongruence C B :
          Matrix (Fin p) (Fin p) ℝ).trace = ∑ i, lam i * (B : Matrix (Fin p) (Fin p) ℝ) i i) ∧
      (∀ B : SymMat p,
        ((Matrix.GeneralLinearGroup.symmetricCongruence C B : Matrix (Fin p) (Fin p) ℝ) *
          (Matrix.GeneralLinearGroup.symmetricCongruence C B : Matrix (Fin p) (Fin p) ℝ)).trace =
          ∑ i, ∑ j, lam i * lam j * ((B : Matrix (Fin p) (Fin p) ℝ) i j) ^ 2) := by
  obtain ⟨C₀, hC₀⟩ := hS.exists_generalLinearGroup_mul_transpose_eq
  set M₀ : Matrix (Fin p) (Fin p) ℝ := (C₀ : Matrix (Fin p) (Fin p) ℝ)
  have hA : (M₀ᵀ * M₀).IsHermitian := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_self M₀
  let Uu := hA.eigenvectorUnitary
  set U : Matrix (Fin p) (Fin p) ℝ := Uu.val
  set lam : Fin p → ℝ := hA.eigenvalues
  have hUUt : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self Uu
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self Uu
  have hdiag : Uᵀ * (M₀ᵀ * M₀) * U = Matrix.diagonal lam := by
    have h := hA.conjStarAlgAut_star_eigenvectorUnitary
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def, Matrix.mul_assoc] using h
  let C : Matrix.GeneralLinearGroup (Fin p) ℝ := C₀ * ⟨U, Uᵀ, hUUt, hUtU⟩
  set M : Matrix (Fin p) (Fin p) ℝ := (C : Matrix (Fin p) (Fin p) ℝ)
  have hM : M = M₀ * U := rfl
  have hMtM : Mᵀ * M = Matrix.diagonal lam := by
    rw [hM, Matrix.transpose_mul]; simpa only [Matrix.mul_assoc] using hdiag
  have hMMt : M * Mᵀ = S := by
    rw [hM, Matrix.transpose_mul]
    calc M₀ * U * (Uᵀ * M₀ᵀ) = M₀ * (U * Uᵀ) * M₀ᵀ := by simp only [Matrix.mul_assoc]
      _ = S := by rw [hUUt, Matrix.mul_one, hC₀]
  have hStr : S.trace = ∑ i, lam i := by
    rw [← hMMt, Matrix.trace_mul_comm, hMtM]; simp [Matrix.trace]
  have hSStr : (S * S).trace = ∑ i, lam i ^ 2 := by
    rw [← hMMt, show M * Mᵀ * (M * Mᵀ) = M * (Mᵀ * M * Mᵀ) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm, show Mᵀ * M * Mᵀ * M = (Mᵀ * M) * (Mᵀ * M) by
        simp only [Matrix.mul_assoc], hMtM, Matrix.diagonal_mul_diagonal]
    simp [Matrix.trace, sq]
  refine ⟨C, lam, hMMt, hStr, hSStr, fun B ↦ ?_, fun B ↦ ?_⟩
  · rw [Matrix.GeneralLinearGroup.coe_symmetricCongruence_apply, Matrix.trace_mul_cycle, hMtM]
    simp [Matrix.trace, Matrix.diagonal_mul]
  · rw [Matrix.GeneralLinearGroup.coe_symmetricCongruence_apply]
    have hassoc : M * (B : Matrix (Fin p) (Fin p) ℝ) * Mᵀ *
          (M * (B : Matrix (Fin p) (Fin p) ℝ) * Mᵀ) =
        M * ((B : Matrix (Fin p) (Fin p) ℝ) * (Mᵀ * M) * (B : Matrix (Fin p) (Fin p) ℝ)) *
          Mᵀ := by simp only [Matrix.mul_assoc]
    rw [hassoc, Matrix.trace_mul_cycle, hMtM]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i
      (fun x _ hxi ↦ by simp [Matrix.diagonal_apply, hxi.symm])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp only [Matrix.diagonal_apply, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j
      (fun k _ hkj ↦ by simp [hkj])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp only [↓reduceIte, selfAdjoint.coe_apply_comm B j i]
    ring

private lemma sum_double_ite_diag {p : ℕ} (lam : Fin p → ℝ) (a b d : ℝ) :
    (∑ i : Fin p, ∑ j : Fin p, lam i * lam j * (((if i = j then a else 0) + b) / d)) =
      (a * (∑ i : Fin p, lam i ^ 2) + b * (∑ i : Fin p, lam i) ^ 2) / d := by
  have hsplit : ∀ i j : Fin p, lam i * lam j * (((if i = j then a else 0) + b) / d) =
      (if i = j then a * lam i ^ 2 else 0) / d + (b * (lam i * lam j)) / d := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; ring
    · simp only [hij, ↓reduceIte]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_div]
  have hdiag : (∑ x : Fin p, ∑ y : Fin p, if x = y then a * lam x ^ 2 else 0) =
      a * ∑ x : Fin p, lam x ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx; simp [hyx.symm]
    · exact fun hx ↦ absurd (Finset.mem_univ x) hx
  have hprod : (∑ x : Fin p, ∑ y : Fin p, b * (lam x * lam y)) =
      b * (∑ x : Fin p, lam x) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]
  rw [hdiag, hprod, add_div]

/-- **Expected trace of `B ^ 2` for an inverse-Wishart distribution.** For positive-definite `S`
and `p + 3 < ν`, `∫ B, (B * B).trace ∂inverseWishartMeasure ν S =`
`((ν - p - 1) * (S * S).trace + S.trace ^ 2) / ((ν - p - 3) * (ν - p - 1) * (ν - p))`. -/
theorem integral_trace_sq_inverseWishartMeasure {p : ℕ} {ν : ℝ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (hν : (p : ℝ) + 3 < ν) :
    ∫ B, ((B : Matrix (Fin p) (Fin p) ℝ) * (B : Matrix (Fin p) (Fin p) ℝ)).trace
        ∂TauCeti.Probability.inverseWishartMeasure ν S =
      ((ν - (p : ℝ) - 1) * (S * S).trace + S.trace ^ 2) /
        ((ν - (p : ℝ) - 3) * (ν - (p : ℝ) - 1) * (ν - (p : ℝ))) := by
  obtain ⟨C, lam, hCCt, hStr, hSStr, _, htr2⟩ := exists_spectral_congruence_factor hS
  have hm := integral_map
    (μ := TauCeti.Probability.inverseWishartMeasure ν (1 : Matrix (Fin p) (Fin p) ℝ))
    (φ := Matrix.GeneralLinearGroup.symmetricCongruence C)
    (f := fun B : SymMat p ↦
      ((B : Matrix (Fin p) (Fin p) ℝ) * (B : Matrix (Fin p) (Fin p) ℝ)).trace)
    (Matrix.GeneralLinearGroup.symmetricCongruence C).continuous.measurable.aemeasurable
    (continuous_subtypeVal.mul continuous_subtypeVal).matrix_trace.measurable.aestronglyMeasurable
  rw [iw_eq_map_congr hCCt, hm]
  simp_rw [htr2]
  rw [integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (integrable_sq_iw_one hν i j).const_mul _]
  set d := (ν - (p : ℝ) - 3) * (ν - (p : ℝ) - 1) * (ν - (p : ℝ))
  have h1 : ν - (p : ℝ) - 1 ≠ 0 := by linarith
  have h3 : ν - (p : ℝ) - 3 ≠ 0 := by linarith
  have h0 : ν - (p : ℝ) ≠ 0 := by linarith
  have hentry : ∀ i j : Fin p,
      (∫ B : SymMat p, ((B : Matrix (Fin p) (Fin p) ℝ) i j) ^ 2
          ∂TauCeti.Probability.inverseWishartMeasure ν 1) =
        ((if i = j then ν - (p : ℝ) - 1 else 0) + 1) / d := fun i j ↦ by
    rcases eq_or_ne i j with rfl | hij
    · simp only [↓reduceIte]; rw [integral_sq_coe_apply_diag_inverseWishartMeasure_one hν i]
      dsimp only [d]; field_simp [h1, h3, h0]; ring
    · simp only [hij, ↓reduceIte, zero_add]
      exact integral_sq_coe_apply_offDiag_inverseWishartMeasure_one hν hij
  have hsum : (∑ i : Fin p, ∫ B : SymMat p,
        (∑ j : Fin p, lam i * lam j * ((B : Matrix (Fin p) (Fin p) ℝ) i j) ^ 2)
        ∂TauCeti.Probability.inverseWishartMeasure ν 1) =
      ∑ i : Fin p, ∑ j : Fin p,
        lam i * lam j * (((if i = j then ν - (p : ℝ) - 1 else 0) + 1) / d) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (integrable_sq_iw_one hν i j).const_mul _]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, hentry i j]
  rw [hsum, sum_double_ite_diag, hStr, hSStr, one_mul]

/-- **Expected squared trace `B.trace ^ 2` for an inverse-Wishart distribution.** For
positive-definite `S` and `p + 3 < ν`, `∫ B, B.trace ^ 2 ∂inverseWishartMeasure ν S =`
`(2 * (S * S).trace + (ν - p - 2) * S.trace ^ 2) / ((ν - p - 3) * (ν - p - 1) * (ν - p))`. -/
theorem integral_sq_trace_inverseWishartMeasure {p : ℕ} {ν : ℝ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (hν : (p : ℝ) + 3 < ν) :
    ∫ B, ((B : Matrix (Fin p) (Fin p) ℝ).trace) ^ 2
        ∂TauCeti.Probability.inverseWishartMeasure ν S =
      (2 * (S * S).trace + (ν - (p : ℝ) - 2) * S.trace ^ 2) /
        ((ν - (p : ℝ) - 3) * (ν - (p : ℝ) - 1) * (ν - (p : ℝ))) := by
  obtain ⟨C, lam, hCCt, hStr, hSStr, htr1, _⟩ := exists_spectral_congruence_factor hS
  have hm := integral_map
    (μ := TauCeti.Probability.inverseWishartMeasure ν (1 : Matrix (Fin p) (Fin p) ℝ))
    (φ := Matrix.GeneralLinearGroup.symmetricCongruence C)
    (f := fun B : SymMat p ↦ ((B : Matrix (Fin p) (Fin p) ℝ).trace) ^ 2)
    (Matrix.GeneralLinearGroup.symmetricCongruence C).continuous.measurable.aemeasurable
    (continuous_subtypeVal.matrix_trace.pow 2).measurable.aestronglyMeasurable
  rw [iw_eq_map_congr hCCt, hm]
  have hexp : (fun B : SymMat p ↦
        ((Matrix.GeneralLinearGroup.symmetricCongruence C B :
          Matrix (Fin p) (Fin p) ℝ).trace) ^ 2) =
      fun B : SymMat p ↦ ∑ i : Fin p, ∑ j : Fin p, (lam i * lam j) *
        ((B : Matrix (Fin p) (Fin p) ℝ) i i * (B : Matrix (Fin p) (Fin p) ℝ) j j) := by
    funext B; rw [htr1 B, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (integrable_mul_iw_one hν i i j j).const_mul _]
  set d := (ν - (p : ℝ) - 3) * (ν - (p : ℝ) - 1) * (ν - (p : ℝ))
  have h1 : ν - (p : ℝ) - 1 ≠ 0 := by linarith
  have h3 : ν - (p : ℝ) - 3 ≠ 0 := by linarith
  have h0 : ν - (p : ℝ) ≠ 0 := by linarith
  have hentry : ∀ i j : Fin p,
      (∫ B : SymMat p,
          (B : Matrix (Fin p) (Fin p) ℝ) i i * (B : Matrix (Fin p) (Fin p) ℝ) j j
          ∂TauCeti.Probability.inverseWishartMeasure ν 1) =
        ((if i = j then (2 : ℝ) else 0) + (ν - (p : ℝ) - 2)) / d := fun i j ↦ by
    rcases eq_or_ne i j with rfl | hij
    · simp only [↓reduceIte, ← sq]
      rw [integral_sq_coe_apply_diag_inverseWishartMeasure_one hν i]
      dsimp only [d]; field_simp [h1, h3, h0]; ring
    · simp only [hij, ↓reduceIte, zero_add]
      exact integral_mul_coe_apply_diag_inverseWishartMeasure_one hν hij
  have hsum : (∑ i : Fin p, ∫ B : SymMat p,
        (∑ j : Fin p, (lam i * lam j) *
          ((B : Matrix (Fin p) (Fin p) ℝ) i i * (B : Matrix (Fin p) (Fin p) ℝ) j j))
        ∂TauCeti.Probability.inverseWishartMeasure ν 1) =
      ∑ i : Fin p, ∑ j : Fin p,
        lam i * lam j * (((if i = j then (2 : ℝ) else 0) + (ν - (p : ℝ) - 2)) / d) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (integrable_mul_iw_one hν i i j j).const_mul _]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, hentry i j]
  rw [hsum, sum_double_ite_diag, hStr, hSStr]

/-- At standard scale `S = 1` and `p + 3 < ν`, `∫ B, (B * B).trace ∂inverseWishartMeasure ν 1 =`
`((ν - 1) * p) / ((ν - p - 3) * (ν - p - 1) * (ν - p))`. -/
theorem integral_trace_sq_inverseWishartMeasure_one {p : ℕ} {ν : ℝ} (hν : (p : ℝ) + 3 < ν) :
    ∫ B, ((B : Matrix (Fin p) (Fin p) ℝ) * (B : Matrix (Fin p) (Fin p) ℝ)).trace
        ∂TauCeti.Probability.inverseWishartMeasure ν (1 : Matrix (Fin p) (Fin p) ℝ) =
      ((ν - 1) * (p : ℝ)) / ((ν - (p : ℝ) - 3) * (ν - (p : ℝ) - 1) * (ν - (p : ℝ))) := by
  rw [integral_trace_sq_inverseWishartMeasure Matrix.PosDef.one hν]
  simp only [Matrix.mul_one, Matrix.trace_one, Fintype.card_fin]
  congr 1; ring

/-- At standard scale `S = 1` and `p + 3 < ν`, `∫ B, B.trace ^ 2 ∂inverseWishartMeasure ν 1 =`
`(p * (p * (ν - p - 2) + 2)) / ((ν - p - 3) * (ν - p - 1) * (ν - p))`. -/
theorem integral_sq_trace_inverseWishartMeasure_one {p : ℕ} {ν : ℝ} (hν : (p : ℝ) + 3 < ν) :
    ∫ B, ((B : Matrix (Fin p) (Fin p) ℝ).trace) ^ 2
        ∂TauCeti.Probability.inverseWishartMeasure ν (1 : Matrix (Fin p) (Fin p) ℝ) =
      ((p : ℝ) * ((p : ℝ) * (ν - (p : ℝ) - 2) + 2)) /
        ((ν - (p : ℝ) - 3) * (ν - (p : ℝ) - 1) * (ν - (p : ℝ))) := by
  rw [integral_sq_trace_inverseWishartMeasure Matrix.PosDef.one hν]
  simp only [Matrix.mul_one, Matrix.trace_one, Fintype.card_fin]
  congr 1; ring

/-! ### 4. Standard matrix-normal sample-Gram corollaries and concrete witness -/

private def sampleMatrixFromCols {p N : ℕ} (Z : Fin N → EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin p) (Fin N) ℝ := Matrix.of fun i r ↦ Z r i

private theorem map_sampleMatrixFromCols_pi_one {p N : ℕ} :
    (Measure.pi fun _ : Fin N ↦
        multivariateGaussian 0 (1 : Matrix (Fin p) (Fin p) ℝ)).map sampleMatrixFromCols =
      TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin p) (Fin N) ℝ) 1 1 := by
  classical
  have hm_cols : Measurable (sampleMatrixFromCols (p := p) (N := N)) := by
    unfold sampleMatrixFromCols; fun_prop
  simp_rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi, WithLp.ofLp_zero, Pi.zero_apply]
  rw [← Measure.pi_map_pi (fun _ : Fin N ↦ (by fun_prop :
      AEMeasurable (WithLp.toLp 2) (Measure.pi fun _ : Fin p ↦ gaussianReal 0 1))),
    Measure.map_map hm_cols (by fun_prop),
    TauCeti.Probability.matrixNormalMeasure_of_posSemidef 0 Matrix.PosSemidef.one
      Matrix.PosSemidef.one,
    Matrix.one_kronecker_one, Matrix.vec_zero, WithLp.toLp_zero, multivariateGaussian_zero_one,
    ← map_pi_eq_stdGaussian,
    Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop)]
  let e : Fin N × Fin p ≃ (Σ _ : Fin N, Fin p) := (Equiv.sigmaEquivProd (Fin N) (Fin p)).symm
  have hflat := (TauCeti.measurePreserving_piCurry
    (fun _ : Fin N ↦ fun _ : Fin p ↦ (gaussianReal 0 1 : Measure ℝ))).comp
      (measurePreserving_piCongrLeft
        (fun _ : (Σ _ : Fin N, Fin p) ↦ (gaussianReal 0 1 : Measure ℝ)) e)
  rw [← hflat.map_eq, Measure.map_map (hm_cols.comp (by fun_prop)) (by fun_prop)]
  congr 1; funext z; ext i r
  simp only [Function.comp_apply, sampleMatrixFromCols, Matrix.of_apply,
    MeasurableEquiv.coe_piCurry, Sigma.curry, TauCeti.matrixVecMeasurableEquiv_symm_apply]
  exact MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : (Σ _ : Fin N, Fin p) ↦ ℝ) e z (r, i)

private def symmetricInvSampleGram {p N : ℕ} (M : Matrix (Fin p) (Fin N) ℝ) : SymMat p :=
  TauCeti.symmetricInv ⟨M * Mᵀ, Matrix.isHermitian_iff_isSelfAdjoint.1
    (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_mul_conjTranspose_self M)⟩

private theorem coe_symmetricInvSampleGram {p N : ℕ} (M : Matrix (Fin p) (Fin N) ℝ) :
    (symmetricInvSampleGram M : Matrix (Fin p) (Fin p) ℝ) = (M * Mᵀ)⁻¹ :=
  TauCeti.coe_symmetricInv _

private theorem hasLaw_symmetricInvSampleGram_matrixNormal_zero_one
    {p N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Matrix (Fin p) (Fin N) ℝ}
    (hX : HasLaw X (TauCeti.Probability.matrixNormalMeasure 0 1 1) P) (hpN : p ≤ N) :
    HasLaw (fun ω ↦ symmetricInvSampleGram (X ω))
      (TauCeti.Probability.inverseWishartMeasure (N : ℝ) 1) P := by
  have hm_cols : Measurable (sampleMatrixFromCols (p := p) (N := N)) := by
    unfold sampleMatrixFromCols; fun_prop
  have hgram : Measurable fun M : Matrix (Fin p) (Fin N) ℝ ↦
      (⟨M * Mᵀ, Matrix.isHermitian_iff_isSelfAdjoint.1
        (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.isHermitian_mul_conjTranspose_self M)⟩ : SymMat p) :=
    (TauCeti.measurable_matrix_mul.comp
      (measurable_id.prodMk continuous_id.matrix_transpose.measurable)).subtype_mk
  have hmap_gram : (TauCeti.Probability.matrixNormalMeasure
        (0 : Matrix (Fin p) (Fin N) ℝ) 1 1).map
        (fun M ↦ (⟨M * Mᵀ, Matrix.isHermitian_iff_isSelfAdjoint.1
          (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
            Matrix.isHermitian_mul_conjTranspose_self M)⟩ : SymMat p)) =
      TauCeti.Probability.nonsingularWishartMeasure (N : ℝ) 1 := by
    rw [← map_sampleMatrixFromCols_pi_one, Measure.map_map hgram hm_cols,
      ← TauCeti.Probability.wishartGramMeasure_eq_nonsingularWishartMeasure Matrix.PosDef.one hpN,
      TauCeti.Probability.wishartGramMeasure_eq_map_pi]
    congr 1; funext Z; refine Subtype.ext ?_; ext i j
    simp [sampleMatrixFromCols, TauCeti.Probability.coe_wishartGram, Matrix.mul_apply,
      Matrix.sum_apply, Matrix.vecMulVec_apply]
  have hmap_inv : (TauCeti.Probability.matrixNormalMeasure
        (0 : Matrix (Fin p) (Fin N) ℝ) 1 1).map symmetricInvSampleGram =
      TauCeti.Probability.inverseWishartMeasure (N : ℝ) 1 := by
    change (TauCeti.Probability.matrixNormalMeasure 0 1 1).map (TauCeti.symmetricInv ∘ _) = _
    rw [← Measure.map_map TauCeti.measurable_symmetricInv hgram, hmap_gram,
      TauCeti.Probability.inverseWishartMeasure_def, inv_one]
  exact HasLaw.fun_comp ⟨(TauCeti.measurable_symmetricInv.comp hgram).aemeasurable, hmap_inv⟩ hX

/-- **Expected trace of `(X * Xᵀ)⁻¹` for a standard matrix-normal matrix.** When `X` has law
`matrixNormalMeasure 0 1 1` on `p × N` matrices with `p + 1 < N`,
`∫ ω, ((X ω * (X ω)ᵀ)⁻¹).trace ∂P = p / (N - p - 1)`. -/
theorem HasLaw.integral_trace_inv_mul_transpose_matrixNormal_zero_one
    {p N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Matrix (Fin p) (Fin N) ℝ}
    (hX : HasLaw X (TauCeti.Probability.matrixNormalMeasure 0 1 1) P) (hN : p + 1 < N) :
    ∫ ω, ((X ω * (X ω)ᵀ)⁻¹).trace ∂P = (p : ℝ) / ((N : ℝ) - (p : ℝ) - 1) := by
  have hIW := hasLaw_symmetricInvSampleGram_matrixNormal_zero_one hX (by omega)
  simp_rw [← coe_symmetricInvSampleGram]
  exact (hIW.integral_comp (f := fun B : SymMat p ↦ (B : Matrix (Fin p) (Fin p) ℝ).trace)
    (continuous_subtypeVal.matrix_trace.measurable.aestronglyMeasurable)).trans
    (integral_trace_inverseWishartMeasure_one (by exact_mod_cast hN))

/-- **Expected trace of `((X * Xᵀ)⁻¹) ^ 2` for a standard matrix-normal matrix.** When `X` has law
`matrixNormalMeasure 0 1 1` on `p × N` matrices with `p + 3 < N`,
`∫ ω, (((X ω * (X ω)ᵀ)⁻¹) * ((X ω * (X ω)ᵀ)⁻¹)).trace ∂P =`
`((N - 1) * p) / ((N - p - 3) * (N - p - 1) * (N - p))`. -/
theorem HasLaw.integral_trace_sq_inv_mul_transpose_matrixNormal_zero_one
    {p N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Matrix (Fin p) (Fin N) ℝ}
    (hX : HasLaw X (TauCeti.Probability.matrixNormalMeasure 0 1 1) P) (hN : p + 3 < N) :
    ∫ ω, (((X ω * (X ω)ᵀ)⁻¹) * ((X ω * (X ω)ᵀ)⁻¹)).trace ∂P =
      (((N : ℝ) - 1) * (p : ℝ)) /
        (((N : ℝ) - (p : ℝ) - 3) * ((N : ℝ) - (p : ℝ) - 1) * ((N : ℝ) - (p : ℝ))) := by
  have hIW := hasLaw_symmetricInvSampleGram_matrixNormal_zero_one hX (by omega)
  simp_rw [← coe_symmetricInvSampleGram]
  exact (hIW.integral_comp (f := fun B : SymMat p ↦
      ((B : Matrix (Fin p) (Fin p) ℝ) * (B : Matrix (Fin p) (Fin p) ℝ)).trace)
    ((continuous_subtypeVal.mul
      continuous_subtypeVal).matrix_trace.measurable.aestronglyMeasurable)).trans
    (integral_trace_sq_inverseWishartMeasure_one (by exact_mod_cast hN))

/-- **Expected squared trace `(((X * Xᵀ)⁻¹).trace) ^ 2` for a standard matrix-normal matrix.**
When `X` has law `matrixNormalMeasure 0 1 1` on `p × N` matrices with `p + 3 < N`,
`∫ ω, (((X ω * (X ω)ᵀ)⁻¹).trace) ^ 2 ∂P =`
`(p * (p * (N - p - 2) + 2)) / ((N - p - 3) * (N - p - 1) * (N - p))`. -/
theorem HasLaw.integral_sq_trace_inv_mul_transpose_matrixNormal_zero_one
    {p N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Matrix (Fin p) (Fin N) ℝ}
    (hX : HasLaw X (TauCeti.Probability.matrixNormalMeasure 0 1 1) P) (hN : p + 3 < N) :
    ∫ ω, (((X ω * (X ω)ᵀ)⁻¹).trace) ^ 2 ∂P =
      ((p : ℝ) * ((p : ℝ) * ((N : ℝ) - (p : ℝ) - 2) + 2)) /
        (((N : ℝ) - (p : ℝ) - 3) * ((N : ℝ) - (p : ℝ) - 1) * ((N : ℝ) - (p : ℝ))) := by
  have hIW := hasLaw_symmetricInvSampleGram_matrixNormal_zero_one hX (by omega)
  simp_rw [← coe_symmetricInvSampleGram]
  exact (hIW.integral_comp (f := fun B : SymMat p ↦ ((B : Matrix (Fin p) (Fin p) ℝ).trace) ^ 2)
    ((continuous_subtypeVal.matrix_trace.pow 2).measurable.aestronglyMeasurable)).trans
    (integral_sq_trace_inverseWishartMeasure_one (by exact_mod_cast hN))

/-- **Non-integrability of `((X * Xᵀ)⁻¹).trace` at `p ≤ N ≤ p + 1`.** For `0 < p` and `X` with law
`matrixNormalMeasure 0 1 1` on `p × N` matrices where `p ≤ N ≤ p + 1`, `((X ω * (X ω)ᵀ)⁻¹).trace`
is not integrable. -/
theorem HasLaw.not_integrable_trace_inv_mul_transpose_matrixNormal_zero_one
    {p N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Matrix (Fin p) (Fin N) ℝ}
    (hX : HasLaw X (TauCeti.Probability.matrixNormalMeasure 0 1 1) P)
    (hp : 0 < p) (hpN : p ≤ N) (hN : N ≤ p + 1) :
    ¬ Integrable (fun ω ↦ ((X ω * (X ω)ᵀ)⁻¹).trace) P := by
  intro hint
  have hIW := hasLaw_symmetricInvSampleGram_matrixNormal_zero_one hX hpN
  simp_rw [← coe_symmetricInvSampleGram] at hint
  refine not_integrable_trace_inverseWishartMeasure hp Matrix.PosDef.one
    (ν := (N : ℝ)) (by have : (p : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 hpN; linarith)
    (by exact_mod_cast hN) ?_
  rw [← hIW.map_eq]
  exact (integrable_map_measure
    (continuous_subtypeVal.matrix_trace.measurable.aestronglyMeasurable)
    hIW.aemeasurable).2 hint

/-- **Non-integrability of `(((X * Xᵀ)⁻¹) ^ 2).trace` at `p ≤ N ≤ p + 3`.** For `0 < p` and `X`
with law `matrixNormalMeasure 0 1 1` on `p × N` matrices where `p ≤ N ≤ p + 3`,
`(((X ω * (X ω)ᵀ)⁻¹) * ((X ω * (X ω)ᵀ)⁻¹)).trace` is not integrable. -/
theorem HasLaw.not_integrable_trace_sq_inv_mul_transpose_matrixNormal_zero_one
    {p N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Matrix (Fin p) (Fin N) ℝ}
    (hX : HasLaw X (TauCeti.Probability.matrixNormalMeasure 0 1 1) P)
    (hp : 0 < p) (hpN : p ≤ N) (hN : N ≤ p + 3) :
    ¬ Integrable (fun ω ↦ (((X ω * (X ω)ᵀ)⁻¹) * ((X ω * (X ω)ᵀ)⁻¹)).trace) P := by
  intro hint
  have hIW := hasLaw_symmetricInvSampleGram_matrixNormal_zero_one hX hpN
  simp_rw [← coe_symmetricInvSampleGram] at hint
  refine not_integrable_trace_sq_inverseWishartMeasure hp Matrix.PosDef.one
    (ν := (N : ℝ)) (by have : (p : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 hpN; linarith)
    (by exact_mod_cast hN) ?_
  rw [← hIW.map_eq]
  exact (integrable_map_measure
    ((continuous_subtypeVal.mul
      continuous_subtypeVal).matrix_trace.measurable.aestronglyMeasurable)
    hIW.aemeasurable).2 hint

/-- **Non-integrability of `(((X * Xᵀ)⁻¹).trace) ^ 2` at `p ≤ N ≤ p + 3`.** For `0 < p` and `X`
with law `matrixNormalMeasure 0 1 1` on `p × N` matrices where `p ≤ N ≤ p + 3`,
`(((X ω * (X ω)ᵀ)⁻¹).trace) ^ 2` is not integrable. -/
theorem HasLaw.not_integrable_sq_trace_inv_mul_transpose_matrixNormal_zero_one
    {p N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Matrix (Fin p) (Fin N) ℝ}
    (hX : HasLaw X (TauCeti.Probability.matrixNormalMeasure 0 1 1) P)
    (hp : 0 < p) (hpN : p ≤ N) (hN : N ≤ p + 3) :
    ¬ Integrable (fun ω ↦ (((X ω * (X ω)ᵀ)⁻¹).trace) ^ 2) P := by
  intro hint
  have hIW := hasLaw_symmetricInvSampleGram_matrixNormal_zero_one hX hpN
  simp_rw [← coe_symmetricInvSampleGram] at hint
  refine not_integrable_sq_trace_inverseWishartMeasure hp Matrix.PosDef.one
    (ν := (N : ℝ)) (by have : (p : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 hpN; linarith)
    (by exact_mod_cast hN) ?_
  rw [← hIW.map_eq]
  exact (integrable_map_measure
    ((continuous_subtypeVal.matrix_trace.pow 2).measurable.aestronglyMeasurable)
    hIW.aemeasurable).2 hint

/-- **Concrete witness at dimension `p = 2` and degree `ν = 6`.** Under the `2 × 2` standard
inverse-Wishart law of degree `6`, `B.trace` has expectation `2 / 3`, `(B * B).trace` has
expectation `5 / 6`, and `B.trace ^ 2` has expectation `1`, whereas at the boundary degree `ν = 5`
neither `(B * B).trace` nor `B.trace ^ 2` is integrable. -/
theorem inverseWishartMoments_fin_two_six_witness :
    (∫ B, (B : Matrix (Fin 2) (Fin 2) ℝ).trace
        ∂TauCeti.Probability.inverseWishartMeasure 6 (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 2 / 3 ∧
      (∫ B, ((B : Matrix (Fin 2) (Fin 2) ℝ) * (B : Matrix (Fin 2) (Fin 2) ℝ)).trace
        ∂TauCeti.Probability.inverseWishartMeasure 6 (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 5 / 6 ∧
      (∫ B, ((B : Matrix (Fin 2) (Fin 2) ℝ).trace) ^ 2
        ∂TauCeti.Probability.inverseWishartMeasure 6 (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 ∧
      ¬ Integrable (fun B : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) ↦
          ((B : Matrix (Fin 2) (Fin 2) ℝ) * (B : Matrix (Fin 2) (Fin 2) ℝ)).trace)
        (TauCeti.Probability.inverseWishartMeasure 5 (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      ¬ Integrable (fun B : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) ↦
          ((B : Matrix (Fin 2) (Fin 2) ℝ).trace) ^ 2)
        (TauCeti.Probability.inverseWishartMeasure 5 (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [integral_trace_inverseWishartMeasure_one (by norm_num)]; norm_num
  · rw [integral_trace_sq_inverseWishartMeasure_one (by norm_num)]; norm_num
  · rw [integral_sq_trace_inverseWishartMeasure_one (by norm_num)]; norm_num
  · exact not_integrable_trace_sq_inverseWishartMeasure (by decide) Matrix.PosDef.one
      (by norm_num) (by norm_num)
  · exact not_integrable_sq_trace_inverseWishartMeasure (by decide) Matrix.PosDef.one
      (by norm_num) (by norm_num)

end ProbabilityTheory
