module

public import PaperLib.Probability.Distributions.GeneralizedInverseGaussian
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Inv
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Density

import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.SpecialFunctions.MultivariateGamma.Integral
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# The Matrix-Variate Generalized Inverse Gaussian Distribution

This module defines the canonical matrix-variate generalized inverse Gaussian (`MGIG`) kernel,
normalizing constant, densities, and probability measure on the real symmetric matrix space
`selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ)` against `TauCeti.symmetricLebesgue r`.

## Main definitions

* `ProbabilityTheory.mgigKernel`, `ProbabilityTheory.mgigNormConst`,
  `ProbabilityTheory.mgigPDFReal`, `ProbabilityTheory.mgigPDF`,
  `ProbabilityTheory.mgigMeasure`: unnormalized `MGIG` density kernel on positive-definite
  matrices, normalizing constant over the positive-definite cone, real- and `ℝ≥0∞`-valued
  densities, and the `MGIG` probability measure (totalized to `0` outside `a.PosDef ∧ b.PosDef`).

## Main results

* `ProbabilityTheory.integrableOn_mgigKernel_posDef`, `ProbabilityTheory.mgigNormConst_pos`,
  `ProbabilityTheory.isProbabilityMeasure_mgigMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_mgigMeasure_iff`,
  `ProbabilityTheory.ae_posDef_mgigMeasure`: cone integrability, positivity of the normalizing
  constant, probability normalization, and positive-definite support.
* `ProbabilityTheory.hasPDF_of_hasLaw_mgigMeasure`,
  `ProbabilityTheory.pdf_eq_mgigPDF_of_hasLaw_mgigMeasure`,
  `ProbabilityTheory.rnDeriv_mgigMeasure`: Radon--Nikodym density interface against
  `TauCeti.symmetricLebesgue r`.
* `ProbabilityTheory.mgigNormConst_neg_swap`, `ProbabilityTheory.map_symmetricInv_mgigMeasure`:
  reciprocity invariance of the normalizing constant and pushforward law under symmetric matrix
  inversion `TauCeti.symmetricInv`.
* `ProbabilityTheory.mgigNormConst_fin_one`,
  `ProbabilityTheory.map_symmetricFinOneEquiv_mgigMeasure`: exact one-dimensional reduction to
  `ProbabilityTheory.gigMeasure lam (2 * a 0 0) (2 * b 0 0)`.
* `ProbabilityTheory.mgigMeasure_finOne_isProbabilityMeasure`,
  `ProbabilityTheory.mgigMeasure_finTwo_isProbabilityMeasure`,
  `ProbabilityTheory.mgigMeasure_not_posDef_witness`: concrete `Fin 1` and `Fin 2` non-vacuity
  and boundary witnesses.

## References

* Gérard Letac, Mauro Piccioni, Jacek Wesołowski, *GIG random matrices and a Yang-Baxter
  extension of the Matsumoto-Yor property*, arXiv:2602.12713 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set TauCeti
open scoped BigOperators ENNReal Matrix ProbabilityTheory

namespace ProbabilityTheory

/-! ### Kernel, normalizing constant, densities, and measure -/

section Definitions

variable {r : ℕ}

/-- Unnormalized matrix-variate generalized inverse Gaussian (`MGIG`) density kernel on
`Matrix (Fin r) (Fin r) ℝ`, supported on the positive-definite cone and vanishing outside. -/
def mgigKernel (lam : ℝ) (a b : Matrix (Fin r) (Fin r) ℝ) (x : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  Set.indicator {M : Matrix (Fin r) (Fin r) ℝ | M.PosDef}
    (fun M ↦ M.det ^ (lam - ((r : ℝ) + 1) / 2) *
      Real.exp (-(a * M).trace - (b * M⁻¹).trace)) x

theorem mgigKernel_def (lam : ℝ) (a b x : Matrix (Fin r) (Fin r) ℝ) :
    mgigKernel lam a b x =
      Set.indicator {M : Matrix (Fin r) (Fin r) ℝ | M.PosDef}
        (fun M ↦ M.det ^ (lam - ((r : ℝ) + 1) / 2) *
          Real.exp (-(a * M).trace - (b * M⁻¹).trace)) x := rfl

@[simp]
theorem mgigKernel_of_posDef (lam : ℝ) (a b : Matrix (Fin r) (Fin r) ℝ)
    {x : Matrix (Fin r) (Fin r) ℝ} (hx : x.PosDef) :
    mgigKernel lam a b x =
      x.det ^ (lam - ((r : ℝ) + 1) / 2) * Real.exp (-(a * x).trace - (b * x⁻¹).trace) :=
  Set.indicator_of_mem hx _

@[simp]
theorem mgigKernel_of_not_posDef (lam : ℝ) (a b : Matrix (Fin r) (Fin r) ℝ)
    {x : Matrix (Fin r) (Fin r) ℝ} (hx : ¬x.PosDef) :
    mgigKernel lam a b x = 0 :=
  Set.indicator_of_notMem hx _

/-- `mgigKernel lam a b x` is nonnegative everywhere. -/
theorem mgigKernel_nonneg (lam : ℝ) (a b x : Matrix (Fin r) (Fin r) ℝ) :
    0 ≤ mgigKernel lam a b x := by
  by_cases hx : x.PosDef
  · rw [mgigKernel_of_posDef lam a b hx]
    exact mul_nonneg (Real.rpow_nonneg hx.det_pos.le _) (Real.exp_nonneg _)
  · simp [hx]

/-- Strict positivity characterization of `mgigKernel lam a b x`. -/
theorem mgigKernel_pos_iff (lam : ℝ) (a b x : Matrix (Fin r) (Fin r) ℝ) :
    0 < mgigKernel lam a b x ↔ x.PosDef := by
  refine ⟨fun hpos ↦ ?_, fun hx ↦ ?_⟩
  · by_contra hx
    simp [hx] at hpos
  · rw [mgigKernel_of_posDef lam a b hx]
    exact mul_pos (Real.rpow_pos_of_pos hx.det_pos _) (Real.exp_pos _)

/-- Borel measurability of `mgigKernel lam a b` on `Matrix (Fin r) (Fin r) ℝ`. -/
@[fun_prop]
theorem measurable_mgigKernel (lam : ℝ) (a b : Matrix (Fin r) (Fin r) ℝ) :
    Measurable (mgigKernel lam a b) := by
  rw [funext (mgigKernel_def lam a b)]
  refine Measurable.indicator ?_ TauCeti.measurableSet_setOfPred_posDef
  have hdet : Measurable fun M : Matrix (Fin r) (Fin r) ℝ ↦ M.det :=
    (Continuous.matrix_det continuous_id).measurable
  have htr1 : Measurable fun M : Matrix (Fin r) (Fin r) ℝ ↦ (a * M).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun k _ ↦
      measurable_const.mul (measurable_id.eval_matrix (i := k) (j := i))
  have htr2 : Measurable fun M : Matrix (Fin r) (Fin r) ℝ ↦ (b * M⁻¹).trace := by
    have hinv : Measurable fun M : Matrix (Fin r) (Fin r) ℝ ↦ M⁻¹ :=
      TauCeti.measurable_matrix_inv
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun k _ ↦
      measurable_const.mul (hinv.eval_matrix (i := k) (j := i))
  exact (hdet.pow_const _).mul (Real.measurable_exp.comp (htr1.neg.sub htr2))

/-- Normalizing constant of the `MGIG(lam, a, b)` distribution on real symmetric `r × r`
matrices with respect to `TauCeti.symmetricLebesgue r`. -/
def mgigNormConst (lam : ℝ) (a b : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  ∫ X in {X : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ) |
      (X : Matrix (Fin r) (Fin r) ℝ).PosDef},
    mgigKernel lam a b (X : Matrix (Fin r) (Fin r) ℝ) ∂TauCeti.symmetricLebesgue r

theorem mgigNormConst_def (lam : ℝ) (a b : Matrix (Fin r) (Fin r) ℝ) :
    mgigNormConst lam a b =
      ∫ X in {X : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ) |
          (X : Matrix (Fin r) (Fin r) ℝ).PosDef},
        mgigKernel lam a b (X : Matrix (Fin r) (Fin r) ℝ) ∂TauCeti.symmetricLebesgue r := rfl

/-- Real-valued `MGIG(lam, a, b)` probability density function on
`selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ)`, vanishing outside the valid parameter
domain `a.PosDef ∧ b.PosDef` and outside the positive-definite cone. -/
def mgigPDFReal (lam : ℝ) (a b : Matrix (Fin r) (Fin r) ℝ)
    (X : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ)) : ℝ :=
  @ite _ (a.PosDef ∧ b.PosDef) (Classical.propDecidable _)
    (mgigKernel lam a b (X : Matrix (Fin r) (Fin r) ℝ) / mgigNormConst lam a b) 0

theorem mgigPDFReal_def (lam : ℝ) (a b : Matrix (Fin r) (Fin r) ℝ)
    (X : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ)) :
    mgigPDFReal lam a b X =
      @ite _ (a.PosDef ∧ b.PosDef) (Classical.propDecidable _)
        (mgigKernel lam a b (X : Matrix (Fin r) (Fin r) ℝ) / mgigNormConst lam a b) 0 := rfl

/-- Quotient form of `mgigPDFReal` on the valid parameter domain `a.PosDef ∧ b.PosDef`. -/
theorem mgigPDFReal_eq_div_of_valid (lam : ℝ) {a b : Matrix (Fin r) (Fin r) ℝ}
    (ha : a.PosDef) (hb : b.PosDef)
    (X : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ)) :
    mgigPDFReal lam a b X =
      mgigKernel lam a b (X : Matrix (Fin r) (Fin r) ℝ) / mgigNormConst lam a b := by
  rw [mgigPDFReal_def]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨ha, hb⟩)

@[simp]
theorem mgigPDFReal_of_posDef (lam : ℝ) {a b : Matrix (Fin r) (Fin r) ℝ}
    (ha : a.PosDef) (hb : b.PosDef)
    {X : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ)}
    (hX : (X : Matrix (Fin r) (Fin r) ℝ).PosDef) :
    mgigPDFReal lam a b X =
      ((X : Matrix (Fin r) (Fin r) ℝ).det ^ (lam - ((r : ℝ) + 1) / 2) *
          Real.exp (-(a * (X : Matrix (Fin r) (Fin r) ℝ)).trace -
            (b * (X : Matrix (Fin r) (Fin r) ℝ)⁻¹).trace)) /
        mgigNormConst lam a b := by
  rw [mgigPDFReal_eq_div_of_valid lam ha hb X, mgigKernel_of_posDef lam a b hX]

@[simp]
theorem mgigPDFReal_of_not_posDef (lam : ℝ) (a b : Matrix (Fin r) (Fin r) ℝ)
    {X : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ)}
    (hX : ¬(X : Matrix (Fin r) (Fin r) ℝ).PosDef) :
    mgigPDFReal lam a b X = 0 := by
  rw [mgigPDFReal_def]
  split_ifs with h
  · simp [hX]
  · rfl

@[simp]
theorem mgigPDFReal_of_not_valid (lam : ℝ) {a b : Matrix (Fin r) (Fin r) ℝ}
    (h : ¬(a.PosDef ∧ b.PosDef))
    (X : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ)) :
    mgigPDFReal lam a b X = 0 := by
  rw [mgigPDFReal_def]
  split_ifs
  rfl

/-- Borel measurability of `mgigPDFReal lam a b`. -/
@[fun_prop]
theorem measurable_mgigPDFReal (lam : ℝ) (a b : Matrix (Fin r) (Fin r) ℝ) :
    Measurable (mgigPDFReal lam a b) := by
  rw [funext (mgigPDFReal_def lam a b)]
  split_ifs with h
  · exact ((measurable_mgigKernel lam a b).comp measurable_subtypeVal).div_const _
  · exact measurable_const

/-- `ℝ≥0∞`-valued `MGIG(lam, a, b)` density function on
`selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ)`. -/
def mgigPDF (lam : ℝ) (a b : Matrix (Fin r) (Fin r) ℝ)
    (X : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (mgigPDFReal lam a b X)

theorem mgigPDF_eq_ofReal (lam : ℝ) (a b : Matrix (Fin r) (Fin r) ℝ)
    (X : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ)) :
    mgigPDF lam a b X = ENNReal.ofReal (mgigPDFReal lam a b X) := rfl

@[simp]
theorem mgigPDF_of_posDef (lam : ℝ) {a b : Matrix (Fin r) (Fin r) ℝ}
    (ha : a.PosDef) (hb : b.PosDef)
    {X : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ)}
    (hX : (X : Matrix (Fin r) (Fin r) ℝ).PosDef) :
    mgigPDF lam a b X = ENNReal.ofReal
      (((X : Matrix (Fin r) (Fin r) ℝ).det ^ (lam - ((r : ℝ) + 1) / 2) *
          Real.exp (-(a * (X : Matrix (Fin r) (Fin r) ℝ)).trace -
            (b * (X : Matrix (Fin r) (Fin r) ℝ)⁻¹).trace)) /
        mgigNormConst lam a b) := by
  rw [mgigPDF_eq_ofReal, mgigPDFReal_of_posDef lam ha hb hX]

@[simp]
theorem mgigPDF_of_not_posDef (lam : ℝ) (a b : Matrix (Fin r) (Fin r) ℝ)
    {X : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ)}
    (hX : ¬(X : Matrix (Fin r) (Fin r) ℝ).PosDef) :
    mgigPDF lam a b X = 0 := by
  simp [mgigPDF_eq_ofReal, hX]

@[simp]
theorem mgigPDF_of_not_valid (lam : ℝ) {a b : Matrix (Fin r) (Fin r) ℝ}
    (h : ¬(a.PosDef ∧ b.PosDef))
    (X : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ)) :
    mgigPDF lam a b X = 0 := by
  simp [mgigPDF_eq_ofReal, h]

@[simp]
theorem mgigPDF_ne_top (lam : ℝ) (a b : Matrix (Fin r) (Fin r) ℝ)
    (X : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ)) :
    mgigPDF lam a b X ≠ ⊤ := ENNReal.ofReal_ne_top

/-- Borel measurability of `mgigPDF lam a b`. -/
@[fun_prop]
theorem measurable_mgigPDF (lam : ℝ) (a b : Matrix (Fin r) (Fin r) ℝ) :
    Measurable (mgigPDF lam a b) :=
  (measurable_mgigPDFReal lam a b).ennreal_ofReal

/-- Matrix-variate generalized inverse Gaussian measure `MGIG(lam, a, b)` on
`selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ)` with respect to `TauCeti.symmetricLebesgue r`,
totalized to `0` outside the valid parameter domain `a.PosDef ∧ b.PosDef`. -/
def mgigMeasure (lam : ℝ) (a b : Matrix (Fin r) (Fin r) ℝ) :
    Measure (selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ)) :=
  @ite _ (a.PosDef ∧ b.PosDef) (Classical.propDecidable _)
    ((TauCeti.symmetricLebesgue r).withDensity (mgigPDF lam a b)) 0

theorem mgigMeasure_def (lam : ℝ) (a b : Matrix (Fin r) (Fin r) ℝ) :
    mgigMeasure lam a b =
      @ite _ (a.PosDef ∧ b.PosDef) (Classical.propDecidable _)
        ((TauCeti.symmetricLebesgue r).withDensity (mgigPDF lam a b)) 0 := rfl

/-- On the valid parameter domain `a.PosDef ∧ b.PosDef`, `mgigMeasure lam a b` is
`TauCeti.symmetricLebesgue r` weighted by `mgigPDF lam a b`. -/
theorem mgigMeasure_of_posDef (lam : ℝ) {a b : Matrix (Fin r) (Fin r) ℝ}
    (ha : a.PosDef) (hb : b.PosDef) :
    mgigMeasure lam a b = (TauCeti.symmetricLebesgue r).withDensity (mgigPDF lam a b) := by
  rw [mgigMeasure_def]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨ha, hb⟩)

@[simp]
theorem mgigMeasure_of_not_valid (lam : ℝ) {a b : Matrix (Fin r) (Fin r) ℝ}
    (h : ¬(a.PosDef ∧ b.PosDef)) :
    mgigMeasure lam a b = 0 := by
  rw [mgigMeasure_def]
  split_ifs
  rfl

end Definitions

/-! ### Cone integrability, normalization, and density properties -/

section IntegrabilityAndNormalization

variable {r : ℕ}

private lemma exists_pos_trace_mul_ge {A : Matrix (Fin r) (Fin r) ℝ}
    (hr : 0 < r) (hA : A.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : Matrix (Fin r) (Fin r) ℝ, X.PosDef → c * X.trace ≤ (A * X).trace := by
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  let c : ℝ := Finset.univ.inf' Finset.univ_nonempty hA.1.eigenvalues
  have hc : 0 < c := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact hA.eigenvalues_pos i
  refine ⟨c, hc, fun X hX ↦ ?_⟩
  let U : Matrix (Fin r) (Fin r) ℝ := (hA.1.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)
  have hA_spec : A = U * Matrix.diagonal hA.1.eigenvalues * Uᵀ := by
    have hspec := hA.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Function.comp_def] using hspec
  let Y : Matrix (Fin r) (Fin r) ℝ := Uᵀ * X * U
  have hY_diag : ∀ i : Fin r, 0 ≤ Y i i := fun i ↦ by
    have hquad : 0 ≤ star (U *ᵥ Pi.single i 1) ⬝ᵥ (X *ᵥ (U *ᵥ Pi.single i 1)) := by
      simpa using hX.posSemidef.re_dotProduct_nonneg (U *ᵥ Pi.single i 1)
    have hcol : Y i i = star (U *ᵥ Pi.single i 1) ⬝ᵥ (X *ᵥ (U *ᵥ Pi.single i 1)) := by
      simp only [Y, star_trivial, dotProduct, Matrix.mulVec, Matrix.mul_apply,
        Matrix.transpose_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rwa [hcol]
  have htrX : X.trace = ∑ i : Fin r, Y i i := by
    calc X.trace = (1 * X).trace := by rw [Matrix.one_mul]
      _ = (U * Uᵀ * X).trace := by
          have hUU : U * Uᵀ = 1 := by
            simpa [U, Matrix.star_eq_conjTranspose,
              Matrix.conjTranspose_eq_transpose_of_trivial] using
              Unitary.mul_star_self_of_mem hA.1.eigenvectorUnitary.property
          rw [hUU]
      _ = (U * (Uᵀ * X)).trace := by rw [Matrix.mul_assoc]
      _ = (Uᵀ * X * U).trace := Matrix.trace_mul_comm U (Uᵀ * X)
      _ = ∑ i : Fin r, Y i i := rfl
  have htrAX : (A * X).trace = ∑ i : Fin r, hA.1.eigenvalues i * Y i i := by
    calc (A * X).trace
        = ((U * Matrix.diagonal hA.1.eigenvalues * Uᵀ) * X).trace := by
            conv_lhs => rw [hA_spec]
      _ = (U * (Matrix.diagonal hA.1.eigenvalues * (Uᵀ * X))).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal hA.1.eigenvalues * Y).trace := by
            rw [Matrix.trace_mul_comm U]
            dsimp only [Y]
            simp only [Matrix.mul_assoc]
      _ = ∑ i : Fin r, hA.1.eigenvalues i * Y i i := by
            simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [htrX, htrAX, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (hY_diag i)

private lemma det_le_trace_div_pow {X : Matrix (Fin r) (Fin r) ℝ} (hr : 0 < r) (hX : X.PosDef) :
    X.det ≤ (X.trace / (r : ℝ)) ^ r := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin r ↦ (r : ℝ)⁻¹) hX.1.eigenvalues
    (fun _ _ ↦ inv_nonneg.mpr hr_pos.le)
    (by simp [hr_pos.ne'])
    (fun i _ ↦ (hX.eigenvalues_pos i).le)
  have hprod : (∏ i : Fin r, hX.1.eigenvalues i ^ (r : ℝ)⁻¹) ^ r = X.det := by
    rw [← Finset.prod_pow, hX.1.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hX.eigenvalues_pos i).le,
      inv_mul_cancel₀ hr_pos.ne', Real.rpow_one]
  have hsum : ∑ i : Fin r, (r : ℝ)⁻¹ * hX.1.eigenvalues i = X.trace / (r : ℝ) := by
    rw [← Finset.mul_sum, hX.1.trace_eq_sum_eigenvalues, div_eq_inv_mul]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [← hprod]
  exact pow_le_pow_left₀ (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hX.eigenvalues_pos i).le _)
    (by rwa [hsum] at hamgm) r

private lemma rpow_mul_exp_neg_le {s u : ℝ} {N : ℕ} (hs : 0 ≤ s) (hsN : s ≤ (N : ℝ)) (hu : 0 < u) :
    u ^ s * Real.exp (-u) ≤ 1 + (N.factorial : ℝ) := by
  have hpow : u ^ s ≤ 1 + (N.factorial : ℝ) * Real.exp u := by
    rcases le_or_gt u 1 with hu1 | hu1
    · have h1 : u ^ s ≤ 1 := Real.rpow_le_one hu.le hu1 hs
      have hexp : 0 ≤ (N.factorial : ℝ) * Real.exp u := by positivity
      linarith
    · have h1 : u ^ s ≤ u ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1.le hsN
      rw [Real.rpow_natCast] at h1
      have hterm : u ^ N / (N.factorial : ℝ) ≤ Real.exp u := by
        have hsum := Real.sum_le_exp_of_nonneg hu.le (N + 1)
        exact le_trans (Finset.single_le_sum
          (fun i _ ↦ div_nonneg (pow_nonneg hu.le i) (Nat.cast_nonneg _))
          (Finset.mem_range.mpr (Nat.lt_succ_self N))) hsum
      have hfac : u ^ N ≤ Real.exp u * (N.factorial : ℝ) := by
        rwa [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos N))] at hterm
      linarith [mul_comm (Real.exp u) (N.factorial : ℝ)]
  calc u ^ s * Real.exp (-u)
      ≤ (1 + (N.factorial : ℝ) * Real.exp u) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
    _ = Real.exp (-u) + (N.factorial : ℝ) * (Real.exp u * Real.exp (-u)) := by ring
    _ ≤ 1 + (N.factorial : ℝ) := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.le)]

/-- For positive-definite parameter matrices `a` and `b` and any `lam : ℝ`, the `MGIG` density
kernel is integrable on the positive-definite cone against `TauCeti.symmetricLebesgue r`. -/
theorem integrableOn_mgigKernel_posDef (lam : ℝ) {a b : Matrix (Fin r) (Fin r) ℝ}
    (ha : a.PosDef) (hb : b.PosDef) :
    IntegrableOn (fun X : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ) ↦
        mgigKernel lam a b (X : Matrix (Fin r) (Fin r) ℝ))
      {X : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ) |
        (X : Matrix (Fin r) (Fin r) ℝ).PosDef}
      (TauCeti.symmetricLebesgue r) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine ⟨((measurable_mgigKernel lam a b).comp measurable_subtypeVal).aestronglyMeasurable, ?_⟩
    have : IsFiniteMeasure (TauCeti.symmetricLebesgue 0) := by
      rw [TauCeti.symmetricLebesgue_zero]
      infer_instance
    refine setLIntegral_lt_top_of_bddAbove (measure_ne_top _ _) ⟨‖mgigKernel lam a b 0‖₊, ?_⟩
    rintro _ ⟨X, _, rfl⟩
    have hX0 : (X : Matrix (Fin 0) (Fin 0) ℝ) = 0 := Subsingleton.elim _ _
    dsimp only
    rw [hX0]
  · obtain ⟨ca, hca, htra⟩ := exists_pos_trace_mul_ge hr ha
    obtain ⟨cb, hcb, htrb⟩ := exists_pos_trace_mul_ge hr hb
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    have hnonempty : (Finset.univ : Finset (Fin r)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr)
    have hshape : ((r : ℝ) - 1) / 2 < (r : ℝ) := by linarith
    let δ : ℝ := lam - (r : ℝ)
    rcases le_or_gt 0 δ with hδ | hδ
    · let B : Matrix (Fin r) (Fin r) ℝ := (ca / 2) • (1 : Matrix (Fin r) (Fin r) ℝ)
      have hB : B.PosDef := Matrix.PosDef.one.smul (half_pos hca)
      let N : ℕ := ⌈(r : ℝ) * δ⌉₊
      let C : ℝ := (2 / (ca * (r : ℝ))) ^ ((r : ℝ) * δ) * (1 + (N.factorial : ℝ))
      have hdom := (hB.integrableOn_posDef_det_rpow_mul_exp_neg_trace_mul hshape).const_mul C
      refine hdom.mono'
        ((measurable_mgigKernel lam a b).comp measurable_subtypeVal).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (TauCeti.measurableSet_posDefMatrix r)] with X hX
      have hX' : (X : Matrix (Fin r) (Fin r) ℝ).PosDef := hX
      rw [Real.norm_of_nonneg (mgigKernel_nonneg lam a b _), mgigKernel_of_posDef lam a b hX']
      set M : Matrix (Fin r) (Fin r) ℝ := (X : Matrix (Fin r) (Fin r) ℝ)
      have hM_tr : 0 < M.trace := by
        rw [hX'.1.trace_eq_sum_eigenvalues]
        simp only [RCLike.ofReal_real_eq_id, id_eq]
        exact Finset.sum_pos (fun i _ ↦ hX'.eigenvalues_pos i) hnonempty
      have hMinv_tr : 0 < M⁻¹.trace := by
        rw [hX'.inv.1.trace_eq_sum_eigenvalues]
        simp only [RCLike.ofReal_real_eq_id, id_eq]
        exact Finset.sum_pos (fun i _ ↦ hX'.inv.eigenvalues_pos i) hnonempty
      set u : ℝ := (ca / 2) * M.trace
      have hu : 0 < u := mul_pos (half_pos hca) hM_tr
      have hdet_split : M.det ^ (lam - ((r : ℝ) + 1) / 2) =
          M.det ^ ((r : ℝ) - ((r : ℝ) + 1) / 2) * M.det ^ δ := by
        rw [← Real.rpow_add hX'.det_pos]
        congr 1
        dsimp only [δ]
        ring
      have hdet_bound : M.det ^ δ ≤ (2 / (ca * (r : ℝ))) ^ ((r : ℝ) * δ) * u ^ ((r : ℝ) * δ) := by
        calc M.det ^ δ
            ≤ ((M.trace / (r : ℝ)) ^ r) ^ δ :=
              Real.rpow_le_rpow hX'.det_pos.le (det_le_trace_div_pow hr hX') hδ
          _ = (M.trace / (r : ℝ)) ^ ((r : ℝ) * δ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hM_tr.le hr_pos.le)]
          _ = ((2 / (ca * (r : ℝ))) * u) ^ ((r : ℝ) * δ) := by
              congr 1
              dsimp only [u]
              field_simp [hca.ne', hr_pos.ne']
          _ = (2 / (ca * (r : ℝ))) ^ ((r : ℝ) * δ) * u ^ ((r : ℝ) * δ) :=
              Real.mul_rpow (by positivity) hu.le
      have hexp_bound : Real.exp (-(a * M).trace - (b * M⁻¹).trace) ≤
          Real.exp (-u) * Real.exp (-(B * M).trace) := by
        have h1 : -(a * M).trace ≤ -ca * M.trace := by linarith [htra M hX']
        have h2 : -(b * M⁻¹).trace ≤ 0 := by
          have := htrb M⁻¹ hX'.inv
          have : 0 ≤ cb * M⁻¹.trace := mul_nonneg hcb.le hMinv_tr.le
          linarith
        have hBtr : (B * M).trace = u := by
          simp [B, u, Matrix.trace_smul]
        rw [← Real.exp_add, hBtr]
        exact Real.exp_le_exp.mpr (by dsimp only [u]; linarith)
      have hpos1 : 0 ≤ (2 / (ca * (r : ℝ))) ^ ((r : ℝ) * δ) * u ^ ((r : ℝ) * δ) :=
        mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hu.le _)
      have hpos2 : 0 ≤ M.det ^ ((r : ℝ) - ((r : ℝ) + 1) / 2) * Real.exp (-(B * M).trace) :=
        mul_nonneg (Real.rpow_nonneg hX'.det_pos.le _) (Real.exp_nonneg _)
      calc M.det ^ (lam - ((r : ℝ) + 1) / 2) * Real.exp (-(a * M).trace - (b * M⁻¹).trace)
          = (M.det ^ ((r : ℝ) - ((r : ℝ) + 1) / 2) * M.det ^ δ) *
              Real.exp (-(a * M).trace - (b * M⁻¹).trace) := by rw [hdet_split]
        _ ≤ (M.det ^ ((r : ℝ) - ((r : ℝ) + 1) / 2) *
              ((2 / (ca * (r : ℝ))) ^ ((r : ℝ) * δ) * u ^ ((r : ℝ) * δ))) *
              (Real.exp (-u) * Real.exp (-(B * M).trace)) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left hdet_bound (Real.rpow_nonneg hX'.det_pos.le _))
              hexp_bound (Real.exp_nonneg _) (mul_nonneg (Real.rpow_nonneg hX'.det_pos.le _) hpos1)
        _ = ((2 / (ca * (r : ℝ))) ^ ((r : ℝ) * δ) * (u ^ ((r : ℝ) * δ) * Real.exp (-u))) *
              (M.det ^ ((r : ℝ) - ((r : ℝ) + 1) / 2) * Real.exp (-(B * M).trace)) := by ring
        _ ≤ C * (M.det ^ ((r : ℝ) - ((r : ℝ) + 1) / 2) * Real.exp (-(B * M).trace)) := by
            refine mul_le_mul_of_nonneg_right ?_ hpos2
            exact mul_le_mul_of_nonneg_left
              (rpow_mul_exp_neg_le (mul_nonneg hr_pos.le hδ) (Nat.le_ceil _) hu)
              (Real.rpow_nonneg (by positivity) _)
    · have hδ' : 0 < -δ := neg_pos.mpr hδ
      let B : Matrix (Fin r) (Fin r) ℝ := ca • (1 : Matrix (Fin r) (Fin r) ℝ)
      have hB : B.PosDef := Matrix.PosDef.one.smul hca
      let N : ℕ := ⌈(r : ℝ) * (-δ)⌉₊
      let C : ℝ := (1 / (cb * (r : ℝ))) ^ ((r : ℝ) * (-δ)) * (1 + (N.factorial : ℝ))
      have hdom := (hB.integrableOn_posDef_det_rpow_mul_exp_neg_trace_mul hshape).const_mul C
      refine hdom.mono'
        ((measurable_mgigKernel lam a b).comp measurable_subtypeVal).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (TauCeti.measurableSet_posDefMatrix r)] with X hX
      have hX' : (X : Matrix (Fin r) (Fin r) ℝ).PosDef := hX
      rw [Real.norm_of_nonneg (mgigKernel_nonneg lam a b _), mgigKernel_of_posDef lam a b hX']
      set M : Matrix (Fin r) (Fin r) ℝ := (X : Matrix (Fin r) (Fin r) ℝ)
      have hMinv_tr : 0 < M⁻¹.trace := by
        rw [hX'.inv.1.trace_eq_sum_eigenvalues]
        simp only [RCLike.ofReal_real_eq_id, id_eq]
        exact Finset.sum_pos (fun i _ ↦ hX'.inv.eigenvalues_pos i) hnonempty
      set v : ℝ := cb * M⁻¹.trace
      have hv : 0 < v := mul_pos hcb hMinv_tr
      have hdet_split : M.det ^ (lam - ((r : ℝ) + 1) / 2) =
          M.det ^ ((r : ℝ) - ((r : ℝ) + 1) / 2) * M⁻¹.det ^ (-δ) := by
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
          ← Real.rpow_neg_one, ← Real.rpow_mul hX'.det_pos.le, ← Real.rpow_add hX'.det_pos]
        congr 1
        dsimp only [δ]
        ring
      have hdet_bound : M⁻¹.det ^ (-δ) ≤
          (1 / (cb * (r : ℝ))) ^ ((r : ℝ) * (-δ)) * v ^ ((r : ℝ) * (-δ)) := by
        calc M⁻¹.det ^ (-δ)
            ≤ ((M⁻¹.trace / (r : ℝ)) ^ r) ^ (-δ) :=
              Real.rpow_le_rpow hX'.inv.det_pos.le (det_le_trace_div_pow hr hX'.inv) hδ'.le
          _ = (M⁻¹.trace / (r : ℝ)) ^ ((r : ℝ) * (-δ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hMinv_tr.le hr_pos.le)]
          _ = ((1 / (cb * (r : ℝ))) * v) ^ ((r : ℝ) * (-δ)) := by
              congr 1
              dsimp only [v]
              field_simp [hcb.ne', hr_pos.ne']
          _ = (1 / (cb * (r : ℝ))) ^ ((r : ℝ) * (-δ)) * v ^ ((r : ℝ) * (-δ)) :=
              Real.mul_rpow (by positivity) hv.le
      have hexp_bound : Real.exp (-(a * M).trace - (b * M⁻¹).trace) ≤
          Real.exp (-v) * Real.exp (-(B * M).trace) := by
        have h1 : -(a * M).trace ≤ -(B * M).trace := by
          have : (B * M).trace = ca * M.trace := by simp [B, Matrix.trace_smul]
          linarith [htra M hX']
        have h2 : -(b * M⁻¹).trace ≤ -v := by
          dsimp only [v]
          linarith [htrb M⁻¹ hX'.inv]
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      have hpos1 : 0 ≤ (1 / (cb * (r : ℝ))) ^ ((r : ℝ) * (-δ)) * v ^ ((r : ℝ) * (-δ)) :=
        mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hv.le _)
      have hpos2 : 0 ≤ M.det ^ ((r : ℝ) - ((r : ℝ) + 1) / 2) * Real.exp (-(B * M).trace) :=
        mul_nonneg (Real.rpow_nonneg hX'.det_pos.le _) (Real.exp_nonneg _)
      calc M.det ^ (lam - ((r : ℝ) + 1) / 2) * Real.exp (-(a * M).trace - (b * M⁻¹).trace)
          = (M.det ^ ((r : ℝ) - ((r : ℝ) + 1) / 2) * M⁻¹.det ^ (-δ)) *
              Real.exp (-(a * M).trace - (b * M⁻¹).trace) := by rw [hdet_split]
        _ ≤ (M.det ^ ((r : ℝ) - ((r : ℝ) + 1) / 2) *
              ((1 / (cb * (r : ℝ))) ^ ((r : ℝ) * (-δ)) * v ^ ((r : ℝ) * (-δ)))) *
              (Real.exp (-v) * Real.exp (-(B * M).trace)) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left hdet_bound (Real.rpow_nonneg hX'.det_pos.le _))
              hexp_bound (Real.exp_nonneg _) (mul_nonneg (Real.rpow_nonneg hX'.det_pos.le _) hpos1)
        _ = ((1 / (cb * (r : ℝ))) ^ ((r : ℝ) * (-δ)) * (v ^ ((r : ℝ) * (-δ)) * Real.exp (-v))) *
              (M.det ^ ((r : ℝ) - ((r : ℝ) + 1) / 2) * Real.exp (-(B * M).trace)) := by ring
        _ ≤ C * (M.det ^ ((r : ℝ) - ((r : ℝ) + 1) / 2) * Real.exp (-(B * M).trace)) := by
            refine mul_le_mul_of_nonneg_right ?_ hpos2
            exact mul_le_mul_of_nonneg_left
              (rpow_mul_exp_neg_le (mul_nonneg hr_pos.le hδ'.le) (Nat.le_ceil _) hv)
              (Real.rpow_nonneg (by positivity) _)

/-- Strict positivity of the normalizing constant `mgigNormConst lam a b` for `a.PosDef` and
`b.PosDef`. -/
theorem mgigNormConst_pos (lam : ℝ) {a b : Matrix (Fin r) (Fin r) ℝ}
    (ha : a.PosDef) (hb : b.PosDef) : 0 < mgigNormConst lam a b := by
  rw [mgigNormConst_def, setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun X ↦ mgigKernel_nonneg lam a b _)
    (integrableOn_mgigKernel_posDef lam ha hb)]
  have hsupp : Function.support
      (fun X : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ) ↦
        mgigKernel lam a b (X : Matrix (Fin r) (Fin r) ℝ)) ∩
      {X : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ) |
        (X : Matrix (Fin r) (Fin r) ℝ).PosDef} =
      {X : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ) |
        (X : Matrix (Fin r) (Fin r) ℝ).PosDef} := by
    ext X
    simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, Set.mem_ofPred_eq,
      and_iff_right_iff_imp]
    intro hX
    exact ((mgigKernel_pos_iff lam a b _).2 hX).ne'
  rw [hsupp]
  exact (TauCeti.isOpen_posDefMatrix r).measure_pos (TauCeti.symmetricLebesgue r)
    ⟨⟨1, Matrix.isHermitian_one⟩, Matrix.PosDef.one⟩

/-- Nonnegativity of `mgigPDFReal lam a b X` everywhere for `a.PosDef` and `b.PosDef`. -/
theorem mgigPDFReal_nonneg (lam : ℝ) {a b : Matrix (Fin r) (Fin r) ℝ}
    (ha : a.PosDef) (hb : b.PosDef)
    (X : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ)) :
    0 ≤ mgigPDFReal lam a b X := by
  rw [mgigPDFReal_eq_div_of_valid lam ha hb X]
  exact div_nonneg (mgigKernel_nonneg lam a b _) (mgigNormConst_pos lam ha hb).le

/-- Strict positivity characterization of `mgigPDFReal` on the valid parameter domain. -/
theorem mgigPDFReal_pos_iff (lam : ℝ) {a b : Matrix (Fin r) (Fin r) ℝ}
    (ha : a.PosDef) (hb : b.PosDef)
    {X : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ)} :
    0 < mgigPDFReal lam a b X ↔ (X : Matrix (Fin r) (Fin r) ℝ).PosDef := by
  rw [mgigPDFReal_eq_div_of_valid lam ha hb X,
    div_pos_iff_of_pos_right (mgigNormConst_pos lam ha hb), mgigKernel_pos_iff]

/-- Strict positivity characterization of `mgigPDF` on the valid parameter domain. -/
theorem mgigPDF_pos_iff (lam : ℝ) {a b : Matrix (Fin r) (Fin r) ℝ}
    (ha : a.PosDef) (hb : b.PosDef)
    {X : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ)} :
    0 < mgigPDF lam a b X ↔ (X : Matrix (Fin r) (Fin r) ℝ).PosDef := by
  rw [mgigPDF_eq_ofReal, ENNReal.ofReal_pos]
  exact mgigPDFReal_pos_iff lam ha hb

@[simp]
theorem toReal_mgigPDF (lam : ℝ) {a b : Matrix (Fin r) (Fin r) ℝ}
    (ha : a.PosDef) (hb : b.PosDef)
    (X : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ)) :
    (mgigPDF lam a b X).toReal = mgigPDFReal lam a b X :=
  ENNReal.toReal_ofReal (mgigPDFReal_nonneg lam ha hb X)

/-- `mgigPDFReal lam a b` is integrable with respect to `TauCeti.symmetricLebesgue r` for all
parameters. -/
theorem integrable_mgigPDFReal (lam : ℝ) (a b : Matrix (Fin r) (Fin r) ℝ) :
    Integrable (mgigPDFReal lam a b) (TauCeti.symmetricLebesgue r) := by
  by_cases hv : a.PosDef ∧ b.PosDef
  · have hpos : IntegrableOn
        (fun X : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ) ↦
          mgigKernel lam a b (X : Matrix (Fin r) (Fin r) ℝ) / mgigNormConst lam a b)
        {X : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ) |
          (X : Matrix (Fin r) (Fin r) ℝ).PosDef}
        (TauCeti.symmetricLebesgue r) :=
      (integrableOn_mgigKernel_posDef lam hv.1 hv.2).div_const (mgigNormConst lam a b)
    have hcompl : IntegrableOn (mgigPDFReal lam a b)
        {X : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ) |
          (X : Matrix (Fin r) (Fin r) ℝ).PosDef}ᶜ
        (TauCeti.symmetricLebesgue r) :=
      integrableOn_zero.congr_fun
        (fun X hX ↦ (mgigPDFReal_of_not_posDef lam a b hX).symm)
        (TauCeti.measurableSet_posDefMatrix r).compl
    rw [← integrableOn_univ, ← Set.union_compl_self
      {X : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ) |
        (X : Matrix (Fin r) (Fin r) ℝ).PosDef}]
    exact (hpos.congr_fun
      (fun X _ ↦ (mgigPDFReal_eq_div_of_valid lam hv.1 hv.2 X).symm)
      (TauCeti.measurableSet_posDefMatrix r)).union hcompl
  · rw [funext (mgigPDFReal_of_not_valid lam hv)]
    exact integrable_zero _ _ _

/-- For `a.PosDef` and `b.PosDef`, `mgigPDFReal lam a b` integrates to `1` against
`TauCeti.symmetricLebesgue r`. -/
theorem integral_mgigPDFReal_eq_one (lam : ℝ) {a b : Matrix (Fin r) (Fin r) ℝ}
    (ha : a.PosDef) (hb : b.PosDef) :
    ∫ X, mgigPDFReal lam a b X ∂TauCeti.symmetricLebesgue r = 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := {X : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ) |
        (X : Matrix (Fin r) (Fin r) ℝ).PosDef})
      (fun X hX ↦ mgigPDFReal_of_not_posDef lam a b hX),
    setIntegral_congr_fun (TauCeti.measurableSet_posDefMatrix r)
      (fun X _ ↦ mgigPDFReal_eq_div_of_valid lam ha hb X),
    integral_div, ← mgigNormConst_def, div_self (mgigNormConst_pos lam ha hb).ne']

/-- Total `ℝ≥0∞`-mass of `mgigPDF lam a b` equals `1` on the valid parameter domain. -/
theorem lintegral_mgigPDF_eq_one (lam : ℝ) {a b : Matrix (Fin r) (Fin r) ℝ}
    (ha : a.PosDef) (hb : b.PosDef) :
    ∫⁻ X, mgigPDF lam a b X ∂TauCeti.symmetricLebesgue r = 1 := by
  simp_rw [mgigPDF_eq_ofReal]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_mgigPDFReal lam a b)
      (ae_of_all _ (mgigPDFReal_nonneg lam ha hb)),
    integral_mgigPDFReal_eq_one lam ha hb, ENNReal.ofReal_one]

/-- Every `MGIG` measure is finite, including the invalid zero branch. -/
instance (lam : ℝ) (a b : Matrix (Fin r) (Fin r) ℝ) :
    IsFiniteMeasure (mgigMeasure lam a b) := by
  by_cases hv : a.PosDef ∧ b.PosDef
  · rw [mgigMeasure_of_posDef lam hv.1 hv.2, funext (mgigPDF_eq_ofReal lam a b)]
    exact isFiniteMeasure_withDensity_ofReal (integrable_mgigPDFReal lam a b).hasFiniteIntegral
  · rw [mgigMeasure_of_not_valid lam hv]
    infer_instance

/-- Under `a.PosDef` and `b.PosDef`, `mgigMeasure lam a b` is a probability measure. -/
theorem isProbabilityMeasure_mgigMeasure (lam : ℝ) {a b : Matrix (Fin r) (Fin r) ℝ}
    (ha : a.PosDef) (hb : b.PosDef) :
    IsProbabilityMeasure (mgigMeasure lam a b) :=
  ⟨by rw [mgigMeasure_of_posDef lam ha hb, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lintegral_mgigPDF_eq_one lam ha hb]⟩

/-- `mgigMeasure lam a b` is a probability measure iff both `a` and `b` are positive definite. -/
@[simp]
theorem isProbabilityMeasure_mgigMeasure_iff (lam : ℝ) (a b : Matrix (Fin r) (Fin r) ℝ) :
    IsProbabilityMeasure (mgigMeasure lam a b) ↔ a.PosDef ∧ b.PosDef := by
  refine ⟨fun h ↦ ?_, fun hv ↦ isProbabilityMeasure_mgigMeasure lam hv.1 hv.2⟩
  by_contra hv
  have hu := h.measure_univ
  rw [mgigMeasure_of_not_valid lam hv] at hu
  simp at hu

/-- The complement of the positive-definite cone has zero mass under `mgigMeasure lam a b`. -/
theorem mgigMeasure_compl_posDef (lam : ℝ) (a b : Matrix (Fin r) (Fin r) ℝ) :
    mgigMeasure lam a b
      {X : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ) |
        (X : Matrix (Fin r) (Fin r) ℝ).PosDef}ᶜ = 0 := by
  by_cases hv : a.PosDef ∧ b.PosDef
  · rw [mgigMeasure_of_posDef lam hv.1 hv.2,
      withDensity_apply _ (TauCeti.measurableSet_posDefMatrix r).compl]
    exact setLIntegral_eq_zero (TauCeti.measurableSet_posDefMatrix r).compl
      fun X hX ↦ mgigPDF_of_not_posDef lam a b hX
  · rw [mgigMeasure_of_not_valid lam hv]
    simp

/-- Samples from `mgigMeasure lam a b` are almost surely positive definite for all parameters. -/
theorem ae_posDef_mgigMeasure (lam : ℝ) (a b : Matrix (Fin r) (Fin r) ℝ) :
    ∀ᵐ X : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ) ∂mgigMeasure lam a b,
      (X : Matrix (Fin r) (Fin r) ℝ).PosDef := by
  rw [ae_iff]
  exact mgigMeasure_compl_posDef lam a b

/-- On the valid parameter domain, `mgigMeasure lam a b` equals its density against
`TauCeti.symmetricLebesgue r` restricted to the positive-definite cone. -/
theorem mgigMeasure_eq_withDensity_restrict_posDef (lam : ℝ) {a b : Matrix (Fin r) (Fin r) ℝ}
    (ha : a.PosDef) (hb : b.PosDef) :
    mgigMeasure lam a b =
      ((TauCeti.symmetricLebesgue r).restrict
        {X : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ) |
          (X : Matrix (Fin r) (Fin r) ℝ).PosDef}).withDensity (mgigPDF lam a b) := by
  rw [← restrict_withDensity (TauCeti.measurableSet_posDefMatrix r),
    ← mgigMeasure_of_posDef lam ha hb,
    Measure.restrict_eq_self_of_ae_mem (ae_posDef_mgigMeasure lam a b)]

end IntegrabilityAndNormalization

/-! ### Integration transfer and Radon--Nikodym density interface -/

section TransferAndDensity

variable {r : ℕ}

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bochner integrability against `mgigMeasure lam a b` reduces to `mgigPDFReal`-weighted
integrability against `TauCeti.symmetricLebesgue r` on the valid parameter domain. -/
theorem integrable_mgigMeasure_iff (lam : ℝ) {a b : Matrix (Fin r) (Fin r) ℝ}
    (ha : a.PosDef) (hb : b.PosDef)
    {g : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ) → E} :
    Integrable g (mgigMeasure lam a b) ↔
      Integrable (fun X ↦ mgigPDFReal lam a b X • g X) (TauCeti.symmetricLebesgue r) := by
  rw [mgigMeasure_of_posDef lam ha hb, funext (mgigPDF_eq_ofReal lam a b)]
  exact TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
    (measurable_mgigPDFReal lam a b).aemeasurable
    (ae_of_all _ (mgigPDFReal_nonneg lam ha hb))

/-- Bochner integration against `mgigMeasure lam a b` equals `mgigPDFReal`-weighted integration
against `TauCeti.symmetricLebesgue r` on the valid parameter domain. -/
theorem integral_mgigMeasure_eq (lam : ℝ) {a b : Matrix (Fin r) (Fin r) ℝ}
    (ha : a.PosDef) (hb : b.PosDef)
    (g : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ) → E) :
    ∫ X, g X ∂mgigMeasure lam a b =
      ∫ X, mgigPDFReal lam a b X • g X ∂TauCeti.symmetricLebesgue r := by
  rw [mgigMeasure_of_posDef lam ha hb, funext (mgigPDF_eq_ofReal lam a b)]
  exact TauCeti.MeasureTheory.integral_withDensity_ofReal
    (measurable_mgigPDFReal lam a b).aemeasurable
    (ae_of_all _ (mgigPDFReal_nonneg lam ha hb)) g

end Transfer

section RandomVariables

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : Ω → selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ)}
  {lam : ℝ} {a b : Matrix (Fin r) (Fin r) ℝ}

/-- A random symmetric matrix with law `mgigMeasure lam a b` has a density against
`TauCeti.symmetricLebesgue r` for all parameters (being `0` outside `a.PosDef ∧ b.PosDef`). -/
theorem hasPDF_of_hasLaw_mgigMeasure (hX : HasLaw X (mgigMeasure lam a b) P) :
    HasPDF X P (TauCeti.symmetricLebesgue r) := by
  by_cases hv : a.PosDef ∧ b.PosDef
  · exact HasLaw.hasPDF
      (by rwa [← mgigMeasure_of_posDef lam hv.1 hv.2])
      (measurable_mgigPDF lam a b).aemeasurable
  · exact HasLaw.hasPDF (f := 0)
      (by rwa [withDensity_zero, ← mgigMeasure_of_not_valid lam hv])
      aemeasurable_const

/-- The density against `TauCeti.symmetricLebesgue r` of a random symmetric matrix with law
`mgigMeasure lam a b` is `mgigPDF lam a b` on the valid parameter domain. -/
theorem pdf_eq_mgigPDF_of_hasLaw_mgigMeasure (ha : a.PosDef) (hb : b.PosDef)
    (hX : HasLaw X (mgigMeasure lam a b) P) :
    pdf X P (TauCeti.symmetricLebesgue r) =ᵐ[TauCeti.symmetricLebesgue r] mgigPDF lam a b :=
  HasLaw.pdf_eq
    (by rwa [← mgigMeasure_of_posDef lam ha hb])
    (measurable_mgigPDF lam a b).aemeasurable

end RandomVariables

/-- The Radon--Nikodym derivative of `mgigMeasure lam a b` with respect to
`TauCeti.symmetricLebesgue r` on the valid parameter domain. -/
theorem rnDeriv_mgigMeasure (lam : ℝ) {a b : Matrix (Fin r) (Fin r) ℝ}
    (ha : a.PosDef) (hb : b.PosDef) :
    (mgigMeasure lam a b).rnDeriv (TauCeti.symmetricLebesgue r) =ᵐ[TauCeti.symmetricLebesgue r]
      mgigPDF lam a b := by
  rw [mgigMeasure_of_posDef lam ha hb]
  exact Measure.rnDeriv_withDensity (TauCeti.symmetricLebesgue r) (measurable_mgigPDF lam a b)

end TransferAndDensity

/-! ### Matrix-inversion reciprocity duality -/

section InversionDuality

variable {r : ℕ}

private lemma det_rpow_mul_mgigKernel_inv (lam : ℝ) (a b : Matrix (Fin r) (Fin r) ℝ)
    {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.PosDef) :
    M.det ^ (-((r : ℝ) + 1)) * mgigKernel (-lam) b a M⁻¹ = mgigKernel lam a b M := by
  have hMinv : M⁻¹.PosDef := hM.inv
  have hMinv_inv : (M⁻¹)⁻¹ = M :=
    Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hM.det_pos.ne')
  rw [mgigKernel_of_posDef (-lam) b a hMinv, mgigKernel_of_posDef lam a b hM,
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
    ← Real.rpow_neg_one, ← Real.rpow_mul hM.det_pos.le, hMinv_inv]
  have hpow : M.det ^ (-((r : ℝ) + 1)) * M.det ^ (-1 * (-lam - ((r : ℝ) + 1) / 2)) =
      M.det ^ (lam - ((r : ℝ) + 1) / 2) := by
    rw [← Real.rpow_add hM.det_pos]
    congr 1
    ring
  calc M.det ^ (-((r : ℝ) + 1)) *
          (M.det ^ (-1 * (-lam - ((r : ℝ) + 1) / 2)) *
            Real.exp (-(b * M⁻¹).trace - (a * M).trace))
      = (M.det ^ (-((r : ℝ) + 1)) * M.det ^ (-1 * (-lam - ((r : ℝ) + 1) / 2))) *
          Real.exp (-(a * M).trace - (b * M⁻¹).trace) := by
        rw [show -(b * M⁻¹).trace - (a * M).trace = -(a * M).trace - (b * M⁻¹).trace by ring]
        ring
    _ = M.det ^ (lam - ((r : ℝ) + 1) / 2) * Real.exp (-(a * M).trace - (b * M⁻¹).trace) := by
        rw [hpow]

private lemma lintegral_mgigKernel_neg_swap (lam : ℝ) (a b : Matrix (Fin r) (Fin r) ℝ) :
    ∫⁻ X in {X : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ) |
        (X : Matrix (Fin r) (Fin r) ℝ).PosDef},
      ENNReal.ofReal (mgigKernel (-lam) b a (X : Matrix (Fin r) (Fin r) ℝ))
        ∂TauCeti.symmetricLebesgue r =
      ∫⁻ X in {X : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ) |
          (X : Matrix (Fin r) (Fin r) ℝ).PosDef},
        ENNReal.ofReal (mgigKernel lam a b (X : Matrix (Fin r) (Fin r) ℝ))
          ∂TauCeti.symmetricLebesgue r := by
  set s : Set (selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ)) :=
    {X | (X : Matrix (Fin r) (Fin r) ℝ).PosDef}
  have hs : MeasurableSet s := TauCeti.measurableSet_posDefMatrix r
  set μ : Measure (selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ)) :=
    (TauCeti.symmetricLebesgue r).restrict s
  set w : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ) → ℝ≥0∞ :=
    fun B ↦ ENNReal.ofReal ((B : Matrix (Fin r) (Fin r) ℝ).det ^ (-((r : ℝ) + 1)))
  have hw_meas : Measurable w := by fun_prop
  set f : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ) → ℝ≥0∞ :=
    fun B ↦ ENNReal.ofReal
      (mgigKernel (-lam) b a (TauCeti.symmetricInv B : Matrix (Fin r) (Fin r) ℝ))
  have hf_meas : Measurable f :=
    ((measurable_mgigKernel (-lam) b a).comp
      (measurable_subtypeVal.comp TauCeti.measurable_symmetricInv)).ennreal_ofReal
  have hpre : TauCeti.symmetricInv ⁻¹' s = s := by
    ext X
    simp only [Set.mem_preimage, s, Set.mem_ofPred_eq, TauCeti.coe_symmetricInv]
    refine ⟨fun h ↦ ?_, fun h ↦ h.inv⟩
    have hXdet : (X : Matrix (Fin r) (Fin r) ℝ).det ≠ 0 := by
      intro hd
      have := h.det_pos
      rw [Matrix.det_nonsing_inv, hd] at this
      simp at this
    have hback := h.inv
    rwa [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hXdet)] at hback
  have hmap_int : ∫⁻ X in s, f (TauCeti.symmetricInv X) ∂μ = ∫⁻ B in s, (w * f) B ∂μ := by
    rw [← hpre, ← setLIntegral_map hs hf_meas TauCeti.measurable_symmetricInv,
      TauCeti.map_symmetricInv_symmetricLebesgue r,
      setLIntegral_withDensity_eq_setLIntegral_mul μ hw_meas hf_meas hs, hpre]
  have hlhs : ∫⁻ X in s,
      ENNReal.ofReal (mgigKernel (-lam) b a (X : Matrix (Fin r) (Fin r) ℝ))
        ∂TauCeti.symmetricLebesgue r =
      ∫⁻ X in s, f (TauCeti.symmetricInv X) ∂μ := by
    rw [Measure.restrict_restrict hs, Set.inter_self]
    refine setLIntegral_congr_fun hs fun X hX ↦ ?_
    have hX' : (X : Matrix (Fin r) (Fin r) ℝ).PosDef := hX
    simp only [f, TauCeti.symmetricInv_symmetricInv hX'.det_pos.ne']
  have hrhs : ∫⁻ X in s,
      ENNReal.ofReal (mgigKernel lam a b (X : Matrix (Fin r) (Fin r) ℝ))
        ∂TauCeti.symmetricLebesgue r =
      ∫⁻ B in s, (w * f) B ∂μ := by
    rw [Measure.restrict_restrict hs, Set.inter_self]
    refine setLIntegral_congr_fun hs fun B hB ↦ ?_
    have hB' : (B : Matrix (Fin r) (Fin r) ℝ).PosDef := hB
    simp only [Pi.mul_apply, w, f, TauCeti.coe_symmetricInv]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hB'.det_pos.le _),
      det_rpow_mul_mgigKernel_inv lam a b hB']
  rw [hlhs, hrhs, hmap_int]

/-- **Parameter reciprocity of the `MGIG` normalizing constant**:
`mgigNormConst (-lam) b a = mgigNormConst lam a b` unconditionally for all `lam, a, b`. -/
theorem mgigNormConst_neg_swap (lam : ℝ) (a b : Matrix (Fin r) (Fin r) ℝ) :
    mgigNormConst (-lam) b a = mgigNormConst lam a b := by
  rw [mgigNormConst_def, mgigNormConst_def,
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun X ↦ mgigKernel_nonneg (-lam) b a _)
      ((measurable_mgigKernel (-lam) b a).comp measurable_subtypeVal).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun X ↦ mgigKernel_nonneg lam a b _)
      ((measurable_mgigKernel lam a b).comp measurable_subtypeVal).aestronglyMeasurable,
    lintegral_mgigKernel_neg_swap]

/-- **Matrix-inversion reciprocity duality**: if `X ~ MGIG(lam, a, b)`, then
`X⁻¹ ~ MGIG(-lam, b, a)` under `TauCeti.symmetricInv`, holding unconditionally for all
parameters including the zero-measure branch. -/
@[simp]
theorem map_symmetricInv_mgigMeasure (lam : ℝ) (a b : Matrix (Fin r) (Fin r) ℝ) :
    (mgigMeasure lam a b).map TauCeti.symmetricInv = mgigMeasure (-lam) b a := by
  by_cases hv : a.PosDef ∧ b.PosDef
  · obtain ⟨ha, hb⟩ := hv
    set s : Set (selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ)) :=
      {X | (X : Matrix (Fin r) (Fin r) ℝ).PosDef}
    set μ : Measure (selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ)) :=
      (TauCeti.symmetricLebesgue r).restrict s
    set w : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ) → ℝ≥0∞ :=
      fun B ↦ ENNReal.ofReal ((B : Matrix (Fin r) (Fin r) ℝ).det ^ (-((r : ℝ) + 1)))
    have hw_meas : Measurable w := by fun_prop
    set f : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ) → ℝ≥0∞ :=
      fun B ↦ mgigPDF (-lam) b a (TauCeti.symmetricInv B)
    have hf_meas : Measurable f :=
      (measurable_mgigPDF (-lam) b a).comp TauCeti.measurable_symmetricInv
    have hnot_inv : ∀ X : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ),
        X ∉ s → ¬(TauCeti.symmetricInv X : Matrix (Fin r) (Fin r) ℝ).PosDef := by
      intro X hXs hinv
      rw [TauCeti.coe_symmetricInv] at hinv
      have hXdet : (X : Matrix (Fin r) (Fin r) ℝ).det ≠ 0 := by
        intro hd
        have := hinv.det_pos
        rw [Matrix.det_nonsing_inv, hd] at this
        simp at this
      have hback := hinv.inv
      rw [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hXdet)] at hback
      exact hXs hback
    refine Measure.ext fun E hE ↦ ?_
    set E' : Set (selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ)) :=
      TauCeti.symmetricInv ⁻¹' E
    have hE' : MeasurableSet E' := TauCeti.measurable_symmetricInv hE
    have h1 : ((mgigMeasure lam a b).map TauCeti.symmetricInv) E =
        ∫⁻ B in E', (w * f) B ∂μ := by
      rw [Measure.map_apply TauCeti.measurable_symmetricInv hE,
        mgigMeasure_eq_withDensity_restrict_posDef lam ha hb, withDensity_apply _ hE']
      refine setLIntegral_congr_fun hE' fun B _ ↦ ?_
      by_cases hBs : B ∈ s
      · have hB' : (B : Matrix (Fin r) (Fin r) ℝ).PosDef := hBs
        have hBinv' : (TauCeti.symmetricInv B : Matrix (Fin r) (Fin r) ℝ).PosDef := by
          rw [TauCeti.coe_symmetricInv]
          exact hB'.inv
        dsimp only [Pi.mul_apply, w, f]
        rw [mgigPDF_of_posDef (-lam) hb ha hBinv', mgigPDF_of_posDef lam ha hb hB',
          TauCeti.coe_symmetricInv,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hB'.det_pos.le _)]
        refine congrArg ENNReal.ofReal ?_
        have hker := det_rpow_mul_mgigKernel_inv lam a b hB'
        rw [mgigKernel_of_posDef (-lam) b a hB'.inv, mgigKernel_of_posDef lam a b hB'] at hker
        rw [mul_div_assoc', hker, mgigNormConst_neg_swap]
      · dsimp only [Pi.mul_apply, f]
        rw [mgigPDF_of_not_posDef lam a b hBs,
          mgigPDF_of_not_posDef (-lam) b a (hnot_inv B hBs), mul_zero]
    have h2 : ∫⁻ B in E', (w * f) B ∂μ =
        ∫⁻ X in TauCeti.symmetricInv ⁻¹' E', f (TauCeti.symmetricInv X) ∂μ := by
      rw [← setLIntegral_withDensity_eq_setLIntegral_mul μ hw_meas hf_meas hE',
        ← TauCeti.map_symmetricInv_symmetricLebesgue r,
        setLIntegral_map hE' hf_meas TauCeti.measurable_symmetricInv]
    have h3 : ∫⁻ X in TauCeti.symmetricInv ⁻¹' E', f (TauCeti.symmetricInv X) ∂μ =
        (mgigMeasure (-lam) b a) E := by
      rw [mgigMeasure_eq_withDensity_restrict_posDef (-lam) hb ha, withDensity_apply _ hE,
        ← lintegral_indicator (TauCeti.measurable_symmetricInv hE'),
        ← lintegral_indicator hE]
      refine lintegral_congr fun X ↦ ?_
      by_cases hXs : X ∈ s
      · have hX' : (X : Matrix (Fin r) (Fin r) ℝ).PosDef := hXs
        have hmem : X ∈ TauCeti.symmetricInv ⁻¹' E' ↔ X ∈ E := by
          simp only [E', Set.mem_preimage, TauCeti.symmetricInv_symmetricInv hX'.det_pos.ne']
        by_cases hXE : X ∈ E
        · have hXE' : X ∈ TauCeti.symmetricInv ⁻¹' E' := hmem.mpr hXE
          simp only [Set.indicator_of_mem hXE', Set.indicator_of_mem hXE, f,
            TauCeti.symmetricInv_symmetricInv hX'.det_pos.ne']
        · have hXE' : X ∉ TauCeti.symmetricInv ⁻¹' E' := fun h ↦ hXE (hmem.mp h)
          simp only [Set.indicator_of_notMem hXE', Set.indicator_of_notMem hXE]
      · have hnot : ∀ A : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ),
            X ∉ s → Set.indicator (TauCeti.symmetricInv ⁻¹' E')
              (fun Y ↦ f (TauCeti.symmetricInv Y)) X = 0 := by
          intro _ hns
          by_cases hmem : X ∈ TauCeti.symmetricInv ⁻¹' E'
          · simp only [Set.indicator_of_mem hmem, f]
            exact mgigPDF_of_not_posDef (-lam) b a
              (hnot_inv (TauCeti.symmetricInv X) (hnot_inv X hns))
          · exact Set.indicator_of_notMem hmem _
        rw [hnot X hXs]
        by_cases hXE : X ∈ E
        · simp only [Set.indicator_of_mem hXE, mgigPDF_of_not_posDef (-lam) b a hXs]
        · simp only [Set.indicator_of_notMem hXE]
    rw [h1, h2, h3]
  · have hv' : ¬(b.PosDef ∧ a.PosDef) := fun hba ↦ hv ⟨hba.2, hba.1⟩
    rw [mgigMeasure_of_not_valid lam hv, mgigMeasure_of_not_valid (-lam) hv', Measure.map_zero]

end InversionDuality

/-! ### One-dimensional specialization to scalar `ProbabilityTheory.gigMeasure` -/

section FinOneSpecialization

private lemma posDef_fin_one_iff (M : Matrix (Fin 1) (Fin 1) ℝ) :
    M.PosDef ↔ 0 < M 0 0 := by
  refine ⟨fun hM ↦ ?_, fun h0 ↦ ?_⟩
  · have h := hM.det_pos
    rwa [Matrix.det_fin_one] at h
  · refine ⟨Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; simp, fun v hv ↦ ?_⟩
    have hv0 : v 0 ≠ 0 := fun h ↦ hv (Finsupp.ext fun i ↦ by fin_cases i; exact h)
    have hdot : (v.sum fun i xi ↦ v.sum fun j xj ↦ star xi * M i j * xj) =
        M 0 0 * (v 0) ^ 2 := by
      simp [Finsupp.sum_fintype]
      ring
    rw [hdot]
    exact mul_pos h0 (sq_pos_of_ne_zero hv0)

private lemma mgigKernel_fin_one_eq_gigKernel (lam : ℝ) (a b : Matrix (Fin 1) (Fin 1) ℝ)
    (X : selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ)) :
    mgigKernel lam a b (X : Matrix (Fin 1) (Fin 1) ℝ) =
      ProbabilityTheory.gigKernel lam (2 * a 0 0) (2 * b 0 0)
        (TauCeti.symmetricFinOneEquiv X) := by
  rw [TauCeti.symmetricFinOneEquiv_apply]
  by_cases hX : (X : Matrix (Fin 1) (Fin 1) ℝ).PosDef
  · have hx0 : 0 < (X : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := (posDef_fin_one_iff _).mp hX
    have hXinv : ((X : Matrix (Fin 1) (Fin 1) ℝ)⁻¹) 0 0 =
        ((X : Matrix (Fin 1) (Fin 1) ℝ) 0 0)⁻¹ := by
      rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_fin_one, Matrix.det_fin_one,
        Ring.inverse_eq_inv', Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [mgigKernel_of_posDef lam a b hX, ProbabilityTheory.gigKernel_of_pos lam _ _ hx0,
      Matrix.det_fin_one, Matrix.trace_fin_one, Matrix.trace_fin_one,
      Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_one, hXinv]
    congr 1
    · congr 1
      norm_num
    · congr 1
      field_simp [hx0.ne']
      ring
  · have hx0 : (X : Matrix (Fin 1) (Fin 1) ℝ) 0 0 ≤ 0 :=
      not_lt.mp fun hlt ↦ hX ((posDef_fin_one_iff _).mpr hlt)
    rw [mgigKernel_of_not_posDef lam a b hX, ProbabilityTheory.gigKernel_of_nonpos lam _ _ hx0]

/-- In dimension `r = 1`, the `MGIG` normalizing constant equals the scalar `GIG` normalizing
constant `ProbabilityTheory.gigNormConst lam (2 * a 0 0) (2 * b 0 0)`. -/
theorem mgigNormConst_fin_one (lam : ℝ) {a b : Matrix (Fin 1) (Fin 1) ℝ}
    (ha : a.PosDef) (hb : b.PosDef) :
    mgigNormConst lam a b = ProbabilityTheory.gigNormConst lam (2 * a 0 0) (2 * b 0 0) := by
  have ha0 : 0 < 2 * a 0 0 := mul_pos two_pos ((posDef_fin_one_iff a).mp ha)
  have hb0 : 0 < 2 * b 0 0 := mul_pos two_pos ((posDef_fin_one_iff b).mp hb)
  have hpre : TauCeti.symmetricFinOneEquiv ⁻¹' Ioi (0 : ℝ) =
      {X : selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ) |
        (X : Matrix (Fin 1) (Fin 1) ℝ).PosDef} := by
    ext X
    simp [TauCeti.symmetricFinOneEquiv_apply, posDef_fin_one_iff]
  rw [mgigNormConst_def,
    setIntegral_congr_fun (TauCeti.measurableSet_posDefMatrix 1)
      (fun X _ ↦ mgigKernel_fin_one_eq_gigKernel lam a b X),
    ← hpre,
    ← setIntegral_map measurableSet_Ioi
      (ProbabilityTheory.measurable_gigKernel lam (2 * a 0 0) (2 * b 0 0)).aestronglyMeasurable
      TauCeti.symmetricFinOneEquiv.continuous.measurable.aemeasurable,
    TauCeti.measurePreserving_symmetricFinOneEquiv.map_eq,
    ProbabilityTheory.integral_gigKernel_Ioi lam ha0 hb0]

/-- **One-dimensional specialization**: for `r = 1` and positive-definite `a, b`, pushing
`mgigMeasure lam a b` forward along `TauCeti.symmetricFinOneEquiv` yields the scalar generalized
inverse Gaussian law `ProbabilityTheory.gigMeasure lam (2 * a 0 0) (2 * b 0 0)`. -/
theorem map_symmetricFinOneEquiv_mgigMeasure (lam : ℝ) {a b : Matrix (Fin 1) (Fin 1) ℝ}
    (ha : a.PosDef) (hb : b.PosDef) :
    (mgigMeasure lam a b).map TauCeti.symmetricFinOneEquiv =
      ProbabilityTheory.gigMeasure lam (2 * a 0 0) (2 * b 0 0) := by
  have ha0 : 0 < 2 * a 0 0 := mul_pos two_pos ((posDef_fin_one_iff a).mp ha)
  have hb0 : 0 < 2 * b 0 0 := mul_pos two_pos ((posDef_fin_one_iff b).mp hb)
  have hpdf : mgigPDF lam a b =
      fun X ↦ ProbabilityTheory.gigPDF lam (2 * a 0 0) (2 * b 0 0)
        (TauCeti.symmetricFinOneEquiv X) := by
    funext X
    rw [mgigPDF_eq_ofReal, ProbabilityTheory.gigPDF_eq_ofReal]
    refine congrArg ENNReal.ofReal ?_
    rw [mgigPDFReal_eq_div_of_valid lam ha hb X, mgigKernel_fin_one_eq_gigKernel lam a b X,
      mgigNormConst_fin_one lam ha hb]
    by_cases hx : 0 < TauCeti.symmetricFinOneEquiv X
    · rw [ProbabilityTheory.gigPDFReal_eq_div_of_pos lam ha0 hb0 hx]
    · have hxle : TauCeti.symmetricFinOneEquiv X ≤ 0 := not_lt.mp hx
      rw [ProbabilityTheory.gigKernel_of_nonpos lam _ _ hxle,
        ProbabilityTheory.gigPDFReal_of_nonpos lam _ _ hxle, zero_div]
  refine Measure.ext fun E hE ↦ ?_
  rw [Measure.map_apply TauCeti.symmetricFinOneEquiv.continuous.measurable hE,
    mgigMeasure_of_posDef lam ha hb,
    withDensity_apply _ (TauCeti.symmetricFinOneEquiv.continuous.measurable hE),
    ProbabilityTheory.gigMeasure_eq_withDensity, withDensity_apply _ hE, hpdf,
    ← setLIntegral_map hE (ProbabilityTheory.measurable_gigPDF lam (2 * a 0 0) (2 * b 0 0))
      TauCeti.symmetricFinOneEquiv.continuous.measurable,
    TauCeti.measurePreserving_symmetricFinOneEquiv.map_eq]

end FinOneSpecialization

/-! ### Concrete `Fin 1` and `Fin 2` witnesses -/

section Witnesses

/-- Concrete `Fin 1` non-vacuity witness: `mgigMeasure 1 1 1` on `1 × 1` symmetric matrices is a
probability measure with strictly positive density at the identity matrix. -/
theorem mgigMeasure_finOne_isProbabilityMeasure :
    let a : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b : Matrix (Fin 1) (Fin 1) ℝ := 1
    let I₁ : selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ) :=
      ⟨1, Matrix.isHermitian_one⟩
    IsProbabilityMeasure (mgigMeasure 1 a b) ∧ 0 < mgigPDFReal 1 a b I₁ := by
  intro a b I₁
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  exact ⟨isProbabilityMeasure_mgigMeasure 1 h1 h1,
    (mgigPDFReal_pos_iff 1 h1 h1).2 h1⟩

/-- Concrete `Fin 2` non-vacuity witness: `mgigMeasure 1 (2 • 1) 1` on `2 × 2` symmetric
matrices is a probability measure with strictly positive density at the identity matrix. -/
theorem mgigMeasure_finTwo_isProbabilityMeasure :
    let a : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let b : Matrix (Fin 2) (Fin 2) ℝ := 1
    let I₂ : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
      ⟨1, Matrix.isHermitian_one⟩
    IsProbabilityMeasure (mgigMeasure 1 a b) ∧ 0 < mgigPDFReal 1 a b I₂ := by
  intro a b I₂
  have ha : a.PosDef := Matrix.PosDef.one.smul two_pos
  have hb : b.PosDef := Matrix.PosDef.one
  exact ⟨isProbabilityMeasure_mgigMeasure 1 ha hb,
    (mgigPDFReal_pos_iff 1 ha hb).2 Matrix.PosDef.one⟩

/-- Concrete negative witness: at the non-positive-definite parameter
`0 : Matrix (Fin 2) (Fin 2) ℝ`, the `MGIG` measure vanishes and its density vanishes at the
non-positive-definite matrix `0`. -/
theorem mgigMeasure_not_posDef_witness :
    mgigMeasure 1 (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 = 0 ∧
      mgigMeasure 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 = 0 ∧
      mgigPDFReal 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by
  have h0 : ¬(0 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := fun h ↦ by
    have := h.det_pos
    simp at this
  exact ⟨mgigMeasure_of_not_valid 1 fun hv ↦ h0 hv.1,
    mgigMeasure_of_not_valid 1 fun hv ↦ h0 hv.2,
    mgigPDFReal_of_not_posDef 1 1 1 h0⟩

end Witnesses

end ProbabilityTheory
