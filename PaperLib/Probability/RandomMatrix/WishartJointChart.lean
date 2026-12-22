module

public import PaperLib.Probability.RandomMatrix.WishartHouseholderChart
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Probability.Distributions.Wishart.Nonsingular

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer.MinMax
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Congruence
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Determinant
import TauCeti.Probability.Distributions.Wishart.Congruence

/-!
# Householder Chart for the Smallest Two Wishart Eigenvalues

Under standard Lean axioms, this module defines the second-smallest eigenvalue of a real symmetric
matrix and extends the single-chart Householder–stereographic change of variables to the joint law
of the two smallest eigenvalues of a standard real nonsingular Wishart matrix
(`TauCeti.Probability.nonsingularWishartMeasure`).

## Main declarations

* `ProbabilityTheory.wishartSecondMinEigenvalue`: second-smallest real eigenvalue of a symmetric
  matrix on `Fin k` (defined as `0` for `k < 2`).
* `ProbabilityTheory.wishartSecondMinEigenvalue_add_two`: definitional unfolding in dimension
  `m + 2`.
* `ProbabilityTheory.wishartSecondMinEigenvalue_zero`,
  `ProbabilityTheory.wishartSecondMinEigenvalue_one`: vanishing in dimensions `0` and `1`.
* `ProbabilityTheory.continuous_wishartSecondMinEigenvalue`,
  `ProbabilityTheory.measurable_wishartSecondMinEigenvalue`: continuity and Borel measurability.
* `ProbabilityTheory.wishartMinEigenvalue_le_wishartSecondMinEigenvalue`: ordering between the
  smallest and second-smallest eigenvalues in dimension `k ≥ 2`.
* `ProbabilityTheory.lintegral_minTwoEigenvalues_nonsingularWishartMeasure_eq`: exact Householder
  pullback formula for $\int g(\lambda_{\min}(W), \lambda_2(W))\,d\mathrm{Wishart}_{m+2}(m+2+p,I)$.

## References

* Christian E. Häggblom, *Gaussian Critical-Threshold Instability in Real Phase Retrieval*,
  arXiv:2609.28198 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Second-smallest eigenvalue of a real symmetric matrix -/

section SecondMinEigenvalue

/-- The **second-smallest real eigenvalue** of a real symmetric `k × k` matrix, defined via
Mathlib's decreasing spectral enumeration `Matrix.IsHermitian.eigenvalues₀` at index `m` for
`k = m + 2` and `0` for `k < 2`. -/
def wishartSecondMinEigenvalue {k : ℕ}
    (W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ)) : ℝ :=
  match k with
  | 0 => 0
  | 1 => 0
  | m + 2 => (selfAdjoint.isHermitian_coe W).eigenvalues₀
      (Fin.cast (Fintype.card_fin (m + 2)).symm ⟨m, by omega⟩)

/-- Definitional unfolding of `wishartSecondMinEigenvalue` in dimension `m + 2`. -/
theorem wishartSecondMinEigenvalue_add_two {m : ℕ}
    (W : selfAdjoint.submodule ℝ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)) :
    wishartSecondMinEigenvalue W = (selfAdjoint.isHermitian_coe W).eigenvalues₀
      (Fin.cast (Fintype.card_fin (m + 2)).symm ⟨m, by omega⟩) := (rfl)

/-- In dimension zero `wishartSecondMinEigenvalue` vanishes. -/
@[simp]
theorem wishartSecondMinEigenvalue_zero
    (W : selfAdjoint.submodule ℝ (Matrix (Fin 0) (Fin 0) ℝ)) :
    wishartSecondMinEigenvalue W = 0 := (rfl)

/-- In dimension one `wishartSecondMinEigenvalue` vanishes. -/
@[simp]
theorem wishartSecondMinEigenvalue_one
    (W : selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ)) :
    wishartSecondMinEigenvalue W = 0 := (rfl)

/-- `wishartSecondMinEigenvalue` is continuous on the real symmetric subspace. -/
@[fun_prop]
theorem continuous_wishartSecondMinEigenvalue (k : ℕ) :
    Continuous (wishartSecondMinEigenvalue (k := k)) := by
  match k with
  | 0 | 1 => exact continuous_const
  | m + 2 =>
    exact (continuous_apply _).comp (Matrix.continuous_eigenvalues₀.comp
      (continuous_subtypeVal.subtype_mk fun W ↦ selfAdjoint.isHermitian_coe W))

/-- `wishartSecondMinEigenvalue` is Borel measurable on the real symmetric subspace. -/
@[fun_prop]
theorem measurable_wishartSecondMinEigenvalue (k : ℕ) :
    Measurable (wishartSecondMinEigenvalue (k := k)) :=
  (continuous_wishartSecondMinEigenvalue k).measurable

/-- In dimension `k ≥ 2`, the smallest eigenvalue does not exceed the second-smallest eigenvalue. -/
theorem wishartMinEigenvalue_le_wishartSecondMinEigenvalue {k : ℕ} (hk : 2 ≤ k)
    (W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ)) :
    TauCeti.Probability.wishartMinEigenvalue W ≤ wishartSecondMinEigenvalue W := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [TauCeti.Probability.wishartMinEigenvalue_succ, wishartSecondMinEigenvalue_add_two]
  exact (selfAdjoint.isHermitian_coe W).eigenvalues₀_antitone (by change m ≤ m + 1; omega)

end SecondMinEigenvalue

/-! ### Householder–stereographic chart for the smallest two eigenvalues -/

section JointHouseholderChart

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private abbrev Sym (n : ℕ) := selfAdjoint.submodule ℝ (Mat n)

private lemma one_add_sum_sq_pos {m : ℕ} (y : Fin m → ℝ) : 0 < 1 + ∑ j : Fin m, y j ^ 2 := by
  have : 0 ≤ ∑ j : Fin m, y j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _; linarith

private def householderUnit {m : ℕ} (y : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  let r := Real.sqrt (1 + ∑ j : Fin m, y j ^ 2); Fin.cons r⁻¹ (fun j ↦ y j / r)

private lemma householderR_pos {m : ℕ} (y : Fin m → ℝ) :
    0 < Real.sqrt (1 + ∑ j : Fin m, y j ^ 2) := Real.sqrt_pos.mpr (one_add_sum_sq_pos y)

private lemma householderUnit_dotProduct_self {m : ℕ} (y : Fin m → ℝ) :
    dotProduct (householderUnit y) (householderUnit y) = 1 := by
  have h1s := one_add_sum_sq_pos y; set r := Real.sqrt (1 + ∑ j : Fin m, y j ^ 2)
  have hr2 : r ^ 2 = 1 + ∑ j : Fin m, y j ^ 2 := Real.sq_sqrt h1s.le
  simp only [householderUnit, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  change r⁻¹ * r⁻¹ + ∑ j : Fin m, y j / r * (y j / r) = 1
  rw [show ∑ j : Fin m, y j / r * (y j / r) = (∑ j : Fin m, y j ^ 2) / r ^ 2 by
      simp_rw [div_mul_div_comm, ← sq, ← Finset.sum_div],
    ← sq, inv_pow, ← one_div, ← add_div, hr2, div_self h1s.ne']

private def householderRefl {m : ℕ} (y : Fin m → ℝ) : Mat (m + 1) :=
  let r := Real.sqrt (1 + ∑ j : Fin m, y j ^ 2)
  1 - (1 + r⁻¹)⁻¹ • Matrix.vecMulVec (Pi.single 0 (1 : ℝ) + householderUnit y)
    (Pi.single 0 (1 : ℝ) + householderUnit y)

private lemma householderRefl_transpose {m : ℕ} (y : Fin m → ℝ) :
    (householderRefl y)ᵀ = householderRefl y := by
  ext i j; simp [householderRefl, Matrix.one_apply, Matrix.vecMulVec_apply, eq_comm, mul_comm]

private lemma householderRefl_mul_self {m : ℕ} (y : Fin m → ℝ) :
    householderRefl y * householderRefl y = 1 := by
  set r := Real.sqrt (1 + ∑ j : Fin m, y j ^ 2); have hr : 0 < r := householderR_pos y
  set v : Fin (m + 1) → ℝ := Pi.single 0 (1 : ℝ) + householderUnit y
  have hc : 1 + r⁻¹ ≠ 0 := by positivity
  have hvv : dotProduct v v = 2 * (1 + r⁻¹) := by
    rw [show v = Pi.single 0 (1 : ℝ) + householderUnit y from rfl, add_dotProduct, dotProduct_add,
      dotProduct_add, single_dotProduct, one_mul, Pi.single_eq_same,
      householderUnit_dotProduct_self, dotProduct_comm (householderUnit y), single_dotProduct,
      one_mul]; change 1 + r⁻¹ + (r⁻¹ + 1) = _; ring
  have hsq : Matrix.vecMulVec v v * Matrix.vecMulVec v v =
      (dotProduct v v) • Matrix.vecMulVec v v := by
    ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
      dotProduct]
    simp_rw [show ∀ k, v i * v k * (v k * v j) = (v k * v k) * (v i * v j) from fun _ ↦ by ring,
      ← Finset.sum_mul]
  set c : ℝ := (1 + r⁻¹)⁻¹
  change (1 - c • Matrix.vecMulVec v v) * (1 - c • Matrix.vecMulVec v v) = 1
  rw [mul_sub, sub_mul, sub_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, hsq, smul_smul, smul_smul, hvv,
    show c * c * (2 * (1 + r⁻¹)) = 2 * c by simp only [c]; field_simp [hc]]; module

private lemma householderRefl_mulVec {m : ℕ} (y : Fin m → ℝ) (w : Fin (m + 1) → ℝ) :
    householderRefl y *ᵥ w = w - ((1 + (Real.sqrt (1 + ∑ j : Fin m, y j ^ 2))⁻¹)⁻¹ *
      dotProduct (Pi.single 0 (1 : ℝ) + householderUnit y) w) •
      (Pi.single 0 (1 : ℝ) + householderUnit y) := by
  set v : Fin (m + 1) → ℝ := Pi.single 0 (1 : ℝ) + householderUnit y
  set c : ℝ := (1 + (Real.sqrt (1 + ∑ j : Fin m, y j ^ 2))⁻¹)⁻¹
  rw [show householderRefl y = 1 - c • Matrix.vecMulVec v v from rfl, Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec]; ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.vecMulVec_apply]
  rw [show ∑ j, v i * v j * w j = v i * ∑ j, v j * w j by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring

private lemma householderRefl_mulVec_single_zero {m : ℕ} (y : Fin m → ℝ) :
    householderRefl y *ᵥ Pi.single 0 (1 : ℝ) = -householderUnit y := by
  set r := Real.sqrt (1 + ∑ j : Fin m, y j ^ 2); have hr : 0 < r := householderR_pos y
  have hdot : dotProduct (Pi.single 0 (1 : ℝ) + householderUnit y) (Pi.single 0 (1 : ℝ)) =
      1 + r⁻¹ := by rw [dotProduct_single, mul_one, Pi.add_apply, Pi.single_eq_same]; rfl
  rw [householderRefl_mulVec, hdot, inv_mul_cancel₀ (by positivity), one_smul]; abel

private lemma householderRefl_mulVec_unit {m : ℕ} (y : Fin m → ℝ) :
    householderRefl y *ᵥ householderUnit y = -Pi.single 0 (1 : ℝ) := by
  have h := congrArg (householderRefl y *ᵥ ·) (householderRefl_mulVec_single_zero y)
  rw [Matrix.mulVec_mulVec, householderRefl_mul_self, Matrix.one_mulVec, Matrix.mulVec_neg] at h
  exact neg_eq_iff_eq_neg.mp h.symm

private lemma det_householderRefl {m : ℕ} (y : Fin m → ℝ) : |(householderRefl y).det| = 1 := by
  have hsq : (householderRefl y).det ^ 2 = 1 := by
    rw [sq, ← Matrix.det_mul, householderRefl_mul_self, Matrix.det_one]
  exact (sq_eq_one_iff.mp (by rw [sq_abs, hsq])).elim id fun h ↦ by
    linarith [abs_nonneg (householderRefl y).det]

private def diagBlockSym {m : ℕ} (lam : ℝ) (B : Sym m) : Sym (m + 1) :=
  ⟨Matrix.of fun i j ↦ Fin.cases (Fin.cases lam (fun _ ↦ 0) j)
      (fun k ↦ Fin.cases 0 (fun l ↦ (B : Mat m) k l) j) i,
    Matrix.IsHermitian.ext fun i j ↦ by
      refine Fin.cases ?_ (fun _ ↦ ?_) i <;> refine Fin.cases ?_ (fun _ ↦ ?_) j <;>
        simp [selfAdjoint.coe_apply_comm B]⟩

private lemma det_diagBlockSym {m : ℕ} (lam : ℝ) (B : Sym m) :
    (diagBlockSym lam B : Mat (m + 1)).det = lam * (B : Mat m).det := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, diagBlockSym, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
    Fin.val_zero, pow_zero, one_mul, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]; congr 1

private lemma trace_diagBlockSym {m : ℕ} (lam : ℝ) (B : Sym m) :
    (diagBlockSym lam B : Mat (m + 1)).trace = lam + (B : Mat m).trace := by
  simp [Matrix.trace, Fin.sum_univ_succ, diagBlockSym]

private def symmSplitEquiv (m : ℕ) : (ℝ × (Fin m → ℝ) × Sym m) ≃L[ℝ] Sym (m + 1) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ ⟨Matrix.of fun i j ↦ Fin.cases (Fin.cases p.1 p.2.1 j)
          (fun k ↦ Fin.cases (p.2.1 k) (fun l ↦ (p.2.2 : Mat m) k l) j) i,
        Matrix.IsHermitian.ext fun i j ↦ by
          refine Fin.cases ?_ (fun _ ↦ ?_) i <;> refine Fin.cases ?_ (fun _ ↦ ?_) j <;>
            simp [selfAdjoint.coe_apply_comm p.2.2]⟩
      invFun := fun A ↦ ((A : Mat (m + 1)) 0 0, fun j ↦ (A : Mat (m + 1)) 0 j.succ,
        ⟨Matrix.of fun i j ↦ (A : Mat (m + 1)) i.succ j.succ,
          Matrix.IsHermitian.ext fun i j ↦ by simp [selfAdjoint.coe_apply_comm A]⟩)
      map_add' := fun _ _ ↦ Subtype.ext <| by
        ext i j; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> refine Fin.cases ?_ (fun _ ↦ ?_) j <;> simp
      map_smul' := fun _ _ ↦ Subtype.ext <| by
        ext i j; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> refine Fin.cases ?_ (fun _ ↦ ?_) j <;> simp
      left_inv := fun ⟨_, _, _⟩ ↦ Prod.ext rfl (Prod.ext (funext fun _ ↦ rfl) (Subtype.ext <|
        Matrix.ext fun _ _ ↦ rfl))
      right_inv := fun A ↦ Subtype.ext <| by
        ext i j; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> refine Fin.cases ?_ (fun _ ↦ ?_) j <;>
          simp [selfAdjoint.coe_apply_comm A] }

private lemma measurePreserving_symmSplitEquiv (m : ℕ) :
    MeasurePreserving (symmSplitEquiv m)
      (volume.prod (volume.prod (symmetricLebesgue m))) (symmetricLebesgue (m + 1)) := by
  let P0 : upperTriangle (m + 1) → Prop := fun x ↦ x.val.1 = 0 ∧ x.val.2 = 0
  let P1 : {x : upperTriangle (m + 1) // ¬ P0 x} → Prop := fun x ↦ x.val.val.1 = 0
  let e0 : {x : upperTriangle (m + 1) // P0 x} ≃ Unit :=
    { toFun := fun _ ↦ (), invFun := fun _ ↦ ⟨⟨(0, 0), le_rfl⟩, ⟨rfl, rfl⟩⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, hi, hj⟩ ↦ Subtype.ext (Subtype.ext (Prod.ext hi.symm hj.symm))
      right_inv := fun ⟨⟩ ↦ rfl }
  let e1 : {x : {x : upperTriangle (m + 1) // ¬ P0 x} // P1 x} ≃ Fin m :=
    { toFun := fun ⟨⟨⟨⟨_, j⟩, _⟩, hne⟩, hi⟩ ↦ j.pred fun hj ↦ hne ⟨hi, hj⟩
      invFun := fun l ↦ ⟨⟨⟨(0, l.succ), Fin.zero_le _⟩, fun h ↦ Fin.succ_ne_zero l h.2⟩, rfl⟩
      left_inv := fun ⟨⟨⟨⟨_, j⟩, _⟩, hne⟩, hi⟩ ↦ Subtype.ext <| Subtype.ext <| Subtype.ext <|
        Prod.ext hi.symm (Fin.succ_pred j fun hj ↦ hne ⟨hi, hj⟩)
      right_inv := fun l ↦ Fin.pred_succ l }
  let e2 : {x : {x : upperTriangle (m + 1) // ¬ P0 x} // ¬ P1 x} ≃ upperTriangle m :=
    { toFun := fun ⟨⟨⟨⟨i, j⟩, hij⟩, _⟩, hi⟩ ↦
        have hj : j ≠ 0 := fun h0 ↦ hi (le_antisymm (h0 ▸ hij) (Fin.zero_le _))
        ⟨(i.pred hi, j.pred hj), by
          rw [← Fin.succ_le_succ_iff, Fin.succ_pred, Fin.succ_pred]; exact hij⟩
      invFun := fun ⟨⟨k, l⟩, hkl⟩ ↦
        ⟨⟨⟨(k.succ, l.succ), Fin.succ_le_succ_iff.mpr hkl⟩, fun h ↦ Fin.succ_ne_zero k h.1⟩,
          Fin.succ_ne_zero k⟩
      left_inv := fun ⟨⟨⟨⟨i, j⟩, hij⟩, _⟩, hi⟩ ↦ Subtype.ext <| Subtype.ext <| Subtype.ext <|
        Prod.ext (Fin.succ_pred i hi)
          (Fin.succ_pred j fun h0 ↦ hi (le_antisymm (h0 ▸ hij) (Fin.zero_le _)))
      right_inv := fun ⟨⟨k, l⟩, _⟩ ↦ Subtype.ext <| Prod.ext
        (Fin.pred_succ k (h := Fin.succ_ne_zero k)) (Fin.pred_succ l (h := Fin.succ_ne_zero l)) }
  have hinv_mp : MeasurePreserving (symmSplitEquiv m).symm
      (symmetricLebesgue (m + 1)) (volume.prod (volume.prod (symmetricLebesgue m))) := by
    have hcomp := ((MeasurePreserving.id volume).prod
        ((MeasurePreserving.id volume).prod (measurePreserving_symmetricCoordinates_symm m))).comp
      (((((MeasureTheory.volume_preserving_funUnique Unit ℝ).comp
          (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) e0)).prod
        (((MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) e1).prod
          (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) e2)).comp
          (MeasureTheory.volume_preserving_piEquivPiSubtypeProd _ P1))).comp
        (MeasureTheory.volume_preserving_piEquivPiSubtypeProd _ P0)).comp
        (measurePreserving_symmetricCoordinates (m + 1)))
    rw [show ⇑(symmSplitEquiv m).symm =
        (Prod.map id (Prod.map id (symmetricCoordinates m).symm)) ∘
        ((Prod.map ((MeasurableEquiv.funUnique Unit ℝ) ∘
            (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e0))
          ((Prod.map (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e1)
              (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e2)) ∘
            MeasurableEquiv.piEquivPiSubtypeProd _ P1)) ∘
          MeasurableEquiv.piEquivPiSubtypeProd _ P0) ∘ symmetricCoordinates (m + 1) from
        funext fun A ↦ Prod.ext (by simp [symmSplitEquiv, e0, symmetricCoordinates_apply,
          MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast])
        (Prod.ext (funext fun _ ↦ by simp [symmSplitEquiv, e1, symmetricCoordinates_apply,
            MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]) (Subtype.ext <| by
          ext k l; rcases le_total k l with hkl | hlk
          · simp [symmSplitEquiv, e2, coe_symmetricCoordinates_symm_apply_of_le m _ hkl,
              symmetricCoordinates_apply, MeasurableEquiv.piCongrLeft,
              Equiv.piCongrLeft_apply_eq_cast]
          · simp [symmSplitEquiv, e2, coe_symmetricCoordinates_symm_apply_of_ge m _ hlk,
              symmetricCoordinates_apply, MeasurableEquiv.piCongrLeft,
              Equiv.piCongrLeft_apply_eq_cast, selfAdjoint.coe_apply_comm A]))]
    exact hcomp
  exact hinv_mp.symm ((symmSplitEquiv m).symm.toHomeomorph.toMeasurableEquiv)

private def householderChart {m : ℕ} (p : ℝ × (Fin m → ℝ) × Sym m) : Sym (m + 1) :=
  Matrix.symmetricCongruenceLinearMap (householderRefl p.2.1) (diagBlockSym p.1 p.2.2)

private lemma coe_householderChart {m : ℕ} (p : ℝ × (Fin m → ℝ) × Sym m) :
    (householderChart p : Mat (m + 1)) =
      householderRefl p.2.1 * (diagBlockSym p.1 p.2.2 : Mat (m + 1)) * householderRefl p.2.1 := by
  simp [householderChart, householderRefl_transpose]

private def householderDomain (m : ℕ) : Set (ℝ × (Fin m → ℝ) × Sym m) :=
  {p | 0 < p.1 ∧ ((p.2.2 : Mat m) - p.1 • 1).PosDef}

private lemma measurableSet_householderDomain (m : ℕ) : MeasurableSet (householderDomain m) :=
  ((isOpen_lt continuous_const continuous_fst).inter ((isOpen_posDefMatrix m).preimage
    ((continuous_snd.comp continuous_snd).sub (continuous_fst.smul (continuous_const : Continuous
      fun _ ↦ (⟨1, Matrix.isHermitian_one⟩ : Sym m)))))).measurableSet

private lemma posDef_of_sub_smul_posDef {m : ℕ} {lam : ℝ} {B : Sym m}
    (hlam : 0 < lam) (hB : ((B : Mat m) - lam • 1).PosDef) : (B : Mat m).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨selfAdjoint.isHermitian_coe B, fun w hw ↦ ?_⟩
  have hBw : 0 < dotProduct w (((B : Mat m) - lam • 1) *ᵥ w) := by
    simpa [star_trivial] using hB.dotProduct_mulVec_pos hw
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
    Matrix.one_mulVec, smul_eq_mul] at hBw
  have hww : 0 ≤ dotProduct w w := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (w j)
  simpa [star_trivial] using (by nlinarith : 0 < dotProduct w ((B : Mat m) *ᵥ w))

private lemma householderChart_posDef {m : ℕ} {p : ℝ × (Fin m → ℝ) × Sym m}
    (hp : p ∈ householderDomain m) : (householderChart p : Mat (m + 1)).PosDef := by
  have hD : (diagBlockSym p.1 p.2.2 : Mat (m + 1)).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨selfAdjoint.isHermitian_coe _, fun v hv ↦ ?_⟩
    have hq : dotProduct (star v) ((diagBlockSym p.1 p.2.2 : Mat (m + 1)) *ᵥ v) =
        p.1 * v 0 ^ 2 + dotProduct (fun j ↦ v j.succ) ((p.2.2 : Mat m) *ᵥ (fun j ↦ v j.succ)) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, diagBlockSym,
        Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, zero_mul, Finset.sum_const_zero, add_zero,
        zero_add]; ring
    rw [hq]; set w : Fin m → ℝ := fun j ↦ v j.succ; have := hp.1
    by_cases hw : w = 0
    · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ Fin.cases h0 (fun j ↦ congrFun hw j) i)
      rw [hw, Matrix.mulVec_zero, dotProduct_zero, add_zero]; positivity
    · have hBw := (posDef_of_sub_smul_posDef hp.1 hp.2).dotProduct_mulVec_pos hw
      simp only [star_trivial] at hBw; nlinarith [sq_nonneg (v 0)]
  have hQ : (householderRefl p.2.1).det ≠ 0 := fun h0 ↦ by
    have := det_householderRefl p.2.1; rw [h0, abs_zero] at this; norm_num at this
  rw [coe_householderChart, show householderRefl p.2.1 * (diagBlockSym p.1 p.2.2 : Mat (m + 1)) *
      householderRefl p.2.1 = (householderRefl p.2.1)ᴴ * (diagBlockSym p.1 p.2.2 : Mat (m + 1)) *
      householderRefl p.2.1 by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, householderRefl_transpose]]
  exact hD.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hQ)))

private lemma diagBlockSym_mulVec_single_zero {m : ℕ} (lam : ℝ) (B : Sym m) :
    (diagBlockSym lam B : Mat (m + 1)) *ᵥ Pi.single 0 (1 : ℝ) = lam • Pi.single 0 (1 : ℝ) := by
  ext i; rw [Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_mul, mul_one, Matrix.col_apply,
    Pi.smul_apply, smul_eq_mul]; refine Fin.cases ?_ (fun k ↦ ?_) i <;> simp [diagBlockSym]

private lemma diagBlockSym_mulVec_cons_zero {m : ℕ} (lam : ℝ) (B : Sym m) (u : Fin m → ℝ) :
    (diagBlockSym lam B : Mat (m + 1)) *ᵥ Fin.cons 0 u = Fin.cons 0 ((B : Mat m) *ᵥ u) := by
  ext i; refine Fin.cases ?_ (fun k ↦ ?_) i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, diagBlockSym]

private lemma householderChart_eigenvalues₀ {m : ℕ} {p : ℝ × (Fin m → ℝ) × Sym m}
    (hp : p ∈ householderDomain m) :
    ∀ i : Fin (m + 1), (selfAdjoint.isHermitian_coe (householderChart p)).eigenvalues₀
        (Fin.cast (Fintype.card_fin (m + 1)).symm i) =
      Fin.snoc (α := fun _ ↦ ℝ) (fun k : Fin m ↦ (selfAdjoint.isHermitian_coe p.2.2).eigenvalues₀
        (Fin.cast (Fintype.card_fin m).symm k)) p.1 i := by
  rcases p with ⟨lam, y, B⟩; rcases hp with ⟨_, hBlam⟩
  set Q : Mat (m + 1) := householderRefl y; have hQ2 : Q * Q = 1 := householderRefl_mul_self y
  have hQt : Qᵀ = Q := householderRefl_transpose y; have hB := selfAdjoint.isHermitian_coe B
  have hBs := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  have hWs := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (selfAdjoint.isHermitian_coe (householderChart (lam, y, B)))
  let c1 : Fin m → Fin (Fintype.card (Fin m)) := Fin.cast (Fintype.card_fin m).symm
  let eB : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
    (hBs.eigenvectorBasis finrank_euclideanSpace).reindex (finCongr (Fintype.card_fin m))
  let v : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) :=
    Fin.snoc (fun k : Fin m ↦ WithLp.toLp 2 (Q *ᵥ Fin.cons 0 (WithLp.ofLp (eB k))))
      (WithLp.toLp 2 (Q *ᵥ Pi.single 0 (1 : ℝ)))
  let μ : Fin (m + 1) → ℝ := Fin.snoc (fun k : Fin m ↦ hB.eigenvalues₀ (c1 k)) lam
  have hQdot : ∀ a b : Fin (m + 1) → ℝ, dotProduct (Q *ᵥ a) (Q *ᵥ b) = dotProduct a b := fun a b ↦
    by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQt, Matrix.mulVec_mulVec, hQ2,
      Matrix.one_mulVec]
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro i j
    refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> refine Fin.lastCases ?_ (fun l ↦ ?_) j
    · simp only [v, Fin.snoc_last, EuclideanSpace.inner_toLp_toLp, star_trivial, hQdot,
        single_dotProduct, Pi.single_eq_same, mul_one, ↓reduceIte]
    · simp only [v, Fin.snoc_last, Fin.snoc_castSucc, EuclideanSpace.inner_toLp_toLp, star_trivial,
        hQdot, (Fin.castSucc_lt_last l).ne', ↓reduceIte]
      rw [dotProduct_single, Fin.cons_zero, mul_one]
    · simp only [v, Fin.snoc_last, Fin.snoc_castSucc, EuclideanSpace.inner_toLp_toLp, star_trivial,
        hQdot, (Fin.castSucc_lt_last k).ne, ↓reduceIte]
      rw [single_dotProduct, Fin.cons_zero, one_mul]
    · simp only [v, Fin.snoc_castSucc, EuclideanSpace.inner_toLp_toLp, star_trivial, hQdot,
        Fin.castSucc_inj]
      rw [show dotProduct (Fin.cons (0 : ℝ) (WithLp.ofLp (eB l)))
          (Fin.cons (0 : ℝ) (WithLp.ofLp (eB k))) = ⟪eB k, eB l⟫ by
            simp [dotProduct, Fin.sum_univ_succ, EuclideanSpace.inner_eq_star_dotProduct],
        orthonormal_iff_ite.mp eB.orthonormal k l]
  have hBk : ∀ k : Fin m, (B : Mat m) *ᵥ WithLp.ofLp (eB k) =
      hB.eigenvalues₀ (c1 k) • WithLp.ofLp (eB k) := fun k ↦ by
    have h1 : eB k = hBs.eigenvectorBasis finrank_euclideanSpace (c1 k) := by
      simp only [eB, OrthonormalBasis.reindex_apply, finCongr_symm, finCongr_apply, c1]
    rw [h1]; exact congrArg WithLp.ofLp (hBs.apply_eigenvectorBasis finrank_euclideanSpace (c1 k))
  have hlam_lt : ∀ k : Fin m, lam < hB.eigenvalues₀ (c1 k) := fun k ↦ by
    set u : Fin m → ℝ := WithLp.ofLp (eB k)
    have hu1 : dotProduct u u = 1 := by
      have : dotProduct u u = ⟪eB k, eB k⟫ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [u]
      rw [this, orthonormal_iff_ite.mp eB.orthonormal k k]; simp
    have hpos : 0 < dotProduct u (((B : Mat m) - lam • 1) *ᵥ u) := by
      simpa [star_trivial] using hBlam.dotProduct_mulVec_pos (fun h0 ↦ by simp [h0] at hu1)
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec,
      smul_eq_mul, hBk k, dotProduct_smul, smul_eq_mul, hu1, mul_one, mul_one] at hpos; linarith
  let b := basisOfOrthonormalOfCardEqFinrank hv_ortho (by simp)
  have hμ_anti : Antitone μ := fun i j ↦ by
    refine Fin.lastCases (fun hij ↦ ?_) (fun k ↦ ?_) i
    · rw [le_antisymm (Fin.le_last j) hij]
    · refine Fin.lastCases (fun _ ↦ ?_) (fun l hij ↦ ?_) j
      · simpa only [μ, Fin.snoc_castSucc, Fin.snoc_last] using (hlam_lt k).le
      · simp only [μ, Fin.snoc_castSucc]
        exact hB.eigenvalues₀_antitone (by simpa [c1] using hij)
  have heig : ∀ i : Fin (m + 1),
      Matrix.toEuclideanLin (householderChart (lam, y, B) : Mat (m + 1)) (b i) = μ i • b i := by
    intro i
    rw [show b i = v i by simp [b, coe_basisOfOrthonormalOfCardEqFinrank]]
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · apply WithLp.ofLp_injective; simp only [v, μ, Fin.snoc_last, Matrix.toLpLin_apply]
      change (householderChart (lam, y, B) : Mat (m + 1)) *ᵥ (Q *ᵥ Pi.single 0 1) = _
      rw [coe_householderChart]; dsimp only; rw [show householderRefl y = Q from rfl,
        Matrix.mulVec_mulVec, Matrix.mul_assoc, hQ2, Matrix.mul_one, ← Matrix.mulVec_mulVec,
        diagBlockSym_mulVec_single_zero, Matrix.mulVec_smul, WithLp.ofLp_smul]
    · apply WithLp.ofLp_injective; simp only [v, μ, Fin.snoc_castSucc, Matrix.toLpLin_apply]
      change (householderChart (lam, y, B) : Mat (m + 1)) *ᵥ
        (Q *ᵥ Fin.cons 0 (WithLp.ofLp (eB k))) = _
      rw [coe_householderChart]; dsimp only; rw [show householderRefl y = Q from rfl,
        Matrix.mulVec_mulVec, Matrix.mul_assoc, hQ2, Matrix.mul_one, ← Matrix.mulVec_mulVec,
        diagBlockSym_mulVec_cons_zero, hBk k,
        show Fin.cons (0 : ℝ) (hB.eigenvalues₀ (c1 k) • WithLp.ofLp (eB k)) =
          hB.eigenvalues₀ (c1 k) • Fin.cons (0 : ℝ) (WithLp.ofLp (eB k)) from funext fun r ↦
            Fin.cases (by simp) (fun _ ↦ by simp) r, Matrix.mulVec_smul, WithLp.ofLp_smul]
  have heq_eig := hWs.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace_fin b hμ_anti heig
  intro i; rw [Matrix.IsHermitian.eigenvalues₀, hWs.eigenvalues_cast finrank_euclideanSpace
      finrank_euclideanSpace_fin (Fintype.card_fin _),
    show Fin.cast (Fintype.card_fin (m + 1)) (Fin.cast (Fintype.card_fin (m + 1)).symm i) = i by
      ext; simp, heq_eig]

private lemma wishartMinEigenvalue_householderChart {m : ℕ} {p : ℝ × (Fin m → ℝ) × Sym m}
    (hp : p ∈ householderDomain m) : wishartMinEigenvalue (householderChart p) = p.1 := by
  rw [wishartMinEigenvalue_succ, householderChart_eigenvalues₀ hp (Fin.last m), Fin.snoc_last]

private lemma wishartSecondMinEigenvalue_householderChart {m : ℕ}
    {p : ℝ × (Fin (m + 1) → ℝ) × Sym (m + 1)} (hp : p ∈ householderDomain (m + 1)) :
    wishartSecondMinEigenvalue (householderChart p) = wishartMinEigenvalue p.2.2 := by
  rw [wishartSecondMinEigenvalue_add_two, householderChart_eigenvalues₀ hp ⟨m, by omega⟩,
    show (⟨m, by omega⟩ : Fin (m + 2)) = Fin.castSucc (Fin.last m) by ext; simp,
    Fin.snoc_castSucc, wishartMinEigenvalue_succ]

private lemma householderChart_ker {m : ℕ} {p : ℝ × (Fin m → ℝ) × Sym m}
    (hp : p ∈ householderDomain m) {v : Fin (m + 1) → ℝ}
    (hv : (householderChart p : Mat (m + 1)) *ᵥ v = p.1 • v) :
    ∃ c : ℝ, v = c • householderUnit p.2.1 := by
  have hQ2 := householderRefl_mul_self p.2.1
  set w := householderRefl p.2.1 *ᵥ v; set z : Fin m → ℝ := fun j ↦ w j.succ
  have hDw : (diagBlockSym p.1 p.2.2 : Mat (m + 1)) *ᵥ w = p.1 • w := by
    have h := congrArg (fun x ↦ householderRefl p.2.1 *ᵥ x) hv
    rwa [coe_householderChart, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hQ2, Matrix.one_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul] at h
  have hz0 : z = 0 := by
    by_contra hne
    have hpos : (0 : ℝ) < dotProduct z (((p.2.2 : Mat m) - p.1 • 1) *ᵥ z) := by
      simpa [star_trivial] using hp.2.dotProduct_mulVec_pos hne
    have hBz : ((p.2.2 : Mat m) - p.1 • 1) *ᵥ z = 0 := by
      ext j; rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hj := congrFun hDw j.succ
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, diagBlockSym, Matrix.of_apply,
        Fin.cases_succ, Fin.cases_zero, zero_mul, zero_add, Pi.smul_apply, smul_eq_mul] at hj
      change (∑ i : Fin m, (p.2.2 : Mat m) j i * w i.succ) - p.1 * w j.succ = 0; linarith
    rw [hBz, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
  refine ⟨-w 0, ?_⟩
  rw [show v = householderRefl p.2.1 *ᵥ w by
      simp only [w, Matrix.mulVec_mulVec, hQ2, Matrix.one_mulVec],
    show w = w 0 • Pi.single 0 (1 : ℝ) from funext fun i ↦
      Fin.cases (by simp) (fun j ↦ by simp [show w j.succ = 0 from congrFun hz0 j]) i,
    Matrix.mulVec_smul, householderRefl_mulVec_single_zero, smul_neg, neg_smul]; simp

private lemma injOn_householderChart (m : ℕ) :
    Set.InjOn (householderChart (m := m)) (householderDomain m) := by
  rintro ⟨lam1, y1, B1⟩ h1 ⟨lam2, y2, B2⟩ h2 heq
  have hlam : lam1 = lam2 := (wishartMinEigenvalue_householderChart h1).symm.trans
    (by rw [heq, wishartMinEigenvalue_householderChart h2])
  subst hlam
  obtain ⟨c, hc⟩ := householderChart_ker h2 (v := householderUnit y1) (by
    rw [← heq, coe_householderChart, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      householderRefl_mulVec_unit, Matrix.mulVec_neg, diagBlockSym_mulVec_single_zero,
      Matrix.mulVec_neg, Matrix.mulVec_smul, householderRefl_mulVec_single_zero, smul_neg, neg_neg])
  have hc2 : c ^ 2 = 1 := by
    have hdot := congrArg (fun v ↦ dotProduct v v) hc
    simp only [householderUnit_dotProduct_self, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      mul_one] at hdot; linarith [sq c]
  have hcpos : 0 < c := by
    have h0 := congrFun hc 0; simp only [householderUnit, Fin.cons_zero, Pi.smul_apply,
      smul_eq_mul] at h0
    have := inv_pos.mpr (householderR_pos y1); have := inv_pos.mpr (householderR_pos y2); nlinarith
  rw [show c = 1 by nlinarith, one_smul] at hc
  have hr_eq : Real.sqrt (1 + ∑ j : Fin m, y1 j ^ 2) = Real.sqrt (1 + ∑ j : Fin m, y2 j ^ 2) :=
    inv_injective (by simpa [householderUnit] using congrFun hc 0)
  have hy : y1 = y2 := funext fun j ↦ by
    have hj := congrFun hc j.succ; simp only [householderUnit, Fin.cons_succ, hr_eq] at hj
    exact (div_left_inj₀ (householderR_pos y2).ne').mp hj
  subst hy
  have hD : (diagBlockSym lam1 B1 : Mat (m + 1)) = (diagBlockSym lam1 B2 : Mat (m + 1)) := by
    have h := congrArg (fun M : Sym (m + 1) ↦
      householderRefl y1 * (M : Mat (m + 1)) * householderRefl y1) heq
    have hQ := householderRefl_mul_self y1; simp only [coe_householderChart] at h
    have hs : ∀ X : Mat (m + 1), householderRefl y1 * (householderRefl y1 * X *
        householderRefl y1) * householderRefl y1 = X := fun X ↦ by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ, Matrix.one_mul, Matrix.mul_assoc, hQ,
        Matrix.mul_one]
    simpa only [hs] using h
  have hB : B1 = B2 := Subtype.ext <| Matrix.ext fun i j ↦ by
    simpa [diagBlockSym] using congrFun (congrFun hD i.succ) j.succ
  subst hB; rfl

private def krylovDetPoly (m : ℕ) : MvPolynomial (upperTriangle (m + 1)) ℝ :=
  let C : Matrix (Fin m) (Fin m) (MvPolynomial (upperTriangle (m + 1)) ℝ) := Matrix.of fun i j ↦
    if h : i ≤ j then MvPolynomial.X ⟨(i.succ, j.succ), Fin.succ_le_succ_iff.mpr h⟩
    else MvPolynomial.X ⟨(j.succ, i.succ), Fin.succ_le_succ_iff.mpr (le_of_not_ge h)⟩
  let a : Fin m → MvPolynomial (upperTriangle (m + 1)) ℝ :=
    fun i ↦ MvPolynomial.X ⟨(0, i.succ), Fin.zero_le _⟩
  (Matrix.of fun i (j : Fin m) ↦ ((C ^ (j : ℕ)) *ᵥ a) i).det

private lemma eval_krylovDetPoly (m : ℕ) (x : upperTriangle (m + 1) → ℝ) :
    MvPolynomial.eval x (krylovDetPoly m) =
      let A : Mat (m + 1) := ((symmetricCoordinates (m + 1)).symm x : Mat (m + 1))
      let C : Mat m := Matrix.of fun i j ↦ A i.succ j.succ
      (Matrix.of fun i (j : Fin m) ↦ ((C ^ (j : ℕ)) *ᵥ fun k ↦ A 0 k.succ) i).det := by
  set A : Mat (m + 1) := ((symmetricCoordinates (m + 1)).symm x : Mat (m + 1))
  set C : Mat m := Matrix.of fun i j ↦ A i.succ j.succ; set a : Fin m → ℝ := fun i ↦ A 0 i.succ
  set Cpoly : Matrix (Fin m) (Fin m) (MvPolynomial (upperTriangle (m + 1)) ℝ) := Matrix.of fun i j ↦
    if h : i ≤ j then MvPolynomial.X ⟨(i.succ, j.succ), Fin.succ_le_succ_iff.mpr h⟩
    else MvPolynomial.X ⟨(j.succ, i.succ), Fin.succ_le_succ_iff.mpr (le_of_not_ge h)⟩
  have hCmap : Cpoly.map (MvPolynomial.eval x) = C := by
    ext i j; simp only [Cpoly, C, Matrix.map_apply, Matrix.of_apply]
    by_cases h : i ≤ j
    · rw [dite_eq_left h, MvPolynomial.eval_X]
      exact (coe_symmetricCoordinates_symm_apply_of_le (m + 1) x (Fin.succ_le_succ_iff.mpr h)).symm
    · rw [dite_eq_right h, MvPolynomial.eval_X]
      exact (coe_symmetricCoordinates_symm_apply_of_ge (m + 1) x
        (Fin.succ_le_succ_iff.mpr (le_of_not_ge h))).symm
  have hpow : ∀ n : ℕ, (Cpoly ^ n).map (MvPolynomial.eval x) = C ^ n := fun n ↦ by
    induction n with
    | zero => ext i j; simp [Matrix.one_apply]
    | succ n ih =>
      rw [pow_succ, pow_succ, ← ih, ← hCmap]; ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
  rw [krylovDetPoly, RingHom.map_det]; congr 1; ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply,
    Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, ← Matrix.map_apply (f := MvPolynomial.eval x), hpow (j : ℕ), MvPolynomial.eval_X,
    ← coe_symmetricCoordinates_symm_apply_of_le (m + 1) x (Fin.zero_le _)]

private lemma krylovDetPoly_ne_zero (m : ℕ) : krylovDetPoly m ≠ 0 := by
  intro h0; let D : Mat m := Matrix.diagonal (fun i : Fin m ↦ (i : ℝ))
  let A : Sym (m + 1) := symmSplitEquiv m (0, fun _ ↦ 1, ⟨D,
    Matrix.isHermitian_diagonal_of_self_adjoint _ (IsSelfAdjoint.all _)⟩)
  have hev := eval_krylovDetPoly m (symmetricCoordinates (m + 1) A)
  rw [h0, map_zero] at hev; dsimp only at hev; rw [ContinuousLinearEquiv.symm_apply_apply] at hev
  rw [show (Matrix.of fun i j ↦ (A : Mat (m + 1)) i.succ j.succ) = D from Matrix.ext fun _ _ ↦ rfl,
    show (fun i : Fin m ↦ (A : Mat (m + 1)) 0 i.succ) = fun _ ↦ (1 : ℝ) from rfl,
    show (Matrix.of fun i (j : Fin m) ↦ ((D ^ (j : ℕ)) *ᵥ (fun _ ↦ (1 : ℝ))) i) =
      Matrix.vandermonde (fun i : Fin m ↦ (i : ℝ)) from Matrix.ext fun i j ↦ by
        rw [Matrix.of_apply, show D ^ (j : ℕ) = Matrix.diagonal (fun k : Fin m ↦
          (k : ℝ) ^ (j : ℕ)) by simp [D, Matrix.diagonal_pow, Pi.pow_def],
          Matrix.mulVec_diagonal, Matrix.vandermonde_apply, mul_one]] at hev
  exact (Matrix.det_vandermonde_ne_zero_iff.mpr fun _ _ hij ↦ Fin.ext (Nat.cast_injective hij))
    hev.symm

private lemma posDef_mem_householderImage_of_krylov_ne_zero {m : ℕ} {A : Sym (m + 1)}
    (hA : (A : Mat (m + 1)).PosDef)
    (hkry : MvPolynomial.eval (symmetricCoordinates (m + 1) A) (krylovDetPoly m) ≠ 0) :
    A ∈ householderChart '' householderDomain m := by
  set M : Mat (m + 1) := A.val; set C : Mat m := Matrix.of fun i j ↦ M i.succ j.succ
  set a : Fin m → ℝ := fun i ↦ M 0 i.succ
  have hC_symm : Cᵀ = C := by ext i j; simp [C, M, selfAdjoint.coe_apply_comm A]
  have hdetK : (Matrix.of fun i (j : Fin m) ↦ ((C ^ (j : ℕ)) *ᵥ a) i).det ≠ 0 := by
    have hev := eval_krylovDetPoly m (symmetricCoordinates (m + 1) A)
    dsimp only at hev; rw [ContinuousLinearEquiv.symm_apply_apply] at hev; exact hev ▸ hkry
  have heig_zero_first : ∀ (μ : ℝ) (v : Fin (m + 1) → ℝ), M *ᵥ v = μ • v → v 0 = 0 → v = 0 := by
    intro μ v hv hv0; set w : Fin m → ℝ := fun j ↦ v j.succ
    have haw : dotProduct a w = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hv0, a, w] using congrFun hv 0
    have hCw : C *ᵥ w = μ • w := funext fun i ↦ by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hv0, C, w] using congrFun hv i.succ
    have hCpow : ∀ n : ℕ, C ^ n *ᵥ w = μ ^ n • w := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hCw, smul_smul, pow_succ]
    have hKTw : (Matrix.of fun i (j : Fin m) ↦ ((C ^ (j : ℕ)) *ᵥ a) i)ᵀ *ᵥ w = 0 := by
      ext j; change dotProduct (C ^ (j : ℕ) *ᵥ a) w = 0
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_pow, hC_symm, dotProduct_comm, hCpow, dotProduct_smul, smul_eq_mul,
        haw, mul_zero]
    have hw0 := Matrix.eq_zero_of_mulVec_eq_zero (by rwa [Matrix.det_transpose]) hKTw
    exact funext fun i ↦ Fin.cases hv0 (fun j ↦ congrFun hw0 j) i
  set lam := wishartMinEigenvalue A; have hlam : 0 < lam := wishartMinEigenvalue_pos hA
  obtain ⟨v0, hv0_unit, hv0_eig⟩ := exists_unit_eigenvector_wishartMinEigenvalue A
  have hv0_0 : v0 0 ≠ 0 := fun h ↦
    (fun h0 : v0 = 0 ↦ by simp [h0] at hv0_unit) (heig_zero_first lam v0 hv0_eig h)
  let sgn : ℝ := if 0 < v0 0 then 1 else -1; let u : Fin (m + 1) → ℝ := sgn • v0
  have hu0 : 0 < u 0 := by rcases lt_or_gt_of_ne hv0_0 with h | h <;> simp [u, sgn, h, h.not_gt]
  have hu_unit : dotProduct u u = 1 := by
    simp only [u, dotProduct_smul, smul_dotProduct, smul_eq_mul, hv0_unit, mul_one, sgn]
    split_ifs <;> norm_num
  have hu_eig : M *ᵥ u = lam • u := by
    rw [show u = sgn • v0 from rfl, Matrix.mulVec_smul, hv0_eig, smul_comm]
  let y : Fin m → ℝ := fun j ↦ u j.succ / u 0
  have hr_eq : Real.sqrt (1 + ∑ j : Fin m, y j ^ 2) = (u 0)⁻¹ := by
    have hu1 : u 0 ^ 2 + ∑ j : Fin m, u j.succ ^ 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_succ, sq] using hu_unit
    rw [(show 1 + ∑ j : Fin m, y j ^ 2 = (u 0)⁻¹ ^ 2 by
      simp only [y, div_pow, ← Finset.sum_div]; field_simp [hu0.ne']; linarith),
      Real.sqrt_sq (inv_pos.mpr hu0).le]
  have hu_eq : householderUnit y = u := funext fun i ↦ Fin.cases (by simp [householderUnit, hr_eq])
    (fun j ↦ by simp only [householderUnit, Fin.cons_succ, hr_eq, y, div_inv_eq_mul]
                exact div_mul_cancel₀ _ hu0.ne') i
  set Q := householderRefl y; have hQ2 : Q * Q = 1 := householderRefl_mul_self y
  have hQt : Qᵀ = Q := householderRefl_transpose y; set D : Mat (m + 1) := Q * M * Q
  have hD_symm : D.IsHermitian := by
    have h := Matrix.isHermitian_mul_mul_conjTranspose Q (selfAdjoint.isHermitian_coe A)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hQt] at h
  have hDe0 : D *ᵥ Pi.single 0 (1 : ℝ) = lam • Pi.single 0 (1 : ℝ) := by
    rw [show D = Q * M * Q from rfl, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      householderRefl_mulVec_single_zero, hu_eq, Matrix.mulVec_neg, hu_eig, Matrix.mulVec_neg,
      Matrix.mulVec_smul, ← hu_eq, householderRefl_mulVec_unit, smul_neg, neg_neg]
  let B : Sym m := ⟨Matrix.of fun i j ↦ D i.succ j.succ, Matrix.IsHermitian.ext fun i j ↦ by
    simpa [Matrix.conjTranspose_apply, star_trivial] using
      congrFun (congrFun hD_symm i.succ) j.succ⟩
  have hD_eq : D = (diagBlockSym lam B : Mat (m + 1)) := by
    have hcol0 : ∀ k : Fin (m + 1), D k 0 = lam * (Pi.single 0 (1 : ℝ) : Fin (m + 1) → ℝ) k :=
      fun k ↦ by
        have hk := congrFun hDe0 k
        rwa [Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_mul, mul_one, Matrix.col_apply,
          Pi.smul_apply, smul_eq_mul] at hk
    ext i j; refine Fin.cases ?_ (fun k ↦ ?_) i <;> refine Fin.cases ?_ (fun l ↦ ?_) j
    · simpa [diagBlockSym] using hcol0 0
    · rw [show D 0 l.succ = D l.succ 0 by
        simpa [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hD_symm l.succ) 0,
        hcol0]; simp [diagBlockSym]
    · rw [hcol0]; simp [diagBlockSym]
    · rfl
  have hB_pos : ((B : Mat m) - lam • 1).PosDef := by
    set S : Mat m := (B : Mat m) - lam • 1
    have hS_herm : S.IsHermitian :=
      (selfAdjoint.isHermitian_coe B).sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all lam))
    have hge : ∀ x : Fin m → ℝ, 0 ≤ dotProduct x (S *ᵥ x) := fun x ↦ by
      set zx : Fin (m + 1) → ℝ := Fin.cons 0 x
      have hq : dotProduct x (S *ᵥ x) =
          dotProduct (Q *ᵥ zx) (M *ᵥ (Q *ᵥ zx)) - lam * dotProduct (Q *ᵥ zx) (Q *ᵥ zx) := by
        rw [show dotProduct (Q *ᵥ zx) (M *ᵥ (Q *ᵥ zx)) = dotProduct zx (D *ᵥ zx) by
              rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
                dotProduct_comm, hQt, show D = Q * M * Q from rfl, ← Matrix.mulVec_mulVec,
                ← Matrix.mulVec_mulVec],
          show dotProduct (Q *ᵥ zx) (Q *ᵥ zx) = dotProduct zx zx by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQt, Matrix.mulVec_mulVec,
                hQ2, Matrix.one_mulVec],
          hD_eq, show S = (B : Mat m) - lam • 1 from rfl, Matrix.sub_mulVec, dotProduct_sub,
          Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec, smul_eq_mul]
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, diagBlockSym, Matrix.of_apply,
          Fin.cases_zero, Fin.cases_succ, zx, Fin.cons_zero, Fin.cons_succ, zero_mul,
          Finset.sum_const_zero, add_zero, zero_add]
      rw [hq]; linarith [wishartMinEigenvalue_mul_dotProduct_le A (Q *ᵥ zx)]
    rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨hS_herm, fun w hw ↦ ?_⟩
    refine lt_of_le_of_ne (by simpa [star_trivial] using hge w) fun hzero ↦ ?_
    have hSw : S *ᵥ w = 0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨hS_herm, by simpa [star_trivial] using hge⟩).dotProduct_mulVec_zero_iff.mp hzero.symm
    set z : Fin (m + 1) → ℝ := Fin.cons 0 w
    have hQz_eig : M *ᵥ (Q *ᵥ z) = lam • (Q *ᵥ z) := by
      have hDz : D *ᵥ z = lam • z := by
        rw [hD_eq, diagBlockSym_mulVec_cons_zero]; ext i
        refine Fin.cases (by simp [z]) (fun j ↦ ?_) i
        have h0 := congrFun hSw j
        simp only [S, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
        simpa [z] using sub_eq_zero.mp h0
      have h := congrArg (Q *ᵥ ·) hDz
      rwa [show D = Q * M * Q from rfl, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, hQ2, Matrix.one_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul] at h
    set v := u 0 • (Q *ᵥ z) - (Q *ᵥ z) 0 • u
    have hv_zero : v = 0 := heig_zero_first lam v (by
      rw [show v = u 0 • (Q *ᵥ z) - (Q *ᵥ z) 0 • u from rfl, Matrix.mulVec_sub, Matrix.mulVec_smul,
        Matrix.mulVec_smul, hQz_eig, hu_eig, smul_sub, smul_comm (u 0), smul_comm ((Q *ᵥ z) 0)])
      (by simp [v, mul_comm])
    have hdot_u : dotProduct u (Q *ᵥ z) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQt, ← hu_eq,
        householderRefl_mulVec_unit, neg_dotProduct, single_dotProduct, one_mul,
        show z 0 = 0 from rfl, neg_zero]
    have hQz0 : (Q *ᵥ z) 0 = 0 := by
      simpa only [v, dotProduct_sub, dotProduct_smul, smul_eq_mul, hdot_u, mul_zero, zero_sub,
        hu_unit, mul_one, dotProduct_zero, neg_eq_zero] using congrArg (dotProduct u) hv_zero
    have hz_zero : z = 0 := by
      have hQz0' : Q *ᵥ z = 0 := (smul_eq_zero.mp
        (by simpa [v, hQz0] using hv_zero : u 0 • (Q *ᵥ z) = 0)).resolve_left hu0.ne'
      have h := congrArg (Q *ᵥ ·) hQz0'
      rwa [Matrix.mulVec_mulVec, hQ2, Matrix.one_mulVec, Matrix.mulVec_zero] at h
    exact hw (funext fun j ↦ congrFun hz_zero j.succ)
  refine ⟨(lam, y, B), ⟨hlam, hB_pos⟩, Subtype.ext ?_⟩
  rw [coe_householderChart, ← hD_eq]; change Q * (Q * M * Q) * Q = M
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ2, Matrix.one_mul, Matrix.mul_assoc, hQ2,
    Matrix.mul_one]

private lemma symmetricLebesgue_posDef_diff_householderImage_eq_zero (m : ℕ) :
    symmetricLebesgue (m + 1)
      ({A : Sym (m + 1) | (A : Mat (m + 1)).PosDef} \
        householderChart '' householderDomain m) = 0 := by
  refine measure_mono_null (t := (symmetricCoordinates (m + 1)) ⁻¹'
      {x : upperTriangle (m + 1) → ℝ | MvPolynomial.eval x (krylovDetPoly m) = 0})
    (fun A ⟨hA, hnot⟩ ↦ by
      by_contra hne; exact hnot (posDef_mem_householderImage_of_krylov_ne_zero hA hne)) ?_
  rw [(measurePreserving_symmetricCoordinates (m + 1)).measure_preimage
    (MvPolynomial.measurableSet_setOfPred_eval_eq_zero (krylovDetPoly m)).nullMeasurableSet]
  exact MvPolynomial.volume_setOfPred_eval_eq_zero (krylovDetPoly m) (krylovDetPoly_ne_zero m)

open scoped Matrix.Norms.Elementwise in
private lemma hasFDerivAt_matMul {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f g : E → Mat (m + 1)} {f' g' : E →L[ℝ] Mat (m + 1)} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun z ↦ f z * g z) (LinearMap.toContinuousLinearMap
      ({ toFun := fun v ↦ f' v * g x + f x * g' v
         map_add' := fun _ _ ↦ by simp [Matrix.add_mul, Matrix.mul_add]; abel
         map_smul' := fun _ _ ↦ by simp [map_smul, smul_add] } : E →ₗ[ℝ] Mat (m + 1))) x := by
  let B : Mat (m + 1) →L[ℝ] Mat (m + 1) →L[ℝ] Mat (m + 1) := LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ LinearMap.toContinuousLinearMap
        { toFun := fun C ↦ A * C, map_add' := Matrix.mul_add A
          map_smul' := fun c C ↦ Matrix.mul_smul A c C }
      map_add' := fun A₁ A₂ ↦ ContinuousLinearMap.ext fun C ↦ Matrix.add_mul A₁ A₂ C
      map_smul' := fun c A ↦ ContinuousLinearMap.ext fun C ↦ Matrix.smul_mul c A C }
  exact ((B.hasFDerivAt.comp x hf).clm_apply hg).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by
      change f x * g' v + f' v * g x = f' v * g x + f x * g' v; exact add_comm _ _)

private lemma hasFDerivAt_householderRefl {m : ℕ} (y : Fin m → ℝ) :
    ∃ dQ : (Fin m → ℝ) →L[ℝ] Mat (m + 1), HasFDerivAt (householderRefl (m := m)) dQ y ∧
      (∀ h : Fin m → ℝ, (dQ h)ᵀ = dQ h) ∧
      (∀ h : Fin m → ℝ, householderRefl y * dQ h + dQ h * householderRefl y = 0) ∧
      (∀ (h : Fin m → ℝ) (k : Fin m), (householderRefl y * dQ h) k.succ 0 =
        let r := Real.sqrt (1 + ∑ j : Fin m, y j ^ 2);
        -(r⁻¹ * (h k - y k * dotProduct y h / (r * (r + 1))))) := by
  set s := ∑ j : Fin m, y j ^ 2; set r := Real.sqrt (1 + s)
  have h1s : 0 < 1 + s := one_add_sum_sq_pos y; have hr : 0 < r := Real.sqrt_pos.mpr h1s
  have hr1 : 0 < r + 1 := by linarith
  have hr2 : r ^ 2 = 1 + s := Real.sq_sqrt h1s.le
  have h1r_ne : 1 + r⁻¹ ≠ 0 := by positivity
  let dg : (Fin m → ℝ) →L[ℝ] ℝ := ∑ j : Fin m, (2 * y j) • ContinuousLinearMap.proj (R := ℝ) j
  have hdg_apply : ∀ h, dg h = 2 * dotProduct y h := fun h ↦ by
    simp only [dg, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hg : HasFDerivAt (fun z : Fin m → ℝ ↦ 1 + ∑ j : Fin m, z j ^ 2) dg y := by
    have hsum : HasFDerivAt (fun z : Fin m → ℝ ↦ ∑ j : Fin m, z j ^ 2) dg y := by
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin m)), HasFDerivAt (fun z : Fin m → ℝ ↦ z j ^ 2)
          ((2 * y j) • ContinuousLinearMap.proj (R := ℝ) j) y := fun j _ ↦ by
        have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * y j) (y j) := by
          simpa using hasDerivAt_pow 2 (y j)
        exact hsq.comp_hasFDerivAt y (hasFDerivAt_apply (𝕜 := ℝ) j y)
      convert HasFDerivAt.sum hterm using 1; ext z; simp
    convert (hasFDerivAt_const (1 : ℝ) y).add hsum using 1; simp [dg]
  let dr : (Fin m → ℝ) →L[ℝ] ℝ := (1 / (2 * r)) • dg
  have hdr_apply : ∀ h, dr h = dotProduct y h / r := fun h ↦ by
    simp only [dr, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hdg_apply]; field_simp [hr.ne']
  have hrinv : HasFDerivAt (fun z : Fin m → ℝ ↦ (Real.sqrt (1 + ∑ j : Fin m, z j ^ 2))⁻¹)
      ((-(r ^ 2)⁻¹) • dr) y := (hasDerivAt_inv hr.ne').comp_hasFDerivAt y (hg.sqrt h1s.ne')
  let dc : (Fin m → ℝ) →L[ℝ] ℝ := (-(1 + r⁻¹) ^ 2)⁻¹ • ((-(r ^ 2)⁻¹) • dr)
  have hc_deriv : HasFDerivAt (fun z : Fin m → ℝ ↦
      (1 + (Real.sqrt (1 + ∑ j : Fin m, z j ^ 2))⁻¹)⁻¹) dc y :=
    ((hasDerivAt_inv h1r_ne).comp_hasFDerivAt y
      ((hasFDerivAt_const (1 : ℝ) y).add hrinv)).congr_fderiv
      (ContinuousLinearMap.ext fun h ↦ by simp [dc])
  let du_entry : Fin (m + 1) → (Fin m → ℝ) →L[ℝ] ℝ := fun i ↦ Fin.cases ((-(r ^ 2)⁻¹) • dr)
    (fun k ↦ r⁻¹ • ContinuousLinearMap.proj (R := ℝ) k + (y k * -(r ^ 2)⁻¹) • dr) i
  have hdu_entry : ∀ i : Fin (m + 1),
      HasFDerivAt (fun z : Fin m → ℝ ↦ householderUnit z i) (du_entry i) y := fun i ↦
    Fin.cases (by simpa [householderUnit, du_entry] using hrinv) (fun k ↦ by
      refine (((hasFDerivAt_apply (𝕜 := ℝ) k y).mul hrinv).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ by
          simp [householderUnit, div_eq_mul_inv])).congr_fderiv
        (ContinuousLinearMap.ext fun h ↦ by
          simp only [du_entry, Fin.cases_succ, add_apply, FunLike.coe_smul, Pi.smul_apply,
            ContinuousLinearMap.proj_apply, smul_eq_mul, r, s]; ring)) i
  let v : Fin (m + 1) → ℝ := Pi.single 0 (1 : ℝ) + householderUnit y; let c : ℝ := (1 + r⁻¹)⁻¹
  let dQ_entry : Fin (m + 1) → Fin (m + 1) → (Fin m → ℝ) →L[ℝ] ℝ := fun i j ↦
    -((v i * v j) • dc + c • (v i • du_entry j + v j • du_entry i))
  let dQ : (Fin m → ℝ) →L[ℝ] Mat (m + 1) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦ dQ_entry i j
  have hdQ : HasFDerivAt (householderRefl (m := m)) dQ y := by
    refine hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦ ?_
    have hv_e : ∀ a : Fin (m + 1), HasFDerivAt (fun z : Fin m → ℝ ↦
        (Pi.single 0 (1 : ℝ) : Fin (m + 1) → ℝ) a + householderUnit z a) (du_entry a) y := fun a ↦
      ((hasFDerivAt_const ((Pi.single 0 (1 : ℝ) : Fin (m + 1) → ℝ) a) y).add
        (hdu_entry a)).congr_fderiv (by simp)
    exact (((hasFDerivAt_const ((1 : Mat (m + 1)) i j) y).sub
      (hc_deriv.mul ((hv_e i).mul (hv_e j)))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by
        simp [householderRefl, Matrix.vecMulVec_apply])).congr_fderiv
      (ContinuousLinearMap.ext fun h ↦ by simp [dQ_entry, c, v]; ring)
  have hdQ_symm : ∀ h : Fin m → ℝ, (dQ h)ᵀ = dQ h := fun h ↦ Matrix.ext fun i j ↦ by
    change dQ_entry j i h = dQ_entry i j h
    simp only [dQ_entry, neg_apply, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
  have hdQ_skew : ∀ h : Fin m → ℝ, householderRefl y * dQ h + dQ h * householderRefl y = 0 := by
    open scoped Matrix.Norms.Elementwise in
    intro h
    have hconst : HasFDerivAt (fun z : Fin m → ℝ ↦ householderRefl z * householderRefl z)
        (0 : (Fin m → ℝ) →L[ℝ] Mat (m + 1)) y := by
      rw [show (fun z : Fin m → ℝ ↦ householderRefl z * householderRefl z) = fun _ ↦ 1 from
        funext householderRefl_mul_self]; exact hasFDerivAt_const _ _
    have hu := congrArg (fun L ↦ L h) ((hasFDerivAt_matMul hdQ hdQ).unique hconst)
    change dQ h * householderRefl y + householderRefl y * dQ h = 0 at hu
    rwa [add_comm (dQ h * householderRefl y)] at hu
  refine ⟨dQ, hdQ, hdQ_symm, hdQ_skew, fun h k ↦ ?_⟩
  have hdu_col : ∀ i : Fin (m + 1), dQ h i 0 = -(du_entry i h) := fun i ↦ by
    change -((v i * v 0) * dc h + c * (v i * du_entry 0 h + v 0 * du_entry i h)) = _
    have hv0 : v 0 = 1 + r⁻¹ := by simp [v, householderUnit, r, s]
    have hdc : dc h = -(c ^ 2) * du_entry 0 h := by
      simp only [dc, c, du_entry, Fin.cases_zero, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      field_simp [h1r_ne]
    rw [hv0, hdc]; simp only [c]; field_simp [h1r_ne]; ring
  set du : Fin (m + 1) → ℝ := fun i ↦ du_entry i h
  have hdu0 : du 0 = -(dotProduct y h / r ^ 3) := by
    simp only [du, du_entry, Fin.cases_zero, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      hdr_apply]; field_simp [hr.ne']
  have hdus : ∀ l : Fin m, du l.succ = h l / r - y l * dotProduct y h / r ^ 3 := fun l ↦ by
    simp only [du, du_entry, Fin.cases_succ, add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, hdr_apply]; field_simp [hr.ne']; ring
  have hudot : dotProduct (householderUnit y) du = 0 := by
    simp only [dotProduct, Fin.sum_univ_succ, householderUnit, Fin.cons_zero, Fin.cons_succ]
    change r⁻¹ * du 0 + ∑ l : Fin m, y l / r * du l.succ = 0; rw [hdu0]; simp_rw [hdus]
    have hsum : ∑ l : Fin m, y l / r * (h l / r - y l * dotProduct y h / r ^ 3) =
        dotProduct y h / r ^ 2 - s * dotProduct y h / r ^ 4 := by
      simp_rw [show ∀ l : Fin m, y l / r * (h l / r - y l * dotProduct y h / r ^ 3) =
          (y l * h l) * (r ^ 2)⁻¹ - (y l ^ 2) * (dotProduct y h / r ^ 4) from
          fun _ ↦ by field_simp [hr.ne'], Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [show ∑ l : Fin m, y l * h l = dotProduct y h from rfl,
        show ∑ l : Fin m, y l ^ 2 = s from rfl]; ring
    rw [hsum, show s = r ^ 2 - 1 by linarith]; field_simp [hr.ne']; ring
  have hvdot : dotProduct v du = -(dotProduct y h / r ^ 3) := by
    rw [show v = Pi.single 0 (1 : ℝ) + householderUnit y from rfl, add_dotProduct,
      single_dotProduct, one_mul, hudot, add_zero, hdu0]
  have hmul : (householderRefl y * dQ h) k.succ 0 = -(householderRefl y *ᵥ du) k.succ := by
    rw [Matrix.mul_apply, Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hdu_col i]; ring
  rw [hmul, householderRefl_mulVec]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [show (1 + r⁻¹)⁻¹ * dotProduct (Pi.single 0 (1 : ℝ) + householderUnit y) du =
      (r / (r + 1)) * -(dotProduct y h / r ^ 3) by
    change (1 + r⁻¹)⁻¹ * dotProduct v du = _; rw [hvdot]; field_simp [hr.ne', hr1.ne'],
    show (Pi.single 0 (1 : ℝ) + householderUnit y : Fin (m + 1) → ℝ) k.succ = y k / r by
      simp [householderUnit, r, s], hdus k]; field_simp [hr.ne', hr1.ne']; ring

private lemma det_stereographicMatrix {m : ℕ} (y : Fin m → ℝ) :
    |(Matrix.of fun k l : Fin m ↦ -(Real.sqrt (1 + ∑ j : Fin m, y j ^ 2))⁻¹ *
        ((if k = l then (1 : ℝ) else 0) - y k * y l / (Real.sqrt (1 + ∑ j : Fin m, y j ^ 2) *
          (Real.sqrt (1 + ∑ j : Fin m, y j ^ 2) + 1)))).det| =
      (1 + ∑ j : Fin m, y j ^ 2) ^ (-(m + 1 : ℝ) / 2) := by
  set s := ∑ j : Fin m, y j ^ 2; set r := Real.sqrt (1 + s)
  have h1s : 0 < 1 + s := one_add_sum_sq_pos y; have hr : 0 < r := Real.sqrt_pos.mpr h1s
  have hr1 : 0 < r + 1 := by linarith
  have hr2 : r ^ 2 = 1 + s := Real.sq_sqrt h1s.le
  let A : Matrix (Fin m) (Fin 1) ℝ := Matrix.of fun k _ ↦ -(y k / (r * (r + 1)))
  let B : Matrix (Fin 1) (Fin m) ℝ := Matrix.of fun _ l ↦ y l
  have hmat : (Matrix.of fun k l : Fin m ↦
      -r⁻¹ * ((if k = l then (1 : ℝ) else 0) - y k * y l / (r * (r + 1)))) =
      (-r⁻¹) • (1 + A * B) := by
    ext k l; simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      A, B, smul_eq_mul]; ring
  have hdet1 : (1 + A * B).det = r⁻¹ := by
    rw [Matrix.det_one_add_mul_comm, Matrix.det_fin_one]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, A, B, Matrix.of_apply]
    rw [show ∑ j : Fin m, y j * -(y j / (r * (r + 1))) = -(s / (r * (r + 1))) by
      simp_rw [show ∀ j : Fin m, y j * -(y j / (r * (r + 1))) =
        y j ^ 2 * (-(1 / (r * (r + 1)))) from fun _ ↦ by ring, ← Finset.sum_mul]; ring]
    field_simp [hr.ne', hr1.ne']; linarith
  rw [hmat, Matrix.det_smul, Fintype.card_fin, hdet1, abs_mul, abs_pow, abs_neg,
    abs_of_pos (inv_pos.mpr hr), ← pow_succ, inv_pow,
    show r = (1 + s) ^ ((1 : ℝ) / 2) from Real.sqrt_eq_rpow (1 + s),
    ← Real.rpow_natCast, ← Real.rpow_mul h1s.le, ← Real.rpow_neg h1s.le]
  congr 1; push_cast; ring

private lemma hasFDerivAt_householderChart_det {m : ℕ} (p : ℝ × (Fin m → ℝ) × Sym m)
    (hp : p ∈ householderDomain m) :
    ∃ D : Sym (m + 1) →L[ℝ] Sym (m + 1),
      HasFDerivAt (householderChart ∘ (symmSplitEquiv m).symm) D (symmSplitEquiv m p) ∧
      |D.det| = ((p.2.2 : Mat m) - p.1 • 1).det *
        (1 + ∑ j : Fin m, p.2.1 j ^ 2) ^ (-(m + 1 : ℝ) / 2) := by
  rcases p with ⟨lam, y, B⟩
  obtain ⟨dQ, hdQ, hdQ_symm, hdQ_skew, hdQ_col⟩ := hasFDerivAt_householderRefl y
  set Q := householderRefl y; have hQ2 : Q * Q = 1 := householderRefl_mul_self y
  have hQt : Qᵀ = Q := householderRefl_transpose y; set M : Mat (m + 1) := (diagBlockSym lam B).val
  have hM_symm : Mᵀ = M := selfAdjoint.transpose_coe (diagBlockSym lam B)
  let comm : (Fin m → ℝ) →ₗ[ℝ] Sym (m + 1) :=
    { toFun := fun h ↦ ⟨Q * dQ h * M - M * (Q * dQ h), by
        change (Q * dQ h * M - M * (Q * dQ h))ᴴ = _
        rw [Matrix.conjTranspose_eq_transpose_of_trivial]
        simp only [Matrix.transpose_sub, Matrix.transpose_mul, hM_symm, hdQ_symm h, hQt]
        rw [eq_neg_of_add_eq_zero_right (hdQ_skew h), Matrix.mul_neg, Matrix.neg_mul,
          sub_neg_eq_add, neg_add_eq_sub, Matrix.mul_assoc]⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by simp [map_add, Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun _ _ ↦ Subtype.ext <| by simp [map_smul, smul_sub] }
  let diagLin : (ℝ × (Fin m → ℝ) × Sym m) →ₗ[ℝ] Sym (m + 1) :=
    { toFun := fun q ↦ diagBlockSym q.1 q.2.2
      map_add' := fun _ _ ↦ Subtype.ext <| Matrix.ext fun i j ↦ by
        refine Fin.cases ?_ (fun _ ↦ ?_) i <;> refine Fin.cases ?_ (fun _ ↦ ?_) j <;>
          simp [diagBlockSym]
      map_smul' := fun _ _ ↦ Subtype.ext <| Matrix.ext fun i j ↦ by
        refine Fin.cases ?_ (fun _ ↦ ?_) i <;> refine Fin.cases ?_ (fun _ ↦ ?_) j <;>
          simp [diagBlockSym] }
  let Tlin : (ℝ × (Fin m → ℝ) × Sym m) →ₗ[ℝ] Sym (m + 1) :=
    diagLin + comm.comp ((LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _))
  let D : Sym (m + 1) →L[ℝ] Sym (m + 1) := ((Matrix.symmetricCongruenceLinearMap Q).comp
    (Tlin.comp (symmSplitEquiv m).symm.toLinearMap)).toContinuousLinearMap
  have hD_fderiv : HasFDerivAt (householderChart ∘ (symmSplitEquiv m).symm) D
      (symmSplitEquiv m (lam, y, B)) := by
    suffices hphi : HasFDerivAt (householderChart (m := m))
        ((Matrix.symmetricCongruenceLinearMap Q).comp Tlin).toContinuousLinearMap (lam, y, B) by
      exact (hphi.comp (symmSplitEquiv m (lam, y, B))
        (symmSplitEquiv m).symm.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
    open scoped Matrix.Norms.Elementwise in
    have hQMQ : HasFDerivAt (fun q : ℝ × (Fin m → ℝ) × Sym m ↦
        householderRefl q.2.1 * (diagBlockSym q.1 q.2.2).val * householderRefl q.2.1)
        ((Sym (m + 1)).subtypeL.comp
          ((Matrix.symmetricCongruenceLinearMap Q).comp Tlin).toContinuousLinearMap)
        (lam, y, B) := by
      let projY : (ℝ × (Fin m → ℝ) × Sym m) →L[ℝ] (Fin m → ℝ) :=
        (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
      have hQp := hdQ.comp (lam, y, B) projY.hasFDerivAt
      refine (hasFDerivAt_matMul (hasFDerivAt_matMul hQp
        ((Sym (m + 1)).subtypeL.comp diagLin.toContinuousLinearMap).hasFDerivAt) hQp).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ?_)
      have hskew : dQ v.2.1 * Q = -(Q * dQ v.2.1) := eq_neg_of_add_eq_zero_right (hdQ_skew v.2.1)
      have hterm : Q * (Q * dQ v.2.1 * M - M * (Q * dQ v.2.1)) * Q =
          dQ v.2.1 * M * Q + Q * M * dQ v.2.1 := by
        have h1 : Q * (Q * dQ v.2.1 * M) * Q = dQ v.2.1 * M * Q := by
          rw [← Matrix.mul_assoc Q (Q * dQ v.2.1), ← Matrix.mul_assoc Q Q, hQ2, Matrix.one_mul]
        have h2 : Q * (M * (Q * dQ v.2.1)) * Q = -(Q * M * dQ v.2.1) := by
          calc Q * (M * (Q * dQ v.2.1)) * Q = Q * M * (Q * (dQ v.2.1 * Q)) := by
                simp only [Matrix.mul_assoc]
            _ = -(Q * M * (Q * Q * dQ v.2.1)) := by
                rw [hskew]; simp only [Matrix.mul_neg, Matrix.mul_assoc]
            _ = -(Q * M * dQ v.2.1) := by rw [hQ2, Matrix.one_mul]
        rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2, sub_neg_eq_add]
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        ContinuousLinearMap.comp_apply, Function.comp_apply, projY, diagLin, Tlin, comm,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Submodule.subtypeL_apply,
        LinearMap.comp_apply, LinearMap.add_apply, LinearMap.coe_fst, LinearMap.coe_snd,
        Matrix.coe_symmetricCongruenceLinearMap_apply, Submodule.coe_add]
      change (dQ v.2.1 * M + Q * (diagBlockSym v.1 v.2.2).val) * Q + Q * M * dQ v.2.1 =
        Q * ((diagBlockSym v.1 v.2.2).val + (Q * dQ v.2.1 * M - M * (Q * dQ v.2.1))) * Qᵀ
      rw [hQt, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, hterm]; abel
    let projS : Mat (m + 1) →L[ℝ] Sym (m + 1) := selfAdjointPartL ℝ (Mat (m + 1))
    have hprojS : ∀ X : Sym (m + 1), projS (X : Mat (m + 1)) = X := fun X ↦
      Subtype.ext (IsSelfAdjoint.coe_selfAdjointPart_apply ℝ X.property)
    have hback := projS.hasFDerivAt.comp (lam, y, B) hQMQ
    rw [show (⇑projS ∘ fun q : ℝ × (Fin m → ℝ) × Sym m ↦ householderRefl q.2.1 *
        (diagBlockSym q.1 q.2.2).val * householderRefl q.2.1) = householderChart from funext fun q ↦
      by simp only [Function.comp_apply, ← coe_householderChart q, hprojS]] at hback
    exact hback.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ hprojS _)
  refine ⟨D, hD_fderiv, ?_⟩
  have hD_lin : D.toLinearMap = (Matrix.symmetricCongruenceLinearMap Q).comp
      ((symmSplitEquiv m).toLinearMap.comp (((symmSplitEquiv m).symm.toLinearMap.comp Tlin).comp
        (symmSplitEquiv m).symm.toLinearMap)) := by ext A; simp [D]
  have hconj : LinearMap.det ((symmSplitEquiv m).toLinearMap.comp
      (((symmSplitEquiv m).symm.toLinearMap.comp Tlin).comp
        (symmSplitEquiv m).symm.toLinearMap)) =
      LinearMap.det ((symmSplitEquiv m).symm.toLinearMap.comp Tlin) :=
    LinearMap.det_conj _ (symmSplitEquiv m).toLinearEquiv
  rw [ContinuousLinearMap.det, hD_lin, LinearMap.det_comp, Matrix.det_symmetricCongruenceLinearMap,
    hconj, abs_mul, abs_pow, det_householderRefl, one_pow, one_mul]
  let F : Module.End ℝ (ℝ × (Fin m → ℝ) × Sym m) := (symmSplitEquiv m).symm.toLinearMap.comp Tlin
  set r := Real.sqrt (1 + ∑ j : Fin m, y j ^ 2); let Smat : Mat m := (B : Mat m) - lam • 1
  let Lmat : Mat m := Matrix.of fun k l ↦
    -r⁻¹ * ((if k = l then (1 : ℝ) else 0) - y k * y l / (r * (r + 1)))
  have hF1 : ∀ v, (F v).1 = v.1 := fun ⟨dlam, h, dB⟩ ↦ by
    have hcomm00 : (comm h : Mat (m + 1)) 0 0 = 0 := by
      simp only [comm, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sub_apply, Matrix.mul_apply,
        Fin.sum_univ_succ, M, diagBlockSym, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
        mul_zero, zero_mul, Finset.sum_const_zero, add_zero]; ring
    change (diagBlockSym dlam dB : Mat (m + 1)) 0 0 + (comm h : Mat (m + 1)) 0 0 = dlam
    rw [hcomm00, add_zero]; rfl
  have hF2 : ∀ v, (F v).2.1 = (-(Smat * Lmat)) *ᵥ v.2.1 := fun ⟨dlam, h, dB⟩ ↦ by
    ext l
    have hSskew : ∀ k : Fin m, (Q * dQ h) 0 k.succ = -((Q * dQ h) k.succ 0) := fun k ↦ by
      have h1 : (Q * dQ h)ᵀ = -(Q * dQ h) := by
        rw [Matrix.transpose_mul, hdQ_symm h, hQt]; exact eq_neg_of_add_eq_zero_right (hdQ_skew h)
      simpa [Matrix.transpose_apply] using congrFun (congrFun h1 k.succ) 0
    have hcol_eq : ∀ k : Fin m, (Q * dQ h) k.succ 0 = (Lmat *ᵥ h) k := fun k ↦ by
      rw [hdQ_col h k]
      have hsum1 : ∑ j : Fin m, r⁻¹ * (if k = j then (1 : ℝ) else 0) * h j = r⁻¹ * h k := by
        simp_rw [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
      have hsum2 : ∑ j : Fin m, r⁻¹ * (y k * y j / (r * (r + 1))) * h j =
          r⁻¹ * (y k * dotProduct y h / (r * (r + 1))) := by
        simp_rw [show ∀ j : Fin m, r⁻¹ * (y k * y j / (r * (r + 1))) * h j =
          (y j * h j) * (r⁻¹ * (y k / (r * (r + 1)))) from fun _ ↦ by ring, ← Finset.sum_mul]
        rw [show ∑ i : Fin m, y i * h i = dotProduct y h from rfl]; ring
      rw [show (Lmat *ᵥ h) k = -(∑ j : Fin m, r⁻¹ * (if k = j then (1 : ℝ) else 0) * h j -
            ∑ j : Fin m, r⁻¹ * (y k * y j / (r * (r + 1))) * h j) by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
          simp only [Matrix.mulVec, dotProduct, Lmat, Matrix.of_apply]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring, hsum1, hsum2]; ring
    have hcomm_calc : (comm h : Mat (m + 1)) 0 l.succ =
        ∑ k : Fin m, (Q * dQ h) 0 k.succ * (B : Mat m) k l - lam * (Q * dQ h) 0 l.succ := by
      simp only [comm, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sub_apply, Matrix.mul_apply,
        Fin.sum_univ_succ, M, diagBlockSym, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
        mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    have hsumB : ∑ k : Fin m, (Q * dQ h) 0 k.succ * (B : Mat m) k l =
        -(∑ k : Fin m, (B : Mat m) l k * (Lmat *ᵥ h) k) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hSskew k, hcol_eq k, selfAdjoint.coe_apply_comm B k l]; ring
    rw [show (F (dlam, h, dB)).2.1 l = (comm h : Mat (m + 1)) 0 l.succ by
          change (diagBlockSym dlam dB : Mat (m + 1)) 0 l.succ +
            (comm h : Mat (m + 1)) 0 l.succ = _; simp [diagBlockSym],
      hcomm_calc, hsumB, hSskew l, hcol_eq l, Matrix.neg_mulVec, Pi.neg_apply,
      ← Matrix.mulVec_mulVec, show Smat *ᵥ (Lmat *ᵥ h) =
        (B : Mat m) *ᵥ (Lmat *ᵥ h) - lam • (Lmat *ᵥ h) by
        rw [show Smat = (B : Mat m) - lam • 1 from rfl, Matrix.sub_mulVec, Matrix.smul_mulVec,
          Matrix.one_mulVec]]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]; ring
  let W : (Fin m → ℝ) →ₗ[ℝ] Sym m :=
    { toFun := fun h ↦ ((symmSplitEquiv m).symm (comm h)).2.2
      map_add' := fun _ _ ↦ by simp [map_add]
      map_smul' := fun _ _ ↦ by simp [map_smul] }
  let A0 : Mat m := -(Smat * Lmat)
  have hA0_det : |A0.det| = Smat.det * (1 + ∑ j : Fin m, y j ^ 2) ^ (-(m + 1 : ℝ) / 2) := by
    rw [show A0 = (-1 : ℝ) • (Smat * Lmat) by simp [A0], Matrix.det_smul, Matrix.det_mul,
      abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hp.2.det_pos,
      det_stereographicMatrix]
  have hA0_ne : A0.det ≠ 0 := fun h0 ↦ by
    rw [h0, abs_zero] at hA0_det
    linarith [mul_pos hp.2.det_pos
      (Real.rpow_pos_of_pos (one_add_sum_sq_pos y) (-(m + 1 : ℝ) / 2))]
  let D0 : Module.End ℝ (ℝ × (Fin m → ℝ) × Sym m) :=
    LinearMap.prodMap LinearMap.id (LinearMap.prodMap A0.mulVecLin LinearMap.id)
  let U : Module.End ℝ (ℝ × (Fin m → ℝ) × Sym m) :=
    { toFun := fun v ↦ (v.1, v.2.1, v.2.2 + W (A0⁻¹ *ᵥ v.2.1))
      map_add' := fun _ _ ↦ Prod.ext rfl (Prod.ext rfl (by simp [Matrix.mulVec_add]; abel))
      map_smul' := fun _ _ ↦ Prod.ext rfl (Prod.ext rfl (by simp [Matrix.mulVec_smul])) }
  have hF_eq : F = U.comp D0 := LinearMap.ext fun ⟨dlam, h, dB⟩ ↦ by
    refine Prod.ext (hF1 (dlam, h, dB)) (Prod.ext (hF2 (dlam, h, dB)) ?_)
    have hinv : A0⁻¹ *ᵥ (A0 *ᵥ h) = h := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA0_ne),
        Matrix.one_mulVec]
    simpa [U, D0, hinv] using (Subtype.ext (Matrix.ext fun _ _ ↦ rfl) :
      (F (dlam, h, dB)).2.2 = dB + W h)
  have hU_det : LinearMap.det U = 1 := by
    let E1 := ℝ × (Fin m → ℝ)
    let eProd : (ℝ × (Fin m → ℝ) × Sym m) ≃ₗ[ℝ] (E1 × Sym m) :=
      { toFun := fun v ↦ ((v.1, v.2.1), v.2.2), invFun := fun v ↦ (v.1.1, v.1.2, v.2)
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    let b := (Module.Free.chooseBasis ℝ E1).prod (Module.Free.chooseBasis ℝ (Sym m))
    rw [← LinearMap.det_conj U eProd, ← LinearMap.det_toMatrix b]
    set M_U := LinearMap.toMatrix b b (eProd.toLinearMap.comp (U.comp eProd.symm.toLinearMap))
    have hblock : M_U = Matrix.fromBlocks (1 : Matrix _ _ ℝ) 0
        (Matrix.of fun i2 j1 ↦ M_U (Sum.inr i2) (Sum.inl j1)) (1 : Matrix _ _ ℝ) := by
      ext i j; rcases i with i1 | i2 <;> rcases j with j1 | j2
      · simp [M_U, LinearMap.toMatrix_apply, b, eProd, U, Finsupp.single_apply, Matrix.one_apply]
      · simp only [M_U, LinearMap.toMatrix_apply, b, Module.Basis.prod_apply,
          Module.Basis.prod_repr_inl, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eProd, U,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        change ((Module.Free.chooseBasis ℝ E1).repr 0) i1 = 0; simp
      · simp [Matrix.fromBlocks_apply₂₁]
      · simp [M_U, LinearMap.toMatrix_apply, b, eProd, U, Finsupp.single_apply, Matrix.one_apply]
    rw [hblock, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  change |LinearMap.det F| = _
  rw [hF_eq, LinearMap.det_comp, hU_det, one_mul, LinearMap.det_prodMap, LinearMap.det_id,
    one_mul, LinearMap.det_prodMap, LinearMap.det_id, mul_one, Matrix.det_mulVecLin]
  exact hA0_det

private lemma lintegral_householder_pullback_two {m : ℕ} (n : ℝ) (hn1 : ((m + 2 : ℕ) : ℝ) - 1 < n)
    {g : ℝ → ℝ → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) :
    ∫⁻ W : Sym (m + 2), g (wishartMinEigenvalue W) (wishartSecondMinEigenvalue W)
        ∂(nonsingularWishartMeasure n 1) =
      ∫⁻ q in householderDomain (m + 1), ENNReal.ofReal (((q.2.2 : Mat (m + 1)) - q.1 • 1).det *
            (1 + ∑ j : Fin (m + 1), q.2.1 j ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) *
          (g q.1 (wishartMinEigenvalue q.2.2) * nonsingularWishartPDF n 1 (householderChart q))
        ∂(volume.prod (volume.prod (symmetricLebesgue (m + 1)))) := by
  classical
  set S := symmSplitEquiv (m + 1) '' householderDomain (m + 1)
  have hS_meas : MeasurableSet S :=
    (symmSplitEquiv (m + 1)).toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr
      (measurableSet_householderDomain (m + 1))
  set Ψ := householderChart (m := m + 1) ∘ (symmSplitEquiv (m + 1)).symm
  have hΨ_img : Ψ '' S = householderChart '' householderDomain (m + 1) := by
    ext A; simp only [Set.mem_image, Ψ, S, Function.comp_apply]
    exact ⟨fun ⟨_, ⟨q, hq, rfl⟩, hA⟩ ↦ ⟨q, hq, by simpa using hA⟩,
      fun ⟨q, hq, hA⟩ ↦ ⟨symmSplitEquiv (m + 1) q, ⟨q, hq, rfl⟩, by simpa using hA⟩⟩
  have hΨ_inj : Set.InjOn Ψ S := by
    rintro _ ⟨q1, hq1, rfl⟩ _ ⟨q2, hq2, rfl⟩ heq
    simp only [Ψ, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] at heq
    rw [injOn_householderChart (m + 1) hq1 hq2 heq]
  have hlhs : ∫⁻ W : Sym (m + 2), g (wishartMinEigenvalue W) (wishartSecondMinEigenvalue W)
        ∂(nonsingularWishartMeasure n 1) =
      ∫⁻ W in Ψ '' S, g (wishartMinEigenvalue W) (wishartSecondMinEigenvalue W) *
          nonsingularWishartPDF n 1 W ∂symmetricLebesgue (m + 2) := by
    rw [nonsingularWishartMeasure_of_posDef Matrix.PosDef.one hn1]
    have hwd := lintegral_withDensity_eq_lintegral_mul (symmetricLebesgue (m + 2))
      (measurable_nonsingularWishartPDF n 1) (hg.comp
        ((measurable_wishartMinEigenvalue (m + 2)).prodMk
          (measurable_wishartSecondMinEigenvalue (m + 2))))
    simp only [Function.comp_apply, Function.uncurry_apply_pair, Pi.mul_apply] at hwd
    have hwd' : (∫⁻ W : Sym (m + 2), g (wishartMinEigenvalue W) (wishartSecondMinEigenvalue W)
          ∂(symmetricLebesgue (m + 2)).withDensity (nonsingularWishartPDF n 1)) =
        ∫⁻ W : Sym (m + 2), g (wishartMinEigenvalue W) (wishartSecondMinEigenvalue W) *
            nonsingularWishartPDF n 1 W ∂symmetricLebesgue (m + 2) :=
      hwd.trans (lintegral_congr fun _ ↦ mul_comm _ _)
    have hae : (householderChart '' householderDomain (m + 1) : Set _) =ᵐ[symmetricLebesgue (m + 2)]
        {W : Sym (m + 2) | (W : Mat (m + 2)).PosDef} :=
      MeasureTheory.ae_eq_set.mpr ⟨measure_mono_null (fun W ⟨⟨q, hq, hqW⟩, hnot⟩ ↦
        hnot (hqW ▸ householderChart_posDef hq)) measure_empty,
        symmetricLebesgue_posDef_diff_householderImage_eq_zero (m + 1)⟩
    rw [hwd', ← lintegral_add_compl _ (measurableSet_posDefMatrix (m + 2)),
      setLIntegral_eq_zero (measurableSet_posDefMatrix (m + 2)).compl fun W hW ↦ by
        rw [nonsingularWishartPDF_of_not_posDef n 1 hW, mul_zero]; rfl, add_zero, hΨ_img]
    exact (setLIntegral_congr hae).symm
  choose f' hf' hdet' using fun (x : {x // x ∈ S}) ↦
    hasFDerivAt_householderChart_det ((symmSplitEquiv (m + 1)).symm x.val) (by
      rcases x.property with ⟨q, hq, hqx⟩; rwa [← hqx, ContinuousLinearEquiv.symm_apply_apply])
  let Dmap x := if hx : x ∈ S then f' ⟨x, hx⟩ else 0
  have hDmap : ∀ x ∈ S, HasFDerivWithinAt Ψ (Dmap x) S x := fun x hx ↦ by
    simp only [Dmap, dite_eq_left hx]
    have h := hf' ⟨x, hx⟩; rw [ContinuousLinearEquiv.apply_symm_apply] at h
    exact h.hasFDerivWithinAt
  have hme : MeasurableEmbedding (symmSplitEquiv (m + 1)) :=
    (symmSplitEquiv (m + 1)).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [hlhs, MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
      (μ := symmetricLebesgue (m + 2)) hS_meas hDmap hΨ_inj,
    ← (measurePreserving_symmSplitEquiv (m + 1)).map_eq,
    Measure.restrict_map hme.measurable hS_meas, hme.lintegral_map,
    show (symmSplitEquiv (m + 1)) ⁻¹' S = householderDomain (m + 1) by ext q; simp [S]]
  refine setLIntegral_congr_fun (measurableSet_householderDomain (m + 1)) fun q hq ↦ ?_
  have hqS : symmSplitEquiv (m + 1) q ∈ S := ⟨q, hq, rfl⟩
  have hd := hdet' ⟨symmSplitEquiv (m + 1) q, hqS⟩
  simp only [Dmap, dite_eq_left hqS, Ψ, Function.comp_apply,
    ContinuousLinearEquiv.symm_apply_apply] at hd ⊢
  rw [hd, wishartMinEigenvalue_householderChart hq, wishartSecondMinEigenvalue_householderChart hq]

private lemma householder_integrand_eq_two {m p : ℕ} (g : ℝ → ℝ → ℝ≥0∞)
    {q : ℝ × (Fin (m + 1) → ℝ) × Sym (m + 1)} (hq : q ∈ householderDomain (m + 1)) :
    let n : ℝ := ((m + 2 : ℕ) + p : ℝ)
    let C1 : ℝ := (2 : ℝ) ^ (n * ((m + 2 : ℕ) : ℝ) / 2) * multivariateGamma (m + 2) (n / 2)
    let C2 : ℝ := (2 : ℝ) ^ ((n + 1) * ((m + 1 : ℕ) : ℝ) / 2) *
      multivariateGamma (m + 1) ((n + 1) / 2)
    ENNReal.ofReal (((q.2.2 : Mat (m + 1)) - q.1 • 1).det *
        (1 + ∑ j : Fin (m + 1), q.2.1 j ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) *
      (g q.1 (wishartMinEigenvalue q.2.2) * nonsingularWishartPDF n 1 (householderChart q)) =
    ENNReal.ofReal (C2 / C1) * ENNReal.ofReal (q.1 ^ (((p : ℝ) - 1) / 2) * Real.exp (-q.1 / 2)) *
      (ENNReal.ofReal ((1 + ∑ j : Fin (m + 1), q.2.1 j ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) *
        ({B : Sym (m + 1) | ((B : Mat (m + 1)) - q.1 • 1).PosDef}.indicator
          (fun B ↦ g q.1 (wishartMinEigenvalue B) *
            ENNReal.ofReal (((B : Mat (m + 1)) - q.1 • 1).det / (B : Mat (m + 1)).det)) q.2.2 *
          nonsingularWishartPDF (n + 1) 1 q.2.2)) := by
  intro n C1 C2; rcases q with ⟨lam, y, B⟩; rcases hq with ⟨hlam, hBlam⟩
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p; have h1y := one_add_sum_sq_pos y
  have hC1 : 0 < C1 := mul_pos (Real.rpow_pos_of_pos two_pos _)
    (multivariateGamma_pos (by simp only [n]; push_cast; linarith))
  have hC2 : 0 < C2 := mul_pos (Real.rpow_pos_of_pos two_pos _)
    (multivariateGamma_pos (by simp only [n]; push_cast; linarith))
  have hBpos := posDef_of_sub_smul_posDef hlam hBlam
  have hdetW : (householderChart (lam, y, B) : Mat (m + 2)).det = lam * (B : Mat (m + 1)).det := by
    rw [coe_householderChart, Matrix.det_mul, Matrix.det_mul, det_diagBlockSym]
    have hq2 : (householderRefl y).det * (householderRefl y).det = 1 := by
      rw [← Matrix.det_mul, householderRefl_mul_self, Matrix.det_one]
    linear_combination (lam * (B : Mat (m + 1)).det) * hq2
  have htrW : (householderChart (lam, y, B) : Mat (m + 2)).trace =
      lam + (B : Mat (m + 1)).trace := by
    rw [coe_householderChart, Matrix.trace_mul_cycle, householderRefl_mul_self,
      Matrix.one_mul, trace_diagBlockSym]
  rw [Set.indicator_of_mem (show B ∈ {B : Sym (m + 1) | ((B : Mat (m + 1)) - lam • 1).PosDef}
    from hBlam)]
  simp only [nonsingularWishartPDF_of_posDef n 1 (householderChart_posDef ⟨hlam, hBlam⟩),
    nonsingularWishartPDF_of_posDef (n + 1) 1 hBpos, inv_one, Matrix.one_mul,
    Matrix.det_one, Real.one_rpow, mul_one, hdetW, htrW]
  rw [show (n - ((m + 2 : ℕ) : ℝ) - 1) / 2 = ((p : ℝ) - 1) / 2 by simp only [n]; push_cast; ring,
    show (n + 1 - ((m + 1 : ℕ) : ℝ) - 1) / 2 = ((p : ℝ) - 1) / 2 + 1 by
      simp only [n]; push_cast; ring,
    Real.mul_rpow hlam.le hBpos.det_pos.le, Real.rpow_add hBpos.det_pos, Real.rpow_one,
    show -(lam + (B : Mat (m + 1)).trace) / 2 = -lam / 2 + -(B : Mat (m + 1)).trace / 2 by ring,
    Real.exp_add]
  have hnn1 : 0 ≤ lam ^ (((p : ℝ) - 1) / 2) * Real.exp (-lam / 2) :=
    mul_nonneg (Real.rpow_nonneg hlam.le _) (Real.exp_nonneg _)
  have hnn2 : 0 ≤ (1 + ∑ j : Fin (m + 1), y j ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2) :=
    Real.rpow_nonneg h1y.le _
  rw [show ∀ a b c : ℝ≥0∞, a * (b * c) = b * (a * c) from fun _ _ _ ↦ by ring,
    show ∀ a b c d e f : ℝ≥0∞, a * b * (c * (d * e * f)) = d * (a * b * c * e * f) from
      fun _ _ _ _ _ _ ↦ by ring]; congr 1
  rw [← ENNReal.ofReal_mul (mul_nonneg hBlam.det_pos.le hnn2),
    ← ENNReal.ofReal_mul (div_nonneg hC2.le hC1.le),
    ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg hC2.le hC1.le) hnn1),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (div_nonneg hC2.le hC1.le) hnn1) hnn2),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hC2.le hC1.le) hnn1)
      hnn2) (div_nonneg hBlam.det_pos.le hBpos.det_pos.le))]
  congr 1
  have hC1' : (2 : ℝ) ^ (n * ((m + 2 : ℕ) : ℝ) / 2) * multivariateGamma (m + 2) (n / 2) = C1 := rfl
  have hC2' : (2 : ℝ) ^ ((n + 1) * ((m + 1 : ℕ) : ℝ) / 2) *
      multivariateGamma (m + 1) ((n + 1) / 2) = C2 := rfl
  rw [hC1', hC2']; field_simp [hC1.ne', hC2.ne', hBpos.det_pos.ne']

private lemma measurable_g_det_sub_div_det (m : ℕ) {g : ℝ → ℝ → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) :
    Measurable fun q : ℝ × Sym (m + 1) ↦
      {B : Sym (m + 1) | ((B : Mat (m + 1)) - q.1 • 1).PosDef}.indicator
        (fun B ↦ g q.1 (wishartMinEigenvalue B) *
          ENNReal.ofReal (((B : Mat (m + 1)) - q.1 • 1).det / (B : Mat (m + 1)).det)) q.2 := by
  have heq : (fun q : ℝ × Sym (m + 1) ↦
        {B : Sym (m + 1) | ((B : Mat (m + 1)) - q.1 • 1).PosDef}.indicator
          (fun B ↦ g q.1 (wishartMinEigenvalue B) *
            ENNReal.ofReal (((B : Mat (m + 1)) - q.1 • 1).det / (B : Mat (m + 1)).det)) q.2) =
      {p : ℝ × Sym (m + 1) | ((p.2 : Mat (m + 1)) - p.1 • 1).PosDef}.indicator
        (fun p ↦ g p.1 (wishartMinEigenvalue p.2) *
          ENNReal.ofReal (((p.2 : Mat (m + 1)) - p.1 • 1).det / (p.2 : Mat (m + 1)).det)) :=
    funext fun ⟨lam, B⟩ ↦ by by_cases h : ((B : Mat (m + 1)) - lam • 1).PosDef <;> simp [h]
  have hopen : IsOpen {p : ℝ × Sym (m + 1) | ((p.2 : Mat (m + 1)) - p.1 • 1).PosDef} :=
    (isOpen_posDefMatrix (m + 1)).preimage (continuous_snd.sub (continuous_fst.smul
      (continuous_const : Continuous fun _ ↦ (⟨1, Matrix.isHermitian_one⟩ : Sym (m + 1)))))
  rw [heq]
  have hdet1 : Measurable fun p : ℝ × Sym (m + 1) ↦ ((p.2 : Mat (m + 1)) - p.1 • 1).det :=
    (Continuous.matrix_det continuous_id).measurable.comp
      ((continuous_subtypeVal.comp continuous_snd).sub
        (continuous_fst.smul continuous_const)).measurable
  exact ((hg.comp (measurable_fst.prodMk ((measurable_wishartMinEigenvalue (m + 1)).comp
      measurable_snd))).mul ((hdet1.div ((Continuous.matrix_det continuous_id).measurable.comp
      (continuous_subtypeVal.comp continuous_snd).measurable)).ennreal_ofReal)).indicator
    hopen.measurableSet

private lemma lintegral_householder_tonelli {m : ℕ} (c : ℝ≥0∞) {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    {H : ℝ → Sym m → ℝ≥0∞} (hH : Measurable (Function.uncurry H)) :
    ∫⁻ q : ℝ × (Fin m → ℝ) × Sym m, c * (Set.Ioi (0 : ℝ)).indicator f q.1 *
        (ENNReal.ofReal ((1 + ∑ j : Fin m, q.2.1 j ^ 2) ^ (-((m : ℝ) + 1) / 2)) * H q.1 q.2.2)
        ∂(volume.prod (volume.prod (symmetricLebesgue m))) =
      (c * ∫⁻ y : Fin m → ℝ, ENNReal.ofReal ((1 + ∑ j : Fin m, y j ^ 2) ^ (-((m : ℝ) + 1) / 2))) *
        ∫⁻ lam in Set.Ioi (0 : ℝ), f lam * ∫⁻ B, H lam B ∂symmetricLebesgue m := by
  have hmy : Measurable fun y : Fin m → ℝ ↦
      ENNReal.ofReal ((1 + ∑ j : Fin m, y j ^ 2) ^ (-((m : ℝ) + 1) / 2)) :=
    (((Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).pow_const 2).const_add 1).pow_const
      _).ennreal_ofReal
  have hmt : Measurable fun q : ℝ × (Fin m → ℝ) × Sym m ↦ c * (Set.Ioi (0 : ℝ)).indicator f q.1 *
      (ENNReal.ofReal ((1 + ∑ j : Fin m, q.2.1 j ^ 2) ^ (-((m : ℝ) + 1) / 2)) * H q.1 q.2.2) :=
    (measurable_const.mul ((hf.indicator measurableSet_Ioi).comp measurable_fst)).mul
      ((hmy.comp (measurable_fst.comp measurable_snd)).mul
        (hH.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  rw [lintegral_prod _ hmt.aemeasurable]
  have hin : ∀ lam : ℝ, ∫⁻ p2 : (Fin m → ℝ) × Sym m, c * (Set.Ioi (0 : ℝ)).indicator f lam *
        (ENNReal.ofReal ((1 + ∑ j : Fin m, p2.1 j ^ 2) ^ (-((m : ℝ) + 1) / 2)) * H lam p2.2)
        ∂(volume.prod (symmetricLebesgue m)) =
      (c * ∫⁻ y : Fin m → ℝ, ENNReal.ofReal ((1 + ∑ j : Fin m, y j ^ 2) ^ (-((m : ℝ) + 1) / 2))) *
        ((Set.Ioi (0 : ℝ)).indicator f lam * ∫⁻ B, H lam B ∂symmetricLebesgue m) := fun lam ↦ by
    have hHl : Measurable (H lam) := hH.comp (measurable_const.prodMk measurable_id)
    have hmp : Measurable fun p2 : (Fin m → ℝ) × Sym m ↦
        ENNReal.ofReal ((1 + ∑ j : Fin m, p2.1 j ^ 2) ^ (-((m : ℝ) + 1) / 2)) * H lam p2.2 :=
      (hmy.comp measurable_fst).mul (hHl.comp measurable_snd)
    rw [lintegral_const_mul _ hmp, lintegral_prod_mul hmy.aemeasurable hHl.aemeasurable]; ring
  simp_rw [hin]
  have hmout : Measurable fun lam : ℝ ↦
      (Set.Ioi (0 : ℝ)).indicator f lam * ∫⁻ B, H lam B ∂symmetricLebesgue m :=
    (hf.indicator measurableSet_Ioi).mul hH.lintegral_prod_right'
  rw [lintegral_const_mul _ hmout, ← lintegral_indicator measurableSet_Ioi]
  congr 1; exact lintegral_congr fun lam ↦ by by_cases h : lam ∈ Set.Ioi (0 : ℝ) <;> simp [h]

private lemma lintegral_householder_factor_two {m p : ℕ} {g : ℝ → ℝ → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) :
    let n : ℝ := ((m + 2 : ℕ) + p : ℝ)
    let C1 : ℝ := (2 : ℝ) ^ (n * ((m + 2 : ℕ) : ℝ) / 2) * multivariateGamma (m + 2) (n / 2)
    let C2 : ℝ := (2 : ℝ) ^ ((n + 1) * ((m + 1 : ℕ) : ℝ) / 2) *
      multivariateGamma (m + 1) ((n + 1) / 2)
    ∫⁻ W : Sym (m + 2), g (wishartMinEigenvalue W) (wishartSecondMinEigenvalue W)
        ∂(nonsingularWishartMeasure n 1) =
      (ENNReal.ofReal (C2 / C1) * ∫⁻ y : Fin (m + 1) → ℝ,
          ENNReal.ofReal ((1 + ∑ j : Fin (m + 1), y j ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2))) *
      ∫⁻ lam in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (lam ^ (((p : ℝ) - 1) / 2) * Real.exp (-lam / 2)) *
          ∫⁻ B in {B : Sym (m + 1) | ((B : Mat (m + 1)) - lam • 1).PosDef},
            g lam (wishartMinEigenvalue B) *
              ENNReal.ofReal (((B : Mat (m + 1)) - lam • 1).det / (B : Mat (m + 1)).det)
            ∂(nonsingularWishartMeasure (n + 1) 1) := by
  intro n C1 C2; have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hn1 : ((m + 2 : ℕ) : ℝ) - 1 < n := by simp only [n]; push_cast; linarith
  have hn2 : ((m + 1 : ℕ) : ℝ) - 1 < n + 1 := by simp only [n]; push_cast; linarith
  rw [lintegral_householder_pullback_two n hn1 hg]
  let H : ℝ → Sym (m + 1) → ℝ≥0∞ := fun lam B ↦
    {B : Sym (m + 1) | ((B : Mat (m + 1)) - lam • 1).PosDef}.indicator
      (fun B ↦ g lam (wishartMinEigenvalue B) *
        ENNReal.ofReal (((B : Mat (m + 1)) - lam • 1).det / (B : Mat (m + 1)).det)) B *
    nonsingularWishartPDF (n + 1) 1 B
  have hH : Measurable (Function.uncurry H) := (measurable_g_det_sub_div_det m hg).mul
    ((measurable_nonsingularWishartPDF (n + 1) 1).comp measurable_snd)
  let f : ℝ → ℝ≥0∞ := fun lam ↦ ENNReal.ofReal (lam ^ (((p : ℝ) - 1) / 2) * Real.exp (-lam / 2))
  have hf : Measurable f := ((measurable_id.pow_const _).mul
    (Real.measurable_exp.comp (measurable_id.neg.div_const 2))).ennreal_ofReal
  rw [setLIntegral_congr_fun (measurableSet_householderDomain (m + 1)) (fun _ hq ↦
      householder_integrand_eq_two g hq),
    ← lintegral_indicator (measurableSet_householderDomain (m + 1))]
  have hind : ∀ q : ℝ × (Fin (m + 1) → ℝ) × Sym (m + 1),
      (householderDomain (m + 1)).indicator (fun q ↦
        ENNReal.ofReal (C2 / C1) * f q.1 *
          (ENNReal.ofReal ((1 + ∑ j : Fin (m + 1), q.2.1 j ^ 2) ^
            (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) * H q.1 q.2.2)) q =
      ENNReal.ofReal (C2 / C1) * (Set.Ioi (0 : ℝ)).indicator f q.1 *
        (ENNReal.ofReal ((1 + ∑ j : Fin (m + 1), q.2.1 j ^ 2) ^
          (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) * H q.1 q.2.2) := by
    rintro ⟨lam, y, B⟩; by_cases h1 : 0 < lam
    · by_cases h2 : ((B : Mat (m + 1)) - lam • 1).PosDef <;> simp [householderDomain, h1, h2, H]
    · simp [householderDomain, h1]
  rw [lintegral_congr hind, lintegral_householder_tonelli (m := m + 1) (ENNReal.ofReal (C2 / C1))
    hf hH]
  have hB : ∀ lam : ℝ, ∫⁻ B, H lam B ∂symmetricLebesgue (m + 1) =
      ∫⁻ B in {B : Sym (m + 1) | ((B : Mat (m + 1)) - lam • 1).PosDef},
        g lam (wishartMinEigenvalue B) *
          ENNReal.ofReal (((B : Mat (m + 1)) - lam • 1).det / (B : Mat (m + 1)).det)
        ∂(nonsingularWishartMeasure (n + 1) 1) := fun lam ↦ by
    have hms : MeasurableSet {B : Sym (m + 1) | ((B : Mat (m + 1)) - lam • 1).PosDef} :=
      ((isOpen_posDefMatrix (m + 1)).preimage (continuous_id.sub
        (continuous_const : Continuous fun _ ↦ lam • (⟨1, Matrix.isHermitian_one⟩ : Sym (m + 1))))
      ).measurableSet
    rw [nonsingularWishartMeasure_of_posDef Matrix.PosDef.one hn2, ← lintegral_indicator hms]
    exact (lintegral_congr fun B ↦ mul_comm _ _).trans (lintegral_withDensity_eq_lintegral_mul
      (symmetricLebesgue (m + 1)) (measurable_nonsingularWishartPDF (n + 1) 1)
      ((measurable_g_det_sub_div_det m hg).comp
        ((measurable_const : Measurable fun _ : Sym (m + 1) ↦ lam).prodMk measurable_id))).symm
  simp_rw [hB]; rfl

/-- **Exact Householder joint pullback for the smallest two eigenvalues of a standard Wishart
matrix.** For any `m p : ℕ` and measurable `g : ℝ → ℝ → ℝ≥0∞`, integrating
`g (wishartMinEigenvalue W) (wishartSecondMinEigenvalue W)` against
`nonsingularWishartMeasure ((m + 2 : ℕ) + p) 1` reduces to an explicit Gamma prefactor times a
`λ > 0` integral against the `(m + 1) × (m + 1)` Wishart law evaluated at
`(λ, wishartMinEigenvalue B)`. -/
theorem lintegral_minTwoEigenvalues_nonsingularWishartMeasure_eq {m p : ℕ}
    {g : ℝ → ℝ → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) :
    ∫⁻ W : selfAdjoint.submodule ℝ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ),
        g (TauCeti.Probability.wishartMinEigenvalue W) (wishartSecondMinEigenvalue W)
        ∂(TauCeti.Probability.nonsingularWishartMeasure ((m + 2 : ℕ) + p : ℝ) 1) =
      ENNReal.ofReal (2 ^ (((p : ℝ) - 1) / 2) * Real.Gamma ((((m + 2 : ℕ) + p : ℝ) + 1) / 2) /
        (Real.Gamma (((m + 2 : ℕ) : ℝ) / 2) * Real.Gamma ((p : ℝ) + 1))) *
      ∫⁻ lam in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (lam ^ (((p : ℝ) - 1) / 2) * Real.exp (-lam / 2)) *
          ∫⁻ B in {B : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) |
              ((B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) - lam • 1).PosDef},
            g lam (TauCeti.Probability.wishartMinEigenvalue B) *
              ENNReal.ofReal (((B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) - lam • 1).det /
                (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).det)
            ∂(TauCeti.Probability.nonsingularWishartMeasure (((m + 2 : ℕ) + p : ℝ) + 1) 1) := by
  rw [lintegral_householder_factor_two hg]; congr 1
  let n : ℝ := ((m + 2 : ℕ) + p : ℝ)
  let K : ℝ := 2 ^ (((p : ℝ) - 1) / 2) * Real.Gamma ((n + 1) / 2) /
    (Real.Gamma (((m + 2 : ℕ) : ℝ) / 2) * Real.Gamma ((p : ℝ) + 1))
  let J : ℝ≥0∞ := ∫⁻ lam in Set.Ioi (0 : ℝ),
    ENNReal.ofReal (lam ^ (((p : ℝ) - 1) / 2) * Real.exp (-lam / 2)) *
      ∫⁻ B in {B : Sym (m + 1) | ((B : Mat (m + 1)) - lam • 1).PosDef},
        ENNReal.ofReal (((B : Mat (m + 1)) - lam • 1).det / (B : Mat (m + 1)).det)
        ∂(nonsingularWishartMeasure (n + 1) 1)
  have hprob : IsProbabilityMeasure (nonsingularWishartMeasure n (1 : Mat (m + 2))) :=
    isProbabilityMeasure_nonsingularWishartMeasure Matrix.PosDef.one (by
      have : (0 : ℝ) ≤ p := Nat.cast_nonneg p; simp only [n]; push_cast; linarith)
  have h1 := lintegral_householder_factor_two (m := m) (p := p) (g := fun _ _ ↦ 1) measurable_const
  have h2 := lintegral_minEigenvalue_nonsingularWishartMeasure_eq (m := m + 1) (p := p)
    (g := fun _ ↦ 1) measurable_const
  have hm_eq : (((m + 1 : ℕ) : ℝ) + 1) = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
  simp only [lintegral_const, measure_univ, mul_one, one_mul] at h1
  simp only [lintegral_const, measure_univ, mul_one, one_mul, hm_eq] at h2
  have hK_pos : 0 < K := by
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p; have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have := Real.Gamma_pos_of_pos (show 0 < (n + 1) / 2 by simp only [n]; push_cast; linarith)
    have := Real.Gamma_pos_of_pos (show 0 < ((m + 2 : ℕ) : ℝ) / 2 by push_cast; linarith)
    have := Real.Gamma_pos_of_pos (show 0 < (p : ℝ) + 1 by linarith); positivity
  have hJ0 : J ≠ 0 := fun h0 ↦ by
    change 1 = ENNReal.ofReal K * J at h2; rw [h0, mul_zero] at h2; exact one_ne_zero h2
  have hJtop : J ≠ ⊤ := fun htop ↦ by
    change 1 = ENNReal.ofReal K * J at h2
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hK_pos).ne'] at h2
    exact ENNReal.one_ne_top h2
  exact (ENNReal.mul_left_inj hJ0 hJtop).mp (h1.symm.trans h2)

end JointHouseholderChart

end ProbabilityTheory
