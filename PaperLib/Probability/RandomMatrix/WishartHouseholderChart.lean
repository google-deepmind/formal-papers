module

public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Probability.Distributions.Wishart.Nonsingular

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gamma
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Congruence
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Determinant

/-!
# Householder–Stereographic Chart for the Smallest Eigenvalue of a Wishart Matrix

Under standard Lean axioms, smallest-eigenvalue API and single-chart Householder–stereographic
change of variables
for standard real nonsingular Wishart matrices (`TauCeti.Probability.nonsingularWishartMeasure`).

## Main declarations

* `TauCeti.Probability.wishartMinEigenvalue`: smallest real eigenvalue of a symmetric matrix on
  `Fin k` (defined as `0` for `k = 0`).
* `TauCeti.Probability.le_wishartMinEigenvalue_iff`: Rayleigh-quotient variational
  characterization of `wishartMinEigenvalue`.
* `TauCeti.Probability.lintegral_minEigenvalue_nonsingularWishartMeasure_eq`: exact Householder
  marginal formula for $\int g(\lambda_{\min}(W))\,d\mathrm{Wishart}_{m+1}(m + 1 + p, I)$.

## References

* Maya Ramchandran, Rajarshi Mukherjee, *On Ensembling vs Merging: Least Squares and Random
  Forests under Covariate Shift*, arXiv:2106.02589 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Real Set TauCeti
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace TauCeti.Probability

/-! ### Smallest eigenvalue of a real symmetric matrix -/

section MinEigenvalue

/-- The **smallest real eigenvalue** of a real symmetric `k × k` matrix, defined via Mathlib's
decreasing spectral enumeration `Matrix.IsHermitian.eigenvalues₀` at `Fin.last m` for `k = m + 1`
and `0` for `k = 0`. -/
def wishartMinEigenvalue {k : ℕ}
    (W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ)) : ℝ :=
  match k with
  | 0 => 0
  | m + 1 => (selfAdjoint.isHermitian_coe W).eigenvalues₀
      (Fin.cast (Fintype.card_fin (m + 1)).symm (Fin.last m))
/-- Definitional unfolding of `TauCeti.Probability.wishartMinEigenvalue` in positive dimension. -/
theorem wishartMinEigenvalue_succ {m : ℕ}
    (W : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) :
    wishartMinEigenvalue W = (selfAdjoint.isHermitian_coe W).eigenvalues₀
      (Fin.cast (Fintype.card_fin (m + 1)).symm (Fin.last m)) := (rfl)
/-- In dimension zero `wishartMinEigenvalue` vanishes. -/
@[simp]
theorem wishartMinEigenvalue_zero
    (W : selfAdjoint.submodule ℝ (Matrix (Fin 0) (Fin 0) ℝ)) : wishartMinEigenvalue W = 0 := (rfl)
/-- `wishartMinEigenvalue` is continuous on the symmetric subspace. -/
@[fun_prop]
theorem continuous_wishartMinEigenvalue (k : ℕ) : Continuous (wishartMinEigenvalue (k := k)) := by
  cases k with
  | zero => exact continuous_const
  | succ m => exact (continuous_apply _).comp (Matrix.continuous_eigenvalues₀.comp
      (continuous_subtypeVal.subtype_mk fun W ↦ selfAdjoint.isHermitian_coe W))
/-- `wishartMinEigenvalue` is Borel measurable on the symmetric subspace. -/
@[fun_prop]
theorem measurable_wishartMinEigenvalue (k : ℕ) : Measurable (wishartMinEigenvalue (k := k)) :=
  (continuous_wishartMinEigenvalue k).measurable

/-- In positive dimension, `wishartMinEigenvalue W` is at most every ordered eigenvalue of `W`. -/
theorem wishartMinEigenvalue_le_eigenvalues₀ {m : ℕ}
    (W : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ))
    (i : Fin (Fintype.card (Fin (m + 1)))) :
    wishartMinEigenvalue W ≤ (selfAdjoint.isHermitian_coe W).eigenvalues₀ i := by
  rw [wishartMinEigenvalue_succ]; refine (selfAdjoint.isHermitian_coe W).eigenvalues₀_antitone ?_
  have hi : i.val < m + 1 := by simpa [Fintype.card_fin] using i.isLt
  change i.val ≤ m; omega

/-- Every Rayleigh quotient of `W` is bounded below by `wishartMinEigenvalue W`. -/
theorem wishartMinEigenvalue_mul_dotProduct_le {m : ℕ}
    (W : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ))
    (x : Fin (m + 1) → ℝ) :
    wishartMinEigenvalue W * dotProduct x x ≤
      dotProduct x ((W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ x) := by
  let hH := selfAdjoint.isHermitian_coe W
  let b := hH.eigenvectorBasis; let v : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 x
  have hxx : dotProduct x x = ∑ i, (b.repr v i) ^ 2 := by
    rw [show dotProduct x x = ∑ i, x i ^ 2 by simp [dotProduct, sq],
      ← EuclideanSpace.real_norm_sq_eq v, ← LinearIsometryEquiv.norm_map b.repr v,
      EuclideanSpace.real_norm_sq_eq]
  have hrepr : ∀ i, b.repr (WithLp.toLp 2 ((W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ x)) i =
      hH.eigenvalues i * b.repr v i := fun i ↦ by
    rw [b.repr_apply_apply, b.repr_apply_apply]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, v]
    rw [dotProduct_comm, ← (Matrix.isHermitian_iff_isSymm.mp hH).dotProduct_mulVec_comm,
      hH.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul]
  have hquad : dotProduct x ((W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ x) =
      ∑ i, hH.eigenvalues i * (b.repr v i) ^ 2 := by
    rw [show dotProduct x ((W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ x) =
        ⟪v, WithLp.toLp 2 ((W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ x)⟫ by
          rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm],
      ← b.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp only [dotProduct, hrepr]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hxx, hquad, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [Matrix.IsHermitian.eigenvalues]; exact wishartMinEigenvalue_le_eigenvalues₀ W _

/-- Attainment of `wishartMinEigenvalue W` by a Euclidean unit eigenvector. -/
theorem exists_unit_eigenvector_wishartMinEigenvalue {m : ℕ}
    (W : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) :
    ∃ v : Fin (m + 1) → ℝ, dotProduct v v = 1 ∧
      (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ v = wishartMinEigenvalue W • v := by
  let hH := selfAdjoint.isHermitian_coe W
  let j : Fin (m + 1) := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 1))))
    (Fin.cast (Fintype.card_fin (m + 1)).symm (Fin.last m))
  refine ⟨⇑(hH.eigenvectorBasis j), ?_, ?_⟩
  · rw [show dotProduct ⇑(hH.eigenvectorBasis j) ⇑(hH.eigenvectorBasis j) =
        ∑ i, (hH.eigenvectorBasis j i) ^ 2 by simp [dotProduct, sq],
      ← EuclideanSpace.real_norm_sq_eq, hH.eigenvectorBasis.orthonormal.1 j, one_pow]
  · rw [hH.mulVec_eigenvectorBasis j, wishartMinEigenvalue_succ]
    congr 1; exact Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hH _

/-- Variational characterization: `wishartMinEigenvalue W` is the largest real lower bound on the
Rayleigh quotient of `W`. -/
theorem le_wishartMinEigenvalue_iff {m : ℕ}
    (W : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) (c : ℝ) :
    c ≤ wishartMinEigenvalue W ↔
      ∀ x : Fin (m + 1) → ℝ, c * dotProduct x x ≤
        dotProduct x ((W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ x) := by
  refine ⟨fun hc x ↦ (mul_le_mul_of_nonneg_right hc
      (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i))).trans
        (wishartMinEigenvalue_mul_dotProduct_le W x), fun h ↦ ?_⟩
  obtain ⟨v, hv1, heig⟩ := exists_unit_eigenvector_wishartMinEigenvalue W
  have hv := h v; rwa [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one, mul_one] at hv

/-- For a positive-definite symmetric matrix in positive dimension, `wishartMinEigenvalue W > 0`. -/
theorem wishartMinEigenvalue_pos {m : ℕ}
    {W : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)}
    (hW : (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).PosDef) :
    0 < wishartMinEigenvalue W := by
  obtain ⟨v, hv1, heig⟩ := exists_unit_eigenvector_wishartMinEigenvalue W
  have hpos : 0 < dotProduct v ((W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ v) := by
    simpa [star_trivial] using hW.dotProduct_mulVec_pos (fun h0 ↦ by simp [h0] at hv1)
  rwa [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one] at hpos

/-- In dimension one, `wishartMinEigenvalue W` is the single entry `W 0 0`. -/
@[simp]
theorem wishartMinEigenvalue_finOne
    (W : selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ)) :
    wishartMinEigenvalue W = (W : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := by
  obtain ⟨v, hv1, heig⟩ := exists_unit_eigenvector_wishartMinEigenvalue W
  have hv0 : v 0 ≠ 0 := fun h ↦ by
    have h0 : v 0 ^ 2 = 1 := by simpa [dotProduct, sq] using hv1
    rw [h] at h0; norm_num at h0
  have he0 := congrFun heig 0
  simp only [mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    Pi.smul_apply, smul_eq_mul] at he0
  exact mul_right_cancel₀ hv0 he0.symm

end MinEigenvalue

/-! ### Householder–stereographic change of variables on `TauCeti.symmetricLebesgue` -/

section HouseholderChart

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private abbrev Sym (n : ℕ) := selfAdjoint.submodule ℝ (Mat n)

private def householderUnit {m : ℕ} (y : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  let r := Real.sqrt (1 + ∑ j : Fin m, y j ^ 2); Fin.cons r⁻¹ (fun j ↦ y j / r)
private lemma householderR_pos {m : ℕ} (y : Fin m → ℝ) :
    0 < Real.sqrt (1 + ∑ j : Fin m, y j ^ 2) :=
  Real.sqrt_pos.mpr <| by
    have : 0 ≤ ∑ j : Fin m, y j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _; linarith
private lemma householderUnit_dotProduct_self {m : ℕ} (y : Fin m → ℝ) :
    dotProduct (householderUnit y) (householderUnit y) = 1 := by
  have h1s : 0 < 1 + ∑ j : Fin m, y j ^ 2 := by
    have : 0 ≤ ∑ j : Fin m, y j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _; linarith
  set r := Real.sqrt (1 + ∑ j : Fin m, y j ^ 2)
  have hr2 : r ^ 2 = 1 + ∑ j : Fin m, y j ^ 2 := Real.sq_sqrt h1s.le
  simp only [householderUnit, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  change r⁻¹ * r⁻¹ + ∑ j : Fin m, y j / r * (y j / r) = 1
  rw [show ∑ j : Fin m, y j / r * (y j / r) = (∑ j : Fin m, y j ^ 2) / r ^ 2 by
      simp_rw [div_mul_div_comm, ← sq, ← Finset.sum_div],
    ← sq, inv_pow, ← one_div, ← add_div, hr2, div_self h1s.ne']
private def householderRefl {m : ℕ} (y : Fin m → ℝ) : Mat (m + 1) :=
  let r := Real.sqrt (1 + ∑ j : Fin m, y j ^ 2)
  Matrix.of fun i j ↦ Fin.cases (Fin.cases (-r⁻¹) (fun l ↦ -(y l / r)) j)
    (fun k ↦ Fin.cases (-(y k / r))
      (fun l ↦ (if k = l then (1 : ℝ) else 0) - y k * y l / (r * (r + 1))) j) i
private lemma householderRefl_eq_one_sub {m : ℕ} (y : Fin m → ℝ) :
    let r := Real.sqrt (1 + ∑ j : Fin m, y j ^ 2)
    let v : Fin (m + 1) → ℝ := Pi.single 0 (1 : ℝ) + householderUnit y
    householderRefl y = 1 - (1 + r⁻¹)⁻¹ • Matrix.vecMulVec v v := by
  intro r v; have hr : 0 < r := householderR_pos y; have hr1 : 0 < r + 1 := by linarith
  have h1r : 1 + r⁻¹ = (r + 1) / r := by field_simp [hr.ne']
  have hv0 : v 0 = 1 + r⁻¹ := by simp [v, householderUnit, r]
  have hvs : ∀ l : Fin m, v l.succ = y l / r := fun l ↦ by simp [v, householderUnit, r]
  ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  refine Fin.cases ?_ (fun k ↦ ?_) i <;> refine Fin.cases ?_ (fun l ↦ ?_) j
  · change -r⁻¹ = _; rw [hv0, Matrix.one_apply_eq, h1r]; field_simp [hr.ne', hr1.ne']; ring
  · change -(y l / r) = _; rw [hv0, hvs, Matrix.one_apply_ne (Fin.succ_ne_zero l).symm, h1r]
    field_simp [hr.ne', hr1.ne']; ring
  · change -(y k / r) = _; rw [hv0, hvs, Matrix.one_apply_ne (Fin.succ_ne_zero k), h1r]
    field_simp [hr.ne', hr1.ne']; ring
  · change (if k = l then (1 : ℝ) else 0) - y k * y l / (r * (r + 1)) = _
    rw [hvs, hvs, Matrix.one_apply, h1r]; simp only [Fin.succ_inj]; field_simp [hr.ne', hr1.ne']
private lemma householderRefl_transpose {m : ℕ} (y : Fin m → ℝ) :
    (householderRefl y)ᵀ = householderRefl y := by
  ext i j; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> refine Fin.cases ?_ (fun _ ↦ ?_) j <;>
    simp [householderRefl, eq_comm, mul_comm]
private lemma householderRefl_mul_self {m : ℕ} (y : Fin m → ℝ) :
    householderRefl y * householderRefl y = 1 := by
  set r := Real.sqrt (1 + ∑ j : Fin m, y j ^ 2)
  set v : Fin (m + 1) → ℝ := Pi.single 0 (1 : ℝ) + householderUnit y
  have hr : 0 < r := householderR_pos y; have hc : 1 + r⁻¹ ≠ 0 := by positivity
  have hvv : dotProduct v v = 2 * (1 + r⁻¹) := by
    rw [show v = Pi.single 0 (1 : ℝ) + householderUnit y from rfl, add_dotProduct, dotProduct_add,
      dotProduct_add, single_dotProduct, one_mul, Pi.single_eq_same,
      householderUnit_dotProduct_self, dotProduct_comm (householderUnit y), single_dotProduct,
      one_mul]
    change 1 + r⁻¹ + (r⁻¹ + 1) = _; ring
  have hsq : Matrix.vecMulVec v v * Matrix.vecMulVec v v =
      (dotProduct v v) • Matrix.vecMulVec v v := by
    ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
      dotProduct]
    simp_rw [show ∀ k, v i * v k * (v k * v j) = (v k * v k) * (v i * v j) from fun _ ↦ by ring,
      ← Finset.sum_mul]
  set c : ℝ := (1 + r⁻¹)⁻¹
  rw [householderRefl_eq_one_sub y, mul_sub, sub_mul, sub_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, hsq, smul_smul, smul_smul,
    hvv, show c * c * (2 * (1 + r⁻¹)) = 2 * c by simp only [c]; field_simp [hc]]; module
private lemma householderRefl_mulVec_single_zero {m : ℕ} (y : Fin m → ℝ) :
    (householderRefl y) *ᵥ Pi.single 0 (1 : ℝ) = -householderUnit y := by
  ext i; rw [Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_mul, mul_one, Matrix.col_apply,
    Pi.neg_apply]; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp [householderRefl, householderUnit]
private lemma householderRefl_mulVec_unit {m : ℕ} (y : Fin m → ℝ) :
    (householderRefl y) *ᵥ householderUnit y = -Pi.single 0 (1 : ℝ) := by
  have h := congrArg ((householderRefl y) *ᵥ ·) (householderRefl_mulVec_single_zero y)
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
      right_inv := fun ⟨⟨k, l⟩, _⟩ ↦ Subtype.ext <|
        Prod.ext (Fin.pred_succ k (h := Fin.succ_ne_zero k))
          (Fin.pred_succ l (h := Fin.succ_ne_zero l)) }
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
        funext fun A ↦
      Prod.ext (by simp [symmSplitEquiv, e0, symmetricCoordinates_apply,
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
  ((isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_posDefMatrix m).preimage ((continuous_snd.comp continuous_snd).sub
      (continuous_fst.smul (continuous_const : Continuous fun _ ↦
        (⟨1, Matrix.isHermitian_one⟩ : Sym m)))))).measurableSet
private lemma posDef_of_sub_smul_posDef {m : ℕ} {lam : ℝ} {B : Sym m}
    (hlam : 0 < lam) (hB : ((B : Mat m) - lam • 1).PosDef) : (B : Mat m).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨selfAdjoint.isHermitian_coe B, fun w hw ↦ ?_⟩
  have hBw : 0 < dotProduct w (((B : Mat m) - lam • 1) *ᵥ w) := by
    simpa [star_trivial] using hB.dotProduct_mulVec_pos hw
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
    Matrix.one_mulVec, smul_eq_mul] at hBw
  have hww : 0 ≤ dotProduct w w := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (w j)
  simpa [star_trivial] using (by nlinarith : 0 < dotProduct w ((B : Mat m) *ᵥ w))
private lemma diagBlockSym_posDef {m : ℕ} {lam : ℝ} {B : Sym m}
    (hlam : 0 < lam) (hB : ((B : Mat m) - lam • 1).PosDef) :
    (diagBlockSym lam B : Mat (m + 1)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨selfAdjoint.isHermitian_coe _, fun v hv ↦ ?_⟩
  have hquad : dotProduct (star v) ((diagBlockSym lam B : Mat (m + 1)) *ᵥ v) =
      lam * v 0 ^ 2 + dotProduct (fun j ↦ v j.succ) ((B : Mat m) *ᵥ (fun j ↦ v j.succ)) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, diagBlockSym,
      Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, zero_mul, Finset.sum_const_zero, add_zero,
      zero_add]; ring
  rw [hquad]; set w : Fin m → ℝ := fun j ↦ v j.succ
  by_cases hw : w = 0
  · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ Fin.cases h0 (fun j ↦ congrFun hw j) i)
    rw [hw, Matrix.mulVec_zero, dotProduct_zero, add_zero]; positivity
  · have hBw := (posDef_of_sub_smul_posDef hlam hB).dotProduct_mulVec_pos hw
    simp only [star_trivial] at hBw; nlinarith [sq_nonneg (v 0)]
private lemma householderChart_posDef {m : ℕ} {p : ℝ × (Fin m → ℝ) × Sym m}
    (hp : p ∈ householderDomain m) : (householderChart p : Mat (m + 1)).PosDef := by
  have hQ : (householderRefl p.2.1).det ≠ 0 := fun h0 ↦ by
    have := det_householderRefl p.2.1; rw [h0, abs_zero] at this; norm_num at this
  rw [coe_householderChart, show householderRefl p.2.1 * (diagBlockSym p.1 p.2.2 : Mat (m + 1)) *
      householderRefl p.2.1 = (householderRefl p.2.1)ᴴ * (diagBlockSym p.1 p.2.2 : Mat (m + 1)) *
      householderRefl p.2.1 by rw [Matrix.conjTranspose_eq_transpose_of_trivial,
        householderRefl_transpose]]
  exact (diagBlockSym_posDef hp.1 hp.2).conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr hQ)))
private lemma diagBlockSym_mulVec_single_zero {m : ℕ} (lam : ℝ) (B : Sym m) :
    (diagBlockSym lam B : Mat (m + 1)) *ᵥ Pi.single 0 (1 : ℝ) = lam • Pi.single 0 (1 : ℝ) := by
  ext i; rw [Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_mul, mul_one, Matrix.col_apply,
    Pi.smul_apply, smul_eq_mul]; refine Fin.cases ?_ (fun k ↦ ?_) i <;> simp [diagBlockSym]
private lemma householderChart_sub_posSemidef_and_ker {m : ℕ} {p : ℝ × (Fin m → ℝ) × Sym m}
    (hp : p ∈ householderDomain m) :
    wishartMinEigenvalue (householderChart p) = p.1 ∧
    ∀ v : Fin (m + 1) → ℝ, ((householderChart p : Mat (m + 1)) *ᵥ v = p.1 • v) →
      ∃ c : ℝ, v = c • householderUnit p.2.1 := by
  have hQ2 := householderRefl_mul_self p.2.1; have hQt := householderRefl_transpose p.2.1
  have heig_u : (householderChart p : Mat (m + 1)) *ᵥ householderUnit p.2.1 =
      p.1 • householderUnit p.2.1 := by
    rw [coe_householderChart, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      householderRefl_mulVec_unit, Matrix.mulVec_neg, diagBlockSym_mulVec_single_zero,
      Matrix.mulVec_neg, Matrix.mulVec_smul, householderRefl_mulVec_single_zero, smul_neg, neg_neg]
  have hle : ∀ v : Fin (m + 1) → ℝ, p.1 * dotProduct v v ≤
      dotProduct v ((householderChart p : Mat (m + 1)) *ᵥ v) := fun v ↦ by
    set w := householderRefl p.2.1 *ᵥ v; set z : Fin m → ℝ := fun j ↦ w j.succ
    have hww : dotProduct w w = dotProduct v v := by
      rw [show w = householderRefl p.2.1 *ᵥ v from rfl, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hQt, Matrix.mulVec_mulVec, hQ2, Matrix.one_mulVec]
    have hquad : dotProduct v ((householderChart p : Mat (m + 1)) *ᵥ v) =
        dotProduct w ((diagBlockSym p.1 p.2.2 : Mat (m + 1)) *ᵥ w) := by
      rw [coe_householderChart, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQt]
    have hdiff : dotProduct w ((diagBlockSym p.1 p.2.2 : Mat (m + 1)) *ᵥ w) - p.1 * dotProduct w w =
        dotProduct z (((p.2.2 : Mat m) - p.1 • 1) *ᵥ z) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
        Matrix.one_mulVec, smul_eq_mul]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, diagBlockSym, Matrix.of_apply,
        Fin.cases_zero, Fin.cases_succ, zero_mul, Finset.sum_const_zero, add_zero, zero_add, z]
      ring
    have hnn : 0 ≤ dotProduct z (((p.2.2 : Mat m) - p.1 • 1) *ᵥ z) := by
      by_cases hz : z = 0
      · simp [hz]
      · exact (by simpa [star_trivial] using hp.2.dotProduct_mulVec_pos hz : (0 : ℝ) < _).le
    rw [hquad, ← hww]; linarith
  have hmin : wishartMinEigenvalue (householderChart p) = p.1 := le_antisymm (by
      have h1 := wishartMinEigenvalue_mul_dotProduct_le (householderChart p) (householderUnit p.2.1)
      rwa [heig_u, dotProduct_smul, smul_eq_mul, householderUnit_dotProduct_self,
        mul_one, mul_one] at h1) ((le_wishartMinEigenvalue_iff _ _).mpr hle)
  refine ⟨hmin, fun v hv ↦ ?_⟩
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
  have hmin1 := householderChart_sub_posSemidef_and_ker h1
  have hmin2 := householderChart_sub_posSemidef_and_ker h2
  dsimp only at hmin1 hmin2; have hlam : lam1 = lam2 := by rw [← hmin1.1, heq, hmin2.1]
  subst hlam
  obtain ⟨c, hc⟩ := hmin2.2 (householderUnit y1) (by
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
      let a : Fin m → ℝ := fun i ↦ A 0 i.succ
      (Matrix.of fun i (j : Fin m) ↦ ((C ^ (j : ℕ)) *ᵥ a) i).det := by
  set A : Mat (m + 1) := ((symmetricCoordinates (m + 1)).symm x : Mat (m + 1))
  set C : Mat m := Matrix.of fun i j ↦ A i.succ j.succ; set a : Fin m → ℝ := fun i ↦ A 0 i.succ
  set Cpoly : Matrix (Fin m) (Fin m) (MvPolynomial (upperTriangle (m + 1)) ℝ) := Matrix.of fun i j ↦
    if h : i ≤ j then MvPolynomial.X ⟨(i.succ, j.succ), Fin.succ_le_succ_iff.mpr h⟩
    else MvPolynomial.X ⟨(j.succ, i.succ), Fin.succ_le_succ_iff.mpr (le_of_not_ge h)⟩
  set apoly : Fin m → MvPolynomial (upperTriangle (m + 1)) ℝ :=
    fun i ↦ MvPolynomial.X ⟨(0, i.succ), Fin.zero_le _⟩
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
  rw [map_mul, ← Matrix.map_apply (f := MvPolynomial.eval x), hpow (j : ℕ),
    show MvPolynomial.eval x (apoly k) = a k from by
      simp only [apoly, a, MvPolynomial.eval_X]
      exact (coe_symmetricCoordinates_symm_apply_of_le (m + 1) x (Fin.zero_le _)).symm]
private lemma krylovDetPoly_ne_zero (m : ℕ) : krylovDetPoly m ≠ 0 := by
  intro h0
  let D : Mat m := Matrix.diagonal (fun i : Fin m ↦ (i : ℝ))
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
  have hu0 : 0 < u 0 := by
    rcases lt_or_gt_of_ne hv0_0 with h | h <;> simp [u, sgn, h, h.not_gt]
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
    have hS_psd : S.PosSemidef :=
      Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hS_herm, by simpa [star_trivial] using hge⟩
    have hSw : S *ᵥ w = 0 := hS_psd.dotProduct_mulVec_zero_iff.mp hzero.symm
    set z : Fin (m + 1) → ℝ := Fin.cons 0 w
    have hQz_eig : M *ᵥ (Q *ᵥ z) = lam • (Q *ᵥ z) := by
      have hDz : D *ᵥ z = lam • z := by
        rw [hD_eq]; ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, diagBlockSym, z]
        · have hj : ((B : Mat m) *ᵥ w) j = lam * w j := by
            have h0 := congrFun hSw j
            simp only [S, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
              Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0; linarith
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, diagBlockSym, z] using hj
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
    have hQz_zero : Q *ᵥ z = 0 :=
      (smul_eq_zero.mp (by simpa [v, hQz0] using hv_zero : u 0 • (Q *ᵥ z) = 0)).resolve_left hu0.ne'
    have hz_zero : z = 0 := by
      have h := congrArg (Q *ᵥ ·) hQz_zero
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
  let d : Fin (m + 1) → Fin (m + 1) → E →L[ℝ] ℝ := fun i j ↦ ∑ k : Fin (m + 1),
    (g x k j • ((ContinuousLinearMap.proj k).comp ((ContinuousLinearMap.proj i).comp f')) +
     f x i k • ((ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.proj k).comp g')))
  have hpi : HasFDerivAt (fun z ↦ f z * g z)
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦ d i j) x :=
    hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦ by
      have hterm : ∀ k : Fin (m + 1), HasFDerivAt (fun z ↦ f z i k * g z k j)
          (f x i k • ((ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.proj k).comp g')) +
           g x k j • ((ContinuousLinearMap.proj k).comp ((ContinuousLinearMap.proj i).comp f')))
          x := fun k ↦
        (((ContinuousLinearMap.proj (R := ℝ) k).hasFDerivAt.comp x
            ((ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp x hf)).mul
          ((ContinuousLinearMap.proj (R := ℝ) j).hasFDerivAt.comp x
            ((ContinuousLinearMap.proj (R := ℝ) k).hasFDerivAt.comp x hg)))
      exact ((HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm k).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ by rw [Matrix.mul_apply])).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [d, add_comm])
  exact hpi.congr_fderiv (ContinuousLinearMap.ext fun v ↦ Matrix.ext fun i j ↦ by
    change _ = (f' v * g x + f x * g' v) i j
    simp [d, Matrix.mul_apply, Finset.sum_add_distrib, mul_comm]; rfl)
private lemma hasFDerivAt_householderRefl {m : ℕ} (y : Fin m → ℝ) :
    ∃ dQ : (Fin m → ℝ) →L[ℝ] Mat (m + 1), HasFDerivAt (householderRefl (m := m)) dQ y ∧
      (∀ h : Fin m → ℝ, (dQ h)ᵀ = dQ h) ∧
      (∀ h : Fin m → ℝ, householderRefl y * dQ h + dQ h * householderRefl y = 0) ∧
      (∀ (h : Fin m → ℝ) (k : Fin m), (householderRefl y * dQ h) k.succ 0 =
        let r := Real.sqrt (1 + ∑ j : Fin m, y j ^ 2);
        -(r⁻¹ * (h k - y k * dotProduct y h / (r * (r + 1))))) := by
  set s := ∑ j : Fin m, y j ^ 2; set r := Real.sqrt (1 + s)
  have h1s : 0 < 1 + s := by have : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _; linarith
  have hr : 0 < r := Real.sqrt_pos.mpr h1s; have hr1 : 0 < r + 1 := by linarith
  have hr2 : r ^ 2 = 1 + s := Real.sq_sqrt h1s.le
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
  have hr_deriv : HasFDerivAt (fun z : Fin m → ℝ ↦ Real.sqrt (1 + ∑ j : Fin m, z j ^ 2)) dr y :=
    hg.sqrt h1s.ne'
  have hrinv : HasFDerivAt (fun z : Fin m → ℝ ↦ (Real.sqrt (1 + ∑ j : Fin m, z j ^ 2))⁻¹)
      ((-(r ^ 2)⁻¹) • dr) y := (hasDerivAt_inv hr.ne').comp_hasFDerivAt y hr_deriv
  let dDiv : Fin m → (Fin m → ℝ) →L[ℝ] ℝ := fun k ↦
    r⁻¹ • ContinuousLinearMap.proj (R := ℝ) k + (y k * -(r ^ 2)⁻¹) • dr
  have hdiv : ∀ k : Fin m,
      HasFDerivAt (fun z : Fin m → ℝ ↦ z k / Real.sqrt (1 + ∑ j : Fin m, z j ^ 2)) (dDiv k) y :=
    fun k ↦ by
      simpa only [dDiv, div_eq_mul_inv, Pi.mul_def, smul_smul, add_comm] using
        (hasFDerivAt_apply (𝕜 := ℝ) k y).mul hrinv
  have hrr1 : HasFDerivAt (fun z : Fin m → ℝ ↦
        Real.sqrt (1 + ∑ j : Fin m, z j ^ 2) * (Real.sqrt (1 + ∑ j : Fin m, z j ^ 2) + 1))
      ((2 * r + 1) • dr) y :=
    (hr_deriv.mul (hr_deriv.add (hasFDerivAt_const (1 : ℝ) y))).congr_fderiv
      (by ext v; simp [dr]; ring)
  have hrr1_inv : HasFDerivAt (fun z : Fin m → ℝ ↦
        (Real.sqrt (1 + ∑ j : Fin m, z j ^ 2) * (Real.sqrt (1 + ∑ j : Fin m, z j ^ 2) + 1))⁻¹)
      ((-((r * (r + 1)) ^ 2)⁻¹ * (2 * r + 1)) • dr) y :=
    ((hasDerivAt_inv (mul_pos hr hr1).ne').comp_hasFDerivAt y hrr1).congr_fderiv
      (by ext v; simp [dr]; ring)
  let dBlk : Fin m → Fin m → (Fin m → ℝ) →L[ℝ] ℝ := fun k l ↦
    -((r * (r + 1))⁻¹ • (y k • ContinuousLinearMap.proj (R := ℝ) l +
        y l • ContinuousLinearMap.proj (R := ℝ) k) +
      (y k * y l * (-((r * (r + 1)) ^ 2)⁻¹ * (2 * r + 1))) • dr)
  have hblock : ∀ k l : Fin m,
      HasFDerivAt (fun z : Fin m → ℝ ↦ (if k = l then (1 : ℝ) else 0) -
          z k * z l / (Real.sqrt (1 + ∑ j : Fin m, z j ^ 2) *
            (Real.sqrt (1 + ∑ j : Fin m, z j ^ 2) + 1))) (dBlk k l) y := fun k l ↦
    (((hasFDerivAt_const (if k = l then (1 : ℝ) else 0) y).sub
      (((hasFDerivAt_apply (𝕜 := ℝ) k y).mul (hasFDerivAt_apply (𝕜 := ℝ) l y)).mul
        hrr1_inv)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
      simp [div_eq_mul_inv])).congr_fderiv (by ext h; simp [dBlk, dr]; ring)
  let dQ_entry : Fin (m + 1) → Fin (m + 1) → (Fin m → ℝ) →L[ℝ] ℝ := fun i j ↦ Fin.cases
    (Fin.cases (-((-(r ^ 2)⁻¹) • dr)) (fun l ↦ -(dDiv l)) j)
    (fun k ↦ Fin.cases (-(dDiv k)) (fun l ↦ dBlk k l) j) i
  let dQ : (Fin m → ℝ) →L[ℝ] Mat (m + 1) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦ dQ_entry i j
  have hdQ : HasFDerivAt (householderRefl (m := m)) dQ y := by
    have hpi : HasFDerivAt (fun z : Fin m → ℝ ↦ fun i j ↦ householderRefl z i j)
        (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦ dQ_entry i j) y :=
      hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦
        Fin.cases (Fin.cases hrinv.neg (fun l ↦ (hdiv l).neg) j)
          (fun k ↦ Fin.cases (hdiv k).neg (fun l ↦ hblock k l) j) i
    exact hpi
  have hdQ_symm : ∀ h : Fin m → ℝ, (dQ h)ᵀ = dQ h := fun h ↦ Matrix.ext fun i j ↦
    Fin.cases (Fin.cases rfl (fun _ ↦ rfl) j) (fun k ↦ Fin.cases rfl (fun l ↦ by
      change dBlk l k h = dBlk k l h
      simp only [dBlk, neg_apply, add_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]; ring) j) i
  have hdQ_skew : ∀ h : Fin m → ℝ, householderRefl y * dQ h + dQ h * householderRefl y = 0 := by
    intro h
    have hconst : HasFDerivAt (fun z : Fin m → ℝ ↦ householderRefl z * householderRefl z)
        (0 : (Fin m → ℝ) →L[ℝ] Mat (m + 1)) y := by
      rw [show (fun z : Fin m → ℝ ↦ householderRefl z * householderRefl z) = fun _ ↦ 1 from
        funext householderRefl_mul_self]; exact hasFDerivAt_const _ _
    have hu := congrArg (fun L ↦ L h) ((hasFDerivAt_matMul hdQ hdQ).unique hconst)
    change dQ h * householderRefl y + householderRefl y * dQ h = 0 at hu
    rwa [add_comm (dQ h * householderRefl y)] at hu
  have hcol : ∀ (h : Fin m → ℝ) (k : Fin m), (householderRefl y * dQ h) k.succ 0 =
      -(r⁻¹ * (h k - y k * dotProduct y h / (r * (r + 1)))) := fun h k ↦ by
    have hdQ0 : dQ h 0 0 = dotProduct y h / r ^ 3 := by
      change dQ_entry 0 0 h = _; simp only [dQ_entry, Fin.cases_zero, neg_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul, hdr_apply]; field_simp [hr.ne']
    have hdQs : ∀ a : Fin m, dQ h a.succ 0 = -(h a / r - y a * dotProduct y h / r ^ 3) := fun a ↦ by
      change -(dDiv a h) = _; simp only [dDiv, add_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, hdr_apply]; field_simp [hr.ne']; ring
    simp only [Matrix.mul_apply, Fin.sum_univ_succ,
      show householderRefl y k.succ 0 = -(y k / r) from rfl,
      show ∀ a : Fin m, householderRefl y k.succ a.succ =
        (if k = a then (1 : ℝ) else 0) - y k * y a / (r * (r + 1)) from fun _ ↦ rfl, hdQ0, hdQs]
    have hsum : ∑ a : Fin m, ((if k = a then (1 : ℝ) else 0) - y k * y a / (r * (r + 1))) *
          -(h a / r - y a * dotProduct y h / r ^ 3) =
        -(h k / r - y k * dotProduct y h / r ^ 3) + y k * dotProduct y h / (r ^ 2 * (r + 1)) -
          y k * s * dotProduct y h / (r ^ 4 * (r + 1)) := by
      simp_rw [show ∀ a : Fin m, ((if k = a then (1 : ℝ) else 0) - y k * y a / (r * (r + 1))) *
            -(h a / r - y a * dotProduct y h / r ^ 3) =
          (if k = a then -(h a / r - y a * dotProduct y h / r ^ 3) else 0) +
          (y a * h a) * (y k / (r ^ 2 * (r + 1))) -
          (y a ^ 2) * (y k * dotProduct y h / (r ^ 4 * (r + 1))) from
            fun a ↦ by split_ifs <;> field_simp [hr.ne', hr1.ne'] <;> ring,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, ← Finset.sum_mul]
      rw [show ∑ a : Fin m, y a * h a = dotProduct y h from rfl,
        show ∑ a : Fin m, y a ^ 2 = s from rfl]; ring
    rw [hsum, show s = r ^ 2 - 1 by linarith]; field_simp [hr.ne', hr1.ne']; ring
  exact ⟨dQ, hdQ, hdQ_symm, hdQ_skew, hcol⟩
private lemma det_stereographicMatrix {m : ℕ} (y : Fin m → ℝ) :
    |(Matrix.of fun k l : Fin m ↦ -(Real.sqrt (1 + ∑ j : Fin m, y j ^ 2))⁻¹ *
        ((if k = l then (1 : ℝ) else 0) - y k * y l / (Real.sqrt (1 + ∑ j : Fin m, y j ^ 2) *
          (Real.sqrt (1 + ∑ j : Fin m, y j ^ 2) + 1)))).det| =
      (1 + ∑ j : Fin m, y j ^ 2) ^ (-(m + 1 : ℝ) / 2) := by
  set s := ∑ j : Fin m, y j ^ 2; set r := Real.sqrt (1 + s)
  have h1s : 0 < 1 + s := by have : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _; linarith
  have hr : 0 < r := Real.sqrt_pos.mpr h1s; have hr1 : 0 < r + 1 := by linarith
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
      have hQp : HasFDerivAt (householderRefl (m := m) ∘ projY) (dQ.comp projY) (lam, y, B) :=
        hdQ.comp (lam, y, B) projY.hasFDerivAt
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
  have hD_det : |D.det| = ((B : Mat m) - lam • 1).det *
      (1 + ∑ j : Fin m, y j ^ 2) ^ (-(m + 1 : ℝ) / 2) := by
    have hD_lin : D.toLinearMap = (Matrix.symmetricCongruenceLinearMap Q).comp
        ((symmSplitEquiv m).toLinearMap.comp (((symmSplitEquiv m).symm.toLinearMap.comp Tlin).comp
          (symmSplitEquiv m).symm.toLinearMap)) := by ext A; simp [D]
    have hconj : LinearMap.det ((symmSplitEquiv m).toLinearMap.comp
        (((symmSplitEquiv m).symm.toLinearMap.comp Tlin).comp
          (symmSplitEquiv m).symm.toLinearMap)) =
        LinearMap.det ((symmSplitEquiv m).symm.toLinearMap.comp Tlin) :=
      LinearMap.det_conj _ (symmSplitEquiv m).toLinearEquiv
    rw [ContinuousLinearMap.det, hD_lin, LinearMap.det_comp,
      Matrix.det_symmetricCongruenceLinearMap, hconj, abs_mul, abs_pow, det_householderRefl,
      one_pow, one_mul]
    let F : Module.End ℝ (ℝ × (Fin m → ℝ) × Sym m) := (symmSplitEquiv m).symm.toLinearMap.comp Tlin
    set r := Real.sqrt (1 + ∑ j : Fin m, y j ^ 2)
    let Lmat : Mat m := Matrix.of fun k l ↦
      -r⁻¹ * ((if k = l then (1 : ℝ) else 0) - y k * y l / (r * (r + 1)))
    let Smat : Mat m := (B : Mat m) - lam • 1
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
              (comm h : Mat (m + 1)) 0 l.succ = _
            simp [diagBlockSym],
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
      have : 0 < Smat.det * (1 + ∑ j : Fin m, y j ^ 2) ^ (-(m + 1 : ℝ) / 2) :=
        mul_pos hp.2.det_pos (Real.rpow_pos_of_pos (by
          have : 0 ≤ ∑ j : Fin m, y j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _; linarith) _)
      linarith
    let D0 : Module.End ℝ (ℝ × (Fin m → ℝ) × Sym m) :=
      LinearMap.prodMap LinearMap.id (LinearMap.prodMap A0.mulVecLin LinearMap.id)
    let U : Module.End ℝ (ℝ × (Fin m → ℝ) × Sym m) :=
      { toFun := fun v ↦ (v.1, v.2.1, v.2.2 + W (A0⁻¹ *ᵥ v.2.1))
        map_add' := fun _ _ ↦ Prod.ext rfl (Prod.ext rfl (by
          simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add, map_add]; abel))
        map_smul' := fun _ _ ↦ Prod.ext rfl (Prod.ext rfl (by
          simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul, map_smul, smul_add,
            RingHom.id_apply])) }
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
  exact ⟨D, hD_fderiv, hD_det⟩
private lemma lintegral_Ioi_rpow_mul_exp {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a - 1) * Real.exp (-(c * t))) =
      ENNReal.ofReal (Real.Gamma a * c ^ (-a)) := by
  have h1 := ProbabilityTheory.lintegral_gammaPDF_eq_one ha hc
  have hcongr : ∀ t ∈ Set.Ioi (0 : ℝ), ProbabilityTheory.gammaPDF a c t =
      ENNReal.ofReal (c ^ a / Real.Gamma a) *
        ENNReal.ofReal (t ^ (a - 1) * Real.exp (-(c * t))) := fun t ht ↦ by
    rw [ProbabilityTheory.gammaPDF_of_nonneg (le_of_lt ht), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [← lintegral_add_compl _ measurableSet_Ici, setLIntegral_eq_zero measurableSet_Ici.compl
      fun t ht ↦ ProbabilityTheory.gammaPDF_of_neg (not_le.mp ht), add_zero,
    ← setLIntegral_congr Ioi_ae_eq_Ici, setLIntegral_congr_fun measurableSet_Ioi hcongr,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
  have hmul := congrArg (ENNReal.ofReal (Real.Gamma a * c ^ (-a)) * ·) h1
  rw [mul_one, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    show Real.Gamma a * c ^ (-a) * (c ^ a / Real.Gamma a) = 1 by
      rw [Real.rpow_neg hc.le]
      field_simp [(Real.Gamma_pos_of_pos ha).ne', (Real.rpow_pos_of_pos hc a).ne'],
    ENNReal.ofReal_one, one_mul] at hmul; exact hmul
private lemma lintegral_one_add_sum_sq_rpow (m : ℕ) :
    ∫⁻ y : Fin m → ℝ, ENNReal.ofReal ((1 + ∑ j : Fin m, y j ^ 2) ^ (-(m + 1 : ℝ) / 2)) =
      ENNReal.ofReal (Real.pi ^ (((m : ℝ) + 1) / 2) / Real.Gamma (((m : ℝ) + 1) / 2)) := by
  set a : ℝ := ((m : ℝ) + 1) / 2; have ha : 0 < a := by positivity
  have hpoint : ∀ y : Fin m → ℝ,
      ENNReal.ofReal ((1 + ∑ j : Fin m, y j ^ 2) ^ (-(m + 1 : ℝ) / 2)) =
        ENNReal.ofReal (Real.Gamma a)⁻¹ *
          ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a - 1) * Real.exp (-t) *
            Real.exp (-(t * ∑ j : Fin m, y j ^ 2))) := fun y ↦ by
    have hc : 0 < 1 + ∑ j : Fin m, y j ^ 2 := by
      have : 0 ≤ ∑ j : Fin m, y j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _; linarith
    have heq : (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a - 1) * Real.exp (-t) *
        Real.exp (-(t * ∑ j : Fin m, y j ^ 2)))) =
        ENNReal.ofReal (Real.Gamma a * (1 + ∑ j : Fin m, y j ^ 2) ^ (-a)) := by
      rw [← lintegral_Ioi_rpow_mul_exp ha hc]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      congr 1; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [heq, ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.Gamma_pos_of_pos ha).le)]
    congr 1; rw [← mul_assoc, inv_mul_cancel₀ (Real.Gamma_pos_of_pos ha).ne', one_mul]
    congr 1; simp only [a]; ring
  simp_rw [hpoint]
  have hmeas_F : Measurable fun p : (Fin m → ℝ) × ℝ ↦ ENNReal.ofReal (p.2 ^ (a - 1) *
      Real.exp (-p.2) * Real.exp (-(p.2 * ∑ j : Fin m, p.1 j ^ 2))) :=
    (((measurable_snd.pow_const _).mul (Real.measurable_exp.comp measurable_snd.neg)).mul
      (Real.measurable_exp.comp (measurable_snd.mul (Finset.measurable_sum _ fun j _ ↦
        ((measurable_pi_apply j).comp measurable_fst).pow_const 2)).neg)).ennreal_ofReal
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hmeas_F.aemeasurable]
  have hinner : ∀ t ∈ Set.Ioi (0 : ℝ),
      ∫⁻ y : Fin m → ℝ, ENNReal.ofReal (t ^ (a - 1) * Real.exp (-t) *
          Real.exp (-(t * ∑ j : Fin m, y j ^ 2))) =
        ENNReal.ofReal (Real.pi ^ ((m : ℝ) / 2)) *
          ENNReal.ofReal (t ^ ((1 : ℝ) / 2 - 1) * Real.exp (-(1 * t))) := fun t (ht0 : 0 < t) ↦ by
    have hsplit : ∀ y : Fin m → ℝ,
        ENNReal.ofReal (t ^ (a - 1) * Real.exp (-t) * Real.exp (-(t * ∑ j : Fin m, y j ^ 2))) =
          ENNReal.ofReal (t ^ (a - 1) * Real.exp (-t)) *
            ∏ j : Fin m, ENNReal.ofReal (Real.exp (-t * y j ^ 2)) := fun y ↦ by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _), ← Real.exp_sum,
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.exp_nonneg _))]
      congr 2; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact congrArg Real.exp (Finset.sum_congr rfl fun _ _ ↦ by ring)
    simp_rw [hsplit]
    have hprod := TauCeti.lintegral_fintype_prod_eq_prod (fun _ : Fin m ↦ (volume : Measure ℝ))
      (f := fun _ x ↦ ENNReal.ofReal (Real.exp (-t * x ^ 2)))
      fun _ ↦ (Real.measurable_exp.comp ((measurable_id.pow_const 2).const_mul (-t))).ennreal_ofReal
    have hgauss : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-t * x ^ 2)) =
        ENNReal.ofReal (Real.sqrt (Real.pi / t)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq ht0)
        (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _), integral_gaussian]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      show (volume : Measure (Fin m → ℝ)) = Measure.pi fun _ ↦ volume from rfl, hprod]
    simp_rw [hgauss, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.exp_nonneg _)),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg Real.pi_pos.le _)]
    congr 1; rw [one_mul, Real.sqrt_eq_rpow, Real.div_rpow Real.pi_pos.le ht0.le, div_pow,
      ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le,
      ← Real.rpow_mul ht0.le, show (1 : ℝ) / 2 * (m : ℝ) = (m : ℝ) / 2 by ring,
      ← show t ^ (a - 1) / t ^ ((m : ℝ) / 2) = t ^ ((1 : ℝ) / 2 - 1) by
        rw [← Real.rpow_sub ht0]; congr 1; simp only [a]; ring]; ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_Ioi_rpow_mul_exp (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one,
    Real.Gamma_one_half_eq, Real.one_rpow, mul_one, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.Gamma_pos_of_pos ha).le),
    ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr (Real.Gamma_pos_of_pos ha).le)
      (Real.rpow_nonneg Real.pi_pos.le _))]
  congr 1; rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add Real.pi_pos, inv_mul_eq_div]
  congr 2; ring
private lemma householder_const_eq (m p : ℕ) :
    (Real.pi ^ (((m : ℝ) + 1) / 2) / Real.Gamma (((m : ℝ) + 1) / 2)) *
      ((2 : ℝ) ^ ((((m + 1 + p : ℝ) + 1) * (m : ℝ)) / 2) *
        multivariateGamma m (((m + 1 + p : ℝ) + 1) / 2)) /
      ((2 : ℝ) ^ ((m + 1 + p : ℝ) * ((m + 1 : ℕ) : ℝ) / 2) *
        multivariateGamma (m + 1) ((m + 1 + p : ℝ) / 2)) =
    2 ^ (((p : ℝ) - 1) / 2) * Real.Gamma (((m + 1 + p : ℝ) + 1) / 2) /
      (Real.Gamma ((m + 1 : ℝ) / 2) * Real.Gamma ((p : ℝ) + 1)) := by
  set n : ℝ := (m : ℝ) + 1 + p; have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hGprod : Real.Gamma ((n + 1) / 2) * (∏ i : Fin m, Real.Gamma (n / 2 - (i.val : ℝ) / 2)) =
      (∏ j : Fin m, Real.Gamma ((n + 1) / 2 - (j.val : ℝ) / 2)) *
        Real.Gamma (((p : ℝ) + 2) / 2) := by
    have h1 : ∏ k : Fin (m + 1), Real.Gamma ((n + 1) / 2 - (k.val : ℝ) / 2) =
        Real.Gamma ((n + 1) / 2) * ∏ i : Fin m, Real.Gamma (n / 2 - (i.val : ℝ) / 2) := by
      rw [Fin.prod_univ_succ]; simp only [Fin.val_zero, Nat.cast_zero, zero_div, sub_zero]
      congr 1; exact Finset.prod_congr rfl fun i _ ↦ congrArg Real.Gamma (by
        simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring)
    have h2 : ∏ k : Fin (m + 1), Real.Gamma ((n + 1) / 2 - (k.val : ℝ) / 2) =
        (∏ j : Fin m, Real.Gamma ((n + 1) / 2 - (j.val : ℝ) / 2)) *
          Real.Gamma (((p : ℝ) + 2) / 2) := by
      rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
      congr 2; simp only [n]; ring
    exact h1.symm.trans h2
  have hMG : Real.Gamma ((n + 1) / 2) * multivariateGamma (m + 1) (n / 2) =
      Real.pi ^ ((m : ℝ) / 2) * multivariateGamma m ((n + 1) / 2) *
        Real.Gamma (((p : ℝ) + 2) / 2) * Real.Gamma (((p : ℝ) + 1) / 2) := by
    rw [multivariateGamma_succ, multivariateGamma_def m (n / 2),
      multivariateGamma_def m ((n + 1) / 2),
      show n / 2 - (m : ℝ) / 2 = ((p : ℝ) + 1) / 2 by simp only [n]; ring]
    linear_combination Real.pi ^ ((m : ℝ) / 2) * Real.pi ^ ((m : ℝ) * ((m : ℝ) - 1) / 4) *
      Real.Gamma (((p : ℝ) + 1) / 2) * hGprod
  have hdup : Real.Gamma (((p : ℝ) + 1) / 2) * Real.Gamma (((p : ℝ) + 2) / 2) =
      Real.Gamma ((p : ℝ) + 1) * (2 : ℝ) ^ (-(p : ℝ)) * Real.sqrt Real.pi := by
    have h := Real.Gamma_mul_Gamma_add_half (((p : ℝ) + 1) / 2)
    rw [show ((p : ℝ) + 1) / 2 + 1 / 2 = ((p : ℝ) + 2) / 2 by ring,
      show 2 * (((p : ℝ) + 1) / 2) = (p : ℝ) + 1 by ring,
      show 1 - ((p : ℝ) + 1) = -(p : ℝ) by ring] at h; exact h
  have hMG_ratio : multivariateGamma m ((n + 1) / 2) / multivariateGamma (m + 1) (n / 2) =
      Real.Gamma ((n + 1) / 2) / (Real.pi ^ ((m : ℝ) / 2) * Real.Gamma ((p : ℝ) + 1) *
        (2 : ℝ) ^ (-(p : ℝ)) * Real.sqrt Real.pi) := by
    rw [div_eq_div_iff (multivariateGamma_pos (by simp only [n]; push_cast; linarith)).ne'
      (by positivity)]
    linear_combination -hMG - Real.pi ^ ((m : ℝ) / 2) * multivariateGamma m ((n + 1) / 2) * hdup
  have halg : ∀ a b c d e f g : ℝ, b ≠ 0 → c ≠ 0 → d ≠ 0 → e ≠ 0 → f ≠ 0 →
      (c * d / b) * (a * e) * (g / (c * f * e * d)) = a * g / (b * f) :=
    fun _ _ _ _ _ _ _ hb hc hd he hf ↦ by field_simp [hb, hc, hd, he, hf]
  rw [show (Real.pi ^ (((m : ℝ) + 1) / 2) / Real.Gamma (((m : ℝ) + 1) / 2)) *
        ((2 : ℝ) ^ ((n + 1) * (m : ℝ) / 2) * multivariateGamma m ((n + 1) / 2)) /
        ((2 : ℝ) ^ (n * ((m + 1 : ℕ) : ℝ) / 2) * multivariateGamma (m + 1) (n / 2)) =
      (Real.pi ^ (((m : ℝ) + 1) / 2) / Real.Gamma (((m : ℝ) + 1) / 2)) *
        ((2 : ℝ) ^ ((n + 1) * (m : ℝ) / 2) / (2 : ℝ) ^ (n * ((m + 1 : ℕ) : ℝ) / 2)) *
        (multivariateGamma m ((n + 1) / 2) / multivariateGamma (m + 1) (n / 2)) by ring,
    show Real.pi ^ (((m : ℝ) + 1) / 2) = Real.pi ^ ((m : ℝ) / 2) * Real.sqrt Real.pi by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]; congr 1; ring,
    show (2 : ℝ) ^ ((n + 1) * (m : ℝ) / 2) / (2 : ℝ) ^ (n * ((m + 1 : ℕ) : ℝ) / 2) =
      (2 : ℝ) ^ ((((p : ℝ) - 1) / 2) + (-(p : ℝ))) by
      rw [← Real.rpow_sub two_pos]; congr 1; simp only [n]; push_cast; ring,
    Real.rpow_add two_pos, hMG_ratio]
  exact halg _ _ _ _ _ _ _ (Real.Gamma_pos_of_pos (by positivity)).ne'
    (Real.rpow_pos_of_pos Real.pi_pos _).ne' (Real.sqrt_pos.mpr Real.pi_pos).ne'
    (Real.rpow_pos_of_pos two_pos _).ne' (Real.Gamma_pos_of_pos (by positivity)).ne'
private lemma lintegral_householder_pullback {m : ℕ} (n : ℝ) (hn1 : ((m + 1 : ℕ) : ℝ) - 1 < n)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ W : Sym (m + 1), g (wishartMinEigenvalue W) ∂(nonsingularWishartMeasure n 1) =
      ∫⁻ q in householderDomain m, ENNReal.ofReal (((q.2.2 : Mat m) - q.1 • 1).det *
          (1 + ∑ j : Fin m, q.2.1 j ^ 2) ^ (-(m + 1 : ℝ) / 2)) *
        (g q.1 * nonsingularWishartPDF n 1 (householderChart q))
        ∂(volume.prod (volume.prod (symmetricLebesgue m))) := by
  classical
  set S := symmSplitEquiv m '' householderDomain m
  have hS_meas : MeasurableSet S :=
    (symmSplitEquiv m).toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr
      (measurableSet_householderDomain m)
  set Ψ := householderChart (m := m) ∘ (symmSplitEquiv m).symm
  have hΨ_img : Ψ '' S = householderChart '' householderDomain m := by
    ext A; simp only [Set.mem_image, Ψ, S, Function.comp_apply]
    exact ⟨fun ⟨_, ⟨q, hq, rfl⟩, hA⟩ ↦ ⟨q, hq, by simpa using hA⟩,
      fun ⟨q, hq, hA⟩ ↦ ⟨symmSplitEquiv m q, ⟨q, hq, rfl⟩, by simpa using hA⟩⟩
  have hΨ_inj : Set.InjOn Ψ S := by
    rintro _ ⟨q1, hq1, rfl⟩ _ ⟨q2, hq2, rfl⟩ heq
    simp only [Ψ, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] at heq
    rw [injOn_householderChart m hq1 hq2 heq]
  have hlhs : ∫⁻ W : Sym (m + 1), g (wishartMinEigenvalue W) ∂(nonsingularWishartMeasure n 1) =
      ∫⁻ W in Ψ '' S, g (wishartMinEigenvalue W) * nonsingularWishartPDF n 1 W
        ∂symmetricLebesgue (m + 1) := by
    rw [nonsingularWishartMeasure_of_posDef Matrix.PosDef.one hn1]
    have hwd := lintegral_withDensity_eq_lintegral_mul (symmetricLebesgue (m + 1))
      (measurable_nonsingularWishartPDF n 1) (hg.comp (measurable_wishartMinEigenvalue (m + 1)))
    have hwd' : (∫⁻ W : Sym (m + 1), g (wishartMinEigenvalue W)
          ∂(symmetricLebesgue (m + 1)).withDensity (nonsingularWishartPDF n 1)) =
        ∫⁻ W : Sym (m + 1), g (wishartMinEigenvalue W) * nonsingularWishartPDF n 1 W
          ∂symmetricLebesgue (m + 1) := by
      simpa only [Pi.mul_apply, Function.comp_apply, mul_comm] using hwd
    have hae : (householderChart '' householderDomain m : Set _) =ᵐ[symmetricLebesgue (m + 1)]
        {W : Sym (m + 1) | (W : Mat (m + 1)).PosDef} :=
      MeasureTheory.ae_eq_set.mpr ⟨measure_mono_null (fun W ⟨⟨q, hq, hqW⟩, hnot⟩ ↦
        hnot (hqW ▸ householderChart_posDef hq)) measure_empty,
        symmetricLebesgue_posDef_diff_householderImage_eq_zero m⟩
    rw [hwd', ← lintegral_add_compl _ (measurableSet_posDefMatrix (m + 1)),
      setLIntegral_eq_zero (measurableSet_posDefMatrix (m + 1)).compl fun W hW ↦ by
        rw [nonsingularWishartPDF_of_not_posDef n 1 hW, mul_zero]; rfl, add_zero, hΨ_img]
    exact (setLIntegral_congr hae).symm
  choose f' hf' hdet' using fun (x : {x // x ∈ S}) ↦
    hasFDerivAt_householderChart_det ((symmSplitEquiv m).symm x.val) (by
      rcases x.property with ⟨q, hq, hqx⟩; rwa [← hqx, ContinuousLinearEquiv.symm_apply_apply])
  let Dmap x := if hx : x ∈ S then f' ⟨x, hx⟩ else 0
  have hDmap : ∀ x ∈ S, HasFDerivWithinAt Ψ (Dmap x) S x := fun x hx ↦ by
    simp only [Dmap, dite_eq_left hx]
    have h := hf' ⟨x, hx⟩; rw [ContinuousLinearEquiv.apply_symm_apply] at h
    exact h.hasFDerivWithinAt
  have hme : MeasurableEmbedding (symmSplitEquiv m) :=
    (symmSplitEquiv m).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [hlhs, MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
      (μ := symmetricLebesgue (m + 1)) hS_meas hDmap hΨ_inj,
    ← (measurePreserving_symmSplitEquiv m).map_eq, Measure.restrict_map hme.measurable hS_meas,
    hme.lintegral_map, show (symmSplitEquiv m) ⁻¹' S = householderDomain m by ext q; simp [S]]
  refine setLIntegral_congr_fun (measurableSet_householderDomain m) fun q hq ↦ ?_
  have hqS : symmSplitEquiv m q ∈ S := ⟨q, hq, rfl⟩
  have hd := hdet' ⟨symmSplitEquiv m q, hqS⟩
  simp only [Dmap, dite_eq_left hqS, Ψ, Function.comp_apply,
    ContinuousLinearEquiv.symm_apply_apply] at hd ⊢
  rw [hd, (householderChart_sub_posSemidef_and_ker hq).1]

private lemma householder_integrand_eq {m p : ℕ} (g : ℝ → ℝ≥0∞)
    {q : ℝ × (Fin m → ℝ) × Sym m} (hq : q ∈ householderDomain m) :
    let n : ℝ := (m : ℝ) + 1 + p
    let C1 : ℝ := (2 : ℝ) ^ (n * ((m + 1 : ℕ) : ℝ) / 2) * multivariateGamma (m + 1) (n / 2)
    let C2 : ℝ := (2 : ℝ) ^ ((n + 1) * (m : ℝ) / 2) * multivariateGamma m ((n + 1) / 2)
    ENNReal.ofReal (((q.2.2 : Mat m) - q.1 • 1).det *
        (1 + ∑ j : Fin m, q.2.1 j ^ 2) ^ (-(m + 1 : ℝ) / 2)) *
      (g q.1 * nonsingularWishartPDF n 1 (householderChart q)) =
    ENNReal.ofReal (C2 / C1) * (g q.1 * ENNReal.ofReal (q.1 ^ (((p : ℝ) - 1) / 2) *
      Real.exp (-q.1 / 2))) *
      (ENNReal.ofReal ((1 + ∑ j : Fin m, q.2.1 j ^ 2) ^ (-(m + 1 : ℝ) / 2)) *
        ({B : Sym m | ((B : Mat m) - q.1 • 1).PosDef}.indicator
          (fun B ↦ ENNReal.ofReal (((B : Mat m) - q.1 • 1).det / (B : Mat m).det)) q.2.2 *
          nonsingularWishartPDF (n + 1) 1 q.2.2)) := by
  intro n C1 C2; rcases q with ⟨lam, y, B⟩; rcases hq with ⟨hlam, hBlam⟩
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hC1 : 0 < C1 := mul_pos (Real.rpow_pos_of_pos two_pos _)
    (multivariateGamma_pos (by simp only [n]; push_cast; linarith))
  have hC2 : 0 < C2 := mul_pos (Real.rpow_pos_of_pos two_pos _)
    (multivariateGamma_pos (by simp only [n]; linarith))
  have hBpos := posDef_of_sub_smul_posDef hlam hBlam
  have hdetW : (householderChart (lam, y, B) : Mat (m + 1)).det = lam * (B : Mat m).det := by
    rw [coe_householderChart, Matrix.det_mul, Matrix.det_mul, det_diagBlockSym]
    have hq2 : (householderRefl y).det * (householderRefl y).det = 1 := by
      rw [← Matrix.det_mul, householderRefl_mul_self, Matrix.det_one]
    linear_combination (lam * (B : Mat m).det) * hq2
  have htrW : (householderChart (lam, y, B) : Mat (m + 1)).trace = lam + (B : Mat m).trace := by
    rw [coe_householderChart, Matrix.trace_mul_cycle, householderRefl_mul_self,
      Matrix.one_mul, trace_diagBlockSym]
  rw [Set.indicator_of_mem (show B ∈ {B : Sym m | ((B : Mat m) - lam • 1).PosDef} from hBlam)]
  simp only [nonsingularWishartPDF_of_posDef n 1 (householderChart_posDef ⟨hlam, hBlam⟩),
    nonsingularWishartPDF_of_posDef (n + 1) 1 hBpos, inv_one, Matrix.one_mul,
    Matrix.det_one, Real.one_rpow, mul_one, hdetW, htrW]
  have h1y : 0 < 1 + ∑ j : Fin m, y j ^ 2 := by
    have : 0 ≤ ∑ j : Fin m, y j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _; linarith
  rw [show (n - ((m + 1 : ℕ) : ℝ) - 1) / 2 = ((p : ℝ) - 1) / 2 by simp only [n]; push_cast; ring,
    show (n + 1 - (m : ℝ) - 1) / 2 = ((p : ℝ) - 1) / 2 + 1 by simp only [n]; ring,
    Real.mul_rpow hlam.le hBpos.det_pos.le, Real.rpow_add hBpos.det_pos, Real.rpow_one,
    show -(lam + (B : Mat m).trace) / 2 = -lam / 2 + -(B : Mat m).trace / 2 by ring, Real.exp_add]
  have hr1 : ∀ a b c : ℝ≥0∞, a * (b * c) = b * (a * c) := fun _ _ _ ↦ by ring
  have hr2 : ∀ a b c d e f : ℝ≥0∞, a * (b * c) * (d * (e * f)) = b * (a * c * d * e * f) :=
    fun _ _ _ _ _ _ ↦ by ring
  rw [hr1, hr2]; congr 1
  have hnn1 : 0 ≤ lam ^ (((p : ℝ) - 1) / 2) * Real.exp (-lam / 2) :=
    mul_nonneg (Real.rpow_nonneg hlam.le _) (Real.exp_nonneg _)
  have hnn2 : 0 ≤ (1 + ∑ j : Fin m, y j ^ 2) ^ (-(m + 1 : ℝ) / 2) := Real.rpow_nonneg h1y.le _
  rw [← ENNReal.ofReal_mul (mul_nonneg hBlam.det_pos.le hnn2),
    ← ENNReal.ofReal_mul (div_nonneg hC2.le hC1.le),
    ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg hC2.le hC1.le) hnn1),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (div_nonneg hC2.le hC1.le) hnn1) hnn2),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hC2.le hC1.le) hnn1)
      hnn2) (div_nonneg hBlam.det_pos.le hBpos.det_pos.le))]
  have halg : ∀ a b c d e f1 f2 g1 g2 : ℝ, b ≠ 0 → c ≠ 0 → d ≠ 0 →
      (a * e) * (f1 * g1 * (f2 * g2) / c) =
        (b / c) * (f1 * f2) * e * (a / d) * (g1 * d * g2 / b) :=
    fun _ _ _ _ _ _ _ _ _ hb hc hd ↦ by field_simp [hb, hc, hd]
  exact congrArg ENNReal.ofReal (halg ((B : Mat m) - lam • 1).det C2 C1 (B : Mat m).det
    ((1 + ∑ j : Fin m, y j ^ 2) ^ (-(m + 1 : ℝ) / 2)) (lam ^ (((p : ℝ) - 1) / 2))
    (Real.exp (-lam / 2)) ((B : Mat m).det ^ (((p : ℝ) - 1) / 2))
    (Real.exp (-(B : Mat m).trace / 2)) hC2.ne' hC1.ne' hBpos.det_pos.ne')

private lemma measurable_det_sub_div_det (m : ℕ) :
    Measurable fun q : ℝ × Sym m ↦
      {B : Sym m | ((B : Mat m) - q.1 • 1).PosDef}.indicator
        (fun B ↦ ENNReal.ofReal (((B : Mat m) - q.1 • 1).det / (B : Mat m).det)) q.2 := by
  have heq : (fun q : ℝ × Sym m ↦
        {B : Sym m | ((B : Mat m) - q.1 • 1).PosDef}.indicator
          (fun B ↦ ENNReal.ofReal (((B : Mat m) - q.1 • 1).det / (B : Mat m).det)) q.2) =
      {p : ℝ × Sym m | ((p.2 : Mat m) - p.1 • 1).PosDef}.indicator
        (fun p ↦ ENNReal.ofReal (((p.2 : Mat m) - p.1 • 1).det / (p.2 : Mat m).det)) := by
    funext ⟨lam, B⟩; by_cases h : ((B : Mat m) - lam • 1).PosDef <;> simp [h]
  have hopen : IsOpen {p : ℝ × Sym m | ((p.2 : Mat m) - p.1 • 1).PosDef} :=
    (isOpen_posDefMatrix m).preimage (continuous_snd.sub (continuous_fst.smul
      (continuous_const : Continuous fun _ ↦ (⟨1, Matrix.isHermitian_one⟩ : Sym m))))
  rw [heq]
  have hdet1 : Measurable fun p : ℝ × Sym m ↦ ((p.2 : Mat m) - p.1 • 1).det :=
    (Continuous.matrix_det continuous_id).measurable.comp
      ((continuous_subtypeVal.comp continuous_snd).sub
        (continuous_fst.smul continuous_const)).measurable
  exact ((hdet1.div ((Continuous.matrix_det continuous_id).measurable.comp
      (continuous_subtypeVal.comp continuous_snd).measurable)).ennreal_ofReal).indicator
    hopen.measurableSet
private lemma lintegral_householder_tonelli {m : ℕ} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) {H : ℝ → Sym m → ℝ≥0∞}
    (hH : Measurable (Function.uncurry H)) :
    ∫⁻ q : ℝ × (Fin m → ℝ) × Sym m,
        c * (Set.Ioi (0 : ℝ)).indicator f q.1 *
          (ENNReal.ofReal ((1 + ∑ j : Fin m, q.2.1 j ^ 2) ^ (-(m + 1 : ℝ) / 2)) * H q.1 q.2.2)
        ∂(volume.prod (volume.prod (symmetricLebesgue m))) =
      c * ENNReal.ofReal (Real.pi ^ (((m : ℝ) + 1) / 2) / Real.Gamma (((m : ℝ) + 1) / 2)) *
        ∫⁻ lam in Set.Ioi (0 : ℝ), f lam * ∫⁻ B, H lam B ∂symmetricLebesgue m := by
  have hmy : Measurable fun y : Fin m → ℝ ↦
      ENNReal.ofReal ((1 + ∑ j : Fin m, y j ^ 2) ^ (-(m + 1 : ℝ) / 2)) :=
    (((Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).pow_const 2).const_add 1).pow_const
      _).ennreal_ofReal
  have hmt : Measurable fun q : ℝ × (Fin m → ℝ) × Sym m ↦ c * (Set.Ioi (0 : ℝ)).indicator f q.1 *
      (ENNReal.ofReal ((1 + ∑ j : Fin m, q.2.1 j ^ 2) ^ (-(m + 1 : ℝ) / 2)) * H q.1 q.2.2) :=
    (measurable_const.mul ((hf.indicator measurableSet_Ioi).comp measurable_fst)).mul
      ((hmy.comp (measurable_fst.comp measurable_snd)).mul
        (hH.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  rw [lintegral_prod _ hmt.aemeasurable]
  have hin : ∀ lam : ℝ,
      ∫⁻ p2 : (Fin m → ℝ) × Sym m, c * (Set.Ioi (0 : ℝ)).indicator f lam *
          (ENNReal.ofReal ((1 + ∑ j : Fin m, p2.1 j ^ 2) ^ (-(m + 1 : ℝ) / 2)) * H lam p2.2)
          ∂(volume.prod (symmetricLebesgue m)) =
        (c * ENNReal.ofReal (Real.pi ^ (((m : ℝ) + 1) / 2) / Real.Gamma (((m : ℝ) + 1) / 2))) *
          ((Set.Ioi (0 : ℝ)).indicator f lam * ∫⁻ B, H lam B ∂symmetricLebesgue m) := fun lam ↦ by
    have hHl : Measurable (H lam) := hH.comp (measurable_const.prodMk measurable_id)
    have hpm : Measurable fun p2 : (Fin m → ℝ) × Sym m ↦
        ENNReal.ofReal ((1 + ∑ j : Fin m, p2.1 j ^ 2) ^ (-(m + 1 : ℝ) / 2)) * H lam p2.2 :=
      (hmy.comp measurable_fst).mul (hHl.comp measurable_snd)
    rw [lintegral_const_mul _ hpm, lintegral_prod_mul hmy.aemeasurable hHl.aemeasurable,
      lintegral_one_add_sum_sq_rpow m]; ring
  simp_rw [hin]
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top),
    ← lintegral_indicator measurableSet_Ioi]
  congr 1; exact lintegral_congr fun lam ↦ by by_cases h : lam ∈ Set.Ioi (0 : ℝ) <;> simp [h]

/-- **Exact Householder marginal formula for the smallest eigenvalue of a standard Wishart
matrix.** For any `m p : ℕ` and measurable `g : ℝ → ℝ≥0∞`, the Lebesgue integral of
`g (wishartMinEigenvalue W)` under `nonsingularWishartMeasure (m + 1 + p) 1` factors as an
explicit Gamma prefactor times a `λ > 0` integral against the `m × m` Wishart law
`nonsingularWishartMeasure (m + 1 + p + 1) 1`. -/
theorem lintegral_minEigenvalue_nonsingularWishartMeasure_eq {m p : ℕ}
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ W : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ),
        g (wishartMinEigenvalue W) ∂(nonsingularWishartMeasure (m + 1 + p : ℝ) 1) =
      ENNReal.ofReal (2 ^ (((p : ℝ) - 1) / 2) * Real.Gamma (((m + 1 + p : ℝ) + 1) / 2) /
        (Real.Gamma ((m + 1 : ℝ) / 2) * Real.Gamma ((p : ℝ) + 1))) *
      ∫⁻ lam in Set.Ioi (0 : ℝ),
        g lam * ENNReal.ofReal (lam ^ (((p : ℝ) - 1) / 2) * Real.exp (-lam / 2)) *
          ∫⁻ B in {B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
              ((B : Matrix (Fin m) (Fin m) ℝ) - lam • 1).PosDef},
            ENNReal.ofReal (((B : Matrix (Fin m) (Fin m) ℝ) - lam • 1).det /
              (B : Matrix (Fin m) (Fin m) ℝ).det)
            ∂(nonsingularWishartMeasure ((m + 1 + p : ℝ) + 1) 1) := by
  set n : ℝ := (m : ℝ) + 1 + p; have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hn1 : ((m + 1 : ℕ) : ℝ) - 1 < n := by simp only [n]; push_cast; linarith
  have hn2 : (m : ℝ) - 1 < n + 1 := by simp only [n]; linarith
  rw [lintegral_householder_pullback n hn1 hg]
  set C1 : ℝ := (2 : ℝ) ^ (n * ((m + 1 : ℕ) : ℝ) / 2) * multivariateGamma (m + 1) (n / 2)
  set C2 : ℝ := (2 : ℝ) ^ ((n + 1) * (m : ℝ) / 2) * multivariateGamma m ((n + 1) / 2)
  have hC1 : 0 < C1 := mul_pos (Real.rpow_pos_of_pos two_pos _)
    (multivariateGamma_pos (by simp only [n]; push_cast; linarith))
  have hC2 : 0 < C2 := mul_pos (Real.rpow_pos_of_pos two_pos _)
    (multivariateGamma_pos (by simp only [n]; linarith))
  let H : ℝ → Sym m → ℝ≥0∞ := fun lam B ↦ {B : Sym m | ((B : Mat m) - lam • 1).PosDef}.indicator
    (fun B ↦ ENNReal.ofReal (((B : Mat m) - lam • 1).det / (B : Mat m).det)) B *
    nonsingularWishartPDF (n + 1) 1 B
  have hH_meas : Measurable (Function.uncurry H) := (measurable_det_sub_div_det m).mul
    ((measurable_nonsingularWishartPDF (n + 1) 1).comp measurable_snd)
  let f : ℝ → ℝ≥0∞ := fun lam ↦
    g lam * ENNReal.ofReal (lam ^ (((p : ℝ) - 1) / 2) * Real.exp (-lam / 2))
  have hf_meas : Measurable f := hg.mul (((measurable_id.pow_const _).mul
    (Real.measurable_exp.comp (measurable_id.neg.div_const 2))).ennreal_ofReal)
  rw [setLIntegral_congr_fun (measurableSet_householderDomain m) (fun _ hq ↦
      householder_integrand_eq g hq), ← lintegral_indicator (measurableSet_householderDomain m)]
  have hind : ∀ q : ℝ × (Fin m → ℝ) × Sym m, (householderDomain m).indicator (fun q ↦
        ENNReal.ofReal (C2 / C1) * f q.1 *
          (ENNReal.ofReal ((1 + ∑ j : Fin m, q.2.1 j ^ 2) ^ (-(m + 1 : ℝ) / 2)) * H q.1 q.2.2)) q =
      ENNReal.ofReal (C2 / C1) * (Set.Ioi (0 : ℝ)).indicator f q.1 *
        (ENNReal.ofReal ((1 + ∑ j : Fin m, q.2.1 j ^ 2) ^ (-(m + 1 : ℝ) / 2)) * H q.1 q.2.2) := by
    rintro ⟨lam, y, B⟩; by_cases h1 : 0 < lam
    · by_cases h2 : ((B : Mat m) - lam • 1).PosDef <;> simp [householderDomain, h1, h2, H]
    · simp [householderDomain, h1]
  rw [lintegral_congr hind]
  rw [lintegral_householder_tonelli ENNReal.ofReal_ne_top hf_meas hH_meas,
    ← ENNReal.ofReal_mul (div_nonneg hC2.le hC1.le),
    show C2 / C1 * (Real.pi ^ (((m : ℝ) + 1) / 2) / Real.Gamma (((m : ℝ) + 1) / 2)) =
      2 ^ (((p : ℝ) - 1) / 2) * Real.Gamma ((n + 1) / 2) /
        (Real.Gamma (((m : ℝ) + 1) / 2) * Real.Gamma ((p : ℝ) + 1)) by
      rw [show C2 / C1 * (Real.pi ^ (((m : ℝ) + 1) / 2) / Real.Gamma (((m : ℝ) + 1) / 2)) =
        (Real.pi ^ (((m : ℝ) + 1) / 2) / Real.Gamma (((m : ℝ) + 1) / 2)) * C2 / C1 by ring]
      exact householder_const_eq m p]
  have hB : ∀ lam : ℝ, ∫⁻ B, H lam B ∂symmetricLebesgue m =
      ∫⁻ B in {B : Sym m | ((B : Mat m) - lam • 1).PosDef},
        ENNReal.ofReal (((B : Mat m) - lam • 1).det / (B : Mat m).det)
        ∂(nonsingularWishartMeasure (n + 1) 1) := fun lam ↦ by
    have hms : MeasurableSet {B : Sym m | ((B : Mat m) - lam • 1).PosDef} :=
      ((isOpen_posDefMatrix m).preimage (continuous_id.sub (continuous_const : Continuous fun _ ↦
        lam • (⟨1, Matrix.isHermitian_one⟩ : Sym m)))).measurableSet
    rw [nonsingularWishartMeasure_of_posDef Matrix.PosDef.one hn2, ← lintegral_indicator hms]
    exact (lintegral_congr fun B ↦ mul_comm _ _).trans (lintegral_withDensity_eq_lintegral_mul
      (symmetricLebesgue m) (measurable_nonsingularWishartPDF (n + 1) 1)
      ((measurable_det_sub_div_det m).comp
        ((measurable_const : Measurable fun _ : Sym m ↦ lam).prodMk measurable_id))).symm
  simp_rw [hB]; rfl
end HouseholderChart
end TauCeti.Probability
