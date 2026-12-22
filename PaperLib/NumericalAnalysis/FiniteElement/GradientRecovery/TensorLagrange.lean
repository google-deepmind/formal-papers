module

public import PaperLib.NumericalAnalysis.Approximation.Lagrange
public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Approximation

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Convex.Lipschitz
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Arbitrary-Degree Tensor-Product `Q_r` Lagrange Elements on Cartesian Hyperrectangles

Develops the univariate reference and global continuous piecewise degree-`r` Lagrange basis on
uniform interval partitions, its multidimensional Cartesian tensor-product `Q_r` extension on
hyperrectangles `openBox a b` in `EuclideanSpace ℝ (Fin d)`, global `H^1(Ω)` conformity via
Lipschitz regularity, measure-partition broken Sobolev norm decompositions, nodal `L^2` stability,
and scale-invariant global `H^1`–`L^2` inverse inequalities.

## Main declarations

* Univariate (`1D`): `FiniteElement.refNode1D`, `FiniteElement.refLagrangePoly`,
  `FiniteElement.refLebesgueConst`, `FiniteElement.uniformNode1D`, `FiniteElement.coarseKnot1D`,
  `FiniteElement.cellLagrangePoly1D`, `FiniteElement.globalLagrange1D`,
  `FiniteElement.globalLagrange1D_uniformNode1D`, `FiniteElement.globalLagrange1D_reproduce`,
  `FiniteElement.sum_abs_globalLagrange1D_le`,
  `FiniteElement.exists_lipschitzWith_globalLagrange1D`.
* Cartesian `Q_r` mesh & conformity: `FiniteElement.CartesianCellIdx`,
  `FiniteElement.CartesianNodeIdx`, `FiniteElement.cellLower`, `FiniteElement.cellUpper`,
  `FiniteElement.meshCell`, `FiniteElement.cartesianMeshSize`, `FiniteElement.closure_openBox`,
  `FiniteElement.volume_openBox_sdiff_iUnion_meshCell`,
  `FiniteElement.setIntegral_openBox_eq_sum_meshCell`,
  `FiniteElement.sobolevSeminorm_sq_eq_sum_meshCell`,
  `FiniteElement.cartesianNode`, `FiniteElement.tensorLagrangeBasis`,
  `FiniteElement.tensorLagrangeFun`, `FiniteElement.tensorLagrangeInterp`,
  `FiniteElement.cellCoordPoly`, `FiniteElement.tensorLagrangeToWkp`,
  `FiniteElement.restrictL_tensorLagrangeToWkp_eq_polyToWkp`,
  `FiniteElement.boxAffineMap_cartesianNode_unitCube`,
  `FiniteElement.tensorLagrangeFun_comp_boxAffineMap_cell`,
  `FiniteElement.tensorLagrangeInterp_comp_boxAffineMap_cell`.
* Stability & inverse inequality:
  `FiniteElement.sobolevSeminorm_zero_tensorLagrangeToWkp_le`,
  `FiniteElement.exists_tensorLagrange_inverse_ineq_const`.

## References

* Ferhat Sindy, Annalisa Buffa, Marco Picasso, *A Recovery-Based Error Indicator for Finite
  Difference Methods*, arXiv:2601.11308 (2026) (source licensed under CC BY 4.0).
-/
public section
noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal BigOperators NNReal Polynomial

namespace FiniteElement

/-! ### 1. Univariate Reference & Global Piecewise Degree-`r` Lagrange Basis -/
section Univariate

/-- Equispaced reference Lagrange node `m / r` on `[0, 1]` for `m : Fin (r + 1)`. -/
def refNode1D (r : ℕ) (m : Fin (r + 1)) : ℝ := (m.val : ℝ) / (r : ℝ)

theorem refNode1D_apply (r : ℕ) (m : Fin (r + 1)) : refNode1D r m = (m.val : ℝ) / (r : ℝ) := by rfl

@[simp, grind =]
theorem refNode1D_zero (r : ℕ) : refNode1D r 0 = 0 := by simp [refNode1D_apply]

@[simp, grind =]
theorem refNode1D_last {r : ℕ} (hr : 1 ≤ r) : refNode1D r (Fin.last r) = 1 := by
  simp [refNode1D_apply, div_self (Nat.cast_ne_zero.mpr (by omega) : (r : ℝ) ≠ 0)]

theorem refNode1D_mem_Icc (r : ℕ) (m : Fin (r + 1)) : refNode1D r m ∈ Set.Icc (0 : ℝ) 1 := by
  rw [refNode1D_apply]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · exact ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_pos.mpr hr).le,
      (div_le_one (Nat.cast_pos.mpr hr)).mpr (by exact_mod_cast Nat.le_of_lt_succ m.isLt)⟩

theorem strictMono_refNode1D (r : ℕ) : StrictMono (refNode1D r) := fun i j hij ↦ by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact absurd (Fin.ext (by omega) : i = j) hij.ne
  · exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (Nat.cast_pos.mpr hr)

theorem injective_refNode1D (r : ℕ) : Function.Injective (refNode1D r) :=
  (strictMono_refNode1D r).injective

/-- Reference Lagrange basis polynomial `ℓ_{r, m}` on `[0, 1]` attached to `refNode1D r`. -/
def refLagrangePoly (r : ℕ) (m : Fin (r + 1)) : ℝ[X] :=
  Lagrange.basis Finset.univ (refNode1D r) m

theorem refLagrangePoly_def (r : ℕ) (m : Fin (r + 1)) :
    refLagrangePoly r m = Lagrange.basis Finset.univ (refNode1D r) m := by rfl

theorem refLagrangePoly_mem_degreeLE (r : ℕ) (m : Fin (r + 1)) :
    refLagrangePoly r m ∈ Polynomial.degreeLE ℝ r := by
  rw [refLagrangePoly_def, Polynomial.mem_degreeLE,
    Lagrange.degree_basis (injective_refNode1D r).injOn (Finset.mem_univ m),
    Finset.card_univ, Fintype.card_fin]
  simp

@[simp, grind =]
theorem eval_refLagrangePoly_refNode1D (r : ℕ) (m q : Fin (r + 1)) :
    (refLagrangePoly r m).eval (refNode1D r q) = if m = q then 1 else 0 := by
  rw [refLagrangePoly_def]
  by_cases h : m = q
  · subst h; rw [Lagrange.eval_basis_self (injective_refNode1D r).injOn (Finset.mem_univ m)]; simp
  · rw [Lagrange.eval_basis_of_ne h (Finset.mem_univ q)]; simp [h]

@[simp, grind =]
theorem eval_refLagrangePoly_zero (r : ℕ) (m : Fin (r + 1)) :
    (refLagrangePoly r m).eval 0 = if m = 0 then 1 else 0 := by
  simpa only [refNode1D_zero] using eval_refLagrangePoly_refNode1D r m 0

@[simp, grind =]
theorem eval_refLagrangePoly_one {r : ℕ} (hr : 1 ≤ r) (m : Fin (r + 1)) :
    (refLagrangePoly r m).eval 1 = if m = Fin.last r then 1 else 0 := by
  simpa only [refNode1D_last hr] using eval_refLagrangePoly_refNode1D r m (Fin.last r)

theorem sum_refLagrangePoly (r : ℕ) : ∑ m : Fin (r + 1), refLagrangePoly r m = 1 := by
  simpa only [refLagrangePoly_def] using
    Lagrange.sum_basis (injective_refNode1D r).injOn Finset.univ_nonempty

theorem sum_eval_refLagrangePoly (r : ℕ) (t : ℝ) :
    ∑ m : Fin (r + 1), (refLagrangePoly r m).eval t = 1 := by
  rw [← Polynomial.eval_finsetSum, sum_refLagrangePoly, Polynomial.eval_one]

theorem refLagrangePoly_reproduce {r : ℕ} {q : ℝ[X]} (hq : q ∈ Polynomial.degreeLE ℝ r) (t : ℝ) :
    ∑ m : Fin (r + 1), q.eval (refNode1D r m) * (refLagrangePoly r m).eval t = q.eval t := by
  have hdeg : q.degree < (Finset.univ : Finset (Fin (r + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Polynomial.mem_degreeLT.mp ((Polynomial.degreeLT_succ_eq_degreeLE (R := ℝ)).symm ▸ hq)
  simpa [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, refLagrangePoly_def] using
    congrArg (Polynomial.eval t) (Lagrange.eq_interpolate (injective_refNode1D r).injOn hdeg).symm

/-- Reference univariate Lebesgue constant `Λ_r` on `[0, 1]` for equispaced nodes `refNode1D r`. -/
def refLebesgueConst (r : ℕ) : ℝ := Lagrange.lebesgueConstant 0 1 (refNode1D r)

theorem refLebesgueConst_def (r : ℕ) :
    refLebesgueConst r = Lagrange.lebesgueConstant 0 1 (refNode1D r) := by rfl

theorem one_le_refLebesgueConst (r : ℕ) : 1 ≤ refLebesgueConst r :=
  Lagrange.one_le_lebesgueConstant (refNode1D_mem_Icc r) (injective_refNode1D r)

theorem refLebesgueConst_pos (r : ℕ) : 0 < refLebesgueConst r :=
  lt_of_lt_of_le zero_lt_one (one_le_refLebesgueConst r)

theorem sum_abs_eval_refLagrangePoly_le (r : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∑ m : Fin (r + 1), |(refLagrangePoly r m).eval t| ≤ refLebesgueConst r := by
  have hfun : ∑ m : Fin (r + 1), |(refLagrangePoly r m).eval t| =
      Lagrange.lebesgueFunction 0 1 (refNode1D r) ⟨t, ht⟩ := by
    rw [Lagrange.lebesgueFunction_apply]; simp [refLagrangePoly_def]
  rw [hfun, refLebesgueConst_def, Lagrange.lebesgueConstant_def]
  exact (le_abs_self _).trans <| by
    simpa [Real.norm_eq_abs] using
      ContinuousMap.norm_coe_le_norm (Lagrange.lebesgueFunction 0 1 (refNode1D r)) ⟨t, ht⟩

/-- Global uniform Lagrange interpolation node `x_j = a + (j / (r * M)) * (b - a)` on `[a, b]`. -/
def uniformNode1D (a b : ℝ) (M r : ℕ) (j : Fin (r * M + 1)) : ℝ :=
  a + ((j.val : ℝ) / ((r * M : ℕ) : ℝ)) * (b - a)

theorem uniformNode1D_apply (a b : ℝ) (M r : ℕ) (j : Fin (r * M + 1)) :
    uniformNode1D a b M r j = a + ((j.val : ℝ) / ((r * M : ℕ) : ℝ)) * (b - a) := by rfl

@[simp, grind =]
theorem uniformNode1D_zero (a b : ℝ) (M r : ℕ) : uniformNode1D a b M r 0 = a := by
  simp [uniformNode1D_apply]

@[simp, grind =]
theorem uniformNode1D_last (a b : ℝ) {M r : ℕ} (hM : 1 ≤ M) (hr : 1 ≤ r) :
    uniformNode1D a b M r (Fin.last (r * M)) = b := by
  rw [uniformNode1D_apply, Fin.val_last,
    div_self (Nat.cast_ne_zero.mpr (Nat.mul_pos hr hM).ne')]; ring

theorem uniformNode1D_mem_Icc {a b : ℝ} (hab : a ≤ b) (M r : ℕ) (j : Fin (r * M + 1)) :
    uniformNode1D a b M r j ∈ Set.Icc a b := by
  rw [uniformNode1D_apply]
  rcases Nat.eq_zero_or_pos (r * M) with h0 | hpos
  · simp [h0, hab]
  · have hr_pos : (0 : ℝ) < (r * M : ℕ) := Nat.cast_pos.mpr hpos
    have hfrac_nn : 0 ≤ (j.val : ℝ) / (r * M : ℕ) := div_nonneg (Nat.cast_nonneg _) hr_pos.le
    have hfrac_le : (j.val : ℝ) / (r * M : ℕ) ≤ 1 :=
      (div_le_one hr_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ j.isLt)
    exact ⟨by nlinarith [sub_nonneg.mpr hab], by nlinarith [sub_nonneg.mpr hab]⟩

theorem strictMono_uniformNode1D {a b : ℝ} (hab : a < b) (M r : ℕ) :
    StrictMono (uniformNode1D a b M r) := fun i j hij ↦ by
  rcases Nat.eq_zero_or_pos (r * M) with h0 | hpos
  · exact absurd (Fin.ext (by omega) : i = j) hij.ne
  · have := div_lt_div_of_pos_right (Nat.cast_lt (α := ℝ).mpr hij) (Nat.cast_pos (α := ℝ).mpr hpos)
    simp only [uniformNode1D_apply]; nlinarith

theorem injective_uniformNode1D {a b : ℝ} (hab : a < b) (M r : ℕ) :
    Function.Injective (uniformNode1D a b M r) := (strictMono_uniformNode1D hab M r).injective

/-- Coarse cell endpoint `y_e = a + (e / M) * (b - a)` on `[a, b]` for `e : Fin (M + 1)`. -/
def coarseKnot1D (a b : ℝ) (M : ℕ) (e : Fin (M + 1)) : ℝ :=
  a + ((e.val : ℝ) / (M : ℝ)) * (b - a)

theorem coarseKnot1D_apply (a b : ℝ) (M : ℕ) (e : Fin (M + 1)) :
    coarseKnot1D a b M e = a + ((e.val : ℝ) / (M : ℝ)) * (b - a) := by rfl

@[simp, grind =]
theorem coarseKnot1D_zero (a b : ℝ) (M : ℕ) : coarseKnot1D a b M 0 = a := by
  simp [coarseKnot1D_apply]

@[simp, grind =]
theorem coarseKnot1D_last (a b : ℝ) {M : ℕ} (hM : 1 ≤ M) :
    coarseKnot1D a b M (Fin.last M) = b := by
  simp [coarseKnot1D_apply, div_self (Nat.cast_ne_zero.mpr (by omega) : (M : ℝ) ≠ 0)]

theorem coarseKnot1D_mem_Icc {a b : ℝ} (hab : a ≤ b) (M : ℕ) (e : Fin (M + 1)) :
    coarseKnot1D a b M e ∈ Set.Icc a b := by
  simpa only [uniformNode1D_apply, coarseKnot1D_apply, Fin.val_cast, Nat.one_mul] using
    uniformNode1D_mem_Icc hab M 1 (e.cast (by ring))

theorem coarseKnot1D_succ_sub_castSucc (a b : ℝ) (M : ℕ) (e : Fin M) :
    coarseKnot1D a b M e.succ - coarseKnot1D a b M e.castSucc = (b - a) / (M : ℝ) := by
  simp only [coarseKnot1D_apply, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring

theorem strictMono_coarseKnot1D {a b : ℝ} (hab : a < b) (M : ℕ) :
    StrictMono (coarseKnot1D a b M) := fun i j hij ↦ by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact absurd (Fin.ext (by omega) : i = j) hij.ne
  · have := div_lt_div_of_pos_right (Nat.cast_lt (α := ℝ).mpr hij) (Nat.cast_pos (α := ℝ).mpr hM)
    simp only [coarseKnot1D_apply]; nlinarith

theorem mono_coarseKnot1D {a b : ℝ} (hab : a ≤ b) (M : ℕ) :
    Monotone (coarseKnot1D a b M) := by
  rcases lt_or_eq_of_le hab with hlt | rfl
  · exact (strictMono_coarseKnot1D hlt M).monotone
  · intro _ _ _; simp [coarseKnot1D_apply]

private lemma cell_sub_lt {r e j : ℕ} (h : r * e ≤ j ∧ j ≤ r * (e + 1)) : j - r * e < r + 1 := by
  have h2 := h.2; rw [Nat.mul_succ] at h2; omega

private lemma uniformNode1D_cell_scale {a b : ℝ} (hab : a < b) {M r : ℕ} (hM : 1 ≤ M)
    (hr : 1 ≤ r) (e : Fin M) (m : Fin (r + 1)) :
    (uniformNode1D a b M r ⟨r * e.val + m.val, by nlinarith [e.isLt, m.isLt]⟩ -
        coarseKnot1D a b M e.castSucc) / ((b - a) / (M : ℝ)) = refNode1D r m := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [uniformNode1D_apply, coarseKnot1D_apply, Fin.val_castSucc, refNode1D_apply,
    Nat.cast_add, Nat.cast_mul]
  field_simp [hba, hM0, hr0]; ring

private lemma mem_iUnion_coarseCell_of_mem_Icc {a b : ℝ} {M : ℕ} (hM : 1 ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ∃ e : Fin M, t ∈ Set.Icc (coarseKnot1D a b M e.castSucc) (coarseKnot1D a b M e.succ) := by
  classical
  let S : Finset (Fin M) := Finset.univ.filter fun e : Fin M ↦ coarseKnot1D a b M e.castSucc ≤ t
  have h0_mem : (⟨0, hM⟩ : Fin M) ∈ S := by simp [S, coarseKnot1D_apply, ht.1]
  let e : Fin M := S.max' ⟨⟨0, hM⟩, h0_mem⟩
  refine ⟨e, (Finset.mem_filter.mp (Finset.max'_mem S ⟨⟨0, hM⟩, h0_mem⟩)).2, ?_⟩
  by_cases hlast : e.val + 1 = M
  · have he_last : e.succ = Fin.last M := Fin.ext hlast
    rw [he_last, coarseKnot1D_last a b hM]; exact ht.2
  · let e' : Fin M := ⟨e.val + 1, Nat.lt_of_le_of_ne e.isLt hlast⟩
    have he'_not : e' ∉ S := fun hm ↦ not_le_of_gt (Nat.lt_succ_self e.val) (Finset.le_max' S e' hm)
    exact (show e'.castSucc = e.succ from rfl) ▸ (by simpa [S] using he'_not : t < _).le

/-- Local polynomial on cell `e : Fin M` agreeing with the `j`-th global degree-`r` Lagrange
basis function on `[coarseKnot1D a b M e.castSucc, coarseKnot1D a b M e.succ]`. -/
def cellLagrangePoly1D (a b : ℝ) (M r : ℕ) (e : Fin M) (j : Fin (r * M + 1)) : ℝ[X] :=
  if h : r * e.val ≤ j.val ∧ j.val ≤ r * (e.val + 1) then
    (refLagrangePoly r ⟨j.val - r * e.val, by have h2 := h.2; rw [Nat.mul_succ] at h2; omega⟩).comp
      (Polynomial.C (((b - a) / (M : ℝ))⁻¹) *
        (Polynomial.X - Polynomial.C (coarseKnot1D a b M e.castSucc)))
  else 0

theorem cellLagrangePoly1D_def (a b : ℝ) (M r : ℕ) (e : Fin M) (j : Fin (r * M + 1)) :
    cellLagrangePoly1D a b M r e j =
      if h : r * e.val ≤ j.val ∧ j.val ≤ r * (e.val + 1) then
        (refLagrangePoly r ⟨j.val - r * e.val,
            by have h2 := h.2; rw [Nat.mul_succ] at h2; omega⟩).comp
          (Polynomial.C (((b - a) / (M : ℝ))⁻¹) *
            (Polynomial.X - Polynomial.C (coarseKnot1D a b M e.castSucc)))
      else 0 := by rfl

theorem cellLagrangePoly1D_mem_degreeLE (a b : ℝ) (M r : ℕ) (e : Fin M)
    (j : Fin (r * M + 1)) : cellLagrangePoly1D a b M r e j ∈ Polynomial.degreeLE ℝ r := by
  rw [cellLagrangePoly1D_def]; split_ifs with h
  · have hq_deg : (Polynomial.C (((b - a) / (M : ℝ))⁻¹) *
        (Polynomial.X - Polynomial.C (coarseKnot1D a b M e.castSucc))).natDegree ≤ 1 :=
      (Polynomial.natDegree_mul_le (p := Polynomial.C (((b - a) / (M : ℝ))⁻¹))).trans <| by
        rw [Polynomial.natDegree_C, zero_add]
        exact Polynomial.natDegree_X_sub_C_le (coarseKnot1D a b M e.castSucc)
    have hp_deg : (refLagrangePoly r ⟨j.val - r * e.val, cell_sub_lt h⟩).natDegree ≤ r :=
      Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp
        (refLagrangePoly_mem_degreeLE r ⟨j.val - r * e.val, cell_sub_lt h⟩))
    exact Polynomial.mem_degreeLE.mpr
      (Polynomial.degree_le_of_natDegree_le (Polynomial.natDegree_comp_le.trans (by nlinarith)))
  · exact Submodule.zero_mem _

theorem eval_cellLagrangePoly1D (a b : ℝ) (M r : ℕ) (e : Fin M) (j : Fin (r * M + 1)) (t : ℝ) :
    (cellLagrangePoly1D a b M r e j).eval t =
      if h : r * e.val ≤ j.val ∧ j.val ≤ r * (e.val + 1) then
        (refLagrangePoly r ⟨j.val - r * e.val,
            by have h2 := h.2; rw [Nat.mul_succ] at h2; omega⟩).eval
          ((t - coarseKnot1D a b M e.castSucc) / ((b - a) / (M : ℝ)))
      else 0 := by
  rw [cellLagrangePoly1D_def]; split_ifs with h <;> simp [Polynomial.eval_comp, div_eq_inv_mul]

private lemma cellLagrangePoly1D_eq_of_mem_Icc {a b : ℝ} (hab : a < b) {M r : ℕ}
    (hr : 1 ≤ r) {e₁ e₂ : Fin M} (j : Fin (r * M + 1)) {t : ℝ}
    (ht₁ : t ∈ Set.Icc (coarseKnot1D a b M e₁.castSucc) (coarseKnot1D a b M e₁.succ))
    (ht₂ : t ∈ Set.Icc (coarseKnot1D a b M e₂.castSucc) (coarseKnot1D a b M e₂.succ)) :
    (cellLagrangePoly1D a b M r e₁ j).eval t = (cellLagrangePoly1D a b M r e₂ j).eval t := by
  wlog hle : e₁ ≤ e₂ generalizing e₁ e₂
  · exact (this ht₂ ht₁ (le_of_not_ge hle)).symm
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rfl
  · have hy_le : coarseKnot1D a b M e₁.succ ≤ coarseKnot1D a b M e₂.castSucc :=
      (strictMono_coarseKnot1D hab M).monotone hlt
    have ht_left : t = coarseKnot1D a b M e₁.succ := le_antisymm ht₁.2 (hy_le.trans ht₂.1)
    have ht_right : t = coarseKnot1D a b M e₂.castSucc := le_antisymm (ht₁.2.trans hy_le) ht₂.1
    have he₂_val : e₂.val = e₁.val + 1 := (congrArg Fin.val
      ((strictMono_coarseKnot1D hab M).injective (ht_left.symm.trans ht_right))).symm
    have hH_ne : (b - a) / (M : ℝ) ≠ 0 :=
      (div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (Nat.one_le_of_lt e₁.isLt))).ne'
    have hs1 : (t - coarseKnot1D a b M e₁.castSucc) / ((b - a) / (M : ℝ)) = 1 := by
      rw [ht_left, coarseKnot1D_succ_sub_castSucc, div_self hH_ne]
    have hs2 : (t - coarseKnot1D a b M e₂.castSucc) / ((b - a) / (M : ℝ)) = 0 := by
      rw [ht_right, sub_self, zero_div]
    rw [eval_cellLagrangePoly1D, eval_cellLagrangePoly1D, hs1, hs2]
    have hmul : r * (e₁.val + 1) = r * e₁.val + r := by ring
    by_cases hj : j.val = r * (e₁.val + 1)
    · have h1 : r * e₁.val ≤ j.val ∧ j.val ≤ r * (e₁.val + 1) := ⟨by nlinarith, hj.le⟩
      have h2 : r * e₂.val ≤ j.val ∧ j.val ≤ r * (e₂.val + 1) := by
        rw [he₂_val, hj]; exact ⟨le_rfl, by nlinarith⟩
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2),
        eval_refLagrangePoly_one hr, eval_refLagrangePoly_zero]
      simp [Fin.ext_iff, hj, hmul, he₂_val]
    · have hc1 : ∀ h : r * e₁.val ≤ j.val ∧ j.val ≤ r * (e₁.val + 1),
          (refLagrangePoly r ⟨j.val - r * e₁.val, cell_sub_lt h⟩).eval 1 = 0 := fun h ↦ by
        rw [eval_refLagrangePoly_one hr, ite_eq_right_of_eq_false]
        exact eq_false fun hfin ↦ hj (by
          have := congrArg Fin.val hfin; simp only [Fin.val_last] at this; omega)
      have hc2 : ∀ h : r * e₂.val ≤ j.val ∧ j.val ≤ r * (e₂.val + 1),
          (refLagrangePoly r ⟨j.val - r * e₂.val, cell_sub_lt h⟩).eval 0 = 0 := fun h ↦ by
        rw [eval_refLagrangePoly_zero, ite_eq_right_of_eq_false]
        exact eq_false fun hfin ↦ hj (by
          have h1 : r * e₂.val ≤ j.val := h.1
          have h0 : j.val - r * e₂.val = 0 := by simpa only [Fin.ext_iff, Fin.val_zero] using hfin
          have hj_eq : j.val = r * e₂.val := by omega
          rw [he₂_val] at hj_eq; exact hj_eq)
      by_cases h1 : r * e₁.val ≤ j.val ∧ j.val ≤ r * (e₁.val + 1) <;>
        by_cases h2 : r * e₂.val ≤ j.val ∧ j.val ≤ r * (e₂.val + 1) <;>
        simp [h1, h2, hc1, hc2]

private lemma clamp_mem_Icc {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    max a (min b t) ∈ Set.Icc a b := ⟨le_max_left a _, max_le hab (min_le_left b t)⟩

private lemma clamp_eq_self {a b t : ℝ} (ht : t ∈ Set.Icc a b) :
    max a (min b t) = t := by simp only [min_eq_right ht.2, max_eq_right ht.1]

private lemma lipschitzWith_clamp (a b : ℝ) :
    LipschitzWith 1 (fun t : ℝ ↦ max a (min b t)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff, min_def, max_def]
  constructor <;> split_ifs <;> linarith [le_abs_self (x - y), neg_abs_le (x - y)]

/-- Global continuous piecewise degree-`r` Lagrange basis function `φ_j : ℝ → ℝ` on `[a, b]`
with `M` uniform cells, extended constantly outside `[a, b]`. -/
def globalLagrange1D (a b : ℝ) (M r : ℕ) (j : Fin (r * M + 1)) (t : ℝ) : ℝ :=
  if h : a < b ∧ 1 ≤ M ∧ 1 ≤ r ∧
      ∃ e : Fin M, max a (min b t) ∈
        Set.Icc (coarseKnot1D a b M e.castSucc) (coarseKnot1D a b M e.succ) then
    (cellLagrangePoly1D a b M r h.2.2.2.choose j).eval (max a (min b t))
  else 0

theorem globalLagrange1D_def (a b : ℝ) (M r : ℕ) (j : Fin (r * M + 1)) (t : ℝ) :
    globalLagrange1D a b M r j t =
      if h : a < b ∧ 1 ≤ M ∧ 1 ≤ r ∧
          ∃ e : Fin M, max a (min b t) ∈
            Set.Icc (coarseKnot1D a b M e.castSucc) (coarseKnot1D a b M e.succ) then
        (cellLagrangePoly1D a b M r h.2.2.2.choose j).eval (max a (min b t))
      else 0 := by rfl

theorem globalLagrange1D_clamp {a b : ℝ} (hab : a ≤ b) (M r : ℕ) (j : Fin (r * M + 1)) (t : ℝ) :
    globalLagrange1D a b M r j (max a (min b t)) = globalLagrange1D a b M r j t := by
  simp only [globalLagrange1D_def, clamp_eq_self (clamp_mem_Icc hab t)]

theorem globalLagrange1D_eq_cellLagrangePoly1D {a b : ℝ} (hab : a < b) {M r : ℕ} (hM : 1 ≤ M)
    (hr : 1 ≤ r) (e : Fin M) (j : Fin (r * M + 1)) {t : ℝ}
    (ht : t ∈ Set.Icc (coarseKnot1D a b M e.castSucc) (coarseKnot1D a b M e.succ)) :
    globalLagrange1D a b M r j t = (cellLagrangePoly1D a b M r e j).eval t := by
  have hclamp : max a (min b t) = t := clamp_eq_self
    ⟨(coarseKnot1D_mem_Icc hab.le M e.castSucc).1.trans ht.1,
     ht.2.trans (coarseKnot1D_mem_Icc hab.le M e.succ).2⟩
  have hcond : a < b ∧ 1 ≤ M ∧ 1 ≤ r ∧
      ∃ e' : Fin M, t ∈ Set.Icc (coarseKnot1D a b M e'.castSucc) (coarseKnot1D a b M e'.succ) :=
    ⟨hab, hM, hr, ⟨e, ht⟩⟩
  rw [globalLagrange1D_def, hclamp, dite_eq_left_of_eq_true (eq_true hcond)]
  exact cellLagrangePoly1D_eq_of_mem_Icc hab hr j hcond.2.2.2.choose_spec ht

theorem globalLagrange1D_eq_on_cell {a b : ℝ} (hab : a < b) {M r : ℕ} (hM : 1 ≤ M)
    (hr : 1 ≤ r) (e : Fin M) (j : Fin (r * M + 1)) {t : ℝ}
    (ht : t ∈ Set.Icc (coarseKnot1D a b M e.castSucc) (coarseKnot1D a b M e.succ)) :
    globalLagrange1D a b M r j t =
      if h : r * e.val ≤ j.val ∧ j.val ≤ r * (e.val + 1) then
        (refLagrangePoly r ⟨j.val - r * e.val,
            by have h2 := h.2; rw [Nat.mul_succ] at h2; omega⟩).eval
          ((t - coarseKnot1D a b M e.castSucc) / ((b - a) / (M : ℝ)))
      else 0 := by
  rw [globalLagrange1D_eq_cellLagrangePoly1D hab hM hr e j ht, eval_cellLagrangePoly1D]

theorem globalLagrange1D_cellAffine {a b : ℝ} (hab : a < b) {M r : ℕ} (hM : 1 ≤ M)
    (hr : 1 ≤ r) (e : Fin M) (j : Fin (r * M + 1)) {xhat : ℝ} (hx : xhat ∈ Set.Icc (0 : ℝ) 1) :
    globalLagrange1D a b M r j (coarseKnot1D a b M e.castSucc + ((b - a) / (M : ℝ)) * xhat) =
      if h : r * e.val ≤ j.val ∧ j.val ≤ r * (e.val + 1) then
        (refLagrangePoly r ⟨j.val - r * e.val,
            by have h2 := h.2; rw [Nat.mul_succ] at h2; omega⟩).eval xhat
      else 0 := by
  have hH_pos : 0 < (b - a) / (M : ℝ) := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hM)
  have hsub := coarseKnot1D_succ_sub_castSucc a b M e
  have ht : coarseKnot1D a b M e.castSucc + ((b - a) / (M : ℝ)) * xhat ∈
      Set.Icc (coarseKnot1D a b M e.castSucc) (coarseKnot1D a b M e.succ) :=
    ⟨by nlinarith [hx.1], by linarith [mul_le_of_le_one_right hH_pos.le hx.2]⟩
  rw [globalLagrange1D_eq_on_cell hab hM hr e j ht, add_sub_cancel_left,
    mul_div_cancel_left₀ _ hH_pos.ne']

private lemma exists_cell_node_decomposition {M r : ℕ} (hM : 1 ≤ M) (hr : 1 ≤ r)
    (l : Fin (r * M + 1)) : ∃ (e : Fin M) (m : Fin (r + 1)), l.val = r * e.val + m.val := by
  by_cases hl : l.val = r * M
  · refine ⟨⟨M - 1, Nat.sub_lt hM zero_lt_one⟩, Fin.last r, ?_⟩
    simp only [Fin.val_last]; have : M - 1 + 1 = M := Nat.sub_add_cancel hM; nlinarith
  · have hlt : l.val < r * M := lt_of_le_of_ne (Nat.le_of_lt_succ l.isLt) hl
    exact ⟨⟨l.val / r, Nat.div_lt_of_lt_mul (by nlinarith)⟩,
      ⟨l.val % r, Nat.lt_succ_of_lt (Nat.mod_lt l.val hr)⟩, (Nat.div_add_mod l.val r).symm⟩

@[simp, grind =]
theorem globalLagrange1D_uniformNode1D {a b : ℝ} (hab : a < b) {M r : ℕ} (hM : 1 ≤ M)
    (hr : 1 ≤ r) (j l : Fin (r * M + 1)) :
    globalLagrange1D a b M r j (uniformNode1D a b M r l) = if j = l then 1 else 0 := by
  obtain ⟨e, m, hl_eq⟩ := exists_cell_node_decomposition hM hr l
  have hH_ne : (b - a) / (M : ℝ) ≠ 0 := (div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hM)).ne'
  have hnode : uniformNode1D a b M r l =
      coarseKnot1D a b M e.castSucc + ((b - a) / (M : ℝ)) * refNode1D r m := by
    have hl_fin : l = ⟨r * e.val + m.val, by nlinarith [e.isLt, m.isLt]⟩ := Fin.ext hl_eq
    rw [hl_fin, ← uniformNode1D_cell_scale hab hM hr e m, mul_div_cancel₀ _ hH_ne, add_sub_cancel]
  rw [hnode, globalLagrange1D_cellAffine hab hM hr e j (refNode1D_mem_Icc r m)]
  split_ifs with h1 hjl hjl
  · rw [eval_refLagrangePoly_refNode1D]; simp [hjl, hl_eq]
  · rw [eval_refLagrangePoly_refNode1D]
    have hne : (⟨j.val - r * e.val, cell_sub_lt h1⟩ : Fin (r + 1)) ≠ m := fun hfin ↦
      hjl (Fin.ext (by have := congrArg Fin.val hfin; simp at this; omega))
    simp [hne]
  · exfalso; apply h1; rw [hjl, hl_eq]; exact ⟨le_self_add, by nlinarith [m.isLt]⟩
  · rfl

private lemma sum_cell_nbij {M r : ℕ} (e : Fin M) (G : Fin (r * M + 1) → ℝ)
    (hG : ∀ j, ¬ (r * e.val ≤ j.val ∧ j.val ≤ r * (e.val + 1)) → G j = 0) :
    ∑ j : Fin (r * M + 1), G j =
      ∑ m : Fin (r + 1), G ⟨r * e.val + m.val, by nlinarith [e.isLt, m.isLt]⟩ := by
  let S : Finset (Fin (r * M + 1)) :=
    Finset.univ.filter fun j ↦ r * e.val ≤ j.val ∧ j.val ≤ r * (e.val + 1)
  have hsub : ∑ j : Fin (r * M + 1), G j = ∑ j ∈ S, G j :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦
      hG j (by simpa [S] using hj)).symm
  rw [hsub]; symm
  let f : Fin (r + 1) → Fin (r * M + 1) :=
      fun m ↦ ⟨r * e.val + m.val, by nlinarith [e.isLt, m.isLt]⟩
  refine Finset.sum_nbij' f
    (fun j ↦ if h : r * e.val ≤ j.val ∧
        j.val ≤ r * (e.val + 1) then ⟨j.val - r * e.val, cell_sub_lt h⟩ else 0)
    (fun m _ ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_self_add, by
      dsimp [f]; nlinarith [m.isLt]⟩))
    (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
    (fun m _ ↦ by
      have hm : r * e.val ≤ (f m).val ∧ (f m).val ≤ r * (e.val + 1) :=
        ⟨le_self_add, by dsimp [f]; nlinarith [m.isLt]⟩
      rw [dite_eq_left_of_eq_true (eq_true hm)]; exact Fin.ext (by simp [f]))
    (fun j hj ↦ by
      have hj' : r * e.val ≤ j.val ∧ j.val ≤ r * (e.val + 1) :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
      rw [dite_eq_left_of_eq_true (eq_true hj')]; exact Fin.ext (by simp [f]; omega))
    (fun _ _ ↦ rfl)

theorem globalLagrange1D_reproduce {a b : ℝ} (hab : a < b) {M r : ℕ} (hM : 1 ≤ M)
    (hr : 1 ≤ r) {q : ℝ[X]} (hq : q ∈ Polynomial.degreeLE ℝ r) {t : ℝ}
    (ht : t ∈ Set.Icc a b) :
    ∑ j : Fin (r * M + 1), q.eval (uniformNode1D a b M r j) * globalLagrange1D a b M r j t =
      q.eval t := by
  obtain ⟨e, he⟩ := mem_iUnion_coarseCell_of_mem_Icc hM ht
  rw [sum_cell_nbij e _ fun j hnot ↦ by
    rw [globalLagrange1D_eq_on_cell hab hM hr e j he,
      dite_eq_right_of_eq_false (eq_false hnot), mul_zero]]
  let y0 := coarseKnot1D a b M e.castSucc; let H := (b - a) / (M : ℝ)
  let qhat : ℝ[X] := q.comp (Polynomial.C y0 + Polynomial.C H * Polynomial.X)
  have hqhat_deg : qhat ∈ Polynomial.degreeLE ℝ r := by
    have hlin : (Polynomial.C y0 + Polynomial.C H * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans <| by
        rw [Polynomial.natDegree_C, max_eq_right (Nat.zero_le _)]
        exact (Polynomial.natDegree_mul_le (p := Polynomial.C H)).trans (by simp)
    have hq_nat : q.natDegree ≤ r :=
      Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hq)
    exact Polynomial.mem_degreeLE.mpr
      (Polynomial.degree_le_of_natDegree_le (Polynomial.natDegree_comp_le.trans (by nlinarith)))
  have hH_ne : H ≠ 0 := (div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hM)).ne'
  have hterm : ∀ m : Fin (r + 1),
      q.eval (uniformNode1D a b M r ⟨r * e.val + m.val, by nlinarith [e.isLt, m.isLt]⟩) *
        globalLagrange1D a b M r ⟨r * e.val + m.val, by nlinarith [e.isLt, m.isLt]⟩ t =
      qhat.eval (refNode1D r m) * (refLagrangePoly r m).eval ((t - y0) / H) := fun m ↦ by
    have h1 : uniformNode1D a b M r ⟨r * e.val + m.val, by nlinarith [e.isLt, m.isLt]⟩ =
        y0 + H * refNode1D r m := by
      rw [← uniformNode1D_cell_scale hab hM hr e m, mul_div_cancel₀ _ hH_ne, add_sub_cancel]
    have h2 : globalLagrange1D a b M r ⟨r * e.val + m.val, by nlinarith [e.isLt, m.isLt]⟩ t =
        (refLagrangePoly r m).eval ((t - y0) / H) := by
      rw [globalLagrange1D_eq_on_cell hab hM hr e _ he,
        dite_eq_left_of_eq_true (eq_true ⟨le_self_add, by nlinarith [m.isLt]⟩)]
      congr 2; exact Fin.ext (by simp)
    rw [h1, h2]; simp [qhat, Polynomial.eval_comp]
  rw [Finset.sum_congr rfl fun m _ ↦ hterm m, refLagrangePoly_reproduce hqhat_deg ((t - y0) / H)]
  simp [qhat, Polynomial.eval_comp, mul_div_cancel₀ _ hH_ne]

theorem sum_globalLagrange1D {a b : ℝ} (hab : a < b) {M r : ℕ} (hM : 1 ≤ M) (hr : 1 ≤ r)
    (t : ℝ) : ∑ j : Fin (r * M + 1), globalLagrange1D a b M r j t = 1 := by
  simp_rw [← globalLagrange1D_clamp hab.le M r _ t]
  simpa using globalLagrange1D_reproduce hab hM hr (q := 1) (Polynomial.mem_degreeLE.mpr (by simp))
    (clamp_mem_Icc hab.le t)

theorem sum_abs_globalLagrange1D_le {a b : ℝ} (hab : a < b) {M r : ℕ} (hM : 1 ≤ M) (hr : 1 ≤ r)
    (t : ℝ) : ∑ j : Fin (r * M + 1), |globalLagrange1D a b M r j t| ≤ refLebesgueConst r := by
  simp_rw [← globalLagrange1D_clamp hab.le M r _ t]
  let t' := max a (min b t); let H := (b - a) / (M : ℝ)
  obtain ⟨e, he⟩ := mem_iUnion_coarseCell_of_mem_Icc hM (clamp_mem_Icc hab.le t)
  rw [sum_cell_nbij e _ fun j hnot ↦ by
    rw [globalLagrange1D_eq_on_cell hab hM hr e j he,
      dite_eq_right_of_eq_false (eq_false hnot), abs_zero]]
  have hH_pos : 0 < H := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hM)
  have hhat_mem : (t' - coarseKnot1D a b M e.castSucc) / H ∈ Set.Icc (0 : ℝ) 1 := by
    have := coarseKnot1D_succ_sub_castSucc a b M e
    exact ⟨div_nonneg (sub_nonneg.mpr he.1) hH_pos.le, (div_le_one hH_pos).mpr (by linarith [he.2])⟩
  have hterm : ∀ m : Fin (r + 1),
      |globalLagrange1D a b M r ⟨r * e.val + m.val, by nlinarith [e.isLt, m.isLt]⟩ t'| =
        |(refLagrangePoly r m).eval ((t' - coarseKnot1D a b M e.castSucc) / H)| := fun m ↦ by
    rw [globalLagrange1D_eq_on_cell hab hM hr e _ he,
      dite_eq_left_of_eq_true (eq_true ⟨le_self_add, by nlinarith [m.isLt]⟩)]
    congr 3; exact Fin.ext (by simp)
  rw [Finset.sum_congr rfl fun m _ ↦ hterm m]
  exact sum_abs_eval_refLagrangePoly_le r hhat_mem

theorem exists_lipschitzWith_globalLagrange1D {a b : ℝ} (hab : a < b) {M r : ℕ} (hM : 1 ≤ M)
    (hr : 1 ≤ r) (j : Fin (r * M + 1)) :
    ∃ K : ℝ≥0, LipschitzWith K (globalLagrange1D a b M r j) := by
  let C : Fin M → Set ℝ := fun e ↦
    Set.Icc (coarseKnot1D a b M e.castSucc) (coarseKnot1D a b M e.succ)
  have hcell_lip : ∀ e : Fin M, ∃ Ke : ℝ≥0,
      LipschitzOnWith Ke (globalLagrange1D a b M r j) (C e) := fun e ↦ by
    let p := cellLagrangePoly1D a b M r e j
    obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab.le⟩
      p.derivative.continuous.norm.continuousOn
    let Ke : ℝ≥0 := ⟨‖p.derivative.eval t₀‖, norm_nonneg _⟩
    have hLip_p : LipschitzOnWith Ke (fun t ↦ p.eval t) (C e) :=
      (convex_Icc _ _).lipschitzOnWith_of_nnNorm_deriv_le (fun _ _ ↦ p.differentiableAt)
        fun t ht ↦ by
          rw [(p.hasDerivAt t).deriv, ← NNReal.coe_le_coe]
          exact ht₀ ⟨(coarseKnot1D_mem_Icc hab.le M e.castSucc).1.trans ht.1,
            ht.2.trans (coarseKnot1D_mem_Icc hab.le M e.succ).2⟩
    refine ⟨Ke, fun x hx y hy ↦ ?_⟩
    rw [globalLagrange1D_eq_cellLagrangePoly1D hab hM hr e j hx,
      globalLagrange1D_eq_cellLagrangePoly1D hab hM hr e j hy]
    exact hLip_p hx hy
  choose Ke hKe using hcell_lip
  let K : ℝ≥0 := Finset.univ.sup Ke
  have hIcc_lip : LipschitzOnWith K (globalLagrange1D a b M r j) (Set.Icc a b) :=
    Convex.lipschitzOnWith_of_finite_closed_cover (convex_Icc a b) C (fun _ ↦ isClosed_Icc)
      (fun t ht ↦ let ⟨e, he⟩ := mem_iUnion_coarseCell_of_mem_Icc hM ht; Set.mem_iUnion.mpr ⟨e, he⟩)
      (fun e ↦ ((hKe e).mono Set.inter_subset_right).weaken (Finset.le_sup (Finset.mem_univ e)))
  refine ⟨K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [← globalLagrange1D_clamp hab.le M r j x, ← globalLagrange1D_clamp hab.le M r j y]
  have h1 := hIcc_lip.dist_le_mul (max a (min b x)) (clamp_mem_Icc hab.le x)
    (max a (min b y)) (clamp_mem_Icc hab.le y)
  have h2 := (lipschitzWith_clamp a b).dist_le_mul x y
  simp only [NNReal.coe_one, one_mul] at h2
  exact h1.trans (mul_le_mul_of_nonneg_left h2 K.coe_nonneg)

end Univariate

/-! ### 2. Multidimensional Cartesian Hyperrectangle Mesh & Tensor-Product `Q_r` Space -/

section CartesianMesh

/-- Multi-index type `∏ k, Fin (M k)` indexing open cells of a Cartesian hyperrectangle mesh. -/
abbrev CartesianCellIdx {d : ℕ} (M : Fin d → ℕ) := ∀ k : Fin d, Fin (M k)

/-- Multi-index type `∏ k, Fin (r * M k + 1)` indexing global tensor-product `Q_r` Lagrange
nodes. -/
abbrev CartesianNodeIdx {d : ℕ} (M : Fin d → ℕ) (r : ℕ) := ∀ k : Fin d, Fin (r * M k + 1)

/-- Lower-corner coordinate vector of cell `α : CartesianCellIdx M`. -/
def cellLower {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ) (α : CartesianCellIdx M) :
    Fin d → ℝ := fun k ↦ coarseKnot1D (a k) (b k) (M k) (α k).castSucc

theorem cellLower_apply {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ) (α : CartesianCellIdx M)
    (k : Fin d) : cellLower a b M α k = coarseKnot1D (a k) (b k) (M k) (α k).castSucc := by rfl

/-- Upper-corner coordinate vector of cell `α : CartesianCellIdx M`. -/
def cellUpper {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ) (α : CartesianCellIdx M) :
    Fin d → ℝ := fun k ↦ coarseKnot1D (a k) (b k) (M k) (α k).succ

theorem cellUpper_apply {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ) (α : CartesianCellIdx M)
    (k : Fin d) : cellUpper a b M α k = coarseKnot1D (a k) (b k) (M k) (α k).succ := by rfl

@[simp, grind =]
theorem cellUpper_sub_cellLower {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ)
    (α : CartesianCellIdx M) (k : Fin d) :
    cellUpper a b M α k - cellLower a b M α k = (b k - a k) / (M k : ℝ) :=
  coarseKnot1D_succ_sub_castSucc (a k) (b k) (M k) (α k)

/-- Open hyperrectangle cell `Q_α` in `EuclideanSpace ℝ (Fin d)`. -/
def meshCell {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ) (α : CartesianCellIdx M) :
    Opens (EuclideanSpace ℝ (Fin d)) :=
  openBox (cellLower a b M α) (cellUpper a b M α)

theorem meshCell_def {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ) (α : CartesianCellIdx M) :
    meshCell a b M α = openBox (cellLower a b M α) (cellUpper a b M α) := by rfl

theorem mem_meshCell_iff {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ} {α : CartesianCellIdx M}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ meshCell a b M α ↔ ∀ k, cellLower a b M α k < x k ∧ x k < cellUpper a b M α k :=
  mem_openBox_iff

/-- Maximal coordinate cell width `max_k (b k - a k) / M k` of a Cartesian hyperrectangle mesh. -/
def cartesianMeshSize {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ) : ℝ :=
  boxMeshSize (fun _ ↦ 0) (fun k ↦ (b k - a k) / (M k : ℝ))

theorem cartesianMeshSize_def {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ) :
    cartesianMeshSize a b M = boxMeshSize (fun _ ↦ 0) (fun k ↦ (b k - a k) / (M k : ℝ)) := by rfl

theorem cartesianMeshSize_pos {d : ℕ} (hd : 0 < d) {a b : Fin d → ℝ} {M : Fin d → ℕ}
    (hab : ∀ k, a k < b k) (hM : ∀ k, 1 ≤ M k) : 0 < cartesianMeshSize a b M := by
  rw [cartesianMeshSize_def]
  exact boxMeshSize_pos hd fun k ↦ div_pos (sub_pos.mpr (hab k)) (Nat.cast_pos.mpr (hM k))

@[simp, grind =]
theorem boxMeshSize_meshCell {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ)
    (α : CartesianCellIdx M) :
    boxMeshSize (cellLower a b M α) (cellUpper a b M α) = cartesianMeshSize a b M := by
  rw [cartesianMeshSize_def, boxMeshSize_def, boxMeshSize_def]
  split_ifs
  · congr 1; funext k; rw [cellUpper_sub_cellLower, sub_zero]
  · rfl

theorem hasBoundedAspectRatio_meshCell_iff {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ)
    (α : CartesianCellIdx M) (γ : ℝ) :
    HasBoundedAspectRatio (cellLower a b M α) (cellUpper a b M α) γ ↔
      HasBoundedAspectRatio (fun _ ↦ 0) (fun k ↦ (b k - a k) / (M k : ℝ)) γ := by
  have hpos : ∀ k, cellLower a b M α k < cellUpper a b M α k ↔ 0 < (b k - a k) / (M k : ℝ) :=
    fun k ↦ by rw [← sub_pos, cellUpper_sub_cellLower]
  simp only [hasBoundedAspectRatio_iff, boxMeshSize_meshCell, ← cartesianMeshSize_def,
    cellUpper_sub_cellLower, sub_zero, hpos]

theorem meshCell_le {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ} (hab : ∀ k, a k < b k)
    (α : CartesianCellIdx M) : meshCell a b M α ≤ openBox a b := fun x hx ↦ by
  change x ∈ meshCell a b M α at hx; rw [mem_meshCell_iff] at hx
  rw [mem_openBox_iff]
  exact fun k ↦ ⟨(coarseKnot1D_mem_Icc (hab k).le (M k) (α k).castSucc).1.trans_lt (hx k).1,
    (hx k).2.trans_le (coarseKnot1D_mem_Icc (hab k).le (M k) (α k).succ).2⟩

/-- Explicit closed box characterization `closure (openBox a b) = {x | ∀ k, x k ∈ Icc (a k) (b k)}`
whenever `∀ k, a k < b k`. -/
theorem closure_openBox {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k < b k) :
    closure (openBox a b : Set (EuclideanSpace ℝ (Fin d))) =
      {x | ∀ k, x k ∈ Set.Icc (a k) (b k)} := by
  have hK_closed : IsClosed {x : EuclideanSpace ℝ (Fin d) | ∀ k, x k ∈ Set.Icc (a k) (b k)} := by
    rw [show {x : EuclideanSpace ℝ (Fin d) | ∀ k, x k ∈ Set.Icc (a k) (b k)} =
        ⋂ k : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) ⁻¹' Set.Icc (a k) (b k) from by
      ext; simp]
    exact isClosed_iInter fun k ↦ isClosed_Icc.preimage (EuclideanSpace.proj k).continuous
  refine subset_antisymm (closure_minimal (fun x hx k ↦
    ⟨((mem_openBox_iff.mp hx) k).1.le, ((mem_openBox_iff.mp hx) k).2.le⟩) hK_closed) fun x hx ↦ ?_
  let x₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun k ↦ (a k + b k) / 2)
  let seq : ℕ → EuclideanSpace ℝ (Fin d) := fun m ↦
    ((m + 2 : ℝ)⁻¹) • x₀ + ((1 : ℝ) - (m + 2 : ℝ)⁻¹) • x
  have hinv : Filter.Tendsto (fun m : ℕ ↦ ((m + 2 : ℝ)⁻¹)) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  refine mem_closure_of_tendsto (by
    simpa only [zero_smul, zero_add, sub_zero, one_smul] using
      (hinv.smul_const x₀).add (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).smul_const x))
    (Filter.Eventually.of_forall fun m ↦ ?_)
  change seq m ∈ openBox a b; rw [mem_openBox_iff]; intro k
  have hm_pos : 0 < (m + 2 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
  have h1m : 0 < 1 - (m + 2 : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  have hk := hx k; have hx₀_l : a k < x₀ k := by dsimp [x₀]; linarith [hab k]
  have hx₀_u : x₀ k < b k := by dsimp [x₀]; linarith [hab k]
  simp only [seq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨by nlinarith [hk.1], by nlinarith [hk.2]⟩

theorem pairwise_disjoint_meshCell {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ}
    (hab : ∀ k, a k ≤ b k) :
    Pairwise (Function.onFun Disjoint fun α : CartesianCellIdx M ↦
      (meshCell a b M α : Set (EuclideanSpace ℝ (Fin d)))) := by
  intro α β hne; rw [Function.onFun, Set.disjoint_left]; intro x hxα hxβ
  have hex : ∃ k : Fin d, α k ≠ β k := by by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨k, hk⟩ := hex
  change x ∈ meshCell a b M α at hxα; change x ∈ meshCell a b M β at hxβ
  rw [mem_meshCell_iff] at hxα hxβ
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · have hknot : cellUpper a b M α k ≤ cellLower a b M β k :=
      mono_coarseKnot1D (hab k) (M k) (Fin.succ_le_castSucc_iff.mpr hlt)
    linarith [(hxα k).2, (hxβ k).1]
  · have hknot : cellUpper a b M β k ≤ cellLower a b M α k :=
      mono_coarseKnot1D (hab k) (M k) (Fin.succ_le_castSucc_iff.mpr hgt)
    linarith [(hxβ k).2, (hxα k).1]

private lemma volume_coord_eq_const {d : ℕ} (k : Fin d) (c : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin d) | x k = c} = 0 := by
  let v₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ if i = k then c else 0)
  let ek : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ if i = k then (1 : ℝ) else 0)
  let p : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ := ⟨⟨fun x ↦ x k, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hp_ne : LinearMap.ker p ≠ ⊤ := fun htop ↦ by
    have hev : p ek = 1 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    rw [LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)] at hev
    exact one_ne_zero hev.symm
  have hsub : {x : EuclideanSpace ℝ (Fin d) | x k = c} =
      (fun x ↦ x + (-v₀)) ⁻¹' (LinearMap.ker p : Set (EuclideanSpace ℝ (Fin d))) := by
    ext x
    change x k = c ↔ (x + (-v₀)) k = 0
    simp only [PiLp.add_apply, PiLp.neg_apply, v₀, ↓reduceIte]
    exact sub_eq_zero.symm
  rw [hsub, MeasureTheory.measure_preimage_add_right]
  exact MeasureTheory.Measure.addHaar_submodule volume (LinearMap.ker p) hp_ne

theorem volume_openBox_sdiff_iUnion_meshCell {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ}
    (hM : ∀ k, 1 ≤ M k) :
    volume ((openBox a b : Set (EuclideanSpace ℝ (Fin d))) \
      ⋃ α : CartesianCellIdx M, (meshCell a b M α : Set (EuclideanSpace ℝ (Fin d)))) = 0 := by
  have hsub : (openBox a b : Set (EuclideanSpace ℝ (Fin d))) \
      ⋃ α : CartesianCellIdx M, (meshCell a b M α : Set (EuclideanSpace ℝ (Fin d))) ⊆
      ⋃ (k : Fin d) (j : Fin (M k + 1)),
        {x : EuclideanSpace ℝ (Fin d) | x k = coarseKnot1D (a k) (b k) (M k) j} := by
    intro x ⟨hx_box, hx_not⟩
    change x ∈ openBox a b at hx_box; rw [mem_openBox_iff] at hx_box
    have hcoord : ∃ k : Fin d, ∀ e : Fin (M k), ¬ (coarseKnot1D (a k) (b k) (M k) e.castSucc < x k
        ∧ x k < coarseKnot1D (a k) (b k) (M k) e.succ) := by
      by_contra hall; push Not at hall; choose α hα using hall
      exact hx_not (Set.mem_iUnion.mpr ⟨α, mem_meshCell_iff.mpr hα⟩)
    obtain ⟨k, hk⟩ := hcoord
    obtain ⟨e, he⟩ := mem_iUnion_coarseCell_of_mem_Icc (hM k) ⟨(hx_box k).1.le, (hx_box k).2.le⟩
    have hnot_oo := hk e; rw [not_and_or, not_lt, not_lt] at hnot_oo
    rcases hnot_oo with hle | hge
    · exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨e.castSucc, le_antisymm hle he.1⟩⟩
    · exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨e.succ, le_antisymm he.2 hge⟩⟩
  exact measure_mono_null hsub (measure_iUnion_null fun k ↦ measure_iUnion_null fun j ↦
    volume_coord_eq_const k (coarseKnot1D (a k) (b k) (M k) j))

theorem setIntegral_openBox_eq_sum_meshCell {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ}
    (hab : ∀ k, a k < b k) (hM : ∀ k, 1 ≤ M k) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IntegrableOn g (openBox a b : Set (EuclideanSpace ℝ (Fin d))) volume) :
    ∫ x in (openBox a b : Set (EuclideanSpace ℝ (Fin d))), g x =
      ∑ α : CartesianCellIdx M,
        ∫ x in (meshCell a b M α : Set (EuclideanSpace ℝ (Fin d))), g x := by
  have hae :
      (⋃ α : CartesianCellIdx M, (meshCell a b M α : Set (EuclideanSpace ℝ (Fin d)))) =ᵐ[volume]
        (openBox a b : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [ae_eq_set]
    exact ⟨by rw [Set.sdiff_eq_empty.mpr (Set.iUnion_subset fun α ↦
        SetLike.coe_subset_coe.mpr (meshCell_le hab α)), measure_empty],
      volume_openBox_sdiff_iUnion_meshCell hM⟩
  rw [← setIntegral_congr_set hae]
  exact integral_iUnion_fintype (fun α ↦ (meshCell a b M α).isOpen.measurableSet)
    (pairwise_disjoint_meshCell fun k ↦ (hab k).le)
    (fun α ↦ hg.mono_set (SetLike.coe_subset_coe.mpr (meshCell_le hab α)))

private lemma lp_norm_sq_eq_sum_meshCell {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ}
    (hab : ∀ k, a k < b k) (hM : ∀ k, 1 ≤ M k) {F : Type*} [NormedAddCommGroup F]
    (f : Lp F 2 (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin d)))))
    (f_cell : ∀ α : CartesianCellIdx M,
      Lp F 2 (volume.restrict (meshCell a b M α : Set (EuclideanSpace ℝ (Fin d)))))
    (h_ae : ∀ α, (f_cell α : EuclideanSpace ℝ (Fin d) → F) =ᵐ[
      volume.restrict (meshCell a b M α : Set (EuclideanSpace ℝ (Fin d)))] f) :
    ‖f‖ ^ 2 = ∑ α : CartesianCellIdx M, ‖f_cell α‖ ^ 2 := by
  rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq f, setIntegral_openBox_eq_sum_meshCell hab hM
    ((Lp.memLp f).integrable_norm_pow two_ne_zero)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (f_cell α)]
  exact integral_congr_ae ((h_ae α).mono fun x hx ↦ by simp only [hx])

/-- Broken Sobolev seminorm identity: for any `U : TauCeti.Wkp volume (openBox a b) 2 m`,
`|U|_{H^k(Ω)}^2 = ∑ α, |U|_{Q_α}|_{H^k(Q_α)}^2`. -/
theorem sobolevSeminorm_sq_eq_sum_meshCell {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ}
    (hab : ∀ k, a k < b k) (hM : ∀ k, 1 ≤ M k) (k m : ℕ) (hkm : k ≤ m)
    (U : TauCeti.Wkp volume (openBox a b) 2 m) :
    sobolevSeminorm (openBox a b) k m hkm U ^ 2 =
      ∑ α : CartesianCellIdx M,
        sobolevSeminorm (meshCell a b M α) k m hkm
          (TauCeti.Wkp.restrictL (meshCell_le hab α) m U) ^ 2 := by
  cases k with
  | zero =>
    simp only [sobolevSeminorm_zero_order]
    exact lp_norm_sq_eq_sum_meshCell hab hM (TauCeti.Wkp.value m U)
      (fun α ↦ TauCeti.Wkp.value m (TauCeti.Wkp.restrictL (meshCell_le hab α) m U))
      (fun α ↦ TauCeti.Wkp.value_restrictL_ae (meshCell_le hab α) m U)
  | succ j =>
    simp only [sobolevSeminorm_succ_order]
    let W := lowerOrderN (openBox a b) hkm U
    exact lp_norm_sq_eq_sum_meshCell hab hM (TauCeti.Wkp.iteratedGradient j W)
      (fun α ↦ TauCeti.Wkp.iteratedGradient j
        (lowerOrderN (meshCell a b M α) hkm (TauCeti.Wkp.restrictL (meshCell_le hab α) m U)))
      fun α ↦ by
        rw [lowerOrderN_restrictL (meshCell_le hab α) hkm U]
        exact TauCeti.Wkp.iteratedGradient_restrictL_ae (meshCell_le hab α) j W

/-- Global Cartesian Lagrange interpolation node `z_ν ∈ closure (openBox a b)`. -/
def cartesianNode {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ) (r : ℕ)
    (ν : CartesianNodeIdx M r) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun k ↦ uniformNode1D (a k) (b k) (M k) r (ν k))

theorem cartesianNode_apply {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ) (r : ℕ)
    (ν : CartesianNodeIdx M r) (k : Fin d) :
    cartesianNode a b M r ν k = uniformNode1D (a k) (b k) (M k) r (ν k) := by rfl

theorem cartesianNode_mem_closure_openBox {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k < b k)
    (M : Fin d → ℕ) (r : ℕ) (ν : CartesianNodeIdx M r) :
    cartesianNode a b M r ν ∈ closure (openBox a b : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [closure_openBox hab]; exact fun k ↦ uniformNode1D_mem_Icc (hab k).le (M k) r (ν k)

/-- Global tensor-product degree-`r` Lagrange basis function `Φ_ν(x) = ∏ k, φ_{k, ν_k}(x_k)`. -/
def tensorLagrangeBasis {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ) (r : ℕ)
    (ν : CartesianNodeIdx M r) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ k : Fin d, globalLagrange1D (a k) (b k) (M k) r (ν k) (x k)

theorem tensorLagrangeBasis_apply {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ) (r : ℕ)
    (ν : CartesianNodeIdx M r) (x : EuclideanSpace ℝ (Fin d)) :
    tensorLagrangeBasis a b M r ν x =
      ∏ k : Fin d, globalLagrange1D (a k) (b k) (M k) r (ν k) (x k) := by rfl

@[simp, grind =]
theorem tensorLagrangeBasis_cartesianNode {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ} {r : ℕ}
    (hab : ∀ k, a k < b k) (hM : ∀ k, 1 ≤ M k) (hr : 1 ≤ r) (ν μ : CartesianNodeIdx M r) :
    tensorLagrangeBasis a b M r ν (cartesianNode a b M r μ) = if ν = μ then 1 else 0 := by
  simp only [tensorLagrangeBasis_apply, cartesianNode_apply,
    globalLagrange1D_uniformNode1D (hab _) (hM _) hr]
  by_cases h : ν = μ
  · subst h; simp
  · simp only [h, ite_false]
    have hex : ∃ k : Fin d, ν k ≠ μ k := by by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨k, hk⟩ := hex; exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

theorem sum_tensorLagrangeBasis {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ} {r : ℕ}
    (hab : ∀ k, a k < b k) (hM : ∀ k, 1 ≤ M k) (hr : 1 ≤ r) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ ν : CartesianNodeIdx M r, tensorLagrangeBasis a b M r ν x = 1 := by
  simp_rw [tensorLagrangeBasis_apply]
  rw [← Fintype.prod_sum fun k j ↦ globalLagrange1D (a k) (b k) (M k) r j (x k)]
  exact Finset.prod_eq_one fun k _ ↦ sum_globalLagrange1D (hab k) (hM k) hr (x k)

theorem sum_abs_tensorLagrangeBasis_le {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ} {r : ℕ}
    (hab : ∀ k, a k < b k) (hM : ∀ k, 1 ≤ M k) (hr : 1 ≤ r) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ ν : CartesianNodeIdx M r, |tensorLagrangeBasis a b M r ν x| ≤ (refLebesgueConst r) ^ d := by
  simp_rw [tensorLagrangeBasis_apply, Finset.abs_prod,
    ← Fintype.prod_sum fun k j ↦ |globalLagrange1D (a k) (b k) (M k) r j (x k)|]
  calc ∏ k : Fin d, ∑ j : Fin (r * M k + 1), |globalLagrange1D (a k) (b k) (M k) r j (x k)|
      ≤ ∏ _k : Fin d, refLebesgueConst r := by
        gcongr with k _; exact sum_abs_globalLagrange1D_le (hab k) (hM k) hr (x k)
    _ = (refLebesgueConst r) ^ d := by simp

/-- Finite-element nodal expansion `v_h[c](x) = ∑ ν, c ν * Φ_ν(x)`. -/
def tensorLagrangeFun {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ) (r : ℕ)
    (c : CartesianNodeIdx M r → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ ν : CartesianNodeIdx M r, c ν * tensorLagrangeBasis a b M r ν x

theorem tensorLagrangeFun_apply {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ) (r : ℕ)
    (c : CartesianNodeIdx M r → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    tensorLagrangeFun a b M r c x =
      ∑ ν : CartesianNodeIdx M r, c ν * tensorLagrangeBasis a b M r ν x := by rfl

@[simp, grind =]
theorem tensorLagrangeFun_cartesianNode {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ} {r : ℕ}
    (hab : ∀ k, a k < b k) (hM : ∀ k, 1 ≤ M k) (hr : 1 ≤ r)
    (c : CartesianNodeIdx M r → ℝ) (μ : CartesianNodeIdx M r) :
    tensorLagrangeFun a b M r c (cartesianNode a b M r μ) = c μ := by
  simp only [tensorLagrangeFun_apply, tensorLagrangeBasis_cartesianNode hab hM hr,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem abs_tensorLagrangeFun_le {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ} {r : ℕ}
    (hab : ∀ k, a k < b k) (hM : ∀ k, 1 ≤ M k) (hr : 1 ≤ r)
    (c : CartesianNodeIdx M r → ℝ) {B : ℝ} (hc : ∀ ν, |c ν| ≤ B)
    (x : EuclideanSpace ℝ (Fin d)) :
    |tensorLagrangeFun a b M r c x| ≤ (refLebesgueConst r) ^ d * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hc (fun _ ↦ 0))
  calc |tensorLagrangeFun a b M r c x|
      ≤ ∑ ν : CartesianNodeIdx M r, |c ν * tensorLagrangeBasis a b M r ν x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ ν : CartesianNodeIdx M r, |c ν| * |tensorLagrangeBasis a b M r ν x| := by
        simp_rw [abs_mul]
    _ ≤ ∑ ν : CartesianNodeIdx M r, B * |tensorLagrangeBasis a b M r ν x| :=
        Finset.sum_le_sum fun ν _ ↦ mul_le_mul_of_nonneg_right (hc ν) (abs_nonneg _)
    _ = B * ∑ ν : CartesianNodeIdx M r, |tensorLagrangeBasis a b M r ν x| :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (refLebesgueConst r) ^ d * B := by
        rw [mul_comm _ B]
        exact mul_le_mul_of_nonneg_left (sum_abs_tensorLagrangeBasis_le hab hM hr x) hB

/-- Global tensor-product degree-`r` Lagrange interpolant `I_h^r u`. -/
def tensorLagrangeInterp {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ) (r : ℕ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  tensorLagrangeFun a b M r (fun ν ↦ u (cartesianNode a b M r ν))

theorem tensorLagrangeInterp_apply {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ) (r : ℕ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    tensorLagrangeInterp a b M r u x =
      tensorLagrangeFun a b M r (fun ν ↦ u (cartesianNode a b M r ν)) x := by rfl

@[simp, grind =]
theorem tensorLagrangeInterp_cartesianNode {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ} {r : ℕ}
    (hab : ∀ k, a k < b k) (hM : ∀ k, 1 ≤ M k) (hr : 1 ≤ r)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (μ : CartesianNodeIdx M r) :
    tensorLagrangeInterp a b M r u (cartesianNode a b M r μ) = u (cartesianNode a b M r μ) :=
  tensorLagrangeFun_cartesianNode hab hM hr _ μ

theorem tensorLagrangeInterp_mem_coordPolySubmodule {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ}
    {r : ℕ} (hab : ∀ k, a k < b k) (hM : ∀ k, 1 ≤ M k) (hr : 1 ≤ r)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : q ∈ coordPolySubmodule (fun _ : Fin d ↦ r))
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure (openBox a b : Set (EuclideanSpace ℝ (Fin d)))) :
    tensorLagrangeInterp a b M r q x = q x := by
  rw [closure_openBox hab] at hx; rw [coordPolySubmodule_def] at hq
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
  · rintro _ ⟨β, hβ, rfl⟩
    simp only [tensorLagrangeInterp_apply, tensorLagrangeFun_apply, tensorLagrangeBasis_apply,
      cartesianNode_apply, monomialFun_def]
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum fun k j ↦
      (uniformNode1D (a k) (b k) (M k) r j) ^ (β k) * globalLagrange1D (a k) (b k) (M k) r j (x k)]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hX : (Polynomial.X ^ (β k) : ℝ[X]) ∈ Polynomial.degreeLE ℝ r := by
      rw [Polynomial.mem_degreeLE]
      exact (Polynomial.degree_X_pow_le (β k)).trans (WithBot.coe_le_coe.mpr (hβ k))
    simpa [Polynomial.eval_pow, Polynomial.eval_X] using
      globalLagrange1D_reproduce (hab k) (hM k) hr hX (hx k)
  · simp [tensorLagrangeInterp_apply, tensorLagrangeFun_apply]
  · intro f g _ _ hf hg
    simp only [tensorLagrangeInterp_apply, tensorLagrangeFun_apply, Pi.add_apply, add_mul,
      Finset.sum_add_distrib] at hf hg ⊢; rw [hf, hg]
  · intro c f _ hf
    simp only [tensorLagrangeInterp_apply, tensorLagrangeFun_apply, Pi.smul_apply, smul_eq_mul,
      mul_assoc, ← Finset.mul_sum] at hf ⊢; rw [hf]

theorem tensorLagrangeInterp_mem_totalDegreePolySubmodule {d : ℕ} {a b : Fin d → ℝ}
    {M : Fin d → ℕ} {r : ℕ} (hab : ∀ k, a k < b k) (hM : ∀ k, 1 ≤ M k) (hr : 1 ≤ r)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : q ∈ totalDegreePolySubmodule d r)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure (openBox a b : Set (EuclideanSpace ℝ (Fin d)))) :
    tensorLagrangeInterp a b M r q x = q x :=
  tensorLagrangeInterp_mem_coordPolySubmodule hab hM hr
    (totalDegreePolySubmodule_le_coordPolySubmodule (fun _ ↦ le_rfl) hq) hx

private lemma prod_eval_mem_coordPolySubmodule {d : ℕ} {p : Fin d → ℝ[X]} {r : Fin d → ℕ}
    (hp : ∀ k, p k ∈ Polynomial.degreeLE ℝ (r k)) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ k : Fin d, (p k).eval (x k)) ∈
      coordPolySubmodule r := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ k : Fin d, (p k).eval (x k)) =
      ∑ β : (∀ k, Fin (r k + 1)), (∏ k : Fin d, (p k).coeff (β k).val) •
        monomialFun (fun k ↦ (β k).val) := by
    ext x
    have hpk : ∀ k, (p k).eval (x k) = ∑ m : Fin (r k + 1), (p k).coeff m.val * (x k) ^ m.val :=
      fun k ↦ by
        have hnat : (p k).natDegree < r k + 1 := Nat.lt_succ_of_le
          (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp (hp k)))
        rw [Polynomial.eval_eq_sum_range' hnat,
          ← Fin.sum_univ_eq_sum_range (fun i ↦ (p k).coeff i * (x k) ^ i) (r k + 1)]
    simp_rw [hpk, Fintype.prod_sum, Finset.prod_mul_distrib, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, monomialFun_def]
  rw [heq]
  exact Submodule.sum_mem _ fun β _ ↦ Submodule.smul_mem _ _
    (monomialFun_mem_coordPolySubmodule fun k ↦ Nat.le_of_lt_succ (β k).isLt)

/-- Explicit polynomial element of `coordPolySubmodule (fun _ ↦ r)` representing `tensorLagrangeFun
a b M r c` on the closed cell `closure (meshCell a b M α)`. -/
def cellCoordPoly {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ) (r : ℕ)
    (c : CartesianNodeIdx M r → ℝ) (α : CartesianCellIdx M) :
    coordPolySubmodule (fun _ : Fin d ↦ r) :=
  ⟨fun x ↦ ∑ ν : CartesianNodeIdx M r,
      c ν * ∏ k : Fin d, (cellLagrangePoly1D (a k) (b k) (M k) r (α k) (ν k)).eval (x k), by
    rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ ν : CartesianNodeIdx M r, c ν *
          ∏ k : Fin d, (cellLagrangePoly1D (a k) (b k) (M k) r (α k) (ν k)).eval (x k)) =
        ∑ ν : CartesianNodeIdx M r, c ν • fun x : EuclideanSpace ℝ (Fin d) ↦
          ∏ k : Fin d, (cellLagrangePoly1D (a k) (b k) (M k) r (α k) (ν k)).eval (x k) from by
      ext; simp]
    exact Submodule.sum_mem _ fun ν _ ↦ Submodule.smul_mem _ (c ν)
      (prod_eval_mem_coordPolySubmodule fun k ↦
        cellLagrangePoly1D_mem_degreeLE (a k) (b k) (M k) r (α k) (ν k))⟩

@[simp, grind =]
theorem cellCoordPoly_apply {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ) (r : ℕ)
    (c : CartesianNodeIdx M r → ℝ) (α : CartesianCellIdx M) (x : EuclideanSpace ℝ (Fin d)) :
    (cellCoordPoly a b M r c α).val x = ∑ ν : CartesianNodeIdx M r,
      c ν * ∏ k : Fin d, (cellLagrangePoly1D (a k) (b k) (M k) r (α k) (ν k)).eval (x k) := by rfl

theorem cellCoordPoly_eq_tensorLagrangeFun_on_closure {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ}
    {r : ℕ} (hab : ∀ k, a k < b k) (hM : ∀ k, 1 ≤ M k) (hr : 1 ≤ r)
    (c : CartesianNodeIdx M r → ℝ) (α : CartesianCellIdx M) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure (meshCell a b M α : Set (EuclideanSpace ℝ (Fin d)))) :
    (cellCoordPoly a b M r c α).val x = tensorLagrangeFun a b M r c x := by
  have hcell_lt : ∀ k, cellLower a b M α k < cellUpper a b M α k := fun k ↦
    strictMono_coarseKnot1D (hab k) (M k) (α k).castSucc_lt_succ
  rw [meshCell_def, closure_openBox hcell_lt] at hx
  rw [cellCoordPoly_apply, tensorLagrangeFun_apply]
  refine Finset.sum_congr rfl fun ν _ ↦ congrArg (c ν * ·) (Finset.prod_congr rfl fun k _ ↦ ?_)
  exact (globalLagrange1D_eq_cellLagrangePoly1D (hab k) (hM k) hr (α k) (ν k) (hx k)).symm

theorem cellCoordPoly_eq_tensorLagrangeFun {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ}
    {r : ℕ} (hab : ∀ k, a k < b k) (hM : ∀ k, 1 ≤ M k) (hr : 1 ≤ r)
    (c : CartesianNodeIdx M r → ℝ) (α : CartesianCellIdx M) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ meshCell a b M α) :
    (cellCoordPoly a b M r c α).val x = tensorLagrangeFun a b M r c x :=
  cellCoordPoly_eq_tensorLagrangeFun_on_closure hab hM hr c α (subset_closure hx)

private lemma exists_lipschitzWith_and_bound_finset_prod {d : ℕ}
    (S : Finset (Fin d)) (f : Fin d → ℝ → ℝ)
    (hLip : ∀ k ∈ S, ∃ K : ℝ≥0, LipschitzWith K (f k))
    (hBdd : ∀ k ∈ S, ∃ B : ℝ, ∀ t, |f k t| ≤ B) :
    ∃ (K : ℝ≥0) (B : ℝ), 0 ≤ B ∧
      LipschitzWith K (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ k ∈ S, f k (x k)) ∧
      ∀ x : EuclideanSpace ℝ (Fin d), |∏ k ∈ S, f k (x k)| ≤ B := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, 1, zero_le_one,
      LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp, fun _ ↦ by simp⟩
  | insert k S hk ih =>
    obtain ⟨K₁, hK₁⟩ := hLip k (Finset.mem_insert_self k S)
    obtain ⟨B₁, hB₁⟩ := hBdd k (Finset.mem_insert_self k S)
    obtain ⟨K₂, B₂, hB₂_nn, hLip₂, hBdd₂⟩ := ih
      (fun j hj ↦ hLip j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hBdd j (Finset.mem_insert_of_mem hj))
    let B₁' : ℝ≥0 := ⟨max B₁ 0, le_max_right B₁ 0⟩; let B₂' : ℝ≥0 := ⟨B₂, hB₂_nn⟩
    have hB₁_le : ∀ t, |f k t| ≤ B₁' := fun t ↦ (hB₁ t).trans (le_max_left B₁ 0)
    refine ⟨B₂' * K₁ + B₁' * K₂, (B₁' : ℝ) * (B₂' : ℝ), mul_nonneg B₁'.val_nonneg B₂'.val_nonneg,
      LipschitzWith.of_dist_le_mul fun x y ↦ ?_, fun x ↦ by
        rw [Finset.prod_insert hk, abs_mul]
        exact mul_le_mul (hB₁_le (x k)) (hBdd₂ x) (abs_nonneg _) B₁'.val_nonneg⟩
    simp only [Finset.prod_insert hk, Real.dist_eq]
    have hcoord : |f k (x k) - f k (y k)| ≤ K₁ * dist x y :=
      (hK₁.dist_le_mul (x k) (y k)).trans (mul_le_mul_of_nonneg_left
        (by rw [Real.dist_eq, dist_eq_norm, ← Real.norm_eq_abs]; exact PiLp.norm_apply_le (x - y) k)
        K₁.val_nonneg)
    have hsplit : f k (x k) * (∏ j ∈ S, f j (x j)) - f k (y k) * (∏ j ∈ S, f j (y j)) =
        (f k (x k) - f k (y k)) * (∏ j ∈ S, f j (x j)) +
          f k (y k) * (∏ j ∈ S, f j (x j) - ∏ j ∈ S, f j (y j)) := by ring
    have htri : |f k (x k) * (∏ j ∈ S, f j (x j)) - f k (y k) * (∏ j ∈ S, f j (y j))| ≤
        |f k (x k) - f k (y k)| * |∏ j ∈ S, f j (x j)| +
          |f k (y k)| * |∏ j ∈ S, f j (x j) - ∏ j ∈ S, f j (y j)| := by
      rw [hsplit]
      simpa only [abs_mul] using abs_add_le ((f k (x k) - f k (y k)) * ∏ j ∈ S, f j (x j))
        (f k (y k) * (∏ j ∈ S, f j (x j) - ∏ j ∈ S, f j (y j)))
    calc |f k (x k) * (∏ j ∈ S, f j (x j)) - f k (y k) * (∏ j ∈ S, f j (y j))|
        ≤ (K₁ * dist x y) * (B₂' : ℝ) + (B₁' : ℝ) * (K₂ * dist x y) :=
          htri.trans (add_le_add
            (mul_le_mul hcoord (hBdd₂ x) (abs_nonneg _) (mul_nonneg K₁.val_nonneg dist_nonneg))
            (mul_le_mul (hB₁_le (y k)) (hLip₂.dist_le_mul x y) (abs_nonneg _) B₁'.val_nonneg))
      _ = ((B₂' * K₁ + B₁' * K₂ : ℝ≥0) : ℝ) * dist x y := by push_cast; ring

theorem exists_lipschitzWith_tensorLagrangeFun {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ}
    {r : ℕ} (hab : ∀ k, a k < b k) (hM : ∀ k, 1 ≤ M k) (hr : 1 ≤ r)
    (c : CartesianNodeIdx M r → ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (tensorLagrangeFun a b M r c) := by
  have hbasis : ∀ ν : CartesianNodeIdx M r,
      ∃ Kν : ℝ≥0, LipschitzWith Kν (tensorLagrangeBasis a b M r ν) := fun ν ↦
    let ⟨K, _, _, hLip, _⟩ := exists_lipschitzWith_and_bound_finset_prod Finset.univ
      (fun k ↦ globalLagrange1D (a k) (b k) (M k) r (ν k))
      (fun k _ ↦ exists_lipschitzWith_globalLagrange1D (hab k) (hM k) hr (ν k))
      (fun k _ ↦ ⟨refLebesgueConst r, fun t ↦
        (Finset.single_le_sum (f := fun j ↦ |globalLagrange1D (a k) (b k) (M k) r j t|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (ν k))).trans
          (sum_abs_globalLagrange1D_le (hab k) (hM k) hr t)⟩)
    ⟨K, hLip⟩
  choose Kν hKν using hbasis
  refine ⟨∑ ν : CartesianNodeIdx M r, ‖c ν‖₊ * Kν ν, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  simp only [tensorLagrangeFun_apply, Real.dist_eq, ← Finset.sum_sub_distrib, NNReal.coe_sum,
    NNReal.coe_mul, coe_nnNorm, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν _ ↦ ?_)
  rw [← mul_sub, abs_mul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using (hKν ν).dist_le_mul x y)
    (abs_nonneg _)

private lemma exists_wkp_one_of_lipschitzWith {d : ℕ} (U : Opens (EuclideanSpace ℝ (Fin d)))
    (hUb : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin d))))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hLip : ∃ K : ℝ≥0, LipschitzWith K f) :
    ∃ u : TauCeti.Wkp volume U 2 1,
      (TauCeti.Wkp.value 1 u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict U] f := by
  obtain ⟨K, hK⟩ := hLip
  have hfin : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hUb.measure_lt_top⟩
  have hf_mem : MemLp f 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) := by
    rcases (U : Set (EuclideanSpace ℝ (Fin d))).eq_empty_or_nonempty with hU_emp | ⟨x₀, hx₀⟩
    · refine MemLp.of_bound hK.continuous.aestronglyMeasurable 0 ?_
      rw [hU_emp, Measure.restrict_empty, ae_zero]; exact Filter.eventually_bot
    · obtain ⟨y₀, _, hy₀⟩ := hUb.isCompact_closure.exists_isMaxOn
        ⟨x₀, subset_closure hx₀⟩ hK.continuous.norm.continuousOn
      exact MemLp.of_bound hK.continuous.aestronglyMeasurable ‖f y₀‖
        ((ae_restrict_mem U.isOpen.measurableSet).mono fun x hx ↦ hy₀ (subset_closure hx))
  have hD_mem : MemLp (fderiv ℝ f) 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) :=
    MemLp.of_bound (measurable_fderiv ℝ f).aestronglyMeasurable K
      (Filter.Eventually.of_forall fun _ ↦ norm_fderiv_le_of_lipschitz ℝ hK)
  obtain ⟨u, hu, _⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    hf_mem hD_mem hK.locallyLipschitz.locallyLipschitzOn.hasWeakFDerivOn_fderiv
  let v : TauCeti.Wkp volume U 2 1 := u; exact ⟨v, by rw [TauCeti.Wkp.value_one]; exact hu⟩

/-- Linear embedding of `Q_r` nodal vectors into `W^{1, 2}(openBox a b)`. -/
def tensorLagrangeToWkp {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ) (r : ℕ)
    (hab : ∀ k, a k < b k) (hM : ∀ k, 1 ≤ M k) (hr : 1 ≤ r) :
    (CartesianNodeIdx M r → ℝ) →ₗ[ℝ] TauCeti.Wkp volume (openBox a b) 2 1 where
  toFun c := (exists_wkp_one_of_lipschitzWith (openBox a b) (isBounded_openBox a b)
    (tensorLagrangeFun a b M r c) (exists_lipschitzWith_tensorLagrangeFun hab hM hr c)).choose
  map_add' c₁ c₂ := by
    apply TauCeti.Wkp.ext 1; apply Lp.ext; rw [TauCeti.Wkp.value_add]
    let w := fun c ↦ exists_wkp_one_of_lipschitzWith (openBox a b) (isBounded_openBox a b)
      (tensorLagrangeFun a b M r c) (exists_lipschitzWith_tensorLagrangeFun hab hM hr c)
    filter_upwards [(w (c₁ + c₂)).choose_spec, (w c₁).choose_spec, (w c₂).choose_spec,
      Lp.coeFn_add (TauCeti.Wkp.value 1 (w c₁).choose) (TauCeti.Wkp.value 1 (w c₂).choose)]
      with x h12 h1 h2 ha
    rw [h12, ha, Pi.add_apply, h1, h2]
    simp [tensorLagrangeFun_apply, add_mul, Finset.sum_add_distrib]
  map_smul' s c := by
    apply TauCeti.Wkp.ext 1; apply Lp.ext; rw [TauCeti.Wkp.value_smul]
    let w := fun c ↦ exists_wkp_one_of_lipschitzWith (openBox a b) (isBounded_openBox a b)
      (tensorLagrangeFun a b M r c) (exists_lipschitzWith_tensorLagrangeFun hab hM hr c)
    filter_upwards [(w (s • c)).choose_spec, (w c).choose_spec,
      Lp.coeFn_smul s (TauCeti.Wkp.value 1 (w c).choose)] with x hsc hc hs
    simp only [RingHom.id_apply]; rw [hsc, hs, Pi.smul_apply, smul_eq_mul, hc]
    simp [tensorLagrangeFun_apply, mul_assoc, ← Finset.mul_sum]

theorem value_tensorLagrangeToWkp_ae {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ} {r : ℕ}
    (hab : ∀ k, a k < b k) (hM : ∀ k, 1 ≤ M k) (hr : 1 ≤ r) (c : CartesianNodeIdx M r → ℝ) :
    (TauCeti.Wkp.value 1 (tensorLagrangeToWkp a b M r hab hM hr c) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (openBox a b : Set _)]
      tensorLagrangeFun a b M r c :=
  (exists_wkp_one_of_lipschitzWith (openBox a b) (isBounded_openBox a b)
    (tensorLagrangeFun a b M r c) (exists_lipschitzWith_tensorLagrangeFun hab hM hr c)).choose_spec

theorem restrictL_tensorLagrangeToWkp_eq_polyToWkp {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ}
    {r : ℕ} (hab : ∀ k, a k < b k) (hM : ∀ k, 1 ≤ M k) (hr : 1 ≤ r)
    (c : CartesianNodeIdx M r → ℝ) (α : CartesianCellIdx M) :
    TauCeti.Wkp.restrictL (meshCell_le hab α) 1 (tensorLagrangeToWkp a b M r hab hM hr c) =
      polyToWkp (meshCell a b M α) (meshCell_def a b M α ▸ isBounded_openBox _ _) 1
        (cellCoordPoly a b M r c α) := by
  refine TauCeti.Wkp.restrictL_eq_of_value_ae_eq_restrict (meshCell_le hab α) 1
    (value_tensorLagrangeToWkp_ae hab hM hr c) ?_
  filter_upwards [value_polyToWkp_ae (meshCell a b M α)
    (meshCell_def a b M α ▸ isBounded_openBox _ _) 1 (cellCoordPoly a b M r c α),
    ae_restrict_mem (meshCell a b M α).isOpen.measurableSet] with x hx hmem
  exact hx.trans (cellCoordPoly_eq_tensorLagrangeFun hab hM hr c α hmem)

theorem tensorLagrangeToWkp_interp_eq_polyToWkp {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ}
    {r : ℕ} (hab : ∀ k, a k < b k) (hM : ∀ k, 1 ≤ M k) (hr : 1 ≤ r)
    (q : coordPolySubmodule (fun _ : Fin d ↦ r)) :
    tensorLagrangeToWkp a b M r hab hM hr (fun ν ↦ q.val (cartesianNode a b M r ν)) =
      polyToWkp (openBox a b) (isBounded_openBox a b) 1 q := by
  apply TauCeti.Wkp.ext 1; apply Lp.ext
  filter_upwards [value_tensorLagrangeToWkp_ae hab hM hr (fun ν ↦ q.val (cartesianNode a b M r ν)),
    value_polyToWkp_ae (openBox a b) (isBounded_openBox a b) 1 q,
    ae_restrict_mem (openBox a b).isOpen.measurableSet] with x h1 h2 hx
  rw [h1, h2]; exact tensorLagrangeInterp_mem_coordPolySubmodule hab hM hr q.property
      (subset_closure hx)

theorem boxAffineMap_cartesianNode_unitCube {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ} {r : ℕ}
    (hM : ∀ k, 1 ≤ M k) (hr : 1 ≤ r) (α : CartesianCellIdx M) (m : CartesianNodeIdx (fun _ ↦ 1) r) :
    boxAffineMap (cellLower a b M α) (cellUpper a b M α) (cartesianNode 0 1 (fun _ ↦ 1) r m) =
      cartesianNode a b M r fun k ↦
        ⟨r * (α k).val + (m k).val, by nlinarith [(α k).isLt, (m k).isLt]⟩ := by
  ext k
  have hMk : (M k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hM k; omega)
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [boxAffineMap_apply, cellUpper_sub_cellLower, cellLower_apply]
  simp only [cartesianNode_apply, uniformNode1D_apply, Pi.zero_apply, Pi.one_apply, Nat.mul_one,
    sub_zero, zero_add, coarseKnot1D_apply, Fin.val_castSucc, Nat.cast_add, Nat.cast_mul]
  field_simp [hMk, hr0]; ring

theorem tensorLagrangeFun_comp_boxAffineMap_cell {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ}
    {r : ℕ} (hab : ∀ k, a k < b k) (hM : ∀ k, 1 ≤ M k) (hr : 1 ≤ r)
    (c : CartesianNodeIdx M r → ℝ) (α : CartesianCellIdx M) {xhat : EuclideanSpace ℝ (Fin d)}
    (hxhat : xhat ∈ closure (openBox (0 : Fin d → ℝ) (1 : Fin d → ℝ) :
      Set (EuclideanSpace ℝ (Fin d)))) :
    tensorLagrangeFun a b M r c (boxAffineMap (cellLower a b M α) (cellUpper a b M α) xhat) =
      tensorLagrangeFun (0 : Fin d → ℝ) (1 : Fin d → ℝ) (fun _ ↦ 1) r
        (fun m ↦ c fun k ↦ ⟨r * (α k).val + (m k).val, by nlinarith [(α k).isLt, (m k).isLt]⟩)
        xhat := by
  have hx_Icc : ∀ k, xhat k ∈ Set.Icc (0 : ℝ) 1 := by
    rw [closure_openBox (a := (0 : Fin d → ℝ)) (b := 1) fun _ ↦ zero_lt_one] at hxhat
    exact fun k ↦ hxhat k
  let P : CartesianNodeIdx M r → Prop := fun ν ↦
    ∀ k, r * (α k).val ≤ (ν k).val ∧ (ν k).val ≤ r * ((α k).val + 1)
  let T := boxAffineMap (cellLower a b M α) (cellUpper a b M α) xhat
  have hbasis : ∀ ν : CartesianNodeIdx M r, tensorLagrangeBasis a b M r ν T =
      if h : P ν then ∏ k : Fin d,
        (refLagrangePoly r ⟨(ν k).val - r * (α k).val, cell_sub_lt (h k)⟩).eval (xhat k) else 0 :=
    fun ν ↦ by
      rw [tensorLagrangeBasis_apply]
      have hcoord : ∀ k, globalLagrange1D (a k) (b k) (M k) r (ν k) (T k) =
          if h : r * (α k).val ≤ (ν k).val ∧ (ν k).val ≤ r * ((α k).val + 1) then
            (refLagrangePoly r ⟨(ν k).val - r * (α k).val, cell_sub_lt h⟩).eval (xhat k) else 0 :=
        fun k ↦ by
          dsimp only [T]; rw [boxAffineMap_apply, cellUpper_sub_cellLower, cellLower_apply]
          exact globalLagrange1D_cellAffine (hab k) (hM k) hr (α k) (ν k) (hx_Icc k)
      simp_rw [hcoord]
      by_cases hP : P ν
      · rw [dite_eq_left_of_eq_true (eq_true hP)]
        exact Finset.prod_congr rfl fun k _ ↦ dite_eq_left_of_eq_true (eq_true (hP k))
      · rw [dite_eq_right_of_eq_false (eq_false hP)]
        obtain ⟨k, hk⟩ := Classical.not_forall.mp hP
        exact Finset.prod_eq_zero (Finset.mem_univ k) (dite_eq_right_of_eq_false (eq_false hk))
  let S : Finset (CartesianNodeIdx M r) := Finset.univ.filter P
  have hsub : tensorLagrangeFun a b M r c T = ∑ ν ∈ S, c ν * tensorLagrangeBasis a b M r ν T := by
    rw [tensorLagrangeFun_apply]
    exact (Finset.sum_subset (Finset.filter_subset _ _) fun ν _ hν ↦ by
      rw [hbasis ν, dite_eq_right_of_eq_false (eq_false (by simpa [S] using hν)), mul_zero]).symm
  rw [hsub, tensorLagrangeFun_apply]; symm
  let f : CartesianNodeIdx (fun _ ↦ 1) r → CartesianNodeIdx M r := fun m k ↦
    ⟨r * (α k).val + (m k).val, by nlinarith [(α k).isLt, (m k).isLt]⟩
  let g : CartesianNodeIdx M r → CartesianNodeIdx (fun _ ↦ 1) r := fun ν k ↦
    if h : P ν then ⟨(ν k).val - r * (α k).val, by have := cell_sub_lt (h k); simp; omega⟩ else 0
  have hm_all : ∀ m, P (f m) := fun m k ↦ ⟨le_self_add, by dsimp [f]; nlinarith [(m k).isLt]⟩
  refine Finset.sum_nbij' f g
    (fun m _ ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_all m⟩))
    (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
    (fun m _ ↦ by
      funext k; dsimp [g]; rw [dite_eq_left_of_eq_true (eq_true (hm_all m))]
      exact Fin.ext (by simp [f]))
    (fun ν hν ↦ by
      have hP : P ν := (Finset.mem_filter.mp (Finset.mem_coe.mp hν)).2
      funext k; apply Fin.ext; dsimp only [f, g]
      split_ifs; have := (hP k).1; dsimp; omega)
    fun m _ ↦ ?_
  rw [hbasis (f m), dite_eq_left_of_eq_true (eq_true (hm_all m)), tensorLagrangeBasis_apply]
  congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hx1 : xhat k =
      coarseKnot1D 0 1 1 (0 : Fin 1).castSucc + ((1 - 0 : ℝ) / (1 : ℕ)) * xhat k := by simp
  have hm_cell : r * (0 : Fin 1).val ≤ (m k).val ∧ (m k).val ≤ r * ((0 : Fin 1).val + 1) :=
    ⟨Nat.zero_le _, by have := (m k).isLt; dsimp at this; omega⟩
  have heq := globalLagrange1D_cellAffine (a := (0 : ℝ)) (b := 1) zero_lt_one le_rfl hr
    (0 : Fin 1) (m k) (hx_Icc k)
  rw [← hx1, dite_eq_left_of_eq_true (eq_true hm_cell)] at heq
  simp only [Pi.zero_apply, Pi.one_apply, heq]; congr 2; exact Fin.ext (by simp [f])

theorem tensorLagrangeInterp_comp_boxAffineMap_cell {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ}
    {r : ℕ} (hab : ∀ k, a k < b k) (hM : ∀ k, 1 ≤ M k) (hr : 1 ≤ r)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (α : CartesianCellIdx M) {xhat : EuclideanSpace ℝ (Fin d)}
    (hxhat : xhat ∈ closure (openBox (0 : Fin d → ℝ) (1 : Fin d → ℝ) :
      Set (EuclideanSpace ℝ (Fin d)))) :
    tensorLagrangeInterp a b M r u (boxAffineMap (cellLower a b M α) (cellUpper a b M α) xhat) =
      tensorLagrangeInterp (0 : Fin d → ℝ) (1 : Fin d → ℝ) (fun _ ↦ 1) r
        (u ∘ boxAffineMap (cellLower a b M α) (cellUpper a b M α)) xhat := by
  rw [tensorLagrangeInterp_apply, tensorLagrangeFun_comp_boxAffineMap_cell hab hM hr _ α hxhat]
  exact congrArg (fun c' ↦ tensorLagrangeFun 0 1 (fun _ ↦ 1) r c' xhat)
    (funext fun m ↦ congrArg u (boxAffineMap_cartesianNode_unitCube hM hr α m).symm)

end CartesianMesh

/-! ### 3. Stability, Inverse Inequality, and Witnesses -/

section StabilityAndInverse

theorem sobolevSeminorm_zero_tensorLagrangeToWkp_le {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ}
    {r : ℕ} (hab : ∀ k, a k < b k) (hM : ∀ k, 1 ≤ M k) (hr : 1 ≤ r)
    (c : CartesianNodeIdx M r → ℝ) {B : ℝ} (hc : ∀ ν, |c ν| ≤ B) :
    sobolevSeminorm (openBox a b) 0 1 (Nat.zero_le 1)
        (tensorLagrangeToWkp a b M r hab hM hr c) ≤
      (refLebesgueConst r) ^ d * (∏ k : Fin d, (b k - a k)) ^ ((1 : ℝ) / 2) * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hc (fun _ ↦ 0))
  let Mbound : ℝ := (refLebesgueConst r) ^ d * B
  have hvol_nn : 0 ≤ ∏ k : Fin d, (b k - a k) :=
    Finset.prod_nonneg fun k _ ↦ sub_nonneg.mpr (hab k).le
  have hsq : ‖TauCeti.Wkp.value 1 (tensorLagrangeToWkp a b M r hab hM hr c)‖ ^ 2 ≤
      Mbound ^ 2 * ∏ k : Fin d, (b k - a k) := by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
    calc ∫ x in (openBox a b : Set (EuclideanSpace ℝ (Fin d))),
          ‖TauCeti.Wkp.value 1 (tensorLagrangeToWkp a b M r hab hM hr c) x‖ ^ 2
        ≤ ∫ _x in (openBox a b : Set (EuclideanSpace ℝ (Fin d))), Mbound ^ 2 := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
            (integrableOn_const (volume_openBox_ne_top a b)) ?_
          filter_upwards [value_tensorLagrangeToWkp_ae hab hM hr c] with x hx
          rw [hx, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_tensorLagrangeFun_le hab hM hr c hc x) 2
      _ = Mbound ^ 2 * ∏ k : Fin d, (b k - a k) := by
          simp [measureReal_def, volume_openBox_of_le (fun k ↦ (hab k).le),
            ENNReal.toReal_ofReal hvol_nn, mul_comm]
  have hpow : ((∏ k : Fin d, (b k - a k)) ^ ((1 : ℝ) / 2)) ^ 2 = ∏ k : Fin d, (b k - a k) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hvol_nn]; norm_num
  dsimp [Mbound] at hsq
  rw [sobolevSeminorm_zero_order]
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (mul_nonneg
    (pow_nonneg (refLebesgueConst_pos r).le d) (Real.rpow_nonneg hvol_nn _)) hB) (hsq.trans_eq ?_)
  calc (refLebesgueConst r ^ d * B) ^ 2 * ∏ k : Fin d, (b k - a k)
      = (refLebesgueConst r ^ d) ^ 2 * ((∏ k : Fin d, (b k - a k)) ^ ((1 : ℝ) / 2)) ^ 2 *
          B ^ 2 := by rw [hpow]; ring
    _ = (refLebesgueConst r ^ d * (∏ k : Fin d, (b k - a k)) ^ ((1 : ℝ) / 2) * B) ^ 2 := by ring

/-- Global scale-invariant `H^1`–`L^2` inverse inequality for tensor-product `Q_r` Lagrange
functions on aspect-ratio-bounded Cartesian hyperrectangle meshes. -/
theorem exists_tensorLagrange_inverse_ineq_const {d r : ℕ} (hd : 0 < d) (hr : 1 ≤ r)
    {γ : ℝ} (hγ1 : 1 ≤ γ) :
    ∃ C_inv > 0, ∀ (a b : Fin d → ℝ) (M : Fin d → ℕ) (hab : ∀ k, a k < b k)
      (hM : ∀ k, 1 ≤ M k),
      HasBoundedAspectRatio (fun _ ↦ 0) (fun k ↦ (b k - a k) / (M k : ℝ)) γ →
      ∀ c : CartesianNodeIdx M r → ℝ,
        sobolevSeminorm (openBox a b) 1 1 le_rfl (tensorLagrangeToWkp a b M r hab hM hr c) ≤
          C_inv * (cartesianMeshSize a b M)⁻¹ *
            sobolevSeminorm (openBox a b) 0 1 (Nat.zero_le 1)
              (tensorLagrangeToWkp a b M r hab hM hr c) := by
  obtain ⟨C_inv, hC_inv, hpoly⟩ := exists_poly_inverse_ineq_const hd (fun _ : Fin d ↦ r) 1 hγ1
  refine ⟨C_inv, hC_inv, fun a b M hab hM hγ c ↦ ?_⟩
  let U := tensorLagrangeToWkp a b M r hab hM hr c
  have hh_pos : 0 < cartesianMeshSize a b M := cartesianMeshSize_pos hd hab hM
  have hcell_sq : ∀ α : CartesianCellIdx M,
      sobolevSeminorm (meshCell a b M α) 1 1 le_rfl
          (TauCeti.Wkp.restrictL (meshCell_le hab α) 1 U) ^ 2 ≤
        (C_inv * (cartesianMeshSize a b M)⁻¹) ^ 2 *
          sobolevSeminorm (meshCell a b M α) 0 1 (Nat.zero_le 1)
            (TauCeti.Wkp.restrictL (meshCell_le hab α) 1 U) ^ 2 := fun α ↦ by
    rw [restrictL_tensorLagrangeToWkp_eq_polyToWkp hab hM hr c α]
    have hloc := hpoly (cellLower a b M α) (cellUpper a b M α)
      ((hasBoundedAspectRatio_meshCell_iff a b M α γ).mpr hγ) (cellCoordPoly a b M r c α)
    rw [boxMeshSize_meshCell, show -((1 : ℕ) : ℤ) = -1 from rfl, zpow_neg_one] at hloc
    dsimp only [meshCell]; rw [← mul_pow]
    exact pow_le_pow_left₀ (sobolevSeminorm_nonneg _ _ _ _ _) hloc 2
  refine le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (by positivity) (sobolevSeminorm_nonneg _ _ _ _ _)) ?_
  rw [mul_pow, sobolevSeminorm_sq_eq_sum_meshCell hab hM 1 1 le_rfl U,
    sobolevSeminorm_sq_eq_sum_meshCell hab hM 0 1 (Nat.zero_le 1) U, Finset.mul_sum]
  exact Finset.sum_le_sum fun α _ ↦ hcell_sq α

end StabilityAndInverse

section Witnesses

private lemma norm_ae_ne_zero_openBox {d : ℕ} {a b : Fin d → ℝ} {F : Type*}
    [NormedAddCommGroup F] (f : EuclideanSpace ℝ (Fin d) → F) (hf : Continuous f)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ openBox a b) (hne : f x₀ ≠ 0)
    (hae : f =ᵐ[volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin d)))] 0) : False := by
  have hpos :=
    ((openBox a b).isOpen.inter (isOpen_ne.preimage hf)).measure_pos volume ⟨x₀, hx₀, hne⟩
  have hae' : ∀ᵐ x ∂volume.restrict (openBox a b : Set _), f x = 0 := hae
  rw [ae_restrict_iff' (openBox a b).isOpen.measurableSet] at hae'
  exact hpos.ne' (by simpa [ae_iff, not_imp, Set.inter_def] using hae')

/-- Non-vacuity witness on `(0, 1)^2` with `r = 1`, `M = ![2, 2]`: bounded aspect ratio `γ = 1`,
`cartesianMeshSize = 1 / 2`, Kronecker delta and partition of unity, and strictly positive `L^2`
norm and `H^1` seminorm for `tensorLagrangeToWkp`. -/
theorem exists_tensorLagrange_unitSquare_witness :
    let a : Fin 2 → ℝ := 0
    let b : Fin 2 → ℝ := 1
    let M : Fin 2 → ℕ := ![2, 2]
    let c : CartesianNodeIdx M 1 → ℝ := fun ν ↦ (cartesianNode a b M 1 ν) 0
    let U := tensorLagrangeToWkp a b M 1 (fun _ ↦ zero_lt_one)
      (fun k ↦ by fin_cases k <;> decide) le_rfl c
    HasBoundedAspectRatio (fun _ ↦ 0) (fun k ↦ (b k - a k) / (M k : ℝ)) 1 ∧
      cartesianMeshSize a b M = 1 / 2 ∧
      tensorLagrangeBasis a b M 1 (fun _ ↦ 1) (cartesianNode a b M 1 (fun _ ↦ 1)) = 1 ∧
      tensorLagrangeBasis a b M 1 (fun _ ↦ 1) (cartesianNode a b M 1 0) = 0 ∧
      ∑ ν : CartesianNodeIdx M 1,
        tensorLagrangeBasis a b M 1 ν (WithLp.toLp 2 ![1 / 3, 1 / 4]) = 1 ∧
      0 < sobolevSeminorm (openBox a b) 0 1 (Nat.zero_le 1) U ∧
      0 < sobolevSeminorm (openBox a b) 1 1 le_rfl U := by
  intro a b M c U
  have hab : ∀ k : Fin 2, a k < b k := fun _ ↦ zero_lt_one
  have hM : ∀ k : Fin 2, 1 ≤ M k := fun k ↦ by fin_cases k <;> decide
  have hmesh : cartesianMeshSize a b M = 1 / 2 := by
    rw [cartesianMeshSize_def, boxMeshSize_def]; split_ifs with h
    · exact le_antisymm (Finset.sup'_le _ _ fun k _ ↦ by fin_cases k <;> norm_num [a, b, M])
        (le_trans (by norm_num [a, b, M])
          (Finset.le_sup' (fun k : Fin 2 ↦ (b k - a k) / (M k : ℝ) - 0) (Finset.mem_univ 0)))
    · exact absurd ⟨0, Finset.mem_univ _⟩ h
  have hγ : HasBoundedAspectRatio (fun _ ↦ 0) (fun k ↦ (b k - a k) / (M k : ℝ)) 1 := by
    rw [hasBoundedAspectRatio_iff, ← cartesianMeshSize_def, hmesh]
    exact ⟨zero_lt_one, fun k ↦ by fin_cases k <;> norm_num [a, b, M],
      fun k ↦ by fin_cases k <;> norm_num [a, b, M]⟩
  have hkron1 : tensorLagrangeBasis a b M 1 (fun _ ↦ 1) (cartesianNode a b M 1 (fun _ ↦ 1)) = 1 :=
    by rw [tensorLagrangeBasis_cartesianNode hab hM le_rfl]; simp
  have hkron0 : tensorLagrangeBasis a b M 1 (fun _ ↦ 1) (cartesianNode a b M 1 0) = 0 := by
    rw [tensorLagrangeBasis_cartesianNode hab hM le_rfl]
    exact ite_eq_right_iff.mpr fun heq ↦ absurd (congr_fun heq 0) (by decide)
  have hpou : ∑ ν : CartesianNodeIdx M 1,
      tensorLagrangeBasis a b M 1 ν (WithLp.toLp 2 ![1 / 3, 1 / 4]) = 1 :=
    sum_tensorLagrangeBasis hab hM le_rfl _
  let q : coordPolySubmodule (fun _ : Fin 2 ↦ 1) :=
    ⟨monomialFun ![1, 0], monomialFun_mem_coordPolySubmodule fun i ↦ by fin_cases i <;> decide⟩
  have hq_eq : ∀ x : EuclideanSpace ℝ (Fin 2), q.val x = x 0 := fun x ↦ by
    simp [q, monomialFun_def, Fin.prod_univ_two]
  have hU_eq : U = polyToWkp (openBox a b) (isBounded_openBox a b) 1 q := by
    change tensorLagrangeToWkp a b M 1 hab hM le_rfl c = _
    rw [show c = fun ν ↦ q.val (cartesianNode a b M 1 ν) from funext fun ν ↦ (hq_eq _).symm]
    exact tensorLagrangeToWkp_interp_eq_polyToWkp hab hM le_rfl q
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
  have hx₀ : x₀ ∈ openBox a b := mem_openBox_iff.mpr fun _ ↦ by norm_num [x₀, a, b]
  have hpos0 : 0 < sobolevSeminorm (openBox a b) 0 1 (Nat.zero_le 1) U := by
    refine lt_of_le_of_ne (sobolevSeminorm_nonneg _ _ _ _ _) (Ne.symm fun h0 ↦ ?_)
    rw [hU_eq, sobolevSeminorm_zero_order, norm_eq_zero] at h0
    have hae : q.val =ᵐ[volume.restrict (openBox a b : Set _)] 0 := by
      filter_upwards [value_polyToWkp_ae (openBox a b) (isBounded_openBox a b) 1 q,
        Lp.coeFn_zero ℝ 2 (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin 2))))] with
        x hx hzx
      rw [← hx, h0, hzx]
    exact norm_ae_ne_zero_openBox q.val
        (contDiff_of_mem_coordPolySubmodule q.property).continuous hx₀
      (by rw [hq_eq]; norm_num [x₀]) hae
  have hpos1 : 0 < sobolevSeminorm (openBox a b) 1 1 le_rfl U := by
    refine lt_of_le_of_ne (sobolevSeminorm_nonneg _ _ _ _ _) (Ne.symm fun h0 ↦ ?_)
    have hcd : ContDiffOn ℝ 1 q.val (openBox a b) :=
      ((contDiff_of_mem_coordPolySubmodule q.property).of_le (by simp)).contDiffOn
    rw [hU_eq, sobolevSeminorm_of_contDiffOn (openBox a b) 1 1 le_rfl _ hcd
      (value_polyToWkp_ae (openBox a b) (isBounded_openBox a b) 1 q)] at h0
    have hfin : IsFiniteMeasure (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin 2)))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (volume_openBox_ne_top a b).lt_top⟩
    have hcont : Continuous (iteratedFDeriv ℝ 1 q.val) :=
      (contDiff_of_mem_coordPolySubmodule q.property).continuous_iteratedFDeriv (m := 1) (by simp)
    have hmem1 : MemLp (iteratedFDeriv ℝ 1 q.val) 2 (volume.restrict (openBox a b : Set _)) := by
      obtain ⟨y₀, _, hy₀⟩ := (isBounded_openBox a b).isCompact_closure.exists_isMaxOn
        ⟨x₀, subset_closure hx₀⟩ hcont.norm.continuousOn
      exact MemLp.of_bound hcont.aestronglyMeasurable ‖iteratedFDeriv ℝ 1 q.val y₀‖
        ((ae_restrict_mem (openBox a b).isOpen.measurableSet).mono
          fun x hx ↦ hy₀ (subset_closure hx))
    have hae0 : iteratedFDeriv ℝ 1 q.val =ᵐ[volume.restrict (openBox a b : Set _)] 0 :=
      (eLpNorm_eq_zero_iff (p := 2) (by norm_num)).mp
        ((ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right hmem1.eLpNorm_ne_top)
    have hne : iteratedFDeriv ℝ 1 q.val x₀ ≠ 0 := fun hzero ↦ by
      let v₁ : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1)
      have h1 : iteratedFDeriv ℝ 1 q.val x₀ v₁ = 0 := by rw [hzero]; simp
      have hf : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) x₀ :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt
      have h2 : iteratedFDeriv ℝ 1 q.val x₀ v₁ = 1 := by
        rw [iteratedFDeriv_one_apply,
          show q.val = fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 from funext hq_eq, hf.fderiv]; rfl
      linarith
    exact norm_ae_ne_zero_openBox (iteratedFDeriv ℝ 1 q.val) hcont hx₀ hne hae0
  exact ⟨hγ, hmesh, hkron1, hkron0, hpou, hpos0, hpos1⟩

/-- Negative witness showing the degree hypothesis `1 ≤ r` is sharp: at `r = 0`, nodal
interpolation fails to reproduce the linear polynomial `X` on `[0, 1]`. -/
theorem exists_not_reproduce_linear_zero_degree_witness :
    ∑ j : Fin (0 * 1 + 1),
      Polynomial.X.eval (uniformNode1D 0 1 1 0 j) * globalLagrange1D 0 1 1 0 j 1 ≠
      Polynomial.X.eval 1 := by
  have h0 : ∀ j, globalLagrange1D 0 1 1 0 j 1 = 0 := fun j ↦ by
    rw [globalLagrange1D_def]; split_ifs with h
    · exfalso; have := h.2.2.1; omega
    · rfl
  simp [h0]

/-- Negative witness showing that an anisotropic Cartesian partition on `(0, 1)^2` fails
`HasBoundedAspectRatio` for any `γ > 0`. -/
theorem exists_not_hasBoundedAspectRatio_mesh_witness (γ : ℝ) (hγ : 0 < γ) :
    ∃ (M : Fin 2 → ℕ), (∀ k, 1 ≤ M k) ∧
      ¬ HasBoundedAspectRatio (fun _ ↦ 0)
        (fun k ↦ ((1 : Fin 2 → ℝ) k - (0 : Fin 2 → ℝ) k) / (M k : ℝ)) γ := by
  refine ⟨![1, Nat.ceil (2 * γ) + 1], fun k ↦ by fin_cases k <;> simp, fun h ↦ ?_⟩
  rw [hasBoundedAspectRatio_iff, ← cartesianMeshSize_def] at h
  have h1 := le_boxMeshSize (fun _ : Fin 2 ↦ (0 : ℝ)) (fun k ↦
    ((1 : Fin 2 → ℝ) k - (0 : Fin 2 → ℝ) k) / ((![1, Nat.ceil (2 * γ) + 1] : Fin 2 → ℕ) k : ℝ)) 0
  rw [← cartesianMeshSize_def] at h1
  have h2 := h.2.2 1
  simp only [Pi.one_apply, Pi.zero_apply, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Nat.cast_one, div_one, Nat.cast_add] at h1 h2
  have hlt1 : γ * (1 / ((Nat.ceil (2 * γ) : ℝ) + 1)) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]; linarith [Nat.le_ceil (2 * γ)]
  linarith [h1.trans h2]

end Witnesses
end FiniteElement
end
