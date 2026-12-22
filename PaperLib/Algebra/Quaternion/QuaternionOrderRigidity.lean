module

public import PaperLib.Algebra.Quaternion.QuaternionOrder
public import PaperLib.Analysis.Complex.Fuchsian.LimitSet

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import PaperLib.Topology.SurfaceMappingClass.HyperbolicAxis
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Affine
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation

/-!
# Axis-Automorphism Rigidity and Isoaxial Commensurability for Quaternion Orders

This module proves the geometric rigidity theorems for norm-`1` unit groups `Q.unitSubgroup` of
split quaternion orders `Q : PaperLib.Fuchsian.QuaternionOrder` in `PSL(2, ℝ)` solely under
standard Lean axioms:

* Whenever `Fuchsian.axisSet Q.unitSubgroup` is nonempty, the axis-automorphism group
  `Fuchsian.autAxes Q.unitSubgroup` coincides with `Q.projectiveGroup`, and therefore with
  `Subgroup.Commensurable.commensurator Q.unitSubgroup`.
* Whenever two split quaternion orders `Q₁, Q₂` have unit groups with the same nonempty set of
  hyperbolic axes (`Fuchsian.IsIsoaxial Q₁.unitSubgroup Q₂.unitSubgroup`), their unit groups are
  commensurable in `PSL(2, ℝ)`.

## Main results

* `PaperLib.Fuchsian.QuaternionOrder.autAxes_eq_projectiveGroup`
* `PaperLib.Fuchsian.QuaternionOrder.commensurator_eq_autAxes`
* `PaperLib.Fuchsian.QuaternionOrder.commensurable_unitSubgroup_of_isIsoaxial`

## References

* D. D. Long and A. W. Reid (1998), *On Fuchsian groups with the same set of axes*,
  Bull. London Math. Soc. 30 (1998), no. 5, 533--538. DOI: `10.1112/s002460939800455x`.
* C. Maclachlan and A. W. Reid (2003), *The Arithmetic of Hyperbolic 3-Manifolds*,
  Graduate Texts in Mathematics 219, Springer-Verlag, New York, 2003, §8.2--§8.4.
  DOI: `10.1007/978-1-4757-6720-9`.
-/

public section

noncomputable section

open Matrix MulAction Set Subgroup TauCeti TauCeti.UpperHalfPlane Topology UpperHalfPlane
open scoped MatrixGroups Pointwise Real

namespace PaperLib.Fuchsian.QuaternionOrder

/-! ### 1. Traceless Parts of Hyperbolic Elements and General Position in `sl₂(ℝ)` -/

/-- The traceless part `A - (tr A / 2) • I` of a matrix in `M₂(ℝ)`. -/
private def sl2Part (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  M - (Matrix.trace M / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

private lemma trace_sl2Part (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix.trace (sl2Part M) = 0 := by
  simp [sl2Part, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]

private lemma sl2Part_neg (M : Matrix (Fin 2) (Fin 2) ℝ) : sl2Part (-M) = -sl2Part M := by
  simp [sl2Part, Matrix.trace_neg, neg_div, sub_eq_add_neg, add_comm]

private lemma sl2Part_conj (G : SL(2, ℝ)) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    sl2Part ((G : Matrix (Fin 2) (Fin 2) ℝ) * M *
      ((G⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) =
      (G : Matrix (Fin 2) (Fin 2) ℝ) * sl2Part M *
        ((G⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := by
  have htr : Matrix.trace ((G : Matrix (Fin 2) (Fin 2) ℝ) * M *
      ((G⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) = Matrix.trace M := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, one_mul]
  rw [sl2Part, sl2Part, htr, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
    ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]

private lemma sl2Part_dilation (t : ℝ) :
    sl2Part (Matrix.SpecialLinearGroup.dilation t : Matrix (Fin 2) (Fin 2) ℝ) =
      Real.sinh (t / 2) • Matrix.of ![![(1 : ℝ), 0], ![0, -1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Part, Matrix.SpecialLinearGroup.coe_dilation, Matrix.trace_fin_two, Real.sinh_eq] <;>
    ring

/-- Two hyperbolic elements of `PSL(2, ℝ)` with the same axis have proportional traceless parts. -/
private lemma exists_smul_sl2Part_of_same_axis {A₁ A₂ : SL(2, ℝ)}
    (h₁ : IsHyperbolic (A₁ : PSL(2, ℝ))) (h₂ : IsHyperbolic (A₂ : PSL(2, ℝ)))
    (hax : Set.range (geodesicLine (hyperbolicAxis h₁)) =
      Set.range (geodesicLine (hyperbolicAxis h₂))) :
    ∃ c : ℝ, c ≠ 0 ∧ sl2Part (A₂ : Matrix (Fin 2) (Fin 2) ℝ) =
      c • sl2Part (A₁ : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hconj₁ := eq_conj_dilation_translationLength h₁
  have hconj₂ := eq_conj_dilation_translationLength h₂
  obtain ⟨H, hH⟩ := QuotientGroup.mk_surjective (hyperbolicAxis h₁)
  have hA₁_eq : (A₁ : PSL(2, ℝ)) =
      ((H * Matrix.SpecialLinearGroup.dilation (translationLength h₁) * H⁻¹ : SL(2, ℝ)) :
        PSL(2, ℝ)) := by
    simpa [hH] using hconj₁
  have hA₂_eq : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      (A₂ : PSL(2, ℝ)) =
        ((H * Matrix.SpecialLinearGroup.dilation (ε * translationLength h₂) * H⁻¹ : SL(2, ℝ)) :
          PSL(2, ℝ)) := by
    rcases TopologicalSpace.eq_mul_dilation_or_pslS_of_range_geodesicLine_eq hax with
      ⟨r, hr⟩ | ⟨r, hr⟩
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [one_mul]
      conv_lhs => rw [hconj₂, hr, ← hH]
      have hcomm : ((Matrix.SpecialLinearGroup.dilation r : SL(2, ℝ)) : PSL(2, ℝ)) *
          ((Matrix.SpecialLinearGroup.dilation (translationLength h₂) : SL(2, ℝ)) : PSL(2, ℝ)) *
          ((Matrix.SpecialLinearGroup.dilation r : SL(2, ℝ)) : PSL(2, ℝ))⁻¹ =
          ((Matrix.SpecialLinearGroup.dilation (translationLength h₂) : SL(2, ℝ)) : PSL(2, ℝ)) := by
        rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
          Matrix.SpecialLinearGroup.dilation_inv, ← Matrix.SpecialLinearGroup.dilation_add,
          ← Matrix.SpecialLinearGroup.dilation_add, add_neg_cancel_comm]
      calc ((H : PSL(2, ℝ)) * ↑(Matrix.SpecialLinearGroup.dilation r)) *
              ↑(Matrix.SpecialLinearGroup.dilation (translationLength h₂)) *
              ((H : PSL(2, ℝ)) * ↑(Matrix.SpecialLinearGroup.dilation r))⁻¹
          = (H : PSL(2, ℝ)) * (↑(Matrix.SpecialLinearGroup.dilation r) *
              ↑(Matrix.SpecialLinearGroup.dilation (translationLength h₂)) *
              (↑(Matrix.SpecialLinearGroup.dilation r))⁻¹) * (H : PSL(2, ℝ))⁻¹ := by group
        _ = (H : PSL(2, ℝ)) * ↑(Matrix.SpecialLinearGroup.dilation (translationLength h₂)) *
              (H : PSL(2, ℝ))⁻¹ := by rw [hcomm]
        _ = _ := rfl
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [neg_one_mul]
      conv_lhs => rw [hconj₂, hr, ← hH]
      have hcomm : ((Matrix.SpecialLinearGroup.dilation r : SL(2, ℝ)) : PSL(2, ℝ)) *
          ((Matrix.SpecialLinearGroup.dilation (translationLength h₂) : SL(2, ℝ)) : PSL(2, ℝ)) *
          ((Matrix.SpecialLinearGroup.dilation r : SL(2, ℝ)) : PSL(2, ℝ))⁻¹ =
          ((Matrix.SpecialLinearGroup.dilation (translationLength h₂) : SL(2, ℝ)) : PSL(2, ℝ)) := by
        rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
          Matrix.SpecialLinearGroup.dilation_inv, ← Matrix.SpecialLinearGroup.dilation_add,
          ← Matrix.SpecialLinearGroup.dilation_add, add_neg_cancel_comm]
      calc ((H : PSL(2, ℝ)) * TauCeti.pslS * ↑(Matrix.SpecialLinearGroup.dilation r)) *
              ↑(Matrix.SpecialLinearGroup.dilation (translationLength h₂)) *
              ((H : PSL(2, ℝ)) * TauCeti.pslS * ↑(Matrix.SpecialLinearGroup.dilation r))⁻¹
          = (H : PSL(2, ℝ)) * (TauCeti.pslS * (↑(Matrix.SpecialLinearGroup.dilation r) *
              ↑(Matrix.SpecialLinearGroup.dilation (translationLength h₂)) *
              (↑(Matrix.SpecialLinearGroup.dilation r))⁻¹) * TauCeti.pslS⁻¹) *
              (H : PSL(2, ℝ))⁻¹ := by group
        _ = (H : PSL(2, ℝ)) * (TauCeti.pslS *
              ↑(Matrix.SpecialLinearGroup.dilation (translationLength h₂)) * TauCeti.pslS) *
              (H : PSL(2, ℝ))⁻¹ := by rw [hcomm, TauCeti.pslS_inv]
        _ = (H : PSL(2, ℝ)) * ↑(Matrix.SpecialLinearGroup.dilation (-translationLength h₂)) *
              (H : PSL(2, ℝ))⁻¹ := by rw [TauCeti.UpperHalfPlane.pslS_mul_dilation_mul_pslS]
        _ = _ := rfl
  obtain ⟨ε, hε, hA₂_eq⟩ := hA₂_eq
  let D : Matrix (Fin 2) (Fin 2) ℝ :=
    (H : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.of ![![(1 : ℝ), 0], ![0, -1]] *
      ((H⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)
  have h1_form : ∃ s₁ : ℝ, (s₁ = 1 ∨ s₁ = -1) ∧
      sl2Part (A₁ : Matrix (Fin 2) (Fin 2) ℝ) =
        (s₁ * Real.sinh (translationLength h₁ / 2)) • D := by
    rcases Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff.mp hA₁_eq with heq | heq
    · refine ⟨1, Or.inl rfl, ?_⟩
      conv_lhs => rw [← heq]
      rw [one_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        sl2Part_conj, sl2Part_dilation, Matrix.mul_smul, Matrix.smul_mul]
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have hA : A₁ = -(H * Matrix.SpecialLinearGroup.dilation (translationLength h₁) * H⁻¹) := by
        rw [heq, neg_neg]
      conv_lhs => rw [hA]
      rw [neg_one_mul, Matrix.SpecialLinearGroup.coe_neg, sl2Part_neg,
        Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, sl2Part_conj,
        sl2Part_dilation, Matrix.mul_smul, Matrix.smul_mul, _root_.neg_smul]
  have h2_form : ∃ s₂ : ℝ, (s₂ = 1 ∨ s₂ = -1) ∧
      sl2Part (A₂ : Matrix (Fin 2) (Fin 2) ℝ) =
        (s₂ * Real.sinh (ε * translationLength h₂ / 2)) • D := by
    rcases Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff.mp hA₂_eq with heq | heq
    · refine ⟨1, Or.inl rfl, ?_⟩
      conv_lhs => rw [← heq]
      rw [one_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        sl2Part_conj, sl2Part_dilation, Matrix.mul_smul, Matrix.smul_mul]
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have hA : A₂ = -(H * Matrix.SpecialLinearGroup.dilation (ε * translationLength h₂) *
          H⁻¹) := by
        rw [heq, neg_neg]
      conv_lhs => rw [hA]
      rw [neg_one_mul, Matrix.SpecialLinearGroup.coe_neg, sl2Part_neg,
        Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, sl2Part_conj,
        sl2Part_dilation, Matrix.mul_smul, Matrix.smul_mul, _root_.neg_smul]
  obtain ⟨s₁, hs₁, h1_eq⟩ := h1_form
  obtain ⟨s₂, hs₂, h2_eq⟩ := h2_form
  have hsh₁ : Real.sinh (translationLength h₁ / 2) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (half_pos (translationLength_pos h₁))).ne'
  have hsh₂ : Real.sinh (ε * translationLength h₂ / 2) ≠ 0 := by
    rcases hε with rfl | rfl
    · rw [one_mul]; exact (Real.sinh_pos_iff.mpr (half_pos (translationLength_pos h₂))).ne'
    · rw [neg_one_mul, neg_div, Real.sinh_neg]
      exact neg_ne_zero.mpr (Real.sinh_pos_iff.mpr (half_pos (translationLength_pos h₂))).ne'
  have hs₁_ne : s₁ ≠ 0 := by rcases hs₁ with rfl | rfl <;> norm_num
  have hs₂_ne : s₂ ≠ 0 := by rcases hs₂ with rfl | rfl <;> norm_num
  refine ⟨(s₂ * Real.sinh (ε * translationLength h₂ / 2)) /
      (s₁ * Real.sinh (translationLength h₁ / 2)),
    div_ne_zero (mul_ne_zero hs₂_ne hsh₂) (mul_ne_zero hs₁_ne hsh₁), ?_⟩
  rw [h1_eq, h2_eq, smul_smul, div_mul_cancel₀ _ (mul_ne_zero hs₁_ne hsh₁)]

/-- Coordinate map `sl₂(ℝ) → ℝ³` given by `M ↦ (M 0 0, M 0 1, M 1 0)`. -/
private def sl2Coords (M : Matrix (Fin 2) (Fin 2) ℝ) : Fin 3 → ℝ :=
  ![M 0 0, M 0 1, M 1 0]

/-- `3 × 3` determinant of the coordinates of three traceless matrices. -/
private def sl2TripleDet (X Y Z : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  Matrix.det (Matrix.of ![sl2Coords X, sl2Coords Y, sl2Coords Z])

/-- Conjugation action `Ad : PSL(2, ℝ) → M₂(ℝ) → M₂(ℝ)` lifted from `SL(2, ℝ)`. -/
private def pslAd (g : PSL(2, ℝ)) (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Quotient.liftOn' g (fun A : SL(2, ℝ) ↦
    (A : Matrix (Fin 2) (Fin 2) ℝ) * M * ((A⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ))
    fun A B h ↦ by
      have hAB : (A : PSL(2, ℝ)) = (B : PSL(2, ℝ)) := Quotient.sound h
      rcases Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff.mp hAB with rfl | heq
      · rfl
      · subst heq; simp

private lemma pslAd_mk (A : SL(2, ℝ)) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    pslAd (A : PSL(2, ℝ)) M =
      (A : Matrix (Fin 2) (Fin 2) ℝ) * M * ((A⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) :=
  rfl

private lemma continuous_pslAd (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Continuous (fun g : PSL(2, ℝ) ↦ pslAd g M) := by
  refine continuous_quot_lift _ ?_
  have hcoe : Continuous fun A : SL(2, ℝ) ↦ (A : Matrix (Fin 2) (Fin 2) ℝ) :=
    continuous_subtypeVal
  exact (hcoe.mul continuous_const).mul (hcoe.comp continuous_inv)

private lemma linearIndependent_of_sl2TripleDet_ne_zero {X Y Z : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : sl2TripleDet X Y Z ≠ 0) :
    LinearIndependent ℝ ![X, Y, Z] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![sl2Coords X, sl2Coords Y, sl2Coords Z]
  have hvec : A.transpose.mulVec c = 0 := by
    ext j
    fin_cases j
    · have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hc
      simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sl2Coords] at h00 ⊢; linarith
    · have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hc
      simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sl2Coords] at h01 ⊢; linarith
    · have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) hc
      simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sl2Coords] at h10 ⊢; linarith
  have hdet' : A.transpose.det ≠ 0 := by rw [Matrix.det_transpose]; exact hdet
  have hc0 : c = 0 := by
    have hmul := congrArg (A.transpose⁻¹).mulVec hvec
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet'),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
  intro i; exact congrFun hc0 i

private lemma sl2TripleDet_smul (a b c : ℝ) (X Y Z : Matrix (Fin 2) (Fin 2) ℝ) :
    sl2TripleDet (a • X) (b • Y) (c • Z) = a * b * c * sl2TripleDet X Y Z := by
  simp only [sl2TripleDet, Matrix.det_fin_three, sl2Coords, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma range_geodesicLine_hyperbolicAxis_congr {g₁ g₂ : PSL(2, ℝ)} (h : g₁ = g₂)
    (h₁ : IsHyperbolic g₁) (h₂ : IsHyperbolic g₂) :
    Set.range (geodesicLine (hyperbolicAxis h₁)) =
      Set.range (geodesicLine (hyperbolicAxis h₂)) := by
  subst h; rfl

private lemma continuous_sl2TripleDet {X : Type*} [TopologicalSpace X]
    {f g h : X → Matrix (Fin 2) (Fin 2) ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous fun x ↦ sl2TripleDet (f x) (g x) (h x) := by
  have hM : Continuous fun x ↦ Matrix.of ![sl2Coords (f x), sl2Coords (g x), sl2Coords (h x)] := by
    refine continuous_matrix fun i j ↦ ?_
    have hf' : ∀ a b, Continuous fun x ↦ f x a b := fun a b ↦
      (continuous_apply b).comp ((continuous_apply a).comp hf)
    have hg' : ∀ a b, Continuous fun x ↦ g x a b := fun a b ↦
      (continuous_apply b).comp ((continuous_apply a).comp hg)
    have hh' : ∀ a b, Continuous fun x ↦ h x a b := fun a b ↦
      (continuous_apply b).comp ((continuous_apply a).comp hh)
    fin_cases i <;> fin_cases j <;> first | exact hf' _ _ | exact hg' _ _ | exact hh' _ _
  exact Continuous.matrix_det hM

private lemma exists_four_ad_J_general_position :
    ∃ M : Fin 4 → SL(2, ℝ),
      let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, -1]]
      sl2TripleDet (pslAd (M 0 : PSL(2, ℝ)) J) (pslAd (M 1 : PSL(2, ℝ)) J)
        (pslAd (M 2 : PSL(2, ℝ)) J) ≠ 0 ∧
      sl2TripleDet (pslAd (M 0 : PSL(2, ℝ)) J) (pslAd (M 1 : PSL(2, ℝ)) J)
        (pslAd (M 3 : PSL(2, ℝ)) J) ≠ 0 ∧
      sl2TripleDet (pslAd (M 0 : PSL(2, ℝ)) J) (pslAd (M 2 : PSL(2, ℝ)) J)
        (pslAd (M 3 : PSL(2, ℝ)) J) ≠ 0 ∧
      sl2TripleDet (pslAd (M 1 : PSL(2, ℝ)) J) (pslAd (M 2 : PSL(2, ℝ)) J)
        (pslAd (M 3 : PSL(2, ℝ)) J) ≠ 0 := by
  let M : Fin 4 → SL(2, ℝ) := ![
    1,
    ⟨Matrix.of ![![(1 : ℝ), 1], ![0, 1]], by rw [Matrix.det_fin_two]; norm_num⟩,
    ⟨Matrix.of ![![(1 : ℝ), 0], ![1, 1]], by rw [Matrix.det_fin_two]; norm_num⟩,
    ⟨Matrix.of ![![(2 : ℝ), 1], ![3, 2]], by rw [Matrix.det_fin_two]; norm_num⟩]
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, -1]]
  have hW : ∀ i : Fin 4, pslAd (M i : PSL(2, ℝ)) J =
      ![Matrix.of ![![(1 : ℝ), 0], ![0, -1]],
        Matrix.of ![![(1 : ℝ), -2], ![0, -1]],
        Matrix.of ![![(1 : ℝ), 0], ![2, -1]],
        Matrix.of ![![(7 : ℝ), -4], ![12, -7]]] i := fun i ↦ by
    fin_cases i <;>
    · rw [pslAd_mk, Matrix.SpecialLinearGroup.coe_inv]
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [M, J, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · rw [hW 0, hW 1, hW 2]; simp [sl2TripleDet, sl2Coords, Matrix.det_fin_three]
  · rw [hW 0, hW 1, hW 3]; simp [sl2TripleDet, sl2Coords, Matrix.det_fin_three]
  · rw [hW 0, hW 2, hW 3]; simp [sl2TripleDet, sl2Coords, Matrix.det_fin_three]
  · rw [hW 1, hW 2, hW 3]; simp [sl2TripleDet, sl2Coords, Matrix.det_fin_three]; norm_num

/-- Four hyperbolic elements in `Q.unitSubgroup` whose traceless parts are in general position
in `sl₂(ℝ)`. -/
private lemma exists_four_axes_general_position (Q : QuaternionOrder)
    (hne : (Fuchsian.axisSet Q.unitSubgroup).Nonempty) :
    ∃ (e : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ) (γ : Fin 4 → PSL(2, ℝ)),
      (∀ i, IsHyperbolic (γ i)) ∧
      (∀ i, γ i ∈ Q.unitSubgroup) ∧
      (∀ i, e i ∈ Q.alg) ∧
      (∀ i, Matrix.trace (e i) = 0) ∧
      (∀ i, ∃ A : SL(2, ℝ), (A : PSL(2, ℝ)) = γ i ∧
        e i = sl2Part (A : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      sl2TripleDet (e 0) (e 1) (e 2) ≠ 0 ∧
      sl2TripleDet (e 0) (e 1) (e 3) ≠ 0 ∧
      sl2TripleDet (e 0) (e 2) (e 3) ≠ 0 ∧
      sl2TripleDet (e 1) (e 2) (e 3) ≠ 0 := by
  obtain ⟨L₀, hL₀_mem⟩ := hne
  obtain ⟨g₀, hg₀_hyp, hg₀_mem, hL₀⟩ := Fuchsian.mem_axisSet_iff.mp hL₀_mem
  obtain ⟨A₀, hA₀_eq, _, _⟩ := Q.mem_unitSubgroup_iff.mp hg₀_mem
  let v₀ : Matrix (Fin 2) (Fin 2) ℝ := sl2Part (A₀ : Matrix (Fin 2) (Fin 2) ℝ)
  obtain ⟨H₀, hH₀⟩ := QuotientGroup.mk_surjective (hyperbolicAxis hg₀_hyp)
  have hA₀_conj : (A₀ : PSL(2, ℝ)) =
      ((H₀ * Matrix.SpecialLinearGroup.dilation (translationLength hg₀_hyp) * H₀⁻¹ : SL(2, ℝ)) :
        PSL(2, ℝ)) := by
    rw [hA₀_eq]; simpa [hH₀] using eq_conj_dilation_translationLength hg₀_hyp
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, -1]]
  have hv₀_conj : ∃ s : ℝ, s ≠ 0 ∧ pslAd (H₀⁻¹ : SL(2, ℝ)) v₀ = s • J := by
    have hsh : Real.sinh (translationLength hg₀_hyp / 2) ≠ 0 :=
      (Real.sinh_pos_iff.mpr (half_pos (translationLength_pos hg₀_hyp))).ne'
    rcases Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff.mp hA₀_conj with heq | heq
    · refine ⟨Real.sinh (translationLength hg₀_hyp / 2), hsh, ?_⟩
      rw [pslAd_mk, show v₀ = sl2Part (A₀ : Matrix (Fin 2) (Fin 2) ℝ) from rfl, ← heq,
        ← sl2Part_conj, ← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul,
        show H₀⁻¹ * (H₀ * Matrix.SpecialLinearGroup.dilation (translationLength hg₀_hyp) * H₀⁻¹) *
          (H₀⁻¹)⁻¹ = Matrix.SpecialLinearGroup.dilation (translationLength hg₀_hyp) by group,
        sl2Part_dilation]
    · refine ⟨-Real.sinh (translationLength hg₀_hyp / 2), neg_ne_zero.mpr hsh, ?_⟩
      have hA : A₀ = -(H₀ * Matrix.SpecialLinearGroup.dilation (translationLength hg₀_hyp) *
          H₀⁻¹) := by rw [heq, neg_neg]
      rw [pslAd_mk, show v₀ = sl2Part (A₀ : Matrix (Fin 2) (Fin 2) ℝ) from rfl, hA,
        Matrix.SpecialLinearGroup.coe_neg, sl2Part_neg, mul_neg, neg_mul, ← sl2Part_conj,
        ← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul,
        show H₀⁻¹ * (H₀ * Matrix.SpecialLinearGroup.dilation (translationLength hg₀_hyp) * H₀⁻¹) *
          (H₀⁻¹)⁻¹ = Matrix.SpecialLinearGroup.dilation (translationLength hg₀_hyp) by group,
        sl2Part_dilation, _root_.neg_smul]
  obtain ⟨s, hs, hv₀_s⟩ := hv₀_conj
  obtain ⟨M, hM012, hM013, hM023, hM123⟩ := exists_four_ad_J_general_position
  let h : Fin 4 → PSL(2, ℝ) := fun i ↦ ((M i * H₀⁻¹ : SL(2, ℝ)) : PSL(2, ℝ))
  have had_h : ∀ i : Fin 4, pslAd (h i) v₀ = s • pslAd (M i : PSL(2, ℝ)) J := fun i ↦ by
    rw [pslAd_mk, pslAd_mk]
    have hmul : ((M i * H₀⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * v₀ *
        (((M i * H₀⁻¹ : SL(2, ℝ))⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
        (M i : Matrix (Fin 2) (Fin 2) ℝ) * (pslAd (H₀⁻¹ : SL(2, ℝ)) v₀) *
          (((M i)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [pslAd_mk, _root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.SpecialLinearGroup.coe_mul]
      simp only [Matrix.mul_assoc]
    rw [hmul, hv₀_s, Matrix.mul_smul, Matrix.smul_mul]
  have hdet012 : sl2TripleDet (pslAd (h 0) v₀) (pslAd (h 1) v₀) (pslAd (h 2) v₀) ≠ 0 := by
    rw [had_h 0, had_h 1, had_h 2, sl2TripleDet_smul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs hs) hs) hM012
  have hdet013 : sl2TripleDet (pslAd (h 0) v₀) (pslAd (h 1) v₀) (pslAd (h 3) v₀) ≠ 0 := by
    rw [had_h 0, had_h 1, had_h 3, sl2TripleDet_smul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs hs) hs) hM013
  have hdet023 : sl2TripleDet (pslAd (h 0) v₀) (pslAd (h 2) v₀) (pslAd (h 3) v₀) ≠ 0 := by
    rw [had_h 0, had_h 2, had_h 3, sl2TripleDet_smul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs hs) hs) hM023
  have hdet123 : sl2TripleDet (pslAd (h 1) v₀) (pslAd (h 2) v₀) (pslAd (h 3) v₀) ≠ 0 := by
    rw [had_h 1, had_h 2, had_h 3, sl2TripleDet_smul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs hs) hs) hM123
  let detFn : (Fin 4 → PSL(2, ℝ)) → Fin 4 → ℝ := fun q k ↦
    match k with
    | 0 => sl2TripleDet (pslAd (q 0) v₀) (pslAd (q 1) v₀) (pslAd (q 2) v₀)
    | 1 => sl2TripleDet (pslAd (q 0) v₀) (pslAd (q 1) v₀) (pslAd (q 3) v₀)
    | 2 => sl2TripleDet (pslAd (q 0) v₀) (pslAd (q 2) v₀) (pslAd (q 3) v₀)
    | 3 => sl2TripleDet (pslAd (q 1) v₀) (pslAd (q 2) v₀) (pslAd (q 3) v₀)
  let U : Set (Fin 4 → PSL(2, ℝ)) := {q | ∀ k : Fin 4, detFn q k ≠ 0}
  have hcont_det : ∀ i j l : Fin 4, Continuous (fun q : Fin 4 → PSL(2, ℝ) ↦
      sl2TripleDet (pslAd (q i) v₀) (pslAd (q j) v₀) (pslAd (q l) v₀)) := fun i j l ↦
    continuous_sl2TripleDet ((continuous_pslAd v₀).comp (continuous_apply i))
      ((continuous_pslAd v₀).comp (continuous_apply j))
      ((continuous_pslAd v₀).comp (continuous_apply l))
  have hU_open : IsOpen U := by
    rw [show U = ⋂ k : Fin 4, {q | detFn q k ≠ 0} by ext q; simp [U]]
    refine isOpen_iInter_of_finite fun k ↦ isOpen_ne.preimage ?_
    fin_cases k
    · exact hcont_det 0 1 2
    · exact hcont_det 0 1 3
    · exact hcont_det 0 2 3
    · exact hcont_det 1 2 3
  have hh_mem : h ∈ U := fun k ↦ by fin_cases k <;> assumption
  have hdense4 : Dense (Set.univ.pi fun _ : Fin 4 ↦
      (Subgroup.Commensurable.commensurator Q.unitSubgroup : Set PSL(2, ℝ))) :=
    dense_pi Set.univ fun _ _ ↦ Q.dense_commensurator
  obtain ⟨c, hcU, hc_comm⟩ := hdense4.inter_open_nonempty U hU_open ⟨h, hh_mem⟩
  have hc_ax : ∀ i : Fin 4, c i • L₀ ∈ Fuchsian.axisSet Q.unitSubgroup := fun i ↦ by
    have hmem_aut : c i ∈ Fuchsian.autAxes Q.unitSubgroup :=
      Fuchsian.commensurator_le_autAxes Q.unitSubgroup (hc_comm i trivial)
    exact (Fuchsian.mem_autAxes_iff_forall.mp hmem_aut L₀).mpr hL₀_mem
  have hchoose : ∀ i : Fin 4, ∃ (γi : PSL(2, ℝ)) (hγi : IsHyperbolic γi) (Ai : SL(2, ℝ)),
      γi ∈ Q.unitSubgroup ∧ (Ai : PSL(2, ℝ)) = γi ∧
      (Ai : Matrix (Fin 2) (Fin 2) ℝ) ∈ Q.order ∧
      Set.range (geodesicLine (hyperbolicAxis hγi)) = c i • L₀ := fun i ↦ by
    obtain ⟨γi, hγi, hγi_mem, hγi_ax⟩ := Fuchsian.mem_axisSet_iff.mp (hc_ax i)
    obtain ⟨Ai, hAi_eq, hAi_ord, _⟩ := Q.mem_unitSubgroup_iff.mp hγi_mem
    exact ⟨γi, hγi, Ai, hγi_mem, hAi_eq, hAi_ord, hγi_ax.symm⟩
  choose γ hγ A hγ_mem hA_eq hA_ord hγ_ax using hchoose
  let e : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ sl2Part (A i : Matrix (Fin 2) (Fin 2) ℝ)
  have he_prop : ∀ i : Fin 4, ∃ r : ℝ, r ≠ 0 ∧ e i = r • pslAd (c i) v₀ := fun i ↦ by
    obtain ⟨Ci, hCi⟩ := QuotientGroup.mk_surjective (c i)
    have hconj_hyp : IsHyperbolic ((Ci * A₀ * Ci⁻¹ : SL(2, ℝ)) : PSL(2, ℝ)) := by
      have : ((Ci * A₀ * Ci⁻¹ : SL(2, ℝ)) : PSL(2, ℝ)) = c i * g₀ * (c i)⁻¹ := by
        rw [← hCi, ← hA₀_eq]; rfl
      rw [this]
      exact isHyperbolic_conj (c i) hg₀_hyp
    have hsame : Set.range (geodesicLine (hyperbolicAxis hconj_hyp)) =
        Set.range (geodesicLine (hyperbolicAxis (hA_eq i ▸ hγ i))) := by
      have h1 : Set.range (geodesicLine (hyperbolicAxis hconj_hyp)) = c i • L₀ := by
        rw [hL₀, ← range_geodesicLine_hyperbolicAxis_conj (c i) hg₀_hyp]
        refine range_geodesicLine_hyperbolicAxis_congr ?_ _ _
        rw [← hCi, ← hA₀_eq]; rfl
      rw [h1, ← hγ_ax i]
      exact range_geodesicLine_hyperbolicAxis_congr (hA_eq i).symm _ _
    obtain ⟨r, hr, hr_eq⟩ := exists_smul_sl2Part_of_same_axis hconj_hyp (hA_eq i ▸ hγ i) hsame
    refine ⟨r, hr, ?_⟩
    rw [show e i = sl2Part (A i : Matrix (Fin 2) (Fin 2) ℝ) from rfl, hr_eq,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, sl2Part_conj,
      ← hCi, pslAd_mk]
  choose r hr he_eq using he_prop
  have h2Q : (2 : ℝ) ∈ Q.field := by simp
  refine ⟨e, γ, hγ, hγ_mem, ?_, fun i ↦ trace_sl2Part _, fun i ↦ ⟨A i, hA_eq i, rfl⟩,
    ?_, ?_, ?_, ?_⟩
  · intro i
    have hAi_alg : (A i : Matrix (Fin 2) (Fin 2) ℝ) ∈ Q.alg := Q.order_subset (hA_ord i)
    have htr : Matrix.trace (A i : Matrix (Fin 2) (Fin 2) ℝ) / 2 ∈ Q.field :=
      Q.field.div_mem (Q.trace_mem_field hAi_alg) h2Q
    exact Q.alg.sub_mem hAi_alg (Q.alg.smul_mem Q.alg.one_mem ⟨_, htr⟩)
  · rw [he_eq 0, he_eq 1, he_eq 2, sl2TripleDet_smul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hr 0) (hr 1)) (hr 2)) (hcU 0)
  · rw [he_eq 0, he_eq 1, he_eq 3, sl2TripleDet_smul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hr 0) (hr 1)) (hr 3)) (hcU 1)
  · rw [he_eq 0, he_eq 2, he_eq 3, sl2TripleDet_smul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hr 0) (hr 2)) (hr 3)) (hcU 2)
  · rw [he_eq 1, he_eq 2, he_eq 3, sl2TripleDet_smul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hr 1) (hr 2)) (hr 3)) (hcU 3)

/-! ### 2. Lie Bracket Non-Vanishing and Centralizer in `M₂(ℝ)` -/

/-- Two `ℝ`-linearly independent traceless `2 × 2` matrices do not commute. -/
private lemma lie_ne_zero_of_linearIndependent {X Y : Matrix (Fin 2) (Fin 2) ℝ}
    (hX : Matrix.trace X = 0) (hY : Matrix.trace Y = 0)
    (hli : LinearIndependent ℝ ![X, Y]) : X * Y - Y * X ≠ 0 := by
  intro hcomm
  have hX11 : X 1 1 = -X 0 0 := by rw [Matrix.trace_fin_two] at hX; linarith
  have hY11 : Y 1 1 = -Y 0 0 := by rw [Matrix.trace_fin_two] at hY; linarith
  have h00 : X 0 1 * Y 1 0 - Y 0 1 * X 1 0 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hcomm
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h; linarith
  have h01 : X 0 0 * Y 0 1 - X 0 1 * Y 0 0 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hcomm
    simp [Matrix.mul_apply, Fin.sum_univ_two, hX11, hY11] at h; linarith
  have h10 : X 1 0 * Y 0 0 - X 0 0 * Y 1 0 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) hcomm
    simp [Matrix.mul_apply, Fin.sum_univ_two, hX11, hY11] at h; linarith
  have hdep : ∀ a b : ℝ, a • X + b • Y = 0 → a = 0 ∧ b = 0 := fun a b hab ↦ by
    have h := Fintype.linearIndependent_iff.mp hli ![a, b]
      (by simpa [Fin.sum_univ_two] using hab)
    exact ⟨h 0, h 1⟩
  have hXne : X ≠ 0 := fun h ↦ by
    have := (hdep 1 0 (by simp [h])).1; norm_num at this
  have hprop : ∀ (r s : ℝ), (r ≠ 0 ∨ s ≠ 0) → r • X + s • Y = 0 → False := fun r s hrs h0 ↦ by
    obtain ⟨hr, hs⟩ := hdep r s h0
    rcases hrs with h | h <;> exact h (by assumption)
  by_cases h0 : X 0 0 ≠ 0
  · exact hprop (Y 0 0) (-X 0 0) (Or.inr (neg_ne_zero.mpr h0)) (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hX11, hY11] <;> linarith)
  · push Not at h0
    by_cases h1 : X 0 1 ≠ 0
    · have hY00 : Y 0 0 = 0 := by
        rw [h0, zero_mul, zero_sub, neg_eq_zero] at h01
        exact (mul_eq_zero.mp h01).resolve_left h1
      exact hprop (Y 0 1) (-X 0 1) (Or.inr (neg_ne_zero.mpr h1)) (by
        ext i j; fin_cases i <;> fin_cases j <;> simp [hX11, hY11, h0, hY00] <;> linarith)
    · push Not at h1
      have h2 : X 1 0 ≠ 0 := by
        intro h2
        apply hXne; ext i j; fin_cases i <;> fin_cases j <;> simp [hX11, h0, h1, h2]
      have hY00 : Y 0 0 = 0 := by
        rw [h0, zero_mul, sub_zero] at h10
        exact (mul_eq_zero.mp h10).resolve_left h2
      have hY01 : Y 0 1 = 0 := by
        rw [h1, zero_mul, zero_sub, neg_eq_zero] at h00
        exact (mul_eq_zero.mp h00).resolve_right h2
      exact hprop (Y 1 0) (-X 1 0) (Or.inr (neg_ne_zero.mpr h2)) (by
        ext i j; fin_cases i <;> fin_cases j <;> simp [hX11, hY11, h0, h1, hY00, hY01];
          linarith)

/-- A `2 × 2` matrix commuting with three linearly independent traceless matrices is scalar. -/
private lemma exists_smul_one_of_commute_sl2Basis {C : Matrix (Fin 2) (Fin 2) ℝ}
    {u : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ}
    (hu_tr : ∀ i, Matrix.trace (u i) = 0) (hu_li : LinearIndependent ℝ u)
    (hcomm : ∀ i, C * u i = u i * C) :
    ∃ μ : ℝ, C = μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hu_li4 : LinearIndependent ℝ (Fin.cons (1 : Matrix (Fin 2) (Fin 2) ℝ) u) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have htr := congrArg Matrix.trace hc
    rw [Matrix.trace_sum, Fin.sum_univ_succ, Matrix.trace_zero] at htr
    simp only [Fin.cons_zero, Fin.cons_succ, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul, Nat.cast_ofNat, hu_tr, mul_zero, Finset.sum_const_zero, add_zero] at htr
    have hc0 : c 0 = 0 := by linarith
    rw [Fin.sum_univ_succ, hc0, zero_smul, zero_add] at hc
    exact Fin.cases hc0 (Fintype.linearIndependent_iff.mp hu_li (fun i ↦ c i.succ)
      (by simpa [Fin.cons_succ] using hc))
  have hfr4 : Module.finrank ℝ (Matrix (Fin 2) (Fin 2) ℝ) = 4 := by
    let e : Matrix (Fin 2) (Fin 2) ℝ ≃ₗ[ℝ] (Fin 2 × Fin 2 → ℝ) :=
      { toFun := fun M p ↦ M p.1 p.2
        invFun := fun f ↦ Matrix.of fun i j ↦ f (i, j)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun M ↦ by ext i j; rfl
        right_inv := fun f ↦ by ext ⟨i, j⟩; rfl }
    rw [e.finrank_eq, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin]
  let b4 : Module.Basis (Fin 4) ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank hu_li4 (by rw [Fintype.card_fin, hfr4])
  have hall : ∀ X : Matrix (Fin 2) (Fin 2) ℝ, C * X = X * C := fun X ↦ by
    rw [← b4.sum_repr X, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    dsimp only [b4]
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp
    · simpa using hcomm j
  have hE00 := hall (Matrix.of ![![(1 : ℝ), 0], ![0, 0]])
  have hE01 := hall (Matrix.of ![![(0 : ℝ), 1], ![0, 0]])
  have h01 : C 0 1 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hE00
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h; linarith
  have h10 : C 1 0 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) hE00
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h; linarith
  have h00 : C 0 0 = C 1 1 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hE01
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h; linarith
  refine ⟨C 0 0, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, h00]

/-! ### 3. Main Rigidity Theorems -/

/-- **Axis-automorphism rigidity for split quaternion orders**: whenever `axisSet Q.unitSubgroup`
is nonempty, `autAxes Q.unitSubgroup = Q.projectiveGroup`. -/
theorem autAxes_eq_projectiveGroup (Q : QuaternionOrder)
    (hne : (Fuchsian.axisSet Q.unitSubgroup).Nonempty) :
    Fuchsian.autAxes Q.unitSubgroup = Q.projectiveGroup := by
  refine le_antisymm ?_ (Q.projectiveGroup_le_commensurator.trans
    (Fuchsian.commensurator_le_autAxes Q.unitSubgroup))
  intro g hg
  obtain ⟨G, rfl⟩ := QuotientGroup.mk_surjective g
  obtain ⟨e, γ, hγ, hγ_mem, he_alg, he_tr, he_lift, hd012, hd013, hd023, hd123⟩ :=
    Q.exists_four_axes_general_position hne
  have h2Q : (2 : ℝ) ∈ Q.field := by simp
  have hv_ex : ∀ i : Fin 4, ∃ (v : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ),
      v ∈ Q.alg ∧ Matrix.trace v = 0 ∧ r ≠ 0 ∧ pslAd (G : PSL(2, ℝ)) (e i) = r • v := fun i ↦ by
    obtain ⟨Ai, hAi_eq, hAi_sl2⟩ := he_lift i
    have hgi_ax : (G : PSL(2, ℝ)) • Set.range (geodesicLine (hyperbolicAxis (hγ i))) ∈
        Fuchsian.axisSet Q.unitSubgroup :=
      (Fuchsian.mem_autAxes_iff_forall.mp hg _).mpr
        (Fuchsian.mem_axisSet_iff.mpr ⟨γ i, hγ i, hγ_mem i, rfl⟩)
    obtain ⟨γ', hγ'_hyp, hγ'_mem, hγ'_ax⟩ := Fuchsian.mem_axisSet_iff.mp hgi_ax
    obtain ⟨A', hA'_eq, hA'_ord, _⟩ := Q.mem_unitSubgroup_iff.mp hγ'_mem
    have hconj_hyp : IsHyperbolic ((G * Ai * G⁻¹ : SL(2, ℝ)) : PSL(2, ℝ)) := by
      have : ((G * Ai * G⁻¹ : SL(2, ℝ)) : PSL(2, ℝ)) =
          (G : PSL(2, ℝ)) * γ i * (G : PSL(2, ℝ))⁻¹ := by
        rw [← hAi_eq]; rfl
      rw [this]
      exact isHyperbolic_conj (G : PSL(2, ℝ)) (hγ i)
    have hsame : Set.range (geodesicLine (hyperbolicAxis hconj_hyp)) =
        Set.range (geodesicLine (hyperbolicAxis (hA'_eq ▸ hγ'_hyp))) := by
      have h1 : Set.range (geodesicLine (hyperbolicAxis hconj_hyp)) =
          (G : PSL(2, ℝ)) • Set.range (geodesicLine (hyperbolicAxis (hγ i))) := by
        rw [← range_geodesicLine_hyperbolicAxis_conj (G : PSL(2, ℝ)) (hγ i)]
        refine range_geodesicLine_hyperbolicAxis_congr ?_ _ _
        rw [← hAi_eq]; rfl
      rw [h1, hγ'_ax]
      exact range_geodesicLine_hyperbolicAxis_congr hA'_eq.symm _ _
    obtain ⟨t, ht, ht_eq⟩ := exists_smul_sl2Part_of_same_axis hconj_hyp (hA'_eq ▸ hγ'_hyp) hsame
    have hv_alg : sl2Part (A' : Matrix (Fin 2) (Fin 2) ℝ) ∈ Q.alg := by
      have hA'_alg := Q.order_subset hA'_ord
      exact Q.alg.sub_mem hA'_alg
        (Q.alg.smul_mem Q.alg.one_mem ⟨_, Q.field.div_mem (Q.trace_mem_field hA'_alg) h2Q⟩)
    refine ⟨sl2Part (A' : Matrix (Fin 2) (Fin 2) ℝ), t⁻¹, hv_alg, trace_sl2Part _,
      inv_ne_zero ht, ?_⟩
    rw [hAi_sl2, pslAd_mk, ← sl2Part_conj, ← Matrix.SpecialLinearGroup.coe_mul,
      ← Matrix.SpecialLinearGroup.coe_mul, ht_eq, smul_smul, inv_mul_cancel₀ ht, one_smul]
  choose v r hv_alg hv_tr hr hAd_e using hv_ex
  let e3 : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := ![e 0, e 1, e 2]
  let v3 : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := ![v 0, v 1, v 2]
  have he3_li : LinearIndependent ℝ e3 := linearIndependent_of_sl2TripleDet_ne_zero hd012
  have hv3_li : LinearIndependent ℝ v3 := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hAd_sum : pslAd (G : PSL(2, ℝ)) (∑ i : Fin 3, (c i / r i.castSucc) • e3 i) = 0 := by
      simp only [pslAd_mk, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      have hterm : ∀ i : Fin 3,
          (G : Matrix (Fin 2) (Fin 2) ℝ) * e3 i * ((G⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
          r i.castSucc • v3 i := fun i ↦ by fin_cases i <;> exact hAd_e _
      simp_rw [hterm, smul_smul, div_mul_cancel₀ _ (hr _)]
      exact hc
    have hsum0 : ∑ i : Fin 3, (c i / r i.castSucc) • e3 i = 0 := by
      have hmul := congrArg (fun M ↦ ((G⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * M *
          (G : Matrix (Fin 2) (Fin 2) ℝ)) hAd_sum
      simp only [pslAd_mk, mul_zero, zero_mul] at hmul
      have hcancel : ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
          ((G⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
            ((G : Matrix (Fin 2) (Fin 2) ℝ) * M * ((G⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) *
            (G : Matrix (Fin 2) (Fin 2) ℝ) = M := fun M ↦ by
        simp only [← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one, one_mul]
        rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one, mul_one]
      rwa [hcancel] at hmul
    have hdiv0 := Fintype.linearIndependent_iff.mp he3_li _ hsum0
    intro i
    exact (div_eq_zero_iff.mp (hdiv0 i)).resolve_right (hr i.castSucc)
  obtain ⟨c, hc_eq⟩ := Q.span_algTraceless_of_linearIndependent
    (fun i ↦ by fin_cases i <;> exact he_alg _) (fun i ↦ by fin_cases i <;> exact he_tr _)
    he3_li (e 3) (he_alg 3) (he_tr 3)
  obtain ⟨d, hd_eq⟩ := Q.span_algTraceless_of_linearIndependent
    (fun i ↦ by fin_cases i <;> exact hv_alg _) (fun i ↦ by fin_cases i <;> exact hv_tr _)
    hv3_li (v 3) (hv_alg 3) (hv_tr 3)
  have hc_ne : ∀ i : Fin 3, (c i : ℝ) ≠ 0 := fun i hci ↦ by
    fin_cases i
    · have hli : LinearIndependent ℝ ![e 1, e 2, e 3] :=
        linearIndependent_of_sl2TripleDet_ne_zero hd123
      have hci' : (c 0 : ℝ) = 0 := hci
      have h0 := Fintype.linearIndependent_iff.mp hli ![(c 1 : ℝ), (c 2 : ℝ), -1] (by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          hc_eq, e3, hci', zero_smul, zero_add, neg_one_smul]
        abel) 2
      norm_num at h0
    · have hli : LinearIndependent ℝ ![e 0, e 2, e 3] :=
        linearIndependent_of_sl2TripleDet_ne_zero hd023
      have hci' : (c 1 : ℝ) = 0 := hci
      have h0 := Fintype.linearIndependent_iff.mp hli ![(c 0 : ℝ), (c 2 : ℝ), -1] (by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          hc_eq, e3, hci', zero_smul, add_zero, neg_one_smul]
        abel) 2
      norm_num at h0
    · have hli : LinearIndependent ℝ ![e 0, e 1, e 3] :=
        linearIndependent_of_sl2TripleDet_ne_zero hd013
      have hci' : (c 2 : ℝ) = 0 := hci
      have h0 := Fintype.linearIndependent_iff.mp hli ![(c 0 : ℝ), (c 1 : ℝ), -1] (by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          hc_eq, e3, hci', zero_smul, add_zero, neg_one_smul]
        abel) 2
      norm_num at h0
  have hrel_r : ∀ i : Fin 3, r i.castSucc = r 3 * ((d i : ℝ) / (c i : ℝ)) := by
    have heq_sum : ∑ i : Fin 3, ((c i : ℝ) * r i.castSucc - r 3 * (d i : ℝ)) • v3 i = 0 := by
      have h1 : pslAd (G : PSL(2, ℝ)) (e 3) =
          ∑ i : Fin 3, ((c i : ℝ) * r i.castSucc) • v3 i := by
        rw [hc_eq, pslAd_mk, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.mul_smul, Matrix.smul_mul]
        have hterm : (G : Matrix (Fin 2) (Fin 2) ℝ) * e3 i *
            ((G⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = r i.castSucc • v3 i := by
          fin_cases i <;> exact hAd_e _
        rw [hterm, smul_smul]
      have h2 : pslAd (G : PSL(2, ℝ)) (e 3) = ∑ i : Fin 3, (r 3 * (d i : ℝ)) • v3 i := by
        rw [hAd_e 3, hd_eq, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]
      simp_rw [sub_smul, Finset.sum_sub_distrib, ← h1, ← h2, sub_self]
    have h0 := Fintype.linearIndependent_iff.mp hv3_li _ heq_sum
    intro i
    have hi := sub_eq_zero.mp (h0 i)
    rw [← mul_div_assoc, eq_div_iff (hc_ne i)]
    linarith
  let T : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun M ↦ (r 3)⁻¹ • pslAd (G : PSL(2, ℝ)) M
  have hT_e : ∀ i : Fin 3, T (e3 i) ∈ Q.alg := fun i ↦ by
    have hterm : pslAd (G : PSL(2, ℝ)) (e3 i) = r i.castSucc • v3 i := by
      fin_cases i <;> exact hAd_e _
    change (r 3)⁻¹ • pslAd (G : PSL(2, ℝ)) (e3 i) ∈ Q.alg
    rw [hterm, smul_smul, hrel_r i, inv_mul_cancel_left₀ (hr 3)]
    have hq : (d i : ℝ) / (c i : ℝ) ∈ Q.field := Q.field.div_mem (d i).property (c i).property
    have hvi : v3 i ∈ Q.alg := by fin_cases i <;> exact hv_alg _
    exact Q.alg.smul_mem hvi ⟨_, hq⟩
  have hT_tr0 : ∀ X ∈ Q.alg, Matrix.trace X = 0 → T X ∈ Q.alg := fun X hX htrX ↦ by
    obtain ⟨α, rfl⟩ := Q.span_algTraceless_of_linearIndependent
      (fun i ↦ by fin_cases i <;> exact he_alg _) (fun i ↦ by fin_cases i <;> exact he_tr _)
      he3_li X hX htrX
    have hT_lin : T (∑ i : Fin 3, (α i : ℝ) • e3 i) = ∑ i : Fin 3, (α i : ℝ) • T (e3 i) := by
      simp only [T, pslAd_mk, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
        Finset.smul_sum, smul_comm (r 3)⁻¹]
    rw [hT_lin]
    exact Q.alg.sum_mem fun i _ ↦ Q.alg.smul_mem (hT_e i) (α i)
  have hlie_ne : e 0 * e 1 - e 1 * e 0 ≠ 0 := by
    refine lie_ne_zero_of_linearIndependent (he_tr 0) (he_tr 1) ?_
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have h0 := Fintype.linearIndependent_iff.mp he3_li ![a 0, a 1, 0]
      (by simpa [Fin.sum_univ_three, Fin.sum_univ_two, e3] using ha)
    intro i; fin_cases i
    · exact h0 0
    · exact h0 1
  have hlie_alg : e 0 * e 1 - e 1 * e 0 ∈ Q.alg :=
    Q.alg.sub_mem (Q.alg.mul_mem (he_alg 0) (he_alg 1)) (Q.alg.mul_mem (he_alg 1) (he_alg 0))
  have hlie_tr : Matrix.trace (e 0 * e 1 - e 1 * e 0) = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  have hAd_mul : ∀ X Y : Matrix (Fin 2) (Fin 2) ℝ,
      pslAd (G : PSL(2, ℝ)) (X * Y) = pslAd (G : PSL(2, ℝ)) X * pslAd (G : PSL(2, ℝ)) Y := by
    intro X Y
    simp only [pslAd_mk, Matrix.mul_assoc]
    congr 1; congr 1
    rw [← Matrix.mul_assoc ((G⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ),
      ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
      one_mul]
  have hT_lie : T (e 0 * e 1 - e 1 * e 0) =
      r 3 • (T (e 0) * T (e 1) - T (e 1) * T (e 0)) := by
    have hAd_sub : pslAd (G : PSL(2, ℝ)) (e 0 * e 1 - e 1 * e 0) =
        pslAd (G : PSL(2, ℝ)) (e 0) * pslAd (G : PSL(2, ℝ)) (e 1) -
          pslAd (G : PSL(2, ℝ)) (e 1) * pslAd (G : PSL(2, ℝ)) (e 0) := by
      rw [← hAd_mul, ← hAd_mul, pslAd_mk, mul_sub, sub_mul, pslAd_mk, pslAd_mk]
    simp only [T, hAd_sub, smul_mul_smul_comm, ← smul_sub, smul_smul]
    congr 1
    field_simp [hr 3]
  have hT_lie_ne : T (e 0 * e 1 - e 1 * e 0) ≠ 0 := by
    intro h0
    have hAd0 : pslAd (G : PSL(2, ℝ)) (e 0 * e 1 - e 1 * e 0) = 0 :=
      (smul_eq_zero.mp h0).resolve_left (inv_ne_zero (hr 3))
    apply hlie_ne
    have hmul := congrArg (fun M ↦ ((G⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * M *
        (G : Matrix (Fin 2) (Fin 2) ℝ)) hAd0
    simp only [pslAd_mk, mul_zero, zero_mul] at hmul
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
      inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, one_mul, Matrix.mul_assoc,
      ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
      mul_one] at hmul
    exact hmul
  have hr3_mem : r 3 ∈ Q.field := by
    have hL_alg : T (e 0 * e 1 - e 1 * e 0) ∈ Q.alg := hT_tr0 _ hlie_alg hlie_tr
    have hL_tr : Matrix.trace (T (e 0 * e 1 - e 1 * e 0)) = 0 := by
      simp only [T, pslAd_mk, Matrix.trace_smul, smul_eq_mul]
      rw [Matrix.trace_mul_comm, ← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, one_mul, hlie_tr, mul_zero]
    have hR_alg : T (e 0) * T (e 1) - T (e 1) * T (e 0) ∈ Q.alg :=
      Q.alg.sub_mem (Q.alg.mul_mem (hT_e 0) (hT_e 1)) (Q.alg.mul_mem (hT_e 1) (hT_e 0))
    have hR_tr : Matrix.trace (T (e 0) * T (e 1) - T (e 1) * T (e 0)) = 0 := by
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
    obtain ⟨α, hα⟩ := Q.span_algTraceless_of_linearIndependent
      (fun i ↦ by fin_cases i <;> exact hv_alg _) (fun i ↦ by fin_cases i <;> exact hv_tr _)
      hv3_li _ hL_alg hL_tr
    obtain ⟨β, hβ⟩ := Q.span_algTraceless_of_linearIndependent
      (fun i ↦ by fin_cases i <;> exact hv_alg _) (fun i ↦ by fin_cases i <;> exact hv_tr _)
      hv3_li _ hR_alg hR_tr
    have hdiff : ∑ i : Fin 3, ((α i : ℝ) - r 3 * (β i : ℝ)) • v3 i = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, ← hα, ← smul_smul, ← Finset.smul_sum, ← hβ,
        hT_lie, sub_self]
    have hcoeff := Fintype.linearIndependent_iff.mp hv3_li _ hdiff
    have hex_i : ∃ i : Fin 3, (α i : ℝ) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hT_lie_ne
      rw [hα]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hall i, zero_smul]
    obtain ⟨i, hi⟩ := hex_i
    have hEq := sub_eq_zero.mp (hcoeff i)
    have hβne : (β i : ℝ) ≠ 0 := fun h0 ↦ hi (by rw [hEq, h0, mul_zero])
    have hr_eq : r 3 = (α i : ℝ) / (β i : ℝ) := (eq_div_iff hβne).mpr hEq.symm
    rw [hr_eq]
    exact Q.field.div_mem (α i).property (β i).property
  have hAd_e3 : ∀ i : Fin 3, (G : Matrix (Fin 2) (Fin 2) ℝ) * e3 i *
      ((G⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) ∈ Q.alg := fun i ↦ by
    have hEq : (G : Matrix (Fin 2) (Fin 2) ℝ) * e3 i *
        ((G⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = r 3 • T (e3 i) := by
      simp [T, pslAd_mk, smul_smul, mul_inv_cancel₀ (hr 3)]
    rw [hEq]
    exact Q.alg.smul_mem (hT_e i) ⟨r 3, hr3_mem⟩
  obtain ⟨b, hb_alg, hb_ne, hb_comm⟩ := Q.exists_nonzero_intertwiner_in_alg G
    (fun i ↦ by fin_cases i <;> exact he_alg _) hAd_e3
  let C : Matrix (Fin 2) (Fin 2) ℝ := ((G⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * b
  have hC_comm : ∀ i : Fin 3, C * e3 i = e3 i * C := fun i ↦ by
    have hmul := congrArg (fun M ↦ ((G⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * M) (hb_comm i)
    dsimp only [C]
    rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
      one_mul, Matrix.mul_assoc]
  obtain ⟨μ, hμ⟩ := exists_smul_one_of_commute_sl2Basis
    (fun i ↦ by fin_cases i <;> exact he_tr _) he3_li hC_comm
  have hb_eq : b = μ • (G : Matrix (Fin 2) (Fin 2) ℝ) := by
    have h := congrArg (fun M ↦ (G : Matrix (Fin 2) (Fin 2) ℝ) * M) hμ
    dsimp only [C] at h
    rw [← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, one_mul, Matrix.mul_smul, mul_one] at h
    exact h
  have hμ_ne : μ ≠ 0 := fun h0 ↦ hb_ne (by rw [hb_eq, h0, zero_smul])
  exact Q.mem_projectiveGroup_iff.mpr ⟨G, rfl, μ, hμ_ne, hb_eq ▸ hb_alg⟩

/-- **Long--Reid commensurator identity for split quaternion orders**: whenever
`axisSet Q.unitSubgroup` is nonempty, `commensurator Q.unitSubgroup = autAxes Q.unitSubgroup`. -/
theorem commensurator_eq_autAxes (Q : QuaternionOrder)
    (hne : (Fuchsian.axisSet Q.unitSubgroup).Nonempty) :
    Subgroup.Commensurable.commensurator Q.unitSubgroup = Fuchsian.autAxes Q.unitSubgroup :=
  le_antisymm (Fuchsian.commensurator_le_autAxes Q.unitSubgroup)
    (Q.autAxes_eq_projectiveGroup hne ▸ Q.projectiveGroup_le_commensurator)

/-- **Isoaxial commensurability for split quaternion orders**: if `Q₁.unitSubgroup` and
`Q₂.unitSubgroup` share the same nonempty set of hyperbolic axes, then they are commensurable in
`PSL(2, ℝ)`. -/
theorem commensurable_unitSubgroup_of_isIsoaxial {Q₁ Q₂ : QuaternionOrder}
    (hne₁ : (Fuchsian.axisSet Q₁.unitSubgroup).Nonempty)
    (hiso : Fuchsian.IsIsoaxial Q₁.unitSubgroup Q₂.unitSubgroup) :
    Subgroup.Commensurable Q₁.unitSubgroup Q₂.unitSubgroup := by
  have hne₂ : (Fuchsian.axisSet Q₂.unitSubgroup).Nonempty :=
    ((Fuchsian.isIsoaxial_def _ _).mp hiso) ▸ hne₁
  have hproj : Q₁.projectiveGroup = Q₂.projectiveGroup := by
    rw [← Q₁.autAxes_eq_projectiveGroup hne₁, ← Q₂.autAxes_eq_projectiveGroup hne₂]
    exact Fuchsian.autAxes_eq_of_isIsoaxial hiso
  exact commensurable_unitSubgroup_of_alg_eq (alg_eq_of_projectiveGroup_eq hproj)

end PaperLib.Fuchsian.QuaternionOrder
