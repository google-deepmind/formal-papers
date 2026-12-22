module

public import PaperLib.Geometry.Euclidean.FermatTorricelli

import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# General Euclidean Fermat--Torricelli Optimality and Uniqueness

This module establishes the three-point specialization of
`PaperLib.EuclideanGeometry.fermatObjective` (`EuclideanGeometry.fermatObj`) together with the
strict Fermat--Torricelli predicate `EuclideanGeometry.IsStrictFermatPoint` (`P₀ ≠ A, B, C` and
pairwise angles `2π / 3`) and vertex-angle criteria (`AllAnglesLeTwoPiDivThree`,
`AllAnglesLtTwoPiDivThree`) in any real inner-product affine space:

1. **Predicates and symmetries**: `EuclideanGeometry.fermatObj` (defined via
   `PaperLib.EuclideanGeometry.fermatObjective` with `ι = Fin 3`),
   `EuclideanGeometry.IsStrictFermatPoint`, `EuclideanGeometry.AllAnglesLeTwoPiDivThree`, and
   `EuclideanGeometry.AllAnglesLtTwoPiDivThree`, with permutation and isometry covariance.
2. **Global optimality and uniqueness**:
   - Any strict Fermat point `P₀` is the unique global minimizer of `fermatObj A B C`.
   - Whenever `A = B`, `A = C`, or `2π / 3 ≤ ∠ B A C`, the vertex `A` itself is the unique global
     minimizer of `fermatObj A B C`, so no strict Fermat point exists.

## Main declarations

- `EuclideanGeometry.fermatObj`, `EuclideanGeometry.IsStrictFermatPoint`,
  `EuclideanGeometry.AllAnglesLeTwoPiDivThree`, `EuclideanGeometry.AllAnglesLtTwoPiDivThree`.
- `EuclideanGeometry.fermatObj_le_of_isStrictFermatPoint`,
  `EuclideanGeometry.eq_of_fermatObj_le_of_isStrictFermatPoint`,
  `EuclideanGeometry.fermatObj_le_vertex_of_two_pi_div_three_le`,
  `EuclideanGeometry.eq_vertex_of_fermatObj_le_of_two_pi_div_three_le`,
  `EuclideanGeometry.not_isStrictFermatPoint_of_two_pi_div_three_le`,
  `EuclideanGeometry.not_isStrictFermatPoint_of_not_allAnglesLt`.

## References

* Jayadev S. Athreya, David Aulicino, Harry Richman, *Counting Tripods on the Torus*,
  arXiv:2111.01891 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped EuclideanGeometry RealInnerProductSpace Real

namespace EuclideanGeometry

section GeneralMetricAndInnerProduct

/-- The Fermat--Torricelli objective `Q ↦ dist A Q + dist B Q + dist C Q` measuring total
Euclidean distance from `Q` to the three points `A`, `B`, `C`, defined as the `Fin 3`
specialization of `PaperLib.EuclideanGeometry.fermatObjective`. -/
noncomputable def fermatObj {P : Type*} [PseudoMetricSpace P] (A B C Q : P) : ℝ :=
  PaperLib.EuclideanGeometry.fermatObjective ![A, B, C] Q

/-- Definitional unfolding of `EuclideanGeometry.fermatObj`. -/
@[grind =]
theorem fermatObj_def {P : Type*} [PseudoMetricSpace P] (A B C Q : P) :
    fermatObj A B C Q = dist A Q + dist B Q + dist C Q := by
  simp only [fermatObj, PaperLib.EuclideanGeometry.fermatObjective_def, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, dist_comm]

/-- `fermatObj` is nonnegative. -/
theorem fermatObj_nonneg {P : Type*} [PseudoMetricSpace P] (A B C Q : P) :
    0 ≤ fermatObj A B C Q :=
  PaperLib.EuclideanGeometry.fermatObjective_nonneg ![A, B, C] Q

/-- Symmetry of `fermatObj` under swapping `A` and `B`. -/
theorem fermatObj_swap_left {P : Type*} [PseudoMetricSpace P] (A B C Q : P) :
    fermatObj B A C Q = fermatObj A B C Q := by
  simp only [fermatObj_def]
  ring

/-- Symmetry of `fermatObj` under swapping `B` and `C`. -/
theorem fermatObj_swap_right {P : Type*} [PseudoMetricSpace P] (A B C Q : P) :
    fermatObj A C B Q = fermatObj A B C Q := by
  simp only [fermatObj_def]
  ring

/-- Cyclic invariance of `fermatObj`. -/
theorem fermatObj_cycle {P : Type*} [PseudoMetricSpace P] (A B C Q : P) :
    fermatObj B C A Q = fermatObj A B C Q := by
  simp only [fermatObj_def]
  ring

/-- `fermatObj` is preserved by metric isometries. -/
theorem fermatObj_isometry {P₁ P₂ : Type*} [PseudoMetricSpace P₁]
    [PseudoMetricSpace P₂] {f : P₁ → P₂} (hf : Isometry f) (A B C Q : P₁) :
    fermatObj (f A) (f B) (f C) (f Q) = fermatObj A B C Q := by
  simp only [fermatObj_def, hf.dist_eq]

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- A point `P₀` is a *strict Fermat point* of `(A, B, C)` if `P₀` is distinct from `A`, `B`, `C`
and all three rays from `P₀` to `A`, `B`, `C` meet at pairwise angles `2π / 3`. -/
@[expose]
def IsStrictFermatPoint (A B C P₀ : P) : Prop :=
  P₀ ≠ A ∧ P₀ ≠ B ∧ P₀ ≠ C ∧
    ∠ A P₀ B = 2 * π / 3 ∧ ∠ B P₀ C = 2 * π / 3 ∧ ∠ C P₀ A = 2 * π / 3

/-- Definitional unfolding of `EuclideanGeometry.IsStrictFermatPoint`. -/
theorem isStrictFermatPoint_def (A B C P₀ : P) :
    IsStrictFermatPoint A B C P₀ ↔
      P₀ ≠ A ∧ P₀ ≠ B ∧ P₀ ≠ C ∧
        ∠ A P₀ B = 2 * π / 3 ∧ ∠ B P₀ C = 2 * π / 3 ∧ ∠ C P₀ A = 2 * π / 3 :=
  Iff.rfl

/-- All three vertex angles of the triple `(A, B, C)` are at most `2π / 3`. -/
@[expose]
def AllAnglesLeTwoPiDivThree (A B C : P) : Prop :=
  ∠ B A C ≤ 2 * π / 3 ∧ ∠ A B C ≤ 2 * π / 3 ∧ ∠ A C B ≤ 2 * π / 3

/-- Definitional unfolding of `EuclideanGeometry.AllAnglesLeTwoPiDivThree`. -/
@[grind =]
theorem allAnglesLeTwoPiDivThree_def (A B C : P) :
    AllAnglesLeTwoPiDivThree A B C ↔
      ∠ B A C ≤ 2 * π / 3 ∧ ∠ A B C ≤ 2 * π / 3 ∧ ∠ A C B ≤ 2 * π / 3 :=
  Iff.rfl

/-- Strict non-degeneracy and angle condition: `A`, `B`, `C` are pairwise distinct and all three
interior angles are strictly less than `2π / 3`. -/
@[expose]
def AllAnglesLtTwoPiDivThree (A B C : P) : Prop :=
  A ≠ B ∧ B ≠ C ∧ A ≠ C ∧
    ∠ B A C < 2 * π / 3 ∧ ∠ A B C < 2 * π / 3 ∧ ∠ A C B < 2 * π / 3

/-- Definitional unfolding of `EuclideanGeometry.AllAnglesLtTwoPiDivThree`. -/
@[grind =]
theorem allAnglesLtTwoPiDivThree_def (A B C : P) :
    AllAnglesLtTwoPiDivThree A B C ↔
      A ≠ B ∧ B ≠ C ∧ A ≠ C ∧
        ∠ B A C < 2 * π / 3 ∧ ∠ A B C < 2 * π / 3 ∧ ∠ A C B < 2 * π / 3 :=
  Iff.rfl

/-- `AllAnglesLtTwoPiDivThree` implies `AllAnglesLeTwoPiDivThree`. -/
theorem AllAnglesLtTwoPiDivThree.le {A B C : P} (h : AllAnglesLtTwoPiDivThree A B C) :
    AllAnglesLeTwoPiDivThree A B C :=
  ⟨h.2.2.2.1.le, h.2.2.2.2.1.le, h.2.2.2.2.2.le⟩

/-- Symmetry of `IsStrictFermatPoint` under swapping `B` and `C`. -/
theorem IsStrictFermatPoint.swap_right {A B C P₀ : P} (h : IsStrictFermatPoint A B C P₀) :
    IsStrictFermatPoint A C B P₀ :=
  ⟨h.1, h.2.2.1, h.2.1,
    (angle_comm A P₀ C).trans h.2.2.2.2.2,
    (angle_comm C P₀ B).trans h.2.2.2.2.1,
    (angle_comm B P₀ A).trans h.2.2.2.1⟩

/-- Symmetry of `IsStrictFermatPoint` under swapping `A` and `B`. -/
theorem IsStrictFermatPoint.swap_left {A B C P₀ : P} (h : IsStrictFermatPoint A B C P₀) :
    IsStrictFermatPoint B A C P₀ :=
  ⟨h.2.1, h.1, h.2.2.1,
    (angle_comm B P₀ A).trans h.2.2.2.1,
    (angle_comm A P₀ C).trans h.2.2.2.2.2,
    (angle_comm C P₀ B).trans h.2.2.2.2.1⟩

/-- Cyclic symmetry of `IsStrictFermatPoint`. -/
theorem IsStrictFermatPoint.cycle {A B C P₀ : P} (h : IsStrictFermatPoint A B C P₀) :
    IsStrictFermatPoint B C A P₀ :=
  h.swap_left.swap_right

private lemma cos_two_pi_div_three : Real.cos (2 * π / 3) = -(1 / 2) := by
  rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma sum_unitVec_eq_zero_of_isStrictFermatPoint {A B C P₀ : P}
    (hP : IsStrictFermatPoint A B C P₀) :
    (PaperLib.EuclideanGeometry.unitVec P₀ A : V) +
      PaperLib.EuclideanGeometry.unitVec P₀ B +
      PaperLib.EuclideanGeometry.unitVec P₀ C = 0 := by
  rcases hP with ⟨hPA, hPB, hPC, hAPB, hBPC, hCPA⟩
  let u₁ : V := PaperLib.EuclideanGeometry.unitVec P₀ A
  let u₂ : V := PaperLib.EuclideanGeometry.unitVec P₀ B
  let u₃ : V := PaperLib.EuclideanGeometry.unitVec P₀ C
  have h1 : ‖u₁‖ = 1 := PaperLib.EuclideanGeometry.norm_unitVec hPA
  have h2 : ‖u₂‖ = 1 := PaperLib.EuclideanGeometry.norm_unitVec hPB
  have h3 : ‖u₃‖ = 1 := PaperLib.EuclideanGeometry.norm_unitVec hPC
  have h12 : ⟪u₁, u₂⟫ = -(1 / 2) := by
    rw [PaperLib.EuclideanGeometry.inner_unitVec_eq_cos_angle hPA hPB, hAPB, cos_two_pi_div_three]
  have h23 : ⟪u₂, u₃⟫ = -(1 / 2) := by
    rw [PaperLib.EuclideanGeometry.inner_unitVec_eq_cos_angle hPB hPC, hBPC, cos_two_pi_div_three]
  have h13 : ⟪u₁, u₃⟫ = -(1 / 2) := by
    rw [real_inner_comm, PaperLib.EuclideanGeometry.inner_unitVec_eq_cos_angle hPC hPA, hCPA,
      cos_two_pi_div_three]
  have hsq : ‖u₁ + u₂ + u₃‖ ^ 2 = 0 := by
    rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, h1, h2, h3, h12, h23, h13]
    ring
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

private lemma isFermatPoint_of_isStrictFermatPoint {A B C P₀ : P}
    (hP : IsStrictFermatPoint A B C P₀) :
    PaperLib.EuclideanGeometry.IsFermatPoint ![A, B, C] P₀ := by
  have hx : P₀ ∉ Set.range ![A, B, C] := by
    rintro ⟨i, hi⟩
    fin_cases i
    · exact hP.1 hi.symm
    · exact hP.2.1 hi.symm
    · exact hP.2.2.1 hi.symm
  refine (PaperLib.EuclideanGeometry.isFermatPoint_iff_sum_unitVec_eq_zero (V := V) hx).mpr ?_
  rw [Fin.sum_univ_three]
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
    sum_unitVec_eq_zero_of_isStrictFermatPoint (V := V) hP

private lemma not_collinear_of_isStrictFermatPoint {A B C P₀ : P}
    (hP : IsStrictFermatPoint A B C P₀) :
    ¬ Collinear ℝ (Set.range ![A, B, C]) := by
  intro hcol
  have hsum := sum_unitVec_eq_zero_of_isStrictFermatPoint (V := V) hP
  rcases hP with ⟨hPA, hPB, hPC, hAPB, -, -⟩
  have hAB : B ≠ A := by
    rintro rfl
    change InnerProductGeometry.angle (B -ᵥ P₀) (B -ᵥ P₀) = 2 * π / 3 at hAPB
    rw [InnerProductGeometry.angle_self (vsub_ne_zero.mpr hPB.symm)] at hAPB
    linarith [Real.pi_pos]
  rw [collinear_iff_of_mem (Set.mem_range_self (0 : Fin 3))] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨r₁, hr₁⟩ := hv B (Set.mem_range_self (1 : Fin 3))
  obtain ⟨r₂, hr₂⟩ := hv C (Set.mem_range_self (2 : Fin 3))
  simp only [Matrix.cons_val_zero] at hr₁ hr₂
  have hBA : B -ᵥ A = r₁ • v := by rw [hr₁, vadd_vsub]
  have hCA : C -ᵥ A = r₂ • v := by rw [hr₂, vadd_vsub]
  have hr₁_ne : r₁ ≠ 0 := by
    intro h0
    apply hAB
    rw [← vsub_eq_zero_iff_eq, hBA, h0, zero_smul]
  let c : ℝ := r₂ / r₁
  have hCA_eq : C -ᵥ A = c • (B -ᵥ A) := by
    rw [hBA, hCA, smul_smul, div_mul_cancel₀ _ hr₁_ne]
  let u₁ : V := PaperLib.EuclideanGeometry.unitVec P₀ A
  let u₂ : V := PaperLib.EuclideanGeometry.unitVec P₀ B
  let u₃ : V := PaperLib.EuclideanGeometry.unitVec P₀ C
  have hu₁ : ‖u₁‖ = 1 := PaperLib.EuclideanGeometry.norm_unitVec hPA
  have hu₂ : ‖u₂‖ = 1 := PaperLib.EuclideanGeometry.norm_unitVec hPB
  have h12 : ⟪u₁, u₂⟫ = -(1 / 2) := by
    rw [PaperLib.EuclideanGeometry.inner_unitVec_eq_cos_angle hPA hPB, hAPB, cos_two_pi_div_three]
  have hu₃ : u₃ = -(u₁ + u₂) := eq_neg_of_add_eq_zero_right hsum
  have hvA : A -ᵥ P₀ = dist P₀ A • u₁ := by
    dsimp only [u₁]
    rw [PaperLib.EuclideanGeometry.unitVec_def, smul_smul,
      mul_inv_cancel₀ (dist_pos.mpr hPA).ne', one_smul]
  have hvB : B -ᵥ P₀ = dist P₀ B • u₂ := by
    dsimp only [u₂]
    rw [PaperLib.EuclideanGeometry.unitVec_def, smul_smul,
      mul_inv_cancel₀ (dist_pos.mpr hPB).ne', one_smul]
  have hvC : C -ᵥ P₀ = dist P₀ C • u₃ := by
    dsimp only [u₃]
    rw [PaperLib.EuclideanGeometry.unitVec_def, smul_smul,
      mul_inv_cancel₀ (dist_pos.mpr hPC).ne', one_smul]
  have hcomb : (-dist P₀ A - dist P₀ C + c * dist P₀ A) • u₁ +
      (-dist P₀ C - c * dist P₀ B) • u₂ = 0 := by
    have h1 : B -ᵥ A = dist P₀ B • u₂ - dist P₀ A • u₁ := by
      rw [← vsub_sub_vsub_cancel_right B A P₀, hvB, hvA]
    have h2 : C -ᵥ A = -(dist P₀ A + dist P₀ C) • u₁ - dist P₀ C • u₂ := by
      rw [← vsub_sub_vsub_cancel_right C A P₀, hvC, hvA, hu₃]
      module
    have hzero : (C -ᵥ A) - c • (B -ᵥ A) = 0 := sub_eq_zero.mpr hCA_eq
    rw [h2, h1] at hzero
    calc (-dist P₀ A - dist P₀ C + c * dist P₀ A) • u₁ + (-dist P₀ C - c * dist P₀ B) • u₂
        = (-(dist P₀ A + dist P₀ C) • u₁ - dist P₀ C • u₂) -
            c • (dist P₀ B • u₂ - dist P₀ A • u₁) := by module
      _ = 0 := hzero
  set a : ℝ := -dist P₀ A - dist P₀ C + c * dist P₀ A
  set b : ℝ := -dist P₀ C - c * dist P₀ B
  have hsq : ‖a • u₁ + b • u₂‖ ^ 2 = 0 := by rw [hcomb, norm_zero, sq, mul_zero]
  rw [norm_add_sq_real, norm_smul, norm_smul, hu₁, hu₂, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
    real_inner_smul_right, h12] at hsq
  have hquad : (a - b / 2) ^ 2 + 3 / 4 * b ^ 2 = 0 := by linarith
  have hb0 : b = 0 := by nlinarith [sq_nonneg (a - b / 2)]
  have ha0 : a = 0 := by nlinarith [sq_nonneg (a - b / 2)]
  have hdA : 0 < dist P₀ A := dist_pos.mpr hPA
  have hdB : 0 < dist P₀ B := dist_pos.mpr hPB
  have hdC : 0 < dist P₀ C := dist_pos.mpr hPC
  rcases le_or_gt c 0 with hc | hc <;> nlinarith

private lemma not_collinear_of_abs_inner_lt_one {A B C : P}
    (hAB : A ≠ B) (hAC : A ≠ C)
    (habs : |⟪(PaperLib.EuclideanGeometry.unitVec A B : V),
      PaperLib.EuclideanGeometry.unitVec A C⟫| < 1) :
    ¬ Collinear ℝ (Set.range ![A, B, C]) := by
  intro hcol
  rw [collinear_iff_of_mem (Set.mem_range_self (0 : Fin 3))] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨r₁, hr₁⟩ := hv B (Set.mem_range_self (1 : Fin 3))
  obtain ⟨r₂, hr₂⟩ := hv C (Set.mem_range_self (2 : Fin 3))
  simp only [Matrix.cons_val_zero] at hr₁ hr₂
  have hBA : B -ᵥ A = r₁ • v := by rw [hr₁, vadd_vsub]
  have hCA : C -ᵥ A = r₂ • v := by rw [hr₂, vadd_vsub]
  have hr₁_ne : r₁ ≠ 0 := by
    intro h0
    apply hAB.symm
    rw [← vsub_eq_zero_iff_eq, hBA, h0, zero_smul]
  let c : ℝ := r₂ / r₁
  have hCA_eq : C -ᵥ A = c • (B -ᵥ A) := by
    rw [hBA, hCA, smul_smul, div_mul_cancel₀ _ hr₁_ne]
  let u₁ : V := PaperLib.EuclideanGeometry.unitVec A B
  let u₂ : V := PaperLib.EuclideanGeometry.unitVec A C
  have hu₁ : ‖u₁‖ = 1 := PaperLib.EuclideanGeometry.norm_unitVec hAB
  have hu₂ : ‖u₂‖ = 1 := PaperLib.EuclideanGeometry.norm_unitVec hAC
  let k : ℝ := (dist A C)⁻¹ * (c * dist A B)
  have hu₂_eq : u₂ = k • u₁ := by
    change PaperLib.EuclideanGeometry.unitVec A C = k • PaperLib.EuclideanGeometry.unitVec A B
    rw [PaperLib.EuclideanGeometry.unitVec_def, PaperLib.EuclideanGeometry.unitVec_def, hCA_eq,
      smul_smul, smul_smul]
    congr 1
    have hdB_ne : dist A B ≠ 0 := (dist_pos.mpr hAB).ne'
    dsimp only [k]
    field_simp [hdB_ne]
  have hk_abs : |k| = 1 := by
    have hn := congrArg norm hu₂_eq
    rwa [hu₂, norm_smul, Real.norm_eq_abs, hu₁, mul_one, eq_comm] at hn
  have hinner_abs : |⟪u₁, u₂⟫| = 1 := by
    rw [hu₂_eq, real_inner_smul_right, real_inner_self_eq_norm_sq, hu₁, one_pow, mul_one]
    exact hk_abs
  linarith

/-- **Global optimality of a strict Fermat point**: in any real Euclidean affine space, any
strict Fermat point `P₀` of `(A, B, C)` minimizes `fermatObj A B C`. -/
theorem fermatObj_le_of_isStrictFermatPoint {A B C P₀ : P} (hP : IsStrictFermatPoint A B C P₀)
    (Q : P) :
    fermatObj A B C P₀ ≤ fermatObj A B C Q :=
  (PaperLib.EuclideanGeometry.isFermatPoint_iff ![A, B, C] P₀).mp
    (isFermatPoint_of_isStrictFermatPoint (V := V) hP) Q

/-- **Uniqueness of the strict Fermat point**: any point `Q` achieving `fermatObj A B C Q ≤
fermatObj A B C P₀` equals `P₀`. -/
theorem eq_of_fermatObj_le_of_isStrictFermatPoint {A B C P₀ Q : P}
    (hP : IsStrictFermatPoint A B C P₀) (hQ : fermatObj A B C Q ≤ fermatObj A B C P₀) :
    Q = P₀ := by
  by_contra hne
  have hlt := PaperLib.EuclideanGeometry.fermatObjective_lineMap_lt (V := V) (P := P)
    ![A, B, C] (not_collinear_of_isStrictFermatPoint (V := V) hP) hne
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hmin : fermatObj A B C P₀ ≤ fermatObj A B C (AffineMap.lineMap Q P₀ (1 / 2 : ℝ)) :=
    fermatObj_le_of_isStrictFermatPoint (V := V) hP _
  change fermatObj A B C (AffineMap.lineMap Q P₀ (1 / 2 : ℝ)) <
    1 / 2 * fermatObj A B C Q + 1 / 2 * fermatObj A B C P₀ at hlt
  linarith

/-- **Vertex optimality at large angle**: if `2π / 3 ≤ ∠ B A C` (or if `A = B` or `A = C`), then
the vertex `A` minimizes `fermatObj A B C`. -/
theorem fermatObj_le_vertex_of_two_pi_div_three_le {A B C : P}
    (h : A = B ∨ A = C ∨ 2 * π / 3 ≤ ∠ B A C) (Q : P) :
    fermatObj A B C A ≤ fermatObj A B C Q := by
  change PaperLib.EuclideanGeometry.fermatObjective ![A, B, C] A ≤
    PaperLib.EuclideanGeometry.fermatObjective ![A, B, C] Q
  refine (PaperLib.EuclideanGeometry.isFermatPoint_iff ![A, B, C] A).mp
    (PaperLib.EuclideanGeometry.isFermatPoint_of_norm_sum_unitVec_le_one (V := V) ![A, B, C]
      0 ?_) Q
  have herase : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  rw [herase, Finset.sum_pair (by decide)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rcases h with rfl | rfl | hAng
  · rw [PaperLib.EuclideanGeometry.unitVec_self, zero_add]
    by_cases hAC : A = C
    · subst hAC; simp
    · rw [PaperLib.EuclideanGeometry.norm_unitVec hAC]
  · rw [PaperLib.EuclideanGeometry.unitVec_self, add_zero]
    by_cases hAB : A = B
    · subst hAB; simp
    · rw [PaperLib.EuclideanGeometry.norm_unitVec hAB]
  · by_cases hAB : A = B
    · subst hAB; rw [PaperLib.EuclideanGeometry.unitVec_self, zero_add]
      by_cases hAC : A = C
      · subst hAC; simp
      · rw [PaperLib.EuclideanGeometry.norm_unitVec hAC]
    by_cases hAC : A = C
    · subst hAC; rw [PaperLib.EuclideanGeometry.unitVec_self, add_zero,
        PaperLib.EuclideanGeometry.norm_unitVec hAB]
    have h1 : ‖(PaperLib.EuclideanGeometry.unitVec A B : V)‖ = 1 :=
      PaperLib.EuclideanGeometry.norm_unitVec hAB
    have h2 : ‖(PaperLib.EuclideanGeometry.unitVec A C : V)‖ = 1 :=
      PaperLib.EuclideanGeometry.norm_unitVec hAC
    have hcos : Real.cos (∠ B A C) ≤ -(1 / 2) := by
      rw [← cos_two_pi_div_three]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨_root_.EuclideanGeometry.angle_nonneg _ _ _, _root_.EuclideanGeometry.angle_le_pi _ _ _⟩
        hAng
    have h12 : ⟪(PaperLib.EuclideanGeometry.unitVec A B : V),
        PaperLib.EuclideanGeometry.unitVec A C⟫ ≤ -(1 / 2) := by
      rwa [PaperLib.EuclideanGeometry.inner_unitVec_eq_cos_angle hAB hAC]
    have hsq : ‖(PaperLib.EuclideanGeometry.unitVec A B : V) +
        PaperLib.EuclideanGeometry.unitVec A C‖ ^ 2 ≤ 1 ^ 2 := by
      rw [norm_add_sq_real, h1, h2]
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- **Uniqueness of the large-angle vertex minimizer**: if `A = B`, `A = C`, or `2π / 3 ≤ ∠ B A C`,
and `fermatObj A B C Q ≤ fermatObj A B C A`, then `Q = A`. -/
theorem eq_vertex_of_fermatObj_le_of_two_pi_div_three_le {A B C Q : P}
    (h : A = B ∨ A = C ∨ 2 * π / 3 ≤ ∠ B A C) (hQ : fermatObj A B C Q ≤ fermatObj A B C A) :
    Q = A := by
  rcases h with rfl | rfl | hAng
  · simp only [fermatObj_def, dist_self, zero_add] at hQ
    have hdist0 : dist A Q ≤ 0 := by
      linarith [dist_triangle A Q C, dist_comm A C, dist_comm Q C]
    exact (dist_eq_zero.mp (le_antisymm hdist0 dist_nonneg)).symm
  · simp only [fermatObj_def, dist_self, add_zero] at hQ
    have hdist0 : dist A Q ≤ 0 := by
      linarith [dist_triangle A Q B, dist_comm A B, dist_comm Q B]
    exact (dist_eq_zero.mp (le_antisymm hdist0 dist_nonneg)).symm
  · by_cases hAB : A = B
    · subst hAB; simp only [fermatObj_def, dist_self, zero_add] at hQ
      have hdist0 : dist A Q ≤ 0 := by
        linarith [dist_triangle A Q C, dist_comm A C, dist_comm Q C]
      exact (dist_eq_zero.mp (le_antisymm hdist0 dist_nonneg)).symm
    by_cases hAC : A = C
    · subst hAC; simp only [fermatObj_def, dist_self, add_zero] at hQ
      have hdist0 : dist A Q ≤ 0 := by
        linarith [dist_triangle A Q B, dist_comm A B, dist_comm Q B]
      exact (dist_eq_zero.mp (le_antisymm hdist0 dist_nonneg)).symm
    let u₁ : V := PaperLib.EuclideanGeometry.unitVec A B
    let u₂ : V := PaperLib.EuclideanGeometry.unitVec A C
    have hu₁ : ‖u₁‖ = 1 := PaperLib.EuclideanGeometry.norm_unitVec hAB
    have hu₂ : ‖u₂‖ = 1 := PaperLib.EuclideanGeometry.norm_unitVec hAC
    by_cases hsum0 : u₁ + u₂ = 0
    · have hu₂_neg : u₂ = -u₁ := eq_neg_of_add_eq_zero_right hsum0
      have hvB : B -ᵥ A = dist A B • u₁ := by
        dsimp only [u₁]
        rw [PaperLib.EuclideanGeometry.unitVec_def, smul_smul,
          mul_inv_cancel₀ (dist_pos.mpr hAB).ne', one_smul]
      have hvC : C -ᵥ A = dist A C • (-u₁) := by
        rw [← hu₂_neg]
        dsimp only [u₂]
        rw [PaperLib.EuclideanGeometry.unitVec_def, smul_smul,
          mul_inv_cancel₀ (dist_pos.mpr hAC).ne', one_smul]
      have hBC : dist B C = dist B A + dist C A := by
        rw [dist_eq_norm_vsub V B C, ← vsub_sub_vsub_cancel_right B C A, hvB, hvC,
          smul_neg, sub_neg_eq_add, ← add_smul, norm_smul,
          Real.norm_of_nonneg (add_nonneg dist_nonneg dist_nonneg), hu₁, mul_one,
          dist_comm B A, dist_comm C A]
      simp only [fermatObj_def, dist_self, zero_add] at hQ
      have htri : dist B C ≤ dist B Q + dist C Q := by
        simpa [dist_comm Q C] using dist_triangle B Q C
      have hdist0 : dist A Q ≤ 0 := by linarith
      exact (dist_eq_zero.mp (le_antisymm hdist0 dist_nonneg)).symm
    · have hu_ne : ⟪u₁, u₂⟫ ≠ -1 := fun h1 ↦ hsum0 <| norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
        rw [norm_add_sq_real, hu₁, hu₂, h1]; ring
      have hcos : Real.cos (∠ B A C) ≤ -(1 / 2) := by
        rw [← cos_two_pi_div_three]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨by positivity, by linarith [Real.pi_pos]⟩
          ⟨_root_.EuclideanGeometry.angle_nonneg _ _ _, _root_.EuclideanGeometry.angle_le_pi _ _ _⟩
          hAng
      have h12 : ⟪u₁, u₂⟫ ≤ -(1 / 2) := by
        dsimp only [u₁, u₂]
        rwa [PaperLib.EuclideanGeometry.inner_unitVec_eq_cos_angle hAB hAC]
      have hge1 : -1 < ⟪u₁, u₂⟫ := lt_of_le_of_ne
        (by simpa [hu₁, hu₂] using neg_le_of_abs_le (abs_real_inner_le_norm u₁ u₂)) hu_ne.symm
      have habs : |⟪u₁, u₂⟫| < 1 := abs_lt.mpr ⟨hge1, by linarith⟩
      by_contra hne
      have hlt := PaperLib.EuclideanGeometry.fermatObjective_lineMap_lt (V := V) (P := P)
        ![A, B, C] (not_collinear_of_abs_inner_lt_one (V := V) hAB hAC habs) hne
        (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      have hmin : fermatObj A B C A ≤ fermatObj A B C (AffineMap.lineMap Q A (1 / 2 : ℝ)) :=
        fermatObj_le_vertex_of_two_pi_div_three_le (V := V) (Or.inr (Or.inr hAng)) _
      change fermatObj A B C (AffineMap.lineMap Q A (1 / 2 : ℝ)) <
        1 / 2 * fermatObj A B C Q + 1 / 2 * fermatObj A B C A at hlt
      linarith

/-- **Converse non-existence of strict Fermat points**: if `A = B`, `A = C`, or `2π / 3 ≤ ∠ B A C`,
then `(A, B, C)` admits no strict Fermat point `P₀`. -/
theorem not_isStrictFermatPoint_of_two_pi_div_three_le {A B C : P}
    (h : A = B ∨ A = C ∨ 2 * π / 3 ≤ ∠ B A C) :
    ¬ ∃ P₀ : P, IsStrictFermatPoint A B C P₀ := by
  rintro ⟨P₀, hP₀⟩
  exact hP₀.1 (eq_vertex_of_fermatObj_le_of_two_pi_div_three_le h
    (fermatObj_le_of_isStrictFermatPoint hP₀ A))

/-- Symmetric non-existence of strict Fermat points when any of the three vertex angles is at
least `2π / 3` (or vertices coincide). -/
theorem not_isStrictFermatPoint_of_not_allAnglesLt {A B C : P}
    (h : ¬ AllAnglesLtTwoPiDivThree A B C) :
    ¬ ∃ P₀ : P, IsStrictFermatPoint A B C P₀ := by
  rintro ⟨P₀, hP₀⟩
  apply h
  have hAB : A ≠ B := fun h0 ↦ not_isStrictFermatPoint_of_two_pi_div_three_le (Or.inl h0) ⟨P₀, hP₀⟩
  have hBC : B ≠ C := fun h0 ↦
    not_isStrictFermatPoint_of_two_pi_div_three_le (Or.inl h0) ⟨P₀, hP₀.cycle⟩
  have hAC : A ≠ C := fun h0 ↦
    not_isStrictFermatPoint_of_two_pi_div_three_le (Or.inr (Or.inl h0)) ⟨P₀, hP₀⟩
  have hA : ∠ B A C < 2 * π / 3 := by
    by_contra! hle
    exact not_isStrictFermatPoint_of_two_pi_div_three_le (Or.inr (Or.inr hle)) ⟨P₀, hP₀⟩
  have hB : ∠ A B C < 2 * π / 3 := by
    by_contra! hle
    exact not_isStrictFermatPoint_of_two_pi_div_three_le
      (Or.inr (Or.inr (by rwa [angle_comm]))) ⟨P₀, hP₀.cycle⟩
  have hC : ∠ A C B < 2 * π / 3 := by
    by_contra! hle
    exact not_isStrictFermatPoint_of_two_pi_div_three_le (Or.inr (Or.inr hle)) ⟨P₀, hP₀.cycle.cycle⟩
  exact ⟨hAB, hBC, hAC, hA, hB, hC⟩

end GeneralMetricAndInnerProduct

end EuclideanGeometry
