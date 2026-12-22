module

public import PaperLib.Analysis.CStarAlgebra.StrongBirkhoff
public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import PaperLib.Analysis.Matrix.NumericalRange
public import PaperLib.Analysis.NormedSpace.Orthogonality
public import TauCeti.Analysis.InnerProductSpace.RankOne
public import TauCeti.Analysis.Matrix.EuclideanLin

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Numerical Radius Orthogonality and Strong Birkhoff--James Comparison

This module defines numerical radius orthogonality (`⊥_w`) and strong numerical radius
orthogonality (`⊥_w^s`) for bounded linear operators on inner product spaces and for square
matrices, establishes their algebraic invariance, adjoint invariance, self-adjoint equivalence with
Birkhoff--James orthogonality, and normaloid comparison `⊥_w^s ⇒ ⊥_B^s` together with a `2 × 2`
self-adjoint separation witness (using `CStarAlgebra.IsStrongBirkhoffOrthogonal`), and develops
the matrix rank-one outer product `Matrix.rankOne` and isometric `*`-algebraic bridges via
`Matrix.toEuclideanCLM`.

## Main declarations

- `ContinuousLinearMap.IsNumericalRadiusOrthogonal`,
  `ContinuousLinearMap.IsStrongNumericalRadiusOrthogonal`: numerical radius orthogonality and
  strong numerical radius orthogonality on `E →L[𝕜] E`, with `_def` expansions, `@[simp]`
  zero/self lemmas, scalar-homogeneity equivalences, and unitary, antiunitary, and adjoint
  invariances.
- `IsSelfAdjoint.isNumericalRadiusOrthogonal_complex_iff_real`,
  `IsSelfAdjoint.isNumericalRadiusOrthogonal_iff_isBirkhoffOrthogonal`: equivalence between
  complex/real numerical radius orthogonality and Birkhoff--James orthogonality on self-adjoint
  operators.
- `ContinuousLinearMap.IsStrongNumericalRadiusOrthogonal.isStrongBirkhoffOrthogonal_of_normaloid`,
  `ContinuousLinearMap.exists_orthonormal_pair_of_two_le_rank`,
  `ContinuousLinearMap.exists_isStrongBirkhoffOrthogonal_not_isStrongNumericalRadiusOrthogonal`:
  normaloid implication `⊥_w^s ⇒ ⊥_B^s` and self-adjoint rank-one/two separation witness.
- `Matrix.IsNumericalRadiusOrthogonal`, `Matrix.IsStrongNumericalRadiusOrthogonal`,
  `Matrix.rankOne`: matrix orthogonality predicates, rank-one outer product calculus, and
  `Matrix.toEuclideanCLM` bridges.

## References

* Shaoxing Sun, Jinchuan Hou, Xiaofei Qi, *Orthograph related to mutual (strong) numerical
  radius orthogonality on operator algebra*, arXiv:2610.33422 (2026) (source licensed under CC
  BY 4.0).
-/

public section

open scoped InnerProductSpace ComplexConjugate

namespace ContinuousLinearMap

/-! ### Core Orthogonality Predicates and Scaling Laws -/

section Defs

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

variable (𝕜) in
/-- Numerical radius orthogonality `A ⊥_w B` on `E →L[𝕜] E`:
`(A + c • B).numericalRadius ≥ A.numericalRadius` for every scalar `c : 𝕜`. -/
def IsNumericalRadiusOrthogonal (A B : E →L[𝕜] E) : Prop :=
  ∀ c : 𝕜, A.numericalRadius ≤ (A + c • B).numericalRadius

/-- Definitional expansion of `IsNumericalRadiusOrthogonal`. -/
theorem isNumericalRadiusOrthogonal_def {A B : E →L[𝕜] E} :
    IsNumericalRadiusOrthogonal 𝕜 A B ↔ ∀ c : 𝕜, A.numericalRadius ≤ (A + c • B).numericalRadius :=
  Iff.rfl

/-- Strong numerical radius orthogonality `A ⊥_w^s B` on `E →L[𝕜] E`:
`(A + B * C).numericalRadius ≥ A.numericalRadius` for every `C : E →L[𝕜] E`. -/
def IsStrongNumericalRadiusOrthogonal (A B : E →L[𝕜] E) : Prop :=
  ∀ C : E →L[𝕜] E, A.numericalRadius ≤ (A + B * C).numericalRadius

/-- Definitional expansion of `IsStrongNumericalRadiusOrthogonal`. -/
theorem isStrongNumericalRadiusOrthogonal_def {A B : E →L[𝕜] E} :
    IsStrongNumericalRadiusOrthogonal A B ↔
      ∀ C : E →L[𝕜] E, A.numericalRadius ≤ (A + B * C).numericalRadius :=
  Iff.rfl

@[simp, grind .]
theorem isNumericalRadiusOrthogonal_zero_left (B : E →L[𝕜] E) :
    IsNumericalRadiusOrthogonal 𝕜 (0 : E →L[𝕜] E) B := fun c ↦ by
  simpa using (c • B).numericalRadius_nonneg

@[simp, grind .]
theorem isNumericalRadiusOrthogonal_zero_right (A : E →L[𝕜] E) :
    IsNumericalRadiusOrthogonal 𝕜 A (0 : E →L[𝕜] E) := fun _ ↦ by
  simp

@[simp, grind .]
theorem isStrongNumericalRadiusOrthogonal_zero_left (B : E →L[𝕜] E) :
    IsStrongNumericalRadiusOrthogonal (0 : E →L[𝕜] E) B := fun C ↦ by
  simpa using (B * C).numericalRadius_nonneg

@[simp, grind .]
theorem isStrongNumericalRadiusOrthogonal_zero_right (A : E →L[𝕜] E) :
    IsStrongNumericalRadiusOrthogonal A (0 : E →L[𝕜] E) := fun _ ↦ by
  simp

/-- Self numerical radius orthogonality `A ⊥_w A` holds iff `A.numericalRadius = 0`. -/
theorem isNumericalRadiusOrthogonal_self_iff_numericalRadius_eq_zero {A : E →L[𝕜] E} :
    IsNumericalRadiusOrthogonal 𝕜 A A ↔ A.numericalRadius = 0 := by
  refine ⟨fun h ↦ le_antisymm ?_ A.numericalRadius_nonneg, fun h c ↦ ?_⟩
  · simpa using h (-1)
  · simp [h, numericalRadius_nonneg]

/-- Strong self numerical radius orthogonality `A ⊥_w^s A` holds iff `A.numericalRadius = 0`. -/
theorem isStrongNumericalRadiusOrthogonal_self_iff_numericalRadius_eq_zero {A : E →L[𝕜] E} :
    IsStrongNumericalRadiusOrthogonal A A ↔ A.numericalRadius = 0 := by
  refine ⟨fun h ↦ le_antisymm ?_ A.numericalRadius_nonneg, fun h C ↦ ?_⟩
  · simpa using h (-1)
  · simp [h, numericalRadius_nonneg]

/-- Right scalar homogeneity of `IsNumericalRadiusOrthogonal`. -/
theorem IsNumericalRadiusOrthogonal.smul_right {A B : E →L[𝕜] E}
    (h : IsNumericalRadiusOrthogonal 𝕜 A B) (b : 𝕜) :
    IsNumericalRadiusOrthogonal 𝕜 A (b • B) := fun c ↦ by
  simpa only [smul_smul] using h (c * b)

/-- Left scalar homogeneity of `IsNumericalRadiusOrthogonal`. -/
theorem IsNumericalRadiusOrthogonal.smul_left {A B : E →L[𝕜] E}
    (h : IsNumericalRadiusOrthogonal 𝕜 A B) (a : 𝕜) :
    IsNumericalRadiusOrthogonal 𝕜 (a • A) B := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · intro c
    have heq : a • A + c • B = a • (A + (a⁻¹ * c) • B) := by
      rw [smul_add, smul_smul, mul_inv_cancel_left₀ ha]
    rw [heq, numericalRadius_smul, numericalRadius_smul]
    exact mul_le_mul_of_nonneg_left (h (a⁻¹ * c)) (norm_nonneg a)

/-- Joint scalar homogeneity of `IsNumericalRadiusOrthogonal`. -/
theorem IsNumericalRadiusOrthogonal.smul {A B : E →L[𝕜] E}
    (h : IsNumericalRadiusOrthogonal 𝕜 A B) (a b : 𝕜) :
    IsNumericalRadiusOrthogonal 𝕜 (a • A) (b • B) :=
  (h.smul_left a).smul_right b

@[simp]
theorem isNumericalRadiusOrthogonal_smul_left_iff {A B : E →L[𝕜] E} {a : 𝕜} (ha : a ≠ 0) :
    IsNumericalRadiusOrthogonal 𝕜 (a • A) B ↔ IsNumericalRadiusOrthogonal 𝕜 A B :=
  ⟨fun h ↦ by simpa [inv_smul_smul₀ ha] using h.smul_left a⁻¹, fun h ↦ h.smul_left a⟩

@[simp]
theorem isNumericalRadiusOrthogonal_smul_right_iff {A B : E →L[𝕜] E} {b : 𝕜} (hb : b ≠ 0) :
    IsNumericalRadiusOrthogonal 𝕜 A (b • B) ↔ IsNumericalRadiusOrthogonal 𝕜 A B :=
  ⟨fun h ↦ by simpa [inv_smul_smul₀ hb] using h.smul_right b⁻¹, fun h ↦ h.smul_right b⟩

@[simp]
theorem isNumericalRadiusOrthogonal_neg_left {A B : E →L[𝕜] E} :
    IsNumericalRadiusOrthogonal 𝕜 (-A) B ↔ IsNumericalRadiusOrthogonal 𝕜 A B := by
  simpa using isNumericalRadiusOrthogonal_smul_left_iff (A := A) (B := B)
    (a := (-1 : 𝕜)) (neg_ne_zero.mpr one_ne_zero)

@[simp]
theorem isNumericalRadiusOrthogonal_neg_right {A B : E →L[𝕜] E} :
    IsNumericalRadiusOrthogonal 𝕜 A (-B) ↔ IsNumericalRadiusOrthogonal 𝕜 A B := by
  simpa using isNumericalRadiusOrthogonal_smul_right_iff (A := A) (B := B)
    (b := (-1 : 𝕜)) (neg_ne_zero.mpr one_ne_zero)

/-- Right scalar homogeneity of `IsStrongNumericalRadiusOrthogonal`. -/
theorem IsStrongNumericalRadiusOrthogonal.smul_right {A B : E →L[𝕜] E}
    (h : IsStrongNumericalRadiusOrthogonal A B) (b : 𝕜) :
    IsStrongNumericalRadiusOrthogonal A (b • B) := fun C ↦ by
  simpa [smul_mul_assoc] using h (b • C)

/-- Left scalar homogeneity of `IsStrongNumericalRadiusOrthogonal`. -/
theorem IsStrongNumericalRadiusOrthogonal.smul_left {A B : E →L[𝕜] E}
    (h : IsStrongNumericalRadiusOrthogonal A B) (a : 𝕜) :
    IsStrongNumericalRadiusOrthogonal (a • A) B := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · intro C
    have heq : a • A + B * C = a • (A + B * (a⁻¹ • C)) := by
      rw [smul_add, mul_smul_comm, smul_smul, mul_inv_cancel₀ ha, one_smul]
    rw [heq, numericalRadius_smul, numericalRadius_smul]
    exact mul_le_mul_of_nonneg_left (h (a⁻¹ • C)) (norm_nonneg a)

/-- Joint scalar homogeneity of `IsStrongNumericalRadiusOrthogonal`. -/
theorem IsStrongNumericalRadiusOrthogonal.smul {A B : E →L[𝕜] E}
    (h : IsStrongNumericalRadiusOrthogonal A B) (a b : 𝕜) :
    IsStrongNumericalRadiusOrthogonal (a • A) (b • B) :=
  (h.smul_left a).smul_right b

@[simp]
theorem isStrongNumericalRadiusOrthogonal_smul_left_iff {A B : E →L[𝕜] E} {a : 𝕜}
    (ha : a ≠ 0) :
    IsStrongNumericalRadiusOrthogonal (a • A) B ↔ IsStrongNumericalRadiusOrthogonal A B :=
  ⟨fun h ↦ by simpa [inv_smul_smul₀ ha] using h.smul_left a⁻¹, fun h ↦ h.smul_left a⟩

@[simp]
theorem isStrongNumericalRadiusOrthogonal_smul_right_iff {A B : E →L[𝕜] E} {b : 𝕜}
    (hb : b ≠ 0) :
    IsStrongNumericalRadiusOrthogonal A (b • B) ↔ IsStrongNumericalRadiusOrthogonal A B :=
  ⟨fun h ↦ by simpa [inv_smul_smul₀ hb] using h.smul_right b⁻¹, fun h ↦ h.smul_right b⟩

@[simp]
theorem isStrongNumericalRadiusOrthogonal_neg_left {A B : E →L[𝕜] E} :
    IsStrongNumericalRadiusOrthogonal (-A) B ↔ IsStrongNumericalRadiusOrthogonal A B := by
  simpa using isStrongNumericalRadiusOrthogonal_smul_left_iff (A := A) (B := B)
    (a := (-1 : 𝕜)) (neg_ne_zero.mpr one_ne_zero)

@[simp]
theorem isStrongNumericalRadiusOrthogonal_neg_right {A B : E →L[𝕜] E} :
    IsStrongNumericalRadiusOrthogonal A (-B) ↔ IsStrongNumericalRadiusOrthogonal A B := by
  simpa using isStrongNumericalRadiusOrthogonal_smul_right_iff (A := A) (B := B)
    (b := (-1 : 𝕜)) (neg_ne_zero.mpr one_ne_zero)

/-- Equivalence between `A ⊥_w^s B` and `A ⊥_w B * C` for all `C`. -/
theorem isStrongNumericalRadiusOrthogonal_iff_forall_comp {A B : E →L[𝕜] E} :
    IsStrongNumericalRadiusOrthogonal A B ↔
      ∀ C : E →L[𝕜] E, IsNumericalRadiusOrthogonal 𝕜 A (B * C) := by
  refine ⟨fun h C c ↦ ?_, fun h C ↦ ?_⟩
  · simpa [mul_smul_comm] using h (c • C)
  · simpa using h C 1

/-- Strong numerical radius orthogonality implies numerical radius orthogonality. -/
theorem IsStrongNumericalRadiusOrthogonal.isNumericalRadiusOrthogonal {A B : E →L[𝕜] E}
    (h : IsStrongNumericalRadiusOrthogonal A B) : IsNumericalRadiusOrthogonal 𝕜 A B := by
  simpa using (isStrongNumericalRadiusOrthogonal_iff_forall_comp.mp h) 1

/-- Unitary/isometric conjugation invariance of `IsNumericalRadiusOrthogonal`. -/
theorem isNumericalRadiusOrthogonal_linearIsometryEquiv_conj_iff {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] (U : F ≃ₗᵢ[𝕜] E) (A B : E →L[𝕜] E) :
    IsNumericalRadiusOrthogonal 𝕜
        ((U.symm : E →L[𝕜] F) ∘L A ∘L (U : F →L[𝕜] E))
        ((U.symm : E →L[𝕜] F) ∘L B ∘L (U : F →L[𝕜] E)) ↔
      IsNumericalRadiusOrthogonal 𝕜 A B := by
  simp only [isNumericalRadiusOrthogonal_def]
  refine forall_congr' fun c ↦ ?_
  have heq :
      ((U.symm : E →L[𝕜] F) ∘L A ∘L (U : F →L[𝕜] E)) +
          c • ((U.symm : E →L[𝕜] F) ∘L B ∘L (U : F →L[𝕜] E)) =
        ((U.symm : E →L[𝕜] F) ∘L (A + c • B) ∘L (U : F →L[𝕜] E)) := by
    ext x; simp
  rw [heq, numericalRadius_linearIsometryEquiv_conj, numericalRadius_linearIsometryEquiv_conj]

/-- Unitary/isometric conjugation invariance of `IsStrongNumericalRadiusOrthogonal`. -/
theorem isStrongNumericalRadiusOrthogonal_linearIsometryEquiv_conj_iff {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] (U : F ≃ₗᵢ[𝕜] E) (A B : E →L[𝕜] E) :
    IsStrongNumericalRadiusOrthogonal
        ((U.symm : E →L[𝕜] F) ∘L A ∘L (U : F →L[𝕜] E))
        ((U.symm : E →L[𝕜] F) ∘L B ∘L (U : F →L[𝕜] E)) ↔
      IsStrongNumericalRadiusOrthogonal A B := by
  refine ⟨fun h C ↦ ?_, fun h C ↦ ?_⟩
  · let C' : F →L[𝕜] F := (U.symm : E →L[𝕜] F) ∘L C ∘L (U : F →L[𝕜] E)
    have h1 := h C'
    have hconj :
        ((U.symm : E →L[𝕜] F) ∘L A ∘L (U : F →L[𝕜] E)) +
            ((U.symm : E →L[𝕜] F) ∘L B ∘L (U : F →L[𝕜] E)) * C' =
          ((U.symm : E →L[𝕜] F) ∘L (A + B * C) ∘L (U : F →L[𝕜] E)) := by
      ext x; simp [C', ContinuousLinearMap.mul_def]
    rwa [hconj, numericalRadius_linearIsometryEquiv_conj,
      numericalRadius_linearIsometryEquiv_conj] at h1
  · let C' : E →L[𝕜] E := (U : F →L[𝕜] E) ∘L C ∘L (U.symm : E →L[𝕜] F)
    have h1 := h C'
    have hconj :
        ((U.symm : E →L[𝕜] F) ∘L A ∘L (U : F →L[𝕜] E)) +
            ((U.symm : E →L[𝕜] F) ∘L B ∘L (U : F →L[𝕜] E)) * C =
          ((U.symm : E →L[𝕜] F) ∘L (A + B * C') ∘L (U : F →L[𝕜] E)) := by
      ext x; simp [C', ContinuousLinearMap.mul_def]
    rwa [hconj, numericalRadius_linearIsometryEquiv_conj,
      numericalRadius_linearIsometryEquiv_conj]

/-- Adjoint invariance of numerical radius orthogonality. -/
@[simp]
theorem isNumericalRadiusOrthogonal_adjoint_iff [CompleteSpace E] (A B : E →L[𝕜] E) :
    IsNumericalRadiusOrthogonal 𝕜 A.adjoint B.adjoint ↔ IsNumericalRadiusOrthogonal 𝕜 A B := by
  refine ⟨fun h c ↦ ?_, fun h c ↦ ?_⟩
  · have hc := h (star c)
    rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
      ← star_smul, ← star_add, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.star_eq_adjoint, numericalRadius_adjoint,
      numericalRadius_adjoint] at hc
    exact hc
  · have hc := h (star c)
    rw [← numericalRadius_adjoint A, ← numericalRadius_adjoint (A + star c • B),
      ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
      star_add, star_smul, star_star, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.star_eq_adjoint] at hc
    exact hc

end Defs

section ComplexSelf

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

@[simp]
theorem isNumericalRadiusOrthogonal_self_iff {A : E →L[ℂ] E} :
    IsNumericalRadiusOrthogonal ℂ A A ↔ A = 0 := by
  rw [isNumericalRadiusOrthogonal_self_iff_numericalRadius_eq_zero, numericalRadius_eq_zero_iff]

@[simp]
theorem isStrongNumericalRadiusOrthogonal_self_iff {A : E →L[ℂ] E} :
    IsStrongNumericalRadiusOrthogonal A A ↔ A = 0 := by
  rw [isStrongNumericalRadiusOrthogonal_self_iff_numericalRadius_eq_zero,
    numericalRadius_eq_zero_iff]

private lemma inner_antilinearIsometryEquiv_map_map {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (V : F ≃ₗᵢ⋆[ℂ] E) (x y : F) :
    ⟪V x, V y⟫_ℂ = ⟪y, x⟫_ℂ := by
  have hpol := inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (V x) (V y)
  have hpol' := inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) y x
  simp only [RCLike.I_to_complex] at hpol hpol'
  have h1 : ‖V x + V y‖ = ‖y + x‖ := by rw [← map_add, V.norm_map, add_comm]
  have h2 : ‖V x - V y‖ = ‖y - x‖ := by rw [← map_sub, V.norm_map, norm_sub_rev]
  have h3 : ‖V x - Complex.I • V y‖ = ‖y - Complex.I • x‖ := by
    rw [show V x - Complex.I • V y = V (x + Complex.I • y) by
        rw [map_add, map_smulₛₗ, Complex.conj_I, neg_smul, sub_eq_add_neg], V.norm_map,
      show x + Complex.I • y = Complex.I • (y - Complex.I • x) by
        rw [smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_comm],
      norm_smul, Complex.norm_I, one_mul]
  have h4 : ‖V x + Complex.I • V y‖ = ‖y + Complex.I • x‖ := by
    rw [show V x + Complex.I • V y = V (x - Complex.I • y) by
        rw [map_sub, map_smulₛₗ, Complex.conj_I, neg_smul, sub_neg_eq_add], V.norm_map,
      show x - Complex.I • y = (-Complex.I) • (y + Complex.I • x) by
        rw [smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul,
          add_comm, sub_eq_add_neg],
      norm_smul, norm_neg, Complex.norm_I, one_mul]
  rw [hpol, hpol', h1, h2, h3, h4]

private lemma numericalRadius_antilinearIsometryEquiv_conj_aux {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (V : F ≃ₗᵢ⋆[ℂ] E) (T : E →L[ℂ] E) :
    ((V.symm : E →L⋆[ℂ] F).comp (T.comp (V : F →L⋆[ℂ] E))).numericalRadius =
      T.numericalRadius := by
  have hrange :
      ((V.symm : E →L⋆[ℂ] F).comp (T.comp (V : F →L⋆[ℂ] E))).numericalRange =
        star '' T.numericalRange := by
    ext z
    simp only [mem_numericalRange_iff, comp_apply, LinearIsometryEquiv.coe_coe'', Set.mem_image]
    refine ⟨fun ⟨x, hx, hz⟩ ↦ ⟨⟪V x, T (V x)⟫_ℂ, ⟨V x, (V.norm_map x).trans hx, rfl⟩, ?_⟩,
        fun ⟨_, ⟨y, hy, rfl⟩, hz⟩ ↦ ⟨V.symm y, (V.symm.norm_map y).trans hy, ?_⟩⟩
    · rw [← hz]
      conv_rhs => rw [← V.symm_apply_apply x]
      rw [inner_antilinearIsometryEquiv_map_map V.symm, V.apply_symm_apply, RCLike.star_def,
        inner_conj_symm]
    · rw [← hz, V.apply_symm_apply, inner_antilinearIsometryEquiv_map_map V.symm,
        RCLike.star_def, inner_conj_symm]
  rw [numericalRadius_def, hrange, Set.image_image]
  simp only [norm_star, ← numericalRadius_def]

/-- Antiunitary conjugation invariance of numerical radius orthogonality over `ℂ`. -/
theorem isNumericalRadiusOrthogonal_antilinearIsometryEquiv_conj_iff {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (V : F ≃ₗᵢ⋆[ℂ] E) (A B : E →L[ℂ] E) :
    IsNumericalRadiusOrthogonal ℂ
        ((V.symm : E →L⋆[ℂ] F).comp (A.comp (V : F →L⋆[ℂ] E)))
        ((V.symm : E →L⋆[ℂ] F).comp (B.comp (V : F →L⋆[ℂ] E))) ↔
      IsNumericalRadiusOrthogonal ℂ A B := by
  refine ⟨fun h c ↦ ?_, fun h c ↦ ?_⟩
  · have hc := h (star c)
    have heq :
        (V.symm : E →L⋆[ℂ] F).comp (A.comp (V : F →L⋆[ℂ] E)) +
            star c • (V.symm : E →L⋆[ℂ] F).comp (B.comp (V : F →L⋆[ℂ] E)) =
          (V.symm : E →L⋆[ℂ] F).comp ((A + c • B).comp (V : F →L⋆[ℂ] E)) := by
      ext x; simp
    rwa [heq, numericalRadius_antilinearIsometryEquiv_conj_aux,
      numericalRadius_antilinearIsometryEquiv_conj_aux] at hc
  · have hc := h (star c)
    have heq :
        (V.symm : E →L⋆[ℂ] F).comp (A.comp (V : F →L⋆[ℂ] E)) +
            c • (V.symm : E →L⋆[ℂ] F).comp (B.comp (V : F →L⋆[ℂ] E)) =
          (V.symm : E →L⋆[ℂ] F).comp ((A + star c • B).comp (V : F →L⋆[ℂ] E)) := by
      ext x; simp
    rwa [heq, numericalRadius_antilinearIsometryEquiv_conj_aux,
      numericalRadius_antilinearIsometryEquiv_conj_aux]

end ComplexSelf

end ContinuousLinearMap

/-! ### Self-Adjoint Birkhoff–James Equivalence and Strong Comparison -/

namespace IsSelfAdjoint

open ContinuousLinearMap

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For self-adjoint operators `A, B : H →L[ℂ] H`, complex numerical radius orthogonality
is equivalent to real scalar numerical radius orthogonality. -/
theorem isNumericalRadiusOrthogonal_complex_iff_real {A B : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    IsNumericalRadiusOrthogonal ℂ A B ↔
      ∀ r : ℝ, A.numericalRadius ≤ (A + (r : ℂ) • B).numericalRadius := by
  refine ⟨fun h r ↦ h (r : ℂ), fun h c ↦ ?_⟩
  have hr := h c.re
  refine hr.trans ?_
  rw [numericalRadius_le_iff (A + c • B).numericalRadius_nonneg]
  intro x hx
  have hAx_im : (⟪x, A x⟫_ℂ).im = 0 :=
    (A.isSymmetric_iff_im_eq_zero_on_numericalRange).mp hA.isSymmetric _
      (A.inner_apply_self_mem_numericalRange hx)
  have hBx_im : (⟪x, B x⟫_ℂ).im = 0 :=
    (B.isSymmetric_iff_im_eq_zero_on_numericalRange).mp hB.isSymmetric _
      (B.inner_apply_self_mem_numericalRange hx)
  have hreal_sq : ‖⟪x, (A + (c.re : ℂ) • B) x⟫_ℂ‖ ^ 2 ≤ ‖⟪x, (A + c • B) x⟫_ℂ‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [add_apply, smul_apply, inner_add_right, inner_smul_right,
      Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, hAx_im, hBx_im, mul_zero, sub_zero, add_zero, zero_mul]
    nlinarith [sq_nonneg (c.im * (⟪x, B x⟫_ℂ).re)]
  exact (le_of_pow_le_pow_left₀ (by decide) (norm_nonneg _) hreal_sq).trans <| by
    simpa [hx] using (A + c • B).norm_inner_apply_self_le_numericalRadius x

/-- On a complete complex Hilbert space, numerical radius orthogonality on self-adjoint
operators coincides with Birkhoff--James orthogonality. -/
theorem isNumericalRadiusOrthogonal_iff_isBirkhoffOrthogonal {A B : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    IsNumericalRadiusOrthogonal ℂ A B ↔ NormedSpace.IsBirkhoffOrthogonal ℂ A B := by
  rw [NormedSpace.isBirkhoffOrthogonal_def]
  refine ⟨fun h c ↦ ?_, fun h ↦ (isNumericalRadiusOrthogonal_complex_iff_real hA hB).mpr fun r ↦ ?_⟩
  · calc ‖A‖ = A.numericalRadius := hA.numericalRadius_eq_opNorm.symm
      _ ≤ (A + c • B).numericalRadius := h c
      _ ≤ ‖A + c • B‖ := numericalRadius_le_opNorm _
  · have hBsa : IsSelfAdjoint (A + (r : ℂ) • B) := by
      rw [IsSelfAdjoint, star_add, star_smul, Complex.star_def, Complex.conj_ofReal, hA.star_eq,
        hB.star_eq]
    rw [hA.numericalRadius_eq_opNorm, hBsa.numericalRadius_eq_opNorm]
    exact h (r : ℂ)

end

end IsSelfAdjoint

/-! ### Strong Birkhoff--James Orthogonality and Normaloid Comparison -/

namespace ContinuousLinearMap

section StrongBirkhoff

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- For normaloid operators (`A.numericalRadius = ‖A‖`), strong numerical radius orthogonality
implies strong Birkhoff--James orthogonality (`CStarAlgebra.IsStrongBirkhoffOrthogonal`). -/
theorem IsStrongNumericalRadiusOrthogonal.isStrongBirkhoffOrthogonal_of_normaloid
    {A B : E →L[𝕜] E} (hnorm : A.numericalRadius = ‖A‖)
    (h : IsStrongNumericalRadiusOrthogonal A B) :
    CStarAlgebra.IsStrongBirkhoffOrthogonal A B := fun C ↦ by
  calc ‖A‖ = A.numericalRadius := hnorm.symm
    _ ≤ (A + B * C).numericalRadius := h C
    _ ≤ ‖A + B * C‖ := numericalRadius_le_opNorm _

end StrongBirkhoff

section OrthonormalWitness

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Every inner product space with `2 ≤ Module.rank 𝕜 H` admits an orthonormal pair `{x, y}`. -/
theorem exists_orthonormal_pair_of_two_le_rank (hdim : (2 : Cardinal) ≤ Module.rank 𝕜 H) :
    ∃ x y : H, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x, y⟫_𝕜 = 0 := by
  have hnt : Nontrivial H := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have hr0 : Module.rank 𝕜 H = 0 := rank_subsingleton' 𝕜 H
    have h20 : (2 : Cardinal) ≤ 0 := hr0 ▸ hdim
    exact absurd h20 (by norm_num)
  obtain ⟨u, hu⟩ := exists_ne (0 : H)
  let x : H := ((‖u‖ : 𝕜)⁻¹) • u
  have hx : ‖x‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  have hnot_top : ∃ v : H, v ∉ 𝕜 ∙ x := by
    by_contra hsub
    push Not at hsub
    have hspan : Submodule.span 𝕜 ({x} : Set H) = ⊤ :=
      eq_top_iff.mpr fun y _ ↦ hsub y
    have hle : Module.rank 𝕜 H ≤ 1 := by
      rw [← rank_top 𝕜 H, ← hspan]
      simpa using rank_span_le ({x} : Set H)
    exact absurd (hdim.trans hle) (by norm_num)
  obtain ⟨v, hv⟩ := hnot_top
  let w : H := v - ⟪x, v⟫_𝕜 • x
  have hw_ne : w ≠ 0 := fun hw0 ↦ hv <| by
    have hv_eq : v = ⟪x, v⟫_𝕜 • x := sub_eq_zero.mp hw0
    rw [hv_eq]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)
  have hxw : ⟪x, w⟫_𝕜 = 0 := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one,
      one_pow, mul_one, sub_self]
  let y : H := ((‖w‖ : 𝕜)⁻¹) • w
  refine ⟨x, y, hx, ?_, ?_⟩
  · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
  · rw [inner_smul_right, hxw, mul_zero]

end OrthonormalWitness

section StrongSeparation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For an orthonormal pair `{x, y}` in a complex Hilbert space, `A = x ⊗ y^* + y ⊗ x^*` and
`B = x ⊗ x^*` are self-adjoint operators satisfying `A ⊥_B^s B` and `¬ A ⊥_w^s B`. -/
theorem exists_isStrongBirkhoffOrthogonal_not_isStrongNumericalRadiusOrthogonal_of_orthonormal
    {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x, y⟫_ℂ = 0) :
    ∃ A B : H →L[ℂ] H,
      IsSelfAdjoint A ∧ IsSelfAdjoint B ∧
      CStarAlgebra.IsStrongBirkhoffOrthogonal A B ∧ ¬ IsStrongNumericalRadiusOrthogonal A B := by
  let A : H →L[ℂ] H := InnerProductSpace.rankOne ℂ x y + InnerProductSpace.rankOne ℂ y x
  let B : H →L[ℂ] H := InnerProductSpace.rankOne ℂ x x
  have hyx : ⟪y, x⟫_ℂ = 0 := by rw [← inner_conj_symm, hxy, map_zero]
  have hxx : ⟪x, x⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow]
  have hyy : ⟪y, y⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hy, RCLike.ofReal_one, one_pow]
  have hA_sa : IsSelfAdjoint A := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    simp [A, InnerProductSpace.adjoint_rankOne, add_comm]
  have hB_sa : IsSelfAdjoint B := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    simp [B]
  have hAx : A x = y := by
    simp [A, InnerProductSpace.rankOne_apply, hx, hyx]
  have hnormA : ‖A‖ = 1 := by
    refine le_antisymm (opNorm_le_bound _ zero_le_one fun z ↦ ?_) ?_
    · let r : H := z - ⟪x, z⟫_ℂ • x - ⟪y, z⟫_ℂ • y
      have hxr : ⟪x, r⟫_ℂ = 0 := by
        simp [r, inner_sub_right, inner_smul_right, hx, hxy]
      have hyr : ⟪y, r⟫_ℂ = 0 := by
        simp [r, inner_sub_right, inner_smul_right, hy, hyx]
      have hz_decomp : z = (⟪x, z⟫_ℂ • x + ⟪y, z⟫_ℂ • y) + r := by simp [r, add_assoc]
      have horth_r : ⟪⟪x, z⟫_ℂ • x + ⟪y, z⟫_ℂ • y, r⟫_ℂ = 0 := by
        simp [inner_add_left, inner_smul_left, hxr, hyr]
      have hxy_orth : ⟪⟪x, z⟫_ℂ • x, ⟪y, z⟫_ℂ • y⟫_ℂ = 0 := by
        simp [inner_smul_left, inner_smul_right, hxy]
      have hz_sq : ‖z‖ ^ 2 = ‖⟪x, z⟫_ℂ‖ ^ 2 + ‖⟪y, z⟫_ℂ‖ ^ 2 + ‖r‖ ^ 2 := by
        conv_lhs => rw [hz_decomp]
        simp only [sq]
        rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_r,
          norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hxy_orth,
          norm_smul, norm_smul, hx, hy, mul_one, mul_one]
      have hAz_orth : ⟪⟪y, z⟫_ℂ • x, ⟪x, z⟫_ℂ • y⟫_ℂ = 0 := by
        simp [inner_smul_left, inner_smul_right, hxy]
      have hAz_sq : ‖A z‖ ^ 2 = ‖⟪y, z⟫_ℂ‖ ^ 2 + ‖⟪x, z⟫_ℂ‖ ^ 2 := by
        simp only [A, add_apply, InnerProductSpace.rankOne_apply, sq]
        rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hAz_orth,
          norm_smul, norm_smul, hx, hy, mul_one, mul_one]
      have hsq : ‖A z‖ ^ 2 ≤ (1 * ‖z‖) ^ 2 := by
        rw [one_mul, hz_sq, hAz_sq]
        linarith [sq_nonneg ‖r‖]
      exact le_of_pow_le_pow_left₀ (by decide) (by positivity) hsq
    · calc (1 : ℝ) = ‖y‖ := hy.symm
        _ = ‖A x‖ := by rw [hAx]
        _ ≤ ‖A‖ * ‖x‖ := A.le_opNorm x
        _ = ‖A‖ := by rw [hx, mul_one]
  have hwA : A.numericalRadius = 1 := by
    refine le_antisymm (A.numericalRadius_le_opNorm.trans hnormA.le) ?_
    let u : H := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (x + y)
    have hu_sq : ‖u‖ ^ 2 = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
        inv_pow, Real.sq_sqrt zero_le_two, sq,
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x y hxy, hx, hy]
      norm_num
    have hu : ‖u‖ = 1 := by nlinarith [norm_nonneg u]
    have hAu_inner : ⟪u, A u⟫_ℂ = 1 := by
      have hAu : A (x + y) = y + x := by
        simp only [A, add_apply, InnerProductSpace.rankOne_apply, inner_add_right, hxx, hyy,
          hxy, hyx, zero_add, one_smul, add_comm]
      have hsum : ⟪x + y, A (x + y)⟫_ℂ = (2 : ℂ) := by
        rw [hAu]
        simp only [inner_add_left, inner_add_right, hxx, hyy, hxy, hyx]
        norm_num
      rw [show u = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (x + y) from rfl, map_smul, inner_smul_left,
        inner_smul_right, hsum, map_inv₀, Complex.conj_ofReal, ← mul_assoc, ← mul_inv_rev,
        ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]
      norm_num
    have hle := A.norm_inner_apply_self_le_numericalRadius u
    rwa [hu, one_pow, mul_one, hAu_inner, norm_one] at hle
  refine ⟨A, B, hA_sa, hB_sa, fun C ↦ ?_, fun h ↦ ?_⟩
  · have hAy : A y = x := by
      simp [A, InnerProductSpace.rankOne_apply, hy, hxy]
    have hBy : B y = 0 := by
      simp [B, InnerProductSpace.rankOne_apply, hxy]
    have hadj_y : (A + B * C).adjoint y = x := by
      rw [map_add, add_apply, hA_sa.adjoint_eq, hAy, mul_def, adjoint_comp, comp_apply,
        hB_sa.adjoint_eq, hBy, map_zero, add_zero]
    calc ‖A‖ = 1 := hnormA
      _ = ‖x‖ := hx.symm
      _ = ‖(A + B * C).adjoint y‖ := by rw [hadj_y]
      _ ≤ ‖(A + B * C).adjoint‖ * ‖y‖ := (A + B * C).adjoint.le_opNorm y
      _ = ‖A + B * C‖ := by rw [ContinuousLinearMap.adjoint.norm_map, hy, mul_one]
  · have hcomp1 : B * A = InnerProductSpace.rankOne ℂ x y := by
      ext z
      simp [B, A, mul_def, InnerProductSpace.rankOne_apply, hx, hxy]
    have hrem : A + B * (-A) = InnerProductSpace.rankOne ℂ y x := by
      rw [mul_neg, hcomp1, ← sub_eq_add_neg, add_sub_cancel_left]
    have hle := h (-A)
    rw [hrem, numericalRadius_rankOne, hwA, hy, hx, hxy, norm_zero, add_zero, mul_one] at hle
    norm_num at hle

/-- In any complex Hilbert space of dimension at least `2`, there exist self-adjoint operators
`A, B : H →L[ℂ] H` satisfying `CStarAlgebra.IsStrongBirkhoffOrthogonal A B` and
`¬ IsStrongNumericalRadiusOrthogonal A B`. -/
theorem exists_isStrongBirkhoffOrthogonal_not_isStrongNumericalRadiusOrthogonal
    (hdim : (2 : Cardinal) ≤ Module.rank ℂ H) :
    ∃ A B : H →L[ℂ] H,
      IsSelfAdjoint A ∧ IsSelfAdjoint B ∧
      CStarAlgebra.IsStrongBirkhoffOrthogonal A B ∧ ¬ IsStrongNumericalRadiusOrthogonal A B := by
  obtain ⟨x, y, hx, hy, hxy⟩ := exists_orthonormal_pair_of_two_le_rank hdim
  exact exists_isStrongBirkhoffOrthogonal_not_isStrongNumericalRadiusOrthogonal_of_orthonormal
    hx hy hxy

end StrongSeparation

end ContinuousLinearMap

/-! ### Matrix Orthogonality, Rank-One Outer Products, and Operator Bridges -/

namespace Matrix

open scoped Matrix.Norms.L2Operator

section MatrixRankOne

variable {𝕜 n : Type*} [RCLike 𝕜]

variable (𝕜) in
/-- The rank-one outer product matrix `x ⊗ y^*` on `EuclideanSpace 𝕜 n`, equal to
`Matrix.vecMulVec x.ofLp (star y.ofLp)`. -/
def rankOne (x y : EuclideanSpace 𝕜 n) : Matrix n n 𝕜 :=
  Matrix.vecMulVec x.ofLp (star y.ofLp)

/-- Definitional expansion of `Matrix.rankOne`. -/
theorem rankOne_def (x y : EuclideanSpace 𝕜 n) :
    rankOne 𝕜 x y = Matrix.vecMulVec x.ofLp (star y.ofLp) := by
  rfl

@[simp]
theorem conjTranspose_rankOne (x y : EuclideanSpace 𝕜 n) :
    (rankOne 𝕜 x y)ᴴ = rankOne 𝕜 y x := by
  ext i j
  simp [rankOne_def, Matrix.vecMulVec_apply, mul_comm]

@[simp]
theorem rankOne_eq_zero_iff (x y : EuclideanSpace 𝕜 n) :
    rankOne 𝕜 x y = 0 ↔ x = 0 ∨ y = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_cases hx : x = 0
    · exact Or.inl hx
    · refine Or.inr ?_
      have hne : ∃ i : n, x.ofLp i ≠ 0 := by
        by_contra h0
        push Not at h0
        exact hx (WithLp.ofLp_injective 2 (funext h0))
      obtain ⟨i, hi⟩ := hne
      apply WithLp.ofLp_injective 2
      ext j
      have hij := congrArg (fun M : Matrix n n 𝕜 ↦ M i j) h
      simp only [rankOne_def, Matrix.vecMulVec_apply, Matrix.zero_apply, mul_eq_zero] at hij
      exact star_eq_zero.mp (hij.resolve_left hi)
  · rcases h with rfl | rfl <;> ext i j <;> simp [rankOne_def, Matrix.vecMulVec_apply]

/-- A symmetric rank-one matrix `x ⊗ x^*` is Hermitian. -/
theorem isHermitian_rankOne_self (x : EuclideanSpace 𝕜 n) : (rankOne 𝕜 x x).IsHermitian :=
  conjTranspose_rankOne x x

end MatrixRankOne

section MatrixRankOneMul

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

@[simp]
theorem rankOne_mul_rankOne (x y u v : EuclideanSpace 𝕜 n) :
    rankOne 𝕜 x y * rankOne 𝕜 u v = ⟪y, u⟫_𝕜 • rankOne 𝕜 x v := by
  ext i k
  simp only [rankOne_def, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, Finset.sum_mul, Pi.star_apply, RCLike.star_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end MatrixRankOneMul

section MatrixOrth

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Matrix numerical radius orthogonality `A ⊥_w B` on `Matrix n n 𝕜`. -/
def IsNumericalRadiusOrthogonal (A B : Matrix n n 𝕜) : Prop :=
  ∀ c : 𝕜, A.numericalRadius ≤ (A + c • B).numericalRadius

/-- Definitional expansion of `Matrix.IsNumericalRadiusOrthogonal`. -/
theorem isNumericalRadiusOrthogonal_def {A B : Matrix n n 𝕜} :
    IsNumericalRadiusOrthogonal A B ↔ ∀ c : 𝕜, A.numericalRadius ≤ (A + c • B).numericalRadius :=
  Iff.rfl

/-- Matrix strong numerical radius orthogonality `A ⊥_w^s B` on `Matrix n n 𝕜`. -/
def IsStrongNumericalRadiusOrthogonal (A B : Matrix n n 𝕜) : Prop :=
  ∀ C : Matrix n n 𝕜, A.numericalRadius ≤ (A + B * C).numericalRadius

/-- Definitional expansion of `Matrix.IsStrongNumericalRadiusOrthogonal`. -/
theorem isStrongNumericalRadiusOrthogonal_def {A B : Matrix n n 𝕜} :
    IsStrongNumericalRadiusOrthogonal A B ↔
      ∀ C : Matrix n n 𝕜, A.numericalRadius ≤ (A + B * C).numericalRadius :=
  Iff.rfl

/-- `Matrix.toEuclideanCLM` preserves the numerical radius of a matrix. -/
theorem numericalRadius_toEuclideanCLM (A : Matrix n n 𝕜) :
    (toEuclideanCLM (𝕜 := 𝕜) A).numericalRadius = A.numericalRadius := by
  have hrange : (toEuclideanCLM (𝕜 := 𝕜) A).numericalRange = A.numericalRange := by
    ext z
    simp [ContinuousLinearMap.mem_numericalRange_iff, mem_numericalRange_iff, toEuclideanCLM_apply]
  rw [ContinuousLinearMap.numericalRadius_def, numericalRadius_def, hrange]

/-- Equivalence between matrix numerical radius orthogonality and operator numerical radius
orthogonality under `Matrix.toEuclideanCLM`. -/
@[simp]
theorem isNumericalRadiusOrthogonal_toEuclideanCLM_iff (A B : Matrix n n 𝕜) :
    ContinuousLinearMap.IsNumericalRadiusOrthogonal 𝕜
        (toEuclideanCLM (𝕜 := 𝕜) A) (toEuclideanCLM (𝕜 := 𝕜) B) ↔
      IsNumericalRadiusOrthogonal A B := by
  simp only [ContinuousLinearMap.isNumericalRadiusOrthogonal_def,
    isNumericalRadiusOrthogonal_def]
  refine forall_congr' fun c ↦ ?_
  rw [← map_smul, ← map_add, numericalRadius_toEuclideanCLM, numericalRadius_toEuclideanCLM]

/-- Equivalence between matrix strong numerical radius orthogonality and operator strong
numerical radius orthogonality under `Matrix.toEuclideanCLM`. -/
@[simp]
theorem isStrongNumericalRadiusOrthogonal_toEuclideanCLM_iff (A B : Matrix n n 𝕜) :
    ContinuousLinearMap.IsStrongNumericalRadiusOrthogonal
        (toEuclideanCLM (𝕜 := 𝕜) A) (toEuclideanCLM (𝕜 := 𝕜) B) ↔
      IsStrongNumericalRadiusOrthogonal A B := by
  refine ⟨fun h C ↦ ?_, fun h C ↦ ?_⟩
  · have hC := h (toEuclideanCLM (𝕜 := 𝕜) C)
    rwa [← map_mul, ← map_add, numericalRadius_toEuclideanCLM, numericalRadius_toEuclideanCLM] at hC
  · let C' : Matrix n n 𝕜 := (toEuclideanCLM (𝕜 := 𝕜)).symm C
    have hC := h C'
    have hCE : C = toEuclideanCLM (𝕜 := 𝕜) C' := ((toEuclideanCLM (𝕜 := 𝕜)).apply_symm_apply C).symm
    rwa [hCE, ← map_mul, ← map_add, numericalRadius_toEuclideanCLM, numericalRadius_toEuclideanCLM]

@[simp, grind .]
theorem isNumericalRadiusOrthogonal_zero_left (B : Matrix n n 𝕜) :
    IsNumericalRadiusOrthogonal (0 : Matrix n n 𝕜) B := by
  rw [← isNumericalRadiusOrthogonal_toEuclideanCLM_iff, map_zero]
  exact ContinuousLinearMap.isNumericalRadiusOrthogonal_zero_left _

@[simp, grind .]
theorem isNumericalRadiusOrthogonal_zero_right (A : Matrix n n 𝕜) :
    IsNumericalRadiusOrthogonal A (0 : Matrix n n 𝕜) := by
  rw [← isNumericalRadiusOrthogonal_toEuclideanCLM_iff, map_zero]
  exact ContinuousLinearMap.isNumericalRadiusOrthogonal_zero_right _

@[simp, grind .]
theorem isStrongNumericalRadiusOrthogonal_zero_left (B : Matrix n n 𝕜) :
    IsStrongNumericalRadiusOrthogonal (0 : Matrix n n 𝕜) B := by
  rw [← isStrongNumericalRadiusOrthogonal_toEuclideanCLM_iff, map_zero]
  exact ContinuousLinearMap.isStrongNumericalRadiusOrthogonal_zero_left _

@[simp, grind .]
theorem isStrongNumericalRadiusOrthogonal_zero_right (A : Matrix n n 𝕜) :
    IsStrongNumericalRadiusOrthogonal A (0 : Matrix n n 𝕜) := by
  rw [← isStrongNumericalRadiusOrthogonal_toEuclideanCLM_iff, map_zero]
  exact ContinuousLinearMap.isStrongNumericalRadiusOrthogonal_zero_right _

@[simp]
theorem isNumericalRadiusOrthogonal_smul_left_iff {A B : Matrix n n 𝕜} {a : 𝕜} (ha : a ≠ 0) :
    IsNumericalRadiusOrthogonal (a • A) B ↔ IsNumericalRadiusOrthogonal A B := by
  rw [← isNumericalRadiusOrthogonal_toEuclideanCLM_iff,
    ← isNumericalRadiusOrthogonal_toEuclideanCLM_iff, map_smul,
    ContinuousLinearMap.isNumericalRadiusOrthogonal_smul_left_iff ha]

@[simp]
theorem isNumericalRadiusOrthogonal_smul_right_iff {A B : Matrix n n 𝕜} {b : 𝕜} (hb : b ≠ 0) :
    IsNumericalRadiusOrthogonal A (b • B) ↔ IsNumericalRadiusOrthogonal A B := by
  rw [← isNumericalRadiusOrthogonal_toEuclideanCLM_iff,
    ← isNumericalRadiusOrthogonal_toEuclideanCLM_iff, map_smul,
    ContinuousLinearMap.isNumericalRadiusOrthogonal_smul_right_iff hb]

@[simp]
theorem isStrongNumericalRadiusOrthogonal_smul_left_iff {A B : Matrix n n 𝕜} {a : 𝕜}
    (ha : a ≠ 0) :
    IsStrongNumericalRadiusOrthogonal (a • A) B ↔ IsStrongNumericalRadiusOrthogonal A B := by
  rw [← isStrongNumericalRadiusOrthogonal_toEuclideanCLM_iff,
    ← isStrongNumericalRadiusOrthogonal_toEuclideanCLM_iff, map_smul,
    ContinuousLinearMap.isStrongNumericalRadiusOrthogonal_smul_left_iff ha]

@[simp]
theorem isStrongNumericalRadiusOrthogonal_smul_right_iff {A B : Matrix n n 𝕜} {b : 𝕜}
    (hb : b ≠ 0) :
    IsStrongNumericalRadiusOrthogonal A (b • B) ↔ IsStrongNumericalRadiusOrthogonal A B := by
  rw [← isStrongNumericalRadiusOrthogonal_toEuclideanCLM_iff,
    ← isStrongNumericalRadiusOrthogonal_toEuclideanCLM_iff, map_smul,
    ContinuousLinearMap.isStrongNumericalRadiusOrthogonal_smul_right_iff hb]

@[simp]
theorem isNumericalRadiusOrthogonal_conjTranspose_iff (A B : Matrix n n 𝕜) :
    IsNumericalRadiusOrthogonal Aᴴ Bᴴ ↔ IsNumericalRadiusOrthogonal A B := by
  rw [← isNumericalRadiusOrthogonal_toEuclideanCLM_iff,
    ← isNumericalRadiusOrthogonal_toEuclideanCLM_iff,
    ← adjoint_toEuclideanCLM, ← adjoint_toEuclideanCLM,
    ContinuousLinearMap.isNumericalRadiusOrthogonal_adjoint_iff]

@[simp]
theorem toEuclideanCLM_rankOne (x y : EuclideanSpace 𝕜 n) :
    toEuclideanCLM (𝕜 := 𝕜) (rankOne 𝕜 x y) = InnerProductSpace.rankOne 𝕜 x y := by
  rw [rankOne_def, ← InnerProductSpace.symm_toEuclideanLin_rankOne]
  ext v i
  simp [toEuclideanCLM_apply]

end MatrixOrth

end Matrix
