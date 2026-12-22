module

public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FixedPoints

/-!
# Projective Cross-Ratios, Anharmonic Symmetries, and Harmonic Conjugates

Using the planar `2 × 2` determinant form `Projectivization.detFinTwo`, this module constructs the
projective cross-ratio on `ℙ K (Fin 2 → K)` and `OnePoint K`, proves scale independence, the affine
rational formula, `(∞, 0, 1)` normalization, and Möbius invariance under `GL (Fin 2) K`,
`PGL(2, K)`, and `PSL(2, K)`, establishes `OnePoint.projCrossRatioEquiv`, sharp `PGL(2, K)`
3-transitivity, quadruple orbit classification, Klein four-group and `S₃` anharmonic laws, and
harmonic conjugacy.

## Main declarations

* `Projectivization.detFinTwo`, `Projectivization.detFinTwo_mulVec`,
  `Projectivization.mk_eq_mk_iff_detFinTwo_eq_zero`: planar `2 × 2` determinant and collinearity.
* `Projectivization.crossRatio`, `OnePoint.projCrossRatio`, `Projectivization.crossRatio_mk`,
  `OnePoint.projCrossRatio_coe`, `OnePoint.crossRatio_infty_zero_one`: projective cross-ratios,
  affine
  rational formula, and `(∞, 0, 1)` normalization.
* `Projectivization.crossRatio_gl_smul`, `Projectivization.crossRatio_pgl_smul`,
  `Projectivization.crossRatio_psl_smul`, `OnePoint.projCrossRatio_gl_smul`,
  `OnePoint.crossRatio_pgl_smul`, `OnePoint.projCrossRatio_psl_smul`: Möbius invariance.
* `OnePoint.crossRatio_self_first`, `OnePoint.crossRatio_self_second`,
  `OnePoint.crossRatio_self_third`, `OnePoint.projCrossRatioEquiv`: collision values and fourth-slot
  equivalence `OnePoint K ≃ OnePoint K`.
* `OnePoint.existsUnique_pgl_smul_three`, `OnePoint.exists_pgl_smul_four_iff_crossRatio_eq`,
  `OnePoint.existsUnique_pgl_smul_four_of_crossRatio_eq`: sharp `PGL(2, K)` 3-transitivity and
  quadruple orbit classification.
* `OnePoint.crossRatio_swap_12_34`, `OnePoint.crossRatio_swap_13_24`,
  `OnePoint.crossRatio_swap_14_23`, `OnePoint.crossRatio_perm_1243`,
  `OnePoint.crossRatio_perm_1324`, `OnePoint.crossRatio_perm_1342`,
  `OnePoint.crossRatio_perm_1423`, `OnePoint.crossRatio_perm_1432`: Klein four-group and `S₃`
  anharmonic transformations.
* `Projectivization.IsHarmonicQuadruple`, `OnePoint.IsHarmonicQuadruple`,
  `OnePoint.existsUnique_isHarmonicQuadruple`, `OnePoint.isHarmonicQuadruple_infty_zero_coe_iff`,
  `OnePoint.isHarmonicQuadruple_coe_infty_iff_midpoint`: harmonic quadruples and conjugates.

## References

* Zoltán Szilasi, *Hagge configurations and a projective generalization of inversion*,
  arXiv:2311.15645 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped LinearAlgebra.Projectivization MatrixGroups OnePoint

/-! ### 1. Planar determinant form and projective cross-ratio -/

namespace Projectivization

section Ring
variable {R : Type*} [Ring R]

/-- The planar `2 × 2` determinant form `det(u, v) = u 0 * v 1 - u 1 * v 0` on `Fin 2 → R`. -/
def detFinTwo (u v : Fin 2 → R) : R := u 0 * v 1 - u 1 * v 0

/-- Explicit defining formula for `Projectivization.detFinTwo`. -/
theorem detFinTwo_def (u v : Fin 2 → R) : detFinTwo u v = u 0 * v 1 - u 1 * v 0 := by rfl

/-- `Projectivization.detFinTwo` vanishes when its first argument is zero. -/
@[simp, grind =] theorem detFinTwo_zero_left (v : Fin 2 → R) : detFinTwo 0 v = 0 := by
  simp [detFinTwo_def]

/-- `Projectivization.detFinTwo` vanishes when its second argument is zero. -/
@[simp, grind =] theorem detFinTwo_zero_right (u : Fin 2 → R) : detFinTwo u 0 = 0 := by
  simp [detFinTwo_def]

end Ring

section CommRing
variable {R : Type*} [CommRing R]

/-- `Projectivization.detFinTwo` is alternating: `detFinTwo u u = 0`. -/
@[simp, grind =] theorem detFinTwo_self (u : Fin 2 → R) : detFinTwo u u = 0 := by
  rw [detFinTwo_def]; ring

/-- Swapping the two vector arguments negates `Projectivization.detFinTwo`. -/
theorem detFinTwo_swap (u v : Fin 2 → R) : detFinTwo v u = -detFinTwo u v := by
  rw [detFinTwo_def, detFinTwo_def]; ring

/-- `Projectivization.detFinTwo` is homogeneous of degree `1` in its first argument. -/
@[simp, grind =] theorem detFinTwo_smul_left (c : R) (u v : Fin 2 → R) :
    detFinTwo (c • u) v = c * detFinTwo u v := by
  simp only [detFinTwo_def, Pi.smul_apply, smul_eq_mul]; ring

/-- `Projectivization.detFinTwo` is homogeneous of degree `1` in its second argument. -/
@[simp, grind =] theorem detFinTwo_smul_right (c : R) (u v : Fin 2 → R) :
    detFinTwo u (c • v) = c * detFinTwo u v := by
  simp only [detFinTwo_def, Pi.smul_apply, smul_eq_mul]; ring

/-- Multiplying both vector arguments by a `2 × 2` matrix scales `Projectivization.detFinTwo` by
the matrix determinant. -/
theorem detFinTwo_mulVec (A : Matrix (Fin 2) (Fin 2) R) (u v : Fin 2 → R) :
    detFinTwo (A.mulVec u) (A.mulVec v) = A.det * detFinTwo u v := by
  simp only [detFinTwo_def, Matrix.mulVec_fin_two, Matrix.det_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]; ring

end CommRing

section Field
variable {K : Type*} [Field K]

/-- Two nonzero vectors in `Fin 2 → K` define the same point of `ℙ K (Fin 2 → K)` if and only if
their planar determinant `Projectivization.detFinTwo` vanishes. -/
theorem mk_eq_mk_iff_detFinTwo_eq_zero {u v : Fin 2 → K} (hu : u ≠ 0) (hv : v ≠ 0) :
    mk K u hu = mk K v hv ↔ detFinTwo u v = 0 := by
  rw [mk_eq_mk_iff' K u v hu hv]
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun hdet ↦ ?_⟩
  · rw [← ha, detFinTwo_smul_left, detFinTwo_self, mul_zero]
  · by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := fun h1 ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
      have hu0 : u 0 = 0 :=
        (mul_eq_zero.mp (by simpa [detFinTwo_def, hv0] using hdet)).resolve_right hv1
      refine ⟨u 1 / v 1, funext fun i ↦ ?_⟩
      fin_cases i <;> simp [hu0, hv0, div_mul_cancel₀ _ hv1]
    · refine ⟨u 0 / v 0, funext fun i ↦ ?_⟩
      fin_cases i
      · simp [div_mul_cancel₀ _ hv0]
      · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
        rw [div_mul_eq_mul_div, div_eq_iff hv0]
        rw [detFinTwo_def] at hdet; linear_combination hdet

/-- Two nonzero vectors in `Fin 2 → K` define distinct points of `ℙ K (Fin 2 → K)` if and only if
their planar determinant `Projectivization.detFinTwo` is nonzero. -/
theorem mk_ne_mk_iff_detFinTwo_ne_zero {u v : Fin 2 → K} (hu : u ≠ 0) (hv : v ≠ 0) :
    mk K u hu ≠ mk K v hv ↔ detFinTwo u v ≠ 0 :=
  (mk_eq_mk_iff_detFinTwo_eq_zero hu hv).not

private noncomputable def ratioToOnePoint (num den : K) : OnePoint K := by
  classical exact if den = 0 then ∞ else ((num / den : K) : OnePoint K)

private lemma ratioToOnePoint_mul_left {c : K} (hc : c ≠ 0) (num den : K) :
    ratioToOnePoint (c * num) (c * den) = ratioToOnePoint num den := by
  classical
  simp only [ratioToOnePoint, mul_eq_zero, hc, false_or]
  split_ifs with hden
  · rfl
  · rw [mul_div_mul_left num den hc]

/-- The projective cross-ratio `[p₁, p₂; p₃, p₄] ∈ OnePoint K` of four points in
`ℙ K (Fin 2 → K)`, equal to `(det(v₁, v₃) * det(v₂, v₄)) / (det(v₁, v₄) * det(v₂, v₃))` when the
denominator is nonzero and `∞` when the denominator vanishes. -/
noncomputable def crossRatio (p₁ p₂ p₃ p₄ : ℙ K (Fin 2 → K)) : OnePoint K := by
  classical
  exact if detFinTwo p₁.rep p₄.rep * detFinTwo p₂.rep p₃.rep = 0 then ∞
    else (((detFinTwo p₁.rep p₃.rep * detFinTwo p₂.rep p₄.rep) /
      (detFinTwo p₁.rep p₄.rep * detFinTwo p₂.rep p₃.rep) : K) : OnePoint K)

private lemma crossRatio_eq_ratioToOnePoint_mk {v₁ v₂ v₃ v₄ : Fin 2 → K}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hv₃ : v₃ ≠ 0) (hv₄ : v₄ ≠ 0) :
    crossRatio (mk K v₁ hv₁) (mk K v₂ hv₂) (mk K v₃ hv₃) (mk K v₄ hv₄) =
      ratioToOnePoint (detFinTwo v₁ v₃ * detFinTwo v₂ v₄)
        (detFinTwo v₁ v₄ * detFinTwo v₂ v₃) := by
  classical
  obtain ⟨a₁, ha₁⟩ := exists_smul_eq_mk_rep K v₁ hv₁
  obtain ⟨a₂, ha₂⟩ := exists_smul_eq_mk_rep K v₂ hv₂
  obtain ⟨a₃, ha₃⟩ := exists_smul_eq_mk_rep K v₃ hv₃
  obtain ⟨a₄, ha₄⟩ := exists_smul_eq_mk_rep K v₄ hv₄
  have hc : (a₁ : K) * (a₂ : K) * (a₃ : K) * (a₄ : K) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero a₁.ne_zero a₂.ne_zero) a₃.ne_zero) a₄.ne_zero
  have hnum : detFinTwo (mk K v₁ hv₁).rep (mk K v₃ hv₃).rep *
      detFinTwo (mk K v₂ hv₂).rep (mk K v₄ hv₄).rep =
      ((a₁ : K) * (a₂ : K) * (a₃ : K) * (a₄ : K)) * (detFinTwo v₁ v₃ * detFinTwo v₂ v₄) := by
    rw [← ha₁, ← ha₂, ← ha₃, ← ha₄]
    simp only [Units.smul_def, detFinTwo_smul_left, detFinTwo_smul_right]; ring
  have hden : detFinTwo (mk K v₁ hv₁).rep (mk K v₄ hv₄).rep *
      detFinTwo (mk K v₂ hv₂).rep (mk K v₃ hv₃).rep =
      ((a₁ : K) * (a₂ : K) * (a₃ : K) * (a₄ : K)) * (detFinTwo v₁ v₄ * detFinTwo v₂ v₃) := by
    rw [← ha₁, ← ha₂, ← ha₃, ← ha₄]
    simp only [Units.smul_def, detFinTwo_smul_left, detFinTwo_smul_right]; ring
  change ratioToOnePoint _ _ = _
  rw [hnum, hden, ratioToOnePoint_mul_left hc]

/-- `Projectivization.crossRatio` on `[v₁], [v₂], [v₃], [v₄]` equals `∞` if and only if the
denominator product `detFinTwo v₁ v₄ * detFinTwo v₂ v₃` vanishes. -/
theorem crossRatio_mk_eq_infty_iff {v₁ v₂ v₃ v₄ : Fin 2 → K}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hv₃ : v₃ ≠ 0) (hv₄ : v₄ ≠ 0) :
    crossRatio (mk K v₁ hv₁) (mk K v₂ hv₂) (mk K v₃ hv₃) (mk K v₄ hv₄) = ∞ ↔
      detFinTwo v₁ v₄ * detFinTwo v₂ v₃ = 0 := by
  classical
  rw [crossRatio_eq_ratioToOnePoint_mk, ratioToOnePoint]
  split_ifs with h <;> simp [h]

/-- When `detFinTwo v₁ v₄ * detFinTwo v₂ v₃ ≠ 0`, `Projectivization.crossRatio` takes the finite
ratio `(detFinTwo v₁ v₃ * detFinTwo v₂ v₄) / (detFinTwo v₁ v₄ * detFinTwo v₂ v₃)` in `K`. -/
theorem crossRatio_mk_eq_coe_of_ne_zero {v₁ v₂ v₃ v₄ : Fin 2 → K}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hv₃ : v₃ ≠ 0) (hv₄ : v₄ ≠ 0)
    (h : detFinTwo v₁ v₄ * detFinTwo v₂ v₃ ≠ 0) :
    crossRatio (mk K v₁ hv₁) (mk K v₂ hv₂) (mk K v₃ hv₃) (mk K v₄ hv₄) =
      (((detFinTwo v₁ v₃ * detFinTwo v₂ v₄) /
        (detFinTwo v₁ v₄ * detFinTwo v₂ v₃) : K) : OnePoint K) := by
  classical
  rw [crossRatio_eq_ratioToOnePoint_mk, ratioToOnePoint, ite_eq_right h]

/-- Four points `p₁, p₂, p₃, p₄` in `ℙ K (Fin 2 → K)` form a **harmonic quadruple** if `p₁, p₂, p₃`
are pairwise distinct and `Projectivization.crossRatio p₁ p₂ p₃ p₄ = (-1 : K)`. -/
def IsHarmonicQuadruple (p₁ p₂ p₃ p₄ : ℙ K (Fin 2 → K)) : Prop :=
  p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ crossRatio p₁ p₂ p₃ p₄ = ((-1 : K) : OnePoint K)

/-- Explicit defining formula for `Projectivization.IsHarmonicQuadruple`. -/
theorem isHarmonicQuadruple_def (p₁ p₂ p₃ p₄ : ℙ K (Fin 2 → K)) :
    IsHarmonicQuadruple p₁ p₂ p₃ p₄ =
      (p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ crossRatio p₁ p₂ p₃ p₄ = ((-1 : K) : OnePoint K)) := by rfl

/-- Characterization of `Projectivization.IsHarmonicQuadruple` by pairwise distinctness of the
first three points and cross-ratio `-1`. -/
@[grind =]
theorem isHarmonicQuadruple_iff {p₁ p₂ p₃ p₄ : ℙ K (Fin 2 → K)} :
    IsHarmonicQuadruple p₁ p₂ p₃ p₄ ↔
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ crossRatio p₁ p₂ p₃ p₄ = ((-1 : K) : OnePoint K) := by rfl

/-- `GL (Fin 2) K`-invariance of `Projectivization.crossRatio` on `ℙ K (Fin 2 → K)`. -/
@[simp, grind =]
theorem crossRatio_gl_smul (A : GL (Fin 2) K) (p₁ p₂ p₃ p₄ : ℙ K (Fin 2 → K)) :
    crossRatio (A • p₁) (A • p₂) (A • p₃) (A • p₄) = crossRatio p₁ p₂ p₃ p₄ := by
  induction p₁ using ind with | h v₁ hv₁ =>
  induction p₂ using ind with | h v₂ hv₂ =>
  induction p₃ using ind with | h v₃ hv₃ =>
  induction p₄ using ind with | h v₄ hv₄ =>
  simp only [smul_mk, crossRatio_eq_ratioToOnePoint_mk]
  have hsmul (u w : Fin 2 → K) :
      detFinTwo (A • u) (A • w) = (A : Matrix (Fin 2) (Fin 2) K).det * detFinTwo u w :=
    detFinTwo_mulVec (A : Matrix (Fin 2) (Fin 2) K) u w
  rw [hsmul, hsmul, hsmul, hsmul]
  have hdet2 : (A : Matrix (Fin 2) (Fin 2) K).det * (A : Matrix (Fin 2) (Fin 2) K).det ≠ 0 :=
    mul_ne_zero A.det_ne_zero A.det_ne_zero
  set d := (A : Matrix (Fin 2) (Fin 2) K).det
  have h1 : (d * detFinTwo v₁ v₃) * (d * detFinTwo v₂ v₄) =
      (d * d) * (detFinTwo v₁ v₃ * detFinTwo v₂ v₄) := by ring
  have h2 : (d * detFinTwo v₁ v₄) * (d * detFinTwo v₂ v₃) =
      (d * d) * (detFinTwo v₁ v₄ * detFinTwo v₂ v₃) := by ring
  rw [h1, h2, ratioToOnePoint_mul_left hdet2]

/-- `PGL(2, K)`-invariance of `Projectivization.crossRatio` on `ℙ K (Fin 2 → K)`. -/
@[simp, grind =]
theorem crossRatio_pgl_smul (γ : PGL(2, K)) (p₁ p₂ p₃ p₄ : ℙ K (Fin 2 → K)) :
    crossRatio (γ • p₁) (γ • p₂) (γ • p₃) (γ • p₄) = crossRatio p₁ p₂ p₃ p₄ := by
  induction γ using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  induction p₁ using ind with | h v₁ hv₁ =>
  induction p₂ using ind with | h v₂ hv₂ =>
  induction p₃ using ind with | h v₃ hv₃ =>
  induction p₄ using ind with | h v₄ hv₄ =>
  simp only [PGL.mk_smul_mk]
  exact crossRatio_gl_smul A (mk K v₁ hv₁) (mk K v₂ hv₂) (mk K v₃ hv₃) (mk K v₄ hv₄)

/-- `PSL(2, K)`-invariance of `Projectivization.crossRatio` on `ℙ K (Fin 2 → K)`. -/
@[simp, grind =]
theorem crossRatio_psl_smul (δ : PSL(2, K)) (p₁ p₂ p₃ p₄ : ℙ K (Fin 2 → K)) :
    crossRatio (δ • p₁) (δ • p₂) (δ • p₃) (δ • p₄) = crossRatio p₁ p₂ p₃ p₄ := by
  induction δ using QuotientGroup.induction_on with | H A =>
  simp only [Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk]
  have hsmul (p : ℙ K (Fin 2 → K)) : A • p = (A : GL (Fin 2) K) • p := by
    induction p using ind with | h v hv => rfl
  rw [hsmul, hsmul, hsmul, hsmul, crossRatio_gl_smul]

end Field

section DecidableEq
variable {K : Type*} [Field K] [DecidableEq K]

/-- Explicit defining formula for `Projectivization.crossRatio` on chosen representatives. -/
theorem crossRatio_def (p₁ p₂ p₃ p₄ : ℙ K (Fin 2 → K)) :
    crossRatio p₁ p₂ p₃ p₄ =
      if detFinTwo p₁.rep p₄.rep * detFinTwo p₂.rep p₃.rep = 0 then ∞
      else (((detFinTwo p₁.rep p₃.rep * detFinTwo p₂.rep p₄.rep) /
        (detFinTwo p₁.rep p₄.rep * detFinTwo p₂.rep p₃.rep) : K) : OnePoint K) := by
  dsimp only [crossRatio]; congr 1

/-- Scale-independent evaluation of `Projectivization.crossRatio` on arbitrary nonzero vector
representatives `v₁, v₂, v₃, v₄`. -/
theorem crossRatio_mk {v₁ v₂ v₃ v₄ : Fin 2 → K}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hv₃ : v₃ ≠ 0) (hv₄ : v₄ ≠ 0) :
    crossRatio (mk K v₁ hv₁) (mk K v₂ hv₂) (mk K v₃ hv₃) (mk K v₄ hv₄) =
      if detFinTwo v₁ v₄ * detFinTwo v₂ v₃ = 0 then ∞
      else (((detFinTwo v₁ v₃ * detFinTwo v₂ v₄) /
        (detFinTwo v₁ v₄ * detFinTwo v₂ v₃) : K) : OnePoint K) := by
  rw [crossRatio_eq_ratioToOnePoint_mk]; dsimp only [ratioToOnePoint]; congr 1

end DecidableEq

end Projectivization

/-! ### 2. Cross-ratio on `OnePoint K`, affine rational formula, and Möbius invariance -/

namespace OnePoint

open Projectivization

section SetEncard

private lemma three_le_encard_triple {α : Type*} {z₁ z₂ z₃ : α}
    (h₁₂ : z₁ ≠ z₂) (h₁₃ : z₁ ≠ z₃) (h₂₃ : z₂ ≠ z₃) :
    3 ≤ ({z₁, z₂, z₃} : Set α).encard := by
  have hnot1 : z₁ ∉ ({z₂, z₃} : Set α) := by simp [h₁₂, h₁₃]
  rw [Set.encard_insert_of_notMem hnot1, Set.encard_pair h₂₃]; norm_num

end SetEncard

section Field
variable {K : Type*} [Field K]

private def toFinTwoVec : OnePoint K → (Fin 2 → K) := fun z ↦ z.elim ![1, 0] fun t ↦ ![t, 1]

private lemma toFinTwoVec_ne_zero (z : OnePoint K) : toFinTwoVec z ≠ 0 := by
  induction z using OnePoint.rec <;> simp [toFinTwoVec]

private lemma equivProjectivization_eq_mk_toFinTwoVec [DecidableEq K] (z : OnePoint K) :
    equivProjectivization K z =
      Projectivization.mk K (toFinTwoVec z) (toFinTwoVec_ne_zero z) := by
  induction z using OnePoint.rec <;> rfl

/-- The cross-ratio `OnePoint.projCrossRatio z₁ z₂ z₃ z₄ ∈ OnePoint K` of four points on
line `OnePoint K`, transported from `Projectivization.crossRatio` along
`OnePoint.equivProjectivization K`. -/
noncomputable def projCrossRatio (z₁ z₂ z₃ z₄ : OnePoint K) : OnePoint K := by
  classical
  exact Projectivization.crossRatio
    (equivProjectivization K z₁) (equivProjectivization K z₂)
    (equivProjectivization K z₃) (equivProjectivization K z₄)

private lemma crossRatio_eq_ite_toFinTwoVec [DecidableEq K] (z₁ z₂ z₃ z₄ : OnePoint K) :
    projCrossRatio z₁ z₂ z₃ z₄ =
      if detFinTwo (toFinTwoVec z₁) (toFinTwoVec z₄) *
          detFinTwo (toFinTwoVec z₂) (toFinTwoVec z₃) = 0 then ∞
      else (((detFinTwo (toFinTwoVec z₁) (toFinTwoVec z₃) *
        detFinTwo (toFinTwoVec z₂) (toFinTwoVec z₄)) /
        (detFinTwo (toFinTwoVec z₁) (toFinTwoVec z₄) *
          detFinTwo (toFinTwoVec z₂) (toFinTwoVec z₃)) : K) : OnePoint K) := by
  have hdef : projCrossRatio z₁ z₂ z₃ z₄ = Projectivization.crossRatio
      (equivProjectivization K z₁) (equivProjectivization K z₂)
      (equivProjectivization K z₃) (equivProjectivization K z₄) := by
    dsimp only [projCrossRatio]; congr 1
  rw [hdef, equivProjectivization_eq_mk_toFinTwoVec z₁,
    equivProjectivization_eq_mk_toFinTwoVec z₂, equivProjectivization_eq_mk_toFinTwoVec z₃,
    equivProjectivization_eq_mk_toFinTwoVec z₄, Projectivization.crossRatio_mk]

private lemma detFinTwo_toFinTwoVec_ne_zero_iff {z w : OnePoint K} :
    detFinTwo (toFinTwoVec z) (toFinTwoVec w) ≠ 0 ↔ z ≠ w := by
  classical
  rw [← mk_ne_mk_iff_detFinTwo_ne_zero (toFinTwoVec_ne_zero z) (toFinTwoVec_ne_zero w),
    ← equivProjectivization_eq_mk_toFinTwoVec z, ← equivProjectivization_eq_mk_toFinTwoVec w,
    ne_eq, (equivProjectivization K).injective.eq_iff]

private lemma detFinTwo_toFinTwoVec_coe_coe (x y : K) :
    detFinTwo (toFinTwoVec (x : OnePoint K)) (toFinTwoVec (y : OnePoint K)) = x - y := by
  simp [toFinTwoVec, detFinTwo_def]

private lemma detFinTwo_toFinTwoVec_infty_coe (y : K) :
    detFinTwo (toFinTwoVec (∞ : OnePoint K)) (toFinTwoVec (y : OnePoint K)) = 1 := by
  simp [toFinTwoVec, detFinTwo_def]

private lemma detFinTwo_toFinTwoVec_coe_infty (x : K) :
    detFinTwo (toFinTwoVec (x : OnePoint K)) (toFinTwoVec (∞ : OnePoint K)) = -1 := by
  simp [toFinTwoVec, detFinTwo_def]

/-- Four points `z₁, z₂, z₃, z₄` in `OnePoint K` form a **harmonic quadruple** if `z₁, z₂, z₃` are
pairwise distinct and `OnePoint.projCrossRatio z₁ z₂ z₃ z₄ = (-1 : K)`. -/
def IsHarmonicQuadruple (z₁ z₂ z₃ z₄ : OnePoint K) : Prop :=
  z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₃ ∧ projCrossRatio z₁ z₂ z₃ z₄ = ((-1 : K) : OnePoint K)

/-- Explicit defining formula for `OnePoint.IsHarmonicQuadruple`. -/
theorem isHarmonicQuadruple_def (z₁ z₂ z₃ z₄ : OnePoint K) :
    IsHarmonicQuadruple z₁ z₂ z₃ z₄ =
      (z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₃ ∧ projCrossRatio z₁ z₂ z₃ z₄ = ((-1 : K) : OnePoint K)) := by rfl

/-- Characterization of `OnePoint.IsHarmonicQuadruple` by pairwise distinctness of the first three
points and cross-ratio `-1`. -/
@[grind =]
theorem isHarmonicQuadruple_iff {z₁ z₂ z₃ z₄ : OnePoint K} :
    IsHarmonicQuadruple z₁ z₂ z₃ z₄ ↔
      z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₃ ∧ projCrossRatio z₁ z₂ z₃ z₄ = ((-1 : K) : OnePoint K) := by rfl

/-- Affine rational formula for `OnePoint.projCrossRatio` on finite points `a, b, c, d : K` with
`a ≠ d` and `b ≠ c`. -/
theorem projCrossRatio_coe {a b c d : K} (had : a ≠ d) (hbc : b ≠ c) :
    projCrossRatio (a : OnePoint K) b c d =
      ((((a - c) * (b - d)) / ((a - d) * (b - c)) : K) : OnePoint K) := by
  classical
  have hden : (a - d) * (b - c) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr had) (sub_ne_zero.mpr hbc)
  rw [crossRatio_eq_ite_toFinTwoVec]; simp only [detFinTwo_toFinTwoVec_coe_coe]
  rw [ite_eq_right hden]

/-- On the reference triple `(∞, 0, 1)`, `OnePoint.projCrossRatio ∞ 0 1 z = z` for every
`z : OnePoint K`. -/
@[simp, grind =]
theorem crossRatio_infty_zero_one (z : OnePoint K) :
    projCrossRatio ∞ ((0 : K) : OnePoint K) ((1 : K) : OnePoint K) z = z := by
  classical
  rw [crossRatio_eq_ite_toFinTwoVec]
  induction z using OnePoint.rec with
  | infty => simp
  | coe t => simp [detFinTwo_toFinTwoVec_infty_coe, detFinTwo_toFinTwoVec_coe_coe]

/-- For all `z₁, z₂, z₃ : OnePoint K`, `OnePoint.projCrossRatio z₁ z₂ z₃ z₁ = ∞`. -/
@[simp, grind =]
theorem crossRatio_self_first {z₁ z₂ z₃ : OnePoint K} : projCrossRatio z₁ z₂ z₃ z₁ = ∞ := by
  classical rw [crossRatio_eq_ite_toFinTwoVec]; simp

/-- When `z₁ ≠ z₂` and `z₂ ≠ z₃`, `OnePoint.projCrossRatio z₁ z₂ z₃ z₂ = (0 : K)`. -/
theorem crossRatio_self_second {z₁ z₂ z₃ : OnePoint K} (h₁₂ : z₁ ≠ z₂) (h₂₃ : z₂ ≠ z₃) :
    projCrossRatio z₁ z₂ z₃ z₂ = ((0 : K) : OnePoint K) := by
  classical
  have hden : detFinTwo (toFinTwoVec z₁) (toFinTwoVec z₂) *
      detFinTwo (toFinTwoVec z₂) (toFinTwoVec z₃) ≠ 0 :=
    mul_ne_zero (detFinTwo_toFinTwoVec_ne_zero_iff.mpr h₁₂)
      (detFinTwo_toFinTwoVec_ne_zero_iff.mpr h₂₃)
  rw [crossRatio_eq_ite_toFinTwoVec, ite_eq_right hden]; simp

/-- When `z₁ ≠ z₃` and `z₂ ≠ z₃`, `OnePoint.projCrossRatio z₁ z₂ z₃ z₃ = (1 : K)`. -/
theorem crossRatio_self_third {z₁ z₂ z₃ : OnePoint K} (h₁₃ : z₁ ≠ z₃) (h₂₃ : z₂ ≠ z₃) :
    projCrossRatio z₁ z₂ z₃ z₃ = ((1 : K) : OnePoint K) := by
  classical
  have hden : detFinTwo (toFinTwoVec z₁) (toFinTwoVec z₃) *
      detFinTwo (toFinTwoVec z₂) (toFinTwoVec z₃) ≠ 0 :=
    mul_ne_zero (detFinTwo_toFinTwoVec_ne_zero_iff.mpr h₁₃)
      (detFinTwo_toFinTwoVec_ne_zero_iff.mpr h₂₃)
  rw [crossRatio_eq_ite_toFinTwoVec, ite_eq_right hden, div_self hden]

end Field

section DecidableAction
variable {K : Type*} [Field K] [DecidableEq K]

/-- Defining formula for `OnePoint.projCrossRatio` via `OnePoint.equivProjectivization K`. -/
theorem crossRatio_def (z₁ z₂ z₃ z₄ : OnePoint K) :
    projCrossRatio z₁ z₂ z₃ z₄ =
      Projectivization.crossRatio
        (equivProjectivization K z₁) (equivProjectivization K z₂)
        (equivProjectivization K z₃) (equivProjectivization K z₄) := by
  dsimp only [projCrossRatio]; congr 1

/-- Transporting `IsHarmonicQuadruple` along `OnePoint.equivProjectivization K`. -/
theorem isHarmonicQuadruple_equivProjectivization_iff (z₁ z₂ z₃ z₄ : OnePoint K) :
    Projectivization.IsHarmonicQuadruple
        (equivProjectivization K z₁) (equivProjectivization K z₂)
        (equivProjectivization K z₃) (equivProjectivization K z₄) ↔
      IsHarmonicQuadruple z₁ z₂ z₃ z₄ := by
  simp only [Projectivization.isHarmonicQuadruple_iff, isHarmonicQuadruple_iff,
    ne_eq, (equivProjectivization K).injective.eq_iff, crossRatio_def]

/-- `GL (Fin 2) K`-invariance of `OnePoint.projCrossRatio` on `OnePoint K`. -/
@[simp, grind =]
theorem projCrossRatio_gl_smul (A : GL (Fin 2) K) (z₁ z₂ z₃ z₄ : OnePoint K) :
    projCrossRatio (A • z₁) (A • z₂) (A • z₃) (A • z₄) = projCrossRatio z₁ z₂ z₃ z₄ := by
  simp only [crossRatio_def, equivProjectivization_smul, Projectivization.crossRatio_gl_smul]

/-- `PGL(2, K)`-invariance of `OnePoint.projCrossRatio` on `OnePoint K`. -/
@[simp, grind =]
theorem crossRatio_pgl_smul (γ : PGL(2, K)) (z₁ z₂ z₃ z₄ : OnePoint K) :
    projCrossRatio (γ • z₁) (γ • z₂) (γ • z₃) (γ • z₄) = projCrossRatio z₁ z₂ z₃ z₄ := by
  induction γ using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  simp only [pglMk_smul, projCrossRatio_gl_smul]

/-- `PSL(2, K)`-invariance of `OnePoint.projCrossRatio` on `OnePoint K`. -/
@[simp, grind =]
theorem projCrossRatio_psl_smul (δ : PSL(2, K)) (z₁ z₂ z₃ z₄ : OnePoint K) :
    projCrossRatio (δ • z₁) (δ • z₂) (δ • z₃) (δ • z₄) = projCrossRatio z₁ z₂ z₃ z₄ := by
  simp only [crossRatio_def, equivProjectivization_psl_smul, Projectivization.crossRatio_psl_smul]

end DecidableAction

/-! ### 3. Fourth-slot equivalence, triple transitivity, and anharmonic symmetries -/

section FourthSlotEquiv
variable {K : Type*} [Field K]

private def crossRatioMatrix (v₁ v₂ v₃ : Fin 2 → K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of ![![-detFinTwo v₁ v₃ * v₂ 1, detFinTwo v₁ v₃ * v₂ 0],
    ![-detFinTwo v₂ v₃ * v₁ 1, detFinTwo v₂ v₃ * v₁ 0]]

private def crossRatioInvMatrix (v₁ v₂ v₃ : Fin 2 → K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of ![![-detFinTwo v₂ v₃ * v₁ 0, detFinTwo v₁ v₃ * v₂ 0],
    ![-detFinTwo v₂ v₃ * v₁ 1, detFinTwo v₁ v₃ * v₂ 1]]

private lemma crossRatioMatrix_det (v₁ v₂ v₃ : Fin 2 → K) :
    (crossRatioMatrix v₁ v₂ v₃).det = -(detFinTwo v₁ v₂ * detFinTwo v₁ v₃ * detFinTwo v₂ v₃) := by
  simp [crossRatioMatrix, detFinTwo_def, Matrix.det_fin_two]; ring

private lemma crossRatioInvMatrix_det (v₁ v₂ v₃ : Fin 2 → K) :
    (crossRatioInvMatrix v₁ v₂ v₃).det =
      -(detFinTwo v₁ v₂ * detFinTwo v₁ v₃ * detFinTwo v₂ v₃) := by
  simp [crossRatioInvMatrix, detFinTwo_def, Matrix.det_fin_two]; ring

private lemma crossRatioMatrix_mulVec (v₁ v₂ v₃ v : Fin 2 → K) :
    (crossRatioMatrix v₁ v₂ v₃).mulVec v =
      ![detFinTwo v₁ v₃ * detFinTwo v₂ v, detFinTwo v₂ v₃ * detFinTwo v₁ v] := by
  ext i; fin_cases i <;> simp only [crossRatioMatrix, detFinTwo_def, Matrix.mulVec_fin_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one] <;> ring

private lemma crossRatioMatrix_mul_invMatrix (v₁ v₂ v₃ : Fin 2 → K) :
    crossRatioMatrix v₁ v₂ v₃ * crossRatioInvMatrix v₁ v₂ v₃ =
      Matrix.scalar (Fin 2) (detFinTwo v₁ v₂ * detFinTwo v₁ v₃ * detFinTwo v₂ v₃) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [crossRatioMatrix, crossRatioInvMatrix, detFinTwo_def, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.scalar_apply] <;> ring

private lemma crossRatioInvMatrix_mul_matrix (v₁ v₂ v₃ : Fin 2 → K) :
    crossRatioInvMatrix v₁ v₂ v₃ * crossRatioMatrix v₁ v₂ v₃ =
      Matrix.scalar (Fin 2) (detFinTwo v₁ v₂ * detFinTwo v₁ v₃ * detFinTwo v₂ v₃) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [crossRatioMatrix, crossRatioInvMatrix, detFinTwo_def, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.scalar_apply] <;> ring

private noncomputable def vecToOnePoint (w : Fin 2 → K) : OnePoint K := by
  classical exact if w 1 = 0 then ∞ else ((w 0 / w 1 : K) : OnePoint K)

private lemma vecToOnePoint_smul {c : K} (hc : c ≠ 0) (w : Fin 2 → K) :
    vecToOnePoint (c • w) = vecToOnePoint w := by
  classical
  simp only [vecToOnePoint, Pi.smul_apply, smul_eq_mul, mul_eq_zero, hc, false_or]
  split_ifs with hw1
  · rfl
  · rw [mul_div_mul_left (w 0) (w 1) hc]

private lemma vecToOnePoint_toFinTwoVec (z : OnePoint K) : vecToOnePoint (toFinTwoVec z) = z := by
  classical induction z using OnePoint.rec <;> simp [vecToOnePoint, toFinTwoVec]

private lemma mulVec_ne_zero_of_det_ne_zero {M : Matrix (Fin 2) (Fin 2) K} (hM : M.det ≠ 0)
    {v : Fin 2 → K} (hv : v ≠ 0) : M.mulVec v ≠ 0 := fun h0 ↦
  hv ((smul_eq_zero_iff_eq (Matrix.GeneralLinearGroup.mkOfDetNeZero M hM)).mp h0)

private lemma toFinTwoVec_vecToOnePoint {w : Fin 2 → K} (hw : w ≠ 0) :
    ∃ u : K, u ≠ 0 ∧ u • toFinTwoVec (vecToOnePoint w) = w := by
  classical
  by_cases hw1 : w 1 = 0
  · have hw0 : w 0 ≠ 0 := fun h0 ↦ hw (funext fun i ↦ by fin_cases i <;> assumption)
    refine ⟨w 0, hw0, funext fun i ↦ ?_⟩; fin_cases i <;> simp [vecToOnePoint, toFinTwoVec, hw1]
  · refine ⟨w 1, hw1, funext fun i ↦ ?_⟩
    fin_cases i <;> simp [vecToOnePoint, toFinTwoVec, hw1, mul_div_cancel₀ _ hw1]

private lemma crossRatio_eq_vecToOnePoint_matrix (z₁ z₂ z₃ z : OnePoint K) :
    projCrossRatio z₁ z₂ z₃ z =
      vecToOnePoint ((crossRatioMatrix (toFinTwoVec z₁) (toFinTwoVec z₂)
        (toFinTwoVec z₃)).mulVec (toFinTwoVec z)) := by
  classical
  rw [crossRatio_eq_ite_toFinTwoVec, crossRatioMatrix_mulVec]
  simp only [vecToOnePoint, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_comm (detFinTwo (toFinTwoVec z₁) (toFinTwoVec z))
    (detFinTwo (toFinTwoVec z₂) (toFinTwoVec z₃))]; congr 1

private noncomputable def crossRatioInv (z₁ z₂ z₃ w : OnePoint K) : OnePoint K :=
  vecToOnePoint ((crossRatioInvMatrix (toFinTwoVec z₁) (toFinTwoVec z₂)
    (toFinTwoVec z₃)).mulVec (toFinTwoVec w))

private lemma vecToOnePoint_comp_mulVec {M N : Matrix (Fin 2) (Fin 2) K} {d : K}
    (hMN : M * N = Matrix.scalar (Fin 2) d) (hN : N.det ≠ 0) (hd : d ≠ 0) (z : OnePoint K) :
    vecToOnePoint (M.mulVec (toFinTwoVec (vecToOnePoint (N.mulVec (toFinTwoVec z))))) = z := by
  obtain ⟨u, hu0, hu⟩ :=
    toFinTwoVec_vecToOnePoint (mulVec_ne_zero_of_det_ne_zero hN (toFinTwoVec_ne_zero z))
  have hscale :
      u • M.mulVec (toFinTwoVec (vecToOnePoint (N.mulVec (toFinTwoVec z)))) =
        d • toFinTwoVec z := by
    rw [← Matrix.mulVec_smul, hu, Matrix.mulVec_mulVec, hMN]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.scalar_apply]
  rw [← vecToOnePoint_smul hu0, hscale, vecToOnePoint_smul hd, vecToOnePoint_toFinTwoVec]

private lemma det_prod_ne_zero_of_pairwise {z₁ z₂ z₃ : OnePoint K}
    (h₁₂ : z₁ ≠ z₂) (h₁₃ : z₁ ≠ z₃) (h₂₃ : z₂ ≠ z₃) :
    detFinTwo (toFinTwoVec z₁) (toFinTwoVec z₂) *
      detFinTwo (toFinTwoVec z₁) (toFinTwoVec z₃) *
      detFinTwo (toFinTwoVec z₂) (toFinTwoVec z₃) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (detFinTwo_toFinTwoVec_ne_zero_iff.mpr h₁₂)
    (detFinTwo_toFinTwoVec_ne_zero_iff.mpr h₁₃)) (detFinTwo_toFinTwoVec_ne_zero_iff.mpr h₂₃)

private lemma crossRatioInv_crossRatio {z₁ z₂ z₃ : OnePoint K}
    (h₁₂ : z₁ ≠ z₂) (h₁₃ : z₁ ≠ z₃) (h₂₃ : z₂ ≠ z₃) (z : OnePoint K) :
    crossRatioInv z₁ z₂ z₃ (projCrossRatio z₁ z₂ z₃ z) = z := by
  have hprod := det_prod_ne_zero_of_pairwise h₁₂ h₁₃ h₂₃
  rw [crossRatio_eq_vecToOnePoint_matrix, crossRatioInv]
  exact vecToOnePoint_comp_mulVec (crossRatioInvMatrix_mul_matrix _ _ _)
    (by rw [crossRatioMatrix_det]; exact neg_ne_zero.mpr hprod) hprod z

private lemma crossRatio_crossRatioInv {z₁ z₂ z₃ : OnePoint K}
    (h₁₂ : z₁ ≠ z₂) (h₁₃ : z₁ ≠ z₃) (h₂₃ : z₂ ≠ z₃) (w : OnePoint K) :
    projCrossRatio z₁ z₂ z₃ (crossRatioInv z₁ z₂ z₃ w) = w := by
  have hprod := det_prod_ne_zero_of_pairwise h₁₂ h₁₃ h₂₃
  rw [crossRatio_eq_vecToOnePoint_matrix, crossRatioInv]
  exact vecToOnePoint_comp_mulVec (crossRatioMatrix_mul_invMatrix _ _ _)
    (by rw [crossRatioInvMatrix_det]; exact neg_ne_zero.mpr hprod) hprod w

/-- For pairwise distinct `z₁, z₂, z₃ ∈ OnePoint K`, the fourth-slot cross-ratio map
`z ↦ OnePoint.projCrossRatio z₁ z₂ z₃ z` as an explicit self-equivalence of `OnePoint K`. -/
noncomputable def projCrossRatioEquiv {z₁ z₂ z₃ : OnePoint K}
    (h₁₂ : z₁ ≠ z₂) (h₁₃ : z₁ ≠ z₃) (h₂₃ : z₂ ≠ z₃) : OnePoint K ≃ OnePoint K where
  toFun := projCrossRatio z₁ z₂ z₃
  invFun := crossRatioInv z₁ z₂ z₃
  left_inv := crossRatioInv_crossRatio h₁₂ h₁₃ h₂₃
  right_inv := crossRatio_crossRatioInv h₁₂ h₁₃ h₂₃

/-- Evaluation of `OnePoint.projCrossRatioEquiv` is the fourth-slot cross-ratio. -/
@[simp, grind =] theorem crossRatioEquiv_apply {z₁ z₂ z₃ : OnePoint K}
    (h₁₂ : z₁ ≠ z₂) (h₁₃ : z₁ ≠ z₃) (h₂₃ : z₂ ≠ z₃) (z : OnePoint K) :
    projCrossRatioEquiv h₁₂ h₁₃ h₂₃ z = projCrossRatio z₁ z₂ z₃ z := by rfl

/-- The inverse of `OnePoint.projCrossRatioEquiv` sends `∞` to `z₁`. -/
@[simp, grind =] theorem crossRatioEquiv_symm_infty {z₁ z₂ z₃ : OnePoint K}
    (h₁₂ : z₁ ≠ z₂) (h₁₃ : z₁ ≠ z₃) (h₂₃ : z₂ ≠ z₃) :
    (projCrossRatioEquiv h₁₂ h₁₃ h₂₃).symm ∞ = z₁ :=
  (projCrossRatioEquiv h₁₂ h₁₃ h₂₃).symm_apply_eq.mpr crossRatio_self_first.symm

/-- The inverse of `OnePoint.projCrossRatioEquiv` sends `(0 : K)` to `z₂`. -/
@[simp, grind =] theorem crossRatioEquiv_symm_zero {z₁ z₂ z₃ : OnePoint K}
    (h₁₂ : z₁ ≠ z₂) (h₁₃ : z₁ ≠ z₃) (h₂₃ : z₂ ≠ z₃) :
    (projCrossRatioEquiv h₁₂ h₁₃ h₂₃).symm ((0 : K) : OnePoint K) = z₂ :=
  (projCrossRatioEquiv h₁₂ h₁₃ h₂₃).symm_apply_eq.mpr (crossRatio_self_second h₁₂ h₂₃).symm

/-- The inverse of `OnePoint.projCrossRatioEquiv` sends `(1 : K)` to `z₃`. -/
@[simp, grind =] theorem crossRatioEquiv_symm_one {z₁ z₂ z₃ : OnePoint K}
    (h₁₂ : z₁ ≠ z₂) (h₁₃ : z₁ ≠ z₃) (h₂₃ : z₂ ≠ z₃) :
    (projCrossRatioEquiv h₁₂ h₁₃ h₂₃).symm ((1 : K) : OnePoint K) = z₃ :=
  (projCrossRatioEquiv h₁₂ h₁₃ h₂₃).symm_apply_eq.mpr (crossRatio_self_third h₁₃ h₂₃).symm

/-- For pairwise distinct `z₁, z₂, z₃ ∈ OnePoint K`, `z ↦ OnePoint.projCrossRatio z₁ z₂ z₃ z` is
bijective. -/
theorem bijective_crossRatio_fourth {z₁ z₂ z₃ : OnePoint K}
    (h₁₂ : z₁ ≠ z₂) (h₁₃ : z₁ ≠ z₃) (h₂₃ : z₂ ≠ z₃) :
    Function.Bijective (projCrossRatio z₁ z₂ z₃) := (projCrossRatioEquiv h₁₂ h₁₃ h₂₃).bijective

/-- For pairwise distinct `z₁, z₂, z₃ ∈ OnePoint K`, `OnePoint.projCrossRatio z₁ z₂ z₃ z = ∞` if and
only if `z = z₁`. -/
theorem crossRatio_eq_infty_iff_of_pairwise_ne {z₁ z₂ z₃ : OnePoint K}
    (h₁₂ : z₁ ≠ z₂) (h₁₃ : z₁ ≠ z₃) (h₂₃ : z₂ ≠ z₃) (z : OnePoint K) :
    projCrossRatio z₁ z₂ z₃ z = ∞ ↔ z = z₁ := by
  rw [← crossRatioEquiv_apply h₁₂ h₁₃ h₂₃, ← (projCrossRatioEquiv h₁₂ h₁₃ h₂₃).eq_symm_apply,
    crossRatioEquiv_symm_infty]

/-- For pairwise distinct `z₁, z₂, z₃ ∈ OnePoint K`, `projCrossRatio z₁ z₂ z₃ z = (0 : K)` if
and only if `z = z₂`. -/
theorem crossRatio_eq_zero_iff_of_pairwise_ne {z₁ z₂ z₃ : OnePoint K}
    (h₁₂ : z₁ ≠ z₂) (h₁₃ : z₁ ≠ z₃) (h₂₃ : z₂ ≠ z₃) (z : OnePoint K) :
    projCrossRatio z₁ z₂ z₃ z = ((0 : K) : OnePoint K) ↔ z = z₂ := by
  rw [← crossRatioEquiv_apply h₁₂ h₁₃ h₂₃, ← (projCrossRatioEquiv h₁₂ h₁₃ h₂₃).eq_symm_apply,
    crossRatioEquiv_symm_zero]

/-- For pairwise distinct `z₁, z₂, z₃ ∈ OnePoint K`, `projCrossRatio z₁ z₂ z₃ z = (1 : K)` if
and only if `z = z₃`. -/
theorem crossRatio_eq_one_iff_of_pairwise_ne {z₁ z₂ z₃ : OnePoint K}
    (h₁₂ : z₁ ≠ z₂) (h₁₃ : z₁ ≠ z₃) (h₂₃ : z₂ ≠ z₃) (z : OnePoint K) :
    projCrossRatio z₁ z₂ z₃ z = ((1 : K) : OnePoint K) ↔ z = z₃ := by
  rw [← crossRatioEquiv_apply h₁₂ h₁₃ h₂₃, ← (projCrossRatioEquiv h₁₂ h₁₃ h₂₃).eq_symm_apply,
    crossRatioEquiv_symm_one]

/-- When `z₁, z₂, z₃, z₄ ∈ OnePoint K` are all four pairwise distinct, their cross-ratio lies
uniquely in `K \ {0, 1}`. -/
theorem existsUnique_coe_crossRatio_of_pairwise_ne {z₁ z₂ z₃ z₄ : OnePoint K}
    (h₁₂ : z₁ ≠ z₂) (h₁₃ : z₁ ≠ z₃) (h₁₄ : z₁ ≠ z₄)
    (h₂₃ : z₂ ≠ z₃) (h₂₄ : z₂ ≠ z₄) (h₃₄ : z₃ ≠ z₄) :
    ∃! μ : K, μ ≠ 0 ∧ μ ≠ 1 ∧ projCrossRatio z₁ z₂ z₃ z₄ = (μ : OnePoint K) := by
  have hne_inf : projCrossRatio z₁ z₂ z₃ z₄ ≠ ∞ := by
    rw [ne_eq, crossRatio_eq_infty_iff_of_pairwise_ne h₁₂ h₁₃ h₂₃]; exact h₁₄.symm
  obtain ⟨μ, hμ⟩ := OnePoint.ne_infty_iff_exists.mp hne_inf
  have hμ0 : μ ≠ 0 := fun h0 ↦ h₂₄.symm
    ((crossRatio_eq_zero_iff_of_pairwise_ne h₁₂ h₁₃ h₂₃ z₄).mp (h0 ▸ hμ.symm))
  have hμ1 : μ ≠ 1 := fun h1 ↦ h₃₄.symm
    ((crossRatio_eq_one_iff_of_pairwise_ne h₁₂ h₁₃ h₂₃ z₄).mp (h1 ▸ hμ.symm))
  exact ⟨μ, ⟨hμ0, hμ1, hμ.symm⟩, fun ν hν ↦ OnePoint.coe_injective (hν.2.2.symm.trans hμ.symm)⟩

end FourthSlotEquiv

section PGLOrbits
variable {K : Type*} [Field K] [DecidableEq K]

private lemma exists_gl_smul_infty_zero_one {z₁ z₂ z₃ : OnePoint K}
    (h₁₂ : z₁ ≠ z₂) (h₁₃ : z₁ ≠ z₃) (h₂₃ : z₂ ≠ z₃) :
    ∃ g : GL (Fin 2) K,
      g • z₁ = ∞ ∧ g • z₂ = ((0 : K) : OnePoint K) ∧ g • z₃ = ((1 : K) : OnePoint K) := by
  obtain ⟨g₀, -, hg₀0, hg₀inf⟩ := exists_smul_zero_infty_eq h₁₂.symm
  have h1 : g₀⁻¹ • z₁ = ∞ := by rw [← hg₀inf, inv_smul_smul]
  have h2 : g₀⁻¹ • z₂ = ((0 : K) : OnePoint K) := by rw [← hg₀0, inv_smul_smul]
  have h3_ne_inf : g₀⁻¹ • z₃ ≠ ∞ := by
    rw [← h1, ne_eq, (MulAction.injective g₀⁻¹).eq_iff]; exact h₁₃.symm
  have h3_ne_zero : g₀⁻¹ • z₃ ≠ ((0 : K) : OnePoint K) := by
    rw [← h2, ne_eq, (MulAction.injective g₀⁻¹).eq_iff]; exact h₂₃.symm
  obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.mp h3_ne_inf
  have hu0 : u ≠ 0 := by rintro rfl; exact h3_ne_zero hu.symm
  let d : GL (Fin 2) K := Matrix.GeneralLinearGroup.diagonal ![Units.mk0 u⁻¹ (inv_ne_zero hu0), 1]
  refine ⟨d * g₀⁻¹, ?_, ?_, ?_⟩
  · rw [mul_smul, h1, smul_infty_eq_ite]; simp [d]
  · rw [mul_smul, h2, smul_some_eq_ite]; simp [d]
  · rw [mul_smul, ← hu, smul_some_eq_ite]; simp [d, hu0]

/-- **Sharp `PGL(2, K)` triple transitivity**: given any two triples `(z₁, z₂, z₃)` and
`(w₁, w₂, w₃)` of pairwise distinct points in `OnePoint K`, there exists a unique
`γ : PGL(2, K)` carrying `z_k` to `w_k` for `k = 1, 2, 3`. -/
theorem existsUnique_pgl_smul_three {z₁ z₂ z₃ w₁ w₂ w₃ : OnePoint K}
    (hz₁₂ : z₁ ≠ z₂) (hz₁₃ : z₁ ≠ z₃) (hz₂₃ : z₂ ≠ z₃)
    (hw₁₂ : w₁ ≠ w₂) (hw₁₃ : w₁ ≠ w₃) (hw₂₃ : w₂ ≠ w₃) :
    ∃! γ : PGL(2, K), γ • z₁ = w₁ ∧ γ • z₂ = w₂ ∧ γ • z₃ = w₃ := by
  obtain ⟨gz, hgz1, hgz2, hgz3⟩ := exists_gl_smul_infty_zero_one hz₁₂ hz₁₃ hz₂₃
  obtain ⟨gw, hgw1, hgw2, hgw3⟩ := exists_gl_smul_infty_zero_one hw₁₂ hw₁₃ hw₂₃
  let γz : PGL(2, K) := Matrix.ProjGenLinGroup.mk gz
  let γw : PGL(2, K) := Matrix.ProjGenLinGroup.mk gw
  have hγ : (γw⁻¹ * γz) • z₁ = w₁ ∧ (γw⁻¹ * γz) • z₂ = w₂ ∧ (γw⁻¹ * γz) • z₃ = w₃ := by
    refine ⟨?_, ?_, ?_⟩
    · rw [mul_smul, pglMk_smul, hgz1, ← hgw1, ← pglMk_smul, inv_smul_smul]
    · rw [mul_smul, pglMk_smul, hgz2, ← hgw2, ← pglMk_smul, inv_smul_smul]
    · rw [mul_smul, pglMk_smul, hgz3, ← hgw3, ← pglMk_smul, inv_smul_smul]
  refine ⟨γw⁻¹ * γz, hγ, fun δ hδ ↦ ?_⟩
  refine Matrix.ProjGenLinGroup.eq_of_forall_smul_eq (S := {z₁, z₂, z₃}) ?_
    (three_le_encard_triple hz₁₂ hz₁₃ hz₂₃)
  intro c hc; rcases hc with rfl | rfl | rfl
  · exact hδ.1.trans hγ.1.symm
  · exact hδ.2.1.trans hγ.2.1.symm
  · exact hδ.2.2.trans hγ.2.2.symm

/-- **Quadruple orbit classification**: for pairwise distinct `(z₁, z₂, z₃)` and `(w₁, w₂, w₃)` in
`OnePoint K` and arbitrary fourth points `z₄, w₄`, an element of `PGL(2, K)` carries all four `z_k`
to `w_k` if and only if their cross-ratios agree. -/
theorem exists_pgl_smul_four_iff_crossRatio_eq {z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ : OnePoint K}
    (hz₁₂ : z₁ ≠ z₂) (hz₁₃ : z₁ ≠ z₃) (hz₂₃ : z₂ ≠ z₃)
    (hw₁₂ : w₁ ≠ w₂) (hw₁₃ : w₁ ≠ w₃) (hw₂₃ : w₂ ≠ w₃) :
    (∃ γ : PGL(2, K), γ • z₁ = w₁ ∧ γ • z₂ = w₂ ∧ γ • z₃ = w₃ ∧ γ • z₄ = w₄) ↔
      projCrossRatio z₁ z₂ z₃ z₄ = projCrossRatio w₁ w₂ w₃ w₄ := by
  refine ⟨fun ⟨γ, h1, h2, h3, h4⟩ ↦ ?_, fun hcr ↦ ?_⟩
  · rw [← h1, ← h2, ← h3, ← h4, crossRatio_pgl_smul]
  · obtain ⟨γ, ⟨h1, h2, h3⟩, -⟩ := existsUnique_pgl_smul_three hz₁₂ hz₁₃ hz₂₃ hw₁₂ hw₁₃ hw₂₃
    refine ⟨γ, h1, h2, h3, (bijective_crossRatio_fourth hw₁₂ hw₁₃ hw₂₃).1 ?_⟩
    calc
      projCrossRatio w₁ w₂ w₃ (γ • z₄)
          = projCrossRatio (γ • z₁) (γ • z₂) (γ • z₃) (γ • z₄) := by rw [h1, h2, h3]
      _ = projCrossRatio z₁ z₂ z₃ z₄ := crossRatio_pgl_smul γ z₁ z₂ z₃ z₄
      _ = projCrossRatio w₁ w₂ w₃ w₄ := hcr

/-- When `projCrossRatio z₁ z₂ z₃ z₄ = projCrossRatio w₁ w₂ w₃ w₄` for pairwise distinct
`(z₁, z₂, z₃)` and `(w₁, w₂, w₃)`, there exists a unique `γ : PGL(2, K)` carrying `z_k` to `w_k`
for all `k ∈ {1, 2, 3, 4}`. -/
theorem existsUnique_pgl_smul_four_of_crossRatio_eq {z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ : OnePoint K}
    (hz₁₂ : z₁ ≠ z₂) (hz₁₃ : z₁ ≠ z₃) (hz₂₃ : z₂ ≠ z₃)
    (hw₁₂ : w₁ ≠ w₂) (hw₁₃ : w₁ ≠ w₃) (hw₂₃ : w₂ ≠ w₃)
    (hcr : projCrossRatio z₁ z₂ z₃ z₄ = projCrossRatio w₁ w₂ w₃ w₄) :
    ∃! γ : PGL(2, K), γ • z₁ = w₁ ∧ γ • z₂ = w₂ ∧ γ • z₃ = w₃ ∧ γ • z₄ = w₄ := by
  obtain ⟨γ, hγ⟩ := (exists_pgl_smul_four_iff_crossRatio_eq hz₁₂ hz₁₃ hz₂₃ hw₁₂ hw₁₃ hw₂₃).mpr hcr
  obtain ⟨_, -, huniq⟩ := existsUnique_pgl_smul_three hz₁₂ hz₁₃ hz₂₃ hw₁₂ hw₁₃ hw₂₃
  exact ⟨γ, hγ, fun δ hδ ↦
    (huniq δ ⟨hδ.1, hδ.2.1, hδ.2.2.1⟩).trans (huniq γ ⟨hγ.1, hγ.2.1, hγ.2.2.1⟩).symm⟩

end PGLOrbits

section AnharmonicAndHarmonic
variable {K : Type*} [Field K]

/-- Klein four-group law `(1 2)(3 4)`: `projCrossRatio z₂ z₁ z₄ z₃ = projCrossRatio z₁ z₂ z₃ z₄`
for all `z₁, z₂, z₃, z₄ : OnePoint K`. -/
theorem crossRatio_swap_12_34 (z₁ z₂ z₃ z₄ : OnePoint K) :
    projCrossRatio z₂ z₁ z₄ z₃ = projCrossRatio z₁ z₂ z₃ z₄ := by
  classical
  simp only [crossRatio_eq_ite_toFinTwoVec]
  rw [mul_comm (detFinTwo (toFinTwoVec z₂) (toFinTwoVec z₃)) _,
    mul_comm (detFinTwo (toFinTwoVec z₂) (toFinTwoVec z₄)) _]

/-- Klein four-group law `(1 3)(2 4)`: `projCrossRatio z₃ z₄ z₁ z₂ = projCrossRatio z₁ z₂ z₃ z₄`
for all `z₁, z₂, z₃, z₄ : OnePoint K`. -/
theorem crossRatio_swap_13_24 (z₁ z₂ z₃ z₄ : OnePoint K) :
    projCrossRatio z₃ z₄ z₁ z₂ = projCrossRatio z₁ z₂ z₃ z₄ := by
  classical
  simp only [crossRatio_eq_ite_toFinTwoVec]
  have hden : detFinTwo (toFinTwoVec z₃) (toFinTwoVec z₂) *
      detFinTwo (toFinTwoVec z₄) (toFinTwoVec z₁) =
      detFinTwo (toFinTwoVec z₁) (toFinTwoVec z₄) *
        detFinTwo (toFinTwoVec z₂) (toFinTwoVec z₃) := by
    rw [detFinTwo_swap (toFinTwoVec z₃) (toFinTwoVec z₂),
      detFinTwo_swap (toFinTwoVec z₄) (toFinTwoVec z₁)]; ring
  have hnum : detFinTwo (toFinTwoVec z₃) (toFinTwoVec z₁) *
      detFinTwo (toFinTwoVec z₄) (toFinTwoVec z₂) =
      detFinTwo (toFinTwoVec z₁) (toFinTwoVec z₃) *
        detFinTwo (toFinTwoVec z₂) (toFinTwoVec z₄) := by
    rw [detFinTwo_swap (toFinTwoVec z₃) (toFinTwoVec z₁),
      detFinTwo_swap (toFinTwoVec z₄) (toFinTwoVec z₂)]; ring
  rw [hden, hnum]

/-- Klein four-group law `(1 4)(2 3)`: `projCrossRatio z₄ z₃ z₂ z₁ = projCrossRatio z₁ z₂ z₃ z₄`
for all `z₁, z₂, z₃, z₄ : OnePoint K`. -/
theorem crossRatio_swap_14_23 (z₁ z₂ z₃ z₄ : OnePoint K) :
    projCrossRatio z₄ z₃ z₂ z₁ = projCrossRatio z₁ z₂ z₃ z₄ := by
  rw [← crossRatio_swap_12_34 z₄ z₃ z₂ z₁, crossRatio_swap_13_24]

/-- Anharmonic transformation `(3 4)`: if `z₁, z₂, z₃` are pairwise distinct and
`projCrossRatio z₁ z₂ z₃ z₄ = (μ : K)` (`μ ≠ 0`), then `projCrossRatio z₁ z₂ z₄ z₃ = (μ⁻¹ : K)`. -/
theorem crossRatio_perm_1243 {z₁ z₂ z₃ z₄ : OnePoint K} {μ : K}
    (h₁₂ : z₁ ≠ z₂) (h₁₃ : z₁ ≠ z₃) (h₂₃ : z₂ ≠ z₃) (hμ0 : μ ≠ 0)
    (hcr : projCrossRatio z₁ z₂ z₃ z₄ = (μ : OnePoint K)) :
    projCrossRatio z₁ z₂ z₄ z₃ = ((μ⁻¹ : K) : OnePoint K) := by
  classical
  obtain ⟨g, hg1, hg2, hg3⟩ := exists_gl_smul_infty_zero_one h₁₂ h₁₃ h₂₃
  have hg4 : g • z₄ = (μ : OnePoint K) := by
    rw [← crossRatio_infty_zero_one (g • z₄), ← hg1, ← hg2, ← hg3, projCrossRatio_gl_smul, hcr]
  rw [← projCrossRatio_gl_smul g z₁ z₂ z₄ z₃, hg1, hg2, hg3, hg4, crossRatio_eq_ite_toFinTwoVec]
  simp only [detFinTwo_toFinTwoVec_infty_coe, detFinTwo_toFinTwoVec_coe_coe]
  have hden : (1 : K) * (0 - μ) ≠ 0 := by simpa using neg_ne_zero.mpr hμ0
  rw [ite_eq_right hden, OnePoint.coe_eq_coe]
  field_simp [hμ0]; ring

/-- Anharmonic transformation `(2 3)`: if `z₁, z₂, z₃` are pairwise distinct and
`projCrossRatio z₁ z₂ z₃ z₄ = (μ : K)`, then `projCrossRatio z₁ z₃ z₂ z₄ = (1 - μ : K)`. -/
theorem crossRatio_perm_1324 {z₁ z₂ z₃ z₄ : OnePoint K} {μ : K}
    (h₁₂ : z₁ ≠ z₂) (h₁₃ : z₁ ≠ z₃) (h₂₃ : z₂ ≠ z₃)
    (hcr : projCrossRatio z₁ z₂ z₃ z₄ = (μ : OnePoint K)) :
    projCrossRatio z₁ z₃ z₂ z₄ = ((1 - μ : K) : OnePoint K) := by
  classical
  obtain ⟨g, hg1, hg2, hg3⟩ := exists_gl_smul_infty_zero_one h₁₂ h₁₃ h₂₃
  have hg4 : g • z₄ = (μ : OnePoint K) := by
    rw [← crossRatio_infty_zero_one (g • z₄), ← hg1, ← hg2, ← hg3, projCrossRatio_gl_smul, hcr]
  rw [← projCrossRatio_gl_smul g z₁ z₃ z₂ z₄, hg1, hg2, hg3, hg4, crossRatio_eq_ite_toFinTwoVec]
  simp only [detFinTwo_toFinTwoVec_infty_coe, detFinTwo_toFinTwoVec_coe_coe]
  have hden : (1 : K) * (1 - 0) ≠ 0 := by simp
  rw [ite_eq_right hden, OnePoint.coe_eq_coe]; ring

/-- Anharmonic transformation `(2 3 4)`: if `z₁, z₂, z₃` are pairwise distinct and
`projCrossRatio z₁ z₂ z₃ z₄ = (μ : K)` with `μ ≠ 1`, then
`projCrossRatio z₁ z₃ z₄ z₂ = ((1 - μ)⁻¹ : K)`. -/
theorem crossRatio_perm_1342 {z₁ z₂ z₃ z₄ : OnePoint K} {μ : K}
    (h₁₂ : z₁ ≠ z₂) (h₁₃ : z₁ ≠ z₃) (h₂₃ : z₂ ≠ z₃) (hμ1 : μ ≠ 1)
    (hcr : projCrossRatio z₁ z₂ z₃ z₄ = (μ : OnePoint K)) :
    projCrossRatio z₁ z₃ z₄ z₂ = (((1 - μ)⁻¹ : K) : OnePoint K) :=
  crossRatio_perm_1243 h₁₃ h₁₂ h₂₃.symm (sub_ne_zero.mpr hμ1.symm)
    (crossRatio_perm_1324 h₁₂ h₁₃ h₂₃ hcr)

/-- Anharmonic transformation `(2 4 3)`: if `z₁, z₂, z₃` are pairwise distinct and
`projCrossRatio z₁ z₂ z₃ z₄ = (μ : K)` with `μ ≠ 0`, then
`projCrossRatio z₁ z₄ z₂ z₃ = ((μ - 1) / μ : K)`. -/
theorem crossRatio_perm_1423 {z₁ z₂ z₃ z₄ : OnePoint K} {μ : K}
    (h₁₂ : z₁ ≠ z₂) (h₁₃ : z₁ ≠ z₃) (h₂₃ : z₂ ≠ z₃) (hμ0 : μ ≠ 0)
    (hcr : projCrossRatio z₁ z₂ z₃ z₄ = (μ : OnePoint K)) :
    projCrossRatio z₁ z₄ z₂ z₃ = (((μ - 1) / μ : K) : OnePoint K) := by
  have h₁₄ : z₁ ≠ z₄ := by rintro rfl; exact coe_ne_infty μ (hcr.symm.trans crossRatio_self_first)
  have h₂₄ : z₂ ≠ z₄ := by
    rintro rfl
    exact hμ0 (OnePoint.coe_injective (hcr.symm.trans (crossRatio_self_second h₁₂ h₂₃)))
  rw [crossRatio_perm_1324 h₁₂ h₁₄ h₂₄ (crossRatio_perm_1243 h₁₂ h₁₃ h₂₃ hμ0 hcr),
    OnePoint.coe_eq_coe]
  field_simp [hμ0]

/-- Anharmonic transformation `(2 4)`: if `z₁, z₂, z₃` are pairwise distinct and
`projCrossRatio z₁ z₂ z₃ z₄ = (μ : K)` with `μ ≠ 0` and `μ ≠ 1`, then
`projCrossRatio z₁ z₄ z₃ z₂ = (μ / (μ - 1) : K)`. -/
theorem crossRatio_perm_1432 {z₁ z₂ z₃ z₄ : OnePoint K} {μ : K}
    (h₁₂ : z₁ ≠ z₂) (h₁₃ : z₁ ≠ z₃) (h₂₃ : z₂ ≠ z₃) (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1)
    (hcr : projCrossRatio z₁ z₂ z₃ z₄ = (μ : OnePoint K)) :
    projCrossRatio z₁ z₄ z₃ z₂ = ((μ / (μ - 1) : K) : OnePoint K) := by
  have h₁₄ : z₁ ≠ z₄ := by rintro rfl; exact coe_ne_infty μ (hcr.symm.trans crossRatio_self_first)
  have h₂₄ : z₂ ≠ z₄ := by
    rintro rfl
    exact hμ0 (OnePoint.coe_injective (hcr.symm.trans (crossRatio_self_second h₁₂ h₂₃)))
  have hratio_ne : (μ - 1) / μ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hμ1) hμ0
  rw [crossRatio_perm_1243 h₁₄ h₁₂ h₂₄.symm hratio_ne (crossRatio_perm_1423 h₁₂ h₁₃ h₂₃ hμ0 hcr),
    inv_div]

/-! ### 4. Harmonic quadruples and harmonic conjugates -/

/-- Any harmonic quadruple `(z₁, z₂, z₃, z₄)` has `z₁ ≠ z₄` (in every characteristic). -/
theorem IsHarmonicQuadruple.ne_first_fourth {z₁ z₂ z₃ z₄ : OnePoint K}
    (h : IsHarmonicQuadruple z₁ z₂ z₃ z₄) : z₁ ≠ z₄ := by
  rintro rfl; exact coe_ne_infty (-1 : K) (h.2.2.2.symm.trans crossRatio_self_first)

/-- Any harmonic quadruple `(z₁, z₂, z₃, z₄)` has `z₂ ≠ z₄` (in every characteristic). -/
theorem IsHarmonicQuadruple.ne_second_fourth {z₁ z₂ z₃ z₄ : OnePoint K}
    (h : IsHarmonicQuadruple z₁ z₂ z₃ z₄) : z₂ ≠ z₄ := by
  rintro rfl
  exact neg_ne_zero.mpr one_ne_zero
    (OnePoint.coe_injective (h.2.2.2.symm.trans (crossRatio_self_second h.1 h.2.2.1)))

/-- Swapping the second pair `(z₃, z₄)` preserves `IsHarmonicQuadruple`. -/
theorem IsHarmonicQuadruple.swap_right {z₁ z₂ z₃ z₄ : OnePoint K}
    (h : IsHarmonicQuadruple z₁ z₂ z₃ z₄) : IsHarmonicQuadruple z₁ z₂ z₄ z₃ := by
  refine ⟨h.1, h.ne_first_fourth, h.ne_second_fourth, ?_⟩
  rw [crossRatio_perm_1243 h.1 h.2.1 h.2.2.1 (neg_ne_zero.mpr one_ne_zero) h.2.2.2, inv_neg,
    inv_one]

/-- Swapping the first pair `(z₁, z₂)` preserves `IsHarmonicQuadruple`. -/
theorem IsHarmonicQuadruple.swap_left {z₁ z₂ z₃ z₄ : OnePoint K}
    (h : IsHarmonicQuadruple z₁ z₂ z₃ z₄) : IsHarmonicQuadruple z₂ z₁ z₃ z₄ := by
  refine ⟨h.1.symm, h.2.2.1, h.2.1, ?_⟩
  rw [← crossRatio_swap_12_34 z₂ z₁ z₃ z₄]; exact h.swap_right.2.2.2

/-- In characteristic different from `2`, any harmonic quadruple `(z₁, z₂, z₃, z₄)` has `z₃ ≠ z₄`,
so all four points are pairwise distinct. -/
theorem IsHarmonicQuadruple.ne_third_fourth [NeZero (2 : K)] {z₁ z₂ z₃ z₄ : OnePoint K}
    (h : IsHarmonicQuadruple z₁ z₂ z₃ z₄) : z₃ ≠ z₄ := by
  rintro rfl
  have hneg1 : (-1 : K) = 1 :=
    OnePoint.coe_injective (h.2.2.2.symm.trans (crossRatio_self_third h.2.1 h.2.2.1))
  exact NeZero.ne (2 : K) (by linear_combination -hneg1)

/-- In characteristic different from `2`, all four points of a harmonic quadruple are pairwise
distinct. -/
theorem IsHarmonicQuadruple.pairwise_ne [NeZero (2 : K)] {z₁ z₂ z₃ z₄ : OnePoint K}
    (h : IsHarmonicQuadruple z₁ z₂ z₃ z₄) : List.Pairwise (· ≠ ·) [z₁, z₂, z₃, z₄] := by
  simp [h.1, h.2.1, h.2.2.1, h.ne_first_fourth, h.ne_second_fourth, h.ne_third_fourth]

/-- **Existence and uniqueness of the harmonic conjugate**: for any pairwise distinct
`z₁, z₂, z₃ ∈ OnePoint K`, there exists a unique `z₄ ∈ OnePoint K` forming a harmonic quadruple
`(z₁, z₂, z₃, z₄)`, and in characteristic different from `2` this `z₄` is distinct from
`z₁, z₂, z₃`. -/
theorem existsUnique_isHarmonicQuadruple [NeZero (2 : K)] {z₁ z₂ z₃ : OnePoint K}
    (h₁₂ : z₁ ≠ z₂) (h₁₃ : z₁ ≠ z₃) (h₂₃ : z₂ ≠ z₃) :
    ∃! z₄ : OnePoint K, IsHarmonicQuadruple z₁ z₂ z₃ z₄ ∧ z₄ ≠ z₁ ∧ z₄ ≠ z₂ ∧ z₄ ≠ z₃ := by
  let z₄ : OnePoint K := (projCrossRatioEquiv h₁₂ h₁₃ h₂₃).symm ((-1 : K) : OnePoint K)
  have hcr : projCrossRatio z₁ z₂ z₃ z₄ = ((-1 : K) : OnePoint K) := by
    rw [← crossRatioEquiv_apply h₁₂ h₁₃ h₂₃]
    exact (projCrossRatioEquiv h₁₂ h₁₃ h₂₃).apply_symm_apply _
  have hharm : IsHarmonicQuadruple z₁ z₂ z₃ z₄ := ⟨h₁₂, h₁₃, h₂₃, hcr⟩
  exact ⟨z₄, ⟨hharm, hharm.ne_first_fourth.symm, hharm.ne_second_fourth.symm,
    hharm.ne_third_fourth.symm⟩,
    fun w hw ↦ (projCrossRatioEquiv h₁₂ h₁₃ h₂₃).injective (hw.1.2.2.2.trans hcr.symm)⟩

/-- Swapping the two conjugate pairs `(z₁, z₂)` and `(z₃, z₄)` preserves `IsHarmonicQuadruple`
in characteristic `≠ 2`. -/
theorem IsHarmonicQuadruple.swap_pairs [NeZero (2 : K)] {z₁ z₂ z₃ z₄ : OnePoint K}
    (h : IsHarmonicQuadruple z₁ z₂ z₃ z₄) : IsHarmonicQuadruple z₃ z₄ z₁ z₂ := by
  refine ⟨h.ne_third_fourth, h.2.1.symm, h.ne_first_fourth.symm, ?_⟩
  rw [crossRatio_swap_13_24, h.2.2.2]

/-- Reflection formula for harmonicity: for `c ≠ 0` and `d : K`, `(∞, 0, c, d)` is harmonic if
and only if `d = -c`. -/
theorem isHarmonicQuadruple_infty_zero_coe_iff {c d : K} (hc : c ≠ 0) :
    IsHarmonicQuadruple ∞ ((0 : K) : OnePoint K) (c : OnePoint K) (d : OnePoint K) ↔ d = -c := by
  classical
  have h12 : (∞ : OnePoint K) ≠ ((0 : K) : OnePoint K) := infty_ne_coe 0
  have h13 : (∞ : OnePoint K) ≠ (c : OnePoint K) := infty_ne_coe c
  have h23 : ((0 : K) : OnePoint K) ≠ (c : OnePoint K) := by simpa using hc.symm
  rw [isHarmonicQuadruple_iff, and_iff_right h12, and_iff_right h13, and_iff_right h23,
    crossRatio_eq_ite_toFinTwoVec]
  simp only [detFinTwo_toFinTwoVec_infty_coe, detFinTwo_toFinTwoVec_coe_coe]
  have hden : (1 : K) * (0 - c) ≠ 0 := by simpa using neg_ne_zero.mpr hc
  rw [ite_eq_right hden, OnePoint.coe_eq_coe]
  simp only [one_mul, zero_sub, neg_div_neg_eq, div_eq_iff hc, neg_one_mul]

/-- Midpoint formula for harmonicity: for finite `a, b, c : K` with `a ≠ b`, `(a, b, c, ∞)` is
harmonic if and only if `2 * c = a + b`. -/
theorem isHarmonicQuadruple_coe_infty_iff_midpoint {a b c : K} (hab : a ≠ b) :
    IsHarmonicQuadruple (a : OnePoint K) (b : OnePoint K) (c : OnePoint K) ∞ ↔ 2 * c = a + b := by
  classical
  have h12 : (a : OnePoint K) ≠ (b : OnePoint K) := by simpa using hab
  by_cases hbc : b = c
  · subst hbc
    exact ⟨fun h ↦ False.elim (h.2.2.1 rfl),
      fun h2c ↦ False.elim (hab (by linear_combination -h2c))⟩
  · rw [isHarmonicQuadruple_iff, and_iff_right h12, crossRatio_eq_ite_toFinTwoVec]
    simp only [detFinTwo_toFinTwoVec_coe_infty, detFinTwo_toFinTwoVec_coe_coe]
    have hden : (-1 : K) * (b - c) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (sub_ne_zero.mpr hbc)
    rw [ite_eq_right hden, OnePoint.coe_eq_coe]
    have h23 : (b : OnePoint K) ≠ (c : OnePoint K) := by simpa using hbc
    refine ⟨fun ⟨_, _, hdiv⟩ ↦ ?_, fun h2c ↦ ?_⟩
    · rw [div_eq_iff hden] at hdiv; linear_combination hdiv
    · have hac : a ≠ c := by rintro rfl; exact hab (by linear_combination h2c)
      refine ⟨by simpa using hac, h23, ?_⟩
      rw [div_eq_iff hden]; linear_combination h2c

/-- In characteristic different from `2`, for `a ≠ b` in `K`, `(a, b, c, ∞)` is harmonic if and
only if `c = (a + b) / 2`. -/
theorem isHarmonicQuadruple_coe_infty_iff_eq_div [NeZero (2 : K)] {a b c : K} (hab : a ≠ b) :
    IsHarmonicQuadruple (a : OnePoint K) (b : OnePoint K) (c : OnePoint K) ∞ ↔
      c = (a + b) / 2 := by
  rw [isHarmonicQuadruple_coe_infty_iff_midpoint hab, eq_div_iff (NeZero.ne (2 : K)), mul_comm]

end AnharmonicAndHarmonic

section HarmonicPGL
variable {K : Type*} [Field K] [DecidableEq K]

/-- `PGL(2, K)`-invariance of `OnePoint.IsHarmonicQuadruple`. -/
theorem IsHarmonicQuadruple.pgl_smul {z₁ z₂ z₃ z₄ : OnePoint K}
    (h : IsHarmonicQuadruple z₁ z₂ z₃ z₄) (γ : PGL(2, K)) :
    IsHarmonicQuadruple (γ • z₁) (γ • z₂) (γ • z₃) (γ • z₄) := by
  refine ⟨(MulAction.injective γ).ne h.1, (MulAction.injective γ).ne h.2.1,
    (MulAction.injective γ).ne h.2.2.1, ?_⟩
  rw [crossRatio_pgl_smul, h.2.2.2]

end HarmonicPGL

/-! ### 5. Non-vacuity and separation witnesses over `ℚ` -/

/-- Non-vacuity witness over `ℚ`: `(∞, 0, 1, -1)` is a harmonic quadruple on `OnePoint ℚ`. -/
theorem isHarmonicQuadruple_infty_zero_one_neg_one_rat :
    IsHarmonicQuadruple ∞ ((0 : ℚ) : OnePoint ℚ) ((1 : ℚ) : OnePoint ℚ)
      ((-1 : ℚ) : OnePoint ℚ) :=
  (isHarmonicQuadruple_infty_zero_coe_iff (c := (1 : ℚ)) (d := (-1 : ℚ)) one_ne_zero).mpr rfl

/-- Non-vacuity witness over `ℚ`: `(0, 2, 1, ∞)` is a harmonic quadruple on `OnePoint ℚ`. -/
theorem isHarmonicQuadruple_zero_two_one_infty_rat :
    IsHarmonicQuadruple ((0 : ℚ) : OnePoint ℚ) ((2 : ℚ) : OnePoint ℚ) ((1 : ℚ) : OnePoint ℚ) ∞ :=
  (isHarmonicQuadruple_coe_infty_iff_midpoint (by norm_num : (0 : ℚ) ≠ 2)).mpr (by norm_num)

/-- Negative separation witness over `ℚ`: `(∞, 0, 1, 2)` is not a harmonic quadruple on
`OnePoint ℚ`. -/
theorem not_isHarmonicQuadruple_infty_zero_one_two_rat :
    ¬ IsHarmonicQuadruple ∞ ((0 : ℚ) : OnePoint ℚ) ((1 : ℚ) : OnePoint ℚ)
      ((2 : ℚ) : OnePoint ℚ) := by
  rw [isHarmonicQuadruple_infty_zero_coe_iff (c := (1 : ℚ)) (d := (2 : ℚ)) one_ne_zero]
  norm_num

end OnePoint
