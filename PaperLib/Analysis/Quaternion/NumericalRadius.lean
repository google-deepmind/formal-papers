module

public import PaperLib.Analysis.Quaternion.HilbertModule

/-!
# Quaternionic Numerical Range, Numerical Radius, and Kittaneh Inequalities

This module defines the quaternionic numerical range `ContinuousLinearMap.quatNumericalRange` and
numerical radius `ContinuousLinearMap.quatNumericalRadius` for bounded operators on right
`ℍ`-Hilbert spaces, proves the self-adjoint and skew-adjoint operator-norm identities, establishes
Halmos's `1 / 2` equivalence and the sharp quaternionic Kittaneh inequalities via Cartesian
orthogonality in `ℍ`, transfers the theory to quaternionic matrices `Matrix n n ℍ` with operator
norm `Matrix.quatOpNorm`, and constructs explicit Toeplitz--Hausdorff non-convexity and Kittaneh
sharpness witnesses.

## Main declarations

* `ContinuousLinearMap.quatNumericalRange`, `ContinuousLinearMap.quatNumericalRadius`: the
  unit-sphere Hermitian Rayleigh image in `ℍ` and its supremum norm.
* `ContinuousLinearMap.quatNumericalRadius_eq_opNorm_of_isSelfAdjoint`,
  `ContinuousLinearMap.quatNumericalRadius_eq_opNorm_of_adjoint_eq_neg`: exact equality
  `T.quatNumericalRadius = ‖T‖` for self-adjoint operators and right `ℍ`-linear skew-adjoint
  operators.
* `ContinuousLinearMap.half_opNorm_le_quatNumericalRadius`,
  `ContinuousLinearMap.quatNumericalRadius_eq_zero_iff`: Halmos's `1 / 2` lower bound and
  faithfulness of the quaternionic numerical radius on right `ℍ`-linear operators.
* `ContinuousLinearMap.half_sqrt_norm_adjoint_comp_add_le_quatNumericalRadius`,
  `ContinuousLinearMap.quatNumericalRadius_le_inv_sqrt_two_mul_sqrt_norm_adjoint_comp_add`,
  `ContinuousLinearMap.kittaneh_quatNumericalRadius_norm_chain`,
  `ContinuousLinearMap.inv_two_mul_sqrt_two_mul_sqrt_norm_adjoint_comp_add_le_quatNumericalRadius`:
  quaternionic Kittaneh two-sided inequalities bounding `T.quatNumericalRadius` in terms of
  `‖T† ∘L T + T ∘L T†‖`.
* `Matrix.quatNumericalRange`, `Matrix.quatNumericalRadius`, `Matrix.quatOpNorm`,
  `Matrix.quatAnticommutator`: matrix numerical range, numerical radius, induced `ℓ²` operator
  norm, anticommutator, and matrix Kittaneh bounds.
* `Matrix.not_convex_quatNumericalRange_diag_imI_fin_one`,
  `Matrix.not_convex_quatNumericalRange_fin_two`,
  `ContinuousLinearMap.not_convex_quatNumericalRange_fin_one`,
  `Matrix.exists_quatNumericalRadius_eq_kittaneh_upper_fin_two`: failure of Toeplitz--Hausdorff
  convexity over `ℍ` in dimensions `1` and `2`, and sharpness of the upper Kittaneh constant
  `1 / √2` on `Matrix (Fin 2) (Fin 2) ℍ`.

## References

* K. Mahesh Krishna, *Quaternionic Kittaneh Numerical Radius Inequalities*, arXiv:2608.00020
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Metric MulOpposite Quaternion Set
open scoped InnerProduct InnerProductSpace Matrix Quaternion RightActions

/-! ### Operator-level quaternionic numerical range and numerical radius -/

namespace ContinuousLinearMap

section Basic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Module ℍᵐᵒᵖ E]

/-- The **quaternionic numerical range** of `T : E →L[ℝ] E`, defined as the set of Hermitian
Rayleigh quotients `Quaternion.hermitianInner x (T x)` as `x` ranges over the unit sphere of `E`. -/
def quatNumericalRange (T : E →L[ℝ] E) : Set ℍ :=
  (fun x : E ↦ Quaternion.hermitianInner x (T x)) '' Metric.sphere (0 : E) 1

/-- Definitional unfolding of `ContinuousLinearMap.quatNumericalRange`. -/
theorem quatNumericalRange_def (T : E →L[ℝ] E) :
    T.quatNumericalRange =
      (fun x : E ↦ Quaternion.hermitianInner x (T x)) '' Metric.sphere (0 : E) 1 :=
  rfl

@[simp, grind =]
theorem mem_quatNumericalRange_iff (T : E →L[ℝ] E) (q : ℍ) :
    q ∈ T.quatNumericalRange ↔ ∃ x : E, ‖x‖ = 1 ∧ Quaternion.hermitianInner x (T x) = q := by
  simp [quatNumericalRange]

/-- For every unit vector `x : E`, `Quaternion.hermitianInner x (T x)` belongs to
`T.quatNumericalRange`. -/
theorem hermitianInner_mem_quatNumericalRange (T : E →L[ℝ] E) {x : E} (hx : ‖x‖ = 1) :
    Quaternion.hermitianInner x (T x) ∈ T.quatNumericalRange :=
  (mem_quatNumericalRange_iff T _).2 ⟨x, hx, rfl⟩

/-- The **quaternionic numerical radius** of `T : E →L[ℝ] E`, defined as the supremum of `‖q‖`
over `q ∈ T.quatNumericalRange` (equal to `0` on the zero space where the unit sphere is empty). -/
noncomputable def quatNumericalRadius (T : E →L[ℝ] E) : ℝ :=
  sSup (norm '' T.quatNumericalRange)

/-- Definitional unfolding of `ContinuousLinearMap.quatNumericalRadius`. -/
theorem quatNumericalRadius_def (T : E →L[ℝ] E) :
    T.quatNumericalRadius = sSup (norm '' T.quatNumericalRange) :=
  rfl

/-- The quaternionic numerical radius is always nonnegative. -/
theorem quatNumericalRadius_nonneg (T : E →L[ℝ] E) : 0 ≤ T.quatNumericalRadius := by
  rw [quatNumericalRadius_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨q, _, rfl⟩
  exact norm_nonneg q

@[simp, grind =]
theorem quatNumericalRadius_zero : (0 : E →L[ℝ] E).quatNumericalRadius = 0 := by
  refine le_antisymm ?_ (quatNumericalRadius_nonneg 0)
  rw [quatNumericalRadius_def]
  refine Real.sSup_le ?_ le_rfl
  rintro _ ⟨q, ⟨x, _, rfl⟩, rfl⟩
  simp

@[simp, grind =]
theorem quatNumericalRadius_neg (T : E →L[ℝ] E) :
    (-T).quatNumericalRadius = T.quatNumericalRadius := by
  rw [quatNumericalRadius_def, quatNumericalRadius_def]
  congr 1
  ext r
  simp only [mem_image, mem_quatNumericalRange_iff, neg_apply, Quaternion.hermitianInner_neg_right]
  constructor
  · rintro ⟨q, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨Quaternion.hermitianInner x (T x), ⟨x, hx, rfl⟩, (norm_neg _).symm⟩
  · rintro ⟨q, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨-Quaternion.hermitianInner x (T x), ⟨x, hx, rfl⟩, norm_neg _⟩

end Basic

section NormSMul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Module ℍᵐᵒᵖ E]
  [IsScalarTower ℝ ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E]

/-- Norms of elements of `T.quatNumericalRange` are bounded above by `‖T‖`. -/
theorem bddAbove_norm_image_quatNumericalRange (T : E →L[ℝ] E) :
    BddAbove (norm '' T.quatNumericalRange) := by
  refine ⟨‖T‖, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨x, hx, rfl⟩ := (mem_quatNumericalRange_iff T q).1 hq
  calc
    ‖Quaternion.hermitianInner x (T x)‖ ≤ ‖x‖ * ‖T x‖ := Quaternion.norm_hermitianInner_le x (T x)
    _ ≤ 1 * (‖T‖ * 1) := by
      rw [hx]
      gcongr
      simpa [hx] using T.le_opNorm x
    _ = ‖T‖ := by ring

/-- For any unit vector `x`, `‖Quaternion.hermitianInner x (T x)‖ ≤ T.quatNumericalRadius`. -/
theorem norm_hermitianInner_le_quatNumericalRadius (T : E →L[ℝ] E) {x : E} (hx : ‖x‖ = 1) :
    ‖Quaternion.hermitianInner x (T x)‖ ≤ T.quatNumericalRadius :=
  le_csSup (bddAbove_norm_image_quatNumericalRange T)
    ⟨Quaternion.hermitianInner x (T x), hermitianInner_mem_quatNumericalRange T hx, rfl⟩

/-- Homogeneous quadratic bound: for every `x : E`,
`‖Quaternion.hermitianInner x (T x)‖ ≤ T.quatNumericalRadius * ‖x‖ ^ 2`. -/
theorem norm_hermitianInner_le_quatNumericalRadius_mul_norm_sq (T : E →L[ℝ] E) (x : E) :
    ‖Quaternion.hermitianInner x (T x)‖ ≤ T.quatNumericalRadius * ‖x‖ ^ 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  let u : E := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnx.le), inv_mul_cancel₀ hnx.ne']
  have hle := norm_hermitianInner_le_quatNumericalRadius T hu
  simp only [u, map_smul, Quaternion.hermitianInner_smul_real_left,
    Quaternion.hermitianInner_smul_real_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hnx.le)] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖x‖)
  calc
    ‖Quaternion.hermitianInner x (T x)‖ =
        (‖x‖⁻¹ * (‖x‖⁻¹ * ‖Quaternion.hermitianInner x (T x)‖)) * ‖x‖ ^ 2 := by
      field_simp [hnx.ne']
    _ ≤ T.quatNumericalRadius * ‖x‖ ^ 2 := hmul

/-- The quaternionic numerical radius never exceeds the operator norm:
`T.quatNumericalRadius ≤ ‖T‖`. -/
theorem quatNumericalRadius_le_opNorm (T : E →L[ℝ] E) : T.quatNumericalRadius ≤ ‖T‖ := by
  rw [quatNumericalRadius_def]
  refine Real.sSup_le ?_ (norm_nonneg T)
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨x, hx, rfl⟩ := (mem_quatNumericalRange_iff T q).1 hq
  calc
    ‖Quaternion.hermitianInner x (T x)‖ ≤ ‖x‖ * ‖T x‖ := Quaternion.norm_hermitianInner_le x (T x)
    _ ≤ 1 * (‖T‖ * 1) := by
      rw [hx]
      gcongr
      simpa [hx] using T.le_opNorm x
    _ = ‖T‖ := by ring

/-- Upper-bound characterization of `T.quatNumericalRadius` for `0 ≤ M`. -/
theorem quatNumericalRadius_le_iff (T : E →L[ℝ] E) {M : ℝ} (hM : 0 ≤ M) :
    T.quatNumericalRadius ≤ M ↔
      ∀ x : E, ‖x‖ = 1 → ‖Quaternion.hermitianInner x (T x)‖ ≤ M := by
  constructor
  · intro h x hx
    exact (norm_hermitianInner_le_quatNumericalRadius T hx).trans h
  · intro h
    rw [quatNumericalRadius_def]
    refine Real.sSup_le ?_ hM
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (mem_quatNumericalRange_iff T q).1 hq
    exact h x hx

/-- Triangle inequality (subadditivity) for `quatNumericalRadius`. -/
theorem quatNumericalRadius_add_le (S T : E →L[ℝ] E) :
    (S + T).quatNumericalRadius ≤ S.quatNumericalRadius + T.quatNumericalRadius := by
  rw [quatNumericalRadius_le_iff _ (add_nonneg (quatNumericalRadius_nonneg S)
    (quatNumericalRadius_nonneg T))]
  intro x hx
  rw [add_apply, Quaternion.hermitianInner_add_right]
  exact (norm_add_le _ _).trans (add_le_add (norm_hermitianInner_le_quatNumericalRadius S hx)
    (norm_hermitianInner_le_quatNumericalRadius T hx))

/-- Absolute real homogeneity of `quatNumericalRadius`:
`(r • T).quatNumericalRadius = |r| * T.quatNumericalRadius`. -/
theorem quatNumericalRadius_smul_real (r : ℝ) (T : E →L[ℝ] E) :
    (r • T).quatNumericalRadius = |r| * T.quatNumericalRadius := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  refine le_antisymm ?_ ?_
  · rw [quatNumericalRadius_le_iff _ (mul_nonneg (abs_nonneg r) (quatNumericalRadius_nonneg T))]
    intro x hx
    rw [smul_apply, Quaternion.hermitianInner_smul_real_right, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_hermitianInner_le_quatNumericalRadius T hx) (abs_nonneg r)
  · have hinv : T.quatNumericalRadius ≤ |r|⁻¹ * (r • T).quatNumericalRadius := by
      rw [quatNumericalRadius_le_iff _ (mul_nonneg (inv_nonneg.2 (abs_nonneg r))
        (quatNumericalRadius_nonneg _))]
      intro x hx
      have h := norm_hermitianInner_le_quatNumericalRadius (r • T) hx
      rw [smul_apply, Quaternion.hermitianInner_smul_real_right, norm_smul, Real.norm_eq_abs] at h
      have habs : 0 < |r| := abs_pos.2 hr
      exact (le_inv_mul_iff₀ habs).2 h
    have habs : 0 < |r| := abs_pos.2 hr
    exact (le_inv_mul_iff₀ habs).1 hinv

end NormSMul

section Complete

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Module ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E]

private lemma quatNumericalRadius_adjoint_le (T : E →L[ℝ] E) :
    (T†).quatNumericalRadius ≤ T.quatNumericalRadius := by
  rw [quatNumericalRadius_le_iff _ (quatNumericalRadius_nonneg T)]
  intro x hx
  set h : ℍ := Quaternion.hermitianInner x ((T†) x)
  rcases eq_or_ne h 0 with hh0 | hh
  · simp [hh0, quatNumericalRadius_nonneg]
  have hnh : 0 < ‖h‖ := norm_pos_iff.2 hh
  let q : ℍ := ‖h‖⁻¹ • h
  have hq : ‖q‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnh.le), inv_mul_cancel₀ hnh.ne']
  let y : E := x <• q
  have hy : ‖y‖ = 1 := by
    rw [norm_smul, norm_op, hq, hx, mul_one]
  have hxy : y <• star q = x := by
    simp only [y, smul_smul, ← op_mul, self_mul_star, normSq_eq_norm_mul_self, hq, mul_one,
      Quaternion.coe_one, op_one, one_smul]
  have hpair : ‖h‖ = ⟪y <• star q, T y⟫_ℝ := by
    calc
      ‖h‖ = ‖h‖⁻¹ * ‖h‖ ^ 2 := by field_simp [hnh.ne']
      _ = ⟪q, h⟫_ℝ := by
        simp only [q, real_inner_smul_left, Quaternion.inner_self, normSq_eq_norm_mul_self, sq]
      _ = ⟪x <• q, (T†) x⟫_ℝ := Quaternion.inner_hermitianInner_right x ((T†) x) q
      _ = ⟪T y, y <• star q⟫_ℝ := by rw [adjoint_inner_right, hxy]
      _ = ⟪y <• star q, T y⟫_ℝ := real_inner_comm _ _
  calc
    ‖h‖ = ⟪star q, Quaternion.hermitianInner y (T y)⟫_ℝ := by
      rw [hpair, Quaternion.inner_hermitianInner_right]
    _ ≤ ‖star q‖ * ‖Quaternion.hermitianInner y (T y)‖ := real_inner_le_norm _ _
    _ = ‖Quaternion.hermitianInner y (T y)‖ := by rw [Quaternion.norm_star, hq, one_mul]
    _ ≤ T.quatNumericalRadius := norm_hermitianInner_le_quatNumericalRadius T hy

/-- Taking the Hilbert-space adjoint preserves the quaternionic numerical radius:
`(T†).quatNumericalRadius = T.quatNumericalRadius`. -/
@[simp, grind =]
theorem quatNumericalRadius_adjoint (T : E →L[ℝ] E) :
    (T†).quatNumericalRadius = T.quatNumericalRadius :=
  le_antisymm (quatNumericalRadius_adjoint_le T)
    (by simpa using quatNumericalRadius_adjoint_le (T†))

omit [Module ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] in
private lemma opNorm_le_of_isSelfAdjoint_bound {T : E →L[ℝ] E} (hT : IsSelfAdjoint T) {M : ℝ}
    (hM : 0 ≤ M) (hbound : ∀ u : E, ‖u‖ = 1 → |⟪u, T u⟫_ℝ| ≤ M) :
    ‖T‖ ≤ M := by
  have hadj : T† = T := by
    rw [← star_eq_adjoint]
    exact hT.star_eq
  have hquad : ∀ v : E, |⟪v, T v⟫_ℝ| ≤ M * ‖v‖ ^ 2 := by
    intro v
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
    let u : E := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnv.le), inv_mul_cancel₀ hnv.ne']
    have huM := hbound u hu
    simp only [u, map_smul, real_inner_smul_left, real_inner_smul_right, abs_mul,
      abs_of_nonneg (inv_nonneg.2 hnv.le)] at huM
    have hmul := mul_le_mul_of_nonneg_right huM (sq_nonneg ‖v‖)
    calc
      |⟪v, T v⟫_ℝ| = (‖v‖⁻¹ * (‖v‖⁻¹ * |⟪v, T v⟫_ℝ|)) * ‖v‖ ^ 2 := by field_simp [hnv.ne']
      _ ≤ M * ‖v‖ ^ 2 := hmul
  have hsymm : ∀ a b : E, ⟪a, T b⟫_ℝ = ⟪b, T a⟫_ℝ := fun a b ↦ by
    calc
      ⟪a, T b⟫_ℝ = ⟪(T†) a, b⟫_ℝ := (adjoint_inner_left T b a).symm
      _ = ⟪T a, b⟫_ℝ := by rw [hadj]
      _ = ⟪b, T a⟫_ℝ := real_inner_comm _ _
  have hpolar : ∀ a b : E, 4 * ⟪b, T a⟫_ℝ = ⟪a + b, T (a + b)⟫_ℝ - ⟪a - b, T (a - b)⟫_ℝ := by
    intro a b
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      hsymm a b]
    ring
  refine T.opNorm_le_bound hM fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rcases eq_or_ne (T x) 0 with hTx0 | hTx
  · rw [hTx0, norm_zero]
    exact mul_nonneg hM (norm_nonneg x)
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hnTx : 0 < ‖T x‖ := norm_pos_iff.2 hTx
  let y : E := (‖x‖ / ‖T x‖) • T x
  have hy_norm : ‖y‖ = ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hnx.le hnTx.le), div_mul_cancel₀ _ hnTx.ne']
  have hy_inner : ⟪y, T x⟫_ℝ = ‖x‖ * ‖T x‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq]
    field_simp [hnTx.ne']
  have hpar : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
    have hp := parallelogram_law_with_norm ℝ x y
    rw [hy_norm] at hp
    linarith
  have h4 : 4 * (‖x‖ * ‖T x‖) ≤ 4 * M * ‖x‖ ^ 2 := by
    calc
      4 * (‖x‖ * ‖T x‖) = |4 * ⟪y, T x⟫_ℝ| := by
        rw [hy_inner, abs_of_nonneg (by positivity)]
      _ = |⟪x + y, T (x + y)⟫_ℝ - ⟪x - y, T (x - y)⟫_ℝ| := by rw [hpolar x y]
      _ ≤ |⟪x + y, T (x + y)⟫_ℝ| + |⟪x - y, T (x - y)⟫_ℝ| := abs_sub _ _
      _ ≤ M * ‖x + y‖ ^ 2 + M * ‖x - y‖ ^ 2 := add_le_add (hquad (x + y)) (hquad (x - y))
      _ = M * (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) := by ring
      _ = 4 * M * ‖x‖ ^ 2 := by rw [hpar]; ring
  nlinarith

private lemma quat_norm_sq_eq_four_sq (q : ℍ) :
    ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']

/-- **Self-adjoint numerical radius identity**: if `T : E →L[ℝ] E` is self-adjoint (`T† = T`),
then `T.quatNumericalRadius = ‖T‖`. -/
theorem quatNumericalRadius_eq_opNorm_of_isSelfAdjoint {T : E →L[ℝ] E} (hT : IsSelfAdjoint T) :
    T.quatNumericalRadius = ‖T‖ := by
  refine le_antisymm (quatNumericalRadius_le_opNorm T) ?_
  refine opNorm_le_of_isSelfAdjoint_bound hT (quatNumericalRadius_nonneg T) fun u hu ↦ ?_
  have hre_le : |(Quaternion.hermitianInner u (T u)).re| ≤
      ‖Quaternion.hermitianInner u (T u)‖ := by
    set q := Quaternion.hermitianInner u (T u)
    have hsq : q.re ^ 2 ≤ ‖q‖ ^ 2 := by
      rw [quat_norm_sq_eq_four_sq]
      nlinarith
    exact abs_le.2 (abs_le_of_sq_le_sq' hsq (norm_nonneg q))
  calc
    |⟪u, T u⟫_ℝ| = |(Quaternion.hermitianInner u (T u)).re| := by simp
    _ ≤ ‖Quaternion.hermitianInner u (T u)‖ := hre_le
    _ ≤ T.quatNumericalRadius := norm_hermitianInner_le_quatNumericalRadius T hu

/-- **Skew-adjoint numerical radius identity**: if `T : E →L[ℝ] E` is right `ℍ`-linear and
skew-adjoint (`T† = -T`), then `T.quatNumericalRadius = ‖T‖`. -/
theorem quatNumericalRadius_eq_opNorm_of_adjoint_eq_neg {T : E →L[ℝ] E} (hT : T† = -T)
    (hlin : T.IsQuatRightLinear) :
    T.quatNumericalRadius = ‖T‖ := by
  refine le_antisymm (quatNumericalRadius_le_opNorm T) ?_
  have hi_norm : ‖(⟨0, 1, 0, 0⟩ : ℍ)‖ = 1 := by
    have hsq : ‖(⟨0, 1, 0, 0⟩ : ℍ)‖ ^ 2 = 1 ^ 2 := by
      rw [quat_norm_sq_eq_four_sq]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 hsq
  let Ri : E →L[ℝ] E :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ x <• (⟨0, 1, 0, 0⟩ : ℍ)
        map_add' := fun x y ↦ smul_add (op (⟨0, 1, 0, 0⟩ : ℍ)) x y
        map_smul' := fun r x ↦ by
          have hr1 : (r : ℍ) = r • (1 : ℍ) := by
            rw [← Quaternion.algebraMap_def, Algebra.algebraMap_eq_smul_one]
          have hr : (r • x : E) = x <• (r : ℍ) := by
            rw [hr1, op_smul, smul_assoc, op_one, one_smul]
          simp only [RingHom.id_apply]
          rw [hr, smul_smul, ← op_mul, Quaternion.coe_mul_eq_smul, op_smul, smul_assoc] }
      1 fun x ↦ by dsimp; rw [norm_smul, norm_op, hi_norm]
  have hRi_apply (x : E) : Ri x = x <• (⟨0, 1, 0, 0⟩ : ℍ) := rfl
  have hstar_i : star (⟨0, 1, 0, 0⟩ : ℍ) = -⟨0, 1, 0, 0⟩ := by ext <;> simp
  let S : E →L[ℝ] E := -(Ri ∘L T)
  have hS_sa : IsSelfAdjoint S := by
    rw [isSelfAdjoint_iff, star_eq_adjoint]
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
    calc
      ⟪(S†) x, y⟫_ℝ = ⟪x, S y⟫_ℝ := adjoint_inner_left S y x
      _ = -⟪x, T y <• (⟨0, 1, 0, 0⟩ : ℍ)⟫_ℝ := by simp [S, hRi_apply]
      _ = ⟪x <• (⟨0, 1, 0, 0⟩ : ℍ), T y⟫_ℝ := by
        rw [Quaternion.inner_op_smul_eq_inner_op_smul_star, hstar_i, op_neg, neg_smul,
          inner_neg_right]
      _ = -⟪T (x <• (⟨0, 1, 0, 0⟩ : ℍ)), y⟫_ℝ := by
        rw [← adjoint_inner_left, hT, neg_apply, inner_neg_left]
      _ = ⟪S x, y⟫_ℝ := by
        rw [hlin x (⟨0, 1, 0, 0⟩ : ℍ)]
        simp [S, hRi_apply]
  have hT_le_S : ‖T‖ ≤ ‖S‖ := by
    refine T.opNorm_le_bound (norm_nonneg S) fun x ↦ ?_
    have hSx : ‖S x‖ = ‖T x‖ := by
      simp only [S, neg_apply, comp_apply, hRi_apply, norm_neg, norm_smul, norm_op, hi_norm,
        one_mul]
    simpa [hSx] using S.le_opNorm x
  refine hT_le_S.trans (opNorm_le_of_isSelfAdjoint_bound hS_sa (quatNumericalRadius_nonneg T)
    fun u hu ↦ ?_)
  have hSu : ⟪u, S u⟫_ℝ = (Quaternion.hermitianInner u (T u)).imI := by
    simp only [S, neg_apply, comp_apply, hRi_apply, inner_neg_right]
    rw [Quaternion.imI_hermitianInner, Quaternion.inner_op_smul_eq_inner_op_smul_star, hstar_i,
      op_neg, neg_smul, inner_neg_right]
  have him_le : |(Quaternion.hermitianInner u (T u)).imI| ≤
      ‖Quaternion.hermitianInner u (T u)‖ := by
    set q := Quaternion.hermitianInner u (T u)
    have hsq : q.imI ^ 2 ≤ ‖q‖ ^ 2 := by
      rw [quat_norm_sq_eq_four_sq]
      nlinarith
    exact abs_le.2 (abs_le_of_sq_le_sq' hsq (norm_nonneg q))
  exact (hSu ▸ him_le).trans (norm_hermitianInner_le_quatNumericalRadius T hu)

/-! ### Cartesian decomposition, Halmos bound, and Kittaneh inequalities -/

private lemma hermitianInner_cartesian_pythagoras {T : E →L[ℝ] E} (hT : T.IsQuatRightLinear)
    (x : E) :
    let B : E →L[ℝ] E := (1 / 2 : ℝ) • (T + T†)
    let C : E →L[ℝ] E := (1 / 2 : ℝ) • (T - T†)
    ‖Quaternion.hermitianInner x (T x)‖ ^ 2 =
      ‖Quaternion.hermitianInner x (B x)‖ ^ 2 + ‖Quaternion.hermitianInner x (C x)‖ ^ 2 := by
  intro B C
  have hB_adj : B† = B := by
    simp [B, map_add, add_comm]
  have hC_adj : C† = -C := by
    ext v
    simp [C, sub_eq_add_neg, add_comm]
  have hB_lin : B.IsQuatRightLinear := (hT.add hT.adjoint).smul (1 / 2 : ℝ)
  have hC_lin : C.IsQuatRightLinear := (hT.sub hT.adjoint).smul (1 / 2 : ℝ)
  have hsum : B x + C x = T x := by
    simp only [B, C, smul_apply, add_apply, sub_apply]
    module
  set b : ℍ := Quaternion.hermitianInner x (B x)
  set c : ℍ := Quaternion.hermitianInner x (C x)
  have hb_star : star b = b := by
    rw [Quaternion.star_hermitianInner, hB_lin.hermitianInner_adjoint_right, hB_adj]
  have hc_star : star c = -c := by
    rw [Quaternion.star_hermitianInner, hC_lin.hermitianInner_adjoint_right, hC_adj, neg_apply,
      Quaternion.hermitianInner_neg_right]
  have hb_imI : b.imI = 0 := by
    have := congrArg QuaternionAlgebra.imI hb_star; simp at this; linarith
  have hb_imJ : b.imJ = 0 := by
    have := congrArg QuaternionAlgebra.imJ hb_star; simp at this; linarith
  have hb_imK : b.imK = 0 := by
    have := congrArg QuaternionAlgebra.imK hb_star; simp at this; linarith
  have hc_re : c.re = 0 := by
    have := congrArg QuaternionAlgebra.re hc_star; simp at this; linarith
  have hT_eq : Quaternion.hermitianInner x (T x) = b + c := by
    rw [← hsum, Quaternion.hermitianInner_add_right]
  rw [hT_eq, quat_norm_sq_eq_four_sq (b + c), quat_norm_sq_eq_four_sq b, quat_norm_sq_eq_four_sq c]
  simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
    hb_imI, hb_imJ, hb_imK, hc_re]
  ring

private lemma cartesian_norm_le_quatNumericalRadius {T : E →L[ℝ] E} (hT : T.IsQuatRightLinear) :
    ‖(1 / 2 : ℝ) • (T + T†)‖ ≤ T.quatNumericalRadius ∧
      ‖(1 / 2 : ℝ) • (T - T†)‖ ≤ T.quatNumericalRadius := by
  set B : E →L[ℝ] E := (1 / 2 : ℝ) • (T + T†)
  set C : E →L[ℝ] E := (1 / 2 : ℝ) • (T - T†)
  have hB_sa : IsSelfAdjoint B := by
    rw [isSelfAdjoint_iff, star_eq_adjoint]
    simp [B, map_add, add_comm]
  have hC_adj : C† = -C := by
    ext v
    simp [C, sub_eq_add_neg, add_comm]
  have hC_lin : C.IsQuatRightLinear := (hT.sub hT.adjoint).smul (1 / 2 : ℝ)
  have hBw : B.quatNumericalRadius ≤ T.quatNumericalRadius := by
    rw [quatNumericalRadius_le_iff _ (quatNumericalRadius_nonneg T)]
    intro x hx
    have hpyth := hermitianInner_cartesian_pythagoras hT x
    have hle : ‖Quaternion.hermitianInner x (B x)‖ ^ 2 ≤
        ‖Quaternion.hermitianInner x (T x)‖ ^ 2 := by
      linarith [sq_nonneg ‖Quaternion.hermitianInner x (C x)‖]
    exact (le_of_sq_le_sq hle (norm_nonneg _)).trans
      (norm_hermitianInner_le_quatNumericalRadius T hx)
  have hCw : C.quatNumericalRadius ≤ T.quatNumericalRadius := by
    rw [quatNumericalRadius_le_iff _ (quatNumericalRadius_nonneg T)]
    intro x hx
    have hpyth := hermitianInner_cartesian_pythagoras hT x
    have hle : ‖Quaternion.hermitianInner x (C x)‖ ^ 2 ≤
        ‖Quaternion.hermitianInner x (T x)‖ ^ 2 := by
      linarith [sq_nonneg ‖Quaternion.hermitianInner x (B x)‖]
    exact (le_of_sq_le_sq hle (norm_nonneg _)).trans
      (norm_hermitianInner_le_quatNumericalRadius T hx)
  exact ⟨(quatNumericalRadius_eq_opNorm_of_isSelfAdjoint hB_sa) ▸ hBw,
    (quatNumericalRadius_eq_opNorm_of_adjoint_eq_neg hC_adj hC_lin) ▸ hCw⟩

omit [Module ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] in
private lemma cartesian_squares_sum_eq (T : E →L[ℝ] E) :
    let B : E →L[ℝ] E := (1 / 2 : ℝ) • (T + T†)
    let C : E →L[ℝ] E := (1 / 2 : ℝ) • (T - T†)
    (2 : ℝ) • (B† ∘L B + C† ∘L C) = T† ∘L T + T ∘L T† := by
  intro B C
  have hB_adj : B† = B := by simp [B, map_add, add_comm]
  have hC_adj : C† = -C := by ext v; simp [C, sub_eq_add_neg, add_comm]
  ext x
  simp only [hB_adj, hC_adj, B, C, smul_apply, add_apply, sub_apply, neg_apply, comp_apply,
    map_smul, map_add, map_sub]
  module

/-- **Halmos bound for right `ℍ`-linear operators**: `(1 / 2) * ‖T‖ ≤ T.quatNumericalRadius`. -/
theorem half_opNorm_le_quatNumericalRadius {T : E →L[ℝ] E} (hT : T.IsQuatRightLinear) :
    (1 / 2 : ℝ) * ‖T‖ ≤ T.quatNumericalRadius := by
  obtain ⟨hB, hC⟩ := cartesian_norm_le_quatNumericalRadius hT
  have hsum : T = (1 / 2 : ℝ) • (T + T†) + (1 / 2 : ℝ) • (T - T†) := by
    ext x
    simp only [add_apply, smul_apply, sub_apply]
    module
  have hnorm : ‖T‖ ≤ ‖(1 / 2 : ℝ) • (T + T†)‖ + ‖(1 / 2 : ℝ) • (T - T†)‖ := by
    conv_lhs => rw [hsum]
    exact norm_add_le _ _
  linarith

/-- Faithfulness of `quatNumericalRadius` on right `ℍ`-linear operators:
`T.quatNumericalRadius = 0 ↔ T = 0`. -/
theorem quatNumericalRadius_eq_zero_iff {T : E →L[ℝ] E} (hT : T.IsQuatRightLinear) :
    T.quatNumericalRadius = 0 ↔ T = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
  have hle := half_opNorm_le_quatNumericalRadius hT
  rw [h0] at hle
  have hnorm0 : ‖T‖ = 0 := le_antisymm (by linarith) (norm_nonneg T)
  exact norm_eq_zero.1 hnorm0

/-- **Sharp lower quaternionic Kittaneh inequality**: for every right `ℍ`-linear bounded operator
`T : E →L[ℝ] E`, `(1 / 2) * √‖T† ∘L T + T ∘L T†‖ ≤ T.quatNumericalRadius`. -/
theorem half_sqrt_norm_adjoint_comp_add_le_quatNumericalRadius {T : E →L[ℝ] E}
    (hT : T.IsQuatRightLinear) :
    (1 / 2 : ℝ) * Real.sqrt ‖T† ∘L T + T ∘L T†‖ ≤ T.quatNumericalRadius := by
  set B : E →L[ℝ] E := (1 / 2 : ℝ) • (T + T†)
  set C : E →L[ℝ] E := (1 / 2 : ℝ) • (T - T†)
  obtain ⟨hB, hC⟩ := cartesian_norm_le_quatNumericalRadius hT
  have hB_adj : B† = B := by simp [B, map_add, add_comm]
  have hC_adj : C† = -C := by ext v; simp [C, sub_eq_add_neg, add_comm]
  have hBB : ‖B† ∘L B‖ ≤ ‖B‖ ^ 2 := by
    rw [hB_adj, sq]
    exact opNorm_comp_le B B
  have hCC : ‖C† ∘L C‖ ≤ ‖C‖ ^ 2 := by
    rw [hC_adj, neg_comp, norm_neg, sq]
    exact opNorm_comp_le C C
  have hnorm : ‖T† ∘L T + T ∘L T†‖ ≤ 4 * T.quatNumericalRadius ^ 2 := by
    calc
      ‖T† ∘L T + T ∘L T†‖ = ‖(2 : ℝ) • (B† ∘L B + C† ∘L C)‖ := by
        rw [← cartesian_squares_sum_eq T]
      _ = 2 * ‖B† ∘L B + C† ∘L C‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ ≤ 2 * (‖B† ∘L B‖ + ‖C† ∘L C‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ ≤ 2 * (‖B‖ ^ 2 + ‖C‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hBB hCC) (by norm_num)
      _ ≤ 2 * (T.quatNumericalRadius ^ 2 + T.quatNumericalRadius ^ 2) := by
        gcongr
      _ = 4 * T.quatNumericalRadius ^ 2 := by ring
  have hsqrt : Real.sqrt ‖T† ∘L T + T ∘L T†‖ ≤ 2 * T.quatNumericalRadius := by
    calc
      Real.sqrt ‖T† ∘L T + T ∘L T†‖ ≤ Real.sqrt ((2 * T.quatNumericalRadius) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        linarith
      _ = 2 * T.quatNumericalRadius :=
        Real.sqrt_sq (mul_nonneg (by norm_num) (quatNumericalRadius_nonneg T))
  linarith

/-- **Sharp upper quaternionic Kittaneh inequality**: for every right `ℍ`-linear bounded operator
`T : E →L[ℝ] E`, `T.quatNumericalRadius ≤ (1 / √2) * √‖T† ∘L T + T ∘L T†‖`. -/
theorem quatNumericalRadius_le_inv_sqrt_two_mul_sqrt_norm_adjoint_comp_add {T : E →L[ℝ] E}
    (hT : T.IsQuatRightLinear) :
    T.quatNumericalRadius ≤ (1 / Real.sqrt 2) * Real.sqrt ‖T† ∘L T + T ∘L T†‖ := by
  have hrhs_nonneg : 0 ≤ (1 / Real.sqrt 2) * Real.sqrt ‖T† ∘L T + T ∘L T†‖ := by positivity
  rw [quatNumericalRadius_le_iff _ hrhs_nonneg]
  intro x hx
  set B : E →L[ℝ] E := (1 / 2 : ℝ) • (T + T†)
  set C : E →L[ℝ] E := (1 / 2 : ℝ) • (T - T†)
  have hpyth := hermitianInner_cartesian_pythagoras hT x
  have hBx : ‖Quaternion.hermitianInner x (B x)‖ ^ 2 ≤ ⟪x, (B† ∘L B) x⟫_ℝ := by
    calc
      ‖Quaternion.hermitianInner x (B x)‖ ^ 2 ≤ (‖x‖ * ‖B x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (Quaternion.norm_hermitianInner_le x (B x)) 2
      _ = ‖B x‖ ^ 2 := by rw [hx, one_mul]
      _ = ⟪B x, B x⟫_ℝ := (real_inner_self_eq_norm_sq (B x)).symm
      _ = ⟪x, (B† ∘L B) x⟫_ℝ := by rw [comp_apply, adjoint_inner_right]
  have hCx : ‖Quaternion.hermitianInner x (C x)‖ ^ 2 ≤ ⟪x, (C† ∘L C) x⟫_ℝ := by
    calc
      ‖Quaternion.hermitianInner x (C x)‖ ^ 2 ≤ (‖x‖ * ‖C x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (Quaternion.norm_hermitianInner_le x (C x)) 2
      _ = ‖C x‖ ^ 2 := by rw [hx, one_mul]
      _ = ⟪C x, C x⟫_ℝ := (real_inner_self_eq_norm_sq (C x)).symm
      _ = ⟪x, (C† ∘L C) x⟫_ℝ := by rw [comp_apply, adjoint_inner_right]
  have h2sum : 2 * (⟪x, (B† ∘L B) x⟫_ℝ + ⟪x, (C† ∘L C) x⟫_ℝ) =
      ⟪x, (T† ∘L T + T ∘L T†) x⟫_ℝ := by
    rw [← inner_add_right, ← add_apply, ← real_inner_smul_right, ← smul_apply,
      cartesian_squares_sum_eq T]
  have hsq : ‖Quaternion.hermitianInner x (T x)‖ ^ 2 ≤
      ((1 / Real.sqrt 2) * Real.sqrt ‖T† ∘L T + T ∘L T†‖) ^ 2 := by
    have hinner_le : ⟪x, (T† ∘L T + T ∘L T†) x⟫_ℝ ≤ ‖T† ∘L T + T ∘L T†‖ := by
      calc
        ⟪x, (T† ∘L T + T ∘L T†) x⟫_ℝ ≤ ‖x‖ * ‖(T† ∘L T + T ∘L T†) x‖ :=
          real_inner_le_norm _ _
        _ ≤ 1 * (‖T† ∘L T + T ∘L T†‖ * 1) := by
          rw [hx]
          gcongr
          simpa [hx] using (T† ∘L T + T ∘L T†).le_opNorm x
        _ = ‖T† ∘L T + T ∘L T†‖ := by ring
    have hrhs_sq : ((1 / Real.sqrt 2) * Real.sqrt ‖T† ∘L T + T ∘L T†‖) ^ 2 =
        (1 / 2 : ℝ) * ‖T† ∘L T + T ∘L T†‖ := by
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (norm_nonneg _)]
    rw [hrhs_sq, hpyth]
    linarith
  exact le_of_sq_le_sq hsq hrhs_nonneg

/-- Combined two-sided quaternionic Kittaneh inequality chain for right `ℍ`-linear operators. -/
theorem kittaneh_quatNumericalRadius_norm_chain {T : E →L[ℝ] E} (hT : T.IsQuatRightLinear) :
    (1 / 2 : ℝ) * Real.sqrt ‖T† ∘L T + T ∘L T†‖ ≤ T.quatNumericalRadius ∧
      T.quatNumericalRadius ≤ (1 / Real.sqrt 2) * Real.sqrt ‖T† ∘L T + T ∘L T†‖ :=
  ⟨half_sqrt_norm_adjoint_comp_add_le_quatNumericalRadius hT,
    quatNumericalRadius_le_inv_sqrt_two_mul_sqrt_norm_adjoint_comp_add hT⟩

/-- Corollary lower bound with constant `1 / (2 * √2)` (implied by the sharper `1 / 2` bound). -/
theorem inv_two_mul_sqrt_two_mul_sqrt_norm_adjoint_comp_add_le_quatNumericalRadius
    {T : E →L[ℝ] E} (hT : T.IsQuatRightLinear) :
    (1 / (2 * Real.sqrt 2)) * Real.sqrt ‖T† ∘L T + T ∘L T†‖ ≤ T.quatNumericalRadius := by
  refine (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)).trans
    (half_sqrt_norm_adjoint_comp_add_le_quatNumericalRadius hT)
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hpos : (0 : ℝ) < 2 := by norm_num
  exact one_div_le_one_div_of_le hpos (by linarith)

end Complete

end ContinuousLinearMap

/-! ### Matrix-level numerical range, numerical radius, operator norm, and Kittaneh bounds -/

namespace Matrix

section MatrixAPI

variable {n : Type*} [Fintype n]

/-- The **quaternionic numerical range** of `A : Matrix n n ℍ`, realized via `A.toQuatCLM` on
`PiLp 2 (fun _ : n ↦ ℍ)`. -/
noncomputable def quatNumericalRange (A : Matrix n n ℍ) : Set ℍ := A.toQuatCLM.quatNumericalRange

/-- Definitional unfolding of `Matrix.quatNumericalRange`. -/
theorem quatNumericalRange_def (A : Matrix n n ℍ) :
    A.quatNumericalRange = A.toQuatCLM.quatNumericalRange := rfl

@[simp, grind =]
theorem quatNumericalRange_toQuatCLM (A : Matrix n n ℍ) :
    A.toQuatCLM.quatNumericalRange = A.quatNumericalRange := rfl

/-- The **quaternionic numerical radius** of `A : Matrix n n ℍ`. -/
noncomputable def quatNumericalRadius (A : Matrix n n ℍ) : ℝ := sSup (norm '' A.quatNumericalRange)

/-- Definitional unfolding of `Matrix.quatNumericalRadius`. -/
theorem quatNumericalRadius_def (A : Matrix n n ℍ) :
    A.quatNumericalRadius = sSup (norm '' A.quatNumericalRange) := rfl

@[simp, grind =]
theorem quatNumericalRadius_toQuatCLM (A : Matrix n n ℍ) :
    A.toQuatCLM.quatNumericalRadius = A.quatNumericalRadius := rfl

/-- The induced Euclidean (`ℓ²`) **operator norm** `‖A.toQuatCLM‖` of `A : Matrix n n ℍ` acting
on `PiLp 2 (fun _ : n ↦ ℍ)`. -/
noncomputable def quatOpNorm (A : Matrix n n ℍ) : ℝ := ‖A.toQuatCLM‖

/-- Definitional unfolding of `Matrix.quatOpNorm`. -/
theorem quatOpNorm_def (A : Matrix n n ℍ) : A.quatOpNorm = ‖A.toQuatCLM‖ := rfl

/-- Nonnegativity of `Matrix.quatOpNorm`. -/
theorem quatOpNorm_nonneg (A : Matrix n n ℍ) : 0 ≤ A.quatOpNorm := norm_nonneg A.toQuatCLM

@[simp, grind =]
theorem quatOpNorm_zero : (0 : Matrix n n ℍ).quatOpNorm = 0 := by simp [quatOpNorm_def]

/-- On any finite index type `n`, `(1 : Matrix n n ℍ).quatOpNorm ≤ 1`. -/
theorem quatOpNorm_one_le [DecidableEq n] : (1 : Matrix n n ℍ).quatOpNorm ≤ 1 := by
  rw [quatOpNorm_def, toQuatCLM_one]; exact ContinuousLinearMap.norm_id_le

@[simp, grind =]
theorem quatOpNorm_one [DecidableEq n] [Nonempty n] : (1 : Matrix n n ℍ).quatOpNorm = 1 := by
  rw [quatOpNorm_def, toQuatCLM_one]
  have : Nontrivial (PiLp 2 fun _ : n ↦ ℍ) := by
    obtain ⟨i₀⟩ := ‹Nonempty n›
    refine ⟨0, WithLp.toLp 2 (Pi.single i₀ 1), fun h ↦ ?_⟩
    have h0 := congrFun (congrArg WithLp.ofLp h) i₀
    simp at h0
  exact ContinuousLinearMap.norm_id

/-- Submultiplicativity of `Matrix.quatOpNorm`. -/
theorem quatOpNorm_mul_le (A B : Matrix n n ℍ) :
    (A * B).quatOpNorm ≤ A.quatOpNorm * B.quatOpNorm := by
  rw [quatOpNorm_def, quatOpNorm_def, quatOpNorm_def, toQuatCLM_mul]
  exact ContinuousLinearMap.opNorm_comp_le A.toQuatCLM B.toQuatCLM

@[simp, grind =]
theorem quatOpNorm_conjTranspose (A : Matrix n n ℍ) :
    (Aᴴ).quatOpNorm = A.quatOpNorm := by
  rw [quatOpNorm_def, quatOpNorm_def, ← adjoint_toQuatCLM,
    ContinuousLinearMap.adjoint.isometry.norm_map_of_map_zero
      (ContinuousLinearMap.adjoint.map_zero)]

/-- Every matrix entry is bounded in norm by `A.quatOpNorm`. -/
theorem norm_apply_le_quatOpNorm (A : Matrix n n ℍ) (i j : n) :
    ‖A i j‖ ≤ A.quatOpNorm := by
  classical
  let ej : PiLp 2 (fun _ : n ↦ ℍ) := WithLp.toLp 2 (Pi.single j 1)
  have hej : ‖ej‖ = 1 := by
    have hsq : ‖ej‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single j]
      · simp [ej]
      · intro k _ hkj
        simp [ej, hkj]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    nlinarith [norm_nonneg ej]
  calc
    ‖A i j‖ = ‖(A.toQuatCLM ej) i‖ := by simp [ej, toQuatCLM_apply]
    _ ≤ ‖A.toQuatCLM ej‖ := PiLp.norm_apply_le (A.toQuatCLM ej) i
    _ ≤ ‖A.toQuatCLM‖ * ‖ej‖ := A.toQuatCLM.le_opNorm ej
    _ = A.quatOpNorm := by rw [hej, mul_one, quatOpNorm_def]

/-- The **Jordan anticommutator** `A * B + B * A` of two `n × n` quaternionic matrices. -/
def quatAnticommutator (A B : Matrix n n ℍ) : Matrix n n ℍ :=
  A * B + B * A

/-- Definitional unfolding of `Matrix.quatAnticommutator`. -/
theorem quatAnticommutator_def (A B : Matrix n n ℍ) :
    quatAnticommutator A B = A * B + B * A :=
  rfl

/-- Symmetry of `Matrix.quatAnticommutator`. -/
theorem quatAnticommutator_comm (A B : Matrix n n ℍ) :
    quatAnticommutator A B = quatAnticommutator B A :=
  add_comm (A * B) (B * A)

/-- For every `A : Matrix n n ℍ`, `A.quatNumericalRadius ≤ A.quatOpNorm`. -/
theorem quatNumericalRadius_le_quatOpNorm (A : Matrix n n ℍ) :
    A.quatNumericalRadius ≤ A.quatOpNorm :=
  A.toQuatCLM.quatNumericalRadius_le_opNorm

/-- Matrix Halmos bound: `(1 / 2) * A.quatOpNorm ≤ A.quatNumericalRadius`. -/
theorem half_quatOpNorm_le_quatNumericalRadius (A : Matrix n n ℍ) :
    (1 / 2 : ℝ) * A.quatOpNorm ≤ A.quatNumericalRadius :=
  A.toQuatCLM.half_opNorm_le_quatNumericalRadius (isQuatRightLinear_toQuatCLM A)

/-- For any quaternionic Hermitian matrix `A` (`Aᴴ = A`),
`A.quatNumericalRadius = A.quatOpNorm`. -/
theorem quatNumericalRadius_eq_quatOpNorm_of_isHermitian {A : Matrix n n ℍ} (hA : A.IsHermitian) :
    A.quatNumericalRadius = A.quatOpNorm :=
  A.toQuatCLM.quatNumericalRadius_eq_opNorm_of_isSelfAdjoint ((toQuatCLM_isSelfAdjoint_iff A).2 hA)

/-- Lower quaternionic Kittaneh inequality for matrices:
`(1 / 2) * √((Aᴴ * A + A * Aᴴ).quatOpNorm) ≤ A.quatNumericalRadius`. -/
theorem half_sqrt_norm_conjTranspose_mul_add_le_quatNumericalRadius (A : Matrix n n ℍ) :
    (1 / 2 : ℝ) * Real.sqrt ((Aᴴ * A + A * Aᴴ).quatOpNorm) ≤ A.quatNumericalRadius := by
  have heq : (Aᴴ * A + A * Aᴴ).quatOpNorm = ‖(A.toQuatCLM)† ∘L A.toQuatCLM +
      A.toQuatCLM ∘L (A.toQuatCLM)†‖ := by
    rw [quatOpNorm_def, toQuatCLM_add, toQuatCLM_mul, toQuatCLM_mul, adjoint_toQuatCLM]
  rw [heq, ← quatNumericalRadius_toQuatCLM]
  exact A.toQuatCLM.half_sqrt_norm_adjoint_comp_add_le_quatNumericalRadius
    (isQuatRightLinear_toQuatCLM A)

/-- Upper quaternionic Kittaneh inequality for matrices:
`A.quatNumericalRadius ≤ (1 / √2) * √((Aᴴ * A + A * Aᴴ).quatOpNorm)`. -/
theorem quatNumericalRadius_le_inv_sqrt_two_mul_sqrt_norm_conjTranspose_mul_add
    (A : Matrix n n ℍ) :
    A.quatNumericalRadius ≤
      (1 / Real.sqrt 2) * Real.sqrt ((Aᴴ * A + A * Aᴴ).quatOpNorm) := by
  have heq : (Aᴴ * A + A * Aᴴ).quatOpNorm = ‖(A.toQuatCLM)† ∘L A.toQuatCLM +
      A.toQuatCLM ∘L (A.toQuatCLM)†‖ := by
    rw [quatOpNorm_def, toQuatCLM_add, toQuatCLM_mul, toQuatCLM_mul, adjoint_toQuatCLM]
  rw [heq, ← quatNumericalRadius_toQuatCLM]
  exact A.toQuatCLM.quatNumericalRadius_le_inv_sqrt_two_mul_sqrt_norm_adjoint_comp_add
    (isQuatRightLinear_toQuatCLM A)

end MatrixAPI

/-! ### Toeplitz--Hausdorff non-convexity and Kittaneh sharpness witnesses -/

/-- **Failure of Toeplitz--Hausdorff convexity over `ℍ` in dimension `1`**: the numerical range of
`diagonal (fun _ : Fin 1 ↦ i)` is the unit imaginary `2`-sphere `S²`, which contains `+i` and
`-i` (realized at `1` and `j`) while omitting their midpoint `0`. -/
theorem not_convex_quatNumericalRange_diag_imI_fin_one :
    ¬ Convex ℝ (Matrix.diagonal (fun _ : Fin 1 ↦ (⟨0, 1, 0, 0⟩ : ℍ))).quatNumericalRange := by
  set A : Matrix (Fin 1) (Fin 1) ℍ := Matrix.diagonal fun _ ↦ ⟨0, 1, 0, 0⟩
  intro hconv
  let uPos : PiLp 2 (fun _ : Fin 1 ↦ ℍ) := WithLp.toLp 2 (fun _ ↦ 1)
  let uNeg : PiLp 2 (fun _ : Fin 1 ↦ ℍ) := WithLp.toLp 2 (fun _ ↦ ⟨0, 0, 1, 0⟩)
  have huPos : ‖uPos‖ = 1 := by
    have hsq : ‖uPos‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [uPos]
    nlinarith [norm_nonneg uPos]
  have huNeg : ‖uNeg‖ = 1 := by
    have hsq : ‖uNeg‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
      change ‖(⟨0, 0, 1, 0⟩ : ℍ)‖ ^ 2 = 1
      rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
      norm_num
    nlinarith [norm_nonneg uNeg]
  have hi_mem : (⟨0, 1, 0, 0⟩ : ℍ) ∈ A.quatNumericalRange := by
    rw [quatNumericalRange_def, ContinuousLinearMap.mem_quatNumericalRange_iff]
    refine ⟨uPos, huPos, ?_⟩
    rw [Quaternion.hermitianInner_piLp_eq, Fin.sum_univ_one]
    ext <;> simp [A, uPos]
  have hni_mem : -(⟨0, 1, 0, 0⟩ : ℍ) ∈ A.quatNumericalRange := by
    rw [quatNumericalRange_def, ContinuousLinearMap.mem_quatNumericalRange_iff]
    refine ⟨uNeg, huNeg, ?_⟩
    rw [Quaternion.hermitianInner_piLp_eq, Fin.sum_univ_one]
    ext <;> simp [A, uNeg]
  have hzero_mem : (0 : ℍ) ∈ A.quatNumericalRange := by
    have hmid := hconv hi_mem hni_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have heq : (1 / 2 : ℝ) • (⟨0, 1, 0, 0⟩ : ℍ) + (1 / 2 : ℝ) • -(⟨0, 1, 0, 0⟩ : ℍ) = 0 := by
      ext <;> simp
    rwa [heq] at hmid
  rw [quatNumericalRange_def, ContinuousLinearMap.mem_quatNumericalRange_iff] at hzero_mem
  obtain ⟨x, hx, hx0⟩ := hzero_mem
  rw [Quaternion.hermitianInner_piLp_eq, Fin.sum_univ_one] at hx0
  have hx_norm : ‖x 0‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
    rw [hx, one_pow] at hsq
    nlinarith [norm_nonneg (x 0)]
  have hi_norm : ‖(⟨0, 1, 0, 0⟩ : ℍ)‖ = 1 := by
    have hsq : ‖(⟨0, 1, 0, 0⟩ : ℍ)‖ ^ 2 = 1 ^ 2 := by
      rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 hsq
  have h1 : ‖star (x 0) * (A.toQuatCLM x) 0‖ = 1 := by
    simp only [A, toQuatCLM_apply, WithLp.ofLp_toLp, Matrix.mulVec_diagonal]
    rw [norm_mul, norm_mul, Quaternion.norm_star, hx_norm, hi_norm, one_mul, one_mul]
  rw [hx0, norm_zero] at h1
  norm_num at h1

/-- **Failure of Toeplitz--Hausdorff convexity over `ℍ` in dimension `2`**: the numerical range of
`diagonal ![i, 1]` on `PiLp 2 (Fin 2 → ℍ)` contains `+i` and `-i` while omitting `0`. -/
theorem not_convex_quatNumericalRange_fin_two :
    ¬ Convex ℝ (Matrix.diagonal ![(⟨0, 1, 0, 0⟩ : ℍ), 1]).quatNumericalRange := by
  set A : Matrix (Fin 2) (Fin 2) ℍ := Matrix.diagonal ![⟨0, 1, 0, 0⟩, 1]
  intro hconv
  let uPos : PiLp 2 (fun _ : Fin 2 ↦ ℍ) := WithLp.toLp 2 ![1, 0]
  let uNeg : PiLp 2 (fun _ : Fin 2 ↦ ℍ) := WithLp.toLp 2 ![⟨0, 0, 1, 0⟩, 0]
  have hj_norm : ‖(⟨0, 0, 1, 0⟩ : ℍ)‖ = 1 := by
    have hsq : ‖(⟨0, 0, 1, 0⟩ : ℍ)‖ ^ 2 = 1 ^ 2 := by
      rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 hsq
  have hi_norm : ‖(⟨0, 1, 0, 0⟩ : ℍ)‖ = 1 := by
    have hsq : ‖(⟨0, 1, 0, 0⟩ : ℍ)‖ ^ 2 = 1 ^ 2 := by
      rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 hsq
  have huPos : ‖uPos‖ = 1 := by
    have hsq : ‖uPos‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [uPos]
    nlinarith [norm_nonneg uPos]
  have huNeg : ‖uNeg‖ = 1 := by
    have hsq : ‖uNeg‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [uNeg, hj_norm]
    nlinarith [norm_nonneg uNeg]
  have hi_mem : (⟨0, 1, 0, 0⟩ : ℍ) ∈ A.quatNumericalRange := by
    rw [quatNumericalRange_def, ContinuousLinearMap.mem_quatNumericalRange_iff]
    refine ⟨uPos, huPos, ?_⟩
    rw [Quaternion.hermitianInner_piLp_eq, Fin.sum_univ_two]
    ext <;> simp [A, uPos, Matrix.mulVec_diagonal]
  have hni_mem : -(⟨0, 1, 0, 0⟩ : ℍ) ∈ A.quatNumericalRange := by
    rw [quatNumericalRange_def, ContinuousLinearMap.mem_quatNumericalRange_iff]
    refine ⟨uNeg, huNeg, ?_⟩
    rw [Quaternion.hermitianInner_piLp_eq, Fin.sum_univ_two]
    ext <;> simp [A, uNeg, Matrix.mulVec_diagonal]
  have hzero_mem : (0 : ℍ) ∈ A.quatNumericalRange := by
    have hmid := hconv hi_mem hni_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have heq : (1 / 2 : ℝ) • (⟨0, 1, 0, 0⟩ : ℍ) + (1 / 2 : ℝ) • -(⟨0, 1, 0, 0⟩ : ℍ) = 0 := by
      ext <;> simp
    rwa [heq] at hmid
  rw [quatNumericalRange_def, ContinuousLinearMap.mem_quatNumericalRange_iff] at hzero_mem
  obtain ⟨x, hx, hx0⟩ := hzero_mem
  rw [Quaternion.hermitianInner_piLp_eq, Fin.sum_univ_two] at hx0
  simp only [A, toQuatCLM_apply, WithLp.ofLp_toLp, Matrix.mulVec_diagonal, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul] at hx0
  have hre0 : (star (x 0) * (⟨0, 1, 0, 0⟩ * x 0)).re = 0 := by
    simp only [Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
      QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
      QuaternionAlgebra.imK_mul]
    ring
  have hre := congrArg QuaternionAlgebra.re hx0
  rw [Quaternion.re_add, hre0, zero_add, star_mul_self, Quaternion.re_coe, Quaternion.re_zero,
    Quaternion.normSq_eq_norm_mul_self, ← sq] at hre
  have hx1_zero : x 1 = 0 := by
    have hn1 : ‖x 1‖ = 0 := by nlinarith [norm_nonneg (x 1)]
    exact norm_eq_zero.1 hn1
  have hx0_norm : ‖x 0‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    rw [hx, hx1_zero, norm_zero] at hsq
    nlinarith [norm_nonneg (x 0)]
  rw [hx1_zero, star_zero, mul_zero, add_zero] at hx0
  have hnorm := congrArg norm hx0
  rw [norm_mul, norm_mul, Quaternion.norm_star, hx0_norm, hi_norm, norm_zero] at hnorm
  norm_num at hnorm

/-- The identity matrix `1 : Matrix (Fin 2) (Fin 2) ℍ` achieves equality in the upper quaternionic
Kittaneh inequality with common value `1`. -/
theorem quatNumericalRadius_one_eq_kittaneh_upper_fin_two :
    (1 : Matrix (Fin 2) (Fin 2) ℍ).quatNumericalRadius =
      (1 / Real.sqrt 2) * Real.sqrt (((1 : Matrix (Fin 2) (Fin 2) ℍ)ᴴ * 1 +
        1 * (1 : Matrix (Fin 2) (Fin 2) ℍ)ᴴ).quatOpNorm) := by
  have hw : (1 : Matrix (Fin 2) (Fin 2) ℍ).quatNumericalRadius = 1 := by
    rw [quatNumericalRadius_eq_quatOpNorm_of_isHermitian Matrix.isHermitian_one, quatOpNorm_one]
  have htwo : ((1 : Matrix (Fin 2) (Fin 2) ℍ)ᴴ * 1 +
      1 * (1 : Matrix (Fin 2) (Fin 2) ℍ)ᴴ) = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℍ) := by
    ext i j : 1
    by_cases hij : i = j <;> simp [hij, two_smul]
  have hnorm2 : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℍ)).quatOpNorm = 2 := by
    rw [quatOpNorm_def, toQuatCLM_smul_real, norm_smul, Real.norm_of_nonneg (by norm_num),
      ← quatOpNorm_def, quatOpNorm_one, mul_one]
  rw [hw, htwo, hnorm2, one_div_mul_cancel (Real.sqrt_ne_zero'.2 (by norm_num))]

/-- Existence of a nonzero `2 × 2` quaternionic matrix attaining the upper Kittaneh constant
`1 / √2`. -/
theorem exists_quatNumericalRadius_eq_kittaneh_upper_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℍ, A ≠ 0 ∧
      A.quatNumericalRadius =
        (1 / Real.sqrt 2) * Real.sqrt ((Aᴴ * A + A * Aᴴ).quatOpNorm) := by
  refine ⟨1, ?_, quatNumericalRadius_one_eq_kittaneh_upper_fin_two⟩
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp at h00

end Matrix

namespace ContinuousLinearMap

/-- Operator-level witness of non-convexity of `ContinuousLinearMap.quatNumericalRange` on
`PiLp 2 (fun _ : Fin 1 ↦ ℍ)`. -/
theorem not_convex_quatNumericalRange_fin_one :
    ∃ T : (PiLp 2 fun _ : Fin 1 ↦ ℍ) →L[ℝ] PiLp 2 fun _ : Fin 1 ↦ ℍ,
      T.IsQuatRightLinear ∧ ¬ Convex ℝ T.quatNumericalRange :=
  ⟨(Matrix.diagonal (fun _ : Fin 1 ↦ (⟨0, 1, 0, 0⟩ : ℍ))).toQuatCLM,
    Matrix.isQuatRightLinear_toQuatCLM _, Matrix.not_convex_quatNumericalRange_diag_imI_fin_one⟩

end ContinuousLinearMap
