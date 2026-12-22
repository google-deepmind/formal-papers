module

public import PaperLib.Analysis.UnboundedOperator.PositiveSqrt
import PaperLib.Analysis.UnboundedOperator.Friedrichs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent

/-!
# Damped Resolvent Calculus for Strictly Positive Self-Adjoint Operators

This module develops the damped resolvent family `LinearPMap.dampedInv A c` representing
`(I + c • A)⁻¹ : H →L[𝕜] H` for a self-adjoint partial linear operator `A : H →ₗ.[𝕜] H` with
nonnegative or strictly positive lower bound over an `RCLike` scalar field under standard Lean
axioms.

## Main declarations

* `LinearPMap.dampedInv`: bounded damped resolvent `(I + c • A)⁻¹ : H →L[𝕜] H`, equal to `1` at
  `c = 0` and `(-c⁻¹ : 𝕜) • A.resolvent (-c⁻¹ : 𝕜)` for `c ≠ 0`.
* `LinearPMap.apply_dampedInv_add`, `LinearPMap.dampedInv_apply_add`: inverse identities
  `(I + c A)(I + c A)⁻¹ x = x` and `(I + c A)⁻¹(I + c A) u = u`.
* `LinearPMap.isSelfAdjoint_dampedInv`, `LinearPMap.dampedInv_nonneg`,
  `LinearPMap.norm_dampedInv_le`: self-adjointness, Loewner nonnegativity, and sharp contraction
  bound `‖dampedInv A c‖ ≤ (1 + c * α)⁻¹` for `0 ≤ α`, `0 ≤ c`.
* `LinearPMap.ringInverse_one_sub_dampedInv`: exact algebraic inverse
  `Ring.inverse (1 - dampedInv A c) = c⁻¹ • posDefInv A + 1`.
* `LinearPMap.norm_invSqrt_one_sub_dampedInv_le`: fundamental form bound
  `‖invSqrt (1 - dampedInv A c) x‖ ≤ (Real.sqrt c)⁻¹ * ‖posDefInvSqrt A x‖ + ‖x‖`.
* `LinearPMap.cfcSqrt_dampedInv_eq`, `LinearPMap.posDefSqrt_cfcSqrt_dampedInv`,
  `LinearPMap.norm_posDefSqrt_cfcSqrt_dampedInv_le`: domain mapping and bound
  `A^{1/2} (I + c A)^{-1/2} = c^{-1/2} (I - (I + c A)⁻¹)^{1/2}`.
* `LinearPMap.invSqrt_one_sub_dampedInv_dampedInv`,
  `LinearPMap.norm_invSqrt_one_sub_dampedInv_dampedInv_le`: cancellation identity
  `(I - (I + c A)⁻¹)^{-1/2} (I + c A)^{-1/2} = c^{-1/2} A^{-1/2}`.
* `LinearPMap.posDefSqrt_dampedInv_comm`, `LinearPMap.posDefSqrt_cfcSqrt_dampedInv_comm`:
  commutation of `posDefSqrt A` with `dampedInv A c` and `CFC.sqrt (dampedInv A c)` on
  `D(A^{1/2})`.

## References

* Nana Dikhaminjia, Jemal Rogava, Mikheil Tsiklauri, *Parallel Type Decomposition Scheme for
  Quasi-Linear Abstract Hyperbolic Equation*, arXiv:2202.12381 (2022) (source licensed under CC
  BY 4.0).
-/

public section

open scoped InnerProductSpace

namespace LinearPMap

section DampedResolvent

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Bounded damped resolvent candidate `(I + c • A)⁻¹`, defined as `1` when `c = 0` and
`(-c⁻¹ : 𝕜) • A.resolvent (-c⁻¹ : 𝕜)` otherwise. -/
noncomputable def dampedInv (A : H →ₗ.[𝕜] H) (c : ℝ) : H →L[𝕜] H :=
  if c = 0 then 1 else (-c⁻¹ : 𝕜) • A.resolvent (-c⁻¹ : 𝕜)

theorem dampedInv_def (A : H →ₗ.[𝕜] H) (c : ℝ) :
    dampedInv A c = if c = 0 then 1 else (-c⁻¹ : 𝕜) • A.resolvent (-c⁻¹ : 𝕜) := by
  rfl

@[simp]
theorem dampedInv_zero (A : H →ₗ.[𝕜] H) : dampedInv A 0 = 1 := by
  simp [dampedInv_def]

theorem dampedInv_of_pos (A : H →ₗ.[𝕜] H) {c : ℝ} (hc : 0 < c) :
    dampedInv A c = (-c⁻¹ : 𝕜) • A.resolvent (-c⁻¹ : 𝕜) := by
  simp [dampedInv_def, hc.ne']

private lemma real_smul_op_apply {r : ℝ} {T : H →L[𝕜] H} {x : H}
    [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] :
    (r • T) x = (r : 𝕜) • T x := by
  rw [Algebra.smul_def]
  change (algebraMap ℝ (H →L[𝕜] H) r * T) x = _
  rw [IsScalarTower.algebraMap_apply ℝ 𝕜 (H →L[𝕜] H), ← Algebra.smul_def,
    RCLike.algebraMap_eq_ofReal]
  rfl

private lemma real_smul_op_eq (r : ℝ) (T : H →L[𝕜] H)
    [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] :
    r • T = (r : 𝕜) • T := by
  ext x
  exact real_smul_op_apply

variable [CompleteSpace H]

/-- For `A` self-adjoint with lower bound `α ≥ 0` and `0 < c`, `-c⁻¹` belongs to the resolvent
set of `A`. -/
theorem neg_inv_mem_resolventSet {A : H →ₗ.[𝕜] H} {α c : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 ≤ α) (hc : 0 < c) :
    (-c⁻¹ : 𝕜) ∈ A.continuousResolventSet := by
  have hpos : 0 < α - (-c⁻¹) := by
    have : 0 < c⁻¹ := inv_pos.mpr hc
    linarith
  refine hA.mem_continuousResolventSet_of_norm_le hpos fun x ↦ ?_
  rw [norm_sub_rev]
  simpa using hA_lb.mul_norm_le_norm_sub_smul (-c⁻¹) x

/-- For `0 < c`, `dampedInv A c` maps every vector of `H` into `A.domain`. -/
theorem dampedInv_mem_domain {A : H →ₗ.[𝕜] H} {α c : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 ≤ α) (hc : 0 < c) (x : H) :
    dampedInv A c x ∈ A.domain := by
  rw [dampedInv_of_pos A hc]
  have hmem := resolvent_mem_domain (neg_inv_mem_resolventSet hA hA_lb hα hc) x
  exact A.domain.smul_mem (-c⁻¹ : 𝕜) hmem

/-- Right-inverse identity `(I + c • A)((I + c • A)⁻¹ x) = x` for `0 < c`. -/
theorem apply_dampedInv_add {A : H →ₗ.[𝕜] H} {α c : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 ≤ α) (hc : 0 < c) (x : H) :
    dampedInv A c x +
      (c : 𝕜) • A ⟨dampedInv A c x, dampedInv_mem_domain hA hA_lb hα hc x⟩ = x := by
  have hres := neg_inv_mem_resolventSet hA hA_lb hα hc
  have hmem := resolvent_mem_domain hres x
  have happ : A ⟨A.resolvent (-c⁻¹ : 𝕜) x, hmem⟩ =
      (-c⁻¹ : 𝕜) • A.resolvent (-c⁻¹ : 𝕜) x - x := by
    simpa [RCLike.ofReal_neg, RCLike.ofReal_inv] using apply_resolvent hres x
  have hd_eq : (⟨dampedInv A c x, dampedInv_mem_domain hA hA_lb hα hc x⟩ : A.domain) =
      (-c⁻¹ : 𝕜) • ⟨A.resolvent (-c⁻¹ : 𝕜) x, hmem⟩ := by
    ext
    simp [dampedInv_of_pos A hc]
  have hc_ne : (c : 𝕜) ≠ 0 := by exact_mod_cast hc.ne'
  have hmul_c : (c : 𝕜) * (-c⁻¹ : 𝕜) = -1 := by
    rw [mul_neg, RCLike.ofReal_inv, mul_inv_cancel₀ hc_ne]
  rw [hd_eq, map_smul, smul_smul, hmul_c, neg_one_smul, dampedInv_of_pos A hc, happ]
  change (-c⁻¹ : 𝕜) • A.resolvent (-c⁻¹ : 𝕜) x +
    -((-c⁻¹ : 𝕜) • A.resolvent (-c⁻¹ : 𝕜) x - x) = x
  abel

/-- Left-inverse identity `(I + c • A)⁻¹ (u + c • A u) = u` for `0 < c` and `u : A.domain`. -/
theorem dampedInv_apply_add {A : H →ₗ.[𝕜] H} {α c : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 ≤ α) (hc : 0 < c)
    (u : A.domain) :
    dampedInv A c ((u : H) + (c : 𝕜) • A u) = (u : H) := by
  have hres := neg_inv_mem_resolventSet hA hA_lb hα hc
  have hleft : A.resolvent (-c⁻¹ : 𝕜) ((-c⁻¹ : 𝕜) • (u : H) - A u) = (u : H) := by
    simpa [RCLike.ofReal_neg, RCLike.ofReal_inv] using resolvent_smul_sub_apply hres u
  have hsub : (-c⁻¹ : 𝕜) • (u : H) - A u = (-c⁻¹ : 𝕜) • ((u : H) + (c : 𝕜) • A u) := by
    have hc_ne : (c : 𝕜) ≠ 0 := by exact_mod_cast hc.ne'
    rw [smul_add, smul_smul, RCLike.ofReal_inv, neg_mul,
      inv_mul_cancel₀ hc_ne, neg_one_smul, sub_eq_add_neg]
  rw [dampedInv_of_pos A hc]
  change (-c⁻¹ : 𝕜) • A.resolvent (-c⁻¹ : 𝕜) ((u : H) + (c : 𝕜) • A u) = (u : H)
  rw [← (A.resolvent (-c⁻¹ : 𝕜)).map_smul, ← hsub, hleft]

/-- `dampedInv A c` is self-adjoint for every `c ≥ 0`. -/
theorem isSelfAdjoint_dampedInv {A : H →ₗ.[𝕜] H} {α c : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 ≤ α) (hc : 0 ≤ c) :
    IsSelfAdjoint (dampedInv A c) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [dampedInv_zero]
  · rw [dampedInv_of_pos A hc_pos]
    have hres := neg_inv_mem_resolventSet hA hA_lb hα hc_pos
    have hsa_res : IsSelfAdjoint (A.resolvent (-c⁻¹ : 𝕜)) :=
      hA.isSelfAdjoint_resolvent hres (by simp)
    have hsa_scal : IsSelfAdjoint (-c⁻¹ : 𝕜) := by
      rw [isSelfAdjoint_iff]
      simp
    exact hsa_scal.smul hsa_res

/-- `dampedInv A c` is nonnegative in the Loewner order for `0 ≤ α` and `0 ≤ c`. -/
theorem dampedInv_nonneg {A : H →ₗ.[𝕜] H} {α c : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 ≤ α) (hc : 0 ≤ c) :
    0 ≤ dampedInv A c := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [dampedInv_zero, ContinuousLinearMap.nonneg_iff_isPositive,
      ContinuousLinearMap.isPositive_def]
    refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_iff.mpr (star_one (H →L[𝕜] H))), fun x ↦ ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply]
    change 0 ≤ RCLike.re ⟪x, x⟫_𝕜
    rw [inner_self_eq_norm_sq (𝕜 := 𝕜)]
    exact sq_nonneg _
  · rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def]
    refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_dampedInv hA hA_lb hα hc), fun x ↦ ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply]
    set u : A.domain := ⟨dampedInv A c x, dampedInv_mem_domain hA hA_lb hα hc_pos x⟩
    have hx : (u : H) + (c : 𝕜) • A u = x := apply_dampedInv_add hA hA_lb hα hc_pos x
    have hre : RCLike.re ⟪dampedInv A c x, x⟫_𝕜 =
        ‖(u : H)‖ ^ 2 + c * RCLike.re ⟪(u : H), A u⟫_𝕜 := by
      change RCLike.reLm ⟪(u : H), x⟫_𝕜 = _
      rw [← hx, inner_add_right, inner_smul_right, RCLike.reLm.map_add]
      change RCLike.re ⟪(u : H), (u : H)⟫_𝕜 + RCLike.re ((c : 𝕜) * ⟪(u : H), A u⟫_𝕜) = _
      rw [inner_self_eq_norm_sq (𝕜 := 𝕜), RCLike.re_ofReal_mul]
    rw [hre]
    have hu_nn : 0 ≤ RCLike.re ⟪(u : H), A u⟫_𝕜 := (hA_lb.isNonnegative hα).re_inner_nonneg u
    exact add_nonneg (sq_nonneg _) (mul_nonneg hc_pos.le hu_nn)

/-- Operator-norm bound `‖dampedInv A c‖ ≤ (1 + c * α)⁻¹` for `0 ≤ α` and `0 ≤ c`. -/
theorem norm_dampedInv_le {A : H →ₗ.[𝕜] H} {α c : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 ≤ α) (hc : 0 ≤ c) :
    ‖dampedInv A c‖ ≤ (1 + c * α)⁻¹ := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [dampedInv_zero, zero_mul, add_zero, inv_one]
    exact ContinuousLinearMap.norm_id_le
  · rw [dampedInv_of_pos A hc_pos, norm_smul, norm_neg, RCLike.norm_ofReal,
      abs_of_pos (inv_pos.mpr hc_pos)]
    have hpos : 0 < α + c⁻¹ := add_pos_of_nonneg_of_pos hα (inv_pos.mpr hc_pos)
    have hres_le : ‖A.resolvent (-c⁻¹ : 𝕜)‖ ≤ (α + c⁻¹)⁻¹ := by
      refine hA.norm_resolvent_le_of_norm_le hpos fun x ↦ ?_
      rw [norm_sub_rev]
      simpa [sub_neg_eq_add] using hA_lb.mul_norm_le_norm_sub_smul (-c⁻¹) x
    have hmul : c⁻¹ * (α + c⁻¹)⁻¹ = (1 + c * α)⁻¹ := by
      have hc0 : c ≠ 0 := hc_pos.ne'
      field_simp [hc0]
      ring
    calc c⁻¹ * ‖A.resolvent (-c⁻¹ : 𝕜)‖
        ≤ c⁻¹ * (α + c⁻¹)⁻¹ := mul_le_mul_of_nonneg_left hres_le (inv_nonneg.mpr hc_pos.le)
      _ = (1 + c * α)⁻¹ := hmul

/-- Contraction bound `‖dampedInv A c‖ ≤ 1` for `0 ≤ α` and `0 ≤ c`. -/
theorem norm_dampedInv_le_one {A : H →ₗ.[𝕜] H} {α c : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 ≤ α) (hc : 0 ≤ c) :
    ‖dampedInv A c‖ ≤ 1 := by
  refine (norm_dampedInv_le hA hA_lb hα hc).trans ?_
  exact inv_le_one_of_one_le₀ (by nlinarith)

/-- `dampedInv A c` commutes with `posDefInv A` when `0 < α` and `0 ≤ c`. -/
theorem dampedInv_comm_posDefInv {A : H →ₗ.[𝕜] H} {α c : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) (hc : 0 ≤ c) :
    Commute (dampedInv A c) (posDefInv A) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [dampedInv_zero, Commute.one_left]
  · rw [dampedInv_of_pos A hc_pos, posDefInv_def]
    have h0 := posDefZero_mem_resolventSet hA hA_lb hα
    have hc_res := neg_inv_mem_resolventSet hA hA_lb hα.le hc_pos
    have hcomm : Commute (A.resolvent (-c⁻¹ : 𝕜)) (A.resolvent 0) :=
      resolvent_comm hc_res h0
    exact (hcomm.smul_left (-c⁻¹ : 𝕜)).neg_right

/-- Any two damped resolvents `dampedInv A c₁` and `dampedInv A c₂` commute. -/
theorem dampedInv_comm {A : H →ₗ.[𝕜] H} {α c₁ c₂ : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 ≤ α)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    Commute (dampedInv A c₁) (dampedInv A c₂) := by
  rcases eq_or_lt_of_le hc₁ with rfl | hc₁_pos
  · simp [dampedInv_zero, Commute.one_left]
  · rcases eq_or_lt_of_le hc₂ with rfl | hc₂_pos
    · simp [dampedInv_zero, Commute.one_right]
    · rw [dampedInv_of_pos A hc₁_pos, dampedInv_of_pos A hc₂_pos]
      have hcomm : Commute (A.resolvent (-c₁⁻¹ : 𝕜)) (A.resolvent (-c₂⁻¹ : 𝕜)) :=
        resolvent_comm (neg_inv_mem_resolventSet hA hA_lb hα hc₁_pos)
          (neg_inv_mem_resolventSet hA hA_lb hα hc₂_pos)
      exact (hcomm.smul_left (-c₁⁻¹ : 𝕜)).smul_right (-c₂⁻¹ : 𝕜)

/-- Algebraic formula `A ⟨dampedInv A c x, _⟩ = (c⁻¹ : 𝕜) • (x - dampedInv A c x)` for `0 < c`. -/
theorem apply_dampedInv_eq {A : H →ₗ.[𝕜] H} {α c : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 ≤ α) (hc : 0 < c) (x : H) :
    A ⟨dampedInv A c x, dampedInv_mem_domain hA hA_lb hα hc x⟩ =
      (c⁻¹ : 𝕜) • (x - dampedInv A c x) := by
  have happ := apply_dampedInv_add hA hA_lb hα hc x
  have hsub : (c : 𝕜) • A ⟨dampedInv A c x, dampedInv_mem_domain hA hA_lb hα hc x⟩ =
      x - dampedInv A c x := eq_sub_iff_add_eq'.mpr happ
  have hc0 : (c : 𝕜) ≠ 0 := by exact_mod_cast hc.ne'
  calc A ⟨dampedInv A c x, dampedInv_mem_domain hA hA_lb hα hc x⟩
      = (c⁻¹ : 𝕜) • ((c : 𝕜) • A ⟨dampedInv A c x, dampedInv_mem_domain hA hA_lb hα hc x⟩) := by
          rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
    _ = (c⁻¹ : 𝕜) • (x - dampedInv A c x) := by rw [hsub]

/-- Commutation `A ⟨dampedInv A c (u : H), _⟩ = dampedInv A c (A u)` on `A.domain`. -/
theorem apply_dampedInv_comm {A : H →ₗ.[𝕜] H} {α c : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) (hc : 0 < c)
    (u : A.domain) :
    A ⟨dampedInv A c (u : H), dampedInv_mem_domain hA hA_lb hα.le hc (u : H)⟩ =
      dampedInv A c (A u) := by
  have heq : (u : H) = posDefInv A (A u) := (posDefInv_apply_self hA hA_lb hα u).symm
  have hcomm := DFunLike.congr_fun (dampedInv_comm_posDefInv hA hA_lb hα hc.le).eq (A u)
  change dampedInv A c (posDefInv A (A u)) = posDefInv A (dampedInv A c (A u)) at hcomm
  have hu_eq : (⟨dampedInv A c (u : H),
      dampedInv_mem_domain hA hA_lb hα.le hc (u : H)⟩ : A.domain) =
      ⟨posDefInv A (dampedInv A c (A u)),
        posDefInv_mem_domain hA hA_lb hα (dampedInv A c (A u))⟩ := by
    ext
    dsimp only
    calc dampedInv A c (u : H) = dampedInv A c (posDefInv A (A u)) := by rw [← heq]
      _ = posDefInv A (dampedInv A c (A u)) := hcomm
  rw [hu_eq, apply_posDefInv hA hA_lb hα]

/-- Operator bound `‖A ⟨dampedInv A c (u : H), _⟩‖ ≤ (1 + c * α)⁻¹ * ‖A u‖` on `A.domain`. -/
theorem norm_apply_dampedInv_le_norm_apply {A : H →ₗ.[𝕜] H} {α c : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) (hc : 0 < c)
    (u : A.domain) :
    ‖A ⟨dampedInv A c (u : H), dampedInv_mem_domain hA hA_lb hα.le hc (u : H)⟩‖ ≤
      (1 + c * α)⁻¹ * ‖A u‖ := by
  rw [apply_dampedInv_comm hA hA_lb hα hc u]
  calc ‖dampedInv A c (A u)‖ ≤ ‖dampedInv A c‖ * ‖A u‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (1 + c * α)⁻¹ * ‖A u‖ := by
        gcongr
        exact norm_dampedInv_le hA hA_lb hα.le hc.le

section FunctionalCalculus

variable [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]

private lemma real_smul_le_smul_of_nonneg {r : ℝ} (hr : 0 ≤ r) {S T : H →L[𝕜] H}
    (hST : S ≤ T) : r • S ≤ r • T := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def] at hST ⊢
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp ?_, fun x ↦ ?_⟩
  · have hsa : IsSelfAdjoint (T - S) :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hST.1
    rw [← smul_sub, real_smul_op_eq]
    have hsr : IsSelfAdjoint (r : 𝕜) := by
      rw [isSelfAdjoint_iff]
      simp
    exact hsr.smul hsa
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, _root_.sub_apply,
      real_smul_op_apply, real_smul_op_apply, ← smul_sub, inner_smul_left,
      RCLike.conj_ofReal, RCLike.re_ofReal_mul]
    have hpos := hST.2 x
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, _root_.sub_apply] at hpos
    exact mul_nonneg hr hpos

/-- Loewner upper bound `dampedInv A c ≤ (1 + c * α)⁻¹ • 1`. -/
theorem dampedInv_le_inv_smul_one {A : H →ₗ.[𝕜] H} {α c : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 ≤ α) (hc : 0 ≤ c) :
    dampedInv A c ≤ (1 + c * α)⁻¹ • (1 : H →L[𝕜] H) :=
  (ContinuousLinearMap.opNorm_le_iff_le_smul_one_of_nonneg
    (dampedInv_nonneg hA hA_lb hα hc) (inv_nonneg.mpr (by nlinarith))).mp
    (norm_dampedInv_le hA hA_lb hα hc)

/-- Loewner upper bound `dampedInv A c ≤ 1`. -/
theorem dampedInv_le_one {A : H →ₗ.[𝕜] H} {α c : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 ≤ α) (hc : 0 ≤ c) :
    dampedInv A c ≤ (1 : H →L[𝕜] H) := by
  have h := (ContinuousLinearMap.opNorm_le_iff_le_smul_one_of_nonneg
    (dampedInv_nonneg hA hA_lb hα hc) zero_le_one).mp (norm_dampedInv_le_one hA hA_lb hα hc)
  rwa [one_smul] at h

/-- `dampedInv A c` commutes with `posDefInvSqrt A` when `0 < α` and `0 ≤ c`. -/
theorem dampedInv_comm_posDefInvSqrt {A : H →ₗ.[𝕜] H} {α c : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) (hc : 0 ≤ c) :
    Commute (dampedInv A c) (posDefInvSqrt A) := by
  rw [posDefInvSqrt_def, CFC.sqrt_eq_real_sqrt _ (posDefInv_nonneg hA hA_lb hα), cfcₙ_eq_cfc]
  exact ((isSelfAdjoint_posDefInv hA hA_lb hα).commute_cfc
    (dampedInv_comm_posDefInv hA hA_lb hα hc).symm Real.sqrt).symm

/-- Factorization identity `posDefInv A ∘L (1 - dampedInv A c) = c • dampedInv A c`. -/
theorem posDefInv_comp_one_sub_dampedInv {A : H →ₗ.[𝕜] H} {α c : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) (hc : 0 < c) :
    posDefInv A ∘L (1 - dampedInv A c) = c • dampedInv A c := by
  ext x
  rw [ContinuousLinearMap.comp_apply, _root_.sub_apply, real_smul_op_apply]
  change posDefInv A (x - dampedInv A c x) = (c : 𝕜) • dampedInv A c x
  have happ := apply_dampedInv_add hA hA_lb hα.le hc x
  have hsub : x - dampedInv A c x =
      (c : 𝕜) • A ⟨dampedInv A c x, dampedInv_mem_domain hA hA_lb hα.le hc x⟩ :=
    (eq_sub_iff_add_eq'.mpr happ).symm
  rw [hsub, (posDefInv A).map_smul, posDefInv_apply_self hA hA_lb hα]

/-- `1 - dampedInv A c` is strictly positive whenever `0 < α` and `0 < c`. -/
theorem isStrictlyPositive_one_sub_dampedInv {A : H →ₗ.[𝕜] H} {α c : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) (hc : 0 < c) :
    _root_.IsStrictlyPositive (1 - dampedInv A c) := by
  have hsa : IsSelfAdjoint (1 - dampedInv A c) :=
    (isSelfAdjoint_iff.mpr (star_one (H →L[𝕜] H))).sub
      (isSelfAdjoint_dampedInv hA hA_lb hα.le hc.le)
  have hle_smul : dampedInv A c ≤ (1 + c * α)⁻¹ • (1 : H →L[𝕜] H) :=
    dampedInv_le_inv_smul_one hA hA_lb hα.le hc.le
  have hpos_coef : 0 < 1 - (1 + c * α)⁻¹ := by
    have hlt : 1 < 1 + c * α := by nlinarith
    have hinv_lt : (1 + c * α)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlt
    linarith
  have hsub_ge : (1 - (1 + c * α)⁻¹) • (1 : H →L[𝕜] H) ≤ 1 - dampedInv A c := by
    rw [sub_smul, one_smul]
    exact sub_le_sub_left hle_smul 1
  exact ContinuousLinearMap.isStrictlyPositive_of_smul_one_le hsa hpos_coef hsub_ge

/-- Exact inverse identity `Ring.inverse (1 - dampedInv A c) = c⁻¹ • posDefInv A + 1`. -/
theorem ringInverse_one_sub_dampedInv {A : H →ₗ.[𝕜] H} {α c : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) (hc : 0 < c) :
    Ring.inverse (1 - dampedInv A c) = c⁻¹ • posDefInv A + 1 := by
  have hunit := (isStrictlyPositive_one_sub_dampedInv hA hA_lb hα hc).isUnit
  have hmul : (1 - dampedInv A c) * (c⁻¹ • posDefInv A + 1) = 1 := by
    ext x
    change (1 - dampedInv A c) ((c⁻¹ • posDefInv A + 1) x) = x
    rw [_root_.add_apply, real_smul_op_apply, RCLike.ofReal_inv,
      show (1 : H →L[𝕜] H) x = x from rfl]
    set y : H := (c⁻¹ : 𝕜) • posDefInv A x + x
    have hy_add : posDefInv A x + (c : 𝕜) • x = (c : 𝕜) • y := by
      have hc0 : (c : 𝕜) ≠ 0 := by exact_mod_cast hc.ne'
      simp only [y, smul_add, smul_smul, mul_inv_cancel₀ hc0, one_smul]
    have hd_pos : dampedInv A c (posDefInv A x + (c : 𝕜) • x) = posDefInv A x := by
      let u : A.domain := ⟨posDefInv A x, posDefInv_mem_domain hA hA_lb hα x⟩
      have hu := dampedInv_apply_add hA hA_lb hα.le hc u
      simpa [u, apply_posDefInv hA hA_lb hα x] using hu
    have hd_y : dampedInv A c y = (c⁻¹ : 𝕜) • posDefInv A x := by
      have hc0 : (c : 𝕜) ≠ 0 := by exact_mod_cast hc.ne'
      have h1 : (c : 𝕜) • dampedInv A c y = posDefInv A x := by
        rw [← (dampedInv A c).map_smul, ← hy_add, hd_pos]
      calc dampedInv A c y
          = (c⁻¹ : 𝕜) • ((c : 𝕜) • dampedInv A c y) := by
              rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
        _ = (c⁻¹ : 𝕜) • posDefInv A x := by rw [h1]
    rw [_root_.sub_apply, hd_y]
    change y - (c⁻¹ : 𝕜) • posDefInv A x = x
    simp only [y]
    abel
  calc Ring.inverse (1 - dampedInv A c)
      = Ring.inverse (1 - dampedInv A c) * 1 := (mul_one _).symm
    _ = Ring.inverse (1 - dampedInv A c) *
          ((1 - dampedInv A c) * (c⁻¹ • posDefInv A + 1)) := by rw [hmul]
    _ = (Ring.inverse (1 - dampedInv A c) * (1 - dampedInv A c)) *
          (c⁻¹ • posDefInv A + 1) := (mul_assoc _ _ _).symm
    _ = c⁻¹ • posDefInv A + 1 := by
        rw [Ring.inverse_mul_cancel _ hunit, one_mul]

/-- Form-norm bound
`‖invSqrt (1 - dampedInv A c) x‖ ≤ (Real.sqrt c)⁻¹ * ‖posDefInvSqrt A x‖ + ‖x‖`. -/
theorem norm_invSqrt_one_sub_dampedInv_le {A : H →ₗ.[𝕜] H} {α c : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) (hc : 0 < c) (x : H) :
    ‖ContinuousLinearMap.invSqrt (1 - dampedInv A c) x‖ ≤
      (Real.sqrt c)⁻¹ * ‖posDefInvSqrt A x‖ + ‖x‖ := by
  let R := ContinuousLinearMap.invSqrt (1 - dampedInv A c)
  have hsa_R : IsSelfAdjoint R := ContinuousLinearMap.isSelfAdjoint_invSqrt _
  have hsp := isStrictlyPositive_one_sub_dampedInv hA hA_lb hα hc
  have hR_sq : R ∘L R = c⁻¹ • posDefInv A + 1 := by
    rw [ContinuousLinearMap.invSqrt_comp_invSqrt_eq_inv hsp,
      ringInverse_one_sub_dampedInv hA hA_lb hα hc]
  have hnorm_R : ‖R x‖ ^ 2 = RCLike.re ⟪x, (R ∘L R) x⟫_𝕜 := by
    have h1 : ⟪x, (R ∘L R) x⟫_𝕜 = ⟪R x, R x⟫_𝕜 := by
      calc ⟪x, (R ∘L R) x⟫_𝕜
          = ⟪R.adjoint x, R x⟫_𝕜 := (ContinuousLinearMap.adjoint_inner_left R (R x) x).symm
        _ = ⟪R x, R x⟫_𝕜 := by rw [hsa_R.adjoint_eq]
    rw [h1, inner_self_eq_norm_sq (𝕜 := 𝕜)]
  have hnorm_inv : RCLike.re ⟪x, posDefInv A x⟫_𝕜 = ‖posDefInvSqrt A x‖ ^ 2 := by
    rw [posDefInvSqrt_def,
      ContinuousLinearMap.inner_apply_eq_inner_cfcSqrt (posDefInv_nonneg hA hA_lb hα) x x,
      inner_self_eq_norm_sq (𝕜 := 𝕜)]
  have hsq_eq : ‖R x‖ ^ 2 = c⁻¹ * ‖posDefInvSqrt A x‖ ^ 2 + ‖x‖ ^ 2 := by
    rw [hnorm_R, hR_sq, _root_.add_apply, real_smul_op_apply,
      show (1 : H →L[𝕜] H) x = x from rfl]
    change RCLike.reLm ⟪x, ((c⁻¹ : ℝ) : 𝕜) • posDefInv A x + x⟫_𝕜 = _
    rw [inner_add_right, inner_smul_right, RCLike.reLm.map_add]
    change RCLike.re (((c⁻¹ : ℝ) : 𝕜) * ⟪x, posDefInv A x⟫_𝕜) + RCLike.re ⟪x, x⟫_𝕜 = _
    rw [RCLike.re_ofReal_mul, hnorm_inv, inner_self_eq_norm_sq (𝕜 := 𝕜)]
  have hsq_le : ‖R x‖ ^ 2 ≤ ((Real.sqrt c)⁻¹ * ‖posDefInvSqrt A x‖ + ‖x‖) ^ 2 := by
    have hinv_c : (Real.sqrt c)⁻¹ ^ 2 = c⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hc.le]
    have hcross : 0 ≤ 2 * ((Real.sqrt c)⁻¹ * ‖posDefInvSqrt A x‖) * ‖x‖ := by positivity
    rw [hsq_eq, add_sq, mul_pow, hinv_c]
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le

/-- Factorization
`CFC.sqrt (dampedInv A c) = (Real.sqrt c)⁻¹ • (posDefInvSqrt A ∘L CFC.sqrt (1 - dampedInv A c))`.
-/
theorem cfcSqrt_dampedInv_eq {A : H →ₗ.[𝕜] H} {α c : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) (hc : 0 < c) :
    CFC.sqrt (dampedInv A c) =
      (Real.sqrt c)⁻¹ • (posDefInvSqrt A ∘L CFC.sqrt (1 - dampedInv A c)) := by
  have hL_nn : 0 ≤ dampedInv A c := dampedInv_nonneg hA hA_lb hα.le hc.le
  have h1L_nn : 0 ≤ 1 - dampedInv A c :=
    (isStrictlyPositive_one_sub_dampedInv hA hA_lb hα hc).nonneg
  have hcomm_L : Commute (posDefInvSqrt A) (1 - dampedInv A c) :=
    (Commute.one_right _).sub_right (dampedInv_comm_posDefInvSqrt hA hA_lb hα hc.le).symm
  have hsa_1L : IsSelfAdjoint (1 - dampedInv A c) :=
    (isSelfAdjoint_iff.mpr (star_one (H →L[𝕜] H))).sub
      (isSelfAdjoint_dampedInv hA hA_lb hα.le hc.le)
  have hcomm_sqrt : Commute (posDefInvSqrt A) (CFC.sqrt (1 - dampedInv A c)) := by
    rw [CFC.sqrt_eq_real_sqrt _ h1L_nn, cfcₙ_eq_cfc]
    exact (hsa_1L.commute_cfc hcomm_L.symm Real.sqrt).symm
  let R : H →L[𝕜] H := (Real.sqrt c)⁻¹ • (posDefInvSqrt A ∘L CFC.sqrt (1 - dampedInv A c))
  refine ((ContinuousLinearMap.eq_cfcSqrt_iff hL_nn).mpr ⟨?_, ?_⟩).symm
  · have hprod_nn : 0 ≤ posDefInvSqrt A ∘L CFC.sqrt (1 - dampedInv A c) := by
      change 0 ≤ posDefInvSqrt A * CFC.sqrt (1 - dampedInv A c)
      exact hcomm_sqrt.mul_nonneg (posDefInvSqrt_nonneg A) (CFC.sqrt_nonneg _)
    simpa [R] using real_smul_le_smul_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg c)) hprod_nn
  · have hsq_prod : (posDefInvSqrt A ∘L CFC.sqrt (1 - dampedInv A c)) ∘L
        (posDefInvSqrt A ∘L CFC.sqrt (1 - dampedInv A c)) =
        posDefInv A ∘L (1 - dampedInv A c) := by
      change (posDefInvSqrt A * CFC.sqrt (1 - dampedInv A c)) *
          (posDefInvSqrt A * CFC.sqrt (1 - dampedInv A c)) =
          posDefInv A ∘L (1 - dampedInv A c)
      calc (posDefInvSqrt A * CFC.sqrt (1 - dampedInv A c)) *
            (posDefInvSqrt A * CFC.sqrt (1 - dampedInv A c))
          = posDefInvSqrt A * (CFC.sqrt (1 - dampedInv A c) * posDefInvSqrt A) *
              CFC.sqrt (1 - dampedInv A c) := by simp [mul_assoc]
        _ = (posDefInvSqrt A * posDefInvSqrt A) *
              (CFC.sqrt (1 - dampedInv A c) * CFC.sqrt (1 - dampedInv A c)) := by
            rw [← hcomm_sqrt.eq]
            simp [mul_assoc]
        _ = posDefInv A ∘L (1 - dampedInv A c) := by
            change (posDefInvSqrt A ∘L posDefInvSqrt A) ∘L
                (CFC.sqrt (1 - dampedInv A c) ∘L CFC.sqrt (1 - dampedInv A c)) = _
            rw [posDefInvSqrt_comp_posDefInvSqrt hA hA_lb hα,
              ContinuousLinearMap.cfcSqrt_comp_cfcSqrt h1L_nn]
    have hcc : (Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹ = c⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hc.le]
    calc R ∘L R
        = R * R := rfl
      _ = ((Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹) •
            ((posDefInvSqrt A ∘L CFC.sqrt (1 - dampedInv A c)) ∘L
              (posDefInvSqrt A ∘L CFC.sqrt (1 - dampedInv A c))) := by
            change ((Real.sqrt c)⁻¹ • (posDefInvSqrt A ∘L CFC.sqrt (1 - dampedInv A c))) *
                ((Real.sqrt c)⁻¹ • (posDefInvSqrt A ∘L CFC.sqrt (1 - dampedInv A c))) = _
            rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul]
            rfl
      _ = c⁻¹ • (posDefInv A ∘L (1 - dampedInv A c)) := by rw [hsq_prod, hcc]
      _ = dampedInv A c := by
            rw [posDefInv_comp_one_sub_dampedInv hA hA_lb hα hc, real_smul_op_eq,
              real_smul_op_eq, smul_smul, ← RCLike.ofReal_mul, inv_mul_cancel₀ hc.ne',
              RCLike.ofReal_one, one_smul]

/-- For `0 < α` and `0 < c`, `CFC.sqrt (dampedInv A c) x` always lies in
`(posDefSqrt A).domain`. -/
theorem cfcSqrt_dampedInv_mem_posDefSqrt_domain {A : H →ₗ.[𝕜] H} {α c : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) (hc : 0 < c) (x : H) :
    CFC.sqrt (dampedInv A c) x ∈ (posDefSqrt A).domain := by
  rw [cfcSqrt_dampedInv_eq hA hA_lb hα hc, real_smul_op_apply, ContinuousLinearMap.comp_apply,
    ← (posDefInvSqrt A).map_smul]
  exact posDefInvSqrt_mem_posDefSqrt_domain A _

/-- Action formula `A^{1/2} (I + c A)^{-1/2} x = c^{-1/2} (I - (I + c A)⁻¹)^{1/2} x`. -/
theorem posDefSqrt_cfcSqrt_dampedInv {A : H →ₗ.[𝕜] H} {α c : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) (hc : 0 < c) (x : H) :
    posDefSqrt A ⟨CFC.sqrt (dampedInv A c) x,
      cfcSqrt_dampedInv_mem_posDefSqrt_domain hA hA_lb hα hc x⟩ =
      ((Real.sqrt c)⁻¹ : 𝕜) • CFC.sqrt (1 - dampedInv A c) x := by
  rw [posDefSqrt_eq_iff hA hA_lb hα]
  change CFC.sqrt (dampedInv A c) x =
    posDefInvSqrt A (((Real.sqrt c)⁻¹ : 𝕜) • CFC.sqrt (1 - dampedInv A c) x)
  rw [cfcSqrt_dampedInv_eq hA hA_lb hα hc, real_smul_op_apply, ContinuousLinearMap.comp_apply,
    ← (posDefInvSqrt A).map_smul, RCLike.ofReal_inv]

/-- Operator bound `‖A^{1/2} (I + c A)^{-1/2} x‖ ≤ (Real.sqrt c)⁻¹ * ‖x‖`. -/
theorem norm_posDefSqrt_cfcSqrt_dampedInv_le {A : H →ₗ.[𝕜] H} {α c : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) (hc : 0 < c) (x : H) :
    ‖posDefSqrt A ⟨CFC.sqrt (dampedInv A c) x,
      cfcSqrt_dampedInv_mem_posDefSqrt_domain hA hA_lb hα hc x⟩‖ ≤
      (Real.sqrt c)⁻¹ * ‖x‖ := by
  rw [posDefSqrt_cfcSqrt_dampedInv hA hA_lb hα hc x, norm_smul, norm_inv,
    RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg c)]
  have h1L_le : 1 - dampedInv A c ≤ (1 : H →L[𝕜] H) :=
    sub_le_self 1 (dampedInv_nonneg hA hA_lb hα.le hc.le)
  have hnorm_sqrt : ‖CFC.sqrt (1 - dampedInv A c)‖ ≤ 1 := by
    have h1L_le' : 1 - dampedInv A c ≤ (1 : ℝ) • (1 : H →L[𝕜] H) := by
      simpa [one_smul] using h1L_le
    simpa using ContinuousLinearMap.opNorm_cfcSqrt_le h1L_le'
  calc (Real.sqrt c)⁻¹ * ‖CFC.sqrt (1 - dampedInv A c) x‖
      ≤ (Real.sqrt c)⁻¹ * (‖CFC.sqrt (1 - dampedInv A c)‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ x)
          (inv_nonneg.mpr (Real.sqrt_nonneg c))
    _ ≤ (Real.sqrt c)⁻¹ * (1 * ‖x‖) := by gcongr
    _ = (Real.sqrt c)⁻¹ * ‖x‖ := by ring

/-- Cancellation identity
`invSqrt (1 - dampedInv A c) ∘L CFC.sqrt (dampedInv A c) = (Real.sqrt c)⁻¹ • posDefInvSqrt A`.
-/
theorem invSqrt_one_sub_dampedInv_dampedInv {A : H →ₗ.[𝕜] H} {α c : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) (hc : 0 < c) :
    ContinuousLinearMap.invSqrt (1 - dampedInv A c) ∘L CFC.sqrt (dampedInv A c) =
      (Real.sqrt c)⁻¹ • posDefInvSqrt A := by
  have h1L_sp := isStrictlyPositive_one_sub_dampedInv hA hA_lb hα hc
  have h1L_nn := h1L_sp.nonneg
  have hcomm_L : Commute (posDefInvSqrt A) (1 - dampedInv A c) :=
    (Commute.one_right _).sub_right (dampedInv_comm_posDefInvSqrt hA hA_lb hα hc.le).symm
  have hsa_1L : IsSelfAdjoint (1 - dampedInv A c) :=
    (isSelfAdjoint_iff.mpr (star_one (H →L[𝕜] H))).sub
      (isSelfAdjoint_dampedInv hA hA_lb hα.le hc.le)
  have hcomm_sqrt : Commute (posDefInvSqrt A) (CFC.sqrt (1 - dampedInv A c)) := by
    rw [CFC.sqrt_eq_real_sqrt _ h1L_nn, cfcₙ_eq_cfc]
    exact (hsa_1L.commute_cfc hcomm_L.symm Real.sqrt).symm
  rw [cfcSqrt_dampedInv_eq hA hA_lb hα hc, real_smul_op_eq, ContinuousLinearMap.comp_smul,
    ← real_smul_op_eq]
  congr 1
  change ContinuousLinearMap.invSqrt (1 - dampedInv A c) *
      (posDefInvSqrt A * CFC.sqrt (1 - dampedInv A c)) = posDefInvSqrt A
  rw [hcomm_sqrt.eq, ← mul_assoc]
  change (ContinuousLinearMap.invSqrt (1 - dampedInv A c) ∘L
      CFC.sqrt (1 - dampedInv A c)) * posDefInvSqrt A = posDefInvSqrt A
  rw [ContinuousLinearMap.invSqrt_comp_cfcSqrt h1L_sp, one_mul]

/-- Exact norm identity
`‖invSqrt (1 - dampedInv A c) (CFC.sqrt (dampedInv A c) x)‖` equals
`(Real.sqrt c)⁻¹ * ‖posDefInvSqrt A x‖`. -/
theorem norm_invSqrt_one_sub_dampedInv_dampedInv_eq {A : H →ₗ.[𝕜] H} {α c : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) (hc : 0 < c) (x : H) :
    ‖ContinuousLinearMap.invSqrt (1 - dampedInv A c) (CFC.sqrt (dampedInv A c) x)‖ =
      (Real.sqrt c)⁻¹ * ‖posDefInvSqrt A x‖ := by
  have hcomp := DFunLike.congr_fun (invSqrt_one_sub_dampedInv_dampedInv hA hA_lb hα hc) x
  rw [ContinuousLinearMap.comp_apply] at hcomp
  rw [hcomp, real_smul_op_apply, norm_smul, RCLike.norm_ofReal,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg c))]

/-- Norm bound
`‖invSqrt (1 - dampedInv A c) (CFC.sqrt (dampedInv A c) x)‖ ≤ (Real.sqrt (c * α))⁻¹ * ‖x‖`.
-/
theorem norm_invSqrt_one_sub_dampedInv_dampedInv_le {A : H →ₗ.[𝕜] H} {α c : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) (hc : 0 < c) (x : H) :
    ‖ContinuousLinearMap.invSqrt (1 - dampedInv A c) (CFC.sqrt (dampedInv A c) x)‖ ≤
      (Real.sqrt (c * α))⁻¹ * ‖x‖ := by
  rw [norm_invSqrt_one_sub_dampedInv_dampedInv_eq hA hA_lb hα hc x, Real.sqrt_mul hc.le,
    mul_inv]
  calc (Real.sqrt c)⁻¹ * ‖posDefInvSqrt A x‖
      ≤ (Real.sqrt c)⁻¹ * (‖posDefInvSqrt A‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ x)
          (inv_nonneg.mpr (Real.sqrt_nonneg c))
    _ ≤ (Real.sqrt c)⁻¹ * ((Real.sqrt α)⁻¹ * ‖x‖) := by
        gcongr
        exact norm_posDefInvSqrt_le hA hA_lb hα
    _ = ((Real.sqrt c)⁻¹ * (Real.sqrt α)⁻¹) * ‖x‖ := by ring

/-- `dampedInv A c` preserves `(posDefSqrt A).domain` for `0 < α` and `0 ≤ c`. -/
theorem dampedInv_mem_posDefSqrt_domain {A : H →ₗ.[𝕜] H} {α c : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) (hc : 0 ≤ c)
    (u : (posDefSqrt A).domain) :
    dampedInv A c (u : H) ∈ (posDefSqrt A).domain := by
  rw [mem_posDefSqrt_domain_iff]
  refine ⟨dampedInv A c (posDefSqrt A u), ?_⟩
  have hcomm := dampedInv_comm_posDefInvSqrt hA hA_lb hα hc
  have happ := DFunLike.congr_fun hcomm.eq (posDefSqrt A u)
  change dampedInv A c (posDefInvSqrt A (posDefSqrt A u)) =
    posDefInvSqrt A (dampedInv A c (posDefSqrt A u)) at happ
  rw [posDefInvSqrt_posDefSqrt] at happ
  exact happ.symm

/-- `posDefSqrt A` commutes with `dampedInv A c` on `(posDefSqrt A).domain`. -/
theorem posDefSqrt_dampedInv_comm {A : H →ₗ.[𝕜] H} {α c : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) (hc : 0 ≤ c)
    (u : (posDefSqrt A).domain) :
    posDefSqrt A ⟨dampedInv A c (u : H), dampedInv_mem_posDefSqrt_domain hA hA_lb hα hc u⟩ =
      dampedInv A c (posDefSqrt A u) := by
  rw [posDefSqrt_eq_iff hA hA_lb hα]
  have hcomm := dampedInv_comm_posDefInvSqrt hA hA_lb hα hc
  have happ := DFunLike.congr_fun hcomm.eq (posDefSqrt A u)
  change dampedInv A c (posDefInvSqrt A (posDefSqrt A u)) =
    posDefInvSqrt A (dampedInv A c (posDefSqrt A u)) at happ
  rwa [posDefInvSqrt_posDefSqrt] at happ

/-- `CFC.sqrt (dampedInv A c)` preserves `(posDefSqrt A).domain` for `0 < α` and `0 ≤ c`. -/
theorem cfcSqrt_dampedInv_mem_posDefSqrt_domain_of_mem {A : H →ₗ.[𝕜] H} {α c : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) (hc : 0 ≤ c)
    (u : (posDefSqrt A).domain) :
    CFC.sqrt (dampedInv A c) (u : H) ∈ (posDefSqrt A).domain := by
  have hsa := isSelfAdjoint_dampedInv hA hA_lb hα.le hc
  have hnn := dampedInv_nonneg hA hA_lb hα.le hc
  have hcomm : Commute (CFC.sqrt (dampedInv A c)) (posDefInvSqrt A) := by
    rw [CFC.sqrt_eq_real_sqrt _ hnn, cfcₙ_eq_cfc]
    exact hsa.commute_cfc (dampedInv_comm_posDefInvSqrt hA hA_lb hα hc) Real.sqrt
  rw [mem_posDefSqrt_domain_iff]
  refine ⟨CFC.sqrt (dampedInv A c) (posDefSqrt A u), ?_⟩
  have happ := DFunLike.congr_fun hcomm.eq (posDefSqrt A u)
  change CFC.sqrt (dampedInv A c) (posDefInvSqrt A (posDefSqrt A u)) =
    posDefInvSqrt A (CFC.sqrt (dampedInv A c) (posDefSqrt A u)) at happ
  rw [posDefInvSqrt_posDefSqrt] at happ
  exact happ.symm

/-- `posDefSqrt A` commutes with `CFC.sqrt (dampedInv A c)` on `(posDefSqrt A).domain`. -/
theorem posDefSqrt_cfcSqrt_dampedInv_comm {A : H →ₗ.[𝕜] H} {α c : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) (hc : 0 ≤ c)
    (u : (posDefSqrt A).domain) :
    posDefSqrt A ⟨CFC.sqrt (dampedInv A c) (u : H),
      cfcSqrt_dampedInv_mem_posDefSqrt_domain_of_mem hA hA_lb hα hc u⟩ =
      CFC.sqrt (dampedInv A c) (posDefSqrt A u) := by
  rw [posDefSqrt_eq_iff hA hA_lb hα]
  have hsa := isSelfAdjoint_dampedInv hA hA_lb hα.le hc
  have hnn := dampedInv_nonneg hA hA_lb hα.le hc
  have hcomm : Commute (CFC.sqrt (dampedInv A c)) (posDefInvSqrt A) := by
    rw [CFC.sqrt_eq_real_sqrt _ hnn, cfcₙ_eq_cfc]
    exact hsa.commute_cfc (dampedInv_comm_posDefInvSqrt hA hA_lb hα hc) Real.sqrt
  have happ := DFunLike.congr_fun hcomm.eq (posDefSqrt A u)
  change CFC.sqrt (dampedInv A c) (posDefInvSqrt A (posDefSqrt A u)) =
    posDefInvSqrt A (CFC.sqrt (dampedInv A c) (posDefSqrt A u)) at happ
  rwa [posDefInvSqrt_posDefSqrt] at happ

/-- Operator bound `‖A ⟨dampedInv A c x, _⟩‖ ≤ c⁻¹ * ‖x‖` for `0 ≤ α` and `0 < c`. -/
theorem norm_apply_dampedInv_le {A : H →ₗ.[𝕜] H} {α c : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 ≤ α) (hc : 0 < c) (x : H) :
    ‖A ⟨dampedInv A c x, dampedInv_mem_domain hA hA_lb hα hc x⟩‖ ≤ c⁻¹ * ‖x‖ := by
  rw [apply_dampedInv_eq hA hA_lb hα hc x, norm_smul, norm_inv, RCLike.norm_ofReal,
    abs_of_pos hc]
  have h1L_nn : 0 ≤ (1 : H →L[𝕜] H) - dampedInv A c :=
    sub_nonneg.mpr (dampedInv_le_one hA hA_lb hα hc.le)
  have h1L_le : (1 : H →L[𝕜] H) - dampedInv A c ≤ 1 :=
    sub_le_self 1 (dampedInv_nonneg hA hA_lb hα hc.le)
  have hnorm_1L : ‖(1 : H →L[𝕜] H) - dampedInv A c‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_le_iff_le_smul_one_of_nonneg h1L_nn zero_le_one).mpr
      (by simpa using h1L_le)
  have hsub : x - dampedInv A c x = ((1 : H →L[𝕜] H) - dampedInv A c) x := by
    simp [_root_.sub_apply]
  rw [hsub]
  calc c⁻¹ * ‖((1 : H →L[𝕜] H) - dampedInv A c) x‖
      ≤ c⁻¹ * (‖(1 : H →L[𝕜] H) - dampedInv A c‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ x) (inv_nonneg.mpr hc.le)
    _ ≤ c⁻¹ * (1 * ‖x‖) := by gcongr
    _ = c⁻¹ * ‖x‖ := by ring

/-- Norm bound `‖CFC.sqrt (dampedInv A c)‖ ≤ (Real.sqrt (1 + c * α))⁻¹`. -/
theorem norm_cfcSqrt_dampedInv_le {A : H →ₗ.[𝕜] H} {α c : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 ≤ α) (hc : 0 ≤ c) :
    ‖CFC.sqrt (dampedInv A c)‖ ≤ (Real.sqrt (1 + c * α))⁻¹ := by
  rw [← Real.sqrt_inv]
  exact ContinuousLinearMap.opNorm_cfcSqrt_le (dampedInv_le_inv_smul_one hA hA_lb hα hc)

/-- Contraction bound `‖CFC.sqrt (dampedInv A c)‖ ≤ 1`. -/
theorem norm_cfcSqrt_dampedInv_le_one {A : H →ₗ.[𝕜] H} {α c : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 ≤ α) (hc : 0 ≤ c) :
    ‖CFC.sqrt (dampedInv A c)‖ ≤ 1 := by
  refine (norm_cfcSqrt_dampedInv_le hA hA_lb hα hc).trans ?_
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by nlinarith))

/-- Norm bound
`‖posDefSqrt A ⟨dampedInv A c x, _⟩‖ ≤ (Real.sqrt (c * (1 + c * α)))⁻¹ * ‖x‖`. -/
theorem norm_posDefSqrt_dampedInv_le {A : H →ₗ.[𝕜] H} {α c : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) (hc : 0 < c) (x : H) :
    ‖posDefSqrt A ⟨dampedInv A c x,
      domain_le_posDefSqrt_domain hA hA_lb hα
        (dampedInv_mem_domain hA hA_lb hα.le hc x)⟩‖ ≤
      (Real.sqrt (c * (1 + c * α)))⁻¹ * ‖x‖ := by
  let u : (posDefSqrt A).domain :=
    ⟨CFC.sqrt (dampedInv A c) x, cfcSqrt_dampedInv_mem_posDefSqrt_domain hA hA_lb hα hc x⟩
  have heq : (⟨dampedInv A c x, domain_le_posDefSqrt_domain hA hA_lb hα
      (dampedInv_mem_domain hA hA_lb hα.le hc x)⟩ : (posDefSqrt A).domain) =
      ⟨CFC.sqrt (dampedInv A c) (u : H),
        cfcSqrt_dampedInv_mem_posDefSqrt_domain_of_mem hA hA_lb hα hc.le u⟩ := by
    ext
    dsimp [u]
    exact (DFunLike.congr_fun
      (ContinuousLinearMap.cfcSqrt_comp_cfcSqrt (dampedInv_nonneg hA hA_lb hα.le hc.le)) x).symm
  rw [heq, posDefSqrt_cfcSqrt_dampedInv_comm hA hA_lb hα hc.le u, Real.sqrt_mul hc.le, mul_inv,
    mul_comm (Real.sqrt c)⁻¹]
  calc ‖CFC.sqrt (dampedInv A c) (posDefSqrt A u)‖
      ≤ ‖CFC.sqrt (dampedInv A c)‖ * ‖posDefSqrt A u‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (Real.sqrt (1 + c * α))⁻¹ * ((Real.sqrt c)⁻¹ * ‖x‖) := by
        refine mul_le_mul (norm_cfcSqrt_dampedInv_le hA hA_lb hα.le hc.le)
          (norm_posDefSqrt_cfcSqrt_dampedInv_le hA hA_lb hα hc x)
          (norm_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = ((Real.sqrt (1 + c * α))⁻¹ * (Real.sqrt c)⁻¹) * ‖x‖ := by ring

end FunctionalCalculus

end DampedResolvent

end LinearPMap
