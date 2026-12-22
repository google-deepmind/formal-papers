/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.QuasiNewton
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Limited-Memory Inverse BFGS (L-BFGS) and Nocedal–Wright Two-Loop Recursion

Operator-theoretic foundations for limited-memory inverse BFGS (L-BFGS) quasi-Newton maps on a real
inner product space `H`, formulated directly on continuous linear operators `H →L[ℝ] H` with
curvature memory stored as `List (H × H)` (newest curvature pair `(s, y)` at the head).

## Main definitions

* `PaperLib.Optimization.invBfgsFactorOp`, `PaperLib.Optimization.invBfgsAdjFactorOp`,
  `PaperLib.Optimization.invBfgsStepOp`: right/left congruence factors and single rank-two
  inverse-BFGS continuous linear operator update on `H`.
* `PaperLib.Optimization.lbfgsOp`, `PaperLib.Optimization.lbfgsTwoLoopOp`: recursive L-BFGS
  operator and Nocedal–Wright two-loop recursion.
* `PaperLib.Optimization.lbfgsPush`: curvature-guarded bounded-memory L-BFGS history update.
* `PaperLib.Optimization.lbfgsDotEval`, `PaperLib.Optimization.lbfgsAxpyEval`,
  `PaperLib.Optimization.lbfgsUnitPairs`, `PaperLib.Optimization.lbfgsTwoLoopEval`:
  unit-curvature normalization and scalar-multiplication-instrumented two-loop evaluator on
  `EuclideanSpace ℝ (Fin n)`.

## Main results

* **Single inverse-BFGS update**: adjointness (`inner_invBfgsAdjFactorOp_eq`), annihilation
  (`invBfgsFactorOp_apply_right`, `invBfgsAdjFactorOp_apply_left`), inverse secant equation
  (`invBfgsStepOp_apply_right`), rescaling invariance (`invBfgsFactorOp_smul_eq`,
  `invBfgsAdjFactorOp_smul_eq`, `invBfgsStepOp_smul_eq`, `invBfgsStepOp_sqrt_inv_smul_eq`),
  symmetry preservation (`isSymmetric_invBfgsStepOp`), quadratic form decomposition
  (`inner_invBfgsStepOp_self`), and hereditary positive definiteness (`posDef_invBfgsStepOp`).
* **Recursive L-BFGS operator and two-loop recursion**: exact equivalence
  (`lbfgsTwoLoopOp_eq_lbfgsOp`), pairwise and unit-curvature rescaling invariance
  (`lbfgsOp_map_smul_eq`, `lbfgsTwoLoopOp_map_smul_eq`, `lbfgsOp_map_sqrt_inv_smul_eq`), linearity
  and continuity (`lbfgsTwoLoopOp_zero`, `lbfgsTwoLoopOp_add`, `lbfgsTwoLoopOp_smul`,
  `continuous_lbfgsTwoLoopOp`), symmetry (`isSymmetric_lbfgsOp`, `inner_lbfgsOp_comm`), positive
  definiteness (`inner_lbfgsOp_self_pos`, `inner_lbfgsTwoLoopOp_self_pos`), invertibility
  (`injective_lbfgsOp`, `bijective_lbfgsOp`), inverse secant equations (`lbfgsOp_cons_secant`,
  `lbfgsTwoLoopOp_cons_secant`), and bounded-memory push invariants (`length_lbfgsPush_le`,
  `forall_inner_pos_lbfgsPush`, `lbfgsOp_lbfgsPush_secant`, `lbfgsTwoLoopOp_lbfgsPush_secant`).
* **Operation count and Euclidean matrix bridge**: `lbfgsTwoLoopEval_fst_eq_lbfgsTwoLoopOp`,
  `lbfgsTwoLoopEval_snd_eq`, `lbfgsTwoLoopEval_snd_le_of_length_le`, `lbfgsTwoLoopEval_lbfgsPush`,
  `invBfgsStepOp_toEuclideanCLM`, `lbfgsOp_singleton_eq_bfgsInvUpdate`, and
  `lbfgsTwoLoopOp_singleton_eq_bfgsInvUpdate_mulVec`.

## References

* D. C. Liu and J. Nocedal, *On the limited memory BFGS method for large scale optimization*,
  Math. Program. 45 (1989), 503–528, doi:10.1007/bf01589116.
* J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006,
  doi:10.1007/978-0-387-40065-5.
* D. G. Luenberger and Y. Ye, *Linear and Nonlinear Programming*, 3rd ed., Springer, 2008,
  doi:10.1007/978-0-387-74503-9.
* A. Beck, *First-Order Methods in Optimization*, SIAM, 2017,
  doi:10.1137/1.9781611974997.
* L. Stella, A. Themelis, P. Sopasakis, and P. Patrinos, *A simple and efficient algorithm for
  nonlinear model predictive control*, 2017 IEEE 56th Annual Conference on Decision and Control
  (CDC), doi:10.1109/cdc.2017.8263933.
* Ajay Sathya, Pantelis Sopasakis, Ruben Van Parys, Andreas Themelis, Goele Pipeleers, et al.,
  *Embedded nonlinear model predictive control for obstacle avoidance using PANOC*,
  arXiv:1904.10546 (2019) (source licensed under CC BY 4.0).
-/

public section

open scoped RealInnerProductSpace
open Optimization

namespace PaperLib.Optimization

/-! ### Single Inverse-BFGS Continuous Linear Operator Update -/

section SingleStep

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Right congruence factor `V_{s, y} v = v - (⟪s, y⟫⁻¹ * ⟪s, v⟫) • y` of a single inverse-BFGS
operator update on a real inner product space `H`. -/
noncomputable def invBfgsFactorOp (s y : H) : H →L[ℝ] H :=
  ContinuousLinearMap.id ℝ H - ⟪s, y⟫⁻¹ • (innerSL ℝ s).smulRight y

/-- Definitional unfolding of `PaperLib.Optimization.invBfgsFactorOp`. -/
theorem invBfgsFactorOp_def (s y : H) :
    invBfgsFactorOp s y =
      ContinuousLinearMap.id ℝ H - ⟪s, y⟫⁻¹ • (innerSL ℝ s).smulRight y := by rfl

@[simp, grind =]
theorem invBfgsFactorOp_apply (s y v : H) :
    invBfgsFactorOp s y v = v - (⟪s, y⟫⁻¹ * ⟪s, v⟫) • y := by
  simp only [invBfgsFactorOp_def, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]

/-- Left (adjoint) congruence factor `V_{s, y}^* w = w - (⟪s, y⟫⁻¹ * ⟪y, w⟫) • s` of a single
inverse-BFGS operator update on a real inner product space `H`. -/
noncomputable def invBfgsAdjFactorOp (s y : H) : H →L[ℝ] H :=
  ContinuousLinearMap.id ℝ H - ⟪s, y⟫⁻¹ • (innerSL ℝ y).smulRight s

/-- Definitional unfolding of `PaperLib.Optimization.invBfgsAdjFactorOp`. -/
theorem invBfgsAdjFactorOp_def (s y : H) :
    invBfgsAdjFactorOp s y =
      ContinuousLinearMap.id ℝ H - ⟪s, y⟫⁻¹ • (innerSL ℝ y).smulRight s := by rfl

@[simp, grind =]
theorem invBfgsAdjFactorOp_apply (s y w : H) :
    invBfgsAdjFactorOp s y w = w - (⟪s, y⟫⁻¹ * ⟪y, w⟫) • s := by
  simp only [invBfgsAdjFactorOp_def, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]

/-- Single **inverse-BFGS continuous linear operator update**:
`A⁺ = V_{s, y}^* ∘ A ∘ V_{s, y} + ⟪s, y⟫⁻¹ • (s ⊗ s)`. -/
noncomputable def invBfgsStepOp (s y : H) (A : H →L[ℝ] H) : H →L[ℝ] H :=
  (invBfgsAdjFactorOp s y).comp (A.comp (invBfgsFactorOp s y)) +
    ⟪s, y⟫⁻¹ • (innerSL ℝ s).smulRight s

/-- Definitional unfolding of `PaperLib.Optimization.invBfgsStepOp`. -/
theorem invBfgsStepOp_def (s y : H) (A : H →L[ℝ] H) :
    invBfgsStepOp s y A =
      (invBfgsAdjFactorOp s y).comp (A.comp (invBfgsFactorOp s y)) +
        ⟪s, y⟫⁻¹ • (innerSL ℝ s).smulRight s := by rfl

@[simp, grind =]
theorem invBfgsStepOp_apply (s y : H) (A : H →L[ℝ] H) (v : H) :
    invBfgsStepOp s y A v =
      invBfgsAdjFactorOp s y (A (invBfgsFactorOp s y v)) + (⟪s, y⟫⁻¹ * ⟪s, v⟫) • s := by
  simp only [invBfgsStepOp_def, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]

/-- Adjointness of `PaperLib.Optimization.invBfgsAdjFactorOp` and
`PaperLib.Optimization.invBfgsFactorOp`:
`⟪invBfgsAdjFactorOp s y w, v⟫ = ⟪w, invBfgsFactorOp s y v⟫`. -/
theorem inner_invBfgsAdjFactorOp_eq (s y w v : H) :
    ⟪invBfgsAdjFactorOp s y w, v⟫ = ⟪w, invBfgsFactorOp s y v⟫ := by
  simp only [invBfgsAdjFactorOp_apply, invBfgsFactorOp_apply, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, conj_trivial, real_inner_comm w y]
  ring

/-- `PaperLib.Optimization.invBfgsFactorOp` annihilates `y` whenever `⟪s, y⟫ ≠ 0`. -/
theorem invBfgsFactorOp_apply_right {s y : H} (hsy : ⟪s, y⟫ ≠ 0) :
    invBfgsFactorOp s y y = 0 := by
  rw [invBfgsFactorOp_apply, inv_mul_cancel₀ hsy, one_smul, sub_self]

/-- `PaperLib.Optimization.invBfgsAdjFactorOp` annihilates `s` whenever `⟪s, y⟫ ≠ 0`. -/
theorem invBfgsAdjFactorOp_apply_left {s y : H} (hsy : ⟪s, y⟫ ≠ 0) :
    invBfgsAdjFactorOp s y s = 0 := by
  have hys : ⟪y, s⟫ = ⟪s, y⟫ := real_inner_comm s y
  rw [invBfgsAdjFactorOp_apply, hys, inv_mul_cancel₀ hsy, one_smul, sub_self]

/-- **Inverse secant equation** for a single operator update:
`invBfgsStepOp s y A y = s` whenever `⟪s, y⟫ ≠ 0`. -/
theorem invBfgsStepOp_apply_right {s y : H} (A : H →L[ℝ] H) (hsy : ⟪s, y⟫ ≠ 0) :
    invBfgsStepOp s y A y = s := by
  rw [invBfgsStepOp_apply, invBfgsFactorOp_apply_right hsy, map_zero, map_zero, zero_add,
    inv_mul_cancel₀ hsy, one_smul]

private lemma inv_mul_smul_cancel {c a b : ℝ} (hc : c ≠ 0) :
    (c * (c * a))⁻¹ * (c * b) * c = a⁻¹ * b := by
  rw [mul_inv, mul_inv]
  calc
    c⁻¹ * (c⁻¹ * a⁻¹) * (c * b) * c = (c⁻¹ * c) * (c⁻¹ * c) * (a⁻¹ * b) := by ring
    _ = a⁻¹ * b := by rw [inv_mul_cancel₀ hc, one_mul, one_mul]

/-- Scale invariance of `PaperLib.Optimization.invBfgsFactorOp`: rescaling both `s` and `y` by any
nonzero scalar `c : ℝ` leaves `invBfgsFactorOp s y` unchanged. -/
theorem invBfgsFactorOp_smul_eq {c : ℝ} (hc : c ≠ 0) (s y : H) :
    invBfgsFactorOp (c • s) (c • y) = invBfgsFactorOp s y := by
  ext v
  simp only [invBfgsFactorOp_apply, inner_smul_left, inner_smul_right, conj_trivial, smul_smul,
    inv_mul_smul_cancel hc]

/-- Scale invariance of `PaperLib.Optimization.invBfgsAdjFactorOp`: rescaling both `s` and `y` by
any nonzero scalar `c : ℝ` leaves `invBfgsAdjFactorOp s y` unchanged. -/
theorem invBfgsAdjFactorOp_smul_eq {c : ℝ} (hc : c ≠ 0) (s y : H) :
    invBfgsAdjFactorOp (c • s) (c • y) = invBfgsAdjFactorOp s y := by
  ext w
  simp only [invBfgsAdjFactorOp_apply, inner_smul_left, inner_smul_right, conj_trivial, smul_smul,
    inv_mul_smul_cancel hc]

/-- **Scale invariance** of `PaperLib.Optimization.invBfgsStepOp`: rescaling both `s` and `y` by
any nonzero scalar `c : ℝ` leaves `invBfgsStepOp s y A` unchanged. -/
theorem invBfgsStepOp_smul_eq {c : ℝ} (hc : c ≠ 0) (s y : H) (A : H →L[ℝ] H) :
    invBfgsStepOp (c • s) (c • y) A = invBfgsStepOp s y A := by
  ext v
  simp only [invBfgsStepOp_apply, invBfgsFactorOp_smul_eq hc, invBfgsAdjFactorOp_smul_eq hc,
    inner_smul_left, inner_smul_right, conj_trivial, smul_smul, inv_mul_smul_cancel hc]

/-- Unit-curvature square-root rescaling of `PaperLib.Optimization.invBfgsStepOp`: when
`0 < ⟪s, y⟫`, rescaling `(s, y)` by `√(⟪s, y⟫⁻¹)` leaves `invBfgsStepOp s y A` unchanged. -/
theorem invBfgsStepOp_sqrt_inv_smul_eq {s y : H} (hsy : 0 < ⟪s, y⟫) (A : H →L[ℝ] H) :
    invBfgsStepOp (Real.sqrt ⟪s, y⟫⁻¹ • s) (Real.sqrt ⟪s, y⟫⁻¹ • y) A = invBfgsStepOp s y A :=
  invBfgsStepOp_smul_eq (Real.sqrt_pos.mpr (inv_pos.mpr hsy)).ne' s y A

/-- Symmetry preservation of `PaperLib.Optimization.invBfgsStepOp`: if `A` is symmetric on `H`, then
`invBfgsStepOp s y A` is symmetric on `H`. -/
theorem isSymmetric_invBfgsStepOp {s y : H} {A : H →L[ℝ] H}
    (hA : (A : H →ₗ[ℝ] H).IsSymmetric) :
    (invBfgsStepOp s y A : H →ₗ[ℝ] H).IsSymmetric := by
  intro u v
  change ⟪invBfgsStepOp s y A u, v⟫ = ⟪u, invBfgsStepOp s y A v⟫
  have h1 : ⟪u, invBfgsAdjFactorOp s y (A (invBfgsFactorOp s y v))⟫ =
      ⟪A (invBfgsFactorOp s y u), invBfgsFactorOp s y v⟫ := by
    rw [real_inner_comm, inner_invBfgsAdjFactorOp_eq, real_inner_comm, ← hA.apply_clm]
  rw [invBfgsStepOp_apply, invBfgsStepOp_apply, inner_add_left, inner_add_right,
    inner_invBfgsAdjFactorOp_eq, h1, inner_smul_left, inner_smul_right, conj_trivial,
    real_inner_comm s u]
  ring

/-- Quadratic form decomposition of `PaperLib.Optimization.invBfgsStepOp`:
`⟪invBfgsStepOp s y A v, v⟫` equals
`⟪A (invBfgsFactorOp s y v), invBfgsFactorOp s y v⟫ + ⟪s, y⟫⁻¹ * ⟪s, v⟫ ^ 2`. -/
theorem inner_invBfgsStepOp_self (s y : H) (A : H →L[ℝ] H) (v : H) :
    ⟪invBfgsStepOp s y A v, v⟫ =
      ⟪A (invBfgsFactorOp s y v), invBfgsFactorOp s y v⟫ + ⟪s, y⟫⁻¹ * ⟪s, v⟫ ^ 2 := by
  rw [invBfgsStepOp_apply, inner_add_left, inner_invBfgsAdjFactorOp_eq, inner_smul_left,
    conj_trivial]
  ring

/-- **Hereditary positive definiteness** of `PaperLib.Optimization.invBfgsStepOp`: if
`0 < ⟪A v, v⟫` for every nonzero `v` and `0 < ⟪s, y⟫`, then `0 < ⟪invBfgsStepOp s y A v, v⟫` for
every nonzero `v`. (Symmetry of `A` is not required; combine with
`PaperLib.Optimization.isSymmetric_invBfgsStepOp` when symmetry is also desired.) -/
theorem posDef_invBfgsStepOp {s y : H} {A : H →L[ℝ] H}
    (hA : ∀ v : H, v ≠ 0 → 0 < ⟪A v, v⟫) (hsy : 0 < ⟪s, y⟫)
    {v : H} (hv : v ≠ 0) :
    0 < ⟪invBfgsStepOp s y A v, v⟫ := by
  rw [inner_invBfgsStepOp_self]
  set z : H := invBfgsFactorOp s y v
  have hAz_nonneg : 0 ≤ ⟪A z, z⟫ := by
    by_cases hz : z = 0
    · simp [hz]
    · exact (hA z hz).le
  by_cases hsv : ⟪s, v⟫ = 0
  · have hzv : z = v := by simp [z, invBfgsFactorOp_apply, hsv]
    have hpos : 0 < ⟪A z, z⟫ := hzv ▸ hA v hv
    rw [hsv]
    linarith
  · have hterm : 0 < ⟪s, y⟫⁻¹ * ⟪s, v⟫ ^ 2 :=
      mul_pos (inv_pos.mpr hsy) (sq_pos_of_ne_zero hsv)
    linarith

end SingleStep

/-! ### Recursive L-BFGS Operator and Nocedal–Wright Two-Loop Recursion -/

section LBFGS

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Recursive **limited-memory inverse-BFGS (L-BFGS) operator** generated from an initial
continuous linear operator `H₀` and curvature history `pairs : List (H × H)` with the newest
pair `(s, y)` stored at the head of the list. -/
noncomputable def lbfgsOp (H₀ : H →L[ℝ] H) : List (H × H) → (H →L[ℝ] H)
  | [] => H₀
  | (s, y) :: rest => invBfgsStepOp s y (lbfgsOp H₀ rest)

@[simp, grind =]
theorem lbfgsOp_nil (H₀ : H →L[ℝ] H) : lbfgsOp H₀ [] = H₀ := by rfl

@[simp, grind =]
theorem lbfgsOp_cons (H₀ : H →L[ℝ] H) (s y : H) (rest : List (H × H)) :
    lbfgsOp H₀ ((s, y) :: rest) = invBfgsStepOp s y (lbfgsOp H₀ rest) := by rfl

/-- **Nocedal–Wright L-BFGS two-loop recursion** applied to a vector `q : H`, with initial
operator `H₀` and curvature history `pairs : List (H × H)` (newest pair at the head). -/
noncomputable def lbfgsTwoLoopOp (H₀ : H →L[ℝ] H) : List (H × H) → H → H
  | [], q => H₀ q
  | (s, y) :: rest, q =>
    let ρ := ⟪s, y⟫⁻¹
    let α := ρ * ⟪s, q⟫
    let r := lbfgsTwoLoopOp H₀ rest (q - α • y)
    let β := ρ * ⟪y, r⟫
    r + (α - β) • s

@[simp, grind =]
theorem lbfgsTwoLoopOp_nil (H₀ : H →L[ℝ] H) (q : H) :
    lbfgsTwoLoopOp H₀ [] q = H₀ q := by rfl

/-- Definitional recursion step of `PaperLib.Optimization.lbfgsTwoLoopOp`. -/
theorem lbfgsTwoLoopOp_cons_def (H₀ : H →L[ℝ] H) (s y : H) (rest : List (H × H)) (q : H) :
    lbfgsTwoLoopOp H₀ ((s, y) :: rest) q =
      let ρ := ⟪s, y⟫⁻¹
      let α := ρ * ⟪s, q⟫
      let r := lbfgsTwoLoopOp H₀ rest (q - α • y)
      let β := ρ * ⟪y, r⟫
      r + (α - β) • s := by rfl

@[simp, grind =]
theorem lbfgsTwoLoopOp_cons (H₀ : H →L[ℝ] H) (s y : H) (rest : List (H × H)) (q : H) :
    lbfgsTwoLoopOp H₀ ((s, y) :: rest) q =
      lbfgsTwoLoopOp H₀ rest (q - (⟪s, y⟫⁻¹ * ⟪s, q⟫) • y) +
        (⟪s, y⟫⁻¹ * ⟪s, q⟫ -
          ⟪s, y⟫⁻¹ * ⟪y, lbfgsTwoLoopOp H₀ rest (q - (⟪s, y⟫⁻¹ * ⟪s, q⟫) • y)⟫) • s := by rfl

/-- **Exact operator equivalence**: the Nocedal–Wright two-loop recursion `lbfgsTwoLoopOp H₀ pairs
q` computes the exact action `lbfgsOp H₀ pairs q` of the recursively updated L-BFGS operator. -/
theorem lbfgsTwoLoopOp_eq_lbfgsOp (H₀ : H →L[ℝ] H) (pairs : List (H × H)) (q : H) :
    lbfgsTwoLoopOp H₀ pairs q = lbfgsOp H₀ pairs q := by
  induction pairs generalizing q with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨s, y⟩
    rw [lbfgsTwoLoopOp_cons, lbfgsOp_cons, invBfgsStepOp_apply, invBfgsAdjFactorOp_apply,
      invBfgsFactorOp_apply, ih, sub_smul]
    abel

/-- **Pairwise scale invariance** of `PaperLib.Optimization.lbfgsOp`: multiplying each stored pair
`(s, y)` in `pairs` by a nonzero scalar `c (s, y)` leaves `lbfgsOp H₀ pairs` unchanged. -/
theorem lbfgsOp_map_smul_eq (H₀ : H →L[ℝ] H) (c : H × H → ℝ) (pairs : List (H × H))
    (hc : ∀ p ∈ pairs, c p ≠ 0) :
    lbfgsOp H₀ (pairs.map fun p ↦ (c p • p.1, c p • p.2)) = lbfgsOp H₀ pairs := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨s, y⟩
    simp only [List.map_cons, lbfgsOp_cons]
    rw [ih (fun q hq ↦ hc q (List.mem_cons_of_mem _ hq)),
      invBfgsStepOp_smul_eq (hc (s, y) List.mem_cons_self)]

/-- Pairwise scale invariance of `PaperLib.Optimization.lbfgsTwoLoopOp`: multiplying each stored
pair `(s, y)` in `pairs` by a nonzero scalar `c (s, y)` leaves `lbfgsTwoLoopOp H₀ pairs q`
unchanged. -/
theorem lbfgsTwoLoopOp_map_smul_eq (H₀ : H →L[ℝ] H) (c : H × H → ℝ) (pairs : List (H × H))
    (hc : ∀ p ∈ pairs, c p ≠ 0) (q : H) :
    lbfgsTwoLoopOp H₀ (pairs.map fun p ↦ (c p • p.1, c p • p.2)) q = lbfgsTwoLoopOp H₀ pairs q := by
  rw [lbfgsTwoLoopOp_eq_lbfgsOp, lbfgsTwoLoopOp_eq_lbfgsOp, lbfgsOp_map_smul_eq H₀ c pairs hc]

/-- **Unit-curvature rescaling invariance**: when every stored pair in `pairs` satisfies
`0 < ⟪p.1, p.2⟫`, replacing each `(s, y)` by `(√(⟪s, y⟫⁻¹) • s, √(⟪s, y⟫⁻¹) • y)` preserves list
length, normalizes every stored inner product to `1`, and leaves both
`PaperLib.Optimization.lbfgsOp` and `PaperLib.Optimization.lbfgsTwoLoopOp` unchanged. -/
theorem lbfgsOp_map_sqrt_inv_smul_eq (H₀ : H →L[ℝ] H) {pairs : List (H × H)}
    (hpairs : ∀ p ∈ pairs, 0 < ⟪p.1, p.2⟫) :
    let normalized :=
      pairs.map fun p ↦ (Real.sqrt ⟪p.1, p.2⟫⁻¹ • p.1, Real.sqrt ⟪p.1, p.2⟫⁻¹ • p.2)
    normalized.length = pairs.length ∧
      (∀ p ∈ normalized, ⟪p.1, p.2⟫ = 1) ∧
      lbfgsOp H₀ normalized = lbfgsOp H₀ pairs ∧
      ∀ q : H, lbfgsTwoLoopOp H₀ normalized q = lbfgsTwoLoopOp H₀ pairs q := by
  intro normalized
  have hc : ∀ p ∈ pairs, Real.sqrt ⟪p.1, p.2⟫⁻¹ ≠ 0 := fun p hp ↦
    (Real.sqrt_pos.mpr (inv_pos.mpr (hpairs p hp))).ne'
  have hunit : ∀ p ∈ normalized, ⟪p.1, p.2⟫ = 1 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨⟨s, y⟩, hmem, rfl⟩
    have hsy : 0 < ⟪s, y⟫ := hpairs (s, y) hmem
    simp only [inner_smul_left, inner_smul_right, conj_trivial]
    rw [← mul_assoc, Real.mul_self_sqrt (inv_nonneg.mpr hsy.le), inv_mul_cancel₀ hsy.ne']
  exact ⟨List.length_map _, hunit,
    lbfgsOp_map_smul_eq H₀ (fun p ↦ Real.sqrt ⟪p.1, p.2⟫⁻¹) pairs hc,
    lbfgsTwoLoopOp_map_smul_eq H₀ (fun p ↦ Real.sqrt ⟪p.1, p.2⟫⁻¹) pairs hc⟩

/-- Vanishing of `PaperLib.Optimization.lbfgsTwoLoopOp` at the zero vector. -/
@[simp, grind =]
theorem lbfgsTwoLoopOp_zero (H₀ : H →L[ℝ] H) (pairs : List (H × H)) :
    lbfgsTwoLoopOp H₀ pairs 0 = 0 := by
  rw [lbfgsTwoLoopOp_eq_lbfgsOp, map_zero]

/-- Additivity of `PaperLib.Optimization.lbfgsTwoLoopOp` in its input vector. -/
theorem lbfgsTwoLoopOp_add (H₀ : H →L[ℝ] H) (pairs : List (H × H)) (u v : H) :
    lbfgsTwoLoopOp H₀ pairs (u + v) = lbfgsTwoLoopOp H₀ pairs u + lbfgsTwoLoopOp H₀ pairs v := by
  simp only [lbfgsTwoLoopOp_eq_lbfgsOp, map_add]

/-- Homogeneity of `PaperLib.Optimization.lbfgsTwoLoopOp` in its input vector. -/
theorem lbfgsTwoLoopOp_smul (H₀ : H →L[ℝ] H) (pairs : List (H × H)) (c : ℝ) (u : H) :
    lbfgsTwoLoopOp H₀ pairs (c • u) = c • lbfgsTwoLoopOp H₀ pairs u := by
  simp only [lbfgsTwoLoopOp_eq_lbfgsOp, map_smul]

/-- Continuity of `PaperLib.Optimization.lbfgsTwoLoopOp H₀ pairs` on `H`. -/
@[fun_prop]
theorem continuous_lbfgsTwoLoopOp (H₀ : H →L[ℝ] H) (pairs : List (H × H)) :
    Continuous (lbfgsTwoLoopOp H₀ pairs) := by
  have heq : lbfgsTwoLoopOp H₀ pairs = lbfgsOp H₀ pairs :=
    funext (lbfgsTwoLoopOp_eq_lbfgsOp H₀ pairs)
  rw [heq]
  exact (lbfgsOp H₀ pairs).continuous

/-- Symmetry preservation of `PaperLib.Optimization.lbfgsOp`: if `H₀` is symmetric on `H`, then
`lbfgsOp H₀ pairs` is symmetric on `H` for every curvature memory `pairs`. -/
theorem isSymmetric_lbfgsOp {H₀ : H →L[ℝ] H} (hH₀ : (H₀ : H →ₗ[ℝ] H).IsSymmetric)
    (pairs : List (H × H)) : (lbfgsOp H₀ pairs : H →ₗ[ℝ] H).IsSymmetric := by
  induction pairs with
  | nil => exact hH₀
  | cons p rest ih =>
    rcases p with ⟨s, y⟩
    rw [lbfgsOp_cons]
    exact isSymmetric_invBfgsStepOp ih

/-- Pointwise symmetry of `PaperLib.Optimization.lbfgsOp`: if `H₀` is symmetric on `H`, then
`⟪lbfgsOp H₀ pairs u, v⟫ = ⟪u, lbfgsOp H₀ pairs v⟫` for all `u, v : H`. -/
theorem inner_lbfgsOp_comm {H₀ : H →L[ℝ] H} (hH₀ : (H₀ : H →ₗ[ℝ] H).IsSymmetric)
    (pairs : List (H × H)) (u v : H) :
    ⟪lbfgsOp H₀ pairs u, v⟫ = ⟪u, lbfgsOp H₀ pairs v⟫ :=
  isSymmetric_lbfgsOp hH₀ pairs u v

/-- **Positive definiteness of `PaperLib.Optimization.lbfgsOp`**: if `0 < ⟪H₀ v, v⟫` for all
`v ≠ 0` and every stored pair satisfies `0 < ⟪p.1, p.2⟫`, then `0 < ⟪lbfgsOp H₀ pairs v, v⟫` for
all `v ≠ 0`. -/
theorem inner_lbfgsOp_self_pos {H₀ : H →L[ℝ] H}
    (hH₀ : ∀ v : H, v ≠ 0 → 0 < ⟪H₀ v, v⟫)
    {pairs : List (H × H)} (hpairs : ∀ p ∈ pairs, 0 < ⟪p.1, p.2⟫)
    {v : H} (hv : v ≠ 0) :
    0 < ⟪lbfgsOp H₀ pairs v, v⟫ := by
  induction pairs generalizing v with
  | nil => exact hH₀ v hv
  | cons p rest ih =>
    rcases p with ⟨s, y⟩
    rw [lbfgsOp_cons]
    exact posDef_invBfgsStepOp
      (fun u hu ↦ ih (fun q hq ↦ hpairs q (List.mem_cons_of_mem _ hq)) hu)
      (hpairs (s, y) List.mem_cons_self) hv

/-- Positive definiteness of `PaperLib.Optimization.lbfgsTwoLoopOp` under positive curvature
pairs. -/
theorem inner_lbfgsTwoLoopOp_self_pos {H₀ : H →L[ℝ] H}
    (hH₀ : ∀ v : H, v ≠ 0 → 0 < ⟪H₀ v, v⟫)
    {pairs : List (H × H)} (hpairs : ∀ p ∈ pairs, 0 < ⟪p.1, p.2⟫)
    {v : H} (hv : v ≠ 0) :
    0 < ⟪lbfgsTwoLoopOp H₀ pairs v, v⟫ := by
  rw [lbfgsTwoLoopOp_eq_lbfgsOp]
  exact inner_lbfgsOp_self_pos hH₀ hpairs hv

/-- Injectivity of `PaperLib.Optimization.lbfgsOp` on a general real inner product space `H` when
`H₀` is strictly positive definite and every stored curvature pair satisfies `0 < ⟪p.1, p.2⟫`. -/
theorem injective_lbfgsOp {H₀ : H →L[ℝ] H}
    (hH₀ : ∀ v : H, v ≠ 0 → 0 < ⟪H₀ v, v⟫)
    {pairs : List (H × H)} (hpairs : ∀ p ∈ pairs, 0 < ⟪p.1, p.2⟫) :
    Function.Injective (lbfgsOp H₀ pairs) := by
  intro u v huv
  by_contra hne
  have hpos := inner_lbfgsOp_self_pos hH₀ hpairs (sub_ne_zero.mpr hne)
  rw [map_sub, huv, sub_self, inner_zero_left] at hpos
  exact lt_irrefl 0 hpos

/-- Bijectivity (invertibility) of `PaperLib.Optimization.lbfgsOp` on a finite-dimensional real
inner product space `H` when `H₀` is strictly positive definite and every stored pair satisfies
`0 < ⟪p.1, p.2⟫`. -/
theorem bijective_lbfgsOp [FiniteDimensional ℝ H] {H₀ : H →L[ℝ] H}
    (hH₀ : ∀ v : H, v ≠ 0 → 0 < ⟪H₀ v, v⟫)
    {pairs : List (H × H)} (hpairs : ∀ p ∈ pairs, 0 < ⟪p.1, p.2⟫) :
    Function.Bijective (lbfgsOp H₀ pairs) := by
  have hinj : Function.Injective (lbfgsOp H₀ pairs : H →ₗ[ℝ] H) :=
    injective_lbfgsOp hH₀ hpairs
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- **Inverse secant condition** for `PaperLib.Optimization.lbfgsOp`: the most recent curvature pair
`(s, y)` at the head of the memory satisfies `lbfgsOp H₀ ((s, y) :: rest) y = s` whenever
`⟪s, y⟫ ≠ 0`. -/
theorem lbfgsOp_cons_secant (H₀ : H →L[ℝ] H) {s y : H} (rest : List (H × H))
    (hsy : ⟪s, y⟫ ≠ 0) :
    lbfgsOp H₀ ((s, y) :: rest) y = s := by
  rw [lbfgsOp_cons, invBfgsStepOp_apply_right _ hsy]

/-- **Inverse secant condition** for `PaperLib.Optimization.lbfgsTwoLoopOp`:
`lbfgsTwoLoopOp H₀ ((s, y) :: rest) y = s` whenever `⟪s, y⟫ ≠ 0`. -/
theorem lbfgsTwoLoopOp_cons_secant (H₀ : H →L[ℝ] H) {s y : H} (rest : List (H × H))
    (hsy : ⟪s, y⟫ ≠ 0) :
    lbfgsTwoLoopOp H₀ ((s, y) :: rest) y = s := by
  rw [lbfgsTwoLoopOp_eq_lbfgsOp, lbfgsOp_cons_secant H₀ rest hsy]

/-! ### Curvature-Guarded Bounded-Memory Update -/

/-- Curvature-guarded bounded-memory L-BFGS history update: prepends `(s, y)` to `pairs` when
`0 < ⟪s, y⟫` and truncates to length at most `μ`; skips `(s, y)` when `⟪s, y⟫ ≤ 0`. -/
noncomputable def lbfgsPush (μ : ℕ) (pairs : List (H × H)) (s y : H) : List (H × H) :=
  if 0 < ⟪s, y⟫ then ((s, y) :: pairs).take μ else pairs.take μ

/-- Definitional unfolding of `PaperLib.Optimization.lbfgsPush`. -/
theorem lbfgsPush_def (μ : ℕ) (pairs : List (H × H)) (s y : H) :
    lbfgsPush μ pairs s y =
      if 0 < ⟪s, y⟫ then ((s, y) :: pairs).take μ else pairs.take μ := by rfl

/-- Acceptance branch of `PaperLib.Optimization.lbfgsPush` when `0 < ⟪s, y⟫`. -/
theorem lbfgsPush_of_pos (μ : ℕ) (pairs : List (H × H)) {s y : H} (hsy : 0 < ⟪s, y⟫) :
    lbfgsPush μ pairs s y = ((s, y) :: pairs).take μ := by
  simp only [lbfgsPush_def, hsy, ↓reduceIte]

/-- Rejection branch of `PaperLib.Optimization.lbfgsPush` when `⟪s, y⟫ ≤ 0`. -/
theorem lbfgsPush_of_nonpos (μ : ℕ) (pairs : List (H × H)) {s y : H} (hsy : ⟪s, y⟫ ≤ 0) :
    lbfgsPush μ pairs s y = pairs.take μ := by
  simp only [lbfgsPush_def, not_lt.mpr hsy, ↓reduceIte]

@[simp, grind =]
theorem lbfgsPush_zero (pairs : List (H × H)) (s y : H) :
    lbfgsPush 0 pairs s y = [] := by
  rw [lbfgsPush_def]
  split_ifs <;> rfl

/-- Memory capacity bound: `lbfgsPush μ pairs s y` always has length at most `μ`. -/
theorem length_lbfgsPush_le (μ : ℕ) (pairs : List (H × H)) (s y : H) :
    (lbfgsPush μ pairs s y).length ≤ μ := by
  rw [lbfgsPush_def]
  split_ifs <;> exact List.length_take_le μ _

/-- Curvature invariant preservation: if all pairs in `pairs` have positive inner product, then
all pairs in `lbfgsPush μ pairs s y` also have positive inner product. -/
theorem forall_inner_pos_lbfgsPush (μ : ℕ) {pairs : List (H × H)}
    (hpairs : ∀ p ∈ pairs, 0 < ⟪p.1, p.2⟫) (s y : H) :
    ∀ p ∈ lbfgsPush μ pairs s y, 0 < ⟪p.1, p.2⟫ := by
  intro p hp
  rw [lbfgsPush_def] at hp
  split_ifs at hp with hsy
  · rcases List.mem_cons.mp (List.mem_of_mem_take hp) with rfl | hmem
    · exact hsy
    · exact hpairs p hmem
  · exact hpairs p (List.mem_of_mem_take hp)

/-- Inverse secant equation after a curvature-accepted push with positive memory capacity `0 < μ`:
`lbfgsOp H₀ (lbfgsPush μ pairs s y) y = s`. -/
theorem lbfgsOp_lbfgsPush_secant (H₀ : H →L[ℝ] H) {μ : ℕ} (hμ : 0 < μ)
    (pairs : List (H × H)) {s y : H} (hsy : 0 < ⟪s, y⟫) :
    lbfgsOp H₀ (lbfgsPush μ pairs s y) y = s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hμ.ne'
  rw [lbfgsPush_of_pos _ pairs hsy, List.take_succ_cons, lbfgsOp_cons_secant H₀ _ hsy.ne']

/-- Two-loop inverse secant equation after a curvature-accepted push with `0 < μ`. -/
theorem lbfgsTwoLoopOp_lbfgsPush_secant (H₀ : H →L[ℝ] H) {μ : ℕ} (hμ : 0 < μ)
    (pairs : List (H × H)) {s y : H} (hsy : 0 < ⟪s, y⟫) :
    lbfgsTwoLoopOp H₀ (lbfgsPush μ pairs s y) y = s := by
  rw [lbfgsTwoLoopOp_eq_lbfgsOp, lbfgsOp_lbfgsPush_secant H₀ hμ pairs hsy]

end LBFGS

/-! ### Unit-Curvature Normalization and Instrumented Two-Loop Complexity -/

section Complexity

/-- Instrumented Euclidean inner product on `Fin n → ℝ`, returning `(∑ i, x i * y i, n)` by
counting one scalar multiplication per coordinate. -/
noncomputable def lbfgsDotEval : ∀ {n : ℕ}, (Fin n → ℝ) → (Fin n → ℝ) → ℝ × ℕ
  | 0, _, _ => (0, 0)
  | _ + 1, x, y =>
    let tail := lbfgsDotEval (fun i ↦ x i.succ) (fun i ↦ y i.succ)
    (x 0 * y 0 + tail.1, tail.2 + 1)

@[simp, grind =]
theorem lbfgsDotEval_fst {n : ℕ} (x y : Fin n → ℝ) :
    (lbfgsDotEval x y).1 = ∑ i : Fin n, x i * y i := by
  induction n with
  | zero => simp [lbfgsDotEval]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [lbfgsDotEval, ih]

@[simp, grind =]
theorem lbfgsDotEval_snd {n : ℕ} (x y : Fin n → ℝ) :
    (lbfgsDotEval x y).2 = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [lbfgsDotEval, ih]

/-- Instrumented axpy update `v + a • x` on `Fin n → ℝ`, returning `(fun i ↦ v i + a * x i, n)`
by counting one scalar multiplication per coordinate. -/
noncomputable def lbfgsAxpyEval :
    ∀ {n : ℕ}, ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) × ℕ
  | 0, _, _, v => (v, 0)
  | _ + 1, a, x, v =>
    let tail := lbfgsAxpyEval a (fun i ↦ x i.succ) (fun i ↦ v i.succ)
    (Fin.cons (v 0 + a * x 0) tail.1, tail.2 + 1)

@[simp, grind =]
theorem lbfgsAxpyEval_fst {n : ℕ} (a : ℝ) (x v : Fin n → ℝ) :
    (lbfgsAxpyEval a x v).1 = fun i ↦ v i + a * x i := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    simp only [lbfgsAxpyEval, ih]
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i

@[simp, grind =]
theorem lbfgsAxpyEval_snd {n : ℕ} (a : ℝ) (x v : Fin n → ℝ) :
    (lbfgsAxpyEval a x v).2 = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [lbfgsAxpyEval, ih]

/-- Pre-normalized unit-curvature L-BFGS memory `(√(⟪s, y⟫⁻¹) • s, √(⟪s, y⟫⁻¹) • y)` for
each stored pair `(s, y)`, normalizing `⟪ŝ, ŷ⟫ = 1` when `0 < ⟪s, y⟫`. -/
noncomputable def lbfgsUnitPairs {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (pairs : List (H × H)) : List (H × H) :=
  pairs.map fun p ↦ (Real.sqrt ⟪p.1, p.2⟫⁻¹ • p.1, Real.sqrt ⟪p.1, p.2⟫⁻¹ • p.2)

/-- Definitional unfolding of `PaperLib.Optimization.lbfgsUnitPairs`. -/
theorem lbfgsUnitPairs_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (pairs : List (H × H)) :
    lbfgsUnitPairs pairs =
      pairs.map fun p ↦ (Real.sqrt ⟪p.1, p.2⟫⁻¹ • p.1, Real.sqrt ⟪p.1, p.2⟫⁻¹ • p.2) := by
  rfl

@[simp, grind =]
theorem lbfgsUnitPairs_nil {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    lbfgsUnitPairs ([] : List (H × H)) = [] := by rfl

@[simp, grind =]
theorem length_lbfgsUnitPairs {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (pairs : List (H × H)) : (lbfgsUnitPairs pairs).length = pairs.length :=
  List.length_map _

/-- Every pair in `PaperLib.Optimization.lbfgsUnitPairs pairs` has unit inner product when
`∀ p ∈ pairs, 0 < ⟪p.1, p.2⟫`. -/
theorem forall_inner_lbfgsUnitPairs_eq_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {pairs : List (H × H)} (hpairs : ∀ p ∈ pairs, 0 < ⟪p.1, p.2⟫) :
    ∀ p ∈ lbfgsUnitPairs pairs, ⟪p.1, p.2⟫ = 1 := by
  have hnorm := (lbfgsOp_map_sqrt_inv_smul_eq (ContinuousLinearMap.id ℝ H) hpairs).2.1
  simpa only [lbfgsUnitPairs_def] using hnorm

/-- Instrumented Nocedal–Wright two-loop recursion on `EuclideanSpace ℝ (Fin n)` with `H₀ = I`
for pre-normalized unit-curvature pairs `(ŝ, ŷ)` (`⟪ŝ, ŷ⟫ = 1`), returning the exact output vector
paired with the scalar-multiplication count across inner products and axpy updates. -/
noncomputable def lbfgsTwoLoopEval {n : ℕ} :
    List (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) × ℕ
  | [], q => (q, 0)
  | (s, y) :: rest, q =>
    let αDot := lbfgsDotEval s.ofLp q.ofLp
    let qNext := lbfgsAxpyEval (-αDot.1) y.ofLp q.ofLp
    let recRes := lbfgsTwoLoopEval rest (WithLp.toLp 2 qNext.1)
    let βDot := lbfgsDotEval y.ofLp recRes.1.ofLp
    let rOut := lbfgsAxpyEval (αDot.1 - βDot.1) s.ofLp recRes.1.ofLp
    (WithLp.toLp 2 rOut.1, αDot.2 + qNext.2 + recRes.2 + βDot.2 + rOut.2)

/-- Base case of `PaperLib.Optimization.lbfgsTwoLoopEval`. -/
@[simp, grind =]
theorem lbfgsTwoLoopEval_nil {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) :
    lbfgsTwoLoopEval [] q = (q, 0) := by rfl

/-- Definitional recursion step of `PaperLib.Optimization.lbfgsTwoLoopEval`. -/
theorem lbfgsTwoLoopEval_cons_def {n : ℕ} (s y : EuclideanSpace ℝ (Fin n))
    (rest : List (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (q : EuclideanSpace ℝ (Fin n)) :
    lbfgsTwoLoopEval ((s, y) :: rest) q =
      let αDot := lbfgsDotEval s.ofLp q.ofLp
      let qNext := lbfgsAxpyEval (-αDot.1) y.ofLp q.ofLp
      let recRes := lbfgsTwoLoopEval rest (WithLp.toLp 2 qNext.1)
      let βDot := lbfgsDotEval y.ofLp recRes.1.ofLp
      let rOut := lbfgsAxpyEval (αDot.1 - βDot.1) s.ofLp recRes.1.ofLp
      (WithLp.toLp 2 rOut.1, αDot.2 + qNext.2 + recRes.2 + βDot.2 + rOut.2) := by
  rfl

/-- Exact scalar-multiplication count of `PaperLib.Optimization.lbfgsTwoLoopEval`: every pair incurs
`4 * n` multiplications (`n` for `⟪ŝ, q⟫`, `n` for `q - α ŷ`, `n` for `⟪ŷ, r⟫`, and `n` for
`r + (α - β) ŝ`). -/
theorem lbfgsTwoLoopEval_snd_eq {n : ℕ}
    (pairs : List (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (q : EuclideanSpace ℝ (Fin n)) :
    (lbfgsTwoLoopEval pairs q).2 = 4 * pairs.length * n := by
  induction pairs generalizing q with
  | nil => simp [lbfgsTwoLoopEval_nil]
  | cons p rest ih =>
    rcases p with ⟨s, y⟩
    simp only [lbfgsTwoLoopEval_cons_def, lbfgsDotEval_snd, lbfgsAxpyEval_snd, ih,
      List.length_cons]
    ring

private lemma real_inner_euclidean_fin {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫ = ∑ i : Fin n, u.ofLp i * v.ofLp i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma lbfgsTwoLoopEval_fst_unit {n : ℕ}
    (pairs : List (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (hunit : ∀ p ∈ pairs, ⟪p.1, p.2⟫ = 1) (q : EuclideanSpace ℝ (Fin n)) :
    (lbfgsTwoLoopEval pairs q).1 =
      lbfgsTwoLoopOp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) pairs q := by
  induction pairs generalizing q with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨s, y⟩
    have hsy : ⟪s, y⟫ = 1 := hunit (s, y) List.mem_cons_self
    have hrest : ∀ r ∈ rest, ⟪r.1, r.2⟫ = 1 := fun r hr ↦ hunit r (List.mem_cons_of_mem _ hr)
    have hα : (lbfgsDotEval s.ofLp q.ofLp).1 = ⟪s, q⟫ := by
      rw [lbfgsDotEval_fst, real_inner_euclidean_fin]
    have hq_next :
        WithLp.toLp 2 (lbfgsAxpyEval (-(lbfgsDotEval s.ofLp q.ofLp).1) y.ofLp q.ofLp).1 =
          q - (⟪s, y⟫⁻¹ * ⟪s, q⟫) • y := by
      ext i
      rw [WithLp.ofLp_toLp, lbfgsAxpyEval_fst, hα, hsy, inv_one, one_mul, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul]
      ring
    have hrec := ih hrest (WithLp.toLp 2
      (lbfgsAxpyEval (-(lbfgsDotEval s.ofLp q.ofLp).1) y.ofLp q.ofLp).1)
    rw [lbfgsTwoLoopEval_cons_def, lbfgsTwoLoopOp_cons]
    ext i
    dsimp only
    rw [WithLp.ofLp_toLp, lbfgsAxpyEval_fst, hrec, hq_next, hα, lbfgsDotEval_fst,
      ← real_inner_euclidean_fin, hsy, inv_one, one_mul, one_mul, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]

/-- **Semantic equivalence and `4 * k * n` complexity of the two-loop recursion**: on
`EuclideanSpace ℝ (Fin n)` with `H₀ = I`, running `lbfgsTwoLoopEval` on the unit-curvature
normalized pairs `lbfgsUnitPairs pairs` produces the exact same output vector as
`lbfgsTwoLoopOp (ContinuousLinearMap.id ℝ _) pairs q` while executing exactly `4 * pairs.length * n`
scalar multiplications. -/
theorem lbfgsTwoLoopEval_fst_eq_lbfgsTwoLoopOp {n : ℕ}
    {pairs : List (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hpairs : ∀ p ∈ pairs, 0 < ⟪p.1, p.2⟫) (q : EuclideanSpace ℝ (Fin n)) :
    (lbfgsTwoLoopEval (lbfgsUnitPairs pairs) q).1 =
        lbfgsTwoLoopOp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) pairs q ∧
      (lbfgsTwoLoopEval (lbfgsUnitPairs pairs) q).2 = 4 * pairs.length * n := by
  have hscale := lbfgsOp_map_sqrt_inv_smul_eq
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) hpairs
  have heval := lbfgsTwoLoopEval_fst_unit (lbfgsUnitPairs pairs)
    (forall_inner_lbfgsUnitPairs_eq_one hpairs) q
  have htwoloop :
      lbfgsTwoLoopOp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
          (lbfgsUnitPairs pairs) q =
        lbfgsTwoLoopOp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) pairs q :=
    hscale.2.2.2 q
  refine ⟨heval.trans htwoloop, ?_⟩
  rw [lbfgsTwoLoopEval_snd_eq, length_lbfgsUnitPairs]

/-- **Linear `4 * μ * n` operation-count bound** for any positive-curvature memory list of length
at most `μ` on `EuclideanSpace ℝ (Fin n)` with `H₀ = I`. -/
theorem lbfgsTwoLoopEval_snd_le_of_length_le {n : ℕ}
    {pairs : List (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} {μ : ℕ}
    (hlen : pairs.length ≤ μ) (q : EuclideanSpace ℝ (Fin n)) :
    (lbfgsTwoLoopEval (lbfgsUnitPairs pairs) q).2 ≤ 4 * μ * n := by
  rw [lbfgsTwoLoopEval_snd_eq, length_lbfgsUnitPairs]
  exact Nat.mul_le_mul_right n (Nat.mul_le_mul_left 4 hlen)

/-- Bounded-memory evaluation and `4 * μ * n` multiplication count after
`PaperLib.Optimization.lbfgsPush` on `EuclideanSpace ℝ (Fin n)` with `H₀ = I`. -/
theorem lbfgsTwoLoopEval_lbfgsPush {n : ℕ} (μ : ℕ)
    {pairs : List (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hpairs : ∀ p ∈ pairs, 0 < ⟪p.1, p.2⟫) (s y q : EuclideanSpace ℝ (Fin n)) :
    (lbfgsTwoLoopEval (lbfgsUnitPairs (lbfgsPush μ pairs s y)) q).1 =
        lbfgsTwoLoopOp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
          (lbfgsPush μ pairs s y) q ∧
      (lbfgsTwoLoopEval (lbfgsUnitPairs (lbfgsPush μ pairs s y)) q).2 ≤ 4 * μ * n :=
  ⟨(lbfgsTwoLoopEval_fst_eq_lbfgsTwoLoopOp (forall_inner_pos_lbfgsPush μ hpairs s y) q).1,
    lbfgsTwoLoopEval_snd_le_of_length_le (length_lbfgsPush_le μ pairs s y) q⟩

end Complexity

/-! ### Euclidean Matrix Bridge to `Optimization.bfgsInvUpdate` -/

section MatrixBridge

open Matrix

private lemma real_inner_euclidean_eq_dotProduct {ι : Type*} [Fintype ι]
    (u v : EuclideanSpace ℝ ι) : ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma ofLp_invBfgsFactorOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s y v : EuclideanSpace ℝ ι) :
    (invBfgsFactorOp s y v).ofLp =
      (1 - (1 / (y.ofLp ⬝ᵥ s.ofLp)) • Matrix.vecMulVec y.ofLp s.ofLp) *ᵥ v.ofLp := by
  rw [invBfgsFactorOp_apply, WithLp.ofLp_sub, WithLp.ofLp_smul, sub_mulVec, one_mulVec,
    smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul,
    real_inner_euclidean_eq_dotProduct s y, real_inner_euclidean_eq_dotProduct s v,
    dotProduct_comm y.ofLp s.ofLp, one_div]

private lemma ofLp_invBfgsAdjFactorOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s y w : EuclideanSpace ℝ ι) :
    (invBfgsAdjFactorOp s y w).ofLp =
      (1 - (1 / (y.ofLp ⬝ᵥ s.ofLp)) • Matrix.vecMulVec s.ofLp y.ofLp) *ᵥ w.ofLp := by
  rw [invBfgsAdjFactorOp_apply, WithLp.ofLp_sub, WithLp.ofLp_smul, sub_mulVec, one_mulVec,
    smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul,
    real_inner_euclidean_eq_dotProduct s y, real_inner_euclidean_eq_dotProduct y w,
    dotProduct_comm y.ofLp s.ofLp, one_div]

/-- Operator-to-matrix bridge on `EuclideanSpace ℝ ι`: a single inverse-BFGS operator step
applied to `Matrix.toEuclideanCLM B` equals `Matrix.toEuclideanCLM (bfgsInvUpdate B s y)`. -/
theorem invBfgsStepOp_toEuclideanCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (s y : EuclideanSpace ℝ ι) :
    invBfgsStepOp s y (Matrix.toEuclideanCLM (𝕜 := ℝ) B) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (bfgsInvUpdate B s.ofLp y.ofLp) := by
  ext v i
  have hvec : (invBfgsStepOp s y (Matrix.toEuclideanCLM (𝕜 := ℝ) B) v).ofLp =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (bfgsInvUpdate B s.ofLp y.ofLp) v).ofLp := by
    rw [invBfgsStepOp_apply, WithLp.ofLp_add, WithLp.ofLp_smul, ofLp_invBfgsAdjFactorOp,
      Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM, ofLp_invBfgsFactorOp,
      bfgsInvUpdate_def, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, smul_mulVec,
      vecMulVec_mulVec, op_smul_eq_smul, smul_smul, real_inner_euclidean_eq_dotProduct s y,
      real_inner_euclidean_eq_dotProduct s v, dotProduct_comm y.ofLp s.ofLp, one_div]
  exact congr_fun hvec i

/-- **Euclidean `Fin n` matrix bridge**: `lbfgsOp` with a single curvature pair `[(s, y)]`
applied to `Matrix.toEuclideanCLM B` coincides with `Matrix.toEuclideanCLM` of
`Optimization.bfgsInvUpdate B s.ofLp y.ofLp`. -/
theorem lbfgsOp_singleton_eq_bfgsInvUpdate {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n)) :
    lbfgsOp (Matrix.toEuclideanCLM (𝕜 := ℝ) B) [(s, y)] =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (bfgsInvUpdate B s.ofLp y.ofLp) := by
  rw [lbfgsOp_cons, lbfgsOp_nil, invBfgsStepOp_toEuclideanCLM]

/-- Two-loop evaluation bridge on `EuclideanSpace ℝ (Fin n)` for a single curvature pair:
`(lbfgsTwoLoopOp (toEuclideanCLM B) [(s, y)] q).ofLp = bfgsInvUpdate B s.ofLp y.ofLp *ᵥ q.ofLp`. -/
theorem lbfgsTwoLoopOp_singleton_eq_bfgsInvUpdate_mulVec {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) (s y q : EuclideanSpace ℝ (Fin n)) :
    (lbfgsTwoLoopOp (Matrix.toEuclideanCLM (𝕜 := ℝ) B) [(s, y)] q).ofLp =
      bfgsInvUpdate B s.ofLp y.ofLp *ᵥ q.ofLp := by
  rw [lbfgsTwoLoopOp_eq_lbfgsOp, lbfgsOp_singleton_eq_bfgsInvUpdate, Matrix.ofLp_toEuclideanCLM]

end MatrixBridge

/-! ### Nontrivial Positive and Negative-Curvature Sharpness Witnesses -/

section ConcreteWitnesses

/-- Concrete `EuclideanSpace ℝ (Fin 2)` L-BFGS witness with memory capacity `μ = 2`,
initial operator `H₀ = id`, and two non-orthogonal positive-curvature pairs
`s₁ = (1, 0), y₁ = (2, 1)` (`⟪s₁, y₁⟫ = 2`) and `s₂ = (1, 1), y₂ = (1, 3)` (`⟪s₂, y₂⟫ = 4`):
verifies bounded-memory push, exact two-loop equivalence, instrumented `4 * μ * n` operation count,
nontrivial inverse secant equation, symmetry, positive definiteness, and bijectivity. -/
private theorem exists_finTwo_lbfgs_positive_witness :
    let H₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let s₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let y₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    let s₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let y₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 3]
    let mem : List (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
      lbfgsPush 2 (lbfgsPush 2 [] s₁ y₁) s₂ y₂
    mem = [(s₂, y₂), (s₁, y₁)] ∧
      mem.length = 2 ∧
      (∀ p ∈ mem, 0 < ⟪p.1, p.2⟫) ∧
      (∀ q, lbfgsTwoLoopOp H₀ mem q = lbfgsOp H₀ mem q) ∧
      (∀ q, (lbfgsTwoLoopEval (lbfgsUnitPairs mem) q).1 = lbfgsTwoLoopOp H₀ mem q ∧
        (lbfgsTwoLoopEval (lbfgsUnitPairs mem) q).2 = 16 ∧
        (lbfgsTwoLoopEval (lbfgsUnitPairs mem) q).2 ≤ 4 * 2 * 2) ∧
      lbfgsOp H₀ mem y₂ = s₂ ∧
      lbfgsTwoLoopOp H₀ mem y₂ = s₂ ∧
      lbfgsOp H₀ mem y₂ ≠ y₂ ∧
      (lbfgsOp H₀ mem : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric ∧
      (∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 → 0 < ⟪lbfgsOp H₀ mem v, v⟫) ∧
      Function.Bijective (lbfgsOp H₀ mem) := by
  intro H₀ s₁ y₁ s₂ y₂ mem
  have hs1y1 : 0 < ⟪s₁, y₁⟫ := by
    rw [real_inner_euclidean_eq_dotProduct]
    norm_num [s₁, y₁, dotProduct, Fin.sum_univ_two]
  have hs2y2 : 0 < ⟪s₂, y₂⟫ := by
    rw [real_inner_euclidean_eq_dotProduct]
    norm_num [s₂, y₂, dotProduct, Fin.sum_univ_two]
  have hmem_eq : mem = [(s₂, y₂), (s₁, y₁)] := by
    dsimp only [mem]
    rw [lbfgsPush_of_pos 2 [] hs1y1, lbfgsPush_of_pos 2 _ hs2y2]
    rfl
  have hpos_mem : ∀ p ∈ mem, 0 < ⟪p.1, p.2⟫ := by
    refine forall_inner_pos_lbfgsPush 2 ?_ s₂ y₂
    exact forall_inner_pos_lbfgsPush 2 (fun p hp ↦ absurd hp (List.not_mem_nil)) s₁ y₁
  have hH₀_sym : (H₀ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric :=
    LinearMap.IsSymmetric.id
  have hH₀_pos : ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 → 0 < ⟪H₀ v, v⟫ := fun v hv ↦ by
    simpa only [H₀, ContinuousLinearMap.id_apply] using real_inner_self_pos.mpr hv
  have hsec : lbfgsOp H₀ mem y₂ = s₂ :=
    lbfgsOp_lbfgsPush_secant H₀ (by norm_num) _ hs2y2
  have hs2_ne_y2 : s₂ ≠ y₂ := fun h ↦ by
    have h1 := congr_fun (congr_arg WithLp.ofLp h) (1 : Fin 2)
    norm_num [s₂, y₂] at h1
  have heval : ∀ q : EuclideanSpace ℝ (Fin 2),
      (lbfgsTwoLoopEval (lbfgsUnitPairs mem) q).1 = lbfgsTwoLoopOp H₀ mem q ∧
        (lbfgsTwoLoopEval (lbfgsUnitPairs mem) q).2 = 16 ∧
        (lbfgsTwoLoopEval (lbfgsUnitPairs mem) q).2 ≤ 4 * 2 * 2 := fun q ↦ by
    obtain ⟨hfst, hsnd⟩ := lbfgsTwoLoopEval_fst_eq_lbfgsTwoLoopOp hpos_mem q
    have hcnt : (lbfgsTwoLoopEval (lbfgsUnitPairs mem) q).2 = 16 := by
      rw [hsnd, hmem_eq]
      norm_num
    exact ⟨hfst, hcnt, by linarith⟩
  exact ⟨hmem_eq, by rw [hmem_eq]; rfl, hpos_mem, lbfgsTwoLoopOp_eq_lbfgsOp H₀ mem, heval, hsec,
    by rw [lbfgsTwoLoopOp_eq_lbfgsOp, hsec], hsec.symm ▸ hs2_ne_y2,
    isSymmetric_lbfgsOp hH₀_sym mem,
    fun v hv ↦ inner_lbfgsOp_self_pos hH₀_pos hpos_mem hv,
    bijective_lbfgsOp hH₀_pos hpos_mem⟩

/-- **Negative-curvature sharpness witness** on `ℝ`: with `H₀ = id`, `s = 1`, and `y = -1`,
we have `⟪s, y⟫ = -1 < 0` and `⟪lbfgsOp id [(1, -1)] 1, 1⟫ = -1 < 0`, showing that
positive definiteness of `PaperLib.Optimization.lbfgsOp` fails without the curvature condition
`0 < ⟪s, y⟫` (whereas `PaperLib.Optimization.lbfgsPush` rejects the pair). -/
private theorem lbfgsOp_real_negCurv_witness :
    let H₀ : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    ⟪(1 : ℝ), (-1 : ℝ)⟫ = -1 ∧
      ⟪(1 : ℝ), (-1 : ℝ)⟫ < 0 ∧
      lbfgsOp H₀ [(1, -1)] 1 = -1 ∧
      ⟪lbfgsOp H₀ [(1, -1)] 1, 1⟫ = -1 ∧
      ⟪lbfgsOp H₀ [(1, -1)] 1, 1⟫ < 0 ∧
      ¬ (∀ v : ℝ, v ≠ 0 → 0 < ⟪lbfgsOp H₀ [(1, -1)] v, v⟫) ∧
      lbfgsPush 1 [] (1 : ℝ) (-1 : ℝ) = [] := by
  intro H₀
  have hinner : ⟪(1 : ℝ), (-1 : ℝ)⟫ = -1 := by
    simp only [RCLike.inner_apply, conj_trivial]
    norm_num
  have hval : lbfgsOp H₀ [(1, -1)] 1 = -1 := by
    simp only [H₀, lbfgsOp_cons, lbfgsOp_nil, invBfgsStepOp_apply, invBfgsAdjFactorOp_apply,
      invBfgsFactorOp_apply, ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial,
      smul_eq_mul]
    norm_num
  have hquad : ⟪lbfgsOp H₀ [(1, -1)] 1, 1⟫ = -1 := by
    rw [hval]
    simp only [RCLike.inner_apply, conj_trivial]
    norm_num
  have hnotpd : ¬ (∀ v : ℝ, v ≠ 0 → 0 < ⟪lbfgsOp H₀ [(1, -1)] v, v⟫) := fun h ↦ by
    have h1 := h 1 one_ne_zero
    linarith
  have hpush : lbfgsPush 1 [] (1 : ℝ) (-1 : ℝ) = [] := by
    rw [lbfgsPush_of_nonpos 1 [] (by linarith)]
    rfl
  exact ⟨hinner, by linarith, hval, hquad, by linarith, hnotpd, hpush⟩

/-- Planar **negative-curvature sharpness witness** on `EuclideanSpace ℝ (Fin 2)`: with
`H₀ = id`, `s₀ = (1, 0)`, and `y₀ = (-1, 0)`, we have `⟪s₀, y₀⟫ = -1 < 0`,
`lbfgsOp H₀ [(s₀, y₀)] = Matrix.toEuclideanCLM (Matrix.diagonal ![-1, 1])`, symmetry, and the
inverse secant equation `lbfgsOp H₀ [(s₀, y₀)] y₀ = s₀`, while positive definiteness fails since
`⟪lbfgsOp H₀ [(s₀, y₀)] s₀, s₀⟫ = ⟪lbfgsOp H₀ [(s₀, y₀)] y₀, y₀⟫ = -1 < 0` (and
`PaperLib.Optimization.lbfgsPush` rejects the pair). -/
private theorem lbfgsOp_finTwo_negCurv_witness :
    let H₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let s₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    let H₁ := lbfgsOp H₀ [(s₀, y₀)]
    ⟪s₀, y₀⟫ = -1 ∧
      ⟪s₀, y₀⟫ < 0 ∧
      H₁ = Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![-1, 1]) ∧
      (H₁ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric ∧
      H₁ y₀ = s₀ ∧
      lbfgsTwoLoopOp H₀ [(s₀, y₀)] y₀ = s₀ ∧
      ⟪H₁ s₀, s₀⟫ = -1 ∧
      ⟪H₁ y₀, y₀⟫ = -1 ∧
      ⟪H₁ s₀, s₀⟫ < 0 ∧
      ¬ (∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 → 0 < ⟪H₁ v, v⟫) ∧
      lbfgsPush 1 [] s₀ y₀ = [] := by
  intro H₀ s₀ y₀ H₁
  have hinner : ⟪s₀, y₀⟫ = -1 := by
    rw [real_inner_euclidean_eq_dotProduct]
    norm_num [s₀, y₀, dotProduct, Fin.sum_univ_two]
  have hmat : H₁ = Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![-1, 1]) := by
    ext v i
    have h1 : (H₁ v).ofLp i =
        (invBfgsStepOp s₀ y₀ (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) v).ofLp i := rfl
    have hdiag : (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![-1, 1]) v).ofLp i =
        Matrix.mulVec (Matrix.diagonal ![-1, 1]) v.ofLp i := by
      rw [Matrix.ofLp_toEuclideanCLM]
    rw [h1, hdiag, invBfgsStepOp_apply, invBfgsAdjFactorOp_apply, invBfgsFactorOp_apply,
      ContinuousLinearMap.id_apply, hinner, Matrix.mulVec_diagonal]
    have hsv : ⟪s₀, v⟫ = v.ofLp 0 := by
      rw [real_inner_euclidean_eq_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [s₀]
    have hyw : ∀ w : EuclideanSpace ℝ (Fin 2), ⟪y₀, w⟫ = -w.ofLp 0 := fun w ↦ by
      rw [real_inner_euclidean_eq_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [y₀]
    fin_cases i <;> simp [hsv, hyw, s₀, y₀]
  have hs0_ne : s₀ ≠ 0 := fun h ↦ by
    have h0 := congr_fun (congr_arg WithLp.ofLp h) (0 : Fin 2)
    norm_num [s₀] at h0
  have hH1_s0 : H₁ s₀ = -s₀ := by
    ext i
    rw [hmat, PiLp.neg_apply]
    have hdiag : (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![-1, 1]) s₀).ofLp i =
        Matrix.mulVec (Matrix.diagonal ![-1, 1]) s₀.ofLp i := by
      rw [Matrix.ofLp_toEuclideanCLM]
    rw [hdiag, Matrix.mulVec_diagonal]
    fin_cases i <;> simp [s₀]
  have hs0_norm : ⟪s₀, s₀⟫ = 1 := by
    rw [real_inner_euclidean_eq_dotProduct]
    norm_num [s₀, dotProduct, Fin.sum_univ_two]
  have hquad_s0 : ⟪H₁ s₀, s₀⟫ = -1 := by
    rw [hH1_s0, inner_neg_left, hs0_norm]
  have hsec : H₁ y₀ = s₀ := lbfgsOp_cons_secant H₀ [] (by linarith)
  have hquad_y0 : ⟪H₁ y₀, y₀⟫ = -1 := by
    rw [hsec, hinner]
  have hnotpd : ¬ (∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 → 0 < ⟪H₁ v, v⟫) := fun h ↦ by
    have hs := h s₀ hs0_ne
    linarith
  have hpush : lbfgsPush 1 [] s₀ y₀ = [] := by
    rw [lbfgsPush_of_nonpos 1 [] (by linarith)]
    rfl
  exact ⟨hinner, by linarith, hmat, isSymmetric_lbfgsOp LinearMap.IsSymmetric.id [(s₀, y₀)], hsec,
    by rw [lbfgsTwoLoopOp_eq_lbfgsOp]; exact hsec, hquad_s0, hquad_y0, by linarith, hnotpd, hpush⟩

end ConcreteWitnesses

end PaperLib.Optimization
