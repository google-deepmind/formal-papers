/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Optimization.Minimax.ParametricEnvelope
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Equality-Constrained Strongly Convex Minimization, KKT Duality, and $C^{1,1}$ Envelope

Hilbert-space equality-constrained strongly convex minimization, Lagrange multipliers,
Karush–Kuhn–Tucker (KKT) / saddle-point equivalence, primal-dual Lipschitz stability, and the
$C^{1,1}$ parametric envelope theorem for the optimal value function
`B ↦ inf {f a | L a = B}` with respect to a surjective bounded linear constraint operator
`L : V →L[ℝ] Y`.

## Main declarations

* `PaperLib.Optimization.eqFeasibleSet`, `PaperLib.Optimization.eqFeasibleSet_def`,
  `PaperLib.Optimization.mem_eqFeasibleSet_iff`, `PaperLib.Optimization.isClosed_eqFeasibleSet`,
  `PaperLib.Optimization.convex_eqFeasibleSet`,
  `PaperLib.Optimization.nonempty_eqFeasibleSet_of_surjective`:
  affine equality-constraint feasible set `{a | L a = B}` and its topological/convex properties.
* `PaperLib.Optimization.exists_continuousLinearMap_rightInverse_of_surjective`,
  `PaperLib.Optimization.norm_le_opNorm_mul_of_inner_eq`,
  `PaperLib.Optimization.existsUnique_eq_adjoint_of_rightInverse`,
  `PaperLib.Optimization.existsUnique_eq_adjoint_of_ker_orthogonal`:
  minimum-norm continuous right inverse into `(L.ker)ᗮ` for a surjective bounded linear map
  between real Hilbert spaces and closed-range Lagrange multiplier existence with norm bound.
* `PaperLib.Optimization.eqLagrangian`, `PaperLib.Optimization.eqLagrangian_def`,
  `PaperLib.Optimization.eqLagrangian_zero_dual`, `PaperLib.Optimization.IsEqKKTPoint`,
  `PaperLib.Optimization.isEqKKTPoint_def`, `PaperLib.Optimization.isEqKKTPoint_iff`,
  `PaperLib.Optimization.isEqKKTPoint_iff_inner`,
  `PaperLib.Optimization.eqLagrangian_eq_of_isEqKKTPoint`,
  `PaperLib.Optimization.IsEqSaddlePoint`, `PaperLib.Optimization.isEqSaddlePoint_def`,
  `PaperLib.Optimization.isEqSaddlePoint_iff`,
  `PaperLib.Optimization.isEqSaddlePoint_iff_isEqKKTPoint`,
  `PaperLib.Optimization.isMinOn_eqFeasibleSet_of_isEqKKTPoint`,
  `PaperLib.Optimization.isMinOn_eqFeasibleSet_iff_exists_isEqKKTPoint`,
  `PaperLib.Optimization.existsUnique_isMinOn_eqFeasibleSet`,
  `PaperLib.Optimization.existsUnique_isEqKKTPoint`,
  `PaperLib.Optimization.existsUnique_isEqSaddlePoint`:
  Lagrangian, KKT and saddle-point characterizations, and existence/uniqueness of constrained
  minimizers, KKT pairs, and saddle points.
* `PaperLib.Optimization.eqOptimalValue`, `PaperLib.Optimization.eqOptimalValue_def`,
  `PaperLib.Optimization.eqOptimalValue_le_of_mem`,
  `PaperLib.Optimization.eqOptimalValue_eq_of_isMinOn`,
  `PaperLib.Optimization.eqOptimalValue_eq_of_isEqKKTPoint`,
  `PaperLib.Optimization.eqOptimalValue_eq_eqLagrangian_of_isEqKKTPoint`,
  `PaperLib.Optimization.norm_dual_sub_le_mul_norm_primal_sub_of_isEqKKTPoint`,
  `PaperLib.Optimization.norm_primal_sub_le_of_isEqKKTPoint`,
  `PaperLib.Optimization.norm_dual_sub_le_of_isEqKKTPoint`,
  `PaperLib.Optimization.eqOptimalValue_sub_sub_inner_nonneg`,
  `PaperLib.Optimization.half_mul_norm_sub_sq_le_eqOptimalValue_sub_sub_inner`,
  `PaperLib.Optimization.eqOptimalValue_sub_sub_inner_le`,
  `PaperLib.Optimization.hasFDerivAt_eqOptimalValue`,
  `PaperLib.Optimization.hasGradientAt_eqOptimalValue`,
  `PaperLib.Optimization.hasLipschitzGrad_eqOptimalValue`,
  `PaperLib.Optimization.contDiff_one_eqOptimalValue`,
  `PaperLib.Optimization.convexOn_eqOptimalValue_of_exists_isMinOn`,
  `PaperLib.Optimization.convexOn_eqOptimalValue`,
  `PaperLib.Optimization.strongConvexOn_eqOptimalValue`:
  parametric optimal value, primal-dual Lipschitz stability, quadratic envelope sandwich,
  $C^{1,1}$ envelope regularity, and convexity/strong convexity of the value function.
-/

public section

noncomputable section

open Filter Set Topology
open PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace

namespace PaperLib.Optimization

/-! ### Constrained feasible set and minimum-norm right inverse -/

section FeasibleSet

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Affine feasible set `{a : V | L a = B}` for an equality constraint `L a = B`. -/
@[expose]
def eqFeasibleSet (L : V →L[ℝ] Y) (B : Y) : Set V :=
  {a : V | L a = B}

/-- Definitional formula for `PaperLib.Optimization.eqFeasibleSet`. -/
theorem eqFeasibleSet_def (L : V →L[ℝ] Y) (B : Y) :
    eqFeasibleSet L B = {a : V | L a = B} := rfl

/-- Membership characterization for `PaperLib.Optimization.eqFeasibleSet`. -/
@[simp, grind =]
theorem mem_eqFeasibleSet_iff {L : V →L[ℝ] Y} {B : Y} {a : V} :
    a ∈ eqFeasibleSet L B ↔ L a = B := Iff.rfl

/-- The equality-constraint feasible set `{a | L a = B}` is closed. -/
theorem isClosed_eqFeasibleSet (L : V →L[ℝ] Y) (B : Y) : IsClosed (eqFeasibleSet L B) :=
  isClosed_eq L.continuous continuous_const

/-- The equality-constraint feasible set `{a | L a = B}` is convex. -/
theorem convex_eqFeasibleSet (L : V →L[ℝ] Y) (B : Y) : Convex ℝ (eqFeasibleSet L B) := by
  intro x hx y hy a b _ _ hab
  rw [mem_eqFeasibleSet_iff] at hx hy ⊢
  rw [map_add, map_smul, map_smul, hx, hy, ← add_smul, hab, one_smul]

/-- Surjectivity of `L` guarantees that `eqFeasibleSet L B` is nonempty for every `B`. -/
theorem nonempty_eqFeasibleSet_of_surjective {L : V →L[ℝ] Y} (hL : Function.Surjective L) (B : Y) :
    (eqFeasibleSet L B).Nonempty :=
  hL B

end FeasibleSet

section RightInverse

variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Every surjective continuous linear map `L : V →L[ℝ] Y` from a real Hilbert space `V` to a real
Banach space `Y` admits a continuous linear right inverse `R : Y →L[ℝ] V` taking values in
`L.kerᗮ`. -/
theorem exists_continuousLinearMap_rightInverse_of_surjective [CompleteSpace V] [CompleteSpace Y]
    {L : V →L[ℝ] Y} (hL : Function.Surjective L) :
    ∃ R : Y →L[ℝ] V,
      L.comp R = ContinuousLinearMap.id ℝ Y ∧ ∀ y : Y, R y ∈ (L.ker)ᗮ := by
  let K : Submodule ℝ V := L.ker
  have hK_closed : IsClosed (K : Set V) := isClosed_eq L.continuous continuous_const
  have : CompleteSpace K := hK_closed.completeSpace_coe
  have hKperp_closed : IsClosed (Kᗮ : Set V) := K.isClosed_orthogonal
  have : CompleteSpace Kᗮ := hKperp_closed.completeSpace_coe
  let T : Kᗮ →L[ℝ] Y := L.comp Kᗮ.subtypeL
  have hT_ker : T.ker = ⊥ := by
    ext ⟨x, hx⟩
    rw [Submodule.mem_bot]
    refine ⟨fun hLx ↦ ?_, fun hx0 ↦ by rw [hx0]; exact map_zero T⟩
    have hxK : x ∈ K := hLx
    have hinner : ⟪x, x⟫_ℝ = 0 := (Submodule.mem_orthogonal K x).1 hx x hxK
    exact Subtype.ext (inner_self_eq_zero.1 hinner)
  have hT_range : T.range = ⊤ := by
    ext y
    simp only [Submodule.mem_top, iff_true]
    obtain ⟨v, rfl⟩ := hL y
    let q : V := v - K.starProjection v
    have hq_mem : q ∈ Kᗮ := K.sub_starProjection_mem_orthogonal v
    refine ⟨⟨q, hq_mem⟩, ?_⟩
    have hpK : L (K.starProjection v) = 0 := K.starProjection_apply_mem v
    simp [T, q, hpK]
  let e : Kᗮ ≃L[ℝ] Y := ContinuousLinearEquiv.ofBijective T hT_ker hT_range
  let R : Y →L[ℝ] V := Kᗮ.subtypeL.comp e.symm.toContinuousLinearMap
  refine ⟨R, ?_, fun y ↦ (e.symm y).property⟩
  ext y
  change T (e.symm y) = y
  exact ContinuousLinearEquiv.ofBijective_apply_symm_apply T hT_ker hT_range y

end RightInverse

section AdjointRepresentation

variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Dual norm bound from a continuous right inverse `R`: if `L.comp R = id` and
`⟪u, v⟫_ℝ = ⟪lam, L v⟫_ℝ` for all `v`, then `‖lam‖ ≤ ‖R‖ * ‖u‖`. -/
theorem norm_le_opNorm_mul_of_inner_eq {L : V →L[ℝ] Y} {R : Y →L[ℝ] V}
    (hR : L.comp R = ContinuousLinearMap.id ℝ Y) {u : V} {lam : Y}
    (h : ∀ v : V, ⟪u, v⟫_ℝ = ⟪lam, L v⟫_ℝ) :
    ‖lam‖ ≤ ‖R‖ * ‖u‖ := by
  have hRL : ∀ y : Y, L (R y) = y := fun y ↦ by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
      DFunLike.congr_fun hR y
  by_cases hlam : lam = 0
  · rw [hlam, norm_zero]
    positivity
  · have hpos : 0 < ‖lam‖ := norm_pos_iff.2 hlam
    have hsq : ‖lam‖ ^ 2 ≤ (‖R‖ * ‖u‖) * ‖lam‖ := by
      calc ‖lam‖ ^ 2 = ⟪lam, lam⟫_ℝ := (real_inner_self_eq_norm_sq lam).symm
        _ = ⟪lam, L (R lam)⟫_ℝ := by rw [hRL lam]
        _ = ⟪u, R lam⟫_ℝ := (h (R lam)).symm
        _ ≤ ‖u‖ * ‖R lam‖ := real_inner_le_norm u (R lam)
        _ ≤ ‖u‖ * (‖R‖ * ‖lam‖) := mul_le_mul_of_nonneg_left (R.le_opNorm lam) (norm_nonneg u)
        _ = (‖R‖ * ‖u‖) * ‖lam‖ := by ring
    exact le_of_mul_le_mul_right (by simpa [sq] using hsq) hpos

/-- Closed-range Lagrange multiplier representation from an explicit continuous right inverse `R`:
if `L.comp R = id` and `u` is orthogonal to `L.ker`, then there is a unique `lam : Y`
satisfying `∀ v, ⟪u, v⟫_ℝ = ⟪lam, L v⟫_ℝ`. -/
theorem existsUnique_eq_adjoint_of_rightInverse [CompleteSpace Y]
    {L : V →L[ℝ] Y} {R : Y →L[ℝ] V} (hR : L.comp R = ContinuousLinearMap.id ℝ Y)
    {u : V} (hu : ∀ v ∈ L.ker, ⟪u, v⟫_ℝ = 0) :
    ∃! lam : Y, ∀ v : V, ⟪u, v⟫_ℝ = ⟪lam, L v⟫_ℝ := by
  have hRL : ∀ y : Y, L (R y) = y := fun y ↦ by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
      DFunLike.congr_fun hR y
  let lam : Y := (InnerProductSpace.toDual ℝ Y).symm ((innerSL ℝ u).comp R)
  refine ⟨lam, fun v ↦ ?_, fun lam' hlam' ↦ ?_⟩
  · have hker : v - R (L v) ∈ L.ker := by
      change L (v - R (L v)) = 0
      rw [map_sub, hRL, sub_self]
    have horth : ⟪u, v - R (L v)⟫_ℝ = 0 := hu _ hker
    rw [inner_sub_right, sub_eq_zero] at horth
    rw [horth]
    have hdual := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Y)
      (y := (innerSL ℝ u).comp R) (x := L v)
    simpa only [lam, ContinuousLinearMap.comp_apply, innerSL_apply_apply] using hdual.symm
  · refine ext_inner_right ℝ fun y ↦ ?_
    calc ⟪lam', y⟫_ℝ = ⟪lam', L (R y)⟫_ℝ := by rw [hRL y]
      _ = ⟪u, R y⟫_ℝ := (hlam' (R y)).symm
      _ = ⟪lam, y⟫_ℝ := by
        have hdual := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Y)
          (y := (innerSL ℝ u).comp R) (x := y)
        simpa only [lam, ContinuousLinearMap.comp_apply, innerSL_apply_apply] using hdual.symm

/-- Closed-range Lagrange multiplier existence for a surjective continuous linear map `L` between
real Hilbert spaces: if `u` is orthogonal to `L.ker`, then there exists a unique
`lam : Y` satisfying `∀ v, ⟪u, v⟫_ℝ = ⟪lam, L v⟫_ℝ`. -/
theorem existsUnique_eq_adjoint_of_ker_orthogonal [CompleteSpace V] [CompleteSpace Y]
    {L : V →L[ℝ] Y} (hL : Function.Surjective L)
    {u : V} (hu : ∀ v ∈ L.ker, ⟪u, v⟫_ℝ = 0) :
    ∃! lam : Y, ∀ v : V, ⟪u, v⟫_ℝ = ⟪lam, L v⟫_ℝ := by
  obtain ⟨R, hR, -⟩ := exists_continuousLinearMap_rightInverse_of_surjective hL
  exact existsUnique_eq_adjoint_of_rightInverse hR hu

end AdjointRepresentation

/-! ### Lagrangian, KKT system, and saddle-point equivalence -/

section LagrangianKKT

variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Lagrangian functional `L_B(a, lam) = f a - ⟪lam, L a - B⟫_ℝ` for the equality-constrained
minimization problem `min {f a | L a = B}`. -/
@[expose]
def eqLagrangian (f : V → ℝ) (L : V →L[ℝ] Y) (B : Y) (a : V) (lam : Y) : ℝ :=
  f a - ⟪lam, L a - B⟫_ℝ

/-- Definitional formula for `PaperLib.Optimization.eqLagrangian`. -/
theorem eqLagrangian_def (f : V → ℝ) (L : V →L[ℝ] Y) (B : Y) (a : V) (lam : Y) :
    eqLagrangian f L B a lam = f a - ⟪lam, L a - B⟫_ℝ := rfl

/-- At zero multiplier `lam = 0`, `eqLagrangian` reduces to `f a`. -/
@[simp, grind =]
theorem eqLagrangian_zero_dual (f : V → ℝ) (L : V →L[ℝ] Y) (B : Y) (a : V) :
    eqLagrangian f L B a 0 = f a := by
  simp [eqLagrangian_def]

/-- First-order KKT optimality system for `min {f a | L a = B}` with gradient field `g`:
stationarity `⟪g a, v⟫_ℝ - ⟪lam, L v⟫_ℝ = 0` for all `v : V`, and primal feasibility `L a = B`. -/
@[expose]
def IsEqKKTPoint (g : V → V) (L : V →L[ℝ] Y) (B : Y) (a : V) (lam : Y) : Prop :=
  (∀ v : V, ⟪g a, v⟫_ℝ - ⟪lam, L v⟫_ℝ = 0) ∧ L a = B

/-- Definitional formula for `PaperLib.Optimization.IsEqKKTPoint`. -/
theorem isEqKKTPoint_def (g : V → V) (L : V →L[ℝ] Y) (B : Y) (a : V) (lam : Y) :
    IsEqKKTPoint g L B a lam =
      ((∀ v : V, ⟪g a, v⟫_ℝ - ⟪lam, L v⟫_ℝ = 0) ∧ L a = B) := rfl

/-- Characterization of `PaperLib.Optimization.IsEqKKTPoint`. -/
@[grind =]
theorem isEqKKTPoint_iff {g : V → V} {L : V →L[ℝ] Y} {B : Y} {a : V} {lam : Y} :
    IsEqKKTPoint g L B a lam ↔
      (∀ v : V, ⟪g a, v⟫_ℝ - ⟪lam, L v⟫_ℝ = 0) ∧ L a = B := Iff.rfl

/-- Weak inner-product formulation of the KKT system: stationarity against all `v : V` and
feasibility `⟪L a - B, μ⟫_ℝ = 0` against all dual test vectors `μ : Y`. -/
theorem isEqKKTPoint_iff_inner {g : V → V} {L : V →L[ℝ] Y} {B : Y} {a : V} {lam : Y} :
    IsEqKKTPoint g L B a lam ↔
      (∀ v : V, ⟪g a, v⟫_ℝ - ⟪lam, L v⟫_ℝ = 0) ∧ (∀ μ : Y, ⟪L a - B, μ⟫_ℝ = 0) := by
  rw [isEqKKTPoint_iff]
  refine and_congr_right fun _ ↦ ⟨fun h μ ↦ by simp [h], fun h ↦ ?_⟩
  exact sub_eq_zero.1 (inner_self_eq_zero.1 (h (L a - B)))

/-- Stationarity identity `⟪g a, v⟫_ℝ = ⟪lam, L v⟫_ℝ` at a KKT point. -/
theorem IsEqKKTPoint.stationarity {g : V → V} {L : V →L[ℝ] Y} {B : Y} {a : V} {lam : Y}
    (h : IsEqKKTPoint g L B a lam) (v : V) : ⟪g a, v⟫_ℝ = ⟪lam, L v⟫_ℝ :=
  sub_eq_zero.1 (h.1 v)

/-- Primal feasibility `L a = B` at a KKT point. -/
theorem IsEqKKTPoint.feasible {g : V → V} {L : V →L[ℝ] Y} {B : Y} {a : V} {lam : Y}
    (h : IsEqKKTPoint g L B a lam) : L a = B := h.2

/-- Membership `a ∈ eqFeasibleSet L B` at a KKT point. -/
theorem IsEqKKTPoint.mem_eqFeasibleSet {g : V → V} {L : V →L[ℝ] Y} {B : Y} {a : V} {lam : Y}
    (h : IsEqKKTPoint g L B a lam) : a ∈ eqFeasibleSet L B := h.2

/-- At any KKT pair `(a, lam)`, the Lagrangian value coincides with `f a`. -/
theorem eqLagrangian_eq_of_isEqKKTPoint {f : V → ℝ} {g : V → V} {L : V →L[ℝ] Y} {B : Y}
    {a : V} {lam : Y} (h : IsEqKKTPoint g L B a lam) :
    eqLagrangian f L B a lam = f a := by
  simp [eqLagrangian_def, h.feasible]

/-- Global saddle-point condition for `eqLagrangian f L B`: `a` minimizes `a' ↦ L_B(a', lam)`
and `lam` maximizes `lam' ↦ L_B(a, lam')`. -/
@[expose]
def IsEqSaddlePoint (f : V → ℝ) (L : V →L[ℝ] Y) (B : Y) (a : V) (lam : Y) : Prop :=
  (∀ a' : V, eqLagrangian f L B a lam ≤ eqLagrangian f L B a' lam) ∧
    (∀ lam' : Y, eqLagrangian f L B a lam' ≤ eqLagrangian f L B a lam)

/-- Definitional formula for `PaperLib.Optimization.IsEqSaddlePoint`. -/
theorem isEqSaddlePoint_def (f : V → ℝ) (L : V →L[ℝ] Y) (B : Y) (a : V) (lam : Y) :
    IsEqSaddlePoint f L B a lam =
      ((∀ a' : V, eqLagrangian f L B a lam ≤ eqLagrangian f L B a' lam) ∧
        (∀ lam' : Y, eqLagrangian f L B a lam' ≤ eqLagrangian f L B a lam)) := rfl

/-- Characterization of `PaperLib.Optimization.IsEqSaddlePoint`. -/
@[grind =]
theorem isEqSaddlePoint_iff {f : V → ℝ} {L : V →L[ℝ] Y} {B : Y} {a : V} {lam : Y} :
    IsEqSaddlePoint f L B a lam ↔
      (∀ a' : V, eqLagrangian f L B a lam ≤ eqLagrangian f L B a' lam) ∧
        (∀ lam' : Y, eqLagrangian f L B a lam' ≤ eqLagrangian f L B a lam) := Iff.rfl

private lemma hasFDerivAt_eqLagrangian {f : V → ℝ} {g : V → V} {L : V →L[ℝ] Y} {B : Y}
    {a : V} {lam : Y} (hg : HasFDerivAt f (innerSL ℝ (g a)) a) :
    HasFDerivAt (fun a' ↦ eqLagrangian f L B a' lam)
      (innerSL ℝ (g a) - (innerSL ℝ lam).comp L) a := by
  have hlin : HasFDerivAt (fun a' : V ↦ ⟪lam, L a' - B⟫_ℝ) ((innerSL ℝ lam).comp L) a :=
    (innerSL ℝ lam).hasFDerivAt.comp a (L.hasFDerivAt.sub_const B)
  exact hg.sub hlin

/-- **Saddle-point / KKT equivalence**: for a convex Fréchet-differentiable objective `f` with
gradient `g`, `(a, lam)` is a global saddle point of `eqLagrangian f L B` if and only if it
satisfies the KKT system `IsEqKKTPoint g L B a lam`. -/
theorem isEqSaddlePoint_iff_isEqKKTPoint {f : V → ℝ} {g : V → V} {L : V →L[ℝ] Y} {B : Y}
    (hf : ConvexOn ℝ univ f) (hg : ∀ x : V, HasFDerivAt f (innerSL ℝ (g x)) x)
    (a : V) (lam : Y) :
    IsEqSaddlePoint f L B a lam ↔ IsEqKKTPoint g L B a lam := by
  rw [isEqSaddlePoint_iff, isEqKKTPoint_iff]
  refine ⟨fun ⟨hmin, hmax⟩ ↦ ⟨?_, ?_⟩, fun ⟨hstat, hfeas⟩ ↦ ⟨?_, ?_⟩⟩
  · have hloc : IsLocalMin (fun a' ↦ eqLagrangian f L B a' lam) a :=
      Eventually.of_forall hmin
    have hf0 := hloc.hasFDerivAt_eq_zero (hasFDerivAt_eqLagrangian (hg a))
    intro v
    simpa only [sub_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      zero_apply] using DFunLike.congr_fun hf0 v
  · have hle := hmax (lam - (L a - B))
    rw [eqLagrangian_def, eqLagrangian_def, inner_sub_left, real_inner_self_eq_norm_sq] at hle
    have hsq : ‖L a - B‖ ^ 2 ≤ 0 := by linarith
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _))))
  · intro a'
    have htan := hf.add_inner_le_of_hasFDerivAt (hg a) a'
    have hinner : ⟪g a, a' - a⟫_ℝ = ⟪lam, L a' - B⟫_ℝ := by
      rw [sub_eq_zero.1 (hstat (a' - a)), map_sub, hfeas]
    simp only [eqLagrangian_def, hfeas, sub_self, inner_zero_right, sub_zero]
    linarith
  · intro lam'
    simp [eqLagrangian_def, hfeas]

/-- Sufficiency of the KKT conditions for convex equality-constrained minimization. -/
theorem isMinOn_eqFeasibleSet_of_isEqKKTPoint {f : V → ℝ} {g : V → V} {L : V →L[ℝ] Y} {B : Y}
    (hf : ConvexOn ℝ univ f) (hg : ∀ x : V, HasFDerivAt f (innerSL ℝ (g x)) x)
    {a : V} {lam : Y} (hkkt : IsEqKKTPoint g L B a lam) :
    a ∈ eqFeasibleSet L B ∧ IsMinOn f (eqFeasibleSet L B) a := by
  refine ⟨hkkt.mem_eqFeasibleSet, fun a' ha' ↦ ?_⟩
  have htan := hf.add_inner_le_of_hasFDerivAt (hg a) a'
  have hinner : ⟪g a, a' - a⟫_ℝ = 0 := by
    rw [hkkt.stationarity (a' - a), map_sub, mem_eqFeasibleSet_iff.1 ha', hkkt.feasible,
      sub_self, inner_zero_right]
  change f a ≤ f a'
  linarith

/-- **KKT optimality characterization**: under convexity, Fréchet differentiability, and
surjectivity of `L` between real Hilbert spaces, `a` solves `min {f a | L a = B}` if and only if
there exists a Lagrange multiplier `lam : Y` such that `IsEqKKTPoint g L B a lam`. -/
theorem isMinOn_eqFeasibleSet_iff_exists_isEqKKTPoint [CompleteSpace V] [CompleteSpace Y]
    {f : V → ℝ} {g : V → V} {L : V →L[ℝ] Y} {B : Y}
    (hf : ConvexOn ℝ univ f) (hg : ∀ x : V, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hL : Function.Surjective L) (a : V) :
    (a ∈ eqFeasibleSet L B ∧ IsMinOn f (eqFeasibleSet L B) a) ↔
      ∃ lam : Y, IsEqKKTPoint g L B a lam := by
  refine ⟨fun ⟨ha, hmin⟩ ↦ ?_, fun ⟨_, hkkt⟩ ↦ isMinOn_eqFeasibleSet_of_isEqKKTPoint hf hg hkkt⟩
  have horth : ∀ v ∈ L.ker, ⟪g a, v⟫_ℝ = 0 := by
    intro v hv
    have hLv : L v = 0 := hv
    have hloc : IsLocalMin (fun t : ℝ ↦ f (a + t • v)) 0 :=
      Eventually.of_forall fun t ↦ by
        have ht : a + t • v ∈ eqFeasibleSet L B := by
          rw [mem_eqFeasibleSet_iff, map_add, map_smul, mem_eqFeasibleSet_iff.1 ha, hLv,
            smul_zero, add_zero]
        simpa using hmin ht
    have hpath : HasDerivAt (fun t : ℝ ↦ a + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a
    have hfa : HasFDerivAt f (innerSL ℝ (g a)) (a + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hg a
    have hderiv : HasDerivAt (fun t : ℝ ↦ f (a + t • v)) ⟪g a, v⟫_ℝ 0 := by
      simpa only [Function.comp_def, innerSL_apply_apply] using hfa.comp_hasDerivAt 0 hpath
    exact hloc.hasDerivAt_eq_zero hderiv
  obtain ⟨lam, hlam, -⟩ := existsUnique_eq_adjoint_of_ker_orthogonal hL horth
  exact ⟨lam, fun v ↦ sub_eq_zero.2 (hlam v), mem_eqFeasibleSet_iff.1 ha⟩

/-- **Existence and uniqueness of the equality-constrained strongly convex minimizer** for a
surjective continuous linear constraint `L` on a real Hilbert space `V`. -/
theorem existsUnique_isMinOn_eqFeasibleSet [CompleteSpace V] {L : V →L[ℝ] Y} {m : ℝ} {f : V → ℝ}
    (hm : 0 < m) (hconv : StrongConvexOn univ m f) (hlsc : LowerSemicontinuous f)
    (hL : Function.Surjective L) (B : Y) :
    ∃! a : V, a ∈ eqFeasibleSet L B ∧ IsMinOn f (eqFeasibleSet L B) a :=
  PaperLib.Optimization.existsUnique_isMinOn_of_strongConvexOn_closed
    (isClosed_eqFeasibleSet L B)
    (nonempty_eqFeasibleSet_of_surjective hL B)
    hm
    ⟨convex_eqFeasibleSet L B, fun x _ y _ _ _ ha hb hab ↦
      hconv.2 (mem_univ x) (mem_univ y) ha hb hab⟩
    (hlsc.lowerSemicontinuousOn _)

/-- **Existence and uniqueness of the KKT pair** `(a, lam) : V × Y` under strong convexity,
Fréchet differentiability, and surjectivity of `L` between real Hilbert spaces. -/
theorem existsUnique_isEqKKTPoint [CompleteSpace V] [CompleteSpace Y]
    {L : V →L[ℝ] Y} {m : ℝ} {f : V → ℝ} {g : V → V}
    (hm : 0 < m) (hconv : StrongConvexOn univ m f)
    (hg : ∀ x : V, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hL : Function.Surjective L) (B : Y) :
    ∃! p : V × Y, IsEqKKTPoint g L B p.1 p.2 := by
  have hconv0 : ConvexOn ℝ univ f := hconv.convexOn (fun _ ↦ by positivity)
  have hlsc : LowerSemicontinuous f :=
    (continuous_iff_continuousAt.2 fun x ↦ (hg x).continuousAt).lowerSemicontinuous
  obtain ⟨a, ha_min, ha_uniq⟩ := existsUnique_isMinOn_eqFeasibleSet hm hconv hlsc hL B
  obtain ⟨lam, hkkt⟩ :=
    (isMinOn_eqFeasibleSet_iff_exists_isEqKKTPoint hconv0 hg hL a).1 ha_min
  refine ⟨(a, lam), hkkt, fun ⟨a', lam'⟩ hkkt' ↦ ?_⟩
  have ha'_eq : a' = a :=
    ha_uniq a' (isMinOn_eqFeasibleSet_of_isEqKKTPoint hconv0 hg hkkt')
  have hlam'_eq : lam' = lam := by
    refine ext_inner_right ℝ fun y ↦ ?_
    obtain ⟨v, rfl⟩ := hL y
    rw [← hkkt'.stationarity v, ha'_eq, hkkt.stationarity v]
  exact Prod.ext ha'_eq hlam'_eq

/-- **Existence and uniqueness of the Lagrangian saddle point** `(a, lam) : V × Y` under strong
convexity, Fréchet differentiability, and surjectivity of `L` between real Hilbert spaces. -/
theorem existsUnique_isEqSaddlePoint [CompleteSpace V] [CompleteSpace Y]
    {L : V →L[ℝ] Y} {m : ℝ} {f : V → ℝ} {g : V → V}
    (hm : 0 < m) (hconv : StrongConvexOn univ m f)
    (hg : ∀ x : V, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hL : Function.Surjective L) (B : Y) :
    ∃! p : V × Y, IsEqSaddlePoint f L B p.1 p.2 := by
  have hconv0 : ConvexOn ℝ univ f := hconv.convexOn (fun _ ↦ by positivity)
  obtain ⟨p, hp, huniq⟩ := existsUnique_isEqKKTPoint hm hconv hg hL B
  refine ⟨p, (isEqSaddlePoint_iff_isEqKKTPoint hconv0 hg p.1 p.2).2 hp, fun q hq ↦ ?_⟩
  exact huniq q ((isEqSaddlePoint_iff_isEqKKTPoint hconv0 hg q.1 q.2).1 hq)

end LagrangianKKT

/-! ### Parametric optimal value, Lipschitz stability, and $C^{1,1}$ envelope theorem -/

section OptimalValueBasic

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Parametric optimal value function `W(B) = inf {f a | L a = B}`. -/
@[expose]
def eqOptimalValue (f : V → ℝ) (L : V →L[ℝ] Y) (B : Y) : ℝ :=
  sInf (f '' eqFeasibleSet L B)

/-- Definitional formula for `PaperLib.Optimization.eqOptimalValue`. -/
theorem eqOptimalValue_def (f : V → ℝ) (L : V →L[ℝ] Y) (B : Y) :
    eqOptimalValue f L B = sInf (f '' eqFeasibleSet L B) := rfl

/-- Upper bound `eqOptimalValue f L B ≤ f a` for any feasible `a ∈ eqFeasibleSet L B` when the
feasible objective image is bounded below. -/
theorem eqOptimalValue_le_of_mem {f : V → ℝ} {L : V →L[ℝ] Y} {B : Y}
    (hbdd : BddBelow (f '' eqFeasibleSet L B)) {a : V} (ha : a ∈ eqFeasibleSet L B) :
    eqOptimalValue f L B ≤ f a :=
  csInf_le hbdd ⟨a, ha, rfl⟩

/-- At any constrained minimizer `a ∈ eqFeasibleSet L B`, `eqOptimalValue f L B = f a`. -/
theorem eqOptimalValue_eq_of_isMinOn {f : V → ℝ} {L : V →L[ℝ] Y} {B : Y} {a : V}
    (ha : a ∈ eqFeasibleSet L B) (hmin : IsMinOn f (eqFeasibleSet L B) a) :
    eqOptimalValue f L B = f a := by
  have hleast : IsLeast (f '' eqFeasibleSet L B) (f a) := by
    refine ⟨⟨a, ha, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hmin hx
  exact hleast.csInf_eq

/-- Convexity of `eqOptimalValue f L` whenever `f` is convex on `univ` and attains its constrained
minimum on `eqFeasibleSet L B` for every `B : Y`. -/
theorem convexOn_eqOptimalValue_of_exists_isMinOn {f : V → ℝ} {L : V →L[ℝ] Y}
    (hconv : ConvexOn ℝ univ f)
    (hmin : ∀ B : Y, ∃ a ∈ eqFeasibleSet L B, IsMinOn f (eqFeasibleSet L B) a) :
    ConvexOn ℝ univ (eqOptimalValue f L) := by
  refine ⟨convex_univ, fun B₁ _ B₂ _ t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
  obtain ⟨a₁, ha₁, hmin₁⟩ := hmin B₁
  obtain ⟨a₂, ha₂, hmin₂⟩ := hmin B₂
  obtain ⟨a, ha, hmin_c⟩ := hmin (t₁ • B₁ + t₂ • B₂)
  have hfeas : t₁ • a₁ + t₂ • a₂ ∈ eqFeasibleSet L (t₁ • B₁ + t₂ • B₂) := by
    rw [mem_eqFeasibleSet_iff, map_add, map_smul, map_smul, mem_eqFeasibleSet_iff.1 ha₁,
      mem_eqFeasibleSet_iff.1 ha₂]
  have hle : eqOptimalValue f L (t₁ • B₁ + t₂ • B₂) ≤ f (t₁ • a₁ + t₂ • a₂) := by
    rw [eqOptimalValue_eq_of_isMinOn ha hmin_c]
    exact hmin_c hfeas
  have hc := hconv.2 (mem_univ a₁) (mem_univ a₂) ht₁ ht₂ hsum
  rw [eqOptimalValue_eq_of_isMinOn ha₁ hmin₁, eqOptimalValue_eq_of_isMinOn ha₂ hmin₂]
  exact hle.trans hc

end OptimalValueBasic

section StabilityAndEnvelope

variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- At a KKT pair `(a, lam)` of a convex differentiable objective, `eqOptimalValue f L B = f a`. -/
theorem eqOptimalValue_eq_of_isEqKKTPoint {f : V → ℝ} {g : V → V} {L : V →L[ℝ] Y} {B : Y}
    (hf : ConvexOn ℝ univ f) (hg : ∀ x : V, HasFDerivAt f (innerSL ℝ (g x)) x)
    {a : V} {lam : Y} (hkkt : IsEqKKTPoint g L B a lam) :
    eqOptimalValue f L B = f a := by
  have ⟨ha, hmin⟩ := isMinOn_eqFeasibleSet_of_isEqKKTPoint hf hg hkkt
  exact eqOptimalValue_eq_of_isMinOn ha hmin

/-- At a KKT pair `(a, lam)` of a convex differentiable objective,
`eqOptimalValue f L B = eqLagrangian f L B a lam`. -/
theorem eqOptimalValue_eq_eqLagrangian_of_isEqKKTPoint {f : V → ℝ} {g : V → V} {L : V →L[ℝ] Y}
    {B : Y} (hf : ConvexOn ℝ univ f) (hg : ∀ x : V, HasFDerivAt f (innerSL ℝ (g x)) x)
    {a : V} {lam : Y} (hkkt : IsEqKKTPoint g L B a lam) :
    eqOptimalValue f L B = eqLagrangian f L B a lam := by
  rw [eqOptimalValue_eq_of_isEqKKTPoint hf hg hkkt, eqLagrangian_eq_of_isEqKKTPoint hkkt]

/-- Dual-to-primal Lipschitz bound: for `M`-smooth `f` and a right inverse `R` of `L`,
`‖lam₂ - lam₁‖ ≤ M * ‖R‖ * ‖a₂ - a₁‖` for any two KKT pairs. -/
theorem norm_dual_sub_le_mul_norm_primal_sub_of_isEqKKTPoint {M : ℝ} {f : V → ℝ} {g : V → V}
    {L : V →L[ℝ] Y} {R : Y →L[ℝ] V} (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hR : L.comp R = ContinuousLinearMap.id ℝ Y)
    {B₁ B₂ : Y} {a₁ a₂ : V} {lam₁ lam₂ : Y}
    (hkkt₁ : IsEqKKTPoint g L B₁ a₁ lam₁) (hkkt₂ : IsEqKKTPoint g L B₂ a₂ lam₂) :
    ‖lam₂ - lam₁‖ ≤ M * ‖R‖ * ‖a₂ - a₁‖ := by
  have hinner : ∀ v : V, ⟪g a₂ - g a₁, v⟫_ℝ = ⟪lam₂ - lam₁, L v⟫_ℝ := fun v ↦ by
    rw [inner_sub_left, inner_sub_left, hkkt₂.stationarity v, hkkt₁.stationarity v]
  calc ‖lam₂ - lam₁‖ ≤ ‖R‖ * ‖g a₂ - g a₁‖ := norm_le_opNorm_mul_of_inner_eq hR hinner
    _ ≤ ‖R‖ * (M * ‖a₂ - a₁‖) := mul_le_mul_of_nonneg_left (hsmooth.lipschitz a₂ a₁) (norm_nonneg R)
    _ = M * ‖R‖ * ‖a₂ - a₁‖ := by ring

/-- **Primal Lipschitz stability** of KKT solutions with respect to the right-hand side `B`:
`‖a₂ - a₁‖ ≤ (M * ‖R‖ / m) * ‖B₂ - B₁‖`. -/
theorem norm_primal_sub_le_of_isEqKKTPoint {m M : ℝ} {f : V → ℝ} {g : V → V}
    {L : V →L[ℝ] Y} {R : Y →L[ℝ] V}
    (hm : 0 < m) (hconv : StrongConvexOn univ m f) (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hR : L.comp R = ContinuousLinearMap.id ℝ Y)
    {B₁ B₂ : Y} {a₁ a₂ : V} {lam₁ lam₂ : Y}
    (hkkt₁ : IsEqKKTPoint g L B₁ a₁ lam₁) (hkkt₂ : IsEqKKTPoint g L B₂ a₂ lam₂) :
    ‖a₂ - a₁‖ ≤ (M * ‖R‖ / m) * ‖B₂ - B₁‖ := by
  have hM : 0 ≤ M := hsmooth.nonneg
  by_cases ha : a₂ = a₁
  · rw [ha, sub_self, norm_zero]
    positivity
  · have hpos : 0 < ‖a₂ - a₁‖ := norm_pos_iff.2 (sub_ne_zero.2 ha)
    have h1 := hconv.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt a₁) a₂
    have h2 := hconv.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt a₂) a₁
    have hmono : m * ‖a₂ - a₁‖ ^ 2 ≤ ⟪g a₂ - g a₁, a₂ - a₁⟫_ℝ := by
      rw [norm_sub_rev a₁ a₂] at h2
      have hneg : ⟪g a₂, a₁ - a₂⟫_ℝ = -⟪g a₂, a₂ - a₁⟫_ℝ := by
        rw [show a₁ - a₂ = -(a₂ - a₁) by abel, inner_neg_right]
      rw [inner_sub_left]
      linarith
    have hdual_inner : ⟪g a₂ - g a₁, a₂ - a₁⟫_ℝ = ⟪lam₂ - lam₁, B₂ - B₁⟫_ℝ := by
      rw [inner_sub_left, hkkt₂.stationarity (a₂ - a₁), hkkt₁.stationarity (a₂ - a₁),
        ← inner_sub_left, map_sub, hkkt₂.feasible, hkkt₁.feasible]
    have hdual_bd := norm_dual_sub_le_mul_norm_primal_sub_of_isEqKKTPoint hsmooth hR hkkt₁ hkkt₂
    have hcs : m * ‖a₂ - a₁‖ ^ 2 ≤ (M * ‖R‖ * ‖B₂ - B₁‖) * ‖a₂ - a₁‖ := by
      calc m * ‖a₂ - a₁‖ ^ 2 ≤ ⟪lam₂ - lam₁, B₂ - B₁⟫_ℝ := hdual_inner ▸ hmono
        _ ≤ ‖lam₂ - lam₁‖ * ‖B₂ - B₁‖ := real_inner_le_norm _ _
        _ ≤ (M * ‖R‖ * ‖a₂ - a₁‖) * ‖B₂ - B₁‖ :=
          mul_le_mul_of_nonneg_right hdual_bd (norm_nonneg _)
        _ = (M * ‖R‖ * ‖B₂ - B₁‖) * ‖a₂ - a₁‖ := by ring
    have hlin : m * ‖a₂ - a₁‖ ≤ M * ‖R‖ * ‖B₂ - B₁‖ :=
      le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hcs) hpos
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀' hm).2 hlin

/-- **Dual Lipschitz stability** of Lagrange multipliers with respect to the right-hand side `B`:
`‖lam₂ - lam₁‖ ≤ (M ^ 2 * ‖R‖ ^ 2 / m) * ‖B₂ - B₁‖`. -/
theorem norm_dual_sub_le_of_isEqKKTPoint {m M : ℝ} {f : V → ℝ} {g : V → V}
    {L : V →L[ℝ] Y} {R : Y →L[ℝ] V}
    (hm : 0 < m) (hconv : StrongConvexOn univ m f) (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hR : L.comp R = ContinuousLinearMap.id ℝ Y)
    {B₁ B₂ : Y} {a₁ a₂ : V} {lam₁ lam₂ : Y}
    (hkkt₁ : IsEqKKTPoint g L B₁ a₁ lam₁) (hkkt₂ : IsEqKKTPoint g L B₂ a₂ lam₂) :
    ‖lam₂ - lam₁‖ ≤ (M ^ 2 * ‖R‖ ^ 2 / m) * ‖B₂ - B₁‖ := by
  have hM : 0 ≤ M := hsmooth.nonneg
  have hdual := norm_dual_sub_le_mul_norm_primal_sub_of_isEqKKTPoint hsmooth hR hkkt₁ hkkt₂
  have hprim := norm_primal_sub_le_of_isEqKKTPoint hm hconv hsmooth hR hkkt₁ hkkt₂
  calc ‖lam₂ - lam₁‖ ≤ M * ‖R‖ * ‖a₂ - a₁‖ := hdual
    _ ≤ M * ‖R‖ * ((M * ‖R‖ / m) * ‖B₂ - B₁‖) :=
      mul_le_mul_of_nonneg_left hprim (mul_nonneg hM (norm_nonneg R))
    _ = (M ^ 2 * ‖R‖ ^ 2 / m) * ‖B₂ - B₁‖ := by ring

/-- **First-order supporting hyperplane lower bound for `eqOptimalValue`**: for convex
differentiable `f`, `0 ≤ eqOptimalValue f L B₂ - eqOptimalValue f L B₁ - ⟪lam₁, B₂ - B₁⟫_ℝ`. -/
theorem eqOptimalValue_sub_sub_inner_nonneg {f : V → ℝ} {g : V → V} {L : V →L[ℝ] Y}
    (hf : ConvexOn ℝ univ f) (hg : ∀ x : V, HasFDerivAt f (innerSL ℝ (g x)) x)
    {B₁ B₂ : Y} {a₁ a₂ : V} {lam₁ lam₂ : Y}
    (hkkt₁ : IsEqKKTPoint g L B₁ a₁ lam₁) (hkkt₂ : IsEqKKTPoint g L B₂ a₂ lam₂) :
    0 ≤ eqOptimalValue f L B₂ - eqOptimalValue f L B₁ - ⟪lam₁, B₂ - B₁⟫_ℝ := by
  rw [eqOptimalValue_eq_of_isEqKKTPoint hf hg hkkt₁, eqOptimalValue_eq_of_isEqKKTPoint hf hg hkkt₂]
  have htan := hf.add_inner_le_of_hasFDerivAt (hg a₁) a₂
  have hinner : ⟪g a₁, a₂ - a₁⟫_ℝ = ⟪lam₁, B₂ - B₁⟫_ℝ := by
    rw [hkkt₁.stationarity (a₂ - a₁), map_sub, hkkt₂.feasible, hkkt₁.feasible]
  linarith

/-- **Strong-convexity quadratic lower bound for `eqOptimalValue`**: for `m`-strongly convex
differentiable `f` (`0 ≤ m`),
`(m / 2) * ‖a₂ - a₁‖ ^ 2 ≤ eqOptimalValue f L B₂ - eqOptimalValue f L B₁ - ⟪lam₁, B₂ - B₁⟫_ℝ`. -/
theorem half_mul_norm_sub_sq_le_eqOptimalValue_sub_sub_inner {m : ℝ} {f : V → ℝ} {g : V → V}
    {L : V →L[ℝ] Y} (hm : 0 ≤ m) (hconv : StrongConvexOn univ m f)
    (hg : ∀ x : V, HasFDerivAt f (innerSL ℝ (g x)) x)
    {B₁ B₂ : Y} {a₁ a₂ : V} {lam₁ lam₂ : Y}
    (hkkt₁ : IsEqKKTPoint g L B₁ a₁ lam₁) (hkkt₂ : IsEqKKTPoint g L B₂ a₂ lam₂) :
    (m / 2) * ‖a₂ - a₁‖ ^ 2 ≤
      eqOptimalValue f L B₂ - eqOptimalValue f L B₁ - ⟪lam₁, B₂ - B₁⟫_ℝ := by
  have hf : ConvexOn ℝ univ f := hconv.convexOn (fun _ ↦ by positivity)
  rw [eqOptimalValue_eq_of_isEqKKTPoint hf hg hkkt₁, eqOptimalValue_eq_of_isEqKKTPoint hf hg hkkt₂]
  have htan := hconv.add_inner_add_half_le_of_hasFDerivAt (hg a₁) a₂
  have hinner : ⟪g a₁, a₂ - a₁⟫_ℝ = ⟪lam₁, B₂ - B₁⟫_ℝ := by
    rw [hkkt₁.stationarity (a₂ - a₁), map_sub, hkkt₂.feasible, hkkt₁.feasible]
  linarith

/-- **Quadratic upper sandwich for `eqOptimalValue`**: for convex `M`-smooth `f` and a right
inverse `R` of `L`, `eqOptimalValue f L B₂ - eqOptimalValue f L B₁ - ⟪lam₁, B₂ - B₁⟫_ℝ` is at most
`(M / 2 * ‖R‖ ^ 2) * ‖B₂ - B₁‖ ^ 2`. -/
theorem eqOptimalValue_sub_sub_inner_le {M : ℝ} {f : V → ℝ} {g : V → V}
    {L : V →L[ℝ] Y} {R : Y →L[ℝ] V}
    (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hR : L.comp R = ContinuousLinearMap.id ℝ Y)
    {B₁ B₂ : Y} {a₁ a₂ : V} {lam₁ lam₂ : Y}
    (hkkt₁ : IsEqKKTPoint g L B₁ a₁ lam₁) (hkkt₂ : IsEqKKTPoint g L B₂ a₂ lam₂) :
    eqOptimalValue f L B₂ - eqOptimalValue f L B₁ - ⟪lam₁, B₂ - B₁⟫_ℝ ≤
      (M / 2 * ‖R‖ ^ 2) * ‖B₂ - B₁‖ ^ 2 := by
  have hRL : ∀ y : Y, L (R y) = y := fun y ↦ by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
      DFunLike.congr_fun hR y
  let z : V := a₁ + R (B₂ - B₁)
  have hz_feas : z ∈ eqFeasibleSet L B₂ := by
    rw [mem_eqFeasibleSet_iff, map_add, hkkt₁.feasible, hRL (B₂ - B₁), add_sub_cancel]
  have ⟨_, hmin₂⟩ := isMinOn_eqFeasibleSet_of_isEqKKTPoint hf hsmooth.hasFDerivAt hkkt₂
  have hf₂_le : f a₂ ≤ f z := hmin₂ hz_feas
  have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq a₁ z
  have hz_sub : z - a₁ = R (B₂ - B₁) := add_sub_cancel_left a₁ (R (B₂ - B₁))
  have hinner : ⟪g a₁, z - a₁⟫_ℝ = ⟪lam₁, B₂ - B₁⟫_ℝ := by
    rw [hz_sub, hkkt₁.stationarity (R (B₂ - B₁)), hRL (B₂ - B₁)]
  have hnorm_sq : ‖z - a₁‖ ^ 2 ≤ ‖R‖ ^ 2 * ‖B₂ - B₁‖ ^ 2 := by
    rw [hz_sub, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (R.le_opNorm (B₂ - B₁)) 2
  have hquad : M / 2 * ‖z - a₁‖ ^ 2 ≤ (M / 2 * ‖R‖ ^ 2) * ‖B₂ - B₁‖ ^ 2 := by
    have hM2 : 0 ≤ M / 2 := div_nonneg hsmooth.nonneg zero_le_two
    calc M / 2 * ‖z - a₁‖ ^ 2 ≤ M / 2 * (‖R‖ ^ 2 * ‖B₂ - B₁‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm_sq hM2
      _ = (M / 2 * ‖R‖ ^ 2) * ‖B₂ - B₁‖ ^ 2 := by ring
  rw [eqOptimalValue_eq_of_isEqKKTPoint hf hsmooth.hasFDerivAt hkkt₁,
    eqOptimalValue_eq_of_isEqKKTPoint hf hsmooth.hasFDerivAt hkkt₂]
  linarith

/-- **Envelope Fréchet derivative of `eqOptimalValue`**: at any `B : Y` with KKT pair `(a, lam)`,
the Fréchet derivative of `B' ↦ eqOptimalValue f L B'` at `B` is `innerSL ℝ lam`. -/
theorem hasFDerivAt_eqOptimalValue [CompleteSpace V] [CompleteSpace Y]
    {m M : ℝ} {f : V → ℝ} {g : V → V} {L : V →L[ℝ] Y}
    (hm : 0 < m) (hconv : StrongConvexOn univ m f) (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hL : Function.Surjective L) {B : Y} {a : V} {lam : Y}
    (hkkt : IsEqKKTPoint g L B a lam) :
    HasFDerivAt (eqOptimalValue f L) (innerSL ℝ lam) B := by
  have hf : ConvexOn ℝ univ f := hconv.convexOn (fun _ ↦ by positivity)
  obtain ⟨R, hR, -⟩ := exists_continuousLinearMap_rightInverse_of_surjective hL
  set C : ℝ := M / 2 * ‖R‖ ^ 2
  have hC : 0 ≤ C := mul_nonneg (div_nonneg hsmooth.nonneg zero_le_two) (sq_nonneg ‖R‖)
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds B (div_pos hc (by linarith : 0 < C + 1))] with B' hB'
  obtain ⟨⟨a', lam'⟩, hkkt', -⟩ :=
    existsUnique_isEqKKTPoint hm hconv hsmooth.hasFDerivAt hL B'
  have hlow := eqOptimalValue_sub_sub_inner_nonneg hf hsmooth.hasFDerivAt hkkt hkkt'
  have hupp := eqOptimalValue_sub_sub_inner_le hf hsmooth hR hkkt hkkt'
  have hdist : ‖B' - B‖ < c / (C + 1) := by
    simpa [Metric.mem_ball, dist_eq_norm] using hB'
  rw [innerSL_apply_apply, Real.norm_eq_abs, abs_of_nonneg hlow]
  calc eqOptimalValue f L B' - eqOptimalValue f L B - ⟪lam, B' - B⟫_ℝ
      ≤ C * ‖B' - B‖ ^ 2 := hupp
    _ ≤ (C + 1) * ‖B' - B‖ * ‖B' - B‖ := by
        have hsq : 0 ≤ ‖B' - B‖ ^ 2 := sq_nonneg _
        nlinarith
    _ ≤ (C + 1) * (c / (C + 1)) * ‖B' - B‖ := by
        gcongr
    _ = c * ‖B' - B‖ := by
        rw [mul_div_cancel₀ c (by linarith : C + 1 ≠ 0)]

/-- **Envelope gradient theorem for `eqOptimalValue`**: the Hilbert-space gradient of
`B' ↦ eqOptimalValue f L B'` at `B` is the unique Lagrange multiplier `lam`. -/
theorem hasGradientAt_eqOptimalValue [CompleteSpace V] [CompleteSpace Y]
    {m M : ℝ} {f : V → ℝ} {g : V → V} {L : V →L[ℝ] Y}
    (hm : 0 < m) (hconv : StrongConvexOn univ m f) (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hL : Function.Surjective L) {B : Y} {a : V} {lam : Y}
    (hkkt : IsEqKKTPoint g L B a lam) :
    HasGradientAt (eqOptimalValue f L) lam B :=
  hasGradientAt_iff_hasFDerivAt_innerSL.2 (hasFDerivAt_eqOptimalValue hm hconv hsmooth hL hkkt)

/-- **$C^{1,1}$ smoothness of `eqOptimalValue`**: any multiplier selector `lamMap : Y → Y` solving
the KKT system at every `B : Y` is a globally `(M ^ 2 * ‖R‖ ^ 2 / m)`-Lipschitz gradient of
`eqOptimalValue f L`. -/
theorem hasLipschitzGrad_eqOptimalValue [CompleteSpace V] [CompleteSpace Y]
    {m M : ℝ} {f : V → ℝ} {g : V → V} {L : V →L[ℝ] Y} {R : Y →L[ℝ] V} {lamMap : Y → Y}
    (hm : 0 < m) (hconv : StrongConvexOn univ m f) (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hR : L.comp R = ContinuousLinearMap.id ℝ Y)
    (hlam : ∀ B : Y, ∃ a : V, IsEqKKTPoint g L B a (lamMap B)) :
    TauCeti.HasLipschitzGrad (M ^ 2 * ‖R‖ ^ 2 / m) (eqOptimalValue f L) lamMap := by
  have hM : 0 ≤ M := hsmooth.nonneg
  have hL : Function.Surjective L := fun y ↦ ⟨R y, by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
      DFunLike.congr_fun hR y⟩
  refine ⟨by positivity, fun B ↦ ?_, fun B₁ B₂ ↦ ?_⟩
  · obtain ⟨a, hkkt⟩ := hlam B
    exact hasFDerivAt_eqOptimalValue hm hconv hsmooth hL hkkt
  · obtain ⟨a₁, hkkt₁⟩ := hlam B₁
    obtain ⟨a₂, hkkt₂⟩ := hlam B₂
    exact norm_dual_sub_le_of_isEqKKTPoint hm hconv hsmooth hR hkkt₂ hkkt₁

/-- **`C¹` regularity of `eqOptimalValue`**: under strong convexity, `M`-smoothness, and
surjectivity of `L`, the parametric optimal value function `eqOptimalValue f L` is continuously
differentiable (`ContDiff ℝ 1`). -/
theorem contDiff_one_eqOptimalValue [CompleteSpace V] [CompleteSpace Y]
    {m M : ℝ} {f : V → ℝ} {g : V → V} {L : V →L[ℝ] Y}
    (hm : 0 < m) (hconv : StrongConvexOn univ m f) (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hL : Function.Surjective L) :
    ContDiff ℝ 1 (eqOptimalValue f L) := by
  obtain ⟨R, hR, -⟩ := exists_continuousLinearMap_rightInverse_of_surjective hL
  let sol : Y → V × Y := fun B ↦
    Classical.choose (existsUnique_isEqKKTPoint hm hconv hsmooth.hasFDerivAt hL B).exists
  have hsol : ∀ B : Y, IsEqKKTPoint g L B (sol B).1 (sol B).2 := fun B ↦
    Classical.choose_spec (existsUnique_isEqKKTPoint hm hconv hsmooth.hasFDerivAt hL B).exists
  let lamMap : Y → Y := fun B ↦ (sol B).2
  have hlip : TauCeti.HasLipschitzGrad (M ^ 2 * ‖R‖ ^ 2 / m) (eqOptimalValue f L) lamMap :=
    hasLipschitzGrad_eqOptimalValue hm hconv hsmooth hR (fun B ↦ ⟨(sol B).1, hsol B⟩)
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun B ↦ (hlip.hasFDerivAt B).differentiableAt, ?_⟩
  have hfderiv : fderiv ℝ (eqOptimalValue f L) = fun B ↦ innerSL ℝ (lamMap B) := by
    ext B v
    rw [(hlip.hasFDerivAt B).fderiv]
  rw [hfderiv]
  exact (innerSL ℝ : Y →L[ℝ] Y →L[ℝ] ℝ).continuous.comp hlip.continuous_grad

/-- **Convexity of `eqOptimalValue`** for a strongly convex lower semicontinuous objective `f`
and surjective continuous linear constraint `L`. -/
theorem convexOn_eqOptimalValue [CompleteSpace V] {m : ℝ} {f : V → ℝ} {L : V →L[ℝ] Y}
    (hm : 0 < m) (hconv : StrongConvexOn univ m f) (hlsc : LowerSemicontinuous f)
    (hL : Function.Surjective L) :
    ConvexOn ℝ univ (eqOptimalValue f L) :=
  convexOn_eqOptimalValue_of_exists_isMinOn
    (hconv.convexOn (fun _ ↦ by positivity))
    (fun B ↦ (existsUnique_isMinOn_eqFeasibleSet hm hconv hlsc hL B).exists)

/-- **Strong convexity of `eqOptimalValue`** with modulus `m / ‖L‖ ^ 2` when `L ≠ 0`. -/
theorem strongConvexOn_eqOptimalValue [CompleteSpace V] {m : ℝ} {f : V → ℝ} {L : V →L[ℝ] Y}
    (hm : 0 < m) (hconv : StrongConvexOn univ m f) (hlsc : LowerSemicontinuous f)
    (hL : Function.Surjective L) (hL_ne : L ≠ 0) :
    StrongConvexOn univ (m / ‖L‖ ^ 2) (eqOptimalValue f L) := by
  have hL_pos : 0 < ‖L‖ := norm_pos_iff.2 hL_ne
  refine ⟨convex_univ, fun B₁ _ B₂ _ t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
  obtain ⟨a₁, ha₁, hmin₁⟩ := (existsUnique_isMinOn_eqFeasibleSet hm hconv hlsc hL B₁).exists
  obtain ⟨a₂, ha₂, hmin₂⟩ := (existsUnique_isMinOn_eqFeasibleSet hm hconv hlsc hL B₂).exists
  obtain ⟨a, ha, hmin_c⟩ :=
    (existsUnique_isMinOn_eqFeasibleSet hm hconv hlsc hL (t₁ • B₁ + t₂ • B₂)).exists
  have hfeas : t₁ • a₁ + t₂ • a₂ ∈ eqFeasibleSet L (t₁ • B₁ + t₂ • B₂) := by
    rw [mem_eqFeasibleSet_iff, map_add, map_smul, map_smul, mem_eqFeasibleSet_iff.1 ha₁,
      mem_eqFeasibleSet_iff.1 ha₂]
  have hle : eqOptimalValue f L (t₁ • B₁ + t₂ • B₂) ≤ f (t₁ • a₁ + t₂ • a₂) := by
    rw [eqOptimalValue_eq_of_isMinOn ha hmin_c]
    exact hmin_c hfeas
  have hsc := hconv.2 (mem_univ a₁) (mem_univ a₂) ht₁ ht₂ hsum
  have hnorm_B : ‖B₁ - B₂‖ ≤ ‖L‖ * ‖a₁ - a₂‖ := by
    have hdiff : L (a₁ - a₂) = B₁ - B₂ := by
      rw [map_sub, mem_eqFeasibleSet_iff.1 ha₁, mem_eqFeasibleSet_iff.1 ha₂]
    simpa only [hdiff] using L.le_opNorm (a₁ - a₂)
  have hnorm_sq : ‖B₁ - B₂‖ ^ 2 / ‖L‖ ^ 2 ≤ ‖a₁ - a₂‖ ^ 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hL_pos)]
    have hsq : ‖B₁ - B₂‖ ^ 2 ≤ (‖L‖ * ‖a₁ - a₂‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_B 2
    nlinarith [mul_pow ‖L‖ ‖a₁ - a₂‖ 2]
  have hmod : t₁ * t₂ * (m / ‖L‖ ^ 2 / 2 * ‖B₁ - B₂‖ ^ 2) ≤
      t₁ * t₂ * (m / 2 * ‖a₁ - a₂‖ ^ 2) := by
    have hfac : 0 ≤ t₁ * t₂ * (m / 2) := by positivity
    have hrew : t₁ * t₂ * (m / ‖L‖ ^ 2 / 2 * ‖B₁ - B₂‖ ^ 2) =
        t₁ * t₂ * (m / 2) * (‖B₁ - B₂‖ ^ 2 / ‖L‖ ^ 2) := by ring
    have hrew2 : t₁ * t₂ * (m / 2 * ‖a₁ - a₂‖ ^ 2) =
        t₁ * t₂ * (m / 2) * ‖a₁ - a₂‖ ^ 2 := by ring
    rw [hrew, hrew2]
    exact mul_le_mul_of_nonneg_left hnorm_sq hfac
  rw [eqOptimalValue_eq_of_isMinOn ha₁ hmin₁, eqOptimalValue_eq_of_isMinOn ha₂ hmin₂]
  simp only [smul_eq_mul] at hsc ⊢
  linarith

end StabilityAndEnvelope

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/- Concrete positive witness on `V = EuclideanSpace ℝ (Fin 2)`, `Y = ℝ`, `f x = ‖x‖ ^ 2 / 2`,
and first-coordinate projection `L x = x 0`: surjectivity, unique KKT pair
`(EuclideanSpace.single 0 B, B)`, exact optimal value `B ^ 2 / 2`, gradient `B`, and
`ContDiff ℝ 1`. -/
example :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    Function.Surjective L ∧
      (∀ B : ℝ, IsEqKKTPoint id L B (EuclideanSpace.single (0 : Fin 2) B) B) ∧
      (∀ B : ℝ, ∃! p : EuclideanSpace ℝ (Fin 2) × ℝ, IsEqKKTPoint id L B p.1 p.2) ∧
      (∀ B : ℝ, eqOptimalValue f L B = B ^ 2 / 2) ∧
      (∀ B : ℝ, HasGradientAt (eqOptimalValue f L) B B) ∧
      ContDiff ℝ 1 (eqOptimalValue f L) := by
  intro f L
  have hsmooth : TauCeti.HasLipschitzGrad 1 f id := TauCeti.hasLipschitzGrad_half_norm_sq
  have hconv : StrongConvexOn univ 1 f := by
    rw [strongConvexOn_iff_convex]
    have hzero : (fun x : EuclideanSpace ℝ (Fin 2) ↦ f x - 1 / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 := by
      ext x
      simp [f]
      ring
    rw [hzero]
    exact convexOn_const 0 convex_univ
  have hL_single : ∀ B : ℝ, L (EuclideanSpace.single (0 : Fin 2) B) = B := fun B ↦ by
    simp [L, EuclideanSpace.proj, PiLp.proj_apply]
  have hsurj : Function.Surjective L := fun B ↦ ⟨EuclideanSpace.single (0 : Fin 2) B, hL_single B⟩
  have hkkt : ∀ B : ℝ, IsEqKKTPoint id L B (EuclideanSpace.single (0 : Fin 2) B) B := by
    intro B
    refine ⟨fun v ↦ ?_, hL_single B⟩
    have hinner : ⟪EuclideanSpace.single (0 : Fin 2) B, v⟫_ℝ = B * v 0 := by
      simp [EuclideanSpace.inner_single_left]
    simp [L, EuclideanSpace.proj, PiLp.proj_apply, hinner, mul_comm]
  have hval : ∀ B : ℝ, eqOptimalValue f L B = B ^ 2 / 2 := by
    intro B
    rw [eqOptimalValue_eq_of_isEqKKTPoint (hconv.convexOn (fun _ ↦ by positivity))
      hsmooth.hasFDerivAt (hkkt B)]
    simp [f]
  refine ⟨hsurj, hkkt,
    fun B ↦ existsUnique_isEqKKTPoint zero_lt_one hconv hsmooth.hasFDerivAt hsurj B,
    hval, fun B ↦ hasGradientAt_eqOptimalValue zero_lt_one hconv hsmooth hsurj (hkkt B),
    contDiff_one_eqOptimalValue zero_lt_one hconv hsmooth hsurj⟩

/- Negative sharpness witness: the non-surjective zero operator `0 : ℝ →L[ℝ] ℝ` has empty
feasible set at `B = 1` and admits no KKT pair at `B = 1`. -/
example :
    ¬ Function.Surjective (0 : ℝ →L[ℝ] ℝ) ∧
      eqFeasibleSet (0 : ℝ →L[ℝ] ℝ) (1 : ℝ) = ∅ ∧
      ∀ a lam : ℝ, ¬ IsEqKKTPoint id (0 : ℝ →L[ℝ] ℝ) (1 : ℝ) a lam := by
  refine ⟨?_, ?_, fun a lam h ↦ ?_⟩
  · intro hsurj
    obtain ⟨x, hx⟩ := hsurj 1
    simp at hx
  · ext a
    simp
  · have hfeas := h.feasible
    simp at hfeas

end Witnesses

end PaperLib.Optimization

end
