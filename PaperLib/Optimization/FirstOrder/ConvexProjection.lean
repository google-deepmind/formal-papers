/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.StrongQuasiconvexProjection
public import PaperLib.Analysis.Normed.BestApproximation
public import PaperLib.Optimization.FirstOrder.Halpern

/-!
# Hilbert Convex Projections, Feasible Inexact Projections, and Conditional Gradient Termination

Reusable Euclidean/Hilbert convex metric projection and reflection infrastructure built directly on
`Convex.generalizedProj`, `NormedSpace.IsChebyshev`, `IsFirmlyNonexpansive`, and `reflectOp`
(from `PaperLib.Optimization.FirstOrder.Halpern`), proved under standard Lean axioms:

1. **Convex metric projection and reflection**: `PaperLib.Optimization.convexProj` and
   `PaperLib.Optimization.convexReflect`, variational inequality characterization, Pythagorean
   descent, firm nonexpansiveness, $1$-Lipschitz continuity, continuity, and the Chebyshev bridge.
2. **Canonical constraint sets**: closed half-spaces `PaperLib.Optimization.closedHalfSpace` (with
   exact closed-form projection) and quadratic sublevel sets `PaperLib.Optimization.quadLevelSet`
   (closedness, convexity under symmetric PSD operators, nonemptiness, boundedness, and
   proper-space compactness under coercivity).
3. **Feasible inexact projections and reflections**: `PaperLib.Optimization.inexactProjSet` and
   `PaperLib.Optimization.inexactReflectSet` at scalar tolerance `δ : ℝ`, nonemptiness,
   monotonicity, exact singleton collapse at `δ = 0`, firm nonexpansiveness counterpart, sharp
   projection error bound `Real.sqrt δ`, and reflection nonexpansiveness counterpart.
4. **Exact-line-search Conditional Gradient (`CondG`) for projection**:
   `PaperLib.Optimization.condGStepSize`, `PaperLib.Optimization.IsCondGProjSeq`, exact `[0, 1]`
   line-search minimality, feasibility invariance, inexact projection validity, existence on compact
   sets, and finite termination for `δ > 0`.

## Main declarations

- **Metric projection & reflection**: `PaperLib.Optimization.convexProj`,
  `PaperLib.Optimization.convexProj_def`, `PaperLib.Optimization.convexProj_mem`,
  `PaperLib.Optimization.eq_convexProj_iff_inner_le_zero`,
  `PaperLib.Optimization.inner_sub_convexProj_le_zero`,
  `PaperLib.Optimization.convexProj_eq_self_of_mem`,
  `PaperLib.Optimization.convexProj_eq_self_iff`, `PaperLib.Optimization.convexProj_idem`,
  `PaperLib.Optimization.norm_convexProj_sub_sq_add_norm_sq_le`,
  `PaperLib.Optimization.isFirmlyNonexpansive_convexProj`,
  `PaperLib.Optimization.lipschitzWith_one_convexProj`,
  `PaperLib.Optimization.continuous_convexProj`,
  `PaperLib.Optimization.isChebyshev_of_convex_isClosed_nonempty`,
  `PaperLib.Optimization.convexProj_eq_chebyshevProj`, `PaperLib.Optimization.convexReflect`,
  `PaperLib.Optimization.convexReflect_def`, `PaperLib.Optimization.convexReflect_apply`,
  `PaperLib.Optimization.lipschitzWith_one_convexReflect`,
  `PaperLib.Optimization.continuous_convexReflect`,
  `PaperLib.Optimization.convexReflect_eq_self_iff`,
  `PaperLib.Optimization.convexReflect_eq_self_of_mem`.
- **Canonical constraint sets**: `PaperLib.Optimization.closedHalfSpace`,
  `PaperLib.Optimization.closedHalfSpace_def`, `PaperLib.Optimization.mem_closedHalfSpace_iff`,
  `PaperLib.Optimization.isClosed_closedHalfSpace`, `PaperLib.Optimization.convex_closedHalfSpace`,
  `PaperLib.Optimization.nonempty_closedHalfSpace`,
  `PaperLib.Optimization.convexProj_closedHalfSpace`, `PaperLib.Optimization.quadLevelSet`,
  `PaperLib.Optimization.quadLevelSet_def`, `PaperLib.Optimization.mem_quadLevelSet_iff`,
  `PaperLib.Optimization.isClosed_quadLevelSet`, `PaperLib.Optimization.convex_quadLevelSet`,
  `PaperLib.Optimization.nonempty_quadLevelSet`, `PaperLib.Optimization.isBounded_quadLevelSet`,
  `PaperLib.Optimization.isCompact_quadLevelSet`.
- **Inexact projections & reflections**: `PaperLib.Optimization.inexactProjSet`,
  `PaperLib.Optimization.inexactProjSet_def`, `PaperLib.Optimization.mem_inexactProjSet_iff`,
  `PaperLib.Optimization.convexProj_mem_inexactProjSet`,
  `PaperLib.Optimization.inexactProjSet_nonempty`,
  `PaperLib.Optimization.inexactProjSet_zero_eq_singleton`,
  `PaperLib.Optimization.inexactProjSet_mono`,
  `PaperLib.Optimization.norm_sub_sq_le_of_mem_inexactProjSet`,
  `PaperLib.Optimization.norm_sub_convexProj_le_of_mem_inexactProjSet`,
  `PaperLib.Optimization.inexactReflectSet`, `PaperLib.Optimization.inexactReflectSet_def`,
  `PaperLib.Optimization.mem_inexactReflectSet_iff`,
  `PaperLib.Optimization.convexReflect_mem_inexactReflectSet`,
  `PaperLib.Optimization.inexactReflectSet_zero_eq_singleton`,
  `PaperLib.Optimization.norm_sub_convexReflect_sq_le_of_mem_inexactProjSet`.
- **Conditional Gradient (`CondG`) projection**: `PaperLib.Optimization.condGStepSize`,
  `PaperLib.Optimization.condGStepSize_def`, `PaperLib.Optimization.condGStepSize_mem_Icc`,
  `PaperLib.Optimization.condGStepSize_isMinOn`, `PaperLib.Optimization.IsCondGProjSeq`,
  `PaperLib.Optimization.isCondGProjSeq_def`, `PaperLib.Optimization.isCondGProjSeq_iff`,
  `PaperLib.Optimization.IsCondGProjSeq.mem`,
  `PaperLib.Optimization.IsCondGProjSeq.mem_inexactProjSet_of_stop`,
  `PaperLib.Optimization.exists_isCondGProjSeq`, `PaperLib.Optimization.exists_condG_stop`,
  `PaperLib.Optimization.exists_condG_mem_inexactProjSet`.

## References

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, Springer, 2017, DOI:10.1007/978-3-319-48311-5.
* F. Deutsch, *Best Approximation in Inner Product Spaces*, Springer, 2001,
  DOI:10.1007/978-1-4684-9298-9.
* A. Cegielski, *Iterative Methods for Fixed Point Problems in Hilbert Spaces*, Springer, 2012,
  DOI:10.1007/978-3-642-30901-4.
* M. Frank and P. Wolfe, *An algorithm for quadratic programming*, Naval Research Logistics
  Quarterly (1956), DOI:10.1002/nav.3800030109.
* S. Lacoste-Julien and M. Jaggi, *On the Global Linear Convergence of Frank-Wolfe Optimization
  Variants*, arXiv:1511.05932 (2015), DOI:10.48550/arxiv.1511.05932.
* R. Díaz Millán, O. P. Ferreira, J. Ugon, *Approximate Douglas-Rachford algorithm for two-sets
  convex feasibility problems*, arXiv:2105.13005 (2021) (source licensed under CC0 1.0).
-/

public section

open Set
open Optimization (reflectOp isFixedPt_reflectOp_iff)
open scoped InnerProductSpace NNReal

namespace PaperLib.Optimization

/-! ### Hilbert convex metric projection and reflection -/

section ConvexProjBase

variable {H : Type*} [NormedAddCommGroup H]

/-- The Hilbert/Euclidean metric projection of `x` onto `C`, defined as the generalized projection
`Convex.generalizedProj (fun z : H ↦ ‖z‖) C x`. -/
noncomputable def convexProj (C : Set H) (x : H) : H :=
  Convex.generalizedProj (fun z : H ↦ ‖z‖) C x

/-- Definitional formula for `PaperLib.Optimization.convexProj`. -/
lemma convexProj_def (C : Set H) (x : H) :
    convexProj C x = Convex.generalizedProj (fun z : H ↦ ‖z‖) C x := by rfl

/-- On any Chebyshev set `C`, `PaperLib.Optimization.convexProj` agrees with
`NormedSpace.chebyshevProj`. -/
theorem convexProj_eq_chebyshevProj {C : Set H} (hCh : NormedSpace.IsChebyshev C) (x : H) :
    convexProj C x = NormedSpace.chebyshevProj hCh x := by
  have hex : ∃ p ∈ C, IsMinOn (fun y ↦ ‖x - y‖) C p :=
    ⟨NormedSpace.chebyshevProj hCh x, NormedSpace.chebyshevProj_mem hCh x,
      fun y hy ↦ NormedSpace.norm_sub_chebyshevProj_le hCh x hy⟩
  rw [convexProj_def]
  exact (NormedSpace.eq_chebyshevProj_iff_forall_norm_sub_le hCh).mpr
    ⟨Convex.generalizedProj_mem hex, Convex.isMinOn_sub_generalizedProj hex⟩

end ConvexProjBase

section ConvexProjInner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every point `x ∈ C` of a convex set `C` is fixed by `PaperLib.Optimization.convexProj C`. -/
@[simp, grind =]
theorem convexProj_eq_self_of_mem {C : Set H} (hC : Convex ℝ C) {x : H} (hx : x ∈ C) :
    convexProj C x = x := by
  rw [convexProj_def]
  exact Convex.generalizedProj_eq_self_of_mem norm_nonneg norm_zero
    Convex.isStronglyQuasiconvex_norm hC hx

/-- The reflection operator `2 • convexProj C x - x` associated with `convexProj C`. -/
noncomputable def convexReflect (C : Set H) (x : H) : H := reflectOp (convexProj C) x

/-- Definitional formula for `PaperLib.Optimization.convexReflect`. -/
lemma convexReflect_def (C : Set H) (x : H) :
    convexReflect C x = reflectOp (convexProj C) x := by rfl

/-- Evaluation formula for `PaperLib.Optimization.convexReflect`. -/
@[simp, grind =]
theorem convexReflect_apply (C : Set H) (x : H) :
    convexReflect C x = (2 : ℝ) • convexProj C x - x := by rfl

/-- Every point `x ∈ C` of a convex set `C` is fixed by `PaperLib.Optimization.convexReflect C`. -/
theorem convexReflect_eq_self_of_mem {C : Set H} (hC : Convex ℝ C) {x : H} (hx : x ∈ C) :
    convexReflect C x = x := by
  rw [convexReflect_apply, convexProj_eq_self_of_mem hC hx, two_smul, add_sub_cancel_right]

end ConvexProjInner

section ConvexProjComplete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The projection `convexProj C x` onto a nonempty closed convex set `C` belongs to `C`. -/
theorem convexProj_mem {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C) (hC : Convex ℝ C)
    (x : H) : convexProj C x ∈ C := by
  obtain ⟨p, hp, _⟩ := Convex.existsUnique_isMinOn_norm_sub hCne hCcl hC x
  rw [convexProj_def]
  exact Convex.generalizedProj_mem ⟨p, hp⟩

/-- Variational inequality characterization of `PaperLib.Optimization.convexProj` onto a nonempty
closed convex set `C` in a complete real inner product space. -/
theorem eq_convexProj_iff_inner_le_zero {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hC : Convex ℝ C) {x p : H} :
    p = convexProj C x ↔ p ∈ C ∧ ∀ y ∈ C, ⟪x - p, y - p⟫_ℝ ≤ 0 := by
  rw [convexProj_def]
  exact Convex.eq_generalizedProj_norm_iff_inner_le_zero hCne hCcl hC

/-- Variational inequality satisfied by `convexProj C x`:
`⟪x - convexProj C x, y - convexProj C x⟫_ℝ ≤ 0` for all `y ∈ C`. -/
theorem inner_sub_convexProj_le_zero {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hC : Convex ℝ C) (x : H) {y : H} (hy : y ∈ C) :
    ⟪x - convexProj C x, y - convexProj C x⟫_ℝ ≤ 0 :=
  ((eq_convexProj_iff_inner_le_zero hCne hCcl hC).mp rfl).2 y hy

/-- Fixed-point characterization of `PaperLib.Optimization.convexProj` on a nonempty closed convex
set. -/
@[simp]
theorem convexProj_eq_self_iff {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hC : Convex ℝ C) {x : H} : convexProj C x = x ↔ x ∈ C :=
  ⟨fun h ↦ h ▸ convexProj_mem hCne hCcl hC x, convexProj_eq_self_of_mem hC⟩

/-- Idempotence of `PaperLib.Optimization.convexProj` onto a nonempty closed convex set. -/
@[simp, grind =]
theorem convexProj_idem {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C) (hC : Convex ℝ C)
    (x : H) : convexProj C (convexProj C x) = convexProj C x :=
  convexProj_eq_self_of_mem hC (convexProj_mem hCne hCcl hC x)

/-- Quadratic Pythagorean descent inequality for `PaperLib.Optimization.convexProj`:
`‖convexProj C v - z‖ ^ 2 ≤ ‖v - z‖ ^ 2 - ‖convexProj C v - v‖ ^ 2` for every `z ∈ C`. -/
theorem norm_convexProj_sub_sq_add_norm_sq_le {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hC : Convex ℝ C) (v : H) {z : H} (hz : z ∈ C) :
    ‖convexProj C v - z‖ ^ 2 ≤ ‖v - z‖ ^ 2 - ‖convexProj C v - v‖ ^ 2 := by
  set p := convexProj C v
  have hin : ⟪v - p, z - p⟫_ℝ ≤ 0 := inner_sub_convexProj_le_zero hCne hCcl hC v hz
  have hexp : ‖v - z‖ ^ 2 = ‖v - p‖ ^ 2 - 2 * ⟪v - p, z - p⟫_ℝ + ‖z - p‖ ^ 2 := by
    rw [show v - z = (v - p) - (z - p) by abel, norm_sub_sq_real]
  rw [norm_sub_rev p z, norm_sub_rev p v]
  linarith

/-- The metric projection `convexProj C` onto any nonempty closed convex set is firmly
nonexpansive. -/
theorem isFirmlyNonexpansive_convexProj {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hC : Convex ℝ C) : IsFirmlyNonexpansive (convexProj C) := by
  rw [isFirmlyNonexpansive_iff_isCocoercive_one, isCocoercive_iff]
  intro x y
  set px := convexProj C x
  set py := convexProj C y
  have h1 : ⟪x - px, py - px⟫_ℝ ≤ 0 :=
    inner_sub_convexProj_le_zero hCne hCcl hC x (convexProj_mem hCne hCcl hC y)
  have h2 : ⟪y - py, px - py⟫_ℝ ≤ 0 :=
    inner_sub_convexProj_le_zero hCne hCcl hC y (convexProj_mem hCne hCcl hC x)
  have hlin : ⟪(x - px) - (y - py), py - px⟫_ℝ =
      ⟪x - px, py - px⟫_ℝ + ⟪y - py, px - py⟫_ℝ := by
    rw [inner_sub_left, show px - py = -(py - px) by abel, inner_neg_right]
    ring
  have hsq : ⟪(x - px) - (y - py), py - px⟫_ℝ = ‖px - py‖ ^ 2 - ⟪px - py, x - y⟫_ℝ := by
    rw [show (x - px) - (y - py) = (x - y) - (px - py) by abel, inner_sub_left,
      show py - px = -(px - py) by abel, inner_neg_right, inner_neg_right,
      real_inner_self_eq_norm_sq, real_inner_comm (x - y) (px - py)]
    ring
  linarith

/-- The metric projection `convexProj C` onto any nonempty closed convex set is `1`-Lipschitz. -/
theorem lipschitzWith_one_convexProj {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hC : Convex ℝ C) : LipschitzWith 1 (convexProj C) :=
  (isFirmlyNonexpansive_convexProj hCne hCcl hC).lipschitzWith_one

/-- The metric projection `convexProj C` onto any nonempty closed convex set is continuous. -/
theorem continuous_convexProj {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hC : Convex ℝ C) : Continuous (convexProj C) :=
  (lipschitzWith_one_convexProj hCne hCcl hC).continuous

/-- Every nonempty closed convex subset of a complete real inner product space is Chebyshev. -/
theorem isChebyshev_of_convex_isClosed_nonempty {C : Set H} (hCne : C.Nonempty)
    (hCcl : IsClosed C) (hC : Convex ℝ C) : NormedSpace.IsChebyshev C := by
  intro x
  obtain ⟨p, hp, huniq⟩ := Convex.existsUnique_isMinOn_norm_sub hCne hCcl hC x
  refine ⟨p, (NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le hCne).mpr hp, fun q hq ↦ ?_⟩
  exact huniq q ((NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le hCne).mp hq)

/-- The reflection `convexReflect C` associated with a nonempty closed convex set is
`1`-Lipschitz. -/
theorem lipschitzWith_one_convexReflect {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hC : Convex ℝ C) : LipschitzWith 1 (convexReflect C) := by
  have hfun : convexReflect C = fun x ↦ (2 : ℝ) • convexProj C x - x := by
    ext x
    exact convexReflect_apply C x
  rw [hfun]
  exact isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id.mp
    (isFirmlyNonexpansive_convexProj hCne hCcl hC)

/-- The reflection `convexReflect C` associated with a nonempty closed convex set is continuous. -/
theorem continuous_convexReflect {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hC : Convex ℝ C) : Continuous (convexReflect C) :=
  (lipschitzWith_one_convexReflect hCne hCcl hC).continuous

/-- Fixed-point characterization of `PaperLib.Optimization.convexReflect` on a nonempty closed
convex set. -/
theorem convexReflect_eq_self_iff {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hC : Convex ℝ C) {x : H} : convexReflect C x = x ↔ x ∈ C := by
  rw [convexReflect_def, ← Function.IsFixedPt, isFixedPt_reflectOp_iff]
  exact convexProj_eq_self_iff hCne hCcl hC

end ConvexProjComplete

/-! ### Canonical constraint sets: closed half-spaces and quadratic sublevel sets -/

section CanonicalConstraintSets

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Closed half-space `{x : H | c ≤ ⟪a, x⟫_ℝ}` determined by normal `a : H` and threshold `c : ℝ`.
-/
def closedHalfSpace (a : H) (c : ℝ) : Set H := {x : H | c ≤ ⟪a, x⟫_ℝ}

/-- Definitional formula for `PaperLib.Optimization.closedHalfSpace`. -/
lemma closedHalfSpace_def (a : H) (c : ℝ) :
    closedHalfSpace a c = {x : H | c ≤ ⟪a, x⟫_ℝ} := by rfl

/-- Membership characterization for `PaperLib.Optimization.closedHalfSpace`. -/
@[simp, grind =]
theorem mem_closedHalfSpace_iff {a x : H} {c : ℝ} :
    x ∈ closedHalfSpace a c ↔ c ≤ ⟪a, x⟫_ℝ := Iff.rfl

/-- Every closed half-space `closedHalfSpace a c` is norm-closed. -/
theorem isClosed_closedHalfSpace (a : H) (c : ℝ) : IsClosed (closedHalfSpace a c) :=
  show IsClosed ((fun x : H ↦ ⟪a, x⟫_ℝ) ⁻¹' Set.Ici c) from
    isClosed_Ici.preimage (continuous_const.inner continuous_id)

/-- Every closed half-space `closedHalfSpace a c` is convex. -/
theorem convex_closedHalfSpace (a : H) (c : ℝ) : Convex ℝ (closedHalfSpace a c) := by
  intro x hx y hy u v hu hv huv
  rw [mem_closedHalfSpace_iff, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have h1 := mul_le_mul_of_nonneg_left (mem_closedHalfSpace_iff.mp hx) hu
  have h2 := mul_le_mul_of_nonneg_left (mem_closedHalfSpace_iff.mp hy) hv
  calc c = (u + v) * c := by rw [huv, one_mul]
    _ = u * c + v * c := add_mul _ _ _
    _ ≤ u * ⟪a, x⟫_ℝ + v * ⟪a, y⟫_ℝ := add_le_add h1 h2

/-- Whenever `a ≠ 0`, the closed half-space `closedHalfSpace a c` is nonempty. -/
theorem nonempty_closedHalfSpace {a : H} (ha : a ≠ 0) (c : ℝ) :
    (closedHalfSpace a c).Nonempty := by
  refine ⟨(c / ‖a‖ ^ 2) • a, ?_⟩
  have hna : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  rw [mem_closedHalfSpace_iff, real_inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ hna]

/-- Closed-form Euclidean projection onto a closed half-space `closedHalfSpace a c` for `a ≠ 0`. -/
theorem convexProj_closedHalfSpace {a : H} (ha : a ≠ 0) (c : ℝ) (x : H) :
    convexProj (closedHalfSpace a c) x = x + (max (c - ⟪a, x⟫_ℝ) 0 / ‖a‖ ^ 2) • a := by
  have hna : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  set θ : ℝ := max (c - ⟪a, x⟫_ℝ) 0 / ‖a‖ ^ 2
  set p : H := x + θ • a
  have hp_mem : p ∈ closedHalfSpace a c := by
    rw [mem_closedHalfSpace_iff, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq,
      show θ * ‖a‖ ^ 2 = max (c - ⟪a, x⟫_ℝ) 0 from div_mul_cancel₀ _ hna]
    linarith [le_max_left (c - ⟪a, x⟫_ℝ) 0]
  have hp_min : IsMinOn (fun y ↦ ‖x - y‖) (closedHalfSpace a c) p := by
    intro y hy
    change ‖x - p‖ ≤ ‖x - y‖
    by_cases hxc : c ≤ ⟪a, x⟫_ℝ
    · have hθ0 : θ = 0 := by simp [θ, hxc]
      have hpx : p = x := by simp [p, hθ0]
      rw [hpx, sub_self, norm_zero]
      exact norm_nonneg _
    · push Not at hxc
      have hmax : max (c - ⟪a, x⟫_ℝ) 0 = c - ⟪a, x⟫_ℝ := max_eq_left (by linarith)
      have hap : ⟪a, p⟫_ℝ = c := by
        rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          show θ * ‖a‖ ^ 2 = max (c - ⟪a, x⟫_ℝ) 0 from div_mul_cancel₀ _ hna, hmax]
        ring
      have hxp : x - p = -(θ • a) := by simp [p]
      have hθ_nonneg : 0 ≤ θ := div_nonneg (le_max_right _ _) (sq_nonneg _)
      have hayp : 0 ≤ ⟪a, y - p⟫_ℝ := by
        rw [inner_sub_right, hap]
        linarith [mem_closedHalfSpace_iff.mp hy]
      have hin : ⟪x - p, y - p⟫_ℝ ≤ 0 := by
        rw [hxp, inner_neg_left, real_inner_smul_left]
        exact neg_nonpos.mpr (mul_nonneg hθ_nonneg hayp)
      have hsq : ‖x - p‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
        calc ‖x - p‖ ^ 2
            ≤ ‖x - p‖ ^ 2 - 2 * ⟪x - p, y - p⟫_ℝ + ‖y - p‖ ^ 2 := by
              nlinarith [sq_nonneg ‖y - p‖]
          _ = ‖(x - p) - (y - p)‖ ^ 2 := (norm_sub_sq_real (x - p) (y - p)).symm
          _ = ‖x - y‖ ^ 2 := by rw [show (x - p) - (y - p) = x - y by abel]
      nlinarith [norm_nonneg (x - p), norm_nonneg (x - y)]
  rw [convexProj_def]
  exact ((Convex.eq_generalizedProj_iff_isMinOn Convex.isStronglyQuasiconvex_norm
    (convex_closedHalfSpace a c) ⟨p, hp_mem, hp_min⟩).mpr ⟨hp_mem, hp_min⟩).symm

/-- Quadratic sublevel set `{x : H | ⟪x - z₀, M (x - z₀)⟫_ℝ ≤ r}` centered at `z₀`. -/
def quadLevelSet (M : H →L[ℝ] H) (z₀ : H) (r : ℝ) : Set H :=
  {x : H | ⟪x - z₀, M (x - z₀)⟫_ℝ ≤ r}

/-- Definitional formula for `PaperLib.Optimization.quadLevelSet`. -/
lemma quadLevelSet_def (M : H →L[ℝ] H) (z₀ : H) (r : ℝ) :
    quadLevelSet M z₀ r = {x : H | ⟪x - z₀, M (x - z₀)⟫_ℝ ≤ r} := by rfl

/-- Membership characterization for `PaperLib.Optimization.quadLevelSet`. -/
@[simp, grind =]
theorem mem_quadLevelSet_iff {M : H →L[ℝ] H} {z₀ x : H} {r : ℝ} :
    x ∈ quadLevelSet M z₀ r ↔ ⟪x - z₀, M (x - z₀)⟫_ℝ ≤ r := Iff.rfl

/-- Every quadratic sublevel set `quadLevelSet M z₀ r` is norm-closed. -/
theorem isClosed_quadLevelSet (M : H →L[ℝ] H) (z₀ : H) (r : ℝ) :
    IsClosed (quadLevelSet M z₀ r) :=
  show IsClosed ((fun x : H ↦ ⟪x - z₀, M (x - z₀)⟫_ℝ) ⁻¹' Set.Iic r) from
    isClosed_Iic.preimage ((continuous_id.sub continuous_const).inner
      (M.continuous.comp (continuous_id.sub continuous_const)))

/-- A quadratic sublevel set `quadLevelSet M z₀ r` is convex whenever `M` is symmetric and positive
semidefinite. -/
theorem convex_quadLevelSet {M : H →L[ℝ] H} (hMsym : M.toLinearMap.IsSymmetric)
    (hMpsd : ∀ y : H, 0 ≤ ⟪y, M y⟫_ℝ) (z₀ : H) (r : ℝ) : Convex ℝ (quadLevelSet M z₀ r) := by
  intro x hx y hy a b ha hb hab
  rw [mem_quadLevelSet_iff]
  set u := x - z₀
  set v := y - z₀
  have hsub : (a • x + b • y) - z₀ = a • u + b • v := by
    calc (a • x + b • y) - z₀ = a • x + b • y - (a + b) • z₀ := by rw [hab, one_smul]
      _ = a • (x - z₀) + b • (y - z₀) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hsym_uv : ⟪v, M u⟫_ℝ = ⟪u, M v⟫_ℝ := by rw [real_inner_comm]; exact hMsym u v
  have hexp1 : ⟪a • u + b • v, M (a • u + b • v)⟫_ℝ =
      a ^ 2 * ⟪u, M u⟫_ℝ + 2 * a * b * ⟪u, M v⟫_ℝ + b ^ 2 * ⟪v, M v⟫_ℝ := by
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hsym_uv]
    ring
  have hexp2 : ⟪u - v, M (u - v)⟫_ℝ = ⟪u, M u⟫_ℝ - 2 * ⟪u, M v⟫_ℝ + ⟪v, M v⟫_ℝ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsym_uv]
    ring
  have hcomb : ⟪a • u + b • v, M (a • u + b • v)⟫_ℝ =
      a * ⟪u, M u⟫_ℝ + b * ⟪v, M v⟫_ℝ - a * b * ⟪u - v, M (u - v)⟫_ℝ := by
    calc ⟪a • u + b • v, M (a • u + b • v)⟫_ℝ
        = a ^ 2 * ⟪u, M u⟫_ℝ + 2 * a * b * ⟪u, M v⟫_ℝ + b ^ 2 * ⟪v, M v⟫_ℝ := hexp1
      _ = a * (a + b) * ⟪u, M u⟫_ℝ + b * (a + b) * ⟪v, M v⟫_ℝ -
            a * b * (⟪u, M u⟫_ℝ - 2 * ⟪u, M v⟫_ℝ + ⟪v, M v⟫_ℝ) := by ring
      _ = a * ⟪u, M u⟫_ℝ + b * ⟪v, M v⟫_ℝ - a * b * ⟪u - v, M (u - v)⟫_ℝ := by
          rw [hab, mul_one, mul_one, hexp2]
  rw [hsub, hcomb]
  have hnonneg : 0 ≤ a * b * ⟪u - v, M (u - v)⟫_ℝ :=
    mul_nonneg (mul_nonneg ha hb) (hMpsd (u - v))
  have ha_le := mul_le_mul_of_nonneg_left (mem_quadLevelSet_iff.mp hx) ha
  have hb_le := mul_le_mul_of_nonneg_left (mem_quadLevelSet_iff.mp hy) hb
  calc a * ⟪u, M u⟫_ℝ + b * ⟪v, M v⟫_ℝ - a * b * ⟪u - v, M (u - v)⟫_ℝ
      ≤ a * ⟪u, M u⟫_ℝ + b * ⟪v, M v⟫_ℝ := sub_le_self _ hnonneg
    _ ≤ a * r + b * r := add_le_add ha_le hb_le
    _ = r := by rw [← add_mul, hab, one_mul]

/-- Whenever `0 ≤ r`, the center `z₀` lies in `quadLevelSet M z₀ r`, so the set is nonempty. -/
theorem nonempty_quadLevelSet (M : H →L[ℝ] H) (z₀ : H) {r : ℝ} (hr : 0 ≤ r) :
    (quadLevelSet M z₀ r).Nonempty :=
  ⟨z₀, by simpa [mem_quadLevelSet_iff] using hr⟩

/-- Any quadratic sublevel set `quadLevelSet M z₀ r` of a coercive operator `M` is bounded. -/
theorem isBounded_quadLevelSet {M : H →L[ℝ] H} {m : ℝ} (hm : 0 < m)
    (hM : ∀ y : H, m * ‖y‖ ^ 2 ≤ ⟪y, M y⟫_ℝ) (z₀ : H) (r : ℝ) :
    Bornology.IsBounded (quadLevelSet M z₀ r) := by
  refine (Metric.isBounded_closedBall (x := z₀) (r := Real.sqrt (max r 0 / m))).subset ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hsq : ‖x - z₀‖ ^ 2 ≤ max r 0 / m := by
    rw [le_div_iff₀ hm]
    calc ‖x - z₀‖ ^ 2 * m = m * ‖x - z₀‖ ^ 2 := mul_comm _ _
      _ ≤ ⟪x - z₀, M (x - z₀)⟫_ℝ := hM (x - z₀)
      _ ≤ r := mem_quadLevelSet_iff.mp hx
      _ ≤ max r 0 := le_max_left r 0
  simpa [Real.sqrt_sq (norm_nonneg (x - z₀))] using Real.sqrt_le_sqrt hsq

/-- In a proper real inner product space, any quadratic sublevel set of a coercive operator is
compact. -/
theorem isCompact_quadLevelSet [ProperSpace H] {M : H →L[ℝ] H} {m : ℝ} (hm : 0 < m)
    (hM : ∀ y : H, m * ‖y‖ ^ 2 ≤ ⟪y, M y⟫_ℝ) (z₀ : H) (r : ℝ) :
    IsCompact (quadLevelSet M z₀ r) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_quadLevelSet M z₀ r)
    (isBounded_quadLevelSet hm hM z₀ r)

end CanonicalConstraintSets

/-! ### Feasible inexact projections and reflections -/

section InexactProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The feasible inexact projection set `{p ∈ C | ∀ z ∈ C, ⟪u - p, z - p⟫_ℝ ≤ δ}` at
tolerance `δ`. -/
def inexactProjSet (C : Set H) (δ : ℝ) (u : H) : Set H :=
  {p ∈ C | ∀ z ∈ C, ⟪u - p, z - p⟫_ℝ ≤ δ}

/-- Definitional formula for `PaperLib.Optimization.inexactProjSet`. -/
lemma inexactProjSet_def (C : Set H) (δ : ℝ) (u : H) :
    inexactProjSet C δ u = {p ∈ C | ∀ z ∈ C, ⟪u - p, z - p⟫_ℝ ≤ δ} := by rfl

/-- Membership characterization for `PaperLib.Optimization.inexactProjSet`. -/
theorem mem_inexactProjSet_iff {C : Set H} {δ : ℝ} {u p : H} :
    p ∈ inexactProjSet C δ u ↔ p ∈ C ∧ ∀ z ∈ C, ⟪u - p, z - p⟫_ℝ ≤ δ := Iff.rfl

/-- Monotonicity of `PaperLib.Optimization.inexactProjSet` in the tolerance parameter `δ`. -/
@[gcongr]
theorem inexactProjSet_mono (C : Set H) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (u : H) :
    inexactProjSet C δ₁ u ⊆ inexactProjSet C δ₂ u := by
  intro p hp
  refine ⟨(mem_inexactProjSet_iff.mp hp).1, fun z hz ↦ ?_⟩
  exact ((mem_inexactProjSet_iff.mp hp).2 z hz).trans hδ

/-- The feasible inexact reflection set `{2 • p - u | p ∈ inexactProjSet C δ u}`. -/
def inexactReflectSet (C : Set H) (δ : ℝ) (u : H) : Set H :=
  (fun p ↦ (2 : ℝ) • p - u) '' inexactProjSet C δ u

/-- Definitional formula for `PaperLib.Optimization.inexactReflectSet`. -/
lemma inexactReflectSet_def (C : Set H) (δ : ℝ) (u : H) :
    inexactReflectSet C δ u = (fun p ↦ (2 : ℝ) • p - u) '' inexactProjSet C δ u := by rfl

/-- Membership characterization for `PaperLib.Optimization.inexactReflectSet`. -/
theorem mem_inexactReflectSet_iff {C : Set H} {δ : ℝ} {u z : H} :
    z ∈ inexactReflectSet C δ u ↔ ∃ p ∈ inexactProjSet C δ u, (2 : ℝ) • p - u = z := Iff.rfl

end InexactProjection

section InexactProjectionComplete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The exact projection `convexProj C u` belongs to `inexactProjSet C δ u` for every `0 ≤ δ`. -/
theorem convexProj_mem_inexactProjSet {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hC : Convex ℝ C) {δ : ℝ} (hδ : 0 ≤ δ) (u : H) :
    convexProj C u ∈ inexactProjSet C δ u := by
  refine ⟨convexProj_mem hCne hCcl hC u, fun z hz ↦ ?_⟩
  exact (inner_sub_convexProj_le_zero hCne hCcl hC u hz).trans hδ

/-- Whenever `C` is nonempty, closed, and convex and `0 ≤ δ`, `inexactProjSet C δ u` is
nonempty. -/
theorem inexactProjSet_nonempty {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hC : Convex ℝ C) {δ : ℝ} (hδ : 0 ≤ δ) (u : H) :
    (inexactProjSet C δ u).Nonempty :=
  ⟨convexProj C u, convexProj_mem_inexactProjSet hCne hCcl hC hδ u⟩

/-- At tolerance `δ = 0`, `inexactProjSet C 0 u` collapses to `{convexProj C u}`. -/
theorem inexactProjSet_zero_eq_singleton {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hC : Convex ℝ C) (u : H) :
    inexactProjSet C 0 u = {convexProj C u} := by
  ext p
  rw [mem_inexactProjSet_iff, Set.mem_singleton_iff]
  exact (eq_convexProj_iff_inner_le_zero hCne hCcl hC).symm

/-- Firm nonexpansiveness counterpart for feasible inexact projections:
`‖p - convexProj C wbar‖ ^ 2 ≤
  ‖u - wbar‖ ^ 2 - ‖(u - p) - (wbar - convexProj C wbar)‖ ^ 2 + 2 * δ`. -/
theorem norm_sub_sq_le_of_mem_inexactProjSet {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hC : Convex ℝ C) {δ : ℝ} {u wbar p : H} (hp : p ∈ inexactProjSet C δ u) :
    ‖p - convexProj C wbar‖ ^ 2 ≤
      ‖u - wbar‖ ^ 2 - ‖(u - p) - (wbar - convexProj C wbar)‖ ^ 2 + 2 * δ := by
  set pbar := convexProj C wbar
  have hpbar_mem : pbar ∈ C := convexProj_mem hCne hCcl hC wbar
  have hp_mem : p ∈ C := (mem_inexactProjSet_iff.mp hp).1
  have h1 : ⟪u - p, pbar - p⟫_ℝ ≤ δ :=
    (mem_inexactProjSet_iff.mp hp).2 pbar hpbar_mem
  have h2 : ⟪wbar - pbar, -(pbar - p)⟫_ℝ ≤ 0 := by
    rw [show -(pbar - p) = p - pbar by abel]
    exact inner_sub_convexProj_le_zero hCne hCcl hC wbar hp_mem
  rw [inner_neg_right] at h2
  have hsum : ⟪(u - p) - (wbar - pbar), pbar - p⟫_ℝ ≤ δ := by
    rw [inner_sub_left]
    linarith
  have hneg : ⟪(u - p) - (wbar - pbar), p - pbar⟫_ℝ =
      -⟪(u - p) - (wbar - pbar), pbar - p⟫_ℝ := by
    rw [show p - pbar = -(pbar - p) by abel, inner_neg_right]
  have hid : u - wbar = ((u - p) - (wbar - pbar)) + (p - pbar) := by abel
  have hexp : ‖u - wbar‖ ^ 2 =
      ‖(u - p) - (wbar - pbar)‖ ^ 2 +
        2 * ⟪(u - p) - (wbar - pbar), p - pbar⟫_ℝ + ‖p - pbar‖ ^ 2 := by
    rw [hid, norm_add_sq_real]
  linarith

/-- Sharp projection error bound for feasible inexact projections:
`‖p - convexProj C u‖ ≤ Real.sqrt δ`. -/
theorem norm_sub_convexProj_le_of_mem_inexactProjSet {C : Set H} (hCne : C.Nonempty)
    (hCcl : IsClosed C) (hC : Convex ℝ C) {δ : ℝ} {u p : H}
    (hp : p ∈ inexactProjSet C δ u) :
    ‖p - convexProj C u‖ ≤ Real.sqrt δ := by
  have hbound := norm_sub_sq_le_of_mem_inexactProjSet hCne hCcl hC (wbar := u) hp
  rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_sub] at hbound
  have hdiff_eq : (u - p) - (u - convexProj C u) = convexProj C u - p := by abel
  rw [hdiff_eq, norm_sub_rev (convexProj C u) p] at hbound
  have hsq : ‖p - convexProj C u‖ ^ 2 ≤ δ := by linarith
  calc ‖p - convexProj C u‖
      = Real.sqrt (‖p - convexProj C u‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt δ := Real.sqrt_le_sqrt hsq

/-- The exact reflection `convexReflect C u` belongs to `inexactReflectSet C δ u` for every
`0 ≤ δ`. -/
theorem convexReflect_mem_inexactReflectSet {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hC : Convex ℝ C) {δ : ℝ} (hδ : 0 ≤ δ) (u : H) :
    convexReflect C u ∈ inexactReflectSet C δ u :=
  ⟨convexProj C u, convexProj_mem_inexactProjSet hCne hCcl hC hδ u,
    (convexReflect_apply C u).symm⟩

/-- At tolerance `δ = 0`, `inexactReflectSet C 0 u` collapses to `{convexReflect C u}`. -/
theorem inexactReflectSet_zero_eq_singleton {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hC : Convex ℝ C) (u : H) :
    inexactReflectSet C 0 u = {convexReflect C u} := by
  rw [inexactReflectSet_def, inexactProjSet_zero_eq_singleton hCne hCcl hC u,
    Set.image_singleton, convexReflect_apply]

/-- Reflection nonexpansiveness counterpart for feasible inexact projections:
`‖((2 : ℝ) • p - u) - convexReflect C wbar‖ ^ 2 ≤ ‖u - wbar‖ ^ 2 + 4 * δ`. -/
theorem norm_sub_convexReflect_sq_le_of_mem_inexactProjSet {C : Set H} (hCne : C.Nonempty)
    (hCcl : IsClosed C) (hC : Convex ℝ C) {δ : ℝ} {u wbar p : H}
    (hp : p ∈ inexactProjSet C δ u) :
    ‖((2 : ℝ) • p - u) - convexReflect C wbar‖ ^ 2 ≤ ‖u - wbar‖ ^ 2 + 4 * δ := by
  have hfirm := norm_sub_sq_le_of_mem_inexactProjSet hCne hCcl hC (wbar := wbar) hp
  set pbar := convexProj C wbar
  set a := (u - p) - (wbar - pbar)
  set d := p - pbar
  have hid1 : ((2 : ℝ) • p - u) - convexReflect C wbar = d - a := by
    rw [convexReflect_apply]
    change ((2 : ℝ) • p - u) - ((2 : ℝ) • pbar - wbar) =
      (p - pbar) - ((u - p) - (wbar - pbar))
    rw [two_smul, two_smul]
    abel
  have hid2 : u - wbar = d + a := by
    change u - wbar = (p - pbar) + ((u - p) - (wbar - pbar))
    abel
  have hpar : ‖d - a‖ ^ 2 + ‖d + a‖ ^ 2 = 2 * (‖d‖ ^ 2 + ‖a‖ ^ 2) := by
    rw [norm_sub_sq_real, norm_add_sq_real]
    ring
  rw [hid1]
  rw [← hid2] at hpar
  linarith

end InexactProjectionComplete

/-! ### Exact-line-search Conditional Gradient (`CondG`) for convex projection -/

section CondGProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact `[0, 1]` line-search step size `min 1 (⟪u - w, z - w⟫_ℝ / ‖z - w‖ ^ 2)` for minimizing
`α ↦ ‖(w + α • (z - w)) - u‖ ^ 2 / 2` along `z - w`. -/
noncomputable def condGStepSize (u w z : H) : ℝ :=
  min 1 (⟪u - w, z - w⟫_ℝ / ‖z - w‖ ^ 2)

/-- Definitional formula for `PaperLib.Optimization.condGStepSize`. -/
lemma condGStepSize_def (u w z : H) :
    condGStepSize u w z = min 1 (⟪u - w, z - w⟫_ℝ / ‖z - w‖ ^ 2) := by rfl

/-- Whenever `0 ≤ ⟪u - w, z - w⟫_ℝ`, `condGStepSize u w z` lies in `[0, 1]`. -/
theorem condGStepSize_mem_Icc {u w z : H} (h : 0 ≤ ⟪u - w, z - w⟫_ℝ) :
    condGStepSize u w z ∈ Set.Icc (0 : ℝ) 1 := by
  rw [condGStepSize_def]
  exact ⟨le_min zero_le_one (div_nonneg h (sq_nonneg _)), min_le_left _ _⟩

private lemma condG_line_eval (u w z : H) (t : ℝ) :
    ‖(w + t • (z - w)) - u‖ ^ 2 / 2 =
      ‖w - u‖ ^ 2 / 2 - t * ⟪u - w, z - w⟫_ℝ + t ^ 2 * ‖z - w‖ ^ 2 / 2 := by
  have hrew : (w + t • (z - w)) - u = (w - u) + t • (z - w) := by abel
  have hinner : ⟪w - u, z - w⟫_ℝ = -⟪u - w, z - w⟫_ℝ := by
    rw [show w - u = -(u - w) by abel, inner_neg_left]
  rw [hrew, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right, hinner]
  ring

/-- Exact `[0, 1]` line-search minimality of `condGStepSize u w z` for
`α ↦ ‖(w + α • (z - w)) - u‖ ^ 2 / 2`. -/
theorem condGStepSize_isMinOn (u w z : H) :
    IsMinOn (fun α : ℝ ↦ ‖(w + α • (z - w)) - u‖ ^ 2 / 2) (Set.Icc (0 : ℝ) 1)
      (condGStepSize u w z) := by
  intro α hα
  change ‖(w + condGStepSize u w z • (z - w)) - u‖ ^ 2 / 2 ≤ ‖(w + α • (z - w)) - u‖ ^ 2 / 2
  set d := z - w
  set a := ‖d‖ ^ 2
  set b := ⟪u - w, d⟫_ℝ
  set αs := condGStepSize u w z
  rw [condG_line_eval u w z αs, condG_line_eval u w z α]
  change ‖w - u‖ ^ 2 / 2 - αs * b + αs ^ 2 * a / 2 ≤ ‖w - u‖ ^ 2 / 2 - α * b + α ^ 2 * a / 2
  rcases eq_or_ne d 0 with hd | hd
  · have ha0 : a = 0 := by simp [a, hd]
    have hb0 : b = 0 := by simp [b, hd]
    simp [ha0, hb0]
  · have ha_pos : 0 < a := sq_pos_of_pos (norm_pos_iff.mpr hd)
    by_cases hle : b / a ≤ 1
    · have hαs_eq : αs = b / a := by simp [αs, condGStepSize_def, hle, a, b, d]
      have hb_eq : b = a * αs := by rw [hαs_eq]; exact (mul_div_cancel₀ b ha_pos.ne').symm
      rw [hb_eq]
      nlinarith [sq_nonneg (α - αs)]
    · push Not at hle
      have hαs_eq : αs = 1 := by simp [αs, condGStepSize_def, hle.le, a, b, d]
      have hba : a < b := (one_lt_div ha_pos).mp hle
      have h1 : 0 ≤ (1 - α) * (b - a) := mul_nonneg (sub_nonneg.mpr hα.2) (sub_nonneg.mpr hba.le)
      have h2 : 0 ≤ (1 - α) ^ 2 * a := mul_nonneg (sq_nonneg _) ha_pos.le
      rw [hαs_eq]
      linarith

/-- Predicate characterizing an exact-line-search Conditional Gradient (`CondG`) sequence `(w, z)`
projecting `u` onto `C` starting from `w 0 = y`. -/
def IsCondGProjSeq (C : Set H) (u y : H) (w z : ℕ → H) : Prop :=
  w 0 = y ∧
    (∀ l : ℕ, z l ∈ C ∧ ∀ p ∈ C, ⟪w l - u, z l - w l⟫_ℝ ≤ ⟪w l - u, p - w l⟫_ℝ) ∧
    ∀ l : ℕ, w (l + 1) = w l + condGStepSize u (w l) (z l) • (z l - w l)

/-- Definitional formula for `PaperLib.Optimization.IsCondGProjSeq`. -/
lemma isCondGProjSeq_def (C : Set H) (u y : H) (w z : ℕ → H) :
    IsCondGProjSeq C u y w z =
      (w 0 = y ∧
        (∀ l : ℕ, z l ∈ C ∧ ∀ p ∈ C, ⟪w l - u, z l - w l⟫_ℝ ≤ ⟪w l - u, p - w l⟫_ℝ) ∧
        ∀ l : ℕ, w (l + 1) = w l + condGStepSize u (w l) (z l) • (z l - w l)) := by rfl

/-- Characterization of `PaperLib.Optimization.IsCondGProjSeq`. -/
theorem isCondGProjSeq_iff {C : Set H} {u y : H} {w z : ℕ → H} :
    IsCondGProjSeq C u y w z ↔
      w 0 = y ∧
        (∀ l : ℕ, z l ∈ C ∧ ∀ p ∈ C, ⟪w l - u, z l - w l⟫_ℝ ≤ ⟪w l - u, p - w l⟫_ℝ) ∧
        ∀ l : ℕ, w (l + 1) = w l + condGStepSize u (w l) (z l) • (z l - w l) := Iff.rfl

/-- Feasibility invariance of `CondG`: every iterate `w l` lies in `C` whenever `C` is convex and
`y ∈ C`. -/
theorem IsCondGProjSeq.mem {C : Set H} (hC : Convex ℝ C) {u y : H} (hy : y ∈ C)
    {w z : ℕ → H} (hseq : IsCondGProjSeq C u y w z) : ∀ l : ℕ, w l ∈ C
  | 0 => hseq.1 ▸ hy
  | l + 1 => by
    have hwl : w l ∈ C := IsCondGProjSeq.mem hC hy hseq l
    have hzl : z l ∈ C := (hseq.2.1 l).1
    have horacle : ⟪w l - u, z l - w l⟫_ℝ ≤ ⟪w l - u, w l - w l⟫_ℝ := (hseq.2.1 l).2 (w l) hwl
    rw [sub_self, inner_zero_right] at horacle
    have hnonneg : 0 ≤ ⟪u - w l, z l - w l⟫_ℝ := by
      rw [show u - w l = -(w l - u) by abel, inner_neg_left]
      linarith
    have hα : condGStepSize u (w l) (z l) ∈ Set.Icc (0 : ℝ) 1 := condGStepSize_mem_Icc hnonneg
    rw [hseq.2.2 l]
    have hcomb : w l + condGStepSize u (w l) (z l) • (z l - w l) =
        (1 - condGStepSize u (w l) (z l)) • w l + condGStepSize u (w l) (z l) • z l := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [hcomb]
    exact hC hwl hzl (sub_nonneg.mpr hα.2) hα.1 (sub_add_cancel _ _)

/-- Inexact projection validity upon Conditional Gradient stopping: if
`⟪u - w l, z l - w l⟫_ℝ ≤ δ`, then `w l ∈ inexactProjSet C δ u`. -/
theorem IsCondGProjSeq.mem_inexactProjSet_of_stop {C : Set H} (hC : Convex ℝ C) {u y : H}
    (hy : y ∈ C) {w z : ℕ → H} (hseq : IsCondGProjSeq C u y w z) {δ : ℝ} {l : ℕ}
    (hstop : ⟪u - w l, z l - w l⟫_ℝ ≤ δ) :
    w l ∈ inexactProjSet C δ u := by
  refine ⟨hseq.mem hC hy l, fun p hp ↦ ?_⟩
  have horacle : ⟪w l - u, z l - w l⟫_ℝ ≤ ⟪w l - u, p - w l⟫_ℝ := (hseq.2.1 l).2 p hp
  have hneg : ⟪u - w l, p - w l⟫_ℝ ≤ ⟪u - w l, z l - w l⟫_ℝ := by
    rw [show u - w l = -(w l - u) by abel, inner_neg_left, inner_neg_left]
    linarith
  exact hneg.trans hstop

/-- Existence of an exact-line-search Conditional Gradient sequence on any nonempty compact set `C`.
-/
theorem exists_isCondGProjSeq {C : Set H} (hCne : C.Nonempty) (hCcmp : IsCompact C) (u y : H) :
    ∃ w z : ℕ → H, IsCondGProjSeq C u y w z := by
  have horacle : ∀ x : H, ∃ q ∈ C, ∀ p ∈ C, ⟪x - u, q - x⟫_ℝ ≤ ⟪x - u, p - x⟫_ℝ := by
    intro x
    have hcont : ContinuousOn (fun p : H ↦ ⟪x - u, p - x⟫_ℝ) C :=
      (continuous_const.inner (continuous_id.sub continuous_const)).continuousOn
    exact hCcmp.exists_isMinOn hCne hcont
  let oracle : H → H := fun x ↦ (horacle x).choose
  have horacle_spec : ∀ x : H, oracle x ∈ C ∧
      ∀ p ∈ C, ⟪x - u, oracle x - x⟫_ℝ ≤ ⟪x - u, p - x⟫_ℝ :=
    fun x ↦ (horacle x).choose_spec
  let w : ℕ → H := Nat.rec y fun _ cur ↦ cur + condGStepSize u cur (oracle cur) • (oracle cur - cur)
  let z : ℕ → H := fun l ↦ oracle (w l)
  refine ⟨w, z, rfl, fun l ↦ horacle_spec (w l), fun l ↦ rfl⟩

/-- Finite termination of exact-line-search Conditional Gradient on a compact set `C`: whenever
`0 < δ` and `(w, z)` satisfies `IsCondGProjSeq C u y w z`, the stopping criterion
`⟪u - w l, z l - w l⟫_ℝ ≤ δ` holds at some step `l : ℕ`. -/
theorem exists_condG_stop {C : Set H} (hCcmp : IsCompact C) {u y : H} {δ : ℝ} (hδ : 0 < δ)
    {w z : ℕ → H} (hseq : IsCondGProjSeq C u y w z) :
    ∃ l : ℕ, ⟪u - w l, z l - w l⟫_ℝ ≤ δ := by
  by_contra hnot
  push Not at hnot
  have hstep_dec : ∀ l : ℕ, ‖w (l + 1) - u‖ ^ 2 / 2 ≤ ‖w l - u‖ ^ 2 / 2 := by
    intro l
    rw [hseq.2.2 l]
    exact (condGStepSize_isMinOn u (w l) (z l)
      (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)).trans_eq (by simp)
  have hnorm_le : ∀ l : ℕ, ‖w l - u‖ ≤ ‖y - u‖ := by
    intro l
    have hsq_le : ‖w l - u‖ ^ 2 / 2 ≤ ‖w 0 - u‖ ^ 2 / 2 := by
      induction l with
      | zero => exact le_rfl
      | succ k ih => exact (hstep_dec k).trans ih
    rw [hseq.1] at hsq_le
    nlinarith [norm_nonneg (w l - u), norm_nonneg (y - u)]
  obtain ⟨M, hM⟩ := hCcmp.isBounded.exists_norm_le
  set R : ℝ := max 1 (M + ‖u‖ + ‖y - u‖)
  have hR_pos : 0 < R := by positivity
  have ha_le : ∀ l : ℕ, ‖z l - w l‖ ^ 2 ≤ R ^ 2 := by
    intro l
    have hzM : ‖z l‖ ≤ M := hM (z l) (hseq.2.1 l).1
    have hwM : ‖w l‖ ≤ ‖u‖ + ‖y - u‖ := by
      calc ‖w l‖ = ‖(w l - u) + u‖ := by abel_nf
        _ ≤ ‖w l - u‖ + ‖u‖ := norm_add_le _ _
        _ ≤ ‖y - u‖ + ‖u‖ := add_le_add (hnorm_le l) le_rfl
        _ = ‖u‖ + ‖y - u‖ := add_comm _ _
    have hzw : ‖z l - w l‖ ≤ R := by
      calc ‖z l - w l‖ ≤ ‖z l‖ + ‖w l‖ := norm_sub_le _ _
        _ ≤ M + (‖u‖ + ‖y - u‖) := add_le_add hzM hwM
        _ ≤ R := by dsimp only [R]; linarith [le_max_right (1 : ℝ) (M + ‖u‖ + ‖y - u‖)]
    exact pow_le_pow_left₀ (norm_nonneg _) hzw 2
  set γ : ℝ := min (δ / 2) (δ ^ 2 / (2 * R ^ 2))
  have hγ_pos : 0 < γ := lt_min (by positivity) (by positivity)
  have hdrop : ∀ l : ℕ, ‖w (l + 1) - u‖ ^ 2 / 2 ≤ ‖w l - u‖ ^ 2 / 2 - γ := by
    intro l
    set b := ⟪u - w l, z l - w l⟫_ℝ
    set d := z l - w l
    set a := ‖d‖ ^ 2
    have hb_gt : δ < b := hnot l
    have hb_pos : 0 < b := hδ.trans hb_gt
    have hd_ne : d ≠ 0 := fun hd0 ↦ by
      have hb0 : b = 0 := by simp [b, d, hd0]
      linarith
    have ha_pos : 0 < a := sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
    rw [hseq.2.2 l, condG_line_eval u (w l) (z l)]
    by_cases hle : b ≤ a
    · have hdiv : b / a ≤ 1 := (div_le_one ha_pos).mpr hle
      have hα : condGStepSize u (w l) (z l) = b / a := by
        simp [condGStepSize_def, hdiv, a, b, d]
      rw [hα]
      have hid : (b / a) * b - (b / a) ^ 2 * a / 2 = b ^ 2 / (2 * a) := by
        field_simp [ha_pos.ne']
        ring
      have hγ_le : γ ≤ b ^ 2 / (2 * a) := by
        calc γ ≤ δ ^ 2 / (2 * R ^ 2) := min_le_right _ _
          _ ≤ b ^ 2 / (2 * R ^ 2) := by gcongr
          _ ≤ b ^ 2 / (2 * a) := by gcongr; exact ha_le l
      linarith
    · push Not at hle
      have hdiv : 1 < b / a := (one_lt_div ha_pos).mpr hle
      have hα : condGStepSize u (w l) (z l) = 1 := by
        simp [condGStepSize_def, hdiv.le, a, b, d]
      rw [hα]
      have hγ_le : γ ≤ b / 2 := (min_le_left _ _).trans (by linarith)
      linarith
  have hiter : ∀ l : ℕ, ‖w l - u‖ ^ 2 / 2 ≤ ‖y - u‖ ^ 2 / 2 - (l : ℝ) * γ := by
    intro l
    induction l with
    | zero => simp [hseq.1]
    | succ k ih =>
      have hle := (hdrop k).trans (sub_le_sub_right ih γ)
      push_cast
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((‖y - u‖ ^ 2 / 2) / γ)
  have hN1 : ‖y - u‖ ^ 2 / 2 < (N : ℝ) * γ := (div_lt_iff₀ hγ_pos).mp hN
  have hN2 := hiter N
  have hnonneg : 0 ≤ ‖w N - u‖ ^ 2 / 2 := by positivity
  linarith

/-- Combined Conditional Gradient finite-termination certificate for feasible inexact projections:
if `C` is compact and convex, `y ∈ C`, `0 < δ`, and `(w, z)` satisfies `IsCondGProjSeq C u y w z`,
then `w l ∈ inexactProjSet C δ u` for some `l : ℕ`. -/
theorem exists_condG_mem_inexactProjSet {C : Set H} (hCcmp : IsCompact C) (hC : Convex ℝ C)
    {u y : H} (hy : y ∈ C) {δ : ℝ} (hδ : 0 < δ) {w z : ℕ → H}
    (hseq : IsCondGProjSeq C u y w z) :
    ∃ l : ℕ, w l ∈ inexactProjSet C δ u :=
  let ⟨l, hl⟩ := exists_condG_stop hCcmp hδ hseq
  ⟨l, hseq.mem_inexactProjSet_of_stop hC hy hl⟩

end CondGProjection

section NonVacuity

private lemma inner_fin2 (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

example :
    let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    (closedHalfSpace a (1 / 2)).Nonempty ∧
      IsClosed (closedHalfSpace a (1 / 2)) ∧
      Convex ℝ (closedHalfSpace a (1 / 2)) ∧
      convexProj (closedHalfSpace a (1 / 2)) 0 = WithLp.toLp 2 ![1 / 2, 0] := by
  intro a
  have ha : a ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp [a] at h0
  have ha_norm : ‖a‖ ^ 2 = 1 := by
    rw [norm_sq_fin2]
    simp [a]
  have hproj : convexProj (closedHalfSpace a (1 / 2)) 0 = WithLp.toLp 2 ![1 / 2, 0] := by
    rw [convexProj_closedHalfSpace ha (1 / 2) 0, ha_norm]
    ext i
    fin_cases i <;> simp [a]
  exact ⟨nonempty_closedHalfSpace ha _, isClosed_closedHalfSpace a _,
    convex_closedHalfSpace a _, hproj⟩

example :
    let M := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    quadLevelSet M 0 1 = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      (quadLevelSet M 0 1).Nonempty ∧
      IsCompact (quadLevelSet M 0 1) ∧
      Convex ℝ (quadLevelSet M 0 1) := by
  intro M
  have heq : quadLevelSet M 0 1 = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    ext x
    rw [mem_quadLevelSet_iff, ContinuousLinearMap.id_apply, sub_zero,
      real_inner_self_eq_norm_sq, Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun h ↦ by nlinarith [norm_nonneg x], fun h ↦ by nlinarith [norm_nonneg x]⟩
  have hsym : M.toLinearMap.IsSymmetric := fun _ _ ↦ rfl
  have hpsd : ∀ y : EuclideanSpace ℝ (Fin 2), 0 ≤ ⟪y, M y⟫_ℝ := fun y ↦ by
    rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hcoer : ∀ y : EuclideanSpace ℝ (Fin 2), 1 * ‖y‖ ^ 2 ≤ ⟪y, M y⟫_ℝ := fun y ↦ by
    rw [one_mul, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  exact ⟨heq, nonempty_quadLevelSet M 0 zero_le_one,
    isCompact_quadLevelSet zero_lt_one hcoer 0 1, convex_quadLevelSet hsym hpsd 0 1⟩

example :
    let C := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, 0]
    p ∈ inexactProjSet C 1 u ∧ p ≠ convexProj C u := by
  intro C u p
  have hCne : C.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hCcl : IsClosed C := Metric.isClosed_closedBall
  have hC : Convex ℝ C := convex_closedBall 0 1
  have hproj : convexProj C u = WithLp.toLp 2 ![1, 0] := by
    symm
    rw [eq_convexProj_iff_inner_le_zero hCne hCcl hC]
    refine ⟨?_, fun y hy ↦ ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
        rw [norm_sq_fin2]; norm_num
      nlinarith [norm_nonneg (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))]
    · rw [Metric.mem_closedBall, dist_zero_right] at hy
      have hsq : y 0 ^ 2 + y 1 ^ 2 ≤ 1 := by rw [← norm_sq_fin2]; nlinarith [norm_nonneg y]
      have hy0 : y 0 ≤ 1 := by nlinarith [sq_nonneg (y 0 - 1), sq_nonneg (y 1)]
      rw [inner_fin2]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, u]
      linarith
  refine ⟨⟨?_, fun z hz ↦ ?_⟩, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖p‖ ^ 2 = (3 / 4 : ℝ) ^ 2 := by rw [norm_sq_fin2]; simp [p]
    nlinarith [norm_nonneg p]
  · rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hsq : z 0 ^ 2 + z 1 ^ 2 ≤ 1 := by rw [← norm_sq_fin2]; nlinarith [norm_nonneg z]
    have hz0 : z 0 ≤ 1 := by nlinarith [sq_nonneg (z 0 - 1), sq_nonneg (z 1)]
    rw [inner_fin2]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, u, p]
    linarith
  · rw [hproj]
    intro h
    have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) h
    simp [p] at h0
    norm_num at h0

example :
    let C := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    ∃ w z : ℕ → EuclideanSpace ℝ (Fin 2),
      IsCondGProjSeq C u y w z ∧ ∃ l : ℕ, w l ∈ inexactProjSet C (1 / 2) u := by
  intro C u y
  have hCne : C.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hCcmp : IsCompact C := isCompact_closedBall 0 1
  have hC : Convex ℝ C := convex_closedBall 0 1
  have hy : y ∈ C := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖y‖ ^ 2 = 1 := by rw [norm_sq_fin2]; simp [y]
    nlinarith [norm_nonneg y]
  obtain ⟨w, z, hseq⟩ := exists_isCondGProjSeq hCne hCcmp u y
  exact ⟨w, z, hseq, exists_condG_mem_inexactProjSet hCcmp hC hy (by norm_num) hseq⟩

end NonVacuity

end PaperLib.Optimization
