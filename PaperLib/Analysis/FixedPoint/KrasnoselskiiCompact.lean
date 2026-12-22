/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiSum

/-!
# Krasnosel'skii's Contraction-Plus-Compact Fixed-Point Theorem (NormedSpace API)

This module exposes the `NormedSpace` interface for Krasnosel'skii's contraction-plus-compact
fixed-point theorem, the admissible-shift locus `NormedSpace.admissibleShifts`, the parameterized
resolvent `NormedSpace.krasnoselskiiResolvent`, and the $\ell^1(\mathbb{N})$ simplex sharpness
counterexample, factoring all underlying implementations onto
`PaperLib.Analysis.FixedPoint.KrasnoselskiiSum`.

## Main declarations

* `NormedSpace.admissibleShifts`, `NormedSpace.admissibleShifts_def`,
  `NormedSpace.mem_admissibleShifts_iff`:
  the shift locus $\{y \in E : \forall x \in C,\, G_1(x) + y \in C\}$.
* `NormedSpace.isClosed_admissibleShifts`, `NormedSpace.closure_image_subset_admissibleShifts`:
  closedness of `admissibleShifts C G₁` and inclusion of `closure (G₂ '' C)` under sum invariance.
* `NormedSpace.existsUnique_fixedPt_add_of_lipschitzOnWith`: unique fixed point in `C` of
  `x ↦ G₁ x + y` for `K < 1` and `y ∈ admissibleShifts C G₁`.
* `NormedSpace.krasnoselskiiResolvent`, `NormedSpace.krasnoselskiiResolvent_def`,
  `NormedSpace.krasnoselskiiResolvent_mem`, `NormedSpace.krasnoselskiiResolvent_eq`,
  `NormedSpace.eq_krasnoselskiiResolvent_of_mem_eq`: the parameterized resolvent
  $R(y) = (I - G_1)^{-1}(y)$ on `C` and its defining fixed-point characterization.
* `NormedSpace.norm_krasnoselskiiResolvent_sub_le`,
  `NormedSpace.lipschitzOnWith_krasnoselskiiResolvent`,
  `NormedSpace.continuousOn_krasnoselskiiResolvent`: $(1 - K)^{-1}$-Lipschitz bound and continuity
  of `krasnoselskiiResolvent C G₁` on `admissibleShifts C G₁`.
* `NormedSpace.krasnoselskiiFixedPoint_closedConvex`,
  `NormedSpace.krasnoselskiiFixedPoint_of_norm_sub_le`,
  `NormedSpace.krasnoselskiiFixedPoint_of_bounded`: Krasnosel'skii's fixed-point theorem on nonempty
  closed convex sets in `LipschitzOnWith`, real-norm, and bounded-set completely-continuous forms.
* `NormedSpace.krasnoselskiiFixedPoint_closedBall`,
  `NormedSpace.krasnoselskiiFixedPoint_closedBall_of_norm_sub_le`: closed-ball specializations on
  `Metric.closedBall (0 : E) R` for `0 ≤ R`.
* `NormedSpace.exists_bounded_closedConvex_nonexpansive_no_fixedPt`:
  infinite-dimensional sharpness counterexample on the unit positive simplex in
  $\ell^1(\mathbb{N})$ showing that $K < 1$ cannot be relaxed to $1$-Lipschitz isometry even for
  $G_2 = 0$.

## References

* M. A. Krasnosel'skii, "Two remarks on the method of successive approximations",
  *Uspekhi Mat. Nauk* 10(1), 1955, 123–127.
* R. P. Agarwal, M. Meehan, and D. O'Regan, *Fixed Point Theory and Applications*, Cambridge
  University Press, 2001 (DOI: `10.1017/cbo9780511543005`).
* E. Zeidler, *Nonlinear Functional Analysis and its Applications*, Springer, 1990
  (DOI: `10.1007/978-1-4612-0981-2`).
* Ahmed Aberqi, Zoubida Echchaffani, Touria Karite, *Approximate Controllability of Fractional
  Differential Systems with Nonlocal Conditions of Order $q\in ]1,2[$*, arXiv:2411.10766 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open Metric Set

namespace NormedSpace

/-! ### Admissible shift locus and parameterized resolvent -/

section AdmissibleShiftsDefs

variable {E : Type*} [Add E]

/-- The locus of **admissible shifts** for a subset `C : Set E` and an operator `G₁ : E → E`:
those vectors `y : E` such that `x ↦ G₁ x + y` maps `C` into `C`. -/
@[expose] def admissibleShifts (C : Set E) (G₁ : E → E) : Set E :=
  FixedPoint.admissibleShifts C G₁

/-- Definitional unfolding of `NormedSpace.admissibleShifts`. -/
theorem admissibleShifts_def (C : Set E) (G₁ : E → E) :
    admissibleShifts C G₁ = {y : E | ∀ x ∈ C, G₁ x + y ∈ C} :=
  FixedPoint.admissibleShifts_def C G₁

/-- Membership characterization of `NormedSpace.admissibleShifts`. -/
@[grind =]
theorem mem_admissibleShifts_iff {C : Set E} {G₁ : E → E} {y : E} :
    y ∈ admissibleShifts C G₁ ↔ ∀ x ∈ C, G₁ x + y ∈ C :=
  FixedPoint.mem_admissibleShifts_iff

/-- The **Krasnosel'skii parameterized resolvent** $(I - G_1)^{-1}(y)$ on `C`: if there exists
`z ∈ C` solving `G₁ z + y = z`, chooses such a `z`, and defaults to `y` otherwise. When `C` is a
nonempty closed subset of a complete normed group, `G₁` is `K`-Lipschitz on `C` with `K < 1`, and
`y ∈ admissibleShifts C G₁`, the solution in `C` exists and is unique. -/
noncomputable def krasnoselskiiResolvent (C : Set E) (G₁ : E → E) (y : E) : E := by
  classical exact if h : ∃ z ∈ C, G₁ z + y = z then h.choose else y

/-- Definitional unfolding of `NormedSpace.krasnoselskiiResolvent`. -/
theorem krasnoselskiiResolvent_def (C : Set E) (G₁ : E → E) (y : E) :
    krasnoselskiiResolvent C G₁ y =
      by classical exact if h : ∃ z ∈ C, G₁ z + y = z then h.choose else y := by
  rfl

end AdmissibleShiftsDefs

section AdmissibleShiftsTopology

variable {E : Type*} [NormedAddCommGroup E]

/-- If `C` is closed in a normed additive group, then `admissibleShifts C G₁` is closed for any map
`G₁ : E → E` (even without continuity assumptions on `G₁`, since each slice `y ↦ G₁ x + y` is a
continuous translation). -/
theorem isClosed_admissibleShifts {C : Set E} (hC : IsClosed C) (G₁ : E → E) :
    IsClosed (admissibleShifts C G₁) :=
  FixedPoint.isClosed_admissibleShifts hC G₁

/-- If `C` is closed and `G₁ x + G₂ w ∈ C` for all `x, w ∈ C`, then the closure of `G₂ '' C` is
contained in `admissibleShifts C G₁`. -/
theorem closure_image_subset_admissibleShifts {C : Set E} {G₁ G₂ : E → E} (hC : IsClosed C)
    (hsum : ∀ x ∈ C, ∀ w ∈ C, G₁ x + G₂ w ∈ C) :
    closure (G₂ '' C) ⊆ admissibleShifts C G₁ :=
  FixedPoint.closure_image_subset_admissibleShifts hC hsum

/-- Uniqueness characterization of `krasnoselskiiResolvent`: if `G₁` is `K`-Lipschitz on `C` with
`K < 1`, then any `z ∈ C` solving `G₁ z + y = z` coincides with `krasnoselskiiResolvent C G₁ y`. -/
theorem eq_krasnoselskiiResolvent_of_mem_eq {C : Set E} {G₁ : E → E} {K : NNReal} (hK : K < 1)
    (hG₁ : LipschitzOnWith K G₁ C) {y z : E} (hz : z ∈ C) (heq : G₁ z + y = z) :
    z = krasnoselskiiResolvent C G₁ y := by
  have hex : ∃ w ∈ C, G₁ w + y = w := ⟨z, hz, heq⟩
  rw [krasnoselskiiResolvent_def, dite_eq_left hex]
  have hle := FixedPoint.dist_of_add_eq_self_le hK hG₁ hz hex.choose_spec.1
    heq hex.choose_spec.2
  rw [dist_self, mul_zero] at hle
  exact dist_le_zero.mp hle

end AdmissibleShiftsTopology

section ResolventComplete

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

/-- For a nonempty closed subset `C` of a complete normed additive group, a strict contraction
`G₁` on `C` with constant `K < 1`, and an admissible shift `y ∈ admissibleShifts C G₁`, there exists
a unique `z ∈ C` satisfying `G₁ z + y = z`. -/
theorem existsUnique_fixedPt_add_of_lipschitzOnWith {C : Set E} (hC : IsClosed C)
    (hne : C.Nonempty) {G₁ : E → E} {K : NNReal} (hK : K < 1) (hG₁ : LipschitzOnWith K G₁ C)
    {y : E} (hy : y ∈ admissibleShifts C G₁) :
    ∃! z, z ∈ C ∧ G₁ z + y = z :=
  FixedPoint.existsUnique_add_fixedPoint_on hC hne hK hG₁ (mem_admissibleShifts_iff.mp hy)

private lemma krasnoselskiiResolvent_eq_addFixedPointOn {C : Set E} (hC : IsClosed C)
    (hne : C.Nonempty) {G₁ : E → E} {K : NNReal} (hK : K < 1) (hG₁ : LipschitzOnWith K G₁ C)
    {y : E} (hy : y ∈ admissibleShifts C G₁) :
    krasnoselskiiResolvent C G₁ y =
      FixedPoint.addFixedPointOn hC hne hK hG₁ (mem_admissibleShifts_iff.mp hy) :=
  (eq_krasnoselskiiResolvent_of_mem_eq hK hG₁
    (FixedPoint.addFixedPointOn_mem hC hne hK hG₁ (mem_admissibleShifts_iff.mp hy))
    (FixedPoint.addFixedPointOn_eq hC hne hK hG₁ (mem_admissibleShifts_iff.mp hy))).symm

/-- Under the hypotheses of `existsUnique_fixedPt_add_of_lipschitzOnWith`, the parameterized
resolvent `krasnoselskiiResolvent C G₁ y` belongs to `C`. -/
theorem krasnoselskiiResolvent_mem {C : Set E} (hC : IsClosed C) (hne : C.Nonempty)
    {G₁ : E → E} {K : NNReal} (hK : K < 1) (hG₁ : LipschitzOnWith K G₁ C)
    {y : E} (hy : y ∈ admissibleShifts C G₁) :
    krasnoselskiiResolvent C G₁ y ∈ C := by
  rw [krasnoselskiiResolvent_eq_addFixedPointOn hC hne hK hG₁ hy]
  exact FixedPoint.addFixedPointOn_mem hC hne hK hG₁ (mem_admissibleShifts_iff.mp hy)

/-- Under the hypotheses of `existsUnique_fixedPt_add_of_lipschitzOnWith`, the parameterized
resolvent `krasnoselskiiResolvent C G₁ y` solves `G₁ (krasnoselskiiResolvent C G₁ y) + y =
krasnoselskiiResolvent C G₁ y`. -/
theorem krasnoselskiiResolvent_eq {C : Set E} (hC : IsClosed C) (hne : C.Nonempty)
    {G₁ : E → E} {K : NNReal} (hK : K < 1) (hG₁ : LipschitzOnWith K G₁ C)
    {y : E} (hy : y ∈ admissibleShifts C G₁) :
    G₁ (krasnoselskiiResolvent C G₁ y) + y = krasnoselskiiResolvent C G₁ y := by
  rw [krasnoselskiiResolvent_eq_addFixedPointOn hC hne hK hG₁ hy]
  exact FixedPoint.addFixedPointOn_eq hC hne hK hG₁ (mem_admissibleShifts_iff.mp hy)

/-! ### Lipschitz continuity of the parameterized resolvent -/

/-- **Lipschitz estimate for the Krasnosel'skii resolvent**: for a nonempty closed subset `C` of a
complete normed additive group and `G₁` `K`-Lipschitz on `C` with `K < 1`, any two admissible
shifts `y₁, y₂ ∈ admissibleShifts C G₁` satisfy
`‖krasnoselskiiResolvent C G₁ y₁ - krasnoselskiiResolvent C G₁ y₂‖ ≤ (1 - K)⁻¹ * ‖y₁ - y₂‖`. -/
theorem norm_krasnoselskiiResolvent_sub_le {C : Set E} (hC : IsClosed C) (hne : C.Nonempty)
    {G₁ : E → E} {K : NNReal} (hK : K < 1) (hG₁ : LipschitzOnWith K G₁ C)
    {y₁ y₂ : E} (hy₁ : y₁ ∈ admissibleShifts C G₁) (hy₂ : y₂ ∈ admissibleShifts C G₁) :
    ‖krasnoselskiiResolvent C G₁ y₁ - krasnoselskiiResolvent C G₁ y₂‖ ≤
      (1 - (K : ℝ))⁻¹ * ‖y₁ - y₂‖ := by
  rw [krasnoselskiiResolvent_eq_addFixedPointOn hC hne hK hG₁ hy₁,
    krasnoselskiiResolvent_eq_addFixedPointOn hC hne hK hG₁ hy₂]
  exact FixedPoint.norm_sub_addFixedPointOn_le hC hne hK hG₁
    (mem_admissibleShifts_iff.mp hy₁) (mem_admissibleShifts_iff.mp hy₂)

/-- `LipschitzOnWith` form of the Krasnosel'skii resolvent estimate on `admissibleShifts C G₁`. -/
theorem lipschitzOnWith_krasnoselskiiResolvent {C : Set E} (hC : IsClosed C) (hne : C.Nonempty)
    {G₁ : E → E} {K : NNReal} (hK : K < 1) (hG₁ : LipschitzOnWith K G₁ C) :
    LipschitzOnWith (1 - K)⁻¹ (krasnoselskiiResolvent C G₁) (admissibleShifts C G₁) := by
  refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
  rw [NNReal.coe_inv, NNReal.coe_sub hK.le, NNReal.coe_one, dist_eq_norm, dist_eq_norm]
  exact norm_krasnoselskiiResolvent_sub_le hC hne hK hG₁ hy₁ hy₂

/-- Continuity of `krasnoselskiiResolvent C G₁` on `admissibleShifts C G₁` when `C` is nonempty and
closed and `G₁` is `K`-Lipschitz on `C` with `K < 1`. -/
theorem continuousOn_krasnoselskiiResolvent {C : Set E} (hC : IsClosed C) (hne : C.Nonempty)
    {G₁ : E → E} {K : NNReal} (hK : K < 1) (hG₁ : LipschitzOnWith K G₁ C) :
    ContinuousOn (krasnoselskiiResolvent C G₁) (admissibleShifts C G₁) :=
  (lipschitzOnWith_krasnoselskiiResolvent hC hne hK hG₁).continuousOn

end ResolventComplete

/-! ### Krasnosel'skii's fixed-point theorem and corollaries -/

section KrasnoselskiiFixedPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Krasnosel'skii's fixed-point theorem**: let `C` be a nonempty closed convex subset of a real
Banach space `E`, let `G₁ : E → E` be `K`-Lipschitz on `C` with `K < 1`, and let `G₂ : E → E` be
continuous on `C` such that `closure (G₂ '' C)` is compact and `G₁ x + G₂ y ∈ C` for all
`x, y ∈ C`. Then there exists `z ∈ C` such that `G₁ z + G₂ z = z`. -/
theorem krasnoselskiiFixedPoint_closedConvex {C : Set E} (hC : IsClosed C) (hconv : Convex ℝ C)
    (hne : C.Nonempty) {G₁ G₂ : E → E} {K : NNReal} (hK : K < 1) (hG₁ : LipschitzOnWith K G₁ C)
    (hG₂_cont : ContinuousOn G₂ C) (hG₂_comp : IsCompact (closure (G₂ '' C)))
    (hsum : ∀ x ∈ C, ∀ y ∈ C, G₁ x + G₂ y ∈ C) :
    ∃ z ∈ C, G₁ z + G₂ z = z :=
  FixedPoint.krasnoselskiiFixedPoint_closedConvex hC hconv hne hK hG₁ hG₂_cont hG₂_comp hsum

/-- Real-constant formulation of **Krasnosel'skii's fixed-point theorem**: if `0 ≤ k < 1` and
`‖G₁ x - G₁ y‖ ≤ k * ‖x - y‖` for all `x, y ∈ C`, together with continuity and relative compactness
of `G₂` on `C` and sum invariance `G₁ x + G₂ y ∈ C`, then `G₁ + G₂` has a fixed point in `C`. -/
theorem krasnoselskiiFixedPoint_of_norm_sub_le {C : Set E} (hC : IsClosed C) (hconv : Convex ℝ C)
    (hne : C.Nonempty) {G₁ G₂ : E → E} {k : ℝ} (_hk₀ : 0 ≤ k) (hk₁ : k < 1)
    (hG₁ : ∀ x ∈ C, ∀ y ∈ C, ‖G₁ x - G₁ y‖ ≤ k * ‖x - y‖)
    (hG₂_cont : ContinuousOn G₂ C) (hG₂_comp : IsCompact (closure (G₂ '' C)))
    (hsum : ∀ x ∈ C, ∀ y ∈ C, G₁ x + G₂ y ∈ C) :
    ∃ z ∈ C, G₁ z + G₂ z = z :=
  FixedPoint.krasnoselskiiFixedPoint_of_norm_sub_le hC hconv hne hk₁ hG₁ hG₂_cont hG₂_comp hsum

/-- Bounded-domain completely-continuous formulation of **Krasnosel'skii's fixed-point theorem**:
on a nonempty bounded closed convex set `C`, if `G₁` is a strict contraction on `C`, `G₂` is
continuous on `C` and sends every bounded subset of `C` to a set with compact closure, and
`G₁ x + G₂ y ∈ C` for all `x, y ∈ C`, then `G₁ + G₂` has a fixed point in `C`. -/
theorem krasnoselskiiFixedPoint_of_bounded {C : Set E} (hC : IsClosed C) (hconv : Convex ℝ C)
    (hne : C.Nonempty) (hbdd : Bornology.IsBounded C) {G₁ G₂ : E → E} {K : NNReal} (hK : K < 1)
    (hG₁ : LipschitzOnWith K G₁ C) (hG₂_cont : ContinuousOn G₂ C)
    (hG₂_comp : ∀ S ⊆ C, Bornology.IsBounded S → IsCompact (closure (G₂ '' S)))
    (hsum : ∀ x ∈ C, ∀ y ∈ C, G₁ x + G₂ y ∈ C) :
    ∃ z ∈ C, G₁ z + G₂ z = z :=
  FixedPoint.krasnoselskiiFixedPoint_closedConvex hC hconv hne hK hG₁ hG₂_cont
    (hG₂_comp C Subset.rfl hbdd) hsum

/-- **Krasnosel'skii's fixed-point theorem on a closed ball**: for `0 ≤ R`, if `G₁` is
`K`-Lipschitz on `Metric.closedBall (0 : E) R` with `K < 1`, `G₂` is continuous on the ball with
compactly-closed image, and `‖G₁ x + G₂ y‖ ≤ R` whenever `x, y ∈ Metric.closedBall (0 : E) R`,
then `G₁ + G₂` has a fixed point in `Metric.closedBall (0 : E) R`. -/
theorem krasnoselskiiFixedPoint_closedBall {R : ℝ} (hR : 0 ≤ R) {G₁ G₂ : E → E} {K : NNReal}
    (hK : K < 1) (hG₁ : LipschitzOnWith K G₁ (closedBall 0 R))
    (hG₂_cont : ContinuousOn G₂ (closedBall 0 R))
    (hG₂_comp : IsCompact (closure (G₂ '' closedBall 0 R)))
    (hsum : ∀ x ∈ closedBall (0 : E) R, ∀ y ∈ closedBall (0 : E) R, ‖G₁ x + G₂ y‖ ≤ R) :
    ∃ z ∈ closedBall (0 : E) R, G₁ z + G₂ z = z :=
  FixedPoint.krasnoselskiiFixedPoint_closedBall hR hK hG₁ hG₂_cont hG₂_comp
    fun x hx y hy ↦ mem_closedBall_zero_iff.mpr (hsum x hx y hy)

/-- Real-constant closed-ball corollary of **Krasnosel'skii's fixed-point theorem**: for `0 ≤ R`
and `0 ≤ k < 1`, if `‖G₁ x - G₁ y‖ ≤ k * ‖x - y‖` and `‖G₁ x + G₂ y‖ ≤ R` for all
`x, y ∈ Metric.closedBall (0 : E) R`, and `G₂` is continuous on the ball with compactly-closed
image, then `G₁ + G₂` has a fixed point in `Metric.closedBall (0 : E) R`. -/
theorem krasnoselskiiFixedPoint_closedBall_of_norm_sub_le {R : ℝ} (hR : 0 ≤ R) {G₁ G₂ : E → E}
    {k : ℝ} (_hk₀ : 0 ≤ k) (hk₁ : k < 1)
    (hG₁ : ∀ x ∈ closedBall (0 : E) R, ∀ y ∈ closedBall (0 : E) R, ‖G₁ x - G₁ y‖ ≤ k * ‖x - y‖)
    (hG₂_cont : ContinuousOn G₂ (closedBall 0 R))
    (hG₂_comp : IsCompact (closure (G₂ '' closedBall 0 R)))
    (hsum : ∀ x ∈ closedBall (0 : E) R, ∀ y ∈ closedBall (0 : E) R, ‖G₁ x + G₂ y‖ ≤ R) :
    ∃ z ∈ closedBall (0 : E) R, G₁ z + G₂ z = z :=
  FixedPoint.krasnoselskiiFixedPoint_closedBall_of_norm_sub_le hR hk₁ hG₁ hG₂_cont hG₂_comp
    fun x hx y hy ↦ mem_closedBall_zero_iff.mpr (hsum x hx y hy)

end KrasnoselskiiFixedPoint

/-! ### Positive witness and infinite-dimensional sharpness at `K = 1` -/

section Sharpness

private theorem exists_fixedPt_krasnoselskii_witness_Icc :
    ∃ (G₁ G₂ : ℝ → ℝ) (K : NNReal),
      K < 1 ∧
      LipschitzOnWith K G₁ (Icc (0 : ℝ) 1) ∧
      ContinuousOn G₂ (Icc (0 : ℝ) 1) ∧
      IsCompact (closure (G₂ '' Icc (0 : ℝ) 1)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, G₁ x + G₂ y ∈ Icc (0 : ℝ) 1) ∧
      ∃ z ∈ Icc (0 : ℝ) 1, G₁ z + G₂ z = z := by
  let G₁ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x
  let G₂ : ℝ → ℝ := fun y ↦ (1 / 4 : ℝ) * y ^ 2 + 1 / 4
  let K : NNReal := 1 / 2
  have hK : K < 1 := by norm_num [K]
  have hG₁_lip : LipschitzOnWith K G₁ (Icc (0 : ℝ) 1) :=
    LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by
      simp only [G₁, K, dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, ← mul_sub,
        norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), le_rfl]
  have hG₂_cont_all : Continuous G₂ := by fun_prop
  have hG₂_cont : ContinuousOn G₂ (Icc (0 : ℝ) 1) := hG₂_cont_all.continuousOn
  have hG₂_img_comp : IsCompact (G₂ '' Icc (0 : ℝ) 1) := isCompact_Icc.image hG₂_cont_all
  have hG₂_comp : IsCompact (closure (G₂ '' Icc (0 : ℝ) 1)) := by
    rwa [hG₂_img_comp.isClosed.closure_eq]
  have hsum : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, G₁ x + G₂ y ∈ Icc (0 : ℝ) 1 := by
    rintro x ⟨hx₀, hx₁⟩ y ⟨hy₀, hy₁⟩
    refine ⟨by positivity, ?_⟩
    dsimp only [G₁, G₂]
    nlinarith
  exact ⟨G₁, G₂, K, hK, hG₁_lip, hG₂_cont, hG₂_comp, hsum,
    krasnoselskiiFixedPoint_closedConvex isClosed_Icc (convex_Icc 0 1)
      (nonempty_Icc.mpr zero_le_one) hK hG₁_lip hG₂_cont hG₂_comp hsum⟩

/-- **Sharpness of `K < 1` in Krasnosel'skii's fixed-point theorem**: on the real Banach space
`lp (fun _ : ℕ ↦ ℝ) 1`, the unit positive simplex
`C = {x | (∀ n, 0 ≤ x n) ∧ ∑' n, x n = 1}` is nonempty, closed, convex, and bounded; the right
shift `G₁` is a global isometry (hence `1`-Lipschitz on `C`) mapping `C` into `C`; and `G₂ = 0` is
continuous with compactly-closed image such that `G₁ x + G₂ y ∈ C` for all `x, y ∈ C`, yet
`G₁ + G₂` has no fixed point in `C`. -/
theorem exists_bounded_closedConvex_nonexpansive_no_fixedPt :
    ∃ (C : Set (lp (fun _ : ℕ ↦ ℝ) 1))
      (G₁ G₂ : lp (fun _ : ℕ ↦ ℝ) 1 → lp (fun _ : ℕ ↦ ℝ) 1),
      IsClosed C ∧
      Convex ℝ C ∧
      C.Nonempty ∧
      Bornology.IsBounded C ∧
      Isometry G₁ ∧
      LipschitzOnWith 1 G₁ C ∧
      ContinuousOn G₂ C ∧
      IsCompact (closure (G₂ '' C)) ∧
      (∀ x ∈ C, ∀ y ∈ C, G₁ x + G₂ y ∈ C) ∧
      ¬ ∃ z ∈ C, G₁ z + G₂ z = z :=
  FixedPoint.exists_bounded_closedConvex_nonexpansive_no_fixedPt

end Sharpness

end NormedSpace
