/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Topology.Algebra.Module.Complement

/-!
# Strictly Singular and Inessential Operators

This module develops the theory of strictly singular and inessential continuous linear operators
between normed and Banach spaces, Mazur's basic-sequence extraction theorem on closed
finite-codimension subspaces, Pietsch--Mertins kernel/cokernel duality for `id - S ∘ T` and
`id - T ∘ S`, and Fredholm perturbation stability under inessential operators:

1. **Strictly singular operators** (`ContinuousLinearMap.IsStrictlySingular`): bounded operators
   that are not bounded below on any closed infinite-dimensional subspace, with equivalent
   unit-vector and closed-embedding characterizations, Mazur basic-sequence norm-smallness
   (`ContinuousLinearMap.exists_closed_inf_norm_le_of_small_on_cofg`), closed two-sided operator
   ideal properties, inclusion of compact operators, $2 \times 2$ block matrix characterization,
   and non-vacuity witnesses on $\ell^2(\mathbb{N}, \mathbb{K})$.
2. **Inessential operators, Pietsch--Mertins lemma, and Fredholm perturbation stability**
   (`ContinuousLinearMap.IsInessential`): operators $T \colon X \to Y$ such that $I_X - S T$ is
   Fredholm for every $S \colon Y \to X$, together with explicit continuous linear equivalences
   $\ker(I_X - S T) \simeq \ker(I_Y - T S)$ (`kerOneSubCompEquiv`) and
   $X / \mathrm{ran}(I_X - S T) \simeq Y / \mathrm{ran}(I_Y - T S)$ (`cokerOneSubCompEquiv`),
   equality of Fredholm indices, symmetric and index-zero characterizations, closed two-sided
   operator ideal closure (`0`, `smul`, `neg`, `add`, `sub`, `comp_clm`, `clm_comp`,
   `isClosed_setOf_isInessential`), perturbation stability of Fredholmness and index
   (`IsFredholm.add_of_isInessential`, `index_add_of_isInessential`), $2 \times 2$ block matrix
   characterization (`isInessential_prod_iff`), and non-vacuity witnesses on
   $\ell^2(\mathbb{N}, \mathbb{K})$.

The Lebow--Schechter nuclear perturbation theorem, the inclusion of strictly singular operators in
inessential operators, and the Banach-space incomparability hierarchy are established in
`PaperLib.Analysis.Fredholm.Incomparability`.

## Main declarations

* `ContinuousLinearMap.IsStrictlySingular`, `ContinuousLinearMap.isStrictlySingular_iff`,
  `ContinuousLinearMap.isStrictlySingular_iff_forall_unit`,
  `ContinuousLinearMap.isStrictlySingular_iff_not_isClosedEmbedding`,
  `ContinuousLinearMap.exists_closed_inf_norm_le_of_small_on_cofg`,
  `ContinuousLinearMap.isClosed_setOf_isStrictlySingular`,
  `IsCompactOperator.isStrictlySingular`,
  `ContinuousLinearMap.isStrictlySingular_prod_iff`
* `ContinuousLinearMap.IsInessential`, `ContinuousLinearMap.isInessential_iff`,
  `ContinuousLinearMap.kerOneSubCompEquiv`, `ContinuousLinearMap.cokerOneSubCompEquiv`,
  `ContinuousLinearMap.index_id_sub_comp_eq`,
  `ContinuousLinearMap.isFredholm_id_sub_comp_iff`,
  `ContinuousLinearMap.isInessential_iff_forall_comp_left`,
  `ContinuousLinearMap.isInessential_iff_forall_index_zero`,
  `ContinuousLinearMap.IsFredholm.add_of_isInessential`,
  `ContinuousLinearMap.index_add_of_isInessential`,
  `ContinuousLinearMap.IsInessential.add`,
  `ContinuousLinearMap.isClosed_setOf_isInessential`,
  `ContinuousLinearMap.isInessential_prod_iff`

## References

* Jan Lang, Ales Nekvinda, *Embeddings between Lorenz sequence spaces are strictly singular*,
  arXiv:2104.00471 (2021) (source licensed under CC BY 4.0).
-/

open Filter Set Topology
open scoped ENNReal NNReal lp

namespace ContinuousLinearMap

@[expose] public section

/-! ### 1. Strictly Singular Operators -/

section StrictlySingularDefs

variable {𝕜 X Y Z : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- A continuous linear operator `T : X →L[𝕜] Y` is **strictly singular** if it is not bounded
below on any closed infinite-dimensional subspace of `X`. -/
def IsStrictlySingular (T : X →L[𝕜] Y) : Prop :=
  ∀ M : Submodule 𝕜 X, IsClosed (M : Set X) → ¬ Module.Finite 𝕜 M →
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ x : M, c * ‖x‖ ≤ ‖T x‖

/-- Definitional unfolding of `ContinuousLinearMap.IsStrictlySingular`. -/
theorem isStrictlySingular_def (T : X →L[𝕜] Y) :
    T.IsStrictlySingular ↔
      ∀ M : Submodule 𝕜 X, IsClosed (M : Set X) → ¬ Module.Finite 𝕜 M →
        ¬ ∃ c : ℝ, 0 < c ∧ ∀ x : M, c * ‖x‖ ≤ ‖T x‖ :=
  Iff.rfl

/-- Characterization of `ContinuousLinearMap.IsStrictlySingular`. -/
@[simp, grind =]
theorem isStrictlySingular_iff (T : X →L[𝕜] Y) :
    T.IsStrictlySingular ↔
      ∀ M : Submodule 𝕜 X, IsClosed (M : Set X) → ¬ Module.Finite 𝕜 M →
        ¬ ∃ c : ℝ, 0 < c ∧ ∀ x : M, c * ‖x‖ ≤ ‖T x‖ :=
  Iff.rfl

private lemma exists_pos_mul_norm_le_of_not_unit {M : Submodule 𝕜 X} {T : X →L[𝕜] Y}
    (h : ¬ ∀ ε : ℝ, 0 < ε → ∃ w ∈ M, ‖w‖ = 1 ∧ ‖T w‖ ≤ ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : M, c * ‖x‖ ≤ ‖T x‖ := by
  push Not at h; obtain ⟨ε, hε, hmin⟩ := h
  refine ⟨ε, hε, fun x ↦ ?_⟩
  by_cases hx0 : x = 0
  · simp [hx0]
  have hx_pos : 0 < ‖(x : X)‖ := norm_pos_iff.mpr fun hx ↦ hx0 (Subtype.ext hx)
  let w : X := ((‖(x : X)‖⁻¹ : ℝ) : 𝕜) • (x : X)
  have hw_norm : ‖w‖ = 1 := by simp [w, norm_smul, inv_mul_cancel₀ hx_pos.ne']
  have hTw : ε < ‖(x : X)‖⁻¹ * ‖T (x : X)‖ := by
    simpa [w, map_smul, norm_smul] using hmin w (M.smul_mem _ x.property) hw_norm
  calc ε * ‖x‖ ≤ (‖(x : X)‖⁻¹ * ‖T (x : X)‖) * ‖(x : X)‖ :=
        mul_le_mul_of_nonneg_right hTw.le hx_pos.le
    _ = ‖T x‖ := by field_simp [hx_pos.ne']

/-- Unit-vector characterization of `IsStrictlySingular`: `T` is strictly singular iff for every
`ε > 0` and every closed infinite-dimensional subspace `M ≤ X`, there exists a unit vector
`w ∈ M` with `‖T w‖ ≤ ε`. -/
theorem isStrictlySingular_iff_forall_unit (T : X →L[𝕜] Y) :
    T.IsStrictlySingular ↔
      ∀ M : Submodule 𝕜 X, IsClosed (M : Set X) → ¬ Module.Finite 𝕜 M →
        ∀ ε : ℝ, 0 < ε → ∃ w ∈ M, ‖w‖ = 1 ∧ ‖T w‖ ≤ ε := by
  refine ⟨fun hT M hM_closed hM_inf ↦ ?_, fun h M hM_closed hM_inf ⟨c, hc, hbd⟩ ↦ ?_⟩
  · by_contra hno; exact hT M hM_closed hM_inf (exists_pos_mul_norm_le_of_not_unit hno)
  · obtain ⟨w, hwM, hw_norm, hTw⟩ := h M hM_closed hM_inf (c / 2) (half_pos hc)
    have h1 : c * ‖w‖ ≤ ‖T w‖ := hbd ⟨w, hwM⟩
    rw [hw_norm, mul_one] at h1; linarith

/-- Equivalence between `IsStrictlySingular` on arbitrary subspaces (without closedness) and
`IsStrictlySingular`: if `T` is bounded below on `M`, then it is bounded below on `closure M`. -/
theorem isStrictlySingular_iff_forall_submodule (T : X →L[𝕜] Y) :
    T.IsStrictlySingular ↔
      ∀ M : Submodule 𝕜 X, ¬ Module.Finite 𝕜 M →
        ¬ ∃ c : ℝ, 0 < c ∧ ∀ x : M, c * ‖x‖ ≤ ‖T x‖ := by
  refine ⟨fun hT M hM_inf ⟨c, hc, hbd⟩ ↦ ?_, fun h M _ hM_inf ↦ h M hM_inf⟩
  have hMbar_inf : ¬ Module.Finite 𝕜 M.topologicalClosure := fun hfin ↦
    hM_inf (Module.Finite.of_injective (Submodule.inclusion M.le_topologicalClosure)
      (Submodule.inclusion_injective _))
  refine hT M.topologicalClosure M.isClosed_topologicalClosure hMbar_inf ⟨c, hc, fun x ↦ ?_⟩
  exact closure_minimal (s := (M : Set X)) (fun y hy ↦ hbd ⟨y, hy⟩)
    (isClosed_le (continuous_const.mul continuous_norm)
      (continuous_norm.comp T.continuous)) x.property

/-- Closed-embedding characterization of `IsStrictlySingular` on Banach spaces: `T : X →L[𝕜] Y`
is strictly singular iff its restriction `T.comp M.subtypeL` is not a closed topological embedding
on any closed infinite-dimensional subspace `M ≤ X`. -/
theorem isStrictlySingular_iff_not_isClosedEmbedding [CompleteSpace X] (T : X →L[𝕜] Y) :
    T.IsStrictlySingular ↔
      ∀ M : Submodule 𝕜 X, IsClosed (M : Set X) → ¬ Module.Finite 𝕜 M →
        ¬ Topology.IsClosedEmbedding (T.comp M.subtypeL) := by
  refine ⟨fun hT M hM_closed hM_inf hemb ↦ ?_, fun h M hM_closed hM_inf ⟨c, hc, hbd⟩ ↦ ?_⟩
  · have hnhds : Metric.ball (0 : M) 1 ∈ Filter.comap (T.comp M.subtypeL) (𝓝 (0 : Y)) := by
      rw [← map_zero (T.comp M.subtypeL), ← hemb.isEmbedding.nhds_eq_comap]
      exact Metric.ball_mem_nhds 0 zero_lt_one
    obtain ⟨U, hU, hsub⟩ := Filter.mem_comap.mp hnhds
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨w, hwM, hw_norm, hTw⟩ :=
      (isStrictlySingular_iff_forall_unit T).mp hT M hM_closed hM_inf (δ / 2) (half_pos hδ)
    have hw_ball : (⟨w, hwM⟩ : M) ∈ Metric.ball (0 : M) 1 :=
      hsub (hball (by rw [Metric.mem_ball, dist_zero_right]; change ‖T w‖ < δ; linarith))
    rw [Metric.mem_ball, dist_zero_right] at hw_ball; change ‖w‖ < 1 at hw_ball; linarith
  · have : CompleteSpace M := hM_closed.completeSpace_coe
    have hanti : AntilipschitzWith (Real.toNNReal c⁻¹) (T.comp M.subtypeL) :=
      AntilipschitzWith.of_le_mul_dist fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub, Real.coe_toNNReal _ (inv_nonneg.mpr hc.le)]
        calc ‖x - y‖ = c⁻¹ * (c * ‖x - y‖) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
          _ ≤ c⁻¹ * ‖(T.comp M.subtypeL) (x - y)‖ :=
            mul_le_mul_of_nonneg_left (hbd (x - y)) (inv_nonneg.mpr hc.le)
    exact h M hM_closed hM_inf (hanti.isClosedEmbedding (T.comp M.subtypeL).uniformContinuous)

/-- The zero operator is strictly singular. -/
theorem isStrictlySingular_zero : (0 : X →L[𝕜] Y).IsStrictlySingular := by
  intro M _ hM_inf ⟨c, hc, hbd⟩
  obtain ⟨x, hxM, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := M) fun hb ↦
    hM_inf (by rw [hb]; infer_instance)
  have h1 := hbd ⟨x, hxM⟩; simp only [zero_apply, norm_zero] at h1
  linarith [mul_pos hc (norm_pos_iff.mpr fun h : (⟨x, hxM⟩ : M) = 0 ↦ hx0 (congrArg Subtype.val h))]

/-- Scalar multiples of strictly singular operators are strictly singular. -/
theorem IsStrictlySingular.smul {T : X →L[𝕜] Y} (hT : T.IsStrictlySingular) (a : 𝕜) :
    (a • T).IsStrictlySingular := by
  by_cases ha : a = 0
  · simpa [ha] using isStrictlySingular_zero (X := X) (Y := Y)
  intro M hM_closed hM_inf ⟨c, hc, hbd⟩
  refine hT M hM_closed hM_inf ⟨c / ‖a‖, div_pos hc (norm_pos_iff.mpr ha), fun x ↦ ?_⟩
  have h1 := hbd x; simp only [smul_apply, norm_smul] at h1
  exact (div_mul_eq_mul_div c ‖a‖ ‖x‖).le.trans
    ((div_le_iff₀' (norm_pos_iff.mpr ha)).mpr (by linarith))

/-- Negation of a strictly singular operator is strictly singular. -/
theorem IsStrictlySingular.neg {T : X →L[𝕜] Y} (hT : T.IsStrictlySingular) :
    (-T).IsStrictlySingular := by simpa using hT.smul (-1 : 𝕜)

/-- Precomposing a strictly singular operator with a continuous linear map is strictly singular. -/
theorem IsStrictlySingular.comp_clm {T : Y →L[𝕜] Z} (hT : T.IsStrictlySingular)
    (A : X →L[𝕜] Y) : (T.comp A).IsStrictlySingular := by
  rw [isStrictlySingular_iff_forall_unit]; intro M hM_closed hM_inf ε hε
  by_cases hker : ¬ Module.Finite 𝕜 (M ⊓ A.ker : Submodule 𝕜 X)
  · obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (p := (M ⊓ A.ker : Submodule 𝕜 X)) fun hb ↦ hker (by rw [hb]; infer_instance)
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hAw : A w = 0 := hw.2
    exact ⟨((‖w‖⁻¹ : ℝ) : 𝕜) • w, M.smul_mem _ hw.1,
      by simp [norm_smul, inv_mul_cancel₀ hw_pos.ne'], by simp [map_smul, hAw, hε.le]⟩
  · push Not at hker
    have : Module.Finite 𝕜 (M ⊓ A.ker : Submodule 𝕜 X) := hker
    let e0 : (M ⊓ A.ker).comap M.subtype ≃ₗ[𝕜] (M ⊓ A.ker : Submodule 𝕜 X) :=
      { toFun := fun x ↦ ⟨x.val, x.property⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        invFun := fun x ↦ ⟨⟨x.val, x.property.1⟩, ⟨x.property.1, x.property.2⟩⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have : Module.Finite 𝕜 ((M ⊓ A.ker).comap M.subtype) := Module.Finite.equiv e0.symm
    obtain ⟨N', hN'⟩ := (Submodule.ClosedComplemented.of_finiteDimensional
      ((M ⊓ A.ker : Submodule 𝕜 X).comap M.subtype)).exists_isTopCompl
    let N : Submodule 𝕜 X := N'.map M.subtype
    have hNM : N ≤ M := by rintro _ ⟨y, _, rfl⟩; exact y.property
    have hN_inf : ¬ Module.Finite 𝕜 N := fun hfin ↦ by
      have : Module.Finite 𝕜 N' :=
        Module.Finite.equiv (N'.equivMapOfInjective M.subtype M.subtype_injective).symm
      exact hM_inf (Module.Finite.equiv
        (((M ⊓ A.ker).comap M.subtype).prodEquivOfIsCompl N' hN'.isCompl))
    have hAN_inj : Function.Injective (A.toLinearMap.comp N.subtype) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rintro ⟨x, y, hyN', rfl⟩ hx
      have hy_bot : y ∈ ((M ⊓ A.ker).comap M.subtype ⊓ N') := ⟨⟨y.property, hx⟩, hyN'⟩
      rw [hN'.isCompl.inf_eq_bot, Submodule.mem_bot] at hy_bot
      exact Subtype.ext (congrArg (Subtype.val : M → X) hy_bot)
    let L : Submodule 𝕜 Y := N.map A.toLinearMap
    have hL_inf : ¬ Module.Finite 𝕜 L := fun hfin ↦
      hN_inf (Module.Finite.equiv ((LinearEquiv.ofInjective _ hAN_inj).trans
        (LinearEquiv.ofEq (A.toLinearMap.comp N.subtype).range L (by ext z; simp [L]))).symm)
    have hL_ss := (isStrictlySingular_iff_forall_submodule T).mp hT L hL_inf
    have hunit : ∀ ε' : ℝ, 0 < ε' → ∃ w ∈ L, ‖w‖ = 1 ∧ ‖T w‖ ≤ ε' := by
      by_contra hno; exact hL_ss (exists_pos_mul_norm_le_of_not_unit hno)
    obtain ⟨_, ⟨w, hwN, rfl⟩, hy_norm, hTy⟩ :=
      hunit (ε / (‖A‖ + 1)) (div_pos hε (by positivity))
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun h ↦ by
      change ‖A w‖ = 1 at hy_norm; rw [h, map_zero, norm_zero] at hy_norm; exact zero_ne_one hy_norm
    have h1_le_Aw : 1 ≤ (‖A‖ + 1) * ‖w‖ := by
      change ‖A w‖ = 1 at hy_norm; nlinarith [A.le_opNorm w, norm_nonneg w]
    refine ⟨((‖w‖⁻¹ : ℝ) : 𝕜) • w, M.smul_mem _ (hNM hwN),
      by simp [norm_smul, inv_mul_cancel₀ hw_pos.ne'], ?_⟩
    rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hw_pos), comp_apply]
    calc ‖w‖⁻¹ * ‖T (A w)‖ ≤ ‖w‖⁻¹ * (ε / (‖A‖ + 1)) := by gcongr; exact hTy
      _ ≤ (‖A‖ + 1) * (ε / (‖A‖ + 1)) := by
        gcongr; rw [inv_eq_one_div, div_le_iff₀ hw_pos]; linarith
      _ = ε := by field_simp

/-- Postcomposing a strictly singular operator with a continuous linear map is strictly singular. -/
theorem IsStrictlySingular.clm_comp {T : X →L[𝕜] Y} (hT : T.IsStrictlySingular)
    (A : Y →L[𝕜] Z) : (A.comp T).IsStrictlySingular := by
  rw [isStrictlySingular_iff_forall_unit]; intro M hM_closed hM_inf ε hε
  obtain ⟨w, hwM, hw_norm, hTw⟩ := (isStrictlySingular_iff_forall_unit T).mp hT M hM_closed hM_inf
    (ε / (‖A‖ + 1)) (div_pos hε (by positivity))
  refine ⟨w, hwM, hw_norm, (A.le_opNorm (T w)).trans ?_⟩
  calc ‖A‖ * ‖T w‖ ≤ (‖A‖ + 1) * (ε / (‖A‖ + 1)) := by gcongr; linarith
    _ = ε := by field_simp

private lemma exists_mazur_cofg {𝕜₀ W₀ : Type*} [RCLike 𝕜₀]
    [NormedAddCommGroup W₀] [NormedSpace 𝕜₀ W₀]
    (W : Submodule 𝕜₀ W₀) (hW_closed : IsClosed (W : Set W₀))
    (E : Submodule 𝕜₀ W₀) [FiniteDimensional 𝕜₀ E] {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ N : Submodule 𝕜₀ W₀, N ≤ W ∧ IsClosed (N : Set W₀) ∧ (N.comap W.subtype).CoFG ∧
      ∀ x ∈ E, ∀ z ∈ N, (1 - δ) * ‖x‖ ≤ ‖x + z‖ := by
  classical
  have : ProperSpace E := FiniteDimensional.proper_rclike 𝕜₀ E
  obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := (isCompact_sphere (0 : E) 1).elim_finite_subcover_image
    (fun y _ ↦ Metric.isOpen_ball (x := y) (ε := δ))
    (fun x hx ↦ Set.mem_biUnion hx (Metric.mem_ball_self hδ0))
  have hdual : ∀ y : E, y ∈ s → ∃ g : StrongDual 𝕜₀ W₀, ‖g‖ = 1 ∧ g (y : W₀) = 1 := fun y hy ↦ by
    have hyn : ‖(y : W₀)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hs_sub hy
    obtain ⟨g, hg1, hg2⟩ := exists_dual_vector 𝕜₀ (y : W₀) (by rw [hyn]; norm_num)
    exact ⟨g, hg1, by rw [hg2, hyn, RCLike.ofReal_one]⟩
  choose g hg_norm hg_val using fun y : s ↦ hdual y.val y.property
  let N : Submodule 𝕜₀ W₀ := W ⊓ ⨅ y : s, (g y).ker
  have hN_closed : IsClosed (N : Set W₀) := hW_closed.inter <| by
    rw [show ((⨅ y : s, (g y).ker : Submodule 𝕜₀ W₀) : Set W₀) = ⋂ y : s, ((g y).ker : Set W₀) by
      ext x; simp]
    exact isClosed_iInter fun y ↦ (g y).isClosed_ker
  have hN_cofg : (N.comap W.subtype).CoFG := by
    have : Fintype s := hs_fin.fintype
    have hker_cofg : ∀ y : s, (((g y).comp W.subtypeL).ker).CoFG := fun y ↦
      Module.Finite.equiv (((g y).comp W.subtypeL).toLinearMap).quotKerEquivRange.symm
    have hfin_inf : ∀ t : Finset s, (⨅ y ∈ t, ((g y).comp W.subtypeL).ker).CoFG := fun t ↦ by
      induction t using Finset.induction with
      | empty => simp [Submodule.CoFG.top]
      | insert a t' _ ih => rw [Finset.iInf_insert]; exact (hker_cofg a).inf ih
    rw [show N.comap W.subtype = ⨅ y ∈ (Finset.univ : Finset s), ((g y).comp W.subtypeL).ker by
      ext w; simp [N]]
    exact hfin_inf Finset.univ
  refine ⟨N, inf_le_left, hN_closed, hN_cofg, fun x hxE z hzN ↦ ?_⟩
  by_cases hx0 : x = 0
  · simp [hx0]
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let x₀ : E := ⟨((‖x‖⁻¹ : ℝ) : 𝕜₀) • x, E.smul_mem _ hxE⟩
  have hx₀_sphere : x₀ ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    change ‖((‖x‖⁻¹ : ℝ) : 𝕜₀) • x‖ = 1
    simp [norm_smul, inv_mul_cancel₀ hx_pos.ne']
  obtain ⟨y, hys, hxy⟩ := Set.mem_iUnion₂.mp (hs_cov hx₀_sphere)
  have hxy_norm : ‖(x₀ : W₀) - (y : W₀)‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hxy
  let ys : s := ⟨y, hys⟩
  have hgz : g ys z = 0 := (Submodule.mem_iInf _).mp hzN.2 ys
  have hgx0 : 1 - δ ≤ ‖g ys (x₀ : W₀)‖ := by
    have hdiff : ‖g ys ((x₀ : W₀) - (y : W₀))‖ ≤ δ :=
      ((g ys).le_opNorm _).trans (by rw [hg_norm ys, one_mul]; exact hxy_norm.le)
    have htri := norm_add_le (g ys (x₀ : W₀)) (-(g ys ((x₀ : W₀) - (y : W₀))))
    rw [← sub_eq_add_neg, ← map_sub, sub_sub_cancel, hg_val ys, norm_one, norm_neg] at htri
    linarith
  have hgx : (1 - δ) * ‖x‖ ≤ ‖g ys x‖ := by
    have hscale : g ys (x₀ : W₀) = ((‖x‖⁻¹ : ℝ) : 𝕜₀) * g ys x := by
      change g ys (((‖x‖⁻¹ : ℝ) : 𝕜₀) • x) = _; rw [map_smul, smul_eq_mul]
    rw [hscale, norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hx_pos)] at hgx0
    calc (1 - δ) * ‖x‖ ≤ (‖x‖⁻¹ * ‖g ys x‖) * ‖x‖ := mul_le_mul_of_nonneg_right hgx0 hx_pos.le
      _ = ‖g ys x‖ := by field_simp [hx_pos.ne']
  calc (1 - δ) * ‖x‖ ≤ ‖g ys x‖ := hgx
    _ = ‖g ys (x + z)‖ := by rw [map_add, hgz, add_zero]
    _ ≤ ‖g ys‖ * ‖x + z‖ := (g ys).le_opNorm _
    _ = ‖x + z‖ := by rw [hg_norm ys, one_mul]

private lemma bernoulli_prod_sub {ι : Type*} (s : Finset ι) (d : ι → ℝ)
    (hd0 : ∀ i ∈ s, 0 ≤ d i) (hd1 : ∀ i ∈ s, d i ≤ 1) :
    1 - ∑ i ∈ s, d i ≤ ∏ i ∈ s, (1 - d i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 := hd0 a (Finset.mem_insert_self _ _)
    have ha1 := hd1 a (Finset.mem_insert_self _ _)
    have ht := ih (fun i hi ↦ hd0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hd1 i (Finset.mem_insert_of_mem hi))
    have hts : 0 ≤ ∑ i ∈ t, d i :=
      Finset.sum_nonneg fun i hi ↦ hd0 i (Finset.mem_insert_of_mem hi)
    nlinarith [mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ 1 - d a)]

/-- **Mazur basic-sequence norm-smallness theorem**: if `W ≤ X` is a closed subspace and
`A : X →L[𝕜] Y` admits unit vectors of arbitrarily small image norm in every closed
finite-codimension subspace of `W`, then for every `ε > 0` there exists a closed
infinite-dimensional subspace `M ≤ W` on which `‖A x‖ ≤ ε * ‖x‖`. -/
theorem exists_closed_inf_norm_le_of_small_on_cofg
    {A : X →L[𝕜] Y} {W : Submodule 𝕜 X} (hW_closed : IsClosed (W : Set X))
    (hsmall : ∀ (N : Submodule 𝕜 X), N ≤ W → IsClosed (N : Set X) →
      (N.comap W.subtype).CoFG → ∀ δ : ℝ, 0 < δ → ∃ u ∈ N, ‖u‖ = 1 ∧ ‖A u‖ < δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : Submodule 𝕜 X, M ≤ W ∧ IsClosed (M : Set X) ∧ ¬ Module.Finite 𝕜 M ∧
      ∀ x ∈ M, ‖A x‖ ≤ ε * ‖x‖ := by
  classical
  let Data (n : ℕ) :=
    { p : (Fin n → X) × Submodule 𝕜 X //
      (∀ i : Fin n,
        p.1 i ∈ W ∧ ‖p.1 i‖ = 1 ∧ ‖A (p.1 i)‖ < (ε / 3) * (1 / 2 : ℝ) ^ (i.val + 1)) ∧
      p.2 ≤ W ∧ IsClosed (p.2 : Set X) ∧ (p.2.comap W.subtype).CoFG ∧
      (∀ x ∈ Submodule.span 𝕜 (Set.range p.1), ∀ z ∈ p.2,
        (1 - (1 / 2 : ℝ) ^ (n + 3)) * ‖x‖ ≤ ‖x + z‖) }
  have hinit : Data 0 :=
    ⟨(Fin.elim0, W), fun i ↦ i.elim0, le_rfl, hW_closed,
      by rw [show W.comap W.subtype = ⊤ by ext w; simp]; exact Submodule.CoFG.top,
      fun x hx _ _ ↦ by
        rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at hx; simp [hx]⟩
  have hnext : ∀ n (d : Data n), ∃ d' : Data (n + 1),
      (∀ i : Fin n, d'.val.1 i.castSucc = d.val.1 i) ∧
      d'.val.1 (Fin.last n) ∈ d.val.2 ∧ d'.val.2 ≤ d.val.2 := by
    intro n ⟨⟨u, N⟩, hu, hNW, hNc, hNcofg, _⟩
    obtain ⟨un, hunN, hun_norm, hun_A⟩ :=
      hsmall N hNW hNc hNcofg ((ε / 3) * (1 / 2 : ℝ) ^ (n + 1)) (by positivity)
    let u' : Fin (n + 1) → X := Fin.snoc u un
    let E' : Submodule 𝕜 X := Submodule.span 𝕜 (Set.range u')
    have : FiniteDimensional 𝕜 E' := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range u')
    obtain ⟨M, _, hMc, hMcofg, hMmaz⟩ :=
      exists_mazur_cofg W hW_closed E' (δ := (1 / 2 : ℝ) ^ (n + 1 + 3)) (by positivity)
    refine ⟨⟨⟨u', N ⊓ M⟩, fun i ↦ ?_, inf_le_left.trans hNW, hNc.inter hMc,
        by rw [Submodule.comap_inf]; exact hNcofg.inf hMcofg,
        fun x hx z hz ↦ hMmaz x hx z hz.2⟩,
      fun i ↦ by simp [u'], by simp [u', hunN], inf_le_left⟩
    exact Fin.lastCases (by simpa only [u', Fin.snoc_last, Fin.val_last] using
        ⟨hNW hunN, hun_norm, hun_A⟩)
      (fun j ↦ by simpa only [u', Fin.snoc_castSucc, Fin.val_castSucc] using hu j) i
  let seq : ∀ n : ℕ, Data n := fun n ↦
    Nat.recOn n hinit fun k prev ↦ Classical.choose (hnext k prev)
  have hseq_ext : ∀ n (i : Fin n), (seq (n + 1)).val.1 i.castSucc = (seq n).val.1 i :=
    fun n i ↦ (Classical.choose_spec (hnext n (seq n))).1 i
  have hseq_mem : ∀ n, (seq (n + 1)).val.1 (Fin.last n) ∈ (seq n).val.2 :=
    fun n ↦ (Classical.choose_spec (hnext n (seq n))).2.1
  have hN_anti : Antitone (fun n ↦ (seq n).val.2) :=
    antitone_nat_of_succ_le fun n ↦ (Classical.choose_spec (hnext n (seq n))).2.2
  let u : ℕ → X := fun k ↦ (seq (k + 1)).val.1 (Fin.last k)
  have hu_agree : ∀ n (i : Fin n), (seq n).val.1 i = u i.val := fun n ↦ by
    induction n with
    | zero => exact fun i ↦ i.elim0
    | succ n ih => exact fun i ↦ Fin.lastCases rfl (fun j ↦ by rw [hseq_ext n j, ih j]; rfl) i
  have hu_W : ∀ k, u k ∈ W := fun k ↦ ((seq (k + 1)).property.1 (Fin.last k)).1
  have hu_norm : ∀ k, ‖u k‖ = 1 := fun k ↦ ((seq (k + 1)).property.1 (Fin.last k)).2.1
  have hu_A : ∀ k, ‖A (u k)‖ < (ε / 3) * (1 / 2 : ℝ) ^ (k + 1) :=
    fun k ↦ ((seq (k + 1)).property.1 (Fin.last k)).2.2
  have hgeom_half : ∀ m : ℕ, ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j ≤ 2 := fun m ↦ by
    rw [geom_sum_eq (by norm_num)]
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
    linarith [show ((1 / 2 : ℝ) ^ m - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ m by ring]
  have hpart_le : ∀ (a : ℕ → 𝕜) (k m : ℕ), k ≤ m →
      (3 / 4 : ℝ) * ‖∑ i ∈ Finset.range k, a i • u i‖ ≤
        ‖∑ i ∈ Finset.range m, a i • u i‖ := fun a k m hkm ↦ by
    have hprod_le : (∏ j ∈ Finset.Ico k m, (1 - (1 / 2 : ℝ) ^ (j + 3))) *
        ‖∑ i ∈ Finset.range k, a i • u i‖ ≤ ‖∑ i ∈ Finset.range m, a i • u i‖ := by
      induction m, hkm using Nat.le_induction with
      | base => simp
      | succ m hkm ih =>
        rw [Finset.prod_Ico_succ_top hkm, Finset.sum_range_succ]
        have hSm_mem : (∑ i ∈ Finset.range m, a i • u i) ∈
            Submodule.span 𝕜 (Set.range (seq m).val.1) :=
          Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ <| by
            rw [← hu_agree m ⟨i, Finset.mem_range.mp hi⟩]
            exact Submodule.subset_span ⟨⟨i, Finset.mem_range.mp hi⟩, rfl⟩
        have hum_mem : a m • u m ∈ (seq m).val.2 :=
          Submodule.smul_mem _ _ (hN_anti le_rfl (hseq_mem m))
        have h1m_nn : 0 ≤ 1 - (1 / 2 : ℝ) ^ (m + 3) := by
          linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := m + 3)]
        calc (∏ j ∈ Finset.Ico k m, (1 - (1 / 2 : ℝ) ^ (j + 3))) *
              (1 - (1 / 2 : ℝ) ^ (m + 3)) * ‖∑ i ∈ Finset.range k, a i • u i‖
            = (1 - (1 / 2 : ℝ) ^ (m + 3)) *
                ((∏ j ∈ Finset.Ico k m, (1 - (1 / 2 : ℝ) ^ (j + 3))) *
                  ‖∑ i ∈ Finset.range k, a i • u i‖) := by ring
          _ ≤ (1 - (1 / 2 : ℝ) ^ (m + 3)) * ‖∑ i ∈ Finset.range m, a i • u i‖ :=
            mul_le_mul_of_nonneg_left ih h1m_nn
          _ ≤ ‖(∑ i ∈ Finset.range m, a i • u i) + a m • u m‖ :=
            (seq m).property.2.2.2.2 _ hSm_mem _ hum_mem
    have hgeom : ∑ j ∈ Finset.Ico k m, (1 / 2 : ℝ) ^ (j + 3) ≤ 1 / 4 := by
      calc ∑ j ∈ Finset.Ico k m, (1 / 2 : ℝ) ^ (j + 3)
          ≤ ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (j + 3) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2) (fun _ _ _ ↦ by positivity)
        _ = (1 / 8 : ℝ) * ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ 1 / 4 := by linarith [hgeom_half m]
    have hbern := bernoulli_prod_sub (Finset.Ico k m) (fun j ↦ (1 / 2 : ℝ) ^ (j + 3))
      (fun _ _ ↦ by positivity) (fun _ _ ↦ pow_le_one₀ (by norm_num) (by norm_num))
    exact (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans hprod_le
  have hcoeff_bd : ∀ (a : ℕ → 𝕜) (k m : ℕ), k < m →
      ‖a k‖ ≤ 3 * ‖∑ i ∈ Finset.range m, a i • u i‖ := fun a k m hkm ↦ by
    have h1 := hpart_le a k m hkm.le
    have h2 := hpart_le a (k + 1) m hkm
    have hnorm_ak : ‖a k‖ = ‖(∑ i ∈ Finset.range (k + 1), a i • u i) -
        ∑ i ∈ Finset.range k, a i • u i‖ := by
      rw [Finset.sum_range_succ, add_sub_cancel_left, norm_smul, hu_norm k, mul_one]
    linarith [norm_sub_le (∑ i ∈ Finset.range (k + 1), a i • u i)
      (∑ i ∈ Finset.range k, a i • u i), norm_nonneg (∑ i ∈ Finset.range m, a i • u i)]
  have hA_span : ∀ x ∈ Submodule.span 𝕜 (Set.range u), ‖A x‖ ≤ ε * ‖x‖ := by
    intro x hx; obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
    let m : ℕ := c.support.sup id + 1
    have hrew : (∑ i ∈ c.support, c i • u i) = ∑ i ∈ Finset.range m, c i • u i :=
      Finset.sum_subset (fun i hi ↦ Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)))
        (fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi])
    change ‖A (∑ i ∈ c.support, c i • u i)‖ ≤ ε * ‖∑ i ∈ c.support, c i • u i‖
    rw [hrew, map_sum]
    calc ‖∑ i ∈ Finset.range m, A (c i • u i)‖
        ≤ ∑ i ∈ Finset.range m, ‖c i‖ * ‖A (u i)‖ :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, norm_smul])
      _ ≤ ∑ i ∈ Finset.range m, (3 * ‖∑ j ∈ Finset.range m, c j • u j‖) *
            ((ε / 3) * (1 / 2 : ℝ) ^ (i + 1)) :=
          Finset.sum_le_sum fun i hi ↦ mul_le_mul (hcoeff_bd c i m (Finset.mem_range.mp hi))
            (hu_A i).le (norm_nonneg _) (by positivity)
      _ = (ε * ‖∑ j ∈ Finset.range m, c j • u j‖) *
            ((1 / 2 : ℝ) * ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ i) := by
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (ε * ‖∑ j ∈ Finset.range m, c j • u j‖) * ((1 / 2 : ℝ) * 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hgeom_half m) (by norm_num))
            (by positivity)
      _ = ε * ‖∑ j ∈ Finset.range m, c j • u j‖ := by ring
  have hu_linIndep : LinearIndependent 𝕜 u := by
    rw [linearIndependent_iff']; intro s c hsum i hi
    let m : ℕ := s.sup id + 1
    let a : ℕ → 𝕜 := fun j ↦ if j ∈ s then c j else 0
    have hrew : (∑ j ∈ Finset.range m, a j • u j) = 0 := by
      have h2 : (∑ j ∈ s, c j • u j) = ∑ j ∈ s, a j • u j :=
        Finset.sum_congr rfl fun j hj ↦ by simp [a, hj]
      rw [← Finset.sum_subset (fun j hj ↦ Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))) (fun j _ hj ↦ by simp [a, hj]),
        ← h2, hsum]
    have hbd := hcoeff_bd a i m (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
    rw [hrew, norm_zero, mul_zero] at hbd; simpa [a, hi] using norm_le_zero_iff.mp hbd
  let M : Submodule 𝕜 X := (Submodule.span 𝕜 (Set.range u)).topologicalClosure
  have hM_inf : ¬ Module.Finite 𝕜 M := fun hfin ↦ by
    have huM_li : LinearIndependent 𝕜 (fun k : ℕ ↦ (⟨u k, Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨k, rfl⟩)⟩ : M)) :=
      LinearIndependent.of_comp M.subtype hu_linIndep
    exact Infinite.not_finite huM_li.finite
  refine ⟨M, Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hu_W k)) hW_closed,
    Submodule.isClosed_topologicalClosure _, hM_inf, fun x hx ↦ ?_⟩
  exact closure_minimal (s := (Submodule.span 𝕜 (Set.range u) : Set X)) (fun y hy ↦ hA_span y hy)
    (isClosed_le (continuous_norm.comp A.continuous) (continuous_const.mul continuous_norm)) hx

private lemma exists_infiniteDimensional_norm_le_of_isStrictlySingular
    {S : X →L[𝕜] Y} (hS : S.IsStrictlySingular) {M : Submodule 𝕜 X}
    (hM_closed : IsClosed (M : Set X)) (hM_inf : ¬ Module.Finite 𝕜 M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Submodule 𝕜 X, N ≤ M ∧ IsClosed (N : Set X) ∧ ¬ Module.Finite 𝕜 N ∧
      ∀ x ∈ N, ‖S x‖ ≤ ε * ‖x‖ := by
  refine exists_closed_inf_norm_le_of_small_on_cofg hM_closed
    (fun K hKM hK_closed hK_cofg δ hδ ↦ ?_) hε
  have hK_inf : ¬ Module.Finite 𝕜 K := fun hfin ↦ by
    have : Module.Finite 𝕜 (M ⧸ K.comap M.subtype) := hK_cofg
    let e0 : K.comap M.subtype ≃ₗ[𝕜] K :=
      { toFun := fun x ↦ ⟨x.val, x.property⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        invFun := fun x ↦ ⟨⟨x.val, hKM x.property⟩, x.property⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have : Module.Finite 𝕜 (K.comap M.subtype) := Module.Finite.equiv e0.symm
    exact hM_inf (Module.Finite.of_submodule_quotient (K.comap M.subtype))
  obtain ⟨w, hwK, hw_norm, hSw⟩ :=
    (isStrictlySingular_iff_forall_unit S).mp hS K hK_closed hK_inf (δ / 2) (half_pos hδ)
  exact ⟨w, hwK, hw_norm, hSw.trans_lt (half_lt_self hδ)⟩

/-- The sum of two strictly singular operators is strictly singular. -/
theorem IsStrictlySingular.add {S T : X →L[𝕜] Y}
    (hS : S.IsStrictlySingular) (hT : T.IsStrictlySingular) :
    (S + T).IsStrictlySingular := by
  rw [isStrictlySingular_iff_forall_unit]; intro M hM_closed hM_inf ε hε
  obtain ⟨N, hNM, hN_closed, hN_inf, hSN⟩ :=
    exists_infiniteDimensional_norm_le_of_isStrictlySingular hS hM_closed hM_inf (half_pos hε)
  obtain ⟨w, hwN, hw_norm, hTw⟩ :=
    (isStrictlySingular_iff_forall_unit T).mp hT N hN_closed hN_inf (ε / 2) (half_pos hε)
  refine ⟨w, hNM hwN, hw_norm, (norm_add_le _ _).trans ?_⟩
  calc ‖S w‖ + ‖T w‖ ≤ (ε / 2) * ‖w‖ + (ε / 2) := add_le_add (hSN w hwN) hTw
    _ = ε := by rw [hw_norm, mul_one, add_halves]

/-- The difference of two strictly singular operators is strictly singular. -/
theorem IsStrictlySingular.sub {S T : X →L[𝕜] Y}
    (hS : S.IsStrictlySingular) (hT : T.IsStrictlySingular) :
    (S - T).IsStrictlySingular := by simpa only [sub_eq_add_neg] using hS.add hT.neg

/-- Every compact operator is strictly singular. -/
theorem _root_.IsCompactOperator.isStrictlySingular {T : X →L[𝕜] Y}
    (hT : IsCompactOperator T) : T.IsStrictlySingular := by
  intro M _ hM_inf ⟨c, hc, hbd⟩
  obtain ⟨R, v, _, hvbound, hvsep⟩ := exists_seq_norm_le_one_le_norm_sub hM_inf
  have hTM : IsCompactOperator (T.comp M.subtypeL : M →ₗ[𝕜] Y) := by
    simpa only [coe_coe, coe_comp] using hT.comp_clm M.subtypeL
  obtain ⟨m, n, hmn, hclose⟩ := hTM.exists_dist_lt_of_norm_le hvbound (mul_pos hc zero_lt_one)
  have h1 := hbd (v m - v n)
  have hsep : 1 ≤ ‖v m - v n‖ := hvsep hmn.ne
  have hclose' : ‖T (v m : X) - T (v n : X)‖ < c * 1 := by simpa [dist_eq_norm] using hclose
  change c * ‖v m - v n‖ ≤ ‖T ((v m : X) - (v n : X))‖ at h1; rw [map_sub] at h1; nlinarith

/-- The set of strictly singular operators is closed in the operator-norm topology. -/
theorem isClosed_setOf_isStrictlySingular :
    IsClosed {T : X →L[𝕜] Y | T.IsStrictlySingular} := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]; intro T hT
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, isStrictlySingular_iff] at hT; push Not at hT
  obtain ⟨M, hM_closed, hM_inf, c, hc, hbd⟩ := hT
  refine ⟨c / 2, half_pos hc, fun S hS hS_ss ↦ hS_ss M hM_closed hM_inf ⟨c / 2, half_pos hc, ?_⟩⟩
  intro x; rw [Metric.mem_ball, dist_eq_norm] at hS
  have hdiff : ‖(T - S) x‖ ≤ (c / 2) * ‖x‖ :=
    ((T - S).le_opNorm x).trans
      (by rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_right hS.le (norm_nonneg _))
  have htri : ‖T x‖ ≤ ‖S x‖ + ‖(T - S) x‖ := by
    simpa only [sub_apply, add_sub_cancel] using norm_add_le (S x) ((T - S) x)
  linarith [hbd x]

/-- A $2 \times 2$ block operator `(X₁ × X₂) →L[𝕜] (Y₁ × Y₂)` is strictly singular iff all four
of its block entries are strictly singular. -/
theorem isStrictlySingular_prod_iff {X₁ X₂ Y₁ Y₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
    [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂]
    [NormedAddCommGroup Y₁] [NormedSpace 𝕜 Y₁]
    [NormedAddCommGroup Y₂] [NormedSpace 𝕜 Y₂]
    (T : (X₁ × X₂) →L[𝕜] (Y₁ × Y₂)) :
    T.IsStrictlySingular ↔
      ((fst 𝕜 Y₁ Y₂).comp (T.comp (inl 𝕜 X₁ X₂))).IsStrictlySingular ∧
      ((fst 𝕜 Y₁ Y₂).comp (T.comp (inr 𝕜 X₁ X₂))).IsStrictlySingular ∧
      ((snd 𝕜 Y₁ Y₂).comp (T.comp (inl 𝕜 X₁ X₂))).IsStrictlySingular ∧
      ((snd 𝕜 Y₁ Y₂).comp (T.comp (inr 𝕜 X₁ X₂))).IsStrictlySingular := by
  refine ⟨fun hT ↦ ⟨(hT.comp_clm _).clm_comp _, (hT.comp_clm _).clm_comp _,
      (hT.comp_clm _).clm_comp _, (hT.comp_clm _).clm_comp _⟩,
    fun ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩ ↦ ?_⟩
  have hdecomp : T =
      ((inl 𝕜 Y₁ Y₂).comp (((fst 𝕜 Y₁ Y₂).comp (T.comp (inl 𝕜 X₁ X₂))).comp (fst 𝕜 X₁ X₂)) +
        (inl 𝕜 Y₁ Y₂).comp (((fst 𝕜 Y₁ Y₂).comp (T.comp (inr 𝕜 X₁ X₂))).comp (snd 𝕜 X₁ X₂))) +
      ((inr 𝕜 Y₁ Y₂).comp (((snd 𝕜 Y₁ Y₂).comp (T.comp (inl 𝕜 X₁ X₂))).comp (fst 𝕜 X₁ X₂)) +
        (inr 𝕜 Y₁ Y₂).comp (((snd 𝕜 Y₁ Y₂).comp (T.comp (inr 𝕜 X₁ X₂))).comp (snd 𝕜 X₁ X₂))) := by
    apply ContinuousLinearMap.ext
    rintro ⟨x₁, x₂⟩
    have hsplit : (x₁, x₂) = (x₁, (0 : X₂)) + ((0 : X₁), x₂) := by ext <;> simp
    have hT : T (x₁, x₂) = T (x₁, 0) + T (0, x₂) := by
      conv_lhs => rw [hsplit]
      exact T.map_add _ _
    ext <;> simp [hT, inl_apply, inr_apply]
  rw [hdecomp]
  exact (((h₁₁.comp_clm _).clm_comp _).add ((h₁₂.comp_clm _).clm_comp _)).add
    (((h₂₁.comp_clm _).clm_comp _).add ((h₂₂.comp_clm _).clm_comp _))

end StrictlySingularDefs

section StrictlySingularWitnesses

/-- Positive non-vacuity witness: on `ℓ^2(ℕ, 𝕜)`, the zero operator is strictly singular. -/
theorem isStrictlySingular_zero_l2 (𝕜 : Type*) [RCLike 𝕜] :
    (0 : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2).IsStrictlySingular :=
  isStrictlySingular_zero

/-- Negative non-vacuity witness: on the infinite-dimensional space `ℓ^2(ℕ, 𝕜)`, the identity
operator is not strictly singular. -/
theorem not_isStrictlySingular_id_l2 (𝕜 : Type*) [RCLike 𝕜] :
    ¬ (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)).IsStrictlySingular := by
  intro hid
  have hinf : ¬ Module.Finite 𝕜 (⊤ : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) := fun hfin ↦ by
    have hli : LinearIndependent 𝕜 (fun n : ℕ ↦ (⟨lp.single 2 n (1 : 𝕜), trivial⟩ :
        (⊤ : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)))) :=
      LinearIndependent.of_comp (⊤ : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)).subtype
        (lp.linearIndependent_single_one (ι := ℕ) (p := 2) (𝕜 := 𝕜))
    exact Infinite.not_finite hli.finite
  exact hid ⊤ isClosed_univ hinf ⟨1, zero_lt_one, fun x ↦ by simp⟩

end StrictlySingularWitnesses

/-! ### 2. Inessential Operators, Pietsch--Mertins Lemma, and Perturbation Stability -/

section InessentialDefs

variable {𝕜 X Y Z : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y]
  [AddCommGroup Z] [Module 𝕜 Z] [TopologicalSpace Z]

/-- A continuous linear operator `T : X →L[𝕜] Y` is **inessential** if `id_X - S.comp T` is
Fredholm for every `S : Y →L[𝕜] X`. -/
def IsInessential (T : X →L[𝕜] Y) : Prop :=
  ∀ S : Y →L[𝕜] X, (ContinuousLinearMap.id 𝕜 X - S.comp T).IsFredholm

/-- Definitional unfolding of `ContinuousLinearMap.IsInessential`. -/
theorem isInessential_def (T : X →L[𝕜] Y) :
    T.IsInessential ↔ ∀ S : Y →L[𝕜] X, (ContinuousLinearMap.id 𝕜 X - S.comp T).IsFredholm :=
  Iff.rfl

/-- Characterization of `ContinuousLinearMap.IsInessential`. -/
@[simp, grind =]
theorem isInessential_iff (T : X →L[𝕜] Y) :
    T.IsInessential ↔ ∀ S : Y →L[𝕜] X, (ContinuousLinearMap.id 𝕜 X - S.comp T).IsFredholm :=
  Iff.rfl

/-- The zero operator is inessential. -/
theorem isInessential_zero : (0 : X →L[𝕜] Y).IsInessential := fun _ ↦ by
  simpa using ContinuousLinearMap.IsFredholm.id

/-- Scalar multiples of inessential operators are inessential. -/
theorem IsInessential.smul [ContinuousSMul 𝕜 X] [ContinuousSMul 𝕜 Y] {T : X →L[𝕜] Y}
    (hT : T.IsInessential) (a : 𝕜) : (a • T).IsInessential := fun S ↦ by
  simpa [comp_smul, smul_comp] using hT (a • S)

/-- Negation of an inessential operator is inessential. -/
theorem IsInessential.neg [IsTopologicalAddGroup Y] {T : X →L[𝕜] Y} (hT : T.IsInessential) :
    (-T).IsInessential := fun S ↦ by
  simpa [comp_neg, neg_comp] using hT (-S)

/-- Postcomposing an inessential operator with a continuous linear map is inessential. -/
theorem IsInessential.clm_comp {T : X →L[𝕜] Y} (hT : T.IsInessential) (A : Y →L[𝕜] Z) :
    (A.comp T).IsInessential := fun S ↦ by
  rw [← comp_assoc]
  exact hT (S.comp A)

section PietschMertins

variable [IsTopologicalAddGroup Y]

/-- **Pietsch--Mertins kernel isomorphism**: for any `S : Y →L[𝕜] X` and `T : X →L[𝕜] Y`,
`T` restricts to a continuous linear equivalence `ker(id_X - S ∘ T) ≃L[𝕜] ker(id_Y - T ∘ S)` with
inverse `S`. -/
noncomputable def kerOneSubCompEquiv (S : Y →L[𝕜] X) (T : X →L[𝕜] Y) :
    (ContinuousLinearMap.id 𝕜 X - S.comp T).ker ≃L[𝕜]
      (ContinuousLinearMap.id 𝕜 Y - T.comp S).ker where
  toFun x := ⟨T x.val, by
    have hx : S (T x.val) = x.val := (sub_eq_zero.mp x.property).symm
    change T x.val - T (S (T x.val)) = 0; rw [hx, sub_self]⟩
  invFun y := ⟨S y.val, by
    have hy : T (S y.val) = y.val := (sub_eq_zero.mp y.property).symm
    change S y.val - S (T (S y.val)) = 0; rw [hy, sub_self]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  left_inv x := Subtype.ext (sub_eq_zero.mp x.property).symm
  right_inv y := Subtype.ext (sub_eq_zero.mp y.property).symm
  continuous_toFun := by
    refine Continuous.subtype_mk (T.continuous.comp continuous_subtypeVal) _
  continuous_invFun := by
    refine Continuous.subtype_mk (S.continuous.comp continuous_subtypeVal) _

/-- Evaluation of `ContinuousLinearMap.kerOneSubCompEquiv` in the ambient space `Y`. -/
theorem kerOneSubCompEquiv_apply (S : Y →L[𝕜] X) (T : X →L[𝕜] Y)
    (x : (ContinuousLinearMap.id 𝕜 X - S.comp T).ker) :
    ((kerOneSubCompEquiv S T x : (ContinuousLinearMap.id 𝕜 Y - T.comp S).ker) : Y) = T x.val := rfl

/-- Evaluation of the inverse of `ContinuousLinearMap.kerOneSubCompEquiv` in the ambient space
`X`. -/
theorem kerOneSubCompEquiv_symm_apply (S : Y →L[𝕜] X) (T : X →L[𝕜] Y)
    (y : (ContinuousLinearMap.id 𝕜 Y - T.comp S).ker) :
    (((kerOneSubCompEquiv S T).symm y : (ContinuousLinearMap.id 𝕜 X - S.comp T).ker) : X) =
      S y.val := rfl

/-- **Pietsch--Mertins cokernel isomorphism**: for any `S : Y →L[𝕜] X` and `T : X →L[𝕜] Y`,
`T` and `S` descend to mutually inverse continuous linear equivalences between the cokernels
`X ⧸ ran(id_X - S ∘ T)` and `Y ⧸ ran(id_Y - T ∘ S)`. -/
noncomputable def cokerOneSubCompEquiv (S : Y →L[𝕜] X) (T : X →L[𝕜] Y) :
    (X ⧸ (ContinuousLinearMap.id 𝕜 X - S.comp T).range) ≃L[𝕜]
      (Y ⧸ (ContinuousLinearMap.id 𝕜 Y - T.comp S).range) :=
  let R₁ := (ContinuousLinearMap.id 𝕜 X - S.comp T).range
  let R₂ := (ContinuousLinearMap.id 𝕜 Y - T.comp S).range
  let fbar : (X ⧸ R₁) →L[𝕜] (Y ⧸ R₂) := R₁.liftQL (R₂.mkQL.comp T) (by
    rintro _ ⟨x, rfl⟩; change R₂.mkQ (T (x - S (T x))) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact ⟨T x, by simp [map_sub]⟩)
  let gbar : (Y ⧸ R₂) →L[𝕜] (X ⧸ R₁) := R₂.liftQL (R₁.mkQL.comp S) (by
    rintro _ ⟨y, rfl⟩; change R₁.mkQ (S (y - T (S y))) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact ⟨S y, by simp [map_sub]⟩)
  { toLinearEquiv :=
      { toFun := fbar, invFun := gbar, map_add' := fbar.map_add, map_smul' := fbar.map_smul,
        left_inv := fun q ↦ by
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
          change R₁.mkQ (S (T x)) = R₁.mkQ x
          rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
          exact ⟨-x, by simp [sub_eq_add_neg, add_comm]⟩
        right_inv := fun q ↦ by
          obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
          change R₂.mkQ (T (S y)) = R₂.mkQ y
          rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
          exact ⟨-y, by simp [sub_eq_add_neg, add_comm]⟩ }
    continuous_toFun := fbar.continuous, continuous_invFun := gbar.continuous }

/-- Evaluation of `ContinuousLinearMap.cokerOneSubCompEquiv` on a quotient representative. -/
theorem cokerOneSubCompEquiv_apply_mk (S : Y →L[𝕜] X) (T : X →L[𝕜] Y) (x : X) :
    cokerOneSubCompEquiv S T (Submodule.Quotient.mk x) = Submodule.Quotient.mk (T x) := rfl

/-- Evaluation of `(ContinuousLinearMap.cokerOneSubCompEquiv S T).symm` on a quotient
representative. -/
theorem cokerOneSubCompEquiv_symm_apply_mk (S : Y →L[𝕜] X) (T : X →L[𝕜] Y) (y : Y) :
    (cokerOneSubCompEquiv S T).symm (Submodule.Quotient.mk y) = Submodule.Quotient.mk (S y) := rfl

/-- **Pietsch--Mertins index equality**: for any `S : Y →L[𝕜] X` and `T : X →L[𝕜] Y`, the
operators `id_X - S ∘ T` and `id_Y - T ∘ S` have equal Fredholm index. -/
theorem index_id_sub_comp_eq (S : Y →L[𝕜] X) (T : X →L[𝕜] Y) :
    ContinuousLinearMap.index (ContinuousLinearMap.id 𝕜 X - S.comp T) =
      ContinuousLinearMap.index (ContinuousLinearMap.id 𝕜 Y - T.comp S) := by
  rw [ContinuousLinearMap.index_eq_finrank_sub, ContinuousLinearMap.index_eq_finrank_sub,
    (kerOneSubCompEquiv S T).toLinearEquiv.finrank_eq,
    (cokerOneSubCompEquiv S T).toLinearEquiv.finrank_eq]

end PietschMertins

end InessentialDefs

section InessentialBanach

variable {𝕜 X Y Z : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [CompleteSpace Z]

/-- **Pietsch--Mertins Fredholm equivalence**: over Banach spaces over `ℝ` or `ℂ`, `id_X - S ∘ T`
is Fredholm iff `id_Y - T ∘ S` is Fredholm. -/
theorem isFredholm_id_sub_comp_iff (S : Y →L[𝕜] X) (T : X →L[𝕜] Y) :
    (ContinuousLinearMap.id 𝕜 X - S.comp T).IsFredholm ↔
      (ContinuousLinearMap.id 𝕜 Y - T.comp S).IsFredholm := by
  rw [TauCeti.isFredholm_iff_finite_ker_coker, TauCeti.isFredholm_iff_finite_ker_coker]
  exact ⟨fun ⟨hk, hc⟩ ↦ ⟨Module.Finite.equiv (kerOneSubCompEquiv S T).toLinearEquiv,
      Module.Finite.equiv (cokerOneSubCompEquiv S T).toLinearEquiv⟩,
    fun ⟨hk, hc⟩ ↦ ⟨Module.Finite.equiv (kerOneSubCompEquiv S T).symm.toLinearEquiv,
      Module.Finite.equiv (cokerOneSubCompEquiv S T).symm.toLinearEquiv⟩⟩

/-- Symmetric characterization of `IsInessential` over Banach spaces: `T : X →L[𝕜] Y` is
inessential iff `id_Y - T ∘ S` is Fredholm for every `S : Y →L[𝕜] X`. -/
theorem isInessential_iff_forall_comp_left (T : X →L[𝕜] Y) :
    T.IsInessential ↔ ∀ S : Y →L[𝕜] X, (ContinuousLinearMap.id 𝕜 Y - T.comp S).IsFredholm :=
  forall_congr' fun S ↦ isFredholm_id_sub_comp_iff S T

/-- Precomposing an inessential operator with a continuous linear map is inessential on Banach
spaces. -/
theorem IsInessential.comp_clm {T : Y →L[𝕜] Z} (hT : T.IsInessential) (A : X →L[𝕜] Y) :
    (T.comp A).IsInessential := fun S ↦ by
  rw [isFredholm_id_sub_comp_iff, comp_assoc]
  exact (isFredholm_id_sub_comp_iff (A.comp S) T).mp (hT (A.comp S))

/-- **Perturbation stability of Fredholm operators under inessential perturbations**: if
`A : X →L[𝕜] Y` is Fredholm and `T : X →L[𝕜] Y` is inessential, then `A + T` is Fredholm. -/
theorem IsFredholm.add_of_isInessential {A T : X →L[𝕜] Y}
    (hA : A.IsFredholm) (hT : T.IsInessential) : (A + T).IsFredholm := by
  obtain ⟨Q, hQA, hAQ⟩ := hA.exists_isCompactOperator_comp_sub_one
  have hQAT : (Q.comp (A + T)).IsFredholm := by
    rw [show Q.comp (A + T) = (ContinuousLinearMap.id 𝕜 X - (-Q).comp T) + (Q.comp A - 1) by
      ext x; simp; abel]
    exact (hT (-Q)).add_of_isCompactOperator hQA
  have hATQ : ((A + T).comp Q).IsFredholm := by
    rw [show (A + T).comp Q = (ContinuousLinearMap.id 𝕜 Y - T.comp (-Q)) + (A.comp Q - 1) by
      ext y; simp; abel]
    exact ((isFredholm_id_sub_comp_iff (-Q) T).mp (hT (-Q))).add_of_isCompactOperator hAQ
  have hsub : (A + T).ker ≤ (Q.comp (A + T)).ker :=
    LinearMap.ker_le_ker_comp (A + T).toLinearMap Q.toLinearMap
  have : FiniteDimensional 𝕜 (Q.comp (A + T)).ker := hQAT.finite_ker
  exact .of_finite_ker_coker (A + T)
    (Module.Finite.of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective hsub))
    (hATQ.finite_coker.of_le (LinearMap.range_comp_le_range Q.toLinearMap (A + T).toLinearMap))

/-- Subtracting an inessential operator preserves Fredholmness on Banach spaces. -/
theorem IsFredholm.sub_of_isInessential {A T : X →L[𝕜] Y}
    (hA : A.IsFredholm) (hT : T.IsInessential) : (A - T).IsFredholm := by
  simpa only [sub_eq_add_neg] using hA.add_of_isInessential hT.neg

/-- **Index invariance under inessential perturbations**: adding an inessential operator leaves the
Fredholm index unchanged. -/
theorem index_add_of_isInessential {A T : X →L[𝕜] Y}
    (hA : A.IsFredholm) (hT : T.IsInessential) : (A + T).index = A.index := by
  have hcont : Continuous fun t : ℝ ↦ A + (t : 𝕜) • T :=
    Continuous.add (f := fun _ : ℝ ↦ A) (g := fun t : ℝ ↦ (t : 𝕜) • T) continuous_const
      (Continuous.smul (f := fun t : ℝ ↦ (t : 𝕜)) (g := fun _ : ℝ ↦ T)
        RCLike.continuous_ofReal continuous_const)
  simpa using Continuous.index_eq_of_preconnectedSpace hcont
    (fun t ↦ hA.add_of_isInessential (hT.smul (t : 𝕜))) 1 0

/-- Subtracting an inessential operator leaves the Fredholm index unchanged. -/
theorem index_sub_of_isInessential {A T : X →L[𝕜] Y}
    (hA : A.IsFredholm) (hT : T.IsInessential) : (A - T).index = A.index := by
  simpa only [sub_eq_add_neg] using index_add_of_isInessential hA hT.neg

end InessentialBanach

section InessentialDomainBanach

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Index-zero characterization of `IsInessential` when `X` is a Banach space: `T : X →L[𝕜] Y` is
inessential iff `id_X - S ∘ T` is Fredholm of index `0` for every `S : Y →L[𝕜] X`. -/
theorem isInessential_iff_forall_index_zero (T : X →L[𝕜] Y) :
    T.IsInessential ↔ ∀ S : Y →L[𝕜] X,
      (ContinuousLinearMap.id 𝕜 X - S.comp T).IsFredholm ∧
        ContinuousLinearMap.index (ContinuousLinearMap.id 𝕜 X - S.comp T) = 0 := by
  refine ⟨fun hT S ↦ ⟨hT S, ?_⟩, fun h S ↦ (h S).1⟩
  have hcont : Continuous fun t : ℝ ↦ ContinuousLinearMap.id 𝕜 X - ((t : 𝕜) • S).comp T := by
    simp_rw [smul_comp]
    exact Continuous.sub (f := fun _ : ℝ ↦ ContinuousLinearMap.id 𝕜 X)
      (g := fun t : ℝ ↦ (t : 𝕜) • S.comp T) continuous_const
      (Continuous.smul (f := fun t : ℝ ↦ (t : 𝕜)) (g := fun _ : ℝ ↦ S.comp T)
        RCLike.continuous_ofReal continuous_const)
  simpa using Continuous.index_eq_of_preconnectedSpace hcont (fun t ↦ hT ((t : 𝕜) • S)) 1 0

/-- Every compact operator from a Banach space over `ℝ` or `ℂ` into a normed space is
inessential. -/
theorem _root_.IsCompactOperator.isInessential {T : X →L[𝕜] Y} (hT : IsCompactOperator T) :
    T.IsInessential := fun S ↦ TauCeti.isFredholm_one_sub (hT.clm_comp S)

/-- The sum of two inessential operators from a Banach space `X` to a normed space `Y` is
inessential. -/
theorem IsInessential.add {T₁ T₂ : X →L[𝕜] Y}
    (h₁ : T₁.IsInessential) (h₂ : T₂.IsInessential) : (T₁ + T₂).IsInessential := fun S ↦ by
  rw [show ContinuousLinearMap.id 𝕜 X - S.comp (T₁ + T₂) =
      (ContinuousLinearMap.id 𝕜 X - S.comp T₁) - S.comp T₂ by ext x; simp; abel]
  exact (h₁ S).sub_of_isInessential (h₂.clm_comp S)

/-- The difference of two inessential operators from a Banach space `X` to a normed space `Y` is
inessential. -/
theorem IsInessential.sub {T₁ T₂ : X →L[𝕜] Y}
    (h₁ : T₁.IsInessential) (h₂ : T₂.IsInessential) : (T₁ - T₂).IsInessential := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- The set of inessential operators from a Banach space `X` to a normed space `Y` is closed in the
operator-norm topology. -/
theorem isClosed_setOf_isInessential : IsClosed {T : X →L[𝕜] Y | T.IsInessential} := by
  refine isClosed_of_closure_subset fun T hT S ↦ ?_
  have hS_pos : 0 < ‖S‖ + 1 := by positivity
  obtain ⟨T₀, hT₀_in, hdist⟩ :=
    Metric.mem_closure_iff.mp hT (1 / (‖S‖ + 1)) (div_pos zero_lt_one hS_pos)
  rw [dist_eq_norm] at hdist
  have hsmall : ‖S.comp (T - T₀)‖ < 1 :=
    (opNorm_comp_le S (T - T₀)).trans_lt <| (mul_le_mul_of_nonneg_right (by linarith)
      (norm_nonneg _)).trans_lt <| (mul_lt_mul_of_pos_left hdist hS_pos).trans_eq (by field_simp)
  let e : X ≃L[𝕜] X := ContinuousLinearEquiv.ofUnit (Units.oneSub (S.comp (T - T₀)) hsmall)
  have he : (e : X →L[𝕜] X) = ContinuousLinearMap.id 𝕜 X - S.comp (T - T₀) := rfl
  have hrw : ContinuousLinearMap.id 𝕜 X - S.comp T =
      (e : X →L[𝕜] X).comp
        (ContinuousLinearMap.id 𝕜 X - ((e.symm : X →L[𝕜] X).comp S).comp T₀) := by
    ext x
    simp only [sub_apply, comp_apply, id_apply, map_sub, ContinuousLinearEquiv.coe_coe,
      e.apply_symm_apply]
    rw [show e x = x - S ((T - T₀) x) from DFunLike.congr_fun he x]
    simp [map_sub]; abel
  rw [hrw]
  exact (hT₀_in ((e.symm : X →L[𝕜] X).comp S)).equiv_comp e

end InessentialDomainBanach

section InessentialProd

/-- A $2 \times 2$ block operator `(X₁ × X₂) →L[𝕜] (Y₁ × Y₂)` between finite products of Banach
spaces is inessential iff all four of its block entries are inessential. -/
theorem isInessential_prod_iff {𝕜 X₁ X₂ Y₁ Y₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂] [CompleteSpace X₂]
    [NormedAddCommGroup Y₁] [NormedSpace 𝕜 Y₁] [CompleteSpace Y₁]
    [NormedAddCommGroup Y₂] [NormedSpace 𝕜 Y₂] [CompleteSpace Y₂]
    (T : (X₁ × X₂) →L[𝕜] (Y₁ × Y₂)) :
    T.IsInessential ↔
      ((fst 𝕜 Y₁ Y₂).comp (T.comp (inl 𝕜 X₁ X₂))).IsInessential ∧
      ((fst 𝕜 Y₁ Y₂).comp (T.comp (inr 𝕜 X₁ X₂))).IsInessential ∧
      ((snd 𝕜 Y₁ Y₂).comp (T.comp (inl 𝕜 X₁ X₂))).IsInessential ∧
      ((snd 𝕜 Y₁ Y₂).comp (T.comp (inr 𝕜 X₁ X₂))).IsInessential := by
  refine ⟨fun hT ↦ ⟨(hT.comp_clm _).clm_comp _, (hT.comp_clm _).clm_comp _,
      (hT.comp_clm _).clm_comp _, (hT.comp_clm _).clm_comp _⟩,
    fun ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩ ↦ ?_⟩
  have hdecomp : T =
      ((inl 𝕜 Y₁ Y₂).comp (((fst 𝕜 Y₁ Y₂).comp (T.comp (inl 𝕜 X₁ X₂))).comp (fst 𝕜 X₁ X₂)) +
        (inl 𝕜 Y₁ Y₂).comp (((fst 𝕜 Y₁ Y₂).comp (T.comp (inr 𝕜 X₁ X₂))).comp (snd 𝕜 X₁ X₂))) +
      ((inr 𝕜 Y₁ Y₂).comp (((snd 𝕜 Y₁ Y₂).comp (T.comp (inl 𝕜 X₁ X₂))).comp (fst 𝕜 X₁ X₂)) +
        (inr 𝕜 Y₁ Y₂).comp (((snd 𝕜 Y₁ Y₂).comp (T.comp (inr 𝕜 X₁ X₂))).comp (snd 𝕜 X₁ X₂))) := by
    refine ContinuousLinearMap.ext fun ⟨x₁, x₂⟩ ↦ ?_
    have hT : T (x₁, x₂) = T (x₁, 0) + T (0, x₂) := by
      conv_lhs => rw [show (x₁, x₂) = (x₁, (0 : X₂)) + ((0 : X₁), x₂) by ext <;> simp]
      exact T.map_add _ _
    ext <;> simp [hT, inl_apply, inr_apply]
  rw [hdecomp]
  exact (((h₁₁.comp_clm _).clm_comp _).add ((h₁₂.comp_clm _).clm_comp _)).add
    (((h₂₁.comp_clm _).clm_comp _).add ((h₂₂.comp_clm _).clm_comp _))

end InessentialProd

section InessentialWitnesses

/-- Positive non-vacuity witness: on `ℓ^2(ℕ, 𝕜)`, the zero operator is inessential. -/
theorem isInessential_zero_l2 (𝕜 : Type*) [RCLike 𝕜] :
    (0 : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2).IsInessential :=
  isInessential_zero

/-- Negative non-vacuity witness: on the infinite-dimensional space `ℓ^2(ℕ, 𝕜)`, the identity
operator is not inessential. -/
theorem not_isInessential_id_l2 (𝕜 : Type*) [RCLike 𝕜] :
    ¬ (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)).IsInessential := by
  intro hid
  have hfred := hid (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2))
  rw [show ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) -
      (ContinuousLinearMap.id 𝕜 _).comp (ContinuousLinearMap.id 𝕜 _) = 0 by ext x; simp] at hfred
  have hker := hfred.finite_ker
  change FiniteDimensional 𝕜 (LinearMap.ker (0 : lp (fun _ : ℕ ↦ 𝕜) 2 →ₗ[𝕜] _)) at hker
  rw [LinearMap.ker_zero] at hker
  have hli : LinearIndependent 𝕜 (fun n : ℕ ↦ (⟨lp.single 2 n (1 : 𝕜), trivial⟩ :
      (⊤ : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)))) :=
    LinearIndependent.of_comp (⊤ : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)).subtype
      (lp.linearIndependent_single_one (ι := ℕ) (p := 2) (𝕜 := 𝕜))
  exact Infinite.not_finite hli.finite

end InessentialWitnesses

end

end ContinuousLinearMap
