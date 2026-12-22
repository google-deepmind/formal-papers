module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import PaperLib.Analysis.LocallyConvex.ConeSeparation
import PaperLib.Topology.ContinuousMap.ExtremePoints
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.Normed.Module.HahnBanach.Basic
import TauCeti.Analysis.Normed.Module.HahnBanach.Nonarchimedean
import TauCeti.Analysis.Normed.Module.WeakDual.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Compact-Operator Embedding into Continuous Functions and Nontrivial Ruess--Stegall Theorem

This module constructs the canonical isometric weak*-continuous representation of the space of
compact linear operators `compactOperator (RingHom.id ℝ) X Y` into `C(K₀, ℝ)`, where
`K₀ = B_{X**} × B_{Y*}` is the product of the closed dual unit balls equipped with the weak*
topologies, and uses it to prove the Ruess--Stegall extreme-point characterization when both `X`
and `Y` are nontrivial real normed spaces:

1. **Weak-star compact Hausdorff product and isometric embedding**:
   `ContinuousLinearMap.compactOperatorDualUnitBallProd X Y` is the compact Hausdorff product
   `K₀ = B_{X**} × B_{Y*}` in `(WeakDual ℝ (StrongDual ℝ X)) × (WeakDual ℝ Y)`, and
   `ContinuousLinearMap.compactOperatorCMapEmbedding X Y` embeds
   `↥(compactOperator (RingHom.id ℝ) X Y)` linearly and isometrically into `C(↥K₀, ℝ)` via
   `S ↦ (⟨(u, v), _⟩ ↦ u (v ∘ S))`.
2. **Forward characterization (`⊆`)**: for nontrivial real normed spaces `X` and `Y`, any extreme
   point `f` of the dual unit ball of `K(X, Y)` extends to an extreme face in `B_{C(K₀, ℝ)*}`
   whose Krein--Milman extreme point has Arens--Kelley form `σ • eval p`; testing on rank-one
   operators proves that the induced factors belong to `ext B_{X**}` and `ext B_{Y*}`.
3. **Converse (`⊇`, measure-free via open half-space slices)**: any elementary functional
   `S ↦ x₀** (y₀* ∘ S)` with `x₀** ∈ ext B_{X**}` and `y₀* ∈ ext B_{Y*}` is proved extreme by a
   direct weak* cutoff-vanishing argument using open half-space slices at extreme points
   (`IsCompact.exists_strongDual_slice_subset`), Hahn--Banach separation
   in `WeakDual`, and Urysohn bump partitions around `(±x₀**, ±y₀*)`.

## Main declarations

* `ContinuousLinearMap.compactOperatorDualUnitBallProd`,
  `ContinuousLinearMap.compactOperatorDualUnitBallProd_def`,
  `ContinuousLinearMap.mem_compactOperatorDualUnitBallProd`,
  `ContinuousLinearMap.compactOperatorDualUnitBallProd_nonempty`,
  `ContinuousLinearMap.isCompact_compactOperatorDualUnitBallProd`,
  `ContinuousLinearMap.instCompactSpaceCompactOperatorDualUnitBallProd`: weak-star compact product
  `B_{X**} × B_{Y*}`.
* `ContinuousLinearMap.compactOperatorCMapEmbedding`,
  `ContinuousLinearMap.compactOperatorCMapEmbedding_def`,
  `ContinuousLinearMap.compactOperatorCMapEmbedding_apply`: linear isometric embedding of compact
  operators into `C(↥(compactOperatorDualUnitBallProd X Y), ℝ)`.
* `ContinuousLinearMap.ruess_stegall_extremePoints_compactOperator_dual_of_nontrivial`:
  Ruess--Stegall characterization of extreme points of the dual closed unit ball of compact
  operators for nontrivial real normed spaces `X` and `Y` under standard Lean axioms.

## References

* Arpita Mal, *An approximation problem in the space of bounded operators*, arXiv:2203.10266
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Metric Set Filter Topology
open scoped Pointwise

namespace ContinuousLinearMap

/-! ### 1. Weak-star compact product and linear isometric embedding into $C(K_0, \mathbb{R})$ -/

section Embedding

variable (X Y : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Product `B_{X**} × B_{Y*}` of the closed unit balls in `WeakDual ℝ (StrongDual ℝ X)` and
`WeakDual ℝ Y`, forming a nonempty compact Hausdorff space under the product weak-star topology. -/
noncomputable def compactOperatorDualUnitBallProd :
    Set (WeakDual ℝ (StrongDual ℝ X) × WeakDual ℝ Y) :=
  (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1) ×ˢ
    (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ Y) 1)

/-- Definitional equality for `ContinuousLinearMap.compactOperatorDualUnitBallProd`. -/
theorem compactOperatorDualUnitBallProd_def :
    compactOperatorDualUnitBallProd X Y =
      (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1) ×ˢ
        (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ Y) 1) := by
  rfl

/-- Membership characterization for `ContinuousLinearMap.compactOperatorDualUnitBallProd`. -/
@[simp, grind =]
theorem mem_compactOperatorDualUnitBallProd
    (p : WeakDual ℝ (StrongDual ℝ X) × WeakDual ℝ Y) :
    p ∈ compactOperatorDualUnitBallProd X Y ↔
      ‖WeakDual.toStrongDual p.1‖ ≤ 1 ∧ ‖WeakDual.toStrongDual p.2‖ ≤ 1 := by
  simp only [compactOperatorDualUnitBallProd_def, Set.mem_prod, Set.mem_preimage,
    Metric.mem_closedBall, dist_zero_right]

/-- `ContinuousLinearMap.compactOperatorDualUnitBallProd` is nonempty (contains `(0, 0)`). -/
theorem compactOperatorDualUnitBallProd_nonempty :
    (compactOperatorDualUnitBallProd X Y).Nonempty :=
  ⟨(0, 0), (mem_compactOperatorDualUnitBallProd X Y (0, 0)).mpr ⟨by simp, by simp⟩⟩

/-- `ContinuousLinearMap.compactOperatorDualUnitBallProd` is compact in the product weak-star
topology by Banach--Alaoglu. -/
theorem isCompact_compactOperatorDualUnitBallProd :
    IsCompact (compactOperatorDualUnitBallProd X Y) :=
  (WeakDual.isCompact_closedBall 0 1).prod (WeakDual.isCompact_closedBall 0 1)

/-- `CompactSpace` instance on `↥(ContinuousLinearMap.compactOperatorDualUnitBallProd X Y)`. -/
instance instCompactSpaceCompactOperatorDualUnitBallProd :
    CompactSpace ↥(compactOperatorDualUnitBallProd X Y) :=
  isCompact_iff_compactSpace.mp (isCompact_compactOperatorDualUnitBallProd X Y)

private lemma continuous_compactOperatorCMapEmbedding_toFun
    (S : ↥(compactOperator (RingHom.id ℝ) X Y)) :
    Continuous (fun p : ↥(compactOperatorDualUnitBallProd X Y) ↦
      WeakDual.toStrongDual p.val.1 ((WeakDual.toStrongDual p.val.2).comp S.val)) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨M, hM_comp, hM_sub⟩ := S.property.image_closedBall_subset_compact 1
  obtain ⟨F, hF_cov⟩ := hM_comp.elim_finite_subcover_image (fun y _ ↦ Metric.isOpen_ball)
    fun y hy ↦ Set.mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball_self (by positivity : 0 < ε / 12)⟩
  let u₀ := p₀.val.1
  let v₀ := p₀.val.2
  let U₁ : Set ↥(compactOperatorDualUnitBallProd X Y) :=
    {p | |p.val.1 ((WeakDual.toStrongDual v₀).comp S.val) -
        u₀ ((WeakDual.toStrongDual v₀).comp S.val)| < ε / 2}
  let U₂ : Set ↥(compactOperatorDualUnitBallProd X Y) :=
    ⋂ y ∈ F, {p | |p.val.2 y - v₀ y| < ε / 4}
  have hU₁ : IsOpen U₁ := isOpen_lt
    ((WeakDual.continuous_eval (continuous_fst.comp continuous_subtypeVal) _).sub
      continuous_const).abs continuous_const
  have hU₂ : IsOpen U₂ := hF_cov.2.1.isOpen_biInter fun y _ ↦ isOpen_lt
    ((WeakDual.continuous_eval (continuous_snd.comp continuous_subtypeVal) y).sub
      continuous_const).abs continuous_const
  refine Filter.mem_of_superset ((hU₁.inter hU₂).mem_nhds ⟨by simp [U₁, u₀, hε],
    Set.mem_iInter₂.mpr fun y _ ↦ by simpa [v₀] using show (0 : ℝ) < ε / 4 by positivity⟩) ?_
  intro p hp
  change dist _ _ < ε
  rw [Real.dist_eq]
  have hp_mem := (mem_compactOperatorDualUnitBallProd X Y p.val).mp p.property
  have hp₀_mem := (mem_compactOperatorDualUnitBallProd X Y p₀.val).mp p₀.property
  let dv := WeakDual.toStrongDual p.val.2 - WeakDual.toStrongDual v₀
  have hdv_norm : ‖dv‖ ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add hp_mem.2 hp₀_mem.2).trans_eq (by norm_num))
  have hcomp_bound : ‖dv.comp S.val‖ ≤ 5 / 12 * ε := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    by_cases hx0 : ‖x‖ = 0
    · have h1 := S.val.le_opNorm x
      have h2 := dv.le_opNorm (S.val x)
      rw [hx0, mul_zero] at h1
      rw [le_antisymm h1 (norm_nonneg _), mul_zero] at h2
      rw [ContinuousLinearMap.comp_apply, le_antisymm h2 (norm_nonneg _), hx0, mul_zero]
    · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
      let x' : X := ‖x‖⁻¹ • x
      have hx'_norm : ‖x'‖ = 1 := by
        simp [x', norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
          inv_mul_cancel₀ hx_pos.ne']
      obtain ⟨y, hyF, hy_ball⟩ := Set.mem_iUnion₂.mp
        (hF_cov.2.2 (hM_sub ⟨x', mem_closedBall_zero_iff.mpr hx'_norm.le, rfl⟩))
      have hy_dist : ‖S.val x' - y‖ < ε / 12 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
      have hpU₂ : |p.val.2 y - v₀ y| < ε / 4 := Set.mem_iInter₂.mp hp.2 y hyF
      have hdv_x' : ‖dv (S.val x')‖ ≤ 5 / 12 * ε := by
        rw [Real.norm_eq_abs]
        calc |dv (S.val x')| = |dv (S.val x' - y) + dv y| := by
              congr 1; rw [← map_add, sub_add_cancel]
          _ ≤ |dv (S.val x' - y)| + |dv y| := abs_add_le _ _
          _ ≤ ‖dv‖ * ‖S.val x' - y‖ + |p.val.2 y - v₀ y| :=
            add_le_add (dv.le_opNorm _) (by simp [dv])
          _ ≤ 2 * (ε / 12) + ε / 4 :=
            add_le_add (mul_le_mul hdv_norm hy_dist.le (norm_nonneg _) (by positivity)) hpU₂.le
          _ = 5 / 12 * ε := by ring
      have hscale : (dv.comp S.val) x = ‖x‖ * (dv.comp S.val) x' := by
        simp only [ContinuousLinearMap.comp_apply, x', map_smul, smul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ hx_pos.ne', one_mul]
      rw [hscale, norm_mul, Real.norm_of_nonneg hx_pos.le, mul_comm]
      exact mul_le_mul_of_nonneg_right hdv_x' hx_pos.le
  have hsplit :
      WeakDual.toStrongDual p.val.1 ((WeakDual.toStrongDual p.val.2).comp S.val) -
        WeakDual.toStrongDual p₀.val.1 ((WeakDual.toStrongDual p₀.val.2).comp S.val) =
        WeakDual.toStrongDual p.val.1 (dv.comp S.val) +
          (p.val.1 ((WeakDual.toStrongDual v₀).comp S.val) -
            u₀ ((WeakDual.toStrongDual v₀).comp S.val)) := by
    rw [ContinuousLinearMap.sub_comp, map_sub]
    simp only [WeakDual.toStrongDual_apply, u₀, v₀]; ring
  have hterm1 : |WeakDual.toStrongDual p.val.1 (dv.comp S.val)| ≤ 5 / 12 * ε :=
    ((WeakDual.toStrongDual p.val.1).le_opNorm _).trans
      ((mul_le_mul hp_mem.1 hcomp_bound (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  rw [hsplit]
  have htri := (abs_add_le _ _).trans_lt (add_lt_add_of_le_of_lt hterm1 hp.1)
  linarith

private lemma isCompactOperator_smulRight_real
    (xStar : StrongDual ℝ X) (y : Y) : IsCompactOperator (xStar.smulRight y) := by
  have hle : LinearMap.range ((xStar.smulRight y : X →L[ℝ] Y) : X →ₗ[ℝ] Y) ≤
      Submodule.span ℝ ({y} : Set Y) := by
    rintro _ ⟨x, rfl⟩; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton y))
  have : FiniteDimensional ℝ (LinearMap.range ((xStar.smulRight y : X →L[ℝ] Y) : X →ₗ[ℝ] Y)) :=
    Submodule.finiteDimensional_of_le hle
  exact LinearMap.HasFiniteRange.isCompactOperator (Module.Finite.iff_fg.mp this)

private noncomputable def rankOneCompact
    (xStar : StrongDual ℝ X) (y : Y) : ↥(compactOperator (RingHom.id ℝ) X Y) :=
  ⟨xStar.smulRight y, isCompactOperator_smulRight_real X Y xStar y⟩

private lemma comp_rankOneCompact
    (yStar : StrongDual ℝ Y) (xStar : StrongDual ℝ X) (y : Y) :
    yStar.comp (rankOneCompact X Y xStar y).val = yStar y • xStar := by
  ext x; simp [rankOneCompact, mul_comm]

private lemma norm_rankOneCompact_le
    (xStar : StrongDual ℝ X) (y : Y) :
    ‖rankOneCompact X Y xStar y‖ ≤ ‖xStar‖ * ‖y‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ by
    simpa [rankOneCompact, norm_smul, Real.norm_eq_abs, mul_assoc, mul_comm ‖y‖ ‖x‖] using
      mul_le_mul_of_nonneg_right (xStar.le_opNorm x) (norm_nonneg y)

/-- Canonical linear isometric embedding of `↥(compactOperator (RingHom.id ℝ) X Y)` into
`C(↥(compactOperatorDualUnitBallProd X Y), ℝ)`, sending `S` to `⟨(u, v), _⟩ ↦ u (v ∘ S)`. -/
noncomputable def compactOperatorCMapEmbedding :
    ↥(compactOperator (RingHom.id ℝ) X Y) →ₗᵢ[ℝ]
      C(↥(compactOperatorDualUnitBallProd X Y), ℝ) where
  toFun S :=
    ⟨fun p ↦ WeakDual.toStrongDual p.val.1 ((WeakDual.toStrongDual p.val.2).comp S.val),
      continuous_compactOperatorCMapEmbedding_toFun X Y S⟩
  map_add' S T := by ext p; simp [ContinuousLinearMap.comp_add]
  map_smul' c S := by ext p; simp
  norm_map' S := by
    let ΦS : C(↥(compactOperatorDualUnitBallProd X Y), ℝ) :=
      ⟨fun p ↦ WeakDual.toStrongDual p.val.1 ((WeakDual.toStrongDual p.val.2).comp S.val),
        continuous_compactOperatorCMapEmbedding_toFun X Y S⟩
    refine le_antisymm ?_ ?_
    · rw [ContinuousMap.norm_le _ (norm_nonneg S)]
      intro p
      have hp := (mem_compactOperatorDualUnitBallProd X Y p.val).mp p.property
      calc ‖WeakDual.toStrongDual p.val.1 ((WeakDual.toStrongDual p.val.2).comp S.val)‖
          ≤ ‖WeakDual.toStrongDual p.val.1‖ * ‖(WeakDual.toStrongDual p.val.2).comp S.val‖ :=
            (WeakDual.toStrongDual p.val.1).le_opNorm _
        _ ≤ 1 * (‖WeakDual.toStrongDual p.val.2‖ * ‖S.val‖) :=
            mul_le_mul hp.1 ((WeakDual.toStrongDual p.val.2).opNorm_comp_le S.val)
              (norm_nonneg _) zero_le_one
        _ ≤ 1 * (1 * ‖S‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp.2 (norm_nonneg _)) zero_le_one
        _ = ‖S‖ := by ring
    · change ‖S.val‖ ≤ ‖ΦS‖
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ΦS) fun x ↦ ?_
      by_cases hx0 : ‖x‖ = 0
      · have hle := S.val.le_opNorm x
        rw [hx0, mul_zero] at hle
        rw [le_antisymm hle (norm_nonneg _), hx0, mul_zero]
      · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
        let x' : X := ‖x‖⁻¹ • x
        have hx'_norm : ‖x'‖ = 1 := by
          simp [x', norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
            inv_mul_cancel₀ hx_pos.ne']
        obtain ⟨yStar, hyStar_norm, hyStar_val⟩ := exists_dual_vector'' ℝ (S.val x')
        let u : WeakDual ℝ (StrongDual ℝ X) :=
          StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℝ X x')
        let v : WeakDual ℝ Y := StrongDual.toWeakDual yStar
        have hu_norm : ‖WeakDual.toStrongDual u‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦
            (g.le_opNorm x').trans_eq (by rw [hx'_norm, mul_one, one_mul])
        have hv_norm : ‖WeakDual.toStrongDual v‖ ≤ 1 := by simpa [v] using hyStar_norm
        let p : ↥(compactOperatorDualUnitBallProd X Y) :=
          ⟨(u, v), (mem_compactOperatorDualUnitBallProd X Y (u, v)).mpr ⟨hu_norm, hv_norm⟩⟩
        have hle_x' : ‖S.val x'‖ ≤ ‖ΦS‖ := by
          have hval : ΦS p = ‖S.val x'‖ := hyStar_val
          rw [← hval]
          exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact ΦS.norm_coe_le_norm p)
        have hSx_eq : S.val x = ‖x‖ • S.val x' := by
          simp only [x', map_smul, smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
        rw [hSx_eq, norm_smul, Real.norm_of_nonneg hx_pos.le, mul_comm]
        exact mul_le_mul_of_nonneg_right hle_x' hx_pos.le

/-- Definitional equality for `ContinuousLinearMap.compactOperatorCMapEmbedding`. -/
theorem compactOperatorCMapEmbedding_def (S : ↥(compactOperator (RingHom.id ℝ) X Y)) :
    (compactOperatorCMapEmbedding X Y S :
      ↥(compactOperatorDualUnitBallProd X Y) → ℝ) =
      fun p ↦ WeakDual.toStrongDual p.val.1 ((WeakDual.toStrongDual p.val.2).comp S.val) := by
  rfl

/-- Evaluation formula for `ContinuousLinearMap.compactOperatorCMapEmbedding`. -/
@[simp, grind =]
theorem compactOperatorCMapEmbedding_apply
    (S : ↥(compactOperator (RingHom.id ℝ) X Y))
    (p : ↥(compactOperatorDualUnitBallProd X Y)) :
    compactOperatorCMapEmbedding X Y S p =
      WeakDual.toStrongDual p.val.1 ((WeakDual.toStrongDual p.val.2).comp S.val) := by
  rfl

end Embedding

/-! ### 2. Private helpers for norming approximations and Milman cutoff vanishing -/

section Helpers

private lemma nontrivial_strongDual_of_nontrivial
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    Nontrivial (StrongDual ℝ E) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  obtain ⟨g, hg_norm, _⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx)
  exact ⟨⟨g, 0, fun h0 ↦ by simp [h0] at hg_norm⟩⟩

private lemma nontrivial_compactOperator_of_nontrivial
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Nontrivial Y] :
    Nontrivial ↥(compactOperator (RingHom.id ℝ) X Y) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  obtain ⟨y, hy⟩ := exists_ne (0 : Y)
  obtain ⟨xStar, _, hxStar_val⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx)
  refine ⟨⟨rankOneCompact X Y xStar y, 0, fun h0 ↦ ?_⟩⟩
  have hval := congrArg (fun S : ↥(compactOperator (RingHom.id ℝ) X Y) ↦ S.val x) h0
  simp only [rankOneCompact, ContinuousLinearMap.smulRight_apply, hxStar_val,
    ZeroMemClass.coe_zero, zero_apply, smul_eq_zero] at hval
  exact hval.elim (norm_ne_zero_iff.mpr hx) hy

private lemma norm_eq_one_of_mem_extremePoints_closedBall_one
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F]
    {z : F} (hz : z ∈ (Metric.closedBall (0 : F) 1).extremePoints ℝ) :
    ‖z‖ = 1 := by
  refine le_antisymm (mem_closedBall_zero_iff.mp hz.1) ?_
  by_contra! hz_lt
  obtain ⟨g, hg⟩ := exists_ne (0 : F)
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  let h : F := ((1 - ‖z‖) / ‖g‖) • g
  have hh_norm : ‖h‖ = 1 - ‖z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hg_pos.le),
      div_mul_cancel₀ _ hg_pos.ne']
  have hz_sub : z - h ∈ Metric.closedBall (0 : F) 1 := by
    rw [mem_closedBall_zero_iff]
    exact (norm_sub_le _ _).trans_eq (by rw [hh_norm]; ring)
  have hz_add : z + h ∈ Metric.closedBall (0 : F) 1 := by
    rw [mem_closedBall_zero_iff]
    exact (norm_add_le _ _).trans_eq (by rw [hh_norm]; ring)
  have hseg : z ∈ openSegment ℝ (z - h) (z + h) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by rw [smul_sub, smul_add]; module⟩
  have hh0 : h = 0 := sub_eq_self.mp (hz.2 hz_sub hz_add hseg)
  rw [hh0, norm_zero] at hh_norm
  linarith

private lemma exists_closedBall_apply_gt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : StrongDual ℝ E} (hφ : ‖φ‖ = 1) {r : ℝ} (hr : r < 1) :
    ∃ x : E, ‖x‖ ≤ 1 ∧ r < φ x := by
  let r' : ℝ := max r 0
  have hr'_lt : r' < 1 := max_lt hr zero_lt_one
  by_contra! hall
  have hnorm_le : ‖φ‖ ≤ r' := by
    refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right r 0) fun x ↦ ?_
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let u : E := ‖x‖⁻¹ • x
      have hu_norm : ‖u‖ = 1 := by
        simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
          inv_mul_cancel₀ hx_pos.ne']
      have hpos : φ u ≤ r' := (hall u hu_norm.le).trans (le_max_left r 0)
      have hneg : -φ u ≤ r' := by
        have h1 := hall (-u) (by simpa [norm_neg] using hu_norm.le)
        rw [map_neg] at h1
        exact h1.trans (le_max_left r 0)
      have hscale : φ x = ‖x‖ * φ u := by
        simp only [u, map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hx_pos.ne', one_mul]
      rw [Real.norm_eq_abs, hscale, abs_mul, abs_of_nonneg hx_pos.le, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, hpos⟩) hx_pos.le
  linarith

private noncomputable def mulLeftCMapCLM
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (Λ : StrongDual ℝ C(K, ℝ)) (m : C(K, ℝ)) : StrongDual ℝ C(K, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ Λ (m * g)
      map_add' := fun g₁ g₂ ↦ by rw [mul_add, map_add]
      map_smul' := fun c g ↦ by
        change Λ (m * (c • g)) = c * Λ (m * g)
        rw [mul_smul_comm, map_smul, smul_eq_mul] }
    (‖Λ‖ * ‖m‖)
    fun g ↦ (Λ.le_opNorm _).trans <| by
      calc
        ‖Λ‖ * ‖m * g‖ ≤ ‖Λ‖ * (‖m‖ * ‖g‖) :=
          mul_le_mul_of_nonneg_left (norm_mul_le m g) (norm_nonneg Λ)
        _ = ‖Λ‖ * ‖m‖ * ‖g‖ := (mul_assoc _ _ _).symm

@[simp]
private lemma mulLeftCMapCLM_apply
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (Λ : StrongDual ℝ C(K, ℝ)) (m g : C(K, ℝ)) :
    mulLeftCMapCLM Λ m g = Λ (m * g) :=
  rfl

private lemma mulLeftCMapCLM_add_one_sub
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (Λ : StrongDual ℝ C(K, ℝ)) (m : C(K, ℝ)) :
    mulLeftCMapCLM Λ m + mulLeftCMapCLM Λ (1 - m) = Λ := by
  ext g
  simp only [add_apply, mulLeftCMapCLM_apply, ← map_add, ← add_mul, add_sub_cancel, one_mul]

private lemma opNorm_mulLeft_le_of_nonneg_le_one
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (Λ : StrongDual ℝ C(K, ℝ)) {m : C(K, ℝ)} (hm : ∀ p, m p ∈ Set.Icc (0 : ℝ) 1) :
    ‖mulLeftCMapCLM Λ m‖ ≤ ‖Λ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Λ) fun g ↦ ?_
  have hmg : ‖m * g‖ ≤ ‖g‖ := by
    rw [ContinuousMap.norm_le _ (norm_nonneg g)]
    intro p
    change |m p * g p| ≤ ‖g‖
    rw [abs_mul, abs_of_nonneg (hm p).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hm p).2).trans (g.norm_coe_le_norm p)
  exact (Λ.le_opNorm (m * g)).trans (mul_le_mul_of_nonneg_left hmg (norm_nonneg Λ))

private lemma opNorm_mulLeft_add_one_sub_le
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (Λ : StrongDual ℝ C(K, ℝ)) {m : C(K, ℝ)} (hm : ∀ p, m p ∈ Set.Icc (0 : ℝ) 1) :
    ‖mulLeftCMapCLM Λ m‖ + ‖mulLeftCMapCLM Λ (1 - m)‖ ≤ ‖Λ‖ := by
  let Λ₁ := mulLeftCMapCLM Λ m
  let Λ₂ := mulLeftCMapCLM Λ (1 - m)
  have hm' : ∀ p, (1 - m) p ∈ Set.Icc (0 : ℝ) 1 := fun p ↦
    ⟨sub_nonneg.mpr (hm p).2, sub_le_self 1 (hm p).1⟩
  by_cases h1 : ‖Λ₁‖ = 0
  · rw [h1, zero_add]
    exact opNorm_mulLeft_le_of_nonneg_le_one Λ hm'
  · by_cases h2 : ‖Λ₂‖ = 0
    · rw [h2, add_zero]
      exact opNorm_mulLeft_le_of_nonneg_le_one Λ hm
    · have h1_pos : 0 < ‖Λ₁‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp h1)
      have h2_pos : 0 < ‖Λ₂‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp h2)
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      have hex : ∀ (μ : StrongDual ℝ C(K, ℝ)), 0 < ‖μ‖ →
          ∃ g : C(K, ℝ), ‖g‖ ≤ 1 ∧ ‖μ‖ - ε / 2 < μ g := fun μ hμ ↦ by
        obtain ⟨g, hg_norm, hg_val⟩ := exists_closedBall_apply_gt
          (φ := ‖μ‖⁻¹ • μ) (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ.le),
            inv_mul_cancel₀ hμ.ne']) (r := 1 - ε / (2 * ‖μ‖)) (sub_lt_self 1 (by positivity))
        refine ⟨g, hg_norm, ?_⟩
        simp only [smul_apply, smul_eq_mul] at hg_val
        have hmul := mul_lt_mul_of_pos_left hg_val hμ
        rw [← mul_assoc, mul_inv_cancel₀ hμ.ne', one_mul] at hmul
        have hsub : ‖μ‖ * (1 - ε / (2 * ‖μ‖)) = ‖μ‖ - ε / 2 := by field_simp [hμ.ne']
        linarith
      obtain ⟨g₁, hg₁_norm, hg₁_val⟩ := hex Λ₁ h1_pos
      obtain ⟨g₂, hg₂_norm, hg₂_val⟩ := hex Λ₂ h2_pos
      have hcomb_norm : ‖m * g₁ + (1 - m) * g₂‖ ≤ 1 :=
        (ContinuousMap.norm_le _ zero_le_one).mpr fun p ↦ by
          change |m p * g₁ p + (1 - m p) * g₂ p| ≤ 1
          have hg₁_p : |g₁ p| ≤ 1 := (g₁.norm_coe_le_norm p).trans hg₁_norm
          have hg₂_p : |g₂ p| ≤ 1 := (g₂.norm_coe_le_norm p).trans hg₂_norm
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (hm p).1, abs_of_nonneg (sub_nonneg.mpr (hm p).2)]
          nlinarith [(hm p).1, (hm p).2]
      have hcomb_le : Λ₁ g₁ + Λ₂ g₂ ≤ ‖Λ‖ := by
        have hEq : Λ₁ g₁ + Λ₂ g₂ = Λ (m * g₁ + (1 - m) * g₂) := by
          simp only [Λ₁, Λ₂, mulLeftCMapCLM_apply, map_add]
        rw [hEq]
        have h1 : |Λ (m * g₁ + (1 - m) * g₂)| ≤ ‖Λ‖ * ‖m * g₁ + (1 - m) * g₂‖ := by
          rw [← Real.norm_eq_abs]; exact Λ.le_opNorm _
        exact (le_abs_self _).trans (h1.trans (mul_le_of_le_one_right (norm_nonneg Λ) hcomb_norm))
      linarith

private lemma weakDual_mem_closure_convexHull_sdiff_of_cutoff
    {X Y E : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Λ : StrongDual ℝ C(↥(compactOperatorDualUnitBallProd X Y), ℝ))
    (π : C(↥(compactOperatorDualUnitBallProd X Y),
      ↥(WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1)))
    (W : Set (WeakDual ℝ E))
    (ψ : C(↥(WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1), ℝ))
    (hψ_vanish : ∀ v : ↥(WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1),
      (v : WeakDual ℝ E) ∈ W ∪ -W → ψ v = 0)
    (L_op : E →L[ℝ] C(↥(compactOperatorDualUnitBallProd X Y), ℝ))
    (hL_bound : ∀ (e : E) (p : ↥(compactOperatorDualUnitBallProd X Y)), |L_op e p| ≤ |(π p).val e|)
    {A_W : Set (WeakDual ℝ E)}
    (hA_eq : A_W = (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1) \ (W ∪ -W))
    (hAW_neg : ∀ w ∈ A_W, -w ∈ A_W)
    (hzero_CW : (0 : WeakDual ℝ E) ∈ closure (convexHull ℝ A_W))
    (hr₁_pos : 0 < ‖mulLeftCMapCLM Λ (ψ.comp π)‖) :
    ‖mulLeftCMapCLM Λ (ψ.comp π)‖⁻¹ •
        StrongDual.toWeakDual ((mulLeftCMapCLM Λ (ψ.comp π)).comp L_op) ∈
      closure (convexHull ℝ A_W) := by
  let m : C(↥(compactOperatorDualUnitBallProd X Y), ℝ) := ψ.comp π
  let Λ₁ := mulLeftCMapCLM Λ m
  let r₁ := ‖Λ₁‖
  let z : WeakDual ℝ E := r₁⁻¹ • StrongDual.toWeakDual (Λ₁.comp L_op)
  let C_W : Set (WeakDual ℝ E) := closure (convexHull ℝ A_W)
  have hCW_conv : Convex ℝ C_W := (convex_convexHull ℝ A_W).closure
  by_contra hz_not
  obtain ⟨l, t, hlt_z, hlt_CW⟩ :=
    geometric_hahn_banach_point_closed hCW_conv isClosed_closure hz_not
  obtain ⟨e, he_eval⟩ := WeakDual.exists_forall_apply_eq_apply l
  have ht_neg : t < 0 := by
    have h0 := hlt_CW 0 hzero_CW
    rw [he_eval 0] at h0
    exact h0
  let M : ℝ := -t
  have hM_pos : 0 < M := neg_pos.mpr ht_neg
  have hAW_bound : ∀ w ∈ A_W, |w e| ≤ M := fun w hw ↦ by
    have hw_gt : t < w e := by
      have h1 := hlt_CW w (subset_closure (subset_convexHull ℝ A_W hw))
      rwa [he_eval w] at h1
    have hnw_gt : t < (-w) e := by
      have h1 := hlt_CW (-w) (subset_closure (subset_convexHull ℝ A_W (hAW_neg w hw)))
      rwa [he_eval (-w)] at h1
    have hnw_eq : (-w) e = -(w e) := rfl
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let h : C(↥(compactOperatorDualUnitBallProd X Y), ℝ) :=
    ⟨fun p ↦ max (-M) (min M (L_op e p)),
      continuous_const.max (continuous_const.min (L_op e).continuous)⟩
  have hh_norm : ‖h‖ ≤ M := (ContinuousMap.norm_le _ hM_pos.le).mpr fun p ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hm_eq : m * h = m * L_op e := by
    ext p
    by_cases hpW : (π p).val ∈ W ∪ -W
    · change ψ (π p) * h p = ψ (π p) * L_op e p
      rw [hψ_vanish (π p) hpW, zero_mul, zero_mul]
    · have hp_AW : (π p).val ∈ A_W := by rw [hA_eq]; exact ⟨(π p).property, hpW⟩
      have hL_Icc := abs_le.mp ((hL_bound e p).trans (hAW_bound (π p).val hp_AW))
      change m p * max (-M) (min M (L_op e p)) = m p * L_op e p
      rw [min_eq_right hL_Icc.2, max_eq_right hL_Icc.1]
  have hz_bound : |z e| ≤ M := by
    have heval : z e = r₁⁻¹ * Λ₁ h := by
      have h1 : z e = r₁⁻¹ * Λ₁ (L_op e) := rfl
      rw [h1]
      congr 1
      change Λ (m * L_op e) = Λ (m * h)
      rw [hm_eq]
    rw [heval, abs_mul, abs_of_pos (inv_pos.mpr hr₁_pos)]
    calc
      r₁⁻¹ * |Λ₁ h| = r₁⁻¹ * ‖Λ₁ h‖ := by rw [Real.norm_eq_abs]
      _ ≤ r₁⁻¹ * (r₁ * ‖h‖) :=
        mul_le_mul_of_nonneg_left (Λ₁.le_opNorm h) (inv_nonneg.mpr hr₁_pos.le)
      _ = ‖h‖ := by rw [← mul_assoc, inv_mul_cancel₀ hr₁_pos.ne', one_mul]
      _ ≤ M := hh_norm
  have hz_lt : z e < t := by
    have h1 := hlt_z
    rwa [he_eval z] at h1
  dsimp only [M] at hz_bound
  linarith [neg_abs_le (z e)]

private lemma mem_of_extreme_tendsto_convex_decomp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z₀ : StrongDual ℝ E}
    (hz₀_ext : z₀ ∈ (Metric.closedBall (0 : StrongDual ℝ E) 1).extremePoints ℝ)
    {C_W : Set (WeakDual ℝ E)} (hCW_comp : IsCompact C_W)
    (hCW_sub : C_W ⊆ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1)
    {r₁ r₂ : ℝ} (hr₁_pos : 0 < r₁) (hr_sum : r₁ + r₂ ≤ 1)
    {z_seq w_seq : ℕ → WeakDual ℝ E} {c : ℕ → ℝ}
    (hz_mem : ∀ n, z_seq n ∈ C_W)
    (hw_mem : ∀ n, w_seq n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) r₂)
    (hG_seq : ∀ n, r₁ • z_seq n + w_seq n = c n • StrongDual.toWeakDual z₀)
    (hc_tendsto : Filter.Tendsto c Filter.atTop (𝓝 1)) :
    StrongDual.toWeakDual z₀ ∈ C_W := by
  let w₀ : WeakDual ℝ E := StrongDual.toWeakDual z₀
  let K₂ : Set (WeakDual ℝ E) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) r₂
  obtain ⟨⟨z_inf, w_inf⟩, ⟨hz_inf, hw_inf⟩, hcluster⟩ :
      ∃ p ∈ C_W ×ˢ K₂, MapClusterPt p Filter.atTop (fun n ↦ (z_seq n, w_seq n)) :=
    (hCW_comp.prod (WeakDual.isCompact_closedBall 0 r₂)).exists_mapClusterPt
      (Filter.tendsto_principal.mpr (Filter.Eventually.of_forall fun n ↦ ⟨hz_mem n, hw_mem n⟩))
  have hG_cont : Continuous (fun p : WeakDual ℝ E × WeakDual ℝ E ↦ r₁ • p.1 + p.2) :=
    (continuous_fst.const_smul r₁).add continuous_snd
  have hcluster_G : MapClusterPt (r₁ • z_inf + w_inf) Filter.atTop
      (fun n ↦ r₁ • z_seq n + w_seq n) :=
    hcluster.continuousAt_comp hG_cont.continuousAt
  have hG_tendsto : Filter.Tendsto (fun n ↦ r₁ • z_seq n + w_seq n) Filter.atTop (𝓝 w₀) := by
    simp_rw [hG_seq]
    have h1 := hc_tendsto.smul_const w₀
    rwa [one_smul] at h1
  have hG_eq : r₁ • z_inf + w_inf = w₀ := eq_of_nhds_neBot (hcluster_G.clusterPt.mono hG_tendsto)
  have hw_inf_norm : ‖WeakDual.toStrongDual w_inf‖ ≤ 1 - r₁ :=
    (mem_closedBall_zero_iff.mp hw_inf).trans (by linarith)
  have hr₁_le : r₁ ≤ 1 := by
    linarith [norm_nonneg (WeakDual.toStrongDual (w_seq 0)),
      mem_closedBall_zero_iff.mp (hw_mem 0)]
  rcases eq_or_lt_of_le hr₁_le with hr₁_one | hr₁_lt
  · have hw_inf0 : w_inf = 0 := WeakDual.toStrongDual.injective
      ((norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _))).trans (map_zero _).symm)
    have hz_eq : z_inf = w₀ := by rwa [hr₁_one, one_smul, hw_inf0, add_zero] at hG_eq
    change w₀ ∈ C_W; rwa [← hz_eq]
  · have hrem_pos : 0 < 1 - r₁ := sub_pos.mpr hr₁_lt
    let z' : StrongDual ℝ E := WeakDual.toStrongDual z_inf
    let w' : StrongDual ℝ E := (1 - r₁)⁻¹ • WeakDual.toStrongDual w_inf
    have hz'_ball : z' ∈ Metric.closedBall (0 : StrongDual ℝ E) 1 := hCW_sub hz_inf
    have hw'_ball : w' ∈ Metric.closedBall (0 : StrongDual ℝ E) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrem_pos.le)]
      exact (mul_le_mul_of_nonneg_left hw_inf_norm (inv_nonneg.mpr hrem_pos.le)).trans_eq
        (inv_mul_cancel₀ hrem_pos.ne')
    have hcomb : r₁ • z' + (1 - r₁) • w' = z₀ := by
      have h1 := congrArg WeakDual.toStrongDual hG_eq
      rw [map_add, map_smul, StrongDual.toStrongDual_toWeakDual] at h1
      rw [show (1 - r₁) • w' = WeakDual.toStrongDual w_inf from by
        simp only [w', smul_smul, mul_inv_cancel₀ hrem_pos.ne', one_smul]]
      exact h1
    have hz'_eq : z' = z₀ :=
      hz₀_ext.2 hz'_ball hw'_ball ⟨r₁, 1 - r₁, hr₁_pos, hrem_pos, by ring, hcomb⟩
    exact (WeakDual.toStrongDual.injective hz'_eq) ▸ hz_inf

private lemma mulLeft_eq_zero_of_cutoff_vanishing
    {X Y E : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Λ : StrongDual ℝ C(↥(compactOperatorDualUnitBallProd X Y), ℝ)) (hΛ_norm : ‖Λ‖ ≤ 1)
    (z₀ : StrongDual ℝ E)
    (hz₀_ext : z₀ ∈ (Metric.closedBall (0 : StrongDual ℝ E) 1).extremePoints ℝ)
    (π : C(↥(compactOperatorDualUnitBallProd X Y),
      ↥(WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1)))
    (W : Set (WeakDual ℝ E)) (hW_open : IsOpen W)
    (hz₀_W : StrongDual.toWeakDual z₀ ∈ W)
    (ψ : C(↥(WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1), ℝ))
    (hψ_range : ∀ v, ψ v ∈ Set.Icc (0 : ℝ) 1)
    (hψ_vanish : ∀ v : ↥(WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1),
      (v : WeakDual ℝ E) ∈ W ∪ -W → ψ v = 0)
    (L : ℕ → E →L[ℝ] C(↥(compactOperatorDualUnitBallProd X Y), ℝ))
    (c : ℕ → ℝ)
    (hL_norm : ∀ n, ‖L n‖ ≤ 1)
    (hL_bound : ∀ n (e : E) (p : ↥(compactOperatorDualUnitBallProd X Y)),
      |L n e p| ≤ |(π p).val e|)
    (hL_eval : ∀ n (e : E), Λ (L n e) = c n * z₀ e)
    (hc_tendsto : Filter.Tendsto c Filter.atTop (𝓝 1)) :
    mulLeftCMapCLM Λ (ψ.comp π) = 0 := by
  let K_E : Set (WeakDual ℝ E) := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1
  have hKE_comp : IsCompact K_E := WeakDual.isCompact_closedBall 0 1
  have hKE_conv : Convex ℝ K_E := (convex_closedBall (0 : StrongDual ℝ E) 1).linear_preimage
    WeakDual.toStrongDual.toLinearMap
  let m : C(↥(compactOperatorDualUnitBallProd X Y), ℝ) := ψ.comp π
  let Λ₁ := mulLeftCMapCLM Λ m
  let Λ₂ := mulLeftCMapCLM Λ (1 - m)
  have hnorm_sum : ‖Λ₁‖ + ‖Λ₂‖ ≤ 1 :=
    (opNorm_mulLeft_add_one_sub_le Λ fun p ↦ hψ_range (π p)).trans hΛ_norm
  suffices hr₁ : ‖Λ₁‖ = 0 from norm_eq_zero.mp hr₁
  by_contra hr₁_ne
  have hr₁_pos : 0 < ‖Λ₁‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hr₁_ne)
  let w₀ : WeakDual ℝ E := StrongDual.toWeakDual z₀
  have hw₀_ext_KE : w₀ ∈ K_E.extremePoints ℝ := by
    have himg : (StrongDual.toWeakDual (𝕜 := ℝ) (E := E)) ''
        Metric.closedBall (0 : StrongDual ℝ E) 1 = K_E := by
      ext w
      constructor
      · rintro ⟨x, hx, rfl⟩; simpa [K_E] using hx
      · intro hw; exact ⟨WeakDual.toStrongDual w, by simpa [K_E] using hw, rfl⟩
    rw [← himg, ← image_extremePoints]
    exact ⟨z₀, hz₀_ext, rfl⟩
  let A_W : Set (WeakDual ℝ E) := K_E \ (W ∪ -W)
  have hAW_neg : ∀ w ∈ A_W, -w ∈ A_W := fun w hw ↦ ⟨by
    simpa [K_E, Metric.mem_closedBall, dist_zero_right] using hw.1,
    fun hmem ↦ hw.2 (hmem.elim (fun h ↦ Or.inr (by simpa using Set.neg_mem_neg.mpr h))
      fun h ↦ Or.inl (by simpa using Set.neg_mem_neg.mpr h))⟩
  let C_W : Set (WeakDual ℝ E) := closure (convexHull ℝ A_W)
  have hCW_sub_KE : C_W ⊆ K_E :=
    closure_minimal (convexHull_min Set.sdiff_subset hKE_conv) hKE_comp.isClosed
  have hCW_comp : IsCompact C_W := hKE_comp.of_isClosed_subset isClosed_closure hCW_sub_KE
  have hw₀_not_CW : w₀ ∉ C_W := fun hw₀_CW ↦ by
    obtain ⟨l, α, hl_lt, hl_gt⟩ := hKE_comp.exists_strongDual_slice_subset hKE_conv hw₀_ext_KE
      (hW_open.union hW_open.neg) (Or.inl hz₀_W)
    have hCW_sub : C_W ⊆ {w | α ≤ l w} :=
      closure_minimal (convexHull_min (fun y hy ↦ (hl_gt y hy).le)
        ((convex_Ici α).linear_preimage l.toLinearMap))
        (isClosed_le continuous_const l.continuous)
    exact hl_lt.not_ge (hCW_sub hw₀_CW)
  have hAW_ne : A_W.Nonempty := by
    by_contra hAW_emp
    have hKE_sub : K_E ⊆ W ∪ -W := Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp hAW_emp)
    have hm0 : m = 0 := by ext p; exact hψ_vanish (π p) (hKE_sub (π p).property)
    have hΛ₁0 : Λ₁ = 0 := by ext g; simp [Λ₁, mulLeftCMapCLM_apply, hm0]
    exact hr₁_ne (by simp [hΛ₁0])
  have hzero_CW : (0 : WeakDual ℝ E) ∈ C_W := by
    obtain ⟨w, hw⟩ := hAW_ne
    have hmid := (convex_convexHull ℝ A_W) (subset_convexHull ℝ A_W hw)
      (subset_convexHull ℝ A_W (hAW_neg w hw)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [smul_neg, add_neg_cancel] at hmid
    exact subset_closure hmid
  have hz_mem : ∀ n, ‖Λ₁‖⁻¹ • StrongDual.toWeakDual (Λ₁.comp (L n)) ∈ C_W := fun n ↦
    weakDual_mem_closure_convexHull_sdiff_of_cutoff Λ π W ψ hψ_vanish (L n) (hL_bound n)
      rfl hAW_neg hzero_CW hr₁_pos
  have hw_mem : ∀ n, StrongDual.toWeakDual (Λ₂.comp (L n)) ∈
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) ‖Λ₂‖ := fun n ↦ by
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
      StrongDual.toStrongDual_toWeakDual]
    exact (Λ₂.opNorm_comp_le (L n)).trans
      ((mul_le_mul_of_nonneg_left (hL_norm n) (norm_nonneg _)).trans_eq (mul_one _))
  have hG_seq : ∀ n, ‖Λ₁‖ • (‖Λ₁‖⁻¹ • StrongDual.toWeakDual (Λ₁.comp (L n))) +
      StrongDual.toWeakDual (Λ₂.comp (L n)) = c n • StrongDual.toWeakDual z₀ := fun n ↦ by
    rw [smul_smul, mul_inv_cancel₀ hr₁_pos.ne', one_smul, ← map_add, ← map_smul]
    apply WeakDual.toStrongDual.injective
    ext e
    simp only [StrongDual.toStrongDual_toWeakDual, add_apply, ContinuousLinearMap.comp_apply,
      smul_apply, smul_eq_mul]
    have hsum := congrArg (fun f : StrongDual ℝ C(↥(compactOperatorDualUnitBallProd X Y), ℝ) ↦
      f (L n e)) (mulLeftCMapCLM_add_one_sub Λ m)
    change Λ₁ (L n e) + Λ₂ (L n e) = Λ (L n e) at hsum
    rw [hsum, hL_eval n e]
  exact hw₀_not_CW (mem_of_extreme_tendsto_convex_decomp hz₀_ext hCW_comp hCW_sub_KE
    hr₁_pos hnorm_sum hz_mem hw_mem hG_seq hc_tendsto)

private lemma exists_cutoff_pair_around_extreme
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z₀ : StrongDual ℝ E} (hz₀_norm : ‖z₀‖ = 1)
    {G : Set (WeakDual ℝ E)} (hG_open : IsOpen G) (hz₀_G : StrongDual.toWeakDual z₀ ∈ G) :
    ∃ (WPos W₁ : Set (WeakDual ℝ E))
      (psiPos psiNeg :
        C(↥(WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1), ℝ)),
      IsOpen WPos ∧ IsOpen W₁ ∧ StrongDual.toWeakDual z₀ ∈ W₁ ∧ W₁ ⊆ WPos ∧ WPos ⊆ G ∧
      Disjoint WPos (-WPos) ∧
      (∀ v, psiPos v ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ v, psiNeg v ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ v : ↥(WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1),
        (v : WeakDual ℝ E) ∉ WPos → psiPos v = 0) ∧
      (∀ v : ↥(WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1),
        (v : WeakDual ℝ E) ∉ -WPos → psiNeg v = 0) ∧
      (∀ v : ↥(WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1),
        (v : WeakDual ℝ E) ∈ W₁ ∪ -W₁ → 1 - (psiPos v + psiNeg v) = 0) := by
  let w₀ := StrongDual.toWeakDual z₀
  have hw₀_ne : w₀ ≠ -w₀ := fun heq ↦ by
    have heq' : z₀ = -z₀ := by simpa [w₀] using congrArg WeakDual.toStrongDual heq
    have hz0 : (2 : ℝ) • z₀ = 0 := by
      calc (2 : ℝ) • z₀ = z₀ + z₀ := two_smul ℝ z₀
        _ = z₀ + (-z₀) := by conv_rhs => rw [← heq']
        _ = 0 := add_neg_cancel z₀
    have hz0' : z₀ = 0 := (smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0)).mp hz0
    rw [hz0', norm_zero] at hz₀_norm
    exact zero_ne_one hz₀_norm
  obtain ⟨A, B, hA_open, hB_open, hw₀_A, hnw₀_B, hAB_disj⟩ := t2_separation hw₀_ne
  let WPos : Set (WeakDual ℝ E) := A ∩ (-B) ∩ G
  have hWPos_open : IsOpen WPos := (hA_open.inter hB_open.neg).inter hG_open
  have hw₀_WPos : w₀ ∈ WPos := ⟨⟨hw₀_A, Set.mem_neg.mpr hnw₀_B⟩, hz₀_G⟩
  have hWPos_disj : Disjoint WPos (-WPos) := Set.disjoint_left.mpr fun x hx hnx ↦ by
    have hnx_nB : -x ∈ -B := (Set.mem_neg.mp hnx).1.2
    exact Set.disjoint_left.mp hAB_disj hx.1.1 (by simpa using Set.mem_neg.mp hnx_nB)
  let K_E : Set (WeakDual ℝ E) := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1
  have hw₀_KE : w₀ ∈ K_E := by
    simp [K_E, w₀, Metric.mem_closedBall, dist_zero_right, hz₀_norm]
  let w₀_K : ↥K_E := ⟨w₀, hw₀_KE⟩
  obtain ⟨C, ⟨hC_nhds, hC_closed⟩, hC_sub⟩ := (closed_nhds_basis w₀_K).mem_iff.mp
    ((hWPos_open.preimage continuous_subtypeVal).mem_nhds hw₀_WPos)
  obtain ⟨psiPos, hpsiPos_zero, hpsiPos_one, hpsiPos_range⟩ :=
    exists_continuous_zero_one_of_isClosed
      (hWPos_open.preimage continuous_subtypeVal).isClosed_compl hC_closed
      (disjoint_compl_left.mono_right hC_sub)
  let negK : ↥K_E → ↥K_E := fun v ↦ ⟨-v.val, by
    change WeakDual.toStrongDual (-v.val) ∈ Metric.closedBall (0 : StrongDual ℝ E) 1
    rw [mem_closedBall_zero_iff, map_neg, norm_neg]
    exact mem_closedBall_zero_iff.mp v.property⟩
  let psiNeg : C(↥K_E, ℝ) := psiPos.comp ⟨negK, continuous_subtypeVal.neg.subtype_mk _⟩
  obtain ⟨W₁, hW₁_open, hW₁_eq⟩ := isOpen_induced_iff.mp (isOpen_interior (s := C))
  have hw₀_W₁ : w₀ ∈ W₁ := by
    have : w₀_K ∈ interior C := mem_interior_iff_mem_nhds.mpr hC_nhds
    rwa [← hW₁_eq] at this
  refine ⟨WPos, W₁ ∩ WPos, psiPos, psiNeg, hWPos_open, hW₁_open.inter hWPos_open,
    ⟨hw₀_W₁, hw₀_WPos⟩, Set.inter_subset_right, Set.inter_subset_right, hWPos_disj, hpsiPos_range,
    fun v ↦ hpsiPos_range (negK v), fun v hv ↦ hpsiPos_zero hv,
    fun v hv ↦ hpsiPos_zero (fun hmem ↦ hv (Set.mem_neg.mpr hmem)), fun v hv ↦ ?_⟩
  rcases hv with ⟨hvW₁, hvWPos⟩ | hvneg
  · have h1 : psiPos v = 1 := hpsiPos_one (interior_subset (by rwa [← hW₁_eq]))
    have h0 : psiNeg v = 0 := hpsiPos_zero fun hmem ↦
      Set.disjoint_left.mp hWPos_disj hvWPos (Set.mem_neg.mpr hmem)
    linarith
  · obtain ⟨hnvW₁, hnvWPos⟩ := Set.mem_neg.mp hvneg
    have h1 : psiNeg v = 1 := hpsiPos_one (interior_subset (by rwa [← hW₁_eq]))
    have h0 : psiPos v = 0 := hpsiPos_zero fun hmem ↦
      Set.disjoint_left.mp hWPos_disj hmem (Set.mem_neg.mpr hnvWPos)
    linarith

private lemma sum_cutoff_mem_Icc
    {E : Type*} [TopologicalSpace E] {W : Set E} {gPos gNeg : C(↥W, ℝ)}
    (hgPos : ∀ w, gPos w ∈ Set.Icc (0 : ℝ) 1) (hgNeg : ∀ w, gNeg w ∈ Set.Icc (0 : ℝ) 1)
    {U V : Set E} (hdisj : Disjoint U V)
    (h0Pos : ∀ w : ↥W, (w : E) ∉ U → gPos w = 0) (h0Neg : ∀ w : ↥W, (w : E) ∉ V → gNeg w = 0)
    (w : ↥W) : gPos w + gNeg w ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨add_nonneg (hgPos w).1 (hgNeg w).1, ?_⟩
  by_cases hw : (w : E) ∈ U
  · rw [h0Neg w (Set.disjoint_left.mp hdisj hw), add_zero]; exact (hgPos w).2
  · rw [h0Pos w hw, zero_add]; exact (hgNeg w).2

end Helpers

/-! ### 3. Ruess--Stegall theorem in the nontrivial case (`[Nontrivial X] [Nontrivial Y]`) -/

section RuessStegallNontrivial

private noncomputable def elemTensorCLM
    {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (a : StrongDual ℝ (StrongDual ℝ X)) (b : StrongDual ℝ Y) :
    StrongDual ℝ ↥(compactOperator (RingHom.id ℝ) X Y) :=
  LinearMap.mkContinuous
    { toFun := fun S ↦ a (b.comp S.val)
      map_add' := fun S T ↦ by
        change a (b.comp (S.val + T.val)) = a (b.comp S.val) + a (b.comp T.val)
        rw [ContinuousLinearMap.comp_add, map_add]
      map_smul' := fun c S ↦ by
        change a (b.comp (c • S.val)) = c * a (b.comp S.val)
        rw [ContinuousLinearMap.comp_smul, map_smul, smul_eq_mul] }
    (‖a‖ * ‖b‖)
    fun S ↦ (a.le_opNorm _).trans <|
      (mul_le_mul_of_nonneg_left (b.opNorm_comp_le S.val) (norm_nonneg a)).trans_eq
        (mul_assoc _ _ _).symm

private lemma elemTensorCLM_apply
    {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (a : StrongDual ℝ (StrongDual ℝ X)) (b : StrongDual ℝ Y)
    (S : ↥(compactOperator (RingHom.id ℝ) X Y)) :
    elemTensorCLM a b S = a (b.comp S.val) :=
  rfl

private lemma norm_elemTensorCLM_le
    {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (a : StrongDual ℝ (StrongDual ℝ X)) (b : StrongDual ℝ Y) :
    ‖elemTensorCLM a b‖ ≤ ‖a‖ * ‖b‖ :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg a) (norm_nonneg b)) _

private lemma mem_extremePoints_compactOperator_dual_subset_of_nontrivial
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Nontrivial Y]
    {f : StrongDual ℝ ↥(compactOperator (RingHom.id ℝ) X Y)}
    (hf : f ∈ (Metric.closedBall
      (0 : StrongDual ℝ ↥(compactOperator (RingHom.id ℝ) X Y)) 1).extremePoints ℝ) :
    ∃ xStar2 ∈ (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1).extremePoints ℝ,
      ∃ yStar ∈ (Metric.closedBall (0 : StrongDual ℝ Y) 1).extremePoints ℝ,
      ∀ S : ↥(compactOperator (RingHom.id ℝ) X Y), f S = xStar2 (yStar.comp S.val) := by
  have : Nontrivial ↥(compactOperator (RingHom.id ℝ) X Y) :=
    nontrivial_compactOperator_of_nontrivial
  have : Nontrivial (StrongDual ℝ ↥(compactOperator (RingHom.id ℝ) X Y)) :=
    nontrivial_strongDual_of_nontrivial
  have hf_norm : ‖f‖ = 1 := norm_eq_one_of_mem_extremePoints_closedBall_one hf
  let K₀ := compactOperatorDualUnitBallProd X Y
  let Φ := compactOperatorCMapEmbedding X Y
  let B_w : Set (WeakDual ℝ C(↥K₀, ℝ)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ C(↥K₀, ℝ)) 1
  let F_w : Set (WeakDual ℝ C(↥K₀, ℝ)) :=
    {Λ ∈ B_w | (WeakDual.toStrongDual Λ).comp Φ.toContinuousLinearMap = f}
  have hFw_ne : F_w.Nonempty := by
    obtain ⟨g, hg_comp, hg_norm⟩ := Φ.exists_extension_norm_eq f
    exact ⟨StrongDual.toWeakDual g, by simp [B_w, hg_norm, hf_norm], by simp [hg_comp]⟩
  have hFw_closed : IsClosed {Λ : WeakDual ℝ C(↥K₀, ℝ) |
      (WeakDual.toStrongDual Λ).comp Φ.toContinuousLinearMap = f} := by
    have heq : {Λ : WeakDual ℝ C(↥K₀, ℝ) |
        (WeakDual.toStrongDual Λ).comp Φ.toContinuousLinearMap = f} =
        ⋂ S : ↥(compactOperator (RingHom.id ℝ) X Y), {Λ | Λ (Φ S) = f S} := by
      ext Λ; simp [ContinuousLinearMap.ext_iff]
    rw [heq]
    exact isClosed_iInter fun S ↦
      isClosed_singleton.preimage (WeakDual.continuous_eval continuous_id (Φ S))
  have hFw_comp : IsCompact F_w := (WeakDual.isCompact_closedBall 0 1).inter_right hFw_closed
  have hball_comp : ∀ M ∈ B_w, (WeakDual.toStrongDual M).comp Φ.toContinuousLinearMap ∈
      Metric.closedBall (0 : StrongDual ℝ ↥(compactOperator (RingHom.id ℝ) X Y)) 1 := by
    intro M hM
    rw [mem_closedBall_zero_iff]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun S ↦ ?_
    have hnorm : ‖WeakDual.toStrongDual M‖ ≤ 1 := by simpa [B_w] using hM
    calc ‖((WeakDual.toStrongDual M).comp Φ.toContinuousLinearMap) S‖
        = ‖WeakDual.toStrongDual M (Φ S)‖ := rfl
      _ ≤ ‖WeakDual.toStrongDual M‖ * ‖Φ S‖ := (WeakDual.toStrongDual M).le_opNorm _
      _ ≤ 1 * ‖S‖ := by rw [Φ.norm_map]; exact mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
  have hFw_ext : IsExtreme ℝ B_w F_w := by
    refine ⟨Set.sep_subset _ _, fun Λ₁ hΛ₁ Λ₂ hΛ₂ Λ hΛ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    have hf_comb : a • ((WeakDual.toStrongDual Λ₁).comp Φ.toContinuousLinearMap) +
        b • ((WeakDual.toStrongDual Λ₂).comp Φ.toContinuousLinearMap) = f := by
      ext S
      have hS := DFunLike.congr_fun hcomb (Φ S)
      change a * Λ₁ (Φ S) + b * Λ₂ (Φ S) = Λ (Φ S) at hS
      have hΛS := DFunLike.congr_fun hΛ.2 S
      change Λ (Φ S) = f S at hΛS
      exact hS.trans hΛS
    exact ⟨hΛ₁, hf.2 (hball_comp Λ₁ hΛ₁) (hball_comp Λ₂ hΛ₂) ⟨a, b, ha, hb, hab, hf_comb⟩⟩
  obtain ⟨Λ₀, hΛ₀⟩ := hFw_comp.extremePoints_nonempty hFw_ne
  have hΛ₀_strong : WeakDual.toStrongDual Λ₀ ∈
      (Metric.closedBall (0 : StrongDual ℝ C(↥K₀, ℝ)) 1).extremePoints ℝ := by
    have himg : WeakDual.toStrongDual '' B_w =
        Metric.closedBall (0 : StrongDual ℝ C(↥K₀, ℝ)) 1 := by
      ext g
      simp only [Set.mem_image, B_w, Set.mem_preimage, mem_closedBall_zero_iff]
      exact ⟨fun ⟨x, hx, hxg⟩ ↦ hxg ▸ hx, fun hg ↦ ⟨StrongDual.toWeakDual g, hg, rfl⟩⟩
    rw [← himg, ← image_extremePoints]
    exact ⟨Λ₀, hFw_ext.extremePoints_subset_extremePoints hΛ₀, rfl⟩
  have : Nonempty ↥K₀ := (compactOperatorDualUnitBallProd_nonempty X Y).to_subtype
  obtain ⟨p, σ, hσ_norm, hΛ₀_eq⟩ :=
    ContinuousMap.mem_extremePoints_dual_closedBall_one_iff.mp hΛ₀_strong
  let xStar2 : StrongDual ℝ (StrongDual ℝ X) := σ • WeakDual.toStrongDual p.val.1
  let yStar : StrongDual ℝ Y := WeakDual.toStrongDual p.val.2
  have hf_eval : ∀ S : ↥(compactOperator (RingHom.id ℝ) X Y), f S = xStar2 (yStar.comp S.val) := by
    intro S
    calc
      f S = (WeakDual.toStrongDual Λ₀) (Φ S) := by rw [← hΛ₀.1.2]; rfl
      _ = (σ • ContinuousMap.evalCLM ℝ p) (Φ S) := by rw [hΛ₀_eq]
      _ = xStar2 (yStar.comp S.val) := rfl
  have hp_mem := (mem_compactOperatorDualUnitBallProd X Y p.val).mp p.property
  have hxStar2_le : ‖xStar2‖ ≤ 1 := by rw [norm_smul, hσ_norm, one_mul]; exact hp_mem.1
  have hyStar_le : ‖yStar‖ ≤ 1 := hp_mem.2
  have hnorm_prod : ‖xStar2‖ * ‖yStar‖ = 1 := by
    refine le_antisymm ((mul_le_of_le_one_left (norm_nonneg _) hxStar2_le).trans hyStar_le) ?_
    rw [← hf_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun S ↦ ?_
    rw [hf_eval S, Real.norm_eq_abs, ← Real.norm_eq_abs]
    exact (xStar2.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (yStar.opNorm_comp_le S.val) (norm_nonneg _)).trans_eq
        (mul_assoc _ _ _).symm)
  have hxStar2_norm : ‖xStar2‖ = 1 := by
    refine le_antisymm hxStar2_le ?_
    by_contra! hlt
    linarith [mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hlt hyStar_le (norm_nonneg _) zero_lt_one]
  have hyStar_norm : ‖yStar‖ = 1 := by rwa [hxStar2_norm, one_mul] at hnorm_prod
  have hxStar2_ext :
      xStar2 ∈ (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1).extremePoints ℝ := by
    refine ⟨mem_closedBall_zero_iff.mpr hxStar2_le,
      fun a₁ ha₁ a₂ ha₂ ⟨t₁, t₂, ht₁, ht₂, hsum, hcomb⟩ ↦ ?_⟩
    have hg_ball : ∀ a ∈ Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1,
        elemTensorCLM a yStar ∈ Metric.closedBall
          (0 : StrongDual ℝ ↥(compactOperator (RingHom.id ℝ) X Y)) 1 := fun a ha ↦
      mem_closedBall_zero_iff.mpr <| (norm_elemTensorCLM_le a yStar).trans <| by
        rw [hyStar_norm, mul_one]; exact mem_closedBall_zero_iff.mp ha
    have hg_comb : t₁ • elemTensorCLM a₁ yStar + t₂ • elemTensorCLM a₂ yStar = f := by
      ext S; rw [hf_eval S, ← hcomb]; rfl
    have hg₁_eq := hf.2 (hg_ball a₁ ha₁) (hg_ball a₂ ha₂) ⟨t₁, t₂, ht₁, ht₂, hsum, hg_comb⟩
    have hy₀_ex : ∃ y₀ : Y, yStar y₀ ≠ 0 := by
      by_contra! h0
      have hy0 : yStar = 0 := ContinuousLinearMap.ext h0
      rw [hy0, norm_zero] at hyStar_norm
      exact zero_ne_one hyStar_norm
    obtain ⟨y₀, hy₀⟩ := hy₀_ex
    ext xStar
    have hS_eq := DFunLike.congr_fun hg₁_eq (rankOneCompact X Y xStar y₀)
    simp only [elemTensorCLM_apply, hf_eval, comp_rankOneCompact, map_smul, smul_eq_mul] at hS_eq
    exact mul_left_cancel₀ hy₀ hS_eq
  have hyStar_ext : yStar ∈ (Metric.closedBall (0 : StrongDual ℝ Y) 1).extremePoints ℝ := by
    refine ⟨mem_closedBall_zero_iff.mpr hyStar_le,
      fun b₁ hb₁ b₂ hb₂ ⟨t₁, t₂, ht₁, ht₂, hsum, hcomb⟩ ↦ ?_⟩
    have hg_ball : ∀ b ∈ Metric.closedBall (0 : StrongDual ℝ Y) 1,
        elemTensorCLM xStar2 b ∈ Metric.closedBall
          (0 : StrongDual ℝ ↥(compactOperator (RingHom.id ℝ) X Y)) 1 := fun b hb ↦
      mem_closedBall_zero_iff.mpr <| (norm_elemTensorCLM_le xStar2 b).trans <| by
        rw [hxStar2_norm, one_mul]; exact mem_closedBall_zero_iff.mp hb
    have hg_comb : t₁ • elemTensorCLM xStar2 b₁ + t₂ • elemTensorCLM xStar2 b₂ = f := by
      ext S
      rw [hf_eval S, ← hcomb]
      change t₁ * xStar2 (b₁.comp S.val) + t₂ * xStar2 (b₂.comp S.val) =
        xStar2 ((t₁ • b₁ + t₂ • b₂).comp S.val)
      have hcomp : (t₁ • b₁ + t₂ • b₂).comp S.val = t₁ • b₁.comp S.val + t₂ • b₂.comp S.val := by
        ext x; simp
      rw [hcomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hg₁_eq := hf.2 (hg_ball b₁ hb₁) (hg_ball b₂ hb₂) ⟨t₁, t₂, ht₁, ht₂, hsum, hg_comb⟩
    have hx₀_ex : ∃ xStar₀ : StrongDual ℝ X, xStar2 xStar₀ ≠ 0 := by
      by_contra! h0
      have hx0 : xStar2 = 0 := ContinuousLinearMap.ext h0
      rw [hx0, norm_zero] at hxStar2_norm
      exact zero_ne_one hxStar2_norm
    obtain ⟨xStar₀, hxStar₀⟩ := hx₀_ex
    ext y
    have hS_eq := DFunLike.congr_fun hg₁_eq (rankOneCompact X Y xStar₀ y)
    simp only [elemTensorCLM_apply, hf_eval, comp_rankOneCompact, map_smul, smul_eq_mul] at hS_eq
    exact mul_right_cancel₀ hxStar₀ hS_eq
  exact ⟨xStar2, hxStar2_ext, yStar, hyStar_ext, hf_eval⟩

private lemma abs_evalProd_le
    {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p : ↥(compactOperatorDualUnitBallProd X Y)} (xStar : StrongDual ℝ X) (y : Y) :
    |p.val.1 xStar * p.val.2 y| ≤ ‖xStar‖ * ‖y‖ := by
  have hp := (mem_compactOperatorDualUnitBallProd X Y p.val).mp p.property
  have h1 : |p.val.1 xStar| ≤ ‖xStar‖ := ((WeakDual.toStrongDual p.val.1).le_opNorm xStar).trans
    ((mul_le_mul_of_nonneg_right hp.1 (norm_nonneg _)).trans_eq (one_mul _))
  have h2 : |p.val.2 y| ≤ ‖y‖ := ((WeakDual.toStrongDual p.val.2).le_opNorm y).trans
    ((mul_le_mul_of_nonneg_right hp.2 (norm_nonneg _)).trans_eq (one_mul _))
  rw [abs_mul]
  exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)

private noncomputable def evalProdYCLM
    {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (xStar : StrongDual ℝ X) :
    Y →L[ℝ] C(↥(compactOperatorDualUnitBallProd X Y), ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun y ↦
        ⟨fun p ↦ p.val.1 xStar * p.val.2 y,
          (WeakDual.continuous_eval (continuous_fst.comp continuous_subtypeVal) xStar).mul
            (WeakDual.continuous_eval (continuous_snd.comp continuous_subtypeVal) y)⟩
      map_add' := fun _ _ ↦ by ext p; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext p; simp [mul_left_comm] }
    ‖xStar‖
    fun y ↦ (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg xStar) (norm_nonneg y))).mpr
      fun _ ↦ abs_evalProd_le xStar y

private noncomputable def evalProdXCLM
    {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (y : Y) :
    StrongDual ℝ X →L[ℝ] C(↥(compactOperatorDualUnitBallProd X Y), ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun xStar ↦
        ⟨fun p ↦ p.val.1 xStar * p.val.2 y,
          (WeakDual.continuous_eval (continuous_fst.comp continuous_subtypeVal) xStar).mul
            (WeakDual.continuous_eval (continuous_snd.comp continuous_subtypeVal) y)⟩
      map_add' := fun _ _ ↦ by ext p; simp [add_mul]
      map_smul' := fun _ _ ↦ by ext p; simp [mul_assoc] }
    ‖y‖
    fun xStar ↦ (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg y) (norm_nonneg xStar))).mpr
      fun _ ↦ (abs_evalProd_le xStar y).trans_eq (mul_comm _ _)

private lemma mulLeft_both_eq_zero_of_sum
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {Λ₁ Λ₂ : StrongDual ℝ C(K, ℝ)} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hΛ_norm : ‖a • Λ₁ + b • Λ₂‖ = 1) (hΛ₁_le : ‖Λ₁‖ ≤ 1) (hΛ₂_le : ‖Λ₂‖ ≤ 1)
    {m : C(K, ℝ)} (hm : ∀ p, m p ∈ Set.Icc (0 : ℝ) 1)
    (hvan : mulLeftCMapCLM (a • Λ₁ + b • Λ₂) m = 0) :
    mulLeftCMapCLM Λ₁ m = 0 ∧ mulLeftCMapCLM Λ₂ m = 0 := by
  let Λ := a • Λ₁ + b • Λ₂
  have h1 : mulLeftCMapCLM Λ (1 - m) = Λ := by
    have hsum := mulLeftCMapCLM_add_one_sub Λ m; rwa [hvan, zero_add] at hsum
  have h2 : mulLeftCMapCLM Λ (1 - m) =
      a • mulLeftCMapCLM Λ₁ (1 - m) + b • mulLeftCMapCLM Λ₂ (1 - m) := by
    ext g; simp [Λ, mulLeftCMapCLM_apply, smul_eq_mul]
  have h4 : 1 ≤ a * ‖mulLeftCMapCLM Λ₁ (1 - m)‖ + b * ‖mulLeftCMapCLM Λ₂ (1 - m)‖ := by
    calc (1 : ℝ) = ‖mulLeftCMapCLM Λ (1 - m)‖ := by rw [h1, hΛ_norm]
      _ = ‖a • mulLeftCMapCLM Λ₁ (1 - m) + b • mulLeftCMapCLM Λ₂ (1 - m)‖ := by rw [h2]
      _ ≤ ‖a • mulLeftCMapCLM Λ₁ (1 - m)‖ + ‖b • mulLeftCMapCLM Λ₂ (1 - m)‖ := norm_add_le _ _
      _ = a * ‖mulLeftCMapCLM Λ₁ (1 - m)‖ + b * ‖mulLeftCMapCLM Λ₂ (1 - m)‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
  have hs1 := opNorm_mulLeft_add_one_sub_le Λ₁ hm
  have hs2 := opNorm_mulLeft_add_one_sub_le Λ₂ hm
  have hsqueeze : a * ‖mulLeftCMapCLM Λ₁ m‖ + b * ‖mulLeftCMapCLM Λ₂ m‖ ≤ 0 := by nlinarith
  have hpa : 0 ≤ a * ‖mulLeftCMapCLM Λ₁ m‖ := mul_nonneg ha.le (norm_nonneg _)
  have hpb : 0 ≤ b * ‖mulLeftCMapCLM Λ₂ m‖ := mul_nonneg hb.le (norm_nonneg _)
  exact ⟨norm_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_left ha.ne'),
    norm_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_left hb.ne')⟩

private lemma tendsto_norming_seq_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z₀ : StrongDual ℝ E} (hz₀_norm : ‖z₀‖ = 1)
    (u : ℕ → E) (hu_norm : ∀ n, ‖u n‖ ≤ 1)
    (hu_gt : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 1) < z₀ (u n)) :
    Filter.Tendsto (fun n ↦ z₀ (u n)) Filter.atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
    (fun n ↦ (hu_gt n).le) (fun n ↦ ?_)
  · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  · calc z₀ (u n) ≤ |z₀ (u n)| := le_abs_self _
      _ = ‖z₀ (u n)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖z₀‖ * ‖u n‖ := z₀.le_opNorm _
      _ ≤ 1 * 1 := by rw [hz₀_norm]; exact mul_le_mul_of_nonneg_left (hu_norm n) zero_le_one
      _ = 1 := one_mul _

private lemma cutoff_vanish_Y_of_extreme
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {x₀Star2 : StrongDual ℝ (StrongDual ℝ X)} (hx₀_norm : ‖x₀Star2‖ = 1)
    {y₀Star : StrongDual ℝ Y}
    (hy₀_ext : y₀Star ∈ (Metric.closedBall (0 : StrongDual ℝ Y) 1).extremePoints ℝ)
    {Λ : StrongDual ℝ C(↥(compactOperatorDualUnitBallProd X Y), ℝ)}
    (hΛ_le : ‖Λ‖ ≤ 1)
    (hΛ_comp : Λ.comp (compactOperatorCMapEmbedding X Y).toContinuousLinearMap =
      elemTensorCLM x₀Star2 y₀Star)
    (π_Y : C(↥(compactOperatorDualUnitBallProd X Y),
      ↥(WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ Y) 1)))
    (hπ_Y : ∀ p, (π_Y p).val = p.val.2)
    (W : Set (WeakDual ℝ Y)) (hW_open : IsOpen W) (hy₀_W : StrongDual.toWeakDual y₀Star ∈ W)
    (ψ : C(↥(WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ Y) 1), ℝ))
    (hψ_range : ∀ v, ψ v ∈ Set.Icc (0 : ℝ) 1)
    (hψ_vanish : ∀ v : ↥(WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ Y) 1),
      (v : WeakDual ℝ Y) ∈ W ∪ -W → ψ v = 0) :
    mulLeftCMapCLM Λ (ψ.comp π_Y) = 0 := by
  have hchoose : ∀ n : ℕ, ∃ xStar : StrongDual ℝ X,
      ‖xStar‖ ≤ 1 ∧ 1 - 1 / ((n : ℝ) + 1) < x₀Star2 xStar := fun n ↦
    exists_closedBall_apply_gt hx₀_norm (sub_lt_self 1 (by positivity))
  let xStar_seq : ℕ → StrongDual ℝ X := fun n ↦ (hchoose n).choose
  refine mulLeft_eq_zero_of_cutoff_vanishing Λ hΛ_le y₀Star hy₀_ext π_Y W hW_open hy₀_W
    ψ hψ_range hψ_vanish (fun n ↦ evalProdYCLM (xStar_seq n)) (fun n ↦ x₀Star2 (xStar_seq n))
    (fun n ↦ (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _).trans (hchoose n).choose_spec.1)
    (fun n y p ↦ ?_) (fun n y ↦ ?_)
    (tendsto_norming_seq_one hx₀_norm xStar_seq (fun n ↦ (hchoose n).choose_spec.1)
      (fun n ↦ (hchoose n).choose_spec.2))
  · have hp := (mem_compactOperatorDualUnitBallProd X Y p.val).mp p.property
    have hx : |p.val.1 (xStar_seq n)| ≤ 1 := ((WeakDual.toStrongDual p.val.1).le_opNorm _).trans
      ((mul_le_mul hp.1 (hchoose n).choose_spec.1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    change |p.val.1 (xStar_seq n) * p.val.2 y| ≤ |(π_Y p).val y|
    rw [abs_mul, hπ_Y p]
    exact (mul_le_mul_of_nonneg_right hx (abs_nonneg _)).trans_eq (one_mul _)
  · let S := rankOneCompact X Y (xStar_seq n) y
    have hPhi : evalProdYCLM (xStar_seq n) y = compactOperatorCMapEmbedding X Y S := by
      ext p
      change p.val.1 (xStar_seq n) * p.val.2 y =
        WeakDual.toStrongDual p.val.1 ((WeakDual.toStrongDual p.val.2).comp S.val)
      rw [comp_rankOneCompact, map_smul, smul_eq_mul, WeakDual.toStrongDual_apply, mul_comm]; rfl
    rw [hPhi]
    have hΛS := DFunLike.congr_fun hΛ_comp S
    change Λ (compactOperatorCMapEmbedding X Y S) = x₀Star2 (y₀Star.comp S.val) at hΛS
    rw [hΛS, comp_rankOneCompact, map_smul, smul_eq_mul, mul_comm]

private lemma cutoff_vanish_X_of_extreme
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {x₀Star2 : StrongDual ℝ (StrongDual ℝ X)}
    (hx₀_ext : x₀Star2 ∈ (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1).extremePoints ℝ)
    {y₀Star : StrongDual ℝ Y} (hy₀_norm : ‖y₀Star‖ = 1)
    {Λ : StrongDual ℝ C(↥(compactOperatorDualUnitBallProd X Y), ℝ)}
    (hΛ_le : ‖Λ‖ ≤ 1)
    (hΛ_comp : Λ.comp (compactOperatorCMapEmbedding X Y).toContinuousLinearMap =
      elemTensorCLM x₀Star2 y₀Star)
    (π_X : C(↥(compactOperatorDualUnitBallProd X Y),
      ↥(WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1)))
    (hπ_X : ∀ p, (π_X p).val = p.val.1)
    (U : Set (WeakDual ℝ (StrongDual ℝ X))) (hU_open : IsOpen U)
    (hx₀_U : StrongDual.toWeakDual x₀Star2 ∈ U)
    (φ : C(↥(WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1), ℝ))
    (hφ_range : ∀ u, φ u ∈ Set.Icc (0 : ℝ) 1)
    (hφ_vanish : ∀ u :
        ↥(WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1),
      (u : WeakDual ℝ (StrongDual ℝ X)) ∈ U ∪ -U → φ u = 0) :
    mulLeftCMapCLM Λ (φ.comp π_X) = 0 := by
  have hchoose : ∀ n : ℕ, ∃ y : Y,
      ‖y‖ ≤ 1 ∧ 1 - 1 / ((n : ℝ) + 1) < y₀Star y := fun n ↦
    exists_closedBall_apply_gt hy₀_norm (sub_lt_self 1 (by positivity))
  let y_seq : ℕ → Y := fun n ↦ (hchoose n).choose
  refine mulLeft_eq_zero_of_cutoff_vanishing Λ hΛ_le x₀Star2 hx₀_ext π_X U hU_open hx₀_U
    φ hφ_range hφ_vanish (fun n ↦ evalProdXCLM (y_seq n)) (fun n ↦ y₀Star (y_seq n))
    (fun n ↦ (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _).trans (hchoose n).choose_spec.1)
    (fun n xStar p ↦ ?_) (fun n xStar ↦ ?_)
    (tendsto_norming_seq_one hy₀_norm y_seq (fun n ↦ (hchoose n).choose_spec.1)
      (fun n ↦ (hchoose n).choose_spec.2))
  · have hp := (mem_compactOperatorDualUnitBallProd X Y p.val).mp p.property
    have hy : |p.val.2 (y_seq n)| ≤ 1 := ((WeakDual.toStrongDual p.val.2).le_opNorm _).trans
      ((mul_le_mul hp.2 (hchoose n).choose_spec.1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    change |p.val.1 xStar * p.val.2 (y_seq n)| ≤ |(π_X p).val xStar|
    rw [abs_mul, hπ_X p]
    exact (mul_le_mul_of_nonneg_left hy (abs_nonneg _)).trans_eq (mul_one _)
  · let S := rankOneCompact X Y xStar (y_seq n)
    have hPhi : evalProdXCLM (y_seq n) xStar = compactOperatorCMapEmbedding X Y S := by
      ext p
      change p.val.1 xStar * p.val.2 (y_seq n) =
        WeakDual.toStrongDual p.val.1 ((WeakDual.toStrongDual p.val.2).comp S.val)
      rw [comp_rankOneCompact, map_smul, smul_eq_mul, WeakDual.toStrongDual_apply, mul_comm]; rfl
    rw [hPhi]
    have hΛS := DFunLike.congr_fun hΛ_comp S
    change Λ (compactOperatorCMapEmbedding X Y S) = x₀Star2 (y₀Star.comp S.val) at hΛS
    rw [hΛS, comp_rankOneCompact, map_smul, smul_eq_mul]

private lemma abs_prod_cutoff_osc_le
    {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : ↥(compactOperator (RingHom.id ℝ) X Y)} {fT ε : ℝ}
    {Gₓ : Set (WeakDual ℝ (StrongDual ℝ X))} {Gᵧ : Set (WeakDual ℝ Y)}
    (hT_G : ∀ p : ↥(compactOperatorDualUnitBallProd X Y),
      p.val.1 ∈ Gₓ ∧ p.val.2 ∈ Gᵧ → |compactOperatorCMapEmbedding X Y T p - fT| < ε)
    {U : Set (WeakDual ℝ (StrongDual ℝ X))} {V : Set (WeakDual ℝ Y)}
    (s₁ s₂ : ℝ) (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (hU : ∀ u ∈ U, s₁ • u ∈ Gₓ) (hV : ∀ v ∈ V, s₂ • v ∈ Gᵧ)
    {φ : C(↥(WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1), ℝ)}
    {ψ : C(↥(WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ Y) 1), ℝ)}
    (hφ_range : ∀ u, φ u ∈ Set.Icc (0 : ℝ) 1) (hψ_range : ∀ v, ψ v ∈ Set.Icc (0 : ℝ) 1)
    (hφ_zero : ∀ u :
        ↥(WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1),
      (u : WeakDual ℝ (StrongDual ℝ X)) ∉ U → φ u = 0)
    (hψ_zero : ∀ v : ↥(WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ Y) 1),
      (v : WeakDual ℝ Y) ∉ V → ψ v = 0)
    (u : ↥(WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1))
    (v : ↥(WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ Y) 1))
    (p : ↥(compactOperatorDualUnitBallProd X Y))
    (hu_eq : u.val = p.val.1) (hv_eq : v.val = p.val.2) :
    |φ u * ψ v * (compactOperatorCMapEmbedding X Y T p - (s₁ * s₂) * fT)| ≤ φ u * ψ v * ε := by
  by_cases hu : (u : WeakDual ℝ (StrongDual ℝ X)) ∈ U
  · by_cases hv : (v : WeakDual ℝ Y) ∈ V
    · have hp := (mem_compactOperatorDualUnitBallProd X Y p.val).mp p.property
      have hs1_abs : |s₁| = 1 := hs₁.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
      have hs2_abs : |s₂| = 1 := hs₂.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
      let q : ↥(compactOperatorDualUnitBallProd X Y) := ⟨(s₁ • p.val.1, s₂ • p.val.2),
        (mem_compactOperatorDualUnitBallProd X Y (s₁ • p.val.1, s₂ • p.val.2)).mpr
          ⟨by simpa [WeakDual.real_smul_apply, norm_smul, hs1_abs] using hp.1,
           by simpa [WeakDual.real_smul_apply, norm_smul, hs2_abs] using hp.2⟩⟩
      have hΦq : compactOperatorCMapEmbedding X Y T q =
          (s₁ * s₂) * compactOperatorCMapEmbedding X Y T p := by
        simp only [compactOperatorCMapEmbedding_apply, q]
        have h1 : WeakDual.toStrongDual (s₁ • p.val.1) = s₁ • WeakDual.toStrongDual p.val.1 := by
          ext g; rfl
        have h2 : (WeakDual.toStrongDual (s₂ • p.val.2)).comp T.val =
            s₂ • ((WeakDual.toStrongDual p.val.2).comp T.val) := by ext x; rfl
        rw [h1, h2, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]; ring
      have hlt_q : |(s₁ * s₂) * compactOperatorCMapEmbedding X Y T p - fT| < ε := by
        rw [← hΦq]; refine hT_G q ⟨?_, ?_⟩
        · dsimp only [q]; rw [← hu_eq]; exact hU u.val hu
        · dsimp only [q]; rw [← hv_eq]; exact hV v.val hv
      have hlt : |compactOperatorCMapEmbedding X Y T p - (s₁ * s₂) * fT| < ε := by
        have hrew : compactOperatorCMapEmbedding X Y T p - (s₁ * s₂) * fT =
            (s₁ * s₂) * ((s₁ * s₂) * compactOperatorCMapEmbedding X Y T p - fT) := by
          rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> ring
        rw [hrew, abs_mul, abs_mul, hs1_abs, hs2_abs, mul_one, one_mul]
        exact hlt_q
      rw [abs_mul, abs_of_nonneg (mul_nonneg (hφ_range u).1 (hψ_range v).1)]
      exact mul_le_mul_of_nonneg_left hlt.le (mul_nonneg (hφ_range u).1 (hψ_range v).1)
    · simp [hψ_zero v hv]
  · simp [hφ_zero u hu]

private lemma convex_approx_abs_sub_le {a b α₁ α₂ ε f₁S f₁S₀ f₂S₀ fS fS₀ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hcomb : a * f₁S₀ + b * f₂S₀ = fS₀)
    (hα₁ : |α₁| ≤ 1) (hα₂ : |α₂| ≤ 1) (hfS₀ : 1 / 2 ≤ fS₀)
    (hf₁S : |f₁S - α₁ * fS| ≤ ε) (hf₁S₀ : |f₁S₀ - α₁ * fS₀| ≤ ε)
    (hf₂S₀ : |f₂S₀ - α₂ * fS₀| ≤ ε) (hab : a + b = 1) :
    |f₁S - fS| ≤ ε * (1 + 2 * |fS| / a) := by
  have hα₁_sub : 0 ≤ 1 - α₁ := sub_nonneg.mpr (abs_le.mp hα₁).2
  have hα₂_sub : 0 ≤ 1 - α₂ := sub_nonneg.mpr (abs_le.mp hα₂).2
  have hrem_eq : 1 - (a * α₁ + b * α₂) = a * (1 - α₁) + b * (1 - α₂) := by linarith
  have hrem_nonneg : 0 ≤ 1 - (a * α₁ + b * α₂) :=
    hrem_eq ▸ add_nonneg (mul_nonneg ha.le hα₁_sub) (mul_nonneg hb.le hα₂_sub)
  have hrem_mul : (1 - (a * α₁ + b * α₂)) * fS₀ =
      a * (f₁S₀ - α₁ * fS₀) + b * (f₂S₀ - α₂ * fS₀) := by linarith
  have hrem_le : (1 - (a * α₁ + b * α₂)) * (1 / 2) ≤ ε := by
    refine (mul_le_mul_of_nonneg_left hfS₀ hrem_nonneg).trans ?_
    rw [hrem_mul]
    refine (le_abs_self _).trans ((abs_add_le _ _).trans ?_)
    rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left hf₁S₀ ha.le)
      (mul_le_mul_of_nonneg_left hf₂S₀ hb.le)).trans_eq (by rw [← add_mul, hab, one_mul])
  have h1_sub_α₁ : 1 - α₁ ≤ 2 * ε / a := (le_div_iff₀ ha).mpr
    (by have := mul_nonneg hb.le hα₂_sub; linarith)
  calc |f₁S - fS| = |(f₁S - α₁ * fS) - (1 - α₁) * fS| := by ring_nf
    _ ≤ |f₁S - α₁ * fS| + (1 - α₁) * |fS| :=
        (abs_sub _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hα₁_sub])
    _ ≤ ε * (1 + 2 * |fS| / a) :=
        (add_le_add hf₁S (mul_le_mul_of_nonneg_right h1_sub_α₁ (abs_nonneg _))).trans_eq (by ring)

private lemma compactOperator_dual_mem_extremePoints_of_nontrivial
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Nontrivial Y]
    {x₀Star2 : StrongDual ℝ (StrongDual ℝ X)}
    (hx₀_ext : x₀Star2 ∈ (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1).extremePoints ℝ)
    {y₀Star : StrongDual ℝ Y}
    (hy₀_ext : y₀Star ∈ (Metric.closedBall (0 : StrongDual ℝ Y) 1).extremePoints ℝ)
    {f : StrongDual ℝ ↥(compactOperator (RingHom.id ℝ) X Y)}
    (hf_eq : ∀ S : ↥(compactOperator (RingHom.id ℝ) X Y), f S = x₀Star2 (y₀Star.comp S.val)) :
    f ∈ (Metric.closedBall
      (0 : StrongDual ℝ ↥(compactOperator (RingHom.id ℝ) X Y)) 1).extremePoints ℝ := by
  have : Nontrivial (StrongDual ℝ X) := nontrivial_strongDual_of_nontrivial
  have : Nontrivial (StrongDual ℝ (StrongDual ℝ X)) := nontrivial_strongDual_of_nontrivial
  have : Nontrivial (StrongDual ℝ Y) := nontrivial_strongDual_of_nontrivial
  have hx₀_norm : ‖x₀Star2‖ = 1 := norm_eq_one_of_mem_extremePoints_closedBall_one hx₀_ext
  have hy₀_norm : ‖y₀Star‖ = 1 := norm_eq_one_of_mem_extremePoints_closedBall_one hy₀_ext
  have hf_le : ‖f‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun S ↦ ?_
    rw [one_mul, hf_eq S, Real.norm_eq_abs, ← Real.norm_eq_abs]
    calc ‖x₀Star2 (y₀Star.comp S.val)‖ ≤ ‖x₀Star2‖ * ‖y₀Star.comp S.val‖ := x₀Star2.le_opNorm _
      _ ≤ 1 * (‖y₀Star‖ * ‖S‖) := by
        rw [hx₀_norm]; exact mul_le_mul_of_nonneg_left (y₀Star.opNorm_comp_le S.val) zero_le_one
      _ = ‖S‖ := by rw [hy₀_norm, one_mul, one_mul]
  have hf_norm : ‖f‖ = 1 := by
    refine le_antisymm hf_le (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
    let δ := min (ε / 3) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
    obtain ⟨xStar, hxStar_norm, hxStar_val⟩ :=
      exists_closedBall_apply_gt hx₀_norm (r := 1 - δ) (by linarith)
    obtain ⟨y, hy_norm, hy_val⟩ :=
      exists_closedBall_apply_gt hy₀_norm (r := 1 - δ) (by linarith)
    let S := rankOneCompact X Y xStar y
    have hS_norm : ‖S‖ ≤ 1 := (norm_rankOneCompact_le X Y xStar y).trans
      ((mul_le_mul hxStar_norm hy_norm (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    have hS_val : f S = y₀Star y * x₀Star2 xStar := by
      rw [hf_eq S, comp_rankOneCompact, map_smul, smul_eq_mul]
    have h1 : (1 - δ) * (1 - δ) < f S := by
      rw [hS_val]
      have hδ_half : δ ≤ 1 / 2 := min_le_right (ε / 3) (1 / 2)
      exact mul_lt_mul' hy_val.le hxStar_val (by linarith) (by linarith)
    have h2 : f S ≤ ‖f‖ := (le_abs_self _).trans ((f.le_opNorm S).trans
      ((mul_le_mul_of_nonneg_left hS_norm (norm_nonneg f)).trans_eq (mul_one _)))
    have h3 : 1 - ε < (1 - δ) * (1 - δ) := by have := min_le_left (ε / 3) (1 / 2); nlinarith
    linarith
  refine ⟨mem_closedBall_zero_iff.mpr hf_le, fun f₁ hf₁ f₂ hf₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
  let K₀ := compactOperatorDualUnitBallProd X Y
  let Φ := compactOperatorCMapEmbedding X Y
  obtain ⟨Λ₁, hΛ₁_comp, hΛ₁_norm⟩ := Φ.exists_extension_norm_eq f₁
  obtain ⟨Λ₂, hΛ₂_comp, hΛ₂_norm⟩ := Φ.exists_extension_norm_eq f₂
  have hΛ₁_le : ‖Λ₁‖ ≤ 1 := hΛ₁_norm.trans_le (mem_closedBall_zero_iff.mp hf₁)
  have hΛ₂_le : ‖Λ₂‖ ≤ 1 := hΛ₂_norm.trans_le (mem_closedBall_zero_iff.mp hf₂)
  let Λ : StrongDual ℝ C(↥K₀, ℝ) := a • Λ₁ + b • Λ₂
  have hΛ_comp : Λ.comp Φ.toContinuousLinearMap = elemTensorCLM x₀Star2 y₀Star := by
    ext S; have h1 := DFunLike.congr_fun hcomb S
    simpa [Λ, ← hΛ₁_comp, ← hΛ₂_comp, elemTensorCLM_apply, ← hf_eq S] using h1
  have hΛ_le : ‖Λ‖ ≤ 1 := (norm_add_le _ _).trans <| by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]; nlinarith
  have hΛ_norm : ‖Λ‖ = 1 := le_antisymm hΛ_le <| by
    rw [← hf_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Λ) fun S ↦ ?_
    have hΛS : f S = Λ (Φ S) := by rw [hf_eq S]; exact (DFunLike.congr_fun hΛ_comp S).symm
    change ‖f S‖ ≤ ‖Λ‖ * ‖S‖
    rw [hΛS, ← Φ.norm_map S]; exact Λ.le_opNorm (Φ S)
  let K_X : Set (WeakDual ℝ (StrongDual ℝ X)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1
  let K_Y : Set (WeakDual ℝ Y) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ Y) 1
  let π_X : C(↥K₀, ↥K_X) :=
    ⟨fun p ↦ ⟨p.val.1, mem_closedBall_zero_iff.mpr
        ((mem_compactOperatorDualUnitBallProd X Y p.val).mp p.property).1⟩,
      (continuous_fst.comp continuous_subtypeVal).subtype_mk _⟩
  let π_Y : C(↥K₀, ↥K_Y) :=
    ⟨fun p ↦ ⟨p.val.2, mem_closedBall_zero_iff.mpr
        ((mem_compactOperatorDualUnitBallProd X Y p.val).mp p.property).2⟩,
      (continuous_snd.comp continuous_subtypeVal).subtype_mk _⟩
  obtain ⟨xStar₀, _, hxStar₀_val⟩ := exists_closedBall_apply_gt hx₀_norm (r := 3 / 4) (by norm_num)
  obtain ⟨y₀, _, hy₀_val⟩ := exists_closedBall_apply_gt hy₀_norm (r := 3 / 4) (by norm_num)
  let S₀ := rankOneCompact X Y xStar₀ y₀
  have hfS₀ : 1 / 2 ≤ f S₀ := by
    rw [hf_eq S₀, comp_rankOneCompact, map_smul, smul_eq_mul]; nlinarith
  ext S
  suffices hforall : ∀ ε : ℝ, 0 < ε → |f₁ S - f S| ≤ ε * (1 + 2 * |f S| / a) by
    by_contra hne
    have hpos : 0 < 1 + 2 * |f S| / a := by positivity
    have hbd := hforall (|f₁ S - f S| / (2 * (1 + 2 * |f S| / a))) (by positivity)
    have hmul : |f₁ S - f S| / (2 * (1 + 2 * |f S| / a)) * (1 + 2 * |f S| / a) =
        |f₁ S - f S| / 2 := by field_simp [hpos.ne']
    rw [hmul] at hbd; linarith [abs_pos.mpr (sub_ne_zero.mpr hne)]
  intro ε hε
  let wₓ := StrongDual.toWeakDual x₀Star2
  let wᵧ := StrongDual.toWeakDual y₀Star
  let O_sub : Set ↥K₀ := {p | |Φ S p - f S| < ε ∧ |Φ S₀ p - f S₀| < ε}
  have hO_sub_open : IsOpen O_sub :=
    (isOpen_lt ((Φ S).continuous.sub continuous_const).abs continuous_const).inter
      (isOpen_lt ((Φ S₀).continuous.sub continuous_const).abs continuous_const)
  obtain ⟨O_amb, hO_amb_open, hO_eq⟩ := isOpen_induced_iff.mp hO_sub_open
  have hw_mem_O : (wₓ, wᵧ) ∈ O_amb := by
    have hw_K₀ : (wₓ, wᵧ) ∈ K₀ := (mem_compactOperatorDualUnitBallProd X Y (wₓ, wᵧ)).mpr
      ⟨by simp [wₓ, hx₀_norm.le], by simp [wᵧ, hy₀_norm.le]⟩
    have hp : (⟨(wₓ, wᵧ), hw_K₀⟩ : ↥K₀) ∈ O_sub :=
      ⟨by rw [hf_eq S]; simp [Φ, wₓ, wᵧ, hε], by rw [hf_eq S₀]; simp [Φ, wₓ, wᵧ, hε]⟩
    rwa [← hO_eq] at hp
  obtain ⟨Gₓ, Gᵧ, hGₓ_open, hGᵧ_open, hwₓ_Gₓ, hwᵧ_Gᵧ, hG_sub⟩ :=
    isOpen_prod_iff.mp hO_amb_open wₓ wᵧ hw_mem_O
  obtain ⟨UPos, U₁, phiPos, phiNeg, _, hU₁_open, hwₓ_U₁, _, hUPos_Gₓ, hUPos_disj,
      hphiPos_range, hphiNeg_range, hphiPos_zero, hphiNeg_zero, hphi_one⟩ :=
    exists_cutoff_pair_around_extreme hx₀_norm hGₓ_open hwₓ_Gₓ
  obtain ⟨VPos, V₁, psiPos, psiNeg, _, hV₁_open, hwᵧ_V₁, _, hVPos_Gᵧ, hVPos_disj,
      hpsiPos_range, hpsiNeg_range, hpsiPos_zero, hpsiNeg_zero, hpsi_one⟩ :=
    exists_cutoff_pair_around_extreme hy₀_norm hGᵧ_open hwᵧ_Gᵧ
  have hphi_sum_Icc := sum_cutoff_mem_Icc hphiPos_range hphiNeg_range hUPos_disj
    hphiPos_zero hphiNeg_zero
  have hpsi_sum_Icc := sum_cutoff_mem_Icc hpsiPos_range hpsiNeg_range hVPos_disj
    hpsiPos_zero hpsiNeg_zero
  let phiRem : C(↥K_X, ℝ) := 1 - (phiPos + phiNeg)
  let psiRem : C(↥K_Y, ℝ) := 1 - (psiPos + psiNeg)
  have hphiRem_range : ∀ u, phiRem u ∈ Set.Icc (0 : ℝ) 1 := fun u ↦
    ⟨sub_nonneg.mpr (hphi_sum_Icc u).2, sub_le_self 1 (hphi_sum_Icc u).1⟩
  have hpsiRem_range : ∀ v, psiRem v ∈ Set.Icc (0 : ℝ) 1 := fun v ↦
    ⟨sub_nonneg.mpr (hpsi_sum_Icc v).2, sub_le_self 1 (hpsi_sum_Icc v).1⟩
  obtain ⟨hΛ₁_X, hΛ₂_X⟩ := mulLeft_both_eq_zero_of_sum ha hb hab hΛ_norm hΛ₁_le hΛ₂_le
    (fun p ↦ hphiRem_range (π_X p)) <|
    cutoff_vanish_X_of_extreme hx₀_ext hy₀_norm hΛ_le hΛ_comp π_X (fun _ ↦ rfl)
      U₁ hU₁_open hwₓ_U₁ phiRem hphiRem_range hphi_one
  obtain ⟨hΛ₁_Y, hΛ₂_Y⟩ := mulLeft_both_eq_zero_of_sum ha hb hab hΛ_norm hΛ₁_le hΛ₂_le
    (fun p ↦ hpsiRem_range (π_Y p)) <|
    cutoff_vanish_Y_of_extreme hx₀_norm hy₀_ext hΛ_le hΛ_comp π_Y (fun _ ↦ rfl)
      V₁ hV₁_open hwᵧ_V₁ psiRem hpsiRem_range hpsi_one
  let pPos : C(↥K₀, ℝ) := phiPos.comp π_X * psiPos.comp π_Y + phiNeg.comp π_X * psiNeg.comp π_Y
  let pNeg : C(↥K₀, ℝ) := phiPos.comp π_X * psiNeg.comp π_Y + phiNeg.comp π_X * psiPos.comp π_Y
  have hcut : ∀ μ : StrongDual ℝ C(↥K₀, ℝ),
      mulLeftCMapCLM μ (phiRem.comp π_X) = 0 → mulLeftCMapCLM μ (psiRem.comp π_Y) = 0 →
      ∀ g : C(↥K₀, ℝ), μ ((pPos + pNeg) * g) = μ g := fun μ hμX hμY g ↦ by
    let sX := phiPos.comp π_X + phiNeg.comp π_X
    have hdec : g - (pPos + pNeg) * g = phiRem.comp π_X * g + psiRem.comp π_Y * (sX * g) := by
      ext p; simp only [_root_.sub_apply, _root_.add_apply, _root_.mul_apply,
        ContinuousMap.comp_apply, phiRem, psiRem, sX, pPos, pNeg, FunLike.coe_one,
        Pi.one_apply]; ring
    have h1 : μ (phiRem.comp π_X * g) = 0 := DFunLike.congr_fun hμX g
    have h2 : μ (psiRem.comp π_Y * (sX * g)) = 0 := DFunLike.congr_fun hμY (sX * g)
    exact (sub_eq_zero.mp (by rw [← map_sub, hdec, map_add, h1, h2, add_zero])).symm
  have hp_diff_norm : ‖pPos - pNeg‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr fun p ↦ by
    change |(pPos - pNeg) p| ≤ 1
    have hfac : (pPos - pNeg) p = (phiPos (π_X p) - phiNeg (π_X p)) *
        (psiPos (π_Y p) - psiNeg (π_Y p)) := by
      simp only [pPos, pNeg, _root_.sub_apply, _root_.add_apply,
        _root_.mul_apply, ContinuousMap.comp_apply]; ring
    have hX : |phiPos (π_X p) - phiNeg (π_X p)| ≤ 1 := abs_le.mpr
      ⟨by linarith [(hphiPos_range (π_X p)).1, (hphiNeg_range (π_X p)).2],
       by linarith [(hphiPos_range (π_X p)).2, (hphiNeg_range (π_X p)).1]⟩
    have hY : |psiPos (π_Y p) - psiNeg (π_Y p)| ≤ 1 := abs_le.mpr
      ⟨by linarith [(hpsiPos_range (π_Y p)).1, (hpsiNeg_range (π_Y p)).2],
       by linarith [(hpsiPos_range (π_Y p)).2, (hpsiNeg_range (π_Y p)).1]⟩
    rw [hfac, abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hX).trans hY
  have hosc : ∀ T : ↥(compactOperator (RingHom.id ℝ) X Y),
      (∀ p : ↥K₀, p.val.1 ∈ Gₓ ∧ p.val.2 ∈ Gᵧ → |Φ T p - f T| < ε) →
      ‖(pPos + pNeg) * Φ T - f T • (pPos - pNeg)‖ ≤ ε := fun T hT_G ↦
    (ContinuousMap.norm_le _ hε.le).mpr fun p ↦ by
      change |(pPos + pNeg) p * Φ T p - f T * (pPos - pNeg) p| ≤ ε
      let u := π_X p; let v := π_Y p
      have hrew : (pPos + pNeg) p * Φ T p - f T * (pPos - pNeg) p =
          phiPos u * psiPos v * (Φ T p - (1 * 1) * f T) +
          phiNeg u * psiNeg v * (Φ T p - ((-1) * (-1)) * f T) +
          phiPos u * psiNeg v * (Φ T p - (1 * (-1)) * f T) +
          phiNeg u * psiPos v * (Φ T p - ((-1) * 1) * f T) := by
        simp only [pPos, pNeg, u, v, _root_.add_apply, _root_.sub_apply,
          _root_.mul_apply, ContinuousMap.comp_apply]; ring
      have hU₁ : ∀ x ∈ UPos, (1 : ℝ) • x ∈ Gₓ := fun x hx ↦ by rw [one_smul]; exact hUPos_Gₓ hx
      have hU₂ : ∀ x ∈ -UPos, (-1 : ℝ) • x ∈ Gₓ :=
        fun x hx ↦ by rw [neg_one_smul]; exact hUPos_Gₓ (Set.mem_neg.mp hx)
      have hV₁ : ∀ y ∈ VPos, (1 : ℝ) • y ∈ Gᵧ := fun y hy ↦ by rw [one_smul]; exact hVPos_Gᵧ hy
      have hV₂ : ∀ y ∈ -VPos, (-1 : ℝ) • y ∈ Gᵧ :=
        fun y hy ↦ by rw [neg_one_smul]; exact hVPos_Gᵧ (Set.mem_neg.mp hy)
      have hpp := abs_prod_cutoff_osc_le hT_G 1 1 (Or.inl rfl) (Or.inl rfl) hU₁ hV₁
        hphiPos_range hpsiPos_range hphiPos_zero hpsiPos_zero u v p rfl rfl
      have hmm := abs_prod_cutoff_osc_le hT_G (-1) (-1) (Or.inr rfl) (Or.inr rfl) hU₂ hV₂
        hphiNeg_range hpsiNeg_range hphiNeg_zero hpsiNeg_zero u v p rfl rfl
      have hpm := abs_prod_cutoff_osc_le hT_G 1 (-1) (Or.inl rfl) (Or.inr rfl) hU₁ hV₂
        hphiPos_range hpsiNeg_range hphiPos_zero hpsiNeg_zero u v p rfl rfl
      have hmp := abs_prod_cutoff_osc_le hT_G (-1) 1 (Or.inr rfl) (Or.inl rfl) hU₂ hV₁
        hphiNeg_range hpsiPos_range hphiNeg_zero hpsiPos_zero u v p rfl rfl
      have hsum_le : (phiPos u * psiPos v + phiNeg u * psiNeg v +
          phiPos u * psiNeg v + phiNeg u * psiPos v) * ε ≤ ε := by
        rw [show phiPos u * psiPos v + phiNeg u * psiNeg v +
            phiPos u * psiNeg v + phiNeg u * psiPos v =
            (phiPos u + phiNeg u) * (psiPos v + psiNeg v) by ring]
        have hprod_le : (phiPos u + phiNeg u) * (psiPos v + psiNeg v) ≤ 1 :=
          (mul_le_of_le_one_left (hpsi_sum_Icc v).1 (hphi_sum_Icc u).2).trans (hpsi_sum_Icc v).2
        exact (mul_le_mul_of_nonneg_right hprod_le hε.le).trans_eq (one_mul ε)
      rw [hrew]
      have h1234 := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add hpp hmm)) hpm)) hmp)
      exact h1234.trans (le_trans (le_of_eq (by ring)) hsum_le)
  have hS_G : ∀ p : ↥K₀, p.val.1 ∈ Gₓ ∧ p.val.2 ∈ Gᵧ → |Φ S p - f S| < ε := fun p hp ↦
    ((hO_eq ▸ hG_sub hp : p ∈ O_sub)).1
  have hS₀_G : ∀ p : ↥K₀, p.val.1 ∈ Gₓ ∧ p.val.2 ∈ Gᵧ → |Φ S₀ p - f S₀| < ε := fun p hp ↦
    ((hO_eq ▸ hG_sub hp : p ∈ O_sub)).2
  let α₁ : ℝ := Λ₁ (pPos - pNeg); let α₂ : ℝ := Λ₂ (pPos - pNeg)
  have hα₁_le : |α₁| ≤ 1 := (Λ₁.le_opNorm _).trans
    ((mul_le_mul hΛ₁_le hp_diff_norm (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hα₂_le : |α₂| ≤ 1 := (Λ₂.le_opNorm _).trans
    ((mul_le_mul hΛ₂_le hp_diff_norm (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hest : ∀ (g : StrongDual ℝ ↥(compactOperator (RingHom.id ℝ) X Y))
      (μ : StrongDual ℝ C(↥K₀, ℝ)), μ.comp Φ.toContinuousLinearMap = g → ‖μ‖ ≤ 1 →
      (∀ h : C(↥K₀, ℝ), μ ((pPos + pNeg) * h) = μ h) →
      ∀ (T : ↥(compactOperator (RingHom.id ℝ) X Y)),
      (∀ p : ↥K₀, p.val.1 ∈ Gₓ ∧ p.val.2 ∈ Gᵧ → |Φ T p - f T| < ε) →
      |g T - μ (pPos - pNeg) * f T| ≤ ε := fun g μ hμ_comp hμ_le hμ_cut T hT_G ↦ by
    have hEq : g T - μ (pPos - pNeg) * f T = μ ((pPos + pNeg) * Φ T - f T • (pPos - pNeg)) := by
      have hgT : g T = μ (Φ T) := by
        change g T = (μ.comp Φ.toContinuousLinearMap) T; rw [hμ_comp]
      rw [hgT, ← hμ_cut (Φ T), map_sub μ _ (f T • (pPos - pNeg)), map_smul, smul_eq_mul,
        mul_comm (f T)]
    rw [hEq]
    exact (μ.le_opNorm _).trans
      ((mul_le_mul hμ_le (hosc T hT_G) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  exact convex_approx_abs_sub_le ha hb (DFunLike.congr_fun hcomb S₀) hα₁_le hα₂_le hfS₀
    (hest f₁ Λ₁ hΛ₁_comp hΛ₁_le (hcut Λ₁ hΛ₁_X hΛ₁_Y) S hS_G)
    (hest f₁ Λ₁ hΛ₁_comp hΛ₁_le (hcut Λ₁ hΛ₁_X hΛ₁_Y) S₀ hS₀_G)
    (hest f₂ Λ₂ hΛ₂_comp hΛ₂_le (hcut Λ₂ hΛ₂_X hΛ₂_Y) S₀ hS₀_G) hab

/-- **Ruess--Stegall extreme-point theorem (nontrivial case)** under standard Lean axioms: for
nontrivial real normed spaces `X` and `Y`, a continuous linear functional
`f : StrongDual ℝ ↥(compactOperator (RingHom.id ℝ) X Y)` lies in
`(Metric.closedBall 0 1).extremePoints ℝ` if and only if there exist extreme points
`xStar2 ∈ (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1).extremePoints ℝ` and
`yStar ∈ (Metric.closedBall (0 : StrongDual ℝ Y) 1).extremePoints ℝ` such that
`f S = xStar2 (yStar.comp S.val)` for all compact operators `S`. -/
theorem ruess_stegall_extremePoints_compactOperator_dual_of_nontrivial
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Nontrivial Y]
    {f : StrongDual ℝ ↥(compactOperator (RingHom.id ℝ) X Y)} :
    f ∈ (Metric.closedBall
      (0 : StrongDual ℝ ↥(compactOperator (RingHom.id ℝ) X Y)) 1).extremePoints ℝ ↔
      ∃ xStar2 ∈ (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1).extremePoints ℝ,
        ∃ yStar ∈ (Metric.closedBall (0 : StrongDual ℝ Y) 1).extremePoints ℝ,
        ∀ S : ↥(compactOperator (RingHom.id ℝ) X Y), f S = xStar2 (yStar.comp S.val) :=
  ⟨mem_extremePoints_compactOperator_dual_subset_of_nontrivial,
    fun ⟨_, hx, _, hy, heq⟩ ↦ compactOperator_dual_mem_extremePoints_of_nontrivial hx hy heq⟩

end RuessStegallNontrivial

end ContinuousLinearMap

end
