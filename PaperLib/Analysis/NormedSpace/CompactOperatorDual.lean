module

public import PaperLib.Analysis.Normed.MStructureExtreme
public import PaperLib.Analysis.NormedSpace.MultiSmooth
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import PaperLib.Analysis.Convex.Minkowski
import PaperLib.Analysis.NormedSpace.CompactOperatorEmbedding
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Dual Extreme Points of Compact Operators and Multi-Smoothness Restriction

This module develops the dual geometry of spaces of compact linear operators
`compactOperator (RingHom.id ℝ) X Y`, the submodule multi-smoothness restriction bridge, the
Ruess--Stegall characterization of extreme points of the dual closed unit ball of compact
operators under standard Lean axioms, and base-case and sharpness witnesses:

1. **Compact-operator elementary dual tensor**: for real seminormed spaces `X` and `Y`,
   `ContinuousLinearMap.compactOperatorDualTensor xStar2 yStar` is the continuous linear
   functional `S ↦ xStar2 (yStar.comp S.1)` on `↥(compactOperator (RingHom.id ℝ) X Y)`. We
   establish its bilinearity, evaluation on rank-one compact operators `xStar.smulRight y`
   (`isCompactOperator_smulRight`), exact operator norm `‖xStar2‖ * ‖yStar‖`, and compatibility
   with `ContinuousLinearMap.dualTensor` via `NormedSpace.inclusionInDoubleDual` and
   `Submodule.dualRestrictL`.
2. **Multi-smoothness restriction bridge**: for any real submodule `K : Submodule ℝ E` and `u : K`,
   `NormedSpace.IsFiniteMultiSmooth (u : E)` descends to `NormedSpace.IsFiniteMultiSmooth u` via
   Hahn--Banach extension (`NormedSpace.IsFiniteMultiSmooth.of_submodule_coe`), specializing to
   `NormedSpace.IsFiniteMultiSmooth.compactOperatorSubtype`.
3. **Ruess--Stegall theorem and corollaries (standard Lean axioms)**: complete proof of
   `ContinuousLinearMap.ruess_stegall_extremePoints_compactOperator_dual` (Ruess--Stegall, 1982,
   Theorem 1.3 and Corollary 1.4) for arbitrary real normed spaces `X` and `Y` under standard
   Lean axioms, together with its consequences for membership, reflexive domains, and positive
   convex decompositions of norming states of finite-order multi-smooth compact operators.
4. **Base-case and sharpness witnesses (standard Lean axioms)**: for `X = ℝ`,
   `compactOperator (RingHom.id ℝ) ℝ Y` is linearly isometric to `Y` and the Ruess--Stegall
   identity holds unconditionally (`extremePoints_compactOperator_dual_real_left`). On
   `PiLp 1 (fun _ : Fin 2 ↦ ℝ)`, the midpoint `WithLp.toLp 1 ![(1 / 2 : ℝ), 1 / 2]` yields a
   unit-norm elementary tensor failing to be an extreme point.

## Main declarations

* `ContinuousLinearMap.isCompactOperator_smulRight`,
  `ContinuousLinearMap.compactOperatorDualTensor`,
  `ContinuousLinearMap.compactOperatorDualTensor_def`,
  `ContinuousLinearMap.compactOperatorDualTensor_apply`,
  `ContinuousLinearMap.compactOperatorDualTensor_apply_smulRight`,
  `ContinuousLinearMap.norm_compactOperatorDualTensor_le`,
  `ContinuousLinearMap.norm_compactOperatorDualTensor`,
  `ContinuousLinearMap.compactOperatorDualTensor_inclusionInDoubleDual`: elementary dual tensors on
  compact operators and their algebraic, rank-one, norm, and bidual API.
* `Submodule.normingStates_subset_image_dualRestrictL`,
  `NormedSpace.IsFiniteMultiSmooth.of_submodule_coe`,
  `NormedSpace.IsFiniteMultiSmooth.compactOperatorSubtype`: Hahn--Banach restriction of norming
  states and descent of finite-order multi-smoothness to submodules and compact operators.
* `ContinuousLinearMap.ruess_stegall_extremePoints_compactOperator_dual`,
  `ContinuousLinearMap.mem_extremePoints_compactOperator_dual_iff`,
  `ContinuousLinearMap.extremePoints_compactOperator_dual_of_surjective_inclusionInDoubleDual`,
  `NormedSpace.IsFiniteMultiSmooth.exists_pos_sum_compactOperatorDualTensor`: Ruess--Stegall
  extreme-point theorem and corollaries.
* `ContinuousLinearMap.compactOperatorRealLeftEquiv`,
  `ContinuousLinearMap.extremePoints_compactOperator_dual_real_left`,
  `ContinuousLinearMap.compactOperatorDualTensor_midpoint_piLp_one_not_mem_extremePoints`:
  unconditional `X = ℝ` base case and `ℓ₁²` midpoint sharpness witness.

## References

* Arpita Mal, *An approximation problem in the space of bounded operators*, arXiv:2203.10266
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Metric Set

namespace ContinuousLinearMap

/-! ### 1. Rank-one compact operators and elementary dual tensors -/

section RankOneCompact

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜] [LocallyCompactSpace 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Every rank-one continuous linear map `xStar.smulRight y` over a locally compact field is a
compact operator. -/
theorem isCompactOperator_smulRight (xStar : StrongDual 𝕜 X) (y : Y) :
    IsCompactOperator (xStar.smulRight y) := by
  have hle : LinearMap.range ((xStar.smulRight y : X →L[𝕜] Y) : X →ₗ[𝕜] Y) ≤
      Submodule.span 𝕜 ({y} : Set Y) := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton y))
  have : FiniteDimensional 𝕜 (Submodule.span 𝕜 ({y} : Set Y)) := by infer_instance
  have : FiniteDimensional 𝕜
      (LinearMap.range ((xStar.smulRight y : X →L[𝕜] Y) : X →ₗ[𝕜] Y)) :=
    Submodule.finiteDimensional_of_le hle
  exact LinearMap.HasFiniteRange.isCompactOperator (Module.Finite.iff_fg.mp this)

end RankOneCompact

section CompactOperatorDualTensor

variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Elementary dual tensor `xStar2 ⊗ yStar` on `↥(compactOperator (RingHom.id ℝ) X Y)`, defined
by `S ↦ xStar2 (yStar.comp S.1)`. -/
noncomputable def compactOperatorDualTensor
    (xStar2 : StrongDual ℝ (StrongDual ℝ X)) (yStar : StrongDual ℝ Y) :
    StrongDual ℝ ↥(compactOperator (RingHom.id ℝ) X Y) :=
  LinearMap.mkContinuous
    { toFun := fun S ↦ xStar2 (yStar.comp S.val)
      map_add' := fun S T ↦ by
        change xStar2 (yStar.comp (S.val + T.val)) =
          xStar2 (yStar.comp S.val) + xStar2 (yStar.comp T.val)
        rw [ContinuousLinearMap.comp_add, map_add]
      map_smul' := fun c S ↦ by
        change xStar2 (yStar.comp (c • S.val)) = c • xStar2 (yStar.comp S.val)
        rw [ContinuousLinearMap.comp_smul, map_smul] }
    (‖xStar2‖ * ‖yStar‖)
    fun S ↦ (xStar2.le_opNorm _).trans <| by
      have h1 : ‖yStar.comp S.val‖ ≤ ‖yStar‖ * ‖S‖ := yStar.opNorm_comp_le S.val
      calc
        ‖xStar2‖ * ‖yStar.comp S.val‖ ≤ ‖xStar2‖ * (‖yStar‖ * ‖S‖) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg xStar2)
        _ = ‖xStar2‖ * ‖yStar‖ * ‖S‖ := (mul_assoc _ _ _).symm

/-- Definitional formula for `ContinuousLinearMap.compactOperatorDualTensor`. -/
theorem compactOperatorDualTensor_def
    (xStar2 : StrongDual ℝ (StrongDual ℝ X)) (yStar : StrongDual ℝ Y) :
    (compactOperatorDualTensor xStar2 yStar :
      ↥(compactOperator (RingHom.id ℝ) X Y) → ℝ) =
      fun S ↦ xStar2 (yStar.comp S.val) := by
  rfl

/-- Evaluation formula for `ContinuousLinearMap.compactOperatorDualTensor`. -/
@[simp, grind =]
theorem compactOperatorDualTensor_apply
    (xStar2 : StrongDual ℝ (StrongDual ℝ X)) (yStar : StrongDual ℝ Y)
    (S : ↥(compactOperator (RingHom.id ℝ) X Y)) :
    compactOperatorDualTensor xStar2 yStar S = xStar2 (yStar.comp S.val) := by
  rfl

/-- Additivity of `ContinuousLinearMap.compactOperatorDualTensor` in the first argument. -/
theorem compactOperatorDualTensor_add_left
    (x₁ x₂ : StrongDual ℝ (StrongDual ℝ X)) (yStar : StrongDual ℝ Y) :
    compactOperatorDualTensor (x₁ + x₂) yStar =
      compactOperatorDualTensor x₁ yStar + compactOperatorDualTensor x₂ yStar := by
  ext S
  simp

/-- Additivity of `ContinuousLinearMap.compactOperatorDualTensor` in the second argument. -/
theorem compactOperatorDualTensor_add_right
    (xStar2 : StrongDual ℝ (StrongDual ℝ X)) (y₁ y₂ : StrongDual ℝ Y) :
    compactOperatorDualTensor xStar2 (y₁ + y₂) =
      compactOperatorDualTensor xStar2 y₁ + compactOperatorDualTensor xStar2 y₂ := by
  ext S
  simp [ContinuousLinearMap.add_comp]

/-- Scalar homogeneity of `ContinuousLinearMap.compactOperatorDualTensor` in the first
argument. -/
@[simp]
theorem compactOperatorDualTensor_smul_left
    (c : ℝ) (xStar2 : StrongDual ℝ (StrongDual ℝ X)) (yStar : StrongDual ℝ Y) :
    compactOperatorDualTensor (c • xStar2) yStar =
      c • compactOperatorDualTensor xStar2 yStar := by
  ext S
  simp

/-- Scalar homogeneity of `ContinuousLinearMap.compactOperatorDualTensor` in the second
argument. -/
@[simp]
theorem compactOperatorDualTensor_smul_right
    (c : ℝ) (xStar2 : StrongDual ℝ (StrongDual ℝ X)) (yStar : StrongDual ℝ Y) :
    compactOperatorDualTensor xStar2 (c • yStar) =
      c • compactOperatorDualTensor xStar2 yStar := by
  ext S
  simp [ContinuousLinearMap.smul_comp]

/-- Negation in the first argument of `ContinuousLinearMap.compactOperatorDualTensor`. -/
@[simp]
theorem compactOperatorDualTensor_neg_left
    (xStar2 : StrongDual ℝ (StrongDual ℝ X)) (yStar : StrongDual ℝ Y) :
    compactOperatorDualTensor (-xStar2) yStar = -compactOperatorDualTensor xStar2 yStar := by
  ext S
  simp

/-- Negation in the second argument of `ContinuousLinearMap.compactOperatorDualTensor`. -/
@[simp]
theorem compactOperatorDualTensor_neg_right
    (xStar2 : StrongDual ℝ (StrongDual ℝ X)) (yStar : StrongDual ℝ Y) :
    compactOperatorDualTensor xStar2 (-yStar) = -compactOperatorDualTensor xStar2 yStar := by
  ext S
  simp [ContinuousLinearMap.neg_comp]

/-- Zero in the first argument of `ContinuousLinearMap.compactOperatorDualTensor`. -/
@[simp]
theorem compactOperatorDualTensor_zero_left (yStar : StrongDual ℝ Y) :
    compactOperatorDualTensor (0 : StrongDual ℝ (StrongDual ℝ X)) yStar = 0 := by
  ext S
  simp

/-- Zero in the second argument of `ContinuousLinearMap.compactOperatorDualTensor`. -/
@[simp]
theorem compactOperatorDualTensor_zero_right (xStar2 : StrongDual ℝ (StrongDual ℝ X)) :
    compactOperatorDualTensor xStar2 (0 : StrongDual ℝ Y) = 0 := by
  ext S
  simp [ContinuousLinearMap.zero_comp]

/-- Evaluating `compactOperatorDualTensor xStar2 yStar` on a rank-one compact operator
`xStar.smulRight y` yields `yStar y * xStar2 xStar`. -/
theorem compactOperatorDualTensor_apply_smulRight
    (xStar2 : StrongDual ℝ (StrongDual ℝ X)) (yStar : StrongDual ℝ Y)
    (xStar : StrongDual ℝ X) (y : Y) :
    compactOperatorDualTensor xStar2 yStar
      ⟨xStar.smulRight y, isCompactOperator_smulRight xStar y⟩ =
      yStar y * xStar2 xStar := by
  have hcomp : yStar.comp (xStar.smulRight y) = yStar y • xStar := by
    ext x
    simp [mul_comm]
  rw [compactOperatorDualTensor_apply, hcomp, map_smul, smul_eq_mul]

/-- Operator norm upper bound for `ContinuousLinearMap.compactOperatorDualTensor`. -/
theorem norm_compactOperatorDualTensor_le
    (xStar2 : StrongDual ℝ (StrongDual ℝ X)) (yStar : StrongDual ℝ Y) :
    ‖compactOperatorDualTensor xStar2 yStar‖ ≤ ‖xStar2‖ * ‖yStar‖ :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg xStar2) (norm_nonneg yStar)) _

/-- Exact operator norm of `ContinuousLinearMap.compactOperatorDualTensor xStar2 yStar`,
established by testing on rank-one compact operators `xStar.smulRight y`. -/
theorem norm_compactOperatorDualTensor
    (xStar2 : StrongDual ℝ (StrongDual ℝ X)) (yStar : StrongDual ℝ Y) :
    ‖compactOperatorDualTensor xStar2 yStar‖ = ‖xStar2‖ * ‖yStar‖ := by
  refine le_antisymm (norm_compactOperatorDualTensor_le xStar2 yStar) ?_
  rcases eq_or_lt_of_le (norm_nonneg yStar) with hy | hy
  · rw [← hy, mul_zero]
    exact norm_nonneg _
  · refine (le_div_iff₀ hy).mp (xStar2.opNorm_le_bound (by positivity) fun xStar ↦ ?_)
    rw [div_mul_eq_mul_div, le_div_iff₀ hy]
    rcases eq_or_lt_of_le (norm_nonneg (xStar2 xStar)) with hx | hx
    · rw [← hx, zero_mul]
      positivity
    · have hybound : ‖yStar‖ ≤
          ‖compactOperatorDualTensor xStar2 yStar‖ * ‖xStar‖ / ‖xStar2 xStar‖ := by
        refine yStar.opNorm_le_bound (by positivity) fun y ↦ ?_
        let S : ↥(compactOperator (RingHom.id ℝ) X Y) :=
          ⟨xStar.smulRight y, isCompactOperator_smulRight xStar y⟩
        have hSnorm : ‖S‖ ≤ ‖xStar‖ * ‖y‖ := by
          change ‖xStar.smulRight y‖ ≤ ‖xStar‖ * ‖y‖
          exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ by
            simp only [smulRight_apply, norm_smul, Real.norm_eq_abs]
            calc
              |xStar x| * ‖y‖ ≤ (‖xStar‖ * ‖x‖) * ‖y‖ :=
                mul_le_mul_of_nonneg_right (xStar.le_opNorm x) (norm_nonneg y)
              _ = ‖xStar‖ * ‖y‖ * ‖x‖ := by ring
        have hcalc : ‖yStar y‖ * ‖xStar2 xStar‖ ≤
            ‖compactOperatorDualTensor xStar2 yStar‖ * ‖xStar‖ * ‖y‖ := by
          calc
            ‖yStar y‖ * ‖xStar2 xStar‖ = ‖yStar y * xStar2 xStar‖ := (norm_mul _ _).symm
            _ = ‖compactOperatorDualTensor xStar2 yStar S‖ := by
              rw [compactOperatorDualTensor_apply_smulRight]
            _ ≤ ‖compactOperatorDualTensor xStar2 yStar‖ * ‖S‖ :=
              (compactOperatorDualTensor xStar2 yStar).le_opNorm S
            _ ≤ ‖compactOperatorDualTensor xStar2 yStar‖ * (‖xStar‖ * ‖y‖) :=
              mul_le_mul_of_nonneg_left hSnorm (norm_nonneg _)
            _ = ‖compactOperatorDualTensor xStar2 yStar‖ * ‖xStar‖ * ‖y‖ :=
              (mul_assoc _ _ _).symm
        rw [div_mul_eq_mul_div, le_div_iff₀ hx]
        exact hcalc
      have hmul := (le_div_iff₀ hx).mp hybound
      rwa [mul_comm ‖xStar2 xStar‖ ‖yStar‖]

/-- Compatibility between `compactOperatorDualTensor` along `NormedSpace.inclusionInDoubleDual`
and restricting `ContinuousLinearMap.dualTensor` to compact operators. -/
theorem compactOperatorDualTensor_inclusionInDoubleDual (x : X) (yStar : StrongDual ℝ Y) :
    compactOperatorDualTensor (NormedSpace.inclusionInDoubleDual ℝ X x) yStar =
      (compactOperator (RingHom.id ℝ) X Y).dualRestrictL (dualTensor yStar x) := by
  ext S
  rfl

end CompactOperatorDualTensor

end ContinuousLinearMap

/-! ### 2. Multi-smoothness restriction bridge -/

namespace Submodule

/-- Hahn--Banach restriction surjectivity on norming states: every norming state of `u : K`
on a real submodule `K ≤ E` is the restriction of a norming state of `(u : E)` on `E`. -/
theorem normingStates_subset_image_dualRestrictL
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Submodule ℝ E) (u : K) :
    PaperLib.BishopPhelpsBollobas.normingStates ℝ K u ⊆
      K.dualRestrictL '' PaperLib.BishopPhelpsBollobas.normingStates ℝ E (u : E) := by
  intro g hg
  rw [PaperLib.BishopPhelpsBollobas.mem_normingStates_iff] at hg
  obtain ⟨f, hfg, hfn⟩ := exists_extension_norm_eq K g
  refine ⟨f, PaperLib.BishopPhelpsBollobas.mem_normingStates_iff.mpr ⟨hfn.trans hg.1, ?_⟩, ?_⟩
  · have hfu := hfg u
    simpa using hfu.trans hg.2
  · ext z
    rw [Submodule.dualRestrictL_apply]
    exact hfg z

end Submodule

namespace NormedSpace

/-- Finite-order multi-smoothness descends from an ambient real normed space `E` to any
submodule `K : Submodule ℝ E`. -/
theorem IsFiniteMultiSmooth.of_submodule_coe
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Submodule ℝ E} (u : K) (hu : IsFiniteMultiSmooth (u : E)) :
    IsFiniteMultiSmooth u := by
  refine ⟨fun h0 ↦ hu.ne_zero (congrArg Subtype.val h0), ?_⟩
  have hfd : FiniteDimensional ℝ
      (Submodule.span ℝ (PaperLib.BishopPhelpsBollobas.normingStates ℝ E (u : E))) :=
    hu.span_finiteDimensional
  have hmap : FiniteDimensional ℝ
      ((Submodule.span ℝ (PaperLib.BishopPhelpsBollobas.normingStates ℝ E (u : E))).map
        K.dualRestrictL.toLinearMap) :=
    Module.Finite.map _ _
  have hle : Submodule.span ℝ (PaperLib.BishopPhelpsBollobas.normingStates ℝ K u) ≤
      (Submodule.span ℝ (PaperLib.BishopPhelpsBollobas.normingStates ℝ E (u : E))).map
        K.dualRestrictL.toLinearMap := by
    rw [LinearMap.map_span]
    exact Submodule.span_mono (K.normingStates_subset_image_dualRestrictL u)
  exact Submodule.finiteDimensional_of_le hle

/-- Specialization of `NormedSpace.IsFiniteMultiSmooth.of_submodule_coe` to the submodule of
compact operators `compactOperator (RingHom.id ℝ) X Y`. -/
theorem IsFiniteMultiSmooth.compactOperatorSubtype
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : X →L[ℝ] Y} (hT_comp : IsCompactOperator T) (hT_ms : IsFiniteMultiSmooth T) :
    IsFiniteMultiSmooth (⟨T, hT_comp⟩ : ↥(compactOperator (RingHom.id ℝ) X Y)) :=
  IsFiniteMultiSmooth.of_submodule_coe ⟨T, hT_comp⟩ hT_ms

end NormedSpace

/-! ### 3. Ruess--Stegall theorem and corollaries -/

section RuessStegall

universe u v

namespace ContinuousLinearMap

private lemma extremePoints_closedBall_strongDual_nonempty
    (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    ((Metric.closedBall (0 : StrongDual ℝ E) 1).extremePoints ℝ).Nonempty := by
  let B_w : Set (WeakDual ℝ E) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1
  have hB_ne : B_w.Nonempty := ⟨0, by simp [B_w]⟩
  obtain ⟨Λ₀, hΛ₀⟩ :=
    (WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) 1).extremePoints_nonempty hB_ne
  have himg : WeakDual.toStrongDual '' B_w = Metric.closedBall (0 : StrongDual ℝ E) 1 := by
    ext g
    simp only [Set.mem_image, B_w, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun ⟨x, hx, hxg⟩ ↦ hxg ▸ hx, fun hg ↦ ⟨StrongDual.toWeakDual g, hg, rfl⟩⟩
  refine ⟨WeakDual.toStrongDual Λ₀, ?_⟩
  rw [← himg, ← image_extremePoints]
  exact ⟨Λ₀, hΛ₀, rfl⟩

private lemma ruess_stegall_of_subsingleton
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hsub : Subsingleton X ∨ Subsingleton Y) :
    (Metric.closedBall
        (0 : StrongDual ℝ ↥(compactOperator (RingHom.id ℝ) X Y)) 1).extremePoints ℝ =
      {f | ∃ xStar2 ∈
          (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1).extremePoints ℝ,
        ∃ yStar ∈ (Metric.closedBall (0 : StrongDual ℝ Y) 1).extremePoints ℝ,
        f = compactOperatorDualTensor xStar2 yStar} := by
  have hK_sub : Subsingleton ↥(compactOperator (RingHom.id ℝ) X Y) :=
    ⟨fun S T ↦ Subtype.ext <| ContinuousLinearMap.ext fun x ↦ by
      rcases hsub with hX | hY
      · rw [@Subsingleton.elim _ hX x 0, map_zero, map_zero]
      · exact @Subsingleton.elim _ hY (S.val x) (T.val x)⟩
  have hK_dual_sub : Subsingleton (StrongDual ℝ ↥(compactOperator (RingHom.id ℝ) X Y)) :=
    ⟨fun f g ↦ ContinuousLinearMap.ext fun S ↦ by
      rw [@Subsingleton.elim _ hK_sub S 0, map_zero, map_zero]⟩
  obtain ⟨xStar2, hxStar2⟩ := extremePoints_closedBall_strongDual_nonempty (StrongDual ℝ X)
  obtain ⟨yStar, hyStar⟩ := extremePoints_closedBall_strongDual_nonempty Y
  have h0_ext : (0 : StrongDual ℝ ↥(compactOperator (RingHom.id ℝ) X Y)) ∈
      (Metric.closedBall
        (0 : StrongDual ℝ ↥(compactOperator (RingHom.id ℝ) X Y)) 1).extremePoints ℝ :=
    ⟨Metric.mem_closedBall_self zero_le_one, fun f₁ _ f₂ _ _ ↦
      @Subsingleton.elim _ hK_dual_sub f₁ 0⟩
  ext f
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro _
    exact ⟨xStar2, hxStar2, yStar, hyStar, @Subsingleton.elim _ hK_dual_sub f _⟩
  · rintro ⟨_, _, _, _, rfl⟩
    rw [@Subsingleton.elim _ hK_dual_sub (compactOperatorDualTensor _ _) 0]
    exact h0_ext

/-- **Ruess--Stegall extreme-point theorem** (W. M. Ruess and C. P. Stegall (1982), *Extreme
points in duals of operator spaces*, Math. Ann. **261**, 535--546, Theorem 1.3 and
Corollary 1.4): for real normed spaces `X` and `Y`, the extreme points of the closed dual unit
ball of `compactOperator (RingHom.id ℝ) X Y` are precisely the elementary dual tensors
`compactOperatorDualTensor xStar2 yStar` with `xStar2` extreme in the closed unit ball of `X**`
and `yStar` extreme in the closed unit ball of `Y*`. -/
theorem ruess_stegall_extremePoints_compactOperator_dual
    (X : Type u) (Y : Type v)
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    (Metric.closedBall
        (0 : StrongDual ℝ ↥(compactOperator (RingHom.id ℝ) X Y)) 1).extremePoints ℝ =
      {f | ∃ xStar2 ∈
          (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1).extremePoints ℝ,
        ∃ yStar ∈ (Metric.closedBall (0 : StrongDual ℝ Y) 1).extremePoints ℝ,
        f = compactOperatorDualTensor xStar2 yStar} := by
  rcases subsingleton_or_nontrivial X with hX | hX
  · exact ruess_stegall_of_subsingleton (Or.inl hX)
  · rcases subsingleton_or_nontrivial Y with hY | hY
    · exact ruess_stegall_of_subsingleton (Or.inr hY)
    · ext f
      simp only [Set.mem_ofPred_eq]
      rw [ruess_stegall_extremePoints_compactOperator_dual_of_nontrivial]
      constructor
      · rintro ⟨xStar2, hx, yStar, hy, heq⟩
        exact ⟨xStar2, hx, yStar, hy, ContinuousLinearMap.ext heq⟩
      · rintro ⟨xStar2, hx, yStar, hy, rfl⟩
        exact ⟨xStar2, hx, yStar, hy, fun _ ↦ rfl⟩

/-- Membership characterization of extreme points of the closed dual unit ball of compact
operators. -/
theorem mem_extremePoints_compactOperator_dual_iff
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : StrongDual ℝ ↥(compactOperator (RingHom.id ℝ) X Y)} :
    f ∈ (Metric.closedBall
      (0 : StrongDual ℝ ↥(compactOperator (RingHom.id ℝ) X Y)) 1).extremePoints ℝ ↔
      ∃ xStar2 ∈
          (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1).extremePoints ℝ,
        ∃ yStar ∈ (Metric.closedBall (0 : StrongDual ℝ Y) 1).extremePoints ℝ,
        f = compactOperatorDualTensor xStar2 yStar := by
  rw [ruess_stegall_extremePoints_compactOperator_dual X Y]
  rfl

/-- For a reflexive real normed domain `X` (`Function.Surjective (inclusionInDoubleDual ℝ X)`),
every extreme point of the dual unit ball of compact operators `X → Y` has the form
`compactOperatorDualTensor (inclusionInDoubleDual ℝ X x) yStar` with `x ∈ ext B_X` and
`yStar ∈ ext B_{Y*}`. -/
theorem extremePoints_compactOperator_dual_of_surjective_inclusionInDoubleDual
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hsurj : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) :
    (Metric.closedBall
        (0 : StrongDual ℝ ↥(compactOperator (RingHom.id ℝ) X Y)) 1).extremePoints ℝ =
      {f | ∃ x ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ,
        ∃ yStar ∈ (Metric.closedBall (0 : StrongDual ℝ Y) 1).extremePoints ℝ,
        f = compactOperatorDualTensor (NormedSpace.inclusionInDoubleDual ℝ X x) yStar} := by
  let e : X ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ X) :=
    LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi ℝ (E := X)) hsurj
  have he_apply : ∀ x : X, e x = NormedSpace.inclusionInDoubleDual ℝ X x := fun x ↦
    congrFun (LinearIsometryEquiv.coe_ofSurjective
      (NormedSpace.inclusionInDoubleDualLi ℝ (E := X)) hsurj) x
  have himg_ball : (e : X → StrongDual ℝ (StrongDual ℝ X)) '' Metric.closedBall (0 : X) 1 =
      Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1 := by
    ext xStar2
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [Metric.mem_closedBall, dist_zero_right, e.norm_map] using hx
    · intro hxStar2
      refine ⟨e.symm xStar2, ?_, e.apply_symm_apply xStar2⟩
      simpa [Metric.mem_closedBall, dist_zero_right, e.symm.norm_map] using hxStar2
  have himg_ext :
      (e : X → StrongDual ℝ (StrongDual ℝ X)) ''
          (Metric.closedBall (0 : X) 1).extremePoints ℝ =
        (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1).extremePoints ℝ := by
    rw [image_extremePoints, himg_ball]
  rw [ruess_stegall_extremePoints_compactOperator_dual X Y]
  ext f
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨xStar2, hxStar2, yStar, hyStar, rfl⟩
    rw [← himg_ext] at hxStar2
    rcases hxStar2 with ⟨x, hx, rfl⟩
    exact ⟨x, hx, yStar, hyStar, by rw [he_apply]⟩
  · rintro ⟨x, hx, yStar, hyStar, rfl⟩
    have hx2 : e x ∈
        (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1).extremePoints ℝ := by
      rw [← himg_ext]
      exact ⟨x, hx, rfl⟩
    exact ⟨e x, hx2, yStar, hyStar, by rw [he_apply]⟩

end ContinuousLinearMap

namespace NormedSpace

/-- Convex decomposition of norming states at a finite-order multi-smooth compact operator
`T_K`: every `f ∈ PaperLib.BishopPhelpsBollobas.normingStates ℝ _ T_K` is a strictly positive
convex combination of elementary compact-operator dual tensors
`compactOperatorDualTensor (xStar2 i) (yStar i)` whose components are extreme points and satisfy
`xStar2 i ((yStar i).comp T_K.1) = ‖T_K.1‖`. -/
theorem IsFiniteMultiSmooth.exists_pos_sum_compactOperatorDualTensor
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T_K : ↥(compactOperator (RingHom.id ℝ) X Y)} (hT : IsFiniteMultiSmooth T_K)
    {f : StrongDual ℝ ↥(compactOperator (RingHom.id ℝ) X Y)}
    (hf : f ∈ PaperLib.BishopPhelpsBollobas.normingStates ℝ
      ↥(compactOperator (RingHom.id ℝ) X Y) T_K) :
    ∃ (h : ℕ) (w : Fin h → ℝ)
      (xStar2 : Fin h → StrongDual ℝ (StrongDual ℝ X))
      (yStar : Fin h → StrongDual ℝ Y),
      0 < h ∧ (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
        (∀ i, xStar2 i ∈
          (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1).extremePoints ℝ) ∧
        (∀ i, yStar i ∈ (Metric.closedBall (0 : StrongDual ℝ Y) 1).extremePoints ℝ) ∧
        (∀ i, xStar2 i ((yStar i).comp T_K.val) = ‖T_K.val‖) ∧
        (∑ i, w i • ContinuousLinearMap.compactOperatorDualTensor (xStar2 i) (yStar i) = f) := by
  classical
  obtain ⟨h, w, g, hw_pos, hw_sum, hg_ns, hg_ball, hsum⟩ :=
    (BishopPhelpsBollobas.mem_normingStates_iff_exists_pos_sum_extremePoints
      hT.ne_zero hT.span_finiteDimensional).mp hf
  have hh_pos : 0 < h := by
    by_contra! hh
    have hh0 : h = 0 := by omega
    subst hh0
    simp at hw_sum
  have hrep : ∀ i : Fin h,
      ∃ xStar2 ∈ (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1).extremePoints ℝ,
        ∃ yStar ∈ (Metric.closedBall (0 : StrongDual ℝ Y) 1).extremePoints ℝ,
        g i = ContinuousLinearMap.compactOperatorDualTensor xStar2 yStar :=
    fun i ↦ ContinuousLinearMap.mem_extremePoints_compactOperator_dual_iff.mp (hg_ball i)
  let xStar2 : Fin h → StrongDual ℝ (StrongDual ℝ X) := fun i ↦ (hrep i).choose
  let yStar : Fin h → StrongDual ℝ Y := fun i ↦ (hrep i).choose_spec.2.choose
  have hxStar2 : ∀ i, xStar2 i ∈
      (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1).extremePoints ℝ :=
    fun i ↦ (hrep i).choose_spec.1
  have hyStar : ∀ i, yStar i ∈ (Metric.closedBall (0 : StrongDual ℝ Y) 1).extremePoints ℝ :=
    fun i ↦ (hrep i).choose_spec.2.choose_spec.1
  have hg_eq : ∀ i, g i = ContinuousLinearMap.compactOperatorDualTensor (xStar2 i) (yStar i) :=
    fun i ↦ (hrep i).choose_spec.2.choose_spec.2
  have hval : ∀ i, xStar2 i ((yStar i).comp T_K.val) = ‖T_K.val‖ := fun i ↦ by
    have hi := (PaperLib.BishopPhelpsBollobas.mem_normingStates_iff.mp
      (extremePoints_subset (hg_ns i))).2
    have hgi : ContinuousLinearMap.compactOperatorDualTensor (xStar2 i) (yStar i) T_K =
        g i T_K := by rw [← hg_eq i]
    calc
      xStar2 i ((yStar i).comp T_K.val) =
          ContinuousLinearMap.compactOperatorDualTensor (xStar2 i) (yStar i) T_K := rfl
      _ = g i T_K := hgi
      _ = ‖T_K‖ := by simpa using hi
      _ = ‖T_K.val‖ := rfl
  refine ⟨h, w, xStar2, yStar, hh_pos, hw_pos, hw_sum, hxStar2, hyStar, hval, ?_⟩
  simpa [hg_eq] using hsum

end NormedSpace

end RuessStegall

/-! ### 4. Base-case and sharpness witnesses (standard Lean axioms) -/

namespace ContinuousLinearMap

section BaseCaseAndSharpness

private noncomputable def dualEquivOfLinearIsometryEquiv
    {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) :
    StrongDual ℝ F ≃ₗᵢ[ℝ] StrongDual ℝ E where
  toFun g := g.comp (e : E →L[ℝ] F)
  invFun f := f.comp (e.symm : F →L[ℝ] E)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  left_inv g := by ext; simp
  right_inv f := by ext; simp
  norm_map' g := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun x ↦ ?_
      calc
        ‖g (e x)‖ ≤ ‖g‖ * ‖e x‖ := g.le_opNorm (e x)
        _ = ‖g‖ * ‖x‖ := by rw [e.norm_map]
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
      have heq : g y = (g.comp (e : E →L[ℝ] F)) (e.symm y) := by simp
      rw [heq]
      calc
        ‖(g.comp (e : E →L[ℝ] F)) (e.symm y)‖
          ≤ ‖g.comp (e : E →L[ℝ] F)‖ * ‖e.symm y‖ :=
            (g.comp (e : E →L[ℝ] F)).le_opNorm _
        _ = ‖g.comp (e : E →L[ℝ] F)‖ * ‖y‖ := by rw [e.symm.norm_map]

private lemma image_extremePoints_closedBall_of_linearIsometryEquiv
    {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) :
    (e : E → F) '' (Metric.closedBall (0 : E) 1).extremePoints ℝ =
      (Metric.closedBall (0 : F) 1).extremePoints ℝ := by
  have himg : (e : E → F) '' Metric.closedBall (0 : E) 1 = Metric.closedBall (0 : F) 1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [Metric.mem_closedBall, dist_zero_right, e.norm_map] using hx
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      simpa [Metric.mem_closedBall, dist_zero_right, e.symm.norm_map] using hy
  rw [image_extremePoints, himg]

private lemma neg_mem_extremePoints_closedBall
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ∈ (Metric.closedBall (0 : E) 1).extremePoints ℝ) :
    -x ∈ (Metric.closedBall (0 : E) 1).extremePoints ℝ := by
  let negEquiv : E ≃ₗ[ℝ] E :=
    { toFun := fun y ↦ -y
      invFun := fun y ↦ -y
      map_add' := neg_add
      map_smul' := fun c y ↦ (smul_neg c y).symm
      left_inv := neg_neg
      right_inv := neg_neg }
  have hball : (negEquiv : E → E) '' Metric.closedBall (0 : E) 1 =
      Metric.closedBall (0 : E) 1 := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa [negEquiv, Metric.mem_closedBall, dist_zero_right] using hz
    · intro hy
      refine ⟨-y, ?_, neg_neg y⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have heq : (negEquiv : E → E) '' (Metric.closedBall (0 : E) 1).extremePoints ℝ =
      (Metric.closedBall (0 : E) 1).extremePoints ℝ := by
    rw [image_extremePoints, hball]
  rw [← heq]
  exact ⟨x, hx, rfl⟩

private lemma extremePoints_closedBall_doubleDual_real :
    (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ ℝ)) 1).extremePoints ℝ =
      {NormedSpace.inclusionInDoubleDual ℝ ℝ 1,
        NormedSpace.inclusionInDoubleDual ℝ ℝ (-1)} := by
  have hsurj : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ ℝ) := by
    intro Φ
    refine ⟨Φ (ContinuousLinearMap.id ℝ ℝ), ContinuousLinearMap.ext fun f ↦ ?_⟩
    have hf : f = (f 1) • ContinuousLinearMap.id ℝ ℝ := by
      refine ContinuousLinearMap.ext fun t ↦ ?_
      have h1 : f (t • (1 : ℝ)) = t * f 1 := by rw [map_smul, smul_eq_mul]
      rw [smul_eq_mul, mul_one] at h1
      simpa [smul_eq_mul, mul_comm] using h1
    have hL : NormedSpace.inclusionInDoubleDual ℝ ℝ (Φ (ContinuousLinearMap.id ℝ ℝ)) f =
        f 1 * Φ (ContinuousLinearMap.id ℝ ℝ) := by
      change f (Φ (ContinuousLinearMap.id ℝ ℝ)) = f 1 * Φ (ContinuousLinearMap.id ℝ ℝ)
      conv_lhs => rw [hf]
      simp [smul_eq_mul]
    have hR : Φ f = f 1 * Φ (ContinuousLinearMap.id ℝ ℝ) := by
      conv_lhs => rw [hf]
      simp [map_smul, smul_eq_mul]
    exact hL.trans hR.symm
  let e : ℝ ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ ℝ) :=
    LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi ℝ (E := ℝ)) hsurj
  have he_apply : ∀ t : ℝ, e t = NormedSpace.inclusionInDoubleDual ℝ ℝ t := fun t ↦
    congrFun (LinearIsometryEquiv.coe_ofSurjective
      (NormedSpace.inclusionInDoubleDualLi ℝ (E := ℝ)) hsurj) t
  have himg := image_extremePoints_closedBall_of_linearIsometryEquiv e
  have hreal : (Metric.closedBall (0 : ℝ) 1).extremePoints ℝ = {-1, 1} := by
    rw [Real.closedBall_eq_Icc]
    norm_num [Set.extremePoints_Icc]
  rw [← himg, hreal]
  ext xStar2
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, he_apply]
  constructor
  · rintro ⟨t, rfl | rfl, rfl⟩
    · right; rfl
    · left; rfl
  · rintro (rfl | rfl)
    · exact ⟨1, Or.inr rfl, rfl⟩
    · exact ⟨-1, Or.inl rfl, rfl⟩

/-- Canonical linear isometric equivalence between `↥(compactOperator (RingHom.id ℝ) ℝ Y)` and
`Y`, given by evaluation at `1 : ℝ`. -/
def compactOperatorRealLeftEquiv
    (Y : Type*) [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] :
    ↥(compactOperator (RingHom.id ℝ) ℝ Y) ≃ₗᵢ[ℝ] Y where
  toFun A := A.val 1
  invFun y := ⟨toSpanSingleton ℝ y, isCompactOperator_of_locallyCompactSpace_rng _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv A := Subtype.ext <| ContinuousLinearMap.ext fun t ↦ by
    change toSpanSingleton ℝ (A.val 1) t = A.val t
    rw [toSpanSingleton_apply, ← map_smul, smul_eq_mul, mul_one]
  right_inv y := by
    change toSpanSingleton ℝ y 1 = y
    simp
  norm_map' A := by
    change ‖A.val 1‖ = ‖A.val‖
    refine le_antisymm ?_ ?_
    · simpa using A.val.le_opNorm (1 : ℝ)
    · refine A.val.opNorm_le_bound (norm_nonneg _) fun t ↦ ?_
      have ht : A.val t = t • A.val 1 := by
        rw [← map_smul, smul_eq_mul, mul_one]
      rw [ht, norm_smul, Real.norm_eq_abs, mul_comm]

/-- Evaluation of `ContinuousLinearMap.compactOperatorRealLeftEquiv` on a compact operator
`A : ℝ →L[ℝ] Y`. -/
@[simp]
theorem compactOperatorRealLeftEquiv_apply
    {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : ↥(compactOperator (RingHom.id ℝ) ℝ Y)) :
    compactOperatorRealLeftEquiv Y A = A.val 1 := by
  rfl

/-- Inverse evaluation of `ContinuousLinearMap.compactOperatorRealLeftEquiv` on `y : Y`. -/
@[simp]
theorem compactOperatorRealLeftEquiv_symm_apply
    {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (y : Y) :
    ((compactOperatorRealLeftEquiv Y).symm y : ℝ →L[ℝ] Y) = toSpanSingleton ℝ y := by
  rfl

/-- **Unconditional base case (`X = ℝ`) under standard Lean axioms**: for every real normed space
`Y`, the Ruess--Stegall extreme-point identity for
`StrongDual ℝ ↥(compactOperator (RingHom.id ℝ) ℝ Y)` holds unconditionally without any
completeness hypothesis on `Y` under standard Lean axioms. -/
theorem extremePoints_compactOperator_dual_real_left
    (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    (Metric.closedBall
        (0 : StrongDual ℝ ↥(compactOperator (RingHom.id ℝ) ℝ Y)) 1).extremePoints ℝ =
      {f | ∃ xStar2 ∈
          (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ ℝ)) 1).extremePoints ℝ,
        ∃ yStar ∈ (Metric.closedBall (0 : StrongDual ℝ Y) 1).extremePoints ℝ,
        f = compactOperatorDualTensor xStar2 yStar} := by
  let e : ↥(compactOperator (RingHom.id ℝ) ℝ Y) ≃ₗᵢ[ℝ] Y := compactOperatorRealLeftEquiv Y
  let eDual : StrongDual ℝ Y ≃ₗᵢ[ℝ]
      StrongDual ℝ ↥(compactOperator (RingHom.id ℝ) ℝ Y) :=
    dualEquivOfLinearIsometryEquiv e
  have heDual_eq : ∀ yStar : StrongDual ℝ Y,
      eDual yStar = compactOperatorDualTensor (NormedSpace.inclusionInDoubleDual ℝ ℝ 1) yStar :=
    fun yStar ↦ by
      ext A
      rfl
  have himg := image_extremePoints_closedBall_of_linearIsometryEquiv eDual
  have h1_ext : NormedSpace.inclusionInDoubleDual ℝ ℝ 1 ∈
      (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ ℝ)) 1).extremePoints ℝ := by
    rw [extremePoints_closedBall_doubleDual_real]
    exact Set.mem_insert _ _
  ext f
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hf
    rw [← himg] at hf
    rcases hf with ⟨yStar, hyStar, rfl⟩
    exact ⟨NormedSpace.inclusionInDoubleDual ℝ ℝ 1, h1_ext, yStar, hyStar, heDual_eq yStar⟩
  · rintro ⟨xStar2, hxStar2, yStar, hyStar, rfl⟩
    rw [extremePoints_closedBall_doubleDual_real] at hxStar2
    rcases hxStar2 with rfl | rfl
    · rw [← heDual_eq yStar, ← himg]
      exact ⟨yStar, hyStar, rfl⟩
    · have hneg_eq : compactOperatorDualTensor (NormedSpace.inclusionInDoubleDual ℝ ℝ (-1))
          yStar = eDual (-yStar) := by
        ext A
        have hA : A.val (-1 : ℝ) = -(A.val 1) := by simp
        change yStar (A.val (-1)) = -(yStar (e A))
        rw [hA, map_neg]
        rfl
      rw [hneg_eq, ← himg]
      exact ⟨-yStar, neg_mem_extremePoints_closedBall hyStar, rfl⟩

/-- **Sharpness witness (standard Lean axioms)**: on `X = PiLp 1 (fun _ : Fin 2 ↦ ℝ)` and
`Y = ℝ`, the unit-sphere midpoint `u = WithLp.toLp 1 ![(1 / 2 : ℝ), 1 / 2]` is not an extreme
point of `Metric.closedBall (0 : X) 1`, and the resulting unit-norm elementary tensor
`compactOperatorDualTensor (NormedSpace.inclusionInDoubleDual ℝ X u) (ContinuousLinearMap.id ℝ ℝ)`
is not an extreme point of the closed dual unit ball of compact operators `X → ℝ`. -/
theorem compactOperatorDualTensor_midpoint_piLp_one_not_mem_extremePoints :
    let X := PiLp 1 (fun _ : Fin 2 ↦ ℝ)
    let u : X := WithLp.toLp 1 ![(1 / 2 : ℝ), 1 / 2]
    let f : StrongDual ℝ ↥(compactOperator (RingHom.id ℝ) X ℝ) :=
      compactOperatorDualTensor (NormedSpace.inclusionInDoubleDual ℝ X u)
        (ContinuousLinearMap.id ℝ ℝ)
    ‖u‖ = 1 ∧
      u ∈ Metric.sphere (0 : X) 1 ∧
      u ∉ (Metric.closedBall (0 : X) 1).extremePoints ℝ ∧
      ‖f‖ = 1 ∧
      f ∉ (Metric.closedBall
        (0 : StrongDual ℝ ↥(compactOperator (RingHom.id ℝ) X ℝ)) 1).extremePoints ℝ := by
  intro X u f
  let e₀ : X := WithLp.toLp 1 ![(1 : ℝ), 0]
  let e₁ : X := WithLp.toLp 1 ![(0 : ℝ), 1]
  have hu_norm : ‖u‖ = 1 := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    simp [u]
    norm_num
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    simp [e₁]
  have hu_comb : (1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₁ = u := by
    refine PiLp.ext fun i ↦ ?_
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
    fin_cases i <;> simp [e₀, e₁, u, smul_eq_mul]
  have hu_seg : u ∈ openSegment ℝ e₀ e₁ :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hu_comb⟩
  have hu_not_ext : u ∉ (Metric.closedBall (0 : X) 1).extremePoints ℝ := by
    intro hmem
    have heq := hmem.2 (mem_closedBall_zero_iff.mpr he₀_norm.le)
      (mem_closedBall_zero_iff.mpr he₁_norm.le) hu_seg
    have h0 := congrArg (fun z : X ↦ z 0) heq
    simp [e₀, u] at h0
  have hnorm : ∀ z : X, ‖NormedSpace.inclusionInDoubleDual ℝ X z‖ = ‖z‖ := fun z ↦
    (NormedSpace.inclusionInDoubleDualLi ℝ (E := X)).norm_map z
  have hf_norm : ‖f‖ = 1 := by
    dsimp only [f]
    rw [norm_compactOperatorDualTensor, hnorm u, hu_norm, ContinuousLinearMap.norm_id, mul_one]
  let f₀ : StrongDual ℝ ↥(compactOperator (RingHom.id ℝ) X ℝ) :=
    compactOperatorDualTensor (NormedSpace.inclusionInDoubleDual ℝ X e₀)
      (ContinuousLinearMap.id ℝ ℝ)
  let f₁ : StrongDual ℝ ↥(compactOperator (RingHom.id ℝ) X ℝ) :=
    compactOperatorDualTensor (NormedSpace.inclusionInDoubleDual ℝ X e₁)
      (ContinuousLinearMap.id ℝ ℝ)
  have hf₀_mem : f₀ ∈ Metric.closedBall
      (0 : StrongDual ℝ ↥(compactOperator (RingHom.id ℝ) X ℝ)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_compactOperatorDualTensor, hnorm e₀,
      he₀_norm, ContinuousLinearMap.norm_id, mul_one]
  have hf₁_mem : f₁ ∈ Metric.closedBall
      (0 : StrongDual ℝ ↥(compactOperator (RingHom.id ℝ) X ℝ)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_compactOperatorDualTensor, hnorm e₁,
      he₁_norm, ContinuousLinearMap.norm_id, mul_one]
  have hf_comb : (1 / 2 : ℝ) • f₀ + (1 / 2 : ℝ) • f₁ = f := by
    dsimp only [f₀, f₁, f]
    rw [← compactOperatorDualTensor_smul_left, ← compactOperatorDualTensor_smul_left,
      ← compactOperatorDualTensor_add_left, ← map_smul, ← map_smul, ← map_add, hu_comb]
  have hf_not_ext : f ∉ (Metric.closedBall
      (0 : StrongDual ℝ ↥(compactOperator (RingHom.id ℝ) X ℝ)) 1).extremePoints ℝ := by
    intro hmem
    have heq := hmem.2 hf₀_mem hf₁_mem
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hf_comb⟩
    let p₀ : StrongDual ℝ X := PiLp.proj (𝕜 := ℝ) 1 (fun _ : Fin 2 ↦ ℝ) 0
    let S : ↥(compactOperator (RingHom.id ℝ) X ℝ) :=
      ⟨p₀.smulRight (1 : ℝ), isCompactOperator_smulRight p₀ 1⟩
    have hS := DFunLike.congr_fun heq S
    simp only [f₀, f, S, compactOperatorDualTensor_apply_smulRight,
      ContinuousLinearMap.id_apply, one_mul, NormedSpace.dual_def] at hS
    change e₀ 0 = u 0 at hS
    simp [e₀, u] at hS
  exact ⟨hu_norm, mem_sphere_zero_iff_norm.mpr hu_norm, hu_not_ext, hf_norm, hf_not_ext⟩

end BaseCaseAndSharpness

end ContinuousLinearMap

end
