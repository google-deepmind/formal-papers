module

public import PaperLib.Analysis.Normed.SingerExtreme
public import PaperLib.Analysis.PolyhedralBanach.ExtremeContraction
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import PaperLib.Analysis.LocallyConvex.MilmanConverse
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import Mathlib.Analysis.Normed.Module.WeakDual
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Extreme Functionals and Smoothness of Compact Operators

This module develops the extremal dual structure and pointwise norm-smoothness theory for spaces
of compact linear operators `compactOperator (RingHom.id 𝕜) X Y` over `𝕜 ∈ {ℝ, ℂ}`:

1. **Rank-one operators and rank-one evaluation functionals**
   (`ContinuousLinearMap.rankOneCompact`, `StrongDual.rankOneEval`): for `g : StrongDual 𝕜 X`,
   `y : Y`, `f : StrongDual 𝕜 Y`, and `x : X`, `rankOneCompact g y` defines the rank-one compact
   operator `z ↦ g z • y` of norm `‖g‖ * ‖y‖`, and `rankOneEval f x` defines the continuous
   linear functional `T ↦ f (T.1 x)` of norm `‖f‖ * ‖x‖`.
2. **Ruess--Stegall extreme-point characterization**
   (`StrongDual.mem_extremePoints_closedBall_compactOperator_iff`): when `X` is reflexive, the real
   extreme points of the closed dual unit ball of `compactOperator (RingHom.id 𝕜) X Y` are
   precisely the rank-one functionals `StrongDual.rankOneEval f x` with `x` a real extreme point
   of `Metric.closedBall (0 : X) 1` and `f` a real extreme point of
   `Metric.closedBall (0 : StrongDual 𝕜 Y) 1`.
3. **Norm attainment, pointwise smoothness, and Birkhoff--James orthogonality for compact
   operators** (`IsCompactOperator.normAttainmentSet_nonempty_of_reflexive`,
   `IsCompactOperator.isSmoothAt_iff_of_reflexive`,
   `IsCompactOperator.isBirkhoffOrthogonal_apply_of_isSmoothAt`): on a reflexive Banach space `X`,
   a compact operator `T` is smooth if and only if its norm-attainment set has the form
   `{c • x | ‖c‖ = 1}` for a unit vector `x` at which `T x` is smooth in `Y`; moreover,
   smoothness of `T` transfers `IsBirkhoffOrthogonal 𝕜 T S` to `IsBirkhoffOrthogonal 𝕜 (T x) (S x)`
   at any `x ∈ T.normAttainmentSet`.

## Main declarations

* `ContinuousLinearMap.rankOneCompact`, `ContinuousLinearMap.rankOneCompact_apply`,
  `ContinuousLinearMap.norm_rankOneCompact`
* `StrongDual.rankOneEval`, `StrongDual.rankOneEval_def`, `StrongDual.rankOneEval_apply`,
  `StrongDual.norm_rankOneEval_le`, `StrongDual.norm_rankOneEval`,
  `StrongDual.rankOneEval_apply_rankOneCompact`
* `StrongDual.mem_extremePoints_closedBall_compactOperator_iff`
* `IsCompactOperator.normAttainmentSet_nonempty_of_reflexive`,
  `IsCompactOperator.isSmoothAt_iff_of_reflexive`,
  `IsCompactOperator.isBirkhoffOrthogonal_apply_of_isSmoothAt`

## References

* Arpita Mal, *Min-max relations for tuples of operators in terms of component spaces*,
  arXiv:2503.10128 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped Pointwise

/-! ### Rank-one compact operators and rank-one evaluation functionals -/

section RankOne

variable {𝕜 X Y : Type*} [RCLike 𝕜]

namespace ContinuousLinearMap

variable [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The rank-one compact operator `z ↦ g z • y` in `compactOperator (RingHom.id 𝕜) X Y`
induced by `g : StrongDual 𝕜 X` and `y : Y`. -/
noncomputable def rankOneCompact (g : StrongDual 𝕜 X) (y : Y) :
    compactOperator (RingHom.id 𝕜) X Y :=
  ⟨g.smulRight y, by
    have hsub : LinearMap.range (g.smulRight y : X →ₗ[𝕜] Y) ≤ Submodule.span 𝕜 ({y} : Set Y) := by
      rintro _ ⟨x, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨g x, rfl⟩
    have hfin : (g.smulRight y : X →ₗ[𝕜] Y).HasFiniteRange :=
      (Submodule.fg_span_singleton y).of_le hsub
    exact hfin.isCompactOperator⟩

/-- Pointwise evaluation of `ContinuousLinearMap.rankOneCompact`. -/
@[simp, grind =]
theorem rankOneCompact_apply (g : StrongDual 𝕜 X) (y : Y) (x : X) :
    (rankOneCompact g y : X →L[𝕜] Y) x = g x • y := by
  rfl

/-- Operator norm of `ContinuousLinearMap.rankOneCompact`. -/
theorem norm_rankOneCompact (g : StrongDual 𝕜 X) (y : Y) :
    ‖rankOneCompact g y‖ = ‖g‖ * ‖y‖ := by
  change ‖g.smulRight y‖ = ‖g‖ * ‖y‖
  exact ContinuousLinearMap.norm_smulRight_apply g y

end ContinuousLinearMap

namespace StrongDual

section Seminormed

variable [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The rank-one continuous linear functional `T ↦ f (T x)` on
`compactOperator (RingHom.id 𝕜) X Y` induced by `f : StrongDual 𝕜 Y` and `x : X`. -/
noncomputable def rankOneEval (f : StrongDual 𝕜 Y) (x : X) :
    StrongDual 𝕜 (compactOperator (RingHom.id 𝕜) X Y) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ f (T.val x)
      map_add' := fun T₁ T₂ ↦ by simp
      map_smul' := fun c T ↦ by simp }
    (‖f‖ * ‖x‖)
    (fun T ↦ by
      calc ‖f (T.val x)‖ ≤ ‖f‖ * ‖T.val x‖ := f.le_opNorm (T.val x)
        _ ≤ ‖f‖ * (‖T.val‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left (T.val.le_opNorm x) (norm_nonneg f)
        _ = ‖f‖ * ‖x‖ * ‖T‖ := by change ‖f‖ * (‖T‖ * ‖x‖) = ‖f‖ * ‖x‖ * ‖T‖; ring)

/-- Definitional evaluation formula for `StrongDual.rankOneEval`. -/
theorem rankOneEval_def (f : StrongDual 𝕜 Y) (x : X)
    (T : compactOperator (RingHom.id 𝕜) X Y) :
    rankOneEval f x T = f (T.val x) := by
  rfl

/-- Evaluation of `StrongDual.rankOneEval` on a compact operator. -/
@[simp, grind =]
theorem rankOneEval_apply (f : StrongDual 𝕜 Y) (x : X)
    (T : compactOperator (RingHom.id 𝕜) X Y) :
    rankOneEval f x T = f (T.val x) := by
  rfl

/-- Upper bound `‖rankOneEval f x‖ ≤ ‖f‖ * ‖x‖`. -/
theorem norm_rankOneEval_le (f : StrongDual 𝕜 Y) (x : X) :
    ‖rankOneEval f x‖ ≤ ‖f‖ * ‖x‖ :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg f) (norm_nonneg x)) _

end Seminormed

section Normed

variable [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Pairing `StrongDual.rankOneEval f x` with `ContinuousLinearMap.rankOneCompact g y`. -/
theorem rankOneEval_apply_rankOneCompact (f : StrongDual 𝕜 Y) (x : X)
    (g : StrongDual 𝕜 X) (y : Y) :
    rankOneEval f x (ContinuousLinearMap.rankOneCompact g y) = g x * f y := by
  simp [rankOneEval_apply, ContinuousLinearMap.rankOneCompact_apply, map_smul, smul_eq_mul]

/-- Exact dual norm `‖rankOneEval f x‖ = ‖f‖ * ‖x‖` in normed spaces. -/
theorem norm_rankOneEval (f : StrongDual 𝕜 Y) (x : X) :
    ‖rankOneEval f x‖ = ‖f‖ * ‖x‖ := by
  refine le_antisymm (norm_rankOneEval_le f x) ?_
  by_cases hx : x = 0
  · simp [hx]
  · have hx_norm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    obtain ⟨g, hg_norm, hgx⟩ := exists_dual_vector 𝕜 x hx_norm_ne
    have hbound : ∀ y : Y, ‖(‖x‖ • f) y‖ ≤ ‖rankOneEval f x‖ * ‖y‖ := by
      intro y
      have h1 : ‖rankOneEval f x (ContinuousLinearMap.rankOneCompact g y)‖ ≤
          ‖rankOneEval f x‖ * ‖ContinuousLinearMap.rankOneCompact g y‖ :=
        (rankOneEval f x).le_opNorm _
      rw [rankOneEval_apply_rankOneCompact, hgx, ContinuousLinearMap.norm_rankOneCompact,
        hg_norm, one_mul, norm_mul, RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg x)] at h1
      simpa [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)] using h1
    have hf_le : ‖‖x‖ • f‖ ≤ ‖rankOneEval f x‖ :=
      (‖x‖ • f).opNorm_le_bound (norm_nonneg _) hbound
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x), mul_comm] at hf_le
    exact hf_le

end Normed

end StrongDual

end RankOne

/-! ### Ruess--Stegall characterization of extreme functionals on compact operators -/

section RuessStegall

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

private lemma eq_of_forall_strongDual_eq {u v : X}
    (h : ∀ g : StrongDual 𝕜 X, g u = g v) : u = v := by
  by_contra huv
  obtain ⟨g, _, hguv⟩ := exists_dual_vector'' 𝕜 (u - v)
  have h0 : g (u - v) = 0 := by rw [map_sub, h g, sub_self]
  rw [h0] at hguv
  exact huv (sub_eq_zero.mp (norm_eq_zero.mp (RCLike.ofReal_eq_zero.mp hguv.symm)))

private lemma continuous_toWeakSpace (E : Type*) [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    Continuous (toWeakSpace 𝕜 E) :=
  continuous_induced_rng.mpr (continuous_pi fun f ↦ f.continuous)

private lemma continuous_apply_weakSpace_closedBall {T : X →L[𝕜] Y} (hT : IsCompactOperator T) :
    Continuous (fun w : (toWeakSpace 𝕜 X '' Metric.closedBall (0 : X) 1) ↦
      T ((toWeakSpace 𝕜 X).symm w.val)) := by
  let K : Set Y := closure (T '' Metric.closedBall (0 : X) 1)
  have hK : IsCompact K := hT.isCompact_closure_image_closedBall 1
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ι : K → WeakSpace 𝕜 Y := fun y ↦ toWeakSpace 𝕜 Y y.val
  have hι_cont : Continuous ι := (continuous_toWeakSpace Y).comp continuous_subtypeVal
  have hι_inj : Function.Injective ι :=
    (toWeakSpace 𝕜 Y).injective.comp Subtype.val_injective
  have hι_emb : Topology.IsClosedEmbedding ι := hι_cont.isClosedEmbedding hι_inj
  let g : (toWeakSpace 𝕜 X '' Metric.closedBall (0 : X) 1) → K := fun w ↦
    ⟨T ((toWeakSpace 𝕜 X).symm w.val), subset_closure ⟨(toWeakSpace 𝕜 X).symm w.val, by
      rcases w.property with ⟨x, hx, hxw⟩
      have : (toWeakSpace 𝕜 X).symm w.val = x := by
        apply (toWeakSpace 𝕜 X).injective
        simpa using hxw.symm
      rwa [this], rfl⟩⟩
  have hg_cont : Continuous g := by
    rw [hι_emb.isInducing.continuous_iff]
    refine continuous_induced_rng.mpr (continuous_pi fun f ↦ ?_)
    exact (LinearMap.IsWeak.continuous_eval (WeakSpace.pairing 𝕜 X) (f.comp T)).comp
      continuous_subtypeVal
  exact continuous_subtypeVal.comp hg_cont

variable (𝕜 X Y) in
private def rankOneBallSet :
    Set (StrongDual 𝕜 (compactOperator (RingHom.id 𝕜) X Y)) :=
  {φ | ∃ f : StrongDual 𝕜 Y, ‖f‖ ≤ 1 ∧ ∃ x : X, ‖x‖ ≤ 1 ∧
    φ = StrongDual.rankOneEval f x}

private lemma isCompact_toWeakDual_rankOneBallSet
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X)) :
    IsCompact (StrongDual.toWeakDual '' rankOneBallSet 𝕜 X Y) := by
  let W : Set (WeakSpace 𝕜 X) := toWeakSpace 𝕜 X '' Metric.closedBall (0 : X) 1
  have hW : IsCompact W := TauCeti.isCompact_toWeakSpace_closedBall hX 0 1
  let B : Set (WeakDual 𝕜 Y) := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 Y) 1
  have hB : IsCompact B := WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 Y) 1
  let Ψ : B × W → WeakDual 𝕜 (compactOperator (RingHom.id 𝕜) X Y) := fun q ↦
    StrongDual.toWeakDual
      (StrongDual.rankOneEval (WeakDual.toStrongDual q.1.val) ((toWeakSpace 𝕜 X).symm q.2.val))
  have hΨ_cont : Continuous Ψ := by
    refine continuous_induced_rng.mpr (continuous_pi fun T ↦ ?_)
    have hT_cont : Continuous (fun w : W ↦ T.val ((toWeakSpace 𝕜 X).symm w.val)) :=
      continuous_apply_weakSpace_closedBall T.property
    let φT : B × W → 𝕜 := fun q ↦
      (WeakDual.toStrongDual q.1.val) (T.val ((toWeakSpace 𝕜 X).symm q.2.val))
    change Continuous φT
    refine continuous_iff_continuousAt.mpr fun ⟨⟨f, hf⟩, ⟨w, hw⟩⟩ ↦ ?_
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    let y₀ : Y := T.val ((toWeakSpace 𝕜 X).symm w)
    let U₁ : Set (WeakDual 𝕜 Y) := {g | dist (g y₀) (f y₀) < ε / 2}
    have hU₁ : U₁ ∈ 𝓝 f :=
      (isOpen_lt ((WeakDual.continuous_eval continuous_id y₀).dist continuous_const)
        continuous_const).mem_nhds
        (by dsimp [U₁]; rw [dist_self]; exact half_pos hε)
    let U₂ : Set W := {w' | dist (T.val ((toWeakSpace 𝕜 X).symm w'.val)) y₀ < ε / 2}
    have hU₂ : U₂ ∈ 𝓝 (⟨w, hw⟩ : W) :=
      (isOpen_lt (hT_cont.dist continuous_const) continuous_const).mem_nhds
        (by dsimp [U₂]; change dist y₀ y₀ < ε / 2; rw [dist_self]; exact half_pos hε)
    have hU₁' : (Subtype.val ⁻¹' U₁ : Set B) ∈ 𝓝 (⟨f, hf⟩ : B) :=
      continuous_subtypeVal.continuousAt hU₁
    refine Filter.eventually_of_mem (α := B × W)
      (prod_mem_nhds (X := B) (Y := W) hU₁' hU₂) ?_
    rintro ⟨⟨g, hg⟩, w'⟩ ⟨h1, h2⟩
    dsimp [U₂] at h2
    have hg_norm : ‖WeakDual.toStrongDual g‖ ≤ 1 := mem_closedBall_zero_iff.mp hg
    calc
      dist (φT (⟨g, hg⟩, w')) (φT (⟨f, hf⟩, ⟨w, hw⟩))
        = dist ((WeakDual.toStrongDual g) (T.val ((toWeakSpace 𝕜 X).symm w'.val)))
            ((WeakDual.toStrongDual f) y₀) := rfl
      _ ≤ dist ((WeakDual.toStrongDual g) (T.val ((toWeakSpace 𝕜 X).symm w'.val)))
            ((WeakDual.toStrongDual g) y₀) +
          dist ((WeakDual.toStrongDual g) y₀) ((WeakDual.toStrongDual f) y₀) :=
            dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by
            refine add_lt_add ?_ h1
            rw [dist_eq_norm, ← map_sub]
            calc ‖(WeakDual.toStrongDual g) (T.val ((toWeakSpace 𝕜 X).symm w'.val) - y₀)‖
                  ≤ ‖WeakDual.toStrongDual g‖ * ‖T.val ((toWeakSpace 𝕜 X).symm w'.val) - y₀‖ :=
                    (WeakDual.toStrongDual g).le_opNorm _
                _ ≤ 1 * dist (T.val ((toWeakSpace 𝕜 X).symm w'.val)) y₀ := by
                    rw [dist_eq_norm]
                    exact mul_le_mul_of_nonneg_right hg_norm (norm_nonneg _)
                _ < ε / 2 := by linarith
      _ = ε := add_halves ε
  have himg : StrongDual.toWeakDual '' rankOneBallSet 𝕜 X Y = Set.range Ψ := by
    ext ψ
    simp only [Set.mem_image, rankOneBallSet, Set.mem_ofPred_eq, Set.mem_range, Prod.exists,
      Subtype.exists]
    constructor
    · rintro ⟨_, ⟨f, hf, x, hx, rfl⟩, rfl⟩
      refine ⟨StrongDual.toWeakDual f, mem_closedBall_zero_iff.mpr hf,
        toWeakSpace 𝕜 X x, ⟨x, mem_closedBall_zero_iff.mpr hx, rfl⟩, ?_⟩
      exact congrArg StrongDual.toWeakDual (by ext T; simp [StrongDual.rankOneEval_apply])
    · rintro ⟨f, hf, w, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨StrongDual.rankOneEval (WeakDual.toStrongDual f) x,
        ⟨WeakDual.toStrongDual f, mem_closedBall_zero_iff.mp hf, x,
          mem_closedBall_zero_iff.mp hx, rfl⟩, ?_⟩
      exact congrArg StrongDual.toWeakDual (by ext T; simp [StrongDual.rankOneEval_apply])
  rw [himg]
  have : CompactSpace B := isCompact_iff_compactSpace.mp hB
  have : CompactSpace W := isCompact_iff_compactSpace.mp hW
  exact isCompact_range hΨ_cont

private lemma closure_convexHull_toWeakDual_rankOneBallSet :
    closure (convexHull ℝ (StrongDual.toWeakDual '' rankOneBallSet 𝕜 X Y)) =
      WeakDual.toStrongDual ⁻¹'
        Metric.closedBall (0 : StrongDual 𝕜 (compactOperator (RingHom.id 𝕜) X Y)) 1 := by
  let K := compactOperator (RingHom.id 𝕜) X Y
  let S : Set (WeakDual 𝕜 K) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 K) 1
  have hS_compact : IsCompact S := WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 K) 1
  have hS_conv : Convex ℝ S := by
    intro f hf g hg a b ha hb hab
    simp only [S, Set.mem_preimage, mem_closedBall_zero_iff] at hf hg ⊢
    calc
      ‖WeakDual.toStrongDual (a • f + b • g)‖
        = ‖a • WeakDual.toStrongDual f + b • WeakDual.toStrongDual g‖ := by
            congr 1
      _ ≤ ‖a • WeakDual.toStrongDual f‖ + ‖b • WeakDual.toStrongDual g‖ := norm_add_le _ _
      _ = |a| * ‖WeakDual.toStrongDual f‖ + |b| * ‖WeakDual.toStrongDual g‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ = a * ‖WeakDual.toStrongDual f‖ + b * ‖WeakDual.toStrongDual g‖ := by
            rw [abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by nlinarith
      _ = 1 := by linarith
  have hsub_S : StrongDual.toWeakDual '' rankOneBallSet 𝕜 X Y ⊆ S := by
    rintro _ ⟨_, ⟨f, hf, x, hx, rfl⟩, rfl⟩
    simp only [S, Set.mem_preimage, mem_closedBall_zero_iff]
    calc
      ‖WeakDual.toStrongDual (StrongDual.toWeakDual (StrongDual.rankOneEval f x))‖
        = ‖StrongDual.rankOneEval f x‖ := rfl
      _ ≤ ‖f‖ * ‖x‖ := StrongDual.norm_rankOneEval_le f x
      _ ≤ 1 * 1 := mul_le_mul hf hx (norm_nonneg x) zero_le_one
      _ = 1 := one_mul 1
  refine
    Subset.antisymm (hS_compact.isClosed.closure_subset_iff.mpr (convexHull_min hsub_S hS_conv)) ?_
  intro ψ₀ hψ₀
  by_contra hnot
  have hcl_conv :
      Convex ℝ (closure (convexHull ℝ (StrongDual.toWeakDual '' rankOneBallSet 𝕜 X Y))) :=
    (convex_convexHull ℝ _).closure
  obtain ⟨L, u, hL_sep, hu_lt⟩ := geometric_hahn_banach_closed_point hcl_conv isClosed_closure hnot
  let L𝕜 : StrongDual 𝕜 (WeakDual 𝕜 K) := L.extendRCLike
  obtain ⟨T, hT⟩ := WeakDual.exists_forall_apply_eq_apply L𝕜
  have hL_eq : ∀ ψ : WeakDual 𝕜 K, L ψ = RCLike.re (ψ T) := by
    intro ψ
    have h1 : RCLike.re (L𝕜 ψ) = RCLike.re ((L ψ : 𝕜) - RCLike.I * (L (RCLike.I • ψ) : 𝕜)) :=
      congrArg (RCLike.re (K := 𝕜)) (StrongDual.extendRCLike_apply L ψ)
    have h2 : RCLike.re (K := 𝕜)
        ((L ψ : 𝕜) - RCLike.I (K := 𝕜) * (L (RCLike.I (K := 𝕜) • ψ) : 𝕜)) = L ψ := by
      rw [map_sub, RCLike.ofReal_re, RCLike.mul_re, RCLike.I_re, RCLike.ofReal_im]
      ring
    rw [← h2, ← h1, hT]
  have hT_le : ∀ φ ∈ rankOneBallSet 𝕜 X Y, RCLike.re (φ T) ≤ u := by
    intro φ hφ
    have hmem : StrongDual.toWeakDual φ ∈
        closure (convexHull ℝ (StrongDual.toWeakDual '' rankOneBallSet 𝕜 X Y)) :=
      subset_closure (subset_convexHull ℝ _ ⟨φ, hφ, rfl⟩)
    have h1 := hL_sep (StrongDual.toWeakDual φ) hmem
    rw [hL_eq] at h1
    exact h1.le
  have hT_norm : ‖T‖ ≤ u := by
    change ‖T.val‖ ≤ u
    refine T.val.opNorm_le_bound ?_ fun x ↦ ?_
    · have h0 : (0 : StrongDual 𝕜 K) ∈ rankOneBallSet 𝕜 X Y :=
        ⟨0, by simp, 0, by simp, by ext S; rw [StrongDual.rankOneEval_apply]; simp⟩
      have h0_le := hT_le 0 h0
      simpa using h0_le
    · by_cases hx : x = 0
      · simp [hx]
      · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        let x₁ : X := (‖x‖⁻¹ : 𝕜) • x
        have hx₁_norm : ‖x₁‖ = 1 := by
          rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_cancel₀ hxpos.ne']
        obtain ⟨f, hf_le, hfx₁⟩ := exists_dual_vector'' 𝕜 (T.val x₁)
        have hmem : StrongDual.rankOneEval f x₁ ∈ rankOneBallSet 𝕜 X Y :=
          ⟨f, hf_le, x₁, hx₁_norm.le, rfl⟩
        have h1 : ‖T.val x₁‖ ≤ u := by
          have hre := hT_le (StrongDual.rankOneEval f x₁) hmem
          simpa [StrongDual.rankOneEval_apply, hfx₁] using hre
        have hinv : (‖x‖ : 𝕜) * (‖x‖⁻¹ : 𝕜) = 1 :=
          mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr hxpos.ne')
        have hTx : T.val x = (‖x‖ : 𝕜) • T.val x₁ := by
          simp only [x₁, map_smul, smul_smul, hinv, one_smul]
        rw [hTx, norm_smul, RCLike.norm_ofReal, abs_norm, mul_comm]
        exact mul_le_mul_of_nonneg_right h1 (norm_nonneg x)
  have hψ₀_norm : ‖WeakDual.toStrongDual ψ₀‖ ≤ 1 := mem_closedBall_zero_iff.mp hψ₀
  have hψ₀_le : RCLike.re (ψ₀ T) ≤ u := by
    calc RCLike.re (ψ₀ T) ≤ ‖(WeakDual.toStrongDual ψ₀) T‖ := RCLike.re_le_norm _
      _ ≤ ‖WeakDual.toStrongDual ψ₀‖ * ‖T‖ := (WeakDual.toStrongDual ψ₀).le_opNorm T
      _ ≤ 1 * u := mul_le_mul hψ₀_norm hT_norm (norm_nonneg T) zero_le_one
      _ = u := one_mul u
  rw [hL_eq] at hu_lt
  linarith

section ExtremeSection

variable [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]

private lemma exists_mem_extremePoints_closedBall_of_reflexive
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X)) :
    ((Metric.closedBall (0 : X) 1).extremePoints ℝ).Nonempty := by
  let e : X ≃ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) :=
    LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi 𝕜) hX
  obtain ⟨Φw, hΦw⟩ :=
    (WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1).extremePoints_nonempty
      ⟨0, by simp⟩
  refine ⟨e.symm (WeakDual.toStrongDual Φw), ?_⟩
  rw [mem_extremePoints] at hΦw ⊢
  refine ⟨?_, fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩
  · rw [mem_closedBall_zero_iff, e.symm.norm_map]
    exact mem_closedBall_zero_iff.mp hΦw.1
  · obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
    have hx₁' : StrongDual.toWeakDual (e x₁) ∈
        WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1 := by
      rw [Set.mem_preimage, mem_closedBall_zero_iff]
      change ‖e x₁‖ ≤ 1
      rw [e.norm_map]
      exact mem_closedBall_zero_iff.mp hx₁
    have hx₂' : StrongDual.toWeakDual (e x₂) ∈
        WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1 := by
      rw [Set.mem_preimage, mem_closedBall_zero_iff]
      change ‖e x₂‖ ≤ 1
      rw [e.norm_map]
      exact mem_closedBall_zero_iff.mp hx₂
    have hcomb' : a • StrongDual.toWeakDual (e x₁) + b • StrongDual.toWeakDual (e x₂) = Φw :=
      congrArg StrongDual.toWeakDual (by
        ext g
        have h1 : (a • e x₁ + b • e x₂) g = WeakDual.toStrongDual Φw g := by
          let eℝ := e.toLinearIsometry.toLinearMap.restrictScalars ℝ
          have heq : a • e x₁ + b • e x₂ = WeakDual.toStrongDual Φw := by
            have hlin : eℝ (a • x₁ + b • x₂) = a • e x₁ + b • e x₂ := by
              rw [map_add, map_smul, map_smul]
              rfl
            rw [← hlin, hcomb]
            exact e.apply_symm_apply _
          exact congrArg (fun ξ : StrongDual 𝕜 (StrongDual 𝕜 X) ↦ ξ g) heq
        change (a • StrongDual.toWeakDual (e x₁)) g + (b • StrongDual.toWeakDual (e x₂)) g = Φw g
        simpa [WeakDual.real_smul_apply, RCLike.real_smul_eq_coe_mul] using h1)
    obtain ⟨h₁, h₂⟩ := hΦw.2 (StrongDual.toWeakDual (e x₁)) hx₁'
      (StrongDual.toWeakDual (e x₂)) hx₂' ⟨a, b, ha, hb, hab, hcomb'⟩
    have he₁ : e x₁ = WeakDual.toStrongDual Φw := by
      ext g; exact congrArg (fun ψ : WeakDual 𝕜 (StrongDual 𝕜 X) ↦ ψ g) h₁
    have he₂ : e x₂ = WeakDual.toStrongDual Φw := by
      ext g; exact congrArg (fun ψ : WeakDual 𝕜 (StrongDual 𝕜 X) ↦ ψ g) h₂
    exact ⟨e.injective (he₁.trans (e.apply_symm_apply _).symm),
      e.injective (he₂.trans (e.apply_symm_apply _).symm)⟩

private lemma extremePoints_closedBall_compactOperator_subset
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X))
    {φ : StrongDual 𝕜 (compactOperator (RingHom.id 𝕜) X Y)}
    (hφ : φ ∈ (Metric.closedBall
      (0 : StrongDual 𝕜 (compactOperator (RingHom.id 𝕜) X Y)) 1).extremePoints ℝ) :
    ∃ x ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ,
    ∃ f ∈ (Metric.closedBall (0 : StrongDual 𝕜 Y) 1).extremePoints ℝ,
      φ = StrongDual.rankOneEval f x := by
  let K := compactOperator (RingHom.id 𝕜) X Y
  have hK₀_comp : IsCompact (StrongDual.toWeakDual '' rankOneBallSet 𝕜 X Y) :=
    isCompact_toWeakDual_rankOneBallSet hX
  have hB_eq := closure_convexHull_toWeakDual_rankOneBallSet (𝕜 := 𝕜) (X := X) (Y := Y)
  have hφ_w : StrongDual.toWeakDual φ ∈
      (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 K) 1).extremePoints ℝ := by
    rw [mem_extremePoints] at hφ ⊢
    refine ⟨hφ.1, fun ψ₁ hψ₁ ψ₂ hψ₂ hseg ↦ ?_⟩
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
    have hcomb' : a • WeakDual.toStrongDual ψ₁ + b • WeakDual.toStrongDual ψ₂ = φ := by
      ext T
      have h1 : (a • ψ₁ + b • ψ₂) T = φ T :=
        congrArg (fun ψ : WeakDual 𝕜 K ↦ ψ T) hcomb
      have h2 : (a • ψ₁ + b • ψ₂) T = (a : 𝕜) * ψ₁ T + (b : 𝕜) * ψ₂ T := by
        change (a • ψ₁) T + (b • ψ₂) T = _
        simp [RCLike.real_smul_eq_coe_mul]
      rw [add_apply, smul_apply, smul_apply, RCLike.real_smul_eq_coe_mul,
        RCLike.real_smul_eq_coe_mul]
      exact h2.symm.trans h1
    obtain ⟨h₁, h₂⟩ := hφ.2 (WeakDual.toStrongDual ψ₁) hψ₁ (WeakDual.toStrongDual ψ₂) hψ₂
      ⟨a, b, ha, hb, hab, hcomb'⟩
    exact ⟨congrArg StrongDual.toWeakDual h₁, congrArg StrongDual.toWeakDual h₂⟩
  rw [← hB_eq] at hφ_w
  have hφ_mem : StrongDual.toWeakDual φ ∈ StrongDual.toWeakDual '' rankOneBallSet 𝕜 X Y :=
    (hK₀_comp.extremePoints_closure_convexHull_subset
      (hB_eq ▸ WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 K) 1)) hφ_w
  rcases hφ_mem with ⟨φ', ⟨f, hf_le, x, hx_le, rfl⟩, hφ_eq⟩
  have hφ_eq' : φ = StrongDual.rankOneEval f x := by
    ext T; exact congrArg (fun ψ : WeakDual 𝕜 K ↦ ψ T) hφ_eq.symm
  subst hφ_eq'
  by_cases hsub : Subsingleton (StrongDual 𝕜 K)
  · have hφ0 : StrongDual.rankOneEval f x = 0 := Subsingleton.elim _ _
    have h_or : Subsingleton X ∨ Subsingleton Y := by
      by_contra hnot_or
      push Not at hnot_or
      obtain ⟨hxnt, hynt⟩ := hnot_or
      obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
      obtain ⟨y₀, hy₀⟩ := exists_ne (0 : Y)
      obtain ⟨g, _, hgx₀⟩ := exists_dual_vector 𝕜 x₀ (norm_ne_zero_iff.mpr hx₀)
      obtain ⟨f₀, _, hf₀y₀⟩ := exists_dual_vector 𝕜 y₀ (norm_ne_zero_iff.mpr hy₀)
      have hpair : StrongDual.rankOneEval f₀ x₀ (ContinuousLinearMap.rankOneCompact g y₀) ≠ 0 := by
        rw [StrongDual.rankOneEval_apply_rankOneCompact, hgx₀, hf₀y₀]
        exact mul_ne_zero (RCLike.ofReal_ne_zero.mpr (norm_pos_iff.mpr hx₀).ne')
          (RCLike.ofReal_ne_zero.mpr (norm_pos_iff.mpr hy₀).ne')
      have heq0 : StrongDual.rankOneEval f₀ x₀ = 0 := Subsingleton.elim _ _
      rw [heq0, zero_apply] at hpair
      exact hpair rfl
    rcases h_or with hxSub | hySub
    · have hx0 : (0 : X) ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ := by
        rw [Set.extremePoints_eq_self]
        simp
      obtain ⟨fw, hfw⟩ :=
        (WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 Y) 1).extremePoints_nonempty
          ⟨0, by simp⟩
      have hf₀ : WeakDual.toStrongDual fw ∈
          (Metric.closedBall (0 : StrongDual 𝕜 Y) 1).extremePoints ℝ := by
        rw [mem_extremePoints] at hfw ⊢
        refine ⟨hfw.1, fun f₁ hf₁ f₂ hf₂ hseg ↦ ?_⟩
        obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
        have hcomb' : a • StrongDual.toWeakDual f₁ + b • StrongDual.toWeakDual f₂ = fw :=
          congrArg StrongDual.toWeakDual (by
            ext y
            have h1 : (a • f₁ + b • f₂) y = fw y :=
              congrArg (fun g : StrongDual 𝕜 Y ↦ g y) hcomb
            change (a • StrongDual.toWeakDual f₁) y + (b • StrongDual.toWeakDual f₂) y = fw y
            simpa [WeakDual.real_smul_apply, RCLike.real_smul_eq_coe_mul] using h1)
        obtain ⟨h₁, h₂⟩ := hfw.2 (StrongDual.toWeakDual f₁) hf₁ (StrongDual.toWeakDual f₂) hf₂
          ⟨a, b, ha, hb, hab, hcomb'⟩
        exact ⟨by ext y; exact congrArg (fun ψ : WeakDual 𝕜 Y ↦ ψ y) h₁,
          by ext y; exact congrArg (fun ψ : WeakDual 𝕜 Y ↦ ψ y) h₂⟩
      refine ⟨0, hx0, WeakDual.toStrongDual fw, hf₀, ?_⟩
      rw [hφ0]
      ext T
      simp
    · have hf0 : (0 : StrongDual 𝕜 Y) ∈
          (Metric.closedBall (0 : StrongDual 𝕜 Y) 1).extremePoints ℝ := by
        have : Subsingleton (StrongDual 𝕜 Y) :=
          ⟨fun a b ↦ by
            ext y
            have hy0 : y = 0 := @Subsingleton.elim Y hySub y 0
            simp [hy0]⟩
        rw [Set.extremePoints_eq_self]
        simp
      obtain ⟨x₀, hx₀⟩ := exists_mem_extremePoints_closedBall_of_reflexive (𝕜 := 𝕜) hX
      refine ⟨x₀, hx₀, 0, hf0, ?_⟩
      rw [hφ0]
      ext T
      simp
  · rw [not_subsingleton_iff_nontrivial] at hsub
    rw [mem_extremePoints] at hφ
    have hφ_norm : ‖StrongDual.rankOneEval f x‖ = 1 := by
      refine le_antisymm (mem_closedBall_zero_iff.mp hφ.1) (not_lt.mp fun hlt ↦ ?_)
      obtain ⟨ψ, hψ⟩ := exists_ne (0 : StrongDual 𝕜 K)
      have hψ_norm_ne : ‖ψ‖ ≠ 0 := norm_ne_zero_iff.mpr hψ
      have hψ_pos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
      let ε : ℝ := (1 - ‖StrongDual.rankOneEval f x‖) / ‖ψ‖
      have hε_pos : 0 < ε := div_pos (sub_pos.mpr hlt) hψ_pos
      have h1 : ‖StrongDual.rankOneEval f x + ε • ψ‖ ≤ 1 := by
        calc ‖StrongDual.rankOneEval f x + ε • ψ‖
              ≤ ‖StrongDual.rankOneEval f x‖ + ‖ε • ψ‖ := norm_add_le _ _
          _ = ‖StrongDual.rankOneEval f x‖ + ε * ‖ψ‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
          _ = 1 := by dsimp [ε]; rw [div_mul_cancel₀ _ hψ_norm_ne]; ring
      have h2 : ‖StrongDual.rankOneEval f x - ε • ψ‖ ≤ 1 := by
        calc ‖StrongDual.rankOneEval f x - ε • ψ‖
              ≤ ‖StrongDual.rankOneEval f x‖ + ‖ε • ψ‖ := norm_sub_le _ _
          _ = ‖StrongDual.rankOneEval f x‖ + ε * ‖ψ‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
          _ = 1 := by dsimp [ε]; rw [div_mul_cancel₀ _ hψ_norm_ne]; ring
      have hmid : (1 / 2 : ℝ) • (StrongDual.rankOneEval f x + ε • ψ) +
          (1 / 2 : ℝ) • (StrongDual.rankOneEval f x - ε • ψ) = StrongDual.rankOneEval f x := by
        module
      have heq := (hφ.2 _ (mem_closedBall_zero_iff.mpr h1) _ (mem_closedBall_zero_iff.mpr h2)
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hmid⟩).1
      have hεψ : ε • ψ = 0 := by
        have := congrArg (fun u : StrongDual 𝕜 K ↦ u - StrongDual.rankOneEval f x) heq
        simpa using this
      exact hψ ((smul_eq_zero.mp hεψ).resolve_left hε_pos.ne')
    rw [StrongDual.norm_rankOneEval] at hφ_norm
    have hf_norm : ‖f‖ = 1 := by nlinarith [norm_nonneg f, norm_nonneg x]
    have hx_norm : ‖x‖ = 1 := by nlinarith [norm_nonneg f, norm_nonneg x]
    refine ⟨x, ?_, f, ?_, rfl⟩
    · rw [mem_extremePoints]
      refine ⟨mem_closedBall_zero_iff.mpr hx_le, fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩
      obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
      have hx₁_norm : ‖x₁‖ ≤ 1 := mem_closedBall_zero_iff.mp hx₁
      have hx₂_norm : ‖x₂‖ ≤ 1 := mem_closedBall_zero_iff.mp hx₂
      have h1 : ‖StrongDual.rankOneEval f x₁‖ ≤ 1 :=
        (StrongDual.norm_rankOneEval_le f x₁).trans (by rw [hf_norm, one_mul]; exact hx₁_norm)
      have h2 : ‖StrongDual.rankOneEval f x₂‖ ≤ 1 :=
        (StrongDual.norm_rankOneEval_le f x₂).trans (by rw [hf_norm, one_mul]; exact hx₂_norm)
      have hcomb' : a • StrongDual.rankOneEval f x₁ + b • StrongDual.rankOneEval f x₂ =
          StrongDual.rankOneEval f x := by
        ext T
        have ha1 : a • x₁ = (a : 𝕜) • x₁ := (algebraMap_smul 𝕜 a x₁).symm
        have hb1 : b • x₂ = (b : 𝕜) • x₂ := (algebraMap_smul 𝕜 b x₂).symm
        have hlin : f (T.val (a • x₁ + b • x₂)) =
            (a : 𝕜) * f (T.val x₁) + (b : 𝕜) * f (T.val x₂) := by
          rw [ha1, hb1, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
            smul_eq_mul, smul_eq_mul]
        rw [add_apply, smul_apply, smul_apply, StrongDual.rankOneEval_apply,
          StrongDual.rankOneEval_apply, StrongDual.rankOneEval_apply, ← hcomb, hlin,
          RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul]
      obtain ⟨he₁, he₂⟩ :=
        hφ.2 _ (mem_closedBall_zero_iff.mpr h1) _ (mem_closedBall_zero_iff.mpr h2)
          ⟨a, b, ha, hb, hab, hcomb'⟩
      have hf_ne : f ≠ 0 := norm_ne_zero_iff.mp (hf_norm ▸ one_ne_zero)
      obtain ⟨y, hy⟩ := ContinuousLinearMap.exists_ne_zero hf_ne
      refine ⟨?_, ?_⟩
      · apply eq_of_forall_strongDual_eq (𝕜 := 𝕜)
        intro g
        have hpair :=
          congrArg (fun ψ : StrongDual 𝕜 K ↦ ψ (ContinuousLinearMap.rankOneCompact g y)) he₁
        rw [StrongDual.rankOneEval_apply_rankOneCompact,
          StrongDual.rankOneEval_apply_rankOneCompact] at hpair
        exact mul_right_cancel₀ hy hpair
      · apply eq_of_forall_strongDual_eq (𝕜 := 𝕜)
        intro g
        have hpair :=
          congrArg (fun ψ : StrongDual 𝕜 K ↦ ψ (ContinuousLinearMap.rankOneCompact g y)) he₂
        rw [StrongDual.rankOneEval_apply_rankOneCompact,
          StrongDual.rankOneEval_apply_rankOneCompact] at hpair
        exact mul_right_cancel₀ hy hpair
    · rw [mem_extremePoints]
      refine ⟨mem_closedBall_zero_iff.mpr hf_le, fun f₁ hf₁ f₂ hf₂ hseg ↦ ?_⟩
      obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
      have hf₁_norm : ‖f₁‖ ≤ 1 := mem_closedBall_zero_iff.mp hf₁
      have hf₂_norm : ‖f₂‖ ≤ 1 := mem_closedBall_zero_iff.mp hf₂
      have h1 : ‖StrongDual.rankOneEval f₁ x‖ ≤ 1 :=
        (StrongDual.norm_rankOneEval_le f₁ x).trans (by rw [hx_norm, mul_one]; exact hf₁_norm)
      have h2 : ‖StrongDual.rankOneEval f₂ x‖ ≤ 1 :=
        (StrongDual.norm_rankOneEval_le f₂ x).trans (by rw [hx_norm, mul_one]; exact hf₂_norm)
      have hcomb' : a • StrongDual.rankOneEval f₁ x + b • StrongDual.rankOneEval f₂ x =
          StrongDual.rankOneEval f x := by
        ext T
        simp only [add_apply, smul_apply, StrongDual.rankOneEval_apply,
          RCLike.real_smul_eq_coe_mul]
        have hval := congrArg (fun g : StrongDual 𝕜 Y ↦ g (T.val x)) hcomb
        simp only [add_apply, smul_apply, RCLike.real_smul_eq_coe_mul] at hval
        exact hval
      obtain ⟨he₁, he₂⟩ :=
        hφ.2 _ (mem_closedBall_zero_iff.mpr h1) _ (mem_closedBall_zero_iff.mpr h2)
          ⟨a, b, ha, hb, hab, hcomb'⟩
      have hx_ne : x ≠ 0 := by rintro rfl; rw [norm_zero] at hx_norm; exact zero_ne_one hx_norm
      obtain ⟨g, _, hgx⟩ := exists_dual_vector 𝕜 x (norm_ne_zero_iff.mpr hx_ne)
      have hgx_ne : g x ≠ 0 := by
        rw [hgx]; exact RCLike.ofReal_ne_zero.mpr (norm_pos_iff.mpr hx_ne).ne'
      refine ⟨?_, ?_⟩
      · ext y
        have hpair :=
          congrArg (fun ψ : StrongDual 𝕜 K ↦ ψ (ContinuousLinearMap.rankOneCompact g y)) he₁
        rw [StrongDual.rankOneEval_apply_rankOneCompact,
          StrongDual.rankOneEval_apply_rankOneCompact] at hpair
        exact mul_left_cancel₀ hgx_ne hpair
      · ext y
        have hpair :=
          congrArg (fun ψ : StrongDual 𝕜 K ↦ ψ (ContinuousLinearMap.rankOneCompact g y)) he₂
        rw [StrongDual.rankOneEval_apply_rankOneCompact,
          StrongDual.rankOneEval_apply_rankOneCompact] at hpair
        exact mul_left_cancel₀ hgx_ne hpair

private lemma rankOneEval_mem_extremePoints_closedBall
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X))
    {x : X} (hx : x ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ)
    {f : StrongDual 𝕜 Y} (hf : f ∈ (Metric.closedBall (0 : StrongDual 𝕜 Y) 1).extremePoints ℝ) :
    StrongDual.rankOneEval f x ∈
      (Metric.closedBall
        (0 : StrongDual 𝕜 (compactOperator (RingHom.id 𝕜) X Y)) 1).extremePoints ℝ := by
  let K := compactOperator (RingHom.id 𝕜) X Y
  have hφ_ball : StrongDual.rankOneEval f x ∈ Metric.closedBall (0 : StrongDual 𝕜 K) 1 := by
    rw [mem_closedBall_zero_iff]
    have hmul : ‖f‖ * ‖x‖ ≤ 1 := by
      nlinarith [mem_closedBall_zero_iff.mp hf.1, mem_closedBall_zero_iff.mp hx.1,
        norm_nonneg f, norm_nonneg x]
    exact (StrongDual.norm_rankOneEval_le f x).trans hmul
  by_cases hsub : Subsingleton (StrongDual 𝕜 K)
  · rw [Set.extremePoints_eq_self]
    exact hφ_ball
  · rw [not_subsingleton_iff_nontrivial] at hsub
    have hX_nt : Nontrivial X := by
      by_contra hnot
      rw [not_nontrivial_iff_subsingleton] at hnot
      exact false_of_nontrivial_of_subsingleton (StrongDual 𝕜 K)
    have hY_nt : Nontrivial (StrongDual 𝕜 Y) := by
      by_contra hnot
      rw [not_nontrivial_iff_subsingleton] at hnot
      have : Subsingleton (StrongDual 𝕜 K) := ⟨fun a b ↦ by
        ext T
        have hY0 : ∀ y : Y, y = 0 := fun y ↦ by
          by_contra hy
          obtain ⟨g, _, hgy⟩ := exists_dual_vector 𝕜 y (norm_ne_zero_iff.mpr hy)
          have hg0 : g = 0 := Subsingleton.elim _ _
          rw [hg0, zero_apply] at hgy
          exact hy (norm_eq_zero.mp (RCLike.ofReal_eq_zero.mp hgy.symm))
        have hT0 : T = 0 := Subtype.ext (ContinuousLinearMap.ext fun z ↦ hY0 _)
        simp [hT0]⟩
      exact false_of_nontrivial_of_subsingleton (StrongDual 𝕜 K)
    have hx_norm : ‖x‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (extremePoints_closedBall_subset_sphere hx)
    have hf_norm : ‖f‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (extremePoints_closedBall_subset_sphere hf)
    have hx_ne : x ≠ 0 := by rintro rfl; rw [norm_zero] at hx_norm; exact zero_ne_one hx_norm
    obtain ⟨g₀, hg₀_norm, hg₀x⟩ := exists_dual_vector 𝕜 x (norm_ne_zero_iff.mpr hx_ne)
    rw [hx_norm] at hg₀x
    let F : Set (WeakDual 𝕜 K) :=
      (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 K) 1) ∩
        ⋂ y : Y, {ψ : WeakDual 𝕜 K | ψ (ContinuousLinearMap.rankOneCompact g₀ y) = f y}
    have hF_comp : IsCompact F :=
      (WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 K) 1).inter_right
        (isClosed_iInter fun y ↦
          isClosed_eq
            (WeakDual.continuous_eval continuous_id (ContinuousLinearMap.rankOneCompact g₀ y))
            continuous_const)
    have hF_conv : Convex ℝ F := by
      refine Convex.inter ?_ ?_
      · intro ψ₁ hψ₁ ψ₂ hψ₂ a b ha hb hab
        simp only [Set.mem_preimage, mem_closedBall_zero_iff] at hψ₁ hψ₂ ⊢
        calc ‖WeakDual.toStrongDual (a • ψ₁ + b • ψ₂)‖
              = ‖a • WeakDual.toStrongDual ψ₁ + b • WeakDual.toStrongDual ψ₂‖ := by
                  congr 1
          _ ≤ ‖a • WeakDual.toStrongDual ψ₁‖ + ‖b • WeakDual.toStrongDual ψ₂‖ := norm_add_le _ _
          _ = a * ‖WeakDual.toStrongDual ψ₁‖ + b * ‖WeakDual.toStrongDual ψ₂‖ := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                  abs_of_nonneg ha, abs_of_nonneg hb]
          _ ≤ a * 1 + b * 1 := by nlinarith
          _ = 1 := by linarith
      · intro ψ₁ hψ₁ ψ₂ hψ₂ a b ha hb hab
        simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hψ₁ hψ₂ ⊢
        intro y
        have hlin : (a • ψ₁ + b • ψ₂) (ContinuousLinearMap.rankOneCompact g₀ y) =
            (a : 𝕜) * ψ₁ (ContinuousLinearMap.rankOneCompact g₀ y) +
              (b : 𝕜) * ψ₂ (ContinuousLinearMap.rankOneCompact g₀ y) := by
          change (a • ψ₁) _ + (b • ψ₂) _ = _
          simp [RCLike.real_smul_eq_coe_mul]
        rw [hlin, hψ₁ y, hψ₂ y]
        have hab_k : (a : 𝕜) + (b : 𝕜) = 1 := by exact_mod_cast hab
        linear_combination f y * hab_k
    have hF_ext :
        IsExtreme ℝ (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 K) 1) F := by
      refine ⟨inter_subset_left, fun ψ₁ hψ₁ ψ₂ hψ₂ ψ hψ hseg ↦ ?_⟩
      obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
      have hr1_add : ∀ v₁ v₂ : Y,
          ContinuousLinearMap.rankOneCompact g₀ (v₁ + v₂) =
            ContinuousLinearMap.rankOneCompact g₀ v₁ +
              ContinuousLinearMap.rankOneCompact g₀ v₂ := by
        intro v₁ v₂; ext z; simp [smul_add]
      have hr1_smul : ∀ (c : 𝕜) (v : Y),
          ContinuousLinearMap.rankOneCompact g₀ (c • v) =
            c • ContinuousLinearMap.rankOneCompact g₀ v := by
        intro c v; ext z
        change g₀ z • (c • v) = c • (g₀ z • v)
        rw [smul_smul, smul_smul, mul_comm]
      let mkη : WeakDual 𝕜 K → StrongDual 𝕜 Y := fun ξ ↦
        LinearMap.mkContinuous
          { toFun := fun v ↦ (WeakDual.toStrongDual ξ) (ContinuousLinearMap.rankOneCompact g₀ v)
            map_add' := fun v₁ v₂ ↦ by rw [hr1_add, map_add]
            map_smul' := fun c v ↦ by rw [hr1_smul, map_smul, RingHom.id_apply] }
          ‖WeakDual.toStrongDual ξ‖
          (fun v ↦ by
            calc ‖(WeakDual.toStrongDual ξ) (ContinuousLinearMap.rankOneCompact g₀ v)‖
                  ≤ ‖WeakDual.toStrongDual ξ‖ * ‖ContinuousLinearMap.rankOneCompact g₀ v‖ :=
                    (WeakDual.toStrongDual ξ).le_opNorm _
              _ = ‖WeakDual.toStrongDual ξ‖ * (‖g₀‖ * ‖v‖) := by
                    rw [ContinuousLinearMap.norm_rankOneCompact]
              _ = ‖WeakDual.toStrongDual ξ‖ * ‖v‖ := by rw [hg₀_norm, one_mul])
      have hmkη_norm : ∀ ξ ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 K) 1,
          ‖mkη ξ‖ ≤ 1 := fun ξ hξ ↦
        (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _).trans (mem_closedBall_zero_iff.mp hξ)
      have hmkη_val : ∀ (ξ : WeakDual 𝕜 K) (y : Y),
          mkη ξ y = ξ (ContinuousLinearMap.rankOneCompact g₀ y) := fun _ _ ↦ rfl
      have hψ_all : ∀ v : Y, ψ (ContinuousLinearMap.rankOneCompact g₀ v) = f v :=
        Set.mem_iInter.mp hψ.2
      have hcombη : a • mkη ψ₁ + b • mkη ψ₂ = f := by
        ext v
        have h1 : (a • ψ₁ + b • ψ₂) (ContinuousLinearMap.rankOneCompact g₀ v) =
            ψ (ContinuousLinearMap.rankOneCompact g₀ v) :=
          congrArg (fun ξ : WeakDual 𝕜 K ↦ ξ (ContinuousLinearMap.rankOneCompact g₀ v)) hcomb
        have h2 : (a • mkη ψ₁ + b • mkη ψ₂) v =
            (a • ψ₁ + b • ψ₂) (ContinuousLinearMap.rankOneCompact g₀ v) := by
          rw [add_apply, smul_apply, smul_apply, hmkη_val, hmkη_val,
            RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul]
          change (a : 𝕜) * ψ₁ _ + (b : 𝕜) * ψ₂ _ = (a • ψ₁) _ + (b • ψ₂) _
          rw [WeakDual.real_smul_apply, WeakDual.real_smul_apply]
        rw [h2, h1, hψ_all v]
      obtain ⟨heq1, _⟩ := (mem_extremePoints.mp hf).2 (mkη ψ₁)
        (mem_closedBall_zero_iff.mpr (hmkη_norm ψ₁ hψ₁))
        (mkη ψ₂) (mem_closedBall_zero_iff.mpr (hmkη_norm ψ₂ hψ₂)) ⟨a, b, ha, hb, hab, hcombη⟩
      have hy₁ : ∀ y : Y, ψ₁ (ContinuousLinearMap.rankOneCompact g₀ y) = f y := fun y ↦
        (hmkη_val ψ₁ y).symm.trans (congrArg (fun g : StrongDual 𝕜 Y ↦ g y) heq1)
      exact ⟨hψ₁, Set.mem_iInter.mpr hy₁⟩
    let G₀ : Set (WeakDual 𝕜 K) :=
      StrongDual.toWeakDual ''
        {ψ | ∃ z ∈ Metric.closedBall (0 : X) 1, ψ = StrongDual.rankOneEval f z}
    have hG₀_comp : IsCompact G₀ := by
      let W : Set (WeakSpace 𝕜 X) := toWeakSpace 𝕜 X '' Metric.closedBall (0 : X) 1
      have hW : IsCompact W := TauCeti.isCompact_toWeakSpace_closedBall hX 0 1
      let Θ : W → WeakDual 𝕜 K := fun w ↦
        StrongDual.toWeakDual (StrongDual.rankOneEval f ((toWeakSpace 𝕜 X).symm w.val))
      have hΘ_cont : Continuous Θ := by
        refine continuous_induced_rng.mpr (continuous_pi fun T ↦ ?_)
        have hT_cont : Continuous (fun w : W ↦ T.val ((toWeakSpace 𝕜 X).symm w.val)) :=
          continuous_apply_weakSpace_closedBall T.property
        exact f.continuous.comp hT_cont
      have hG₀_eq : G₀ = Set.range Θ := by
        ext ψ
        simp only [G₀, Set.mem_image, Set.mem_ofPred_eq, Set.mem_range, Subtype.exists]
        constructor
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          exact ⟨toWeakSpace 𝕜 X z, ⟨z, hz, rfl⟩,
            congrArg StrongDual.toWeakDual (by ext T; rfl)⟩
        · rintro ⟨w, ⟨z, hz, rfl⟩, rfl⟩
          exact ⟨StrongDual.rankOneEval f z, ⟨z, hz, rfl⟩,
            congrArg StrongDual.toWeakDual (by ext T; rfl)⟩
      rw [hG₀_eq]
      have : CompactSpace W := isCompact_iff_compactSpace.mp hW
      exact isCompact_range hΘ_cont
    have hG₀_conv : Convex ℝ G₀ := by
      rintro _ ⟨_, ⟨z₁, hz₁, rfl⟩, rfl⟩ _ ⟨_, ⟨z₂, hz₂, rfl⟩, rfl⟩ a b ha hb hab
      refine ⟨StrongDual.rankOneEval f (a • z₁ + b • z₂),
        ⟨a • z₁ + b • z₂, (convex_closedBall (0 : X) 1) hz₁ hz₂ ha hb hab, rfl⟩,
        congrArg StrongDual.toWeakDual (by
          ext T
          have ha1 : a • z₁ = (a : 𝕜) • z₁ := (algebraMap_smul 𝕜 a z₁).symm
          have hb1 : b • z₂ = (b : 𝕜) • z₂ := (algebraMap_smul 𝕜 b z₂).symm
          have hlin : f (T.val (a • z₁ + b • z₂)) =
              (a : 𝕜) * f (T.val z₁) + (b : 𝕜) * f (T.val z₂) := by
            rw [ha1, hb1, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
              smul_eq_mul, smul_eq_mul]
          change (StrongDual.rankOneEval f (a • z₁ + b • z₂)) T =
            (a • StrongDual.toWeakDual (StrongDual.rankOneEval f z₁) +
              b • StrongDual.toWeakDual (StrongDual.rankOneEval f z₂)) T
          rw [StrongDual.rankOneEval_apply, hlin]
          change _ = (a • StrongDual.toWeakDual (StrongDual.rankOneEval f z₁)) T +
            (b • StrongDual.toWeakDual (StrongDual.rankOneEval f z₂)) T
          rw [WeakDual.real_smul_apply, WeakDual.real_smul_apply]
          rfl)⟩
    have hF_ext_sub : F.extremePoints ℝ ⊆ G₀ := by
      intro ψ hψ
      have hψ_ball : WeakDual.toStrongDual ψ ∈
          (Metric.closedBall (0 : StrongDual 𝕜 K) 1).extremePoints ℝ := by
        have hψ_w := hF_ext.extremePoints_subset_extremePoints hψ
        rw [mem_extremePoints] at hψ_w ⊢
        refine ⟨hψ_w.1, fun φ₁ hφ₁ φ₂ hφ₂ hseg ↦ ?_⟩
        obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
        have hcomb' : a • StrongDual.toWeakDual φ₁ + b • StrongDual.toWeakDual φ₂ = ψ :=
          congrArg StrongDual.toWeakDual (by
            ext T
            have h1 : (a • φ₁ + b • φ₂) T = ψ T :=
              congrArg (fun ξ : StrongDual 𝕜 K ↦ ξ T) hcomb
            change (a • StrongDual.toWeakDual φ₁) T + (b • StrongDual.toWeakDual φ₂) T = ψ T
            simpa [WeakDual.real_smul_apply, RCLike.real_smul_eq_coe_mul] using h1)
        obtain ⟨h₁, h₂⟩ := hψ_w.2 (StrongDual.toWeakDual φ₁) hφ₁ (StrongDual.toWeakDual φ₂) hφ₂
          ⟨a, b, ha, hb, hab, hcomb'⟩
        exact ⟨by ext T; exact congrArg (fun ξ : WeakDual 𝕜 K ↦ ξ T) h₁,
          by ext T; exact congrArg (fun ξ : WeakDual 𝕜 K ↦ ξ T) h₂⟩
      obtain ⟨z', hz', f', hf', hψ_eq⟩ := extremePoints_closedBall_compactOperator_subset hX hψ_ball
      have hψ_F := extremePoints_subset hψ
      have hψ_all : ∀ y : Y, ψ (ContinuousLinearMap.rankOneCompact g₀ y) = f y :=
        Set.mem_iInter.mp hψ_F.2
      have hpair : ∀ y : Y, g₀ z' * f' y = f y := by
        intro y
        have h2 : (WeakDual.toStrongDual ψ) (ContinuousLinearMap.rankOneCompact g₀ y) = f y :=
          hψ_all y
        rw [hψ_eq, StrongDual.rankOneEval_apply_rankOneCompact] at h2
        exact h2
      have hf'_norm : ‖f'‖ = 1 :=
        mem_sphere_zero_iff_norm.mp (extremePoints_closedBall_subset_sphere hf')
      have hz'_norm : ‖z'‖ = 1 :=
        mem_sphere_zero_iff_norm.mp (extremePoints_closedBall_subset_sphere hz')
      have hc_norm : ‖g₀ z'‖ = 1 := by
        have hnorm_eq : ‖g₀ z' • f'‖ = ‖f‖ := by
          congr 1; ext y; exact hpair y
        rw [norm_smul, hf'_norm, mul_one, hf_norm] at hnorm_eq
        exact hnorm_eq
      have hc_ne : g₀ z' ≠ 0 := by
        rintro h0; rw [h0, norm_zero] at hc_norm; exact zero_ne_one hc_norm
      let z : X := (g₀ z')⁻¹ • z'
      have hz_ball : z ∈ Metric.closedBall (0 : X) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, hc_norm, inv_one, hz'_norm, one_mul]
      refine ⟨StrongDual.rankOneEval f z, ⟨z, hz_ball, rfl⟩,
        congrArg StrongDual.toWeakDual ?_⟩
      change StrongDual.rankOneEval f z = WeakDual.toStrongDual ψ
      rw [hψ_eq]
      ext T
      simp only [StrongDual.rankOneEval_apply, z, map_smul, smul_eq_mul]
      have hf_eq : f = (g₀ z') • f' := by ext y; exact (hpair y).symm
      rw [hf_eq, smul_apply, smul_eq_mul]
      calc (g₀ z')⁻¹ * (g₀ z' * f' (T.val z'))
            = ((g₀ z')⁻¹ * g₀ z') * f' (T.val z') := by ring
        _ = 1 * f' (T.val z') := by rw [inv_mul_cancel₀ hc_ne]
        _ = f' (T.val z') := one_mul _
    have hF_sub_G₀ : F ⊆ G₀ := by
      have hkm := closure_convexHull_extremePoints hF_comp hF_conv
      rw [← hkm]
      exact hG₀_comp.isClosed.closure_subset_iff.mpr (convexHull_min hF_ext_sub hG₀_conv)
    rw [mem_extremePoints]
    refine ⟨hφ_ball, fun φ₁ hφ₁ φ₂ hφ₂ hseg ↦ ?_⟩
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
    have hψ_F : StrongDual.toWeakDual (StrongDual.rankOneEval f x) ∈ F := by
      refine ⟨hφ_ball, Set.mem_iInter.mpr fun v ↦ ?_⟩
      change (StrongDual.rankOneEval f x) (ContinuousLinearMap.rankOneCompact g₀ v) = f v
      rw [StrongDual.rankOneEval_apply_rankOneCompact, hg₀x]
      simp
    have hcomb_w : a • StrongDual.toWeakDual φ₁ + b • StrongDual.toWeakDual φ₂ =
        StrongDual.toWeakDual (StrongDual.rankOneEval f x) :=
      congrArg StrongDual.toWeakDual (by
        ext T
        have h1 : (a • φ₁ + b • φ₂) T = (StrongDual.rankOneEval f x) T :=
          congrArg (fun ξ : StrongDual 𝕜 K ↦ ξ T) hcomb
        change (a • StrongDual.toWeakDual φ₁) T + (b • StrongDual.toWeakDual φ₂) T =
          (StrongDual.rankOneEval f x) T
        simpa [WeakDual.real_smul_apply, RCLike.real_smul_eq_coe_mul] using h1)
    have hφ₁_F : StrongDual.toWeakDual φ₁ ∈ F :=
      hF_ext.left_mem_of_mem_openSegment hφ₁ hφ₂ hψ_F ⟨a, b, ha, hb, hab, hcomb_w⟩
    have hφ₂_F : StrongDual.toWeakDual φ₂ ∈ F :=
      hF_ext.right_mem_of_mem_openSegment hφ₁ hφ₂ hψ_F ⟨a, b, ha, hb, hab, hcomb_w⟩
    rcases hF_sub_G₀ hφ₁_F with ⟨_, ⟨z₁, hz₁, rfl⟩, h₁⟩
    rcases hF_sub_G₀ hφ₂_F with ⟨_, ⟨z₂, hz₂, rfl⟩, h₂⟩
    have hφ₁_eq : φ₁ = StrongDual.rankOneEval f z₁ := by
      ext T; exact congrArg (fun ξ : WeakDual 𝕜 K ↦ ξ T) h₁.symm
    have hφ₂_eq : φ₂ = StrongDual.rankOneEval f z₂ := by
      ext T; exact congrArg (fun ξ : WeakDual 𝕜 K ↦ ξ T) h₂.symm
    subst hφ₁_eq hφ₂_eq
    have hf_ne : f ≠ 0 := norm_ne_zero_iff.mp (hf_norm ▸ one_ne_zero)
    obtain ⟨y, hy⟩ := ContinuousLinearMap.exists_ne_zero hf_ne
    have hz_comb : a • z₁ + b • z₂ = x := by
      apply eq_of_forall_strongDual_eq (𝕜 := 𝕜)
      intro g
      have hpair :=
        congrArg (fun ψ : StrongDual 𝕜 K ↦ ψ (ContinuousLinearMap.rankOneCompact g y)) hcomb
      rw [add_apply, smul_apply, smul_apply, StrongDual.rankOneEval_apply_rankOneCompact,
        StrongDual.rankOneEval_apply_rankOneCompact, StrongDual.rankOneEval_apply_rankOneCompact,
        RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul] at hpair
      have hmul : ((a : 𝕜) * g z₁ + (b : 𝕜) * g z₂) * f y = g x * f y := by
        linear_combination hpair
      have hlin : g (a • z₁ + b • z₂) = (a : 𝕜) * g z₁ + (b : 𝕜) * g z₂ := by
        have ha1 : a • z₁ = (a : 𝕜) • z₁ := (algebraMap_smul 𝕜 a z₁).symm
        have hb1 : b • z₂ = (b : 𝕜) • z₂ := (algebraMap_smul 𝕜 b z₂).symm
        rw [ha1, hb1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      exact hlin.trans (mul_right_cancel₀ hy hmul)
    obtain ⟨hz₁_eq, hz₂_eq⟩ := (mem_extremePoints.mp hx).2 z₁ hz₁ z₂ hz₂
      ⟨a, b, ha, hb, hab, hz_comb⟩
    exact ⟨by rw [hz₁_eq], by rw [hz₂_eq]⟩

/-- **Ruess--Stegall theorem** for reflexive domain spaces: when `X` is reflexive, the real extreme
points of the closed dual unit ball of `compactOperator (RingHom.id 𝕜) X Y` are precisely the
rank-one functionals `StrongDual.rankOneEval f x` with `x` a real extreme point of the closed
unit ball of `X` and `f` a real extreme point of the closed dual unit ball of `Y`. -/
theorem StrongDual.mem_extremePoints_closedBall_compactOperator_iff
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X))
    (φ : StrongDual 𝕜 (compactOperator (RingHom.id 𝕜) X Y)) :
    φ ∈ (Metric.closedBall
      (0 : StrongDual 𝕜 (compactOperator (RingHom.id 𝕜) X Y)) 1).extremePoints ℝ ↔
      ∃ x ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ,
      ∃ f ∈ (Metric.closedBall (0 : StrongDual 𝕜 Y) 1).extremePoints ℝ,
        φ = StrongDual.rankOneEval f x :=
  ⟨extremePoints_closedBall_compactOperator_subset hX,
    by rintro ⟨x, hx, f, hf, rfl⟩; exact rankOneEval_mem_extremePoints_closedBall hX hx hf⟩

end ExtremeSection

end RuessStegall

/-! ### Norm attainment and pointwise smoothness of compact operators on reflexive spaces -/

section SmoothCompact

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- On a reflexive nontrivial normed space, every compact operator attains its operator norm
on the unit sphere. -/
theorem IsCompactOperator.normAttainmentSet_nonempty_of_reflexive [Nontrivial X]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X))
    {T : X →L[𝕜] Y} (hT : IsCompactOperator T) :
    T.normAttainmentSet.Nonempty := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  let u₀ : X := (‖x₀‖⁻¹ : 𝕜) • x₀
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_cancel₀ hx₀_pos.ne']
  by_cases hT0 : T = 0
  · subst hT0
    exact ⟨u₀, (ContinuousLinearMap.mem_normAttainmentSet_iff _).mpr ⟨hu₀_norm, by simp⟩⟩
  · have hT_pos : 0 < ‖T‖ := norm_pos_iff.mpr hT0
    let W : Set (WeakSpace 𝕜 X) := toWeakSpace 𝕜 X '' Metric.closedBall (0 : X) 1
    have hW : IsCompact W := TauCeti.isCompact_toWeakSpace_closedBall hX 0 1
    have hT_cont : Continuous (fun w : W ↦ ‖T ((toWeakSpace 𝕜 X).symm w.val)‖) :=
      (continuous_apply_weakSpace_closedBall hT).norm
    have hW_ne : (Set.univ : Set W).Nonempty :=
      ⟨⟨toWeakSpace 𝕜 X 0, ⟨0, by simp, rfl⟩⟩, Set.mem_univ _⟩
    obtain ⟨w₀, _, hw₀_max⟩ :=
      (isCompact_iff_isCompact_univ.mp hW).exists_isMaxOn hW_ne hT_cont.continuousOn
    rcases w₀.property with ⟨x, hx_ball, hx_eq⟩
    have hTx_ge : ∀ z : X, ‖z‖ ≤ 1 → ‖T z‖ ≤ ‖T x‖ := by
      intro z hz
      have h1 := hw₀_max
        (Set.mem_univ (⟨toWeakSpace 𝕜 X z, ⟨z, mem_closedBall_zero_iff.mpr hz, rfl⟩⟩ : W))
      have h2 : (toWeakSpace 𝕜 X).symm w₀.val = x := by
        apply (toWeakSpace 𝕜 X).injective; simpa using hx_eq.symm
      simpa [h2] using h1
    have hTx_norm : ‖T x‖ = ‖T‖ := by
      refine le_antisymm ?_ (T.opNorm_le_bound (norm_nonneg _) fun z ↦ ?_)
      · calc ‖T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
          _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx_ball) hT_pos.le
          _ = ‖T‖ := mul_one ‖T‖
      · by_cases hz : z = 0
        · simp [hz]
        · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
          let z₁ : X := (‖z‖⁻¹ : 𝕜) • z
          have hz₁_norm : ‖z₁‖ = 1 := by
            rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_cancel₀ hz_pos.ne']
          have hinv : (‖z‖ : 𝕜) * (‖z‖⁻¹ : 𝕜) = 1 :=
            mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr hz_pos.ne')
          have hTz : T z = (‖z‖ : 𝕜) • T z₁ := by
            simp only [z₁, map_smul, smul_smul, hinv, one_smul]
          rw [hTz, norm_smul, RCLike.norm_ofReal, abs_norm, mul_comm]
          exact mul_le_mul_of_nonneg_right (hTx_ge z₁ hz₁_norm.le) hz_pos.le
    have hx_norm : ‖x‖ = 1 := by
      refine le_antisymm (mem_closedBall_zero_iff.mp hx_ball) ?_
      have hle : ‖T‖ ≤ ‖T‖ * ‖x‖ := by
        calc ‖T‖ = ‖T x‖ := hTx_norm.symm
          _ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
      nlinarith
    exact ⟨x, (ContinuousLinearMap.mem_normAttainmentSet_iff T).mpr ⟨hx_norm, hTx_norm⟩⟩

private lemma rankOneEval_mem_unitDualitySet
    (T : compactOperator (RingHom.id 𝕜) X Y) {x : X}
    (hx : x ∈ T.val.normAttainmentSet) {f : StrongDual 𝕜 Y}
    (hf : f ∈ NormedSpace.unitDualitySet 𝕜 (T.val x)) :
    StrongDual.rankOneEval f x ∈ NormedSpace.unitDualitySet 𝕜 T := by
  obtain ⟨hx_norm, hTx_norm⟩ := (ContinuousLinearMap.mem_normAttainmentSet_iff T.val).mp hx
  obtain ⟨hf_norm, hfx⟩ := (NormedSpace.mem_unitDualitySet_iff).mp hf
  by_cases hT0 : T = 0
  · subst hT0
    refine (NormedSpace.mem_unitDualitySet_iff).mpr ⟨?_, by simp⟩
    rw [StrongDual.norm_rankOneEval, hf_norm, hx_norm, mul_one]
  · refine (NormedSpace.mem_unitDualitySet_iff_norm_le hT0).mpr ⟨?_, ?_⟩
    · exact (StrongDual.norm_rankOneEval_le f x).trans (by rw [hf_norm, hx_norm, mul_one])
    · change f (T.val x) = (‖T‖ : 𝕜)
      rw [hfx, hTx_norm]
      rfl

/-- If a compact operator `T` is smooth at `T` and Birkhoff--James orthogonal to `S`, then
`T x` is Birkhoff--James orthogonal to `S x` at every norm-attaining unit vector `x`. -/
theorem IsCompactOperator.isBirkhoffOrthogonal_apply_of_isSmoothAt
    {T S : compactOperator (RingHom.id 𝕜) X Y} (hT : NormedSpace.IsSmoothAt 𝕜 T)
    (hTS : NormedSpace.IsBirkhoffOrthogonal 𝕜 T S) {x : X}
    (hx : x ∈ T.val.normAttainmentSet) :
    NormedSpace.IsBirkhoffOrthogonal 𝕜 (T.val x) (S.val x) := by
  obtain ⟨hT_ne, hsub⟩ := (NormedSpace.isSmoothAt_iff_unitDualitySet_subsingleton).mp hT
  have hT_pos : 0 < ‖T‖ := norm_pos_iff.mpr hT_ne
  obtain ⟨_, hTx_norm⟩ := (ContinuousLinearMap.mem_normAttainmentSet_iff T.val).mp hx
  have hTx_ne : T.val x ≠ 0 := norm_ne_zero_iff.mp (hTx_norm ▸ hT_pos.ne')
  obtain ⟨f, hf⟩ := NormedSpace.unitDualitySet_nonempty 𝕜 hTx_ne
  have hr_mem : StrongDual.rankOneEval f x ∈ NormedSpace.unitDualitySet 𝕜 T :=
    rankOneEval_mem_unitDualitySet T hx hf
  obtain ⟨φ, hφ_dual, hφS⟩ := (NormedSpace.isBirkhoffOrthogonal_iff_exists_dualitySet).mp hTS
  obtain ⟨hφT, hφ_norm⟩ := (TauCeti.mem_dualitySet_iff).mp hφ_dual
  let ψ : StrongDual 𝕜 (compactOperator (RingHom.id 𝕜) X Y) := (‖T‖⁻¹ : 𝕜) • φ
  have hψ_mem : ψ ∈ NormedSpace.unitDualitySet 𝕜 T := by
    refine (NormedSpace.mem_unitDualitySet_iff).mpr ⟨?_, ?_⟩
    · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, hφ_norm, inv_mul_cancel₀ hT_pos.ne']
    · have hinv : (‖T‖⁻¹ : 𝕜) * (‖T‖ : 𝕜) = 1 :=
        inv_mul_cancel₀ (RCLike.ofReal_ne_zero.mpr hT_pos.ne')
      change (‖T‖⁻¹ : 𝕜) * φ T = (‖T‖ : 𝕜)
      rw [hφT, sq, ← mul_assoc, hinv, one_mul]
  have heq : StrongDual.rankOneEval f x = ψ := hsub hr_mem hψ_mem
  have hfSx : f (S.val x) = 0 := by
    change StrongDual.rankOneEval f x S = 0
    rw [heq]
    simp [ψ, hφS]
  obtain ⟨hf_norm, hfx⟩ := (NormedSpace.mem_unitDualitySet_iff).mp hf
  refine (NormedSpace.isBirkhoffOrthogonal_iff_exists_dualitySet).mpr
    ⟨(‖T.val x‖ : 𝕜) • f, TauCeti.smul_mem_dualitySet hf_norm.le hfx, ?_⟩
  simp [hfSx]

/-- **Smoothness characterization of compact operators on reflexive spaces**: for a compact
operator `T` on a reflexive Banach space `X`, `T` is smooth if and only if there exists a unit
vector `x` such that `M_T = {c • x | ‖c‖ = 1}` and `T x` is smooth in `Y`. -/
theorem IsCompactOperator.isSmoothAt_iff_of_reflexive
    [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X))
    (T : compactOperator (RingHom.id 𝕜) X Y) :
    NormedSpace.IsSmoothAt 𝕜 T ↔
      ∃ x : X, ‖x‖ = 1 ∧
        T.val.normAttainmentSet = {y : X | ∃ c : 𝕜, ‖c‖ = 1 ∧ y = c • x} ∧
        NormedSpace.IsSmoothAt 𝕜 (T.val x) := by
  constructor
  · intro hsm
    obtain ⟨hT_ne, hsub⟩ := (NormedSpace.isSmoothAt_iff_unitDualitySet_subsingleton).mp hsm
    have hT_pos : 0 < ‖T‖ := norm_pos_iff.mpr hT_ne
    have hX_nt : Nontrivial X := by
      by_contra hnot
      rw [not_nontrivial_iff_subsingleton] at hnot
      apply hT_ne
      ext z
      rw [Subsingleton.elim z 0, map_zero]
      rfl
    obtain ⟨x, hx⟩ := normAttainmentSet_nonempty_of_reflexive hX T.property
    obtain ⟨hx_norm, hTx_norm⟩ := (ContinuousLinearMap.mem_normAttainmentSet_iff T.val).mp hx
    have hTx_ne : T.val x ≠ 0 := norm_ne_zero_iff.mp (hTx_norm ▸ hT_pos.ne')
    have hTx_sm : NormedSpace.IsSmoothAt 𝕜 (T.val x) := by
      rw [NormedSpace.isSmoothAt_iff_unitDualitySet_subsingleton]
      refine ⟨hTx_ne, fun f₁ hf₁ f₂ hf₂ ↦ ?_⟩
      have heq : StrongDual.rankOneEval f₁ x = StrongDual.rankOneEval f₂ x :=
        hsub (rankOneEval_mem_unitDualitySet T hx hf₁) (rankOneEval_mem_unitDualitySet T hx hf₂)
      have hdiff : StrongDual.rankOneEval (f₁ - f₂) x = 0 := by
        ext S
        have := congrArg (fun φ : StrongDual 𝕜 _ ↦ φ S) heq
        simpa [sub_eq_zero] using this
      have hnorm0 : ‖StrongDual.rankOneEval (f₁ - f₂) x‖ = 0 := by rw [hdiff, norm_zero]
      rw [StrongDual.norm_rankOneEval, hx_norm, mul_one, norm_eq_zero, sub_eq_zero] at hnorm0
      exact hnorm0
    refine ⟨x, hx_norm, ?_, hTx_sm⟩
    ext z
    simp only [ContinuousLinearMap.mem_normAttainmentSet_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hz_norm, hTz_norm⟩
      have hz_mem : z ∈ T.val.normAttainmentSet :=
        (ContinuousLinearMap.mem_normAttainmentSet_iff T.val).mpr ⟨hz_norm, hTz_norm⟩
      have hTz_ne : T.val z ≠ 0 := norm_ne_zero_iff.mp (hTz_norm ▸ hT_pos.ne')
      obtain ⟨fz, hfz⟩ := NormedSpace.unitDualitySet_nonempty 𝕜 hTz_ne
      obtain ⟨fx, hfx⟩ := NormedSpace.unitDualitySet_nonempty 𝕜 hTx_ne
      have heq : StrongDual.rankOneEval fz z = StrongDual.rankOneEval fx x :=
        hsub (rankOneEval_mem_unitDualitySet T hz_mem hfz) (rankOneEval_mem_unitDualitySet T hx hfx)
      have hfz_norm : ‖fz‖ = 1 := ((NormedSpace.mem_unitDualitySet_iff).mp hfz).1
      have hfx_norm : ‖fx‖ = 1 := ((NormedSpace.mem_unitDualitySet_iff).mp hfx).1
      have hz_ne : z ≠ 0 := by
        rintro rfl; rw [norm_zero] at hz_norm; exact zero_ne_one hz_norm
      obtain ⟨gz, hgz_norm, hgzz⟩ := exists_dual_vector 𝕜 z (norm_ne_zero_iff.mpr hz_ne)
      rw [hz_norm] at hgzz
      have hfz_eq : fz = (gz x) • fx := by
        ext y
        have hpair := congrArg
          (fun ψ : StrongDual 𝕜 _ ↦ ψ (ContinuousLinearMap.rankOneCompact gz y)) heq
        simp only [StrongDual.rankOneEval_apply_rankOneCompact, hgzz] at hpair
        have h1 : fz y = gz x * fx y := by simpa using hpair
        simp [h1]
      have hgzx_norm : ‖gz x‖ = 1 := by
        have h1 : ‖fz‖ = ‖(gz x) • fx‖ := congrArg norm hfz_eq
        rwa [hfz_norm, norm_smul, hfx_norm, mul_one, eq_comm] at h1
      have hgzx_ne : gz x ≠ 0 := by
        rintro h0
        rw [h0, norm_zero] at hgzx_norm
        exact zero_ne_one hgzx_norm
      have hfx_ne : fx ≠ 0 := by rintro rfl; rw [norm_zero] at hfx_norm; exact zero_ne_one hfx_norm
      obtain ⟨y₀, hy₀⟩ := ContinuousLinearMap.exists_ne_zero hfx_ne
      have hx_eq : x = (gz x) • z := by
        apply eq_of_forall_strongDual_eq (𝕜 := 𝕜)
        intro g
        have hpair := congrArg
          (fun ψ : StrongDual 𝕜 _ ↦ ψ (ContinuousLinearMap.rankOneCompact g y₀)) heq
        simp only [StrongDual.rankOneEval_apply_rankOneCompact, hfz_eq,
          smul_apply, smul_eq_mul] at hpair
        have hmul : (g z * gz x) * fx y₀ = g x * fx y₀ := by
          rw [mul_assoc]
          exact hpair
        have hcancel := mul_right_cancel₀ hy₀ hmul
        rw [map_smul, smul_eq_mul, ← hcancel, mul_comm]
      refine ⟨(gz x)⁻¹, ?_, ?_⟩
      · rw [norm_inv, hgzx_norm, inv_one]
      · calc z = (1 : 𝕜) • z := (one_smul 𝕜 z).symm
          _ = ((gz x)⁻¹ * gz x) • z := by rw [inv_mul_cancel₀ hgzx_ne]
          _ = (gz x)⁻¹ • (gz x • z) := mul_smul _ _ _
          _ = (gz x)⁻¹ • x := by rw [← hx_eq]
    · rintro ⟨c, hc_norm, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [norm_smul, hc_norm, hx_norm, one_mul]
      · rw [map_smul, norm_smul, hc_norm, one_mul, hTx_norm]
  · rintro ⟨x, hx_norm, hM, hTx_sm⟩
    obtain ⟨hTx_ne, hTx_sub⟩ := (NormedSpace.isSmoothAt_iff_unitDualitySet_subsingleton).mp hTx_sm
    have hT_ne : T ≠ 0 := by
      rintro rfl
      exact hTx_ne rfl
    have hX_nt : Nontrivial X := ⟨⟨x, 0, by
      rintro rfl; rw [norm_zero] at hx_norm; exact zero_ne_one hx_norm⟩⟩
    obtain ⟨f₀, hf₀⟩ := NormedSpace.unitDualitySet_nonempty 𝕜 hTx_ne
    have hY_nt : Nontrivial (StrongDual 𝕜 Y) := ⟨⟨f₀, 0, by
      rintro rfl
      have h0 := ((NormedSpace.mem_unitDualitySet_iff).mp hf₀).1
      rw [norm_zero] at h0
      exact zero_ne_one h0⟩⟩
    rw [NormedSpace.isSmoothAt_iff_unitDualitySet_subsingleton]
    refine ⟨hT_ne, fun φ₁ hφ₁ φ₂ hφ₂ ↦ ?_⟩
    let D := NormedSpace.unitDualitySet 𝕜 T
    have hD_comp : IsCompact (StrongDual.toWeakDual '' D) :=
      NormedSpace.isCompact_toWeakDual_unitDualitySet hT_ne
    have hD_conv : Convex ℝ (StrongDual.toWeakDual '' D) := by
      rintro _ ⟨ψ₁, hψ₁, rfl⟩ _ ⟨ψ₂, hψ₂, rfl⟩ a b ha hb hab
      refine ⟨a • ψ₁ + b • ψ₂,
        NormedSpace.convex_unitDualitySet hT_ne hψ₁ hψ₂ ha hb hab, ?_⟩
      exact congrArg StrongDual.toWeakDual (by
        ext S
        change (a • ψ₁) S + (b • ψ₂) S =
          (a • StrongDual.toWeakDual ψ₁ + b • StrongDual.toWeakDual ψ₂) S
        rfl)
    have hD_ext : (StrongDual.toWeakDual '' D).extremePoints ℝ ⊆
        {StrongDual.toWeakDual (StrongDual.rankOneEval f₀ x)} := by
      rintro _ ⟨⟨ψ, hψ_mem, rfl⟩, hψ_ext⟩
      have hψ_D_ext : ψ ∈ D.extremePoints ℝ := by
        refine ⟨hψ_mem, fun ψ₁ hψ₁ ψ₂ hψ₂ hseg ↦ ?_⟩
        obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
        have hcomb' : a • StrongDual.toWeakDual ψ₁ + b • StrongDual.toWeakDual ψ₂ =
            StrongDual.toWeakDual ψ :=
          congrArg StrongDual.toWeakDual (by
            ext S
            have h1 : (a • ψ₁ + b • ψ₂) S = ψ S :=
              congrArg (fun ξ : StrongDual 𝕜 _ ↦ ξ S) hcomb
            change (a • StrongDual.toWeakDual ψ₁) S + (b • StrongDual.toWeakDual ψ₂) S = ψ S
            simpa [WeakDual.real_smul_apply, RCLike.real_smul_eq_coe_mul] using h1)
        have h₁ := hψ_ext ⟨ψ₁, hψ₁, rfl⟩ ⟨ψ₂, hψ₂, rfl⟩ ⟨a, b, ha, hb, hab, hcomb'⟩
        ext S
        exact congrArg (fun ξ : WeakDual 𝕜 _ ↦ ξ S) h₁
      have hψ_ball_ext := NormedSpace.extremePoints_unitDualitySet_subset hT_ne hψ_D_ext
      obtain ⟨z, hz_ext, f, hf_ext, rfl⟩ :=
        extremePoints_closedBall_compactOperator_subset hX hψ_ball_ext
      have hz_norm : ‖z‖ = 1 :=
        mem_sphere_zero_iff_norm.mp (extremePoints_closedBall_subset_sphere hz_ext)
      have hf_norm : ‖f‖ = 1 :=
        mem_sphere_zero_iff_norm.mp (extremePoints_closedBall_subset_sphere hf_ext)
      have hψ_mem : StrongDual.rankOneEval f z ∈ D := extremePoints_subset hψ_D_ext
      have hfTz : f (T.val z) = (‖T‖ : 𝕜) := ((NormedSpace.mem_unitDualitySet_iff).mp hψ_mem).2
      have hTz_norm : ‖T.val z‖ = ‖T‖ := by
        refine le_antisymm (by simpa [hz_norm] using T.val.le_opNorm z) ?_
        calc ‖T‖ = ‖(‖T‖ : 𝕜)‖ := by rw [RCLike.norm_ofReal, abs_norm]
          _ = ‖f (T.val z)‖ := by rw [hfTz]
          _ ≤ ‖f‖ * ‖T.val z‖ := f.le_opNorm (T.val z)
          _ = ‖T.val z‖ := by rw [hf_norm, one_mul]
      have hz_att : z ∈ T.val.normAttainmentSet :=
        (ContinuousLinearMap.mem_normAttainmentSet_iff T.val).mpr ⟨hz_norm, hTz_norm⟩
      rw [hM] at hz_att
      rcases hz_att with ⟨c, hc_norm, rfl⟩
      have hTx_norm : ‖T.val x‖ = ‖T‖ := by
        have hx_mem : x ∈ T.val.normAttainmentSet := by
          rw [hM]; exact ⟨1, by simp, (one_smul 𝕜 x).symm⟩
        exact ((ContinuousLinearMap.mem_normAttainmentSet_iff T.val).mp hx_mem).2
      have hcf_mem : c • f ∈ NormedSpace.unitDualitySet 𝕜 (T.val x) := by
        refine (NormedSpace.mem_unitDualitySet_iff).mpr ⟨?_, ?_⟩
        · rw [norm_smul, hc_norm, hf_norm, one_mul]
        · simp only [smul_apply, smul_eq_mul]
          have h1 : f (T.val (c • x)) = (‖T‖ : 𝕜) := hfTz
          rw [map_smul, map_smul, smul_eq_mul] at h1
          rw [hTx_norm]
          exact h1
      have hcf_eq : c • f = f₀ := hTx_sub hcf_mem hf₀
      rw [mem_singleton_iff]
      refine congrArg StrongDual.toWeakDual ?_
      change StrongDual.rankOneEval f (c • x) = StrongDual.rankOneEval f₀ x
      ext S
      simp only [StrongDual.rankOneEval_apply, map_smul, smul_eq_mul]
      have h2 := congrArg (fun g : StrongDual 𝕜 Y ↦ g (S.val x)) hcf_eq
      simp only [smul_apply, smul_eq_mul] at h2
      exact h2
    have hD_sub : StrongDual.toWeakDual '' D ⊆
        {StrongDual.toWeakDual (StrongDual.rankOneEval f₀ x)} := by
      rw [← closure_convexHull_extremePoints hD_comp hD_conv]
      exact isClosed_singleton.closure_subset_iff.mpr
        (convexHull_min hD_ext (convex_singleton _))
    have h1 := hD_sub ⟨φ₁, hφ₁, rfl⟩
    have h2 := hD_sub ⟨φ₂, hφ₂, rfl⟩
    rw [mem_singleton_iff] at h1 h2
    ext S
    exact congrArg (fun ξ : WeakDual 𝕜 _ ↦ ξ S) (h1.trans h2.symm)

end SmoothCompact
