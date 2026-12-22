module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.Function.Lp.Norm
public import TauCeti.MeasureTheory.Function.Lp.Order

import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Normed.Module.HahnBanach.Basic

/-!
# Injective Banach Spaces, $\ell^\infty(\Gamma)$, and $L^\infty(\nu)$

Extension theory for injective normed and locally convex spaces over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ under standard Lean axioms:
`LocallyConvex.IsInjectiveNormed` and `LocallyConvex.IsInjectiveLCS`, coordinatewise injectivity of
$\ell^\infty(\Gamma, \mathbb{K})$, isometric retraction transfer to completeness and LCS
injectivity, Dedekind completeness of $L^\infty(\nu)$ and Kantorovich--Hahn--Banach, real and
complex $L^\infty(\nu)$ injectivity, and positive/negative witnesses ($\ell^\infty(\mathbb{N})$,
$L^\infty([0, 1])$, and Whitley's $c_0(\mathbb{N})$ witness).

## Main declarations

- `LocallyConvex.IsInjectiveNormed`, `LocallyConvex.isInjectiveNormed_def`,
  `LocallyConvex.isInjectiveNormed_iff`, `LocallyConvex.isInjectiveNormed_iff_closedSubmodule`,
  `LocallyConvex.IsInjectiveLCS`, `LocallyConvex.isInjectiveLCS_def`,
  `LocallyConvex.isInjectiveLCS_iff`, `LocallyConvex.IsInjectiveLCS.isInjectiveNormed`
- `lp.isInjectiveNormed_top`, `lp.isInjectiveLCS_top`,
  `LocallyConvex.IsInjectiveNormed.completeSpace`,
  `LocallyConvex.IsInjectiveNormed.isInjectiveLCS`,
  `LinearMap.exists_extension_of_le_sublinear_condComplete`
- `MeasureTheory.Lp.exists_isLUB_of_bddAbove`, `MeasureTheory.Lp.exists_isGLB_of_bddBelow`,
  `MeasureTheory.Lp.conditionallyCompleteLatticeTop`,
  `MeasureTheory.Lp.exists_extension_norm_eq_top_real`,
  `MeasureTheory.Lp.isInjectiveNormed_top_real`, `MeasureTheory.Lp.isInjectiveNormed_top`,
  `MeasureTheory.Lp.isInjectiveLCS_top`
- `lp.nontrivial_isInjective_infty_nat`, `lp.nontrivial_isInjective_infty_nat_complex`,
  `MeasureTheory.Lp.nontrivial_isInjective_Icc_real`,
  `MeasureTheory.Lp.nontrivial_isInjective_Icc_complex`, `lp.nullSeqSubmodule`,
  `lp.not_isInjectiveNormed_nullSeqSubmodule`, `lp.not_isInjectiveLCS_nullSeqSubmodule`

## References

* Saak Gabriyelyan, *Limited type subsets of locally convex spaces*, arXiv:2403.02016 (2024)
  (source licensed under CC0 1.0).
-/

@[expose] public section

open Bornology Filter MeasureTheory Metric Set Topology
open scoped ComplexOrder ENNReal NNReal

/-! ### Injectivity Predicates for Normed and Locally Convex Spaces -/

namespace LocallyConvex

section Predicates

/-- A normed $\mathbb{K}$-space `X` is *normed-injective in universe `u`* if every continuous
$\mathbb{K}$-linear map from a submodule `H ≤ E` of a normed $\mathbb{K}$-space `E : Type u` into
`X` extends to a continuous $\mathbb{K}$-linear map `E →L[𝕜] X`. -/
def IsInjectiveNormed.{u, u_𝕜, v} (𝕜 : Type u_𝕜) (X : Type v) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E] (H : Submodule 𝕜 E)
    (T : H →L[𝕜] X), ∃ Tbar : E →L[𝕜] X, ∀ h : H, Tbar h = T h

/-- Definitional unfolding of `LocallyConvex.IsInjectiveNormed`. -/
theorem isInjectiveNormed_def.{u, u_𝕜, v} (𝕜 : Type u_𝕜) (X : Type v) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    IsInjectiveNormed.{u, u_𝕜, v} 𝕜 X = ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
      (H : Submodule 𝕜 E) (T : H →L[𝕜] X), ∃ Tbar : E →L[𝕜] X, ∀ h : H, Tbar h = T h := rfl

/-- Characterization of `LocallyConvex.IsInjectiveNormed`. -/
@[simp, grind =]
theorem isInjectiveNormed_iff.{u, u_𝕜, v} (𝕜 : Type u_𝕜) (X : Type v) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    IsInjectiveNormed.{u, u_𝕜, v} 𝕜 X ↔ ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
      (H : Submodule 𝕜 E) (T : H →L[𝕜] X), ∃ Tbar : E →L[𝕜] X, ∀ h : H, Tbar h = T h := Iff.rfl

/-- A complete normed $\mathbb{K}$-space `X` is normed-injective in universe `u` if and only if
every continuous $\mathbb{K}$-linear map from a *closed* submodule `K ≤ E` of a normed
$\mathbb{K}$-space `E : Type u` extends to `E →L[𝕜] X`. -/
theorem isInjectiveNormed_iff_closedSubmodule.{u, u_𝕜, v} (𝕜 : Type u_𝕜) (X : Type v)
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] :
    IsInjectiveNormed.{u, u_𝕜, v} 𝕜 X ↔
      ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E] (K : Submodule 𝕜 E),
        IsClosed (K : Set E) → ∀ T : K →L[𝕜] X, ∃ Tbar : E →L[𝕜] X, ∀ k : K, Tbar k = T k := by
  refine ⟨fun hX E _ _ K _ T ↦ hX E K T, fun hclosed E _ _ H T ↦ ?_⟩
  let K : Submodule 𝕜 E := H.topologicalClosure
  let e : H →L[𝕜] K :=
    { toLinearMap := Submodule.inclusion H.le_topologicalClosure
      cont := continuous_inclusion H.le_topologicalClosure }
  have he_ui : IsUniformInducing e := (Isometry.of_dist_eq (f := e) fun _ _ ↦ rfl).isUniformInducing
  have he_dense : DenseRange e :=
    (denseRange_inclusion_iff H.le_topologicalClosure).mpr (H.topologicalClosure_coe).le
  obtain ⟨Tbar, hTbar⟩ := hclosed E K H.isClosed_topologicalClosure (T.extend e)
  exact ⟨Tbar, fun h ↦ (hTbar (e h)).trans (ContinuousLinearMap.extend_eq T he_dense he_ui h)⟩

/-- A topological $\mathbb{K}$-vector space `X` over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$
is *locally-convex-injective in universe `u`* if every continuous $\mathbb{K}$-linear map from a
submodule `H ≤ E` of a locally convex $\mathbb{K}$-space `E : Type u` into `X` extends to a
continuous $\mathbb{K}$-linear map `E →L[𝕜] X`. -/
def IsInjectiveLCS.{u, u_𝕜, v} (𝕜 : Type u_𝕜) (X : Type v) [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] : Prop :=
  ∀ (E : Type u) [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] (H : Submodule 𝕜 E) (T : H →L[𝕜] X),
    ∃ Tbar : E →L[𝕜] X, ∀ h : H, Tbar h = T h

/-- Definitional unfolding of `LocallyConvex.IsInjectiveLCS`. -/
theorem isInjectiveLCS_def.{u, u_𝕜, v} (𝕜 : Type u_𝕜) (X : Type v) [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] :
    IsInjectiveLCS.{u, u_𝕜, v} 𝕜 X = ∀ (E : Type u) [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
      [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
      [LocallyConvexSpace ℝ E] (H : Submodule 𝕜 E) (T : H →L[𝕜] X),
      ∃ Tbar : E →L[𝕜] X, ∀ h : H, Tbar h = T h := rfl

/-- Characterization of `LocallyConvex.IsInjectiveLCS`. -/
@[simp, grind =]
theorem isInjectiveLCS_iff.{u, u_𝕜, v} (𝕜 : Type u_𝕜) (X : Type v) [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] :
    IsInjectiveLCS.{u, u_𝕜, v} 𝕜 X ↔ ∀ (E : Type u) [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
      [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
      [LocallyConvexSpace ℝ E] (H : Submodule 𝕜 E) (T : H →L[𝕜] X),
      ∃ Tbar : E →L[𝕜] X, ∀ h : H, Tbar h = T h := Iff.rfl

/-- Any normed space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ that is injective in the
category of locally convex spaces in universe `u` is also normed-injective in universe `u`. -/
theorem IsInjectiveLCS.isInjectiveNormed.{u, u_𝕜, v} {𝕜 : Type u_𝕜} {X : Type v} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (hX : IsInjectiveLCS.{u, u_𝕜, v} 𝕜 X) :
    IsInjectiveNormed.{u, u_𝕜, v} 𝕜 X := fun E _ _ H T ↦ by
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := RestrictScalars.isScalarTower ℝ 𝕜 E
  have : LocallyConvexSpace ℝ E := NormedSpace.toLocallyConvexSpace' 𝕜
  exact hX E H T

end Predicates

end LocallyConvex

/-! ### Injectivity of $\ell^\infty(\Gamma, \mathbb{K})$ -/

section LInfty

namespace lp

open LocallyConvex

private lemma rclike_polynormableSpace {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] : PolynormableSpace 𝕜 E := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace 𝕜 E := TauCeti.locallyConvexSpace_RCLike_iff.mpr inferInstance
  infer_instance

/-- Every sequence space $\ell^\infty(\Gamma, \mathbb{K})$ over a field satisfying
`IsRCLikeNormedField` is normed-injective in every universe `u`. -/
theorem isInjectiveNormed_top.{u, u_𝕜, w} {𝕜 : Type u_𝕜} [NontriviallyNormedField 𝕜]
    [IsRCLikeNormedField 𝕜] (Γ : Type w) :
    IsInjectiveNormed.{u, u_𝕜, max w u_𝕜} 𝕜 (lp (fun _ : Γ ↦ 𝕜) ∞) := fun _ _ _ H T ↦
  let ⟨Tbar, hTbar, _⟩ := Submodule.exists_extension_lpInfty H T
  ⟨Tbar, fun h ↦ DFunLike.congr_fun hTbar h⟩

/-- Every sequence space $\ell^\infty(\Gamma, \mathbb{K})$ over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is locally-convex-injective in every universe `u`. -/
theorem isInjectiveLCS_top.{u, u_𝕜, w} {𝕜 : Type u_𝕜} [RCLike 𝕜] (Γ : Type w) :
    IsInjectiveLCS.{u, u_𝕜, max w u_𝕜} 𝕜 (lp (fun _ : Γ ↦ 𝕜) ∞) := by
  classical
  intro E _ _ _ _ _ _ _ _ H T
  have : PolynormableSpace 𝕜 E := rclike_polynormableSpace
  obtain ⟨q, hq_cont, hq⟩ := Seminorm.exists_le_comp_of_isInducing (f := H.subtype)
    (p := (normSeminorm 𝕜 (lp (fun _ : Γ ↦ 𝕜) ∞)).comp T.toLinearMap)
    T.continuous.norm IsInducing.subtypeVal
  choose g hg_ext hg_bound using fun i : Γ ↦
    Module.Dual.exists_continuous_extension_of_le_seminorm H
      ((lp.evalCLM 𝕜 (fun _ : Γ ↦ 𝕜) ∞ i).toLinearMap.comp T.toLinearMap) hq_cont fun h ↦
      (lp.norm_apply_le_norm ENNReal.top_ne_zero (T h) i).trans (hq h)
  let Tbarₗ : E →ₗ[𝕜] lp (fun _ : Γ ↦ 𝕜) ∞ :=
    { toFun x := ⟨fun i ↦ g i x, memℓp_infty ⟨q x, by rintro _ ⟨i, rfl⟩; exact hg_bound i x⟩⟩
      map_add' x y := lp.ext (funext fun i ↦ (g i).map_add x y)
      map_smul' c x := lp.ext (funext fun i ↦ (g i).map_smul c x) }
  refine ⟨⟨Tbarₗ, continuous_of_continuousAt_zero Tbarₗ <| ?_⟩,
    fun h ↦ lp.ext (funext fun i ↦ hg_ext i h)⟩
  rw [ContinuousAt, map_zero, Metric.tendsto_nhds]; intro ε hε
  filter_upwards [Seminorm.ball_mem_nhds hq_cont hε] with x hx; rw [dist_zero_right]
  exact (lp.norm_le_of_forall_le (apply_nonneg q x) fun i ↦ hg_bound i x).trans_lt
    (q.mem_ball_zero.mp hx)

end lp

end LInfty

/-! ### From Normed Injectivity to Completeness and Locally Convex Injectivity -/

namespace LocallyConvex

section NormedToLCS

private lemma exists_isometric_retract_lp_top.{u_𝕜, v} {𝕜 : Type u_𝕜} {X : Type v} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (hX : IsInjectiveNormed.{max u_𝕜 v, u_𝕜, v} 𝕜 X) :
    ∃ (Γ : Type (max u_𝕜 v)) (ι : X →ₗᵢ[𝕜] lp (fun _ : Γ ↦ 𝕜) ∞)
      (P : lp (fun _ : Γ ↦ 𝕜) ∞ →L[𝕜] X), ∀ x : X, P (ι x) = x := by
  let Γ : Type (max u_𝕜 v) := Metric.closedBall (0 : StrongDual 𝕜 X) 1
  let ιₗ : X →ₗ[𝕜] lp (fun _ : Γ ↦ 𝕜) ∞ :=
    { toFun x := ⟨fun φ ↦ φ.val x, memℓp_infty ⟨‖x‖, by
        rintro _ ⟨φ, rfl⟩
        exact (φ.val.le_opNorm x).trans
          (mul_le_of_le_one_left (norm_nonneg x) (mem_closedBall_zero_iff.mp φ.property))⟩⟩
      map_add' x y := lp.ext (funext fun φ ↦ φ.val.map_add x y)
      map_smul' c x := lp.ext (funext fun φ ↦ φ.val.map_smul c x) }
  let ι : X →ₗᵢ[𝕜] lp (fun _ : Γ ↦ 𝕜) ∞ :=
    { toLinearMap := ιₗ
      norm_map' x := le_antisymm (lp.norm_le_of_forall_le (norm_nonneg x) fun φ ↦
        (φ.val.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x)
          (mem_closedBall_zero_iff.mp φ.property))) (by
        obtain ⟨g, hg_norm, hgx⟩ := exists_dual_vector'' 𝕜 x
        rw [show ‖x‖ = ‖g x‖ by rw [hgx, RCLike.norm_coe_norm]]
        exact lp.norm_apply_le_norm ENNReal.top_ne_zero (ιₗ x)
          ⟨g, mem_closedBall_zero_iff.mpr hg_norm⟩) }
  obtain ⟨P, hP⟩ := hX (lp (fun _ : Γ ↦ 𝕜) ∞) (LinearMap.range ι.toLinearMap)
    (LinearIsometry.equivRange ι).symm.toLinearIsometry.toContinuousLinearMap
  refine ⟨Γ, ι, P, fun x ↦ ?_⟩
  have hx := hP (LinearIsometry.equivRange ι x)
  change P (ι x) = (LinearIsometry.equivRange ι).symm (LinearIsometry.equivRange ι x) at hx
  simpa only [LinearIsometryEquiv.symm_apply_apply] using hx

/-- Every normed $\mathbb{K}$-space (`[RCLike 𝕜]`) that is normed-injective in universe `max u_𝕜 v`
is complete (a Banach space), as it is a continuous linear retract of
$\ell^\infty(B_{X'}, \mathbb{K})$. -/
theorem IsInjectiveNormed.completeSpace.{u_𝕜, v} {𝕜 : Type u_𝕜} {X : Type v} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (hX : IsInjectiveNormed.{max u_𝕜 v, u_𝕜, v} 𝕜 X) : CompleteSpace X := by
  obtain ⟨_, ι, P, hP⟩ := exists_isometric_retract_lp_top hX
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (ι.isometry.uniformContinuous.comp_cauchySeq hf)
  exact ⟨P y, by simpa only [Function.comp_def, hP] using P.continuous.continuousAt.tendsto.comp hy⟩

/-- **Injectivity of injective Banach spaces as locally convex spaces**: if `X : Type v` over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is normed-injective in universe `max u_𝕜 v`, then
`X` is locally-convex-injective in every universe `u`. -/
theorem IsInjectiveNormed.isInjectiveLCS.{u, u_𝕜, v} {𝕜 : Type u_𝕜} {X : Type v} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (hX : IsInjectiveNormed.{max u_𝕜 v, u_𝕜, v} 𝕜 X) : IsInjectiveLCS.{u, u_𝕜, v} 𝕜 X := by
  obtain ⟨Γ, ι, P, hP⟩ := exists_isometric_retract_lp_top hX
  intro E _ _ _ _ _ _ _ _ H T
  obtain ⟨Ttilde, hTtilde⟩ := lp.isInjectiveLCS_top.{u} Γ E H (ι.toContinuousLinearMap.comp T)
  exact ⟨P.comp Ttilde, fun h ↦ by simp [hTtilde h, hP]⟩

end NormedToLCS

end LocallyConvex

/-! ### Kantorovich--Hahn--Banach and Dedekind Completeness of `Lp ℝ ⊤ ν` -/

section Kantorovich

namespace LinearMap

private lemma kantorovich_step {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [ConditionallyCompleteLattice F] [IsOrderedAddMonoid F]
    [Module ℝ F] [IsOrderedModule ℝ F] (p : E → F)
    (p_hom : ∀ c : ℝ, 0 < c → ∀ x, p (c • x) = c • p x) (p_add : ∀ x y, p (x + y) ≤ p x + p y)
    (f : E →ₗ.[ℝ] F) (hf : ∀ x : f.domain, f x ≤ p x) (hdom : f.domain ≠ ⊤) :
    ∃ g : E →ₗ.[ℝ] F, f < g ∧ ∀ x : g.domain, g x ≤ p x := by
  obtain ⟨y, hy⟩ : ∃ y : E, y ∉ f.domain := by
    by_contra h; push Not at h; exact hdom (eq_top_iff.mpr fun z _ ↦ h z)
  let S : Set F := Set.range fun x : f.domain ↦ f x - p ((x : E) - y)
  have hbound (x' : f.domain) : ∀ s ∈ S, s ≤ p ((x' : E) + y) - f x' := by
    rintro _ ⟨x, rfl⟩; rw [sub_le_sub_iff]
    calc f x + f x' = f (x + x') := (f.map_add x x').symm
      _ ≤ p ((x : E) + x') := hf (x + x')
      _ = p (((x : E) - y) + ((x' : E) + y)) := by rw [sub_add_add_cancel]
      _ ≤ p ((x' : E) + y) + p ((x : E) - y) := (p_add _ _).trans_eq (add_comm _ _)
  let c : F := sSup S
  have le_c (x : f.domain) : f x - p ((x : E) - y) ≤ c :=
    le_csSup ⟨p ((0 : E) + y) - f 0, hbound 0⟩ ⟨x, rfl⟩
  have c_le (x' : f.domain) : c ≤ p ((x' : E) + y) - f x' :=
    csSup_le ⟨f 0 - p ((0 : E) - y), 0, rfl⟩ (hbound x')
  refine ⟨f.supSpanSingleton y c hy, lt_iff_le_not_ge.2 ⟨f.left_le_sup _ _, fun H ↦ ?_⟩, ?_⟩
  · have Hdom := LinearPMap.domain_mono.monotone H
    rw [LinearPMap.domain_supSpanSingleton, sup_le_iff, Submodule.span_le,
      singleton_subset_iff] at Hdom
    exact hy Hdom.2
  · rintro ⟨z, hz⟩
    rcases Submodule.mem_sup.1 hz with ⟨x, hx, y', hy', rfl⟩
    rcases Submodule.mem_span_singleton.1 hy' with ⟨r, rfl⟩
    rw [LinearPMap.supSpanSingleton_apply_mk _ _ _ _ _ hx]
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · let t : ℝ := -r; have ht : 0 < t := neg_pos.mpr hr
      have h1 := smul_le_smul_of_nonneg_left (le_c (t⁻¹ • ⟨x, hx⟩)) ht.le
      rw [smul_sub, f.map_smul, smul_smul, mul_inv_cancel₀ ht.ne', one_smul, ← p_hom t ht,
        smul_sub, Submodule.coe_smul, smul_smul, mul_inv_cancel₀ ht.ne', one_smul,
        show x - t • y = x + r • y by simp [t, neg_smul, sub_eq_add_neg],
        show t • c = -(r • c) by simp [t, neg_smul]] at h1
      calc f ⟨x, hx⟩ + (RingHom.id ℝ) r • c
          = (f ⟨x, hx⟩ - p (x + r • y)) + r • c + p (x + r • y) := by
            simp only [RingHom.id_apply]; abel
        _ ≤ -(r • c) + r • c + p (x + r • y) := add_le_add (add_le_add h1 (le_refl _)) (le_refl _)
        _ = p (x + r • y) := by abel
    · simp only [RingHom.id_apply, zero_smul, add_zero]; exact hf ⟨x, hx⟩
    · have h1 := smul_le_smul_of_nonneg_left (c_le (r⁻¹ • ⟨x, hx⟩)) hr.le
      rw [smul_sub, f.map_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, ← p_hom r hr,
        smul_add, Submodule.coe_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul] at h1
      calc f ⟨x, hx⟩ + (RingHom.id ℝ) r • c
          ≤ f ⟨x, hx⟩ + (p (x + r • y) - f ⟨x, hx⟩) := add_le_add (le_refl _) h1
        _ = p (x + r • y) := by abel

/-- **Kantorovich--Hahn--Banach Theorem**: if `F` is a Dedekind-complete
(`ConditionallyCompleteLattice`) ordered real vector space and `p : E → F` is sublinear, then any
linear map `f : H →ₗ[ℝ] F` on a subspace `H ≤ E` dominated by `p` extends to a global linear map
`g : E →ₗ[ℝ] F` satisfying `g x ≤ p x` for all `x : E`. -/
theorem exists_extension_of_le_sublinear_condComplete {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [ConditionallyCompleteLattice F] [IsOrderedAddMonoid F]
    [Module ℝ F] [IsOrderedModule ℝ F] (H : Submodule ℝ E) (f : H →ₗ[ℝ] F) (p : E → F)
    (p_hom : ∀ c : ℝ, 0 < c → ∀ x, p (c • x) = c • p x)
    (p_add : ∀ x y, p (x + y) ≤ p x + p y) (hf : ∀ x : H, f x ≤ p x) :
    ∃ g : E →ₗ[ℝ] F, (∀ x : H, g x = f x) ∧ ∀ x : E, g x ≤ p x := by
  let S : Set (E →ₗ.[ℝ] F) := { q | ∀ x : q.domain, q x ≤ p x }
  have hSc : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hcs c_chain y hy
    have hcd : DirectedOn (· ≤ ·) c := c_chain.directedOn
    refine ⟨LinearPMap.sSup c hcd, fun ⟨x, hx⟩ ↦ ?_, fun _ ↦ LinearPMap.le_sSup hcd⟩
    have hdir : DirectedOn (· ≤ ·) (LinearPMap.domain '' c) :=
      directedOn_image.2 (hcd.mono LinearPMap.domain_mono.monotone)
    rcases (Submodule.mem_sSup_of_directed (Set.Nonempty.image _ ⟨y, hy⟩) hdir).1 hx with
      ⟨_, ⟨q, hqc, rfl⟩, hqx⟩
    rw [← (LinearPMap.le_sSup hcd hqc).2 (x := ⟨x, hqx⟩) (y := ⟨x, hx⟩) rfl]
    exact hcs hqc ⟨x, hqx⟩
  obtain ⟨q, hpq, hqs, hqmax⟩ := zorn_le_nonempty₀ S hSc ⟨H, f⟩ hf
  have htop : q.domain = ⊤ := by
    by_contra hdom
    obtain ⟨r, hqr, hr⟩ := kantorovich_step p p_hom p_add q hqs hdom
    exact hqr.ne' <| (hqmax hr hqr.le).antisymm hqr.le
  refine ⟨q.toFun.comp (LinearMap.id.codRestrict q.domain fun _ ↦ htop.symm ▸ trivial),
    fun x ↦ (hpq.2 (x := x) (y := ⟨x.val, htop.symm ▸ trivial⟩) rfl).symm,
    fun x ↦ hqs ⟨x, htop.symm ▸ trivial⟩⟩

end LinearMap

namespace MeasureTheory.Lp

open LocallyConvex

/-- **Dedekind completeness (least upper bounds) of $L^\infty(\nu)$**: on any finite measure space,
every nonempty subset `S ⊆ Lp ℝ ⊤ ν` that is bounded above admits a least upper bound in
`Lp ℝ ⊤ ν`. -/
theorem exists_isLUB_of_bddAbove {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {S : Set (Lp ℝ ⊤ ν)} (hS_ne : S.Nonempty) (hS_bdd : BddAbove S) :
    ∃ u : Lp ℝ ⊤ ν, IsLUB S u := by
  classical
  obtain ⟨f₀, hf₀⟩ := hS_ne; obtain ⟨M, hM⟩ := hS_bdd
  let D : Set (Lp ℝ ⊤ ν) := { g | ∃ (t : Finset (Lp ℝ ⊤ ν)) (ht : t.Nonempty),
    (↑t : Set (Lp ℝ ⊤ ν)) ⊆ S ∧ g = t.sup' ht id }
  have hS_sub_D : S ⊆ D := fun f hf ↦ ⟨{f}, Finset.singleton_nonempty f, by simpa using hf, by simp⟩
  have hf₀_D : f₀ ∈ D := hS_sub_D hf₀
  have hD_le_M : ∀ g ∈ D, g ≤ M := fun g ⟨t, ht, htS, hg⟩ ↦
    hg ▸ Finset.sup'_le ht id fun f hf ↦ hM (htS hf)
  have hD_sup : ∀ g₁ ∈ D, ∀ g₂ ∈ D, g₁ ⊔ g₂ ∈ D := by
    rintro _ ⟨t₁, ht₁, ht₁S, rfl⟩ _ ⟨t₂, ht₂, ht₂S, rfl⟩
    exact ⟨t₁ ∪ t₂, ht₁.mono Finset.subset_union_left,
      Finset.coe_union t₁ t₂ ▸ Set.union_subset ht₁S ht₂S,
      (Finset.sup'_union (f := id) ht₁ ht₂).symm⟩
  let I : Lp ℝ ⊤ ν → ℝ := fun g ↦ ∫ ω, (g : α → ℝ) ω ∂ν
  have hI_mono : Monotone I := fun g₁ g₂ hle ↦ integral_mono_ae
    ((Lp.memLp g₁).integrable le_top) ((Lp.memLp g₂).integrable le_top) ((Lp.coeFn_le g₁ g₂).2 hle)
  have hID_bdd : BddAbove (I '' D) :=
    ⟨I M, by rintro _ ⟨g, hgD, rfl⟩; exact hI_mono (hD_le_M g hgD)⟩
  let α₀ : ℝ := sSup (I '' D)
  choose seq hseq_D hseq_gt using fun n : ℕ ↦
    let ⟨_, ⟨g, hgD, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup
      (⟨I f₀, f₀, hf₀_D, rfl⟩ : (I '' D).Nonempty)
      (sub_lt_self α₀ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
    (⟨g, hgD, hgt⟩ : ∃ g ∈ D, α₀ - 1 / ((n : ℝ) + 1) < I g)
  let h : ℕ → Lp ℝ ⊤ ν := Nat.rec f₀ (fun n prev ↦ prev ⊔ seq n)
  have hh_D (n : ℕ) : h n ∈ D := Nat.rec hf₀_D (fun k ih ↦ hD_sup (h k) ih (seq k) (hseq_D k)) n
  have hh_mono : Monotone h := monotone_nat_of_le_succ fun _ ↦ le_sup_left
  have hf₀_le_h (n : ℕ) : f₀ ≤ h n := hh_mono (Nat.zero_le n)
  have hh_le_M (n : ℕ) : h n ≤ M := hD_le_M (h n) (hh_D n)
  have hI_tendsto : Tendsto (fun n ↦ I (h n)) atTop (𝓝 α₀) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
      (fun n ↦ (hseq_gt n).le.trans (hI_mono le_sup_right))
      (fun n ↦ le_csSup hID_bdd ⟨h (n + 1), hh_D (n + 1), rfl⟩)
    simpa using (tendsto_const_nhds (x := α₀)).sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
  let m_fun : α → ℝ := fun ω ↦ max (f₀ ω) (M ω)
  let hn_clamp : ℕ → α → ℝ := fun n ω ↦ min (m_fun ω) (max (f₀ ω) ((h n : α → ℝ) ω))
  let u_fun : α → ℝ := fun ω ↦ ⨆ n : ℕ, hn_clamp n ω
  have hm_eq_M : m_fun =ᵐ[ν] M := ((Lp.coeFn_le f₀ M).2 (hM hf₀)).mono fun _ hω ↦ max_eq_right hω
  have hbetween_ae : ∀ {v : α → ℝ}, (∀ᵐ ω ∂ν, f₀ ω ≤ v ω ∧ v ω ≤ M ω) →
      ∀ᵐ ω ∂ν, ‖v ω‖ ≤ max ‖f₀‖ ‖M‖ := fun hv ↦ by
    filter_upwards [hv, Lp.ae_norm_le_norm_top f₀, Lp.ae_norm_le_norm_top M] with ω ⟨hlo, hhi⟩
      hf₀ω hMω
    rw [Real.norm_eq_abs, abs_le] at hf₀ω hMω ⊢
    exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (hf₀ω.1.trans hlo),
      le_trans hhi (hMω.2.trans (le_max_right _ _))⟩
  have hae_lim_fun : ∀ᵐ ω ∂ν, Tendsto (fun n : ℕ ↦ (h n : α → ℝ) ω) atTop (𝓝 (u_fun ω)) := by
    have hclamp_ae (n : ℕ) : hn_clamp n =ᵐ[ν] (h n : α → ℝ) := by
      filter_upwards [(Lp.coeFn_le f₀ (h n)).2 (hf₀_le_h n),
        (Lp.coeFn_le (h n) M).2 (hh_le_M n), hm_eq_M] with ω h₁ h₂ hm
      simp only [hn_clamp, hm, max_eq_right h₁, min_eq_right h₂]
    filter_upwards [ae_all_iff.mpr hclamp_ae,
      ae_all_iff.mpr fun n ↦ (Lp.coeFn_le (h n) (h (n + 1))).2 (hh_mono (Nat.le_succ n))]
      with ω h₁ h₂
    exact (tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n ↦ by
      rw [h₁ n, h₁ (n + 1)]; exact h₂ n)
      ⟨m_fun ω, by rintro _ ⟨n, rfl⟩; exact min_le_left _ _⟩).congr fun n ↦ h₁ n
  have hu_mem : MemLp u_fun ⊤ ν := MemLp.of_bound
    (aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ Lp.aestronglyMeasurable (h n)) hae_lim_fun)
    (max ‖f₀‖ ‖M‖) (hbetween_ae <| hm_eq_M.mono fun ω hm ↦
      ⟨(le_min (le_max_left _ _) (le_max_left _ _)).trans (le_ciSup (f := fun n ↦ hn_clamp n ω)
        ⟨m_fun ω, by rintro _ ⟨n, rfl⟩; exact min_le_left _ _⟩ 0),
        hm ▸ ciSup_le (f := fun n ↦ hn_clamp n ω) fun _ ↦ min_le_left _ _⟩)
  let u : Lp ℝ ⊤ ν := hu_mem.toLp u_fun
  have hae_lim : ∀ᵐ ω ∂ν, Tendsto (fun n : ℕ ↦ (h n : α → ℝ) ω) atTop (𝓝 ((u : α → ℝ) ω)) := by
    filter_upwards [hae_lim_fun, hu_mem.coeFn_toLp] with ω hω huω; rwa [huω]
  have hh_bound (n : ℕ) : ∀ᵐ ω ∂ν, ‖(h n : α → ℝ) ω‖ ≤ max ‖f₀‖ ‖M‖ :=
    hbetween_ae <| ((Lp.coeFn_le f₀ (h n)).2 (hf₀_le_h n)).and
      ((Lp.coeFn_le (h n) M).2 (hh_le_M n))
  have hIu : I u = α₀ := tendsto_nhds_unique
    (tendsto_integral_of_dominated_convergence (fun _ : α ↦ max ‖f₀‖ ‖M‖)
      (fun n ↦ Lp.aestronglyMeasurable (h n)) (integrable_const _) hh_bound hae_lim) hI_tendsto
  refine ⟨u, ⟨fun g hgS ↦ ?_, fun v hv ↦ ?_⟩⟩
  · have hsup_lim : Tendsto (fun n ↦ I (g ⊔ h n)) atTop (𝓝 (I (g ⊔ u))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ : α ↦ max ‖g‖ (max ‖f₀‖ ‖M‖))
        (fun n ↦ Lp.aestronglyMeasurable (g ⊔ h n)) (integrable_const _) (fun n ↦ ?_) ?_
      · filter_upwards [Lp.coeFn_sup g (h n), Lp.ae_norm_le_norm_top g, hh_bound n]
          with ω hω hgω hhω
        rw [hω, Pi.sup_apply, Real.norm_eq_abs, abs_le]; rw [Real.norm_eq_abs, abs_le] at hgω hhω
        exact ⟨le_max_of_le_left ((neg_le_neg (le_max_left _ _)).trans hgω.1),
          max_le (hgω.2.trans (le_max_left _ _)) (hhω.2.trans (le_max_right _ _))⟩
      · have hsup_ae : ∀ᵐ ω ∂ν, ∀ n,
            ((g ⊔ h n : Lp ℝ ⊤ ν) : α → ℝ) ω = max (g ω) ((h n : α → ℝ) ω) :=
          ae_all_iff.mpr fun n ↦ (Lp.coeFn_sup g (h n)).mono fun _ hω ↦ hω
        filter_upwards [hae_lim, hsup_ae, Lp.coeFn_sup g u] with ω hω hsup_n hsup_u
        rw [hsup_u, Pi.sup_apply]
        exact (((continuous_const (y := (g : α → ℝ) ω)).max
          continuous_id).continuousAt.tendsto.comp hω).congr fun n ↦ (hsup_n n).symm
    have hsup_α₀ : Tendsto (fun n ↦ I (g ⊔ h n)) atTop (𝓝 α₀) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hI_tendsto tendsto_const_nhds
        (fun n ↦ hI_mono le_sup_right)
        (fun n ↦ le_csSup hID_bdd ⟨g ⊔ h n, hD_sup g (hS_sub_D hgS) (h n) (hh_D n), rfl⟩)
    let d : Lp ℝ ⊤ ν := g ⊔ u - u
    have hd_zero : ∫ ω, (d : α → ℝ) ω ∂ν = 0 := by
      rw [integral_congr_ae (Lp.coeFn_sub (g ⊔ u) u)]; simp_rw [Pi.sub_apply]
      rw [integral_sub ((Lp.memLp (g ⊔ u)).integrable le_top) ((Lp.memLp u).integrable le_top)]
      exact sub_eq_zero.mpr ((tendsto_nhds_unique hsup_lim hsup_α₀).trans hIu.symm)
    exact le_sup_left.trans (sub_eq_zero.mp (Lp.eq_zero_iff_ae_eq_zero.mpr
      ((integral_eq_zero_iff_of_nonneg_ae ((Lp.coeFn_nonneg d).2 (sub_nonneg.mpr le_sup_right))
        ((Lp.memLp d).integrable le_top)).mp hd_zero))).le
  · have hvD : ∀ g ∈ D, g ≤ v := fun _ ⟨t, ht, htS, hg⟩ ↦
      hg ▸ Finset.sup'_le ht id fun f hf ↦ hv (htS hf)
    refine (Lp.coeFn_le u v).1 ?_
    filter_upwards [hae_lim, ae_all_iff.mpr fun n ↦
      (Lp.coeFn_le (h n) v).2 (hvD (h n) (hh_D n))] with ω hω hle
    exact le_of_tendsto hω (Eventually.of_forall hle)

/-- **Dedekind completeness (greatest lower bounds) of $L^\infty(\nu)$**: on any finite measure
space, every nonempty subset `S ⊆ Lp ℝ ⊤ ν` that is bounded below admits a greatest lower bound in
`Lp ℝ ⊤ ν`. -/
theorem exists_isGLB_of_bddBelow {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {S : Set (Lp ℝ ⊤ ν)} (hS_ne : S.Nonempty) (hS_bdd : BddBelow S) :
    ∃ l : Lp ℝ ⊤ ν, IsGLB S l := by
  obtain ⟨m, hm⟩ := hS_bdd
  obtain ⟨u, hu⟩ := exists_isLUB_of_bddAbove (hS_ne.image _)
    ⟨-m, by rintro _ ⟨f, hf, rfl⟩; exact neg_le_neg (hm hf)⟩
  refine ⟨-u, ⟨fun f hf ↦ neg_le.mp (hu.1 ⟨f, hf, rfl⟩), fun l hl ↦ le_neg.mp (hu.2 ?_)⟩⟩
  rintro _ ⟨f, hf, rfl⟩; exact neg_le_neg (hl hf)

/-- Conditional completeness (`ConditionallyCompleteLattice`) on `Lp ℝ ⊤ ν` for a finite measure
`ν`, extending Mathlib's `Lp.instLattice`. -/
@[instance_reducible]
noncomputable def conditionallyCompleteLatticeTop {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsFiniteMeasure ν] : ConditionallyCompleteLattice (Lp ℝ ⊤ ν) :=
  { toLattice := Lp.instLattice
    sSup S := by
      classical
      exact if h : S.Nonempty ∧ BddAbove S then (exists_isLUB_of_bddAbove h.1 h.2).choose else 0
    sInf S := by
      classical
      exact if h : S.Nonempty ∧ BddBelow S then (exists_isGLB_of_bddBelow h.1 h.2).choose else 0
    isLUB_sSup_of_isLUB S a ha := by
      classical
      by_cases hne : S.Nonempty
      · have h : S.Nonempty ∧ BddAbove S := ⟨hne, ⟨a, ha.1⟩⟩
        rw [dite_eq_left h]
        exact (exists_isLUB_of_bddAbove h.1 h.2).choose_spec
      · rw [dite_eq_right (fun h ↦ hne h.1)]
        have h0 : a ≤ 0 := ha.2 fun x hx ↦ (hne ⟨x, hx⟩).elim
        have h1 : a ≤ a + a := ha.2 fun x hx ↦ (hne ⟨x, hx⟩).elim
        have ha0 : a = 0 := le_antisymm h0 (by simpa using add_le_add_right h1 (-a))
        exact ha0 ▸ ha
    isGLB_sInf_of_isGLB S a ha := by
      classical
      by_cases hne : S.Nonempty
      · have h : S.Nonempty ∧ BddBelow S := ⟨hne, ⟨a, ha.1⟩⟩
        rw [dite_eq_left h]
        exact (exists_isGLB_of_bddBelow h.1 h.2).choose_spec
      · rw [dite_eq_right (fun h ↦ hne h.1)]
        have h0 : 0 ≤ a := ha.2 fun x hx ↦ (hne ⟨x, hx⟩).elim
        have h1 : a + a ≤ a := ha.2 fun x hx ↦ (hne ⟨x, hx⟩).elim
        have ha0 : a = 0 := le_antisymm (by simpa using add_le_add_right h1 (-a)) h0
        exact ha0 ▸ ha
    exists_isLUB_of_nonempty_bddAbove _ hne hbdd := exists_isLUB_of_bddAbove hne hbdd
    exists_isGLB_of_nonempty_bddBelow _ hne hbdd := exists_isGLB_of_bddBelow hne hbdd }

/-- `conditionallyCompleteLatticeTop` extends Mathlib's `Lp.instLattice`. -/
@[simp] theorem conditionallyCompleteLatticeTop_toLattice {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsFiniteMeasure ν] :
    (conditionallyCompleteLatticeTop ν).toLattice = Lp.instLattice := rfl

/-! ### Injectivity of Real and Complex $L^\infty(\nu)$ -/

/-- **Norm-preserving Kantorovich--Hahn--Banach extension into real $L^\infty(\nu)$**: for any
finite measure `ν`, normed real space `E`, and `T : H →L[ℝ] Lp ℝ ⊤ ν` on `H ≤ E`, there exists
`Tbar : E →L[ℝ] Lp ℝ ⊤ ν` extending `T` with `‖Tbar‖ = ‖T‖`. -/
theorem exists_extension_norm_eq_top_real {α E : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsFiniteMeasure ν] [NormedAddCommGroup E] [NormedSpace ℝ E] (H : Submodule ℝ E)
    (T : H →L[ℝ] Lp ℝ ⊤ ν) :
    ∃ Tbar : E →L[ℝ] Lp ℝ ⊤ ν, (∀ h : H, Tbar h = T h) ∧ ‖Tbar‖ = ‖T‖ := by
  let one : Lp ℝ ⊤ ν := (memLp_top_const (1 : ℝ)).toLp _
  have hone_ae : one =ᵐ[ν] fun _ ↦ (1 : ℝ) := (memLp_top_const (1 : ℝ)).coeFn_toLp
  let p : E → Lp ℝ ⊤ ν := fun x ↦ (‖T‖ * ‖x‖) • one
  have hp_ae (x : E) : (p x : α → ℝ) =ᵐ[ν] fun _ ↦ ‖T‖ * ‖x‖ := by
    filter_upwards [Lp.coeFn_smul (‖T‖ * ‖x‖) one, hone_ae] with ω h₁ h₂; simp [p, h₁, h₂]
  have hp_hom (c : ℝ) (hc : 0 < c) (x : E) : p (c • x) = c • p x := by
    simp only [p, norm_smul, Real.norm_of_nonneg hc.le, smul_smul]; ring_nf
  have hp_add (x y : E) : p (x + y) ≤ p x + p y := by
    dsimp only [p]; rw [← add_smul]
    exact smul_le_smul_of_nonneg_right ((mul_le_mul_of_nonneg_left (norm_add_le x y)
      (norm_nonneg T)).trans_eq (mul_add _ _ _))
      ((Lp.coeFn_nonneg one).1 (hone_ae.mono fun _ hω ↦ hω ▸ zero_le_one))
  have hf_le (h : H) : T h ≤ p h := (Lp.coeFn_le (T h) (p h)).1 <| by
    filter_upwards [Lp.ae_norm_le_norm_top (T h), hp_ae (h : E)] with ω hω hpω
    rw [hpω]; exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hω).trans (T.le_opNorm h))
  obtain ⟨Tbarₗ, hTbar_ext, hTbar_le⟩ :=
    @LinearMap.exists_extension_of_le_sublinear_condComplete E (Lp ℝ ⊤ ν) _ _ _
      (conditionallyCompleteLatticeTop ν) Lp.instIsOrderedAddMonoid _
      (inferInstanceAs (IsOrderedModule ℝ (Lp ℝ ⊤ ν))) H T.toLinearMap p hp_hom hp_add hf_le
  let Tbar : E →L[ℝ] Lp ℝ ⊤ ν := Tbarₗ.mkContinuous ‖T‖ fun x ↦
    Lp.norm_le_of_ae_bound_top (mul_nonneg (norm_nonneg T) (norm_nonneg x)) <| by
      have hneg : -p x ≤ Tbarₗ x := neg_le.mp <| by simpa [p, norm_neg, map_neg] using hTbar_le (-x)
      filter_upwards [(Lp.coeFn_le _ _).2 (hTbar_le x), (Lp.coeFn_le _ _).2 hneg,
        Lp.coeFn_neg (p x), hp_ae x] with ω hhi hlo hnegω hpω
      rw [hnegω, Pi.neg_apply, hpω] at hlo; rw [hpω] at hhi
      exact (Real.norm_eq_abs _).symm ▸ abs_le.mpr ⟨hlo, hhi⟩
  refine ⟨Tbar, hTbar_ext, le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Tbar) fun h ↦ ?_)⟩
  calc ‖T h‖ = ‖Tbarₗ (h : E)‖ := by rw [hTbar_ext h]; rfl
    _ ≤ ‖Tbar‖ * ‖(h : E)‖ := Tbar.le_opNorm (h : E)
    _ = ‖Tbar‖ * ‖h‖ := rfl

/-- **Real $L^\infty(\nu)$ is normed-injective**: for any finite measure space `(α, ν)`,
`Lp ℝ ⊤ ν` satisfies `IsInjectiveNormed.{u} ℝ (Lp ℝ ⊤ ν)` in every universe `u`. -/
theorem isInjectiveNormed_top_real.{u, u_α} {α : Type u_α} [MeasurableSpace α] (ν : Measure α)
    [IsFiniteMeasure ν] : IsInjectiveNormed.{u, 0, u_α} ℝ (Lp ℝ ⊤ ν) := fun _ _ _ H T ↦
  let ⟨Tbar, hTbar, _⟩ := exists_extension_norm_eq_top_real ν H T; ⟨Tbar, hTbar⟩

/-- **$L^\infty(\nu)$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is normed-injective**:
for any `[RCLike 𝕜]` and any finite measure space `(α, ν)`, `Lp 𝕜 ⊤ ν` satisfies
`IsInjectiveNormed.{u} 𝕜 (Lp 𝕜 ⊤ ν)` in every universe `u`. -/
theorem isInjectiveNormed_top.{u, u_𝕜, u_α} {𝕜 : Type u_𝕜} [RCLike 𝕜] {α : Type u_α}
    [MeasurableSpace α] (ν : Measure α) [IsFiniteMeasure ν] :
    IsInjectiveNormed.{u, u_𝕜, max u_α u_𝕜} 𝕜 (Lp 𝕜 ⊤ ν) := fun E _ _ H T ↦ by
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := RestrictScalars.isScalarTower ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 (Lp 𝕜 ⊤ ν) := Lp.instIsScalarTower
  let reLp : Lp 𝕜 ⊤ ν →L[ℝ] Lp ℝ ⊤ ν := (RCLike.reCLM : 𝕜 →L[ℝ] ℝ).compLpL ⊤ ν
  let ofRealLp : Lp ℝ ⊤ ν →L[ℝ] Lp 𝕜 ⊤ ν := (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).compLpL ⊤ ν
  obtain ⟨Φ₀, hΦ₀⟩ := isInjectiveNormed_top_real.{u} ν E (H.restrictScalars ℝ)
    { toLinearMap := reLp.toLinearMap.comp (T.toLinearMap.restrictScalars ℝ)
      cont := reLp.continuous.comp T.continuous }
  let Φ : E →L[ℝ] Lp 𝕜 ⊤ ν := ofRealLp.comp Φ₀
  let Tbar_real : E →L[ℝ] Lp 𝕜 ⊤ ν := Φ -
    (((RCLike.I : 𝕜) • ContinuousLinearMap.id 𝕜 (Lp 𝕜 ⊤ ν)).restrictScalars ℝ).comp
      (Φ.comp (((RCLike.I : 𝕜) • ContinuousLinearMap.id 𝕜 E).restrictScalars ℝ))
  have hTbar_I (x : E) : Tbar_real ((RCLike.I : 𝕜) • x) = (RCLike.I : 𝕜) • Tbar_real x := by
    change Φ ((RCLike.I : 𝕜) • x) - (RCLike.I : 𝕜) • Φ ((RCLike.I : 𝕜) • ((RCLike.I : 𝕜) • x)) =
      (RCLike.I : 𝕜) • (Φ x - (RCLike.I : 𝕜) • Φ ((RCLike.I : 𝕜) • x))
    rcases RCLike.I_mul_I (K := 𝕜) with hI | hI
    · simp [hI]
    · have hII : (RCLike.I : 𝕜) • ((RCLike.I : 𝕜) • x) = -x := by rw [smul_smul, hI, neg_one_smul]
      have hII' : (RCLike.I : 𝕜) • ((RCLike.I : 𝕜) • Φ ((RCLike.I : 𝕜) • x)) =
          -Φ ((RCLike.I : 𝕜) • x) := by rw [smul_smul, hI, neg_one_smul]
      rw [hII, map_neg, smul_neg, sub_neg_eq_add, smul_sub, hII', sub_neg_eq_add, add_comm]
  let Tbar : E →L[𝕜] Lp 𝕜 ⊤ ν :=
    { toFun := Tbar_real, map_add' := Tbar_real.map_add, cont := Tbar_real.continuous
      map_smul' c x := by
        simp only [RingHom.id_apply]
        calc Tbar_real (c • x)
            = Tbar_real (((RCLike.re c : 𝕜) + (RCLike.im c : 𝕜) * RCLike.I) • x) := by
                rw [RCLike.re_add_im]
          _ = (RCLike.re c : 𝕜) • Tbar_real x + ((RCLike.im c : 𝕜) * RCLike.I) • Tbar_real x := by
                rw [add_smul, map_add]; congr 1
                · rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜), Tbar_real.map_smul,
                    RCLike.real_smul_eq_coe_smul (K := 𝕜)]
                · rw [← smul_eq_mul, smul_assoc, ← RCLike.real_smul_eq_coe_smul (K := 𝕜),
                    Tbar_real.map_smul, hTbar_I, RCLike.real_smul_eq_coe_smul (K := 𝕜),
                    ← smul_assoc, smul_eq_mul]
          _ = c • Tbar_real x := by rw [← add_smul, RCLike.re_add_im] }
  refine ⟨Tbar, fun h ↦ Lp.ext ?_⟩
  have h1_ae : (Φ h : α → 𝕜) =ᵐ[ν] fun ω ↦ (RCLike.re ((T h : α → 𝕜) ω) : 𝕜) := by
    rw [show Φ h = ofRealLp (reLp (T h)) from congrArg ofRealLp (hΦ₀ ⟨h.val, h.property⟩)]
    filter_upwards [(RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).coeFn_compLpL (reLp (T h)),
      (RCLike.reCLM : 𝕜 →L[ℝ] ℝ).coeFn_compLpL (T h)] with ω h₁ h₂; rw [h₁, h₂]; rfl
  have h2_ae : (Φ ((RCLike.I : 𝕜) • (h : E)) : α → 𝕜) =ᵐ[ν]
      fun ω ↦ -((RCLike.im ((T h : α → 𝕜) ω) : ℝ) : 𝕜) := by
    have h2 : Φ₀ ((RCLike.I : 𝕜) • h) = reLp (T ((RCLike.I : 𝕜) • h)) :=
      hΦ₀ ⟨((RCLike.I : 𝕜) • h : H).val, ((RCLike.I : 𝕜) • h : H).property⟩
    rw [show Φ ((RCLike.I : 𝕜) • (h : E)) = ofRealLp (reLp ((RCLike.I : 𝕜) • T h)) from by
      change ofRealLp (Φ₀ ((RCLike.I : 𝕜) • h)) = _; rw [h2, map_smul]]
    filter_upwards [(RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).coeFn_compLpL (reLp ((RCLike.I : 𝕜) • T h)),
      (RCLike.reCLM : 𝕜 →L[ℝ] ℝ).coeFn_compLpL ((RCLike.I : 𝕜) • T h),
      Lp.coeFn_smul (RCLike.I : 𝕜) (T h)] with ω h₁ h₂ h₃
    rw [h₁, h₂, h₃]; simp [RCLike.ofRealCLM_apply, RCLike.reCLM_apply]
  have hTbar_ae : (Tbar h : α → 𝕜) =ᵐ[ν] fun ω ↦
      (Φ (h : E) : α → 𝕜) ω - (RCLike.I : 𝕜) * (Φ ((RCLike.I : 𝕜) • (h : E)) : α → 𝕜) ω := by
    change ((Φ (h : E) - (RCLike.I : 𝕜) • Φ ((RCLike.I : 𝕜) • (h : E)) : Lp 𝕜 ⊤ ν) : α → 𝕜) =ᵐ[ν] _
    filter_upwards [Lp.coeFn_sub (Φ (h : E)) ((RCLike.I : 𝕜) • Φ ((RCLike.I : 𝕜) • (h : E))),
      Lp.coeFn_smul (RCLike.I : 𝕜) (Φ ((RCLike.I : 𝕜) • (h : E)))] with ω h₁ h₂
    rw [h₁, Pi.sub_apply, h₂, Pi.smul_apply, smul_eq_mul]
  filter_upwards [hTbar_ae, h1_ae, h2_ae] with ω hω h1ω h2ω; rw [hω, h1ω, h2ω]
  rcases RCLike.I_mul_I (K := 𝕜) with hI | _
  · simpa [hI] using (RCLike.re_add_im ((T h : α → 𝕜) ω))
  · rw [mul_neg, sub_neg_eq_add, mul_comm (RCLike.I : 𝕜), RCLike.re_add_im]

/-- **$L^\infty(\nu)$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is
locally-convex-injective**: for any `[RCLike 𝕜]` and any finite measure space `(α, ν)`, `Lp 𝕜 ⊤ ν`
satisfies `IsInjectiveLCS.{u} 𝕜 (Lp 𝕜 ⊤ ν)` in every universe `u`. -/
theorem isInjectiveLCS_top.{u, u_𝕜, u_α} {𝕜 : Type u_𝕜} [RCLike 𝕜] {α : Type u_α}
    [MeasurableSpace α] (ν : Measure α) [IsFiniteMeasure ν] :
    IsInjectiveLCS.{u, u_𝕜, max u_α u_𝕜} 𝕜 (Lp 𝕜 ⊤ ν) :=
  (isInjectiveNormed_top.{max u_𝕜 (max u_α u_𝕜), u_𝕜, u_α} ν).isInjectiveLCS

end MeasureTheory.Lp

end Kantorovich

/-! ### Concrete Nontrivial Positive and Negative Witnesses -/

section Witnesses

namespace lp

open LocallyConvex

private lemma nontrivial_lp_infty_nat {𝕜 : Type*} [RCLike 𝕜] :
    Nontrivial (lp (fun _ : ℕ ↦ 𝕜) ∞) := by
  refine ⟨⟨lp.single ∞ 0 1, 0, fun h ↦ ?_⟩⟩
  have h0 : lp.single (E := fun _ : ℕ ↦ 𝕜) ∞ 0 (1 : 𝕜) 0 = (0 : lp (fun _ : ℕ ↦ 𝕜) ∞) 0 :=
    DFunLike.congr_fun h 0
  simp at h0

/-- Positive `[Nontrivial]` witness: $\ell^\infty(\mathbb{N}, \mathbb{R})$ is nontrivial and both
normed-injective and locally-convex-injective in every universe `u`. -/
theorem nontrivial_isInjective_infty_nat.{u} :
    Nontrivial (lp (fun _ : ℕ ↦ ℝ) ∞) ∧
      IsInjectiveNormed.{u} ℝ (lp (fun _ : ℕ ↦ ℝ) ∞) ∧
      IsInjectiveLCS.{u} ℝ (lp (fun _ : ℕ ↦ ℝ) ∞) :=
  ⟨nontrivial_lp_infty_nat, lp.isInjectiveNormed_top ℕ, lp.isInjectiveLCS_top ℕ⟩

/-- Positive `[Nontrivial]` witness: $\ell^\infty(\mathbb{N}, \mathbb{C})$ is nontrivial and both
normed-injective and locally-convex-injective in every universe `u`. -/
theorem nontrivial_isInjective_infty_nat_complex.{u} :
    Nontrivial (lp (fun _ : ℕ ↦ ℂ) ∞) ∧
      IsInjectiveNormed.{u} ℂ (lp (fun _ : ℕ ↦ ℂ) ∞) ∧
      IsInjectiveLCS.{u} ℂ (lp (fun _ : ℕ ↦ ℂ) ∞) :=
  ⟨nontrivial_lp_infty_nat, lp.isInjectiveNormed_top ℕ, lp.isInjectiveLCS_top ℕ⟩

/-- The Banach space $c_0(\mathbb{N}, \mathbb{R})$ realized as the closed submodule of bounded real
sequences tending to `0` at infinity inside `lp (fun _ : ℕ ↦ ℝ) ∞`. -/
def nullSeqSubmodule : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞) where
  carrier := { f | Tendsto (f : ℕ → ℝ) atTop (𝓝 0) }
  zero_mem' := tendsto_const_nhds
  add_mem' {f g} hf hg := by
    change Tendsto (fun n : ℕ ↦ (f + g : lp (fun _ : ℕ ↦ ℝ) ∞) n) atTop (𝓝 0)
    simpa only [FunLike.coe_add, Pi.add_apply, add_zero] using hf.add hg
  smul_mem' c f hf := by
    change Tendsto (fun n : ℕ ↦ (c • f : lp (fun _ : ℕ ↦ ℝ) ∞) n) atTop (𝓝 0)
    simpa only [FunLike.coe_smul, Pi.smul_apply, smul_zero] using hf.const_smul c

/-- Definitional unfolding of `lp.nullSeqSubmodule`. -/
theorem nullSeqSubmodule_def :
    (nullSeqSubmodule : Set (lp (fun _ : ℕ ↦ ℝ) ∞)) =
      { (f : lp (fun _ : ℕ ↦ ℝ) ∞) | Tendsto (f : ℕ → ℝ) atTop (𝓝 0) } := rfl

/-- Membership characterization for `lp.nullSeqSubmodule`. -/
@[simp, grind =]
theorem mem_nullSeqSubmodule (f : lp (fun _ : ℕ ↦ ℝ) ∞) :
    f ∈ nullSeqSubmodule ↔ Tendsto (f : ℕ → ℝ) atTop (𝓝 0) := Iff.rfl

private lemma finite_support_mem_nullSeqSubmodule {f : lp (fun _ : ℕ ↦ ℝ) ∞}
    (hf : { k : ℕ | f k ≠ 0 }.Finite) : f ∈ nullSeqSubmodule := by
  rw [mem_nullSeqSubmodule, Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ k ≥ K, f k = 0 := by
    by_cases hne : hf.toFinset.Nonempty
    · exact ⟨hf.toFinset.max' hne + 1, fun k hk ↦ by_contra fun hfk ↦
        absurd (Finset.le_max' hf.toFinset k (hf.mem_toFinset.mpr hfk)) (by omega)⟩
    · exact ⟨0, fun k _ ↦ by_contra fun hfk ↦ hne ⟨k, hf.mem_toFinset.mpr hfk⟩⟩
  exact ⟨K, fun k hk ↦ by simpa [hK k hk] using hε⟩

private noncomputable def lpIndicator (A : Set ℕ) : lp (fun _ : ℕ ↦ ℝ) ∞ := by
  classical
  exact ⟨A.indicator (fun _ ↦ (1 : ℝ)), memℓp_infty ⟨1, by
    rintro _ ⟨k, rfl⟩; by_cases hk : k ∈ A <;> simp [hk]⟩⟩

private lemma lpIndicator_apply_mem {A : Set ℕ} {k : ℕ} (hk : k ∈ A) : lpIndicator A k = 1 :=
  Set.indicator_of_mem hk (fun _ ↦ (1 : ℝ))

private lemma lpIndicator_apply_notMem {A : Set ℕ} {k : ℕ} (hk : k ∉ A) : lpIndicator A k = 0 :=
  Set.indicator_of_notMem hk (fun _ ↦ (1 : ℝ))

private lemma exists_almostDisjoint_nat_family :
    ∃ N : ℝ → Set ℕ, (∀ r : ℝ, (N r).Infinite) ∧ ∀ r s : ℝ, r ≠ s → (N r ∩ N s).Finite := by
  have hq_ex (r : ℝ) (k : ℕ) : ∃ q : ℚ, |(q : ℝ) - r| < 1 / ((k : ℝ) + 1) := by
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show r - 1 / ((k : ℝ) + 1) < r + 1 / ((k : ℝ) + 1) by
      linarith)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  let qseq : ℝ → ℕ → ℚ := fun r k ↦ Classical.choose (hq_ex r k)
  refine ⟨fun r ↦ Set.range fun k : ℕ ↦ Encodable.encode (k, qseq r k), fun r ↦
    Set.infinite_range_of_injective fun _ _ h ↦ (Prod.mk.inj (Encodable.encode_injective h)).1,
    fun r s hrs ↦ ?_⟩
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / |r - s|)
  refine ((Finset.range K).image fun k ↦ Encodable.encode (k, qseq r k)).finite_toSet.subset ?_
  rintro m ⟨⟨k₁, rfl⟩, ⟨k₂, hk₂⟩⟩
  have hpair := Prod.mk.inj (Encodable.encode_injective hk₂.symm)
  have hdist : |r - s| < 2 / ((k₁ : ℝ) + 1) := by
    have h1 : |(qseq s k₁ : ℝ) - r| < 1 / ((k₁ : ℝ) + 1) :=
      (hpair.1 ▸ hpair.2 : qseq r k₁ = qseq s k₁) ▸ Classical.choose_spec (hq_ex r k₁)
    calc |r - s| = |((qseq s k₁ : ℝ) - s) - ((qseq s k₁ : ℝ) - r)| := by ring_nf
      _ ≤ |(qseq s k₁ : ℝ) - s| + |(qseq s k₁ : ℝ) - r| := abs_sub _ _
      _ < 1 / ((k₁ : ℝ) + 1) + 1 / ((k₁ : ℝ) + 1) :=
          add_lt_add (Classical.choose_spec (hq_ex s k₁)) h1
      _ = 2 / ((k₁ : ℝ) + 1) := by ring
  have hk_lt : (k₁ : ℝ) + 1 < 2 / |r - s| := (lt_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hrs))).mpr
    (by rw [mul_comm, ← lt_div_iff₀ (by positivity : (0 : ℝ) < (k₁ : ℝ) + 1)]; exact hdist)
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr
    ⟨k₁, Finset.mem_range.mpr (by exact_mod_cast (show (k₁ : ℝ) < K by linarith)), rfl⟩)

private lemma countable_support_of_vanishes_finSupport
    (ψ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞))
    (hψ_fin : ∀ f : lp (fun _ : ℕ ↦ ℝ) ∞, { k : ℕ | f k ≠ 0 }.Finite → ψ f = 0)
    {N : ℝ → Set ℕ} (hN_inter : ∀ r s : ℝ, r ≠ s → (N r ∩ N s).Finite) :
    { r : ℝ | ψ (lpIndicator (N r)) ≠ 0 }.Countable := by
  classical
  have hSm_fin (m : ℕ) : { r : ℝ | 1 / ((m : ℝ) + 1) ≤ |ψ (lpIndicator (N r))| }.Finite := by
    by_contra hinf
    obtain ⟨t, ht_sub, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf
      (Nat.floor (‖ψ‖ * ((m : ℝ) + 1)) + 1)
    let pairs : Finset (ℝ × ℝ) := (t ×ˢ t).filter fun p ↦ p.1 ≠ p.2
    let F : Set ℕ := ⋃ p ∈ pairs, N p.1 ∩ N p.2
    let M : ℝ → Set ℕ := fun r ↦ N r \ F
    have hM_eq : ∀ r ∈ t, ψ (lpIndicator (M r)) = ψ (lpIndicator (N r)) := fun r _ ↦ by
      rw [← sub_eq_zero, ← map_sub]
      refine hψ_fin _ ((pairs.finite_toSet.biUnion fun p hp ↦
        hN_inter p.1 p.2 (Finset.mem_filter.mp hp).2).subset fun k hk ↦ by_contra fun hkF ↦ ?_)
      have hne : (lpIndicator (M r) - lpIndicator (N r)) k ≠ 0 := hk
      by_cases hkr : k ∈ N r
      · simp [lpIndicator_apply_mem hkr, lpIndicator_apply_mem (A := M r) ⟨hkr, hkF⟩] at hne
      · simp [lpIndicator_apply_notMem hkr,
          lpIndicator_apply_notMem (A := M r) fun h ↦ hkr h.1] at hne
    have hM_disj : ∀ r ∈ t, ∀ s ∈ t, r ≠ s → Disjoint (M r) (M s) := fun r hr s hs hrs ↦
      Set.disjoint_left.mpr fun k hkr hks ↦ hkr.2 (Set.mem_iUnion₂.mpr
        ⟨(r, s), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr, hs⟩, hrs⟩, ⟨hkr.1, hks.1⟩⟩)
    let ε : ℝ → ℝ := fun r ↦ if 0 ≤ ψ (lpIndicator (N r)) then 1 else -1
    let w : lp (fun _ : ℕ ↦ ℝ) ∞ := ∑ r ∈ t, ε r • lpIndicator (M r)
    have hw_norm : ‖w‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one fun k ↦ by
      rw [show w k = ∑ r ∈ t, ε r * lpIndicator (M r) k by
        change (∑ r ∈ t, ε r • lpIndicator (M r) : lp (fun _ : ℕ ↦ ℝ) ∞) k = _
        rw [FunLike.coe_sum, Finset.sum_apply]; simp]
      by_cases hk : ∃ r₀ ∈ t, k ∈ M r₀
      · obtain ⟨r₀, hr₀, hkr₀⟩ := hk
        rw [Finset.sum_eq_single r₀ (fun r hr hne ↦ by simp [lpIndicator_apply_notMem fun h ↦
          (Set.disjoint_left.mp (hM_disj r hr r₀ hr₀ hne)) h hkr₀]) (fun h ↦ absurd hr₀ h)]
        simp only [lpIndicator_apply_mem hkr₀, mul_one]; dsimp [ε]; split_ifs <;> norm_num
      · push Not at hk
        rw [Finset.sum_eq_zero fun r hr ↦ by simp [lpIndicator_apply_notMem (hk r hr)]]; norm_num
    have hsum_ge : (t.card : ℝ) * (1 / ((m : ℝ) + 1)) ≤ ψ w := by
      rw [show ψ w = ∑ r ∈ t, ε r * ψ (lpIndicator (M r)) by
        simp [w, map_sum, map_smul, smul_eq_mul], ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun r hr ↦ ?_; rw [hM_eq r hr]; dsimp [ε]; split_ifs with hpos
      · simpa [abs_of_nonneg hpos] using (ht_sub hr : 1 / ((m : ℝ) + 1) ≤ |ψ (lpIndicator (N r))|)
      · simpa [abs_of_neg (not_le.mp hpos)] using
          (ht_sub hr : 1 / ((m : ℝ) + 1) ≤ |ψ (lpIndicator (N r))|)
    have hψw_le : ψ w ≤ ‖ψ‖ := (Real.le_norm_self _).trans
      ((ψ.le_opNorm w).trans (mul_le_of_le_one_right (norm_nonneg ψ) hw_norm))
    have hnat : t.card ≤ Nat.floor (‖ψ‖ * ((m : ℝ) + 1)) := Nat.le_floor <| by
      calc (t.card : ℝ) = (t.card : ℝ) * (1 / ((m : ℝ) + 1)) * ((m : ℝ) + 1) := by field_simp
        _ ≤ ‖ψ‖ * ((m : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (hsum_ge.trans hψw_le) (by positivity)
    omega
  rw [show { r : ℝ | ψ (lpIndicator (N r)) ≠ 0 } =
      ⋃ m : ℕ, { r : ℝ | 1 / ((m : ℝ) + 1) ≤ |ψ (lpIndicator (N r))| } from by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, ne_eq, ← abs_pos]
    exact ⟨fun hr ↦ let ⟨m, hm⟩ := exists_nat_one_div_lt hr; ⟨m, hm.le⟩,
      fun ⟨m, hm⟩ ↦ lt_of_lt_of_le (by positivity) hm⟩]
  exact Set.countable_iUnion fun m ↦ (hSm_fin m).countable

/-- **Whitley's negative witness**: the nontrivial separable Banach space
$c_0(\mathbb{N}, \mathbb{R})$ (`lp.nullSeqSubmodule`) is NOT normed-injective (nor
locally-convex-injective) because it is not complemented in
$\ell^\infty(\mathbb{N}, \mathbb{R})$. -/
theorem not_isInjectiveNormed_nullSeqSubmodule :
    Nontrivial nullSeqSubmodule ∧ ¬ IsInjectiveNormed.{0, 0, 0} ℝ nullSeqSubmodule := by
  refine ⟨⟨⟨lp.single ∞ 0 1, finite_support_mem_nullSeqSubmodule
    ((Set.finite_singleton 0).subset fun k hk ↦ by
      by_contra h; exact hk (lp.single_apply_ne ∞ 0 1 h))⟩, 0, fun h ↦ ?_⟩, fun hinj ↦ ?_⟩
  · have h0 := congr_fun (congr_arg (fun z : nullSeqSubmodule ↦ (z.val : ℕ → ℝ)) h) 0
    simp at h0
  obtain ⟨P, hP⟩ :=
    hinj (lp (fun _ : ℕ ↦ ℝ) ∞) nullSeqSubmodule (ContinuousLinearMap.id ℝ nullSeqSubmodule)
  let Q : lp (fun _ : ℕ ↦ ℝ) ∞ →L[ℝ] lp (fun _ : ℕ ↦ ℝ) ∞ := nullSeqSubmodule.subtypeL.comp P
  obtain ⟨N, hN_inf, hN_inter⟩ := exists_almostDisjoint_nat_family
  let φ : ℕ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞) := fun n ↦
    (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) ∞ n).comp Q - lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) ∞ n
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r ∉ ⋃ n : ℕ, { r : ℝ | φ n (lpIndicator (N r)) ≠ 0 } := by
    by_contra hnone; push Not at hnone
    exact Cardinal.not_countable_real ((Set.eq_univ_iff_forall.mpr hnone) ▸
      Set.countable_iUnion fun n ↦ countable_support_of_vanishes_finSupport (φ n) (fun f hf ↦ by
        simp [φ, show Q f = f from congrArg Subtype.val
          (hP ⟨f, finite_support_mem_nullSeqSubmodule hf⟩)]) hN_inter)
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, ne_eq, not_exists, not_not] at hr
  have hmem_c0 : lpIndicator (N r) ∈ nullSeqSubmodule :=
    (lp.ext (funext fun n ↦ sub_eq_zero.mp (hr n)) :
      Q (lpIndicator (N r)) = lpIndicator (N r)) ▸ (P (lpIndicator (N r))).property
  rw [mem_nullSeqSubmodule, Metric.tendsto_atTop] at hmem_c0
  obtain ⟨K, hK⟩ := hmem_c0 (1 / 2) (by norm_num)
  obtain ⟨m, hm_mem, hm_ge⟩ := (hN_inf r).exists_gt K
  have hm_lt := hK m hm_ge.le
  simp only [lpIndicator_apply_mem hm_mem, Real.dist_eq, sub_zero, abs_one] at hm_lt; linarith

/-- Whitley's negative witness for locally convex injectivity: $c_0(\mathbb{N}, \mathbb{R})$
(`lp.nullSeqSubmodule`) is not locally-convex-injective. -/
theorem not_isInjectiveLCS_nullSeqSubmodule :
    ¬ IsInjectiveLCS.{0, 0, 0} ℝ nullSeqSubmodule := fun hlcs ↦
  not_isInjectiveNormed_nullSeqSubmodule.2 hlcs.isInjectiveNormed

end lp

namespace MeasureTheory.Lp

open LocallyConvex

private lemma nontrivial_isInjective_Icc.{u, u_𝕜} {𝕜 : Type u_𝕜} [RCLike 𝕜] :
    Nontrivial (Lp 𝕜 ⊤ (Measure.restrict volume (Set.Icc (0 : ℝ) 1))) ∧
      IsInjectiveNormed.{u} 𝕜 (Lp 𝕜 ⊤ (Measure.restrict volume (Set.Icc (0 : ℝ) 1))) ∧
      IsInjectiveLCS.{u} 𝕜 (Lp 𝕜 ⊤ (Measure.restrict volume (Set.Icc (0 : ℝ) 1))) := by
  let ν : Measure ℝ := Measure.restrict volume (Set.Icc (0 : ℝ) 1)
  have _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp)
  have hne : ν ≠ 0 := fun h0 ↦ by
    have h1 : ν Set.univ = 0 := by simp [h0]
    simp [ν, Real.volume_Icc] at h1
  refine ⟨⟨⟨(memLp_top_const (1 : 𝕜)).toLp (fun _ ↦ (1 : 𝕜)), 0, fun h ↦ hne ?_⟩⟩,
    isInjectiveNormed_top ν, isInjectiveLCS_top ν⟩
  have hzero : ∀ᵐ x ∂ν, (1 : 𝕜) = 0 := by
    filter_upwards [(memLp_top_const (1 : 𝕜)).coeFn_toLp (μ := ν),
      (h ▸ Lp.coeFn_zero 𝕜 ⊤ ν : ((memLp_top_const (1 : 𝕜)).toLp (fun _ ↦ (1 : 𝕜)) : ℝ → 𝕜) =ᵐ[ν]
        0)] with x hx hz
    rw [← hx, hz, Pi.zero_apply]
  rw [ae_iff] at hzero; exact Measure.measure_univ_eq_zero.mp (by simpa using hzero)

/-- Positive `[Nontrivial]` witness: $L^\infty([0, 1]; \mathbb{R})$ is nontrivial and both
normed-injective and locally-convex-injective in every universe `u`. -/
theorem nontrivial_isInjective_Icc_real.{u} :
    Nontrivial (Lp ℝ ⊤ (Measure.restrict volume (Set.Icc (0 : ℝ) 1))) ∧
      IsInjectiveNormed.{u} ℝ (Lp ℝ ⊤ (Measure.restrict volume (Set.Icc (0 : ℝ) 1))) ∧
      IsInjectiveLCS.{u} ℝ (Lp ℝ ⊤ (Measure.restrict volume (Set.Icc (0 : ℝ) 1))) :=
  nontrivial_isInjective_Icc

/-- Positive `[Nontrivial]` witness: $L^\infty([0, 1]; \mathbb{C})$ is nontrivial and both
normed-injective and locally-convex-injective in every universe `u`. -/
theorem nontrivial_isInjective_Icc_complex.{u} :
    Nontrivial (Lp ℂ ⊤ (Measure.restrict volume (Set.Icc (0 : ℝ) 1))) ∧
      IsInjectiveNormed.{u} ℂ (Lp ℂ ⊤ (Measure.restrict volume (Set.Icc (0 : ℝ) 1))) ∧
      IsInjectiveLCS.{u} ℂ (Lp ℂ ⊤ (Measure.restrict volume (Set.Icc (0 : ℝ) 1))) :=
  nontrivial_isInjective_Icc

end MeasureTheory.Lp

end Witnesses
