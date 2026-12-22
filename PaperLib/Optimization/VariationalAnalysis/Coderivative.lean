/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import PaperLib.Optimization.VariationalAnalysis.ClarkeInverse
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
/-!
# Coderivatives, Mapping Calmness, Metric Regularity, and Finite-Dimensional Calculus

Dual-space and Hilbert-space coderivatives of set-valued maps, pointwise mapping calmness, strong
metric subregularity and regularity, finite-dimensional limiting subdifferential sum and chain
rules, coderivative scalarization, and Bouligand Jacobian coderivative inclusions.

## Main declarations
- `VariationalAnalysis.regularCoderivative`, `VariationalAnalysis.limitingCoderivative`,
  `VariationalAnalysis.innerRegularCoderivative`, `VariationalAnalysis.innerLimitingCoderivative`,
  `VariationalAnalysis.norm_le_of_mem_innerLimitingCoderivative`.
- `VariationalAnalysis.IsMapCalmAtWith`, `VariationalAnalysis.IsMapCalmAt`,
  `VariationalAnalysis.exactCalmnessBound`, `VariationalAnalysis.exactCalmnessBound_eq_zero_iff`,
  `VariationalAnalysis.hasFDerivAt_zero_of_exactCalmnessBound_eq_zero`,
  `VariationalAnalysis.IsStronglyMetricallySubregularAt`,
  `VariationalAnalysis.IsStronglyMetricallyRegularAround`.
- `VariationalAnalysis.innerLimitingSubdiff_add_subset_of_isLocallyLipschitzAt`,
  `VariationalAnalysis.innerLimitingSubdiff_comp_subset_of_hasStrictFDerivAt`,
  `VariationalAnalysis.innerLimitingSubdiff_comp_eq_of_diffeo`,
  `VariationalAnalysis.innerLimitingCoderivative_singleton_eq_innerLimitingSubdiff_inner`,
  `VariationalAnalysis.adjoint_mem_innerLimitingCoderivative_of_mem_bouligandJacobian`.

## References

* Xianfu Wang, Heinz H. Bauschke, *The Bregman Proximal Average*, arXiv:2108.11440 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace
namespace VariationalAnalysis

/-! ### Private Helpers -/
private lemma inv_nat_pos (k : ℕ) : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
private lemma tendsto_inv_nat : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat
private lemma innerSL_injective {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    Function.Injective (innerSL ℝ : H → H →L[ℝ] ℝ) := fun _ _ hxy ↦
  ext_inner_right ℝ fun v ↦ DFunLike.congr_fun hxy v
private lemma toDual_eq_innerSL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (g : H) : InnerProductSpace.toDual ℝ H g = innerSL ℝ g := by ext v; rfl
private lemma innerSL_toDual_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (ξ : H →L[ℝ] ℝ) : innerSL ℝ ((InnerProductSpace.toDual ℝ H).symm ξ) = ξ := by
  rw [← toDual_eq_innerSL, LinearIsometryEquiv.apply_symm_apply]
private lemma innerSL_comp_eq_innerSL_adjoint {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] (L : H₁ →L[ℝ] H₂) (v : H₂) :
    (innerSL ℝ v).comp L = innerSL ℝ (ContinuousLinearMap.adjoint L v) :=
  ContinuousLinearMap.ext fun u ↦ (ContinuousLinearMap.adjoint_inner_left L u v).symm
private lemma tendsto_of_dist_lt_one_div {α : Type*} [PseudoMetricSpace α] {a b : ℕ → α} {c : α}
    (hab : ∀ k, dist (a k) (b k) < (1 : ℝ) / ((k : ℝ) + 1)) (hbc : Tendsto b atTop (𝓝 c)) :
    Tendsto a atTop (𝓝 c) :=
  tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg)
    (fun k ↦ (dist_triangle (a k) (b k) c).trans (add_le_add (hab k).le le_rfl))
    (by simpa using tendsto_inv_nat.add (tendsto_iff_dist_tendsto_zero.1 hbc))
private lemma continuous_coderivDualMap {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (yStar : Y →L[ℝ] ℝ) :
    Continuous (fun xStar : X →L[ℝ] ℝ ↦ xStar.comp (.fst ℝ X Y) - yStar.comp (.snd ℝ X Y)) :=
  (((ContinuousLinearMap.compL ℝ (X × Y) X ℝ).flip (.fst ℝ X Y)).continuous).sub continuous_const
private lemma opNorm_le_of_apply_le {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {ξ : X →L[ℝ] ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ v : X, ξ v ≤ C * ‖v‖) : ‖ξ‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by have h' := h (-v); rw [ξ.map_neg, norm_neg] at h'; linarith, h v⟩
private lemma clm_eq_of_opNorm_sub_nonpos {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {ξ ζ : X →L[ℝ] ℝ} (h : ‖ξ - ζ‖ ≤ 0) : ξ = ζ :=
  ContinuousLinearMap.ext fun v ↦ sub_eq_zero.1 <| by
    have h1 := ((ξ - ζ).le_opNorm v).trans (mul_nonpos_of_nonpos_of_nonneg h (norm_nonneg v))
    rwa [Real.norm_eq_abs, abs_nonpos_iff] at h1
private lemma clm_prod_decomp {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (η : (X × Y) →L[ℝ] ℝ) :
    η = (η.comp (.inl ℝ X Y)).comp (.fst ℝ X Y) - (-(η.comp (.inr ℝ X Y))).comp (.snd ℝ X Y) :=
  ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ by
    have hxy : (x, y) = (x, (0 : Y)) + ((0 : X), y) := by ext <;> simp
    change η (x, y) = η (x, 0) - (-η (0, y)); rw [hxy, map_add, sub_neg_eq_add]
private lemma tendsto_coderiv_comps {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {xStar : X →L[ℝ] ℝ} {yStar : Y →L[ℝ] ℝ}
    {η : ℕ → (X × Y) →L[ℝ] ℝ}
    (hη : Tendsto η atTop (𝓝 (xStar.comp (.fst ℝ X Y) - yStar.comp (.snd ℝ X Y)))) :
    Tendsto (fun n ↦ (η n).comp (.inl ℝ X Y)) atTop (𝓝 xStar) ∧
      Tendsto (fun n ↦ -((η n).comp (.inr ℝ X Y))) atTop (𝓝 yStar) := by
  have hc₁ := ((ContinuousLinearMap.compL ℝ X (X × Y) ℝ).flip (.inl ℝ X Y)).continuous
  have hc₂ := ((ContinuousLinearMap.compL ℝ Y (X × Y) ℝ).flip (.inr ℝ X Y)).continuous.neg
  have h₁ : (xStar.comp (.fst ℝ X Y) - yStar.comp (.snd ℝ X Y)).comp (.inl ℝ X Y) = xStar := by
    ext v; simp
  have h₂ : -((xStar.comp (.fst ℝ X Y) - yStar.comp (.snd ℝ X Y)).comp (.inr ℝ X Y)) = yStar := by
    ext w; simp
  exact ⟨h₁ ▸ ((hc₁.tendsto _).comp hη), h₂ ▸ ((hc₂.tendsto _).comp hη)⟩
private lemma frechetNormalCone_eq_of_inter_nhds {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {S₁ S₂ U : Set E} {x : E} (hU : U ∈ 𝓝 x) (hEq : S₁ ∩ U = S₂ ∩ U) :
    frechetNormalCone S₁ x = frechetNormalCone S₂ x := by
  have hx_iff : x ∈ S₁ ↔ x ∈ S₂ := by
    simpa [mem_inter_iff, mem_of_mem_nhds hU] using congrArg (x ∈ ·) hEq
  have hnhds : 𝓝[S₁] x = 𝓝[S₂] x := by
    rw [← nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hU), hEq,
      nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hU)]
  ext ξ; simp only [mem_frechetNormalCone_iff, hx_iff, hnhds]
private lemma limitingNormalCone_eq_of_inter_nhds {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {S₁ S₂ U : Set E} {x : E} (hU : U ∈ 𝓝 x) (hEq : S₁ ∩ U = S₂ ∩ U) :
    limitingNormalCone S₁ x = limitingNormalCone S₂ x := by
  suffices hsub : ∀ {A B : Set E}, A ∩ U = B ∩ U → limitingNormalCone A x ⊆ limitingNormalCone B x
    from Subset.antisymm (hsub hEq) (hsub hEq.symm)
  intro A B hAB ξ ⟨u, η, hmem, hu, hη⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (interior_mem_nhds.2 hU))
  refine ⟨fun n ↦ u (n + N), fun n ↦ η (n + N), fun n ↦ ?_,
    hu.comp (tendsto_add_atTop_nat N), hη.comp (tendsto_add_atTop_nat N)⟩
  rw [← frechetNormalCone_eq_of_inter_nhds (Filter.mem_of_superset
    (isOpen_interior.mem_nhds (hN _ (Nat.le_add_left N n))) interior_subset) hAB]
  exact hmem (n + N)
private lemma frechetSubdiff_congr_of_eventuallyEq {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → EReal} {x : E} (hfg : f =ᶠ[𝓝 x] g) :
    frechetSubdiff f x = frechetSubdiff g x := by
  ext ξ; simp only [mem_frechetSubdiff_iff, hfg.eq_of_nhds]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦
    eventually_congr (hfg.mono fun _ hy ↦ by rw [hy])
private lemma limitingSubdiff_congr_of_eventuallyEq {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → EReal} {x : E} (hfg : f =ᶠ[𝓝 x] g) :
    limitingSubdiff f x = limitingSubdiff g x := by
  suffices hsub : ∀ {a b : E → EReal}, a =ᶠ[𝓝 x] b → limitingSubdiff a x ⊆ limitingSubdiff b x from
    Subset.antisymm (hsub hfg) (hsub hfg.symm)
  intro a b hab ξ ⟨hb, ht, u, η, hmem, hu, hval, hη⟩
  obtain ⟨s, hs_eq, hs_open, hxs⟩ := eventually_nhds_iff.1 hab
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (hs_open.mem_nhds hxs))
  have hxab : a x = b x := hs_eq x hxs
  refine ⟨hxab ▸ hb, hxab ▸ ht, fun n ↦ u (n + N), fun n ↦ η (n + N), fun n ↦ ?_,
    hu.comp (tendsto_add_atTop_nat N), ?_, hη.comp (tendsto_add_atTop_nat N)⟩
  · exact frechetSubdiff_congr_of_eventuallyEq (eventually_nhds_iff.2
      ⟨s, hs_eq, hs_open, hN _ (Nat.le_add_left N n)⟩) ▸ hmem (n + N)
  · exact (hxab ▸ hval.comp (tendsto_add_atTop_nat N)).congr fun n ↦ by
      dsimp only [Function.comp_apply]; rw [hs_eq _ (hN _ (Nat.le_add_left N n))]
private lemma innerLimitingSubdiff_congr_nhds {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f g : H → EReal} {x : H} (hfg : f =ᶠ[𝓝 x] g) :
    innerLimitingSubdiff f x = innerLimitingSubdiff g x := by
  ext v; simp [mem_innerLimitingSubdiff_iff, limitingSubdiff_congr_of_eventuallyEq hfg]

/-! ### Part 1: Regular and Limiting Coderivatives -/
section CoderivativeDual
variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
/-- The regular (Fréchet) coderivative `D̂* F(x, y)(y*)` of `F : X → Set Y`. -/
def regularCoderivative (F : X → Set Y) (x : X) (y : Y) (yStar : Y →L[ℝ] ℝ) : Set (X →L[ℝ] ℝ) :=
  {xStar | xStar.comp (.fst ℝ X Y) - yStar.comp (.snd ℝ X Y) ∈
    frechetNormalCone (SetValuedMap.graph F) (x, y)}
theorem regularCoderivative_def (F : X → Set Y) (x : X) (y : Y) (yStar : Y →L[ℝ] ℝ) :
    regularCoderivative F x y yStar = {xStar | xStar.comp (.fst ℝ X Y) - yStar.comp (.snd ℝ X Y) ∈
      frechetNormalCone (SetValuedMap.graph F) (x, y)} := rfl
@[simp, grind =] theorem mem_regularCoderivative_iff {F : X → Set Y} {x : X} {y : Y}
    {yStar : Y →L[ℝ] ℝ} {xStar : X →L[ℝ] ℝ} : xStar ∈ regularCoderivative F x y yStar ↔
      xStar.comp (.fst ℝ X Y) - yStar.comp (.snd ℝ X Y) ∈
        frechetNormalCone (SetValuedMap.graph F) (x, y) := Iff.rfl
/-- The norm-limiting (Mordukhovich) coderivative `D* F(x, y)(y*)` of `F : X → Set Y`. -/
def limitingCoderivative (F : X → Set Y) (x : X) (y : Y) (yStar : Y →L[ℝ] ℝ) : Set (X →L[ℝ] ℝ) :=
  {xStar | xStar.comp (.fst ℝ X Y) - yStar.comp (.snd ℝ X Y) ∈
    limitingNormalCone (SetValuedMap.graph F) (x, y)}
theorem limitingCoderivative_def (F : X → Set Y) (x : X) (y : Y) (yStar : Y →L[ℝ] ℝ) :
    limitingCoderivative F x y yStar = {xStar | xStar.comp (.fst ℝ X Y) - yStar.comp (.snd ℝ X Y) ∈
      limitingNormalCone (SetValuedMap.graph F) (x, y)} := rfl
@[simp, grind =] theorem mem_limitingCoderivative_iff {F : X → Set Y} {x : X} {y : Y}
    {yStar : Y →L[ℝ] ℝ} {xStar : X →L[ℝ] ℝ} : xStar ∈ limitingCoderivative F x y yStar ↔
      xStar.comp (.fst ℝ X Y) - yStar.comp (.snd ℝ X Y) ∈
        limitingNormalCone (SetValuedMap.graph F) (x, y) := Iff.rfl
/-- Every regular coderivative element belongs to the limiting coderivative. -/
theorem regularCoderivative_subset_limitingCoderivative (F : X → Set Y) (x : X) (y : Y)
    (yStar : Y →L[ℝ] ℝ) : regularCoderivative F x y yStar ⊆ limitingCoderivative F x y yStar :=
  fun _ hxStar ↦ frechetNormalCone_subset_limitingNormalCone _ _ hxStar
/-- Outside `SetValuedMap.graph F`, `regularCoderivative` is empty. -/
theorem regularCoderivative_of_notMem {F : X → Set Y} {x : X} {y : Y} (hy : y ∉ F x)
    (yStar : Y →L[ℝ] ℝ) : regularCoderivative F x y yStar = ∅ :=
  eq_empty_of_forall_notMem fun _ hxStar ↦ hy hxStar.1
/-- `0 ∈ regularCoderivative F x y 0` if and only if `y ∈ F x`. -/
@[grind =] theorem zero_mem_regularCoderivative_zero_iff {F : X → Set Y} {x : X} {y : Y} :
    (0 : X →L[ℝ] ℝ) ∈ regularCoderivative F x y 0 ↔ y ∈ F x := by
  rw [mem_regularCoderivative_iff, ContinuousLinearMap.zero_comp, ContinuousLinearMap.zero_comp,
    sub_zero, zero_mem_frechetNormalCone_iff]; rfl
/-- Positive homogeneity of `regularCoderivative`. -/
theorem smul_mem_regularCoderivative {F : X → Set Y} {x : X} {y : Y} {yStar : Y →L[ℝ] ℝ}
    {xStar : X →L[ℝ] ℝ} {c : ℝ} (hc : 0 ≤ c) (hxStar : xStar ∈ regularCoderivative F x y yStar) :
    c • xStar ∈ regularCoderivative F x y (c • yStar) := by
  rw [mem_regularCoderivative_iff, ContinuousLinearMap.smul_comp, ContinuousLinearMap.smul_comp,
    ← smul_sub]; exact smul_mem_frechetNormalCone hc hxStar
/-- Positive homogeneity of `limitingCoderivative`. -/
theorem smul_mem_limitingCoderivative {F : X → Set Y} {x : X} {y : Y} {yStar : Y →L[ℝ] ℝ}
    {xStar : X →L[ℝ] ℝ} {c : ℝ} (hc : 0 ≤ c) (hxStar : xStar ∈ limitingCoderivative F x y yStar) :
    c • xStar ∈ limitingCoderivative F x y (c • yStar) := by
  rw [mem_limitingCoderivative_iff, ContinuousLinearMap.smul_comp, ContinuousLinearMap.smul_comp,
    ← smul_sub]; exact smul_mem_limitingNormalCone hc hxStar
/-- Closedness of `regularCoderivative F x y yStar`. -/
theorem isClosed_regularCoderivative (F : X → Set Y) (x : X) (y : Y) (yStar : Y →L[ℝ] ℝ) :
    IsClosed (regularCoderivative F x y yStar) :=
  (isClosed_frechetNormalCone _ _).preimage (continuous_coderivDualMap yStar)
/-- Sequential graph closedness of `limitingCoderivative`. -/
theorem mem_limitingCoderivative_of_tendsto {F : X → Set Y} {x : X} {y : Y} {yStar : Y →L[ℝ] ℝ}
    {xStar : X →L[ℝ] ℝ} {xn : ℕ → X} {yn : ℕ → Y} {vn : ℕ → Y →L[ℝ] ℝ} {un : ℕ → X →L[ℝ] ℝ}
    (hmem : ∀ n, un n ∈ limitingCoderivative F (xn n) (yn n) (vn n))
    (hx : Tendsto xn atTop (𝓝 x)) (hy : Tendsto yn atTop (𝓝 y))
    (hv : Tendsto vn atTop (𝓝 yStar)) (hu : Tendsto un atTop (𝓝 xStar)) :
    xStar ∈ limitingCoderivative F x y yStar := by
  choose p η hη hp hηd using fun k : ℕ ↦ show ∃ (p : X × Y) (η : (X × Y) →L[ℝ] ℝ),
      η ∈ frechetNormalCone (SetValuedMap.graph F) p ∧ dist p (xn k, yn k) < (1 : ℝ) / ((k : ℝ) + 1)
      ∧ dist η ((un k).comp (.fst ℝ X Y) - (vn k).comp (.snd ℝ X Y)) < (1 : ℝ) / ((k : ℝ) + 1) by
    rcases mem_limitingCoderivative_iff.1 (hmem k) with ⟨p, η, hpη, hp, hη⟩
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hp _ (inv_nat_pos k)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hη _ (inv_nat_pos k)
    exact ⟨p (max N₁ N₂), η (max N₁ N₂), hpη _, hN₁ _ (le_max_left _ _), hN₂ _ (le_max_right _ _)⟩
  have hc₁ := ((ContinuousLinearMap.compL ℝ (X × Y) X ℝ).flip (.fst ℝ X Y)).continuous
  have hc₂ := ((ContinuousLinearMap.compL ℝ (X × Y) Y ℝ).flip (.snd ℝ X Y)).continuous
  exact ⟨p, η, hη, tendsto_of_dist_lt_one_div hp (hx.prodMk_nhds hy),
    tendsto_of_dist_lt_one_div hηd (((hc₁.tendsto xStar).comp hu).sub
      ((hc₂.tendsto yStar).comp hv))⟩
/-- Under graphical normal regularity at `(x, y)`, `limitingCoderivative = regularCoderivative`. -/
theorem limitingCoderivative_eq_regularCoderivative_of_isNormallyRegularAt {F : X → Set Y}
    {x : X} {y : Y} (hreg : IsNormallyRegularAt (SetValuedMap.graph F) (x, y)) (yStar : Y →L[ℝ] ℝ) :
    limitingCoderivative F x y yStar = regularCoderivative F x y yStar := by
  ext xStar; simp [hreg.2]
/-- Localization of `limitingCoderivative` under eventual equality of set-valued maps. -/
theorem limitingCoderivative_congr_nhds {F₁ F₂ : X → Set Y} {x : X} {y : Y}
    (hEq : F₁ =ᶠ[𝓝 x] F₂) (yStar : Y →L[ℝ] ℝ) :
    limitingCoderivative F₁ x y yStar = limitingCoderivative F₂ x y yStar := by
  obtain ⟨U, hUU, hU_open, hxU⟩ := mem_nhds_iff.1 hEq
  have hgraph : SetValuedMap.graph F₁ ∩ (U ×ˢ univ) = SetValuedMap.graph F₂ ∩ (U ×ˢ univ) := by
    ext ⟨z, w⟩; simp only [mem_inter_iff, SetValuedMap.mem_graph_iff, mem_prod, mem_univ, and_true]
    exact ⟨fun ⟨hz, hzU⟩ ↦ ⟨(hUU hzU : F₁ z = F₂ z) ▸ hz, hzU⟩,
      fun ⟨hz, hzU⟩ ↦ ⟨(hUU hzU : F₁ z = F₂ z).symm ▸ hz, hzU⟩⟩
  have hUprod : U ×ˢ (univ : Set Y) ∈ 𝓝 (x, y) := by
    rw [nhds_prod_eq]; exact prod_mem_prod (hU_open.mem_nhds hxU) univ_mem
  ext xStar; simp [mem_limitingCoderivative_iff, limitingNormalCone_eq_of_inter_nhds hUprod hgraph]
private lemma norm_sub_comp_le_of_mem_regularCoderivative {F : X → Y} {L : X →L[ℝ] Y} {u : X}
    {w : Y} {xStar : X →L[ℝ] ℝ} {yStar : Y →L[ℝ] ℝ} {δ₀ c : ℝ} (hδ₀ : 0 < δ₀) (hc : 0 ≤ c)
    (hbd : ∀ z ∈ Metric.ball u δ₀, ‖F z - F u - L (z - u)‖ ≤ c * ‖z - u‖)
    (hmem : xStar ∈ regularCoderivative (fun z ↦ {F z}) u w yStar) :
    ‖xStar - yStar.comp L‖ ≤ c * ‖yStar‖ := by
  have hwu : w = F u := hmem.1
  rw [hwu, mem_regularCoderivative_iff, mem_frechetNormalCone_iff_exists_pos] at hmem
  refine opNorm_le_of_apply_le (mul_nonneg hc (norm_nonneg _)) fun v ↦ ?_
  by_cases hv : ‖v‖ = 0
  · have h1 := (xStar - yStar.comp L).le_opNorm v
    rw [hv, mul_zero, norm_le_zero_iff] at h1; rw [hv, mul_zero, h1]
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let M : ℝ := max 1 (‖L‖ + c + 1); have hM : 0 < M := by positivity
    obtain ⟨δ₁, hδ₁, hball⟩ := hmem.2 (ε / (M * (‖v‖ + 1))) (div_pos hε (by positivity))
    let δ : ℝ := min δ₀ δ₁; have hδ : 0 < δ := lt_min hδ₀ hδ₁
    let t : ℝ := δ / (2 * (M + 1) * ‖v‖); have ht : 0 < t := div_pos hδ (by positivity)
    let z : X := u + t • v
    have hzu : ‖z - u‖ = t * ‖v‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    have hzu_lt : ‖z - u‖ < δ := by
      rw [hzu, show t * ‖v‖ = δ / (2 * (M + 1)) by dsimp [t]; field_simp [hv_pos.ne']]
      exact div_lt_self hδ (by linarith [le_max_left (1 : ℝ) (‖L‖ + c + 1)])
    have hF_bd : ‖F z - F u - L (z - u)‖ ≤ c * ‖z - u‖ :=
      hbd z (Metric.mem_ball.2 (by simpa [dist_eq_norm] using hzu_lt.trans_le (min_le_left _ _)))
    have hFz_bd : ‖F z - F u‖ ≤ M * ‖z - u‖ := by
      have h1 : ‖F z - F u‖ ≤ ‖F z - F u - L (z - u)‖ + ‖L (z - u)‖ := by
        simpa [sub_add_cancel] using norm_add_le (F z - F u - L (z - u)) (L (z - u))
      nlinarith [L.le_opNorm (z - u), le_max_right (1 : ℝ) (‖L‖ + c + 1), norm_nonneg (z - u)]
    have hprod_le : ‖(z, F z) - (u, F u)‖ ≤ M * ‖z - u‖ := by
      rw [Prod.norm_def]
      exact max_le (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)) hFz_bd
    have hprod_lt : ‖(z, F z) - (u, F u)‖ < δ₁ := hprod_le.trans_lt <| by
      rw [hzu, show M * (t * ‖v‖) = M / (M + 1) * (δ / 2) by dsimp [t]; field_simp [hv_pos.ne']]
      exact (mul_lt_of_lt_one_left (half_pos hδ) ((div_lt_one (by positivity)).2
        (by linarith))).trans_le ((half_lt_self hδ).le.trans (min_le_right _ _))
    have hcs := hball (z, F z) rfl hprod_lt
    have heval : (xStar.comp (.fst ℝ X Y) - yStar.comp (.snd ℝ X Y)) ((z, F z) - (u, F u)) =
        (xStar - yStar.comp L) (z - u) - yStar (F z - F u - L (z - u)) := by
      change xStar (z - u) - yStar (F z - F u) =
        (xStar (z - u) - yStar (L (z - u))) - yStar (F z - F u - L (z - u))
      linarith [map_sub yStar (F z - F u) (L (z - u))]
    rw [heval] at hcs
    have hy_err : yStar (F z - F u - L (z - u)) ≤ c * ‖yStar‖ * ‖z - u‖ := calc
      yStar (F z - F u - L (z - u)) ≤ |yStar (F z - F u - L (z - u))| := le_abs_self _
      _ ≤ ‖yStar‖ * ‖F z - F u - L (z - u)‖ := yStar.le_opNorm _
      _ ≤ ‖yStar‖ * (c * ‖z - u‖) := mul_le_mul_of_nonneg_left hF_bd (norm_nonneg _)
      _ = c * ‖yStar‖ * ‖z - u‖ := by ring
    have hεM : (ε / (M * (‖v‖ + 1))) * ‖(z, F z) - (u, F u)‖ ≤ (ε / (‖v‖ + 1)) * ‖z - u‖ :=
      (mul_le_mul_of_nonneg_left hprod_le (by positivity)).trans_eq
        (by field_simp [hM.ne', show ‖v‖ + 1 ≠ 0 by positivity])
    have hstep : (xStar - yStar.comp L) (z - u) ≤ (c * ‖yStar‖ + ε / (‖v‖ + 1)) * ‖z - u‖ := by
      linarith [hcs, hy_err, hεM, add_mul (c * ‖yStar‖) (ε / (‖v‖ + 1)) ‖z - u‖]
    have htv : (xStar - yStar.comp L) (z - u) = t * (xStar - yStar.comp L) v := by
      simp [z, map_smul]
    rw [htv, hzu] at hstep
    have hstep' : (xStar - yStar.comp L) v ≤ (c * ‖yStar‖ + ε / (‖v‖ + 1)) * ‖v‖ :=
      (mul_le_mul_iff_right₀ ht).1 (by linarith)
    have hεv : (ε / (‖v‖ + 1)) * ‖v‖ ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    linarith [add_mul (c * ‖yStar‖) (ε / (‖v‖ + 1)) ‖v‖]
/-- Dual-space Lipschitz norm bound for single-valued Fréchet coderivatives. -/
theorem norm_le_of_mem_regularCoderivative_singleton {F : X → Y} {K : ℝ≥0} {U : Set X} {x : X}
    {y' : Y} (hU : U ∈ 𝓝 x) (hLip : LipschitzOnWith K F U) {yStar : Y →L[ℝ] ℝ} {xStar : X →L[ℝ] ℝ}
    (hmem : xStar ∈ regularCoderivative (fun z ↦ {F z}) x y' yStar) :
    y' = F x ∧ ‖xStar‖ ≤ (K : ℝ) * ‖yStar‖ := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  have h0 := norm_sub_comp_le_of_mem_regularCoderivative (L := (0 : X →L[ℝ] Y)) hr K.coe_nonneg
    (fun z hz ↦ by simpa [dist_eq_norm] using hLip.dist_le_mul z (hball hz) x (mem_of_mem_nhds hU))
    hmem
  exact ⟨hmem.1, by simpa using h0⟩
/-- Dual-space Lipschitz norm bound for single-valued limiting coderivatives. -/
theorem norm_le_of_mem_limitingCoderivative_singleton {F : X → Y} {K : ℝ≥0} {U : Set X} {x : X}
    (hU : U ∈ 𝓝 x) (hLip : LipschitzOnWith K F U) {yStar : Y →L[ℝ] ℝ} {xStar : X →L[ℝ] ℝ}
    (hmem : xStar ∈ limitingCoderivative (fun z ↦ {F z}) x (F x) yStar) :
    ‖xStar‖ ≤ (K : ℝ) * ‖yStar‖ := by
  rcases mem_limitingCoderivative_iff.1 hmem with ⟨p, η, hpη, hp, hη⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (((continuous_fst.tendsto (x, F x)).comp hp).eventually (interior_mem_nhds.2 hU))
  obtain ⟨h₁, h₂⟩ := tendsto_coderiv_comps hη
  refine le_of_tendsto_of_tendsto' (h₁.comp (tendsto_add_atTop_nat N)).norm
    ((h₂.comp (tendsto_add_atTop_nat N)).norm.const_mul (K : ℝ)) fun n ↦ ?_
  have hmem_n : (η (n + N)).comp (.inl ℝ X Y) ∈ regularCoderivative (fun z ↦ {F z})
      (p (n + N)).1 (p (n + N)).2 (-((η (n + N)).comp (.inr ℝ X Y))) := by
    rw [mem_regularCoderivative_iff, ← clm_prod_decomp (η (n + N))]; exact hpη (n + N)
  exact (norm_le_of_mem_regularCoderivative_singleton
    (Filter.mem_of_superset (isOpen_interior.mem_nhds (hN _ (Nat.le_add_left N n))) interior_subset)
    hLip hmem_n).2
/-- Dual-space exact collapse of `regularCoderivative` for a single-valued differentiable map. -/
theorem regularCoderivative_singleton_eq_singleton_precomp_of_hasFDerivAt {F : X → Y}
    {L : X →L[ℝ] Y} {x : X} (hF : HasFDerivAt F L x) (yStar : Y →L[ℝ] ℝ) :
    regularCoderivative (fun z ↦ {F z}) x (F x) yStar = {yStar.comp L} := by
  ext xStar; rw [mem_regularCoderivative_iff, mem_singleton_iff]; constructor
  · intro hmem; refine clm_eq_of_opNorm_sub_nonpos (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    rw [zero_add]; have hpos : (0 : ℝ) < ε / (‖yStar‖ + 1) := div_pos hε (by positivity)
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.1 (hF.isLittleO.bound hpos)
    refine (norm_sub_comp_le_of_mem_regularCoderivative (L := L) hδ₀ hpos.le
      (fun z hz ↦ hball hz) hmem).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg yStar]
  · rintro rfl; rw [mem_frechetNormalCone_iff_exists_pos]; refine ⟨rfl, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
      (hF.isLittleO.bound (div_pos hε (by positivity : (0 : ℝ) < ‖yStar‖ + 1)))
    refine ⟨δ, hδ, fun ⟨z, w⟩ hw hnorm ↦ ?_⟩
    change w = F z at hw; subst hw
    have hfst_le : ‖z - x‖ ≤ ‖(z, F z) - (x, F x)‖ := by
      rw [Prod.norm_def]; exact le_max_left _ _
    have hF_bd : ‖F z - F x - L (z - x)‖ ≤ ε / (‖yStar‖ + 1) * ‖z - x‖ :=
      hball (Metric.mem_ball.2 (by rw [dist_eq_norm]; exact hfst_le.trans_lt hnorm))
    have hev : ((yStar.comp L).comp (.fst ℝ X Y) - yStar.comp (.snd ℝ X Y))
        ((z, F z) - (x, F x)) = -yStar (F z - F x - L (z - x)) := by
      change yStar (L (z - x)) - yStar (F z - F x) = -yStar (F z - F x - L (z - x))
      linarith [map_sub yStar (F z - F x) (L (z - x))]
    rw [hev]
    have h1 : ‖yStar‖ * (ε / (‖yStar‖ + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg yStar]
    calc -yStar (F z - F x - L (z - x)) ≤ |yStar (F z - F x - L (z - x))| := neg_le_abs _
      _ ≤ ‖yStar‖ * ‖F z - F x - L (z - x)‖ := yStar.le_opNorm _
      _ ≤ ‖yStar‖ * (ε / (‖yStar‖ + 1) * ‖z - x‖) :=
          mul_le_mul_of_nonneg_left hF_bd (norm_nonneg _)
      _ ≤ ε * ‖z - x‖ := by nlinarith [norm_nonneg (z - x)]
      _ ≤ ε * ‖(z, F z) - (x, F x)‖ := mul_le_mul_of_nonneg_left hfst_le hε.le
/-- Dual-space exact collapse of `limitingCoderivative` under strict differentiability. -/
theorem limitingCoderivative_singleton_eq_singleton_precomp_of_hasStrictFDerivAt {F : X → Y}
    {L : X →L[ℝ] Y} {x : X} (hF : HasStrictFDerivAt F L x) (yStar : Y →L[ℝ] ℝ) :
    limitingCoderivative (fun z ↦ {F z}) x (F x) yStar = {yStar.comp L} := by
  refine Subset.antisymm (fun xStar hxStar ↦ ?_) ?_
  · rw [mem_singleton_iff]
    rcases mem_limitingCoderivative_iff.1 hxStar with ⟨p, η, hpη, hp, hη⟩
    have h1 : Tendsto (fun n ↦ (p n).1) atTop (𝓝 x) :=
      (continuous_fst.tendsto (x, F x)).comp hp
    obtain ⟨hη_fst, hη_snd⟩ := tendsto_coderiv_comps hη
    refine clm_eq_of_opNorm_sub_nonpos (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    rw [zero_add]
    let ε' : ℝ := ε / (‖yStar‖ + 1); have hε' : 0 < ε' := div_pos hε (by positivity)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hF.isLittleO.bound hε')
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.eventually (Metric.ball_mem_nhds x (half_pos hr)))
    have hbd_ev (n : ℕ) :
        ‖(η (n + N)).comp (.inl ℝ X Y) - (-((η (n + N)).comp (.inr ℝ X Y))).comp L‖ ≤
          ε' * ‖-((η (n + N)).comp (.inr ℝ X Y))‖ := by
      have hpn := hN (n + N) (Nat.le_add_left N n)
      have hstrict : ∀ z ∈ Metric.ball (p (n + N)).1 (r / 2),
          ‖F z - F (p (n + N)).1 - L (z - (p (n + N)).1)‖ ≤ ε' * ‖z - (p (n + N)).1‖ :=
        fun z hz ↦ by
          have hp_ball : (z, (p (n + N)).1) ∈ Metric.ball (x, x) r :=
            Metric.mem_ball.2 <| (@Prod.dist_eq _ _ _ _ (z, (p (n + N)).1) (x, x)).trans_lt <|
              max_lt ((dist_triangle z (p (n + N)).1 x).trans_lt
                ((add_lt_add (Metric.mem_ball.1 hz) hpn).trans_eq (add_halves r)))
                ((Metric.mem_ball.1 hpn).trans (half_lt_self hr))
          exact hball hp_ball
      have hmem_n : (η (n + N)).comp (.inl ℝ X Y) ∈ regularCoderivative (fun z ↦ {F z})
          (p (n + N)).1 (p (n + N)).2 (-((η (n + N)).comp (.inr ℝ X Y))) := by
        rw [mem_regularCoderivative_iff, ← clm_prod_decomp (η (n + N))]; exact hpη (n + N)
      exact norm_sub_comp_le_of_mem_regularCoderivative (half_pos hr) hε'.le hstrict hmem_n
    have hcL := ((ContinuousLinearMap.compL ℝ X Y ℝ).flip L).continuous
    have hlimL := (hη_fst.comp (tendsto_add_atTop_nat N)).sub
      ((hcL.tendsto yStar).comp (hη_snd.comp (tendsto_add_atTop_nat N)))
    have hlimR := (hη_snd.comp (tendsto_add_atTop_nat N)).norm.const_mul ε'
    refine (le_of_tendsto_of_tendsto' hlimL.norm hlimR hbd_ev).trans ?_
    rw [show ε' * ‖yStar‖ = ε * (‖yStar‖ / (‖yStar‖ + 1)) by dsimp [ε']; ring]
    exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).2 (by linarith))
  · rw [← regularCoderivative_singleton_eq_singleton_precomp_of_hasFDerivAt hF.hasFDerivAt yStar]
    exact regularCoderivative_subset_limitingCoderivative _ _ _ _
end CoderivativeDual
section CoderivativeClosed
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
/-- Closedness of `limitingCoderivative F x y yStar`. -/
theorem isClosed_limitingCoderivative (F : X → Set Y) (x : X) (y : Y) (yStar : Y →L[ℝ] ℝ) :
    IsClosed (limitingCoderivative F x y yStar) :=
  (isClosed_limitingNormalCone _ _).preimage (continuous_coderivDualMap yStar)
end CoderivativeClosed
section InnerCoderivative
variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
/-- The Hilbert-space primal regular coderivative `D̂* F(x, y)(d)` for `F : H₁ → Set H₂`. -/
def innerRegularCoderivative (F : H₁ → Set H₂) (x : H₁) (y : H₂) (d : H₂) : Set H₁ :=
  {u | innerSL ℝ u ∈ regularCoderivative F x y (innerSL ℝ d)}
theorem innerRegularCoderivative_def (F : H₁ → Set H₂) (x : H₁) (y : H₂) (d : H₂) :
    innerRegularCoderivative F x y d =
      {u | innerSL ℝ u ∈ regularCoderivative F x y (innerSL ℝ d)} := rfl
@[simp, grind =] theorem mem_innerRegularCoderivative_iff {F : H₁ → Set H₂} {x u : H₁} {y d : H₂} :
    u ∈ innerRegularCoderivative F x y d ↔
      innerSL ℝ u ∈ regularCoderivative F x y (innerSL ℝ d) := Iff.rfl
/-- The Hilbert-space primal limiting coderivative `D* F(x, y)(d)` for `F : H₁ → Set H₂`. -/
def innerLimitingCoderivative (F : H₁ → Set H₂) (x : H₁) (y : H₂) (d : H₂) : Set H₁ :=
  {u | innerSL ℝ u ∈ limitingCoderivative F x y (innerSL ℝ d)}
theorem innerLimitingCoderivative_def (F : H₁ → Set H₂) (x : H₁) (y : H₂) (d : H₂) :
    innerLimitingCoderivative F x y d =
      {u | innerSL ℝ u ∈ limitingCoderivative F x y (innerSL ℝ d)} := rfl
@[simp, grind =] theorem mem_innerLimitingCoderivative_iff {F : H₁ → Set H₂} {x u : H₁} {y d : H₂} :
    u ∈ innerLimitingCoderivative F x y d ↔
      innerSL ℝ u ∈ limitingCoderivative F x y (innerSL ℝ d) := Iff.rfl
/-- Every primal regular coderivative element belongs to `innerLimitingCoderivative`. -/
theorem innerRegularCoderivative_subset_innerLimitingCoderivative (F : H₁ → Set H₂) (x : H₁)
    (y : H₂) (d : H₂) : innerRegularCoderivative F x y d ⊆ innerLimitingCoderivative F x y d :=
  fun _ hu ↦ regularCoderivative_subset_limitingCoderivative F x y (innerSL ℝ d) hu
/-- Outside `SetValuedMap.graph F`, `innerRegularCoderivative` is empty. -/
theorem innerRegularCoderivative_of_notMem {F : H₁ → Set H₂} {x : H₁} {y : H₂} (hy : y ∉ F x)
    (d : H₂) : innerRegularCoderivative F x y d = ∅ :=
  eq_empty_of_forall_notMem fun _ hu ↦ hy hu.1
/-- Positive homogeneity of `innerRegularCoderivative`. -/
theorem smul_mem_innerRegularCoderivative {F : H₁ → Set H₂} {x u : H₁} {y d : H₂} {c : ℝ}
    (hc : 0 ≤ c) (hu : u ∈ innerRegularCoderivative F x y d) :
    c • u ∈ innerRegularCoderivative F x y (c • d) := by
  rw [mem_innerRegularCoderivative_iff, map_smul, map_smul]
  exact smul_mem_regularCoderivative hc hu
/-- Positive homogeneity of `innerLimitingCoderivative`. -/
theorem smul_mem_innerLimitingCoderivative {F : H₁ → Set H₂} {x u : H₁} {y d : H₂} {c : ℝ}
    (hc : 0 ≤ c) (hu : u ∈ innerLimitingCoderivative F x y d) :
    c • u ∈ innerLimitingCoderivative F x y (c • d) := by
  rw [mem_innerLimitingCoderivative_iff, map_smul, map_smul]
  exact smul_mem_limitingCoderivative hc hu
/-- Closedness of `innerRegularCoderivative F x y d`. -/
theorem isClosed_innerRegularCoderivative (F : H₁ → Set H₂) (x : H₁) (y : H₂) (d : H₂) :
    IsClosed (innerRegularCoderivative F x y d) :=
  (isClosed_regularCoderivative F x y (innerSL ℝ d)).preimage (innerSL ℝ).continuous
/-- Closedness of `innerLimitingCoderivative F x y d`. -/
theorem isClosed_innerLimitingCoderivative (F : H₁ → Set H₂) (x : H₁) (y : H₂) (d : H₂) :
    IsClosed (innerLimitingCoderivative F x y d) :=
  (isClosed_limitingCoderivative F x y (innerSL ℝ d)).preimage (innerSL ℝ).continuous
/-- Sequential graph closedness of `innerLimitingCoderivative`. -/
theorem mem_innerLimitingCoderivative_of_tendsto {F : H₁ → Set H₂} {x u : H₁} {y d : H₂}
    {xn un : ℕ → H₁} {yn dn : ℕ → H₂}
    (hmem : ∀ n, un n ∈ innerLimitingCoderivative F (xn n) (yn n) (dn n))
    (hx : Tendsto xn atTop (𝓝 x)) (hy : Tendsto yn atTop (𝓝 y))
    (hd : Tendsto dn atTop (𝓝 d)) (hu : Tendsto un atTop (𝓝 u)) :
    u ∈ innerLimitingCoderivative F x y d :=
  mem_limitingCoderivative_of_tendsto (F := F) hmem hx hy
    (((innerSL ℝ).continuous.tendsto d).comp hd) (((innerSL ℝ).continuous.tendsto u).comp hu)
/-- Under graphical normal regularity at `(x, y)`, `innerLimitingCoderivative` collapses. -/
theorem innerLimitingCoderivative_eq_innerRegularCoderivative_of_isNormallyRegularAt
    {F : H₁ → Set H₂} {x : H₁} {y : H₂} (hreg : IsNormallyRegularAt (SetValuedMap.graph F) (x, y))
    (d : H₂) : innerLimitingCoderivative F x y d = innerRegularCoderivative F x y d := by
  ext u; simp [mem_innerLimitingCoderivative_iff,
    limitingCoderivative_eq_regularCoderivative_of_isNormallyRegularAt hreg]
/-- Localization of `innerLimitingCoderivative` under eventual equality of set-valued maps. -/
theorem innerLimitingCoderivative_congr_nhds {F₁ F₂ : H₁ → Set H₂} {x : H₁} {y : H₂}
    (hEq : F₁ =ᶠ[𝓝 x] F₂) (d : H₂) :
    innerLimitingCoderivative F₁ x y d = innerLimitingCoderivative F₂ x y d := by
  ext u; simp [mem_innerLimitingCoderivative_iff, limitingCoderivative_congr_nhds hEq]
/-- Sequential characterization of `innerLimitingCoderivative` in complete inner product spaces. -/
theorem mem_innerLimitingCoderivative_iff_exists_seq [CompleteSpace H₁] [CompleteSpace H₂]
    {F : H₁ → Set H₂} {x u : H₁} {y d : H₂} : u ∈ innerLimitingCoderivative F x y d ↔
      ∃ (xn un : ℕ → H₁) (yn dn : ℕ → H₂),
        (∀ n, un n ∈ innerRegularCoderivative F (xn n) (yn n) (dn n)) ∧ Tendsto xn atTop (𝓝 x) ∧
          Tendsto yn atTop (𝓝 y) ∧ Tendsto dn atTop (𝓝 d) ∧ Tendsto un atTop (𝓝 u) := by
  constructor
  · rintro ⟨p, η, hmem, hp, hη⟩
    let Φ₁ := (InnerProductSpace.toDual ℝ H₁).symm; let Φ₂ := (InnerProductSpace.toDual ℝ H₂).symm
    obtain ⟨hη_fst, hη_snd⟩ := tendsto_coderiv_comps hη
    refine ⟨fun n ↦ (p n).1, fun n ↦ Φ₁ ((η n).comp (.inl ℝ H₁ H₂)),
      fun n ↦ (p n).2, fun n ↦ Φ₂ (-((η n).comp (.inr ℝ H₁ H₂))), fun n ↦ ?_,
      (continuous_fst.tendsto (x, y)).comp hp, (continuous_snd.tendsto (x, y)).comp hp, ?_, ?_⟩
    · rw [mem_innerRegularCoderivative_iff, mem_regularCoderivative_iff, innerSL_toDual_symm,
        innerSL_toDual_symm, ← clm_prod_decomp (η n)]; exact hmem n
    · have hd_eq : Φ₂ (innerSL ℝ d) = d := by
        rw [← toDual_eq_innerSL]; exact (InnerProductSpace.toDual ℝ H₂).symm_apply_apply d
      exact hd_eq ▸ ((Φ₂.continuous.tendsto _).comp hη_snd)
    · have hu_eq : Φ₁ (innerSL ℝ u) = u := by
        rw [← toDual_eq_innerSL]; exact (InnerProductSpace.toDual ℝ H₁).symm_apply_apply u
      exact hu_eq ▸ ((Φ₁.continuous.tendsto _).comp hη_fst)
  · rintro ⟨xn, un, yn, dn, hmem, hx, hy, hd, hu⟩
    exact mem_innerLimitingCoderivative_of_tendsto
      (fun n ↦ innerRegularCoderivative_subset_innerLimitingCoderivative _ _ _ _ (hmem n))
      hx hy hd hu
/-- Single-valued local Lipschitz norm bound for `innerLimitingCoderivative`. -/
theorem norm_le_of_mem_innerLimitingCoderivative {F : H₁ → H₂} {K : ℝ≥0} {U : Set H₁} {x : H₁}
    (hU : U ∈ 𝓝 x) (hLip : LipschitzOnWith K F U) {d : H₂} {u : H₁}
    (hu : u ∈ innerLimitingCoderivative (fun z ↦ {F z}) x (F x) d) : ‖u‖ ≤ (K : ℝ) * ‖d‖ := by
  simpa only [innerSL_apply_norm] using norm_le_of_mem_limitingCoderivative_singleton hU hLip hu
/-- Single-valued Fréchet coderivative collapse to the Hilbert-space adjoint. -/
theorem innerRegularCoderivative_singleton_eq_singleton_adjoint_of_hasFDerivAt [CompleteSpace H₁]
    [CompleteSpace H₂] {F : H₁ → H₂} {L : H₁ →L[ℝ] H₂} {x : H₁} (hF : HasFDerivAt F L x) (d : H₂) :
    innerRegularCoderivative (fun z ↦ {F z}) x (F x) d = {ContinuousLinearMap.adjoint L d} := by
  ext u; rw [mem_innerRegularCoderivative_iff,
    regularCoderivative_singleton_eq_singleton_precomp_of_hasFDerivAt hF,
    innerSL_comp_eq_innerSL_adjoint, mem_singleton_iff, mem_singleton_iff]
  exact innerSL_injective.eq_iff
/-- Single-valued limiting coderivative collapse to the adjoint under strict differentiability. -/
theorem innerLimitingCoderivative_singleton_eq_singleton_adjoint_of_hasStrictFDerivAt
    [CompleteSpace H₁] [CompleteSpace H₂] {F : H₁ → H₂} {L : H₁ →L[ℝ] H₂} {x : H₁}
    (hF : HasStrictFDerivAt F L x) (d : H₂) :
    innerLimitingCoderivative (fun z ↦ {F z}) x (F x) d = {ContinuousLinearMap.adjoint L d} := by
  ext u; rw [mem_innerLimitingCoderivative_iff,
    limitingCoderivative_singleton_eq_singleton_precomp_of_hasStrictFDerivAt hF,
    innerSL_comp_eq_innerSL_adjoint, mem_singleton_iff, mem_singleton_iff]
  exact innerSL_injective.eq_iff
end InnerCoderivative

/-! ### Part 2: Pointwise Mapping Calmness, Strong Metric Subregularity, and Regularity -/
section CalmnessAndRegularity
section CalmDefs
variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
/-- Pointwise calmness with constant `κ ≥ 0` of a single-valued map `h : X → Y` at `xBar`. -/
def IsMapCalmAtWith (h : X → Y) (xBar : X) (κ : ℝ) : Prop :=
  0 ≤ κ ∧ ∃ ε > (0 : ℝ), ∀ x ∈ Metric.ball xBar ε, ‖h x - h xBar‖ ≤ κ * ‖x - xBar‖
theorem isMapCalmAtWith_def (h : X → Y) (xBar : X) (κ : ℝ) :
    IsMapCalmAtWith h xBar κ =
      (0 ≤ κ ∧ ∃ ε > (0 : ℝ), ∀ x ∈ Metric.ball xBar ε, ‖h x - h xBar‖ ≤ κ * ‖x - xBar‖) := rfl
@[simp, grind =] theorem isMapCalmAtWith_iff {h : X → Y} {xBar : X} {κ : ℝ} :
    IsMapCalmAtWith h xBar κ ↔
      0 ≤ κ ∧ ∃ ε > (0 : ℝ), ∀ x ∈ Metric.ball xBar ε, ‖h x - h xBar‖ ≤ κ * ‖x - xBar‖ := Iff.rfl
/-- Any calmness constant `κ` in `IsMapCalmAtWith h xBar κ` is nonnegative. -/
theorem IsMapCalmAtWith.nonneg {h : X → Y} {xBar : X} {κ : ℝ} (hc : IsMapCalmAtWith h xBar κ) :
    0 ≤ κ := hc.1
/-- Monotonicity of `IsMapCalmAtWith` in the constant `κ`. -/
theorem IsMapCalmAtWith.mono {h : X → Y} {xBar : X} {κ₁ κ₂ : ℝ} (hc : IsMapCalmAtWith h xBar κ₁)
    (hκ : κ₁ ≤ κ₂) : IsMapCalmAtWith h xBar κ₂ :=
  ⟨hc.1.trans hκ, hc.2.elim fun ε ⟨hε, hball⟩ ↦ ⟨ε, hε, fun x hx ↦
    (hball x hx).trans (mul_le_mul_of_nonneg_right hκ (norm_nonneg _))⟩⟩
/-- Pointwise calmness of `h : X → Y` at `xBar`: `IsMapCalmAtWith h xBar κ` for some `κ`. -/
def IsMapCalmAt (h : X → Y) (xBar : X) : Prop := ∃ κ : ℝ, IsMapCalmAtWith h xBar κ
theorem isMapCalmAt_def (h : X → Y) (xBar : X) :
    IsMapCalmAt h xBar = ∃ κ : ℝ, IsMapCalmAtWith h xBar κ := rfl
@[simp, grind =] theorem isMapCalmAt_iff {h : X → Y} {xBar : X} :
    IsMapCalmAt h xBar ↔ ∃ κ : ℝ, IsMapCalmAtWith h xBar κ := Iff.rfl
/-- Exact calmness bound `clm h (xBar)` defined as `sInf {κ | IsMapCalmAtWith h xBar κ}`. -/
noncomputable def exactCalmnessBound (h : X → Y) (xBar : X) : ℝ :=
  sInf {κ : ℝ | IsMapCalmAtWith h xBar κ}
theorem exactCalmnessBound_def (h : X → Y) (xBar : X) :
    exactCalmnessBound h xBar = sInf {κ : ℝ | IsMapCalmAtWith h xBar κ} := rfl
/-- `exactCalmnessBound h xBar` is always nonnegative. -/
theorem exactCalmnessBound_nonneg (h : X → Y) (xBar : X) : 0 ≤ exactCalmnessBound h xBar := by
  by_cases hne : {κ : ℝ | IsMapCalmAtWith h xBar κ}.Nonempty
  · exact le_csInf hne fun _ hκ ↦ hκ.nonneg
  · rw [exactCalmnessBound_def, Set.not_nonempty_iff_eq_empty.1 hne, Real.sInf_empty]
/-- Any calmness constant `κ` bounds `exactCalmnessBound h xBar` from above. -/
theorem exactCalmnessBound_le {h : X → Y} {xBar : X} {κ : ℝ} (hc : IsMapCalmAtWith h xBar κ) :
    exactCalmnessBound h xBar ≤ κ := csInf_le ⟨0, fun _ hκ ↦ hκ.nonneg⟩ hc
/-- Any `κ > exactCalmnessBound h xBar` is a valid calmness constant when `IsMapCalmAt h xBar`. -/
theorem isMapCalmAtWith_of_exactCalmnessBound_lt {h : X → Y} {xBar : X} (hcalm : IsMapCalmAt h xBar)
    {κ : ℝ} (hκ : exactCalmnessBound h xBar < κ) : IsMapCalmAtWith h xBar κ := by
  rcases hcalm with ⟨κ₁, hκ₁⟩; obtain ⟨κ₀, hκ₀_mem, hκ₀_lt⟩ := exists_lt_of_csInf_lt ⟨κ₁, hκ₁⟩ hκ
  exact hκ₀_mem.mono hκ₀_lt.le
/-- Guarded characterization of `exactCalmnessBound h xBar = 0` under `IsMapCalmAt h xBar`. -/
theorem exactCalmnessBound_eq_zero_iff {h : X → Y} {xBar : X} (hcalm : IsMapCalmAt h xBar) :
    exactCalmnessBound h xBar = 0 ↔ ∀ κ > (0 : ℝ), IsMapCalmAtWith h xBar κ :=
  ⟨fun h0 κ hκ ↦ isMapCalmAtWith_of_exactCalmnessBound_lt hcalm (h0 ▸ hκ), fun hpos ↦
    le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by
      simpa only [zero_add] using exactCalmnessBound_le (hpos ε hε))
      (exactCalmnessBound_nonneg h xBar)⟩
end CalmDefs
section CalmDiff
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
/-- Every Fréchet differentiable map at `xBar` is calm at `xBar`. -/
theorem _root_.HasFDerivAt.isMapCalmAtWith {h : X → Y} {L : X →L[ℝ] Y} {xBar : X}
    (hh : HasFDerivAt h L xBar) : IsMapCalmAtWith h xBar (‖L‖ + 1) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hh.isLittleO.bound zero_lt_one)
  refine ⟨by positivity, r, hr, fun x hx ↦ ?_⟩
  have h1 : ‖h x - h xBar - L (x - xBar)‖ ≤ 1 * ‖x - xBar‖ := by simpa using hball hx
  have h2 : ‖h x - h xBar‖ ≤ ‖h x - h xBar - L (x - xBar)‖ + ‖L (x - xBar)‖ := by
    simpa [sub_add_cancel] using norm_add_le (h x - h xBar - L (x - xBar)) (L (x - xBar))
  linarith [L.le_opNorm (x - xBar)]
/-- Every Fréchet differentiable map at `xBar` is pointwise calm at `xBar`. -/
theorem _root_.HasFDerivAt.isMapCalmAt {h : X → Y} {L : X →L[ℝ] Y} {xBar : X}
    (hh : HasFDerivAt h L xBar) : IsMapCalmAt h xBar := ⟨‖L‖ + 1, hh.isMapCalmAtWith⟩
/-- Guarded zero-calmness-bound differentiation: `HasFDerivAt h 0 xBar`. -/
theorem hasFDerivAt_zero_of_exactCalmnessBound_eq_zero {h : X → Y} {xBar : X}
    (hcalm : IsMapCalmAt h xBar) (h0 : exactCalmnessBound h xBar = 0) :
    HasFDerivAt h (0 : X →L[ℝ] Y) xBar := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
  obtain ⟨_, ε, hε, hball⟩ := (exactCalmnessBound_eq_zero_iff hcalm).1 h0 c hc
  filter_upwards [Metric.ball_mem_nhds xBar hε] with x hx; simpa using hball x hx
/-- Equivalence between `HasFDerivAt h 0 xBar` and calmness with zero exact bound. -/
theorem hasFDerivAt_zero_iff_isMapCalmAt_and_exactCalmnessBound_eq_zero {h : X → Y} {xBar : X} :
    HasFDerivAt h (0 : X →L[ℝ] Y) xBar ↔ IsMapCalmAt h xBar ∧ exactCalmnessBound h xBar = 0 := by
  refine ⟨fun hh ↦ ⟨hh.isMapCalmAt, ?_⟩,
    fun ⟨hc, h0⟩ ↦ hasFDerivAt_zero_of_exactCalmnessBound_eq_zero hc h0⟩
  rw [exactCalmnessBound_eq_zero_iff hh.isMapCalmAt]; intro κ hκ
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hh.isLittleO.bound hκ)
  exact ⟨hκ.le, r, hr, fun x hx ↦ by simpa using hball hx⟩
end CalmDiff
section StrongMetricRegularity
variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
/-- Strong metric subregularity of `F : X → Set Y` at `(xBar, yBar) ∈ SetValuedMap.graph F`. -/
def IsStronglyMetricallySubregularAt (F : X → Set Y) (xBar : X) (yBar : Y) : Prop :=
  yBar ∈ F xBar ∧ ∃ κ > (0 : ℝ), ∃ ε > (0 : ℝ),
    ∀ x y, y ∈ F x → ‖x - xBar‖ < ε → ‖y - yBar‖ < ε → ‖x - xBar‖ ≤ κ * ‖y - yBar‖
theorem isStronglyMetricallySubregularAt_def (F : X → Set Y) (xBar : X) (yBar : Y) :
    IsStronglyMetricallySubregularAt F xBar yBar = (yBar ∈ F xBar ∧ ∃ κ > (0 : ℝ), ∃ ε > (0 : ℝ),
      ∀ x y, y ∈ F x → ‖x - xBar‖ < ε → ‖y - yBar‖ < ε → ‖x - xBar‖ ≤ κ * ‖y - yBar‖) := rfl
@[simp, grind =] theorem isStronglyMetricallySubregularAt_iff {F : X → Set Y} {xBar : X}
    {yBar : Y} : IsStronglyMetricallySubregularAt F xBar yBar ↔ yBar ∈ F xBar ∧ ∃ κ > (0 : ℝ),
      ∃ ε > (0 : ℝ), ∀ x y, y ∈ F x → ‖x - xBar‖ < ε → ‖y - yBar‖ < ε →
        ‖x - xBar‖ ≤ κ * ‖y - yBar‖ := Iff.rfl
/-- Equivalence between strong metric subregularity and graphical calmness of `F⁻¹`. -/
theorem isStronglyMetricallySubregularAt_iff_inv_calm {F : X → Set Y} {xBar : X} {yBar : Y} :
    IsStronglyMetricallySubregularAt F xBar yBar ↔ xBar ∈ ({x | yBar ∈ F x} : Set X) ∧
      ∃ κ > (0 : ℝ), ∃ ε₁ > (0 : ℝ), ∃ ε₂ > (0 : ℝ), ∀ y ∈ Metric.ball yBar ε₂,
        ∀ x ∈ Metric.ball xBar ε₁, x ∈ ({z | y ∈ F z} : Set X) → ‖x - xBar‖ ≤ κ * ‖y - yBar‖ :=
  ⟨fun ⟨hy, κ, hκ, ε, hε, hball⟩ ↦ ⟨hy, κ, hκ, ε, hε, ε, hε, fun y hyB x hxB hxy ↦
      hball x y hxy (by simpa [dist_eq_norm] using hxB) (by simpa [dist_eq_norm] using hyB)⟩,
    fun ⟨hx, κ, hκ, ε₁, hε₁, ε₂, hε₂, hball⟩ ↦
      ⟨hx, κ, hκ, min ε₁ ε₂, lt_min hε₁ hε₂, fun x y hxy hx' hy' ↦ hball y
        (Metric.mem_ball.2 (by simpa [dist_eq_norm] using hy'.trans_le (min_le_right _ _))) x
        (Metric.mem_ball.2 (by simpa [dist_eq_norm] using hx'.trans_le (min_le_left _ _))) hxy⟩⟩
/-- Equivalence between strong metric subregularity and `IsMapCalmAt` for a continuous local
inverse `h`. -/
theorem isStronglyMetricallySubregularAt_iff_isMapCalmAt_of_localInverse {F : X → Set Y} {xBar : X}
    {yBar : Y} {h : Y → X} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hh₀ : h yBar = xBar)
    (hh_cont : ContinuousAt h yBar)
    (hloc : ∀ x ∈ Metric.ball xBar r₁, ∀ y ∈ Metric.ball yBar r₂, y ∈ F x ↔ x = h y) :
    IsStronglyMetricallySubregularAt F xBar yBar ↔ IsMapCalmAt h yBar := by
  constructor
  · rintro ⟨_, κ, hκ, ε, hε, hball⟩
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.1
      (hh_cont.tendsto.eventually (hh₀.symm ▸ Metric.ball_mem_nhds xBar (lt_min hr₁ hε)))
    refine ⟨κ, hκ.le, min r₂ (min ε δ), lt_min hr₂ (lt_min hε hδ), fun y hy ↦ ?_⟩
    have hyr₂ : y ∈ Metric.ball yBar r₂ := Metric.ball_subset_ball (min_le_left _ _) hy
    have hyε : ‖y - yBar‖ < ε := by
      simpa [dist_eq_norm] using
        Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hy
    have hhy_ball : h y ∈ Metric.ball xBar (min r₁ ε) := by
      simpa [hh₀] using
        hδ_ball (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hy)
    have hhy_mem := (hloc (h y) (Metric.ball_subset_ball (min_le_left _ _) hhy_ball) y hyr₂).2 rfl
    rw [hh₀]; exact hball (h y) y hhy_mem
      (by simpa [dist_eq_norm] using Metric.ball_subset_ball (min_le_right _ _) hhy_ball) hyε
  · rintro ⟨κ, hκ, ε, hε, hball⟩
    have hy0 := (hloc xBar (Metric.mem_ball_self hr₁) yBar (Metric.mem_ball_self hr₂)).2 hh₀.symm
    refine ⟨hy0, κ + 1, by positivity, min r₁ (min r₂ ε), lt_min hr₁ (lt_min hr₂ hε),
      fun x y hxy hx hy ↦ ?_⟩
    have hxB : x ∈ Metric.ball xBar r₁ :=
      Metric.mem_ball.2 (by simpa [dist_eq_norm] using hx.trans_le (min_le_left _ _))
    have hyB : y ∈ Metric.ball yBar r₂ := Metric.mem_ball.2
      (by simpa [dist_eq_norm] using hy.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hyε : y ∈ Metric.ball yBar ε := Metric.mem_ball.2
      (by simpa [dist_eq_norm] using hy.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    rw [(hloc x hxB y hyB).1 hxy, ← hh₀]
    exact (hball y hyε).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
/-- Strong metric regularity of `F : X → Set Y` around `(xBar, yBar) ∈ SetValuedMap.graph F`. -/
def IsStronglyMetricallyRegularAround (F : X → Set Y) (xBar : X) (yBar : Y) : Prop :=
  yBar ∈ F xBar ∧ ∃ r > (0 : ℝ), ∃ r' > (0 : ℝ), ∃ (h : Y → X) (L : ℝ≥0),
    LipschitzOnWith L h (Metric.ball yBar r') ∧ h yBar = xBar ∧
    (∀ y ∈ Metric.ball yBar r', h y ∈ Metric.ball xBar r ∧ y ∈ F (h y)) ∧
    (∀ x ∈ Metric.ball xBar r, ∀ y ∈ Metric.ball yBar r', y ∈ F x → x = h y)
theorem isStronglyMetricallyRegularAround_def (F : X → Set Y) (xBar : X) (yBar : Y) :
    IsStronglyMetricallyRegularAround F xBar yBar =
      (yBar ∈ F xBar ∧ ∃ r > (0 : ℝ), ∃ r' > (0 : ℝ), ∃ (h : Y → X) (L : ℝ≥0),
        LipschitzOnWith L h (Metric.ball yBar r') ∧ h yBar = xBar ∧
        (∀ y ∈ Metric.ball yBar r', h y ∈ Metric.ball xBar r ∧ y ∈ F (h y)) ∧
        (∀ x ∈ Metric.ball xBar r, ∀ y ∈ Metric.ball yBar r', y ∈ F x → x = h y)) := rfl
@[simp, grind =] theorem isStronglyMetricallyRegularAround_iff {F : X → Set Y} {xBar : X}
    {yBar : Y} : IsStronglyMetricallyRegularAround F xBar yBar ↔
      yBar ∈ F xBar ∧ ∃ r > (0 : ℝ), ∃ r' > (0 : ℝ), ∃ (h : Y → X) (L : ℝ≥0),
        LipschitzOnWith L h (Metric.ball yBar r') ∧ h yBar = xBar ∧
        (∀ y ∈ Metric.ball yBar r', h y ∈ Metric.ball xBar r ∧ y ∈ F (h y)) ∧
        (∀ x ∈ Metric.ball xBar r, ∀ y ∈ Metric.ball yBar r', y ∈ F x → x = h y) := Iff.rfl
/-- Strong metric regularity around `(xBar, yBar)` implies strong metric subregularity. -/
theorem IsStronglyMetricallyRegularAround.isStronglyMetricallySubregularAt {F : X → Set Y}
    {xBar : X} {yBar : Y} (hreg : IsStronglyMetricallyRegularAround F xBar yBar) :
    IsStronglyMetricallySubregularAt F xBar yBar := by
  rcases hreg with ⟨hy, r, hr, r', hr', h, L, hLip, hh₀, _, huniq⟩
  refine ⟨hy, (L : ℝ) + 1, by positivity, min r r', lt_min hr hr', fun x y hxy hx hy' ↦ ?_⟩
  have hxB : x ∈ Metric.ball xBar r :=
    Metric.mem_ball.2 (by simpa [dist_eq_norm] using hx.trans_le (min_le_left _ _))
  have hyB : y ∈ Metric.ball yBar r' :=
    Metric.mem_ball.2 (by simpa [dist_eq_norm] using hy'.trans_le (min_le_right _ _))
  rw [huniq x hxB y hyB hxy, ← hh₀]
  have hdist := hLip.dist_le_mul y hyB yBar (Metric.mem_ball_self hr')
  rw [dist_eq_norm, dist_eq_norm] at hdist
  exact hdist.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
end StrongMetricRegularity
end CalmnessAndRegularity

/-! ### Part 3: Finite-Dimensional Calculus and Coderivative Scalarization -/
section FiniteDimCalculus
private lemma innerFrechetSubdiff_of_quad_support {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} {b g : H} {c : ℝ} (hc : 0 ≤ c)
    (hmin : ∀ᶠ y in 𝓝 b, f b + ⟪g, y - b⟫_ℝ - c * ‖y - b‖ ^ 2 ≤ f y) :
    g ∈ innerFrechetSubdiff (fun z ↦ (f z : EReal)) b := by
  rw [mem_innerFrechetSubdiff_iff_exists_pos]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hmin
  refine ⟨min r (ε / (c + 1)), lt_min hr (div_pos hε (by positivity)), fun y hy ↦ ?_⟩
  rw [EReal.toReal_coe, EReal.coe_le_coe_iff]
  have h1 : f b + ⟪g, y - b⟫_ℝ - c * ‖y - b‖ ^ 2 ≤ f y :=
    hball (Metric.mem_ball.2 (by simpa [dist_eq_norm] using hy.trans_le (min_le_left _ _)))
  have hlt : c * ‖y - b‖ ≤ ε := calc
    c * ‖y - b‖ ≤ (c + 1) * ‖y - b‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ ≤ (c + 1) * (ε / (c + 1)) :=
      mul_le_mul_of_nonneg_left (hy.trans_le (min_le_right _ _)).le (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)
  have h2 : c * ‖y - b‖ ^ 2 ≤ ε * ‖y - b‖ := by
    rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hlt (norm_nonneg _)
  linarith
private lemma hasFDerivAt_hyperboloid {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x₀ z₀ : H} {β : ℝ} (hβ : 0 < β) :
    HasFDerivAt (fun z : H ↦ Real.sqrt (‖z - x₀‖ ^ 2 + β ^ 2))
      (innerSL ℝ ((Real.sqrt (‖z₀ - x₀‖ ^ 2 + β ^ 2))⁻¹ • (z₀ - x₀))) z₀ := by
  have hden : 0 < ‖z₀ - x₀‖ ^ 2 + β ^ 2 := by positivity
  refine ((Real.hasDerivAt_sqrt hden.ne').comp_hasFDerivAt z₀
    (((hasStrictFDerivAt_norm_sq (z₀ - x₀)).hasFDerivAt.comp z₀
      ((hasFDerivAt_id z₀).sub_const x₀)).add_const (β ^ 2))).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply,
    innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]; ring
private lemma norm_hyperboloid_grad_le_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x₀ z₀ : H} {β : ℝ} (hβ : 0 < β) :
    ‖(Real.sqrt (‖z₀ - x₀‖ ^ 2 + β ^ 2))⁻¹ • (z₀ - x₀)‖ ≤ 1 := by
  have hθ : 0 < Real.sqrt (‖z₀ - x₀‖ ^ 2 + β ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hθ.le), inv_mul_le_iff₀ hθ, mul_one]
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg β]))
private lemma innerFrechetSubdiff_of_eps_frechet {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {φ : H → ℝ} {x₀ u₀ : H} {r₀ η : ℝ}
    (hr₀ : 0 < r₀) (hη : 0 < η) (hcont : ContinuousOn φ (Metric.closedBall x₀ r₀))
    (hineq : ∀ z ∈ Metric.closedBall x₀ r₀, φ x₀ + ⟪u₀, z - x₀⟫_ℝ - η * ‖z - x₀‖ ≤ φ z) :
    ∃ z₀ w₀ : H, ‖z₀ - x₀‖ < r₀ ∧ w₀ ∈ innerFrechetSubdiff (fun z ↦ (φ z : EReal)) z₀ ∧
      ‖w₀ - u₀‖ ≤ 2 * η := by
  let β : ℝ := min 1 ((η * r₀) / (2 * (η + 1)))
  have hβ : 0 < β := lt_min zero_lt_one (div_pos (mul_pos hη hr₀) (by positivity))
  let θ : H → ℝ := fun z ↦ Real.sqrt (‖z - x₀‖ ^ 2 + β ^ 2)
  let ψ : H → ℝ := fun z ↦ φ z - ⟪u₀, z - x₀⟫_ℝ + 2 * η * θ z
  have hψ_cont : ContinuousOn ψ (Metric.closedBall x₀ r₀) :=
    (hcont.sub (continuous_const.inner (continuous_id.sub continuous_const)).continuousOn).add
      (continuous_const.mul ((((continuous_id.sub continuous_const).norm.pow 2).add
        continuous_const).sqrt)).continuousOn
  obtain ⟨z₀, hz₀_cb, hz₀_min⟩ := (isCompact_closedBall x₀ r₀).exists_isMinOn
    ⟨x₀, Metric.mem_closedBall_self hr₀.le⟩ hψ_cont
  have hz₀_lt : ‖z₀ - x₀‖ < r₀ := by
    have hmin_x : ψ z₀ ≤ ψ x₀ := hz₀_min (Metric.mem_closedBall_self hr₀.le)
    have hx_val : θ x₀ = β := by simp [θ, Real.sqrt_sq hβ.le]
    have hz_ge : ‖z₀ - x₀‖ ≤ θ z₀ :=
      (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg β]))
    have hineq_z := hineq z₀ hz₀_cb
    have hbd : η * ‖z₀ - x₀‖ ≤ 2 * η * β := by
      dsimp [ψ] at hmin_x; rw [sub_self, inner_zero_right, hx_val] at hmin_x; nlinarith
    have hle : ‖z₀ - x₀‖ ≤ 2 * β := (mul_le_mul_iff_right₀ hη).1 (by linarith)
    refine hle.trans_lt (calc
      2 * β ≤ 2 * ((η * r₀) / (2 * (η + 1))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two
      _ = r₀ * (η / (η + 1)) := by field_simp [show η + 1 ≠ 0 by positivity]
      _ < r₀ := mul_lt_of_lt_one_right hr₀ ((div_lt_one (by positivity)).2 (by linarith)))
  let gθ : H := (θ z₀)⁻¹ • (z₀ - x₀); let w₀ : H := u₀ - (2 * η) • gθ
  have hw₀_bd : ‖w₀ - u₀‖ ≤ 2 * η := by
    rw [show w₀ - u₀ = -((2 * η) • gθ) by dsimp [w₀]; abel, norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (norm_hyperboloid_grad_le_one hβ)
  refine ⟨z₀, w₀, hz₀_lt, ?_, hw₀_bd⟩; rw [mem_innerFrechetSubdiff_iff_exists_pos]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
  have hlin : HasFDerivAt (fun z ↦ -⟪u₀, z - x₀⟫_ℝ) (-(innerSL ℝ u₀)) z₀ :=
    (((innerSL ℝ u₀).hasFDerivAt.comp z₀ ((hasFDerivAt_id z₀).sub_const x₀)).neg).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp)
  have hsm : HasFDerivAt (fun z ↦ -⟪u₀, z - x₀⟫_ℝ + 2 * η * θ z) (innerSL ℝ (-w₀)) z₀ :=
    (hlin.add ((hasFDerivAt_hyperboloid hβ).const_mul (2 * η))).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [w₀, gθ, θ]; ring)
  obtain ⟨δ₁, hδ₁, hsm_b⟩ := Metric.mem_nhds_iff.1 (hsm.isLittleO.bound hε)
  refine ⟨min (r₀ - ‖z₀ - x₀‖) δ₁, lt_min (sub_pos.2 hz₀_lt) hδ₁, fun y hy ↦ ?_⟩
  rw [EReal.toReal_coe, EReal.coe_le_coe_iff]
  have hy_cb : y ∈ Metric.closedBall x₀ r₀ := Metric.mem_closedBall.2 <| by
    rw [dist_eq_norm]
    linarith [norm_sub_le_norm_sub_add_norm_sub y z₀ x₀, hy.le.trans (min_le_left _ _)]
  have hmin_y : ψ z₀ ≤ ψ y := hz₀_min hy_cb
  have herr : ‖-⟪u₀, y - x₀⟫_ℝ + 2 * η * θ y - (-⟪u₀, z₀ - x₀⟫_ℝ + 2 * η * θ z₀) -
      (innerSL ℝ (-w₀)) (y - z₀)‖ ≤ ε * ‖y - z₀‖ :=
    hsm_b (Metric.mem_ball.2 (by rw [dist_eq_norm]; exact hy.trans_le (min_le_right _ _)))
  rw [Real.norm_eq_abs, innerSL_apply_apply, inner_neg_left] at herr
  dsimp [ψ] at hmin_y; linarith [(abs_le.1 herr).2]
private lemma penalty_frechetSubdiff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → ℝ} {u w b : H} {c r : ℝ} (hc : 0 < c) (hb : b ∈ Metric.ball u r)
    (hmin : ∀ y ∈ Metric.closedBall u r,
      f b + (c / 2) * ‖w - b‖ ^ 2 ≤ f y + (c / 2) * ‖w - y‖ ^ 2) :
    c • (w - b) ∈ innerFrechetSubdiff (fun y ↦ (f y : EReal)) b := by
  refine innerFrechetSubdiff_of_quad_support (by positivity : 0 ≤ c / 2) ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hb] with y hy
  have hmin_y := hmin y (Metric.ball_subset_closedBall hy)
  have h1 := norm_sub_sq_real (w - b) (y - b)
  rw [show (w - b) - (y - b) = w - y by abel] at h1
  have hsq : ‖w - b‖ ^ 2 - ‖w - y‖ ^ 2 = 2 * ⟪w - b, y - b⟫_ℝ - ‖y - b‖ ^ 2 := by linarith
  have h2 : (c / 2) * (‖w - b‖ ^ 2 - ‖w - y‖ ^ 2) =
      c * ⟪w - b, y - b⟫_ℝ - (c / 2) * ‖y - b‖ ^ 2 := by rw [hsq]; ring
  rw [real_inner_smul_left]; linarith
/-- **Finite-dimensional limiting subdifferential sum rule** for locally Lipschitz functions. -/
theorem innerLimitingSubdiff_add_subset_of_isLocallyLipschitzAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {f₁ f₂ : H → ℝ} {x : H}
    (hf₁ : IsLocallyLipschitzAt f₁ x) (hf₂ : IsLocallyLipschitzAt f₂ x) :
    innerLimitingSubdiff (fun z ↦ ((f₁ z + f₂ z : ℝ) : EReal)) x ⊆
      innerLimitingSubdiff (fun z ↦ (f₁ z : EReal)) x +
        innerLimitingSubdiff (fun z ↦ (f₂ z : EReal)) x := by
  obtain ⟨K₁, U₁, hU₁, hl₁⟩ := locallyLipschitzAt_iff_isLocallyLipschitzAt.2 hf₁
  obtain ⟨K₂, U₂, hU₂, hl₂⟩ := locallyLipschitzAt_iff_isLocallyLipschitzAt.2 hf₂
  obtain ⟨R, hR, hR_ball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU₁ hU₂)
  have hLip₁ := hl₁.mono (hR_ball.trans inter_subset_left)
  have hLip₂ := hl₂.mono (hR_ball.trans inter_subset_right)
  intro g hg; rw [mem_innerLimitingSubdiff_iff_exists_seq] at hg
  rcases hg with ⟨_, _, u, d, hmem, hu, _, hd⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (Metric.ball_mem_nhds x (half_pos hR)))
  have hstep (n : ℕ) : ∃ a b v₁ v₂ : H, dist a (u (n + N)) < (1 : ℝ) / ((n : ℝ) + 1) ∧
      dist b (u (n + N)) < (1 : ℝ) / ((n : ℝ) + 1) ∧
      v₁ ∈ innerFrechetSubdiff (fun z ↦ (f₁ z : EReal)) a ∧
      v₂ ∈ innerFrechetSubdiff (fun z ↦ (f₂ z : EReal)) b ∧
      dist (v₁ + v₂) (d (n + N)) < (1 : ℝ) / ((n : ℝ) + 1) ∧ ‖v₂‖ ≤ 2 * (K₂ : ℝ) := by
    let un := u (n + N); let dn := d (n + N)
    have hun_b : un ∈ Metric.ball x (R / 2) := hN (n + N) (Nat.le_add_left N n)
    obtain ⟨U, h, hU, hc1, hx_eq, hgrad_h, hle⟩ :=
      (mem_innerFrechetSubdiff_iff_exists_contDiff (f := fun z ↦ ((f₁ z + f₂ z : ℝ) : EReal))
        (EReal.coe_ne_bot _) (EReal.coe_ne_top _)).1 (hmem (n + N))
    rw [EReal.toReal_coe] at hx_eq
    have hgrad_cont : Continuous (gradient h) :=
      (InnerProductSpace.toDual ℝ H).symm.continuous.comp (hc1.continuous_fderiv one_ne_zero)
    have hgrad_un : gradient h un = dn := hgrad_h.gradient
    obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU
      ((hgrad_cont.tendsto un).eventually
        (Metric.ball_mem_nhds (gradient h un) (half_pos (inv_nat_pos n)))))
    let δ : ℝ := min (R / 2) (r₀ / 2); have hδ : 0 < δ := lt_min (half_pos hR) (half_pos hr₀)
    have hcb_sub : Metric.closedBall un δ ⊆ Metric.ball x R := fun z hz ↦ Metric.mem_ball.2 <| by
      linarith [dist_triangle z un x, Metric.mem_ball.1 hun_b,
        (Metric.mem_closedBall.1 hz).trans (min_le_left _ _)]
    have hcb_r₀ : Metric.closedBall un δ ⊆ Metric.ball un r₀ := fun z hz ↦
      Metric.mem_ball.2 ((Metric.mem_closedBall.1 hz).trans_lt
        ((min_le_right _ _).trans_lt (half_lt_self hr₀)))
    let S : Set (H × H) := Metric.closedBall un δ ×ˢ Metric.closedBall un δ
    let Φ : ℕ → H × H → ℝ := fun k p ↦ (f₁ p.1 + f₂ p.2 - h p.1) +
      ((((k : ℝ) + 1) / 2) * ‖p.1 - p.2‖ ^ 2 + (1 / 2 : ℝ) * ‖p.1 - un‖ ^ 2)
    have hΦ_cont (k : ℕ) : ContinuousOn (Φ k) S := by
      have hf1 := (hLip₁.continuousOn.mono hcb_sub).comp continuousOn_fst fun _ (hp : _ ∈ S) ↦ hp.1
      have hf2 := (hLip₂.continuousOn.mono hcb_sub).comp continuousOn_snd fun _ (hp : _ ∈ S) ↦ hp.2
      have hquad : Continuous (fun p : H × H ↦ (((k : ℝ) + 1) / 2) * ‖p.1 - p.2‖ ^ 2 +
          (1 / 2 : ℝ) * ‖p.1 - un‖ ^ 2) :=
        (continuous_const.mul ((continuous_fst.sub continuous_snd).norm.pow 2)).add
          (continuous_const.mul ((continuous_fst.sub continuous_const).norm.pow 2))
      exact (((hf1.add hf2).sub (hc1.continuous.comp continuous_fst).continuousOn).add
        hquad.continuousOn)
    have hun_cb : un ∈ Metric.closedBall un δ := Metric.mem_closedBall_self hδ.le
    choose p hpB hp_min using fun k : ℕ ↦
      ((isCompact_closedBall un δ).prod (isCompact_closedBall un δ)).exists_isMinOn
        ⟨(un, un), hun_cb, hun_cb⟩ (hΦ_cont k)
    have hdiff_bd (k : ℕ) : (1 / 2 : ℝ) * ‖(p k).1 - un‖ ^ 2 +
        (((k : ℝ) + 1) / 2) * ‖(p k).1 - (p k).2‖ ^ 2 ≤ (K₂ : ℝ) * ‖(p k).1 - (p k).2‖ := by
      have h0 := isMinOn_iff.1 (hp_min k) (un, un) ⟨hun_cb, hun_cb⟩
      rw [show Φ k (un, un) = 0 by simp [Φ, un, hx_eq]] at h0
      have h1 := EReal.coe_le_coe_iff.1 (hle _ (hr₀U (hcb_r₀ (hpB k).1)).1)
      have h2 := hLip₂.dist_le_mul (p k).1 (hcb_sub (hpB k).1) (p k).2 (hcb_sub (hpB k).2)
      rw [Real.dist_eq, dist_eq_norm] at h2; dsimp [Φ] at h0; linarith [(abs_le.1 h2).2]
    have hab_le (k : ℕ) : ‖(p k).1 - (p k).2‖ ≤ 2 * (K₂ : ℝ) * ((1 : ℝ) / ((k : ℝ) + 1)) := by
      rcases eq_or_ne ((p k).1 - (p k).2) 0 with h0 | hne
      · rw [h0, norm_zero]; positivity
      · have : 0 < ‖(p k).1 - (p k).2‖ := norm_pos_iff.2 hne
        rw [mul_one_div, le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
        nlinarith [sq_nonneg ‖(p k).1 - un‖, hdiff_bd k]
    have hau_sq (k : ℕ) : ‖(p k).1 - un‖ ^ 2 ≤ 4 * (K₂ : ℝ) ^ 2 * ((1 : ℝ) / ((k : ℝ) + 1)) := by
      have hnonneg : 0 ≤ (((k : ℝ) + 1) / 2) * ‖(p k).1 - (p k).2‖ ^ 2 := by positivity
      linarith [(le_add_of_nonneg_right hnonneg).trans
        ((hdiff_bd k).trans (mul_le_mul_of_nonneg_left (hab_le k) K₂.coe_nonneg))]
    let εt : ℝ := min (δ / 2) ((1 : ℝ) / ((n : ℝ) + 1) / 2)
    have hεt : 0 < εt := lt_min (half_pos hδ) (half_pos (inv_nat_pos n))
    have hlim_a : Tendsto (fun k : ℕ ↦ ‖(p k).1 - un‖) atTop (𝓝 0) := by
      simpa [Real.sqrt_sq (norm_nonneg _)] using (squeeze_zero (fun _ ↦ sq_nonneg _) hau_sq
        (by simpa [mul_zero] using tendsto_inv_nat.const_mul (4 * (K₂ : ℝ) ^ 2))).sqrt
    have hlim_ab : Tendsto (fun k : ℕ ↦ ‖(p k).1 - (p k).2‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) hab_le
        (by simpa [mul_zero] using tendsto_inv_nat.const_mul (2 * (K₂ : ℝ)))
    obtain ⟨k, hk_a, hk_b⟩ := ((hlim_a.eventually (Iio_mem_nhds (half_pos hεt))).and
      (hlim_ab.eventually (Iio_mem_nhds (half_pos hεt)))).exists
    let a := (p k).1; let b := (p k).2
    have ha_lt : ‖a - un‖ < εt := hk_a.trans (half_lt_self hεt)
    have hb_lt : ‖b - un‖ < εt := (norm_sub_le_norm_sub_add_norm_sub b a un).trans_lt
      (by rw [norm_sub_rev b a]; linarith [add_halves εt])
    have ha_ball : a ∈ Metric.ball un δ := Metric.mem_ball.2 <| by
      rw [dist_eq_norm]; exact ha_lt.trans_le ((min_le_left _ _).trans (half_le_self hδ.le))
    have hb_ball : b ∈ Metric.ball un δ := Metric.mem_ball.2 <| by
      rw [dist_eq_norm]; exact hb_lt.trans_le ((min_le_left _ _).trans (half_le_self hδ.le))
    let v₂ : H := ((k : ℝ) + 1) • (a - b); let v₁ : H := gradient h a - v₂ - (a - un)
    have hεt_le : εt ≤ (1 : ℝ) / ((n : ℝ) + 1) :=
      (min_le_right _ _).trans (half_le_self (inv_nat_pos n).le)
    refine ⟨a, b, v₁, v₂, by rw [dist_eq_norm]; exact ha_lt.trans_le hεt_le,
      by rw [dist_eq_norm]; exact hb_lt.trans_le hεt_le, ?_, ?_, ?_, ?_⟩
    · let ψ₁ : H → ℝ := fun z ↦
        -h z + (((k : ℝ) + 1) / 2) * ‖z - b‖ ^ 2 + (1 / 2 : ℝ) * ‖z - un‖ ^ 2
      have hdh := (hasGradientAt_iff_hasFDerivAt.1
        (hc1.differentiable one_ne_zero a).hasGradientAt).congr_fderiv (by rw [toDual_eq_innerSL])
      have hdq₁ : HasFDerivAt (fun z ↦ (((k : ℝ) + 1) / 2) * ‖z - b‖ ^ 2) (innerSL ℝ v₂) a :=
        (((hasStrictFDerivAt_norm_sq (a - b)).hasFDerivAt.comp a
          ((hasFDerivAt_id a).sub_const b)).const_mul (((k : ℝ) + 1) / 2)).congr_fderiv
          (ContinuousLinearMap.ext fun w ↦ by simp [v₂]; ring)
      have hdq₂ : HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * ‖z - un‖ ^ 2) (innerSL ℝ (a - un)) a :=
        (((hasStrictFDerivAt_norm_sq (a - un)).hasFDerivAt.comp a
          ((hasFDerivAt_id a).sub_const un)).const_mul (1 / 2)).congr_fderiv
          (ContinuousLinearMap.ext fun w ↦ by simp)
      have hdψ₁ : HasFDerivAt ψ₁ (innerSL ℝ (-v₁)) a :=
        ((hdh.neg.add hdq₁).add hdq₂).congr_fderiv <| ContinuousLinearMap.ext fun w ↦ by
          simp [v₁]; ring
      rw [mem_innerFrechetSubdiff_iff_exists_pos]
      refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
      obtain ⟨r₁, hr₁, hψ₁_b⟩ := Metric.mem_nhds_iff.1
        (Filter.inter_mem (Metric.isOpen_ball.mem_nhds ha_ball) (hdψ₁.isLittleO.bound hε))
      refine ⟨r₁, hr₁, fun z hz ↦ ?_⟩; rw [EReal.toReal_coe, EReal.coe_le_coe_iff]
      obtain ⟨hz_δ, hz_err⟩ := hψ₁_b (Metric.mem_ball.2 (by rwa [dist_eq_norm]))
      have hz_err' : ‖ψ₁ z - ψ₁ a - (innerSL ℝ (-v₁)) (z - a)‖ ≤ ε * ‖z - a‖ := hz_err
      have hmin_z := isMinOn_iff.1 (hp_min k) (z, b) ⟨Metric.ball_subset_closedBall hz_δ, (hpB k).2⟩
      rw [Real.norm_eq_abs, innerSL_apply_apply, inner_neg_left] at hz_err'
      dsimp [Φ, ψ₁, a, b] at hmin_z hz_err'; linarith [(abs_le.1 hz_err').2]
    · refine penalty_frechetSubdiff (by positivity) hb_ball fun z hz ↦ ?_
      have hmin_z := isMinOn_iff.1 (hp_min k) (a, z) ⟨(hpB k).1, hz⟩; dsimp [Φ, a, b] at hmin_z
      linarith
    · have hgd : dist (gradient h a) (gradient h un) < (1 : ℝ) / ((n : ℝ) + 1) / 2 :=
        Metric.mem_ball.1 (hr₀U (hcb_r₀ (Metric.ball_subset_closedBall ha_ball))).2
      rw [hgrad_un, dist_eq_norm] at hgd
      rw [dist_eq_norm, show v₁ + v₂ - dn = (gradient h a - dn) - (a - un) by dsimp [v₁]; abel]
      linarith [norm_sub_le (gradient h a - dn) (a - un), add_halves ((1 : ℝ) / ((n : ℝ) + 1)),
        show εt ≤ (1 : ℝ) / ((n : ℝ) + 1) / 2 from min_le_right _ _]
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left (hab_le k) (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
      rwa [show ((k : ℝ) + 1) * (2 * (K₂ : ℝ) * ((1 : ℝ) / ((k : ℝ) + 1))) = 2 * (K₂ : ℝ) by
        field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]] at h1
  choose an bn v₁n v₂n ha_u hb_u hv₁ hv₂ hsum_d hv₂_bd using hstep
  have ha_lim := tendsto_of_dist_lt_one_div ha_u (hu.comp (tendsto_add_atTop_nat N))
  have hb_lim := tendsto_of_dist_lt_one_div hb_u (hu.comp (tendsto_add_atTop_nat N))
  have hsum_lim := tendsto_of_dist_lt_one_div hsum_d (hd.comp (tendsto_add_atTop_nat N))
  obtain ⟨w₂, _, φ, hφ, hw₂_lim⟩ := (isCompact_closedBall (0 : H) (2 * (K₂ : ℝ))).tendsto_subseq
    fun n ↦ by simpa [dist_zero_right] using hv₂_bd n
  let w₁ : H := g - w₂
  have hw₁_lim : Tendsto (fun k ↦ v₁n (φ k)) atTop (𝓝 w₁) := by
    simpa [w₁] using (hsum_lim.comp hφ.tendsto_atTop).sub hw₂_lim
  have hval₁ : Tendsto (fun k ↦ ((f₁ (an (φ k)) : EReal)).toReal) atTop
      (𝓝 ((f₁ x : EReal).toReal)) := by
    simpa only [EReal.toReal_coe, Function.comp_def] using
      hf₁.continuousAt.tendsto.comp (ha_lim.comp hφ.tendsto_atTop)
  have hval₂ : Tendsto (fun k ↦ ((f₂ (bn (φ k)) : EReal)).toReal) atTop
      (𝓝 ((f₂ x : EReal).toReal)) := by
    simpa only [EReal.toReal_coe, Function.comp_def] using
      hf₂.continuousAt.tendsto.comp (hb_lim.comp hφ.tendsto_atTop)
  exact ⟨w₁, mem_innerLimitingSubdiff_iff_exists_seq.2
      ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, an ∘ φ, v₁n ∘ φ, fun k ↦ hv₁ (φ k),
        ha_lim.comp hφ.tendsto_atTop, hval₁, hw₁_lim⟩,
    w₂, mem_innerLimitingSubdiff_iff_exists_seq.2
      ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, bn ∘ φ, v₂n ∘ φ, fun k ↦ hv₂ (φ k),
        hb_lim.comp hφ.tendsto_atTop, hval₂, hw₂_lim⟩, by simp [w₁]⟩
/-- **Finite-dimensional limiting subdifferential chain rule** for `f ∘ G` with `f` locally
Lipschitz at `G x` and `HasStrictFDerivAt G L x`. -/
theorem innerLimitingSubdiff_comp_subset_of_hasStrictFDerivAt {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {f : H₂ → ℝ} {G : H₁ → H₂} {L : H₁ →L[ℝ] H₂} {x : H₁}
    (hf : IsLocallyLipschitzAt f (G x)) (hG : HasStrictFDerivAt G L x) :
    innerLimitingSubdiff (fun z ↦ (f (G z) : EReal)) x ⊆
      ContinuousLinearMap.adjoint L '' innerLimitingSubdiff (fun y ↦ (f y : EReal)) (G x) := by
  obtain ⟨Kf, Uf, hUf, hlf⟩ := locallyLipschitzAt_iff_isLocallyLipschitzAt.2 hf
  obtain ⟨Rf, hRf, hRf_sub⟩ := Metric.mem_nhds_iff.1 hUf
  have hLipf := hlf.mono hRf_sub
  intro g hg; rw [mem_innerLimitingSubdiff_iff_exists_seq] at hg
  rcases hg with ⟨_, _, u, d, hmem, hu, _, hd⟩
  have hGu : Tendsto (fun n ↦ G (u n)) atTop (𝓝 (G x)) := hG.continuousAt.tendsto.comp hu
  have hstep (m : ℕ) : ∃ b v : H₂, dist b (G x) < 3 * ((1 : ℝ) / ((m : ℝ) + 1)) ∧
      v ∈ innerFrechetSubdiff (fun y ↦ (f y : EReal)) b ∧ ‖v‖ ≤ 2 * (Kf : ℝ) ∧
      dist (ContinuousLinearMap.adjoint L v) g <
        (2 * (1 + (Kf : ℝ)) + 2) * ((1 : ℝ) / ((m : ℝ) + 1)) := by
    let εm : ℝ := (1 : ℝ) / ((m : ℝ) + 1); have hεm : 0 < εm := inv_nat_pos m
    obtain ⟨rs, hrs, hstrict_b⟩ := Metric.mem_nhds_iff.1 (hG.isLittleO.bound hεm)
    obtain ⟨idx, ⟨hidx_u, hidx_Gu⟩, hidx_d⟩ :=
      (((hu.eventually (Metric.ball_mem_nhds x (lt_min (half_pos hrs) hεm))).and
        (hGu.eventually (Metric.ball_mem_nhds (G x) (lt_min (half_pos hRf) hεm)))).and
        (hd.eventually (Metric.ball_mem_nhds g hεm))).exists
    let um := u idx; let dm := d idx
    obtain ⟨δf, hδf, hfre⟩ :=
      (mem_innerFrechetSubdiff_iff_exists_pos.1 (hmem idx)).2.2 εm hεm
    let r₁ : ℝ := Rf / 4; have hr₁ : 0 < r₁ := by positivity
    let δ : ℝ := min (min (rs / 2) (δf / 2))
      (min (r₁ / (‖L‖ + 1 + εm)) (εm / (2 * (‖L‖ + 1))))
    have hδ : 0 < δ := lt_min (lt_min (half_pos hrs) (half_pos hδf))
      (lt_min (div_pos hr₁ (by positivity)) (div_pos hεm (by positivity)))
    have hum_rs : dist um x < rs / 2 := (Metric.mem_ball.1 hidx_u).trans_le (min_le_left _ _)
    have hGum_Rf : dist (G um) (G x) < Rf / 2 :=
      (Metric.mem_ball.1 hidx_Gu).trans_le (min_le_left _ _)
    have hGum_ε : dist (G um) (G x) < εm :=
      (Metric.mem_ball.1 hidx_Gu).trans_le (min_le_right _ _)
    have hdm_ε : dist dm g < εm := Metric.mem_ball.1 hidx_d
    let η : ℝ := (1 + (Kf : ℝ)) * εm; have hη : 0 < η := by positivity
    have hL_bd : ∀ z ∈ Metric.closedBall um δ, ‖L (z - um)‖ ≤ r₁ := fun z hz ↦ by
      have hzu : ‖z - um‖ ≤ δ := by simpa [dist_eq_norm] using Metric.mem_closedBall.1 hz
      calc ‖L (z - um)‖ ≤ (‖L‖ + 1 + εm) * δ := (L.le_opNorm _).trans
            ((mul_le_mul_of_nonneg_left hzu (norm_nonneg L)).trans
              (mul_le_mul_of_nonneg_right (by linarith) hδ.le))
        _ ≤ (‖L‖ + 1 + εm) * (r₁ / (‖L‖ + 1 + εm)) :=
            mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (by positivity)
        _ = r₁ := mul_div_cancel₀ _ (by positivity)
    have hlin_lb : ∀ z ∈ Metric.closedBall um δ,
        f (G um) + ⟪dm, z - um⟫_ℝ - η * ‖z - um‖ ≤ f (G um + L (z - um)) :=
      fun z hz ↦ by
        have hzu_le : ‖z - um‖ ≤ δ := by simpa [dist_eq_norm] using Metric.mem_closedBall.1 hz
        have hzu_δf : ‖z - um‖ < δf := hzu_le.trans_lt
          (((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδf))
        have hfre_z : f (G um) + ⟪dm, z - um⟫_ℝ - εm * ‖z - um‖ ≤ f (G z) := by
          have h1 := hfre z hzu_δf; rwa [EReal.toReal_coe, EReal.coe_le_coe_iff] at h1
        have hz_rs : (z, um) ∈ Metric.ball (x, x) rs :=
          Metric.mem_ball.2 <| Prod.dist_eq.trans_lt <|
            max_lt ((dist_triangle z um x).trans_lt ((add_lt_add_of_le_of_lt
              (by simpa [dist_eq_norm] using
                hzu_le.trans ((min_le_left _ _).trans (min_le_left _ _)))
              hum_rs).trans_eq (add_halves rs))) (hum_rs.trans (half_lt_self hrs))
        have hG_err : ‖G z - G um - L (z - um)‖ ≤ εm * ‖z - um‖ := hstrict_b hz_rs
        have hδ_r₁ : (‖L‖ + 1 + εm) * δ ≤ r₁ :=
          (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _))
            (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
        have hGz_lt : ‖G z - G um‖ < Rf / 2 := by
          have h1 : ‖G z - G um‖ ≤ ‖G z - G um - L (z - um)‖ + ‖L (z - um)‖ := by
            simpa [sub_add_cancel] using norm_add_le (G z - G um - L (z - um)) (L (z - um))
          have h2 : ‖G z - G um - L (z - um)‖ + ‖L (z - um)‖ ≤
              (‖L‖ + 1 + εm) * δ := by nlinarith [L.le_opNorm (z - um), hzu_le, norm_nonneg L]
          exact (h1.trans (h2.trans hδ_r₁)).trans_lt (by dsimp [r₁]; linarith)
        have hGz_B : G z ∈ Metric.ball (G x) Rf := Metric.mem_ball.2 <| by
          linarith [dist_triangle (G z) (G um) (G x), show dist (G z) (G um) < Rf / 2 by
            rwa [dist_eq_norm], hGum_Rf]
        have hGL_B : G um + L (z - um) ∈ Metric.ball (G x) Rf := Metric.mem_ball.2 <| by
          have hd1 : dist (G um + L (z - um)) (G um) < Rf / 2 := by
            rw [dist_eq_norm, add_sub_cancel_left]
            exact (hL_bd z hz).trans_lt (by dsimp [r₁]; linarith)
          linarith [dist_triangle (G um + L (z - um)) (G um) (G x), hd1, hGum_Rf]
        have hlip_z := hLipf.dist_le_mul (G z) hGz_B (G um + L (z - um)) hGL_B
        rw [Real.dist_eq, dist_eq_norm, show G z - (G um + L (z - um)) =
          G z - G um - L (z - um) by abel] at hlip_z
        have hlip_le : f (G z) - f (G um + L (z - um)) ≤ (Kf : ℝ) * (εm * ‖z - um‖) :=
          ((abs_le.1 hlip_z).2).trans (mul_le_mul_of_nonneg_left hG_err Kf.coe_nonneg)
        dsimp [η]; linarith
    let β : ℝ := min 1 ((η * δ) / (3 * (η + 1)))
    have hβ : 0 < β := lt_min zero_lt_one (div_pos (mul_pos hη hδ) (by positivity))
    let θ : H₁ → ℝ := fun z ↦ Real.sqrt (‖z - um‖ ^ 2 + β ^ 2)
    have hcb_f : Metric.closedBall (G um) (2 * r₁) ⊆ Metric.ball (G x) Rf := fun y hy ↦
      Metric.mem_ball.2 <| by
        have hy' : dist y (G um) ≤ Rf / 2 := by
          simpa [r₁, show (2 : ℝ) * (Rf / 4) = Rf / 2 by ring] using Metric.mem_closedBall.1 hy
        linarith [dist_triangle y (G um) (G x), hGum_Rf]
    let S : Set (H₁ × H₂) := Metric.closedBall um δ ×ˢ Metric.closedBall (G um) (2 * r₁)
    let Ψ : ℕ → H₁ × H₂ → ℝ := fun k p ↦
      (f p.2 + (-⟪dm, p.1 - um⟫_ℝ + 2 * η * θ p.1)) +
        ((((k : ℝ) + 1) / 2) * ‖G um + L (p.1 - um) - p.2‖ ^ 2 +
          (1 / 2 : ℝ) * ‖p.1 - um‖ ^ 2)
    have hΨ_cont (k : ℕ) : ContinuousOn (Ψ k) S := by
      have hc1 := (hLipf.continuousOn.mono hcb_f).comp continuousOn_snd (fun _ (hp : _ ∈ S) ↦ hp.2)
      have hc2 : Continuous (fun p : H₁ × H₂ ↦ -⟪dm, p.1 - um⟫_ℝ + 2 * η * θ p.1) :=
        ((continuous_const.inner (continuous_fst.sub continuous_const)).neg).add
          (continuous_const.mul ((((continuous_fst.sub continuous_const).norm.pow 2).add
            continuous_const).sqrt))
      have hc3 : Continuous (fun p : H₁ × H₂ ↦
          (((k : ℝ) + 1) / 2) * ‖G um + L (p.1 - um) - p.2‖ ^ 2 +
            (1 / 2 : ℝ) * ‖p.1 - um‖ ^ 2) :=
        (continuous_const.mul (((continuous_const.add (L.continuous.comp
          (continuous_fst.sub continuous_const))).sub continuous_snd).norm.pow 2)).add
          (continuous_const.mul ((continuous_fst.sub continuous_const).norm.pow 2))
      exact (hc1.add hc2.continuousOn).add hc3.continuousOn
    choose p hpS hp_min using fun k : ℕ ↦
      ((isCompact_closedBall um δ).prod (isCompact_closedBall (G um) (2 * r₁))).exists_isMinOn
        ⟨(um, G um), Metric.mem_closedBall_self hδ.le,
          Metric.mem_closedBall_self (by positivity)⟩ (hΨ_cont k)
    have hGL_mem_cb : ∀ z ∈ Metric.closedBall um δ,
        G um + L (z - um) ∈ Metric.closedBall (G um) (2 * r₁) := fun z hz ↦
      Metric.mem_closedBall.2 <| by rw [dist_eq_norm, add_sub_cancel_left]; linarith [hL_bd z hz]
    have hgap_le (k : ℕ) : ‖G um + L ((p k).1 - um) - (p k).2‖ ≤
        2 * (Kf : ℝ) * ((1 : ℝ) / ((k : ℝ) + 1)) := by
      have hGL_cb := hGL_mem_cb (p k).1 (hpS k).1
      have h_at_GL := isMinOn_iff.1 (hp_min k) ((p k).1, G um + L ((p k).1 - um))
        ⟨(hpS k).1, hGL_cb⟩
      have hlip_y := hLipf.dist_le_mul (G um + L ((p k).1 - um)) (hcb_f hGL_cb)
        (p k).2 (hcb_f (hpS k).2)
      rw [Real.dist_eq, dist_eq_norm] at hlip_y
      dsimp [Ψ] at h_at_GL; rw [sub_self, norm_zero] at h_at_GL
      rcases eq_or_ne (G um + L ((p k).1 - um) - (p k).2) 0 with h0 | hne
      · rw [h0, norm_zero]; positivity
      · have hpos : 0 < ‖G um + L ((p k).1 - um) - (p k).2‖ := norm_pos_iff.2 hne
        rw [mul_one_div, le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
        nlinarith [(abs_le.1 hlip_y).2]
    have hgap_lim :
        Tendsto (fun k : ℕ ↦ ‖G um + L ((p k).1 - um) - (p k).2‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) hgap_le
        (by simpa [mul_zero] using tendsto_inv_nat.const_mul (2 * (Kf : ℝ)))
    have hKgap_lim : Tendsto (fun k : ℕ ↦ (Kf : ℝ) * ‖G um + L ((p k).1 - um) - (p k).2‖)
        atTop (𝓝 0) := by simpa [mul_zero] using hgap_lim.const_mul (Kf : ℝ)
    obtain ⟨k, hk_gap, hk_Kgap⟩ :=
      ((hgap_lim.eventually (Iio_mem_nhds (lt_min hr₁ hεm))).and
        (hKgap_lim.eventually (Iio_mem_nhds (mul_pos hη hβ)))).exists
    let a := (p k).1; let b := (p k).2
    have hGumb_le : ‖G um - b‖ ≤ ‖L (a - um)‖ + ‖G um + L (a - um) - b‖ := by
      have h := norm_sub_le (G um + L (a - um) - b) (L (a - um))
      rw [show (G um + L (a - um) - b) - L (a - um) = G um - b by abel] at h; linarith
    have hb_in : b ∈ Metric.ball (G um) (2 * r₁) := Metric.mem_ball.2 <| by
      rw [dist_eq_norm, norm_sub_rev]
      linarith [hGumb_le, hL_bd a (hpS k).1, hk_gap.trans_le (min_le_left _ _)]
    have ha_in : ‖a - um‖ < δ := by
      have h0 := isMinOn_iff.1 (hp_min k) (um, G um)
        ⟨Metric.mem_closedBall_self hδ.le, Metric.mem_closedBall_self (by positivity)⟩
      have hθ0 : θ um = β := by simp [θ, Real.sqrt_sq hβ.le]
      have hθ_ge : ‖a - um‖ ≤ θ a := (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
        (Real.sqrt_le_sqrt (by linarith [sq_nonneg β]))
      have hlb := hlin_lb a (hpS k).1; have hGL_cb := hGL_mem_cb a (hpS k).1
      have hlip_ab := hLipf.dist_le_mul (G um + L (a - um)) (hcb_f hGL_cb) b (hcb_f (hpS k).2)
      rw [Real.dist_eq, dist_eq_norm] at hlip_ab
      change Ψ k (a, b) ≤ Ψ k (um, G um) at h0
      dsimp [Ψ] at h0; rw [sub_self, inner_zero_right, map_zero, add_zero, sub_self,
        norm_zero, hθ0] at h0
      have hKgap' : (Kf : ℝ) * ‖G um + L (a - um) - b‖ < η * β := hk_Kgap
      have hpen : 0 ≤ (((k : ℝ) + 1) / 2) * ‖G um + L (a - um) - b‖ ^ 2 +
          (1 / 2 : ℝ) * ‖a - um‖ ^ 2 := by positivity
      rw [norm_zero] at h0
      have hle : ‖a - um‖ ≤ 3 * β := (mul_le_mul_iff_left₀ hη).1 (by
        have hθ_mul : η * ‖a - um‖ ≤ η * θ a := mul_le_mul_of_nonneg_left hθ_ge hη.le
        linarith [(abs_le.1 hlip_ab).2, hKgap', hpen, h0, hlb, hθ_mul])
      refine hle.trans_lt (calc
        3 * β ≤ 3 * ((η * δ) / (3 * (η + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = δ * (η / (η + 1)) := by field_simp [show η + 1 ≠ 0 by positivity]
        _ < δ := mul_lt_of_lt_one_right hδ ((div_lt_one (by positivity)).2 (by linarith)))
    let v : H₂ := ((k : ℝ) + 1) • (G um + L (a - um) - b)
    have hδ_ε : δ ≤ εm / (2 * (‖L‖ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have ha_ε : ‖a - um‖ < εm := ha_in.trans_le (hδ_ε.trans (div_le_self hεm.le
      (by linarith [norm_nonneg L])))
    have hLa_ε : ‖L (a - um)‖ < εm := calc
      ‖L (a - um)‖ ≤ (‖L‖ + 1) * ‖a - um‖ :=
        (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
      _ < (‖L‖ + 1) * (εm / (2 * (‖L‖ + 1))) :=
        mul_lt_mul_of_pos_left (ha_in.trans_le hδ_ε) (by positivity)
      _ = εm / 2 := by field_simp [show ‖L‖ + 1 ≠ 0 by positivity]
      _ < εm := half_lt_self hεm
    refine ⟨b, v, ?_, ?_, ?_, ?_⟩
    · have hbu : dist b (G um) < 2 * εm := by
        rw [dist_eq_norm, norm_sub_rev]; linarith [hGumb_le, hk_gap.trans_le (min_le_right _ _)]
      linarith [dist_triangle b (G um) (G x)]
    · refine penalty_frechetSubdiff (by positivity) hb_in fun y hy ↦ ?_
      have hmin_y := isMinOn_iff.1 (hp_min k) (a, y) ⟨(hpS k).1, hy⟩
      dsimp [Ψ, a, b] at hmin_y; linarith
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left (hgap_le k) (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
      rwa [show ((k : ℝ) + 1) * (2 * (Kf : ℝ) * ((1 : ℝ) / ((k : ℝ) + 1))) =
        2 * (Kf : ℝ) by field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]] at h1
    · let gθ : H₁ := (θ a)⁻¹ • (a - um)
      let ψa : H₁ → ℝ := fun z ↦ f b - ⟪dm, z - um⟫_ℝ + 2 * η * θ z +
        (((k : ℝ) + 1) / 2) * ‖G um + L (z - um) - b‖ ^ 2 + (1 / 2 : ℝ) * ‖z - um‖ ^ 2
      have ha_loc : IsLocalMin ψa a := IsMinOn.isLocalMin (s := Metric.closedBall um δ)
        (fun z hz ↦ by
          have h := isMinOn_iff.1 (hp_min k) (z, b) ⟨hz, (hpS k).2⟩
          dsimp [Ψ, ψa, a, b] at h ⊢; linarith)
        (Metric.closedBall_mem_nhds_of_mem (Metric.mem_ball.2 (by rwa [dist_eq_norm])))
      have hd_lin : HasFDerivAt (fun z ↦ f b - ⟪dm, z - um⟫_ℝ) (-(innerSL ℝ dm)) a :=
        (((hasFDerivAt_const (f b) a).sub
          ((innerSL ℝ dm).hasFDerivAt.comp a ((hasFDerivAt_id a).sub_const um)))).congr_fderiv
          (ContinuousLinearMap.ext fun w ↦ by simp)
      have hd_gap : HasFDerivAt (fun z ↦ (((k : ℝ) + 1) / 2) * ‖G um + L (z - um) - b‖ ^ 2)
          (innerSL ℝ (ContinuousLinearMap.adjoint L v)) a := by
        have h1 := (((hasStrictFDerivAt_norm_sq (G um + L (a - um) - b)).hasFDerivAt.comp a
          (((hasFDerivAt_const (G um) a).add (L.hasFDerivAt.comp a
            ((hasFDerivAt_id a).sub_const um))).sub_const b)).const_mul (((k : ℝ) + 1) / 2))
        refine h1.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply,
          innerSL_apply_apply, zero_add, smul_eq_mul, v]
        rw [ContinuousLinearMap.adjoint_inner_left, real_inner_smul_left]; ring
      have hd_reg : HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * ‖z - um‖ ^ 2) (innerSL ℝ (a - um)) a :=
        (((hasStrictFDerivAt_norm_sq (a - um)).hasFDerivAt.comp a
          ((hasFDerivAt_id a).sub_const um)).const_mul (1 / 2)).congr_fderiv
          (ContinuousLinearMap.ext fun w ↦ by simp)
      have hd_ψa : HasFDerivAt ψa
          (innerSL ℝ (-dm + (2 * η) • gθ + ContinuousLinearMap.adjoint L v + (a - um))) a :=
        (((hd_lin.add ((hasFDerivAt_hyperboloid hβ).const_mul (2 * η))).add hd_gap).add
          hd_reg).congr_fderiv (ContinuousLinearMap.ext fun w ↦ by simp [gθ, θ])
      have hzero : -dm + (2 * η) • gθ + ContinuousLinearMap.adjoint L v + (a - um) = 0 :=
        innerSL_injective (by rw [map_zero, ← hd_ψa.fderiv]; exact ha_loc.fderiv_eq_zero)
      have hLv_eq : ContinuousLinearMap.adjoint L v - g =
          (dm - g) - (2 * η) • gθ - (a - um) := by
        have : ContinuousLinearMap.adjoint L v = dm - (2 * η) • gθ - (a - um) := by
          rw [← sub_eq_zero]; convert hzero using 1; abel
        rw [this]; abel
      have hgθ_le : ‖(2 * η) • gθ‖ ≤ 2 * η := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (norm_hyperboloid_grad_le_one hβ)
      rw [dist_eq_norm, hLv_eq]; rw [dist_eq_norm] at hdm_ε; dsimp [η] at hgθ_le
      linarith [norm_sub_le ((dm - g) - (2 * η) • gθ) (a - um),
        norm_sub_le (dm - g) ((2 * η) • gθ)]
  choose bm vm hbm_Gx hvm_fre hvm_bd hLvm_g using hstep
  have hbm_lim := tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ (hbm_Gx m).le)
      (by simpa [mul_zero] using tendsto_inv_nat.const_mul 3)
  have hLvm_lim := tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ (hLvm_g m).le)
      (by simpa [mul_zero] using tendsto_inv_nat.const_mul (2 * (1 + (Kf : ℝ)) + 2))
  obtain ⟨v₀, _, φ, hφ, hv₀_lim⟩ :=
    (isCompact_closedBall (0 : H₂) (2 * (Kf : ℝ))).tendsto_subseq
      fun m ↦ by simpa [dist_zero_right] using hvm_bd m
  have hg_eq : ContinuousLinearMap.adjoint L v₀ = g := tendsto_nhds_unique
    ((((ContinuousLinearMap.adjoint L).continuous.tendsto v₀).comp hv₀_lim))
    (hLvm_lim.comp hφ.tendsto_atTop)
  have hval : Tendsto (fun k ↦ ((f (bm (φ k)) : EReal)).toReal) atTop
      (𝓝 ((f (G x) : EReal).toReal)) := by
    simpa only [EReal.toReal_coe, Function.comp_def] using
      hf.continuousAt.tendsto.comp (hbm_lim.comp hφ.tendsto_atTop)
  exact ⟨v₀, mem_innerLimitingSubdiff_iff_exists_seq.2
    ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, bm ∘ φ, vm ∘ φ, fun k ↦ hvm_fre (φ k),
      hbm_lim.comp hφ.tendsto_atTop, hval, hv₀_lim⟩, hg_eq⟩
/-- **Exact diffeomorphism chain rule for `innerLimitingSubdiff`** when `HasStrictFDerivAt G L x`
and `L : H₁ →L[ℝ] H₂` is bijective. -/
theorem innerLimitingSubdiff_comp_eq_of_diffeo {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {f : H₂ → ℝ} {G : H₁ → H₂} {L : H₁ →L[ℝ] H₂} {x : H₁}
    (hf : IsLocallyLipschitzAt f (G x)) (hG : HasStrictFDerivAt G L x)
    (hbij : Function.Bijective L) :
    innerLimitingSubdiff (fun z ↦ (f (G z) : EReal)) x =
      ContinuousLinearMap.adjoint L '' innerLimitingSubdiff (fun y ↦ (f y : EReal)) (G x) := by
  refine Subset.antisymm (innerLimitingSubdiff_comp_subset_of_hasStrictFDerivAt hf hG) ?_
  rintro _ ⟨v, hv, rfl⟩
  let e : H₁ ≃L[ℝ] H₂ :=
    (LinearEquiv.ofBijective L.toLinearMap hbij).toContinuousLinearEquiv
  have heL : (e : H₁ →L[ℝ] H₂) = L := by ext u; rfl
  have hGe : HasStrictFDerivAt G (e : H₁ →L[ℝ] H₂) x := heL ▸ hG
  have hinv := hGe.to_localInverse
  have hcomp_lip : IsLocallyLipschitzAt (f ∘ G) (hGe.localInverse G e x (G x)) := by
    rw [hGe.localInverse_apply_image]
    exact locallyLipschitzAt_iff_isLocallyLipschitzAt.1
      ((locallyLipschitzAt_iff_isLocallyLipschitzAt.2 hf).comp hG.locallyLipschitzAt)
  have hev : (fun y ↦ (f y : EReal)) =ᶠ[𝓝 (G x)]
      fun y ↦ ((f ∘ G) (hGe.localInverse G e x y) : EReal) :=
    hGe.eventually_right_inverse.mono fun y hy ↦ by simp [hy]
  rw [innerLimitingSubdiff_congr_nhds hev] at hv
  obtain ⟨w, hw, hvw⟩ := innerLimitingSubdiff_comp_subset_of_hasStrictFDerivAt hcomp_lip hinv hv
  rw [hGe.localInverse_apply_image] at hw
  have hadj : ContinuousLinearMap.adjoint L
      (ContinuousLinearMap.adjoint (e.symm : H₂ →L[ℝ] H₁) w) = w :=
    ext_inner_right ℝ fun u ↦ by
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left, ← heL]
      change ⟪w, e.symm (e u)⟫_ℝ = ⟪w, u⟫_ℝ; rw [e.symm_apply_apply]
  exact (hvw ▸ hadj) ▸ hw
/-- **Coderivative scalarization** (Paper eq. `(coder:sub)`): for single-valued locally Lipschitz
`F : H₁ → H₂` between finite-dimensional inner product spaces,
`innerLimitingCoderivative (fun z ↦ {F z}) x (F x) d =
  innerLimitingSubdiff (fun z ↦ (⟪d, F z⟫ : EReal)) x`. -/
theorem innerLimitingCoderivative_singleton_eq_innerLimitingSubdiff_inner {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {F : H₁ → H₂} {x : H₁} (hF : LocallyLipschitzAt F x) (d : H₂) :
    innerLimitingCoderivative (fun z ↦ {F z}) x (F x) d =
      innerLimitingSubdiff (fun z ↦ (⟪d, F z⟫_ℝ : EReal)) x := by
  obtain ⟨K, R, hR, hLip⟩ := hF.exists_ball_lipschitzOnWith
  refine Subset.antisymm (fun u hu ↦ ?_) (fun u hu ↦ ?_)
  · rw [mem_innerLimitingCoderivative_iff_exists_seq] at hu
    rcases hu with ⟨xn, un, yn, dn, hmem, hxn, _, hdn, hun⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hxn.eventually (Metric.ball_mem_nhds x (half_pos hR)))
    have hstep (n : ℕ) : ∃ zn wn : H₁, dist zn (xn (n + N)) < (1 : ℝ) / ((n : ℝ) + 1) ∧
        wn ∈ innerFrechetSubdiff (fun z ↦ (⟪d, F z⟫_ℝ : EReal)) zn ∧
        ‖wn - un (n + N)‖ ≤ 2 * ((1 + (K : ℝ)) * ((1 : ℝ) / ((n : ℝ) + 1)) +
          (K : ℝ) * ‖dn (n + N) - d‖) := by
      let x₀ := xn (n + N); let u₀ := un (n + N); let d₀ := dn (n + N)
      have hx₀ : x₀ ∈ Metric.ball x (R / 2) := hN (n + N) (Nat.le_add_left N n)
      have hm₀ := hmem (n + N); have hy₀ : yn (n + N) = F x₀ := hm₀.1
      rw [hy₀, mem_innerRegularCoderivative_iff, mem_regularCoderivative_iff,
        mem_frechetNormalCone_iff_exists_pos] at hm₀
      let εn : ℝ := (1 : ℝ) / ((n : ℝ) + 1); have hεn : 0 < εn := inv_nat_pos n
      obtain ⟨δ₁, hδ₁, hball⟩ := hm₀.2 εn hεn
      let r₀ : ℝ := min (min (R / 4) εn) (δ₁ / (2 * (1 + (K : ℝ))))
      have hr₀ : 0 < r₀ := lt_min (lt_min (by positivity) hεn) (div_pos hδ₁ (by positivity))
      have hcb_R : Metric.closedBall x₀ r₀ ⊆ Metric.ball x R := fun z hz ↦
        Metric.mem_ball.2 <| by
          linarith [dist_triangle z x₀ x, Metric.mem_ball.1 hx₀,
            (Metric.mem_closedBall.1 hz).trans ((min_le_left _ _).trans (min_le_left _ _))]
      let η : ℝ := (1 + (K : ℝ)) * εn + (K : ℝ) * ‖d₀ - d‖
      have hη : 0 < η := by positivity
      have hcont : ContinuousOn (fun z ↦ ⟪d, F z⟫_ℝ) (Metric.closedBall x₀ r₀) :=
        continuousOn_const.inner (hLip.continuousOn.mono hcb_R)
      have hineq : ∀ z ∈ Metric.closedBall x₀ r₀,
          ⟪d, F x₀⟫_ℝ + ⟪u₀, z - x₀⟫_ℝ - η * ‖z - x₀‖ ≤
            ⟪d, F z⟫_ℝ := fun z hz ↦ by
        have hzx : ‖z - x₀‖ ≤ r₀ := by
          simpa [dist_eq_norm] using Metric.mem_closedBall.1 hz
        have hFz : ‖F z - F x₀‖ ≤ (K : ℝ) * ‖z - x₀‖ := by
          simpa [dist_eq_norm] using hLip.dist_le_mul z (hcb_R hz) x₀
            (hcb_R (Metric.mem_closedBall_self hr₀.le))
        have hprod_le : ‖(z, F z) - (x₀, F x₀)‖ ≤ (1 + (K : ℝ)) * ‖z - x₀‖ := by
          rw [Prod.norm_def]
          exact max_le (le_mul_of_one_le_left (norm_nonneg _) (by linarith [K.coe_nonneg]))
            (hFz.trans (by nlinarith [norm_nonneg (z - x₀)]))
        have hprod_lt : ‖(z, F z) - (x₀, F x₀)‖ < δ₁ := hprod_le.trans_lt (calc
          (1 + (K : ℝ)) * ‖z - x₀‖ ≤
              (1 + (K : ℝ)) * (δ₁ / (2 * (1 + (K : ℝ)))) :=
            mul_le_mul_of_nonneg_left (hzx.trans (min_le_right _ _)) (by positivity)
          _ = δ₁ / 2 := by field_simp [show 1 + (K : ℝ) ≠ 0 by positivity]
          _ < δ₁ := half_lt_self hδ₁)
        have hc := hball (z, F z) rfl hprod_lt
        change ⟪u₀, z - x₀⟫_ℝ - ⟪d₀, F z - F x₀⟫_ℝ ≤
          εn * ‖(z, F z) - (x₀, F x₀)‖ at hc
        have hd_err := (real_inner_le_norm (d₀ - d) (F z - F x₀)).trans
          (mul_le_mul_of_nonneg_left hFz (norm_nonneg _))
        have hsplit : ⟪d₀, F z - F x₀⟫_ℝ =
            (⟪d, F z⟫_ℝ - ⟪d, F x₀⟫_ℝ) + ⟪d₀ - d, F z - F x₀⟫_ℝ := by
          nth_rw 1 [show d₀ = d + (d₀ - d) by abel]; rw [inner_add_left, inner_sub_right]
        dsimp [η]; linarith [mul_le_mul_of_nonneg_left hprod_le hεn.le]
      obtain ⟨zn, wn, hzn, hwn, hwn_bd⟩ :=
        innerFrechetSubdiff_of_eps_frechet hr₀ hη hcont hineq
      exact ⟨zn, wn, by
        rw [dist_eq_norm]; exact hzn.trans_le ((min_le_left _ _).trans (min_le_right _ _)),
        hwn, hwn_bd⟩
    choose zn wn hzn hwn hwn_bd using hstep
    have hzn_lim := tendsto_of_dist_lt_one_div hzn (hxn.comp (tendsto_add_atTop_nat N))
    have hwn_u : Tendsto (fun n ↦ ‖wn n - un (n + N)‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hwn_bd ?_
      have h1 : Tendsto (fun n : ℕ ↦ (1 + (K : ℝ)) * ((1 : ℝ) / ((n : ℝ) + 1)))
          atTop (𝓝 0) := by
        simpa only [mul_zero] using tendsto_inv_nat.const_mul (1 + (K : ℝ))
      have hdn0 : Tendsto (fun n : ℕ ↦ dn (n + N) - d) atTop (𝓝 0) := by
        simpa [sub_self] using (hdn.comp (tendsto_add_atTop_nat N)).sub_const d
      have h2 : Tendsto (fun n : ℕ ↦ (K : ℝ) * ‖dn (n + N) - d‖) atTop (𝓝 0) := by
        simpa only [norm_zero, mul_zero] using hdn0.norm.const_mul (K : ℝ)
      simpa using (h1.add h2).const_mul 2
    have hwn_lim : Tendsto wn atTop (𝓝 u) := by
      simpa using (tendsto_zero_iff_norm_tendsto_zero.2 hwn_u).add
        (hun.comp (tendsto_add_atTop_nat N))
    have hval : Tendsto (fun n ↦ ((⟪d, F (zn n)⟫_ℝ : EReal)).toReal) atTop
        (𝓝 ((⟪d, F x⟫_ℝ : EReal).toReal)) := by
      simpa only [EReal.toReal_coe, Function.comp_def, innerSL_apply_apply] using
        ((innerSL ℝ d).continuous.tendsto (F x)).comp (hF.continuousAt.tendsto.comp hzn_lim)
    exact mem_innerLimitingSubdiff_iff_exists_seq.2
      ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, zn, wn, hwn, hzn_lim, hval, hwn_lim⟩
  · rw [mem_innerLimitingSubdiff_iff_exists_seq] at hu
    rcases hu with ⟨_, _, zn, wn, hwn, hzn, _, hwn_lim⟩
    rw [mem_innerLimitingCoderivative_iff_exists_seq]
    refine ⟨zn, wn, fun n ↦ F (zn n), fun _ ↦ d, fun n ↦ ?_, hzn,
      hF.continuousAt.tendsto.comp hzn, tendsto_const_nhds, hwn_lim⟩
    rw [mem_innerRegularCoderivative_iff, mem_regularCoderivative_iff,
      mem_frechetNormalCone_iff_exists_pos]
    refine ⟨rfl, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hfre⟩ := (mem_innerFrechetSubdiff_iff_exists_pos.1 (hwn n)).2.2 ε hε
    refine ⟨δ, hδ, fun ⟨z, y⟩ hy hnorm ↦ ?_⟩
    change y = F z at hy; subst hy
    have hfst : ‖z - zn n‖ ≤ ‖(z, F z) - (zn n, F (zn n))‖ := by
      rw [Prod.norm_def]; exact le_max_left _ _
    have hf : ⟪d, F (zn n)⟫_ℝ + ⟪wn n, z - zn n⟫_ℝ - ε * ‖z - zn n‖ ≤
        ⟪d, F z⟫_ℝ := by
      have h1 := hfre z (hfst.trans_lt hnorm); rwa [EReal.toReal_coe, EReal.coe_le_coe_iff] at h1
    change ⟪wn n, z - zn n⟫_ℝ - ⟪d, F z - F (zn n)⟫_ℝ ≤
      ε * ‖(z, F z) - (zn n, F (zn n))‖
    have hd_sub : ⟪d, F z - F (zn n)⟫_ℝ = ⟪d, F z⟫_ℝ - ⟪d, F (zn n)⟫_ℝ := inner_sub_right _ _ _
    linarith [mul_le_mul_of_nonneg_left hfst hε.le]
/-- **Bouligand Jacobian inclusion into `innerLimitingCoderivative`**: for locally Lipschitz
`F : H₁ → H₂` and `A ∈ bouligandJacobian F x`,
`A† d ∈ innerLimitingCoderivative (fun z ↦ {F z}) x (F x) d`. -/
theorem adjoint_mem_innerLimitingCoderivative_of_mem_bouligandJacobian {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {F : H₁ → H₂} {x : H₁} (hF : LocallyLipschitzAt F x) {A : H₁ →L[ℝ] H₂}
    (hA : A ∈ bouligandJacobian F x) (d : H₂) :
    ContinuousLinearMap.adjoint A d ∈ innerLimitingCoderivative (fun z ↦ {F z}) x (F x) d := by
  rcases hA with ⟨u, hux, hud, huf⟩
  rw [mem_innerLimitingCoderivative_iff_exists_seq]
  have hc : Continuous (fun B : H₁ →L[ℝ] H₂ ↦ ContinuousLinearMap.adjoint B d) :=
    ((ContinuousLinearMap.apply ℝ H₁ d).continuous).comp
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := H₁) (F := H₂)).continuous
  refine ⟨u, fun k ↦ ContinuousLinearMap.adjoint (fderiv ℝ F (u k)) d,
    fun k ↦ F (u k), fun _ ↦ d, fun k ↦ ?_, hux, hF.continuousAt.tendsto.comp hux,
    tendsto_const_nhds, (hc.tendsto A).comp huf⟩
  rw [innerRegularCoderivative_singleton_eq_singleton_adjoint_of_hasFDerivAt (hud k).hasFDerivAt d]
  exact mem_singleton _
end FiniteDimCalculus

/-! ### Part 4: Non-Vacuity and Sharpness Witnesses -/
section Witnesses
/-- Positive 1D nonsmooth witness: for `abs : ℝ → ℝ`, `1` and `-1` both belong to
`innerLimitingCoderivative (fun z : ℝ ↦ {|z|}) 0 0 1`. -/
theorem one_and_neg_one_mem_innerLimitingCoderivative_abs_zero :
    (1 : ℝ) ∈ innerLimitingCoderivative (fun z : ℝ ↦ {|z|}) 0 0 1 ∧
      (-1 : ℝ) ∈ innerLimitingCoderivative (fun z : ℝ ↦ {|z|}) 0 0 1 := by
  have hlip : LocallyLipschitzAt (abs : ℝ → ℝ) 0 :=
    ⟨1, univ, univ_mem, lipschitzOnWith_iff_dist_le_mul.2 fun x _ y _ ↦ by
      simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y⟩
  have h1 : ContinuousLinearMap.id ℝ ℝ ∈ bouligandJacobian (abs : ℝ → ℝ) 0 := by
    rw [bouligandJacobian_abs_zero]; exact Or.inl rfl
  have h2 : -ContinuousLinearMap.id ℝ ℝ ∈ bouligandJacobian (abs : ℝ → ℝ) 0 := by
    rw [bouligandJacobian_abs_zero]; exact Or.inr rfl
  have hadj1 : ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℝ ℝ) (1 : ℝ) = 1 := by
    rw [ContinuousLinearMap.adjoint_id]; rfl
  have hadj2 : ContinuousLinearMap.adjoint (-ContinuousLinearMap.id ℝ ℝ) (1 : ℝ) = -1 := by
    rw [map_neg, neg_apply, hadj1]
  have hm1 := adjoint_mem_innerLimitingCoderivative_of_mem_bouligandJacobian hlip h1 1
  have hm2 := adjoint_mem_innerLimitingCoderivative_of_mem_bouligandJacobian hlip h2 1
  rw [abs_zero, hadj1] at hm1; rw [abs_zero, hadj2] at hm2; exact ⟨hm1, hm2⟩
/-- Sharpness witness for `IsMapCalmAt`: `x ↦ Real.sqrt |x|` is continuous on `ℝ` but not
calm at `0`. -/
theorem not_isMapCalmAt_sqrt_abs_zero : ¬ IsMapCalmAt (fun x : ℝ ↦ Real.sqrt |x|) 0 := by
  rintro ⟨κ, hκ, ε, hε, hball⟩
  let x : ℝ := min (ε / 2) ((1 / (κ + 1)) ^ 2)
  have hx_pos : 0 < x := lt_min (half_pos hε) (pow_pos (div_pos zero_lt_one (by positivity)) 2)
  have hx_ball : x ∈ Metric.ball (0 : ℝ) ε := Metric.mem_ball.2 <| by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have hbd := hball x hx_ball
  simp only [abs_zero, Real.sqrt_zero, sub_zero, Real.norm_eq_abs, abs_of_pos hx_pos,
    abs_of_pos (Real.sqrt_pos.2 hx_pos)] at hbd
  have hsq : Real.sqrt x ≤ 1 / (κ + 1) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / (κ + 1))]
    exact Real.sqrt_le_sqrt (min_le_right _ _)
  have hmul : Real.sqrt x ≤ κ * (Real.sqrt x * Real.sqrt x) := by
    rwa [Real.mul_self_sqrt hx_pos.le]
  have h1 : (1 : ℝ) ≤ κ * Real.sqrt x :=
    (mul_le_mul_iff_left₀ (Real.sqrt_pos.2 hx_pos)).1 (by linarith)
  have h2 : κ * Real.sqrt x ≤ κ / (κ + 1) :=
    (mul_le_mul_of_nonneg_left hsq hκ).trans_eq (mul_one_div κ (κ + 1))
  have h3 : κ / (κ + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  linarith
/-- Sharpness witness separating `IsStronglyMetricallySubregularAt` from
`IsStronglyMetricallyRegularAround`: `fun x : ℝ ↦ {|x|}` at `(0, 0)`. -/
theorem isStronglyMetricallySubregularAt_abs_not_regular :
    IsStronglyMetricallySubregularAt (fun x : ℝ ↦ {|x|}) 0 0 ∧
      ¬ IsStronglyMetricallyRegularAround (fun x : ℝ ↦ {|x|}) 0 0 := by
  refine ⟨⟨by simp, 1, zero_lt_one, 1, zero_lt_one, fun x y hy _ _ ↦ ?_⟩, ?_⟩
  · rw [mem_singleton_iff.1 hy, sub_zero, sub_zero, one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_abs]
  · rintro ⟨_, r, hr, r', hr', h, _, _, _, hspec, _⟩
    let y : ℝ := -min (r' / 2) 1
    have hy_neg : y < 0 := neg_lt_zero.2 (lt_min (half_pos hr') zero_lt_one)
    have hy_ball : y ∈ Metric.ball (0 : ℝ) r' := Metric.mem_ball.2 <| by
      rw [Real.dist_eq, sub_zero, abs_of_neg hy_neg, neg_neg]
      exact (min_le_left _ _).trans_lt (half_lt_self hr')
    have hy_abs : y = |h y| := mem_singleton_iff.1 (hspec y hy_ball).2
    linarith [abs_nonneg (h y)]
end Witnesses

end VariationalAnalysis
