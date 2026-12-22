/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.OptimalSearch.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import PaperLib.Optimization.OptimalSearch.WaterFilling

/-!
# Stone's Characterization of Uniformly Optimal Search Plans

Analytical and measure-theoretic characterization of Stone search plans for stationary-target
optimal search on a measurable space `(α : Type*) [MeasurableSpace α]` with search space
`X : Set α` and base measure `μ : Measure α`, factored onto `Optimization.OptimalSearch` in
`PaperLib.Optimization.OptimalSearch.Basic` and `PaperLib.Optimization.OptimalSearch.WaterFilling`:

1. **Regular detection calculus bounds** (`Optimization.IsRegularDetection.mul_deriv_lt_sub`,
   `Optimization.IsRegularDetection.sub_lt_mul_deriv`,
   `Optimization.IsRegularDetection.mul_deriv_le`,
   `Optimization.IsRegularDetection.mul_deriv_le_one`, `Optimization.IsRegularDetection.lt_one`,
   `Optimization.IsRegularDetection.tendsto_deriv_atTop_zero`).
2. **Inverse marginal attractiveness** (`Optimization.invMarginalAttractiveness_eq_zero_of_gt`,
   `Optimization.invMarginalAttractiveness_spec`,
   `Optimization.invMarginalAttractiveness_eq_of_eq`,
   `Optimization.invMarginalAttractiveness_le_div`,
   `Optimization.invMarginalAttractiveness_antitoneOn`,
   `Optimization.invMarginalAttractiveness_strictAntiOn`,
   `Optimization.continuousOn_invMarginalAttractiveness`,
   `Optimization.tendsto_invMarginalAttractiveness_nhdsWithin_zero`,
   `Optimization.invMarginalAttractiveness_expDetection`).
3. **Total effort and generalized inverse**
   (`Optimization.aestronglyMeasurable_invMarginalAttractiveness`,
   `Optimization.integrableOn_invMarginalAttractiveness`, `Optimization.totalEffort_le_one_div`,
   `Optimization.totalEffort_antitoneOn`, `Optimization.strictAntiOn_totalEffort`,
   `Optimization.totalEffort_strictAntiOn`,
   `Optimization.continuousOn_totalEffort`, `Optimization.tendsto_totalEffort_nhdsWithin_zero`,
   `Optimization.invTotalEffort_pos`, `Optimization.invTotalEffort_le_one_div`,
   `Optimization.totalEffort_invTotalEffort`, `Optimization.invTotalEffort_totalEffort`,
   `Optimization.invTotalEffort_eq_of_eq`, `Optimization.invTotalEffort_strictAntiOn`,
   `Optimization.tendsto_invTotalEffort_atTop`).
4. **Stone's optimality characterization** (`Optimization.stoneSearchPlan_pointwise_le`,
   `Optimization.stoneSearchPlan_isBudgetSearchPlan`,
   `Optimization.stoneSearchPlan_isUniformlyOptimal`).
5. **Posterior target density updates and unit-interval example**
   (`Optimization.posteriorDenom_stoneSearchPlan_pos`,
   `Optimization.posteriorDensity_stoneSearchPlan_eq_on_compl`,
   `Optimization.posteriorDensity_stoneSearchPlan_eq_on_searched_expDetection`,
   `Optimization.expUnitInterval_stoneSearchPlan_eq`,
   `Optimization.expUnitInterval_detectionProb_eq`,
   `Optimization.expUnitInterval_isUniformlyOptimal`).

## References

* Liang Hong, *On several properties of uniformly optimal search plans*, arXiv:2206.06450 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Optimization

section Bridges

private lemma derivEq {α : Type*} [MeasurableSpace α] {X : Set α} {d dy : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) {x : α} (hx : x ∈ X) {y : ℝ} (hy : 0 ≤ y) :
    OptimalSearch.detectionDeriv d x y = dy x y :=
  (hd.hasDerivWithinAt hx hy).derivWithin (uniqueDiffOn_Ici 0 y hy)

private lemma toRegOn {α : Type*} [MeasurableSpace α] {X : Set α} {d dy : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) : OptimalSearch.IsRegularDetectionOn X d :=
  ⟨⟨fun _ hx _ hy ↦ hd.bound hx hy, fun _ hx ↦ hd.zero hx⟩,
   fun _ hx _ hy ↦ (hd.hasDerivWithinAt hx hy).differentiableWithinAt,
   fun _ hx ↦ (hd.continuousOn_deriv hx).congr fun _ hy ↦ derivEq hd hx hy,
   fun _ hx _ hy ↦ derivEq hd hx hy ▸ hd.deriv_pos hx hy,
   fun _ hx _ hy₁ _ hy₂ hlt ↦
     derivEq hd hx hy₁ ▸ derivEq hd hx hy₂ ▸ hd.strictAntiOn_deriv hx hy₁ hy₂ hlt⟩

private lemma toDensityOn {α : Type*} [MeasurableSpace α] {X : Set α} (hX : MeasurableSet X)
    {μ : Measure α} {π : α → ℝ} (hπ : IsTargetPDF X μ π) :
    OptimalSearch.IsTargetDensityOn μ X (X.indicator π) :=
  ⟨fun x hx ↦ by simp [hx, hπ.nonneg hx],
   fun _ hx ↦ indicator_of_notMem hx _,
   hπ.integrableOn.congr_fun (fun _ hx ↦ (indicator_of_mem hx _).symm) hX,
   (setIntegral_congr_fun hX fun _ hx ↦ indicator_of_mem hx _).trans hπ.integral_eq_one⟩

private lemma toAllocOn {α : Type*} [MeasurableSpace α] {X : Set α} (hX : MeasurableSet X)
    {μ : Measure α} {f : α → ℝ} (hf : IsAllocation X μ f) :
    OptimalSearch.IsAllocationOn μ X (X.indicator f) :=
  ⟨fun x hx ↦ by simp [hx, hf.nonneg hx],
   fun _ hx ↦ indicator_of_notMem hx _,
   hf.integrableOn.congr_fun (fun _ hx ↦ (indicator_of_mem hx _).symm) hX⟩

private lemma hdMeas {α : Type*} [MeasurableSpace α] {X : Set α} (hX : MeasurableSet X)
    {μ : Measure α} {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {π : α → ℝ}
    (hπ : IsTargetPDF X μ π) :
    ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * X.indicator π x) (μ.restrict X) :=
  fun _ hy ↦ (hd.measurable_fst hy).aestronglyMeasurable.mul
    (toDensityOn hX hπ).integrable_restrict.aestronglyMeasurable

private lemma margRet_eq {α : Type*} [MeasurableSpace α] {X : Set α} {d dy : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) {π : α → ℝ} {x : α} (hx : x ∈ X) {y : ℝ} (hy : 0 ≤ y) :
    OptimalSearch.marginalReturn X (X.indicator π) d x y = π x * dy x y := by
  rw [OptimalSearch.marginalReturn_of_mem hx, indicator_of_mem hx, derivEq hd hx hy]

end Bridges

/-! ### 1. Regular detection calculus bounds -/

section RegularBounds

/-- Lower secant bound `(b - a) * dy x b < d x b - d x a` for a regular detection function on `X`
when `0 ≤ a < b`. -/
theorem IsRegularDetection.mul_deriv_lt_sub {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {x : α} (hx : x ∈ X)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    (b - a) * dy x b < d x b - d x a := by
  have hb := ha.trans hab.le
  have hlt := (toRegOn hd).sub_lt_detectionDeriv_mul hx ha hb hab.ne
  rw [derivEq hd hx hb] at hlt
  linarith

/-- Upper secant bound `d x b - d x a < (b - a) * dy x a` for a regular detection function on `X`
when `0 ≤ a < b`. -/
theorem IsRegularDetection.sub_lt_mul_deriv {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {x : α} (hx : x ∈ X)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    d x b - d x a < (b - a) * dy x a := by
  have hlt := (toRegOn hd).sub_lt_detectionDeriv_mul hx (ha.trans hab.le) ha hab.ne'
  rw [derivEq hd hx ha, mul_comm] at hlt
  exact hlt

/-- Effort-derivative bound `y * dy x y ≤ d x y` for a regular detection function on `X`
at `y ≥ 0`. -/
theorem IsRegularDetection.mul_deriv_le {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {x : α} (hx : x ∈ X)
    {y : ℝ} (hy : 0 ≤ y) :
    y * dy x y ≤ d x y :=
  derivEq hd hx hy ▸ (toRegOn hd).mul_detectionDeriv_le hx hy

/-- Effort-derivative bound `y * dy x y ≤ 1` for a regular detection function on `X` at `y ≥ 0`. -/
theorem IsRegularDetection.mul_deriv_le_one {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {x : α} (hx : x ∈ X)
    {y : ℝ} (hy : 0 ≤ y) :
    y * dy x y ≤ 1 :=
  derivEq hd hx hy ▸ (toRegOn hd).mul_detectionDeriv_le_one hx hy

/-- Strict upper bound `d x y < 1` for a regular detection function on `X` at `y ≥ 0`. -/
theorem IsRegularDetection.lt_one {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {x : α} (hx : x ∈ X)
    {y : ℝ} (hy : 0 ≤ y) :
    d x y < 1 :=
  (toRegOn hd).lt_one hx hy

/-- Asymptotic decay `dy x y → 0` as `y → ∞` for a regular detection function on `X`. -/
theorem IsRegularDetection.tendsto_deriv_atTop_zero {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {x : α} (hx : x ∈ X) :
    Tendsto (dy x) atTop (𝓝 0) :=
  ((toRegOn hd).tendsto_detectionDeriv_atTop hx).congr'
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ hy ↦ derivEq hd hx hy)

end RegularBounds

/-! ### 2. Inverse marginal attractiveness -/

section InvMarginalAttractiveness

private lemma invMarg_eq_invMargRet {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {π : α → ℝ} {x : α} (hx : x ∈ X)
    (hπ : 0 ≤ π x) {lam : ℝ} (hlam : 0 < lam) :
    invMarginalAttractiveness dy π x lam =
      OptimalSearch.invMarginalReturn X (X.indicator π) d x (ENNReal.ofReal lam) := by
  let yStar := OptimalSearch.invMarginalReturn X (X.indicator π) d x (ENNReal.ofReal lam)
  change invMarginalAttractiveness dy π x lam = yStar
  rw [invMarginalAttractiveness_def]
  rcases lt_or_ge (π x * dy x 0) lam with hgt | hle
  · have hempty : {y : ℝ | 0 ≤ y ∧ lam ≤ π x * dy x y} = ∅ := by
      ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
      intro hy
      exact (mul_le_mul_of_nonneg_left
        ((hd.strictAntiOn_deriv hx).antitoneOn le_rfl hy hy) hπ).trans_lt hgt
    rw [hempty, Real.sSup_empty]
    exact (OptimalSearch.invMarginalReturn_ofReal_eq_zero_of_le x hlam
      (by rw [margRet_eq hd hx le_rfl]; exact hgt.le)).symm
  · have hπ_pos : 0 < π x := pos_of_mul_pos_left (hlam.trans_le hle) (hd.deriv_pos hx le_rfl).le
    have hy_nn : 0 ≤ yStar := OptimalSearch.invMarginalReturn_nonneg X (X.indicator π) d x _
    have hspec : π x * dy x yStar = lam := by
      have h := OptimalSearch.marginalReturn_invMarginalReturn (toRegOn hd) hx
        (ENNReal.ofReal_pos.mpr hlam) ENNReal.ofReal_ne_top
        (by rw [ENNReal.toReal_ofReal hlam.le, margRet_eq hd hx le_rfl]; exact hle)
      rwa [margRet_eq hd hx hy_nn, ENNReal.toReal_ofReal hlam.le] at h
    have hmem : yStar ∈ {y : ℝ | 0 ≤ y ∧ lam ≤ π x * dy x y} := ⟨hy_nn, hspec.ge⟩
    have hub : yStar ∈ upperBounds {y : ℝ | 0 ≤ y ∧ lam ≤ π x * dy x y} := fun z hz ↦ by
      by_contra! hlt
      have := mul_lt_mul_of_pos_left (hd.strictAntiOn_deriv hx hy_nn hz.1 hlt) hπ_pos
      linarith [hz.2, hspec]
    exact le_antisymm (csSup_le ⟨yStar, hmem⟩ hub) (le_csSup ⟨yStar, hub⟩ hmem)

/-- When `π x * dy x 0 < lam`, `invMarginalAttractiveness dy π x lam = 0`. -/
theorem invMarginalAttractiveness_eq_zero_of_gt {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {π : α → ℝ} {x : α} (hx : x ∈ X)
    (hπ : 0 ≤ π x) {lam : ℝ} (hgt : π x * dy x 0 < lam) :
    invMarginalAttractiveness dy π x lam = 0 := by
  have hlam : 0 < lam := (mul_nonneg hπ (hd.deriv_pos hx le_rfl).le).trans_lt hgt
  rw [invMarg_eq_invMargRet hd hx hπ hlam]
  exact OptimalSearch.invMarginalReturn_ofReal_eq_zero_of_le x hlam
    (by rw [margRet_eq hd hx le_rfl]; exact hgt.le)

/-- For `0 < lam ≤ π x * dy x 0`, `y = invMarginalAttractiveness dy π x lam` satisfies `0 ≤ y` and
`π x * dy x y = lam`. -/
theorem invMarginalAttractiveness_spec {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {π : α → ℝ} {x : α} (hx : x ∈ X)
    {lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ π x * dy x 0) :
    0 ≤ invMarginalAttractiveness dy π x lam ∧
      π x * dy x (invMarginalAttractiveness dy π x lam) = lam := by
  have hπ : 0 ≤ π x := (pos_of_mul_pos_left (hlam.trans_le hle) (hd.deriv_pos hx le_rfl).le).le
  rw [invMarg_eq_invMargRet hd hx hπ hlam]
  have hy := OptimalSearch.invMarginalReturn_nonneg X (X.indicator π) d x (ENNReal.ofReal lam)
  refine ⟨hy, ?_⟩
  have h := OptimalSearch.marginalReturn_invMarginalReturn (toRegOn hd) hx
    (ENNReal.ofReal_pos.mpr hlam) ENNReal.ofReal_ne_top
    (by rw [ENNReal.toReal_ofReal hlam.le, margRet_eq hd hx le_rfl]; exact hle)
  rwa [margRet_eq hd hx hy, ENNReal.toReal_ofReal hlam.le] at h

/-- Uniqueness characterization: if `0 ≤ y`, `0 < lam`, and `π x * dy x y = lam`, then
`invMarginalAttractiveness dy π x lam = y`. -/
theorem invMarginalAttractiveness_eq_of_eq {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {π : α → ℝ} {x : α} (hx : x ∈ X)
    {y lam : ℝ} (hy : 0 ≤ y) (hlam : 0 < lam) (heq : π x * dy x y = lam) :
    invMarginalAttractiveness dy π x lam = y := by
  have hπ : 0 ≤ π x := (pos_of_mul_pos_left (heq ▸ hlam) (hd.deriv_pos hx hy).le).le
  rw [invMarg_eq_invMargRet hd hx hπ hlam]
  exact OptimalSearch.invMarginalReturn_eq_of_marginalReturn_eq (toRegOn hd) hx hy hlam
    (by rw [margRet_eq hd hx hy, heq])

/-- Upper bound `invMarginalAttractiveness dy π x lam ≤ π x / lam` for `0 < lam`. -/
theorem invMarginalAttractiveness_le_div {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {π : α → ℝ} {x : α} (hx : x ∈ X)
    (hπ : 0 ≤ π x) {lam : ℝ} (hlam : 0 < lam) :
    invMarginalAttractiveness dy π x lam ≤ π x / lam := by
  rw [invMarg_eq_invMargRet hd hx hπ hlam]
  rcases lt_or_ge lam (π x * dy x 0) with hlt | hle
  · exact (OptimalSearch.invMarginalReturn_lt_div (toRegOn hd) hx hlam
      (by rw [margRet_eq hd hx le_rfl]; exact hlt)).le.trans (by rw [indicator_of_mem hx])
  · rw [OptimalSearch.invMarginalReturn_ofReal_eq_zero_of_le x hlam
      (by rw [margRet_eq hd hx le_rfl]; exact hle)]
    exact div_nonneg hπ hlam.le

/-- Antitonicity of `invMarginalAttractiveness dy π x` on `(0, ∞)`. -/
theorem invMarginalAttractiveness_antitoneOn {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {π : α → ℝ} {x : α} (hx : x ∈ X) :
    AntitoneOn (invMarginalAttractiveness dy π x) (Set.Ioi 0) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hle
  rcases le_or_gt 0 (π x) with hπ | hπ_neg
  · rw [invMarg_eq_invMargRet hd hx hπ hlam₁, invMarg_eq_invMargRet hd hx hπ hlam₂]
    exact OptimalSearch.antitoneOn_invMarginalReturn (toRegOn hd) x (ENNReal.ofReal_pos.mpr hlam₁)
      (ENNReal.ofReal_pos.mpr hlam₂) (ENNReal.ofReal_le_ofReal hle)
  · have hempty : ∀ {lam : ℝ}, 0 < lam → {y : ℝ | 0 ≤ y ∧ lam ≤ π x * dy x y} = ∅ :=
      fun hlam ↦ by
        ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
        intro hy
        exact (mul_nonpos_of_nonpos_of_nonneg hπ_neg.le (hd.deriv_pos hx hy).le).trans_lt hlam
    simp only [invMarginalAttractiveness_def, hempty hlam₁, hempty hlam₂, Real.sSup_empty, le_rfl]

/-- Strict antitonicity of `invMarginalAttractiveness dy π x` on `(0, π x * dy x 0]` when
`0 < π x`. -/
theorem invMarginalAttractiveness_strictAntiOn {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {π : α → ℝ} {x : α} (hx : x ∈ X)
    (hπ : 0 < π x) :
    StrictAntiOn (invMarginalAttractiveness dy π x) (Set.Ioc 0 (π x * dy x 0)) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hlt
  rw [invMarg_eq_invMargRet hd hx hπ.le hlam₁.1, invMarg_eq_invMargRet hd hx hπ.le hlam₂.1]
  have hlt1 : ENNReal.ofReal lam₁ <
      ENNReal.ofReal (OptimalSearch.marginalReturn X (X.indicator π) d x 0) := by
    rw [margRet_eq hd hx le_rfl, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hlam₁.1.le]
    exact hlt.trans_le hlam₂.2
  exact OptimalSearch.strictAnti_invMarginalReturn (toRegOn hd) x (ENNReal.ofReal_pos.mpr hlam₁.1)
    ((ENNReal.ofReal_lt_ofReal_iff hlam₂.1).mpr hlt) hlt1

/-- Continuity of `invMarginalAttractiveness dy π x` on `(0, ∞)`. -/
theorem continuousOn_invMarginalAttractiveness {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {π : α → ℝ} {x : α} (hx : x ∈ X)
    (hπ : 0 ≤ π x) :
    ContinuousOn (invMarginalAttractiveness dy π x) (Set.Ioi 0) :=
  (OptimalSearch.continuousOn_invMarginalReturn_ofReal (toRegOn hd) x (π := X.indicator π)).congr
    fun _ hlam ↦ invMarg_eq_invMargRet hd hx hπ hlam

/-- Divergence of `invMarginalAttractiveness dy π x` to `+∞` as `lam → 0⁺` when `0 < π x`. -/
theorem tendsto_invMarginalAttractiveness_nhdsWithin_zero {α : Type*} [MeasurableSpace α]
    {X : Set α} {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {π : α → ℝ} {x : α}
    (hx : x ∈ X) (hπ : 0 < π x) :
    Tendsto (invMarginalAttractiveness dy π x) (𝓝[>] 0) atTop :=
  (OptimalSearch.tendsto_invMarginalReturn_nhdsWithin_zero (π := X.indicator π) (toRegOn hd) hx
    (by rw [indicator_of_mem hx]; exact hπ)).congr' (by
      filter_upwards [self_mem_nhdsWithin] with lam hlam
      exact (invMarg_eq_invMargRet hd hx hπ.le hlam).symm)

/-- Closed-form inverse marginal attractiveness for exponential detection `expDetectionDeriv α`. -/
theorem invMarginalAttractiveness_expDetection {β : Type*} {α : ℝ} (hα : 0 < α)
    {π : β → ℝ} {x : β} (hπ : 0 ≤ π x) {lam : ℝ} (hlam : 0 < lam) :
    invMarginalAttractiveness (expDetectionDeriv α) π x lam =
      if lam ≤ α * π x then (-Real.log lam + Real.log (α * π x)) / α else 0 := by
  let _ : MeasurableSpace β := ⊤
  have hd := isRegularDetection_expDetection ({x} : Set β) hα
  rw [invMarg_eq_invMargRet hd (mem_singleton x) hπ hlam]
  have hfun : expDetection α = fun (_ : β) (y : ℝ) ↦ 1 - Real.exp (-α * y) :=
    funext fun _ ↦ funext fun _ ↦ expDetection_apply α _ _
  rw [hfun]
  simpa only [indicator_of_mem (mem_singleton x)] using
    OptimalSearch.invMarginalReturn_one_sub_exp (s := ({x} : Set β))
      (π := ({x} : Set β).indicator π) hα (mem_singleton x) (by simp [hπ]) hlam

end InvMarginalAttractiveness

/-! ### 3. Total effort and generalized inverse -/

section TotalEffort

private lemma totalEffort_eq_totalInvMarginal {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} {d dy : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) {π : α → ℝ} (hπ : IsTargetPDF X μ π)
    {lam : ℝ} (hlam : 0 < lam) :
    totalEffort X μ dy π lam =
      OptimalSearch.totalInvMarginal μ X (X.indicator π) d (ENNReal.ofReal lam) := by
  rw [totalEffort_def, OptimalSearch.totalInvMarginal_def]
  exact setIntegral_congr_fun hX fun x hx ↦ invMarg_eq_invMargRet hd hx (hπ.nonneg hx) hlam

/-- Almost-everywhere strong measurability of `x ↦ invMarginalAttractiveness dy π x lam` on
`μ.restrict X` for `lam > 0`. -/
theorem aestronglyMeasurable_invMarginalAttractiveness {α : Type*} [MeasurableSpace α]
    {X : Set α} (hX : MeasurableSet X) {μ : Measure α} {d dy : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) {π : α → ℝ} (hπ : IsTargetPDF X μ π)
    {lam : ℝ} (hlam : 0 < lam) :
    AEStronglyMeasurable (fun x ↦ invMarginalAttractiveness dy π x lam) (μ.restrict X) := by
  refine (OptimalSearch.aestronglyMeasurable_invMarginalReturn (toDensityOn hX hπ) (toRegOn hd)
    (hdMeas hX hd hπ) (ENNReal.ofReal lam)).congr ?_
  filter_upwards [ae_restrict_mem hX] with x hx
  exact (invMarg_eq_invMargRet hd hx (hπ.nonneg hx) hlam).symm

/-- Integrability on `X` of `x ↦ invMarginalAttractiveness dy π x lam` for `lam > 0`. -/
theorem integrableOn_invMarginalAttractiveness {α : Type*} [MeasurableSpace α]
    {X : Set α} (hX : MeasurableSet X) {μ : Measure α} {d dy : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) {π : α → ℝ} (hπ : IsTargetPDF X μ π)
    {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun x ↦ invMarginalAttractiveness dy π x lam) X μ :=
  (OptimalSearch.integrableOn_invMarginalReturn (toDensityOn hX hπ) (toRegOn hd)
    (hdMeas hX hd hπ) (ENNReal.ofReal_pos.mpr hlam)).congr_fun
    (fun _ hx ↦ (invMarg_eq_invMargRet hd hx (hπ.nonneg hx) hlam).symm) hX

/-- Upper bound `totalEffort X μ dy π lam ≤ 1 / lam` for `lam > 0`. -/
theorem totalEffort_le_one_div {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} {d dy : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) {π : α → ℝ} (hπ : IsTargetPDF X μ π)
    {lam : ℝ} (hlam : 0 < lam) :
    totalEffort X μ dy π lam ≤ 1 / lam := by
  rw [totalEffort_eq_totalInvMarginal hX hd hπ hlam]
  exact OptimalSearch.totalInvMarginal_le_one_div (toDensityOn hX hπ) (toRegOn hd)
    (hdMeas hX hd hπ) hlam

/-- Antitonicity of `totalEffort X μ dy π` on `(0, ∞)`. -/
theorem totalEffort_antitoneOn {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} {d dy : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) {π : α → ℝ} (hπ : IsTargetPDF X μ π) :
    AntitoneOn (totalEffort X μ dy π) (Set.Ioi 0) := fun _ hlam₁ _ hlam₂ hle ↦ by
  rw [totalEffort_eq_totalInvMarginal hX hd hπ hlam₁,
    totalEffort_eq_totalInvMarginal hX hd hπ hlam₂]
  exact OptimalSearch.antitoneOn_totalInvMarginal (toDensityOn hX hπ) (toRegOn hd)
    (hdMeas hX hd hπ) (ENNReal.ofReal_pos.mpr hlam₁) (ENNReal.ofReal_pos.mpr hlam₂)
    (ENNReal.ofReal_le_ofReal hle)

/-- Strict antitonicity of `totalEffort X μ dy π` wherever `0 < totalEffort X μ dy π lam₁`. -/
theorem strictAntiOn_totalEffort {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} {d dy : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) {π : α → ℝ} (hπ : IsTargetPDF X μ π)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlt : lam₁ < lam₂)
    (hpos : 0 < totalEffort X μ dy π lam₁) :
    totalEffort X μ dy π lam₂ < totalEffort X μ dy π lam₁ := by
  have hlam₂ := hlam₁.trans hlt
  rw [totalEffort_eq_totalInvMarginal hX hd hπ hlam₁] at hpos ⊢
  rw [totalEffort_eq_totalInvMarginal hX hd hπ hlam₂]
  have hlt1 : ENNReal.ofReal lam₁ < OptimalSearch.maxMarginalReturn μ X (X.indicator π) d := by
    by_contra! hle
    exact hpos.ne' (OptimalSearch.totalInvMarginal_eq_zero_of_le (toRegOn hd)
      (ENNReal.ofReal_pos.mpr hlam₁) hle)
  by_cases hlt2 : ENNReal.ofReal lam₂ < OptimalSearch.maxMarginalReturn μ X (X.indicator π) d
  · exact OptimalSearch.strictAntiOn_totalInvMarginal (toDensityOn hX hπ) (toRegOn hd)
      (hdMeas hX hd hπ) ⟨ENNReal.ofReal_pos.mpr hlam₁, hlt1⟩
      ⟨ENNReal.ofReal_pos.mpr hlam₂, hlt2⟩ ((ENNReal.ofReal_lt_ofReal_iff hlam₂).mpr hlt)
  · rwa [OptimalSearch.totalInvMarginal_eq_zero_of_le (toRegOn hd)
      (ENNReal.ofReal_pos.mpr hlam₂) (not_lt.mp hlt2)]

/-- Strict antitonicity of `totalEffort X μ dy π` on the set of positive multipliers where the
total effort is strictly positive. -/
theorem totalEffort_strictAntiOn {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} {d dy : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) {π : α → ℝ} (hπ : IsTargetPDF X μ π) :
    StrictAntiOn (totalEffort X μ dy π)
      {lam : ℝ | 0 < lam ∧ 0 < totalEffort X μ dy π lam} :=
  fun _ hlam₁ _ _ hlt ↦ strictAntiOn_totalEffort hX hd hπ hlam₁.1 hlt hlam₁.2

/-- Continuity of `totalEffort X μ dy π` on `(0, ∞)`. -/
theorem continuousOn_totalEffort {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} {d dy : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) {π : α → ℝ} (hπ : IsTargetPDF X μ π) :
    ContinuousOn (totalEffort X μ dy π) (Set.Ioi 0) :=
  (OptimalSearch.continuousOn_totalInvMarginal_ofReal (toDensityOn hX hπ) (toRegOn hd)
    (hdMeas hX hd hπ)).congr fun _ hlam ↦ totalEffort_eq_totalInvMarginal hX hd hπ hlam

/-- Divergence of `totalEffort X μ dy π` to `+∞` as `lam → 0⁺` when `μ.restrict X` is
`σ`-finite. -/
theorem tendsto_totalEffort_nhdsWithin_zero {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} [SigmaFinite (μ.restrict X)] {d dy : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) {π : α → ℝ} (hπ : IsTargetPDF X μ π) :
    Tendsto (totalEffort X μ dy π) (𝓝[>] 0) atTop := by
  obtain ⟨_⟩ := ‹SigmaFinite (μ.restrict X)›
  exact (OptimalSearch.tendsto_totalInvMarginal_nhdsWithin_zero (toDensityOn hX hπ) (toRegOn hd)
    (hdMeas hX hd hπ)).congr' (by
      filter_upwards [self_mem_nhdsWithin] with lam hlam
      exact (totalEffort_eq_totalInvMarginal hX hd hπ hlam).symm)

private lemma invTotalEffort_eq_toReal_invTotalMarginal {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} {d dy : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) {π : α → ℝ} (hπ : IsTargetPDF X μ π)
    {B : ℝ} (hB : 0 < B) :
    invTotalEffort X μ dy π B =
      (OptimalSearch.invTotalMarginal μ X (X.indicator π) d B).toReal := by
  have hπ' := toDensityOn hX hπ; have hd' := toRegOn hd; have hm := hdMeas hX hd hπ
  let lamStar := (OptimalSearch.invTotalMarginal μ X (X.indicator π) d B).toReal
  have hlamStar_pos : 0 < lamStar := OptimalSearch.pos_toReal_invTotalMarginal hπ' hd' hm hB
  have htot : totalEffort X μ dy π lamStar = B := by
    rw [totalEffort_eq_totalInvMarginal hX hd hπ hlamStar_pos,
      OptimalSearch.ofReal_toReal_invTotalMarginal hπ' hd' hm hB]
    exact OptimalSearch.totalInvMarginal_invTotalMarginal hπ' hd' hm hB.le
  have hmem : lamStar ∈ {lam : ℝ | 0 < lam ∧ B ≤ totalEffort X μ dy π lam} :=
    ⟨hlamStar_pos, htot.ge⟩
  have hub : lamStar ∈ upperBounds {lam : ℝ | 0 < lam ∧ B ≤ totalEffort X μ dy π lam} :=
    fun lam hlam ↦ by
      by_contra! hlt
      linarith [strictAntiOn_totalEffort hX hd hπ hlamStar_pos hlt (htot ▸ hB), hlam.2]
  rw [invTotalEffort_def]
  exact le_antisymm (csSup_le ⟨lamStar, hmem⟩ hub) (le_csSup ⟨lamStar, hub⟩ hmem)

/-- Strict positivity `0 < invTotalEffort X μ dy π B` for `B > 0` when `μ.restrict X` is
`σ`-finite. -/
theorem invTotalEffort_pos {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} [SigmaFinite (μ.restrict X)] {d dy : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) {π : α → ℝ} (hπ : IsTargetPDF X μ π)
    {B : ℝ} (hB : 0 < B) :
    0 < invTotalEffort X μ dy π B := by
  obtain ⟨_⟩ := ‹SigmaFinite (μ.restrict X)›
  rw [invTotalEffort_eq_toReal_invTotalMarginal hX hd hπ hB]
  exact OptimalSearch.pos_toReal_invTotalMarginal (toDensityOn hX hπ) (toRegOn hd)
    (hdMeas hX hd hπ) hB

/-- Upper bound `invTotalEffort X μ dy π B ≤ 1 / B` for `B > 0`. -/
theorem invTotalEffort_le_one_div {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} {d dy : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) {π : α → ℝ} (hπ : IsTargetPDF X μ π)
    {B : ℝ} (hB : 0 < B) :
    invTotalEffort X μ dy π B ≤ 1 / B := by
  rw [invTotalEffort_eq_toReal_invTotalMarginal hX hd hπ hB]
  exact OptimalSearch.toReal_invTotalMarginal_le_one_div (toDensityOn hX hπ) (toRegOn hd)
    (hdMeas hX hd hπ) hB

/-- Right-inverse identity `totalEffort X μ dy π (invTotalEffort X μ dy π B) = B` for `B > 0`
when `μ.restrict X` is `σ`-finite. -/
theorem totalEffort_invTotalEffort {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} [SigmaFinite (μ.restrict X)] {d dy : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) {π : α → ℝ} (hπ : IsTargetPDF X μ π)
    {B : ℝ} (hB : 0 < B) :
    totalEffort X μ dy π (invTotalEffort X μ dy π B) = B := by
  obtain ⟨_⟩ := ‹SigmaFinite (μ.restrict X)›
  have hπ' := toDensityOn hX hπ; have hd' := toRegOn hd; have hm := hdMeas hX hd hπ
  have hpos := OptimalSearch.pos_toReal_invTotalMarginal hπ' hd' hm hB
  rw [invTotalEffort_eq_toReal_invTotalMarginal hX hd hπ hB,
    totalEffort_eq_totalInvMarginal hX hd hπ hpos,
    OptimalSearch.ofReal_toReal_invTotalMarginal hπ' hd' hm hB]
  exact OptimalSearch.totalInvMarginal_invTotalMarginal hπ' hd' hm hB.le

/-- Left-inverse identity `invTotalEffort X μ dy π (totalEffort X μ dy π lam) = lam` when
`0 < lam` and `0 < totalEffort X μ dy π lam`. -/
theorem invTotalEffort_totalEffort {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} {d dy : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) {π : α → ℝ} (hπ : IsTargetPDF X μ π)
    {lam : ℝ} (hlam : 0 < lam) (hpos : 0 < totalEffort X μ dy π lam) :
    invTotalEffort X μ dy π (totalEffort X μ dy π lam) = lam := by
  rw [invTotalEffort_eq_toReal_invTotalMarginal hX hd hπ hpos,
    OptimalSearch.invTotalMarginal_eq_ofReal_of_totalInvMarginal_eq (toDensityOn hX hπ)
      (toRegOn hd) (hdMeas hX hd hπ) hpos hlam
      (totalEffort_eq_totalInvMarginal hX hd hπ hlam).symm,
    ENNReal.toReal_ofReal hlam.le]

/-- Uniqueness characterization: if `0 < lam`, `0 < B`, and `totalEffort X μ dy π lam = B`, then
`invTotalEffort X μ dy π B = lam`. -/
theorem invTotalEffort_eq_of_eq {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} {d dy : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) {π : α → ℝ} (hπ : IsTargetPDF X μ π)
    {lam B : ℝ} (hlam : 0 < lam) (hB : 0 < B) (heq : totalEffort X μ dy π lam = B) :
    invTotalEffort X μ dy π B = lam := by
  rw [← heq]
  exact invTotalEffort_totalEffort hX hd hπ hlam (heq ▸ hB)

/-- Strict antitonicity of `invTotalEffort X μ dy π` on `(0, ∞)` when `μ.restrict X` is
`σ`-finite. -/
theorem invTotalEffort_strictAntiOn {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} [SigmaFinite (μ.restrict X)] {d dy : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) {π : α → ℝ} (hπ : IsTargetPDF X μ π) :
    StrictAntiOn (invTotalEffort X μ dy π) (Set.Ioi 0) := fun B₁ hB₁ B₂ hB₂ hlt ↦ by
  obtain ⟨_⟩ := ‹SigmaFinite (μ.restrict X)›
  have hπ' := toDensityOn hX hπ; have hd' := toRegOn hd; have hm := hdMeas hX hd hπ
  rw [invTotalEffort_eq_toReal_invTotalMarginal hX hd hπ hB₁,
    invTotalEffort_eq_toReal_invTotalMarginal hX hd hπ hB₂]
  exact (ENNReal.toReal_lt_toReal (OptimalSearch.invTotalMarginal_ne_top hπ' hd' hm hB₂)
    (OptimalSearch.invTotalMarginal_ne_top hπ' hd' hm hB₁)).mpr
    (OptimalSearch.strictAntiOn_invTotalMarginal hπ' hd' hm hB₁.le hB₂.le hlt)

/-- Asymptotic decay `invTotalEffort X μ dy π B → 0` as `B → ∞`. -/
theorem tendsto_invTotalEffort_atTop {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} {d dy : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) {π : α → ℝ} (hπ : IsTargetPDF X μ π) :
    Tendsto (invTotalEffort X μ dy π) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero ?_ ?_
  · exact Eventually.of_forall fun B ↦ invTotalEffort_nonneg X μ dy π B
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with B hB
    rw [inv_eq_one_div]
    exact invTotalEffort_le_one_div hX hd hπ (by linarith)

end TotalEffort

/-! ### 4. Stone's characterization of uniformly optimal search plans -/

section StoneOptimality

private lemma stoneSearchPlan_eq_waterFillingPlan_of_mem {α : Type*} [MeasurableSpace α]
    {X : Set α} (hX : MeasurableSet X) {μ : Measure α} {d dy : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) {π : α → ℝ} (hπ : IsTargetPDF X μ π) (E : ℝ → ℝ)
    {x : α} (hx : x ∈ X) (t : ℝ) :
    stoneSearchPlan X μ dy π E x t =
      OptimalSearch.waterFillingPlan μ X (X.indicator π) d E x t := by
  rw [OptimalSearch.waterFillingPlan_def]
  rcases le_or_gt (E t) 0 with ht0 | ht_pos
  · rw [stoneSearchPlan_apply_nonpos ht0,
      OptimalSearch.invTotalMarginal_of_nonpos μ X (X.indicator π) d ht0,
      OptimalSearch.invMarginalReturn_top]
  · rw [stoneSearchPlan_apply_pos ht_pos,
      invTotalEffort_eq_toReal_invTotalMarginal hX hd hπ ht_pos,
      invMarg_eq_invMargRet hd hx (hπ.nonneg hx) (OptimalSearch.pos_toReal_invTotalMarginal
        (toDensityOn hX hπ) (toRegOn hd) (hdMeas hX hd hπ) ht_pos),
      OptimalSearch.ofReal_toReal_invTotalMarginal (toDensityOn hX hπ) (toRegOn hd)
        (hdMeas hX hd hπ) ht_pos]

/-- Pointwise Lagrangian optimality inequality: for `x ∈ X`, `0 ≤ π x`, `lam > 0`, and `y ≥ 0`,
`y⋆ = invMarginalAttractiveness dy π x lam` maximizes `d x y * π x - lam * y`. -/
theorem stoneSearchPlan_pointwise_le {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {π : α → ℝ} {x : α} (hx : x ∈ X)
    (hπ : 0 ≤ π x) {lam y : ℝ} (hlam : 0 < lam) (hy : 0 ≤ y) :
    d x y * π x - lam * y ≤
      d x (invMarginalAttractiveness dy π x lam) * π x -
        lam * invMarginalAttractiveness dy π x lam := by
  rw [invMarg_eq_invMargRet hd hx hπ hlam]
  have h := OptimalSearch.lagrangian_le_invMarginalReturn (toRegOn hd) hx
    (by simp [hx, hπ] : 0 ≤ X.indicator π x) (ENNReal.ofReal_pos.mpr hlam) ENNReal.ofReal_ne_top hy
  simpa [hx, ENNReal.toReal_ofReal hlam.le] using h

/-- Budget-class feasibility: under `σ`-finiteness of `μ.restrict X`, regularity of `(d, dy)`,
and monotonicity/nonnegativity of `E` on `[0, ∞)`, `stoneSearchPlan X μ dy π E` belongs to the
budget class `E`. -/
theorem stoneSearchPlan_isBudgetSearchPlan {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} [SigmaFinite (μ.restrict X)]
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {π : α → ℝ}
    (hπ : IsTargetPDF X μ π) {E : ℝ → ℝ} (hE_mono : MonotoneOn E (Set.Ici 0))
    (hE_nonneg : ∀ t ≥ 0, 0 ≤ E t) :
    IsBudgetSearchPlan X μ E (stoneSearchPlan X μ dy π E) := by
  obtain ⟨_⟩ := ‹SigmaFinite (μ.restrict X)›
  have hwf := OptimalSearch.inPlanClass_waterFillingPlan (toDensityOn hX hπ) (toRegOn hd)
    (hdMeas hX hd hπ) hE_nonneg hE_mono
  rw [isBudgetSearchPlan_iff, isSearchPlan_iff]
  refine ⟨⟨fun t ht ↦ ?_, fun x hx t₁ ht₁ t₂ ht₂ hle ↦ ?_⟩, fun t ht ↦ ?_⟩
  · have ha := (hwf.1.1 t ht)
    have hae : (fun x ↦ OptimalSearch.waterFillingPlan μ X (X.indicator π) d E x t)
        =ᵐ[μ.restrict X] fun x ↦ stoneSearchPlan X μ dy π E x t := by
      filter_upwards [ae_restrict_mem hX] with x hx
      exact (stoneSearchPlan_eq_waterFillingPlan_of_mem hX hd hπ E hx t).symm
    exact isAllocation_iff.mpr ⟨ha.2.2.aestronglyMeasurable.congr hae,
      fun x _ ↦ stoneSearchPlan_nonneg X μ dy π E x t, ha.2.2.congr_fun
        (fun _ hx ↦ (stoneSearchPlan_eq_waterFillingPlan_of_mem hX hd hπ E hx t).symm) hX⟩
  · rw [stoneSearchPlan_eq_waterFillingPlan_of_mem hX hd hπ E hx t₁,
      stoneSearchPlan_eq_waterFillingPlan_of_mem hX hd hπ E hx t₂]
    exact hwf.1.2 x hx ht₁ ht₂ hle
  · rw [allocationCost_def, setIntegral_congr_fun hX
      fun x hx ↦ stoneSearchPlan_eq_waterFillingPlan_of_mem hX hd hπ E hx t]
    exact hwf.2 t ht

/-- Stone's theorem: under `σ`-finiteness of `μ.restrict X`, regularity of `(d, dy)`, target
probability density `π`, and monotone nonnegative effort budget `E` on `[0, ∞)`,
`stoneSearchPlan X μ dy π E` is uniformly optimal within the budget class `E`. -/
theorem stoneSearchPlan_isUniformlyOptimal {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} [SigmaFinite (μ.restrict X)]
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {π : α → ℝ}
    (hπ : IsTargetPDF X μ π) {E : ℝ → ℝ} (hE_mono : MonotoneOn E (Set.Ici 0))
    (hE_nonneg : ∀ t ≥ 0, 0 ≤ E t) :
    IsUniformlyOptimal X μ d π E (stoneSearchPlan X μ dy π E) := by
  have hbudget := stoneSearchPlan_isBudgetSearchPlan hX hd hπ hE_mono hE_nonneg
  rw [isUniformlyOptimal_iff]
  refine ⟨hbudget, fun φ hφ t ht ↦ ?_⟩
  have hf_alloc := toAllocOn hX (hφ.isSearchPlan.isAllocation ht)
  have hcost : OptimalSearch.effortCost μ X (X.indicator fun x ↦ φ x t) ≤ E t := by
    rw [OptimalSearch.effortCost_def,
      setIntegral_congr_fun hX fun _ hx ↦ indicator_of_mem hx _, ← allocationCost_def]
    exact (hφ.cost_eq ht).le
  have hle := OptimalSearch.subjectiveDetectionProb_le_waterFillingPlan (toDensityOn hX hπ)
    (toRegOn hd) (hdMeas hX hd hπ) (hE_nonneg t ht) hf_alloc hcost
  have h1 : detectionProb X μ d π (fun x ↦ φ x t) = OptimalSearch.subjectiveDetectionProb μ X
      (X.indicator π) d (X.indicator fun x ↦ φ x t) := by
    rw [detectionProb_def, OptimalSearch.subjectiveDetectionProb_def]
    exact setIntegral_congr_fun hX fun x hx ↦ by simp [hx]
  have h2 : detectionProb X μ d π (fun x ↦ stoneSearchPlan X μ dy π E x t) =
      OptimalSearch.subjectiveDetectionProb μ X (X.indicator π) d
        (fun x ↦ OptimalSearch.waterFillingPlan μ X (X.indicator π) d E x t) := by
    rw [detectionProb_def, OptimalSearch.subjectiveDetectionProb_def]
    exact setIntegral_congr_fun hX fun x hx ↦ by
      simp [hx, stoneSearchPlan_eq_waterFillingPlan_of_mem hX hd hπ E hx t]
  rw [h1, h2]
  exact hle

end StoneOptimality

/-! ### 5. Posterior target density updates and unit-interval witness -/

section PosteriorUpdates

/-- Strict positivity `0 < posteriorDenom X μ d π (stoneSearchPlan X μ dy π E) T` of the
non-detection denominator under the Stone search plan for `T ≥ 0`. -/
theorem posteriorDenom_stoneSearchPlan_pos {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} [SigmaFinite (μ.restrict X)]
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {π : α → ℝ}
    (hπ : IsTargetPDF X μ π) {E : ℝ → ℝ} (_ : MonotoneOn E (Set.Ici 0))
    (_ : ∀ t ≥ 0, 0 ≤ E t) {T : ℝ} (_ : 0 ≤ T) :
    0 < posteriorDenom X μ d π (stoneSearchPlan X μ dy π E) T := by
  obtain ⟨_⟩ := ‹SigmaFinite (μ.restrict X)›
  have hpos := OptimalSearch.posteriorDenom_waterFillingPlan_pos (toDensityOn hX hπ) (toRegOn hd)
    (hdMeas hX hd hπ) E T
  have heq : posteriorDenom X μ d π (stoneSearchPlan X μ dy π E) T =
      OptimalSearch.posteriorDenom μ X (X.indicator π) d
        (OptimalSearch.waterFillingPlan μ X (X.indicator π) d E) T := by
    rw [posteriorDenom_def, OptimalSearch.posteriorDenom_def]
    exact setIntegral_congr_fun hX fun x hx ↦ by
      simp [hx, stoneSearchPlan_eq_waterFillingPlan_of_mem hX hd hπ E hx T]
  exact heq ▸ hpos

/-- Outside the searched region `searchedRegion X μ dy π E T`, the Stone search plan allocates zero
effort and the Bayesian posterior density reduces to `π x / Z_T`. -/
theorem posteriorDensity_stoneSearchPlan_eq_on_compl {α : Type*} [MeasurableSpace α]
    {X : Set α} {μ : Measure α} {d dy : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) {π : α → ℝ} (hπ : IsTargetPDF X μ π)
    (E : ℝ → ℝ) (T : ℝ) {x : α} (hx : x ∈ X \ searchedRegion X μ dy π E T) :
    posteriorDensity X μ d π (stoneSearchPlan X μ dy π E) T x =
      π x / posteriorDenom X μ d π (stoneSearchPlan X μ dy π E) T := by
  have hgt : π x * dy x 0 < invTotalEffort X μ dy π (E T) := by
    by_contra! hle
    exact hx.2 (mem_searchedRegion_iff.mpr
      ⟨hx.1, by simpa [marginalAttractiveness_apply] using hle⟩)
  have hplan_zero : stoneSearchPlan X μ dy π E x T = 0 := by
    rcases le_or_gt (E T) 0 with hET | hET
    · exact stoneSearchPlan_apply_nonpos hET
    · rw [stoneSearchPlan_apply_pos hET]
      exact invMarginalAttractiveness_eq_zero_of_gt hd hx.1 (hπ.nonneg hx.1) hgt
  rw [posteriorDensity_apply, hplan_zero, hd.zero hx.1, sub_zero, one_mul]

/-- For exponential detection `expDetection α` (`α > 0`) and `E T > 0`, the Bayesian posterior
density is spatially constant across `searchedRegion X μ (expDetectionDeriv α) π E T`, equal to
`(invTotalEffort X μ (expDetectionDeriv α) π (E T) / α) / Z_T`. -/
theorem posteriorDensity_stoneSearchPlan_eq_on_searched_expDetection
    {β : Type*} [MeasurableSpace β] {X : Set β} (hX : MeasurableSet X)
    {μ : Measure β} [SigmaFinite (μ.restrict X)] {α : ℝ} (hα : 0 < α)
    {π : β → ℝ} (hπ : IsTargetPDF X μ π) {E : ℝ → ℝ} {T : ℝ} (hET : 0 < E T)
    {x : β} (hx : x ∈ searchedRegion X μ (expDetectionDeriv α) π E T) :
    posteriorDensity X μ (expDetection α) π
        (stoneSearchPlan X μ (expDetectionDeriv α) π E) T x =
      (invTotalEffort X μ (expDetectionDeriv α) π (E T) / α) /
        posteriorDenom X μ (expDetection α) π
          (stoneSearchPlan X μ (expDetectionDeriv α) π E) T := by
  obtain ⟨_⟩ := ‹SigmaFinite (μ.restrict X)›
  obtain ⟨hxX, hxle⟩ := mem_searchedRegion_iff.mp hx
  have hd := isRegularDetection_expDetection X hα
  have hπ' := toDensityOn hX hπ
  have hinv := invTotalEffort_eq_toReal_invTotalMarginal hX hd hπ hET
  have hfun : expDetection α = fun (_ : β) (y : ℝ) ↦ 1 - Real.exp (-α * y) :=
    funext fun _ ↦ funext fun _ ↦ expDetection_apply α _ _
  have hinv' : invTotalEffort X μ (expDetectionDeriv α) π (E T) =
      (OptimalSearch.invTotalMarginal μ X (X.indicator π)
        (fun _ y ↦ 1 - Real.exp (-α * y)) (E T)).toReal := by
    rw [hinv, hfun]
  have hm := hdMeas hX hd hπ
  simp_rw [hfun] at hm
  have hmem : x ∈ OptimalSearch.searchedRegion μ X (X.indicator π)
      (fun _ y ↦ 1 - Real.exp (-α * y)) E T := by
    refine OptimalSearch.mem_searchedRegion_iff.mpr ⟨hxX, ?_⟩
    rw [OptimalSearch.marginalReturn_of_mem hxX, indicator_of_mem hxX,
      OptimalSearch.detectionDeriv_one_sub_exp α x le_rfl,
      ← OptimalSearch.ofReal_toReal_invTotalMarginal hπ'
        (OptimalSearch.isRegularDetectionOn_one_sub_exp X hα) hm hET]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hinv']
    simpa [marginalAttractiveness_apply, expDetectionDeriv_apply, mul_comm] using hxle
  have heq_post := OptimalSearch.posteriorDensity_waterFillingPlan_eq_on_searched_one_sub_exp hπ' hα
    hmem
  have hdenom : posteriorDenom X μ (expDetection α) π
      (stoneSearchPlan X μ (expDetectionDeriv α) π E) T =
      OptimalSearch.posteriorDenom μ X (X.indicator π) (fun _ y ↦ 1 - Real.exp (-α * y))
        (OptimalSearch.waterFillingPlan μ X (X.indicator π)
          (fun _ y ↦ 1 - Real.exp (-α * y)) E) T := by
    rw [posteriorDenom_def, OptimalSearch.posteriorDenom_def]
    exact setIntegral_congr_fun hX fun z hz ↦ by
      simp [hz, stoneSearchPlan_eq_waterFillingPlan_of_mem hX hd hπ E hz T, hfun]
  have hplan := stoneSearchPlan_eq_waterFillingPlan_of_mem hX hd hπ E hxX T
  rw [posteriorDensity_apply, hplan, hdenom, hfun, hinv']
  simpa [OptimalSearch.posteriorDensity_apply, hxX] using heq_post

/-- Explicit unit-interval witness: on `X = Set.Icc (0 : ℝ) 1` with Lebesgue measure `volume`,
uniform target density `π = fun _ ↦ 1`, unit-rate exponential detection `d = expDetection 1`, and
linear effort budget `E = fun t ↦ t`, the Stone search plan satisfies
`stoneSearchPlan ... x t = t` for all `t ≥ 0`. -/
theorem expUnitInterval_stoneSearchPlan_eq (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    stoneSearchPlan (Set.Icc (0 : ℝ) 1) volume (expDetectionDeriv 1) (fun _ ↦ 1) (fun t ↦ t) x t =
      t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact stoneSearchPlan_apply_nonpos le_rfl
  · have hπ_unit : IsTargetPDF (Set.Icc (0 : ℝ) 1) volume (fun _ ↦ 1) := by
      refine IsTargetPDF.of_measurable measurable_const (fun _ _ ↦ zero_le_one) ?_
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, sub_zero,
        ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]
    have hd_exp := isRegularDetection_expDetection (Set.Icc (0 : ℝ) 1) zero_lt_one
    have hexp_le : Real.exp (-t) ≤ 1 * (1 : ℝ) := by rw [one_mul, Real.exp_le_one_iff]; linarith
    have hcongr : ∀ y : ℝ,
        invMarginalAttractiveness (expDetectionDeriv 1) (fun _ ↦ 1) y (Real.exp (-t)) = t := by
      intro y
      rw [invMarginalAttractiveness_expDetection (π := fun _ : ℝ ↦ (1 : ℝ)) zero_lt_one zero_le_one
        (Real.exp_pos (-t)), ite_eq_left_of_eq_true _ _ (eq_true hexp_le)]
      simp
    have hQ_eq : totalEffort (Set.Icc (0 : ℝ) 1) volume (expDetectionDeriv 1) (fun _ ↦ 1)
        (Real.exp (-t)) = t := by
      rw [totalEffort_def]; simp_rw [hcongr]
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, sub_zero,
        ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]
    have hQinv_eq := invTotalEffort_eq_of_eq measurableSet_Icc hd_exp hπ_unit (Real.exp_pos (-t))
      ht_pos hQ_eq
    rw [stoneSearchPlan_apply_pos ht_pos, hQinv_eq, hcongr]

/-- Explicit unit-interval witness: on `X = Set.Icc (0 : ℝ) 1` with Lebesgue measure `volume`,
uniform target density `π = fun _ ↦ 1`, unit-rate exponential detection `d = expDetection 1`, and
linear effort budget `E = fun t ↦ t`, the uniform plan `fun _ t ↦ t` achieves detection probability
`1 - Real.exp (-t)` at time `t`. -/
theorem expUnitInterval_detectionProb_eq (t : ℝ) :
    detectionProb (Set.Icc (0 : ℝ) 1) volume (expDetection 1) (fun _ ↦ 1) (fun _ ↦ t) =
      1 - Real.exp (-t) := by
  rw [detectionProb_def]
  simp only [expDetection_apply, neg_mul, one_mul, mul_one]
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]

/-- Explicit unit-interval witness: on `X = Set.Icc (0 : ℝ) 1` with Lebesgue measure `volume`,
uniform target density `π = fun _ ↦ 1`, unit-rate exponential detection `d = expDetection 1`, and
linear effort budget `E = fun t ↦ t`, the uniform plan `fun _ t ↦ t` is uniformly optimal. -/
theorem expUnitInterval_isUniformlyOptimal :
    IsUniformlyOptimal (Set.Icc (0 : ℝ) 1) volume (expDetection 1) (fun _ ↦ 1) (fun t ↦ t)
      (fun _ t ↦ t) := by
  have hπ_unit : IsTargetPDF (Set.Icc (0 : ℝ) 1) volume (fun _ ↦ 1) := by
    refine IsTargetPDF.of_measurable measurable_const (fun _ _ ↦ zero_le_one) ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]
  have hd_exp := isRegularDetection_expDetection (Set.Icc (0 : ℝ) 1) zero_lt_one
  have hstone := stoneSearchPlan_isUniformlyOptimal measurableSet_Icc hd_exp hπ_unit
    (fun _ _ _ _ hle ↦ hle) (fun _ ht ↦ ht)
  rw [isUniformlyOptimal_iff, isBudgetSearchPlan_iff, isSearchPlan_iff]
  refine ⟨⟨⟨fun t ht ↦ ?_, fun _ _ _ _ _ _ hle ↦ hle⟩, fun t _ ↦ ?_⟩, fun φ hφ t ht ↦ ?_⟩
  · exact IsAllocation.of_measurable measurable_const (fun _ _ ↦ ht)
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  · rw [allocationCost_def, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
      sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]
  · have hfun : (fun x ↦ stoneSearchPlan (Set.Icc (0 : ℝ) 1) volume (expDetectionDeriv 1)
        (fun _ ↦ 1) (fun t ↦ t) x t) = fun _ ↦ t :=
      funext fun x ↦ expUnitInterval_stoneSearchPlan_eq x ht
    exact hfun ▸ hstone.le hφ ht

end PosteriorUpdates

end Optimization
