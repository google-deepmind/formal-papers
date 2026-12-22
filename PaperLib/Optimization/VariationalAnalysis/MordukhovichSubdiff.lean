/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import Mathlib.Analysis.Normed.Module.WeakDual

import PaperLib.Optimization.Convex.FenchelRockafellar
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Weak-* Mordukhovich Subdifferentials, Singular Subdifferentials, and SNC/SNEC Properties

Weak-* Mordukhovich limiting variational calculus on real seminormed, normed, and Banach spaces,
extending `NormalCone` and `LimitingSubdiff` to infinite-dimensional weak-* sequential limits:

1. **Analytic $\varepsilon$-subdifferentials and $\varepsilon$-normal sets**:
   `analyticEpsSubdiff` and `epsNormalSet`, with monotonicity, $\varepsilon = 0$ Fréchet
   coincidence, dual-norm perturbation stability, scaling, and metric characterizations.
2. **Weak-* Mordukhovich limiting constructions**: `mordukhovichSubdiff`,
   `mordukhovichSubdiffReal`, `singularSubdiff`, `singularSubdiffReal`, `mordukhovichNormalCone`,
   and `IsWeakStarNormallyRegularAt`, with inclusions, scaling, and localization.
3. **Sequential normal compactness (SNC and SNEC)**: `IsSNCAt`, `epigraphSet`, `IsSNECAt`, and
   `IsSNECAtReal`, with finite-dimensional validity and locally Lipschitz vanishing/SNEC theorems.
4. **Calculus, convex exactness, and constrained optimality**: Fréchet-derivative bridges, convex
   subdifferential and normal-cone exactness, and constrained convex global optimality `iff`.
5. **`[Nontrivial]` separation witnesses**: positive and negative witnesses for all six concepts,
   including infinite-dimensional $\ell^1$ failures of SNC and SNEC.

## Main declarations

- `VariationalAnalysis.analyticEpsSubdiff`, `VariationalAnalysis.epsNormalSet`,
  `VariationalAnalysis.mordukhovichSubdiff`, `VariationalAnalysis.mordukhovichSubdiffReal`,
  `VariationalAnalysis.singularSubdiff`, `VariationalAnalysis.singularSubdiffReal`,
  `VariationalAnalysis.mordukhovichNormalCone`, `VariationalAnalysis.IsWeakStarNormallyRegularAt`,
  `VariationalAnalysis.IsSNCAt`, `VariationalAnalysis.epigraphSet`,
  `VariationalAnalysis.IsSNECAt`, `VariationalAnalysis.IsSNECAtReal`.
- `VariationalAnalysis.isSNCAt_of_finiteDimensional`,
  `VariationalAnalysis.isSNECAt_of_finiteDimensional`,
  `VariationalAnalysis.singularSubdiffReal_subset_singleton_zero_of_lipschitzOnWith`,
  `VariationalAnalysis.isSNECAtReal_of_lipschitzOnWith`,
  `VariationalAnalysis.mordukhovichSubdiff_eq_subdifferential_of_convex_epigraph`,
  `VariationalAnalysis.mordukhovichSubdiff_eq_frechetSubdiff_of_convex_epigraph`,
  `VariationalAnalysis.mordukhovichSubdiffReal_eq_subdifferential_of_convexOn`,
  `VariationalAnalysis.mordukhovichNormalCone_eq_frechetNormalCone_of_convex`,
  `VariationalAnalysis.isMinOn_iff_zero_mem_mordukhovichSubdiff_add_normalCone_of_convex`,
  `VariationalAnalysis.isMinOn_iff_zero_mem_mordukhovichSubdiffReal_add_normalCone_of_convex`.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal Pointwise

namespace VariationalAnalysis

private lemma opNorm_le_of_apply_le {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {ξ : StrongDual ℝ X} {C : ℝ} (hC : 0 ≤ C) (h : ∀ v : X, ξ v ≤ C * ‖v‖) : ‖ξ‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by have h' := h (-v); rw [ξ.map_neg, norm_neg] at h'; linarith, h v⟩

private lemma tendsto_eval_sub_zero_of_norm_le {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {u : ℕ → X} {xBar : X} {η : ℕ → StrongDual ℝ X} {C : ℝ}
    (hu : Tendsto u atTop (𝓝 xBar)) (hC : ∀ᶠ n in atTop, ‖η n‖ ≤ C) :
    Tendsto (fun n ↦ η n (xBar - u n)) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
  have hbd : ∀ᶠ n in atTop, ‖η n (xBar - u n)‖ ≤ C * ‖xBar - u n‖ :=
    hC.mono fun n hn ↦ ((η n).le_opNorm _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  have hxu : Tendsto (fun n ↦ ‖xBar - u n‖) atTop (𝓝 0) := by
    simpa [norm_sub_rev] using tendsto_zero_iff_norm_tendsto_zero.1
      (by simpa using hu.sub_const xBar : Tendsto (fun n ↦ u n - xBar) atTop (𝓝 0))
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd
    (by simpa using hxu.const_mul C)

/-! ### Analytic $\varepsilon$-Subdifferential and $\varepsilon$-Normal Set -/

section AnalyticEps

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Analytic $\varepsilon$-subdifferential of `f : X → EReal` at `x : X`, empty if `ε < 0` or
`f x ∈ {⊥, ⊤}`, consisting of `ξ` with `(f x).toReal + ξ (y - x) - (ε + η) * ‖y - x‖ ≤ f y`
eventually near `x` for all `η > 0`. -/
def analyticEpsSubdiff (ε : ℝ) (f : X → EReal) (x : X) : Set (StrongDual ℝ X) :=
  {ξ | 0 ≤ ε ∧ f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ η > (0 : ℝ), ∀ᶠ y in 𝓝 x,
    (((f x).toReal + ξ (y - x) - (ε + η) * ‖y - x‖ : ℝ) : EReal) ≤ f y}

/-- Definitional unfolding of `VariationalAnalysis.analyticEpsSubdiff`. -/
theorem analyticEpsSubdiff_def (ε : ℝ) (f : X → EReal) (x : X) :
    analyticEpsSubdiff ε f x = {ξ | 0 ≤ ε ∧ f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ η > (0 : ℝ), ∀ᶠ y in 𝓝 x,
      (((f x).toReal + ξ (y - x) - (ε + η) * ‖y - x‖ : ℝ) : EReal) ≤ f y} := rfl

/-- Membership characterization for `VariationalAnalysis.analyticEpsSubdiff`. -/
@[simp, grind =]
theorem mem_analyticEpsSubdiff_iff {ε : ℝ} {f : X → EReal} {x : X} {ξ : StrongDual ℝ X} :
    ξ ∈ analyticEpsSubdiff ε f x ↔ 0 ≤ ε ∧ f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ η > (0 : ℝ), ∀ᶠ y in 𝓝 x,
      (((f x).toReal + ξ (y - x) - (ε + η) * ‖y - x‖ : ℝ) : EReal) ≤ f y := Iff.rfl

/-- Characterization of `analyticEpsSubdiff` for a coerced real function. -/
theorem mem_analyticEpsSubdiff_coe_iff {ε : ℝ} {g : X → ℝ} {x : X} {ξ : StrongDual ℝ X} :
    ξ ∈ analyticEpsSubdiff ε (fun z ↦ (g z : EReal)) x ↔
      0 ≤ ε ∧ ∀ η > (0 : ℝ), ∀ᶠ y in 𝓝 x, g x + ξ (y - x) - (ε + η) * ‖y - x‖ ≤ g y := by
  simp only [mem_analyticEpsSubdiff_iff, ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top,
    not_false_eq_true, true_and, EReal.toReal_coe, EReal.coe_le_coe_iff]

/-- Monotonicity of `analyticEpsSubdiff` in the precision parameter `ε`. -/
theorem analyticEpsSubdiff_mono {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (f : X → EReal) (x : X) :
    analyticEpsSubdiff ε₁ f x ⊆ analyticEpsSubdiff ε₂ f x := by
  rintro ξ ⟨h0, hbot, htop, hineq⟩
  refine ⟨h0.trans hε, hbot, htop, fun η hη ↦ (hineq η hη).mono fun y hy ↦ le_trans ?_ hy⟩
  rw [EReal.coe_le_coe_iff]
  linarith [mul_le_mul_of_nonneg_right (show ε₁ + η ≤ ε₂ + η by linarith) (norm_nonneg (y - x))]

/-- At `ε = 0`, `analyticEpsSubdiff 0 f x` equals `frechetSubdiff f x`. -/
@[simp]
theorem analyticEpsSubdiff_zero_eq_frechetSubdiff (f : X → EReal) (x : X) :
    analyticEpsSubdiff 0 f x = frechetSubdiff f x := by
  ext ξ; simp [mem_analyticEpsSubdiff_iff, mem_frechetSubdiff_iff]

/-- Where `f x = ⊥`, `analyticEpsSubdiff ε f x` is empty. -/
theorem analyticEpsSubdiff_of_eq_bot {ε : ℝ} {f : X → EReal} {x : X} (hx : f x = ⊥) :
    analyticEpsSubdiff ε f x = ∅ := eq_empty_of_forall_notMem fun _ hξ ↦ hξ.2.1 hx

/-- Where `f x = ⊤`, `analyticEpsSubdiff ε f x` is empty. -/
theorem analyticEpsSubdiff_of_eq_top {ε : ℝ} {f : X → EReal} {x : X} (hx : f x = ⊤) :
    analyticEpsSubdiff ε f x = ∅ := eq_empty_of_forall_notMem fun _ hξ ↦ hξ.2.2.1 hx

/-- Dual-norm perturbation stability of `analyticEpsSubdiff`. -/
theorem mem_analyticEpsSubdiff_of_norm_sub_le {ε δ : ℝ} {f : X → EReal} {x : X}
    {ξ₁ ξ₂ : StrongDual ℝ X} (hξ₁ : ξ₁ ∈ analyticEpsSubdiff ε f x) (hδ : ‖ξ₂ - ξ₁‖ ≤ δ) :
    ξ₂ ∈ analyticEpsSubdiff (ε + δ) f x := by
  refine ⟨add_nonneg hξ₁.1 ((norm_nonneg (ξ₂ - ξ₁)).trans hδ), hξ₁.2.1, hξ₁.2.2.1,
    fun η hη ↦ (hξ₁.2.2.2 η hη).mono fun y hy ↦ le_trans ?_ hy⟩
  rw [EReal.coe_le_coe_iff]
  have hdiff : ξ₂ (y - x) - ξ₁ (y - x) ≤ δ * ‖y - x‖ :=
    ((Real.le_norm_self ((ξ₂ - ξ₁) (y - x))).trans ((ξ₂ - ξ₁).le_opNorm _)).trans
      (mul_le_mul_of_nonneg_right hδ (norm_nonneg _))
  linarith

/-- Analytic $\varepsilon$-normal set to `S : Set X` at `x : X`:
`analyticEpsSubdiff ε (charIndicator S) x`. -/
noncomputable def epsNormalSet (ε : ℝ) (S : Set X) (x : X) : Set (StrongDual ℝ X) :=
  analyticEpsSubdiff ε (charIndicator S) x

/-- Definitional unfolding of `VariationalAnalysis.epsNormalSet`. -/
theorem epsNormalSet_def (ε : ℝ) (S : Set X) (x : X) :
    epsNormalSet ε S x = analyticEpsSubdiff ε (charIndicator S) x := rfl

/-- Membership characterization for `VariationalAnalysis.epsNormalSet`. -/
@[simp, grind =]
theorem mem_epsNormalSet_iff {ε : ℝ} {S : Set X} {x : X} {ξ : StrongDual ℝ X} :
    ξ ∈ epsNormalSet ε S x ↔
      0 ≤ ε ∧ x ∈ S ∧ ∀ η > (0 : ℝ), ∀ᶠ y in 𝓝[S] x, ξ (y - x) ≤ (ε + η) * ‖y - x‖ := by
  rw [epsNormalSet_def, mem_analyticEpsSubdiff_iff]
  simp only [charIndicator_ne_bot, ne_eq, charIndicator_eq_top_iff, not_not, not_false_eq_true,
    true_and]
  refine and_congr_right fun _ ↦ and_congr_right fun hx ↦ forall₂_congr fun η _ ↦ ?_
  rw [eventually_nhdsWithin_iff]
  refine Filter.eventually_congr (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ S
  · simp only [charIndicator_of_mem hx, EReal.toReal_zero, zero_add, charIndicator_of_mem hy,
      hy, true_implies]
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff, sub_nonpos]
  · simp [hy]

/-- Metric `ε`-`δ` characterization of `VariationalAnalysis.epsNormalSet`. -/
theorem mem_epsNormalSet_iff_exists_pos {ε : ℝ} {S : Set X} {x : X} {ξ : StrongDual ℝ X} :
    ξ ∈ epsNormalSet ε S x ↔ 0 ≤ ε ∧ x ∈ S ∧ ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ y ∈ S, ‖y - x‖ < δ → ξ (y - x) ≤ (ε + η) * ‖y - x‖ := by
  rw [mem_epsNormalSet_iff]
  refine and_congr_right' (and_congr_right' (forall₂_congr fun η _ ↦ ?_))
  rw [Metric.nhdsWithin_basis_ball.eventually_iff]
  exact exists_congr fun δ ↦ and_congr_right'
    ⟨fun h y hyS hd ↦ h ⟨by simpa [dist_eq_norm] using hd, hyS⟩,
      fun h _ ⟨hd, hyS⟩ ↦ h _ hyS (by simpa [dist_eq_norm] using hd)⟩

/-- At `ε = 0`, `epsNormalSet 0 S x` equals `frechetNormalCone S x`. -/
@[simp]
theorem epsNormalSet_zero_eq_frechetNormalCone (S : Set X) (x : X) :
    epsNormalSet 0 S x = frechetNormalCone S x := by
  ext ξ; simp [mem_epsNormalSet_iff, mem_frechetNormalCone_iff]

/-- Monotonicity of `epsNormalSet` in the precision parameter `ε`. -/
theorem epsNormalSet_mono {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (S : Set X) (x : X) :
    epsNormalSet ε₁ S x ⊆ epsNormalSet ε₂ S x := analyticEpsSubdiff_mono hε (charIndicator S) x

/-- `0 ∈ epsNormalSet ε S x` if and only if `0 ≤ ε` and `x ∈ S`. -/
@[grind =]
theorem zero_mem_epsNormalSet_iff {ε : ℝ} {S : Set X} {x : X} :
    (0 : StrongDual ℝ X) ∈ epsNormalSet ε S x ↔ 0 ≤ ε ∧ x ∈ S := by
  rw [mem_epsNormalSet_iff]
  exact ⟨fun ⟨hε, hx, _⟩ ↦ ⟨hε, hx⟩, fun ⟨hε, hx⟩ ↦ ⟨hε, hx, fun η hη ↦
    Eventually.of_forall fun y ↦ by change (0 : ℝ) ≤ (ε + η) * ‖y - x‖; positivity⟩⟩

/-- Scaling `ξ ∈ epsNormalSet ε S x` by `c ≥ 0` yields `c • ξ ∈ epsNormalSet (c * ε) S x`. -/
theorem smul_mem_epsNormalSet {ε c : ℝ} {S : Set X} {x : X} {ξ : StrongDual ℝ X}
    (hc : 0 ≤ c) (hξ : ξ ∈ epsNormalSet ε S x) : c • ξ ∈ epsNormalSet (c * ε) S x := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [zero_smul, zero_mul, zero_mem_epsNormalSet_iff]
    exact ⟨le_rfl, (mem_epsNormalSet_iff.1 hξ).2.1⟩
  · rw [mem_epsNormalSet_iff] at hξ ⊢
    refine ⟨mul_nonneg hc hξ.1, hξ.2.1, fun η hη ↦ ?_⟩
    filter_upwards [hξ.2.2 (η / c) (div_pos hη hc_pos)] with y hy
    change c * ξ (y - x) ≤ (c * ε + η) * ‖y - x‖
    have hmul := mul_le_mul_of_nonneg_left hy hc
    have heq : c * ((ε + η / c) * ‖y - x‖) = (c * ε + η) * ‖y - x‖ := by field_simp
    linarith

/-- Dual-norm perturbation stability of `epsNormalSet`. -/
theorem mem_epsNormalSet_of_norm_sub_le {ε δ : ℝ} {S : Set X} {x : X}
    {ξ₁ ξ₂ : StrongDual ℝ X} (hξ₁ : ξ₁ ∈ epsNormalSet ε S x) (hδ : ‖ξ₂ - ξ₁‖ ≤ δ) :
    ξ₂ ∈ epsNormalSet (ε + δ) S x := mem_analyticEpsSubdiff_of_norm_sub_le hξ₁ hδ

/-- Outside `S`, `epsNormalSet ε S x` is empty. -/
theorem epsNormalSet_of_notMem {ε : ℝ} {S : Set X} {x : X} (hx : x ∉ S) :
    epsNormalSet ε S x = ∅ := analyticEpsSubdiff_of_eq_top (charIndicator_of_notMem hx)

end AnalyticEps

/-! ### Weak-* Mordukhovich Subdifferential, Singular Subdifferential, and Normal Cone -/

section WeakStarMordukhovich

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Weak-* Mordukhovich limiting subdifferential of `f : X → EReal` at `xBar : X`: weak-*
sequential limits of `η n ∈ analyticEpsSubdiff (ε n) f (u n)` along `0 ≤ ε n → 0`, `u n → xBar`,
and `f (u n) → f xBar` (empty if `f xBar ∈ {⊥, ⊤}`). -/
def mordukhovichSubdiff (f : X → EReal) (xBar : X) : Set (StrongDual ℝ X) :=
  {ξ | f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧ ∃ (u : ℕ → X) (ε : ℕ → ℝ) (η : ℕ → StrongDual ℝ X),
    (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧ Tendsto u atTop (𝓝 xBar) ∧
      Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f xBar)) ∧
      (∀ n, η n ∈ analyticEpsSubdiff (ε n) f (u n)) ∧
      Tendsto (fun n ↦ WeakDual.toStrongDual.symm (η n)) atTop
        (𝓝 (WeakDual.toStrongDual.symm ξ))}

/-- Definitional unfolding of `VariationalAnalysis.mordukhovichSubdiff`. -/
theorem mordukhovichSubdiff_def (f : X → EReal) (xBar : X) :
    mordukhovichSubdiff f xBar =
      {ξ | f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧ ∃ (u : ℕ → X) (ε : ℕ → ℝ) (η : ℕ → StrongDual ℝ X),
        (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧ Tendsto u atTop (𝓝 xBar) ∧
          Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f xBar)) ∧
          (∀ n, η n ∈ analyticEpsSubdiff (ε n) f (u n)) ∧
          Tendsto (fun n ↦ WeakDual.toStrongDual.symm (η n)) atTop
            (𝓝 (WeakDual.toStrongDual.symm ξ))} := rfl

/-- Membership characterization for `VariationalAnalysis.mordukhovichSubdiff`. -/
@[simp, grind =]
theorem mem_mordukhovichSubdiff_iff {f : X → EReal} {xBar : X} {ξ : StrongDual ℝ X} :
    ξ ∈ mordukhovichSubdiff f xBar ↔
      f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧ ∃ (u : ℕ → X) (ε : ℕ → ℝ) (η : ℕ → StrongDual ℝ X),
        (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧ Tendsto u atTop (𝓝 xBar) ∧
          Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f xBar)) ∧
          (∀ n, η n ∈ analyticEpsSubdiff (ε n) f (u n)) ∧
          Tendsto (fun n ↦ WeakDual.toStrongDual.symm (η n)) atTop
            (𝓝 (WeakDual.toStrongDual.symm ξ)) := Iff.rfl

/-- Every Fréchet subgradient belongs to `mordukhovichSubdiff f xBar`. -/
theorem frechetSubdiff_subset_mordukhovichSubdiff (f : X → EReal) (xBar : X) :
    frechetSubdiff f xBar ⊆ mordukhovichSubdiff f xBar := fun ξ hξ ↦
  ⟨hξ.1, hξ.2.1, fun _ ↦ xBar, fun _ ↦ 0, fun _ ↦ ξ, fun _ ↦ le_rfl, tendsto_const_nhds,
    tendsto_const_nhds, tendsto_const_nhds,
    fun _ ↦ by simpa [analyticEpsSubdiff_zero_eq_frechetSubdiff] using hξ, tendsto_const_nhds⟩

/-- Every norm-limiting subgradient in `limitingSubdiff f xBar` belongs to
`mordukhovichSubdiff f xBar`. -/
theorem limitingSubdiff_subset_mordukhovichSubdiff (f : X → EReal) (xBar : X) :
    limitingSubdiff f xBar ⊆ mordukhovichSubdiff f xBar := by
  rintro ξ ⟨hbot, htop, u, η, hmem, hu, hval, hη⟩
  have hval_ereal : Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f xBar)) := by
    have hcoe := (continuous_coe_real_ereal.tendsto (f xBar).toReal).comp hval
    rw [EReal.coe_toReal htop hbot] at hcoe
    exact hcoe.congr fun n ↦ EReal.coe_toReal (hmem n).2.1 (hmem n).1
  exact ⟨hbot, htop, u, fun _ ↦ 0, η, fun _ ↦ le_rfl, tendsto_const_nhds, hu, hval_ereal,
    fun n ↦ by simpa [analyticEpsSubdiff_zero_eq_frechetSubdiff] using hmem n,
    (NormedSpace.Dual.toWeakDual_continuous.tendsto ξ).comp hη⟩

/-- Where `f xBar = ⊥`, `mordukhovichSubdiff f xBar` is empty. -/
theorem mordukhovichSubdiff_of_eq_bot {f : X → EReal} {xBar : X} (hx : f xBar = ⊥) :
    mordukhovichSubdiff f xBar = ∅ := eq_empty_of_forall_notMem fun _ hξ ↦ hξ.1 hx

/-- Where `f xBar = ⊤`, `mordukhovichSubdiff f xBar` is empty. -/
theorem mordukhovichSubdiff_of_eq_top {f : X → EReal} {xBar : X} (hx : f xBar = ⊤) :
    mordukhovichSubdiff f xBar = ∅ := eq_empty_of_forall_notMem fun _ hξ ↦ hξ.2.1 hx

/-- Weak-* Mordukhovich subdifferential of a real-valued function `f : X → ℝ` at `xBar : X`. -/
def mordukhovichSubdiffReal (f : X → ℝ) (xBar : X) : Set (StrongDual ℝ X) :=
  mordukhovichSubdiff (fun x ↦ (f x : EReal)) xBar

/-- Definitional unfolding of `VariationalAnalysis.mordukhovichSubdiffReal`. -/
theorem mordukhovichSubdiffReal_def (f : X → ℝ) (xBar : X) :
    mordukhovichSubdiffReal f xBar = mordukhovichSubdiff (fun x ↦ (f x : EReal)) xBar := rfl

/-- Membership characterization for `VariationalAnalysis.mordukhovichSubdiffReal`. -/
@[simp, grind =]
theorem mem_mordukhovichSubdiffReal_iff {f : X → ℝ} {xBar : X} {ξ : StrongDual ℝ X} :
    ξ ∈ mordukhovichSubdiffReal f xBar ↔
      ∃ (u : ℕ → X) (ε : ℕ → ℝ) (η : ℕ → StrongDual ℝ X),
        (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧ Tendsto u atTop (𝓝 xBar) ∧
          Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f xBar)) ∧
          (∀ n, η n ∈ analyticEpsSubdiff (ε n) (fun x ↦ (f x : EReal)) (u n)) ∧
          Tendsto (fun n ↦ WeakDual.toStrongDual.symm (η n)) atTop
            (𝓝 (WeakDual.toStrongDual.symm ξ)) := by
  rw [mordukhovichSubdiffReal_def, mem_mordukhovichSubdiff_iff]
  simp only [ne_eq, EReal.coe_ne_bot, not_false_eq_true, EReal.coe_ne_top, true_and,
    EReal.tendsto_coe]

/-- Weak-* singular (horizon) subdifferential of `f : X → EReal` at `xBar : X`: weak-* sequential
limits of `lam n • η n` along `0 ≤ lam n → 0`, `0 ≤ ε n → 0`, `u n → xBar`, `f (u n) → f xBar`,
and `η n ∈ analyticEpsSubdiff (ε n) f (u n)`. -/
def singularSubdiff (f : X → EReal) (xBar : X) : Set (StrongDual ℝ X) :=
  {ξ | f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧ ∃ (u : ℕ → X) (ε lam : ℕ → ℝ) (η : ℕ → StrongDual ℝ X),
    (∀ n, 0 ≤ ε n) ∧ (∀ n, 0 ≤ lam n) ∧ Tendsto ε atTop (𝓝 0) ∧ Tendsto lam atTop (𝓝 0) ∧
      Tendsto u atTop (𝓝 xBar) ∧ Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f xBar)) ∧
      (∀ n, η n ∈ analyticEpsSubdiff (ε n) f (u n)) ∧
      Tendsto (fun n ↦ WeakDual.toStrongDual.symm (lam n • η n)) atTop
        (𝓝 (WeakDual.toStrongDual.symm ξ))}

/-- Definitional unfolding of `VariationalAnalysis.singularSubdiff`. -/
theorem singularSubdiff_def (f : X → EReal) (xBar : X) :
    singularSubdiff f xBar =
      {ξ | f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧ ∃ (u : ℕ → X) (ε lam : ℕ → ℝ) (η : ℕ → StrongDual ℝ X),
        (∀ n, 0 ≤ ε n) ∧ (∀ n, 0 ≤ lam n) ∧ Tendsto ε atTop (𝓝 0) ∧ Tendsto lam atTop (𝓝 0) ∧
          Tendsto u atTop (𝓝 xBar) ∧ Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f xBar)) ∧
          (∀ n, η n ∈ analyticEpsSubdiff (ε n) f (u n)) ∧
          Tendsto (fun n ↦ WeakDual.toStrongDual.symm (lam n • η n)) atTop
            (𝓝 (WeakDual.toStrongDual.symm ξ))} := rfl

/-- Membership characterization for `VariationalAnalysis.singularSubdiff`. -/
@[simp, grind =]
theorem mem_singularSubdiff_iff {f : X → EReal} {xBar : X} {ξ : StrongDual ℝ X} :
    ξ ∈ singularSubdiff f xBar ↔
      f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧ ∃ (u : ℕ → X) (ε lam : ℕ → ℝ) (η : ℕ → StrongDual ℝ X),
        (∀ n, 0 ≤ ε n) ∧ (∀ n, 0 ≤ lam n) ∧ Tendsto ε atTop (𝓝 0) ∧ Tendsto lam atTop (𝓝 0) ∧
          Tendsto u atTop (𝓝 xBar) ∧ Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f xBar)) ∧
          (∀ n, η n ∈ analyticEpsSubdiff (ε n) f (u n)) ∧
          Tendsto (fun n ↦ WeakDual.toStrongDual.symm (lam n • η n)) atTop
            (𝓝 (WeakDual.toStrongDual.symm ξ)) := Iff.rfl

/-- `singularSubdiff f xBar` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_singularSubdiff {f : X → EReal} {xBar : X} {c : ℝ} {ξ : StrongDual ℝ X}
    (hc : 0 ≤ c) (hξ : ξ ∈ singularSubdiff f xBar) : c • ξ ∈ singularSubdiff f xBar := by
  rcases hξ with ⟨hbot, htop, u, ε, lam, η, hε0, hlam0, hε, hlam, hu, hf, hmem, hweak⟩
  refine ⟨hbot, htop, u, ε, fun n ↦ c * lam n, η, hε0, fun n ↦ mul_nonneg hc (hlam0 n), hε,
    by simpa using hlam.const_mul c, hu, hf, hmem, ?_⟩
  simpa only [← map_smul, smul_smul] using hweak.const_smul c

/-- Where `f xBar = ⊥`, `singularSubdiff f xBar` is empty. -/
theorem singularSubdiff_of_eq_bot {f : X → EReal} {xBar : X} (hx : f xBar = ⊥) :
    singularSubdiff f xBar = ∅ := eq_empty_of_forall_notMem fun _ hξ ↦ hξ.1 hx

/-- Where `f xBar = ⊤`, `singularSubdiff f xBar` is empty. -/
theorem singularSubdiff_of_eq_top {f : X → EReal} {xBar : X} (hx : f xBar = ⊤) :
    singularSubdiff f xBar = ∅ := eq_empty_of_forall_notMem fun _ hξ ↦ hξ.2.1 hx

/-- Weak-* singular subdifferential of a real-valued function `f : X → ℝ` at `xBar : X`. -/
def singularSubdiffReal (f : X → ℝ) (xBar : X) : Set (StrongDual ℝ X) :=
  singularSubdiff (fun x ↦ (f x : EReal)) xBar

/-- Definitional unfolding of `VariationalAnalysis.singularSubdiffReal`. -/
theorem singularSubdiffReal_def (f : X → ℝ) (xBar : X) :
    singularSubdiffReal f xBar = singularSubdiff (fun x ↦ (f x : EReal)) xBar := rfl

/-- Membership characterization for `VariationalAnalysis.singularSubdiffReal`. -/
@[simp, grind =]
theorem mem_singularSubdiffReal_iff {f : X → ℝ} {xBar : X} {ξ : StrongDual ℝ X} :
    ξ ∈ singularSubdiffReal f xBar ↔
      ∃ (u : ℕ → X) (ε lam : ℕ → ℝ) (η : ℕ → StrongDual ℝ X),
        (∀ n, 0 ≤ ε n) ∧ (∀ n, 0 ≤ lam n) ∧ Tendsto ε atTop (𝓝 0) ∧ Tendsto lam atTop (𝓝 0) ∧
          Tendsto u atTop (𝓝 xBar) ∧ Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f xBar)) ∧
          (∀ n, η n ∈ analyticEpsSubdiff (ε n) (fun x ↦ (f x : EReal)) (u n)) ∧
          Tendsto (fun n ↦ WeakDual.toStrongDual.symm (lam n • η n)) atTop
            (𝓝 (WeakDual.toStrongDual.symm ξ)) := by
  rw [singularSubdiffReal_def, mem_singularSubdiff_iff]
  simp only [ne_eq, EReal.coe_ne_bot, not_false_eq_true, EReal.coe_ne_top, true_and,
    EReal.tendsto_coe]

/-- Weak-* Mordukhovich normal cone to `S : Set X` at `xBar : X`:
`mordukhovichSubdiff (charIndicator S) xBar`. -/
noncomputable def mordukhovichNormalCone (S : Set X) (xBar : X) : Set (StrongDual ℝ X) :=
  mordukhovichSubdiff (charIndicator S) xBar

/-- Definitional unfolding of `VariationalAnalysis.mordukhovichNormalCone`. -/
theorem mordukhovichNormalCone_def (S : Set X) (xBar : X) :
    mordukhovichNormalCone S xBar = mordukhovichSubdiff (charIndicator S) xBar := rfl

/-- Membership characterization for `VariationalAnalysis.mordukhovichNormalCone`. -/
@[simp, grind =]
theorem mem_mordukhovichNormalCone_iff {S : Set X} {xBar : X} {ξ : StrongDual ℝ X} :
    ξ ∈ mordukhovichNormalCone S xBar ↔
      xBar ∈ S ∧ ∃ (u : ℕ → X) (ε : ℕ → ℝ) (η : ℕ → StrongDual ℝ X),
        (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧ (∀ n, u n ∈ S) ∧ Tendsto u atTop (𝓝 xBar) ∧
          (∀ n, η n ∈ epsNormalSet (ε n) S (u n)) ∧
          Tendsto (fun n ↦ WeakDual.toStrongDual.symm (η n)) atTop
            (𝓝 (WeakDual.toStrongDual.symm ξ)) := by
  rw [mordukhovichNormalCone_def, mem_mordukhovichSubdiff_iff]
  simp only [charIndicator_ne_bot, ne_eq, charIndicator_eq_top_iff, not_not, not_false_eq_true,
    true_and]
  refine and_congr_right fun hx ↦ exists₃_congr fun u ε η ↦
    ⟨fun ⟨hε0, hε, hu, _, hmem, hweak⟩ ↦
        ⟨hε0, hε, fun n ↦ (mem_epsNormalSet_iff.1 (hmem n)).2.1, hu, hmem, hweak⟩,
      fun ⟨hε0, hε, huS, hu, hmem, hweak⟩ ↦ ⟨hε0, hε, hu, ?_, hmem, hweak⟩⟩
  simpa [charIndicator_of_mem hx] using
    (tendsto_const_nhds (x := (0 : EReal))).congr fun n ↦ (charIndicator_of_mem (huS n)).symm

/-- Every Fréchet normal belongs to `mordukhovichNormalCone S xBar`. -/
theorem frechetNormalCone_subset_mordukhovichNormalCone (S : Set X) (xBar : X) :
    frechetNormalCone S xBar ⊆ mordukhovichNormalCone S xBar := fun ξ hξ ↦
  mem_mordukhovichNormalCone_iff.2 ⟨hξ.1, fun _ ↦ xBar, fun _ ↦ 0, fun _ ↦ ξ, fun _ ↦ le_rfl,
    tendsto_const_nhds, fun _ ↦ hξ.1, tendsto_const_nhds,
    fun _ ↦ by simpa [epsNormalSet_zero_eq_frechetNormalCone] using hξ, tendsto_const_nhds⟩

/-- At any `xBar ∈ S`, `limitingNormalCone S xBar ⊆ mordukhovichNormalCone S xBar`. -/
theorem limitingNormalCone_subset_mordukhovichNormalCone {S : Set X} {xBar : X} (hx : xBar ∈ S) :
    limitingNormalCone S xBar ⊆ mordukhovichNormalCone S xBar := fun _ hξ ↦
  limitingSubdiff_subset_mordukhovichSubdiff (charIndicator S) xBar
    ((mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone hx).2 hξ)

/-- `0 ∈ mordukhovichNormalCone S xBar` if and only if `xBar ∈ S`. -/
@[grind =]
theorem zero_mem_mordukhovichNormalCone_iff {S : Set X} {xBar : X} :
    (0 : StrongDual ℝ X) ∈ mordukhovichNormalCone S xBar ↔ xBar ∈ S :=
  ⟨fun h ↦ (mem_mordukhovichNormalCone_iff.1 h).1, fun hx ↦
    frechetNormalCone_subset_mordukhovichNormalCone S xBar (zero_mem_frechetNormalCone_iff.2 hx)⟩

/-- `mordukhovichNormalCone S xBar` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_mordukhovichNormalCone {S : Set X} {xBar : X} {c : ℝ} {ξ : StrongDual ℝ X}
    (hc : 0 ≤ c) (hξ : ξ ∈ mordukhovichNormalCone S xBar) :
    c • ξ ∈ mordukhovichNormalCone S xBar := by
  rcases mem_mordukhovichNormalCone_iff.1 hξ with ⟨hx, u, ε, η, hε0, hε, huS, hu, hmem, hweak⟩
  refine mem_mordukhovichNormalCone_iff.2 ⟨hx, u, fun n ↦ c * ε n, fun n ↦ c • η n,
    fun n ↦ mul_nonneg hc (hε0 n), by simpa using hε.const_mul c, huS, hu,
    fun n ↦ smul_mem_epsNormalSet hc (hmem n), ?_⟩
  simpa only [← map_smul] using hweak.const_smul c

/-- Outside `S`, `mordukhovichNormalCone S xBar` is empty. -/
theorem mordukhovichNormalCone_of_notMem {S : Set X} {xBar : X} (hx : xBar ∉ S) :
    mordukhovichNormalCone S xBar = ∅ := mordukhovichSubdiff_of_eq_top (charIndicator_of_notMem hx)

private lemma mordukhovichNormalCone_subset_of_eventuallyEq_nhds {S₁ S₂ : Set X} {xBar : X}
    (h : S₁ =ᶠ[𝓝 xBar] S₂) : mordukhovichNormalCone S₁ xBar ⊆ mordukhovichNormalCone S₂ xBar := by
  obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.1 h
  have hmem_iff : ∀ y ∈ U, y ∈ S₁ ↔ y ∈ S₂ := fun y hy ↦ hU_sub hy
  have h_eps : ∀ y ∈ U, ∀ ε : ℝ, epsNormalSet ε S₁ y = epsNormalSet ε S₂ y := fun y hy ε ↦ by
    have hnhds : 𝓝[S₁] y = 𝓝[S₂] y :=
      nhdsWithin_eq_iff_eventuallyEqSet.2 (Filter.mem_of_superset (hU_open.mem_nhds hy) hU_sub)
    ext ζ; simp only [mem_epsNormalSet_iff, hmem_iff y hy, hnhds]
  intro ξ hξ
  rcases mem_mordukhovichNormalCone_iff.1 hξ with ⟨hx₁, u, ε, η, hε0, hε, huS₁, hu, hmem, hweak⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (hU_open.mem_nhds hxU))
  exact mem_mordukhovichNormalCone_iff.2 ⟨(hmem_iff xBar hxU).1 hx₁,
    fun n ↦ u (n + N), fun n ↦ ε (n + N), fun n ↦ η (n + N), fun n ↦ hε0 (n + N),
    hε.comp (tendsto_add_atTop_nat N),
    fun n ↦ (hmem_iff _ (hN _ (Nat.le_add_left N n))).1 (huS₁ _),
    hu.comp (tendsto_add_atTop_nat N),
    fun n ↦ by rw [← h_eps _ (hN _ (Nat.le_add_left N n)) _]; exact hmem _,
    hweak.comp (tendsto_add_atTop_nat N)⟩

/-- Neighborhood localization of `mordukhovichNormalCone`. -/
theorem mordukhovichNormalCone_eq_of_eventuallyEq_nhds {S₁ S₂ : Set X} {xBar : X}
    (h : S₁ =ᶠ[𝓝 xBar] S₂) : mordukhovichNormalCone S₁ xBar = mordukhovichNormalCone S₂ xBar :=
  Subset.antisymm (mordukhovichNormalCone_subset_of_eventuallyEq_nhds h)
    (mordukhovichNormalCone_subset_of_eventuallyEq_nhds h.symm)

/-- Weak-* normal regularity of `S : Set X` at `xBar : X`: `xBar ∈ S` and
`mordukhovichNormalCone S xBar = frechetNormalCone S xBar`. -/
def IsWeakStarNormallyRegularAt (S : Set X) (xBar : X) : Prop :=
  xBar ∈ S ∧ mordukhovichNormalCone S xBar = frechetNormalCone S xBar

/-- Definitional unfolding of `VariationalAnalysis.IsWeakStarNormallyRegularAt`. -/
theorem isWeakStarNormallyRegularAt_def (S : Set X) (xBar : X) :
    IsWeakStarNormallyRegularAt S xBar =
      (xBar ∈ S ∧ mordukhovichNormalCone S xBar = frechetNormalCone S xBar) := rfl

/-- Logical characterization of `VariationalAnalysis.IsWeakStarNormallyRegularAt`. -/
@[simp, grind =]
theorem isWeakStarNormallyRegularAt_iff {S : Set X} {xBar : X} :
    IsWeakStarNormallyRegularAt S xBar ↔
      xBar ∈ S ∧ mordukhovichNormalCone S xBar = frechetNormalCone S xBar := Iff.rfl

/-- Sufficient inclusion criterion for `IsWeakStarNormallyRegularAt`. -/
theorem isWeakStarNormallyRegularAt_of_subset {S : Set X} {xBar : X} (hx : xBar ∈ S)
    (hsub : mordukhovichNormalCone S xBar ⊆ frechetNormalCone S xBar) :
    IsWeakStarNormallyRegularAt S xBar :=
  ⟨hx, Subset.antisymm hsub (frechetNormalCone_subset_mordukhovichNormalCone S xBar)⟩

end WeakStarMordukhovich

/-! ### Sequential Normal Compactness (SNC and SNEC) -/

section EpigraphSet

variable {X : Type*}

/-- The real epigraph `{(x, t) : X × ℝ | f x ≤ t}` of `f : X → EReal`. -/
def epigraphSet (f : X → EReal) : Set (X × ℝ) := {p | f p.1 ≤ (p.2 : EReal)}

/-- Definitional unfolding of `VariationalAnalysis.epigraphSet`. -/
theorem epigraphSet_def (f : X → EReal) : epigraphSet f = {p | f p.1 ≤ (p.2 : EReal)} := rfl

/-- Membership characterization for `VariationalAnalysis.epigraphSet`. -/
@[simp, grind =]
theorem mem_epigraphSet_iff {f : X → EReal} {p : X × ℝ} :
    p ∈ epigraphSet f ↔ f p.1 ≤ (p.2 : EReal) := Iff.rfl

end EpigraphSet

section SeminormedSNC

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Sequential normal compactness (SNC) of `S : Set X` at `xBar : X`: `xBar ∈ S`, and every
weak-* null sequence `η n ∈ epsNormalSet (ε n) S (u n)` with `0 ≤ ε n → 0`, `u n ∈ S`,
`u n → xBar` converges to `0` in dual norm. -/
def IsSNCAt (S : Set X) (xBar : X) : Prop :=
  xBar ∈ S ∧ ∀ (u : ℕ → X) (ε : ℕ → ℝ) (η : ℕ → StrongDual ℝ X),
    (∀ n, 0 ≤ ε n) → Tendsto ε atTop (𝓝 0) → (∀ n, u n ∈ S) → Tendsto u atTop (𝓝 xBar) →
      (∀ n, η n ∈ epsNormalSet (ε n) S (u n)) →
      Tendsto (fun n ↦ WeakDual.toStrongDual.symm (η n)) atTop (𝓝 0) →
      Tendsto (fun n ↦ ‖η n‖) atTop (𝓝 0)

/-- Definitional unfolding of `VariationalAnalysis.IsSNCAt`. -/
theorem isSNCAt_def (S : Set X) (xBar : X) :
    IsSNCAt S xBar = (xBar ∈ S ∧ ∀ (u : ℕ → X) (ε : ℕ → ℝ) (η : ℕ → StrongDual ℝ X),
      (∀ n, 0 ≤ ε n) → Tendsto ε atTop (𝓝 0) → (∀ n, u n ∈ S) → Tendsto u atTop (𝓝 xBar) →
        (∀ n, η n ∈ epsNormalSet (ε n) S (u n)) →
        Tendsto (fun n ↦ WeakDual.toStrongDual.symm (η n)) atTop (𝓝 0) →
        Tendsto (fun n ↦ ‖η n‖) atTop (𝓝 0)) := rfl

/-- Logical characterization of `VariationalAnalysis.IsSNCAt`. -/
@[simp, grind =]
theorem isSNCAt_iff {S : Set X} {xBar : X} :
    IsSNCAt S xBar ↔ xBar ∈ S ∧ ∀ (u : ℕ → X) (ε : ℕ → ℝ) (η : ℕ → StrongDual ℝ X),
      (∀ n, 0 ≤ ε n) → Tendsto ε atTop (𝓝 0) → (∀ n, u n ∈ S) → Tendsto u atTop (𝓝 xBar) →
        (∀ n, η n ∈ epsNormalSet (ε n) S (u n)) →
        Tendsto (fun n ↦ WeakDual.toStrongDual.symm (η n)) atTop (𝓝 0) →
        Tendsto (fun n ↦ ‖η n‖) atTop (𝓝 0) := Iff.rfl

/-- Sequential normal epi-compactness (SNEC) of `f : X → EReal` at `xBar : X`. -/
def IsSNECAt (f : X → EReal) (xBar : X) : Prop :=
  f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧ IsSNCAt (epigraphSet f) (xBar, (f xBar).toReal)

/-- Definitional unfolding of `VariationalAnalysis.IsSNECAt`. -/
theorem isSNECAt_def (f : X → EReal) (xBar : X) :
    IsSNECAt f xBar = (f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧ IsSNCAt (epigraphSet f) (xBar, (f xBar).toReal)) :=
  rfl

/-- Logical characterization of `VariationalAnalysis.IsSNECAt`. -/
@[simp, grind =]
theorem isSNECAt_iff {f : X → EReal} {xBar : X} :
    IsSNECAt f xBar ↔ f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧ IsSNCAt (epigraphSet f) (xBar, (f xBar).toReal) :=
  Iff.rfl

/-- Sequential normal epi-compactness (SNEC) of a real-valued function `f : X → ℝ` at `xBar`. -/
def IsSNECAtReal (f : X → ℝ) (xBar : X) : Prop := IsSNECAt (fun x ↦ (f x : EReal)) xBar

/-- Definitional unfolding of `VariationalAnalysis.IsSNECAtReal`. -/
theorem isSNECAtReal_def (f : X → ℝ) (xBar : X) :
    IsSNECAtReal f xBar = IsSNECAt (fun x ↦ (f x : EReal)) xBar := rfl

/-- Logical characterization of `VariationalAnalysis.IsSNECAtReal`. -/
@[simp, grind =]
theorem isSNECAtReal_iff {f : X → ℝ} {xBar : X} :
    IsSNECAtReal f xBar ↔ IsSNCAt (epigraphSet (fun x ↦ (f x : EReal))) (xBar, f xBar) := by
  simp [IsSNECAtReal, IsSNECAt]

end SeminormedSNC

section NormedSNC

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) : Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simpa [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_norm_zero_of_weakDual_tendsto_zero [FiniteDimensional ℝ X]
    {η : ℕ → StrongDual ℝ X}
    (hη : Tendsto (fun n ↦ WeakDual.toStrongDual.symm (η n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖η n‖) atTop (𝓝 0) := by
  let b := Module.finBasis ℝ X
  let T : X →L[ℝ] (Fin (Module.finrank ℝ X) → ℝ) := b.equivFun.toLinearMap.toContinuousLinearMap
  have hbound : ∀ n, ‖η n‖ ≤ ∑ i : Fin (Module.finrank ℝ X), ‖T‖ * ‖η n (b i)‖ := fun n ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg T) (norm_nonneg _)) fun x ↦ ?_
    have hsum : η n x = ∑ i, b.equivFun x i * η n (b i) := by
      conv_lhs => rw [← b.sum_repr x]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]; rfl
    calc ‖η n x‖ = ‖∑ i, b.equivFun x i * η n (b i)‖ := by rw [hsum]
      _ ≤ ∑ i, ‖b.equivFun x i * η n (b i)‖ := norm_sum_le _ _
      _ ≤ ∑ i, (‖T‖ * ‖η n (b i)‖) * ‖x‖ := Finset.sum_le_sum fun i _ ↦ by
        rw [norm_mul]
        have hc := (norm_le_pi_norm (T x) i).trans (T.le_opNorm x)
        calc ‖b.equivFun x i‖ * ‖η n (b i)‖ ≤ (‖T‖ * ‖x‖) * ‖η n (b i)‖ :=
              mul_le_mul_of_nonneg_right hc (norm_nonneg _)
          _ = (‖T‖ * ‖η n (b i)‖) * ‖x‖ := by ring
      _ = (∑ i, ‖T‖ * ‖η n (b i)‖) * ‖x‖ := by rw [Finset.sum_mul]
  refine squeeze_zero (fun n ↦ norm_nonneg (η n)) hbound (tendsto_finset_sum_zero Finset.univ ?_)
  intro i _
  have hev : Tendsto (fun n ↦ η n (b i)) atTop (𝓝 0) :=
    WeakDual.tendsto_iff_forall_eval_tendsto.1 hη (b i)
  simpa using hev.norm.const_mul ‖T‖

/-- Every subset `S` of a finite-dimensional real normed space is SNC at every `xBar ∈ S`. -/
theorem isSNCAt_of_finiteDimensional [FiniteDimensional ℝ X] {S : Set X} {xBar : X}
    (hx : xBar ∈ S) : IsSNCAt S xBar :=
  ⟨hx, fun _ _ _ _ _ _ _ _ hweak ↦ tendsto_norm_zero_of_weakDual_tendsto_zero hweak⟩

/-- Every `f : X → EReal` on a finite-dimensional real normed space is SNEC wherever finite. -/
theorem isSNECAt_of_finiteDimensional [FiniteDimensional ℝ X] {f : X → EReal} {xBar : X}
    (hbot : f xBar ≠ ⊥) (htop : f xBar ≠ ⊤) : IsSNECAt f xBar :=
  ⟨hbot, htop, isSNCAt_of_finiteDimensional (by simp [EReal.coe_toReal htop hbot])⟩

/-- Every real-valued function on a finite-dimensional real normed space is SNEC everywhere. -/
theorem isSNECAtReal_of_finiteDimensional [FiniteDimensional ℝ X] (f : X → ℝ) (xBar : X) :
    IsSNECAtReal f xBar := isSNECAt_of_finiteDimensional (EReal.coe_ne_bot _) (EReal.coe_ne_top _)

private lemma norm_le_of_mem_analyticEpsSubdiff_of_lipschitzOnWith {f : X → ℝ} {K : ℝ≥0}
    {s : Set X} {u : X} {ε : ℝ} {η : StrongDual ℝ X}
    (hs : s ∈ 𝓝 u) (hLip : LipschitzOnWith K f s)
    (hη : η ∈ analyticEpsSubdiff ε (fun x ↦ (f x : EReal)) u) : ‖η‖ ≤ (K : ℝ) + ε := by
  rw [mem_analyticEpsSubdiff_coe_iff] at hη
  refine opNorm_le_of_apply_le (add_nonneg K.coe_nonneg hη.1) fun v ↦ ?_
  by_cases hv : v = 0
  · simp [hv]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1 hs
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.eventually_nhds_iff.1 (hη.2 (δ / ‖v‖) (div_pos hδ hv_pos))
    let t : ℝ := min r₁ r₂ / (2 * ‖v‖)
    have ht_pos : 0 < t := div_pos (lt_min hr₁ hr₂) (by positivity)
    have htv_lt : ‖t • v‖ < min r₁ r₂ := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le,
        show t * ‖v‖ = min r₁ r₂ / 2 by dsimp [t]; field_simp]
      exact half_lt_self (lt_min hr₁ hr₂)
    have hy_s : u + t • v ∈ s := hball₁ (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact htv_lt.trans_le (min_le_left _ _))
    have hsub := hball₂ (y := u + t • v) (by
      rw [dist_eq_norm, add_sub_cancel_left]; exact htv_lt.trans_le (min_le_right _ _))
    have hlip := (le_abs_self _).trans (by
      simpa [Real.dist_eq, dist_eq_norm, norm_smul, Real.norm_of_nonneg ht_pos.le] using
        hLip.dist_le_mul (u + t • v) hy_s u (mem_of_mem_nhds hs))
    rw [add_sub_cancel_left, η.map_smul, smul_eq_mul, norm_smul,
      Real.norm_of_nonneg ht_pos.le] at hsub
    have hineq : t * η v ≤ t * (((K : ℝ) + ε + δ / ‖v‖) * ‖v‖) := by linarith
    rw [mul_le_mul_iff_right₀ ht_pos] at hineq
    have hcancel : ((K : ℝ) + ε + δ / ‖v‖) * ‖v‖ = ((K : ℝ) + ε) * ‖v‖ + δ := by field_simp
    linarith

/-- For any real-valued function `f : X → ℝ` locally Lipschitz on `s ∈ 𝓝 xBar`,
`singularSubdiffReal f xBar ⊆ {0}`. -/
theorem singularSubdiffReal_subset_singleton_zero_of_lipschitzOnWith {f : X → ℝ} {K : ℝ≥0}
    {s : Set X} {xBar : X} (hs : s ∈ 𝓝 xBar) (hLip : LipschitzOnWith K f s) :
    singularSubdiffReal f xBar ⊆ {0} := by
  intro ξ hξ
  rcases mem_singularSubdiffReal_iff.1 hξ with
    ⟨u, ε, lam, η, _, hlam0, hε, hlam, hu, _, hmem, hweak⟩
  have hev : ∀ᶠ n in atTop, s ∈ 𝓝 (u n) :=
    (hu.eventually (interior_mem_nhds.2 hs)).mono fun _ hn ↦
      Filter.mem_of_superset (isOpen_interior.mem_nhds hn) interior_subset
  have hnorm_le : ∀ᶠ n in atTop, ‖lam n • η n‖ ≤ lam n * ((K : ℝ) + ε n) := by
    filter_upwards [hev] with n hn
    rw [norm_smul, Real.norm_of_nonneg (hlam0 n)]
    exact mul_le_mul_of_nonneg_left
      (norm_le_of_mem_analyticEpsSubdiff_of_lipschitzOnWith hn hLip (hmem n)) (hlam0 n)
  have hnorm0 : Tendsto (fun n ↦ ‖lam n • η n‖) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm_le
      (by simpa using hlam.mul (tendsto_const_nhds.add hε))
  have hweak0 : Tendsto (fun n ↦ WeakDual.toStrongDual.symm (lam n • η n)) atTop
      (𝓝 (WeakDual.toStrongDual.symm (0 : StrongDual ℝ X))) :=
    (NormedSpace.Dual.toWeakDual_continuous.tendsto (0 : StrongDual ℝ X)).comp
      (tendsto_zero_iff_norm_tendsto_zero.2 hnorm0)
  rw [mem_singleton_iff]
  exact WeakDual.toStrongDual.symm.injective (tendsto_nhds_unique hweak hweak0)

private lemma norm_le_of_mem_epsNormalSet_epigraph_of_lipschitzOnWith {f : X → ℝ} {K : ℝ≥0}
    {s : Set X} {u : X × ℝ} {ε : ℝ} {η : StrongDual ℝ (X × ℝ)} (hs : s ∈ 𝓝 u.1)
    (hLip : LipschitzOnWith K f s) (hu_epi : u ∈ epigraphSet (fun x ↦ (f x : EReal)))
    (hη : η ∈ epsNormalSet ε (epigraphSet (fun x ↦ (f x : EReal))) u) :
    ‖η‖ ≤ |η (0, 1)| * ((K : ℝ) + 1) + ε * max 1 (K : ℝ) := by
  let M : ℝ := max 1 (K : ℝ)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hε0 : 0 ≤ ε := (mem_epsNormalSet_iff.1 hη).1
  let ξ : StrongDual ℝ X := η.comp (ContinuousLinearMap.inl ℝ X ℝ)
  have hsplit : ∀ w : X × ℝ, η w = ξ w.1 + w.2 * η (0, 1) := fun w ↦ by
    conv_lhs => rw [show w = (w.1, 0) + w.2 • ((0 : X), (1 : ℝ)) by ext <;> simp]
    rw [map_add, map_smul, smul_eq_mul]; rfl
  have hξ_norm : ‖ξ‖ ≤ |η (0, 1)| * (K : ℝ) + ε * M := by
    refine opNorm_le_of_apply_le (by positivity) fun v ↦ ?_
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1 hs
      obtain ⟨r₂, hr₂, hball₂⟩ :=
        (mem_epsNormalSet_iff_exists_pos.1 hη).2.2 (δ / (M * ‖v‖)) (by positivity)
      let t : ℝ := min r₁ (r₂ / M) / (2 * ‖v‖)
      have ht_pos : 0 < t := div_pos (lt_min hr₁ (div_pos hr₂ hM_pos)) (by positivity)
      have htv_lt : t * ‖v‖ < min r₁ (r₂ / M) := by
        rw [show t * ‖v‖ = min r₁ (r₂ / M) / 2 by dsimp [t]; field_simp]
        exact half_lt_self (lt_min hr₁ (div_pos hr₂ hM_pos))
      let p : X × ℝ := (u.1 + t • v, u.2 + t * ((K : ℝ) * ‖v‖))
      have hp1_s : p.1 ∈ s := hball₁ (by
        rw [Metric.mem_ball, dist_eq_norm]
        change ‖u.1 + t • v - u.1‖ < r₁
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
        exact htv_lt.trans_le (min_le_left _ _))
      have hp_epi : p ∈ epigraphSet (fun x ↦ (f x : EReal)) := by
        rw [mem_epigraphSet_iff, EReal.coe_le_coe_iff]
        have hfu : f u.1 ≤ u.2 := EReal.coe_le_coe_iff.1 hu_epi
        have hdiff : f p.1 - f u.1 ≤ (K : ℝ) * (t * ‖v‖) := (le_abs_self _).trans (by
          simpa [p, Real.dist_eq, dist_eq_norm, norm_smul, Real.norm_of_nonneg ht_pos.le] using
            hLip.dist_le_mul p.1 hp1_s u.1 (mem_of_mem_nhds hs))
        change f p.1 ≤ u.2 + t * ((K : ℝ) * ‖v‖); linarith
      have hp_sub : p - u = (t • v, t * ((K : ℝ) * ‖v‖)) := by ext <;> simp [p]
      have hp_norm : ‖p - u‖ = t * M * ‖v‖ := by
        rw [hp_sub, Prod.norm_def, norm_smul, Real.norm_of_nonneg ht_pos.le,
          Real.norm_of_nonneg (by positivity),
          show t * ‖v‖ = 1 * (t * ‖v‖) from (one_mul _).symm,
          show t * ((K : ℝ) * ‖v‖) = (K : ℝ) * (t * ‖v‖) by ring,
          ← max_mul_of_nonneg _ _ (by positivity)]
        dsimp [M]; ring
      have hp_lt : ‖p - u‖ < r₂ := by
        rw [hp_norm]
        calc t * M * ‖v‖ = (t * ‖v‖) * M := by ring
          _ < (r₂ / M) * M :=
            mul_lt_mul_of_pos_right (htv_lt.trans_le (min_le_right _ _)) hM_pos
          _ = r₂ := div_mul_cancel₀ _ hM_pos.ne'
      have hineq := hball₂ p hp_epi hp_lt
      rw [hp_norm, hsplit (p - u), hp_sub] at hineq
      change ξ (t • v) + t * ((K : ℝ) * ‖v‖) * η (0, 1) ≤
        (ε + δ / (M * ‖v‖)) * (t * M * ‖v‖) at hineq
      rw [ξ.map_smul, smul_eq_mul] at hineq
      have hineq' : t * (ξ v + (K : ℝ) * ‖v‖ * η (0, 1)) ≤
          t * ((ε + δ / (M * ‖v‖)) * (M * ‖v‖)) := by linarith
      rw [mul_le_mul_iff_right₀ ht_pos] at hineq'
      have hcancel : (ε + δ / (M * ‖v‖)) * (M * ‖v‖) = ε * M * ‖v‖ + δ := by
        have hMv : M * ‖v‖ ≠ 0 := (mul_pos hM_pos hv_pos).ne'
        field_simp
      have habs : -((K : ℝ) * ‖v‖ * η (0, 1)) ≤ |η (0, 1)| * (K : ℝ) * ‖v‖ := by
        nlinarith [neg_le_abs (η (0, 1)), mul_nonneg K.coe_nonneg hv_pos.le]
      linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  rw [hsplit w]
  calc ‖ξ w.1 + w.2 * η (0, 1)‖ ≤ ‖ξ w.1‖ + ‖w.2 * η (0, 1)‖ := norm_add_le _ _
    _ ≤ ‖ξ‖ * ‖w.1‖ + |η (0, 1)| * ‖w.2‖ := by
      rw [norm_mul, Real.norm_eq_abs (η (0, 1)), mul_comm ‖w.2‖ _]
      exact add_le_add (ξ.le_opNorm w.1) le_rfl
    _ ≤ ‖ξ‖ * ‖w‖ + |η (0, 1)| * ‖w‖ := add_le_add
      (mul_le_mul_of_nonneg_left (norm_fst_le w) (norm_nonneg ξ))
      (mul_le_mul_of_nonneg_left (norm_snd_le w) (abs_nonneg _))
    _ = (‖ξ‖ + |η (0, 1)|) * ‖w‖ := by ring
    _ ≤ (|η (0, 1)| * ((K : ℝ) + 1) + ε * M) * ‖w‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg w)

/-- Every real-valued function `f : X → ℝ` locally Lipschitz on `s ∈ 𝓝 xBar` is unconditionally
sequentially normally epi-compact (`IsSNECAtReal f xBar`). -/
theorem isSNECAtReal_of_lipschitzOnWith {f : X → ℝ} {K : ℝ≥0} {s : Set X} {xBar : X}
    (hs : s ∈ 𝓝 xBar) (hLip : LipschitzOnWith K f s) : IsSNECAtReal f xBar := by
  rw [isSNECAtReal_iff, isSNCAt_iff]
  refine ⟨by simp, fun u ε η _ hε hu_epi hu hmem hweak ↦ ?_⟩
  have hα : Tendsto (fun n ↦ η n (0, 1)) atTop (𝓝 0) :=
    WeakDual.tendsto_iff_forall_eval_tendsto.1 hweak ((0 : X), (1 : ℝ))
  have hev : ∀ᶠ n in atTop, s ∈ 𝓝 (u n).1 :=
    ((continuous_fst.continuousAt.tendsto.comp hu).eventually (interior_mem_nhds.2 hs)).mono
      fun _ hn ↦ Filter.mem_of_superset (isOpen_interior.mem_nhds hn) interior_subset
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (hev.mono fun n hn ↦
      norm_le_of_mem_epsNormalSet_epigraph_of_lipschitzOnWith hn hLip (hu_epi n) (hmem n)) ?_
  simpa using (hα.abs.mul_const ((K : ℝ) + 1)).add (hε.mul_const (max 1 (K : ℝ)))

end NormedSNC

/-! ### Smooth Calculus, Convex Exactness, and Constrained Optimality Bridges -/

section SeminormedCalc

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- If `HasFDerivAt f f' x`, then `f' ∈ frechetSubdiff (fun z ↦ (f z : EReal)) x`. -/
theorem _root_.HasFDerivAt.mem_frechetSubdiff {f : X → ℝ} {f' : StrongDual ℝ X} {x : X}
    (hf : HasFDerivAt f f' x) : f' ∈ frechetSubdiff (fun z ↦ (f z : EReal)) x := by
  rw [mem_frechetSubdiff_coe_iff]
  intro ε hε
  filter_upwards [hf.isLittleO.bound hε] with y hy
  have h1 : -(f y - f x - f' (y - x)) ≤ ‖f y - f x - f' (y - x)‖ :=
    (neg_le_abs _).trans_eq (Real.norm_eq_abs _).symm
  linarith

/-- If `HasFDerivAt f f' x`, then `f' ∈ mordukhovichSubdiffReal f x`. -/
theorem _root_.HasFDerivAt.mem_mordukhovichSubdiffReal {f : X → ℝ} {f' : StrongDual ℝ X} {x : X}
    (hf : HasFDerivAt f f' x) : f' ∈ mordukhovichSubdiffReal f x :=
  frechetSubdiff_subset_mordukhovichSubdiff (fun z ↦ (f z : EReal)) x hf.mem_frechetSubdiff

/-- Smooth constrained Fermat rule via `fderiv`: at a local minimizer `x ∈ S` of differentiable
`f : X → ℝ` on `S`, `-(fderiv ℝ f x) ∈ frechetNormalCone S x`. -/
theorem neg_fderiv_mem_frechetNormalCone_of_isLocalMinOn {S : Set X} {f : X → ℝ} {x : X}
    (hx : x ∈ S) (hmin : IsLocalMinOn f S x) (hf : DifferentiableAt ℝ f x) :
    -(fderiv ℝ f x) ∈ frechetNormalCone S x :=
  neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt hx hmin hf.hasFDerivAt

end SeminormedCalc

section NormedCalc

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- If `HasFDerivAt f f' x`, then `frechetSubdiff (fun z ↦ (f z : EReal)) x = {f'}`. -/
theorem _root_.HasFDerivAt.frechetSubdiff_coe_eq_singleton {f : X → ℝ} {f' : StrongDual ℝ X}
    {x : X} (hf : HasFDerivAt f f' x) : frechetSubdiff (fun z ↦ (f z : EReal)) x = {f'} := by
  ext ξ
  have hfun : (fun z ↦ (f z : EReal)) =
      fun z ↦ charIndicator (Set.univ : Set X) z + (f z : EReal) := funext fun z ↦ by simp
  rw [hfun, mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hf,
    mem_frechetSubdiff_charIndicator_iff_mem_frechetNormalCone,
    frechetNormalCone_eq_singleton_zero_of_mem_nhds Filter.univ_mem,
    mem_singleton_iff, mem_singleton_iff, sub_eq_zero]

private lemma global_ineq_of_mem_analyticEpsSubdiff_of_convex_epigraph {f : X → EReal}
    (hf : Convex ℝ (epigraphSet f)) {u : X} {ε : ℝ} {η : StrongDual ℝ X}
    (hη : η ∈ analyticEpsSubdiff ε f u) {y : X} {s : ℝ} (hys : f y ≤ (s : EReal)) :
    (f u).toReal + η (y - u) - ε * ‖y - u‖ ≤ s := by
  rcases hη with ⟨_, hbot, htop, hineq⟩
  by_cases hyu : y = u
  · subst hyu; rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at hys; simp [hys]
  · have hpos : 0 < ‖y - u‖ := norm_pos_iff.2 (sub_ne_zero.2 hyu)
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hineq (δ / ‖y - u‖) (div_pos hδ hpos))
    let t : ℝ := min 1 (r / (2 * ‖y - u‖))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hr (by positivity))
    have ht_le1 : t ≤ 1 := min_le_left _ _
    let z : X := (1 - t) • u + t • y
    have hzu : z - u = t • (y - u) := by dsimp [z]; rw [sub_smul, one_smul, smul_sub]; abel
    have hzu_lt : dist z u < r := by
      rw [dist_eq_norm, hzu, norm_smul, Real.norm_of_nonneg ht_pos.le]
      calc t * ‖y - u‖ ≤ (r / (2 * ‖y - u‖)) * ‖y - u‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le
        _ = r / 2 := by field_simp
        _ < r := half_lt_self hr
    have hu_epi : (u, (f u).toReal) ∈ epigraphSet f := by simp [EReal.coe_toReal htop hbot]
    have hy_epi : (y, s) ∈ epigraphSet f := hys
    have hconv : f z ≤ (((1 - t) * (f u).toReal + t * s : ℝ) : EReal) := by
      simpa [epigraphSet, z, smul_eq_mul] using
        hf hu_epi hy_epi (sub_nonneg.2 ht_le1) ht_pos.le (by ring)
    have hsub := EReal.coe_le_coe_iff.1 ((hball hzu_lt).trans hconv)
    rw [hzu, η.map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht_pos.le] at hsub
    have hmul : t * (η (y - u) - (ε + δ / ‖y - u‖) * ‖y - u‖) ≤ t * (s - (f u).toReal) := by
      linarith
    rw [mul_le_mul_iff_right₀ ht_pos] at hmul
    have hcancel : (ε + δ / ‖y - u‖) * ‖y - u‖ = ε * ‖y - u‖ + δ := by field_simp
    linarith

/-- For a convex function `f : X → ℝ` continuous at `xBar`, `mordukhovichSubdiffReal f xBar`
coincides with `TauCeti.subdifferential (topDualPairing ℝ X).flip (fun x ↦ (f x : EReal)) xBar`. -/
theorem mordukhovichSubdiffReal_eq_subdifferential_of_convexOn {f : X → ℝ} {xBar : X}
    (hf_conv : ConvexOn ℝ univ f) (hf_cont : ContinuousAt f xBar) :
    mordukhovichSubdiffReal f xBar =
      TauCeti.subdifferential (topDualPairing ℝ X).flip (fun x ↦ (f x : EReal)) xBar := by
  refine Subset.antisymm ?_ (Subset.trans subdifferential_subset_frechetSubdiff
    (frechetSubdiff_subset_mordukhovichSubdiff (fun x ↦ (f x : EReal)) xBar))
  have hepi : Convex ℝ (epigraphSet (fun x ↦ (f x : EReal))) := by
    simpa [epigraphSet, EReal.coe_le_coe_iff] using hf_conv.convex_epigraph
  intro ξ hξ
  rcases mem_mordukhovichSubdiffReal_iff.1 hξ with ⟨u, ε, η, _, hε, hu, hfu, hmem, hweak⟩
  obtain ⟨δ, hδ, hcont_ball⟩ := Metric.continuousAt_iff.1 hf_cont 1 zero_lt_one
  let r : ℝ := δ / 2
  have hr_pos : 0 < r := half_pos hδ
  have hnorm_ev : ∀ᶠ n in atTop, ‖η n‖ ≤ 2 / r + 1 := by
    have hu_ev : ∀ᶠ n in atTop, ‖u n - xBar‖ < r := by
      simpa [dist_eq_norm] using eventually_atTop.2 (Metric.tendsto_atTop.1 hu r hr_pos)
    have hε_ev : ∀ᶠ n in atTop, ε n ≤ 1 :=
      (eventually_atTop.2 (Metric.tendsto_atTop.1 hε 1 zero_lt_one)).mono fun _ hn ↦ by
        rw [Real.dist_eq, sub_zero] at hn; exact (le_abs_self _).trans hn.le
    filter_upwards [hu_ev, hε_ev] with n hun hεn
    refine opNorm_le_of_apply_le (by positivity) fun v ↦ ?_
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
      let y : X := u n + (r / ‖v‖) • v
      have hyu : y - u n = (r / ‖v‖) • v := by simp [y]
      have hyu_norm : ‖y - u n‖ = r := by
        rw [hyu, norm_smul, Real.norm_of_nonneg (div_pos hr_pos hv_pos).le,
          div_mul_cancel₀ _ hv_pos.ne']
      have hy_ball : dist y xBar < δ := by
        rw [dist_eq_norm]
        calc ‖y - xBar‖ = ‖(y - u n) + (u n - xBar)‖ := by abel_nf
          _ ≤ ‖y - u n‖ + ‖u n - xBar‖ := norm_add_le _ _
          _ < r + r := by linarith
          _ = δ := by dsimp [r]; ring
      have hfy := hcont_ball hy_ball
      have hfun := hcont_ball (by rw [dist_eq_norm]; exact hun.trans (half_lt_self hδ))
      rw [Real.dist_eq, abs_lt] at hfy hfun
      have hglob := global_ineq_of_mem_analyticEpsSubdiff_of_convex_epigraph hepi (hmem n)
        (s := f y) le_rfl
      rw [EReal.toReal_coe, hyu, (η n).map_smul, smul_eq_mul, ← hyu, hyu_norm] at hglob
      have hpos : 0 < r / ‖v‖ := div_pos hr_pos hv_pos
      have h1 : (r / ‖v‖) * η n v ≤ (r / ‖v‖) * ((2 / r + ε n) * ‖v‖) := by
        have heq : (r / ‖v‖) * ((2 / r + ε n) * ‖v‖) = 2 + ε n * r := by field_simp
        linarith
      exact ((mul_le_mul_iff_right₀ hpos).1 h1).trans
        (mul_le_mul_of_nonneg_right (by linarith) hv_pos.le)
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun y ↦ ?_⟩
  rw [LinearMap.flip_apply, topDualPairing_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have h1 : Tendsto (fun n ↦ η n (y - xBar)) atTop (𝓝 (ξ (y - xBar))) :=
    WeakDual.tendsto_iff_forall_eval_tendsto.1 hweak (y - xBar)
  have h3 : Tendsto (fun n ↦ ε n * ‖y - u n‖) atTop (𝓝 0) := by
    simpa using hε.mul ((tendsto_const_nhds (x := y)).sub hu).norm
  have hlim : Tendsto (fun n ↦ f (u n) + η n (y - u n) - ε n * ‖y - u n‖) atTop
      (𝓝 (f xBar + ξ (y - xBar))) := by
    have hsum := (hfu.add (h1.add (tendsto_eval_sub_zero_of_norm_le hu hnorm_ev))).sub h3
    rw [add_zero, sub_zero] at hsum
    exact hsum.congr fun n ↦ by rw [show y - u n = (y - xBar) + (xBar - u n) by abel, map_add]
  exact le_of_tendsto' hlim fun n ↦ by
    simpa only [EReal.toReal_coe] using
      global_ineq_of_mem_analyticEpsSubdiff_of_convex_epigraph hepi (hmem n) (s := f y) le_rfl

/-- For a convex function `f : X → ℝ` continuous at `xBar`, `mordukhovichSubdiffReal f xBar`
coincides with `frechetSubdiff (fun x ↦ (f x : EReal)) xBar`. -/
theorem mordukhovichSubdiffReal_eq_frechetSubdiff_of_convexOn {f : X → ℝ} {xBar : X}
    (hf_conv : ConvexOn ℝ univ f) (hf_cont : ContinuousAt f xBar) :
    mordukhovichSubdiffReal f xBar = frechetSubdiff (fun x ↦ (f x : EReal)) xBar := by
  have hepi : Convex ℝ {p : X × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)} := by
    simpa [EReal.coe_le_coe_iff] using hf_conv.convex_epigraph
  rw [mordukhovichSubdiffReal_eq_subdifferential_of_convexOn hf_conv hf_cont,
    frechetSubdiff_eq_subdifferential_of_convex_epigraph hepi]

private lemma exists_opNorm_le_of_tendsto_weakDual [CompleteSpace X]
    {η : ℕ → StrongDual ℝ X} {ξ : StrongDual ℝ X}
    (hweak : Tendsto (fun n ↦ WeakDual.toStrongDual.symm (η n)) atTop
      (𝓝 (WeakDual.toStrongDual.symm ξ))) : ∃ C : ℝ, ∀ n : ℕ, ‖η n‖ ≤ C :=
  banach_steinhaus fun x ↦ by
    have hconv : Tendsto (fun n ↦ η n x) atTop (𝓝 (ξ x)) :=
      WeakDual.tendsto_iff_forall_eval_tendsto.1 hweak x
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hconv 1 zero_lt_one
    refine ⟨max (‖ξ x‖ + 1) (Finset.sup' (Finset.range (N + 1)) (by simp) fun k ↦ ‖η k x‖),
      fun n ↦ ?_⟩
    by_cases hn : N ≤ n
    · have h1 : ‖η n x - ξ x‖ < 1 := by simpa [dist_eq_norm] using hN n hn
      have h2 : ‖η n x‖ ≤ ‖ξ x‖ + 1 := by
        calc ‖η n x‖ = ‖(η n x - ξ x) + ξ x‖ := by abel_nf
          _ ≤ ‖η n x - ξ x‖ + ‖ξ x‖ := norm_add_le _ _
          _ ≤ ‖ξ x‖ + 1 := by linarith
      exact h2.trans (le_max_left _ _)
    · exact (Finset.le_sup' (fun k ↦ ‖η k x‖) (Finset.mem_range.2 (by omega))).trans
        (le_max_right _ _)

/-- In a Banach space `X`, for an extended-real function `f : X → EReal` with convex epigraph that
never takes `⊥` and is finite at `xBar`, `mordukhovichSubdiff f xBar` coincides with the convex
subdifferential `TauCeti.subdifferential (topDualPairing ℝ X).flip f xBar`. -/
theorem mordukhovichSubdiff_eq_subdifferential_of_convex_epigraph [CompleteSpace X]
    {f : X → EReal} {xBar : X} (hf : Convex ℝ (epigraphSet f)) (hf_bot : ∀ x, f x ≠ ⊥)
    (hx_top : f xBar ≠ ⊤) :
    mordukhovichSubdiff f xBar = TauCeti.subdifferential (topDualPairing ℝ X).flip f xBar := by
  refine Subset.antisymm ?_ (Subset.trans subdifferential_subset_frechetSubdiff
    (frechetSubdiff_subset_mordukhovichSubdiff f xBar))
  intro ξ hξ
  rcases mem_mordukhovichSubdiff_iff.1 hξ with ⟨_, _, u, ε, η, _, hε, hu, hfu, hmem, hweak⟩
  obtain ⟨C, hC⟩ := exists_opNorm_le_of_tendsto_weakDual hweak
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨hf_bot xBar, hx_top, fun y ↦ ?_⟩
  rcases eq_or_ne (f y) ⊤ with hfy | hfy
  · rw [hfy]; exact le_top
  · rw [LinearMap.flip_apply, topDualPairing_apply, ← EReal.coe_toReal hx_top (hf_bot xBar),
      ← EReal.coe_toReal hfy (hf_bot y), ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hfu_real : Tendsto (fun n ↦ (f (u n)).toReal) atTop (𝓝 (f xBar).toReal) :=
      (EReal.tendsto_toReal hx_top (hf_bot xBar)).comp hfu
    have h1 : Tendsto (fun n ↦ η n (y - xBar)) atTop (𝓝 (ξ (y - xBar))) :=
      WeakDual.tendsto_iff_forall_eval_tendsto.1 hweak (y - xBar)
    have h3 : Tendsto (fun n ↦ ε n * ‖y - u n‖) atTop (𝓝 0) := by
      simpa using hε.mul ((tendsto_const_nhds (x := y)).sub hu).norm
    have hlim : Tendsto (fun n ↦ (f (u n)).toReal + η n (y - u n) - ε n * ‖y - u n‖) atTop
        (𝓝 ((f xBar).toReal + ξ (y - xBar))) := by
      have hsum :=
        (hfu_real.add (h1.add (tendsto_eval_sub_zero_of_norm_le hu (Eventually.of_forall hC)))).sub
          h3
      rw [add_zero, sub_zero] at hsum
      exact hsum.congr fun n ↦ by rw [show y - u n = (y - xBar) + (xBar - u n) by abel, map_add]
    exact le_of_tendsto' hlim fun n ↦
      global_ineq_of_mem_analyticEpsSubdiff_of_convex_epigraph hf (hmem n)
        (s := (f y).toReal) (EReal.le_coe_toReal hfy)

/-- In a Banach space `X`, for an extended-real function `f : X → EReal` with convex epigraph that
never takes `⊥` and is finite at `xBar`, `mordukhovichSubdiff f xBar = frechetSubdiff f xBar`. -/
theorem mordukhovichSubdiff_eq_frechetSubdiff_of_convex_epigraph [CompleteSpace X]
    {f : X → EReal} {xBar : X} (hf : Convex ℝ (epigraphSet f)) (hf_bot : ∀ x, f x ≠ ⊥)
    (hx_top : f xBar ≠ ⊤) : mordukhovichSubdiff f xBar = frechetSubdiff f xBar := by
  rw [mordukhovichSubdiff_eq_subdifferential_of_convex_epigraph hf hf_bot hx_top,
    frechetSubdiff_eq_subdifferential_of_convex_epigraph hf]

/-- In a Banach space `X`, for convex `S : Set X` and `xBar ∈ S`,
`mordukhovichNormalCone S xBar = frechetNormalCone S xBar`. -/
theorem mordukhovichNormalCone_eq_frechetNormalCone_of_convex [CompleteSpace X]
    {S : Set X} {xBar : X} (hS : Convex ℝ S) (hx : xBar ∈ S) :
    mordukhovichNormalCone S xBar = frechetNormalCone S xBar := by
  rw [mordukhovichNormalCone_def,
    mordukhovichSubdiff_eq_frechetSubdiff_of_convex_epigraph
      (convex_epigraph_charIndicator_iff.2 hS) (charIndicator_ne_bot S) (by simp [hx])]
  ext ξ; exact mem_frechetSubdiff_charIndicator_iff_mem_frechetNormalCone

/-- Every convex subset `S` of a real Banach space is weak-* normally regular at `xBar ∈ S`. -/
theorem _root_.Convex.isWeakStarNormallyRegularAt [CompleteSpace X] {S : Set X} {xBar : X}
    (hS : Convex ℝ S) (hx : xBar ∈ S) : IsWeakStarNormallyRegularAt S xBar :=
  ⟨hx, mordukhovichNormalCone_eq_frechetNormalCone_of_convex hS hx⟩

/-- **Extended-real convex constrained global optimality equivalence** on a Banach space `X`: for
`f : X → EReal` with convex epigraph never taking `⊥`, finite at `xBar ∈ S` and locally bounded
above near a feasible point `x₀ ∈ S ∩ dom f`, and convex `S : Set X`, `IsMinOn f S xBar` iff
`0 ∈ mordukhovichSubdiff f xBar + frechetNormalCone S xBar`. -/
theorem isMinOn_iff_zero_mem_mordukhovichSubdiff_add_normalCone_of_convex [CompleteSpace X]
    {f : X → EReal} {S : Set X} {xBar x₀ : X}
    (hf : Convex ℝ (epigraphSet f)) (hf_bot : ∀ x, f x ≠ ⊥) (hxBar_top : f xBar ≠ ⊤)
    (hx₀S : x₀ ∈ S) (_hx₀_top : f x₀ ≠ ⊤)
    (hM : ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, f w ≤ (M : EReal))
    (hS : Convex ℝ S) (hxBar : xBar ∈ S) :
    IsMinOn f S xBar ↔
      (0 : StrongDual ℝ X) ∈ mordukhovichSubdiff f xBar + frechetNormalCone S xBar := by
  rw [isMinOn_iff_zero_mem_subdifferential_add_charIndicator (topDualPairing ℝ X).flip hxBar
    (fun z _ ↦ hf_bot z) (hf_bot xBar) hxBar_top]
  have hsum_comm : (fun z ↦ f z + charIndicator S z) = fun z ↦ charIndicator S z + f z :=
    funext fun z ↦ add_comm _ _
  obtain ⟨M, hMU⟩ := hM
  have hqual : TauCeti.HasFenchelQualification (charIndicator S) f
      (ContinuousLinearMap.id ℝ X) :=
    TauCeti.hasFenchelQualification_iff.2
      ⟨charIndicator_ne_bot S, hf_bot, x₀, {w | f w ≤ (M : EReal)}, M, hMU, by simp [hx₀S],
        fun _ hw ↦ hw⟩
  have hadd := hqual.subdifferential_add_eq (convex_epigraph_charIndicator_iff.2 hS) hf xBar
  rw [TauCeti.strongDualPairing_def] at hadd
  rw [hsum_comm, hadd]
  have hnormal : TauCeti.subdifferential (topDualPairing ℝ X).flip (charIndicator S) xBar =
      frechetNormalCone S xBar := by
    rw [← frechetSubdiff_eq_subdifferential_of_convex_epigraph
      (convex_epigraph_charIndicator_iff.2 hS)]
    ext ξ; exact mem_frechetSubdiff_charIndicator_iff_mem_frechetNormalCone
  rw [hnormal, ← mordukhovichSubdiff_eq_subdifferential_of_convex_epigraph hf hf_bot hxBar_top,
    add_comm]

/-- **Continuous-at-a-feasible-point corollary** of
`isMinOn_iff_zero_mem_mordukhovichSubdiff_add_normalCone_of_convex`: if `f : X → EReal` is
continuous at `x₀ ∈ S` with `f x₀ ≠ ⊤`, local upper boundedness holds automatically. -/
theorem isMinOn_iff_zero_mem_mordukhovichSubdiff_add_normalCone_of_continuousAt [CompleteSpace X]
    {f : X → EReal} {S : Set X} {xBar x₀ : X}
    (hf : Convex ℝ (epigraphSet f)) (hf_bot : ∀ x, f x ≠ ⊥) (hxBar_top : f xBar ≠ ⊤)
    (hx₀S : x₀ ∈ S) (hx₀_top : f x₀ ≠ ⊤) (hf_cont : ContinuousAt f x₀)
    (hS : Convex ℝ S) (hxBar : xBar ∈ S) :
    IsMinOn f S xBar ↔
      (0 : StrongDual ℝ X) ∈ mordukhovichSubdiff f xBar + frechetNormalCone S xBar := by
  have hlt : f x₀ < (((f x₀).toReal + 1 : ℝ) : EReal) := by
    conv_lhs => rw [← EReal.coe_toReal hx₀_top (hf_bot x₀)]
    exact EReal.coe_lt_coe_iff.2 (lt_add_one _)
  have hM : ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, f w ≤ (M : EReal) :=
    ⟨(f x₀).toReal + 1, (hf_cont.eventually (Iio_mem_nhds hlt)).mono fun _ hw ↦ hw.le⟩
  exact isMinOn_iff_zero_mem_mordukhovichSubdiff_add_normalCone_of_convex
    hf hf_bot hxBar_top hx₀S hx₀_top hM hS hxBar

/-- **Convex constrained global optimality equivalence**: for convex `f : X → ℝ` continuous at
`xBar` and convex `S : Set X` with `xBar ∈ S`, `IsMinOn f S xBar` iff
`0 ∈ mordukhovichSubdiffReal f xBar + frechetNormalCone S xBar`. -/
theorem isMinOn_iff_zero_mem_mordukhovichSubdiffReal_add_normalCone_of_convex
    {f : X → ℝ} {S : Set X} {xBar : X}
    (hf_conv : ConvexOn ℝ univ f) (hf_cont : ContinuousAt f xBar)
    (hS : Convex ℝ S) (hx : xBar ∈ S) :
    IsMinOn f S xBar ↔
      (0 : StrongDual ℝ X) ∈ mordukhovichSubdiffReal f xBar + frechetNormalCone S xBar := by
  rw [isMinOn_coe_iff_zero_mem_subdifferential_add_charIndicator (topDualPairing ℝ X).flip hx]
  have hsum_comm : (fun z ↦ (f z : EReal) + charIndicator S z) =
      fun z ↦ charIndicator S z + (f z : EReal) := funext fun z ↦ add_comm _ _
  have hepi : Convex ℝ {p : X × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)} := by
    simpa [EReal.coe_le_coe_iff] using hf_conv.convex_epigraph
  have hqual : TauCeti.HasFenchelQualification (charIndicator S) (fun z ↦ (f z : EReal))
      (ContinuousLinearMap.id ℝ X) :=
    TauCeti.hasFenchelQualification_iff.2
      ⟨charIndicator_ne_bot S, fun _ ↦ EReal.coe_ne_bot _, xBar, {w | f w ≤ f xBar + 1}, f xBar + 1,
        (hf_cont.eventually (Iio_mem_nhds (lt_add_one (f xBar)))).mono fun _ hw ↦ hw.le,
        by simp [hx], fun _ hw ↦ EReal.coe_le_coe_iff.2 hw⟩
  have hadd := hqual.subdifferential_add_eq (convex_epigraph_charIndicator_iff.2 hS) hepi xBar
  rw [TauCeti.strongDualPairing_def] at hadd
  rw [hsum_comm, hadd]
  have hnormal : TauCeti.subdifferential (topDualPairing ℝ X).flip (charIndicator S) xBar =
      frechetNormalCone S xBar := by
    rw [← frechetSubdiff_eq_subdifferential_of_convex_epigraph
      (convex_epigraph_charIndicator_iff.2 hS)]
    ext ξ; exact mem_frechetSubdiff_charIndicator_iff_mem_frechetNormalCone
  rw [hnormal, ← mordukhovichSubdiffReal_eq_subdifferential_of_convexOn hf_conv hf_cont, add_comm]

end NormedCalc

/-! ### `[Nontrivial]` Positive and Negative Separation Witnesses -/

section Witnesses

private lemma id_clm_ne_zero : (ContinuousLinearMap.id ℝ ℝ : StrongDual ℝ ℝ) ≠ 0 := fun h ↦ by
  have h1 := congrArg (· (1 : ℝ)) h; norm_num at h1

/-- `[Nontrivial]` positive witness for `analyticEpsSubdiff`. -/
theorem exists_nontrivial_analyticEpsSubdiff :
    ∃ (f : ℝ → EReal) (x : ℝ) (ε : ℝ) (ξ : StrongDual ℝ ℝ),
      0 < ε ∧ ξ ∈ analyticEpsSubdiff ε f x ∧ ξ ∉ frechetSubdiff f x := by
  refine ⟨fun t : ℝ ↦ ((id : ℝ → ℝ) t : EReal), 0, 1, (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ,
    zero_lt_one, ?_, ?_⟩
  · have hid : ContinuousLinearMap.id ℝ ℝ ∈
        analyticEpsSubdiff 0 (fun t : ℝ ↦ ((id : ℝ → ℝ) t : EReal)) 0 := by
      rw [analyticEpsSubdiff_zero_eq_frechetSubdiff]
      exact (hasFDerivAt_id (0 : ℝ)).mem_frechetSubdiff
    have hnorm : ‖(2 : ℝ) • ContinuousLinearMap.id ℝ ℝ - ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 := by
      rw [show (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ - ContinuousLinearMap.id ℝ ℝ =
          ContinuousLinearMap.id ℝ ℝ by ext; simp; ring, ContinuousLinearMap.norm_id]
    simpa only [zero_add] using mem_analyticEpsSubdiff_of_norm_sub_le hid hnorm
  · rw [(hasFDerivAt_id (0 : ℝ)).frechetSubdiff_coe_eq_singleton, mem_singleton_iff]
    intro h; have h1 := congrArg (· (1 : ℝ)) h; norm_num at h1

/-- `[Nontrivial]` negative witness for `analyticEpsSubdiff`. -/
theorem exists_nontrivial_not_mem_analyticEpsSubdiff :
    ∃ (f : ℝ → EReal) (x : ℝ) (ε : ℝ) (ξ : StrongDual ℝ ℝ),
      0 < ε ∧ ξ ∉ analyticEpsSubdiff ε f x := by
  refine ⟨fun t ↦ (t : EReal), 0, 1, (3 : ℝ) • ContinuousLinearMap.id ℝ ℝ, zero_lt_one, ?_⟩
  rw [mem_analyticEpsSubdiff_coe_iff]; rintro ⟨_, h⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (h (1 / 2) (by norm_num))
  have hpt := hball (y := δ / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
  rw [show ‖δ / 2 - 0‖ = δ / 2 by rw [sub_zero, Real.norm_of_nonneg (half_pos hδ).le]] at hpt
  change 0 + 3 * (δ / 2 - 0) - (1 + 1 / 2) * (δ / 2) ≤ δ / 2 at hpt; linarith

/-- `[Nontrivial]` positive witness for `mordukhovichSubdiffReal`. -/
theorem exists_nontrivial_mordukhovichSubdiffReal :
    ∃ (f : ℝ → ℝ) (x : ℝ) (ξ : StrongDual ℝ ℝ), ξ ∈ mordukhovichSubdiffReal f x ∧ ξ ≠ 0 :=
  ⟨id, 0, ContinuousLinearMap.id ℝ ℝ, (hasFDerivAt_id (0 : ℝ)).mem_mordukhovichSubdiffReal,
    id_clm_ne_zero⟩

/-- `[Nontrivial]` negative witness for `mordukhovichSubdiffReal`. -/
theorem exists_nontrivial_not_mem_mordukhovichSubdiffReal :
    ∃ (f : ℝ → ℝ) (x : ℝ) (ξ : StrongDual ℝ ℝ), ξ ∉ mordukhovichSubdiffReal f x := by
  refine ⟨id, 0, 0, ?_⟩
  rw [mordukhovichSubdiffReal_eq_frechetSubdiff_of_convexOn (convexOn_id convex_univ)
      continuous_id.continuousAt,
    (hasFDerivAt_id (0 : ℝ)).frechetSubdiff_coe_eq_singleton, mem_singleton_iff]
  exact id_clm_ne_zero.symm

/-- `[Nontrivial]` positive witness for `singularSubdiffReal`: `id ≠ 0` belongs to
`singularSubdiffReal (fun t ↦ √|t|) 0`. -/
theorem exists_nontrivial_singularSubdiffReal :
    ∃ (f : ℝ → ℝ) (x : ℝ) (ξ : StrongDual ℝ ℝ), ξ ∈ singularSubdiffReal f x ∧ ξ ≠ 0 := by
  let f : ℝ → ℝ := fun t ↦ Real.sqrt |t|
  refine ⟨f, 0, ContinuousLinearMap.id ℝ ℝ, ?_, id_clm_ne_zero⟩
  let u : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹ ^ 2
  let lam : ℕ → ℝ := fun n ↦ 2 * ((n : ℝ) + 1)⁻¹
  let η : ℕ → StrongDual ℝ ℝ := fun n ↦ (((n : ℝ) + 1) / 2) • ContinuousLinearMap.id ℝ ℝ
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hf_eq : ∀ n, f (u n) = ((n : ℝ) + 1)⁻¹ := fun n ↦ by
    dsimp [f, u]; rw [abs_of_pos (by positivity), Real.sqrt_sq (by positivity)]
  have hderiv : ∀ n, HasFDerivAt f (η n) (u n) := fun n ↦ by
    have hpos : 0 < u n := by dsimp [u]; positivity
    have h1 := Real.hasDerivAt_sqrt hpos.ne'
    rw [show 1 / (2 * Real.sqrt (u n)) = ((n : ℝ) + 1) / 2 by
      rw [show Real.sqrt (u n) = ((n : ℝ) + 1)⁻¹ from Real.sqrt_sq (by positivity)]; field_simp]
      at h1
    have hloc : f =ᶠ[𝓝 (u n)] Real.sqrt :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (Set.mem_Ioi.2 hpos)) fun t ht ↦ by
        dsimp [f]; rw [abs_of_pos ht]
    convert (h1.congr_of_eventuallyEq hloc).hasFDerivAt using 1; ext; simp [η]
  have hprod : ∀ n, lam n • η n = ContinuousLinearMap.id ℝ ℝ := fun n ↦ by
    ext; dsimp [lam, η]; have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]; field_simp
  exact mem_singularSubdiffReal_iff.2 ⟨u, fun _ ↦ 0, lam, η, fun _ ↦ le_rfl,
    fun n ↦ by dsimp [lam]; positivity, tendsto_const_nhds, by simpa [lam] using hinv.const_mul 2,
    by simpa [u] using hinv.pow 2, by simpa [f, hf_eq] using hinv,
    fun n ↦ by rw [analyticEpsSubdiff_zero_eq_frechetSubdiff]; exact (hderiv n).mem_frechetSubdiff,
    by simp [hprod]⟩

/-- `[Nontrivial]` negative witness for `singularSubdiffReal`. -/
theorem exists_nontrivial_not_mem_singularSubdiffReal :
    ∃ (f : ℝ → ℝ) (x : ℝ) (ξ : StrongDual ℝ ℝ), ξ ∉ singularSubdiffReal f x :=
  ⟨id, 0, ContinuousLinearMap.id ℝ ℝ, fun h ↦ id_clm_ne_zero (mem_singleton_iff.1
    (singularSubdiffReal_subset_singleton_zero_of_lipschitzOnWith (K := 1) (s := univ)
      Filter.univ_mem LipschitzWith.id.lipschitzOnWith h))⟩

/-- `[Nontrivial]` positive witness for `mordukhovichNormalCone`. -/
theorem exists_nontrivial_mordukhovichNormalCone :
    ∃ (S : Set ℝ) (x : ℝ) (ξ : StrongDual ℝ ℝ), ξ ∈ mordukhovichNormalCone S x ∧ ξ ≠ 0 :=
  ⟨Set.Iic 0, 0, ContinuousLinearMap.id ℝ ℝ, frechetNormalCone_subset_mordukhovichNormalCone _ _
    ((mem_frechetNormalCone_iff_of_convex (convex_Iic 0) (Set.mem_Iic.2 le_rfl)).2
      fun _ hy ↦ by simpa using hy), id_clm_ne_zero⟩

/-- `[Nontrivial]` negative witness for `mordukhovichNormalCone`. -/
theorem exists_nontrivial_not_mem_mordukhovichNormalCone :
    ∃ (S : Set ℝ) (x : ℝ) (ξ : StrongDual ℝ ℝ), x ∈ S ∧ ξ ∉ mordukhovichNormalCone S x := by
  refine ⟨Set.Iic 0, 0, -(ContinuousLinearMap.id ℝ ℝ), Set.mem_Iic.2 le_rfl, ?_⟩
  rw [mordukhovichNormalCone_eq_frechetNormalCone_of_convex (convex_Iic 0) (Set.mem_Iic.2 le_rfl),
    mem_frechetNormalCone_iff_of_convex (convex_Iic 0) (Set.mem_Iic.2 le_rfl)]
  intro h; have hneg := h (-1) (by norm_num); norm_num at hneg

/-- `[Nontrivial]` positive witness for `IsSNCAt`. -/
theorem exists_nontrivial_isSNCAt : ∃ (S : Set ℝ) (x : ℝ), IsSNCAt S x :=
  ⟨Set.Iic 0, 0, isSNCAt_of_finiteDimensional (Set.mem_Iic.2 le_rfl)⟩

private lemma lp1_nontrivial : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 1) :=
  ⟨⟨lp.single 1 0 (1 : ℝ), 0, fun h ↦ by
    have h0 := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 1 ↦ f 0) h; simp [lp.single_apply] at h0⟩⟩

private lemma tendsto_lp1_evalCLM_weakDual_zero :
    Tendsto (fun n : ℕ ↦ WeakDual.toStrongDual.symm
      (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 n)) atTop (𝓝 0) := by
  rw [WeakDual.tendsto_iff_forall_eval_tendsto]; intro x
  change Tendsto (fun n : ℕ ↦ x n) atTop (𝓝 0)
  have hmem : Memℓp (x : ℕ → ℝ) 1 := lp.memℓp x
  rw [memℓp_gen_iff (by simp : (0 : ℝ) < (1 : ENNReal).toReal)] at hmem
  have hsum : Summable (fun n : ℕ ↦ ‖x n‖) := by simpa using hmem
  exact tendsto_zero_iff_norm_tendsto_zero.2 hsum.tendsto_atTop_zero

/-- `[Nontrivial]` negative witness for `IsSNCAt`: `{0}` in `ℓ¹(ℕ, ℝ)` fails SNC at `0 ∈ {0}`. -/
theorem exists_nontrivial_not_isSNCAt :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : Nontrivial X)
      (S : Set X) (xBar : X), xBar ∈ S ∧ ¬ IsSNCAt S xBar := by
  let X := lp (fun _ : ℕ ↦ ℝ) 1
  refine ⟨X, inferInstance, inferInstance, lp1_nontrivial, {(0 : X)}, 0, Set.mem_singleton 0, ?_⟩
  intro hSNC
  let η : ℕ → StrongDual ℝ X := fun n ↦ lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 n
  have hmem : ∀ n, η n ∈ epsNormalSet 0 ({(0 : X)} : Set X) 0 := fun n ↦ by
    rw [epsNormalSet_zero_eq_frechetNormalCone, mem_frechetNormalCone_iff]
    exact ⟨Set.mem_singleton 0, fun _ _ ↦ eventually_nhdsWithin_iff.2
      (Eventually.of_forall fun y hy ↦ by rw [Set.mem_singleton_iff.1 hy]; simp)⟩
  have hlim := hSNC.2 (fun _ ↦ 0) (fun _ ↦ 0) η (fun _ ↦ le_rfl) tendsto_const_nhds
    (fun _ ↦ Set.mem_singleton 0) tendsto_const_nhds hmem tendsto_lp1_evalCLM_weakDual_zero
  have hge1 : ∀ n, (1 : ℝ) ≤ ‖η n‖ := fun n ↦ by
    let e : X := lp.single 1 n (1 : ℝ)
    have h1 := (η n).le_opNorm e
    rw [show η n e = 1 by exact lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) 1 n 1,
      show ‖e‖ = 1 by rw [lp.norm_single (by norm_num)]; simp, norm_one, mul_one] at h1
    exact h1
  linarith [ge_of_tendsto' hlim hge1]

/-- `[Nontrivial]` positive witness for `IsSNECAtReal`. -/
theorem exists_nontrivial_isSNECAtReal : ∃ (f : ℝ → ℝ) (x : ℝ), IsSNECAtReal f x :=
  ⟨id, 0, isSNECAtReal_of_finiteDimensional id 0⟩

/-- `[Nontrivial]` negative witness for `IsSNECAtReal`: `x ↦ if x = 0 then 0 else 1` on `ℓ¹(ℕ, ℝ)`
fails `IsSNECAtReal` at `0`. -/
theorem exists_nontrivial_not_isSNECAtReal :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : Nontrivial X)
      (f : X → ℝ) (xBar : X), ¬ IsSNECAtReal f xBar := by
  classical
  let X := lp (fun _ : ℕ ↦ ℝ) 1
  let f : X → ℝ := fun x ↦ if x = 0 then 0 else 1
  refine ⟨X, inferInstance, inferInstance, lp1_nontrivial, f, 0, ?_⟩
  rw [isSNECAtReal_iff]; intro hSNC
  have hf0 : f 0 = 0 := by simp [f]
  let η : ℕ → StrongDual ℝ (X × ℝ) := fun n ↦
    (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 n).comp (ContinuousLinearMap.fst ℝ X ℝ)
  have hmem : ∀ n, η n ∈ epsNormalSet 0 (epigraphSet (fun x ↦ (f x : EReal))) (0, f 0) :=
    fun n ↦ by
      rw [epsNormalSet_zero_eq_frechetNormalCone, mem_frechetNormalCone_iff_exists_pos]
      refine ⟨by simp, fun ε _ ↦ ⟨1, zero_lt_one, fun p hp hnorm ↦ ?_⟩⟩
      rw [hf0] at hnorm ⊢
      have hp2 : p.2 < 1 := (le_abs_self p.2).trans_lt
        (by simpa [Real.norm_eq_abs] using (norm_snd_le (p - ((0 : X), (0 : ℝ)))).trans_lt hnorm)
      have hp1 : p.1 = 0 := by
        by_contra hne
        have hle : (1 : ℝ) ≤ p.2 := by simpa [f, hne] using EReal.coe_le_coe_iff.1 hp
        linarith
      rw [show η n (p - (0, 0)) = 0 by
        change (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 n) (p.1 - 0) = 0; rw [hp1, sub_zero, map_zero]]
      positivity
  have hweak : Tendsto (fun n ↦ WeakDual.toStrongDual.symm (η n)) atTop (𝓝 0) := by
    rw [WeakDual.tendsto_iff_forall_eval_tendsto]; intro p
    change Tendsto (fun n : ℕ ↦ (p.1 : ℕ → ℝ) n) atTop (𝓝 0)
    exact WeakDual.tendsto_iff_forall_eval_tendsto.1 tendsto_lp1_evalCLM_weakDual_zero p.1
  have hlim := hSNC.2 (fun _ ↦ (0, f 0)) (fun _ ↦ 0) η (fun _ ↦ le_rfl) tendsto_const_nhds
    (fun _ ↦ by simp) tendsto_const_nhds hmem hweak
  have hge1 : ∀ n, (1 : ℝ) ≤ ‖η n‖ := fun n ↦ by
    let e0 : X := lp.single 1 n (1 : ℝ)
    let e : X × ℝ := (e0, 0)
    have h1 := (η n).le_opNorm e
    rw [show η n e = 1 by exact lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) 1 n 1,
      show ‖e‖ = 1 by
        have hs : ‖e0‖ = 1 := by rw [lp.norm_single (by norm_num)]; simp
        simp [e, Prod.norm_def, hs], norm_one, mul_one] at h1
    exact h1
  linarith [ge_of_tendsto' hlim hge1]

end Witnesses

end VariationalAnalysis
