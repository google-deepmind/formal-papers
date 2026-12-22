/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Bidirectional Separable Coordinatewise Subdifferential Calculus

This module establishes exact bidirectional coordinatewise factorizations of the Fenchel–Moreau
convex subdifferential (`TauCeti.subdifferential`), the Fréchet (regular) subdifferential
(`VariationalAnalysis.frechetSubdiff`), and the Mordukhovich (limiting) subdifferential
(`VariationalAnalysis.limitingSubdiff`) for finite separable coordinatewise sums across product
spaces `∀ i : ι, F i`, `ℓ_p` product spaces `PiLp p F`, and finite-dimensional Euclidean spaces
`EuclideanSpace ℝ ι`, together with smooth-plus-separable stationary-point characterizations.

## Main declarations

- `VariationalAnalysis.mem_subdifferential_evalPairing_sum_pi_iff`,
  `VariationalAnalysis.mem_subdifferential_evalPairing_sum_euclidean_iff`.
- `VariationalAnalysis.mem_frechetSubdiff_sum_pi_iff`,
  `VariationalAnalysis.mem_limitingSubdiff_sum_pi_coe_iff`,
  `VariationalAnalysis.mem_frechetSubdiff_sum_piLp_iff`,
  `VariationalAnalysis.mem_limitingSubdiff_sum_piLp_coe_iff`.
- `VariationalAnalysis.mem_frechetSubdiff_sum_euclidean_iff`,
  `VariationalAnalysis.mem_limitingSubdiff_sum_euclidean_iff`,
  `VariationalAnalysis.zero_mem_limitingSubdiff_add_sum_euclidean_iff`,
  `VariationalAnalysis.zero_mem_limitingSubdiff_add_sum_euclidean_iff_of_hasFDerivAt`,
  `VariationalAnalysis.zero_mem_limitingSubdiff_add_sum_euclidean_iff_of_continuousAt_fderiv`,
  `VariationalAnalysis.zero_mem_limitingSubdiff_add_sum_euclidean_iff_of_hasGradientAt`.

## References

* Jan Harold Alcantara, Chieu Thanh Nguyen, Takayuki Okuno, Akiko Takeda, Jein-Shan Chen,
  *Unified Smoothing Approach for Best Hyperparameter Selection Problem Using a Bilevel
  Optimization Strategy*, arXiv:2110.12630 (2021) (source licensed under CC0 1.0).
-/

public section

open Filter
open scoped Topology ENNReal Gradient InnerProductSpace

namespace VariationalAnalysis

section SeparablePi

private lemma ereal_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, EReal.coe_add, ih, Finset.sum_insert ha]

private lemma clm_eq_sum_comp_single_proj {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, SeminormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (ξ : (∀ i, F i) →L[ℝ] ℝ) :
    (∑ i : ι, (ξ.comp (ContinuousLinearMap.single (R := ℝ) (φ := F) i)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := F) i)) = ξ := by
  ext v
  rw [sum_apply]
  exact ContinuousLinearMap.sum_comp_single ℝ F ξ v

private lemma ereal_sum_eq_coe_sum_toReal {ι : Type*} [Fintype ι] {F : ι → Type*}
    {φ : ∀ i, F i → EReal} {x : ∀ i, F i}
    (hbot : ∀ i, φ i (x i) ≠ ⊥) (htop : ∀ i, φ i (x i) ≠ ⊤) :
    (∑ j : ι, φ j (x j)) = (((∑ j : ι, (φ j (x j)).toReal : ℝ) : EReal)) := by
  rw [ereal_coe_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (EReal.coe_toReal (htop j) (hbot j)).symm

/-- **Bidirectional Fenchel–Moreau subdifferential factorization on finite product spaces**: when
every coordinate functional `φ i` is finite at `x i`, `ξ` belongs to
`TauCeti.subdifferential (topDualPairing ℝ (∀ i, F i)).flip` of `y ↦ ∑ i, φ i (y i)` at `x` if
and only if `ξ ∘ single i` belongs to
`TauCeti.subdifferential (topDualPairing ℝ (F i)).flip (φ i) (x i)` for every `i : ι`. -/
theorem mem_subdifferential_evalPairing_sum_pi_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : ι → Type*} [∀ i, SeminormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    {φ : ∀ i, F i → EReal} {x : ∀ i, F i}
    (hbot : ∀ i, φ i (x i) ≠ ⊥) (htop : ∀ i, φ i (x i) ≠ ⊤)
    {ξ : (∀ i, F i) →L[ℝ] ℝ} :
    ξ ∈ TauCeti.subdifferential (topDualPairing ℝ (∀ i, F i)).flip
        (fun y : ∀ i, F i ↦ ∑ i : ι, φ i (y i)) x ↔
      ∀ i : ι, ξ.comp (ContinuousLinearMap.single (R := ℝ) (φ := F) i) ∈
        TauCeti.subdifferential (topDualPairing ℝ (F i)).flip (φ i) (x i) := by
  have hsum_x : (∑ j : ι, φ j (x j)) = (((∑ j : ι, (φ j (x j)).toReal : ℝ) : EReal)) :=
    ereal_sum_eq_coe_sum_toReal hbot htop
  constructor
  · intro hξ i
    rw [TauCeti.mem_subdifferential_iff] at hξ ⊢
    refine ⟨hbot i, htop i, fun z ↦ ?_⟩
    let slice : ∀ j, F j := x + ContinuousLinearMap.single (R := ℝ) (φ := F) i (z - x i)
    have hz := hξ.2.2 slice
    have hsub : slice - x = ContinuousLinearMap.single (R := ℝ) (φ := F) i (z - x i) :=
      add_sub_cancel_left _ _
    let rest : ℝ := ∑ j ∈ Finset.univ.erase i, (φ j (x j)).toReal
    have hlhs :
        (∑ j : ι, φ j (x j)) + ((topDualPairing ℝ (∀ j, F j)).flip (slice - x) ξ : EReal) =
        ((((φ i (x i)).toReal + (ξ.comp (ContinuousLinearMap.single (R := ℝ) (φ := F) i)) (z - x i)
          + rest : ℝ) : EReal)) := by
      rw [hsum_x, hsub, LinearMap.flip_apply, topDualPairing_apply, ← EReal.coe_add,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      exact congrArg (fun r : ℝ ↦ (r : EReal))
        (by dsimp only [rest, ContinuousLinearMap.comp_apply]; ring)
    have hrhs : (∑ j : ι, φ j (slice j)) = φ i z + (rest : EReal) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hi : slice i = z := by simp [slice]
      rw [hi]
      congr 1
      rw [ereal_coe_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ i := Finset.ne_of_mem_erase hj
      have hj_eq : slice j = x j := by simp [slice, Pi.single_eq_of_ne hne]
      rw [hj_eq, EReal.coe_toReal (htop j) (hbot j)]
    rw [hlhs, hrhs] at hz
    rw [← EReal.coe_toReal (htop i) (hbot i), LinearMap.flip_apply, topDualPairing_apply,
      ← EReal.coe_add]
    generalize φ i z = w at hz ⊢
    induction w with
    | bot =>
      rw [EReal.bot_add] at hz
      exact False.elim (EReal.coe_ne_bot _ (le_bot_iff.1 hz))
    | top => exact le_top
    | coe s =>
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hz
      rw [EReal.coe_le_coe_iff]
      linarith
  · intro h
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨hsum_x ▸ EReal.coe_ne_bot _, hsum_x ▸ EReal.coe_ne_top _, fun y ↦ ?_⟩
    have hxi : ξ (y - x) =
        ∑ i : ι, (ξ.comp (ContinuousLinearMap.single (R := ℝ) (φ := F) i)) (y i - x i) := by
      conv_lhs => rw [← clm_eq_sum_comp_single_proj ξ]
      simp
    have hlhs : (∑ i : ι, φ i (x i)) + ((topDualPairing ℝ (∀ i, F i)).flip (y - x) ξ : EReal) =
        ∑ i : ι, (φ i (x i) +
          ((topDualPairing ℝ (F i)).flip (y i - x i)
            (ξ.comp (ContinuousLinearMap.single (R := ℝ) (φ := F) i)) : EReal)) := by
      rw [hsum_x, LinearMap.flip_apply, topDualPairing_apply, hxi, ← EReal.coe_add,
        ← Finset.sum_add_distrib, ereal_coe_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [EReal.coe_add, EReal.coe_toReal (htop i) (hbot i), LinearMap.flip_apply,
        topDualPairing_apply]
    rw [hlhs]
    exact Finset.sum_le_sum fun i _ ↦ ((TauCeti.mem_subdifferential_iff _).1 (h i)).2.2 (y i)

/-- **Bidirectional Fréchet subdifferential factorization on finite product spaces**: when every
coordinate functional `φ i` is finite at `x i`, `ξ` belongs to the Fréchet subdifferential of
`y ↦ ∑ i, φ i (y i)` at `x` if and only if `ξ ∘ single i ∈ frechetSubdiff (φ i) (x i)` for every
`i : ι`. -/
theorem mem_frechetSubdiff_sum_pi_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, SeminormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    {φ : ∀ i, F i → EReal} {x : ∀ i, F i}
    (hbot : ∀ i, φ i (x i) ≠ ⊥) (htop : ∀ i, φ i (x i) ≠ ⊤)
    {ξ : (∀ i, F i) →L[ℝ] ℝ} :
    ξ ∈ frechetSubdiff (fun y : ∀ i, F i ↦ ∑ i : ι, φ i (y i)) x ↔
      ∀ i : ι,
        ξ.comp (ContinuousLinearMap.single (R := ℝ) (φ := F) i) ∈ frechetSubdiff (φ i) (x i) := by
  constructor
  · intro hξ i
    rw [mem_frechetSubdiff_iff] at hξ ⊢
    refine ⟨hbot i, htop i, fun ε hε ↦ ?_⟩
    let slice : F i → ∀ j, F j := fun z ↦
      x + ContinuousLinearMap.single (R := ℝ) (φ := F) i (z - x i)
    have hslice_cont : Continuous slice :=
      continuous_const.add ((ContinuousLinearMap.single (R := ℝ) (φ := F) i).continuous.comp
        (continuous_id.sub continuous_const))
    have hslice_self : slice (x i) = x := by simp [slice]
    have hslice_tendsto : Tendsto slice (𝓝 (x i)) (𝓝 x) := by
      simpa only [hslice_self] using hslice_cont.tendsto (x i)
    have hev : ∀ᶠ z in 𝓝 (x i),
        ((((∑ j : ι, φ j (x j)).toReal + ξ (slice z - x) -
          ε * ‖slice z - x‖ : ℝ) : EReal)) ≤ ∑ j : ι, φ j (slice z j) :=
      hslice_tendsto.eventually (hξ.2.2 ε hε)
    have hsum_x : (∑ j : ι, φ j (x j)) = (((∑ j : ι, (φ j (x j)).toReal : ℝ) : EReal)) :=
      ereal_sum_eq_coe_sum_toReal hbot htop
    filter_upwards [hev] with z hz
    have hsub : slice z - x = ContinuousLinearMap.single (R := ℝ) (φ := F) i (z - x i) :=
      add_sub_cancel_left _ _
    have hnorm : ‖slice z - x‖ ≤ ‖z - x i‖ := by
      rw [hsub]
      calc ‖ContinuousLinearMap.single (R := ℝ) (φ := F) i (z - x i)‖
          ≤ ‖ContinuousLinearMap.single (R := ℝ) (φ := F) i‖ * ‖z - x i‖ :=
            (ContinuousLinearMap.single (R := ℝ) (φ := F) i).le_opNorm (z - x i)
        _ ≤ 1 * ‖z - x i‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_single_le_one ℝ F i)
              (norm_nonneg _)
        _ = ‖z - x i‖ := one_mul _
    have hslice_i : slice z i = z := by simp [slice]
    have hslice_ne : ∀ j : ι, j ≠ i → slice z j = x j := fun j hj ↦ by
      simp [slice, Pi.single_eq_of_ne hj]
    let rest : ℝ := ∑ j ∈ Finset.univ.erase i, (φ j (x j)).toReal
    have hsum_tr : (∑ j : ι, φ j (x j)).toReal = (φ i (x i)).toReal + rest := by
      rw [hsum_x, EReal.toReal_coe, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrhs : (∑ j : ι, φ j (slice z j)) = φ i z + (rest : EReal) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hslice_i]
      congr 1
      rw [ereal_coe_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hslice_ne j (Finset.ne_of_mem_erase hj), EReal.coe_toReal (htop j) (hbot j)]
    rw [hsum_tr, hsub, hrhs] at hz
    have hxi : ξ (ContinuousLinearMap.single (R := ℝ) (φ := F) i (z - x i)) =
        (ξ.comp (ContinuousLinearMap.single (R := ℝ) (φ := F) i)) (z - x i) := rfl
    rw [hxi] at hz
    generalize φ i z = w at hz ⊢
    induction w with
    | bot =>
      rw [EReal.bot_add] at hz
      exact False.elim (EReal.coe_ne_bot _ (le_bot_iff.1 hz))
    | top => exact le_top
    | coe s =>
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hz
      rw [EReal.coe_le_coe_iff]
      rw [← hsub] at hz
      nlinarith [mul_le_mul_of_nonneg_left hnorm hε.le]
  · intro h
    rw [← clm_eq_sum_comp_single_proj ξ]
    exact mem_frechetSubdiff_sum_pi h

/-- **Bidirectional limiting subdifferential factorization for continuous real summands**: when
each `f i : F i → ℝ` is continuous, `ξ` belongs to the limiting subdifferential of
`y ↦ ((∑ i, f i (y i) : ℝ) : EReal)` at `x` if and only if
`ξ ∘ single i ∈ limitingSubdiff (fun z ↦ (f i z : EReal)) (x i)` for every `i : ι`. -/
theorem mem_limitingSubdiff_sum_pi_coe_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, SeminormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    {f : ∀ i, F i → ℝ} (hf : ∀ i, Continuous (f i)) {x : ∀ i, F i}
    {ξ : (∀ i, F i) →L[ℝ] ℝ} :
    ξ ∈ limitingSubdiff (fun y : ∀ i, F i ↦ ((∑ i : ι, f i (y i) : ℝ) : EReal)) x ↔
      ∀ i : ι, ξ.comp (ContinuousLinearMap.single (R := ℝ) (φ := F) i) ∈
        limitingSubdiff (fun z ↦ (f i z : EReal)) (x i) := by
  have hfun : (fun y : ∀ i, F i ↦ ((∑ i : ι, f i (y i) : ℝ) : EReal)) =
      fun y : ∀ i, F i ↦ ∑ i : ι, (f i (y i) : EReal) := by
    ext y; exact ereal_coe_sum Finset.univ (fun i ↦ f i (y i))
  rw [hfun]
  constructor
  · intro hξ i
    rw [mem_limitingSubdiff_iff] at hξ ⊢
    rcases hξ with ⟨_, _, u, η, hmem, hu, _, hη⟩
    have hu_i : Tendsto (fun n ↦ u n i) atTop (𝓝 (x i)) :=
      (tendsto_pi_nhds.1 hu) i
    have hval_i : Tendsto (fun n ↦ ((f i (u n i) : EReal)).toReal) atTop
        (𝓝 ((f i (x i) : EReal)).toReal) := by
      simpa only [EReal.toReal_coe, Function.comp_def] using ((hf i).tendsto (x i)).comp hu_i
    have hc : Continuous (fun ω : (∀ j, F j) →L[ℝ] ℝ ↦
        ω.comp (ContinuousLinearMap.single (R := ℝ) (φ := F) i)) :=
      ((ContinuousLinearMap.compL ℝ (F i) (∀ j, F j) ℝ).flip
        (ContinuousLinearMap.single (R := ℝ) (φ := F) i)).continuous
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _,
      fun n ↦ u n i,
      fun n ↦ (η n).comp (ContinuousLinearMap.single (R := ℝ) (φ := F) i),
      fun n ↦ (mem_frechetSubdiff_sum_pi_iff (φ := fun j z ↦ (f j z : EReal))
        (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_top _)).1 (hmem n) i,
      hu_i, hval_i, (hc.tendsto ξ).comp hη⟩
  · intro h
    rw [← clm_eq_sum_comp_single_proj ξ]
    exact mem_limitingSubdiff_sum_pi h

/-- **Bidirectional Fréchet subdifferential factorization on `PiLp p F`**: for `1 ≤ p` and finite
index type `ι`, when every coordinate functional `φ i` is finite at `x.ofLp i`, `ξ` belongs to the
Fréchet subdifferential of `y ↦ ∑ i, φ i (y.ofLp i)` at `x` if and only if its pullback along the
`i`-th `PiLp` coordinate injection belongs to `frechetSubdiff (φ i) (x.ofLp i)` for every `i`. -/
theorem mem_frechetSubdiff_sum_piLp_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {F : ι → Type*} [∀ i, SeminormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    {φ : ∀ i, F i → EReal} {x : PiLp p F}
    (hbot : ∀ i, φ i (x.ofLp i) ≠ ⊥) (htop : ∀ i, φ i (x.ofLp i) ≠ ⊤)
    {ξ : StrongDual ℝ (PiLp p F)} :
    ξ ∈ frechetSubdiff (fun y : PiLp p F ↦ ∑ i : ι, φ i (y.ofLp i)) x ↔
      ∀ i : ι,
        (ξ.comp ((PiLp.continuousLinearEquiv p ℝ F).symm : (∀ j, F j) →L[ℝ] PiLp p F)).comp
          (ContinuousLinearMap.single (R := ℝ) (φ := F) i) ∈
            frechetSubdiff (φ i) (x.ofLp i) := by
  let e : PiLp p F ≃L[ℝ] ∀ j, F j := PiLp.continuousLinearEquiv p ℝ F
  let Φ : (∀ j, F j) → EReal := fun z ↦ ∑ i : ι, φ i (z i)
  let ζ : (∀ j, F j) →L[ℝ] ℝ := ξ.comp (e.symm : (∀ j, F j) →L[ℝ] PiLp p F)
  have hclm : ζ.comp (e : PiLp p F →L[ℝ] ∀ j, F j) = ξ := by ext y; simp [ζ, e]
  change ξ ∈ frechetSubdiff (Φ ∘ e) x ↔ _
  rw [← hclm, mem_frechetSubdiff_comp_continuousLinearEquiv e]
  exact mem_frechetSubdiff_sum_pi_iff hbot htop

/-- **Bidirectional limiting subdifferential factorization on `PiLp p F`**: for `1 ≤ p` and
continuous real coordinate functions `f i : F i → ℝ`, `ξ` belongs to the limiting subdifferential
of `y ↦ ((∑ i, f i (y.ofLp i) : ℝ) : EReal)` at `x` if and only if its pullback along the `i`-th
`PiLp` coordinate injection belongs to `limitingSubdiff (f i) (x.ofLp i)` for every `i`. -/
theorem mem_limitingSubdiff_sum_piLp_coe_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {F : ι → Type*} [∀ i, SeminormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    {f : ∀ i, F i → ℝ} (hf : ∀ i, Continuous (f i)) {x : PiLp p F}
    {ξ : StrongDual ℝ (PiLp p F)} :
    ξ ∈ limitingSubdiff (fun y : PiLp p F ↦ ((∑ i : ι, f i (y.ofLp i) : ℝ) : EReal)) x ↔
      ∀ i : ι,
        (ξ.comp ((PiLp.continuousLinearEquiv p ℝ F).symm : (∀ j, F j) →L[ℝ] PiLp p F)).comp
          (ContinuousLinearMap.single (R := ℝ) (φ := F) i) ∈
            limitingSubdiff (fun z ↦ (f i z : EReal)) (x.ofLp i) := by
  let e : PiLp p F ≃L[ℝ] ∀ j, F j := PiLp.continuousLinearEquiv p ℝ F
  let Φ : (∀ j, F j) → EReal := fun z ↦ ((∑ i : ι, f i (z i) : ℝ) : EReal)
  let ζ : (∀ j, F j) →L[ℝ] ℝ := ξ.comp (e.symm : (∀ j, F j) →L[ℝ] PiLp p F)
  have hclm : ζ.comp (e : PiLp p F →L[ℝ] ∀ j, F j) = ξ := by ext y; simp [ζ, e]
  change ξ ∈ limitingSubdiff (Φ ∘ e) x ↔ _
  rw [← hclm, mem_limitingSubdiff_comp_continuousLinearEquiv e]
  exact mem_limitingSubdiff_sum_pi_coe_iff hf

private lemma toDual_euclidean_comp_symm_comp_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : EuclideanSpace ℝ ι) (i : ι) :
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) g).comp
      ((EuclideanSpace.equiv ι ℝ).symm : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι)).comp
      (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) =
      g.ofLp i • ContinuousLinearMap.id ℝ ℝ := by
  apply ContinuousLinearMap.ext_ring
  change ⟪g, WithLp.toLp 2 (Pi.single i 1)⟫_ℝ = g.ofLp i * 1
  rw [PiLp.toLp_single, EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul, mul_one]

/-- **Euclidean Fenchel–Moreau subdifferential coordinate factorization**: on
`EuclideanSpace ℝ ι`, the Riesz dual functional of `g` belongs to
`TauCeti.subdifferential (topDualPairing ℝ (EuclideanSpace ℝ ι)).flip` of
`y ↦ ∑ i, f i (y.ofLp i)` at `x` if and only if
`g.ofLp i • id ∈ TauCeti.subdifferential (topDualPairing ℝ ℝ).flip (f i) (x.ofLp i)` for every
`i : ι`. -/
theorem mem_subdifferential_evalPairing_sum_euclidean_iff {ι : Type*} [Fintype ι]
    {f : ι → ℝ → ℝ} {x g : EuclideanSpace ℝ ι} :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) g ∈
        TauCeti.subdifferential (topDualPairing ℝ (EuclideanSpace ℝ ι)).flip
          (fun y : EuclideanSpace ℝ ι ↦ ((∑ i : ι, f i (y.ofLp i) : ℝ) : EReal)) x ↔
      ∀ i : ι, g.ofLp i • ContinuousLinearMap.id ℝ ℝ ∈
        TauCeti.subdifferential (topDualPairing ℝ ℝ).flip
          (fun t : ℝ ↦ (f i t : EReal)) (x.ofLp i) := by
  classical
  let e : EuclideanSpace ℝ ι ≃L[ℝ] ι → ℝ := EuclideanSpace.equiv ι ℝ
  let ζ : (ι → ℝ) →L[ℝ] ℝ :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) g).comp (e.symm : (ι → ℝ) →L[ℝ] _)
  have heq : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) g ∈
        TauCeti.subdifferential (topDualPairing ℝ (EuclideanSpace ℝ ι)).flip
          (fun y : EuclideanSpace ℝ ι ↦ ((∑ i : ι, f i (y.ofLp i) : ℝ) : EReal)) x ↔
      ζ ∈ TauCeti.subdifferential (topDualPairing ℝ (ι → ℝ)).flip
        (fun z : ι → ℝ ↦ ∑ i : ι, (f i (z i) : EReal)) (e x) := by
    rw [TauCeti.mem_subdifferential_iff, TauCeti.mem_subdifferential_iff]
    have hfx : (∑ i : ι, (f i (e x i) : EReal)) = (((∑ i : ι, f i (x.ofLp i) : ℝ) : EReal)) :=
      (ereal_coe_sum Finset.univ (fun i ↦ f i (x.ofLp i))).symm
    constructor
    · rintro ⟨_, _, h⟩
      refine ⟨hfx ▸ EReal.coe_ne_bot _, hfx ▸ EReal.coe_ne_top _, fun z ↦ ?_⟩
      simpa [ζ, e, hfx, ereal_coe_sum] using h (e.symm z)
    · rintro ⟨_, _, h⟩
      refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun y ↦ ?_⟩
      simpa [ζ, e, hfx, ereal_coe_sum] using h (e y)
  rw [heq, mem_subdifferential_evalPairing_sum_pi_iff (φ := fun i t ↦ (f i t : EReal))
    (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_top _)]
  refine forall_congr' fun i ↦ ?_
  rw [show ζ.comp (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) =
      g.ofLp i • ContinuousLinearMap.id ℝ ℝ from toDual_euclidean_comp_symm_comp_single g i]
  rfl

/-- **Euclidean Fréchet subdifferential coordinate factorization**: on `EuclideanSpace ℝ ι`, the
Riesz dual functional of `g` belongs to the Fréchet subdifferential of `y ↦ ∑ i, f i (y.ofLp i)` at
`x` if and only if `g.ofLp i • id ∈ frechetSubdiff (f i) (x.ofLp i)` for every `i : ι`. -/
theorem mem_frechetSubdiff_sum_euclidean_iff {ι : Type*} [Fintype ι]
    {f : ι → ℝ → ℝ} {x g : EuclideanSpace ℝ ι} :
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) g) ∈
      frechetSubdiff (fun y : EuclideanSpace ℝ ι ↦ ((∑ i : ι, f i (y.ofLp i) : ℝ) : EReal)) x ↔
      ∀ i : ι, g.ofLp i • ContinuousLinearMap.id ℝ ℝ ∈
        frechetSubdiff (fun t : ℝ ↦ (f i t : EReal)) (x.ofLp i) := by
  classical
  let e : EuclideanSpace ℝ ι ≃L[ℝ] ι → ℝ := EuclideanSpace.equiv ι ℝ
  let Φ : (ι → ℝ) → EReal := fun z ↦ ∑ i : ι, (f i (z i) : EReal)
  let ζ : (ι → ℝ) →L[ℝ] ℝ :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) g).comp (e.symm : (ι → ℝ) →L[ℝ] _)
  have hcomp_fun : (fun y : EuclideanSpace ℝ ι ↦ ((∑ i : ι, f i (y.ofLp i) : ℝ) : EReal)) =
      Φ ∘ e := by
    ext y
    exact ereal_coe_sum Finset.univ (fun i ↦ f i (y.ofLp i))
  have hcomp_clm : ζ.comp (e : EuclideanSpace ℝ ι →L[ℝ] ι → ℝ) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) g := by
    ext y; simp [ζ, e]
  rw [hcomp_fun, ← hcomp_clm, mem_frechetSubdiff_comp_continuousLinearEquiv e]
  rw [show ζ ∈ frechetSubdiff Φ (e x) ↔
      ∀ i : ι, ζ.comp (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) ∈
        frechetSubdiff (fun t : ℝ ↦ (f i t : EReal)) (e x i) from
      mem_frechetSubdiff_sum_pi_iff (φ := fun i t ↦ (f i t : EReal))
        (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_top _)]
  refine forall_congr' fun i ↦ ?_
  rw [show ζ.comp (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) =
      g.ofLp i • ContinuousLinearMap.id ℝ ℝ from toDual_euclidean_comp_symm_comp_single g i]
  rfl

/-- **Euclidean limiting subdifferential coordinate factorization**: for continuous coordinate
functions `f i : ℝ → ℝ`, the Riesz dual functional of `g` belongs to the limiting subdifferential
of `y ↦ ∑ i, f i (y.ofLp i)` at `x` if and only if
`g.ofLp i • id ∈ limitingSubdiff (f i) (x.ofLp i)` for every `i : ι`. -/
theorem mem_limitingSubdiff_sum_euclidean_iff {ι : Type*} [Fintype ι]
    {f : ι → ℝ → ℝ} (hf : ∀ i, Continuous (f i)) {x g : EuclideanSpace ℝ ι} :
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) g) ∈
      limitingSubdiff (fun y : EuclideanSpace ℝ ι ↦ ((∑ i : ι, f i (y.ofLp i) : ℝ) : EReal)) x ↔
      ∀ i : ι, g.ofLp i • ContinuousLinearMap.id ℝ ℝ ∈
        limitingSubdiff (fun t : ℝ ↦ (f i t : EReal)) (x.ofLp i) := by
  classical
  let e : EuclideanSpace ℝ ι ≃L[ℝ] ι → ℝ := EuclideanSpace.equiv ι ℝ
  let Φ : (ι → ℝ) → EReal := fun z ↦ ((∑ i : ι, f i (z i) : ℝ) : EReal)
  let ζ : (ι → ℝ) →L[ℝ] ℝ :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) g).comp (e.symm : (ι → ℝ) →L[ℝ] _)
  have hcomp_clm : ζ.comp (e : EuclideanSpace ℝ ι →L[ℝ] ι → ℝ) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) g := by
    ext y; simp [ζ, e]
  change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) g) ∈ limitingSubdiff (Φ ∘ e) x ↔ _
  rw [← hcomp_clm, mem_limitingSubdiff_comp_continuousLinearEquiv e,
    mem_limitingSubdiff_sum_pi_coe_iff hf]
  refine forall_congr' fun i ↦ ?_
  rw [show ζ.comp (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) =
      g.ofLp i • ContinuousLinearMap.id ℝ ℝ from toDual_euclidean_comp_symm_comp_single g i]
  rfl

/-- **Smooth-plus-separable Euclidean limiting stationarity (`ContDiffAt` form)**: if
`G : EuclideanSpace ℝ ι → ℝ` is `C¹` at `x` and every `f i : ℝ → ℝ` is continuous, then `0` belongs
to the limiting subdifferential of `y ↦ G y + ∑ i, f i (y.ofLp i)` at `x` if and only if
`(-(∇ G x).ofLp i) • id ∈ limitingSubdiff (f i) (x.ofLp i)` for every `i : ι`. -/
theorem zero_mem_limitingSubdiff_add_sum_euclidean_iff {ι : Type*} [Fintype ι]
    {G : EuclideanSpace ℝ ι → ℝ} {f : ι → ℝ → ℝ} {x : EuclideanSpace ℝ ι}
    (hG : ContDiffAt ℝ 1 G x) (hf : ∀ i, Continuous (f i)) :
    (0 : StrongDual ℝ (EuclideanSpace ℝ ι)) ∈
      limitingSubdiff
        (fun y : EuclideanSpace ℝ ι ↦ ((G y + ∑ i : ι, f i (y.ofLp i) : ℝ) : EReal)) x ↔
      ∀ i : ι, (-(∇ G x).ofLp i) • ContinuousLinearMap.id ℝ ℝ ∈
        limitingSubdiff (fun t : ℝ ↦ (f i t : EReal)) (x.ofLp i) := by
  have hadd : (fun y : EuclideanSpace ℝ ι ↦ ((G y + ∑ i : ι, f i (y.ofLp i) : ℝ) : EReal)) =
      fun y : EuclideanSpace ℝ ι ↦
        ((∑ i : ι, f i (y.ofLp i) : ℝ) : EReal) + (G y : EReal) := by
    ext y; rw [← EReal.coe_add, add_comm]
  rw [hadd, mem_limitingSubdiff_add_coe_iff_of_contDiffAt hG, zero_sub, ← toDual_gradient,
    ← map_neg, mem_limitingSubdiff_sum_euclidean_iff hf]
  rfl

/-- **Smooth-plus-separable Euclidean limiting stationarity (`HasFDerivAt` form)**: variant of
`zero_mem_limitingSubdiff_add_sum_euclidean_iff` under local differentiability of `G` near `x` and
continuity of `fderiv ℝ G` at `x`. -/
theorem zero_mem_limitingSubdiff_add_sum_euclidean_iff_of_hasFDerivAt {ι : Type*} [Fintype ι]
    {G : EuclideanSpace ℝ ι → ℝ} {G' : StrongDual ℝ (EuclideanSpace ℝ ι)} {f : ι → ℝ → ℝ}
    {x : EuclideanSpace ℝ ι}
    (hG : HasFDerivAt G G' x) (hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ G y)
    (hcont : ContinuousAt (fderiv ℝ G) x) (hf : ∀ i, Continuous (f i)) :
    (0 : StrongDual ℝ (EuclideanSpace ℝ ι)) ∈
      limitingSubdiff
        (fun y : EuclideanSpace ℝ ι ↦ ((G y + ∑ i : ι, f i (y.ofLp i) : ℝ) : EReal)) x ↔
      ∀ i : ι, (-(∇ G x).ofLp i) • ContinuousLinearMap.id ℝ ℝ ∈
        limitingSubdiff (fun t : ℝ ↦ (f i t : EReal)) (x.ofLp i) := by
  have hadd : (fun y : EuclideanSpace ℝ ι ↦ ((G y + ∑ i : ι, f i (y.ofLp i) : ℝ) : EReal)) =
      fun y : EuclideanSpace ℝ ι ↦
        ((∑ i : ι, f i (y.ofLp i) : ℝ) : EReal) + (G y : EReal) := by
    ext y; rw [← EReal.coe_add, add_comm]
  rw [hadd, mem_limitingSubdiff_add_coe_iff_of_hasFDerivAt hG hdiff hcont, zero_sub,
    ← hG.fderiv, ← toDual_gradient, ← map_neg, mem_limitingSubdiff_sum_euclidean_iff hf]
  rfl

end SeparablePi

end VariationalAnalysis
