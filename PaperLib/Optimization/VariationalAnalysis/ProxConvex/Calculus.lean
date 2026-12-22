/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import PaperLib.Optimization.VariationalAnalysis.ProxConvex.Basic
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Operator Calculus and Three-Point Descent for Prox-Convex Functions

This module develops the single-valued resolvent `PaperLib.VariationalAnalysis.proxOn`, firm
nonexpansiveness and nonexpansiveness on the anchor locus, convex subdifferential and rescaled
Moreau–Yosida resolvent/envelope identifications, three-point proximal descent inequalities,
and Lipschitz step-length bounds for prox-convex functionals:

1. **Single-valuedness and `proxOn`**:
   For `IsProxConvexAtOn α β h K S`, `proxSetOn h K β z` is a singleton `{proxOn h K β z}` for
   every `z ∈ S`, and `proxOn h K β` is firmly nonexpansive (`1`-Lipschitz) on `S` (and globally
   `IsFirmlyNonexpansive` when `S = Set.univ`).
2. **Subdifferential and rescaled resolvent identification**:
   For `z ∈ S` and `xbar ∈ proxSetOn h K β z`, `(α / (β : ℝ)) • (z - xbar)` belongs to
   `TauCeti.subdifferential (innerₗ H) (fun y ↦ h y + charIndicator K y) xbar`,
   `proxSetOn h K (β / ⟨α, hα.le⟩) z = proxSetOn h K β z = {xbar}`, and
   `TauCeti.moreauYosida (fun y ↦ h y + charIndicator K y) (β / ⟨α, hα.le⟩) z` equals
   `h xbar + ((α / (2 * β) * ‖z - xbar‖ ^ 2 : ℝ) : EReal)`.
3. **Three-point proximal descent and Lipschitz step bound**:
   `h xbar - h x ≤ ((α / (2 * β) * (‖z - x‖ ^ 2 - ‖xbar - x‖ ^ 2 - ‖z - xbar‖ ^ 2) : ℝ) : EReal)`
   and `‖xbar - z‖ ≤ 2 * (β : ℝ) * L` when `z ∈ K` and `h` is `L`-Lipschitz on `K`.

## Main definitions

- `PaperLib.VariationalAnalysis.proxOn`: canonical selector for `proxSetOn h K β z`.

## Main results

- `PaperLib.VariationalAnalysis.proxOn_mem_proxSetOn_of_nonempty`,
  `PaperLib.VariationalAnalysis.proxOn_eq_of_proxSetOn_eq_singleton`.
- `PaperLib.VariationalAnalysis.IsProxConvexAtOn.subsingleton_proxSetOn`,
  `PaperLib.VariationalAnalysis.IsProxConvexAtOn.proxSetOn_eq_singleton`,
  `PaperLib.VariationalAnalysis.IsProxConvexAtOn.eq_proxOn_iff_mem_proxSetOn`,
  `PaperLib.VariationalAnalysis.IsProxConvexAtOn.proxOn_mem_K`,
  `PaperLib.VariationalAnalysis.IsProxConvexAtOn.apply_proxOn_ne_top`.
- `PaperLib.VariationalAnalysis.IsProxConvexAtOn.norm_proxOn_sub_sq_le_inner`,
  `PaperLib.VariationalAnalysis.IsProxConvexAtOn.norm_proxOn_sub_le`,
  `PaperLib.VariationalAnalysis.IsProxConvexAtOn.lipschitzOnWith_one_proxOn`,
  `PaperLib.VariationalAnalysis.IsProxConvexAtOn.isFirmlyNonexpansive_proxOn`.
- `PaperLib.VariationalAnalysis.IsProxConvexAtOn.smul_sub_mem_subdifferential`,
  `PaperLib.VariationalAnalysis.IsProxConvexAtOn.sub_mem_subdifferential_rescaled`,
  `PaperLib.VariationalAnalysis.IsProxConvexAtOn.proxSetOn_div_eq`,
  `PaperLib.VariationalAnalysis.IsProxConvexAtOn.moreauYosida_div_eq`.
- `PaperLib.VariationalAnalysis.IsProxConvexAtOn.sub_le_half_norm_sq_sub`,
  `PaperLib.VariationalAnalysis.IsProxConvexAtOn.toReal_sub_le_half_norm_sq_sub`,
  `PaperLib.VariationalAnalysis.IsProxConvexAtOn.toReal_sub_le_half_norm_sq`,
  `PaperLib.VariationalAnalysis.IsProxConvexAtOn.add_le_add_half_norm_sq`,
  `PaperLib.VariationalAnalysis.norm_sub_le_of_mem_proxSetOn_lipschitzOn`.

## References

- Felipe Lara, *On Strongly Quasiconvex Functions: Existence Results and Proximal Point
  Algorithms*, J. Optim. Theory Appl. 192 (2022), 891–911, doi:10.1007/s10957-021-01996-8.
- Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in
  Hilbert Spaces*, 2nd ed., Springer, 2017, doi:10.1007/978-3-319-48311-5.
- R. Tyrrell Rockafellar and Roger J.-B. Wets, *Variational Analysis*, Grundlehren der
  mathematischen Wissenschaften, Springer, 1998, doi:10.1007/978-3-642-02431-3.
* José de Brito, Felipe Lara, Tran Van Thang, *Splitting Proximal Point Algorithms for the Sum
  of Prox-Convex Functions*, arXiv:2601.06970 (2026) (source licensed under CC0 1.0).
-/

public section

open Filter Function Metric Set Topology VariationalAnalysis
open scoped ENNReal NNReal InnerProductSpace

namespace PaperLib.VariationalAnalysis

section ProxOnDefs

/-- Canonical selector for the constrained Moreau–Yosida resolvent `proxSetOn h K β z`, returning
an element of `proxSetOn h K β z` when nonempty and `z` otherwise. -/
noncomputable def proxOn {H : Type*} [PseudoEMetricSpace H]
    (h : H → EReal) (K : Set H) (β : ℝ≥0) (z : H) : H := by
  classical exact if hne : (proxSetOn h K β z).Nonempty then hne.some else z

/-- Definitional unfolding of `PaperLib.VariationalAnalysis.proxOn`. -/
theorem proxOn_def {H : Type*} [PseudoEMetricSpace H]
    (h : H → EReal) (K : Set H) (β : ℝ≥0) (z : H) :
    proxOn h K β z =
      (by classical exact if hne : (proxSetOn h K β z).Nonempty then hne.some else z) := by
  rfl

/-- Whenever `proxSetOn h K β z` is nonempty, `proxOn h K β z ∈ proxSetOn h K β z`. -/
theorem proxOn_mem_proxSetOn_of_nonempty {H : Type*} [PseudoEMetricSpace H]
    {h : H → EReal} {K : Set H} {β : ℝ≥0} {z : H}
    (hne : (proxSetOn h K β z).Nonempty) :
    proxOn h K β z ∈ proxSetOn h K β z := by
  rw [proxOn_def]
  classical
  simp only [hne, ↓reduceDIte]
  exact hne.some_mem

/-- If `proxSetOn h K β z = {p}`, then `proxOn h K β z = p`. -/
theorem proxOn_eq_of_proxSetOn_eq_singleton {H : Type*} [PseudoEMetricSpace H]
    {h : H → EReal} {K : Set H} {β : ℝ≥0} {z p : H}
    (hsingle : proxSetOn h K β z = {p}) :
    proxOn h K β z = p := by
  have hmem := proxOn_mem_proxSetOn_of_nonempty (hsingle ▸ singleton_nonempty p)
  rwa [hsingle, mem_singleton_iff] at hmem

end ProxOnDefs

section ProxConvexCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Single-valuedness of the constrained proximal set**: if `h` satisfies `IsProxConvexAtOn`
with modulus `α > 0` at `β > 0` on `K` across `S`, `h ≠ ⊥`, and `K ∩ dom h` is nonempty, then
`proxSetOn h K β z` has at most one element for every `z ∈ S`. -/
theorem IsProxConvexAtOn.subsingleton_proxSetOn {α : ℝ} {β : ℝ≥0} {h : H → EReal} {K S : Set H}
    (hh : IsProxConvexAtOn α β h K S) (hbot : ∀ y, h y ≠ ⊥) (hdom : ∃ y₀ ∈ K, h y₀ ≠ ⊤)
    {z : H} (hz : z ∈ S) : (proxSetOn h K β z).Subsingleton := by
  intro x₁ hx₁ x₂ hx₂
  have hx₁K : x₁ ∈ K := mem_of_mem_proxSetOn hh.beta_pos hbot hdom hx₁
  have hx₂K : x₂ ∈ K := mem_of_mem_proxSetOn hh.beta_pos hbot hdom hx₂
  have hx₁_top : h x₁ ≠ ⊤ := apply_ne_top_of_mem_proxSetOn hh.beta_pos hdom hx₁
  have hx₂_top : h x₂ ≠ ⊤ := apply_ne_top_of_mem_proxSetOn hh.beta_pos hdom hx₂
  have h1 := hh.toReal_sub_le hbot hdom hz hx₁ hx₂K hx₂_top
  have h2 := hh.toReal_sub_le hbot hdom hz hx₂ hx₁K hx₁_top
  have hαβ : 0 < α / (β : ℝ) := div_pos hh.alpha_pos (NNReal.coe_pos.mpr hh.beta_pos)
  have hinner : ⟪x₁ - z, x₂ - x₁⟫_ℝ + ⟪x₂ - z, x₁ - x₂⟫_ℝ = -‖x₁ - x₂‖ ^ 2 := by
    conv_lhs =>
      rhs
      rw [show x₁ - x₂ = -(x₂ - x₁) by abel, inner_neg_right]
    rw [← sub_eq_add_neg, ← inner_sub_left, show (x₁ - z) - (x₂ - z) = x₁ - x₂ by abel,
      show x₂ - x₁ = -(x₁ - x₂) by abel, inner_neg_right, real_inner_self_eq_norm_sq]
  have hmul : 0 ≤ (α / (β : ℝ)) * (-‖x₁ - x₂‖ ^ 2) := by
    have hsum : 0 ≤ (α / (β : ℝ)) * ⟪x₁ - z, x₂ - x₁⟫_ℝ +
        (α / (β : ℝ)) * ⟪x₂ - z, x₁ - x₂⟫_ℝ := by linarith
    rw [← mul_add, hinner] at hsum
    exact hsum
  have hsq : ‖x₁ - x₂‖ ^ 2 ≤ 0 := by nlinarith
  have hzero : ‖x₁ - x₂‖ = 0 := by nlinarith [sq_nonneg ‖x₁ - x₂‖, norm_nonneg (x₁ - x₂)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- For `z ∈ S`, `proxOn h K β z` belongs to `proxSetOn h K β z`. -/
theorem IsProxConvexAtOn.proxOn_mem_proxSetOn {α : ℝ} {β : ℝ≥0} {h : H → EReal} {K S : Set H}
    (hh : IsProxConvexAtOn α β h K S) {z : H} (hz : z ∈ S) :
    proxOn h K β z ∈ proxSetOn h K β z :=
  proxOn_mem_proxSetOn_of_nonempty ((isProxConvexAtOn_iff.mp hh).2.2 hz).1

/-- For `z ∈ S`, `proxSetOn h K β z = {proxOn h K β z}`. -/
theorem IsProxConvexAtOn.proxSetOn_eq_singleton {α : ℝ} {β : ℝ≥0} {h : H → EReal} {K S : Set H}
    (hh : IsProxConvexAtOn α β h K S) (hbot : ∀ y, h y ≠ ⊥) (hdom : ∃ y₀ ∈ K, h y₀ ≠ ⊤)
    {z : H} (hz : z ∈ S) : proxSetOn h K β z = {proxOn h K β z} := by
  have hmem := hh.proxOn_mem_proxSetOn hz
  ext y
  rw [mem_singleton_iff]
  exact ⟨fun hy ↦ hh.subsingleton_proxSetOn hbot hdom hz hy hmem, fun hy ↦ hy ▸ hmem⟩

/-- For `z ∈ S`, `p = proxOn h K β z ↔ p ∈ proxSetOn h K β z`. -/
theorem IsProxConvexAtOn.eq_proxOn_iff_mem_proxSetOn {α : ℝ} {β : ℝ≥0} {h : H → EReal}
    {K S : Set H} (hh : IsProxConvexAtOn α β h K S) (hbot : ∀ y, h y ≠ ⊥)
    (hdom : ∃ y₀ ∈ K, h y₀ ≠ ⊤) {z p : H} (hz : z ∈ S) :
    p = proxOn h K β z ↔ p ∈ proxSetOn h K β z := by
  rw [hh.proxSetOn_eq_singleton hbot hdom hz, mem_singleton_iff]

/-- For `z ∈ S`, `proxOn h K β z ∈ K`. -/
theorem IsProxConvexAtOn.proxOn_mem_K {α : ℝ} {β : ℝ≥0} {h : H → EReal} {K S : Set H}
    (hh : IsProxConvexAtOn α β h K S) (hbot : ∀ y, h y ≠ ⊥) (hdom : ∃ y₀ ∈ K, h y₀ ≠ ⊤)
    {z : H} (hz : z ∈ S) : proxOn h K β z ∈ K :=
  mem_of_mem_proxSetOn hh.beta_pos hbot hdom (hh.proxOn_mem_proxSetOn hz)

/-- For `z ∈ S`, `h (proxOn h K β z) ≠ ⊤`. -/
theorem IsProxConvexAtOn.apply_proxOn_ne_top {α : ℝ} {β : ℝ≥0} {h : H → EReal} {K S : Set H}
    (hh : IsProxConvexAtOn α β h K S) (hdom : ∃ y₀ ∈ K, h y₀ ≠ ⊤) {z : H} (hz : z ∈ S) :
    h (proxOn h K β z) ≠ ⊤ :=
  apply_ne_top_of_mem_proxSetOn hh.beta_pos hdom (hh.proxOn_mem_proxSetOn hz)

/-- **Firm nonexpansiveness on the anchor set `S`**: for all `z₁, z₂ ∈ S`,
`‖proxOn h K β z₁ - proxOn h K β z₂‖ ^ 2 ≤ ⟪proxOn h K β z₁ - proxOn h K β z₂, z₁ - z₂⟫_ℝ`. -/
theorem IsProxConvexAtOn.norm_proxOn_sub_sq_le_inner {α : ℝ} {β : ℝ≥0} {h : H → EReal}
    {K S : Set H} (hh : IsProxConvexAtOn α β h K S) (hbot : ∀ y, h y ≠ ⊥)
    (hdom : ∃ y₀ ∈ K, h y₀ ≠ ⊤) {z₁ z₂ : H} (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S) :
    ‖proxOn h K β z₁ - proxOn h K β z₂‖ ^ 2 ≤
      ⟪proxOn h K β z₁ - proxOn h K β z₂, z₁ - z₂⟫_ℝ := by
  set p₁ : H := proxOn h K β z₁
  set p₂ : H := proxOn h K β z₂
  have hp₁_mem : p₁ ∈ proxSetOn h K β z₁ := hh.proxOn_mem_proxSetOn hz₁
  have hp₂_mem : p₂ ∈ proxSetOn h K β z₂ := hh.proxOn_mem_proxSetOn hz₂
  have hp₁K : p₁ ∈ K := mem_of_mem_proxSetOn hh.beta_pos hbot hdom hp₁_mem
  have hp₂K : p₂ ∈ K := mem_of_mem_proxSetOn hh.beta_pos hbot hdom hp₂_mem
  have hp₁_top : h p₁ ≠ ⊤ := apply_ne_top_of_mem_proxSetOn hh.beta_pos hdom hp₁_mem
  have hp₂_top : h p₂ ≠ ⊤ := apply_ne_top_of_mem_proxSetOn hh.beta_pos hdom hp₂_mem
  have h1 := hh.toReal_sub_le hbot hdom hz₁ hp₁_mem hp₂K hp₂_top
  have h2 := hh.toReal_sub_le hbot hdom hz₂ hp₂_mem hp₁K hp₁_top
  have hαβ : 0 < α / (β : ℝ) := div_pos hh.alpha_pos (NNReal.coe_pos.mpr hh.beta_pos)
  have hinner : ⟪p₁ - z₁, p₂ - p₁⟫_ℝ + ⟪p₂ - z₂, p₁ - p₂⟫_ℝ =
      ⟪p₁ - p₂, z₁ - z₂⟫_ℝ - ‖p₁ - p₂‖ ^ 2 := by
    conv_lhs =>
      lhs
      rw [show p₂ - p₁ = -(p₁ - p₂) by abel, inner_neg_right]
    rw [add_comm, ← sub_eq_add_neg, ← inner_sub_left,
      show (p₂ - z₂) - (p₁ - z₁) = -(p₁ - p₂) + (z₁ - z₂) by abel,
      inner_add_left, inner_neg_left, real_inner_self_eq_norm_sq,
      real_inner_comm (z₁ - z₂) (p₁ - p₂)]
    ring
  have hsum : 0 ≤ (α / (β : ℝ)) * (⟪p₁ - p₂, z₁ - z₂⟫_ℝ - ‖p₁ - p₂‖ ^ 2) := by
    rw [← hinner, mul_add]
    linarith
  have hnonneg : 0 ≤ ⟪p₁ - p₂, z₁ - z₂⟫_ℝ - ‖p₁ - p₂‖ ^ 2 := nonneg_of_mul_nonneg_right hsum hαβ
  linarith

/-- Nonexpansiveness on the anchor set `S`: `‖proxOn h K β z₁ - proxOn h K β z₂‖ ≤ ‖z₁ - z₂‖`. -/
theorem IsProxConvexAtOn.norm_proxOn_sub_le {α : ℝ} {β : ℝ≥0} {h : H → EReal} {K S : Set H}
    (hh : IsProxConvexAtOn α β h K S) (hbot : ∀ y, h y ≠ ⊥) (hdom : ∃ y₀ ∈ K, h y₀ ≠ ⊤)
    {z₁ z₂ : H} (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S) :
    ‖proxOn h K β z₁ - proxOn h K β z₂‖ ≤ ‖z₁ - z₂‖ := by
  have hsq := hh.norm_proxOn_sub_sq_le_inner hbot hdom hz₁ hz₂
  have hcs := hsq.trans (real_inner_le_norm (proxOn h K β z₁ - proxOn h K β z₂) (z₁ - z₂))
  by_cases h0 : ‖proxOn h K β z₁ - proxOn h K β z₂‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hpos : 0 < ‖proxOn h K β z₁ - proxOn h K β z₂‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    rw [sq] at hcs
    exact le_of_mul_le_mul_left hcs hpos

/-- `proxOn h K β` is `1`-Lipschitz on the anchor set `S`. -/
theorem IsProxConvexAtOn.lipschitzOnWith_one_proxOn {α : ℝ} {β : ℝ≥0} {h : H → EReal}
    {K S : Set H} (hh : IsProxConvexAtOn α β h K S) (hbot : ∀ y, h y ≠ ⊥)
    (hdom : ∃ y₀ ∈ K, h y₀ ≠ ⊤) : LipschitzOnWith 1 (proxOn h K β) S := by
  intro z₁ hz₁ z₂ hz₂
  simpa only [edist_dist, ENNReal.coe_one, one_mul, dist_eq_norm,
    ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] using hh.norm_proxOn_sub_le hbot hdom hz₁ hz₂

/-- When `S = Set.univ`, `proxOn h K β` is globally firmly nonexpansive (`IsFirmlyNonexpansive`). -/
theorem IsProxConvexAtOn.isFirmlyNonexpansive_proxOn {α : ℝ} {β : ℝ≥0} {h : H → EReal}
    {K : Set H} (hh : IsProxConvexAtOn α β h K Set.univ) (hbot : ∀ y, h y ≠ ⊥)
    (hdom : ∃ y₀ ∈ K, h y₀ ≠ ⊤) : IsFirmlyNonexpansive (proxOn h K β) := by
  rw [isFirmlyNonexpansive_iff_isCocoercive_one, isCocoercive_iff]
  intro x y
  rw [one_mul]
  exact hh.norm_proxOn_sub_sq_le_inner hbot hdom (mem_univ x) (mem_univ y)

/-- **Convex subdifferential inclusion for prox-convex resolvents**: for `z ∈ S` and
`xbar ∈ proxSetOn h K β z`, `(α / (β : ℝ)) • (z - xbar)` lies in
`TauCeti.subdifferential (innerₗ H) (fun y ↦ h y + charIndicator K y) xbar`. -/
theorem IsProxConvexAtOn.smul_sub_mem_subdifferential {α : ℝ} {β : ℝ≥0} {h : H → EReal}
    {K S : Set H} (hh : IsProxConvexAtOn α β h K S) (hbot : ∀ y, h y ≠ ⊥)
    (hdom : ∃ y₀ ∈ K, h y₀ ≠ ⊤) {z xbar : H} (hz : z ∈ S) (hxbar : xbar ∈ proxSetOn h K β z) :
    (α / (β : ℝ)) • (z - xbar) ∈
      TauCeti.subdifferential (innerₗ H) (fun y ↦ h y + charIndicator K y) xbar := by
  have hxbarK : xbar ∈ K := mem_of_mem_proxSetOn hh.beta_pos hbot hdom hxbar
  have hxbar_top : h xbar ≠ ⊤ := apply_ne_top_of_mem_proxSetOn hh.beta_pos hdom hxbar
  have hxbar_bot : h xbar ≠ ⊥ := hbot xbar
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨EReal.add_ne_bot_iff.mpr ⟨hxbar_bot, charIndicator_ne_bot K xbar⟩,
    EReal.add_ne_top hxbar_top (by simp [hxbarK]), fun y ↦ ?_⟩
  rw [charIndicator_of_mem hxbarK, add_zero, innerₗ_apply_apply, real_inner_smul_right]
  by_cases hyK : y ∈ K
  · rw [charIndicator_of_mem hyK, add_zero]
    rcases eq_or_ne (h y) ⊤ with hyt | hyt
    · rw [hyt]; exact le_top
    · have hreal := hh.toReal_sub_le hbot hdom hz hxbar hyK hyt
      have hcomm : ⟪xbar - z, y - xbar⟫_ℝ = -⟪y - xbar, z - xbar⟫_ℝ := by
        rw [show xbar - z = -(z - xbar) by abel, inner_neg_left, real_inner_comm]
      rw [hcomm] at hreal
      rw [← EReal.coe_toReal hxbar_top hxbar_bot, ← EReal.coe_toReal hyt (hbot y),
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
  · rw [charIndicator_of_notMem hyK, EReal.add_top_of_ne_bot (hbot y)]
    exact le_top

/-- Scaled form of the convex subdifferential inclusion: for `z ∈ S` and
`xbar ∈ proxSetOn h K β z`, `z - xbar` lies in the subdifferential of `((β : ℝ) / α) * (h + δ_K)`
at `xbar`. -/
theorem IsProxConvexAtOn.sub_mem_subdifferential_rescaled {α : ℝ} {β : ℝ≥0} {h : H → EReal}
    {K S : Set H} (hh : IsProxConvexAtOn α β h K S) (hbot : ∀ y, h y ≠ ⊥)
    (hdom : ∃ y₀ ∈ K, h y₀ ≠ ⊤) {z xbar : H} (hz : z ∈ S) (hxbar : xbar ∈ proxSetOn h K β z) :
    z - xbar ∈ TauCeti.subdifferential (innerₗ H)
      (fun y ↦ (((β : ℝ) / α : ℝ) : EReal) * (h y + charIndicator K y)) xbar := by
  have hxbarK : xbar ∈ K := mem_of_mem_proxSetOn hh.beta_pos hbot hdom hxbar
  have hxbar_top : h xbar ≠ ⊤ := apply_ne_top_of_mem_proxSetOn hh.beta_pos hdom hxbar
  have hc : 0 < (β : ℝ) / α := div_pos (NNReal.coe_pos.mpr hh.beta_pos) hh.alpha_pos
  rw [TauCeti.mem_subdifferential_iff, charIndicator_of_mem hxbarK, add_zero,
    ← EReal.coe_toReal hxbar_top (hbot xbar), ← EReal.coe_mul]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun y ↦ ?_⟩
  rw [innerₗ_apply_apply]
  by_cases hyK : y ∈ K
  · rw [charIndicator_of_mem hyK, add_zero]
    rcases eq_or_ne (h y) ⊤ with hyt | hyt
    · rw [hyt, EReal.coe_mul_top_of_pos hc]; exact le_top
    · have hreal := hh.toReal_sub_le hbot hdom hz hxbar hyK hyt
      have hcomm : ⟪xbar - z, y - xbar⟫_ℝ = -⟪y - xbar, z - xbar⟫_ℝ := by
        rw [show xbar - z = -(z - xbar) by abel, inner_neg_left, real_inner_comm]
      rw [hcomm] at hreal
      have hmul := mul_le_mul_of_nonneg_left hreal hc.le
      have hcancel : (β : ℝ) / α * ((α / (β : ℝ)) * -⟪y - xbar, z - xbar⟫_ℝ) =
          -⟪y - xbar, z - xbar⟫_ℝ := by
        field_simp [hh.alpha_pos.ne', (NNReal.coe_pos.mpr hh.beta_pos).ne']
      rw [hcancel] at hmul
      rw [← EReal.coe_toReal hyt (hbot y), ← EReal.coe_mul, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      linarith
  · rw [charIndicator_of_notMem hyK, EReal.add_top_of_ne_bot (hbot y), EReal.coe_mul_top_of_pos hc]
    exact le_top

/-- **Rescaled resolvent identification**: for `z ∈ S`,
`proxSetOn h K (β / ⟨α, hα.le⟩) z = proxSetOn h K β z` (which equals `{proxOn h K β z}`). -/
theorem IsProxConvexAtOn.proxSetOn_div_eq {α : ℝ} {β : ℝ≥0} {h : H → EReal} {K S : Set H}
    (hh : IsProxConvexAtOn α β h K S) (hbot : ∀ y, h y ≠ ⊥) (hdom : ∃ y₀ ∈ K, h y₀ ≠ ⊤)
    {z : H} (hz : z ∈ S) :
    proxSetOn h K (β / ⟨α, hh.alpha_pos.le⟩) z = proxSetOn h K β z := by
  set αnn : ℝ≥0 := ⟨α, hh.alpha_pos.le⟩
  have hαnn : 0 < αnn := NNReal.coe_pos.mp hh.alpha_pos
  have hτ : 0 < β / αnn := div_pos hh.beta_pos hαnn
  set p : H := proxOn h K β z
  have hp_mem : p ∈ proxSetOn h K β z := hh.proxOn_mem_proxSetOn hz
  have hpK : p ∈ K := mem_of_mem_proxSetOn hh.beta_pos hbot hdom hp_mem
  have hp_top : h p ≠ ⊤ := apply_ne_top_of_mem_proxSetOn hh.beta_pos hdom hp_mem
  have hp_bot : h p ≠ ⊥ := hbot p
  have hp_sub := hh.smul_sub_mem_subdifferential hbot hdom hz hp_mem
  have hτ_real : ((β / αnn : ℝ≥0) : ℝ) = (β : ℝ) / α := by rw [NNReal.coe_div]; rfl
  have hτ_inv : (((β / αnn : ℝ≥0) : ℝ))⁻¹ = α / (β : ℝ) := by rw [hτ_real, inv_div]
  have hτ_pos_real : (0 : ℝ) < (β / αnn : ℝ≥0) := NNReal.coe_pos.mpr hτ
  have hmin_p : ∀ y : H,
      (h p + charIndicator K p) + ((dist z p ^ 2 / (2 * (β / αnn : ℝ≥0)) : ℝ) : EReal) ≤
        (h y + charIndicator K y) + ((dist z y ^ 2 / (2 * (β / αnn : ℝ≥0)) : ℝ) : EReal) := by
    intro y
    by_cases hyK : y ∈ K
    · rw [charIndicator_of_mem hpK, charIndicator_of_mem hyK, add_zero, add_zero]
      rcases eq_or_ne (h y) ⊤ with hyt | hyt
      · rw [hyt, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
      · have hineq := hh.toReal_sub_le hbot hdom hz hp_mem hyK hyt
        have hpol : ‖z - y‖ ^ 2 - ‖z - p‖ ^ 2 = 2 * ⟪p - z, y - p⟫_ℝ + ‖p - y‖ ^ 2 := by
          rw [show z - y = (z - p) + (p - y) by abel, norm_add_sq_real (z - p) (p - y),
            show z - p = -(p - z) by abel, show p - y = -(y - p) by abel,
            norm_neg, inner_neg_left, inner_neg_right, neg_neg]
          ring
        have hquad : (h p).toReal + ‖z - p‖ ^ 2 / (2 * ((β / αnn : ℝ≥0) : ℝ)) +
            ‖p - y‖ ^ 2 / (2 * ((β / αnn : ℝ≥0) : ℝ)) ≤
            (h y).toReal + ‖z - y‖ ^ 2 / (2 * ((β / αnn : ℝ≥0) : ℝ)) := by
          have hdiv : (‖z - y‖ ^ 2 - ‖z - p‖ ^ 2) / (2 * ((β / αnn : ℝ≥0) : ℝ)) =
              (α / (β : ℝ)) * ⟪p - z, y - p⟫_ℝ +
                ‖p - y‖ ^ 2 / (2 * ((β / αnn : ℝ≥0) : ℝ)) := by
            rw [hpol, hτ_real]
            field_simp [hh.alpha_pos.ne', (NNReal.coe_pos.mpr hh.beta_pos).ne']
          rw [sub_div] at hdiv
          linarith
        have hsq_nonneg : 0 ≤ ‖p - y‖ ^ 2 / (2 * ((β / αnn : ℝ≥0) : ℝ)) := by positivity
        rw [dist_eq_norm, dist_eq_norm, ← EReal.coe_toReal hp_top hp_bot,
          ← EReal.coe_toReal hyt (hbot y), ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith
    · rw [charIndicator_of_notMem hyK, EReal.add_top_of_ne_bot (hbot y),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  have hsingle : ∀ y ∈ proxSetOn h K (β / αnn) z, y = p := by
    intro y hy
    have hmin_y := isMinOn_iff.mp ((mem_proxSetOn_iff_isMinOn hτ).mp hy) p (mem_univ p)
    have hyK : y ∈ K := mem_of_mem_proxSetOn hτ hbot hdom hy
    have hy_top : h y ≠ ⊤ := apply_ne_top_of_mem_proxSetOn hτ hdom hy
    have hineq := hh.toReal_sub_le hbot hdom hz hp_mem hyK hy_top
    rw [charIndicator_of_mem hpK, charIndicator_of_mem hyK, add_zero, add_zero, dist_eq_norm,
      dist_eq_norm] at hmin_y
    rw [← EReal.coe_toReal hp_top hp_bot, ← EReal.coe_toReal hy_top (hbot y),
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin_y
    have hpol : ‖z - y‖ ^ 2 - ‖z - p‖ ^ 2 = 2 * ⟪p - z, y - p⟫_ℝ + ‖p - y‖ ^ 2 := by
      rw [show z - y = (z - p) + (p - y) by abel, norm_add_sq_real (z - p) (p - y),
        show z - p = -(p - z) by abel, show p - y = -(y - p) by abel,
        norm_neg, inner_neg_left, inner_neg_right, neg_neg]
      ring
    have hdiv : (‖z - y‖ ^ 2 - ‖z - p‖ ^ 2) / (2 * ((β / αnn : ℝ≥0) : ℝ)) =
        (α / (β : ℝ)) * ⟪p - z, y - p⟫_ℝ + ‖p - y‖ ^ 2 / (2 * ((β / αnn : ℝ≥0) : ℝ)) := by
      rw [hpol, hτ_real]
      field_simp [hh.alpha_pos.ne', (NNReal.coe_pos.mpr hh.beta_pos).ne']
    rw [sub_div] at hdiv
    have hle0 : ‖p - y‖ ^ 2 / (2 * ((β / αnn : ℝ≥0) : ℝ)) ≤ 0 := by linarith
    have hsq0 : ‖p - y‖ ^ 2 ≤ 0 := by
      have hden_pos : 0 < 2 * ((β / αnn : ℝ≥0) : ℝ) := by positivity
      simpa only [zero_mul] using (div_le_iff₀ hden_pos).mp hle0
    have hnorm0 : ‖p - y‖ = 0 := by nlinarith [sq_nonneg ‖p - y‖, norm_nonneg (p - y)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm
  rw [hh.proxSetOn_eq_singleton hbot hdom hz]
  ext y
  rw [mem_singleton_iff]
  refine ⟨fun hy ↦ hsingle y hy, fun hy ↦ ?_⟩
  subst hy
  exact (mem_proxSetOn_iff_isMinOn hτ).mpr (isMinOn_univ_iff.mpr hmin_p)

/-- **Moreau envelope evaluation at the rescaled parameter `β / α`**: for `z ∈ S`,
`TauCeti.moreauYosida (fun y ↦ h y + charIndicator K y) (β / ⟨α, hα.le⟩) z =
  h (proxOn h K β z) + ((α / (2 * β) * ‖z - proxOn h K β z‖ ^ 2 : ℝ) : EReal)`. -/
theorem IsProxConvexAtOn.moreauYosida_div_eq {α : ℝ} {β : ℝ≥0} {h : H → EReal} {K S : Set H}
    (hh : IsProxConvexAtOn α β h K S) (hbot : ∀ y, h y ≠ ⊥) (hdom : ∃ y₀ ∈ K, h y₀ ≠ ⊤)
    {z : H} (hz : z ∈ S) :
    TauCeti.moreauYosida (fun y ↦ h y + charIndicator K y) (β / ⟨α, hh.alpha_pos.le⟩) z =
      h (proxOn h K β z) + ((α / (2 * (β : ℝ)) * ‖z - proxOn h K β z‖ ^ 2 : ℝ) : EReal) := by
  set αnn : ℝ≥0 := ⟨α, hh.alpha_pos.le⟩
  have hαnn : 0 < αnn := NNReal.coe_pos.mp hh.alpha_pos
  have hτ : 0 < β / αnn := div_pos hh.beta_pos hαnn
  have hp_mem : proxOn h K β z ∈ proxSetOn h K (β / αnn) z := by
    rw [hh.proxSetOn_div_eq hbot hdom hz]
    exact hh.proxOn_mem_proxSetOn hz
  have hpK : proxOn h K β z ∈ K := mem_of_mem_proxSetOn hτ hbot hdom hp_mem
  rw [mem_proxSetOn_iff, TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida] at hp_mem
  have heq := hp_mem.2.symm
  rw [charIndicator_of_mem hpK, add_zero, TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ,
    dist_eq_norm] at heq
  have hscale : ‖z - proxOn h K β z‖ ^ 2 / (2 * ((β / αnn : ℝ≥0) : ℝ)) =
      α / (2 * (β : ℝ)) * ‖z - proxOn h K β z‖ ^ 2 := by
    have hτ_real : ((β / αnn : ℝ≥0) : ℝ) = (β : ℝ) / α := by rw [NNReal.coe_div]; rfl
    rw [hτ_real]
    field_simp [hh.alpha_pos.ne', (NNReal.coe_pos.mpr hh.beta_pos).ne']
  rwa [hscale] at heq

/-- **Three-point proximal descent inequality (sharp `EReal` form)**: for `z ∈ S`,
`xbar ∈ proxSetOn h K β z`, `x ∈ K`, and `h x ≠ ⊤`,
`h xbar - h x ≤ ((α / (2 * β) * (‖z - x‖ ^ 2 - ‖xbar - x‖ ^ 2 - ‖z - xbar‖ ^ 2) : ℝ) : EReal)`.
-/
theorem IsProxConvexAtOn.sub_le_half_norm_sq_sub {α : ℝ} {β : ℝ≥0} {h : H → EReal} {K S : Set H}
    (hh : IsProxConvexAtOn α β h K S) (hbot : ∀ y, h y ≠ ⊥) (hdom : ∃ y₀ ∈ K, h y₀ ≠ ⊤)
    {z xbar x : H} (hz : z ∈ S) (hxbar : xbar ∈ proxSetOn h K β z) (hx : x ∈ K)
    (hxt : h x ≠ ⊤) :
    h xbar - h x ≤
      ((α / (2 * (β : ℝ)) * (‖z - x‖ ^ 2 - ‖xbar - x‖ ^ 2 - ‖z - xbar‖ ^ 2) : ℝ) : EReal) := by
  have hxbar_top : h xbar ≠ ⊤ := apply_ne_top_of_mem_proxSetOn hh.beta_pos hdom hxbar
  have hreal := hh.toReal_sub_le hbot hdom hz hxbar hx hxt
  have hpol : ‖z - x‖ ^ 2 = ‖z - xbar‖ ^ 2 + 2 * ⟪z - xbar, xbar - x⟫_ℝ + ‖xbar - x‖ ^ 2 := by
    rw [show z - x = (z - xbar) + (xbar - x) by abel, norm_add_sq_real (z - xbar) (xbar - x)]
  have hcomm : ⟪xbar - z, x - xbar⟫_ℝ = ⟪z - xbar, xbar - x⟫_ℝ := by
    rw [show xbar - z = -(z - xbar) by abel, show x - xbar = -(xbar - x) by abel,
      inner_neg_left, inner_neg_right, neg_neg]
  rw [hcomm] at hreal
  rw [← EReal.coe_toReal hxbar_top (hbot xbar), ← EReal.coe_toReal hxt (hbot x),
    ← EReal.coe_sub, EReal.coe_le_coe_iff]
  have hβ_pos : (0 : ℝ) < β := NNReal.coe_pos.mpr hh.beta_pos
  have hcoef : (α / (β : ℝ)) * ⟪z - xbar, xbar - x⟫_ℝ =
      α / (2 * (β : ℝ)) * (‖z - x‖ ^ 2 - ‖xbar - x‖ ^ 2 - ‖z - xbar‖ ^ 2) := by
    rw [hpol]
    field_simp [hβ_pos.ne']
    ring
  linarith

/-- **Three-point proximal descent inequality (sharp real form)**: for `z ∈ S`,
`xbar ∈ proxSetOn h K β z`, `x ∈ K`, and `h x ≠ ⊤`,
`(h xbar).toReal - (h x).toReal ≤ α / (2 * β) * (‖z - x‖ ^ 2 - ‖xbar - x‖ ^ 2 - ‖z - xbar‖ ^ 2)`.
-/
theorem IsProxConvexAtOn.toReal_sub_le_half_norm_sq_sub {α : ℝ} {β : ℝ≥0} {h : H → EReal}
    {K S : Set H} (hh : IsProxConvexAtOn α β h K S) (hbot : ∀ y, h y ≠ ⊥)
    (hdom : ∃ y₀ ∈ K, h y₀ ≠ ⊤) {z xbar x : H} (hz : z ∈ S)
    (hxbar : xbar ∈ proxSetOn h K β z) (hx : x ∈ K) (hxt : h x ≠ ⊤) :
    (h xbar).toReal - (h x).toReal ≤
      α / (2 * (β : ℝ)) * (‖z - x‖ ^ 2 - ‖xbar - x‖ ^ 2 - ‖z - xbar‖ ^ 2) := by
  have hxbar_top : h xbar ≠ ⊤ := apply_ne_top_of_mem_proxSetOn hh.beta_pos hdom hxbar
  have hsub := hh.sub_le_half_norm_sq_sub hbot hdom hz hxbar hx hxt
  rwa [← EReal.coe_toReal hxbar_top (hbot xbar), ← EReal.coe_toReal hxt (hbot x),
    ← EReal.coe_sub, EReal.coe_le_coe_iff] at hsub

/-- **Three-point proximal descent inequality (real form)**:
`(h xbar).toReal - (h x).toReal ≤ α / (2 * β) * (‖z - x‖ ^ 2 - ‖xbar - x‖ ^ 2)`. -/
theorem IsProxConvexAtOn.toReal_sub_le_half_norm_sq {α : ℝ} {β : ℝ≥0} {h : H → EReal}
    {K S : Set H} (hh : IsProxConvexAtOn α β h K S) (hbot : ∀ y, h y ≠ ⊥)
    (hdom : ∃ y₀ ∈ K, h y₀ ≠ ⊤) {z xbar x : H} (hz : z ∈ S)
    (hxbar : xbar ∈ proxSetOn h K β z) (hx : x ∈ K) (hxt : h x ≠ ⊤) :
    (h xbar).toReal - (h x).toReal ≤
      α / (2 * (β : ℝ)) * (‖z - x‖ ^ 2 - ‖xbar - x‖ ^ 2) := by
  have hsharp := hh.toReal_sub_le_half_norm_sq_sub hbot hdom hz hxbar hx hxt
  have hnonneg : 0 ≤ α / (2 * (β : ℝ)) * ‖z - xbar‖ ^ 2 := by
    have hα : 0 < α := hh.alpha_pos
    have hβ : (0 : ℝ) < β := NNReal.coe_pos.mpr hh.beta_pos
    positivity
  linarith

/-- **Three-point proximal descent inequality (additive `EReal` form without `h x ≠ ⊤`)**:
`h xbar ≤ h x + ((α / (2 * β) * (‖z - x‖ ^ 2 - ‖xbar - x‖ ^ 2) : ℝ) : EReal)`. -/
theorem IsProxConvexAtOn.add_le_add_half_norm_sq {α : ℝ} {β : ℝ≥0} {h : H → EReal}
    {K S : Set H} (hh : IsProxConvexAtOn α β h K S) (hbot : ∀ y, h y ≠ ⊥)
    (hdom : ∃ y₀ ∈ K, h y₀ ≠ ⊤) {z xbar x : H} (hz : z ∈ S)
    (hxbar : xbar ∈ proxSetOn h K β z) (hx : x ∈ K) :
    h xbar ≤ h x + ((α / (2 * (β : ℝ)) * (‖z - x‖ ^ 2 - ‖xbar - x‖ ^ 2) : ℝ) : EReal) := by
  rcases eq_or_ne (h x) ⊤ with hxt | hxt
  · rw [hxt, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
  · have hreal := hh.toReal_sub_le_half_norm_sq hbot hdom hz hxbar hx hxt
    have hxbar_top : h xbar ≠ ⊤ := apply_ne_top_of_mem_proxSetOn hh.beta_pos hdom hxbar
    rw [← EReal.coe_toReal hxbar_top (hbot xbar), ← EReal.coe_toReal hxt (hbot x),
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith

end ProxConvexCalculus

/-- **Lipschitz step-length bound**: if `z ∈ K`, `xbar ∈ proxSetOn h K β z`,
`h z ≠ ⊤`, `0 ≤ L`, and `(h z).toReal - (h xbar).toReal ≤ L * ‖xbar - z‖`, then
`‖xbar - z‖ ≤ 2 * (β : ℝ) * L`. -/
theorem norm_sub_le_of_mem_proxSetOn_lipschitzOn {H : Type*} [NormedAddCommGroup H]
    {h : H → EReal} {K : Set H} {β : ℝ≥0} {z xbar : H} {L : ℝ}
    (hβ : 0 < β) (hbot : ∀ y, h y ≠ ⊥) (hzK : z ∈ K) (hzt : h z ≠ ⊤)
    (hxbar : xbar ∈ proxSetOn h K β z) (hL : 0 ≤ L)
    (hlip : (h z).toReal - (h xbar).toReal ≤ L * ‖xbar - z‖) :
    ‖xbar - z‖ ≤ 2 * (β : ℝ) * L := by
  have hxbar_top : h xbar ≠ ⊤ := apply_ne_top_of_mem_proxSetOn hβ ⟨z, hzK, hzt⟩ hxbar
  have hmin := apply_add_le_apply_add_of_mem_proxSetOn hβ hbot ⟨z, hzK, hzt⟩ hxbar hzK
  rw [dist_self, zero_pow two_ne_zero, zero_div, EReal.coe_zero, add_zero, dist_eq_norm,
    norm_sub_rev z xbar, ← EReal.coe_toReal hxbar_top (hbot xbar),
    ← EReal.coe_toReal hzt (hbot z), ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin
  have hβ_pos : (0 : ℝ) < β := NNReal.coe_pos.mpr hβ
  have hsq_le : ‖xbar - z‖ ^ 2 ≤ 2 * (β : ℝ) * L * ‖xbar - z‖ := by
    have h1 : ‖xbar - z‖ ^ 2 / (2 * (β : ℝ)) ≤ L * ‖xbar - z‖ := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * (β : ℝ) by positivity)
    have hcancel : (2 * (β : ℝ)) * (‖xbar - z‖ ^ 2 / (2 * (β : ℝ))) = ‖xbar - z‖ ^ 2 := by
      field_simp [hβ_pos.ne']
    nlinarith
  by_cases h0 : ‖xbar - z‖ = 0
  · rw [h0]; positivity
  · have hpos : 0 < ‖xbar - z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    rw [sq] at hsq_le
    exact le_of_mul_le_mul_right hsq_le hpos

end PaperLib.VariationalAnalysis
