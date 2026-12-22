/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.VariationalAnalysis.LegendreCoercivity
public import TauCeti.Analysis.Convex.Conjugate

import TauCeti.Analysis.Convex.EffectiveDomain.Basic

/-!
# Origin-Minimized Fenchel Conjugates, Radial Monotonicity, and Coercive Attainment

Foundational properties of Legendre–Fenchel conjugates and extended-real convex potentials
minimized at the origin, radial monotonicity and strict monotonicity on nonnegative rays, even
conjugate symmetry, non-degenerate effective domains of conjugates on `ℝ`, right-hand continuity
along line segments in `Γ₀(E)`, and global minimum attainment for proper, lower semicontinuous,
coercive functionals on finite-dimensional normed spaces, all proved under standard Lean axioms.

## Main results

* `PaperLib.VariationalAnalysis.fenchelConjugate_zero_of_isMinZero`,
  `PaperLib.VariationalAnalysis.fenchelConjugate_nonneg_of_isMinZero`: value at the origin and
  global nonnegativity of the Fenchel conjugate of a nonnegative potential vanishing at `0`.
* `PaperLib.VariationalAnalysis.fenchelConjugate_neg_of_even`: evenness of the Fenchel conjugate
  of an even potential.
* `PaperLib.VariationalAnalysis.monotoneOn_nonneg_of_convex_isMinZero`,
  `PaperLib.VariationalAnalysis.strictMonoOn_of_pos_of_convex_isMinZero`: monotonicity and
  positivity-driven strict monotonicity on `[0, ∞) ∩ dom ψ` for convex potentials minimized at `0`.
* `PaperLib.VariationalAnalysis.exists_pos_mem_effectiveDomain_fenchelConjugate`,
  `PaperLib.VariationalAnalysis.exists_pos_Icc_subset_effectiveDomain_fenchelConjugate`: existence
  of a positive point and compact interval `[0, u]` in the effective domain of `φ⋆` for
  non-identically-zero `φ ∈ Γ₀(ℝ)` minimized at `0`.
* `PaperLib.VariationalAnalysis.tendsto_line_segment_of_inGamma0`: continuity from the right along
  a line segment inside `dom F` for `F ∈ Γ₀(E)`.
* `PaperLib.VariationalAnalysis.exists_isMinOn_of_isCoercive_lsc`: existence of a global minimizer
  on a finite-dimensional real normed space for any proper, lower semicontinuous, coercive
  functional.

## References

* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  `doi:10.1515/9781400873173`.
* C. Zălinescu, *Convex Analysis in General Vector Spaces*, World Scientific, 2002,
  `doi:10.1142/5021`.
* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, `doi:10.1007/978-3-319-48311-5`.
* Clément Elvira, Théo Guyard, Cédric Herzet, *A Generic Branch-and-Bound Algorithm for
  $\ell_0$-Penalized Problems with Supplementary Material*, arXiv:2506.03974 (2025) (source
  licensed under CC BY 4.0).

## Tags

Fenchel conjugate, Legendre–Fenchel duality, radial monotonicity, effective domain,
coercive attainment, variational analysis
-/

public section

open Filter Metric Set Topology
open VariationalAnalysis (InGamma0 IsCoercive IsProperPotential isCoercive_iff_forall_exists)

namespace PaperLib.VariationalAnalysis

/-! ### Conjugate Normalization and Even Symmetry -/

section ConjugateNormalization

/-- If `φ : E → EReal` satisfies `φ 0 = 0` and `0 ≤ φ x` for all `x`, then its Legendre–Fenchel
conjugate vanishes at `0`. -/
theorem fenchelConjugate_zero_of_isMinZero {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {φ : E → EReal}
    (h0 : φ 0 = 0) (hnonneg : ∀ x, 0 ≤ φ x) :
    TauCeti.fenchelConjugate B φ 0 = 0 := by
  refine le_antisymm (TauCeti.fenchelConjugate_le B fun x ↦ ?_)
    (by simpa [h0] using TauCeti.sub_le_fenchelConjugate B φ 0 0)
  rw [map_zero, EReal.coe_zero]
  simpa using EReal.sub_le_sub (le_refl (0 : EReal)) (hnonneg x)

/-- If `φ : E → EReal` satisfies `φ 0 = 0`, then its Legendre–Fenchel conjugate is nonnegative
everywhere. -/
theorem fenchelConjugate_nonneg_of_isMinZero {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {φ : E → EReal}
    (h0 : φ 0 = 0) :
    ∀ y, 0 ≤ TauCeti.fenchelConjugate B φ y := fun y ↦ by
  simpa [h0] using TauCeti.sub_le_fenchelConjugate B φ 0 y

/-- The Legendre–Fenchel conjugate of an even functional `φ (-x) = φ x` is even. -/
theorem fenchelConjugate_neg_of_even {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {φ : E → EReal}
    (heven : ∀ x, φ (-x) = φ x) (y : F) :
    TauCeti.fenchelConjugate B φ (-y) = TauCeti.fenchelConjugate B φ y := by
  rw [TauCeti.fenchelConjugate_apply, TauCeti.fenchelConjugate_apply, ← (Equiv.neg E).iSup_comp]
  refine iSup_congr fun x ↦ ?_
  simp only [Equiv.neg_apply, map_neg, LinearMap.neg_apply, neg_neg, heven x]

end ConjugateNormalization

/-! ### Radial Monotonicity on Nonnegative Rays -/

section RadialMonotonicity

private lemma apply_le_div_mul_of_convex_isMinZero {ψ : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | ψ p.1 ≤ p.2}) (h0 : ψ 0 = 0)
    {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (h12 : u₁ < u₂) (hu₂_top : ψ u₂ ≠ ⊤) :
    ψ u₁ ≤ (((u₁ / u₂) * (ψ u₂).toReal : ℝ) : EReal) := by
  have hu₂_pos : 0 < u₂ := lt_of_le_of_lt hu₁ h12
  have ha : 0 ≤ 1 - u₁ / u₂ := sub_nonneg.2 ((div_le_one hu₂_pos).2 h12.le)
  have hb : 0 ≤ u₁ / u₂ := div_nonneg hu₁ hu₂_pos.le
  have hab : (1 - u₁ / u₂) + u₁ / u₂ = 1 := sub_add_cancel 1 (u₁ / u₂)
  have h0_top : ψ 0 ≠ ⊤ := by rw [h0]; exact EReal.coe_ne_top 0
  have hle := TauCeti.le_coe_of_convex_epigraph hconv h0_top hu₂_top ha hb hab
  have hpt : (1 - u₁ / u₂) • (0 : ℝ) + (u₁ / u₂) • u₂ = u₁ := by
    simp only [smul_eq_mul, mul_zero, zero_add]
    exact div_mul_cancel₀ u₁ hu₂_pos.ne'
  rw [hpt, h0, EReal.toReal_zero, mul_zero, zero_add] at hle
  exact hle

/-- A convex extended-real function `ψ : ℝ → EReal` with `ψ 0 = 0` and `0 ≤ ψ u` for all `u` is
monotone on `[0, ∞) ∩ dom ψ`. -/
theorem monotoneOn_nonneg_of_convex_isMinZero {ψ : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | ψ p.1 ≤ p.2}) (hbot : ∀ u, ψ u ≠ ⊥)
    (h0 : ψ 0 = 0) (hnonneg : ∀ u, 0 ≤ ψ u) :
    MonotoneOn ψ ({u : ℝ | 0 ≤ u} ∩ {u | ψ u ≠ ⊤}) := by
  rintro u₁ ⟨hu₁_nonneg, _⟩ u₂ ⟨_, hu₂_top⟩ h12
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  have hle := apply_le_div_mul_of_convex_isMinZero hconv h0 hu₁_nonneg hlt hu₂_top
  have hu₂_pos : 0 < u₂ := lt_of_le_of_lt hu₁_nonneg hlt
  have hdiv_le : u₁ / u₂ ≤ 1 := (div_le_one hu₂_pos).2 hlt.le
  have hr_nonneg : 0 ≤ (ψ u₂).toReal := EReal.toReal_nonneg (hnonneg u₂)
  refine hle.trans ?_
  rw [← EReal.coe_toReal hu₂_top (hbot u₂), EReal.coe_le_coe_iff]
  exact mul_le_of_le_one_left hr_nonneg hdiv_le

/-- If `ψ : ℝ → EReal` is convex with `ψ 0 = 0` and `0 ≤ ψ u` for all `u`, then `ψ u₁ < ψ u₂`
whenever `0 ≤ u₁ < u₂` are in `dom ψ` and `0 < ψ u₁`. -/
theorem strictMonoOn_of_pos_of_convex_isMinZero {ψ : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | ψ p.1 ≤ p.2}) (hbot : ∀ u, ψ u ≠ ⊥)
    (h0 : ψ 0 = 0) (hnonneg : ∀ u, 0 ≤ ψ u) :
    ∀ {u₁ u₂ : ℝ}, 0 ≤ u₁ → ψ u₁ ≠ ⊤ → 0 < ψ u₁ → u₁ < u₂ → ψ u₂ ≠ ⊤ → ψ u₁ < ψ u₂ := by
  intro u₁ u₂ hu₁_nonneg hu₁_top hu₁_pos hlt hu₂_top
  have hu₂_pos : 0 < u₂ := lt_of_le_of_lt hu₁_nonneg hlt
  have hmono := monotoneOn_nonneg_of_convex_isMinZero hconv hbot h0 hnonneg
    ⟨hu₁_nonneg, hu₁_top⟩ ⟨hu₂_pos.le, hu₂_top⟩ hlt.le
  have hu₂_val_pos : 0 < ψ u₂ := hu₁_pos.trans_le hmono
  have hr_pos : 0 < (ψ u₂).toReal := by
    rwa [← EReal.coe_toReal hu₂_top (hbot u₂), ← EReal.coe_zero, EReal.coe_lt_coe_iff]
      at hu₂_val_pos
  have hle := apply_le_div_mul_of_convex_isMinZero hconv h0 hu₁_nonneg hlt hu₂_top
  have hdiv_lt : u₁ / u₂ < 1 := (div_lt_one hu₂_pos).2 hlt
  refine hle.trans_lt ?_
  rw [← EReal.coe_toReal hu₂_top (hbot u₂), EReal.coe_lt_coe_iff]
  exact mul_lt_of_lt_one_left hr_pos hdiv_lt

end RadialMonotonicity

/-! ### Effective Domain of One-Dimensional Conjugates -/

section OneDimConjugateDomain

/-- If `φ ∈ Γ₀(ℝ)` satisfies `φ 0 = 0`, `0 ≤ φ x` for all `x`, and `φ x ≠ 0` for some `x ≥ 0`,
then the effective domain of `φ⋆` contains a positive real number. -/
theorem exists_pos_mem_effectiveDomain_fenchelConjugate {φ : ℝ → EReal}
    (hφ : InGamma0 φ) (h0 : φ 0 = 0) (hnonneg : ∀ x, 0 ≤ φ x)
    (hne : ∃ x : ℝ, 0 ≤ x ∧ φ x ≠ 0) :
    ∃ u : ℝ, 0 < u ∧ TauCeti.fenchelConjugate (innerₗ ℝ) φ u ≠ ⊤ := by
  by_contra hno
  push Not at hno
  obtain ⟨x, hx_nonneg, hx_ne⟩ := hne
  have hle : φ x ≤ 0 := by
    rw [← hφ.biconjugate_eq]
    refine TauCeti.fenchelConjugate_le (innerₗ ℝ) fun u ↦ ?_
    rcases lt_or_ge 0 u with hu_pos | hu_nonpos
    · rw [hno u hu_pos, EReal.sub_top]
      exact bot_le
    · have hconj_nonneg := fenchelConjugate_nonneg_of_isMinZero (innerₗ ℝ) h0 u
      have hinn_nonpos : ((innerₗ ℝ u x : ℝ) : EReal) ≤ 0 := by
        rw [innerₗ_apply_apply, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
          ← EReal.coe_zero, EReal.coe_le_coe_iff]
        exact mul_nonpos_of_nonneg_of_nonpos hx_nonneg hu_nonpos
      simpa using EReal.sub_le_sub hinn_nonpos hconj_nonneg
  exact hx_ne (le_antisymm hle (hnonneg x))

/-- Under the hypotheses of `exists_pos_mem_effectiveDomain_fenchelConjugate`, there exists `u > 0`
such that `[0, u]` is contained in the effective domain of `φ⋆`. -/
theorem exists_pos_Icc_subset_effectiveDomain_fenchelConjugate {φ : ℝ → EReal}
    (hφ : InGamma0 φ) (h0 : φ 0 = 0) (hnonneg : ∀ x, 0 ≤ φ x)
    (hne : ∃ x : ℝ, 0 ≤ x ∧ φ x ≠ 0) :
    ∃ u : ℝ, 0 < u ∧ Set.Icc 0 u ⊆ {v : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) φ v ≠ ⊤} := by
  obtain ⟨u, hu_pos, hu_top⟩ :=
    exists_pos_mem_effectiveDomain_fenchelConjugate hφ h0 hnonneg hne
  have hconv :=
    TauCeti.convex_setOf_ne_top (TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) φ)
  have h0_mem : (0 : ℝ) ∈ {v : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) φ v ≠ ⊤} := by
    simp [fenchelConjugate_zero_of_isMinZero (innerₗ ℝ) h0 hnonneg]
  exact ⟨u, hu_pos, hconv.ordConnected.out h0_mem hu_top⟩

end OneDimConjugateDomain

/-! ### Line-Segment Continuity and Coercive Attainment -/

section ContinuityAndAttainment

/-- For `F ∈ Γ₀(E)` and `x, y ∈ dom F`, the restriction `α ↦ F ((1 - α) • x + α • y)` is
right-continuous at `α = 0`. -/
theorem tendsto_line_segment_of_inGamma0 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → EReal} (hF : InGamma0 F) {x y : E} (hx : F x ≠ ⊤) (hy : F y ≠ ⊤) :
    Filter.Tendsto (fun α : ℝ ↦ F ((1 - α) • x + α • y))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (F x)) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hcont : Continuous (fun α : ℝ ↦ (1 - α) • x + α • y) := by fun_prop
    have h0 : Filter.Tendsto (fun α : ℝ ↦ (1 - α) • x + α • y) (nhds (0 : ℝ)) (nhds x) := by
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
    exact (h0.mono_left nhdsWithin_le_nhds).eventually (hF.lowerSemicontinuous x a ha)
  · set rx : ℝ := (F x).toReal
    set ry : ℝ := (F y).toReal
    have hfx : F x = (rx : EReal) := (EReal.coe_toReal hx (hF.ne_bot x)).symm
    obtain ⟨rb, hrx_lt, hrb_le⟩ : ∃ rb : ℝ, rx < rb ∧ (rb : EReal) ≤ b := by
      induction b with
      | bot =>
        rw [hfx] at hb
        exact absurd hb (not_lt_of_gt (EReal.bot_lt_coe rx))
      | top => exact ⟨rx + 1, lt_add_one rx, le_top⟩
      | coe r =>
        rw [hfx] at hb
        exact ⟨r, EReal.coe_lt_coe_iff.1 hb, le_rfl⟩
    let δ : ℝ := if ry ≤ rx then 1 else min 1 ((rb - rx) / (ry - rx))
    have hδ_pos : 0 < δ := by
      by_cases h : ry ≤ rx
      · simp [δ, h]
      · simp only [δ, h, ↓reduceIte, lt_min_iff, zero_lt_one, true_and]
        exact div_pos (sub_pos.2 hrx_lt) (sub_pos.2 (not_le.1 h))
    have hδ_le : δ ≤ 1 := by
      by_cases h : ry ≤ rx <;> simp [δ, h]
    refine Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ_pos) fun α hα ↦ ?_
    have hα_pos : 0 < α := hα.1
    have hα_lt_one : α < 1 := lt_of_lt_of_le hα.2 hδ_le
    have hseg := TauCeti.le_coe_of_convex_epigraph hF.convex_epigraph hx hy
      (sub_nonneg.2 hα_lt_one.le) hα_pos.le (sub_add_cancel 1 α)
    have hreal : (1 - α) * rx + α * ry < rb := by
      by_cases h : ry ≤ rx
      · nlinarith
      · have hlt : α < (rb - rx) / (ry - rx) :=
          lt_of_lt_of_le hα.2 (by simp only [δ, h, ↓reduceIte]; exact min_le_right _ _)
        have hmul : α * (ry - rx) < rb - rx := (lt_div_iff₀ (sub_pos.2 (not_le.1 h))).1 hlt
        linarith
    exact hseg.trans_lt ((EReal.coe_lt_coe_iff.2 hreal).trans_le hrb_le)

/-- On a finite-dimensional real normed space, every proper, lower semicontinuous, coercive
functional attains its global minimum. -/
theorem exists_isMinOn_of_isCoercive_lsc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → EReal} (hprop : IsProperPotential F)
    (hlsc : LowerSemicontinuous F) (hcoer : IsCoercive F) :
    ∃ xmin : E, IsMinOn F Set.univ xmin := by
  obtain ⟨x₀, hx₀_top⟩ := hprop.exists_ne_top
  set m : ℝ := (F x₀).toReal
  have hfx₀ : F x₀ = (m : EReal) := (EReal.coe_toReal hx₀_top (hprop.ne_bot x₀)).symm
  obtain ⟨R, hR⟩ := isCoercive_iff_forall_exists.1 hcoer (m + 1)
  set R' : ℝ := max R ‖x₀‖
  have hx₀_mem : x₀ ∈ Metric.closedBall (0 : E) R' :=
    mem_closedBall_zero_iff.2 (le_max_right R ‖x₀‖)
  obtain ⟨xmin, _, hmin⟩ :=
    (hlsc.lowerSemicontinuousOn (Metric.closedBall (0 : E) R')).exists_isMinOn
      ⟨x₀, hx₀_mem⟩ (isCompact_closedBall (0 : E) R')
  refine ⟨xmin, fun x _ ↦ ?_⟩
  by_cases hx : x ∈ Metric.closedBall (0 : E) R'
  · exact hmin hx
  · have hnorm_gt : R' < ‖x‖ := not_le.1 (by simpa [mem_closedBall_zero_iff] using hx)
    have hle_x₀ : F xmin ≤ F x₀ := hmin hx₀_mem
    exact hle_x₀.trans (hfx₀ ▸ (EReal.coe_le_coe_iff.2 (by linarith)).trans
      (hR x ((le_max_left R ‖x₀‖).trans hnorm_gt.le)))

end ContinuityAndAttainment

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity on `halfNormSq : ℝ → EReal`: origin normalization, evenness, radial monotonicity,
positivity-driven strict monotonicity, positive conjugate effective domain, right-hand line-segment
continuity, and coercive attainment all hold on the quadratic potential `x ↦ x² / 2`. -/
example :
    TauCeti.fenchelConjugate (innerₗ ℝ) (VariationalAnalysis.halfNormSq : ℝ → EReal) 0 = 0 ∧
      (∀ y : ℝ, TauCeti.fenchelConjugate (innerₗ ℝ) (VariationalAnalysis.halfNormSq : ℝ → EReal)
        (-y) = TauCeti.fenchelConjugate (innerₗ ℝ) VariationalAnalysis.halfNormSq y) ∧
      MonotoneOn (VariationalAnalysis.halfNormSq : ℝ → EReal)
        ({u : ℝ | 0 ≤ u} ∩ {u | (VariationalAnalysis.halfNormSq : ℝ → EReal) u ≠ ⊤}) ∧
      ((VariationalAnalysis.halfNormSq : ℝ → EReal) 1 <
        (VariationalAnalysis.halfNormSq : ℝ → EReal) 2) ∧
      (∃ u : ℝ, 0 < u ∧ Set.Icc 0 u ⊆
        {v : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ)
          (VariationalAnalysis.halfNormSq : ℝ → EReal) v ≠ ⊤}) ∧
      Filter.Tendsto
        (fun α : ℝ ↦ (VariationalAnalysis.halfNormSq : ℝ → EReal) ((1 - α) • 0 + α • 1))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds ((VariationalAnalysis.halfNormSq : ℝ → EReal) 0)) ∧
      (∃ xmin : ℝ, IsMinOn (VariationalAnalysis.halfNormSq : ℝ → EReal) Set.univ xmin) := by
  have hγ : InGamma0 (VariationalAnalysis.halfNormSq : ℝ → EReal) :=
    VariationalAnalysis.inGamma0_halfNormSq
  have h0 : (VariationalAnalysis.halfNormSq : ℝ → EReal) 0 = 0 :=
    VariationalAnalysis.halfNormSq_zero
  have hnonneg : ∀ x : ℝ, 0 ≤ (VariationalAnalysis.halfNormSq : ℝ → EReal) x :=
    VariationalAnalysis.halfNormSq_nonneg
  have heven : ∀ x : ℝ, (VariationalAnalysis.halfNormSq : ℝ → EReal) (-x) =
      VariationalAnalysis.halfNormSq x := fun x ↦ by
    simp only [VariationalAnalysis.halfNormSq_apply, norm_neg]
  have hne : ∃ x : ℝ, 0 ≤ x ∧ (VariationalAnalysis.halfNormSq : ℝ → EReal) x ≠ 0 := by
    refine ⟨1, zero_le_one, ?_⟩
    rw [VariationalAnalysis.halfNormSq_apply, ← EReal.coe_zero, ne_eq, EReal.coe_eq_coe_iff]
    norm_num
  have htop : ∀ x : ℝ, (VariationalAnalysis.halfNormSq : ℝ → EReal) x ≠ ⊤ := fun x ↦ by
    rw [VariationalAnalysis.halfNormSq_apply]
    exact EReal.coe_ne_top _
  have h1_pos : (0 : EReal) < (VariationalAnalysis.halfNormSq : ℝ → EReal) 1 := by
    rw [VariationalAnalysis.halfNormSq_apply, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
    norm_num
  exact ⟨fenchelConjugate_zero_of_isMinZero (innerₗ ℝ) h0 hnonneg,
    fenchelConjugate_neg_of_even (innerₗ ℝ) heven,
    monotoneOn_nonneg_of_convex_isMinZero hγ.convex_epigraph hγ.ne_bot h0 hnonneg,
    strictMonoOn_of_pos_of_convex_isMinZero hγ.convex_epigraph hγ.ne_bot h0 hnonneg
      zero_le_one (htop 1) h1_pos one_lt_two (htop 2),
    exists_pos_Icc_subset_effectiveDomain_fenchelConjugate hγ h0 hnonneg hne,
    tendsto_line_segment_of_inGamma0 hγ (htop 0) (htop 1),
    exists_isMinOn_of_isCoercive_lsc hγ.isProperPotential hγ.lowerSemicontinuous
      VariationalAnalysis.isCoercive_halfNormSq⟩

/-- Sharpness: the identically zero potential `φ = 0` satisfies `φ ∈ Γ₀(ℝ)`, `φ 0 = 0`, and
`0 ≤ φ`, yet violates `∃ x ≥ 0, φ x ≠ 0` and has `φ⋆ u = ⊤` for every `u > 0`. -/
example : ¬ ∃ u : ℝ, 0 < u ∧
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun _ : ℝ ↦ (0 : EReal)) u ≠ ⊤ := by
  rintro ⟨u, hu_pos, hu_ne⟩
  rw [VariationalAnalysis.fenchelConjugate_const_zero] at hu_ne
  exact hu_ne (VariationalAnalysis.charIndicator_of_notMem (by simp [hu_pos.ne']))

/-- Sharpness: the linear functional `x ↦ (x : EReal)` on `ℝ` is proper and continuous (hence
lower semicontinuous) but not coercive, and attains no global minimum on `ℝ`. -/
example : ¬ ∃ xmin : ℝ, IsMinOn (fun x : ℝ ↦ (x : EReal)) Set.univ xmin := by
  rintro ⟨xmin, hmin⟩
  have hle : (xmin : EReal) ≤ ((xmin - 1 : ℝ) : EReal) := hmin (Set.mem_univ (xmin - 1))
  rw [EReal.coe_le_coe_iff] at hle
  linarith

end Witnesses

end PaperLib.VariationalAnalysis
