/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BoundedVariation.BanachAlgebra.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import Mathlib.Topology.Order.IntermediateValue

/-!
# Abstract Birkhoff Cone Contraction, BV–$L^\infty$–$L^1$ Bounds, and Spectral Gap

General theory for spectral-gap and perturbation bounds on bounded-variation spaces under standard
Lean axioms.

## Main definitions

* `PaperLib.Dynamics.IsConvexCone`, `PaperLib.Dynamics.coneAlpha`, `PaperLib.Dynamics.coneBeta`,
  `PaperLib.Dynamics.coneHilbertDist`, `PaperLib.Dynamics.AreConeComparable`: pointed convex
  cones, projective comparison functionals, and Hilbert's projective metric.
* `PaperLib.Dynamics.spectralRemainder`: rank-one spectral projection remainder `L - ν ⊗ h`.
* `PaperLib.Dynamics.bvIntegralCLM`, `PaperLib.Dynamics.bvCone`: integration functional and
  invariant BV cone on `BoundedVariationFun s ℝ`.

## Main results

* `PaperLib.Dynamics.hilbertProjDist_map_le`, `PaperLib.Dynamics.cone_bracket_bounds`,
  `PaperLib.Dynamics.coneBeta_sub_coneAlpha_le`: Birkhoff's projective contraction theorem and
  cone-metric oscillation bounds.
* `PaperLib.Analysis.BoundedVariation.measurable_boundedVariationFun`,
  `PaperLib.Analysis.BoundedVariation.integrable_boundedVariationFun`,
  `PaperLib.Analysis.BoundedVariation.supNorm_le_variation_add_integral_abs`,
  `PaperLib.Analysis.BoundedVariation.norm_le_two_mul_variation_add_integral_abs`,
  `PaperLib.Analysis.BoundedVariation.eVariationOn_subtype_eq`,
  `PaperLib.Analysis.BoundedVariation.eVariationOn_eq_variation`: BV–$L^\infty$–$L^1$ bounds and
  subtype variation invariance on arbitrary `s : Set ℝ`.
* `PaperLib.Dynamics.spectralRemainder_pow`, `PaperLib.Dynamics.summable_of_geometric_bound`,
  `PaperLib.Dynamics.norm_sub_le_of_summable_spectralRemainder`: quantitative resolvent bounds.
* `PaperLib.Dynamics.isConvexCone_bvCone`,
  `PaperLib.Dynamics.existsUnique_bv_eigenfunction_and_spectral_gap`: Liverani's BV cone spectral
  gap theorem on `Set.Ico (0 : ℝ) 1`.

## References

* Garrett Birkhoff, *Extensions of Jentzsch's Theorem*, Trans. Amer. Math. Soc. **85** (1957),
  219–227, `doi:10.1090/S0002-9947-1957-0087058-6`.
* Carlangelo Liverani, *Decay of Correlations*, Ann. of Math. **142** (1995), 239–301,
  `doi:10.2307/2118636`.
* Carlangelo Liverani, *Decay of correlations for piecewise expanding maps*, J. Stat. Phys. **78**
  (1995), 1111–1129, `doi:10.1007/BF02183704`.
* Abraham Boyarsky and Paweł Góra, *Laws of Chaos: Invariant Measures and Dynamical Systems in
  One Dimension*, Birkhäuser Boston, 1997, `doi:10.1007/978-1-4612-2024-4`.
* Marcelo Viana and Krerley Oliveira, *Foundations of Ergodic Theory*, Cambridge University
  Press, 2015, `doi:10.1017/CBO9781316422601`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### Part 1: Abstract Birkhoff Projective Cone Contraction -/

namespace PaperLib.Dynamics

section AbstractCone

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A pointed convex cone in a real vector space: closed under nonnegative scaling, addition,
and containing no nontrivial opposite pair. -/
@[expose] def IsConvexCone (C : Set E) : Prop :=
  (∀ c : ℝ, 0 ≤ c → ∀ u ∈ C, c • u ∈ C) ∧
    (∀ u ∈ C, ∀ v ∈ C, u + v ∈ C) ∧ (∀ u ∈ C, -u ∈ C → u = 0)

/-- Characterization of `PaperLib.Dynamics.IsConvexCone`. -/
theorem isConvexCone_iff (C : Set E) :
    IsConvexCone C ↔ (∀ c : ℝ, 0 ≤ c → ∀ u ∈ C, c • u ∈ C) ∧
      (∀ u ∈ C, ∀ v ∈ C, u + v ∈ C) ∧ (∀ u ∈ C, -u ∈ C → u = 0) := Iff.rfl

/-- Nonnegative scaling preserves membership in a convex cone. -/
theorem IsConvexCone.smul_mem {C : Set E} (hC : IsConvexCone C) {c : ℝ} (hc : 0 ≤ c)
    {u : E} (hu : u ∈ C) : c • u ∈ C := hC.1 c hc u hu

/-- Addition preserves membership in a convex cone. -/
theorem IsConvexCone.add_mem {C : Set E} (hC : IsConvexCone C) {u v : E}
    (hu : u ∈ C) (hv : v ∈ C) : u + v ∈ C := hC.2.1 u hu v hv

/-- Pointedness of a convex cone: if `u ∈ C` and `-u ∈ C`, then `u = 0`. -/
theorem IsConvexCone.eq_zero_of_neg_mem {C : Set E} (hC : IsConvexCone C) {u : E}
    (hu : u ∈ C) (hnu : -u ∈ C) : u = 0 := hC.2.2 u hu hnu

/-- Any nonempty convex cone contains `0`. -/
theorem IsConvexCone.zero_mem {C : Set E} (hC : IsConvexCone C) (hne : C.Nonempty) :
    (0 : E) ∈ C := by obtain ⟨u, hu⟩ := hne; simpa using hC.smul_mem le_rfl hu

/-- Lower cone comparison functional `sup {a ≥ 0 | v - a • u ∈ C}`. -/
@[expose] def coneAlpha (C : Set E) (u v : E) : ℝ :=
  sSup {a : ℝ | 0 ≤ a ∧ v - a • u ∈ C}

/-- Defining formula for `PaperLib.Dynamics.coneAlpha`. -/
theorem coneAlpha_def (C : Set E) (u v : E) :
    coneAlpha C u v = sSup {a : ℝ | 0 ≤ a ∧ v - a • u ∈ C} := rfl

/-- Upper cone comparison functional `inf {b ≥ 0 | b • u - v ∈ C}`. -/
@[expose] def coneBeta (C : Set E) (u v : E) : ℝ :=
  sInf {b : ℝ | 0 ≤ b ∧ b • u - v ∈ C}

/-- Defining formula for `PaperLib.Dynamics.coneBeta`. -/
theorem coneBeta_def (C : Set E) (u v : E) :
    coneBeta C u v = sInf {b : ℝ | 0 ≤ b ∧ b • u - v ∈ C} := rfl

/-- Hilbert's projective metric `log (coneBeta C u v / coneAlpha C u v)` on a cone `C`. -/
@[expose] def coneHilbertDist (C : Set E) (u v : E) : ℝ :=
  Real.log (coneBeta C u v / coneAlpha C u v)

/-- Defining formula for `PaperLib.Dynamics.coneHilbertDist`. -/
theorem coneHilbertDist_def (C : Set E) (u v : E) :
    coneHilbertDist C u v = Real.log (coneBeta C u v / coneAlpha C u v) := rfl

/-- Cone comparability: `a • u ≤_C v ≤_C b • u` for some `0 < a ≤ b`. -/
@[expose] def AreConeComparable (C : Set E) (u v : E) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ v - a • u ∈ C ∧ b • u - v ∈ C

/-- Characterization of `PaperLib.Dynamics.AreConeComparable`. -/
theorem areConeComparable_iff (C : Set E) (u v : E) :
    AreConeComparable C u v ↔
      ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ v - a • u ∈ C ∧ b • u - v ∈ C := Iff.rfl

private lemma cone_order_le {C : Set E} (hC : IsConvexCone C) {u v : E}
    (hu : u ∈ C) (hu0 : u ≠ 0) {a b : ℝ} (ha : v - a • u ∈ C) (hb : b • u - v ∈ C) :
    a ≤ b := by
  by_contra hlt; push Not at hlt
  have hba : (b - a) • u ∈ C := by
    rw [show (b - a) • u = (b • u - v) + (v - a • u) by rw [sub_smul]; abel]
    exact hC.add_mem hb ha
  have hpos : 0 < a - b := sub_pos.mpr hlt
  refine hu0 (hC.eq_zero_of_neg_mem hu ?_)
  rw [show -u = (a - b)⁻¹ • ((b - a) • u) by
    rw [smul_smul, show (a - b)⁻¹ * (b - a) = -1 by field_simp [hpos.ne']; ring, neg_one_smul]]
  exact hC.smul_mem (inv_nonneg.mpr hpos.le) hba

/-- If `v - a • u ∈ C`, `b • u - v ∈ C`, `0 < a ≤ b`, and `u ∈ C \ {0}`, then
`a ≤ coneAlpha C u v ≤ coneBeta C u v ≤ b`. -/
theorem coneAlpha_le_coneBeta {C : Set E} (hC : IsConvexCone C) {u v : E}
    (hu : u ∈ C) (hu0 : u ≠ 0) {a b : ℝ} (ha0 : 0 < a) (hab : a ≤ b)
    (ha : v - a • u ∈ C) (hb : b • u - v ∈ C) :
    a ≤ coneAlpha C u v ∧ coneAlpha C u v ≤ coneBeta C u v ∧ coneBeta C u v ≤ b :=
  ⟨le_csSup ⟨b, fun _ hx ↦ cone_order_le hC hu hu0 hx.2 hb⟩ ⟨ha0.le, ha⟩,
    csSup_le ⟨a, ha0.le, ha⟩ fun _ hx ↦
      le_csInf ⟨b, ha0.le.trans hab, hb⟩ fun _ hy ↦ cone_order_le hC hu hu0 hx.2 hy.2,
    csInf_le ⟨0, fun _ hy ↦ hy.1⟩ ⟨ha0.le.trans hab, hb⟩⟩

/-- Hilbert's projective distance is nonnegative on cone-comparable elements of `C \ {0}`. -/
theorem coneHilbertDist_nonneg {C : Set E} (hC : IsConvexCone C) {u v : E}
    (hu : u ∈ C) (hu0 : u ≠ 0) (hcomp : AreConeComparable C u v) :
    0 ≤ coneHilbertDist C u v := by
  obtain ⟨a, b, ha0, hab, ha, hb⟩ := hcomp
  obtain ⟨h1, h2, _⟩ := coneAlpha_le_coneBeta hC hu hu0 ha0 hab ha hb
  exact Real.log_nonneg ((one_le_div (ha0.trans_le h1)).mpr h2)

/-- Upper bound `coneHilbertDist C u v ≤ Real.log (b / a)` from explicit cone bounds
`v - a • u ∈ C` and `b • u - v ∈ C` with `0 < a ≤ b`. -/
theorem hilbertProjDist_le_log_div {C : Set E} (hC : IsConvexCone C) {u v : E}
    (hu : u ∈ C) (hu0 : u ≠ 0) {a b : ℝ} (ha0 : 0 < a) (hab : a ≤ b)
    (ha : v - a • u ∈ C) (hb : b • u - v ∈ C) :
    coneHilbertDist C u v ≤ Real.log (b / a) := by
  obtain ⟨h1, h2, h3⟩ := coneAlpha_le_coneBeta hC hu hu0 ha0 hab ha hb
  have hα : 0 < coneAlpha C u v := ha0.trans_le h1
  exact Real.log_le_log (div_pos (hα.trans_le h2) hα)
    (div_le_div₀ ((hα.trans_le h2).le.trans h3) h3 ha0 h1)

private lemma tanh_div_four_eq {Δ : ℝ} :
    Real.tanh (Δ / 4) = (Real.exp (Δ / 2) - 1) / (Real.exp (Δ / 2) + 1) := by
  have h : Real.exp (Δ / 2) = Real.exp (Δ / 4) * Real.exp (Δ / 4) := by
    rw [← Real.exp_add]; ring_nf
  have hpos : 0 < Real.exp (Δ / 4) := Real.exp_pos _
  rw [Real.tanh_eq, Real.exp_neg, h]; field_simp

/-- For `0 ≤ Δ`, `0 ≤ Real.tanh (Δ / 4) < 1`. -/
theorem tanh_div_four_mem_Ico {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    Real.tanh (Δ / 4) ∈ Set.Ico (0 : ℝ) 1 := by
  refine ⟨?_, Real.tanh_lt_one _⟩
  rw [tanh_div_four_eq]
  exact div_nonneg (by linarith [Real.one_le_exp (show 0 ≤ Δ / 2 by linarith)]) (by positivity)

private lemma exists_approx_cone_brackets {C : Set E} (hC : IsConvexCone C) {u v : E}
    (hu : u ∈ C) (hu0 : u ≠ 0) (hcomp : AreConeComparable C u v) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ v - a • u ∈ C ∧ b • u - v ∈ C ∧
      b / a < (coneBeta C u v / coneAlpha C u v) * Real.exp δ := by
  obtain ⟨a₀, b₀, ha₀, ha₀b₀, ha₀C, hb₀C⟩ := hcomp
  obtain ⟨ha₀α, hαβ, _⟩ := coneAlpha_le_coneBeta hC hu hu0 ha₀ ha₀b₀ ha₀C hb₀C
  have hα0 : 0 < coneAlpha C u v := ha₀.trans_le ha₀α
  have hβ0 : 0 < coneBeta C u v := hα0.trans_le hαβ
  have he1 : 1 < Real.exp (δ / 2) := Real.one_lt_exp_iff.mpr (by linarith)
  have hneA : {x : ℝ | 0 ≤ x ∧ v - x • u ∈ C}.Nonempty := ⟨a₀, ha₀.le, ha₀C⟩
  have hneB : {y : ℝ | 0 ≤ y ∧ y • u - v ∈ C}.Nonempty :=
    ⟨b₀, ha₀.le.trans ha₀b₀, hb₀C⟩
  have hαlt :
      coneAlpha C u v / Real.exp (δ / 2) < sSup {x : ℝ | 0 ≤ x ∧ v - x • u ∈ C} := by
    rw [← coneAlpha_def]
    exact (div_lt_iff₀ (Real.exp_pos _)).mpr (lt_mul_of_one_lt_right hα0 he1)
  obtain ⟨a, ha_mem, ha_gt⟩ := exists_lt_of_lt_csSup hneA hαlt
  have hβlt :
      sInf {y : ℝ | 0 ≤ y ∧ y • u - v ∈ C} < coneBeta C u v * Real.exp (δ / 2) := by
    rw [← coneBeta_def]; exact lt_mul_of_one_lt_right hβ0 he1
  obtain ⟨b, hb_mem, hb_lt⟩ := exists_lt_of_csInf_lt hneB hβlt
  have ha_pos : 0 < a := (div_pos hα0 (Real.exp_pos _)).trans ha_gt
  refine ⟨a, b, ha_pos, cone_order_le hC hu hu0 ha_mem.2 hb_mem.2, ha_mem.2, hb_mem.2, ?_⟩
  have he : Real.exp (δ / 2) * Real.exp (δ / 2) = Real.exp δ := by
    rw [← Real.exp_add, add_halves]
  exact (div_lt_div_of_pos_right hb_lt ha_pos).trans
    ((div_lt_div_of_pos_left (by positivity) (div_pos hα0 (Real.exp_pos _)) ha_gt).trans_eq
      (by rw [div_div_eq_mul_div, ← he]; ring))

private lemma birkhoff_cross_ratio_log_le {p q R l : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hR : 1 ≤ R)
    (hl : 1 ≤ l) (hcross : q ≤ l ^ 2 * p) :
    Real.log ((R + p) * (1 + q) / ((1 + p) * (R + q))) ≤ (l - 1) / (l + 1) * Real.log R := by
  have hq : 0 < q := hp.trans_le hpq; have hlpos : 0 < l + 1 := by linarith
  let c₀ : ℝ := Real.log (1 + p) - Real.log (1 + q)
  let F : ℝ → ℝ := (fun t ↦ (l - 1) / (l + 1) * t) -
    (fun t ↦ Real.log (Real.exp t + p) - Real.log (Real.exp t + q) - c₀)
  have hF0 : F 0 = 0 := by simp [F, c₀]
  have hF_deriv : ∀ t : ℝ, HasDerivAt F
      ((l - 1) / (l + 1) - (Real.exp t / (Real.exp t + p) - Real.exp t / (Real.exp t + q))) t :=
    fun t ↦ (((hasDerivAt_id t).const_mul ((l - 1) / (l + 1))).congr_deriv (mul_one _)).sub
      ((((Real.hasDerivAt_exp t).add_const p).log (by positivity)).sub
        (((Real.hasDerivAt_exp t).add_const q).log (by positivity)) |>.sub_const c₀)
  have hF_mono : MonotoneOn F (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hF_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hF_deriv t).differentiableAt.differentiableWithinAt) fun t _ ↦ ?_
    rw [(hF_deriv t).deriv]
    have het : 0 < Real.exp t := Real.exp_pos t
    have hep : 0 < Real.exp t + p := by positivity
    have heq : 0 < Real.exp t + q := by positivity
    rw [show Real.exp t / (Real.exp t + p) - Real.exp t / (Real.exp t + q) =
      Real.exp t * (q - p) / ((Real.exp t + p) * (Real.exp t + q)) by field_simp; ring, sub_nonneg]
    have hAM : Real.exp t * (Real.sqrt p + Real.sqrt q) ^ 2 ≤ (Real.exp t + p) * (Real.exp t + q) :=
      by have hsq : 0 ≤ (Real.exp t - Real.sqrt (p * q)) ^ 2 := sq_nonneg _
         have hspq : Real.sqrt (p * q) ^ 2 = p * q := Real.sq_sqrt (by positivity)
         have hm : Real.sqrt p * Real.sqrt q = Real.sqrt (p * q) := (Real.sqrt_mul hp.le q).symm
         nlinarith [Real.sq_sqrt hp.le, Real.sq_sqrt hq.le]
    have h1 : Real.exp t * (q - p) / ((Real.exp t + p) * (Real.exp t + q)) ≤
        (q - p) / (Real.sqrt p + Real.sqrt q) ^ 2 := by
      rw [div_le_div_iff₀ (mul_pos hep heq) (by positivity)]
      have : 0 ≤ q - p := sub_nonneg.mpr hpq; nlinarith
    have h2 : (q - p) / (Real.sqrt p + Real.sqrt q) ^ 2 =
        (Real.sqrt q - Real.sqrt p) / (Real.sqrt q + Real.sqrt p) := by
      rw [show q - p = Real.sqrt q ^ 2 - Real.sqrt p ^ 2 by
        rw [Real.sq_sqrt hp.le, Real.sq_sqrt hq.le]]
      have : Real.sqrt p + Real.sqrt q ≠ 0 := by positivity
      field_simp; ring
    have h3 : (Real.sqrt q - Real.sqrt p) / (Real.sqrt q + Real.sqrt p) ≤ (l - 1) / (l + 1) := by
      rw [div_le_div_iff₀ (by positivity) hlpos]
      have : Real.sqrt q ≤ l * Real.sqrt p := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ l), ← Real.sqrt_mul (sq_nonneg l)]
        exact Real.sqrt_le_sqrt (by linarith)
      nlinarith
    exact h1.trans (h2.trans_le h3)
  have hle := hF_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (Real.log_nonneg hR))
    (Real.log_nonneg hR)
  rw [hF0] at hle
  have hRpos : 0 < R := by linarith
  have hF_eval : F (Real.log R) = (l - 1) / (l + 1) * Real.log R -
      Real.log ((R + p) * (1 + q) / ((1 + p) * (R + q))) := by
    change (l - 1) / (l + 1) * Real.log R -
      (Real.log (Real.exp (Real.log R) + p) - Real.log (Real.exp (Real.log R) + q) - c₀) = _
    dsimp only [c₀]; rw [Real.exp_log hRpos, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    ring
  linarith

private lemma birkhoff_step_bound {C : Set E} (hC : IsConvexCone C) (L : E →ₗ[ℝ] E)
    {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hdiam : ∀ u ∈ C, u ≠ 0 → ∀ v ∈ C, v ≠ 0 →
      ∃ p q : ℝ, 0 < p ∧ p ≤ q ∧ q / p ≤ Real.exp Δ ∧
        L v - p • L u ∈ C ∧ q • L u - L v ∈ C)
    {u v : E} (hLu : L u ∈ C) (hLu0 : L u ≠ 0)
    {a b : ℝ} (ha0 : 0 < a) (hab : a ≤ b) (ha : v - a • u ∈ C) (hb : b • u - v ∈ C) :
    coneHilbertDist C (L u) (L v) ≤ Real.tanh (Δ / 4) * Real.log (b / a) := by
  have hb0 : 0 < b := ha0.trans_le hab
  have hκ0 : 0 ≤ Real.tanh (Δ / 4) := (tanh_div_four_mem_Ico hΔ).1
  have hlog0 : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha0).mpr hab)
  have h0C : (0 : E) ∈ C := hC.zero_mem ⟨L u, hLu⟩
  have htriv : ∀ c : ℝ, 0 < c → L v = c • L u →
      coneHilbertDist C (L u) (L v) ≤ Real.tanh (Δ / 4) * Real.log (b / a) := fun c hc hLv ↦ by
    have hle := hilbertProjDist_le_log_div (v := L v) hC hLu hLu0 hc le_rfl
      (by rw [hLv, sub_self]; exact h0C) (by rw [hLv, sub_self]; exact h0C)
    rw [div_self hc.ne', Real.log_one] at hle; exact hle.trans (mul_nonneg hκ0 hlog0)
  by_cases hxa : v - a • u = 0
  · exact htriv a ha0 (by rw [sub_eq_zero.mp hxa, map_smul])
  by_cases hyb : b • u - v = 0
  · exact htriv b hb0 (by rw [← sub_eq_zero.mp hyb, map_smul])
  obtain ⟨p, q, hp0, hpq, hqp, hpC, hqC⟩ := hdiam (v - a • u) ha hxa (b • u - v) hb hyb
  have hq0 : 0 < q := hp0.trans_le hpq
  have h1p : 0 < 1 + p := by linarith
  have h1q : 0 < 1 + q := by linarith
  let a' : ℝ := (b + q * a) / (1 + q); let b' : ℝ := (b + p * a) / (1 + p)
  have ha'C : L v - a' • L u ∈ C := by
    have hsmul := hC.smul_mem (inv_nonneg.mpr h1q.le) hqC
    have hlin :
        q • L (v - a • u) - L (b • u - v) = (1 + q) • L v - (b + q * a) • L u := by
      rw [map_sub, map_smul, map_sub, map_smul, smul_sub, smul_smul, add_smul, add_smul, one_smul]
      abel
    rwa [hlin, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ h1q.ne', one_smul,
      inv_mul_eq_div] at hsmul
  have hb'C : b' • L u - L v ∈ C := by
    have hsmul := hC.smul_mem (inv_nonneg.mpr h1p.le) hpC
    have hlin :
        L (b • u - v) - p • L (v - a • u) = (b + p * a) • L u - (1 + p) • L v := by
      rw [map_sub, map_smul, map_sub, map_smul, smul_sub, smul_smul, add_smul, add_smul, one_smul]
      abel
    rwa [hlin, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ h1p.ne', one_smul,
      inv_mul_eq_div] at hsmul
  have hle := hilbertProjDist_le_log_div hC hLu hLu0 (div_pos (by positivity) h1q)
    ((div_le_div_iff₀ h1q h1p).mpr (by nlinarith)) ha'C hb'C
  have hratio : b' / a' = (b / a + p) * (1 + q) / ((1 + p) * (b / a + q)) := by
    dsimp only [a', b']
    field_simp [ha0.ne', h1p.ne', h1q.ne', (show b + q * a ≠ 0 by positivity)]
  have hcross : q ≤ (Real.exp (Δ / 2)) ^ 2 * p := by
    rw [sq, ← Real.exp_add, add_halves]; exact (div_le_iff₀ hp0).mp hqp
  have hlog := birkhoff_cross_ratio_log_le hp0 hpq ((one_le_div ha0).mpr hab)
    (Real.one_le_exp (by linarith)) hcross
  rw [← hratio, ← tanh_div_four_eq] at hlog; exact hle.trans hlog

/-- **Birkhoff's Contraction Theorem**: if `L : E →ₗ[ℝ] E` maps a pointed convex cone `C` into
`C` with finite projective diameter `Δ ≥ 0`, then `L` contracts Hilbert's projective metric by
`Real.tanh (Δ / 4) < 1` on all cone-comparable nonzero pairs in `C`. -/
theorem hilbertProjDist_map_le {C : Set E} (hC : IsConvexCone C) (L : E →ₗ[ℝ] E)
    (hmaps : ∀ u ∈ C, L u ∈ C) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hdiam : ∀ u ∈ C, u ≠ 0 → ∀ v ∈ C, v ≠ 0 →
      ∃ p q : ℝ, 0 < p ∧ p ≤ q ∧ q / p ≤ Real.exp Δ ∧
        L v - p • L u ∈ C ∧ q • L u - L v ∈ C)
    {u v : E} (hu : u ∈ C) (hv : v ∈ C) (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (hcomp : AreConeComparable C u v) :
    coneHilbertDist C (L u) (L v) ≤ Real.tanh (Δ / 4) * coneHilbertDist C u v := by
  have hκ0 : 0 ≤ Real.tanh (Δ / 4) := (tanh_div_four_mem_Ico hΔ).1
  have hd0 : 0 ≤ coneHilbertDist C u v := coneHilbertDist_nonneg hC hu hu0 hcomp
  by_cases hLu0 : L u = 0
  · obtain ⟨_, q, _, _, _, _, hqC⟩ := hdiam u hu hu0 v hv hv0
    have hLv0 : L v = 0 := by
      rw [hLu0, smul_zero, zero_sub] at hqC; exact hC.eq_zero_of_neg_mem (hmaps v hv) hqC
    have hnotbdd : ¬ BddAbove {a : ℝ | 0 ≤ a ∧ (0 : E) - a • (0 : E) ∈ C} := by
      rintro ⟨M, hM⟩
      linarith [hM ⟨le_max_left 0 (M + 1), by simpa using hC.zero_mem ⟨u, hu⟩⟩,
        le_max_right (0 : ℝ) (M + 1)]
    rw [coneHilbertDist_def, coneAlpha_def, hLu0, hLv0, Real.sSup_of_not_bddAbove hnotbdd,
      div_zero, Real.log_zero]
    exact mul_nonneg hκ0 hd0
  obtain ⟨a₀, b₀, ha₀, ha₀b₀, ha₀C, hb₀C⟩ := hcomp
  obtain ⟨ha₀α, hαβ, _⟩ := coneAlpha_le_coneBeta hC hu hu0 ha₀ ha₀b₀ ha₀C hb₀C
  have hα0 : 0 < coneAlpha C u v := ha₀.trans_le ha₀α
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ := ε / (Real.tanh (Δ / 4) + 1)
  have hδpos : 0 < δ := div_pos hε (by linarith)
  obtain ⟨a, b, ha_pos, hab, haC, hbC, hba_lt⟩ :=
    exists_approx_cone_brackets hC hu hu0 ⟨a₀, b₀, ha₀, ha₀b₀, ha₀C, hb₀C⟩ hδpos
  have hstep := birkhoff_step_bound hC L hΔ hdiam (hmaps u hu) hLu0 ha_pos hab haC hbC
  have hlog_le : Real.log (b / a) ≤ coneHilbertDist C u v + δ := by
    have hle := Real.log_le_log (div_pos (ha_pos.trans_le hab) ha_pos) hba_lt.le
    have hpos_div : (coneBeta C u v / coneAlpha C u v) ≠ 0 :=
      (div_pos (hα0.trans_le hαβ) hα0).ne'
    rwa [Real.log_mul hpos_div (Real.exp_pos _).ne', Real.log_exp] at hle
  have hκδ : Real.tanh (Δ / 4) * δ ≤ ε := by
    dsimp only [δ]; rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hlog_le hκ0]

/-- Explicit cone-bracket bounds `a ≤ 1 ≤ b` and `b - a ≤ b / a - 1` under a linear functional
`ν` nonnegative on `C` with `ν u = ν v = 1`. -/
theorem cone_bracket_bounds {C : Set E} (ν : E →ₗ[ℝ] ℝ) (hν : ∀ w ∈ C, 0 ≤ ν w)
    {u v : E} (hνu : ν u = 1) (hνv : ν v = 1)
    {a b : ℝ} (ha0 : 0 < a) (hab : a ≤ b) (ha : v - a • u ∈ C) (hb : b • u - v ∈ C) :
    a ≤ 1 ∧ 1 ≤ b ∧ b - a ≤ b / a - 1 := by
  have ha1 : a ≤ 1 := by
    have h := hν _ ha
    simp only [map_sub, map_smul, smul_eq_mul, hνu, hνv, mul_one] at h; linarith
  have hb1 : 1 ≤ b := by
    have h := hν _ hb
    simp only [map_sub, map_smul, smul_eq_mul, hνu, hνv, mul_one] at h; linarith
  refine ⟨ha1, hb1, ?_⟩
  rw [show b - a = a * (b / a - 1) by field_simp [ha0.ne']]
  nlinarith [sub_nonneg.mpr ((one_le_div ha0).mpr hab)]

/-- Cone-metric-to-order oscillation bound: if `ν : E →ₗ[ℝ] ℝ` is strictly positive on
`C \ {0}` and `ν u = ν v = 1` for cone-comparable `u, v ∈ C`, then
`0 < coneAlpha C u v ≤ 1 ≤ coneBeta C u v` and
`coneBeta C u v - coneAlpha C u v ≤ Real.exp (coneHilbertDist C u v) - 1`. -/
theorem coneBeta_sub_coneAlpha_le {C : Set E} (hC : IsConvexCone C) (ν : E →ₗ[ℝ] ℝ)
    (hν : ∀ w ∈ C, w ≠ 0 → 0 < ν w) {u v : E} (hu : u ∈ C) (hνu : ν u = 1)
    (hνv : ν v = 1) (hcomp : AreConeComparable C u v) :
    0 < coneAlpha C u v ∧ coneAlpha C u v ≤ 1 ∧ 1 ≤ coneBeta C u v ∧
      coneBeta C u v - coneAlpha C u v ≤ Real.exp (coneHilbertDist C u v) - 1 := by
  have hν0 : ∀ w ∈ C, 0 ≤ ν w := fun w hw ↦ by
    by_cases hw0 : w = 0
    · rw [hw0, map_zero]
    · exact (hν w hw hw0).le
  have hu0 : u ≠ 0 := fun h ↦ by rw [h, map_zero] at hνu; norm_num at hνu
  obtain ⟨a, b, ha0, hab, ha, hb⟩ := hcomp
  obtain ⟨haα, hαβ, _⟩ := coneAlpha_le_coneBeta hC hu hu0 ha0 hab ha hb
  have hα0 : 0 < coneAlpha C u v := ha0.trans_le haα
  have hα1 : coneAlpha C u v ≤ 1 := csSup_le ⟨a, ha0.le, ha⟩ fun _ hx ↦ by
    have h := hν0 _ hx.2
    simp only [map_sub, map_smul, smul_eq_mul, hνu, hνv, mul_one] at h; linarith
  have hβ1 : 1 ≤ coneBeta C u v := le_csInf ⟨b, ha0.le.trans hab, hb⟩ fun _ hy ↦ by
    have h := hν0 _ hy.2
    simp only [map_sub, map_smul, smul_eq_mul, hνu, hνv, mul_one] at h; linarith
  refine ⟨hα0, hα1, hβ1, ?_⟩
  rw [coneHilbertDist_def, Real.exp_log (div_pos (hα0.trans_le hαβ) hα0),
    show coneBeta C u v - coneAlpha C u v =
      coneAlpha C u v * (coneBeta C u v / coneAlpha C u v - 1) by field_simp [hα0.ne']]
  nlinarith [sub_nonneg.mpr ((one_le_div hα0).mpr hαβ)]

end AbstractCone

end PaperLib.Dynamics

/-! ### Part 2: BV–$L^\infty$–$L^1$ Norm Inequalities on Arbitrary Subsets of `ℝ` -/

namespace PaperLib.Analysis.BoundedVariation

/-- Every bounded-variation function on a subset `s : Set ℝ` is Borel measurable, via Jordan
decomposition into two monotone functions. -/
theorem measurable_boundedVariationFun {s : Set ℝ} (g : BoundedVariationFun s ℝ) :
    Measurable (g : s → ℝ) := by
  obtain ⟨p, q, hp, hq, hEq⟩ :=
    g.boundedVariationOn.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
  rw [hEq]; exact (monotoneOn_univ.mp hp).measurable.sub (monotoneOn_univ.mp hq).measurable

/-- Every bounded-variation function on a subset `s : Set ℝ` is integrable with respect to any
finite Borel measure `ν` on `s`. -/
theorem integrable_boundedVariationFun {s : Set ℝ} {ν : Measure s} [IsFiniteMeasure ν]
    (g : BoundedVariationFun s ℝ) : Integrable (g : s → ℝ) ν :=
  (integrable_const g.supNorm).mono' (measurable_boundedVariationFun g).aestronglyMeasurable
    (ae_of_all _ g.norm_apply_le_supNorm)

/-- Exact-constant BV–$L^\infty$–$L^1$ inequality: for any probability measure `ν` on a subset
`s : Set ℝ` and any `g : BoundedVariationFun s ℝ`,
`g.supNorm ≤ g.variation + ∫ x, |g x| ∂ν`. -/
theorem supNorm_le_variation_add_integral_abs {s : Set ℝ} {ν : Measure s}
    [IsProbabilityMeasure ν] (g : BoundedVariationFun s ℝ) :
    g.supNorm ≤ g.variation + ∫ x, |g x| ∂ν := by
  have hint_abs : Integrable (fun y : s ↦ |g y|) ν := (integrable_boundedVariationFun g).norm
  refine (g.supNorm_le_iff
    (add_nonneg g.variation_nonneg (integral_nonneg fun _ ↦ abs_nonneg _))).mpr fun x ↦ ?_
  have hpt : ∀ y : s, ‖g x‖ ≤ g.variation + |g y| := fun y ↦ by
    have h1 : |g x| ≤ |g y| + |g x - g y| := by simpa using abs_add_le (g y) (g x - g y)
    have h2 : |g x - g y| ≤ g.variation := by
      simpa only [Real.norm_eq_abs] using g.norm_sub_apply_le_variation x y
    rw [Real.norm_eq_abs]; linarith
  have hsum_int : Integrable (fun y : s ↦ g.variation + |g y|) ν :=
    (integrable_const g.variation).add hint_abs
  have hint := integral_mono (integrable_const ‖g x‖) hsum_int hpt
  rwa [integral_const, integral_add (integrable_const g.variation) hint_abs, integral_const,
    probReal_univ, one_smul, one_smul] at hint

/-- Exact-constant BV norm bound `‖g‖ ≤ 2 * g.variation + ∫ x, |g x| ∂ν` for any
probability measure `ν` on a subset `s : Set ℝ`. -/
theorem norm_le_two_mul_variation_add_integral_abs {s : Set ℝ} {ν : Measure s}
    [IsProbabilityMeasure ν] (g : BoundedVariationFun s ℝ) :
    ‖g‖ ≤ 2 * g.variation + ∫ x, |g x| ∂ν := by
  rw [g.norm_def]; linarith [supNorm_le_variation_add_integral_abs (ν := ν) g]

/-- Exact extended-variation equality between `f : α → E` on `s : Set α` and its restriction
to the subtype `s`. -/
theorem eVariationOn_subtype_eq {α E : Type*} [LinearOrder α] [PseudoEMetricSpace E]
    (f : α → E) (s : Set α) :
    eVariationOn (fun x : s ↦ f x.val) univ = eVariationOn f s :=
  le_antisymm
    (eVariationOn.comp_le_of_monotoneOn f Subtype.val
      ((Subtype.val_monotone _).monotoneOn univ) fun x _ ↦ x.property)
    (iSup_le fun ⟨_, u, hu_mono, hu_mem⟩ ↦
      eVariationOn.sum_le (f := fun x : s ↦ f x.val)
        (u := fun i ↦ ⟨u i, hu_mem i⟩) (fun _ _ h ↦ hu_mono h) (fun _ ↦ mem_univ _))

/-- Variation bridge relating `eVariationOn f s` to `.variation` of the bundled
`BoundedVariationFun s E`. -/
theorem eVariationOn_eq_variation {α E : Type*} [LinearOrder α] [NormedAddCommGroup E]
    {f : α → E} {s : Set α} (hf : BoundedVariationOn f s) :
    (eVariationOn f s).toReal =
      (BoundedVariationFun.mk (fun x : s ↦ f x.val)
        (by rw [BoundedVariationOn, eVariationOn_subtype_eq]; exact hf)).variation := by
  rw [BoundedVariationFun.variation_def]
  exact congrArg ENNReal.toReal (eVariationOn_subtype_eq f s).symm

end PaperLib.Analysis.BoundedVariation

/-! ### Part 3: Abstract Banach-Space Summable-Decay Resolvent Bound -/

namespace PaperLib.Dynamics

open PaperLib.Analysis.BoundedVariation

section SpectralRemainder

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

private lemma clm_mul_apply (A C : B →L[ℝ] B) (x : B) : (A * C) x = A (C x) := rfl

/-- The spectral remainder `L - ContinuousLinearMap.smulRight ν h` associated to `L`, `h`, `ν`.
-/
@[expose] def spectralRemainder (L : B →L[ℝ] B) (h : B) (ν : B →L[ℝ] ℝ) : B →L[ℝ] B :=
  L - ContinuousLinearMap.smulRight ν h

/-- Defining formula for `PaperLib.Dynamics.spectralRemainder`. -/
theorem spectralRemainder_def (L : B →L[ℝ] B) (h : B) (ν : B →L[ℝ] ℝ) :
    spectralRemainder L h ν = L - ContinuousLinearMap.smulRight ν h := rfl

@[simp, grind =] theorem spectralRemainder_apply (L : B →L[ℝ] B) (h : B) (ν : B →L[ℝ] ℝ)
    (g : B) : spectralRemainder L h ν g = L g - ν g • h := rfl

/-- For `n ≥ 1`, `(spectralRemainder L h ν) ^ n = L ^ n - smulRight ν h` whenever
`L h = h`, `ν h = 1`, and `ν.comp L = ν`. -/
theorem spectralRemainder_pow {L : B →L[ℝ] B} {h : B} {ν : B →L[ℝ] ℝ}
    (hLh : L h = h) (hνh : ν h = 1) (hνL : ν.comp L = ν) {n : ℕ} (hn : 1 ≤ n) :
    (spectralRemainder L h ν) ^ n = L ^ n - ContinuousLinearMap.smulRight ν h := by
  set P := ContinuousLinearMap.smulRight ν h; set U := spectralRemainder L h ν
  have hLP : L * P = P := by ext g; change L (ν g • h) = ν g • h; rw [map_smul, hLh]
  have hPL : P * L = P := by
    ext g; change ν (L g) • h = ν g • h; rw [show ν (L g) = (ν.comp L) g from rfl, hνL]
  have hPP : P * P = P := by
    ext g; change ν (ν g • h) • h = ν g • h; rw [map_smul, smul_eq_mul, hνh, mul_one]
  have hUP : U * P = 0 := by change (L - P) * P = 0; rw [sub_mul, hLP, hPP, sub_self]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; clear hn
  induction k with
  | zero => simp [U, P, spectralRemainder_def]
  | succ k ih =>
    have hpow : U ^ (k + 1) * P = 0 := by rw [pow_succ, mul_assoc, hUP, mul_zero]
    calc U ^ (k + 1 + 1) = U ^ (k + 1) * (L - P) := by rw [pow_succ]; rfl
      _ = (L ^ (k + 1) - P) * L := by rw [mul_sub, hpow, sub_zero, ih]
      _ = L ^ (k + 1 + 1) - P := by rw [sub_mul, ← pow_succ, hPL]

/-- Geometric-decay summability: if `‖U ^ n‖ ≤ C * θ ^ n` with `θ ∈ [0, 1)`, then
`fun n ↦ ‖U ^ n‖` is summable with sum at most `C / (1 - θ)`. -/
theorem summable_of_geometric_bound {U : B →L[ℝ] B} {C θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hbound : ∀ n : ℕ, ‖U ^ n‖ ≤ C * θ ^ n) :
    Summable (fun n : ℕ ↦ ‖U ^ n‖) ∧ (∑' n : ℕ, ‖U ^ n‖) ≤ C / (1 - θ) := by
  have hgeom : Summable (fun n : ℕ ↦ C * θ ^ n) :=
    (summable_geometric_of_lt_one hθ0 hθ1).mul_left C
  have hsum : Summable (fun n : ℕ ↦ ‖U ^ n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hgeom
  refine ⟨hsum, (hsum.tsum_le_tsum hbound hgeom).trans_eq ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hθ0 hθ1, div_eq_mul_inv]

/-- Abstract Banach-space summable-decay resolvent bound: if `∑' n, ‖U ^ n‖` converges for
`U = spectralRemainder L h ν`, then `Q = ∑' n, U ^ n` obeys `‖Q‖ ≤ ∑' n, ‖U ^ n‖`,
`(1 - U) * Q = 1`, `Q * (1 - U) = 1`, and for every `μ : B →L[ℝ] ℝ` with `μ h = 1`,
`‖μ - ν‖ ≤ ‖Q‖ * ‖μ.comp L - μ‖` and `|μ g - ν g| ≤ ‖Q‖ * ‖μ.comp L - μ‖ * ‖g‖`
for all `g : B`. -/
theorem norm_sub_le_of_summable_spectralRemainder [CompleteSpace B]
    {L : B →L[ℝ] B} {h : B} {ν : B →L[ℝ] ℝ}
    (hνh : ν h = 1) (hνL : ν.comp L = ν)
    (hsum : Summable (fun n : ℕ ↦ ‖(spectralRemainder L h ν) ^ n‖)) :
    let U := spectralRemainder L h ν
    let Q := ∑' n : ℕ, U ^ n
    ‖Q‖ ≤ ∑' n : ℕ, ‖U ^ n‖ ∧ (1 - U) * Q = 1 ∧ Q * (1 - U) = 1 ∧
      ∀ μ : B →L[ℝ] ℝ, μ h = 1 →
        ‖μ - ν‖ ≤ ‖Q‖ * ‖μ.comp L - μ‖ ∧
          ∀ g : B, |μ g - ν g| ≤ ‖Q‖ * ‖μ.comp L - μ‖ * ‖g‖ := by
  intro U Q
  have hhas : HasSum (fun n : ℕ ↦ U ^ n) Q := hsum.of_norm.hasSum
  have hshift : HasSum (fun n : ℕ ↦ U ^ (n + 1)) (Q - 1) := by
    simpa only [Finset.sum_range_one, pow_zero] using (hasSum_nat_add_iff' 1).mpr hhas
  have hUQ : U * Q = Q - 1 :=
    HasSum.unique (by simpa only [pow_succ'] using hhas.mul_left U) hshift
  have hQU : Q * U = Q - 1 :=
    HasSum.unique (by simpa only [pow_succ] using hhas.mul_right U) hshift
  have hleft : (1 - U) * Q = 1 := by rw [sub_mul, one_mul, hUQ, sub_sub_cancel]
  refine ⟨norm_tsum_le_tsum_norm hsum, hleft, by rw [mul_sub, mul_one, hQU, sub_sub_cancel],
    fun μ hμh ↦ ?_⟩
  have hid : (μ - ν).comp (1 - U) = -(μ.comp L - μ) := by
    ext g; change μ (g - (L g - ν g • h)) - ν (g - (L g - ν g • h)) = -(μ (L g) - μ g)
    have hνLg : ν (L g) = ν g := by rw [← ContinuousLinearMap.comp_apply, hνL]
    simp only [map_sub, map_smul, smul_eq_mul, hμh, hνh, hνLg, mul_one]; ring
  have hdecomp : μ - ν = -(μ.comp L - μ).comp Q := by
    calc μ - ν = (μ - ν).comp ((1 - U).comp Q) := by
          rw [show (1 - U).comp Q = (1 - U) * Q from rfl, hleft]; rfl
      _ = -(μ.comp L - μ).comp Q := by
          rw [← ContinuousLinearMap.comp_assoc, hid, ContinuousLinearMap.neg_comp]
  have hnorm : ‖μ - ν‖ ≤ ‖Q‖ * ‖μ.comp L - μ‖ := by
    rw [hdecomp, norm_neg, mul_comm]; exact ContinuousLinearMap.opNorm_comp_le _ _
  refine ⟨hnorm, fun g ↦ ?_⟩
  calc |μ g - ν g| = ‖(μ - ν) g‖ := by rw [Real.norm_eq_abs]; rfl
    _ ≤ ‖μ - ν‖ * ‖g‖ := (μ - ν).le_opNorm g
    _ ≤ ‖Q‖ * ‖μ.comp L - μ‖ * ‖g‖ :=
        mul_le_mul_of_nonneg_right hnorm (norm_nonneg g)

end SpectralRemainder

/-! ### Part 4: Liverani's BV Cone Spectral Gap Theorem on `BoundedVariationFun (Ico 0 1) ℝ` -/

section BVCones

private abbrev Ico01 := Set.Ico (0 : ℝ) 1

private abbrev BV01 := BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ

/-- Integration against a probability measure `ν` on `s : Set ℝ` as a continuous linear
functional `BoundedVariationFun s ℝ →L[ℝ] ℝ` of norm at most `1`. -/
@[expose] def bvIntegralCLM {s : Set ℝ} (ν : Measure s) [IsProbabilityMeasure ν] :
    BoundedVariationFun s ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ x, g x ∂ν
      map_add' := fun f g ↦
        integral_add (integrable_boundedVariationFun f) (integrable_boundedVariationFun g)
      map_smul' := fun c f ↦ by
        simp only [BoundedVariationFun.smul_apply, smul_eq_mul, integral_const_mul,
          RingHom.id_apply] }
    1 fun g ↦ by
      rw [one_mul, Real.norm_eq_abs]
      calc |∫ x, g x ∂ν| ≤ ∫ x, |g x| ∂ν := abs_integral_le_integral_abs
        _ ≤ ∫ _, g.supNorm ∂ν :=
            integral_mono (integrable_boundedVariationFun g).norm (integrable_const _) fun x ↦ by
              simpa only [Real.norm_eq_abs] using g.norm_apply_le_supNorm x
        _ = g.supNorm := by rw [integral_const, probReal_univ, one_smul]
        _ ≤ ‖g‖ := g.supNorm_le_norm

@[simp, grind =] theorem bvIntegralCLM_apply {s : Set ℝ} (ν : Measure s)
    [IsProbabilityMeasure ν] (g : BoundedVariationFun s ℝ) :
    bvIntegralCLM ν g = ∫ x, g x ∂ν := rfl

/-- `PaperLib.Dynamics.bvIntegralCLM ν` has operator norm at most `1`. -/
theorem norm_bvIntegralCLM_le_one {s : Set ℝ} (ν : Measure s) [IsProbabilityMeasure ν] :
    ‖bvIntegralCLM ν‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The Liverani BV cone `{w | (∀ x, 0 ≤ w x) ∧ w.variation ≤ a * ∫ w dν}` on `s : Set ℝ`. -/
@[expose] def bvCone {s : Set ℝ} (ν : Measure s) (a : ℝ) : Set (BoundedVariationFun s ℝ) :=
  {w | (∀ x, 0 ≤ w x) ∧ w.variation ≤ a * ∫ x, w x ∂ν}

/-- Membership characterization for `PaperLib.Dynamics.bvCone`. -/
theorem mem_bvCone_iff {s : Set ℝ} {ν : Measure s} {a : ℝ} {w : BoundedVariationFun s ℝ} :
    w ∈ bvCone ν a ↔ (∀ x, 0 ≤ w x) ∧ w.variation ≤ a * ∫ x, w x ∂ν := Iff.rfl

/-- For any probability measure `ν` on `s : Set ℝ` and `a : ℝ`, `PaperLib.Dynamics.bvCone ν a`
is a pointed convex cone. -/
theorem isConvexCone_bvCone {s : Set ℝ} (ν : Measure s) [IsProbabilityMeasure ν] (a : ℝ) :
    IsConvexCone (bvCone ν a) := by
  refine ⟨fun c hc u hu ↦ ⟨fun x ↦ mul_nonneg hc (hu.1 x), ?_⟩,
    fun u hu v hv ↦ ⟨fun x ↦ add_nonneg (hu.1 x) (hv.1 x), ?_⟩,
    fun u hu hnu ↦ BoundedVariationFun.ext fun x ↦ ?_⟩
  · rw [u.variation_smul, Real.norm_of_nonneg hc, ← bvIntegralCLM_apply, map_smul, smul_eq_mul,
      bvIntegralCLM_apply]; nlinarith [hu.2]
  · rw [← bvIntegralCLM_apply, map_add, bvIntegralCLM_apply, bvIntegralCLM_apply, mul_add]
    exact (u.variation_add_le v).trans (add_le_add hu.2 hv.2)
  · have h := hnu.1 x; rw [BoundedVariationFun.neg_apply] at h
    rw [BoundedVariationFun.zero_apply]; linarith [hu.1 x]

private lemma integral_bv_const (ν : Measure Ico01) [IsProbabilityMeasure ν] (c : ℝ) :
    ∫ x, (BoundedVariationFun.const (α := Ico01) c) x ∂ν = c := by
  simp only [BoundedVariationFun.const_apply, integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma integral_bv_nonneg (ν : Measure Ico01) {w : BV01} (hw : ∀ x, 0 ≤ w x) :
    0 ≤ ∫ x, w x ∂ν := integral_nonneg hw

private lemma bv_pow_cons {ν : Measure Ico01} (T : BV01 →L[ℝ] BV01)
    (hcons : ∀ w, ∫ x, T w x ∂ν = ∫ x, w x ∂ν) :
    ∀ n w, ∫ x, ((T ^ n) w) x ∂ν = ∫ x, w x ∂ν
  | 0, _ => rfl
  | n + 1, w => by rw [pow_succ', clm_mul_apply, hcons, bv_pow_cons T hcons n w]

private lemma bv_pow_maps {S : Set BV01} (T : BV01 →L[ℝ] BV01)
    (hmaps : ∀ w ∈ S, T w ∈ S) : ∀ n {w : BV01}, w ∈ S → (T ^ n) w ∈ S
  | 0, _, hw => hw
  | n + 1, _, hw => by rw [pow_succ', clm_mul_apply]; exact hmaps _ (bv_pow_maps T hmaps n hw)

private lemma bv_pow_fix {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (L : B →L[ℝ] B) {h : B} (hLh : L h = h) : ∀ n, (L ^ n) h = h
  | 0 => rfl
  | n + 1 => by rw [pow_succ', clm_mul_apply, bv_pow_fix L hLh n, hLh]

private lemma bvCone_integral_pos {ν : Measure Ico01} [IsProbabilityMeasure ν]
    {a : ℝ} {w : BV01} (hw : w ∈ bvCone ν a) (hw0 : w ≠ 0) : 0 < ∫ x, w x ∂ν := by
  rcases (integral_bv_nonneg ν hw.1).eq_or_lt with hzero | hpos
  · exfalso; apply hw0
    have hvar : w.variation = 0 :=
      le_antisymm (hw.2.trans_eq (by rw [← hzero, mul_zero])) w.variation_nonneg
    have habs : ∫ x, |w x| ∂ν = 0 :=
      (integral_congr_ae (ae_of_all _ fun x ↦ abs_of_nonneg (hw.1 x))).trans hzero.symm
    have hsup : w.supNorm ≤ 0 := by
      simpa only [hvar, habs, add_zero] using
        supNorm_le_variation_add_integral_abs (ν := ν) w
    exact BoundedVariationFun.ext fun x ↦
      norm_le_zero_iff.mp ((w.norm_apply_le_supNorm x).trans hsup)
  · exact hpos

private lemma bvCone_norm_sub_le {ν : Measure Ico01} [IsProbabilityMeasure ν]
    {a : ℝ} (ha : 0 ≤ a) {u v : BV01} (hu : u ∈ bvCone ν a)
    (hνu : ∫ x, u x ∂ν = 1) (hνv : ∫ x, v x ∂ν = 1)
    (hcomp : AreConeComparable (bvCone ν a) u v) :
    ‖v - u‖ ≤ (4 * a + 1) * (Real.exp (coneHilbertDist (bvCone ν a) u v) - 1) := by
  have hC := isConvexCone_bvCone ν a
  have hu0 : u ≠ 0 := fun h ↦ by rw [h] at hνu; simp at hνu
  obtain ⟨a₀, b₀, ha₀, ha₀b₀, ha₀C, hb₀C⟩ := hcomp
  obtain ⟨ha₀α, hαβ, _⟩ := coneAlpha_le_coneBeta hC hu hu0 ha₀ ha₀b₀ ha₀C hb₀C
  have hα0 : 0 < coneAlpha (bvCone ν a) u v := ha₀.trans_le ha₀α
  have hstep : ∀ a₁ b₁ : ℝ, 0 < a₁ → a₁ ≤ b₁ →
      v - a₁ • u ∈ bvCone ν a → b₁ • u - v ∈ bvCone ν a →
      ‖v - u‖ ≤ (4 * a + 1) * (b₁ / a₁ - 1) := by
    intro a₁ b₁ ha₁ hab₁ ha₁C hb₁C
    obtain ⟨ha₁1, _, hba₁⟩ := cone_bracket_bounds (bvIntegralCLM ν).toLinearMap
      (fun w (hw : w ∈ bvCone ν a) ↦ integral_bv_nonneg ν hw.1)
      hνu hνv ha₁ hab₁ ha₁C hb₁C
    have hvar : (v - u).variation ≤ 2 * a * (b₁ - a₁) := by
      rw [show v - u = (v - a₁ • u) + (-(1 - a₁)) • u by
        ext x; simp only [BoundedVariationFun.sub_apply, BoundedVariationFun.add_apply,
          BoundedVariationFun.smul_apply, smul_eq_mul]; ring]
      have h1 : (v - a₁ • u).variation ≤ a * (1 - a₁) := by
        have hint : ∫ x, (v - a₁ • u) x ∂ν = 1 - a₁ := by
          rw [← bvIntegralCLM_apply, map_sub, map_smul, smul_eq_mul, bvIntegralCLM_apply,
            bvIntegralCLM_apply, hνv, hνu, mul_one]
        simpa only [hint] using ha₁C.2
      have h2 : ((-(1 - a₁)) • u).variation ≤ a * (1 - a₁) := by
        rw [u.variation_smul, norm_neg, Real.norm_of_nonneg (by linarith)]
        nlinarith [show u.variation ≤ a by simpa only [hνu, mul_one] using hu.2]
      exact (BoundedVariationFun.variation_add_le _ _).trans (by nlinarith)
    have hL1 : ∫ x, |(v - u) x| ∂ν ≤ b₁ - a₁ := by
      calc ∫ x, |(v - u) x| ∂ν ≤ ∫ x, (b₁ - a₁) * u x ∂ν :=
            integral_mono (integrable_boundedVariationFun (v - u)).norm
              ((integrable_boundedVariationFun u).const_mul _) fun x ↦ by
              have hlo := ha₁C.1 x; have hhi := hb₁C.1 x
              simp only [BoundedVariationFun.sub_apply, BoundedVariationFun.smul_apply,
                smul_eq_mul] at hlo hhi ⊢
              exact abs_le.mpr ⟨by nlinarith [hu.1 x], by nlinarith [hu.1 x]⟩
        _ = b₁ - a₁ := by rw [integral_const_mul, hνu, mul_one]
    calc ‖v - u‖ ≤ 2 * (v - u).variation + ∫ x, |(v - u) x| ∂ν :=
          norm_le_two_mul_variation_add_integral_abs (ν := ν) (v - u)
      _ ≤ (4 * a + 1) * (b₁ - a₁) := by linarith
      _ ≤ (4 * a + 1) * (b₁ / a₁ - 1) := mul_le_mul_of_nonneg_left hba₁ (by linarith)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set R := coneBeta (bvCone ν a) u v / coneAlpha (bvCone ν a) u v
  have hRpos : 0 < R := div_pos (hα0.trans_le hαβ) hα0; have h4a1 : 0 < 4 * a + 1 := by linarith
  rw [coneHilbertDist_def, Real.exp_log hRpos]
  set δ := Real.log (1 + ε / ((4 * a + 1) * R))
  have hδpos : 0 < δ := Real.log_pos (by linarith [div_pos hε (mul_pos h4a1 hRpos)])
  obtain ⟨a₁, b₁, ha₁_pos, hab₁, ha₁C, hb₁C, hba_lt⟩ :=
    exists_approx_cone_brackets hC hu hu0 ⟨a₀, b₀, ha₀, ha₀b₀, ha₀C, hb₀C⟩ hδpos
  have hstep1 := hstep a₁ b₁ ha₁_pos hab₁ ha₁C hb₁C
  have hstep2 : (4 * a + 1) * (R * Real.exp δ - 1) = (4 * a + 1) * (R - 1) + ε := by
    rw [Real.exp_log (by positivity)]; field_simp [h4a1.ne', hRpos.ne']; ring
  nlinarith

private lemma continuous_cdf_Ico {ν : Measure Ico01} [IsProbabilityMeasure ν]
    (hν_atom : ∀ y : Ico01, ν {y} = 0) :
    Continuous (fun t : ℝ ↦ (ν ((Subtype.val : Ico01 → ℝ) ⁻¹' Set.Ico 0 t)).toReal) := by
  let val : Ico01 → ℝ := Subtype.val
  set F : ℝ → ℝ := fun t ↦ (ν (val ⁻¹' Set.Ico 0 t)).toReal
  have hmono : Monotone F := fun _ _ h ↦
    ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (preimage_mono (Ico_subset_Ico_right h)))
  refine continuous_iff_continuousAt.mpr fun t ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  have hinv_anti : ∀ {m n : ℕ}, m ≤ n → (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
    fun h ↦ one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)
  have hleft : Tendsto (fun n : ℕ ↦ F (t - 1 / ((n : ℝ) + 1))) atTop (𝓝 (F t)) := by
    have hU : (⋃ n : ℕ, val ⁻¹' Set.Ico (0 : ℝ) (t - 1 / ((n : ℝ) + 1))) = val ⁻¹' Set.Ico 0 t := by
      ext x; simp only [mem_iUnion, mem_preimage, mem_Ico]
      refine ⟨fun ⟨n, h1, h2⟩ ↦ ⟨h1, by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩,
        fun ⟨h1, h2⟩ ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h2); exact ⟨n, h1, by linarith⟩
    have hm : Monotone (fun n : ℕ ↦ val ⁻¹' Set.Ico (0 : ℝ) (t - 1 / ((n : ℝ) + 1))) :=
      fun _ _ h ↦ preimage_mono (Ico_subset_Ico_right (sub_le_sub_left (hinv_anti h) t))
    have ht := tendsto_measure_iUnion_atTop (μ := ν) hm
    rw [hU] at ht; exact (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp ht
  have hright : Tendsto (fun n : ℕ ↦ F (t + 1 / ((n : ℝ) + 1))) atTop (𝓝 (F t)) := by
    have hI : (⋂ n : ℕ, val ⁻¹' Set.Ico (0 : ℝ) (t + 1 / ((n : ℝ) + 1))) = val ⁻¹' Set.Icc 0 t := by
      ext x; simp only [mem_iInter, mem_preimage, mem_Ico, mem_Icc]
      refine ⟨fun h ↦ ⟨(h 0).1, le_of_forall_pos_le_add fun δ hδ ↦ ?_⟩,
        fun ⟨h1, h2⟩ n ↦ ⟨h1, lt_of_le_of_lt h2 (lt_add_of_pos_right t (by positivity))⟩⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ; linarith [(h n).2]
    have ha : Antitone (fun n : ℕ ↦ val ⁻¹' Set.Ico (0 : ℝ) (t + 1 / ((n : ℝ) + 1))) :=
      fun _ _ h ↦ preimage_mono (Ico_subset_Ico_right (add_le_add_right (hinv_anti h) t))
    have ht := tendsto_measure_iInter_atTop (μ := ν)
      (fun _ ↦ (measurableSet_Ico.preimage measurable_subtypeVal).nullMeasurableSet) ha
      ⟨0, measure_ne_top ν _⟩
    have hIcc : ν (val ⁻¹' Set.Icc (0 : ℝ) t) = ν (val ⁻¹' Set.Ico (0 : ℝ) t) := by
      refine le_antisymm ?_ (measure_mono (preimage_mono Ico_subset_Icc_self))
      by_cases ht : t ∈ Set.Ico (0 : ℝ) 1
      · have hsub : val ⁻¹' Set.Icc (0 : ℝ) t ⊆ (val ⁻¹' Set.Ico (0 : ℝ) t) ∪ {⟨t, ht⟩} :=
          fun x hx ↦ (lt_or_eq_of_le hx.2).elim (fun h ↦ Or.inl ⟨hx.1, h⟩)
            (fun h ↦ Or.inr (Subtype.ext h))
        exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hν_atom, add_zero]))
      · exact measure_mono fun x hx ↦ ⟨hx.1, lt_of_le_of_ne hx.2 fun h ↦ ht (h ▸ x.property)⟩
    rw [hI, hIcc] at ht; exact (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp ht
  obtain ⟨n₁, hn₁⟩ := Metric.tendsto_atTop.mp hleft ε hε
  obtain ⟨n₂, hn₂⟩ := Metric.tendsto_atTop.mp hright ε hε
  refine ⟨min (1 / ((n₁ : ℝ) + 1)) (1 / ((n₂ : ℝ) + 1)), by positivity, fun s hs ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hs ⊢
  have hd1 := abs_lt.mp (by simpa only [Real.dist_eq] using hn₁ n₁ le_rfl)
  have hd2 := abs_lt.mp (by simpa only [Real.dist_eq] using hn₂ n₂ le_rfl)
  exact ⟨by linarith [hmono (show t - 1 / ((n₁ : ℝ) + 1) ≤ s by
      linarith [min_le_left (1 / ((n₁ : ℝ) + 1)) (1 / ((n₂ : ℝ) + 1))])],
    by linarith [hmono (show s ≤ t + 1 / ((n₂ : ℝ) + 1) by
      linarith [min_le_right (1 / ((n₁ : ℝ) + 1)) (1 / ((n₂ : ℝ) + 1))])]⟩

private lemma exists_nu_equipartition {ν : Measure Ico01} [IsProbabilityMeasure ν]
    (hν_atom : ∀ y : Ico01, ν {y} = 0) {K : ℕ} (hK : 1 ≤ K) :
    ∃ t : Fin (K + 1) → ℝ, t 0 = 0 ∧ t (Fin.last K) = 1 ∧
      (∀ j : Fin K, 0 ≤ t j.castSucc ∧ t j.castSucc < t j.succ ∧ t j.succ ≤ 1) ∧
      (∀ j : Fin K, (ν ((Subtype.val : Ico01 → ℝ) ⁻¹'
        Set.Ico (t j.castSucc) (t j.succ))).toReal = 1 / K) := by
  let val : Ico01 → ℝ := Subtype.val
  set F : ℝ → ℝ := fun s ↦ (ν (val ⁻¹' Set.Ico 0 s)).toReal
  have hF0 : F 0 = 0 := by simp [F]
  have hF1 : F 1 = 1 := by simp [F, show val ⁻¹' Set.Ico (0 : ℝ) 1 = univ by ext x; simp [val]]
  have hmono : Monotone F := fun _ _ h ↦
    ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (preimage_mono (Ico_subset_Ico_right h)))
  have hex : ∀ i : Fin (K + 1), ∃ s ∈ Set.Icc (0 : ℝ) 1, F s = (i.val : ℝ) / K ∧
      (i = 0 → s = 0) ∧ (i = Fin.last K → s = 1) := fun i ↦ by
    by_cases hi0 : i = 0
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by subst hi0; simp [hF0], fun _ ↦ rfl,
        fun h ↦ by have := congrArg Fin.val (hi0.symm.trans h); simp at this; omega⟩
    by_cases hiK : i = Fin.last K
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_, fun h ↦ (hi0 h).elim, fun _ ↦ rfl⟩
      subst hiK; simp [hF1, (show (K : ℝ) ≠ 0 by positivity)]
    have hmem : (i.val : ℝ) / K ∈ Set.Icc (F 0) (F 1) := by
      rw [hF0, hF1]; exact ⟨by positivity,
        (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.le_of_lt_succ i.isLt)⟩
    obtain ⟨s, hs, hFs⟩ :=
      intermediate_value_Icc zero_le_one (continuous_cdf_Ico hν_atom).continuousOn hmem
    exact ⟨s, hs, hFs, fun h ↦ (hi0 h).elim, fun h ↦ (hiK h).elim⟩
  choose t ht_mem htF ht0 htK using hex
  have hlt : ∀ j : Fin K, t j.castSucc < t j.succ := fun j ↦ by
    by_contra hge; push Not at hge
    have hFle := hmono hge; rw [htF j.succ, htF j.castSucc,
      div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < K)] at hFle
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one] at hFle; linarith
  refine ⟨t, ht0 0 rfl, htK (Fin.last K) rfl,
    fun j ↦ ⟨(ht_mem j.castSucc).1, hlt j, (ht_mem j.succ).2⟩, fun j ↦ ?_⟩
  have hunion : val ⁻¹' Set.Ico 0 (t j.succ) =
      (val ⁻¹' Set.Ico 0 (t j.castSucc)) ∪ (val ⁻¹' Set.Ico (t j.castSucc) (t j.succ)) := by
    ext x; simp only [mem_preimage, mem_union, mem_Ico]
    exact ⟨fun ⟨h1, h2⟩ ↦ (lt_or_ge (val x) (t j.castSucc)).elim
      (fun h ↦ Or.inl ⟨h1, h⟩) (fun h ↦ Or.inr ⟨h, h2⟩),
      fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans (hlt j)⟩)
        (fun ⟨h1, h2⟩ ↦ ⟨(ht_mem j.castSucc).1.trans h1, h2⟩)⟩
  have hdisj : Disjoint (val ⁻¹' Set.Ico 0 (t j.castSucc))
      (val ⁻¹' Set.Ico (t j.castSucc) (t j.succ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
  have hadd := congrArg ENNReal.toReal (measure_union (μ := ν) hdisj
    (measurableSet_Ico.preimage measurable_subtypeVal))
  rw [← hunion, ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _)] at hadd
  have h2 : F (t j.succ) = ((j.val : ℝ) + 1) / K := by
    simpa [Fin.val_succ, Nat.cast_add, Nat.cast_one] using htF j.succ
  dsimp only [F] at h2; rw [show (ν (val ⁻¹' Set.Ico 0 (t j.castSucc))).toReal = (j.val : ℝ) / K
    from htF j.castSucc, h2] at hadd
  linarith [show ((j.val : ℝ) + 1) / K - (j.val : ℝ) / K = 1 / K by rw [← sub_div]; ring]

private lemma sum_eVariationOn_Ico_le {K : ℕ} (t : Fin (K + 1) → ℝ) (ht0 : t 0 = 0)
    (ht_mono : ∀ j : Fin K, t j.castSucc < t j.succ) (w : BV01) :
    ∑ j : Fin K, (eVariationOn w ((Subtype.val : Ico01 → ℝ) ⁻¹'
      Set.Ico (t j.castSucc) (t j.succ))).toReal ≤ w.variation := by
  let val : Ico01 → ℝ := Subtype.val
  have hle_enn : ∀ (r : ℕ) (hr : r ≤ K),
      ∑ j : Fin r,
        eVariationOn w (val ⁻¹' Set.Ico (t ⟨j.val, by omega⟩) (t ⟨j.val + 1, by omega⟩)) ≤
      eVariationOn w (val ⁻¹' Set.Ico 0 (t ⟨r, by omega⟩)) := by
    intro r; induction r with
    | zero => intro _; simp [ht0]
    | succ r ih =>
      intro hr; rw [Fin.sum_univ_castSucc]
      have h2 := eVariationOn.add_le_union (f := (w : Ico01 → ℝ))
        (s := val ⁻¹' Set.Ico 0 (t ⟨r, by omega⟩))
        (t := val ⁻¹' Set.Ico (t ⟨r, by omega⟩) (t ⟨r + 1, by omega⟩))
        (fun x hx y hy ↦ Subtype.mk_le_mk.mpr (hx.2.le.trans hy.1))
      have hsub : (val ⁻¹' Set.Ico 0 (t ⟨r, by omega⟩)) ∪
          (val ⁻¹' Set.Ico (t ⟨r, by omega⟩) (t ⟨r + 1, by omega⟩)) ⊆
          val ⁻¹' Set.Ico 0 (t ⟨r + 1, by omega⟩) := by
        rintro x (hx | hx)
        · exact ⟨hx.1, hx.2.trans (ht_mono ⟨r, hr⟩)⟩
        · exact ⟨x.property.1, hx.2⟩
      exact (add_le_add_left (ih (Nat.le_of_succ_le hr)) _).trans
        (h2.trans (eVariationOn.mono w hsub))
  rw [BoundedVariationFun.variation_def, ← ENNReal.toReal_sum fun _ _ ↦
    ne_top_of_le_ne_top w.eVariationOn_ne_top (eVariationOn.mono w (subset_univ _))]
  exact ENNReal.toReal_mono w.eVariationOn_ne_top
    ((hle_enn K le_rfl).trans (eVariationOn.mono w (subset_univ _)))

private lemma exists_interval_ge_quarter {ν : Measure Ico01} [IsProbabilityMeasure ν]
    {a : ℝ} {K : ℕ} (hK : 1 ≤ K) (hKa : a ≤ (K : ℝ) / 2)
    (t : Fin (K + 1) → ℝ) (ht0 : t 0 = 0) (htK : t (Fin.last K) = 1)
    (ht_mono : ∀ j : Fin K, 0 ≤ t j.castSucc ∧ t j.castSucc < t j.succ ∧ t j.succ ≤ 1)
    (ht_meas : ∀ j : Fin K, (ν ((Subtype.val : Ico01 → ℝ) ⁻¹'
      Set.Ico (t j.castSucc) (t j.succ))).toReal = 1 / K)
    {w : BV01} (hw : w ∈ bvCone ν a) (hνw : ∫ x, w x ∂ν = 1) :
    ∃ j : Fin K, ∀ y : Ico01,
      y.val ∈ Set.Ioo (t j.castSucc) (t j.succ) → (1 : ℝ) / 4 ≤ w y := by
  by_contra hno; push Not at hno; choose y hy_mem hy_lt using hno
  let J : Fin K → Set Ico01 :=
    fun j ↦ (Subtype.val : Ico01 → ℝ) ⁻¹' Set.Ico (t j.castSucc) (t j.succ)
  have ht_strict : StrictMono t := Fin.strictMono_iff_lt_succ.mpr fun j ↦ (ht_mono j).2.1
  have hJ_meas : ∀ j, MeasurableSet (J j) :=
    fun _ ↦ measurableSet_Ico.preimage measurable_subtypeVal
  have hJ_disj : Pairwise fun j₁ j₂ ↦ Disjoint (J j₁) (J j₂) := by
    intro j₁ j₂ hne
    wlog hlt : j₁ < j₂ generalizing j₁ j₂
    · exact (this hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)).symm
    exact Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge
      ((ht_strict.monotone (show j₁.succ ≤ j₂.castSucc from hlt)).trans h2.1) h1.2
  have hJ_union : (⋃ j : Fin K, J j) = univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    have hx0 : t 0 ≤ x.val := by rw [ht0]; exact x.property.1
    have haux : ∀ (n : ℕ) (hn : n ≤ K), x.val < t ⟨n, Nat.lt_succ_of_le hn⟩ →
        ∃ (r : ℕ) (hr : r < n), t ⟨r, Nat.lt_succ_of_lt (hr.trans_le hn)⟩ ≤ x.val ∧
          x.val < t ⟨r + 1, Nat.succ_lt_succ (hr.trans_le hn)⟩ := by
      intro n; induction n with
      | zero => intro _ h; exact absurd h (not_lt_of_ge hx0)
      | succ n ih =>
        intro hn hlt
        by_cases hle : t ⟨n, Nat.lt_succ_of_le (Nat.le_of_succ_le hn)⟩ ≤ x.val
        · exact ⟨n, Nat.lt_succ_self n, hle, hlt⟩
        · obtain ⟨r, hr, h1, h2⟩ := ih (Nat.le_of_succ_le hn) (not_le.mp hle)
          exact ⟨r, hr.trans (Nat.lt_succ_self n), h1, h2⟩
    obtain ⟨r, hr, h1, h2⟩ := haux K le_rfl (by rw [← Fin.last, htK]; exact x.property.2)
    exact ⟨⟨r, hr⟩, h1, h2⟩
  have hsum_int : ∫ x, w x ∂ν = ∑ j : Fin K, ∫ x in J j, w x ∂ν := by
    rw [← setIntegral_univ, ← hJ_union,
      integral_iUnion_fintype hJ_meas hJ_disj fun _ ↦
        (integrable_boundedVariationFun w).integrableOn]
  have hbound_j : ∀ j : Fin K, ∫ x in J j, w x ∂ν ≤
      ((1 : ℝ) / 4 + (eVariationOn w (J j)).toReal) * (1 / K) := fun j ↦ by
    have hbvJ : BoundedVariationOn (w : Ico01 → ℝ) (J j) :=
      ne_top_of_le_ne_top w.eVariationOn_ne_top (eVariationOn.mono w (subset_univ _))
    calc ∫ x in J j, w x ∂ν
        ≤ ∫ _ in J j, ((1 : ℝ) / 4 + (eVariationOn w (J j)).toReal) ∂ν :=
          setIntegral_mono_on (integrable_boundedVariationFun w).integrableOn
            (integrableOn_const (measure_ne_top ν _)) (hJ_meas j) fun x hx ↦ by
              have hd := hbvJ.dist_le hx ⟨(hy_mem j).1.le, (hy_mem j).2⟩
              rw [Real.dist_eq] at hd; linarith [le_abs_self (w x - w (y j)), hy_lt j]
      _ = ((1 : ℝ) / 4 + (eVariationOn w (J j)).toReal) * (1 / K) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, ← ht_meas j]; rfl
  have hKpos : (0 : ℝ) < K := by positivity
  have hvar_sum : ∑ j : Fin K, (eVariationOn w (J j)).toReal ≤ a :=
    (sum_eVariationOn_Ico_le t ht0 (fun j ↦ (ht_mono j).2.1) w).trans
      (by simpa only [hνw, mul_one] using hw.2)
  have htot : (1 : ℝ) ≤ (1 : ℝ) / 4 + a / K := by
    calc (1 : ℝ) = ∑ j : Fin K, ∫ x in J j, w x ∂ν := hνw.symm.trans hsum_int
      _ ≤ ∑ j : Fin K, ((1 : ℝ) / 4 + (eVariationOn w (J j)).toReal) * (1 / K) :=
          Finset.sum_le_sum fun j _ ↦ hbound_j j
      _ = (1 : ℝ) / 4 + (∑ j : Fin K, (eVariationOn w (J j)).toReal) / K := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]; field_simp [hKpos.ne']
      _ ≤ (1 : ℝ) / 4 + a / K := by gcongr
  linarith [(div_le_iff₀ hKpos).mpr (by linarith : a ≤ (1 : ℝ) / 2 * K)]

private lemma bv_iterated_lasota_yorke {ν : Measure Ico01} [IsProbabilityMeasure ν]
    (L : BV01 →L[ℝ] BV01) (hpos : ∀ w, (∀ x, 0 ≤ w x) → ∀ x, 0 ≤ L w x)
    (hcons : ∀ w, ∫ x, L w x ∂ν = ∫ x, w x ∂ν)
    {m : ℕ} {ρ B : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hB0 : 0 ≤ B)
    (hLY : ∀ w, ((L ^ m) w).variation ≤ ρ * w.variation + B * ∫ x, |w x| ∂ν) :
    (∀ n w, (∀ x, 0 ≤ w x) → ∀ x, 0 ≤ ((L ^ n) w) x) ∧
    (∀ k ≥ 1, ∀ w, ((L ^ (k * m)) w).variation ≤
      ρ ^ k * w.variation + (B / (1 - ρ)) * ∫ x, |w x| ∂ν) := by
  have hpos_pow : ∀ n w, (∀ x, 0 ≤ w x) → ∀ x, 0 ≤ ((L ^ n) w) x := by
    intro n; induction n with
    | zero => intro _ hw x; exact hw x
    | succ n ih => intro w hw x; rw [pow_succ', clm_mul_apply]; exact hpos _ (ih w hw) x
  have hL1_pow : ∀ n w, ∫ x, |((L ^ n) w) x| ∂ν ≤ ∫ x, |w x| ∂ν := by
    intro n w
    have hlip : LipschitzWith 1 (abs : ℝ → ℝ) := LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
      exact abs_abs_sub_abs_le_abs_sub x y
    let aw : BV01 := ⟨fun x ↦ |w x|, hlip.comp_boundedVariationOn w.boundedVariationOn⟩
    have hpt : ∀ x, |((L ^ n) w) x| ≤ ((L ^ n) aw) x := fun x ↦ by
      have hp1 := hpos_pow n (aw - w) (fun y ↦ by
        change 0 ≤ |w y| - w y; linarith [le_abs_self (w y)]) x
      have hp2 := hpos_pow n (aw + w) (fun y ↦ by
        change 0 ≤ |w y| + w y; linarith [neg_le_abs (w y)]) x
      rw [map_sub, BoundedVariationFun.sub_apply] at hp1
      rw [map_add, BoundedVariationFun.add_apply] at hp2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    calc ∫ x, |((L ^ n) w) x| ∂ν ≤ ∫ x, ((L ^ n) aw) x ∂ν :=
          integral_mono (integrable_boundedVariationFun ((L ^ n) w)).norm
            (integrable_boundedVariationFun ((L ^ n) aw)) hpt
      _ = ∫ x, |w x| ∂ν := bv_pow_cons L hcons n aw
  refine ⟨hpos_pow, fun k hk ↦ ?_⟩
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction k' with
  | zero =>
    intro w; rw [zero_add, one_mul, pow_one]
    have hBdiv : B ≤ B / (1 - ρ) := (le_div_iff₀ (by linarith)).mpr (by nlinarith)
    have hIabs : 0 ≤ ∫ x : Ico01, |w x| ∂ν := integral_nonneg fun x ↦ abs_nonneg (w x)
    linarith [hLY w, mul_le_mul_of_nonneg_right hBdiv hIabs]
  | succ k' ih =>
    intro w
    rw [show (k' + 1 + 1) * m = m + (k' + 1) * m by ring, pow_add, clm_mul_apply, pow_succ']
    have hcoeff : ρ * (B / (1 - ρ)) + B = B / (1 - ρ) := by
      field_simp [(show (1 : ℝ) - ρ ≠ 0 by linarith)]; ring
    calc ((L ^ m) ((L ^ ((k' + 1) * m)) w)).variation
        ≤ ρ * ((L ^ ((k' + 1) * m)) w).variation +
            B * ∫ x, |((L ^ ((k' + 1) * m)) w) x| ∂ν := hLY _
      _ ≤ ρ * (ρ ^ (k' + 1) * w.variation + B / (1 - ρ) * ∫ x, |w x| ∂ν) +
            B * ∫ x, |w x| ∂ν :=
          add_le_add (mul_le_mul_of_nonneg_left (ih w) hρ0)
            (mul_le_mul_of_nonneg_left (hL1_pow ((k' + 1) * m) w) hB0)
      _ = ρ * ρ ^ (k' + 1) * w.variation +
            (ρ * (B / (1 - ρ)) + B) * ∫ x, |w x| ∂ν := by ring
      _ = ρ * ρ ^ (k' + 1) * w.variation + B / (1 - ρ) * ∫ x, |w x| ∂ν := by rw [hcoeff]

private lemma bv_cone_diameter_of_covering {ν : Measure Ico01} [IsProbabilityMeasure ν]
    (hν_atom : ∀ y : Ico01, ν {y} = 0) (L : BV01 →L[ℝ] BV01)
    (hpos : ∀ w, (∀ x, 0 ≤ w x) → ∀ x, 0 ≤ L w x)
    (hcons : ∀ w, ∫ x, L w x ∂ν = ∫ x, w x ∂ν)
    {m : ℕ} (hm1 : 1 ≤ m) {ρ B : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hB0 : 0 ≤ B)
    (hLY_step : ∀ w, ((L ^ m) w).variation ≤ ρ * w.variation + B * ∫ x, |w x| ∂ν)
    (hcov : ∀ (K : ℕ), 1 ≤ K → ∀ (a b : Fin K → ℝ),
      (∀ j, 0 ≤ a j ∧ a j < b j ∧ b j ≤ 1) → ∀ m' : ℕ, 1 ≤ m' →
      ∃ N ≥ 1, m' ∣ N ∧ ∃ c₀ > 0, ∀ (j : Fin K) (w : BV01), (∀ x, 0 ≤ w x) →
        (∀ y : Ico01, y.val ∈ Set.Ioo (a j) (b j) → (1 : ℝ) / 4 ≤ w y) →
        ∀ x, c₀ ≤ ((L ^ N) w) x) :
    ∃ (N : ℕ) (a c₀ Δ : ℝ), 1 ≤ N ∧ 2 ≤ a ∧ 0 < c₀ ∧ 0 ≤ Δ ∧
      (∀ w ∈ bvCone ν a, (L ^ N) w ∈ bvCone ν a) ∧
      (∀ w ∈ bvCone ν a, w ≠ 0 → ∀ x, c₀ * ∫ y, w y ∂ν ≤ ((L ^ N) w) x) ∧
      (∀ u ∈ bvCone ν a, u ≠ 0 → ∀ v ∈ bvCone ν a, v ≠ 0 →
        ∃ p q : ℝ, 0 < p ∧ p ≤ q ∧ q / p ≤ Real.exp Δ ∧
          (L ^ N) v - p • (L ^ N) u ∈ bvCone ν a ∧
          q • (L ^ N) u - (L ^ N) v ∈ bvCone ν a) := by
  obtain ⟨hpos_pow, hLY_iter⟩ := bv_iterated_lasota_yorke L hpos hcons hρ0 hρ1 hB0 hLY_step
  set a : ℝ := 4 * B / (1 - ρ) + 2
  have ha_ge2 : 2 ≤ a := by
    linarith [div_nonneg (show 0 ≤ 4 * B by linarith) (show 0 ≤ 1 - ρ by linarith)]
  have hBa : B / (1 - ρ) ≤ a / 4 := by
    dsimp only [a]; linarith [show (4 * B / (1 - ρ) + 2) / 4 = B / (1 - ρ) + 1 / 2 by ring]
  obtain ⟨k₀', hk₀'⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 4 by norm_num) hρ1
  set k₀ : ℕ := max k₀' 1; have hk₀_pos : 1 ≤ k₀ := le_max_right _ _
  have hρk₀ : ρ ^ k₀ ≤ 1 / 4 :=
    (pow_le_pow_of_le_one hρ0 hρ1.le (le_max_left _ _)).trans hk₀'.le
  set K : ℕ := Nat.ceil (2 * a) + 1; have hK1 : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
  have hKa : a ≤ (K : ℝ) / 2 := by
    have := Nat.le_ceil (2 * a); simp only [K, Nat.cast_add, Nat.cast_one]; linarith
  obtain ⟨t, ht0, htK, ht_mono, ht_meas⟩ := exists_nu_equipartition hν_atom hK1
  obtain ⟨N, hN1, ⟨qN, hNq⟩, c₀, hc₀_pos, hcovN⟩ := hcov K hK1
    (fun j ↦ t j.castSucc) (fun j ↦ t j.succ) ht_mono (k₀ * m) (Nat.mul_pos hk₀_pos hm1)
  have hqN_pos : 1 ≤ qN := by
    by_contra h0; push Not at h0; rw [Nat.lt_one_iff.mp h0, mul_zero] at hNq; omega
  set T := L ^ N; set C_a := bvCone ν a
  have hT_var : ∀ w ∈ C_a, (T w).variation ≤ (a / 2) * ∫ x, w x ∂ν := fun w hw ↦ by
    have hqk : k₀ ≤ qN * k₀ := Nat.le_mul_of_pos_left k₀ hqN_pos
    have hρqk : ρ ^ (qN * k₀) ≤ 1 / 4 := (pow_le_pow_of_le_one hρ0 hρ1.le hqk).trans hρk₀
    have habs : ∫ x, |w x| ∂ν = ∫ x, w x ∂ν :=
      integral_congr_ae (ae_of_all _ fun x ↦ abs_of_nonneg (hw.1 x))
    have hLY_N := hLY_iter (qN * k₀) (hk₀_pos.trans hqk) w
    rw [show (qN * k₀) * m = N by rw [hNq]; ring, habs] at hLY_N
    have h1 := (mul_le_mul_of_nonneg_right hρqk w.variation_nonneg).trans
      (mul_le_mul_of_nonneg_left hw.2 (by norm_num))
    have h2 := mul_le_mul_of_nonneg_right hBa (integral_bv_nonneg ν hw.1)
    change ((L ^ N) w).variation ≤ (a / 2) * ∫ x, w x ∂ν; linarith
  have hT_maps : ∀ w ∈ C_a, T w ∈ C_a := fun w hw ↦
    ⟨hpos_pow N w hw.1,
      by rw [bv_pow_cons L hcons]; nlinarith [hT_var w hw, integral_bv_nonneg ν hw.1]⟩
  have hT_lo : ∀ w ∈ C_a, w ≠ 0 → ∀ x, c₀ * ∫ y, w y ∂ν ≤ (T w) x := by
    intro w hw hw0 x
    set Iw := ∫ y, w y ∂ν; have hIw : 0 < Iw := bvCone_integral_pos hw hw0
    have hw'C : Iw⁻¹ • w ∈ C_a := (isConvexCone_bvCone ν a).smul_mem (inv_nonneg.mpr hIw.le) hw
    have hw'int : ∫ y, (Iw⁻¹ • w) y ∂ν = 1 := by
      rw [← bvIntegralCLM_apply, map_smul, smul_eq_mul, bvIntegralCLM_apply,
        inv_mul_cancel₀ hIw.ne']
    obtain ⟨j, hj⟩ := exists_interval_ge_quarter hK1 hKa t ht0 htK ht_mono ht_meas hw'C hw'int
    have hcov_w' := hcovN j (Iw⁻¹ • w) hw'C.1 hj x
    rw [map_smul, BoundedVariationFun.smul_apply, smul_eq_mul] at hcov_w'
    have := mul_le_mul_of_nonneg_left hcov_w' hIw.le
    rwa [← mul_assoc, mul_inv_cancel₀ hIw.ne', one_mul, mul_comm] at this
  set M : ℝ := a / 2 + 1; have hMpos : 0 < M := by dsimp only [M]; linarith
  have hT_hi : ∀ w ∈ C_a, ∀ x, (T w) x ≤ M * ∫ y, w y ∂ν := fun w hw x ↦ by
    have habs : ∫ y, |(T w) y| ∂ν = ∫ y, w y ∂ν := by
      rw [integral_congr_ae (ae_of_all _ fun y ↦ abs_of_nonneg (hpos_pow N w hw.1 y)),
        bv_pow_cons L hcons]
    have hsup := supNorm_le_variation_add_integral_abs (ν := ν) (T w); rw [habs] at hsup
    have hpt : (T w) x ≤ (T w).supNorm :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (T w).norm_apply_le_supNorm x)
    dsimp only [M]; linarith [hT_var w hw]
  set ε₀ : ℝ := min (1 / 3) (c₀ / M)
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (div_pos hc₀_pos hMpos)
  have hε₀_13 : ε₀ ≤ 1 / 3 := min_le_left _ _
  have hT_sub : ∀ u ∈ C_a, u ≠ 0 → ∀ v ∈ C_a, v ≠ 0 →
      T v - (ε₀ * ((∫ y, v y ∂ν) / (∫ y, u y ∂ν))) • T u ∈ C_a := by
    intro u hu hu0 v hv hv0
    set Iu := ∫ y, u y ∂ν; set Iv := ∫ y, v y ∂ν
    have hIu : 0 < Iu := bvCone_integral_pos hu hu0
    have hIv : 0 < Iv := bvCone_integral_pos hv hv0
    set α₀ := ε₀ * (Iv / Iu); have hα₀_pos : 0 < α₀ := mul_pos hε₀_pos (div_pos hIv hIu)
    refine ⟨fun x ↦ ?_, ?_⟩
    · rw [BoundedVariationFun.sub_apply, BoundedVariationFun.smul_apply, smul_eq_mul, sub_nonneg]
      have h1 := mul_le_mul_of_nonneg_left (hT_hi u hu x) hα₀_pos.le
      have h2 : α₀ * (M * Iu) = (ε₀ * M) * Iv := by dsimp only [α₀]; field_simp [hIu.ne']
      exact h1.trans (h2.trans_le
        ((mul_le_mul_of_nonneg_right ((le_div_iff₀ hMpos).mp (min_le_right _ _)) hIv.le).trans
          (hT_lo v hv hv0 x)))
    · have hint : ∫ y, (T v - α₀ • T u) y ∂ν = (1 - ε₀) * Iv := by
        rw [← bvIntegralCLM_apply, map_sub, map_smul, smul_eq_mul, bvIntegralCLM_apply,
          bvIntegralCLM_apply, bv_pow_cons L hcons, bv_pow_cons L hcons]
        change Iv - α₀ * Iu = (1 - ε₀) * Iv; dsimp only [α₀]; field_simp [hIu.ne']
      rw [hint]
      have hvar_sub : (T v - α₀ • T u).variation ≤ (T v).variation + α₀ * (T u).variation := by
        rw [sub_eq_add_neg]; refine (BoundedVariationFun.variation_add_le _ _).trans ?_
        rw [BoundedVariationFun.variation_neg, BoundedVariationFun.variation_smul,
          Real.norm_of_nonneg hα₀_pos.le]
      have h2 := mul_le_mul_of_nonneg_left (show (T u).variation ≤ a / 2 * Iu from hT_var u hu)
        hα₀_pos.le
      have h3 : α₀ * (a / 2 * Iu) = (a / 2) * ε₀ * Iv := by dsimp only [α₀]; field_simp [hIu.ne']
      have h4 := mul_le_mul_of_nonneg_right (show (a / 2) * (1 + ε₀) ≤ a * (1 - ε₀) by nlinarith)
        hIv.le
      have hv_var : (T v).variation ≤ a / 2 * Iv := hT_var v hv; linarith
  set Δ : ℝ := 2 * Real.log (1 / ε₀)
  have hΔ_nn : 0 ≤ Δ := by
    have := Real.log_pos ((one_lt_div hε₀_pos).mpr (show ε₀ < 1 by linarith))
    dsimp only [Δ]; linarith
  have hexpΔ : Real.exp Δ = (1 / ε₀) ^ 2 := by
    dsimp only [Δ]
    rw [show 2 * Real.log (1 / ε₀) = Real.log ((1 / ε₀) ^ 2) by rw [Real.log_pow]; ring,
      Real.exp_log (by positivity)]
  refine ⟨N, a, c₀, Δ, hN1, ha_ge2, hc₀_pos, hΔ_nn, hT_maps, hT_lo, ?_⟩
  intro u hu hu0 v hv hv0
  set Iu := ∫ y, u y ∂ν; set Iv := ∫ y, v y ∂ν
  have hIu : 0 < Iu := bvCone_integral_pos hu hu0
  have hIv : 0 < Iv := bvCone_integral_pos hv hv0
  refine ⟨ε₀ * (Iv / Iu), ε₀⁻¹ * (Iv / Iu), mul_pos hε₀_pos (div_pos hIv hIu),
    mul_le_mul_of_nonneg_right (by rw [← one_div, le_div_iff₀ hε₀_pos]; nlinarith)
      (div_nonneg hIv.le hIu.le),
    by rw [hexpΔ]; field_simp [hε₀_pos.ne', hIu.ne', hIv.ne']; exact le_rfl,
    hT_sub u hu hu0 v hv hv0, ?_⟩
  have hsmul := (isConvexCone_bvCone ν a).smul_mem
    (mul_nonneg (inv_nonneg.mpr hε₀_pos.le) (div_nonneg hIv.le hIu.le)) (hT_sub v hv hv0 u hu hu0)
  have heq : (ε₀⁻¹ * (Iv / Iu)) • (T u - (ε₀ * (Iu / Iv)) • T v) =
      (ε₀⁻¹ * (Iv / Iu)) • T u - T v := by
    rw [smul_sub, smul_smul, show ε₀⁻¹ * (Iv / Iu) * (ε₀ * (Iu / Iv)) = 1 by
      field_simp [hε₀_pos.ne', hIu.ne', hIv.ne'], one_smul]
  rwa [heq] at hsmul

private lemma bv_cone_contraction_of_diameter {ν : Measure Ico01} [IsProbabilityMeasure ν]
    (T : BV01 →L[ℝ] BV01) {a Δ : ℝ} (ha : 2 ≤ a) (hΔ : 0 ≤ Δ)
    (hcons : ∀ w, ∫ x, T w x ∂ν = ∫ x, w x ∂ν)
    (hmaps : ∀ w ∈ bvCone ν a, T w ∈ bvCone ν a)
    (hdiam : ∀ u ∈ bvCone ν a, u ≠ 0 → ∀ v ∈ bvCone ν a, v ≠ 0 →
      ∃ p q : ℝ, 0 < p ∧ p ≤ q ∧ q / p ≤ Real.exp Δ ∧
        T v - p • T u ∈ bvCone ν a ∧ q • T u - T v ∈ bvCone ν a) :
    let Λ := Real.tanh (Δ / 4); let C₁ := (4 * a + 1) * Real.exp Δ * Δ
    (∀ k u, u ∈ bvCone ν a → ∫ y, u y ∂ν = 1 → ∀ v, v ∈ bvCone ν a → ∫ y, v y ∂ν = 1 →
        ‖(T ^ (k + 1)) v - (T ^ (k + 1)) u‖ ≤ C₁ * Λ ^ k) ∧
    (∀ k w, ∫ y, w y ∂ν = 0 → ‖(T ^ (k + 1)) w‖ ≤ C₁ * Λ ^ k * ‖w‖) := by
  intro Λ C₁
  have hC := isConvexCone_bvCone ν a; have hΛ := tanh_div_four_mem_Ico hΔ
  have hT_ne : ∀ k w, w ∈ bvCone ν a → w ≠ 0 → (T ^ k) w ≠ 0 := by
    intro k w hw hw0 h0; have hIw := bvCone_integral_pos hw hw0
    have := bv_pow_cons T hcons k w; rw [h0] at this; simp at this; linarith
  have hdist : ∀ k u, u ∈ bvCone ν a → u ≠ 0 → ∀ v, v ∈ bvCone ν a → v ≠ 0 →
      AreConeComparable (bvCone ν a) ((T ^ (k + 1)) u) ((T ^ (k + 1)) v) ∧
        coneHilbertDist (bvCone ν a) ((T ^ (k + 1)) u) ((T ^ (k + 1)) v) ≤ Λ ^ k * Δ := by
    intro k; induction k with
    | zero =>
      intro u hu hu0 v hv hv0
      obtain ⟨p, q, hp0, hpq, hqp, hpC, hqC⟩ := hdiam u hu hu0 v hv hv0
      refine ⟨⟨p, q, hp0, hpq, by simpa using hpC, by simpa using hqC⟩, ?_⟩
      rw [pow_zero, one_mul, pow_one]
      exact (hilbertProjDist_le_log_div hC (hmaps u hu) (hT_ne 1 u hu hu0) hp0 hpq hpC hqC).trans
        ((Real.log_le_log (div_pos (hp0.trans_le hpq) hp0) hqp).trans_eq (Real.log_exp Δ))
    | succ k ih =>
      intro u hu hu0 v hv hv0
      obtain ⟨hcomp_k, hdist_k⟩ := ih u hu hu0 v hv hv0
      have huk := bv_pow_maps T hmaps (k + 1) hu; have hvk := bv_pow_maps T hmaps (k + 1) hv
      have huk0 := hT_ne (k + 1) u hu hu0; have hvk0 := hT_ne (k + 1) v hv hv0
      obtain ⟨p, q, hp0, hpq, _, hpC, hqC⟩ := hdiam _ huk huk0 _ hvk hvk0
      have heq1 : (T ^ (k + 2)) u = T ((T ^ (k + 1)) u) := by rw [pow_succ', clm_mul_apply]
      have heq2 : (T ^ (k + 2)) v = T ((T ^ (k + 1)) v) := by rw [pow_succ', clm_mul_apply]
      refine ⟨⟨p, q, hp0, hpq, by rw [heq1, heq2]; exact hpC, by rw [heq1, heq2]; exact hqC⟩, ?_⟩
      calc coneHilbertDist (bvCone ν a) ((T ^ (k + 2)) u) ((T ^ (k + 2)) v)
          = coneHilbertDist (bvCone ν a) (T ((T ^ (k + 1)) u)) (T ((T ^ (k + 1)) v)) := by
              rw [heq1, heq2]
        _ ≤ Λ * coneHilbertDist (bvCone ν a) ((T ^ (k + 1)) u) ((T ^ (k + 1)) v) :=
            hilbertProjDist_map_le hC T.toLinearMap hmaps hΔ hdiam huk hvk huk0 hvk0 hcomp_k
        _ ≤ Λ * (Λ ^ k * Δ) := mul_le_mul_of_nonneg_left hdist_k hΛ.1
        _ = Λ ^ (k + 1) * Δ := by rw [pow_succ', mul_assoc]
  have hnorm_cone : ∀ k u, u ∈ bvCone ν a → ∫ y, u y ∂ν = 1 →
      ∀ v, v ∈ bvCone ν a → ∫ y, v y ∂ν = 1 →
        ‖(T ^ (k + 1)) v - (T ^ (k + 1)) u‖ ≤ C₁ * Λ ^ k := by
    intro k u hu hνu v hv hνv
    have hu0 : u ≠ 0 := fun h ↦ by rw [h] at hνu; simp at hνu
    have hv0 : v ≠ 0 := fun h ↦ by rw [h] at hνv; simp at hνv
    obtain ⟨hcomp, hd_le⟩ := hdist k u hu hu0 v hv hv0
    have hnorm := bvCone_norm_sub_le (by linarith) (bv_pow_maps T hmaps (k + 1) hu)
      (by rw [bv_pow_cons T hcons, hνu]) (by rw [bv_pow_cons T hcons, hνv]) hcomp
    set d := coneHilbertDist (bvCone ν a) ((T ^ (k + 1)) u) ((T ^ (k + 1)) v)
    have hd_nn : 0 ≤ d := coneHilbertDist_nonneg hC (bv_pow_maps T hmaps (k + 1) hu)
      (hT_ne (k + 1) u hu hu0) hcomp
    have hd_Δ : d ≤ Δ := hd_le.trans (mul_le_of_le_one_left hΔ (pow_le_one₀ hΛ.1 hΛ.2.le))
    have hexp : Real.exp d - 1 ≤ Real.exp Δ * d := by
      have h2 : Real.exp d - 1 = Real.exp d * (1 - Real.exp (-d)) := by
        rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [h2]; exact (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-d)])
        (Real.exp_pos d).le).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hd_Δ) hd_nn)
    calc ‖(T ^ (k + 1)) v - (T ^ (k + 1)) u‖ ≤ (4 * a + 1) * (Real.exp d - 1) := hnorm
      _ ≤ (4 * a + 1) * (Real.exp Δ * (Λ ^ k * Δ)) :=
          mul_le_mul_of_nonneg_left
            (hexp.trans (mul_le_mul_of_nonneg_left hd_le (Real.exp_pos Δ).le)) (by linarith)
      _ = C₁ * Λ ^ k := by dsimp only [C₁]; ring
  refine ⟨hnorm_cone, fun k w hw0 ↦ ?_⟩
  by_cases hwn : w = 0
  · rw [hwn, map_zero, norm_zero, mul_zero]
  set S : ℝ := ‖w‖; have hSpos : 0 < S := norm_pos_iff.mpr hwn
  let cS : BV01 := BoundedVariationFun.const S
  let w₁ : BV01 := S⁻¹ • (w + cS); let w₂ : BV01 := BoundedVariationFun.const 1
  have hadd_int : ∫ y, (w + cS) y ∂ν = S := by
    rw [← bvIntegralCLM_apply, map_add, bvIntegralCLM_apply, bvIntegralCLM_apply, hw0, zero_add,
      integral_bv_const]
  have hw₁C : w₁ ∈ bvCone ν a := hC.smul_mem (inv_nonneg.mpr hSpos.le) ⟨fun x ↦ by
    rw [BoundedVariationFun.add_apply, BoundedVariationFun.const_apply]
    have := w.norm_apply_le_norm x; rw [Real.norm_eq_abs] at this; linarith [neg_le_abs (w x)], by
    rw [hadd_int]
    have hvar : (w + cS).variation ≤ S := (BoundedVariationFun.variation_add_le _ _).trans
      (by rw [BoundedVariationFun.variation_const, add_zero]; exact w.variation_le_norm)
    nlinarith⟩
  have hw₂C : w₂ ∈ bvCone ν a :=
    ⟨fun _ ↦ zero_le_one, by rw [BoundedVariationFun.variation_const, integral_bv_const]; linarith⟩
  have hνw₁ : ∫ y, w₁ y ∂ν = 1 := by
    rw [← bvIntegralCLM_apply, map_smul, smul_eq_mul, bvIntegralCLM_apply, hadd_int,
      inv_mul_cancel₀ hSpos.ne']
  rw [show w = S • (w₁ - w₂) by
    ext x; simp only [w₁, w₂, cS, BoundedVariationFun.smul_apply, BoundedVariationFun.sub_apply,
      BoundedVariationFun.add_apply, BoundedVariationFun.const_apply, smul_eq_mul]
    field_simp [hSpos.ne']; ring, map_smul, map_sub, norm_smul, Real.norm_of_nonneg hSpos.le]
  calc S * ‖(T ^ (k + 1)) w₁ - (T ^ (k + 1)) w₂‖ ≤ S * (C₁ * Λ ^ k) :=
        mul_le_mul_of_nonneg_left
          (hnorm_cone k w₂ hw₂C (integral_bv_const ν 1) w₁ hw₁C hνw₁) hSpos.le
    _ = C₁ * Λ ^ k * S := by ring

private lemma bv_spectral_gap_from_power_decay {ν : Measure Ico01} [IsProbabilityMeasure ν]
    (L : BV01 →L[ℝ] BV01) {h : BV01} {N : ℕ} {C₁ Λ : ℝ}
    (hN : 1 ≤ N) (hΛ0 : 0 ≤ Λ) (hΛ1 : Λ < 1)
    (hcons : ∀ w, ∫ x, L w x ∂ν = ∫ x, w x ∂ν)
    (hLh : L h = h) (hνh : ∫ x, h x ∂ν = 1)
    (hmean : ∀ k w, ∫ y, w y ∂ν = 0 →
      ‖((L ^ N) ^ (k + 1)) w‖ ≤ C₁ * Λ ^ k * ‖w‖) :
    ∃ C > 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ n : ℕ, ‖(spectralRemainder L h (bvIntegralCLM ν)) ^ n‖ ≤ C * θ ^ n := by
  set U := spectralRemainder L h (bvIntegralCLM ν)
  have hνL : (bvIntegralCLM ν).comp L = bvIntegralCLM ν := by ext w; exact hcons w
  set Λ' : ℝ := max Λ (1 / 2)
  have hΛ'_pos : 0 < Λ' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hΛ'_lt1 : Λ' < 1 := max_lt hΛ1 (by norm_num)
  set θ : ℝ := Λ' ^ ((1 : ℝ) / N); have hNpos : (0 : ℝ) < N := by positivity
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos hΛ'_pos _
  have hθ_lt1 : θ < 1 := Real.rpow_lt_one hΛ'_pos.le hΛ'_lt1 (by positivity)
  have hθN : θ ^ N = Λ' := by
    dsimp only [θ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hΛ'_pos.le,
      one_div_mul_cancel hNpos.ne', Real.rpow_one]
  set MN : ℝ := (max 1 ‖L‖) ^ N
  have hpow : ∀ n : ℕ, ‖L ^ n‖ ≤ ‖L‖ ^ n := fun n ↦ by
    induction n with
    | zero => rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
    | succ n ih =>
      rw [pow_succ, pow_succ]; exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right ih (norm_nonneg L))
  have hLr_le : ∀ r < N, ‖L ^ r‖ ≤ MN := fun r hr ↦
    (hpow r).trans ((pow_le_pow_left₀ (norm_nonneg L) (le_max_right 1 ‖L‖) r).trans
      (pow_le_pow_right₀ (le_max_left 1 ‖L‖) hr.le))
  set C₀ : ℝ := (max 1 C₁) * MN * (1 + ‖h‖) * (θ ^ (2 * N))⁻¹
  set C : ℝ := C₀ + 1; have hC₀_nn : 0 ≤ C₀ := by positivity
  have hC_pos : 0 < C := by linarith
  refine ⟨C, hC_pos, θ, ⟨hθ_pos, hθ_lt1⟩, fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero, pow_zero, mul_one]; exact ContinuousLinearMap.norm_id_le.trans (by linarith)
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC_pos.le (pow_nonneg hθ_pos.le n))
    fun g ↦ ?_
  set g₀ := g - (∫ y, g y ∂ν) • h
  have hUn : (U ^ n) g = (L ^ n) g₀ := by
    rw [spectralRemainder_pow hLh hνh hνL hn]
    change (L ^ n) g - (∫ y, g y ∂ν) • h = (L ^ n) (g - (∫ y, g y ∂ν) • h)
    rw [map_sub, map_smul, bv_pow_fix L hLh n]
  have hg₀_mean : ∫ y, g₀ y ∂ν = 0 := by
    rw [← bvIntegralCLM_apply, map_sub, map_smul, smul_eq_mul, bvIntegralCLM_apply,
      bvIntegralCLM_apply, hνh, mul_one, sub_self]
  have hg₀_norm : ‖g₀‖ ≤ (1 + ‖h‖) * ‖g‖ := by
    have hint_le : |∫ y, g y ∂ν| ≤ ‖g‖ := by
      simpa only [bvIntegralCLM_apply, Real.norm_eq_abs, one_mul] using
        ((bvIntegralCLM ν).le_opNorm g).trans
          (mul_le_mul_of_nonneg_right (norm_bvIntegralCLM_le_one ν) (norm_nonneg g))
    calc ‖g - (∫ y, g y ∂ν) • h‖ ≤ ‖g‖ + |∫ y, g y ∂ν| * ‖h‖ := by
          simpa only [norm_smul, Real.norm_eq_abs] using norm_sub_le g ((∫ y, g y ∂ν) • h)
      _ ≤ (1 + ‖h‖) * ‖g‖ := by nlinarith [norm_nonneg h]
  have hLr_g₀ : ∀ r < N, ‖(L ^ r) g₀‖ ≤ MN * ((1 + ‖h‖) * ‖g‖) := fun r hr ↦
    ((L ^ r).le_opNorm g₀).trans
      (mul_le_mul (hLr_le r hr) hg₀_norm (norm_nonneg g₀) (by positivity))
  have hC₀le : C₀ * θ ^ n * ‖g‖ ≤ C * θ ^ n * ‖g‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hθ_pos.le n))
      (norm_nonneg g)
  have hθ2N_pos : 0 < θ ^ (2 * N) := pow_pos hθ_pos _
  set k := n / N; set r := n % N
  have hr_lt : r < N := Nat.mod_lt n (by omega)
  have hn_eq : n = N * k + r := (Nat.div_add_mod n N).symm
  rw [hUn]
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  · have hn_lt : n < N := by rw [hn_eq, hk0, mul_zero, zero_add]; exact hr_lt
    have hinv : 1 ≤ (θ ^ (2 * N))⁻¹ * θ ^ n := by
      rw [← div_eq_inv_mul]
      exact (one_le_div hθ2N_pos).mpr (pow_le_pow_of_le_one hθ_pos.le hθ_lt1.le (by omega))
    have hmul := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le (le_max_left 1 C₁) hinv)
      (show 0 ≤ MN * ((1 + ‖h‖) * ‖g‖) by positivity)
    exact ((hLr_g₀ n hn_lt).trans (by dsimp only [C₀]; linarith)).trans hC₀le
  · obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le' hk_pos; have hk'_eq : k = k' + 1 := hk'
    have hΛ_pow : Λ ^ k' ≤ (θ ^ (2 * N))⁻¹ * θ ^ n := by
      have h1 : Λ ^ k' ≤ θ ^ (N * k') := by
        rw [pow_mul, hθN]; exact pow_le_pow_left₀ hΛ0 (le_max_left _ _) k'
      have h2 : θ ^ (N * k') * θ ^ (2 * N) ≤ θ ^ n := by
        rw [← pow_add]
        exact pow_le_pow_of_le_one hθ_pos.le hθ_lt1.le (by rw [hn_eq, hk'_eq]; nlinarith)
      exact h1.trans ((le_inv_mul_iff₀ hθ2N_pos).mpr (by rw [mul_comm]; exact h2))
    rw [show (L ^ n) g₀ = ((L ^ N) ^ (k' + 1)) ((L ^ r) g₀) by
      rw [hn_eq, hk'_eq, pow_add, clm_mul_apply, ← pow_mul]]
    have h1 := hmean k' ((L ^ r) g₀) (by rw [bv_pow_cons L hcons, hg₀_mean])
    have hb' := mul_le_mul
      (mul_le_mul (le_max_right 1 C₁) hΛ_pow (pow_nonneg hΛ0 _) (by positivity))
      (hLr_g₀ r hr_lt) (norm_nonneg _) (by positivity)
    exact (h1.trans (by dsimp only [C₀]; linarith)).trans hC₀le

/-- **Liverani's BV Cone Spectral Gap Theorem**: let `L` be a bounded positive `ν`-preserving
linear operator on `BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ` for a non-atomic probability
measure `ν`, satisfying a Lasota–Yorke inequality and a uniform covering lower bound on finite
collections of open subintervals of `[0, 1)`. Then there exists a unique invariant BV density
`h` (`L h = h`, `∫ h dν = 1`), uniformly bounded below by a positive constant `c > 0`, and the
spectral remainder `spectralRemainder L h (bvIntegralCLM ν)` decays geometrically in operator
norm. -/
theorem existsUnique_bv_eigenfunction_and_spectral_gap
    {ν : Measure (Set.Ico (0 : ℝ) 1)} [IsProbabilityMeasure ν]
    (hν_atom : ∀ y : Set.Ico (0 : ℝ) 1, ν {y} = 0)
    (L : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ →L[ℝ]
      BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ)
    (hpos : ∀ w, (∀ x, 0 ≤ w x) → ∀ x, 0 ≤ L w x)
    (hcons : ∀ w, ∫ x, L w x ∂ν = ∫ x, w x ∂ν)
    (hLY : ∃ m ≥ 1, ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∃ B ≥ 0,
      ∀ w, ((L ^ m) w).variation ≤ ρ * w.variation + B * ∫ x, |w x| ∂ν)
    (hcov : ∀ (K : ℕ), 1 ≤ K → ∀ (a b : Fin K → ℝ),
      (∀ j, 0 ≤ a j ∧ a j < b j ∧ b j ≤ 1) → ∀ m : ℕ, 1 ≤ m →
      ∃ N ≥ 1, m ∣ N ∧ ∃ c₀ > 0, ∀ (j : Fin K)
        (w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ), (∀ x, 0 ≤ w x) →
        (∀ y : Set.Ico (0 : ℝ) 1, y.val ∈ Set.Ioo (a j) (b j) → (1 : ℝ) / 4 ≤ w y) →
        ∀ x, c₀ ≤ ((L ^ N) w) x) :
    ∃ h : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ,
      L h = h ∧ (∫ x, h x ∂ν = 1) ∧ (∀ x, 0 ≤ h x) ∧
      (∀ h', L h' = h' → ∫ x, h' x ∂ν = 1 → h' = h) ∧ (∃ c > 0, ∀ x, c ≤ h x) ∧
      (∃ C > 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ n : ℕ, ‖(spectralRemainder L h (bvIntegralCLM ν)) ^ n‖ ≤ C * θ ^ n) := by
  obtain ⟨m, hm1, ρ, ⟨hρ0, hρ1⟩, B, hB0, hLY_step⟩ := hLY
  obtain ⟨N, a, c₀, Δ, hN1, ha_ge2, hc₀_pos, hΔ_nn, hT_maps, hT_lo, hdiam⟩ :=
    bv_cone_diameter_of_covering hν_atom L hpos hcons hm1 hρ0 hρ1 hB0 hLY_step hcov
  set T := L ^ N; set C_a := bvCone ν a
  have hT_cons : ∀ w, ∫ x, T w x ∂ν = ∫ x, w x ∂ν := bv_pow_cons L hcons N
  obtain ⟨hT_norm_cone, hT_mean_zero⟩ :=
    bv_cone_contraction_of_diameter T ha_ge2 hΔ_nn hT_cons hT_maps hdiam
  set Λ : ℝ := Real.tanh (Δ / 4); set C₁ : ℝ := (4 * a + 1) * Real.exp Δ * Δ
  have hΛ_mem : Λ ∈ Set.Ico (0 : ℝ) 1 := tanh_div_four_mem_Ico hΔ_nn
  have hC₁_nn : 0 ≤ C₁ := by positivity
  let u₀ : BV01 := BoundedVariationFun.const 1
  have hu₀C : u₀ ∈ C_a :=
    ⟨fun _ ↦ zero_le_one, by rw [BoundedVariationFun.variation_const, integral_bv_const]; linarith⟩
  have hνu₀ : ∫ y, u₀ y ∂ν = 1 := integral_bv_const ν 1
  have hcauchy : CauchySeq (fun k : ℕ ↦ (T ^ k) u₀) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    have ht0 : Tendsto (fun k : ℕ ↦ C₁ * Λ ^ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hΛ_mem.1 hΛ_mem.2).const_mul C₁
    obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp ht0 ε hε
    refine ⟨K₀ + 1, fun i hi j hj ↦ ?_⟩
    wlog hij : i ≤ j generalizing i j
    · rw [dist_comm]; exact this j hj i hi (le_of_not_ge hij)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i by omega)
    rw [dist_comm, dist_eq_norm, pow_add, clm_mul_apply]
    calc ‖(T ^ (i' + 1)) ((T ^ d) u₀) - (T ^ (i' + 1)) u₀‖ ≤ C₁ * Λ ^ i' :=
          hT_norm_cone i' u₀ hu₀C hνu₀ ((T ^ d) u₀) (bv_pow_maps T hT_maps d hu₀C)
            (by rw [bv_pow_cons T hT_cons, hνu₀])
      _ < ε := by
          have hlt := hK₀ i' (by omega)
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC₁_nn (pow_nonneg hΛ_mem.1 _))]
            at hlt
  obtain ⟨h, hh_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hTh : T h = h := tendsto_nhds_unique
    (by simpa only [Function.comp_def, pow_succ', clm_mul_apply] using
      (T.continuous.tendsto h).comp hh_tend) (hh_tend.comp (tendsto_add_atTop_nat 1))
  have hνh : ∫ x, h x ∂ν = 1 := by
    have h1 := ((bvIntegralCLM ν).continuous.tendsto h).comp hh_tend
    have hconst : (fun k : ℕ ↦ bvIntegralCLM ν ((T ^ k) u₀)) = fun _ ↦ 1 :=
      funext fun k ↦ by rw [bvIntegralCLM_apply, bv_pow_cons T hT_cons, hνu₀]
    rw [show (bvIntegralCLM ν ∘ fun k ↦ (T ^ k) u₀) = fun _ ↦ 1 from hconst] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hmean_zero_fix :
      ∀ w, ∫ x, w x ∂ν = 0 → (∀ k, (T ^ (k + 1)) w = w) → w = 0 := by
    intro w hw0 hfix
    have ht0 : Tendsto (fun k : ℕ ↦ C₁ * Λ ^ k * ‖w‖) atTop (𝓝 0) := by
      have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hΛ_mem.1 hΛ_mem.2
      simpa only [mul_zero, zero_mul] using (hpow.const_mul C₁).mul_const ‖w‖
    exact norm_eq_zero.mp (le_antisymm (ge_of_tendsto ht0 (Eventually.of_forall fun k ↦ by
      simpa only [hfix k] using hT_mean_zero k w hw0)) (norm_nonneg _))
  have hLh : L h = h := sub_eq_zero.mp (hmean_zero_fix (L h - h)
    (by rw [← bvIntegralCLM_apply, map_sub, bvIntegralCLM_apply, bvIntegralCLM_apply, hcons,
      sub_self]) fun k ↦ by
      have hcomm : (T ^ (k + 1)) (L h) = L ((T ^ (k + 1)) h) := by
        rw [show T ^ (k + 1) = L ^ (N * (k + 1)) by rw [← pow_mul],
          ← clm_mul_apply, ← clm_mul_apply, ← pow_succ, ← pow_succ']
      rw [map_sub, hcomm, bv_pow_fix T hTh])
  have huniq : ∀ h', L h' = h' → ∫ x, h' x ∂ν = 1 → h' = h := fun h' hLh' hνh' ↦
    sub_eq_zero.mp (hmean_zero_fix (h' - h)
      (by rw [← bvIntegralCLM_apply, map_sub, bvIntegralCLM_apply, bvIntegralCLM_apply, hνh',
        hνh, sub_self]) fun k ↦ by
        rw [map_sub, bv_pow_fix T hTh, show T ^ (k + 1) = L ^ (N * (k + 1)) by rw [← pow_mul],
          bv_pow_fix L hLh'])
  have hlo_h : ∀ x, c₀ ≤ h x := fun x ↦ by
    have hpt : Tendsto (fun k : ℕ ↦ ((T ^ (k + 1)) u₀) x) atTop (𝓝 (h x)) :=
      (((BoundedVariationFun.evalCLM x).continuous.tendsto h).comp hh_tend).comp
        (tendsto_add_atTop_nat 1)
    refine ge_of_tendsto hpt (Eventually.of_forall fun k ↦ ?_)
    rw [pow_succ', clm_mul_apply]
    have hνk : ∫ y, ((T ^ k) u₀) y ∂ν = 1 := by rw [bv_pow_cons T hT_cons, hνu₀]
    simpa only [hνk, mul_one] using hT_lo ((T ^ k) u₀) (bv_pow_maps T hT_maps k hu₀C)
      (fun h0 ↦ by rw [h0] at hνk; simp at hνk) x
  exact ⟨h, hLh, hνh, fun x ↦ hc₀_pos.le.trans (hlo_h x), huniq,
    ⟨c₀, hc₀_pos, hlo_h⟩, bv_spectral_gap_from_power_decay L hN1 hΛ_mem.1 hΛ_mem.2
      hcons hLh hνh hT_mean_zero⟩

end BVCones

/-! ### Part 5: Positive, Negative, and Active Witnesses -/

section Witnesses

example : IsConvexCone {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} ∧ ¬ IsConvexCone (univ : Set (ℝ × ℝ)) ∧
    ¬ AreConeComparable {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) :=
  ⟨⟨fun _ hc _ hu ↦ ⟨mul_nonneg hc hu.1, mul_nonneg hc hu.2⟩,
    fun _ hu _ hv ↦ ⟨add_nonneg hu.1 hv.1, add_nonneg hu.2 hv.2⟩,
    fun x hx hnx ↦ Prod.ext (le_antisymm (neg_nonneg.mp hnx.1) hx.1)
      (le_antisymm (neg_nonneg.mp hnx.2) hx.2)⟩,
   fun h ↦ one_ne_zero (congrArg Prod.fst
     (h.eq_zero_of_neg_mem (u := ((1 : ℝ), (0 : ℝ))) (mem_univ _) (mem_univ _))),
   by rintro ⟨a, _, ha0, _, haC, _⟩
      have := haC.1; simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul, mul_one] at this
      linarith⟩

example {ν : Measure (Set.Ico (0 : ℝ) 1)} [IsProbabilityMeasure ν]
    (hν_atom : ∀ y : Set.Ico (0 : ℝ) 1, ν {y} = 0)
    (hν_open : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      0 < (ν ((Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ) ⁻¹' Set.Ioo a b)).toReal) :
    let L := ContinuousLinearMap.smulRight (bvIntegralCLM ν)
      (BoundedVariationFun.const (α := Set.Ico (0 : ℝ) 1) (1 : ℝ))
    ∃ h : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ, L h = h ∧ (∫ x, h x ∂ν = 1) ∧
      (∀ x, 0 ≤ h x) ∧ (∀ h', L h' = h' → ∫ x, h' x ∂ν = 1 → h' = h) ∧
      (∃ c > 0, ∀ x, c ≤ h x) ∧ (∃ C > 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ n : ℕ, ‖(spectralRemainder L h (bvIntegralCLM ν)) ^ n‖ ≤ C * θ ^ n) := by
  intro L
  have hL_eq : ∀ w, L w = BoundedVariationFun.const (∫ y, w y ∂ν) := fun w ↦
    BoundedVariationFun.ext fun _ ↦ by change (∫ y, w y ∂ν) * 1 = ∫ y, w y ∂ν; ring
  have hL_pow : ∀ n : ℕ, 1 ≤ n → L ^ n = L := fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ih (by omega)]; ext w x; rw [clm_mul_apply, hL_eq, hL_eq, integral_bv_const]
  refine existsUnique_bv_eigenfunction_and_spectral_gap hν_atom L
    (fun w hw _ ↦ by rw [hL_eq, BoundedVariationFun.const_apply]; exact integral_bv_nonneg ν hw)
    (fun w ↦ by rw [hL_eq, integral_bv_const])
    ⟨1, le_rfl, 0, ⟨le_rfl, zero_lt_one⟩, 0, le_rfl, fun w ↦ by
      rw [pow_one, hL_eq, BoundedVariationFun.variation_const, zero_mul, zero_mul, add_zero]⟩
    (fun K hK a b hab m hm ↦ ?_)
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩
  set μmin := (Finset.univ : Finset (Fin K)).inf' hne
    (fun j ↦ (ν ((Subtype.val : Ico01 → ℝ) ⁻¹' Set.Ioo (a j) (b j))).toReal)
  have hμpos : 0 < μmin := (Finset.lt_inf'_iff hne).mpr fun j _ ↦
    hν_open (a j) (b j) (hab j).1 (hab j).2.1 (hab j).2.2
  refine ⟨m, hm, dvd_rfl, (1 / 4) * μmin, by positivity, fun j w hw hge _ ↦ ?_⟩
  rw [hL_pow m hm, hL_eq, BoundedVariationFun.const_apply]
  let S := (Subtype.val : Ico01 → ℝ) ⁻¹' Set.Ioo (a j) (b j)
  calc (1 / 4) * μmin ≤ (1 / 4) * (ν S).toReal :=
        mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ j)) (by norm_num)
    _ = ∫ _ in S, ((1 : ℝ) / 4) ∂ν := by rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
    _ ≤ ∫ y in S, w y ∂ν := setIntegral_mono_on (integrableOn_const (measure_ne_top ν _))
        (integrable_boundedVariationFun w).integrableOn
        (measurableSet_Ioo.preimage measurable_subtypeVal) fun y hy ↦ hge y hy
    _ ≤ ∫ y, w y ∂ν := setIntegral_le_integral (integrable_boundedVariationFun w) (ae_of_all _ hw)

end Witnesses

end PaperLib.Dynamics

end
