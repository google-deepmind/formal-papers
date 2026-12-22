/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.LipschitzFreeP.PMetricSpace
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.MetricTree

import PaperLib.Analysis.MetricGraph.RealTree
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sharp Quantitative Lipschitz Extension from Real Trees into `p`-Banach Spaces

This module proves a quantitative Lipschitz extension theorem from arbitrary subsets of a real tree
(`Metric.IsRealTree`) into any `p`-Banach space (`PaperLib.NormedSpace.IsPBanachSpace`,
`0 < p ≤ 1`), with explicit Lipschitz factor `(2727 / 400 : ℝ) * (9 : ℝ) ^ (1 / p - 1)`.

## Main results

* `PaperLib.Metric.IsRealTree.exists_lipschitz_extension_pBanach_sharp`: every `L`-Lipschitz map
  from `S ⊆ T` into a `p`-Banach space `X` (`0 < p ≤ 1`) extends to `F : T → X` agreeing with `f`
  on `S` with global Lipschitz constant `(2727 / 400 : ℝ) * (9 : ℝ) ^ (1 / p - 1) * L`.
* `PaperLib.Metric.IsRealTree.exists_lipschitz_extension_pBanach_bimaConst`: quantitative
  corollary yielding the explicit global Lipschitz constant `7 * (12 : ℝ) ^ (1 / p - 1) * L`.

## Implementation notes

The proof extends `f` from `S` to `closure S` by quasi-completeness, defines a quasihyperbolic
radial coordinate `τ` on each geodesic component of `T \ closure S`, constructs a three-atom
probability measure `μ x` supported on `closure S` that is `(2727 / 400)`-Lipschitz in the
discrete `1`-Wasserstein metric `w1Dist`, and bounds `‖evalMeas f (μ x) - evalMeas f (μ y)‖` via
`p`-subadditivity and concavity of `u ↦ u ^ p` on `[0, ∞)` over at most `3 × 3 = 9` product atoms.

## References

* J. Matoušek, *Extension of Lipschitz mappings on metric trees*, Comment. Math. Univ. Carolin.
  **31** (1990), no. 1, 99–104.
* J. R. Lee and A. Naor, *Extending Lipschitz functions via random metric partitions*, Invent.
  Math. **160** (2005), no. 1, 59–95, DOI `10.1007/s00222-004-0400-5`.
* M. Cúth and T. Raunig, *Canonical embedding of Lipschitz-free p-spaces*, Banach J. Math. Anal.
  **18** (2024), no. 2, Paper No. 33, DOI `10.1007/s43037-024-00339-9`.
-/

public section

universe u v

open Filter Finset Function MeasureTheory Set
open _root_.Metric _root_.NormedSpace
open PaperLib.NormedSpace (IsPBanachSpace isPBanachSpace_ellHalfTwo)
open _root_.Metric.IsRealTree (pointAtDist pointAtDist_mem_metricSegment dist_left_pointAtDist
  dist_pointAtDist_right four_point_ineq eq_of_mem_metricSegment_of_dist_eq
  dist_eq_abs_sub_of_mem_metricSegment metricSegment_subset_union)
open scoped Topology

namespace PaperLib.Metric.IsRealTree

/-! ### 1. Closure Extension into `p`-Banach Spaces -/

private lemma exists_closure_lipschitz_extension {M X : Type*} [MetricSpace M]
    [AddCommGroup X] [Module ℝ X] [Norm X] {p : ℝ} (hp0 : 0 < p) (hX : IsPBanachSpace X p)
    {S : Set M} {L : ℝ} (hL : 0 ≤ L) {f : M → X}
    (hf : ∀ u ∈ S, ∀ v ∈ S, ‖f u - f v‖ ≤ L * dist u v) :
    ∃ g : M → X, Set.EqOn g f S ∧
      ∀ u ∈ closure S, ∀ v ∈ closure S, ‖g u - g v‖ ≤ L * dist u v := by
  classical
  have hpair : ∀ {u v : ℕ → M} {x : M}, (∀ n, u n ∈ S) → (∀ n, v n ∈ S) →
      Tendsto u atTop (𝓝 x) → Tendsto v atTop (𝓝 x) →
      ∀ δ > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ‖f (u m) - f (v n)‖ < δ :=
    fun {u v x} hu hv huT hvT δ hδ ↦ by
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp huT (δ / (2 * (L + 1))) (by positivity)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hvT (δ / (2 * (L + 1))) (by positivity)
      refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
      have huv : dist (u m) (v n) < δ / (L + 1) := by
        have h4 : δ / (2 * (L + 1)) + δ / (2 * (L + 1)) = δ / (L + 1) := by field_simp; ring
        linarith [hN₁ m ((le_max_left _ _).trans hm), hN₂ n ((le_max_right _ _).trans hn),
          dist_triangle_right (u m) (v n) x]
      exact ((hf _ (hu m) _ (hv n)).trans (mul_le_mul_of_nonneg_right (by linarith)
        dist_nonneg)).trans_lt ((mul_lt_mul_of_pos_left huv (by positivity)).trans_eq
          (mul_div_cancel₀ δ (by positivity)))
  have hlim : ∀ x ∈ closure S, ∃ l : X, ∀ u : ℕ → M, (∀ n, u n ∈ S) →
      Tendsto u atTop (𝓝 x) → QuasiTendsto (fun n ↦ f (u n)) l := fun x hx ↦ by
    obtain ⟨u₀, hu₀S, hu₀t⟩ := mem_closure_iff_seq_limit.mp hx
    obtain ⟨l, hl⟩ := (isQuasiComplete_iff X).mp hX.isQuasiComplete _
      ((isQuasiCauchy_iff _).mpr fun ε hε ↦ hpair hu₀S hu₀S hu₀t hu₀t ε hε)
    refine ⟨l, fun u huS hut ↦ hX.isQuasiNorm.quasiTendsto_iff_forall_lt.mpr fun ε hε ↦ ?_⟩
    set K := (2 : ℝ) ^ (1 / p - 1); have hK : 0 < K := hX.isQuasiNorm.pos
    obtain ⟨N₁, hN₁⟩ :=
      hX.isQuasiNorm.quasiTendsto_iff_forall_lt.mp hl (ε / (2 * K)) (by positivity)
    obtain ⟨N₂, hN₂⟩ := hpair huS hu₀S hut hu₀t (ε / (2 * K)) (by positivity)
    refine ⟨max N₁ N₂, fun n hn ↦ (hX.isQuasiNorm.norm_sub_le_sub_add_sub _ (f (u₀ n)) _).trans_lt
      ((mul_lt_mul_of_pos_left (add_lt_add (hN₂ n ((le_max_right _ _).trans hn) n
        ((le_max_right _ _).trans hn)) (hN₁ n ((le_max_left _ _).trans hn))) hK).trans_eq
        (by field_simp [hK.ne']; ring))⟩
  let g : M → X := fun x ↦ if hx : x ∈ closure S then (hlim x hx).choose else f x
  refine ⟨g, fun x hxS ↦ ?_, fun x hx y hy ↦ ?_⟩
  · have hxcl := subset_closure hxS
    rw [show g x = (hlim x hxcl).choose by simp only [g, hxcl, ↓reduceDIte]]
    exact hX.isQuasiNorm.eq_of_quasiTendsto
      ((hlim x hxcl).choose_spec _ (fun _ ↦ hxS) tendsto_const_nhds)
      (QuasiTendsto.const hX.norm_zero (f x))
  · rw [show g x = (hlim x hx).choose by simp only [g, hx, ↓reduceDIte],
      show g y = (hlim y hy).choose by simp only [g, hy, ↓reduceDIte]]
    set lx := (hlim x hx).choose; set ly := (hlim y hy).choose
    obtain ⟨ux, huxS, huxt⟩ := mem_closure_iff_seq_limit.mp hx
    obtain ⟨uy, huyS, huyt⟩ := mem_closure_iff_seq_limit.mp hy
    suffices hpow : ‖lx - ly‖ ^ p ≤ (L * dist x y) ^ p by
      have hle :=
        Real.rpow_le_rpow (Real.rpow_nonneg (hX.norm_nonneg _) p) hpow (one_div_pos.mpr hp0).le
      rwa [← Real.rpow_mul (hX.norm_nonneg _), ← Real.rpow_mul (mul_nonneg hL dist_nonneg),
        mul_one_div_cancel hp0.ne', Real.rpow_one, Real.rpow_one] at hle
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N₁, hN₁⟩ := hX.isQuasiNorm.quasiTendsto_iff_forall_lt.mp
      ((hlim x hx).choose_spec ux huxS huxt) ((ε / 3) ^ (1 / p)) (by positivity)
    obtain ⟨N₂, hN₂⟩ := hX.isQuasiNorm.quasiTendsto_iff_forall_lt.mp
      ((hlim y hy).choose_spec uy huyS huyt) ((ε / 3) ^ (1 / p)) (by positivity)
    obtain ⟨N₃, hN₃⟩ := tendsto_atTop.mp
      (((huxt.dist huyt).const_mul L).rpow_const (Or.inr hp0.le)) (ε / 3) (by positivity)
    let n := max N₁ (max N₂ N₃); have hre : (((ε / 3) ^ (1 / p))) ^ p = ε / 3 := by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]
    have hb1 : ‖lx - f (ux n)‖ ^ p < ε / 3 := by
      rw [hX.norm_sub_rev, ← hre]
      exact Real.rpow_lt_rpow (hX.norm_nonneg _) (hN₁ n (le_max_left _ _)) hp0
    have hb2 : ‖f (uy n) - ly‖ ^ p < ε / 3 := by
      rw [← hre]; exact Real.rpow_lt_rpow (hX.norm_nonneg _)
        (hN₂ n ((le_max_left _ _).trans (le_max_right _ _))) hp0
    have hb3 : ‖f (ux n) - f (uy n)‖ ^ p < (L * dist x y) ^ p + ε / 3 := by
      have := Real.rpow_le_rpow (hX.norm_nonneg _) (hf _ (huxS n) _ (huyS n)) hp0.le
      have hlt := hN₃ n ((le_max_right _ _).trans (le_max_right _ _))
      rw [Real.dist_eq] at hlt; linarith [(abs_lt.mp hlt).2]
    have htri : ‖lx - ly‖ ^ p ≤
        ‖lx - f (ux n)‖ ^ p + ‖f (ux n) - f (uy n)‖ ^ p + ‖f (uy n) - ly‖ ^ p := by
      rw [show lx - ly = (lx - f (ux n)) + (f (ux n) - f (uy n)) + (f (uy n) - ly) by abel]
      exact (hX.norm_add_rpow_le _ _).trans (add_le_add (hX.norm_add_rpow_le _ _) le_rfl)
    linarith

/-! ### 2. Discrete `1`-Wasserstein Metric and `p`-Banach Evaluation -/

section DiscreteWasserstein

private def IsProb {T : Type*} (μ : T →₀ ℝ) : Prop := (∀ x, 0 ≤ μ x) ∧ ∑ x ∈ μ.support, μ x = 1

private def IsCoupling {T : Type*} (μ ν : T →₀ ℝ) (π : (T × T) →₀ ℝ) : Prop :=
  (∀ p, 0 ≤ π p) ∧ π.support ⊆ μ.support ×ˢ ν.support ∧
  (∀ a, ∑ b ∈ ν.support, π (a, b) = μ a) ∧ (∀ b, ∑ a ∈ μ.support, π (a, b) = ν b)

private noncomputable def couplingCost {T : Type*} [PseudoMetricSpace T]
    (π : (T × T) →₀ ℝ) : ℝ := ∑ p ∈ π.support, π p * dist p.1 p.2

private noncomputable def w1Dist {T : Type*} [PseudoMetricSpace T] (μ ν : T →₀ ℝ) : ℝ :=
  sInf { c | ∃ π, IsCoupling μ ν π ∧ c = couplingCost π }

private lemma sum_eq_sum_of_support_subset {T : Type*} (s₁ s₂ : Finset T) (f : T → ℝ)
    (h1 : ∀ x, f x ≠ 0 → x ∈ s₁) (h2 : ∀ x, f x ≠ 0 → x ∈ s₂) : ∑ x ∈ s₁, f x = ∑ x ∈ s₂, f x := by
  classical
  exact (Finset.sum_subset Finset.inter_subset_left (s₂ := s₁) fun _ _ hx ↦ not_not.mp fun h ↦
    hx (Finset.mem_inter.mpr ⟨h1 _ h, h2 _ h⟩)).symm.trans (Finset.sum_subset
    Finset.inter_subset_right (s₂ := s₂) fun _ _ hx ↦ not_not.mp fun h ↦
    hx (Finset.mem_inter.mpr ⟨h1 _ h, h2 _ h⟩))

private lemma isCoupling_of_subset_product {T : Type*} {μ ν : T →₀ ℝ} {π : (T × T) →₀ ℝ}
    {A B : Finset T} (hπ0 : ∀ p, 0 ≤ π p) (hsupp : π.support ⊆ A ×ˢ B)
    (hm1 : ∀ a, ∑ b ∈ B, π (a, b) = μ a) (hm2 : ∀ b, ∑ a ∈ A, π (a, b) = ν b) :
    IsCoupling μ ν π := by
  have ha : ∀ a b, π (a, b) ≠ 0 → a ∈ μ.support := fun a b hne ↦ Finsupp.mem_support_iff.mpr
    (lt_of_lt_of_le (lt_of_le_of_ne (hπ0 _) hne.symm) (hm1 a ▸ Finset.single_le_sum
      (fun b' _ ↦ hπ0 (a, b')) (Finset.mem_product.mp
        (hsupp (Finsupp.mem_support_iff.mpr hne))).2)).ne'
  have hb : ∀ a b, π (a, b) ≠ 0 → b ∈ ν.support := fun a b hne ↦ Finsupp.mem_support_iff.mpr
    (lt_of_lt_of_le (lt_of_le_of_ne (hπ0 _) hne.symm) (hm2 b ▸ Finset.single_le_sum
      (fun a' _ ↦ hπ0 (a', b)) (Finset.mem_product.mp
        (hsupp (Finsupp.mem_support_iff.mpr hne))).1)).ne'
  refine ⟨hπ0, fun p hp ↦ Finset.mem_product.mpr ⟨ha p.1 p.2 (Finsupp.mem_support_iff.mp hp),
    hb p.1 p.2 (Finsupp.mem_support_iff.mp hp)⟩, fun a ↦ (sum_eq_sum_of_support_subset ν.support B
      (fun b ↦ π (a, b)) (hb a) fun b h ↦ (Finset.mem_product.mp
        (hsupp (Finsupp.mem_support_iff.mpr h))).2).trans (hm1 a), fun b ↦
      (sum_eq_sum_of_support_subset μ.support A (fun a ↦ π (a, b)) (fun a ↦ ha a b) fun a h ↦
        (Finset.mem_product.mp (hsupp (Finsupp.mem_support_iff.mpr h))).1).trans (hm2 b)⟩

private lemma couplingCost_nonneg {T : Type*} [PseudoMetricSpace T] {μ ν : T →₀ ℝ}
    {π : (T × T) →₀ ℝ} (hπ : IsCoupling μ ν π) : 0 ≤ couplingCost π :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hπ.1 _) dist_nonneg

private lemma isCoupling_prod {T : Type*} {μ ν : T →₀ ℝ} (hμ : IsProb μ) (hν : IsProb ν) :
    ∃ π, IsCoupling μ ν π := by
  classical
  let π := Finsupp.onFinset (μ.support ×ˢ ν.support) (fun p : T × T ↦ μ p.1 * ν p.2) fun _ hp ↦
    Finset.mem_product.mpr ⟨Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hp),
      Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hp)⟩
  exact ⟨π, fun _ ↦ by rw [Finsupp.onFinset_apply]; exact mul_nonneg (hμ.1 _) (hν.1 _),
    Finsupp.support_onFinset_subset,
    fun _ ↦ by simp only [π, Finsupp.onFinset_apply, ← Finset.mul_sum, hν.2, mul_one],
    fun _ ↦ by simp only [π, Finsupp.onFinset_apply, ← Finset.sum_mul, hμ.2, one_mul]⟩

private lemma w1Dist_le_couplingCost {T : Type*} [PseudoMetricSpace T] {μ ν : T →₀ ℝ}
    {π : (T × T) →₀ ℝ} (hπ : IsCoupling μ ν π) : w1Dist μ ν ≤ couplingCost π :=
  csInf_le ⟨0, by rintro _ ⟨π', hπ', rfl⟩; exact couplingCost_nonneg hπ'⟩ ⟨π, hπ, rfl⟩

private lemma couplingCost_eq_sum_product {T : Type*} [PseudoMetricSpace T] {μ ν : T →₀ ℝ}
    {π : (T × T) →₀ ℝ} (hπ : IsCoupling μ ν π) :
    couplingCost π = ∑ a ∈ μ.support, ∑ b ∈ ν.support, π (a, b) * dist a b := by
  unfold couplingCost; rw [Finset.sum_subset hπ.2.1 fun _ _ hp ↦ by
    rw [Finsupp.notMem_support_iff.mp hp, zero_mul], Finset.sum_product]

private lemma w1Dist_symm {T : Type*} [PseudoMetricSpace T] {μ ν : T →₀ ℝ}
    (hμ : IsProb μ) (hν : IsProb ν) : w1Dist μ ν = w1Dist ν μ := by
  classical
  have hle : ∀ {α β : T →₀ ℝ}, IsProb α → IsProb β → w1Dist α β ≤ w1Dist β α :=
    fun {α β} hα hβ ↦ by
      obtain ⟨π₀, hπ₀⟩ := isCoupling_prod hβ hα
      refine le_csInf ⟨couplingCost π₀, π₀, hπ₀, rfl⟩ fun c ⟨π, hπ, hc⟩ ↦ ?_
      let π' := Finsupp.onFinset (α.support ×ˢ β.support) (fun p : T × T ↦ π (p.2, p.1))
        fun _ hp ↦
          let hp' := Finset.mem_product.mp (hπ.2.1 (Finsupp.mem_support_iff.mpr hp))
          Finset.mem_product.mpr ⟨hp'.2, hp'.1⟩
      have hπ' : IsCoupling α β π' :=
        ⟨fun _ ↦ by rw [Finsupp.onFinset_apply]; exact hπ.1 _, Finsupp.support_onFinset_subset,
          fun a ↦ by simpa only [π', Finsupp.onFinset_apply] using hπ.2.2.2 a,
          fun b ↦ by simpa only [π', Finsupp.onFinset_apply] using hπ.2.2.1 b⟩
      have hcost : couplingCost π' = couplingCost π := by
        rw [couplingCost_eq_sum_product hπ', couplingCost_eq_sum_product hπ, Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by
          simp only [π', Finsupp.onFinset_apply, dist_comm a b]
      exact hc ▸ (w1Dist_le_couplingCost hπ').trans_eq hcost
  exact le_antisymm (hle hμ hν) (hle hν hμ)

private lemma w1Dist_triangle {T : Type*} [PseudoMetricSpace T] {μ ρ ν : T →₀ ℝ}
    (hμ : IsProb μ) (hρ : IsProb ρ) (hν : IsProb ν) : w1Dist μ ν ≤ w1Dist μ ρ + w1Dist ρ ν := by
  classical
  have hglue : ∀ π₁ π₂, IsCoupling μ ρ π₁ → IsCoupling ρ ν π₂ →
      ∃ π, IsCoupling μ ν π ∧ couplingCost π ≤ couplingCost π₁ + couplingCost π₂ := by
    intro π₁ π₂ hπ₁ hπ₂; let g := fun a b c ↦ π₁ (a, b) * π₂ (b, c) / ρ b
    let f : T × T → ℝ := fun p ↦ ∑ b ∈ ρ.support, g p.1 b p.2
    let π := Finsupp.onFinset (μ.support ×ˢ ν.support) f fun p hp ↦ by
      obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
      have h1 : (p.1, b) ∈ π₁.support := Finsupp.mem_support_iff.mpr fun h ↦ hb (by simp [g, h])
      have h2 : (b, p.2) ∈ π₂.support := Finsupp.mem_support_iff.mpr fun h ↦ hb (by simp [g, h])
      exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp (hπ₁.2.1 h1)).1,
        (Finset.mem_product.mp (hπ₂.2.1 h2)).2⟩
    have hπ : IsCoupling μ ν π :=
      ⟨fun _ ↦ by rw [Finsupp.onFinset_apply]; exact Finset.sum_nonneg fun b _ ↦
          div_nonneg (mul_nonneg (hπ₁.1 _) (hπ₂.1 _)) (hρ.1 b), Finsupp.support_onFinset_subset,
        fun a ↦ by
          simp only [π, Finsupp.onFinset_apply, f, g]; rw [Finset.sum_comm]
          refine (Finset.sum_congr rfl fun b hb ↦ ?_).trans (hπ₁.2.2.1 a)
          rw [← Finset.sum_div, ← Finset.mul_sum, hπ₂.2.2.1 b,
            mul_div_cancel_right₀ _ (Finsupp.mem_support_iff.mp hb)], fun c ↦ by
          simp only [π, Finsupp.onFinset_apply, f, g]; rw [Finset.sum_comm]
          refine (Finset.sum_congr rfl fun b hb ↦ ?_).trans (hπ₂.2.2.2 c)
          rw [← Finset.sum_div, ← Finset.sum_mul, hπ₁.2.2.2 b,
            mul_div_cancel_left₀ _ (Finsupp.mem_support_iff.mp hb)]⟩
    have hcost_π : couplingCost π =
        ∑ a ∈ μ.support, ∑ c ∈ ν.support, ∑ b ∈ ρ.support, g a b c * dist a c := by
      rw [couplingCost_eq_sum_product hπ]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finsupp.onFinset_apply]; dsimp only [f]; rw [Finset.sum_mul]
    have hle_tri : couplingCost π ≤
        (∑ a ∈ μ.support, ∑ c ∈ ν.support, ∑ b ∈ ρ.support, g a b c * dist a b) +
        (∑ a ∈ μ.support, ∑ c ∈ ν.support, ∑ b ∈ ρ.support, g a b c * dist b c) := by
      rw [hcost_π, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun _ _ ↦ ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun _ _ ↦ ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun b _ ↦ ?_; rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (dist_triangle _ b _)
        (div_nonneg (mul_nonneg (hπ₁.1 _) (hπ₂.1 _)) (hρ.1 b))
    have h1 : (∑ a ∈ μ.support, ∑ c ∈ ν.support, ∑ b ∈ ρ.support, g a b c * dist a b) =
        couplingCost π₁ := by
      rw [couplingCost_eq_sum_product hπ₁]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum, hπ₂.2.2.1 b,
        mul_div_cancel_right₀ _ (Finsupp.mem_support_iff.mp hb)]
    have h2 : (∑ a ∈ μ.support, ∑ c ∈ ν.support, ∑ b ∈ ρ.support, g a b c * dist b c) =
        couplingCost π₂ := by
      rw [couplingCost_eq_sum_product hπ₂]
      trans ∑ b ∈ ρ.support, ∑ c ∈ ν.support, ∑ a ∈ μ.support, g a b c * dist b c
      · trans ∑ a ∈ μ.support, ∑ b ∈ ρ.support, ∑ c ∈ ν.support, g a b c * dist b c
        · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      · refine Finset.sum_congr rfl fun b hb ↦ Finset.sum_congr rfl fun c _ ↦ ?_
        rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_mul, hπ₁.2.2.2 b,
          mul_div_cancel_left₀ _ (Finsupp.mem_support_iff.mp hb)]
    exact ⟨π, hπ, by linarith⟩
  obtain ⟨π₁₀, hπ₁₀⟩ := isCoupling_prod hμ hρ; obtain ⟨π₂₀, hπ₂₀⟩ := isCoupling_prod hρ hν
  have hsub2 : ∀ π₂, IsCoupling ρ ν π₂ → w1Dist μ ν - couplingCost π₂ ≤ w1Dist μ ρ :=
    fun π₂ hπ₂ ↦ le_csInf ⟨couplingCost π₁₀, π₁₀, hπ₁₀, rfl⟩ fun c ⟨π₁, hπ₁, _⟩ ↦ by
      obtain ⟨π, hπ, hcost⟩ := hglue π₁ π₂ hπ₁ hπ₂; linarith [w1Dist_le_couplingCost hπ]
  rw [← sub_le_iff_le_add']; refine le_csInf ⟨couplingCost π₂₀, π₂₀, hπ₂₀, rfl⟩ ?_
  rintro c ⟨π₂, hπ₂, _⟩; linarith [hsub2 π₂ hπ₂]

private lemma isProb_single {T : Type*} (s : T) : IsProb (Finsupp.single s (1 : ℝ)) := by
  classical
  refine ⟨fun x ↦ by by_cases h : s = x <;> simp [h],
    by rw [Finsupp.support_single s one_ne_zero, Finset.sum_singleton, Finsupp.single_eq_same]⟩

private lemma w1Dist_single_right {T : Type*} [PseudoMetricSpace T] {μ : T →₀ ℝ}
    (hμ : IsProb μ) (s : T) :
    w1Dist μ (Finsupp.single s (1 : ℝ)) ≤ ∑ a ∈ μ.support, μ a * dist a s := by
  classical
  let ν : T →₀ ℝ := Finsupp.single s (1 : ℝ)
  let π := Finsupp.onFinset (μ.support ×ˢ ({s} : Finset T))
    (fun p : T × T ↦ if p.2 = s then μ p.1 else 0) fun _ hp ↦ by
      split_ifs at hp with hps
      · exact Finset.mem_product.mpr ⟨Finsupp.mem_support_iff.mpr hp, Finset.mem_singleton.mpr hps⟩
      · exact absurd rfl hp
  have hπ : IsCoupling μ ν π := isCoupling_of_subset_product (A := μ.support) (B := {s})
    (fun _ ↦ by rw [Finsupp.onFinset_apply]; split_ifs <;> [exact hμ.1 _; exact le_rfl])
    Finsupp.support_onFinset_subset
    (fun _ ↦ by simp only [π, Finsupp.onFinset_apply, Finset.sum_singleton, ite_true])
    (fun b ↦ by
      by_cases hbs : b = s
      · subst hbs; simp only [π, Finsupp.onFinset_apply, ite_true, ν, Finsupp.single_eq_same, hμ.2]
      · simp [π, Finsupp.onFinset_apply, hbs, ν])
  exact (w1Dist_le_couplingCost hπ).trans_eq (by
    rw [couplingCost_eq_sum_product hπ, Finsupp.support_single s one_ne_zero]
    simp [π, Finsupp.onFinset_apply])

private noncomputable def evalMeas {T X : Type*} [AddCommGroup X] [Module ℝ X]
    (f : T → X) (μ : T →₀ ℝ) : X := ∑ t ∈ μ.support, μ t • f t

private lemma evalMeas_single {T X : Type*} [AddCommGroup X] [Module ℝ X]
    (f : T → X) (s : T) : evalMeas f (Finsupp.single s (1 : ℝ)) = f s := by
  simp [evalMeas]

private lemma pBanach_eval_sub_le {T X : Type*} [PseudoMetricSpace T]
    [AddCommGroup X] [Module ℝ X] [Norm X] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hX : IsPBanachSpace X p) {S : Set T} {L : ℝ} (hL : 0 ≤ L) {f : T → X}
    (hf : ∀ u ∈ S, ∀ v ∈ S, ‖f u - f v‖ ≤ L * dist u v)
    {μ ν : T →₀ ℝ} (hμ : IsProb μ) (hν : IsProb ν)
    (hμS : (μ.support : Set T) ⊆ S) (hνS : (ν.support : Set T) ⊆ S)
    (hμ_card : μ.support.card ≤ 3) (hν_card : ν.support.card ≤ 3) :
    ‖evalMeas f μ - evalMeas f ν‖ ≤ (9 : ℝ) ^ (1 / p - 1) * L * w1Dist μ ν := by
  classical
  obtain ⟨π₀, hπ₀⟩ := isCoupling_prod hμ hν; suffices hcost : ∀ π, IsCoupling μ ν π →
      ‖evalMeas f μ - evalMeas f ν‖ ≤ (9 : ℝ) ^ (1 / p - 1) * L * couplingCost π by
    have h9 : 0 ≤ (9 : ℝ) ^ (1 / p - 1) * L := by positivity
    rcases eq_or_lt_of_le h9 with hz | hpos
    · have hc := hcost π₀ hπ₀; rw [← hz, zero_mul] at hc ⊢; exact hc
    · have hdiv : ‖evalMeas f μ - evalMeas f ν‖ / ((9 : ℝ) ^ (1 / p - 1) * L) ≤ w1Dist μ ν :=
        le_csInf ⟨couplingCost π₀, π₀, hπ₀, rfl⟩ fun c ⟨π, hπ, hc⟩ ↦ by
          rw [hc, div_le_iff₀ hpos]; exact (hcost π hπ).trans_eq (by ring)
      exact ((div_le_iff₀ hpos).mp hdiv).trans_eq (by ring)
  intro π hπ
  have heval_diff : evalMeas f μ - evalMeas f ν = ∑ q ∈ π.support, π q • (f q.1 - f q.2) := by
    have hμ_eq : evalMeas f μ = ∑ q ∈ π.support, π q • f q.1 := by
      rw [show evalMeas f μ = ∑ a ∈ μ.support, (∑ b ∈ ν.support, π (a, b)) • f a from
        Finset.sum_congr rfl fun a _ ↦ by rw [hπ.2.2.1 a]]
      simp_rw [Finset.sum_smul]; rw [← Finset.sum_product' (f := fun a b ↦ π (a, b) • f a)]
      exact (Finset.sum_subset hπ.2.1 fun _ _ hq ↦ by
        rw [Finsupp.notMem_support_iff.mp hq, zero_smul]).symm
    have hν_eq : evalMeas f ν = ∑ q ∈ π.support, π q • f q.2 := by
      rw [show evalMeas f ν = ∑ b ∈ ν.support, (∑ a ∈ μ.support, π (a, b)) • f b from
        Finset.sum_congr rfl fun b _ ↦ by rw [hπ.2.2.2 b]]
      simp_rw [Finset.sum_smul]; rw [← Finset.sum_product_right' (f := fun a b ↦ π (a, b) • f b)]
      exact (Finset.sum_subset hπ.2.1 fun _ _ hq ↦ by
        rw [Finsupp.notMem_support_iff.mp hq, zero_smul]).symm
    rw [hμ_eq, hν_eq, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ (smul_sub _ _ _).symm
  have hsum_pi : ∑ q ∈ π.support, π q = 1 := by
    rw [← hμ.2, Finset.sum_subset hπ.2.1 fun _ _ hq ↦ Finsupp.notMem_support_iff.mp hq,
      Finset.sum_product]; exact Finset.sum_congr rfl fun a _ ↦ hπ.2.2.1 a
  have hm_pos : 0 < π.support.card := by
    by_contra h0; rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0),
      Finset.sum_empty] at hsum_pi; exact zero_ne_one hsum_pi
  have hm_le : π.support.card ≤ 9 := (Finset.card_le_card hπ.2.1).trans
    ((Finset.card_product _ _).le.trans (Nat.mul_le_mul hμ_card hν_card))
  let m : ℝ := π.support.card; have hmR : 0 < m := Nat.cast_pos.mpr hm_pos
  have hrpow_sum : ‖evalMeas f μ - evalMeas f ν‖ ^ p ≤
      ∑ q ∈ π.support, (π q * (L * dist q.1 q.2)) ^ p := by
    rw [heval_diff]; refine (hX.norm_sum_rpow_le _ _).trans (Finset.sum_le_sum fun q hq ↦ ?_)
    rw [hX.norm_smul, abs_of_nonneg (hπ.1 q)]; have hm := Finset.mem_product.mp (hπ.2.1 hq)
    exact Real.rpow_le_rpow (mul_nonneg (hπ.1 q) (hX.norm_nonneg _))
      (mul_le_mul_of_nonneg_left (hf _ (hμS hm.1) _ (hνS hm.2)) (hπ.1 q)) hp0.le
  have hjensen := (Real.concaveOn_rpow hp0.le hp1).le_map_sum (t := π.support)
    (w := fun _ ↦ (1 / m : ℝ)) (p := fun q ↦ π q * (L * dist q.1 q.2)) (fun _ _ ↦ by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul]; exact mul_one_div_cancel hmR.ne')
    (fun q _ ↦ mul_nonneg (hπ.1 q) (mul_nonneg hL dist_nonneg))
  simp only [smul_eq_mul] at hjensen
  have hsum_q : ∑ q ∈ π.support, π q * (L * dist q.1 q.2) = L * couplingCost π := by
    unfold couplingCost; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrpow_le : ‖evalMeas f μ - evalMeas f ν‖ ^ p ≤
      (9 : ℝ) ^ (1 - p) * (L * couplingCost π) ^ p := by
    have hj2 := mul_le_mul_of_nonneg_left hjensen hmR.le
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc, mul_one_div_cancel hmR.ne', one_mul,
      hsum_q, one_div_mul_eq_div,
      Real.div_rpow (mul_nonneg hL (couplingCost_nonneg hπ)) hmR.le] at hj2
    have hm1p : m * ((L * couplingCost π) ^ p / m ^ p) =
        m ^ (1 - p) * (L * couplingCost π) ^ p := by
      have h1 : m * (m ^ p)⁻¹ = m ^ (1 - p) := by
        rw [← Real.rpow_neg hmR.le, sub_eq_add_neg, Real.rpow_add hmR, Real.rpow_one]
      rw [div_eq_mul_inv, mul_comm ((L * couplingCost π) ^ p), ← mul_assoc, h1]
    rw [hm1p] at hj2; exact hrpow_sum.trans (hj2.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hmR.le (Nat.cast_le.mpr hm_le) (sub_nonneg.mpr hp1))
      (Real.rpow_nonneg (mul_nonneg hL (couplingCost_nonneg hπ)) p)))
  have hfinal := Real.rpow_le_rpow (Real.rpow_nonneg (hX.norm_nonneg _) p) hrpow_le
    (one_div_pos.mpr hp0).le
  rw [← Real.rpow_mul (hX.norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg (mul_nonneg hL (couplingCost_nonneg hπ)) p),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 9),
    ← Real.rpow_mul (mul_nonneg hL (couplingCost_nonneg hπ)),
    mul_one_div_cancel hp0.ne', Real.rpow_one,
    show (1 - p) * (1 / p) = 1 / p - 1 by field_simp [hp0.ne']] at hfinal
  exact hfinal.trans_eq (by ring)

end DiscreteWasserstein

/-! ### 3. Components of `T \ S`, Canonical Component Root, and Tripod Geometry -/

section RealTreeComponents

variable {T : Type*} [MetricSpace T] [_root_.Metric.IsRealTree T]

private lemma mem_metricSegment_of_mem_of_dist_le {r x u v : T}
    (hu : u ∈ metricSegment T r x) (hv : v ∈ metricSegment T r x) (huv : dist r u ≤ dist r v) :
    u ∈ metricSegment T r v ∧ v ∈ metricSegment T u x := by
  have hduv := dist_eq_abs_sub_of_mem_metricSegment hu hv
  rw [abs_of_nonpos (sub_nonpos.mpr huv), neg_sub] at hduv
  have := mem_metricSegment_iff.mp hu; have := mem_metricSegment_iff.mp hv
  exact ⟨mem_metricSegment_iff.mpr (by linarith), mem_metricSegment_iff.mpr (by linarith)⟩

omit [_root_.Metric.IsRealTree T] in
private lemma metricSegment_trans_left {r w x z : T}
    (hw : w ∈ metricSegment T r x) (hz : z ∈ metricSegment T r w) : z ∈ metricSegment T r x :=
  mem_metricSegment_iff.mpr (by
    linarith [mem_metricSegment_iff.mp hz, mem_metricSegment_iff.mp hw,
      dist_triangle z w x, dist_triangle r z x])

omit [_root_.Metric.IsRealTree T] in
private lemma metricSegment_trans_right {r w x z : T}
    (hw : w ∈ metricSegment T r x) (hz : z ∈ metricSegment T w x) : z ∈ metricSegment T r x :=
  mem_metricSegment_iff.mpr (by
    linarith [mem_metricSegment_iff.mp hz, mem_metricSegment_iff.mp hw,
      dist_triangle r w z, dist_triangle r z x])

private noncomputable def tripodMedian (r x y : T) : T :=
  pointAtDist r x ⟨(dist r x + dist r y - dist x y) / 2,
    by linarith [dist_triangle x r y, dist_comm x r],
    by linarith [dist_triangle r x y, dist_comm x y]⟩

private lemma tripodMedian_mem_left (r x y : T) : tripodMedian r x y ∈ metricSegment T r x :=
  pointAtDist_mem_metricSegment r x _
private lemma dist_tripodMedian_left (r x y : T) :
    dist r (tripodMedian r x y) = (dist r x + dist r y - dist x y) / 2 :=
      dist_left_pointAtDist r x _
private lemma tripodMedian_mem_right (r x y : T) : tripodMedian r x y ∈ metricSegment T r y := by
  let m := tripodMedian r x y
  have hrm : dist r m = (dist r x + dist r y - dist x y) / 2 := dist_tripodMedian_left r x y
  have hmx : dist m x = dist r x - dist r m := by rw [hrm]; exact dist_pointAtDist_right r x _
  have hmy : dist m y ≤ dist r y - dist r m := by
    rcases le_max_iff.mp (four_point_ineq m y r x) with h | h
    · linarith [dist_comm m r, dist_comm y x]
    · linarith [dist_comm y r]
  exact mem_metricSegment_iff.mpr (by linarith [dist_triangle r m y])
private lemma tripodMedian_mem_base (r x y : T) : tripodMedian r x y ∈ metricSegment T x y := by
  have := mem_metricSegment_iff.mp (tripodMedian_mem_left r x y)
  have := mem_metricSegment_iff.mp (tripodMedian_mem_right r x y)
  have := dist_tripodMedian_left r x y
  exact mem_metricSegment_iff.mpr (by rw [dist_comm x (tripodMedian r x y)]; linarith)
private lemma tripodMedian_comm (r x y : T) : tripodMedian r x y = tripodMedian r y x :=
  eq_of_mem_metricSegment_of_dist_eq (tripodMedian_mem_right r x y) (tripodMedian_mem_left r y x)
    (by rw [dist_tripodMedian_left, dist_tripodMedian_left, dist_comm x y]; ring)

private noncomputable def clampedRay (r x : T) (t : ℝ) : T :=
  pointAtDist r x ⟨max 0 (min (dist r x) t), le_max_left _ _, max_le dist_nonneg (min_le_left _ _)⟩
private lemma clampedRay_mem_metricSegment (r x : T) (t : ℝ) :
    clampedRay r x t ∈ metricSegment T r x := pointAtDist_mem_metricSegment r x _
private lemma dist_left_clampedRay (r x : T) (t : ℝ) :
    dist r (clampedRay r x t) = max 0 (min (dist r x) t) := dist_left_pointAtDist r x _
private lemma dist_clampedRay_le (r x : T) (s t : ℝ) :
    dist (clampedRay r x s) (clampedRay r x t) ≤ |s - t| := by
  rw [dist_eq_abs_sub_of_mem_metricSegment
    (clampedRay_mem_metricSegment r x s) (clampedRay_mem_metricSegment r x t),
    dist_left_clampedRay, dist_left_clampedRay]
  exact (abs_max_sub_max_le_max 0 (min (dist r x) s) 0 (min (dist r x) t)).trans (by
    simp only [sub_self, abs_zero, max_le_iff, abs_nonneg, true_and]
    exact (abs_min_sub_min_le_max (dist r x) s (dist r x) t).trans
      (by rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]))
private lemma clampedRay_of_le_zero (r x : T) {t : ℝ} (ht : t ≤ 0) : clampedRay r x t = r :=
  (dist_eq_zero.mp ((dist_left_clampedRay r x t).trans
    (max_eq_left ((min_le_right _ _).trans ht)))).symm
private lemma clampedRay_of_dist_le (r x : T) {t : ℝ} (ht : dist r x ≤ t) : clampedRay r x t =
    x := by
  have := mem_metricSegment_iff.mp (clampedRay_mem_metricSegment r x t)
  have h2 := dist_left_clampedRay r x t; rw [min_eq_left ht, max_eq_right dist_nonneg] at h2
  exact dist_eq_zero.mp (by linarith)
private lemma clampedRay_eq_of_mem {r x z : T} (hz : z ∈ metricSegment T r x) :
    clampedRay r x (dist r z) = z := by
  have hle : dist r z ≤ dist r x := by
    linarith [mem_metricSegment_iff.mp hz, dist_nonneg (x := z) (y := x)]
  refine eq_of_mem_metricSegment_of_dist_eq (clampedRay_mem_metricSegment r x (dist r z)) hz ?_
  rw [dist_left_clampedRay, min_eq_right hle, max_eq_right dist_nonneg]

private noncomputable def rootSet (S : Set T) (r₀ x : T) : Set ℝ :=
  Set.Icc 0 (dist r₀ x) ∩ (clampedRay r₀ x) ⁻¹' S
private noncomputable def compRootDist (S : Set T) (r₀ x : T) : ℝ := sSup (rootSet S r₀ x)
private noncomputable def compRoot (S : Set T) (r₀ x : T) : T :=
    clampedRay r₀ x (compRootDist S r₀ x)
private lemma compRootDist_mem_rootSet {S : Set T} (hS_closed : IsClosed S)
    {r₀ : T} (hr₀ : r₀ ∈ S) (x : T) : compRootDist S r₀ x ∈ rootSet S r₀ x :=
  (isClosed_Icc.inter (hS_closed.preimage (LipschitzWith.of_dist_le_mul (K := 1) fun s t ↦ by
    simpa [Real.dist_eq] using dist_clampedRay_le r₀ x s t).continuous)).csSup_mem
    ⟨0, ⟨le_rfl, dist_nonneg⟩, by simpa [clampedRay_of_le_zero r₀ x le_rfl]⟩
    ⟨dist r₀ x, fun _ ht ↦ ht.1.2⟩
private lemma compRoot_mem {S : Set T} (hS_closed : IsClosed S) {r₀ : T} (hr₀ : r₀ ∈ S)
    (x : T) : compRoot S r₀ x ∈ S := (compRootDist_mem_rootSet hS_closed hr₀ x).2
private lemma compRoot_mem_metricSegment {S : Set T} (r₀ x : T) :
    compRoot S r₀ x ∈ metricSegment T r₀ x := clampedRay_mem_metricSegment r₀ x _
private lemma dist_compRoot_eq {S : Set T} (hS_closed : IsClosed S) {r₀ : T} (hr₀ : r₀ ∈ S)
    (x : T) : dist r₀ (compRoot S r₀ x) = compRootDist S r₀ x := by
  have hm := (compRootDist_mem_rootSet hS_closed hr₀ x).1
  rw [compRoot, dist_left_clampedRay, min_eq_right hm.2, max_eq_right hm.1]
private lemma dist_compRoot_pos {S : Set T} (hS_closed : IsClosed S) {r₀ : T} (hr₀ : r₀ ∈ S)
    {x : T} (hx : x ∉ S) : 0 < dist (compRoot S r₀ x) x := by
  have hlt : compRootDist S r₀ x < dist r₀ x :=
    lt_of_le_of_ne (compRootDist_mem_rootSet hS_closed hr₀ x).1.2 fun heq ↦ hx (by
      have hm := compRoot_mem hS_closed hr₀ x
      rwa [compRoot, heq, clampedRay_of_dist_le r₀ x le_rfl] at hm)
  have hseg := mem_metricSegment_iff.mp (compRoot_mem_metricSegment (S := S) r₀ x)
  rw [dist_compRoot_eq hS_closed hr₀ x] at hseg; linarith

private lemma notMem_of_mem_metricSegment_compRoot {S : Set T} (hS_closed : IsClosed S)
    {r₀ : T} (hr₀ : r₀ ∈ S) {x z : T} (hz : z ∈ metricSegment T (compRoot S r₀ x) x)
    (hz_ne : z ≠ compRoot S r₀ x) : z ∉ S := fun hzS ↦ by
  have hz_rx := metricSegment_trans_right (compRoot_mem_metricSegment (S := S) r₀ x) hz
  have hdz_le : dist r₀ z ≤ dist r₀ x := by
    linarith [mem_metricSegment_iff.mp hz_rx, dist_nonneg (x := z) (y := x)]
  have hle_sup : dist r₀ z ≤ compRootDist S r₀ x :=
    le_csSup ⟨dist r₀ x, fun _ ht ↦ ht.1.2⟩
      ⟨⟨dist_nonneg, hdz_le⟩, by simpa [clampedRay_eq_of_mem hz_rx] using hzS⟩
  rw [← dist_compRoot_eq hS_closed hr₀ x] at hle_sup
  exact hz_ne (dist_eq_zero.mp (by
    linarith [mem_metricSegment_iff.mp (compRoot_mem_metricSegment (S := S) r₀ x),
      mem_metricSegment_iff.mp hz, mem_metricSegment_iff.mp hz_rx,
      dist_nonneg (x := compRoot S r₀ x) (y := z)])).symm

private def compSetoid (S : Set T) : Setoid { z : T // z ∉ S } where
  r x y := metricSegment T x.val y.val ∩ S = ∅
  iseqv := {
    refl := fun x ↦ by rw [metricSegment_self, Set.singleton_inter_eq_empty]; exact x.property
    symm := fun h ↦ by rwa [metricSegment_comm]
    trans := fun {x y z} hxy hyz ↦ by
      rw [Set.eq_empty_iff_forall_notMem]; intro w ⟨hw_seg, hwS⟩
      rcases metricSegment_subset_union x.val y.val z.val hw_seg with h1 | h2
      · exact (Set.eq_empty_iff_forall_notMem.mp hxy) w ⟨h1, hwS⟩
      · exact (Set.eq_empty_iff_forall_notMem.mp hyz) w ⟨h2, hwS⟩ }

private lemma compRoot_eq_of_rel {S : Set T} (hS_closed : IsClosed S) {r₀ : T} (hr₀ : r₀ ∈ S)
    {x y : { z : T // z ∉ S }} (hxy : (compSetoid S).r x y) :
    compRoot S r₀ x.val = compRoot S r₀ y.val := by
  have hle_side : ∀ a b : { z : T // z ∉ S }, (compSetoid S).r a b →
      dist r₀ (compRoot S r₀ a.val) ≤ dist r₀ (tripodMedian r₀ a.val b.val) := fun a b hab ↦ by
    by_contra! hlt
    have hr_am := (mem_metricSegment_of_mem_of_dist_le (tripodMedian_mem_left r₀ a.val b.val)
      (compRoot_mem_metricSegment (S := S) r₀ a.val) hlt.le).2
    have h1 := mem_metricSegment_iff.mp hr_am
    have h2 := mem_metricSegment_iff.mp (tripodMedian_mem_base r₀ a.val b.val)
    rw [dist_comm a.val (tripodMedian r₀ a.val b.val)] at h2
    rw [dist_comm (compRoot S r₀ a.val) a.val,
      dist_comm (tripodMedian r₀ a.val b.val) (compRoot S r₀ a.val)] at h1
    exact (Set.eq_empty_iff_forall_notMem.mp hab) _
      ⟨mem_metricSegment_iff.mpr (by
        linarith [dist_triangle (compRoot S r₀ a.val) (tripodMedian r₀ a.val b.val) b.val,
          dist_triangle a.val (compRoot S r₀ a.val) b.val]), compRoot_mem hS_closed hr₀ a.val⟩
  have hrx_le := hle_side x y hxy; have hry_le := hle_side y x ((compSetoid S).iseqv.symm hxy)
  rw [tripodMedian_comm r₀ y.val x.val] at hry_le
  have h_rx_m := (mem_metricSegment_of_mem_of_dist_le (compRoot_mem_metricSegment (S := S) r₀ x.val)
    (tripodMedian_mem_left r₀ x.val y.val) hrx_le).1
  have h_ry_m := (mem_metricSegment_of_mem_of_dist_le (compRoot_mem_metricSegment (S := S) r₀ y.val)
    (tripodMedian_mem_right r₀ x.val y.val) hry_le).1
  have hdist_le : ∀ {a b : T}, a ∈ S → a ∈ metricSegment T r₀ b →
      dist r₀ a ≤ dist r₀ (compRoot S r₀ b) := fun {a b} haS ha_seg ↦ by
    have hle_b : dist r₀ a ≤ dist r₀ b := by
      linarith [mem_metricSegment_iff.mp ha_seg, dist_nonneg (x := a) (y := b)]
    rw [dist_compRoot_eq hS_closed hr₀ b]; exact le_csSup ⟨dist r₀ b, fun _ ht ↦ ht.1.2⟩
      ⟨⟨dist_nonneg, hle_b⟩, by simpa [clampedRay_eq_of_mem ha_seg]⟩
  exact eq_of_mem_metricSegment_of_dist_eq h_rx_m h_ry_m (le_antisymm
    (hdist_le (compRoot_mem hS_closed hr₀ x.val)
      (metricSegment_trans_left (tripodMedian_mem_right r₀ x.val y.val) h_rx_m))
    (hdist_le (compRoot_mem hS_closed hr₀ y.val)
      (metricSegment_trans_left (tripodMedian_mem_left r₀ x.val y.val) h_ry_m)))

private lemma tripodMedian_compRoot_eq {S : Set T} (hS_closed : IsClosed S) {r₀ : T}
    (hr₀ : r₀ ∈ S) {x y : { z : T // z ∉ S }} (hxy : (compSetoid S).r x y) :
    let r := compRoot S r₀ x.val; let m := tripodMedian r x.val y.val
    0 < dist r m ∧ m ∈ metricSegment T r x.val ∧ m ∈ metricSegment T r y.val ∧
      m ∈ metricSegment T x.val y.val := by
  let r := compRoot S r₀ x.val; let m := tripodMedian r x.val y.val
  have hm_base := tripodMedian_mem_base r x.val y.val
  have hm_not : m ∉ S := fun hmS ↦ (Set.eq_empty_iff_forall_notMem.mp hxy) m ⟨hm_base, hmS⟩
  exact ⟨lt_of_le_of_ne dist_nonneg fun heq ↦ hm_not
      (by have hrm : r = m :=
          dist_eq_zero.mp heq.symm; exact hrm ▸ compRoot_mem hS_closed hr₀ x.val),
    tripodMedian_mem_left r x.val y.val, tripodMedian_mem_right r x.val y.val, hm_base⟩

private noncomputable def compRep (S : Set T) (c : Quotient (compSetoid S)) :
    { z : T // z ∉ S } := Classical.choose (Quotient.exists_rep c)
private lemma compRep_spec (S : Set T) (c : Quotient (compSetoid S)) :
    Quotient.mk (compSetoid S) (compRep S c) = c := Classical.choose_spec (Quotient.exists_rep c)

end RealTreeComponents

/-! ### 4. Clamped Geodesic Distance Profile and Quasihyperbolic Coordinate `τ` -/

section QuasihyperbolicCoord

private structure TreeEnv (T : Type*) [TopologicalSpace T] where
  S : Set T
  closed : IsClosed S
  nonempty : S.Nonempty
  root : T
  root_mem : root ∈ S

private abbrev OutPt {T : Type*} [TopologicalSpace T] (E : TreeEnv T) := { z : T // z ∉ E.S }

variable {T : Type*} [MetricSpace T] [_root_.Metric.IsRealTree T]

private noncomputable abbrev cRoot (E : TreeEnv T) (x : T) : T := compRoot E.S E.root x

private noncomputable def rayPt (E : TreeEnv T) (x : OutPt E) (t : ℝ) : T :=
  clampedRay (cRoot E x.val) x.val t
private lemma dist_compRoot_rayPt (E : TreeEnv T) (x : OutPt E) {t : ℝ}
    (ht0 : 0 ≤ t) (htL : t ≤ dist (cRoot E x.val) x.val) : dist (cRoot E x.val) (rayPt E x t) =
        t := by
  rw [rayPt, dist_left_clampedRay, min_eq_right htL, max_eq_right ht0]
private noncomputable def distProfile (E : TreeEnv T) (x : OutPt E) (t : ℝ) : ℝ :=
  infDist (rayPt E x t) E.S

private lemma abs_distProfile_sub_le (E : TreeEnv T) (x : OutPt E) (s t : ℝ) :
    |distProfile E x s - distProfile E x t| ≤ |s - t| := by
  have h1 : distProfile E x s ≤ distProfile E x t + dist (rayPt E x s) (rayPt E x t) :=
    infDist_le_infDist_add_dist
  have h2 : distProfile E x t ≤ distProfile E x s + dist (rayPt E x t) (rayPt E x s) :=
    infDist_le_infDist_add_dist
  rw [dist_comm (rayPt E x t) (rayPt E x s)] at h2
  have hd : dist (rayPt E x s) (rayPt E x t) ≤ |s - t| :=
      dist_clampedRay_le (cRoot E x.val) x.val s t
  rw [abs_sub_le_iff]; exact ⟨by linarith, by linarith⟩

private lemma continuous_distProfile (E : TreeEnv T) (x : OutPt E) : Continuous (distProfile E x) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun s t ↦ by
    simpa [Real.dist_eq] using abs_distProfile_sub_le E x s t).continuous
private lemma rayPt_notMem (E : TreeEnv T) (x : OutPt E) {t : ℝ} (ht : 0 < t) :
    rayPt E x t ∉ E.S := by
  by_cases hle : t ≤ dist (cRoot E x.val) x.val
  · exact notMem_of_mem_metricSegment_compRoot E.closed E.root_mem
      (clampedRay_mem_metricSegment _ _ _) fun heq ↦ ht.ne (by
        have hd := dist_compRoot_rayPt E x ht.le hle; rwa [heq, dist_self] at hd)
  · rw [rayPt, clampedRay_of_dist_le _ _ (le_of_not_ge hle)]; exact x.property
private noncomputable abbrev rayOut (E : TreeEnv T) (x : OutPt E) {t : ℝ} (ht : 0 < t) : OutPt E :=
  ⟨rayPt E x t, rayPt_notMem E x ht⟩
private lemma distProfile_pos (E : TreeEnv T) (x : OutPt E) {t : ℝ} (ht : 0 < t) :
    0 < distProfile E x t := (E.closed.notMem_iff_infDist_pos E.nonempty).mp (rayPt_notMem E x ht)
private lemma distProfile_le_self (E : TreeEnv T) (x : OutPt E) {t : ℝ} (ht0 : 0 ≤ t)
    (htL : t ≤ dist (cRoot E x.val) x.val) : distProfile E x t ≤ t :=
  (infDist_le_dist_of_mem (compRoot_mem E.closed E.root_mem x.val)).trans_eq
    (by rw [dist_comm]; exact dist_compRoot_rayPt E x ht0 htL)

private lemma rel_rayPt (E : TreeEnv T) (x : OutPt E) {t : ℝ} (ht : 0 < t) :
    (compSetoid E.S).r (rayOut E x ht) x := by
  change metricSegment T (rayPt E x t) x.val ∩ E.S = ∅
  rw [Set.eq_empty_iff_forall_notMem]; intro w ⟨hw_seg, hwS⟩
  let r := cRoot E x.val; have hrx : rayPt E x t ∈ metricSegment T r x.val :=
    clampedRay_mem_metricSegment r x.val t
  have hw_ne : w ≠ r := by
    rintro rfl; have hdt : 0 < dist r (rayPt E x t) := by
      rw [rayPt, dist_left_clampedRay, lt_max_iff]
      exact Or.inr (lt_min (dist_compRoot_pos E.closed E.root_mem x.property) ht)
    have h1 := mem_metricSegment_iff.mp hw_seg; have h2 := mem_metricSegment_iff.mp hrx
    rw [dist_comm (rayPt E x t) r] at h1; linarith
  exact notMem_of_mem_metricSegment_compRoot E.closed E.root_mem
    (metricSegment_trans_right hrx hw_seg) hw_ne hwS

private lemma rayPt_subray_eq (E : TreeEnv T) (x : OutPt E) {a s : ℝ} (ha0 : 0 < a)
    (haL : a ≤ dist (cRoot E x.val) x.val) (hsa : s ≤ a) :
    rayPt E (rayOut E x ha0) s = rayPt E x s := by
  let y := rayOut E x ha0
  have hr_eq : cRoot E y.val = cRoot E x.val :=
    compRoot_eq_of_rel E.closed E.root_mem (rel_rayPt E x ha0)
  have hdy : dist (cRoot E x.val) y.val = a := dist_compRoot_rayPt E x ha0.le haL
  rcases le_or_gt s 0 with hs0 | hs0
  · rw [rayPt, hr_eq, clampedRay_of_le_zero _ _ hs0, rayPt, clampedRay_of_le_zero _ _ hs0]
  · have hseg_y : rayPt E y s ∈ metricSegment T (cRoot E x.val) y.val :=
      hr_eq ▸ clampedRay_mem_metricSegment (cRoot E y.val) y.val s
    refine eq_of_mem_metricSegment_of_dist_eq (metricSegment_trans_left
      (clampedRay_mem_metricSegment (cRoot E x.val) x.val a) hseg_y)
      (clampedRay_mem_metricSegment _ _ s) ?_
    have h1 := dist_compRoot_rayPt E y hs0.le (by rw [hr_eq, hdy]; exact hsa)
    rw [hr_eq] at h1; rw [h1, dist_compRoot_rayPt E x hs0.le (hsa.trans haL)]

private lemma intervalIntegrable_inv_distProfile (E : TreeEnv T) (x : OutPt E) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : IntervalIntegrable (fun t ↦ (distProfile E x t)⁻¹) volume a b :=
  ContinuousOn.intervalIntegrable fun _ ht ↦
    ((continuous_distProfile E x).continuousAt.continuousWithinAt).inv₀
      (distProfile_pos E x (lt_of_lt_of_le (lt_min ha hb) ht.1)).ne'

private noncomputable def tauCoord (E : TreeEnv T) (x : OutPt E) : ℝ :=
  let x₀ := compRep E.S (Quotient.mk (compSetoid E.S) x)
  let r := cRoot E x.val; let h_m := dist r (tripodMedian r x₀.val x.val)
  (∫ t in h_m..(dist r x.val), (distProfile E x t)⁻¹) -
    (∫ t in h_m..(dist r x₀.val), (distProfile E x₀ t)⁻¹)

private lemma tauCoord_congr (E : TreeEnv T) {x y : OutPt E} (h : x = y) :
    tauCoord E x = tauCoord E y := by subst h; rfl

private lemma rayPt_eq_of_mem_tripodMedian (E : TreeEnv T) {x y : OutPt E}
    (hreq : cRoot E x.val = cRoot E y.val) {w : T} (hwx : w ∈ metricSegment T (cRoot E x.val) x.val)
    (hwy : w ∈ metricSegment T (cRoot E x.val) y.val) {t : ℝ} (ht0 : 0 ≤ t)
    (htw : t ≤ dist (cRoot E x.val) w) : rayPt E x t = rayPt E y t := by
  let r := cRoot E x.val; have hrx : t ≤ dist r x.val :=
    htw.trans (by linarith [mem_metricSegment_iff.mp hwx, dist_nonneg (x := w) (y := x.val)])
  have hry : t ≤ dist (cRoot E y.val) y.val := by
    rw [← hreq]; exact htw.trans
      (by linarith [mem_metricSegment_iff.mp hwy, dist_nonneg (x := w) (y := y.val)])
  have hx1 : rayPt E x t = pointAtDist r w ⟨t, ht0, htw⟩ :=
    eq_of_mem_metricSegment_of_dist_eq (clampedRay_mem_metricSegment r x.val t)
      (metricSegment_trans_left hwx (pointAtDist_mem_metricSegment r w _))
      (by rw [dist_left_pointAtDist, dist_compRoot_rayPt E x ht0 hrx])
  have hy1 : rayPt E y t = pointAtDist r w ⟨t, ht0, htw⟩ := by
    refine eq_of_mem_metricSegment_of_dist_eq
      (by rw [hreq]; exact clampedRay_mem_metricSegment _ _ t)
      (metricSegment_trans_left hwy (pointAtDist_mem_metricSegment r w _)) ?_
    rw [dist_left_pointAtDist, show dist r (rayPt E y t) = t by
      rw [show r = cRoot E y.val from hreq]; exact dist_compRoot_rayPt E y ht0 hry]
  exact hx1.trans hy1.symm

private lemma tauCoord_sub_eq_of_rel (E : TreeEnv T) {x y : OutPt E} (hxy : (compSetoid E.S).r x y)
    :
    let r := cRoot E x.val; let w := tripodMedian r x.val y.val
    tauCoord E x - tauCoord E y = (∫ t in (dist r w)..(dist r x.val), (distProfile E x t)⁻¹) -
      (∫ t in (dist r w)..(dist r y.val), (distProfile E y t)⁻¹) := by
  have hx₀_rep : Quotient.mk (compSetoid E.S) x = Quotient.mk (compSetoid E.S) y :=
    Quotient.sound hxy
  let x₀ := compRep E.S (Quotient.mk (compSetoid E.S) x)
  have hx₀_rel_x : (compSetoid E.S).r x₀ x := Quotient.exact (compRep_spec E.S _)
  have hx₀_rel_y := (compSetoid E.S).iseqv.trans hx₀_rel_x hxy
  have hrx_y : cRoot E x.val = cRoot E y.val := compRoot_eq_of_rel E.closed E.root_mem hxy
  have hrx_0 : cRoot E x.val = cRoot E x₀.val :=
      (compRoot_eq_of_rel E.closed E.root_mem hx₀_rel_x).symm
  let r := cRoot E x.val; let m_x := tripodMedian r x₀.val x.val
  let m_y := tripodMedian r x₀.val y.val; let w := tripodMedian r x.val y.val
  have hmx_pos : 0 < dist r m_x := by
    simpa [r, m_x, ← hrx_0] using (tripodMedian_compRoot_eq E.closed E.root_mem hx₀_rel_x).1
  have hmy_pos : 0 < dist r m_y := by
    simpa [r, m_y, ← hrx_0] using (tripodMedian_compRoot_eq E.closed E.root_mem hx₀_rel_y).1
  have hw_pos : 0 < dist r w := (tripodMedian_compRoot_eq E.closed E.root_mem hxy).1
  let d := min (dist r m_x) (min (dist r m_y) (dist r w))
  have hd_pos : 0 < d := lt_min hmx_pos (lt_min hmy_pos hw_pos)
  have hpref : ∀ {a b : OutPt E} (hrab : cRoot E a.val = cRoot E b.val) {u : T},
      u ∈ metricSegment T (cRoot E a.val) a.val → u ∈ metricSegment T (cRoot E a.val) b.val →
      d ≤ dist (cRoot E a.val) u → ∫ t in d..(dist (cRoot E a.val) u), (distProfile E a t)⁻¹ =
        ∫ t in d..(dist (cRoot E a.val) u), (distProfile E b t)⁻¹ :=
    fun {a b} hrab {u} hua hub hdu ↦ intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le hdu] at ht; dsimp only [distProfile]
      rw [rayPt_eq_of_mem_tripodMedian E hrab hua hub (hd_pos.le.trans ht.1) ht.2]
  have h_pref_x0 := hpref hrx_0 (tripodMedian_mem_right r x₀.val x.val)
    (tripodMedian_mem_left r x₀.val x.val) (min_le_left _ _)
  have h_pref_y0 := hpref (hrx_y.symm.trans hrx_0)
    (by simpa only [← hrx_y] using tripodMedian_mem_right r x₀.val y.val)
    (by simpa only [← hrx_y] using tripodMedian_mem_left r x₀.val y.val)
    (by simpa only [← hrx_y] using (min_le_right _ _).trans (min_le_left _ _))
  have h_pref_xy := hpref hrx_y (tripodMedian_mem_left r x.val y.val)
    (tripodMedian_mem_right r x.val y.val) ((min_le_right _ _).trans (min_le_right _ _))
  have hx_pos := dist_compRoot_pos E.closed E.root_mem x.property
  have hy_pos : 0 < dist r y.val := by
    rw [show r = cRoot E y.val from hrx_y]; exact dist_compRoot_pos E.closed E.root_mem y.property
  have h0_pos : 0 < dist r x₀.val := by
    rw [show r = cRoot E x₀.val from hrx_0]; exact dist_compRoot_pos E.closed E.root_mem x₀.property
  have hsplit := fun z {a b} (ha : 0 < a) (hb : 0 < b) ↦
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_inv_distProfile E z hd_pos ha)
        (intervalIntegrable_inv_distProfile E z ha hb)
  have hsx := hsplit x hmx_pos hx_pos; have hs0x := hsplit x₀ hmx_pos h0_pos
  have hsy := hsplit y hmy_pos hy_pos; have hs0y := hsplit x₀ hmy_pos h0_pos
  have hswx := hsplit x hw_pos hx_pos; have hswy := hsplit y hw_pos hy_pos
  dsimp only [tauCoord]; rw [show compRep E.S (Quotient.mk (compSetoid E.S) y) =
    x₀ by rw [← hx₀_rep]]
  simp_rw [← hrx_y] at h_pref_y0 ⊢; linarith

private noncomputable def phi (E : TreeEnv T) (x : OutPt E) (t : ℝ) : ℝ :=
  tauCoord E x + ∫ s in (dist (cRoot E x.val) x.val)..t, (distProfile E x s)⁻¹
private lemma phi_self (E : TreeEnv T) (x : OutPt E) :
    phi E x (dist (cRoot E x.val) x.val) = tauCoord E x := by simp [phi]
private lemma phi_sub_phi (E : TreeEnv T) (x : OutPt E) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    phi E x b - phi E x a = ∫ s in a..b, (distProfile E x s)⁻¹ := by
  have := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_inv_distProfile E x (dist_compRoot_pos E.closed E.root_mem x.property) ha)
    (intervalIntegrable_inv_distProfile E x ha hb); dsimp only [phi]; linarith

private lemma tauCoord_rayPt (E : TreeEnv T) (x : OutPt E) {t : ℝ} (ht0 : 0 < t)
    (htL : t ≤ dist (cRoot E x.val) x.val) : tauCoord E (rayOut E x ht0) = phi E x t := by
  let y := rayOut E x ht0; let r := cRoot E x.val
  have hr_eq : cRoot E y.val = r := compRoot_eq_of_rel E.closed E.root_mem (rel_rayPt E x ht0)
  have hdy : dist r y.val = t := dist_compRoot_rayPt E x ht0.le htL
  have hwy : tripodMedian r y.val x.val = y.val := eq_of_mem_metricSegment_of_dist_eq
    (tripodMedian_mem_left r y.val x.val) (right_mem_metricSegment r y.val) (by
      have h : dist r y.val + dist y.val x.val = dist r x.val :=
        mem_metricSegment_iff.mp (clampedRay_mem_metricSegment r x.val t)
      rw [dist_tripodMedian_left]; linarith)
  have hsub := tauCoord_sub_eq_of_rel E (rel_rayPt E x ht0)
  dsimp only at hsub
  change tauCoord E y - tauCoord E x =
    (∫ s in dist (cRoot E y.val) (tripodMedian (cRoot E y.val) y.val x.val)..dist
        (cRoot E y.val) y.val,
      (distProfile E y s)⁻¹) -
    (∫ s in dist (cRoot E y.val) (tripodMedian (cRoot E y.val) y.val x.val)..dist
        (cRoot E y.val) x.val,
      (distProfile E x s)⁻¹) at hsub
  rw [hr_eq, hwy, hdy, intervalIntegral.integral_same, zero_sub] at hsub
  rw [phi, intervalIntegral.integral_symm t (dist r x.val)]; linarith

private lemma hasDerivAt_phi (E : TreeEnv T) (x : OutPt E) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (phi E x) (distProfile E x t)⁻¹ t := by
  have hint := intervalIntegrable_inv_distProfile E x
      (dist_compRoot_pos E.closed E.root_mem x.property) ht
  have hcont_on : ContinuousOn (fun s ↦ (distProfile E x s)⁻¹) (Set.Ioi 0) := fun s hs ↦
    ((continuous_distProfile E x).continuousAt.inv₀ (distProfile_pos E x hs).ne').continuousWithinAt
  exact (intervalIntegral.integral_hasDerivAt_right hint
    (hcont_on.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioi t ht)
    ((continuous_distProfile E x).continuousAt.inv₀ (distProfile_pos E x ht).ne')).const_add _

private lemma continuousOn_phi (E : TreeEnv T) (x : OutPt E) : ContinuousOn (phi E x) (Set.Ioi 0) :=
  fun _ ht ↦ (hasDerivAt_phi E x ht).continuousAt.continuousWithinAt

private lemma phi_sub_ge_log (E : TreeEnv T) (x : OutPt E) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Real.log ((distProfile E x b + (b - a)) / distProfile E x b) ≤ phi E x b - phi E x a := by
  have hgb := distProfile_pos E x (ha.trans_le hab)
  let F : ℝ → ℝ := fun t ↦ -Real.log (distProfile E x b + b - t)
  let F' : ℝ → ℝ := fun t ↦ (distProfile E x b + b - t)⁻¹
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt F (F' t) t := fun t ht ↦ by
    rw [Set.uIcc_of_le hab] at ht; have hpos : 0 < distProfile E x b + b - t := by linarith [ht.2]
    have hlog : HasDerivAt F (-((distProfile E x b + b - t)⁻¹ * (-1))) t :=
      ((Real.hasDerivAt_log hpos.ne').comp t ((hasDerivAt_id t).const_sub _)).neg
    convert hlog using 1; dsimp only [F']; ring
  have hcont : ContinuousOn F' (Set.Icc a b) := fun t ht ↦ (ContinuousAt.inv₀ (by fun_prop)
    (by linarith [ht.2] : distProfile E x b + b - t ≠ 0)).continuousWithinAt
  have hFTC :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hab)
  have hmono := intervalIntegral.integral_mono_on hab (hcont.intervalIntegrable_of_Icc hab)
    (intervalIntegrable_inv_distProfile E x ha (ha.trans_le hab)) fun t ht ↦ by
      have hlip := abs_distProfile_sub_le E x t b
      rw [abs_sub_le_iff, abs_of_nonpos (sub_nonpos.mpr ht.2)] at hlip
      exact inv_anti₀ (distProfile_pos E x (ha.trans_le ht.1)) (by linarith)
  rw [phi_sub_phi E x ha (ha.trans_le hab)]; refine le_trans ?_ hmono; rw [hFTC]; dsimp only [F]
  rw [show distProfile E x b + b - b = distProfile E x b by ring,
    show distProfile E x b + b - a = distProfile E x b + (b - a) by ring,
    Real.log_div (by linarith) hgb.ne']; linarith

private lemma strictMonoOn_phi (E : TreeEnv T) (x : OutPt E) : StrictMonoOn (phi E x) (Set.Ioi 0) :=
  fun a ha b hb hab ↦ by
    have hgb := distProfile_pos E x hb
    linarith [phi_sub_ge_log E x ha hab.le, Real.log_pos ((one_lt_div hgb).mpr (by linarith :
      distProfile E x b < distProfile E x b + (b - a)))]

private lemma sub_le_exp_sub_mul_distProfile (E : TreeEnv T) (x : OutPt E) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) : b - a ≤ (Real.exp (phi E x b - phi E x a) - 1) * distProfile E x b := by
  have hgb := distProfile_pos E x (ha.trans_le hab)
  have hexp := Real.exp_le_exp.mpr (phi_sub_ge_log E x ha hab)
  rw [Real.exp_log (div_pos (by linarith) hgb), div_le_iff₀ hgb] at hexp; linarith

private lemma distProfile_le_exp_mul (E : TreeEnv T) (x : OutPt E) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) : distProfile E x a ≤ Real.exp (phi E x b - phi E x a) * distProfile E x b := by
  have hlip := abs_distProfile_sub_le E x a b; rw [abs_of_nonpos (sub_nonpos.mpr hab),
    neg_sub] at hlip
  linarith [(abs_le.mp hlip).2, sub_le_exp_sub_mul_distProfile E x ha hab]

private lemma existsUnique_phi_eq (E : TreeEnv T) (x : OutPt E) {σ : ℝ} (hσ : σ ≤ tauCoord E x) :
    ∃! t ∈ Set.Ioc 0 (dist (cRoot E x.val) x.val), phi E x t = σ := by
  let Lx := dist (cRoot E x.val) x.val; have hLx := dist_compRoot_pos E.closed E.root_mem x.property
  let a := min (Lx / 2) (Lx * Real.exp (σ - tauCoord E x - 1))
  have ha0 : 0 < a := lt_min (by positivity) (mul_pos hLx (Real.exp_pos _))
  have haL : a ≤ Lx := (min_le_left _ _).trans (by linarith)
  have hlog : tauCoord E x - σ + 1 ≤ Real.log (Lx / a) := by
    have hdiv : Real.exp (tauCoord E x - σ + 1) ≤ Lx / a := by
      rw [le_div_iff₀ ha0, show tauCoord E x - σ + 1 = -(σ - tauCoord E x - 1) by ring,
        Real.exp_neg, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
      linarith [min_le_right (Lx / 2) (Lx * Real.exp (σ - tauCoord E x - 1))]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hdiv
  have hcont_inv : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Set.Icc a Lx) := fun _ ht ↦
    (continuousAt_id.inv₀ (ha0.trans_le ht.1).ne').continuousWithinAt
  have hmono := intervalIntegral.integral_mono_on haL (hcont_inv.intervalIntegrable_of_Icc haL)
    (intervalIntegrable_inv_distProfile E x ha0 hLx) fun t ht ↦ inv_anti₀
    (distProfile_pos E x (ha0.trans_le ht.1)) (distProfile_le_self E x (ha0.trans_le ht.1).le ht.2)
  have hint_inv : ∫ t in a..Lx, t⁻¹ = Real.log Lx - Real.log a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ ht ↦ Real.hasDerivAt_log
      (ha0.trans_le ((Set.uIcc_of_le haL ▸ ht).1)).ne') (hcont_inv.intervalIntegrable_of_Icc haL)
  have hphi_sub := phi_sub_phi E x ha0 hLx
  have hphi_a : phi E x a ≤ σ := by rw [phi_self, Real.log_div hLx.ne' ha0.ne'] at *; linarith
  obtain ⟨t, ht_icc, ht_eq⟩ := intermediate_value_Icc haL
    ((continuousOn_phi E x).mono fun _ ht ↦ ha0.trans_le ht.1) ⟨hphi_a, (phi_self E x).symm ▸ hσ⟩
  exact ⟨t, ⟨⟨ha0.trans_le ht_icc.1, ht_icc.2⟩, ht_eq⟩, fun _ ⟨ht'_ioc, ht'_eq⟩ ↦
    (strictMonoOn_phi E x).injOn ht'_ioc.1 (ha0.trans_le ht_icc.1) (ht'_eq.trans ht_eq.symm)⟩

private noncomputable def ancTauTime (E : TreeEnv T) (x : OutPt E) (σ : ℝ)
    (hσ : σ ≤ tauCoord E x) : ℝ := (existsUnique_phi_eq E x hσ).choose
private lemma ancTauTime_mem (E : TreeEnv T) (x : OutPt E) {σ : ℝ} (hσ : σ ≤ tauCoord E x) :
    ancTauTime E x σ hσ ∈ Set.Ioc 0 (dist (cRoot E x.val) x.val) :=
  (existsUnique_phi_eq E x hσ).choose_spec.1.1
private lemma phi_ancTauTime (E : TreeEnv T) (x : OutPt E) {σ : ℝ} (hσ : σ ≤ tauCoord E x) :
    phi E x (ancTauTime E x σ hσ) = σ := (existsUnique_phi_eq E x hσ).choose_spec.1.2
private noncomputable def ancTau (E : TreeEnv T) (x : OutPt E) (σ : ℝ)
    (hσ : σ ≤ tauCoord E x) : OutPt E := rayOut E x (ancTauTime_mem E x hσ).1

private lemma ancTau_eq_of_rayPt (E : TreeEnv T) (x : OutPt E) {a : ℝ} (ha0 : 0 < a)
    (haL : a ≤ dist (cRoot E x.val) x.val) {σ : ℝ} (hσy : σ ≤ tauCoord E (rayOut E x ha0))
    (hσx : σ ≤ tauCoord E x) : ancTau E x σ hσx = ancTau E (rayOut E x ha0) σ hσy := by
  let y := rayOut E x ha0
  have hr_eq : cRoot E y.val = cRoot E x.val :=
    compRoot_eq_of_rel E.closed E.root_mem (rel_rayPt E x ha0)
  have hdy : dist (cRoot E y.val) y.val = a := by
      rw [hr_eq]; exact dist_compRoot_rayPt E x ha0.le haL
  let ty := ancTauTime E y σ hσy; have hty_mem := ancTauTime_mem E y hσy; rw [hdy] at hty_mem
  have hty_le := hty_mem.2.trans haL; have huy : rayOut E x hty_mem.1 = rayOut E y hty_mem.1 :=
    Subtype.ext (rayPt_subray_eq E x ha0 haL hty_mem.2).symm
  have hphi_ty : phi E x ty = σ := by
    rw [← tauCoord_rayPt E x hty_mem.1 hty_le, tauCoord_congr E huy,
      tauCoord_rayPt E y hty_mem.1 (hdy ▸ hty_mem.2)]; exact phi_ancTauTime E y hσy
  have huniq : ty = ancTauTime E x σ hσx :=
    (existsUnique_phi_eq E x hσx).unique ⟨⟨hty_mem.1, hty_le⟩, hphi_ty⟩
      ⟨ancTauTime_mem E x hσx, phi_ancTauTime E x hσx⟩
  ext1; change rayPt E x (ancTauTime E x σ hσx) = rayPt E y ty
  rw [← huniq]; exact (rayPt_subray_eq E x ha0 haL hty_mem.2).symm

end QuasihyperbolicCoord

/-! ### 5. Three-Atom Measure `μ` and Global `W₁`-Lipschitz Bound `2727 / 400` -/

section ThreeAtomExtension

private noncomputable def alphaConst : ℝ := Real.log (3 / 2)
private lemma alphaConst_pos : 0 < alphaConst := Real.log_pos (by norm_num)
private lemma exp_alphaConst : Real.exp alphaConst = 3 / 2 := Real.exp_log (by norm_num)
private lemma exp_two_mul_alphaConst : Real.exp (2 * alphaConst) = 9 / 4 := by
  rw [two_mul, Real.exp_add, exp_alphaConst]; norm_num
private lemma exp_three_mul_alphaConst : Real.exp (3 * alphaConst) = 27 / 8 := by
  rw [show (3 : ℝ) * alphaConst = 2 * alphaConst + alphaConst by ring, Real.exp_add,
    exp_two_mul_alphaConst, exp_alphaConst]; norm_num
private lemma int_sub_mul_alpha_le {k : ℤ} {c : ℝ} (hc : (k : ℝ) * alphaConst ≤ c)
    {n : ℤ} (hn : 0 ≤ n) : ((k - n : ℤ) : ℝ) * alphaConst ≤ c := by
  have hnR : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  push_cast; rw [sub_mul]; linarith [mul_nonneg hnR alphaConst_pos.le]

private noncomputable def weightFn (u : ℝ) : ℝ := 3 * (1 - Real.exp (-u))
private lemma weightFn_zero : weightFn 0 = 0 := by simp [weightFn]
private lemma weightFn_alphaConst : weightFn alphaConst = 1 := by
  dsimp only [weightFn]; rw [Real.exp_neg, exp_alphaConst]; norm_num
private lemma weightFn_mono : Monotone weightFn := fun _ _ h ↦
  mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg h)) 1) (by norm_num)
private lemma weightFn_nonneg_of_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ weightFn u :=
  weightFn_zero ▸ weightFn_mono hu
private lemma weightFn_le_one_of_le {u : ℝ} (hu : u ≤ alphaConst) : weightFn u ≤ 1 :=
  weightFn_alphaConst ▸ weightFn_mono hu
private lemma hasDerivAt_weightFn (u : ℝ) : HasDerivAt weightFn (3 * Real.exp (-u)) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-u) * -1) u :=
    (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
  have h2 : HasDerivAt weightFn (3 * -(Real.exp (-u) * -1)) u := (h1.const_sub 1).const_mul 3
  convert h2 using 1; ring

private noncomputable def threeAtom {T : Type*} (a₀ a₁ a₂ : T) (w : ℝ) : T →₀ ℝ :=
  ((1 - w) / 2) • Finsupp.single a₀ 1 + (1 / 2 : ℝ) • Finsupp.single a₁ 1 +
    (w / 2) • Finsupp.single a₂ 1

private lemma threeAtom_support_subset {T : Type*} [DecidableEq T] (a₀ a₁ a₂ : T) (w : ℝ) :
    (threeAtom a₀ a₁ a₂ w).support ⊆ ({a₀, a₁, a₂} : Finset T) := by
  intro z hz; have hne := Finsupp.mem_support_iff.mp hz
  by_cases h0 : a₀ = z <;> by_cases h1 : a₁ = z <;> by_cases h2 : a₂ = z <;> simp_all [threeAtom]

private lemma threeAtom_card_le {T : Type*} (a₀ a₁ a₂ : T) (w : ℝ) :
    (threeAtom a₀ a₁ a₂ w).support.card ≤ 3 := by
  classical
  exact (Finset.card_le_card (threeAtom_support_subset a₀ a₁ a₂ w)).trans
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two))

private lemma threeAtom_isProb {T : Type*} (a₀ a₁ a₂ : T) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    IsProb (threeAtom a₀ a₁ a₂ w) := by
  classical
  refine ⟨fun _ ↦ by
    simp only [threeAtom, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Finsupp.single_apply]; split_ifs <;> linarith, ?_⟩
  rw [Finset.sum_subset (threeAtom_support_subset a₀ a₁ a₂ w) fun _ _ hz ↦
    Finsupp.notMem_support_iff.mp hz]
  have hs : ∀ a ∈ ({a₀, a₁, a₂} : Finset T),
      ∑ z ∈ ({a₀, a₁, a₂} : Finset T), Finsupp.single a (1 : ℝ) z = 1 := fun a ha ↦ by
    simp [Finsupp.single_apply, ha]
  simp only [threeAtom, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hs a₀ (by simp), hs a₁ (by simp),
    hs a₂ (by simp)]; ring

private lemma threeAtom_endpoint_match {T : Type*} (a₀ a₁ a₂ a₃ : T) :
    threeAtom a₁ a₂ a₃ 0 = threeAtom a₀ a₁ a₂ 1 := by
  ext; simp only [threeAtom, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]; ring

private lemma sum_single_prod_left {T : Type*} (A : Finset T) {u v : T} (hv : v ∈ A) (a : T) :
    ∑ b ∈ A, Finsupp.single (u, v) (1 : ℝ) (a, b) = Finsupp.single u (1 : ℝ) a := by
  classical
  rw [Finset.sum_eq_single v (fun _ _ hbv ↦ Finsupp.single_eq_of_ne
    (fun h ↦ hbv (congrArg Prod.snd h))) (fun h ↦ absurd hv h)]
  by_cases hua : u = a <;> simp [hua]

private lemma sum_single_prod_right {T : Type*} (A : Finset T) {u v : T} (hu : u ∈ A) (b : T) :
    ∑ a ∈ A, Finsupp.single (u, v) (1 : ℝ) (a, b) = Finsupp.single v (1 : ℝ) b := by
  classical
  rw [Finset.sum_eq_single u (fun _ _ hau ↦ Finsupp.single_eq_of_ne
    (fun h ↦ hau (congrArg Prod.fst h))) (fun h ↦ absurd hu h)]
  by_cases hvb : v = b <;> simp [hvb]

private lemma w1Dist_threeAtom_le {T : Type*} [PseudoMetricSpace T] (a₀ a₁ a₂ : T)
    {w₁ w₂ : ℝ} (hw1 : 0 ≤ w₁) (hw12 : w₁ ≤ w₂) (hw2 : w₂ ≤ 1) :
    w1Dist (threeAtom a₀ a₁ a₂ w₁) (threeAtom a₀ a₁ a₂ w₂) ≤ ((w₂ - w₁) / 2) * dist a₀ a₂ := by
  classical
  let A : Finset T := {a₀, a₁, a₂}; let π : (T × T) →₀ ℝ :=
    ((1 - w₂) / 2) • Finsupp.single (a₀, a₀) 1 + ((w₂ - w₁) / 2) • Finsupp.single (a₀, a₂) 1 +
    (1 / 2 : ℝ) • Finsupp.single (a₁, a₁) 1 + (w₁ / 2) • Finsupp.single (a₂, a₂) 1
  have ⟨h0, h1, h2⟩ : a₀ ∈ A ∧ a₁ ∈ A ∧ a₂ ∈ A := by simp [A]
  have hπ0 : ∀ p, 0 ≤ π p := fun _ ↦ by
    simp only [π, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_apply]; split_ifs <;> linarith
  have hπ_supp : π.support ⊆ A ×ˢ A := fun p hp ↦ by
    have hne := Finsupp.mem_support_iff.mp hp; by_contra hnot
    have hn : ∀ u ∈ A, ∀ v ∈ A, (u, v) ≠ p :=
      fun _ hu _ hv h ↦ hnot (h ▸ Finset.mem_product.mpr ⟨hu, hv⟩)
    exact hne (by simp [π, hn _ h0 _ h0, hn _ h0 _ h2, hn _ h1 _ h1, hn _ h2 _ h2])
  have hπ : IsCoupling (threeAtom a₀ a₁ a₂ w₁) (threeAtom a₀ a₁ a₂ w₂) π :=
    isCoupling_of_subset_product hπ0 hπ_supp (fun _ ↦ by
      simp only [π, threeAtom, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      iterate 4 rw [sum_single_prod_left A (by simp [A])]
      ring) (fun _ ↦ by
      simp only [π, threeAtom, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      iterate 4 rw [sum_single_prod_right A (by simp [A])]
      ring)
  have hcost : couplingCost π = ((w₂ - w₁) / 2) * dist a₀ a₂ := by
    unfold couplingCost; rw [Finset.sum_subset hπ_supp fun _ _ hp ↦ by
      rw [Finsupp.notMem_support_iff.mp hp, zero_mul]]
    have ht : ∀ u ∈ A, ∀ v ∈ A,
        ∑ p ∈ A ×ˢ A, Finsupp.single (u, v) (1 : ℝ) p * dist p.1 p.2 = dist u v :=
          fun u hu v hv ↦ by
      rw [Finset.sum_eq_single (u, v) (fun _ _ hp ↦ by rw [Finsupp.single_eq_of_ne hp, zero_mul])
        (fun h ↦ absurd (Finset.mem_product.mpr ⟨hu, hv⟩) h), Finsupp.single_eq_same, one_mul]
    simp only [π, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
      ht _ h0 _ h0, ht _ h0 _ h2, ht _ h1 _ h1, ht _ h2 _ h2, dist_self]; ring
  exact (w1Dist_le_couplingCost hπ).trans_eq hcost

section SharpMeasure

variable {T : Type*} [MetricSpace T]

private lemma nearPt_spec (E : TreeEnv T) (u : OutPt E) :
    ∃ y ∈ E.S, dist u.val y < (1 + 1 / 100 : ℝ) * infDist u.val E.S :=
  (infDist_lt_iff E.nonempty).mp
    (by linarith [(E.closed.notMem_iff_infDist_pos E.nonempty).mp u.property])
private noncomputable def nearPt (E : TreeEnv T) (u : OutPt E) : T := (nearPt_spec E u).choose
private lemma nearPt_mem (E : TreeEnv T) (u : OutPt E) : nearPt E u ∈ E.S :=
  (nearPt_spec E u).choose_spec.1
private lemma dist_nearPt_le (E : TreeEnv T) (u : OutPt E) :
    dist u.val (nearPt E u) ≤ (1 + 1 / 100 : ℝ) * infDist u.val E.S :=
  (nearPt_spec E u).choose_spec.2.le

variable [_root_.Metric.IsRealTree T]

private noncomputable def sharpAtom (E : TreeEnv T) (x : OutPt E) (k : ℤ)
    (hk : (k : ℝ) * alphaConst ≤ tauCoord E x) : T :=
  nearPt E (ancTau E x ((k : ℝ) * alphaConst) hk)
private lemma sharpAtom_congr (E : TreeEnv T) {x : OutPt E} {k₁ k₂ : ℤ} (h : k₁ = k₂)
    {h1 : (k₁ : ℝ) * alphaConst ≤ tauCoord E x} {h2 : (k₂ : ℝ) * alphaConst ≤ tauCoord E x} :
    sharpAtom E x k₁ h1 = sharpAtom E x k₂ h2 := by subst h; rfl

private noncomputable def sharpMeas (E : TreeEnv T) (x : T) : T →₀ ℝ :=
  @dite _ (x ∈ E.S) (Classical.propDecidable _) (fun _ ↦ Finsupp.single x 1) fun hx ↦
    let x' : OutPt E := ⟨x, hx⟩; let k : ℤ := ⌊tauCoord E x' / alphaConst⌋
    have hk : (k : ℝ) * alphaConst ≤ tauCoord E x' :=
      (le_div_iff₀ alphaConst_pos).mp (Int.floor_le _)
    threeAtom (sharpAtom E x' (k - 2) (int_sub_mul_alpha_le hk zero_le_two))
      (sharpAtom E x' (k - 1) (int_sub_mul_alpha_le hk zero_le_one))
      (sharpAtom E x' k hk) (weightFn (tauCoord E x' - (k : ℝ) * alphaConst))

private lemma sharpMeas_of_mem (E : TreeEnv T) {x : T} (hx : x ∈ E.S) :
    sharpMeas E x = Finsupp.single x 1 := by
  unfold sharpMeas; exact dite_eq_left hx

private lemma sharpMeas_of_notMem (E : TreeEnv T) {x : T} (hx : x ∉ E.S) :
    let x' : OutPt E := ⟨x, hx⟩; let k : ℤ := ⌊tauCoord E x' / alphaConst⌋
    ∃ (hk : (k : ℝ) * alphaConst ≤ tauCoord E x')
      (hk1 : ((k - 1 : ℤ) : ℝ) * alphaConst ≤ tauCoord E x')
      (hk2 : ((k - 2 : ℤ) : ℝ) * alphaConst ≤ tauCoord E x'),
      sharpMeas E x = threeAtom (sharpAtom E x' (k - 2) hk2)
        (sharpAtom E x' (k - 1) hk1) (sharpAtom E x' k hk)
        (weightFn (tauCoord E x' - (k : ℝ) * alphaConst)) := by
  let hk := (le_div_iff₀ alphaConst_pos).mp (Int.floor_le (tauCoord E ⟨x, hx⟩ / alphaConst))
  refine ⟨hk, int_sub_mul_alpha_le hk zero_le_one, int_sub_mul_alpha_le hk zero_le_two, ?_⟩
  unfold sharpMeas; exact dite_eq_right hx

private lemma sharpMeas_isProb (E : TreeEnv T) (x : T) : IsProb (sharpMeas E x) := by
  by_cases hx : x ∈ E.S
  · rw [sharpMeas_of_mem E hx]; exact isProb_single x
  · obtain ⟨hk, _, _, heq⟩ := sharpMeas_of_notMem E hx; rw [heq]
    have hlt :=
      (div_lt_iff₀ alphaConst_pos).mp (Int.lt_floor_add_one (tauCoord E ⟨x, hx⟩ / alphaConst))
    rw [add_mul, one_mul] at hlt
    exact threeAtom_isProb _ _ _ (weightFn_nonneg_of_nonneg (sub_nonneg.mpr hk))
      (weightFn_le_one_of_le (by linarith))

private lemma sharpMeas_support_subset (E : TreeEnv T) (x : T) :
    ((sharpMeas E x).support : Set T) ⊆ E.S := by
  classical
  by_cases hx : x ∈ E.S
  · rw [sharpMeas_of_mem E hx, Finsupp.support_single x one_ne_zero]; simpa
  · obtain ⟨_, _, _, heq⟩ := sharpMeas_of_notMem E hx; rw [heq]
    intro _ hz; have h := threeAtom_support_subset _ _ _ _ hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> exact nearPt_mem E _

private lemma sharpMeas_card_le (E : TreeEnv T) (x : T) : (sharpMeas E x).support.card ≤ 3 := by
  by_cases hx : x ∈ E.S
  · rw [sharpMeas_of_mem E hx, Finsupp.support_single x one_ne_zero,
    Finset.card_singleton]; omega
  · obtain ⟨_, _, _, heq⟩ := sharpMeas_of_notMem E hx; rw [heq]; exact threeAtom_card_le _ _ _ _

private lemma sharpMeas_eq_threeAtom_of_Icc (E : TreeEnv T) {x : T} (hx : x ∉ E.S) {k : ℤ}
    (hlo : (k : ℝ) * alphaConst ≤ tauCoord E ⟨x, hx⟩)
    (hhi : tauCoord E ⟨x, hx⟩ ≤ ((k + 1 : ℤ) : ℝ) * alphaConst) :
    sharpMeas E x = threeAtom (sharpAtom E ⟨x, hx⟩ (k - 2) (int_sub_mul_alpha_le hlo zero_le_two))
      (sharpAtom E ⟨x, hx⟩ (k - 1) (int_sub_mul_alpha_le hlo zero_le_one))
      (sharpAtom E ⟨x, hx⟩ k hlo) (weightFn (tauCoord E ⟨x, hx⟩ - (k : ℝ) * alphaConst)) := by
  obtain ⟨h0, h1, h2, heq⟩ := sharpMeas_of_notMem E hx; rw [heq]
  rcases lt_or_eq_of_le hhi with hlt | heq_top
  · have hm_eq : ⌊tauCoord E ⟨x, hx⟩ / alphaConst⌋ = k := Int.floor_eq_iff.mpr
      ⟨(le_div_iff₀ alphaConst_pos).mpr hlo,
        (div_lt_iff₀ alphaConst_pos).mpr (by push_cast at hlt ⊢; exact hlt)⟩
    rw [sharpAtom_congr E (congrArg (· - 2) hm_eq) (h1 := h2),
      sharpAtom_congr E (congrArg (· - 1) hm_eq) (h1 := h1),
      sharpAtom_congr E hm_eq (h1 := h0) (h2 := hlo), hm_eq]
  · have hm_eq : ⌊tauCoord E ⟨x, hx⟩ / alphaConst⌋ = k + 1 := Int.floor_eq_iff.mpr
      ⟨(le_div_iff₀ alphaConst_pos).mpr heq_top.ge, (div_lt_iff₀ alphaConst_pos).mpr (by
        push_cast at heq_top ⊢; rw [add_mul, one_mul]; linarith [alphaConst_pos])⟩
    rw [show tauCoord E ⟨x, hx⟩ - (⌊tauCoord E ⟨x, hx⟩ / alphaConst⌋ : ℝ) * alphaConst = 0 by
        rw [hm_eq, heq_top]; ring,
      show tauCoord E ⟨x, hx⟩ - (k : ℝ) * alphaConst = alphaConst by rw [heq_top]; push_cast; ring,
      weightFn_zero, weightFn_alphaConst,
      sharpAtom_congr E (show ⌊tauCoord E ⟨x, hx⟩ / alphaConst⌋ - 2 = k - 1 by omega) (h1 := h2),
      sharpAtom_congr E (show ⌊tauCoord E ⟨x, hx⟩ / alphaConst⌋ - 1 = k by omega)
        (h1 := h1) (h2 := hlo)]
    exact threeAtom_endpoint_match _ _ _ _

private lemma sharpAtom_eq_of_rayPt (E : TreeEnv T) {x : OutPt E} {a : ℝ} (ha0 : 0 < a)
    (haL : a ≤ dist (cRoot E x.val) x.val) {m : ℤ}
    (hmy : (m : ℝ) * alphaConst ≤ tauCoord E (rayOut E x ha0))
    (hmx : (m : ℝ) * alphaConst ≤ tauCoord E x) :
    sharpAtom E x m hmx = sharpAtom E (rayOut E x ha0) m hmy := by
  dsimp only [sharpAtom]; rw [ancTau_eq_of_rayPt E x ha0 haL hmy hmx]

private lemma dist_nearPt_ancTau_and_rayPt (E : TreeEnv T) (x : OutPt E) {σ : ℝ}
    (hσ : σ ≤ tauCoord E x) {t : ℝ} (ht_le : ancTauTime E x σ hσ ≤ t) :
    let z := ancTau E x σ hσ
    dist (nearPt E z) z.val ≤ (1 + 1 / 100 : ℝ) * Real.exp (phi E x t - σ) * distProfile E x t ∧
      dist z.val (rayPt E x t) ≤ (Real.exp (phi E x t - σ) - 1) * distProfile E x t := by
  intro z; let tz := ancTauTime E x σ hσ; have hm := ancTauTime_mem E x hσ
  have h1 : dist (nearPt E z) z.val ≤ (1 + 1 / 100 : ℝ) * distProfile E x tz := by
    rw [dist_comm]; exact dist_nearPt_le E z
  have h2 := distProfile_le_exp_mul E x hm.1 ht_le
  have h3 := sub_le_exp_sub_mul_distProfile E x hm.1 ht_le; rw [phi_ancTauTime] at h2 h3
  have hzt : dist z.val (rayPt E x t) ≤ t - tz :=
    (dist_clampedRay_le (cRoot E x.val) x.val tz t).trans_eq (by
      rw [abs_of_nonpos (sub_nonpos.mpr ht_le), neg_sub])
  exact ⟨h1.trans ((mul_le_mul_of_nonneg_left h2 (by norm_num)).trans_eq (by ring)), hzt.trans h3⟩

private lemma w1Dist_sharpMeas_single_interval (E : TreeEnv T) (x : OutPt E) {a : ℝ} (ha0 : 0 < a)
    (haL : a ≤ dist (cRoot E x.val) x.val) {k : ℤ}
    (hlo : (k : ℝ) * alphaConst ≤ tauCoord E (rayOut E x ha0))
    (hhi : tauCoord E x ≤ ((k + 1 : ℤ) : ℝ) * alphaConst) :
    w1Dist (sharpMeas E (rayPt E x a)) (sharpMeas E x.val) ≤
      (2727 / 400 : ℝ) * (dist (cRoot E x.val) x.val - a) := by
  let b := dist (cRoot E x.val) x.val; let y := rayOut E x ha0
  let σ₀ := (k : ℝ) * alphaConst; let σ₂ := ((k - 2 : ℤ) : ℝ) * alphaConst
  have htau_y := tauCoord_rayPt E x ha0 haL; have htau_x : tauCoord E x = phi E x b :=
    (phi_self E x).symm
  have htau_yx : tauCoord E y ≤ tauCoord E x := by
    rw [htau_y, htau_x]; exact (strictMonoOn_phi E x).monotoneOn ha0 (ha0.trans_le haL) haL
  have hx_lo := hlo.trans htau_yx; have hk1_x :=
    (int_sub_mul_alpha_le hlo zero_le_one).trans htau_yx
  have hk2_x := (int_sub_mul_alpha_le hlo zero_le_two).trans htau_yx
  let a₀ := sharpAtom E x (k - 2) hk2_x; let a₁ := sharpAtom E x (k - 1) hk1_x
  let a₂ := sharpAtom E x k hx_lo
  have hy_m : sharpMeas E y.val = threeAtom a₀ a₁ a₂ (weightFn (tauCoord E y - σ₀)) := by
    rw [sharpMeas_eq_threeAtom_of_Icc E y.property hlo (htau_yx.trans hhi),
      ← sharpAtom_eq_of_rayPt E ha0 haL (int_sub_mul_alpha_le hlo zero_le_two) hk2_x,
      ← sharpAtom_eq_of_rayPt E ha0 haL (int_sub_mul_alpha_le hlo zero_le_one) hk1_x,
      ← sharpAtom_eq_of_rayPt E ha0 haL hlo hx_lo]
  have hx_m : sharpMeas E x.val = threeAtom a₀ a₁ a₂ (weightFn (tauCoord E x - σ₀)) :=
    sharpMeas_eq_threeAtom_of_Icc E x.property hx_lo hhi
  let uy := tauCoord E y - σ₀; let ux := tauCoord E x - σ₀
  have hw1_le : w1Dist (sharpMeas E y.val) (sharpMeas E x.val) ≤
      ((weightFn ux - weightFn uy) / 2) * dist a₀ a₂ := by
    rw [hy_m, hx_m]
    exact w1Dist_threeAtom_le a₀ a₁ a₂ (weightFn_nonneg_of_nonneg (sub_nonneg.mpr hlo))
      (weightFn_mono (sub_le_sub_right htau_yx _)) (weightFn_le_one_of_le (by
        dsimp only [ux, σ₀]; have ht := hhi; push_cast at ht
        rw [add_mul, one_mul] at ht; linarith))
  have hm0 := ancTauTime_mem E x hk2_x; have hm2 := ancTauTime_mem E x hx_lo
  have ht02 : ancTauTime E x σ₂ hk2_x ≤ ancTauTime E x σ₀ hx_lo := by
    by_contra! hlt; have hsm := strictMonoOn_phi E x hm2.1 hm0.1 hlt
    rw [phi_ancTauTime, phi_ancTauTime] at hsm
    push_cast at hsm; rw [sub_mul] at hsm; linarith [alphaConst_pos]
  have ht2a : ancTauTime E x σ₀ hx_lo ≤ a := by
    by_contra! hlt; have hsm := strictMonoOn_phi E x ha0 hm2.1 hlt
    rw [phi_ancTauTime, ← htau_y] at hsm; linarith
  have ha02 : ∀ t ∈ Set.Icc a b,
      dist a₀ a₂ ≤ 2 * (1 + 1 / 100 : ℝ) * Real.exp (phi E x t - σ₂) * distProfile E x t := by
    intro t ht; have h2t := ht2a.trans ht.1
    let z₀ := ancTau E x σ₂ hk2_x; let z₂ := ancTau E x σ₀ hx_lo
    obtain ⟨hd0, _⟩ := dist_nearPt_ancTau_and_rayPt E x hk2_x (ht02.trans h2t)
    obtain ⟨_, hz02⟩ := dist_nearPt_ancTau_and_rayPt E x hk2_x ht02
    obtain ⟨hd2, _⟩ := dist_nearPt_ancTau_and_rayPt E x hx_lo h2t
    change dist a₀ z₀.val ≤ _ at hd0; rw [dist_comm] at hd2; change dist z₂.val a₂ ≤ _ at hd2
    have hg2 := distProfile_le_exp_mul E x hm2.1 h2t; rw [phi_ancTauTime] at hg2
    have hep : 0 ≤ Real.exp (σ₀ - σ₂) - 1 := sub_nonneg.mpr (Real.one_le_exp (by
      dsimp only [σ₀, σ₂]; push_cast; rw [sub_mul]; linarith [alphaConst_pos]))
    have hz' : dist z₀.val z₂.val ≤
        (Real.exp (phi E x t - σ₂) - Real.exp (phi E x t - σ₀)) * distProfile E x t := by
      have heq : (Real.exp (σ₀ - σ₂) - 1) * (Real.exp (phi E x t - σ₀) * distProfile E x t) =
          (Real.exp (phi E x t - σ₂) - Real.exp (phi E x t - σ₀)) * distProfile E x t := by
        rw [sub_mul, one_mul, ← mul_assoc (Real.exp _), ← Real.exp_add, ← sub_mul]; congr 3; ring
      rw [phi_ancTauTime] at hz02
      exact hz02.trans ((mul_le_mul_of_nonneg_left hg2 hep).trans_eq heq)
    have hem : Real.exp (phi E x t - σ₀) * distProfile E x t ≤
        Real.exp (phi E x t - σ₂) * distProfile E x t := mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by
        dsimp only [σ₀, σ₂]; push_cast; rw [sub_mul]; linarith [alphaConst_pos])) infDist_nonneg
    rw [sub_mul] at hz'; rw [mul_assoc] at hd0 hd2; have :=
        dist_triangle4 a₀ z₀.val z₂.val a₂; linarith
  let F : ℝ → ℝ := fun t ↦ weightFn (phi E x t - σ₀) / 2
  let F' : ℝ → ℝ := fun t ↦ 3 * Real.exp (-(phi E x t - σ₀)) / (2 * distProfile E x t)
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt F (F' t) t := fun t ht ↦ by
    rw [Set.uIcc_of_le haL] at ht; have hg0 := distProfile_pos E x (ha0.trans_le ht.1)
    have hcomp := (hasDerivAt_weightFn (phi E x t - σ₀)).comp t
      ((hasDerivAt_phi E x (ha0.trans_le ht.1)).sub_const σ₀)
    have hd : HasDerivAt F (3 * Real.exp (-(phi E x t - σ₀)) * (distProfile E x t)⁻¹ / 2) t :=
      hcomp.div_const 2
    convert hd using 1; dsimp only [F']; field_simp
  have hcont : ContinuousOn F' (Set.Icc a b) := fun t ht ↦ by
    have ht0 := ha0.trans_le ht.1; have hg0 := distProfile_pos E x ht0
    exact ((Real.continuous_exp.continuousAt.comp ((hasDerivAt_phi E x
      ht0).continuousAt.sub continuousAt_const).neg).const_mul 3).div
      ((continuous_distProfile E x).continuousAt.const_mul 2) (by positivity) |>.continuousWithinAt
  have h_eq : (weightFn ux - weightFn uy) / 2 = ∫ t in a..b, F' t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc haL)]
    dsimp only [F, ux, uy]; rw [htau_x, htau_y]; ring
  have h_le : ∀ t ∈ Set.Icc a b, F' t * dist a₀ a₂ ≤ (2727 / 400 : ℝ) := fun t ht ↦ by
    have hg0 := distProfile_pos E x (ha0.trans_le ht.1); have hmul : F' t * dist a₀ a₂ ≤
        3 * (1 + 1 / 100 : ℝ) * (Real.exp (-(phi E x t - σ₀)) * Real.exp (phi E x t - σ₂)) := by
      refine (mul_le_mul_of_nonneg_left (ha02 t ht) (by dsimp only [F']; positivity)).trans_eq ?_
      dsimp only [F']; field_simp
    refine hmul.trans_eq ?_
    rw [← Real.exp_add, show -(phi E x t - σ₀) + (phi E x t - σ₂) = 2 * alphaConst by
      dsimp only [σ₀, σ₂]; push_cast; ring, exp_two_mul_alphaConst]; norm_num
  have hmono := intervalIntegral.integral_mono_on (μ := volume) haL
    ((hcont.mul continuousOn_const).intervalIntegrable_of_Icc haL) intervalIntegrable_const h_le
  simp only [Pi.mul_apply, intervalIntegral.integral_const, smul_eq_mul] at hmono
  calc w1Dist (sharpMeas E y.val) (sharpMeas E x.val)
      ≤ ((weightFn ux - weightFn uy) / 2) * dist a₀ a₂ := hw1_le
    _ = ∫ t in a..b, F' t * dist a₀ a₂ := by rw [intervalIntegral.integral_mul_const, h_eq]
    _ ≤ (2727 / 400 : ℝ) * (dist (cRoot E x.val) x.val - a) := by linarith

private lemma w1Dist_sharpMeas_ray (E : TreeEnv T) (n : ℕ) :
    ∀ (x : OutPt E) {a : ℝ} (ha0 : 0 < a) (_haL : a ≤ dist (cRoot E x.val) x.val),
      (⌊tauCoord E x / alphaConst⌋ - ⌊tauCoord E (rayOut E x ha0) / alphaConst⌋).toNat = n →
      w1Dist (sharpMeas E (rayPt E x a)) (sharpMeas E x.val) ≤
        (2727 / 400 : ℝ) * (dist (cRoot E x.val) x.val - a) := by
  induction n with
  | zero =>
    intro x a ha0 haL hn; let y := rayOut E x ha0; have hyx : tauCoord E y ≤ tauCoord E x := by
      rw [tauCoord_rayPt E x ha0 haL, ← phi_self E x]
      exact (strictMonoOn_phi E x).monotoneOn ha0 (ha0.trans_le haL) haL
    have hfl : ⌊tauCoord E y / alphaConst⌋ ≤ ⌊tauCoord E x / alphaConst⌋ :=
      Int.floor_mono ((div_le_div_iff_of_pos_right alphaConst_pos).mpr hyx)
    have hfe : ⌊tauCoord E x / alphaConst⌋ = ⌊tauCoord E y / alphaConst⌋ := by
      change (⌊tauCoord E x / alphaConst⌋ - ⌊tauCoord E y / alphaConst⌋).toNat = 0 at hn; omega
    have hlt := (div_lt_iff₀ alphaConst_pos).mp (Int.lt_floor_add_one (tauCoord E x / alphaConst))
    rw [hfe] at hlt; exact w1Dist_sharpMeas_single_interval E x ha0 haL
      ((le_div_iff₀ alphaConst_pos).mp (Int.floor_le _)) (by push_cast at hlt ⊢; exact hlt.le)
  | succ n ih =>
    intro x a ha0 haL hn; let y := rayOut E x ha0
    let ky := ⌊tauCoord E y / alphaConst⌋; let kx := ⌊tauCoord E x / alphaConst⌋
    have hkl : ky + 1 ≤ kx := by change (kx - ky).toNat = n + 1 at hn; omega
    let σ : ℝ := ((ky + 1 : ℤ) : ℝ) * alphaConst; have hly : tauCoord E y < σ := by
      have hlt := (div_lt_iff₀ alphaConst_pos).mp (Int.lt_floor_add_one (tauCoord E y / alphaConst))
      dsimp only [σ]; push_cast at hlt ⊢; exact hlt
    have hlx : σ ≤ tauCoord E x := (mul_le_mul_of_nonneg_right (by exact_mod_cast hkl)
      alphaConst_pos.le).trans ((le_div_iff₀ alphaConst_pos).mp (Int.floor_le _))
    obtain ⟨c, hci, hce⟩ := intermediate_value_Icc haL
      ((continuousOn_phi E x).mono fun _ ht ↦ ha0.trans_le ht.1)
      (by rw [← tauCoord_rayPt E x ha0 haL, phi_self E x]; exact ⟨hly.le, hlx⟩)
    have hc0 := ha0.trans_le hci.1; let z := rayOut E x hc0
    have hzt : tauCoord E z = σ := (tauCoord_rayPt E x hc0 hci.2).trans hce
    have hkz : ⌊tauCoord E z / alphaConst⌋ = ky + 1 := by
      rw [hzt, show σ / alphaConst = ((ky + 1 : ℤ) : ℝ) by
        dsimp only [σ]; exact mul_div_cancel_right₀ _ alphaConst_pos.ne']
      exact Int.floor_intCast (ky + 1)
    have hzx := ih x hc0 hci.2 (by
      change (kx - ⌊tauCoord E z / alphaConst⌋).toNat = n
      change (kx - ky).toNat = n + 1 at hn; rw [hkz]; omega)
    have hrz : dist (cRoot E z.val) z.val = c := by
      rw [show cRoot E z.val = cRoot E x.val from
        compRoot_eq_of_rel E.closed E.root_mem (rel_rayPt E x hc0)]
      exact dist_compRoot_rayPt E x hc0.le hci.2
    have hyzr := rayPt_subray_eq E x hc0 hci.2 hci.1
    have hlo : (ky : ℝ) * alphaConst ≤ tauCoord E (rayOut E z ha0) := by
      rw [tauCoord_congr E (Subtype.ext hyzr : rayOut E z ha0 = y)]
      exact (le_div_iff₀ alphaConst_pos).mp (Int.floor_le _)
    have hyz := w1Dist_sharpMeas_single_interval E z ha0 (hrz.symm ▸ hci.1) hlo hzt.le
    rw [hyzr, hrz] at hyz
    linarith [w1Dist_triangle (sharpMeas_isProb E y.val) (sharpMeas_isProb E z.val)
      (sharpMeas_isProb E x.val)]

private lemma w1Dist_sharpMeas_same_comp (E : TreeEnv T) {x y : OutPt E}
    (hxy : (compSetoid E.S).r x y) :
    w1Dist (sharpMeas E x.val) (sharpMeas E y.val) ≤ (2727 / 400 : ℝ) * dist x.val y.val := by
  have hrx : cRoot E x.val = cRoot E y.val := compRoot_eq_of_rel E.closed E.root_mem hxy
  let r := cRoot E x.val; let m := tripodMedian r x.val y.val
  have hm := tripodMedian_compRoot_eq E.closed E.root_mem hxy
  have hm1 : 0 < dist r m := hm.1; have hm1y : 0 < dist (cRoot E y.val) m := by
      rw [← hrx]; exact hm1
  have hmx : m ∈ metricSegment T r x.val := hm.2.1
  have hmy : m ∈ metricSegment T (cRoot E y.val) y.val := by rw [← hrx]; exact hm.2.2.1
  have hmx_d := mem_metricSegment_iff.mp hmx; have hmy_d := mem_metricSegment_iff.mp hmy
  have hmxl : dist r m ≤ dist r x.val := by linarith [dist_nonneg (x := m) (y := x.val)]
  have hmyl : dist (cRoot E y.val) m ≤ dist (cRoot E y.val) y.val := by
    linarith [dist_nonneg (x := m) (y := y.val)]
  have hrxm : rayPt E x (dist r m) = m := eq_of_mem_metricSegment_of_dist_eq
    (clampedRay_mem_metricSegment _ _ _) hmx (dist_compRoot_rayPt E x hm1.le hmxl)
  have hrym : rayPt E y (dist (cRoot E y.val) m) = m := eq_of_mem_metricSegment_of_dist_eq
    (clampedRay_mem_metricSegment _ _ _) hmy (dist_compRoot_rayPt E y hm1y.le hmyl)
  have hwx := w1Dist_sharpMeas_ray E _ x hm1 hmxl rfl
  rw [hrxm, w1Dist_symm (sharpMeas_isProb E m) (sharpMeas_isProb E x.val)] at hwx
  have hwy := w1Dist_sharpMeas_ray E _ y hm1y hmyl rfl; rw [hrym] at hwy
  have := w1Dist_triangle (sharpMeas_isProb E x.val) (sharpMeas_isProb E m)
      (sharpMeas_isProb E y.val)
  have hxy_d : dist x.val m + dist m y.val = dist x.val y.val := mem_metricSegment_iff.mp hm.2.2.2
  rw [dist_comm x.val m] at hxy_d; linarith

private lemma w1Dist_sharpMeas_to_mem (E : TreeEnv T) (x : OutPt E) {s : T} (hs : s ∈ E.S) :
    w1Dist (sharpMeas E x.val) (sharpMeas E s) ≤ (2727 / 400 : ℝ) * dist x.val s := by
  obtain ⟨hk0, hk1, hk2, heq⟩ := sharpMeas_of_notMem E x.property
  rw [sharpMeas_of_mem E hs, heq]; set k := ⌊tauCoord E x / alphaConst⌋
  have h_top : tauCoord E x < ((k + 1 : ℤ) : ℝ) * alphaConst := by
    have hlt := (div_lt_iff₀ alphaConst_pos).mp (Int.lt_floor_add_one (tauCoord E x / alphaConst))
    push_cast at hlt ⊢; exact hlt
  have h_at : ∀ {m : ℤ} (hm : (m : ℝ) * alphaConst ≤ tauCoord E x), ((k - 2 : ℤ) : ℝ) ≤ m →
      dist (sharpAtom E x m hm) s ≤ (2727 / 400 : ℝ) * dist x.val s := fun {m} hm hmk ↦ by
    let Lx := dist (cRoot E x.val) x.val
    obtain ⟨hda, hdz⟩ := dist_nearPt_ancTau_and_rayPt E x hm (ancTauTime_mem E x hm).2
    have hrl : rayPt E x Lx = x.val := by rw [rayPt, clampedRay_of_dist_le _ _ le_rfl]
    rw [phi_self] at hda hdz
    change dist (sharpAtom E x m hm) (ancTau E x ((m : ℝ) * alphaConst) hm).val ≤
      (1 + 1 / 100 : ℝ) * Real.exp (tauCoord E x - (m : ℝ) * alphaConst) * distProfile E x Lx at hda
    change dist (ancTau E x ((m : ℝ) * alphaConst) hm).val (rayPt E x Lx) ≤
      (Real.exp (tauCoord E x - (m : ℝ) * alphaConst) - 1) * distProfile E x Lx at hdz
    rw [hrl] at hdz
    have hΔ : tauCoord E x - (m : ℝ) * alphaConst ≤ 3 * alphaConst := by
      have h1 := mul_le_mul_of_nonneg_right hmk alphaConst_pos.le; have h2 := h_top
      push_cast at h1 h2 ⊢; rw [sub_mul] at h1; rw [add_mul, one_mul] at h2; linarith
    have hexp := (Real.exp_le_exp.mpr hΔ).trans_eq exp_three_mul_alphaConst
    have hgx : distProfile E x Lx ≤ dist x.val s := by
      rw [distProfile, hrl]; exact infDist_le_dist_of_mem hs
    have hEg : Real.exp (tauCoord E x - (m : ℝ) * alphaConst) * distProfile E x Lx ≤
        (27 / 8 : ℝ) * distProfile E x Lx := mul_le_mul_of_nonneg_right hexp infDist_nonneg
    rw [mul_assoc] at hda; rw [sub_one_mul] at hdz
    have := dist_triangle4 (sharpAtom E x m hm) (ancTau E x ((m : ℝ) * alphaConst) hm).val x.val s
    have : 0 ≤ distProfile E x Lx := infDist_nonneg; linarith
  let μ := threeAtom (sharpAtom E x (k - 2) hk2) (sharpAtom E x (k - 1) hk1)
    (sharpAtom E x k hk0) (weightFn (tauCoord E x - (k : ℝ) * alphaConst))
  have hprob : IsProb μ := threeAtom_isProb _ _ _ (weightFn_nonneg_of_nonneg (sub_nonneg.mpr hk0))
    (weightFn_le_one_of_le (by
      have ht := h_top; push_cast at ht; rw [add_mul, one_mul] at ht; linarith))
  have h0 := h_at hk2 le_rfl; have h1 := h_at hk1 (by push_cast; linarith)
  have h2 := h_at hk0 (by push_cast; linarith)
  change w1Dist μ (Finsupp.single s (1 : ℝ)) ≤ (2727 / 400 : ℝ) * dist x.val s
  refine (w1Dist_single_right hprob s).trans ?_
  classical
  calc ∑ a ∈ μ.support, μ a * dist a s
      ≤ ∑ a ∈ μ.support, μ a * ((2727 / 400 : ℝ) * dist x.val s) :=
        Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left (by
          have hm := threeAtom_support_subset _ _ _ _ ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl <;> [exact h0; exact h1; exact h2]) (hprob.1 a)
    _ = (2727 / 400 : ℝ) * dist x.val s := by rw [← Finset.sum_mul, hprob.2, one_mul]

private lemma w1Dist_sharpMeas_diff_comp (E : TreeEnv T) {x y : OutPt E}
    (hrel : ¬ (compSetoid E.S).r x y) :
    w1Dist (sharpMeas E x.val) (sharpMeas E y.val) ≤ (2727 / 400 : ℝ) * dist x.val y.val := by
  obtain ⟨s, hs_seg, hsS⟩ : (metricSegment T x.val y.val ∩ E.S).Nonempty := by
    by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem; exact hrel hem
  have htri := w1Dist_triangle (sharpMeas_isProb E x.val) (sharpMeas_isProb E s)
    (sharpMeas_isProb E y.val)
  have hxs := w1Dist_sharpMeas_to_mem E x hsS; have hys := w1Dist_sharpMeas_to_mem E y hsS
  rw [w1Dist_symm (sharpMeas_isProb E y.val) (sharpMeas_isProb E s), dist_comm y.val s] at hys
  linarith [mem_metricSegment_iff.mp hs_seg]

private lemma w1Dist_sharpMeas_le (E : TreeEnv T) (x y : T) :
    w1Dist (sharpMeas E x) (sharpMeas E y) ≤ (2727 / 400 : ℝ) * dist x y := by
  by_cases hx : x ∈ E.S <;> by_cases hy : y ∈ E.S
  · rw [sharpMeas_of_mem E hx, sharpMeas_of_mem E hy]
    have h := w1Dist_single_right (isProb_single x) y
    rw [Finsupp.support_single x one_ne_zero, Finset.sum_singleton,
      Finsupp.single_eq_same, one_mul] at h
    exact h.trans (le_mul_of_one_le_left dist_nonneg (by norm_num))
  · rw [w1Dist_symm (sharpMeas_isProb E x) (sharpMeas_isProb E y), dist_comm]
    exact w1Dist_sharpMeas_to_mem E ⟨y, hy⟩ hx
  · exact w1Dist_sharpMeas_to_mem E ⟨x, hx⟩ hy
  · by_cases hrel : (compSetoid E.S).r ⟨x, hx⟩ ⟨y, hy⟩
    · exact w1Dist_sharpMeas_same_comp E (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) hrel
    · exact w1Dist_sharpMeas_diff_comp E (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) hrel

private lemma exists_lipschitz_extension_closed_pBanach_sharp (E : TreeEnv T) {X : Type*}
    [AddCommGroup X] [Module ℝ X] [Norm X] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hX : IsPBanachSpace X p) {L : ℝ} (hL : 0 ≤ L) {f : T → X}
    (hf : ∀ u ∈ E.S, ∀ v ∈ E.S, ‖f u - f v‖ ≤ L * dist u v) :
    ∃ F : T → X, Set.EqOn F f E.S ∧
      ∀ x y : T, ‖F x - F y‖ ≤ (2727 / 400 : ℝ) * (9 : ℝ) ^ (1 / p - 1) * L * dist x y := by
  let F : T → X := fun x ↦ evalMeas f (sharpMeas E x)
  refine ⟨F, fun x hx ↦ by dsimp only [F]; rw [sharpMeas_of_mem E hx, evalMeas_single],
    fun x y ↦ (pBanach_eval_sub_le hp0 hp1 hX hL hf (sharpMeas_isProb E x) (sharpMeas_isProb E y)
      (sharpMeas_support_subset E x) (sharpMeas_support_subset E y)
      (sharpMeas_card_le E x) (sharpMeas_card_le E y)).trans
      ((mul_le_mul_of_nonneg_left (w1Dist_sharpMeas_le E x y) (by positivity)).trans_eq
        (by ring))⟩

end SharpMeasure

end ThreeAtomExtension

/-! ### 6. Main Quantitative Extension Theorems and Witness -/

/-- **Sharp quantitative Lipschitz extension from real trees into `p`-Banach spaces**. -/
theorem exists_lipschitz_extension_pBanach_sharp {T : Type u} {X : Type v}
    [MetricSpace T] [_root_.Metric.IsRealTree T] [AddCommGroup X] [Module ℝ X] [Norm X]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hX : IsPBanachSpace X p)
    {S : Set T} {L : ℝ} (hL : 0 ≤ L) {f : T → X}
    (hf : ∀ u ∈ S, ∀ v ∈ S, ‖f u - f v‖ ≤ L * dist u v) :
    ∃ F : T → X, Set.EqOn F f S ∧
      ∀ x y : T, ‖F x - F y‖ ≤ (2727 / 400 : ℝ) * (9 : ℝ) ^ (1 / p - 1) * L * dist x y := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨0, Set.eqOn_empty 0 f, fun _ _ ↦ by
      simp only [Pi.zero_apply, sub_self, hX.norm_zero]; positivity⟩
  · obtain ⟨g, hg_eq, hg_lip⟩ := exists_closure_lipschitz_extension hp0 hX hL hf
    obtain ⟨F, hF_eq, hF_lip⟩ := exists_lipschitz_extension_closed_pBanach_sharp
      ⟨closure S, isClosed_closure, hS.closure, hS.some,
        subset_closure hS.some_mem⟩ hp0 hp1 hX hL hg_lip
    exact ⟨F, (hF_eq.mono subset_closure).trans hg_eq, hF_lip⟩

/-- **Quantitative Lipschitz extension from real trees into `p`-Banach spaces with explicit
factor `7 * (12 : ℝ) ^ (1 / p - 1)`**. -/
theorem exists_lipschitz_extension_pBanach_bimaConst {T : Type u} {X : Type v}
    [MetricSpace T] [_root_.Metric.IsRealTree T] [AddCommGroup X] [Module ℝ X] [Norm X]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hX : IsPBanachSpace X p)
    {S : Set T} {L : ℝ} (hL : 0 ≤ L) {f : T → X}
    (hf : ∀ u ∈ S, ∀ v ∈ S, ‖f u - f v‖ ≤ L * dist u v) :
    ∃ F : T → X, Set.EqOn F f S ∧
      ∀ x y : T, ‖F x - F y‖ ≤ 7 * (12 : ℝ) ^ (1 / p - 1) * L * dist x y := by
  obtain ⟨F, hF_eq, hF_lip⟩ := exists_lipschitz_extension_pBanach_sharp hp0 hp1 hX hL hf
  have hexp : 0 ≤ 1 / p - 1 := sub_nonneg.mpr ((one_le_div hp0).mpr hp1)
  refine ⟨F, hF_eq, fun x y ↦ (hF_lip x y).trans ?_⟩
  have hconst : (2727 / 400 : ℝ) * (9 : ℝ) ^ (1 / p - 1) ≤ 7 * (12 : ℝ) ^ (1 / p - 1) :=
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) (by norm_num) hexp) (by norm_num))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst hL) dist_nonneg).trans_eq
    (by ring)

-- Non-vacuous witness on `ℝ` (`IsRealTree ℝ`) into `NormedSpace.EllHalfTwo`.
example : ∃ F : ℝ → EllHalfTwo,
    Set.EqOn F (fun t ↦ t • EllHalfTwo.e₁) ({0, 1} : Set ℝ) ∧ ∀ x y : ℝ,
      ‖F x - F y‖ ≤ (2727 / 400 : ℝ) * (9 : ℝ) ^ (1 / (1 / 2 : ℝ) - 1) * 1 * dist x y := by
  refine exists_lipschitz_extension_pBanach_sharp (T := ℝ) (X := EllHalfTwo)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    isPBanachSpace_ellHalfTwo (L := 1) zero_le_one fun u _ v _ ↦ ?_
  rw [← sub_smul, isPBanachSpace_ellHalfTwo.norm_smul, EllHalfTwo.norm_e₁, mul_one, one_mul,
    Real.dist_eq]

end PaperLib.Metric.IsRealTree
