/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.MetricSpace.Contracting
import PaperLib.Analysis.NormedSpace.BasicSequence

/-!
# Bessaga's Noncomplete Norm, Point-Deleting Homeomorphism, and Sphere–Hyperplane Theorem

This module formalizes Bessaga's topological equivalence theorems for infinite-dimensional Banach
spaces under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on
Mazur's basic sequence theorem
(`NormedSpace.exists_schauderBasis_subspace_of_not_finiteDimensional`):

1. **Bessaga's noncomplete norm and piecewise-linear half-ray** (`exists_bessagaData`): inside
   any infinite-dimensional real Banach space `H`, using a normalized Schauder basic sequence
   `(eₙ)` on a closed subspace `Y` and Hahn–Banach extensions `(Fₙ)` of its coordinate
   functionals, we build a continuous norm-like functional `ω : H → ℝ` with `ω ≤ ‖·‖`
   such that a piecewise-linear curve `bessagaCurve` maps `(0, ∞)` into `H` with `ω`-Lipschitz
   constant `≤ 1 / 2` and vanishes for `t ≥ 1`, while `(bessagaCurve (2 ^ (-n)))` escapes
   `ω`-completeness.
2. **Bessaga's point-deleting (punctured-space) homeomorphism**: via the Banach fixed-point theorem
   on `[0, ∞)` (`ContractingWith`), `w ↦ w - bessagaCurve (ω w)` gives a homeomorphism
   `{ w : H // w ≠ 0 } ≃ₜ H` equal to the identity outside `{ w | ω w < 1 }`. Over
   `[RCLike 𝕜]`, this gives `({x₀}ᶜ : Set E) ≃ₜ E` for any infinite-dimensional
   `𝕜`-Banach space `E` and any `x₀ : E`.
3. **Bessaga's sphere–hyperplane homeomorphism**: combining stereographic projection on the
   product `Bessaga` sphere `{(y, t) ∈ H × ℝ | √(ω y ^ 2 + t ^ 2) = 1}` with radial
   normalization and the point-deleting homeomorphism gives `Metric.sphere x₀ r ≃ₜ ker φ` for
   every nonzero `φ : StrongDual ℝ E`, `x₀ : E`, and `0 < r` in any infinite-dimensional real
   Banach space `E`.
4. **Non-vacuity and sharpness**: concrete witnesses on `lp (fun _ : ℕ ↦ ℝ) 2` and
   finite-dimensional sharpness counterexamples on `ℝ`.

## Main results

* `PaperLib.TopologicalSpace.nonempty_compl_zero_homeomorph_of_not_finiteDimensional`:
  `Nonempty ({ x : E // x ≠ 0 } ≃ₜ E)` for every infinite-dimensional real Banach space `E`.
* `PaperLib.TopologicalSpace.nonempty_compl_singleton_homeomorph_of_not_finiteDimensional`:
  `Nonempty (({x₀}ᶜ : Set E) ≃ₜ E)` for every infinite-dimensional Banach space `E` over
  `[RCLike 𝕜]`.
* `PaperLib.TopologicalSpace.nonempty_sphere_homeomorph_of_cle_prod_real`:
  `Nonempty (Metric.sphere (0 : E) 1 ≃ₜ H)` whenever `E ≃L[ℝ] H × ℝ` with `H`
  infinite-dimensional.
* `PaperLib.TopologicalSpace.nonempty_sphere_homeomorph_ker_of_not_finiteDimensional`:
  `Nonempty (Metric.sphere x₀ r ≃ₜ LinearMap.ker (φ : E →ₗ[ℝ] ℝ))` for every nonzero
  `φ : StrongDual ℝ E`, `x₀ : E`, and `0 < r` in an infinite-dimensional real Banach space `E`.
* `PaperLib.TopologicalSpace.nonempty_compl_zero_homeomorph_lp_two`,
  `PaperLib.TopologicalSpace.nonempty_sphere_homeomorph_ker_lp_two`: concrete witnesses on
  `lp (fun _ : ℕ ↦ ℝ) 2`.
* `PaperLib.TopologicalSpace.not_nonempty_compl_zero_homeomorph_real`,
  `PaperLib.TopologicalSpace.not_nonempty_sphere_homeomorph_ker_real`: sharpness counterexamples on
  `ℝ`.

## References

* C. Bessaga and A. Pełczyński, *Selected Topics in Infinite-Dimensional Topology*, Monografie
  Matematyczne **58**, PWN, Warsaw, 1975.
* V. L. Klee, *Convex bodies and periodic homeomorphisms in Hilbert space*, Trans. Amer. Math. Soc.
  **74** (1953), 10–43, `doi:10.1090/s0002-9947-1953-0054850-x`.
-/

public section

open Filter Function Metric Set Topology
open scoped BigOperators ENNReal NNReal

namespace PaperLib.TopologicalSpace

universe u v

/-! ### 1. Bessaga's Noncomplete Norm from a Basic Sequence -/

section BessagaNorm

private structure BessagaData (H : Type u) where
  e : ℕ → H
  a : ℕ → ℝ
  c : ℕ → ℝ
  ω : H → ℝ

private def IsBessagaData {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (d : BessagaData H) : Prop :=
  (∀ n : ℕ, 0 < d.a n) ∧
  (∀ n : ℕ, 0 < d.c n) ∧
  (∀ n : ℕ, d.c n * d.a n ≤ (2 : ℝ) ^ (-(2 * n + 4 : ℤ))) ∧
  (∀ x : H, 0 ≤ d.ω x) ∧
  (∀ x : H, d.ω x ≤ ‖x‖) ∧
  (∀ x y : H, d.ω (x + y) ≤ d.ω x + d.ω y) ∧
  (∀ (r : ℝ) (x : H), d.ω (r • x) = |r| * d.ω x) ∧
  (∀ n : ℕ, d.ω (d.e n) ≤ d.c n) ∧
  Continuous d.ω ∧
  (∀ x : H, d.ω x = 0 → x = 0) ∧
  (∀ z : H,
    ¬ Tendsto (fun n ↦ d.ω ((∑ k ∈ Finset.range n, d.a k • d.e k) - z)) atTop (𝓝 0))

private lemma IsBessagaData.ha_pos {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : BessagaData H} (hd : IsBessagaData d) (n : ℕ) : 0 < d.a n := hd.1 n

private lemma IsBessagaData.hc_pos {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : BessagaData H} (hd : IsBessagaData d) (n : ℕ) : 0 < d.c n := hd.2.1 n

private lemma IsBessagaData.hca_le {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : BessagaData H} (hd : IsBessagaData d) (n : ℕ) :
    d.c n * d.a n ≤ (2 : ℝ) ^ (-(2 * n + 4 : ℤ)) := hd.2.2.1 n

private lemma IsBessagaData.hω_nonneg {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : BessagaData H} (hd : IsBessagaData d) (x : H) : 0 ≤ d.ω x := hd.2.2.2.1 x

private lemma IsBessagaData.hω_le_norm {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : BessagaData H} (hd : IsBessagaData d) (x : H) : d.ω x ≤ ‖x‖ := hd.2.2.2.2.1 x

private lemma IsBessagaData.hω_add {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : BessagaData H} (hd : IsBessagaData d) (x y : H) : d.ω (x + y) ≤ d.ω x + d.ω y :=
  hd.2.2.2.2.2.1 x y

private lemma IsBessagaData.hω_smul {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : BessagaData H} (hd : IsBessagaData d) (r : ℝ) (x : H) : d.ω (r • x) = |r| * d.ω x :=
  hd.2.2.2.2.2.2.1 r x

private lemma IsBessagaData.hω_e {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : BessagaData H} (hd : IsBessagaData d) (n : ℕ) : d.ω (d.e n) ≤ d.c n :=
  hd.2.2.2.2.2.2.2.1 n

private lemma IsBessagaData.hω_cont {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : BessagaData H} (hd : IsBessagaData d) : Continuous d.ω :=
  hd.2.2.2.2.2.2.2.2.1

private lemma IsBessagaData.hω_eq_zero {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : BessagaData H} (hd : IsBessagaData d) (x : H) : d.ω x = 0 → x = 0 :=
  hd.2.2.2.2.2.2.2.2.2.1 x

private lemma IsBessagaData.hno_limit {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : BessagaData H} (hd : IsBessagaData d) (z : H) :
    ¬ Tendsto (fun n ↦ d.ω ((∑ k ∈ Finset.range n, d.a k • d.e k) - z)) atTop (𝓝 0) :=
  hd.2.2.2.2.2.2.2.2.2.2 z

private lemma IsBessagaData.hω_zero {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : BessagaData H} (hd : IsBessagaData d) : d.ω 0 = 0 :=
  le_antisymm (by simpa using hd.hω_le_norm 0) (hd.hω_nonneg 0)

private lemma IsBessagaData.hω_sub_abs {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : BessagaData H} (hd : IsBessagaData d) (x y : H) :
    |d.ω x - d.ω y| ≤ d.ω (x - y) := by
  have hneg : d.ω (y - x) = d.ω (x - y) := by
    rw [show y - x = (-1 : ℝ) • (x - y) by rw [neg_one_smul, neg_sub], hd.hω_smul]
    simp
  rw [abs_sub_le_iff]
  constructor
  · have h1 := hd.hω_add (x - y) y
    rw [sub_add_cancel] at h1
    linarith
  · have h1 := hd.hω_add (y - x) x
    rw [sub_add_cancel, hneg] at h1
    linarith

private lemma finsupp_sum_le_add {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n)
    (t₁ t₂ : ℕ →₀ ℝ) :
    ((t₁ + t₂).sum fun k a ↦ c k * |a|) ≤
      (t₁.sum fun k a ↦ c k * |a|) + (t₂.sum fun k a ↦ c k * |a|) := by
  classical
  let S := t₁.support ∪ t₂.support
  have h12 : ((t₁ + t₂).sum fun k a ↦ c k * |a|) = ∑ k ∈ S, c k * |(t₁ + t₂) k| :=
    Finsupp.sum_of_support_subset _ Finsupp.support_add _ (fun _ _ ↦ by simp)
  have h1 : (t₁.sum fun k a ↦ c k * |a|) = ∑ k ∈ S, c k * |t₁ k| :=
    Finsupp.sum_of_support_subset _ Finset.subset_union_left _ (fun _ _ ↦ by simp)
  have h2 : (t₂.sum fun k a ↦ c k * |a|) = ∑ k ∈ S, c k * |t₂ k| :=
    Finsupp.sum_of_support_subset _ Finset.subset_union_right _ (fun _ _ ↦ by simp)
  rw [h12, h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  calc c k * |(t₁ + t₂) k| = c k * |t₁ k + t₂ k| := rfl
    _ ≤ c k * (|t₁ k| + |t₂ k|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) (hc k)
    _ = c k * |t₁ k| + c k * |t₂ k| := by ring

private lemma finsupp_sum_smul {c : ℕ → ℝ} (r : ℝ) (t : ℕ →₀ ℝ) :
    ((r • t).sum fun k a ↦ c k * |a|) = |r| * (t.sum fun k a ↦ c k * |a|) := by
  classical
  have h1 : ((r • t).sum fun k a ↦ c k * |a|) = ∑ k ∈ t.support, c k * |(r • t) k| :=
    Finsupp.sum_of_support_subset _ Finsupp.support_smul _ (fun _ _ ↦ by simp)
  rw [h1, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul]
  ring

private lemma exists_bessagaData {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (hH : ¬ FiniteDimensional ℝ H) :
    ∃ d : BessagaData H, IsBessagaData d := by
  classical
  obtain ⟨Y, sb, _, hY_closed, -, -, -⟩ :=
    _root_.NormedSpace.exists_schauderBasis_subspace_of_not_finiteDimensional hH
  let e : ℕ → H := fun n ↦ (sb n : H)
  let F : ℕ → StrongDual ℝ H := fun n ↦ (exists_extension_norm_eq Y (sb.coord n)).choose
  have hF_ext : ∀ n (y : Y), F n (y : H) = sb.coord n y := fun n y ↦
    (exists_extension_norm_eq Y (sb.coord n)).choose_spec.1 y
  let a : ℕ → ℝ := fun n ↦ (n + 1 : ℝ) * (‖F n‖ + 1)
  have ha_pos : ∀ n, 0 < a n := fun n ↦ by positivity
  let c : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (-(2 * n + 4 : ℤ)) / (a n + 1)
  have hc_pos : ∀ n, 0 < c n := fun n ↦ by positivity
  have hc_nonneg : ∀ n, 0 ≤ c n := fun n ↦ (hc_pos n).le
  have hca_le : ∀ n, c n * a n ≤ (2 : ℝ) ^ (-(2 * n + 4 : ℤ)) := fun n ↦ by
    have ha0 : 0 ≤ a n := (ha_pos n).le
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (-(2 * n + 4 : ℤ)) by positivity]
  let lcombY : (ℕ →₀ ℝ) →ₗ[ℝ] Y := Finsupp.linearCombination ℝ sb.basis
  let lcomb : (ℕ →₀ ℝ) →ₗ[ℝ] H := Y.subtype.comp lcombY
  let ωterm (x : H) (t : ℕ →₀ ℝ) : ℝ := ‖x - lcomb t‖ + t.sum fun k r ↦ c k * |r|
  let ω (x : H) : ℝ := sInf (Set.range (ωterm x))
  have hω_bdd : ∀ x, BddBelow (Set.range (ωterm x)) := fun x ↦ ⟨0, by
    rintro _ ⟨t, rfl⟩
    exact add_nonneg (norm_nonneg _)
      (Finsupp.sum_nonneg fun k _ ↦ mul_nonneg (hc_nonneg k) (abs_nonneg _))⟩
  have hω_le : ∀ x t, ω x ≤ ωterm x t := fun x t ↦ csInf_le (hω_bdd x) ⟨t, rfl⟩
  have hω_le_norm : ∀ x, ω x ≤ ‖x‖ := fun x ↦ by simpa [ωterm] using hω_le x 0
  have hω_nonneg : ∀ x, 0 ≤ ω x := fun x ↦ le_csInf ⟨‖x‖, 0, by simp [ωterm]⟩ (by
    rintro _ ⟨t, rfl⟩
    exact add_nonneg (norm_nonneg _)
      (Finsupp.sum_nonneg fun k _ ↦ mul_nonneg (hc_nonneg k) (abs_nonneg _)))
  have hω_add : ∀ x y, ω (x + y) ≤ ω x + ω y := fun x y ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨_, ⟨tx, rfl⟩, htx⟩ := exists_lt_of_csInf_lt
      (Set.range_nonempty _) (lt_add_of_pos_right (ω x) (half_pos hε))
    obtain ⟨_, ⟨ty, rfl⟩, hty⟩ := exists_lt_of_csInf_lt
      (Set.range_nonempty _) (lt_add_of_pos_right (ω y) (half_pos hε))
    calc ω (x + y) ≤ ωterm (x + y) (tx + ty) := hω_le _ _
      _ = ‖(x - lcomb tx) + (y - lcomb ty)‖ +
          ((tx + ty).sum fun k r ↦ c k * |r|) := by
          change ‖x + y - lcomb (tx + ty)‖ + _ = _
          rw [map_add]; congr 2; abel
      _ ≤ (‖x - lcomb tx‖ + ‖y - lcomb ty‖) +
          ((tx.sum fun k r ↦ c k * |r|) + (ty.sum fun k r ↦ c k * |r|)) :=
          add_le_add (norm_add_le _ _) (finsupp_sum_le_add hc_nonneg tx ty)
      _ = ωterm x tx + ωterm y ty := by ring
      _ ≤ ω x + ω y + ε := by linarith
  have hω_smul : ∀ (r : ℝ) (x : H), ω (r • x) = |r| * ω x := fun r x ↦ by
    by_cases hr : r = 0
    · subst hr
      have h0 : ω 0 ≤ 0 := (hω_le_norm 0).trans (by simp)
      simp [le_antisymm h0 (hω_nonneg 0)]
    · have hle : ∀ s : ℝ, s ≠ 0 → ∀ z : H,
          ω (s • z) ≤ |s| * ω z := fun s hs z ↦ by
        have hs_pos : 0 < |s| := abs_pos.mpr hs
        refine le_of_mul_le_mul_left ?_ (inv_pos.mpr hs_pos)
        rw [← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul]
        refine le_csInf (Set.range_nonempty _) ?_
        rintro _ ⟨t, rfl⟩
        have hsm : ω (s • z) ≤ ωterm (s • z) (s • t) := hω_le _ _
        have heq : ωterm (s • z) (s • t) = |s| * ωterm z t := by
          simp only [ωterm, map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, finsupp_sum_smul]
          ring
        rw [heq] at hsm
        calc |s|⁻¹ * ω (s • z) ≤ |s|⁻¹ * (|s| * ωterm z t) := by gcongr
          _ = ωterm z t := by rw [← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul]
      refine le_antisymm (hle r hr x) ?_
      have hinv := hle r⁻¹ (inv_ne_zero hr) (r • x)
      rw [inv_smul_smul₀ hr, abs_inv] at hinv
      calc ω (r • x) = |r| * (|r|⁻¹ * ω (r • x)) := by
            rw [← mul_assoc, mul_inv_cancel₀ (abs_pos.mpr hr).ne', one_mul]
        _ ≥ |r| * ω x := by gcongr
  have hω_e : ∀ n, ω (e n) ≤ c n := fun n ↦ by
    have hle_n := hω_le (e n) (Finsupp.single n 1)
    have hlt : lcomb (Finsupp.single n 1) = e n := by
      simp [lcomb, lcombY, e, Finsupp.linearCombination_single]
    have hsum1 : ((Finsupp.single n (1 : ℝ)).sum fun k r ↦ c k * |r|) = c n := by simp
    simpa [ωterm, hlt, hsum1] using hle_n
  have hω_sub_abs : ∀ x y, |ω x - ω y| ≤ ω (x - y) := fun x y ↦ by
    have hneg : ω (y - x) = ω (x - y) := by
      rw [show y - x = (-1 : ℝ) • (x - y) by rw [neg_one_smul, neg_sub], hω_smul]
      simp
    rw [abs_sub_le_iff]
    constructor
    · have h1 := hω_add (x - y) y; rw [sub_add_cancel] at h1; linarith
    · have h1 := hω_add (y - x) x; rw [sub_add_cancel, hneg] at h1; linarith
  have hω_cont : Continuous ω :=
    continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun {y} hy ↦ by
        rw [Real.dist_eq]
        rw [dist_eq_norm] at hy
        exact lt_of_le_of_lt ((hω_sub_abs y x).trans (hω_le_norm (y - x))) hy⟩
  have hω_eq_zero : ∀ x, ω x = 0 → x = 0 := fun x hx ↦ by
    have happrox : ∀ m : ℕ, ∃ t : ℕ →₀ ℝ,
        ωterm x t < ((m + 1 : ℝ)⁻¹) := fun m ↦ by
      have hm : ω x < ((m + 1 : ℝ)⁻¹) := by rw [hx]; positivity
      obtain ⟨_, ⟨t, rfl⟩, ht⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hm
      exact ⟨t, ht⟩
    choose tm htm using happrox
    have hlt_inv : ∀ m : ℕ, ‖x - lcomb (tm m)‖ < ((m + 1 : ℝ)⁻¹) := fun m ↦ by
      have hsum_nonneg : 0 ≤ (tm m).sum fun k r ↦ c k * |r| :=
        Finsupp.sum_nonneg fun k _ ↦ mul_nonneg (hc_nonneg k) (abs_nonneg _)
      linarith [htm m]
    have htend_lcomb : Tendsto (fun m ↦ lcomb (tm m)) atTop (𝓝 x) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
      refine ⟨M, fun m hm ↦ ?_⟩
      rw [dist_comm, dist_eq_norm]
      have hle_M : (m + 1 : ℝ)⁻¹ ≤ 1 / ((M : ℝ) + 1) := by rw [one_div]; gcongr
      exact lt_of_lt_of_le (hlt_inv m) (hle_M.trans hM.le)
    have hx_Y : x ∈ (Y : Set H) :=
      hY_closed.mem_of_tendsto htend_lcomb (Eventually.of_forall fun m ↦ (lcombY (tm m)).property)
    let xY : Y := ⟨x, hx_Y⟩
    have hx_fk : ∀ k : ℕ, sb.coord k xY = 0 := fun k ↦ by
      have htend_fk : Tendsto (fun m ↦ sb.coord k (lcombY (tm m))) atTop (𝓝 (sb.coord k xY)) :=
        (sb.coord k).continuous.continuousAt.tendsto.comp
          (tendsto_subtype_rng.mpr htend_lcomb)
      have hval_tm : ∀ m, sb.coord k (lcombY (tm m)) = tm m k := fun m ↦ by
        simp only [lcombY, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
          smul_eq_mul, sb.ortho, Pi.single_apply]
        by_cases hk : k ∈ (tm m).support
        · simp [hk]
        · rw [Finsupp.notMem_support_iff.mp hk]
          exact Finset.sum_eq_zero fun i hi ↦ by
            have hne : k ≠ i := fun heq ↦ hk (heq ▸ hi)
            simp [hne]
      have htend_tm0 : Tendsto (fun m ↦ tm m k) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨M, hM⟩ := exists_nat_one_div_lt (mul_pos (hc_pos k) hε)
        refine ⟨M, fun m hm ↦ ?_⟩
        rw [Real.dist_eq, sub_zero]
        have hck : c k * |tm m k| ≤ (tm m).sum fun j r ↦ c j * |r| := by
          by_cases hk : k ∈ (tm m).support
          · exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (hc_nonneg j) (abs_nonneg _)) hk
          · rw [Finsupp.notMem_support_iff.mp hk, abs_zero, mul_zero]
            exact Finsupp.sum_nonneg fun j _ ↦ mul_nonneg (hc_nonneg j) (abs_nonneg _)
        have hck_lt : c k * |tm m k| < (m + 1 : ℝ)⁻¹ := by
          linarith [htm m, norm_nonneg (x - lcomb (tm m))]
        have hle_M : (m + 1 : ℝ)⁻¹ ≤ 1 / ((M : ℝ) + 1) := by rw [one_div]; gcongr
        exact lt_of_mul_lt_mul_left (hck_lt.trans_le (hle_M.trans hM.le)) (hc_nonneg k)
      exact tendsto_nhds_unique (htend_fk.congr hval_tm) htend_tm0
    have hexp := sb.expansion xY
    rw [HasSum, SummationFilter.conditional_filter_eq_map_range, Filter.tendsto_map'_iff] at hexp
    simp only [Function.comp_def, hx_fk, zero_smul, Finset.sum_const_zero] at hexp
    exact (congr_arg Subtype.val (tendsto_nhds_unique tendsto_const_nhds hexp)).symm
  have hno_limit : ∀ z : H,
      ¬ Tendsto (fun n ↦ ω ((∑ k ∈ Finset.range n, a k • e k) - z)) atTop (𝓝 0) := by
    intro z hlim
    obtain ⟨k, hk⟩ := exists_nat_gt ‖z‖
    have hFz : |F k z| < a k := by
      calc |F k z| = ‖F k z‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖F k‖ * ‖z‖ := (F k).le_opNorm z
        _ < (‖F k‖ + 1) * (k + 1 : ℝ) := by
            have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
            nlinarith [norm_nonneg (F k)]
        _ = a k := by ring
    let C : ℝ := max ((c k)⁻¹) (‖F k‖ + 1)
    have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have hlower : ∀ n, k < n →
        (a k - |F k z|) / C ≤ ω ((∑ j ∈ Finset.range n, a j • e j) - z) := by
      intro n hkn
      rw [div_le_iff₀ hC_pos]
      refine le_of_mul_le_mul_right ?_ (inv_pos.mpr hC_pos)
      rw [mul_assoc, mul_inv_cancel₀ hC_pos.ne', mul_one, ← div_eq_mul_inv]
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨t, rfl⟩
      rw [div_le_iff₀ hC_pos]
      have hFk_s : F k (∑ j ∈ Finset.range n, a j • e j) = a k := by
        calc F k (∑ j ∈ Finset.range n, a j • e j)
            = ∑ j ∈ Finset.range n, a j * F k (e j) := by simp [map_sum, map_smul, smul_eq_mul]
          _ = ∑ j ∈ Finset.range n, a j * (if j = k then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [show F k (e j) = sb.coord k (sb j) from hF_ext k (sb j), sb.ortho k j]
              by_cases hjk : j = k <;> simp [hjk]
          _ = a k := by simp [Finset.mem_range.mpr hkn]
      have hFk_t : F k (lcomb t) = t k := by
        change F k (Y.subtype (lcombY t)) = t k
        rw [Y.coe_subtype, hF_ext k]
        simp only [lcombY, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
          smul_eq_mul, sb.ortho, Pi.single_apply]
        by_cases hk_sup : k ∈ t.support
        · simp [hk_sup]
        · rw [Finsupp.notMem_support_iff.mp hk_sup]
          exact Finset.sum_eq_zero fun j hj ↦ by
            have hne : k ≠ j := fun heq ↦ hk_sup (heq ▸ hj)
            simp [hne]
      have hdiff : |a k - F k z - t k| ≤
          ‖F k‖ * ‖((∑ j ∈ Finset.range n, a j • e j) - z) - lcomb t‖ := by
        have heq : a k - F k z - t k =
            F k (((∑ j ∈ Finset.range n, a j • e j) - z) - lcomb t) := by
          rw [map_sub, map_sub, hFk_s, hFk_t]
        rw [heq]
        exact (Real.norm_eq_abs _).symm ▸ (F k).le_opNorm _
      have htk_le : |t k| ≤ (c k)⁻¹ * (t.sum fun j r ↦ c j * |r|) := by
        have h1 : c k * |t k| ≤ t.sum fun j r ↦ c j * |r| := by
          by_cases hk_sup : k ∈ t.support
          · exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (hc_nonneg j) (abs_nonneg _)) hk_sup
          · rw [Finsupp.notMem_support_iff.mp hk_sup, abs_zero, mul_zero]
            exact Finsupp.sum_nonneg fun j _ ↦ mul_nonneg (hc_nonneg j) (abs_nonneg _)
        calc |t k| = (c k)⁻¹ * (c k * |t k|) := by
              rw [← mul_assoc, inv_mul_cancel₀ (hc_pos k).ne', one_mul]
          _ ≤ (c k)⁻¹ * (t.sum fun j r ↦ c j * |r|) := by gcongr
      have hsum_nn : 0 ≤ t.sum fun j r ↦ c j * |r| :=
        Finsupp.sum_nonneg fun j _ ↦ mul_nonneg (hc_nonneg j) (abs_nonneg _)
      have hC1 : ‖F k‖ ≤ C := (le_add_of_nonneg_right (by norm_num)).trans (le_max_right _ _)
      have hC2 : (c k)⁻¹ ≤ C := le_max_left _ _
      calc a k - |F k z| ≤ |a k - F k z| := by
            linarith [le_abs_self (a k - F k z), le_abs_self (F k z),
              neg_le_abs (F k z), sub_le_sub_left (le_abs_self (F k z)) (a k)]
        _ ≤ |a k - F k z - t k| + |t k| := by
            simpa [sub_add_cancel] using abs_add_le (a k - F k z - t k) (t k)
        _ ≤ ‖F k‖ * ‖((∑ j ∈ Finset.range n, a j • e j) - z) - lcomb t‖ +
              (c k)⁻¹ * (t.sum fun j r ↦ c j * |r|) := add_le_add hdiff htk_le
        _ ≤ C * ‖((∑ j ∈ Finset.range n, a j • e j) - z) - lcomb t‖ +
              C * (t.sum fun j r ↦ c j * |r|) := by gcongr
        _ = ωterm ((∑ j ∈ Finset.range n, a j • e j) - z) t * C := by dsimp [ωterm]; ring
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N, hN⟩ := hlim ((a k - |F k z|) / C) (div_pos (sub_pos.mpr hFz) hC_pos)
    have hn_lt := hN (max N (k + 1)) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hω_nonneg _)] at hn_lt
    have hn_ge :=
      hlower (max N (k + 1)) (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _))
    linarith
  exact ⟨⟨e, a, c, ω⟩, ha_pos, hc_pos, hca_le, hω_nonneg, hω_le_norm, hω_add, hω_smul,
    hω_e, hω_cont, hω_eq_zero, hno_limit⟩

end BessagaNorm

/-! ### 2. Piecewise-Linear Curve and Point-Deleting Homeomorphism -/

section PointDeleting

private lemma abs_clamp_sub_le (x y : ℝ) :
    |max 0 (min 1 x) - max 0 (min 1 y)| ≤ |x - y| := by
  grind

private lemma geom_tail_quarter (N : ℕ) :
    ∑ n ∈ Finset.range N, (2 : ℝ) ^ (-(n + 3 : ℤ)) ≤ 1 / 4 := by
  have hterm : ∀ n : ℕ,
      (2 : ℝ) ^ (-(n + 3 : ℤ)) = (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ n := fun n ↦ by
    have h3 : (2 : ℝ) ^ (-(3 : ℤ)) = 1 / 8 := by norm_num
    have hn : (2 : ℝ) ^ (-(n : ℤ)) = (1 / 2 : ℝ) ^ n := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, ← one_div]
    rw [show -(n + 3 : ℤ) = (-3 : ℤ) + -(n : ℤ) by ring, zpow_add₀ (by norm_num), h3, hn]
  simp_rw [hterm, ← Finset.mul_sum]
  calc (1 / 8 : ℝ) * ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n
      ≤ (1 / 8 : ℝ) * 2 := by gcongr; exact sum_geometric_two_le N
    _ = 1 / 4 := by norm_num

private noncomputable def bessagaCurve {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (d : BessagaData H) (t : ℝ) : H :=
  if t ≤ 0 then 0 else ∑' n : ℕ,
    (max 0 (min 1 ((2 : ℝ) ^ (n + 1 : ℤ) * ((2 : ℝ) ^ (-(n : ℤ)) - t))) * d.a n) • d.e n

private lemma bessagaCurve_fin {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (d : BessagaData H) (N : ℕ) {t : ℝ} (ht : (2 : ℝ) ^ (-(N : ℤ)) ≤ t) :
    bessagaCurve d t = ∑ n ∈ Finset.range N,
      (max 0 (min 1 ((2 : ℝ) ^ (n + 1 : ℤ) * ((2 : ℝ) ^ (-(n : ℤ)) - t))) *
        d.a n) • d.e n := by
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht
  unfold bessagaCurve
  split_ifs with ht'
  · linarith
  · refine tsum_eq_sum fun n hn ↦ ?_
    have hn_ge : N ≤ n := not_lt.mp (Finset.mem_range.not.mp hn)
    have h2 : (2 : ℝ) ^ (-(n : ℤ)) ≤ (2 : ℝ) ^ (-(N : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hle : (2 : ℝ) ^ (n + 1 : ℤ) * ((2 : ℝ) ^ (-(n : ℤ)) - t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [h2.trans ht])
    rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle, zero_mul, zero_smul]

private lemma bessagaCurve_at_pow {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (d : BessagaData H) (N : ℕ) :
    bessagaCurve d ((2 : ℝ) ^ (-(N : ℤ))) = ∑ k ∈ Finset.range N, d.a k • d.e k := by
  rw [bessagaCurve_fin d N (le_refl _)]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_lt : n + 1 ≤ N := Finset.mem_range.mp hn
  have h2 : (2 : ℝ) ^ (-(N : ℤ)) ≤ (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hpow : (2 : ℝ) ^ (n + 1 : ℤ) *
      ((2 : ℝ) ^ (-(n : ℤ)) - (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) = 1 := by
    rw [mul_sub, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
    rw [show (n + 1 : ℤ) + -(n : ℤ) = 1 by ring,
      show (n + 1 : ℤ) + -((n + 1 : ℕ) : ℤ) = 0 by push_cast; ring]
    norm_num
  have hge : 1 ≤ (2 : ℝ) ^ (n + 1 : ℤ) *
      ((2 : ℝ) ^ (-(n : ℤ)) - (2 : ℝ) ^ (-(N : ℤ))) := by
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1 : ℤ) := by positivity
    calc (1 : ℝ) = _ := hpow.symm
      _ ≤ (2 : ℝ) ^ (n + 1 : ℤ) *
          ((2 : ℝ) ^ (-(n : ℤ)) - (2 : ℝ) ^ (-(N : ℤ))) := by gcongr
  rw [min_eq_left hge, max_eq_right zero_le_one, one_mul]

private lemma bessagaCurve_ge_one {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (d : BessagaData H) {t : ℝ} (ht : 1 ≤ t) :
    bessagaCurve d t = 0 := by
  simpa using bessagaCurve_fin d 0 (by simpa using ht)

private lemma bessagaCurve_contOn {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (d : BessagaData H) : ContinuousOn (bessagaCurve d) (Set.Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  rintro ⟨t, ht⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one ht (by norm_num : (1 : ℝ) / 2 < 1)
  have h2N : (2 : ℝ) ^ (-(N : ℤ)) < t := by
    simpa [inv_zpow, zpow_natCast, one_div] using hN
  let g_fin : Set.Ioi (0 : ℝ) → H := fun u ↦ ∑ n ∈ Finset.range N,
    (max 0 (min 1 ((2 : ℝ) ^ (n + 1 : ℤ) * ((2 : ℝ) ^ (-(n : ℤ)) - u.val))) * d.a n) • d.e n
  have hg_cont : Continuous g_fin := by fun_prop
  have hev : (Set.Ioi (0 : ℝ)).domRestrict (bessagaCurve d) =ᶠ[nhds ⟨t, ht⟩] g_fin := by
    have hopen : IsOpen { u : Set.Ioi (0 : ℝ) | (2 : ℝ) ^ (-(N : ℤ)) < u.val } :=
      isOpen_lt continuous_const continuous_subtypeVal
    filter_upwards [hopen.mem_nhds h2N] with u hu
    exact bessagaCurve_fin d N (le_of_lt hu)
  exact hg_cont.continuousAt.congr hev.symm

private lemma bessagaCurve_lip {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : BessagaData H} (hd : IsBessagaData d) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    d.ω (bessagaCurve d s - bessagaCurve d t) ≤ (1 / 2 : ℝ) * |s - t| := by
  obtain ⟨Ns, hNs⟩ := exists_pow_lt_of_lt_one hs (by norm_num : (1 : ℝ) / 2 < 1)
  obtain ⟨Nt, hNt⟩ := exists_pow_lt_of_lt_one ht (by norm_num : (1 : ℝ) / 2 < 1)
  let N := max Ns Nt
  have h2s : (2 : ℝ) ^ (-(N : ℤ)) ≤ s := by
    have h1 : (2 : ℝ) ^ (-(N : ℤ)) ≤ (2 : ℝ) ^ (-(Ns : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ (-(Ns : ℤ)) < s := by simpa [inv_zpow, zpow_natCast, one_div] using hNs
    exact h1.trans h2.le
  have h2t : (2 : ℝ) ^ (-(N : ℤ)) ≤ t := by
    have h1 : (2 : ℝ) ^ (-(N : ℤ)) ≤ (2 : ℝ) ^ (-(Nt : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ (-(Nt : ℤ)) < t := by simpa [inv_zpow, zpow_natCast, one_div] using hNt
    exact h1.trans h2.le
  let ψ : ℕ → ℝ → ℝ := fun n u ↦
    max 0 (min 1 ((2 : ℝ) ^ (n + 1 : ℤ) * ((2 : ℝ) ^ (-(n : ℤ)) - u)))
  rw [bessagaCurve_fin d N h2s, bessagaCurve_fin d N h2t, ← Finset.sum_sub_distrib]
  have hsum_eq :
      ∑ n ∈ Finset.range N, ((ψ n s * d.a n) • d.e n - (ψ n t * d.a n) • d.e n) =
        ∑ n ∈ Finset.range N, ((ψ n s - ψ n t) * d.a n) • d.e n := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← sub_smul]; ring_nf
  rw [hsum_eq]
  have hω_fin : ∀ (S : Finset ℕ) (g : ℕ → H),
      d.ω (∑ n ∈ S, g n) ≤ ∑ n ∈ S, d.ω (g n) := by
    classical
    intro S g
    induction S using Finset.induction_on with
    | empty => simp [hd.hω_zero]
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (hd.hω_add _ _).trans (add_le_add (le_refl _) ih)
  have hψ_lip : ∀ n, |ψ n s - ψ n t| ≤ (2 : ℝ) ^ (n + 1 : ℤ) * |s - t| := fun n ↦ by
    refine (abs_clamp_sub_le _ _).trans ?_
    have hmul : (2 : ℝ) ^ (n + 1 : ℤ) * ((2 : ℝ) ^ (-(n : ℤ)) - s) -
        (2 : ℝ) ^ (n + 1 : ℤ) * ((2 : ℝ) ^ (-(n : ℤ)) - t) =
        -(2 : ℝ) ^ (n + 1 : ℤ) * (s - t) := by ring
    rw [hmul, abs_mul, abs_neg, abs_of_pos (by positivity)]
  calc d.ω (∑ n ∈ Finset.range N, ((ψ n s - ψ n t) * d.a n) • d.e n)
      ≤ ∑ n ∈ Finset.range N, d.ω (((ψ n s - ψ n t) * d.a n) • d.e n) := hω_fin _ _
    _ = ∑ n ∈ Finset.range N, |(ψ n s - ψ n t) * d.a n| * d.ω (d.e n) :=
        Finset.sum_congr rfl fun n _ ↦ hd.hω_smul _ _
    _ ≤ ∑ n ∈ Finset.range N, (d.c n * d.a n * |ψ n s - ψ n t|) := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        have habs : |(ψ n s - ψ n t) * d.a n| = |ψ n s - ψ n t| * d.a n := by
          rw [abs_mul, abs_of_pos (hd.ha_pos n)]
        rw [habs]
        calc |ψ n s - ψ n t| * d.a n * d.ω (d.e n)
            ≤ |ψ n s - ψ n t| * d.a n * d.c n :=
              mul_le_mul_of_nonneg_left (hd.hω_e n) (mul_nonneg (abs_nonneg _) (hd.ha_pos n).le)
          _ = d.c n * d.a n * |ψ n s - ψ n t| := by ring
    _ ≤ ∑ n ∈ Finset.range N,
          ((2 : ℝ) ^ (-(2 * n + 4 : ℤ)) * ((2 : ℝ) ^ (n + 1 : ℤ) * |s - t|)) := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        have hc_pos' : 0 ≤ d.c n * d.a n := mul_nonneg (hd.hc_pos n).le (hd.ha_pos n).le
        calc d.c n * d.a n * |ψ n s - ψ n t|
            ≤ (2 : ℝ) ^ (-(2 * n + 4 : ℤ)) * |ψ n s - ψ n t| := by gcongr; exact hd.hca_le n
          _ ≤ (2 : ℝ) ^ (-(2 * n + 4 : ℤ)) * ((2 : ℝ) ^ (n + 1 : ℤ) * |s - t|) := by
              gcongr; exact hψ_lip n
    _ = (∑ n ∈ Finset.range N, (2 : ℝ) ^ (-(n + 3 : ℤ))) * |s - t| := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hz : (2 : ℝ) ^ (-(2 * n + 4 : ℤ)) * (2 : ℝ) ^ (n + 1 : ℤ) =
            (2 : ℝ) ^ (-(n + 3 : ℤ)) := by
          rw [← zpow_add₀ (by norm_num)]; congr 1; ring
        rw [← mul_assoc, hz]
    _ ≤ (1 / 4 : ℝ) * |s - t| := by gcongr; exact geom_tail_quarter N
    _ ≤ (1 / 2 : ℝ) * |s - t| := by gcongr; norm_num

private noncomputable def mkPointDeletingHomeo {H : Type u} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {d : BessagaData H} (hd : IsBessagaData d) :
    { w : H // w ≠ 0 } ≃ₜ H :=
  let seqF (y : H) (n : ℕ) : ℝ := d.ω (y + bessagaCurve d ((2 : ℝ) ^ (-(n : ℤ))))
  have hseq_cauchy : ∀ y : H, CauchySeq (seqF y) := fun y ↦ by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 : ℝ) / 2 < 1)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have hdiff : |seqF y m - seqF y n| ≤
        (1 / 2 : ℝ) * |(2 : ℝ) ^ (-(m : ℤ)) - (2 : ℝ) ^ (-(n : ℤ))| :=
      (hd.hω_sub_abs _ _).trans (by
        have heq : (y + bessagaCurve d ((2 : ℝ) ^ (-(m : ℤ)))) -
            (y + bessagaCurve d ((2 : ℝ) ^ (-(n : ℤ)))) =
            bessagaCurve d ((2 : ℝ) ^ (-(m : ℤ))) -
              bessagaCurve d ((2 : ℝ) ^ (-(n : ℤ))) := by
          abel
        rw [heq]; exact bessagaCurve_lip hd (by positivity) (by positivity))
    have hpow_m : (2 : ℝ) ^ (-(m : ℤ)) ≤ (2 : ℝ) ^ (-(N : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hpow_n : (2 : ℝ) ^ (-(n : ℤ)) ≤ (2 : ℝ) ^ (-(N : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hgap :
        |(2 : ℝ) ^ (-(m : ℤ)) - (2 : ℝ) ^ (-(n : ℤ))| ≤ (2 : ℝ) ^ (-(N : ℤ)) := by
      rw [abs_le]
      constructor <;> linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(m : ℤ)) by positivity,
        show (0 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℤ)) by positivity]
    have h2N_lt : (2 : ℝ) ^ (-(N : ℤ)) < ε := by
      simpa [inv_zpow, zpow_natCast, one_div] using hN
    calc |seqF y m - seqF y n| ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(N : ℤ)) :=
          hdiff.trans (mul_le_mul_of_nonneg_left hgap (by norm_num))
      _ < ε := by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(N : ℤ)) by positivity]
  let L0 (y : H) : ℝ := (cauchySeq_tendsto_of_complete (hseq_cauchy y)).choose
  have hL0_tend : ∀ y : H, Tendsto (seqF y) atTop (𝓝 (L0 y)) := fun y ↦
    (cauchySeq_tendsto_of_complete (hseq_cauchy y)).choose_spec
  have hL0_pos : ∀ y : H, 0 < L0 y := fun y ↦ by
    have hnonneg : 0 ≤ L0 y :=
      ge_of_tendsto (hL0_tend y) (Eventually.of_forall fun n ↦ hd.hω_nonneg _)
    rcases lt_or_eq_of_le hnonneg with hpos | heq0
    · exact hpos
    · exfalso
      apply hd.hno_limit (-y)
      have hseq_eq :
          (fun n ↦ d.ω ((∑ k ∈ Finset.range n, d.a k • d.e k) - (-y))) = seqF y := by
        ext n
        dsimp only [seqF]
        rw [bessagaCurve_at_pow d n, sub_neg_eq_add, add_comm]
      rw [hseq_eq, heq0]
      exact hL0_tend y
  let G (y : H) (t : Set.Ici (0 : ℝ)) : Set.Ici (0 : ℝ) :=
    if ht : 0 < t.val then ⟨d.ω (y + bessagaCurve d t.val), hd.hω_nonneg _⟩
    else ⟨L0 y, (hL0_pos y).le⟩
  have hG_lip : ∀ (y : H) (t₁ t₂ : Set.Ici (0 : ℝ)),
      dist (G y t₁) (G y t₂) ≤ (1 / 2 : ℝ) * dist t₁ t₂ := by
    intro y ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
    change
      |((G y ⟨t₁, ht₁⟩).val) - ((G y ⟨t₂, ht₂⟩).val)| ≤ (1 / 2 : ℝ) * |t₁ - t₂|
    by_cases h1 : 0 < t₁ <;> by_cases h2 : 0 < t₂
    · simp only [G, h1, h2, ↓reduceDIte]
      refine (hd.hω_sub_abs _ _).trans ?_
      have heq : (y + bessagaCurve d t₁) - (y + bessagaCurve d t₂) =
          bessagaCurve d t₁ - bessagaCurve d t₂ := by abel
      rw [heq]; exact bessagaCurve_lip hd h1 h2
    · have ht2_0 : t₂ = 0 := le_antisymm (not_lt.mp h2) ht₂
      subst ht2_0
      simp only [G, h1, lt_irrefl (0 : ℝ), ↓reduceDIte, sub_zero]
      have hbd : ∀ n : ℕ, |d.ω (y + bessagaCurve d t₁) - seqF y n| ≤
          (1 / 2 : ℝ) * |t₁ - (2 : ℝ) ^ (-(n : ℤ))| := fun n ↦
        (hd.hω_sub_abs _ _).trans (by
          have heq : (y + bessagaCurve d t₁) - (y + bessagaCurve d ((2 : ℝ) ^ (-(n : ℤ)))) =
              bessagaCurve d t₁ - bessagaCurve d ((2 : ℝ) ^ (-(n : ℤ))) := by abel
          rw [heq]; exact bessagaCurve_lip hd h1 (by positivity))
      have htend_rhs : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * |t₁ - (2 : ℝ) ^ (-(n : ℤ))|)
          atTop (𝓝 ((1 / 2 : ℝ) * |t₁ - 0|)) := by
        refine Tendsto.const_mul _
          (continuous_abs.continuousAt.tendsto.comp (tendsto_const_nhds.sub ?_))
        simpa [inv_zpow, zpow_natCast, one_div] using tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)
      have htend_lhs : Tendsto (fun n : ℕ ↦ |d.ω (y + bessagaCurve d t₁) - seqF y n|)
          atTop (𝓝 |d.ω (y + bessagaCurve d t₁) - L0 y|) :=
        continuous_abs.continuousAt.tendsto.comp (tendsto_const_nhds.sub (hL0_tend y))
      simpa [sub_zero, abs_of_pos h1] using le_of_tendsto_of_tendsto' htend_lhs htend_rhs hbd
    · have ht1_0 : t₁ = 0 := le_antisymm (not_lt.mp h1) ht₁
      subst ht1_0
      simp only [G, lt_irrefl (0 : ℝ), h2, ↓reduceDIte, zero_sub, abs_neg]
      have hbd : ∀ n : ℕ, |seqF y n - d.ω (y + bessagaCurve d t₂)| ≤
          (1 / 2 : ℝ) * |(2 : ℝ) ^ (-(n : ℤ)) - t₂| := fun n ↦
        (hd.hω_sub_abs _ _).trans (by
          have heq : (y + bessagaCurve d ((2 : ℝ) ^ (-(n : ℤ)))) - (y + bessagaCurve d t₂) =
              bessagaCurve d ((2 : ℝ) ^ (-(n : ℤ))) - bessagaCurve d t₂ := by abel
          rw [heq]; exact bessagaCurve_lip hd (by positivity) h2)
      have htend_rhs : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * |(2 : ℝ) ^ (-(n : ℤ)) - t₂|)
          atTop (𝓝 ((1 / 2 : ℝ) * |0 - t₂|)) := by
        refine Tendsto.const_mul _
          (continuous_abs.continuousAt.tendsto.comp ((?_ : Tendsto _ _ _).sub tendsto_const_nhds))
        simpa [inv_zpow, zpow_natCast, one_div] using tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)
      have htend_lhs : Tendsto (fun n : ℕ ↦ |seqF y n - d.ω (y + bessagaCurve d t₂)|)
          atTop (𝓝 |L0 y - d.ω (y + bessagaCurve d t₂)|) :=
        continuous_abs.continuousAt.tendsto.comp ((hL0_tend y).sub tendsto_const_nhds)
      simpa [zero_sub, abs_neg, abs_of_pos h2] using
        le_of_tendsto_of_tendsto' htend_lhs htend_rhs hbd
    · have ht1_0 : t₁ = 0 := le_antisymm (not_lt.mp h1) ht₁
      have ht2_0 : t₂ = 0 := le_antisymm (not_lt.mp h2) ht₂
      subst ht1_0; subst ht2_0
      simp [G]
  have hG_contr : ∀ y : H, ContractingWith (1 / 2 : NNReal) (G y) := fun y ↦
    ⟨by norm_num, LipschitzWith.of_dist_le_mul (hG_lip y)⟩
  let _ : Nonempty (Set.Ici (0 : ℝ)) := ⟨⟨0, Set.mem_Ici.mpr (le_refl 0)⟩⟩
  let _ : CompleteSpace (Set.Ici (0 : ℝ)) := isClosed_Ici.completeSpace_coe
  let τ_sub (y : H) : Set.Ici (0 : ℝ) := (hG_contr y).fixedPoint (G y)
  let τ (y : H) : ℝ := (τ_sub y).val
  have hτ_fixed : ∀ y : H, G y (τ_sub y) = τ_sub y := fun y ↦
    (hG_contr y).fixedPoint_isFixedPt
  have hτ_pos : ∀ y : H, 0 < τ y := fun y ↦ by
    rcases lt_or_eq_of_le (show (0 : ℝ) ≤ (τ_sub y).val from (τ_sub y).property) with hpos | heq0
    · exact hpos
    · exfalso
      have h0 := congr_arg Subtype.val (hτ_fixed y)
      have ht0 : ¬ (0 < (τ_sub y).val) := by linarith
      simp only [G, ht0, ↓reduceDIte] at h0
      linarith [hL0_pos y]
  have hτ_eq : ∀ y : H, d.ω (y + bessagaCurve d (τ y)) = τ y := fun y ↦ by
    have h0 := congr_arg Subtype.val (hτ_fixed y)
    dsimp only [G] at h0
    rw [dite_eq_left_iff.mpr fun h ↦ absurd (hτ_pos y) h] at h0
    exact h0
  have hτ_lip : ∀ y₁ y₂ : H, |τ y₁ - τ y₂| ≤ 2 * ‖y₁ - y₂‖ :=
    fun y₁ y₂ ↦ by
    have h1 : |τ y₁ - τ y₂| =
        |d.ω (y₁ + bessagaCurve d (τ y₁)) - d.ω (y₂ + bessagaCurve d (τ y₂))| := by
      rw [hτ_eq y₁, hτ_eq y₂]
    have h2 : |d.ω (y₁ + bessagaCurve d (τ y₁)) - d.ω (y₂ + bessagaCurve d (τ y₂))| ≤
        d.ω (y₁ - y₂) + d.ω (bessagaCurve d (τ y₁) - bessagaCurve d (τ y₂)) := by
      refine (hd.hω_sub_abs _ _).trans ?_
      have heq : (y₁ + bessagaCurve d (τ y₁)) - (y₂ + bessagaCurve d (τ y₂)) =
          (y₁ - y₂) + (bessagaCurve d (τ y₁) - bessagaCurve d (τ y₂)) := by abel
      rw [heq]; exact hd.hω_add _ _
    have h3 : d.ω (y₁ - y₂) + d.ω (bessagaCurve d (τ y₁) - bessagaCurve d (τ y₂)) ≤
        ‖y₁ - y₂‖ + (1 / 2 : ℝ) * |τ y₁ - τ y₂| :=
      add_le_add (hd.hω_le_norm _) (bessagaCurve_lip hd (hτ_pos y₁) (hτ_pos y₂))
    linarith
  have hτ_cont : Continuous τ :=
    continuous_iff_continuousAt.mpr fun y ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε / 2, half_pos hε, fun {y'} hy' ↦ by
        rw [Real.dist_eq]
        rw [dist_eq_norm] at hy'
        calc |τ y' - τ y| ≤ 2 * ‖y' - y‖ := hτ_lip y' y
          _ < 2 * (ε / 2) := by linarith
          _ = ε := by ring⟩
  { toFun := fun w ↦ w.val - bessagaCurve d (d.ω w.val)
    invFun := fun y ↦ ⟨y + bessagaCurve d (τ y), fun h0 ↦ by
      have h1 := hτ_eq y
      rw [h0, hd.hω_zero] at h1
      linarith [hτ_pos y]⟩
    left_inv := fun ⟨w, hw⟩ ↦ by
      ext
      have hωw : 0 < d.ω w :=
        lt_of_le_of_ne (hd.hω_nonneg w) (fun h0 ↦ hw (hd.hω_eq_zero w h0.symm))
      let y := w - bessagaCurve d (d.ω w)
      have hy_fix : Function.IsFixedPt (G y) ⟨d.ω w, hωw.le⟩ := by
        change G y ⟨d.ω w, hωw.le⟩ = ⟨d.ω w, hωw.le⟩
        ext
        simp only [G, hωw, ↓reduceDIte]
        congr 1
        dsimp [y]; abel
      have hτw : τ y = d.ω w :=
        congr_arg Subtype.val ((hG_contr y).fixedPoint_unique hy_fix).symm
      dsimp [y]
      rw [hτw]
      abel
    right_inv := fun y ↦ by dsimp only; rw [hτ_eq y]; abel
    continuous_toFun := by
      refine continuous_subtypeVal.sub
        ((bessagaCurve_contOn d).comp_continuous (hd.hω_cont.comp continuous_subtypeVal) ?_)
      intro ⟨w, hw⟩
      exact lt_of_le_of_ne (hd.hω_nonneg w) (fun h0 ↦ hw (hd.hω_eq_zero w h0.symm))
    continuous_invFun := Continuous.subtype_mk
      (continuous_id.add ((bessagaCurve_contOn d).comp_continuous hτ_cont fun y ↦ hτ_pos y)) _ }

private lemma bessagaΦ_id {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : BessagaData H} (hd : IsBessagaData d) (w : { w : H // w ≠ 0 }) (hw : 1 ≤ d.ω w.val) :
    mkPointDeletingHomeo hd w = w.val := by
  change w.val - bessagaCurve d (d.ω w.val) = w.val
  rw [bessagaCurve_ge_one d hw, sub_zero]

private lemma bessagaΦ_symm_id {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : BessagaData H} (hd : IsBessagaData d) {y : H} (hy : 1 ≤ d.ω y) :
    (mkPointDeletingHomeo hd).symm y = ⟨y, fun h0 ↦ by
      rw [h0, hd.hω_zero] at hy
      linarith⟩ := by
  refine (mkPointDeletingHomeo hd).injective ?_
  rw [(mkPointDeletingHomeo hd).apply_symm_apply]
  exact (bessagaΦ_id hd ⟨y, fun h0 ↦ by rw [h0, hd.hω_zero] at hy; linarith⟩ hy).symm

end PointDeleting

/-! ### 3. Bessaga Sphere and Stereographic Homeomorphism -/

section SphereHyperplane

private noncomputable def bessagaPairNorm {H : Type u} (d : BessagaData H) (z : H × ℝ) : ℝ :=
  Real.sqrt (d.ω z.1 ^ 2 + z.2 ^ 2)

private lemma bessagaPairNorm_zero {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : BessagaData H} (hd : IsBessagaData d) : bessagaPairNorm d (0 : H × ℝ) = 0 := by
  simp [bessagaPairNorm, hd.hω_zero]

private lemma bessagaPairNorm_pos {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : BessagaData H} (hd : IsBessagaData d) {z : H × ℝ} (hz : z ≠ 0) :
    0 < bessagaPairNorm d z := by
  rcases z with ⟨y, t⟩
  dsimp [bessagaPairNorm]
  refine Real.sqrt_pos.mpr ?_
  by_cases ht : t = 0
  · have hy : y ≠ 0 := fun hy0 ↦ hz (by ext <;> simp [hy0, ht])
    have hωy : 0 < d.ω y :=
      lt_of_le_of_ne (hd.hω_nonneg y) (fun h0 ↦ hy (hd.hω_eq_zero y h0.symm))
    positivity
  · positivity

private lemma bessagaPairNorm_smul {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : BessagaData H} (hd : IsBessagaData d) (r : ℝ) (z : H × ℝ) :
    bessagaPairNorm d (r • z) = |r| * bessagaPairNorm d z := by
  rcases z with ⟨y, t⟩
  dsimp [bessagaPairNorm, Prod.smul_fst, Prod.smul_snd]
  rw [hd.hω_smul r y]
  have heq : (|r| * d.ω y) ^ 2 + (r * t) ^ 2 = |r| ^ 2 * (d.ω y ^ 2 + t ^ 2) := by
    rw [mul_pow, mul_pow, sq_abs]; ring
  rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg r)]

private lemma bessagaPairNorm_cont {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : BessagaData H} (hd : IsBessagaData d) : Continuous (bessagaPairNorm d) :=
  Continuous.sqrt (((hd.hω_cont.comp continuous_fst).pow 2).add (continuous_snd.pow 2))

private abbrev BessagaSphere {H : Type u} (d : BessagaData H) :=
  { z : H × ℝ // bessagaPairNorm d z = 1 }

private noncomputable def bessagaNorth {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : BessagaData H} (hd : IsBessagaData d) : BessagaSphere d :=
  ⟨(0, 1), by simp [bessagaPairNorm, hd.hω_zero]⟩

private noncomputable def bessagaSouth {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : BessagaData H} (hd : IsBessagaData d) : BessagaSphere d :=
  ⟨(0, -1), by simp [bessagaPairNorm, hd.hω_zero]⟩

private lemma bessagaNS_ne {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : BessagaData H} (hd : IsBessagaData d) : bessagaNorth hd ≠ bessagaSouth hd := by
  intro h
  have := congr_arg (fun z : BessagaSphere d ↦ z.val.2) h
  norm_num [bessagaNorth, bessagaSouth] at this

private lemma bessagaSphere_sq {H : Type u} (d : BessagaData H) (z : BessagaSphere d) :
    d.ω z.val.1 ^ 2 + z.val.2 ^ 2 = 1 := by
  rcases z with ⟨⟨y, t⟩, hz⟩
  have := congr_arg (fun r : ℝ ↦ r ^ 2) hz
  dsimp [bessagaPairNorm] at this
  rwa [Real.sq_sqrt (by positivity), one_pow] at this

private lemma bessagaSphere_snd_le {H : Type u} (d : BessagaData H) (z : BessagaSphere d) :
    |z.val.2| ≤ 1 := by
  have ht2 : z.val.2 ^ 2 ≤ 1 := by linarith [bessagaSphere_sq d z, sq_nonneg (d.ω z.val.1)]
  rw [← sq_abs] at ht2
  nlinarith [abs_nonneg z.val.2]

private lemma bessagaSphere_eq_north {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : BessagaData H} (hd : IsBessagaData d) (z : BessagaSphere d) (ht : z.val.2 = 1) :
    z = bessagaNorth hd := by
  have hsq := bessagaSphere_sq d z
  rw [ht, one_pow] at hsq
  have hy0 : z.val.1 = 0 :=
    hd.hω_eq_zero z.val.1 (by nlinarith [sq_nonneg (d.ω z.val.1), hd.hω_nonneg z.val.1])
  ext <;> simp [bessagaNorth, hy0, ht]

private lemma bessagaSphere_eq_south {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : BessagaData H} (hd : IsBessagaData d) (z : BessagaSphere d) (ht : z.val.2 = -1) :
    z = bessagaSouth hd := by
  have hsq := bessagaSphere_sq d z
  rw [ht] at hsq
  have hy0 : z.val.1 = 0 :=
    hd.hω_eq_zero z.val.1 (by nlinarith [sq_nonneg (d.ω z.val.1), hd.hω_nonneg z.val.1])
  ext <;> simp [bessagaSouth, hy0, ht]

private noncomputable def radialSphereEquiv {E : Type u} {H : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : BessagaData H} (hd : IsBessagaData d) (eH : E ≃L[ℝ] H × ℝ) :
    Metric.sphere (0 : E) 1 ≃ₜ BessagaSphere d where
  toFun x :=
    have hx0 : x.val ≠ 0 := fun h0 ↦ by have := x.property; simp [h0] at this
    have hex0 : eH x.val ≠ 0 := fun h0 ↦ hx0 (eH.injective (by simpa using h0))
    have hpos : 0 < bessagaPairNorm d (eH x.val) := bessagaPairNorm_pos hd hex0
    ⟨(bessagaPairNorm d (eH x.val))⁻¹ • eH x.val, by
      rw [bessagaPairNorm_smul hd, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']⟩
  invFun z :=
    have hz0 : z.val ≠ 0 := fun h0 ↦ by
      have : bessagaPairNorm d z.val = 0 := by rw [h0]; exact bessagaPairNorm_zero hd
      linarith [z.property]
    have hn : 0 < ‖eH.symm z.val‖ :=
      norm_pos_iff.mpr fun h0 ↦ hz0 (by simpa using congr_arg eH h0)
    ⟨‖eH.symm z.val‖⁻¹ • eH.symm z.val, by simp [norm_smul, inv_mul_cancel₀ hn.ne']⟩
  left_inv := fun ⟨x, hx⟩ ↦ by
    ext
    dsimp only
    have hx_norm : ‖x‖ = 1 := by simpa using hx
    have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx_norm
    have hpos : 0 < bessagaPairNorm d (eH x) :=
      bessagaPairNorm_pos hd fun h0 ↦ hx0 (eH.injective (by simpa using h0))
    have h1 : eH.symm ((bessagaPairNorm d (eH x))⁻¹ • eH x) =
        (bessagaPairNorm d (eH x))⁻¹ • x := by
      rw [map_smul, ContinuousLinearEquiv.symm_apply_apply]
    rw [h1, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hpos).le, hx_norm, mul_one,
      inv_inv, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  right_inv := fun ⟨z, hz⟩ ↦ by
    apply Subtype.ext
    dsimp only
    have hz0 : z ≠ 0 := fun h0 ↦ by
      have : bessagaPairNorm d z = 0 := by rw [h0]; exact bessagaPairNorm_zero hd
      linarith
    have hpos : 0 < ‖eH.symm z‖ :=
      norm_pos_iff.mpr fun h0 ↦ hz0 (by simpa using congr_arg eH h0)
    have h1 : eH (‖eH.symm z‖⁻¹ • eH.symm z) = ‖eH.symm z‖⁻¹ • z := by
      rw [map_smul, ContinuousLinearEquiv.apply_symm_apply]
    rw [h1, bessagaPairNorm_smul hd, abs_of_pos (inv_pos.mpr hpos), hz, mul_one,
      inv_inv, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.smul (Continuous.inv₀
      (f := fun x : Metric.sphere (0 : E) 1 ↦ bessagaPairNorm d (eH x.val))
      ((bessagaPairNorm_cont hd).comp (eH.continuous.comp continuous_subtypeVal)) fun x ↦ ?_)
      (eH.continuous.comp continuous_subtypeVal)
    have hx0 : x.val ≠ 0 := fun h0 ↦ by have := x.property; simp [h0] at this
    exact (bessagaPairNorm_pos hd fun h0 ↦ hx0 (eH.injective (by simpa using h0))).ne'
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.smul (Continuous.inv₀
      (f := fun z : BessagaSphere d ↦ ‖eH.symm z.val‖)
      (continuous_norm.comp (eH.symm.continuous.comp continuous_subtypeVal)) fun z ↦ ?_)
      (eH.symm.continuous.comp continuous_subtypeVal)
    have hz0 : z.val ≠ 0 := fun h0 ↦ by
      have : bessagaPairNorm d z.val = 0 := by rw [h0]; exact bessagaPairNorm_zero hd
      linarith [z.property]
    exact norm_ne_zero_iff.mpr fun h0 ↦ hz0 (by simpa using congr_arg eH h0)

private noncomputable def stereoNorthEquiv {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : BessagaData H} (hd : IsBessagaData d) :
    { z : BessagaSphere d // z ≠ bessagaNorth hd } ≃ₜ H where
  toFun := fun ⟨z, _⟩ ↦ (1 - z.val.2)⁻¹ • z.val.1
  invFun w :=
    let den : ℝ := d.ω w ^ 2 + 1
    have hden : 0 < den := add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one
    ⟨⟨((2 / den) • w, (d.ω w ^ 2 - 1) / den), by
      dsimp [bessagaPairNorm]
      rw [hd.hω_smul, abs_of_pos (div_pos (by norm_num) hden)]
      have heq : ((2 / den) * d.ω w) ^ 2 + ((d.ω w ^ 2 - 1) / den) ^ 2 = 1 := by
        field_simp [den]; ring
      rw [heq, Real.sqrt_one]⟩, fun h ↦ by
      have := congr_arg (fun z : BessagaSphere d ↦ z.val.2) h
      have h1 : (d.ω w ^ 2 - 1) / den = 1 := by simpa [bessagaNorth] using this
      rw [div_eq_iff hden.ne'] at h1
      linarith⟩
  left_inv := fun ⟨⟨⟨y, t⟩, hz⟩, hne⟩ ↦ by
    have ht_ne : 1 - t ≠ 0 :=
      fun h0 ↦ hne (bessagaSphere_eq_north hd ⟨⟨y, t⟩, hz⟩ (by linarith))
    have hsq := bessagaSphere_sq d ⟨⟨y, t⟩, hz⟩
    have ht_pos : 0 < 1 - t :=
      lt_of_le_of_ne (sub_nonneg.mpr (abs_le.mp (bessagaSphere_snd_le d ⟨⟨y, t⟩, hz⟩)).2)
        (Ne.symm ht_ne)
    have hd_eq : d.ω ((1 - t)⁻¹ • y) ^ 2 + 1 = 2 / (1 - t) := by
      rw [hd.hω_smul, abs_of_pos (inv_pos.mpr ht_pos), mul_pow, inv_pow]
      have hy2 : d.ω y ^ 2 = 1 - t ^ 2 := by linarith
      rw [hy2]; field_simp [ht_ne.symm]; ring
    ext
    · change (2 / (d.ω ((1 - t)⁻¹ • y) ^ 2 + 1)) • (1 - t)⁻¹ • y = y
      rw [hd_eq, smul_smul]
      have hc : 2 / (2 / (1 - t)) * (1 - t)⁻¹ = 1 := by field_simp [ht_ne]
      rw [hc, one_smul]
    · change (d.ω ((1 - t)⁻¹ • y) ^ 2 - 1) / (d.ω ((1 - t)⁻¹ • y) ^ 2 + 1) = t
      have hω2 : d.ω ((1 - t)⁻¹ • y) ^ 2 = 2 / (1 - t) - 1 := by linarith [hd_eq]
      rw [hd_eq, hω2]; field_simp [ht_ne]; ring
  right_inv w := by
    dsimp only
    have hden : 0 < d.ω w ^ 2 + 1 := add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one
    have hc : 1 - (d.ω w ^ 2 - 1) / (d.ω w ^ 2 + 1) = 2 / (d.ω w ^ 2 + 1) := by
      field_simp [hden.ne']; ring
    rw [hc, smul_smul, inv_mul_cancel₀ (div_pos (by norm_num) hden).ne', one_smul]
  continuous_toFun := by
    refine Continuous.smul ?_
      (continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal))
    refine Continuous.inv₀
      (continuous_const.sub
        (continuous_snd.comp (continuous_subtypeVal.comp continuous_subtypeVal)))
      ?_
    rintro ⟨z, hz⟩ h0
    exact hz (bessagaSphere_eq_north hd z (by linarith))
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_const.div ((hd.hω_cont.pow 2).add continuous_const)
        (fun w ↦ ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one))).smul
        continuous_id
    · exact ((hd.hω_cont.pow 2).sub continuous_const).div
        ((hd.hω_cont.pow 2).add continuous_const)
        (fun w ↦ ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one))

private noncomputable def stereoSouthEquiv {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : BessagaData H} (hd : IsBessagaData d) :
    { z : BessagaSphere d // z ≠ bessagaSouth hd } ≃ₜ H where
  toFun := fun ⟨z, _⟩ ↦ (1 + z.val.2)⁻¹ • z.val.1
  invFun w :=
    let den : ℝ := d.ω w ^ 2 + 1
    have hden : 0 < den := add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one
    ⟨⟨((2 / den) • w, (1 - d.ω w ^ 2) / den), by
      dsimp [bessagaPairNorm]
      rw [hd.hω_smul, abs_of_pos (div_pos (by norm_num) hden)]
      have heq : ((2 / den) * d.ω w) ^ 2 + ((1 - d.ω w ^ 2) / den) ^ 2 = 1 := by
        field_simp [den]; ring
      rw [heq, Real.sqrt_one]⟩, fun h ↦ by
      have := congr_arg (fun z : BessagaSphere d ↦ z.val.2) h
      have h1 : (1 - d.ω w ^ 2) / den = -1 := by simpa [bessagaSouth] using this
      rw [div_eq_iff hden.ne'] at h1
      linarith⟩
  left_inv := fun ⟨⟨⟨y, t⟩, hz⟩, hne⟩ ↦ by
    have ht_ne : 1 + t ≠ 0 :=
      fun h0 ↦ hne (bessagaSphere_eq_south hd ⟨⟨y, t⟩, hz⟩ (by linarith))
    have hsq := bessagaSphere_sq d ⟨⟨y, t⟩, hz⟩
    have ht_pos : 0 < 1 + t :=
      lt_of_le_of_ne (by linarith [(abs_le.mp (bessagaSphere_snd_le d ⟨⟨y, t⟩, hz⟩)).1])
        (Ne.symm ht_ne)
    have hd_eq : d.ω ((1 + t)⁻¹ • y) ^ 2 + 1 = 2 / (1 + t) := by
      rw [hd.hω_smul, abs_of_pos (inv_pos.mpr ht_pos), mul_pow, inv_pow]
      have hy2 : d.ω y ^ 2 = 1 - t ^ 2 := by linarith
      rw [hy2]; field_simp [ht_ne.symm]; ring
    ext
    · change (2 / (d.ω ((1 + t)⁻¹ • y) ^ 2 + 1)) • (1 + t)⁻¹ • y = y
      rw [hd_eq, smul_smul]
      have hc : 2 / (2 / (1 + t)) * (1 + t)⁻¹ = 1 := by field_simp [ht_ne]
      rw [hc, one_smul]
    · change (1 - d.ω ((1 + t)⁻¹ • y) ^ 2) / (d.ω ((1 + t)⁻¹ • y) ^ 2 + 1) = t
      have hω2 : d.ω ((1 + t)⁻¹ • y) ^ 2 = 2 / (1 + t) - 1 := by linarith [hd_eq]
      rw [hd_eq, hω2]; field_simp [ht_ne]; ring
  right_inv w := by
    change (1 + (1 - d.ω w ^ 2) / (d.ω w ^ 2 + 1))⁻¹ • (2 / (d.ω w ^ 2 + 1)) • w = w
    have hden : 0 < d.ω w ^ 2 + 1 := add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one
    have hc : 1 + (1 - d.ω w ^ 2) / (d.ω w ^ 2 + 1) = 2 / (d.ω w ^ 2 + 1) := by
      field_simp [hden.ne']; ring
    rw [hc, smul_smul, inv_mul_cancel₀ (div_pos (by norm_num) hden).ne', one_smul]
  continuous_toFun := by
    refine Continuous.smul ?_
      (continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal))
    refine Continuous.inv₀
      (continuous_const.add
        (continuous_snd.comp (continuous_subtypeVal.comp continuous_subtypeVal)))
      ?_
    rintro ⟨z, hz⟩ h0
    exact hz (bessagaSphere_eq_south hd z (by linarith))
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_const.div ((hd.hω_cont.pow 2).add continuous_const)
        (fun w ↦ ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one))).smul
        continuous_id
    · exact (continuous_const.sub (hd.hω_cont.pow 2)).div
        ((hd.hω_cont.pow 2).add continuous_const)
        (fun w ↦ ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one))

private lemma stereoSouth_north {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : BessagaData H} (hd : IsBessagaData d) :
    stereoSouthEquiv hd ⟨bessagaNorth hd, bessagaNS_ne hd⟩ = 0 := by
  simp [stereoSouthEquiv, bessagaNorth]

private lemma stereoSouth_zero_iff {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : BessagaData H} (hd : IsBessagaData d)
    (z : { z : BessagaSphere d // z ≠ bessagaSouth hd }) :
    stereoSouthEquiv hd z = 0 ↔ z.val = bessagaNorth hd := by
  rcases z with ⟨z, hzs⟩
  constructor
  · intro h0
    have h1 := congr_arg (stereoSouthEquiv hd).symm h0
    rw [(stereoSouthEquiv hd).symm_apply_apply, ← stereoSouth_north hd,
      (stereoSouthEquiv hd).symm_apply_apply] at h1
    exact congr_arg Subtype.val h1
  · intro hpn
    have : (⟨z, hzs⟩ : { z : BessagaSphere d // z ≠ bessagaSouth hd }) =
        ⟨bessagaNorth hd, bessagaNS_ne hd⟩ := Subtype.ext hpn
    rw [this, stereoSouth_north hd]

private lemma stereoSouth_le_zero {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : BessagaData H} (hd : IsBessagaData d)
    (z : { z : BessagaSphere d // z ≠ bessagaSouth hd }) (ht : z.val.val.2 ≤ 0) :
    1 ≤ d.ω (stereoSouthEquiv hd z) := by
  rcases z with ⟨⟨⟨y, t⟩, hz⟩, hzs⟩
  have hsq := bessagaSphere_sq d ⟨⟨y, t⟩, hz⟩
  have ht_pos : 0 < 1 + t :=
    lt_of_le_of_ne (by linarith [(abs_le.mp (bessagaSphere_snd_le d ⟨⟨y, t⟩, hz⟩)).1])
      (fun h0 ↦ hzs (bessagaSphere_eq_south hd ⟨⟨y, t⟩, hz⟩ (by linarith)))
  have hsq2 : d.ω (stereoSouthEquiv hd ⟨⟨⟨y, t⟩, hz⟩, hzs⟩) ^ 2 =
      (1 - t ^ 2) / (1 + t) ^ 2 := by
    dsimp [stereoSouthEquiv]
    rw [hd.hω_smul, abs_of_pos (inv_pos.mpr ht_pos), mul_pow, inv_pow,
      show d.ω y ^ 2 = 1 - t ^ 2 by linarith, div_eq_mul_inv]
    ring
  have h12 : (1 - t ^ 2) / (1 + t) ^ 2 = (1 - t) / (1 + t) := by
    have : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
    rw [this, sq, mul_div_mul_right _ _ ht_pos.ne']
  have hge1 : 1 ≤ (1 - t) / (1 + t) := by rw [le_div_iff₀ ht_pos]; linarith
  have hsq1 : 1 ≤ d.ω (stereoSouthEquiv hd ⟨⟨⟨y, t⟩, hz⟩, hzs⟩) ^ 2 := by linarith
  nlinarith [hd.hω_nonneg (stereoSouthEquiv hd ⟨⟨⟨y, t⟩, hz⟩, hzs⟩)]

private noncomputable def stereoGlueFun {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : BessagaData H} (hd : IsBessagaData d)
    (u : { z : BessagaSphere d // z ≠ bessagaNorth hd }) : BessagaSphere d := by
  classical
  exact if hu : u.val = bessagaSouth hd then bessagaSouth hd
    else ((stereoSouthEquiv hd).symm (mkPointDeletingHomeo hd
      ⟨stereoSouthEquiv hd ⟨u.val, hu⟩,
        fun h0 ↦ u.property ((stereoSouth_zero_iff hd ⟨u.val, hu⟩).mp h0)⟩)).val

private noncomputable def stereoGlueInv {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : BessagaData H} (hd : IsBessagaData d)
    (v : BessagaSphere d) : { z : BessagaSphere d // z ≠ bessagaNorth hd } := by
  classical
  exact if hv : v = bessagaSouth hd then ⟨bessagaSouth hd, (bessagaNS_ne hd).symm⟩
    else
      let w0 := (mkPointDeletingHomeo hd).symm (stereoSouthEquiv hd ⟨v, hv⟩)
      ⟨((stereoSouthEquiv hd).symm w0.val).val, fun hpn ↦ by
        have h1 := (stereoSouth_zero_iff hd ((stereoSouthEquiv hd).symm w0.val)).mpr hpn
        have h2 : stereoSouthEquiv hd ((stereoSouthEquiv hd).symm w0.val) = w0.val :=
          (stereoSouthEquiv hd).apply_symm_apply w0.val
        exact w0.property (h2.symm.trans h1)⟩

private lemma stereoGlueFun_eq_id {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : BessagaData H} (hd : IsBessagaData d)
    (u : { z : BessagaSphere d // z ≠ bessagaNorth hd }) (hu : u.val.val.2 ≤ 0) :
    stereoGlueFun hd u = u.val := by
  classical
  by_cases hus : u.val = bessagaSouth hd
  · simp [stereoGlueFun, hus]
  · simp only [stereoGlueFun, hus, ↓reduceDIte]
    rw [bessagaΦ_id hd ⟨stereoSouthEquiv hd ⟨u.val, hus⟩,
        fun h0 ↦ u.property ((stereoSouth_zero_iff hd ⟨u.val, hus⟩).mp h0)⟩
      (stereoSouth_le_zero hd ⟨u.val, hus⟩ hu),
      (stereoSouthEquiv hd).symm_apply_apply]

private lemma stereoGlueInv_eq_id {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : BessagaData H} (hd : IsBessagaData d) (v : BessagaSphere d) (hv : v.val.2 ≤ 0) :
    (stereoGlueInv hd v).val = v := by
  classical
  by_cases hvs : v = bessagaSouth hd
  · simp [stereoGlueInv, hvs]
  · simp only [stereoGlueInv, hvs, ↓reduceDIte]
    rw [bessagaΦ_symm_id hd (stereoSouth_le_zero hd ⟨v, hvs⟩ hv),
      (stereoSouthEquiv hd).symm_apply_apply]

private lemma stereoGlueFun_left_inv {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : BessagaData H} (hd : IsBessagaData d)
    (u : { z : BessagaSphere d // z ≠ bessagaNorth hd }) :
    stereoGlueInv hd (stereoGlueFun hd u) = u := by
  classical
  apply Subtype.ext
  by_cases hus : u.val = bessagaSouth hd
  · simp [stereoGlueFun, stereoGlueInv, hus]
  · simp only [stereoGlueFun, hus, ↓reduceDIte]
    set z := (stereoSouthEquiv hd).symm (mkPointDeletingHomeo hd
      ⟨stereoSouthEquiv hd ⟨u.val, hus⟩,
        fun h0 ↦ u.property ((stereoSouth_zero_iff hd ⟨u.val, hus⟩).mp h0)⟩)
    have hzs : z.val ≠ bessagaSouth hd := z.property
    have hinv_eq : (stereoGlueInv hd z.val).val =
        ((stereoSouthEquiv hd).symm
          ((mkPointDeletingHomeo hd).symm (stereoSouthEquiv hd ⟨z.val, hzs⟩)).val).val := by
      simp [stereoGlueInv, hzs]
    rw [hinv_eq]
    have h1 : stereoSouthEquiv hd ⟨z.val, hzs⟩ = mkPointDeletingHomeo hd
        ⟨stereoSouthEquiv hd ⟨u.val, hus⟩,
          fun h0 ↦ u.property ((stereoSouth_zero_iff hd ⟨u.val, hus⟩).mp h0)⟩ :=
      (stereoSouthEquiv hd).apply_symm_apply _
    rw [h1, (mkPointDeletingHomeo hd).symm_apply_apply]
    change ((stereoSouthEquiv hd).symm (stereoSouthEquiv hd ⟨u.val, hus⟩)).val = u.val
    rw [(stereoSouthEquiv hd).symm_apply_apply]

private lemma stereoGlueFun_right_inv {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : BessagaData H} (hd : IsBessagaData d) (v : BessagaSphere d) :
    stereoGlueFun hd (stereoGlueInv hd v) = v := by
  classical
  by_cases hvs : v = bessagaSouth hd
  · simp [stereoGlueFun, stereoGlueInv, hvs]
  · simp only [stereoGlueInv, hvs, ↓reduceDIte]
    set w0 := (mkPointDeletingHomeo hd).symm (stereoSouthEquiv hd ⟨v, hvs⟩)
    set z := (stereoSouthEquiv hd).symm w0.val
    have hzs : z.val ≠ bessagaSouth hd := z.property
    have hzn : z.val ≠ bessagaNorth hd := fun hpn ↦
      w0.property (((stereoSouthEquiv hd).apply_symm_apply w0.val).symm.trans
        ((stereoSouth_zero_iff hd z).mpr hpn))
    have hfun_eq : stereoGlueFun hd ⟨z.val, hzn⟩ =
        ((stereoSouthEquiv hd).symm (mkPointDeletingHomeo hd
          ⟨stereoSouthEquiv hd ⟨z.val, hzs⟩,
            fun h0 ↦ hzn ((stereoSouth_zero_iff hd ⟨z.val, hzs⟩).mp h0)⟩)).val := by
      simp [stereoGlueFun, hzs]
    rw [hfun_eq]
    have h1 : stereoSouthEquiv hd ⟨z.val, hzs⟩ = w0.val := (stereoSouthEquiv hd).apply_symm_apply _
    have hsub : (⟨stereoSouthEquiv hd ⟨z.val, hzs⟩,
        fun h0 ↦ hzn ((stereoSouth_zero_iff hd ⟨z.val, hzs⟩).mp h0)⟩ :
        { w : H // w ≠ 0 }) = w0 := Subtype.ext h1
    rw [hsub, (mkPointDeletingHomeo hd).apply_symm_apply]
    change ((stereoSouthEquiv hd).symm (stereoSouthEquiv hd ⟨v, hvs⟩)).val = v
    rw [(stereoSouthEquiv hd).symm_apply_apply]

private lemma stereoGlueFun_cont {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : BessagaData H} (hd : IsBessagaData d) : Continuous (stereoGlueFun hd) := by
  classical
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu_neg : u.val.val.2 < 0
  · have hopen : IsOpen { x : { z : BessagaSphere d // z ≠ bessagaNorth hd } | x.val.val.2 < 0 } :=
      isOpen_lt (continuous_snd.comp (continuous_subtypeVal.comp continuous_subtypeVal))
        continuous_const
    have hev : stereoGlueFun hd =ᶠ[nhds u] Subtype.val := by
      filter_upwards [hopen.mem_nhds hu_neg] with x hx
      exact stereoGlueFun_eq_id hd x hx.le
    exact continuous_subtypeVal.continuousAt.congr hev.symm
  · have hu_ne : u.val ≠ bessagaSouth hd := fun h ↦ hu_neg (by rw [h]; norm_num [bessagaSouth])
    let U : Set { z : BessagaSphere d // z ≠ bessagaNorth hd } := { x | x.val ≠ bessagaSouth hd }
    have hU : IsOpen U :=
      (isClosed_singleton (x := bessagaSouth hd)).isOpen_compl.preimage continuous_subtypeVal
    let emb : U → BessagaSphere d := fun x ↦
      ((stereoSouthEquiv hd).symm (mkPointDeletingHomeo hd
        ⟨stereoSouthEquiv hd ⟨x.val.val, x.property⟩,
          fun h0 ↦ x.val.property ((stereoSouth_zero_iff hd ⟨x.val.val, x.property⟩).mp h0)⟩)).val
    have hemb_cont : Continuous emb := by
      refine continuous_subtypeVal.comp
        ((stereoSouthEquiv hd).symm.continuous.comp ((mkPointDeletingHomeo hd).continuous.comp ?_))
      refine Continuous.subtype_mk ?_ _
      exact (stereoSouthEquiv hd).continuous.comp
        (Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal) _)
    have hfU : ContinuousOn (stereoGlueFun hd) U := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine hemb_cont.congr ?_
      rintro ⟨x, hx⟩
      change emb ⟨x, hx⟩ = stereoGlueFun hd x
      dsimp only [stereoGlueFun, emb]
      split_ifs with h
      · exact absurd h hx
      · rfl
    exact hfU.continuousAt (hU.mem_nhds hu_ne)

private lemma stereoGlueInv_cont {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : BessagaData H} (hd : IsBessagaData d) : Continuous (stereoGlueInv hd) := by
  classical
  rw [continuous_iff_continuousAt]
  intro v
  by_cases hv_neg : v.val.2 < 0
  · have hopen : IsOpen { y : BessagaSphere d | y.val.2 < 0 } :=
      isOpen_lt (continuous_snd.comp continuous_subtypeVal) continuous_const
    have h_val_cont : ContinuousAt (fun y : BessagaSphere d ↦ (stereoGlueInv hd y).val) v := by
      have hev : (fun y : BessagaSphere d ↦ (stereoGlueInv hd y).val) =ᶠ[nhds v] id := by
        filter_upwards [hopen.mem_nhds hv_neg] with y hy
        exact stereoGlueInv_eq_id hd y hy.le
      exact continuousAt_id.congr hev.symm
    change ContinuousAt (Set.codRestrict (fun y ↦ (stereoGlueInv hd y).val)
      { z | z ≠ bessagaNorth hd } fun y ↦ (stereoGlueInv hd y).property) v
    rw [continuousAt_codRestrict_iff]
    exact h_val_cont
  · have hv_ne : v ≠ bessagaSouth hd := fun h ↦ hv_neg (by rw [h]; norm_num [bessagaSouth])
    let V : Set (BessagaSphere d) := { y | y ≠ bessagaSouth hd }
    have hV : IsOpen V := (isClosed_singleton (x := bessagaSouth hd)).isOpen_compl
    let emb : V → BessagaSphere d := fun y ↦
      ((stereoSouthEquiv hd).symm
        ((mkPointDeletingHomeo hd).symm (stereoSouthEquiv hd ⟨y.val, y.property⟩)).val).val
    have hemb_cont : Continuous emb := by
      refine continuous_subtypeVal.comp ((stereoSouthEquiv hd).symm.continuous.comp ?_)
      exact continuous_subtypeVal.comp ((mkPointDeletingHomeo hd).symm.continuous.comp
        ((stereoSouthEquiv hd).continuous.comp (Continuous.subtype_mk continuous_subtypeVal _)))
    have hgV : ContinuousOn (fun y : BessagaSphere d ↦ (stereoGlueInv hd y).val) V := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine hemb_cont.congr ?_
      rintro ⟨y, hy⟩
      change emb ⟨y, hy⟩ = (stereoGlueInv hd y).val
      dsimp only [stereoGlueInv, emb]
      split_ifs with h
      · exact absurd h hy
      · rfl
    change ContinuousAt (Set.codRestrict (fun y ↦ (stereoGlueInv hd y).val)
      { z | z ≠ bessagaNorth hd } fun y ↦ (stereoGlueInv hd y).property) v
    rw [continuousAt_codRestrict_iff]
    exact hgV.continuousAt (hV.mem_nhds hv_ne)

private noncomputable def stereoGlueEquiv {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : BessagaData H} (hd : IsBessagaData d) :
    { z : BessagaSphere d // z ≠ bessagaNorth hd } ≃ₜ BessagaSphere d where
  toFun := stereoGlueFun hd
  invFun := stereoGlueInv hd
  left_inv := stereoGlueFun_left_inv hd
  right_inv := stereoGlueFun_right_inv hd
  continuous_toFun := stereoGlueFun_cont hd
  continuous_invFun := stereoGlueInv_cont hd

private noncomputable def cleKerProdReal {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : StrongDual ℝ E) (hφ : φ ≠ 0) :
    E ≃L[ℝ] LinearMap.ker (φ : E →ₗ[ℝ] ℝ) × ℝ := by
  classical
  have hv : ∃ v : E, φ v ≠ 0 := by
    by_contra! h
    exact hφ (ContinuousLinearMap.ext h)
  let v : E := hv.choose
  have hv_ne : φ v ≠ 0 := hv.choose_spec
  let u : E := (φ v)⁻¹ • v
  have hu : φ u = 1 := by simp [u, map_smul, smul_eq_mul, inv_mul_cancel₀ hv_ne]
  exact
    { toFun := fun x ↦ (⟨x - φ x • u, by simp [LinearMap.mem_ker, hu]⟩, φ x)
      invFun := fun p ↦ (p.1 : E) + p.2 • u
      map_add' := fun x y ↦ by ext <;> simp [map_add, add_smul]; abel
      map_smul' := fun r x ↦ by ext <;> simp [map_smul, mul_smul, smul_sub]
      left_inv := fun x ↦ by dsimp; abel
      right_inv := fun p ↦ by
        have hp : φ (p.1 : E) = 0 := LinearMap.mem_ker.mp p.1.property
        ext <;> simp [hp, hu]
      continuous_toFun :=
        (Continuous.subtype_mk (continuous_id.sub (φ.continuous.smul continuous_const))
          fun x ↦ LinearMap.mem_ker.mpr (by
            change φ (x - φ x • u) = 0
            rw [map_sub, map_smul, hu, smul_eq_mul, mul_one, sub_self])).prodMk φ.continuous
      continuous_invFun :=
        (continuous_subtypeVal.comp continuous_fst).add
          (continuous_snd.smul continuous_const) }

private noncomputable def sphereHomeomorphUnitSphere {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (x₀ : E) {r : ℝ} (hr : 0 < r) :
    Metric.sphere x₀ r ≃ₜ Metric.sphere (0 : E) 1 where
  toFun x := ⟨r⁻¹ • (x.val - x₀), by
    have hx : ‖x.val - x₀‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using x.property
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le,
      hx, inv_mul_cancel₀ hr.ne']⟩
  invFun y := ⟨x₀ + r • y.val, by
    have hy : ‖y.val‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr.le, hy, mul_one]⟩
  left_inv x := by ext; simp [smul_smul, mul_inv_cancel₀ hr.ne']
  right_inv y := by ext; simp [smul_smul, inv_mul_cancel₀ hr.ne']
  continuous_toFun := Continuous.subtype_mk
    (continuous_const.smul (continuous_subtypeVal.sub continuous_const)) _
  continuous_invFun := Continuous.subtype_mk
    (continuous_const.add (continuous_const.smul continuous_subtypeVal)) _

end SphereHyperplane

/-! ### 4. Main Theorems -/

section MainTheorems

/-- **Bessaga's point-deleting homeomorphism**: removing the origin from any infinite-dimensional
real Banach space `E` leaves a space homeomorphic to `E`. -/
theorem nonempty_compl_zero_homeomorph_of_not_finiteDimensional
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hE : ¬ FiniteDimensional ℝ E) :
    Nonempty ({ x : E // x ≠ 0 } ≃ₜ E) := by
  obtain ⟨d, hd⟩ := exists_bessagaData hE
  exact ⟨mkPointDeletingHomeo hd⟩

/-- **Bessaga's point-deleting homeomorphism** over `𝕜` (`[RCLike 𝕜]`): removing any point
`x₀ : E` from an infinite-dimensional real or complex Banach space `E` leaves a space homeomorphic
to `E`. -/
theorem nonempty_compl_singleton_homeomorph_of_not_finiteDimensional
    {𝕜 : Type*} [RCLike 𝕜] {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] (hE : ¬ FiniteDimensional 𝕜 E) (x₀ : E) :
    Nonempty (({x₀}ᶜ : Set E) ≃ₜ E) := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  have hE_real : ¬ FiniteDimensional ℝ E := fun _ ↦
    hE (Module.Finite.of_restrictScalars_finite ℝ 𝕜 E)
  obtain ⟨e⟩ := nonempty_compl_zero_homeomorph_of_not_finiteDimensional hE_real
  let trans : ({x₀}ᶜ : Set E) ≃ₜ { y : E // y ≠ 0 } :=
    { toFun := fun x ↦ ⟨x.val - x₀, sub_ne_zero.mpr x.property⟩
      invFun := fun y ↦ ⟨y.val + x₀, by simpa using y.property⟩
      left_inv := fun ⟨x, _⟩ ↦ by ext; simp
      right_inv := fun ⟨y, _⟩ ↦ by ext; simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨trans.trans e⟩

/-- **Bessaga's sphere–hyperplane homeomorphism** (product form): if `E ≃L[ℝ] H × ℝ` for an
infinite-dimensional real Banach space `H`, then the unit sphere of `E` is homeomorphic to `H`. -/
theorem nonempty_sphere_homeomorph_of_cle_prod_real
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type v} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (hH : ¬ FiniteDimensional ℝ H) (eH : E ≃L[ℝ] H × ℝ) :
    Nonempty (Metric.sphere (0 : E) 1 ≃ₜ H) := by
  obtain ⟨d, hd⟩ := exists_bessagaData hH
  exact ⟨(radialSphereEquiv hd eH).trans
    ((stereoGlueEquiv hd).symm.trans (stereoNorthEquiv hd))⟩

/-- **Bessaga's sphere–hyperplane homeomorphism**: for any infinite-dimensional real Banach space
`E`, nonzero continuous linear functional `φ : StrongDual ℝ E`, center `x₀ : E`, and radius
`0 < r`, `Metric.sphere x₀ r` is homeomorphic to the closed hyperplane
`LinearMap.ker (φ : E →ₗ[ℝ] ℝ)`. -/
theorem nonempty_sphere_homeomorph_ker_of_not_finiteDimensional
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hE : ¬ FiniteDimensional ℝ E) (φ : StrongDual ℝ E) (hφ : φ ≠ 0)
    (x₀ : E) {r : ℝ} (hr : 0 < r) :
    Nonempty (Metric.sphere x₀ r ≃ₜ LinearMap.ker (φ : E →ₗ[ℝ] ℝ)) := by
  let H := LinearMap.ker (φ : E →ₗ[ℝ] ℝ)
  let eH : E ≃L[ℝ] H × ℝ := cleKerProdReal φ hφ
  have hH_inf : ¬ FiniteDimensional ℝ H := fun _ ↦
    hE eH.symm.toLinearEquiv.finiteDimensional
  have : CompleteSpace H :=
    (isClosed_singleton.preimage φ.continuous).completeSpace_coe
  obtain ⟨eS⟩ := nonempty_sphere_homeomorph_of_cle_prod_real hH_inf eH
  exact ⟨(sphereHomeomorphUnitSphere x₀ hr).trans eS⟩

end MainTheorems

/-! ### 5. Non-Vacuity Witnesses and Finite-Dimensional Sharpness -/

section WitnessesAndSharpness

/-- Coordinate projection at index `0` on `ℓ²(ℕ, ℝ)`, used as a concrete nonzero
`StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)` witness. -/
@[expose]
noncomputable def lpTwoCoordZero : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun x ↦ by
      change ‖x 0‖ ≤ 1 * ‖x‖
      simpa [one_mul] using
        lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x 0

@[simp]
theorem lpTwoCoordZero_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) : lpTwoCoordZero x = x 0 :=
  rfl

private lemma lpTwoCoordZero_ne_zero : lpTwoCoordZero ≠ 0 := by
  intro h0
  let x : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have h1 : lpTwoCoordZero x = 0 := by simp [h0]
  have h2 : lpTwoCoordZero x = 1 := by
    change x 0 = 1
    simp [x]
  linarith

/-- Non-vacuity witness: the punctured Hilbert sequence space `ℓ²(ℕ, ℝ) \ {0}` is
homeomorphic to `ℓ²(ℕ, ℝ)`. -/
theorem nonempty_compl_zero_homeomorph_lp_two :
    Nonempty (({(0 : lp (fun _ : ℕ ↦ ℝ) 2)}ᶜ : Set (lp (fun _ : ℕ ↦ ℝ) 2)) ≃ₜ
      lp (fun _ : ℕ ↦ ℝ) 2) :=
  nonempty_compl_singleton_homeomorph_of_not_finiteDimensional (𝕜 := ℝ)
    _root_.NormedSpace.not_finiteDimensional_lp_two 0

/-- Non-vacuity witness: the unit sphere of `ℓ²(ℕ, ℝ)` is homeomorphic to the kernel
hyperplane `LinearMap.ker (lpTwoCoordZero : _ →ₗ[ℝ] ℝ)`. -/
theorem nonempty_sphere_homeomorph_ker_lp_two :
    Nonempty (Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 ≃ₜ
      LinearMap.ker (lpTwoCoordZero : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] ℝ)) :=
  nonempty_sphere_homeomorph_ker_of_not_finiteDimensional
    _root_.NormedSpace.not_finiteDimensional_lp_two lpTwoCoordZero lpTwoCoordZero_ne_zero 0 one_pos

/-- Finite-dimensional sharpness: `ℝ \ {0}` is not homeomorphic to `ℝ` because `ℝ` is
connected whereas `ℝ \ {0}` is disconnected. -/
theorem not_nonempty_compl_zero_homeomorph_real :
    ¬ Nonempty (({(0 : ℝ)}ᶜ : Set ℝ) ≃ₜ ℝ) := by
  rintro ⟨e⟩
  have hconn : IsConnected (Set.univ : Set ({(0 : ℝ)}ᶜ : Set ℝ)) := by
    simpa [e.symm.surjective.range_eq] using
      isConnected_univ.image e.symm e.symm.continuous.continuousOn
  have hsub :
      IsPreconnected ((Subtype.val '' (Set.univ : Set ({(0 : ℝ)}ᶜ : Set ℝ))) : Set ℝ) :=
    hconn.isPreconnected.image Subtype.val continuous_subtypeVal.continuousOn
  have himg :
      Subtype.val '' (Set.univ : Set ({(0 : ℝ)}ᶜ : Set ℝ)) = ({(0 : ℝ)}ᶜ : Set ℝ) := by
    ext x; simp
  rw [himg] at hsub
  have h_not : (0 : ℝ) ∉ ({(0 : ℝ)}ᶜ : Set ℝ) := by simp
  rcases hsub.subset_or_subset (isOpen_Iio (a := (0 : ℝ))) (isOpen_Ioi (a := (0 : ℝ)))
      (Set.disjoint_left.mpr fun _ h1 h2 ↦
        lt_asymm (Set.mem_Iio.mp h1) (Set.mem_Ioi.mp h2))
      (fun x hx ↦ by
        rcases lt_trichotomy x 0 with h | rfl | h
        · exact Or.inl h
        · exact absurd hx h_not
        · exact Or.inr h) with hu_mem | hu_mem
  · exact absurd (hu_mem (show (1 : ℝ) ∈ ({(0 : ℝ)}ᶜ : Set ℝ) by norm_num)) (by norm_num)
  · exact absurd (hu_mem (show (-1 : ℝ) ∈ ({(0 : ℝ)}ᶜ : Set ℝ) by norm_num))
      (by norm_num)

/-- Finite-dimensional sharpness: the unit sphere `{-1, 1}` in `ℝ` is not homeomorphic to the
kernel hyperplane `{0}` of `ContinuousLinearMap.id ℝ ℝ`. -/
theorem not_nonempty_sphere_homeomorph_ker_real :
    ¬ Nonempty (Metric.sphere (0 : ℝ) 1 ≃ₜ
      LinearMap.ker ((ContinuousLinearMap.id ℝ ℝ : StrongDual ℝ ℝ) :
        ℝ →ₗ[ℝ] ℝ)) := by
  rintro ⟨e⟩
  have h1 : (1 : ℝ) ∈ Metric.sphere (0 : ℝ) 1 := by norm_num
  have hm1 : (-1 : ℝ) ∈ Metric.sphere (0 : ℝ) 1 := by norm_num
  have hker :
      ∀ y : LinearMap.ker ((ContinuousLinearMap.id ℝ ℝ : StrongDual ℝ ℝ) :
        ℝ →ₗ[ℝ] ℝ),
        y = 0 := fun y ↦ Subtype.ext (by simpa [LinearMap.mem_ker] using y.property)
  have heq : e ⟨1, h1⟩ = e ⟨-1, hm1⟩ := (hker _).trans (hker _).symm
  have hinj := congr_arg Subtype.val (e.injective heq)
  norm_num at hinj

end WitnessesAndSharpness

end PaperLib.TopologicalSpace
