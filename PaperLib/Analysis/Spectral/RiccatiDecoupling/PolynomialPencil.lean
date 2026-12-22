/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Polynomial.Roots
import TauCeti.Analysis.Complex.ImplicitFunction
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic
import TauCeti.Topology.Algebra.Polynomial.Root.Multiplicity

/-!
# Root Continuity under Degree Drop, Holomorphic Simple-Root Branches, and Complex Taylor Tails

Analytical infrastructure under standard Lean axioms for parameter-dependent univariate complex
polynomial pencils whose leading coefficients may vanish at the central parameter (causing degree
drop and roots escaping to infinity), together with holomorphic implicit-function continuation of
simple roots and quadratic Taylor-remainder bounds for one-variable complex analytic functions.

## Main declarations

* `Polynomial.eventually_rel_roots_filter_norm_lt_of_continuousAt`: Möbius-reversal continuity of
  roots on bounded balls `‖w‖ < M` for families `F : B → ℂ[X]` of locally bounded degree
  `(F x).natDegree ≤ D` with `F x₀ ≠ 0`, allowing degree drop at `x₀`.
* `Polynomial.eventually_countP_roots_mem_ball_eq_of_continuousAt`: local constancy of the
  multiplicity-counted root count `(F x).roots.countP (· ∈ Metric.ball z₀ ε)` around an isolated
  point `z₀` under locally bounded degree.
* `Polynomial.eventually_exists_root_norm_sub_lt_of_mem_roots`,
  `Polynomial.eventually_exists_root_norm_sub_lt_of_isRoot`: existence of nearby roots for every
  central root of `F x₀` under locally bounded degree.
* `Polynomial.exists_analyticAt_root_of_rootMultiplicity_eq_one`: holomorphic continuation, local
  uniqueness, and local simplicity of a simple root `r₀` of an analytic polynomial family
  `G : ℂ → ℂ[X]` of locally bounded degree.
* `Complex.analyticAt_isBigO_sub_pow_of_iteratedDeriv_eq_zero`: order-`N` big-O bound
  `f =O[𝓝 z₀] (fun z ↦ (z - z₀) ^ N)` when all iterated derivatives below `N` vanish at `z₀`.
* `Complex.analyticAt_sub_linear_isBigO_sq`, `Complex.analyticAt_sub_linear_hasSum`: quadratic
  big-O bound and power-series expansion on a ball for the first-order Taylor remainder
  `f z - f z₀ - deriv f z₀ * (z - z₀)`.
* `Polynomial.degree_drop_quadratic_roots_witness`,
  `Polynomial.sq_sub_C_simple_and_coalescing_witness`: concrete degree-drop (`C t * X ^ 2 + X - 1`
  at `t = 0`) and simple-versus-coalescing (`X ^ 2 - C z` at `z = 1` versus `z = 0`) witnesses.

## References

* Hongguo Xu, *Invariant subspace perturbation of a matrix with Jordan blocks*, arXiv:2311.12219
  (2023) (source licensed under CC0 1.0).
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal Polynomial

/-! ### Multiset filtering under a lifted relation -/

private lemma Multiset.Rel.filter_of_iff {α β : Type*} {r : α → β → Prop}
    {s : Multiset α} {t : Multiset β} (h : s.Rel r t)
    (p : α → Prop) [DecidablePred p] (q : β → Prop) [DecidablePred q]
    (hpq : ∀ a ∈ s, ∀ b ∈ t, r a b → (p a ↔ q b)) :
    (s.filter p).Rel r (t.filter q) := by
  induction h with
  | zero => simp
  | @cons a b s' t' hab hst ih =>
    have hiff := hpq a (Multiset.mem_cons_self a s') b (Multiset.mem_cons_self b t') hab
    have ih' := ih fun x hx y hy hxy ↦
      hpq x (Multiset.mem_cons_of_mem hx) y (Multiset.mem_cons_of_mem hy) hxy
    by_cases hpa : p a
    · rw [Multiset.filter_cons_of_pos s' hpa, Multiset.filter_cons_of_pos t' (hiff.mp hpa)]
      exact Multiset.Rel.cons hab ih'
    · rw [Multiset.filter_cons_of_neg s' hpa, Multiset.filter_cons_of_neg t' (mt hiff.mpr hpa)]
      exact ih'

namespace Polynomial

/-! ### Continuity of roots under locally bounded degree via Möbius reversal -/

section MobiusRoots

private theorem exists_eval_ne_zero_complex {p : ℂ[X]} (hp : p ≠ 0) : ∃ α : ℂ, p.eval α ≠ 0 := by
  by_contra! hall
  refine hp (eq_zero_of_infinite_isRoot p ?_)
  have heq : {z : ℂ | p.IsRoot z} = Set.univ := Set.ext fun z ↦ by simp [IsRoot, hall z]
  rw [heq]
  exact Set.infinite_univ

private theorem reflect_one_X_sub_C {K : Type*} [Field K] {u : K} (hu : u ≠ 0) :
    reflect 1 (X - C u) = C (-u) * (X - C u⁻¹) := by
  simp only [reflect_sub, reflect_one_X, reflect_C, pow_one, mul_sub, ← C_mul, neg_mul,
    mul_inv_cancel₀ hu, map_neg, map_one]
  ring

private theorem exists_C_mul_reflect_prod_X_sub_C {K : Type*} [Field K] (m : Multiset K)
    (hm : ∀ u ∈ m, u ≠ 0) :
    ∃ c : K, c ≠ 0 ∧
      reflect m.card (m.map fun u ↦ X - C u).prod =
        C c * (m.map fun u ↦ X - C u⁻¹).prod := by
  induction m using Multiset.induction_on with
  | empty =>
    refine ⟨1, one_ne_zero, ?_⟩
    simp
  | cons u m ih =>
    have hu : u ≠ 0 := hm u (Multiset.mem_cons_self u m)
    obtain ⟨c, hc, heq⟩ := ih fun v hv ↦ hm v (Multiset.mem_cons_of_mem hv)
    refine ⟨-u * c, mul_ne_zero (neg_ne_zero.mpr hu) hc, ?_⟩
    have hdeg_lin : (X - C u).natDegree ≤ 1 := by
      rw [natDegree_X_sub_C]
    have hdeg_prod : (m.map fun v ↦ X - C v).prod.natDegree ≤ m.card := by
      simp
    rw [Multiset.card_cons, add_comm m.card 1, Multiset.map_cons, Multiset.prod_cons,
      reflect_mul _ _ hdeg_lin hdeg_prod, reflect_one_X_sub_C hu, heq,
      Multiset.map_cons, Multiset.prod_cons, C_mul]
    ring

private theorem roots_reflect_comp_X_add_C {K : Type*} [Field K] [IsAlgClosed K]
    {D : ℕ} {α : K} {p : K[X]} (hp : p.natDegree ≤ D) (hα : p.eval α ≠ 0) :
    (reflect D (p.comp (X + C α))).roots =
      Multiset.replicate (D - p.natDegree) 0 + p.roots.map fun r ↦ (r - α)⁻¹ := by
  have hp_ne : p ≠ 0 := fun h0 ↦ hα (by simp [h0])
  have hcard : p.roots.card = p.natDegree :=
    (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
  have hsplit : C p.leadingCoeff * (p.roots.map fun r ↦ X - C r).prod = p :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hcomp : p.comp (X + C α) =
      C p.leadingCoeff * ((p.roots.map (· - α)).map fun u ↦ X - C u).prod := by
    conv_lhs => rw [← hsplit]
    rw [mul_comp, C_comp]
    congr 1
    induction p.roots using Multiset.induction_on with
    | empty => simp
    | cons r s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, mul_comp, sub_comp, X_comp, C_comp]
      rw [ih]
      congr 1
      rw [C_sub]
      ring
  have hm_ne : ∀ u ∈ p.roots.map (· - α), u ≠ 0 := by
    intro u hu
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hu
    intro hsub
    have hrα : r = α := sub_eq_zero.mp hsub
    exact hα (hrα ▸ (mem_roots hp_ne).mp hr)
  obtain ⟨c, hc, hrefl⟩ := exists_C_mul_reflect_prod_X_sub_C (p.roots.map (· - α)) hm_ne
  have hm_card : (p.roots.map (· - α)).card = p.natDegree := by simp [hcard]
  have hD : D = (D - p.natDegree) + (p.roots.map (· - α)).card := by omega
  have hdeg_C : (C p.leadingCoeff).natDegree ≤ D - p.natDegree := by simp
  have hdeg_m : (((p.roots.map (· - α)).map fun u ↦ X - C u).prod).natDegree ≤
      (p.roots.map (· - α)).card :=
    (natDegree_multiset_prod_X_sub_C_eq_card (p.roots.map (· - α))).le
  have hmap_inv :
      ((p.roots.map (· - α)).map fun u ↦ X - C u⁻¹) =
        (p.roots.map fun r ↦ (r - α)⁻¹).map fun w ↦ X - C w := by
    rw [Multiset.map_map, Multiset.map_map]
    rfl
  have hfull : reflect D (p.comp (X + C α)) =
      C (p.leadingCoeff * c) * X ^ (D - p.natDegree) *
        ((p.roots.map fun r ↦ (r - α)⁻¹).map fun w ↦ X - C w).prod := by
    rw [hcomp]
    conv_lhs => rw [hD]
    rw [reflect_mul _ _ hdeg_C hdeg_m, reflect_C, hrefl, hmap_inv, C_mul]
    ring
  have hlc_ne : p.leadingCoeff * c ≠ 0 :=
    mul_ne_zero (leadingCoeff_ne_zero.mpr hp_ne) hc
  have hprod_ne : (((p.roots.map fun r ↦ (r - α)⁻¹).map fun w ↦ X - C w).prod) ≠ 0 :=
    Multiset.prod_ne_zero fun h0 ↦ by
      obtain ⟨w, -, hw⟩ := Multiset.mem_map.mp h0
      exact X_sub_C_ne_zero w hw
  have hpow_ne : (X : K[X]) ^ (D - p.natDegree) ≠ 0 := pow_ne_zero _ X_ne_zero
  rw [hfull, roots_mul (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hlc_ne) hpow_ne) hprod_ne),
    roots_C_mul _ hlc_ne, roots_X_pow, Multiset.nsmul_singleton, roots_multiset_prod_X_sub_C]

private theorem degree_reflect_comp_X_add_C {K : Type*} [CommRing K] {D : ℕ} {α : K} {p : K[X]}
    (hp : p.natDegree ≤ D) (hα : p.eval α ≠ 0) :
    (reflect D (p.comp (X + C α))).degree = D := by
  have hp₁ : (p.comp (X + C α)).natDegree ≤ D := by
    rwa [← taylor_apply, natDegree_taylor]
  have hle : (reflect D (p.comp (X + C α))).natDegree ≤ D :=
    natDegree_reflect_le.trans (max_eq_left hp₁).le
  have hcoeff : (reflect D (p.comp (X + C α))).coeff D = p.eval α := by
    rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero, eval_comp,
      eval_add, eval_X, eval_C, zero_add]
  have hge : D ≤ (reflect D (p.comp (X + C α))).natDegree :=
    le_natDegree_of_ne_zero (hcoeff ▸ hα)
  have hnat : (reflect D (p.comp (X + C α))).natDegree = D := le_antisymm hle hge
  have hne : reflect D (p.comp (X + C α)) ≠ 0 := fun h0 ↦ hα (by simp [← hcoeff, h0])
  rw [degree_eq_natDegree hne, hnat]

private lemma inv_sub_bound_of_norm_sub_lt {α z w : ℂ} {ε M δ : ℝ}
    (hzα : z ≠ α) (hδ1 : δ ≤ ‖(z - α)⁻¹‖ / 2)
    (hδ2 : δ ≤ min ε (M - ‖z‖) * ‖(z - α)⁻¹‖ ^ 2 / 2)
    (hw : ‖(z - α)⁻¹ - w‖ < δ) :
    w ≠ 0 ∧ ‖z - (α + w⁻¹)‖ < ε ∧ ‖α + w⁻¹‖ < M := by
  set u : ℂ := (z - α)⁻¹
  have hu_ne : u ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hzα)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hw_half : ‖u‖ / 2 < ‖w‖ := by
    have htri : ‖u‖ ≤ ‖u - w‖ + ‖w‖ := norm_le_norm_sub_add u w
    linarith
  have hw_pos : 0 < ‖w‖ := by linarith
  have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
  have hdiff_eq : z - (α + w⁻¹) = (w - u) / (u * w) := by
    have hz_eq : z - α = u⁻¹ := by simp [u]
    calc
      z - (α + w⁻¹) = (z - α) - w⁻¹ := by ring
      _ = u⁻¹ - w⁻¹ := by rw [hz_eq]
      _ = (w - u) / (u * w) := inv_sub_inv hu_ne hw_ne
  have hnorm_lt : ‖z - (α + w⁻¹)‖ < min ε (M - ‖z‖) := by
    rw [hdiff_eq, norm_div, norm_mul, norm_sub_rev]
    have hden_pos : 0 < ‖u‖ * (‖u‖ / 2) := by positivity
    have hden_lt : ‖u‖ * (‖u‖ / 2) < ‖u‖ * ‖w‖ :=
      mul_lt_mul_of_pos_left hw_half hu_pos
    calc
      ‖u - w‖ / (‖u‖ * ‖w‖) ≤ ‖u - w‖ / (‖u‖ * (‖u‖ / 2)) :=
        div_le_div_of_nonneg_left (norm_nonneg _) hden_pos hden_lt.le
      _ < δ / (‖u‖ ^ 2 / 2) := by
        have hsq : ‖u‖ * (‖u‖ / 2) = ‖u‖ ^ 2 / 2 := by ring
        rw [hsq]
        exact div_lt_div_of_pos_right hw (by positivity)
      _ ≤ (min ε (M - ‖z‖) * ‖u‖ ^ 2 / 2) / (‖u‖ ^ 2 / 2) :=
        div_le_div_of_nonneg_right hδ2 (by positivity)
      _ = min ε (M - ‖z‖) := by
        have hsq_ne : ‖u‖ ^ 2 / 2 ≠ 0 := by positivity
        rw [mul_div_assoc, mul_div_cancel_right₀ _ hsq_ne]
  refine ⟨hw_ne, hnorm_lt.trans_le (min_le_left _ _), ?_⟩
  have hM' : ‖z - (α + w⁻¹)‖ < M - ‖z‖ := hnorm_lt.trans_le (min_le_right _ _)
  have htri : ‖α + w⁻¹‖ ≤ ‖z‖ + ‖z - (α + w⁻¹)‖ := by
    simpa [norm_sub_rev] using norm_le_insert' (α + w⁻¹) z
  linarith

/-- Under continuous coefficients up to degree `D`, locally bounded degree, and `F x₀ ≠ 0`, the
polynomial family stays nonzero on a neighborhood of `x₀`. -/
theorem eventually_ne_zero_of_continuousAt_coeff {B : Type*} [TopologicalSpace B]
    {F : B → ℂ[X]} {x₀ : B} {D : ℕ}
    (hF : ∀ i ≤ D, ContinuousAt (fun x ↦ (F x).coeff i) x₀)
    (hdeg : ∀ᶠ x in 𝓝 x₀, (F x).natDegree ≤ D) (hne : F x₀ ≠ 0) :
    ∀ᶠ x in 𝓝 x₀, F x ≠ 0 := by
  have hlc : (F x₀).coeff (F x₀).natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hne
  filter_upwards [(hF _ hdeg.self_of_nhds).eventually_ne hlc] with x hx h0
  exact hx (by simp [h0])

/-- **Möbius-reversal continuity of roots on bounded discs.** Let `F : B → ℂ[X]` have continuous
coefficients up to degree `D` at `x₀`, locally bounded degree `(F x).natDegree ≤ D`, and
`F x₀ ≠ 0` (allowing `(F x₀).natDegree < D`, where roots escape to infinity). If every root of
`F x₀` lies strictly inside `{z | ‖z‖ < M}`, then for every `ε > 0`, eventually the roots of
`F x` inside `{w | ‖w‖ < M}` match those of `F x₀` bijectively with multiplicity within `ε`. -/
theorem eventually_rel_roots_filter_norm_lt_of_continuousAt {B : Type*} [TopologicalSpace B]
    {F : B → ℂ[X]} {x₀ : B} {D : ℕ}
    (hF : ∀ i ≤ D, ContinuousAt (fun x ↦ (F x).coeff i) x₀)
    (hdeg : ∀ᶠ x in 𝓝 x₀, (F x).natDegree ≤ D) (hne : F x₀ ≠ 0)
    {M : ℝ} (hbound : ∀ z ∈ (F x₀).roots, ‖z‖ < M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 x₀, (F x₀).roots.Rel (fun z w ↦ ‖z - w‖ < ε) ((F x).roots.filter (‖·‖ < M)) := by
  classical
  obtain ⟨α, hα₀⟩ := exists_eval_ne_zero_complex hne
  set P : B → ℂ[X] := fun x ↦ reflect D ((F x).comp (X + C α))
  have hP_coeff : ∀ i ≤ D, ContinuousAt (fun x ↦ (P x).coeff i) x₀ := by
    intro i hi
    have hhd := continuousAt_hasseDeriv_eval (D - i) (fun j _ hj ↦ hF j hj) hdeg
      (r := fun _ ↦ α) continuousAt_const
    refine hhd.congr (.of_forall fun x ↦ ?_)
    dsimp only [P]
    rw [coeff_reflect, revAt_le hi, ← taylor_apply, taylor_coeff]
  have hα_ev : ∀ᶠ x in 𝓝 x₀, (F x).eval α ≠ 0 :=
    (continuousAt_eval hF hdeg (r := fun _ ↦ α) continuousAt_const).eventually_ne hα₀
  have hP_deg : ∀ᶠ x in 𝓝 x₀, (P x).degree = D := by
    filter_upwards [hdeg, hα_ev] with x hx_deg hx_α
    exact degree_reflect_comp_X_add_C hx_deg hx_α
  have hδ₀_pos : 0 < (max M 0 + ‖α‖ + 1)⁻¹ := by
    have hden : 0 < max M 0 + ‖α‖ + 1 := by
      have hm0 : 0 ≤ max M 0 := le_max_right M 0
      have hα_nn : 0 ≤ ‖α‖ := norm_nonneg α
      linarith
    exact inv_pos.mpr hden
  have hfin_δ : ∃ δ > 0, δ ≤ (max M 0 + ‖α‖ + 1)⁻¹ ∧
      ∀ z ∈ (F x₀).roots,
        δ ≤ ‖(z - α)⁻¹‖ / 2 ∧ δ ≤ min ε (M - ‖z‖) * ‖(z - α)⁻¹‖ ^ 2 / 2 := by
    suffices ∀ S : Finset ℂ, (∀ z ∈ S, z ∈ (F x₀).roots) →
        ∃ δ > 0, δ ≤ (max M 0 + ‖α‖ + 1)⁻¹ ∧
          ∀ z ∈ S, δ ≤ ‖(z - α)⁻¹‖ / 2 ∧ δ ≤ min ε (M - ‖z‖) * ‖(z - α)⁻¹‖ ^ 2 / 2 by
      obtain ⟨δ, hδ_pos, hδ_inf, hδ_S⟩ :=
        this (F x₀).roots.toFinset (fun z hz ↦ Multiset.mem_toFinset.mp hz)
      exact ⟨δ, hδ_pos, hδ_inf, fun z hz ↦ hδ_S z (Multiset.mem_toFinset.mpr hz)⟩
    intro S hS
    induction S using Finset.induction_on with
    | empty => exact ⟨(max M 0 + ‖α‖ + 1)⁻¹, hδ₀_pos, le_rfl, by simp⟩
    | insert z S hzS ih =>
      obtain ⟨δ₁, hδ₁_pos, hδ₁_inf, hδ₁_S⟩ :=
        ih fun w hw ↦ hS w (Finset.mem_insert_of_mem hw)
      have hz_mem : z ∈ (F x₀).roots := hS z (Finset.mem_insert_self z S)
      have hzα : z ≠ α := fun heq ↦ hα₀ (heq ▸ (mem_roots hne).mp hz_mem)
      have hu_pos : 0 < ‖(z - α)⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero (sub_ne_zero.mpr hzα))
      have hM_pos : 0 < M - ‖z‖ := sub_pos.mpr (hbound z hz_mem)
      have hη_pos : 0 < min ε (M - ‖z‖) := lt_min hε hM_pos
      set δ₂ := min (‖(z - α)⁻¹‖ / 2) (min ε (M - ‖z‖) * ‖(z - α)⁻¹‖ ^ 2 / 2)
      have hδ₂_pos : 0 < δ₂ := lt_min (half_pos hu_pos) (by positivity)
      refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, (min_le_left _ _).trans hδ₁_inf, ?_⟩
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hwS
      · exact ⟨(min_le_right _ _).trans (min_le_left _ _),
          (min_le_right _ _).trans (min_le_right _ _)⟩
      · exact ⟨(min_le_left _ _).trans (hδ₁_S w hwS).1,
          (min_le_left _ _).trans (hδ₁_S w hwS).2⟩
  obtain ⟨δ, hδ_pos, hδ_inf, hδ_roots⟩ := hfin_δ
  filter_upwards [eventually_rel_roots_norm_sub_lt hP_coeff hP_deg hδ_pos, hdeg, hα_ev]
    with x hrelP hx_deg hx_α
  have hx_ne : F x ≠ 0 := fun h0 ↦ hx_α (by simp [h0])
  have hPx₀_roots : (P x₀).roots =
      Multiset.replicate (D - (F x₀).natDegree) 0 + (F x₀).roots.map fun z ↦ (z - α)⁻¹ :=
    roots_reflect_comp_X_add_C hdeg.self_of_nhds hα₀
  have hPx_roots : (P x).roots =
      Multiset.replicate (D - (F x).natDegree) 0 + (F x).roots.map fun r ↦ (r - α)⁻¹ :=
    roots_reflect_comp_X_add_C hx_deg hx_α
  rw [hPx₀_roots, hPx_roots] at hrelP
  have hfilt := hrelP.filter_of_iff (fun u : ℂ ↦ u ≠ 0) (fun w : ℂ ↦ w ≠ 0 ∧ ‖α + w⁻¹‖ < M)
    fun u hu w _ huw ↦ by
      rcases Multiset.mem_add.mp hu with hu0 | hu1
      · rw [Multiset.mem_replicate] at hu0
        rcases hu0 with ⟨-, rfl⟩
        simp only [ne_eq, not_true_eq_false, false_iff, not_and, not_lt]
        intro hw_ne
        have hw_lt : ‖w‖ < (max M 0 + ‖α‖ + 1)⁻¹ := by
          simpa using huw.trans_le hδ_inf
        have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
        have hK_pos : 0 < max M 0 + ‖α‖ + 1 := inv_pos.mp hδ₀_pos
        have hinv_gt : max M 0 + ‖α‖ + 1 < ‖w⁻¹‖ := by
          rw [norm_inv]
          exact (lt_inv_comm₀ hw_pos hK_pos).mp hw_lt
        have htri : ‖w⁻¹‖ ≤ ‖α + w⁻¹‖ + ‖α‖ := by
          calc
            ‖w⁻¹‖ = ‖(α + w⁻¹) - α‖ := by ring_nf
            _ ≤ ‖α + w⁻¹‖ + ‖α‖ := norm_sub_le _ _
        have hM0 : M ≤ max M 0 := le_max_left M 0
        linarith
      · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hu1
        have hzα : z ≠ α := fun heq ↦ hα₀ (heq ▸ (mem_roots hne).mp hz)
        have hu_ne : (z - α)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hzα)
        obtain ⟨h1, h2⟩ := hδ_roots z hz
        obtain ⟨hw_ne, -, hwM⟩ := inv_sub_bound_of_norm_sub_lt hzα h1 h2 huw
        simp [hu_ne, hw_ne, hwM]
  have hL_eq :
      (Multiset.replicate (D - (F x₀).natDegree) (0 : ℂ) +
        (F x₀).roots.map fun z ↦ (z - α)⁻¹).filter (fun u ↦ u ≠ 0) =
        (F x₀).roots.map fun z ↦ (z - α)⁻¹ := by
    rw [Multiset.filter_add,
      Multiset.filter_eq_nil.mpr (fun u hu ↦ by simp [Multiset.mem_replicate.mp hu]),
      zero_add, Multiset.filter_eq_self]
    intro u hu
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hu
    have hzα : z ≠ α := fun heq ↦ hα₀ (heq ▸ (mem_roots hne).mp hz)
    exact inv_ne_zero (sub_ne_zero.mpr hzα)
  have hR_eq' :
      ((F x).roots.map fun r ↦ (r - α)⁻¹).filter (fun w ↦ w ≠ 0 ∧ ‖α + w⁻¹‖ < M) =
        ((F x).roots.filter (‖·‖ < M)).map fun r ↦ (r - α)⁻¹ := by
    rw [Multiset.filter_map]
    congr 1
    refine Multiset.filter_congr fun r hr ↦ ?_
    have hrα : r ≠ α := fun heq ↦ hx_α (heq ▸ (mem_roots hx_ne).mp hr)
    have hinv_ne : (r - α)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hrα)
    simp [hinv_ne]
  have hR_full :
      (Multiset.replicate (D - (F x).natDegree) (0 : ℂ) +
        (F x).roots.map fun r ↦ (r - α)⁻¹).filter (fun w ↦ w ≠ 0 ∧ ‖α + w⁻¹‖ < M) =
        ((F x).roots.filter (‖·‖ < M)).map fun r ↦ (r - α)⁻¹ := by
    rw [Multiset.filter_add,
      Multiset.filter_eq_nil.mpr (fun w hw ↦ by simp [Multiset.mem_replicate.mp hw]),
      zero_add, hR_eq']
  rw [hL_eq, hR_full, Multiset.rel_map] at hfilt
  refine hfilt.mono fun z hz r _ hzr ↦ ?_
  have hzα : z ≠ α := fun heq ↦ hα₀ (heq ▸ (mem_roots hne).mp hz)
  obtain ⟨h1, h2⟩ := hδ_roots z hz
  obtain ⟨-, hlt, -⟩ := inv_sub_bound_of_norm_sub_lt hzα h1 h2 hzr
  have hr_eq : α + ((r - α)⁻¹)⁻¹ = r := by simp
  rwa [hr_eq] at hlt

/-- **Local root-count constancy in an isolated disc under locally bounded degree.** Let
`F : B → ℂ[X]` have continuous coefficients up to `D` at `x₀`, `(F x).natDegree ≤ D` near `x₀`,
and `F x₀ ≠ 0`. If every root `z ≠ z₀` of `F x₀` satisfies `2 * ε ≤ ‖z - z₀‖` (`ε > 0`), then
near `x₀` the number of roots of `F x` in `Metric.ball z₀ ε` (counted with multiplicity) equals
`(F x₀).rootMultiplicity z₀`. -/
theorem eventually_countP_roots_mem_ball_eq_of_continuousAt {B : Type*} [TopologicalSpace B]
    {F : B → ℂ[X]} {x₀ : B} {D : ℕ}
    (hF : ∀ i ≤ D, ContinuousAt (fun x ↦ (F x).coeff i) x₀)
    (hdeg : ∀ᶠ x in 𝓝 x₀, (F x).natDegree ≤ D) (hne : F x₀ ≠ 0)
    {z₀ : ℂ} {ε : ℝ} [DecidablePred (· ∈ Metric.ball z₀ ε)] (hε : 0 < ε)
    (hsep : ∀ z ∈ (F x₀).roots, z ≠ z₀ → 2 * ε ≤ ‖z - z₀‖) :
    ∀ᶠ x in 𝓝 x₀, (F x).roots.countP (· ∈ Metric.ball z₀ ε) = (F x₀).rootMultiplicity z₀ := by
  classical
  set M : ℝ := max (‖z₀‖ + ε) (((F x₀).roots.map (‖·‖)).sum + 1)
  have hbound : ∀ z ∈ (F x₀).roots, ‖z‖ < M := by
    intro z hz
    have hle : ‖z‖ ≤ ((F x₀).roots.map (‖·‖)).sum :=
      Multiset.single_le_sum
        (fun r hr ↦ by obtain ⟨w, -, rfl⟩ := Multiset.mem_map.mp hr; exact norm_nonneg w)
        ‖z‖ (Multiset.mem_map_of_mem (‖·‖) hz)
    have hlt : ‖z‖ < ((F x₀).roots.map (‖·‖)).sum + 1 := by linarith
    exact hlt.trans_le (le_max_right _ _)
  filter_upwards [eventually_rel_roots_filter_norm_lt_of_continuousAt hF hdeg hne hbound hε]
    with x hrel
  have hfilt := hrel.filter_of_iff (· = z₀) (· ∈ Metric.ball z₀ ε) fun z hz w _ hzw ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    refine ⟨fun heq ↦ by simpa [heq, norm_sub_rev] using hzw, fun hwz₀ ↦ ?_⟩
    by_contra hne_z
    have h2ε := hsep z hz hne_z
    have htri : ‖z - z₀‖ ≤ ‖z - w‖ + ‖w - z₀‖ := norm_sub_le_norm_sub_add_norm_sub z w z₀
    linarith
  have hcard : ((F x₀).roots.filter (· = z₀)).card =
      (((F x).roots.filter (‖·‖ < M)).filter (· ∈ Metric.ball z₀ ε)).card :=
    Multiset.card_eq_card_of_rel hfilt
  have hL : ((F x₀).roots.filter (· = z₀)).card = (F x₀).rootMultiplicity z₀ := by
    rw [← count_roots, Multiset.count, Multiset.countP_eq_card_filter]
    congr 1
    exact Multiset.filter_congr fun z _ ↦ eq_comm
  have hR : (((F x).roots.filter (‖·‖ < M)).filter (· ∈ Metric.ball z₀ ε)).card =
      (F x).roots.countP (· ∈ Metric.ball z₀ ε) := by
    rw [Multiset.filter_filter, Multiset.countP_eq_card_filter]
    congr 1
    refine Multiset.filter_congr fun w _ ↦ ?_
    refine ⟨fun h ↦ h.1, fun hw ↦ ⟨hw, ?_⟩⟩
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have htri : ‖w‖ ≤ ‖z₀‖ + ‖w - z₀‖ := norm_le_insert' w z₀
    have hM1 : ‖z₀‖ + ε ≤ M := le_max_left _ _
    linarith
  omega

/-- **Existence of nearby roots under locally bounded degree (`mem_roots` version).** If
`r₀ ∈ (F x₀).roots`, then for every `ε > 0`, eventually `F x` has a root within `ε` of `r₀`. -/
theorem eventually_exists_root_norm_sub_lt_of_mem_roots {B : Type*} [TopologicalSpace B]
    {F : B → ℂ[X]} {x₀ : B} {D : ℕ}
    (hF : ∀ i ≤ D, ContinuousAt (fun x ↦ (F x).coeff i) x₀)
    (hdeg : ∀ᶠ x in 𝓝 x₀, (F x).natDegree ≤ D) {r₀ : ℂ}
    (hr₀ : r₀ ∈ (F x₀).roots) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 x₀, ∃ r ∈ (F x).roots, ‖r - r₀‖ < ε := by
  have hne : F x₀ ≠ 0 := ne_zero_of_mem_roots hr₀
  set M : ℝ := ((F x₀).roots.map (‖·‖)).sum + 1
  have hbound : ∀ z ∈ (F x₀).roots, ‖z‖ < M := by
    intro z hz
    have hle : ‖z‖ ≤ ((F x₀).roots.map (‖·‖)).sum :=
      Multiset.single_le_sum
        (fun r hr ↦ by obtain ⟨w, -, rfl⟩ := Multiset.mem_map.mp hr; exact norm_nonneg w)
        ‖z‖ (Multiset.mem_map_of_mem (‖·‖) hz)
    linarith
  filter_upwards [eventually_rel_roots_filter_norm_lt_of_continuousAt hF hdeg hne hbound hε]
    with x hrel
  obtain ⟨r, hr_filt, hdist⟩ := Multiset.exists_mem_of_rel_of_mem hrel hr₀
  exact ⟨r, (Multiset.mem_filter.mp hr_filt).1, by rwa [norm_sub_rev]⟩

/-- **Existence of nearby roots under locally bounded degree (`IsRoot` version).** If `F x₀ ≠ 0`
and `(F x₀).IsRoot r₀`, then for every `ε > 0`, eventually `F x` has a root within `ε` of `r₀`. -/
theorem eventually_exists_root_norm_sub_lt_of_isRoot {B : Type*} [TopologicalSpace B]
    {F : B → ℂ[X]} {x₀ : B} {D : ℕ}
    (hF : ∀ i ≤ D, ContinuousAt (fun x ↦ (F x).coeff i) x₀)
    (hdeg : ∀ᶠ x in 𝓝 x₀, (F x).natDegree ≤ D) (hne : F x₀ ≠ 0) {r₀ : ℂ}
    (hr₀ : (F x₀).IsRoot r₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 x₀, ∃ r ∈ (F x).roots, ‖r - r₀‖ < ε :=
  eventually_exists_root_norm_sub_lt_of_mem_roots hF hdeg ((mem_roots hne).mpr hr₀) hε

end MobiusRoots

/-! ### Simple roots and holomorphic root branches -/

section SimpleRootBranch

/-- **Holomorphic implicit-function theorem for simple polynomial roots.** Let `G : ℂ → ℂ[X]` have
analytic coefficients up to degree `D` at `z₀`, locally bounded degree `(G z).natDegree ≤ D` near
`z₀`, and a simple root `r₀` at `z₀` (`(G z₀).rootMultiplicity r₀ = 1`). Then there exists an
analytic function `r : ℂ → ℂ` at `z₀` with `r z₀ = r₀` that is locally the unique root of `G z`
near `(z₀, r₀)` and remains a simple root near `z₀`. -/
theorem exists_analyticAt_root_of_rootMultiplicity_eq_one
    {G : ℂ → ℂ[X]} {z₀ r₀ : ℂ} {D : ℕ}
    (hG : ∀ i ≤ D, AnalyticAt ℂ (fun z ↦ (G z).coeff i) z₀)
    (hdeg : ∀ᶠ z in 𝓝 z₀, (G z).natDegree ≤ D)
    (hsimple : (G z₀).rootMultiplicity r₀ = 1) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r z₀ ∧ r z₀ = r₀ ∧
      (∀ᶠ z in 𝓝 z₀, (G z).IsRoot (r z)) ∧
      (∀ᶠ p in 𝓝 (z₀, r₀), (G p.1).IsRoot p.2 → p.2 = r p.1) ∧
      (∀ᶠ z in 𝓝 z₀, (G z).rootMultiplicity (r z) = 1) := by
  have hne₀ : G z₀ ≠ 0 := fun h0 ↦ by simp [h0] at hsimple
  have hr₀ : (G z₀).IsRoot r₀ := (rootMultiplicity_pos hne₀).mp (by omega)
  have hderiv : (G z₀).derivative.eval r₀ ≠ 0 := by
    simpa [IsRoot] using (rootMultiplicity_eq_one_iff hne₀ hr₀).mp hsimple
  set g : ℂ × ℂ → ℂ := fun p ↦ ∑ i ∈ Finset.range (D + 1), (G p.1).coeff i * p.2 ^ i
  have hg_eq : ∀ z w : ℂ, (G z).natDegree ≤ D → g (z, w) = (G z).eval w := fun z w hz ↦
    (eval_eq_sum_range' (Nat.lt_succ_of_le hz) w).symm
  have hdeg₀ : (G z₀).natDegree ≤ D := hdeg.self_of_nhds
  have hg₀ : g (z₀, r₀) = 0 := by rw [hg_eq z₀ r₀ hdeg₀, hr₀]
  have hg_diff : ∀ᶠ p in 𝓝 (z₀, r₀), DifferentiableAt ℂ g p := by
    have hall : ∀ᶠ z in 𝓝 z₀, ∀ i ∈ Finset.range (D + 1),
        DifferentiableAt ℂ (fun ζ ↦ (G ζ).coeff i) z :=
      (eventually_all_finset (Finset.range (D + 1))).mpr fun i hi ↦
        (hG i (Finset.mem_range_succ_iff.mp hi)).eventually_analyticAt.mono
          fun _ hζ ↦ hζ.differentiableAt
    filter_upwards [continuous_fst.continuousAt.eventually hall] with p hp
    exact DifferentiableAt.fun_sum fun i hi ↦
      ((hp i hi).comp p differentiableAt_fst).mul (differentiableAt_snd.pow i)
  have hpart : HasFDerivAt (fun w ↦ g (z₀, w))
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) ((G z₀).derivative.eval r₀)) r₀ :=
    (((G z₀).hasDerivAt r₀).hasFDerivAt).congr_of_eventuallyEq
      (.of_forall fun w ↦ hg_eq z₀ w hdeg₀)
  have hpart' : HasFDerivAt (fun w ↦ g (z₀, w))
      (fderiv ℂ g (z₀, r₀) ∘L .inr ℂ ℂ ℂ) r₀ :=
    hg_diff.self_of_nhds.hasFDerivAt.comp r₀ (hasFDerivAt_prodMk_right z₀ r₀)
  have hfderiv_eq : fderiv ℂ g (z₀, r₀) ∘L .inr ℂ ℂ ℂ =
      ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) ((G z₀).derivative.eval r₀) :=
    hpart'.unique hpart
  have hinv : (fderiv ℂ g (z₀, r₀) ∘L .inr ℂ ℂ ℂ).IsInvertible := by
    rw [hfderiv_eq]
    let u := Units.mk0 ((G z₀).derivative.eval r₀) hderiv
    let e : ℂ ≃L[ℂ] ℂ :=
      { toLinearEquiv :=
          { toFun := fun w ↦ w * u.val
            invFun := fun w ↦ w * u.inv
            map_add' := fun x y ↦ add_mul x y u.val
            map_smul' := fun a x ↦ by simp [mul_assoc]
            left_inv := fun x ↦ by simp
            right_inv := fun x ↦ by simp }
        continuous_toFun := continuous_id.mul continuous_const
        continuous_invFun := continuous_id.mul continuous_const }
    refine ⟨e, ContinuousLinearMap.ext fun w ↦ ?_⟩
    simp [e, u]
  obtain ⟨ψ, hψ_an, hψ_0, hψ_apply, hψ_iff⟩ :=
    TauCeti.exists_jointImplicitFunction_of_eventually_differentiableAt (u := (z₀, r₀))
      hg_diff hinv
  dsimp only at hψ_an hψ_0 hψ_apply hψ_iff
  rw [hg₀] at hψ_an hψ_0 hψ_apply hψ_iff
  set r : ℂ → ℂ := fun z ↦ ψ (z, 0)
  have hr_z₀ : r z₀ = r₀ := hψ_0
  have hr_an : AnalyticAt ℂ r z₀ :=
    hψ_an.self_of_nhds.comp₂ analyticAt_id analyticAt_const
  have hr_root : ∀ᶠ z in 𝓝 z₀, (G z).IsRoot (r z) := by
    have hmap : ContinuousAt (fun z : ℂ ↦ (z, (0 : ℂ))) z₀ := by fun_prop
    filter_upwards [hmap.eventually hψ_apply, hdeg] with z hz hz_deg
    rw [IsRoot, ← hg_eq z (r z) hz_deg]
    exact hz
  have hr_uniq : ∀ᶠ p in 𝓝 (z₀, r₀), (G p.1).IsRoot p.2 → p.2 = r p.1 := by
    have hmap : ContinuousAt (fun p : ℂ × ℂ ↦ (p, (0 : ℂ))) (z₀, r₀) := by fun_prop
    filter_upwards [hmap.eventually hψ_iff, continuous_fst.continuousAt.eventually hdeg]
      with p hp hp_deg hroot
    have hgp : g p = 0 := by rw [hg_eq p.1 p.2 hp_deg, hroot]
    exact (hp.mp hgp).symm
  have hGz_ne : ∀ᶠ z in 𝓝 z₀, G z ≠ 0 := by
    have hlc_ne : (G z₀).coeff (G z₀).natDegree ≠ 0 := by
      simpa [coeff_natDegree] using leadingCoeff_ne_zero.mpr hne₀
    filter_upwards [(hG _ hdeg₀).continuousAt.eventually_ne hlc_ne] with z hz h0
    exact hz (by simp [h0])
  have hr_mult : ∀ᶠ z in 𝓝 z₀, (G z).rootMultiplicity (r z) = 1 := by
    have hle := eventually_rootMultiplicity_le
      (fun i hi ↦ (hG i hi).continuousAt) hdeg hr_an.continuousAt hne₀
    rw [hr_z₀, hsimple] at hle
    filter_upwards [hle, hr_root, hGz_ne] with z hz_le hz_root hz_ne
    have hz_pos : 0 < (G z).rootMultiplicity (r z) := (rootMultiplicity_pos hz_ne).mpr hz_root
    omega
  exact ⟨r, hr_an, hr_z₀, hr_root, hr_uniq, hr_mult⟩

end SimpleRootBranch

/-! ### Concrete polynomial-pencil witnesses -/

section Witnesses

/-- **Degree-drop quadratic pencil witness (`F t = C t * X ^ 2 + X - 1` at `t = 0`).** At `t = 0`
the degree drops strictly from `2` (`t ≠ 0`) to `1` (`F 0 = X - 1`), one root escapes to infinity
as `t → 0`, and the finite root near `1` persists with multiplicity `1` inside
`Metric.ball 1 (1 / 2)`. -/
theorem degree_drop_quadratic_roots_witness :
    (C (0 : ℂ) * X ^ 2 + X - 1 : ℂ[X]) = X - 1 ∧
      (C (0 : ℂ) * X ^ 2 + X - 1 : ℂ[X]).natDegree = 1 ∧
      (∀ t : ℂ, t ≠ 0 → (C t * X ^ 2 + X - 1).natDegree = 2) ∧
      (C (0 : ℂ) * X ^ 2 + X - 1 : ℂ[X]).roots = {1} ∧
      (∀ᶠ t : ℂ in 𝓝 0,
        @Multiset.countP ℂ (· ∈ Metric.ball 1 (1 / 2)) (Classical.decPred _)
          (C t * X ^ 2 + X - 1).roots = 1) := by
  have hF0 : (C (0 : ℂ) * X ^ 2 + X - 1 : ℂ[X]) = X - 1 := by simp
  have hX1 : (X - 1 : ℂ[X]) = X - C 1 := by simp
  have hdeg0 : (X - 1 : ℂ[X]).natDegree = 1 := by rw [hX1, natDegree_X_sub_C]
  have hdeg_t : ∀ t : ℂ, t ≠ 0 → (C t * X ^ 2 + X - 1).natDegree = 2 := by
    intro t ht
    rw [add_sub_assoc]
    have hlead : (C t * X ^ 2).natDegree = 2 := natDegree_C_mul_X_pow 2 t ht
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [hlead, hdeg0]; norm_num), hlead]
  have hroots0 : (X - 1 : ℂ[X]).roots = {1} := by rw [hX1, roots_X_sub_C]
  refine ⟨hF0, hF0 ▸ hdeg0, hdeg_t, hF0 ▸ hroots0, ?_⟩
  have hcont : ∀ i ≤ 2, ContinuousAt (fun t : ℂ ↦ (C t * X ^ 2 + X - 1).coeff i) 0 := by
    intro i _
    simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]
    fun_prop
  have hdeg_le : ∀ᶠ t : ℂ in 𝓝 0, (C t * X ^ 2 + X - 1).natDegree ≤ 2 :=
    .of_forall fun t ↦ by
      rcases eq_or_ne t 0 with rfl | ht
      · rw [hF0, hdeg0]; norm_num
      · rw [hdeg_t t ht]
  have hne0 : (C (0 : ℂ) * X ^ 2 + X - 1 : ℂ[X]) ≠ 0 := by
    rw [hF0, hX1]
    exact X_sub_C_ne_zero 1
  have hsep : ∀ z ∈ (C (0 : ℂ) * X ^ 2 + X - 1 : ℂ[X]).roots, z ≠ 1 →
      2 * (1 / 2 : ℝ) ≤ ‖z - 1‖ := by
    rw [hF0, hroots0]
    intro z hz hne_z
    exact absurd (Multiset.mem_singleton.mp hz) hne_z
  have hmult0 : (C (0 : ℂ) * X ^ 2 + X - 1 : ℂ[X]).rootMultiplicity 1 = 1 := by
    rw [hF0, hX1]
    exact rootMultiplicity_X_sub_C_self
  let _ : DecidablePred (· ∈ Metric.ball (1 : ℂ) (1 / 2)) := Classical.decPred _
  filter_upwards [eventually_countP_roots_mem_ball_eq_of_continuousAt
    hcont hdeg_le hne0 (by norm_num) hsep] with t ht
  exact ht.trans hmult0

/-- **Simple versus coalescing root witness (`G z = X ^ 2 - C z`).** At `z = 1` the root `1` is
simple and admits a local analytic root branch `r`, whereas at `z = 0` the root `0` has
multiplicity `2 ≠ 1` and no analytic root branch exists near `z = 0`. -/
theorem sq_sub_C_simple_and_coalescing_witness :
    ((X ^ 2 - C (1 : ℂ) : ℂ[X]).rootMultiplicity 1 = 1) ∧
      (∃ r : ℂ → ℂ, AnalyticAt ℂ r 1 ∧ r 1 = 1 ∧
        (∀ᶠ z in 𝓝 1, (X ^ 2 - C z : ℂ[X]).IsRoot (r z)) ∧
        (∀ᶠ z in 𝓝 1, (X ^ 2 - C z : ℂ[X]).rootMultiplicity (r z) = 1)) ∧
      ((X ^ 2 - C (0 : ℂ) : ℂ[X]).rootMultiplicity 0 = 2) ∧
      ((X ^ 2 - C (0 : ℂ) : ℂ[X]).rootMultiplicity 0 ≠ 1) ∧
      ¬ ∃ r : ℂ → ℂ, AnalyticAt ℂ r 0 ∧ ∀ᶠ z in 𝓝 0, (X ^ 2 - C z : ℂ[X]).IsRoot (r z) := by
  have hsimple1 : (X ^ 2 - C (1 : ℂ) : ℂ[X]).rootMultiplicity 1 = 1 := by
    have hp : (X ^ 2 - C (1 : ℂ) : ℂ[X]) ≠ 0 := by
      intro h0
      have := congrArg (eval 0) h0
      simp at this
    have hr : (X ^ 2 - C (1 : ℂ) : ℂ[X]).IsRoot 1 := by simp [IsRoot]
    rw [rootMultiplicity_eq_one_iff hp hr]
    simp [IsRoot]
  have hG_an : ∀ i ≤ 2, AnalyticAt ℂ (fun z : ℂ ↦ (X ^ 2 - C z).coeff i) 1 := by
    intro i _
    simp only [coeff_sub, coeff_X_pow, coeff_C]
    split_ifs <;> fun_prop
  have hG_deg : ∀ᶠ z : ℂ in 𝓝 1, (X ^ 2 - C z).natDegree ≤ 2 :=
    .of_forall fun z ↦
      (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  obtain ⟨r, hr_an, hr1, hr_root, -, hr_mult⟩ :=
    exists_analyticAt_root_of_rootMultiplicity_eq_one hG_an hG_deg hsimple1
  have hmult0 : (X ^ 2 - C (0 : ℂ) : ℂ[X]).rootMultiplicity 0 = 2 := by
    have heq : (X ^ 2 - C (0 : ℂ) : ℂ[X]) = (X - C 0) ^ 2 := by simp
    rw [heq, rootMultiplicity_X_sub_C_pow]
  have hno_branch : ¬ ∃ ρ : ℂ → ℂ, AnalyticAt ℂ ρ 0 ∧
      ∀ᶠ z in 𝓝 0, (X ^ 2 - C z : ℂ[X]).IsRoot (ρ z) := by
    rintro ⟨ρ, hρ_an, hρ_root⟩
    have hsq : (fun z : ℂ ↦ ρ z ^ 2) =ᶠ[𝓝 0] id := by
      filter_upwards [hρ_root] with z hz
      simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hz
      exact hz
    have hρ0 : ρ 0 = 0 := sq_eq_zero_iff.mp hsq.self_of_nhds
    have hd_sq : HasDerivAt (fun z : ℂ ↦ ρ z ^ 2) (2 * ρ 0 * deriv ρ 0) 0 := by
      simpa [pow_one] using hρ_an.differentiableAt.hasDerivAt.fun_pow 2
    rw [hρ0, mul_zero, zero_mul] at hd_sq
    have hd_id : HasDerivAt (id : ℂ → ℂ) 0 0 := (EventuallyEq.hasDerivAt_iff hsq).mp hd_sq
    exact zero_ne_one (hd_id.unique (hasDerivAt_id (0 : ℂ)))
  exact ⟨hsimple1, ⟨r, hr_an, hr1, hr_root, hr_mult⟩, hmult0, by omega, hno_branch⟩

end Witnesses

end Polynomial

namespace Complex

/-! ### Complex analytic Taylor remainders and quadratic big-O bounds -/

/-- **Order-`N` big-O bound from vanishing iterated derivatives.** If `f : ℂ → ℂ` is analytic at
`z₀` and `iteratedDeriv j f z₀ = 0` for all `j < N`, then `f =O[𝓝 z₀] (fun z ↦ (z - z₀) ^ N)`. -/
theorem analyticAt_isBigO_sub_pow_of_iteratedDeriv_eq_zero {f : ℂ → ℂ} {z₀ : ℂ} {N : ℕ}
    (hf : AnalyticAt ℂ f z₀) (h0 : ∀ j < N, iteratedDeriv j f z₀ = 0) :
    f =O[𝓝 z₀] fun z ↦ (z - z₀) ^ N := by
  have hp := hf.hasFPowerSeriesAt
  have hpart : ∀ y : ℂ,
      (FormalMultilinearSeries.ofScalars ℂ
        (fun n ↦ iteratedDeriv n f z₀ / n.factorial)).partialSum N y = 0 := by
    intro y
    rw [FormalMultilinearSeries.partialSum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    simp [h0 j (Finset.mem_range.mp hj)]
  have hbig0 := hp.isBigO_sub_partialSum_pow N
  simp only [hpart, sub_zero] at hbig0
  have htend : Tendsto (fun z : ℂ ↦ z - z₀) (𝓝 z₀) (𝓝 0) := by
    rw [← sub_self z₀]
    exact (continuous_id.tendsto z₀).sub tendsto_const_nhds
  have hcomp := hbig0.comp_tendsto htend
  simp only [Function.comp_def, add_sub_cancel] at hcomp
  refine hcomp.trans ?_
  rw [← Asymptotics.isBigO_norm_right]
  simp only [norm_pow]
  exact Asymptotics.isBigO_refl _ _

/-- **Quadratic big-O bound for the first-order Taylor remainder.** For any `f : ℂ → ℂ` analytic
at `z₀`, `f z - f z₀ - deriv f z₀ * (z - z₀) = O((z - z₀) ^ 2)` as `z → z₀`. -/
theorem analyticAt_sub_linear_isBigO_sq {f : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀) :
    (fun z ↦ f z - f z₀ - deriv f z₀ * (z - z₀)) =O[𝓝 z₀] fun z ↦ (z - z₀) ^ 2 := by
  set g : ℂ → ℂ := fun z ↦ f z - f z₀ - deriv f z₀ * (z - z₀)
  have hg : AnalyticAt ℂ g z₀ := by fun_prop
  refine analyticAt_isBigO_sub_pow_of_iteratedDeriv_eq_zero hg fun j hj ↦ ?_
  rcases j with _ | _ | j
  · simp [g]
  · rw [iteratedDeriv_one]
    have hd : HasDerivAt g (deriv f z₀ - 0 - deriv f z₀ * (1 - 0)) z₀ :=
      (hf.differentiableAt.hasDerivAt.sub (hasDerivAt_const z₀ (f z₀))).sub
        (((hasDerivAt_id z₀).sub (hasDerivAt_const z₀ z₀)).const_mul (deriv f z₀))
    rw [hd.deriv]
    ring
  · omega

/-- **Convergent power-series expansion for the first-order Taylor remainder.** For any `f : ℂ → ℂ`
analytic at `z₀`, there exist Taylor coefficients `c : ℕ → ℂ` and a radius `r > 0` such that on
`Metric.ball z₀ r`, `f z - f z₀ - deriv f z₀ * (z - z₀) = ∑' n, c (n + 2) * (z - z₀) ^ (n + 2)` in
the `HasSum` sense. -/
theorem analyticAt_sub_linear_hasSum {f : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀) :
    ∃ c : ℕ → ℂ, ∃ r > 0, ∀ z ∈ Metric.ball z₀ r,
      HasSum (fun n ↦ c (n + 2) * (z - z₀) ^ (n + 2)) (f z - f z₀ - deriv f z₀ * (z - z₀)) := by
  set c : ℕ → ℂ := fun n ↦ iteratedDeriv n f z₀ / n.factorial
  obtain ⟨R, hR⟩ := hf.hasFPowerSeriesAt
  obtain ⟨r', hr'0, hr'R⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hR.r_pos
  have hr_pos : 0 < (r' : ℝ) := mod_cast hr'0
  refine ⟨c, r', hr_pos, fun z hz ↦ ?_⟩
  have hmem : z - z₀ ∈ Metric.eball (0 : ℂ) R := by
    rw [Metric.mem_eball, edist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have he : ‖z - z₀‖ₑ < (r' : ℝ≥0∞) := by
      rw [eNorm_lt_coe]
      exact hz
    exact he.trans hr'R
  have hsum := hR.hasSum hmem
  rw [add_sub_cancel] at hsum
  have hsum' : HasSum (fun n ↦ c n * (z - z₀) ^ n) (f z) := by
    convert hsum using 1
    ext n
    simp [c, mul_comm]
  have hshift := (hasSum_nat_add_iff' 2).mpr hsum'
  convert hshift using 1
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [c, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one,
    iteratedDeriv_one, Nat.factorial_one, pow_one, sub_sub]

end Complex
