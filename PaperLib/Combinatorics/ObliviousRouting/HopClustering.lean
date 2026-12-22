/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ObliviousRouting.HopConstrained
public import Mathlib.NumberTheory.Harmonic.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Hop-Constrained Complete Metrics and Hop-Shift Padded Clustering

This module provides reusable standard-Lean-axiom infrastructure for hop-constrained weighted
distances on complete graphs and finite hop-shift padded decompositions:

1. **Real-valued bounded-hop distances (`SimpleGraph.completeHopDist`)**: finite-valued
   `hopWeightedDist` on `completeGraph V` for hop budgets `s ≥ 1`, triangle inequality,
   monotonicity in `s`, polynomial upper and lower bounds under `HasPolyBoundedWeights`, and
   shortest-path attainment.
2. **Finite uniform distributions and permutation minimizer bounds**: `PMF.uniformFintype`,
   exact uniform-map expectation formulas (`toReal_tsum_indicator_uniformFintype_map`,
   `summable_and_tsum_uniformFintype_map`), permutation minimizer `finArgmin` with exact
   `Equiv.swap` probability identities, discrete harmonic-series chain telescoping, and clamped
   Dyadic-scale interval counting bounds.
3. **Hop-shift padded clustering (`SimpleGraph.clusterCenter`, `SimpleGraph.isClusterActive`,
   `SimpleGraph.survivingSet`)**: geometrically separated ball-carving across `L = O_C(log n)`
   distance scales and `T = O_C(log^2 n / ε)` hop shifts, boundary scale stabilization, and the
   vertex-exclusion bound `card_filter_not_mem_survivingSet_le`.
-/

@[expose] public section

open Finset Function
open scoped BigOperators ENNReal

namespace SimpleGraph

/-! ### 1. Real-Valued Hop-Constrained Distances on Complete Graphs -/

section CompleteHopDist

variable {V : Type*}

/-- Real-valued `s`-hop weighted distance on `completeGraph V`, defined as the untopped value of
`(completeGraph V).hopWeightedDist (fun x y ↦ w s(x, y)) s u v` (totalized to `0` at `s = 0` when
`u ≠ v`). -/
noncomputable def completeHopDist (w : Sym2 V → ℝ) (s : ℕ) (u v : V) : ℝ :=
  ((completeGraph V).hopWeightedDist (fun x y ↦ w s(x, y)) s u v).untopD 0

lemma completeHopDist_def (w : Sym2 V → ℝ) (s : ℕ) (u v : V) :
    completeHopDist w s u v =
      ((completeGraph V).hopWeightedDist (fun x y ↦ w s(x, y)) s u v).untopD 0 := rfl

/-- On a complete graph, `hopWeightedDist` is never `⊤` for any hop budget `s ≥ 1`. -/
theorem hopWeightedDist_completeGraph_ne_top (w : Sym2 V → ℝ) {s : ℕ} (hs : 1 ≤ s) (u v : V) :
    (completeGraph V).hopWeightedDist (fun x y ↦ w s(x, y)) s u v ≠ ⊤ := by
  rw [hopWeightedDist_ne_top_iff_edist]
  by_cases huv : u = v
  · subst huv; simp
  · have hed : (completeGraph V).edist u v = 1 :=
      edist_eq_one_iff_adj.mpr (by exact huv : (completeGraph V).Adj u v)
    rw [hed]; exact_mod_cast hs

/-- For `1 ≤ s`, coercion of `completeHopDist w s u v` to `WithTop ℝ` recovers `hopWeightedDist`. -/
theorem coe_completeHopDist (w : Sym2 V → ℝ) {s : ℕ} (hs : 1 ≤ s) (u v : V) :
    (completeHopDist w s u v : WithTop ℝ) =
      (completeGraph V).hopWeightedDist (fun x y ↦ w s(x, y)) s u v := by
  have hne := hopWeightedDist_completeGraph_ne_top w hs u v
  cases hval : (completeGraph V).hopWeightedDist (fun x y ↦ w s(x, y)) s u v with
  | top => exact absurd hval hne
  | coe d => simp [completeHopDist_def, hval]

/-- Whenever `hopWeightedDist` on `completeGraph V` equals `(d : WithTop ℝ)`, `completeHopDist`
equals `d`. -/
theorem completeHopDist_eq_of_eq_coe {w : Sym2 V → ℝ} {s : ℕ} {u v : V} {d : ℝ}
    (hd : (completeGraph V).hopWeightedDist (fun x y ↦ w s(x, y)) s u v = (d : WithTop ℝ)) :
    completeHopDist w s u v = d := by
  simp [completeHopDist_def, hd]

/-- Nonnegativity of `completeHopDist` under nonnegative edge weights and `1 ≤ s`. -/
theorem completeHopDist_nonneg {w : Sym2 V → ℝ}
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    {s : ℕ} (hs : 1 ≤ s) (u v : V) :
    0 ≤ completeHopDist w s u v := by
  have hnn := hopWeightedDist_nonneg (G := completeGraph V) hw s u v
  rw [← coe_completeHopDist w hs u v] at hnn
  exact WithTop.coe_nonneg.mp hnn

@[simp, grind =]
theorem completeHopDist_self {w : Sym2 V → ℝ}
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y)) (s : ℕ) (u : V) :
    completeHopDist w s u u = 0 := by
  have hs := hopWeightedDist_self (G := completeGraph V) hw s u
  exact completeHopDist_eq_of_eq_coe (by simpa using hs)

/-- Symmetry of `completeHopDist`. -/
theorem completeHopDist_symm (w : Sym2 V → ℝ) (s : ℕ) (u v : V) :
    completeHopDist w s u v = completeHopDist w s v u := by
  have hsym := hopWeightedDist_symm (G := completeGraph V)
    (w := fun x y ↦ w s(x, y)) (fun x y ↦ by rw [Sym2.eq_swap]) s u v
  simp [completeHopDist_def, hsym]

/-- Increasing the hop budget `s₁ ≤ s₂` (`1 ≤ s₁`) cannot increase `completeHopDist`. -/
theorem completeHopDist_anti {w : Sym2 V → ℝ}
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    {s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hle : s₁ ≤ s₂) (u v : V) :
    completeHopDist w s₂ u v ≤ completeHopDist w s₁ u v := by
  have hanti := hopWeightedDist_anti_hop (G := completeGraph V) hw hle u v
  rw [← coe_completeHopDist w hs₁ u v, ← coe_completeHopDist w (hs₁.trans hle) u v,
    WithTop.coe_le_coe] at hanti
  exact hanti

/-- Hop-additive triangle inequality for `completeHopDist` when `1 ≤ s₁` and `1 ≤ s₂`. -/
theorem completeHopDist_triangle {w : Sym2 V → ℝ}
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    {s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (u v z : V) :
    completeHopDist w (s₁ + s₂) u z ≤
      completeHopDist w s₁ u v + completeHopDist w s₂ v z := by
  have htri := hopWeightedDist_triangle (G := completeGraph V) hw s₁ s₂ u v z
  rw [← coe_completeHopDist w (by omega) u z, ← coe_completeHopDist w hs₁ u v,
    ← coe_completeHopDist w hs₂ v z, ← WithTop.coe_add, WithTop.coe_le_coe] at htri
  exact htri

/-- Across distinct vertices `u ≠ v`, `completeHopDist w s u v ≤ w s(u, v)` for `1 ≤ s`. -/
theorem completeHopDist_le_weight {w : Sym2 V → ℝ}
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    {s : ℕ} (hs : 1 ≤ s) {u v : V} (huv : u ≠ v) :
    completeHopDist w s u v ≤ w s(u, v) := by
  have hadj : (completeGraph V).Adj u v := huv
  have hle := hopWeightedDist_le_weight (G := completeGraph V) hw hadj.toWalk
    (by simpa [Adj.toWalk] using hs)
  rw [← coe_completeHopDist w hs u v, Adj.toWalk, Walk.weight_cons, Walk.weight_nil, add_zero,
    WithTop.coe_le_coe] at hle
  exact hle

/-- Under `HasPolyBoundedWeights C w` on `completeGraph V` (`1 ≤ s`), all `completeHopDist`
values are at most `(|V| : ℝ) ^ C`. -/
theorem completeHopDist_le_of_poly [Fintype V] {C : ℝ} {w : Sym2 V → ℝ}
    (hw : (completeGraph V).HasPolyBoundedWeights C w) {s : ℕ} (hs : 1 ≤ s) (u v : V) :
    completeHopDist w s u v ≤ (Fintype.card V : ℝ) ^ C := by
  have hw_nn : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y) := fun x y hxy ↦ by
    by_cases hv : Nonempty V
    · exact (hw.pos ((mem_edgeSet (G := completeGraph V)).mpr hxy)).le
    · exact False.elim (hv ⟨x⟩)
  by_cases huv : u = v
  · subst huv; rw [completeHopDist_self hw_nn]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  · exact (completeHopDist_le_weight hw_nn hs huv).trans
      (hw.2 s(u, v) ((mem_edgeSet (G := completeGraph V)).mpr huv)).2

/-- Under `HasPolyBoundedWeights C w` on `completeGraph V` (`1 ≤ s`), distinct vertices `u ≠ v`
have `completeHopDist` at least `(|V| : ℝ) ^ (-C)`. -/
theorem rpow_neg_le_completeHopDist [Fintype V] [Nonempty V] {C : ℝ} {w : Sym2 V → ℝ}
    (hw : (completeGraph V).HasPolyBoundedWeights C w) {s : ℕ} (hs : 1 ≤ s)
    {u v : V} (huv : u ≠ v) :
    (Fintype.card V : ℝ) ^ (-C) ≤ completeHopDist w s u v := by
  have hw_nn : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y) :=
    fun _ _ hxy ↦ (hw.pos ((mem_edgeSet (G := completeGraph V)).mpr hxy)).le
  have hex : ∃ p : (completeGraph V).Walk u v, p.length ≤ s :=
    ⟨(by exact huv : (completeGraph V).Adj u v).toWalk, by simpa [Adj.toWalk] using hs⟩
  obtain ⟨p, _, hp_len, hp_eq⟩ := exists_isPath_length_le_weight_eq_hopWeightedDist hw_nn hex
  rw [← coe_completeHopDist w hs u v, WithTop.coe_eq_coe] at hp_eq
  rw [hp_eq]
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ x _ hadj q =>
    have hfirst : (Fintype.card V : ℝ) ^ (-C) ≤ w s(u, x) :=
      (hw.2 s(u, x) ((mem_edgeSet (G := completeGraph V)).mpr hadj)).1
    have hq : 0 ≤ q.weight (fun a b ↦ w s(a, b)) := q.weight_nonneg hw_nn
    rw [Walk.weight_cons]; linarith

/-- Attainment of `completeHopDist` by a simple path of length at most `s` when `1 ≤ s`. -/
theorem exists_isPath_completeHopDist [Finite V] {w : Sym2 V → ℝ}
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    {s : ℕ} (hs : 1 ≤ s) (u v : V) :
    ∃ p : (completeGraph V).Walk u v,
      p.IsPath ∧ p.length ≤ s ∧ p.weight (fun x y ↦ w s(x, y)) = completeHopDist w s u v := by
  have hex : ∃ p : (completeGraph V).Walk u v, p.length ≤ s := by
    by_cases huv : u = v
    · subst huv; exact ⟨Walk.nil, Nat.zero_le s⟩
    · exact ⟨(by exact huv : (completeGraph V).Adj u v).toWalk, by simpa [Adj.toWalk] using hs⟩
  obtain ⟨p, hp_path, hp_len, hp_eq⟩ := exists_isPath_length_le_weight_eq_hopWeightedDist hw hex
  rw [← coe_completeHopDist w hs u v, WithTop.coe_eq_coe] at hp_eq
  exact ⟨p, hp_path, hp_len, hp_eq.symm⟩

end CompleteHopDist

/-! ### 2. Finite Uniform Distributions, Permutation Minima, and Telescoping Helpers -/

section UniformAndHarmonic

/-- Uniform probability mass function on a nonempty finite type. -/
noncomputable def uniformFintype (Ω : Type*) [Fintype Ω] [Nonempty Ω] : PMF Ω :=
  PMF.ofFintype (fun _ ↦ (Fintype.card Ω : ℝ≥0∞)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hne : (Fintype.card Ω : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact ENNReal.mul_inv_cancel hne (ENNReal.natCast_ne_top _))

@[simp, grind =]
lemma uniformFintype_apply {Ω : Type*} [Fintype Ω] [Nonempty Ω] (ω : Ω) :
    uniformFintype Ω ω = (Fintype.card Ω : ℝ≥0∞)⁻¹ := rfl

private lemma pmf_map_indicator_tsum_eq {α β : Type*} (μ : PMF α) (φ : α → β) (S : Set β) :
    ∑' b : β, S.indicator (μ.map φ) b = ∑' a : α, (φ ⁻¹' S).indicator μ a := by
  classical
  have h1 : ∀ b : β, S.indicator (μ.map φ) b =
      ∑' a : α, if b = φ a then (φ ⁻¹' S).indicator μ a else 0 := fun b ↦ by
    by_cases hb : b ∈ S
    · simp only [Set.indicator_of_mem hb, PMF.map_apply]
      exact tsum_congr fun a ↦ by split_ifs with h <;> simp_all
    · simp only [Set.indicator_of_notMem hb]
      exact (tsum_eq_zero_iff.mpr fun a ↦ by split_ifs with h <;> simp_all).symm
  simp_rw [h1]; rw [tsum_comm]
  exact tsum_congr fun a ↦ by rw [tsum_eq_single (φ a) (fun _ hb ↦ by simp [hb])]; simp

private lemma pmf_map_expected_nonneg_eq {α β : Type*} (μ : PMF α) (φ : α → β) (g : β → ℝ)
    (hg : ∀ b : β, 0 ≤ g b) (hs : Summable (fun a : α ↦ (μ a).toReal * g (φ a))) :
    Summable (fun b : β ↦ ((μ.map φ) b).toReal * g b) ∧
      ∑' b : β, ((μ.map φ) b).toReal * g b = ∑' a : α, (μ a).toReal * g (φ a) := by
  classical
  have hI : ∑' a : α, μ a * ENNReal.ofReal (g (φ a)) =
      ENNReal.ofReal (∑' a : α, (μ a).toReal * g (φ a)) := by
    simp_rw [fun a ↦ (by rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (μ.apply_ne_top a)] :
      μ a * ENNReal.ofReal (g (φ a)) = ENNReal.ofReal ((μ a).toReal * g (φ a)))]
    exact (ENNReal.ofReal_tsum_of_nonneg
      (fun a ↦ mul_nonneg ENNReal.toReal_nonneg (hg (φ a))) hs).symm
  have hJ : ∑' b : β, (μ.map φ) b * ENNReal.ofReal (g b) =
      ∑' a : α, μ a * ENNReal.ofReal (g (φ a)) := by
    have h1 : ∀ b : β, (μ.map φ) b * ENNReal.ofReal (g b) =
        ∑' a : α, if b = φ a then μ a * ENNReal.ofReal (g (φ a)) else 0 := fun b ↦ by
      rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
      exact tsum_congr fun a ↦ by split_ifs with h <;> simp_all
    simp_rw [h1]; rw [tsum_comm]
    exact tsum_congr fun a ↦ by rw [tsum_eq_single (φ a) (fun _ hb ↦ by simp [hb])]; simp
  have hne : ∑' b : β, (μ.map φ) b * ENNReal.ofReal (g b) ≠ ⊤ := by
    rw [hJ, hI]; exact ENNReal.ofReal_ne_top
  have hto : ∀ b : β, ((μ.map φ) b * ENNReal.ofReal (g b)).toReal =
      ((μ.map φ) b).toReal * g b := fun b ↦ by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hg b)]
  refine ⟨by simpa only [hto] using ENNReal.summable_toReal hne, ?_⟩
  have htsum : ∑' b : β, ((μ.map φ) b).toReal * g b =
      (∑' b : β, (μ.map φ) b * ENNReal.ofReal (g b)).toReal := by
    simp_rw [← hto]
    exact (ENNReal.tsum_toReal_eq fun b ↦
      ENNReal.mul_ne_top ((μ.map φ).apply_ne_top b) ENNReal.ofReal_ne_top).symm
  rw [htsum, hJ, hI, ENNReal.toReal_ofReal
    (tsum_nonneg fun a ↦ mul_nonneg ENNReal.toReal_nonneg (hg (φ a)))]

/-- Real-valued probability of an event `S` under a mapped uniform distribution over a finite
sample space `Ω`. -/
theorem toReal_tsum_indicator_uniformFintype_map {Ω β : Type*} [Fintype Ω] [Nonempty Ω]
    (φ : Ω → β) (S : Set β) [DecidablePred fun ω ↦ φ ω ∈ S] :
    (∑' b : β, S.indicator ((uniformFintype Ω).map φ) b).toReal =
      (((Finset.univ : Finset Ω).filter fun ω ↦ φ ω ∈ S).card : ℝ) / Fintype.card Ω := by
  rw [pmf_map_indicator_tsum_eq, tsum_fintype]
  have hsum : ∑ ω : Ω, (φ ⁻¹' S).indicator (uniformFintype Ω) ω =
      (((Finset.univ : Finset Ω).filter fun ω ↦ φ ω ∈ S).card : ℝ≥0∞) *
        (Fintype.card Ω : ℝ≥0∞)⁻¹ := by
    have hpt : ∀ ω : Ω, (φ ⁻¹' S).indicator (uniformFintype Ω) ω =
        if φ ω ∈ S then (Fintype.card Ω : ℝ≥0∞)⁻¹ else 0 := fun ω ↦ by
      by_cases hω : φ ω ∈ S <;> simp [Set.mem_preimage, hω]
    simp_rw [hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, div_eq_mul_inv]

/-- Summability and exact real-valued average formula for a nonnegative functional `g` under a
mapped uniform distribution over a finite sample space `Ω`. -/
theorem summable_and_tsum_uniformFintype_map {Ω β : Type*} [Fintype Ω] [Nonempty Ω]
    (φ : Ω → β) (g : β → ℝ) (hg : ∀ b : β, 0 ≤ g b) :
    Summable (fun b : β ↦ (((uniformFintype Ω).map φ) b).toReal * g b) ∧
      ∑' b : β, (((uniformFintype Ω).map φ) b).toReal * g b =
        (∑ ω : Ω, g (φ ω)) / Fintype.card Ω := by
  obtain ⟨hs, heq⟩ := pmf_map_expected_nonneg_eq (uniformFintype Ω) φ g hg Summable.of_finite
  refine ⟨hs, heq.trans ?_⟩
  rw [tsum_fintype]
  have hpt : ∀ ω : Ω, ((uniformFintype Ω) ω).toReal * g (φ ω) =
      (Fintype.card Ω : ℝ)⁻¹ * g (φ ω) := fun ω ↦ by
    rw [uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [hpt, ← Finset.mul_sum, div_eq_mul_inv, mul_comm]

/-- Unique element in a nonempty finset `A : Finset V` minimizing a bijection `π : V ≃ Fin n`. -/
noncomputable def finArgmin {V : Type*} [Fintype V] (π : V ≃ Fin (Fintype.card V))
    (A : Finset V) (hA : A.Nonempty) : V :=
  π.symm ((A.image π).min' (hA.image π))

lemma finArgmin_def {V : Type*} [Fintype V] (π : V ≃ Fin (Fintype.card V))
    (A : Finset V) (hA : A.Nonempty) :
    finArgmin π A hA = π.symm ((A.image π).min' (hA.image π)) := rfl

lemma finArgmin_mem {V : Type*} [Fintype V] (π : V ≃ Fin (Fintype.card V))
    (A : Finset V) (hA : A.Nonempty) : finArgmin π A hA ∈ A := by
  have hm : (A.image π).min' (hA.image π) ∈ A.image π := Finset.min'_mem _ (hA.image π)
  rcases Finset.mem_image.mp hm with ⟨x, hx, hpx⟩
  rwa [finArgmin_def, ← hpx, π.symm_apply_apply]

lemma apply_finArgmin_le {V : Type*} [Fintype V] (π : V ≃ Fin (Fintype.card V))
    (A : Finset V) (hA : A.Nonempty) {x : V} (hx : x ∈ A) :
    π (finArgmin π A hA) ≤ π x := by
  rw [finArgmin_def, π.apply_symm_apply]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem π hx)

lemma finArgmin_eq_iff {V : Type*} [Fintype V] (π : V ≃ Fin (Fintype.card V))
    (A : Finset V) (hA : A.Nonempty) {x : V} (hx : x ∈ A) :
    finArgmin π A hA = x ↔ ∀ y ∈ A, π x ≤ π y := by
  constructor
  · rintro rfl y hy; exact apply_finArgmin_le π A hA hy
  · intro hmin
    exact π.injective (le_antisymm (apply_finArgmin_le π A hA hx)
      (hmin _ (finArgmin_mem π A hA)))

lemma finArgmin_subset {V : Type*} [Fintype V] (π : V ≃ Fin (Fintype.card V))
    {A B : Finset V} (hA : A.Nonempty) (hB : B.Nonempty) (hAB : A ⊆ B)
    (hm : finArgmin π B hB ∈ A) :
    finArgmin π B hB = finArgmin π A hA :=
  ((finArgmin_eq_iff π A hA hm).mpr fun _ hy ↦ apply_finArgmin_le π B hB (hAB hy)).symm

private lemma card_filter_finArgmin_eq_const {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V) (hA : A.Nonempty) {x₁ x₂ : V} (hx₁ : x₁ ∈ A) (hx₂ : x₂ ∈ A) :
    ((Finset.univ : Finset (V ≃ Fin (Fintype.card V))).filter
      fun π ↦ finArgmin π A hA = x₁).card =
    ((Finset.univ : Finset (V ≃ Fin (Fintype.card V))).filter
      fun π ↦ finArgmin π A hA = x₂).card := by
  classical
  refine Finset.card_bij (fun π _ ↦ (Equiv.swap x₁ x₂).trans π) ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    rw [finArgmin_eq_iff _ A hA hx₂]
    intro y hy
    have hswap : Equiv.swap x₁ x₂ y ∈ A := by
      by_cases h1 : y = x₁
      · subst h1; simpa using hx₂
      · by_cases h2 : y = x₂
        · subst h2; simpa using hx₁
        · rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
    change π (Equiv.swap x₁ x₂ x₂) ≤ π (Equiv.swap x₁ x₂ y)
    rw [Equiv.swap_apply_right]
    conv_lhs => rw [← hπ]
    exact apply_finArgmin_le π A hA hswap
  · intro π₁ _ π₂ _ heq
    apply Equiv.ext
    intro v
    have h := DFunLike.congr_fun heq (Equiv.swap x₁ x₂ v)
    simpa [Equiv.trans_apply] using h
  · intro π hπ
    refine ⟨(Equiv.swap x₁ x₂).trans π, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      rw [finArgmin_eq_iff _ A hA hx₁]
      intro y hy
      have hswap : Equiv.swap x₁ x₂ y ∈ A := by
        by_cases h1 : y = x₁
        · subst h1; simpa using hx₂
        · by_cases h2 : y = x₂
          · subst h2; simpa using hx₁
          · rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
      change π (Equiv.swap x₁ x₂ x₁) ≤ π (Equiv.swap x₁ x₂ y)
      rw [Equiv.swap_apply_left]
      conv_lhs => rw [← hπ]
      exact apply_finArgmin_le π A hA hswap
    · apply Equiv.ext; intro v; simp [Equiv.trans_apply]

/-- For every nonempty `A : Finset V` and `x ∈ A`, `x` is the `π`-minimizer on `A` for
`(V ≃ Fin n).card / A.card` permutations. -/
theorem card_filter_finArgmin_eq_mul {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V) (hA : A.Nonempty) {x : V} (hx : x ∈ A) :
    A.card * ((Finset.univ : Finset (V ≃ Fin (Fintype.card V))).filter
      fun π ↦ finArgmin π A hA = x).card = Fintype.card (V ≃ Fin (Fintype.card V)) := by
  classical
  have huniv : (Finset.univ : Finset (V ≃ Fin (Fintype.card V))) =
      A.biUnion fun y ↦ (Finset.univ : Finset (V ≃ Fin (Fintype.card V))).filter
        fun π ↦ finArgmin π A hA = y := by
    ext π
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
    exact ⟨finArgmin π A hA, finArgmin_mem π A hA, rfl⟩
  have hdisj : (A : Set V).PairwiseDisjoint fun y ↦
      (Finset.univ : Finset (V ≃ Fin (Fintype.card V))).filter
        fun π ↦ finArgmin π A hA = y := by
    intro y₁ _ y₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro π h₁ h₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact hne (h₁.symm.trans h₂)
  calc
    A.card * ((Finset.univ : Finset (V ≃ Fin (Fintype.card V))).filter
        fun π ↦ finArgmin π A hA = x).card
        = ∑ _y ∈ A, ((Finset.univ : Finset (V ≃ Fin (Fintype.card V))).filter
            fun π ↦ finArgmin π A hA = x).card := by rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ y ∈ A, ((Finset.univ : Finset (V ≃ Fin (Fintype.card V))).filter
            fun π ↦ finArgmin π A hA = y).card :=
          Finset.sum_congr rfl fun y hy ↦ card_filter_finArgmin_eq_const A hA hx hy
    _ = (Finset.univ : Finset (V ≃ Fin (Fintype.card V))).card := by
          rw [← Finset.card_biUnion hdisj, ← huniv]
    _ = Fintype.card (V ≃ Fin (Fintype.card V)) := Finset.card_univ

/-- Exact count of permutations `π : V ≃ Fin n` whose `A`-minimizer avoids `B ⊆ A`. -/
theorem card_filter_finArgmin_notMem_mul {V : Type*} [Fintype V] [DecidableEq V]
    {A B : Finset V} (hA : A.Nonempty) (hBA : B ⊆ A) :
    A.card * ((Finset.univ : Finset (V ≃ Fin (Fintype.card V))).filter
      fun π ↦ finArgmin π A hA ∉ B).card =
      (A.card - B.card) * Fintype.card (V ≃ Fin (Fintype.card V)) := by
  classical
  have hfilt : (Finset.univ : Finset (V ≃ Fin (Fintype.card V))).filter
      (fun π ↦ finArgmin π A hA ∉ B) =
      (A \ B).biUnion fun y ↦ (Finset.univ : Finset (V ≃ Fin (Fintype.card V))).filter
        fun π ↦ finArgmin π A hA = y := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_sdiff]
    exact ⟨fun hn ↦ ⟨finArgmin π A hA, ⟨finArgmin_mem π A hA, hn⟩, rfl⟩,
      fun ⟨y, ⟨_, hy⟩, heq⟩ ↦ heq ▸ hy⟩
  have hdisj : ((A \ B : Finset V) : Set V).PairwiseDisjoint fun y ↦
      (Finset.univ : Finset (V ≃ Fin (Fintype.card V))).filter
        fun π ↦ finArgmin π A hA = y := by
    intro y₁ _ y₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro π h₁ h₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact hne (h₁.symm.trans h₂)
  rw [hfilt, Finset.card_biUnion hdisj, Finset.mul_sum]
  calc
    ∑ y ∈ A \ B, A.card * ((Finset.univ : Finset (V ≃ Fin (Fintype.card V))).filter
        fun π ↦ finArgmin π A hA = y).card
        = ∑ _y ∈ A \ B, Fintype.card (V ≃ Fin (Fintype.card V)) :=
          Finset.sum_congr rfl fun y hy ↦
            card_filter_finArgmin_eq_mul A hA (Finset.mem_sdiff.mp hy).1
    _ = (A \ B).card * Fintype.card (V ≃ Fin (Fintype.card V)) := by
          rw [Finset.sum_const, smul_eq_mul]
    _ = (A.card - B.card) * Fintype.card (V ≃ Fin (Fintype.card V)) := by
          rw [Finset.card_sdiff_of_subset hBA]

private lemma sub_div_le_sum_Ioc_inv {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ((b - a : ℕ) : ℝ) / (b : ℝ) ≤ ∑ j ∈ Finset.Ioc a b, (j : ℝ)⁻¹ := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast lt_of_lt_of_le ha hab
  calc
    ((b - a : ℕ) : ℝ) / (b : ℝ)
        = ∑ _j ∈ Finset.Ioc a b, (b : ℝ)⁻¹ := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ ∑ j ∈ Finset.Ioc a b, (j : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_Ioc] at hj
          have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
          exact (inv_le_inv₀ hb0 hj0).mpr (by exact_mod_cast hj.2)

private lemma sum_Ioc_chain_le_harmonic {f : ℕ → ℕ} (hmono : ∀ t, f t ≤ f (t + 1))
    {T n : ℕ} (hf0 : 1 ≤ f 0) (hfT : f T ≤ n) :
    ∑ t : Fin T, ∑ j ∈ Finset.Ioc (f t.val) (f (t.val + 1)), (j : ℝ)⁻¹ ≤ (harmonic n : ℝ) := by
  have hprefix : ∀ k : ℕ, (∀ s, s ≤ k → f 0 ≤ f s) →
      ∑ t ∈ Finset.range k, ∑ j ∈ Finset.Ioc (f t) (f (t + 1)), (j : ℝ)⁻¹ =
        ∑ j ∈ Finset.Ioc (f 0) (f k), (j : ℝ)⁻¹ := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk0 : f 0 ≤ f k := hk k (Nat.le_succ k)
      have hk1 : f k ≤ f (k + 1) := hmono k
      rw [Finset.sum_range_succ, ih (fun s hs ↦ hk s (hs.trans (Nat.le_succ k)))]
      rw [← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le (le_refl _)),
        Finset.Ioc_union_Ioc_eq_Ioc hk0 hk1]
  have hf_ge : ∀ s, f 0 ≤ f s := fun s ↦ by
    induction s with
    | zero => exact le_rfl
    | succ s ih => exact ih.trans (hmono s)
  rw [Fin.sum_univ_eq_sum_range (f := fun t ↦ ∑ j ∈ Finset.Ioc (f t) (f (t + 1)), (j : ℝ)⁻¹),
    hprefix T fun s _ ↦ hf_ge s]
  have hsub : Finset.Ioc (f 0) (f T) ⊆ Finset.Icc 1 n := fun j hj ↦ by
    rw [Finset.mem_Ioc] at hj
    rw [Finset.mem_Icc]
    exact ⟨(lt_of_le_of_lt hf0 hj.1).le, hj.2.trans hfT⟩
  calc
    ∑ j ∈ Finset.Ioc (f 0) (f T), (j : ℝ)⁻¹
        ≤ ∑ j ∈ Finset.Icc 1 n, (j : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = (harmonic n : ℝ) := by
          rw [harmonic_eq_sum_Icc]; push_cast; rfl

/-- Telescoping bound on clamped interval overlaps across any monotone scale sequence `δ`. -/
theorem sum_clamped_sub_le {A B : ℝ} (hAB : A ≤ B) {δ : ℕ → ℝ}
    (hmono : ∀ i, δ i ≤ δ (i + 1)) (L : ℕ) :
    ∑ i ∈ Finset.range L, max 0 (min B (δ (i + 1)) - max A (δ i)) ≤ B - A := by
  let clamp : ℝ → ℝ := fun y ↦ max A (min B y)
  have hterm : ∀ i : ℕ, max 0 (min B (δ (i + 1)) - max A (δ i)) =
      clamp (δ (i + 1)) - clamp (δ i) := fun i ↦ by
    dsimp only [clamp]
    have hle := hmono i
    by_cases h1 : δ i ≤ A <;> by_cases h2 : δ (i + 1) ≤ A <;>
      by_cases h3 : δ i ≤ B <;> by_cases h4 : δ (i + 1) ≤ B <;>
      simp [max_def, min_def] <;> split_ifs <;> linarith
  simp_rw [hterm, Finset.sum_range_sub (fun k ↦ clamp (δ k)) L]
  have hc0 : A ≤ clamp (δ 0) := le_max_left A _
  have hcL : clamp (δ L) ≤ B := max_le hAB (min_le_left B _)
  linarith

/-- Clamped discrete interval-counting bound for shifted scales `(1 + m / M) * δ`. -/
theorem card_filter_scale_interval_mul_le {M : ℕ} (hM : 1 ≤ M) {δ x d : ℝ}
    (hδ : 0 < δ) (hstep : δ / (M : ℝ) ≤ d / 4) :
    (((Finset.univ : Finset (Fin M)).filter fun m ↦
        x ≤ (1 + (m.val : ℝ) / M) * δ ∧ (1 + (m.val : ℝ) / M) * δ < x + d).card : ℝ) *
      (δ / (M : ℝ)) ≤ max 0 (min (x + 5 / 4 * d) (2 * δ) - max x δ) := by
  let S := (Finset.univ : Finset (Fin M)).filter fun m ↦
    x ≤ (1 + (m.val : ℝ) / M) * δ ∧ (1 + (m.val : ℝ) / M) * δ < x + d
  by_cases hS : S.Nonempty
  · let m₁ := S.min' hS
    let m₂ := S.max' hS
    have hm₁_mem : m₁ ∈ S := Finset.min'_mem S hS
    have hm₂_mem : m₂ ∈ S := Finset.max'_mem S hS
    have hm₁_spec := (Finset.mem_filter.mp hm₁_mem).2
    have hm₂_spec := (Finset.mem_filter.mp hm₂_mem).2
    have hm₁₂ : m₁.val ≤ m₂.val := Fin.le_def.mp (Finset.min'_le S m₂ hm₂_mem)
    have hcard_le : S.card ≤ m₂.val + 1 - m₁.val := by
      have hsub : S.image Fin.val ⊆ Finset.Icc m₁.val m₂.val := fun k hk ↦ by
        rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
        exact Finset.mem_Icc.mpr ⟨Fin.le_def.mp (Finset.min'_le S m hm),
          Fin.le_def.mp (Finset.le_max' S m hm)⟩
      calc
        S.card = (S.image Fin.val).card := (Finset.card_image_of_injective S Fin.val_injective).symm
        _ ≤ (Finset.Icc m₁.val m₂.val).card := Finset.card_le_card hsub
        _ = m₂.val + 1 - m₁.val := Nat.card_Icc _ _
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
    have hlow : max x δ ≤ (1 + (m₁.val : ℝ) / M) * δ := by
      refine max_le hm₁_spec.1 ?_
      have hm1_nn : (0 : ℝ) ≤ (m₁.val : ℝ) / M := by positivity
      nlinarith
    have hhigh_x : (1 + ((m₂.val + 1 : ℕ) : ℝ) / M) * δ ≤ x + 5 / 4 * d := by
      have heq : (1 + ((m₂.val + 1 : ℕ) : ℝ) / M) * δ =
          (1 + (m₂.val : ℝ) / M) * δ + δ / (M : ℝ) := by
        push_cast; rw [add_div, add_mul, add_mul]; ring
      rw [heq]; linarith [hm₂_spec.2, hstep]
    have hhigh_δ : (1 + ((m₂.val + 1 : ℕ) : ℝ) / M) * δ ≤ 2 * δ := by
      have hm2_le : ((m₂.val + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast m₂.isLt
      have hdiv : ((m₂.val + 1 : ℕ) : ℝ) / M ≤ 1 := (div_le_one hM_pos).mpr hm2_le
      nlinarith
    have hdiff_eq : ((m₂.val + 1 - m₁.val : ℕ) : ℝ) * (δ / (M : ℝ)) =
        (1 + ((m₂.val + 1 : ℕ) : ℝ) / M) * δ - (1 + (m₁.val : ℝ) / M) * δ := by
      have hle' : m₁.val ≤ m₂.val + 1 := hm₁₂.trans (Nat.le_succ _)
      rw [Nat.cast_sub hle']; push_cast; ring
    have hle_diff : (S.card : ℝ) * (δ / (M : ℝ)) ≤
        min (x + 5 / 4 * d) (2 * δ) - max x δ := by
      calc
        (S.card : ℝ) * (δ / (M : ℝ))
            ≤ ((m₂.val + 1 - m₁.val : ℕ) : ℝ) * (δ / (M : ℝ)) := by
              gcongr
        _ = (1 + ((m₂.val + 1 : ℕ) : ℝ) / M) * δ - (1 + (m₁.val : ℝ) / M) * δ := hdiff_eq
        _ ≤ min (x + 5 / 4 * d) (2 * δ) - max x δ :=
              sub_le_sub (le_min hhigh_x hhigh_δ) hlow
    exact hle_diff.trans (le_max_right _ _)
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    change (S.card : ℝ) * (δ / (M : ℝ)) ≤ _
    rw [hS, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact le_max_left _ _

end UniformAndHarmonic

/-! ### 3. Hop-Shift Padded Clustering and Exclusion Probability -/

section PaddedClustering

/-- Exponent offset `K(n, C)` choosing `2^K > 4 n^C` so scale `0` lies strictly below `n^{-C}` and
scale `2K` lies strictly above `n^C`. -/
noncomputable def scaleExp (n : ℕ) (C : ℝ) : ℕ :=
  Nat.clog 2 (Nat.ceil ((n : ℝ) ^ C) + 1) + 2

/-- Number of geometric distance scales `L = 2K + 1`. -/
noncomputable def numScales (n : ℕ) (C : ℝ) : ℕ :=
  2 * scaleExp n C + 1

/-- Number of discrete radius shifts `M` ensuring step size at most `n^{-C} / 4` at every scale. -/
noncomputable def numScaleShifts (n : ℕ) (C : ℝ) : ℕ :=
  Nat.ceil (2 ^ (scaleExp n C + 2) * (n : ℝ) ^ C) + 1

/-- Number of hop-budget shifts `T` ensuring total exclusion probability at most `ε`. -/
noncomputable def numHopShifts (n : ℕ) (C ε : ℝ) : ℕ :=
  Nat.ceil ((numScales n C : ℝ) * (Real.log n + 1) / ε) + 1

/-- Shifted geometric scale radius `(1 + m / M) * 2^{i - K}`. -/
noncomputable def scaleRadius (K M i : ℕ) (m : Fin M) : ℝ :=
  (1 + (m.val : ℝ) / M) * (2 : ℝ) ^ ((i : ℤ) - K)

/-- Inner hop budget `(t + 1) * h` used for active survival and routing spokes. -/
def smallHops (h t : ℕ) : ℕ :=
  (t + 1) * h

/-- Outer hop budget `(t + 2) * h = smallHops h t + h` used for cluster centers. -/
def largeHops (h t : ℕ) : ℕ :=
  (t + 2) * h

lemma scaleExp_def (n : ℕ) (C : ℝ) :
    scaleExp n C = Nat.clog 2 (Nat.ceil ((n : ℝ) ^ C) + 1) + 2 := rfl

lemma numScales_def (n : ℕ) (C : ℝ) :
    numScales n C = 2 * scaleExp n C + 1 := rfl

lemma numScaleShifts_def (n : ℕ) (C : ℝ) :
    numScaleShifts n C = Nat.ceil (2 ^ (scaleExp n C + 2) * (n : ℝ) ^ C) + 1 := rfl

lemma numHopShifts_def (n : ℕ) (C ε : ℝ) :
    numHopShifts n C ε = Nat.ceil ((numScales n C : ℝ) * (Real.log n + 1) / ε) + 1 := rfl

lemma scaleRadius_def (K M i : ℕ) (m : Fin M) :
    scaleRadius K M i m = (1 + (m.val : ℝ) / M) * (2 : ℝ) ^ ((i : ℤ) - K) := rfl

lemma smallHops_def (h t : ℕ) : smallHops h t = (t + 1) * h := rfl

lemma largeHops_def (h t : ℕ) : largeHops h t = (t + 2) * h := rfl

lemma smallHops_add_eq_largeHops (h t : ℕ) :
    smallHops h t + h = largeHops h t := by
  simp only [smallHops_def, largeHops_def]; ring

lemma one_le_smallHops {h : ℕ} (hh : 1 ≤ h) (t : ℕ) : 1 ≤ smallHops h t := by
  rw [smallHops_def]
  exact Nat.mul_pos (Nat.succ_pos t) hh

lemma one_le_largeHops {h : ℕ} (hh : 1 ≤ h) (t : ℕ) : 1 ≤ largeHops h t := by
  rw [largeHops_def]
  exact Nat.mul_pos (Nat.succ_pos (t + 1)) hh

lemma one_le_numScaleShifts (n : ℕ) (C : ℝ) : 1 ≤ numScaleShifts n C := by
  rw [numScaleShifts_def]; omega

lemma one_le_numHopShifts (n : ℕ) (C ε : ℝ) : 1 ≤ numHopShifts n C ε := by
  rw [numHopShifts_def]; omega

lemma scaleRadius_pos (K : ℕ) {M : ℕ} (hM : 1 ≤ M) (i : ℕ) (m : Fin M) :
    0 < scaleRadius K M i m := by
  rw [scaleRadius_def]
  have h1 : (0 : ℝ) < 1 + (m.val : ℝ) / M := by positivity
  have h2 : (0 : ℝ) < (2 : ℝ) ^ ((i : ℤ) - K) := by positivity
  exact mul_pos h1 h2

lemma scaleRadius_nonneg (K M i : ℕ) (m : Fin M) : 0 ≤ scaleRadius K M i m := by
  rw [scaleRadius_def]
  have h1 : (0 : ℝ) ≤ 1 + (m.val : ℝ) / M := by positivity
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ ((i : ℤ) - K) := by positivity
  exact mul_nonneg h1 h2

lemma three_le_scaleExp {n : ℕ} (hn : 2 ≤ n) {C : ℝ} (hC : 0 ≤ C) :
    3 ≤ scaleExp n C := by
  rw [scaleExp_def]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hrp : (1 : ℝ) ≤ (n : ℝ) ^ C := Real.one_le_rpow hn1 hC
  have hceil : 1 ≤ Nat.ceil ((n : ℝ) ^ C) := Nat.one_le_ceil_iff.mpr (by linarith)
  have hclog : 1 ≤ Nat.clog 2 (Nat.ceil ((n : ℝ) ^ C) + 1) :=
    Nat.clog_pos (by norm_num) (by omega)
  omega

lemma rpow_lt_two_pow_scaleExp_sub_two {n : ℕ} (hn : 2 ≤ n) {C : ℝ} (hC : 0 ≤ C) :
    (n : ℝ) ^ C < (2 : ℝ) ^ (scaleExp n C - 2) := by
  have hk3 := three_le_scaleExp hn hC
  have hle : Nat.ceil ((n : ℝ) ^ C) + 1 ≤ 2 ^ (scaleExp n C - 2) := by
    rw [scaleExp_def, Nat.add_sub_cancel]
    exact Nat.le_pow_clog (by norm_num) _
  have hle_r : (Nat.ceil ((n : ℝ) ^ C) : ℝ) + 1 ≤ (2 : ℝ) ^ (scaleExp n C - 2) := by
    exact_mod_cast hle
  have hceil : (n : ℝ) ^ C ≤ Nat.ceil ((n : ℝ) ^ C) := Nat.le_ceil _
  linarith

lemma scaleRadius_zero_lt_rpow_neg {n : ℕ} (hn : 2 ≤ n) {C : ℝ} (hC : 0 ≤ C)
    {M : ℕ} (hM : 1 ≤ M) (m : Fin M) :
    scaleRadius (scaleExp n C) M 0 m < (n : ℝ) ^ (-C) := by
  set K := scaleExp n C
  have hK3 := three_le_scaleExp hn hC
  have hrp := rpow_lt_two_pow_scaleExp_sub_two hn hC
  have hrp_pos : (0 : ℝ) < (n : ℝ) ^ C := by positivity
  have hpow_eq : (2 : ℝ) ^ (scaleExp n C) = 4 * (2 : ℝ) ^ (K - 2) := by
    have hk2 : K = (K - 2) + 2 := by omega
    conv_lhs => rw [show scaleExp n C = K from rfl, hk2, pow_add]
    ring
  have h4 : 4 * (n : ℝ) ^ C < (2 : ℝ) ^ K := by linarith
  have hinv : ((2 : ℝ) ^ K)⁻¹ < (4 * (n : ℝ) ^ C)⁻¹ := inv_strictAnti₀ (by positivity) h4
  have h2z : (2 : ℝ) ^ (((0 : ℕ) : ℤ) - K) = ((2 : ℝ) ^ K)⁻¹ := by
    simp [zpow_neg]
  have hm_lt : 1 + (m.val : ℝ) / M < 2 := by
    have hmM : (m.val : ℝ) / M < 1 :=
      (div_lt_one (by exact_mod_cast hM)).mpr (by exact_mod_cast m.isLt)
    linarith
  have hneg : (n : ℝ) ^ (-C) = ((n : ℝ) ^ C)⁻¹ := Real.rpow_neg (Nat.cast_nonneg n) C
  rw [scaleRadius_def, h2z, hneg]
  calc
    (1 + (m.val : ℝ) / M) * ((2 : ℝ) ^ K)⁻¹
        < 2 * ((2 : ℝ) ^ K)⁻¹ := mul_lt_mul_of_pos_right hm_lt (by positivity)
    _ < 2 * (4 * (n : ℝ) ^ C)⁻¹ := mul_lt_mul_of_pos_left hinv (by norm_num)
    _ = 1 / 2 * ((n : ℝ) ^ C)⁻¹ := by ring
    _ < ((n : ℝ) ^ C)⁻¹ := by linarith [inv_pos.mpr hrp_pos]

lemma rpow_lt_scaleRadius_top {n : ℕ} (hn : 2 ≤ n) {C : ℝ} (hC : 0 ≤ C)
    (M : ℕ) (m : Fin M) :
    (n : ℝ) ^ C < scaleRadius (scaleExp n C) M (2 * scaleExp n C) m := by
  set K := scaleExp n C
  have hK3 := three_le_scaleExp hn hC
  have hrp := rpow_lt_two_pow_scaleExp_sub_two hn hC
  have hpow_le : (2 : ℝ) ^ (K - 2) ≤ (2 : ℝ) ^ K := by
    gcongr
    · norm_num
    · omega
  have h2z : (2 : ℝ) ^ (((2 * K : ℕ) : ℤ) - K) = (2 : ℝ) ^ K := by
    have hsub : ((2 * K : ℕ) : ℤ) - K = K := by omega
    rw [hsub, zpow_natCast]
  have hm_ge : (1 : ℝ) ≤ 1 + (m.val : ℝ) / M := by
    have : (0 : ℝ) ≤ (m.val : ℝ) / M := by positivity
    linarith
  rw [scaleRadius_def, h2z]
  calc
    (n : ℝ) ^ C < (2 : ℝ) ^ (K - 2) := hrp
    _ ≤ (2 : ℝ) ^ K := hpow_le
    _ ≤ (1 + (m.val : ℝ) / M) * (2 : ℝ) ^ K := le_mul_of_one_le_left (by positivity) hm_ge

lemma scaleExp_le {n : ℕ} (hn : 2 ≤ n) {C : ℝ} (hC : 0 ≤ C) :
    (scaleExp n C : ℝ) ≤ (2 * C + 4) * Real.log ((n : ℝ) + 2) := by
  rw [scaleExp_def]
  set k := Nat.clog 2 (Nat.ceil ((n : ℝ) ^ C) + 1)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrp : (1 : ℝ) ≤ (n : ℝ) ^ C := Real.one_le_rpow hn1 hC
  have hceil_gt : 1 < Nat.ceil ((n : ℝ) ^ C) + 1 := by
    have : 1 ≤ Nat.ceil ((n : ℝ) ^ C) := Nat.one_le_ceil_iff.mpr (by linarith)
    omega
  have hk_pos : 1 ≤ k := Nat.clog_pos (by norm_num) hceil_gt
  have hpred_lt : 2 ^ (k - 1) < Nat.ceil ((n : ℝ) ^ C) + 1 :=
    Nat.pow_pred_clog_lt_self 2 hceil_gt
  have hpred_le : 2 ^ (k - 1) ≤ Nat.ceil ((n : ℝ) ^ C) := Nat.lt_succ_iff.mp hpred_lt
  have hpred_r : (2 : ℝ) ^ (k - 1) ≤ (Nat.ceil ((n : ℝ) ^ C) : ℝ) := by exact_mod_cast hpred_le
  have hceil_lt : (Nat.ceil ((n : ℝ) ^ C) : ℝ) < (n : ℝ) ^ C + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hpow_lt : (2 : ℝ) ^ k < 4 * (n : ℝ) ^ C := by
    have hk_eq : k = (k - 1) + 1 := by omega
    calc
      (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
            nth_rw 1 [hk_eq]
            rw [pow_succ']
      _ < 2 * ((n : ℝ) ^ C + 1) := by linarith
      _ ≤ 4 * (n : ℝ) ^ C := by linarith
  have hlog_lt : (k : ℝ) * Real.log 2 < Real.log (4 * (n : ℝ) ^ C) := by
    have h1 := Real.log_lt_log (by positivity) hpow_lt
    rwa [Real.log_pow] at h1
  have h4n : Real.log (4 * (n : ℝ) ^ C) = 2 * Real.log 2 + C * Real.log n := by
    rw [Real.log_mul (by norm_num) (by positivity),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Real.log_rpow (by positivity)]
    push_cast; ring
  have hk_bound : (k : ℝ) < 2 + 2 * C * Real.log n := by
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn1
    have hmul : (k : ℝ) * Real.log 2 < 2 * Real.log 2 + C * Real.log n := h4n ▸ hlog_lt
    have hdiv : (k : ℝ) < 2 + C * Real.log n / Real.log 2 := by
      have hsub : ((k : ℝ) - 2) * Real.log 2 < C * Real.log n := by linarith
      have := (lt_div_iff₀ (by linarith : (0 : ℝ) < Real.log 2)).mpr hsub
      linarith
    have hquot : C * Real.log n / Real.log 2 ≤ 2 * C * Real.log n := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < Real.log 2)]
      nlinarith [mul_nonneg hC hlogn]
    linarith
  have hlog_add : 1 < Real.log ((n : ℝ) + 2) := by
    have hexp : Real.exp 1 < (n : ℝ) + 2 := by linarith [Real.exp_one_lt_d9]
    simpa using Real.log_lt_log (Real.exp_pos 1) hexp
  have hlogn_le : Real.log n ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log (by positivity) (by linarith)
  push_cast
  nlinarith

lemma numScales_le {n : ℕ} (hn : 2 ≤ n) {C : ℝ} (hC : 0 ≤ C) :
    (numScales n C : ℝ) ≤ (4 * C + 9) * Real.log ((n : ℝ) + 2) := by
  have hK := scaleExp_le hn hC
  have hlog : 1 < Real.log ((n : ℝ) + 2) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hexp : Real.exp 1 < (n : ℝ) + 2 := by linarith [Real.exp_one_lt_d9]
    simpa using Real.log_lt_log (Real.exp_pos 1) hexp
  rw [numScales_def]
  push_cast
  linarith

lemma numHopShifts_le {n : ℕ} (hn : 2 ≤ n) {C ε : ℝ} (hC : 0 ≤ C) (hε0 : 0 < ε)
    (hε1 : ε < 1 / 3) :
    (numHopShifts n C ε : ℝ) ≤ (8 * C + 19) * (Real.log ((n : ℝ) + 2)) ^ 2 / ε := by
  have hL := numScales_le hn hC
  have hlog : 1 < Real.log ((n : ℝ) + 2) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hexp : Real.exp 1 < (n : ℝ) + 2 := by linarith [Real.exp_one_lt_d9]
    simpa using Real.log_lt_log (Real.exp_pos 1) hexp
  have hlogn_le : Real.log n ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by linarith)
  have hln1 : Real.log n + 1 ≤ 2 * Real.log ((n : ℝ) + 2) := by linarith
  have hceil : (Nat.ceil ((numScales n C : ℝ) * (Real.log n + 1) / ε) : ℝ) <
      (numScales n C : ℝ) * (Real.log n + 1) / ε + 1 := by
    refine Nat.ceil_lt_add_one ?_
    have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    positivity
  have h2_le : (2 : ℝ) ≤ (Real.log ((n : ℝ) + 2)) ^ 2 / ε := by
    have h1 : 1 ≤ (Real.log ((n : ℝ) + 2)) ^ 2 := one_le_pow₀ hlog.le
    rw [le_div_iff₀ hε0]
    nlinarith
  have hprod : (numScales n C : ℝ) * (Real.log n + 1) ≤
      (8 * C + 18) * (Real.log ((n : ℝ) + 2)) ^ 2 := by
    have hln_nn : 0 ≤ Real.log n + 1 := by
      have : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      linarith
    calc
      (numScales n C : ℝ) * (Real.log n + 1)
          ≤ ((4 * C + 9) * Real.log ((n : ℝ) + 2)) * (2 * Real.log ((n : ℝ) + 2)) :=
            mul_le_mul hL hln1 hln_nn (by positivity)
      _ = (8 * C + 18) * (Real.log ((n : ℝ) + 2)) ^ 2 := by ring
  rw [numHopShifts_def]
  push_cast
  have hdiv : (numScales n C : ℝ) * (Real.log n + 1) / ε ≤
      (8 * C + 18) * (Real.log ((n : ℝ) + 2)) ^ 2 / ε :=
    div_le_div_of_nonneg_right hprod hε0.le
  linarith [show ((8 * C + 18) * (Real.log ((n : ℝ) + 2)) ^ 2 / ε +
      (Real.log ((n : ℝ) + 2)) ^ 2 / ε) = (8 * C + 19) * (Real.log ((n : ℝ) + 2)) ^ 2 / ε by ring]

lemma numScaleShifts_step_le {n : ℕ} {C : ℝ} (hn : 2 ≤ n)
    {i : ℕ} (hi : i < numScales n C) :
    (2 : ℝ) ^ ((i : ℤ) - scaleExp n C) / (numScaleShifts n C : ℝ) ≤ (n : ℝ) ^ (-C) / 4 := by
  set K := scaleExp n C
  set M := numScaleShifts n C
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hM_ge : 2 ^ (K + 2) * (n : ℝ) ^ C ≤ M := by
    have h1 : 2 ^ (K + 2) * (n : ℝ) ^ C ≤ Nat.ceil (2 ^ (K + 2) * (n : ℝ) ^ C) := Nat.le_ceil _
    rw [show M = Nat.ceil (2 ^ (K + 2) * (n : ℝ) ^ C) + 1 from rfl]
    push_cast; linarith
  have hi_le : i ≤ 2 * K := by
    rw [numScales_def] at hi; omega
  have h2_le : (2 : ℝ) ^ ((i : ℤ) - K) ≤ (2 : ℝ) ^ (K : ℤ) := by
    gcongr
    · norm_num
    · omega
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast one_le_numScaleShifts n C
  have hneg : (n : ℝ) ^ (-C) = ((n : ℝ) ^ C)⁻¹ := Real.rpow_neg hn_pos.le C
  rw [hneg]
  calc
    (2 : ℝ) ^ ((i : ℤ) - K) / M
        ≤ (2 : ℝ) ^ (K : ℤ) / M := div_le_div_of_nonneg_right h2_le hM_pos.le
    _ ≤ (2 : ℝ) ^ K / (2 ^ (K + 2) * (n : ℝ) ^ C) := by
          rw [zpow_natCast]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hM_ge
    _ = ((n : ℝ) ^ C)⁻¹ / 4 := by
          rw [pow_add]
          field_simp
          norm_num

section ClusteringDefs

variable {V : Type*} [Fintype V]

/-- Closed `s`-hop ball of radius `R` around `u` in `(completeGraph V, completeHopDist w s)`. -/
noncomputable def hopBall (w : Sym2 V → ℝ) (s : ℕ) (R : ℝ) (u : V) : Finset V := by
  classical exact Finset.univ.filter fun x ↦ completeHopDist w s x u ≤ R

lemma hopBall_def (w : Sym2 V → ℝ) (s : ℕ) (R : ℝ) (u : V) :
    hopBall w s R u = by classical exact Finset.univ.filter fun x ↦ completeHopDist w s x u ≤ R :=
  rfl

@[simp, grind =]
lemma mem_hopBall_iff (w : Sym2 V → ℝ) (s : ℕ) (R : ℝ) (u x : V) :
    x ∈ hopBall w s R u ↔ completeHopDist w s x u ≤ R := by
  classical simp [hopBall_def]

lemma self_mem_hopBall {w : Sym2 V → ℝ}
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (s : ℕ) {R : ℝ} (hR : 0 ≤ R) (u : V) :
    u ∈ hopBall w s R u := by
  rw [mem_hopBall_iff, completeHopDist_self hw]
  exact hR

lemma hopBall_nonempty {w : Sym2 V → ℝ}
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (s : ℕ) {R : ℝ} (hR : 0 ≤ R) (u : V) :
    (hopBall w s R u).Nonempty :=
  ⟨u, self_mem_hopBall hw s hR u⟩

lemma hopBall_mono_hop {w : Sym2 V → ℝ}
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    {s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hle : s₁ ≤ s₂) (R : ℝ) (u : V) :
    hopBall w s₁ R u ⊆ hopBall w s₂ R u := fun x hx ↦ by
  rw [mem_hopBall_iff] at hx ⊢
  exact (completeHopDist_anti hw hs₁ hle x u).trans hx

/-- Canonical `π`-minimal cluster center for `u` at scale `i`, radius shift `m`, and hop shift
`t`. -/
noncomputable def clusterCenter (w : Sym2 V → ℝ)
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (K M h : ℕ) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t i : ℕ) (u : V) : V :=
  finArgmin π (hopBall w (largeHops h t) (scaleRadius K M i m) u)
    (hopBall_nonempty hw _ (scaleRadius_nonneg K M i m) u)

lemma clusterCenter_def (w : Sym2 V → ℝ)
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (K M h : ℕ) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t i : ℕ) (u : V) :
    clusterCenter w hw K M h π m t i u =
      finArgmin π (hopBall w (largeHops h t) (scaleRadius K M i m) u)
        (hopBall_nonempty hw _ (scaleRadius_nonneg K M i m) u) := rfl

lemma clusterCenter_mem_hopBall (w : Sym2 V → ℝ)
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (K M h : ℕ) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t i : ℕ) (u : V) :
    clusterCenter w hw K M h π m t i u ∈
      hopBall w (largeHops h t) (scaleRadius K M i m) u :=
  finArgmin_mem _ _ _

lemma apply_clusterCenter_le (w : Sym2 V → ℝ)
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (K M h : ℕ) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t i : ℕ) {u x : V}
    (hx : x ∈ hopBall w (largeHops h t) (scaleRadius K M i m) u) :
    π (clusterCenter w hw K M h π m t i u) ≤ π x :=
  apply_finArgmin_le _ _ _ hx

/-- Vertex `u` is active at level `i` if its `largeHops` cluster center already lies in the
`smallHops` ball of the same radius. -/
def isClusterActive (w : Sym2 V → ℝ)
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (K M h : ℕ) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t i : ℕ) (u : V) : Prop :=
  completeHopDist w (smallHops h t) (clusterCenter w hw K M h π m t i u) u ≤
    scaleRadius K M i m

lemma isClusterActive_def (w : Sym2 V → ℝ)
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (K M h : ℕ) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t i : ℕ) (u : V) :
    isClusterActive w hw K M h π m t i u =
      (completeHopDist w (smallHops h t) (clusterCenter w hw K M h π m t i u) u ≤
        scaleRadius K M i m) := rfl

@[simp, grind =]
lemma isClusterActive_iff (w : Sym2 V → ℝ)
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (K M h : ℕ) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t i : ℕ) (u : V) :
    isClusterActive w hw K M h π m t i u ↔
      completeHopDist w (smallHops h t) (clusterCenter w hw K M h π m t i u) u ≤
        scaleRadius K M i m := Iff.rfl

/-- Subset of vertices active across all scales `i : Fin L`. -/
def survivingSet (w : Sym2 V → ℝ)
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (K M L h : ℕ) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ) : Set V :=
  {u : V | ∀ i : Fin L, isClusterActive w hw K M h π m t i.val u}

lemma survivingSet_def (w : Sym2 V → ℝ)
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (K M L h : ℕ) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ) :
    survivingSet w hw K M L h π m t =
      {u : V | ∀ i : Fin L, isClusterActive w hw K M h π m t i.val u} := rfl

@[simp, grind =]
lemma mem_survivingSet_iff (w : Sym2 V → ℝ)
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (K M L h : ℕ) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ) (u : V) :
    u ∈ survivingSet w hw K M L h π m t ↔
      ∀ i : Fin L, isClusterActive w hw K M h π m t i.val u := Iff.rfl

lemma clusterCenter_root [Nonempty V] (w : Sym2 V → ℝ)
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (K M h : ℕ) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t i : ℕ) :
    clusterCenter w hw K M h π m t i (π.symm 0) =
      π.symm 0 := by
  let r₀ := π.symm 0
  have hr₀ : r₀ ∈ hopBall w (largeHops h t) (scaleRadius K M i m) r₀ :=
    self_mem_hopBall hw _ (scaleRadius_nonneg K M i m) r₀
  rw [clusterCenter_def, finArgmin_eq_iff _ _ _ hr₀]
  intro y _
  rw [π.apply_symm_apply]
  exact Fin.zero_le _

lemma root_mem_survivingSet [Nonempty V] (w : Sym2 V → ℝ)
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (K M L h : ℕ) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ) :
    π.symm 0 ∈ survivingSet w hw K M L h π m t := by
  intro i
  rw [isClusterActive_iff, clusterCenter_root, completeHopDist_self hw]
  exact scaleRadius_nonneg K M i.val m

lemma clusterCenter_zero [Nonempty V] {C : ℝ} {w : Sym2 V → ℝ}
    (hw_poly : (completeGraph V).HasPolyBoundedWeights C w)
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (hC : 0 ≤ C) (hn : 2 ≤ Fintype.card V) {h : ℕ} (hh : 1 ≤ h)
    {M : ℕ} (hM : 1 ≤ M) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ) (u : V) :
    clusterCenter w hw (scaleExp (Fintype.card V) C) M h π m t 0 u = u := by
  have hmem := clusterCenter_mem_hopBall w hw (scaleExp (Fintype.card V) C) M h π m t 0 u
  rw [mem_hopBall_iff] at hmem
  by_contra hne
  have hlb := rpow_neg_le_completeHopDist hw_poly (one_le_largeHops hh t) hne
  have hub := scaleRadius_zero_lt_rpow_neg hn hC hM m
  linarith

lemma clusterCenter_top [Nonempty V] {C : ℝ} {w : Sym2 V → ℝ}
    (hw_poly : (completeGraph V).HasPolyBoundedWeights C w)
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (hC : 0 ≤ C) (hn : 2 ≤ Fintype.card V) {h : ℕ} (hh : 1 ≤ h)
    (M : ℕ) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ) (u : V) :
    clusterCenter w hw (scaleExp (Fintype.card V) C) M h π m t (2 * scaleExp (Fintype.card V) C) u =
      π.symm 0 := by
  let r₀ := π.symm 0
  have hr₀ : r₀ ∈ hopBall w (largeHops h t)
      (scaleRadius (scaleExp (Fintype.card V) C) M (2 * scaleExp (Fintype.card V) C) m) u := by
    rw [mem_hopBall_iff]
    exact (completeHopDist_le_of_poly hw_poly (one_le_largeHops hh t) r₀ u).trans
      (rpow_lt_scaleRadius_top hn hC M m).le
  rw [clusterCenter_def, finArgmin_eq_iff _ _ _ hr₀]
  intro y _
  rw [π.apply_symm_apply]
  exact Fin.zero_le _

/-- Per-scale/per-shift exclusion count over `(π, t)` is at most `(harmonic n) * |(V ≃ Fin n)|`. -/
theorem card_filter_not_isClusterActive_le [DecidableEq V]
    {w : Sym2 V → ℝ} (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (K M T h : ℕ) {hh : 1 ≤ h} (m : Fin M) (i : ℕ) (u : V) :
    (Nat.card {p : (V ≃ Fin (Fintype.card V)) × Fin T //
      ¬ isClusterActive w hw K M h p.1 m p.2.val i u} : ℝ) ≤
      (harmonic (Fintype.card V) : ℝ) * Fintype.card (V ≃ Fin (Fintype.card V)) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let A : ℕ → Finset V := fun s ↦ hopBall w ((s + 1) * h) (scaleRadius K M i m) u
  have hA_ne : ∀ s, (A s).Nonempty := fun s ↦
    hopBall_nonempty hw _ (scaleRadius_nonneg K M i m) u
  have hA_mono : ∀ s, A s ⊆ A (s + 1) := fun s ↦
    hopBall_mono_hop hw (Nat.mul_pos (Nat.succ_pos s) hh)
      (Nat.mul_le_mul_right h (Nat.le_succ (s + 1))) (scaleRadius K M i m) u
  let emb : Fin T → (V ≃ Fin (Fintype.card V)) ↪ (V ≃ Fin (Fintype.card V)) × Fin T :=
    fun t ↦ ⟨fun π ↦ (π, t), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩
  have hemb : ∀ t π, emb t π = (π, t) := fun _ _ ↦ rfl
  have hf_sum : ((Finset.univ : Finset ((V ≃ Fin (Fintype.card V)) × Fin T)).filter
        fun p : (V ≃ Fin (Fintype.card V)) × Fin T ↦
          ¬ isClusterActive w hw K M h p.1 m p.2.val i u).card =
      ∑ t : Fin T, ((Finset.univ : Finset (V ≃ Fin (Fintype.card V))).filter
        fun π ↦ finArgmin π (A (t.val + 1)) (hA_ne (t.val + 1)) ∉ A t.val).card := by
    have heq_set : (Finset.univ : Finset ((V ≃ Fin (Fintype.card V)) × Fin T)).filter
          (fun p : (V ≃ Fin (Fintype.card V)) × Fin T ↦
            ¬ isClusterActive w hw K M h p.1 m p.2.val i u) =
        (Finset.univ : Finset (Fin T)).biUnion fun t ↦
          ((Finset.univ : Finset (V ≃ Fin (Fintype.card V))).filter
            fun π ↦ finArgmin π (A (t.val + 1)) (hA_ne (t.val + 1)) ∉ A t.val).map (emb t) := by
      ext ⟨π, t⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map, hemb, Prod.ext_iff]
      constructor
      · intro hnot
        refine ⟨t, π, ?_, rfl, rfl⟩
        simpa [A, isClusterActive_iff, clusterCenter_def, smallHops_def, largeHops_def,
          mem_hopBall_iff] using hnot
      · rintro ⟨t', π', hnot, rfl, rfl⟩
        simpa [A, isClusterActive_iff, clusterCenter_def, smallHops_def, largeHops_def,
          mem_hopBall_iff] using hnot
    have hdisj : (Set.univ : Set (Fin T)).PairwiseDisjoint fun t ↦
        ((Finset.univ : Finset (V ≃ Fin (Fintype.card V))).filter
          fun π ↦ finArgmin π (A (t.val + 1)) (hA_ne (t.val + 1)) ∉ A t.val).map (emb t) := by
      intro t₁ _ t₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨π, t⟩ h₁ h₂
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, hemb,
        Prod.ext_iff] at h₁ h₂
      rcases h₁ with ⟨_, _, _, ht₁⟩
      rcases h₂ with ⟨_, _, _, ht₂⟩
      exact hne (ht₁.trans ht₂.symm)
    rw [heq_set, Finset.card_biUnion (fun t₁ _ t₂ _ hne ↦ hdisj trivial trivial hne)]
    exact Finset.sum_congr rfl fun t _ ↦ Finset.card_map _
  have hterm : ∀ t : Fin T,
      (((Finset.univ : Finset (V ≃ Fin (Fintype.card V))).filter
        fun π ↦ finArgmin π (A (t.val + 1)) (hA_ne (t.val + 1)) ∉ A t.val).card : ℝ) ≤
      (∑ j ∈ Finset.Ioc (A t.val).card (A (t.val + 1)).card, (j : ℝ)⁻¹) *
        Fintype.card (V ≃ Fin (Fintype.card V)) := fun t ↦ by
    have hmul := card_filter_finArgmin_notMem_mul (hA_ne (t.val + 1)) (hA_mono t.val)
    have hmul_r : ((A (t.val + 1)).card : ℝ) *
        (((Finset.univ : Finset (V ≃ Fin (Fintype.card V))).filter
          fun π ↦ finArgmin π (A (t.val + 1)) (hA_ne (t.val + 1)) ∉ A t.val).card : ℝ) =
        (((A (t.val + 1)).card - (A t.val).card : ℕ) : ℝ) *
          Fintype.card (V ≃ Fin (Fintype.card V)) := by exact_mod_cast hmul
    have hpos_b : (0 : ℝ) < (A (t.val + 1)).card := by exact_mod_cast (hA_ne (t.val + 1)).card_pos
    have hdiv : (((Finset.univ : Finset (V ≃ Fin (Fintype.card V))).filter
          fun π ↦ finArgmin π (A (t.val + 1)) (hA_ne (t.val + 1)) ∉ A t.val).card : ℝ) =
        ((((A (t.val + 1)).card - (A t.val).card : ℕ) : ℝ) / (A (t.val + 1)).card) *
          Fintype.card (V ≃ Fin (Fintype.card V)) := by
      rw [← mul_div_right_comm, eq_div_iff hpos_b.ne', mul_comm _ ((A (t.val + 1)).card : ℝ)]
      exact hmul_r
    rw [hdiv]
    refine mul_le_mul_of_nonneg_right
      (sub_div_le_sum_Ioc_inv (hA_ne t.val).card_pos (Finset.card_le_card (hA_mono t.val)))
      (Nat.cast_nonneg _)
  rw [hf_sum, Nat.cast_sum]
  calc
    ∑ t : Fin T, (((Finset.univ : Finset (V ≃ Fin (Fintype.card V))).filter
          fun π ↦ finArgmin π (A (t.val + 1)) (hA_ne (t.val + 1)) ∉ A t.val).card : ℝ)
        ≤ ∑ t : Fin T, (∑ j ∈ Finset.Ioc (A t.val).card (A (t.val + 1)).card, (j : ℝ)⁻¹) *
            Fintype.card (V ≃ Fin (Fintype.card V)) :=
          Finset.sum_le_sum fun t _ ↦ hterm t
    _ = (∑ t : Fin T, ∑ j ∈ Finset.Ioc (A t.val).card (A (t.val + 1)).card, (j : ℝ)⁻¹) *
          Fintype.card (V ≃ Fin (Fintype.card V)) := by rw [Finset.sum_mul]
    _ ≤ (harmonic (Fintype.card V) : ℝ) * Fintype.card (V ≃ Fin (Fintype.card V)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          exact sum_Ioc_chain_le_harmonic (fun s ↦ Finset.card_le_card (hA_mono s))
            (hA_ne 0).card_pos (Finset.card_le_univ _)

/-- Total union bound over `Ω = (V ≃ Fin n) × Fin M × Fin T`: each vertex `u` is excluded from
`survivingSet` on at most an `ε` fraction of samples. -/
theorem card_filter_not_mem_survivingSet_le [Nonempty V] [DecidableEq V]
    {C : ℝ} {w : Sym2 V → ℝ} (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    {h : ℕ} (hh : 1 ≤ h) {ε : ℝ} (hε0 : 0 < ε) (u : V) :
    let n := Fintype.card V
    let K := scaleExp n C
    let M := numScaleShifts n C
    let L := numScales n C
    let T := numHopShifts n C ε
    (Nat.card {ω : (V ≃ Fin n) × Fin M × Fin T //
        u ∉ survivingSet w hw K M L h ω.1 ω.2.1 ω.2.2.val} : ℝ) ≤
      ε * Fintype.card ((V ≃ Fin n) × Fin M × Fin T) := by
  classical
  intro n K M L T
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let emb : Fin M → ((V ≃ Fin n) × Fin T) ↪ (V ≃ Fin n) × Fin M × Fin T :=
    fun m ↦ ⟨fun p ↦ (p.1, m, p.2), fun a b hab ↦ by
      rcases Prod.ext_iff.mp hab with ⟨h1, h2⟩
      exact Prod.ext h1 (Prod.ext_iff.mp h2).2⟩
  have hsub : (Finset.univ : Finset ((V ≃ Fin n) × Fin M × Fin T)).filter
      (fun ω : (V ≃ Fin n) × Fin M × Fin T ↦
        u ∉ survivingSet w hw K M L h ω.1 ω.2.1 ω.2.2.val) ⊆
      (Finset.univ : Finset (Fin L)).biUnion fun i ↦
        (Finset.univ : Finset (Fin M)).biUnion fun m ↦
          ((Finset.univ : Finset ((V ≃ Fin n) × Fin T)).filter
            fun p : (V ≃ Fin n) × Fin T ↦
              ¬ isClusterActive w hw K M h p.1 m p.2.val i.val u).map (emb m) := by
    intro ⟨π, m, t⟩ hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_survivingSet_iff, not_forall]
      at hω
    rcases hω with ⟨i, hi⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_filter,
      emb]
    exact ⟨i, m, ⟨(π, t), hi, rfl⟩⟩
  have hcard_le :
      (((Finset.univ : Finset ((V ≃ Fin n) × Fin M × Fin T)).filter
          fun ω : (V ≃ Fin n) × Fin M × Fin T ↦
            u ∉ survivingSet w hw K M L h ω.1 ω.2.1 ω.2.2.val).card : ℝ) ≤
        ∑ _i : Fin L, ∑ _m : Fin M,
          (harmonic n : ℝ) * Fintype.card (V ≃ Fin n) := by
    calc
      (((Finset.univ : Finset ((V ≃ Fin n) × Fin M × Fin T)).filter
            fun ω : (V ≃ Fin n) × Fin M × Fin T ↦
              u ∉ survivingSet w hw K M L h ω.1 ω.2.1 ω.2.2.val).card : ℝ)
          ≤ (((Finset.univ : Finset (Fin L)).biUnion fun i ↦
              (Finset.univ : Finset (Fin M)).biUnion fun m ↦
                ((Finset.univ : Finset ((V ≃ Fin n) × Fin T)).filter
                  fun p : (V ≃ Fin n) × Fin T ↦
                    ¬ isClusterActive w hw K M h p.1 m p.2.val i.val u).map (emb m)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ i : Fin L, (((Finset.univ : Finset (Fin M)).biUnion fun m ↦
              ((Finset.univ : Finset ((V ≃ Fin n) × Fin T)).filter
                fun p : (V ≃ Fin n) × Fin T ↦
                  ¬ isClusterActive w hw K M h p.1 m p.2.val i.val u).map (emb m)).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ i : Fin L, ∑ m : Fin M,
            (((Finset.univ : Finset ((V ≃ Fin n) × Fin T)).filter
              fun p : (V ≃ Fin n) × Fin T ↦
                ¬ isClusterActive w hw K M h p.1 m p.2.val i.val u).card : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hbi := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin M)))
              (t := fun m : Fin M ↦ ((Finset.univ : Finset ((V ≃ Fin n) × Fin T)).filter
                fun p : (V ≃ Fin n) × Fin T ↦
                  ¬ isClusterActive w hw K M h p.1 m p.2.val i.val u).map (emb m))
            have hbi_r : (((Finset.univ : Finset (Fin M)).biUnion fun m : Fin M ↦
                ((Finset.univ : Finset ((V ≃ Fin n) × Fin T)).filter
                  fun p : (V ≃ Fin n) × Fin T ↦
                    ¬ isClusterActive w hw K M h p.1 m p.2.val i.val u).map (emb m)).card : ℝ) ≤
                ∑ m : Fin M,
                  ((((Finset.univ : Finset ((V ≃ Fin n) × Fin T)).filter
                    fun p : (V ≃ Fin n) × Fin T ↦
                      ¬ isClusterActive w hw K M h p.1 m p.2.val i.val u).map
                          (emb m)).card : ℝ) := by
              exact_mod_cast hbi
            refine hbi_r.trans_eq (Finset.sum_congr rfl fun m _ ↦ ?_)
            rw [Finset.card_map]
      _ ≤ ∑ _i : Fin L, ∑ _m : Fin M, (harmonic n : ℝ) * Fintype.card (V ≃ Fin n) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun m _ ↦ by
              simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using
                card_filter_not_isClusterActive_le hw K M T h (hh := hh) m i.val u
  have hharm : (harmonic n : ℝ) ≤ Real.log n + 1 := by
    linarith [harmonic_le_one_add_log n]
  have hT_ge : (L : ℝ) * (Real.log n + 1) / ε ≤ T := by
    have h1 : (L : ℝ) * (Real.log n + 1) / ε ≤
        Nat.ceil ((L : ℝ) * (Real.log n + 1) / ε) := Nat.le_ceil _
    rw [show T = Nat.ceil ((L : ℝ) * (Real.log n + 1) / ε) + 1 from rfl]
    push_cast; linarith
  have hLεT : (L : ℝ) * (Real.log n + 1) ≤ ε * T := by
    have := (div_le_iff₀ hε0).mp hT_ge
    linarith
  have hharm_nn : (0 : ℝ) ≤ Real.log n + 1 := by
    have : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (Fintype.card_pos (α := V)))
    linarith
  calc
    (((Finset.univ : Finset ((V ≃ Fin n) × Fin M × Fin T)).filter
          fun ω : (V ≃ Fin n) × Fin M × Fin T ↦
            u ∉ survivingSet w hw K M L h ω.1 ω.2.1 ω.2.2.val).card : ℝ)
        ≤ ∑ _i : Fin L, ∑ _m : Fin M, (harmonic n : ℝ) * Fintype.card (V ≃ Fin n) := hcard_le
    _ = (L : ℝ) * (M : ℝ) * (harmonic n : ℝ) * Fintype.card (V ≃ Fin n) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ (L : ℝ) * (M : ℝ) * (Real.log n + 1) * Fintype.card (V ≃ Fin n) := by
          gcongr
    _ = ((L : ℝ) * (Real.log n + 1)) * (M : ℝ) * Fintype.card (V ≃ Fin n) := by ring
    _ ≤ (ε * T) * (M : ℝ) * Fintype.card (V ≃ Fin n) := by
          gcongr
    _ = ε * Fintype.card ((V ≃ Fin n) × Fin M × Fin T) := by
          simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring

end ClusteringDefs

end PaddedClustering

end SimpleGraph
