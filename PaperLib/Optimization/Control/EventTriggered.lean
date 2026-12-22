/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.Interval.Subdivision
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall.Integrable

/-!
# Integral Gronwall Inequalities and Active-Segment Subdivision Bounds

This module develops two paper-independent analytical and combinatorial tools for continuous-time
control and piecewise interval analysis under standard Lean axioms:

1. **Integral Grönwall–Bellman inequalities with monotone forcing (`namespace intervalIntegral`)**:
   - `intervalIntegral.le_mul_exp_of_integral_le`,
     `intervalIntegral.norm_le_mul_exp_of_norm_integral_le`, and
     `intervalIntegral.norm_le_mul_exp_of_le_add_mul_norm_integral`.
2. **Active-segment counting and integral decompositions on `Order.IsStrictIntervalSubdivision`
   (`namespace Order`)**:
   - Uniform nodal grids `Order.uniformGrid`, strict interval subdivision and quasi-uniformity
     (`Order.isStrictIntervalSubdivision_uniformGrid`, `Order.IsQuasiUniformSubdivision`),
     segment lengths `Order.subdivSegLen`, active-segment index sets `Order.activeSegs`, linear
     cardinality bounds (`Order.IsStrictIntervalSubdivision.activeSegs_card_lt`,
     `Order.IsStrictIntervalSubdivision.activeSegs_card_le`), interval-integral segment
     decomposition (`Order.IsStrictIntervalSubdivision.integral_eq_sum_seg`), prefix integral
     bound (`Order.IsStrictIntervalSubdivision.integral_prefix_le_sum_activeSegs`), and the
     concrete uniform-grid witness `Order.witness_uniformGrid_activeSegs`.

## References

* Omar J. Faqir, Eric C. Kerrigan, *Inaccuracy matters: accounting for solution accuracy in
  event-triggered nonlinear model predictive control*, arXiv:2105.13799 (2021) (source licensed
  under CC BY 4.0).
-/

public section

open MeasureTheory Set

/-! ### 1. Integral Grönwall–Bellman inequality with monotone forcing -/

namespace intervalIntegral

/-- **Integral Grönwall–Bellman inequality with monotone forcing.** If `a ≤ b`, `0 ≤ L`,
`u : ℝ → ℝ` is continuous on `[a, b]`, `A : ℝ → ℝ` is monotone on `[a, b]` with `0 ≤ A a`, and
`u t ≤ A t + L * ∫ τ in a..t, u τ` for all `t ∈ [a, b]`, then
`u t ≤ A t * Real.exp (L * (t - a))` for all `t ∈ [a, b]`. -/
theorem le_mul_exp_of_integral_le {a b L : ℝ} {u A : ℝ → ℝ}
    (hab : a ≤ b) (hL : 0 ≤ L) (hu : ContinuousOn u (Icc a b))
    (hA : MonotoneOn A (Icc a b)) (hAa : 0 ≤ A a)
    (hle : ∀ t ∈ Icc a b, u t ≤ A t + L * ∫ τ in a..t, u τ) :
    ∀ t ∈ Icc a b, u t ≤ A t * Real.exp (L * (t - a)) := by
  intro t ht
  have hAt_nonneg : 0 ≤ A t := hAa.trans (hA (left_mem_Icc.mpr hab) ht ht.1)
  have hu_sub : ContinuousOn u (Icc a t) := hu.mono (Icc_subset_Icc_right ht.2)
  have hle_sub : ∀ s ∈ Icc a t, u s ≤ A t + L * ∫ τ in a..s, u τ := fun s hs ↦ by
    have hs_mem : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
    have hAs : A s ≤ A t := hA hs_mem ht hs.2
    linarith [hle s hs_mem, hAt_nonneg]
  exact (TauCeti.le_mul_exp_of_le_add_mul_integral hu_sub.integrableOn_Icc hL
    (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Icc hle_sub) ⟨ht.1, le_rfl⟩
    (hle_sub t ⟨ht.1, le_rfl⟩)).trans_eq (by rw [mul_comm])

/-- **Normed-space integral Grönwall–Bellman inequality with monotone forcing.** If `a ≤ b`,
`0 ≤ L`, `e : ℝ → E` is continuous on `[a, b]`, `A : ℝ → ℝ` is monotone on `[a, b]` with
`0 ≤ A a`, and `‖e t‖ ≤ A t + L * ∫ τ in a..t, ‖e τ‖` for all `t ∈ [a, b]`, then
`‖e t‖ ≤ A t * Real.exp (L * (t - a))` for all `t ∈ [a, b]`. -/
theorem norm_le_mul_exp_of_norm_integral_le {E : Type*} [NormedAddCommGroup E]
    {a b L : ℝ} {e : ℝ → E} {A : ℝ → ℝ}
    (hab : a ≤ b) (hL : 0 ≤ L) (he : ContinuousOn e (Icc a b))
    (hA : MonotoneOn A (Icc a b)) (hAa : 0 ≤ A a)
    (hle : ∀ t ∈ Icc a b, ‖e t‖ ≤ A t + L * ∫ τ in a..t, ‖e τ‖) :
    ∀ t ∈ Icc a b, ‖e t‖ ≤ A t * Real.exp (L * (t - a)) :=
  le_mul_exp_of_integral_le hab hL (continuous_norm.comp_continuousOn he) hA hAa hle

/-- **Bochner-integral norm variant of the Grönwall–Bellman inequality with monotone forcing.** If
`‖e t‖ ≤ A t + L * ‖∫ τ in a..t, e τ‖` on `[a, b]` with `0 ≤ L`, then
`‖e t‖ ≤ A t * Real.exp (L * (t - a))` on `[a, b]`. -/
theorem norm_le_mul_exp_of_le_add_mul_norm_integral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b L : ℝ} {e : ℝ → E} {A : ℝ → ℝ}
    (hab : a ≤ b) (hL : 0 ≤ L) (he : ContinuousOn e (Icc a b))
    (hA : MonotoneOn A (Icc a b)) (hAa : 0 ≤ A a)
    (hle : ∀ t ∈ Icc a b, ‖e t‖ ≤ A t + L * ‖∫ τ in a..t, e τ‖) :
    ∀ t ∈ Icc a b, ‖e t‖ ≤ A t * Real.exp (L * (t - a)) := by
  refine norm_le_mul_exp_of_norm_integral_le hab hL he hA hAa fun t ht ↦ ?_
  calc ‖e t‖
      ≤ A t + L * ‖∫ τ in a..t, e τ‖ := hle t ht
    _ ≤ A t + L * ∫ τ in a..t, ‖e τ‖ := by
        gcongr
        exact norm_integral_le_integral_norm ht.1

end intervalIntegral

/-! ### 2. Active-segment counting and integral decompositions on strict subdivisions -/

namespace Order

section UniformAndSegmentGeometry

/-- Canonical uniform grid nodes `t₀ + j * ((t_f - t₀) / K)` on `[t₀, t_f]` (`j : Fin (K + 1)`).
-/
noncomputable def uniformGrid (K : ℕ) (t₀ t_f : ℝ) (j : Fin (K + 1)) : ℝ :=
  t₀ + (j : ℝ) * ((t_f - t₀) / K)

/-- Pointwise evaluation of `Order.uniformGrid`. -/
@[simp, grind =]
lemma uniformGrid_apply (K : ℕ) (t₀ t_f : ℝ) (j : Fin (K + 1)) :
    uniformGrid K t₀ t_f j = t₀ + (j : ℝ) * ((t_f - t₀) / K) := by
  rfl

/-- For `0 < K` and `t₀ < t_f`, `Order.uniformGrid K t₀ t_f` is a strict interval subdivision of
`[t₀, t_f]`. -/
theorem isStrictIntervalSubdivision_uniformGrid {K : ℕ} (hK : 0 < K) {t₀ t_f : ℝ} (ht : t₀ < t_f) :
    IsStrictIntervalSubdivision (uniformGrid K t₀ t_f) t₀ t_f := by
  rw [isStrictIntervalSubdivision_iff]
  refine ⟨fun j₁ j₂ hj ↦ ?_, by simp [uniformGrid_apply], ?_⟩
  · have hstep : 0 < (t_f - t₀) / (K : ℝ) :=
      div_pos (sub_pos.mpr ht) (Nat.cast_pos.mpr hK)
    have hlt : ((j₁ : ℕ) : ℝ) < ((j₂ : ℕ) : ℝ) := Nat.cast_lt.mpr hj
    simpa [uniformGrid_apply] using add_lt_add_right (mul_lt_mul_of_pos_right hlt hstep) t₀
  · have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    simp [uniformGrid_apply, Fin.val_last, mul_div_cancel₀ _ hK_ne]

/-- Length `nodes k.succ - nodes k.castSucc` of the `k`-th subinterval (`k : Fin K`). -/
def subdivSegLen {K : ℕ} (nodes : Fin (K + 1) → ℝ) (k : Fin K) : ℝ :=
  nodes k.succ - nodes k.castSucc

/-- Definitional unfolding of `Order.subdivSegLen`. -/
lemma subdivSegLen_def {K : ℕ} (nodes : Fin (K + 1) → ℝ) (k : Fin K) :
    subdivSegLen nodes k = nodes k.succ - nodes k.castSucc := by
  rfl

/-- Pointwise evaluation of `Order.subdivSegLen`. -/
@[simp, grind =]
lemma subdivSegLen_apply {K : ℕ} (nodes : Fin (K + 1) → ℝ) (k : Fin K) :
    subdivSegLen nodes k = nodes k.succ - nodes k.castSucc := by
  rfl

/-- Every segment of `Order.uniformGrid K t₀ t_f` has constant length `(t_f - t₀) / K`. -/
lemma uniformGrid_subdivSegLen (K : ℕ) (t₀ t_f : ℝ) (k : Fin K) :
    subdivSegLen (uniformGrid K t₀ t_f) k = (t_f - t₀) / K := by
  simp only [subdivSegLen_apply, uniformGrid_apply, Fin.val_succ, Fin.val_castSucc, Nat.cast_add,
    Nat.cast_one]
  ring

/-- Quasi-uniformity of a subdivision `nodes` with aspect ratio `σ > 0` and maximum step size
`h > 0`: every segment length satisfies `σ * h ≤ subdivSegLen nodes k ≤ h`. -/
def IsQuasiUniformSubdivision {K : ℕ} (nodes : Fin (K + 1) → ℝ) (σ h : ℝ) : Prop :=
  0 < σ ∧ 0 < h ∧ (∀ k : Fin K, subdivSegLen nodes k ≤ h) ∧
    (∀ k : Fin K, σ * h ≤ subdivSegLen nodes k)

/-- Definitional unfolding of `Order.IsQuasiUniformSubdivision`. -/
lemma isQuasiUniformSubdivision_def {K : ℕ} (nodes : Fin (K + 1) → ℝ) (σ h : ℝ) :
    IsQuasiUniformSubdivision nodes σ h =
      (0 < σ ∧ 0 < h ∧ (∀ k : Fin K, subdivSegLen nodes k ≤ h) ∧
        (∀ k : Fin K, σ * h ≤ subdivSegLen nodes k)) := by
  rfl

/-- Unfolding equivalence for `Order.IsQuasiUniformSubdivision`. -/
@[simp, grind =]
lemma isQuasiUniformSubdivision_iff {K : ℕ} {nodes : Fin (K + 1) → ℝ} {σ h : ℝ} :
    IsQuasiUniformSubdivision nodes σ h ↔
      0 < σ ∧ 0 < h ∧ (∀ k : Fin K, subdivSegLen nodes k ≤ h) ∧
        (∀ k : Fin K, σ * h ≤ subdivSegLen nodes k) := by
  rfl

/-- Every uniform grid with `0 < K` and `t₀ < t_f` is `(1, (t_f - t₀) / K)`-quasi-uniform. -/
theorem isQuasiUniformSubdivision_uniformGrid {K : ℕ} (hK : 0 < K) {t₀ t_f : ℝ} (ht : t₀ < t_f) :
    IsQuasiUniformSubdivision (uniformGrid K t₀ t_f) 1 ((t_f - t₀) / K) := by
  have hstep : 0 < (t_f - t₀) / (K : ℝ) := div_pos (sub_pos.mpr ht) (Nat.cast_pos.mpr hK)
  refine ⟨zero_lt_one, hstep, fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [uniformGrid_subdivSegLen]
  · rw [uniformGrid_subdivSegLen, one_mul]

/-- Finite set of segments whose left endpoint precedes `t`: `{k : Fin K | nodes k.castSucc < t}`.
-/
noncomputable def activeSegs {K : ℕ} (nodes : Fin (K + 1) → ℝ) (t : ℝ) : Finset (Fin K) :=
  Finset.univ.filter fun k ↦ nodes k.castSucc < t

/-- Definitional unfolding of `Order.activeSegs`. -/
lemma activeSegs_def {K : ℕ} (nodes : Fin (K + 1) → ℝ) (t : ℝ) :
    activeSegs nodes t = Finset.univ.filter fun k ↦ nodes k.castSucc < t := by
  rfl

/-- Membership characterization for `Order.activeSegs`. -/
@[simp, grind =]
lemma mem_activeSegs_iff {K : ℕ} {nodes : Fin (K + 1) → ℝ} {t : ℝ} {k : Fin K} :
    k ∈ activeSegs nodes t ↔ nodes k.castSucc < t := by
  simp only [activeSegs_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Monotonicity of `Order.activeSegs`: if `t₁ ≤ t₂`, then
`activeSegs nodes t₁ ⊆ activeSegs nodes t₂`. -/
theorem activeSegs_mono {K : ℕ} (nodes : Fin (K + 1) → ℝ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    activeSegs nodes t₁ ⊆ activeSegs nodes t₂ := by
  intro k hk
  rw [mem_activeSegs_iff] at hk ⊢
  exact hk.trans_le ht

end UniformAndSegmentGeometry

section StrictSubdivisionBounds

variable {K : ℕ} {nodes : Fin (K + 1) → ℝ} {t₀ t_f : ℝ}

/-- Every segment length of a strict interval subdivision is strictly positive. -/
theorem IsStrictIntervalSubdivision.segLen_pos (hs : IsStrictIntervalSubdivision nodes t₀ t_f)
    (k : Fin K) : 0 < subdivSegLen nodes k :=
  sub_pos.mpr (hs.apply_castSucc_lt_succ k)

/-- Every segment length of a strict interval subdivision is nonnegative. -/
theorem IsStrictIntervalSubdivision.segLen_nonneg (hs : IsStrictIntervalSubdivision nodes t₀ t_f)
    (k : Fin K) : 0 ≤ subdivSegLen nodes k :=
  (hs.segLen_pos k).le

private def extNode (nodes : Fin (K + 1) → ℝ) (t_f : ℝ) (j : ℕ) : ℝ :=
  if hj : j < K + 1 then nodes ⟨j, hj⟩ else t_f

private lemma extNode_of_lt {nodes : Fin (K + 1) → ℝ} {t_f : ℝ} {j : ℕ} (hj : j < K + 1) :
    extNode nodes t_f j = nodes ⟨j, hj⟩ :=
  dite_eq_left hj

private lemma sum_extNode_sub (hs : IsStrictIntervalSubdivision nodes t₀ t_f) (N : ℕ) :
    ∑ j ∈ Finset.range N, (extNode nodes t_f (j + 1) - extNode nodes t_f j) =
      extNode nodes t_f N - t₀ := by
  have h0 : (⟨0, Nat.zero_lt_succ K⟩ : Fin (K + 1)) = 0 := Fin.ext rfl
  rw [Finset.sum_range_sub (extNode nodes t_f) N, extNode_of_lt (Nat.zero_lt_succ K), h0,
    hs.isIntervalSubdivision.apply_zero]

/-- Telescoping sum of segment lengths: `∑ k : Fin K, subdivSegLen nodes k = t_f - t₀`. -/
theorem IsStrictIntervalSubdivision.sum_segLen_eq (hs : IsStrictIntervalSubdivision nodes t₀ t_f) :
    ∑ k : Fin K, subdivSegLen nodes k = t_f - t₀ := by
  calc ∑ k : Fin K, subdivSegLen nodes k
      = ∑ j ∈ Finset.range K, (extNode nodes t_f (j + 1) - extNode nodes t_f j) := by
          refine Finset.sum_bij (fun k _ ↦ k.val) (fun k _ ↦ Finset.mem_range.mpr k.isLt)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun j hj ↦ ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩) (fun k _ ↦ ?_)
          simp only [subdivSegLen_apply]
          rw [extNode_of_lt (by omega), extNode_of_lt (by omega)]
          rfl
    _ = extNode nodes t_f K - t₀ := sum_extNode_sub hs K
    _ = t_f - t₀ := by
          have hlast : (⟨K, Nat.lt_succ_self K⟩ : Fin (K + 1)) = Fin.last K := Fin.ext rfl
          rw [extNode_of_lt (Nat.lt_succ_self K), hlast, hs.isIntervalSubdivision.apply_last]

/-- For any `t ≤ t₀`, no segment has left endpoint strictly before `t`. -/
theorem IsStrictIntervalSubdivision.activeSegs_eq_empty_of_le
    (hs : IsStrictIntervalSubdivision nodes t₀ t_f) {t : ℝ} (ht : t ≤ t₀) :
    activeSegs nodes t = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro k hk
  rw [mem_activeSegs_iff] at hk
  linarith [(hs.isIntervalSubdivision.mem_Icc k.castSucc).1]

/-- At the left endpoint `t₀`, `activeSegs nodes t₀ = ∅`. -/
theorem IsStrictIntervalSubdivision.activeSegs_left
    (hs : IsStrictIntervalSubdivision nodes t₀ t_f) :
    activeSegs nodes t₀ = ∅ :=
  hs.activeSegs_eq_empty_of_le le_rfl

/-- For any `t_f ≤ t`, every segment is active: `activeSegs nodes t = Finset.univ`. -/
theorem IsStrictIntervalSubdivision.activeSegs_eq_univ_of_le
    (hs : IsStrictIntervalSubdivision nodes t₀ t_f) {t : ℝ} (ht : t_f ≤ t) :
    activeSegs nodes t = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]
  intro k
  rw [mem_activeSegs_iff]
  exact (hs.apply_castSucc_lt_succ k).trans_le
    ((hs.isIntervalSubdivision.mem_Icc k.succ).2.trans ht)

private lemma strictMono_castSucc (hs : IsStrictIntervalSubdivision nodes t₀ t_f) :
    StrictMono fun k : Fin K ↦ nodes k.castSucc :=
  StrictMono.comp hs.strictMono fun _ _ h ↦ h

private lemma activeSegs_eq_filter_le_of_nonempty
    (hs : IsStrictIntervalSubdivision nodes t₀ t_f) {t : ℝ} (hA : (activeSegs nodes t).Nonempty) :
    activeSegs nodes t = Finset.univ.filter fun k : Fin K ↦ k ≤ (activeSegs nodes t).max' hA := by
  ext k
  simp only [mem_activeSegs_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hk ↦ Finset.le_max' _ k (mem_activeSegs_iff.mpr hk), fun hk ↦ ?_⟩
  have hmax_mem : (activeSegs nodes t).max' hA ∈ activeSegs nodes t := Finset.max'_mem _ hA
  exact (StrictMono.monotone (strictMono_castSucc hs) hk).trans_lt
    (mem_activeSegs_iff.mp hmax_mem)

/-- **Strict active-segment cardinality bound.** If `t₀ < t`, `0 < σ * h`, and every segment has
length at least `σ * h`, then `#(activeSegs nodes t) < (t - t₀) / (σ * h) + 1`. -/
theorem IsStrictIntervalSubdivision.activeSegs_card_lt
    (hs : IsStrictIntervalSubdivision nodes t₀ t_f) {t σ h : ℝ} (ht : t₀ < t) (hσh : 0 < σ * h)
    (hmin : ∀ k : Fin K, σ * h ≤ subdivSegLen nodes k) :
    ((activeSegs nodes t).card : ℝ) < (t - t₀) / (σ * h) + 1 := by
  by_cases hA : (activeSegs nodes t).Nonempty
  · set kmax : Fin K := (activeSegs nodes t).max' hA
    have hkmax_mem : kmax ∈ activeSegs nodes t := Finset.max'_mem _ hA
    have hkmax_lt : nodes kmax.castSucc < t := mem_activeSegs_iff.mp hkmax_mem
    have hcard_le : (activeSegs nodes t).card ≤ (kmax : ℕ) + 1 := by
      rw [activeSegs_eq_filter_le_of_nonempty hs hA]
      have hsub : (Finset.univ.filter fun k : Fin K ↦ k ≤ kmax) ⊆ Finset.Iic kmax :=
        fun k hk ↦ Finset.mem_Iic.mpr (Finset.mem_filter.mp hk).2
      exact (Finset.card_le_card hsub).trans (Fin.card_Iic kmax).le
    have hsum_lower : ((kmax : ℕ) : ℝ) * (σ * h) ≤
        ∑ j ∈ Finset.range (kmax : ℕ), (extNode nodes t_f (j + 1) - extNode nodes t_f j) := by
      calc ((kmax : ℕ) : ℝ) * (σ * h)
          = ∑ _j ∈ Finset.range (kmax : ℕ), σ * h := by simp [nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range (kmax : ℕ), (extNode nodes t_f (j + 1) - extNode nodes t_f j) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_lt : j < K := (Finset.mem_range.mp hj).trans kmax.isLt
            have hseg : subdivSegLen nodes ⟨j, hj_lt⟩ =
                extNode nodes t_f (j + 1) - extNode nodes t_f j := by
              simp only [subdivSegLen_apply]
              rw [extNode_of_lt (by omega), extNode_of_lt (by omega)]
              rfl
            rw [← hseg]
            exact hmin ⟨j, hj_lt⟩
    have hsum_eq : ∑ j ∈ Finset.range (kmax : ℕ),
        (extNode nodes t_f (j + 1) - extNode nodes t_f j) = nodes kmax.castSucc - t₀ := by
      rw [sum_extNode_sub hs (kmax : ℕ), extNode_of_lt (Nat.lt_succ_of_lt kmax.isLt)]
      rfl
    have hmul_lt : (((activeSegs nodes t).card : ℝ) - 1) * (σ * h) < t - t₀ := by
      have hcard_sub : ((activeSegs nodes t).card : ℝ) - 1 ≤ ((kmax : ℕ) : ℝ) := by
        have hcast : ((activeSegs nodes t).card : ℝ) ≤ ((kmax : ℕ) : ℝ) + 1 := by
          exact_mod_cast hcard_le
        linarith
      calc (((activeSegs nodes t).card : ℝ) - 1) * (σ * h)
          ≤ ((kmax : ℕ) : ℝ) * (σ * h) := mul_le_mul_of_nonneg_right hcard_sub hσh.le
        _ ≤ nodes kmax.castSucc - t₀ := hsum_lower.trans_eq hsum_eq
        _ < t - t₀ := sub_lt_sub_right hkmax_lt t₀
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ hσh]
    exact hmul_lt
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    rw [hA, Finset.card_empty, Nat.cast_zero]
    have hpos : 0 < (t - t₀) / (σ * h) := div_pos (sub_pos.mpr ht) hσh
    linarith

/-- **Non-strict active-segment cardinality bound.** If `t₀ ≤ t`, `0 < σ * h`, and every segment
has length at least `σ * h`, then `#(activeSegs nodes t) ≤ (t - t₀) / (σ * h) + 1`. -/
theorem IsStrictIntervalSubdivision.activeSegs_card_le
    (hs : IsStrictIntervalSubdivision nodes t₀ t_f) {t σ h : ℝ} (ht : t₀ ≤ t) (hσh : 0 < σ * h)
    (hmin : ∀ k : Fin K, σ * h ≤ subdivSegLen nodes k) :
    ((activeSegs nodes t).card : ℝ) ≤ (t - t₀) / (σ * h) + 1 := by
  rcases ht.eq_or_lt with rfl | hlt
  · simp [hs.activeSegs_left]
  · exact (hs.activeSegs_card_lt hlt hσh hmin).le

private lemma intervalIntegrable_extNode_succ (hs : IsStrictIntervalSubdivision nodes t₀ t_f)
    {E : Type*} [NormedAddCommGroup E] {g : ℝ → E} (hg : IntervalIntegrable g volume t₀ t_f)
    {j : ℕ} (hj : j < K) :
    IntervalIntegrable g volume (extNode nodes t_f j) (extNode nodes t_f (j + 1)) := by
  rw [extNode_of_lt (by omega), extNode_of_lt (by omega)]
  have hsub : uIcc (nodes ⟨j, by omega⟩) (nodes ⟨j + 1, by omega⟩) ⊆ uIcc t₀ t_f := by
    have hk_le : nodes ⟨j, by omega⟩ ≤ nodes ⟨j + 1, by omega⟩ := by
      have hlt := hs.apply_castSucc_lt_succ ⟨j, hj⟩
      exact hlt.le
    rw [uIcc_of_le hk_le, uIcc_of_le hs.isIntervalSubdivision.le]
    exact Icc_subset_Icc (hs.isIntervalSubdivision.mem_Icc _).1
      (hs.isIntervalSubdivision.mem_Icc _).2
  exact hg.mono_set hsub

/-- **Interval-integral decomposition across a strict interval subdivision.** For any Banach-space
function `g : ℝ → E` that is Bochner interval-integrable on `t₀..t_f`,
`∫ τ in t₀..t_f, g τ = ∑ k : Fin K, ∫ τ in nodes k.castSucc..nodes k.succ, g τ`. -/
theorem IsStrictIntervalSubdivision.integral_eq_sum_seg
    (hs : IsStrictIntervalSubdivision nodes t₀ t_f) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} (hg : IntervalIntegrable g volume t₀ t_f) :
    ∫ τ in t₀..t_f, g τ = ∑ k : Fin K, ∫ τ in nodes k.castSucc..nodes k.succ, g τ := by
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := extNode nodes t_f) (n := K)
    (fun j hj ↦ intervalIntegrable_extNode_succ hs hg hj)
  have h0_idx : (⟨0, Nat.zero_lt_succ K⟩ : Fin (K + 1)) = 0 := Fin.ext rfl
  have hlast : (⟨K, Nat.lt_succ_self K⟩ : Fin (K + 1)) = Fin.last K := Fin.ext rfl
  have h0 : extNode nodes t_f 0 = t₀ := by
    rw [extNode_of_lt (Nat.zero_lt_succ K), h0_idx, hs.isIntervalSubdivision.apply_zero]
  have hK : extNode nodes t_f K = t_f := by
    rw [extNode_of_lt (Nat.lt_succ_self K), hlast, hs.isIntervalSubdivision.apply_last]
  rw [h0, hK] at hsum
  rw [← hsum]
  refine Finset.sum_bij (fun j hj ↦ (⟨j, Finset.mem_range.mp hj⟩ : Fin K))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.mk.inj h)
    (fun k _ ↦ ⟨k.val, Finset.mem_range.mpr k.isLt, Fin.ext rfl⟩) (fun j hj ↦ ?_)
  rw [Finset.mem_range] at hj
  rw [extNode_of_lt (by omega), extNode_of_lt (by omega)]
  rfl

/-- **Prefix integral bound by active segments.** For any nonnegative interval-integrable
function `g : ℝ → ℝ` on `[t₀, t_f]` and any `t ∈ [t₀, t_f]`,
`∫ τ in t₀..t, g τ ≤ ∑ k ∈ activeSegs nodes t, ∫ τ in nodes k.castSucc..nodes k.succ, g τ`. -/
theorem IsStrictIntervalSubdivision.integral_prefix_le_sum_activeSegs
    (hs : IsStrictIntervalSubdivision nodes t₀ t_f) {g : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ Icc t₀ t_f) (hg_nonneg : ∀ τ ∈ Icc t₀ t_f, 0 ≤ g τ)
    (hg_int : IntervalIntegrable g volume t₀ t_f) :
    ∫ τ in t₀..t, g τ ≤
      ∑ k ∈ activeSegs nodes t, ∫ τ in nodes k.castSucc..nodes k.succ, g τ := by
  by_cases hA : (activeSegs nodes t).Nonempty
  · set kmax : Fin K := (activeSegs nodes t).max' hA
    have hkmax_mem : kmax ∈ activeSegs nodes t := Finset.max'_mem _ hA
    have ht_le_right : t ≤ nodes kmax.succ := by
      by_cases hk1 : (kmax : ℕ) + 1 < K
      · let knext : Fin K := ⟨(kmax : ℕ) + 1, hk1⟩
        have hk_lt_next : kmax < knext := Nat.lt_succ_self _
        have hnot : knext ∉ activeSegs nodes t :=
          fun hmem ↦ hk_lt_next.not_ge (Finset.le_max' _ knext hmem)
        rw [mem_activeSegs_iff, not_lt] at hnot
        exact hnot
      · have hk_eq : (kmax : ℕ) + 1 = K := by omega
        have hsucc_eq : kmax.succ = Fin.last K := Fin.ext (by simp [hk_eq])
        rw [hsucc_eq, hs.isIntervalSubdivision.apply_last]
        exact ht.2
    have hr_mem : nodes kmax.succ ∈ Icc t₀ t_f := hs.isIntervalSubdivision.mem_Icc kmax.succ
    have hint_t0_t : IntervalIntegrable g volume t₀ t :=
      hg_int.mono_set (by
        rw [uIcc_of_le ht.1, uIcc_of_le hs.isIntervalSubdivision.le]
        exact Icc_subset_Icc_right ht.2)
    have hint_t_r : IntervalIntegrable g volume t (nodes kmax.succ) :=
      hg_int.mono_set (by
        rw [uIcc_of_le ht_le_right, uIcc_of_le hs.isIntervalSubdivision.le]
        exact Icc_subset_Icc ht.1 hr_mem.2)
    have hrem_nonneg : 0 ≤ ∫ τ in t..nodes kmax.succ, g τ :=
      intervalIntegral.integral_nonneg ht_le_right fun τ hτ ↦
        hg_nonneg τ ⟨ht.1.trans hτ.1, hτ.2.trans hr_mem.2⟩
    have hprefix_le : ∫ τ in t₀..t, g τ ≤ ∫ τ in t₀..nodes kmax.succ, g τ := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_t0_t hint_t_r]
      linarith
    have hsum_adj := intervalIntegral.sum_integral_adjacent_intervals (a := extNode nodes t_f)
      (n := (kmax : ℕ) + 1) (fun j hj ↦ intervalIntegrable_extNode_succ hs hg_int (by omega))
    have h0_idx : (⟨0, Nat.zero_lt_succ K⟩ : Fin (K + 1)) = 0 := Fin.ext rfl
    have h0 : extNode nodes t_f 0 = t₀ := by
      rw [extNode_of_lt (Nat.zero_lt_succ K), h0_idx, hs.isIntervalSubdivision.apply_zero]
    have hright_eq : extNode nodes t_f ((kmax : ℕ) + 1) = nodes kmax.succ := by
      have hlt : (kmax : ℕ) + 1 < K + 1 := Nat.succ_lt_succ kmax.isLt
      rw [extNode_of_lt hlt]
      rfl
    rw [h0, hright_eq] at hsum_adj
    refine hprefix_le.trans_eq ?_
    rw [← hsum_adj]
    refine Finset.sum_bij (fun j hj ↦ ⟨j, by rw [Finset.mem_range] at hj; omega⟩)
      (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.mk.inj h) (fun k hk ↦ ?_) (fun j hj ↦ ?_)
    · rw [Finset.mem_range] at hj
      rw [activeSegs_eq_filter_le_of_nonempty hs hA, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Nat.le_of_lt_succ hj⟩
    · rw [activeSegs_eq_filter_le_of_nonempty hs hA, Finset.mem_filter] at hk
      exact ⟨k.val, Finset.mem_range.mpr (Nat.lt_succ_of_le hk.2), Fin.ext rfl⟩
    · rw [Finset.mem_range] at hj
      rw [extNode_of_lt (by omega), extNode_of_lt (by omega)]
      rfl
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    have ht_le : t ≤ t₀ := by
      by_contra hlt
      push Not at hlt
      have hK_pos : 0 < K := by
        by_contra hK0
        have hK_eq : K = 0 := Nat.eq_zero_of_not_pos hK0
        subst hK_eq
        linarith [hs.eq_of_zero rfl, ht.2]
      have hk0_mem : (⟨0, hK_pos⟩ : Fin K) ∈ activeSegs nodes t := by
        rw [mem_activeSegs_iff]
        have h0 : (⟨0, hK_pos⟩ : Fin K).castSucc = 0 := rfl
        rwa [h0, hs.isIntervalSubdivision.apply_zero]
      rw [hA] at hk0_mem
      exact Finset.notMem_empty _ hk0_mem
    have ht_eq : t = t₀ := le_antisymm ht_le ht.1
    subst ht_eq
    rw [hA]
    simp

end StrictSubdivisionBounds

section Witnesses

/-- Concrete witness instantiating `Order.uniformGrid 4 0 6` (step `3 / 2`): verifies strict
interval subdivision, nodal values, constant segment length `3 / 2`, telescoping sum `6`,
`(1, 3 / 2)`-quasi-uniformity, and active-segment sets and strict cardinality bounds at `t = 0`,
`t = 2`, `t = 3`, and `t = 6`. -/
theorem witness_uniformGrid_activeSegs :
    let nodes := uniformGrid 4 0 6
    IsStrictIntervalSubdivision nodes 0 6 ∧
    nodes 0 = 0 ∧
    nodes 1 = 3 / 2 ∧
    nodes 2 = 3 ∧
    nodes 3 = 9 / 2 ∧
    nodes 4 = 6 ∧
    (∀ k : Fin 4, subdivSegLen nodes k = 3 / 2) ∧
    (∑ k : Fin 4, subdivSegLen nodes k) = 6 ∧
    IsQuasiUniformSubdivision nodes 1 (3 / 2) ∧
    activeSegs nodes 0 = ∅ ∧
    (activeSegs nodes 2).card = 2 ∧
    ((activeSegs nodes 2).card : ℝ) < (2 - 0) / (1 * (3 / 2)) + 1 ∧
    (activeSegs nodes 3).card = 2 ∧
    ((activeSegs nodes 3).card : ℝ) < (3 - 0) / (1 * (3 / 2)) + 1 ∧
    activeSegs nodes 6 = Finset.univ ∧
    (activeSegs nodes 6).card = 4 := by
  intro nodes
  have hs : IsStrictIntervalSubdivision nodes 0 6 :=
    isStrictIntervalSubdivision_uniformGrid (by omega) (by norm_num)
  have hqu : IsQuasiUniformSubdivision nodes 1 (3 / 2) := by
    have h0 := isQuasiUniformSubdivision_uniformGrid (K := 4) (by omega) (t₀ := 0) (t_f := 6)
      (by norm_num)
    have hstep : ((6 : ℝ) - 0) / ((4 : ℕ) : ℝ) = 3 / 2 := by norm_num
    rwa [hstep] at h0
  have hact2 : activeSegs nodes 2 = ({0, 1} : Finset (Fin 4)) := by
    ext k
    fin_cases k <;> simp [nodes] <;> norm_num
  have hact3 : activeSegs nodes 3 = ({0, 1} : Finset (Fin 4)) := by
    ext k
    fin_cases k <;> simp [nodes] <;> norm_num
  refine ⟨hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hqu, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [nodes]
  · simp [nodes]; norm_num
  · simp [nodes]; norm_num
  · simp [nodes]; norm_num
  · simp [nodes]; norm_num
  · intro k; rw [uniformGrid_subdivSegLen]; norm_num
  · rw [hs.sum_segLen_eq]; norm_num
  · exact hs.activeSegs_left
  · rw [hact2]; decide
  · exact hs.activeSegs_card_lt (by norm_num) (by norm_num) hqu.2.2.2
  · rw [hact3]; decide
  · exact hs.activeSegs_card_lt (by norm_num) (by norm_num) hqu.2.2.2
  · exact hs.activeSegs_eq_univ_of_le le_rfl
  · rw [hs.activeSegs_eq_univ_of_le le_rfl]; simp

end Witnesses

end Order
