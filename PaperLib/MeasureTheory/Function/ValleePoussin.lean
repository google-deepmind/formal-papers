/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Function.VitaliTightness
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi

/-!
# De la Vallée–Poussin Criteria and Stretched-Exponential Norm Tails

This module establishes the family de la Vallée–Poussin superlinear Orlicz criterion for uniform
integrability, an exponentially capped ramp construction for single integrable functions, and
Lebesgue integrability of stretched-exponential norm tails on finite-dimensional real inner product
spaces:

1. **Family de la Vallée–Poussin criterion (`exists_convexOn_superlinear_integrable_family`,
   `isEquiIntegrable_of_superlinear_integral_le_of_bddAbove`,
   `isEquiIntegrable_of_superlinear_integral_le`,
   `uniformIntegrable_iff_exists_convexOn_superlinear`)**: a family of integrable functions
   `g : ι → α → E` is equi-integrable if and only if there exists a nonnegative, monotone,
   convex, superlinear function `Φ : ℝ → ℝ` (`Φ 0 = 0`, `Φ t / t → ∞`) such that
   `∫ x, Φ ‖g i x‖ ∂μ` is uniformly bounded in `i`; on finite measure spaces, this coincides
   with Mathlib's `UniformIntegrable g 1 μ`.
2. **Exponentially capped de la Vallée–Poussin ramp
   (`exists_convexOn_superlinear_integrable_exp_bound`)**: for any single integrable function
   `h : α → E`, there exists a nonnegative, monotone, convex, superlinear `Φ : ℝ → ℝ` with
   `Φ 0 = 0`, `Integrable (fun x ↦ Φ ‖h x‖) μ`, and `Φ t ≤ 4 * Real.exp (t / 4)` for all
   `t ≥ 0`.
3. **Stretched-exponential norm tails (`integrable_exp_neg_rpow_norm`)**: for any
   finite-dimensional real inner product space `E` and any `a > 0`, `γ > 0`, the function
   `x ↦ Real.exp (-a * ‖x‖ ^ γ)` is Lebesgue-integrable on `E`.

## Main declarations

* `MeasureTheory.exists_convexOn_superlinear_integrable_family`,
  `MeasureTheory.isEquiIntegrable_of_superlinear_integral_le_of_bddAbove`,
  `MeasureTheory.isEquiIntegrable_of_superlinear_integral_le`,
  `MeasureTheory.uniformIntegrable_iff_exists_convexOn_superlinear`.
* `MeasureTheory.exists_convexOn_superlinear_integrable_exp_bound`.
* `MeasureTheory.integrable_exp_neg_rpow_norm`.

## References

* Mahesh Godavarti, *Convergence of Differential Entropies -- II*, arXiv:2602.13493 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Nat

namespace MeasureTheory

section DeLaValleePoussinRamps

private lemma summable_max_sub_zero {t : ℕ → ℝ} (ht : ∀ k : ℕ, (k : ℝ) ≤ t k) (x : ℝ) :
    Summable fun k ↦ max (x - t k) 0 := by
  refine summable_of_ne_finset_zero (s := Finset.range (⌊x⌋₊ + 1)) fun k hk ↦ ?_
  have hxk : x < k := Nat.lt_of_floor_lt (Nat.lt_of_succ_le (not_lt.1 (Finset.mem_range.not.1 hk)))
  exact max_eq_right (by linarith [ht k])

private lemma tsum_max_sub_zero_zero {t : ℕ → ℝ} (ht : ∀ k : ℕ, (k : ℝ) ≤ t k) :
    ∑' k, max (0 - t k) 0 = 0 := by
  have h : ∀ k, max (0 - t k) 0 = 0 := fun k ↦
    max_eq_right (by linarith [ht k, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  simp only [h, tsum_zero]

private lemma monotone_tsum_max_sub_zero {t : ℕ → ℝ} (ht : ∀ k : ℕ, (k : ℝ) ≤ t k) :
    Monotone fun x ↦ ∑' k, max (x - t k) 0 := fun x y hxy ↦
  (summable_max_sub_zero ht x).tsum_le_tsum (fun k ↦ max_le_max (by linarith) le_rfl)
    (summable_max_sub_zero ht y)

private lemma convexOn_tsum_max_sub_zero {t : ℕ → ℝ} (ht : ∀ k : ℕ, (k : ℝ) ≤ t k) :
    ConvexOn ℝ univ fun x ↦ ∑' k, max (x - t k) 0 := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← ((summable_max_sub_zero ht x).mul_left a).tsum_add ((summable_max_sub_zero ht y).mul_left b)]
  refine (summable_max_sub_zero ht _).tsum_le_tsum (fun k ↦ max_le ?_ (by positivity))
    (((summable_max_sub_zero ht x).mul_left a).add ((summable_max_sub_zero ht y).mul_left b))
  have hx := mul_le_mul_of_nonneg_left (le_max_left (x - t k) 0) ha
  have hy := mul_le_mul_of_nonneg_left (le_max_left (y - t k) 0) hb
  have hlin : a * x + b * y - t k = a * (x - t k) + b * (y - t k) := by
    linear_combination t k * hab
  linarith

private lemma tendsto_tsum_max_sub_zero_div {t : ℕ → ℝ} (ht : ∀ k : ℕ, (k : ℝ) ≤ t k) :
    Tendsto (fun x ↦ (∑' k, max (x - t k) 0) / x) atTop atTop := by
  refine tendsto_atTop.2 fun M ↦ ?_
  set N := ⌈M⌉₊ + 1
  set S := ∑ k ∈ Finset.range N, t k
  filter_upwards [eventually_ge_atTop (max S 1)] with x hx
  have hx1 : 1 ≤ x := le_of_max_le_right hx
  have hxS : S ≤ x := le_of_max_le_left hx
  have hsum : N * x - S ≤ ∑' k, max (x - t k) 0 :=
    calc (N : ℝ) * x - S = ∑ k ∈ Finset.range N, (x - t k) := by
          simp [Finset.sum_sub_distrib, S]
      _ ≤ ∑ k ∈ Finset.range N, max (x - t k) 0 :=
          Finset.sum_le_sum fun k _ ↦ le_max_left _ _
      _ ≤ _ := (summable_max_sub_zero ht x).sum_le_tsum _ fun k _ ↦ le_max_right _ _
  have hN : M + 1 ≤ N := by
    simp only [N, Nat.cast_add, Nat.cast_one, add_le_add_iff_right]
    exact Nat.le_ceil M
  rw [le_div_iff₀ (by linarith)]
  nlinarith

private lemma integrable_and_integral_le_of_tsum_max_sub_zero
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {t : ℕ → ℝ} (ht : ∀ k : ℕ, (k : ℝ) ≤ t k) {h : α → E} (hh : Integrable h μ)
    (hbound : ∀ k : ℕ, ∫ x in {x | t k < ‖h x‖}, ‖h x‖ ∂μ ≤ (1 / 2 : ℝ) ^ (k + 1)) :
    Integrable (fun x ↦ ∑' k, max (‖h x‖ - t k) 0) μ ∧
      ∫ x, (∑' k, max (‖h x‖ - t k) 0) ∂μ ≤ 1 := by
  let Φ : ℝ → ℝ := fun x ↦ ∑' k, max (x - t k) 0
  have hmono : Monotone Φ := monotone_tsum_max_sub_zero ht
  have hmeas : AEStronglyMeasurable (fun x ↦ Φ ‖h x‖) μ :=
    (hmono.measurable.comp_aemeasurable
      hh.aestronglyMeasurable.norm.aemeasurable).aestronglyMeasurable
  have hterm_int : ∀ k : ℕ, Integrable (fun x ↦ max (‖h x‖ - t k) 0) μ := fun k ↦ by
    have hk_nn : 0 ≤ t k := le_trans (Nat.cast_nonneg k) (ht k)
    refine hh.norm.mono'
      ((hh.aestronglyMeasurable.norm.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ hk_nn) (norm_nonneg _)
  have hterm_le : ∀ k : ℕ, ∫ x, max (‖h x‖ - t k) 0 ∂μ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
    intro k
    have hk_nn : 0 ≤ t k := le_trans (Nat.cast_nonneg k) (ht k)
    let s : Set α := {x | t k < ‖h x‖}
    have hs_meas : NullMeasurableSet s μ :=
      nullMeasurableSet_lt aemeasurable_const hh.aestronglyMeasurable.norm.aemeasurable
    have hind_eq : (fun x ↦ max (‖h x‖ - t k) 0) = s.indicator (fun x ↦ ‖h x‖ - t k) := by
      ext x
      by_cases hx : x ∈ s
      · rw [Set.indicator_of_mem hx, max_eq_left (sub_pos.mpr hx).le]
      · rw [Set.indicator_of_notMem hx, max_eq_right (sub_nonpos.mpr (not_lt.mp hx))]
    have hs_int : Integrable (s.indicator (fun x ↦ ‖h x‖ - t k)) μ :=
      (hind_eq ▸ hterm_int k)
    rw [hind_eq]
    have hmono : ∫ x, s.indicator (fun x ↦ ‖h x‖ - t k) x ∂μ ≤
        ∫ x, s.indicator (fun x ↦ ‖h x‖) x ∂μ := by
      refine integral_mono hs_int (hh.norm.indicator₀ hs_meas) fun x ↦ ?_
      by_cases hx : x ∈ s
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        linarith
      · simp [Set.indicator_of_notMem hx]
    have hind_norm : ∫ x, s.indicator (fun x ↦ ‖h x‖) x ∂μ = ∫ x in s, ‖h x‖ ∂μ :=
      integral_indicator₀ hs_meas
    exact (hmono.trans_eq hind_norm).trans (hbound k)
  have hlin_eq : ∫⁻ x, ENNReal.ofReal (Φ ‖h x‖) ∂μ =
      ∑' k, ENNReal.ofReal (∫ x, max (‖h x‖ - t k) 0 ∂μ) := by
    calc ∫⁻ x, ENNReal.ofReal (Φ ‖h x‖) ∂μ
        = ∫⁻ x, ∑' k, ENNReal.ofReal (max (‖h x‖ - t k) 0) ∂μ := by
          refine lintegral_congr fun x ↦ ?_
          exact ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ le_max_right _ _)
            (summable_max_sub_zero ht _)
      _ = ∑' k, ∫⁻ x, ENNReal.ofReal (max (‖h x‖ - t k) 0) ∂μ :=
          lintegral_tsum fun k ↦
            ((hh.aestronglyMeasurable.norm.sub aestronglyMeasurable_const).sup
              aestronglyMeasurable_const).aemeasurable.ennreal_ofReal
      _ = ∑' k, ENNReal.ofReal (∫ x, max (‖h x‖ - t k) 0 ∂μ) :=
          tsum_congr fun k ↦
            (ofReal_integral_eq_lintegral_ofReal (hterm_int k)
              (Eventually.of_forall fun _ ↦ le_max_right _ _)).symm
  have hsum_half : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) := by
    simpa [pow_succ] using (summable_geometric_two.mul_right (1 / 2 : ℝ))
  have htsum_half : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = 1 := by
    have h1 : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) = fun k ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k :=
      funext fun k ↦ by ring
    rw [h1, tsum_mul_left, tsum_geometric_two]
    norm_num
  have hlin_le : ∫⁻ x, ENNReal.ofReal (Φ ‖h x‖) ∂μ ≤ ENNReal.ofReal 1 := by
    rw [hlin_eq, ← htsum_half, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_half]
    exact tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal (hterm_le k)
  have hΦ_int : Integrable (fun x ↦ Φ ‖h x‖) μ := by
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun _ ↦ tsum_nonneg fun _ ↦ le_max_right _ _)]
    exact hlin_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hΦ_int, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one,
    ofReal_integral_eq_lintegral_ofReal hΦ_int
      (Eventually.of_forall fun _ ↦ tsum_nonneg fun _ ↦ le_max_right _ _)]
  exact hlin_le

private lemma exists_convexOn_superlinear_ramp_with_lower
    {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {g : ι → α → E} (hg : IsEquiIntegrable g μ)
    (lower : ℕ → ℝ) (hlower : ∀ k : ℕ, (k : ℝ) ≤ lower k) :
    ∃ Φ : ℝ → ℝ, Φ 0 = 0 ∧ (∀ t, 0 ≤ Φ t) ∧ Monotone Φ ∧ ConvexOn ℝ univ Φ ∧
      Tendsto (fun t ↦ Φ t / t) atTop atTop ∧
      (∀ i, Integrable (fun x ↦ Φ ‖g i x‖) μ) ∧
      (∀ i, ∫ x, Φ ‖g i x‖ ∂μ ≤ 1) ∧
      (∀ t ≥ 0, Φ t ≤ ∑' k, max (t - lower k) 0) := by
  choose M _ hM using fun k : ℕ ↦ hg.2 ((1 / 2 : ℝ) ^ (k + 1)) (by positivity)
  let t : ℕ → ℝ := fun k ↦ max (M k) (lower k)
  have ht : ∀ k : ℕ, (k : ℝ) ≤ t k := fun k ↦ (hlower k).trans (le_max_right _ _)
  let Φ : ℝ → ℝ := fun x ↦ ∑' k, max (x - t k) 0
  have hmono : Monotone Φ := monotone_tsum_max_sub_zero ht
  have hΦ0 : Φ 0 = 0 := tsum_max_sub_zero_zero ht
  have hΦ_nn : ∀ x, 0 ≤ Φ x := fun x ↦ tsum_nonneg fun _ ↦ le_max_right _ _
  have hΦ_conv : ConvexOn ℝ univ Φ := convexOn_tsum_max_sub_zero ht
  have hΦ_sup : Tendsto (fun x ↦ Φ x / x) atTop atTop := tendsto_tsum_max_sub_zero_div ht
  have hbound : ∀ (i : ι) (k : ℕ),
      ∫ x in {x | t k < ‖g i x‖}, ‖g i x‖ ∂μ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
    intro i k
    have hsub : {x | t k < ‖g i x‖} ⊆ {x | M k < ‖g i x‖} := fun x (hx : t k < ‖g i x‖) ↦
      lt_of_le_of_lt (le_max_left _ _) hx
    exact (setIntegral_mono_set (hg.integrable i).norm.integrableOn
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall hsub)).trans
      (hM k i).le
  have hint_and_le : ∀ i, Integrable (fun x ↦ Φ ‖g i x‖) μ ∧ ∫ x, Φ ‖g i x‖ ∂μ ≤ 1 :=
    fun i ↦ integrable_and_integral_le_of_tsum_max_sub_zero ht (hg.integrable i) (hbound i)
  refine ⟨Φ, hΦ0, hΦ_nn, hmono, hΦ_conv, hΦ_sup, fun i ↦ (hint_and_le i).1,
    fun i ↦ (hint_and_le i).2, fun x _ ↦ ?_⟩
  exact (summable_max_sub_zero ht x).tsum_le_tsum
    (fun k ↦ max_le_max (sub_le_sub_left (le_max_right _ _) x) le_rfl)
    (summable_max_sub_zero hlower x)

/-- **Forward family de la Vallée–Poussin theorem**: if `{g i}` is equi-integrable on `(α, μ)`,
there exists a nonnegative, monotone, convex, superlinear function `Φ : ℝ → ℝ` (`Φ 0 = 0`,
`Φ t / t → ∞`) such that `x ↦ Φ ‖g i x‖` is integrable for every `i` and
`∫ x, Φ ‖g i x‖ ∂μ ≤ 1` uniformly in `i`. -/
theorem exists_convexOn_superlinear_integrable_family
    {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {g : ι → α → E} (hg : IsEquiIntegrable g μ) :
    ∃ Φ : ℝ → ℝ, Φ 0 = 0 ∧ (∀ t, 0 ≤ Φ t) ∧ Monotone Φ ∧ ConvexOn ℝ univ Φ ∧
      Tendsto (fun t ↦ Φ t / t) atTop atTop ∧
      (∀ i, Integrable (fun x ↦ Φ ‖g i x‖) μ) ∧
      BddAbove (Set.range fun i ↦ ∫ x, Φ ‖g i x‖ ∂μ) := by
  obtain ⟨Φ, h0, hnn, hmono, hconv, hsup, hint, hle, _⟩ :=
    exists_convexOn_superlinear_ramp_with_lower hg (fun k : ℕ ↦ (k : ℝ)) (fun _ ↦ le_rfl)
  exact ⟨Φ, h0, hnn, hmono, hconv, hsup, hint, ⟨1, by rintro _ ⟨i, rfl⟩; exact hle i⟩⟩

/-- **Converse de la Vallée–Poussin criterion** (general measure space): if `{g i}` is a family of
integrable functions, `Φ : ℝ → ℝ` is nonnegative on `[0, ∞)` and superlinear (`Φ t / t → ∞`),
and `∫ x, Φ ‖g i x‖ ∂μ` is uniformly bounded above, then `{g i}` is equi-integrable. -/
theorem isEquiIntegrable_of_superlinear_integral_le_of_bddAbove
    {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {g : ι → α → E} {Φ : ℝ → ℝ} (hΦ_nn : ∀ t ≥ 0, 0 ≤ Φ t)
    (hΦ_sup : Tendsto (fun t ↦ Φ t / t) atTop atTop)
    (hg_int : ∀ i, Integrable (g i) μ)
    (hΦ_int : ∀ i, Integrable (fun x ↦ Φ ‖g i x‖) μ)
    (hΦ_bdd : BddAbove (Set.range fun i ↦ ∫ x, Φ ‖g i x‖ ∂μ)) :
    IsEquiIntegrable g μ := by
  refine ⟨hg_int, fun ε hε ↦ ?_⟩
  obtain ⟨C, hC⟩ := hΦ_bdd
  set C₀ : ℝ := max C 0
  have hC₀_nn : 0 ≤ C₀ := le_max_right _ _
  set η : ℝ := ε / (2 * (C₀ + 1))
  have hη_pos : 0 < η := div_pos hε (by positivity)
  obtain ⟨M₀, hM₀⟩ := tendsto_atTop_atTop.mp hΦ_sup η⁻¹
  refine ⟨max M₀ 1, by positivity, fun i ↦ ?_⟩
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let s : Set α := {x | M < ‖g i x‖}
  have hs_meas : NullMeasurableSet s μ :=
    nullMeasurableSet_lt aemeasurable_const (hg_int i).aestronglyMeasurable.norm.aemeasurable
  have hind_le : ∀ x, s.indicator (fun x ↦ ‖g i x‖) x ≤ η * Φ ‖g i x‖ := by
    intro x
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
      have hxM₀ : M₀ ≤ ‖g i x‖ := (le_max_left M₀ 1).trans (le_of_lt hx)
      have hx_pos : 0 < ‖g i x‖ := lt_trans hM_pos hx
      have hdiv : η⁻¹ ≤ Φ ‖g i x‖ / ‖g i x‖ := hM₀ ‖g i x‖ hxM₀
      rw [le_div_iff₀ hx_pos] at hdiv
      calc ‖g i x‖ = η * (η⁻¹ * ‖g i x‖) := by field_simp [hη_pos.ne']
        _ ≤ η * Φ ‖g i x‖ := mul_le_mul_of_nonneg_left hdiv hη_pos.le
    · rw [Set.indicator_of_notMem hx]
      exact mul_nonneg hη_pos.le (hΦ_nn _ (norm_nonneg _))
  have hint_le : ∫ x in s, ‖g i x‖ ∂μ ≤ η * ∫ x, Φ ‖g i x‖ ∂μ := by
    rw [← integral_indicator₀ hs_meas, ← integral_const_mul]
    exact integral_mono ((hg_int i).norm.indicator₀ hs_meas) ((hΦ_int i).const_mul η) hind_le
  have hi_C₀ : ∫ x, Φ ‖g i x‖ ∂μ ≤ C₀ := (hC ⟨i, rfl⟩).trans (le_max_left _ _)
  calc ∫ x in s, ‖g i x‖ ∂μ
      ≤ η * ∫ x, Φ ‖g i x‖ ∂μ := hint_le
    _ ≤ η * C₀ := mul_le_mul_of_nonneg_left hi_C₀ hη_pos.le
    _ < η * (C₀ + 1) := mul_lt_mul_of_pos_left (lt_add_one C₀) hη_pos
    _ = ε / 2 := by dsimp [η]; field_simp [(by positivity : C₀ + 1 ≠ 0)]
    _ < ε := half_lt_self hε

/-- **Converse de la Vallée–Poussin criterion** (finite measure space): on a finite measure
space, a uniform bound `sup_i ∫ x, Φ ‖g i x‖ ∂μ < ∞` for a superlinear `Φ` implies both
integrability of every `g i` and equi-integrability (`IsEquiIntegrable g μ`). -/
theorem isEquiIntegrable_of_superlinear_integral_le
    {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    [IsFiniteMeasure μ] {g : ι → α → E} {Φ : ℝ → ℝ} (hΦ_nn : ∀ t ≥ 0, 0 ≤ Φ t)
    (hΦ_sup : Tendsto (fun t ↦ Φ t / t) atTop atTop)
    (hg_meas : ∀ i, AEStronglyMeasurable (g i) μ)
    (hΦ_int : ∀ i, Integrable (fun x ↦ Φ ‖g i x‖) μ)
    (hΦ_bdd : BddAbove (Set.range fun i ↦ ∫ x, Φ ‖g i x‖ ∂μ)) :
    IsEquiIntegrable g μ := by
  obtain ⟨T₀, hT₀⟩ := tendsto_atTop_atTop.mp hΦ_sup 1
  set T : ℝ := max T₀ 1
  have hg_int : ∀ i, Integrable (g i) μ := fun i ↦ by
    refine ((integrable_const T).add (hΦ_int i)).mono' (hg_meas i) (Eventually.of_forall fun x ↦ ?_)
    change ‖g i x‖ ≤ T + Φ ‖g i x‖
    by_cases hx : T ≤ ‖g i x‖
    · have hx_pos : 0 < ‖g i x‖ := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hx
      have hdiv : 1 ≤ Φ ‖g i x‖ / ‖g i x‖ := hT₀ ‖g i x‖ ((le_max_left _ _).trans hx)
      rw [one_le_div hx_pos] at hdiv
      linarith [show (0 : ℝ) ≤ T by positivity]
    · push Not at hx
      linarith [hΦ_nn ‖g i x‖ (norm_nonneg _)]
  exact isEquiIntegrable_of_superlinear_integral_le_of_bddAbove
    hΦ_nn hΦ_sup hg_int hΦ_int hΦ_bdd

/-- **De la Vallée–Poussin characterization of uniform integrability on finite measure spaces**:
on `[IsFiniteMeasure μ]` for a.e. strongly measurable functions `g`, `UniformIntegrable g 1 μ`
holds if and only if there exists a nonnegative, monotone, convex, superlinear `Φ : ℝ → ℝ`
(`Φ 0 = 0`, `Φ t / t → ∞`) with `sup_i ∫ x, Φ ‖g i x‖ ∂μ < ∞`. -/
theorem uniformIntegrable_iff_exists_convexOn_superlinear
    {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    [IsFiniteMeasure μ] {g : ι → α → E} (hg : ∀ i, AEStronglyMeasurable (g i) μ) :
    UniformIntegrable g 1 μ ↔
      ∃ Φ : ℝ → ℝ, Φ 0 = 0 ∧ (∀ t, 0 ≤ Φ t) ∧ Monotone Φ ∧ ConvexOn ℝ univ Φ ∧
        Tendsto (fun t ↦ Φ t / t) atTop atTop ∧
        (∀ i, Integrable (fun x ↦ Φ ‖g i x‖) μ) ∧
        BddAbove (Set.range fun i ↦ ∫ x, Φ ‖g i x‖ ∂μ) := by
  refine ⟨fun hUI ↦ ?_, fun ⟨Φ, _, hnn, _, _, hsup, hint, hbdd⟩ ↦ ?_⟩
  · have heq := (bddAbove_and_isEquiIntegrable_iff_uniformIntegrable.mpr hUI).2
    exact exists_convexOn_superlinear_integrable_family heq
  · have heq := isEquiIntegrable_of_superlinear_integral_le (fun t _ ↦ hnn t) hsup hg hint hbdd
    exact bddAbove_and_isEquiIntegrable_iff_uniformIntegrable.mp
      ⟨heq.bddAbove_of_finiteMeasure, heq⟩

/-- **Exponentially capped de la Vallée–Poussin theorem**: for any single integrable function
`h : α → E`, there exists a nonnegative, monotone, convex, superlinear `Φ : ℝ → ℝ` with
`Φ 0 = 0`, `Integrable (fun x ↦ Φ ‖h x‖) μ`, and `Φ t ≤ 4 * Real.exp (t / 4)` for all
`t ≥ 0`. -/
theorem exists_convexOn_superlinear_integrable_exp_bound
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {h : α → E} (hh : Integrable h μ) :
    ∃ Φ : ℝ → ℝ, Φ 0 = 0 ∧ (∀ t, 0 ≤ Φ t) ∧ Monotone Φ ∧ ConvexOn ℝ univ Φ ∧
      Tendsto (fun t ↦ Φ t / t) atTop atTop ∧
      Integrable (fun x ↦ Φ ‖h x‖) μ ∧
      (∀ t ≥ 0, Φ t ≤ 4 * Real.exp (t / 4)) := by
  let lower : ℕ → ℝ := fun k ↦ 8 * ((k : ℝ) + 1)
  have hlower : ∀ k : ℕ, (k : ℝ) ≤ lower k := fun k ↦ by
    dsimp [lower]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  obtain ⟨Φ, h0, hnn, hmono, hconv, hsup, hint, _, hcap⟩ :=
    exists_convexOn_superlinear_ramp_with_lower (isUIAndTight_const (ι := Unit) hh).equiIntegrable
      lower hlower
  refine ⟨Φ, h0, hnn, hmono, hconv, hsup, hint (), fun t ht ↦ (hcap t ht).trans ?_⟩
  have hsum_eq : ∑' k, max (t - lower k) 0 = ∑ k ∈ Finset.range ⌊t / 8⌋₊, max (t - lower k) 0 := by
    refine tsum_eq_sum fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    have hlt : t / 8 < ((k + 1 : ℕ) : ℝ) := Nat.lt_of_floor_lt (Nat.lt_succ_of_le hk)
    push_cast at hlt
    exact max_eq_right (by dsimp [lower]; linarith)
  rw [hsum_eq]
  have hle_sum : ∑ k ∈ Finset.range ⌊t / 8⌋₊, max (t - lower k) 0 ≤ (⌊t / 8⌋₊ : ℝ) * t := by
    calc ∑ k ∈ Finset.range ⌊t / 8⌋₊, max (t - lower k) 0
        ≤ ∑ _k ∈ Finset.range ⌊t / 8⌋₊, t := by
          refine Finset.sum_le_sum fun k _ ↦ max_le ?_ ht
          exact sub_le_self t (by dsimp [lower]; positivity)
      _ = (⌊t / 8⌋₊ : ℝ) * t := by simp [Finset.sum_const, nsmul_eq_mul]
  have hfloor : (⌊t / 8⌋₊ : ℝ) ≤ t / 8 := Nat.floor_le (by positivity)
  have hexp : (t / 4) ^ 2 / ((2 : ℕ) ! : ℝ) ≤ Real.exp (t / 4) :=
    Real.pow_div_factorial_le_exp (t / 4) (by positivity) 2
  have hfact : ((2 : ℕ) ! : ℝ) = 2 := by norm_num
  rw [hfact] at hexp
  nlinarith

end DeLaValleePoussinRamps

section StretchedExponentialTails

private lemma integrable_exp_neg_mul_abs_rpow {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
    Integrable (fun t : ℝ ↦ Real.exp (-c * |t| ^ γ)) volume := by
  have hcont : Continuous (fun t : ℝ ↦ Real.exp (-c * |t| ^ γ)) :=
    Real.continuous_exp.comp
      (continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hγ.le))
  set m : ℕ := ⌈2 / γ⌉₊ + 1
  have hm_ge : (2 : ℝ) ≤ (m : ℝ) * γ := by
    have hceil : 2 / γ ≤ (⌈2 / γ⌉₊ : ℝ) := Nat.le_ceil (2 / γ)
    have hm1 : (2 / γ : ℝ) ≤ m := hceil.trans (by exact_mod_cast Nat.le_succ _)
    have hmul := mul_le_mul_of_nonneg_right hm1 hγ.le
    rwa [div_mul_cancel₀ _ hγ.ne'] at hmul
  set C : ℝ := max 2 ((m ! : ℝ) / c ^ m * 2)
  refine (integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, neg_mul, Real.exp_neg]
  by_cases ht : |t| ≤ 1
  · have hexp1 : 1 ≤ Real.exp (c * |t| ^ γ) := Real.one_le_exp (by positivity)
    have hinv_exp : (Real.exp (c * |t| ^ γ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hexp1
    have hsq_le : 1 + t ^ 2 ≤ 2 := by
      have : t ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg t]
      linarith
    have hinv_sq : (2 : ℝ)⁻¹ ≤ (1 + t ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) hsq_le
    calc (Real.exp (c * |t| ^ γ))⁻¹
        ≤ 1 := hinv_exp
      _ = 2 * (2 : ℝ)⁻¹ := by norm_num
      _ ≤ 2 * (1 + t ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hinv_sq zero_le_two
      _ ≤ C * (1 + t ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · push Not at ht
    have hpow_exp : (c * |t| ^ γ) ^ m / (m ! : ℝ) ≤ Real.exp (c * |t| ^ γ) :=
      Real.pow_div_factorial_le_exp (c * |t| ^ γ) (by positivity) m
    have hpow_eq : (c * |t| ^ γ) ^ m = c ^ m * |t| ^ (γ * m) := by
      rw [mul_pow, ← Real.rpow_natCast (|t| ^ γ) m, ← Real.rpow_mul (abs_nonneg t)]
    have hrpow_le : |t| ^ (2 : ℝ) ≤ |t| ^ (γ * m) :=
      Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)
    have hsq_eq : |t| ^ (2 : ℝ) = t ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    have hlower : c ^ m * t ^ 2 / (m ! : ℝ) ≤ Real.exp (c * |t| ^ γ) := by
      calc c ^ m * t ^ 2 / (m ! : ℝ)
          = c ^ m * |t| ^ (2 : ℝ) / (m ! : ℝ) := by rw [hsq_eq]
        _ ≤ c ^ m * |t| ^ (γ * m) / (m ! : ℝ) := by gcongr
        _ = (c * |t| ^ γ) ^ m / (m ! : ℝ) := by rw [hpow_eq]
        _ ≤ Real.exp (c * |t| ^ γ) := hpow_exp
    have ht2_pos : 0 < t ^ 2 := sq_pos_iff.mpr (abs_pos.mp (by linarith))
    have hlower_pos : 0 < c ^ m * t ^ 2 / (m ! : ℝ) := by positivity
    have hinv1 : (Real.exp (c * |t| ^ γ))⁻¹ ≤ (m ! : ℝ) / c ^ m * (t ^ 2)⁻¹ := by
      refine (inv_anti₀ hlower_pos hlower).trans_eq ?_
      field_simp
    have hsq2 : 1 + t ^ 2 ≤ 2 * t ^ 2 := by
      have : 1 ≤ t ^ 2 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg t]
      linarith
    have hinv2 : (t ^ 2)⁻¹ ≤ 2 * (1 + t ^ 2)⁻¹ := by
      have h := inv_anti₀ (by positivity : (0 : ℝ) < 1 + t ^ 2) hsq2
      calc (t ^ 2)⁻¹ = 2 * (2 * t ^ 2)⁻¹ := by field_simp [ht2_pos.ne']
        _ ≤ 2 * (1 + t ^ 2)⁻¹ := mul_le_mul_of_nonneg_left h zero_le_two
    calc (Real.exp (c * |t| ^ γ))⁻¹
        ≤ (m ! : ℝ) / c ^ m * (t ^ 2)⁻¹ := hinv1
      _ ≤ (m ! : ℝ) / c ^ m * (2 * (1 + t ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hinv2 (by positivity)
      _ = ((m ! : ℝ) / c ^ m * 2) * (1 + t ^ 2)⁻¹ := by ring
      _ ≤ C * (1 + t ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- On any finite-dimensional real inner product space `E`, `x ↦ Real.exp (-a * ‖x‖ ^ γ)` is
Lebesgue-integrable whenever `a > 0` and `γ > 0`. -/
theorem integrable_exp_neg_rpow_norm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ) :
    Integrable (fun x : E ↦ Real.exp (-a * ‖x‖ ^ γ)) volume := by
  have hcont : Continuous (fun x : E ↦ Real.exp (-a * ‖x‖ ^ γ)) :=
    Real.continuous_exp.comp
      (continuous_const.mul (continuous_norm.rpow_const fun _ ↦ Or.inr hγ.le))
  by_cases hdim : Module.finrank ℝ E = 0
  · have hsub : Subsingleton E := Module.finrank_zero_iff.mp hdim
    have huniv : (Set.univ : Set E) = Metric.closedBall 0 1 := by
      ext x
      simp [Subsingleton.elim x 0]
    have hfin : volume (Set.univ : Set E) < ∞ := by
      rw [huniv]
      exact (isCompact_closedBall (0 : E) 1).measure_lt_top
    have : Fact (volume (Set.univ : Set E) < ∞) := ⟨hfin⟩
    refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (by positivity))
  · have hd_pos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hdim
    set d := Module.finrank ℝ E
    let e := (stdOrthonormalBasis ℝ E).repr.symm
    let mp := e.measurePreserving.comp (PiLp.volume_preserving_toLp (Fin d))
    let emb := e.toHomeomorph.measurableEmbedding.comp
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
    rw [← mp.integrable_comp_emb emb]
    have hprod_int : Integrable
        (fun y : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-(a / d) * |y i| ^ γ)) volume :=
      Integrable.fintype_prod fun (_ : Fin d) ↦
        integrable_exp_neg_mul_abs_rpow (div_pos ha (Nat.cast_pos.mpr hd_pos)) hγ
    have hcomp_cont : Continuous (fun y : Fin d → ℝ ↦
        Real.exp (-a * ‖e (WithLp.toLp 2 y)‖ ^ γ)) :=
      hcont.comp (e.continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin (Module.finrank ℝ E) ↦ ℝ)))
    refine hprod_int.mono' hcomp_cont.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_sum]
    refine Real.exp_le_exp.mpr ?_
    set x : E := e (WithLp.toLp 2 y)
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin d, y i ^ 2 := by
      dsimp only [x, d]
      rw [LinearIsometryEquiv.norm_map, PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs]
    have hcoord_le : ∀ i : Fin d, |y i| ^ γ ≤ ‖x‖ ^ γ := fun i ↦ by
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ hγ.le
      have hsq_le : |y i| ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [sq_abs, hnorm_sq]
        exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (y j)) (Finset.mem_univ i)
      exact abs_le_of_sq_le_sq' hsq_le (norm_nonneg x) |>.2
    have hsum_le : ∑ i : Fin d, |y i| ^ γ ≤ (d : ℝ) * ‖x‖ ^ γ := by
      calc ∑ i : Fin d, |y i| ^ γ
          ≤ ∑ _i : Fin d, ‖x‖ ^ γ := Finset.sum_le_sum fun i _ ↦ hcoord_le i
        _ = (d : ℝ) * ‖x‖ ^ γ := by simp [Finset.sum_const, nsmul_eq_mul]
    have hd_real : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
    calc -a * ‖x‖ ^ γ
        = -(a / d) * ((d : ℝ) * ‖x‖ ^ γ) := by field_simp [hd_real.ne']
      _ ≤ -(a / d) * ∑ i : Fin d, |y i| ^ γ :=
          mul_le_mul_of_nonpos_left hsum_le (neg_nonpos.mpr (div_nonneg ha.le hd_real.le))
      _ = ∑ i : Fin d, -(a / d) * |y i| ^ γ := by rw [Finset.mul_sum]

end StretchedExponentialTails

end MeasureTheory
