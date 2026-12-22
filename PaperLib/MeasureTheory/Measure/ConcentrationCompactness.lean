/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BoundedVariation.Helly.Selection
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Lions Concentration-Compactness Principle for Finite Measures

This module formalizes P.-L. Lions's concentration-compactness principle (`[Lions 1984]`) for
sequences of finite nonnegative Borel measures `ν : ℕ → Measure E` on a pseudometric space `E`
whose total mass converges to a positive limit `L > 0`.

Using the Lévy concentration function
`MeasureTheory.Measure.levyConcentration ν r := ⨆ y : E, (ν (closedBall y r)).toReal` and
Helly's selection theorem (`Monotone.exists_subseq_tendsto_of_mapsTo`), we extract a subsequence `φ`
along which `r ↦ Measure.levyConcentration (ν (φ k)) r` converges pointwise to a monotone
nondecreasing profile `Q : ℝ → ℝ` taking values in `[0, L]`, and establish the three-way trichotomy
for `θ := ⨆ r : ℝ, Q r ∈ [0, L]`:

1. **Compactness** (`θ = L`): there exist centers `x : ℕ → E` such that for every `γ > 0`, there is
   `R > 0` with `∀ k : ℕ, (ν (φ k) univ).toReal - γ ≤ (ν (φ k) (closedBall (x k) R)).toReal`.
2. **Vanishing** (`θ = 0`): for every `R > 0`,
   `Tendsto (fun k ↦ Measure.levyConcentration (ν (φ k)) R) atTop (𝓝 0)`.
3. **Dichotomy** (`0 < θ < L`): for every `γ > 0`, there exist `R > 0` and centers `x : ℕ → E`
   such that for every `R' > R`, the restricted submeasures
   `ν₁ k := (ν (φ k)).restrict (closedBall (x k) R)` and
   `ν₂ k := (ν (φ k)).restrict (ball (x k) R')ᶜ` satisfy `ν₁ k + ν₂ k ≤ ν (φ k)` and
   `limsup (fun k ↦ |θ - (ν₁ k univ).toReal| + |(L - θ) - (ν₂ k univ).toReal|) atTop ≤ γ`.

Concrete examples on `ℝ` realize and separate all three regimes.

## Main declarations

* `MeasureTheory.Measure.levyConcentration`, `MeasureTheory.Measure.levyConcentration_def`: Lévy
  concentration function `⨆ y : E, (ν (closedBall y r)).toReal`.
* `MeasureTheory.Measure.levyConcentration_nonneg`,
  `MeasureTheory.Measure.levyConcentration_le_measure_univ`,
  `MeasureTheory.Measure.levyConcentration_mono`,
  `MeasureTheory.Measure.levyConcentration_of_neg`,
  `MeasureTheory.Measure.levyConcentration_dirac`,
  `MeasureTheory.Measure.tendsto_levyConcentration_atTop`: monotonicity, range bounds, Dirac
  evaluation, and large-radius convergence.
* `MeasureTheory.lions_concentration_compactness_trichotomy`: P.-L. Lions's three-way trichotomy
  on pseudometric spaces.
* `MeasureTheory.eventually_mass_closedBall_ge_of_compactness`: eventual `L - γ` lower bound under
  compactness.

## References

* Roberto de A. Capistrano-Filho, Juan Carlos Muñoz, José R. Quintero, *Traveling-wave solutions
  for a higher-order Boussinesq system: existence and numerical analysis*, arXiv:2502.15106
  (2025) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Bornology Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Lévy Concentration Function -/

namespace Measure

section LevyConcentration

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

/-- **Lévy concentration function** of a finite measure `ν` at radius `r : ℝ`:
`Measure.levyConcentration ν r := ⨆ y : E, (ν (closedBall y r)).toReal`.

This real-valued definition is intended for finite measures (taking values in `[0, ∞)` via
`ENNReal.toReal`, which maps `⊤` to `0`). -/
def levyConcentration (ν : Measure E) (r : ℝ) : ℝ :=
  ⨆ y : E, (ν (closedBall y r)).toReal

/-- Definitional formula for `MeasureTheory.Measure.levyConcentration`. -/
theorem levyConcentration_def (ν : Measure E) (r : ℝ) :
    levyConcentration ν r = ⨆ y : E, (ν (closedBall y r)).toReal := (rfl)

private theorem toReal_closedBall_le_measure_univ (ν : Measure E) [IsFiniteMeasure ν]
    (y : E) (r : ℝ) :
    (ν (closedBall y r)).toReal ≤ (ν univ).toReal :=
  ENNReal.toReal_mono (measure_ne_top ν univ) (measure_mono (subset_univ _))

/-- For a finite measure `ν`, the range `y ↦ (ν (closedBall y r)).toReal` is bounded above by
`(ν univ).toReal`. -/
theorem bddAbove_range_toReal_closedBall (ν : Measure E) [IsFiniteMeasure ν] (r : ℝ) :
    BddAbove (range fun y : E ↦ (ν (closedBall y r)).toReal) :=
  ⟨(ν univ).toReal, forall_mem_range.2 fun y ↦ toReal_closedBall_le_measure_univ ν y r⟩

/-- `levyConcentration ν r` is bounded above by `(ν univ).toReal` for any finite measure `ν`. -/
theorem levyConcentration_le_measure_univ (ν : Measure E) [IsFiniteMeasure ν] (r : ℝ) :
    levyConcentration ν r ≤ (ν univ).toReal := by
  rcases isEmpty_or_nonempty E with _ | _
  · simp [levyConcentration_def, ENNReal.toReal_nonneg]
  · exact ciSup_le fun y ↦ toReal_closedBall_le_measure_univ ν y r

/-- `levyConcentration ν r` is always nonnegative. -/
@[simp]
theorem levyConcentration_nonneg (ν : Measure E) (r : ℝ) : 0 ≤ levyConcentration ν r :=
  Real.iSup_nonneg fun _ ↦ ENNReal.toReal_nonneg

/-- `levyConcentration ν` vanishes for all strictly negative radii `r < 0`. -/
@[simp]
theorem levyConcentration_of_neg (ν : Measure E) {r : ℝ} (hr : r < 0) :
    levyConcentration ν r = 0 := by
  simp only [levyConcentration_def, closedBall_eq_empty.2 hr, measure_empty, ENNReal.toReal_zero,
    Real.iSup_const_zero]

/-- `levyConcentration ν` is monotone nondecreasing in the radius `r` for any finite measure
`ν`. -/
theorem levyConcentration_mono (ν : Measure E) [IsFiniteMeasure ν] :
    Monotone (levyConcentration ν) := by
  intro r₁ r₂ hr
  rcases isEmpty_or_nonempty E with _ | _
  · simp [levyConcentration_def]
  · exact ciSup_mono (bddAbove_range_toReal_closedBall ν r₂) fun y ↦
      ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (closedBall_subset_closedBall hr))

/-- Pointwise bound: `(ν (closedBall y r)).toReal ≤ levyConcentration ν r` for any finite measure
`ν`. -/
theorem toReal_closedBall_le_levyConcentration (ν : Measure E) [IsFiniteMeasure ν]
    (y : E) (r : ℝ) :
    (ν (closedBall y r)).toReal ≤ levyConcentration ν r :=
  le_ciSup (bddAbove_range_toReal_closedBall ν r) y

/-- For any `x : E` and `r ≥ 0`, the Lévy concentration of `Measure.dirac x` at radius `r` is
`1`. -/
theorem levyConcentration_dirac [OpensMeasurableSpace E] (x : E) {r : ℝ} (hr : 0 ≤ r) :
    levyConcentration (dirac x) r = 1 := by
  refine le_antisymm ?_ ?_
  · simpa using levyConcentration_le_measure_univ (dirac x) r
  · have hle := toReal_closedBall_le_levyConcentration (dirac x) x r
    have hmem : x ∈ closedBall x r := mem_closedBall_self hr
    simpa [dirac_apply' _ isClosed_closedBall.measurableSet, hmem] using hle

/-- For every finite measure `ν` on a nonempty pseudometric space,
`levyConcentration ν r → (ν univ).toReal` as `r → ∞`. -/
theorem tendsto_levyConcentration_atTop (ν : Measure E) [IsFiniteMeasure ν] [Nonempty E] :
    Tendsto (levyConcentration ν) atTop (𝓝 (ν univ).toReal) := by
  obtain ⟨y₀⟩ := ‹Nonempty E›
  have hmono : Tendsto (fun n : ℕ ↦ ν (closedBall y₀ (n : ℝ))) atTop
      (𝓝 (ν (⋃ n : ℕ, closedBall y₀ (n : ℝ)))) :=
    tendsto_measure_iUnion_atTop fun n m hnm ↦ closedBall_subset_closedBall (Nat.cast_le.mpr hnm)
  rw [iUnion_closedBall_nat] at hmono
  have hreal : Tendsto (fun n : ℕ ↦ (ν (closedBall y₀ (n : ℝ))).toReal) atTop
      (𝓝 (ν univ).toReal) :=
    (ENNReal.tendsto_toReal (measure_ne_top ν univ)).comp hmono
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (hreal.eventually (Ioi_mem_nhds ha))
    exact eventually_atTop.2 ⟨(N : ℝ), fun r hr ↦
      lt_of_lt_of_le (hN N le_rfl) <|
        (toReal_closedBall_le_levyConcentration ν y₀ N).trans (levyConcentration_mono ν hr)⟩
  · exact eventually_atTop.2 ⟨0, fun r _ ↦ (levyConcentration_le_measure_univ ν r).trans_lt hb⟩

end LevyConcentration

end Measure

/-! ### Lions Concentration-Compactness Trichotomy -/

section Trichotomy

private lemma exists_center_gt_of_lt_levyConcentration {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [Nonempty E] {ν : Measure E} {r c : ℝ}
    (hc : c < Measure.levyConcentration ν r) :
    ∃ y : E, c < (ν (closedBall y r)).toReal :=
  exists_lt_of_lt_ciSup hc

private lemma closedBall_subset_closedBall_of_not_disjoint {E : Type*} [PseudoMetricSpace E]
    {x y : E} {r₁ r₂ : ℝ} (hne : ¬ Disjoint (closedBall x r₁) (closedBall y r₂)) :
    closedBall y r₂ ⊆ closedBall x (r₁ + 2 * r₂) := by
  obtain ⟨w, hwx, hwy⟩ := Set.not_disjoint_iff.mp hne
  intro p hp
  have h1 : dist p y ≤ r₂ := mem_closedBall.mp hp
  have h2 : dist y w ≤ r₂ := by rw [dist_comm]; exact mem_closedBall.mp hwy
  have h3 : dist w x ≤ r₁ := mem_closedBall.mp hwx
  have htri : dist p x ≤ dist p y + (dist y w + dist w x) :=
    (dist_triangle p y x).trans (add_le_add_right (dist_triangle y w x) _)
  exact mem_closedBall.mpr (htri.trans (by linarith))

private lemma not_disjoint_of_measure_add_gt {E : Type*} [MeasurableSpace E]
    {ν : Measure E} [IsFiniteMeasure ν] {A B : Set E} (hB : MeasurableSet B)
    (hgt : (ν univ).toReal < (ν A).toReal + (ν B).toReal) :
    ¬ Disjoint A B := by
  intro hdis
  have hle : ν A + ν B ≤ ν univ := by
    rw [← measure_union hdis hB]
    exact measure_mono (subset_univ _)
  have hreal : (ν A).toReal + (ν B).toReal ≤ (ν univ).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top ν A) (measure_ne_top ν B)]
    exact ENNReal.toReal_mono (measure_ne_top ν univ) hle
  linarith

private lemma tendsto_subseq_levyConcentration {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    {ν : ℕ → Measure E} (hfin : ∀ n, IsFiniteMeasure (ν n)) {L : ℝ}
    (hL : Tendsto (fun n ↦ (ν n univ).toReal) atTop (𝓝 L)) :
    ∃ (φ : ℕ → ℕ) (Q : ℝ → ℝ), StrictMono φ ∧ Monotone Q ∧
      (∀ r, Q r ∈ Icc 0 L) ∧ (∀ r < 0, Q r = 0) ∧
      ∀ r : ℝ, Tendsto (fun k ↦ Measure.levyConcentration (ν (φ k)) r) atTop (𝓝 (Q r)) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ hL)
  have hmaps : ∀ n, MapsTo (Measure.levyConcentration (ν n)) univ (Icc 0 (max C 0)) := fun n r _ ↦
    ⟨Measure.levyConcentration_nonneg _ _, (Measure.levyConcentration_le_measure_univ _ _).trans
      ((le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hC _ (mem_range_self n)).trans
        (le_max_left _ _)))⟩
  obtain ⟨φ, Q, hφ, hQmono, _, hQconv⟩ :=
    Monotone.exists_subseq_tendsto_of_mapsTo (fun n ↦ Measure.levyConcentration_mono (ν n)) hmaps
  refine ⟨φ, Q, hφ, hQmono, fun r ↦ ?_, fun r hr ↦ ?_, hQconv⟩
  · have hlimL : Tendsto (fun k ↦ (ν (φ k) univ).toReal) atTop (𝓝 L) :=
      hL.comp hφ.tendsto_atTop
    exact ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds (hQconv r)
      fun _ ↦ Measure.levyConcentration_nonneg _ _,
      le_of_tendsto_of_tendsto (hQconv r) hlimL
        (Eventually.of_forall fun k ↦ Measure.levyConcentration_le_measure_univ _ _)⟩
  · refine tendsto_nhds_unique (hQconv r) ?_
    simpa only [Measure.levyConcentration_of_neg _ hr] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))

private lemma exists_radius_of_tendsto_measure_univ {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν] (y : E) {c : ℝ}
    (hc : c < (ν univ).toReal) :
    ∃ R > 0, c < (ν (closedBall y R)).toReal := by
  have hmono : Tendsto (fun n : ℕ ↦ ν (closedBall y (n : ℝ))) atTop
      (𝓝 (ν (⋃ n : ℕ, closedBall y (n : ℝ)))) :=
    tendsto_measure_iUnion_atTop fun n m hnm ↦ closedBall_subset_closedBall (Nat.cast_le.mpr hnm)
  rw [iUnion_closedBall_nat] at hmono
  have hreal : Tendsto (fun n : ℕ ↦ (ν (closedBall y (n : ℝ))).toReal) atTop
      (𝓝 (ν univ).toReal) :=
    (ENNReal.tendsto_toReal (measure_ne_top ν univ)).comp hmono
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hreal.eventually (Ioi_mem_nhds hc))
  refine ⟨max (N : ℝ) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  exact (hN N le_rfl).trans_le <| ENNReal.toReal_mono (measure_ne_top ν _)
    (measure_mono (closedBall_subset_closedBall (le_max_left _ _)))

private lemma exists_compactness_centers_and_radii {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [Nonempty E]
    {μ : ℕ → Measure E} (hfin : ∀ k, IsFiniteMeasure (μ k))
    {Q : ℝ → ℝ} {L : ℝ} (hLpos : 0 < L) (hQ_mono : Monotone Q) (hQ_range : ∀ r, Q r ∈ Icc 0 L)
    (hQ_conv : ∀ r, Tendsto (fun k ↦ Measure.levyConcentration (μ k) r) atTop (𝓝 (Q r)))
    (hμ_lim : Tendsto (fun k ↦ (μ k univ).toReal) atTop (𝓝 L))
    (hθ_eq : ⨆ r : ℝ, Q r = L) :
    ∃ x : ℕ → E, ∀ γ > 0, ∃ R > 0, ∀ k : ℕ,
      (μ k univ).toReal - γ ≤ (μ k (closedBall (x k) R)).toReal := by
  classical
  have hQ_bdd : BddAbove (range Q) := ⟨L, forall_mem_range.2 fun r ↦ (hQ_range r).2⟩
  have hstep : ∀ j : ℕ, ∃ (r : ℝ) (K : ℕ), 0 < r ∧ ∀ k ≥ K,
      L - L / 2 ^ (j + 2) < Measure.levyConcentration (μ k) r := by
    intro j
    have hpow : (0 : ℝ) < L / 2 ^ (j + 2) := by positivity
    have hlt : L - L / 2 ^ (j + 2) < ⨆ r : ℝ, Q r := by linarith
    obtain ⟨r₀, hr₀⟩ := exists_lt_of_lt_ciSup hlt
    have hr_pos : 0 < max r₀ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hr_lt : L - L / 2 ^ (j + 2) < Q (max r₀ 1) :=
      hr₀.trans_le (hQ_mono (le_max_left _ _))
    obtain ⟨K, hK⟩ := eventually_atTop.1
      ((hQ_conv (max r₀ 1)).eventually (Ioi_mem_nhds hr_lt))
    exact ⟨max r₀ 1, K, hr_pos, hK⟩
  choose R_raw K_raw hR_raw_pos hgood_raw using hstep
  obtain ⟨K_mass, hK_mass⟩ := eventually_atTop.1
    (hμ_lim.eventually (Iio_mem_nhds (by linarith : L < L + L / 4)))
  let K₀ := max (K_raw 0) K_mass
  have hx_anchor : ∀ k ≥ K₀, ∃ y : E, L - L / 4 < (μ k (closedBall y (R_raw 0))).toReal := by
    intro k hk
    refine exists_center_gt_of_lt_levyConcentration ?_
    have hk0 : K_raw 0 ≤ k := (le_max_left _ _).trans hk
    have hg0 := hgood_raw 0 k hk0
    norm_num at hg0
    exact hg0
  let x : ℕ → E := fun k ↦
    if hk : K₀ ≤ k then (hx_anchor k hk).choose else Classical.arbitrary E
  refine ⟨x, fun γ hγ ↦ ?_⟩
  have hγ2 : 0 < γ / 2 := half_pos hγ
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos hγ2 hLpos) (by norm_num : (1 / 2 : ℝ) < 1)
  have hj' : L / 2 ^ (j + 2) < γ / 2 := by
    have h1 : (1 / 2 : ℝ) ^ (j + 2) ≤ (1 / 2 : ℝ) ^ j :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2 : L * (1 / 2 : ℝ) ^ (j + 2) = L / 2 ^ (j + 2) := by
      rw [one_div, inv_pow, div_eq_mul_inv]
    have h3 : (1 / 2 : ℝ) ^ (j + 2) < γ / 2 / L := lt_of_le_of_lt h1 hj
    have h4 : L * (1 / 2 : ℝ) ^ (j + 2) < γ / 2 := (lt_div_iff₀' hLpos).mp h3
    linarith [h2, h4]
  obtain ⟨K_hi, hK_hi⟩ := eventually_atTop.1
    (hμ_lim.eventually (Iio_mem_nhds (by linarith : L < L + γ / 2)))
  let R₁ := R_raw 0 + 2 * R_raw j
  let K₁ := max (max K₀ (K_raw j)) K_hi
  have htail : ∀ k ≥ K₁, (μ k univ).toReal - γ ≤ (μ k (closedBall (x k) R₁)).toReal := by
    intro k hk
    have hk0 : K₀ ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
    have hkx : x k = (hx_anchor k hk0).choose := dite_eq_left hk0
    have hxa : L - L / 4 < (μ k (closedBall (x k) (R_raw 0))).toReal := by
      rw [hkx]; exact (hx_anchor k hk0).choose_spec
    obtain ⟨y, hy⟩ := exists_center_gt_of_lt_levyConcentration
      (hgood_raw j k ((le_max_right _ _).trans ((le_max_left _ _).trans hk)))
    have hpow4 : L / 2 ^ (j + 2) ≤ L / 4 := by
      refine div_le_div_of_nonneg_left hLpos.le (by positivity) ?_
      have : (2 : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) ^ (j + 2) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hmass : (μ k univ).toReal < L + L / 4 := hK_mass k ((le_max_right _ _).trans hk0)
    have hsum : (μ k univ).toReal <
        (μ k (closedBall (x k) (R_raw 0))).toReal + (μ k (closedBall y (R_raw j))).toReal := by
      linarith
    have hnotdis : ¬ Disjoint (closedBall (x k) (R_raw 0)) (closedBall y (R_raw j)) :=
      not_disjoint_of_measure_add_gt isClosed_closedBall.measurableSet hsum
    have hsub := closedBall_subset_closedBall_of_not_disjoint hnotdis
    have hmono : (μ k (closedBall y (R_raw j))).toReal ≤ (μ k (closedBall (x k) R₁)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    have hmass_hi : (μ k univ).toReal < L + γ / 2 := hK_hi k ((le_max_right _ _).trans hk)
    linarith
  have hfinitely : ∀ k : Fin K₁, ∃ R > 0,
      (μ k.val univ).toReal - γ ≤ (μ k.val (closedBall (x k.val) R)).toReal := by
    intro k
    obtain ⟨R, hRp, hRm⟩ := exists_radius_of_tendsto_measure_univ (μ k.val) (x k.val)
      (sub_lt_self (μ k.val univ).toReal hγ)
    exact ⟨R, hRp, hRm.le⟩
  choose R_fin hR_fin_pos hR_fin using hfinitely
  let S : Finset ℝ := Finset.image R_fin Finset.univ ∪ ({R₁} : Finset ℝ)
  let R := S.sup' ⟨R₁, Finset.mem_union_right _ (Finset.mem_singleton_self R₁)⟩ id
  have hR_ge_R₁ : R₁ ≤ R :=
    Finset.le_sup' id (Finset.mem_union_right _ (Finset.mem_singleton_self R₁))
  have hR_pos : 0 < R := (by linarith [hR_raw_pos 0, hR_raw_pos j] : 0 < R₁).trans_le hR_ge_R₁
  refine ⟨R, hR_pos, fun k ↦ ?_⟩
  rcases lt_or_ge k K₁ with hk_lt | hk_ge
  · have hk_le : R_fin ⟨k, hk_lt⟩ ≤ R := by
      refine Finset.le_sup' id ?_
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem R_fin (Finset.mem_univ _))
    exact (hR_fin ⟨k, hk_lt⟩).trans <|
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (closedBall_subset_closedBall hk_le))
  · exact (htail k hk_ge).trans <|
      ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono (closedBall_subset_closedBall hR_ge_R₁))

private lemma exists_dichotomy_splitting {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [Nonempty E]
    {μ : ℕ → Measure E} (hfin : ∀ k, IsFiniteMeasure (μ k))
    {Q : ℝ → ℝ} {L θ : ℝ} (hQ_mono : Monotone Q)
    (hQ_conv : ∀ r, Tendsto (fun k ↦ Measure.levyConcentration (μ k) r) atTop (𝓝 (Q r)))
    (hμ_lim : Tendsto (fun k ↦ (μ k univ).toReal) atTop (𝓝 L))
    (hθ_eq : ⨆ r : ℝ, Q r = θ) :
    ∀ γ > 0, ∃ R > 0, ∃ x : ℕ → E, ∀ R' > R,
      let ν₁ : ℕ → Measure E := fun k ↦ (μ k).restrict (closedBall (x k) R)
      let ν₂ : ℕ → Measure E := fun k ↦ (μ k).restrict (ball (x k) R')ᶜ
      (∀ k, ν₁ k + ν₂ k ≤ μ k) ∧
      limsup (fun k ↦ |θ - (ν₁ k univ).toReal| + |(L - θ) - (ν₂ k univ).toReal|) atTop ≤ γ := by
  classical
  have hQ_bdd : BddAbove (range Q) := by
    refine ⟨L, forall_mem_range.2 fun r ↦ ?_⟩
    exact le_of_tendsto_of_tendsto (hQ_conv r) hμ_lim
      (Eventually.of_forall fun k ↦ Measure.levyConcentration_le_measure_univ _ _)
  have hQ_le_θ : ∀ r, Q r ≤ θ := fun r ↦ hθ_eq ▸ le_ciSup hQ_bdd r
  intro γ hγ
  let η := γ / 4
  have hη : 0 < η := by positivity
  have hlt : θ - η < ⨆ r : ℝ, Q r := by linarith
  obtain ⟨r₀, hr₀⟩ := exists_lt_of_lt_ciSup hlt
  let R := max r₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hQR : θ - η < Q R := hr₀.trans_le (hQ_mono (le_max_left _ _))
  let x : ℕ → E := fun k ↦
    if hk : θ - η < Measure.levyConcentration (μ k) R then
      (exists_center_gt_of_lt_levyConcentration hk).choose
    else Classical.arbitrary E
  refine ⟨R, hR_pos, x, fun R' hRR' ↦ ?_⟩
  let ν₁ : ℕ → Measure E := fun k ↦ (μ k).restrict (closedBall (x k) R)
  let ν₂ : ℕ → Measure E := fun k ↦ (μ k).restrict (ball (x k) R')ᶜ
  refine ⟨fun k ↦ Measure.le_iff.mpr fun s hs ↦ ?_, ?_⟩
  · rw [add_apply]
    have hdisj : Disjoint (closedBall (x k) R) (ball (x k) R')ᶜ :=
      disjoint_compl_right.mono_left (closedBall_subset_ball hRR')
    have hdisj_s : Disjoint (s ∩ closedBall (x k) R) (s ∩ (ball (x k) R')ᶜ) :=
      (hdisj.mono_left inter_subset_right).mono_right inter_subset_right
    have hm1 : MeasurableSet (s ∩ closedBall (x k) R) := hs.inter isClosed_closedBall.measurableSet
    have hm2 : MeasurableSet (s ∩ (ball (x k) R')ᶜ) := hs.inter isOpen_ball.measurableSet.compl
    rw [Measure.restrict_apply hs, Measure.restrict_apply hs, ← measure_union hdisj_s hm2]
    exact measure_mono (Set.union_subset inter_subset_left inter_subset_left)
  · have hev_QR : ∀ᶠ k in atTop, θ - η < Measure.levyConcentration (μ k) R :=
      (hQ_conv R).eventually (Ioi_mem_nhds hQR)
    have hev_QR' : ∀ᶠ k in atTop, Measure.levyConcentration (μ k) R' < θ + η / 2 :=
      (hQ_conv R').eventually (Iio_mem_nhds (by linarith [hQ_le_θ R']))
    have hev_L_hi : ∀ᶠ k in atTop, (μ k univ).toReal < L + η / 2 :=
      hμ_lim.eventually (Iio_mem_nhds (by linarith))
    have hev_L_lo : ∀ᶠ k in atTop, L - η / 2 < (μ k univ).toReal :=
      hμ_lim.eventually (Ioi_mem_nhds (by linarith))
    refine limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun k ↦ by positivity) ?_
    filter_upwards [hev_QR, hev_QR', hev_L_hi, hev_L_lo] with k hkQR hkQR' hkLhi hkLlo
    have hν₁_gt : θ - η < (μ k (closedBall (x k) R)).toReal := by
      have hkx : x k = (exists_center_gt_of_lt_levyConcentration hkQR).choose := dite_eq_left hkQR
      rw [hkx]
      exact (exists_center_gt_of_lt_levyConcentration hkQR).choose_spec
    have hν₁_le : (μ k (closedBall (x k) R)).toReal < θ + η / 2 :=
      (ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono (closedBall_subset_closedBall hRR'.le))).trans_lt
        ((Measure.toReal_closedBall_le_levyConcentration (μ k) (x k) R').trans_lt hkQR')
    have hν₁_eq : (ν₁ k univ).toReal = (μ k (closedBall (x k) R)).toReal := by
      simp [ν₁]
    have hball_le : (μ k (ball (x k) R')).toReal ≤ Measure.levyConcentration (μ k) R' :=
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ball_subset_closedBall)).trans
        (Measure.toReal_closedBall_le_levyConcentration (μ k) (x k) R')
    have hball_ge : (μ k (closedBall (x k) R)).toReal ≤ (μ k (ball (x k) R')).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (closedBall_subset_ball hRR'))
    have hsplit_univ : (μ k (ball (x k) R')).toReal + (μ k (ball (x k) R')ᶜ).toReal =
        (μ k univ).toReal := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      congr 1
      have hdisj : Disjoint (ball (x k) R') (ball (x k) R')ᶜ := disjoint_compl_right
      rw [← measure_union hdisj isOpen_ball.measurableSet.compl, Set.union_compl_self]
    have hν₂_eq : (ν₂ k univ).toReal = (μ k (ball (x k) R')ᶜ).toReal := by
      simp [ν₂]
    have habs1 : |θ - (ν₁ k univ).toReal| ≤ η := abs_le.2 ⟨by linarith, by linarith⟩
    have habs2 : |(L - θ) - (ν₂ k univ).toReal| ≤ 2 * η := abs_le.2 ⟨by linarith, by linarith⟩
    change |θ - (ν₁ k univ).toReal| + |(L - θ) - (ν₂ k univ).toReal| ≤ γ
    linarith [show 3 * η ≤ γ by dsimp only [η]; linarith]

/-- **Lions concentration-compactness trichotomy**: for any sequence of finite nonnegative Borel
measures `ν : ℕ → Measure E` on a nonempty pseudometric space with `(ν n univ).toReal → L > 0`,
there exists a strictly increasing subsequence `φ : ℕ → ℕ` satisfying Compactness, Vanishing, or
Dichotomy. -/
theorem lions_concentration_compactness_trichotomy {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [Nonempty E]
    {ν : ℕ → Measure E} (hfin : ∀ n, IsFiniteMeasure (ν n))
    {L : ℝ} (hLpos : 0 < L) (hL : Tendsto (fun n ↦ (ν n univ).toReal) atTop (𝓝 L)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ x : ℕ → E, ∀ γ > 0, ∃ R > 0, ∀ k : ℕ,
          (ν (φ k) univ).toReal - γ ≤ (ν (φ k) (closedBall (x k) R)).toReal) ∨
        (∀ R > 0, Tendsto (fun k ↦ Measure.levyConcentration (ν (φ k)) R) atTop (𝓝 0)) ∨
        (∃ θ ∈ Ioo 0 L, ∀ γ > 0, ∃ R > 0, ∃ x : ℕ → E, ∀ R' > R,
          let ν₁ : ℕ → Measure E := fun k ↦ (ν (φ k)).restrict (closedBall (x k) R)
          let ν₂ : ℕ → Measure E := fun k ↦ (ν (φ k)).restrict (ball (x k) R')ᶜ
          (∀ k, ν₁ k + ν₂ k ≤ ν (φ k)) ∧
          limsup (fun k ↦ |θ - (ν₁ k univ).toReal| + |(L - θ) - (ν₂ k univ).toReal|)
            atTop ≤ γ)) := by
  obtain ⟨φ, Q, hφ, hQ_mono, hQ_range, _, hQ_conv⟩ := tendsto_subseq_levyConcentration hfin hL
  let μ : ℕ → Measure E := fun k ↦ ν (φ k)
  have hμ_lim : Tendsto (fun k ↦ (μ k univ).toReal) atTop (𝓝 L) := hL.comp hφ.tendsto_atTop
  have hQ_bdd : BddAbove (range Q) := ⟨L, forall_mem_range.2 fun r ↦ (hQ_range r).2⟩
  let θ : ℝ := ⨆ r : ℝ, Q r
  have hQ_le_θ : ∀ r : ℝ, Q r ≤ θ := fun r ↦ le_ciSup hQ_bdd r
  have hθ_ge : 0 ≤ θ := (hQ_range 0).1.trans (hQ_le_θ 0)
  have hθ_le : θ ≤ L := ciSup_le fun r ↦ (hQ_range r).2
  refine ⟨φ, hφ, ?_⟩
  rcases eq_or_lt_of_le hθ_ge with hθ0 | hθ_pos
  · right; left
    intro R _
    have hQR0 : Q R = 0 := le_antisymm (hθ0 ▸ hQ_le_θ R) (hQ_range R).1
    simpa only [hQR0] using hQ_conv R
  · rcases eq_or_lt_of_le hθ_le with hθL | hθ_lt
    · left
      exact exists_compactness_centers_and_radii (fun k ↦ hfin (φ k)) hLpos hQ_mono hQ_range
        hQ_conv hμ_lim hθL
    · right; right
      exact ⟨θ, ⟨hθ_pos, hθ_lt⟩,
        exists_dichotomy_splitting (fun k ↦ hfin (φ k)) hQ_mono hQ_conv hμ_lim rfl⟩

/-- Eventual `L - γ` mass capture inside `closedBall (x k) R` under the compactness alternative
whenever total masses converge to `L`. -/
theorem eventually_mass_closedBall_ge_of_compactness {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] {μ : ℕ → Measure E} {L : ℝ}
    (hL : Tendsto (fun k ↦ (μ k univ).toReal) atTop (𝓝 L)) {x : ℕ → E}
    (hcomp : ∀ γ > 0, ∃ R > 0, ∀ k : ℕ,
      (μ k univ).toReal - γ ≤ (μ k (closedBall (x k) R)).toReal)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ R > 0, ∀ᶠ k in atTop, L - γ ≤ (μ k (closedBall (x k) R)).toReal := by
  obtain ⟨R, hR, hcap⟩ := hcomp (γ / 2) (half_pos hγ)
  refine ⟨R, hR, ?_⟩
  filter_upwards [hL.eventually (Ioi_mem_nhds (by linarith : L - γ / 2 < L))] with k hk
  linarith [hcap k]

end Trichotomy

/-! ### Regime Examples on `ℝ` -/

section Examples

-- Compactness on `ℝ`: `ν n = δ_n` has unit total mass and satisfies compactness
-- with centers `x k = k` and radius `R = 1`, while failing vanishing (`Q_{δ_n}(1) = 1`).
example :
    let ν : ℕ → Measure ℝ := fun n ↦ Measure.dirac (n : ℝ)
    (∀ n, IsFiniteMeasure (ν n)) ∧
      Tendsto (fun n ↦ (ν n univ).toReal) atTop (𝓝 1) ∧
      (∃ x : ℕ → ℝ, ∀ γ > 0, ∃ R > 0, ∀ k : ℕ,
        (ν k univ).toReal - γ ≤ (ν k (closedBall (x k) R)).toReal) ∧
      ¬ (∀ R > 0, Tendsto (fun n ↦ Measure.levyConcentration (ν n) R) atTop (𝓝 0)) := by
  intro ν
  refine ⟨fun n ↦ inferInstance, ?_, ?_, ?_⟩
  · simp [ν]
  · refine ⟨fun k ↦ (k : ℝ), fun γ hγ ↦ ⟨1, zero_lt_one, fun k ↦ ?_⟩⟩
    have hmem : (k : ℝ) ∈ closedBall (k : ℝ) 1 := mem_closedBall_self zero_le_one
    simp [ν, Measure.dirac_apply' _ isClosed_closedBall.measurableSet, hmem]
    linarith
  · intro hvan
    have hlim := hvan 1 zero_lt_one
    have hconst : ∀ n : ℕ, Measure.levyConcentration (ν n) 1 = 1 := fun n ↦
      Measure.levyConcentration_dirac (n : ℝ) zero_le_one
    simp only [hconst] at hlim
    have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    exact one_ne_zero (tendsto_nhds_unique h1 hlim)

-- Vanishing on `ℝ`: the spreading uniform box measures
-- `ν n = (n + 1)⁻¹ • volume.restrict [0, n + 1]` have unit total mass and satisfy vanishing
-- for every `R > 0`.
example :
    let ν : ℕ → Measure ℝ :=
      fun n ↦ ENNReal.ofReal ((n : ℝ) + 1)⁻¹ • volume.restrict (Icc 0 ((n : ℝ) + 1))
    (∀ n, IsFiniteMeasure (ν n)) ∧
      (∀ n, (ν n univ).toReal = 1) ∧
      (∀ R > 0, Tendsto (fun n ↦ Measure.levyConcentration (ν n) R) atTop (𝓝 0)) := by
  intro ν
  have huniv : ∀ n : ℕ, ν n univ = 1 := fun n ↦ by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simp only [ν, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc,
      sub_zero, ← ENNReal.ofReal_mul (inv_nonneg.2 hn.le), inv_mul_cancel₀ hn.ne',
      ENNReal.ofReal_one]
  refine ⟨fun n ↦ ⟨by simp [huniv n]⟩, fun n ↦ by simp [huniv n], fun R hR ↦ ?_⟩
  have hle : ∀ n : ℕ, Measure.levyConcentration (ν n) R ≤ 2 * R / ((n : ℝ) + 1) := fun n ↦ by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine ciSup_le fun y ↦ ?_
    have hball : volume (closedBall y R) = ENNReal.ofReal (2 * R) := by
      rw [Real.closedBall_eq_Icc, Real.volume_Icc]
      ring_nf
    have hsub : ν n (closedBall y R) ≤
        ENNReal.ofReal ((n : ℝ) + 1)⁻¹ * volume (closedBall y R) := by
      simp only [ν, smul_apply, smul_eq_mul,
        Measure.restrict_apply isClosed_closedBall.measurableSet]
      exact mul_le_mul_of_nonneg_left (measure_mono inter_subset_left) zero_le
    rw [hball, ← ENNReal.ofReal_mul (inv_nonneg.2 hn.le)] at hsub
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsub
    rw [ENNReal.toReal_ofReal (by positivity), inv_mul_eq_div] at htoReal
    exact htoReal
  have hzero : Tendsto (fun n : ℕ ↦ 2 * R / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := 2 * R)).mul
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [mul_zero, mul_one_div] using h
  exact squeeze_zero (fun n ↦ Measure.levyConcentration_nonneg _ _) hle hzero

-- Dichotomy on `ℝ`: `ν n = (1/2) δ_0 + (1/2) δ_{n+10}` has unit mass and realizes
-- dichotomy with `θ = 1 / 2`, centers `x k = 0`, radius `R = 1`, and exact limiting split masses
-- `1 / 2` and `1 / 2`.
example :
    let ν : ℕ → Measure ℝ := fun n ↦
      ENNReal.ofReal (1 / 2) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal (1 / 2) • Measure.dirac ((n : ℝ) + 10)
    (∀ n, IsFiniteMeasure (ν n)) ∧
      (∀ n, (ν n univ).toReal = 1) ∧
      ∀ R' > (1 : ℝ),
        let ν₁ : ℕ → Measure ℝ := fun n ↦ (ν n).restrict (closedBall (0 : ℝ) 1)
        let ν₂ : ℕ → Measure ℝ := fun n ↦ (ν n).restrict (ball (0 : ℝ) R')ᶜ
        (∀ n, ν₁ n + ν₂ n ≤ ν n) ∧
        Tendsto (fun n ↦ |1 / 2 - (ν₁ n univ).toReal| + |1 / 2 - (ν₂ n univ).toReal|)
          atTop (𝓝 0) := by
  intro ν
  have huniv : ∀ n : ℕ, ν n univ = 1 := fun n ↦ by
    simp only [ν, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  refine ⟨fun n ↦ ⟨by simp [huniv n]⟩, fun n ↦ by simp [huniv n], fun R' hR' ↦ ?_⟩
  intro ν₁ ν₂
  refine ⟨fun n ↦ Measure.le_iff.mpr fun s hs ↦ ?_, ?_⟩
  · rw [add_apply]
    have hdisj : Disjoint (closedBall (0 : ℝ) 1) (ball (0 : ℝ) R')ᶜ :=
      disjoint_compl_right.mono_left (closedBall_subset_ball hR')
    have hdisj_s : Disjoint (s ∩ closedBall (0 : ℝ) 1) (s ∩ (ball (0 : ℝ) R')ᶜ) :=
      (hdisj.mono_left inter_subset_right).mono_right inter_subset_right
    have hm2 : MeasurableSet (s ∩ (ball (0 : ℝ) R')ᶜ) := hs.inter isOpen_ball.measurableSet.compl
    rw [Measure.restrict_apply hs, Measure.restrict_apply hs, ← measure_union hdisj_s hm2]
    exact measure_mono (Set.union_subset inter_subset_left inter_subset_left)
  · obtain ⟨N, hN⟩ := exists_nat_gt R'
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have hR'n : R' < (n : ℝ) + 10 := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
      linarith
    have h0_cb : (0 : ℝ) ∈ closedBall (0 : ℝ) 1 := mem_closedBall_self zero_le_one
    have hn_not_cb : (n : ℝ) + 10 ∉ closedBall (0 : ℝ) 1 := by
      simp only [mem_closedBall, Real.dist_eq, sub_zero, not_le]
      have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hpos : 1 < (n : ℝ) + 10 := by linarith
      simpa only [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ) + 10)] using hpos
    have h0_not_compl : (0 : ℝ) ∉ (ball (0 : ℝ) R')ᶜ := by
      simp only [mem_compl_iff, mem_ball, dist_self, not_not]
      linarith
    have hn_compl : (n : ℝ) + 10 ∈ (ball (0 : ℝ) R')ᶜ := by
      have hnn : 0 ≤ (n : ℝ) + 10 := by positivity
      simp only [mem_compl_iff, mem_ball, Real.dist_eq, sub_zero, not_lt, abs_of_nonneg hnn]
      exact hR'n.le
    have h1 : (ν₁ n univ).toReal = 1 / 2 := by
      simp [ν₁, ν, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ isClosed_closedBall.measurableSet, h0_cb, hn_not_cb]
    have h2 : (ν₂ n univ).toReal = 1 / 2 := by
      simp [ν₂, ν, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ isOpen_ball.measurableSet.compl, h0_not_compl, hn_compl]
    rw [h1, h2]
    norm_num

end Examples

end MeasureTheory
