module

public import PaperLib.Dynamics.Semigroup.HausdorffSemidistance
public import PaperLib.Topology.MetricSpace.AlmostHomogeneous
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.MeasureTheory.Constructions.MeasurableSelection
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Random Dynamical Systems, Castaing Selectors, and Random Pullback Attractors

Two-parametric random dynamical systems on complete separable metric spaces (Polish spaces) and
unique existence of $\mathcal{D}(X)$-pullback attractors for inclusion-closed universes:

1. **Kolmogorov $\varepsilon$-entropy (`PaperLib.Metric`)**: `PaperLib.Metric.epsilonCoverNumber`,
   `PaperLib.Metric.kolmogorovEpsilonEntropy`, monotonicity/antitonicity, singleton evaluation,
   covering bounds, and an exact bridge to `Metric.openCoveringNumber`.
2. **Parametric flows and random sets (`PaperLib.Dynamics`)**: `PaperLib.Dynamics.IsParametricFlow`,
   `PaperLib.Dynamics.IsMeasurableParametricFlow`, `PaperLib.Dynamics.IsMeasurableRandomSet`,
   `PaperLib.Dynamics.IsNullMeasurableRandomSet`, and Castaing's measurable dense-selector theorem
   (`PaperLib.Dynamics.exists_measurable_castaing_selectors`,
   `PaperLib.Dynamics.exists_nullMeasurable_castaing_selectors`).
3. **Continuous cocycles and pullback attractors**: `PaperLib.Dynamics.IsContinuousCocycle`,
   `PaperLib.Dynamics.IsNonemptyFamily`, `PaperLib.Dynamics.IsInclusionClosed`,
   `PaperLib.Dynamics.IsPullbackAbsorbing`, `PaperLib.Dynamics.IsPullbackAsymptoticallyCompact`,
   `PaperLib.Dynamics.IsPullbackAttractor`, `PaperLib.Dynamics.pullbackRandomOmegaLimit`, and
   `PaperLib.Dynamics.existsUnique_isPullbackAttractor`.
4. **Non-vacuity and sharpness witnesses**: exponential contraction cocycle on $\mathbb{R}$,
   inclusion-closure sharpness counterexample
   (`PaperLib.Dynamics.not_exists_isPullbackAttractor_of_not_isInclusionClosed`), and forced
   shift cocycle on $(\mathbb{R}, \mathrm{volume})$.

## Main declarations

- `PaperLib.Metric.epsilonCoverNumber`, `PaperLib.Metric.kolmogorovEpsilonEntropy`,
  `PaperLib.Metric.one_le_epsilonCoverNumber`, `PaperLib.Metric.epsilonCoverNumber_le_of_cover`,
  `PaperLib.Metric.kolmogorovEpsilonEntropy_le_of_cover`,
  `PaperLib.Metric.kolmogorovEpsilonEntropy_mono_set`,
  `PaperLib.Metric.kolmogorovEpsilonEntropy_anti_radius`,
  `PaperLib.Metric.kolmogorovEpsilonEntropy_singleton`,
  `PaperLib.Metric.epsilonCoverNumber_eq_max_openCoveringNumber_one`,
  `PaperLib.Metric.epsilonCoverNumber_eq_openCoveringNumber`,
  `PaperLib.Metric.kolmogorovEpsilonEntropy_eq_log_openCoveringNumber`.
- `PaperLib.Dynamics.IsParametricFlow`, `PaperLib.Dynamics.IsMeasurableParametricFlow`,
  `PaperLib.Dynamics.IsMeasurableRandomSet`, `PaperLib.Dynamics.IsNullMeasurableRandomSet`,
  `PaperLib.Dynamics.isNullMeasurableRandomSet_iff_measurable_completion`,
  `PaperLib.Dynamics.exists_measurable_castaing_selectors`,
  `PaperLib.Dynamics.exists_nullMeasurable_castaing_selectors`.
- `PaperLib.Dynamics.IsContinuousCocycle`, `PaperLib.Dynamics.IsNonemptyFamily`,
  `PaperLib.Dynamics.IsInclusionClosed`, `PaperLib.Dynamics.IsPullbackAbsorbing`,
  `PaperLib.Dynamics.IsPullbackAsymptoticallyCompact`, `PaperLib.Dynamics.IsPullbackAttractor`,
  `PaperLib.Dynamics.isPullbackAttractor_iff_hausdorffSemidist`,
  `PaperLib.Dynamics.pullbackRandomOmegaLimit`,
  `PaperLib.Dynamics.IsPullbackAttractor.eq_of_isPullbackAttractor`,
  `PaperLib.Dynamics.isPullbackAttractor_pullbackRandomOmegaLimit`,
  `PaperLib.Dynamics.existsUnique_isPullbackAttractor`.
- `PaperLib.Dynamics.expContractionCocycle`, `PaperLib.Dynamics.boundedNonemptyFamilySet`,
  `PaperLib.Dynamics.isPullbackAttractor_expContractionCocycle_singleton_zero`,
  `PaperLib.Dynamics.existsUnique_isPullbackAttractor_expContractionCocycle`,
  `PaperLib.Dynamics.not_exists_isPullbackAttractor_of_not_isInclusionClosed`,
  `PaperLib.Dynamics.forcedShiftCocycle`,
  `PaperLib.Dynamics.existsUnique_isPullbackAttractor_forcedShiftCocycle`.

## References

* Anhui Gu, Yangrong Li, *Sufficient Criteria for Existence of Pullback Attractors for
  Stochastic Lattice Dynamical Systems with Deterministic Non-autonomous Terms*, arXiv:1404.0488
  (2014) (source licensed under CC BY 3.0).
-/

public section

section MetricScope

open Metric (ball mem_ball mem_ball_self ball_subset_ball totallyBounded_iff
  openCoveringNumber openCoveringNumber_le_card_of_cover
  exists_finset_ball_cover_of_openCoveringNumber_lt_top
  exists_finset_ball_cover_of_openCoveringNumber_le)

namespace PaperLib.Metric

/-! ### Kolmogorov $\varepsilon$-entropy and covering number bridge -/

section KolmogorovEpsilonEntropy

open Set
open scoped ENNReal

variable {E : Type*} [PseudoMetricSpace E]

/-- Minimal number `n ≥ 1` of open `ε`-balls covering `Y ⊆ E` (`⊤` when no finite cover exists). -/
@[expose] noncomputable def epsilonCoverNumber (ε : ℝ) (Y : Set E) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : 1 ≤ n ∧ ∃ c : Fin n → E, Y ⊆ ⋃ i, ball (c i) ε), (n : ℕ∞)

lemma epsilonCoverNumber_def (ε : ℝ) (Y : Set E) : epsilonCoverNumber ε Y =
    ⨅ (n : ℕ) (_ : 1 ≤ n ∧ ∃ c : Fin n → E, Y ⊆ ⋃ i, ball (c i) ε), (n : ℕ∞) := rfl

/-- Kolmogorov $\varepsilon$-entropy $\log N_\varepsilon(Y)$ of `Y ⊆ E` valued in `ℝ≥0∞`. -/
@[expose] noncomputable def kolmogorovEpsilonEntropy (ε : ℝ) (Y : Set E) : ℝ≥0∞ :=
  if epsilonCoverNumber ε Y = ⊤ then ⊤
  else ENNReal.ofReal (Real.log ((epsilonCoverNumber ε Y).toNat : ℝ))

lemma kolmogorovEpsilonEntropy_def (ε : ℝ) (Y : Set E) : kolmogorovEpsilonEntropy ε Y =
    if epsilonCoverNumber ε Y = ⊤ then ⊤
    else ENNReal.ofReal (Real.log ((epsilonCoverNumber ε Y).toNat : ℝ)) := rfl

/-- Every `PaperLib.Metric.epsilonCoverNumber ε Y` is at least `1` in `ℕ∞`. -/
theorem one_le_epsilonCoverNumber (ε : ℝ) (Y : Set E) : 1 ≤ epsilonCoverNumber ε Y :=
  le_iInf₂ fun _ hn ↦ by exact_mod_cast hn.1

/-- An explicit finite cover of `Y` by `n ≥ 1` open `ε`-balls bounds `epsilonCoverNumber ε Y`. -/
theorem epsilonCoverNumber_le_of_cover {ε : ℝ} {Y : Set E} {n : ℕ} (hn : 1 ≤ n)
    {c : Fin n → E} (hcov : Y ⊆ ⋃ i, ball (c i) ε) : epsilonCoverNumber ε Y ≤ n :=
  iInf₂_le n ⟨hn, c, hcov⟩

private lemma kolmogorovEpsilonEntropy_le_of_epsilonCoverNumber_le_nat {ε : ℝ} {Y : Set E}
    {n : ℕ} (h : epsilonCoverNumber ε Y ≤ n) :
    kolmogorovEpsilonEntropy ε Y ≤ ENNReal.ofReal (Real.log n) := by
  have hne : epsilonCoverNumber ε Y ≠ ⊤ := (lt_of_le_of_lt h (ENat.natCast_lt_top n)).ne
  simp only [kolmogorovEpsilonEntropy_def, hne, ↓reduceIte]
  have hcoe : ((epsilonCoverNumber ε Y).toNat : ℕ∞) = epsilonCoverNumber ε Y :=
    ENat.natCast_toNat hne
  have h1 : 1 ≤ (epsilonCoverNumber ε Y).toNat := by
    exact_mod_cast hcoe.symm ▸ one_le_epsilonCoverNumber ε Y
  have hle : (epsilonCoverNumber ε Y).toNat ≤ n := by exact_mod_cast hcoe.symm ▸ h
  exact ENNReal.ofReal_le_ofReal (Real.log_le_log (Nat.cast_pos.mpr h1) (Nat.cast_le.mpr hle))

private lemma kolmogorovEpsilonEntropy_le_of_epsilonCoverNumber_le {ε₁ ε₂ : ℝ} {Y₁ Y₂ : Set E}
    (h : epsilonCoverNumber ε₁ Y₁ ≤ epsilonCoverNumber ε₂ Y₂) :
    kolmogorovEpsilonEntropy ε₁ Y₁ ≤ kolmogorovEpsilonEntropy ε₂ Y₂ := by
  rcases eq_or_ne (epsilonCoverNumber ε₂ Y₂) ⊤ with htop | hne
  · simp [kolmogorovEpsilonEntropy_def, htop]
  · have hcoe : ((epsilonCoverNumber ε₂ Y₂).toNat : ℕ∞) = epsilonCoverNumber ε₂ Y₂ :=
      ENat.natCast_toNat hne
    simpa [kolmogorovEpsilonEntropy_def, hne] using
      kolmogorovEpsilonEntropy_le_of_epsilonCoverNumber_le_nat (hcoe.symm ▸ h)

/-- An explicit finite cover of `Y` by `n ≥ 1` open `ε`-balls bounds `kolmogorovEpsilonEntropy`. -/
theorem kolmogorovEpsilonEntropy_le_of_cover {ε : ℝ} {Y : Set E} {n : ℕ} (hn : 1 ≤ n)
    {c : Fin n → E} (hcov : Y ⊆ ⋃ i, ball (c i) ε) :
    kolmogorovEpsilonEntropy ε Y ≤ ENNReal.ofReal (Real.log n) :=
  kolmogorovEpsilonEntropy_le_of_epsilonCoverNumber_le_nat (epsilonCoverNumber_le_of_cover hn hcov)

lemma epsilonCoverNumber_mono_set {ε : ℝ} {Y Z : Set E} (hYZ : Y ⊆ Z) :
    epsilonCoverNumber ε Y ≤ epsilonCoverNumber ε Z :=
  le_iInf₂ fun _ ⟨hn, _, hcov⟩ ↦ epsilonCoverNumber_le_of_cover hn (hYZ.trans hcov)

lemma epsilonCoverNumber_anti_radius {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (Y : Set E) :
    epsilonCoverNumber ε₂ Y ≤ epsilonCoverNumber ε₁ Y :=
  le_iInf₂ fun _ ⟨hn, _, hcov⟩ ↦ epsilonCoverNumber_le_of_cover hn
    (hcov.trans (iUnion_mono fun _ ↦ ball_subset_ball hε))

/-- Set monotonicity of `PaperLib.Metric.kolmogorovEpsilonEntropy`. -/
theorem kolmogorovEpsilonEntropy_mono_set {ε : ℝ} {Y Z : Set E} (hYZ : Y ⊆ Z) :
    kolmogorovEpsilonEntropy ε Y ≤ kolmogorovEpsilonEntropy ε Z :=
  kolmogorovEpsilonEntropy_le_of_epsilonCoverNumber_le (epsilonCoverNumber_mono_set hYZ)

/-- Radius antitonicity of `PaperLib.Metric.kolmogorovEpsilonEntropy`. -/
theorem kolmogorovEpsilonEntropy_anti_radius {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (Y : Set E) :
    kolmogorovEpsilonEntropy ε₂ Y ≤ kolmogorovEpsilonEntropy ε₁ Y :=
  kolmogorovEpsilonEntropy_le_of_epsilonCoverNumber_le (epsilonCoverNumber_anti_radius hε Y)

@[simp, grind =] lemma epsilonCoverNumber_empty [Nonempty E] (ε : ℝ) :
    epsilonCoverNumber ε (∅ : Set E) = 1 :=
  le_antisymm (epsilonCoverNumber_le_of_cover (c := fun _ : Fin 1 ↦ Classical.arbitrary E)
    le_rfl (empty_subset _)) (one_le_epsilonCoverNumber ε ∅)

@[simp, grind =] lemma kolmogorovEpsilonEntropy_empty [Nonempty E] (ε : ℝ) :
    kolmogorovEpsilonEntropy ε (∅ : Set E) = 0 := by simp [kolmogorovEpsilonEntropy_def]

@[simp, grind =] lemma epsilonCoverNumber_singleton {ε : ℝ} (hε : 0 < ε) (x : E) :
    epsilonCoverNumber ε ({x} : Set E) = 1 :=
  le_antisymm (epsilonCoverNumber_le_of_cover (c := fun _ : Fin 1 ↦ x) le_rfl
    (singleton_subset_iff.mpr (mem_iUnion.mpr ⟨0, mem_ball_self hε⟩)))
    (one_le_epsilonCoverNumber ε {x})

/-- For `0 < ε`, every singleton `{x}` has Kolmogorov $\varepsilon$-entropy `0`. -/
@[simp, grind =] theorem kolmogorovEpsilonEntropy_singleton {ε : ℝ} (hε : 0 < ε) (x : E) :
    kolmogorovEpsilonEntropy ε ({x} : Set E) = 0 := by
  simp [kolmogorovEpsilonEntropy_def, epsilonCoverNumber_singleton hε]

@[simp, grind =] lemma epsilonCoverNumber_nonpos {ε : ℝ} (hε : ε ≤ 0) {Y : Set E}
    (hY : Y.Nonempty) : epsilonCoverNumber ε Y = ⊤ := by
  rw [eq_top_iff]; refine le_iInf₂ fun n ⟨_, c, hcov⟩ ↦ ?_
  rcases hY with ⟨y, hy⟩; rcases mem_iUnion.mp (hcov hy) with ⟨i, hi⟩
  exact absurd ((mem_ball.mp hi).trans_le hε) dist_nonneg.not_gt

@[simp, grind =] lemma kolmogorovEpsilonEntropy_nonpos {ε : ℝ} (hε : ε ≤ 0) {Y : Set E}
    (hY : Y.Nonempty) : kolmogorovEpsilonEntropy ε Y = ⊤ := by
  simp [kolmogorovEpsilonEntropy_def, epsilonCoverNumber_nonpos hε hY]

private lemma openCoveringNumber_le_epsilonCoverNumber (ε : ℝ) (Y : Set E) :
    openCoveringNumber Y ε ≤ epsilonCoverNumber ε Y := by
  classical
  refine le_iInf₂ fun n ⟨_, c, hcov⟩ ↦ ?_
  let s : Finset E := Finset.image c Finset.univ
  have hcov_s : Y ⊆ ⋃ x ∈ s, ball x ε := hcov.trans (iUnion_subset fun i y hy ↦
    mem_iUnion₂.mpr ⟨c i, Finset.mem_image_of_mem c (Finset.mem_univ i), hy⟩)
  exact (openCoveringNumber_le_card_of_cover hcov_s).trans
    (by exact_mod_cast (Finset.card_image_le).trans_eq (Finset.card_fin n))

/-- Bridge to `Metric.openCoveringNumber`:
`epsilonCoverNumber ε Y = max (openCoveringNumber Y ε) 1`. -/
theorem epsilonCoverNumber_eq_max_openCoveringNumber_one [Nonempty E] (ε : ℝ) (Y : Set E) :
    epsilonCoverNumber ε Y = max (openCoveringNumber Y ε) 1 := by
  classical
  refine le_antisymm ?_
    (max_le (openCoveringNumber_le_epsilonCoverNumber ε Y) (one_le_epsilonCoverNumber ε Y))
  rcases eq_or_ne (openCoveringNumber Y ε) ⊤ with htop | hne
  · simp [htop]
  · obtain ⟨s, hs_card, hs_cov⟩ :=
      exists_finset_ball_cover_of_openCoveringNumber_lt_top (lt_top_iff_ne_top.mpr hne)
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · have hY_empty : Y = ∅ := subset_empty_iff.mp (by simpa using hs_cov)
      rw [hY_empty, epsilonCoverNumber_empty]; exact le_max_right _ _
    · have h1 : 1 ≤ Fintype.card s := by rw [Fintype.card_coe]; exact Finset.card_pos.mpr hs_ne
      let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
      have hcov_c : Y ⊆ ⋃ i, ball (e i : E) ε := hs_cov.trans (iUnion₂_subset fun x hx y hy ↦
        mem_iUnion.mpr ⟨e.symm ⟨x, hx⟩, by simpa using hy⟩)
      have hle_card : epsilonCoverNumber ε Y ≤ (s.card : ℕ∞) := by
        simpa [Fintype.card_coe] using epsilonCoverNumber_le_of_cover h1 hcov_c
      exact hle_card.trans (hs_card ▸ le_max_left _ _)

/-- Bridge to `Metric.openCoveringNumber` for nonempty sets `Y`. -/
theorem epsilonCoverNumber_eq_openCoveringNumber {ε : ℝ} {Y : Set E} (hY : Y.Nonempty) :
    epsilonCoverNumber ε Y = openCoveringNumber Y ε := by
  have : Nonempty E := ⟨hY.some⟩
  rw [epsilonCoverNumber_eq_max_openCoveringNumber_one]; refine max_eq_left ?_
  by_contra hlt; push Not at hlt
  obtain ⟨s, hs_card, hs_cov⟩ := exists_finset_ball_cover_of_openCoveringNumber_le
    (Order.le_of_lt_add_one (by simpa using hlt) : openCoveringNumber Y ε ≤ (0 : ℕ))
  rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hs_card)] at hs_cov
  simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, subset_empty_iff] at hs_cov
  exact hY.ne_empty hs_cov

/-- Exact representation of `PaperLib.Metric.kolmogorovEpsilonEntropy` via
`Metric.openCoveringNumber`. -/
theorem kolmogorovEpsilonEntropy_eq_log_openCoveringNumber [Nonempty E] (ε : ℝ) (Y : Set E) :
    kolmogorovEpsilonEntropy ε Y =
      if openCoveringNumber Y ε = ⊤ then ⊤
      else ENNReal.ofReal (Real.log ((max (openCoveringNumber Y ε) 1).toNat : ℝ)) := by
  rw [kolmogorovEpsilonEntropy_def, epsilonCoverNumber_eq_max_openCoveringNumber_one]
  by_cases htop : openCoveringNumber Y ε = ⊤ <;> simp [htop]

/-- Exact representation of `PaperLib.Metric.kolmogorovEpsilonEntropy` via
`Metric.openCoveringNumber` for nonempty subsets `Y`. -/
theorem kolmogorovEpsilonEntropy_eq_log_openCoveringNumber_of_nonempty {ε : ℝ} {Y : Set E}
    (hY : Y.Nonempty) :
    kolmogorovEpsilonEntropy ε Y =
      if openCoveringNumber Y ε = ⊤ then ⊤
      else ENNReal.ofReal (Real.log ((openCoveringNumber Y ε).toNat : ℝ)) := by
  rw [kolmogorovEpsilonEntropy_def, epsilonCoverNumber_eq_openCoveringNumber hY]

/-- Every totally bounded subset `Y` of a nonempty pseudometric space has finite Kolmogorov
$\varepsilon$-entropy at any positive radius `ε > 0`. -/
theorem kolmogorovEpsilonEntropy_lt_top_of_totallyBounded [Nonempty E] {ε : ℝ} (hε : 0 < ε)
    {Y : Set E} (hY : TotallyBounded Y) : kolmogorovEpsilonEntropy ε Y < ⊤ := by
  classical
  obtain ⟨t, ht_fin, ht_cov⟩ := totallyBounded_iff.mp hY ε hε
  have hle : openCoveringNumber Y ε ≤ (ht_fin.toFinset.card : ℕ∞) :=
    openCoveringNumber_le_card_of_cover (by simpa [Set.Finite.mem_toFinset] using ht_cov)
  have hne : openCoveringNumber Y ε ≠ ⊤ := (lt_of_le_of_lt hle (ENat.natCast_lt_top _)).ne
  simp only [kolmogorovEpsilonEntropy_eq_log_openCoveringNumber, hne, ↓reduceIte]
  exact ENNReal.ofReal_lt_top

end KolmogorovEpsilonEntropy

end PaperLib.Metric

end MetricScope

namespace PaperLib.Dynamics

/-! ### Parametric flows, random closed sets, and Castaing measurable selectors -/

section ParametricFlowAndRandomSet

open Filter MeasureTheory Set Topology

section ParamFlow

variable {Ω₁ : Type*} {θ : ℝ → Ω₁ → Ω₁}

/-- A family `θ : ℝ → Ω₁ → Ω₁` is a parametric flow if `θ 0 = id` and
`θ (s + t) ω = θ t (θ s ω)`. -/
@[expose] def IsParametricFlow (θ : ℝ → Ω₁ → Ω₁) : Prop :=
  θ 0 = id ∧ ∀ s t ω, θ (s + t) ω = θ t (θ s ω)

@[grind =] lemma isParametricFlow_iff :
    IsParametricFlow θ ↔ θ 0 = id ∧ ∀ s t ω, θ (s + t) ω = θ t (θ s ω) := Iff.rfl

/-- The stationary flow `fun _ ω ↦ ω` is a parametric flow on any type. -/
theorem isParametricFlow_id (Ω₁ : Type*) : IsParametricFlow (fun (_ : ℝ) (ω : Ω₁) ↦ ω) :=
  ⟨rfl, fun _ _ _ ↦ rfl⟩

lemma IsParametricFlow.map_zero (hθ : IsParametricFlow θ) (ω : Ω₁) : θ 0 ω = ω := congr_fun hθ.1 ω

lemma IsParametricFlow.map_add (hθ : IsParametricFlow θ) (s t : ℝ) (ω : Ω₁) :
    θ (s + t) ω = θ t (θ s ω) := hθ.2 s t ω

lemma IsParametricFlow.map_neg_cancel (hθ : IsParametricFlow θ) (t : ℝ) (ω : Ω₁) :
    θ t (θ (-t) ω) = ω := by rw [← hθ.map_add (-t) t ω, neg_add_cancel, hθ.map_zero]

lemma IsParametricFlow.cancel_neg (hθ : IsParametricFlow θ) (t : ℝ) (ω : Ω₁) :
    θ (-t) (θ t ω) = ω := by rw [← hθ.map_add t (-t) ω, add_neg_cancel, hθ.map_zero]

end ParamFlow

section MeasParamFlow

variable {Ω₂ : Type*} [MeasurableSpace Ω₂] {θ : ℝ → Ω₂ → Ω₂} {P : Measure Ω₂}

/-- A parametric flow `θ : ℝ → Ω₂ → Ω₂` on `(Ω₂, P)` is measurable and measure-preserving if
`Function.uncurry θ` is measurable and every `θ t` preserves `P`. -/
@[expose] def IsMeasurableParametricFlow (θ : ℝ → Ω₂ → Ω₂) (P : Measure Ω₂) : Prop :=
  IsParametricFlow θ ∧ Measurable (Function.uncurry θ) ∧ ∀ t : ℝ, MeasurePreserving (θ t) P P

@[grind =] lemma isMeasurableParametricFlow_iff : IsMeasurableParametricFlow θ P ↔
    IsParametricFlow θ ∧ Measurable (Function.uncurry θ) ∧
      ∀ t : ℝ, MeasurePreserving (θ t) P P := Iff.rfl

lemma IsMeasurableParametricFlow.isParametricFlow (hθ : IsMeasurableParametricFlow θ P) :
    IsParametricFlow θ := hθ.1

lemma IsMeasurableParametricFlow.measurePreserving (hθ : IsMeasurableParametricFlow θ P)
    (t : ℝ) : MeasurePreserving (θ t) P P := hθ.2.2 t

lemma IsMeasurableParametricFlow.measurable (hθ : IsMeasurableParametricFlow θ P) (t : ℝ) :
    Measurable (θ t) := (hθ.measurePreserving t).measurable

lemma IsMeasurableParametricFlow.quasiMeasurePreserving (hθ : IsMeasurableParametricFlow θ P)
    (t : ℝ) : QuasiMeasurePreserving (θ t) P P := (hθ.measurePreserving t).quasiMeasurePreserving

end MeasParamFlow

section RandomSet

variable {Ω₁ Ω₂ X : Type*} [MeasurableSpace Ω₂] [PseudoMetricSpace X]
  {P : Measure Ω₂} {K : Ω₁ → Ω₂ → Set X}

/-- A family `K : Ω₁ → Ω₂ → Set X` is a measurable closed nonempty random set if each fiber is
closed and nonempty and `ω₂ ↦ Metric.infDist x (K ω₁ ω₂)` is measurable for all `x, ω₁`. -/
@[expose] def IsMeasurableRandomSet (K : Ω₁ → Ω₂ → Set X) : Prop :=
  (∀ ω₁ ω₂, IsClosed (K ω₁ ω₂) ∧ (K ω₁ ω₂).Nonempty) ∧
    ∀ (x : X) (ω₁ : Ω₁), Measurable (fun ω₂ ↦ Metric.infDist x (K ω₁ ω₂))

@[grind =] lemma isMeasurableRandomSet_iff : IsMeasurableRandomSet K ↔
    (∀ ω₁ ω₂, IsClosed (K ω₁ ω₂) ∧ (K ω₁ ω₂).Nonempty) ∧
      ∀ (x : X) (ω₁ : Ω₁), Measurable (fun ω₂ ↦ Metric.infDist x (K ω₁ ω₂)) := Iff.rfl

/-- A family `K : Ω₁ → Ω₂ → Set X` is a `P`-null-measurable closed nonempty random set
(measurable w.r.t. `P.completion`) if each fiber is closed and nonempty and
`ω₂ ↦ Metric.infDist x (K ω₁ ω₂)` is `NullMeasurable · P`. -/
@[expose] def IsNullMeasurableRandomSet (P : Measure Ω₂) (K : Ω₁ → Ω₂ → Set X) : Prop :=
  (∀ ω₁ ω₂, IsClosed (K ω₁ ω₂) ∧ (K ω₁ ω₂).Nonempty) ∧
    ∀ (x : X) (ω₁ : Ω₁), NullMeasurable (fun ω₂ ↦ Metric.infDist x (K ω₁ ω₂)) P

@[grind =] lemma isNullMeasurableRandomSet_iff : IsNullMeasurableRandomSet P K ↔
    (∀ ω₁ ω₂, IsClosed (K ω₁ ω₂) ∧ (K ω₁ ω₂).Nonempty) ∧
      ∀ (x : X) (ω₁ : Ω₁), NullMeasurable (fun ω₂ ↦ Metric.infDist x (K ω₁ ω₂)) P := Iff.rfl

lemma IsNullMeasurableRandomSet.isClosed (hK : IsNullMeasurableRandomSet P K) (ω₁ : Ω₁)
    (ω₂ : Ω₂) : IsClosed (K ω₁ ω₂) := (hK.1 ω₁ ω₂).1

lemma IsNullMeasurableRandomSet.nonempty (hK : IsNullMeasurableRandomSet P K) (ω₁ : Ω₁)
    (ω₂ : Ω₂) : (K ω₁ ω₂).Nonempty := (hK.1 ω₁ ω₂).2

lemma IsNullMeasurableRandomSet.nullMeasurable_infDist (hK : IsNullMeasurableRandomSet P K)
    (x : X) (ω₁ : Ω₁) : NullMeasurable (fun ω₂ ↦ Metric.infDist x (K ω₁ ω₂)) P := hK.2 x ω₁

/-- Every measurable closed nonempty random set is `P`-null-measurable. -/
theorem IsMeasurableRandomSet.isNullMeasurableRandomSet (P : Measure Ω₂)
    (hK : IsMeasurableRandomSet K) : IsNullMeasurableRandomSet P K :=
  ⟨hK.1, fun x ω₁ ↦ (hK.2 x ω₁).nullMeasurable⟩

/-- Exact identification of `P`-null-measurable random sets with measurable random sets on
`MeasureTheory.NullMeasurableSpace Ω₂ P` (the underlying measurable space of `P.completion`). -/
theorem isNullMeasurableRandomSet_iff_measurable_completion (P : Measure Ω₂)
    (K : Ω₁ → Ω₂ → Set X) : IsNullMeasurableRandomSet P K ↔
      @IsMeasurableRandomSet Ω₁ (NullMeasurableSpace Ω₂ P) X inferInstance _ K := Iff.rfl

end RandomSet

private lemma isEffrosMeasurable_of_measurable_infDist {Z X : Type*} [MeasurableSpace Z]
    [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X] {M : Z → Set X}
    (hne : ∀ z, (M z).Nonempty) (hM : ∀ x : X, Measurable (fun z ↦ Metric.infDist x (M z))) :
    MeasureTheory.IsEffrosMeasurable M := by
  intro U hU
  rcases isEmpty_or_nonempty X with hX | hX
  · have hU_empty : U = ∅ := by ext x; exact hX.elim x
    rw [hU_empty]
    have hpre_empty : SetValuedMap.preimage M (∅ : Set X) = ∅ := by ext z; simp
    rw [hpre_empty]
    exact MeasurableSet.empty
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq X
  let P := {p : ℕ × ℕ | Metric.ball (q p.1) ((2 : ℝ)⁻¹ ^ p.2) ⊆ U}
  have hU_eq : U = ⋃ p ∈ P, Metric.ball (q p.1) ((2 : ℝ)⁻¹ ^ p.2) := by
    refine Subset.antisymm (fun x hx ↦ ?_) (iUnion₂_subset fun _ hp ↦ hp)
    obtain ⟨r, hr_pos, hrU⟩ := Metric.isOpen_iff.mp hU x hx
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hr_pos) (by norm_num : (2 : ℝ)⁻¹ < 1)
    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
    obtain ⟨m, hm⟩ := Metric.mem_closure_range_iff.mp (hq x) ((2 : ℝ)⁻¹ ^ k) hpos
    have hsub : Metric.ball (q m) ((2 : ℝ)⁻¹ ^ k) ⊆ U := fun y hy ↦ hrU <| by
      have htri : dist y x ≤ dist y (q m) + dist x (q m) := by
        simpa [dist_comm] using dist_triangle y (q m) x
      rw [Metric.mem_ball] at hy ⊢
      linarith
    exact mem_iUnion₂.mpr ⟨(m, k), hsub, Metric.mem_ball.mpr (by simpa [dist_comm] using hm)⟩
  have hpre : SetValuedMap.preimage M U =
      ⋃ p : P, {z : Z | Metric.infDist (q p.val.1) (M z) < (2 : ℝ)⁻¹ ^ p.val.2} := by
    ext z
    simp only [SetValuedMap.mem_preimage_iff, mem_iUnion, Set.mem_ofPred_eq,
      Metric.infDist_lt_iff (hne z)]
    constructor
    · rintro ⟨y, hyM, hyU⟩
      rw [hU_eq] at hyU
      obtain ⟨p, hp, hyB⟩ := mem_iUnion₂.mp hyU
      exact ⟨⟨p, hp⟩, y, hyM, by simpa [dist_comm] using Metric.mem_ball.mp hyB⟩
    · rintro ⟨⟨p, hp⟩, y, hyM, hyB⟩
      exact ⟨y, hyM, hp (Metric.mem_ball.mpr (by simpa [dist_comm] using hyB))⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun p ↦ (hM (q p.val.1)) measurableSet_Iio

/-- **Castaing measurable selector theorem (Borel form)**: on a complete separable metric space `X`,
every closed nonempty random set `M : Z → Set X` with measurable distance functions
`z ↦ Metric.infDist x (M z)` admits a countable family of measurable selectors `s : ℕ → Z → X`
pointwise dense in `M z`. -/
theorem exists_measurable_castaing_selectors {Z X : Type*} [MeasurableSpace Z] [MetricSpace X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    {M : Z → Set X} (hclosed : ∀ z, IsClosed (M z)) (hne : ∀ z, (M z).Nonempty)
    (hM : ∀ x : X, Measurable (fun z ↦ Metric.infDist x (M z))) :
    ∃ s : ℕ → Z → X, (∀ n, Measurable (s n)) ∧ (∀ n z, s n z ∈ M z) ∧
      ∀ z, M z = closure (Set.range (fun n ↦ s n z)) :=
  MeasureTheory.exists_castaing_seq hne hclosed
    (isEffrosMeasurable_of_measurable_infDist hne hM)

/-- **Castaing measurable selector theorem ($P$-completion form)**: on a complete separable
metric space `X`, every closed nonempty random set `M : Ω₂ → Set X` with `NullMeasurable · P`
distance functions admits a sequence of `NullMeasurable · P` selectors pointwise dense in `M ω`.
-/
theorem exists_nullMeasurable_castaing_selectors {Ω₂ X : Type*} [MeasurableSpace Ω₂]
    {P : Measure Ω₂} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] {M : Ω₂ → Set X}
    (hclosed : ∀ ω, IsClosed (M ω)) (hne : ∀ ω, (M ω).Nonempty)
    (hM : ∀ x : X, NullMeasurable (fun ω ↦ Metric.infDist x (M ω)) P) :
    ∃ s : ℕ → Ω₂ → X, (∀ n, NullMeasurable (s n) P) ∧ (∀ n ω, s n ω ∈ M ω) ∧
      ∀ ω, M ω = closure (Set.range (fun n ↦ s n ω)) :=
  exists_measurable_castaing_selectors (Z := NullMeasurableSpace Ω₂ P) hclosed hne hM

end ParametricFlowAndRandomSet

/-! ### Continuous cocycles, pullback absorbing sets, and random pullback attractors -/

section CocycleAndAttractorDefs

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

section CocycleDefs

variable {Ω₁ Ω₂ X : Type*}

/-- A two-parameter family `D : Ω₁ → Ω₂ → Set X` is nonempty if every fiber is nonempty. -/
@[expose] def IsNonemptyFamily (D : Ω₁ → Ω₂ → Set X) : Prop := ∀ ω₁ ω₂, (D ω₁ ω₂).Nonempty

@[grind =] lemma isNonemptyFamily_iff {D : Ω₁ → Ω₂ → Set X} :
    IsNonemptyFamily D ↔ ∀ ω₁ ω₂, (D ω₁ ω₂).Nonempty := Iff.rfl

/-- A universe `𝒟` is inclusion-closed if every nonempty family pointwise contained in some
member `D ∈ 𝒟` also belongs to `𝒟`. -/
@[expose] def IsInclusionClosed (𝒟 : Set (Ω₁ → Ω₂ → Set X)) : Prop :=
  ∀ D ∈ 𝒟, ∀ D', IsNonemptyFamily D' → (∀ ω₁ ω₂, D' ω₁ ω₂ ⊆ D ω₁ ω₂) → D' ∈ 𝒟

@[grind =] lemma isInclusionClosed_iff {𝒟 : Set (Ω₁ → Ω₂ → Set X)} : IsInclusionClosed 𝒟 ↔
    ∀ D ∈ 𝒟, ∀ D', IsNonemptyFamily D' → (∀ ω₁ ω₂, D' ω₁ ω₂ ⊆ D ω₁ ω₂) → D' ∈ 𝒟 := Iff.rfl

variable {θ₁ : ℝ → Ω₁ → Ω₁} {θ₂ : ℝ → Ω₂ → Ω₂} {Φ : ℝ≥0 → Ω₁ → Ω₂ → X → X}

/-- A map `Φ : ℝ≥0 → Ω₁ → Ω₂ → X → X` is a continuous cocycle over `(θ₁, θ₂)` if `Φ · ω₁ · ·`
is jointly measurable on `ℝ≥0 × Ω₂ × X` for each `ω₁`, `Φ 0 ω₁ ω₂ = id`,
`Φ (t + τ) ω₁ ω₂ x = Φ t (θ₁ τ ω₁) (θ₂ τ ω₂) (Φ τ ω₁ ω₂ x)`, and `Φ t ω₁ ω₂` is continuous. -/
@[expose] def IsContinuousCocycle [MeasurableSpace Ω₂] [TopologicalSpace X] [MeasurableSpace X]
    (θ₁ : ℝ → Ω₁ → Ω₁) (θ₂ : ℝ → Ω₂ → Ω₂) (Φ : ℝ≥0 → Ω₁ → Ω₂ → X → X) : Prop :=
  (∀ ω₁, Measurable (fun p : ℝ≥0 × Ω₂ × X ↦ Φ p.1 ω₁ p.2.1 p.2.2)) ∧
    (∀ ω₁ ω₂ x, Φ 0 ω₁ ω₂ x = x) ∧
    (∀ (t τ : ℝ≥0) (ω₁ : Ω₁) (ω₂ : Ω₂) (x : X),
      Φ (t + τ) ω₁ ω₂ x = Φ t (θ₁ (τ : ℝ) ω₁) (θ₂ (τ : ℝ) ω₂) (Φ τ ω₁ ω₂ x)) ∧
    ∀ (t : ℝ≥0) (ω₁ : Ω₁) (ω₂ : Ω₂), Continuous (Φ t ω₁ ω₂)

@[grind =]
lemma isContinuousCocycle_iff [MeasurableSpace Ω₂] [TopologicalSpace X] [MeasurableSpace X] :
    IsContinuousCocycle θ₁ θ₂ Φ ↔
      (∀ ω₁, Measurable (fun p : ℝ≥0 × Ω₂ × X ↦ Φ p.1 ω₁ p.2.1 p.2.2)) ∧
        (∀ ω₁ ω₂ x, Φ 0 ω₁ ω₂ x = x) ∧
        (∀ (t τ : ℝ≥0) (ω₁ : Ω₁) (ω₂ : Ω₂) (x : X),
          Φ (t + τ) ω₁ ω₂ x = Φ t (θ₁ (τ : ℝ) ω₁) (θ₂ (τ : ℝ) ω₂) (Φ τ ω₁ ω₂ x)) ∧
        ∀ (t : ℝ≥0) (ω₁ : Ω₁) (ω₂ : Ω₂), Continuous (Φ t ω₁ ω₂) := Iff.rfl

lemma IsContinuousCocycle.measurable [MeasurableSpace Ω₂] [TopologicalSpace X] [MeasurableSpace X]
    (hΦ : IsContinuousCocycle θ₁ θ₂ Φ) (ω₁ : Ω₁) :
    Measurable (fun p : ℝ≥0 × Ω₂ × X ↦ Φ p.1 ω₁ p.2.1 p.2.2) := hΦ.1 ω₁

lemma IsContinuousCocycle.map_add [MeasurableSpace Ω₂] [TopologicalSpace X] [MeasurableSpace X]
    (hΦ : IsContinuousCocycle θ₁ θ₂ Φ) (t τ : ℝ≥0) (ω₁ : Ω₁) (ω₂ : Ω₂) (x : X) :
    Φ (t + τ) ω₁ ω₂ x = Φ t (θ₁ (τ : ℝ) ω₁) (θ₂ (τ : ℝ) ω₂) (Φ τ ω₁ ω₂ x) := hΦ.2.2.1 t τ ω₁ ω₂ x

lemma IsContinuousCocycle.continuous [MeasurableSpace Ω₂] [TopologicalSpace X] [MeasurableSpace X]
    (hΦ : IsContinuousCocycle θ₁ θ₂ Φ) (t : ℝ≥0) (ω₁ : Ω₁) (ω₂ : Ω₂) :
    Continuous (Φ t ω₁ ω₂) := hΦ.2.2.2 t ω₁ ω₂

/-- A family `K` is `𝒟`-pullback absorbing under `(θ₁, θ₂, Φ)` if `K ∈ 𝒟` and for every
`ω₁, ω₂` and `B ∈ 𝒟` there exists `T > 0` such that
`Φ t (θ₁ (-t) ω₁) (θ₂ (-t) ω₂) '' B (θ₁ (-t) ω₁) (θ₂ (-t) ω₂) ⊆ K ω₁ ω₂` for `t ≥ T`. -/
@[expose] def IsPullbackAbsorbing (θ₁ : ℝ → Ω₁ → Ω₁) (θ₂ : ℝ → Ω₂ → Ω₂)
    (Φ : ℝ≥0 → Ω₁ → Ω₂ → X → X) (𝒟 : Set (Ω₁ → Ω₂ → Set X)) (K : Ω₁ → Ω₂ → Set X) : Prop :=
  K ∈ 𝒟 ∧ ∀ ω₁ ω₂, ∀ B ∈ 𝒟, ∃ T : ℝ≥0, 0 < T ∧ ∀ t : ℝ≥0, T ≤ t →
    Φ t (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂) ''
      B (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂) ⊆ K ω₁ ω₂

@[grind =]
lemma isPullbackAbsorbing_iff {𝒟 : Set (Ω₁ → Ω₂ → Set X)} {K : Ω₁ → Ω₂ → Set X} :
    IsPullbackAbsorbing θ₁ θ₂ Φ 𝒟 K ↔ K ∈ 𝒟 ∧ ∀ ω₁ ω₂, ∀ B ∈ 𝒟, ∃ T : ℝ≥0, 0 < T ∧
      ∀ t : ℝ≥0, T ≤ t → Φ t (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂) ''
        B (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂) ⊆ K ω₁ ω₂ := Iff.rfl

lemma IsPullbackAbsorbing.mem {𝒟 : Set (Ω₁ → Ω₂ → Set X)} {K : Ω₁ → Ω₂ → Set X}
    (hK : IsPullbackAbsorbing θ₁ θ₂ Φ 𝒟 K) : K ∈ 𝒟 := hK.1

lemma IsPullbackAbsorbing.absorbs {𝒟 : Set (Ω₁ → Ω₂ → Set X)} {K : Ω₁ → Ω₂ → Set X}
    (hK : IsPullbackAbsorbing θ₁ θ₂ Φ 𝒟 K) (ω₁ : Ω₁) (ω₂ : Ω₂) {B : Ω₁ → Ω₂ → Set X}
    (hB : B ∈ 𝒟) : ∃ T : ℝ≥0, 0 < T ∧ ∀ t : ℝ≥0, T ≤ t →
      Φ t (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂) ''
        B (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂) ⊆ K ω₁ ω₂ := hK.2 ω₁ ω₂ B hB

/-- A cocycle `Φ` over `(θ₁, θ₂)` is `𝒟`-pullback asymptotically compact if every pullback
sequence from any `B ∈ 𝒟` along `t n → ∞` has a convergent subsequence in `X`. -/
@[expose] def IsPullbackAsymptoticallyCompact [TopologicalSpace X]
    (θ₁ : ℝ → Ω₁ → Ω₁) (θ₂ : ℝ → Ω₂ → Ω₂) (Φ : ℝ≥0 → Ω₁ → Ω₂ → X → X)
    (𝒟 : Set (Ω₁ → Ω₂ → Set X)) : Prop :=
  ∀ ω₁ ω₂, ∀ B ∈ 𝒟, ∀ t : ℕ → ℝ≥0, Tendsto t atTop atTop → ∀ x : ℕ → X,
    (∀ n, x n ∈ B (θ₁ (-(t n : ℝ)) ω₁) (θ₂ (-(t n : ℝ)) ω₂)) →
    ∃ a : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n ↦
      Φ (t (φ n)) (θ₁ (-(t (φ n) : ℝ)) ω₁) (θ₂ (-(t (φ n) : ℝ)) ω₂) (x (φ n))) atTop (𝓝 a)

@[grind =]
lemma isPullbackAsymptoticallyCompact_iff [TopologicalSpace X] {𝒟 : Set (Ω₁ → Ω₂ → Set X)} :
    IsPullbackAsymptoticallyCompact θ₁ θ₂ Φ 𝒟 ↔
      ∀ ω₁ ω₂, ∀ B ∈ 𝒟, ∀ t : ℕ → ℝ≥0, Tendsto t atTop atTop → ∀ x : ℕ → X,
        (∀ n, x n ∈ B (θ₁ (-(t n : ℝ)) ω₁) (θ₂ (-(t n : ℝ)) ω₂)) →
        ∃ a : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n ↦
          Φ (t (φ n)) (θ₁ (-(t (φ n) : ℝ)) ω₁) (θ₂ (-(t (φ n) : ℝ)) ω₂) (x (φ n)))
          atTop (𝓝 a) := Iff.rfl

end CocycleDefs

section PullbackAttractorAPI

variable {Ω₁ Ω₂ X : Type*} [MeasurableSpace Ω₂] [MetricSpace X]
  {P : Measure Ω₂} {θ₁ : ℝ → Ω₁ → Ω₁} {θ₂ : ℝ → Ω₂ → Ω₂} {Φ : ℝ≥0 → Ω₁ → Ω₂ → X → X}
  {𝒟 : Set (Ω₁ → Ω₂ → Set X)} {A : Ω₁ → Ω₂ → Set X}

/-- A family `A : Ω₁ → Ω₂ → Set X` is a `𝒟`-pullback attractor for `(P, θ₁, θ₂, Φ)` if `A ∈ 𝒟`,
`A` is `P`-null-measurable closed nonempty, each fiber `A ω₁ ω₂` is compact, `A` is strictly
cocycle-invariant `Φ t ω₁ ω₂ '' A ω₁ ω₂ = A (θ₁ t ω₁) (θ₂ t ω₂)`, and `A` pullback attracts
every `B ∈ 𝒟` in `Metric.hausdorffESemidist`. -/
@[expose] def IsPullbackAttractor (P : Measure Ω₂) (θ₁ : ℝ → Ω₁ → Ω₁) (θ₂ : ℝ → Ω₂ → Ω₂)
    (Φ : ℝ≥0 → Ω₁ → Ω₂ → X → X) (𝒟 : Set (Ω₁ → Ω₂ → Set X)) (A : Ω₁ → Ω₂ → Set X) : Prop :=
  A ∈ 𝒟 ∧ IsNullMeasurableRandomSet P A ∧ (∀ ω₁ ω₂, IsCompact (A ω₁ ω₂)) ∧
    (∀ (t : ℝ≥0) (ω₁ : Ω₁) (ω₂ : Ω₂), Φ t ω₁ ω₂ '' A ω₁ ω₂ = A (θ₁ (t : ℝ) ω₁) (θ₂ (t : ℝ) ω₂)) ∧
    ∀ B ∈ 𝒟, ∀ ω₁ ω₂, Tendsto (fun t : ℝ≥0 ↦ Metric.hausdorffESemidist
      (Φ t (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂) '' B (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂))
      (A ω₁ ω₂)) atTop (𝓝 0)

@[grind =] lemma isPullbackAttractor_iff : IsPullbackAttractor P θ₁ θ₂ Φ 𝒟 A ↔
    A ∈ 𝒟 ∧ IsNullMeasurableRandomSet P A ∧ (∀ ω₁ ω₂, IsCompact (A ω₁ ω₂)) ∧
      (∀ (t : ℝ≥0) (ω₁ : Ω₁) (ω₂ : Ω₂),
        Φ t ω₁ ω₂ '' A ω₁ ω₂ = A (θ₁ (t : ℝ) ω₁) (θ₂ (t : ℝ) ω₂)) ∧
      ∀ B ∈ 𝒟, ∀ ω₁ ω₂, Tendsto (fun t : ℝ≥0 ↦ Metric.hausdorffESemidist
        (Φ t (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂) '' B (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂))
        (A ω₁ ω₂)) atTop (𝓝 0) := Iff.rfl

lemma IsPullbackAttractor.mem (hA : IsPullbackAttractor P θ₁ θ₂ Φ 𝒟 A) : A ∈ 𝒟 := hA.1

lemma IsPullbackAttractor.isNullMeasurableRandomSet (hA : IsPullbackAttractor P θ₁ θ₂ Φ 𝒟 A) :
    IsNullMeasurableRandomSet P A := hA.2.1

lemma IsPullbackAttractor.isCompact (hA : IsPullbackAttractor P θ₁ θ₂ Φ 𝒟 A)
    (ω₁ : Ω₁) (ω₂ : Ω₂) : IsCompact (A ω₁ ω₂) := hA.2.2.1 ω₁ ω₂

lemma IsPullbackAttractor.invariant (hA : IsPullbackAttractor P θ₁ θ₂ Φ 𝒟 A)
    (t : ℝ≥0) (ω₁ : Ω₁) (ω₂ : Ω₂) :
    Φ t ω₁ ω₂ '' A ω₁ ω₂ = A (θ₁ (t : ℝ) ω₁) (θ₂ (t : ℝ) ω₂) := hA.2.2.2.1 t ω₁ ω₂

lemma IsPullbackAttractor.attracts (hA : IsPullbackAttractor P θ₁ θ₂ Φ 𝒟 A)
    {B : Ω₁ → Ω₂ → Set X} (hB : B ∈ 𝒟) (ω₁ : Ω₁) (ω₂ : Ω₂) :
    Tendsto (fun t : ℝ≥0 ↦ Metric.hausdorffESemidist
      (Φ t (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂) '' B (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂))
      (A ω₁ ω₂)) atTop (𝓝 0) := hA.2.2.2.2 B hB ω₁ ω₂

/-- Pullback attraction of a random attractor also holds in `Metric.hausdorffSemidist`. -/
theorem IsPullbackAttractor.tendsto_hausdorffSemidist (hA : IsPullbackAttractor P θ₁ θ₂ Φ 𝒟 A)
    {B : Ω₁ → Ω₂ → Set X} (hB : B ∈ 𝒟) (ω₁ : Ω₁) (ω₂ : Ω₂) :
    Tendsto (fun t : ℝ≥0 ↦ Metric.hausdorffSemidist
      (Φ t (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂) '' B (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂))
      (A ω₁ ω₂)) atTop (𝓝 0) :=
  (ENNReal.toReal_zero ▸
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hA.attracts hB ω₁ ω₂)).congr
    fun _ ↦ Metric.toReal_hausdorffESemidist _ _

/-- Equivalence between `IsPullbackAttractor` and its real-valued `Metric.hausdorffSemidist`
formulation whenever pullback images are eventually bounded as `t → ∞`. -/
theorem isPullbackAttractor_iff_hausdorffSemidist
    (hbdd : ∀ B ∈ 𝒟, ∀ ω₁ ω₂, ∀ᶠ t : ℝ≥0 in atTop, Bornology.IsBounded
      (Φ t (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂) '' B (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂))) :
    IsPullbackAttractor P θ₁ θ₂ Φ 𝒟 A ↔
      A ∈ 𝒟 ∧ IsNullMeasurableRandomSet P A ∧ (∀ ω₁ ω₂, IsCompact (A ω₁ ω₂)) ∧
        (∀ (t : ℝ≥0) (ω₁ : Ω₁) (ω₂ : Ω₂),
          Φ t ω₁ ω₂ '' A ω₁ ω₂ = A (θ₁ (t : ℝ) ω₁) (θ₂ (t : ℝ) ω₂)) ∧
        ∀ B ∈ 𝒟, ∀ ω₁ ω₂, Tendsto (fun t : ℝ≥0 ↦ Metric.hausdorffSemidist
          (Φ t (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂) '' B (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂))
          (A ω₁ ω₂)) atTop (𝓝 0) := by
  refine ⟨fun hA ↦ ⟨hA.mem, hA.isNullMeasurableRandomSet, hA.isCompact, hA.invariant,
    fun B hB ω₁ ω₂ ↦ hA.tendsto_hausdorffSemidist hB ω₁ ω₂⟩, ?_⟩
  rintro ⟨hmem, hmeas, hcpt, hinv, htend⟩
  refine ⟨hmem, hmeas, hcpt, hinv, fun B hB ω₁ ω₂ ↦ ?_⟩
  have h0 : ENNReal.ofReal 0 = 0 := ENNReal.ofReal_zero
  refine (h0 ▸ (ENNReal.continuous_ofReal.tendsto 0).comp (htend B hB ω₁ ω₂)).congr' ?_
  filter_upwards [hbdd B hB ω₁ ω₂] with t ht
  exact Metric.ofReal_hausdorffSemidist ht (hmeas.nonempty ω₁ ω₂)

end PullbackAttractorAPI

/-- The pullback random $\omega$-limit set
$\Omega_K(\omega_1, \omega_2) = \bigcap_{\tau \ge 0} \overline{\bigcup_{t \ge \tau}
\Phi(t, \theta_1(-t)\omega_1, \theta_2(-t)\omega_2)(K(\theta_1(-t)\omega_1,
\theta_2(-t)\omega_2))}$. -/
@[expose] def pullbackRandomOmegaLimit {Ω₁ Ω₂ X : Type*} [TopologicalSpace X]
    (θ₁ : ℝ → Ω₁ → Ω₁) (θ₂ : ℝ → Ω₂ → Ω₂) (Φ : ℝ≥0 → Ω₁ → Ω₂ → X → X)
    (K : Ω₁ → Ω₂ → Set X) (ω₁ : Ω₁) (ω₂ : Ω₂) : Set X :=
  ⋂ τ : ℝ≥0, closure (⋃ (t : ℝ≥0) (_ : τ ≤ t),
    Φ t (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂) '' K (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂))

lemma pullbackRandomOmegaLimit_def {Ω₁ Ω₂ X : Type*} [TopologicalSpace X]
    (θ₁ : ℝ → Ω₁ → Ω₁) (θ₂ : ℝ → Ω₂ → Ω₂) (Φ : ℝ≥0 → Ω₁ → Ω₂ → X → X)
    (K : Ω₁ → Ω₂ → Set X) (ω₁ : Ω₁) (ω₂ : Ω₂) :
    pullbackRandomOmegaLimit θ₁ θ₂ Φ K ω₁ ω₂ =
      ⋂ τ : ℝ≥0, closure (⋃ (t : ℝ≥0) (_ : τ ≤ t),
        Φ t (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂) ''
          K (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂)) := rfl

lemma isClosed_pullbackRandomOmegaLimit {Ω₁ Ω₂ X : Type*} [TopologicalSpace X]
    (θ₁ : ℝ → Ω₁ → Ω₁) (θ₂ : ℝ → Ω₂ → Ω₂) (Φ : ℝ≥0 → Ω₁ → Ω₂ → X → X)
    (K : Ω₁ → Ω₂ → Set X) (ω₁ : Ω₁) (ω₂ : Ω₂) :
    IsClosed (pullbackRandomOmegaLimit θ₁ θ₂ Φ K ω₁ ω₂) :=
  isClosed_iInter fun _ ↦ isClosed_closure

end CocycleAndAttractorDefs

/-! ### Existence, uniqueness, and $P$-completion measurability of random pullback attractors -/

section PullbackAttractorTheorem

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

section SeqChar

variable {Ω₁ Ω₂ X : Type*} [MetricSpace X]

private lemma mem_pullbackRandomOmegaLimit_of_tendsto {θ₁ : ℝ → Ω₁ → Ω₁} {θ₂ : ℝ → Ω₂ → Ω₂}
    {Φ : ℝ≥0 → Ω₁ → Ω₂ → X → X} {K : Ω₁ → Ω₂ → Set X} {ω₁ : Ω₁} {ω₂ : Ω₂}
    {t : ℕ → ℝ≥0} {x : ℕ → X} {y : X} (ht : Tendsto t atTop atTop)
    (hx : ∀ n, x n ∈ K (θ₁ (-(t n : ℝ)) ω₁) (θ₂ (-(t n : ℝ)) ω₂))
    (hy : Tendsto (fun n ↦
      Φ (t n) (θ₁ (-(t n : ℝ)) ω₁) (θ₂ (-(t n : ℝ)) ω₂) (x n)) atTop (𝓝 y)) :
    y ∈ pullbackRandomOmegaLimit θ₁ θ₂ Φ K ω₁ ω₂ := by
  rw [pullbackRandomOmegaLimit_def, mem_iInter]; intro τ
  refine mem_closure_of_tendsto hy ?_
  filter_upwards [ht.eventually (eventually_ge_atTop τ)] with n htn
  exact mem_iUnion₂.mpr ⟨t n, htn, x n, hx n, rfl⟩

private lemma exists_seq_dist_lt_of_mem_pullbackRandomOmegaLimit {θ₁ : ℝ → Ω₁ → Ω₁}
    {θ₂ : ℝ → Ω₂ → Ω₂} {Φ : ℝ≥0 → Ω₁ → Ω₂ → X → X} {K : Ω₁ → Ω₂ → Set X}
    {ω₁ : Ω₁} {ω₂ : Ω₂} {y : ℕ → X}
    (hy : ∀ n, y n ∈ pullbackRandomOmegaLimit θ₁ θ₂ Φ K ω₁ ω₂) :
    ∃ t : ℕ → ℝ≥0, (∀ n : ℕ, (n : ℝ≥0) ≤ t n) ∧ ∃ x : ℕ → X,
      (∀ n : ℕ, x n ∈ K (θ₁ (-(t n : ℝ)) ω₁) (θ₂ (-(t n : ℝ)) ω₂)) ∧
      ∀ n : ℕ, dist (Φ (t n) (θ₁ (-(t n : ℝ)) ω₁) (θ₂ (-(t n : ℝ)) ω₂) (x n)) (y n) <
        1 / ((n : ℝ) + 1) := by
  have h_approx : ∀ n : ℕ, ∃ t : ℝ≥0, (n : ℝ≥0) ≤ t ∧
      ∃ x ∈ K (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂),
        dist (Φ t (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂) x) (y n) < 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hyn := hy n; rw [pullbackRandomOmegaLimit_def, mem_iInter] at hyn
    rcases Metric.mem_closure_iff.mp (hyn (n : ℝ≥0)) (1 / ((n : ℝ) + 1)) (by positivity) with
      ⟨w, hw, hdw⟩
    rcases mem_iUnion₂.mp hw with ⟨t, ht, x, hx, rfl⟩
    exact ⟨t, ht, x, hx, dist_comm (y n) _ ▸ hdw⟩
  choose t ht x hx hdist using h_approx; exact ⟨t, ht, x, hx, hdist⟩

/-- Sequential characterization of `PaperLib.Dynamics.pullbackRandomOmegaLimit`. -/
theorem mem_pullbackRandomOmegaLimit_iff_seq {θ₁ : ℝ → Ω₁ → Ω₁} {θ₂ : ℝ → Ω₂ → Ω₂}
    {Φ : ℝ≥0 → Ω₁ → Ω₂ → X → X} {K : Ω₁ → Ω₂ → Set X} {ω₁ : Ω₁} {ω₂ : Ω₂} {y : X} :
    y ∈ pullbackRandomOmegaLimit θ₁ θ₂ Φ K ω₁ ω₂ ↔
      ∃ t : ℕ → ℝ≥0, Tendsto t atTop atTop ∧ ∃ x : ℕ → X,
        (∀ n : ℕ, x n ∈ K (θ₁ (-(t n : ℝ)) ω₁) (θ₂ (-(t n : ℝ)) ω₂)) ∧
        Tendsto (fun n ↦
          Φ (t n) (θ₁ (-(t n : ℝ)) ω₁) (θ₂ (-(t n : ℝ)) ω₂) (x n)) atTop (𝓝 y) := by
  constructor
  · intro hy
    obtain ⟨t, ht, x, hx, hdist⟩ :=
      exists_seq_dist_lt_of_mem_pullbackRandomOmegaLimit (y := fun _ ↦ y) (fun _ ↦ hy)
    refine ⟨t, tendsto_atTop_mono ht tendsto_natCast_atTop_atTop, x, hx,
      Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    filter_upwards [(Metric.tendsto_nhds.mp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))) ε hε] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hn
    exact (hdist n).trans hn
  · rintro ⟨t, ht, x, hx, hy⟩; exact mem_pullbackRandomOmegaLimit_of_tendsto ht hx hy

end SeqChar

section Uniqueness

variable {Ω₁ Ω₂ X : Type*} [MeasurableSpace Ω₂] [MetricSpace X]

/-- **Uniqueness of $\mathcal{D}(X)$-pullback attractors**: any two `IsPullbackAttractor`s over
parametric flows `(θ₁, θ₂)` coincide on every `(ω₁, ω₂)`. -/
theorem IsPullbackAttractor.eq_of_isPullbackAttractor {P : Measure Ω₂}
    {θ₁ : ℝ → Ω₁ → Ω₁} {θ₂ : ℝ → Ω₂ → Ω₂} {Φ : ℝ≥0 → Ω₁ → Ω₂ → X → X}
    {𝒟 : Set (Ω₁ → Ω₂ → Set X)} {A₁ A₂ : Ω₁ → Ω₂ → Set X}
    (hθ₁ : IsParametricFlow θ₁) (hθ₂ : IsParametricFlow θ₂)
    (hA₁ : IsPullbackAttractor P θ₁ θ₂ Φ 𝒟 A₁)
    (hA₂ : IsPullbackAttractor P θ₁ θ₂ Φ 𝒟 A₂) : A₁ = A₂ := by
  have hsub : ∀ {B₁ B₂ : Ω₁ → Ω₂ → Set X}, IsPullbackAttractor P θ₁ θ₂ Φ 𝒟 B₁ →
      IsPullbackAttractor P θ₁ θ₂ Φ 𝒟 B₂ → ∀ ω₁ ω₂, B₁ ω₁ ω₂ ⊆ B₂ ω₁ ω₂ :=
    fun {B₁ B₂} hB₁ hB₂ ω₁ ω₂ ↦ by
      have h_const : (fun t : ℝ≥0 ↦ Metric.hausdorffESemidist
          (Φ t (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂) '' B₁ (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂))
          (B₂ ω₁ ω₂)) = fun _ : ℝ≥0 ↦ Metric.hausdorffESemidist (B₁ ω₁ ω₂) (B₂ ω₁ ω₂) := by
        funext t; rw [hB₁.invariant t (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂),
          hθ₁.map_neg_cancel (t : ℝ) ω₁, hθ₂.map_neg_cancel (t : ℝ) ω₂]
      exact (hB₂.isNullMeasurableRandomSet.isClosed ω₁ ω₂).hausdorffESemidist_eq_zero_iff.mp
        (tendsto_nhds_unique tendsto_const_nhds (h_const ▸ hB₂.attracts hB₁.mem ω₁ ω₂))
  funext ω₁ ω₂; exact Subset.antisymm (hsub hA₁ hA₂ ω₁ ω₂) (hsub hA₂ hA₁ ω₁ ω₂)

end Uniqueness

section Existence

section CoreHelpers

variable {Ω₁ Ω₂ X : Type*} [MetricSpace X]
  {θ₁ : ℝ → Ω₁ → Ω₁} {θ₂ : ℝ → Ω₂ → Ω₂} {Φ : ℝ≥0 → Ω₁ → Ω₂ → X → X}
  {𝒟 : Set (Ω₁ → Ω₂ → Set X)} {K : Ω₁ → Ω₂ → Set X}

private lemma flow_neg_add_cancel {Ω : Type*} {θ : ℝ → Ω → Ω} (hθ : IsParametricFlow θ)
    (u s : ℝ≥0) (ω : Ω) : θ (s : ℝ) (θ (-(u + s : ℝ≥0)) ω) = θ (-(u : ℝ)) ω := by
  rw [← hθ.map_add, NNReal.coe_add]; congr 1; ring

private lemma flow_neg_sub_add {Ω : Type*} {θ : ℝ → Ω → Ω} (hθ : IsParametricFlow θ)
    (u s : ℝ≥0) (ω : Ω) : θ (-(s : ℝ)) (θ (-(u : ℝ)) ω) = θ (-(u + s : ℝ≥0)) ω := by
  rw [← hθ.map_add, NNReal.coe_add]; congr 1; ring

private lemma flow_neg_add_left {Ω : Type*} {θ : ℝ → Ω → Ω} (hθ : IsParametricFlow θ)
    (t s : ℝ≥0) (ω : Ω) : θ (-(t + s : ℝ≥0)) (θ (t : ℝ) ω) = θ (-(s : ℝ)) ω := by
  rw [← hθ.map_add, NNReal.coe_add]; congr 1; ring

private lemma nonempty_pullbackRandomOmegaLimit (h𝒟_ne : ∀ D ∈ 𝒟, IsNonemptyFamily D)
    (hK_mem : K ∈ 𝒟) (h𝒟_ac : IsPullbackAsymptoticallyCompact θ₁ θ₂ Φ 𝒟)
    (ω₁ : Ω₁) (ω₂ : Ω₂) : (pullbackRandomOmegaLimit θ₁ θ₂ Φ K ω₁ ω₂).Nonempty := by
  let t : ℕ → ℝ≥0 := fun n ↦ (n : ℝ≥0)
  have ht : Tendsto t atTop atTop := tendsto_natCast_atTop_atTop
  choose x hx using fun n : ℕ ↦ h𝒟_ne K hK_mem (θ₁ (-(t n : ℝ)) ω₁) (θ₂ (-(t n : ℝ)) ω₂)
  obtain ⟨a, φ, hφ, ha⟩ := h𝒟_ac ω₁ ω₂ K hK_mem t ht x hx
  exact ⟨a, mem_pullbackRandomOmegaLimit_of_tendsto (ht.comp hφ.tendsto_atTop)
    (fun n ↦ hx (φ n)) ha⟩

private lemma pullbackRandomOmegaLimit_subset_absorbing
    (hK_abs : IsPullbackAbsorbing θ₁ θ₂ Φ 𝒟 K) (hK_closed : ∀ ω₁ ω₂, IsClosed (K ω₁ ω₂))
    (ω₁ : Ω₁) (ω₂ : Ω₂) : pullbackRandomOmegaLimit θ₁ θ₂ Φ K ω₁ ω₂ ⊆ K ω₁ ω₂ := by
  obtain ⟨T, _, hT⟩ := hK_abs.absorbs ω₁ ω₂ hK_abs.mem; rw [pullbackRandomOmegaLimit_def]
  exact (iInter_subset _ T).trans (closure_minimal (iUnion₂_subset fun t ht ↦ hT t ht)
    (hK_closed ω₁ ω₂))

private lemma isCompact_pullbackRandomOmegaLimit (hK_mem : K ∈ 𝒟)
    (h𝒟_ac : IsPullbackAsymptoticallyCompact θ₁ θ₂ Φ 𝒟) (ω₁ : Ω₁) (ω₂ : Ω₂) :
    IsCompact (pullbackRandomOmegaLimit θ₁ θ₂ Φ K ω₁ ω₂) := by
  refine isCompact_iff_isSeqCompact.mpr fun y hy ↦ ?_
  obtain ⟨t, ht, x, hx, hdist⟩ := exists_seq_dist_lt_of_mem_pullbackRandomOmegaLimit hy
  obtain ⟨a, φ, hφ, ha⟩ := h𝒟_ac ω₁ ω₂ K hK_mem t
    (tendsto_atTop_mono ht tendsto_natCast_atTop_atTop) x hx
  have hyφ : Tendsto (fun n ↦ y (φ n)) atTop (𝓝 a) := tendsto_of_tendsto_of_dist ha
    (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hdist (φ n)).le)
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop))
  exact ⟨a, (isClosed_pullbackRandomOmegaLimit θ₁ θ₂ Φ K ω₁ ω₂).mem_of_tendsto hyφ
    (Eventually.of_forall fun n ↦ hy (φ n)), φ, hφ, hyφ⟩

end CoreHelpers

section CocycleHelpers

variable {Ω₁ Ω₂ X : Type*} [MeasurableSpace Ω₂] [MetricSpace X] [MeasurableSpace X]
  {θ₁ : ℝ → Ω₁ → Ω₁} {θ₂ : ℝ → Ω₂ → Ω₂} {Φ : ℝ≥0 → Ω₁ → Ω₂ → X → X}
  {𝒟 : Set (Ω₁ → Ω₂ → Set X)} {K : Ω₁ → Ω₂ → Set X}

private lemma invariant_pullbackRandomOmegaLimit
    (hθ₁ : IsParametricFlow θ₁) (hθ₂ : IsParametricFlow θ₂)
    (hΦ : IsContinuousCocycle θ₁ θ₂ Φ) (hK_mem : K ∈ 𝒟)
    (h𝒟_ac : IsPullbackAsymptoticallyCompact θ₁ θ₂ Φ 𝒟)
    (t : ℝ≥0) (ω₁ : Ω₁) (ω₂ : Ω₂) :
    Φ t ω₁ ω₂ '' pullbackRandomOmegaLimit θ₁ θ₂ Φ K ω₁ ω₂ =
      pullbackRandomOmegaLimit θ₁ θ₂ Φ K (θ₁ (t : ℝ) ω₁) (θ₂ (t : ℝ) ω₂) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    rcases mem_pullbackRandomOmegaLimit_iff_seq.mp hz with ⟨s, hs, x, hx, hz_lim⟩
    let u : ℕ → ℝ≥0 := fun n ↦ t + s n
    have hx' : ∀ n, x n ∈ K (θ₁ (-(u n : ℝ)) (θ₁ (t : ℝ) ω₁))
        (θ₂ (-(u n : ℝ)) (θ₂ (t : ℝ) ω₂)) := fun n ↦ by
      rw [flow_neg_add_left hθ₁ t (s n) ω₁, flow_neg_add_left hθ₂ t (s n) ω₂]; exact hx n
    have h_eq : ∀ n, Φ (u n) (θ₁ (-(u n : ℝ)) (θ₁ (t : ℝ) ω₁))
        (θ₂ (-(u n : ℝ)) (θ₂ (t : ℝ) ω₂)) (x n) =
        Φ t ω₁ ω₂ (Φ (s n) (θ₁ (-(s n : ℝ)) ω₁) (θ₂ (-(s n : ℝ)) ω₂) (x n)) := fun n ↦ by
      rw [flow_neg_add_left hθ₁ t (s n) ω₁, flow_neg_add_left hθ₂ t (s n) ω₂]
      dsimp [u]; rw [hΦ.map_add, hθ₁.map_neg_cancel, hθ₂.map_neg_cancel]
    exact mem_pullbackRandomOmegaLimit_of_tendsto (tendsto_atTop_mono (fun _ ↦ le_add_self) hs) hx'
      ((((hΦ.continuous t ω₁ ω₂).tendsto z).comp hz_lim).congr fun n ↦ (h_eq n).symm)
  · intro y hy
    rcases mem_pullbackRandomOmegaLimit_iff_seq.mp hy with ⟨u, hu, x, hx, hy_lim⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.eventually (eventually_ge_atTop t))
    let s : ℕ → ℝ≥0 := fun n ↦ u (n + N) - t
    have hs_add : ∀ n, t + s n = u (n + N) := fun n ↦ add_tsub_cancel_of_le (hN (n + N) (by omega))
    have hs_top : Tendsto s atTop atTop := tendsto_atTop.mpr fun b ↦ by
      simp only [tendsto_atTop, eventually_atTop] at hu
      obtain ⟨M, hM⟩ := hu (t + b)
      exact eventually_atTop.mpr
        ⟨M, fun n hn ↦ le_tsub_of_add_le_left (hM (n + N) (Nat.le_add_right_of_le hn))⟩
    have hshift₁ : ∀ n, θ₁ (-(u (n + N) : ℝ)) (θ₁ (t : ℝ) ω₁) = θ₁ (-(s n : ℝ)) ω₁ := fun n ↦ by
      simpa [hs_add n] using flow_neg_add_left hθ₁ t (s n) ω₁
    have hshift₂ : ∀ n, θ₂ (-(u (n + N) : ℝ)) (θ₂ (t : ℝ) ω₂) = θ₂ (-(s n : ℝ)) ω₂ := fun n ↦ by
      simpa [hs_add n] using flow_neg_add_left hθ₂ t (s n) ω₂
    have hx' : ∀ n, x (n + N) ∈ K (θ₁ (-(s n : ℝ)) ω₁) (θ₂ (-(s n : ℝ)) ω₂) := fun n ↦ by
      rw [← hshift₁ n, ← hshift₂ n]; exact hx (n + N)
    obtain ⟨z, φ, hφ, hz_lim⟩ := h𝒟_ac ω₁ ω₂ K hK_mem s hs_top (fun n ↦ x (n + N)) hx'
    have h_eq : ∀ n, Φ t ω₁ ω₂ (Φ (s (φ n)) (θ₁ (-(s (φ n) : ℝ)) ω₁) (θ₂ (-(s (φ n) : ℝ)) ω₂)
          (x (φ n + N))) = Φ (u (φ n + N)) (θ₁ (-(u (φ n + N) : ℝ)) (θ₁ (t : ℝ) ω₁))
          (θ₂ (-(u (φ n + N) : ℝ)) (θ₂ (t : ℝ) ω₂)) (x (φ n + N)) := fun n ↦ by
      rw [hshift₁ (φ n), hshift₂ (φ n), ← hs_add (φ n), hΦ.map_add,
        hθ₁.map_neg_cancel, hθ₂.map_neg_cancel]
    exact ⟨z, mem_pullbackRandomOmegaLimit_of_tendsto (hs_top.comp hφ.tendsto_atTop)
      (fun n ↦ hx' (φ n)) hz_lim, tendsto_nhds_unique
        ((((hΦ.continuous t ω₁ ω₂).tendsto z).comp hz_lim).congr h_eq)
        (((tendsto_add_atTop_iff_nat N).mpr hy_lim).comp hφ.tendsto_atTop)⟩

private lemma attracts_pullbackRandomOmegaLimit
    (hθ₁ : IsParametricFlow θ₁) (hθ₂ : IsParametricFlow θ₂)
    (hΦ : IsContinuousCocycle θ₁ θ₂ Φ) (hK_abs : IsPullbackAbsorbing θ₁ θ₂ Φ 𝒟 K)
    (h𝒟_ac : IsPullbackAsymptoticallyCompact θ₁ θ₂ Φ 𝒟)
    {B : Ω₁ → Ω₂ → Set X} (hB : B ∈ 𝒟) (ω₁ : Ω₁) (ω₂ : Ω₂) :
    Tendsto (fun t : ℝ≥0 ↦ Metric.hausdorffESemidist
      (Φ t (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂) '' B (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂))
      (pullbackRandomOmegaLimit θ₁ θ₂ Φ K ω₁ ω₂)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]; intro ε hε; by_contra h_not
  rw [eventually_atTop] at h_not; push Not at h_not
  have h_ex : ∀ k : ℕ, ∃ z ∈ K (θ₁ (-(k : ℝ)) ω₁) (θ₂ (-(k : ℝ)) ω₂),
      ε < Metric.infEDist (Φ (k : ℝ≥0) (θ₁ (-(k : ℝ)) ω₁) (θ₂ (-(k : ℝ)) ω₂) z)
        (pullbackRandomOmegaLimit θ₁ θ₂ Φ K ω₁ ω₂) := fun k ↦ by
    obtain ⟨T_k, _, hT_k⟩ := hK_abs.absorbs (θ₁ (-(k : ℝ)) ω₁) (θ₂ (-(k : ℝ)) ω₂) hB
    rcases h_not ((k : ℝ≥0) + T_k) with ⟨t, ht_le, hlt⟩
    rcases Metric.lt_hausdorffESemidist_iff.mp hlt with ⟨_, ⟨x, hx, rfl⟩, hinf⟩
    let s : ℝ≥0 := t - (k : ℝ≥0)
    have ht_eq : (k : ℝ≥0) + s = t := add_tsub_cancel_of_le (le_trans le_self_add ht_le)
    have hshift₁ : θ₁ (-(s : ℝ)) (θ₁ (-(k : ℝ)) ω₁) = θ₁ (-(t : ℝ)) ω₁ := by
      simpa [ht_eq] using flow_neg_sub_add hθ₁ (k : ℝ≥0) s ω₁
    have hshift₂ : θ₂ (-(s : ℝ)) (θ₂ (-(k : ℝ)) ω₂) = θ₂ (-(t : ℝ)) ω₂ := by
      simpa [ht_eq] using flow_neg_sub_add hθ₂ (k : ℝ≥0) s ω₂
    let z : X := Φ s (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂) x
    have hzK : z ∈ K (θ₁ (-(k : ℝ)) ω₁) (θ₂ (-(k : ℝ)) ω₂) :=
      hT_k s (le_tsub_of_add_le_left ht_le) ⟨x, by rwa [hshift₁, hshift₂], by rw [hshift₁, hshift₂]⟩
    have hc₁ : θ₁ (s : ℝ) (θ₁ (-(t : ℝ)) ω₁) = θ₁ (-(k : ℝ)) ω₁ := by
      simpa [ht_eq] using flow_neg_add_cancel hθ₁ (k : ℝ≥0) s ω₁
    have hc₂ : θ₂ (s : ℝ) (θ₂ (-(t : ℝ)) ω₂) = θ₂ (-(k : ℝ)) ω₂ := by
      simpa [ht_eq] using flow_neg_add_cancel hθ₂ (k : ℝ≥0) s ω₂
    have hΦ_eq : Φ (k : ℝ≥0) (θ₁ (-(k : ℝ)) ω₁) (θ₂ (-(k : ℝ)) ω₂) z =
        Φ t (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂) x := by
      dsimp [z]; rw [← hc₁, ← hc₂, ← hΦ.map_add, ht_eq]
    exact ⟨z, hzK, hΦ_eq ▸ hinf⟩
  choose z hzK hz_gt using h_ex
  obtain ⟨a, φ, hφ, ha_lim⟩ := h𝒟_ac ω₁ ω₂ K hK_abs.mem (fun k ↦ (k : ℝ≥0))
    tendsto_natCast_atTop_atTop z hzK
  have ha_mem : a ∈ pullbackRandomOmegaLimit θ₁ θ₂ Φ K ω₁ ω₂ :=
    mem_pullbackRandomOmegaLimit_of_tendsto (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
      (fun n ↦ hzK (φ n)) ha_lim
  obtain ⟨k, hk⟩ := (EMetric.tendsto_nhds.mp ha_lim ε hε).exists
  exact not_lt_of_ge (Metric.infEDist_le_edist_of_mem ha_mem) (hk.trans (hz_gt (φ k)))

end CocycleHelpers

section PolishExistence

variable {Ω₁ Ω₂ X : Type*} [MeasurableSpace Ω₂] {P : Measure Ω₂}
  [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
  [MeasurableSpace X] [BorelSpace X]
  {θ₁ : ℝ → Ω₁ → Ω₁} {θ₂ : ℝ → Ω₂ → Ω₂} {Φ : ℝ≥0 → Ω₁ → Ω₂ → X → X}
  {𝒟 : Set (Ω₁ → Ω₂ → Set X)} {K : Ω₁ → Ω₂ → Set X}

private lemma nullMeasurable_pullbackRandomOmegaLimit
    (hθ₁ : IsParametricFlow θ₁) (hθ₂ : IsMeasurableParametricFlow θ₂ P)
    (hΦ : IsContinuousCocycle θ₁ θ₂ Φ) (hK_abs : IsPullbackAbsorbing θ₁ θ₂ Φ 𝒟 K)
    (hK_meas : IsNullMeasurableRandomSet P K) (h𝒟_ac : IsPullbackAsymptoticallyCompact θ₁ θ₂ Φ 𝒟)
    (hA_inv : ∀ (t : ℝ≥0) (ω₁ : Ω₁) (ω₂ : Ω₂),
      Φ t ω₁ ω₂ '' pullbackRandomOmegaLimit θ₁ θ₂ Φ K ω₁ ω₂ =
        pullbackRandomOmegaLimit θ₁ θ₂ Φ K (θ₁ (t : ℝ) ω₁) (θ₂ (t : ℝ) ω₂))
    (hA_sub_K : ∀ ω₁ ω₂, pullbackRandomOmegaLimit θ₁ θ₂ Φ K ω₁ ω₂ ⊆ K ω₁ ω₂)
    (hA_ne : IsNonemptyFamily (pullbackRandomOmegaLimit θ₁ θ₂ Φ K)) (x : X) (ω₁ : Ω₁) :
    NullMeasurable (fun ω₂ ↦ Metric.infDist x (pullbackRandomOmegaLimit θ₁ θ₂ Φ K ω₁ ω₂)) P := by
  let F : ℕ → Ω₂ → Set X := fun n ω₂ ↦ closure (Φ (n : ℝ≥0) (θ₁ (-(n : ℝ)) ω₁)
    (θ₂ (-(n : ℝ)) ω₂) '' K (θ₁ (-(n : ℝ)) ω₁) (θ₂ (-(n : ℝ)) ω₂))
  have hF_meas : ∀ n : ℕ, NullMeasurable (fun ω₂ ↦ Metric.infDist x (F n ω₂)) P := fun n ↦ by
    let M : Ω₂ → Set X := fun ω₂ ↦ K (θ₁ (-(n : ℝ)) ω₁) (θ₂ (-(n : ℝ)) ω₂)
    obtain ⟨s, hs_meas, hs_mem, hs_dense⟩ := exists_nullMeasurable_castaing_selectors
      (fun ω₂ ↦ hK_meas.isClosed (θ₁ (-(n : ℝ)) ω₁) (θ₂ (-(n : ℝ)) ω₂))
      (fun ω₂ ↦ hK_meas.nonempty (θ₁ (-(n : ℝ)) ω₁) (θ₂ (-(n : ℝ)) ω₂))
      fun y ↦ (hK_meas.nullMeasurable_infDist y (θ₁ (-(n : ℝ)) ω₁)).comp_quasiMeasurePreserving
        (hθ₂.quasiMeasurePreserving (-(n : ℝ)))
    let f : ℕ → Ω₂ → X := fun k ω₂ ↦
      Φ (n : ℝ≥0) (θ₁ (-(n : ℝ)) ω₁) (θ₂ (-(n : ℝ)) ω₂) (s k ω₂)
    have hid : @Measurable (NullMeasurableSpace Ω₂ P) Ω₂ _ _ id := fun _ hs ↦ hs.nullMeasurableSet
    have hf_meas : ∀ k, @Measurable (NullMeasurableSpace Ω₂ P) X _ _ (f k) := fun k ↦
      (hΦ.measurable (θ₁ (-(n : ℝ)) ω₁)).comp (measurable_const.prodMk
        (((hθ₂.measurable (-(n : ℝ))).comp hid).prodMk (hs_meas k).measurable'))
    have h_inf_eq : ∀ ω₂, Metric.infDist x (F n ω₂) = (⨅ k : ℕ, edist x (f k ω₂)).toReal :=
      fun ω₂ ↦ by
        have h_cl : Metric.infDist x (F n ω₂) = (Metric.infEDist x
            (Φ (n : ℝ≥0) (θ₁ (-(n : ℝ)) ω₁) (θ₂ (-(n : ℝ)) ω₂) '' M ω₂)).toReal := by
          dsimp [F, M]; rw [Metric.infDist_closure, Metric.infDist]
        have h_edist : Metric.infEDist x
            (Φ (n : ℝ≥0) (θ₁ (-(n : ℝ)) ω₁) (θ₂ (-(n : ℝ)) ω₂) '' M ω₂) =
            Metric.infEDist x (Set.range fun k ↦ f k ω₂) := by
          refine le_antisymm
            (Metric.infEDist_anti (by rintro _ ⟨k, rfl⟩; exact ⟨s k ω₂, hs_mem k ω₂, rfl⟩)) ?_
          rw [← Metric.infEDist_closure]; refine Metric.infEDist_anti ?_
          calc Φ (n : ℝ≥0) (θ₁ (-(n : ℝ)) ω₁) (θ₂ (-(n : ℝ)) ω₂) '' M ω₂
            _ = Φ (n : ℝ≥0) (θ₁ (-(n : ℝ)) ω₁) (θ₂ (-(n : ℝ)) ω₂) ''
                closure (Set.range fun k ↦ s k ω₂) := by rw [← hs_dense ω₂]
            _ ⊆ closure (Φ (n : ℝ≥0) (θ₁ (-(n : ℝ)) ω₁) (θ₂ (-(n : ℝ)) ω₂) ''
                Set.range fun k ↦ s k ω₂) := image_closure_subset_closure_image
                (hΦ.continuous (n : ℝ≥0) (θ₁ (-(n : ℝ)) ω₁) (θ₂ (-(n : ℝ)) ω₂))
            _ = closure (Set.range fun k ↦ f k ω₂) := by congr 1; ext y; simp [f]
        rw [h_cl, h_edist, Metric.infEDist, iInf_range]
    change @Measurable (NullMeasurableSpace Ω₂ P) ℝ _ _ _; rw [funext h_inf_eq]
    exact ENNReal.measurable_toReal.comp
      (Measurable.iInf fun k ↦ (measurable_edist_right (x := x)).comp (hf_meas k))
  have h_tendsto : ∀ ω₂, Tendsto (fun n : ℕ ↦ Metric.infDist x (F n ω₂)) atTop
      (𝓝 (Metric.infDist x (pullbackRandomOmegaLimit θ₁ θ₂ Φ K ω₁ ω₂))) := fun ω₂ ↦ by
    have hA_sub_F : ∀ n : ℕ, pullbackRandomOmegaLimit θ₁ θ₂ Φ K ω₁ ω₂ ⊆ F n ω₂ := fun n ↦ by
      have h_eq := hA_inv (n : ℝ≥0) (θ₁ (-(n : ℝ)) ω₁) (θ₂ (-(n : ℝ)) ω₂)
      simp only [NNReal.coe_natCast] at h_eq
      rw [hθ₁.map_neg_cancel, hθ₂.isParametricFlow.map_neg_cancel] at h_eq
      exact h_eq.symm.trans_subset ((image_mono (hA_sub_K _ _)).trans subset_closure)
    have h_le : ∀ n : ℕ, Metric.infDist x (F n ω₂) ≤
        Metric.infDist x (pullbackRandomOmegaLimit θ₁ θ₂ Φ K ω₁ ω₂) := fun n ↦
      Metric.infDist_le_infDist_of_subset (hA_sub_F n) (hA_ne ω₁ ω₂)
    by_contra h_not; rw [Metric.tendsto_atTop] at h_not; push Not at h_not
    obtain ⟨ε, hε, h_freq⟩ := h_not
    have h_gt : ∀ N : ℕ, ∃ n ≥ N, Metric.infDist x (F n ω₂) ≤
        Metric.infDist x (pullbackRandomOmegaLimit θ₁ θ₂ Φ K ω₁ ω₂) - ε := fun N ↦ by
      obtain ⟨n, hn, hdist⟩ := h_freq N; refine ⟨n, hn, ?_⟩
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (h_le n)), neg_sub] at hdist; linarith
    have h_subseq : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, Metric.infDist x (F (φ k) ω₂) ≤
        Metric.infDist x (pullbackRandomOmegaLimit θ₁ θ₂ Φ K ω₁ ω₂) - ε := by
      let φ : ℕ → ℕ := Nat.rec (h_gt 0).choose fun _ prev ↦ (h_gt (prev + 1)).choose
      refine ⟨φ, strictMono_nat_of_lt_succ fun k ↦
        Nat.lt_of_succ_le (h_gt (φ k + 1)).choose_spec.1, fun k ↦ ?_⟩
      cases k with
      | zero => exact (h_gt 0).choose_spec.2
      | succ k => exact (h_gt (φ k + 1)).choose_spec.2
    obtain ⟨φ, hφ_mono, hφ_le⟩ := h_subseq
    have h_ex_z : ∀ k : ℕ, ∃ z ∈ K (θ₁ (-(φ k : ℝ)) ω₁) (θ₂ (-(φ k : ℝ)) ω₂),
        dist x (Φ (φ k : ℝ≥0) (θ₁ (-(φ k : ℝ)) ω₁) (θ₂ (-(φ k : ℝ)) ω₂) z) <
          Metric.infDist x (pullbackRandomOmegaLimit θ₁ θ₂ Φ K ω₁ ω₂) - ε / 2 := fun k ↦ by
      have hcl : Metric.infDist x (F (φ k) ω₂) = Metric.infDist x
          (Φ (φ k : ℝ≥0) (θ₁ (-(φ k : ℝ)) ω₁) (θ₂ (-(φ k : ℝ)) ω₂) ''
            K (θ₁ (-(φ k : ℝ)) ω₁) (θ₂ (-(φ k : ℝ)) ω₂)) := by
        dsimp [F]; exact Metric.infDist_closure
      have h_lt : Metric.infDist x (Φ (φ k : ℝ≥0) (θ₁ (-(φ k : ℝ)) ω₁) (θ₂ (-(φ k : ℝ)) ω₂) ''
            K (θ₁ (-(φ k : ℝ)) ω₁) (θ₂ (-(φ k : ℝ)) ω₂)) <
          Metric.infDist x (pullbackRandomOmegaLimit θ₁ θ₂ Φ K ω₁ ω₂) - ε / 2 := by
        linarith [hφ_le k]
      obtain ⟨_, ⟨z, hzK, rfl⟩, hz_lt⟩ :=
        (Metric.infDist_lt_iff ((hK_meas.nonempty _ _).image _)).mp h_lt
      exact ⟨z, hzK, hz_lt⟩
    choose z hzK hz_dist using h_ex_z
    obtain ⟨a, ψ, hψ_mono, ha_lim⟩ := h𝒟_ac ω₁ ω₂ K hK_abs.mem (fun k ↦ (φ k : ℝ≥0))
      (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop) z hzK
    have ha_mem : a ∈ pullbackRandomOmegaLimit θ₁ θ₂ Φ K ω₁ ω₂ :=
      mem_pullbackRandomOmegaLimit_of_tendsto
        (tendsto_natCast_atTop_atTop.comp (hφ_mono.comp hψ_mono).tendsto_atTop)
        (fun n ↦ hzK (ψ n)) ha_lim
    have hle_lim : dist x a ≤ Metric.infDist x (pullbackRandomOmegaLimit θ₁ θ₂ Φ K ω₁ ω₂) - ε / 2 :=
      le_of_tendsto ((continuous_const.dist continuous_id).continuousAt.tendsto.comp ha_lim)
        (Eventually.of_forall fun n ↦ (hz_dist (ψ n)).le)
    linarith [Metric.infDist_le_dist_of_mem (x := x) ha_mem]
  exact measurable_of_tendsto_metrizable (fun n ↦ (hF_meas n).measurable')
    (tendsto_pi_nhds.mpr h_tendsto)

/-- **Existence of $\mathcal{D}(X)$-pullback attractors**: `pullbackRandomOmegaLimit θ₁ θ₂ Φ K`
is a `𝒟`-pullback attractor under the standard Polish-space cocycle and absorption-compactness
hypotheses. -/
theorem isPullbackAttractor_pullbackRandomOmegaLimit
    (hθ₁ : IsParametricFlow θ₁) (hθ₂ : IsMeasurableParametricFlow θ₂ P)
    (hΦ : IsContinuousCocycle θ₁ θ₂ Φ) (h𝒟_closed : IsInclusionClosed 𝒟)
    (h𝒟_ne : ∀ D ∈ 𝒟, IsNonemptyFamily D) (hK_abs : IsPullbackAbsorbing θ₁ θ₂ Φ 𝒟 K)
    (hK_meas : IsNullMeasurableRandomSet P K)
    (h𝒟_ac : IsPullbackAsymptoticallyCompact θ₁ θ₂ Φ 𝒟) :
    IsPullbackAttractor P θ₁ θ₂ Φ 𝒟 (pullbackRandomOmegaLimit θ₁ θ₂ Φ K) := by
  have hA_ne := nonempty_pullbackRandomOmegaLimit h𝒟_ne hK_abs.mem h𝒟_ac
  have hA_sub := pullbackRandomOmegaLimit_subset_absorbing hK_abs hK_meas.isClosed
  have hA_inv := invariant_pullbackRandomOmegaLimit hθ₁ hθ₂.isParametricFlow hΦ hK_abs.mem h𝒟_ac
  refine ⟨h𝒟_closed K hK_abs.mem _ hA_ne hA_sub,
    ⟨fun ω₁ ω₂ ↦ ⟨isClosed_pullbackRandomOmegaLimit θ₁ θ₂ Φ K ω₁ ω₂, hA_ne ω₁ ω₂⟩,
      nullMeasurable_pullbackRandomOmegaLimit hθ₁ hθ₂ hΦ hK_abs hK_meas h𝒟_ac hA_inv
        hA_sub hA_ne⟩,
    fun ω₁ ω₂ ↦ isCompact_pullbackRandomOmegaLimit hK_abs.mem h𝒟_ac ω₁ ω₂, hA_inv,
    fun B hB ω₁ ω₂ ↦ attracts_pullbackRandomOmegaLimit hθ₁ hθ₂.isParametricFlow hΦ hK_abs
      h𝒟_ac hB ω₁ ω₂⟩

/-- **Existence and uniqueness of $\mathcal{D}(X)$-pullback attractors**: under the hypotheses of
`PaperLib.Dynamics.isPullbackAttractor_pullbackRandomOmegaLimit`, there exists a unique
`𝒟`-pullback attractor for `(P, θ₁, θ₂, Φ)`, namely `pullbackRandomOmegaLimit θ₁ θ₂ Φ K`. -/
theorem existsUnique_isPullbackAttractor
    (hθ₁ : IsParametricFlow θ₁) (hθ₂ : IsMeasurableParametricFlow θ₂ P)
    (hΦ : IsContinuousCocycle θ₁ θ₂ Φ) (h𝒟_closed : IsInclusionClosed 𝒟)
    (h𝒟_ne : ∀ D ∈ 𝒟, IsNonemptyFamily D) (hK_abs : IsPullbackAbsorbing θ₁ θ₂ Φ 𝒟 K)
    (hK_meas : IsNullMeasurableRandomSet P K)
    (h𝒟_ac : IsPullbackAsymptoticallyCompact θ₁ θ₂ Φ 𝒟) :
    ∃! A : Ω₁ → Ω₂ → Set X, IsPullbackAttractor P θ₁ θ₂ Φ 𝒟 A :=
  let hA := isPullbackAttractor_pullbackRandomOmegaLimit hθ₁ hθ₂ hΦ h𝒟_closed h𝒟_ne hK_abs
    hK_meas h𝒟_ac
  ⟨pullbackRandomOmegaLimit θ₁ θ₂ Φ K, hA,
    fun _ hA' ↦ hA'.eq_of_isPullbackAttractor hθ₁ hθ₂.isParametricFlow hA⟩

/-- Any `𝒟`-pullback attractor under the existence hypotheses coincides with
`pullbackRandomOmegaLimit θ₁ θ₂ Φ K`. -/
theorem IsPullbackAttractor.eq_pullbackRandomOmegaLimit
    (hθ₁ : IsParametricFlow θ₁) (hθ₂ : IsMeasurableParametricFlow θ₂ P)
    (hΦ : IsContinuousCocycle θ₁ θ₂ Φ) (h𝒟_closed : IsInclusionClosed 𝒟)
    (h𝒟_ne : ∀ D ∈ 𝒟, IsNonemptyFamily D) (hK_abs : IsPullbackAbsorbing θ₁ θ₂ Φ 𝒟 K)
    (hK_meas : IsNullMeasurableRandomSet P K)
    (h𝒟_ac : IsPullbackAsymptoticallyCompact θ₁ θ₂ Φ 𝒟)
    {A : Ω₁ → Ω₂ → Set X} (hA : IsPullbackAttractor P θ₁ θ₂ Φ 𝒟 A) :
    A = pullbackRandomOmegaLimit θ₁ θ₂ Φ K :=
  hA.eq_of_isPullbackAttractor hθ₁ hθ₂.isParametricFlow
    (isPullbackAttractor_pullbackRandomOmegaLimit hθ₁ hθ₂ hΦ h𝒟_closed h𝒟_ne hK_abs hK_meas
      h𝒟_ac)

end PolishExistence

end Existence

end PullbackAttractorTheorem

/-! ### Non-vacuity and inclusion-closure sharpness witnesses -/

section Witnesses

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

/-- Exponential contraction cocycle `Φ t _ _ x = Real.exp (-t) * x` on `ℝ`. -/
@[expose] noncomputable def expContractionCocycle (t : ℝ≥0) (_ _ : Unit) (x : ℝ) : ℝ :=
  Real.exp (-(t : ℝ)) * x

lemma expContractionCocycle_def :
    expContractionCocycle = fun (t : ℝ≥0) (_ _ : Unit) (x : ℝ) ↦ Real.exp (-(t : ℝ)) * x := rfl

@[simp, grind =] lemma expContractionCocycle_apply (t : ℝ≥0) (ω₁ ω₂ : Unit) (x : ℝ) :
    expContractionCocycle t ω₁ ω₂ x = Real.exp (-(t : ℝ)) * x := rfl

/-- Universe of nonempty pointwise-bounded subset families `Unit → Unit → Set ℝ`. -/
@[expose] def boundedNonemptyFamilySet : Set (Unit → Unit → Set ℝ) :=
  {D | IsNonemptyFamily D ∧ ∀ ω₁ ω₂, Bornology.IsBounded (D ω₁ ω₂)}

@[grind =] lemma mem_boundedNonemptyFamilySet_iff {D : Unit → Unit → Set ℝ} :
    D ∈ boundedNonemptyFamilySet ↔
      IsNonemptyFamily D ∧ ∀ ω₁ ω₂, Bornology.IsBounded (D ω₁ ω₂) := Iff.rfl

private lemma isMeasurableParametricFlow_unit (P : Measure Unit) :
    IsMeasurableParametricFlow (fun (_ : ℝ) (ω : Unit) ↦ ω) P :=
  ⟨isParametricFlow_id Unit, measurable_snd, fun _ ↦ MeasurePreserving.id P⟩

private lemma isContinuousCocycle_expContractionCocycle :
    IsContinuousCocycle (fun (_ : ℝ) (ω : Unit) ↦ ω) (fun (_ : ℝ) (ω : Unit) ↦ ω)
      expContractionCocycle := by
  refine ⟨fun _ ↦ ?_, fun _ _ _ ↦ by simp, fun t τ _ _ x ↦ ?_,
    fun t _ _ ↦ continuous_const.mul continuous_id⟩
  · exact (Real.continuous_exp.comp (NNReal.continuous_coe.comp continuous_fst).neg).mul
      (continuous_snd.comp continuous_snd) |>.measurable
  · simp only [expContractionCocycle_apply, NNReal.coe_add, neg_add, Real.exp_add]; ring

private lemma isNullMeasurableRandomSet_const {Ω₁ Ω₂ X : Type*} [MeasurableSpace Ω₂]
    [PseudoMetricSpace X] (P : Measure Ω₂) {S : Set X} (hS_closed : IsClosed S)
    (hS_ne : S.Nonempty) : IsNullMeasurableRandomSet P (fun (_ : Ω₁) (_ : Ω₂) ↦ S) :=
  ⟨fun _ _ ↦ ⟨hS_closed, hS_ne⟩, fun _ _ ↦ measurable_const.nullMeasurable⟩

private lemma expContractionCocycle_tendsto_zero {t : ℕ → ℝ≥0} (ht : Tendsto t atTop atTop)
    {x : ℕ → ℝ} {R : ℝ} (hx : ∀ n, |x n| ≤ R) :
    Tendsto (fun n ↦ Real.exp (-(t n : ℝ)) * x n) atTop (𝓝 0) := by
  have ht_real : Tendsto (fun n ↦ (t n : ℝ)) atTop atTop := tendsto_atTop.mpr fun b ↦ by
    simp only [tendsto_atTop, eventually_atTop] at ht; obtain ⟨N, hN⟩ := ht (Real.toNNReal b)
    exact eventually_atTop.mpr ⟨N, fun n hn ↦ Real.toNNReal_le_iff_le_coe.mp (hN n hn)⟩
  refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht_real)).mul_const (max R 0))
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left ((hx n).trans (le_max_left R 0)) (Real.exp_pos _).le

/-- Positive non-vacuity witness: `expContractionCocycle` on `ℝ` with `boundedNonemptyFamilySet`
admits the pullback attractor `fun _ _ ↦ {0}`. -/
theorem isPullbackAttractor_expContractionCocycle_singleton_zero :
    IsPullbackAttractor (Measure.dirac ()) (fun (_ : ℝ) (ω : Unit) ↦ ω)
      (fun (_ : ℝ) (ω : Unit) ↦ ω) expContractionCocycle boundedNonemptyFamilySet
      (fun _ _ ↦ ({0} : Set ℝ)) := by
  refine ⟨⟨fun _ _ ↦ singleton_nonempty 0, fun _ _ ↦ Bornology.isBounded_singleton⟩,
    isNullMeasurableRandomSet_const (Measure.dirac ()) isClosed_singleton (singleton_nonempty 0),
    fun _ _ ↦ isCompact_singleton, fun t _ _ ↦ by ext y; simp, fun B hB _ _ ↦ ?_⟩
  obtain ⟨R, hR⟩ := (hB.2 () ()).subset_closedBall 0
  have h0 : ENNReal.ofReal 0 = 0 := ENNReal.ofReal_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h0 ▸ (ENNReal.continuous_ofReal.tendsto 0).comp (by simpa using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (NNReal.tendsto_coe_atTop.mpr tendsto_id))).mul_const (max R 0)))
    (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun t ↦
      Metric.hausdorffESemidist_le_iff.mpr ?_)
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.infEDist_singleton, edist_dist, Real.dist_eq, sub_zero, expContractionCocycle_apply,
    abs_mul, abs_of_pos (Real.exp_pos _)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    ((mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_left R 0)) (Real.exp_pos _).le)

/-- Positive non-vacuity witness: `expContractionCocycle` on `ℝ` with `boundedNonemptyFamilySet`
has unique pullback attractor `fun _ _ ↦ {0}`. -/
theorem existsUnique_isPullbackAttractor_expContractionCocycle :
    ∃! A : Unit → Unit → Set ℝ,
      IsPullbackAttractor (Measure.dirac ()) (fun (_ : ℝ) (ω : Unit) ↦ ω)
        (fun (_ : ℝ) (ω : Unit) ↦ ω) expContractionCocycle boundedNonemptyFamilySet A :=
  ⟨fun _ _ ↦ {0}, isPullbackAttractor_expContractionCocycle_singleton_zero,
    fun _ hA ↦ hA.eq_of_isPullbackAttractor (isParametricFlow_id Unit) (isParametricFlow_id Unit)
      isPullbackAttractor_expContractionCocycle_singleton_zero⟩

/-- Identification of the random $\omega$-limit set of `Set.Icc (-1) 1` for
`expContractionCocycle` as `fun _ _ ↦ {0}`. -/
theorem pullbackRandomOmegaLimit_expContractionCocycle :
    pullbackRandomOmegaLimit (fun (_ : ℝ) (ω : Unit) ↦ ω) (fun (_ : ℝ) (ω : Unit) ↦ ω)
      expContractionCocycle (fun _ _ ↦ Set.Icc (-1 : ℝ) 1) = fun _ _ ↦ ({0} : Set ℝ) := by
  have hK_abs : IsPullbackAbsorbing (fun (_ : ℝ) (ω : Unit) ↦ ω) (fun (_ : ℝ) (ω : Unit) ↦ ω)
      expContractionCocycle boundedNonemptyFamilySet (fun _ _ ↦ Set.Icc (-1 : ℝ) 1) := by
    refine ⟨⟨fun _ _ ↦ ⟨0, by norm_num⟩, fun _ _ ↦ Metric.isBounded_Icc _ _⟩, fun _ _ B hB ↦ ?_⟩
    obtain ⟨R, hR⟩ := (hB.2 () ()).subset_closedBall 0; let M : ℝ := max R 0
    refine ⟨⟨max (Real.log (M + 1)) 1, by positivity⟩,
      by change (0 : ℝ) < max (Real.log (M + 1)) 1; positivity, fun t ht ↦ ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hexp_ge : M + 1 ≤ Real.exp (t : ℝ) := by
      simpa [Real.exp_log (by positivity : 0 < M + 1)] using
        Real.exp_le_exp.mpr ((le_max_left _ 1).trans (NNReal.coe_le_coe.mpr ht))
    have hx_abs : |x| ≤ M := (mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_left R 0)
    have hmul : Real.exp (-(t : ℝ)) * |x| ≤ 1 := by
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]; linarith
    rw [expContractionCocycle_apply]
    exact abs_le.mp (by rw [abs_mul, abs_of_pos (Real.exp_pos _)]; exact hmul)
  have h_ac : IsPullbackAsymptoticallyCompact (fun (_ : ℝ) (ω : Unit) ↦ ω)
      (fun (_ : ℝ) (ω : Unit) ↦ ω) expContractionCocycle boundedNonemptyFamilySet := by
    intro _ _ B hB t ht x hx; obtain ⟨R, hR⟩ := (hB.2 () ()).subset_closedBall 0
    exact ⟨0, id, strictMono_id, expContractionCocycle_tendsto_zero ht fun n ↦
      mem_closedBall_zero_iff.mp (hR (hx n))⟩
  exact (isPullbackAttractor_expContractionCocycle_singleton_zero.eq_pullbackRandomOmegaLimit
    (isParametricFlow_id Unit) (isMeasurableParametricFlow_unit (Measure.dirac ()))
    isContinuousCocycle_expContractionCocycle
    (fun _ hD _ hD' hsub ↦ mem_boundedNonemptyFamilySet_iff.mpr
      ⟨hD', fun ω₁ ω₂ ↦ ((mem_boundedNonemptyFamilySet_iff.mp hD).2 ω₁ ω₂).subset (hsub ω₁ ω₂)⟩)
    (fun _ hD ↦ (mem_boundedNonemptyFamilySet_iff.mp hD).1) hK_abs
    (isNullMeasurableRandomSet_const (Measure.dirac ()) isClosed_Icc ⟨0, by norm_num⟩) h_ac).symm

/-- **Sharpness counterexample (failure without `IsInclusionClosed`)**: on `X = ℝ`, `Ω₁ = Unit`,
`Ω₂ = Unit`, `Φ = expContractionCocycle`, `K _ _ = Set.Icc (-1) 1`, and `𝒟 = {K}`, every
hypothesis of `PaperLib.Dynamics.existsUnique_isPullbackAttractor` except `IsInclusionClosed 𝒟`
holds, yet no `A` satisfies `IsPullbackAttractor`. -/
theorem not_exists_isPullbackAttractor_of_not_isInclusionClosed :
    let θ₁ : ℝ → Unit → Unit := fun _ ω ↦ ω
    let θ₂ : ℝ → Unit → Unit := fun _ ω ↦ ω
    let P : Measure Unit := Measure.dirac ()
    let K : Unit → Unit → Set ℝ := fun _ _ ↦ Set.Icc (-1 : ℝ) 1
    let 𝒟 : Set (Unit → Unit → Set ℝ) := {K}
    IsParametricFlow θ₁ ∧ IsMeasurableParametricFlow θ₂ P ∧
      IsContinuousCocycle θ₁ θ₂ expContractionCocycle ∧ (∀ D ∈ 𝒟, IsNonemptyFamily D) ∧
      IsPullbackAbsorbing θ₁ θ₂ expContractionCocycle 𝒟 K ∧ IsNullMeasurableRandomSet P K ∧
      IsPullbackAsymptoticallyCompact θ₁ θ₂ expContractionCocycle 𝒟 ∧
      ¬ IsInclusionClosed 𝒟 ∧ ¬ ∃ A, IsPullbackAttractor P θ₁ θ₂ expContractionCocycle 𝒟 A := by
  refine ⟨isParametricFlow_id Unit, isMeasurableParametricFlow_unit (Measure.dirac ()),
    isContinuousCocycle_expContractionCocycle, ?_, ?_,
    isNullMeasurableRandomSet_const (Measure.dirac ()) isClosed_Icc ⟨0, by norm_num⟩, ?_, ?_, ?_⟩
  · rintro D rfl _ _; exact ⟨0, by norm_num⟩
  · refine ⟨rfl, fun _ _ B hB ↦ ?_⟩; rw [mem_singleton_iff.mp hB]
    refine ⟨1, zero_lt_one, fun t _ ↦ ?_⟩; rintro _ ⟨x, hx, rfl⟩
    have hexp_pos : 0 ≤ Real.exp (-(t : ℝ)) := (Real.exp_pos _).le
    have hexp_le : Real.exp (-(t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.coe_nonneg)
    rw [expContractionCocycle_apply]; exact ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1, hx.2]⟩
  · rintro _ _ B hB t ht x hx; rw [mem_singleton_iff.mp hB] at hx
    exact ⟨0, id, strictMono_id, expContractionCocycle_tendsto_zero ht fun n ↦ abs_le.mpr (hx n)⟩
  · intro h_closed
    have hmem : (fun _ _ : Unit ↦ ({0} : Set ℝ)) ∈ ({fun _ _ ↦ Set.Icc (-1 : ℝ) 1} :
        Set (Unit → Unit → Set ℝ)) := h_closed _ rfl _ (fun _ _ ↦ singleton_nonempty 0)
      fun _ _ _ hx ↦ by rw [mem_singleton_iff.mp hx]; norm_num
    have h1 : (1 : ℝ) ∈ ({0} : Set ℝ) :=
      (congr_fun (congr_fun hmem ()) ()).symm ▸ ⟨by norm_num, le_rfl⟩
    norm_num at h1
  · rintro ⟨A, hA⟩
    have hAK : A = fun _ _ ↦ Set.Icc (-1 : ℝ) 1 := mem_singleton_iff.mp hA.mem
    have hinv := hA.invariant 1 () (); rw [hAK] at hinv
    have hmem : (1 : ℝ) ∈ expContractionCocycle 1 () () '' Set.Icc (-1 : ℝ) 1 := by
      rw [hinv]; exact ⟨by norm_num, le_rfl⟩
    rcases hmem with ⟨x, hx, hx_eq⟩
    have hexp : Real.exp (-(1 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hle : Real.exp (-(1 : ℝ)) * x ≤ Real.exp (-(1 : ℝ)) :=
      mul_le_of_le_one_right (Real.exp_pos _).le hx.2
    rw [expContractionCocycle_apply, NNReal.coe_one] at hx_eq; linarith

/-- Non-constant bounded forcing cocycle on `ℝ` driven by the translation flow on `(ℝ, volume)`. -/
noncomputable def forcedShiftCocycle (t : ℝ≥0) (_ : Unit) (ω₂ x : ℝ) : ℝ :=
  Real.exp (-(t : ℝ)) * (x - ω₂ / (1 + |ω₂|)) + (ω₂ + (t : ℝ)) / (1 + |ω₂ + (t : ℝ)|)

/-- Nontrivial non-autonomous/random-shift witness: on `Ω₂ = ℝ` with Lebesgue `volume` and
translation flow `θ₂ t ω₂ = ω₂ + t`, `forcedShiftCocycle` admits the unique non-constant pullback
attractor `fun _ ω₂ ↦ {ω₂ / (1 + |ω₂|)}`. -/
theorem existsUnique_isPullbackAttractor_forcedShiftCocycle :
    let θ₁ : ℝ → Unit → Unit := fun _ ω ↦ ω
    let θ₂ : ℝ → ℝ → ℝ := fun t ω ↦ ω + t
    let 𝒟 : Set (Unit → ℝ → Set ℝ) :=
      {D | IsNonemptyFamily D ∧ ∃ R : ℝ, ∀ ω₁ ω₂, D ω₁ ω₂ ⊆ Metric.closedBall 0 R}
    ∃! A : Unit → ℝ → Set ℝ, IsPullbackAttractor volume θ₁ θ₂ forcedShiftCocycle 𝒟 A ∧
      A = fun _ ω₂ ↦ {ω₂ / (1 + |ω₂|)} := by
  let θ₁ : ℝ → Unit → Unit := fun _ ω ↦ ω
  let θ₂ : ℝ → ℝ → ℝ := fun t ω ↦ ω + t
  let 𝒟 : Set (Unit → ℝ → Set ℝ) :=
    {D | IsNonemptyFamily D ∧ ∃ R : ℝ, ∀ ω₁ ω₂, D ω₁ ω₂ ⊆ Metric.closedBall 0 R}
  let g : ℝ → ℝ := fun ω₂ ↦ ω₂ / (1 + |ω₂|)
  have hg_cont : Continuous g :=
    continuous_id.div (continuous_const.add continuous_abs) fun ω ↦ by positivity
  have hg_abs : ∀ ω₂, |g ω₂| ≤ 1 := fun ω₂ ↦ by
    rw [abs_div, abs_of_pos (by positivity : 0 < 1 + |ω₂|)]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hθ₂ : IsMeasurableParametricFlow θ₂ volume :=
    ⟨⟨by ext ω; simp [θ₂], fun s t ω ↦ by dsimp [θ₂]; ring⟩,
      (continuous_snd.add continuous_fst).measurable, fun t ↦ measurePreserving_add_right volume t⟩
  have hA : IsPullbackAttractor volume θ₁ θ₂ forcedShiftCocycle 𝒟 (fun _ ω₂ ↦ {g ω₂}) := by
    refine ⟨⟨fun _ _ ↦ singleton_nonempty _, ⟨1, fun _ ω₂ _ hx ↦ ?_⟩⟩,
      ⟨fun _ _ ↦ ⟨isClosed_singleton, singleton_nonempty _⟩, fun x _ ↦ ?_⟩,
      fun _ _ ↦ isCompact_singleton, fun t _ ω₂ ↦ by ext y; simp [forcedShiftCocycle, θ₂, g],
      fun B hB _ ω₂ ↦ ?_⟩
    · rw [mem_singleton_iff.mp hx, mem_closedBall_zero_iff, Real.norm_eq_abs]; exact hg_abs ω₂
    · exact NullMeasurable.congr (f := fun ω₂ ↦ dist x (g ω₂))
        (continuous_const.dist hg_cont).measurable.nullMeasurable
        (Eventually.of_forall fun ω₂ ↦ by simp)
    · rcases hB.2 with ⟨R, hR⟩; have h0 : ENNReal.ofReal 0 = 0 := ENNReal.ofReal_zero
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (h0 ▸ (ENNReal.continuous_ofReal.tendsto 0).comp (by simpa using
          (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
            (NNReal.tendsto_coe_atTop.mpr tendsto_id))).mul_const (max R 0 + 1)))
        (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun t ↦
          Metric.hausdorffESemidist_le_iff.mpr ?_)
      rintro _ ⟨x, hx, rfl⟩
      rw [Metric.infEDist_singleton, edist_dist, Real.dist_eq]
      have hx_norm : |x| ≤ max R 0 :=
        (mem_closedBall_zero_iff.mp (hR _ _ hx)).trans (le_max_left R 0)
      refine ENNReal.ofReal_le_ofReal ?_; simp only [forcedShiftCocycle, θ₂, neg_add_cancel_right]
      rw [add_sub_cancel_right, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left ((abs_sub x (g (ω₂ + -(t : ℝ)))).trans
        (add_le_add hx_norm (hg_abs (ω₂ + -(t : ℝ))))) (Real.exp_pos _).le
  refine ⟨fun _ ω₂ ↦ {g ω₂}, ⟨hA, rfl⟩, fun A' ⟨hA', _⟩ ↦ ?_⟩
  exact hA'.eq_of_isPullbackAttractor (isParametricFlow_id Unit) hθ₂.isParametricFlow hA

end Witnesses

end PaperLib.Dynamics
