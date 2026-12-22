module

public import PaperLib.Statistics.GoodnessOfFit.BrierScore
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Tactic.Positivity

/-!
# Continuous Ranked Probability Score and Empirical Calibration

Domain-agnostic finite-ensemble Continuous Ranked Probability Score ($\mathrm{CRPS}$), its
Cramér--Gneiting--Raftery $L^2(\mathbb{R})$ integral representation and zero characterization, and
empirical interval coverage calibration bridged to `Statistics.brierScore`.

## Main declarations

- `Statistics.empiricalCdf`, `Statistics.ensembleCrps`, `Statistics.meanEnsembleCrps`:
  finite-sample empirical cumulative distribution function, finite-ensemble Continuous Ranked
  Probability Score, and grid-averaged ensemble $\mathrm{CRPS}$.
- `Statistics.ensembleCrps_singleton`, `Statistics.ensembleCrps_const`,
  `Statistics.ensembleCrps_add_const`, `Statistics.ensembleCrps_neg`,
  `Statistics.ensembleCrps_mul_const`, `Statistics.ensembleCrps_map_equiv`,
  `Statistics.ensembleCrps_comp_equiv`, `Statistics.ensembleCrps_le_meanAbsError`,
  `Statistics.ensembleCrps_eq_meanAbsError_iff`: singleton and collapsed-ensemble reductions,
  translation/reflection/scale/bijection equivariance, and spread comparison against the mean
  absolute member error.
- `Statistics.integrable_sq_empiricalCdf_sub_indicator`,
  `Statistics.integral_sq_empiricalCdf_sub_indicator`, `Statistics.ensembleCrps_nonneg`,
  `Statistics.ensembleCrps_eq_zero_iff`, `Statistics.meanEnsembleCrps_nonneg`,
  `Statistics.meanEnsembleCrps_eq_zero_iff`: Cramér--Gneiting--Raftery integral identity
  $\int_{\mathbb{R}} (\hat{F}_{s, u}(t) - \mathbf{1}_{[y, \infty)}(t))^2 \,\mathrm{d}t =
  \mathrm{CRPS}_s(u, y)$, unconditional nonnegativity, and exact zero characterizations.
- `Statistics.intervalCoverage`, `Statistics.intervalCoverage_mono`,
  `Statistics.intervalCoverage_eq_one_iff`, `Statistics.intervalCoverage_eq_zero_iff`,
  `Statistics.coverageCalibrationMse`, `Statistics.coverageCalibrationMse_eq_brierScore`,
  `Statistics.coverageCalibrationMse_nonneg`, `Statistics.coverageCalibrationMse_eq_zero_iff`:
  empirical interval coverage, nesting monotonicity, extreme characterizations, and coverage
  calibration MSE bridged to `Statistics.brierScore`.
- `Statistics.exists_nontrivial_ensembleCrps_spread_improvement`,
  `Statistics.exists_nontrivial_coverageCalibrationMse_bounds`: `[Nontrivial]` witnesses on `Fin 2`
  demonstrating calibrated spread improvement over collapsed ensembles and overconfident versus
  conservative calibration errors.

## References

* Orion Ciftja, Adrien Guénard, Nefton Pali, *On the distribution of charges in a conducting
  needle*, arXiv:2509.24029 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory

namespace Statistics

/-! ### Empirical Distribution Function and Finite-Ensemble CRPS -/

section EmpiricalCrps
variable {ι κ : Type*}

/-- Finite-sample empirical cumulative distribution function $|\{i \in s : u_i \le t\}| / |s|$ of
an ensemble $u : \iota \to \mathbb{R}$ over a finite sample set $s$, returning $0$ when
$s = \emptyset$ by totalized division. -/
noncomputable def empiricalCdf (s : Finset ι) (u : ι → ℝ) (t : ℝ) : ℝ :=
  ((s.filter fun i ↦ u i ≤ t).card : ℝ) / (s.card : ℝ)

lemma empiricalCdf_def (s : Finset ι) (u : ι → ℝ) (t : ℝ) :
    empiricalCdf s u t = ((s.filter fun i ↦ u i ≤ t).card : ℝ) / (s.card : ℝ) := rfl

@[simp, grind =]
lemma empiricalCdf_empty (u : ι → ℝ) (t : ℝ) : empiricalCdf (∅ : Finset ι) u t = 0 := by
  simp [empiricalCdf_def]

/-- Nonnegativity of `Statistics.empiricalCdf`. -/
lemma empiricalCdf_nonneg (s : Finset ι) (u : ι → ℝ) (t : ℝ) : 0 ≤ empiricalCdf s u t :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Unit upper bound `Statistics.empiricalCdf s u t ≤ 1`. -/
lemma empiricalCdf_le_one (s : Finset ι) (u : ι → ℝ) (t : ℝ) : empiricalCdf s u t ≤ 1 := by
  by_cases hs : s.card = 0
  · rw [Finset.card_eq_zero.mp hs, empiricalCdf_empty]; norm_num
  · rw [empiricalCdf_def, div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs))]
    exact Nat.cast_le.mpr (Finset.card_filter_le _ _)

/-- Monotonicity of `Statistics.empiricalCdf s u` in the threshold argument. -/
theorem empiricalCdf_mono (s : Finset ι) (u : ι → ℝ) : Monotone (empiricalCdf s u) := by
  intro t₁ t₂ ht
  rw [empiricalCdf_def, empiricalCdf_def]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card ?_)) (Nat.cast_nonneg _)
  intro i hi
  obtain ⟨his, hle⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨his, hle.trans ht⟩

/-- Below all ensemble members on `s`, `Statistics.empiricalCdf s u t` vanishes. -/
theorem empiricalCdf_eq_zero_of_lt {s : Finset ι} {u : ι → ℝ} {t : ℝ}
    (h : ∀ i ∈ s, t < u i) : empiricalCdf s u t = 0 := by
  have hfilt : (s.filter fun i ↦ u i ≤ t) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun i hi ↦ not_le_of_gt (h i hi)
  rw [empiricalCdf_def, hfilt, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Above all ensemble members on a nonempty finite set `s`, `Statistics.empiricalCdf s u t = 1`. -/
theorem empiricalCdf_eq_one_of_le {s : Finset ι} (hs : s.Nonempty) {u : ι → ℝ} {t : ℝ}
    (h : ∀ i ∈ s, u i ≤ t) : empiricalCdf s u t = 1 := by
  have hfilt : (s.filter fun i ↦ u i ≤ t) = s := Finset.filter_eq_self.mpr h
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  rw [empiricalCdf_def, hfilt, div_self hcard]

lemma empiricalCdf_eq_sum_ite (s : Finset ι) (u : ι → ℝ) (t : ℝ) :
    empiricalCdf s u t = (∑ i ∈ s, if u i ≤ t then (1 : ℝ) else 0) / (s.card : ℝ) := by
  rw [empiricalCdf_def, Finset.sum_boole]

/-- Finite-ensemble Continuous Ranked Probability Score
$|s|^{-1} \sum_{i \in s} |u_i - y| - (2 |s|^2)^{-1} \sum_{i \in s} \sum_{j \in s} |u_i - u_j|$ of
an ensemble $u : \iota \to \mathbb{R}$ against a realized observation $y \in \mathbb{R}$,
returning $0$ when $s = \emptyset$ by totalized division. -/
noncomputable def ensembleCrps (s : Finset ι) (u : ι → ℝ) (y : ℝ) : ℝ :=
  (∑ i ∈ s, |u i - y|) / (s.card : ℝ) -
    (∑ i ∈ s, ∑ j ∈ s, |u i - u j|) / (2 * (s.card : ℝ) ^ 2)

lemma ensembleCrps_def (s : Finset ι) (u : ι → ℝ) (y : ℝ) :
    ensembleCrps s u y =
      (∑ i ∈ s, |u i - y|) / (s.card : ℝ) -
        (∑ i ∈ s, ∑ j ∈ s, |u i - u j|) / (2 * (s.card : ℝ) ^ 2) := rfl

@[simp, grind =]
lemma ensembleCrps_empty (u : ι → ℝ) (y : ℝ) : ensembleCrps (∅ : Finset ι) u y = 0 := by
  simp [ensembleCrps_def]

lemma ensembleCrps_congr {s : Finset ι} {u₁ u₂ : ι → ℝ} (hu : ∀ i ∈ s, u₁ i = u₂ i) (y : ℝ) :
    ensembleCrps s u₁ y = ensembleCrps s u₂ y := by
  rw [ensembleCrps_def, ensembleCrps_def]
  congr 2
  · exact Finset.sum_congr rfl fun i hi ↦ by rw [hu i hi]
  · exact Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ by rw [hu i hi, hu j hj]

/-- Grid-averaged ensemble CRPS $|g|^{-1} \sum_{x \in g} \mathrm{CRPS}_s(u(\cdot, x), y(x))$ across
a finite evaluation grid `grid`, returning $0$ when `grid` or `s` is empty. -/
noncomputable def meanEnsembleCrps (grid : Finset κ) (s : Finset ι)
    (u : ι → κ → ℝ) (y : κ → ℝ) : ℝ :=
  (∑ x ∈ grid, ensembleCrps s (fun i ↦ u i x) (y x)) / (grid.card : ℝ)

lemma meanEnsembleCrps_def (grid : Finset κ) (s : Finset ι) (u : ι → κ → ℝ) (y : κ → ℝ) :
    meanEnsembleCrps grid s u y =
      (∑ x ∈ grid, ensembleCrps s (fun i ↦ u i x) (y x)) / (grid.card : ℝ) := rfl

@[simp, grind =]
lemma meanEnsembleCrps_empty_grid (s : Finset ι) (u : ι → κ → ℝ) (y : κ → ℝ) :
    meanEnsembleCrps (∅ : Finset κ) s u y = 0 := by
  simp [meanEnsembleCrps_def]

@[simp, grind =]
lemma meanEnsembleCrps_empty_ensemble (grid : Finset κ) (u : ι → κ → ℝ) (y : κ → ℝ) :
    meanEnsembleCrps grid (∅ : Finset ι) u y = 0 := by
  simp [meanEnsembleCrps_def]

/-! ### Algebraic Reductions, Equivariance, and Spread Decomposition -/

/-- For a single-member ensemble `{i}`, `Statistics.ensembleCrps` reduces to the absolute error
`|u i - y|`. -/
@[simp]
theorem ensembleCrps_singleton (i : ι) (u : ι → ℝ) (y : ℝ) :
    ensembleCrps {i} u y = |u i - y| := by
  simp [ensembleCrps_def]

/-- For a collapsed constant ensemble `fun _ ↦ c` on a nonempty finite set `s`,
`Statistics.ensembleCrps` reduces to the point absolute error `|c - y|`. -/
theorem ensembleCrps_const {s : Finset ι} (hs : s.Nonempty) (c y : ℝ) :
    ensembleCrps s (fun _ ↦ c) y = |c - y| := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  simp [ensembleCrps_def, mul_div_cancel_left₀ _ hcard]

/-- Translation invariance of `Statistics.ensembleCrps`. -/
theorem ensembleCrps_add_const (s : Finset ι) (u : ι → ℝ) (y c : ℝ) :
    ensembleCrps s (fun i ↦ u i + c) (y + c) = ensembleCrps s u y := by
  simp only [ensembleCrps_def, add_sub_add_right_eq_sub]

/-- Reflection invariance of `Statistics.ensembleCrps`. -/
theorem ensembleCrps_neg (s : Finset ι) (u : ι → ℝ) (y : ℝ) :
    ensembleCrps s (fun i ↦ -u i) (-y) = ensembleCrps s u y := by
  rw [ensembleCrps_def, ensembleCrps_def]
  have h1 : ∀ a b : ℝ, |-a - -b| = |a - b| := fun a b ↦ by
    rw [neg_sub_neg, abs_sub_comm]
  simp only [h1]

/-- Scale equivariance of `Statistics.ensembleCrps`: scaling both the ensemble and observation by
`c` scales the score by `|c|`. -/
theorem ensembleCrps_mul_const (s : Finset ι) (c : ℝ) (u : ι → ℝ) (y : ℝ) :
    ensembleCrps s (fun i ↦ c * u i) (c * y) = |c| * ensembleCrps s u y := by
  rw [ensembleCrps_def, ensembleCrps_def]
  have hsub : ∀ a b : ℝ, |c * a - c * b| = |c| * |a - b| := fun a b ↦ by
    rw [← mul_sub, abs_mul]
  simp_rw [hsub, ← Finset.mul_sum]
  ring

/-- Reindexing an ensemble sample set along an equivalence preserves `Statistics.ensembleCrps`. -/
theorem ensembleCrps_map_equiv {ι' : Type*} (e : ι' ≃ ι) (s : Finset ι') (u : ι → ℝ) (y : ℝ) :
    ensembleCrps (s.map e.toEmbedding) u y = ensembleCrps s (u ∘ e) y := by
  simp [ensembleCrps_def]

/-- Reindexing along a bijection between finite ensemble index types preserves
`Statistics.ensembleCrps` on `Finset.univ`. -/
theorem ensembleCrps_comp_equiv {ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι' ≃ ι)
    (u : ι → ℝ) (y : ℝ) :
    ensembleCrps Finset.univ (u ∘ e) y = ensembleCrps Finset.univ u y := by
  simp only [ensembleCrps_def, Function.comp_apply, Finset.card_univ, Fintype.card_congr e]
  congr 2
  · exact e.sum_comp fun i ↦ |u i - y|
  · trans (∑ i : ι', ∑ j : ι, |u (e i) - u j|)
    · exact Finset.sum_congr rfl fun i _ ↦ e.sum_comp fun j ↦ |u (e i) - u j|
    · exact e.sum_comp fun i ↦ ∑ j : ι, |u i - u j|

/-- Because the pairwise spread term is nonnegative, `Statistics.ensembleCrps` never exceeds the
mean absolute member error $|s|^{-1} \sum_{i \in s} |u_i - y|$. -/
theorem ensembleCrps_le_meanAbsError (s : Finset ι) (u : ι → ℝ) (y : ℝ) :
    ensembleCrps s u y ≤ (∑ i ∈ s, |u i - y|) / (s.card : ℝ) := by
  rw [ensembleCrps_def, sub_le_self_iff]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (by positivity)

/-- `Statistics.ensembleCrps` equals the mean absolute member error if and only if all ensemble
members coincide on `s` (zero intra-ensemble spread). -/
theorem ensembleCrps_eq_meanAbsError_iff (s : Finset ι) (u : ι → ℝ) (y : ℝ) :
    ensembleCrps s u y = (∑ i ∈ s, |u i - y|) / (s.card : ℝ) ↔
      ∀ i ∈ s, ∀ j ∈ s, u i = u j := by
  by_cases hs : s.card = 0
  · obtain rfl : s = ∅ := Finset.card_eq_zero.mp hs
    simp [ensembleCrps_empty]
  · have hden : (2 * (s.card : ℝ) ^ 2) ≠ 0 := by
      have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs
      positivity
    rw [ensembleCrps_def, sub_eq_self, div_eq_zero_iff, or_iff_left hden,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    constructor
    · intro h i hi j hj
      have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)).mp (h i hi) j hj
      exact sub_eq_zero.mp (abs_eq_zero.mp hij)
    · intro h i hi
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)).mpr fun j hj ↦ by
        rw [h i hi j hj, sub_self, abs_zero]

/-! ### Cramér--Gneiting--Raftery Integral Identity and Zero Characterization -/

private lemma sq_step_sub_eq_indicator_Ico (x z t : ℝ) :
    ((if x ≤ t then (1 : ℝ) else 0) - if z ≤ t then 1 else 0) ^ 2 =
      (Set.Ico (min x z) (max x z)).indicator (1 : ℝ → ℝ) t := by
  rcases le_total x z with hxz | hzx
  · rw [min_eq_left hxz, max_eq_right hxz]
    by_cases hx : x ≤ t <;> by_cases hz : z ≤ t
    · have hmem : t ∉ Set.Ico x z := fun hm ↦ not_lt_of_ge hz hm.2
      simp [hx, hz, hmem]
    · have hmem : t ∈ Set.Ico x z := ⟨hx, lt_of_not_ge hz⟩
      simp [hx, hz, hmem]
    · exact absurd (hxz.trans hz) hx
    · have hmem : t ∉ Set.Ico x z := fun hm ↦ hx hm.1
      simp [hx, hz, hmem]
  · rw [min_eq_right hzx, max_eq_left hzx]
    by_cases hz : z ≤ t <;> by_cases hx : x ≤ t
    · have hmem : t ∉ Set.Ico z x := fun hm ↦ not_lt_of_ge hx hm.2
      simp [hx, hz, hmem]
    · have hmem : t ∈ Set.Ico z x := ⟨hz, lt_of_not_ge hx⟩
      simp [hx, hz, hmem]
    · exact absurd (hzx.trans hx) hz
    · have hmem : t ∉ Set.Ico z x := fun hm ↦ hz hm.1
      simp [hx, hz, hmem]

private lemma integrable_sq_step_sub (x z : ℝ) :
    Integrable (fun t : ℝ ↦ ((if x ≤ t then (1 : ℝ) else 0) - if z ≤ t then 1 else 0) ^ 2) := by
  have hfun : (fun t : ℝ ↦ ((if x ≤ t then (1 : ℝ) else 0) - if z ≤ t then 1 else 0) ^ 2) =
      (Set.Ico (min x z) (max x z)).indicator (1 : ℝ → ℝ) := by
    ext t; exact sq_step_sub_eq_indicator_Ico x z t
  rw [hfun, integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const (hs := by simp [Real.volume_Ico])

private lemma integral_sq_step_sub (x z : ℝ) :
    (∫ t : ℝ, ((if x ≤ t then (1 : ℝ) else 0) - if z ≤ t then 1 else 0) ^ 2) = |x - z| := by
  have hfun : (fun t : ℝ ↦ ((if x ≤ t then (1 : ℝ) else 0) - if z ≤ t then 1 else 0) ^ 2) =
      (Set.Ico (min x z) (max x z)).indicator (1 : ℝ → ℝ) := by
    ext t; exact sq_step_sub_eq_indicator_Ico x z t
  rw [hfun, integral_indicator_one measurableSet_Ico,
    Real.volume_real_Ico_of_le (min_le_max (a := x) (b := z)), max_sub_min_eq_abs, abs_sub_comm]

private lemma step_mul_eq_polarization (a b y t : ℝ) :
    ((if a ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0) *
        ((if b ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0) =
      (((if a ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0) ^ 2 +
        ((if b ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0) ^ 2 -
        ((if a ≤ t then (1 : ℝ) else 0) - if b ≤ t then 1 else 0) ^ 2) / 2 := by
  ring

private lemma integrable_step_mul (a b y : ℝ) :
    Integrable (fun t : ℝ ↦
      ((if a ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0) *
        ((if b ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0)) := by
  have hfun : (fun t : ℝ ↦
      ((if a ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0) *
        ((if b ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0)) =
      fun t : ℝ ↦ (((if a ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0) ^ 2 +
        ((if b ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0) ^ 2 -
        ((if a ≤ t then (1 : ℝ) else 0) - if b ≤ t then 1 else 0) ^ 2) / 2 := by
    ext t; exact step_mul_eq_polarization a b y t
  rw [hfun]
  exact (((integrable_sq_step_sub a y).add (integrable_sq_step_sub b y)).sub
    (integrable_sq_step_sub a b)).div_const 2

private lemma integral_step_mul (a b y : ℝ) :
    (∫ t : ℝ,
      ((if a ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0) *
        ((if b ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0)) =
      (|a - y| + |b - y| - |a - b|) / 2 := by
  have hfun : (fun t : ℝ ↦
      ((if a ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0) *
        ((if b ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0)) =
      fun t : ℝ ↦ (((if a ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0) ^ 2 +
        ((if b ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0) ^ 2 -
        ((if a ≤ t then (1 : ℝ) else 0) - if b ≤ t then 1 else 0) ^ 2) / 2 := by
    ext t; exact step_mul_eq_polarization a b y t
  have h1 := integrable_sq_step_sub a y
  have h2 := integrable_sq_step_sub b y
  have h3 := integrable_sq_step_sub a b
  have h12 : Integrable (fun t : ℝ ↦
      ((if a ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0) ^ 2 +
        ((if b ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0) ^ 2) := h1.add h2
  rw [hfun, integral_div, integral_sub h12 h3, integral_add h1 h2,
    integral_sq_step_sub, integral_sq_step_sub, integral_sq_step_sub]

private lemma sq_empiricalCdf_sub_indicator_eq {s : Finset ι} (hs : s.Nonempty)
    (u : ι → ℝ) (y t : ℝ) :
    (empiricalCdf s u t - if y ≤ t then 1 else 0) ^ 2 =
      ((s.card : ℝ) ^ 2)⁻¹ * ∑ i ∈ s, ∑ j ∈ s,
        ((if u i ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0) *
          ((if u j ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0) := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  have hdiff : empiricalCdf s u t - (if y ≤ t then (1 : ℝ) else 0) =
      (s.card : ℝ)⁻¹ * ∑ i ∈ s, ((if u i ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0) := by
    rw [empiricalCdf_eq_sum_ite, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp [hcard]
  rw [hdiff, mul_pow, inv_pow]
  congr 1
  rw [sq, Finset.sum_mul_sum]

/-- Lebesgue integrability of the squared discrepancy
$t \mapsto (\hat{F}_{s, u}(t) - \mathbf{1}_{[y, \infty)}(t))^2$ on $\mathbb{R}$ for any nonempty
finite ensemble `s`. -/
theorem integrable_sq_empiricalCdf_sub_indicator {s : Finset ι} (hs : s.Nonempty)
    (u : ι → ℝ) (y : ℝ) :
    Integrable (fun t : ℝ ↦ (empiricalCdf s u t - if y ≤ t then 1 else 0) ^ 2) := by
  have hfun : (fun t : ℝ ↦ (empiricalCdf s u t - if y ≤ t then 1 else 0) ^ 2) =
      fun t : ℝ ↦ ((s.card : ℝ) ^ 2)⁻¹ * ∑ i ∈ s, ∑ j ∈ s,
        ((if u i ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0) *
          ((if u j ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0) := by
    ext t; exact sq_empiricalCdf_sub_indicator_eq hs u y t
  rw [hfun]
  exact (integrable_finsetSum s fun i _ ↦
    integrable_finsetSum s fun j _ ↦ integrable_step_mul (u i) (u j) y).const_mul _

/-- Cramér--Gneiting--Raftery integral representation of the finite-ensemble CRPS: for any nonempty
finite ensemble `s`, $\int_{\mathbb{R}} (\hat{F}_{s, u}(t) - \mathbf{1}_{[y, \infty)}(t))^2
\,\mathrm{d}t = \mathrm{CRPS}_s(u, y)$. -/
theorem integral_sq_empiricalCdf_sub_indicator {s : Finset ι} (hs : s.Nonempty)
    (u : ι → ℝ) (y : ℝ) :
    (∫ t : ℝ, (empiricalCdf s u t - if y ≤ t then 1 else 0) ^ 2) = ensembleCrps s u y := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  have hfun : (fun t : ℝ ↦ (empiricalCdf s u t - if y ≤ t then 1 else 0) ^ 2) =
      fun t : ℝ ↦ ((s.card : ℝ) ^ 2)⁻¹ * ∑ i ∈ s, ∑ j ∈ s,
        ((if u i ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0) *
          ((if u j ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0) := by
    ext t; exact sq_empiricalCdf_sub_indicator_eq hs u y t
  rw [hfun, integral_const_mul, integral_finsetSum s (fun i _ ↦
    integrable_finsetSum s fun j _ ↦ integrable_step_mul (u i) (u j) y)]
  have hinner : ∀ i ∈ s,
      (∫ t : ℝ, ∑ j ∈ s,
        ((if u i ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0) *
          ((if u j ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0)) =
        ∑ j ∈ s, (|u i - y| + |u j - y| - |u i - u j|) / 2 := by
    intro i _
    rw [integral_finsetSum s (fun j _ ↦ integrable_step_mul (u i) (u j) y)]
    exact Finset.sum_congr rfl fun j _ ↦ integral_step_mul (u i) (u j) y
  rw [Finset.sum_congr rfl hinner]
  have hsum :
      (∑ i ∈ s, ∑ j ∈ s, (|u i - y| + |u j - y| - |u i - u j|) / 2) =
        ((s.card : ℝ) * ∑ i ∈ s, |u i - y|) - (∑ i ∈ s, ∑ j ∈ s, |u i - u j|) / 2 := by
    simp only [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul]
    rw [← Finset.mul_sum]
    ring
  rw [hsum, ensembleCrps_def]
  field_simp [hcard]

/-- Unconditional nonnegativity of `Statistics.ensembleCrps`. -/
theorem ensembleCrps_nonneg (s : Finset ι) (u : ι → ℝ) (y : ℝ) :
    0 ≤ ensembleCrps s u y := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · rw [← integral_sq_empiricalCdf_sub_indicator hs u y]
    exact integral_nonneg fun _ ↦ sq_nonneg _

/-- On any nonempty finite ensemble `s`, `Statistics.ensembleCrps s u y = 0` holds if and only if
every ensemble member equals the realized observation `y`. -/
theorem ensembleCrps_eq_zero_iff {s : Finset ι} (hs : s.Nonempty) (u : ι → ℝ) (y : ℝ) :
    ensembleCrps s u y = 0 ↔ ∀ i ∈ s, u i = y := by
  classical
  constructor
  · intro hzero i₀ hi₀
    have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
    have hsq_pos : (0 : ℝ) < ((s.card : ℝ) ^ 2)⁻¹ := by positivity
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlow : ∀ t ∈ Set.Ico (u i₀) y,
          ((s.card : ℝ) ^ 2)⁻¹ ≤ (empiricalCdf s u t - if y ≤ t then 1 else 0) ^ 2 := by
        intro t ht
        have hy : ¬ y ≤ t := not_le_of_gt ht.2
        have hmem : i₀ ∈ s.filter (fun i ↦ u i ≤ t) := Finset.mem_filter.mpr ⟨hi₀, ht.1⟩
        have h1 : (1 : ℝ) ≤ ((s.filter fun i ↦ u i ≤ t).card : ℝ) :=
          Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨i₀, hmem⟩)
        have hcdf : (s.card : ℝ)⁻¹ ≤ empiricalCdf s u t := by
          rw [empiricalCdf_def, inv_eq_one_div]
          exact div_le_div_of_nonneg_right h1 hcard_pos.le
        simp only [hy, ↓reduceIte, sub_zero]
        rw [← inv_pow]
        exact pow_le_pow_left₀ (by positivity) hcdf 2
      have hint := integrable_sq_empiricalCdf_sub_indicator hs u y
      have hpos : 0 < ∫ t : ℝ, (empiricalCdf s u t - if y ≤ t then 1 else 0) ^ 2 := by
        calc (0 : ℝ)
            < ((s.card : ℝ) ^ 2)⁻¹ * (y - u i₀) := mul_pos hsq_pos (sub_pos.mpr hlt)
          _ = ∫ _t in Set.Ico (u i₀) y, ((s.card : ℝ) ^ 2)⁻¹ := by
              rw [setIntegral_const, Real.volume_real_Ico_of_le hlt.le, smul_eq_mul, mul_comm]
          _ ≤ ∫ t in Set.Ico (u i₀) y, (empiricalCdf s u t - if y ≤ t then 1 else 0) ^ 2 :=
              setIntegral_mono_on (integrableOn_const (hs := by simp [Real.volume_Ico]))
                hint.integrableOn measurableSet_Ico hlow
          _ ≤ ∫ t : ℝ, (empiricalCdf s u t - if y ≤ t then 1 else 0) ^ 2 :=
              setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      rw [integral_sq_empiricalCdf_sub_indicator hs u y, hzero] at hpos
      exact lt_irrefl 0 hpos
    · have hlow : ∀ t ∈ Set.Ico y (u i₀),
          ((s.card : ℝ) ^ 2)⁻¹ ≤ (empiricalCdf s u t - if y ≤ t then 1 else 0) ^ 2 := by
        intro t ht
        have hy : y ≤ t := ht.1
        have hnot : i₀ ∉ s.filter (fun i ↦ u i ≤ t) := by
          simp [not_le_of_gt ht.2]
        have hsub : s.filter (fun i ↦ u i ≤ t) ⊆ s.erase i₀ := fun i hi ↦
          Finset.mem_erase.mpr ⟨fun heq ↦ hnot (by rwa [← heq]), (Finset.mem_filter.mp hi).1⟩
        have hcard_le : (s.filter fun i ↦ u i ≤ t).card + 1 ≤ s.card := by
          have hle := Finset.card_le_card hsub
          have herase := Finset.card_erase_add_one hi₀
          omega
        have hcast : ((s.filter fun i ↦ u i ≤ t).card : ℝ) + 1 ≤ (s.card : ℝ) := by
          exact_mod_cast hcard_le
        have hcdf_gap : (s.card : ℝ)⁻¹ ≤ 1 - empiricalCdf s u t := by
          rw [empiricalCdf_def, inv_eq_one_div, one_sub_div hcard_pos.ne']
          exact div_le_div_of_nonneg_right (by linarith) hcard_pos.le
        have hsq_eq : (empiricalCdf s u t - 1) ^ 2 = (1 - empiricalCdf s u t) ^ 2 := by ring
        simp only [hy, ↓reduceIte]
        rw [hsq_eq, ← inv_pow]
        exact pow_le_pow_left₀ (by positivity) hcdf_gap 2
      have hint := integrable_sq_empiricalCdf_sub_indicator hs u y
      have hpos : 0 < ∫ t : ℝ, (empiricalCdf s u t - if y ≤ t then 1 else 0) ^ 2 := by
        calc (0 : ℝ)
            < ((s.card : ℝ) ^ 2)⁻¹ * (u i₀ - y) := mul_pos hsq_pos (sub_pos.mpr hgt)
          _ = ∫ _t in Set.Ico y (u i₀), ((s.card : ℝ) ^ 2)⁻¹ := by
              rw [setIntegral_const, Real.volume_real_Ico_of_le hgt.le, smul_eq_mul, mul_comm]
          _ ≤ ∫ t in Set.Ico y (u i₀), (empiricalCdf s u t - if y ≤ t then 1 else 0) ^ 2 :=
              setIntegral_mono_on (integrableOn_const (hs := by simp [Real.volume_Ico]))
                hint.integrableOn measurableSet_Ico hlow
          _ ≤ ∫ t : ℝ, (empiricalCdf s u t - if y ≤ t then 1 else 0) ^ 2 :=
              setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      rw [integral_sq_empiricalCdf_sub_indicator hs u y, hzero] at hpos
      exact lt_irrefl 0 hpos
  · intro hall
    rw [ensembleCrps_congr (u₂ := fun _ ↦ y) hall y, ensembleCrps_const hs y y, sub_self, abs_zero]

/-- Unconditional nonnegativity of `Statistics.meanEnsembleCrps`. -/
theorem meanEnsembleCrps_nonneg (grid : Finset κ) (s : Finset ι)
    (u : ι → κ → ℝ) (y : κ → ℝ) :
    0 ≤ meanEnsembleCrps grid s u y :=
  div_nonneg (Finset.sum_nonneg fun x _ ↦ ensembleCrps_nonneg s (fun i ↦ u i x) (y x))
    (Nat.cast_nonneg _)

/-- On nonempty `grid` and nonempty `s`, `Statistics.meanEnsembleCrps grid s u y = 0` holds if and
only if every ensemble member agrees with `y` at every grid point. -/
theorem meanEnsembleCrps_eq_zero_iff {grid : Finset κ} {s : Finset ι}
    (hg : grid.Nonempty) (hs : s.Nonempty) (u : ι → κ → ℝ) (y : κ → ℝ) :
    meanEnsembleCrps grid s u y = 0 ↔ ∀ x ∈ grid, ∀ i ∈ s, u i x = y x := by
  have hgcard : (grid.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg.card_ne_zero
  rw [meanEnsembleCrps_def, div_eq_zero_iff, or_iff_left hgcard,
    Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ ensembleCrps_nonneg s (fun i ↦ u i x) (y x))]
  exact forall₂_congr fun x _ ↦ ensembleCrps_eq_zero_iff hs (fun i ↦ u i x) (y x)

end EmpiricalCrps

/-! ### Empirical Interval Coverage and Calibration MSE -/

section IntervalCoverage
variable {κ α : Type*}

/-- Empirical interval coverage $|\{x \in g : y(x) \in [\mathrm{lo}(x), \mathrm{hi}(x)]\}| / |g|$
over a finite evaluation grid `grid`, returning $0$ when `grid = ∅` by totalized division. -/
noncomputable def intervalCoverage (grid : Finset κ) (lo hi : κ → ℝ) (y : κ → ℝ) : ℝ :=
  ((grid.filter fun x ↦ y x ∈ Set.Icc (lo x) (hi x)).card : ℝ) / (grid.card : ℝ)

lemma intervalCoverage_def (grid : Finset κ) (lo hi : κ → ℝ) (y : κ → ℝ) :
    intervalCoverage grid lo hi y =
      ((grid.filter fun x ↦ y x ∈ Set.Icc (lo x) (hi x)).card : ℝ) / (grid.card : ℝ) := rfl

@[simp, grind =]
lemma intervalCoverage_empty (lo hi : κ → ℝ) (y : κ → ℝ) :
    intervalCoverage (∅ : Finset κ) lo hi y = 0 := by
  simp [intervalCoverage_def]

/-- Nonnegativity of `Statistics.intervalCoverage`. -/
lemma intervalCoverage_nonneg (grid : Finset κ) (lo hi : κ → ℝ) (y : κ → ℝ) :
    0 ≤ intervalCoverage grid lo hi y :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Unit upper bound `Statistics.intervalCoverage grid lo hi y ≤ 1`. -/
lemma intervalCoverage_le_one (grid : Finset κ) (lo hi : κ → ℝ) (y : κ → ℝ) :
    intervalCoverage grid lo hi y ≤ 1 := by
  by_cases hg : grid.card = 0
  · rw [Finset.card_eq_zero.mp hg, intervalCoverage_empty]; norm_num
  · rw [intervalCoverage_def, div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hg))]
    exact Nat.cast_le.mpr (Finset.card_filter_le _ _)

/-- Nesting monotonicity of `Statistics.intervalCoverage`: widening prediction intervals from
`[lo₁ x, hi₁ x]` to `[lo₂ x, hi₂ x]` on `grid` weakly increases empirical coverage. -/
theorem intervalCoverage_mono {grid : Finset κ} {lo₁ lo₂ hi₁ hi₂ : κ → ℝ}
    (hlo : ∀ x ∈ grid, lo₂ x ≤ lo₁ x) (hhi : ∀ x ∈ grid, hi₁ x ≤ hi₂ x) (y : κ → ℝ) :
    intervalCoverage grid lo₁ hi₁ y ≤ intervalCoverage grid lo₂ hi₂ y := by
  rw [intervalCoverage_def, intervalCoverage_def]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card ?_)) (Nat.cast_nonneg _)
  intro x hx
  obtain ⟨hxg, hmem⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hxg, (hlo x hxg).trans hmem.1, hmem.2.trans (hhi x hxg)⟩

/-- On any nonempty grid, `Statistics.intervalCoverage` equals $1$ if and only if every observation
lies inside its prediction interval on `grid`. -/
theorem intervalCoverage_eq_one_iff {grid : Finset κ} (hg : grid.Nonempty)
    (lo hi y : κ → ℝ) :
    intervalCoverage grid lo hi y = 1 ↔ ∀ x ∈ grid, y x ∈ Set.Icc (lo x) (hi x) := by
  have hpos : (0 : ℝ) < (grid.card : ℝ) := Nat.cast_pos.mpr hg.card_pos
  rw [intervalCoverage_def, div_eq_one_iff_eq hpos.ne', Nat.cast_inj,
    Finset.card_filter_eq_iff]

/-- `Statistics.intervalCoverage` equals $0$ if and only if no observation on `grid` falls inside
its prediction interval. -/
theorem intervalCoverage_eq_zero_iff (grid : Finset κ) (lo hi y : κ → ℝ) :
    intervalCoverage grid lo hi y = 0 ↔ ∀ x ∈ grid, y x ∉ Set.Icc (lo x) (hi x) := by
  by_cases hg : grid.card = 0
  · obtain rfl : grid = ∅ := Finset.card_eq_zero.mp hg
    simp
  · have hcard : (grid.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg
    rw [intervalCoverage_def, div_eq_zero_iff, or_iff_left hcard, Nat.cast_eq_zero,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]

/-- Mean squared coverage calibration error $|L|^{-1} \sum_{l \in L} (\mathrm{cov}(l) -
\mathrm{nom}(l))^2$ comparing empirical coverage rates `cov` against nominal target levels `nom`
across a finite level set `levels`, returning $0$ when `levels = ∅` by totalized division. -/
noncomputable def coverageCalibrationMse (levels : Finset α) (cov nom : α → ℝ) : ℝ :=
  (∑ l ∈ levels, (cov l - nom l) ^ 2) / (levels.card : ℝ)

lemma coverageCalibrationMse_def (levels : Finset α) (cov nom : α → ℝ) :
    coverageCalibrationMse levels cov nom =
      (∑ l ∈ levels, (cov l - nom l) ^ 2) / (levels.card : ℝ) := rfl

@[simp, grind =]
lemma coverageCalibrationMse_empty (cov nom : α → ℝ) :
    coverageCalibrationMse (∅ : Finset α) cov nom = 0 := by
  simp [coverageCalibrationMse_def]

/-- Exact bridge identifying `Statistics.coverageCalibrationMse` with `Statistics.brierScore`. -/
theorem coverageCalibrationMse_eq_brierScore (levels : Finset α) (cov nom : α → ℝ) :
    coverageCalibrationMse levels cov nom = brierScore levels cov nom := by
  rw [coverageCalibrationMse_def, brierScore_def]

/-- Nonnegativity of `Statistics.coverageCalibrationMse`. -/
lemma coverageCalibrationMse_nonneg (levels : Finset α) (cov nom : α → ℝ) :
    0 ≤ coverageCalibrationMse levels cov nom := by
  rw [coverageCalibrationMse_eq_brierScore]
  exact brierScore_nonneg levels cov nom

/-- On any nonempty set of confidence levels, `Statistics.coverageCalibrationMse` vanishes if and
only if empirical coverage matches nominal coverage at every level in `levels`. -/
theorem coverageCalibrationMse_eq_zero_iff {levels : Finset α} (hl : levels.Nonempty)
    (cov nom : α → ℝ) :
    coverageCalibrationMse levels cov nom = 0 ↔ ∀ l ∈ levels, cov l = nom l := by
  rw [coverageCalibrationMse_eq_brierScore]
  exact brierScore_eq_zero_iff hl cov nom

end IntervalCoverage

/-! ### Nontriviality and Overconfidence Penalty Witnesses -/

section Witnesses

/-- Nontrivial witness on `Fin 2` demonstrating calibrated spread improvement for
`Statistics.ensembleCrps`: around `y = 1`, the dispersed ensemble `![0, 2]` achieves
`ensembleCrps = 1 / 2`, strictly smaller than both the collapsed overconfident ensemble `![0, 0]`
(`1`) and its own mean absolute member error (`1`), while exact concentration `![1, 1]` achieves
`0`. -/
theorem exists_nontrivial_ensembleCrps_spread_improvement :
    ∃ (uDisp uColl uExact : Fin 2 → ℝ) (y : ℝ),
      ensembleCrps Finset.univ uExact y = 0 ∧
      ensembleCrps Finset.univ uDisp y = 1 / 2 ∧
      (∑ i : Fin 2, |uDisp i - y|) / (Fintype.card (Fin 2) : ℝ) = 1 ∧
      ensembleCrps Finset.univ uColl y = 1 ∧
      ensembleCrps Finset.univ uDisp y < ensembleCrps Finset.univ uColl y ∧
      ensembleCrps Finset.univ uDisp y <
        (∑ i : Fin 2, |uDisp i - y|) / (Fintype.card (Fin 2) : ℝ) := by
  refine ⟨![0, 2], ![0, 0], ![1, 1], 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ensembleCrps_def, Fin.sum_univ_two]
    simp [Fin.sum_univ_two]
  · rw [ensembleCrps_def, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, Finset.card_univ, Fintype.card_fin]
    norm_num
  · rw [Fin.sum_univ_two, Fintype.card_fin]
    norm_num
  · rw [ensembleCrps_def, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, Finset.card_univ, Fintype.card_fin]
    norm_num
  · rw [ensembleCrps_def, ensembleCrps_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, Finset.card_univ, Fintype.card_fin]
    norm_num
  · rw [ensembleCrps_def, Fin.sum_univ_two, Fintype.card_fin]
    simp only [Fin.sum_univ_two, Finset.card_univ, Fintype.card_fin]
    norm_num

/-- Nontrivial witness on `Fin 2` comparing exact, conservative, and overconfident interval
coverage against nominal levels `![1 / 2, 3 / 4]`. -/
theorem exists_nontrivial_coverageCalibrationMse_bounds :
    ∃ nom covCal covCons covOver : Fin 2 → ℝ,
      (∀ l, nom l ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ l, covCal l ∈ Set.Icc (0 : ℝ) 1 ∧ covCons l ∈ Set.Icc (0 : ℝ) 1 ∧
        covOver l ∈ Set.Icc (0 : ℝ) 1) ∧
      coverageCalibrationMse Finset.univ covCal nom = 0 ∧
      0 < coverageCalibrationMse Finset.univ covCons nom ∧
      coverageCalibrationMse Finset.univ covCons nom <
        coverageCalibrationMse Finset.univ covOver nom := by
  let nom : Fin 2 → ℝ := ![1 / 2, 3 / 4]
  let covCal : Fin 2 → ℝ := ![1 / 2, 3 / 4]
  let covCons : Fin 2 → ℝ := ![3 / 4, 1]
  let covOver : Fin 2 → ℝ := ![0, 1 / 4]
  refine ⟨nom, covCal, covCons, covOver, fun l ↦ by fin_cases l <;> norm_num [nom],
    fun l ↦ by fin_cases l <;> norm_num [covCal, covCons, covOver],
    (coverageCalibrationMse_eq_zero_iff Finset.univ_nonempty covCal nom).mpr fun _ _ ↦ rfl,
    ?_, ?_⟩
  · rw [coverageCalibrationMse_def, Fin.sum_univ_two]
    norm_num [covCons, nom]
  · rw [coverageCalibrationMse_def, coverageCalibrationMse_def, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [covCons, covOver, nom]

end Witnesses

end Statistics
