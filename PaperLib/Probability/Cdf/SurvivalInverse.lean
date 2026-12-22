module

public import PaperLib.Probability.Cdf.Basic

import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Generalized Survival Inverses and Monotone Half-Line Inverses

This module develops generalized inverse operators for survival functions on `ℝ` and monotone
profiles on the half-lines `(0, ∞)` and `[0, ∞)`, building directly on `ProbabilityTheory.IsCdf`
and `ProbabilityTheory.genInvCdf` from `PaperLib.Probability.Cdf.Basic`:

1. **Generalized inverse survival function (`genInvSurvival`)**: defined at exceedance level `q` via
   `genInvCdf (fun s ↦ 1 - S s) (1 - q)`, bridged to `MeasureTheory.Measure.quantile` by
   `genInvSurvival_one_sub_cdf`, characterized as the sublevel infimum `sInf {s | S s ≤ q}`, and
   equipped with CDF complement duality, Galois connection `genInvSurvival S q ≤ s ↔ S s ≤ q` and
   antitonicity on `(0, 1)` under `IsCdf (fun s ↦ 1 - S s)`, exact attainment
   `S (genInvSurvival S q) = q` and strict decrease under continuity, and an active Gaussian
   survival witness.
2. **Positive-axis generalized sublevel inverse (`genInvDecreasing`)**: the half-line sublevel
   infimum `sInf {t : ℝ | 0 < t ∧ φ t ≤ y}` on `(0, ∞)`, with nonnegativity, antitonicity on
   `(0, ∞)` when `lim_{t → +∞} φ t = 0`, strict positivity, exact attainment, and Galois
   correspondence when `φ` is continuous and antitone on `(0, ∞)`, two-sided inversion and strict
   decrease on `φ '' Set.Ioi 0` under `StrictAntiOn φ (Set.Ioi 0)`, and the explicit exponential
   witness `φ t = Real.exp (-t)`.
3. **Nonnegative half-line generalized superlevel inverse (`genInvIncreasing`)**: the half-line
   superlevel infimum `sInf {x : ℝ | 0 ≤ x ∧ y ≤ R x}` on `[0, ∞)`, with nonnegativity,
   monotonicity when `lim_{x → +∞} R x = +∞`, left-inversion under `StrictMonoOn R (Set.Ici 0)`,
   exact attainment and Galois correspondence for continuous monotone `R` above `R 0`, and the
   identity witness `R = id`.

## Main declarations

* `ProbabilityTheory.genInvSurvival`, `ProbabilityTheory.genInvSurvival_eq_sInf`,
  `ProbabilityTheory.genInvSurvival_one_sub_cdf`, `ProbabilityTheory.genInvSurvival_le_iff`,
  `ProbabilityTheory.apply_genInvSurvival`, `ProbabilityTheory.strictAntiOn_genInvSurvival`:
  generalized inverse survival function, `TauCeti` quantile bridge, Galois connection, exact
  attainment, and strict antitonicity.
* `ProbabilityTheory.genInvDecreasing`, `ProbabilityTheory.apply_genInvDecreasing_of_lt`,
  `ProbabilityTheory.genInvDecreasing_le_iff_of_lt`,
  `ProbabilityTheory.genInvDecreasing_apply_self`,
  `ProbabilityTheory.strictAntiOn_genInvDecreasing`: positive-axis decreasing generalized inverse,
  attainment, Galois connection, and exact inversion.
* `ProbabilityTheory.genInvIncreasing`, `ProbabilityTheory.genInvIncreasing_apply_self`,
  `ProbabilityTheory.apply_genInvIncreasing`, `ProbabilityTheory.genInvIncreasing_le_iff`:
  nonnegative half-line increasing generalized inverse, attainment, and Galois connection.

## References

* Song Liu, *Estimating the Arc Length of the Optimal ROC Curve and Lower Bounding the Maximal
  AUC*, arXiv:2110.09651 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace ProbabilityTheory

/-! ### Generalized inverse survival function -/

section GenInvSurvival

/-- Generalized inverse survival function `S^←(q) = Q_{1 - S}(1 - q)` of `S : ℝ → ℝ` at exceedance
level `q : ℝ`. -/
noncomputable def genInvSurvival (S : ℝ → ℝ) (q : ℝ) : ℝ :=
  genInvCdf (fun s ↦ 1 - S s) (1 - q)

/-- Function-level unfolding of `ProbabilityTheory.genInvSurvival` in terms of
`ProbabilityTheory.genInvCdf`. -/
theorem genInvSurvival_def (S : ℝ → ℝ) :
    genInvSurvival S = fun q ↦ genInvCdf (fun s ↦ 1 - S s) (1 - q) :=
  (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.genInvSurvival` at `(S, q)`. -/
@[grind =]
theorem genInvSurvival_apply (S : ℝ → ℝ) (q : ℝ) :
    genInvSurvival S q = genInvCdf (fun s ↦ 1 - S s) (1 - q) :=
  (rfl)

/-- The generalized inverse survival function of any constant function vanishes everywhere under the
real infimum convention. -/
@[simp]
theorem genInvSurvival_const (c q : ℝ) : genInvSurvival (fun _ ↦ c) q = 0 := by
  rw [genInvSurvival_apply, genInvCdf_const]

/-- Sublevel infimum representation `genInvSurvival S q = sInf {s : ℝ | S s ≤ q}`. -/
theorem genInvSurvival_eq_sInf (S : ℝ → ℝ) (q : ℝ) :
    genInvSurvival S q = sInf {s : ℝ | S s ≤ q} := by
  rw [genInvSurvival_apply, genInvCdf_apply]
  congr 1
  ext s
  exact sub_le_sub_iff_left 1

/-- For every Borel measure `μ` on `ℝ`, the generalized inverse survival function of
`s ↦ 1 - cdf μ s` at level `q` equals `μ.quantile (1 - q)`. -/
@[simp]
theorem genInvSurvival_one_sub_cdf (μ : Measure ℝ) (q : ℝ) :
    genInvSurvival (fun s ↦ 1 - cdf μ s) q = μ.quantile (1 - q) := by
  simp only [genInvSurvival_apply, sub_sub_cancel, genInvCdf_cdf]

/-- Complement duality: if `F s + S s = 1` for all `s`, then
`genInvSurvival S q = genInvCdf F (1 - q)`. -/
theorem genInvSurvival_eq_genInvCdf_one_sub {F S : ℝ → ℝ} (hFS : ∀ s, F s + S s = 1) (q : ℝ) :
    genInvSurvival S q = genInvCdf F (1 - q) := by
  have hF : (fun s ↦ 1 - S s) = F := funext fun s ↦ by linarith [hFS s]
  rw [genInvSurvival_apply, hF]

/-- Inverse complement duality: if `F s + S s = 1` for all `s`, then
`genInvCdf F q = genInvSurvival S (1 - q)`. -/
theorem genInvCdf_eq_genInvSurvival_one_sub {F S : ℝ → ℝ} (hFS : ∀ s, F s + S s = 1) (q : ℝ) :
    genInvCdf F q = genInvSurvival S (1 - q) := by
  rw [genInvSurvival_eq_genInvCdf_one_sub hFS (1 - q), sub_sub_cancel]

/-- Right-continuous sublevel bound: when `s ↦ 1 - S s` is a cumulative distribution function and
`0 < q`, `S (genInvSurvival S q) ≤ q`. -/
theorem apply_genInvSurvival_le {S : ℝ → ℝ} (hS : IsCdf (fun s ↦ 1 - S s)) {q : ℝ}
    (hq0 : 0 < q) : S (genInvSurvival S q) ≤ q := by
  rw [genInvSurvival_apply]
  linarith [hS.le_apply_genInvCdf (sub_lt_self 1 hq0)]

/-- Galois connection for `ProbabilityTheory.genInvSurvival` on `(0, 1)`: when `s ↦ 1 - S s` is a
cumulative distribution function and `0 < q < 1`, `genInvSurvival S q ≤ s ↔ S s ≤ q`. -/
theorem genInvSurvival_le_iff {S : ℝ → ℝ} (hS : IsCdf (fun s ↦ 1 - S s)) {q s : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) : genInvSurvival S q ≤ s ↔ S s ≤ q := by
  rw [genInvSurvival_apply, hS.genInvCdf_le_iff (sub_pos.mpr hq1) (sub_lt_self 1 hq0)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Strict Galois connection for `ProbabilityTheory.genInvSurvival` on `(0, 1)`: when
`s ↦ 1 - S s` is a cumulative distribution function and `0 < q < 1`,
`s < genInvSurvival S q ↔ q < S s`. -/
theorem lt_genInvSurvival_iff {S : ℝ → ℝ} (hS : IsCdf (fun s ↦ 1 - S s)) {q s : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) : s < genInvSurvival S q ↔ q < S s := by
  rw [← not_le, genInvSurvival_le_iff hS hq0 hq1, not_le]

/-- When `s ↦ 1 - S s` is a cumulative distribution function, `genInvSurvival S` is antitone on
`Set.Ioo 0 1`. -/
theorem antitoneOn_genInvSurvival {S : ℝ → ℝ} (hS : IsCdf (fun s ↦ 1 - S s)) :
    AntitoneOn (genInvSurvival S) (Set.Ioo 0 1) := by
  intro q₁ hq₁ q₂ hq₂ hle
  rw [genInvSurvival_apply, genInvSurvival_apply]
  exact hS.genInvCdf_mono (sub_pos.mpr hq₂.2) (sub_le_sub_left hle 1) (sub_lt_self 1 hq₁.1)

/-- Exact right-inverse attainment: if `S` is continuous and `s ↦ 1 - S s` is a cumulative
distribution function, then `S (genInvSurvival S q) = q` for all `q ∈ (0, 1)`. -/
theorem apply_genInvSurvival {S : ℝ → ℝ} (hcont : Continuous S) (hS : IsCdf (fun s ↦ 1 - S s))
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : S (genInvSurvival S q) = q := by
  have h := hS.apply_genInvCdf (continuous_const.sub hcont) (sub_pos.mpr hq1) (sub_lt_self 1 hq0)
  rw [genInvSurvival_apply]
  linarith

/-- If `S` is continuous and `s ↦ 1 - S s` is a cumulative distribution function, then
`genInvSurvival S` is strictly decreasing on `Set.Ioo 0 1`. -/
theorem strictAntiOn_genInvSurvival {S : ℝ → ℝ} (hcont : Continuous S)
    (hS : IsCdf (fun s ↦ 1 - S s)) : StrictAntiOn (genInvSurvival S) (Set.Ioo 0 1) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  exact hS.strictMonoOn_genInvCdf (continuous_const.sub hcont)
    ⟨sub_pos.mpr hq₂.2, sub_lt_self 1 hq₂.1⟩ ⟨sub_pos.mpr hq₁.2, sub_lt_self 1 hq₁.1⟩
    (sub_lt_sub_left hlt 1)

/-- Active nontrivial witness for `ProbabilityTheory.genInvSurvival`, realized by the standard
Gaussian survival function `x ↦ 1 - cdf (gaussianReal 0 1) x`. -/
theorem exists_continuous_strictAntiOn_genInvSurvival :
    ∃ S : ℝ → ℝ, Continuous S ∧ IsCdf (fun s ↦ 1 - S s) ∧
      StrictAntiOn (genInvSurvival S) (Set.Ioo 0 1) ∧
      ∀ q ∈ Set.Ioo (0 : ℝ) 1, S (genInvSurvival S q) = q := by
  let S : ℝ → ℝ := fun x ↦ 1 - cdf (gaussianReal 0 1) x
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hΦ_cont : Continuous (cdf (gaussianReal 0 1)) := Measure.continuous_cdf_of_noAtoms _
  have hS_cont : Continuous S := continuous_const.sub hΦ_cont
  have hS_cdf : IsCdf (fun s ↦ 1 - S s) := by
    have heq : (fun s ↦ 1 - S s) = cdf (gaussianReal 0 1) := funext fun s ↦ sub_sub_cancel 1 _
    rw [heq]
    exact isCdf_cdf (gaussianReal 0 1)
  exact ⟨S, hS_cont, hS_cdf, strictAntiOn_genInvSurvival hS_cont hS_cdf,
    fun _ hq ↦ apply_genInvSurvival hS_cont hS_cdf hq.1 hq.2⟩

end GenInvSurvival

/-! ### Positive-axis generalized sublevel inverse (`genInvDecreasing`) -/

section GenInvDecreasing

/-- Positive-axis generalized sublevel inverse `inf {t ∈ ℝ | 0 < t ∧ φ t ≤ y}` of `φ : ℝ → ℝ` at
level `y : ℝ`. -/
noncomputable def genInvDecreasing (φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ φ t ≤ y}

/-- Function-level unfolding of `ProbabilityTheory.genInvDecreasing`. -/
theorem genInvDecreasing_def (φ : ℝ → ℝ) :
    genInvDecreasing φ = fun y ↦ sInf {t : ℝ | 0 < t ∧ φ t ≤ y} :=
  (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.genInvDecreasing` at `(φ, y)`. -/
@[grind =]
theorem genInvDecreasing_apply (φ : ℝ → ℝ) (y : ℝ) :
    genInvDecreasing φ y = sInf {t : ℝ | 0 < t ∧ φ t ≤ y} :=
  (rfl)

/-- For any constant function `t ↦ c`, `genInvDecreasing` vanishes everywhere under the real
infimum convention. -/
@[simp]
theorem genInvDecreasing_const (c y : ℝ) : genInvDecreasing (fun _ ↦ c) y = 0 := by
  rw [genInvDecreasing_apply]
  by_cases h : c ≤ y
  · have hset : {t : ℝ | 0 < t ∧ c ≤ y} = Set.Ioi 0 := by
      ext t
      simp [h]
    rw [hset, csInf_Ioi]
  · simp [h]

/-- For every function `φ : ℝ → ℝ` and level `y : ℝ`, `0 ≤ genInvDecreasing φ y`. -/
theorem genInvDecreasing_nonneg (φ : ℝ → ℝ) (y : ℝ) : 0 ≤ genInvDecreasing φ y :=
  Real.sInf_nonneg fun _ ht ↦ ht.1.le

/-- One-sided upper bound: if `0 < t` and `φ t ≤ y`, then `genInvDecreasing φ y ≤ t`. -/
theorem genInvDecreasing_le_of_le {φ : ℝ → ℝ} {t y : ℝ} (ht : 0 < t) (hφ : φ t ≤ y) :
    genInvDecreasing φ y ≤ t :=
  csInf_le ⟨0, fun _ hs ↦ hs.1.le⟩ ⟨ht, hφ⟩

/-- If `lim_{t → +∞} φ t = 0`, then `{t : ℝ | 0 < t ∧ φ t ≤ y}` is nonempty for every `y > 0`. -/
theorem nonempty_setOf_pos_and_le {φ : ℝ → ℝ} (htend : Tendsto φ atTop (𝓝 0)) {y : ℝ}
    (hy : 0 < y) : {t : ℝ | 0 < t ∧ φ t ≤ y}.Nonempty := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hy))
  exact ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1),
    (hM (max M 1) (le_max_left M 1)).le⟩

/-- If `lim_{t → +∞} φ t = 0`, then `genInvDecreasing φ` is antitone on `Set.Ioi 0`. -/
theorem antitoneOn_genInvDecreasing {φ : ℝ → ℝ} (htend : Tendsto φ atTop (𝓝 0)) :
    AntitoneOn (genInvDecreasing φ) (Set.Ioi 0) := by
  intro y₁ hy₁ _ _ hle
  exact csInf_le_csInf ⟨0, fun _ ht ↦ ht.1.le⟩ (nonempty_setOf_pos_and_le htend hy₁)
    fun _ ht ↦ ⟨ht.1, ht.2.trans hle⟩

/-- If `φ` is continuous and antitone on `(0, ∞)` with `lim_{t → +∞} φ t = 0`, then for any
`x₀ > 0` and `0 < y < φ x₀`, `x₀ < genInvDecreasing φ y`. -/
theorem lt_genInvDecreasing_of_lt {φ : ℝ → ℝ} (hcont : ContinuousOn φ (Set.Ioi 0))
    (hanti : AntitoneOn φ (Set.Ioi 0)) (htend : Tendsto φ atTop (𝓝 0)) {x₀ y : ℝ} (hx₀ : 0 < x₀)
    (hy₀ : 0 < y) (hy₁ : y < φ x₀) : x₀ < genInvDecreasing φ y := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hcont x₀ hx₀)
    ((φ x₀ - y) / 2) (by linarith)
  have hbound : ∀ t ∈ {t : ℝ | 0 < t ∧ φ t ≤ y}, x₀ + δ / 2 ≤ t := by
    intro t ht
    by_contra! hlt
    rcases le_or_gt t x₀ with htx | hxt
    · exact hy₁.not_ge ((hanti ht.1 hx₀ htx).trans ht.2)
    · have hdist : dist t x₀ < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxt)]
        linarith
      have hb := hδ ht.1 hdist
      rw [Real.dist_eq] at hb
      linarith [(abs_lt.mp hb).1, ht.2]
  exact (lt_add_of_pos_right x₀ (half_pos hδ_pos)).trans_le
    (le_csInf (nonempty_setOf_pos_and_le htend hy₀) hbound)

/-- Under the hypotheses of `lt_genInvDecreasing_of_lt`, `0 < genInvDecreasing φ y`. -/
theorem genInvDecreasing_pos_of_lt {φ : ℝ → ℝ} (hcont : ContinuousOn φ (Set.Ioi 0))
    (hanti : AntitoneOn φ (Set.Ioi 0)) (htend : Tendsto φ atTop (𝓝 0)) {x₀ y : ℝ} (hx₀ : 0 < x₀)
    (hy₀ : 0 < y) (hy₁ : y < φ x₀) : 0 < genInvDecreasing φ y :=
  hx₀.trans (lt_genInvDecreasing_of_lt hcont hanti htend hx₀ hy₀ hy₁)

/-- Exact right-inverse attainment on `(0, ∞)`: if `φ` is continuous and antitone on `(0, ∞)` with
`lim_{t → +∞} φ t = 0`, then `φ (genInvDecreasing φ y) = y` whenever `0 < y < φ x₀` for some
`x₀ > 0`. -/
theorem apply_genInvDecreasing_of_lt {φ : ℝ → ℝ} (hcont : ContinuousOn φ (Set.Ioi 0))
    (hanti : AntitoneOn φ (Set.Ioi 0)) (htend : Tendsto φ atTop (𝓝 0)) {x₀ y : ℝ} (hx₀ : 0 < x₀)
    (hy₀ : 0 < y) (hy₁ : y < φ x₀) : φ (genInvDecreasing φ y) = y := by
  let t₀ := genInvDecreasing φ y
  have ht₀_pos : 0 < t₀ := genInvDecreasing_pos_of_lt hcont hanti htend hx₀ hy₀ hy₁
  have hbdd : BddBelow {t : ℝ | 0 < t ∧ φ t ≤ y} := ⟨0, fun _ ht ↦ ht.1.le⟩
  have h_le : φ t₀ ≤ y := by
    have hcl : t₀ ∈ closure {t : ℝ | 0 < t ∧ φ t ≤ y} :=
      csInf_mem_closure (nonempty_setOf_pos_and_le htend hy₀) hbdd
    have : (𝓝[{t : ℝ | 0 < t ∧ φ t ≤ y}] t₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    have hc_at : ContinuousWithinAt φ {t : ℝ | 0 < t ∧ φ t ≤ y} t₀ :=
      (hcont t₀ ht₀_pos).mono fun _ ht ↦ ht.1
    exact le_of_tendsto hc_at (eventually_mem_nhdsWithin.mono fun _ ht ↦ ht.2)
  refine le_antisymm h_le ?_
  by_contra! hlt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hcont t₀ ht₀_pos)
    ((y - φ t₀) / 2) (by linarith)
  let t₁ : ℝ := max (t₀ / 2) (t₀ - δ / 2)
  have ht₁_pos : 0 < t₁ := (half_pos ht₀_pos).trans_le (le_max_left _ _)
  have ht₁_lt : t₁ < t₀ := max_lt (half_lt_self ht₀_pos) (by linarith)
  have hdist : dist t₁ t₀ < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht₁_lt)]
    linarith [le_max_right (t₀ / 2) (t₀ - δ / 2)]
  have hb := hδ ht₁_pos hdist
  rw [Real.dist_eq] at hb
  have hφt₁ : φ t₁ ≤ y := by linarith [(abs_lt.mp hb).2]
  exact ht₁_lt.not_ge (genInvDecreasing_le_of_le ht₁_pos hφt₁)

/-- Galois connection on `(0, ∞)` for `ProbabilityTheory.genInvDecreasing`: under continuity,
antitonicity, `lim_{t → +∞} φ t = 0`, and `0 < y < φ x₀` (`x₀ > 0`), for every `t > 0` one has
`genInvDecreasing φ y ≤ t ↔ φ t ≤ y`. -/
theorem genInvDecreasing_le_iff_of_lt {φ : ℝ → ℝ} (hcont : ContinuousOn φ (Set.Ioi 0))
    (hanti : AntitoneOn φ (Set.Ioi 0)) (htend : Tendsto φ atTop (𝓝 0)) {x₀ y t : ℝ} (hx₀ : 0 < x₀)
    (hy₀ : 0 < y) (hy₁ : y < φ x₀) (ht : 0 < t) :
    genInvDecreasing φ y ≤ t ↔ φ t ≤ y :=
  ⟨fun hle ↦ (hanti (genInvDecreasing_pos_of_lt hcont hanti htend hx₀ hy₀ hy₁) ht hle).trans_eq
    (apply_genInvDecreasing_of_lt hcont hanti htend hx₀ hy₀ hy₁),
    genInvDecreasing_le_of_le ht⟩

/-- Left-inverse identity on `(0, ∞)`: if `φ` is strictly decreasing on `Set.Ioi 0`, then
`genInvDecreasing φ (φ t) = t` for every `t > 0`. -/
theorem genInvDecreasing_apply_self {φ : ℝ → ℝ} (hanti : StrictAntiOn φ (Set.Ioi 0)) {t : ℝ}
    (ht : 0 < t) : genInvDecreasing φ (φ t) = t := by
  refine le_antisymm (genInvDecreasing_le_of_le ht le_rfl) ?_
  rw [genInvDecreasing_apply]
  refine le_csInf ⟨t, ht, le_rfl⟩ fun s hs ↦ ?_
  by_contra! hlt
  exact hs.2.not_gt (hanti hs.1 ht hlt)

/-- If `φ` is strictly decreasing on `Set.Ioi 0`, then `genInvDecreasing φ` is strictly positive on
the image `φ '' Set.Ioi 0`. -/
theorem genInvDecreasing_pos_of_mem_image {φ : ℝ → ℝ} (hanti : StrictAntiOn φ (Set.Ioi 0))
    {y : ℝ} (hy : y ∈ φ '' Set.Ioi 0) : 0 < genInvDecreasing φ y := by
  rcases hy with ⟨t, ht, rfl⟩
  rwa [genInvDecreasing_apply_self hanti ht]

/-- Right-inverse identity on `φ '' Set.Ioi 0` when `φ` is strictly decreasing on `Set.Ioi 0`. -/
theorem apply_genInvDecreasing_of_mem_image {φ : ℝ → ℝ} (hanti : StrictAntiOn φ (Set.Ioi 0))
    {y : ℝ} (hy : y ∈ φ '' Set.Ioi 0) : φ (genInvDecreasing φ y) = y := by
  rcases hy with ⟨t, ht, rfl⟩
  rw [genInvDecreasing_apply_self hanti ht]

/-- If `φ` is strictly decreasing on `Set.Ioi 0`, then `genInvDecreasing φ` is strictly decreasing
on `φ '' Set.Ioi 0`. -/
theorem strictAntiOn_genInvDecreasing {φ : ℝ → ℝ} (hanti : StrictAntiOn φ (Set.Ioi 0)) :
    StrictAntiOn (genInvDecreasing φ) (φ '' Set.Ioi 0) := by
  rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ hlt
  rw [genInvDecreasing_apply_self hanti ht₁, genInvDecreasing_apply_self hanti ht₂]
  by_contra hle
  exact not_le_of_gt hlt (hanti.antitoneOn ht₁ ht₂ (not_lt.mp hle))

/-- Explicit evaluation of `ProbabilityTheory.genInvDecreasing` on the exponential survival kernel
`t ↦ Real.exp (-t)` for `y ∈ (0, 1)`. -/
theorem genInvDecreasing_exp_neg {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    genInvDecreasing (fun t ↦ Real.exp (-t)) y = -Real.log y := by
  have hanti : StrictAntiOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ioi 0) :=
    fun _ _ _ _ hlt ↦ Real.exp_lt_exp.mpr (neg_lt_neg hlt)
  have hpos : 0 < -Real.log y := neg_pos.mpr (Real.log_neg hy0 hy1)
  have hy_eq : Real.exp (-(-Real.log y)) = y := by
    rw [neg_neg, Real.exp_log hy0]
  rw [← hy_eq, genInvDecreasing_apply_self hanti hpos, hy_eq]

/-- Active nontrivial witness for `ProbabilityTheory.genInvDecreasing`, realized by
`φ t = Real.exp (-t)` on `(0, 1)`. -/
theorem exists_strictAntiOn_genInvDecreasing :
    ∃ φ : ℝ → ℝ, StrictAntiOn φ (Set.Ioi 0) ∧
      StrictAntiOn (genInvDecreasing φ) (Set.Ioo 0 1) ∧
      ∀ y ∈ Set.Ioo (0 : ℝ) 1, φ (genInvDecreasing φ y) = y := by
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-t)
  have hanti : StrictAntiOn φ (Set.Ioi 0) :=
    fun _ _ _ _ hlt ↦ Real.exp_lt_exp.mpr (neg_lt_neg hlt)
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ φ '' Set.Ioi 0 := fun y hy ↦
    ⟨-Real.log y, neg_pos.mpr (Real.log_neg hy.1 hy.2), by simp [φ, Real.exp_log hy.1]⟩
  exact ⟨φ, hanti, (strictAntiOn_genInvDecreasing hanti).mono hsub,
    fun y hy ↦ apply_genInvDecreasing_of_mem_image hanti (hsub hy)⟩

end GenInvDecreasing

/-! ### Nonnegative half-line generalized superlevel inverse (`genInvIncreasing`) -/

section GenInvIncreasing

/-- Nonnegative half-line generalized superlevel inverse `inf {x ∈ ℝ | 0 ≤ x ∧ y ≤ R x}` of
`R : ℝ → ℝ` at level `y : ℝ`. -/
noncomputable def genInvIncreasing (R : ℝ → ℝ) (y : ℝ) : ℝ :=
  sInf {x : ℝ | 0 ≤ x ∧ y ≤ R x}

/-- Function-level unfolding of `ProbabilityTheory.genInvIncreasing`. -/
theorem genInvIncreasing_def (R : ℝ → ℝ) :
    genInvIncreasing R = fun y ↦ sInf {x : ℝ | 0 ≤ x ∧ y ≤ R x} :=
  (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.genInvIncreasing` at `(R, y)`. -/
@[grind =]
theorem genInvIncreasing_apply (R : ℝ → ℝ) (y : ℝ) :
    genInvIncreasing R y = sInf {x : ℝ | 0 ≤ x ∧ y ≤ R x} :=
  (rfl)

/-- For any constant function `x ↦ c`, `genInvIncreasing` vanishes everywhere under the real
infimum convention. -/
@[simp]
theorem genInvIncreasing_const (c y : ℝ) : genInvIncreasing (fun _ ↦ c) y = 0 := by
  rw [genInvIncreasing_apply]
  by_cases h : y ≤ c
  · have hset : {x : ℝ | 0 ≤ x ∧ y ≤ c} = Set.Ici 0 := by
      ext x
      simp [h]
    rw [hset, csInf_Ici]
  · simp [h]

/-- For every function `R : ℝ → ℝ` and level `y : ℝ`, `0 ≤ genInvIncreasing R y`. -/
theorem genInvIncreasing_nonneg (R : ℝ → ℝ) (y : ℝ) : 0 ≤ genInvIncreasing R y :=
  Real.sInf_nonneg fun _ hx ↦ hx.1

/-- One-sided upper bound: if `0 ≤ x` and `y ≤ R x`, then `genInvIncreasing R y ≤ x`. -/
theorem genInvIncreasing_le_of_le {R : ℝ → ℝ} {x y : ℝ} (hx : 0 ≤ x) (hR : y ≤ R x) :
    genInvIncreasing R y ≤ x :=
  csInf_le ⟨0, fun _ hs ↦ hs.1⟩ ⟨hx, hR⟩

/-- If `lim_{x → +∞} R x = +∞`, then `{x : ℝ | 0 ≤ x ∧ y ≤ R x}` is nonempty for every `y : ℝ`. -/
theorem nonempty_setOf_nonneg_and_le {R : ℝ → ℝ} (htend : Tendsto R atTop atTop) (y : ℝ) :
    {x : ℝ | 0 ≤ x ∧ y ≤ R x}.Nonempty := by
  obtain ⟨K, hK⟩ := (tendsto_atTop.mp htend (y + 1)).exists_forall_of_atTop
  exact ⟨max K 0, le_max_right K 0, by linarith [hK (max K 0) (le_max_left K 0)]⟩

/-- If `lim_{x → +∞} R x = +∞`, then `genInvIncreasing R` is monotone nondecreasing on `ℝ`. -/
theorem monotone_genInvIncreasing {R : ℝ → ℝ} (htend : Tendsto R atTop atTop) :
    Monotone (genInvIncreasing R) := by
  intro _ y₂ hle
  exact csInf_le_csInf ⟨0, fun _ hx ↦ hx.1⟩ (nonempty_setOf_nonneg_and_le htend y₂)
    fun _ hx ↦ ⟨hx.1, hle.trans hx.2⟩

/-- Left-inverse identity on `[0, ∞)`: if `R` is strictly increasing on `Set.Ici 0`, then
`genInvIncreasing R (R x) = x` for every `x ≥ 0`. -/
theorem genInvIncreasing_apply_self {R : ℝ → ℝ} (hmono : StrictMonoOn R (Set.Ici 0)) {x : ℝ}
    (hx : 0 ≤ x) : genInvIncreasing R (R x) = x := by
  refine le_antisymm (genInvIncreasing_le_of_le hx le_rfl) ?_
  rw [genInvIncreasing_apply]
  refine le_csInf ⟨x, hx, le_rfl⟩ fun z hz ↦ ?_
  by_contra! hlt
  exact hz.2.not_gt (hmono hz.1 hx hlt)

/-- Exact right-inverse attainment on `[0, ∞)`: if `R` is continuous on `Set.Ici 0` with
`lim_{x → +∞} R x = +∞`, then `R (genInvIncreasing R y) = y` for every `y ≥ R 0`. -/
theorem apply_genInvIncreasing {R : ℝ → ℝ} (hcont : ContinuousOn R (Set.Ici 0))
    (htend : Tendsto R atTop atTop) {y : ℝ} (hy : R 0 ≤ y) :
    R (genInvIncreasing R y) = y := by
  let x₀ := genInvIncreasing R y
  have hx₀_nn : 0 ≤ x₀ := genInvIncreasing_nonneg R y
  have hbdd : BddBelow {x : ℝ | 0 ≤ x ∧ y ≤ R x} := ⟨0, fun _ hx ↦ hx.1⟩
  have hy_le : y ≤ R x₀ := by
    have hcl : x₀ ∈ closure {x : ℝ | 0 ≤ x ∧ y ≤ R x} :=
      csInf_mem_closure (nonempty_setOf_nonneg_and_le htend y) hbdd
    have : (𝓝[{x : ℝ | 0 ≤ x ∧ y ≤ R x}] x₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    have hc_at : ContinuousWithinAt R {x : ℝ | 0 ≤ x ∧ y ≤ R x} x₀ :=
      (hcont x₀ hx₀_nn).mono fun _ hx ↦ hx.1
    exact ge_of_tendsto hc_at (eventually_mem_nhdsWithin.mono fun _ hx ↦ hx.2)
  refine le_antisymm ?_ hy_le
  rcases hx₀_nn.eq_or_lt with h0 | hx₀_pos
  · dsimp only [x₀] at h0
    rwa [← h0]
  · by_contra! hgt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hcont x₀ hx₀_nn)
      ((R x₀ - y) / 2) (by linarith)
    let z₁ : ℝ := max 0 (x₀ - δ / 2)
    have hz₁_nn : 0 ≤ z₁ := le_max_left 0 _
    have hz₁_lt : z₁ < x₀ := max_lt hx₀_pos (by linarith)
    have hdist : dist z₁ x₀ < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hz₁_lt)]
      linarith [le_max_right 0 (x₀ - δ / 2)]
    have hb := hδ hz₁_nn hdist
    rw [Real.dist_eq] at hb
    have hRz₁ : y ≤ R z₁ := by linarith [(abs_lt.mp hb).1]
    exact hz₁_lt.not_ge (genInvIncreasing_le_of_le hz₁_nn hRz₁)

/-- Galois connection on `[0, ∞)` for `ProbabilityTheory.genInvIncreasing`: if `R` is continuous
and monotone nondecreasing on `Set.Ici 0` with `lim_{x → +∞} R x = +∞`, then for all `y ≥ R 0`
and `x ≥ 0`, `genInvIncreasing R y ≤ x ↔ y ≤ R x`. -/
theorem genInvIncreasing_le_iff {R : ℝ → ℝ} (hcont : ContinuousOn R (Set.Ici 0))
    (hmono : MonotoneOn R (Set.Ici 0)) (htend : Tendsto R atTop atTop) {y x : ℝ} (hy : R 0 ≤ y)
    (hx : 0 ≤ x) : genInvIncreasing R y ≤ x ↔ y ≤ R x :=
  ⟨fun hle ↦ (apply_genInvIncreasing hcont htend hy).symm.trans_le
    (hmono (genInvIncreasing_nonneg R y) hx hle),
    genInvIncreasing_le_of_le hx⟩

/-- Explicit evaluation of `ProbabilityTheory.genInvIncreasing` on the identity map `id : ℝ → ℝ`. -/
@[simp, grind =]
theorem genInvIncreasing_id (y : ℝ) : genInvIncreasing id y = max 0 y := by
  rcases le_or_gt 0 y with hy | hy
  · rw [max_eq_right hy]
    exact genInvIncreasing_apply_self (strictMono_id.strictMonoOn (Set.Ici 0)) hy
  · rw [max_eq_left hy.le]
    exact le_antisymm (genInvIncreasing_le_of_le le_rfl hy.le) (genInvIncreasing_nonneg id y)

/-- Active nontrivial witness for `ProbabilityTheory.genInvIncreasing`, realized by `R = id`. -/
theorem exists_genInvIncreasing_galois :
    ∃ R : ℝ → ℝ, ContinuousOn R (Set.Ici 0) ∧ StrictMonoOn R (Set.Ici 0) ∧
      Tendsto R atTop atTop ∧ ∀ y ≥ R 0, ∀ x ≥ 0, genInvIncreasing R y ≤ x ↔ y ≤ R x :=
  ⟨id, continuousOn_id, strictMono_id.strictMonoOn (Set.Ici 0), tendsto_id,
    fun _ hy _ hx ↦ genInvIncreasing_le_iff continuousOn_id monotoneOn_id tendsto_id hy hx⟩

end GenInvIncreasing

end ProbabilityTheory
