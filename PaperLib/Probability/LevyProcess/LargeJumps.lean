module

public import PaperLib.Probability.LevyProcess.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Pathwise Large-Jump Extraction, Dyadic Approximation, and Measurability

Develops pathwise extraction and measurability for jumps exceeding a positive threshold `a > 0`
along càdlàg real paths and càdlàg real Lévy processes:

1. **Large-jump set, counting process, and jump sum** (`ProbabilityTheory.largeJumpSet`,
   `ProbabilityTheory.finite_largeJumpSet`, `ProbabilityTheory.largeJumpCount`,
   `ProbabilityTheory.largeJumpPart`, `ProbabilityTheory.smallJumpPart`): finiteness on `(0, t]`
   via pathwise oscillation covers, monotonicity, nonnegativity, and shifted increment identities.
2. **First large-jump time** (`ProbabilityTheory.firstLargeJumpTime`,
   `ProbabilityTheory.firstLargeJumpTime_pos`, `ProbabilityTheory.firstLargeJumpTime_le_ofReal_iff`,
   `ProbabilityTheory.largeJumpCount_eq_zero_of_lt_firstLargeJumpTime`,
   `ProbabilityTheory.largeJumpPart_eq_zero_of_lt_firstLargeJumpTime`): strict positivity and
   exact vanishing of the count and sum prior to the first threshold exceedance.
3. **Càdlàg regularity, dyadic approximation, and measurability**
   (`ProbabilityTheory.isCadlag_largeJumpPart`, `ProbabilityTheory.isCadlag_smallJumpPart`,
   `ProbabilityTheory.dyadicJumpSum`, `ProbabilityTheory.tendsto_dyadicJumpSum`,
   `ProbabilityTheory.measurable_largeJumpPart`, `ProbabilityTheory.measurable_smallJumpPart`,
   `ProbabilityTheory.measurable_largeJumpCount`,
   `ProbabilityTheory.measurable_firstLargeJumpTime`).

## Main declarations

* `ProbabilityTheory.largeJumpSet`, `ProbabilityTheory.finite_largeJumpSet`,
  `ProbabilityTheory.largeJumpCount`, `ProbabilityTheory.largeJumpPart`,
  `ProbabilityTheory.smallJumpPart`, `ProbabilityTheory.firstLargeJumpTime`.
* `ProbabilityTheory.largeJumpPart_eq_sum`, `ProbabilityTheory.largeJumpPart_sub_eq_shift`,
  `ProbabilityTheory.largeJumpCount_sub_eq_shift`,
  `ProbabilityTheory.firstLargeJumpTime_pos`,
  `ProbabilityTheory.firstLargeJumpTime_le_ofReal_iff`,
  `ProbabilityTheory.largeJumpCount_eq_zero_of_lt_firstLargeJumpTime`,
  `ProbabilityTheory.largeJumpPart_eq_zero_of_lt_firstLargeJumpTime`.
* `ProbabilityTheory.isCadlag_largeJumpPart`, `ProbabilityTheory.isCadlag_smallJumpPart`,
  `ProbabilityTheory.dyadicJumpSum`, `ProbabilityTheory.tendsto_dyadicJumpSum`,
  `ProbabilityTheory.measurable_largeJumpPart`, `ProbabilityTheory.measurable_smallJumpPart`,
  `ProbabilityTheory.measurable_largeJumpCount`, `ProbabilityTheory.measurable_firstLargeJumpTime`.

## References

* Martin Minchev, *On a moment determinacy conjecture of Bertoin and Yor*, arXiv:2607.00132
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

section PathwiseExtraction

/-- Set of times in `(0, t]` where the real path `f` has a jump of size at least `a`. -/
def largeJumpSet (f : ℝ → ℝ) (a t : ℝ) : Set ℝ :=
  {s : ℝ | s ∈ Set.Ioc 0 t ∧ a ≤ pathJump f s}

/-- Defining equation for `largeJumpSet`. -/
theorem largeJumpSet_def (f : ℝ → ℝ) (a t : ℝ) :
    largeJumpSet f a t = {s : ℝ | s ∈ Set.Ioc 0 t ∧ a ≤ pathJump f s} := (rfl)

/-- Membership criterion for `largeJumpSet`. -/
@[simp, grind =] theorem mem_largeJumpSet_iff (f : ℝ → ℝ) (a t s : ℝ) :
    s ∈ largeJumpSet f a t ↔ s ∈ Set.Ioc 0 t ∧ a ≤ pathJump f s := Iff.rfl

private lemma isCadlag_continuousWithinAt_Ioi_real {f : ℝ → ℝ}
    (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ))) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousWithinAt f (Ioi t) t := by
  let t' : ℝ≥0 := ⟨t, ht⟩
  have hmap : Tendsto Real.toNNReal (𝓝[>] t) (𝓝[>] t') :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by have hc := (continuous_real_toNNReal.tendsto t).mono_left
            (nhdsWithin_le_nhds (s := Ioi t)); rwa [Real.toNNReal_of_nonneg ht] at hc)
      (by filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
          change t' < Real.toNNReal s
          rw [← NNReal.coe_lt_coe, Real.coe_toNNReal s (ht.trans hs.le)]; exact hs)
  exact ((hf.isRightContinuous t').tendsto.comp hmap).congr'
    (by filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
        simp [Real.coe_toNNReal s (ht.trans hs.le)])

private lemma exists_ball_avoid_jump {f : ℝ → ℝ} (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ)))
    {t : ℝ} {η : ℝ} (hη : 0 < η) (x : ℝ) (hx : x ∈ Icc 0 t) :
    ∃ r > 0, (∀ u v, u ∈ Icc 0 t → v ∈ Icc 0 t → u ∈ Metric.ball x r → v ∈ Metric.ball x r →
      u < v → (x ≤ u → f v - f u < 2 * η) ∧ (u < x → v < x → f v - f u < 2 * η) ∧
        (u < x → x ≤ v → f v - f u < pathJump f x + 2 * η)) ∧
      (∀ s ∈ Set.Ioc 0 t, s ∈ Metric.ball x r → s ≠ x → |pathJump f s| < 2 * η) := by
  obtain ⟨δ₁, hδ₁, hR⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (isCadlag_continuousWithinAt_Ioi_real hf hx.1) η hη
  obtain ⟨δ₂, hδ₂, hL⟩ : ∃ δ₂ > 0, ∀ y ∈ Iio x, dist y x < δ₂ →
      0 < x → dist (f y) (pathLeftLim f x) < η := by
    rcases hx.1.eq_or_lt with rfl | hxpos
    · exact ⟨1, one_pos, fun _ _ _ h ↦ absurd h (lt_irrefl 0)⟩
    · obtain ⟨δ₂, hδ₂, hL⟩ := Metric.tendsto_nhdsWithin_nhds.mp
        (tendsto_pathLeftLim hf hxpos) η hη
      exact ⟨δ₂, hδ₂, fun y hy hdy _ ↦ hL hy hdy⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u v hu _ hub hvb huv ↦ ?_, fun s hs hsb hsne ↦ ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq] at hub hvb
    have hu1 : dist u x < δ₁ := (Real.dist_eq u x).symm ▸ hub.trans_le (min_le_left _ _)
    have hv1 : dist v x < δ₁ := (Real.dist_eq v x).symm ▸ hvb.trans_le (min_le_left _ _)
    have hu2 : dist u x < δ₂ := (Real.dist_eq u x).symm ▸ hub.trans_le (min_le_right _ _)
    have hv2 : dist v x < δ₂ := (Real.dist_eq v x).symm ▸ hvb.trans_le (min_le_right _ _)
    have hR' {z : ℝ} (hxz : x ≤ z) (hz : dist z x < δ₁) : |f z - f x| < η := by
      rcases hxz.eq_or_lt with rfl | hlt
      · simpa using hη
      · simpa [Real.dist_eq] using hR hlt hz
    refine ⟨fun hxu ↦ ?_, fun hux hvx ↦ ?_, fun hux hxv ↦ ?_⟩
    · have hv_fx := hR' (hxu.trans huv.le) hv1; have hu_fx := hR' hxu hu1
      linarith [le_abs_self (f v - f x), neg_abs_le (f u - f x)]
    · have hxpos := hu.1.trans_lt hux
      have hu_lx : |f u - pathLeftLim f x| < η := by simpa [Real.dist_eq] using hL u hux hu2 hxpos
      have hv_lx : |f v - pathLeftLim f x| < η := by simpa [Real.dist_eq] using hL v hvx hv2 hxpos
      linarith [le_abs_self (f v - pathLeftLim f x), neg_abs_le (f u - pathLeftLim f x)]
    · have hxpos := hu.1.trans_lt hux
      have hu_lx : |f u - pathLeftLim f x| < η := by simpa [Real.dist_eq] using hL u hux hu2 hxpos
      have hv_fx := hR' hxv hv1
      have hju : f v - f u = (f v - f x) + pathJump f x + (pathLeftLim f x - f u) := by
        rw [pathJump_def]; ring
      linarith [le_abs_self (f v - f x), le_abs_self (pathLeftLim f x - f u),
        abs_sub_comm (f u) (pathLeftLim f x)]
  · rw [Metric.mem_ball, Real.dist_eq] at hsb
    rcases lt_or_gt_of_ne hsne with hslt | hsgt
    · have hxpos : 0 < x := hs.1.trans hslt
      have hxs : x - s < δ₂ := by
        have hlt := lt_of_lt_of_le hsb (min_le_right _ _)
        rwa [abs_of_neg (sub_neg.mpr hslt), neg_sub] at hlt
      have hfs : |f s - pathLeftLim f x| < η := by
        have hsx : dist s x < δ₂ := by simpa [Real.dist_eq, abs_of_neg (sub_neg.mpr hslt)] using hxs
        simpa [Real.dist_eq] using hL s hslt hsx hxpos
      have hleft : |pathLeftLim f s - pathLeftLim f x| ≤ η := by
        refine le_of_tendsto ((tendsto_pathLeftLim hf hs.1).sub_const _).abs ?_
        filter_upwards [Ioo_mem_nhdsLT (sub_lt_self s (sub_pos.mpr hxs))] with y hy
        have hdy : dist y x < δ₂ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hy.2.trans hslt))]; linarith [hy.1]
        have hly : |f y - pathLeftLim f x| < η := by
          simpa [Real.dist_eq] using hL y (hy.2.trans hslt) hdy hxpos
        exact hly.le
      rw [pathJump_def]
      calc |f s - pathLeftLim f s|
          = |(f s - pathLeftLim f x) - (pathLeftLim f s - pathLeftLim f x)| := by ring_nf
        _ ≤ |f s - pathLeftLim f x| + |pathLeftLim f s - pathLeftLim f x| := abs_sub _ _
        _ < 2 * η := by linarith
    · have hsdist : dist s x < δ₁ := (Real.dist_eq s x).symm ▸ hsb.trans_le (min_le_left _ _)
      have hfs : |f s - f x| < η := by simpa [Real.dist_eq] using hR hsgt hsdist
      have hleft : |pathLeftLim f s - f x| ≤ η := by
        refine le_of_tendsto ((tendsto_pathLeftLim hf hs.1).sub_const _).abs ?_
        filter_upwards [Ioo_mem_nhdsLT hsgt] with y hy
        have hdy : dist y x < δ₁ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
          linarith [abs_lt.mp hsb, min_le_left δ₁ δ₂, hy.2]
        exact (by simpa [Real.dist_eq] using hR hy.1 hdy : |f y - f x| < η).le
      rw [pathJump_def]
      calc |f s - pathLeftLim f s|
          = |(f s - f x) - (pathLeftLim f s - f x)| := by ring_nf
        _ ≤ |f s - f x| + |pathLeftLim f s - f x| := abs_sub _ _
        _ < 2 * η := by linarith

private lemma finite_abs_largeJumpSet {f : ℝ → ℝ} (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ)))
    {a : ℝ} (ha : 0 < a) (t : ℝ) :
    {s : ℝ | s ∈ Set.Ioc 0 t ∧ a ≤ |pathJump f s|}.Finite := by
  by_cases ht : t ≤ 0
  · refine Set.finite_empty.subset fun s hs ↦ ?_; linarith [hs.1.1, hs.1.2]
  have hcover : ∀ x : ℝ, ∃ r > 0, x ∈ Icc 0 t →
      {s : ℝ | s ∈ Set.Ioc 0 t ∧ a ≤ |pathJump f s|} ∩ Metric.ball x r ⊆ {x} := by
    intro x
    by_cases hx : x ∈ Icc 0 t
    · obtain ⟨r, hr, -, hjp⟩ := exists_ball_avoid_jump hf (by positivity : 0 < a / 3) x hx
      refine ⟨r, hr, fun _ s ⟨hs, hsb⟩ ↦ ?_⟩
      by_contra hsne
      exact ((hjp s hs.1 hsb hsne).trans_le (by linarith)).not_ge hs.2
    · exact ⟨1, one_pos, fun hx' ↦ absurd hx' hx⟩
  choose r hr_pos hr_sub using hcover
  obtain ⟨b, hb_sub, hb_fin, hb_cov⟩ := isCompact_Icc.elim_finite_subcover_image
    (c := fun x ↦ Metric.ball x (r x))
    (fun x _ ↦ Metric.isOpen_ball) (fun x hx ↦ mem_biUnion hx (Metric.mem_ball_self (hr_pos x)))
  refine hb_fin.subset fun s hs ↦ ?_
  obtain ⟨x, hxb, hsU⟩ := mem_iUnion₂.mp (hb_cov ⟨hs.1.1.le, hs.1.2⟩)
  rw [show s = x from hr_sub x (hb_sub hxb) ⟨hs, hsU⟩]
  exact hxb

/-- For any càdlàg path on `[0, ∞)` and any threshold `a > 0`, the set of jump times in `(0, t]`
with jump size at least `a` is finite. -/
theorem finite_largeJumpSet {f : ℝ → ℝ} (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ))) {a : ℝ}
    (ha : 0 < a) (t : ℝ) : (largeJumpSet f a t).Finite :=
  (finite_abs_largeJumpSet hf ha t).subset fun _ hs ↦ ⟨hs.1, hs.2.trans (le_abs_self _)⟩

/-- Number of jumps of size at least `a` in `(0, t]`. -/
def largeJumpCount (f : ℝ → ℝ) (a t : ℝ) : ℕ := (largeJumpSet f a t).ncard

/-- Defining equation for `largeJumpCount`. -/
theorem largeJumpCount_def (f : ℝ → ℝ) (a t : ℝ) :
    largeJumpCount f a t = (largeJumpSet f a t).ncard := (rfl)

/-- Sum of jumps of size at least `a` in `(0, t]`. -/
def largeJumpPart (f : ℝ → ℝ) (a t : ℝ) : ℝ :=
  ∑' s : ↑(largeJumpSet f a t), pathJump f s

/-- Defining equation for `largeJumpPart`. -/
theorem largeJumpPart_def (f : ℝ → ℝ) (a t : ℝ) :
    largeJumpPart f a t = ∑' s : ↑(largeJumpSet f a t), pathJump f s := (rfl)

/-- On any càdlàg path and positive threshold `a > 0`, `largeJumpPart f a t` is the finite sum over
`(finite_largeJumpSet hf ha t).toFinset`. -/
theorem largeJumpPart_eq_sum {f : ℝ → ℝ} (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ))) {a : ℝ}
    (ha : 0 < a) (t : ℝ) :
    largeJumpPart f a t = ∑ s ∈ (finite_largeJumpSet hf ha t).toFinset, pathJump f s := by
  let hfin := finite_largeJumpSet hf ha t
  rw [largeJumpPart_def]
  have _ : Fintype ↑(largeJumpSet f a t) := hfin.fintype
  rw [tsum_fintype]
  let e : ↑(largeJumpSet f a t) ≃ ↑hfin.toFinset :=
    Equiv.subtypeEquivRight fun _ ↦ hfin.mem_toFinset.symm
  exact (Fintype.sum_equiv e (fun b ↦ pathJump f b.val)
      (fun s ↦ pathJump f s.val) fun _ ↦ rfl).trans
    (Finset.sum_coe_sort hfin.toFinset (pathJump f))

/-- For `t ≤ 0`, `largeJumpPart f a t = 0`. -/
@[simp, grind =] theorem largeJumpPart_of_nonpos (f : ℝ → ℝ) (a : ℝ) {t : ℝ} (ht : t ≤ 0) :
    largeJumpPart f a t = 0 := by
  have hempty : largeJumpSet f a t = ∅ := Set.eq_empty_of_forall_notMem fun s hs ↦ by
    linarith [hs.1.1, hs.1.2]
  simp [largeJumpPart_def, hempty]

/-- For `t ≤ 0`, `largeJumpCount f a t = 0`. -/
@[simp, grind =] theorem largeJumpCount_of_nonpos (f : ℝ → ℝ) (a : ℝ) {t : ℝ} (ht : t ≤ 0) :
    largeJumpCount f a t = 0 := by
  have hempty : largeJumpSet f a t = ∅ := Set.eq_empty_of_forall_notMem fun s hs ↦ by
    linarith [hs.1.1, hs.1.2]
  simp [largeJumpCount_def, hempty]

/-- For `a ≥ 0`, `largeJumpPart f a t` is nonnegative. -/
theorem largeJumpPart_nonneg (f : ℝ → ℝ) {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    0 ≤ largeJumpPart f a t :=
  largeJumpPart_def f a t ▸ tsum_nonneg fun s ↦ ha.trans s.property.2

/-- For a càdlàg path and `a > 0`, `largeJumpPart f a` is monotone nondecreasing in `t`. -/
theorem monotone_largeJumpPart {f : ℝ → ℝ} (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ))) {a : ℝ}
    (ha : 0 < a) : Monotone (largeJumpPart f a) := by
  intro s t hst
  rw [largeJumpPart_eq_sum hf ha s, largeJumpPart_eq_sum hf ha t]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) (fun x hx _ ↦ ?_)
  · rw [Set.Finite.mem_toFinset] at hx ⊢; exact ⟨⟨hx.1.1, hx.1.2.trans hst⟩, hx.2⟩
  · rw [Set.Finite.mem_toFinset] at hx; exact ha.le.trans hx.2

/-- Small-jump process obtained by subtracting `largeJumpPart` from `ξ`. -/
def smallJumpPart {Ω : Type*} (ξ : ℝ → Ω → ℝ) (a : ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  ξ t ω - largeJumpPart (ξ · ω) a t

/-- Defining equation for `smallJumpPart`. -/
theorem smallJumpPart_def {Ω : Type*} (ξ : ℝ → Ω → ℝ) (a : ℝ) (t : ℝ) (ω : Ω) :
    smallJumpPart ξ a t ω = ξ t ω - largeJumpPart (ξ · ω) a t := (rfl)

/-- `smallJumpPart` vanishes at `t = 0` when `ξ 0 ω = 0`. -/
@[simp, grind =] theorem smallJumpPart_zero {Ω : Type*} {ξ : ℝ → Ω → ℝ}
    (h0 : ∀ ω, ξ 0 ω = 0) (a : ℝ) (ω : Ω) :
    smallJumpPart ξ a 0 ω = 0 := by simp [smallJumpPart_def, h0 ω]

/-- First time `s > 0` at which `f` has a jump of size at least `a`, in `ℝ≥0∞`. -/
def firstLargeJumpTime (f : ℝ → ℝ) (a : ℝ) : ℝ≥0∞ :=
  ⨅ s ∈ {s : ℝ | 0 < s ∧ a ≤ pathJump f s}, ENNReal.ofReal s

/-- Defining equation for `firstLargeJumpTime`. -/
theorem firstLargeJumpTime_def (f : ℝ → ℝ) (a : ℝ) :
    firstLargeJumpTime f a =
      ⨅ s ∈ {s : ℝ | 0 < s ∧ a ≤ pathJump f s}, ENNReal.ofReal s := (rfl)

/-- For any càdlàg path and `a > 0`, `firstLargeJumpTime f a` is strictly positive. -/
theorem firstLargeJumpTime_pos {f : ℝ → ℝ} (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ))) {a : ℝ}
    (ha : 0 < a) : 0 < firstLargeJumpTime f a := by
  let S := (finite_largeJumpSet hf ha 1).toFinset
  by_cases hS : S.Nonempty
  · let s₀ := S.min' hS
    have hs₀ := (finite_largeJumpSet hf ha 1).mem_toFinset.mp (Finset.min'_mem S hS)
    refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hs₀.1.1) ?_
    rw [firstLargeJumpTime_def]
    refine le_iInf₂ fun s hs ↦ ENNReal.ofReal_le_ofReal ?_
    by_cases hs1 : s ≤ 1
    · exact Finset.min'_le S s ((finite_largeJumpSet hf ha 1).mem_toFinset.mpr ⟨⟨hs.1, hs1⟩, hs.2⟩)
    · exact hs₀.1.2.trans (not_le.mp hs1).le
  · refine lt_of_lt_of_le zero_lt_one ?_
    rw [firstLargeJumpTime_def]
    refine le_iInf₂ fun s hs ↦ ENNReal.one_le_ofReal.mpr ?_
    by_contra! hle
    exact hS ⟨s, (finite_largeJumpSet hf ha 1).mem_toFinset.mpr ⟨⟨hs.1, hle.le⟩, hs.2⟩⟩

/-- Equivalence between `firstLargeJumpTime f a ≤ ENNReal.ofReal t` and `1 ≤ largeJumpCount f a t`
for càdlàg paths, `a > 0`, and `t ≥ 0`. -/
theorem firstLargeJumpTime_le_ofReal_iff {f : ℝ → ℝ} (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ)))
    {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t) :
    firstLargeJumpTime f a ≤ ENNReal.ofReal t ↔ 1 ≤ largeJumpCount f a t := by
  constructor
  · intro hle
    by_contra! h0
    have hempty : largeJumpSet f a t = ∅ :=
      (Set.ncard_eq_zero (finite_largeJumpSet hf ha t)).mp (Nat.lt_one_iff.mp h0)
    let S := (finite_largeJumpSet hf ha (t + 1)).toFinset
    let bound : ℝ := if hS : S.Nonempty then S.min' hS else t + 1
    have hgt : t < bound := by
      dsimp only [bound]; split_ifs with hS
      · have hm := (finite_largeJumpSet hf ha (t + 1)).mem_toFinset.mp (Finset.min'_mem S hS)
        by_contra! hle'
        have : S.min' hS ∈ largeJumpSet f a t := ⟨⟨hm.1.1, hle'⟩, hm.2⟩
        simp [hempty] at this
      · linarith
    have hlow : ENNReal.ofReal bound ≤ firstLargeJumpTime f a := by
      rw [firstLargeJumpTime_def]
      refine le_iInf₂ fun s hs ↦ ENNReal.ofReal_le_ofReal ?_
      have hst : t < s := by
        by_contra! hsle
        have : s ∈ largeJumpSet f a t := ⟨⟨hs.1, hsle⟩, hs.2⟩
        simp [hempty] at this
      dsimp only [bound]; split_ifs with hS
      · by_cases hs1 : s ≤ t + 1
        · exact Finset.min'_le S s
            ((finite_largeJumpSet hf ha (t + 1)).mem_toFinset.mpr ⟨⟨hs.1, hs1⟩, hs.2⟩)
        · exact ((finite_largeJumpSet hf ha (t + 1)).mem_toFinset.mp
            (Finset.min'_mem S hS)).1.2.trans (not_le.mp hs1).le
      · by_contra! hslt
        exact hS ⟨s, (finite_largeJumpSet hf ha (t + 1)).mem_toFinset.mpr
          ⟨⟨hs.1, hslt.le⟩, hs.2⟩⟩
    exact ((ENNReal.ofReal_lt_ofReal_iff (ht.trans_lt hgt)).mpr hgt |>.trans_le
      (hlow.trans hle)).false
  · intro h1
    obtain ⟨s, hs⟩ :=
      Set.nonempty_of_ncard_ne_zero (by rw [← largeJumpCount_def]; exact Nat.ne_of_gt h1)
    rw [firstLargeJumpTime_def]
    exact (iInf₂_le s ⟨hs.1.1, hs.2⟩).trans (ENNReal.ofReal_le_ofReal hs.1.2)

/-- For a càdlàg path and `a > 0`, no large jumps occur in `(0, t]` before
`firstLargeJumpTime f a`. -/
theorem largeJumpCount_eq_zero_of_lt_firstLargeJumpTime {f : ℝ → ℝ}
    (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ))) {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t)
    (hlt : ENNReal.ofReal t < firstLargeJumpTime f a) :
    largeJumpCount f a t = 0 := by
  have hnot : ¬ (1 ≤ largeJumpCount f a t) :=
    mt (firstLargeJumpTime_le_ofReal_iff hf ha ht).mpr (not_le_of_gt hlt)
  exact Nat.lt_one_iff.mp (not_le.mp hnot)

/-- For a càdlàg path and `a > 0`, `largeJumpPart f a t = 0` whenever `ENNReal.ofReal t` is
strictly before `firstLargeJumpTime f a`. -/
theorem largeJumpPart_eq_zero_of_lt_firstLargeJumpTime {f : ℝ → ℝ}
    (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ))) {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t)
    (hlt : ENNReal.ofReal t < firstLargeJumpTime f a) :
    largeJumpPart f a t = 0 := by
  have hempty : largeJumpSet f a t = ∅ := by
    rw [← Set.ncard_eq_zero (finite_largeJumpSet hf ha t), ← largeJumpCount_def]
    exact largeJumpCount_eq_zero_of_lt_firstLargeJumpTime hf ha ht hlt
  simp [largeJumpPart_def, hempty]

private lemma isCadlag_shift_sub {f : ℝ → ℝ} (hf : IsCadlag (fun u : ℝ≥0 ↦ f (u : ℝ)))
    {s : ℝ} (hs : 0 ≤ s) : IsCadlag (fun u : ℝ≥0 ↦ f (s + u) - f s) := by
  let s' : ℝ≥0 := ⟨s, hs⟩
  have hsub : IsCadlag (fun u : ℝ≥0 ↦ f ((s' + u : ℝ≥0) : ℝ)) := by
    refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
    · have hmap : Tendsto (fun v : ℝ≥0 ↦ s' + v) (𝓝[>] u) (𝓝[>] (s' + u)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((continuous_const_add s').tendsto u |>.mono_left nhdsWithin_le_nhds)
          (by filter_upwards [self_mem_nhdsWithin] with v hv; exact add_lt_add_right hv s')
      exact (hf.isRightContinuous (s' + u)).tendsto.comp hmap
    · obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT (s' + u)
      refine ⟨l, hl.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_const_add s').tendsto u |>.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with v hv; exact add_lt_add_right hv s'))⟩
  have heq : (fun u : ℝ≥0 ↦ f (s + u) - f s) = fun u : ℝ≥0 ↦ f ((s' + u : ℝ≥0) : ℝ) - f s := by
    ext u; rfl
  exact heq ▸ hsub.sub IsCadlag.const

private lemma pathJump_shift_sub {f : ℝ → ℝ} (hf : IsCadlag (fun u : ℝ≥0 ↦ f (u : ℝ)))
    {s : ℝ} (hs : 0 ≤ s) {u : ℝ} (hu : 0 < u) :
    pathJump (fun r ↦ f (s + r) - f s) u = pathJump f (s + u) := by
  have hlim : Tendsto (fun r ↦ f (s + r) - f s) (𝓝[<] u) (𝓝 (pathLeftLim f (s + u) - f s)) := by
    have hmap : Tendsto (fun r : ℝ ↦ s + r) (𝓝[<] u) (𝓝[<] (s + u)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_const_add s).tendsto u |>.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with r (hr : r < u); exact add_lt_add_right hr s)
    exact ((tendsto_pathLeftLim hf (by linarith)).comp hmap).sub_const _
  rw [pathJump_def, pathJump_def, pathLeftLim_eq_of_tendsto hu hlim]; ring

private lemma largeJumpFinset_sdiff_eq_image {f : ℝ → ℝ}
    (hf : IsCadlag (fun u : ℝ≥0 ↦ f (u : ℝ))) {a : ℝ} (ha : 0 < a) {s t : ℝ} (hs : 0 ≤ s) :
    (finite_largeJumpSet hf ha t).toFinset \ (finite_largeJumpSet hf ha s).toFinset =
      ((finite_largeJumpSet (f := fun r ↦ f (s + r) - f s)
        (isCadlag_shift_sub hf hs) ha (t - s)).toFinset).image (s + ·) := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_image, Set.Finite.mem_toFinset, mem_largeJumpSet_iff,
    mem_Ioc, not_and, not_le]
  constructor
  · rintro ⟨⟨⟨hx0, hxt⟩, hxa⟩, hnot⟩
    have hxs : s < x := by by_contra! hle; exact (hnot ⟨hx0, hle⟩).not_ge hxa
    refine ⟨x - s, ⟨⟨sub_pos.mpr hxs, sub_le_sub_right hxt s⟩, ?_⟩, by ring⟩
    rwa [pathJump_shift_sub hf hs (sub_pos.mpr hxs), add_sub_cancel]
  · rintro ⟨u, ⟨⟨hu0, hut⟩, hua⟩, rfl⟩
    refine ⟨⟨⟨by linarith, by linarith⟩, ?_⟩, fun _ ↦ by linarith⟩
    rwa [← pathJump_shift_sub hf hs hu0]

/-- Increment of `largeJumpPart` on `(s, t]` depends only on the shifted increments
`u ↦ f (s + u) - f s` on `[0, t - s]`. -/
theorem largeJumpPart_sub_eq_shift {f : ℝ → ℝ} (hf : IsCadlag (fun u : ℝ≥0 ↦ f (u : ℝ)))
    {a : ℝ} (ha : 0 < a) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    largeJumpPart f a t - largeJumpPart f a s =
      largeJumpPart (fun u ↦ f (s + u) - f s) a (t - s) := by
  let hg := isCadlag_shift_sub hf hs
  rw [largeJumpPart_eq_sum hf ha t, largeJumpPart_eq_sum hf ha s,
    largeJumpPart_eq_sum hg ha (t - s)]
  have hsub : (finite_largeJumpSet hf ha s).toFinset ⊆ (finite_largeJumpSet hf ha t).toFinset :=
    fun x hx ↦ (finite_largeJumpSet hf ha t).mem_toFinset.mpr
      (let hx' := (finite_largeJumpSet hf ha s).mem_toFinset.mp hx
       ⟨⟨hx'.1.1, hx'.1.2.trans hst⟩, hx'.2⟩)
  rw [← Finset.sum_sdiff_eq_sub hsub, largeJumpFinset_sdiff_eq_image hf ha hs,
    Finset.sum_image (fun _ _ _ _ h ↦ add_right_injective s h)]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu' := (finite_largeJumpSet hg ha (t - s)).mem_toFinset.mp hu
  exact (pathJump_shift_sub hf hs hu'.1.1).symm

/-- Increment of `largeJumpCount` on `(s, t]` equals `largeJumpCount` of the shifted path on
`[0, t - s]`. -/
theorem largeJumpCount_sub_eq_shift {f : ℝ → ℝ} (hf : IsCadlag (fun u : ℝ≥0 ↦ f (u : ℝ)))
    {a : ℝ} (ha : 0 < a) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    largeJumpCount f a t - largeJumpCount f a s =
      largeJumpCount (fun u ↦ f (s + u) - f s) a (t - s) := by
  let hg := isCadlag_shift_sub hf hs
  rw [largeJumpCount_def, largeJumpCount_def, largeJumpCount_def,
    Set.ncard_eq_toFinset_card _ (finite_largeJumpSet hf ha t),
    Set.ncard_eq_toFinset_card _ (finite_largeJumpSet hf ha s),
    Set.ncard_eq_toFinset_card _ (finite_largeJumpSet hg ha (t - s))]
  have hsub : (finite_largeJumpSet hf ha s).toFinset ⊆ (finite_largeJumpSet hf ha t).toFinset :=
    fun x hx ↦ (finite_largeJumpSet hf ha t).mem_toFinset.mpr
      (let hx' := (finite_largeJumpSet hf ha s).mem_toFinset.mp hx
       ⟨⟨hx'.1.1, hx'.1.2.trans hst⟩, hx'.2⟩)
  rw [← Finset.card_sdiff_of_subset hsub, largeJumpFinset_sdiff_eq_image hf ha hs,
    Finset.card_image_of_injective _ (add_right_injective s)]

/-- Every càdlàg path yields a càdlàg `largeJumpPart` path on `ℝ≥0`. -/
theorem isCadlag_largeJumpPart {f : ℝ → ℝ} (hf : IsCadlag (fun u : ℝ≥0 ↦ f (u : ℝ)))
    {a : ℝ} (ha : 0 < a) :
    IsCadlag (fun t : ℝ≥0 ↦ largeJumpPart f a (t : ℝ)) := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [continuousWithinAt_Ioi_iff_Ici]
    let S := (finite_largeJumpSet hf ha ((t : ℝ) + 1)).toFinset \
      (finite_largeJumpSet hf ha (t : ℝ)).toFinset
    let b : ℝ := if hS : S.Nonempty then min (S.min' hS) ((t : ℝ) + 1) else (t : ℝ) + 1
    have htb : (t : ℝ) < b := by
      dsimp only [b]; split_ifs with hS
      · refine lt_min ?_ (by linarith)
        have hm := Finset.min'_mem S hS
        simp only [S, Finset.mem_sdiff, Set.Finite.mem_toFinset, mem_largeJumpSet_iff, mem_Ioc,
          not_and, not_le] at hm
        by_contra! hle; exact (hm.2 ⟨hm.1.1.1, hle⟩).not_ge hm.1.2
      · linarith
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      NNReal.continuous_coe.continuousWithinAt.tendsto (Iio_mem_nhds htb)] with
      s (hts : t ≤ s) hsb
    have hsb' : (s : ℝ) < b := hsb
    have hsub : (finite_largeJumpSet hf ha (s : ℝ)).toFinset =
        (finite_largeJumpSet hf ha (t : ℝ)).toFinset := by
      ext x; simp only [Set.Finite.mem_toFinset, mem_largeJumpSet_iff, mem_Ioc]
      refine ⟨fun ⟨⟨hx0, hxs⟩, hxa⟩ ↦ ⟨⟨hx0, ?_⟩, hxa⟩,
        fun ⟨⟨hx0, hxt⟩, hxa⟩ ↦ ⟨⟨hx0, hxt.trans hts⟩, hxa⟩⟩
      by_contra! htx
      have hb1 : b ≤ (t : ℝ) + 1 := by dsimp only [b]; split_ifs <;> simp
      have hxS : x ∈ S := by
        simp only [S, Finset.mem_sdiff, Set.Finite.mem_toFinset, mem_largeJumpSet_iff, mem_Ioc,
          not_and, not_le]
        exact ⟨⟨⟨hx0, by linarith⟩, hxa⟩, fun h ↦ absurd h.2 (not_le.mpr htx)⟩
      have hmin : b ≤ x := by
        dsimp only [b]; split_ifs with hS
        · exact (min_le_left _ _).trans (Finset.min'_le S x hxS)
        · exact False.elim (hS ⟨x, hxS⟩)
      linarith
    rw [largeJumpPart_eq_sum hf ha (t : ℝ), largeJumpPart_eq_sum hf ha (s : ℝ), hsub]
  · rcases eq_or_ne t 0 with rfl | ht0
    · refine ⟨0, ?_⟩
      have hempty : Set.Iio (0 : ℝ≥0) = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦
        not_lt_of_ge x.val_nonneg hx
      rw [nhdsWithin, hempty, Filter.principal_empty, inf_bot_eq]; exact tendsto_bot
    · have htpos : (0 : ℝ) < t := NNReal.coe_pos.mpr (pos_of_ne_zero ht0)
      let L := (finite_largeJumpSet hf ha (t : ℝ)).toFinset.filter (fun x ↦ x < (t : ℝ))
      let m : ℝ := if hL : L.Nonempty then L.max' hL else 0
      have hm_lt : m < (t : ℝ) := by
        dsimp only [m]; split_ifs with hL
        · exact (Finset.mem_filter.mp (Finset.max'_mem L hL)).2
        · exact htpos
      refine ⟨∑ x ∈ L, pathJump f x, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin,
        NNReal.continuous_coe.continuousWithinAt.tendsto (Ioi_mem_nhds hm_lt)] with
        s (hst : s < t) hms
      have hms' : m < (s : ℝ) := hms
      have hsub : (finite_largeJumpSet hf ha (s : ℝ)).toFinset = L := by
        ext x
        simp only [L, Finset.mem_filter, Set.Finite.mem_toFinset, mem_largeJumpSet_iff, mem_Ioc]
        refine ⟨fun ⟨⟨hx0, hxs⟩, hxa⟩ ↦ ⟨⟨⟨hx0, hxs.trans hst.le⟩, hxa⟩,
          hxs.trans_lt (NNReal.coe_lt_coe.mpr hst)⟩, fun ⟨⟨⟨hx0, _⟩, hxa⟩, hxt⟩ ↦ ?_⟩
        refine ⟨⟨hx0, ?_⟩, hxa⟩
        have hxL : x ∈ L := by
          simp only [L, Finset.mem_filter, Set.Finite.mem_toFinset, mem_largeJumpSet_iff, mem_Ioc]
          exact ⟨⟨⟨hx0, hxt.le⟩, hxa⟩, hxt⟩
        have hxm : x ≤ m := by
          dsimp only [m]; split_ifs with hL
          · exact Finset.le_max' L x hxL
          · exact False.elim (hL ⟨x, hxL⟩)
        linarith
      rw [largeJumpPart_eq_sum hf ha (s : ℝ), hsub]

/-- Every path of `smallJumpPart ξ a · ω` is càdlàg on `ℝ≥0` when `ξ` is a càdlàg Lévy process
and `a > 0`. -/
theorem isCadlag_smallJumpPart {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℝ → Ω → ℝ} (hξ : IsLevyProcess P ξ) {a : ℝ} (ha : 0 < a) (ω : Ω) :
    IsCadlag (fun t : ℝ≥0 ↦ smallJumpPart ξ a (t : ℝ) ω) :=
  (hξ.isCadlag ω).sub (isCadlag_largeJumpPart (hξ.isCadlag ω) ha)

/-- Uniform-grid discrete sum of a functional `g` over increments of `f` on `[0, t]`. -/
def dyadicJumpSum {E : Type*} [AddCommMonoid E] (g : ℝ → E) (f : ℝ → ℝ) (t : ℝ) (N : ℕ) : E :=
  ∑ k ∈ Finset.range (N + 1),
    g (f (((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) * t) -
      f ((k : ℝ) / ((N + 1 : ℕ) : ℝ) * t))

/-- Defining equation for `dyadicJumpSum`. -/
theorem dyadicJumpSum_def {E : Type*} [AddCommMonoid E] (g : ℝ → E) (f : ℝ → ℝ) (t : ℝ)
    (N : ℕ) :
    dyadicJumpSum g f t N =
      ∑ k ∈ Finset.range (N + 1),
        g (f (((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) * t) -
          f ((k : ℝ) / ((N + 1 : ℕ) : ℝ) * t)) := (rfl)

private lemma finset_pair_dist_pos (S : Finset ℝ) :
    ∃ ρ > 0, ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → ρ ≤ |s - s'| := by
  let P2 := (S ×ˢ S).filter (fun p : ℝ × ℝ ↦ p.1 ≠ p.2)
  by_cases hP2 : P2.Nonempty
  · refine ⟨P2.inf' hP2 (fun p ↦ |p.1 - p.2|),
      (Finset.lt_inf'_iff hP2).mpr fun p hp ↦
        abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp).2),
      fun s hs s' hs' hne ↦ by
        have hmem : (s, s') ∈ P2 := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs, hs'⟩, hne⟩
        exact Finset.inf'_le (fun p : ℝ × ℝ ↦ |p.1 - p.2|) hmem⟩
  · exact ⟨1, one_pos, fun s hs s' hs' hne ↦
      False.elim (hP2 ⟨(s, s'), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs, hs'⟩, hne⟩⟩)⟩

/-- For any continuous `g : ℝ → E` vanishing on `(-∞, δ]` (`δ > 0`) and any càdlàg path `f`,
the discrete jump-functional sum `dyadicJumpSum g f t N` converges as `N → ∞` to the sum of
`g (pathJump f s)` over jumps of size at least `δ` in `(0, t]`. -/
theorem tendsto_dyadicJumpSum {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    (hg : Continuous g) {δ : ℝ} (hδ : 0 < δ) (hg0 : ∀ x ≤ δ, g x = 0)
    {f : ℝ → ℝ} (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ))) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N ↦ dyadicJumpSum g f t N) atTop
      (𝓝 (∑ s ∈ (finite_largeJumpSet hf hδ t).toFinset, g (pathJump f s))) := by
  rcases ht.eq_or_lt with rfl | ht0
  · have hS0 : (finite_largeJumpSet hf hδ 0).toFinset = ∅ := by
      ext s; simp only [Set.Finite.mem_toFinset, mem_largeJumpSet_iff, mem_Ioc, Finset.notMem_empty,
        iff_false, not_and]; intro h; linarith [h.1, h.2]
    simp [dyadicJumpSum_def, hg0 0 hδ.le, hS0]
  let S := (finite_largeJumpSet hf hδ t).toFinset
  obtain ⟨ρ', hρ', hsep⟩ := finset_pair_dist_pos S
  have hcover : ∀ x : Icc 0 t, ∃ r > 0,
      (∀ u v, u ∈ Icc 0 t → v ∈ Icc 0 t → u ∈ Metric.ball x.val r → v ∈ Metric.ball x.val r →
        u < v → (x.val ∈ S → x.val = u ∨ x.val < u ∨ v < x.val) → f v - f u < δ) ∧
      (∀ s ∈ S, s ∈ Metric.ball x.val r → s = x.val) := by
    intro x
    let η : ℝ := if x.val ∈ S then δ / 3 else (δ - max (pathJump f x.val) 0) / 3
    have hη : 0 < η := by
      dsimp only [η]; split_ifs with hxS
      · positivity
      · have hlt : pathJump f x.val < δ := by
          rcases x.property.1.eq_or_lt with h0 | hxpos
          · simpa [← h0] using hδ
          · by_contra! hle
            exact hxS ((finite_largeJumpSet hf hδ t).mem_toFinset.mpr ⟨⟨hxpos, x.property.2⟩, hle⟩)
        linarith [max_lt hlt hδ]
    have hη_le : η ≤ δ / 3 := by
      dsimp only [η]; split_ifs
      · rfl
      · linarith [le_max_right (pathJump f x.val) 0]
    obtain ⟨r, hr, hosc, hjp⟩ := exists_ball_avoid_jump hf hη x.val x.property
    refine ⟨r, hr, fun u v hu hv hub hvb huv hsplit ↦ ?_, fun s hs hsb ↦ ?_⟩
    · rcases le_or_gt x.val u with hxu | hux
      · exact (hosc u v hu hv hub hvb huv).1 hxu |>.trans (by linarith)
      · rcases lt_or_ge v x.val with hvx | hxv
        · exact (hosc u v hu hv hub hvb huv).2.1 hux hvx |>.trans (by linarith)
        · have hxnot : x.val ∉ S := fun hxS ↦ by rcases hsplit hxS with rfl | _ | _ <;> linarith
          have hη_eq : η = (δ - max (pathJump f x.val) 0) / 3 := by simp [η, hxnot]
          exact ((hosc u v hu hv hub hvb huv).2.2 hux hxv).trans
            (by linarith [le_max_left (pathJump f x.val) 0, le_max_right (pathJump f x.val) 0])
    · by_contra hsne
      have hs' := (finite_largeJumpSet hf hδ t).mem_toFinset.mp hs
      have hbd := (hjp s hs'.1 hsb hsne).trans_le (by linarith : 2 * η ≤ δ)
      linarith [le_abs_self (pathJump f s), hs'.2]
  choose r hr_pos hr_osc hr_uniq using hcover
  obtain ⟨ρ, hρ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := (0 : ℝ)) (b := t))
    (c := fun x : Icc 0 t ↦ Metric.ball x.val (r x))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos _)⟩)
  let step (N k : ℕ) : ℝ := (k : ℝ) / ((N + 1 : ℕ) : ℝ) * t
  have hstep_mem {N k : ℕ} (hk : k ≤ N + 1) : step N k ∈ Icc 0 t :=
    ⟨by dsimp only [step]; positivity,
     mul_le_of_le_one_left ht0.le ((div_le_one (by positivity)).mpr (by exact_mod_cast hk))⟩
  have hstep_diff (N k : ℕ) : step N (k + 1) - step N k = t / ((N + 1 : ℕ) : ℝ) := by
    dsimp only [step]; push_cast; ring
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ N ≥ N₀, t / ((N + 1 : ℕ) : ℝ) < min ρ ρ' := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (t / min ρ ρ')
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hN1 : (N₀ : ℝ) < (N + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_of_le hN
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [(div_lt_iff₀ (lt_min hρ hρ')).mp hN₀]
  let kOf (N : ℕ) (s : ℝ) : ℕ := ⌈s / t * ((N + 1 : ℕ) : ℝ)⌉₊ - 1
  have hkOf_spec {N : ℕ} {s : ℝ} (hs : s ∈ Set.Ioc 0 t) :
      kOf N s < N + 1 ∧ s ∈ Set.Ioc (step N (kOf N s)) (step N (kOf N s + 1)) := by
    have hq_pos : 0 < s / t * ((N + 1 : ℕ) : ℝ) := mul_pos (div_pos hs.1 ht0) (by positivity)
    have hq_le : s / t * ((N + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) :=
      mul_le_of_le_one_left (by positivity) ((div_le_one ht0).mpr hs.2)
    have hc_pos : 0 < ⌈s / t * ((N + 1 : ℕ) : ℝ)⌉₊ := Nat.ceil_pos.mpr hq_pos
    have hc_le : ⌈s / t * ((N + 1 : ℕ) : ℝ)⌉₊ ≤ N + 1 := Nat.ceil_le.mpr hq_le
    have hadd : kOf N s + 1 = ⌈s / t * ((N + 1 : ℕ) : ℝ)⌉₊ := Nat.sub_add_cancel hc_pos
    have hlt_q : (kOf N s : ℝ) < s / t * ((N + 1 : ℕ) : ℝ) := Nat.lt_ceil.mp (by omega)
    have hq_le' : s / t * ((N + 1 : ℕ) : ℝ) ≤ (kOf N s + 1 : ℕ) := hadd ▸ Nat.le_ceil _
    have hn1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    refine ⟨by omega, ?_, ?_⟩
    · calc step N (kOf N s) < (s / t * ((N + 1 : ℕ) : ℝ)) / ((N + 1 : ℕ) : ℝ) * t := by
              dsimp only [step]; gcongr
          _ = s := by field_simp [ht0.ne', hn1]
    · calc s = (s / t * ((N + 1 : ℕ) : ℝ)) / ((N + 1 : ℕ) : ℝ) * t := by field_simp [ht0.ne', hn1]
          _ ≤ step N (kOf N s + 1) := by dsimp only [step]; gcongr
  have hkOf_inj {N : ℕ} (hN : N₀ ≤ N) :
      ∀ s₁ ∈ S, ∀ s₂ ∈ S, kOf N s₁ = kOf N s₂ → s₁ = s₂ := by
    intro s₁ hs₁ s₂ hs₂ hkeq; by_contra hne
    have h1 := (hkOf_spec (N := N) ((finite_largeJumpSet hf hδ t).mem_toFinset.mp hs₁).1).2
    have h2 := (hkOf_spec (N := N) ((finite_largeJumpSet hf hδ t).mem_toFinset.mp hs₂).1).2
    rw [hkeq] at h1
    have hdist : |s₁ - s₂| < t / ((N + 1 : ℕ) : ℝ) := by
      rw [abs_sub_lt_iff, ← hstep_diff N (kOf N s₂)]
      exact ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
    linarith [hdist.trans ((hN₀ N hN).trans_le (min_le_right _ _)), hsep s₁ hs₁ s₂ hs₂ hne]
  have hsum_eq {N : ℕ} (hN : N₀ ≤ N) :
      dyadicJumpSum g f t N = ∑ s ∈ S, g (f (step N (kOf N s + 1)) - f (step N (kOf N s))) := by
    rw [dyadicJumpSum_def]
    have hzero : ∀ k ∈ Finset.range (N + 1),
        (∀ s ∈ S, kOf N s ≠ k) → g (f (step N (k + 1)) - f (step N k)) = 0 := by
      intro k hk hno
      have hk_lt : k < N + 1 := Finset.mem_range.mp hk
      obtain ⟨x, hxsub⟩ := hleb (step N k) (hstep_mem hk_lt.le)
      have huv : step N k < step N (k + 1) := by
        linarith [show 0 < t / ((N + 1 : ℕ) : ℝ) by positivity, hstep_diff N k]
      have hu_mem : step N k ∈ Metric.ball x.val (r x) := hxsub (Metric.mem_ball_self hρ)
      have hv_mem : step N (k + 1) ∈ Metric.ball x.val (r x) := hxsub (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr huv), hstep_diff]
        exact (hN₀ N hN).trans_le (min_le_left _ _))
      have hsplit : x.val ∈ S → x.val = step N k ∨ x.val < step N k ∨ step N (k + 1) < x.val := by
        intro hxS; by_contra! hnot
        have hxin : x.val ∈ Set.Ioc (step N k) (step N (k + 1)) :=
          ⟨lt_of_le_of_ne hnot.2.1 hnot.1.symm, hnot.2.2⟩
        have h1 := (hkOf_spec (N := N) ((finite_largeJumpSet hf hδ t).mem_toFinset.mp hxS).1).2
        refine hno x.val hxS (by_contra fun hne ↦ ?_)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : step N (kOf N x.val + 1) ≤ step N k := by
            dsimp only [step]
            have : ((kOf N x.val + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hlt
            gcongr
          linarith [h1.2, hxin.1]
        · have : step N (k + 1) ≤ step N (kOf N x.val) := by
            dsimp only [step]
            have : ((k + 1 : ℕ) : ℝ) ≤ (kOf N x.val : ℝ) := Nat.cast_le.mpr hgt
            gcongr
          linarith [h1.1, hxin.2]
      exact hg0 _ (hr_osc x (step N k) (step N (k + 1))
        (hstep_mem hk_lt.le) (hstep_mem hk_lt) hu_mem hv_mem huv hsplit).le
    rw [← Finset.sum_subset (Finset.image_subset_iff.mpr fun s hs ↦
        Finset.mem_range.mpr
          (hkOf_spec (N := N) ((finite_largeJumpSet hf hδ t).mem_toFinset.mp hs).1).1)
      (fun k hk hk_not ↦ hzero k hk fun s hs hkeq ↦ hk_not (Finset.mem_image.mpr ⟨s, hs, hkeq⟩))]
    exact Finset.sum_image fun s₁ hs₁ s₂ hs₂ hkeq ↦ hkOf_inj hN s₁ hs₁ s₂ hs₂ hkeq
  have hterm : ∀ s ∈ S, Tendsto (fun N ↦ g (f (step N (kOf N s + 1)) - f (step N (kOf N s))))
      atTop (𝓝 (g (pathJump f s))) := by
    intro s hs
    have hs' := (finite_largeJumpSet hf hδ t).mem_toFinset.mp hs
    have hdiv : Tendsto (fun N : ℕ ↦ t / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).congr
          fun N ↦ by push_cast; rfl)
    have hleft : Tendsto (fun N ↦ f (step N (kOf N s))) atTop (𝓝 (pathLeftLim f s)) := by
      refine (tendsto_pathLeftLim hf hs'.1.1).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_of_tendsto_of_tendsto_of_le_of_le
            (by simpa only [sub_zero] using (tendsto_const_nhds (x := s)).sub hdiv)
            tendsto_const_nhds
            (fun N ↦ by linarith [(hkOf_spec (N := N) hs'.1).2.2, hstep_diff N (kOf N s)])
            (fun N ↦ (hkOf_spec (N := N) hs'.1).2.1.le))
          (.of_forall fun N ↦ (hkOf_spec (N := N) hs'.1).2.1))
    have hright : Tendsto (fun N ↦ f (step N (kOf N s + 1))) atTop (𝓝 (f s)) := by
      refine (continuousWithinAt_Ioi_iff_Ici.mp
        (isCadlag_continuousWithinAt_Ioi_real hf hs'.1.1.le)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (by simpa only [add_zero] using (tendsto_const_nhds (x := s)).add hdiv)
            (fun N ↦ (hkOf_spec (N := N) hs'.1).2.2)
            fun N ↦ by linarith [(hkOf_spec (N := N) hs'.1).2.1, hstep_diff N (kOf N s)])
          (.of_forall fun N ↦ (hkOf_spec (N := N) hs'.1).2.2))
    exact (hg.tendsto (pathJump f s)).comp (hright.sub hleft)
  exact (tendsto_finsetSum S hterm).congr' (eventually_atTop.mpr ⟨N₀, fun N hN ↦ (hsum_eq hN).symm⟩)

private def jumpRamp (a ε x : ℝ) : ℝ :=
  if x ≤ a - ε then 0 else if x ≤ a then ((x - (a - ε)) / ε) * x else x

private lemma continuous_jumpRamp {a ε : ℝ} (hε : 0 < ε) : Continuous (jumpRamp a ε) := by
  unfold jumpRamp
  refine Continuous.if_le continuous_const ?_ continuous_id continuous_const fun x hx ↦ ?_
  · refine Continuous.if_le (((continuous_id.sub continuous_const).div_const ε).mul continuous_id)
      continuous_id continuous_id continuous_const fun x hx ↦ ?_
    simp [hx, div_self hε.ne']
  · simp [hx, hε.le]

private lemma jumpRamp_of_le {a ε x : ℝ} (hx : x ≤ a - ε) : jumpRamp a ε x = 0 := by
  simp [jumpRamp, hx]

private lemma jumpRamp_of_ge {a ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : a ≤ x) :
    jumpRamp a ε x = x := by
  have h1 : ¬ x ≤ a - ε := by linarith
  rcases hx.eq_or_lt with rfl | hgt
  · simp [jumpRamp, h1, div_self hε.ne']
  · simp [jumpRamp, h1, hgt.not_ge]

private def countRamp (a ε x : ℝ) : ℝ :=
  if x ≤ a - ε then 0 else if x ≤ a then (x - (a - ε)) / ε else 1

private lemma continuous_countRamp {a ε : ℝ} (hε : 0 < ε) : Continuous (countRamp a ε) := by
  unfold countRamp
  refine Continuous.if_le continuous_const ?_ continuous_id continuous_const fun x hx ↦ ?_
  · refine Continuous.if_le ((continuous_id.sub continuous_const).div_const ε)
      continuous_const continuous_id continuous_const fun x hx ↦ ?_
    simp [hx, div_self hε.ne']
  · simp [hx, hε.le]

private lemma tendsto_rampSum {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f : ℝ → ℝ} (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ))) {a : ℝ} (ha : 0 < a) (t : ℝ)
    {φ : ℝ → ℝ → E} (hφ0 : ∀ ε > 0, ∀ x ≤ a - ε, φ ε x = 0)
    (hφ1 : ∀ ε > 0, ∀ x ≥ a, φ ε x = φ 1 x) :
    Tendsto (fun m : ℕ ↦ ∑ s ∈ (finite_largeJumpSet hf (show 0 < a - a / ((m : ℝ) + 3) by
        have : a / ((m : ℝ) + 3) ≤ a / 3 :=
          div_le_div_of_nonneg_left ha.le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
        linarith) t).toFinset, φ (a / ((m : ℝ) + 3)) (pathJump f s))
      atTop (𝓝 (∑ s ∈ (finite_largeJumpSet hf ha t).toFinset, φ 1 (pathJump f s))) := by
  let ε (m : ℕ) : ℝ := a / ((m : ℝ) + 3)
  have hε_pos (m : ℕ) : 0 < ε m := by dsimp only [ε]; positivity
  have hδ_pos (m : ℕ) : 0 < a - ε m := by
    have : ε m ≤ a / 3 :=
      div_le_div_of_nonneg_left ha.le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    linarith
  let S := (finite_largeJumpSet hf (by positivity : 0 < a / 2) t).toFinset
  let L := (S.filter (fun s ↦ pathJump f s < a)).image (pathJump f)
  have hM : ∃ M : ℕ, ∀ s ∈ S, pathJump f s < a → pathJump f s ≤ a - ε M := by
    by_cases hL : L.Nonempty
    · let gap := a - L.max' hL
      obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp (Finset.max'_mem L hL)
      have hgap : 0 < gap := sub_pos.mpr (hy_eq ▸ (Finset.mem_filter.mp hy).2)
      obtain ⟨M, hM⟩ := exists_nat_gt (a / gap)
      refine ⟨M, fun s hs hlt ↦ ?_⟩
      have hεM : ε M < gap := by
        dsimp only [ε]; rw [div_lt_iff₀ (by positivity)]
        have h1 : a < gap * (M : ℝ) := by
          rw [mul_comm]; exact (div_lt_iff₀ hgap).mp hM
        linarith [show 0 < 3 * gap by positivity]
      linarith [Finset.le_max' L _ (Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hlt⟩, rfl⟩)]
    · exact ⟨0, fun s hs hlt ↦ False.elim (hL ⟨pathJump f s,
        Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hlt⟩, rfl⟩⟩)⟩
  obtain ⟨M, hM⟩ := hM
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨M, fun m hm ↦ ?_⟩)
  have hεm : ε m ≤ ε M := by dsimp only [ε]; gcongr
  have hδm : a / 2 ≤ a - ε m := by
    have : ε m ≤ a / 3 :=
      div_le_div_of_nonneg_left ha.le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    linarith
  have hsub : (finite_largeJumpSet hf ha t).toFinset ⊆
      (finite_largeJumpSet hf (hδ_pos m) t).toFinset := fun s hs ↦ by
    rw [Set.Finite.mem_toFinset, mem_largeJumpSet_iff] at hs ⊢
    exact ⟨hs.1, by linarith [hε_pos m, hs.2]⟩
  dsimp only
  rw [← Finset.sum_subset hsub]
  · exact Finset.sum_congr rfl fun s hs ↦
      (hφ1 (ε m) (hε_pos m) _ ((finite_largeJumpSet hf ha t).mem_toFinset.mp hs).2).symm
  · intro s hs hnot
    have hs' := (finite_largeJumpSet hf (hδ_pos m) t).mem_toFinset.mp hs
    have hs_lt : pathJump f s < a := by
      by_contra! hge; exact hnot ((finite_largeJumpSet hf ha t).mem_toFinset.mpr ⟨hs'.1, hge⟩)
    exact hφ0 (ε m) (hε_pos m) _ ((hM s ((finite_largeJumpSet hf (by positivity : 0 < a / 2)
      t).mem_toFinset.mpr ⟨hs'.1, hδm.trans hs'.2⟩) hs_lt).trans (by linarith))

private lemma measurable_jumpSum_of_ramp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℝ → Ω → ℝ} (hξ : IsLevyProcess P ξ) {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t)
    {φ : ℝ → ℝ → ℝ} (hφc : ∀ ε > 0, Continuous (φ ε))
    (hφ0 : ∀ ε > 0, ∀ x ≤ a - ε, φ ε x = 0) (hφ1 : ∀ ε > 0, ∀ x ≥ a, φ ε x = φ 1 x) :
    Measurable (fun ω ↦ ∑ s ∈ (finite_largeJumpSet (f := fun r ↦ ξ r ω)
      (hξ.isCadlag ω) ha t).toFinset, φ 1 (pathJump (fun r ↦ ξ r ω) s)) := by
  let ε (m : ℕ) : ℝ := a / ((m : ℝ) + 3)
  have hε_pos (m : ℕ) : 0 < ε m := by dsimp only [ε]; positivity
  have hδ_pos (m : ℕ) : 0 < a - ε m := by
    have : ε m ≤ a / 3 :=
      div_le_div_of_nonneg_left ha.le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    linarith
  refine measurable_of_tendsto_metrizable (f := fun m ω ↦
      ∑ s ∈ (finite_largeJumpSet (f := fun r ↦ ξ r ω) (hξ.isCadlag ω) (hδ_pos m) t).toFinset,
        φ (ε m) (pathJump (fun r ↦ ξ r ω) s)) (fun m ↦ ?_)
    (tendsto_pi_nhds.mpr fun ω ↦ tendsto_rampSum (hξ.isCadlag ω) ha t hφ0 hφ1)
  refine measurable_of_tendsto_metrizable
    (f := fun N ω ↦ dyadicJumpSum (φ (ε m)) (fun r ↦ ξ r ω) t N) (fun N ↦ ?_)
    (tendsto_pi_nhds.mpr fun ω ↦ tendsto_dyadicJumpSum (hφc (ε m) (hε_pos m))
      (hδ_pos m) (hφ0 (ε m) (hε_pos m)) (hξ.isCadlag ω) ht)
  refine Finset.measurable_sum _ fun k _ ↦ (hφc (ε m) (hε_pos m)).measurable.comp ?_
  exact (hξ.measurable_eval (by positivity)).sub (hξ.measurable_eval (by positivity))

/-- `largeJumpPart (ξ · ω) a t` is measurable in `ω` for every `t : ℝ` and `a > 0`. -/
@[fun_prop]
theorem measurable_largeJumpPart {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℝ → Ω → ℝ} (hξ : IsLevyProcess P ξ) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    Measurable (fun ω ↦ largeJumpPart (ξ · ω) a t) := by
  by_cases ht : t ≤ 0
  · simp only [largeJumpPart_of_nonpos _ a ht]; exact measurable_const
  have hm := measurable_jumpSum_of_ramp hξ ha (not_le.mp ht).le (φ := jumpRamp a)
    (fun _ hε ↦ continuous_jumpRamp hε) (fun _ _ _ hx ↦ jumpRamp_of_le hx)
    (fun _ hε _ hx ↦ (jumpRamp_of_ge hε hx).trans (jumpRamp_of_ge one_pos hx).symm)
  have heq : (fun ω ↦ ∑ s ∈ (finite_largeJumpSet (f := fun r ↦ ξ r ω)
      (hξ.isCadlag ω) ha t).toFinset, jumpRamp a 1 (pathJump (fun r ↦ ξ r ω) s)) =
      fun ω ↦ largeJumpPart (ξ · ω) a t := by
    ext ω
    rw [largeJumpPart_eq_sum (f := fun r ↦ ξ r ω) (hξ.isCadlag ω) ha t]
    exact Finset.sum_congr rfl fun s hs ↦ jumpRamp_of_ge one_pos
      ((finite_largeJumpSet (f := fun r ↦ ξ r ω) (hξ.isCadlag ω) ha t).mem_toFinset.mp hs).2
  rwa [← heq]

/-- `smallJumpPart ξ a t` is measurable in `ω` for every `t ≥ 0` and `a > 0`. -/
@[fun_prop]
theorem measurable_smallJumpPart {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℝ → Ω → ℝ} (hξ : IsLevyProcess P ξ) {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (smallJumpPart ξ a t) :=
  (hξ.measurable_eval ht).sub (measurable_largeJumpPart hξ ha t)

/-- `largeJumpCount (ξ · ω) a t` is measurable in `ω` for every `t : ℝ` and `a > 0`. -/
@[fun_prop]
theorem measurable_largeJumpCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℝ → Ω → ℝ} (hξ : IsLevyProcess P ξ) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    Measurable (fun ω ↦ largeJumpCount (ξ · ω) a t) := by
  have hcast : Measurable (fun ω ↦ (largeJumpCount (ξ · ω) a t : ℝ)) := by
    by_cases ht : t ≤ 0
    · simp only [largeJumpCount_of_nonpos _ a ht, Nat.cast_zero]; exact measurable_const
    have hcr1 (ε : ℝ) (hε : 0 < ε) (x : ℝ) (hx : a ≤ x) : countRamp a ε x = 1 := by
      have h1 : ¬ x ≤ a - ε := by linarith
      rcases hx.eq_or_lt with rfl | hgt
      · simp [countRamp, h1, div_self hε.ne']
      · simp [countRamp, h1, hgt.not_ge]
    have hm := measurable_jumpSum_of_ramp hξ ha (not_le.mp ht).le (φ := countRamp a)
      (fun _ hε ↦ continuous_countRamp hε) (fun _ _ x hx ↦ by simp [countRamp, hx])
      (fun ε hε x hx ↦ (hcr1 ε hε x hx).trans (hcr1 1 one_pos x hx).symm)
    have heq : (fun ω ↦ ∑ s ∈ (finite_largeJumpSet (f := fun r ↦ ξ r ω)
        (hξ.isCadlag ω) ha t).toFinset, countRamp a 1 (pathJump (fun r ↦ ξ r ω) s)) =
        fun ω ↦ (largeJumpCount (ξ · ω) a t : ℝ) := by
      ext ω
      rw [largeJumpCount_def, Set.ncard_eq_toFinset_card _
        (finite_largeJumpSet (f := fun r ↦ ξ r ω) (hξ.isCadlag ω) ha t)]
      simpa using Finset.sum_congr rfl fun s hs ↦ hcr1 1 one_pos _
        ((finite_largeJumpSet (f := fun r ↦ ξ r ω) (hξ.isCadlag ω) ha t).mem_toFinset.mp hs).2
    rwa [← heq]
  intro s _
  have hpre : (fun ω ↦ largeJumpCount (ξ · ω) a t) ⁻¹' s =
      ⋃ (n : ℕ) (_ : n ∈ s), (fun ω ↦ (largeJumpCount (ξ · ω) a t : ℝ)) ⁻¹' {(n : ℝ)} := by
    ext ω; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
    hcast (measurableSet_singleton (n : ℝ))

/-- `firstLargeJumpTime (ξ · ω) a` is measurable in `ω` for every `a > 0`. -/
@[fun_prop]
theorem measurable_firstLargeJumpTime {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℝ → Ω → ℝ} (hξ : IsLevyProcess P ξ) {a : ℝ} (ha : 0 < a) :
    Measurable (fun ω ↦ firstLargeJumpTime (ξ · ω) a) := by
  refine measurable_of_Iic fun r ↦ ?_
  rcases eq_or_ne r ⊤ with rfl | hr
  · simp
  have hre : r = ENNReal.ofReal r.toReal := (ENNReal.ofReal_toReal hr).symm
  rw [show (fun ω ↦ firstLargeJumpTime (ξ · ω) a) ⁻¹' Iic r =
      {ω | 1 ≤ largeJumpCount (ξ · ω) a r.toReal} by
    ext ω; simp only [mem_preimage, mem_Iic, mem_ofPred_eq]
    conv_lhs => rw [hre]
    exact firstLargeJumpTime_le_ofReal_iff (f := fun r ↦ ξ r ω) (hξ.isCadlag ω) ha
      ENNReal.toReal_nonneg]
  exact (measurable_largeJumpCount hξ ha r.toReal) measurableSet_Ici

end PathwiseExtraction

end ProbabilityTheory
