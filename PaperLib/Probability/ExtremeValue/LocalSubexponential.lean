module

public import PaperLib.Analysis.Asymptotics.ORegularVariation
public import TauCeti.MeasureTheory.Group.Convolution.Power

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local Long-Tailed and Local Subexponential Distributions

Develops the finite-span local heavy-tailed distribution classes $\mathcal{L}_\delta$ and
$\mathcal{S}_\delta$ on $\mathbb{R}$ (Asmussen, Foss, and Korshunov 2003; Klüppelberg 1989):
1. **Local long-tailed measures** (`ProbabilityTheory.IsLocalLongTailed`, class
   $\mathcal{L}_\delta$): eventual positivity of $\mu((x, x + \delta])$ and shift invariance
   $\mu((x + y, x + y + \delta]) \sim \mu((x, x + \delta])$, plus uniform compact shift
   convergence via Karamata's Uniform Convergence Theorem.
2. **Local subexponential distributions** (`ProbabilityTheory.IsLocalSubexponential`, class
   $\mathcal{S}_\delta$): probability measures concentrated on $(0, \infty)$ in $\mathcal{L}_\delta$
   with $\mu^{*2}((x, x + \delta]) \sim 2\,\mu((x, x + \delta])$, exact $n$-fold convolution
   asymptotics $\mu^{*n}((x, x + \delta]) \sim n\,\mu((x, x + \delta])$, Kesten's geometric
   bound under almost decreasing local tails, and exponential separation witnesses.

## Main declarations

- `ProbabilityTheory.IsLocalLongTailed`,
  `ProbabilityTheory.IsLocalLongTailed.tendstoUniformlyOn_shift_Icc`,
  `ProbabilityTheory.IsLocalLongTailed.tendstoUniformlyOn_shift`
- `ProbabilityTheory.IsLocalSubexponential`,
  `ProbabilityTheory.IsLocalSubexponential.tendsto_convolutionPower_div`,
  `ProbabilityTheory.IsLocalSubexponential.exists_kesten_bound`
- `ProbabilityTheory.not_isLocalLongTailed_withDensity_exp`,
  `ProbabilityTheory.not_isLocalSubexponential_withDensity_exp`

## References

* Hao Wu, Wei Xu, *Uniform Local Asymptotics for Lévy Processes with Subexponential Jumps*,
  arXiv:2608.11637 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology Asymptotics ENNReal MeasureTheory

namespace ProbabilityTheory

/-! ### 1. Local Long-Tailed Measures ($\mathcal{L}_\delta$) and Uniform Shift Convergence -/

/-- A Borel measure $\mu$ on $\mathbb{R}$ is **locally long-tailed** with span $\delta$
(written $\mu \in \mathcal{L}_\delta$, Asmussen, Foss, and Korshunov 2003) if $\delta > 0$,
$\mu((x, x + \delta])_{\mathbb{R}} > 0$ eventually as $x \to +\infty$, and
$\mu((x + y, x + y + \delta])_{\mathbb{R}} / \mu((x, x + \delta])_{\mathbb{R}} \to 1$ as
$x \to +\infty$ for every shift $y \in \mathbb{R}$. -/
def IsLocalLongTailed (μ : Measure ℝ) (δ : ℝ) : Prop :=
  0 < δ ∧ (∀ᶠ x in atTop, 0 < μ.real (Ioc x (x + δ))) ∧
    ∀ y : ℝ, Tendsto (fun x ↦ μ.real (Ioc (x + y) (x + y + δ)) / μ.real (Ioc x (x + δ)))
      atTop (𝓝 1)

@[simp, grind =]
lemma isLocalLongTailed_iff {μ : Measure ℝ} {δ : ℝ} :
    IsLocalLongTailed μ δ ↔
      0 < δ ∧ (∀ᶠ x in atTop, 0 < μ.real (Ioc x (x + δ))) ∧
        ∀ y : ℝ, Tendsto (fun x ↦ μ.real (Ioc (x + y) (x + y + δ)) / μ.real (Ioc x (x + δ)))
          atTop (𝓝 1) := Iff.rfl

lemma isLocalLongTailed_def (μ : Measure ℝ) (δ : ℝ) :
    IsLocalLongTailed μ δ ↔
      (0 < δ ∧ (∀ᶠ x in atTop, 0 < μ.real (Ioc x (x + δ))) ∧
        ∀ y : ℝ, Tendsto (fun x ↦ μ.real (Ioc (x + y) (x + y + δ)) / μ.real (Ioc x (x + δ)))
          atTop (𝓝 1)) := Iff.rfl

lemma IsLocalLongTailed.pos {μ : Measure ℝ} {δ : ℝ} (h : IsLocalLongTailed μ δ) : 0 < δ := h.1

lemma IsLocalLongTailed.eventually_measureReal_pos {μ : Measure ℝ} {δ : ℝ}
    (h : IsLocalLongTailed μ δ) : ∀ᶠ x in atTop, 0 < μ.real (Ioc x (x + δ)) := h.2.1

lemma IsLocalLongTailed.tendsto_shift {μ : Measure ℝ} {δ : ℝ} (h : IsLocalLongTailed μ δ)
    (y : ℝ) :
    Tendsto (fun x ↦ μ.real (Ioc (x + y) (x + y + δ)) / μ.real (Ioc x (x + δ))) atTop (𝓝 1) :=
  h.2.2 y

private lemma prob_real_le_one {α : Type*} {_ : MeasurableSpace α}
    (ν : Measure α) [IsProbabilityMeasure ν] (s : Set α) : ν.real s ≤ 1 :=
  (measureReal_mono (subset_univ _)).trans_eq probReal_univ

private lemma measurable_measureReal_Ioc (ν : Measure ℝ) [IsFiniteMeasure ν] (δ : ℝ) :
    Measurable (fun x : ℝ ↦ ν.real (Ioc x (x + δ))) := by
  by_cases hδ : 0 < δ
  · have hm : Monotone (fun t : ℝ ↦ ν.real (Iic t)) :=
      fun _ _ hab ↦ measureReal_mono (Iic_subset_Iic.mpr hab)
    have heq : (fun x : ℝ ↦ ν.real (Ioc x (x + δ))) =
        fun x : ℝ ↦ ν.real (Iic (x + δ)) - ν.real (Iic x) := by
      ext x
      have hd : Disjoint (Iic x) (Ioc x (x + δ)) :=
        disjoint_left.mpr fun _ h1 (h2 : _ ∈ Ioc x (x + δ)) ↦ not_lt_of_ge (mem_Iic.mp h1) h2.1
      rw [← Iic_union_Ioc_eq_Iic (by linarith : x ≤ x + δ),
        measureReal_union hd measurableSet_Ioc (measure_ne_top ν _) (measure_ne_top ν _),
        add_sub_cancel_left]
    rw [heq]; exact (hm.measurable.comp (measurable_id.add_const δ)).sub hm.measurable
  · have heq : (fun x : ℝ ↦ ν.real (Ioc x (x + δ))) = fun _ ↦ 0 := by
      ext x; rw [Ioc_eq_empty (by linarith), measureReal_empty]
    rw [heq]; exact measurable_const

private lemma exists_measurable_eq_on_Ici_of_isLocalLongTailed {μ : Measure ℝ} {δ : ℝ}
    (h : IsLocalLongTailed μ δ) :
    ∃ x₀ : ℝ, (∀ x ≥ x₀, 0 < μ.real (Ioc x (x + δ))) ∧
      ∃ G : ℝ → ℝ, Measurable G ∧ ∀ x ≥ x₀, G x = μ.real (Ioc x (x + δ)) := by
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp h.eventually_measureReal_pos
  have hδ := h.pos
  have hstep_fin : ∀ x ≥ x₀, μ (Ioc x (x + δ)) ≠ ∞ := fun x hx htop ↦ by
    have h0 := hx₀ x hx; simp [Measure.real, htop] at h0
  have hnat_fin : ∀ k : ℕ, μ (Ioc x₀ (x₀ + (k : ℝ) * δ)) ≠ ∞ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hu : Ioc x₀ (x₀ + ((k + 1 : ℕ) : ℝ) * δ) =
          Ioc x₀ (x₀ + (k : ℝ) * δ) ∪ Ioc (x₀ + (k : ℝ) * δ) (x₀ + (k : ℝ) * δ + δ) := by
        push_cast; rw [show x₀ + ((k : ℝ) + 1) * δ = x₀ + (k : ℝ) * δ + δ by ring]
        exact (Ioc_union_Ioc_eq_Ioc (by linarith [mul_nonneg (Nat.cast_nonneg k) hδ.le])
          (by linarith)).symm
      rw [hu]
      exact ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨ih.lt_top,
        (hstep_fin _ (by linarith [mul_nonneg (Nat.cast_nonneg k) hδ.le])).lt_top⟩)).ne
  have hfin : ∀ t : ℝ, μ (Ioc x₀ t) ≠ ∞ := fun t ↦ by
    by_cases ht : x₀ < t
    · let k := Nat.ceil ((t - x₀) / δ)
      exact ((measure_mono (Ioc_subset_Ioc_right
        (by linarith [(div_le_iff₀ hδ).mp (Nat.le_ceil ((t - x₀) / δ))]))).trans_lt
        (hnat_fin k).lt_top).ne
    · rw [Ioc_eq_empty ht]; simp
  let H : ℝ → ℝ := fun t ↦ μ.real (Ioc x₀ t)
  have hH_mono : Monotone H := fun _ b hab ↦ measureReal_mono (Ioc_subset_Ioc_right hab) (hfin b)
  refine ⟨x₀, hx₀, fun x ↦ H (x + δ) - H x,
    (hH_mono.measurable.comp (measurable_id.add_const δ)).sub hH_mono.measurable, fun x hx ↦ ?_⟩
  have hd : Disjoint (Ioc x₀ x) (Ioc x (x + δ)) :=
    disjoint_left.mpr fun _ (h1 : _ ∈ Ioc x₀ x) (h2 : _ ∈ Ioc x (x + δ)) ↦ not_lt_of_ge h1.2 h2.1
  dsimp only [H]
  rw [← Ioc_union_Ioc_eq_Ioc hx (by linarith : x ≤ x + δ),
    measureReal_union hd measurableSet_Ioc (hfin x) (hstep_fin x hx), add_sub_cancel_left]

/-- **Uniform compact shift convergence** for $\mathcal{L}_\delta$ on any interval $[a, b]$:
$\mu((x + y, x + y + \delta])_{\mathbb{R}} / \mu((x, x + \delta])_{\mathbb{R}} \to 1$ uniformly for
$y \in [a, b]$ as $x \to +\infty$. -/
theorem IsLocalLongTailed.tendstoUniformlyOn_shift_Icc {μ : Measure ℝ} {δ : ℝ}
    (h : IsLocalLongTailed μ δ) (a b : ℝ) :
    TendstoUniformlyOn
      (fun x y ↦ μ.real (Ioc (x + y) (x + y + δ)) / μ.real (Ioc x (x + δ)))
      (fun _ ↦ 1) atTop (Icc a b) := by
  by_cases hab : a ≤ b
  · obtain ⟨x₀, hx₀, G, hGmeas, hGeq⟩ := exists_measurable_eq_on_Ici_of_isLocalLongTailed h
    let L : ℝ → ℝ := fun u ↦ if Real.exp x₀ ≤ u then G (Real.log u) else 1
    have hLmeas : Measurable L :=
      Measurable.ite measurableSet_Ici (hGmeas.comp Real.measurable_log) measurable_const
    have hLu_eq : ∀ u ≥ Real.exp x₀, L u = μ.real (Ioc (Real.log u) (Real.log u + δ)) :=
      fun u hu ↦ by
        have hlog : x₀ ≤ Real.log u :=
          (Real.le_log_iff_exp_le ((Real.exp_pos x₀).trans_le hu)).mpr hu
        dsimp only [L]
        rw [ite_eq_left_iff.mpr fun hne ↦ absurd hu hne, hGeq (Real.log u) hlog]
    have hL : Asymptotics.IsSlowlyVarying L := by
      refine ⟨(eventually_ge_atTop (Real.exp x₀)).mono fun u hu ↦ ?_, fun c hc ↦ ?_⟩
      · rw [hLu_eq u hu]
        exact hx₀ _ ((Real.le_log_iff_exp_le ((Real.exp_pos x₀).trans_le hu)).mpr hu)
      · refine ((h.tendsto_shift (Real.log c)).comp Real.tendsto_log_atTop).congr' ?_
        filter_upwards [eventually_ge_atTop (max (Real.exp x₀) (Real.exp x₀ / c))] with u hu
        have hu1 : Real.exp x₀ ≤ u := (le_max_left _ _).trans hu
        have hcu : Real.exp x₀ ≤ c * u := (div_le_iff₀' hc).mp ((le_max_right _ _).trans hu)
        rw [hLu_eq u hu1, hLu_eq (c * u) hcu,
          Real.log_mul hc.ne' ((Real.exp_pos x₀).trans_le hu1).ne', add_comm (Real.log c)]
        rfl
    have hunif := hL.tendstoUniformlyOn_div hLmeas (Real.exp_pos a) (b := Real.exp b)
    rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
    intro ε hε
    obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp (hunif ε hε)
    refine eventually_atTop.mpr ⟨max x₀ (max (x₀ - a) (Real.log (max U₀ 1))), fun x hx y hy ↦ ?_⟩
    have hx_x₀ : x₀ ≤ x := (le_max_left _ _).trans hx
    have hxy_x₀ : x₀ ≤ x + y := by
      linarith [((le_max_left _ _).trans (le_max_right _ _)).trans hx, hy.1]
    have hexp_U₀ : U₀ ≤ Real.exp x :=
      (le_max_left U₀ 1).trans ((Real.log_le_iff_le_exp
        (lt_of_lt_of_le zero_lt_one (le_max_right U₀ 1))).mp
        (((le_max_right _ _).trans (le_max_right _ _)).trans hx))
    have hstep := hU₀ (Real.exp x) hexp_U₀ (Real.exp y)
      ⟨Real.exp_le_exp.mpr hy.1, Real.exp_le_exp.mpr hy.2⟩
    have heq1 : L (Real.exp x) = μ.real (Ioc x (x + δ)) := by
      rw [hLu_eq (Real.exp x) (Real.exp_le_exp.mpr hx_x₀), Real.log_exp]
    have heq2 : L (Real.exp y * Real.exp x) = μ.real (Ioc (x + y) (x + y + δ)) := by
      rw [← Real.exp_add, add_comm y x,
        hLu_eq (Real.exp (x + y)) (Real.exp_le_exp.mpr hxy_x₀), Real.log_exp]
    rwa [heq1, heq2] at hstep
  · rw [Icc_eq_empty hab]; exact tendstoUniformlyOn_empty

/-- **Uniform compact shift convergence** for $\mathcal{L}_\delta$ on symmetric compact intervals
$[-M, M]$. -/
theorem IsLocalLongTailed.tendstoUniformlyOn_shift {μ : Measure ℝ} {δ : ℝ}
    (h : IsLocalLongTailed μ δ) (M : ℝ) :
    TendstoUniformlyOn
      (fun x y ↦ μ.real (Ioc (x + y) (x + y + δ)) / μ.real (Ioc x (x + δ)))
      (fun _ ↦ 1) atTop (Icc (-M) M) :=
  h.tendstoUniformlyOn_shift_Icc (-M) M

/-! ### 2. Local Subexponential Distributions ($\mathcal{S}_\delta$) and Convolution Powers -/

/-- A Borel measure $\mu$ on $\mathbb{R}$ is **locally subexponential** with span $\delta$
(written $\mu \in \mathcal{S}_\delta$, Asmussen, Foss, and Korshunov 2003) if $\mu$ is a
probability measure concentrated on $(0, \infty)$ ($\mu((-\infty, 0]) = 0$), $\mu \in
\mathcal{L}_\delta$, and
$\mu^{*2}((x, x + \delta])_{\mathbb{R}} / \mu((x, x + \delta])_{\mathbb{R}} \to 2$ as
$x \to +\infty$. -/
def IsLocalSubexponential (μ : Measure ℝ) (δ : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ μ (Iic 0) = 0 ∧ IsLocalLongTailed μ δ ∧
    Tendsto (fun x ↦ (μ.convolutionPower 2).real (Ioc x (x + δ)) / μ.real (Ioc x (x + δ)))
      atTop (𝓝 2)

@[simp, grind =]
lemma isLocalSubexponential_iff {μ : Measure ℝ} {δ : ℝ} :
    IsLocalSubexponential μ δ ↔
      IsProbabilityMeasure μ ∧ μ (Iic 0) = 0 ∧ IsLocalLongTailed μ δ ∧
        Tendsto (fun x ↦ (μ.convolutionPower 2).real (Ioc x (x + δ)) / μ.real (Ioc x (x + δ)))
          atTop (𝓝 2) := Iff.rfl

lemma isLocalSubexponential_def (μ : Measure ℝ) (δ : ℝ) :
    IsLocalSubexponential μ δ ↔
      (IsProbabilityMeasure μ ∧ μ (Iic 0) = 0 ∧ IsLocalLongTailed μ δ ∧
        Tendsto (fun x ↦ (μ.convolutionPower 2).real (Ioc x (x + δ)) / μ.real (Ioc x (x + δ)))
          atTop (𝓝 2)) := Iff.rfl

lemma IsLocalSubexponential.isProbabilityMeasure {μ : Measure ℝ} {δ : ℝ}
    (h : IsLocalSubexponential μ δ) : IsProbabilityMeasure μ := h.1

lemma IsLocalSubexponential.measure_Iic_zero {μ : Measure ℝ} {δ : ℝ}
    (h : IsLocalSubexponential μ δ) : μ (Iic 0) = 0 := h.2.1

lemma IsLocalSubexponential.isLocalLongTailed {μ : Measure ℝ} {δ : ℝ}
    (h : IsLocalSubexponential μ δ) : IsLocalLongTailed μ δ := h.2.2.1

lemma IsLocalSubexponential.tendsto_convolutionPower_two_div {μ : Measure ℝ} {δ : ℝ}
    (h : IsLocalSubexponential μ δ) :
    Tendsto (fun x ↦ (μ.convolutionPower 2).real (Ioc x (x + δ)) / μ.real (Ioc x (x + δ)))
      atTop (𝓝 2) := h.2.2.2

private lemma measureReal_Ioc_zero_add_Ioi (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Iic 0) = 0) {M : ℝ} (hM : 0 ≤ M) :
    1 - ν.real (Ioc 0 M) = ν.real (Ioi M) := by
  have hu : univ = Iic 0 ∪ (Ioc 0 M ∪ Ioi M) := by
    ext y; simp only [mem_univ, mem_union, mem_Iic, mem_Ioc, mem_Ioi, true_iff]
    exact (le_or_gt y 0).imp id fun h1 ↦ (le_or_gt y M).imp (fun h2 ↦ ⟨h1, h2⟩) id
  have hd1 : Disjoint (Iic (0 : ℝ)) (Ioc 0 M ∪ Ioi M) :=
    disjoint_left.mpr fun _ h1 h2 ↦
      h2.elim (fun h ↦ not_lt_of_ge (mem_Iic.mp h1) h.1)
        (fun h ↦ not_lt_of_ge ((mem_Iic.mp h1).trans hM) (mem_Ioi.mp h))
  have hd2 : Disjoint (Ioc (0 : ℝ) M) (Ioi M) :=
    disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 (mem_Ioi.mp h2)
  have heq := congrArg ν.real hu
  rw [probReal_univ, measureReal_union hd1 (measurableSet_Ioc.union measurableSet_Ioi),
    measureReal_union hd2 measurableSet_Ioi, Measure.real, hν, ENNReal.toReal_zero, zero_add] at heq
  linarith

private lemma integrable_measureReal_Ioc_sub (ν μ : Measure ℝ)
    [IsFiniteMeasure ν] [IsFiniteMeasure μ] (x δ : ℝ) :
    Integrable (fun y : ℝ ↦ ν.real (Ioc (x - y) (x - y + δ))) μ :=
  (integrable_const (ν.real univ)).mono'
    ((measurable_measureReal_Ioc ν δ).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_mono (subset_univ _))

private lemma integrable_measureReal_Ioc_max (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (z c δ : ℝ) :
    Integrable (fun y : ℝ ↦ μ.real (Ioc (max (z - y) c) (max (z - y) c + δ))) μ :=
  (integrable_const (1 : ℝ)).mono'
    ((measurable_measureReal_Ioc μ δ).comp
      ((measurable_const.sub measurable_id).max measurable_const)).aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact prob_real_le_one μ _)

private lemma integrableOn_measureReal_Ioc_mul (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a b z δ : ℝ) :
    IntegrableOn (fun t : ℝ ↦ μ.real (Ioc (z - t) (z - t + δ)) * μ.real (Ioc t (t + δ)))
      (Ioc a b) volume :=
  (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mono'
    (((measurable_measureReal_Ioc μ δ).comp (measurable_const.sub measurable_id)).mul
      (measurable_measureReal_Ioc μ δ)).aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)]
      exact (mul_le_mul (prob_real_le_one μ _) (prob_real_le_one μ _)
        measureReal_nonneg zero_le_one).trans_eq (mul_one 1))

private lemma convolutionPower_measure_Iic_eq_zero {μ : Measure ℝ} [SFinite μ] {c : ℝ}
    (hc : 0 ≤ c) (hμ : μ (Iic c) = 0) {n : ℕ} (hn : 1 ≤ n) :
    (μ.convolutionPower n) (Iic c) = 0 := by
  induction n, hn using Nat.le_induction with
  | base => rw [μ.convolutionPower_one]; exact hμ
  | succ n _ ih =>
    rw [← lintegral_indicator_one measurableSet_Iic,
      μ.lintegral_convolutionPower_succ n _ (measurable_one.indicator measurableSet_Iic)]
    have hmeas_add : Measurable
        (fun p : ℝ × ℝ ↦ (Iic c).indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1 + p.2)) :=
      (measurable_one.indicator measurableSet_Iic).comp measurable_add
    have hset : {a : ℝ | ¬c < a} = Iic c := by ext a; simp [not_lt]
    have hae_n : ∀ᵐ x ∂μ.convolutionPower n, c < x := by rw [ae_iff, hset]; exact ih
    have hae_1 : ∀ᵐ y ∂μ, c < y := by rw [ae_iff, hset]; exact hμ
    refine (lintegral_eq_zero_iff' hmeas_add.lintegral_prod_right'.aemeasurable).mpr
      (hae_n.mono fun x hx ↦ ?_)
    have hmx : Measurable (fun y : ℝ ↦ (Iic c).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + y)) :=
      (measurable_one.indicator measurableSet_Iic).comp (measurable_const.add measurable_id)
    refine (lintegral_eq_zero_iff' hmx.aemeasurable).mpr (hae_1.mono fun y hy ↦ ?_)
    exact indicator_of_notMem (not_le.mpr (by linarith)) _

private lemma conv_measureReal_Ioc_eq_integral (ν μ : Measure ℝ)
    [IsFiniteMeasure ν] [IsFiniteMeasure μ] (x δ : ℝ) :
    (ν ∗ μ).real (Ioc x (x + δ)) = ∫ y, ν.real (Ioc (x - y) (x - y + δ)) ∂μ := by
  have hmeas_enn : Measurable (fun y : ℝ ↦ ν (Ioc (x - y) (x - y + δ))) := by
    have heq : (fun y : ℝ ↦ ν (Ioc (x - y) (x - y + δ))) =
        fun y : ℝ ↦ ENNReal.ofReal (ν.real (Ioc (x - y) (x - y + δ))) := by
      ext y; exact (ENNReal.ofReal_toReal (measure_ne_top ν _)).symm
    rw [heq]
    exact ENNReal.measurable_ofReal.comp
      ((measurable_measureReal_Ioc ν δ).comp (measurable_const.sub measurable_id))
  have hlint : (ν ∗ μ) (Ioc x (x + δ)) = ∫⁻ y, ν (Ioc (x - y) (x - y + δ)) ∂μ := by
    have hmu : AEMeasurable
        (uncurry fun z y : ℝ ↦ (Ioc x (x + δ)).indicator (1 : ℝ → ℝ≥0∞) (z + y))
        (ν.prod μ) :=
      ((measurable_one.indicator measurableSet_Ioc).comp measurable_add).aemeasurable
    rw [← lintegral_indicator_one measurableSet_Ioc,
      Measure.lintegral_conv (measurable_one.indicator measurableSet_Ioc)]
    change (∫⁻ z, ∫⁻ y, (Ioc x (x + δ)).indicator (1 : ℝ → ℝ≥0∞) (z + y) ∂μ ∂ν) = _
    rw [lintegral_lintegral_swap hmu]
    refine lintegral_congr fun y ↦ ?_
    have hpre : (fun z : ℝ ↦ (Ioc x (x + δ)).indicator (1 : ℝ → ℝ≥0∞) (z + y)) =
        (Ioc (x - y) (x - y + δ)).indicator 1 := by
      ext z
      by_cases hz : z + y ∈ Ioc x (x + δ)
      · rw [indicator_of_mem hz, indicator_of_mem (show z ∈ Ioc (x - y) (x - y + δ) from
          ⟨by linarith [hz.1], by linarith [hz.2]⟩)]; rfl
      · rw [indicator_of_notMem hz, indicator_of_notMem
          (fun (h : z ∈ Ioc (x - y) (x - y + δ)) ↦ hz ⟨by linarith [h.1], by linarith [h.2]⟩)]
    rw [hpre, lintegral_indicator_one measurableSet_Ioc]
  rw [Measure.real, hlint,
    ← integral_toReal hmeas_enn.aemeasurable (Eventually.of_forall fun _ ↦ measure_lt_top ν _)]
  rfl

private lemma setIntegral_Ioc_split_three {ν μ : Measure ℝ}
    [IsFiniteMeasure ν] [IsFiniteMeasure μ] (hν : ν (Iic 0) = 0) (hμ : μ (Iic 0) = 0)
    {a b x δ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ x + δ) :
    (ν ∗ μ).real (Ioc x (x + δ)) =
      (∫ y in Ioc 0 a, ν.real (Ioc (x - y) (x - y + δ)) ∂μ) +
        ((∫ y in Ioc a b, ν.real (Ioc (x - y) (x - y + δ)) ∂μ) +
          ∫ y in Ioc b (x + δ), ν.real (Ioc (x - y) (x - y + δ)) ∂μ) := by
  have hf_int := integrable_measureReal_Ioc_sub ν μ x δ
  have hxδ : 0 ≤ x + δ := ha.trans (hab.trans hb)
  have hu : univ = Iic 0 ∪ (Ioc 0 (x + δ) ∪ Ioi (x + δ)) := by
    ext y; simp only [mem_univ, mem_union, mem_Iic, mem_Ioc, mem_Ioi, true_iff]
    exact (le_or_gt y 0).imp id fun h1 ↦ (le_or_gt y (x + δ)).imp (fun h2 ↦ ⟨h1, h2⟩) id
  have hd1 : Disjoint (Iic (0 : ℝ)) (Ioc 0 (x + δ) ∪ Ioi (x + δ)) :=
    disjoint_left.mpr fun _ h1 h2 ↦
      h2.elim (fun h ↦ not_lt_of_ge (mem_Iic.mp h1) h.1)
        (fun h ↦ not_lt_of_ge ((mem_Iic.mp h1).trans hxδ) (mem_Ioi.mp h))
  have hd2 : Disjoint (Ioc (0 : ℝ) (x + δ)) (Ioi (x + δ)) :=
    disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 (mem_Ioi.mp h2)
  have hzero : ∫ y in Ioi (x + δ), ν.real (Ioc (x - y) (x - y + δ)) ∂μ = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    have hsub : Ioc (x - y) (x - y + δ) ⊆ Iic 0 := fun z hz ↦
      mem_Iic.mpr (by linarith [hz.2, mem_Ioi.mp hy])
    exact le_antisymm
      ((measureReal_mono hsub).trans (by simp [Measure.real, hν])) measureReal_nonneg
  have hset : (ν ∗ μ).real (Ioc x (x + δ)) =
      ∫ y in Ioc 0 (x + δ), ν.real (Ioc (x - y) (x - y + δ)) ∂μ := by
    rw [conv_measureReal_Ioc_eq_integral, ← setIntegral_univ, hu,
      setIntegral_union hd1 (measurableSet_Ioc.union measurableSet_Ioi)
        hf_int.integrableOn hf_int.integrableOn,
      setIntegral_union hd2 measurableSet_Ioi hf_int.integrableOn hf_int.integrableOn,
      setIntegral_measure_zero _ hμ, hzero, zero_add, add_zero]
  have hd3 : Disjoint (Ioc (0 : ℝ) a) (Ioc a (x + δ)) :=
    disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
  have hd4 : Disjoint (Ioc a b) (Ioc b (x + δ)) :=
    disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
  rw [hset, ← Ioc_union_Ioc_eq_Ioc ha (hab.trans hb),
    setIntegral_union hd3 measurableSet_Ioc hf_int.integrableOn hf_int.integrableOn,
    ← Ioc_union_Ioc_eq_Ioc hab hb,
    setIntegral_union hd4 measurableSet_Ioc hf_int.integrableOn hf_int.integrableOn]

private lemma prod_real_rect_Ioc_sum (ν μ : Measure ℝ) [IsFiniteMeasure μ]
    (a b x δ : ℝ) :
    (ν.prod μ).real {p : ℝ × ℝ | p.1 ∈ Ioc a b ∧ p.1 + p.2 ∈ Ioc x (x + δ)} =
      ∫ z in Ioc a b, μ.real (Ioc (x - z) (x - z + δ)) ∂ν := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Ioc a b ∧ p.1 + p.2 ∈ Ioc x (x + δ)} :=
    (measurableSet_Ioc.preimage measurable_fst).inter (measurableSet_Ioc.preimage measurable_add)
  rw [Measure.real, Measure.prod_apply hm]
  have hcongr : ∀ z : ℝ,
      μ (Prod.mk z ⁻¹' {p : ℝ × ℝ | p.1 ∈ Ioc a b ∧ p.1 + p.2 ∈ Ioc x (x + δ)}) =
        (Ioc a b).indicator (fun u ↦ μ (Ioc (x - u) (x - u + δ))) z := fun z ↦ by
    by_cases hz : z ∈ Ioc a b
    · rw [indicator_of_mem hz]; congr 1; ext y
      simp only [mem_preimage, mem_ofPred_eq, mem_Ioc]
      exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨hz, by linarith, by linarith⟩⟩
    · rw [indicator_of_notMem hz]
      have hemp : Prod.mk z ⁻¹' {p : ℝ × ℝ | p.1 ∈ Ioc a b ∧ p.1 + p.2 ∈ Ioc x (x + δ)} = ∅ := by
        ext y; exact ⟨fun h ↦ hz h.1, False.elim⟩
      rw [hemp, measure_empty]
  simp_rw [hcongr]
  rw [lintegral_indicator measurableSet_Ioc]
  have hmeas_enn : Measurable (fun u : ℝ ↦ μ (Ioc (x - u) (x - u + δ))) := by
    have heq : (fun u : ℝ ↦ μ (Ioc (x - u) (x - u + δ))) =
        fun u : ℝ ↦ ENNReal.ofReal (μ.real (Ioc (x - u) (x - u + δ))) := by
      ext u; exact (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
    rw [heq]
    exact ENNReal.measurable_ofReal.comp
      ((measurable_measureReal_Ioc μ δ).comp (measurable_const.sub measurable_id))
  exact (integral_toReal hmeas_enn.aemeasurable
    (Eventually.of_forall fun _ ↦ measure_lt_top μ _)).symm

private lemma prod_real_rect_Ioc_sum_snd (ν μ : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (a b x δ : ℝ) :
    (ν.prod μ).real {p : ℝ × ℝ | p.2 ∈ Ioc a b ∧ p.1 + p.2 ∈ Ioc x (x + δ)} =
      ∫ y in Ioc a b, ν.real (Ioc (x - y) (x - y + δ)) ∂μ := by
  let S : Set (ℝ × ℝ) := (Prod.snd ⁻¹' Ioc a b) ∩ ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Ioc x (x + δ))
  have hm : MeasurableSet S :=
    (measurableSet_Ioc.preimage measurable_snd).inter (measurableSet_Ioc.preimage measurable_add)
  have hswap : (ν.prod μ).real S =
      (μ.prod ν).real {p : ℝ × ℝ | p.1 ∈ Ioc a b ∧ p.1 + p.2 ∈ Ioc x (x + δ)} := by
    rw [← Measure.prod_swap, Measure.real, Measure.map_apply measurable_swap hm]
    congr 2; ext ⟨y, z⟩; simp only [S, mem_preimage, mem_inter_iff, Prod.swap_prod_mk,
      mem_ofPred_eq, add_comm]
  change (ν.prod μ).real S = _
  rw [hswap, prod_real_rect_Ioc_sum]

private lemma setIntegral_Ioc_upper_tail_bounds (ν μ : Measure ℝ)
    [IsFiniteMeasure ν] [IsFiniteMeasure μ] (hν : ν (Iic 0) = 0) (M x δ : ℝ) :
    ∫ z in Ioc 0 M, μ.real (Ioc (x - z) (x - z + δ)) ∂ν ≤
      ∫ y in Ioc (x - M) (x + δ), ν.real (Ioc (x - y) (x - y + δ)) ∂μ ∧
    ∫ y in Ioc (x - M) (x + δ), ν.real (Ioc (x - y) (x - y + δ)) ∂μ ≤
      ∫ z in Ioc 0 (M + δ), μ.real (Ioc (x - z) (x - z + δ)) ∂ν := by
  let S_mid : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.2 ∈ Ioc (x - M) (x + δ) ∧ p.1 + p.2 ∈ Ioc x (x + δ)}
  let S_snd : Set (ℝ × ℝ) := {p | p.2 ∈ Ioc (x - M) (x + δ) ∧ p.1 + p.2 ∈ Ioc x (x + δ)}
  have hnull : (ν.prod μ) (S_snd \ S_mid) = 0 := by
    have hsub : S_snd \ S_mid ⊆ Iic 0 ×ˢ univ := by
      rintro ⟨z, y⟩ ⟨h1, h2⟩
      exact ⟨le_of_not_gt fun hz ↦ h2 ⟨hz, h1.1, h1.2⟩, trivial⟩
    exact measure_mono_null hsub (by simp [hν])
  have hSm_eq : (ν.prod μ).real S_mid = (ν.prod μ).real S_snd := by
    simp only [Measure.real]
    exact congrArg ENNReal.toReal
      (measure_eq_measure_of_null_sdiff (fun _ h ↦ ⟨h.2.1, h.2.2⟩) hnull)
  have h1 : (ν.prod μ).real {p : ℝ × ℝ | p.1 ∈ Ioc 0 M ∧ p.1 + p.2 ∈ Ioc x (x + δ)} ≤
      (ν.prod μ).real S_mid :=
    measureReal_mono fun ⟨z, y⟩ ⟨hz, hsum⟩ ↦
      ⟨hz.1, ⟨by linarith [hz.2, hsum.1], by linarith [hz.1, hsum.2]⟩, hsum⟩
  have h2 : (ν.prod μ).real S_mid ≤
      (ν.prod μ).real {p : ℝ × ℝ | p.1 ∈ Ioc 0 (M + δ) ∧ p.1 + p.2 ∈ Ioc x (x + δ)} :=
    measureReal_mono fun ⟨z, y⟩ ⟨hz, hy, hsum⟩ ↦
      ⟨⟨hz, by linarith [hy.1, hsum.2]⟩, hsum⟩
  rw [prod_real_rect_Ioc_sum, hSm_eq, prod_real_rect_Ioc_sum_snd] at h1
  rw [hSm_eq, prod_real_rect_Ioc_sum_snd, prod_real_rect_Ioc_sum] at h2
  exact ⟨h1, h2⟩

private lemma tendsto_setIntegral_Ioc_div {μ ν : Measure ℝ} [IsFiniteMeasure ν] {δ : ℝ}
    (h : IsLocalLongTailed μ δ) {f : ℝ → ℝ} (hf_meas : Measurable f)
    {K : ℝ} (hf_bdd : ∀ u, |f u| ≤ K) {c : ℝ}
    (hf_lim : Tendsto (fun u ↦ f u / μ.real (Ioc u (u + δ))) atTop (𝓝 c))
    {B : ℝ} (hB : 0 < B) :
    Tendsto (fun x ↦ (∫ y in Ioc 0 B, f (x - y) ∂ν) / μ.real (Ioc x (x + δ)))
      atTop (𝓝 (c * ν.real (Ioc 0 B))) := by
  let g : ℝ → ℝ := fun u ↦ μ.real (Ioc u (u + δ))
  rw [Metric.tendsto_atTop]
  intro ε hε
  let D : ℝ := (|c| + 2) * (ν.real (Ioc 0 B) + 1)
  have hD : 0 < D := by positivity
  let η : ℝ := min 1 (ε / (2 * D))
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  obtain ⟨U₁, hU₁⟩ := Metric.tendsto_atTop.mp hf_lim η hη
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp (h.tendstoUniformlyOn_shift_Icc (-B) 0) η hη)
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp h.eventually_measureReal_pos
  refine ⟨max X₁ (max (U₁ + B) (X₂ + B)), fun x hx ↦ ?_⟩
  have hx1 : X₁ ≤ x := (le_max_left _ _).trans hx
  have hxU : U₁ + B ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx2 : X₂ + B ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hgx : 0 < g x := hX₂ x (by linarith)
  have hf_int : IntegrableOn (fun y ↦ f (x - y)) (Ioc 0 B) ν :=
    (integrable_const K).mono'
      (hf_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by simpa only [Real.norm_eq_abs] using hf_bdd (x - y))
  have hdiff : (∫ y in Ioc 0 B, f (x - y) ∂ν) / g x - c * ν.real (Ioc 0 B) =
      ∫ y in Ioc 0 B, (f (x - y) / g x - c) ∂ν := by
    have hconst : c * ν.real (Ioc 0 B) = ∫ _y in Ioc 0 B, c ∂ν := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← integral_div, hconst, ← integral_sub (hf_int.div_const (g x))
      (integrableOn_const (hs := measure_ne_top ν _))]
  rw [Real.dist_eq, hdiff, ← Real.norm_eq_abs]
  have hpt : ∀ y ∈ Ioc 0 B, ‖f (x - y) / g x - c‖ ≤ (|c| + 2) * η := fun y hy ↦ by
    have hgxy : 0 < g (x - y) := hX₂ (x - y) (by linarith [hy.2])
    have h1 : |f (x - y) / g (x - y) - c| < η := by
      simpa only [Real.dist_eq] using hU₁ (x - y) (by linarith [hy.2])
    have h2 : |g (x - y) / g x - 1| < η := by
      have hs := hX₁ x hx1 (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
      rw [Real.dist_eq, abs_sub_comm] at hs
      simpa only [← sub_eq_add_neg] using hs
    have hsplit : f (x - y) / g x - c =
        (f (x - y) / g (x - y) - c) * (g (x - y) / g x) + c * (g (x - y) / g x - 1) := by
      field_simp [hgx.ne', hgxy.ne']; ring
    have hg_ub : |g (x - y) / g x| ≤ 1 + η := by
      rw [abs_of_pos (div_pos hgxy hgx)]; linarith [(abs_lt.mp h2).2]
    rw [Real.norm_eq_abs, hsplit]
    calc |(f (x - y) / g (x - y) - c) * (g (x - y) / g x) + c * (g (x - y) / g x - 1)|
        ≤ |(f (x - y) / g (x - y) - c) * (g (x - y) / g x)| + |c * (g (x - y) / g x - 1)| :=
          abs_add_le _ _
      _ = |f (x - y) / g (x - y) - c| * |g (x - y) / g x| + |c| * |g (x - y) / g x - 1| := by
          rw [abs_mul, abs_mul]
      _ ≤ η * (1 + η) + |c| * η := by gcongr
      _ ≤ (|c| + 2) * η := by nlinarith
  calc ‖∫ y in Ioc 0 B, (f (x - y) / g x - c) ∂ν‖
      ≤ ((|c| + 2) * η) * ν.real (Ioc 0 B) :=
        norm_setIntegral_le_of_norm_le_const (measure_lt_top ν _) hpt
    _ ≤ D * η := by dsimp only [D]; nlinarith [measureReal_nonneg (μ := ν) (s := Ioc 0 B)]
    _ ≤ D * (ε / (2 * D)) := by gcongr; exact min_le_right _ _
    _ = ε / 2 := by field_simp [hD.ne']
    _ < ε := half_lt_self hε

private lemma tendsto_measureReal_Ioi_zero (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Tendsto (fun M : ℝ ↦ ν.real (Ioi M)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ ↦ ν (Ioi (n : ℝ))) atTop (𝓝 0) := by
    have hempty : (⋂ n : ℕ, Ioi (n : ℝ)) = ∅ := by
      ext x; simp only [mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false, not_forall, not_lt]
      exact exists_nat_ge x
    have hanti : Antitone (fun n : ℕ ↦ Ioi (n : ℝ)) :=
      fun _ _ hmn ↦ Ioi_subset_Ioi (Nat.cast_le.mpr hmn)
    have hlim := tendsto_measure_iInter_atTop (s := fun n : ℕ ↦ Ioi (n : ℝ))
      (fun _ ↦ measurableSet_Ioi.nullMeasurableSet) hanti ⟨0, measure_ne_top ν _⟩
    change Tendsto (fun n : ℕ ↦ ν (Ioi (n : ℝ))) atTop (𝓝 (ν (⋂ n : ℕ, Ioi (n : ℝ)))) at hlim
    rwa [hempty, measure_empty] at hlim
  have hreal : Tendsto (fun n : ℕ ↦ ν.real (Ioi (n : ℝ))) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  rw [Metric.tendsto_atTop] at hreal ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hreal ε hε
  refine ⟨N, fun M hM ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hN0 := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hN0
  exact (measureReal_mono (Ioi_subset_Ioi hM)).trans_lt hN0

private lemma eventually_setIntegral_middle_le {μ : Measure ℝ} {δ : ℝ}
    (h : IsLocalSubexponential μ δ) {M : ℝ} (hM : 0 < M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop,
      ∫ y in Ioc M (x - M), μ.real (Ioc (x - y) (x - y + δ)) ∂μ ≤
        (2 * μ.real (Ioi M) + ε) * μ.real (Ioc x (x + δ)) := by
  have := h.isProbabilityMeasure
  let g : ℝ → ℝ := fun u ↦ μ.real (Ioc u (u + δ))
  have ht2 := tendsto_setIntegral_Ioc_div (ν := μ) h.isLocalLongTailed
    (measurable_measureReal_Ioc μ δ)
    (fun _ ↦ by rw [abs_of_nonneg measureReal_nonneg]; exact prob_real_le_one μ _)
    (tendsto_const_nhds.congr' (h.isLocalLongTailed.eventually_measureReal_pos.mono
      fun _ hu ↦ (div_self hu.ne').symm)) hM
  have hcomb : Tendsto
      (fun x ↦ (μ.convolutionPower 2).real (Ioc x (x + δ)) / g x -
        2 * ((∫ y in Ioc 0 M, g (x - y) ∂μ) / g x))
      atTop (𝓝 (2 * μ.real (Ioi M))) := by
    have h1 := h.tendsto_convolutionPower_two_div.sub (ht2.const_mul 2)
    have hmass : 2 - 2 * (1 * μ.real (Ioc 0 M)) = 2 * μ.real (Ioi M) := by
      linarith [measureReal_Ioc_zero_add_Ioi μ h.measure_Iic_zero hM.le]
    rwa [hmass] at h1
  filter_upwards [eventually_gt_atTop (2 * M), h.isLocalLongTailed.eventually_measureReal_pos,
    hcomb.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hε))] with x hx hgx hlt
  have hsplit : (μ.convolutionPower 2).real (Ioc x (x + δ)) =
      (∫ y in Ioc 0 M, g (x - y) ∂μ) +
        ((∫ y in Ioc M (x - M), g (x - y) ∂μ) +
          ∫ y in Ioc (x - M) (x + δ), g (x - y) ∂μ) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, μ.convolutionPower_succ, μ.convolutionPower_one]
    exact setIntegral_Ioc_split_three h.measure_Iic_zero h.measure_Iic_zero hM.le
      (by linarith) (by linarith [h.isLocalLongTailed.pos])
  have h3_lb := (setIntegral_Ioc_upper_tail_bounds μ μ h.measure_Iic_zero M x δ).1
  have hdiv : (∫ y in Ioc M (x - M), g (x - y) ∂μ) / g x ≤ 2 * μ.real (Ioi M) + ε := by
    calc (∫ y in Ioc M (x - M), g (x - y) ∂μ) / g x
        ≤ ((μ.convolutionPower 2).real (Ioc x (x + δ)) -
            2 * ∫ y in Ioc 0 M, g (x - y) ∂μ) / g x :=
          div_le_div_of_nonneg_right (by linarith) hgx.le
      _ = (μ.convolutionPower 2).real (Ioc x (x + δ)) / g x -
            2 * ((∫ y in Ioc 0 M, g (x - y) ∂μ) / g x) := by ring
      _ ≤ 2 * μ.real (Ioi M) + ε := le_of_lt hlt
  exact (div_le_iff₀ hgx).mp hdiv

/-- **Convolution-power asymptotics in $\mathcal{S}_\delta$** (Asmussen, Foss, and Korshunov 2003,
Corollary 2): if $\mu \in \mathcal{S}_\delta$, then
$\mu^{*n}((x, x + \delta])_{\mathbb{R}} / \mu((x, x + \delta])_{\mathbb{R}} \to n$ as
$x \to +\infty$ for every $n \ge 1$. -/
theorem IsLocalSubexponential.tendsto_convolutionPower_div {μ : Measure ℝ} {δ : ℝ}
    (h : IsLocalSubexponential μ δ) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun x ↦ (μ.convolutionPower n).real (Ioc x (x + δ)) / μ.real (Ioc x (x + δ)))
      atTop (𝓝 (n : ℝ)) := by
  have := h.isProbabilityMeasure
  let g : ℝ → ℝ := fun u ↦ μ.real (Ioc u (u + δ))
  have hg_meas : Measurable g := measurable_measureReal_Ioc μ δ
  have hδ : 0 < δ := h.isLocalLongTailed.pos
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Nat.cast_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h.isLocalLongTailed.eventually_measureReal_pos] with x hx
    rw [μ.convolutionPower_one]; exact (div_self hx.ne').symm
  | succ n hn ih =>
    let ν := μ.convolutionPower n
    let gn : ℝ → ℝ := fun u ↦ ν.real (Ioc u (u + δ))
    have hν0 : ν (Iic 0) = 0 := convolutionPower_measure_Iic_eq_zero le_rfl h.measure_Iic_zero hn
    obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
      ((ih.eventually (Iio_mem_nhds (by linarith : (n : ℝ) < n + 1))).and
        h.isLocalLongTailed.eventually_measureReal_pos)
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp (tendsto_measureReal_Ioi_zero μ)
      (ε / (12 * (n + 1))) (by positivity)
    obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp (tendsto_measureReal_Ioi_zero ν)
      (ε / 6) (by positivity)
    let M : ℝ := max 1 (max (X₀ + 1) (max M₁ M₂))
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hM_X₀ : X₀ ≤ M := by
      linarith [(le_max_left (X₀ + 1) (max M₁ M₂)).trans (le_max_right 1 _)]
    have hμ_tail : μ.real (Ioi M) < ε / (12 * (n + 1)) := by
      have hm := hM₁ M (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hm
    have hν_tail : ν.real (Ioi M) < ε / 6 := by
      have hm := hM₂ M (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hm
    have hμ_Ioc := measureReal_Ioc_zero_add_Ioi μ h.measure_Iic_zero hM_pos.le
    have hν_Ioc := measureReal_Ioc_zero_add_Ioi ν hν0 hM_pos.le
    have ht_E1 := tendsto_setIntegral_Ioc_div (ν := μ) h.isLocalLongTailed
      (measurable_measureReal_Ioc ν δ)
      (fun _ ↦ by rw [abs_of_nonneg measureReal_nonneg]; exact prob_real_le_one ν _) ih hM_pos
    have ht_E2_lo := tendsto_setIntegral_Ioc_div (ν := ν) h.isLocalLongTailed hg_meas
      (fun _ ↦ by rw [abs_of_nonneg measureReal_nonneg]; exact prob_real_le_one μ _)
      (tendsto_const_nhds.congr' (h.isLocalLongTailed.eventually_measureReal_pos.mono
        fun _ hu ↦ (div_self hu.ne').symm)) hM_pos
    have ht_E2_hi := tendsto_setIntegral_Ioc_div (ν := ν) h.isLocalLongTailed hg_meas
      (fun _ ↦ by rw [abs_of_nonneg measureReal_nonneg]; exact prob_real_le_one μ _)
      (tendsto_const_nhds.congr' (h.isLocalLongTailed.eventually_measureReal_pos.mono
        fun _ hu ↦ (div_self hu.ne').symm)) (add_pos hM_pos hδ)
    obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp <|
      (eventually_gt_atTop (2 * M)).and <|
      h.isLocalLongTailed.eventually_measureReal_pos.and <|
      (eventually_setIntegral_middle_le h hM_pos (ε := ε / (6 * (n + 1))) (by positivity)).and <|
      (eventually_atTop.mpr (Metric.tendsto_atTop.mp ht_E1 (ε / 6) (by positivity))).and <|
      (eventually_atTop.mpr (Metric.tendsto_atTop.mp ht_E2_lo (ε / 6) (by positivity))).and <|
      (eventually_atTop.mpr (Metric.tendsto_atTop.mp ht_E2_hi (ε / 6) (by positivity)))
    refine ⟨X₁, fun x hx ↦ ?_⟩
    obtain ⟨hx2M, hgx, hmid, hE1, hE2_lo, hE2_hi⟩ := hX₁ x hx
    have hsplit : (μ.convolutionPower (n + 1)).real (Ioc x (x + δ)) =
        (∫ y in Ioc 0 M, gn (x - y) ∂μ) +
          ((∫ y in Ioc M (x - M), gn (x - y) ∂μ) + ∫ y in Ioc (x - M) (x + δ), gn (x - y) ∂μ) := by
      rw [μ.convolutionPower_succ]
      exact setIntegral_Ioc_split_three hν0 h.measure_Iic_zero hM_pos.le (by linarith) (by linarith)
    obtain ⟨h3_lo, h3_hi⟩ := setIntegral_Ioc_upper_tail_bounds ν μ hν0 M x δ
    have hmid_nn : 0 ≤ ∫ y in Ioc M (x - M), gn (x - y) ∂μ :=
      setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ measureReal_nonneg
    have hmid_ub : ∫ y in Ioc M (x - M), gn (x - y) ∂μ ≤
        ((n : ℝ) + 1) * ∫ y in Ioc M (x - M), g (x - y) ∂μ := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (integrable_measureReal_Ioc_sub ν μ x δ).integrableOn
        ((integrable_measureReal_Ioc_sub μ μ x δ).const_mul _).integrableOn
        measurableSet_Ioc fun y hy ↦ ?_
      obtain ⟨hlt, hgu⟩ := hX₀ (x - y) (by linarith [hy.2])
      exact ((div_lt_iff₀ hgu).mp hlt).le
    have hlb : ((n : ℝ) + 1 - ε) * g x < (μ.convolutionPower (n + 1)).real (Ioc x (x + δ)) := by
      have h1 : ((n : ℝ) * μ.real (Ioc 0 M) - ε / 6) * g x < ∫ y in Ioc 0 M, gn (x - y) ∂μ := by
        rw [Real.dist_eq] at hE1; exact (lt_div_iff₀ hgx).mp (by linarith [(abs_lt.mp hE1).1])
      have h2 : (ν.real (Ioc 0 M) - ε / 6) * g x < ∫ z in Ioc 0 M, g (x - z) ∂ν := by
        rw [Real.dist_eq, one_mul] at hE2_lo
        exact (lt_div_iff₀ hgx).mp (by linarith [(abs_lt.mp hE2_lo).1])
      have h3 : (n : ℝ) * (1 - μ.real (Ioc 0 M)) < ε / 12 := by
        rw [hμ_Ioc]
        have hmul := mul_lt_mul_of_pos_left hμ_tail hn1_pos
        field_simp [hn1_pos.ne'] at hmul
        nlinarith [measureReal_nonneg (μ := μ) (s := Ioi M)]
      have h4 : 1 - ν.real (Ioc 0 M) < ε / 6 := by rw [hν_Ioc]; exact hν_tail
      have h5 : (n : ℝ) * 1 - (n : ℝ) * μ.real (Ioc 0 M) < ε / 12 := by linarith
      nlinarith [hsplit, hmid_nn, h3_lo]
    have hub : (μ.convolutionPower (n + 1)).real (Ioc x (x + δ)) < ((n : ℝ) + 1 + ε) * g x := by
      have h1 : ∫ y in Ioc 0 M, gn (x - y) ∂μ < ((n : ℝ) * μ.real (Ioc 0 M) + ε / 6) * g x := by
        rw [Real.dist_eq] at hE1; exact (div_lt_iff₀ hgx).mp (by linarith [(abs_lt.mp hE1).2])
      have h1' : ∫ y in Ioc 0 M, gn (x - y) ∂μ < ((n : ℝ) + ε / 6) * g x := by
        have hle : (n : ℝ) * μ.real (Ioc 0 M) ≤ n :=
          mul_le_of_le_one_right (Nat.cast_nonneg n) (prob_real_le_one μ _)
        have hmul : ((n : ℝ) * μ.real (Ioc 0 M) + ε / 6) * g x ≤ ((n : ℝ) + ε / 6) * g x :=
          mul_le_mul_of_nonneg_right (by linarith) hgx.le
        linarith
      have h2 : ∫ z in Ioc 0 (M + δ), g (x - z) ∂ν < (1 + ε / 6) * g x := by
        rw [Real.dist_eq, one_mul] at hE2_hi
        have hle1 := prob_real_le_one ν (Ioc 0 (M + δ))
        exact (div_lt_iff₀ hgx).mp (by linarith [(abs_lt.mp hE2_hi).2])
      have h3 : ∫ y in Ioc M (x - M), gn (x - y) ∂μ < (ε / 3) * g x := by
        have h5 : ((n : ℝ) + 1) * (2 * μ.real (Ioi M)) < ε / 6 := by
          have hmul := mul_lt_mul_of_pos_left hμ_tail hn1_pos
          field_simp [hn1_pos.ne'] at hmul; linarith
        have h6 : ((n : ℝ) + 1) * (ε / (6 * (n + 1))) = ε / 6 := by field_simp [hn1_pos.ne']
        calc ∫ y in Ioc M (x - M), gn (x - y) ∂μ
            ≤ ((n : ℝ) + 1) * ∫ y in Ioc M (x - M), g (x - y) ∂μ := hmid_ub
          _ ≤ ((n : ℝ) + 1) * ((2 * μ.real (Ioi M) + ε / (6 * (n + 1))) * g x) := by gcongr
          _ < (ε / 3) * g x := by nlinarith
      linarith [hsplit, h3_hi]
    rw [Real.dist_eq, Nat.cast_add, Nat.cast_one]
    exact abs_lt.mpr ⟨by linarith [(lt_div_iff₀ hgx).mpr hlb],
      by linarith [(div_lt_iff₀ hgx).mpr hub]⟩

/-- **Kesten's bound for $\mathcal{S}_\delta$** (Asmussen, Foss, and Korshunov 2003, Proposition 4):
if $\mu \in \mathcal{S}_\delta$ and $x \mapsto \mu((x, x + \delta])_{\mathbb{R}}$ is almost
decreasing, then for every $\rho > 0$ there exist $C > 0$ and $x_0 > 0$ such that
$\mu^{*n}((x, x + \delta])_{\mathbb{R}} \le C (1 + \rho)^n \mu((x, x + \delta])_{\mathbb{R}}$ for
all $n \ge 1$ and all $x \ge x_0$. -/
theorem IsLocalSubexponential.exists_kesten_bound {μ : Measure ℝ} {δ : ℝ}
    (h : IsLocalSubexponential μ δ)
    (had : Asymptotics.IsAlmostDecreasing (fun x ↦ μ.real (Ioc x (x + δ))))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C > 0, ∃ x₀ > 0, ∀ n ≥ 1, ∀ x ≥ x₀,
      (μ.convolutionPower n).real (Ioc x (x + δ)) ≤
        C * (1 + ρ) ^ n * μ.real (Ioc x (x + δ)) := by
  have := h.isProbabilityMeasure
  let g : ℝ → ℝ := fun u ↦ μ.real (Ioc u (u + δ))
  have hδ : 0 < δ := h.isLocalLongTailed.pos
  obtain ⟨c_ad, hc_ad, x_ad, _, h_ad⟩ := had.2
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp (tendsto_measureReal_Ioi_zero μ)
    (ρ / 12) (by positivity)
  let M : ℝ := max (δ + 1) M₀
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hμ_M : 2 * μ.real (Ioi M) < ρ / 6 := by
    have hm := hM₀ M (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hm; linarith
  obtain ⟨X_pos, hX_pos⟩ := eventually_atTop.mp h.isLocalLongTailed.eventually_measureReal_pos
  obtain ⟨X_unif, hX_unif⟩ := eventually_atTop.mp <|
    Metric.tendstoUniformlyOn_iff.mp
      (h.isLocalLongTailed.tendstoUniformlyOn_shift_Icc (-M) 0) (ρ / 3) (by positivity)
  obtain ⟨X_mid, hX_mid⟩ := eventually_atTop.mp <|
    eventually_setIntegral_middle_le h hM_pos (ε := ρ / 6) (by positivity)
  let x₁ : ℝ := max (2 * M) (max x_ad (max X_pos (max X_unif X_mid)))
  have hx₁_pos : 0 < x₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hx₁_M : M ≤ x₁ := by
    linarith [le_max_left (2 * M) (max x_ad (max X_pos (max X_unif X_mid)))]
  have hx₁_ad : x_ad ≤ x₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hx₁_pos' : X_pos ≤ x₁ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hx₁_unif : X_unif ≤ x₁ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hx₁_mid : X_mid ≤ x₁ :=
    (le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  let N : ℕ := Nat.ceil ((x₁ + δ) / δ)
  obtain ⟨X_tail, hX_tail⟩ := eventually_atTop.mp <|
    Metric.tendstoUniformlyOn_iff.mp
      (h.isLocalLongTailed.tendstoUniformlyOn_shift_Icc (-(N : ℝ) * δ) 0) 1 zero_lt_one
  let x₂ : ℝ := max (x₁ + M) X_tail
  have hx₁_le_x₂ : x₁ ≤ x₂ := by linarith [le_max_left (x₁ + M) X_tail]
  let c_min : ℝ := c_ad * g x₂
  have hc_min : 0 < c_min := mul_pos hc_ad (hX_pos x₂ (hx₁_pos'.trans hx₁_le_x₂))
  let K : ℝ := max 1 (max c_min⁻¹ (2 * (N : ℝ)))
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C : ℝ := max K (3 * K / ρ)
  have hC_pos : 0 < C := lt_of_lt_of_le hK_pos (le_max_left _ _)
  have htail_cover : ∀ x ≥ x₂, μ.real (Ioc (x - x₁) (x + δ)) ≤ K * g x := fun x hx ↦ by
    have hgx : 0 < g x := hX_pos x (hx₁_pos'.trans (hx₁_le_x₂.trans hx))
    have hsub : Ioc (x - x₁) (x + δ) ⊆
        ⋃ j ∈ Finset.range N, Ioc (x - (j : ℝ) * δ) (x - (j : ℝ) * δ + δ) := fun y hy ↦ by
      let j : ℕ := Nat.floor ((x + δ - y) / δ)
      have hnn : 0 ≤ (x + δ - y) / δ := div_nonneg (by linarith [hy.2]) hδ.le
      have hj_lt : j < N := (Nat.floor_lt hnn).mpr
        (((div_lt_div_iff_of_pos_right hδ).mpr (by linarith [hy.1])).trans_le (Nat.le_ceil _))
      refine mem_biUnion (Finset.mem_range.mpr hj_lt) ⟨?_, ?_⟩
      · linarith [(div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one ((x + δ - y) / δ))]
      · linarith [(le_div_iff₀ hδ).mp (Nat.floor_le hnn)]
    calc μ.real (Ioc (x - x₁) (x + δ))
        ≤ μ.real (⋃ j ∈ Finset.range N, Ioc (x - (j : ℝ) * δ) (x - (j : ℝ) * δ + δ)) :=
          measureReal_mono hsub (measure_ne_top μ _)
      _ ≤ ∑ j ∈ Finset.range N, g (x - (j : ℝ) * δ) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ Finset.range N, 2 * g x := Finset.sum_le_sum fun j hj ↦ by
          have hj_le : (j : ℝ) ≤ N := Nat.cast_le.mpr (Finset.mem_range.mp hj).le
          have hjn : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          have hs := hX_tail x ((le_max_right _ _).trans hx) (-(j : ℝ) * δ)
            ⟨by nlinarith, by nlinarith⟩
          rw [Real.dist_eq] at hs
          have h1 : 1 - g (x - (j : ℝ) * δ) / g x > -1 := by
            simpa only [sub_eq_add_neg, neg_mul] using (abs_lt.mp hs).1
          exact ((div_lt_iff₀ hgx).mp (by linarith)).le
      _ = 2 * (N : ℝ) * g x := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ K * g x := by gcongr; exact (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hC_pos, x₁, hx₁_pos, fun n hn ↦ ?_⟩
  induction n, hn using Nat.le_induction with
  | base =>
    intro x _
    rw [μ.convolutionPower_one, pow_one]
    have hC1 : 1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
    exact le_mul_of_one_le_left measureReal_nonneg (by nlinarith)
  | succ n hn ih =>
    intro x hx
    by_cases hxx₂ : x ≤ x₂
    · have hgx_lb : c_min ≤ g x := h_ad x (hx₁_ad.trans hx) x₂ hxx₂
      have h1 := prob_real_le_one (μ.convolutionPower (n + 1)) (Ioc x (x + δ))
      have h2 : 1 ≤ c_min⁻¹ * g x :=
        (le_inv_mul_iff₀ hc_min).mpr (by simpa only [mul_one] using hgx_lb)
      have h3 : c_min⁻¹ ≤ C * (1 + ρ) ^ (n + 1) :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans
          ((le_max_left _ _).trans (le_mul_of_one_le_right hC_pos.le (one_le_pow₀ (by linarith))))
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 measureReal_nonneg))
    · push Not at hxx₂
      have hx_x₁M : x₁ + M ≤ x := (le_max_left _ _).trans hxx₂.le
      let ν := μ.convolutionPower n
      let gn : ℝ → ℝ := fun u ↦ ν.real (Ioc u (u + δ))
      have hν0 : ν (Iic 0) = 0 := convolutionPower_measure_Iic_eq_zero le_rfl h.measure_Iic_zero hn
      have hgn_int := integrable_measureReal_Ioc_sub ν μ x δ
      have hg_int := integrable_measureReal_Ioc_sub μ μ x δ
      have hsplit : (μ.convolutionPower (n + 1)).real (Ioc x (x + δ)) =
          (∫ y in Ioc 0 M, gn (x - y) ∂μ) +
            ((∫ y in Ioc M (x - x₁), gn (x - y) ∂μ) +
              ∫ y in Ioc (x - x₁) (x + δ), gn (x - y) ∂μ) := by
        rw [μ.convolutionPower_succ]
        exact setIntegral_Ioc_split_three hν0 h.measure_Iic_zero hM_pos.le
          (by linarith) (by linarith)
      have hgx : 0 < g x := hX_pos x (hx₁_pos'.trans hx)
      have hI1 : ∫ y in Ioc 0 M, gn (x - y) ∂μ ≤ C * (1 + ρ) ^ n * (1 + ρ / 3) * g x := by
        have hpt : ∀ y ∈ Ioc 0 M,
            gn (x - y) ≤ C * (1 + ρ) ^ n * (1 + ρ / 3) * g x := fun y hy ↦ by
          have hun := hX_unif x (hx₁_unif.trans hx) (-y)
            ⟨by linarith [hy.2], by linarith [hy.1]⟩
          rw [Real.dist_eq] at hun
          have h1 : 1 - g (x - y) / g x > -(ρ / 3) := by
            simpa only [sub_eq_add_neg] using (abs_lt.mp hun).1
          have hg_le : g (x - y) ≤ (1 + ρ / 3) * g x := ((div_lt_iff₀ hgx).mp (by linarith)).le
          calc gn (x - y) ≤ C * (1 + ρ) ^ n * g (x - y) := ih (x - y) (by linarith [hy.2])
            _ ≤ C * (1 + ρ) ^ n * ((1 + ρ / 3) * g x) := by gcongr
            _ = C * (1 + ρ) ^ n * (1 + ρ / 3) * g x := by ring
        calc ∫ y in Ioc 0 M, gn (x - y) ∂μ
            ≤ ∫ _y in Ioc 0 M, C * (1 + ρ) ^ n * (1 + ρ / 3) * g x ∂μ :=
              setIntegral_mono_on hgn_int.integrableOn
                (integrableOn_const (hs := measure_ne_top μ _)) measurableSet_Ioc hpt
          _ = C * (1 + ρ) ^ n * (1 + ρ / 3) * g x * μ.real (Ioc 0 M) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ C * (1 + ρ) ^ n * (1 + ρ / 3) * g x :=
              mul_le_of_le_one_right (by positivity) (prob_real_le_one μ _)
      have hI2 : ∫ y in Ioc M (x - x₁), gn (x - y) ∂μ ≤ C * (1 + ρ) ^ n * (ρ / 3) * g x := by
        have hstep1 : ∫ y in Ioc M (x - x₁), gn (x - y) ∂μ ≤
            C * (1 + ρ) ^ n * ∫ y in Ioc M (x - x₁), g (x - y) ∂μ := by
          rw [← integral_const_mul]
          exact setIntegral_mono_on hgn_int.integrableOn (hg_int.const_mul _).integrableOn
            measurableSet_Ioc fun y hy ↦ ih (x - y) (by linarith [hy.2])
        have hstep2 : ∫ y in Ioc M (x - x₁), g (x - y) ∂μ ≤ (ρ / 3) * g x :=
          (setIntegral_mono_set hg_int.integrableOn
            (Eventually.of_forall fun _ ↦ measureReal_nonneg)
            (Eventually.of_forall (Ioc_subset_Ioc_right (by linarith [hx₁_M])))).trans
            ((hX_mid x (hx₁_mid.trans hx)).trans (by nlinarith))
        calc ∫ y in Ioc M (x - x₁), gn (x - y) ∂μ
            ≤ C * (1 + ρ) ^ n * ((ρ / 3) * g x) :=
              hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))
          _ = C * (1 + ρ) ^ n * (ρ / 3) * g x := by ring
      have hI3 : ∫ y in Ioc (x - x₁) (x + δ), gn (x - y) ∂μ ≤ K * g x := by
        calc ∫ y in Ioc (x - x₁) (x + δ), gn (x - y) ∂μ
            ≤ ∫ _y in Ioc (x - x₁) (x + δ), (1 : ℝ) ∂μ :=
              setIntegral_mono_on hgn_int.integrableOn
                (integrableOn_const (hs := measure_ne_top μ _))
                measurableSet_Ioc fun _ _ ↦ prob_real_le_one ν _
          _ = μ.real (Ioc (x - x₁) (x + δ)) := by simp
          _ ≤ K * g x := htail_cover x hxx₂.le
      have hKC : K ≤ C * (1 + ρ) ^ n * (ρ / 3) := by
        have h2 : K ≤ C * (ρ / 3) := by linarith [(div_le_iff₀ hρ).mp (le_max_right K (3 * K / ρ))]
        have hpow : 1 ≤ (1 + ρ) ^ n := one_le_pow₀ (by linarith)
        nlinarith
      rw [hsplit, pow_succ]; nlinarith

/-! ### 3. Exponential Separation Witnesses -/

/-- Negative witness for `IsLocalLongTailed`: the unit exponential distribution with Lebesgue
density $e^{-x} \mathbf{1}_{(0, \infty)}(x)$ fails $\mathcal{L}_1$. -/
theorem not_isLocalLongTailed_withDensity_exp :
    ¬ IsLocalLongTailed
      (volume.withDensity (fun x : ℝ ↦ if 0 < x then ENNReal.ofReal (Real.exp (-x)) else 0))
      1 := by
  let ρ : ℝ → ℝ≥0∞ := fun x ↦ if 0 < x then ENNReal.ofReal (Real.exp (-x)) else 0
  let μ : Measure ℝ := volume.withDensity ρ
  intro h
  have hg_eq : ∀ x ≥ (0 : ℝ), μ.real (Ioc x (x + 1)) = Real.exp (-x) - Real.exp (-(x + 1)) := by
    intro x hx
    rw [Measure.real, withDensity_apply _ measurableSet_Ioc]
    have hcongr : ∫⁻ t in Ioc x (x + 1), ρ t =
        ∫⁻ t in Ioc x (x + 1), ENNReal.ofReal (Real.exp (-t)) :=
      setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦
        ite_eq_left_iff.mpr fun hne ↦ absurd (lt_of_le_of_lt hx ht.1) hne
    have hcont : Continuous (fun t : ℝ ↦ Real.exp (-t)) := Real.continuous_exp.comp continuous_neg
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Ioc
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ (Real.exp_pos _).le),
      ← intervalIntegral.integral_of_le (by linarith : x ≤ x + 1)]
    have hderiv : ∀ t ∈ uIcc x (x + 1), HasDerivAt (fun u : ℝ ↦ -Real.exp (-u)) (Real.exp (-t)) t :=
      fun t _ ↦ (((hasDerivAt_id' t).fun_neg.exp).fun_neg).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]; ring
  have hratio : (fun x : ℝ ↦ μ.real (Ioc (x + 1) (x + 1 + 1)) / μ.real (Ioc x (x + 1))) =ᶠ[atTop]
      fun _ ↦ Real.exp (-1) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [hg_eq (x + 1) (by linarith), hg_eq x hx]
    have h1 : Real.exp (-(x + 1)) - Real.exp (-(x + 1 + 1)) =
        Real.exp (-1) * (Real.exp (-x) - Real.exp (-(x + 1))) := by
      rw [mul_sub, ← Real.exp_add, ← Real.exp_add]; ring_nf
    have hpos : 0 < Real.exp (-x) - Real.exp (-(x + 1)) :=
      sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
    rw [h1, mul_div_cancel_right₀ _ hpos.ne']
  have heq : Real.exp (-1) = 1 :=
    tendsto_nhds_unique tendsto_const_nhds ((h.tendsto_shift 1).congr' hratio)
  linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]

/-- Negative witness for `IsLocalSubexponential`: the unit exponential distribution fails
$\mathcal{S}_1$. -/
theorem not_isLocalSubexponential_withDensity_exp :
    ¬ IsLocalSubexponential
      (volume.withDensity (fun x : ℝ ↦ if 0 < x then ENNReal.ofReal (Real.exp (-x)) else 0))
      1 :=
  fun h ↦ not_isLocalLongTailed_withDensity_exp h.isLocalLongTailed

end ProbabilityTheory
