module

public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Statistics.Survival.Defs
import TauCeti.Probability.ConditionalProbability

/-!
# Truncated First Moments, Shifted Tail Excess, and Global Measure Determinacy

Conditional set means (`condSetMean`), shifted upper-tail excess (`tailExcess`), homogeneous
Volterra uniqueness, Navarro–Ruiz–Zoroa one-dimensional truncated first-moment determinacy across
upper rays `[t, ∞)`, lower rays `(-∞, t]`, and moment-free compact intervals `[a, b]`, and the
mixed-atom benchmark probability measure `mixedAtomUniformMeasure`.

## Main declarations

- `ProbabilityTheory.condSetMean`, `ProbabilityTheory.tailExcess`,
  `ProbabilityTheory.eq_zero_of_setIntegral_Ioc_volterra`.
- `ProbabilityTheory.measure_Ici_eq_of_condSetMean_Ici_eq_below`,
  `ProbabilityTheory.eq_of_condSetMean_Ici_eq_of_iff`,
  `ProbabilityTheory.eq_of_condSetMean_Iic_eq_of_iff`,
  `ProbabilityTheory.eq_of_condSetMean_Icc_eq_of_iff`.
- `ProbabilityTheory.mixedAtomUniformMeasure`.

## References

* Dawid Tarłowski, *Conditional uncorrelation equals independence*, arXiv:2406.01849 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-- Conditional mean $m_\mu(A) = \int x\,\mathrm{d}\mu[\cdot \mid A](x)$ of `μ` over `A`. -/
noncomputable def condSetMean (μ : Measure ℝ) (A : Set ℝ) : ℝ := ∫ x, x ∂(μ[|A])

/-- Definitional expansion of `condSetMean` as the Bochner integral of `x ↦ x` under `μ[|A]`. -/
theorem condSetMean_def (μ : Measure ℝ) (A : Set ℝ) : condSetMean μ A = ∫ x, x ∂(μ[|A]) := by rfl

@[simp, grind =]
theorem condSetMean_empty (μ : Measure ℝ) : condSetMean μ ∅ = 0 := by simp [condSetMean_def]

/-- When `μ A = 0`, the conditional set mean `condSetMean μ A` vanishes. -/
theorem condSetMean_of_measure_eq_zero {μ : Measure ℝ} {A : Set ℝ} (hA : μ A = 0) :
    condSetMean μ A = 0 := by
  rw [condSetMean_def, cond_eq_zero.mpr (.inr hA), integral_zero_measure]

/-- Ratio representation $m_\mu(A) = (\int_A x\,\mathrm{d}\mu(x)) / \mu_{\mathbb{R}}(A)$. -/
theorem condSetMean_eq_div_measureReal (μ : Measure ℝ) (A : Set ℝ) :
    condSetMean μ A = (∫ x in A, x ∂μ) / μ.real A := by
  rw [condSetMean_def, cond, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
    smul_eq_mul, inv_mul_eq_div]

private lemma measureReal_pos_of_ne_zero {μ : Measure ℝ} {A : Set ℝ} (hpos : μ A ≠ 0)
    (htop : μ A ≠ ∞) : 0 < μ.real A := by rw [measureReal_def]; exact ENNReal.toReal_pos hpos htop

private lemma mul_condSetMean_eq_setIntegral {μ : Measure ℝ} {A : Set ℝ} (hpos : μ A ≠ 0)
    (htop : μ A ≠ ∞) : μ.real A * condSetMean μ A = ∫ x in A, x ∂μ := by
  rw [condSetMean_eq_div_measureReal]
  exact mul_div_cancel₀ _ (measureReal_pos_of_ne_zero hpos htop).ne'

/-- Conditional set means agree on `μ`-almost-everywhere equal sets. -/
theorem condSetMean_congr_ae {μ : Measure ℝ} {A B : Set ℝ} (h : A =ᵐ[μ] B) :
    condSetMean μ A = condSetMean μ B := by rw [condSetMean_def, condSetMean_def, cond_congr_ae h]

/-- On any subset $A \subseteq [a, b]$, `id` is integrable under $\mu[\cdot \mid A]$. -/
theorem integrable_id_cond_of_subset_Icc (μ : Measure ℝ) {A : Set ℝ} {a b : ℝ}
    (hsub : A ⊆ Set.Icc a b) : Integrable id (μ[|A]) :=
  integrable_cond_of_norm_le measurable_id.aestronglyMeasurable (C := max |a| |b|) fun x hx ↦ by
    rw [id_eq, Real.norm_eq_abs, abs_le]
    exact ⟨(neg_le_neg (le_max_left |a| |b|)).trans ((neg_abs_le a).trans (hsub hx).1),
      (hsub hx).2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩

/-- For a finite measure `μ` and $A \subseteq [a, b]$, `id` is `μ`-integrable on `A`. -/
theorem integrableOn_id_of_subset_Icc {μ : Measure ℝ} [IsFiniteMeasure μ] {A : Set ℝ} {a b : ℝ}
    (hsub : A ⊆ Set.Icc a b) : IntegrableOn id A μ :=
  (Continuous.integrableOn_Icc continuous_id).mono_set hsub

private lemma condSetMean_singleton {μ : Measure ℝ} [IsFiniteMeasure μ] {a : ℝ}
    (hpos : μ {a} ≠ 0) : condSetMean μ {a} = a := by
  rw [condSetMean_eq_div_measureReal, integral_singleton, smul_eq_mul,
    mul_div_cancel_left₀ _ (measureReal_pos_of_ne_zero hpos (measure_ne_top μ {a})).ne']

/-- If `μ` is finite, `A` is measurable with `μ A ≠ 0`, and $A \subseteq [a, b]$, then
$m_\mu(A) \in [a, b]$. -/
theorem condSetMean_mem_Icc {μ : Measure ℝ} [IsFiniteMeasure μ] {A : Set ℝ} {a b : ℝ}
    (hA : MeasurableSet A) (hpos : μ A ≠ 0) (hsub : A ⊆ Set.Icc a b) :
    condSetMean μ A ∈ Set.Icc a b := by
  let _ : IsProbabilityMeasure (μ[|A]) := cond_isProbabilityMeasure hpos
  have hint : Integrable (fun x : ℝ ↦ x) (μ[|A]) := integrable_id_cond_of_subset_Icc μ hsub
  have hae : ∀ᵐ x ∂(μ[|A]), x ∈ Set.Icc a b := (ae_cond_mem hA).mono fun _ hx ↦ hsub hx
  rw [condSetMean_def]
  exact ⟨by simpa using integral_mono_ae (integrable_const a) hint (hae.mono fun _ hx ↦ hx.1),
    by simpa using integral_mono_ae hint (integrable_const b) (hae.mono fun _ hx ↦ hx.2)⟩

/-- Pushforward of `condSetMean` under negation: $m_{(-\mathrm{id})_* \mu}(A) = -m_\mu(-A)$. -/
theorem condSetMean_map_neg (μ : Measure ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    condSetMean (μ.map Neg.neg) A = -condSetMean μ (Neg.neg ⁻¹' A) := by
  have hemb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (Homeomorph.neg ℝ).measurableEmbedding
  rw [condSetMean_eq_div_measureReal, condSetMean_eq_div_measureReal,
    Measure.restrict_map measurable_neg hA, hemb.integral_map, integral_neg,
    measureReal_def, Measure.map_apply measurable_neg hA, ← measureReal_def, neg_div]

private lemma neg_preimage_Ici (t : ℝ) : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ici t = Set.Iic (-t) := by
  ext x; simp

private lemma neg_preimage_Icc (a b : ℝ) :
    (Neg.neg : ℝ → ℝ) ⁻¹' Set.Icc a b = Set.Icc (-b) (-a) := by ext x; simp [and_comm]

private lemma map_neg_Icc (η : Measure ℝ) (a b : ℝ) :
    (η.map Neg.neg) (Set.Icc a b) = η (Set.Icc (-b) (-a)) := by
  rw [Measure.map_apply measurable_neg measurableSet_Icc, neg_preimage_Icc]

private lemma lt_condSetMean_of_subset_Ioc {μ : Measure ℝ} [IsFiniteMeasure μ] {A : Set ℝ}
    {c b : ℝ} (hA : MeasurableSet A) (hpos : μ A ≠ 0) (hsub : A ⊆ Set.Ioc c b) :
    c < condSetMean μ A := by
  let _ : IsProbabilityMeasure (μ[|A]) := cond_isProbabilityMeasure hpos
  have hint : Integrable (fun x : ℝ ↦ x) (μ[|A]) :=
    integrable_id_cond_of_subset_Icc μ (hsub.trans Set.Ioc_subset_Icc_self)
  have hae : ∀ᵐ x ∂(μ[|A]), 0 < x - c := (ae_cond_mem hA).mono fun _ hx ↦ sub_pos.mpr (hsub hx).1
  have hpos_int : 0 < ∫ x, (x - c) ∂(μ[|A]) := by
    rw [integral_pos_iff_support_of_nonneg_ae (hae.mono fun _ hx ↦ hx.le)
      (hint.sub (integrable_const c))]
    have hA1 : (μ[|A]) A = 1 := cond_apply_self hpos (measure_ne_top μ A)
    exact zero_lt_one.trans_le (hA1 ▸ measure_mono fun _ hx ↦ (sub_pos.mpr (hsub hx).1).ne')
  rw [integral_sub hint (integrable_const c), integral_const, probReal_univ, one_smul] at hpos_int
  rw [condSetMean_def]; linarith

private lemma condSetMean_lt_of_subset_Ico {μ : Measure ℝ} [IsFiniteMeasure μ] {A : Set ℝ}
    {a c : ℝ} (hA : MeasurableSet A) (hpos : μ A ≠ 0) (hsub : A ⊆ Set.Ico a c) :
    condSetMean μ A < c := by
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' (Neg.neg ⁻¹' A) = A := by ext x; simp
  have hmA : MeasurableSet (Neg.neg ⁻¹' A) := hA.preimage measurable_neg
  have hpos' : (μ.map Neg.neg) (Neg.neg ⁻¹' A) ≠ 0 := by
    rwa [Measure.map_apply measurable_neg hmA, hpre]
  have hlt := lt_condSetMean_of_subset_Ioc hmA hpos'
    (fun _ hx ↦ ⟨neg_lt.mp (hsub hx).2, le_neg.mpr (hsub hx).1⟩)
  rw [condSetMean_map_neg μ hmA, hpre] at hlt; linarith

/-- Convex-combination identity for `condSetMean` over a disjoint union `A ∪ B` of positive-mass
sets on which `id` is `μ`-integrable, assuming `B` is measurable. -/
theorem condSetMean_union {μ : Measure ℝ} [IsFiniteMeasure μ] {A B : Set ℝ}
    (hB : MeasurableSet B) (hdisj : Disjoint A B)
    (hiA : IntegrableOn id A μ) (hiB : IntegrableOn id B μ) (hpA : μ A ≠ 0) (hpB : μ B ≠ 0) :
    condSetMean μ (A ∪ B) = (μ.real A / (μ.real A + μ.real B)) * condSetMean μ A +
      (μ.real B / (μ.real A + μ.real B)) * condSetMean μ B := by
  have hi : ∫ x in A ∪ B, x ∂μ = (∫ x in A, x ∂μ) + ∫ x in B, x ∂μ :=
    setIntegral_union hdisj hB hiA hiB
  rw [condSetMean_eq_div_measureReal μ (A ∪ B),
    measureReal_union hdisj hB (measure_ne_top μ A) (measure_ne_top μ B), hi,
    ← mul_condSetMean_eq_setIntegral hpA (measure_ne_top μ A),
    ← mul_condSetMean_eq_setIntegral hpB (measure_ne_top μ B)]; ring

/-- Strict two-sided bounds $m_\mu(A) < m_\mu(A \cup B) < m_\mu(B)$ for disjoint positive-mass
sets satisfying $m_\mu(A) < m_\mu(B)$, assuming `B` is measurable. -/
theorem lt_condSetMean_union_and_condSetMean_union_lt {μ : Measure ℝ} [IsFiniteMeasure μ]
    {A B : Set ℝ} (hB : MeasurableSet B) (hdisj : Disjoint A B)
    (hiA : IntegrableOn id A μ) (hiB : IntegrableOn id B μ) (hpA : μ A ≠ 0) (hpB : μ B ≠ 0)
    (hlt : condSetMean μ A < condSetMean μ B) :
    condSetMean μ A < condSetMean μ (A ∪ B) ∧ condSetMean μ (A ∪ B) < condSetMean μ B := by
  have hwA : 0 < μ.real A := measureReal_pos_of_ne_zero hpA (measure_ne_top μ A)
  have hwB : 0 < μ.real B := measureReal_pos_of_ne_zero hpB (measure_ne_top μ B)
  have hpAB : μ (A ∪ B) ≠ 0 := fun h0 ↦ hpA (measure_mono_null Set.subset_union_left h0)
  have hi : ∫ x in A ∪ B, x ∂μ = (∫ x in A, x ∂μ) + ∫ x in B, x ∂μ :=
    setIntegral_union hdisj hB hiA hiB
  have hsum : (μ.real A + μ.real B) * condSetMean μ (A ∪ B) =
      μ.real A * condSetMean μ A + μ.real B * condSetMean μ B := by
    rw [← measureReal_union hdisj hB (measure_ne_top μ A) (measure_ne_top μ B),
      mul_condSetMean_eq_setIntegral hpAB (measure_ne_top μ _), hi,
      mul_condSetMean_eq_setIntegral hpA (measure_ne_top μ A),
      mul_condSetMean_eq_setIntegral hpB (measure_ne_top μ B)]
  exact ⟨by nlinarith, by nlinarith⟩

/-- For $a < b$ with $\mu([a, b]) \ne 0$, $m_\mu([a, b]) = b \iff \mu([a, b)) = 0$. -/
theorem condSetMean_Icc_eq_right_iff {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ}
    (hab : a < b) (hpos : μ (Set.Icc a b) ≠ 0) :
    condSetMean μ (Set.Icc a b) = b ↔ μ (Set.Ico a b) = 0 := by
  have hunion : Set.Ico a b ∪ {b} = Set.Icc a b := Set.Ico_union_right hab.le
  refine ⟨fun heq ↦ ?_, fun hIco ↦ ?_⟩
  · by_contra hIco
    have hlt := condSetMean_lt_of_subset_Ico measurableSet_Ico hIco Subset.rfl
    by_cases hb : μ {b} = 0
    · rw [condSetMean_congr_ae (Ico_ae_eq_Icc' (a := a) hb)] at hlt; linarith
    · have hconv := (lt_condSetMean_union_and_condSetMean_union_lt (A := Set.Ico a b)
        (measurableSet_singleton b) (Set.disjoint_singleton_right.mpr fun h ↦ h.2.ne rfl)
        (integrableOn_id_of_subset_Icc Set.Ico_subset_Icc_self)
        (integrableOn_id_of_subset_Icc (Set.singleton_subset_iff.mpr ⟨hab.le, le_rfl⟩))
        hIco hb (by rwa [condSetMean_singleton hb])).2
      rw [hunion, condSetMean_singleton hb] at hconv; linarith
  · have hae : Set.Icc a b =ᵐ[μ] ({b} : Set ℝ) :=
      hunion ▸ union_ae_eq_right_of_ae_eq_empty (ae_eq_empty.mpr hIco)
    rw [condSetMean_congr_ae hae, condSetMean_singleton (by rwa [← measure_congr hae])]

/-- For $a < b$ with $\mu([a, b]) \ne 0$, $m_\mu([a, b]) = a \iff \mu((a, b]) = 0$. -/
theorem condSetMean_Icc_eq_left_iff {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ}
    (hab : a < b) (hpos : μ (Set.Icc a b) ≠ 0) :
    condSetMean μ (Set.Icc a b) = a ↔ μ (Set.Ioc a b) = 0 := by
  have hpre_Ico : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ico (-b) (-a) = Set.Ioc a b := by ext x; simp
  have hiff := condSetMean_Icc_eq_right_iff (neg_lt_neg hab)
    (by rwa [map_neg_Icc, neg_neg, neg_neg] : (μ.map Neg.neg) (Set.Icc (-b) (-a)) ≠ 0)
  rwa [condSetMean_map_neg μ measurableSet_Icc, neg_preimage_Icc, neg_neg, neg_neg,
    Measure.map_apply measurable_neg measurableSet_Ico, hpre_Ico, neg_inj] at hiff

/-- Iterated conditioning: for Borel sets $A \subseteq B$, $m_{\mu[\cdot \mid B]}(A) = m_\mu(A)$. -/
theorem condSetMean_cond {μ : Measure ℝ} [IsFiniteMeasure μ] {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hsub : A ⊆ B) :
    condSetMean (μ[|B]) A = condSetMean μ A := by
  rw [condSetMean_def, condSetMean_def, cond_cond_eq_cond_inter hB hA μ,
    Set.inter_eq_right.mpr hsub]

/-- Continuity of `condSetMean` along a decreasing sequence of Borel sets. -/
theorem tendsto_condSetMean_of_antitone {μ : Measure ℝ} [IsFiniteMeasure μ]
    {A : ℕ → Set ℝ} {B : Set ℝ} (hmeas : ∀ n, MeasurableSet (A n)) (hanti : Antitone A)
    (hinter : ⋂ n, A n = B) (hi : IntegrableOn id (A 0) μ) (hpos : μ B ≠ 0) :
    Tendsto (fun n ↦ condSetMean μ (A n)) atTop (𝓝 (condSetMean μ B)) := by
  have hm : Tendsto (fun n ↦ μ.real (A n)) atTop (𝓝 (μ.real B)) := by
    simpa only [measureReal_def, Function.comp_def] using
      (ENNReal.tendsto_toReal (measure_ne_top μ B)).comp (hinter ▸
        tendsto_measure_iInter_atTop (fun n ↦ (hmeas n).nullMeasurableSet) hanti
          ⟨0, measure_ne_top μ (A 0)⟩)
  simp_rw [condSetMean_eq_div_measureReal]
  simpa only [Pi.div_def] using Filter.Tendsto.div
    (hinter ▸ tendsto_setIntegral_of_antitone hmeas hanti ⟨0, hi⟩) hm
    (measureReal_pos_of_ne_zero hpos (measure_ne_top μ B)).ne'

/-- Continuity of `condSetMean` along an increasing sequence of Borel sets. -/
theorem tendsto_condSetMean_of_monotone {μ : Measure ℝ} [IsFiniteMeasure μ]
    {A : ℕ → Set ℝ} {B : Set ℝ} (hmeas : ∀ n, MeasurableSet (A n)) (hmono : Monotone A)
    (hunion : ⋃ n, A n = B) (hi : IntegrableOn id B μ) (hpos : μ B ≠ 0) :
    Tendsto (fun n ↦ condSetMean μ (A n)) atTop (𝓝 (condSetMean μ B)) := by
  have hm : Tendsto (fun n ↦ μ.real (A n)) atTop (𝓝 (μ.real B)) := by
    simpa only [measureReal_def, Function.comp_def] using
      (ENNReal.tendsto_toReal (measure_ne_top μ B)).comp
        (hunion ▸ tendsto_measure_iUnion_atTop hmono)
  simp_rw [condSetMean_eq_div_measureReal]
  simpa only [Pi.div_def] using Filter.Tendsto.div
    (hunion ▸ tendsto_setIntegral_of_monotone hmeas hmono (hunion.symm ▸ hi)) hm
    (measureReal_pos_of_ne_zero hpos (measure_ne_top μ B)).ne'

private lemma countable_singleton_ne_zero (μ : Measure ℝ) [IsFiniteMeasure μ] :
    {u : ℝ | μ {u} ≠ 0}.Countable := by
  refine Summable.countable_support_ennreal (ne_top_of_le_ne_top (measure_ne_top μ Set.univ) ?_)
  rw [tsum_eq_iSup_sum]
  exact iSup_le fun s ↦ (measure_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
    fun u _ ↦ measurableSet_singleton u).symm.trans_le (measure_mono (Set.subset_univ _))

private lemma measureReal_Ici_ae_eq_survivalFun (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (fun u : ℝ ↦ μ.real (Set.Ici u)) =ᵐ[volume] survivalFun μ := by
  have hnull := (countable_singleton_ne_zero μ).measure_zero volume
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with u hu
  have hdiff := measureReal_singleton_eq_sub_survivalFun μ u
  rw [measureReal_def, not_not.mp hu, ENNReal.toReal_zero] at hdiff; linarith

/-- Shifted upper-tail excess $G_\mu(t) = \int_{[t, \infty)} (x - t)\,\mathrm{d}\mu(x)$. -/
noncomputable def tailExcess (μ : Measure ℝ) (t : ℝ) : ℝ := ∫ x in Set.Ici t, (x - t) ∂μ

/-- Definitional expansion of `tailExcess`. -/
theorem tailExcess_def (μ : Measure ℝ) (t : ℝ) :
    tailExcess μ t = ∫ x in Set.Ici t, (x - t) ∂μ := by rfl

/-- Open-ray representation $G_\mu(t) = \int_{(t, \infty)} (x - t)\,\mathrm{d}\mu(x)$. -/
theorem tailExcess_eq_setIntegral_Ioi (μ : Measure ℝ) (t : ℝ) :
    tailExcess μ t = ∫ x in Set.Ioi t, (x - t) ∂μ := by
  rw [tailExcess_def, ← integral_indicator measurableSet_Ici,
    ← integral_indicator measurableSet_Ioi]
  congr 1 with x; rcases lt_trichotomy t x with hlt | rfl | hgt
  · simp [hlt, hlt.le]
  · simp
  · simp [hgt.not_ge, hgt.not_gt]

/-- Lebesgue integrability of `u ↦ μ.real (Set.Ici u)` on `(t, ∞)` under `Integrable id μ`. -/
theorem integrableOn_measureReal_Ici_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (t : ℝ) : IntegrableOn (fun u ↦ μ.real (Set.Ici u)) (Set.Ioi t) :=
  (integrableOn_survivalFun_Ioi hint t).congr_fun_ae
    (ae_restrict_of_ae (measureReal_Ici_ae_eq_survivalFun μ).symm)

/-- Closed upper-tail layer-cake formula
$G_\mu(t) = \int_{(t, \infty)} \mu_{\mathbb{R}}([u, \infty))\,\mathrm{d}u$. -/
theorem tailExcess_eq_integral_measureReal_Ici {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (t : ℝ) : tailExcess μ t = ∫ u in Set.Ioi t, μ.real (Set.Ici u) := by
  rw [tailExcess_eq_setIntegral_Ioi, ← integral_survivalFun_Ioi_eq_setIntegral_sub hint t]
  exact integral_congr_ae (ae_restrict_of_ae (measureReal_Ici_ae_eq_survivalFun μ).symm)

/-- Increment formula
$G_\mu(a) - G_\mu(b) = \int_{(a, b]} \mu_{\mathbb{R}}([u, \infty))\,\mathrm{d}u$ for $a \le b$. -/
theorem tailExcess_sub_tailExcess {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {a b : ℝ} (hab : a ≤ b) :
    tailExcess μ a - tailExcess μ b = ∫ u in Set.Ioc a b, μ.real (Set.Ici u) := by
  rw [tailExcess_eq_integral_measureReal_Ici hint a,
    tailExcess_eq_integral_measureReal_Ici hint b, ← Set.Ioc_union_Ioi_eq_Ioi hab,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((integrableOn_measureReal_Ici_Ioi hint a).mono_set Set.Ioc_subset_Ioi_self)
      (integrableOn_measureReal_Ici_Ioi hint b), add_sub_cancel_right]

/-- `tailExcess μ` is `1`-Lipschitz on `ℝ` for an integrable probability measure `μ`. -/
theorem lipschitzWith_one_tailExcess {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) : LipschitzWith 1 (tailExcess μ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  have hle : ∀ a b : ℝ, a ≤ b → |tailExcess μ a - tailExcess μ b| ≤ |a - b| := fun a b hab ↦ by
    have hnn : 0 ≤ ∫ u in Set.Ioc a b, μ.real (Set.Ici u) :=
      setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ measureReal_nonneg
    have hub : ∫ u in Set.Ioc a b, μ.real (Set.Ici u) ≤ b - a :=
      (setIntegral_mono_on
        ((integrableOn_measureReal_Ici_Ioi hint a).mono_set Set.Ioc_subset_Ioi_self)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))) measurableSet_Ioc
        fun _ _ ↦ (measureReal_mono (Set.subset_univ _) (measure_ne_top μ _)).trans_eq
          probReal_univ).trans_eq (by simp [Real.volume_real_Ioc_of_le hab])
    rw [tailExcess_sub_tailExcess hint hab, abs_of_nonneg hnn, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hab)]; exact hub
  exact (le_total x y).elim (hle x y) fun hyx ↦ by
    rw [abs_sub_comm (tailExcess μ x), abs_sub_comm x y]; exact hle y x hyx

/-- Nonnegativity of `tailExcess μ t` for every measure `μ` and threshold `t : ℝ`. -/
theorem tailExcess_nonneg (μ : Measure ℝ) (t : ℝ) : 0 ≤ tailExcess μ t := by
  rw [tailExcess_def]; exact setIntegral_nonneg measurableSet_Ici fun _ hx ↦ sub_nonneg.mpr hx

/-- Positivity characterization: `0 < tailExcess μ t ↔ μ (Set.Ioi t) ≠ 0`. -/
theorem tailExcess_pos_iff {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (t : ℝ) : 0 < tailExcess μ t ↔ μ (Set.Ioi t) ≠ 0 := by
  rw [tailExcess_eq_setIntegral_Ioi]
  have hnn : 0 ≤ᵐ[μ.restrict (Set.Ioi t)] fun x : ℝ ↦ x - t :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun _ hx ↦ (sub_pos.mpr hx).le
  rw [integral_pos_iff_support_of_nonneg_ae hnn (hint.sub (integrable_const t)).integrableOn,
    Measure.restrict_apply' measurableSet_Ioi,
    Set.inter_eq_right.mpr fun _ hx ↦ (sub_pos.mpr hx).ne', pos_iff_ne_zero]

/-- Factorization $(m_\mu([t, \infty)) - t)\,\mu_{\mathbb{R}}([t, \infty)) = G_\mu(t)$. -/
theorem sub_mul_measureReal_Ici_eq_tailExcess {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {t : ℝ} (hpos : μ (Set.Ici t) ≠ 0) :
    (condSetMean μ (Set.Ici t) - t) * μ.real (Set.Ici t) = tailExcess μ t := by
  have hint_x : IntegrableOn (fun x : ℝ ↦ x) (Set.Ici t) μ := hint.integrableOn
  rw [tailExcess_def, integral_sub hint_x (integrableOn_const (hs := measure_ne_top μ _)),
    setIntegral_const, smul_eq_mul, sub_mul, mul_comm (condSetMean μ (Set.Ici t)),
    mul_condSetMean_eq_setIntegral hpos (measure_ne_top μ _), mul_comm t]

/-- Strict tail-mean inequality: $t < m_\mu([t, \infty)) \iff \mu((t, \infty)) \ne 0$. -/
theorem lt_condSetMean_Ici_iff {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {t : ℝ} (hpos : μ (Set.Ici t) ≠ 0) :
    t < condSetMean μ (Set.Ici t) ↔ μ (Set.Ioi t) ≠ 0 := by
  have hm := measureReal_pos_of_ne_zero hpos (measure_ne_top μ _)
  rw [← sub_pos, ← mul_pos_iff_of_pos_right hm,
    sub_mul_measureReal_Ici_eq_tailExcess hint hpos, tailExcess_pos_iff hint t]

/-- Homogeneous Volterra uniqueness on $[a, b]$: if $D$ is continuous on $[a, b]$, $0 \le q \le K$
on $(a, b]$, and $D(t) = \int_{(t, b]} q(u) D(u)\,\mathrm{d}u$ on $[a, b]$, then $D = 0$ on
$[a, b]$. -/
theorem eq_zero_of_setIntegral_Ioc_volterra {a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K)
    {D q : ℝ → ℝ} (hD : ContinuousOn D (Set.Icc a b)) (hq_meas : Measurable q)
    (hq_nonneg : ∀ u ∈ Set.Ioc a b, 0 ≤ q u) (hq_le : ∀ u ∈ Set.Ioc a b, q u ≤ K)
    (hvol : ∀ t ∈ Set.Icc a b, D t = ∫ u in Set.Ioc t b, q u * D u) :
    ∀ t ∈ Set.Icc a b, D t = 0 := by
  obtain ⟨x₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hD.norm
  let F (k : ℕ) (u : ℝ) : ℝ := ‖D x₀‖ * ((K * (b - u)) ^ k / (k.factorial : ℝ))
  have hpicard : ∀ k : ℕ, ∀ t ∈ Set.Icc a b, ‖D t‖ ≤ F k t := by
    intro k; induction k with
    | zero =>
      intro t ht
      simpa only [F, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] using
        isMaxOn_iff.mp hmax t ht
    | succ k ih =>
      intro t ht
      have ht_sub : Set.Ioc t b ⊆ Set.Icc a b :=
        Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left ht.1)
      have haesm : AEStronglyMeasurable (fun u ↦ q u * D u) (volume.restrict (Set.Ioc t b)) :=
        hq_meas.aestronglyMeasurable.mul ((hD.mono ht_sub).aestronglyMeasurable measurableSet_Ioc)
      have hdom_int : IntegrableOn (fun u ↦ K * F k u) (Set.Ioc t b) :=
        Continuous.integrableOn_Ioc (by fun_prop)
      have hpt : ∀ u ∈ Set.Ioc t b, ‖q u * D u‖ ≤ K * F k u := fun u hu ↦ by
        have hu_ab : u ∈ Set.Ioc a b := ⟨ht.1.trans_lt hu.1, hu.2⟩
        rw [norm_mul, Real.norm_of_nonneg (hq_nonneg u hu_ab)]
        exact mul_le_mul (hq_le u hu_ab) (ih u (ht_sub hu)) (norm_nonneg _) hK
      have hint_norm : IntegrableOn (fun u ↦ ‖q u * D u‖) (Set.Ioc t b) :=
        hdom_int.mono' haesm.norm (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt u hu)
      have hpow_int : ∫ u in Set.Ioc t b, (b - u) ^ k = (b - t) ^ (k + 1) / (k + 1 : ℝ) := by
        rw [← intervalIntegral.integral_of_le ht.2]
        have hderiv : ∀ u ∈ Set.uIcc t b,
            HasDerivAt (fun s : ℝ ↦ -((b - s) ^ (k + 1)) / (k + 1 : ℝ)) ((b - u) ^ k) u := by
          intro u _
          have hd1 : HasDerivAt (fun s : ℝ ↦ b - s) (-1) u :=
            ((hasDerivAt_const u b).sub (hasDerivAt_id u)).congr_deriv (by ring)
          have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
          exact (((hd1.pow (k + 1)).neg).div_const (k + 1 : ℝ)).congr_deriv
            (by push_cast; field_simp [hk1])
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (Continuous.intervalIntegrable (by fun_prop) t b)]; simp; ring
      have hrew : (fun u ↦ K * F k u) =
          fun u ↦ (‖D x₀‖ * K ^ (k + 1) / (k.factorial : ℝ)) * (b - u) ^ k := by
        ext u; dsimp only [F]; rw [mul_pow]; ring
      have hstep1 : ‖D t‖ ≤ (‖D x₀‖ * K ^ (k + 1) / (k.factorial : ℝ)) *
          ((b - t) ^ (k + 1) / (k + 1 : ℝ)) := by
        rw [hvol t ht]
        exact ((norm_integral_le_integral_norm _).trans
          (setIntegral_mono_on hint_norm hdom_int measurableSet_Ioc hpt)).trans_eq
            (by rw [hrew, integral_const_mul, hpow_int])
      refine hstep1.trans_eq ?_
      have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hk1_ne : (k + 1 : ℝ) ≠ 0 := by positivity
      dsimp only [F]; rw [mul_pow, Nat.factorial_succ, Nat.cast_mul]; push_cast
      field_simp [hk_ne, hk1_ne]
  intro t ht
  have htend : Tendsto (fun k : ℕ ↦ F k t) atTop (𝓝 0) := by
    simpa only [F, mul_zero] using tendsto_const_nhds.mul
      (Real.summable_pow_div_factorial (K * (b - t))).tendsto_atTop_zero
  exact norm_le_zero_iff.mp (ge_of_tendsto' htend fun k ↦ hpicard k t ht)

private lemma inv_nat_succ_antitone {m n : ℕ} (hmn : m ≤ n) (c : ℕ) :
    1 / ((n : ℝ) + c.succ) ≤ 1 / ((m : ℝ) + c.succ) :=
  one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn c.succ)

private lemma tendsto_add_one_div_succ (x : ℝ) :
    Tendsto (fun n : ℕ ↦ x + 1 / ((n : ℝ) + 1)) atTop (𝓝 x) := by
  simpa only [add_zero] using
    (tendsto_const_nhds (x := x)).add tendsto_one_div_add_atTop_nhds_zero_nat

private lemma eq_of_measureReal_eq {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {E : Set ℝ} (h : μ.real E = ν.real E) : μ E = ν E := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ E), ← ENNReal.ofReal_toReal (measure_ne_top ν E),
    ← measureReal_def, ← measureReal_def, h]

private lemma measure_Ici_eq_of_forall_lt {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {r : ℝ} (h : ∀ s < r, μ (Set.Ici s) = ν (Set.Ici s)) : μ (Set.Ici r) = ν (Set.Ici r) := by
  let s (n : ℕ) : ℝ := r - 1 / ((n : ℝ) + 1)
  have hanti : Antitone (fun n ↦ Set.Ici (s n)) := fun m n hmn ↦
    Set.Ici_subset_Ici.mpr (by linarith [inv_nat_succ_antitone hmn 0])
  have hinter : (⋂ n, Set.Ici (s n)) = Set.Ici r := by
    ext x; simp only [Set.mem_iInter, Set.mem_Ici, s]
    refine ⟨fun hx ↦ ?_, fun hrx n ↦ by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩
    by_contra hlt; obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (not_le.mp hlt))
    linarith [hx n]
  have ht : ∀ (η : Measure ℝ) [IsFiniteMeasure η],
      Tendsto (fun n ↦ η (Set.Ici (s n))) atTop (𝓝 (η (Set.Ici r))) := fun η _ ↦
    hinter ▸ tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Ici.nullMeasurableSet) hanti
      ⟨0, measure_ne_top η _⟩
  exact tendsto_nhds_unique (ht μ) ((ht ν).congr fun n ↦
    (h (s n) (by simp only [s]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])).symm)

/-- Volterra upper-ray equality below an active threshold: if integrable Borel probability
measures `μ` and `ν` satisfy `ν ((b, ∞)) ≠ 0` and agree in conditional mean on `[u, ∞)` for every
`u ≤ b` (with `μ ([u, ∞)) ≠ 0`), then `μ ([b, ∞)) = ν ([b, ∞))`. -/
theorem measure_Ici_eq_of_condSetMean_Ici_eq_below {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : Integrable id μ) (hν : Integrable id ν)
    {b : ℝ} (hb : ν (Set.Ioi b) ≠ 0)
    (hdom : ∀ u ≤ b, μ (Set.Ici u) ≠ 0)
    (hmean : ∀ u ≤ b, condSetMean ν (Set.Ici u) = condSetMean μ (Set.Ici u)) :
    μ (Set.Ici b) = ν (Set.Ici b) := by
  let q (u : ℝ) : ℝ := ν.real (Set.Ici u) / tailExcess ν u
  have hq_meas : Measurable q :=
    (Antitone.measurable fun _ _ hab ↦ measureReal_mono (Set.Ici_subset_Ici.mpr hab)
      (measure_ne_top ν _)).div (lipschitzWith_one_tailExcess hν).continuous.measurable
  have hIoi_pos : ∀ {u : ℝ}, u ≤ b → ν (Set.Ioi u) ≠ 0 := fun hub h0 ↦
    hb (measure_mono_null (Set.Ioi_subset_Ioi hub) h0)
  have hq_eq : ∀ u ≤ b,
      ν.real (Set.Ici u) = q u * tailExcess ν u ∧ μ.real (Set.Ici u) = q u * tailExcess μ u := by
    intro u hub
    have hu : ν (Set.Ioi u) ≠ 0 := hIoi_pos hub
    have hGν : 0 < tailExcess ν u := (tailExcess_pos_iff hν u).mpr hu
    have hν_Ici : ν (Set.Ici u) ≠ 0 := fun h0 ↦ hu (measure_mono_null Set.Ioi_subset_Ici_self h0)
    have heq_ν := sub_mul_measureReal_Ici_eq_tailExcess hν hν_Ici
    have heq_μ := sub_mul_measureReal_Ici_eq_tailExcess hμ (hdom u hub)
    rw [← hmean u hub] at heq_μ
    have hcross : μ.real (Set.Ici u) * tailExcess ν u = ν.real (Set.Ici u) * tailExcess μ u := by
      rw [← heq_ν, ← heq_μ]; ring
    refine ⟨(div_mul_cancel₀ _ hGν.ne').symm, ?_⟩
    dsimp only [q]; rw [div_mul_eq_mul_div, ← hcross, mul_div_cancel_right₀ _ hGν.ne']
  have ht_atBot : ∀ (η : Measure ℝ) [IsProbabilityMeasure η],
      Tendsto (fun t ↦ η.real (Set.Ici t)) atBot (𝓝 1) := fun η _ ↦ by
    have ht : Tendsto (fun t ↦ η (Set.Ici t)) atBot (𝓝 1) := by
      simpa [measure_univ] using tendsto_measure_Ici_atBot η
    simpa [measureReal_def, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht
  have hGν_b : 0 < tailExcess ν b := (tailExcess_pos_iff hν b).mpr hb
  set cb : ℝ := tailExcess μ b / tailExcess ν b
  have hprop : ∀ a ≤ b, μ.real (Set.Ici a) = cb * ν.real (Set.Ici a) := fun a hab ↦ by
    let D (t : ℝ) : ℝ := tailExcess μ t - cb * tailExcess ν t
    have hD_cont : ContinuousOn D (Set.Icc a b) :=
      ((lipschitzWith_one_tailExcess hμ).continuous.sub
        (continuous_const.mul (lipschitzWith_one_tailExcess hν).continuous)).continuousOn
    have hq_le : ∀ u ∈ Set.Ioc a b, q u ≤ (tailExcess ν b)⁻¹ := fun u hu ↦ by
      have hGu : tailExcess ν b ≤ tailExcess ν u := by
        have hnn : 0 ≤ ∫ s in Set.Ioc u b, ν.real (Set.Ici s) :=
          setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ measureReal_nonneg
        linarith [tailExcess_sub_tailExcess hν hu.2]
      have h1 : ν.real (Set.Ici u) ≤ 1 :=
        (measureReal_mono (Set.subset_univ _) (measure_ne_top ν _)).trans_eq probReal_univ
      exact (div_le_div_of_nonneg_right h1 (hGν_b.trans_le hGu).le).trans
        ((one_div_le_one_div_of_le hGν_b hGu).trans_eq (one_div _))
    have hvol : ∀ t ∈ Set.Icc a b, D t = ∫ u in Set.Ioc t b, q u * D u := fun t ht ↦ by
      have hDt : D t = (tailExcess μ t - tailExcess μ b) -
          cb * (tailExcess ν t - tailExcess ν b) := by
        dsimp only [D, cb]; rw [mul_sub, div_mul_cancel₀ _ hGν_b.ne']; ring
      have hiμ : IntegrableOn (fun u ↦ μ.real (Set.Ici u)) (Set.Ioc t b) :=
        (integrableOn_measureReal_Ici_Ioi hμ t).mono_set Set.Ioc_subset_Ioi_self
      have hiν : IntegrableOn (fun u ↦ ν.real (Set.Ici u)) (Set.Ioc t b) :=
        (integrableOn_measureReal_Ici_Ioi hν t).mono_set Set.Ioc_subset_Ioi_self
      rw [hDt, tailExcess_sub_tailExcess hμ ht.2, tailExcess_sub_tailExcess hν ht.2,
        ← integral_const_mul, ← integral_sub hiμ (hiν.const_mul cb)]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      rw [(hq_eq u hu.2).2, (hq_eq u hu.2).1]; dsimp only [D]; ring
    have hDa : D a = 0 := eq_zero_of_setIntegral_Ioc_volterra hab (inv_nonneg.mpr hGν_b.le)
      hD_cont hq_meas (fun u _ ↦ div_nonneg measureReal_nonneg (tailExcess_nonneg ν u))
      hq_le hvol a ⟨le_rfl, hab⟩
    rw [(hq_eq a hab).2, sub_eq_zero.mp hDa, (hq_eq a hab).1]; ring
  have hev : (fun t ↦ μ.real (Set.Ici t)) =ᶠ[atBot] fun t ↦ cb * ν.real (Set.Ici t) := by
    filter_upwards [Iic_mem_atBot b] with t ht using hprop t ht
  have hcb : cb = 1 := by
    linarith [tendsto_nhds_unique ((ht_atBot μ).congr' hev) (tendsto_const_nhds.mul (ht_atBot ν))]
  exact eq_of_measureReal_eq (by simpa [hcb] using hprop b le_rfl)

/-- Navarro–Ruiz–Zoroa upper-tail truncated first-moment determinacy on `[t, ∞)`: two integrable
Borel probability measures on `ℝ` with matching positive-measure upper rays and matching
conditional means on those upper rays coincide. -/
theorem eq_of_condSetMean_Ici_eq_of_iff {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : Integrable id μ) (hν : Integrable id ν)
    (hdom : ∀ t : ℝ, μ (Set.Ici t) ≠ 0 ↔ ν (Set.Ici t) ≠ 0)
    (hmean : ∀ t : ℝ, ν (Set.Ici t) ≠ 0 →
      condSetMean ν (Set.Ici t) = condSetMean μ (Set.Ici t)) : μ = ν := by
  let U : Set ℝ := {t : ℝ | ν (Set.Ioi t) ≠ 0}
  have hU_down : ∀ {s t : ℝ}, s ≤ t → t ∈ U → s ∈ U := fun hst ht h0 ↦
    ht (measure_mono_null (Set.Ioi_subset_Ioi hst) h0)
  have hIci_U : ∀ b ∈ U, μ (Set.Ici b) = ν (Set.Ici b) := fun b hb ↦
    measure_Ici_eq_of_condSetMean_Ici_eq_below hμ hν hb
      (fun u hub ↦ (hdom u).mpr fun h0 ↦
        hU_down hub hb (measure_mono_null Set.Ioi_subset_Ici_self h0))
      (fun u hub ↦ hmean u fun h0 ↦
        hU_down hub hb (measure_mono_null Set.Ioi_subset_Ici_self h0))
  have hU_nonempty : U.Nonempty := by
    obtain ⟨t, ht⟩ := ((tendsto_survivalFun_atBot ν).eventually
      (eventually_gt_nhds zero_lt_one)).exists
    rw [survivalFun_eq_measureReal_Ioi] at ht
    exact ⟨t, fun h0 ↦ by simp [measureReal_def, h0] at ht⟩
  have hIci_all : ∀ t : ℝ, μ (Set.Ici t) = ν (Set.Ici t) := fun t ↦ by
    by_cases hall : ∀ s < t, s ∈ U
    · exact measure_Ici_eq_of_forall_lt fun s hs ↦ hIci_U s (hall s hs)
    · push Not at hall; obtain ⟨s, hst, hsU⟩ := hall
      have hs_ub : ∀ u ∈ U, u ≤ s := fun u hu ↦ by
        by_contra hlt; exact hsU (hU_down (not_le.mp hlt).le hu)
      let β : ℝ := sSup U
      have hβt : β < t := (csSup_le hU_nonempty hs_ub).trans_lt hst
      have hIci_β : μ (Set.Ici β) = ν (Set.Ici β) := measure_Ici_eq_of_forall_lt fun r hr ↦ by
        obtain ⟨u, huU, hru⟩ := exists_lt_of_lt_csSup hU_nonempty hr
        exact hIci_U r (hU_down hru.le huU)
      have hβ_not_U : ν (Set.Ioi β) = 0 := by
        by_contra hβU
        have hpos : 0 < survivalFun ν β := by
          rw [survivalFun_eq_measureReal_Ioi]; exact ENNReal.toReal_pos hβU (measure_ne_top ν _)
        obtain ⟨c, hβc, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
          (rightContinuous_survivalFun ν β (Ioi_mem_nhds hpos))
        have hc_surv : 0 < survivalFun ν c := hsub ⟨hβc.le, le_rfl⟩
        rw [survivalFun_eq_measureReal_Ioi] at hc_surv
        linarith [le_csSup ⟨s, hs_ub⟩ (fun h0 ↦ by simp [measureReal_def, h0] at hc_surv : c ∈ U)]
      by_cases hνβ : ν (Set.Ici β) = 0
      · rw [measure_mono_null (Set.Ici_subset_Ici.mpr hβt.le) (hIci_β.trans hνβ),
          measure_mono_null (Set.Ici_subset_Ici.mpr hβt.le) hνβ]
      · have hμβ : μ (Set.Ici β) ≠ 0 := (hdom β).mpr hνβ
        have hμ_Ioi_β : μ (Set.Ioi β) = 0 := by
          by_contra hpos
          have hlt := (lt_condSetMean_Ici_iff hμ hμβ).mpr hpos
          rw [← hmean β hνβ, lt_condSetMean_Ici_iff hν hνβ] at hlt; exact hlt hβ_not_U
        have hsub_t : Set.Ici t ⊆ Set.Ioi β := fun _ hx ↦ hβt.trans_le hx
        rw [measure_mono_null hsub_t hμ_Ioi_β, measure_mono_null hsub_t hβ_not_U]
  rw [← survivalFun_eq_iff μ ν]; intro t
  have hmono : Monotone (fun n : ℕ ↦ Set.Ici (t + 1 / ((n : ℝ) + 1))) := fun m n hmn ↦
    Set.Ici_subset_Ici.mpr (by linarith [inv_nat_succ_antitone hmn 0])
  have hunion := iUnion_Ici_eq_Ioi_of_lt_of_tendsto
    (fun n : ℕ ↦ lt_add_of_pos_right t (by positivity)) (tendsto_add_one_div_succ t)
  have ht : ∀ η : Measure ℝ,
      Tendsto (fun n : ℕ ↦ η (Set.Ici (t + 1 / ((n : ℝ) + 1)))) atTop (𝓝 (η (Set.Ioi t))) :=
    fun η ↦ by rw [← hunion]; exact tendsto_measure_iUnion_atTop (μ := η) hmono
  rw [survivalFun_eq_measureReal_Ioi, survivalFun_eq_measureReal_Ioi, measureReal_def,
    measureReal_def, tendsto_nhds_unique (ht μ) ((ht ν).congr fun _ ↦ (hIci_all _).symm)]

private lemma isProbabilityMeasure_map_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (μ.map Neg.neg) :=
  ⟨by rw [Measure.map_apply measurable_neg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Navarro–Ruiz–Zoroa lower-tail truncated first-moment determinacy on `(-∞, t]`: two integrable
Borel probability measures on `ℝ` with matching positive-measure lower rays and matching
conditional means on those lower rays coincide. -/
theorem eq_of_condSetMean_Iic_eq_of_iff {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : Integrable id μ) (hν : Integrable id ν)
    (hdom : ∀ t : ℝ, μ (Set.Iic t) ≠ 0 ↔ ν (Set.Iic t) ≠ 0)
    (hmean : ∀ t : ℝ, ν (Set.Iic t) ≠ 0 →
      condSetMean ν (Set.Iic t) = condSetMean μ (Set.Iic t)) : μ = ν := by
  let _ : IsProbabilityMeasure (μ.map Neg.neg) := isProbabilityMeasure_map_neg μ
  let _ : IsProbabilityMeasure (ν.map Neg.neg) := isProbabilityMeasure_map_neg ν
  have heq' : μ.map Neg.neg = ν.map Neg.neg := eq_of_condSetMean_Ici_eq_of_iff
    ((integrable_map_measure measurable_id.aestronglyMeasurable
      measurable_neg.aemeasurable).mpr hμ.neg)
    ((integrable_map_measure measurable_id.aestronglyMeasurable
      measurable_neg.aemeasurable).mpr hν.neg)
    (fun t ↦ by
      rw [Measure.map_apply measurable_neg measurableSet_Ici,
        Measure.map_apply measurable_neg measurableSet_Ici, neg_preimage_Ici]
      exact hdom (-t))
    (fun t ht ↦ by
      rw [Measure.map_apply measurable_neg measurableSet_Ici, neg_preimage_Ici] at ht
      rw [condSetMean_map_neg ν measurableSet_Ici, condSetMean_map_neg μ measurableSet_Ici,
        neg_preimage_Ici, hmean (-t) ht])
  have hinv : ∀ η : Measure ℝ, (η.map Neg.neg).map Neg.neg = η := fun η ↦ by
    rw [Measure.map_map measurable_neg measurable_neg]
    have hcomp : (Neg.neg ∘ Neg.neg : ℝ → ℝ) = id := by ext x; simp
    rw [hcomp, Measure.map_id]
  rw [← hinv μ, heq', hinv ν]

/-- Navarro–Ruiz–Zoroa moment-free bounded-interval truncated first-moment determinacy on `[a, b]`:
two Borel probability measures on `ℝ` (without integrability hypotheses) with matching
positive-measure compact intervals `[a, b]` (`a < b`) and matching conditional means on those
intervals coincide. -/
theorem eq_of_condSetMean_Icc_eq_of_iff {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hdom_iff : ∀ a b : ℝ, a < b → (μ (Set.Icc a b) ≠ 0 ↔ ν (Set.Icc a b) ≠ 0))
    (hmean : ∀ a b : ℝ, a < b → ν (Set.Icc a b) ≠ 0 →
      condSetMean ν (Set.Icc a b) = condSetMean μ (Set.Icc a b)) : μ = ν := by
  have hcond_symm : ∀ {r : ℝ}, 0 < r → μ {r} = 0 → ν {r} = 0 → ν (Set.Icc (-r) r) ≠ 0 →
      μ[|Set.Icc (-r) r] = ν[|Set.Icc (-r) r] := fun {r} hr hμ_r0 hν_r0 hν_pos ↦ by
    let _ : IsProbabilityMeasure (μ[|Set.Icc (-r) r]) :=
      cond_isProbabilityMeasure ((hdom_iff (-r) r (by linarith)).mpr hν_pos)
    let _ : IsProbabilityMeasure (ν[|Set.Icc (-r) r]) := cond_isProbabilityMeasure hν_pos
    have hinter_eq : ∀ t : ℝ, Set.Icc (-r) r ∩ Set.Ici t = Set.Icc (max (-r) t) r := fun t ↦ by
      ext z; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici, max_le_iff]; tauto
    have hmax_lt_of_ne : ∀ {η : Measure ℝ} (hη_r0 : η {r} = 0) (t : ℝ),
        η (Set.Icc (max (-r) t) r) ≠ 0 → max (-r) t < r := fun hη_r0 t hne ↦ by
      rcases lt_trichotomy (max (-r) t) r with hlt | heq | hgt
      · exact hlt
      · rw [heq, Set.Icc_self] at hne; exact absurd hη_r0 hne
      · rw [Set.Icc_eq_empty hgt.not_ge, measure_empty] at hne; exact absurd rfl hne
    refine eq_of_condSetMean_Ici_eq_of_iff (integrable_id_cond_of_subset_Icc μ Subset.rfl)
      (integrable_id_cond_of_subset_Icc ν Subset.rfl) (fun t ↦ ?_) (fun t ht ↦ ?_)
    · rw [cond_apply measurableSet_Icc, cond_apply measurableSet_Icc, hinter_eq]
      refine ⟨fun hμ_mul ↦ ?_, fun hν_mul ↦ ?_⟩
      · have hμ_inter := right_ne_zero_of_mul hμ_mul
        exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top ν _))
          ((hdom_iff _ r (hmax_lt_of_ne hμ_r0 t hμ_inter)).mp hμ_inter)
      · have hν_inter := right_ne_zero_of_mul hν_mul
        exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top μ _))
          ((hdom_iff _ r (hmax_lt_of_ne hν_r0 t hν_inter)).mpr hν_inter)
    · rw [cond_apply measurableSet_Icc, hinter_eq] at ht
      have hν_inter := right_ne_zero_of_mul ht
      rw [condSetMean_def, condSetMean_def,
        cond_cond_eq_cond_inter measurableSet_Icc measurableSet_Ici ν,
        cond_cond_eq_cond_inter measurableSet_Icc measurableSet_Ici μ,
        hinter_eq, ← condSetMean_def, ← condSetMean_def]
      exact hmean _ r (hmax_lt_of_ne hν_r0 t hν_inter) hν_inter
  have hAtoms0 : volume {r : ℝ | μ {r} ≠ 0 ∨ ν {r} ≠ 0} = 0 :=
    ((countable_singleton_ne_zero μ).union (countable_singleton_ne_zero ν)).measure_zero volume
  have hex_M : ∀ N : ℕ, ∃ r ∈ Set.Ioo (N : ℝ) (N + 1), μ {r} = 0 ∧ ν {r} = 0 := fun N ↦ by
    have hvol : volume (Set.Ioo (N : ℝ) (N + 1) \ {r : ℝ | μ {r} ≠ 0 ∨ ν {r} ≠ 0}) ≠ 0 := by
      rw [measure_sdiff_null hAtoms0, Real.volume_Ioo]; simp
    obtain ⟨r, hr_mem, hr_not⟩ := nonempty_of_measure_ne_zero hvol
    rw [Set.mem_ofPred_eq, not_or, not_not, not_not] at hr_not
    exact ⟨r, hr_mem, hr_not⟩
  choose M hM_Ioo hM_0 using hex_M
  let C (N : ℕ) : Set ℝ := Set.Icc (-M N) (M N)
  have hM_mono : Monotone C := fun m n hmn ↦ by
    rcases hmn.eq_or_lt with rfl | hlt
    · exact Subset.rfl
    · have hm_lt : M m < M n :=
        (hM_Ioo m).2.trans_le (((by exact_mod_cast hlt : (m : ℝ) + 1 ≤ n)).trans (hM_Ioo n).1.le)
      exact Set.Icc_subset_Icc (neg_le_neg hm_lt.le) hm_lt.le
  have hM_union : (⋃ N, C N) = Set.univ := by
    ext z; simp only [C, Set.mem_iUnion, Set.mem_Icc, Set.mem_univ, iff_true]
    obtain ⟨N, hN⟩ := exists_nat_gt |z|
    have hzN : |z| ≤ M N := hN.le.trans (hM_Ioo N).1.le
    exact ⟨N, (abs_le.mp hzN).1, (abs_le.mp hzN).2⟩
  have ht_real : ∀ (η : Measure ℝ) [IsFiniteMeasure η] {S : ℕ → Set ℝ}, Monotone S →
      Tendsto (fun N ↦ η.real (S N)) atTop (𝓝 (η.real (⋃ N, S N))) := fun η _ _ hm ↦
    (ENNReal.tendsto_toReal (measure_ne_top η _)).comp (tendsto_measure_iUnion_atTop hm)
  have ht_cond_real : ∀ (η : Measure ℝ) [IsProbabilityMeasure η] (E : Set ℝ),
      Tendsto (fun N ↦ (η[|C N]).real E) atTop (𝓝 (η.real E)) := fun η _ E ↦ by
    have ht_num : Tendsto (fun N ↦ η.real (C N ∩ E)) atTop (𝓝 (η.real E)) := by
      simpa [← Set.iUnion_inter, hM_union] using
        ht_real η (fun _ _ h ↦ Set.inter_subset_inter_left E (hM_mono h))
    have ht_den : Tendsto (fun N ↦ η.real (C N)) atTop (𝓝 1) := by
      simpa [hM_union] using ht_real η hM_mono
    have hrew : ∀ N, (η[|C N]).real E = η.real (C N ∩ E) / η.real (C N) := fun N ↦ by
      rw [measureReal_def, cond_apply measurableSet_Icc, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ← measureReal_def, ← measureReal_def, inv_mul_eq_div]
    simp_rw [hrew]
    simpa only [div_one, Pi.div_def] using Filter.Tendsto.div ht_num ht_den one_ne_zero
  have ht_ν_univ : Tendsto (fun N ↦ ν.real (C N)) atTop (𝓝 1) := by
    simpa [hM_union] using ht_real ν hM_mono
  ext E _
  have hev : (fun N ↦ (μ[|C N]).real E) =ᶠ[atTop] fun N ↦ (ν[|C N]).real E := by
    filter_upwards [ht_ν_univ.eventually (eventually_gt_nhds zero_lt_one)] with N hpos
    have hpos' : ν (C N) ≠ 0 := fun h0 ↦ by simp [measureReal_def, h0] at hpos
    rw [hcond_symm ((Nat.cast_nonneg N).trans_lt (hM_Ioo N).1) (hM_0 N).1 (hM_0 N).2 hpos']
  exact eq_of_measureReal_eq
    (tendsto_nhds_unique (ht_cond_real μ E) ((ht_cond_real ν E).congr' hev.symm))

/-- Mixed-atom probability measure $\frac{1}{2}\,\lambda_{[0, 1]} + \frac{1}{2}\,\delta_{1/2}$. -/
noncomputable def mixedAtomUniformMeasure : Measure ℝ :=
  ENNReal.ofReal (1 / 2) • TauCeti.Probability.uniformMeasure 0 1 +
    ENNReal.ofReal (1 / 2) • Measure.dirac (1 / 2)

/-- Definitional expansion of `mixedAtomUniformMeasure`. -/
theorem mixedAtomUniformMeasure_def : mixedAtomUniformMeasure =
    ENNReal.ofReal (1 / 2) • TauCeti.Probability.uniformMeasure 0 1 +
      ENNReal.ofReal (1 / 2) • Measure.dirac (1 / 2) := by rfl

/-- `mixedAtomUniformMeasure` is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasureMixedAtomUniformMeasure :
    IsProbabilityMeasure mixedAtomUniformMeasure := by
  refine ⟨?_⟩
  rw [mixedAtomUniformMeasure_def, FunLike.coe_add, Pi.add_apply, _root_.smul_apply,
    _root_.smul_apply, smul_eq_mul, smul_eq_mul, measure_univ, measure_univ, mul_one,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]; norm_num

/-- Exact atom mass `mixedAtomUniformMeasure {(2 : ℝ)⁻¹} = ENNReal.ofReal (1 / 2)`. -/
@[simp, grind =]
theorem mixedAtomUniformMeasure_singleton_half :
    mixedAtomUniformMeasure {(2 : ℝ)⁻¹} = ENNReal.ofReal (1 / 2) := by
  have hunif0 : TauCeti.Probability.uniformMeasure 0 1 {(2 : ℝ)⁻¹} = 0 := by
    rw [TauCeti.Probability.uniformMeasure_apply,
      measure_mono_null Set.inter_subset_left (measure_singleton (2 : ℝ)⁻¹), mul_zero]
  rw [mixedAtomUniformMeasure_def, FunLike.coe_add, Pi.add_apply, _root_.smul_apply,
    _root_.smul_apply, smul_eq_mul, smul_eq_mul, hunif0, mul_zero, zero_add,
    Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem (by norm_num),
    Pi.one_apply, mul_one]

/-- `mixedAtomUniformMeasure` assigns nonzero mass to `{1 / 2}`. -/
theorem mixedAtomUniformMeasure_singleton_half_ne_zero :
    mixedAtomUniformMeasure {1 / 2} ≠ 0 := by simp

/-- Because `mixedAtomUniformMeasure {1 / 2} ≠ 0`, `mixedAtomUniformMeasure` is not atomless. -/
theorem not_nullSingletonClass_mixedAtomUniformMeasure :
    ¬ NullSingletonClass mixedAtomUniformMeasure := fun h ↦
  mixedAtomUniformMeasure_singleton_half_ne_zero (@measure_singleton _ _ _ h (1 / 2))

/-- `mixedAtomUniformMeasure` has a finite first moment (`Integrable id`). -/
theorem integrable_id_mixedAtomUniformMeasure : Integrable id mixedAtomUniformMeasure := by
  rw [mixedAtomUniformMeasure_def]
  exact ((TauCeti.Probability.integrable_uniformMeasure
    (Continuous.integrableOn_Ioc continuous_id)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

/-- The topological support of `mixedAtomUniformMeasure` is `[0, 1]`. -/
@[simp, grind =]
theorem support_mixedAtomUniformMeasure :
    Measure.support mixedAtomUniformMeasure = Set.Icc 0 1 := by
  have hunif_eq : TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Set.Ioc 0 1) := by
    ext s hs; simp [TauCeti.Probability.uniformMeasure_apply, Measure.restrict_apply hs]
  have hsmul : ∀ μ : Measure ℝ, (ENNReal.ofReal (1 / 2) • μ).support = μ.support := fun μ ↦ by
    ext x; simp [Measure.mem_support_iff]
  rw [mixedAtomUniformMeasure_def, Measure.support_add, hsmul, hsmul, hunif_eq]
  refine Subset.antisymm (union_subset ?_ ?_) ?_
  · exact Measure.support_restrict_subset.trans
      (inter_subset_left.trans (closure_Ioc (zero_ne_one' ℝ)).le)
  · refine Measure.support_subset_of_isClosed isClosed_Icc ?_
    rw [mem_ae_iff, Measure.dirac_apply' _ isClosed_Icc.measurableSet.compl]
    exact Set.indicator_of_notMem (by norm_num) _
  · have hopen : Set.Ioo (0 : ℝ) 1 ⊆ (volume.restrict (Set.Ioc 0 1)).support := by
      simpa [interior_Ioc, Measure.support_eq_univ] using
        Measure.interior_inter_support (μ := volume) (s := Set.Ioc (0 : ℝ) 1)
    exact (closure_Ioo (zero_ne_one' ℝ)) ▸
      (closure_minimal hopen Measure.isClosed_support).trans subset_union_left

/-- The topological support of `mixedAtomUniformMeasure` is order-connected in `ℝ`. -/
theorem ordConnected_support_mixedAtomUniformMeasure :
    OrdConnected (Measure.support mixedAtomUniformMeasure) := by
  rw [support_mixedAtomUniformMeasure]; exact ordConnected_Icc

/-- The topological support of `mixedAtomUniformMeasure` contains at least two distinct points. -/
theorem nontrivial_support_mixedAtomUniformMeasure :
    (Measure.support mixedAtomUniformMeasure).Nontrivial := by
  rw [support_mixedAtomUniformMeasure]; exact ⟨0, by norm_num, 1, by norm_num, zero_ne_one⟩

end ProbabilityTheory
