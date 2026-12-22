module

public import PaperLib.Probability.ExtremeValue.LocalSubexponential

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Power-Weighted Sufficient Conditions for Local Subexponentiality

Develops power-weighted sufficient conditions for membership in $\mathcal{S}_\delta$ together with
uniform truncated $k$-fold convolution bounds and concrete Pareto witnesses (Asmussen, Foss, and
Korshunov 2003; Denisov, Dieker, and Shneer 2008):
1. **Power-weighted sufficient condition** (`ProbabilityTheory.isLocalSubexponential_of_rpow_mul`):
   if $\mu$ is supported on $(0, \infty)$ with $\mu \in \mathcal{L}_\delta$,
   $g(x) = \mu((x, x + \delta])_{\mathbb{R}} \in \mathcal{AD}$, and
   $x \mapsto x^\alpha g(x) \in \mathcal{S}d \cup \mathcal{OR}$ for some $\alpha > 0$, then
   $\mu \in \mathcal{S}_\delta$.
2. **Truncated $k$-fold jump bound**
   (`ProbabilityTheory.exists_convolutionPower_restrict_Ioi_le`): under the power-weighted
   assumptions plus $\int_0^\infty y^\alpha\,\mu(dy) < \infty$, there exist $B_0, c_0 > 0$ such
   that $(\mu|_{(c, \infty)})^{*k}((z, z + \delta])_{\mathbb{R}} \le
   (B_0 / c^\alpha)^{k - 1} \mu((z, z + \delta])_{\mathbb{R}}$ for all $c \ge c_0$, $k \ge 1$,
   and $z \ge c$.
3. **Pareto witness** (`ProbabilityTheory.isLocalSubexponential_withDensity_pareto_three`): the
   Pareto distribution with density $2 x^{-3} \mathbf{1}_{(1, \infty)}(x)$ belongs to
   $\mathcal{S}_1$.

## Main declarations

- `ProbabilityTheory.isLocalSubexponential_of_rpow_mul`
- `ProbabilityTheory.exists_convolutionPower_restrict_Ioi_le`
- `ProbabilityTheory.isLocalSubexponential_withDensity_pareto_three`

## References

* Hao Wu, Wei Xu, *Uniform Local Asymptotics for Lévy Processes with Subexponential Jumps*,
  arXiv:2608.11637 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology Asymptotics ENNReal MeasureTheory

namespace ProbabilityTheory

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

/-! ### 1. Power-Weighted Sufficient Conditions and Truncated $k$-Fold Jump Bounds -/

private lemma setIntegral_Ioc_max_le_setIntegral_mul {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {δ c_ad x_ad X_sh c b z : ℝ} (hδ : 0 < δ) (hc_ad : 0 < c_ad)
    (had : ∀ u ≥ x_ad, ∀ v ≥ u, c_ad * μ.real (Ioc v (v + δ)) ≤ μ.real (Ioc u (u + δ)))
    (hsh : ∀ u ≥ X_sh, ∀ s ∈ Icc 0 (2 * δ),
      μ.real (Ioc u (u + δ)) ≤ 2 * μ.real (Ioc (u + s) (u + s + δ)))
    (hc : max (6 * δ) (max (2 * x_ad) X_sh) ≤ c) (hcb : c ≤ b) :
    ∫ y in Ioc b (z + δ - c), μ.real (Ioc (max (z - y) c) (max (z - y) c + δ)) ∂μ ≤
      (2 / (δ * c_ad)) *
        ∫ t in Ioc b (z - c / 2),
          μ.real (Ioc (z - t) (z - t + δ)) * μ.real (Ioc t (t + δ)) := by
  let g : ℝ → ℝ := fun u ↦ μ.real (Ioc u (u + δ))
  by_cases hbz : b < z + δ - c
  · have hc_6δ : 6 * δ ≤ c := (le_max_left _ _).trans hc
    have hc_2ad : 2 * x_ad ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
    have hc_sh : X_sh ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
    let K : ℕ := Nat.ceil ((z + δ - c - b) / δ)
    let I : ℕ → Set ℝ := fun j ↦ Ioc (b + (j : ℝ) * δ) (b + ((j : ℝ) + 1) * δ)
    let J : ℕ → Set ℝ := fun j ↦ Ioc (b + ((j : ℝ) + 1) * δ) (b + ((j : ℝ) + 2) * δ)
    have hgm_int := integrable_measureReal_Ioc_max μ z c δ
    have hprod_int := integrableOn_measureReal_Ioc_mul μ b (z - c / 2) z δ
    have hcover : Ioc b (z + δ - c) ⊆ ⋃ j ∈ Finset.range K, Ioc b (z + δ - c) ∩ I j := fun y hy ↦ by
      let j : ℕ := Nat.floor ((y - b) / δ)
      have hnn : 0 ≤ (y - b) / δ := div_nonneg (by linarith [hy.1]) hδ.le
      by_cases hy_eq : y = b + (j : ℝ) * δ
      · have hj_pos : 0 < j := by
          by_contra hj0
          simp [Nat.le_zero.mp (not_lt.mp hj0)] at hy_eq; linarith [hy.1]
        have hj1_lt : j - 1 < K := by
          have hj_le : (j : ℝ) ≤ (z + δ - c - b) / δ :=
            (le_div_iff₀ hδ).mpr (by linarith [hy.2, hy_eq])
          exact Nat.lt_ceil.mpr (by rw [Nat.cast_sub hj_pos, Nat.cast_one]; linarith)
        refine mem_biUnion (Finset.mem_range.mpr hj1_lt) ⟨hy, ?_, ?_⟩
        · rw [Nat.cast_sub hj_pos, Nat.cast_one]; linarith
        · rw [Nat.cast_sub hj_pos, Nat.cast_one, sub_add_cancel]; linarith
      · have hfl : (j : ℝ) < (y - b) / δ :=
          lt_of_le_of_ne (Nat.floor_le hnn) fun heq ↦ hy_eq (by
            have h1 := congrArg (· * δ) heq
            rw [div_mul_cancel₀ _ hδ.ne'] at h1; linarith)
        have hj_lt : j < K := Nat.lt_ceil.mpr
          (hfl.trans_le ((div_le_div_iff_of_pos_right hδ).mpr (by linarith [hy.2])))
        refine mem_biUnion (Finset.mem_range.mpr hj_lt) ⟨hy, ?_, ?_⟩
        · linarith [(lt_div_iff₀ hδ).mp hfl]
        · linarith [(div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one ((y - b) / δ))]
    have hdisj_I : Set.Pairwise (↑(Finset.range K) : Set ℕ)
        (Disjoint on fun j ↦ Ioc b (z + δ - c) ∩ I j) := fun i _ j _ hij ↦
      disjoint_left.mpr fun y hyi hyj ↦ hij <| by
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · have hle : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
          linarith [hyi.2.2, hyj.2.1, mul_le_mul_of_nonneg_right hle hδ.le]
        · rfl
        · have hle : (j : ℝ) + 1 ≤ i := by exact_mod_cast hgt
          linarith [hyj.2.2, hyi.2.1, mul_le_mul_of_nonneg_right hle hδ.le]
    have hdisj_J : Set.Pairwise (↑(Finset.range K) : Set ℕ) (Disjoint on J) := fun i _ j _ hij ↦
      disjoint_left.mpr fun t hti htj ↦ hij <| by
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · have hle : (i : ℝ) + 2 ≤ (j : ℝ) + 1 := by
            have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
            linarith
          linarith [hti.2, htj.1, mul_le_mul_of_nonneg_right hle hδ.le]
        · rfl
        · have hle : (j : ℝ) + 2 ≤ (i : ℝ) + 1 := by
            have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hgt
            linarith
          linarith [htj.2, hti.1, mul_le_mul_of_nonneg_right hle hδ.le]
    have hJ_sub : ∀ j ∈ Finset.range K, J j ⊆ Ioc b (z - c / 2) := fun j hj t ht ↦ by
      have hbj : b + (j : ℝ) * δ < z + δ - c := by
        linarith [(lt_div_iff₀ hδ).mp (Nat.lt_ceil.mp (Finset.mem_range.mp hj))]
      exact ⟨by linarith [ht.1, mul_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1) hδ.le],
        by linarith [ht.2, hbj, hc_6δ]⟩
    have hstep_j : ∀ j ∈ Finset.range K,
        ∫ y in Ioc b (z + δ - c) ∩ I j, g (max (z - y) c) ∂μ ≤
          (2 / (δ * c_ad)) * ∫ t in J j, g (z - t) * g t := fun j hj ↦ by
      let A := ∫ y in Ioc b (z + δ - c) ∩ I j, g (max (z - y) c) ∂μ
      have hA_le : ∀ t ∈ J j, A ≤ (2 / c_ad) * (g (z - t) * g t) := fun t ht ↦ by
        have ht_in := hJ_sub j hj ht
        have hpt_y : ∀ y ∈ Ioc b (z + δ - c) ∩ I j,
            g (max (z - y) c) ≤ c_ad⁻¹ * g (z - t) := fun y hy ↦
          (le_inv_mul_iff₀ hc_ad).mpr
            (had (z - t) (by linarith [ht_in.2, hc_2ad]) _
              ((by linarith [lt_of_le_of_lt hy.2.2 ht.1] : z - t ≤ z - y).trans (le_max_left _ _)))
        have hgj_le : μ.real (Ioc b (z + δ - c) ∩ I j) ≤ 2 * g t := by
          have h1 : μ.real (Ioc b (z + δ - c) ∩ I j) ≤ g (b + (j : ℝ) * δ) := by
            have heq : I j = Ioc (b + (j : ℝ) * δ) (b + (j : ℝ) * δ + δ) := by
              dsimp only [I]; ring_nf
            rw [heq]; exact measureReal_mono inter_subset_right
          have h2 : g (b + (j : ℝ) * δ) ≤ 2 * g t := by
            have hs := hsh (b + (j : ℝ) * δ)
              (by linarith [hc_sh, hcb, mul_nonneg (Nat.cast_nonneg j) hδ.le])
              (t - (b + (j : ℝ) * δ)) ⟨by linarith [ht.1], by linarith [ht.2]⟩
            simpa only [add_sub_cancel] using hs
          exact h1.trans h2
        calc A
            ≤ ∫ _y in Ioc b (z + δ - c) ∩ I j, c_ad⁻¹ * g (z - t) ∂μ :=
              setIntegral_mono_on hgm_int.integrableOn
                (integrableOn_const (hs := measure_ne_top μ _))
                (measurableSet_Ioc.inter measurableSet_Ioc) hpt_y
          _ = c_ad⁻¹ * g (z - t) * μ.real (Ioc b (z + δ - c) ∩ I j) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ c_ad⁻¹ * g (z - t) * (2 * g t) :=
              mul_le_mul_of_nonneg_left hgj_le
                (mul_nonneg (inv_nonneg.mpr hc_ad.le) measureReal_nonneg)
          _ = (2 / c_ad) * (g (z - t) * g t) := by ring
      have hint_J : δ * A ≤ (2 / c_ad) * ∫ t in J j, g (z - t) * g t := by
        have h1 : ∫ _t in J j, A = δ * A := by
          rw [setIntegral_const, smul_eq_mul]
          dsimp only [J, Measure.real]
          rw [Real.volume_Ioc, show b + ((j : ℝ) + 2) * δ - (b + ((j : ℝ) + 1) * δ) = δ by ring,
            ENNReal.toReal_ofReal hδ.le]
        rw [← h1, ← integral_const_mul]
        exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          ((hprod_int.mono_set (hJ_sub j hj)).const_mul _) measurableSet_Ioc hA_le
      calc A ≤ ((2 / c_ad) * ∫ t in J j, g (z - t) * g t) / δ := (le_div_iff₀' hδ).mpr hint_J
        _ = (2 / (δ * c_ad)) * ∫ t in J j, g (z - t) * g t := by ring
    have heq_cov : ⋃ j ∈ Finset.range K, (Ioc b (z + δ - c) ∩ I j) = Ioc b (z + δ - c) :=
      Subset.antisymm (iUnion₂_subset fun _ _ ↦ inter_subset_left) hcover
    have hsum_I : ∫ y in Ioc b (z + δ - c), g (max (z - y) c) ∂μ =
        ∑ j ∈ Finset.range K, ∫ y in Ioc b (z + δ - c) ∩ I j, g (max (z - y) c) ∂μ := by
      conv_lhs => rw [← heq_cov]
      exact integral_biUnion_finset (Finset.range K)
        (fun _ _ ↦ measurableSet_Ioc.inter measurableSet_Ioc) hdisj_I
        (fun _ _ ↦ hgm_int.integrableOn)
    have hsum_J : ∫ t in (⋃ j ∈ Finset.range K, J j), g (z - t) * g t =
        ∑ j ∈ Finset.range K, ∫ t in J j, g (z - t) * g t :=
      integral_biUnion_finset (Finset.range K) (fun _ _ ↦ measurableSet_Ioc) hdisj_J
        (fun j hj ↦ hprod_int.mono_set (hJ_sub j hj))
    calc ∫ y in Ioc b (z + δ - c), g (max (z - y) c) ∂μ
        = ∑ j ∈ Finset.range K, ∫ y in Ioc b (z + δ - c) ∩ I j, g (max (z - y) c) ∂μ := hsum_I
      _ ≤ ∑ j ∈ Finset.range K, (2 / (δ * c_ad)) * ∫ t in J j, g (z - t) * g t :=
          Finset.sum_le_sum hstep_j
      _ = (2 / (δ * c_ad)) * ∫ t in (⋃ j ∈ Finset.range K, J j), g (z - t) * g t := by
          rw [← Finset.mul_sum, hsum_J]
      _ ≤ (2 / (δ * c_ad)) * ∫ t in Ioc b (z - c / 2), g (z - t) * g t :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hprod_int
              (Eventually.of_forall fun _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg)
              (Eventually.of_forall (iUnion₂_subset hJ_sub))) (by positivity)
  · rw [Ioc_eq_empty hbz, setIntegral_empty]
    exact mul_nonneg (by positivity)
      (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
        mul_nonneg measureReal_nonneg measureReal_nonneg)

private lemma setIntegral_Ioc_mul_le_rpow_conv {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {δ α c z : ℝ} (hα : 0 < α) (hc : 0 < c) (hz : 0 < z) :
    ∫ t in Ioc c (z - c / 2), μ.real (Ioc (z - t) (z - t + δ)) * μ.real (Ioc t (t + δ)) ≤
      (4 / c) ^ α * (z ^ α)⁻¹ *
        ∫ t in (0 : ℝ)..z,
          ((z - t) ^ α * μ.real (Ioc (z - t) (z - t + δ))) * (t ^ α * μ.real (Ioc t (t + δ))) := by
  let g : ℝ → ℝ := fun u ↦ μ.real (Ioc u (u + δ))
  let f : ℝ → ℝ := fun u ↦ u ^ α * g u
  have hg_meas : Measurable g := measurable_measureReal_Ioc μ δ
  have hf_meas : Measurable f := (measurable_id.pow_const α).mul hg_meas
  have hsub : Ioc c (z - c / 2) ⊆ Ioc 0 z := fun t ht ↦ ⟨hc.trans ht.1, by linarith [ht.2]⟩
  have hfconv_int : IntegrableOn (fun t ↦ f (z - t) * f t) (Ioc 0 z) volume := by
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (z ^ α) * (z ^ α))).mono'
      ((hf_meas.comp (measurable_const.sub measurable_id)).mul hf_meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hf1 : 0 ≤ f (z - t) :=
      mul_nonneg (Real.rpow_nonneg (by linarith [ht.2]) α) measureReal_nonneg
    have hf2 : 0 ≤ f t := mul_nonneg (Real.rpow_nonneg ht.1.le α) measureReal_nonneg
    rw [Real.norm_of_nonneg (mul_nonneg hf1 hf2)]
    have hb1 : f (z - t) ≤ z ^ α :=
      (mul_le_of_le_one_right (Real.rpow_nonneg (by linarith [ht.2]) α)
        (prob_real_le_one μ _)).trans
        (Real.rpow_le_rpow (by linarith [ht.2]) (by linarith [ht.1]) hα.le)
    have hb2 : f t ≤ z ^ α :=
      (mul_le_of_le_one_right (Real.rpow_nonneg ht.1.le α) (prob_real_le_one μ _)).trans
        (Real.rpow_le_rpow ht.1.le ht.2 hα.le)
    exact mul_le_mul hb1 hb2 hf2 (by positivity)
  rw [intervalIntegral.integral_of_le hz.le, ← integral_const_mul]
  calc ∫ t in Ioc c (z - c / 2), g (z - t) * g t
      ≤ ∫ t in Ioc c (z - c / 2), (4 / c) ^ α * (z ^ α)⁻¹ * (f (z - t) * f t) := by
        refine setIntegral_mono_on (integrableOn_measureReal_Ioc_mul μ c (z - c / 2) z δ)
          ((hfconv_int.mono_set hsub).const_mul _) measurableSet_Ioc fun t ht ↦ ?_
        have ht_pos : 0 < t := hc.trans ht.1
        have hzt_pos : 0 < z - t := by linarith [ht.2]
        have hconc : (c / 4) * z ≤ (z - t) * t := by
          rcases le_total t (z / 2) with hth | hth <;> nlinarith [ht.1, ht.2]
        have heq_f : f (z - t) * f t = ((z - t) * t) ^ α * (g (z - t) * g t) := by
          dsimp only [f]; rw [Real.mul_rpow hzt_pos.le ht_pos.le]; ring
        have h4c : (4 / c) ^ α * (z ^ α)⁻¹ = (((c / 4) * z) ^ α)⁻¹ := by
          rw [Real.mul_rpow (by positivity) hz.le, mul_inv,
            ← Real.inv_rpow (by positivity : (0 : ℝ) ≤ c / 4), inv_div]
        rw [heq_f, h4c, ← mul_assoc]
        exact le_mul_of_one_le_left (mul_nonneg measureReal_nonneg measureReal_nonneg)
          ((one_le_inv_mul₀ (by positivity)).mpr (Real.rpow_le_rpow (by positivity) hconc hα.le))
    _ ≤ ∫ t in Ioc 0 z, (4 / c) ^ α * (z ^ α)⁻¹ * (f (z - t) * f t) := by
        refine setIntegral_mono_set (hfconv_int.const_mul _) ?_ (Eventually.of_forall hsub)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact mul_nonneg (by positivity)
          (mul_nonneg
            (mul_nonneg (Real.rpow_nonneg (by linarith [ht.2]) α) measureReal_nonneg)
            (mul_nonneg (Real.rpow_nonneg ht.1.le α) measureReal_nonneg))

private lemma setIntegral_Ioc_measureReal_Ioc_le {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a z δ : ℝ} (hδ : 0 < δ) :
    ∫ u in Ioc a z, μ.real (Ioc u (u + δ)) ≤ δ * μ.real (Ioi a) := by
  by_cases haz : a < z
  · have hmeas_enn : Measurable (fun u : ℝ ↦ μ (Ioc u (u + δ))) := by
      have heq : (fun u : ℝ ↦ μ (Ioc u (u + δ))) =
          fun u : ℝ ↦ ENNReal.ofReal (μ.real (Ioc u (u + δ))) := by
        ext u; exact (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
      rw [heq]; exact ENNReal.measurable_ofReal.comp (measurable_measureReal_Ioc μ δ)
    have hto : ∫ u in Ioc a z, μ.real (Ioc u (u + δ)) =
        (∫⁻ u in Ioc a z, μ (Ioc u (u + δ))).toReal :=
      integral_toReal hmeas_enn.aemeasurable (Eventually.of_forall fun _ ↦ measure_lt_top μ _)
    have hlint : ∫⁻ u in Ioc a z, μ (Ioc u (u + δ)) ≤ ENNReal.ofReal δ * μ (Ioi a) := by
      have hexp : ∀ u : ℝ, μ (Ioc u (u + δ)) =
          ∫⁻ w, (Ioc u (u + δ)).indicator (1 : ℝ → ℝ≥0∞) w ∂μ := fun u ↦
        (lintegral_indicator_one measurableSet_Ioc).symm
      simp_rw [hexp]
      have hmeas2 : Measurable (fun p : ℝ × ℝ ↦
          (Ioc p.1 (p.1 + δ)).indicator (1 : ℝ → ℝ≥0∞) p.2) := by
        have heq : (fun p : ℝ × ℝ ↦ (Ioc p.1 (p.1 + δ)).indicator (1 : ℝ → ℝ≥0∞) p.2) =
            {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 ≤ p.1 + δ}.indicator 1 := by
          ext ⟨u, w⟩; by_cases h : u < w ∧ w ≤ u + δ
          · rw [indicator_of_mem h, indicator_of_mem h]; rfl
          · rw [indicator_of_notMem h, indicator_of_notMem h]
        rw [heq]
        exact measurable_one.indicator ((measurableSet_lt measurable_fst measurable_snd).inter
          (measurableSet_le measurable_snd (measurable_fst.add_const δ)))
      rw [lintegral_lintegral_swap hmeas2.aemeasurable]
      calc ∫⁻ w, ∫⁻ u in Ioc a z, (Ioc u (u + δ)).indicator (1 : ℝ → ℝ≥0∞) w ∂volume ∂μ
          ≤ ∫⁻ w, (Ioi a).indicator (fun _ ↦ ENNReal.ofReal δ) w ∂μ := by
            refine lintegral_mono fun w ↦ ?_
            by_cases hwa : a < w
            · rw [indicator_of_mem hwa]
              calc ∫⁻ u in Ioc a z, (Ioc u (u + δ)).indicator (1 : ℝ → ℝ≥0∞) w
                  ≤ ∫⁻ u, (Ico (w - δ) w).indicator (1 : ℝ → ℝ≥0∞) u := by
                    rw [← lintegral_indicator measurableSet_Ioc]
                    refine lintegral_mono fun u ↦ ?_
                    by_cases hu : u ∈ Ioc a z
                    · rw [indicator_of_mem hu]
                      by_cases h2 : w ∈ Ioc u (u + δ)
                      · rw [indicator_of_mem h2,
                          indicator_of_mem (show u ∈ Ico (w - δ) w from ⟨by linarith [h2.2], h2.1⟩)]
                        rfl
                      · rw [indicator_of_notMem h2]; positivity
                    · rw [indicator_of_notMem hu]; positivity
                _ = ∫⁻ u, (Ico (w - δ) w).indicator 1 u := rfl
                _ = ENNReal.ofReal δ := by
                    rw [lintegral_indicator_one measurableSet_Ico, Real.volume_Ico, sub_sub_cancel]
            · rw [indicator_of_notMem hwa]
              have hzero : ∫⁻ u in Ioc a z,
                  (Ioc u (u + δ)).indicator (1 : ℝ → ℝ≥0∞) w = 0 := by
                have hmw : Measurable
                    (fun u : ℝ ↦ (Ioc u (u + δ)).indicator (1 : ℝ → ℝ≥0∞) w) :=
                  hmeas2.comp (measurable_id.prodMk measurable_const)
                refine (lintegral_eq_zero_iff' hmw.aemeasurable).mpr ?_
                exact (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦
                  indicator_of_notMem (fun (h1 : w ∈ Ioc u (u + δ)) ↦ hwa (hu.1.trans h1.1)) _
              exact hzero.le
        _ = ENNReal.ofReal δ * μ (Ioi a) := by
            rw [lintegral_indicator measurableSet_Ioi, setLIntegral_const]
    rw [hto]
    calc (∫⁻ u in Ioc a z, μ (Ioc u (u + δ))).toReal
        ≤ (ENNReal.ofReal δ * μ (Ioi a)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)) hlint
      _ = δ * μ.real (Ioi a) := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le]; rfl
  · rw [Ioc_eq_empty haz, setIntegral_empty]
    exact mul_nonneg hδ.le measureReal_nonneg

private lemma exists_shift_two_mul_of_isLocalLongTailed {μ : Measure ℝ} {δ : ℝ}
    (hllt : IsLocalLongTailed μ δ) :
    ∃ X_sh : ℝ, ∀ u ≥ X_sh, ∀ s ∈ Icc 0 (2 * δ),
      μ.real (Ioc u (u + δ)) ≤ 2 * μ.real (Ioc (u + s) (u + s + δ)) := by
  obtain ⟨X_sh, hX_sh⟩ := eventually_atTop.mp <|
    Metric.tendstoUniformlyOn_iff.mp
      (hllt.tendstoUniformlyOn_shift_Icc 0 (2 * δ)) (1 / 2) (by norm_num)
  refine ⟨X_sh, fun u hu s hs ↦ ?_⟩
  by_cases hgu : μ.real (Ioc u (u + δ)) = 0
  · rw [hgu]; positivity
  · have hgu_pos : 0 < μ.real (Ioc u (u + δ)) := lt_of_le_of_ne measureReal_nonneg (Ne.symm hgu)
    have h1 := hX_sh u hu s hs
    rw [Real.dist_eq] at h1
    linarith [(lt_div_iff₀ hgu_pos).mp (by linarith [(abs_lt.mp h1).2] :
      1 / 2 < μ.real (Ioc (u + s) (u + s + δ)) / μ.real (Ioc u (u + δ)))]

private lemma setIntegral_Ioc_max_le_rpow_sd {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {δ α c_ad x_ad X_sh c z : ℝ} (hδ : 0 < δ) (hc_ad : 0 < c_ad) (hα : 0 < α)
    (had : ∀ u ≥ x_ad, ∀ v ≥ u, c_ad * μ.real (Ioc v (v + δ)) ≤ μ.real (Ioc u (u + δ)))
    (hsh : ∀ u ≥ X_sh, ∀ s ∈ Icc 0 (2 * δ),
      μ.real (Ioc u (u + δ)) ≤ 2 * μ.real (Ioc (u + s) (u + s + δ)))
    (hc : max (6 * δ) (max (2 * x_ad) X_sh) ≤ c) (hc_pos : 0 < c) (hz_pos : 0 < z)
    {I_tot : ℝ} (hconv_le : ∫ t in (0 : ℝ)..z,
      ((z - t) ^ α * μ.real (Ioc (z - t) (z - t + δ))) * (t ^ α * μ.real (Ioc t (t + δ))) ≤
      I_tot * (z ^ α * μ.real (Ioc z (z + δ)))) :
    ∫ y in Ioc c (z + δ - c), μ.real (Ioc (max (z - y) c) (max (z - y) c + δ)) ∂μ ≤
      (2 / (δ * c_ad)) * (4 ^ α * I_tot) / c ^ α * μ.real (Ioc z (z + δ)) := by
  have h1 := setIntegral_Ioc_max_le_setIntegral_mul hδ hc_ad had hsh hc le_rfl (z := z)
  have h2 := setIntegral_Ioc_mul_le_rpow_conv (μ := μ) (δ := δ) hα hc_pos hz_pos
  calc ∫ y in Ioc c (z + δ - c), μ.real (Ioc (max (z - y) c) (max (z - y) c + δ)) ∂μ
      ≤ (2 / (δ * c_ad)) * ((4 / c) ^ α * (z ^ α)⁻¹ *
          (I_tot * (z ^ α * μ.real (Ioc z (z + δ))))) :=
        h1.trans (mul_le_mul_of_nonneg_left
          (h2.trans (mul_le_mul_of_nonneg_left hconv_le (by positivity))) (by positivity))
    _ = (2 / (δ * c_ad)) * (4 ^ α * I_tot) / c ^ α * μ.real (Ioc z (z + δ)) := by
        rw [Real.div_rpow (by norm_num) hc_pos.le]
        field_simp [(Real.rpow_pos_of_pos hz_pos α).ne', (Real.rpow_pos_of_pos hc_pos α).ne']

/-- **Power-weighted sufficient condition for $\mathcal{S}_\delta$** (Denisov, Dieker, and Shneer
2008): if $\mu$ is a probability measure concentrated on $(0, \infty)$ with $\mu \in
\mathcal{L}_\delta$, $g(x) = \mu((x, x + \delta])_{\mathbb{R}} \in \mathcal{AD}$, and there exists
$\alpha > 0$ such that $x \mapsto x^\alpha g(x)$ belongs to either $\mathcal{S}d$ or
$\mathcal{OR}$, then $\mu \in \mathcal{S}_\delta$. -/
theorem isLocalSubexponential_of_rpow_mul {μ : Measure ℝ} [IsProbabilityMeasure μ] {δ α : ℝ}
    (hsupp : μ (Iic 0) = 0) (hllt : IsLocalLongTailed μ δ)
    (had : Asymptotics.IsAlmostDecreasing (fun x ↦ μ.real (Ioc x (x + δ))))
    (hα : 0 < α)
    (hclass : Asymptotics.IsSubexponentialDensity (fun x ↦ x ^ α * μ.real (Ioc x (x + δ))) ∨
      Asymptotics.IsORegularlyVarying (fun x ↦ x ^ α * μ.real (Ioc x (x + δ)))) :
    IsLocalSubexponential μ δ := by
  rw [isLocalSubexponential_iff]
  refine ⟨inferInstance, hsupp, hllt, ?_⟩
  let g : ℝ → ℝ := fun u ↦ μ.real (Ioc u (u + δ))
  let f : ℝ → ℝ := fun u ↦ u ^ α * g u
  have hg_meas : Measurable g := measurable_measureReal_Ioc μ δ
  have hδ : 0 < δ := hllt.pos
  obtain ⟨c_ad, hc_ad, x_ad, _, h_ad⟩ := had.2
  obtain ⟨X_sh, hsh⟩ := exists_shift_two_mul_of_isLocalLongTailed hllt
  have hmid_small : ∀ ε > 0, ∃ M_mid > δ, ∀ M ≥ M_mid, ∀ᶠ x in atTop,
      ∫ y in Ioc M ((x + δ) / 2), g (x - y) ∂μ ≤ ε * g x := fun ε hε ↦ by
    rcases hclass with hsd | hor
    · let I_tot : ℝ := 2 * (∫ u in Ioi (0 : ℝ), f u) + 1
      have hItot_pos : 0 < I_tot := by linarith [hsd.setIntegral_pos]
      let K_c : ℝ := (2 / (δ * c_ad)) * (4 ^ α * I_tot)
      have hKc_pos : 0 < K_c := by positivity
      let M_mid : ℝ := max (δ + 1)
        (max ((K_c / ε) ^ (1 / α) + 1) (max (6 * δ) (max (2 * x_ad) X_sh)))
      refine ⟨M_mid, lt_of_lt_of_le (by linarith) (le_max_left _ _), fun M hM ↦ ?_⟩
      have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) ((le_max_left _ _).trans hM)
      have hM_c : max (6 * δ) (max (2 * x_ad) X_sh) ≤ M :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hM
      have hfactor : K_c / M ^ α ≤ ε := by
        have h1 : (K_c / ε) ^ (1 / α) < M := by
          linarith [((le_max_left _ _).trans (le_max_right _ _)).trans hM]
        have h2 : K_c / ε ≤ M ^ α := by
          have := Real.rpow_le_rpow (by positivity) h1.le hα.le
          rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one] at this
        exact (div_le_iff₀ (Real.rpow_pos_of_pos hM_pos α)).mpr
          (by linarith [(div_le_iff₀' hε).mp h2])
      filter_upwards [eventually_gt_atTop (3 * M + δ), hllt.eventually_measureReal_pos,
        hsd.2.2.2.1.eventually (Iio_mem_nhds (lt_add_one (2 * ∫ u in Ioi (0 : ℝ), f u)))]
        with x hx hgx hconv
      have hx_pos : 0 < x := by linarith
      have hstep1 : ∫ y in Ioc M ((x + δ) / 2), g (x - y) ∂μ ≤
          ∫ y in Ioc M (x + δ - M), g (max (x - y) M) ∂μ :=
        (setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ by
          rw [max_eq_left (by linarith [hy.2])]).le.trans
          (setIntegral_mono_set (integrable_measureReal_Ioc_max μ x M δ).integrableOn
            (Eventually.of_forall fun _ ↦ measureReal_nonneg)
            (Eventually.of_forall (Ioc_subset_Ioc_right (by linarith))))
      have hsd_b := setIntegral_Ioc_max_le_rpow_sd hδ hc_ad hα h_ad hsh hM_c hM_pos hx_pos
        (((div_lt_iff₀ (mul_pos (Real.rpow_pos_of_pos hx_pos α) hgx)).mp hconv).le)
      exact hstep1.trans (hsd_b.trans (mul_le_mul_of_nonneg_right hfactor hgx.le))
    · obtain ⟨C₃, hC₃, x₃, _, hub⟩ :=
        had.exists_upper_bound_Icc_of_rpow_mul_isORegularlyVarying hor
          (θ := 1 / 3) (by norm_num) (by norm_num)
      obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp (tendsto_measureReal_Ioi_zero μ)
        (ε / C₃) (by positivity)
      refine ⟨max (δ + 1) M₀, lt_of_lt_of_le (by linarith) (le_max_left _ _), fun M hM ↦ ?_⟩
      have hμ_M : μ.real (Ioi M) < ε / C₃ := by
        have hm := hM₀ M ((le_max_right _ _).trans hM)
        simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hm
      filter_upwards [eventually_ge_atTop (max x₃ (3 * δ)), hllt.eventually_measureReal_pos]
        with x hx hgx
      calc ∫ y in Ioc M ((x + δ) / 2), g (x - y) ∂μ
          ≤ ∫ _y in Ioc M ((x + δ) / 2), C₃ * g x ∂μ := by
            refine setIntegral_mono_on (integrable_measureReal_Ioc_sub μ μ x δ).integrableOn
              (integrableOn_const (hs := measure_ne_top μ _)) measurableSet_Ioc fun y hy ↦ ?_
            have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) ((le_max_left _ _).trans hM)
            exact hub x ((le_max_left _ _).trans hx) (x - y)
              ⟨by linarith [hy.2, (le_max_right x₃ (3 * δ)).trans hx], by linarith [hy.1, hM_pos]⟩
        _ = C₃ * g x * μ.real (Ioc M ((x + δ) / 2)) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ C₃ * g x * μ.real (Ioi M) :=
            mul_le_mul_of_nonneg_left (measureReal_mono Ioc_subset_Ioi_self) (by positivity)
        _ ≤ ε * g x := by nlinarith [(lt_div_iff₀' hC₃).mp hμ_M]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M_mid, hM_mid, hmid_ev⟩ := hmid_small (ε / 6) (by positivity)
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp (tendsto_measureReal_Ioi_zero μ)
    (ε / 6) (by positivity)
  let M : ℝ := max M_mid M₁
  have hM_pos : 0 < M := hδ.trans (hM_mid.trans_le (le_max_left _ _))
  have hμ_M : μ.real (Ioi M) < ε / 6 := by
    have hm := hM₁ M (le_max_right _ _)
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hm
  have hμ_Ioc := measureReal_Ioc_zero_add_Ioi μ hsupp hM_pos.le
  have ht_lo := tendsto_setIntegral_Ioc_div (ν := μ) hllt hg_meas
    (fun _ ↦ by rw [abs_of_nonneg measureReal_nonneg]; exact prob_real_le_one μ _)
    (tendsto_const_nhds.congr' (hllt.eventually_measureReal_pos.mono
      fun _ hu ↦ (div_self hu.ne').symm)) hM_pos
  have ht_hi := tendsto_setIntegral_Ioc_div (ν := μ) hllt hg_meas
    (fun _ ↦ by rw [abs_of_nonneg measureReal_nonneg]; exact prob_real_le_one μ _)
    (tendsto_const_nhds.congr' (hllt.eventually_measureReal_pos.mono
      fun _ hu ↦ (div_self hu.ne').symm)) (add_pos hM_pos hδ)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp <|
    (eventually_gt_atTop (2 * M + δ)).and <|
    hllt.eventually_measureReal_pos.and <|
    (hmid_ev M (le_max_left _ _)).and <|
    (eventually_atTop.mpr (Metric.tendsto_atTop.mp ht_lo (ε / 6) (by positivity))).and <|
    (eventually_atTop.mpr (Metric.tendsto_atTop.mp ht_hi (ε / 6) (by positivity)))
  refine ⟨X₀, fun x hx ↦ ?_⟩
  obtain ⟨hx2M, hgx, hmid_x, hlo, hhi⟩ := hX₀ x hx
  have hg_int := integrable_measureReal_Ioc_sub μ μ x δ
  have hconv2 : (μ.convolutionPower 2).real (Ioc x (x + δ)) =
      (∫ y in Ioc 0 M, g (x - y) ∂μ) +
        ((∫ y in Ioc M (x - M), g (x - y) ∂μ) + ∫ y in Ioc (x - M) (x + δ), g (x - y) ∂μ) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, μ.convolutionPower_succ, μ.convolutionPower_one]
    exact setIntegral_Ioc_split_three hsupp hsupp hM_pos.le (by linarith) (by linarith)
  obtain ⟨h3_lo, h3_hi⟩ := setIntegral_Ioc_upper_tail_bounds μ μ hsupp M x δ
  have hsymm_mid : ∫ y in Ioc M (x - M), g (x - y) ∂μ ≤
      2 * ∫ y in Ioc M ((x + δ) / 2), g (x - y) ∂μ := by
    have hd : Disjoint (Ioc M ((x + δ) / 2)) (Ioc ((x + δ) / 2) (x - M)) :=
      disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
    rw [← Ioc_union_Ioc_eq_Ioc (by linarith : M ≤ (x + δ) / 2) (by linarith),
      setIntegral_union hd measurableSet_Ioc hg_int.integrableOn hg_int.integrableOn]
    have hupper_half : ∫ y in Ioc ((x + δ) / 2) (x - M), g (x - y) ∂μ ≤
        ∫ z in Ioc M ((x + δ) / 2), g (x - z) ∂μ := by
      rw [← prod_real_rect_Ioc_sum_snd, ← prod_real_rect_Ioc_sum]
      exact measureReal_mono fun ⟨z, y⟩ ⟨hy, hsum⟩ ↦
        ⟨⟨by linarith [hy.2, hsum.1], by linarith [hy.1, hsum.2]⟩, hsum⟩
    linarith
  have hmid_nn : 0 ≤ ∫ y in Ioc M (x - M), g (x - y) ∂μ :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ measureReal_nonneg
  have h1_lo : (μ.real (Ioc 0 M) - ε / 6) * g x < ∫ y in Ioc 0 M, g (x - y) ∂μ := by
    rw [Real.dist_eq, one_mul] at hlo; exact (lt_div_iff₀ hgx).mp (by linarith [(abs_lt.mp hlo).1])
  have h1_hi : ∫ y in Ioc 0 M, g (x - y) ∂μ < (1 + ε / 6) * g x := by
    rw [Real.dist_eq, one_mul] at hlo
    have hle1 := prob_real_le_one μ (Ioc 0 M)
    exact (div_lt_iff₀ hgx).mp (by linarith [(abs_lt.mp hlo).2])
  have h2_hi : ∫ z in Ioc 0 (M + δ), g (x - z) ∂μ < (1 + ε / 6) * g x := by
    rw [Real.dist_eq, one_mul] at hhi
    have hle1 := prob_real_le_one μ (Ioc 0 (M + δ))
    exact (div_lt_iff₀ hgx).mp (by linarith [(abs_lt.mp hhi).2])
  have htail_eq : 1 - μ.real (Ioc 0 M) < ε / 6 := by rw [hμ_Ioc]; exact hμ_M
  have hlb : (2 - ε) * g x < (μ.convolutionPower 2).real (Ioc x (x + δ)) := by
    nlinarith [hconv2, hmid_nn, h3_lo]
  have hub : (μ.convolutionPower 2).real (Ioc x (x + δ)) < (2 + ε) * g x := by
    linarith [hconv2, h3_hi, hsymm_mid, hmid_x]
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith [(lt_div_iff₀ hgx).mpr hlb],
    by linarith [(div_lt_iff₀ hgx).mpr hub]⟩

/-- **Truncated $k$-fold jump bound** (Denisov, Dieker, and Shneer 2008, Lemmas 6.1–6.2):
under the power-weighted conditions of `isLocalSubexponential_of_rpow_mul` together with a finite
$\alpha$-th moment on $(0, \infty)$, there exist $B_0 > 0$ and $c_0 > 0$ such that for all
$c \ge c_0$, all $k \ge 1$, and all $z \ge c$,
$(\mu|_{(c, \infty)})^{*k}((z, z + \delta])_{\mathbb{R}} \le (B_0 / c^\alpha)^{k - 1}
\mu((z, z + \delta])_{\mathbb{R}}$. -/
theorem exists_convolutionPower_restrict_Ioi_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {δ α : ℝ}
    (hllt : IsLocalLongTailed μ δ)
    (had : Asymptotics.IsAlmostDecreasing (fun x ↦ μ.real (Ioc x (x + δ))))
    (hα : 0 < α) (hmom : IntegrableOn (fun y : ℝ ↦ y ^ α) (Ioi 0) μ)
    (hclass : Asymptotics.IsSubexponentialDensity (fun x ↦ x ^ α * μ.real (Ioc x (x + δ))) ∨
      Asymptotics.IsORegularlyVarying (fun x ↦ x ^ α * μ.real (Ioc x (x + δ)))) :
    ∃ B₀ > 0, ∃ c₀ > 0, ∀ c ≥ c₀, ∀ k ≥ 1, ∀ z ≥ c,
      ((μ.restrict (Ioi c)).convolutionPower k).real (Ioc z (z + δ)) ≤
        (B₀ / c ^ α) ^ (k - 1) * μ.real (Ioc z (z + δ)) := by
  let g : ℝ → ℝ := fun u ↦ μ.real (Ioc u (u + δ))
  let f : ℝ → ℝ := fun u ↦ u ^ α * g u
  have hg_meas : Measurable g := measurable_measureReal_Ioc μ δ
  have hδ : 0 < δ := hllt.pos
  obtain ⟨c_ad, hc_ad, x_ad, _, h_ad⟩ := had.2
  obtain ⟨X_sh, hsh⟩ := exists_shift_two_mul_of_isLocalLongTailed hllt
  have hkern : ∃ B₀ > 0, ∃ c₀ > 0, ∀ c ≥ c₀, ∀ z ≥ c,
      ∫ y in Ioc c (z + δ - c), g (max (z - y) c) ∂μ ≤ (B₀ / c ^ α) * g z := by
    rcases hclass with hsd | hor
    · let I_tot : ℝ := 2 * (∫ u in Ioi (0 : ℝ), f u) + 1
      have hItot_pos : 0 < I_tot := by linarith [hsd.setIntegral_pos]
      obtain ⟨X_sd, hX_sd⟩ := eventually_atTop.mp <|
        (hsd.2.2.2.1.eventually (Iio_mem_nhds (lt_add_one (2 * ∫ u in Ioi (0 : ℝ), f u)))).and
          hllt.eventually_measureReal_pos
      let c₀ : ℝ := max 1 (max X_sd (max (6 * δ) (max (2 * x_ad) X_sh)))
      let B₀ : ℝ := (2 / (δ * c_ad)) * (4 ^ α * I_tot)
      refine ⟨B₀, by positivity, c₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
        fun c hc z hz ↦ ?_⟩
      have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hc)
      have hz_pos : 0 < z := hc_pos.trans_le hz
      have hzc : max (6 * δ) (max (2 * x_ad) X_sh) ≤ c :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hc
      obtain ⟨hconv, hgz⟩ :=
        hX_sd z (((le_max_left _ _).trans (le_max_right _ _)).trans (hc.trans hz))
      exact setIntegral_Ioc_max_le_rpow_sd hδ hc_ad hα h_ad hsh hzc hc_pos hz_pos
        (((div_lt_iff₀ (mul_pos (Real.rpow_pos_of_pos hz_pos α) hgz)).mp hconv).le)
    · obtain ⟨C₃, hC₃, x₃, _, hub⟩ :=
        had.exists_upper_bound_Icc_of_rpow_mul_isORegularlyVarying hor
          (θ := 1 / 3) (by norm_num) (by norm_num)
      let μ_α : ℝ := ∫ y in Ioi (0 : ℝ), y ^ α ∂μ
      have hμα_nn : 0 ≤ μ_α :=
        setIntegral_nonneg measurableSet_Ioi fun y hy ↦ Real.rpow_nonneg hy.le α
      have hmarkov : ∀ r > 0, μ.real (Ioi r) ≤ μ_α / r ^ α := fun r hr ↦ by
        have hle : r ^ α * μ.real (Ioi r) ≤ ∫ y in Ioi r, y ^ α ∂μ := by
          calc r ^ α * μ.real (Ioi r)
              = ∫ _y in Ioi r, r ^ α ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
            _ ≤ ∫ y in Ioi r, y ^ α ∂μ :=
                setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _))
                  (hmom.mono_set (Ioi_subset_Ioi hr.le)) measurableSet_Ioi
                  fun y hy ↦ Real.rpow_le_rpow hr.le hy.le hα.le
        have hmono : ∫ y in Ioi r, y ^ α ∂μ ≤ μ_α :=
          setIntegral_mono_set hmom
            ((ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ Real.rpow_nonneg hy.le α)
            (Eventually.of_forall (Ioi_subset_Ioi hr.le))
        exact (le_div_iff₀' (Real.rpow_pos_of_pos hr α)).mpr (hle.trans hmono)
      let c₀ : ℝ := max 1 (max x₃ (max (6 * δ) (max (2 * x_ad) X_sh)))
      let B₀ : ℝ := C₃ * (μ_α + 1) * (1 + (2 / c_ad) * 2 ^ α)
      refine ⟨B₀, by positivity, c₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
        fun c hc z hz ↦ ?_⟩
      have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hc)
      have hc_6δ : 6 * δ ≤ c :=
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hc
      have hzc : max (6 * δ) (max (2 * x_ad) X_sh) ≤ c :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hc
      have hz_x₃ : x₃ ≤ z := ((le_max_left _ _).trans (le_max_right _ _)).trans (hc.trans hz)
      by_cases hzc2 : z + δ - c ≤ c
      · rw [Ioc_eq_empty (not_lt.mpr hzc2), setIntegral_empty]; positivity
      · push Not at hzc2
        have hgm_int := integrable_measureReal_Ioc_max μ z c δ
        let b : ℝ := max c (z / 2)
        have hcb : c ≤ b := le_max_left _ _
        have hbz : b ≤ z + δ - c := max_le hzc2.le (by linarith)
        have hd_cb : Disjoint (Ioc c b) (Ioc b (z + δ - c)) :=
          disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
        have hsplit : ∫ y in Ioc c (z + δ - c), g (max (z - y) c) ∂μ =
            (∫ y in Ioc c b, g (max (z - y) c) ∂μ) +
              ∫ y in Ioc b (z + δ - c), g (max (z - y) c) ∂μ := by
          rw [← Ioc_union_Ioc_eq_Ioc hcb hbz,
            setIntegral_union hd_cb measurableSet_Ioc hgm_int.integrableOn hgm_int.integrableOn]
        have hI1 : ∫ y in Ioc c b, g (max (z - y) c) ∂μ ≤ C₃ * (μ_α / c ^ α) * g z := by
          have hpt : ∀ y ∈ Ioc c b, g (max (z - y) c) ≤ C₃ * g z := fun y hy ↦ by
            have hy_half : y ≤ z / 2 := by
              by_cases hcz : c ≤ z / 2
              · simpa only [b, max_eq_right hcz] using hy.2
              · exfalso; linarith [hy.1, hy.2, max_eq_left (le_of_not_ge hcz)]
            exact hub z hz_x₃ (max (z - y) c)
              ⟨by linarith [le_max_left (z - y) c], max_le (by linarith [hy.1]) hz⟩
          calc ∫ y in Ioc c b, g (max (z - y) c) ∂μ
              ≤ ∫ _y in Ioc c b, C₃ * g z ∂μ :=
                setIntegral_mono_on hgm_int.integrableOn
                  (integrableOn_const (hs := measure_ne_top μ _)) measurableSet_Ioc hpt
            _ = C₃ * g z * μ.real (Ioc c b) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
            _ ≤ C₃ * g z * μ.real (Ioi c) :=
                mul_le_mul_of_nonneg_left (measureReal_mono Ioc_subset_Ioi_self) (by positivity)
            _ ≤ C₃ * g z * (μ_α / c ^ α) :=
                mul_le_mul_of_nonneg_left (hmarkov c hc_pos) (by positivity)
            _ = C₃ * (μ_α / c ^ α) * g z := by ring
        have hI2 : ∫ y in Ioc b (z + δ - c), g (max (z - y) c) ∂μ ≤
            (2 / c_ad) * C₃ * 2 ^ α * (μ_α / c ^ α) * g z := by
          have htiling := setIntegral_Ioc_max_le_setIntegral_mul hδ hc_ad h_ad hsh hzc hcb (z := z)
          have hsub_u : ∫ t in Ioc b (z - c / 2), g (z - t) * g t ≤
              C₃ * g z * ∫ u in Ioc (c / 2) z, g u := by
            have hpt : ∀ t ∈ Ioc b (z - c / 2), g (z - t) * g t ≤ (C₃ * g z) * g (z - t) :=
              fun t ht ↦ by
                have hgt : g t ≤ C₃ * g z := hub z hz_x₃ t
                  ⟨by linarith [ht.1, le_max_right c (z / 2)], by linarith [ht.2]⟩
                rw [mul_comm (C₃ * g z)]; exact mul_le_mul_of_nonneg_left hgt measureReal_nonneg
            have hsub_z : ∫ t in Ioc b (z - c / 2), g (z - t) ≤ ∫ u in Ioc (c / 2) z, g u := by
              by_cases hble : b ≤ z - c / 2
              · have hchg : ∫ t in Ioc b (z - c / 2), g (z - t) =
                    ∫ u in Ioc (c / 2) (z - b), g u := by
                  rw [← intervalIntegral.integral_of_le hble,
                    intervalIntegral.integral_comp_sub_left g z,
                    show z - (z - c / 2) = c / 2 by ring,
                    intervalIntegral.integral_of_le (by linarith)]
                rw [hchg]
                exact setIntegral_mono_set
                  ((integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mono'
                    hg_meas.aestronglyMeasurable
                    (Eventually.of_forall fun _ ↦ by
                      rw [Real.norm_of_nonneg measureReal_nonneg]; exact prob_real_le_one μ _))
                  (Eventually.of_forall fun _ ↦ measureReal_nonneg)
                  (Eventually.of_forall fun u (hu : u ∈ Ioc (c / 2) (z - b)) ↦
                    ⟨hu.1, by linarith [hu.2, hc_pos, hcb]⟩)
              · rw [Ioc_eq_empty (by linarith), setIntegral_empty]
                exact setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ measureReal_nonneg
            have hg_sub_int : IntegrableOn (fun t ↦ g (z - t)) (Ioc b (z - c / 2)) volume :=
              (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mono'
                (hg_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
                (Eventually.of_forall fun t ↦ by
                  change ‖g (z - t)‖ ≤ 1
                  rw [Real.norm_of_nonneg measureReal_nonneg]; exact prob_real_le_one μ _)
            calc ∫ t in Ioc b (z - c / 2), g (z - t) * g t
                ≤ ∫ t in Ioc b (z - c / 2), (C₃ * g z) * g (z - t) :=
                  setIntegral_mono_on (integrableOn_measureReal_Ioc_mul μ b (z - c / 2) z δ)
                    (hg_sub_int.const_mul _) measurableSet_Ioc hpt
              _ = (C₃ * g z) * ∫ t in Ioc b (z - c / 2), g (z - t) := integral_const_mul _ _
              _ ≤ (C₃ * g z) * ∫ u in Ioc (c / 2) z, g u :=
                  mul_le_mul_of_nonneg_left hsub_z (by positivity)
          have hvol_u : ∫ u in Ioc (c / 2) z, g u ≤ δ * (2 ^ α * (μ_α / c ^ α)) := by
            calc ∫ u in Ioc (c / 2) z, g u
                ≤ δ * μ.real (Ioi (c / 2)) := setIntegral_Ioc_measureReal_Ioc_le hδ
              _ ≤ δ * (μ_α / (c / 2) ^ α) :=
                  mul_le_mul_of_nonneg_left (hmarkov (c / 2) (half_pos hc_pos)) hδ.le
              _ = δ * (2 ^ α * (μ_α / c ^ α)) := by
                  rw [Real.div_rpow hc_pos.le (by norm_num)]
                  field_simp [(Real.rpow_pos_of_pos hc_pos α).ne',
                    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) α).ne']
          calc ∫ y in Ioc b (z + δ - c), g (max (z - y) c) ∂μ
              ≤ (2 / (δ * c_ad)) * (C₃ * g z * (δ * (2 ^ α * (μ_α / c ^ α)))) :=
                htiling.trans (mul_le_mul_of_nonneg_left
                  (hsub_u.trans (mul_le_mul_of_nonneg_left hvol_u (by positivity))) (by positivity))
            _ = (2 / c_ad) * C₃ * 2 ^ α * (μ_α / c ^ α) * g z := by
                field_simp [hδ.ne', hc_ad.ne']
        have hsum_le : C₃ * (μ_α / c ^ α) * g z +
            (2 / c_ad) * C₃ * 2 ^ α * (μ_α / c ^ α) * g z ≤ (B₀ / c ^ α) * g z := by
          have heq : C₃ * (μ_α / c ^ α) * g z +
              (2 / c_ad) * C₃ * 2 ^ α * (μ_α / c ^ α) * g z =
              (C₃ * μ_α * (1 + (2 / c_ad) * 2 ^ α) / c ^ α) * g z := by ring
          rw [heq]; dsimp only [B₀]
          have h1 : C₃ * μ_α * (1 + (2 / c_ad) * 2 ^ α) ≤
              C₃ * (μ_α + 1) * (1 + (2 / c_ad) * 2 ^ α) := by
            have : 0 ≤ C₃ * (1 + (2 / c_ad) * 2 ^ α) := by positivity
            nlinarith
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right h1 (Real.rpow_nonneg hc_pos.le α)) measureReal_nonneg
        rw [hsplit]; linarith
  obtain ⟨B₀, hB₀, c₀, hc₀, hkern⟩ := hkern
  refine ⟨B₀, hB₀, c₀, hc₀, fun c hc k hk ↦ ?_⟩
  have hc_pos : 0 < c := hc₀.trans_le hc
  let μc : Measure ℝ := μ.restrict (Ioi c)
  have hμc_Iic : μc (Iic c) = 0 := by
    rw [Measure.restrict_apply measurableSet_Iic, show Iic c ∩ Ioi c = ∅ by ext x; simp,
      measure_empty]
  induction k, hk using Nat.le_induction with
  | base =>
    intro z hz
    rw [Nat.sub_self, pow_zero, one_mul, μc.convolutionPower_one]
    have hsub : Ioc z (z + δ) ⊆ Ioi c := fun x hx ↦ lt_of_le_of_lt hz hx.1
    rw [Measure.real, Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr hsub]; rfl
  | succ k hk ih =>
    intro z hz
    have hνc_Iic : (μc.convolutionPower k) (Iic c) = 0 :=
      convolutionPower_measure_Iic_eq_zero hc_pos.le hμc_Iic hk
    have hpow_rw : ((μc.convolutionPower (k + 1)).real (Ioc z (z + δ))) =
        ∫ y in Ioi c, (μc.convolutionPower k).real (Ioc (z - y) (z - y + δ)) ∂μ := by
      rw [μc.convolutionPower_succ, conv_measureReal_Ioc_eq_integral]
    have hzero_hi : ∀ y ∈ Ioi c, z + δ - c ≤ y →
        (μc.convolutionPower k).real (Ioc (z - y) (z - y + δ)) = 0 := fun y _ hy ↦ by
      have hsub : Ioc (z - y) (z - y + δ) ⊆ Iic c := fun w hw ↦ mem_Iic.mpr (by linarith [hw.2])
      exact le_antisymm
        ((measureReal_mono hsub).trans (by simp [Measure.real, hνc_Iic])) measureReal_nonneg
    have hstep_y : ∀ y ∈ Ioc c (z + δ - c),
        (μc.convolutionPower k).real (Ioc (z - y) (z - y + δ)) ≤
          (B₀ / c ^ α) ^ (k - 1) * g (max (z - y) c) := fun y _ ↦ by
      have hsub : Ioc (z - y) (z - y + δ) \ Ioc (max (z - y) c) (max (z - y) c + δ) ⊆ Iic c := by
        intro w hw; by_contra hwc
        have hwc' : c < w := lt_of_not_ge (fun h ↦ hwc (mem_Iic.mpr h))
        exact hw.2 ⟨max_lt hw.1.1 hwc', by linarith [hw.1.2, le_max_left (z - y) c]⟩
      have hmono : (μc.convolutionPower k).real (Ioc (z - y) (z - y + δ)) ≤
          (μc.convolutionPower k).real (Ioc (max (z - y) c) (max (z - y) c + δ)) :=
        ENNReal.toReal_mono (measure_ne_top _ _) <|
          (measure_mono fun w hw ↦ by
            by_cases h2 : w ∈ Ioc (max (z - y) c) (max (z - y) c + δ)
            · exact Or.inl h2
            · exact Or.inr (hsub ⟨hw, h2⟩)).trans
            ((measure_union_le _ _).trans_eq (by rw [hνc_Iic, add_zero]))
      exact hmono.trans (ih (max (z - y) c) (le_max_right _ _))
    have hsplit_ioi : ∫ y in Ioi c, (μc.convolutionPower k).real (Ioc (z - y) (z - y + δ)) ∂μ =
        ∫ y in Ioc c (z + δ - c), (μc.convolutionPower k).real (Ioc (z - y) (z - y + δ)) ∂μ := by
      by_cases hzc2 : c < z + δ - c
      · have hu : Ioi c = Ioc c (z + δ - c) ∪ Ioi (z + δ - c) := by
          ext y; simp only [mem_Ioi, mem_union, mem_Ioc]
          exact ⟨fun h1 ↦ (le_or_gt y (z + δ - c)).imp (fun h2 ↦ ⟨h1, h2⟩) id,
            fun h1 ↦ h1.elim (fun h2 ↦ h2.1) (fun h2 ↦ hzc2.trans h2)⟩
        have hd : Disjoint (Ioc c (z + δ - c)) (Ioi (z + δ - c)) :=
          disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 (mem_Ioi.mp h2)
        have hint := integrable_measureReal_Ioc_sub (μc.convolutionPower k) μ z δ
        rw [hu, setIntegral_union hd measurableSet_Ioi hint.integrableOn hint.integrableOn,
          setIntegral_eq_zero_of_forall_eq_zero fun y (hy : y ∈ Ioi (z + δ - c)) ↦
            hzero_hi y (hzc2.trans (mem_Ioi.mp hy)) (mem_Ioi.mp hy).le, add_zero]
      · rw [Ioc_eq_empty hzc2, setIntegral_empty]
        exact setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦
          hzero_hi y hy ((not_lt.mp hzc2).trans hy.le)
    have hpow_eq : (B₀ / c ^ α) ^ (k + 1 - 1) = (B₀ / c ^ α) ^ (k - 1) * (B₀ / c ^ α) := by
      rw [Nat.add_sub_cancel, ← pow_succ, Nat.sub_add_cancel hk]
    rw [hpow_rw, hsplit_ioi, hpow_eq]
    calc ∫ y in Ioc c (z + δ - c), (μc.convolutionPower k).real (Ioc (z - y) (z - y + δ)) ∂μ
        ≤ ∫ y in Ioc c (z + δ - c), (B₀ / c ^ α) ^ (k - 1) * g (max (z - y) c) ∂μ :=
          setIntegral_mono_on
            (integrable_measureReal_Ioc_sub (μc.convolutionPower k) μ z δ).integrableOn
            ((integrable_measureReal_Ioc_max μ z c δ).const_mul _).integrableOn
            measurableSet_Ioc hstep_y
      _ = (B₀ / c ^ α) ^ (k - 1) * ∫ y in Ioc c (z + δ - c), g (max (z - y) c) ∂μ :=
          integral_const_mul _ _
      _ ≤ (B₀ / c ^ α) ^ (k - 1) * ((B₀ / c ^ α) * g z) :=
          mul_le_mul_of_nonneg_left (hkern c hc z hz) (by positivity)
      _ = (B₀ / c ^ α) ^ (k - 1) * (B₀ / c ^ α) * g z := by ring

/-! ### 2. Concrete Pareto Witness for Power-Weighted $\mathcal{S}_1$ -/

/-- Positive witness for `IsLocalSubexponential`: the Pareto probability measure with Lebesgue
density $2 x^{-3} \mathbf{1}_{(1, \infty)}(x)$ belongs to $\mathcal{S}_1$. -/
theorem isLocalSubexponential_withDensity_pareto_three :
    IsLocalSubexponential
      (volume.withDensity (fun x : ℝ ↦ if 1 < x then ENNReal.ofReal (2 * x ^ (-3 : ℝ)) else 0))
      1 := by
  let ρ : ℝ → ℝ≥0∞ := fun x ↦ if 1 < x then ENNReal.ofReal (2 * x ^ (-3 : ℝ)) else 0
  let μ : Measure ℝ := volume.withDensity ρ
  have hρ_meas : Measurable ρ :=
    Measurable.ite measurableSet_Ioi
      (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const (-3 : ℝ))))
      measurable_const
  have hint_pareto : ∀ a b : ℝ, 1 ≤ a → a ≤ b →
      ∫ x in a..b, (2 * x ^ (-3 : ℝ)) = a ^ (-2 : ℝ) - b ^ (-2 : ℝ) := fun a b ha hab ↦ by
    have hderiv : ∀ x ∈ uIcc a b, HasDerivAt (fun u : ℝ ↦ -u ^ (-2 : ℝ)) (2 * x ^ (-3 : ℝ)) x := by
      intro x hx; rw [uIcc_of_le hab] at hx
      have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one (ha.trans hx.1)
      exact ((Real.hasDerivAt_rpow_const (p := (-2 : ℝ)) (Or.inl hxpos.ne')).neg).congr_deriv
        (by norm_num)
    have hcont : ContinuousOn (fun x : ℝ ↦ 2 * x ^ (-3 : ℝ)) (uIcc a b) :=
      continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ by
        rw [uIcc_of_le hab] at hx
        exact Or.inl (lt_of_lt_of_le zero_lt_one (ha.trans hx.1)).ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]; ring
  have hint_on : IntegrableOn (fun x : ℝ ↦ 2 * x ^ (-3 : ℝ)) (Ioi 1) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one).const_mul 2
  have hIoi_eq : ∫ x in Ioi (1 : ℝ), (2 * x ^ (-3 : ℝ)) = 1 := by
    have hlim : Tendsto (fun b : ℝ ↦ ∫ x in (1 : ℝ)..b, (2 * x ^ (-3 : ℝ))) atTop (𝓝 1) := by
      have ht : Tendsto (fun b : ℝ ↦ (1 : ℝ) ^ (-2 : ℝ) - b ^ (-2 : ℝ)) atTop (𝓝 (1 - 0)) := by
        simpa only [Real.one_rpow] using
          tendsto_const_nhds.sub (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2))
      rw [sub_zero] at ht
      exact ht.congr'
        ((eventually_ge_atTop (1 : ℝ)).mono fun b hb ↦ (hint_pareto 1 b le_rfl hb).symm)
    exact tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 1 hint_on tendsto_id) hlim
  have hμ_univ : μ univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have heq : ∫⁻ x, ρ x = ∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (2 * x ^ (-3 : ℝ)) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      exact lintegral_congr fun x ↦ by by_cases hx : 1 < x <;> simp [ρ, hx]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint_on
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦
        mul_nonneg zero_le_two (Real.rpow_nonneg (zero_le_one.trans (mem_Ioi.mp hx).le) _)),
      hIoi_eq, ENNReal.ofReal_one]
  have : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have hsupp : μ (Iic 0) = 0 := by
    rw [withDensity_apply _ measurableSet_Iic]
    exact (lintegral_eq_zero_iff' hρ_meas.aemeasurable).mpr <|
      (ae_restrict_mem measurableSet_Iic).mono fun x hx ↦
        ite_eq_right_iff.mpr fun hlt ↦ by linarith [mem_Iic.mp hx]
  have hg_eq : ∀ x ≥ (1 : ℝ), μ.real (Ioc x (x + 1)) = x ^ (-2 : ℝ) - (x + 1) ^ (-2 : ℝ) := by
    intro x hx
    rw [Measure.real, withDensity_apply _ measurableSet_Ioc]
    have hcongr : ∫⁻ t in Ioc x (x + 1), ρ t =
        ∫⁻ t in Ioc x (x + 1), ENNReal.ofReal (2 * t ^ (-3 : ℝ)) :=
      setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦
        ite_eq_left_iff.mpr fun hne ↦ absurd (lt_of_le_of_lt hx ht.1) hne
    have hint_loc : IntegrableOn (fun t : ℝ ↦ 2 * t ^ (-3 : ℝ)) (Ioc x (x + 1)) volume :=
      IntegrableOn.mono_set hint_on fun t ht ↦ lt_of_le_of_lt hx ht.1
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_loc
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by
        have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one (hx.trans ht.1.le)
        positivity),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun t ht ↦ by
        have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one (hx.trans ht.1.le)
        positivity),
      ← intervalIntegral.integral_of_le (by linarith : x ≤ x + 1)]
    exact hint_pareto x (x + 1) hx (by linarith)
  have hg_equiv : (fun x : ℝ ↦ μ.real (Ioc x (x + 1))) ~[atTop] (fun x : ℝ ↦ 2 * x ^ (-3 : ℝ)) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; positivity)]
    have heq : (fun x : ℝ ↦ μ.real (Ioc x (x + 1)) / (2 * x ^ (-3 : ℝ))) =ᶠ[atTop]
        fun x : ℝ ↦ (1 + (1 / 2 : ℝ) * x⁻¹) / (1 + x⁻¹) ^ 2 := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
      have hx1 : 0 < x + 1 := by linarith
      rw [hg_eq x hx, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hx0.le, Real.rpow_neg hx1.le, Real.rpow_natCast, Real.rpow_natCast,
        show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le, Real.rpow_natCast]
      field_simp [hx0.ne', hx1.ne']; ring
    refine Tendsto.congr' heq.symm ?_
    have h0 : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hdiv : Tendsto (fun x : ℝ ↦ (1 + (1 / 2 : ℝ) * x⁻¹) / (1 + x⁻¹) ^ 2) atTop
        (𝓝 ((1 + (1 / 2 : ℝ) * 0) / (1 + 0) ^ 2)) :=
      (tendsto_const_nhds.add (h0.const_mul (1 / 2 : ℝ))).div
        ((tendsto_const_nhds.add h0).pow 2) (by norm_num)
    simpa using hdiv
  have hllt : IsLocalLongTailed μ 1 := by
    rw [isLocalLongTailed_iff]
    refine ⟨zero_lt_one, (eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ?_, fun y ↦ ?_⟩
    · rw [hg_eq x hx]
      exact sub_pos.mpr (Real.rpow_lt_rpow_of_neg (lt_of_lt_of_le zero_lt_one hx)
        (by linarith) (by norm_num))
    · have hbase : Tendsto (fun x : ℝ ↦ (2 * (x + y) ^ (-3 : ℝ)) / (2 * x ^ (-3 : ℝ)))
          atTop (𝓝 1) := by
        have heq : (fun x : ℝ ↦ (2 * (x + y) ^ (-3 : ℝ)) / (2 * x ^ (-3 : ℝ))) =ᶠ[atTop]
            fun x : ℝ ↦ ((1 + y * x⁻¹) ^ 3)⁻¹ := by
          filter_upwards [eventually_gt_atTop (max 0 (-y))] with x hx
          have hx0 : 0 < x := lt_of_le_of_lt (le_max_left _ _) hx
          have hxy : 0 < x + y := by linarith [lt_of_le_of_lt (le_max_right _ _) hx]
          rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
            Real.rpow_neg hxy.le, Real.rpow_natCast, Real.rpow_natCast]
          have hrw : 1 + y * x⁻¹ = (x + y) / x := by field_simp [hx0.ne']
          rw [hrw]; field_simp [hx0.ne', hxy.ne']
        refine Tendsto.congr' heq.symm ?_
        have h1 : Tendsto (fun x : ℝ ↦ ((1 + y * x⁻¹) ^ 3)⁻¹) atTop (𝓝 (((1 + y * 0) ^ 3)⁻¹)) :=
          ((tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul y)).pow 3).inv₀
            (by norm_num)
        simpa using h1
      have hratio : (fun x : ℝ ↦ μ.real (Ioc (x + y) (x + y + 1)) / μ.real (Ioc x (x + 1))) ~[atTop]
          (fun x : ℝ ↦ (2 * (x + y) ^ (-3 : ℝ)) / (2 * x ^ (-3 : ℝ))) :=
        (hg_equiv.comp_tendsto (tendsto_id.atTop_add tendsto_const_nhds)).div hg_equiv
      exact ((Asymptotics.isEquivalent_iff_tendsto_one (by
        filter_upwards [eventually_gt_atTop (max 0 (-y))] with x hx
        have hx0 : 0 < x := lt_of_le_of_lt (le_max_left _ _) hx
        have hxy : 0 < x + y := by linarith [lt_of_le_of_lt (le_max_right _ _) hx]
        positivity)).mp hratio |>.mul hbase |>.congr' (by
          filter_upwards [eventually_gt_atTop (max 0 (-y))] with x hx
          have hx0 : 0 < x := lt_of_le_of_lt (le_max_left _ _) hx
          have hxy : 0 < x + y := by linarith [lt_of_le_of_lt (le_max_right _ _) hx]
          have hne : (2 * (x + y) ^ (-3 : ℝ)) / (2 * x ^ (-3 : ℝ)) ≠ 0 := by positivity
          exact div_mul_cancel₀ _ hne)) |> fun h1 ↦ by simpa only [mul_one] using h1
  have had : Asymptotics.IsAlmostDecreasing (fun x ↦ μ.real (Ioc x (x + 1))) := by
    have hmax : (fun x : ℝ ↦ 2 * x ^ (-3 : ℝ)) ~[atTop] (fun x : ℝ ↦ 2 * (max x 1) ^ (-3 : ℝ)) :=
      EventuallyEq.isEquivalent <|
        (eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ by dsimp only; rw [max_eq_left hx]
    exact ((Asymptotics.isAlmostDecreasing_max_rpow_neg (by norm_num : (0 : ℝ) < 3)).const_mul
      (by norm_num : (0 : ℝ) < 2)).of_isEquivalent (fun _ _ ↦ measureReal_nonneg)
      (hg_equiv.trans hmax)
  have hor :
      Asymptotics.IsORegularlyVarying (fun x : ℝ ↦ x ^ (1 : ℝ) * μ.real (Ioc x (x + 1))) := by
    have heq : (fun x : ℝ ↦ x ^ (1 : ℝ) * μ.real (Ioc x (x + 1))) ~[atTop]
        (fun x : ℝ ↦ 2 * x ^ (-2 : ℝ)) := by
      have h1 : (fun x : ℝ ↦ x ^ (1 : ℝ) * μ.real (Ioc x (x + 1))) ~[atTop]
          (fun x : ℝ ↦ x ^ (1 : ℝ) * (2 * x ^ (-3 : ℝ))) :=
        Asymptotics.IsEquivalent.refl.mul hg_equiv
      refine h1.trans (EventuallyEq.isEquivalent ?_)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [mul_left_comm, ← Real.rpow_add hx]; norm_num
    exact ((Asymptotics.isORegularlyVarying_rpow (-2)).mul
      (Asymptotics.isSlowlyVarying_const (by norm_num : (0 : ℝ) < 2)).isORegularlyVarying).congr
        (Eventually.of_forall fun x ↦ by ring) |>.of_isEquivalent heq
  exact isLocalSubexponential_of_rpow_mul hsupp hllt had one_pos (Or.inr hor)

end ProbabilityTheory
