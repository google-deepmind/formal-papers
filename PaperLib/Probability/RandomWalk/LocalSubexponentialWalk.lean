module

public import PaperLib.Probability.ExtremeValue.LocalSubexponentialPower
public import PaperLib.Probability.Martingale.VonBahrEsseen

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Uniform Local Large-Deviation Asymptotics for Centered Random Walks

Develops uniform local large-deviation asymptotics in the linear region $x \ge \theta n$ for
centered random walks on $\mathbb{R}$ with finite $\alpha$-th moment ($\alpha \in (1, 2]$)
under standard Lean axioms (Denisov, Dieker, and Shneer 2008, Corollary 2.1):

- **Uniform local large-deviation theorem**
  (`ProbabilityTheory.tendsto_convolutionPower_div_of_centered_rpow_moment`): if $\mu$ is a
  centered probability measure on $\mathbb{R}$ with $\int |y|^\alpha\,\mu(dy) < \infty$ for some
  $\alpha \in (1, 2]$, $\mu \in \mathcal{L}_\delta$, $g(x) = \mu((x, x + \delta])_{\mathbb{R}}
  \in \mathcal{AD}$, $x \mapsto x^\alpha g(x) \in \mathcal{S}d \cup \mathcal{OR}$, and $g$ is
  locally insensitive at scale $x^{1/\alpha}$, then
  $\sup_{x \ge \theta n} |(\mu^{*n})((x, x + \delta])_{\mathbb{R}} /
  (n \mu((x, x + \delta])_{\mathbb{R}}) - 1| \to 0$ as $n \to \infty$ for every $\theta > 0$.

## Main declarations

- `ProbabilityTheory.tendsto_convolutionPower_div_of_centered_rpow_moment`

## References

* Hao Wu, Wei Xu, *Uniform Local Asymptotics for Lévy Processes with Subexponential Jumps*,
  arXiv:2608.11637 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Asymptotics
open scoped ENNReal NNReal Topology Asymptotics MeasureTheory

namespace ProbabilityTheory

/-! ### 1. Measure, Convolution, and Binomial Decomposition Helpers -/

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

private lemma integrable_measureReal_Ioc_sub (ν ρ : Measure ℝ)
    [IsFiniteMeasure ν] [IsFiniteMeasure ρ] (x δ : ℝ) :
    Integrable (fun y : ℝ ↦ ν.real (Ioc (x - y) (x - y + δ))) ρ :=
  (integrable_const (ν.real univ)).mono'
    ((measurable_measureReal_Ioc ν δ).comp (measurable_const.sub measurable_id)
      |>.aestronglyMeasurable)
    (.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_mono (subset_univ _))

private lemma conv_measureReal_Ioc_eq_integral (ν ρ : Measure ℝ)
    [IsFiniteMeasure ν] [IsFiniteMeasure ρ] (x δ : ℝ) :
    (ν ∗ ρ).real (Ioc x (x + δ)) = ∫ y, ν.real (Ioc (x - y) (x - y + δ)) ∂ρ := by
  have hmeas_enn : Measurable (fun y : ℝ ↦ ν (Ioc (x - y) (x - y + δ))) := by
    have heq : (fun y : ℝ ↦ ν (Ioc (x - y) (x - y + δ))) =
        fun y : ℝ ↦ ENNReal.ofReal (ν.real (Ioc (x - y) (x - y + δ))) := by
      ext y; exact (ENNReal.ofReal_toReal (measure_ne_top ν _)).symm
    rw [heq]
    exact ENNReal.measurable_ofReal.comp
      ((measurable_measureReal_Ioc ν δ).comp (measurable_const.sub measurable_id))
  have hlint : (ν ∗ ρ) (Ioc x (x + δ)) = ∫⁻ y, ν (Ioc (x - y) (x - y + δ)) ∂ρ := by
    have hmu : AEMeasurable
        (Function.uncurry fun z y : ℝ ↦ (Ioc x (x + δ)).indicator (1 : ℝ → ℝ≥0∞) (z + y))
        (ν.prod ρ) :=
      ((measurable_one.indicator measurableSet_Ioc).comp measurable_add).aemeasurable
    rw [← lintegral_indicator_one measurableSet_Ioc,
      Measure.lintegral_conv (measurable_one.indicator measurableSet_Ioc)]
    change (∫⁻ z, ∫⁻ y, (Ioc x (x + δ)).indicator (1 : ℝ → ℝ≥0∞) (z + y) ∂ρ ∂ν) = _
    rw [lintegral_lintegral_swap hmu]
    refine lintegral_congr fun y ↦ ?_
    have hpre : (fun z : ℝ ↦ (Ioc x (x + δ)).indicator (1 : ℝ → ℝ≥0∞) (z + y)) =
        (Ioc (x - y) (x - y + δ)).indicator 1 := by
      ext z; by_cases hz : z + y ∈ Ioc x (x + δ)
      · rw [indicator_of_mem hz, indicator_of_mem (show z ∈ Ioc (x - y) (x - y + δ) from
          ⟨by linarith [hz.1], by linarith [hz.2]⟩)]; rfl
      · rw [indicator_of_notMem hz, indicator_of_notMem
          (fun (h : z ∈ Ioc (x - y) (x - y + δ)) ↦ hz ⟨by linarith [h.1], by linarith [h.2]⟩)]
    rw [hpre, lintegral_indicator_one measurableSet_Ioc]
  rw [Measure.real, hlint,
    ← integral_toReal hmeas_enn.aemeasurable (.of_forall fun _ ↦ measure_lt_top ν _)]
  rfl

private lemma isFiniteMeasure_natCast_smul (c : ℕ) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    IsFiniteMeasure ((c : ℝ≥0∞) • ν) :=
  ⟨by rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (ENNReal.natCast_ne_top c).lt_top (measure_lt_top ν univ)⟩

private lemma isFiniteMeasure_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Measure ℝ)
    [∀ i, IsFiniteMeasure (f i)] : IsFiniteMeasure (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; infer_instance
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact ⟨by simp only [FunLike.coe_add, Pi.add_apply, ENNReal.add_lt_top]
              exact ⟨measure_lt_top (f a) univ, measure_lt_top _ univ⟩⟩

private lemma conv_sum_left {ι : Type*} (s : Finset ι) (f : ι → Measure ℝ) (ν : Measure ℝ)
    [∀ i, IsFiniteMeasure (f i)] [IsFiniteMeasure ν] :
    (∑ i ∈ s, f i) ∗ ν = ∑ i ∈ s, (f i ∗ ν) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have := isFiniteMeasure_finset_sum t f
    rw [Finset.sum_insert ha, Measure.add_conv, Finset.sum_insert ha, ih]

private lemma finset_sum_measureReal_apply {ι : Type*} (s : Finset ι) (f : ι → Measure ℝ)
    [∀ i, IsFiniteMeasure (f i)] (t : Set ℝ) :
    (∑ i ∈ s, f i).real t = ∑ i ∈ s, (f i).real t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Measure.real]
  | @insert a u ha ih =>
    have := isFiniteMeasure_finset_sum u f
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.real, FunLike.coe_add, Pi.add_apply,
      ENNReal.toReal_add (measure_ne_top (f a) t) (measure_ne_top _ t), ← ih]; rfl

private lemma convolutionPower_add_eq_sum (ν₁ ν₂ : Measure ℝ)
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] (n : ℕ) :
    (ν₁ + ν₂).convolutionPower n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ≥0∞) • (ν₁.convolutionPower (n - k) ∗ ν₂.convolutionPower k) := by
  induction n with
  | zero => simp [Measure.convolutionPower_zero]
  | succ n ih =>
    have hfin : ∀ k, IsFiniteMeasure
        ((n.choose k : ℝ≥0∞) • (ν₁.convolutionPower (n - k) ∗ ν₂.convolutionPower k)) :=
      fun k ↦ isFiniteMeasure_natCast_smul (n.choose k) _
    rw [Measure.convolutionPower_succ, ih, Measure.conv_add, conv_sum_left _ _ ν₁,
      conv_sum_left _ _ ν₂]
    let g₁ : ℕ → Measure ℝ := fun k ↦
      (n.choose k : ℝ≥0∞) • (ν₁.convolutionPower (n + 1 - k) ∗ ν₂.convolutionPower k)
    let g₂ : ℕ → Measure ℝ := fun k ↦
      (n.choose k : ℝ≥0∞) • (ν₁.convolutionPower (n - k) ∗ ν₂.convolutionPower (k + 1))
    let g₃ : ℕ → Measure ℝ := fun k ↦
      ((n + 1).choose k : ℝ≥0∞) • (ν₁.convolutionPower (n + 1 - k) ∗ ν₂.convolutionPower k)
    have h1 : (∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ≥0∞) • (ν₁.convolutionPower (n - k) ∗ ν₂.convolutionPower k)) ∗ ν₁) =
        ∑ k ∈ Finset.range (n + 1), g₁ k := Finset.sum_congr rfl fun k hk ↦ by
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp only [g₁]
      rw [Measure.conv_smul_left, Measure.conv_assoc, Measure.conv_comm (ν₂.convolutionPower k) ν₁,
        ← Measure.conv_assoc, ← Measure.convolutionPower_succ,
        show n - k + 1 = n + 1 - k by omega]
    have h2 : (∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ≥0∞) • (ν₁.convolutionPower (n - k) ∗ ν₂.convolutionPower k)) ∗ ν₂) =
        ∑ k ∈ Finset.range (n + 1), g₂ k := Finset.sum_congr rfl fun k _ ↦ by
      dsimp only [g₂]
      rw [Measure.conv_smul_left, Measure.conv_assoc, ← Measure.convolutionPower_succ]
    rw [h1, h2]
    change (∑ k ∈ Finset.range (n + 1), g₁ k) + (∑ k ∈ Finset.range (n + 1), g₂ k) =
      ∑ k ∈ Finset.range (n + 2), g₃ k
    rw [Finset.sum_range_succ' g₁ n, Finset.sum_range_succ g₂ n,
      Finset.sum_range_succ g₃ (n + 1), Finset.sum_range_succ' g₃ n]
    have hmid : (∑ k ∈ Finset.range n, g₁ (k + 1)) + ∑ k ∈ Finset.range n, g₂ k =
        ∑ k ∈ Finset.range n, g₃ (k + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      dsimp only [g₁, g₂, g₃]
      rw [show n + 1 - (k + 1) = n - k by omega, ← add_smul, ← Nat.cast_add,
        add_comm (n.choose (k + 1)) (n.choose k), ← Nat.choose_succ_succ n k]
    have hhead : g₁ 0 = g₃ 0 := by simp [g₁, g₃]
    have hlast : g₂ n = g₃ (n + 1) := by simp [g₂, g₃]
    rw [← hhead, ← hmid, ← hlast]; abel

private lemma conv_mono {ν₁ ν₂ ρ₁ ρ₂ : Measure ℝ} [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    (hν : ν₁ ≤ ν₂) (hρ : ρ₁ ≤ ρ₂) : ν₁ ∗ ρ₁ ≤ ν₂ ∗ ρ₂ := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs,
    Measure.lintegral_conv (measurable_one.indicator hs),
    Measure.lintegral_conv (measurable_one.indicator hs)]
  exact (lintegral_mono fun _ ↦ lintegral_mono' hρ le_rfl).trans (lintegral_mono' hν le_rfl)

private lemma convolutionPower_mono {ν₁ ν₂ : Measure ℝ}
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] (h : ν₁ ≤ ν₂) (n : ℕ) :
    ν₁.convolutionPower n ≤ ν₂.convolutionPower n := by
  induction n with
  | zero => simp [Measure.convolutionPower_zero]
  | succ n ih =>
    rw [Measure.convolutionPower_succ, Measure.convolutionPower_succ]; exact conv_mono ih h

private lemma convolutionPower_univ (ν : Measure ℝ) [IsFiniteMeasure ν] (n : ℕ) :
    (ν.convolutionPower n) univ = (ν univ) ^ n := by
  induction n with
  | zero => simp [Measure.convolutionPower_zero]
  | succ n ih =>
    rw [Measure.convolutionPower_succ, Measure.conv,
      Measure.map_apply measurable_add MeasurableSet.univ, preimage_univ, ← Set.univ_prod_univ,
      Measure.prod_prod, ih, pow_succ]

private lemma convolutionPower_real_univ (ν : Measure ℝ) [IsFiniteMeasure ν] (n : ℕ) :
    (ν.convolutionPower n).real univ = (ν.real univ) ^ n := by
  simp only [Measure.real, convolutionPower_univ, ENNReal.toReal_pow]

/-! ### 2. Scale-$x^{1/\alpha}$ Local Insensitivity and Step-Walk Bounds -/

private lemma half_rpow_le_rpow_half {α x : ℝ} (hα : 1 < α) (hx : 0 ≤ x) :
    (1 / 2 : ℝ) * x ^ (1 / α) ≤ (x / 2) ^ (1 / α) := by
  have h2 : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / α) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      ((div_le_one (by linarith)).mpr hα.le)
  rw [show x / 2 = (1 / 2 : ℝ) * x by ring, Real.mul_rpow (by norm_num) hx]
  exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx _)

private lemma exists_insens_bound {μ : Measure ℝ} {α δ : ℝ}
    (hllt : IsLocalLongTailed μ δ)
    (hinsens : Tendsto (fun x : ℝ ↦ ⨆ y ∈ Icc (-(x ^ (1 / α))) (x ^ (1 / α)),
      ‖μ.real (Ioc (x - y) (x - y + δ)) / μ.real (Ioc x (x + δ)) - 1‖ₑ) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ > 0, ∀ x ≥ x₀, 0 < μ.real (Ioc x (x + δ)) ∧
      ∀ y ∈ Icc (-(x ^ (1 / α))) (x ^ (1 / α)),
        |μ.real (Ioc (x - y) (x - y + δ)) / μ.real (Ioc x (x + δ)) - 1| ≤ ε := by
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp
    (ENNReal.tendsto_nhds_zero.mp hinsens _ (ENNReal.ofReal_pos.mpr hε))
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp hllt.eventually_measureReal_pos
  refine ⟨max 1 (max X₁ X₂), by positivity, fun x hx ↦
    ⟨hX₂ x (((le_max_right _ _).trans (le_max_right _ _)).trans hx), fun y hy ↦ ?_⟩⟩
  have hpt := le_trans (le_iSup₂ y hy)
    (hX₁ x (((le_max_left _ _).trans (le_max_right _ _)).trans hx))
  rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hε.le] at hpt

private lemma exists_insens_mul_bound {μ : Measure ℝ} {α δ : ℝ}
    (hα : 1 < α) (hllt : IsLocalLongTailed μ δ)
    (hinsens : Tendsto (fun x : ℝ ↦ ⨆ y ∈ Icc (-(x ^ (1 / α))) (x ^ (1 / α)),
      ‖μ.real (Ioc (x - y) (x - y + δ)) / μ.real (Ioc x (x + δ)) - 1‖ₑ) atTop (𝓝 0))
    {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ x₀ > 0, ∀ x ≥ x₀, 0 < μ.real (Ioc x (x + δ)) ∧
      ∀ y ∈ Icc (-K * x ^ (1 / α)) (K * x ^ (1 / α)),
        |μ.real (Ioc (x - y) (x - y + δ)) / μ.real (Ioc x (x + δ)) - 1| ≤ ε := by
  let g : ℝ → ℝ := fun u ↦ μ.real (Ioc u (u + δ))
  let m : ℕ := max 1 (Nat.ceil (2 * K)); have hm_r : (0 : ℝ) < m := by positivity
  have hm_ge : 2 * K ≤ (m : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have ht1 : Tendsto (fun η : ℝ ↦ (1 + η) ^ m) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using ((by fun_prop : Continuous fun η : ℝ ↦ (1 + η) ^ m).continuousAt
      (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto (fun η : ℝ ↦ (1 - η) ^ m) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using ((by fun_prop : Continuous fun η : ℝ ↦ (1 - η) ^ m).continuousAt
      (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hη_ev : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      0 < η ∧ η < 1 / 2 ∧ (1 + η) ^ m < 1 + ε ∧ 1 - ε < (1 - η) ^ m := by
    filter_upwards [eventually_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      ht1.eventually (eventually_lt_nhds (by linarith : (1 : ℝ) < 1 + ε)),
      ht2.eventually (eventually_gt_nhds (by linarith : 1 - ε < (1 : ℝ)))] with η h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨η, hη_pos, hη_half, hη_ub, hη_lb⟩ := hη_ev.exists
  obtain ⟨z₀, _, hz₀_prop⟩ := exists_insens_bound hllt hinsens hη_pos
  have hβ_pos : 0 < 1 - 1 / α := by have := (div_lt_one (by linarith)).mpr hα; linarith
  have hratio_lim : Tendsto (fun x : ℝ ↦ K * x ^ (1 / α - 1)) atTop (𝓝 0) := by
    simpa only [neg_sub, mul_zero] using (tendsto_rpow_neg_atTop hβ_pos).const_mul K
  obtain ⟨X_rat, hX_rat⟩ := eventually_atTop.mp (hratio_lim.eventually_le_const (by norm_num :
    (0 : ℝ) < 1 / 2))
  refine ⟨max (2 * z₀) (max X_rat 1), by positivity, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x :=
    lt_of_lt_of_le zero_lt_one (((le_max_right _ _).trans (le_max_right _ _)).trans hx)
  have hx_z₀ : 2 * z₀ ≤ x := (le_max_left _ _).trans hx
  have hKx_half : K * x ^ (1 / α) ≤ x / 2 := by
    have h1 := hX_rat x (((le_max_left _ _).trans (le_max_right _ _)).trans hx)
    have heq : x ^ (1 / α) = x ^ (1 / α - 1) * x := by
      rw [← Real.rpow_add_one hx_pos.ne', sub_add_cancel]
    rw [heq, ← mul_assoc]; nlinarith
  have hgx_pos : 0 < g x := (hz₀_prop x (by linarith)).1
  refine ⟨hgx_pos, fun y hy ↦ ?_⟩
  let h : ℝ := y / (m : ℝ)
  have hy_abs : |y| ≤ K * x ^ (1 / α) := abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
  have hh_abs : |h| ≤ (1 / 2 : ℝ) * x ^ (1 / α) := by
    dsimp only [h]; rw [abs_div, abs_of_pos hm_r]
    rcases eq_or_lt_of_le hK with rfl | hK_pos
    · rw [zero_mul] at hy_abs; rw [le_antisymm hy_abs (abs_nonneg _), zero_div]; positivity
    · exact (div_le_div₀ (by positivity) hy_abs (by positivity) hm_ge).trans_eq
        (by field_simp [hK_pos.ne'])
  have hhalf_pow := half_rpow_le_rpow_half hα hx_pos.le
  have hwalk : ∀ j ≤ m,
      (1 - η) ^ j * g x ≤ g (x - (j : ℝ) * h) ∧ g (x - (j : ℝ) * h) ≤ (1 + η) ^ j * g x := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hj_le : j ≤ m := Nat.le_of_succ_le hj
      obtain ⟨ih_lo, ih_hi⟩ := ih hj_le
      have hjh_abs : |(j : ℝ) * h| ≤ x / 2 := by
        calc |(j : ℝ) * h| = ((j : ℝ) / (m : ℝ)) * |y| := by
              dsimp only [h]; rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j), abs_div,
                abs_of_pos hm_r]; ring
          _ ≤ 1 * (K * x ^ (1 / α)) := by
            gcongr; exact (div_le_one hm_r).mpr (Nat.cast_le.mpr hj_le)
          _ ≤ x / 2 := by linarith
      let w : ℝ := x - (j : ℝ) * h
      have hw_ge : x / 2 ≤ w := by linarith [(abs_le.mp hjh_abs).2]
      have hw_pow : |h| ≤ w ^ (1 / α) :=
        hh_abs.trans (hhalf_pow.trans (Real.rpow_le_rpow (by positivity) hw_ge (by positivity)))
      obtain ⟨hgw_pos, hw_ins⟩ := hz₀_prop w (by linarith)
      have hstep := hw_ins h ⟨neg_le_of_abs_le hw_pow, le_of_abs_le hw_pow⟩
      rw [show x - ((j + 1 : ℕ) : ℝ) * h = w - h by push_cast; dsimp only [w]; ring,
        pow_succ', pow_succ', mul_assoc, mul_assoc]
      exact ⟨(mul_le_mul_of_nonneg_left ih_lo (by linarith)).trans
          ((le_div_iff₀ hgw_pos).mp (by linarith [(abs_le.mp hstep).1])),
        ((div_le_iff₀ hgw_pos).mp (by linarith [(abs_le.mp hstep).2])).trans
          (mul_le_mul_of_nonneg_left ih_hi (by linarith))⟩
  obtain ⟨hlo, hhi⟩ := hwalk m le_rfl
  rw [show x - (m : ℝ) * h = x - y by dsimp only [h]; field_simp [hm_r.ne']] at hlo hhi
  exact abs_le.mpr ⟨by linarith [(le_div_iff₀ hgx_pos).mpr hlo],
    by linarith [(div_le_iff₀ hgx_pos).mpr hhi]⟩

private lemma step_walk_upper {μ : Measure ℝ} {α δ : ℝ}
    (hα : 1 < α) (hllt : IsLocalLongTailed μ δ)
    (hinsens : Tendsto (fun x : ℝ ↦ ⨆ y ∈ Icc (-(x ^ (1 / α))) (x ^ (1 / α)),
      ‖μ.real (Ioc (x - y) (x - y + δ)) / μ.real (Ioc x (x + δ)) - 1‖ₑ) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∃ x₁ > 0, ∀ x ≥ x₁, ∀ y ∈ Icc 0 (x / 2),
      μ.real (Ioc (x - y) (x - y + δ)) ≤
        Real.exp (η * (y / x ^ (1 / α) + 1)) * μ.real (Ioc x (x + δ)) := by
  let g : ℝ → ℝ := fun u ↦ μ.real (Ioc u (u + δ)); let r : ℝ := Real.exp (η / 2) - 1
  have hr_pos : 0 < r := sub_pos.mpr (Real.one_lt_exp_iff.mpr (half_pos hη))
  obtain ⟨z₀, _, hz₀_prop⟩ := exists_insens_bound hllt hinsens hr_pos
  refine ⟨2 * z₀, by positivity, fun x hx y hy ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  let s : ℝ := (1 / 2 : ℝ) * x ^ (1 / α)
  have hs_pos : 0 < s := mul_pos (by norm_num) (Real.rpow_pos_of_pos hx_pos _)
  have hs_pow := half_rpow_le_rpow_half hα hx_pos.le; let k : ℕ := Nat.floor (y / s)
  have hk_le : (k : ℝ) * s ≤ y := (le_div_iff₀ hs_pos).mp (Nat.floor_le (div_nonneg hy.1 hs_pos.le))
  have hk_lt : y - (k : ℝ) * s < s := by
    have := (div_lt_iff₀ hs_pos).mp (Nat.lt_floor_add_one (y / s)); linarith
  have hwalk : ∀ j ≤ k, g (x - (j : ℝ) * s) ≤ (1 + r) ^ j * g x := fun j hj ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj_le : j ≤ k := Nat.le_of_succ_le hj
      let w : ℝ := x - (j : ℝ) * s
      have hjs_le : (j : ℝ) * s ≤ (k : ℝ) * s := by gcongr
      have hw_ge : x / 2 ≤ w := by linarith [hy.2]
      obtain ⟨hgw_pos, hw_ins⟩ := hz₀_prop w (by linarith)
      have hw_pow : s ≤ w ^ (1 / α) :=
        hs_pow.trans (Real.rpow_le_rpow (by positivity) hw_ge (by positivity))
      have hstep := hw_ins s
        ⟨by linarith [hs_pos, Real.rpow_nonneg (by linarith : 0 ≤ w) (1 / α)], hw_pow⟩
      rw [show x - ((j + 1 : ℕ) : ℝ) * s = w - s by push_cast; dsimp only [w]; ring,
        pow_succ', mul_assoc]
      exact ((div_le_iff₀ hgw_pos).mp (by linarith [(abs_le.mp hstep).2])).trans
        (mul_le_mul_of_nonneg_left (ih hj_le) (by linarith))
  have hwk_ge : x / 2 ≤ x - (k : ℝ) * s := by linarith [hy.2]
  obtain ⟨hgwk_pos, hwk_ins⟩ := hz₀_prop (x - (k : ℝ) * s) (by linarith)
  have hwk_pow : y - (k : ℝ) * s ≤ (x - (k : ℝ) * s) ^ (1 / α) :=
    hk_lt.le.trans (hs_pow.trans (Real.rpow_le_rpow (by positivity) hwk_ge (by positivity)))
  have hlast := hwk_ins (y - (k : ℝ) * s)
    ⟨by linarith [hk_le, Real.rpow_nonneg (by linarith : 0 ≤ x - (k : ℝ) * s) (1 / α)], hwk_pow⟩
  have hlast_hi : g (x - y) ≤ (1 + r) * g (x - (k : ℝ) * s) := by
    have hd : g (x - y) / g (x - (k : ℝ) * s) ≤ 1 + r := by
      rw [show x - y = (x - (k : ℝ) * s) - (y - (k : ℝ) * s) by ring]
      linarith [(abs_le.mp hlast).2]
    exact (div_le_iff₀ hgwk_pos).mp hd
  have hcomb : g (x - y) ≤ (1 + r) ^ (k + 1) * g x := by
    rw [pow_succ', mul_assoc]
    exact hlast_hi.trans (mul_le_mul_of_nonneg_left (hwalk k le_rfl) (by linarith))
  have hexp_le : ((k : ℝ) + 1) * (η / 2) ≤ η * (y / x ^ (1 / α) + 1) := by
    have hk_y : (k : ℝ) ≤ 2 * (y / x ^ (1 / α)) :=
      (Nat.floor_le (div_nonneg hy.1 hs_pos.le)).trans_eq (by dsimp only [s]; ring)
    have : 0 ≤ y / x ^ (1 / α) := div_nonneg hy.1 (Real.rpow_nonneg hx_pos.le _)
    nlinarith
  refine hcomb.trans ?_
  rw [show (1 + r) ^ (k + 1) = Real.exp (((k : ℝ) + 1) * (η / 2)) by
    rw [show 1 + r = Real.exp (η / 2) by dsimp only [r]; ring, ← Real.exp_natCast_mul]
    push_cast; ring_nf]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_le) measureReal_nonneg

private lemma step_walk_lower {μ : Measure ℝ} {α δ : ℝ}
    (hα : 1 < α) (hllt : IsLocalLongTailed μ δ)
    (had : Asymptotics.IsAlmostDecreasing (fun x ↦ μ.real (Ioc x (x + δ))))
    (hinsens : Tendsto (fun x : ℝ ↦ ⨆ y ∈ Icc (-(x ^ (1 / α))) (x ^ (1 / α)),
      ‖μ.real (Ioc (x - y) (x - y + δ)) / μ.real (Ioc x (x + δ)) - 1‖ₑ) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∃ x₂ > 0, ∀ x ≥ x₂, Real.exp (-η * x ^ (1 - 1 / α)) ≤ μ.real (Ioc x (x + δ)) := by
  let g : ℝ → ℝ := fun u ↦ μ.real (Ioc u (u + δ)); let β : ℝ := 1 - 1 / α
  have hβ_pos : 0 < β := by have := (div_lt_one (by linarith)).mpr hα; dsimp only [β]; linarith
  have h2β_lt : (2 : ℝ) ^ (-β) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let A : ℝ := η / 2; have hA_pos : 0 < A := half_pos hη
  let η₁ : ℝ := A * (1 - (2 : ℝ) ^ (-β)) / 2; have hη₁_pos : 0 < η₁ := by positivity
  obtain ⟨x₁, _, hup⟩ := step_walk_upper hα hllt hinsens hη₁_pos
  obtain ⟨c_ad, hc_ad, x_ad, _, h_ad⟩ := had.2
  obtain ⟨x_pos, hx_pos⟩ := eventually_atTop.mp hllt.eventually_measureReal_pos
  let z₀ : ℝ := max 1 (max x₁ (max x_ad x_pos)); have hz₀_ge1 : 1 ≤ z₀ := le_max_left _ _
  have hz₀_ad : x_ad ≤ z₀ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hz₀_pos : x_pos ≤ z₀ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hg2z₀ : 0 < g (2 * z₀) := hx_pos (2 * z₀) (by linarith)
  let c₁ : ℝ := min 1 (c_ad * g (2 * z₀))
  have hc₁_pos : 0 < c₁ := lt_min zero_lt_one (mul_pos hc_ad hg2z₀)
  have hbase : ∀ x ∈ Icc z₀ (2 * z₀), c₁ * Real.exp (-A * x ^ β) ≤ g x := fun x hx ↦ by
    have hexp_le1 : Real.exp (-A * x ^ β) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg (by linarith [hx.1]) β))
    have hc_le : c₁ ≤ g x := (min_le_right _ _).trans (h_ad x (hz₀_ad.trans hx.1) (2 * z₀) hx.2)
    nlinarith
  have hind : ∀ m : ℕ, ∀ x ∈ Icc z₀ ((2 : ℝ) ^ (m + 1) * z₀),
      c₁ * Real.exp (-A * x ^ β) ≤ g x := fun m ↦ by
    induction m with
    | zero => intro x hx; rw [pow_one] at hx; exact hbase x hx
    | succ m ih =>
      intro x hx
      by_cases hle : x ≤ 2 * z₀
      · exact hbase x ⟨hx.1, hle⟩
      · push Not at hle
        have hx_pos' : 0 < x := by linarith
        have hih := ih (x / 2) ⟨by linarith, by rw [pow_succ'] at hx; linarith [hx.2]⟩
        have hstep := hup x (le_trans ((le_max_left _ _).trans (le_max_right _ _)) hx.1)
          (x / 2) ⟨by linarith, le_rfl⟩
        rw [show x - x / 2 = x / 2 by ring] at hstep
        have hdiv : (x / 2) / x ^ (1 / α) = (1 / 2 : ℝ) * x ^ β := by
          rw [show (x / 2) / x ^ (1 / α) = (1 / 2 : ℝ) * (x / x ^ (1 / α)) by ring,
            show x / x ^ (1 / α) = x ^ β from by
              dsimp only [β]
              calc x / x ^ (1 / α) = (x ^ (1 - 1 / α) * x ^ (1 / α)) / x ^ (1 / α) := by
                    rw [← Real.rpow_add hx_pos', sub_add_cancel, Real.rpow_one]
                _ = x ^ (1 - 1 / α) :=
                    mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hx_pos' _).ne']
        rw [hdiv] at hstep
        have hxβ_ge1 : 1 ≤ x ^ β := Real.one_le_rpow (by linarith) hβ_pos.le
        have hx2_pow : (x / 2) ^ β = (2 : ℝ) ^ (-β) * x ^ β := by
          rw [Real.div_rpow hx_pos'.le (by norm_num), Real.rpow_neg (by norm_num), inv_mul_eq_div]
        have hexp_cmp : -A * x ^ β ≤ -A * (x / 2) ^ β - η₁ * ((1 / 2 : ℝ) * x ^ β + 1) := by
          rw [hx2_pow]
          have h32 : η₁ * ((1 / 2 : ℝ) * x ^ β + 1) ≤ (3 / 2 : ℝ) * η₁ * x ^ β := by nlinarith
          have h43 : (3 / 2 : ℝ) * η₁ ≤ A * (1 - (2 : ℝ) ^ (-β)) := by
            dsimp only [η₁]; nlinarith [mul_pos hA_pos (sub_pos.mpr h2β_lt)]
          nlinarith [Real.rpow_nonneg hx_pos'.le β]
        have hmul_step : Real.exp (-η₁ * ((1 / 2 : ℝ) * x ^ β + 1)) * g (x / 2) ≤ g x := by
          rw [show -η₁ * ((1 / 2 : ℝ) * x ^ β + 1) = -(η₁ * ((1 / 2 : ℝ) * x ^ β + 1)) by ring,
            Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
          exact hstep
        calc c₁ * Real.exp (-A * x ^ β)
            ≤ Real.exp (-η₁ * ((1 / 2 : ℝ) * x ^ β + 1)) * (c₁ * Real.exp (-A * (x / 2) ^ β)) := by
              rw [mul_left_comm, ← Real.exp_add]; gcongr
              linarith [show -η₁ * ((1 / 2 : ℝ) * x ^ β + 1) + -A * (x / 2) ^ β =
                -A * (x / 2) ^ β - η₁ * ((1 / 2 : ℝ) * x ^ β + 1) by ring]
          _ ≤ Real.exp (-η₁ * ((1 / 2 : ℝ) * x ^ β + 1)) * g (x / 2) := by gcongr
          _ ≤ g x := hmul_step
  obtain ⟨X_c, hX_c⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hβ_pos).const_mul_atTop hA_pos).eventually_ge_atTop (-Real.log c₁))
  refine ⟨max z₀ X_c, by positivity, fun x hx ↦ ?_⟩
  obtain ⟨m, hm⟩ := (((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
    (tendsto_add_atTop_nat 1)).atTop_mul_const
    (by positivity : 0 < z₀) |>.eventually_ge_atTop x).exists
  have hmain := hind m x ⟨(le_max_left _ _).trans hx, hm⟩
  have hc₁_exp : Real.exp (-A * x ^ β) ≤ c₁ := by
    rw [← Real.exp_log hc₁_pos]
    exact Real.exp_le_exp.mpr (by linarith [hX_c x ((le_max_right _ _).trans hx)])
  calc Real.exp (-η * x ^ β) = Real.exp (-A * x ^ β) * Real.exp (-A * x ^ β) := by
        rw [← Real.exp_add]; dsimp only [A]; ring_nf
    _ ≤ c₁ * Real.exp (-A * x ^ β) := by gcongr
    _ ≤ g x := hmain

/-! ### 3. Chernoff Bound, Moment Tails, and Von Bahr–Esseen Bounds -/

private lemma exp_sub_one_sub_le_two_mul_abs_rpow {α u : ℝ} (hα : α ∈ Ioc (1 : ℝ) 2)
    (hu : u ≤ 1) : Real.exp u - 1 - u ≤ 2 * |u| ^ α := by
  rcases le_or_gt (-1) u with hu1 | hu1
  · have hb := Real.exp_bound (abs_le.mpr ⟨hu1, hu⟩) (n := 2) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_ofNat] at hb
    have hpow : u ^ 2 ≤ |u| ^ α := by
      rcases eq_or_lt_of_le (abs_nonneg u) with hu0 | hu_pos
      · have h1 : u = 0 := abs_eq_zero.mp hu0.symm
        simp [h1, Real.zero_rpow (by linarith [hα.1] : α ≠ 0)]
      · calc u ^ 2 = |u| ^ (2 : ℝ) := by rw [← sq_abs, Real.rpow_two]
          _ ≤ |u| ^ α := Real.rpow_le_rpow_of_exponent_ge hu_pos (abs_le.mpr ⟨hu1, hu⟩) hα.2
    have hlin : Real.exp u - (1 + u) ≤ |u| ^ 2 * (3 / (2 * 2)) := by linarith [(abs_le.mp hb).2]
    rw [sq_abs] at hlin
    linarith [sq_nonneg u]
  · have hexp_le1 : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hrpow_ge : |u| ≤ |u| ^ α := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by rw [abs_of_neg (by linarith : u < 0)]; linarith : 1 ≤ |u|) hα.1.le
    have hneg_u : -u ≤ |u| ^ α := (abs_of_neg (by linarith : u < 0)) ▸ hrpow_ge
    linarith [Real.rpow_nonneg (abs_nonneg u) α]

private lemma integrable_id_of_integrable_abs_rpow {μ : Measure ℝ} [IsFiniteMeasure μ]
    {α : ℝ} (hα : 1 < α) (hmom : Integrable (fun y : ℝ ↦ |y| ^ α) μ) :
    Integrable id μ := by
  refine ((integrable_const (1 : ℝ)).add hmom).mono' measurable_id.aestronglyMeasurable
    (.of_forall fun y ↦ ?_)
  dsimp only [id_eq, Pi.add_apply]; rw [Real.norm_eq_abs]
  rcases le_total |y| 1 with hy | hy
  · linarith [Real.rpow_nonneg (abs_nonneg y) α]
  · have : |y| ≤ |y| ^ α := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hy hα.le
    linarith

private lemma chernoff_restrict_Iic_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}
    (hα : α ∈ Ioc (1 : ℝ) 2) (hmom : Integrable (fun y : ℝ ↦ |y| ^ α) μ)
    (hmean : ∫ y, y ∂μ = 0) {c : ℝ} (hc : 0 < c) :
    let μ₁ : Measure ℝ := μ.restrict (Iic c)
    let lam : ℝ := 1 / c
    let Mα : ℝ := ∫ y, |y| ^ α ∂μ
    ∀ m : ℕ,
      ∫⁻ z, ENNReal.ofReal (Real.exp (lam * z)) ∂(μ₁.convolutionPower m) ≤
        ENNReal.ofReal (Real.exp (2 * Mα / c ^ α)) ^ m := by
  intro μ₁ lam Mα
  have hMα_nn : 0 ≤ Mα := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) α
  have hint_id : Integrable id μ := integrable_id_of_integrable_abs_rpow hα.1 hmom
  have hint_Iic : ∫ y in Iic c, y ∂μ ≤ 0 := by
    have hsplit := integral_add_compl (measurableSet_Iic (a := c)) hint_id
    simp only [id_eq] at hsplit; rw [hmean] at hsplit
    have hpos : 0 ≤ ∫ y in (Iic c)ᶜ, y ∂μ :=
      setIntegral_nonneg measurableSet_Iic.compl fun y (hy : y ∈ (Iic c)ᶜ) ↦
        (hc.trans (by simpa [compl_Iic] using hy)).le
    linarith
  have hmeas_exp : Measurable (fun z : ℝ ↦ ENNReal.ofReal (Real.exp (lam * z))) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  have hint_exp1 : Integrable (fun y : ℝ ↦ Real.exp (lam * y)) μ₁ := by
    refine (integrable_const (Real.exp 1)).mono'
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)
        |>.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (mem_Iic.mp hy)
      (by positivity)).trans_eq (one_div_mul_cancel hc.ne'))
  have hint_exp_le : ∫ y, Real.exp (lam * y) ∂μ₁ ≤ Real.exp (2 * Mα / c ^ α) := by
    have hpt : ∀ᵐ y ∂μ₁, Real.exp (lam * y) ≤ 1 + lam * y + 2 * lam ^ α * |y| ^ α := by
      filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
      have hly : lam * y ≤ 1 := (mul_le_mul_of_nonneg_left (mem_Iic.mp hy)
        (by positivity)).trans_eq (one_div_mul_cancel hc.ne')
      have h1 := exp_sub_one_sub_le_two_mul_abs_rpow hα hly
      have heq : |lam * y| ^ α = lam ^ α * |y| ^ α := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < lam),
          Real.mul_rpow (by positivity) (abs_nonneg y)]
      linarith
    have hint_lin : Integrable (fun y : ℝ ↦ 1 + lam * y) μ₁ :=
      (integrable_const (1 : ℝ)).add (hint_id.restrict.const_mul lam)
    have hle :=
      integral_mono_ae hint_exp1 (hint_lin.add (hmom.restrict.const_mul (2 * lam ^ α))) hpt
    have hadd1 : ∫ y, ((1 + lam * y) + 2 * lam ^ α * |y| ^ α) ∂μ₁ =
        (∫ y, (1 + lam * y) ∂μ₁) + ∫ y, 2 * lam ^ α * |y| ^ α ∂μ₁ :=
      integral_add hint_lin (hmom.restrict.const_mul _)
    have hadd2 : ∫ y, (1 + lam * y) ∂μ₁ = (∫ _y, (1 : ℝ) ∂μ₁) + ∫ y, lam * y ∂μ₁ :=
      integral_add (integrable_const (1 : ℝ)) (hint_id.restrict.const_mul lam)
    change ∫ y, Real.exp (lam * y) ∂μ₁ ≤
      ∫ y, ((1 + lam * y) + 2 * lam ^ α * |y| ^ α) ∂μ₁ at hle
    rw [hadd1, hadd2, integral_const, smul_eq_mul, mul_one, integral_const_mul,
      integral_const_mul] at hle
    have hμ₁_le1 : μ₁.real univ ≤ 1 := by
      change (μ.restrict (Iic c)).real univ ≤ 1
      rw [Measure.real, Measure.restrict_apply MeasurableSet.univ, univ_inter]
      exact prob_real_le_one μ (Iic c)
    have hmom_le : ∫ y, |y| ^ α ∂μ₁ ≤ Mα :=
      setIntegral_le_integral hmom (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) α)
    have hlam_pow : lam ^ α = (c ^ α)⁻¹ := by dsimp only [lam]; rw [one_div, Real.inv_rpow hc.le]
    have hlin : ∫ y, Real.exp (lam * y) ∂μ₁ ≤ 1 + 2 * Mα / c ^ α := by
      calc ∫ y, Real.exp (lam * y) ∂μ₁
          ≤ μ₁.real univ + lam * ∫ y in Iic c, y ∂μ + 2 * lam ^ α * ∫ y, |y| ^ α ∂μ₁ := hle
        _ ≤ 1 + 0 + 2 * (c ^ α)⁻¹ * Mα := by
            gcongr
            · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hint_Iic
            · rw [hlam_pow]
        _ = 1 + 2 * Mα / c ^ α := by ring
    exact hlin.trans (by linarith [Real.add_one_le_exp (2 * Mα / c ^ α)])
  have hbase_lint : ∫⁻ y, ENNReal.ofReal (Real.exp (lam * y)) ∂μ₁ ≤
      ENNReal.ofReal (Real.exp (2 * Mα / c ^ α)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_exp1 (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal hint_exp_le
  intro m
  induction m with
  | zero => simp [Measure.convolutionPower_zero]
  | succ m ih =>
    rw [Measure.convolutionPower_succ, Measure.lintegral_conv hmeas_exp]
    have hsplit : ∀ x : ℝ, ∫⁻ y, ENNReal.ofReal (Real.exp (lam * (x + y))) ∂μ₁ =
        ENNReal.ofReal (Real.exp (lam * x)) * ∫⁻ y, ENNReal.ofReal (Real.exp (lam * y)) ∂μ₁ :=
      fun x ↦ by
        have hcongr : (fun y : ℝ ↦ ENNReal.ofReal (Real.exp (lam * (x + y)))) = fun y : ℝ ↦
            ENNReal.ofReal (Real.exp (lam * x)) * ENNReal.ofReal (Real.exp (lam * y)) := by
          ext y; rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
        rw [hcongr, lintegral_const_mul _ hmeas_exp]
    simp_rw [hsplit]
    rw [lintegral_mul_const _ hmeas_exp, pow_succ]
    exact mul_le_mul' ih hbase_lint

private lemma chernoff_convolutionPower_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}
    (hα : α ∈ Ioc (1 : ℝ) 2) (hmom : Integrable (fun y : ℝ ↦ |y| ^ α) μ)
    (hmean : ∫ y, y ∂μ = 0) {M : ℝ} (hM : 0 < M) {n m : ℕ} (hn : 1 ≤ n) (hmn : m ≤ n) :
    let μ₁ : Measure ℝ := μ.restrict (Iic (M * (n : ℝ) ^ (1 / α)))
    let lam : ℝ := 1 / (M * (n : ℝ) ^ (1 / α))
    let Mα : ℝ := ∫ y, |y| ^ α ∂μ
    Integrable (fun z : ℝ ↦ Real.exp (lam * z)) (μ₁.convolutionPower m) ∧
      ∫ z, Real.exp (lam * z) ∂(μ₁.convolutionPower m) ≤ Real.exp (2 * Mα / M ^ α) ∧
      ∀ u : ℝ, (μ₁.convolutionPower m).real (Ioi u) ≤
        Real.exp (2 * Mα / M ^ α) * Real.exp (-lam * u) := by
  intro μ₁ lam Mα
  have hMα_nn : 0 ≤ Mα := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) α
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hc_pos : 0 < M * (n : ℝ) ^ (1 / α) := mul_pos hM (Real.rpow_pos_of_pos hn_pos _)
  have hc_pow : (M * (n : ℝ) ^ (1 / α)) ^ α = M ^ α * (n : ℝ) := by
    rw [Real.mul_rpow hM.le (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le,
      one_div_mul_cancel (by linarith [hα.1] : α ≠ 0), Real.rpow_one]
  have hlint_ub : ∫⁻ z, ENNReal.ofReal (Real.exp (lam * z)) ∂(μ₁.convolutionPower m) ≤
      ENNReal.ofReal (Real.exp (2 * Mα / M ^ α)) := by
    refine (chernoff_restrict_Iic_le hα hmom hmean hc_pos m).trans ?_
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    rw [hc_pow]
    calc (m : ℝ) * (2 * Mα / (M ^ α * (n : ℝ))) = ((m : ℝ) / (n : ℝ)) * (2 * Mα / M ^ α) := by ring
      _ ≤ 1 * (2 * Mα / M ^ α) := by gcongr; exact (div_le_one hn_pos).mpr (Nat.cast_le.mpr hmn)
      _ = 2 * Mα / M ^ α := one_mul _
  have hmeas_r : Measurable (fun z : ℝ ↦ Real.exp (lam * z)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)
  have hint : Integrable (fun z : ℝ ↦ Real.exp (lam * z)) (μ₁.convolutionPower m) := by
    refine ⟨hmeas_r.aestronglyMeasurable, ?_⟩
    change ∫⁻ z, ‖Real.exp (lam * z)‖ₑ ∂(μ₁.convolutionPower m) < ⊤
    simp_rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le]
    exact hlint_ub.trans_lt ENNReal.ofReal_lt_top
  have hint_ub : ∫ z, Real.exp (lam * z) ∂(μ₁.convolutionPower m) ≤
      Real.exp (2 * Mα / M ^ α) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le,
      ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact hlint_ub
  refine ⟨hint, hint_ub, fun u ↦ ?_⟩
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ₁.convolutionPower m)
    (.of_forall fun _ ↦ (Real.exp_pos _).le) hint (Real.exp (lam * u))
  have hsub : Ioi u ⊆ {z : ℝ | Real.exp (lam * u) ≤ Real.exp (lam * z)} := fun z hz ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_Ioi.mp hz).le (by positivity))
  have hle : Real.exp (lam * u) * (μ₁.convolutionPower m).real (Ioi u) ≤
      Real.exp (2 * Mα / M ^ α) :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
      (hmarkov.trans hint_ub)
  calc (μ₁.convolutionPower m).real (Ioi u)
      ≤ Real.exp (2 * Mα / M ^ α) / Real.exp (lam * u) := (le_div_iff₀' (Real.exp_pos _)).mpr hle
    _ = Real.exp (2 * Mα / M ^ α) * Real.exp (-lam * u) := by
        rw [div_eq_mul_inv, ← Real.exp_neg, neg_mul]

private lemma mul_measureReal_Ioi_rpow_le_setIntegral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {α M : ℝ} (hα : 0 < α) (hM : 0 < M) (hmom : Integrable (fun y : ℝ ↦ |y| ^ α) μ)
    {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * μ.real (Ioi (M * (n : ℝ) ^ (1 / α))) ≤
      (M ^ α)⁻¹ * ∫ y in Ioi (M * (n : ℝ) ^ (1 / α)), |y| ^ α ∂μ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hc_pos : 0 < M * (n : ℝ) ^ (1 / α) := mul_pos hM (Real.rpow_pos_of_pos hn_pos _)
  have hc_pow : (M * (n : ℝ) ^ (1 / α)) ^ α = M ^ α * (n : ℝ) := by
    rw [Real.mul_rpow hM.le (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le,
      one_div_mul_cancel hα.ne', Real.rpow_one]
  have hmarkov : (M * (n : ℝ) ^ (1 / α)) ^ α * μ.real (Ioi (M * (n : ℝ) ^ (1 / α))) ≤
      ∫ y in Ioi (M * (n : ℝ) ^ (1 / α)), |y| ^ α ∂μ := by
    calc (M * (n : ℝ) ^ (1 / α)) ^ α * μ.real (Ioi (M * (n : ℝ) ^ (1 / α)))
        = ∫ _y in Ioi (M * (n : ℝ) ^ (1 / α)), (M * (n : ℝ) ^ (1 / α)) ^ α ∂μ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ y in Ioi (M * (n : ℝ) ^ (1 / α)), |y| ^ α ∂μ :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _)) hmom.integrableOn
            measurableSet_Ioi fun y hy ↦ by
              rw [abs_of_pos (hc_pos.trans hy)]; exact Real.rpow_le_rpow hc_pos.le hy.le hα.le
  rw [hc_pow] at hmarkov
  have hmul := mul_le_mul_of_nonneg_left hmarkov (inv_nonneg.mpr (Real.rpow_pos_of_pos hM α).le)
  rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hM α).ne', one_mul] at hmul

private lemma tendsto_mul_measureReal_Ioi_rpow_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {α M : ℝ} (hα : 0 < α) (hM : 0 < M) (hmom : Integrable (fun y : ℝ ↦ |y| ^ α) μ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * μ.real (Ioi (M * (n : ℝ) ^ (1 / α)))) atTop (𝓝 0) := by
  have hlim_c : Tendsto (fun n : ℕ ↦ M * (n : ℝ) ^ (1 / α)) atTop atTop :=
    ((tendsto_rpow_atTop (div_pos one_pos hα)).comp tendsto_natCast_atTop_atTop).const_mul_atTop hM
  have hdom : Tendsto (fun n : ℕ ↦ ∫ y in Ioi (M * (n : ℝ) ^ (1 / α)), |y| ^ α ∂μ) atTop (𝓝 0) := by
    simp_rw [← integral_indicator measurableSet_Ioi]
    have hlim := tendsto_integral_of_dominated_convergence (fun y ↦ |y| ^ α)
      (F := fun n ↦ (Ioi (M * (n : ℝ) ^ (1 / α))).indicator (fun y ↦ |y| ^ α))
      (f := fun _ ↦ (0 : ℝ))
      (fun n ↦ hmom.aestronglyMeasurable.indicator measurableSet_Ioi) hmom
      (fun n ↦ .of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) α) _)]
        by_cases hy : y ∈ Ioi (M * (n : ℝ) ^ (1 / α))
        · rw [indicator_of_mem hy]
        · rw [indicator_of_notMem hy]; exact Real.rpow_nonneg (abs_nonneg _) α)
      (.of_forall fun y ↦ by
        obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim_c.eventually_ge_atTop y)
        refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
        dsimp only; rw [indicator_of_notMem (not_lt.mpr (hN n hn))])
    simpa only [integral_zero] using hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using hdom.const_mul (M ^ α)⁻¹)
    ((eventually_ge_atTop 1).mono fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
    ((eventually_ge_atTop 1).mono fun _ hn ↦ mul_measureReal_Ioi_rpow_le_setIntegral hα hM hmom hn)

private lemma convolutionPower_abs_rpow_le_of_centered {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : α ∈ Ioc (1 : ℝ) 2) (hmom : Integrable (fun y : ℝ ↦ |y| ^ α) μ)
    (hmean : ∫ y, y ∂μ = 0) (m : ℕ) {r : ℝ} (hr : 0 < r) :
    (μ.convolutionPower m).real {z : ℝ | r ≤ |z|} ≤
      (2 : ℝ) ^ (2 - α) * (m : ℝ) * (∫ y, |y| ^ α ∂μ) / r ^ α := by
  let P : Measure (Fin m → ℝ) := Measure.pi fun _ ↦ μ
  let X : Fin m → (Fin m → ℝ) → ℝ := fun i ω ↦ ω i
  have hmeas_rpow : Measurable (fun z : ℝ ↦ |z| ^ α) :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith [hα.1])).measurable
  have hX_int : ∀ i : Fin m, Integrable (fun ω ↦ |X i ω| ^ α) P := fun i ↦
    ((measurePreserving_eval (fun _ : Fin m ↦ μ) i).integrable_comp
      hmeas_rpow.aestronglyMeasurable).mpr hmom
  have hvbe :=
    (iIndepFun_pi (μ := fun _ : Fin m ↦ μ) fun _ ↦ aemeasurable_id).integral_abs_sum_rpow_le
    (s := Finset.univ) hα.1 hα.2 (fun i _ ↦ (measurable_pi_apply i).aemeasurable)
    (fun i _ ↦ hX_int i) (fun i _ ↦ by
      have hev := measurePreserving_eval (fun _ : Fin m ↦ μ) i
      change ∫ ω, id (ω i) ∂P = 0
      rw [← integral_map hev.aemeasurable measurable_id.aestronglyMeasurable, hev.map_eq]
      exact hmean)
  simp only [id_eq] at hvbe
  have hsum_terms : ∑ i : Fin m, ∫ ω, |X i ω| ^ α ∂P = (m : ℝ) * ∫ y, |y| ^ α ∂μ := by
    have hterm : ∀ i : Fin m, ∫ ω, |X i ω| ^ α ∂P = ∫ y, |y| ^ α ∂μ := fun i ↦ by
      have hev := measurePreserving_eval (fun _ : Fin m ↦ μ) i
      change ∫ ω, (fun z : ℝ ↦ |z| ^ α) (ω i) ∂P = ∫ y, |y| ^ α ∂μ
      rw [← integral_map hev.aemeasurable hmeas_rpow.aestronglyMeasurable, hev.map_eq]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum_terms] at hvbe
  have hmap : μ.convolutionPower m = P.map (fun ω : Fin m → ℝ ↦ ∑ i, ω i) := by
    simpa only [Fintype.card_fin] using
      (Measure.map_sum_pi_eq_convolutionPower (ι := Fin m) μ).symm
  have hsum_meas : Measurable (fun ω : Fin m → ℝ ↦ ∑ i, ω i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
  have hint_sum_X : Integrable (fun ω ↦ ∑ i : Fin m, |X i ω| ^ α) P :=
    have hsub : ∀ s : Finset (Fin m), Integrable (fun ω ↦ ∑ i ∈ s, |X i ω| ^ α) P := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
      | @insert a s ha ih => simp only [Finset.sum_insert ha]; exact (hX_int a).add ih
    hsub Finset.univ
  have hint_sum : Integrable (fun ω : Fin m → ℝ ↦ |∑ i, ω i| ^ α) P := by
    by_cases hm0 : m = 0
    · subst hm0; exact (integrable_zero _ ℝ P).congr (.of_forall fun ω ↦ by
        simp [Real.zero_rpow (by linarith [hα.1] : α ≠ 0)])
    · have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm0⟩⟩
      refine (hint_sum_X.const_mul ((m : ℝ) ^ α)).mono'
        (hmeas_rpow.comp hsum_meas).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α)]
      obtain ⟨i₀, _, hi₀⟩ :=
        Finset.exists_max_image Finset.univ (fun i ↦ |ω i|) Finset.univ_nonempty
      have hsum_le : |∑ i : Fin m, ω i| ≤ (m : ℝ) * |ω i₀| :=
        (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
          hi₀ i (Finset.mem_univ i)).trans_eq (by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
      calc |∑ i : Fin m, ω i| ^ α ≤ ((m : ℝ) * |ω i₀|) ^ α :=
            Real.rpow_le_rpow (abs_nonneg _) hsum_le (by linarith [hα.1])
        _ = (m : ℝ) ^ α * |ω i₀| ^ α := Real.mul_rpow (Nat.cast_nonneg m) (abs_nonneg _)
        _ ≤ (m : ℝ) ^ α * ∑ i : Fin m, |X i ω| ^ α := by
            gcongr; exact Finset.single_le_sum
              (fun i _ ↦ Real.rpow_nonneg (abs_nonneg (X i ω)) α) (Finset.mem_univ i₀)
  have hint_conv : Integrable (fun z : ℝ ↦ |z| ^ α) (μ.convolutionPower m) :=
    hmap ▸
      (integrable_map_measure hmeas_rpow.aestronglyMeasurable hsum_meas.aemeasurable).mpr hint_sum
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ.convolutionPower m)
    (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) α) hint_conv (r ^ α)
  have hsub : {z : ℝ | r ≤ |z|} ⊆ {z : ℝ | r ^ α ≤ |z| ^ α} := fun _ hz ↦
    Real.rpow_le_rpow hr.le hz (by linarith [hα.1])
  refine (le_div_iff₀' (Real.rpow_pos_of_pos hr α)).mpr ?_
  calc r ^ α * (μ.convolutionPower m).real {z : ℝ | r ≤ |z|}
      ≤ r ^ α * (μ.convolutionPower m).real {z : ℝ | r ^ α ≤ |z| ^ α} :=
        mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top _ _)) (by positivity)
    _ ≤ ∫ z, |z| ^ α ∂(μ.convolutionPower m) := hmarkov
    _ = ∫ ω, |∑ i, ω i| ^ α ∂P := by
        rw [hmap, integral_map hsum_meas.aemeasurable hmeas_rpow.aestronglyMeasurable]
    _ ≤ (2 : ℝ) ^ (2 - α) * (m : ℝ) * ∫ y, |y| ^ α ∂μ := by simpa only [X, mul_assoc] using hvbe

/-! ### 4. Uniform Local Large-Deviation Asymptotics in the Linear Region -/

private lemma sum_choose_mul_pow_le_exp {n : ℕ} {q : ℝ} (hq : 0 ≤ q) (hnq : (n : ℝ) * q ≤ 1) :
    ∑ k ∈ Finset.range n, (n.choose (k + 1) : ℝ) * q ^ (k + 1) ≤ Real.exp 1 := by
  have h1 : (1 + q) ^ n = (∑ k ∈ Finset.range n, (n.choose (k + 1) : ℝ) * q ^ (k + 1)) + 1 := by
    rw [add_comm (1 : ℝ) q, add_pow]; simp only [one_pow, mul_one]
    simp_rw [mul_comm (q ^ _)]; rw [Finset.sum_range_succ']; simp
  calc ∑ k ∈ Finset.range n, (n.choose (k + 1) : ℝ) * q ^ (k + 1)
      ≤ (1 + q) ^ n := by linarith
    _ ≤ (Real.exp q) ^ n := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp q]) n
    _ = Real.exp ((n : ℝ) * q) := by rw [← Real.exp_natCast_mul]
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hnq

private lemma conv_hi_tail_sum_le {μ₁ μ₂ : Measure ℝ}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] {lam x δ : ℝ} {n : ℕ}
    (hlam : 0 < lam) (hx : 0 < x) (hnq : (n : ℝ) * μ₂.real univ ≤ 1)
    (hchernoff : ∀ m ≤ n, ∀ u : ℝ,
      (μ₁.convolutionPower m).real (Ioi u) ≤ Real.exp 1 * Real.exp (-lam * u)) :
    (μ₁.convolutionPower n).real (Ioc x (x + δ)) +
      ∑ k ∈ Finset.range n, (n.choose (k + 1) : ℝ) *
        ∫ z in Ioi (x / 2),
          (μ₂.convolutionPower (k + 1)).real (Ioc (x - z) (x - z + δ))
            ∂(μ₁.convolutionPower (n - (k + 1))) ≤
      (1 + Real.exp 1) * Real.exp 1 * Real.exp (-lam * (x / 2)) := by
  let q : ℝ := μ₂.real univ
  have hT0 : (μ₁.convolutionPower n).real (Ioc x (x + δ)) ≤
      Real.exp 1 * Real.exp (-lam * (x / 2)) :=
    (measureReal_mono (fun _ (hw : _ ∈ Ioc x (x + δ)) ↦ hw.1) (measure_ne_top _ _)).trans
      ((hchernoff n le_rfl x).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [mul_pos hlam hx]))
          (Real.exp_pos _).le))
  have hterm : ∀ k ∈ Finset.range n,
      ∫ z in Ioi (x / 2), (μ₂.convolutionPower (k + 1)).real (Ioc (x - z) (x - z + δ))
        ∂(μ₁.convolutionPower (n - (k + 1))) ≤
        q ^ (k + 1) * Real.exp 1 * Real.exp (-lam * (x / 2)) := fun k _ ↦ by
    have h1 : ∫ z in Ioi (x / 2),
        (μ₂.convolutionPower (k + 1)).real (Ioc (x - z) (x - z + δ))
          ∂(μ₁.convolutionPower (n - (k + 1))) ≤
        q ^ (k + 1) * (μ₁.convolutionPower (n - (k + 1))).real (Ioi (x / 2)) :=
      (setIntegral_mono_on (integrable_measureReal_Ioc_sub _ _ x δ).integrableOn
        (integrableOn_const (hs := measure_ne_top _ _)) measurableSet_Ioi fun _ _ ↦
          (measureReal_mono (subset_univ _)).trans_eq
            (convolutionPower_real_univ μ₂ (k + 1))).trans_eq
        (by rw [setIntegral_const, smul_eq_mul, mul_comm])
    exact (h1.trans (mul_le_mul_of_nonneg_left
      (hchernoff (n - (k + 1)) (Nat.sub_le n (k + 1)) (x / 2))
      (pow_nonneg measureReal_nonneg _))).trans_eq (by ring)
  have hsum : ∑ k ∈ Finset.range n, (n.choose (k + 1) : ℝ) *
      ∫ z in Ioi (x / 2), (μ₂.convolutionPower (k + 1)).real (Ioc (x - z) (x - z + δ))
        ∂(μ₁.convolutionPower (n - (k + 1))) ≤
      Real.exp 1 * Real.exp 1 * Real.exp (-lam * (x / 2)) := by
    calc _ ≤ ∑ k ∈ Finset.range n,
            (n.choose (k + 1) : ℝ) * (q ^ (k + 1) * Real.exp 1 * Real.exp (-lam * (x / 2))) :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hterm k hk) (Nat.cast_nonneg _)
      _ = (∑ k ∈ Finset.range n, (n.choose (k + 1) : ℝ) * q ^ (k + 1)) *
            (Real.exp 1 * Real.exp (-lam * (x / 2))) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ Real.exp 1 * Real.exp 1 * Real.exp (-lam * (x / 2)) := by
          have := mul_le_mul_of_nonneg_right (sum_choose_mul_pow_le_exp measureReal_nonneg hnq)
            (by positivity : 0 ≤ Real.exp 1 * Real.exp (-lam * (x / 2)))
          linarith
  linarith

private lemma integral_Iic_half_g_sub_le {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {lam x δ c_ad : ℝ}
    (hx : 0 ≤ x) (hc_ad : 0 < c_ad) (hν_univ : ν.real univ ≤ 1)
    (hint_exp : Integrable (fun z : ℝ ↦ Real.exp (lam * z)) ν)
    (hν_exp : ∫ z, Real.exp (lam * z) ∂ν ≤ Real.exp 1)
    (had_sub : ∀ z ≤ (0 : ℝ), c_ad * μ.real (Ioc (x - z) (x - z + δ)) ≤ μ.real (Ioc x (x + δ)))
    (hup_sub : ∀ z ∈ Ioc 0 (x / 2),
      μ.real (Ioc (x - z) (x - z + δ)) ≤
        (Real.exp 1 * μ.real (Ioc x (x + δ))) * Real.exp (lam * z)) :
    ∫ z in Iic (x / 2), μ.real (Ioc (x - z) (x - z + δ)) ∂ν ≤
      (c_ad⁻¹ + Real.exp 2) * μ.real (Ioc x (x + δ)) := by
  let g : ℝ → ℝ := fun u ↦ μ.real (Ioc u (u + δ))
  have hint_g := integrable_measureReal_Ioc_sub μ ν x δ
  have hd : Disjoint (Iic (0 : ℝ)) (Ioc 0 (x / 2)) :=
    disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge (mem_Iic.mp h1) h2.1
  have hsplit : ∫ z in Iic (x / 2), g (x - z) ∂ν =
      (∫ z in Iic (0 : ℝ), g (x - z) ∂ν) + ∫ z in Ioc 0 (x / 2), g (x - z) ∂ν := by
    rw [← Iic_union_Ioc_eq_Iic (by positivity : (0 : ℝ) ≤ x / 2),
      setIntegral_union hd measurableSet_Ioc hint_g.integrableOn hint_g.integrableOn]
  have hIic0 : ∫ z in Iic (0 : ℝ), g (x - z) ∂ν ≤ c_ad⁻¹ * g x := by
    calc _ ≤ ∫ _z in Iic (0 : ℝ), c_ad⁻¹ * g x ∂ν :=
          setIntegral_mono_on hint_g.integrableOn (integrableOn_const (hs := measure_ne_top _ _))
            measurableSet_Iic fun z hz ↦ by
              rw [← div_eq_inv_mul]; exact (le_div_iff₀' hc_ad).mpr (had_sub z (mem_Iic.mp hz))
      _ = (c_ad⁻¹ * g x) * ν.real (Iic 0) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ (c_ad⁻¹ * g x) * 1 := by
          gcongr; exact (measureReal_mono (subset_univ _)).trans hν_univ
      _ = c_ad⁻¹ * g x := mul_one _
  have hIoc0 : ∫ z in Ioc 0 (x / 2), g (x - z) ∂ν ≤ Real.exp 2 * g x := by
    calc _ ≤ ∫ z in Ioc 0 (x / 2), (Real.exp 1 * g x) * Real.exp (lam * z) ∂ν :=
          setIntegral_mono_on hint_g.integrableOn (hint_exp.const_mul _).integrableOn
            measurableSet_Ioc hup_sub
      _ = (Real.exp 1 * g x) * ∫ z in Ioc 0 (x / 2), Real.exp (lam * z) ∂ν :=
          integral_const_mul _ _
      _ ≤ (Real.exp 1 * g x) * ∫ z, Real.exp (lam * z) ∂ν :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hint_exp (.of_forall fun _ ↦ (Real.exp_pos _).le))
            (by positivity)
      _ ≤ (Real.exp 1 * g x) * Real.exp 1 := by gcongr
      _ = Real.exp 2 * g x := by rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; ring
  rw [hsplit]; linarith [hIic0, hIoc0]

private lemma conv_k_ge_two_Iic_sum_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {α δ M c c₀ c_ad B₀ lam x ε₀ : ℝ} {n : ℕ}
    (hα_pos : 0 < α) (hM_pos : 0 < M) (hc_ad : 0 < c_ad) (hB₀ : 0 ≤ B₀)
    (hc_eq : c = M * (n : ℝ) ^ (1 / α)) (hc_c₀ : c₀ ≤ c) (hc_half : c ≤ x / 2)
    (hx_nn : 0 ≤ x) (hn1 : 1 ≤ n) (hB₀_half : B₀ / M ^ α ≤ 1 / 2)
    (hM_tail : (c_ad⁻¹ + Real.exp 2) * (B₀ / M ^ α) * 2 ≤ ε₀)
    (hjump : ∀ c' ≥ c₀, ∀ k ≥ 1, ∀ z ≥ c',
      ((μ.restrict (Ioi c')).convolutionPower k).real (Ioc z (z + δ)) ≤
        (B₀ / c' ^ α) ^ (k - 1) * μ.real (Ioc z (z + δ)))
    (hchernoff : ∀ m ≤ n,
      Integrable (fun z : ℝ ↦ Real.exp (lam * z)) ((μ.restrict (Iic c)).convolutionPower m) ∧
        ∫ z, Real.exp (lam * z) ∂((μ.restrict (Iic c)).convolutionPower m) ≤ Real.exp 1)
    (had_sub : ∀ z ≤ (0 : ℝ), c_ad * μ.real (Ioc (x - z) (x - z + δ)) ≤ μ.real (Ioc x (x + δ)))
    (hup_sub : ∀ z ∈ Ioc 0 (x / 2),
      μ.real (Ioc (x - z) (x - z + δ)) ≤
        (Real.exp 1 * μ.real (Ioc x (x + δ))) * Real.exp (lam * z)) :
    let μ₁ : Measure ℝ := μ.restrict (Iic c)
    let μ₂ : Measure ℝ := μ.restrict (Ioi c)
    ∑ k ∈ Finset.range (n - 1), (n.choose (k + 2) : ℝ) *
      ∫ z in Iic (x / 2),
        (μ₂.convolutionPower (k + 2)).real (Ioc (x - z) (x - z + δ))
          ∂(μ₁.convolutionPower (n - (k + 2))) ≤
      ε₀ * ((n : ℝ) * μ.real (Ioc x (x + δ))) := by
  intro μ₁ μ₂
  let g : ℝ → ℝ := fun u ↦ μ.real (Ioc u (u + δ)); let p : ℝ := B₀ / M ^ α
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hc_pow : c ^ α = M ^ α * (n : ℝ) := by
    rw [hc_eq, Real.mul_rpow hM_pos.le (Real.rpow_nonneg hn_pos.le _),
      ← Real.rpow_mul hn_pos.le, one_div_mul_cancel hα_pos.ne', Real.rpow_one]
  have hμ₁_univ : μ₁.real univ ≤ 1 := by
    rw [Measure.real, Measure.restrict_apply .univ, univ_inter]; exact prob_real_le_one _ _
  have h_k2_bound : ∀ k ∈ Finset.range (n - 1),
      (n.choose (k + 2) : ℝ) *
        ∫ z in Iic (x / 2), (μ₂.convolutionPower (k + 2)).real (Ioc (x - z) (x - z + δ))
          ∂(μ₁.convolutionPower (n - (k + 2))) ≤
        (n : ℝ) * g x * (c_ad⁻¹ + Real.exp 2) * p ^ (k + 1) := by
    intro k hk
    have hk_lt : k + 2 ≤ n := by have := Finset.mem_range.mp hk; omega
    let ν₁ := μ₁.convolutionPower (n - (k + 2))
    have hν₁_univ : ν₁.real univ ≤ 1 := by
      dsimp only [ν₁]; rw [convolutionPower_real_univ]
      exact pow_le_one₀ measureReal_nonneg hμ₁_univ
    obtain ⟨hi, hint⟩ := hchernoff (n - (k + 2)) (Nat.sub_le n (k + 2))
    have hIic_g := integral_Iic_half_g_sub_le hx_nn hc_ad hν₁_univ hi hint had_sub hup_sub
    have hpos_bc : 0 ≤ (B₀ / c ^ α) ^ (k + 1) :=
      pow_nonneg (div_nonneg hB₀ (by rw [hc_pow]; positivity)) _
    have h1 : ∫ z in Iic (x / 2),
        (μ₂.convolutionPower (k + 2)).real (Ioc (x - z) (x - z + δ)) ∂ν₁ ≤
        (B₀ / c ^ α) ^ (k + 1) * ((c_ad⁻¹ + Real.exp 2) * g x) := by
      calc _ ≤ ∫ z in Iic (x / 2), (B₀ / c ^ α) ^ (k + 1) * g (x - z) ∂ν₁ :=
            setIntegral_mono_on (integrable_measureReal_Ioc_sub _ ν₁ x δ).integrableOn
              ((integrable_measureReal_Ioc_sub μ ν₁ x δ).const_mul _).integrableOn
              measurableSet_Iic fun z hz ↦ by
                have hjp := hjump c hc_c₀ (k + 2) (by omega) (x - z)
                  (by linarith [mem_Iic.mp hz, hc_half])
                rwa [show k + 2 - 1 = k + 1 by omega] at hjp
        _ = (B₀ / c ^ α) ^ (k + 1) * ∫ z in Iic (x / 2), g (x - z) ∂ν₁ := integral_const_mul _ _
        _ ≤ (B₀ / c ^ α) ^ (k + 1) * ((c_ad⁻¹ + Real.exp 2) * g x) := by gcongr
    have hch_le : (n.choose (k + 2) : ℝ) * (B₀ / c ^ α) ^ (k + 1) ≤ (n : ℝ) * p ^ (k + 1) := by
      have hpow : (n.choose (k + 2) : ℝ) ≤ (n : ℝ) * (n : ℝ) ^ (k + 1) := by
        simpa only [pow_succ'] using (by exact_mod_cast Nat.choose_le_pow n (k + 2) :
          (n.choose (k + 2) : ℝ) ≤ (n : ℝ) ^ (k + 2))
      rw [hc_pow, div_pow, mul_pow]
      calc _ ≤ ((n : ℝ) * (n : ℝ) ^ (k + 1)) *
              (B₀ ^ (k + 1) / ((M ^ α) ^ (k + 1) * (n : ℝ) ^ (k + 1))) := by gcongr
        _ = (n : ℝ) * p ^ (k + 1) := by dsimp only [p]; rw [div_pow]; field_simp [hn_pos.ne']
    exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans <|
      (by ring : (n.choose (k + 2) : ℝ) * ((B₀ / c ^ α) ^ (k + 1) * ((c_ad⁻¹ + Real.exp 2) * g x)) =
        ((n.choose (k + 2) : ℝ) * (B₀ / c ^ α) ^ (k + 1)) * ((c_ad⁻¹ + Real.exp 2) * g x)).trans_le
      ((mul_le_mul_of_nonneg_right hch_le (by positivity)).trans_eq (by ring))
  have hp_nn : 0 ≤ p := div_nonneg hB₀ (Real.rpow_nonneg hM_pos.le _)
  have hgeom : ∑ k ∈ Finset.range (n - 1), p ^ (k + 1) ≤ p * 2 := by
    have hne : p ≠ 1 := by linarith
    rw [show ∑ k ∈ Finset.range (n - 1), p ^ (k + 1) =
        p * ∑ k ∈ Finset.range (n - 1), p ^ k from by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by rw [pow_succ'],
      geom_sum_eq hne (n - 1), show (p ^ (n - 1) - 1) / (p - 1) = (1 - p ^ (n - 1)) / (1 - p) by
        field_simp [sub_ne_zero.mpr hne, sub_ne_zero.mpr hne.symm]; ring]
    exact mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (by linarith)).mpr (by linarith [pow_nonneg hp_nn (n - 1)])) hp_nn
  calc _ ≤ ∑ k ∈ Finset.range (n - 1), (n : ℝ) * g x * (c_ad⁻¹ + Real.exp 2) * p ^ (k + 1) :=
        Finset.sum_le_sum h_k2_bound
    _ = (n : ℝ) * g x * (c_ad⁻¹ + Real.exp 2) * ∑ k ∈ Finset.range (n - 1), p ^ (k + 1) := by
        rw [Finset.mul_sum]
    _ ≤ (n : ℝ) * g x * (c_ad⁻¹ + Real.exp 2) * (p * 2) := by gcongr
    _ = ((c_ad⁻¹ + Real.exp 2) * p * 2) * ((n : ℝ) * g x) := by ring
    _ ≤ ε₀ * ((n : ℝ) * g x) := by gcongr

private lemma conv_k_eq_one_Iic_bounds {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {α δ M R c c_ad lam x ε₀ : ℝ} {n : ℕ}
    (hα : α ∈ Ioc (1 : ℝ) 2) (hmom : Integrable (fun y : ℝ ↦ |y| ^ α) μ)
    (hmean : ∫ y, y ∂μ = 0) (hM_pos : 0 < M) (hR_pos : 0 < R) (hc_ad : 0 < c_ad)
    (hε₀_pos : 0 < ε₀) (hε₀_le : ε₀ ≤ 1 / 8) (hn1 : 1 ≤ n)
    (hc_eq : c = M * (n : ℝ) ^ (1 / α)) (hlam_eq : lam = 1 / c)
    (hc_sub : c ≤ x - R * (n : ℝ) ^ (1 / α)) (hRn_half : R * (n : ℝ) ^ (1 / α) ≤ x / 2)
    (hq_n : (n : ℝ) * μ.real (Ioi c) ≤ ε₀)
    (hR_mom : (1 + c_ad⁻¹) * (2 : ℝ) ^ (2 - α) * (∫ y, |y| ^ α ∂μ) / R ^ α ≤ ε₀)
    (hR_exp : Real.exp 2 * Real.exp (-R / (2 * M)) ≤ ε₀)
    (hchernoff : Integrable (fun z : ℝ ↦ Real.exp (lam * z))
        ((μ.restrict (Iic c)).convolutionPower (n - 1)) ∧
        ∫ z, Real.exp (lam * z) ∂((μ.restrict (Iic c)).convolutionPower (n - 1)) ≤ Real.exp 1)
    (hins_mid : ∀ z ∈ Icc (-(R * (n : ℝ) ^ (1 / α))) (R * (n : ℝ) ^ (1 / α)),
      (1 - ε₀) * μ.real (Ioc x (x + δ)) ≤ μ.real (Ioc (x - z) (x - z + δ)) ∧
        μ.real (Ioc (x - z) (x - z + δ)) ≤ (1 + ε₀) * μ.real (Ioc x (x + δ)))
    (had_left : ∀ z ∈ Iio (-(R * (n : ℝ) ^ (1 / α))),
      c_ad * μ.real (Ioc (x - z) (x - z + δ)) ≤ μ.real (Ioc x (x + δ)))
    (hup_right : ∀ z ∈ Ioc (R * (n : ℝ) ^ (1 / α)) (x / 2),
      μ.real (Ioc (x - z) (x - z + δ)) ≤
        Real.exp 1 * Real.exp ((lam / 2) * z) * μ.real (Ioc x (x + δ))) :
    let μ₁ : Measure ℝ := μ.restrict (Iic c)
    let μ₂ : Measure ℝ := μ.restrict (Ioi c)
    (1 - 3 * ε₀) * μ.real (Ioc x (x + δ)) ≤
        (μ₁.convolutionPower (n - 1) ∗ μ₂.convolutionPower 1).real (Ioc x (x + δ)) ∧
      ∫ z in Iic (x / 2), μ₂.real (Ioc (x - z) (x - z + δ)) ∂(μ₁.convolutionPower (n - 1)) ≤
        (1 + 3 * ε₀) * μ.real (Ioc x (x + δ)) := by
  intro μ₁ μ₂
  let g : ℝ → ℝ := fun u ↦ μ.real (Ioc u (u + δ)); let Mα : ℝ := ∫ y, |y| ^ α ∂μ
  let q : ℝ := μ.real (Ioi c); let ν₁ : Measure ℝ := μ₁.convolutionPower (n - 1)
  let Rn : ℝ := R * (n : ℝ) ^ (1 / α)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hα_pos : 0 < α := by linarith [hα.1]
  have hRn_pos : 0 < Rn := mul_pos hR_pos (Real.rpow_pos_of_pos hn_pos _)
  have hν₁_tail : ν₁.real {z : ℝ | Rn ≤ |z|} ≤ (2 : ℝ) ^ (2 - α) * Mα / R ^ α := by
    have hle1 : ν₁.real {z : ℝ | Rn ≤ |z|} ≤ (μ.convolutionPower (n - 1)).real {z : ℝ | Rn ≤ |z|} :=
      ENNReal.toReal_mono (measure_ne_top _ _) (convolutionPower_mono Measure.restrict_le_self _ _)
    have hvbe := convolutionPower_abs_rpow_le_of_centered hα hmom hmean (n - 1) hRn_pos
    rw [show Rn ^ α = R ^ α * (n : ℝ) by
      dsimp only [Rn]; rw [Real.mul_rpow hR_pos.le (Real.rpow_nonneg hn_pos.le _),
        ← Real.rpow_mul hn_pos.le, one_div_mul_cancel hα_pos.ne', Real.rpow_one]] at hvbe
    have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n 1)
    calc _ ≤ (2 : ℝ) ^ (2 - α) * ((n - 1 : ℕ) : ℝ) * Mα / (R ^ α * (n : ℝ)) := hle1.trans hvbe
      _ ≤ (2 : ℝ) ^ (2 - α) * (n : ℝ) * Mα / (R ^ α * (n : ℝ)) := by gcongr
      _ = (2 : ℝ) ^ (2 - α) * Mα / R ^ α := by field_simp [hn_pos.ne']
  have hν₁_tail_eps : ν₁.real {z : ℝ | Rn ≤ |z|} ≤ ε₀ := by
    have h1c : (2 : ℝ) ^ (2 - α) * Mα / R ^ α ≤ (1 + c_ad⁻¹) * (2 : ℝ) ^ (2 - α) * Mα / R ^ α := by
      have hnon : 0 ≤ (2 : ℝ) ^ (2 - α) * Mα / R ^ α := by positivity
      calc _ = 1 * ((2 : ℝ) ^ (2 - α) * Mα / R ^ α) := (one_mul _).symm
        _ ≤ (1 + c_ad⁻¹) * ((2 : ℝ) ^ (2 - α) * Mα / R ^ α) :=
          mul_le_mul_of_nonneg_right (by linarith [inv_pos.mpr hc_ad]) hnon
        _ = _ := by ring
    exact hν₁_tail.trans (h1c.trans hR_mom)
  have hμ₁_univ_le1 : μ₁.real univ ≤ 1 := by
    rw [Measure.real, Measure.restrict_apply .univ, univ_inter]; exact prob_real_le_one _ _
  have hν₁_univ_le1 : ν₁.real univ ≤ 1 := by
    rw [show ν₁.real univ = (μ₁.real univ) ^ (n - 1) from convolutionPower_real_univ μ₁ (n - 1)]
    exact pow_le_one₀ measureReal_nonneg hμ₁_univ_le1
  have hν₁_univ_lb : 1 - ε₀ ≤ ν₁.real univ := by
    have hμ₁_univ : 1 - q ≤ μ₁.real univ := by
      have hdisj : Disjoint (Iic c) (Ioi c) :=
        disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge (mem_Iic.mp h1) h2
      have huniv : μ.real univ = μ.real (Iic c) + μ.real (Ioi c) := by
        rw [← Iic_union_Ioi, measureReal_union hdisj measurableSet_Ioi
          (measure_ne_top μ _) (measure_ne_top μ _)]
      have hμ₁_eq : μ₁.real univ = μ.real (Iic c) := by
        rw [Measure.real, Measure.restrict_apply MeasurableSet.univ, univ_inter]; rfl
      linarith [probReal_univ (μ := μ)]
    have hbern : 1 - ((n - 1 : ℕ) : ℝ) * q ≤ (1 - q) ^ (n - 1) := by
      have h := one_add_mul_le_pow
        (by linarith [prob_real_le_one μ (Ioi c)] : (-2 : ℝ) ≤ -q) (n - 1)
      rwa [show (1 : ℝ) + -q = 1 - q by ring,
        show (1 : ℝ) + ((n - 1 : ℕ) : ℝ) * -q = 1 - ((n - 1 : ℕ) : ℝ) * q by ring] at h
    have hnq_le : ((n - 1 : ℕ) : ℝ) * q ≤ ε₀ :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le n 1)) measureReal_nonneg).trans hq_n
    rw [show ν₁.real univ = (μ₁.real univ) ^ (n - 1) from convolutionPower_real_univ μ₁ (n - 1)]
    exact (by linarith : 1 - ε₀ ≤ 1 - ((n - 1 : ℕ) : ℝ) * q).trans
      (hbern.trans (pow_le_pow_left₀ (by linarith [prob_real_le_one μ (Ioi c)]) hμ₁_univ _))
  have hint_k1 := integrable_measureReal_Ioc_sub μ₂ ν₁ x δ
  have hk1_mid_eq : ∀ z ∈ Icc (-Rn) Rn, μ₂.real (Ioc (x - z) (x - z + δ)) = g (x - z) := by
    intro z hz
    have hsub : Ioc (x - z) (x - z + δ) ⊆ Ioi c := fun w hw ↦
      lt_of_le_of_lt (hc_sub.trans (by linarith [hz.2])) hw.1
    dsimp only [μ₂, g]
    rw [Measure.real, Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr hsub]; rfl
  refine ⟨?_, ?_⟩
  · rw [Measure.convolutionPower_one, Measure.conv_comm, conv_measureReal_Ioc_eq_integral]
    have hnonneg : 0 ≤ ∫ z in (Icc (-Rn) Rn)ᶜ, μ₂.real (Ioc (x - z) (x - z + δ)) ∂ν₁ :=
      setIntegral_nonneg measurableSet_Icc.compl fun _ _ ↦ measureReal_nonneg
    have hsplit := integral_add_compl (measurableSet_Icc (a := -Rn) (b := Rn)) hint_k1
    have hmass : 1 - 2 * ε₀ ≤ ν₁.real (Icc (-Rn) Rn) := by
      have huniv : ν₁.real univ = ν₁.real (Icc (-Rn) Rn) + ν₁.real (Icc (-Rn) Rn)ᶜ := by
        rw [← union_compl_self (Icc (-Rn) Rn), measureReal_union disjoint_compl_right
          measurableSet_Icc.compl (measure_ne_top _ _) (measure_ne_top _ _)]
      have hsub : (Icc (-Rn) Rn)ᶜ ⊆ {z : ℝ | Rn ≤ |z|} := fun z hz ↦ by
        simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hz
        change Rn ≤ |z|
        rcases hz with hlt | hgt
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; exact hgt.le
      have htail' := (measureReal_mono hsub).trans hν₁_tail_eps
      linarith
    have hgx_nn : 0 ≤ g x := measureReal_nonneg
    have hmid_lb : (1 - 3 * ε₀) * g x ≤
        ∫ z in Icc (-Rn) Rn, μ₂.real (Ioc (x - z) (x - z + δ)) ∂ν₁ := by
      calc _ ≤ ((1 - 2 * ε₀) * (1 - ε₀)) * g x :=
            mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ε₀]) hgx_nn
        _ ≤ ((1 - ε₀) * g x) * ν₁.real (Icc (-Rn) Rn) :=
            (mul_le_mul_of_nonneg_left hmass (mul_nonneg (by linarith [hε₀_le]) hgx_nn)).trans_eq'
              (by ring)
        _ = ∫ _z in Icc (-Rn) Rn, (1 - ε₀) * g x ∂ν₁ := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ z in Icc (-Rn) Rn, μ₂.real (Ioc (x - z) (x - z + δ)) ∂ν₁ :=
            setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
              hint_k1.integrableOn measurableSet_Icc fun z hz ↦ by
                rw [hk1_mid_eq z hz]; exact (hins_mid z hz).1
    linarith
  · have hIic_split_k1 :
        ∫ z in Iic (x / 2), μ₂.real (Ioc (x - z) (x - z + δ)) ∂ν₁ =
          (∫ z in Iio (-Rn), μ₂.real (Ioc (x - z) (x - z + δ)) ∂ν₁) +
          (∫ z in Icc (-Rn) Rn, μ₂.real (Ioc (x - z) (x - z + δ)) ∂ν₁) +
          ∫ z in Ioc Rn (x / 2), μ₂.real (Ioc (x - z) (x - z + δ)) ∂ν₁ := by
      have hd1 : Disjoint (Iio (-Rn)) (Icc (-Rn) Rn) :=
        disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 (mem_Iio.mp h1)
      have hd2 : Disjoint (Iic Rn) (Ioc Rn (x / 2)) :=
        disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge (mem_Iic.mp h1) h2.1
      rw [← Iic_union_Ioc_eq_Iic hRn_half,
        setIntegral_union hd2 measurableSet_Ioc hint_k1.integrableOn hint_k1.integrableOn,
        ← Iio_union_Icc_eq_Iic (by linarith : -Rn ≤ Rn),
        setIntegral_union hd1 measurableSet_Icc hint_k1.integrableOn hint_k1.integrableOn]
    have hleft : ∫ z in Iio (-Rn), μ₂.real (Ioc (x - z) (x - z + δ)) ∂ν₁ ≤ ε₀ * g x := by
      have hpt : ∀ z ∈ Iio (-Rn), μ₂.real (Ioc (x - z) (x - z + δ)) ≤ c_ad⁻¹ * g x := fun z hz ↦
        (ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_le_self _)).trans
          ((le_div_iff₀' hc_ad).mpr (had_left z hz) |> le_trans <| by rw [div_eq_inv_mul])
      have hsub : Iio (-Rn) ⊆ {z : ℝ | Rn ≤ |z|} := fun z hz ↦ by
        change Rn ≤ |z|
        rw [abs_of_neg (by linarith [mem_Iio.mp hz, hRn_pos])]; linarith [mem_Iio.mp hz]
      calc _ ≤ ∫ _z in Iio (-Rn), c_ad⁻¹ * g x ∂ν₁ :=
            setIntegral_mono_on hint_k1.integrableOn
              (integrableOn_const (hs := measure_ne_top _ _)) measurableSet_Iio hpt
        _ = (c_ad⁻¹ * g x) * ν₁.real (Iio (-Rn)) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ (c_ad⁻¹ * g x) * ((2 : ℝ) ^ (2 - α) * Mα / R ^ α) := by
            gcongr; exact (measureReal_mono hsub).trans hν₁_tail
        _ ≤ ε₀ * g x := by
            have h1 : c_ad⁻¹ * ((2 : ℝ) ^ (2 - α) * Mα / R ^ α) ≤ ε₀ := by
              calc _ ≤ (1 + c_ad⁻¹) * ((2 : ℝ) ^ (2 - α) * Mα / R ^ α) :=
                    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
                _ = (1 + c_ad⁻¹) * (2 : ℝ) ^ (2 - α) * Mα / R ^ α := by ring
                _ ≤ ε₀ := hR_mom
            exact (mul_le_mul_of_nonneg_right h1 measureReal_nonneg).trans_eq' (by ring)
    have hmid : ∫ z in Icc (-Rn) Rn, μ₂.real (Ioc (x - z) (x - z + δ)) ∂ν₁ ≤ (1 + ε₀) * g x :=
      calc _ ≤ ∫ _z in Icc (-Rn) Rn, (1 + ε₀) * g x ∂ν₁ :=
            setIntegral_mono_on hint_k1.integrableOn
              (integrableOn_const (hs := measure_ne_top _ _)) measurableSet_Icc fun z hz ↦ by
                rw [hk1_mid_eq z hz]; exact (hins_mid z hz).2
        _ = ((1 + ε₀) * g x) * ν₁.real (Icc (-Rn) Rn) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ (1 + ε₀) * g x := mul_le_of_le_one_right (by positivity)
            ((measureReal_mono (subset_univ _)).trans hν₁_univ_le1)
    have hright : ∫ z in Ioc Rn (x / 2), μ₂.real (Ioc (x - z) (x - z + δ)) ∂ν₁ ≤ ε₀ * g x := by
      have hpt : ∀ z ∈ Ioc Rn (x / 2), μ₂.real (Ioc (x - z) (x - z + δ)) ≤
          (Real.exp 1 * Real.exp (-R / (2 * M)) * g x) * Real.exp (lam * z) := fun z hz ↦ by
        have h1 : μ₂.real (Ioc (x - z) (x - z + δ)) ≤ g (x - z) :=
          ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_le_self _)
        have hlam_Rn : (lam / 2) * Rn = R / (2 * M) := by
          rw [hlam_eq, hc_eq]; dsimp only [Rn]
          field_simp [hM_pos.ne', (Real.rpow_pos_of_pos hn_pos (1 / α)).ne']
        have h4 : (lam / 2) * z ≤ lam * z - R / (2 * M) := by
          linarith [mul_le_mul_of_nonneg_left hz.1.le (by rw [hlam_eq, hc_eq]; positivity :
            0 ≤ lam / 2)]
        have h5 : Real.exp ((lam / 2) * z) ≤ Real.exp (-R / (2 * M)) * Real.exp (lam * z) := by
          rw [← Real.exp_add, neg_div]; exact Real.exp_le_exp.mpr (by linarith)
        calc _ ≤ g (x - z) := h1
          _ ≤ Real.exp 1 * Real.exp ((lam / 2) * z) * g x := hup_right z hz
          _ ≤ Real.exp 1 * (Real.exp (-R / (2 * M)) * Real.exp (lam * z)) * g x := by gcongr
          _ = (Real.exp 1 * Real.exp (-R / (2 * M)) * g x) * Real.exp (lam * z) := by ring
      calc _ ≤ ∫ z in Ioc Rn (x / 2),
              (Real.exp 1 * Real.exp (-R / (2 * M)) * g x) * Real.exp (lam * z) ∂ν₁ :=
            setIntegral_mono_on hint_k1.integrableOn (hchernoff.1.const_mul _).integrableOn
              measurableSet_Ioc hpt
        _ = (Real.exp 1 * Real.exp (-R / (2 * M)) * g x) *
              ∫ z in Ioc Rn (x / 2), Real.exp (lam * z) ∂ν₁ := integral_const_mul _ _
        _ ≤ (Real.exp 1 * Real.exp (-R / (2 * M)) * g x) * ∫ z, Real.exp (lam * z) ∂ν₁ :=
            mul_le_mul_of_nonneg_left
              (setIntegral_le_integral hchernoff.1 (.of_forall fun _ ↦ (Real.exp_pos _).le))
              (by positivity)
        _ ≤ (Real.exp 1 * Real.exp (-R / (2 * M)) * g x) * Real.exp 1 := by
            gcongr; exact hchernoff.2
        _ = (Real.exp 2 * Real.exp (-R / (2 * M))) * g x := by
            rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; ring
        _ ≤ ε₀ * g x := by gcongr
    rw [hIic_split_k1]; linarith [hleft, hmid, hright]

/-- Uniform local large-deviation asymptotics in the linear region $x \ge \theta n$ for centered
random walks with finite $\alpha$-th moment ($\alpha \in (1, 2]$) and scale-$x^{1/\alpha}$
local insensitivity (Denisov, Dieker, and Shneer 2008). -/
theorem tendsto_convolutionPower_div_of_centered_rpow_moment
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α δ θ : ℝ}
    (hα : α ∈ Ioc (1 : ℝ) 2) (hθ : 0 < θ)
    (hmom : Integrable (fun y : ℝ ↦ |y| ^ α) μ)
    (hmean : ∫ y, y ∂μ = 0)
    (hllt : IsLocalLongTailed μ δ)
    (had : Asymptotics.IsAlmostDecreasing (fun x ↦ μ.real (Ioc x (x + δ))))
    (hclass : Asymptotics.IsSubexponentialDensity
        (fun x ↦ x ^ α * μ.real (Ioc x (x + δ))) ∨
      Asymptotics.IsORegularlyVarying (fun x ↦ x ^ α * μ.real (Ioc x (x + δ))))
    (hinsens : Tendsto (fun x : ℝ ↦ ⨆ y ∈ Icc (-(x ^ (1 / α))) (x ^ (1 / α)),
      ‖μ.real (Ioc (x - y) (x - y + δ)) / μ.real (Ioc x (x + δ)) - 1‖ₑ) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ⨆ x ∈ Ici (θ * (n : ℝ)),
      ‖(μ.convolutionPower n).real (Ioc x (x + δ)) /
        ((n : ℝ) * μ.real (Ioc x (x + δ))) - 1‖ₑ) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]; intro r hr
  let ε : ℝ := (min r 1).toReal
  have hmin_top : min r 1 < ⊤ := lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top
  have hε_pos : 0 < ε := ENNReal.toReal_pos (lt_min hr zero_lt_one).ne' hmin_top.ne
  have hε_le_r : ENNReal.ofReal ε ≤ r := by
    dsimp only [ε]; rw [ENNReal.ofReal_toReal hmin_top.ne]; exact min_le_left _ _
  let ε₀ : ℝ := ε / 8; have hε₀_pos : 0 < ε₀ := by positivity
  have hε₀_le : ε₀ ≤ 1 / 8 := by
    have : ε ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (min_le_right r 1)
    dsimp only [ε₀]; linarith
  let g : ℝ → ℝ := fun u ↦ μ.real (Ioc u (u + δ)); let Mα : ℝ := ∫ y, |y| ^ α ∂μ
  have hMα_nn : 0 ≤ Mα := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) α
  have hα_pos : 0 < α := by linarith [hα.1]
  have hmom_Ioi : IntegrableOn (fun y : ℝ ↦ y ^ α) (Ioi 0) μ :=
    hmom.integrableOn.congr_fun (fun y hy ↦ by dsimp only; rw [abs_of_pos hy]) measurableSet_Ioi
  obtain ⟨B₀, hB₀, c₀, hc₀, hjump⟩ :=
    exists_convolutionPower_restrict_Ioi_le hllt had hα_pos hmom_Ioi hclass
  obtain ⟨c_ad, hc_ad, x_ad, _, h_ad⟩ := had.2
  obtain ⟨x_pos, hx_pos⟩ := eventually_atTop.mp hllt.eventually_measureReal_pos
  let M_pow : ℝ := max 1 (max (2 * B₀) (max (2 * Mα) (2 * (c_ad⁻¹ + Real.exp 2) * B₀ / ε₀ + 1)))
  let M : ℝ := M_pow ^ (1 / α)
  have hM_pos : 0 < M :=
    lt_of_lt_of_le zero_lt_one (Real.one_le_rpow (le_max_left _ _) (by positivity))
  have hM_pow : M ^ α = M_pow := by
    dsimp only [M]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα_pos.ne', Real.rpow_one]
  have hB₀_half : B₀ / M ^ α ≤ 1 / 2 := by
    have h2B : 2 * B₀ ≤ M ^ α := hM_pow ▸ ((le_max_left _ _).trans (le_max_right _ _))
    rw [div_le_iff₀ (by positivity)]; linarith
  have hMα_half : 2 * Mα / M ^ α ≤ 1 := (div_le_one (by positivity)).mpr
    (hM_pow ▸ ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hM_tail : (c_ad⁻¹ + Real.exp 2) * (B₀ / M ^ α) * 2 ≤ ε₀ := by
    have hC₀ : 2 * (c_ad⁻¹ + Real.exp 2) * B₀ / ε₀ + 1 ≤ M ^ α :=
      hM_pow ▸ (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    rw [show (c_ad⁻¹ + Real.exp 2) * (B₀ / M ^ α) * 2 = (2 * (c_ad⁻¹ + Real.exp 2) * B₀) / M ^ α
      by ring, div_le_iff₀ (by positivity)]
    exact ((div_le_iff₀ hε₀_pos).mp (by linarith)).trans_eq (mul_comm _ _)
  have hexp_lim : Tendsto (fun R : ℝ ↦ Real.exp (-R / (2 * M))) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.atTop_div_const (mul_pos two_pos hM_pos)))).congr fun R ↦ by
        simp only [Function.comp_def, id_eq, neg_div]
  have hR_ev : ∀ᶠ R : ℝ in atTop,
      1 ≤ R ∧ (1 + c_ad⁻¹) * (2 : ℝ) ^ (2 - α) * Mα / R ^ α ≤ ε₀ ∧
        Real.exp 2 * Real.exp (-R / (2 * M)) ≤ ε₀ := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      (tendsto_rpow_atTop hα_pos).eventually_ge_atTop
        ((1 + c_ad⁻¹) * (2 : ℝ) ^ (2 - α) * Mα / ε₀ + 1),
      hexp_lim.eventually_le_const (div_pos hε₀_pos (Real.exp_pos 2))] with R hR1 hR2 hR3
    refine ⟨hR1, ?_, (le_div_iff₀' (Real.exp_pos 2)).mp hR3⟩
    have hR_pos : 0 < R ^ α := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hR1) α
    exact (div_le_iff₀ hR_pos).mpr (by
      linarith [(div_le_iff₀ hε₀_pos).mp (by linarith :
        (1 + c_ad⁻¹) * (2 : ℝ) ^ (2 - α) * Mα / ε₀ ≤ R ^ α)])
  obtain ⟨R, hR_ge1, hR_mom, hR_exp⟩ := hR_ev.exists
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  let η₁ : ℝ := min 1 (θ ^ (1 / α) / (2 * M))
  have hη₁ : 0 < η₁ := lt_min zero_lt_one (by positivity)
  obtain ⟨x₁, _, hup⟩ := step_walk_upper hα.1 hllt hinsens hη₁
  let η₂ : ℝ := θ ^ (1 / α) / (4 * M); let K : ℝ := R * θ ^ (-(1 / α))
  obtain ⟨x₂, _, hlow⟩ := step_walk_lower hα.1 hllt had hinsens (by positivity : 0 < η₂)
  obtain ⟨x_K, _, hK⟩ := exists_insens_mul_bound hα.1 hllt hinsens (by positivity : 0 ≤ K) hε₀_pos
  have hβ_pos : 0 < 1 - 1 / α := by have := (div_lt_one hα_pos).mpr hα.1; linarith
  have hn_pow_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / α)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 1 / α)).comp tendsto_natCast_atTop_atTop
  have hneg_pow_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / α - 1)) atTop (𝓝 0) := by
    simpa only [neg_sub, Function.comp_def] using
      (tendsto_rpow_neg_atTop hβ_pos).comp tendsto_natCast_atTop_atTop
  have hθn_top : Tendsto (fun n : ℕ ↦ θ * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hθ
  have htail_lim : Tendsto (fun n : ℕ ↦ (1 + Real.exp 1) * Real.exp 1 *
      Real.exp (-(θ ^ (1 / α) / (4 * M)) * (θ * (n : ℝ)) ^ (1 - 1 / α))) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n : ℕ ↦ (θ ^ (1 / α) / (4 * M)) * (θ * (n : ℝ)) ^ (1 - 1 / α))
        atTop atTop := ((tendsto_rpow_atTop hβ_pos).comp hθn_top).const_mul_atTop (by positivity)
    simpa only [mul_zero, Function.comp_def] using (Real.tendsto_exp_atBot.comp (by
      simpa only [neg_mul, Function.comp_def] using tendsto_neg_atTop_atBot.comp hmul)).const_mul
        ((1 + Real.exp 1) * Real.exp 1)
  have hMR_lim : Tendsto (fun n : ℕ ↦ 2 * (M + R) * (n : ℝ) ^ (1 / α - 1)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hneg_pow_zero.const_mul (2 * (M + R))
  have hq_lim := tendsto_mul_measureReal_Ioi_rpow_zero hα_pos hM_pos hmom
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    (hn_pow_top.const_mul_atTop hM_pos).eventually_ge_atTop c₀, hMR_lim.eventually_le_const hθ,
    hθn_top.eventually_ge_atTop (2 * x₁), hθn_top.eventually_ge_atTop x₂,
    hθn_top.eventually_ge_atTop (2 * x_ad), hθn_top.eventually_ge_atTop x_K,
    hθn_top.eventually_ge_atTop (2 * x_pos), hq_lim.eventually_le_const hε₀_pos,
    htail_lim.eventually_le_const hε₀_pos]
    with n hn1 hc₀_n hMR_n hx1_n hx2_n hxad_n hxK_n hxp_n hq_n htail_n
  refine le_trans (iSup₂_le fun x hx ↦ ?_) hε_le_r
  have hxn : θ * (n : ℝ) ≤ x := mem_Ici.mp hx
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hx_pos' : 0 < x := lt_of_lt_of_le (mul_pos hθ hn_pos) hxn
  have hxx1 : x₁ ≤ x := by linarith [hx1_n.trans hxn]
  have hxx2 : x₂ ≤ x := hx2_n.trans hxn
  have hxxad : x_ad ≤ x := by linarith [hxad_n.trans hxn]
  have hxxK : x_K ≤ x := hxK_n.trans hxn
  have hxxpos : x_pos ≤ x := by linarith [hxp_n.trans hxn]
  have hgx_pos : 0 < g x := hx_pos x hxxpos
  have hngx_pos : 0 < (n : ℝ) * g x := mul_pos hn_pos hgx_pos
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hε_pos.le]
  let c : ℝ := M * (n : ℝ) ^ (1 / α); let lam : ℝ := 1 / c
  let μ₁ : Measure ℝ := μ.restrict (Iic c); let μ₂ : Measure ℝ := μ.restrict (Ioi c)
  have hc_pos : 0 < c := mul_pos hM_pos (Real.rpow_pos_of_pos hn_pos _)
  have hlam_pos : 0 < lam := by positivity
  have hμ_eq : μ = μ₁ + μ₂ := by
    have hd : Disjoint (Iic c) (Ioi c) :=
      disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge (mem_Iic.mp h1) h2
    dsimp only [μ₁, μ₂]
    rw [← Measure.restrict_union hd measurableSet_Ioi, Iic_union_Ioi, Measure.restrict_univ]
  have hMR_le : (M + R) * (n : ℝ) ^ (1 / α) ≤ x / 2 := by
    have heq : (n : ℝ) ^ (1 / α) = (n : ℝ) ^ (1 / α - 1) * (n : ℝ) := by
      rw [← Real.rpow_add_one hn_pos.ne', sub_add_cancel]
    have hMR' : 2 * (M + R) * (n : ℝ) ^ (1 / α - 1) ≤ θ := by simpa only [mul_zero] using hMR_n
    calc (M + R) * (n : ℝ) ^ (1 / α) = (M + R) * (n : ℝ) ^ (1 / α - 1) * (n : ℝ) := by
          rw [heq]; ring
      _ ≤ (θ / 2) * (n : ℝ) := by gcongr; linarith
      _ ≤ x / 2 := by linarith
  have hc_half : c ≤ x / 2 :=
    (mul_le_mul_of_nonneg_right (by linarith [hR_pos]) (Real.rpow_nonneg hn_pos.le _)).trans hMR_le
  have hRn_half : R * (n : ℝ) ^ (1 / α) ≤ x / 2 :=
    (mul_le_mul_of_nonneg_right (by linarith [hM_pos]) (Real.rpow_nonneg hn_pos.le _)).trans hMR_le
  have hc_sub : c ≤ x - R * (n : ℝ) ^ (1 / α) := by
    have : c + R * (n : ℝ) ^ (1 / α) = (M + R) * (n : ℝ) ^ (1 / α) := by dsimp only [c]; ring
    linarith [hMR_le]
  have hn_xK : (n : ℝ) ^ (1 / α) ≤ θ ^ (-(1 / α)) * x ^ (1 / α) := by
    calc (n : ℝ) ^ (1 / α) ≤ (θ⁻¹ * x) ^ (1 / α) := Real.rpow_le_rpow hn_pos.le
          (by rw [inv_mul_eq_div, le_div_iff₀' hθ]; exact hxn) (by positivity)
      _ = θ ^ (-(1 / α)) * x ^ (1 / α) := by
          rw [Real.mul_rpow (inv_nonneg.mpr hθ.le) hx_pos'.le, Real.inv_rpow hθ.le,
            Real.rpow_neg hθ.le]
  have hRn_xK : R * (n : ℝ) ^ (1 / α) ≤ K * x ^ (1 / α) := by
    dsimp only [K]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hn_xK hR_pos.le
  have hexp_tail : (1 + Real.exp 1) * Real.exp 1 * Real.exp (-lam * (x / 2)) ≤ ε₀ * g x := by
    have hlam_x : (θ ^ (1 / α) / M) * x ^ (1 - 1 / α) ≤ lam * x := by
      have h1 : M * (n : ℝ) ^ (1 / α) ≤ M * θ ^ (-(1 / α)) * x ^ (1 / α) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hn_xK hM_pos.le
      have h2 : (M * θ ^ (-(1 / α)) * x ^ (1 / α))⁻¹ ≤ lam := by
        simpa only [lam, one_div] using inv_anti₀ hc_pos h1
      have h3 : (M * θ ^ (-(1 / α)) * x ^ (1 / α))⁻¹ = (θ ^ (1 / α) / M) * x ^ (-(1 / α)) := by
        rw [Real.rpow_neg hθ.le, Real.rpow_neg hx_pos'.le]
        field_simp [hM_pos.ne', (Real.rpow_pos_of_pos hθ (1 / α)).ne',
          (Real.rpow_pos_of_pos hx_pos' (1 / α)).ne']
      calc _ = (θ ^ (1 / α) / M) * x ^ (-(1 / α)) * x := by
            rw [mul_assoc, ← Real.rpow_add_one hx_pos'.ne', neg_add_eq_sub]
        _ ≤ lam * x := mul_le_mul_of_nonneg_right (h3 ▸ h2) hx_pos'.le
    have hexp_cmp : -(lam * (x / 2)) ≤
        -(θ ^ (1 / α) / (4 * M)) * (θ * (n : ℝ)) ^ (1 - 1 / α) + -η₂ * x ^ (1 - 1 / α) := by
      have hlam_half : θ ^ (1 / α) / (2 * M) * x ^ (1 - 1 / α) ≤ lam * (x / 2) :=
        (div_le_div_of_nonneg_right hlam_x zero_le_two).trans_eq (by ring) |>.trans_eq' (by ring)
      have h24 : (θ ^ (1 / α) / (4 * M)) * (θ * (n : ℝ)) ^ (1 - 1 / α) ≤
          (θ ^ (1 / α) / (4 * M)) * x ^ (1 - 1 / α) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hxn hβ_pos.le) (by positivity)
      have h2_eq : θ ^ (1 / α) / (2 * M) * x ^ (1 - 1 / α) =
          (θ ^ (1 / α) / (4 * M)) * x ^ (1 - 1 / α) + η₂ * x ^ (1 - 1 / α) := by
        dsimp only [η₂]; ring
      linarith
    have hexp_split : Real.exp (-lam * (x / 2)) ≤
        Real.exp (-(θ ^ (1 / α) / (4 * M)) * (θ * (n : ℝ)) ^ (1 - 1 / α)) *
          Real.exp (-η₂ * x ^ (1 - 1 / α)) := by
      rw [← Real.exp_add, neg_mul]; exact Real.exp_le_exp.mpr hexp_cmp
    calc _ ≤ (1 + Real.exp 1) * Real.exp 1 *
            (Real.exp (-(θ ^ (1 / α) / (4 * M)) * (θ * (n : ℝ)) ^ (1 - 1 / α)) * g x) := by
          gcongr
          exact hexp_split.trans (mul_le_mul_of_nonneg_left (hlow x hxx2) (Real.exp_pos _).le)
      _ ≤ ε₀ * g x := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right htail_n measureReal_nonneg
  have hexp_half_z : ∀ z : ℝ, 0 ≤ z →
      Real.exp (η₁ * (z / x ^ (1 / α) + 1)) ≤ Real.exp 1 * Real.exp ((lam / 2) * z) := fun z hz ↦ by
    have hxθ' : θ ^ (1 / α) * (n : ℝ) ^ (1 / α) ≤ x ^ (1 / α) := by
      rw [← Real.mul_rpow hθ.le hn_pos.le]
      exact Real.rpow_le_rpow (by positivity) hxn (by positivity)
    have h1 : η₁ / x ^ (1 / α) ≤ lam / 2 := by
      calc _ ≤ (θ ^ (1 / α) / (2 * M)) / (θ ^ (1 / α) * (n : ℝ) ^ (1 / α)) :=
            div_le_div₀ (by positivity) (min_le_right _ _) (by positivity) hxθ'
        _ = lam / 2 := by
            dsimp only [lam, c]; field_simp [(Real.rpow_pos_of_pos hθ (1 / α)).ne',
              (Real.rpow_pos_of_pos hn_pos (1 / α)).ne', hM_pos.ne']
    rw [mul_add, mul_one, add_comm, Real.exp_add]
    exact mul_le_mul (Real.exp_le_exp.mpr (min_le_left _ _))
      (Real.exp_le_exp.mpr (by
        rw [show η₁ * (z / x ^ (1 / α)) = (η₁ / x ^ (1 / α)) * z by ring]
        exact mul_le_mul_of_nonneg_right h1 hz)) (Real.exp_pos _).le (Real.exp_pos _).le
  have hchernoff : ∀ m ≤ n,
      Integrable (fun z : ℝ ↦ Real.exp (lam * z)) (μ₁.convolutionPower m) ∧
        ∫ z, Real.exp (lam * z) ∂(μ₁.convolutionPower m) ≤ Real.exp 1 ∧
        ∀ u : ℝ, (μ₁.convolutionPower m).real (Ioi u) ≤ Real.exp 1 * Real.exp (-lam * u) :=
    fun m hm ↦ by
      obtain ⟨hi, hint, htail⟩ := chernoff_convolutionPower_le hα hmom hmean hM_pos hn1 hm
      have hexp_le1 : Real.exp (2 * Mα / M ^ α) ≤ Real.exp 1 := Real.exp_le_exp.mpr hMα_half
      exact ⟨hi, hint.trans hexp_le1, fun u ↦
        (htail u).trans (mul_le_mul_of_nonneg_right hexp_le1 (Real.exp_pos _).le)⟩
  have hμ₂_univ : μ₂.real univ = μ.real (Ioi c) := by
    dsimp only [μ₂]; rw [Measure.real, Measure.restrict_apply MeasurableSet.univ, univ_inter]; rfl
  have hnq_le1 : (n : ℝ) * μ₂.real univ ≤ 1 := (hμ₂_univ ▸ hq_n).trans (by linarith [hε₀_le])
  have hsum_k2 := conv_k_ge_two_Iic_sum_le hα_pos hM_pos hc_ad hB₀.le rfl hc₀_n hc_half
    hx_pos'.le hn1 hB₀_half hM_tail hjump (fun m hm ↦ ⟨(hchernoff m hm).1, (hchernoff m hm).2.1⟩)
    (fun z hz ↦ h_ad x hxxad (x - z) (by linarith))
    (fun z hz ↦ ((hup x hxx1 z ⟨hz.1.le, hz.2⟩).trans (mul_le_mul_of_nonneg_right
      ((hexp_half_z z hz.1.le).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by linarith [mul_nonneg hlam_pos.le hz.1.le] : (lam / 2) * z ≤ lam * z))
        (Real.exp_pos 1).le)) measureReal_nonneg)).trans_eq (by ring))
  have hins_mid : ∀ z ∈ Icc (-(R * (n : ℝ) ^ (1 / α))) (R * (n : ℝ) ^ (1 / α)),
      (1 - ε₀) * g x ≤ g (x - z) ∧ g (x - z) ≤ (1 + ε₀) * g x := fun z hz ↦ by
    have hins := (hK x hxxK).2 z ⟨by linarith [hz.1, hRn_xK], hz.2.trans hRn_xK⟩
    exact ⟨(le_div_iff₀ hgx_pos).mp (by linarith [(abs_le.mp hins).1]),
      (div_le_iff₀ hgx_pos).mp (by linarith [(abs_le.mp hins).2])⟩
  obtain ⟨hk1_lo, hk1_hi⟩ := conv_k_eq_one_Iic_bounds hα hmom hmean hM_pos hR_pos hc_ad hε₀_pos
    hε₀_le hn1 rfl rfl hc_sub hRn_half hq_n hR_mom hR_exp
    ⟨(hchernoff (n - 1) (Nat.sub_le n 1)).1, (hchernoff (n - 1) (Nat.sub_le n 1)).2.1⟩ hins_mid
    (fun z hz ↦ h_ad x hxxad (x - z) (by
      linarith [mem_Iio.mp hz, mul_pos hR_pos (Real.rpow_pos_of_pos hn_pos (1 / α))]))
    (fun z hz ↦ by
      have hz_pos : 0 < z := (mul_pos hR_pos (Real.rpow_pos_of_pos hn_pos _)).trans hz.1
      exact (hup x hxx1 z ⟨hz_pos.le, hz.2⟩).trans
        (mul_le_mul_of_nonneg_right (hexp_half_z z hz_pos.le) measureReal_nonneg))
  have hsum_hi :=
    conv_hi_tail_sum_le (δ := δ) hlam_pos hx_pos' hnq_le1 (fun m hm ↦ (hchernoff m hm).2.2)
  let T : ℕ → ℝ := fun k ↦
    (n.choose k : ℝ) * (μ₁.convolutionPower (n - k) ∗ μ₂.convolutionPower k).real (Ioc x (x + δ))
  let Iic_int : ℕ → ℝ := fun k ↦ ∫ z in Iic (x / 2),
    (μ₂.convolutionPower k).real (Ioc (x - z) (x - z + δ)) ∂(μ₁.convolutionPower (n - k))
  let Ioi_int : ℕ → ℝ := fun k ↦ ∫ z in Ioi (x / 2),
    (μ₂.convolutionPower k).real (Ioc (x - z) (x - z + δ)) ∂(μ₁.convolutionPower (n - k))
  have hbin : (μ.convolutionPower n).real (Ioc x (x + δ)) = ∑ k ∈ Finset.range (n + 1), T k := by
    have : ∀ k : ℕ, IsFiniteMeasure
        ((n.choose k : ℝ≥0∞) • (μ₁.convolutionPower (n - k) ∗ μ₂.convolutionPower k)) :=
      fun k ↦ isFiniteMeasure_natCast_smul (n.choose k) _
    rw [hμ_eq, convolutionPower_add_eq_sum μ₁ μ₂ n,
      finset_sum_measureReal_apply (Finset.range (n + 1)) _ (Ioc x (x + δ))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [T, Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hlow_all : (1 - ε) * ((n : ℝ) * g x) ≤ (μ.convolutionPower n).real (Ioc x (x + δ)) := by
    have hsingle : T 1 ≤ ∑ k ∈ Finset.range (n + 1), T k := Finset.single_le_sum (f := T)
      (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
      (Finset.mem_range.mpr (by omega))
    have hT1_eq : T 1 = (n : ℝ) *
        (μ₁.convolutionPower (n - 1) ∗ μ₂.convolutionPower 1).real (Ioc x (x + δ)) := by
      simp only [T, Nat.choose_one_right]
    calc _ ≤ (1 - 3 * ε₀) * ((n : ℝ) * g x) := by gcongr; dsimp only [ε₀]; linarith
      _ = (n : ℝ) * ((1 - 3 * ε₀) * g x) := by ring
      _ ≤ T 1 := by rw [hT1_eq]; exact mul_le_mul_of_nonneg_left hk1_lo hn_pos.le
      _ ≤ (μ.convolutionPower n).real (Ioc x (x + δ)) := hbin ▸ hsingle
  have htail_split : ∀ k : ℕ,
      T k = (n.choose k : ℝ) * Iic_int k + (n.choose k : ℝ) * Ioi_int k := by
    intro k; dsimp only [T, Iic_int, Ioi_int]
    rw [Measure.conv_comm, conv_measureReal_Ioc_eq_integral]
    have hsp := integral_add_compl (measurableSet_Iic (a := x / 2))
      (integrable_measureReal_Ioc_sub (μ₂.convolutionPower k) (μ₁.convolutionPower (n - k)) x δ)
    rw [compl_Iic] at hsp; rw [← hsp, mul_add]
  have hupp_all : (μ.convolutionPower n).real (Ioc x (x + δ)) ≤ (1 + ε) * ((n : ℝ) * g x) := by
    have hsplit_sum : ∑ k ∈ Finset.range (n + 1), T k =
        (∑ k ∈ Finset.range (n - 1), T (k + 2)) + T 1 + T 0 := by
      have hr : Finset.range (n + 1) = Finset.range ((n - 1) + 2) :=
        congrArg Finset.range (by omega)
      rw [hr, Finset.sum_range_succ', Finset.sum_range_succ']
    have hT0_eq : T 0 = (μ₁.convolutionPower n).real (Ioc x (x + δ)) := by
      dsimp only [T]; rw [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
        Measure.convolutionPower_zero, conv_measureReal_Ioc_eq_integral, integral_dirac, sub_zero]
    have hsum_hi_eq : (n.choose 1 : ℝ) * Ioi_int 1 +
          ∑ k ∈ Finset.range (n - 1), (n.choose (k + 2) : ℝ) * Ioi_int (k + 2) =
        ∑ k ∈ Finset.range n, (n.choose (k + 1) : ℝ) * Ioi_int (k + 1) := by
      have hr : Finset.range n = Finset.range ((n - 1) + 1) := congrArg Finset.range (by omega)
      rw [hr, Finset.sum_range_succ', Nat.zero_add, add_comm]
    have htail_tot : T 0 + ∑ k ∈ Finset.range n, (n.choose (k + 1) : ℝ) * Ioi_int (k + 1) ≤
        ε₀ * ((n : ℝ) * g x) :=
      (hT0_eq ▸ hsum_hi).trans (hexp_tail.trans (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left measureReal_nonneg (by exact_mod_cast hn1)) hε₀_pos.le))
    have hT1_main : (n.choose 1 : ℝ) * Iic_int 1 ≤ (1 + 3 * ε₀) * ((n : ℝ) * g x) := by
      rw [Nat.choose_one_right]; dsimp only [Iic_int]; simp_rw [Measure.convolutionPower_one]
      exact (mul_le_mul_of_nonneg_left hk1_hi hn_pos.le).trans_eq (by ring)
    have hT2_split : ∑ k ∈ Finset.range (n - 1), T (k + 2) =
        (∑ k ∈ Finset.range (n - 1), (n.choose (k + 2) : ℝ) * Iic_int (k + 2)) +
        ∑ k ∈ Finset.range (n - 1), (n.choose (k + 2) : ℝ) * Ioi_int (k + 2) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ htail_split (k + 2)
    have hcomb : (μ.convolutionPower n).real (Ioc x (x + δ)) ≤
        (1 + 5 * ε₀) * ((n : ℝ) * g x) := by
      have heq : (μ.convolutionPower n).real (Ioc x (x + δ)) =
          (∑ k ∈ Finset.range (n - 1), (n.choose (k + 2) : ℝ) * Iic_int (k + 2)) +
          (n.choose 1 : ℝ) * Iic_int 1 +
          (T 0 + ∑ k ∈ Finset.range n, (n.choose (k + 1) : ℝ) * Ioi_int (k + 1)) := by
        rw [hbin, hsplit_sum, htail_split 1, hT2_split, ← hsum_hi_eq]; ring
      linarith [hsum_k2, hT1_main, htail_tot]
    have h5 : (1 + 5 * ε₀) ≤ 1 + ε := by dsimp only [ε₀]; linarith
    exact hcomb.trans (mul_le_mul_of_nonneg_right h5 hngx_pos.le)
  exact abs_le.mpr ⟨by linarith [(le_div_iff₀ hngx_pos).mpr hlow_all],
    by linarith [(div_le_iff₀ hngx_pos).mpr hupp_all]⟩

end ProbabilityTheory
