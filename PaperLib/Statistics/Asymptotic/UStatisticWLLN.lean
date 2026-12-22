/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Asymptotic.UStatisticMoment

import PaperLib.Probability.Copula.Measure
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Weak Law of Large Numbers for $U$-Statistics

This module establishes the weak law of large numbers (convergence in probability) for
Hoeffding's empirical increasing-tuple $U$-statistic `ProbabilityTheory.empiricalUStat` and
complete ordered $U$-statistic `ProbabilityTheory.orderedUStatistic` under the sharp first-moment
integrability assumption $h \in L^1(\mu^{\otimes (r + 1)})$ (under standard Lean axioms).

The proof replaces the kernel by a measurable representative $h_0 =_{\text{a.e.}} h$, truncates
$h_0$ at level $M > 0$ into a bounded kernel $g_B = \max(-M, \min(M, h_0))$ and an $L^1$-small
tail $g_T = h_0 - g_B$, bounds the bounded part via `ProbabilityTheory.variance_empiricalUStat_le`
and Chebyshev's inequality (`ProbabilityTheory.meas_ge_le_variance_div_sq`), bounds the tail via
Markov's inequality (`MeasureTheory.mul_meas_ge_le_integral_of_nonneg`), and sends $M \to \infty$
by dominated convergence.

## Main results

- `ProbabilityTheory.tendsto_measureReal_abs_empiricalUStat_sub_ge`: convergence in probability
  of `empiricalUStat (r + 1) h` to `uStatMean μ h` under $\mu^{\otimes n}$ for any kernel
  $h \in L^1(\mu^{\otimes (r + 1)})$.
- `ProbabilityTheory.tendsto_measureReal_abs_orderedUStatistic_sub_ge`: convergence in probability
  of `orderedUStatistic h` to `uStatMean μ h` under $\mu^{\otimes n}$ for any symmetric kernel
  $h \in L^1(\mu^{\otimes (r + 1)})$.
- `ProbabilityTheory.tendstoInMeasure_empiricalUStat` and
  `ProbabilityTheory.tendstoInMeasure_orderedUStatistic`: `MeasureTheory.TendstoInMeasure`
  counterparts along an i.i.d. sequence $X : \mathbb{N} \to \Omega \to \alpha$ on a shared
  probability space $(\Omega, P)$.
- `ProbabilityTheory.exists_uStatWeakLaw_witness`: non-vacuity witness exhibiting a symmetric
  kernel on $\mathrm{Fin}\,2 \to \mathbb{R}$ under `unitUniformMeasure` belonging to
  $L^1 \setminus L^2$ (strictly beyond $L^2$ CLT and $L^4$ SLLN hypotheses) that satisfies the
  weak law with `uStatMean = 4`.
- `ProbabilityTheory.not_tendsto_measureReal_abs_orderedUStatistic_sub_ge_wrong_limit`: sharpness
  witness showing convergence in probability fails for any candidate limit other than
  `uStatMean μ h`.

## References

- W. Hoeffding, *The strong law of large numbers for U-statistics*, Institute of Statistics,
  University of North Carolina (1961).
- R. J. Serfling, *Approximation Theorems of Mathematical Statistics*, Wiley (1980),
  doi:10.1002/9780470316481.
- A. J. Lee, *U-Statistics: Theory and Practice*, Marcel Dekker (1990), ISBN 0-8247-8253-4,
  Zbl 0771.62001.
- V. S. Koroljuk and Yu. V. Borovskich, *Theory of U-Statistics*, Springer (1994),
  doi:10.1007/978-94-017-3515-5.
* Sudheesh Kattumannil, *A new goodness of fit test for normal distribution based on Stein's
  characterization*, arXiv:2001.07932 (2020) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section TruncationHelpers

private lemma integral_comp_mp {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ν₁ : Measure Ω₁} {ν₂ : Measure Ω₂} {f : Ω₁ → Ω₂}
    (hf : MeasurePreserving f ν₁ ν₂) {g : Ω₂ → E} (hg : AEStronglyMeasurable g ν₂) :
    ∫ x, g (f x) ∂ν₁ = ∫ y, g y ∂ν₂ :=
  (integral_map hf.measurable.aemeasurable (hf.map_eq.symm ▸ hg)).symm.trans (hf.map_eq ▸ rfl)

private def truncKernel {β : Type*} (f : β → ℝ) (M : ℝ) (y : β) : ℝ :=
  max (-M) (min M (f y))

private lemma measurable_truncKernel {β : Type*} [MeasurableSpace β] {f : β → ℝ}
    (hf : Measurable f) (M : ℝ) : Measurable (truncKernel f M) :=
  measurable_const.max (measurable_const.min hf)

private lemma abs_truncKernel_le {β : Type*} (f : β → ℝ) {M : ℝ} (hM : 0 ≤ M) (y : β) :
    |truncKernel f M y| ≤ M :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma abs_sub_truncKernel_le {β : Type*} (f : β → ℝ) {M : ℝ} (hM : 0 ≤ M) (y : β) :
    |f y - truncKernel f M y| ≤ |f y| := by
  dsimp only [truncKernel]
  by_cases h1 : f y ≤ M
  · by_cases h2 : -M ≤ f y
    · rw [min_eq_right h1, max_eq_right h2, sub_self, abs_zero]
      exact abs_nonneg _
    · push Not at h2
      have hmin : min M (f y) = f y := min_eq_right (by linarith)
      rw [hmin, max_eq_left h2.le, sub_neg_eq_add]
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
      linarith
  · push Not at h1
    rw [min_eq_left h1.le, max_eq_right (by linarith)]
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
    linarith

private lemma tendsto_abs_sub_truncKernel_pointwise {β : Type*} (f : β → ℝ) (y : β) :
    Tendsto (fun k : ℕ ↦ |f y - truncKernel f ((k : ℝ) + 1) y|) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := exists_nat_ge |f y|
  refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ ?_
  have hk_real : |f y| ≤ (k : ℝ) + 1 := hK.trans (by exact_mod_cast (by omega : K ≤ k + 1))
  have hle : -((k : ℝ) + 1) ≤ f y ∧ f y ≤ (k : ℝ) + 1 := abs_le.mp hk_real
  dsimp only [truncKernel]
  rw [min_eq_right hle.2, max_eq_right hle.1, sub_self, abs_zero]

private lemma tendsto_integral_abs_sub_truncKernel {β : Type*} [MeasurableSpace β]
    {π : Measure β} {f : β → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f π) :
    Tendsto (fun k : ℕ ↦ ∫ y, |f y - truncKernel f ((k : ℝ) + 1) y| ∂π) atTop (𝓝 0) := by
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (F := fun k y ↦ |f y - truncKernel f ((k : ℝ) + 1) y|) (fun y ↦ |f y|)
    (fun k ↦ (continuous_abs.measurable.comp
      (hf_meas.sub (measurable_truncKernel hf_meas ((k : ℝ) + 1)))).aestronglyMeasurable)
    hf_int.abs
    (fun k ↦ Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact abs_sub_truncKernel_le f (by positivity) y)
    (Eventually.of_forall fun y ↦ tendsto_abs_sub_truncKernel_pointwise f y)

private lemma empiricalUStat_ae_eq_of_ae_eq {r n : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {h₁ h₂ : (Fin (r + 1) → α) → ℝ}
    (hae : h₁ =ᵐ[Measure.pi fun _ : Fin (r + 1) ↦ μ] h₂) :
    empiricalUStat (r + 1) h₁ =ᵐ[Measure.pi fun _ : Fin n ↦ μ] empiricalUStat (r + 1) h₂ := by
  have hcomp : ∀ e : Fin (r + 1) ↪o Fin n,
      ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ μ), h₁ (x ∘ e) = h₂ (x ∘ e) := fun e ↦
    (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ μ)
      e.toEmbedding).quasiMeasurePreserving.ae_eq_comp hae
  rw [← ae_all_iff] at hcomp
  filter_upwards [hcomp] with x hx
  simp only [empiricalUStat_def]
  congr 1
  exact Finset.sum_congr rfl fun e _ ↦ hx e

private lemma measureReal_empiricalUStat_bounded_tail {r n : ℕ} (hrn : r + 1 ≤ n) {α : Type*}
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {g : (Fin (r + 1) → α) → ℝ}
    (hg_meas : Measurable g) {M : ℝ} (hg_bdd : ∀ y, |g y| ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n ↦ μ).real
        {x : Fin n → α | δ ≤ |empiricalUStat (r + 1) g x - uStatMean μ g|} ≤
      ((r + 1 : ℝ) ^ 2 * M ^ 2) / ((n : ℝ) * δ ^ 2) := by
  let π : Measure (Fin (r + 1) → α) := Measure.pi fun _ : Fin (r + 1) ↦ μ
  let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ μ
  have hg_mem2 : MemLp g 2 π :=
    MemLp.of_bound hg_meas.aestronglyMeasurable M
      (Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hg_bdd y)
  have hmp (e : Fin (r + 1) ↪o Fin n) :
      MeasurePreserving (fun x : Fin n → α ↦ x ∘ e) Pn π :=
    TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ μ) e.toEmbedding
  have hmem_e (e : Fin (r + 1) ↪o Fin n) :
      MemLp (fun x : Fin n → α ↦ g (x ∘ e)) 2 Pn :=
    hg_mem2.comp_measurePreserving (hmp e)
  have hmean_e (e : Fin (r + 1) ↪o Fin n) :
      ∫ x, g (x ∘ e) ∂Pn = uStatMean μ g := by
    rw [uStatMean_def]
    exact integral_comp_mp (hmp e) hg_meas.aestronglyMeasurable
  have hvar_e (e : Fin (r + 1) ↪o Fin n) :
      Var[fun x : Fin n → α ↦ g (x ∘ e); Pn] ≤ M ^ 2 := by
    have hint_sq : Integrable (fun x : Fin n → α ↦ (g (x ∘ e)) ^ 2) Pn :=
      (hmem_e e).integrable_sq
    rw [variance_eq_sub (hmem_e e)]
    refine (sub_le_self _ (sq_nonneg _)).trans ?_
    calc ∫ x, (g (x ∘ e)) ^ 2 ∂Pn
        ≤ ∫ _ : Fin n → α, M ^ 2 ∂Pn :=
          integral_mono hint_sq (integrable_const (M ^ 2)) fun x ↦ by
            have := sq_le_sq' (abs_le.mp (hg_bdd (x ∘ e))).1 (abs_le.mp (hg_bdd (x ∘ e))).2
            simpa using this
      _ = M ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  have hvar_U : Var[fun x : Fin n → α ↦ empiricalUStat (r + 1) g x; Pn] ≤
      ((r + 1 : ℝ) ^ 2 / (n : ℝ)) * M ^ 2 := by
    have hv := variance_empiricalUStat_le (Nat.succ_le_succ (Nat.zero_le r)) hrn
      measurable_pi_apply
      (iIndepFun_pi (μ := fun _ : Fin n ↦ μ) (X := fun _ (a : α) ↦ a)
        fun _ ↦ aemeasurable_id)
      hg_meas hmem_e hvar_e
    simpa only [Function.comp_def, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using hv
  have hU_mem2 : MemLp (fun x : Fin n → α ↦ empiricalUStat (r + 1) g x) 2 Pn :=
    memLp_empiricalUStat hmem_e
  have hU_mean : ∫ x, empiricalUStat (r + 1) g x ∂Pn = uStatMean μ g :=
    integral_empiricalUStat_eq hrn (fun e ↦ (hmem_e e).integrable one_le_two) hmean_e
  have hcheb := meas_ge_le_variance_div_sq hU_mem2 hδ
  rw [hU_mean] at hcheb
  have hreal : Pn.real {x : Fin n → α | δ ≤ |empiricalUStat (r + 1) g x - uStatMean μ g|} ≤
      Var[fun x : Fin n → α ↦ empiricalUStat (r + 1) g x; Pn] / δ ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) hcheb
  refine hreal.trans ?_
  calc Var[fun x : Fin n → α ↦ empiricalUStat (r + 1) g x; Pn] / δ ^ 2
      ≤ (((r + 1 : ℝ) ^ 2 / (n : ℝ)) * M ^ 2) / δ ^ 2 :=
        div_le_div_of_nonneg_right hvar_U (sq_nonneg δ)
    _ = ((r + 1 : ℝ) ^ 2 * M ^ 2) / ((n : ℝ) * δ ^ 2) := by ring

private lemma measureReal_empiricalUStat_tail {r n : ℕ} (hrn : r + 1 ≤ n) {α : Type*}
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {g : (Fin (r + 1) → α) → ℝ}
    (hg_int : Integrable g (Measure.pi fun _ : Fin (r + 1) ↦ μ)) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n ↦ μ).real
        {x : Fin n → α | δ ≤ |empiricalUStat (r + 1) g x|} ≤
      (∫ y, |g y| ∂(Measure.pi fun _ : Fin (r + 1) ↦ μ)) / δ := by
  let π : Measure (Fin (r + 1) → α) := Measure.pi fun _ : Fin (r + 1) ↦ μ
  let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ μ
  have hmp (e : Fin (r + 1) ↪o Fin n) :
      MeasurePreserving (fun x : Fin n → α ↦ x ∘ e) Pn π :=
    TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ μ) e.toEmbedding
  have hg_int_e (e : Fin (r + 1) ↪o Fin n) :
      Integrable (fun x : Fin n → α ↦ g (x ∘ e)) Pn :=
    (hmp e).integrable_comp_of_integrable hg_int
  have hU_int : Integrable (fun x : Fin n → α ↦ |empiricalUStat (r + 1) g x|) Pn :=
    (integrable_empiricalUStat hg_int_e).abs
  have hmarkov : δ * Pn.real {x : Fin n → α | δ ≤ |empiricalUStat (r + 1) g x|} ≤
      ∫ x, |empiricalUStat (r + 1) g x| ∂Pn :=
    mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _) hU_int δ
  have hpt (x : Fin n → α) :
      |empiricalUStat (r + 1) g x| ≤ empiricalUStat (r + 1) (fun y ↦ |g y|) x := by
    rw [empiricalUStat_def, empiricalUStat_def, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hUabs_int_e (e : Fin (r + 1) ↪o Fin n) :
      Integrable (fun x : Fin n → α ↦ |g (x ∘ e)|) Pn :=
    (hmp e).integrable_comp_of_integrable hg_int.abs
  have hUabs_mean_e (e : Fin (r + 1) ↪o Fin n) :
      ∫ x, |g (x ∘ e)| ∂Pn = ∫ y, |g y| ∂π :=
    integral_comp_mp (hmp e) hg_int.abs.aestronglyMeasurable
  have hUabs_int : Integrable (fun x : Fin n → α ↦ empiricalUStat (r + 1) (fun y ↦ |g y|) x) Pn :=
    integrable_empiricalUStat hUabs_int_e
  have hUabs_mean : ∫ x, empiricalUStat (r + 1) (fun y ↦ |g y|) x ∂Pn = ∫ y, |g y| ∂π :=
    integral_empiricalUStat_eq hrn hUabs_int_e hUabs_mean_e
  have hint_le : ∫ x, |empiricalUStat (r + 1) g x| ∂Pn ≤ ∫ y, |g y| ∂π := by
    calc ∫ x, |empiricalUStat (r + 1) g x| ∂Pn
        ≤ ∫ x, empiricalUStat (r + 1) (fun y ↦ |g y|) x ∂Pn :=
          integral_mono hU_int hUabs_int hpt
      _ = ∫ y, |g y| ∂π := hUabs_mean
  exact (le_div_iff₀' hδ).mpr (hmarkov.trans hint_le)

end TruncationHelpers

section WeakLaws

/-- **Weak law of large numbers for `empiricalUStat` under $L^1$ integrability**: for any
probability measure $\mu$ on $\alpha$ and any $h \in L^1(\mu^{\otimes (r + 1)})$ (not necessarily
symmetric), `empiricalUStat (r + 1) h` converges in probability under $\mu^{\otimes n}$ to
`uStatMean μ h`. -/
theorem tendsto_measureReal_abs_empiricalUStat_sub_ge {r : ℕ} {α : Type*}
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {h : (Fin (r + 1) → α) → ℝ}
    (hh1 : Integrable h (Measure.pi fun _ : Fin (r + 1) ↦ μ))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
        {x : Fin n → α | ε ≤ |empiricalUStat (r + 1) h x - uStatMean μ h|})
      atTop (𝓝 0) := by
  -- Step 1: Replace `h` by a measurable a.e.-equal representative `h₀`.
  let π : Measure (Fin (r + 1) → α) := Measure.pi fun _ : Fin (r + 1) ↦ μ
  let h₀ : (Fin (r + 1) → α) → ℝ := hh1.aestronglyMeasurable.mk h
  have hh₀_meas : Measurable h₀ := hh1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hh₀_ae : h =ᵐ[π] h₀ := hh1.aestronglyMeasurable.ae_eq_mk
  have hh₀_int : Integrable h₀ π := hh1.congr hh₀_ae
  have hmean_eq : uStatMean μ h = uStatMean μ h₀ := by
    rw [uStatMean_def, uStatMean_def]
    exact integral_congr_ae hh₀_ae
  have hcongr (n : ℕ) :
      (Measure.pi fun _ : Fin n ↦ μ).real
          {x : Fin n → α | ε ≤ |empiricalUStat (r + 1) h x - uStatMean μ h|} =
        (Measure.pi fun _ : Fin n ↦ μ).real
          {x : Fin n → α | ε ≤ |empiricalUStat (r + 1) h₀ x - uStatMean μ h₀|} := by
    rw [hmean_eq]
    refine congrArg ENNReal.toReal (measure_congr ?_)
    filter_upwards [empiricalUStat_ae_eq_of_ae_eq (n := n) μ hh₀_ae] with x hx
    rw [hx]
  simp_rw [hcongr]
  -- Step 2: Choose truncation level `M` so the L¹ tail `gT` is small by dominated convergence.
  rw [Metric.tendsto_atTop]
  intro η hη
  let δ : ℝ := min (ε / 3) (η * ε / 6)
  have hδ : 0 < δ := lt_min (by linarith) (by positivity)
  have hdct := Metric.tendsto_atTop.mp (tendsto_integral_abs_sub_truncKernel hh₀_meas hh₀_int) δ hδ
  obtain ⟨K, hK⟩ := hdct
  have hK_lt : ∫ y, |h₀ y - truncKernel h₀ ((K : ℝ) + 1) y| ∂π < δ := by
    have hk := hK K le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hk
  let M : ℝ := (K : ℝ) + 1
  have hM : 0 < M := by positivity
  let gB : (Fin (r + 1) → α) → ℝ := truncKernel h₀ M
  let gT : (Fin (r + 1) → α) → ℝ := fun y ↦ h₀ y - gB y
  have hgB_meas : Measurable gB := measurable_truncKernel hh₀_meas M
  have hgB_bdd : ∀ y, |gB y| ≤ M := abs_truncKernel_le h₀ hM.le
  have hgB_int : Integrable gB π := Integrable.of_bound hgB_meas.aestronglyMeasurable M
    (Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hgB_bdd y)
  have hgT_int : Integrable gT π := hh₀_int.sub hgB_int
  have hmean_split : uStatMean μ h₀ = uStatMean μ gB + uStatMean μ gT := by
    rw [uStatMean_def, uStatMean_def, uStatMean_def, ← integral_add hgB_int hgT_int]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [gT]
    ring
  have hgT_abs_lt_eps : ∫ y, |gT y| ∂π < ε / 3 := hK_lt.trans_le (min_le_left _ _)
  have hgT_abs_lt_eta : ∫ y, |gT y| ∂π < η * ε / 6 := hK_lt.trans_le (min_le_right _ _)
  have hmeanT_lt : |uStatMean μ gT| < ε / 3 := by
    rw [uStatMean_def]
    exact (abs_integral_le_integral_abs).trans_lt hgT_abs_lt_eps
  -- Step 3: Split the deviation event into bounded-kernel (`A`) and tail-kernel (`B`) events.
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (((r + 1 : ℝ) ^ 2 * M ^ 2) / ((ε / 3) ^ 2 * (η / 2)))
  refine ⟨max (r + 1) N₀, fun n hn ↦ ?_⟩
  have hrn : r + 1 ≤ n := (le_max_left _ _).trans hn
  have hN₀n : N₀ ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ μ
  let A : Set (Fin n → α) := {x | ε / 3 ≤ |empiricalUStat (r + 1) gB x - uStatMean μ gB|}
  let B : Set (Fin n → α) := {x | ε / 3 ≤ |empiricalUStat (r + 1) gT x|}
  have hsub : {x : Fin n → α | ε ≤ |empiricalUStat (r + 1) h₀ x - uStatMean μ h₀|} ⊆ A ∪ B := by
    intro x hx
    change ε ≤ |empiricalUStat (r + 1) h₀ x - uStatMean μ h₀| at hx
    have hadd : empiricalUStat (r + 1) h₀ x =
        empiricalUStat (r + 1) gB x + empiricalUStat (r + 1) gT x := by
      rw [← empiricalUStat_add]
      congr 1
      funext y
      dsimp only [gT]
      ring
    have hdiff : empiricalUStat (r + 1) h₀ x - uStatMean μ h₀ =
        (empiricalUStat (r + 1) gB x - uStatMean μ gB) +
          (empiricalUStat (r + 1) gT x - uStatMean μ gT) := by
      rw [hadd, hmean_split]
      ring
    have h1 := abs_add_le (empiricalUStat (r + 1) gB x - uStatMean μ gB)
      (empiricalUStat (r + 1) gT x - uStatMean μ gT)
    have h2 := abs_sub (empiricalUStat (r + 1) gT x) (uStatMean μ gT)
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, A, B, not_or, not_le] at hnot
    linarith [hdiff ▸ h1, h2]
  -- Step 4: Bound `A` by Chebyshev + sparse variance and `B` by Markov, then union-bound.
  have hA_lt : Pn.real A < η / 2 := by
    have hA_le := measureReal_empiricalUStat_bounded_tail hrn μ hgB_meas hgB_bdd
      (by linarith : 0 < ε / 3)
    have hN₀_lt : ((r + 1 : ℝ) ^ 2 * M ^ 2) / ((ε / 3) ^ 2 * (η / 2)) < n :=
      hN₀.trans_le (Nat.cast_le.mpr hN₀n)
    have hbound : ((r + 1 : ℝ) ^ 2 * M ^ 2) / ((n : ℝ) * (ε / 3) ^ 2) < η / 2 := by
      rw [div_lt_iff₀ (by positivity)] at hN₀_lt ⊢
      linarith
    exact hA_le.trans_lt hbound
  have hB_lt : Pn.real B < η / 2 := by
    have hB_le := measureReal_empiricalUStat_tail hrn μ hgT_int (by linarith : 0 < ε / 3)
    have hdiv_lt : (∫ y, |gT y| ∂π) / (ε / 3) < η / 2 := by
      rw [div_lt_iff₀ (by linarith : 0 < ε / 3)]
      linarith
    exact hB_le.trans_lt hdiv_lt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact ((measureReal_mono hsub).trans (measureReal_union_le A B)).trans_lt (by linarith)

/-- **Weak law of large numbers for symmetric `orderedUStatistic` under $L^1$ integrability**:
for any probability measure $\mu$ on $\alpha$ and any symmetric kernel
$h \in L^1(\mu^{\otimes (r + 1)})$, `orderedUStatistic h` converges in probability under
$\mu^{\otimes n}$ to `uStatMean μ h`. -/
theorem tendsto_measureReal_abs_orderedUStatistic_sub_ge {r : ℕ} {α : Type*}
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {h : (Fin (r + 1) → α) → ℝ} (hh_sym : IsSymmetricKernel h)
    (hh1 : Integrable h (Measure.pi fun _ : Fin (r + 1) ↦ μ))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
        {x : Fin n → α | ε ≤ |orderedUStatistic h x - uStatMean μ h|})
      atTop (𝓝 0) := by
  simp_rw [← empiricalUStat_eq_orderedUStatistic hh_sym]
  exact tendsto_measureReal_abs_empiricalUStat_sub_ge μ hh1 hε

private lemma measureReal_empiricalUStat_iid_eq_pi {r n : ℕ} {α Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {μ : Measure α} {X : ℕ → Ω → α} (hIndep : iIndepFun X P)
    (hMeas : ∀ i, AEMeasurable (X i) P) (hIdent : ∀ i, P.map (X i) = μ)
    {h : (Fin (r + 1) → α) → ℝ} (hh1 : Integrable h (Measure.pi fun _ : Fin (r + 1) ↦ μ))
    (ε : ℝ) :
    P.real {ω | ε ≤ |empiricalUStat (r + 1) h (fun i : Fin n ↦ X i ω) - uStatMean μ h|} =
      (Measure.pi fun _ : Fin n ↦ μ).real
        {x : Fin n → α | ε ≤ |empiricalUStat (r + 1) h x - uStatMean μ h|} := by
  have hμ : IsProbabilityMeasure μ := by
    rw [← hIdent 0]
    exact (Measure.isProbabilityMeasure_map_iff (hMeas 0)).mpr inferInstance
  let π : Measure (Fin (r + 1) → α) := Measure.pi fun _ : Fin (r + 1) ↦ μ
  let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ μ
  let Φ : Ω → (Fin n → α) := fun ω i ↦ X i ω
  have hΦ_aem : AEMeasurable Φ P := aemeasurable_pi_iff.mpr fun i ↦ hMeas i
  let Φ' : Ω → (Fin n → α) := hΦ_aem.mk Φ
  have hΦ_map : P.map Φ = Pn := by
    simpa only [Φ, hIdent] using
      (hIndep.precomp Fin.val_injective).map_fun_eq_pi_map fun i : Fin n ↦ hMeas i.val
  have hΦ'_mp : MeasurePreserving Φ' P Pn :=
    ⟨hΦ_aem.measurable_mk, (Measure.map_congr hΦ_aem.ae_eq_mk.symm).trans hΦ_map⟩
  let h₀ : (Fin (r + 1) → α) → ℝ := hh1.aestronglyMeasurable.mk h
  have hh₀_meas : Measurable h₀ := hh1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hh₀_ae : h =ᵐ[π] h₀ := hh1.aestronglyMeasurable.ae_eq_mk
  have hU_ae : empiricalUStat (r + 1) h =ᵐ[Pn] empiricalUStat (r + 1) h₀ :=
    empiricalUStat_ae_eq_of_ae_eq (n := n) μ hh₀_ae
  let s₀ : Set (Fin n → α) := {x | ε ≤ |empiricalUStat (r + 1) h₀ x - uStatMean μ h|}
  have hs₀_meas : MeasurableSet s₀ :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp
        ((measurable_empiricalUStat hh₀_meas measurable_pi_apply).sub measurable_const))
  have hP_congr :
      P.real {ω | ε ≤ |empiricalUStat (r + 1) h (Φ ω) - uStatMean μ h|} =
        P.real (Φ' ⁻¹' s₀) := by
    refine congrArg ENNReal.toReal (measure_congr ?_)
    filter_upwards [hΦ_aem.ae_eq_mk, hΦ'_mp.quasiMeasurePreserving.ae_eq_comp hU_ae] with
      ω hΦω hUω
    have hUω' : empiricalUStat (r + 1) h (Φ' ω) = empiricalUStat (r + 1) h₀ (Φ' ω) := hUω
    change (ε ≤ |empiricalUStat (r + 1) h (Φ ω) - uStatMean μ h|) ↔
      (ε ≤ |empiricalUStat (r + 1) h₀ (Φ' ω) - uStatMean μ h|)
    rw [show Φ ω = Φ' ω from hΦω, hUω']
  have hPn_congr :
      Pn.real {x | ε ≤ |empiricalUStat (r + 1) h x - uStatMean μ h|} = Pn.real s₀ := by
    refine congrArg ENNReal.toReal (measure_congr ?_)
    filter_upwards [hU_ae] with x hx
    change (ε ≤ |empiricalUStat (r + 1) h x - uStatMean μ h|) ↔
      (ε ≤ |empiricalUStat (r + 1) h₀ x - uStatMean μ h|)
    rw [hx]
  rw [hP_congr, hΦ'_mp.measureReal_preimage hs₀_meas.nullMeasurableSet, hPn_congr]

/-- **Convergence in measure (`MeasureTheory.TendstoInMeasure`) for `empiricalUStat`**: along
an i.i.d. sequence $X : \mathbb{N} \to \Omega \to \alpha$ with common marginal $\mu$ on a
probability space $(\Omega, P)$, `empiricalUStat (r + 1) h (fun i : Fin n ↦ X i ω)` converges in
measure to `uStatMean μ h` for every kernel $h \in L^1(\mu^{\otimes (r + 1)})$. -/
theorem tendstoInMeasure_empiricalUStat {r : ℕ} {α Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {μ : Measure α} {X : ℕ → Ω → α} (hIndep : iIndepFun X P)
    (hMeas : ∀ i, AEMeasurable (X i) P) (hIdent : ∀ i, P.map (X i) = μ)
    {h : (Fin (r + 1) → α) → ℝ}
    (hh1 : Integrable h (Measure.pi fun _ : Fin (r + 1) ↦ μ)) :
    TendstoInMeasure P
      (fun n ω ↦ empiricalUStat (r + 1) h fun i : Fin n ↦ X i ω)
      atTop (fun _ ↦ uStatMean μ h) := by
  have hμ : IsProbabilityMeasure μ := by
    rw [← hIdent 0]
    exact (Measure.isProbabilityMeasure_map_iff (hMeas 0)).mpr inferInstance
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  simp_rw [Real.norm_eq_abs,
    measureReal_empiricalUStat_iid_eq_pi P hIndep hMeas hIdent hh1 ε]
  exact tendsto_measureReal_abs_empiricalUStat_sub_ge μ hh1 hε

/-- **Convergence in measure (`MeasureTheory.TendstoInMeasure`) for `orderedUStatistic`**: along
an i.i.d. sequence $X : \mathbb{N} \to \Omega \to \alpha$ with common marginal $\mu$ on a
probability space $(\Omega, P)$, `orderedUStatistic h (fun i : Fin n ↦ X i ω)` converges in
measure to `uStatMean μ h` for every symmetric kernel $h \in L^1(\mu^{\otimes (r + 1)})$. -/
theorem tendstoInMeasure_orderedUStatistic {r : ℕ} {α Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {μ : Measure α} {X : ℕ → Ω → α} (hIndep : iIndepFun X P)
    (hMeas : ∀ i, AEMeasurable (X i) P) (hIdent : ∀ i, P.map (X i) = μ)
    {h : (Fin (r + 1) → α) → ℝ} (hh_sym : IsSymmetricKernel h)
    (hh1 : Integrable h (Measure.pi fun _ : Fin (r + 1) ↦ μ)) :
    TendstoInMeasure P
      (fun n ω ↦ orderedUStatistic h fun i : Fin n ↦ X i ω)
      atTop (fun _ ↦ uStatMean μ h) := by
  simp_rw [← empiricalUStat_eq_orderedUStatistic hh_sym]
  exact tendstoInMeasure_empiricalUStat P hIndep hMeas hIdent hh1

end WeakLaws

section Witnesses

private lemma perm_fin_two_cases (e : Equiv.Perm (Fin 2)) :
    (e 0 = 0 ∧ e 1 = 1) ∨ (e 0 = 1 ∧ e 1 = 0) := by
  have h2 (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hne : e 0 ≠ e 1 := e.injective.ne (by decide)
  rcases h2 (e 0) with h0 | h0 <;> rcases h2 (e 1) with h1 | h1 <;> simp_all

private lemma isSymmetricKernel_add_eval_fin_two {α : Type*} (f : α → ℝ) :
    IsSymmetricKernel (fun y : Fin 2 → α ↦ f (y 0) + f (y 1)) := fun e y ↦ by
  rcases perm_fin_two_cases e with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1, add_comm]

private lemma integrable_add_eval_fin_two {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ) :
    Integrable (fun y : Fin 2 → α ↦ f (y 0) + f (y 1)) (Measure.pi fun _ : Fin 2 ↦ μ) :=
  (integrable_comp_eval (μ := fun _ : Fin 2 ↦ μ) (i := 0) hf).add
    (integrable_comp_eval (μ := fun _ : Fin 2 ↦ μ) (i := 1) hf)

private lemma uStatMean_add_eval_fin_two {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ) :
    uStatMean μ (fun y : Fin 2 → α ↦ f (y 0) + f (y 1)) = 2 * ∫ x, f x ∂μ := by
  rw [uStatMean_def, integral_add
    (integrable_comp_eval (μ := fun _ : Fin 2 ↦ μ) (i := 0) hf)
    (integrable_comp_eval (μ := fun _ : Fin 2 ↦ μ) (i := 1) hf),
    integral_comp_eval (μ := fun _ : Fin 2 ↦ μ) (i := 0) hf.aestronglyMeasurable,
    integral_comp_eval (μ := fun _ : Fin 2 ↦ μ) (i := 1) hf.aestronglyMeasurable, two_mul]

private lemma integrable_rpow_neg_half_unitUniform :
    Integrable (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ)) unitUniformMeasure := by
  have hint : IntervalIntegrable (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  rw [unitUniformMeasure_def, ← IntegrableOn, integrableOn_Icc_iff_integrableOn_Ioc]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint

private lemma not_integrable_inv_unitUniform :
    ¬ Integrable (fun x : ℝ ↦ x⁻¹) unitUniformMeasure := by
  rw [unitUniformMeasure_def, ← IntegrableOn, integrableOn_Icc_iff_integrableOn_Ioc,
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, intervalIntegrable_inv_iff]
  push Not
  exact ⟨zero_ne_one, Set.left_mem_uIcc⟩

private lemma integral_rpow_neg_half_unitUniform :
    ∫ x : ℝ, x ^ (-1 / 2 : ℝ) ∂unitUniformMeasure = 2 := by
  rw [integral_unitUniformMeasure, integral_rpow (Or.inl (by norm_num))]
  norm_num

/-- Positive $L^1 \setminus L^2$ non-vacuity witness on $\mathbb{R}$: under
`unitUniformMeasure`, the symmetric kernel $h(y) = y(0)^{-1/2} + y(1)^{-1/2}$ is integrable with
`uStatMean = 4` yet fails `MemLp h 2`, and `orderedUStatistic h` converges in probability to $4$. -/
theorem exists_uStatWeakLaw_witness :
    Nontrivial ℝ ∧ ∃ (μ : Measure ℝ) (h : (Fin 2 → ℝ) → ℝ),
      IsProbabilityMeasure μ ∧ IsSymmetricKernel h ∧
      Integrable h (Measure.pi fun _ : Fin 2 ↦ μ) ∧
      ¬ MemLp h 2 (Measure.pi fun _ : Fin 2 ↦ μ) ∧
      uStatMean μ h = 4 ∧
      ∀ {ε : ℝ}, 0 < ε →
        Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
            {x : Fin n → ℝ | ε ≤ |orderedUStatistic h x - uStatMean μ h|})
          atTop (𝓝 0) := by
  let f : ℝ → ℝ := fun x ↦ x ^ (-1 / 2 : ℝ)
  let h : (Fin 2 → ℝ) → ℝ := fun y ↦ f (y 0) + f (y 1)
  let π2 : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ unitUniformMeasure
  have hsym : IsSymmetricKernel h := isSymmetricKernel_add_eval_fin_two f
  have hint_f : Integrable f unitUniformMeasure := integrable_rpow_neg_half_unitUniform
  have hint : Integrable h π2 := integrable_add_eval_fin_two unitUniformMeasure hint_f
  have hnot2 : ¬ MemLp h 2 π2 := by
    intro hmem
    have hsq_int : Integrable (fun y : Fin 2 → ℝ ↦ (h y) ^ 2) π2 := hmem.integrable_sq
    have hae (i : Fin 2) : ∀ᵐ y ∂π2, y i ∈ Set.Ioo (0 : ℝ) 1 :=
      (measurePreserving_eval (fun _ : Fin 2 ↦ unitUniformMeasure)
        i).quasiMeasurePreserving.ae ae_mem_Ioo_unitUniformMeasure
    have hmono_int : Integrable (fun y : Fin 2 → ℝ ↦ (y 0)⁻¹) π2 := by
      refine hsq_int.mono' ((measurable_pi_apply 0).inv.aestronglyMeasurable) ?_
      filter_upwards [hae 0, hae 1] with y hy0 hy1
      have hy0_pos : 0 < y 0 := hy0.1
      have hf0 : 0 ≤ f (y 0) := Real.rpow_nonneg hy0_pos.le _
      have hf1 : 0 ≤ f (y 1) := Real.rpow_nonneg hy1.1.le _
      have hinv_eq : (f (y 0)) ^ 2 = (y 0)⁻¹ := by
        dsimp only [f]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hy0_pos.le]
        norm_num
        exact Real.rpow_neg_one (y 0)
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hy0_pos.le), ← hinv_eq]
      nlinarith [hf0, hf1]
    have hinv_int : Integrable (fun x : ℝ ↦ x⁻¹) unitUniformMeasure := by
      have hmp := measurePreserving_eval (fun _ : Fin 2 ↦ unitUniformMeasure) 0
      rw [← hmp.map_eq]
      exact (integrable_map_measure (hmp.map_eq.symm ▸ measurable_id.inv.aestronglyMeasurable)
        hmp.measurable.aemeasurable).mpr (by simpa [Function.comp_def] using hmono_int)
    exact not_integrable_inv_unitUniform hinv_int
  have hmean : uStatMean unitUniformMeasure h = 4 := by
    rw [uStatMean_add_eval_fin_two unitUniformMeasure hint_f, integral_rpow_neg_half_unitUniform]
    norm_num
  exact ⟨inferInstance, unitUniformMeasure, h, inferInstance, hsym, hint, hnot2, hmean,
    fun hε ↦ tendsto_measureReal_abs_orderedUStatistic_sub_ge unitUniformMeasure hsym hint hε⟩

/-- Sharpness witness showing that convergence in probability fails for any candidate limit
distinct from `uStatMean μ h`: for $h(y) = y(0) + y(1)$ under `unitUniformMeasure`,
`uStatMean = 1 ≠ 0` and the tail probability around $0$ at threshold $1 / 2$ does not tend to
$0$. -/
theorem not_tendsto_measureReal_abs_orderedUStatistic_sub_ge_wrong_limit :
    Nontrivial ℝ ∧ ∃ (μ : Measure ℝ) (h : (Fin 2 → ℝ) → ℝ) (c : ℝ),
      IsProbabilityMeasure μ ∧ IsSymmetricKernel h ∧
      Integrable h (Measure.pi fun _ : Fin 2 ↦ μ) ∧
      uStatMean μ h ≠ c ∧
      ¬ Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
          {x : Fin n → ℝ | (1 / 2 : ℝ) ≤ |orderedUStatistic h x - c|})
        atTop (𝓝 0) := by
  let h : (Fin 2 → ℝ) → ℝ := fun y ↦ y 0 + y 1
  have hsym : IsSymmetricKernel h := isSymmetricKernel_add_eval_fin_two (fun x : ℝ ↦ x)
  have hint_id : Integrable (fun x : ℝ ↦ x) unitUniformMeasure :=
    (memLp_of_bounded (a := (0 : ℝ)) (b := 1) ae_mem_Icc_unitUniformMeasure
      aestronglyMeasurable_id 2).integrable one_le_two
  have hint : Integrable h (Measure.pi fun _ : Fin 2 ↦ unitUniformMeasure) :=
    integrable_add_eval_fin_two unitUniformMeasure hint_id
  have hmean : uStatMean unitUniformMeasure h = 1 := by
    rw [uStatMean_add_eval_fin_two unitUniformMeasure hint_id,
      integral_unitUniformMeasure, integral_id]
    norm_num
  refine ⟨inferInstance, unitUniformMeasure, h, 0, inferInstance, hsym, hint,
    by rw [hmean]; norm_num, fun hlim ↦ ?_⟩
  have hgood := tendsto_measureReal_abs_orderedUStatistic_sub_ge unitUniformMeasure hsym hint
    (by norm_num : (0 : ℝ) < 1 / 2)
  rw [hmean] at hgood
  have hsum : Tendsto (fun n : ℕ ↦
      (Measure.pi fun _ : Fin n ↦ unitUniformMeasure).real
        {x : Fin n → ℝ | (1 / 2 : ℝ) ≤ |orderedUStatistic h x - 1|} +
      (Measure.pi fun _ : Fin n ↦ unitUniformMeasure).real
        {x : Fin n → ℝ | (1 / 2 : ℝ) ≤ |orderedUStatistic h x - 0|}) atTop (𝓝 (0 + 0)) :=
    hgood.add hlim
  have hge_one (n : ℕ) : (1 : ℝ) ≤
      (Measure.pi fun _ : Fin n ↦ unitUniformMeasure).real
        {x : Fin n → ℝ | (1 / 2 : ℝ) ≤ |orderedUStatistic h x - 1|} +
      (Measure.pi fun _ : Fin n ↦ unitUniformMeasure).real
        {x : Fin n → ℝ | (1 / 2 : ℝ) ≤ |orderedUStatistic h x - 0|} := by
    let Pn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ unitUniformMeasure
    let S₁ : Set (Fin n → ℝ) := {x | (1 / 2 : ℝ) ≤ |orderedUStatistic h x - 1|}
    let S₂ : Set (Fin n → ℝ) := {x | (1 / 2 : ℝ) ≤ |orderedUStatistic h x - 0|}
    have huniv : (Set.univ : Set (Fin n → ℝ)) ⊆ S₁ ∪ S₂ := fun x _ ↦ by
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, S₁, S₂, not_or, not_le] at hnot
      have h1 : |1 - orderedUStatistic h x| < 1 / 2 := by rw [abs_sub_comm]; exact hnot.1
      have := (abs_add_le (1 - orderedUStatistic h x) (orderedUStatistic h x - 0)).trans_lt
        (add_lt_add h1 hnot.2)
      norm_num at this
    calc (1 : ℝ) = Pn.real Set.univ := probReal_univ.symm
      _ ≤ Pn.real (S₁ ∪ S₂) := measureReal_mono huniv
      _ ≤ Pn.real S₁ + Pn.real S₂ := measureReal_union_le S₁ S₂
  have hle_zero : (1 : ℝ) ≤ 0 + 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hsum hge_one
  linarith

end Witnesses

end ProbabilityTheory

end
