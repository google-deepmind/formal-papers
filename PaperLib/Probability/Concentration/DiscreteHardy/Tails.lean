module

public import PaperLib.Probability.Concentration.DiscreteHardy.Defs

import Mathlib.Analysis.PSeries
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Tail Ratios and First-Moment Integrability for Discrete Hardy Measures

This module establishes the tail-to-atom bound, the geometric lower bound on successive tail ratios,
and the first-moment integrability estimate implied by the discrete Muckenhoupt–Miclo constant
`PaperLib.ProbabilityTheory.muckenhouptMicloConst` for fully supported probability measures on `ℕ`
under standard Lean axioms.

## Main results

* `PaperLib.ProbabilityTheory.measure_Ici_ne_zero`,
  `PaperLib.ProbabilityTheory.measureReal_singleton_pos`,
  `PaperLib.ProbabilityTheory.measureReal_Ici_pos`,
  `PaperLib.ProbabilityTheory.measure_Ici_eq_add_singleton`,
  `PaperLib.ProbabilityTheory.measureReal_Ici_eq_add_singleton`: full-support positivity and
  tail-splitting helpers for probability measures on `ℕ`.
* `PaperLib.ProbabilityTheory.measure_Ici_div_singleton_le_one_add_muckenhouptMicloConst`,
  `PaperLib.ProbabilityTheory.iSup_div_singleton_le_one_add_muckenhouptMicloConst`,
  `PaperLib.ProbabilityTheory.one_add_inv_muckenhouptMicloConst_le_tail_ratio`,
  `PaperLib.ProbabilityTheory.one_add_inv_muckenhouptMicloConst_le_iInf_tail_ratio`: extended-real
  (`[0, ∞]`) tail-to-atom and successive tail-ratio bounds valid unconditionally for all
  `C_μ ∈ [0, ∞]`.
* `PaperLib.ProbabilityTheory.measureReal_Ici_div_singleton_le`,
  `PaperLib.ProbabilityTheory.one_add_inv_toReal_muckenhouptMicloConst_le_tail_ratio`,
  `PaperLib.ProbabilityTheory.one_add_toReal_muckenhouptMicloConst_div_le_tail_ratio`,
  `PaperLib.ProbabilityTheory.inv_one_add_toReal_muckenhouptMicloConst_le_measureReal_Ico_div_Ici`:
  real-valued tail-to-atom, successive tail-ratio, and interval-mass lower bounds under
  `muckenhouptMicloConst μ < ⊤`.
* `PaperLib.ProbabilityTheory.lintegral_natCast_le_one_add_muckenhouptMicloConst`,
  `PaperLib.ProbabilityTheory.integrable_natCast_of_muckenhouptMicloConst_lt_top`,
  `PaperLib.ProbabilityTheory.integral_natCast_le_one_add_toReal_muckenhouptMicloConst`:
  first-moment upper bound `∫⁻ k, k dμ ≤ 1 + C_μ` and `L¹(μ)` integrability when `C_μ < ⊤`.
* `PaperLib.ProbabilityTheory.lintegral_natCast_geometricMeasure_lt_top`,
  `PaperLib.ProbabilityTheory.geometricMeasure_real_tail_ratio`,
  `PaperLib.ProbabilityTheory.lintegral_natCast_telescopingNatMeasure`,
  `PaperLib.ProbabilityTheory.not_integrable_natCast_telescopingNatMeasure`: positive and sharpness
  witnesses on `ProbabilityTheory.geometricMeasure` and
  `PaperLib.ProbabilityTheory.telescopingNatMeasure`.

## References

* S. G. Bobkov and F. Götze, *Discrete isoperimetric and Poincaré-type inequalities*, Probab.
  Theory Related Fields **114** (1999), 245--277, doi:10.1007/s004400050225.
* M. Sh. Braverman and V. D. Stepanov, *On the Discrete Hardy Inequality*, Bull. London Math.
  Soc. **26** (1994), 283--287, doi:10.1112/blms/26.3.283.
* M. Fukushima, Y. Oshima, and M. Takeda, *Dirichlet Forms and Symmetric Markov Processes*,
  2nd rev. and ext. ed., Walter de Gruyter, 2011, doi:10.1515/9783110218091.
* D. A. Levin, Y. Peres, and E. L. Wilmer, *Markov Chains and Mixing Times*, American Mathematical
  Society, 2008, doi:10.1090/mbk/058.
* L. Miclo, *An example of application of discrete Hardy's inequalities*, Markov Process. Relat.
  Fields **5** (1999), 319--330.
* B. Muckenhoupt, *Hardy's inequality with weights*, Studia Math. **44** (1972), 31--38,
  doi:10.4064/sm-44-1-31-38.
* Bartłomiej Polaczyk, *$P$-log-Sobolev inequalities on $\mathbb{N}$*, arXiv:2309.01263 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### Full-support positivity and tail-splitting helpers -/

section FullSupportHelpers

/-- For a measure $\mu$ on $\mathbb{N}$ with full support ($\mu(\{k\}) \neq 0$ for all $k$), every
upper tail $[k, \infty)$ has nonzero measure. -/
theorem measure_Ici_ne_zero {μ : Measure ℕ} (hsupp : ∀ k, μ {k} ≠ 0) (k : ℕ) :
    μ (Set.Ici k) ≠ 0 :=
  fun h0 ↦ hsupp k (measure_mono_null (Set.singleton_subset_iff.mpr (Set.mem_Ici.mpr le_rfl)) h0)

/-- For a finite measure $\mu$ on $\mathbb{N}$ with full support, every singleton $\{k\}$ has
strictly positive real measure $\mu_{\mathbb{R}}(\{k\}) > 0$. -/
theorem measureReal_singleton_pos {μ : Measure ℕ} [IsFiniteMeasure μ]
    (hsupp : ∀ k, μ {k} ≠ 0) (k : ℕ) : 0 < μ.real {k} :=
  ENNReal.toReal_pos (hsupp k) (measure_ne_top μ {k})

/-- For a finite measure $\mu$ on $\mathbb{N}$ with full support, every upper tail $[k, \infty)$ has
strictly positive real measure $\mu_{\mathbb{R}}([k, \infty)) > 0$. -/
theorem measureReal_Ici_pos {μ : Measure ℕ} [IsFiniteMeasure μ]
    (hsupp : ∀ k, μ {k} ≠ 0) (k : ℕ) : 0 < μ.real (Set.Ici k) :=
  ENNReal.toReal_pos (measure_Ici_ne_zero hsupp k) (measure_ne_top μ (Set.Ici k))

/-- Splitting $[k, \infty) = \{k\} \cup [k + 1, \infty)$ yields
$\mu([k, \infty)) = \mu(\{k\}) + \mu([k + 1, \infty))$ in $[0, \infty]$. -/
theorem measure_Ici_eq_add_singleton (μ : Measure ℕ) (k : ℕ) :
    μ (Set.Ici k) = μ {k} + μ (Set.Ici (k + 1)) := by
  have hunion : Set.Ici k = {k} ∪ Set.Ici (k + 1) := by
    ext n; simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff]; omega
  have hdisj : Disjoint ({k} : Set ℕ) (Set.Ici (k + 1)) := by
    rw [Set.disjoint_singleton_left]; simp
  rw [hunion, measure_union hdisj MeasurableSet.of_discrete]

/-- Splitting $[k, \infty) = \{k\} \cup [k + 1, \infty)$ for a finite measure $\mu$ on $\mathbb{N}$
yields $\mu_{\mathbb{R}}([k, \infty)) = \mu_{\mathbb{R}}(\{k\}) + \mu_{\mathbb{R}}([k + 1, \infty))$
in $\mathbb{R}$. -/
theorem measureReal_Ici_eq_add_singleton (μ : Measure ℕ) [IsFiniteMeasure μ] (k : ℕ) :
    μ.real (Set.Ici k) = μ.real {k} + μ.real (Set.Ici (k + 1)) := by
  rw [measureReal_def, measureReal_def, measureReal_def, measure_Ici_eq_add_singleton,
    ENNReal.toReal_add (measure_ne_top μ {k}) (measure_ne_top μ (Set.Ici (k + 1)))]

end FullSupportHelpers

/-! ### Tail-to-atom and successive tail-ratio bounds -/

section TailRatioBounds

private lemma measure_Ici_succ_div_singleton_le_muckenhouptMicloConst {μ : Measure ℕ} (k : ℕ) :
    μ (Set.Ici (k + 1)) / μ {k} ≤ muckenhouptMicloConst μ := by
  have hterm : μ (Set.Ici (k + 1)) * (μ {k})⁻¹ ≤
      μ (Set.Ici (k + 1)) * ∑ l ∈ Finset.range (k + 1), (μ {l})⁻¹ := by
    refine mul_le_mul_right ?_ (μ (Set.Ici (k + 1)))
    exact Finset.single_le_sum (f := fun l ↦ (μ {l})⁻¹) (fun _ _ ↦ zero_le)
      (Finset.mem_range.mpr (Nat.lt_succ_self k))
  have hsup : μ (Set.Ici (k + 1)) * ∑ l ∈ Finset.range (k + 1), (μ {l})⁻¹ ≤
      muckenhouptMicloConst μ :=
    (muckenhouptMicloConst_le_iff.mp le_rfl) (k + 1) (Nat.succ_pos k)
  simpa only [div_eq_mul_inv] using hterm.trans hsup

/-- Pointwise extended-real tail-to-atom bound
$\mu([k, \infty)) / \mu(\{k\}) \le 1 + C_\mu$ in $[0, \infty]$ for a fully supported probability
measure $\mu$ on $\mathbb{N}$. -/
theorem measure_Ici_div_singleton_le_one_add_muckenhouptMicloConst {μ : Measure ℕ}
    [IsProbabilityMeasure μ] (hsupp : ∀ k, μ {k} ≠ 0) (k : ℕ) :
    μ (Set.Ici k) / μ {k} ≤ 1 + muckenhouptMicloConst μ := by
  rw [measure_Ici_eq_add_singleton, ENNReal.add_div,
    ENNReal.div_self (hsupp k) (measure_ne_top μ {k})]
  exact add_le_add_right (measure_Ici_succ_div_singleton_le_muckenhouptMicloConst k) 1

/-- Uniform extended-real tail-to-atom bound
$\sup_{k \ge 0} \mu([k, \infty)) / \mu(\{k\}) \le 1 + C_\mu$ in $[0, \infty]$ for a fully supported
probability measure $\mu$ on $\mathbb{N}$. -/
theorem iSup_div_singleton_le_one_add_muckenhouptMicloConst {μ : Measure ℕ}
    [IsProbabilityMeasure μ] (hsupp : ∀ k, μ {k} ≠ 0) :
    (⨆ k : ℕ, μ (Set.Ici k) / μ {k}) ≤ 1 + muckenhouptMicloConst μ :=
  iSup_le (measure_Ici_div_singleton_le_one_add_muckenhouptMicloConst hsupp)

/-- Pointwise extended-real successive tail-ratio lower bound
$1 + C_\mu^{-1} \le \mu([k - 1, \infty)) / \mu([k, \infty))$ in $[0, \infty]$ for all $k \ge 1$
(using the $[0, \infty]$ convention $\infty^{-1} = 0$). -/
theorem one_add_inv_muckenhouptMicloConst_le_tail_ratio {μ : Measure ℕ}
    [IsProbabilityMeasure μ] (hsupp : ∀ k, μ {k} ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    1 + (muckenhouptMicloConst μ)⁻¹ ≤ μ (Set.Ici (k - 1)) / μ (Set.Ici k) := by
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hsplit : μ (Set.Ici (k - 1)) = μ {k - 1} + μ (Set.Ici k) := by
    simpa only [hk_eq] using measure_Ici_eq_add_singleton μ (k - 1)
  rw [hsplit, ENNReal.add_div, ENNReal.div_self (measure_Ici_ne_zero hsupp k)
    (measure_ne_top μ (Set.Ici k)), add_comm (μ {k - 1} / μ (Set.Ici k)) 1]
  refine add_le_add_right ?_ 1
  rcases eq_or_ne (muckenhouptMicloConst μ) ⊤ with htop | hne_top
  · simp [htop]
  · have hstep : μ (Set.Ici k) / μ {k - 1} ≤ muckenhouptMicloConst μ := by
      simpa only [hk_eq] using measure_Ici_succ_div_singleton_le_muckenhouptMicloConst (μ := μ)
        (k - 1)
    have hinv := ENNReal.inv_le_inv.mpr hstep
    rw [ENNReal.inv_div (Or.inr (measure_ne_top μ (Set.Ici k)))
      (Or.inl (hsupp (k - 1)))] at hinv
    exact hinv

/-- Uniform extended-real successive tail-ratio lower bound
$1 + C_\mu^{-1} \le \inf_{k \ge 1} \mu([k - 1, \infty)) / \mu([k, \infty))$ in $[0, \infty]$ for a
fully supported probability measure $\mu$ on $\mathbb{N}$. -/
theorem one_add_inv_muckenhouptMicloConst_le_iInf_tail_ratio {μ : Measure ℕ}
    [IsProbabilityMeasure μ] (hsupp : ∀ k, μ {k} ≠ 0) :
    1 + (muckenhouptMicloConst μ)⁻¹ ≤
      ⨅ k : {k : ℕ // 1 ≤ k}, μ (Set.Ici (k.val - 1)) / μ (Set.Ici k.val) :=
  le_iInf fun k ↦ one_add_inv_muckenhouptMicloConst_le_tail_ratio hsupp k.property

/-- Real-valued tail-to-atom bound
$\mu_{\mathbb{R}}([k, \infty)) / \mu_{\mathbb{R}}(\{k\}) \le 1 + C_\mu.\mathrm{toReal}$ when
$C_\mu < \infty$. -/
theorem measureReal_Ici_div_singleton_le {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hsupp : ∀ k, μ {k} ≠ 0) (hC : muckenhouptMicloConst μ < ⊤) (k : ℕ) :
    μ.real (Set.Ici k) / μ.real {k} ≤ 1 + (muckenhouptMicloConst μ).toReal := by
  have hle := measure_Ici_div_singleton_le_one_add_muckenhouptMicloConst hsupp k
  have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hC.ne⟩) hle
  rwa [ENNReal.toReal_div, ← measureReal_def, ← measureReal_def,
    ENNReal.toReal_add ENNReal.one_ne_top hC.ne, ENNReal.toReal_one] at htr

/-- Real-valued successive tail-ratio lower bound
$1 + (C_\mu.\mathrm{toReal})^{-1} \le
  \mu_{\mathbb{R}}([k - 1, \infty)) / \mu_{\mathbb{R}}([k, \infty))$
for every $k \ge 1$ when $C_\mu < \infty$. -/
theorem one_add_inv_toReal_muckenhouptMicloConst_le_tail_ratio {μ : Measure ℕ}
    [IsProbabilityMeasure μ] (hsupp : ∀ k, μ {k} ≠ 0) (hC : muckenhouptMicloConst μ < ⊤)
    {k : ℕ} (hk : 1 ≤ k) :
    1 + ((muckenhouptMicloConst μ).toReal)⁻¹ ≤ μ.real (Set.Ici (k - 1)) / μ.real (Set.Ici k) := by
  have hCpos : 0 < (muckenhouptMicloConst μ).toReal :=
    ENNReal.toReal_pos (muckenhouptMicloConst_pos hsupp).ne' hC.ne
  have hle := one_add_inv_muckenhouptMicloConst_le_tail_ratio hsupp hk
  have htop : μ (Set.Ici (k - 1)) / μ (Set.Ici k) ≠ ⊤ :=
    ENNReal.div_ne_top (measure_ne_top μ (Set.Ici (k - 1))) (measure_Ici_ne_zero hsupp k)
  have htr := ENNReal.toReal_mono htop hle
  have hinv_ne_top : (muckenhouptMicloConst μ)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.toReal_pos_iff.mp hCpos).1.ne'
  rwa [ENNReal.toReal_div, ← measureReal_def, ← measureReal_def,
    ENNReal.toReal_add ENNReal.one_ne_top hinv_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_inv] at htr

/-- Fractional form of the real-valued successive tail-ratio lower bound:
$(1 + C_\mu.\mathrm{toReal}) / C_\mu.\mathrm{toReal} \le
  \mu_{\mathbb{R}}([k - 1, \infty)) / \mu_{\mathbb{R}}([k, \infty))$ for every $k \ge 1$ when
$C_\mu < \infty$. -/
theorem one_add_toReal_muckenhouptMicloConst_div_le_tail_ratio {μ : Measure ℕ}
    [IsProbabilityMeasure μ] (hsupp : ∀ k, μ {k} ≠ 0) (hC : muckenhouptMicloConst μ < ⊤)
    {k : ℕ} (hk : 1 ≤ k) :
    (1 + (muckenhouptMicloConst μ).toReal) / (muckenhouptMicloConst μ).toReal ≤
      μ.real (Set.Ici (k - 1)) / μ.real (Set.Ici k) := by
  have hCpos : 0 < (muckenhouptMicloConst μ).toReal :=
    ENNReal.toReal_pos (muckenhouptMicloConst_pos hsupp).ne' hC.ne
  have heq : (1 + (muckenhouptMicloConst μ).toReal) / (muckenhouptMicloConst μ).toReal =
      1 + ((muckenhouptMicloConst μ).toReal)⁻¹ := by
    field_simp [hCpos.ne']; ring
  rw [heq]
  exact one_add_inv_toReal_muckenhouptMicloConst_le_tail_ratio hsupp hC hk

/-- Relative interval-mass lower bound: for any $a < b$ in $\mathbb{N}$ and a fully supported
probability measure $\mu$ with $C_\mu < \infty$,
$(1 + C_\mu.\mathrm{toReal})^{-1} \le \mu_{\mathbb{R}}([a, b)) / \mu_{\mathbb{R}}([a, \infty))$. -/
theorem inv_one_add_toReal_muckenhouptMicloConst_le_measureReal_Ico_div_Ici {μ : Measure ℕ}
    [IsProbabilityMeasure μ] (hsupp : ∀ k, μ {k} ≠ 0) (hC : muckenhouptMicloConst μ < ⊤)
    {a b : ℕ} (hab : a < b) :
    (1 + (muckenhouptMicloConst μ).toReal)⁻¹ ≤ μ.real (Set.Ico a b) / μ.real (Set.Ici a) := by
  have hμa_pos : 0 < μ.real {a} := measureReal_singleton_pos hsupp a
  have htail_pos : 0 < μ.real (Set.Ici a) := measureReal_Ici_pos hsupp a
  have h1C_pos : 0 < 1 + (muckenhouptMicloConst μ).toReal := by
    linarith [ENNReal.toReal_nonneg (a := muckenhouptMicloConst μ)]
  have hbound : μ.real (Set.Ici a) ≤ (1 + (muckenhouptMicloConst μ).toReal) * μ.real {a} :=
    (div_le_iff₀ hμa_pos).mp (measureReal_Ici_div_singleton_le hsupp hC a)
  have hsub : μ.real {a} ≤ μ.real (Set.Ico a b) :=
    measureReal_mono (Set.singleton_subset_iff.mpr ⟨le_rfl, hab⟩)
  have hmul : μ.real (Set.Ici a) ≤ μ.real (Set.Ico a b) * (1 + (muckenhouptMicloConst μ).toReal) :=
    (hbound.trans (mul_le_mul_of_nonneg_left hsub h1C_pos.le)).trans_eq (mul_comm _ _)
  rw [le_div_iff₀ htail_pos, inv_mul_le_iff₀ h1C_pos,
    mul_comm (1 + (muckenhouptMicloConst μ).toReal)]
  exact hmul

end TailRatioBounds

/-! ### First-moment integrability from `muckenhouptMicloConst` -/

section FirstMomentIntegrability

private lemma lintegral_natCast_eq_tsum_Ici (μ : Measure ℕ) :
    ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ = ∑' m : ℕ, μ (Set.Ici (m + 1)) := by
  have hnat (k : ℕ) : (k : ℝ≥0∞) = ∑' m : ℕ, (Set.Ici (m + 1)).indicator (1 : ℕ → ℝ≥0∞) k := by
    rw [tsum_eq_sum (s := Finset.range k) fun m hm ↦ ?_]
    · calc (k : ℝ≥0∞) = ∑ _m ∈ Finset.range k, (1 : ℝ≥0∞) := by simp
        _ = ∑ m ∈ Finset.range k, (Set.Ici (m + 1)).indicator (1 : ℕ → ℝ≥0∞) k := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [Set.indicator_of_mem (Set.mem_Ici.mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hm))),
            Pi.one_apply]
    · have hnot : k ∉ Set.Ici (m + 1) := by
        simp only [Finset.mem_range, not_lt] at hm
        simp only [Set.mem_Ici, not_le]; omega
      rw [Set.indicator_of_notMem hnot]
  have hcongr : ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ =
      ∫⁻ k : ℕ, ∑' m : ℕ, (Set.Ici (m + 1)).indicator (1 : ℕ → ℝ≥0∞) k ∂μ := by
    congr 1 with k; exact hnat k
  rw [hcongr, lintegral_tsum fun _ ↦ Measurable.of_discrete.aemeasurable]
  congr 1 with m
  rw [lintegral_indicator_one MeasurableSet.of_discrete]

/-- Unconditional extended-real first-moment bound
$\int_{\mathbb{N}} k\,d\mu(k) \le 1 + C_\mu$ in $[0, \infty]$ for every fully supported probability
measure $\mu$ on $\mathbb{N}$. -/
theorem lintegral_natCast_le_one_add_muckenhouptMicloConst {μ : Measure ℕ}
    [IsProbabilityMeasure μ] (hsupp : ∀ k, μ {k} ≠ 0) :
    ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ ≤ 1 + muckenhouptMicloConst μ := by
  rw [lintegral_natCast_eq_tsum_Ici]
  have hterm (m : ℕ) : μ (Set.Ici (m + 1)) ≤ (1 + muckenhouptMicloConst μ) * μ {m} := by
    have h1 : μ (Set.Ici (m + 1)) ≤ μ (Set.Ici m) :=
      measure_mono (Set.Ici_subset_Ici.mpr (Nat.le_succ m))
    have h2 : μ (Set.Ici m) ≤ (1 + muckenhouptMicloConst μ) * μ {m} := by
      have hdiv := measure_Ici_div_singleton_le_one_add_muckenhouptMicloConst hsupp m
      exact (ENNReal.div_le_iff_le_mul (Or.inl (hsupp m))
        (Or.inl (measure_ne_top μ {m}))).mp hdiv
    exact h1.trans h2
  have hsum_singletons : ∑' m : ℕ, μ {m} = 1 := by
    calc ∑' m : ℕ, μ {m} = μ (⋃ m : ℕ, {m}) :=
          (measure_iUnion (fun i j hij ↦ Set.disjoint_singleton.mpr hij)
            fun _ ↦ MeasurableSet.of_discrete).symm
      _ = μ Set.univ := by rw [Set.iUnion_of_singleton]
      _ = 1 := measure_univ
  calc ∑' m : ℕ, μ (Set.Ici (m + 1))
      ≤ ∑' m : ℕ, (1 + muckenhouptMicloConst μ) * μ {m} := tsum_le_tsum hterm
    _ = (1 + muckenhouptMicloConst μ) * ∑' m : ℕ, μ {m} := ENNReal.tsum_mul_left
    _ = 1 + muckenhouptMicloConst μ := by rw [hsum_singletons, mul_one]

/-- Whenever a fully supported probability measure $\mu$ on $\mathbb{N}$ has finite discrete
Muckenhoupt–Miclo constant $C_\mu < \infty$, the identity function $k \mapsto (k : \mathbb{R})$ is
Bochner integrable with respect to $\mu$. -/
theorem integrable_natCast_of_muckenhouptMicloConst_lt_top {μ : Measure ℕ}
    [IsProbabilityMeasure μ] (hsupp : ∀ k, μ {k} ≠ 0) (hC : muckenhouptMicloConst μ < ⊤) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) μ := by
  refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq : (∫⁻ k : ℕ, ‖(k : ℝ)‖ₑ ∂μ) = ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ := by
    congr 1 with k
    rw [Real.eNorm_eq_ofReal (Nat.cast_nonneg k), ENNReal.ofReal_natCast]
  rw [heq]
  exact (lintegral_natCast_le_one_add_muckenhouptMicloConst hsupp).trans_lt
    (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hC⟩)

/-- Real-valued expectation upper bound $\int_{\mathbb{N}} k\,d\mu(k) \le 1 + C_\mu.\mathrm{toReal}$
for any fully supported probability measure $\mu$ on $\mathbb{N}$ with $C_\mu < \infty$. -/
theorem integral_natCast_le_one_add_toReal_muckenhouptMicloConst {μ : Measure ℕ}
    [IsProbabilityMeasure μ] (hsupp : ∀ k, μ {k} ≠ 0) (hC : muckenhouptMicloConst μ < ⊤) :
    ∫ k : ℕ, (k : ℝ) ∂μ ≤ 1 + (muckenhouptMicloConst μ).toReal := by
  have hle := lintegral_natCast_le_one_add_muckenhouptMicloConst hsupp
  have hint_eq : ∫ k : ℕ, (k : ℝ) ∂μ = (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun k ↦ Nat.cast_nonneg k)
      Measurable.of_discrete.aestronglyMeasurable]
    congr 1
    exact lintegral_congr fun k ↦ ENNReal.ofReal_natCast k
  rw [hint_eq]
  have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hC.ne⟩) hle
  rwa [ENNReal.toReal_add ENNReal.one_ne_top hC.ne, ENNReal.toReal_one] at htr

end FirstMomentIntegrability

/-! ### Benchmark and sharpness witnesses -/

section Witnesses

/-- For `ProbabilityTheory.geometricMeasure` with $0 < p < 1$, the successive tail ratio is
constantly $(1 - p)^{-1}$ for every $k \ge 1$. -/
theorem geometricMeasure_real_tail_ratio {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {k : ℕ} (hk : 1 ≤ k) :
    (geometricMeasure p).real (Set.Ici (k - 1)) / (geometricMeasure p).real (Set.Ici k) =
      (1 - (p : ℝ))⁻¹ := by
  have hp_ne0 : p ≠ 0 := by intro h; simp [h] at hp0
  have hr_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have h1 : (geometricMeasure p).real (Set.Ici (k - 1)) = (1 - (p : ℝ)) ^ (k - 1) :=
    TauCeti.Probability.geometricMeasure_real_Ici hp_ne0 (k - 1)
  have h2 : (geometricMeasure p).real (Set.Ici k) = (1 - (p : ℝ)) ^ (k - 1) * (1 - (p : ℝ)) := by
    have h2' : (geometricMeasure p).real (Set.Ici k) = (1 - (p : ℝ)) ^ k :=
      TauCeti.Probability.geometricMeasure_real_Ici hp_ne0 k
    rw [h2', ← pow_succ, Nat.sub_add_cancel hk]
  rw [h1, h2]
  have hpow_ne : (1 - (p : ℝ)) ^ (k - 1) ≠ 0 := (pow_pos hr_pos (k - 1)).ne'
  field_simp [hpow_ne, hr_pos.ne']

/-- Positive witness: `ProbabilityTheory.geometricMeasure` ($0 < p < 1$) has finite extended first
moment $\int_{\mathbb{N}} k\,d\mu(k) < \infty$ via
`PaperLib.ProbabilityTheory.lintegral_natCast_le_one_add_muckenhouptMicloConst`. -/
theorem lintegral_natCast_geometricMeasure_lt_top {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) :
    ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂geometricMeasure p < ⊤ :=
  (lintegral_natCast_le_one_add_muckenhouptMicloConst
    (geometricMeasure_singleton_ne_zero hp0 hp1)).trans_lt
    (ENNReal.add_lt_top.mpr
      ⟨ENNReal.one_lt_top, muckenhouptMicloConst_geometricMeasure_lt_top hp0 hp1⟩)

/-- Sharpness witness: `PaperLib.ProbabilityTheory.telescopingNatMeasure` (which has full support
and $C_\mu = \infty$) has infinite extended first moment $\int_{\mathbb{N}} k\,d\mu(k) = \infty$,
showing that $C_\mu < \infty$ cannot be dropped in
`PaperLib.ProbabilityTheory.integrable_natCast_of_muckenhouptMicloConst_lt_top`. -/
theorem lintegral_natCast_telescopingNatMeasure :
    ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂telescopingNatMeasure = ⊤ := by
  rw [lintegral_natCast_eq_tsum_Ici]
  have hterm (m : ℕ) : telescopingNatMeasure (Set.Ici (m + 1)) =
      ENNReal.ofReal (((m : ℝ) + 2)⁻¹) := by
    rw [telescopingNatMeasure_Ici]; push_cast; ring_nf
  simp_rw [hterm]
  by_contra hne_top
  have hsum : Summable (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) := by
    have htr := ENNReal.summable_toReal hne_top
    exact htr.congr fun m ↦ ENNReal.toReal_ofReal (by positivity)
  have hharm : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
    rw [← summable_nat_add_iff 2]
    exact hsum.congr fun m ↦ by push_cast; ring
  exact Real.not_summable_natCast_inv hharm

/-- Sharpness witness: the identity function $k \mapsto (k : \mathbb{R})$ is not Bochner
integrable with respect to `PaperLib.ProbabilityTheory.telescopingNatMeasure`. -/
theorem not_integrable_natCast_telescopingNatMeasure :
    ¬ Integrable (fun k : ℕ ↦ (k : ℝ)) telescopingNatMeasure := by
  intro hint
  have hfin : ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂telescopingNatMeasure < ⊤ := by
    have h := hint.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_eNorm] at h
    have heq : (∫⁻ k : ℕ, ‖(k : ℝ)‖ₑ ∂telescopingNatMeasure) =
        ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂telescopingNatMeasure := by
      congr 1 with k
      rw [Real.eNorm_eq_ofReal (Nat.cast_nonneg k), ENNReal.ofReal_natCast]
    rwa [heq] at h
  rw [lintegral_natCast_telescopingNatMeasure] at hfin
  exact lt_irrefl ⊤ hfin

end Witnesses

end PaperLib.ProbabilityTheory
