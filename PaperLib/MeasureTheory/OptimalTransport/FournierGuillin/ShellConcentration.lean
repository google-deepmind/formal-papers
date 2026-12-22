module

public import PaperLib.MeasureTheory.OptimalTransport.FournierGuillin.Calibration
public import PaperLib.MeasureTheory.OptimalTransport.FournierGuillin.ConcentrationToolkit
public import PaperLib.MeasureTheory.OptimalTransport.FournierGuillin.DyadicTree
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.SubGaussian

/-!
# Dyadic Annular Shell Decomposition and Inner-Shell Concentration

This module develops the intermediate shell-level concentration machinery used in the
Fournier–Guillin (2015) empirical $1$-Wasserstein concentration proof on $\mathrm{Fin}\,p \to
\mathbb{R}$:

1. **Stretched-exponential first-moment and empirical measurability helpers**:
   `norm_le_exp_rpow_of_one_lt`, `integrable_norm_of_exp_rpow`, `integral_norm_le_of_exp_rpow`,
   `hasFiniteMoment_one_of_exp_rpow`, `hasFiniteMoment_one_empirical`,
   `measureReal_empiricalMeasureOfFintype_eq_empiricalFreq`,
   `integral_norm_empiricalMeasureOfFintype`, `setIntegral_norm_empiricalMeasureOfFintype`, and
   `measurableSet_wassersteinEDist_empirical_le`.
2. **Bernstein concentration for empirical frequencies**:
   `measureReal_abs_empiricalFreq_sub_ge_le_bernstein` and
   `measureReal_sum_abs_empiricalFreq_sub_gt_le_bernstein` extend empirical-frequency concentration
   to variance-sensitive Bernstein bounds on single measurable sets and finite disjoint families.
3. **Dyadic annular shells and scale selection**:
   `fgDyadicShell` partitions $\overline{B}_\infty(0, 2^N) \subseteq (\mathrm{Fin}\,p \to
   \mathbb{R})$ into disjoint Borel shells $B_0 = \overline{B}_\infty(0, 1)$ and
   $B_n = \overline{B}_\infty(0, 2^n) \setminus \overline{B}_\infty(0, 2^{n-1})$ ($n \ge 1$),
   while `exists_nat_rpow_sub_one_ge`, `exists_outer_shell_cutoff`, `exists_truncation_scale`, and
   `exists_dyadic_depth_bound` select the truncation radius $R_\star = 2^{N_\star}$, outer-shell
   threshold $n_0$, and dyadic refinement depths $L_1, L_3$.
4. **Shell discrepancies, tolerances, and inner-shell level concentration**:
   `shellSupDiff`, `dyadicCellL1Err`, `fgInnerTol`, `fgMidTol`, `sum_fgInnerTol_le`,
   `sum_fgMidTol_le`, and `fg_inner_level_prob_le` bound the dyadic tree deviations on inner
   shells $n \le n_0$.

## Main declarations

- `MeasureTheory.norm_le_exp_rpow_of_one_lt`, `MeasureTheory.integrable_norm_of_exp_rpow`,
  `MeasureTheory.integral_norm_le_of_exp_rpow`, `MeasureTheory.hasFiniteMoment_one_of_exp_rpow`,
  `MeasureTheory.hasFiniteMoment_one_empirical`,
  `MeasureTheory.measureReal_empiricalMeasureOfFintype_eq_empiricalFreq`,
  `MeasureTheory.integral_norm_empiricalMeasureOfFintype`,
  `MeasureTheory.setIntegral_norm_empiricalMeasureOfFintype`,
  `MeasureTheory.measurableSet_wassersteinEDist_empirical_le`.
- `MeasureTheory.measureReal_abs_empiricalFreq_sub_ge_le_bernstein`,
  `MeasureTheory.measureReal_sum_abs_empiricalFreq_sub_gt_le_bernstein`.
- `MeasureTheory.fgDyadicShell`, `MeasureTheory.measurableSet_fgDyadicShell`,
  `MeasureTheory.fgDyadicShell_subset_closedBall`, `MeasureTheory.pairwise_disjoint_fgDyadicShell`,
  `MeasureTheory.closedBall_subset_iUnion_fgDyadicShell`,
  `MeasureTheory.measureReal_fgDyadicShell_le`,
  `MeasureTheory.sum_half_pow_succ_le`, `MeasureTheory.sum_inv_sq_le`.
- `MeasureTheory.exists_nat_rpow_sub_one_ge`, `MeasureTheory.exists_outer_shell_cutoff`,
  `MeasureTheory.exists_truncation_scale`, `MeasureTheory.exists_dyadic_depth_bound`.
- `MeasureTheory.shellSupDiff`, `MeasureTheory.dyadicCellL1Err`,
  `MeasureTheory.shellSupDiff_le_dyadicCellL1Err`, `MeasureTheory.shellSupDiff_le_two_pow_mul`,
  `MeasureTheory.fgInnerTol`, `MeasureTheory.fgMidTol`, `MeasureTheory.fgInnerTol_pos`,
  `MeasureTheory.fgMidTol_pos`, `MeasureTheory.sum_fgInnerTol_le`, `MeasureTheory.sum_fgMidTol_le`,
  `MeasureTheory.two_mul_two_pow_mul_exp_eq`, `MeasureTheory.exp_sub_mul_log_two`,
  `MeasureTheory.fg_inner_level_prob_le`.

## References

* Francesco Micheli, Anastasios Tsiamis, John Lygeros, *Data-Driven Distributionally Robust
  System Level Synthesis*, arXiv:2405.18142 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Empirical Measure and Stretched-Exponential Moment Helpers -/

section Helpers

/-- Elementary pointwise bound $\lVert x \rVert \le \exp(\lVert x \rVert^a)$ for every $a > 1$. -/
lemma norm_le_exp_rpow_of_one_lt {E : Type*} [SeminormedAddCommGroup E]
    {a : ℝ} (ha : 1 < a) (x : E) : ‖x‖ ≤ Real.exp (‖x‖ ^ a) := by
  have hya : 0 ≤ ‖x‖ ^ a := Real.rpow_nonneg (norm_nonneg x) a
  have hexp : ‖x‖ ^ a ≤ Real.exp (‖x‖ ^ a) := by have := Real.add_one_le_exp (‖x‖ ^ a); linarith
  by_cases hx1 : ‖x‖ ≤ 1
  · exact hx1.trans (Real.one_le_exp hya)
  · exact (by simpa using Real.rpow_le_rpow_of_exponent_le (not_le.1 hx1).le ha.le :
      ‖x‖ ≤ ‖x‖ ^ a).trans hexp

/-- Bochner integrability of the norm under stretched-exponential integrability ($a > 1$). -/
lemma integrable_norm_of_exp_rpow {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {a : ℝ} (ha : 1 < a)
    (hint : Integrable (fun x ↦ Real.exp (‖x‖ ^ a)) μ) : Integrable (fun x ↦ ‖x‖) μ := by
  refine hint.mono' continuous_norm.measurable.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]
  exact norm_le_exp_rpow_of_one_lt ha x

/-- Upper bound $\int \lVert x \rVert\,d\mu(x) \le A$ whenever
$\int \exp(\lVert x \rVert^a)\,d\mu(x) \le A$ ($a > 1$). -/
lemma integral_norm_le_of_exp_rpow {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {a A : ℝ} (ha : 1 < a)
    (hint : Integrable (fun x ↦ Real.exp (‖x‖ ^ a)) μ)
    (hA : ∫ x, Real.exp (‖x‖ ^ a) ∂μ ≤ A) : ∫ x, ‖x‖ ∂μ ≤ A :=
  (integral_mono (integrable_norm_of_exp_rpow ha hint) hint
    (norm_le_exp_rpow_of_one_lt ha)).trans hA

/-- Finiteness of the first Wasserstein moment `TauCeti.HasFiniteMoment 1 μ` under
stretched-exponential integrability ($a > 1$). -/
lemma hasFiniteMoment_one_of_exp_rpow {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {a : ℝ} (ha : 1 < a)
    (hint : Integrable (fun x ↦ Real.exp (‖x‖ ^ a)) μ) : TauCeti.HasFiniteMoment 1 μ := by
  have hfin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [← lintegral_one]
    refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hint.hasFiniteIntegral
    have h1 : (1 : ℝ) ≤ Real.exp (‖x‖ ^ a) :=
      Real.one_le_exp (Real.rpow_nonneg (norm_nonneg x) a)
    have h2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (‖x‖ ^ a)) :=
      ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal h1
    exact h2.trans (Real.ofReal_le_eNorm _)
  refine (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
    one_ne_zero ENNReal.one_ne_top (0 : E) μ).2 ?_
  simp only [ENNReal.toReal_one, ENNReal.rpow_one]
  have heq : (fun z : E ↦ edist (0 : E) z) = fun z : E ↦ ENNReal.ofReal ‖z‖ := by
    ext z; rw [edist_dist, dist_zero_left]
  rw [heq]
  exact (integrable_norm_of_exp_rpow ha hint).lintegral_lt_top.ne

/-- Every nonempty finite empirical measure has finite first Wasserstein moment. -/
lemma hasFiniteMoment_one_empirical {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (hdE : Measurable fun z : E × E ↦ edist z.1 z.2)
    {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → E) :
    TauCeti.HasFiniteMoment 1 (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) := by
  obtain ⟨i₀⟩ := ‹Nonempty κ›
  have hsec : Measurable fun z : E ↦ edist (x i₀) z :=
    hdE.comp (measurable_const.prodMk measurable_id)
  refine (TauCeti.hasFiniteMoment_iff_wassersteinEDist_dirac_ne_top hdE (x i₀) _).2 ?_
  rw [TauCeti.wassersteinEDist_dirac_left hdE,
    eLpNorm_one_eq_lintegral_eNorm hsec.aestronglyMeasurable]
  simp only [eNorm_eq_self]
  rw [TauCeti.Probability.lintegral_empiricalMeasureOfFintype hsec]
  exact (ENNReal.mul_lt_top
    (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (Fintype.card_pos (α := κ)).ne')).lt_top
    (ENNReal.sum_lt_top.2 fun i _ ↦ edist_lt_top (x i₀) (x i))).ne

/-- Identification of the real-valued empirical measure of a measurable set with `empiricalFreq`. -/
lemma measureReal_empiricalMeasureOfFintype_eq_empiricalFreq
    {E : Type*} [MeasurableSpace E] {S : Set E} (hS : MeasurableSet S)
    {K : ℕ} [NeZero K] (ω : Fin K → E) :
    (TauCeti.Probability.empiricalMeasureOfFintype ω : Measure E).real S =
      empiricalFreq S ω := by
  rw [Measure.real, TauCeti.Probability.empiricalMeasureOfFintype_apply hS, empiricalFreq_def,
    Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun k _ ↦ by by_cases hk : ω k ∈ S <;> simp [hk])]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; by_cases hk : ω k ∈ S <;> simp [hk]

/-- Bochner integral of the norm against the empirical measure of a finite sample. -/
lemma integral_norm_empiricalMeasureOfFintype
    {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {K : ℕ} [NeZero K] (ω : Fin K → E) :
    ∫ x, ‖x‖ ∂(TauCeti.Probability.empiricalMeasureOfFintype ω : Measure E) =
      (K : ℝ)⁻¹ * ∑ k : Fin K, ‖ω k‖ := by
  rw [TauCeti.Probability.integral_empiricalMeasureOfFintype continuous_norm.stronglyMeasurable,
    Fintype.card_fin, smul_eq_mul]

/-- Set Bochner integral of the norm against the empirical measure of a finite sample. -/
lemma setIntegral_norm_empiricalMeasureOfFintype
    {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {S : Set E} (hS : MeasurableSet S) {K : ℕ} [NeZero K] (ω : Fin K → E) :
    ∫ x in S, ‖x‖ ∂(TauCeti.Probability.empiricalMeasureOfFintype ω : Measure E) =
      (K : ℝ)⁻¹ * ∑ k : Fin K, S.indicator (fun x ↦ ‖x‖) (ω k) := by
  rw [← integral_indicator hS, TauCeti.Probability.integral_empiricalMeasureOfFintype
    (continuous_norm.stronglyMeasurable.indicator hS), Fintype.card_fin, smul_eq_mul]

private lemma measureReal_le_exp_neg_rpow_of_subset
    {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {a A r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hint : Integrable (fun x ↦ Real.exp (‖x‖ ^ a)) μ)
    (hA : ∫ x, Real.exp (‖x‖ ^ a) ∂μ ≤ A)
    {S : Set E} (hS : MeasurableSet S) (hsub : ∀ x ∈ S, r ≤ ‖x‖) :
    μ.real S ≤ A * Real.exp (-r ^ a) := by
  have hmono : Real.exp (r ^ a) * μ.real S ≤ A := by
    calc Real.exp (r ^ a) * μ.real S = ∫ _ in S, Real.exp (r ^ a) ∂μ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in S, Real.exp (‖x‖ ^ a) ∂μ :=
          setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn hS
            fun x hx ↦ Real.exp_le_exp.2 (Real.rpow_le_rpow hr (hsub x hx) ha)
      _ ≤ ∫ x, Real.exp (‖x‖ ^ a) ∂μ :=
          setIntegral_le_integral hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      _ ≤ A := hA
  calc μ.real S = Real.exp (-r ^ a) * (Real.exp (r ^ a) * μ.real S) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-r ^ a) * A := mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le
    _ = A * Real.exp (-r ^ a) := mul_comm _ _

private lemma toReal_wassersteinEDist_one_empirical_sub_le
    {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (hdE : Measurable fun z : E × E ↦ edist z.1 z.2)
    {K : ℕ} [NeZero K] (ω₁ ω₂ : Fin K → E) :
    (TauCeti.wassersteinEDist 1
      (TauCeti.Probability.empiricalMeasureOfFintype ω₁ : Measure E)
      (TauCeti.Probability.empiricalMeasureOfFintype ω₂ : Measure E)).toReal ≤ dist ω₁ ω₂ := by
  let π : Measure (E × E) := ((K : ℕ) : ℝ≥0∞)⁻¹ • ∑ k : Fin K, Measure.dirac (ω₁ k, ω₂ k)
  have hfst : π.fst = (TauCeti.Probability.empiricalMeasureOfFintype ω₁ : Measure E) := by
    ext s hs
    rw [Measure.fst_apply hs, TauCeti.Probability.empiricalMeasureOfFintype_apply hs,
      Fintype.card_fin]
    simp only [π, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, Measure.dirac_apply' _ (measurable_fst hs)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; by_cases hk : ω₁ k ∈ s <;> simp [hk]
  have hsnd : π.snd = (TauCeti.Probability.empiricalMeasureOfFintype ω₂ : Measure E) := by
    ext s hs
    rw [Measure.snd_apply hs, TauCeti.Probability.empiricalMeasureOfFintype_apply hs,
      Fintype.card_fin]
    simp only [π, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, Measure.dirac_apply' _ (measurable_snd hs)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; by_cases hk : ω₂ k ∈ s <;> simp [hk]
  have hle : TauCeti.wassersteinEDist 1
      (TauCeti.Probability.empiricalMeasureOfFintype ω₁ : Measure E)
      (TauCeti.Probability.empiricalMeasureOfFintype ω₂ : Measure E) ≤
      ((K : ℕ) : ℝ≥0∞)⁻¹ * ∑ k : Fin K, edist (ω₁ k) (ω₂ k) := by
    refine (TauCeti.wassersteinEDist_le ⟨hfst, hsnd⟩ 1).trans_eq ?_
    rw [eLpNorm_one_eq_lintegral_eNorm hdE.aestronglyMeasurable]
    simp only [eNorm_eq_self, π, lintegral_smul_measure, lintegral_finsetSum_measure,
      lintegral_dirac' _ hdE, smul_eq_mul]
  have hfin_rhs : ((K : ℕ) : ℝ≥0∞)⁻¹ * ∑ k : Fin K, edist (ω₁ k) (ω₂ k) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by simp [NeZero.ne K]))
      (ENNReal.sum_ne_top.2 fun _ _ ↦ edist_ne_top _ _)
  have htoReal : (TauCeti.wassersteinEDist 1
      (TauCeti.Probability.empiricalMeasureOfFintype ω₁ : Measure E)
      (TauCeti.Probability.empiricalMeasureOfFintype ω₂ : Measure E)).toReal ≤
      (K : ℝ)⁻¹ * ∑ k : Fin K, dist (ω₁ k) (ω₂ k) := by
    refine (ENNReal.toReal_mono hfin_rhs hle).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_sum (fun _ _ ↦ edist_ne_top _ _)]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 (NeZero.pos K)
  have hsum_le : ∑ k : Fin K, dist (ω₁ k) (ω₂ k) ≤ (K : ℝ) * dist ω₁ ω₂ :=
    (Finset.sum_le_sum fun k _ ↦ dist_le_pi_dist ω₁ ω₂ k).trans_eq
      (by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  calc (TauCeti.wassersteinEDist 1
        (TauCeti.Probability.empiricalMeasureOfFintype ω₁ : Measure E)
        (TauCeti.Probability.empiricalMeasureOfFintype ω₂ : Measure E)).toReal
      ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, dist (ω₁ k) (ω₂ k) := htoReal
    _ ≤ (K : ℝ)⁻¹ * ((K : ℝ) * dist ω₁ ω₂) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hK_pos.le)
    _ = dist ω₁ ω₂ := by rw [← mul_assoc, inv_mul_cancel₀ hK_pos.ne', one_mul]

/-- Borel measurability of the sublevel set
$\{\omega \in E^K : W_1(\mu, \hat{\mu}_\omega) \le \varepsilon\}$ via $1$-Lipschitz continuity
of $\omega \mapsto W_1(\mu, \hat{\mu}_\omega)$. -/
lemma measurableSet_wassersteinEDist_empirical_le
    {E : Type*} [PseudoMetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 1 μ)
    {K : ℕ} [NeZero K] {ε : ℝ} (hε : 0 ≤ ε) :
    MeasurableSet {ω : Fin K → E |
      TauCeti.wassersteinEDist 1 μ (TauCeti.Probability.empiricalMeasureOfFintype ω) ≤
        ENNReal.ofReal ε} := by
  have hdE : Measurable fun z : E × E ↦ edist z.1 z.2 := measurable_edist
  let ν : (Fin K → E) → Measure E := fun ω ↦
    (TauCeti.Probability.empiricalMeasureOfFintype ω : Measure E)
  have hfin (ω : Fin K → E) : TauCeti.wassersteinEDist 1 μ (ν ω) ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment hdE hμ).1
      (hasFiniteMoment_one_empirical hdE ω)
  have hfin_emp (ω₁ ω₂ : Fin K → E) : TauCeti.wassersteinEDist 1 (ν ω₁) (ν ω₂) ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment hdE
      (hasFiniteMoment_one_empirical hdE ω₁)).1 (hasFiniteMoment_one_empirical hdE ω₂)
  have hlip : LipschitzWith 1 fun ω : Fin K → E ↦ (TauCeti.wassersteinEDist 1 μ (ν ω)).toReal := by
    refine LipschitzWith.of_dist_le_mul fun ω₁ ω₂ ↦ ?_
    rw [Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
    have hstep (a b : Fin K → E) :
        (TauCeti.wassersteinEDist 1 μ (ν a)).toReal ≤
          (TauCeti.wassersteinEDist 1 μ (ν b)).toReal + dist a b := by
      have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin b, hfin_emp b a⟩)
        (TauCeti.wassersteinEDist_triangle hdE le_rfl (μ := μ) (ν := ν b) (ρ := ν a))
      rw [ENNReal.toReal_add (hfin b) (hfin_emp b a)] at hto
      linarith [toReal_wassersteinEDist_one_empirical_sub_le hdE b a, dist_comm b a]
    exact ⟨by linarith [hstep ω₂ ω₁, dist_comm ω₁ ω₂], by linarith [hstep ω₁ ω₂]⟩
  have heq : {ω : Fin K → E | TauCeti.wassersteinEDist 1 μ (ν ω) ≤ ENNReal.ofReal ε} =
      {ω : Fin K → E | (TauCeti.wassersteinEDist 1 μ (ν ω)).toReal ≤ ε} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ENNReal.toReal_le_of_le_ofReal hε h,
      fun h ↦ (ENNReal.ofReal_toReal (hfin ω)) ▸ ENNReal.ofReal_le_ofReal h⟩
  rw [heq]; exact (isClosed_le hlip.continuous continuous_const).measurableSet

end Helpers

/-! ### Bernstein Concentration for Low-Probability Empirical Frequencies -/

section Bernstein

private lemma exp_le_one_add_add_two_sq {u : ℝ} (hu : u ≤ 1) :
    Real.exp u ≤ 1 + u + 2 * u ^ 2 := by
  have hpos : 0 < 1 - u / 2 := by linarith
  have h1 : 1 - u / 2 ≤ Real.exp (-u / 2) := by
    have := Real.add_one_le_exp (-u / 2); linarith
  have hsq : (1 - u / 2) ^ 2 ≤ Real.exp (-u) := by
    calc (1 - u / 2) ^ 2 = (1 - u / 2) * (1 - u / 2) := sq _
      _ ≤ Real.exp (-u / 2) * Real.exp (-u / 2) := mul_self_le_mul_self hpos.le h1
      _ = Real.exp (-u) := by rw [← Real.exp_add]; ring_nf
  have hexp_mul : Real.exp u * (1 - u / 2) ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
  have hpoly : 1 ≤ (1 + u + 2 * u ^ 2) * (1 - u / 2) ^ 2 := by
    have hnonneg : 0 ≤ (1 / 4 : ℝ) * u ^ 2 * ((1 - u) * (5 - 2 * u)) :=
      mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
    linarith [show (1 + u + 2 * u ^ 2) * (1 - u / 2) ^ 2 - 1 =
      (1 / 4 : ℝ) * u ^ 2 * ((1 - u) * (5 - 2 * u)) by ring]
  exact le_of_mul_le_mul_right (hexp_mul.trans hpoly) (sq_pos_of_pos hpos)

/-- **Bernstein concentration for single-set empirical frequencies.**
For a probability measure $\mu$, a measurable set $S$, $K \ge 1$, and $t > 0$,
$$(\mu^{\otimes K})\bigl\{\omega : t \le \lvert \hat{\mu}_\omega(S) - \mu(S) \rvert\bigr\}
  \le 2 \exp\Bigl(-\frac{K t^2}{8 \max(\mu(S), t / 2)}\Bigr).$$ -/
theorem measureReal_abs_empiricalFreq_sub_ge_le_bernstein
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {S : Set X} (hS : MeasurableSet S) {K : ℕ} (hK : 0 < K) {t : ℝ} (ht : 0 < t) :
    (Measure.pi fun _ : Fin K ↦ μ).real {ω | t ≤ |empiricalFreq S ω - μ.real S|} ≤
      2 * Real.exp (-(K : ℝ) * t ^ 2 / (8 * max (μ.real S) (t / 2))) := by
  let P : Measure (Fin K → X) := Measure.pi fun _ : Fin K ↦ μ
  let f : X → ℝ := fun x ↦ S.indicator (fun _ ↦ (1 : ℝ)) x - μ.real S
  have hf_meas : Measurable f := (measurable_const.indicator hS).sub measurable_const
  have hf_abs_le : ∀ x : X, |f x| ≤ 1 := fun x ↦ by
    have h0 := Set.indicator_nonneg (s := S) (f := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) x
    have h1 := Set.indicator_le_self' (s := S) (f := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) x
    have hp0 : 0 ≤ μ.real S := measureReal_nonneg
    have hp1 : μ.real S ≤ 1 := (measureReal_mono (Set.subset_univ S)).trans_eq probReal_univ
    rw [abs_le]; exact ⟨by simp only [f]; linarith, by simp only [f]; linarith⟩
  have hind : Integrable (fun x ↦ S.indicator (fun _ ↦ (1 : ℝ)) x) μ :=
    (integrable_const (1 : ℝ)).indicator hS
  have hf_int : ∫ x, f x ∂μ = 0 := by
    rw [integral_sub hind (integrable_const _), integral_indicator_const 1 hS, integral_const,
      probReal_univ, smul_eq_mul, smul_eq_mul, mul_one, one_mul, sub_self]
  have hf_sq_int : ∫ x, f x ^ 2 ∂μ ≤ μ.real S := by
    have hsq_eq : (fun x : X ↦ f x ^ 2) =
        fun x : X ↦ (1 - 2 * μ.real S) * S.indicator (fun _ ↦ (1 : ℝ)) x + (μ.real S) ^ 2 := by
      ext x; by_cases hx : x ∈ S <;> simp [f, hx]; ring
    rw [hsq_eq, integral_add (hind.const_mul _) (integrable_const _), integral_const_mul,
      integral_indicator_const 1 hS, integral_const, probReal_univ, smul_eq_mul, smul_eq_mul,
      mul_one, one_mul]
    have hp0 : 0 ≤ μ.real S := measureReal_nonneg; nlinarith
  let v : ℝ := max (μ.real S) (t / 2)
  have hv_pos : 0 < v := lt_of_lt_of_le (half_pos ht) (le_max_right _ _)
  let s : ℝ := t / (4 * v)
  have hs_nonneg : 0 ≤ s := div_nonneg ht.le (by positivity)
  have hs_le_one : s ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [show t / 2 ≤ v from le_max_right _ _]
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have htail_signed (g : X → ℝ) (hg_meas : Measurable g) (hg_abs : ∀ x, |g x| ≤ 1)
      (hg_int : ∫ x, g x ∂μ = 0) (hg_sq : ∫ x, g x ^ 2 ∂μ ≤ μ.real S) :
      P.real {ω | (K : ℝ) * t ≤ ∑ k : Fin K, g (ω k)} ≤ Real.exp (-(K : ℝ) * t ^ 2 / (8 * v)) := by
    have h1_int : Integrable (fun x ↦ Real.exp (s * g x)) μ :=
      (integrable_const (Real.exp 1)).mono' (hg_meas.const_mul s).exp.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.2 (by have h1 := (abs_le.1 (hg_abs x)).2; nlinarith))
    have hg_int1 : Integrable g μ :=
      (integrable_const (1 : ℝ)).mono' hg_meas.aestronglyMeasurable (ae_of_all _ hg_abs)
    have hg_int2 : Integrable (fun x ↦ g x ^ 2) μ :=
      (integrable_const (1 : ℝ)).mono' (hg_meas.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; have h := hg_abs x; rw [abs_le] at h; nlinarith)
    have h1_mgf : ∫ x, Real.exp (s * g x) ∂μ ≤ Real.exp (2 * s ^ 2 * μ.real S) := by
      have hpt : ∀ x : X, Real.exp (s * g x) ≤ 1 + s * g x + 2 * s ^ 2 * g x ^ 2 := fun x ↦ by
        have h1 := (abs_le.1 (hg_abs x)).2
        calc Real.exp (s * g x) ≤ 1 + s * g x + 2 * (s * g x) ^ 2 :=
              exp_le_one_add_add_two_sq (by nlinarith)
          _ = 1 + s * g x + 2 * s ^ 2 * g x ^ 2 := by ring
      have hint_le : ∫ x, Real.exp (s * g x) ∂μ ≤ 1 + 2 * s ^ 2 * μ.real S := by
        calc ∫ x, Real.exp (s * g x) ∂μ ≤ ∫ x, (1 + s * g x + 2 * s ^ 2 * g x ^ 2) ∂μ :=
              integral_mono h1_int
                (((integrable_const (1 : ℝ)).add (hg_int1.const_mul s)).add
                  (hg_int2.const_mul (2 * s ^ 2))) hpt
          _ = (∫ x : X, (1 + s * g x) ∂μ) + ∫ x, 2 * s ^ 2 * g x ^ 2 ∂μ :=
              integral_add ((integrable_const (1 : ℝ)).add (hg_int1.const_mul s))
                (hg_int2.const_mul (2 * s ^ 2))
          _ = (∫ _ : X, (1 : ℝ) ∂μ) + (∫ x, s * g x ∂μ) + ∫ x, 2 * s ^ 2 * g x ^ 2 ∂μ := by
              rw [integral_add (integrable_const (1 : ℝ)) (hg_int1.const_mul s)]
          _ = 1 + s * ∫ x, g x ∂μ + 2 * s ^ 2 * ∫ x, g x ^ 2 ∂μ := by
              rw [integral_const, probReal_univ, smul_eq_mul, mul_one, integral_const_mul,
                integral_const_mul]
          _ ≤ 1 + 2 * s ^ 2 * μ.real S := by
              rw [hg_int, mul_zero, add_zero]
              linarith [mul_le_mul_of_nonneg_left hg_sq (by positivity : 0 ≤ 2 * s ^ 2)]
      linarith [Real.add_one_le_exp (2 * s ^ 2 * μ.real S)]
    have hprod_eq : (fun ω : Fin K → X ↦ Real.exp (s * ∑ k : Fin K, g (ω k))) =
        fun ω : Fin K → X ↦ ∏ k : Fin K, Real.exp (s * g (ω k)) := by
      ext ω; rw [Finset.mul_sum, Real.exp_sum]
    have hprod_int : Integrable (fun ω : Fin K → X ↦ Real.exp (s * ∑ k : Fin K, g (ω k))) P := by
      rw [hprod_eq]; exact Integrable.fintype_prod fun _ ↦ h1_int
    have hprod_mgf : ProbabilityTheory.mgf (fun ω : Fin K → X ↦ ∑ k : Fin K, g (ω k)) P s ≤
        Real.exp ((K : ℝ) * (2 * s ^ 2 * μ.real S)) := by
      rw [ProbabilityTheory.mgf, hprod_eq]
      dsimp only [P]
      rw [integral_fintype_prod_eq_pow (fun x ↦ Real.exp (s * g x)), Fintype.card_fin]
      exact (pow_le_pow_left₀ (integral_nonneg fun _ ↦ (Real.exp_pos _).le) h1_mgf K).trans_eq
        (Real.exp_natCast_mul _ _).symm
    have hexp_simpl : -s * ((K : ℝ) * t) + (K : ℝ) * (2 * s ^ 2 * μ.real S) ≤
        -(K : ℝ) * t ^ 2 / (8 * v) := by
      have h1 : 2 * s ^ 2 * μ.real S ≤ 2 * s ^ 2 * v :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      have hcalc : -s * t + 2 * s ^ 2 * v = -t ^ 2 / (8 * v) := by
        dsimp only [s]; field_simp [hv_pos.ne']; ring
      calc -s * ((K : ℝ) * t) + (K : ℝ) * (2 * s ^ 2 * μ.real S)
          = (K : ℝ) * (-s * t + 2 * s ^ 2 * μ.real S) := by ring
        _ ≤ (K : ℝ) * (-s * t + 2 * s ^ 2 * v) :=
            mul_le_mul_of_nonneg_left (by linarith) hK_pos.le
        _ = -(K : ℝ) * t ^ 2 / (8 * v) := by rw [hcalc]; ring
    calc P.real {ω | (K : ℝ) * t ≤ ∑ k : Fin K, g (ω k)}
        ≤ Real.exp (-s * ((K : ℝ) * t)) *
            ProbabilityTheory.mgf (fun ω : Fin K → X ↦ ∑ k : Fin K, g (ω k)) P s :=
          ProbabilityTheory.measure_ge_le_exp_mul_mgf ((K : ℝ) * t) hs_nonneg hprod_int
      _ ≤ Real.exp (-s * ((K : ℝ) * t)) * Real.exp ((K : ℝ) * (2 * s ^ 2 * μ.real S)) :=
          mul_le_mul_of_nonneg_left hprod_mgf (Real.exp_pos _).le
      _ = Real.exp (-s * ((K : ℝ) * t) + (K : ℝ) * (2 * s ^ 2 * μ.real S)) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(K : ℝ) * t ^ 2 / (8 * v)) := Real.exp_le_exp.2 hexp_simpl
  have hfreq_iff (c : ℝ) (ω : Fin K → X) :
      t ≤ c * (empiricalFreq S ω - μ.real S) ↔ (K : ℝ) * t ≤ ∑ k : Fin K, c * f (ω k) := by
    simp only [empiricalFreq_def, f, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    constructor
    · intro h
      have hmul := mul_le_mul_of_nonneg_left h hK_pos.le
      have h1 : (K : ℝ) * (c * ((K : ℝ)⁻¹ * ∑ k : Fin K,
          S.indicator (fun _ ↦ (1 : ℝ)) (ω k) - μ.real S)) =
          c * ((∑ k : Fin K, S.indicator (fun _ ↦ (1 : ℝ)) (ω k)) - (K : ℝ) * μ.real S) := by
        field_simp [hK_pos.ne']
      linarith
    · intro h
      have hmul := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hK_pos.le)
      have h1 : (K : ℝ)⁻¹ * (c * ((∑ k : Fin K,
          S.indicator (fun _ ↦ (1 : ℝ)) (ω k)) - (K : ℝ) * μ.real S)) =
          c * ((K : ℝ)⁻¹ * ∑ k : Fin K, S.indicator (fun _ ↦ (1 : ℝ)) (ω k) - μ.real S) := by
        field_simp [hK_pos.ne']
      have h2 : (K : ℝ)⁻¹ * ((K : ℝ) * t) = t := by field_simp [hK_pos.ne']
      linarith
  have hpos_tail : P.real {ω | t ≤ empiricalFreq S ω - μ.real S} ≤
      Real.exp (-(K : ℝ) * t ^ 2 / (8 * v)) := by
    have heq : {ω : Fin K → X | t ≤ empiricalFreq S ω - μ.real S} =
        {ω : Fin K → X | (K : ℝ) * t ≤ ∑ k : Fin K, f (ω k)} := by
      ext ω; simp only [Set.mem_ofPred_eq]; simpa using hfreq_iff 1 ω
    rw [heq]; exact htail_signed f hf_meas hf_abs_le hf_int hf_sq_int
  have hneg_tail : P.real {ω | t ≤ -(empiricalFreq S ω - μ.real S)} ≤
      Real.exp (-(K : ℝ) * t ^ 2 / (8 * v)) := by
    have heq : {ω : Fin K → X | t ≤ -(empiricalFreq S ω - μ.real S)} =
        {ω : Fin K → X | (K : ℝ) * t ≤ ∑ k : Fin K, (-f) (ω k)} := by
      ext ω; simp only [Set.mem_ofPred_eq, Pi.neg_apply]; simpa using hfreq_iff (-1) ω
    rw [heq]; exact htail_signed (-f) hf_meas.neg (fun x ↦ by simpa using hf_abs_le x)
      (by simp [integral_neg, hf_int]) (by simpa using hf_sq_int)
  have hsub : {ω : Fin K → X | t ≤ |empiricalFreq S ω - μ.real S|} ⊆
      {ω : Fin K → X | t ≤ empiricalFreq S ω - μ.real S} ∪
        {ω : Fin K → X | t ≤ -(empiricalFreq S ω - μ.real S)} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_total 0 (empiricalFreq S ω - μ.real S) with hnonneg | hnonpos
    · left; rwa [abs_of_nonneg hnonneg] at hω
    · right; rwa [abs_of_nonpos hnonpos] at hω
  calc P.real {ω | t ≤ |empiricalFreq S ω - μ.real S|}
      ≤ P.real ({ω | t ≤ empiricalFreq S ω - μ.real S} ∪
          {ω | t ≤ -(empiricalFreq S ω - μ.real S)}) := measureReal_mono hsub
    _ ≤ P.real {ω | t ≤ empiricalFreq S ω - μ.real S} +
          P.real {ω | t ≤ -(empiricalFreq S ω - μ.real S)} := measureReal_union_le _ _
    _ ≤ Real.exp (-(K : ℝ) * t ^ 2 / (8 * v)) + Real.exp (-(K : ℝ) * t ^ 2 / (8 * v)) :=
        add_le_add hpos_tail hneg_tail
    _ = 2 * Real.exp (-(K : ℝ) * t ^ 2 / (8 * v)) := by ring

private lemma exists_finset_half_sum_le_abs_sum' {ι : Type*} [Fintype ι] (a : ι → ℝ) {t : ℝ}
    (ht : t < ∑ u : ι, |a u|) : ∃ J : Finset ι, t / 2 ≤ |∑ u ∈ J, a u| := by
  classical
  let Jpos : Finset ι := Finset.univ.filter fun u ↦ 0 ≤ a u
  let Jneg : Finset ι := Finset.univ.filter fun u ↦ a u < 0
  have hsplit : ∑ u : ι, |a u| = (∑ u ∈ Jpos, a u) - ∑ u ∈ Jneg, a u := by
    have hcomp : Jneg = Finset.univ \ Jpos := by ext u; simp [Jpos, Jneg, not_le]
    rw [← Finset.sum_sdiff (Finset.subset_univ Jpos), ← hcomp,
      Finset.sum_congr rfl (fun u hu ↦ abs_of_nonneg (Finset.mem_filter.1 hu).2),
      Finset.sum_congr rfl (fun u hu ↦ abs_of_neg (Finset.mem_filter.1 hu).2),
      Finset.sum_neg_distrib]; ring
  have hle : ∑ u : ι, |a u| ≤ |∑ u ∈ Jpos, a u| + |∑ u ∈ Jneg, a u| := by
    rw [hsplit]; linarith [le_abs_self (∑ u ∈ Jpos, a u), neg_le_abs (∑ u ∈ Jneg, a u)]
  by_cases hJ : t / 2 ≤ |∑ u ∈ Jpos, a u|
  · exact ⟨Jpos, hJ⟩
  · refine ⟨Jneg, ?_⟩; push Not at hJ; linarith

/-- **Bernstein $\ell_1$ concentration for finite disjoint measurable families.**
For a probability measure $\mu$, a finite family $(S_u)_{u \in \iota}$ of pairwise disjoint
measurable sets with $\sum_{u \in \iota} \mu(S_u) \le P_{\mathrm{bound}}$, $K \ge 1$, and
$t > 0$,
$$(\mu^{\otimes K})\Bigl\{\omega : t < \sum_{u \in \iota}
  \lvert \hat{\mu}_\omega(S_u) - \mu(S_u) \rvert\Bigr\}
  \le 2 \cdot 2^{\lvert \iota \rvert}
    \exp\Bigl(-\frac{K (t / 2)^2}{8 \max(P_{\mathrm{bound}}, t / 4)}\Bigr).$$ -/
theorem measureReal_sum_abs_empiricalFreq_sub_gt_le_bernstein
    {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) [IsProbabilityMeasure μ] {S : ι → Set X}
    (hS : ∀ u, MeasurableSet (S u)) (hdisj : Pairwise (Disjoint on S))
    {P_bound : ℝ} (hP : ∑ u : ι, μ.real (S u) ≤ P_bound)
    {K : ℕ} (hK : 0 < K) {t : ℝ} (ht : 0 < t) :
    (Measure.pi fun _ : Fin K ↦ μ).real
      {ω | t < ∑ u : ι, |empiricalFreq (S u) ω - μ.real (S u)|} ≤
      2 * (2 : ℝ) ^ Fintype.card ι *
        Real.exp (-(K : ℝ) * (t / 2) ^ 2 / (8 * max P_bound (t / 4))) := by
  let P : Measure (Fin K → X) := Measure.pi fun _ : Fin K ↦ μ
  let U : Finset ι → Set X := fun J ↦ ⋃ u ∈ J, S u
  have hsub : {ω : Fin K → X | t < ∑ u : ι, |empiricalFreq (S u) ω - μ.real (S u)|} ⊆
      ⋃ J : Finset ι, {ω : Fin K → X | t / 2 ≤ |empiricalFreq (U J) ω - μ.real (U J)|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
    obtain ⟨J, hJ⟩ := exists_finset_half_sum_le_abs_sum'
      (fun u ↦ empiricalFreq (S u) ω - μ.real (S u)) hω
    have hdisjJ : (J : Set ι).PairwiseDisjoint S := fun _ _ _ _ huv ↦ hdisj huv
    refine ⟨J, ?_⟩
    rwa [empiricalFreq_biUnion_of_pairwiseDisjoint hdisjJ ω,
      measureReal_biUnion_finset hdisjJ (fun u _ ↦ hS u), ← Finset.sum_sub_distrib]
  have hsingle (J : Finset ι) :
      P.real {ω | t / 2 ≤ |empiricalFreq (U J) ω - μ.real (U J)|} ≤
        2 * Real.exp (-(K : ℝ) * (t / 2) ^ 2 / (8 * max P_bound (t / 4))) := by
    have hdisjJ : (J : Set ι).PairwiseDisjoint S := fun _ _ _ _ huv ↦ hdisj huv
    have hUJ_le : μ.real (U J) ≤ P_bound := by
      rw [measureReal_biUnion_finset hdisjJ (fun u _ ↦ hS u)]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
        (fun _ _ _ ↦ measureReal_nonneg)).trans hP
    have hmax_le : max (μ.real (U J)) ((t / 2) / 2) ≤ max P_bound (t / 4) := by
      have ht4 : (t / 2) / 2 = t / 4 := by ring
      rw [ht4]; exact max_le_max hUJ_le le_rfl
    have hdenom_pos : 0 < 8 * max (μ.real (U J)) ((t / 2) / 2) :=
      mul_pos (by norm_num) (lt_of_lt_of_le (by positivity) (le_max_right _ _))
    have hexp_le : -(K : ℝ) * (t / 2) ^ 2 / (8 * max (μ.real (U J)) ((t / 2) / 2)) ≤
        -(K : ℝ) * (t / 2) ^ 2 / (8 * max P_bound (t / 4)) := by
      have hnum : -(K : ℝ) * (t / 2) ^ 2 = -((K : ℝ) * (t / 2) ^ 2) := by ring
      rw [hnum, neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by positivity) hdenom_pos
        (mul_le_mul_of_nonneg_left hmax_le (by norm_num))
    exact (measureReal_abs_empiricalFreq_sub_ge_le_bernstein μ
      (Finset.measurableSet_biUnion J fun u _ ↦ hS u) hK (half_pos ht)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp_le) zero_le_two)
  calc P.real {ω | t < ∑ u : ι, |empiricalFreq (S u) ω - μ.real (S u)|}
      ≤ P.real (⋃ J : Finset ι, {ω | t / 2 ≤ |empiricalFreq (U J) ω - μ.real (U J)|}) :=
        measureReal_mono hsub
    _ ≤ ∑ J : Finset ι, P.real {ω | t / 2 ≤ |empiricalFreq (U J) ω - μ.real (U J)|} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Finset ι, 2 * Real.exp (-(K : ℝ) * (t / 2) ^ 2 / (8 * max P_bound (t / 4))) :=
        Finset.sum_le_sum fun J _ ↦ hsingle J
    _ = 2 * (2 : ℝ) ^ Fintype.card ι *
          Real.exp (-(K : ℝ) * (t / 2) ^ 2 / (8 * max P_bound (t / 4))) := by
        simp [Fintype.card_finset]; ring

end Bernstein

/-! ### Dyadic Annular Shells and Geometric Series Bounds -/

section DyadicShells

/-- The $n$-th dyadic annular shell in $(\mathrm{Fin}\,p \to \mathbb{R},
\lVert \cdot \rVert_\infty)$: $B_0 \coloneqq \overline{B}_\infty(0, 1)$ and
$B_n \coloneqq \overline{B}_\infty(0, 2^n) \setminus \overline{B}_\infty(0, 2^{n-1})$
for $n \ge 1$. -/
noncomputable def fgDyadicShell (p n : ℕ) : Set (Fin p → ℝ) :=
  if n = 0 then Metric.closedBall (0 : Fin p → ℝ) 1
  else Metric.closedBall (0 : Fin p → ℝ) ((2 : ℝ) ^ n) \
    Metric.closedBall (0 : Fin p → ℝ) ((2 : ℝ) ^ (n - 1))

lemma fgDyadicShell_def (p n : ℕ) :
    fgDyadicShell p n =
      if n = 0 then Metric.closedBall (0 : Fin p → ℝ) 1
      else Metric.closedBall (0 : Fin p → ℝ) ((2 : ℝ) ^ n) \
        Metric.closedBall (0 : Fin p → ℝ) ((2 : ℝ) ^ (n - 1)) :=
  rfl

@[simp]
lemma fgDyadicShell_zero (p : ℕ) :
    fgDyadicShell p 0 = Metric.closedBall (0 : Fin p → ℝ) 1 := by
  simp [fgDyadicShell]

lemma fgDyadicShell_of_ne_zero {p n : ℕ} (hn : n ≠ 0) :
    fgDyadicShell p n =
      Metric.closedBall (0 : Fin p → ℝ) ((2 : ℝ) ^ n) \
        Metric.closedBall (0 : Fin p → ℝ) ((2 : ℝ) ^ (n - 1)) := by
  simp [fgDyadicShell, hn]

/-- Every dyadic annular shell is Borel measurable. -/
lemma measurableSet_fgDyadicShell (p n : ℕ) : MeasurableSet (fgDyadicShell p n) := by
  unfold fgDyadicShell; split_ifs
  · exact measurableSet_closedBall
  · exact measurableSet_closedBall.diff measurableSet_closedBall

/-- Every point of the $n$-th dyadic shell lies in $\overline{B}_\infty(0, 2^n)$. -/
lemma fgDyadicShell_subset_closedBall (p n : ℕ) :
    fgDyadicShell p n ⊆ Metric.closedBall (0 : Fin p → ℝ) ((2 : ℝ) ^ n) := by
  unfold fgDyadicShell; split_ifs with hn
  · subst hn; simp
  · exact Set.sdiff_subset

/-- Distinct dyadic annular shells are pairwise disjoint. -/
lemma pairwise_disjoint_fgDyadicShell (p : ℕ) : Pairwise (Disjoint on fgDyadicShell p) := by
  have hlt : ∀ {m n : ℕ}, m < n → Disjoint (fgDyadicShell p m) (fgDyadicShell p n) := by
    intro m n hmn; rw [Set.disjoint_left]; intro x hxm hxn
    unfold fgDyadicShell at hxn; rw [ite_eq_right (by omega)] at hxn
    have hx_sub := fgDyadicShell_subset_closedBall p m hxm
    rw [Metric.mem_closedBall, dist_zero_right] at hx_sub
    exact hxn.2 (Metric.mem_closedBall.2 (by
      rw [dist_zero_right]; exact hx_sub.trans (pow_le_pow_right₀ one_le_two (by omega))))
  intro m n hmn; rcases lt_or_gt_of_ne hmn with h | h
  · exact hlt h
  · exact (hlt h).symm

/-- The dyadic shells $B_0, \dots, B_N$ cover $\overline{B}_\infty(0, 2^N)$. -/
lemma closedBall_subset_iUnion_fgDyadicShell (p N : ℕ) :
    Metric.closedBall (0 : Fin p → ℝ) ((2 : ℝ) ^ N) ⊆ ⋃ n : Fin (N + 1), fgDyadicShell p n.val := by
  classical
  intro x hx; rw [Metric.mem_closedBall, dist_zero_right] at hx; rw [Set.mem_iUnion]
  by_cases hx1 : ‖x‖ ≤ 1
  · exact ⟨⟨0, Nat.succ_pos N⟩, by simpa [fgDyadicShell] using hx1⟩
  · have hex : ∃ k : ℕ, ‖x‖ ≤ (2 : ℝ) ^ k := ⟨N, hx⟩
    let n : ℕ := Nat.find hex
    have hn_le : ‖x‖ ≤ (2 : ℝ) ^ n := Nat.find_spec hex
    have hn_pos : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      rw [hn0] at hn_le
      norm_num at hn_le
      exact hx1 hn_le
    refine ⟨⟨n, Nat.lt_succ_of_le (Nat.find_min' hex hx)⟩, ?_⟩
    unfold fgDyadicShell; rw [ite_eq_right hn_pos.ne']
    refine ⟨Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact hn_le), ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, not_le]
    exact lt_of_not_ge (Nat.find_min hex (by dsimp only [n]; omega))

/-- Stretched-exponential tail bound $\mu(B_n) \le A \exp(-(2^{n-1})^a)$ for every shell
$n \ge 1$. -/
lemma measureReal_fgDyadicShell_le {p : ℕ} {μ : Measure (Fin p → ℝ)} [IsFiniteMeasure μ]
    {a A : ℝ} (ha : 0 ≤ a) (hint : Integrable (fun x ↦ Real.exp (‖x‖ ^ a)) μ)
    (hA : ∫ x, Real.exp (‖x‖ ^ a) ∂μ ≤ A) {n : ℕ} (hn : 1 ≤ n) :
    μ.real (fgDyadicShell p n) ≤ A * Real.exp (-((2 : ℝ) ^ (n - 1)) ^ a) := by
  refine measureReal_le_exp_neg_rpow_of_subset ha (by positivity) hint hA
    (measurableSet_fgDyadicShell p n) fun x hx ↦ ?_
  unfold fgDyadicShell at hx; rw [ite_eq_right (by omega)] at hx
  exact (by simpa [Metric.mem_closedBall, dist_zero_right] using hx.2 :
    (2 : ℝ) ^ (n - 1) < ‖x‖).le

private lemma log_le_four_rpow_quarter {y : ℝ} (hy : 0 < y) :
    Real.log y ≤ 4 * y ^ ((1 / 4 : ℝ)) := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy (1 / 4 : ℝ))
  rw [Real.log_rpow hy] at h1; linarith

private lemma sum_rpow_two_neg_half_le (L : ℕ) :
    ∑ m ∈ Finset.range L, (2 : ℝ) ^ (-(m : ℝ) / 2) ≤ 4 := by
  let r : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  have hr_nonneg : 0 ≤ r := Real.rpow_nonneg zero_le_two _
  have hr_sq : r ^ 2 = 1 / 2 := by
    dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
  have hr_lt_one : r < 1 := by nlinarith [sq_nonneg r]
  have heq : ∑ m ∈ Finset.range L, (2 : ℝ) ^ (-(m : ℝ) / 2) = ∑ m ∈ Finset.range L, r ^ m :=
    Finset.sum_congr rfl fun m _ ↦ by
      dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; congr 1; ring
  rw [heq, geom_sum_eq hr_lt_one.ne, ← neg_div_neg_eq, neg_sub, neg_sub,
    div_le_iff₀ (sub_pos.2 hr_lt_one)]
  have hrL_nonneg : 0 ≤ r ^ L := pow_nonneg hr_nonneg L
  have hprod : (1 - r) * (1 + r) = 1 / 2 := by linarith [show (1 - r) * (1 + r) = 1 - r ^ 2 by ring]
  nlinarith

private lemma sum_rpow_two_neg_quarter_le (L : ℕ) :
    ∑ m ∈ Finset.range L, (2 : ℝ) ^ (-(m : ℝ) / 4) ≤ 8 := by
  let r : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ))
  have hr_nonneg : 0 ≤ r := Real.rpow_nonneg zero_le_two _
  have hr_four : r ^ 4 = 1 / 2 := by
    dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
  have hr_lt_one : r < 1 := by
    by_contra hge; push Not at hge; have := one_le_pow₀ (n := 4) hge; linarith
  have heq : ∑ m ∈ Finset.range L, (2 : ℝ) ^ (-(m : ℝ) / 4) = ∑ m ∈ Finset.range L, r ^ m :=
    Finset.sum_congr rfl fun m _ ↦ by
      dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; congr 1; ring
  rw [heq, geom_sum_eq hr_lt_one.ne, ← neg_div_neg_eq, neg_sub, neg_sub,
    div_le_iff₀ (sub_pos.2 hr_lt_one)]
  have hrL_nonneg : 0 ≤ r ^ L := pow_nonneg hr_nonneg L
  have hprod : (1 - r) * (1 + r + r ^ 2 + r ^ 3) = 1 / 2 := by
    linarith [show (1 - r) * (1 + r + r ^ 2 + r ^ 3) = 1 - r ^ 4 by ring]
  nlinarith [sq_nonneg r, pow_nonneg hr_nonneg 3]

/-- Geometric series bound $\sum_{m=0}^{L-1} (1 / 2)^{m + 1} \le 1$. -/
lemma sum_half_pow_succ_le (L : ℕ) :
    ∑ m ∈ Finset.range L, ((1 / 2 : ℝ) ^ (m + 1)) ≤ 1 := by
  have hgeom : ∑ m ∈ Finset.range L, ((1 / 2 : ℝ) ^ (m + 1)) =
      (1 / 2 : ℝ) * ∑ m ∈ Finset.range L, ((1 / 2 : ℝ) ^ m) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hgeom, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have hpow : 0 ≤ (1 / 2 : ℝ) ^ L := by positivity
  linarith [show (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ L - 1) / (1 / 2 - 1)) = 1 - (1 / 2 : ℝ) ^ L by ring]

/-- Telescoping bound $\sum_{n=0}^{N-1} (n + 1)^{-2} \le 2$. -/
lemma sum_inv_sq_le (N : ℕ) :
    ∑ n ∈ Finset.range N, ((n + 1 : ℝ) ^ (-2 : ℝ)) ≤ 2 := by
  cases N with
  | zero => simp
  | succ N =>
    rw [Finset.sum_range_succ', show (((0 : ℕ) : ℝ) + 1) ^ (-2 : ℝ) = 1 by norm_num]
    have htele : ∑ k ∈ Finset.range N, (((k + 1 : ℕ) : ℝ) + 1) ^ (-2 : ℝ) ≤
        ∑ k ∈ Finset.range N, (1 / ((k + 1 : ℕ) : ℝ) - 1 / (((k + 1 : ℕ) + 1 : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hk2 : (0 : ℝ) < ((k + 1 : ℕ) + 1 : ℕ) := by positivity
      have hrpow : (((k + 1 : ℕ) : ℝ) + 1) ^ (-2 : ℝ) =
          1 / (((k + 1 : ℕ) + 1 : ℕ) : ℝ) ^ 2 := by
        rw [Real.rpow_neg (by positivity), one_div]; norm_cast
      rw [hrpow, div_sub_div _ _ hk1.ne' hk2.ne',
        div_le_div_iff₀ (sq_pos_of_pos hk2) (mul_pos hk1 hk2)]
      push_cast; nlinarith
    have hsum_sub :
        ∑ k ∈ Finset.range N, (1 / ((k + 1 : ℕ) : ℝ) - 1 / (((k + 1 : ℕ) + 1 : ℕ) : ℝ)) =
          1 - 1 / ((N + 1 : ℕ) : ℝ) := by
      clear htele; induction N with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    have hnonneg : 0 ≤ 1 / ((N + 1 : ℕ) : ℝ) := by positivity
    linarith [htele.trans_eq hsum_sub]

end DyadicShells

/-! ### Scale Selection, Shell Tolerances, and Inner-Shell Concentration -/

section ShellScaleAndTolerances

private lemma two_pow_rpow_comm (n : ℕ) (x : ℝ) : ((2 : ℝ) ^ n) ^ x = ((2 : ℝ) ^ x) ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm, Real.rpow_mul zero_le_two,
    Real.rpow_natCast]

/-- Existence of a positive integer $N$ such that $(2^N)^{a - 1} \ge 2$ for $a > 1$. -/
lemma exists_nat_rpow_sub_one_ge {a : ℝ} (ha : 1 < a) :
    ∃ N : ℕ, 1 ≤ N ∧ 2 ≤ ((2 : ℝ) ^ N) ^ (a - 1) := by
  have hr : 1 < (2 : ℝ) ^ (a - 1) := Real.one_lt_rpow one_lt_two (sub_pos.2 ha)
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 : ℝ) hr
  refine ⟨max N 1, le_max_right _ _, ?_⟩
  rw [two_pow_rpow_comm]; exact hN.le.trans (pow_le_pow_right₀ hr.le (le_max_left _ _))

/-- Existence of an outer-shell threshold $n_0 \ge 1$ beyond which the doubly-exponential shell
tail bound $p_n \coloneqq A \exp(-(2^{n-1})^a)$ satisfies $p_n \le 1$ and
$p_n \cdot 2^{(p + 6) n} (n + 1)^4 \le 1$. -/
lemma exists_outer_shell_cutoff (p : ℕ) {a A : ℝ} (ha : 1 < a) (hA : 1 ≤ A) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ n : ℕ, n₀ < n →
        A * Real.exp (-((2 : ℝ) ^ (n - 1)) ^ a) ≤ 1 ∧
          A * Real.exp (-((2 : ℝ) ^ (n - 1)) ^ a) *
            (2 : ℝ) ^ ((p + 6) * n) * ((n + 1 : ℝ) ^ 4) ≤ 1 := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * ((p + 11 : ℕ) : ℝ) / a)
  let k' : ℕ := max k 1
  have hk'_pos : (0 : ℝ) < k' := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  have hak' : ((p + 11 : ℕ) : ℝ) ≤ (a / 2) * (k' : ℝ) := by
    have := (div_lt_iff₀ ha0).1 (hk.trans_le (Nat.cast_le.2 (le_max_left k 1))); linarith
  let b : ℝ := (2 : ℝ) ^ (a / 2)
  have hbk_ge : (2 : ℝ) ^ (p + 11) ≤ b ^ k' := by
    dsimp only [b]; rw [← Real.rpow_natCast ((2 : ℝ) ^ (a / 2)), ← Real.rpow_mul zero_le_two,
      ← Real.rpow_natCast (2 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two hak'
  let q_grow : ℝ := b ^ k' / (2 : ℝ) ^ (p + 10)
  have hq_gt_one : 1 < q_grow := by
    rw [one_lt_div (by positivity)]
    exact (pow_lt_pow_right₀ one_lt_two (by omega : p + 10 < p + 11)).trans_le hbk_ge
  let B_const : ℝ := 16 * A * (k' : ℝ) ^ k'
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt B_const hq_gt_one
  refine ⟨max N 2, by omega, fun n hn ↦ ?_⟩
  have hbn_le : b ^ n ≤ ((2 : ℝ) ^ (n - 1)) ^ a := by
    dsimp only [b]; rw [← Real.rpow_natCast ((2 : ℝ) ^ (a / 2)), ← Real.rpow_mul zero_le_two,
      ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul zero_le_two]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show n ≤ 2 * (n - 1) by omega)
    nlinarith
  set y : ℝ := ((2 : ℝ) ^ (n - 1)) ^ a
  have hexp_ge_pow : (y / (k' : ℝ)) ^ k' ≤ Real.exp y := by
    have h1 : y / (k' : ℝ) ≤ Real.exp (y / (k' : ℝ)) := by
      have := Real.add_one_le_exp (y / (k' : ℝ)); linarith
    exact (pow_le_pow_left₀ (by positivity) h1 k').trans_eq
      ((Real.exp_natCast_mul _ _).symm.trans (by field_simp [hk'_pos.ne']))
  have hexp_ge_bn : (b ^ k') ^ n / (k' : ℝ) ^ k' ≤ Real.exp y := by
    rw [div_pow] at hexp_ge_pow
    rw [show (b ^ k') ^ n = (b ^ n) ^ k' by rw [← pow_mul, mul_comm, pow_mul]]
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbn_le k')
      (by positivity)).trans hexp_ge_pow
  have hn_poly : (2 : ℝ) ^ ((p + 6) * n) * ((n + 1 : ℝ) ^ 4) ≤ 16 * ((2 : ℝ) ^ (p + 10)) ^ n := by
    have hn_le : (n + 1 : ℝ) ≤ 2 * (2 : ℝ) ^ n := by
      exact_mod_cast (show n + 1 ≤ 2 * 2 ^ n by have := Nat.lt_two_pow_self (n := n); omega)
    have h4 : (n + 1 : ℝ) ^ 4 ≤ 16 * ((2 : ℝ) ^ n) ^ 4 :=
      (pow_le_pow_left₀ (by positivity) hn_le 4).trans_eq (by ring)
    have hpow_eq : (2 : ℝ) ^ ((p + 6) * n) * (16 * ((2 : ℝ) ^ n) ^ 4) =
        16 * ((2 : ℝ) ^ (p + 10)) ^ n := by
      have : (2 : ℝ) ^ ((p + 6) * n) * ((2 : ℝ) ^ n) ^ 4 = ((2 : ℝ) ^ (p + 10)) ^ n := by
        rw [← pow_mul, ← pow_add, ← pow_mul]; congr 1; ring
      linarith
    exact (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq hpow_eq
  have hqn_ge : B_const ≤ q_grow ^ n := hN.le.trans (pow_le_pow_right₀ hq_gt_one.le (by omega))
  have hprod_le : A * ((2 : ℝ) ^ ((p + 6) * n) * ((n + 1 : ℝ) ^ 4)) ≤ Real.exp y := by
    calc A * ((2 : ℝ) ^ ((p + 6) * n) * ((n + 1 : ℝ) ^ 4))
        ≤ A * (16 * ((2 : ℝ) ^ (p + 10)) ^ n) := mul_le_mul_of_nonneg_left hn_poly (by positivity)
      _ = (B_const * ((2 : ℝ) ^ (p + 10)) ^ n) / (k' : ℝ) ^ k' := by
          dsimp only [B_const]; field_simp [hk'_pos.ne']
      _ ≤ (q_grow ^ n * ((2 : ℝ) ^ (p + 10)) ^ n) / (k' : ℝ) ^ k' := by gcongr
      _ = (b ^ k') ^ n / (k' : ℝ) ^ k' := by
          dsimp only [q_grow]; rw [div_pow, div_mul_cancel₀ _ (by positivity)]
      _ ≤ Real.exp y := hexp_ge_bn
  have hmain : A * Real.exp (-y) * (2 : ℝ) ^ ((p + 6) * n) * ((n + 1 : ℝ) ^ 4) ≤ 1 := by
    calc A * Real.exp (-y) * (2 : ℝ) ^ ((p + 6) * n) * ((n + 1 : ℝ) ^ 4)
        = Real.exp (-y) * (A * ((2 : ℝ) ^ ((p + 6) * n) * ((n + 1 : ℝ) ^ 4))) := by ring
      _ ≤ Real.exp (-y) * Real.exp y := mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hge1 : 1 ≤ (2 : ℝ) ^ ((p + 6) * n) * ((n + 1 : ℝ) ^ 4) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
      (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hnonneg : 0 ≤ A * Real.exp (-y) := by positivity
  exact ⟨by nlinarith, hmain⟩

/-- Existence of a dyadic truncation scale $N_\star \ge 1$ for $0 < \varepsilon \le 1$ such that
$(2^{N_\star})^a \ge 2 \log(16 A / \varepsilon)$, $(2^{N_\star})^{a - 1} \ge 2$, and
$2^{N_\star} \le C_R \varepsilon^{-1 / 4}$. -/
lemma exists_truncation_scale {a A ε : ℝ} (ha : 1 < a) (hA : 1 ≤ A)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (N₀_min : ℕ)
    (hN₀ : 1 ≤ N₀_min ∧ 2 ≤ ((2 : ℝ) ^ N₀_min) ^ (a - 1)) :
    ∃ N_star : ℕ, 1 ≤ N_star ∧ 2 * Real.log (16 * A / ε) ≤ ((2 : ℝ) ^ N_star) ^ a ∧
      2 ≤ ((2 : ℝ) ^ N_star) ^ (a - 1) ∧
      (2 : ℝ) ^ N_star ≤
        max ((2 : ℝ) ^ N₀_min) (16 * (16 * A) ^ ((1 / 4 : ℝ))) * ε ^ (-(1 / 4 : ℝ)) := by
  classical
  have hr_a : 1 < (2 : ℝ) ^ a := Real.one_lt_rpow one_lt_two (zero_lt_one.trans ha)
  have hr_a1 : 1 < (2 : ℝ) ^ (a - 1) := Real.one_lt_rpow one_lt_two (sub_pos.2 ha)
  have hex : ∃ N : ℕ, 1 ≤ N ∧ 2 * Real.log (16 * A / ε) ≤ ((2 : ℝ) ^ N) ^ a ∧
      2 ≤ ((2 : ℝ) ^ N) ^ (a - 1) := by
    obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (2 * Real.log (16 * A / ε)) hr_a
    refine ⟨max M N₀_min, le_trans hN₀.1 (le_max_right _ _), ?_, ?_⟩
    · rw [two_pow_rpow_comm]; exact hM.le.trans (pow_le_pow_right₀ hr_a.le (le_max_left _ _))
    · rw [two_pow_rpow_comm]
      exact ((two_pow_rpow_comm N₀_min (a - 1)) ▸ hN₀.2).trans
        (pow_le_pow_right₀ hr_a1.le (le_max_right _ _))
  let N_star : ℕ := Nat.find hex
  obtain ⟨hN1, hN_log, hN_sub1⟩ := Nat.find_spec hex
  let C_R : ℝ := max ((2 : ℝ) ^ N₀_min) (16 * (16 * A) ^ ((1 / 4 : ℝ)))
  have hε_neg_ge : 1 ≤ ε ^ (-(1 / 4 : ℝ)) := by
    rw [Real.rpow_neg hε0.le, one_le_inv₀ (Real.rpow_pos_of_pos hε0 _)]
    exact Real.rpow_le_one hε0.le hε1 (by norm_num)
  refine ⟨N_star, hN1, hN_log, hN_sub1, ?_⟩
  by_cases hle : N_star ≤ N₀_min
  · exact ((pow_le_pow_right₀ one_le_two hle).trans (le_max_left _ _)).trans
      (le_mul_of_one_le_right (by positivity) hε_neg_ge)
  · push Not at hle
    have hprev_ge1 : 1 ≤ N_star - 1 := by omega
    have hprev_sub1 : 2 ≤ ((2 : ℝ) ^ (N_star - 1)) ^ (a - 1) := by
      rw [two_pow_rpow_comm]
      exact ((two_pow_rpow_comm N₀_min (a - 1)) ▸ hN₀.2).trans
        (pow_le_pow_right₀ hr_a1.le (by omega))
    have hprev_not : ((2 : ℝ) ^ (N_star - 1)) ^ a < 2 * Real.log (16 * A / ε) :=
      lt_of_not_ge fun hok ↦ Nat.find_min hex (m := N_star - 1) (by dsimp only [N_star]; omega)
        ⟨hprev_ge1, hok, hprev_sub1⟩
    have hbase_ge2 : 2 ≤ (2 : ℝ) ^ (N_star - 1) := by
      simpa using (pow_le_pow_right₀ one_le_two hprev_ge1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (N_star - 1))
    have hpow_le : (2 : ℝ) ^ (N_star - 1) ≤ ((2 : ℝ) ^ (N_star - 1)) ^ a := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) ha.le
    have hlog_le : Real.log (16 * A / ε) ≤ 4 * (16 * A) ^ ((1 / 4 : ℝ)) * ε ^ (-(1 / 4 : ℝ)) := by
      have h1 := log_le_four_rpow_quarter (div_pos (by positivity : 0 < 16 * A) hε0)
      rw [Real.div_rpow (by positivity) hε0.le, div_eq_mul_inv _ (ε ^ _),
        ← Real.rpow_neg hε0.le] at h1; linarith
    have hN_eq : (2 : ℝ) ^ N_star = 2 * (2 : ℝ) ^ (N_star - 1) := by
      have : N_star = (N_star - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    calc (2 : ℝ) ^ N_star = 2 * (2 : ℝ) ^ (N_star - 1) := hN_eq
      _ ≤ 16 * (16 * A) ^ ((1 / 4 : ℝ)) * ε ^ (-(1 / 4 : ℝ)) := by linarith
      _ ≤ C_R * ε ^ (-(1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Minimal dyadic refinement depth $L \in \mathbb{N}$ such that $R / 2^L \le T$ ($T > 0$),
with either $L = 0$ or $2^L \le 2 R / T$. -/
lemma exists_dyadic_depth_bound {R T : ℝ} (hT : 0 < T) :
    ∃ L : ℕ, R / (2 : ℝ) ^ L ≤ T ∧ (L = 0 ∨ (2 : ℝ) ^ L ≤ 2 * R / T) := by
  classical
  obtain ⟨L₀, hL₀⟩ := pow_unbounded_of_one_lt (R / T) one_lt_two
  have hex : ∃ L : ℕ, R / T ≤ (2 : ℝ) ^ L := ⟨L₀, hL₀.le⟩
  let L : ℕ := Nat.find hex
  refine ⟨L, (div_le_iff₀ (by positivity)).2
    (by linarith [(div_le_iff₀ hT).1 (Nat.find_spec hex)]), ?_⟩
  cases hL : L with
  | zero => left; rfl
  | succ m =>
    right
    have hnot : ¬(R / T ≤ (2 : ℝ) ^ m) :=
      Nat.find_min hex (m := m) (by dsimp only [L] at hL; omega)
    have hm_lt : T * (2 : ℝ) ^ m < R := by linarith [(lt_div_iff₀ hT).1 (lt_of_not_ge hnot)]
    rw [pow_succ', le_div_iff₀ hT]; linarith

/-- Supremum Kantorovich–Rubinstein discrepancy between $\nu$ and $\mu$ restricted to the
$n$-th dyadic annular shell $B_n \subseteq (\mathrm{Fin}\,p \to \mathbb{R})$. -/
noncomputable def shellSupDiff {p : ℕ} (μ ν : Measure (Fin p → ℝ)) (n : ℕ) : ℝ :=
  sSup ((fun f : (Fin p → ℝ) → ℝ ↦
    |(∫ x in fgDyadicShell p n, f x ∂ν) - (∫ x in fgDyadicShell p n, f x ∂μ)|) ''
      {f | LipschitzWith 1 f ∧ f 0 = 0})

lemma shellSupDiff_def {p : ℕ} (μ ν : Measure (Fin p → ℝ)) (n : ℕ) :
    shellSupDiff μ ν n =
      sSup ((fun f : (Fin p → ℝ) → ℝ ↦
        |(∫ x in fgDyadicShell p n, f x ∂ν) - (∫ x in fgDyadicShell p n, f x ∂μ)|) ''
          {f | LipschitzWith 1 f ∧ f 0 = 0}) :=
  rfl

/-- Total $\ell_1$ empirical-frequency discrepancy on the $n$-th dyadic shell across the
$2^{p(m + 1)}$ dyadic subcubes of depth $m + 1$. -/
noncomputable def dyadicCellL1Err {p K : ℕ} (μ : Measure (Fin p → ℝ))
    (n m : ℕ) (ω : Fin K → (Fin p → ℝ)) : ℝ :=
  ∑ u : DyadicCellIdx p (m + 1),
    |empiricalFreq (fgDyadicShell p n ∩ fgDyadicCube p ((2 : ℝ) ^ n) (m + 1) u) ω -
      μ.real (fgDyadicShell p n ∩ fgDyadicCube p ((2 : ℝ) ^ n) (m + 1) u)|

lemma dyadicCellL1Err_def {p K : ℕ} (μ : Measure (Fin p → ℝ))
    (n m : ℕ) (ω : Fin K → (Fin p → ℝ)) :
    dyadicCellL1Err μ n m ω =
      ∑ u : DyadicCellIdx p (m + 1),
        |empiricalFreq (fgDyadicShell p n ∩ fgDyadicCube p ((2 : ℝ) ^ n) (m + 1) u) ω -
          μ.real (fgDyadicShell p n ∩ fgDyadicCube p ((2 : ℝ) ^ n) (m + 1) u)| :=
  rfl

/-- Multiscale telescopic bound on the shell Kantorovich–Rubinstein discrepancy `shellSupDiff` in
terms of `dyadicCellL1Err` across depths $0, \dots, L - 1$. -/
lemma shellSupDiff_le_dyadicCellL1Err {p K : ℕ} [NeZero K]
    (μ : Measure (Fin p → ℝ)) [IsProbabilityMeasure μ] (n L : ℕ) (ω : Fin K → (Fin p → ℝ)) :
    shellSupDiff μ (TauCeti.Probability.empiricalMeasureOfFintype ω) n ≤
      (∑ m ∈ Finset.range L, ((2 : ℝ) ^ n / (2 ^ (m + 1) : ℝ)) * dyadicCellL1Err μ n m ω) +
        ((2 : ℝ) ^ n / (2 ^ L : ℝ)) *
          (empiricalFreq (fgDyadicShell p n) ω + μ.real (fgDyadicShell p n)) := by
  let ν : Measure (Fin p → ℝ) :=
    (TauCeti.Probability.empiricalMeasureOfFintype ω : Measure (Fin p → ℝ))
  have hdyad := sSup_abs_setIntegral_sub_le_fgDyadicCube_sum (p := p) (R := (2 : ℝ) ^ n)
    (by positivity) L (μ := μ) (ν := ν) (measurableSet_fgDyadicShell p n)
    (fgDyadicShell_subset_closedBall p n)
  have heq_sum (m : ℕ) :
      (∑ u : DyadicCellIdx p (m + 1),
        |ν.real (fgDyadicShell p n ∩ fgDyadicCube p ((2 : ℝ) ^ n) (m + 1) u) -
          μ.real (fgDyadicShell p n ∩ fgDyadicCube p ((2 : ℝ) ^ n) (m + 1) u)|) =
        dyadicCellL1Err μ n m ω :=
    Finset.sum_congr rfl fun u _ ↦ by
      rw [measureReal_empiricalMeasureOfFintype_eq_empiricalFreq
        ((measurableSet_fgDyadicShell p n).inter (measurableSet_fgDyadicCube p _ (m + 1) u)) ω]
  simp_rw [heq_sum] at hdyad
  rwa [measureReal_empiricalMeasureOfFintype_eq_empiricalFreq (measurableSet_fgDyadicShell p n) ω]
    at hdyad

/-- Depth-zero shell discrepancy bound
`shellSupDiff μ ν n ≤ 2 ^ n * (empiricalFreq (fgDyadicShell p n) ω + μ.real (fgDyadicShell p n))`.
-/
lemma shellSupDiff_le_two_pow_mul {p K : ℕ} [NeZero K]
    (μ : Measure (Fin p → ℝ)) [IsProbabilityMeasure μ] (n : ℕ) (ω : Fin K → (Fin p → ℝ)) :
    shellSupDiff μ (TauCeti.Probability.empiricalMeasureOfFintype ω) n ≤
      (2 : ℝ) ^ n * (empiricalFreq (fgDyadicShell p n) ω + μ.real (fgDyadicShell p n)) := by
  simpa using shellSupDiff_le_dyadicCellL1Err μ n 0 ω

private lemma sum_rpow_quarter_shift_le (L : ℕ) :
    ∑ m ∈ Finset.range L, (2 : ℝ) ^ (((m + 1 : ℝ) - L) / 4) ≤ 8 := by
  cases L with
  | zero => simp
  | succ L =>
    have heq : ∑ m ∈ Finset.range (L + 1),
        (2 : ℝ) ^ (((m + 1 : ℝ) - ((L + 1 : ℕ) : ℝ)) / 4) =
        ∑ j ∈ Finset.range (L + 1), (2 : ℝ) ^ (-(j : ℝ) / 4) := by
      rw [← Finset.sum_range_reflect (fun j : ℕ ↦ (2 : ℝ) ^ (-(j : ℝ) / 4)) (L + 1)]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm' : m < L + 1 := Finset.mem_range.1 hm
      congr 1; rw [show L + 1 - 1 - m = L - m by omega, Nat.cast_sub (by omega)]; push_cast; ring
    exact heq.trans_le (sum_rpow_two_neg_quarter_le _)

/-- Dyadic level tolerance $t_{1, n, m}$ for inner shells ($n \le n_0$). -/
noncomputable def fgInnerTol (p n₀ : ℕ) (ε : ℝ) (L₁ n m : ℕ) : ℝ :=
  if p = 1 then (1 / 64 : ℝ) * ε * (2 : ℝ) ^ (-(3 : ℝ) * n / 2) * (2 : ℝ) ^ ((m + 1 : ℝ) / 2)
  else (1 / (32 * ((n₀ + 1 : ℕ) : ℝ))) * ε * (2 : ℝ) ^ ((m + 1 : ℝ) - n) *
    (2 : ℝ) ^ (((m + 1 : ℝ) - L₁) / 4)

lemma fgInnerTol_def (p n₀ : ℕ) (ε : ℝ) (L₁ n m : ℕ) :
    fgInnerTol p n₀ ε L₁ n m =
      if p = 1 then (1 / 64 : ℝ) * ε * (2 : ℝ) ^ (-(3 : ℝ) * n / 2) * (2 : ℝ) ^ ((m + 1 : ℝ) / 2)
      else (1 / (32 * ((n₀ + 1 : ℕ) : ℝ))) * ε * (2 : ℝ) ^ ((m + 1 : ℝ) - n) *
        (2 : ℝ) ^ (((m + 1 : ℝ) - L₁) / 4) :=
  rfl

@[simp]
lemma fgInnerTol_one (n₀ : ℕ) (ε : ℝ) (L₁ n m : ℕ) :
    fgInnerTol 1 n₀ ε L₁ n m =
      (1 / 64 : ℝ) * ε * (2 : ℝ) ^ (-(3 : ℝ) * n / 2) * (2 : ℝ) ^ ((m + 1 : ℝ) / 2) := by
  simp [fgInnerTol]

lemma fgInnerTol_of_ne_one {p : ℕ} (hp : p ≠ 1) (n₀ : ℕ) (ε : ℝ) (L₁ n m : ℕ) :
    fgInnerTol p n₀ ε L₁ n m =
      (1 / (32 * ((n₀ + 1 : ℕ) : ℝ))) * ε * (2 : ℝ) ^ ((m + 1 : ℝ) - n) *
        (2 : ℝ) ^ (((m + 1 : ℝ) - L₁) / 4) := by
  simp [fgInnerTol, hp]

/-- Dyadic level tolerance $t_{3, n, m}$ for intermediate outer shells ($n > n_0$). -/
noncomputable def fgMidTol (p : ℕ) (ε : ℝ) (L₃ n m : ℕ) : ℝ :=
  if p = 1 then (1 / 192 : ℝ) * ε * (2 : ℝ) ^ (-(n : ℝ)) * ((n + 1 : ℝ) ^ (-2 : ℝ)) *
    (2 : ℝ) ^ ((m + 1 : ℝ) / 2)
  else (1 / 448 : ℝ) * ε * (2 : ℝ) ^ ((m + 1 : ℝ) - n) * ((n + 1 : ℝ) ^ (-2 : ℝ)) *
    (2 : ℝ) ^ (((m + 1 : ℝ) - L₃) / 4)

lemma fgMidTol_def (p : ℕ) (ε : ℝ) (L₃ n m : ℕ) :
    fgMidTol p ε L₃ n m =
      if p = 1 then (1 / 192 : ℝ) * ε * (2 : ℝ) ^ (-(n : ℝ)) * ((n + 1 : ℝ) ^ (-2 : ℝ)) *
        (2 : ℝ) ^ ((m + 1 : ℝ) / 2)
      else (1 / 448 : ℝ) * ε * (2 : ℝ) ^ ((m + 1 : ℝ) - n) * ((n + 1 : ℝ) ^ (-2 : ℝ)) *
        (2 : ℝ) ^ (((m + 1 : ℝ) - L₃) / 4) :=
  rfl

@[simp]
lemma fgMidTol_one (ε : ℝ) (L₃ n m : ℕ) :
    fgMidTol 1 ε L₃ n m =
      (1 / 192 : ℝ) * ε * (2 : ℝ) ^ (-(n : ℝ)) * ((n + 1 : ℝ) ^ (-2 : ℝ)) *
        (2 : ℝ) ^ ((m + 1 : ℝ) / 2) := by
  simp [fgMidTol]

lemma fgMidTol_of_ne_one {p : ℕ} (hp : p ≠ 1) (ε : ℝ) (L₃ n m : ℕ) :
    fgMidTol p ε L₃ n m =
      (1 / 448 : ℝ) * ε * (2 : ℝ) ^ ((m + 1 : ℝ) - n) * ((n + 1 : ℝ) ^ (-2 : ℝ)) *
        (2 : ℝ) ^ (((m + 1 : ℝ) - L₃) / 4) := by
  simp [fgMidTol, hp]

/-- Positivity of the inner-shell tolerance `fgInnerTol` whenever $\varepsilon > 0$. -/
lemma fgInnerTol_pos {p n₀ L₁ n m : ℕ} {ε : ℝ} (hε : 0 < ε) :
    0 < fgInnerTol p n₀ ε L₁ n m := by unfold fgInnerTol; split_ifs <;> positivity

/-- Positivity of the intermediate-shell tolerance `fgMidTol` whenever $\varepsilon > 0$. -/
lemma fgMidTol_pos {p L₃ n m : ℕ} {ε : ℝ} (hε : 0 < ε) :
    0 < fgMidTol p ε L₃ n m := by unfold fgMidTol; split_ifs <;> positivity

/-- Total error budget bound $\sum_{n \le n_0} \sum_{m < L_1(n)} (2^n / 2^{m+1}) t_{1, n, m}
\le \varepsilon / 4$ across all inner shells. -/
lemma sum_fgInnerTol_le {p n₀ N_star : ℕ} {ε : ℝ} (hε0 : 0 < ε)
    (L₁ : Fin (N_star + 1) → ℕ) :
    ∑ n ∈ Finset.univ.filter (fun n : Fin (N_star + 1) ↦ n.val ≤ n₀),
      ∑ m ∈ Finset.range (L₁ n),
        ((2 : ℝ) ^ n.val / (2 ^ (m + 1) : ℝ)) * fgInnerTol p n₀ ε (L₁ n) n.val m ≤ ε / 4 := by
  by_cases hp1 : p = 1
  · have hterm (n L m : ℕ) : ((2 : ℝ) ^ n / (2 ^ (m + 1) : ℝ)) * fgInnerTol p n₀ ε L n m =
        (1 / 64 : ℝ) * ε * (2 : ℝ) ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) / 2) := by
      simp only [fgInnerTol, ite_eq_left hp1]
      rw [← Real.rpow_natCast 2 n, ← Real.rpow_natCast 2 (m + 1)]
      have h1 : (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-(3 : ℝ) * n / 2) = (2 : ℝ) ^ (-(n : ℝ) / 2) := by
        rw [← Real.rpow_add zero_lt_two]; congr 1; ring
      have h2 : ((2 : ℝ) ^ ((m + 1 : ℕ) : ℝ))⁻¹ * (2 : ℝ) ^ ((m + 1 : ℝ) / 2) =
          (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) / 2) := by
        rw [← Real.rpow_neg zero_le_two, ← Real.rpow_add zero_lt_two]; push_cast; congr 1; ring
      calc ((2 : ℝ) ^ (n : ℝ) / (2 : ℝ) ^ ((m + 1 : ℕ) : ℝ)) *
            ((1 / 64 : ℝ) * ε * (2 : ℝ) ^ (-(3 : ℝ) * n / 2) * (2 : ℝ) ^ ((m + 1 : ℝ) / 2))
          = (1 / 64 : ℝ) * ε * ((2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-(3 : ℝ) * n / 2)) *
              (((2 : ℝ) ^ ((m + 1 : ℕ) : ℝ))⁻¹ * (2 : ℝ) ^ ((m + 1 : ℝ) / 2)) := by ring
        _ = _ := by rw [h1, h2]
    have hm_sum (n : Fin (N_star + 1)) :
        ∑ m ∈ Finset.range (L₁ n),
          ((2 : ℝ) ^ n.val / (2 ^ (m + 1) : ℝ)) * fgInnerTol p n₀ ε (L₁ n) n.val m ≤
          (1 / 16 : ℝ) * ε * (2 : ℝ) ^ (-(n.val : ℝ) / 2) := by
      simp_rw [hterm, ← Finset.mul_sum]
      have hs : ∑ m ∈ Finset.range (L₁ n), (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) / 2) ≤ 4 :=
        (Finset.sum_le_sum fun m _ ↦ Real.rpow_le_rpow_of_exponent_le one_le_two
          (by push_cast; linarith)).trans (sum_rpow_two_neg_half_le _)
      exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)
    calc ∑ n ∈ Finset.univ.filter (fun n : Fin (N_star + 1) ↦ n.val ≤ n₀),
          ∑ m ∈ Finset.range (L₁ n),
            ((2 : ℝ) ^ n.val / (2 ^ (m + 1) : ℝ)) * fgInnerTol p n₀ ε (L₁ n) n.val m
        ≤ ∑ n : Fin (N_star + 1), (1 / 16 : ℝ) * ε * (2 : ℝ) ^ (-(n.val : ℝ) / 2) :=
          (Finset.sum_le_sum fun n _ ↦ hm_sum n).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by positivity)
      _ = (1 / 16 : ℝ) * ε * ∑ n ∈ Finset.range (N_star + 1), (2 : ℝ) ^ (-(n : ℝ) / 2) := by
          rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℝ) / 2))]
      _ ≤ (1 / 16 : ℝ) * ε * 4 :=
          mul_le_mul_of_nonneg_left (sum_rpow_two_neg_half_le _) (by positivity)
      _ = ε / 4 := by ring
  · let cp : ℝ := 1 / (32 * ((n₀ + 1 : ℕ) : ℝ))
    have hterm (n L m : ℕ) : ((2 : ℝ) ^ n / (2 ^ (m + 1) : ℝ)) * fgInnerTol p n₀ ε L n m =
        cp * ε * (2 : ℝ) ^ (((m + 1 : ℝ) - L) / 4) := by
      simp only [fgInnerTol, ite_eq_right hp1, cp]
      rw [← Real.rpow_natCast 2 n, ← Real.rpow_natCast 2 (m + 1)]
      have hcancel : ((2 : ℝ) ^ (n : ℝ) / (2 : ℝ) ^ ((m + 1 : ℕ) : ℝ)) *
          (2 : ℝ) ^ ((m + 1 : ℝ) - n) = 1 := by
        rw [div_eq_mul_inv, ← Real.rpow_neg zero_le_two, ← Real.rpow_add zero_lt_two,
          ← Real.rpow_add zero_lt_two,
          show (n : ℝ) + -((m + 1 : ℕ) : ℝ) + ((m + 1 : ℝ) - n) = 0 by push_cast; ring,
          Real.rpow_zero]
      calc ((2 : ℝ) ^ (n : ℝ) / (2 : ℝ) ^ ((m + 1 : ℕ) : ℝ)) *
            (1 / (32 * ((n₀ + 1 : ℕ) : ℝ)) * ε * (2 : ℝ) ^ ((m + 1 : ℝ) - n) *
              (2 : ℝ) ^ (((m + 1 : ℝ) - L) / 4))
          = 1 / (32 * ((n₀ + 1 : ℕ) : ℝ)) * ε *
              (((2 : ℝ) ^ (n : ℝ) / (2 : ℝ) ^ ((m + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ ((m + 1 : ℝ) - n)) *
              (2 : ℝ) ^ (((m + 1 : ℝ) - L) / 4) := by ring
        _ = _ := by rw [hcancel, mul_one]
    have hm_sum (n : Fin (N_star + 1)) :
        ∑ m ∈ Finset.range (L₁ n),
          ((2 : ℝ) ^ n.val / (2 ^ (m + 1) : ℝ)) * fgInnerTol p n₀ ε (L₁ n) n.val m ≤
          8 * cp * ε := by
      simp_rw [hterm, ← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (sum_rpow_quarter_shift_le _) (by positivity)).trans_eq
        (by ring)
    have hcard_le : (Finset.univ.filter (fun n : Fin (N_star + 1) ↦ n.val ≤ n₀)).card ≤ n₀ + 1 := by
      have hsub : (Finset.univ.filter (fun n : Fin (N_star + 1) ↦ n.val ≤ n₀)).image Fin.val ⊆
          Finset.range (n₀ + 1) := by
        intro x hx; rcases Finset.mem_image.1 hx with ⟨n, hn, rfl⟩
        exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hn).2)
      rw [← Finset.card_image_of_injective _ Fin.val_injective]
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
    calc ∑ n ∈ Finset.univ.filter (fun n : Fin (N_star + 1) ↦ n.val ≤ n₀),
          ∑ m ∈ Finset.range (L₁ n),
            ((2 : ℝ) ^ n.val / (2 ^ (m + 1) : ℝ)) * fgInnerTol p n₀ ε (L₁ n) n.val m
        ≤ ∑ _ ∈ Finset.univ.filter (fun n : Fin (N_star + 1) ↦ n.val ≤ n₀), 8 * cp * ε :=
          Finset.sum_le_sum fun n _ ↦ hm_sum n
      _ ≤ ((n₀ + 1 : ℕ) : ℝ) * (8 * cp * ε) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard_le) (by positivity)
      _ = ε / 4 := by
          dsimp only [cp]; have hpos : (0 : ℝ) < ((n₀ + 1 : ℕ) : ℝ) := by positivity
          field_simp [hpos.ne']; ring

/-- Total error budget bound $\sum_{n=0}^{N_\star} \sum_{m < L_3(n)} (2^n / 2^{m+1}) t_{3, n, m}
\le \varepsilon / 16$ across all intermediate outer shells. -/
lemma sum_fgMidTol_le {p N_star : ℕ} {ε : ℝ} (hε0 : 0 < ε)
    (L₃ : Fin (N_star + 1) → ℕ) :
    ∑ n : Fin (N_star + 1),
      ∑ m ∈ Finset.range (L₃ n),
        ((2 : ℝ) ^ n.val / (2 ^ (m + 1) : ℝ)) * fgMidTol p ε (L₃ n) n.val m ≤ ε / 16 := by
  by_cases hp1 : p = 1
  · have hm_sum (n : Fin (N_star + 1)) :
        ∑ m ∈ Finset.range (L₃ n),
          ((2 : ℝ) ^ n.val / (2 ^ (m + 1) : ℝ)) * fgMidTol p ε (L₃ n) n.val m ≤
          (1 / 48 : ℝ) * ε * ((n.val + 1 : ℝ) ^ (-2 : ℝ)) := by
      have hterm (m : ℕ) : ((2 : ℝ) ^ n.val / (2 ^ (m + 1) : ℝ)) * fgMidTol p ε (L₃ n) n.val m =
          (1 / 192 : ℝ) * ε * ((n.val + 1 : ℝ) ^ (-2 : ℝ)) *
            (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) / 2) := by
        simp only [fgMidTol, ite_eq_left hp1]
        rw [← Real.rpow_natCast 2 n.val, ← Real.rpow_natCast 2 (m + 1)]
        have h1 : (2 : ℝ) ^ (n.val : ℝ) * (2 : ℝ) ^ (-(n.val : ℝ)) = 1 := by
          rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero]
        have h2 : ((2 : ℝ) ^ ((m + 1 : ℕ) : ℝ))⁻¹ * (2 : ℝ) ^ ((m + 1 : ℝ) / 2) =
            (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) / 2) := by
          rw [← Real.rpow_neg zero_le_two, ← Real.rpow_add zero_lt_two]; push_cast; congr 1; ring
        calc ((2 : ℝ) ^ (n.val : ℝ) / (2 : ℝ) ^ ((m + 1 : ℕ) : ℝ)) *
              ((1 / 192 : ℝ) * ε * (2 : ℝ) ^ (-(n.val : ℝ)) *
                ((n.val + 1 : ℝ) ^ (-2 : ℝ)) * (2 : ℝ) ^ ((m + 1 : ℝ) / 2))
            = (1 / 192 : ℝ) * ε * ((n.val + 1 : ℝ) ^ (-2 : ℝ)) *
                ((2 : ℝ) ^ (n.val : ℝ) * (2 : ℝ) ^ (-(n.val : ℝ))) *
                (((2 : ℝ) ^ ((m + 1 : ℕ) : ℝ))⁻¹ * (2 : ℝ) ^ ((m + 1 : ℝ) / 2)) := by ring
          _ = _ := by rw [h1, mul_one, h2]
      simp_rw [hterm, ← Finset.mul_sum]
      have hs : ∑ m ∈ Finset.range (L₃ n), (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) / 2) ≤ 4 :=
        (Finset.sum_le_sum fun m _ ↦ Real.rpow_le_rpow_of_exponent_le one_le_two
          (by push_cast; linarith)).trans (sum_rpow_two_neg_half_le _)
      exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)
    calc ∑ n : Fin (N_star + 1),
          ∑ m ∈ Finset.range (L₃ n),
            ((2 : ℝ) ^ n.val / (2 ^ (m + 1) : ℝ)) * fgMidTol p ε (L₃ n) n.val m
        ≤ ∑ n : Fin (N_star + 1), (1 / 48 : ℝ) * ε * ((n.val + 1 : ℝ) ^ (-2 : ℝ)) :=
          Finset.sum_le_sum fun n _ ↦ hm_sum n
      _ = (1 / 48 : ℝ) * ε * ∑ n ∈ Finset.range (N_star + 1), ((n + 1 : ℝ) ^ (-2 : ℝ)) := by
          rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ((k + 1 : ℝ) ^ (-2 : ℝ)))]
      _ ≤ (1 / 48 : ℝ) * ε * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le _) (by positivity)
      _ ≤ ε / 16 := by linarith
  · have hm_sum (n : Fin (N_star + 1)) :
        ∑ m ∈ Finset.range (L₃ n),
          ((2 : ℝ) ^ n.val / (2 ^ (m + 1) : ℝ)) * fgMidTol p ε (L₃ n) n.val m ≤
          (1 / 56 : ℝ) * ε * ((n.val + 1 : ℝ) ^ (-2 : ℝ)) := by
      have hterm (m : ℕ) : ((2 : ℝ) ^ n.val / (2 ^ (m + 1) : ℝ)) * fgMidTol p ε (L₃ n) n.val m =
          (1 / 448 : ℝ) * ε * ((n.val + 1 : ℝ) ^ (-2 : ℝ)) *
            (2 : ℝ) ^ (((m + 1 : ℝ) - L₃ n) / 4) := by
        simp only [fgMidTol, ite_eq_right hp1]
        rw [← Real.rpow_natCast 2 n.val, ← Real.rpow_natCast 2 (m + 1)]
        have hcancel : ((2 : ℝ) ^ (n.val : ℝ) / (2 : ℝ) ^ ((m + 1 : ℕ) : ℝ)) *
            (2 : ℝ) ^ ((m + 1 : ℝ) - n.val) = 1 := by
          rw [div_eq_mul_inv, ← Real.rpow_neg zero_le_two, ← Real.rpow_add zero_lt_two,
            ← Real.rpow_add zero_lt_two,
            show (n.val : ℝ) + -((m + 1 : ℕ) : ℝ) + ((m + 1 : ℝ) - n.val) = 0 by push_cast; ring,
            Real.rpow_zero]
        calc ((2 : ℝ) ^ (n.val : ℝ) / (2 : ℝ) ^ ((m + 1 : ℕ) : ℝ)) *
              ((1 / 448 : ℝ) * ε * (2 : ℝ) ^ ((m + 1 : ℝ) - n.val) *
                ((n.val + 1 : ℝ) ^ (-2 : ℝ)) * (2 : ℝ) ^ (((m + 1 : ℝ) - L₃ n) / 4))
            = (1 / 448 : ℝ) * ε * ((n.val + 1 : ℝ) ^ (-2 : ℝ)) *
                (((2 : ℝ) ^ (n.val : ℝ) / (2 : ℝ) ^ ((m + 1 : ℕ) : ℝ)) *
                  (2 : ℝ) ^ ((m + 1 : ℝ) - n.val)) *
                (2 : ℝ) ^ (((m + 1 : ℝ) - L₃ n) / 4) := by ring
          _ = _ := by rw [hcancel, mul_one]
      simp_rw [hterm, ← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (sum_rpow_quarter_shift_le _) (by positivity)).trans_eq
        (by ring)
    calc ∑ n : Fin (N_star + 1),
          ∑ m ∈ Finset.range (L₃ n),
            ((2 : ℝ) ^ n.val / (2 ^ (m + 1) : ℝ)) * fgMidTol p ε (L₃ n) n.val m
        ≤ ∑ n : Fin (N_star + 1), (1 / 56 : ℝ) * ε * ((n.val + 1 : ℝ) ^ (-2 : ℝ)) :=
          Finset.sum_le_sum fun n _ ↦ hm_sum n
      _ = (1 / 56 : ℝ) * ε * ∑ n ∈ Finset.range (N_star + 1), ((n + 1 : ℝ) ^ (-2 : ℝ)) := by
          rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ((k + 1 : ℝ) ^ (-2 : ℝ)))]
      _ ≤ (1 / 56 : ℝ) * ε * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le _) (by positivity)
      _ ≤ ε / 16 := by linarith

/-- Identity $2 \cdot 2^N \exp(-E) = 2 \exp((\log 2) N - E)$. -/
lemma two_mul_two_pow_mul_exp_eq (N : ℕ) (E : ℝ) :
    2 * (2 : ℝ) ^ N * Real.exp (-E) = 2 * Real.exp ((Real.log 2) * (N : ℝ) - E) := by
  have h2 : (2 : ℝ) ^ N = Real.exp ((Real.log 2) * (N : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos zero_lt_two]
  rw [h2, mul_assoc, ← Real.exp_add, sub_eq_add_neg]

/-- Identity $\exp(-A - k \log 2) = \exp(-A) (1 / 2)^k$. -/
lemma exp_sub_mul_log_two (A : ℝ) (k : ℕ) :
    Real.exp (-A - (k : ℝ) * Real.log 2) = Real.exp (-A) * ((1 / 2 : ℝ) ^ k) := by
  rw [sub_eq_add_neg, Real.exp_add, ← neg_mul, mul_comm (-(k : ℝ)),
    ← Real.rpow_def_of_pos zero_lt_two, Real.rpow_neg zero_le_two, Real.rpow_natCast, ← inv_pow,
    one_div]

/-- **Inner-shell dyadic level concentration.**
For $p \ge 1$ ($p \ne 2$), $n \le n_0$, $0 \le m < L_1$, and $\varepsilon 2^{L_1 - n} \le 32$,
the probability that `dyadicCellL1Err μ n m ω` exceeds `fgInnerTol p n₀ ε L₁ n m` is at most
$2 \exp(-q_A K \varepsilon^{\max(p, 2)}) (1 / 2)^{m + 1}$. -/
theorem fg_inner_level_prob_le {p n₀ n L₁ K m : ℕ} (hp0 : p ≠ 0) (hp : p ≠ 2)
    (hn : n ≤ n₀) (hm : m < L₁) {ε q_A : ℝ} (hε0 : 0 < ε)
    (hL₁_ub : ε * (2 : ℝ) ^ ((L₁ : ℝ) - n) ≤ 32) (hK : 0 < K)
    (hqA : 2 * q_A ≤ if p = 1 then (1 / 32768 : ℝ) * (2 : ℝ) ^ (-(3 : ℝ) * n₀)
      else (1 / 2 : ℝ) * ((1 / (32 * ((n₀ + 1 : ℕ) : ℝ))) ^ 2 / (32 : ℝ) ^ (p - 2)) *
        (2 : ℝ) ^ (-(p : ℝ) * n₀))
    (hqAX : 2 * Real.log 2 ≤ q_A * ((K : ℝ) * ε ^ max p 2))
    (μ : Measure (Fin p → ℝ)) [IsProbabilityMeasure μ] :
    (Measure.pi fun _ : Fin K ↦ μ).real
      {ω | fgInnerTol p n₀ ε L₁ n m < dyadicCellL1Err μ n m ω} ≤
      2 * Real.exp (-q_A * ((K : ℝ) * ε ^ max p 2)) * ((1 / 2 : ℝ) ^ (m + 1)) := by
  have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero hp0
  let X : ℝ := (K : ℝ) * ε ^ max p 2
  have hX_pos : 0 < X := mul_pos (Nat.cast_pos.2 hK) (pow_pos hε0 _)
  have hqA_pos : 0 < q_A := by have : 0 < Real.log 2 := Real.log_pos one_lt_two; nlinarith
  let q_in : ℝ := if p = 1 then (1 / 32768 : ℝ) * (2 : ℝ) ^ (-(3 : ℝ) * n₀)
    else (1 / 2 : ℝ) * ((1 / (32 * ((n₀ + 1 : ℕ) : ℝ))) ^ 2 / (32 : ℝ) ^ (p - 2)) *
      (2 : ℝ) ^ (-(p : ℝ) * n₀)
  have hhoeff := measureReal_sum_abs_empiricalFreq_sub_gt_le μ
    (fun u : DyadicCellIdx p (m + 1) ↦
      (measurableSet_fgDyadicShell p n).inter
        (measurableSet_fgDyadicCube p ((2 : ℝ) ^ n) (m + 1) u))
    (fun _ _ huv ↦ (pairwise_disjoint_fgDyadicCube p ((2 : ℝ) ^ n) (m + 1) huv).mono
      Set.inter_subset_right Set.inter_subset_right)
    hK (fgInnerTol_pos (p := p) (n₀ := n₀) (L₁ := L₁) (n := n) (m := m) hε0).le
  have hquad : q_in * X * (2 : ℝ) ^ (p * (m + 1)) ≤
      2 * (K : ℝ) * (fgInnerTol p n₀ ε L₁ n m / 2) ^ 2 := by
    by_cases hp1 : p = 1
    · have hd_eq : max p 2 = 2 := by omega
      simp only [q_in, fgInnerTol, ite_eq_left hp1]; dsimp only [X]; rw [hd_eq, hp1]
      have hn_le : (2 : ℝ) ^ (-(3 : ℝ) * n₀) ≤ (2 : ℝ) ^ (-(3 : ℝ) * n) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two
          (by have : (n : ℝ) ≤ n₀ := Nat.cast_le.2 hn; linarith)
      have hsq1 : ((2 : ℝ) ^ (-(3 : ℝ) * n / 2)) ^ 2 = (2 : ℝ) ^ (-(3 : ℝ) * n) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; congr 1; ring
      have hsq2 : ((2 : ℝ) ^ ((m + 1 : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ (1 * (m + 1)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast]
        congr 1; push_cast; ring
      have hcalc : 2 * (K : ℝ) *
          ((1 / 64 : ℝ) * ε * (2 : ℝ) ^ (-(3 : ℝ) * n / 2) * (2 : ℝ) ^ ((m + 1 : ℝ) / 2) / 2) ^ 2 =
          (1 / 8192 : ℝ) * ((K : ℝ) * ε ^ 2) *
            ((2 : ℝ) ^ (-(3 : ℝ) * n / 2)) ^ 2 * ((2 : ℝ) ^ ((m + 1 : ℝ) / 2)) ^ 2 := by ring
      rw [hcalc, hsq1, hsq2]
      have hpos : 0 ≤ ((K : ℝ) * ε ^ 2) * (2 : ℝ) ^ (-(3 : ℝ) * n) * (2 : ℝ) ^ (1 * (m + 1)) := by
        positivity
      calc (1 / 32768 : ℝ) * (2 : ℝ) ^ (-(3 : ℝ) * n₀) * ((K : ℝ) * ε ^ 2) * (2 : ℝ) ^ (1 * (m + 1))
          ≤ (1 / 32768 : ℝ) * (2 : ℝ) ^ (-(3 : ℝ) * n) * ((K : ℝ) * ε ^ 2) *
              (2 : ℝ) ^ (1 * (m + 1)) := by gcongr
        _ ≤ (1 / 8192 : ℝ) * (((K : ℝ) * ε ^ 2) * (2 : ℝ) ^ (-(3 : ℝ) * n) *
              (2 : ℝ) ^ (1 * (m + 1))) := by nlinarith
        _ = _ := by ring
    · have hd_eq : max p 2 = p := by omega
      have hp3 : 3 ≤ p := by omega
      let cp : ℝ := 1 / (32 * ((n₀ + 1 : ℕ) : ℝ))
      simp only [q_in, fgInnerTol, ite_eq_right hp1]; dsimp only [X]; rw [hd_eq]
      have hbig_pow : (ε * (2 : ℝ) ^ ((L₁ : ℝ) - n)) ^ p ≤
          (32 : ℝ) ^ (p - 2) * (ε * (2 : ℝ) ^ ((L₁ : ℝ) - n)) ^ 2 := by
        rw [show (ε * (2 : ℝ) ^ ((L₁ : ℝ) - n)) ^ p =
          (ε * (2 : ℝ) ^ ((L₁ : ℝ) - n)) ^ (p - 2) * (ε * (2 : ℝ) ^ ((L₁ : ℝ) - n)) ^ 2 by
          rw [← pow_add]; congr 1; omega]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hL₁_ub (p - 2))
          (sq_nonneg _)
      have hsmall_pow : (2 : ℝ) ^ ((p : ℝ) * ((m + 1 : ℝ) - L₁)) ≤
          (2 : ℝ) ^ ((5 / 2 : ℝ) * ((m + 1 : ℝ) - L₁)) := by
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have hmL : (m + 1 : ℝ) - L₁ ≤ 0 := by
          have : ((m + 1 : ℕ) : ℝ) ≤ L₁ := Nat.cast_le.2 (Nat.succ_le_of_lt hm)
          push_cast at this; linarith
        have hp_ge : (5 / 2 : ℝ) ≤ (p : ℝ) := by
          have : (3 : ℝ) ≤ (p : ℝ) := Nat.cast_le.2 hp3
          linarith
        nlinarith
      have hprod_rpow : (ε * (2 : ℝ) ^ ((L₁ : ℝ) - n)) ^ p *
          (2 : ℝ) ^ ((p : ℝ) * ((m + 1 : ℝ) - L₁)) =
          ε ^ p * (2 : ℝ) ^ (-(p : ℝ) * n) * (2 : ℝ) ^ (p * (m + 1)) := by
        rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((L₁ : ℝ) - n)) p, ← Real.rpow_mul zero_le_two,
          mul_assoc (ε ^ p), ← Real.rpow_add zero_lt_two,
          ← Real.rpow_natCast (2 : ℝ) (p * (m + 1))]
        rw [show ((L₁ : ℝ) - n) * p + (p : ℝ) * ((m + 1 : ℝ) - L₁) =
          -(p : ℝ) * n + ((p * (m + 1) : ℕ) : ℝ) by push_cast; ring, Real.rpow_add zero_lt_two]
        ring
      have hsq_id : ((2 : ℝ) ^ ((m + 1 : ℝ) - n) * (2 : ℝ) ^ (((m + 1 : ℝ) - L₁) / 4)) ^ 2 =
          ((2 : ℝ) ^ ((L₁ : ℝ) - n)) ^ 2 * (2 : ℝ) ^ ((5 / 2 : ℝ) * ((m + 1 : ℝ) - L₁)) := by
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two,
          ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
        congr 1; ring
      have hn_le : (2 : ℝ) ^ (-(p : ℝ) * n₀) ≤ (2 : ℝ) ^ (-(p : ℝ) * n) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two
          (by have : (n : ℝ) ≤ n₀ := Nat.cast_le.2 hn; nlinarith [Nat.cast_nonneg (α := ℝ) p])
      have hkey : (ε ^ p * (2 : ℝ) ^ (-(p : ℝ) * n) * (2 : ℝ) ^ (p * (m + 1))) /
          (32 : ℝ) ^ (p - 2) ≤
          (ε * (2 : ℝ) ^ ((m + 1 : ℝ) - n) * (2 : ℝ) ^ (((m + 1 : ℝ) - L₁) / 4)) ^ 2 := by
        rw [div_le_iff₀ (by positivity), ← hprod_rpow]
        calc (ε * (2 : ℝ) ^ ((L₁ : ℝ) - n)) ^ p * (2 : ℝ) ^ ((p : ℝ) * ((m + 1 : ℝ) - L₁))
            ≤ ((32 : ℝ) ^ (p - 2) * (ε * (2 : ℝ) ^ ((L₁ : ℝ) - n)) ^ 2) *
                (2 : ℝ) ^ ((5 / 2 : ℝ) * ((m + 1 : ℝ) - L₁)) := by gcongr
          _ = ε ^ 2 * ((2 : ℝ) ^ ((m + 1 : ℝ) - n) *
                (2 : ℝ) ^ (((m + 1 : ℝ) - L₁) / 4)) ^ 2 * (32 : ℝ) ^ (p - 2) := by
              rw [hsq_id]; ring
          _ = (ε * (2 : ℝ) ^ ((m + 1 : ℝ) - n) *
                (2 : ℝ) ^ (((m + 1 : ℝ) - L₁) / 4)) ^ 2 * (32 : ℝ) ^ (p - 2) := by
              rw [mul_pow, mul_pow]; ring
      calc (1 / 2 : ℝ) * (cp ^ 2 / (32 : ℝ) ^ (p - 2)) * (2 : ℝ) ^ (-(p : ℝ) * n₀) *
            ((K : ℝ) * ε ^ p) * (2 : ℝ) ^ (p * (m + 1))
          ≤ (1 / 2 : ℝ) * (cp ^ 2 / (32 : ℝ) ^ (p - 2)) * (2 : ℝ) ^ (-(p : ℝ) * n) *
              ((K : ℝ) * ε ^ p) * (2 : ℝ) ^ (p * (m + 1)) := by gcongr
        _ = (1 / 2 : ℝ) * (K : ℝ) * cp ^ 2 *
              ((ε ^ p * (2 : ℝ) ^ (-(p : ℝ) * n) * (2 : ℝ) ^ (p * (m + 1))) /
                (32 : ℝ) ^ (p - 2)) := by ring
        _ ≤ (1 / 2 : ℝ) * (K : ℝ) * cp ^ 2 *
              (ε * (2 : ℝ) ^ ((m + 1 : ℝ) - n) *
                (2 : ℝ) ^ (((m + 1 : ℝ) - L₁) / 4)) ^ 2 := by gcongr
        _ = 2 * (K : ℝ) * (cp * ε * (2 : ℝ) ^ ((m + 1 : ℝ) - n) *
              (2 : ℝ) ^ (((m + 1 : ℝ) - L₁) / 4) / 2) ^ 2 := by ring
  have hexp_dom :
      (Real.log 2) * (2 : ℝ) ^ (p * (m + 1)) - 2 * (K : ℝ) * (fgInnerTol p n₀ ε L₁ n m / 2) ^ 2 ≤
        -q_A * X - ((m + 1 : ℕ) : ℝ) * Real.log 2 := by
    have h2pm_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (p * (m + 1)) := one_le_pow₀ (n := p * (m + 1)) one_le_two
    have h2pm_ge_m : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (p * (m + 1)) := by
      exact_mod_cast (Nat.le_mul_of_pos_left _ hp_pos).trans (Nat.lt_two_pow_self).le
    have hsplit_q : (Real.log 2 + q_A * X + Real.log 2) * (2 : ℝ) ^ (p * (m + 1)) ≤
        q_in * X * (2 : ℝ) ^ (p * (m + 1)) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have h2 : q_A * X ≤ q_A * X * (2 : ℝ) ^ (p * (m + 1)) :=
      le_mul_of_one_le_right (by positivity) h2pm_ge1
    have h3 : ((m + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log 2 * (2 : ℝ) ^ (p * (m + 1)) :=
      (mul_comm ((m + 1 : ℕ) : ℝ) (Real.log 2)).trans_le
        (mul_le_mul_of_nonneg_left h2pm_ge_m (Real.log_pos one_lt_two).le)
    linarith
  have hneg : -2 * (K : ℝ) * (fgInnerTol p n₀ ε L₁ n m / 2) ^ 2 =
      -(2 * (K : ℝ) * (fgInnerTol p n₀ ε L₁ n m / 2) ^ 2) := by ring
  have hneg2 : -q_A * X - ((m + 1 : ℕ) : ℝ) * Real.log 2 =
      -(q_A * X) - ((m + 1 : ℕ) : ℝ) * Real.log 2 := by ring
  rw [card_dyadicCellIdx, hneg, two_mul_two_pow_mul_exp_eq] at hhoeff
  push_cast at hhoeff
  refine hhoeff.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp_dom) zero_le_two).trans_eq
    ?_ )
  rw [hneg2, mul_assoc, exp_sub_mul_log_two, neg_mul]

end ShellScaleAndTolerances

end MeasureTheory
