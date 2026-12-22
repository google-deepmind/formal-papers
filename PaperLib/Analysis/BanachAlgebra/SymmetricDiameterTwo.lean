/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachAlgebra.ShilovBoundary
public import PaperLib.Analysis.Normed.DiameterTwo.Diametral

import PaperLib.Analysis.Fourier.IdempotentMeasure.ComplexRadon
import PaperLib.Topology.ContinuousMap.ExtremePoints
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Strong Boundary Urysohn Lemma, Somewhat Regularity, and the SSD2P of Uniform Algebras

This module develops the Urysohn-type peaking construction at strong boundary points of uniform
algebras, establishes somewhat regularity of the restriction of a uniform algebra to its Shilov
boundary, and proves that every infinite-dimensional uniform algebra satisfies the symmetric
strong diameter-two property (`PaperLib.NormedSpace.HasSSD2P`), strictly under standard Lean
axioms.

## Main declarations

* `FunctionAlgebra.urysohn_strongBoundary`: given a uniform algebra
  $A \subseteq C(K, \mathbb{C})$, an open set $U \subseteq K$ meeting the Choquet boundary
  $\Gamma_0(A)$, and $\varepsilon \in (0, 1)$, produces $t_0 \in U \cap \Gamma_0(A)$ and
  $f \in A$ with $f(t_0) = 1$, $\|f\| = 1$, $\|f(t)\| < \varepsilon$ (uniformly bounded below
  $\varepsilon$) on $U^c$, and $\|f(t)\| + (1 - \varepsilon)\|1 - f(t)\| \le 1$ everywhere on $K$.
* `FunctionAlgebra.restrictShilovSubmodule`, `FunctionAlgebra.restrictShilovSubmodule_def`,
  `FunctionAlgebra.mem_restrictShilovSubmodule_iff`: the restriction of $A$ to its Shilov boundary
  $\partial_S A$, viewed as a $\mathbb{C}$-subspace of $C_0(\partial_S A, \mathbb{C})$.
* `FunctionAlgebra.isSomewhatRegular_restrictShilov`: the restriction of any uniform algebra
  $A$ to its Shilov boundary is somewhat regular (`FunctionAlgebra.IsSomewhatRegular`).
* `FunctionAlgebra.hasSSD2P_of_infiniteDimensional`: every infinite-dimensional uniform algebra
  $A \subseteq C(K, \mathbb{C})$ satisfies `PaperLib.NormedSpace.HasSSD2P (RestrictScalars ℝ ℂ A)`.

## References

* Han Ju Lee, Hyung-Joon Tag, *Diameter two properties in some vector-valued function spaces*,
  arXiv:2103.04012 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped BoundedContinuousFunction ZeroAtInfty

namespace FunctionAlgebra

/-! ### 1. Binomial Series Helpers and Strong-Boundary Urysohn Lemma -/

section StrongBoundaryUrysohn

private noncomputable def binomialTailCoeff (α : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * Ring.choose α (k + 1)

private theorem binomialTailCoeff_rec (α : ℝ) (k : ℕ) :
    binomialTailCoeff α (k + 1) =
      binomialTailCoeff α k * (((k + 1 : ℝ) - α) / (k + 2 : ℝ)) := by
  have hfac : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk2 : (k + 2 : ℝ) ≠ 0 := by positivity
  have hdesc1 : ((k + 1).factorial : ℝ) * Ring.choose α (k + 1) =
      (descPochhammer ℤ (k + 1)).smeval α := by
    rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
  have hdesc2 : ((k + 2).factorial : ℝ) * Ring.choose α (k + 2) =
      (descPochhammer ℤ (k + 2)).smeval α := by
    rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
  have hstep : (k + 2 : ℝ) * Ring.choose α (k + 2) =
      Ring.choose α (k + 1) * (α - (k + 1 : ℝ)) := by
    apply mul_left_cancel₀ hfac
    have hmul : (k + 1).factorial * (k + 2) = (k + 2).factorial := by
      rw [Nat.factorial_succ (k + 1), mul_comm]
    calc ((k + 1).factorial : ℝ) * ((k + 2 : ℝ) * Ring.choose α (k + 2))
        = ((k + 2).factorial : ℝ) * Ring.choose α (k + 2) := by
          rw [← mul_assoc]; norm_cast; rw [hmul]
    _ = (descPochhammer ℤ (k + 2)).smeval α := hdesc2
    _ = ((descPochhammer ℤ (k + 1)).smeval α) * (α - (k + 1 : ℝ)) := by
          rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
            Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, pow_zero]
          simp
    _ = ((k + 1).factorial : ℝ) * (Ring.choose α (k + 1) * (α - (k + 1 : ℝ))) := by
          rw [← hdesc1, mul_assoc]
  have hchoose : Ring.choose α (k + 2) =
      Ring.choose α (k + 1) * (α - (k + 1 : ℝ)) / (k + 2 : ℝ) :=
    (eq_div_iff hk2).mpr (by rw [mul_comm]; exact hstep)
  simp only [binomialTailCoeff, pow_succ, hchoose]
  ring

private theorem binomialTailCoeff_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) :
    0 < binomialTailCoeff α k := by
  induction k with
  | zero => simp [binomialTailCoeff, hα0]
  | succ k ih =>
    rw [binomialTailCoeff_rec]
    have hk1 : (1 : ℝ) ≤ k + 1 := by exact_mod_cast Nat.succ_pos k
    exact mul_pos ih (div_pos (by linarith) (by positivity))

private theorem hasSum_binomialTail_complex_of_norm_lt_one {α : ℝ} {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ ↦ (binomialTailCoeff α k : ℂ) * z ^ (k + 1))
      (1 - (1 - z) ^ (α : ℂ)) := by
  have hball : -z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    simpa [norm_neg] using hz
  have hps := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (α : ℂ))).hasSum hball
  rw [show (1 : ℂ) + (0 + -z) = 1 - z by ring] at hps
  have hneg := ((hasSum_nat_add_iff' 1).mpr hps).neg
  have hsum1 : (∑ i ∈ Finset.range 1, binomialSeries ℂ (α : ℂ) i fun _ ↦ -z) = 1 := by
    rw [Finset.sum_range_one, binomialSeries_apply, Ring.choose_zero_right]; simp
  rw [hsum1, show -((1 - z) ^ (α : ℂ) - 1) = 1 - (1 - z) ^ (α : ℂ) by ring] at hneg
  refine hneg.congr_fun fun k ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul,
    binomialTailCoeff, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_choose]
  rw [neg_pow z (k + 1), pow_succ (-1 : ℂ) k]; ring

private theorem hasSum_binomialTail_real_of_nonneg_lt_one {α r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun k : ℕ ↦ binomialTailCoeff α k * r ^ (k + 1)) (1 - (1 - r) ^ α) := by
  have hball : -r ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    simpa [norm_neg, Real.norm_of_nonneg hr0] using hr1
  have hps := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := α)).hasSum hball
  rw [show (1 : ℝ) + (0 + -r) = 1 - r by ring] at hps
  have hneg := ((hasSum_nat_add_iff' 1).mpr hps).neg
  have hsum1 : (∑ i ∈ Finset.range 1, binomialSeries ℝ α i fun _ ↦ -r) = 1 := by
    rw [Finset.sum_range_one, binomialSeries_apply, Ring.choose_zero_right]; simp
  rw [hsum1, show -((1 - r) ^ α - 1) = 1 - (1 - r) ^ α by ring] at hneg
  refine hneg.congr_fun fun k ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul,
    binomialTailCoeff]
  rw [neg_pow r (k + 1), pow_succ (-1 : ℝ) k]; ring

private theorem finsetSum_binomialTailCoeff_le_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (s : Finset ℕ) : (∑ k ∈ s, binomialTailCoeff α k) ≤ 1 := by
  have hcont : Continuous fun r : ℝ ↦ ∑ k ∈ s, binomialTailCoeff α k * r ^ (k + 1) := by fun_prop
  have hlim : Tendsto (fun r : ℝ ↦ ∑ k ∈ s, binomialTailCoeff α k * r ^ (k + 1))
      (𝓝[<] 1) (𝓝 (∑ k ∈ s, binomialTailCoeff α k)) := by
    simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ico_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r ⟨hr0, hr1⟩
  have hhas := hasSum_binomialTail_real_of_nonneg_lt_one (α := α) hr0 hr1
  have hle : ∑ k ∈ s, binomialTailCoeff α k * r ^ (k + 1) ≤
      ∑' k : ℕ, binomialTailCoeff α k * r ^ (k + 1) :=
    hhas.summable.sum_le_tsum s fun k _ ↦
      mul_nonneg (binomialTailCoeff_pos hα0 hα1 k).le (pow_nonneg hr0 _)
  rw [hhas.tsum_eq] at hle
  linarith [Real.rpow_nonneg (sub_nonneg.mpr hr1.le) α]

private theorem summable_binomialTailCoeff {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Summable (binomialTailCoeff α) :=
  summable_of_sum_range_le (fun k ↦ (binomialTailCoeff_pos hα0 hα1 k).le)
    (fun N ↦ finsetSum_binomialTailCoeff_le_one hα0 hα1 (Finset.range N))

private theorem tsum_binomialTailCoeff {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∑' k : ℕ, binomialTailCoeff α k) = 1 := by
  have hsum : Summable (binomialTailCoeff α) := summable_binomialTailCoeff hα0 hα1
  have hle1 : (∑' k : ℕ, binomialTailCoeff α k) ≤ 1 :=
    hsum.tsum_le_of_sum_le (finsetSum_binomialTailCoeff_le_one hα0 hα1)
  have h1r : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝 0) := by
    have hcont : Continuous fun r : ℝ ↦ 1 - r := by fun_prop
    simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  have hpow : Tendsto (fun r : ℝ ↦ (1 - r) ^ α) (𝓝[<] 1) (𝓝 ((0 : ℝ) ^ α)) :=
    (Real.continuous_rpow_const hα0.le).continuousAt.tendsto.comp h1r
  rw [Real.zero_rpow hα0.ne'] at hpow
  have hrpow_tend : Tendsto (fun r : ℝ ↦ 1 - (1 - r) ^ α) (𝓝[<] 1) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hpow
  have hge1 : 1 ≤ ∑' k : ℕ, binomialTailCoeff α k := by
    refine le_of_tendsto hrpow_tend ?_
    filter_upwards [Ico_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r ⟨hr0, hr1⟩
    have hhas := hasSum_binomialTail_real_of_nonneg_lt_one (α := α) hr0 hr1
    rw [← hhas.tsum_eq]
    refine hhas.summable.tsum_le_tsum (fun k ↦ ?_) hsum
    exact mul_le_of_le_one_right (binomialTailCoeff_pos hα0 hα1 k).le (pow_le_one₀ hr0 hr1.le)
  exact le_antisymm hle1 hge1

private theorem re_lt_one_of_norm_le_one_of_ne_one {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) :
    z.re < 1 := by
  by_contra hle; push Not at hle
  have hre1 : z.re = 1 := le_antisymm ((Complex.re_le_norm z).trans hz) hle
  have hsq : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply, ← sq, ← sq] at this
    nlinarith [norm_nonneg z]
  rw [hre1] at hsq
  have him0 : z.im = 0 := by nlinarith [sq_nonneg z.im]
  exact hz1 (Complex.ext hre1 (by simp [him0]))

private theorem tsum_binomialTail_complex_of_norm_le_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (∑' k : ℕ, (binomialTailCoeff α k : ℂ) * z ^ (k + 1)) = 1 - (1 - z) ^ (α : ℂ) := by
  by_cases hz1 : z = 1
  · subst hz1
    have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0.ne'
    simp only [one_pow, mul_one, sub_self, Complex.zero_cpow hαc, sub_zero]
    have hc := Complex.ofRealCLM.map_tsum (summable_binomialTailCoeff hα0 hα1)
    change ((∑' k : ℕ, binomialTailCoeff α k : ℝ) : ℂ) =
      ∑' k : ℕ, (binomialTailCoeff α k : ℂ) at hc
    rw [← hc, tsum_binomialTailCoeff hα0 hα1, Complex.ofReal_one]
  · have hsum_coeff : Summable (binomialTailCoeff α) := summable_binomialTailCoeff hα0 hα1
    have ht_lhs : Tendsto
        (fun r : ℝ ↦ ∑' k : ℕ, (binomialTailCoeff α k : ℂ) * ((r : ℂ) * z) ^ (k + 1))
        (𝓝[<] 1) (𝓝 (∑' k : ℕ, (binomialTailCoeff α k : ℂ) * z ^ (k + 1))) := by
      refine tendsto_tsum_of_dominated_convergence hsum_coeff (fun k ↦ ?_) ?_
      · have hcont :
            Continuous fun r : ℝ ↦ (binomialTailCoeff α k : ℂ) * ((r : ℂ) * z) ^ (k + 1) := by
          fun_prop
        simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ico_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r ⟨hr0, hr1⟩ k
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (binomialTailCoeff_pos hα0 hα1 k).le,
          norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
        have hrz_le : r * ‖z‖ ≤ 1 := by
          calc r * ‖z‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hz hr0
          _ ≤ 1 := by linarith
        exact mul_le_of_le_one_right (binomialTailCoeff_pos hα0 hα1 k).le
          (pow_le_one₀ (mul_nonneg hr0 (norm_nonneg _)) hrz_le)
    have hslit : 1 - z ∈ Complex.slitPlane :=
      Or.inl (by simpa [Complex.sub_re, Complex.one_re, sub_pos] using
        re_lt_one_of_norm_le_one_of_ne_one hz hz1)
    have ht_rhs : Tendsto (fun r : ℝ ↦ 1 - (1 - (r : ℂ) * z) ^ (α : ℂ)) (𝓝[<] 1)
        (𝓝 (1 - (1 - z) ^ (α : ℂ))) := by
      have hinner : Tendsto (fun r : ℝ ↦ 1 - (r : ℂ) * z) (𝓝[<] 1) (𝓝 (1 - z)) := by
        have hcont : Continuous fun r : ℝ ↦ 1 - (r : ℂ) * z := by fun_prop
        simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
      exact tendsto_const_nhds.sub ((continuousAt_cpow_const hslit).tendsto.comp hinner)
    have hev : (fun r : ℝ ↦ ∑' k : ℕ, (binomialTailCoeff α k : ℂ) * ((r : ℂ) * z) ^ (k + 1))
        =ᶠ[𝓝[<] 1] fun r : ℝ ↦ 1 - (1 - (r : ℂ) * z) ^ (α : ℂ) := by
      filter_upwards [Ico_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r ⟨hr0, hr1⟩
      have hlt : ‖(r : ℂ) * z‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
        calc r * ‖z‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hz hr0
        _ < 1 := by simpa using hr1
      exact (hasSum_binomialTail_complex_of_norm_lt_one hlt).tsum_eq
    exact tendsto_nhds_unique ht_lhs (ht_rhs.congr' hev.symm)

private theorem exists_alpha_peak_param {ε : ℝ} (hε0 : 0 < ε) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 2 ∧
      2 * (1 - Real.cos (α * Real.pi / 2)) + (2 : ℝ) ^ α * ε * (2 - ε) ≤ 2 * ε := by
  let F : ℝ → ℝ := fun α ↦ 2 * (1 - Real.cos (α * Real.pi / 2)) + (2 : ℝ) ^ α * ε * (2 - ε)
  have hcont : Continuous F :=
    (continuous_const.mul (continuous_const.sub (Real.continuous_cos.comp
      ((continuous_id.mul continuous_const).div_const 2)))).add
      (((continuous_const.rpow continuous_id (fun _ ↦ Or.inl (by norm_num))).mul
        continuous_const).mul continuous_const)
  have hF0 : F 0 < 2 * ε := by
    simp only [F, zero_mul, zero_div, Real.cos_zero, sub_self, mul_zero, zero_add,
      Real.rpow_zero, one_mul]
    nlinarith
  have htend : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ α in 𝓝[>] (0 : ℝ), 0 < α ∧ α ≤ 1 / 2 ∧ F α < 2 * ε := by
    filter_upwards [self_mem_nhdsWithin, Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
      htend (Iio_mem_nhds hF0)] with α hα0 hαIoc hαlt
    exact ⟨hα0, hαIoc.2, hαlt⟩
  obtain ⟨α, hα0, hα_le, hα_lt⟩ := hev.exists
  exact ⟨α, hα0, hα_le, hα_lt.le⟩

/-- **Strong-boundary Urysohn peaking lemma**: for a uniform algebra
$A \subseteq C(K, \mathbb{C})$ on a compact Hausdorff space $K$, any open set $U \subseteq K$
meeting the Choquet boundary $\Gamma_0(A)$, and any $\varepsilon \in (0, 1)$, there exist
$f \in A$ and $t_0 \in U \cap \Gamma_0(A)$ satisfying $f(t_0) = 1$, $\|f\| = 1$,
$\|f(t)\| < \varepsilon$ (in fact bounded by a uniform $r < \varepsilon$) on $U^c$, and
$\|f(t)\| + (1 - \varepsilon)\|1 - f(t)\| \le 1$ for every $t \in K$. -/
theorem urysohn_strongBoundary {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {A : Subalgebra ℂ C(K, ℂ)} (hA : IsUniformAlgebra A) {U : Set K} (hU : IsOpen U)
    (hUne : (U ∩ choquetBoundary A).Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ f ∈ A, ∃ t₀ ∈ U ∩ choquetBoundary A, f t₀ = 1 ∧ ‖f‖ = 1 ∧ (∀ t ∈ Uᶜ, ‖f t‖ < ε) ∧
      (∃ r < ε, ∀ t ∈ Uᶜ, ‖f t‖ ≤ r) ∧ ∀ t : K, ‖f t‖ + (1 - ε) * ‖1 - f t‖ ≤ 1 := by
  have : CompleteSpace A := hA.completeSpace
  obtain ⟨t₀, ht₀U, ht₀_choq⟩ := hUne
  have ht₀_sb : StrongBoundaryPoint A t₀ :=
    (mem_choquetBoundary_iff_strongBoundaryPoint hA).mp ht₀_choq
  rw [strongBoundaryPoint_iff] at ht₀_sb
  obtain ⟨g, hgA, hgt₀, hgnorm, r₀, hr₀lt, hr₀⟩ := ht₀_sb U hU ht₀U
  let r₁ : ℝ := max r₀ (1 / 2)
  have hr₁_pos : 0 < r₁ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr₁_lt : r₁ < 1 := max_lt hr₀lt (by norm_num)
  have hm_tend : Tendsto (fun m : ℕ ↦ r₁ ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr₁_pos.le hr₁_lt
  obtain ⟨m, hm1, hm_lt⟩ : ∃ m : ℕ, 1 ≤ m ∧ r₁ ^ m < ε :=
    ((eventually_ge_atTop 1).and (hm_tend (Iio_mem_nhds hε0))).exists
  obtain ⟨α, hα0, hα_half, hα_ineq⟩ := exists_alpha_peak_param hε0
  have hα1 : α < 1 := hα_half.trans_lt (by norm_num)
  let gmA : A := (⟨g, hgA⟩ : A) ^ m
  have hgm_norm : ‖gmA‖ ≤ 1 := by
    calc ‖gmA‖ = ‖g ^ m‖ := rfl
    _ ≤ ‖g‖ ^ m := norm_pow_le' g hm1
    _ = 1 := by rw [hgnorm, one_pow]
  let term : ℕ → A := fun k ↦ (binomialTailCoeff α k : ℂ) • gmA ^ (k + 1)
  have hsum_term : Summable term := by
    refine Summable.of_norm_bounded (summable_binomialTailCoeff hα0 hα1) fun k ↦ ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (binomialTailCoeff_pos hα0 hα1 k).le]
    exact mul_le_of_le_one_right (binomialTailCoeff_pos hα0 hα1 k).le
      ((norm_pow_le' gmA (Nat.succ_pos k)).trans (pow_le_one₀ (norm_nonneg _) hgm_norm))
  let φA : A := ∑' k : ℕ, term k
  let φ : C(K, ℂ) := (φA : C(K, ℂ))
  have hφ_series : ∀ t : K,
      φ t = ∑' k : ℕ, (binomialTailCoeff α k : ℂ) * ((g t) ^ m) ^ (k + 1) := fun t ↦ by
    let ev : A →L[ℂ] ℂ := (ContinuousMap.evalCLM ℂ t).comp A.toSubmodule.subtypeL
    calc φ t = ev φA := rfl
    _ = ∑' k : ℕ, ev (term k) := ev.map_tsum hsum_term
    _ = ∑' k : ℕ, (binomialTailCoeff α k : ℂ) * ((g t) ^ m) ^ (k + 1) :=
          tsum_congr fun k ↦ by
            change ((binomialTailCoeff α k : ℂ) • (g ^ m) ^ (k + 1)) t = _
            simp
  have hφ_closed : ∀ t : K, φ t = 1 - (1 - (g t) ^ m) ^ (α : ℂ) := fun t ↦ by
    have hzm : ‖(g t) ^ m‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) ((g.norm_coe_le_norm t).trans hgnorm.le)
    rw [hφ_series t]
    exact tsum_binomialTail_complex_of_norm_le_one hα0 hα1 hzm
  have hφ_t₀ : φ t₀ = 1 := by
    rw [hφ_closed t₀, hgt₀, one_pow, sub_self,
      Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hα0.ne'), sub_zero]
  have hφ_bound : ∀ (t : K) (b : ℝ), 0 ≤ b → b ≤ 1 → ‖(g t) ^ m‖ ≤ b → ‖φ t‖ ≤ b := by
    intro t b hb0 hb1 hgt_pow
    have hzt_sum : Summable (fun k : ℕ ↦
        (binomialTailCoeff α k : ℂ) * ((g t) ^ m) ^ (k + 1)) := by
      refine Summable.of_norm_bounded (summable_binomialTailCoeff hα0 hα1) fun k ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (binomialTailCoeff_pos hα0 hα1 k).le,
        norm_pow]
      exact mul_le_of_le_one_right (binomialTailCoeff_pos hα0 hα1 k).le
        (pow_le_one₀ (norm_nonneg _) (hgt_pow.trans hb1))
    rw [hφ_series t]
    calc ‖∑' k : ℕ, (binomialTailCoeff α k : ℂ) * ((g t) ^ m) ^ (k + 1)‖
        ≤ ∑' k : ℕ, ‖(binomialTailCoeff α k : ℂ) * ((g t) ^ m) ^ (k + 1)‖ :=
          norm_tsum_le_tsum_norm hzt_sum.norm
    _ ≤ ∑' k : ℕ, binomialTailCoeff α k * b := by
          refine hzt_sum.norm.tsum_le_tsum (fun k ↦ ?_)
            ((summable_binomialTailCoeff hα0 hα1).mul_right _)
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (binomialTailCoeff_pos hα0 hα1 k).le, norm_pow]
          refine mul_le_mul_of_nonneg_left ?_ (binomialTailCoeff_pos hα0 hα1 k).le
          calc ‖(g t) ^ m‖ ^ (k + 1) ≤ b ^ (k + 1) :=
                pow_le_pow_left₀ (norm_nonneg _) hgt_pow (k + 1)
          _ ≤ b ^ 1 := pow_le_pow_of_le_one hb0 hb1 (Nat.succ_pos k)
          _ = b := pow_one _
    _ = (∑' k : ℕ, binomialTailCoeff α k) * b := tsum_mul_right
    _ = b := by rw [tsum_binomialTailCoeff hα0 hα1, one_mul]
  have hφ_norm : ‖φ‖ = 1 := by
    refine le_antisymm ((φ.norm_le zero_le_one).mpr fun t ↦ hφ_bound t 1 zero_le_one le_rfl ?_) ?_
    · rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) ((g.norm_coe_le_norm t).trans hgnorm.le)
    · calc (1 : ℝ) = ‖φ t₀‖ := by rw [hφ_t₀, norm_one]
      _ ≤ ‖φ‖ := φ.norm_coe_le_norm t₀
  have hφ_out : ∀ t ∈ Uᶜ, ‖φ t‖ ≤ r₁ ^ m := fun t ht ↦
    hφ_bound t (r₁ ^ m) (pow_nonneg hr₁_pos.le m) (hm_lt.le.trans hε1.le)
      (by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ((hr₀ t ht).trans (le_max_left _ _)) m)
  have hφ_ineq : ∀ t : K, ‖φ t‖ + (1 - ε) * ‖1 - φ t‖ ≤ 1 := by
    intro t
    rw [hφ_closed t]
    set z : ℂ := (g t) ^ m
    have hz_norm : ‖z‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) ((g.norm_coe_le_norm t).trans hgnorm.le)
    by_cases hz1 : z = 1
    · have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0.ne'
      rw [hz1, sub_self, Complex.zero_cpow hαc, sub_zero, sub_self, norm_one, norm_zero,
        mul_zero, add_zero]
    · let w : ℂ := 1 - z
      have hw_re : 0 < w.re := by
        simpa [w, Complex.sub_re, Complex.one_re, sub_pos] using
          re_lt_one_of_norm_le_one_of_ne_one hz_norm hz1
      have hw_norm_le : ‖w‖ ≤ 2 := by
        calc ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le 1 z
        _ ≤ 1 + 1 := by rw [norm_one]; exact add_le_add le_rfl hz_norm
        _ = 2 := by norm_num
      have hw_arg : |w.arg| < Real.pi / 2 :=
        Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re)
      have hcos_le : Real.cos (α * Real.pi / 2) ≤ Real.cos (w.arg * α) := by
        rw [← Real.cos_abs (w.arg * α)]
        refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) ?_ ?_
        · have : α * Real.pi / 2 ≤ Real.pi / 4 := by nlinarith [Real.pi_pos]
          linarith [Real.pi_pos]
        · rw [abs_mul, abs_of_pos hα0]
          calc |w.arg| * α ≤ (Real.pi / 2) * α := mul_le_mul_of_nonneg_right hw_arg.le hα0.le
          _ = α * Real.pi / 2 := by ring
      let u : ℝ := ‖w ^ (α : ℂ)‖
      have hu_eq : u = ‖w‖ ^ α := Complex.norm_cpow_real w α
      have hu_le : u ≤ (2 : ℝ) ^ α :=
        hu_eq ▸ Real.rpow_le_rpow (norm_nonneg _) hw_norm_le hα0.le
      have hcos_ge0 : 0 ≤ 1 - Real.cos (α * Real.pi / 2) := sub_nonneg.mpr (Real.cos_le_one _)
      have h2α_bound : (2 : ℝ) ^ α * (2 - ε) ≤ 2 := by nlinarith [hα_ineq]
      have h1εu_le : (1 - ε) * u ≤ 1 := by
        have hpos2ε : 0 < 2 - ε := by linarith
        have h2α_le : (2 : ℝ) ^ α ≤ 2 / (2 - ε) := (le_div_iff₀ hpos2ε).mpr h2α_bound
        calc (1 - ε) * u ≤ (1 - ε) * (2 : ℝ) ^ α := by gcongr
        _ ≤ (1 - ε) * (2 / (2 - ε)) := by gcongr
        _ ≤ 1 := by rw [mul_div_assoc', div_le_one hpos2ε]; linarith
      have hre_pow : (w ^ (α : ℂ)).re = u * Real.cos (w.arg * α) := by
        rw [Complex.cpow_ofReal_re, hu_eq]
      have hsq_lhs : ‖1 - w ^ (α : ℂ)‖ ^ 2 = 1 - 2 * u * Real.cos (w.arg * α) + u ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hnormSq_u : (w ^ (α : ℂ)).re * (w ^ (α : ℂ)).re +
            (w ^ (α : ℂ)).im * (w ^ (α : ℂ)).im = u ^ 2 := by
          rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
        linear_combination hnormSq_u - 2 * hre_pow
      have hsq_diff : (1 - (1 - ε) * u) ^ 2 - ‖1 - w ^ (α : ℂ)‖ ^ 2 =
          u * (2 * ε - 2 * (1 - Real.cos (w.arg * α)) - u * ε * (2 - ε)) := by
        rw [hsq_lhs]; ring
      have hbracket : 0 ≤ 2 * ε - 2 * (1 - Real.cos (w.arg * α)) - u * ε * (2 - ε) := by
        have hε2 : 0 < ε * (2 - ε) := mul_pos hε0 (by linarith)
        have h1 : 1 - Real.cos (w.arg * α) ≤ 1 - Real.cos (α * Real.pi / 2) := by linarith
        have h2 : u * (ε * (2 - ε)) ≤ (2 : ℝ) ^ α * (ε * (2 - ε)) :=
          mul_le_mul_of_nonneg_right hu_le hε2.le
        linarith
      have hsq_le : ‖1 - w ^ (α : ℂ)‖ ^ 2 ≤ (1 - (1 - ε) * u) ^ 2 := by
        have := mul_nonneg (norm_nonneg (w ^ (α : ℂ))) hbracket
        linarith [hsq_diff]
      have hle_rhs : ‖1 - w ^ (α : ℂ)‖ ≤ 1 - (1 - ε) * u := by
        nlinarith [sq_nonneg (‖1 - w ^ (α : ℂ)‖ - (1 - (1 - ε) * u)),
          norm_nonneg (1 - w ^ (α : ℂ)), sub_nonneg.mpr h1εu_le]
      rw [show 1 - (1 - w ^ (α : ℂ)) = w ^ (α : ℂ) by ring]
      change ‖1 - w ^ (α : ℂ)‖ + (1 - ε) * u ≤ 1
      linarith
  exact ⟨φ, φA.property, t₀, ⟨ht₀U, ht₀_choq⟩, hφ_t₀, hφ_norm,
    fun t ht ↦ (hφ_out t ht).trans_lt hm_lt, ⟨r₁ ^ m, hm_lt, hφ_out⟩, hφ_ineq⟩

end StrongBoundaryUrysohn

/-! ### 2. Somewhat Regularity on the Shilov Boundary -/

section RestrictShilov

/-- The restriction of a subalgebra $A \subseteq C(K, \mathbb{C})$ to its Shilov boundary
$\partial_S A$, viewed as a $\mathbb{C}$-subspace of $C_0(\partial_S A, \mathbb{C})$. -/
noncomputable def restrictShilovSubmodule {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) : Submodule ℂ C₀(shilovBoundary A, ℂ) :=
  have : CompactSpace (shilovBoundary A) :=
    isCompact_iff_compactSpace.mp (isClosed_shilovBoundary A).isCompact
  (restrictSubalgebra A (shilovBoundary A)).toSubmodule.map
    (ContinuousMap.liftZeroAtInftyLinearIsometryEquiv (shilovBoundary A) ℂ ℂ).toLinearMap

/-- Definitional set-comprehension characterization of `FunctionAlgebra.restrictShilovSubmodule`.
-/
theorem restrictShilovSubmodule_def {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) :
    (restrictShilovSubmodule A : Set C₀(shilovBoundary A, ℂ)) =
      { g : C₀(shilovBoundary A, ℂ) |
        g.toContinuousMap ∈ restrictSubalgebra A (shilovBoundary A) } := by
  have : CompactSpace (shilovBoundary A) :=
    isCompact_iff_compactSpace.mp (isClosed_shilovBoundary A).isCompact
  ext g
  simp only [restrictShilovSubmodule, SetLike.mem_coe, Submodule.mem_map,
    Subalgebra.mem_toSubmodule, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact hh
  · intro hg
    exact ⟨g.toContinuousMap, hg, rfl⟩

/-- Membership characterization for `FunctionAlgebra.restrictShilovSubmodule`. -/
@[simp, grind =]
theorem mem_restrictShilovSubmodule_iff {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) (g : C₀(shilovBoundary A, ℂ)) :
    g ∈ restrictShilovSubmodule A ↔
      ∃ f ∈ A, ∀ x : shilovBoundary A, f x = g x := by
  have hset := Set.ext_iff.mp (restrictShilovSubmodule_def A) g
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq, mem_restrictSubalgebra_iff] at hset
  rw [hset]
  constructor
  · rintro ⟨f, hfA, hfg⟩
    exact ⟨f, hfA, fun x ↦ ContinuousMap.congr_fun hfg x⟩
  · rintro ⟨f, hfA, hfg⟩
    exact ⟨f, hfA, ContinuousMap.ext fun x ↦ hfg x⟩

/-- For any uniform algebra $A \subseteq C(K, \mathbb{C})$ on a compact Hausdorff space $K$, the
restriction `FunctionAlgebra.restrictShilovSubmodule A` to the Shilov boundary is somewhat
regular (`FunctionAlgebra.IsSomewhatRegular`). -/
theorem isSomewhatRegular_restrictShilov {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] {A : Subalgebra ℂ C(K, ℂ)} (hA : IsUniformAlgebra A) :
    IsSomewhatRegular (restrictShilovSubmodule A) := by
  rw [isSomewhatRegular_iff]
  intro V hV ⟨⟨s, hsS⟩, hsV⟩ ε hε0 hε1
  have : Nonempty K := ⟨s⟩
  have : CompactSpace (shilovBoundary A) :=
    isCompact_iff_compactSpace.mp (isClosed_shilovBoundary A).isCompact
  obtain ⟨U, hU, hUV⟩ := isOpen_induced_iff.mp hV
  have hsU : s ∈ U := Set.mem_preimage.mp (hUV.symm ▸ hsV)
  have hs_cl : s ∈ closure (choquetBoundary A) :=
    (shilovBoundary_eq_closure_choquetBoundary hA) ▸ hsS
  obtain ⟨t₁, ht₁U, ht₁_choq⟩ := mem_closure_iff.mp hs_cl U hU hsU
  obtain ⟨f, hfA, t₀, ⟨_, ht₀_choq⟩, hft₀, hfnorm, hflt, _, _⟩ :=
    urysohn_strongBoundary hA hU ⟨t₁, ht₁U, ht₁_choq⟩ hε0 hε1
  let g : C₀(shilovBoundary A, ℂ) :=
    ContinuousMap.liftZeroAtInftyLinearIsometryEquiv (shilovBoundary A) ℂ ℂ
      (f.comp ⟨Subtype.val, continuous_subtypeVal⟩)
  have ht₀_shilov : t₀ ∈ shilovBoundary A := by
    rw [shilovBoundary_eq_closure_choquetBoundary hA]
    exact subset_closure ht₀_choq
  have hg_norm : ‖g‖ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [ZeroAtInftyContinuousMap.norm_le zero_le_one]
      intro x
      change ‖f x.val‖ ≤ 1
      exact (f.norm_coe_le_norm x.val).trans_eq hfnorm
    · calc (1 : ℝ) = ‖f t₀‖ := by rw [hft₀, norm_one]
      _ = ‖g ⟨t₀, ht₀_shilov⟩‖ := rfl
      _ ≤ ‖g‖ := ZeroAtInftyContinuousMap.norm_coe_le_norm g ⟨t₀, ht₀_shilov⟩
  refine ⟨g, (mem_restrictShilovSubmodule_iff A g).mpr ⟨f, hfA, fun _ ↦ rfl⟩, hg_norm,
    fun x hx ↦ ?_⟩
  have hxU : x.val ∈ Uᶜ := fun hxU ↦ hx (hUV ▸ hxU)
  exact (hflt x.val hxU).le

end RestrictShilov

/-! ### 3. Symmetric Strong Diameter-Two Property of Infinite-Dimensional Uniform Algebras -/

section SymmetricDiameterTwo

private theorem exists_pairwise_disjoint_open_nonempty {X : Type*} [TopologicalSpace X]
    [T2Space X] :
    ∀ (m : ℕ) (G : Set X), IsOpen G → G.Infinite →
      ∃ W : Fin m → Set X, (∀ k, IsOpen (W k) ∧ (W k).Nonempty ∧ W k ⊆ G) ∧
        Pairwise fun i j ↦ Disjoint (W i) (W j)
  | 0, _, _, _ => ⟨Fin.elim0, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩
  | m + 1, G, hG, hGinf => by
    obtain ⟨a, haG⟩ := hGinf.nonempty
    obtain ⟨b, hbG, hba⟩ := (hGinf.sdiff (Set.finite_singleton a)).nonempty
    have hab : a ≠ b := fun h ↦ hba (Set.mem_singleton_iff.mpr h.symm)
    obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := t2_separation hab
    let U' : Set X := U ∩ G
    let V' : Set X := V ∩ G
    have hU' : IsOpen U' := hU.inter hG
    have hV' : IsOpen V' := hV.inter hG
    have hsnoc_disj : ∀ {W' : Fin m → Set X} {S : Set X},
        (Pairwise fun i j ↦ Disjoint (W' i) (W' j)) →
        (∀ k, Disjoint (W' k) S) →
        Pairwise fun i j ↦
          Disjoint (Fin.snoc (α := fun _ ↦ Set X) W' S i)
            (Fin.snoc (α := fun _ ↦ Set X) W' S j) := by
      intro W' S hW' hS i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact absurd rfl hij
        | cast j =>
          simpa [Fin.snoc_last, Fin.snoc_castSucc] using (hS j).symm
      | cast i =>
        induction j using Fin.lastCases with
        | last =>
          simpa [Fin.snoc_last, Fin.snoc_castSucc] using hS i
        | cast j =>
          simpa [Fin.snoc_castSucc] using hW' fun h ↦ hij (congrArg Fin.castSucc h)
    by_cases hUinf : U'.Infinite
    · obtain ⟨W', hW'_prop, hW'_disj⟩ :=
        exists_pairwise_disjoint_open_nonempty m U' hU' hUinf
      refine ⟨Fin.snoc (α := fun _ ↦ Set X) W' V',
        Fin.lastCases (by simpa [Fin.snoc_last] using
          ⟨hV', ⟨b, hbV, hbG⟩, Set.inter_subset_right⟩)
        (fun k ↦ by
          simpa [Fin.snoc_castSucc] using
            ⟨(hW'_prop k).1, (hW'_prop k).2.1, (hW'_prop k).2.2.trans Set.inter_subset_right⟩),
        hsnoc_disj hW'_disj fun k ↦
          (hUV.mono Set.inter_subset_left Set.inter_subset_left).mono_left (hW'_prop k).2.2⟩
    · have hUfin : U'.Finite := Set.not_infinite.mp hUinf
      have hGU'_open : IsOpen (G \ U') := hG.sdiff hUfin.isClosed
      have hGU'_inf : (G \ U').Infinite := hGinf.sdiff hUfin
      obtain ⟨W', hW'_prop, hW'_disj⟩ :=
        exists_pairwise_disjoint_open_nonempty m (G \ U') hGU'_open hGU'_inf
      refine ⟨Fin.snoc (α := fun _ ↦ Set X) W' U',
        Fin.lastCases (by simpa [Fin.snoc_last] using
          ⟨hU', ⟨a, haU, haG⟩, Set.inter_subset_right⟩)
        (fun k ↦ by
          simpa [Fin.snoc_castSucc] using
            ⟨(hW'_prop k).1, (hW'_prop k).2.1, (hW'_prop k).2.2.trans Set.sdiff_subset⟩),
        hsnoc_disj hW'_disj fun k ↦
          disjoint_sdiff_self_left.mono_left (hW'_prop k).2.2⟩

/-- Every infinite-dimensional uniform algebra $A \subseteq C(K, \mathbb{C})$ on a compact
Hausdorff space $K$ satisfies the symmetric strong diameter-two property
(`PaperLib.NormedSpace.HasSSD2P`). -/
theorem hasSSD2P_of_infiniteDimensional {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] {A : Subalgebra ℂ C(K, ℂ)} (hA : IsUniformAlgebra A)
    (hinf : ¬ FiniteDimensional ℂ A) :
    PaperLib.NormedSpace.HasSSD2P (RestrictScalars ℝ ℂ A) := by
  have : Nonempty K := nonempty_of_infiniteDimensional_continuousSubalgebra A hinf
  let Γ := shilovBoundary A
  have : CompactSpace Γ := isCompact_iff_compactSpace.mp (isClosed_shilovBoundary A).isCompact
  have hB_bound : IsBoundary A Γ := isBoundary_shilovBoundary hA
  let B := restrictSubalgebra A Γ
  have hB_unif : IsUniformAlgebra B := isUniformAlgebra_restrictSubalgebra hA hB_bound
  have hB_inf : ¬ FiniteDimensional ℂ B := not_finiteDimensional_restrictSubalgebra hB_bound hinf
  have : Infinite Γ := infinite_of_infiniteDimensional_continuousSubalgebra B hB_inf
  let e_res := restrictBoundaryLinearIsometryEquiv A hB_bound
  let e : RestrictScalars ℝ ℂ A ≃ₗᵢ[ℝ] B :=
    { (RestrictScalars.addEquiv ℝ ℂ A).trans e_res.toLinearEquiv.toAddEquiv with
      map_smul' := fun r x ↦ by
        change e_res ((r : ℂ) • (RestrictScalars.addEquiv ℝ ℂ A) x) =
          (r : ℂ) • e_res ((RestrictScalars.addEquiv ℝ ℂ A) x)
        exact e_res.map_smul (r : ℂ) _
      norm_map' := fun x ↦ e_res.norm_map _ }
  rw [PaperLib.LinearIsometryEquiv.hasSSD2P_iff e]
  rw [PaperLib.NormedSpace.hasSSD2P_iff_rclike (𝕜 := ℂ)]
  intro n hn f hf α hα ε hε
  let α₀ : ℝ := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ α
  have hα₀_pos : 0 < α₀ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hα i
  have hα₀_le : ∀ i : Fin n, α₀ ≤ α i := fun i ↦ Finset.inf'_le α (Finset.mem_univ i)
  let δ : ℝ := α₀ / 4
  have hδ_pos : 0 < δ := by positivity
  let η : ℝ := min (α₀ / 10) (1 / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_le_half : η ≤ 1 / 2 := min_le_right _ _
  have hη_lt1 : η < 1 := hη_le_half.trans_lt (by norm_num)
  have hη_le_α₀ : η ≤ α₀ / 10 := min_le_left _ _
  have hf_norm : ∀ i : Fin n, ‖f i‖ = 1 := fun i ↦ by
    have hmem := hf i
    rw [Metric.mem_sphere, dist_zero_right] at hmem
    exact hmem
  choose Λ hΛ_ext hΛ_norm using fun i : Fin n ↦
    exists_extension_norm_eq B.toSubmodule (f i)
  have hΛ_eq : ∀ (i : Fin n) (v : B), Λ i (v : C(Γ, ℂ)) = f i v := fun i v ↦
    hΛ_ext i ⟨v.val, v.property⟩
  have hΛ_one : ∀ i : Fin n, ‖Λ i‖ = 1 := fun i ↦ by
    refine le_antisymm ?_ ?_
    · refine (hΛ_norm i).trans_le (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_)
      rw [one_mul]
      have hle := (f i).le_opNorm ⟨v.val, v.property⟩
      rw [hf_norm i, one_mul] at hle
      exact hle
    · rw [← hf_norm i]
      refine ContinuousLinearMap.opNorm_le_bound (f i) (norm_nonneg _) fun v ↦ ?_
      rw [← hΛ_eq i v]
      exact (Λ i).le_opNorm (v : C(Γ, ℂ))
  let _ : MeasurableSpace Γ := borel Γ
  have _ : BorelSpace Γ := ⟨rfl⟩
  let μ : Fin n → MeasureTheory.Measure Γ := fun i ↦
    MeasureTheory.ComplexRadon.totalVariationMeasure (Λ i)
  have hμ_univ : ∀ i : Fin n, (μ i).real Set.univ = 1 := fun i ↦ by
    rw [MeasureTheory.ComplexRadon.real_totalVariationMeasure_univ, hΛ_one i]
  obtain ⟨m, hm_gt⟩ := exists_nat_gt ((n : ℝ) / η)
  have hmη : (n : ℝ) < (m : ℝ) * η := (div_lt_iff₀ hη_pos).mp hm_gt
  obtain ⟨W, hW_prop, hW_disj⟩ :=
    exists_pairwise_disjoint_open_nonempty m (Set.univ : Set Γ) isOpen_univ Set.infinite_univ
  have hsum_i_le : ∀ i : Fin n, ∑ k : Fin m, (μ i).real (W k) ≤ 1 := fun i ↦ by
    have hmeas : ∀ k : Fin m, MeasurableSet (W k) := fun k ↦ (hW_prop k).1.measurableSet
    have hpwd : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint W :=
      fun j _ k _ hjk ↦ hW_disj hjk
    have hunion : (μ i) (⋃ k ∈ (Finset.univ : Finset (Fin m)), W k) = ∑ k : Fin m, μ i (W k) :=
      MeasureTheory.measure_biUnion_finset hpwd fun k _ ↦ hmeas k
    have hle_univ : ∑ k : Fin m, μ i (W k) ≤ μ i Set.univ := by
      rw [← hunion]
      exact MeasureTheory.measure_mono (Set.subset_univ _)
    have hreal_le : ∑ k : Fin m, (μ i).real (W k) ≤ (μ i).real Set.univ := by
      simp_rw [MeasureTheory.measureReal_def]
      rw [← ENNReal.toReal_sum fun k _ ↦ MeasureTheory.measure_ne_top (μ i) (W k)]
      exact ENNReal.toReal_mono (MeasureTheory.measure_ne_top (μ i) Set.univ) hle_univ
    exact hreal_le.trans_eq (hμ_univ i)
  have hsum_le : ∑ k : Fin m, ∑ i : Fin n, (μ i).real (W k) ≤ (n : ℝ) := by
    rw [Finset.sum_comm]
    calc ∑ i : Fin n, ∑ k : Fin m, (μ i).real (W k) ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ hsum_i_le i
      _ = n := by simp
  obtain ⟨k₀, hk₀_lt⟩ : ∃ k₀ : Fin m, ∑ i : Fin n, (μ i).real (W k₀) < η := by
    by_contra hnot
    push Not at hnot
    have hge : (m : ℝ) * η ≤ ∑ k : Fin m, ∑ i : Fin n, (μ i).real (W k) := by
      calc (m : ℝ) * η = ∑ _k : Fin m, η := by simp
        _ ≤ ∑ k : Fin m, ∑ i : Fin n, (μ i).real (W k) := Finset.sum_le_sum fun k _ ↦ hnot k
    linarith
  let V : Set Γ := W k₀
  have hV_open : IsOpen V := (hW_prop k₀).1
  have hV_ne : V.Nonempty := (hW_prop k₀).2.1
  have hμ_V_lt : ∀ i : Fin n, (μ i).real V < η := fun i ↦
    (Finset.single_le_sum (fun j _ ↦ MeasureTheory.measureReal_nonneg (μ := μ j) (s := V))
      (Finset.mem_univ i)).trans_lt hk₀_lt
  obtain ⟨⟨s, hsS⟩, hsV⟩ := hV_ne
  obtain ⟨U, hU, hUV⟩ := isOpen_induced_iff.mp hV_open
  have hsU : s ∈ U := Set.mem_preimage.mp (hUV.symm ▸ hsV)
  have hs_cl : s ∈ closure (choquetBoundary A) :=
    (shilovBoundary_eq_closure_choquetBoundary hA) ▸ hsS
  obtain ⟨t₁, ht₁U, ht₁_choq⟩ := mem_closure_iff.mp hs_cl U hU hsU
  obtain ⟨φ, hφA, _, _, _, hφ_norm, hφ_lt, _, hφ_ineq⟩ :=
    urysohn_strongBoundary hA hU ⟨t₁, ht₁U, ht₁_choq⟩ hη_pos hη_lt1
  let y : B := e_res ⟨φ, hφA⟩
  have hy_apply : ∀ t : Γ, (y : C(Γ, ℂ)) t = φ t.val := fun t ↦
    restrictBoundaryLinearIsometryEquiv_apply A hB_bound ⟨φ, hφA⟩ t
  have hy_norm : ‖y‖ = 1 := by
    rw [e_res.norm_map]
    exact hφ_norm
  have hy_le_one : ∀ t : Γ, ‖(y : C(Γ, ℂ)) t‖ ≤ 1 := fun t ↦
    ((y : C(Γ, ℂ)).norm_coe_le_norm t).trans_eq hy_norm
  have hy_out : ∀ t ∈ Vᶜ, ‖(y : C(Γ, ℂ)) t‖ < η := fun t ht ↦ by
    rw [hy_apply t]
    exact hφ_lt t.val fun htU ↦ ht (hUV ▸ htU)
  have hy_ineq : ∀ t : Γ, ‖(y : C(Γ, ℂ)) t‖ + (1 - η) * ‖1 - (y : C(Γ, ℂ)) t‖ ≤ 1 := fun t ↦ by
    rw [hy_apply t]
    exact hφ_ineq t.val
  have hy_mul_bound : ∀ (i : Fin n) (g : B), ‖g‖ ≤ 1 → ‖f i (y * g)‖ < 2 * η := by
    intro i g hg1
    have hnorm_le : ‖f i (y * g)‖ ≤ ∫ t, ‖((y * g : B) : C(Γ, ℂ)) t‖ ∂(μ i) := by
      rw [← hΛ_eq i (y * g)]
      exact MeasureTheory.ComplexRadon.norm_apply_le_integral_norm (Λ i) _
    let ψ : C(Γ, ℝ) := ⟨fun t ↦ ‖((y * g : B) : C(Γ, ℂ)) t‖,
      ((y * g : B) : C(Γ, ℂ)).continuous.norm⟩
    have hψ_int : MeasureTheory.Integrable ψ (μ i) :=
      ψ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hsplit : (∫ t in V, ψ t ∂(μ i)) + (∫ t in Vᶜ, ψ t ∂(μ i)) =
        ∫ t, ‖((y * g : B) : C(Γ, ℂ)) t‖ ∂(μ i) :=
      MeasureTheory.integral_add_compl hV_open.measurableSet hψ_int
    have hψ_pt : ∀ t : Γ, ψ t ≤ ‖(y : C(Γ, ℂ)) t‖ := fun t ↦ by
      change ‖(y : C(Γ, ℂ)) t * (g : C(Γ, ℂ)) t‖ ≤ ‖(y : C(Γ, ℂ)) t‖
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (((g : C(Γ, ℂ)).norm_coe_le_norm t).trans hg1)
    have hV_int : ∫ t in V, ψ t ∂(μ i) ≤ (μ i).real V := by
      have hconst_int : MeasureTheory.IntegrableOn (fun _ : Γ ↦ (1 : ℝ)) V (μ i) :=
        (MeasureTheory.integrable_const (1 : ℝ)).integrableOn
      have hle_on := MeasureTheory.setIntegral_mono_on hψ_int.integrableOn hconst_int
        hV_open.measurableSet fun t _ ↦ (hψ_pt t).trans (hy_le_one t)
      simpa [smul_eq_mul, mul_one] using hle_on
    have hVc_int : ∫ t in Vᶜ, ψ t ∂(μ i) ≤ η := by
      have hconst_int : MeasureTheory.IntegrableOn (fun _ : Γ ↦ η) Vᶜ (μ i) :=
        (MeasureTheory.integrable_const η).integrableOn
      have hle_on := MeasureTheory.setIntegral_mono_on hψ_int.integrableOn hconst_int
        hV_open.isClosed_compl.measurableSet fun t ht ↦ (hψ_pt t).trans (hy_out t ht).le
      have hreal_le : (μ i).real Vᶜ ≤ (μ i).real Set.univ :=
        MeasureTheory.measureReal_mono (Set.subset_univ _)
      rw [hμ_univ i] at hreal_le
      have hconst_eq : ∫ _t in Vᶜ, η ∂(μ i) = (μ i).real Vᶜ * η := by
        simp [smul_eq_mul]
      calc ∫ t in Vᶜ, ψ t ∂(μ i) ≤ ∫ _t in Vᶜ, η ∂(μ i) := hle_on
        _ = (μ i).real Vᶜ * η := hconst_eq
        _ ≤ 1 * η := mul_le_mul_of_nonneg_right hreal_le hη_pos.le
        _ = η := one_mul η
    have hlt1 := hμ_V_lt i
    linarith
  have hy_single_bound : ∀ i : Fin n, ‖f i y‖ < 2 * η := fun i ↦ by
    have h1 : ‖(1 : B)‖ ≤ 1 := by
      change ‖(1 : C(Γ, ℂ))‖ ≤ 1
      exact (ContinuousMap.norm_le (1 : C(Γ, ℂ)) zero_le_one).mpr fun _ ↦ by simp
    simpa [mul_one] using hy_mul_bound i 1 h1
  choose x' hx'_slice hx'_norm using fun i : Fin n ↦
    PaperLib.NormedSpace.exists_mem_slice_norm_eq_one
      (show (StrongDual.extendRCLikeₗᵢ (𝕜 := ℂ) (F := B)).symm (f i) ∈
          Metric.sphere (0 : StrongDual ℝ B) 1 by
        simpa [Metric.mem_sphere, dist_zero_right] using hf i)
      hδ_pos
  have hx'_re : ∀ i : Fin n, 1 - δ < (f i (x' i)).re := fun i ↦ by
    have hs := PaperLib.NormedSpace.slice_extendRCLike_symm (𝕜 := ℂ) (f i) δ
    have hm : x' i ∈ { u : B | ‖u‖ ≤ 1 ∧ 1 - δ < RCLike.re (f i u) } := hs ▸ hx'_slice i
    exact hm.2
  let x : Fin n → B := fun i ↦ (1 - η : ℝ) • ((1 - y) * x' i)
  have hx_diff_bound : ∀ i : Fin n, ‖f i (x i) - f i (x' i)‖ < 3 * η := fun i ↦ by
    have hdiff : x i - x' i = (-η : ℝ) • x' i - (1 - η : ℝ) • (y * x' i) := by
      apply Subtype.ext
      ext t
      simp only [x, Subalgebra.coe_sub, Subalgebra.coe_smul, Subalgebra.coe_mul,
        Subalgebra.coe_one, sub_apply, smul_apply, mul_apply, one_apply, Complex.real_smul,
        Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_neg]
      ring
    rw [← map_sub, hdiff, map_sub, (f i).map_smul_of_tower, (f i).map_smul_of_tower]
    have htri := norm_sub_le ((-η : ℝ) • f i (x' i)) ((1 - η : ℝ) • f i (y * x' i))
    rw [norm_smul, norm_smul, Real.norm_of_nonpos (neg_nonpos.mpr hη_pos.le), neg_neg,
      Real.norm_of_nonneg (sub_nonneg.mpr hη_lt1.le)] at htri
    have hfx' : ‖f i (x' i)‖ ≤ 1 := by
      simpa [hf_norm i, hx'_norm i] using (f i).le_opNorm (x' i)
    have hfyx' := hy_mul_bound i (x' i) (hx'_norm i).le
    have hη_mul1 : η * ‖f i (x' i)‖ ≤ η := mul_le_of_le_one_right hη_pos.le hfx'
    have hη_mul2 : (1 - η) * ‖f i (y * x' i)‖ < (1 - η) * (2 * η) :=
      mul_lt_mul_of_pos_left hfyx' (sub_pos.mpr hη_lt1)
    have h2η : (1 - η) * (2 * η) ≤ 2 * η :=
      mul_le_of_le_one_left (by positivity) (by linarith)
    linarith
  have hnorm_pm : ∀ (i : Fin n) (s : ℝ), |s| ≤ 1 → ‖x i + s • y‖ ≤ 1 := fun i s hs ↦ by
    change ‖((x i + s • y : B) : C(Γ, ℂ))‖ ≤ 1
    refine (ContinuousMap.norm_le _ zero_le_one).mpr fun t ↦ ?_
    simp only [x, Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_smul, Subalgebra.coe_mul,
      Subalgebra.coe_one, add_apply, sub_apply, smul_apply, mul_apply, one_apply,
      Complex.real_smul]
    have h1 := norm_add_le
      (((1 - η : ℝ) : ℂ) * ((1 - (y : C(Γ, ℂ)) t) * (x' i : C(Γ, ℂ)) t))
      ((s : ℂ) * (y : C(Γ, ℂ)) t)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hη_lt1.le),
      norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
    have hx't : ‖(x' i : C(Γ, ℂ)) t‖ ≤ 1 :=
      ((x' i : C(Γ, ℂ)).norm_coe_le_norm t).trans_eq (hx'_norm i)
    have hterm1 : (1 - η) * (‖1 - (y : C(Γ, ℂ)) t‖ * ‖(x' i : C(Γ, ℂ)) t‖) ≤
        (1 - η) * ‖1 - (y : C(Γ, ℂ)) t‖ :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) hx't)
        (sub_nonneg.mpr hη_lt1.le)
    have hterm2 : |s| * ‖(y : C(Γ, ℂ)) t‖ ≤ ‖(y : C(Γ, ℂ)) t‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hs
    linarith [hy_ineq t]
  have hnorm_x : ∀ i : Fin n, ‖x i‖ ≤ 1 := fun i ↦ by
    simpa using hnorm_pm i 0 (by norm_num)
  have hre_pm : ∀ (i : Fin n) (s : ℝ), |s| ≤ 1 → 1 - α i < (f i (x i + s • y)).re := by
    intro i s hs
    have hdiff1 : |((f i (x i)).re - (f i (x' i)).re)| ≤ ‖f i (x i) - f i (x' i)‖ := by
      rw [← Complex.sub_re]
      exact Complex.abs_re_le_norm _
    have hdiff2 : |((f i (s • y)).re)| ≤ ‖f i (s • y)‖ := Complex.abs_re_le_norm _
    have hfy_le : ‖f i (s • y)‖ < 2 * η := by
      rw [(f i).map_smul_of_tower, norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans_lt (hy_single_bound i)
    have hre_add : (f i (x i + s • y)).re = (f i (x i)).re + (f i (s • y)).re := by
      rw [map_add, Complex.add_re]
    have h1 := (abs_le.mp (hdiff1.trans (hx_diff_bound i).le)).1
    have h2 := (abs_le.mp (hdiff2.trans hfy_le.le)).1
    have hαi := hα₀_le i
    have hx'i := hx'_re i
    dsimp only [δ] at hx'i
    rw [hre_add]
    linarith [hη_le_α₀]
  refine ⟨x, fun i ↦ ⟨hnorm_x i, ?_⟩, y, mem_closedBall_zero_iff.mpr hy_norm.le,
    by rw [hy_norm]; linarith, fun i ↦ ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · simpa using hre_pm i 0 (by norm_num)
  · simpa using hnorm_pm i 1 (by norm_num)
  · simpa using hre_pm i 1 (by norm_num)
  · simpa [sub_eq_add_neg, neg_smul] using hnorm_pm i (-1) (by norm_num)
  · simpa [sub_eq_add_neg, neg_smul] using hre_pm i (-1) (by norm_num)

end SymmetricDiameterTwo

end FunctionAlgebra

end
