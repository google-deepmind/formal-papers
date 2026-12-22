/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.EmpiricalProcess.Bracketing

import PaperLib.Probability.EmpiricalProcess.ConvexULLN
import Mathlib.Analysis.PSeries

/-!
# Uniform Law of Large Numbers for Dominated Convex Random Integrands

Open-domain specialization layer delegating to `PaperLib.Probability.EmpiricalProcess.ConvexULLN`
for random integrands `F : E → Ξ → ℝ` that are convex in `x ∈ E` on an open domain `U` and
dominated by an integrable envelope `G ∈ L¹(P)`, proved unconditionally under standard Lean axioms.

## Main results

* `ProbabilityTheory.exists_convex_lipschitz_envelope`: uniform deterministic Lipschitz factor on
  compact subsets of an open domain for dominated convex random integrands.
* `ProbabilityTheory.convexOn_integral_of_convexOn`,
  `ProbabilityTheory.continuousOn_integral_of_dominated_convex`: convexity and continuity of the
  expectation functional on open domains.
* `ProbabilityTheory.bracketingNumber_image_lt_top_of_convex_dominated`,
  `ProbabilityTheory.isGlivenkoCantelliAlong_of_convex_dominated`,
  `ProbabilityTheory.isGlivenkoCantelli_of_convex_dominated`,
  `ProbabilityTheory.ae_tendsto_iSup_empirical_sub_integral_of_convex_dominated`,
  `ProbabilityTheory.ae_tendsto_iSup_empirical_sub_integral_infinitePi_of_convex_dominated`:
  finite $L^1(P)$-bracketing entropy and Shapiro's convex uniform strong law of large numbers.

## References

* A. Shapiro, *Asymptotic properties of statistical estimators in stochastic programming*,
  Ann. Statist. **17** (1989), 841–858, doi:10.1214/aos/1176347146.
* A. Shapiro, D. Dentcheva, and A. Ruszczyński, *Lectures on Stochastic Programming: Modeling and
  Theory* (2nd ed.), SIAM (2014), Theorem 7.48, doi:10.1137/1.9781611973433.
* R. T. Rockafellar, *Convex Analysis*, Princeton Univ. Press (1970),
  doi:10.1515/9781400873173.
* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes*, Springer
  (1996), doi:10.1007/978-1-4757-2545-2.
* A. Wald, *Note on the consistency of the maximum likelihood estimate*, Ann. Math. Statistics
  **20** (1949), 595–601, doi:10.1214/aoms/1177729952.
* Natasa Krejic, Natasa Krklec Jerinkic, Tijana Ostojic, *An inexact restoration-nonsmooth
  algorithm with variable accuracy for stochastic nonsmooth convex optimization problems in
  machine learning and stochastic linear complementarity problems*, arXiv:2103.13651 (2021)
  (source licensed under CC BY 4.0).

## Tags

empirical process, Glivenko-Cantelli, uniform law of large numbers, convex integrand, bracketing
-/

public section

open Filter MeasureTheory Set Topology
open scoped ProbabilityTheory

namespace ProbabilityTheory

section UniformLipschitz

/-- **Uniform Lipschitz envelope from convexity and pointwise domination**: if `U ⊆ E` is open,
`K ⊆ U` is compact, `x ↦ F x a` is convex on `U` for each `a`, and `|F x a| ≤ G a` on `U`,
then there exists `L > 0` such that `|F x a - F y a| ≤ (L * G a) * dist x y` for all
`x, y ∈ K` and `a : Ξ`. -/
theorem exists_convex_lipschitz_envelope {E Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [_hfin : FiniteDimensional ℝ E] {U K : Set E} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) {F : E → Ξ → ℝ} {G : Ξ → ℝ}
    (hconv : ∀ a : Ξ, ConvexOn ℝ U (fun x ↦ F x a))
    (hdom : ∀ x ∈ U, ∀ a : Ξ, |F x a| ≤ G a) :
    ∃ L > (0 : ℝ), ∀ x ∈ K, ∀ y ∈ K, ∀ a : Ξ,
      |F x a - F y a| ≤ (L * G a) * dist x y :=
  exists_lipschitzEnvelope_on_isCompact hU hK hKU hconv hdom

end UniformLipschitz

section ExpectationRegularity

variable {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ξ]

/-- Convexity of the integral `x ↦ ∫ a, F x a ∂P` on a convex set `U` when each `F (·, a)` is
convex on `U` and `P`-integrable at every `x ∈ U`. -/
theorem convexOn_integral_of_convexOn {P : Measure Ξ} {U : Set E} (hU : Convex ℝ U)
    {F : E → Ξ → ℝ} (hconv : ∀ a : Ξ, ConvexOn ℝ U (fun x ↦ F x a))
    (hint : ∀ x ∈ U, Integrable (fun a ↦ F x a) P) :
    ConvexOn ℝ U (fun x ↦ ∫ a, F x a ∂P) :=
  convexOn_integral hU hconv hint

/-- Continuity on an open set `U` of the expectation `x ↦ ∫ a, F x a ∂P` under convex
integrable domination. -/
theorem continuousOn_integral_of_dominated_convex [_hfin : FiniteDimensional ℝ E]
    {P : Measure Ξ} {U : Set E} (hU : IsOpen U)
    {F : E → Ξ → ℝ} {G : Ξ → ℝ} (hG_int : Integrable G P)
    (hconv : ∀ a : Ξ, ConvexOn ℝ U (fun x ↦ F x a))
    (hmeas : ∀ x ∈ U, AEMeasurable (fun a ↦ F x a) P)
    (hdom : ∀ x ∈ U, ∀ a : Ξ, |F x a| ≤ G a) :
    ContinuousOn (fun x ↦ ∫ a, F x a ∂P) U :=
  continuousOn_integral_of_convexOn_dominated hU hG_int hconv hmeas hdom

end ExpectationRegularity

section ConvexULLN

/-- Finite $L^1(P)$-bracketing entropy for `(fun x a ↦ F x a) '' K` when `F (·, a)` is convex
on an open set `U ⊇ K` (`K` compact) and dominated on `U` by `G ∈ L^1(P)`. -/
theorem bracketingNumber_image_lt_top_of_convex_dominated {E Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [_hfin : FiniteDimensional ℝ E] [MeasurableSpace Ξ]
    {P : Measure Ξ} {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {F : E → Ξ → ℝ} {G : Ξ → ℝ} (hG_int : Integrable G P)
    (hconv : ∀ a : Ξ, ConvexOn ℝ U (fun x ↦ F x a))
    (hmeas : ∀ x ∈ K, AEMeasurable (fun a ↦ F x a) P)
    (hdom : ∀ x ∈ U, ∀ a : Ξ, |F x a| ≤ G a) {ε : ℝ} (hε : 0 < ε) :
    bracketingNumber P ε ((fun x a ↦ F x a) '' K) < ⊤ :=
  bracketingNumber_image_lt_top_of_convexOn hU hK hKU hG_int hconv hmeas hdom hε

/-- **Shapiro's Convex Uniform Law of Large Numbers** along any pairwise independent sequence
`X : ℕ → Ω → Ξ` with common pushforward law `P`. -/
theorem isGlivenkoCantelliAlong_of_convex_dominated {E Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [_hfin : FiniteDimensional ℝ E] [MeasurableSpace Ξ]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ξ} {U K : Set E} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) {F : E → Ξ → ℝ} {G : Ξ → ℝ} (hG_int : Integrable G P)
    (hconv : ∀ a : Ξ, ConvexOn ℝ U (fun x ↦ F x a))
    (hmeas : ∀ x ∈ K, AEMeasurable (fun a ↦ F x a) P)
    (hdom : ∀ x ∈ U, ∀ a : Ξ, |F x a| ≤ G a)
    {μ : Measure Ω} {X : ℕ → Ω → Ξ} (hX : ∀ n, Measurable (X n))
    (hmap : ∀ n, μ.map (X n) = P) (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j) :
    IsGlivenkoCantelliAlong P ((fun x a ↦ F x a) '' K) μ X :=
  isGlivenkoCantelliAlong_of_convexOn hU hK hKU hG_int hconv hmeas hdom hX hmap hindep

/-- Canonical product-space Convex Uniform Law of Large Numbers on `P^{⊗ℕ}`. -/
theorem isGlivenkoCantelli_of_convex_dominated {E Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [_hfin : FiniteDimensional ℝ E] [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {U K : Set E} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {F : E → Ξ → ℝ} {G : Ξ → ℝ} (hG_int : Integrable G P)
    (hconv : ∀ a : Ξ, ConvexOn ℝ U (fun x ↦ F x a))
    (hmeas : ∀ x ∈ K, AEMeasurable (fun a ↦ F x a) P)
    (hdom : ∀ x ∈ U, ∀ a : Ξ, |F x a| ≤ G a) :
    IsGlivenkoCantelli P ((fun x a ↦ F x a) '' K) :=
  isGlivenkoCantelli_of_convexOn hU hK hKU hG_int hconv hmeas hdom

/-- Explicit uniform-supremum convergence of sample averages to expectations on nonempty compact
`K ⊆ U` along any pairwise independent sequence `X : ℕ → Ω → Ξ` with common law `P`. -/
theorem ae_tendsto_iSup_empirical_sub_integral_of_convex_dominated {E Ξ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [_hfin : FiniteDimensional ℝ E]
    [MeasurableSpace Ξ] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ξ} {U K : Set E}
    (hU : IsOpen U) (hK : IsCompact K) (_hKne : K.Nonempty) (hKU : K ⊆ U) {F : E → Ξ → ℝ}
    {G : Ξ → ℝ} (hG_int : Integrable G P) (hconv : ∀ a : Ξ, ConvexOn ℝ U (fun x ↦ F x a))
    (hmeas : ∀ x ∈ K, AEMeasurable (fun a ↦ F x a) P)
    (hdom : ∀ x ∈ U, ∀ a : Ξ, |F x a| ≤ G a)
    {μ : Measure Ω} {X : ℕ → Ω → Ξ} (hX : ∀ n, Measurable (X n))
    (hmap : ∀ n, μ.map (X n) = P) (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦
        sSup ((fun x : E ↦
          |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), F x (X k ω) -
            ∫ a, F x a ∂P|) '' K))
      atTop (𝓝 0) :=
  ae_tendsto_sSup_empirical_sub_integral_of_convexOn hU hK hKU hG_int hconv hmeas hdom hX hmap
    hindep

/-- Product-space explicit uniform-supremum convergence on `P^{⊗ℕ}`. -/
theorem ae_tendsto_iSup_empirical_sub_integral_infinitePi_of_convex_dominated {E Ξ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [_hfin : FiniteDimensional ℝ E]
    [MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P] {U K : Set E} (hU : IsOpen U)
    (hK : IsCompact K) (_hKne : K.Nonempty) (hKU : K ⊆ U) {F : E → Ξ → ℝ} {G : Ξ → ℝ}
    (hG_int : Integrable G P) (hconv : ∀ a : Ξ, ConvexOn ℝ U (fun x ↦ F x a))
    (hmeas : ∀ x ∈ K, AEMeasurable (fun a ↦ F x a) P)
    (hdom : ∀ x ∈ U, ∀ a : Ξ, |F x a| ≤ G a) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ P), Tendsto
      (fun n : ℕ ↦
        sSup ((fun x : E ↦
          |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), F x (ω k) -
            ∫ a, F x a ∂P|) '' K))
      atTop (𝓝 0) :=
  ae_tendsto_sSup_empirical_sub_integral_infinitePi_of_convexOn hU hK hKU hG_int hconv hmeas hdom

end ConvexULLN

section Witnesses

-- Positive `[Nontrivial]` witness for convex ULLN on `ℝ`: `F x a = |x - a|` on
-- `K = [-1, 1] ⊆ U = (-2, 2)` with `P = (1/2) δ_{-1} + (1/2) δ_1`.
example :
    let P : Measure ℝ := (1 / 2 : ENNReal) • Measure.dirac (-1) +
      (1 / 2 : ENNReal) • Measure.dirac 1
    let F : ℝ → ℝ → ℝ := fun x a ↦ |x - a|
    let K : Set ℝ := Set.Icc (-1) 1
    IsProbabilityMeasure P ∧
      (∀ ε > 0, bracketingNumber P ε ((fun x a ↦ F x a) '' K) < ⊤) ∧
      IsGlivenkoCantelli P ((fun x a ↦ F x a) '' K) ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ P), Tendsto
        (fun n : ℕ ↦ sSup ((fun x : ℝ ↦
          |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), F x (ω k) -
            ∫ a, F x a ∂P|) '' K)) atTop (𝓝 0) := by
  intro P F K
  let U : Set ℝ := Set.Ioo (-2) 2
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two
  let G : ℝ → ℝ := fun a ↦ 2 + |a|
  have hG_int : Integrable G P := by
    refine Integrable.add_measure ?_ ?_
    · exact (integrable_dirac eNorm_lt_top).smul_measure (by norm_num)
    · exact (integrable_dirac eNorm_lt_top).smul_measure (by norm_num)
  have hconv : ∀ a : ℝ, ConvexOn ℝ U (fun x ↦ F x a) := fun a ↦ by
    refine ⟨convex_Ioo (-2) 2, fun x _ y _ s t hs ht hst ↦ ?_⟩
    simp only [F, smul_eq_mul]
    have hlin : s * x + t * y - a = s * (x - a) + t * (y - a) := by
      have : a = (s + t) * a := by rw [hst, one_mul]
      linarith
    rw [hlin]
    calc |s * (x - a) + t * (y - a)|
        ≤ |s * (x - a)| + |t * (y - a)| := abs_add_le _ _
      _ = s * |x - a| + t * |y - a| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
  have hmeas : ∀ x ∈ K, AEMeasurable (fun a ↦ F x a) P := fun x _ ↦
    (continuous_const.sub continuous_id).abs.measurable.aemeasurable
  have hdom : ∀ x ∈ U, ∀ a : ℝ, |F x a| ≤ G a := fun x hx a ↦ by
    simp only [F, G, abs_abs]
    have hxabs : |x| ≤ 2 := abs_le.2 ⟨hx.1.le, hx.2.le⟩
    exact (abs_sub x a).trans (add_le_add_left hxabs _)
  have hKne : K.Nonempty := ⟨0, by simp [K]⟩
  have hKU : K ⊆ U := Set.Icc_subset_Ioo (by norm_num) (by norm_num)
  refine ⟨hP_prob,
    fun ε hε ↦ bracketingNumber_image_lt_top_of_convex_dominated isOpen_Ioo isCompact_Icc hKU
      hG_int hconv hmeas hdom hε,
    isGlivenkoCantelli_of_convex_dominated isOpen_Ioo isCompact_Icc hKU hG_int hconv hmeas hdom,
    ae_tendsto_iSup_empirical_sub_integral_infinitePi_of_convex_dominated
      isOpen_Ioo isCompact_Icc hKne hKU hG_int hconv hmeas hdom⟩

private theorem tsum_ofReal_nat_succ_inv_eq_top :
    ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1)⁻¹) = ⊤ := by
  have hnot : ¬ Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) := by
    intro hsum
    have hnat : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
      rw [← summable_nat_add_iff 1]
      simpa [Nat.cast_add, Nat.cast_one] using hsum
    exact Real.not_summable_natCast_inv hnat
  by_contra hne
  have hbd : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹ ≤
      (∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1)⁻¹)).toReal := fun N ↦ by
    have hto : ENNReal.ofReal (∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹) ≤
        ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1)⁻¹) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ by positivity)]
      exact sum_le_tsum (Finset.range N)
    exact (ENNReal.ofReal_le_iff_le_toReal hne).1 hto
  exact hnot (summable_of_sum_range_le (fun _ ↦ by positivity) hbd)

-- Sharpness witness showing integrable domination cannot be dropped:
-- `F x n = (1 + x ^ 2) * (n + 1)` under the normalized `1 / (n + 1)^2` law `P` on `ℕ`.
example :
    let w : ℕ → ENNReal := fun n ↦ ENNReal.ofReal (((n : ℝ) + 1) ^ 2)⁻¹
    let Z : ENNReal := ∑' n : ℕ, w n
    let P : Measure ℕ := Measure.sum fun n : ℕ ↦ (w n / Z) • Measure.dirac n
    let F : ℝ → ℕ → ℝ := fun x n ↦ (1 + x ^ 2) * ((n : ℝ) + 1)
    IsProbabilityMeasure P ∧
      (∀ n : ℕ, ConvexOn ℝ Set.univ (fun x ↦ F x n)) ∧
      ¬ Integrable (fun n : ℕ ↦ F 0 n) P := by
  intro w Z P F
  have hw_summable : Summable (fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹) := by
    have h := (Real.summable_nat_rpow_inv.2 (by norm_num : (1 : ℝ) < 2)).comp_injective
      Nat.succ_injective
    exact h.congr fun n ↦ by simp [Nat.cast_succ]
  have hZ_ne_top : Z ≠ ⊤ := by
    dsimp [Z, w]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hw_summable]
    exact ENNReal.ofReal_ne_top
  have hZ_pos : 0 < Z := by
    have h0 : 0 < w 0 := by simp [w]
    exact lt_of_lt_of_le h0 (le_tsum w 0)
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one, div_eq_mul_inv,
      ENNReal.tsum_mul_right]
    exact ENNReal.mul_inv_cancel hZ_pos.ne' hZ_ne_top
  refine ⟨hP_prob, fun n ↦ ?_, fun hint ↦ ?_⟩
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hsq := (even_two.convexOn_pow (𝕜 := ℝ)).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [F, smul_eq_mul] at hsq ⊢
    nlinarith [show 0 ≤ (n : ℝ) + 1 by positivity]
  · have hint_norm := hint.2
    rw [HasFiniteIntegral] at hint_norm
    have hlt : ∫⁻ n : ℕ, ‖F 0 n‖ₑ ∂P = ⊤ := by
      rw [lintegral_sum_measure]
      have hterm : ∀ n : ℕ, ∫⁻ m : ℕ, ‖F 0 m‖ₑ ∂((w n / Z) • Measure.dirac n) =
          ENNReal.ofReal (((n : ℝ) + 1)⁻¹) / Z := fun n ↦ by
        have hn : 0 < (n : ℝ) + 1 := by positivity
        rw [lintegral_smul_measure, lintegral_dirac]
        simp only [F, zero_pow (by norm_num : 2 ≠ 0), add_zero, one_mul, smul_eq_mul,
          Real.eNorm_eq_ofReal_abs, abs_of_pos hn, w]
        rw [div_eq_mul_inv, mul_right_comm, ← ENNReal.ofReal_mul (by positivity), ← div_eq_mul_inv]
        congr 2
        field_simp [hn.ne']
      simp_rw [hterm, div_eq_mul_inv, ENNReal.tsum_mul_right, tsum_ofReal_nat_succ_inv_eq_top]
      exact ENNReal.top_mul (ENNReal.inv_ne_zero.2 hZ_ne_top)
    exact hint_norm.ne hlt

end Witnesses

end ProbabilityTheory
