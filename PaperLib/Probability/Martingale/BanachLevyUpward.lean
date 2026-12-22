module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Probability.Martingale.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Martingale.OptionalStopping
import TauCeti.Probability.Martingale.Basic

/-!
# Banach-Valued Almost-Sure Lévy Upward Martingale Convergence

This module establishes Doob's infinite-horizon weak-$L^1$ maximal inequality for Banach-valued
discrete-time martingales and the Banach-space almost-sure Lévy upward martingale convergence
theorem under standard Lean axioms.

1. **Infinite-horizon weak-$L^1$ maximal inequality**: for a Banach-valued martingale `M` with
   respect to a filtration `ℱ` on a finite measure space `(Ω, μ)` that is uniformly bounded in
   `L^1(μ, E)` by `C : ℝ≥0∞`, combining `Martingale.norm` (the norm of a Banach-valued martingale
   is a nonnegative real submartingale), Doob's finite-horizon maximal inequality `maximal_ineq`,
   and upward continuity of measures yields `(ε : ℝ≥0∞) * μ {ω | ∃ n, (ε : ℝ) ≤ ‖M n ω‖} ≤ C`
   for every `ε : ℝ≥0`, and consequently `μ {ω | (ε : ℝ≥0∞) < ⨆ n, ‖M n ω‖ₑ} ≤ C / ε` for every
   `ε > 0`.
2. **Banach-valued almost-sure Lévy upward theorem**: for any real Banach space `E`, any finite
   measure `μ`, any filtration `ℱ : Filtration ℕ mΩ`, and any `f : Ω → E`, the conditional
   expectations `μ[f | ℱ n]` converge `μ`-almost everywhere to `μ[f | ⨆ k, ℱ k]`. The proof
   reduces to the integrable case, establishes convergence for simple functions via the scalar
   Lévy upward theorem and commutation of continuous linear maps with conditional expectation,
   and passes to general `f ∈ L^1(μ, E)` by density of simple functions in `L^1` together with
   the weak-$L^1$ maximal inequality and Markov's inequality.
3. **Measurable-limit corollary**: when `f` is integrable and strongly measurable with respect
   to `⨆ k, ℱ k`, `μ[f | ℱ n]` converges `μ`-almost everywhere to `f`.

## Main declarations

* `MeasureTheory.Martingale.mul_measure_exists_norm_ge_le`: product-form infinite-horizon
  weak-$L^1$ maximal inequality for Banach-valued martingales.
* `MeasureTheory.Martingale.measure_exists_norm_ge_le`: quotient-form infinite-horizon
  weak-$L^1$ maximal inequality for the event `∃ n, (ε : ℝ) ≤ ‖M n ω‖`.
* `MeasureTheory.Martingale.measure_iSup_norm_gt_le`: infinite-horizon weak-$L^1$ maximal
  inequality for the extended-norm supremum `{ω | (ε : ℝ≥0∞) < ⨆ n, ‖M n ω‖ₑ}`.
* `MeasureTheory.tendsto_ae_condExp_banach`: almost-sure Lévy upward martingale convergence
  in an arbitrary real Banach space.
* `MeasureTheory.Integrable.tendsto_ae_condExp_banach`: almost-sure convergence of
  `μ[f | ℱ n]` to `f` when `f` is integrable and strongly measurable with respect to
  `⨆ k, ℱ k`.

## References

* G. Pisier, *Martingales in Banach Spaces*, Cambridge Studies in Advanced Mathematics 155,
  Cambridge University Press, 2016 (Section 1.4, Theorem 1.30).
* Jack M. Buckingham, Ivo Couckuyt, Juergen Branke, *Bayesian Optimization for Non-Convex
  Two-Stage Stochastic Optimization Problems*, arXiv:2408.17387 (2024) (source licensed under CC
  BY 4.0).
-/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section MaximalInequality

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℕ mΩ} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Infinite-horizon weak-$L^1$ Doob maximal inequality** (product form) for Banach-valued
martingales: if `M` is an `E`-valued martingale on a finite measure space with `L^1` norms
uniformly bounded by `C`, then for every threshold `ε : ℝ≥0`,
`(ε : ℝ≥0∞) * μ {ω | ∃ n, (ε : ℝ) ≤ ‖M n ω‖} ≤ C`. -/
theorem Martingale.mul_measure_exists_norm_ge_le {M : ℕ → Ω → E} (hM : Martingale M ℱ μ)
    {C : ℝ≥0∞} (hC : ∀ n, eLpNorm (M n) 1 μ ≤ C) (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * μ {ω | ∃ n, (ε : ℝ) ≤ ‖M n ω‖} ≤ C := by
  let A : ℕ → Set Ω := fun n ↦
    {ω | (ε : ℝ) ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ ‖M k ω‖)}
  have hA_mono : Monotone A := fun m n hmn ω hω ↦ by
    simp only [A, Set.mem_ofPred_eq] at hω ⊢
    exact hω.trans (Finset.sup'_mono _ (Finset.range_mono (Nat.add_le_add_right hmn 1)) _)
  have hA_union : ⋃ n, A n = {ω | ∃ n, (ε : ℝ) ≤ ‖M n ω‖} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, A, Finset.le_sup'_iff, Finset.mem_range,
      Nat.lt_succ_iff]
    exact ⟨fun ⟨_, k, _, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, k, le_rfl, hk⟩⟩
  have hA_bound : ∀ n, (ε : ℝ≥0∞) * μ (A n) ≤ C := fun n ↦ by
    calc (ε : ℝ≥0∞) * μ (A n)
        ≤ ENNReal.ofReal (∫ ω in A n, ‖M n ω‖ ∂μ) :=
          maximal_ineq hM.norm (fun k ω ↦ norm_nonneg (M k ω)) n
      _ ≤ ENNReal.ofReal (∫ ω, ‖M n ω‖ ∂μ) :=
          ENNReal.ofReal_le_ofReal (setIntegral_le_integral (hM.integrable n).norm
            (ae_of_all _ fun ω ↦ norm_nonneg (M n ω)))
      _ = ∫⁻ ω, ‖M n ω‖ₑ ∂μ := ofReal_integral_norm_eq_lintegral_eNorm (hM.integrable n)
      _ = eLpNorm (M n) 1 μ :=
          (eLpNorm_one_eq_lintegral_eNorm (hM.integrable n).aestronglyMeasurable).symm
      _ ≤ C := hC n
  rw [← hA_union, hA_mono.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le hA_bound

/-- **Infinite-horizon weak-$L^1$ Doob maximal inequality** (quotient form) for Banach-valued
martingales: if `M` is an `E`-valued martingale on a finite measure space with `L^1` norms
uniformly bounded by `C`, then for every positive threshold `ε : ℝ≥0`,
`μ {ω | ∃ n, (ε : ℝ) ≤ ‖M n ω‖} ≤ C / ε`. -/
theorem Martingale.measure_exists_norm_ge_le {M : ℕ → Ω → E} (hM : Martingale M ℱ μ)
    {C : ℝ≥0∞} (hC : ∀ n, eLpNorm (M n) 1 μ ≤ C) {ε : ℝ≥0} (hε : 0 < ε) :
    μ {ω | ∃ n, (ε : ℝ) ≤ ‖M n ω‖} ≤ C / ε := by
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_ne_zero.mpr hε.ne'))
    (Or.inl ENNReal.coe_ne_top), mul_comm]
  exact hM.mul_measure_exists_norm_ge_le hC ε

/-- **Infinite-horizon weak-$L^1$ Doob maximal inequality** for the extended-norm supremum of a
Banach-valued martingale: if `M` is an `E`-valued martingale on a finite measure space with `L^1`
norms uniformly bounded by `C`, then for every positive threshold `ε : ℝ≥0`,
`μ {ω | (ε : ℝ≥0∞) < ⨆ n, ‖M n ω‖ₑ} ≤ C / ε`. -/
theorem Martingale.measure_iSup_norm_gt_le {M : ℕ → Ω → E} (hM : Martingale M ℱ μ)
    {C : ℝ≥0∞} (hC : ∀ n, eLpNorm (M n) 1 μ ≤ C) {ε : ℝ≥0} (hε : 0 < ε) :
    μ {ω | (ε : ℝ≥0∞) < ⨆ n, ‖M n ω‖ₑ} ≤ C / ε := by
  refine (measure_mono fun ω hω ↦ ?_).trans (hM.measure_exists_norm_ge_le hC hε)
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp (Set.mem_ofPred_eq.mp hω)
  exact ⟨n, le_of_lt (by
    simpa only [eNorm_eq_nnNorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm] using hn)⟩

end MaximalInequality

section LevyUpward

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℕ mΩ} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma tendsto_ae_condExp_simpleFunc (g : SimpleFunc Ω E) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ μ[⇑g | ℱ n] ω) atTop (𝓝 (μ[⇑g | ⨆ k, ℱ k] ω)) := by
  induction g using SimpleFunc.induction with
  | @const y s hs =>
    let φ : Ω → ℝ := s.indicator (fun _ ↦ (1 : ℝ))
    have hφ_int : Integrable φ μ := (integrable_const (1 : ℝ)).indicator hs
    let T : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight y
    have hT_eq : (SimpleFunc.piecewise s hs (SimpleFunc.const Ω y) (SimpleFunc.const Ω 0) :
        Ω → E) = T ∘ φ := by
      ext ω
      by_cases hω : ω ∈ s <;> simp [φ, T, hω]
    have hcomm_n : ∀ᵐ ω ∂μ, ∀ n, T (μ[φ | ℱ n] ω) = μ[T ∘ φ | ℱ n] ω :=
      ae_all_iff.mpr fun n ↦ T.comp_condExp_comm (m := ℱ n) hφ_int
    have hcomm_sup : ∀ᵐ ω ∂μ, T (μ[φ | ⨆ k, ℱ k] ω) = μ[T ∘ φ | ⨆ k, ℱ k] ω :=
      T.comp_condExp_comm (m := ⨆ k, ℱ k) hφ_int
    rw [hT_eq]
    filter_upwards [tendsto_ae_condExp (ℱ := ℱ) φ, hcomm_n, hcomm_sup] with ω hlim hn hsup
    rw [← hsup]
    exact ((T.continuous.tendsto _).comp hlim).congr hn
  | @add g₁ g₂ _ ih₁ ih₂ =>
    have hg₁ : Integrable g₁ μ := (g₁.memLp_of_isFiniteMeasure 1 μ).integrable le_rfl
    have hg₂ : Integrable g₂ μ := (g₂.memLp_of_isFiniteMeasure 1 μ).integrable le_rfl
    have hadd_n : ∀ᵐ ω ∂μ, ∀ n,
        μ[⇑(g₁ + g₂) | ℱ n] ω = μ[⇑g₁ | ℱ n] ω + μ[⇑g₂ | ℱ n] ω :=
      ae_all_iff.mpr fun n ↦ by
        filter_upwards [condExp_add hg₁ hg₂ (ℱ n)] with ω hω
        simpa only [FunLike.coe_add, Pi.add_apply] using hω
    have hadd_sup : ∀ᵐ ω ∂μ,
        μ[⇑(g₁ + g₂) | ⨆ k, ℱ k] ω = μ[⇑g₁ | ⨆ k, ℱ k] ω + μ[⇑g₂ | ⨆ k, ℱ k] ω := by
      filter_upwards [condExp_add hg₁ hg₂ (⨆ k, ℱ k)] with ω hω
      simpa only [FunLike.coe_add, Pi.add_apply] using hω
    filter_upwards [ih₁, ih₂, hadd_n, hadd_sup] with ω h₁ h₂ hn hsup
    rw [hsup]
    exact (h₁.add h₂).congr fun n ↦ (hn n).symm

private lemma eventually_norm_sub_condExp_lt_of_pos {f : Ω → E} (hf : Integrable f μ)
    {δ : ℝ≥0} (hδ : 0 < δ) :
    ∀ᵐ ω ∂μ, ∃ N, ∀ n ≥ N, ‖μ[f | ℱ n] ω - μ[f | ⨆ j, ℱ j] ω‖ < 3 * (δ : ℝ) := by
  let B : Set Ω :=
    {ω | ¬ ∃ N, ∀ n ≥ N, ‖μ[f | ℱ n] ω - μ[f | ⨆ j, ℱ j] ω‖ < 3 * (δ : ℝ)}
  suffices hB : μ B = 0 by exact ae_iff.mpr hB
  have hB_le : ∀ η : ℝ≥0∞, 0 < η → μ B ≤ η := fun η hη ↦ by
    have hr_ne : (δ : ℝ≥0∞) * (η / 2) ≠ 0 :=
      mul_ne_zero (ENNReal.coe_ne_zero.mpr hδ.ne')
        (ENNReal.div_pos hη.ne' ENNReal.ofNat_ne_top).ne'
    obtain ⟨g, hfg, hg_mem⟩ :=
      (memLp_one_iff_integrable.mpr hf).exists_simpleFunc_eLpNorm_sub_lt ENNReal.one_ne_top hr_ne
    have hgi : Integrable g μ := hg_mem.integrable le_rfl
    have hgood : ∀ᵐ ω ∂μ,
        Tendsto (fun n ↦ μ[⇑g | ℱ n] ω) atTop (𝓝 (μ[⇑g | ⨆ j, ℱ j] ω)) ∧
        (∀ n, μ[f - ⇑g | ℱ n] ω = μ[f | ℱ n] ω - μ[⇑g | ℱ n] ω) ∧
        μ[f - ⇑g | ⨆ j, ℱ j] ω = μ[f | ⨆ j, ℱ j] ω - μ[⇑g | ⨆ j, ℱ j] ω := by
      have hsub_n : ∀ᵐ ω ∂μ, ∀ n, μ[f - ⇑g | ℱ n] ω = μ[f | ℱ n] ω - μ[⇑g | ℱ n] ω :=
        ae_all_iff.mpr fun n ↦ condExp_sub hf hgi (ℱ n)
      have hsub_sup : ∀ᵐ ω ∂μ,
          μ[f - ⇑g | ⨆ j, ℱ j] ω = μ[f | ⨆ j, ℱ j] ω - μ[⇑g | ⨆ j, ℱ j] ω :=
        condExp_sub hf hgi (⨆ j, ℱ j)
      filter_upwards [tendsto_ae_condExp_simpleFunc (ℱ := ℱ) g, hsub_n, hsub_sup] with
        ω h1 h2 h3
      exact ⟨h1, h2, h3⟩
    let E₀ : Set Ω := {ω | ¬ (
        Tendsto (fun n ↦ μ[⇑g | ℱ n] ω) atTop (𝓝 (μ[⇑g | ⨆ j, ℱ j] ω)) ∧
        (∀ n, μ[f - ⇑g | ℱ n] ω = μ[f | ℱ n] ω - μ[⇑g | ℱ n] ω) ∧
        μ[f - ⇑g | ⨆ j, ℱ j] ω = μ[f | ⨆ j, ℱ j] ω - μ[⇑g | ⨆ j, ℱ j] ω)}
    let S₁ : Set Ω := {ω | ∃ n, (δ : ℝ) ≤ ‖μ[f - ⇑g | ℱ n] ω‖}
    let S₂ : Set Ω := {ω | (δ : ℝ) ≤ ‖μ[f - ⇑g | ⨆ j, ℱ j] ω‖}
    have hsub : B ⊆ E₀ ∪ (S₁ ∪ S₂) := fun ω hω ↦ by
      by_contra hnot
      simp only [Set.mem_union, not_or, E₀, S₁, S₂, Set.mem_ofPred_eq, not_not,
        not_exists, not_le] at hnot
      obtain ⟨⟨hg_lim, hsub_n, hsub_sup⟩, h_n, h_sup⟩ := hnot
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg_lim (δ : ℝ) (NNReal.coe_pos.mpr hδ)
      apply hω
      refine ⟨N, fun n hn ↦ ?_⟩
      have hdecomp : μ[f | ℱ n] ω - μ[f | ⨆ j, ℱ j] ω =
          μ[f - ⇑g | ℱ n] ω + (μ[⇑g | ℱ n] ω - μ[⇑g | ⨆ j, ℱ j] ω) -
            μ[f - ⇑g | ⨆ j, ℱ j] ω := by
        rw [hsub_n n, hsub_sup]
        abel
      have hg_lt : ‖μ[⇑g | ℱ n] ω - μ[⇑g | ⨆ j, ℱ j] ω‖ < (δ : ℝ) := by
        simpa only [dist_eq_norm] using hN n hn
      calc ‖μ[f | ℱ n] ω - μ[f | ⨆ j, ℱ j] ω‖
          = ‖μ[f - ⇑g | ℱ n] ω + (μ[⇑g | ℱ n] ω - μ[⇑g | ⨆ j, ℱ j] ω) -
              μ[f - ⇑g | ⨆ j, ℱ j] ω‖ := by rw [hdecomp]
        _ ≤ ‖μ[f - ⇑g | ℱ n] ω + (μ[⇑g | ℱ n] ω - μ[⇑g | ⨆ j, ℱ j] ω)‖ +
              ‖μ[f - ⇑g | ⨆ j, ℱ j] ω‖ := norm_sub_le _ _
        _ ≤ ‖μ[f - ⇑g | ℱ n] ω‖ + ‖μ[⇑g | ℱ n] ω - μ[⇑g | ⨆ j, ℱ j] ω‖ +
              ‖μ[f - ⇑g | ⨆ j, ℱ j] ω‖ := by gcongr; exact norm_add_le _ _
        _ < (δ : ℝ) + (δ : ℝ) + (δ : ℝ) := add_lt_add (add_lt_add (h_n n) hg_lt) h_sup
        _ = 3 * (δ : ℝ) := by ring
    have hE₀ : μ E₀ = 0 := ae_iff.mp hgood
    have hdiv_le : eLpNorm (f - ⇑g) 1 μ / (δ : ℝ≥0∞) ≤ η / 2 := by
      rw [ENNReal.div_le_iff (ENNReal.coe_ne_zero.mpr hδ.ne') ENNReal.coe_ne_top, mul_comm]
      exact hfg.le
    have hS₁ : μ S₁ ≤ η / 2 :=
      ((martingale_condExp (f - ⇑g) ℱ μ).measure_exists_norm_ge_le
        (fun n ↦ eLpNorm_condExp_le_eLpNorm (f - ⇑g) le_rfl) hδ).trans hdiv_le
    have hS₂ : μ S₂ ≤ η / 2 := by
      have hS₂_eq : S₂ = {ω | (δ : ℝ≥0∞) ≤ ‖μ[f - ⇑g | ⨆ j, ℱ j] ω‖ₑ} := by
        ext ω
        simp only [S₂, Set.mem_ofPred_eq, eNorm_eq_nnNorm, ENNReal.coe_le_coe,
          ← NNReal.coe_le_coe, coe_nnNorm]
      have hmarkov : (δ : ℝ≥0∞) * μ S₂ ≤ eLpNorm (μ[f - ⇑g | ⨆ j, ℱ j]) 1 μ := by
        rw [hS₂_eq]
        simpa only [ENNReal.toReal_one, ENNReal.rpow_one] using
          mul_meas_ge_le_pow_eLpNorm' (μ := μ) (f := μ[f - ⇑g | ⨆ j, ℱ j])
            one_ne_zero ENNReal.one_ne_top (δ : ℝ≥0∞)
      have hle_div : μ S₂ ≤ eLpNorm (f - ⇑g) 1 μ / (δ : ℝ≥0∞) := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_ne_zero.mpr hδ.ne'))
          (Or.inl ENNReal.coe_ne_top), mul_comm]
        exact hmarkov.trans (eLpNorm_condExp_le_eLpNorm (f - ⇑g) le_rfl)
      exact hle_div.trans hdiv_le
    calc μ B
        ≤ μ (E₀ ∪ (S₁ ∪ S₂)) := measure_mono hsub
      _ ≤ μ E₀ + μ (S₁ ∪ S₂) := measure_union_le E₀ (S₁ ∪ S₂)
      _ ≤ μ E₀ + (μ S₁ + μ S₂) := by gcongr; exact measure_union_le S₁ S₂
      _ ≤ 0 + (η / 2 + η / 2) := by rw [hE₀]; gcongr
      _ = η := by rw [zero_add, ENNReal.add_halves]
  by_contra hne
  have hlt : μ B / 2 < μ B := ENNReal.half_lt_self hne (measure_ne_top μ B)
  have hpos : 0 < μ B / 2 := ENNReal.div_pos hne ENNReal.ofNat_ne_top
  exact hlt.not_ge (hB_le (μ B / 2) hpos)

/-- **Banach-valued almost-sure Lévy upward theorem**: on a finite measure space `(Ω, μ)` with a
filtration `ℱ : Filtration ℕ mΩ`, for any real Banach space `E` and any function `f : Ω → E`,
the conditional expectations `μ[f | ℱ n]` converge `μ`-almost everywhere to
`μ[f | ⨆ k, ℱ k]`. -/
theorem tendsto_ae_condExp_banach (f : Ω → E) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ μ[f | ℱ n] ω) atTop (𝓝 (μ[f | ⨆ k, ℱ k] ω)) := by
  by_cases hf : Integrable f μ
  · have hall : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∃ N, ∀ n ≥ N,
        ‖μ[f | ℱ n] ω - μ[f | ⨆ j, ℱ j] ω‖ < 3 * ((k + 1 : ℝ)⁻¹) := by
      refine ae_all_iff.mpr fun k ↦ ?_
      let δ : ℝ≥0 := ⟨((k + 1 : ℝ)⁻¹), by positivity⟩
      have hδ : 0 < δ := by
        change (0 : ℝ) < ((k + 1 : ℝ)⁻¹)
        positivity
      exact eventually_norm_sub_condExp_lt_of_pos (ℱ := ℱ) hf hδ
    filter_upwards [hall] with ω hω
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos hε three_pos)
    obtain ⟨N, hN⟩ := hω k
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hlt : 3 * ((k + 1 : ℝ)⁻¹) < ε := by
      have hk' : ((k + 1 : ℝ)⁻¹) < ε / 3 := by simpa only [one_div] using hk
      linarith
    exact (hN n hn).trans hlt
  · refine ae_of_all _ fun ω ↦ ?_
    simp only [condExp_of_not_integrable hf, Pi.zero_apply]
    exact tendsto_const_nhds

/-- **Banach-valued almost-sure Lévy upward theorem** for a limit-measurable integrable function:
if `f : Ω → E` is integrable and strongly measurable with respect to `⨆ k, ℱ k`, then
`μ[f | ℱ n]` converges `μ`-almost everywhere to `f`. -/
theorem Integrable.tendsto_ae_condExp_banach {f : Ω → E} (hf : Integrable f μ)
    (hmeas : StronglyMeasurable[⨆ k, ℱ k] f) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ μ[f | ℱ n] ω) atTop (𝓝 (f ω)) := by
  have hle : ⨆ k, ℱ k ≤ mΩ := iSup_le fun k ↦ ℱ.le k
  simpa only [condExp_of_stronglyMeasurable hle hmeas hf] using
    MeasureTheory.tendsto_ae_condExp_banach (μ := μ) (ℱ := ℱ) f

end LevyUpward

end MeasureTheory
