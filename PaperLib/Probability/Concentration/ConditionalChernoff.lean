module

public import PaperLib.Probability.Concentration.Bennett
public import Mathlib.Probability.Independence.Conditional

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Conditional Multiplicative Chernoff Bounds for Conditionally Independent Sums

This module develops conditional-expectation product factorization for bounded conditionally
independent variables and finite families, conditional moment-generating function bounds on
`[0, B]`-valued sums, Bennett-rate, rational Bernstein, zero-hit, universal quadratic, and
quantile conditional multiplicative Chernoff bounds on both tails, unconditional `[0, B]`
quantile Chernoff corollaries without `[StandardBorelSpace Ω]`, and non-vacuity / sharpness
witnesses on `Bool × Bool × Bool` and `Bool`.

## Main declarations

- Factorization: `ProbabilityTheory.CondIndep.condExp_mul_ae_eq_mul`,
  `ProbabilityTheory.CondIndepFun.condExp_mul_ae_eq_mul`,
  `ProbabilityTheory.iCondIndepFun.condExp_finset_prod_ae_eq_prod_of_ae_abs_le`,
  `ProbabilityTheory.iCondIndepFun.condExp_finset_prod_ae_eq_prod_of_ae_mem_Icc`.
- Conditional MGF: `ProbabilityTheory.iCondIndepFun.condExp_exp_mul_sum_div_le`,
  `ProbabilityTheory.iCondIndepFun.setIntegral_exp_mul_sum_div_le`.
- Upper tail:
  `ProbabilityTheory.iCondIndepFun.measureReal_sum_ge_one_add_mul_le_exp_bennettRate_add`,
  `ProbabilityTheory.iCondIndepFun.measureReal_sum_gt_one_add_mul_le_exp_bennettRate_add`,
  `ProbabilityTheory.iCondIndepFun.measureReal_sum_ge_one_add_mul_le_exp_add`,
  `ProbabilityTheory.iCondIndepFun.measureReal_sum_gt_one_add_mul_le_exp_add`,
  `ProbabilityTheory.iCondIndepFun.measureReal_sum_ge_add_sqrt_add_le_add`,
  `ProbabilityTheory.iCondIndepFun.measureReal_sum_gt_add_sqrt_add_le_add`.
- Lower tail:
  `ProbabilityTheory.iCondIndepFun.measureReal_sum_le_one_sub_mul_le_exp_bennettRate_add`,
  `ProbabilityTheory.iCondIndepFun.measureReal_sum_lt_one_sub_mul_le_exp_bennettRate_add`,
  `ProbabilityTheory.iCondIndepFun.measureReal_sum_le_zero_le_exp_neg_add`,
  `ProbabilityTheory.iCondIndepFun.measureReal_sum_le_one_sub_mul_le_exp_add`,
  `ProbabilityTheory.iCondIndepFun.measureReal_sum_lt_one_sub_mul_le_exp_add`,
  `ProbabilityTheory.iCondIndepFun.measureReal_sum_le_sub_sqrt_le_add`,
  `ProbabilityTheory.iCondIndepFun.measureReal_sum_lt_sub_sqrt_le_add`.
- Unconditional `[0, B]` quantiles:
  `ProbabilityTheory.iIndepFun.measureReal_sum_ge_add_sqrt_add_le`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_gt_add_sqrt_add_le`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_le_sub_sqrt_le`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_lt_sub_sqrt_le`.
- Witnesses: `ProbabilityTheory.exists_nontrivial_conditional_chernoff_witness`,
  `ProbabilityTheory.exists_cond_violation_exceeds_unshifted_chernoff`,
  `ProbabilityTheory.exists_dependent_violates_conditional_chernoff`.

## References

* Xilin Zhang, Wang Chi Cheung, *Online Resource Allocation for Reusable Resources*,
  arXiv:2212.02855 (2022) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Real Set Filter
open scoped ProbabilityTheory ENNReal Topology

namespace ProbabilityTheory

/-! ### Conditional expectation factorization for bounded conditionally independent variables -/

section Factorization

private lemma integrable_simpleFunc_of_le {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ) (s : @SimpleFunc Ω m ℝ) :
    Integrable (s : Ω → ℝ) P := by
  obtain ⟨C, hC⟩ := @SimpleFunc.exists_forall_norm_le _ _ m _ s
  exact Integrable.of_bound (s.stronglyMeasurable.mono hm).aestronglyMeasurable C
    (Eventually.of_forall hC)

private lemma integrable_simpleFunc_mul_simpleFunc {Ω : Type*} {m₁ m₂ mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ)
    (s₁ : @SimpleFunc Ω m₁ ℝ) (s₂ : @SimpleFunc Ω m₂ ℝ) :
    Integrable (fun ω ↦ s₁ ω * s₂ ω) P := by
  obtain ⟨C₁, hC₁⟩ := @SimpleFunc.exists_forall_norm_le _ _ m₁ _ s₁
  obtain ⟨C₂, hC₂⟩ := @SimpleFunc.exists_forall_norm_le _ _ m₂ _ s₂
  refine Integrable.of_bound
    ((s₁.stronglyMeasurable.mono hm₁).mul (s₂.stronglyMeasurable.mono hm₂)).aestronglyMeasurable
    (C₁ * C₂) (Eventually.of_forall fun ω ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul (hC₁ ω) (hC₂ ω) (norm_nonneg _) ((norm_nonneg _).trans (hC₁ ω))

private lemma condExp_indicator_mul_simpleFunc_right {Ω : Type*}
    {m' m₁ m₂ mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (hm' : m' ≤ mΩ) (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hCI : CondIndep m' m₁ m₂ hm' P)
    (c₁ : ℝ) {t₁ : Set Ω} (ht₁ : MeasurableSet[m₁] t₁) (s₂ : @SimpleFunc Ω m₂ ℝ) :
    P[fun ω ↦ t₁.indicator (fun _ ↦ c₁) ω * s₂ ω | m'] =ᵐ[P]
      fun ω ↦ P[t₁.indicator (fun _ ↦ c₁) | m'] ω * P[s₂ | m'] ω := by
  have hind_int : Integrable (t₁.indicator (fun _ ↦ c₁)) P :=
    (integrable_const c₁).indicator (hm₁ _ ht₁)
  refine @SimpleFunc.induction Ω ℝ m₂ _
    (fun s₂ ↦ P[fun ω ↦ t₁.indicator (fun _ ↦ c₁) ω * s₂ ω | m'] =ᵐ[P]
      fun ω ↦ P[t₁.indicator (fun _ ↦ c₁) | m'] ω * P[s₂ | m'] ω)
    ?_ ?_ s₂
  · intro c₂ t₂ ht₂
    simp only [SimpleFunc.const_zero, SimpleFunc.coe_piecewise, SimpleFunc.coe_const,
      FunLike.coe_zero, Set.piecewise_eq_indicator]
    change P[fun ω ↦ t₁.indicator (fun _ ↦ c₁) ω * t₂.indicator (fun _ ↦ c₂) ω | m'] =ᵐ[P]
      fun ω ↦ P[t₁.indicator (fun _ ↦ c₁) | m'] ω * P[t₂.indicator (fun _ ↦ c₂) | m'] ω
    have hmul_eq : (fun ω ↦ t₁.indicator (fun _ ↦ c₁) ω * t₂.indicator (fun _ ↦ c₂) ω) =
        (c₁ * c₂) • (t₁ ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases h1 : ω ∈ t₁ <;> by_cases h2 : ω ∈ t₂ <;> simp [Set.indicator, h1, h2]
    have hs1 : t₁.indicator (fun _ ↦ c₁) = c₁ • t₁.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases h1 : ω ∈ t₁ <;> simp [h1]
    have hs2 : t₂.indicator (fun _ ↦ c₂) = c₂ • t₂.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases h2 : ω ∈ t₂ <;> simp [h2]
    rw [hmul_eq, hs1, hs2]
    filter_upwards [condExp_smul (m := m') (μ := P) (c₁ * c₂)
        ((t₁ ∩ t₂).indicator (fun _ ↦ (1 : ℝ))),
      (condIndep_iff m' m₁ m₂ hm' hm₁ hm₂ P).mp hCI t₁ t₂ ht₁ ht₂,
      condExp_smul (m := m') (μ := P) c₁ (t₁.indicator (fun _ ↦ (1 : ℝ))),
      condExp_smul (m := m') (μ := P) c₂ (t₂.indicator (fun _ ↦ (1 : ℝ)))]
      with ω hsm h12 hsm1 hsm2
    simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply] at hsm h12 hsm1 hsm2 ⊢
    rw [hsm, h12, hsm1, hsm2]; ring
  · intro f₁ f₂ _ h_eq₁ h_eq₂
    have hp₁_int : Integrable (fun ω ↦ t₁.indicator (fun _ ↦ c₁) ω * f₁ ω) P :=
      (hind_int.bdd_mul (f₁.stronglyMeasurable.mono hm₂).aestronglyMeasurable
        (Eventually.of_forall (@SimpleFunc.exists_forall_norm_le _ _ m₂ _ f₁).choose_spec)).congr
        (Eventually.of_forall fun _ ↦ mul_comm _ _)
    have hp₂_int : Integrable (fun ω ↦ t₁.indicator (fun _ ↦ c₁) ω * f₂ ω) P :=
      (hind_int.bdd_mul (f₂.stronglyMeasurable.mono hm₂).aestronglyMeasurable
        (Eventually.of_forall (@SimpleFunc.exists_forall_norm_le _ _ m₂ _ f₂).choose_spec)).congr
        (Eventually.of_forall fun _ ↦ mul_comm _ _)
    rw [show (fun ω ↦ t₁.indicator (fun _ ↦ c₁) ω * (f₁ + f₂) ω) =
        (fun ω ↦ t₁.indicator (fun _ ↦ c₁) ω * f₁ ω) +
          fun ω ↦ t₁.indicator (fun _ ↦ c₁) ω * f₂ ω by
      ext ω; simp only [FunLike.coe_add, Pi.add_apply]; ring]
    filter_upwards [condExp_add hp₁_int hp₂_int m',
      condExp_add (integrable_simpleFunc_of_le hm₂ f₁) (integrable_simpleFunc_of_le hm₂ f₂) m',
      h_eq₁, h_eq₂] with ω hp hs h1 h2
    simp only [FunLike.coe_add, Pi.add_apply] at hp hs ⊢; rw [hp, h1, h2, hs]; ring

private lemma condExp_simpleFunc_mul_simpleFunc {Ω : Type*} {m' m₁ m₂ mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] (hm' : m' ≤ mΩ) (hm₁ : m₁ ≤ mΩ)
    (hm₂ : m₂ ≤ mΩ) (hCI : CondIndep m' m₁ m₂ hm' P) (s₁ : @SimpleFunc Ω m₁ ℝ)
    (s₂ : @SimpleFunc Ω m₂ ℝ) :
    P[fun ω ↦ s₁ ω * s₂ ω | m'] =ᵐ[P] fun ω ↦ P[s₁ | m'] ω * P[s₂ | m'] ω := by
  refine @SimpleFunc.induction Ω ℝ m₁ _
    (fun s₁ ↦ P[fun ω ↦ s₁ ω * s₂ ω | m'] =ᵐ[P] fun ω ↦ P[s₁ | m'] ω * P[s₂ | m'] ω)
    ?_ ?_ s₁
  · intro c₁ t₁ ht₁
    simp only [SimpleFunc.const_zero, SimpleFunc.coe_piecewise, SimpleFunc.coe_const,
      FunLike.coe_zero, Set.piecewise_eq_indicator]
    change P[fun ω ↦ t₁.indicator (fun _ ↦ c₁) ω * s₂ ω | m'] =ᵐ[P]
      fun ω ↦ P[t₁.indicator (fun _ ↦ c₁) | m'] ω * P[s₂ | m'] ω
    exact condExp_indicator_mul_simpleFunc_right hm' hm₁ hm₂ hCI c₁ ht₁ s₂
  · intro f₁ f₂ _ h_eq₁ h_eq₂
    rw [show (fun ω ↦ (f₁ + f₂) ω * s₂ ω) =
        (fun ω ↦ f₁ ω * s₂ ω) + fun ω ↦ f₂ ω * s₂ ω by
      ext ω; simp only [FunLike.coe_add, Pi.add_apply]; ring]
    filter_upwards [condExp_add (integrable_simpleFunc_mul_simpleFunc hm₁ hm₂ f₁ s₂)
        (integrable_simpleFunc_mul_simpleFunc hm₁ hm₂ f₂ s₂) m',
      condExp_add (integrable_simpleFunc_of_le hm₁ f₁) (integrable_simpleFunc_of_le hm₁ f₂) m',
      h_eq₁, h_eq₂] with ω hp hs h1 h2
    simp only [FunLike.coe_add, Pi.add_apply] at hp hs ⊢; rw [hp, h1, h2, hs]; ring

private lemma tendsto_integral_abs_sub_approxBounded {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ) {f : Ω → ℝ} (hf : StronglyMeasurable[m] f)
    {C : ℝ} (hC : 0 ≤ C) (hf_bdd : ∀ᵐ ω ∂P, |f ω| ≤ C) :
    Tendsto (fun n ↦ ∫ ω, |hf.approxBounded C n ω - f ω| ∂P) atTop (𝓝 0) := by
  rw [show (0 : ℝ) = ∫ _ω : Ω, (0 : ℝ) ∂P by simp]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * C)
    (fun n ↦ (continuous_abs.comp_stronglyMeasurable
      (((hf.approxBounded C n).stronglyMeasurable.mono hm).sub (hf.mono hm))).aestronglyMeasurable)
    (integrable_const _) (fun n ↦ hf_bdd.mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      have hsn : |hf.approxBounded C n ω| ≤ C := by
        simpa [Real.norm_eq_abs] using hf.norm_approxBounded_le hC n ω
      exact (abs_sub _ _).trans (by linarith)) ?_
  filter_upwards [hf.tendsto_approxBounded_ae hf_bdd] with ω hω
  have hlim : Tendsto (fun n ↦ |hf.approxBounded C n ω - f ω|) atTop (𝓝 |f ω - f ω|) :=
    continuous_abs.continuousAt.tendsto.comp (hω.sub tendsto_const_nhds)
  simpa [sub_self, abs_zero] using hlim

/-- **Conditional expectation factorization for conditionally independent bounded random variables**
(`CondIndep` form): if `m₁, m₂ ≤ mΩ` are conditionally independent given `m' ≤ mΩ` under a finite
measure `P`, and `f` (`m₁`-strongly measurable) and `g` (`m₂`-strongly measurable) are bounded
`P`-almost everywhere, then `P[fun ω ↦ f ω * g ω | m'] =ᵐ[P] fun ω ↦ P[f | m'] ω * P[g | m'] ω`. -/
theorem CondIndep.condExp_mul_ae_eq_mul {Ω : Type*} {m' m₁ m₂ mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] (hm' : m' ≤ mΩ)
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hCI : CondIndep m' m₁ m₂ hm' P) {f g : Ω → ℝ}
    (hf : StronglyMeasurable[m₁] f) (hg : StronglyMeasurable[m₂] g) {C D : ℝ}
    (hf_bdd : ∀ᵐ ω ∂P, |f ω| ≤ C) (hg_bdd : ∀ᵐ ω ∂P, |g ω| ≤ D) :
    P[fun ω ↦ f ω * g ω | m'] =ᵐ[P] fun ω ↦ P[f | m'] ω * P[g | m'] ω := by
  by_cases hP : P = 0
  · simp [hP, Filter.EventuallyEq]
  have : (ae P).NeBot := ae_neBot.2 hP
  have hC : 0 ≤ C := by obtain ⟨ω, hω⟩ := hf_bdd.exists; exact (abs_nonneg _).trans hω
  have hD : 0 ≤ D := by obtain ⟨ω, hω⟩ := hg_bdd.exists; exact (abs_nonneg _).trans hω
  let fs : ℕ → @SimpleFunc Ω m₁ ℝ := hf.approxBounded C
  let gs : ℕ → @SimpleFunc Ω m₂ ℝ := hg.approxBounded D
  have hfs_bdd : ∀ n ω, |fs n ω| ≤ C := fun n ω ↦ by
    simpa [Real.norm_eq_abs] using hf.norm_approxBounded_le hC n ω
  have hgs_bdd : ∀ n ω, |gs n ω| ≤ D := fun n ω ↦ by
    simpa [Real.norm_eq_abs] using hg.norm_approxBounded_le hD n ω
  have hf_int : Integrable f P := Integrable.of_bound
    (hf.mono hm₁).aestronglyMeasurable C (by simpa [Real.norm_eq_abs] using hf_bdd)
  have hg_int : Integrable g P := Integrable.of_bound
    (hg.mono hm₂).aestronglyMeasurable D (by simpa [Real.norm_eq_abs] using hg_bdd)
  have hfg_int : Integrable (fun ω ↦ f ω * g ω) P :=
    Integrable.of_bound ((hf.mono hm₁).mul (hg.mono hm₂)).aestronglyMeasurable (C * D)
      (by filter_upwards [hf_bdd, hg_bdd] with ω hωf hωg
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul hωf hωg (abs_nonneg _) hC)
  have hcef_bdd : ∀ᵐ ω ∂P, |P[f | m'] ω| ≤ C := ae_bdd_abs_condExp_of_ae_bdd_abs hf_bdd
  have hceg_bdd : ∀ᵐ ω ∂P, |P[g | m'] ω| ≤ D := ae_bdd_abs_condExp_of_ae_bdd_abs hg_bdd
  have hce_prod_sm : StronglyMeasurable[m'] (fun ω ↦ P[f | m'] ω * P[g | m'] ω) :=
    (stronglyMeasurable_condExp (m := m') (μ := P) (f := f)).mul
      (stronglyMeasurable_condExp (m := m') (μ := P) (f := g))
  have hce_prod_int : Integrable (fun ω ↦ P[f | m'] ω * P[g | m'] ω) P :=
    Integrable.of_bound (hce_prod_sm.mono hm').aestronglyMeasurable (C * D)
      (by filter_upwards [hcef_bdd, hceg_bdd] with ω hωf hωg
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul hωf hωg (abs_nonneg _) hC)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm' hfg_int
    (fun _ _ _ ↦ hce_prod_int.integrableOn) (fun A hA _ ↦ ?_)
    hce_prod_sm.aestronglyMeasurable).symm
  have h_lhs : Tendsto (fun n ↦ ∫ ω in A, fs n ω * gs n ω ∂P) atTop
      (𝓝 (∫ ω in A, f ω * g ω ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ C * D)
      (fun n ↦ (((fs n).stronglyMeasurable.mono hm₁).mul
        ((gs n).stronglyMeasurable.mono hm₂)).aestronglyMeasurable.restrict)
      (integrable_const _).integrableOn
      (fun n ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hfs_bdd n ω) (hgs_bdd n ω) (abs_nonneg _) hC)
      (ae_restrict_of_ae (by
        filter_upwards [hf.tendsto_approxBounded_ae hf_bdd,
          hg.tendsto_approxBounded_ae hg_bdd] with ω hωf hωg using hωf.mul hωg))
  have h_rhs : Tendsto (fun n ↦ ∫ ω in A, P[fs n | m'] ω * P[gs n | m'] ω ∂P) atTop
      (𝓝 (∫ ω in A, P[f | m'] ω * P[g | m'] ω ∂P)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by
      simpa using ((tendsto_integral_abs_sub_approxBounded hm₁ hf hC hf_bdd).const_mul D).add
        ((tendsto_integral_abs_sub_approxBounded hm₂ hg hD hg_bdd).const_mul C))
    have hce_gs_bdd : ∀ᵐ ω ∂P, |P[gs n | m'] ω| ≤ D :=
      ae_bdd_abs_condExp_of_ae_bdd_abs (Eventually.of_forall (hgs_bdd n))
    have hce_fs_int : Integrable (fun ω ↦ P[fs n | m'] ω * P[gs n | m'] ω) P :=
      Integrable.of_bound
        ((((stronglyMeasurable_condExp (m := m') (μ := P) (f := (fs n : Ω → ℝ))).mul
          (stronglyMeasurable_condExp (m := m') (μ := P)
            (f := (gs n : Ω → ℝ)))).mono hm')).aestronglyMeasurable (C * D)
        (by filter_upwards [ae_bdd_abs_condExp_of_ae_bdd_abs (Eventually.of_forall (hfs_bdd n)),
              hce_gs_bdd] with ω h1 h2
            rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) hC)
    have hrhs_int : Integrable (fun ω ↦ D * |P[(fs n : Ω → ℝ) - f | m'] ω| +
        C * |P[(gs n : Ω → ℝ) - g | m'] ω|) P :=
      (integrable_condExp.abs.const_mul D).add (integrable_condExp.abs.const_mul C)
    have hpt : ∀ᵐ ω ∂P,
        |P[fs n | m'] ω * P[gs n | m'] ω - P[f | m'] ω * P[g | m'] ω| ≤
          D * |P[(fs n : Ω → ℝ) - f | m'] ω| + C * |P[(gs n : Ω → ℝ) - g | m'] ω| := by
      filter_upwards [hce_gs_bdd, hcef_bdd,
        condExp_sub (integrable_simpleFunc_of_le hm₁ (fs n)) hf_int m',
        condExp_sub (integrable_simpleFunc_of_le hm₂ (gs n)) hg_int m']
        with ω hgn hf_b hsubf hsubg
      change P[(fs n : Ω → ℝ) - f | m'] ω = P[fs n | m'] ω - P[f | m'] ω at hsubf
      change P[(gs n : Ω → ℝ) - g | m'] ω = P[gs n | m'] ω - P[g | m'] ω at hsubg
      rw [hsubf, hsubg, show P[fs n | m'] ω * P[gs n | m'] ω - P[f | m'] ω * P[g | m'] ω =
        (P[fs n | m'] ω - P[f | m'] ω) * P[gs n | m'] ω +
          P[f | m'] ω * (P[gs n | m'] ω - P[g | m'] ω) by ring]
      calc |(P[fs n | m'] ω - P[f | m'] ω) * P[gs n | m'] ω +
            P[f | m'] ω * (P[gs n | m'] ω - P[g | m'] ω)|
          ≤ |P[fs n | m'] ω - P[f | m'] ω| * |P[gs n | m'] ω| +
              |P[f | m'] ω| * |P[gs n | m'] ω - P[g | m'] ω| := by
              simpa only [abs_mul] using abs_add_le
                ((P[fs n | m'] ω - P[f | m'] ω) * P[gs n | m'] ω)
                (P[f | m'] ω * (P[gs n | m'] ω - P[g | m'] ω))
        _ ≤ D * |P[fs n | m'] ω - P[f | m'] ω| + C * |P[gs n | m'] ω - P[g | m'] ω| := by
              nlinarith [abs_nonneg (P[fs n | m'] ω - P[f | m'] ω),
                abs_nonneg (P[gs n | m'] ω - P[g | m'] ω)]
    calc
      ‖∫ ω in A, P[fs n | m'] ω * P[gs n | m'] ω ∂P -
          ∫ ω in A, P[f | m'] ω * P[g | m'] ω ∂P‖
        = |∫ ω in A, (P[fs n | m'] ω * P[gs n | m'] ω - P[f | m'] ω * P[g | m'] ω) ∂P| := by
            rw [← integral_sub hce_fs_int.integrableOn hce_prod_int.integrableOn,
              Real.norm_eq_abs]
      _ ≤ ∫ ω in A, |P[fs n | m'] ω * P[gs n | m'] ω - P[f | m'] ω * P[g | m'] ω| ∂P :=
            abs_integral_le_integral_abs
      _ ≤ ∫ ω in A, (D * |P[(fs n : Ω → ℝ) - f | m'] ω| +
            C * |P[(gs n : Ω → ℝ) - g | m'] ω|) ∂P :=
            integral_mono_ae (hce_fs_int.sub hce_prod_int).abs.integrableOn
              hrhs_int.integrableOn (ae_restrict_of_ae hpt)
      _ ≤ ∫ ω, (D * |P[(fs n : Ω → ℝ) - f | m'] ω| +
            C * |P[(gs n : Ω → ℝ) - g | m'] ω|) ∂P :=
            setIntegral_le_integral hrhs_int (Eventually.of_forall fun _ ↦ by positivity)
      _ = D * ∫ ω, |P[(fs n : Ω → ℝ) - f | m'] ω| ∂P +
            C * ∫ ω, |P[(gs n : Ω → ℝ) - g | m'] ω| ∂P := by
            rw [integral_add (integrable_condExp.abs.const_mul D)
              (integrable_condExp.abs.const_mul C), integral_const_mul, integral_const_mul]
      _ ≤ D * ∫ ω, |fs n ω - f ω| ∂P + C * ∫ ω, |gs n ω - g ω| ∂P :=
            add_le_add (mul_le_mul_of_nonneg_left (integral_abs_condExp_le ((fs n : Ω → ℝ) - f)) hD)
              (mul_le_mul_of_nonneg_left (integral_abs_condExp_le ((gs n : Ω → ℝ) - g)) hC)
  have h_eq : ∀ n, ∫ ω in A, P[fs n | m'] ω * P[gs n | m'] ω ∂P =
      ∫ ω in A, fs n ω * gs n ω ∂P := fun n ↦
    (setIntegral_congr_ae (hm' _ hA)
      ((condExp_simpleFunc_mul_simpleFunc hm' hm₁ hm₂ hCI (fs n) (gs n)).symm.mono
        fun _ h _ ↦ h)).trans
      (setIntegral_condExp hm' (integrable_simpleFunc_mul_simpleFunc hm₁ hm₂ (fs n) (gs n)) hA)
  simp_rw [h_eq] at h_rhs
  exact tendsto_nhds_unique h_rhs h_lhs

/-- **Conditional expectation factorization for conditionally independent bounded random variables**
(`CondIndepFun` form). -/
theorem CondIndepFun.condExp_mul_ae_eq_mul {Ω : Type*} {m' mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {hm' : m' ≤ mΩ}
    {f g : Ω → ℝ} (hfg : CondIndepFun m' hm' f g P) (hf : Measurable f) (hg : Measurable g)
    {C D : ℝ} (hf_bdd : ∀ᵐ ω ∂P, |f ω| ≤ C) (hg_bdd : ∀ᵐ ω ∂P, |g ω| ≤ D) :
    P[fun ω ↦ f ω * g ω | m'] =ᵐ[P] fun ω ↦ P[f | m'] ω * P[g | m'] ω :=
  CondIndep.condExp_mul_ae_eq_mul hm' hf.comap_le hg.comap_le
    ((condIndepFun_iff_condIndep m' hm' f g P).mp hfg)
    (comap_measurable f).stronglyMeasurable (comap_measurable g).stronglyMeasurable hf_bdd hg_bdd

/-- **Conditional expectation factorization for finite products of conditionally independent bounded
variables**: if `|X i| ≤ C i` a.e. for `i ∈ s`, then
`P[fun ω ↦ ∏ i ∈ s, X i ω | m'] =ᵐ[P] fun ω ↦ ∏ i ∈ s, P[X i | m'] ω`. -/
theorem iCondIndepFun.condExp_finset_prod_ae_eq_prod_of_ae_abs_le {Ω ι : Type*}
    {m' mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {hm' : m' ≤ mΩ} {X : ι → Ω → ℝ} (h_indep : iCondIndepFun m' hm' X P) (s : Finset ι)
    (hX : ∀ i ∈ s, Measurable (X i)) {C : ι → ℝ} (h_bdd : ∀ i ∈ s, ∀ᵐ ω ∂P, |X i ω| ≤ C i) :
    P[fun ω ↦ ∏ i ∈ s, X i ω | m'] =ᵐ[P] fun ω ↦ ∏ i ∈ s, P[X i | m'] ω := by
  classical
  let Y : s → Ω → ℝ := fun i ω ↦ X i.val ω
  have hY_indep : iCondIndepFun m' hm' Y P := Kernel.iIndepFun.precomp Subtype.coe_injective h_indep
  have hY_meas : ∀ i : s, Measurable (Y i) := fun i ↦ hX i.val i.property
  have hY_bdd : ∀ i : s, ∀ᵐ ω ∂P, |Y i ω| ≤ max (C i.val) 0 := fun i ↦
    (h_bdd i.val i.property).mono fun _ hω ↦ hω.trans (le_max_left _ _)
  have hsub : ∀ t : Finset s,
      P[fun ω ↦ ∏ i ∈ t, Y i ω | m'] =ᵐ[P] fun ω ↦ ∏ i ∈ t, P[Y i | m'] ω := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]; rw [condExp_const hm' (1 : ℝ)]
    | insert a t ha ih =>
      have hprod_ci : CondIndepFun m' hm' (∏ j ∈ t, Y j) (Y a) P :=
        hY_indep.condIndepFun_finsetProd_of_notMem hY_meas ha
      have hprod_fun : (∏ j ∈ t, Y j : Ω → ℝ) = fun ω ↦ ∏ j ∈ t, Y j ω := by
        ext ω; exact Finset.prod_apply ω t Y
      have hprod_meas : Measurable (∏ j ∈ t, Y j) := by
        rw [hprod_fun]; exact Finset.measurable_fun_prod t fun j _ ↦ hY_meas j
      have hprod_bdd : ∀ᵐ ω ∂P, |(∏ j ∈ t, Y j) ω| ≤ ∏ j ∈ t, max (C j.val) 0 := by
        filter_upwards [(Filter.eventually_all_finset t).2 fun j _ ↦ hY_bdd j] with ω hω
        rw [Finset.prod_apply, Finset.abs_prod]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) hω
      have hmul := hprod_ci.condExp_mul_ae_eq_mul hprod_meas (hY_meas a) hprod_bdd (hY_bdd a)
      rw [hprod_fun] at hmul
      have hprod_eq : (fun ω ↦ ∏ i ∈ insert a t, Y i ω) =
          fun ω ↦ (∏ j ∈ t, Y j ω) * Y a ω := by
        ext ω; rw [Finset.prod_insert ha, mul_comm]
      rw [hprod_eq]
      filter_upwards [hmul, ih] with ω hω hih
      rw [Finset.prod_insert ha, mul_comm, ← hih, hω]
  have huniv := hsub Finset.univ
  have h1 : (fun ω ↦ ∏ i ∈ s, X i ω) = fun ω ↦ ∏ i : s, Y i ω := by
    ext ω; exact (Finset.prod_coe_sort s (fun i ↦ X i ω)).symm
  have h2 : (fun ω ↦ ∏ i ∈ s, P[X i | m'] ω) = fun ω ↦ ∏ i : s, P[Y i | m'] ω := by
    ext ω; exact (Finset.prod_coe_sort s (fun i ↦ P[X i | m'] ω)).symm
  rwa [h1, h2]

/-- **Conditional expectation factorization for finite products of interval-bounded measurable
transforms**: if `f i (X i ω) ∈ [a, b]` a.e. for `i ∈ s`, then
`P[fun ω ↦ ∏ i ∈ s, f i (X i ω) | m'] =ᵐ[P] fun ω ↦ ∏ i ∈ s, P[fun ω' ↦ f i (X i ω') | m'] ω`. -/
theorem iCondIndepFun.condExp_finset_prod_ae_eq_prod_of_ae_mem_Icc {Ω ι : Type*}
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {m' mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {hm' : m' ≤ mΩ}
    {X : ∀ i, Ω → β i} (h_indep : iCondIndepFun m' hm' X P) (s : Finset ι)
    (hX : ∀ i ∈ s, Measurable (X i)) {f : ∀ i, β i → ℝ} (hf : ∀ i ∈ s, Measurable (f i))
    {a b : ℝ} (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂P, f i (X i ω) ∈ Set.Icc a b) :
    P[fun ω ↦ ∏ i ∈ s, f i (X i ω) | m'] =ᵐ[P]
      fun ω ↦ ∏ i ∈ s, P[fun ω' ↦ f i (X i ω') | m'] ω := by
  have h_comp : iCondIndepFun m' hm' (fun (i : s) (ω : Ω) ↦ f i.val (X i.val ω)) P :=
    (Kernel.iIndepFun.precomp Subtype.coe_injective h_indep).comp
      (fun i : s ↦ f i.val) (fun i ↦ hf i.val i.property)
  have h_fac := h_comp.condExp_finset_prod_ae_eq_prod_of_ae_abs_le Finset.univ
    (fun i _ ↦ (hf i.val i.property).comp (hX i.val i.property)) (C := fun _ ↦ max |a| |b|)
    fun i _ ↦ (h_mem i.val i.property).mono fun ω hω ↦ abs_le.2
      ⟨by linarith [neg_abs_le a, abs_nonneg b, hω.1, le_max_left |a| |b|],
        by linarith [le_abs_self b, abs_nonneg a, hω.2, le_max_right |a| |b|]⟩
  have h1 : (fun ω ↦ ∏ i ∈ s, f i (X i ω)) =
      fun ω ↦ ∏ i : s, f i.val (X i.val ω) := by
    ext ω; exact (Finset.prod_coe_sort s (fun i ↦ f i (X i ω))).symm
  have h2 : (fun ω ↦ ∏ i ∈ s, P[fun ω' ↦ f i (X i ω') | m'] ω) =
      fun ω ↦ ∏ i : s, P[fun ω' ↦ f i.val (X i.val ω') | m'] ω := by
    ext ω; exact (Finset.prod_coe_sort s (fun i ↦ P[fun ω' ↦ f i (X i ω') | m'] ω)).symm
  rwa [h1, h2]

end Factorization

/-! ### Conditional MGF bounds for conditionally independent `[0, B]` sums -/

section ConditionalMGF

private lemma ae_sum_mem_Icc_of_ae_mem_Icc {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ι → Ω → ℝ} {s : Finset ι} {B : ℝ}
    (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc 0 B) :
    ∀ᵐ ω ∂P, ∑ i ∈ s, X i ω ∈ Set.Icc 0 (s.card * B) := by
  filter_upwards [(Filter.eventually_all_finset s).2 h_mem] with ω hω
  refine ⟨Finset.sum_nonneg fun i hi ↦ (hω i hi).1, ?_⟩
  simpa using Finset.sum_le_card_nsmul s (fun i ↦ X i ω) B fun i hi ↦ (hω i hi).2

private lemma integrable_exp_mul_sum_div_of_ae_mem_Icc {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {X : ι → Ω → ℝ} {s : Finset ι}
    (hX : ∀ i ∈ s, Measurable (X i)) {B : ℝ} (hB : 0 < B)
    (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc 0 B) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * (∑ i ∈ s, X i ω / B))) P := by
  have hS_meas : Measurable (fun ω ↦ ∑ i ∈ s, X i ω / B) :=
    Finset.measurable_sum s fun i hi ↦ (hX i hi).div_const B
  refine Integrable.of_bound (Real.measurable_exp.comp (hS_meas.const_mul t)).aestronglyMeasurable
    (Real.exp (|t| * (s.card : ℝ))) ?_
  filter_upwards [ae_sum_mem_Icc_of_ae_mem_Icc h_mem] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp, ← Finset.sum_div]
  have hsum_nn : 0 ≤ (∑ i ∈ s, X i ω) / B := div_nonneg hω.1 hB.le
  have hsum_le : (∑ i ∈ s, X i ω) / B ≤ (s.card : ℝ) := (div_le_iff₀ hB).mpr hω.2
  calc
    t * ((∑ i ∈ s, X i ω) / B) ≤ |t| * ((∑ i ∈ s, X i ω) / B) :=
      mul_le_mul_of_nonneg_right (le_abs_self t) hsum_nn
    _ ≤ |t| * (s.card : ℝ) := mul_le_mul_of_nonneg_left hsum_le (abs_nonneg t)

private lemma ae_mem_Icc_div_of_ae_mem_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Y : Ω → ℝ} {B : ℝ} (hB : 0 < B) (h_mem : ∀ᵐ ω ∂P, Y ω ∈ Set.Icc 0 B) :
    ∀ᵐ ω ∂P, Y ω / B ∈ Set.Icc (0 : ℝ) 1 :=
  h_mem.mono fun _ hω ↦ ⟨div_nonneg hω.1 hB.le, (div_le_one hB).mpr hω.2⟩

private lemma integrable_exp_sum_condExp_div {Ω ι : Type*} {m' mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (hm' : m' ≤ mΩ) {X : ι → Ω → ℝ} (s : Finset ι) {B : ℝ}
    (hB : 0 < B) (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc 0 B) (t : ℝ) :
    Integrable (fun ω ↦
      Real.exp ((Real.exp t - 1) * ∑ i ∈ s, P[fun ω' ↦ X i ω' / B | m'] ω)) P := by
  have hce_meas : Measurable (fun ω ↦ ∑ i ∈ s, P[fun ω' ↦ X i ω' / B | m'] ω) :=
    Finset.measurable_sum s fun i _ ↦
      ((stronglyMeasurable_condExp (m := m') (μ := P)
        (f := fun ω' ↦ X i ω' / B)).mono hm').measurable
  refine Integrable.of_bound
    (Real.measurable_exp.comp (hce_meas.const_mul (Real.exp t - 1))).aestronglyMeasurable
    (Real.exp (|Real.exp t - 1| * (s.card : ℝ))) ?_
  have hbdd_i : ∀ i ∈ s, ∀ᵐ ω ∂P, |P[fun ω' ↦ X i ω' / B | m'] ω| ≤ 1 := fun i hi ↦ by
    refine ae_bdd_abs_condExp_of_ae_bdd_abs ?_
    filter_upwards [ae_mem_Icc_div_of_ae_mem_Icc hB (h_mem i hi)] with ω hω
    rw [abs_of_nonneg hω.1]; exact hω.2
  filter_upwards [(Filter.eventually_all_finset s).2 hbdd_i] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  calc
    (Real.exp t - 1) * ∑ i ∈ s, P[fun ω' ↦ X i ω' / B | m'] ω
      ≤ |(Real.exp t - 1) * ∑ i ∈ s, P[fun ω' ↦ X i ω' / B | m'] ω| := le_abs_self _
    _ = |Real.exp t - 1| * |∑ i ∈ s, P[fun ω' ↦ X i ω' / B | m'] ω| := abs_mul _ _
    _ ≤ |Real.exp t - 1| * (s.card : ℝ) := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum hω).trans (by simp))

private lemma sum_condExp_div_ae_eq_condExp_sum_div {Ω ι : Type*} {m' mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {X : ι → Ω → ℝ} {s : Finset ι}
    (hX : ∀ i ∈ s, Measurable (X i)) (B : ℝ)
    (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc 0 B) :
    (fun ω ↦ ∑ i ∈ s, P[fun ω' ↦ X i ω' / B | m'] ω) =ᵐ[P]
      fun ω ↦ P[fun ω' ↦ ∑ i ∈ s, X i ω' | m'] ω / B := by
  have hX_div_int : ∀ i ∈ s, Integrable (fun ω ↦ X i ω / B) P := fun i hi ↦
    (Integrable.of_mem_Icc 0 B (hX i hi).aemeasurable (h_mem i hi)).div_const B
  have hsum_div : (fun ω ↦ ∑ i ∈ s, X i ω / B) = B⁻¹ • (fun ω ↦ ∑ i ∈ s, X i ω) := by
    ext ω; simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]; rw [← Finset.sum_mul, mul_comm]
  have hsum_fn : (∑ i ∈ s, fun ω ↦ X i ω / B) = fun ω ↦ ∑ i ∈ s, X i ω / B := by
    ext ω; simp [Finset.sum_apply]
  have h1 : (fun ω ↦ ∑ i ∈ s, P[fun ω' ↦ X i ω' / B | m'] ω) =ᵐ[P]
      P[fun ω ↦ ∑ i ∈ s, X i ω / B | m'] := by
    have h := (condExp_finsetSum hX_div_int m').symm
    rw [hsum_fn] at h
    filter_upwards [h] with ω hω
    simpa [Finset.sum_apply] using hω
  have h2 : P[fun ω ↦ ∑ i ∈ s, X i ω / B | m'] =ᵐ[P]
      fun ω ↦ P[fun ω' ↦ ∑ i ∈ s, X i ω' | m'] ω / B := by
    rw [hsum_div]
    filter_upwards [condExp_smul (m := m') (μ := P) B⁻¹ (fun ω ↦ ∑ i ∈ s, X i ω)] with ω hω
    simpa [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm] using hω
  exact h1.trans h2

/-- **Pointwise conditional MGF bound for conditionally independent `[0, B]` sums**. -/
theorem iCondIndepFun.condExp_exp_mul_sum_div_le {Ω ι : Type*}
    {m' mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {hm' : m' ≤ mΩ} {X : ι → Ω → ℝ} (h_indep : iCondIndepFun m' hm' X P) (s : Finset ι)
    (hX : ∀ i ∈ s, Measurable (X i)) {B : ℝ} (hB : 0 < B)
    (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc 0 B) (t : ℝ) :
    P[fun ω ↦ Real.exp (t * (∑ i ∈ s, X i ω / B)) | m'] ≤ᵐ[P]
      fun ω ↦ Real.exp ((Real.exp t - 1) * (∑ i ∈ s, P[fun ω' ↦ X i ω' / B | m'] ω)) := by
  have hexp_eq : (fun ω ↦ Real.exp (t * (∑ i ∈ s, X i ω / B))) =
      fun ω ↦ ∏ i ∈ s, Real.exp (t * (X i ω / B)) := by
    ext ω; rw [Finset.mul_sum, Real.exp_sum]
  have hf_meas : ∀ _i ∈ s, Measurable (fun x : ℝ ↦ Real.exp (t * (x / B))) := fun _ _ ↦
    Real.measurable_exp.comp ((measurable_id.div_const B).const_mul t)
  have hf_mem : ∀ i ∈ s, ∀ᵐ ω ∂P, Real.exp (t * (X i ω / B)) ∈ Set.Icc (0 : ℝ) (Real.exp |t|) :=
    fun i hi ↦ (ae_mem_Icc_div_of_ae_mem_Icc hB (h_mem i hi)).mono fun ω hω ↦
      ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr
        ((mul_le_mul_of_nonneg_right (le_abs_self t) hω.1).trans
          (by simpa using mul_le_mul_of_nonneg_left hω.2 (abs_nonneg t)))⟩
  have hfac := h_indep.condExp_finset_prod_ae_eq_prod_of_ae_mem_Icc s hX hf_meas hf_mem
  have hsingle : ∀ i ∈ s, ∀ᵐ ω ∂P,
      0 ≤ P[fun ω' ↦ Real.exp (t * (X i ω' / B)) | m'] ω ∧
        P[fun ω' ↦ Real.exp (t * (X i ω' / B)) | m'] ω ≤
          Real.exp ((Real.exp t - 1) * P[fun ω' ↦ X i ω' / B | m'] ω) := by
    intro i hi
    have hdiv_int : Integrable (fun ω ↦ X i ω / B) P :=
      (Integrable.of_mem_Icc 0 B (hX i hi).aemeasurable (h_mem i hi)).div_const B
    have hexp_int : Integrable (fun ω ↦ Real.exp (t * (X i ω / B))) P :=
      Integrable.of_bound
        (Real.measurable_exp.comp (((hX i hi).div_const B).const_mul t)).aestronglyMeasurable
        (Real.exp |t|) ((hf_mem i hi).mono fun _ hω ↦ by rw [Real.norm_of_nonneg hω.1]; exact hω.2)
    have hmono := condExp_mono (m := m') hexp_int
      ((integrable_const (1 : ℝ)).add (hdiv_int.const_mul (Real.exp t - 1)))
      ((ae_mem_Icc_div_of_ae_mem_Icc hB (h_mem i hi)).mono fun _ hω ↦ by
        dsimp only [Pi.add_apply]
        linarith [exp_mul_le_one_add_mul_exp_sub_one hω t])
    have hadd := condExp_add (integrable_const (1 : ℝ)) (hdiv_int.const_mul (Real.exp t - 1)) m'
    rw [condExp_const hm'] at hadd
    filter_upwards [condExp_nonneg (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
      hmono, hadd, condExp_smul (m := m') (μ := P) (Real.exp t - 1) (fun ω ↦ X i ω / B)]
      with ω h0 h1 h2 h3
    change P[fun ω' ↦ (Real.exp t - 1) * (X i ω' / B) | m'] ω =
      (Real.exp t - 1) * P[fun ω' ↦ X i ω' / B | m'] ω at h3
    rw [h2, Pi.add_apply, h3] at h1
    exact ⟨h0, h1.trans (by
      linarith [Real.add_one_le_exp ((Real.exp t - 1) * P[fun ω' ↦ X i ω' / B | m'] ω)])⟩
  rw [hexp_eq]
  filter_upwards [hfac, (Filter.eventually_all_finset s).2 hsingle] with ω hω_fac hω_all
  rw [hω_fac]
  calc
    ∏ i ∈ s, P[fun ω' ↦ Real.exp (t * (X i ω' / B)) | m'] ω
      ≤ ∏ i ∈ s, Real.exp ((Real.exp t - 1) * P[fun ω' ↦ X i ω' / B | m'] ω) :=
        Finset.prod_le_prod₀ (fun i hi ↦ (hω_all i hi).1) fun i hi ↦ (hω_all i hi).2
    _ = Real.exp ((Real.exp t - 1) * ∑ i ∈ s, P[fun ω' ↦ X i ω' / B | m'] ω) := by
        rw [← Real.exp_sum, Finset.mul_sum]

/-- **Event-integrated conditional MGF bound for conditionally independent `[0, B]` sums**. -/
theorem iCondIndepFun.setIntegral_exp_mul_sum_div_le {Ω ι : Type*}
    {m' mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {hm' : m' ≤ mΩ} {X : ι → Ω → ℝ} (h_indep : iCondIndepFun m' hm' X P) (s : Finset ι)
    (hX : ∀ i ∈ s, Measurable (X i)) {B : ℝ} (hB : 0 < B)
    (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc 0 B) {A : Set Ω} (hA : MeasurableSet[m'] A)
    (t : ℝ) :
    ∫ ω in A, Real.exp (t * (∑ i ∈ s, X i ω / B)) ∂P ≤
      ∫ ω in A, Real.exp ((Real.exp t - 1) * (∑ i ∈ s, P[fun ω' ↦ X i ω' / B | m'] ω)) ∂P := by
  have hint_lhs := integrable_exp_mul_sum_div_of_ae_mem_Icc hX hB h_mem t
  have hint_rhs := integrable_exp_sum_condExp_div hm' s hB h_mem t
  rw [← setIntegral_condExp hm' hint_lhs hA]
  exact setIntegral_mono_ae_restrict integrable_condExp.integrableOn hint_rhs.integrableOn
    (ae_restrict_of_ae (h_indep.condExp_exp_mul_sum_div_le s hX hB h_mem t))

private lemma setIntegral_exp_mul_sum_div_le_of_cond_bound {Ω ι : Type*}
    {m' mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {hm' : m' ≤ mΩ} {X : ι → Ω → ℝ} (h_indep : iCondIndepFun m' hm' X P) (s : Finset ι)
    (hX : ∀ i ∈ s, Measurable (X i)) {B : ℝ} (hB : 0 < B)
    (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc 0 B) {A : Set Ω} (hA : MeasurableSet[m'] A)
    {μ t : ℝ} (hcond : ∀ ω ∈ A,
      (Real.exp t - 1) * (P[fun ω' ↦ ∑ i ∈ s, X i ω' | m'] ω / B) ≤
        (Real.exp t - 1) * (μ / B)) :
    ∫ ω in A, Real.exp (t * (∑ i ∈ s, X i ω / B)) ∂P ≤
      P.real A * Real.exp ((Real.exp t - 1) * (μ / B)) := by
  have hint_rhs := integrable_exp_sum_condExp_div hm' s hB h_mem t
  have hsum_eq := sum_condExp_div_ae_eq_condExp_sum_div (m' := m') hX B h_mem
  have hbound : ∀ᵐ ω ∂P.restrict A,
      Real.exp ((Real.exp t - 1) * (∑ i ∈ s, P[fun ω' ↦ X i ω' / B | m'] ω)) ≤
        Real.exp ((Real.exp t - 1) * (μ / B)) := by
    rw [ae_restrict_iff' (hm' _ hA)]
    filter_upwards [hsum_eq] with ω hω_eq hωA
    rw [hω_eq, Real.exp_le_exp]
    exact hcond ω hωA
  calc
    ∫ ω in A, Real.exp (t * (∑ i ∈ s, X i ω / B)) ∂P
      ≤ ∫ ω in A, Real.exp ((Real.exp t - 1) * (∑ i ∈ s, P[fun ω' ↦ X i ω' / B | m'] ω)) ∂P :=
        h_indep.setIntegral_exp_mul_sum_div_le s hX hB h_mem hA t
    _ ≤ ∫ _ω in A, Real.exp ((Real.exp t - 1) * (μ / B)) ∂P :=
        setIntegral_mono_ae_restrict hint_rhs.integrableOn integrableOn_const hbound
    _ = P.real A * Real.exp ((Real.exp t - 1) * (μ / B)) := by
        rw [setIntegral_const, smul_eq_mul]

end ConditionalMGF

/-! ### Shared Markov splitting and quantile rate helpers -/

section TailHelpers

private lemma measureReal_inter_le_exp_of_setIntegral_exp_mul_le {Ω ι : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    {s : Finset ι} {B : ℝ} {A E : Set Ω} (hA : MeasurableSet A) (hE : MeasurableSet E)
    (hAE : E ⊆ A) {t θ : ℝ} (ht_dom : ∀ ω ∈ E, t * (θ / B) ≤ t * (∑ i ∈ s, X i ω / B))
    (hint : Integrable (fun ω ↦ Real.exp (t * (∑ i ∈ s, X i ω / B))) P) {M : ℝ}
    (hM : ∫ ω in A, Real.exp (t * (∑ i ∈ s, X i ω / B)) ∂P ≤ P.real A * M) (hM_nn : 0 ≤ M) :
    P.real E ≤ Real.exp (-t * (θ / B)) * M := by
  have h1 : P.real E = ∫ _ω in E, (1 : ℝ) ∂P := by rw [setIntegral_const, smul_eq_mul, mul_one]
  have h2 : ∫ _ω in E, (1 : ℝ) ∂P ≤
      ∫ ω in E, Real.exp (-t * (θ / B)) * Real.exp (t * (∑ i ∈ s, X i ω / B)) ∂P :=
    setIntegral_mono_on integrableOn_const (hint.const_mul _).integrableOn hE fun ω hω ↦ by
      calc (1 : ℝ) = Real.exp (-t * (θ / B)) * Real.exp (t * (θ / B)) := by
            rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
        _ ≤ Real.exp (-t * (θ / B)) * Real.exp (t * (∑ i ∈ s, X i ω / B)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (ht_dom ω hω))
              (Real.exp_pos _).le
  have hint' : Integrable
      (fun ω ↦ Real.exp (-t * (θ / B)) * Real.exp (t * (∑ i ∈ s, X i ω / B))) P :=
    hint.const_mul _
  have h3 : ∫ ω in E, Real.exp (-t * (θ / B)) * Real.exp (t * (∑ i ∈ s, X i ω / B)) ∂P ≤
      ∫ ω in A, Real.exp (-t * (θ / B)) * Real.exp (t * (∑ i ∈ s, X i ω / B)) ∂P := by
    rw [← integral_indicator hE, ← integral_indicator hA]
    exact integral_mono (hint'.indicator hE) (hint'.indicator hA) fun ω ↦
      Set.indicator_le_indicator_of_subset hAE
        (fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) ω
  have h4 : ∫ ω in A, Real.exp (-t * (θ / B)) * Real.exp (t * (∑ i ∈ s, X i ω / B)) ∂P =
      Real.exp (-t * (θ / B)) * ∫ ω in A, Real.exp (t * (∑ i ∈ s, X i ω / B)) ∂P :=
    integral_const_mul _ _
  calc P.real E ≤
      Real.exp (-t * (θ / B)) * ∫ ω in A, Real.exp (t * (∑ i ∈ s, X i ω / B)) ∂P := by
        linarith [h1, h2, h3, h4]
    _ ≤ Real.exp (-t * (θ / B)) * (P.real A * M) :=
        mul_le_mul_of_nonneg_left hM (Real.exp_pos _).le
    _ ≤ Real.exp (-t * (θ / B)) * M := by
        gcongr; exact mul_le_of_le_one_left hM_nn measureReal_le_one

private lemma measureReal_le_add_of_compl_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {E A : Set Ω} {b δ : ℝ}
    (hAE : P.real (A ∩ E) ≤ b) (hδ : P.real Aᶜ ≤ δ) : P.real E ≤ b + δ := by
  classical
  have hcov : E ⊆ (A ∩ E) ∪ Aᶜ := fun ω hω ↦
    if hωA : ω ∈ A then Or.inl ⟨hωA, hω⟩ else Or.inr hωA
  exact (measureReal_mono hcov).trans ((measureReal_union_le _ _).trans (add_le_add hAE hδ))

private lemma exp_neg_bernstein_quantile_le {B μ δ : ℝ} (hB : 0 < B) (hμ : 0 < μ) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) :
    let ε := (2 * Real.sqrt (B * μ * Real.log (1 / δ)) + 2 * B * Real.log (1 / δ)) / μ
    Real.exp (-(μ / B) * ε ^ 2 / (2 + 2 * ε / 3)) ≤ δ := by
  intro ε
  set L : ℝ := Real.log (1 / δ)
  have hL : 0 ≤ L := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have hε : 0 ≤ ε := by positivity
  have hdiv : (μ / B) * ε ^ 2 / (2 + ε) ≤ (μ / B) * ε ^ 2 / (2 + 2 * ε / 3) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hL_le : L ≤ (μ / B) * ε ^ 2 / (2 + ε) := by
    by_cases hε2 : ε ≤ 2
    · have hge : 2 * Real.sqrt (B * μ * L) / μ ≤ ε :=
        div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hμ.le
      have hsq : (2 * Real.sqrt (B * μ * L) / μ) ^ 2 ≤ ε ^ 2 :=
        pow_le_pow_left₀ (by positivity) hge 2
      have hsq_eq : (μ / B) * (2 * Real.sqrt (B * μ * L) / μ) ^ 2 / 4 = L := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hB.ne', hμ.ne']; ring
      calc L = (μ / B) * (2 * Real.sqrt (B * μ * L) / μ) ^ 2 / 4 := hsq_eq.symm
        _ ≤ (μ / B) * ε ^ 2 / 4 := by gcongr
        _ ≤ (μ / B) * ε ^ 2 / (2 + ε) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    · have hε_gt : 2 < ε := lt_of_not_ge hε2
      have hge : 2 * B * L / μ ≤ ε :=
        div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hμ.le
      calc L = (μ / B) * (2 * B * L / μ) / 2 := by field_simp [hB.ne', hμ.ne']
        _ ≤ (μ / B) * ε / 2 := by gcongr
        _ = (μ / B) * ε ^ 2 / (2 * ε) := by
            rw [sq]; field_simp [hB.ne', (by linarith : (0 : ℝ) < ε).ne']
        _ ≤ (μ / B) * ε ^ 2 / (2 + ε) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hexp_le : -(μ / B) * ε ^ 2 / (2 + 2 * ε / 3) ≤ -L := by
    rw [show -(μ / B) * ε ^ 2 / (2 + 2 * ε / 3) = -((μ / B) * ε ^ 2 / (2 + 2 * ε / 3)) by ring]
    linarith [hL_le.trans hdiv]
  exact (Real.exp_le_exp.mpr hexp_le).trans_eq (by
    dsimp only [L]; rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ0])

private lemma sqrt_div_mul_eq_sqrt {B L μ : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (hμ : 0 < μ) :
    Real.sqrt (2 * B * L / μ) * μ = Real.sqrt (2 * B * μ * L) := by
  calc Real.sqrt (2 * B * L / μ) * μ
      = Real.sqrt (2 * B * L / μ) * Real.sqrt (μ ^ 2) := by rw [Real.sqrt_sq hμ.le]
    _ = Real.sqrt (2 * B * L / μ * μ ^ 2) := (Real.sqrt_mul (by positivity) (μ ^ 2)).symm
    _ = Real.sqrt (2 * B * μ * L) := by congr 1; field_simp [hμ.ne']

end TailHelpers

/-! ### Upper-tail conditional multiplicative Chernoff bounds -/

namespace iCondIndepFun

variable {Ω ι : Type*} {m' mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {P : Measure Ω}
  {hm' : m' ≤ mΩ} {X : ι → Ω → ℝ}

omit [StandardBorelSpace Ω] in
private lemma measurableSet_sum {s : Finset ι} (hX : ∀ i ∈ s, Measurable (X i)) :
    Measurable (fun ω ↦ ∑ i ∈ s, X i ω) :=
  Finset.measurable_sum s hX

/-- **Upper-tail Bennett-rate conditional multiplicative Chernoff bound** (weak threshold `≤`). -/
theorem measureReal_sum_ge_one_add_mul_le_exp_bennettRate_add [IsProbabilityMeasure P]
    (h_indep : iCondIndepFun m' hm' X P) {s : Finset ι} (hX : ∀ i ∈ s, Measurable (X i))
    {B : ℝ} (hB : 0 < B) (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc 0 B)
    {μ_plus δ_plus ε : ℝ} (hε : 0 ≤ ε)
    (hδ_plus : P.real {ω | μ_plus < P[fun ω' ↦ ∑ i ∈ s, X i ω' | m'] ω} ≤ δ_plus) :
    P.real {ω | (1 + ε) * μ_plus ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-(μ_plus / B) * bennettRate ε) + δ_plus := by
  set S : Ω → ℝ := fun ω ↦ ∑ i ∈ s, X i ω
  set A : Set Ω := {ω | P[S | m'] ω ≤ μ_plus}
  set E : Set Ω := {ω | (1 + ε) * μ_plus ≤ S ω}
  have hA_m' : MeasurableSet[m'] A :=
    measurableSet_le stronglyMeasurable_condExp.measurable measurable_const
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const (measurableSet_sum hX)
  have hAc : Aᶜ = {ω | μ_plus < P[S | m'] ω} := by ext ω; simp [A]
  set t : ℝ := Real.log (1 + ε)
  have ht : 0 ≤ t := Real.log_nonneg (by linarith)
  have hmgf := setIntegral_exp_mul_sum_div_le_of_cond_bound h_indep s hX hB h_mem hA_m'
    (fun _ hω ↦ mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hω hB.le)
      (sub_nonneg.mpr (Real.one_le_exp ht)))
  have hAE : P.real (A ∩ E) ≤ Real.exp (-(μ_plus / B) * bennettRate ε) := by
    have hbound := measureReal_inter_le_exp_of_setIntegral_exp_mul_le (hm' _ hA_m')
      ((hm' _ hA_m').inter hE_meas) Set.inter_subset_left (t := t) (θ := (1 + ε) * μ_plus)
      (fun ω hω ↦ by
        rw [← Finset.sum_div]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hω.2 hB.le) ht)
      (integrable_exp_mul_sum_div_of_ae_mem_Icc hX hB h_mem t) hmgf (Real.exp_pos _).le
    refine hbound.trans_eq ?_
    rw [← Real.exp_add]; congr 1; dsimp only [t]
    rw [Real.exp_log (by linarith : 0 < 1 + ε), bennettRate_def]; ring
  exact measureReal_le_add_of_compl_le hAE (hAc ▸ hδ_plus)

/-- **Upper-tail Bennett-rate conditional multiplicative Chernoff bound** (strict threshold `<`). -/
theorem measureReal_sum_gt_one_add_mul_le_exp_bennettRate_add [IsProbabilityMeasure P]
    (h_indep : iCondIndepFun m' hm' X P) {s : Finset ι} (hX : ∀ i ∈ s, Measurable (X i))
    {B : ℝ} (hB : 0 < B) (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc 0 B)
    {μ_plus δ_plus ε : ℝ} (hε : 0 ≤ ε)
    (hδ_plus : P.real {ω | μ_plus < P[fun ω' ↦ ∑ i ∈ s, X i ω' | m'] ω} ≤ δ_plus) :
    P.real {ω | (1 + ε) * μ_plus < ∑ i ∈ s, X i ω} ≤
      Real.exp (-(μ_plus / B) * bennettRate ε) + δ_plus :=
  (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ hω ↦ le_of_lt hω)).trans
    (h_indep.measureReal_sum_ge_one_add_mul_le_exp_bennettRate_add hX hB h_mem hε hδ_plus)

/-- **Upper-tail rational Bernstein conditional multiplicative Chernoff bound** (weak threshold). -/
theorem measureReal_sum_ge_one_add_mul_le_exp_add [IsProbabilityMeasure P]
    (h_indep : iCondIndepFun m' hm' X P) {s : Finset ι} (hX : ∀ i ∈ s, Measurable (X i))
    {B : ℝ} (hB : 0 < B) (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc 0 B)
    {μ_plus δ_plus ε : ℝ} (hμ : 0 ≤ μ_plus) (hε : 0 ≤ ε)
    (hδ_plus : P.real {ω | μ_plus < P[fun ω' ↦ ∑ i ∈ s, X i ω' | m'] ω} ≤ δ_plus) :
    P.real {ω | (1 + ε) * μ_plus ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-(μ_plus / B) * ε ^ 2 / (2 + 2 * ε / 3)) + δ_plus := by
  refine (h_indep.measureReal_sum_ge_one_add_mul_le_exp_bennettRate_add hX hB h_mem hε
    hδ_plus).trans ?_
  gcongr
  have hrate := mul_le_mul_of_nonneg_left (bernstein_rate_le_bennettRate hε) (div_nonneg hμ hB.le)
  have hden1 : (2 * (1 + ε / 3) : ℝ) ≠ 0 := by positivity
  have hden2 : (2 + 2 * ε / 3 : ℝ) ≠ 0 := by positivity
  rw [show (μ_plus / B) * (ε ^ 2 / (2 * (1 + ε / 3))) =
      (μ_plus / B) * ε ^ 2 / (2 + 2 * ε / 3) by field_simp [hB.ne', hden1, hden2]] at hrate
  rw [show -(μ_plus / B) * ε ^ 2 / (2 + 2 * ε / 3) =
      -((μ_plus / B) * ε ^ 2 / (2 + 2 * ε / 3)) by ring]
  linarith

/-- **Upper-tail rational Bernstein conditional multiplicative Chernoff bound** (strict). -/
theorem measureReal_sum_gt_one_add_mul_le_exp_add [IsProbabilityMeasure P]
    (h_indep : iCondIndepFun m' hm' X P) {s : Finset ι} (hX : ∀ i ∈ s, Measurable (X i))
    {B : ℝ} (hB : 0 < B) (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc 0 B)
    {μ_plus δ_plus ε : ℝ} (hμ : 0 ≤ μ_plus) (hε : 0 ≤ ε)
    (hδ_plus : P.real {ω | μ_plus < P[fun ω' ↦ ∑ i ∈ s, X i ω' | m'] ω} ≤ δ_plus) :
    P.real {ω | (1 + ε) * μ_plus < ∑ i ∈ s, X i ω} ≤
      Real.exp (-(μ_plus / B) * ε ^ 2 / (2 + 2 * ε / 3)) + δ_plus :=
  (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ hω ↦ le_of_lt hω)).trans
    (h_indep.measureReal_sum_ge_one_add_mul_le_exp_add hX hB h_mem hμ hε hδ_plus)

/-- **Upper-tail quantile conditional multiplicative Chernoff bound** (weak threshold `≤`). -/
theorem measureReal_sum_ge_add_sqrt_add_le_add [IsProbabilityMeasure P]
    (h_indep : iCondIndepFun m' hm' X P) {s : Finset ι} (hX : ∀ i ∈ s, Measurable (X i))
    {B : ℝ} (hB : 0 < B) (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc 0 B)
    {μ_plus δ_plus δ : ℝ} (hμ : 0 ≤ μ_plus) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ_plus : P.real {ω | μ_plus < P[fun ω' ↦ ∑ i ∈ s, X i ω' | m'] ω} ≤ δ_plus) :
    P.real {ω | μ_plus + 2 * Real.sqrt (B * μ_plus * Real.log (1 / δ)) +
        2 * B * Real.log (1 / δ) ≤ ∑ i ∈ s, X i ω} ≤ δ + δ_plus := by
  rcases hδ1.eq_or_lt with rfl | hδ_lt
  · exact measureReal_le_one.trans (by linarith [measureReal_nonneg.trans hδ_plus])
  · rcases hμ.eq_or_lt with rfl | hμ_pos
    · set A : Set Ω := {ω | P[fun ω' ↦ ∑ i ∈ s, X i ω' | m'] ω ≤ 0}
      set E : Set Ω := {ω | 0 + 2 * Real.sqrt (B * 0 * Real.log (1 / δ)) +
        2 * B * Real.log (1 / δ) ≤ ∑ i ∈ s, X i ω}
      have hA_m' : MeasurableSet[m'] A :=
        measurableSet_le stronglyMeasurable_condExp.measurable measurable_const
      have hAc : Aᶜ = {ω | 0 < P[fun ω' ↦ ∑ i ∈ s, X i ω' | m'] ω} := by ext ω; simp [A]
      have hS_int : Integrable (fun ω ↦ ∑ i ∈ s, X i ω) P :=
        integrable_finsetSum s fun i hi ↦
          Integrable.of_mem_Icc 0 B (hX i hi).aemeasurable (h_mem i hi)
      have hS_nn : ∀ᵐ ω ∂P, 0 ≤ ∑ i ∈ s, X i ω :=
        (ae_sum_mem_Icc_of_ae_mem_Icc h_mem).mono fun _ hω ↦ hω.1
      have hAE_zero : ∫ ω in A, ∑ i ∈ s, X i ω ∂P = 0 := by
        refine le_antisymm ?_ (setIntegral_nonneg_of_ae_restrict (ae_restrict_le hS_nn))
        rw [← setIntegral_condExp hm' hS_int hA_m']
        refine setIntegral_nonpos_of_ae_restrict ?_
        change ∀ᵐ ω ∂P.restrict A, P[fun ω' ↦ ∑ i ∈ s, X i ω' | m'] ω ≤ 0
        rw [ae_restrict_iff' (hm' _ hA_m')]; exact Eventually.of_forall fun _ hω ↦ hω
      have hS_ae0 := (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_le hS_nn)
        hS_int.integrableOn).mp hAE_zero
      have hthr_pos : 0 < 2 * B * Real.log (1 / δ) :=
        mul_pos (by positivity) (Real.log_pos ((one_lt_div hδ0).mpr hδ_lt))
      have hAE_null : P (A ∩ E) = 0 := by
        refine measure_mono_null (fun ω ⟨hωA, hωE⟩ ↦ ?_)
          (ae_iff.1 ((ae_restrict_iff' (hm' _ hA_m')).mp hS_ae0))
        simp only [Set.mem_ofPred_eq, not_imp, E] at hωE ⊢
        refine ⟨hωA, fun h0 ↦ ?_⟩
        simp only [Pi.zero_apply] at h0; rw [h0] at hωE
        simp only [mul_zero, zero_mul, Real.sqrt_zero, zero_add] at hωE; linarith
      exact measureReal_le_add_of_compl_le
        (by rw [measureReal_def, hAE_null, ENNReal.toReal_zero]; exact hδ0.le) (hAc ▸ hδ_plus)
    · set L : ℝ := Real.log (1 / δ)
      set ε : ℝ := (2 * Real.sqrt (B * μ_plus * L) + 2 * B * L) / μ_plus
      have hL : 0 ≤ L := Real.log_nonneg ((one_le_div hδ0).mpr hδ_lt.le)
      rw [show μ_plus + 2 * Real.sqrt (B * μ_plus * L) + 2 * B * L = (1 + ε) * μ_plus by
        dsimp only [ε]; field_simp [hμ_pos.ne']; ring]
      exact (h_indep.measureReal_sum_ge_one_add_mul_le_exp_add hX hB h_mem hμ_pos.le
        (by positivity : 0 ≤ ε) hδ_plus).trans
        (add_le_add_left (exp_neg_bernstein_quantile_le hB hμ_pos hδ0 hδ_lt.le) _)

/-- **Upper-tail quantile conditional multiplicative Chernoff bound** (strict threshold `<`). -/
theorem measureReal_sum_gt_add_sqrt_add_le_add [IsProbabilityMeasure P]
    (h_indep : iCondIndepFun m' hm' X P) {s : Finset ι} (hX : ∀ i ∈ s, Measurable (X i))
    {B : ℝ} (hB : 0 < B) (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc 0 B)
    {μ_plus δ_plus δ : ℝ} (hμ : 0 ≤ μ_plus) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ_plus : P.real {ω | μ_plus < P[fun ω' ↦ ∑ i ∈ s, X i ω' | m'] ω} ≤ δ_plus) :
    P.real {ω | μ_plus + 2 * Real.sqrt (B * μ_plus * Real.log (1 / δ)) +
        2 * B * Real.log (1 / δ) < ∑ i ∈ s, X i ω} ≤ δ + δ_plus :=
  (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ hω ↦ le_of_lt hω)).trans
    (h_indep.measureReal_sum_ge_add_sqrt_add_le_add hX hB h_mem hμ hδ0 hδ1 hδ_plus)

end iCondIndepFun

/-! ### Lower-tail conditional multiplicative Chernoff bounds -/

namespace iCondIndepFun

variable {Ω ι : Type*} {m' mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {P : Measure Ω}
  {hm' : m' ≤ mΩ} {X : ι → Ω → ℝ}

/-- **Lower-tail Bennett-rate conditional multiplicative Chernoff bound** (weak threshold `≤`). -/
theorem measureReal_sum_le_one_sub_mul_le_exp_bennettRate_add [IsProbabilityMeasure P]
    (h_indep : iCondIndepFun m' hm' X P) {s : Finset ι} (hX : ∀ i ∈ s, Measurable (X i))
    {B : ℝ} (hB : 0 < B) (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc 0 B)
    {μ_minus δ_minus ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hδ_minus : P.real {ω | P[fun ω' ↦ ∑ i ∈ s, X i ω' | m'] ω < μ_minus} ≤ δ_minus) :
    P.real {ω | ∑ i ∈ s, X i ω ≤ (1 - ε) * μ_minus} ≤
      Real.exp (-(μ_minus / B) * bennettRate (-ε)) + δ_minus := by
  set S : Ω → ℝ := fun ω ↦ ∑ i ∈ s, X i ω
  set A : Set Ω := {ω | μ_minus ≤ P[S | m'] ω}
  set E : Set Ω := {ω | S ω ≤ (1 - ε) * μ_minus}
  have hA_m' : MeasurableSet[m'] A :=
    measurableSet_le measurable_const stronglyMeasurable_condExp.measurable
  have hE_meas : MeasurableSet E := measurableSet_le (measurableSet_sum hX) measurable_const
  have hAc : Aᶜ = {ω | P[S | m'] ω < μ_minus} := by ext ω; simp [A]
  set t : ℝ := Real.log (1 - ε)
  have h1e : 0 < 1 - ε := sub_pos.mpr hε1
  have ht : t ≤ 0 := Real.log_nonpos h1e.le (by linarith)
  have hexp_np : Real.exp t - 1 ≤ 0 := sub_nonpos.mpr (Real.exp_le_one_iff.mpr ht)
  have hmgf := setIntegral_exp_mul_sum_div_le_of_cond_bound h_indep s hX hB h_mem hA_m'
    (fun _ hω ↦ mul_le_mul_of_nonpos_left (div_le_div_of_nonneg_right hω hB.le) hexp_np)
  have hAE : P.real (A ∩ E) ≤ Real.exp (-(μ_minus / B) * bennettRate (-ε)) := by
    have hbound := measureReal_inter_le_exp_of_setIntegral_exp_mul_le (hm' _ hA_m')
      ((hm' _ hA_m').inter hE_meas) Set.inter_subset_left (t := t) (θ := (1 - ε) * μ_minus)
      (fun ω hω ↦ by
        rw [← Finset.sum_div]
        exact mul_le_mul_of_nonpos_left (div_le_div_of_nonneg_right hω.2 hB.le) ht)
      (integrable_exp_mul_sum_div_of_ae_mem_Icc hX hB h_mem t) hmgf (Real.exp_pos _).le
    refine hbound.trans_eq ?_
    rw [← Real.exp_add]; congr 1; dsimp only [t]
    rw [Real.exp_log h1e, bennettRate_def (-ε), (sub_eq_add_neg 1 ε).symm]; ring
  exact measureReal_le_add_of_compl_le hAE (hAc ▸ hδ_minus)

/-- **Lower-tail Bennett-rate conditional multiplicative Chernoff bound** (strict threshold `<`). -/
theorem measureReal_sum_lt_one_sub_mul_le_exp_bennettRate_add [IsProbabilityMeasure P]
    (h_indep : iCondIndepFun m' hm' X P) {s : Finset ι} (hX : ∀ i ∈ s, Measurable (X i))
    {B : ℝ} (hB : 0 < B) (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc 0 B)
    {μ_minus δ_minus ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hδ_minus : P.real {ω | P[fun ω' ↦ ∑ i ∈ s, X i ω' | m'] ω < μ_minus} ≤ δ_minus) :
    P.real {ω | ∑ i ∈ s, X i ω < (1 - ε) * μ_minus} ≤
      Real.exp (-(μ_minus / B) * bennettRate (-ε)) + δ_minus :=
  (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ hω ↦ le_of_lt hω)).trans
    (h_indep.measureReal_sum_le_one_sub_mul_le_exp_bennettRate_add hX hB h_mem hε0 hε1 hδ_minus)

/-- **Zero-hit lower-tail conditional Chernoff bound**. -/
theorem measureReal_sum_le_zero_le_exp_neg_add [IsProbabilityMeasure P]
    (h_indep : iCondIndepFun m' hm' X P) {s : Finset ι} (hX : ∀ i ∈ s, Measurable (X i))
    {B : ℝ} (hB : 0 < B) (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc 0 B)
    {μ_minus δ_minus : ℝ}
    (hδ_minus : P.real {ω | P[fun ω' ↦ ∑ i ∈ s, X i ω' | m'] ω < μ_minus} ≤ δ_minus) :
    P.real {ω | ∑ i ∈ s, X i ω ≤ 0} ≤ Real.exp (-(μ_minus / B)) + δ_minus := by
  set S : Ω → ℝ := fun ω ↦ ∑ i ∈ s, X i ω
  set A : Set Ω := {ω | μ_minus ≤ P[S | m'] ω}
  set E : Set Ω := {ω | S ω ≤ 0}
  have hA_m' : MeasurableSet[m'] A :=
    measurableSet_le measurable_const stronglyMeasurable_condExp.measurable
  have hE_meas : MeasurableSet E := measurableSet_le (measurableSet_sum hX) measurable_const
  have hAc : Aᶜ = {ω | P[S | m'] ω < μ_minus} := by ext ω; simp [A]
  have hstep : ∀ k : ℕ, P.real (A ∩ E) ≤ Real.exp ((Real.exp (-(k : ℝ)) - 1) * (μ_minus / B)) :=
    fun k ↦ by
      have hk : -(k : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg k)
      have hexp_np : Real.exp (-(k : ℝ)) - 1 ≤ 0 := sub_nonpos.mpr (Real.exp_le_one_iff.mpr hk)
      have hmgf := setIntegral_exp_mul_sum_div_le_of_cond_bound h_indep s hX hB h_mem hA_m'
        (fun _ hω ↦ mul_le_mul_of_nonpos_left (div_le_div_of_nonneg_right hω hB.le) hexp_np)
      simpa using measureReal_inter_le_exp_of_setIntegral_exp_mul_le (hm' _ hA_m')
        ((hm' _ hA_m').inter hE_meas) Set.inter_subset_left (t := -(k : ℝ)) (θ := 0)
        (fun ω hω ↦ by
          rw [← Finset.sum_div]
          exact mul_le_mul_of_nonpos_left (div_le_div_of_nonneg_right hω.2 hB.le) hk)
        (integrable_exp_mul_sum_div_of_ae_mem_Icc hX hB h_mem (-(k : ℝ))) hmgf
        (Real.exp_pos _).le
  have hexp0 : Tendsto (fun k : ℕ ↦ Real.exp (-(k : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hlin : Tendsto (fun k : ℕ ↦ (Real.exp (-(k : ℝ)) - 1) * (μ_minus / B))
      atTop (𝓝 (-(μ_minus / B))) := by
    have h := (hexp0.sub (tendsto_const_nhds (x := (1 : ℝ)))).mul_const (μ_minus / B)
    rwa [show ((0 : ℝ) - 1) * (μ_minus / B) = -(μ_minus / B) by ring] at h
  exact measureReal_le_add_of_compl_le
    (ge_of_tendsto (Real.continuous_exp.continuousAt.tendsto.comp hlin)
      (Eventually.of_forall hstep))
    (hAc ▸ hδ_minus)

/-- **Universal quadratic lower-tail conditional multiplicative Chernoff bound** (weak). -/
theorem measureReal_sum_le_one_sub_mul_le_exp_add [IsProbabilityMeasure P]
    (h_indep : iCondIndepFun m' hm' X P) {s : Finset ι} (hX : ∀ i ∈ s, Measurable (X i))
    {B : ℝ} (hB : 0 < B) (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc 0 B)
    {μ_minus δ_minus ε : ℝ} (hμ : 0 ≤ μ_minus) (hε : 0 ≤ ε)
    (hδ_minus : P.real {ω | P[fun ω' ↦ ∑ i ∈ s, X i ω' | m'] ω < μ_minus} ≤ δ_minus) :
    P.real {ω | ∑ i ∈ s, X i ω ≤ (1 - ε) * μ_minus} ≤
      Real.exp (-(μ_minus / B) * ε ^ 2 / 2) + δ_minus := by
  have hδ_nn : 0 ≤ δ_minus := measureReal_nonneg.trans hδ_minus
  rcases lt_trichotomy ε 1 with hε_lt | rfl | hε_gt
  · refine (h_indep.measureReal_sum_le_one_sub_mul_le_exp_bennettRate_add hX hB h_mem hε hε_lt
      hδ_minus).trans ?_
    gcongr
    have hrate := mul_le_mul_of_nonneg_left (sq_div_two_le_bennettRate_neg hε hε_lt)
      (div_nonneg hμ hB.le)
    rw [show -(μ_minus / B) * ε ^ 2 / 2 = -((μ_minus / B) * (ε ^ 2 / 2)) by ring]
    linarith
  · simp only [sub_self, zero_mul, one_pow, mul_one]
    refine (h_indep.measureReal_sum_le_zero_le_exp_neg_add hX hB h_mem hδ_minus).trans ?_
    gcongr; linarith [div_nonneg hμ hB.le]
  · rcases hμ.eq_or_lt with rfl | hμ_pos
    · simp only [zero_div, neg_zero, zero_mul, Real.exp_zero]
      exact measureReal_le_one.trans (by linarith)
    · have hneg : (1 - ε) * μ_minus < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hε_gt) hμ_pos
      have hS_nn : ∀ᵐ ω ∂P, 0 ≤ ∑ i ∈ s, X i ω :=
        (ae_sum_mem_Icc_of_ae_mem_Icc h_mem).mono fun _ hω ↦ hω.1
      have hnull : P {ω | ∑ i ∈ s, X i ω ≤ (1 - ε) * μ_minus} = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hS_nn)
        simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
      rw [measureReal_def, hnull, ENNReal.toReal_zero]
      exact add_nonneg (Real.exp_pos _).le hδ_nn

/-- **Universal quadratic lower-tail conditional multiplicative Chernoff bound** (strict). -/
theorem measureReal_sum_lt_one_sub_mul_le_exp_add [IsProbabilityMeasure P]
    (h_indep : iCondIndepFun m' hm' X P) {s : Finset ι} (hX : ∀ i ∈ s, Measurable (X i))
    {B : ℝ} (hB : 0 < B) (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc 0 B)
    {μ_minus δ_minus ε : ℝ} (hμ : 0 ≤ μ_minus) (hε : 0 ≤ ε)
    (hδ_minus : P.real {ω | P[fun ω' ↦ ∑ i ∈ s, X i ω' | m'] ω < μ_minus} ≤ δ_minus) :
    P.real {ω | ∑ i ∈ s, X i ω < (1 - ε) * μ_minus} ≤
      Real.exp (-(μ_minus / B) * ε ^ 2 / 2) + δ_minus :=
  (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ hω ↦ le_of_lt hω)).trans
    (h_indep.measureReal_sum_le_one_sub_mul_le_exp_add hX hB h_mem hμ hε hδ_minus)

/-- **Lower-tail quantile conditional multiplicative Chernoff bound** (weak threshold `≤`). -/
theorem measureReal_sum_le_sub_sqrt_le_add [IsProbabilityMeasure P]
    (h_indep : iCondIndepFun m' hm' X P) {s : Finset ι} (hX : ∀ i ∈ s, Measurable (X i))
    {B : ℝ} (hB : 0 < B) (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc 0 B)
    {μ_minus δ_minus δ : ℝ} (hμ : 0 < μ_minus) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ_minus : P.real {ω | P[fun ω' ↦ ∑ i ∈ s, X i ω' | m'] ω < μ_minus} ≤ δ_minus) :
    P.real {ω | ∑ i ∈ s, X i ω ≤ μ_minus - Real.sqrt (2 * B * μ_minus * Real.log (1 / δ))} ≤
      δ + δ_minus := by
  set L : ℝ := Real.log (1 / δ)
  have hL : 0 ≤ L := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  set ε : ℝ := Real.sqrt (2 * B * L / μ_minus)
  have hthr : (1 - ε) * μ_minus = μ_minus - Real.sqrt (2 * B * μ_minus * L) := by
    have hmul : ε * μ_minus = Real.sqrt (2 * B * μ_minus * L) := sqrt_div_mul_eq_sqrt hB.le hL hμ
    linarith
  have hexp : Real.exp (-(μ_minus / B) * ε ^ 2 / 2) = δ := by
    have hsq : ε ^ 2 = 2 * B * L / μ_minus := Real.sq_sqrt (by positivity)
    rw [show -(μ_minus / B) * ε ^ 2 / 2 = -L by rw [hsq]; field_simp [hB.ne', hμ.ne']]
    dsimp only [L]; rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ0]
  rw [← hthr]
  exact (h_indep.measureReal_sum_le_one_sub_mul_le_exp_add hX hB h_mem hμ.le
    (Real.sqrt_nonneg _) hδ_minus).trans_eq (by rw [hexp])

/-- **Lower-tail quantile conditional multiplicative Chernoff bound** (strict threshold `<`). -/
theorem measureReal_sum_lt_sub_sqrt_le_add [IsProbabilityMeasure P]
    (h_indep : iCondIndepFun m' hm' X P) {s : Finset ι} (hX : ∀ i ∈ s, Measurable (X i))
    {B : ℝ} (hB : 0 < B) (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc 0 B)
    {μ_minus δ_minus δ : ℝ} (hμ : 0 ≤ μ_minus) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ_minus : P.real {ω | P[fun ω' ↦ ∑ i ∈ s, X i ω' | m'] ω < μ_minus} ≤ δ_minus) :
    P.real {ω | ∑ i ∈ s, X i ω < μ_minus - Real.sqrt (2 * B * μ_minus * Real.log (1 / δ))} ≤
      δ + δ_minus := by
  rcases hμ.eq_or_lt with rfl | hμ_pos
  · have hδ_nn : 0 ≤ δ_minus := measureReal_nonneg.trans hδ_minus
    have hS_nn : ∀ᵐ ω ∂P, 0 ≤ ∑ i ∈ s, X i ω :=
      (ae_sum_mem_Icc_of_ae_mem_Icc h_mem).mono fun _ hω ↦ hω.1
    have hnull : P {ω | ∑ i ∈ s, X i ω <
        0 - Real.sqrt (2 * B * 0 * Real.log (1 / δ))} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hS_nn)
      simp only [Set.mem_ofPred_eq, mul_zero, zero_mul, Real.sqrt_zero, sub_zero] at hω ⊢
      exact not_le.mpr hω
    rw [measureReal_def, hnull, ENNReal.toReal_zero]; linarith
  · exact (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ hω ↦ le_of_lt hω)).trans
      (h_indep.measureReal_sum_le_sub_sqrt_le_add
        hX hB h_mem hμ_pos hδ0 hδ1 hδ_minus)

end iCondIndepFun

/-! ### Unconditional `[0, B]` quantile multiplicative Chernoff inequalities -/

namespace iIndepFun

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → ℝ}

/-- **Unconditional `[0, B]` upper-tail quantile multiplicative Chernoff bound** (weak). -/
theorem measureReal_sum_ge_add_sqrt_add_le (h_indep : iIndepFun X P) {s : Finset ι}
    (hX : ∀ i ∈ s, AEMeasurable (X i) P) {B : ℝ} (hB : 0 < B)
    (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc 0 B) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    P.real {ω | (∑ i ∈ s, P[X i]) +
        2 * Real.sqrt (B * (∑ i ∈ s, P[X i]) * Real.log (1 / δ)) +
        2 * B * Real.log (1 / δ) ≤ ∑ i ∈ s, X i ω} ≤ δ := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  set μ : ℝ := ∑ i ∈ s, P[X i]
  have hμ : 0 ≤ μ := Finset.sum_nonneg fun i hi ↦
    integral_nonneg_of_ae ((h_mem i hi).mono fun _ hω ↦ hω.1)
  rcases hδ1.eq_or_lt with rfl | hδ_lt
  · exact measureReal_le_one
  · rcases hμ.eq_or_lt with hμ0 | hμ_pos
    · have hS_int : Integrable (fun ω ↦ ∑ i ∈ s, X i ω) P :=
        integrable_finsetSum s fun i hi ↦ Integrable.of_mem_Icc 0 B (hX i hi) (h_mem i hi)
      have hS_nn : ∀ᵐ ω ∂P, 0 ≤ ∑ i ∈ s, X i ω :=
        (ae_sum_mem_Icc_of_ae_mem_Icc h_mem).mono fun _ hω ↦ hω.1
      have hS_ae0 : (fun ω ↦ ∑ i ∈ s, X i ω) =ᵐ[P] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hS_nn hS_int).mp
          (by rw [integral_finsetSum s fun i hi ↦
            Integrable.of_mem_Icc 0 B (hX i hi) (h_mem i hi)]; exact hμ0.symm)
      have hthr_pos : 0 < 2 * B * Real.log (1 / δ) :=
        mul_pos (by positivity) (Real.log_pos ((one_lt_div hδ0).mpr hδ_lt))
      have hnull : P {ω | μ + 2 * Real.sqrt (B * μ * Real.log (1 / δ)) +
          2 * B * Real.log (1 / δ) ≤ ∑ i ∈ s, X i ω} = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hS_ae0)
        simp only [Set.mem_ofPred_eq, Pi.zero_apply] at hω ⊢
        rw [← hμ0] at hω; simp only [zero_add, mul_zero, zero_mul, Real.sqrt_zero] at hω; linarith
      rw [measureReal_def, hnull, ENNReal.toReal_zero]; exact hδ0.le
    · let Y : ι → Ω → ℝ := fun i ω ↦ X i ω / B
      have hY_indep : iIndepFun Y P :=
        h_indep.comp (fun _ x ↦ x / B) fun _ ↦ measurable_id.div_const B
      have hY_mean : ∑ i ∈ s, P[Y i] = μ / B := by
        simp only [Y, integral_div, ← Finset.sum_div]; rfl
      set L : ℝ := Real.log (1 / δ)
      set ε : ℝ := (2 * Real.sqrt (B * μ * L) + 2 * B * L) / μ
      have hL : 0 ≤ L := Real.log_nonneg ((one_le_div hδ0).mpr hδ_lt.le)
      have hchern := hY_indep.measureReal_sum_ge_one_add_mul_le_exp
        (fun i hi ↦ (hX i hi).div_const B)
        (fun i hi ↦ (h_mem i hi).mono fun _ hω ↦ ⟨div_nonneg hω.1 hB.le, (div_le_one hB).mpr hω.2⟩)
        (by positivity : 0 ≤ ε)
      rw [hY_mean] at hchern
      have hset : {ω | μ + 2 * Real.sqrt (B * μ * L) + 2 * B * L ≤ ∑ i ∈ s, X i ω} =
          {ω | (1 + ε) * (μ / B) ≤ ∑ i ∈ s, Y i ω} := by
        ext ω; simp only [Set.mem_ofPred_eq, Y, ← Finset.sum_div]
        rw [show μ + 2 * Real.sqrt (B * μ * L) + 2 * B * L = ((1 + ε) * (μ / B)) * B by
          dsimp only [ε]; field_simp [hB.ne', hμ_pos.ne']; ring, le_div_iff₀ hB]
      rw [hset]
      exact hchern.trans (exp_neg_bernstein_quantile_le hB hμ_pos hδ0 hδ_lt.le)

/-- **Unconditional `[0, B]` upper-tail quantile multiplicative Chernoff bound** (strict). -/
theorem measureReal_sum_gt_add_sqrt_add_le (h_indep : iIndepFun X P) {s : Finset ι}
    (hX : ∀ i ∈ s, AEMeasurable (X i) P) {B : ℝ} (hB : 0 < B)
    (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc 0 B) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    P.real {ω | (∑ i ∈ s, P[X i]) +
        2 * Real.sqrt (B * (∑ i ∈ s, P[X i]) * Real.log (1 / δ)) +
        2 * B * Real.log (1 / δ) < ∑ i ∈ s, X i ω} ≤ δ := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  exact (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ hω ↦ le_of_lt hω)).trans
    (h_indep.measureReal_sum_ge_add_sqrt_add_le hX hB h_mem hδ0 hδ1)

/-- **Unconditional `[0, B]` lower-tail quantile multiplicative Chernoff bound** (weak). -/
theorem measureReal_sum_le_sub_sqrt_le (h_indep : iIndepFun X P) {s : Finset ι}
    (hX : ∀ i ∈ s, AEMeasurable (X i) P) {B : ℝ} (hB : 0 < B)
    (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc 0 B) (hμ : 0 < ∑ i ∈ s, P[X i])
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    P.real {ω | ∑ i ∈ s, X i ω ≤ (∑ i ∈ s, P[X i]) -
        Real.sqrt (2 * B * (∑ i ∈ s, P[X i]) * Real.log (1 / δ))} ≤ δ := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  set μ : ℝ := ∑ i ∈ s, P[X i]
  let Y : ι → Ω → ℝ := fun i ω ↦ X i ω / B
  have hY_indep : iIndepFun Y P :=
    h_indep.comp (fun _ x ↦ x / B) fun _ ↦ measurable_id.div_const B
  have hY_mean : ∑ i ∈ s, P[Y i] = μ / B := by
    simp only [Y, integral_div, ← Finset.sum_div]; rfl
  set L : ℝ := Real.log (1 / δ)
  have hL : 0 ≤ L := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  set ε : ℝ := Real.sqrt (2 * B * L / μ)
  have hchern := hY_indep.measureReal_sum_le_one_sub_mul_le_exp (s := s) (δ := ε)
    (fun i hi ↦ (hX i hi).div_const B)
    (fun i hi ↦ (h_mem i hi).mono fun _ hω ↦ ⟨div_nonneg hω.1 hB.le, (div_le_one hB).mpr hω.2⟩)
    (Real.sqrt_nonneg _)
  rw [hY_mean] at hchern
  have hset : {ω | ∑ i ∈ s, X i ω ≤ μ - Real.sqrt (2 * B * μ * L)} =
      {ω | ∑ i ∈ s, Y i ω ≤ (1 - ε) * (μ / B)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Y, ← Finset.sum_div]
    have hmul : ε * μ = Real.sqrt (2 * B * μ * L) := sqrt_div_mul_eq_sqrt hB.le hL hμ
    rw [show μ - Real.sqrt (2 * B * μ * L) = ((1 - ε) * (μ / B)) * B by
      calc μ - Real.sqrt (2 * B * μ * L) = μ - ε * μ := by rw [hmul]
        _ = ((1 - ε) * (μ / B)) * B := by field_simp [hB.ne'], div_le_iff₀ hB]
  have hexp : Real.exp (-(μ / B) * ε ^ 2 / 2) = δ := by
    have hsq : ε ^ 2 = 2 * B * L / μ := Real.sq_sqrt (by positivity)
    rw [show -(μ / B) * ε ^ 2 / 2 = -L by rw [hsq]; field_simp [hB.ne', hμ.ne']]
    dsimp only [L]; rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ0]
  rw [hset]; exact hchern.trans_eq hexp

/-- **Unconditional `[0, B]` lower-tail quantile multiplicative Chernoff bound** (strict). -/
theorem measureReal_sum_lt_sub_sqrt_le (h_indep : iIndepFun X P) {s : Finset ι}
    (hX : ∀ i ∈ s, AEMeasurable (X i) P) {B : ℝ} (hB : 0 < B)
    (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc 0 B) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    P.real {ω | ∑ i ∈ s, X i ω < (∑ i ∈ s, P[X i]) -
        Real.sqrt (2 * B * (∑ i ∈ s, P[X i]) * Real.log (1 / δ))} ≤ δ := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  set μ : ℝ := ∑ i ∈ s, P[X i]
  have hμ : 0 ≤ μ := Finset.sum_nonneg fun i hi ↦
    integral_nonneg_of_ae ((h_mem i hi).mono fun _ hω ↦ hω.1)
  rcases hμ.eq_or_lt with hμ0 | hμ_pos
  · have hS_nn : ∀ᵐ ω ∂P, 0 ≤ ∑ i ∈ s, X i ω :=
      (ae_sum_mem_Icc_of_ae_mem_Icc h_mem).mono fun _ hω ↦ hω.1
    have hnull : P {ω | ∑ i ∈ s, X i ω < μ - Real.sqrt (2 * B * μ * Real.log (1 / δ))} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hS_nn)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [← hμ0] at hω; simp only [mul_zero, zero_mul, Real.sqrt_zero, sub_zero] at hω
      exact not_le.mpr hω
    rw [measureReal_def, hnull, ENNReal.toReal_zero]; exact hδ0.le
  · exact (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ hω ↦ le_of_lt hω)).trans
      (h_indep.measureReal_sum_le_sub_sqrt_le hX hB h_mem hμ_pos hδ0 hδ1)

end iIndepFun

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable def bitMassNN (z b : Bool) : NNReal :=
  if z then (if b then 3 / 4 else 1 / 4) else (if b then 1 / 4 else 3 / 4)

private noncomputable def condChernoffMassNN (ω : Bool × Bool × Bool) : NNReal :=
  (if ω.1 then 1 / 4 else 3 / 4) * bitMassNN ω.1 ω.2.1 * bitMassNN ω.1 ω.2.2

private lemma sum_condChernoffMassNN :
    ∑ ω : Bool × Bool × Bool, condChernoffMassNN ω = 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, condChernoffMassNN, bitMassNN]
  norm_num

private noncomputable def condChernoffMass (ω : Bool × Bool × Bool) : ℝ≥0∞ :=
  (condChernoffMassNN ω : ℝ≥0∞)

private lemma sum_condChernoffMass : ∑ ω : Bool × Bool × Bool, condChernoffMass ω = 1 := by
  simpa [condChernoffMass] using congrArg ((↑) : NNReal → ℝ≥0∞) sum_condChernoffMassNN

private noncomputable def condChernoffPMF : PMF (Bool × Bool × Bool) :=
  PMF.ofFintype condChernoffMass sum_condChernoffMass

private noncomputable def condChernoffProb : Measure (Bool × Bool × Bool) :=
  condChernoffPMF.toMeasure

private lemma condFstSigma_le :
    MeasurableSpace.comap (fun ω : Bool × Bool × Bool ↦ ω.1) inferInstance ≤
      (inferInstance : MeasurableSpace (Bool × Bool × Bool)) :=
  (measurable_fst : Measurable (fun ω : Bool × Bool × Bool ↦ ω.1)).comap_le

private lemma sum_bool3 (f : Bool × Bool × Bool → ℝ) :
    ∑ ω : Bool × Bool × Bool, f ω =
      f (true, true, true) + f (true, true, false) +
        f (true, false, true) + f (true, false, false) +
      (f (false, true, true) + f (false, true, false) +
        f (false, false, true) + f (false, false, false)) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]; ring

private lemma condChernoffProb_real_apply (s : Set (Bool × Bool × Bool)) :
    condChernoffProb.real s =
      ∑ ω : Bool × Bool × Bool,
        by classical exact if ω ∈ s then (condChernoffMassNN ω : ℝ) else 0 := by
  classical
  rw [measureReal_def, condChernoffProb, PMF.toMeasure_apply_fintype]
  have hfin : ∀ ω : Bool × Bool × Bool, s.indicator condChernoffPMF ω ≠ ⊤ := fun ω ↦ by
    by_cases hω : ω ∈ s <;> simp [hω, condChernoffPMF, PMF.ofFintype_apply, condChernoffMass]
  rw [ENNReal.toReal_sum (fun ω _ ↦ hfin ω)]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : ω ∈ s <;> simp [hω, condChernoffPMF, PMF.ofFintype_apply, condChernoffMass]

private lemma condAvg_condExp (f : Bool × Bool × Bool → ℝ) :
    let c : Bool → ℝ := fun z ↦ ∑ b₁ : Bool, ∑ b₂ : Bool,
      (bitMassNN z b₁ : ℝ) * (bitMassNN z b₂ : ℝ) * f (z, b₁, b₂)
    condChernoffProb[f | MeasurableSpace.comap (fun ω : Bool × Bool × Bool ↦ ω.1) inferInstance] =ᵐ[
      condChernoffProb] fun ω ↦ c ω.1 := by
  intro c
  have : IsProbabilityMeasure condChernoffProb := PMF.toMeasure.isProbabilityMeasure _
  have hc_sm : StronglyMeasurable[MeasurableSpace.comap (fun ω : Bool × Bool × Bool ↦ ω.1)
      inferInstance] (fun ω : Bool × Bool × Bool ↦ c ω.1) :=
    (Measurable.comp
      (mα := MeasurableSpace.comap (fun ω : Bool × Bool × Bool ↦ ω.1) inferInstance)
      (mβ := (inferInstance : MeasurableSpace Bool)) (mγ := (inferInstance : MeasurableSpace ℝ))
      (Measurable.of_discrete : Measurable c)
      (@comap_measurable _ _ inferInstance (fun ω : Bool × Bool × Bool ↦ ω.1))).stronglyMeasurable
  refine (ae_eq_condExp_of_forall_setIntegral_eq condFstSigma_le
    (Integrable.of_finite (μ := condChernoffProb))
    (fun _ _ _ ↦ (Integrable.of_finite (μ := condChernoffProb)).integrableOn) ?_
    hc_sm.aestronglyMeasurable).symm
  intro A hA _; rcases hA with ⟨T, -, rfl⟩
  have hind : ∀ g : Bool × Bool × Bool → ℝ,
      ∫ ω in (fun ω : Bool × Bool × Bool ↦ ω.1) ⁻¹' T, g ω ∂condChernoffProb =
        ∑ ω : Bool × Bool × Bool,
          by classical exact if ω.1 ∈ T then (condChernoffMassNN ω : ℝ) * g ω else 0 :=
    fun g ↦ by
      classical
      rw [← integral_indicator (condFstSigma_le _ ⟨T, MeasurableSet.of_discrete, rfl⟩),
        condChernoffProb, PMF.integral_eq_sum]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hω : ω.1 ∈ T <;>
        simp [hω, condChernoffPMF, PMF.ofFintype_apply, condChernoffMass]
  rw [hind _, hind _, sum_bool3, sum_bool3]
  simp only [Fintype.sum_bool, condChernoffMassNN, c, NNReal.coe_mul]
  by_cases ht : true ∈ T <;> by_cases hf : false ∈ T <;>
    simp [ht, hf, bitMassNN] <;> ring

private noncomputable def fairBoolPMF : PMF Bool :=
  PMF.ofFintype (fun _ : Bool ↦ ((1 / 2 : NNReal) : ℝ≥0∞)) (by
    simp only [Fintype.sum_bool, ← ENNReal.coe_add]
    exact congrArg ((↑) : NNReal → ℝ≥0∞) (by norm_num : (1 / 2 : NNReal) + 1 / 2 = 1))

private noncomputable def fairBoolProb : Measure Bool :=
  fairBoolPMF.toMeasure

private lemma fairBoolProb_real_apply (s : Set Bool) :
    fairBoolProb.real s =
      by classical exact if true ∈ s then (if false ∈ s then 1 else 1 / 2) else
        if false ∈ s then 1 / 2 else 0 := by
  classical
  rw [measureReal_def, fairBoolProb, PMF.toMeasure_apply_fintype, Fintype.sum_bool]
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;>
    simp only [Set.indicator_apply, fairBoolPMF, PMF.ofFintype_apply,
      ht, hf, ↓reduceIte, ENNReal.toReal_zero, add_zero, zero_add]
  · rw [ENNReal.toReal_add (by simp) (by simp)]; norm_num
  · norm_num
  · norm_num

/-- **Positive conditional-vs-unconditional non-vacuity witness on `Bool × Bool × Bool`**:
`(X 0, X 1)` are `[0, 2]`-valued, conditionally independent given `ω.1`, NOT unconditionally
independent, and realize nontrivial upper-tail (`δ_plus = 1 / 4`) and lower-tail (`δ_minus = 0`)
conditional Bennett Chernoff bounds with strictly positive tail probabilities and bounds `< 1`. -/
theorem exists_nontrivial_conditional_chernoff_witness :
    ∃ (P : Measure (Bool × Bool × Bool)) (_ : IsProbabilityMeasure P)
      (Z : (Bool × Bool × Bool) → Bool) (hZ : Measurable Z)
      (X : Fin 2 → (Bool × Bool × Bool) → ℝ),
      iCondIndepFun (MeasurableSpace.comap Z inferInstance) hZ.comap_le X P ∧
      ¬ IndepFun (X 0) (X 1) P ∧
      (∀ i, Measurable (X i)) ∧
      (∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 2) ∧
      P.real {ω | (1 : ℝ) < P[fun ω' ↦ ∑ i, X i ω' | MeasurableSpace.comap Z inferInstance] ω} =
        1 / 4 ∧
      0 < P.real {ω | (1 + 2 : ℝ) * 1 ≤ ∑ i, X i ω} ∧
      P.real {ω | (1 + 2 : ℝ) * 1 ≤ ∑ i, X i ω} ≤
        Real.exp (-(1 / 2 : ℝ) * bennettRate 2) + 1 / 4 ∧
      Real.exp (-(1 / 2 : ℝ) * bennettRate 2) + 1 / 4 < 1 ∧
      0 < P.real {ω | ∑ i, X i ω ≤ (1 - 1 / 2 : ℝ) * 1} ∧
      P.real {ω | ∑ i, X i ω ≤ (1 - 1 / 2 : ℝ) * 1} ≤
        Real.exp (-(1 / 2 : ℝ) * bennettRate (-1 / 2)) + 0 ∧
      Real.exp (-(1 / 2 : ℝ) * bennettRate (-1 / 2)) + 0 < 1 := by
  have : IsProbabilityMeasure condChernoffProb := PMF.toMeasure.isProbabilityMeasure _
  let X : Fin 2 → (Bool × Bool × Bool) → ℝ
    | ⟨0, _⟩ => fun ω ↦ if ω.2.1 then 2 else 0
    | ⟨1, _⟩ => fun ω ↦ if ω.2.2 then 2 else 0
  have hX_meas : ∀ i : Fin 2, Measurable (X i) := fun _ ↦ Measurable.of_discrete
  have hX_mem : ∀ i : Fin 2, ∀ᵐ ω ∂condChernoffProb, X i ω ∈ Set.Icc (0 : ℝ) 2 := fun i ↦
    Eventually.of_forall fun ω ↦ by
      fin_cases i <;> dsimp only [X] <;> split_ifs <;> constructor <;> norm_num
  have hCI : iCondIndepFun
      (MeasurableSpace.comap (fun ω : Bool × Bool × Bool ↦ ω.1) inferInstance)
      condFstSigma_le X condChernoffProb := by
    rw [iCondIndepFun_iff _ _ (fun _ ↦ (inferInstance : MeasurableSpace ℝ))
      X hX_meas condChernoffProb]
    intro s g hg
    by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s
    · have hs : s = {0, 1} := by ext i; fin_cases i <;> simp [h0, h1]
      have hinter : (⋂ i ∈ ({0, 1} : Finset (Fin 2)), g i) = g 0 ∩ g 1 := by ext; simp
      rw [hs, hinter]
      rcases hg 0 (by simp [hs]) with ⟨U₀, _, hU₀⟩
      rcases hg 1 (by simp [hs]) with ⟨U₁, _, hU₁⟩
      filter_upwards [condAvg_condExp ((g 0 ∩ g 1).indicator (fun _ ↦ (1 : ℝ))),
        condAvg_condExp ((g 0).indicator (fun _ ↦ (1 : ℝ))),
        condAvg_condExp ((g 1).indicator (fun _ ↦ (1 : ℝ)))] with ω h01 h0_eq h1_eq
      simp only [Finset.prod_insert, Finset.mem_singleton, Fin.zero_eq_one_iff,
        OfNat.ofNat_ne_one, not_false_eq_true, Finset.prod_singleton, Pi.mul_apply]
      rw [h01, h0_eq, h1_eq]
      classical
      simp only [Fintype.sum_bool, Set.indicator, ← hU₀, ← hU₁, Set.mem_preimage, X]
      cases ω.1 <;> simp [bitMassNN] <;>
        by_cases ht0 : (2 : ℝ) ∈ U₀ <;> by_cases hf0 : (0 : ℝ) ∈ U₀ <;>
        by_cases ht1 : (2 : ℝ) ∈ U₁ <;> by_cases hf1 : (0 : ℝ) ∈ U₁ <;>
        simp [ht0, hf0, ht1, hf1] <;> ring
    · have hs : s = {0} := by ext i; fin_cases i <;> simp [h0, h1]
      simp [hs]
    · have hs : s = {1} := by ext i; fin_cases i <;> simp [h0, h1]
      simp [hs]
    · have hs : s = ∅ := by ext i; fin_cases i <;> simp [h0, h1]
      have hinter : (⋂ i ∈ (∅ : Finset (Fin 2)), g i) = Set.univ := by ext; simp
      rw [hs, hinter, Set.indicator_univ]
      simp [condExp_const condFstSigma_le (1 : ℝ)]; rfl
  have hnot_indep : ¬ IndepFun (X 0) (X 1) condChernoffProb := by
    intro h
    have heq := congrArg ENNReal.toReal ((indepFun_iff_measure_inter_preimage_eq_mul.mp h)
      {2} {2} (measurableSet_singleton _) (measurableSet_singleton _))
    rw [ENNReal.toReal_mul] at heq
    simp only [← measureReal_def, condChernoffProb_real_apply, sum_bool3, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_singleton_iff, X, condChernoffMassNN, bitMassNN,
      apply_ite ((↑) : NNReal → ℝ), NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat] at heq
    norm_num at heq
  have hce_sum : condChernoffProb[fun ω' ↦ ∑ i : Fin 2, X i ω' |
      MeasurableSpace.comap (fun ω : Bool × Bool × Bool ↦ ω.1) inferInstance] =ᵐ[
      condChernoffProb] fun ω ↦ if ω.1 then (3 : ℝ) else 1 := by
    refine (condAvg_condExp (fun ω' ↦ ∑ i : Fin 2, X i ω')).trans (Eventually.of_forall fun ω ↦ ?_)
    simp only [Fintype.sum_bool, Fin.sum_univ_two, X, bitMassNN]
    cases ω.1 <;> norm_num
  have hδ_plus : condChernoffProb.real
      {ω | (1 : ℝ) < condChernoffProb[fun ω' ↦ ∑ i, X i ω' |
        MeasurableSpace.comap (fun ω : Bool × Bool × Bool ↦ ω.1) inferInstance] ω} = 1 / 4 := by
    have hcongr : condChernoffProb.real
        {ω | (1 : ℝ) < condChernoffProb[fun ω' ↦ ∑ i, X i ω' |
          MeasurableSpace.comap (fun ω : Bool × Bool × Bool ↦ ω.1) inferInstance] ω} =
        condChernoffProb.real {ω | ω.1 = true} := by
      refine measureReal_congr (hce_sum.mono fun ω hω ↦ ?_)
      simp only [Set.mem_ofPred_eq]; rw [hω]
      rcases ω with ⟨_ | _, _, _⟩ <;> norm_num
    rw [hcongr, condChernoffProb_real_apply, sum_bool3]
    simp only [Set.mem_ofPred_eq, condChernoffMassNN, bitMassNN,
      apply_ite ((↑) : NNReal → ℝ), NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat]
    norm_num
  have hδ_minus : condChernoffProb.real
      {ω | condChernoffProb[fun ω' ↦ ∑ i, X i ω' |
        MeasurableSpace.comap (fun ω : Bool × Bool × Bool ↦ ω.1) inferInstance] ω < (1 : ℝ)} ≤
      0 := by
    have hcongr : condChernoffProb.real
        {ω | condChernoffProb[fun ω' ↦ ∑ i, X i ω' |
          MeasurableSpace.comap (fun ω : Bool × Bool × Bool ↦ ω.1) inferInstance] ω < (1 : ℝ)} =
        condChernoffProb.real (∅ : Set (Bool × Bool × Bool)) := by
      refine measureReal_congr (hce_sum.mono fun ω hω ↦ ?_)
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false]; rw [hω]
      rcases ω with ⟨_ | _, _, _⟩ <;> norm_num
    rw [hcongr, measureReal_empty]
  have hup_pos : 0 < condChernoffProb.real {ω | (1 + 2 : ℝ) * 1 ≤ ∑ i : Fin 2, X i ω} := by
    rw [condChernoffProb_real_apply, sum_bool3]
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_two, X, condChernoffMassNN, bitMassNN,
      apply_ite ((↑) : NNReal → ℝ), NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat]
    norm_num
  have hlo_pos : 0 < condChernoffProb.real {ω | ∑ i : Fin 2, X i ω ≤ (1 - 1 / 2 : ℝ) * 1} := by
    rw [condChernoffProb_real_apply, sum_bool3]
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_two, X, condChernoffMassNN, bitMassNN,
      apply_ite ((↑) : NNReal → ℝ), NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat]
    norm_num
  have hup_lt : Real.exp (-(1 / 2 : ℝ) * bennettRate 2) + 1 / 4 < 1 := by
    have hexp_lt : Real.exp (-(1 / 2 : ℝ) * bennettRate 2) < 3 / 4 := by
      have hben : bennettRate 2 = 3 * Real.log 3 - 2 := by rw [bennettRate_def]; norm_num
      rw [hben, show -(1 / 2 : ℝ) * (3 * Real.log 3 - 2) = 1 - (3 / 2 : ℝ) * Real.log 3 by ring,
        Real.exp_sub]
      have h32 : (4 : ℝ) < Real.exp ((3 / 2 : ℝ) * Real.log 3) := by
        rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
        have h16 : (16 : ℝ) < ((3 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
          rw [← Real.rpow_natCast ((3 : ℝ) ^ (3 / 2 : ℝ)) 2,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
          norm_num
        nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (3 / 2 : ℝ)]
      rw [div_lt_iff₀ (Real.exp_pos _)]; nlinarith [Real.exp_one_lt_three]
    linarith
  have hlo_lt : Real.exp (-(1 / 2 : ℝ) * bennettRate (-1 / 2)) + 0 < 1 := by
    rw [add_zero, Real.exp_lt_one_iff]
    have hpos : (1 / 8 : ℝ) ≤ bennettRate (-1 / 2) := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num]
      have h := sq_div_two_le_bennettRate_neg (u := 1 / 2) (by norm_num) (by norm_num)
      linarith
    nlinarith
  refine ⟨condChernoffProb, this, (fun ω : Bool × Bool × Bool ↦ ω.1), measurable_fst, X,
    hCI, hnot_indep, hX_meas, hX_mem, hδ_plus, hup_pos, ?_, hup_lt, hlo_pos, ?_, hlo_lt⟩
  · exact hCI.measureReal_sum_ge_one_add_mul_le_exp_bennettRate_add (fun i _ ↦ hX_meas i)
      (by norm_num) (fun i _ ↦ hX_mem i) (by norm_num) hδ_plus.le
  · have hlo := hCI.measureReal_sum_le_one_sub_mul_le_exp_bennettRate_add (ε := 1 / 2)
      (fun i _ ↦ hX_meas i) (by norm_num) (fun i _ ↦ hX_mem i) (by norm_num) (by norm_num)
      hδ_minus
    rwa [show bennettRate (-(1 / 2)) = bennettRate (-1 / 2) by simp [neg_div]] at hlo

/-- **Negative sharpness witness (necessity of `δ_plus` when conditioning exceeds `μ_plus`)**:
on `Bool` with fair coin `fairBoolProb` and `m' = ⊤`, `4` copies of `X _ b = if b then 2 else 0`
are conditionally independent given `⊤` and exceed `μ_plus = 2` on `{true}`, violating the
unshifted Bennett bound at `ε = 2` (`1 / 2 > e^2 / 27`). -/
theorem exists_cond_violation_exceeds_unshifted_chernoff :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (X : Fin 4 → Bool → ℝ),
      iCondIndepFun (inferInstance : MeasurableSpace Bool) le_rfl X P ∧
      (∀ i, Measurable (X i)) ∧
      (∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 2) ∧
      0 < P.real {ω | (2 : ℝ) < P[fun ω' ↦ ∑ i, X i ω' | inferInstance] ω} ∧
      Real.exp (-(2 / 2 : ℝ) * bennettRate 2) <
        P.real {ω | (1 + 2 : ℝ) * 2 ≤ ∑ i, X i ω} := by
  have : IsProbabilityMeasure fairBoolProb := PMF.toMeasure.isProbabilityMeasure _
  let X : Fin 4 → Bool → ℝ := fun _ b ↦ if b then 2 else 0
  have hX_meas : ∀ i : Fin 4, Measurable (X i) := fun _ ↦ Measurable.of_discrete
  have hX_mem : ∀ i : Fin 4, ∀ᵐ ω ∂fairBoolProb, X i ω ∈ Set.Icc (0 : ℝ) 2 := fun _ ↦
    Eventually.of_forall fun b ↦ by dsimp only [X]; cases b <;> constructor <;> norm_num
  have hCI : iCondIndepFun (inferInstance : MeasurableSpace Bool) le_rfl X fairBoolProb := by
    rw [iCondIndepFun_iff _ _ (fun _ ↦ (inferInstance : MeasurableSpace ℝ))
      X hX_meas fairBoolProb]
    intro s g hg
    have hsm : ∀ t : Set Bool, StronglyMeasurable[inferInstance] (t.indicator (fun _ ↦ (1 : ℝ))) :=
      fun _ ↦ Measurable.stronglyMeasurable Measurable.of_discrete
    have hint : ∀ t : Set Bool, Integrable (t.indicator (fun _ ↦ (1 : ℝ))) fairBoolProb :=
      fun _ ↦ Integrable.of_finite
    rw [condExp_of_stronglyMeasurable le_rfl (hsm _) (hint _)]
    refine Eventually.of_forall fun b ↦ ?_
    simp only [Finset.prod_apply]
    have hi : ∀ i ∈ s, fairBoolProb[(g i).indicator (fun _ ↦ (1 : ℝ)) | inferInstance] =
        (g i).indicator (fun _ ↦ (1 : ℝ)) := fun i _ ↦
      condExp_of_stronglyMeasurable le_rfl (hsm _) (hint _)
    rw [Finset.prod_congr rfl fun i hi' ↦ congrFun (hi i hi') b]
    by_cases hb : b ∈ ⋂ i ∈ s, g i
    · rw [Set.indicator_of_mem hb]
      simp only [Set.mem_iInter] at hb
      exact (Finset.prod_eq_one fun i hi' ↦ Set.indicator_of_mem (hb i hi') _).symm
    · rw [Set.indicator_of_notMem hb]
      simp only [Set.mem_iInter, not_forall] at hb
      obtain ⟨i, hi', hni⟩ := hb
      exact (Finset.prod_eq_zero hi' (Set.indicator_of_notMem hni _)).symm
  have hce_sum : fairBoolProb[fun ω' ↦ ∑ i : Fin 4, X i ω' | inferInstance] =
      fun ω' ↦ ∑ i : Fin 4, X i ω' :=
    condExp_of_stronglyMeasurable le_rfl Measurable.of_discrete.stronglyMeasurable
      Integrable.of_finite
  have hviol : 0 < fairBoolProb.real
      {ω | (2 : ℝ) < fairBoolProb[fun ω' ↦ ∑ i : Fin 4, X i ω' | inferInstance] ω} := by
    rw [hce_sum, show {ω : Bool | (2 : ℝ) < ∑ i : Fin 4, X i ω} = {true} by
      ext b; cases b <;> simp [X], fairBoolProb_real_apply]
    norm_num
  have htail : Real.exp (-(2 / 2 : ℝ) * bennettRate 2) <
      fairBoolProb.real {ω | (1 + 2 : ℝ) * 2 ≤ ∑ i : Fin 4, X i ω} := by
    rw [show {ω : Bool | (1 + 2 : ℝ) * 2 ≤ ∑ i : Fin 4, X i ω} = {true} by
      ext b; cases b <;> simp [X] <;> norm_num, fairBoolProb_real_apply]
    have hben : bennettRate 2 = 3 * Real.log 3 - 2 := by rw [bennettRate_def]; norm_num
    rw [hben, show -(2 / 2 : ℝ) * (3 * Real.log 3 - 2) = 2 - 3 * Real.log 3 by ring,
      Real.exp_sub, show Real.exp 2 = Real.exp 1 ^ 2 by rw [← exp_natCast_mul]; norm_num,
      show Real.exp (3 * Real.log 3) = 27 by
        rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num)]; norm_num]
    have hlt : Real.exp 1 ^ 2 / 27 < 1 / 2 := by
      have hsq : Real.exp 1 ^ 2 < 9 := by nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
      linarith
    simpa using hlt
  exact ⟨fairBoolProb, this, X, hCI, hX_meas, hX_mem, hviol, htail⟩

/-- **Negative sharpness witness (necessity of `iCondIndepFun`)**:
on `Bool` with fair coin `fairBoolProb`, `m' = ⊥`, and `6` identical copies
`X i b = if b then 2 else 0`, `P[∑ X_i | ⊥] = 6` gives `δ_plus = 0`, yet at `ε = 1` the tail
probability `1 / 2` strictly exceeds `exp (-(6 / 2) * bennettRate 1) < 27 / 64`. -/
theorem exists_dependent_violates_conditional_chernoff :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (X : Fin 6 → Bool → ℝ),
      (∀ i, Measurable (X i)) ∧
      (∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 2) ∧
      P.real {ω | (6 : ℝ) < P[fun ω' ↦ ∑ i, X i ω' | ⊥] ω} ≤ 0 ∧
      Real.exp (-(6 / 2 : ℝ) * bennettRate 1) <
        P.real {ω | (1 + 1 : ℝ) * 6 ≤ ∑ i, X i ω} := by
  have : IsProbabilityMeasure fairBoolProb := PMF.toMeasure.isProbabilityMeasure _
  let X : Fin 6 → Bool → ℝ := fun _ b ↦ if b then 2 else 0
  have hX_meas : ∀ i : Fin 6, Measurable (X i) := fun _ ↦ Measurable.of_discrete
  have hX_mem : ∀ i : Fin 6, ∀ᵐ ω ∂fairBoolProb, X i ω ∈ Set.Icc (0 : ℝ) 2 := fun _ ↦
    Eventually.of_forall fun b ↦ by dsimp only [X]; cases b <;> constructor <;> norm_num
  have hce : fairBoolProb[fun ω' ↦ ∑ i : Fin 6, X i ω' | ⊥] = fun _ ↦ 6 := by
    rw [condExp_bot', probReal_univ, fairBoolProb, PMF.integral_eq_sum, Fintype.sum_bool]
    ext _; simp [X, fairBoolPMF, PMF.ofFintype_apply]; norm_num
  have hδ0 : fairBoolProb.real {ω | (6 : ℝ) < fairBoolProb[fun ω' ↦ ∑ i : Fin 6, X i ω' | ⊥] ω} ≤
      0 := by
    rw [hce, show {ω : Bool | (6 : ℝ) < 6} = ∅ by ext; simp, measureReal_empty]
  have htail : Real.exp (-(6 / 2 : ℝ) * bennettRate 1) <
      fairBoolProb.real {ω | (1 + 1 : ℝ) * 6 ≤ ∑ i : Fin 6, X i ω} := by
    rw [show {ω : Bool | (1 + 1 : ℝ) * 6 ≤ ∑ i : Fin 6, X i ω} = {true} by
      ext b; cases b <;> simp [X]; norm_num, fairBoolProb_real_apply]
    have hben : bennettRate 1 = 2 * Real.log 2 - 1 := by rw [bennettRate_def]; norm_num
    rw [hben, show -(6 / 2 : ℝ) * (2 * Real.log 2 - 1) = (1 - Real.log 4) * 3 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; ring,
      Real.exp_mul, Real.exp_sub, Real.exp_log (by norm_num)]
    have hlt : (Real.exp 1 / 4) ^ 3 < 1 / 2 := lt_trans (pow_lt_pow_left₀
      (show Real.exp 1 / 4 < (3 / 4 : ℝ) by linarith [Real.exp_one_lt_three])
      (div_nonneg (Real.exp_pos _).le (by norm_num)) (by norm_num : 3 ≠ 0)) (by norm_num)
    simpa using hlt
  exact ⟨fairBoolProb, this, X, hX_meas, hX_mem, hδ0, htail⟩

end Witnesses

end ProbabilityTheory
