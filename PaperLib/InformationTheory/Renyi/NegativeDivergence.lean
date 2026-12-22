module

public import PaperLib.InformationTheory.Renyi.Gaussian
public import Mathlib.Probability.Kernel.Composition.MeasureComp

import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.Monotonicity
import Mathlib.MeasureTheory.Function.SimpleFunc

/-!
# Negative-Order Hellinger Integrals and Rényi Divergences

This module extends Hellinger integrals and Rényi divergences to negative orders $\alpha < 0$ and
across the full extended real line $\alpha \in [-\infty, +\infty]$ on general measurable spaces.
For $\alpha < 0$ and $\sigma$-finite measures $\mu, \nu$ with a common dominating $\sigma$-finite
measure $\rho$ ($\mu \ll \rho$ and $\nu \ll \rho$), the negative-order Hellinger integral is
$$H_\alpha^{\mathrm{neg}}(\mu \Vert \nu) =
  \int \left(\frac{d\mu}{d\rho}\right)^\alpha \left(\frac{d\nu}{d\rho}\right)^{1 - \alpha}
  \, d\rho \in [0, \infty]$$
with the extended-real power conventions $0^r = \infty$ ($r < 0$) and $\infty \cdot 0 = 0$, and
the negative-order Rényi divergence is
$$D_\alpha^{\mathrm{neg}}(\mu \Vert \nu) =
  \frac{1}{\alpha - 1} \log H_\alpha^{\mathrm{neg}}(\mu \Vert \nu) \in [-\infty, +\infty].$$

## Main declarations

- `InformationTheory.negHellingerIntegral`: negative-order Hellinger integral
  $H_\alpha^{\mathrm{neg}}(\mu \Vert \nu)$ for $\alpha < 0$.
- `InformationTheory.negHellingerIntegral_eq_hellingerIntegral_one_sub`: duality
  $H_\alpha^{\mathrm{neg}}(\mu \Vert \nu) = H_{1 - \alpha}(\nu \Vert \mu)$ for all $\sigma$-finite
  $\mu, \nu$ and $\alpha < 0$.
- `InformationTheory.negHellingerIntegral_eq_lintegral_rnDeriv_mul`,
  `InformationTheory.negHellingerIntegral_of_ac`,
  `InformationTheory.negHellingerIntegral_fintype`: dominating-measure invariance,
  absolute-continuity density formula, and finite-alphabet summation formula.
- `InformationTheory.negRenyiDiv`, `InformationTheory.negRenyiDiv_eq_mul_renyiDiv_one_sub`:
  negative-order Rényi divergence $D_\alpha^{\mathrm{neg}}(\mu \Vert \nu)$ and global skew
  symmetry $D_\alpha^{\mathrm{neg}}(\mu \Vert \nu) =
    \frac{\alpha}{1 - \alpha} D_{1 - \alpha}(\nu \Vert \mu)$.
- `InformationTheory.negRenyiDiv_nonpos`, `InformationTheory.negRenyiDiv_eq_zero_iff`,
  `InformationTheory.negRenyiDiv_concave_left`,
  `InformationTheory.tendsto_limsup_negRenyiDiv_le`,
  `InformationTheory.negRenyiDiv_le_comp`, `InformationTheory.negRenyiDiv_le_map`:
  non-positivity, positive definiteness, concavity in the first argument, upper semi-continuity
  under setwise convergence, and reverse data processing under Markov kernels and measurable maps.
- `InformationTheory.extRenyiDiv`, `InformationTheory.extRenyiDiv_mono`,
  `InformationTheory.extRenyiDiv_skewSymmetry`: unified extended-order Rényi divergence across
  $[-\infty, +\infty]$, global order monotonicity, and skew symmetry across
  $\mathbb{R} \setminus \{0, 1\}$.
- `InformationTheory.negHellingerIntegral_gaussianReal_of_pos`,
  `InformationTheory.negHellingerIntegral_gaussianReal_of_nonpos`,
  `InformationTheory.negRenyiDiv_gaussianReal_of_pos`,
  `InformationTheory.negRenyiDiv_gaussianReal_of_nonpos`: closed-form Gaussian negative-order
  Hellinger integrals and Rényi divergences.
- `InformationTheory.exists_bool_negRenyiDiv_not_concave_right`: finite witness at $\alpha = -2$
  showing that $D_\alpha^{\mathrm{neg}}(\nu \Vert \mu)$ is not concave in its second argument.

## References

* Amedeo Roberto Esposito, Adrien Vandenbroucque, Michael Gastpar, *On Sibson's $\alpha$-Mutual
  Information*, arXiv:2202.03951 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace InformationTheory

/-! ### Private `EReal` and `ENNReal` helpers -/

section Helpers

private lemma ereal_coe_mul_coe_mul (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (L : EReal) :
    (a : EReal) * ((b : EReal) * L) = ((a * b : ℝ) : EReal) * L := by
  induction L with
  | bot =>
    rcases lt_or_gt_of_ne ha with ha_neg | ha_pos <;>
      rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
    · have hab : 0 < a * b := mul_pos_of_neg_of_neg ha_neg hb_neg
      rw [EReal.coe_mul_bot_of_neg hb_neg, EReal.coe_mul_top_of_neg ha_neg,
        EReal.coe_mul_bot_of_pos hab]
    · have hab : a * b < 0 := mul_neg_of_neg_of_pos ha_neg hb_pos
      rw [EReal.coe_mul_bot_of_pos hb_pos, EReal.coe_mul_bot_of_neg ha_neg,
        EReal.coe_mul_bot_of_neg hab]
    · have hab : a * b < 0 := mul_neg_of_pos_of_neg ha_pos hb_neg
      rw [EReal.coe_mul_bot_of_neg hb_neg, EReal.coe_mul_top_of_pos ha_pos,
        EReal.coe_mul_bot_of_neg hab]
    · have hab : 0 < a * b := mul_pos ha_pos hb_pos
      rw [EReal.coe_mul_bot_of_pos hb_pos, EReal.coe_mul_bot_of_pos ha_pos,
        EReal.coe_mul_bot_of_pos hab]
  | coe r =>
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul, mul_assoc]
  | top =>
    rcases lt_or_gt_of_ne ha with ha_neg | ha_pos <;>
      rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
    · have hab : 0 < a * b := mul_pos_of_neg_of_neg ha_neg hb_neg
      rw [EReal.coe_mul_top_of_neg hb_neg, EReal.coe_mul_bot_of_neg ha_neg,
        EReal.coe_mul_top_of_pos hab]
    · have hab : a * b < 0 := mul_neg_of_neg_of_pos ha_neg hb_pos
      rw [EReal.coe_mul_top_of_pos hb_pos, EReal.coe_mul_top_of_neg ha_neg,
        EReal.coe_mul_top_of_neg hab]
    · have hab : a * b < 0 := mul_neg_of_pos_of_neg ha_pos hb_neg
      rw [EReal.coe_mul_top_of_neg hb_neg, EReal.coe_mul_bot_of_pos ha_pos,
        EReal.coe_mul_top_of_neg hab]
    · have hab : 0 < a * b := mul_pos ha_pos hb_pos
      rw [EReal.coe_mul_top_of_pos hb_pos, EReal.coe_mul_top_of_pos ha_pos,
        EReal.coe_mul_top_of_pos hab]

private lemma ereal_mul_le_mul_of_neg {c : ℝ} (hc : c < 0) {x y : EReal} (hxy : x ≤ y) :
    (c : EReal) * y ≤ (c : EReal) * x := by
  have hpos : 0 < -c := neg_pos.2 hc
  have h1 : ((-c : ℝ) : EReal) * x ≤ ((-c : ℝ) : EReal) * y :=
    mul_le_mul_of_nonneg_left hxy (EReal.coe_nonneg.2 hpos.le)
  rw [EReal.coe_neg, EReal.neg_mul, EReal.neg_mul, EReal.neg_le_neg_iff] at h1
  exact h1

private lemma ereal_mul_mono_of_neg_iff {c : ℝ} (hc : c < 0) {x y : EReal} :
    (c : EReal) * y ≤ (c : EReal) * x ↔ x ≤ y := by
  refine ⟨fun h ↦ ?_, ereal_mul_le_mul_of_neg hc⟩
  have hc0 : c ≠ 0 := hc.ne
  have hcinv : c⁻¹ < 0 := inv_lt_zero.2 hc
  have h1 := ereal_mul_le_mul_of_neg hcinv h
  rwa [ereal_coe_mul_coe_mul c⁻¹ c hcinv.ne hc0, ereal_coe_mul_coe_mul c⁻¹ c hcinv.ne hc0,
    inv_mul_cancel₀ hc0, EReal.coe_one, one_mul, one_mul] at h1

private lemma ereal_neg_coe_ennreal_nonpos (d : ℝ≥0∞) : -(d : EReal) ≤ 0 := by
  rw [EReal.neg_le, neg_zero]
  exact EReal.coe_ennreal_nonneg d

end Helpers

/-! ### Negative-order Hellinger integral and dominating-measure invariance -/

section NegHellinger

variable {X : Type*} [MeasurableSpace X]

/-- **Negative-order Hellinger integral** $H_\alpha^{\mathrm{neg}}(\mu \Vert \nu)$ for $\alpha < 0$,
defined using the canonical dominating measure $\mu + \nu$ by
$\int (d\mu / d(\mu + \nu))^\alpha (d\nu / d(\mu + \nu))^{1 - \alpha} \, d(\mu + \nu)$. -/
noncomputable def negHellingerIntegral (α : ℝ) (μ ν : Measure X) : ℝ≥0∞ :=
  ∫⁻ x, μ.rnDeriv (μ + ν) x ^ α * ν.rnDeriv (μ + ν) x ^ (1 - α) ∂(μ + ν)

/-- Definitional unfolding of `negHellingerIntegral`. -/
theorem negHellingerIntegral_def (α : ℝ) (μ ν : Measure X) :
    negHellingerIntegral α μ ν =
      ∫⁻ x, μ.rnDeriv (μ + ν) x ^ α * ν.rnDeriv (μ + ν) x ^ (1 - α) ∂(μ + ν) :=
  (rfl)

private lemma lintegral_rnDeriv_rpow_mul_eq_hellingerIntegral_one_sub
    {μ ν ρ : Measure X} [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ]
    (hμρ : μ ≪ ρ) (hνρ : ν ≪ ρ) {α : ℝ} (hα : α < 0) :
    ∫⁻ x, μ.rnDeriv ρ x ^ α * ν.rnDeriv ρ x ^ (1 - α) ∂ρ = hellingerIntegral (1 - α) ν μ := by
  have h1α : 1 < 1 - α := by linarith
  have h1α_pos : 0 < 1 - α := zero_lt_one.trans h1α
  by_cases hνμ : ν ≪ μ
  · rw [hellingerIntegral_of_one_lt_of_ac h1α hνμ,
      ← lintegral_rnDeriv_mul hμρ ((Measure.measurable_rnDeriv ν μ).pow_const (1 - α)).aemeasurable]
    have hν_eq : ν = μ.withDensity (ν.rnDeriv μ) := (Measure.withDensity_rnDeriv_eq ν μ hνμ).symm
    have hchain : ν.rnDeriv ρ =ᵐ[ρ] fun x ↦ ν.rnDeriv μ x * μ.rnDeriv ρ x := by
      conv_lhs => rw [hν_eq]
      exact Measure.rnDeriv_withDensity_left_of_absolutelyContinuous hμρ
        (Measure.measurable_rnDeriv ν μ).aemeasurable
    refine lintegral_congr_ae ?_
    filter_upwards [hchain, Measure.rnDeriv_ne_top μ ρ] with x hx hμ_top
    rcases eq_or_ne (μ.rnDeriv ρ x) 0 with hμ0 | hμ0
    · simp [hx, hμ0, ENNReal.zero_rpow_of_pos h1α_pos]
    · rw [hx, ENNReal.mul_rpow_of_nonneg _ _ h1α_pos.le,
        show μ.rnDeriv ρ x ^ α * (ν.rnDeriv μ x ^ (1 - α) * μ.rnDeriv ρ x ^ (1 - α)) =
          ν.rnDeriv μ x ^ (1 - α) * (μ.rnDeriv ρ x ^ α * μ.rnDeriv ρ x ^ (1 - α)) by ring,
        ← ENNReal.rpow_add _ _ hμ0 hμ_top, add_sub_cancel, ENNReal.rpow_one, mul_comm]
  · rw [hellingerIntegral_of_one_lt_of_not_ac h1α hνμ, ← top_le_iff]
    have hex : ∃ A : Set X, MeasurableSet A ∧ μ A = 0 ∧ ν A ≠ 0 := by
      by_contra! hall
      exact hνμ (Measure.AbsolutelyContinuous.mk fun A hA hμA ↦ hall A hA hμA)
    rcases hex with ⟨A, hA, hμA, hνA⟩
    let B : Set X :=
      A ∩ {x | μ.rnDeriv ρ x = 0} ∩ {x | 0 < ν.rnDeriv ρ x} ∩ {x | ν.rnDeriv ρ x < ⊤}
    have hB_meas : MeasurableSet B :=
      ((hA.inter (measurableSet_eq_fun (Measure.measurable_rnDeriv μ ρ) measurable_const)).inter
        (measurableSet_lt measurable_const (Measure.measurable_rnDeriv ν ρ))).inter
        (measurableSet_lt (Measure.measurable_rnDeriv ν ρ) measurable_const)
    have hρB : ρ B ≠ 0 := by
      intro hρB0
      have hμ_ae : ∀ᵐ x ∂ρ, x ∈ A → μ.rnDeriv ρ x = 0 := by
        have hint0 : ∫⁻ x in A, μ.rnDeriv ρ x ∂ρ = 0 := by
          rw [Measure.setLIntegral_rnDeriv' hμρ hA, hμA]
        rw [setLIntegral_eq_zero_iff hA (Measure.measurable_rnDeriv μ ρ)] at hint0
        exact hint0
      have hB_ae : ∀ᵐ x ∂ρ, x ∉ B :=
        ae_iff.2 (by simp only [not_not, Set.ofPred_mem_eq]; exact hρB0)
      have hν_ae : ∀ᵐ x ∂ρ, x ∈ A → ν.rnDeriv ρ x = 0 := by
        filter_upwards [hμ_ae, hB_ae, Measure.rnDeriv_lt_top ν ρ] with x hxμ hxB hxtop hxA
        by_contra hν0
        exact hxB ⟨⟨⟨hxA, hxμ hxA⟩, pos_iff_ne_zero.2 hν0⟩, hxtop⟩
      have hintν0 : ∫⁻ x in A, ν.rnDeriv ρ x ∂ρ = 0 :=
        (setLIntegral_eq_zero_iff hA (Measure.measurable_rnDeriv ν ρ)).2 hν_ae
      rw [Measure.setLIntegral_rnDeriv' hνρ hA] at hintν0
      exact hνA hintν0
    calc (∞ : ℝ≥0∞) = ∞ * ρ B := (ENNReal.top_mul hρB).symm
      _ = ∫⁻ _ in B, (∞ : ℝ≥0∞) ∂ρ := (setLIntegral_const B ∞).symm
      _ ≤ ∫⁻ x in B, μ.rnDeriv ρ x ^ α * ν.rnDeriv ρ x ^ (1 - α) ∂ρ := by
          refine setLIntegral_mono' hB_meas fun x hx ↦ ?_
          rcases hx with ⟨⟨⟨_, hμ0⟩, hνpos⟩, hνtop⟩
          rw [hμ0, ENNReal.zero_rpow_of_neg hα,
            ENNReal.top_mul (ENNReal.rpow_pos hνpos hνtop.ne).ne']
      _ ≤ ∫⁻ x, μ.rnDeriv ρ x ^ α * ν.rnDeriv ρ x ^ (1 - α) ∂ρ :=
          setLIntegral_le_lintegral _ _

/-- **Hellinger order-duality identity**: for any $\sigma$-finite measures $\mu, \nu$ and any
$\alpha < 0$, $H_\alpha^{\mathrm{neg}}(\mu \Vert \nu) = H_{1 - \alpha}(\nu \Vert \mu)$. -/
theorem negHellingerIntegral_eq_hellingerIntegral_one_sub {μ ν : Measure X}
    [SigmaFinite μ] [SigmaFinite ν] {α : ℝ} (hα : α < 0) :
    negHellingerIntegral α μ ν = hellingerIntegral (1 - α) ν μ :=
  lintegral_rnDeriv_rpow_mul_eq_hellingerIntegral_one_sub
    (Measure.AbsolutelyContinuous.rfl.add_right ν)
    (Measure.AbsolutelyContinuous.rfl.add_right' μ) hα

/-- **Dominating-measure invariance of `negHellingerIntegral`**: for any $\sigma$-finite measures
$\mu, \nu, \rho$ with $\mu \ll \rho$, $\nu \ll \rho$, and $\alpha < 0$,
$H_\alpha^{\mathrm{neg}}(\mu \Vert \nu) =
  \int (d\mu / d\rho)^\alpha (d\nu / d\rho)^{1 - \alpha} \, d\rho$. -/
theorem negHellingerIntegral_eq_lintegral_rnDeriv_mul {μ ν ρ : Measure X}
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ]
    (hμρ : μ ≪ ρ) (hνρ : ν ≪ ρ) {α : ℝ} (hα : α < 0) :
    negHellingerIntegral α μ ν = ∫⁻ x, μ.rnDeriv ρ x ^ α * ν.rnDeriv ρ x ^ (1 - α) ∂ρ :=
  (negHellingerIntegral_eq_hellingerIntegral_one_sub hα).trans
    (lintegral_rnDeriv_rpow_mul_eq_hellingerIntegral_one_sub hμρ hνρ hα).symm

/-- When $\mu \ll \nu$ (with $\sigma$-finite $\nu$) and $\alpha < 0$,
$H_\alpha^{\mathrm{neg}}(\mu \Vert \nu) = \int (d\mu / d\nu)^\alpha \, d\nu$. -/
theorem negHellingerIntegral_of_ac {μ ν : Measure X} [SigmaFinite μ] [SigmaFinite ν]
    (hμν : μ ≪ ν) {α : ℝ} (hα : α < 0) :
    negHellingerIntegral α μ ν = ∫⁻ x, μ.rnDeriv ν x ^ α ∂ν := by
  rw [negHellingerIntegral_eq_lintegral_rnDeriv_mul hμν Measure.AbsolutelyContinuous.rfl hα]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_self ν] with x hx
  simp [hx]

/-- When $\neg \nu \ll \mu$ (with $\sigma$-finite $\mu, \nu$) and $\alpha < 0$,
$H_\alpha^{\mathrm{neg}}(\mu \Vert \nu) = \infty$. -/
theorem negHellingerIntegral_of_not_ac_right {μ ν : Measure X} [SigmaFinite μ] [SigmaFinite ν]
    (hνμ : ¬ ν ≪ μ) {α : ℝ} (hα : α < 0) :
    negHellingerIntegral α μ ν = ∞ := by
  rw [negHellingerIntegral_eq_hellingerIntegral_one_sub hα]
  exact hellingerIntegral_of_one_lt_of_not_ac (by linarith) hνμ

/-- For probability measures $\mu, \nu$ and $\alpha < 0$,
$1 \le H_\alpha^{\mathrm{neg}}(\mu \Vert \nu)$. -/
theorem one_le_negHellingerIntegral {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {α : ℝ} (hα : α < 0) :
    1 ≤ negHellingerIntegral α μ ν := by
  rw [negHellingerIntegral_eq_hellingerIntegral_one_sub hα]
  exact one_le_hellingerIntegral (by linarith)

/-- For any $\sigma$-finite measure $\mu$ and $\alpha < 0$,
$H_\alpha^{\mathrm{neg}}(\mu \Vert \mu) = \mu(X)$. -/
@[simp, grind =]
theorem negHellingerIntegral_self (μ : Measure X) [SigmaFinite μ] {α : ℝ} (hα : α < 0) :
    negHellingerIntegral α μ μ = μ Set.univ := by
  rw [negHellingerIntegral_eq_hellingerIntegral_one_sub hα]
  exact hellingerIntegral_self μ (by linarith)

/-- **Finite-alphabet summation formula for negative-order Hellinger integrals**: on a finite
measurable space $X$ with measurable singletons, for any finite measures $\mu, \nu$ and
$\alpha < 0$,
$H_\alpha^{\mathrm{neg}}(\mu \Vert \nu) =
  \sum_{x \in X} \mu(\{x\})^\alpha \nu(\{x\})^{1 - \alpha}$. -/
theorem negHellingerIntegral_fintype {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (μ ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {α : ℝ} (hα : α < 0) :
    negHellingerIntegral α μ ν = ∑ y : Y, μ {y} ^ α * ν {y} ^ (1 - α) := by
  have h1α : 1 < 1 - α := by linarith
  have h1α_pos : 0 < 1 - α := zero_lt_one.trans h1α
  rw [negHellingerIntegral_eq_hellingerIntegral_one_sub hα,
    hellingerIntegral_fintype_of_one_lt ν h1α]
  have hac_iff : ν ≪ μ ↔ ∀ y : Y, μ {y} = 0 → ν {y} = 0 := by
    refine ⟨fun h y hy ↦ h hy, fun h ↦ Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_⟩
    classical
    rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton]
    exact Finset.sum_eq_zero fun y hy ↦
      h y (measure_mono_null (Set.singleton_subset_iff.2 ((Set.toFinite s).mem_toFinset.1 hy)) hs)
  by_cases hdom : ∀ y : Y, μ {y} = 0 → ν {y} = 0
  · rw [ite_eq_left hdom]
    classical
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Y ↦ 0 < μ {y})]
    have hzero : ∑ y ∈ Finset.univ.filter (fun y : Y ↦ ¬ 0 < μ {y}),
        μ {y} ^ α * ν {y} ^ (1 - α) = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by
        have hμ0 : μ {y} = 0 := nonpos_iff_eq_zero.1 (not_lt.1 (Finset.mem_filter.1 hy).2)
        have hν0 : ν {y} = 0 := hdom y hμ0
        simp [hμ0, hν0, ENNReal.zero_rpow_of_pos h1α_pos]
    rw [hzero, add_zero]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [sub_sub_cancel, mul_comm]
  · rw [ite_eq_right hdom]
    push Not at hdom
    obtain ⟨y₀, hμ0, hν0⟩ := hdom
    symm
    rw [← top_le_iff]
    calc (∞ : ℝ≥0∞) = μ {y₀} ^ α * ν {y₀} ^ (1 - α) := by
          rw [hμ0, ENNReal.zero_rpow_of_neg hα,
            ENNReal.top_mul (ENNReal.rpow_pos (pos_iff_ne_zero.2 hν0) (measure_ne_top ν _)).ne']
      _ ≤ ∑ y : Y, μ {y} ^ α * ν {y} ^ (1 - α) :=
          Finset.single_le_sum (f := fun y : Y ↦ μ {y} ^ α * ν {y} ^ (1 - α))
            (fun _ _ ↦ zero_le) (Finset.mem_univ y₀)

end NegHellinger

/-! ### Negative-order Rényi divergence and skew symmetry -/

section NegRenyiDivergence

variable {X : Type*} [MeasurableSpace X]

/-- **Negative-order Rényi divergence** $D_\alpha^{\mathrm{neg}}(\mu \Vert \nu)$ for $\alpha < 0$,
taking values in $[-\infty, +\infty]$ (`EReal`) and defined as
$(\alpha - 1)^{-1} \log H_\alpha^{\mathrm{neg}}(\mu \Vert \nu)$. -/
noncomputable def negRenyiDiv (α : ℝ) (μ ν : Measure X) : EReal :=
  (((α - 1)⁻¹ : ℝ) : EReal) * ENNReal.log (negHellingerIntegral α μ ν)

/-- Definitional unfolding of `negRenyiDiv`. -/
theorem negRenyiDiv_def (α : ℝ) (μ ν : Measure X) :
    negRenyiDiv α μ ν =
      (((α - 1)⁻¹ : ℝ) : EReal) * ENNReal.log (negHellingerIntegral α μ ν) :=
  (rfl)

/-- **Global skew symmetry for negative-order Rényi divergence**: for any probability measures
$\mu, \nu$ and $\alpha < 0$,
$D_\alpha^{\mathrm{neg}}(\mu \Vert \nu) = \frac{\alpha}{1 - \alpha} D_{1 - \alpha}(\nu \Vert \mu)$
in $[-\infty, +\infty]$. -/
theorem negRenyiDiv_eq_mul_renyiDiv_one_sub {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {α : ℝ} (hα : α < 0) :
    negRenyiDiv α μ ν =
      ((α / (1 - α) : ℝ) : EReal) * (renyiDiv (ENNReal.ofReal (1 - α)) ν μ : EReal) := by
  have h1α : 1 < 1 - α := by linarith
  have h1α_pos : 0 < 1 - α := zero_lt_one.trans h1α
  have h1le : 1 ≤ hellingerIntegral (1 - α) ν μ := one_le_hellingerIntegral h1α
  have hlog_nn : 0 ≤ ENNReal.log (hellingerIntegral (1 - α) ν μ) :=
    ENNReal.zero_le_log_iff.2 h1le
  have hpos_inv : 0 < ((-α)⁻¹ : ℝ) := inv_pos.2 (neg_pos.2 hα)
  have hr_coe : ((renyiDiv (ENNReal.ofReal (1 - α)) ν μ : ℝ≥0∞) : EReal) =
      ((((-α)⁻¹ : ℝ) : EReal)) * ENNReal.log (hellingerIntegral (1 - α) ν μ) := by
    rw [renyiDiv_ofReal h1α_pos h1α.ne', show (1 - α - 1 : ℝ) = -α by ring,
      EReal.coe_toENNReal (mul_nonneg (EReal.coe_nonneg.2 hpos_inv.le) hlog_nn)]
  rw [negRenyiDiv_def, negHellingerIntegral_eq_hellingerIntegral_one_sub hα, hr_coe,
    ereal_coe_mul_coe_mul (α / (1 - α)) (-α)⁻¹
      (div_ne_zero hα.ne h1α_pos.ne') hpos_inv.ne']
  congr 2
  field_simp [hα.ne, h1α_pos.ne', (sub_ne_zero.2 (hα.trans zero_lt_one).ne)]
  ring

/-- Negated negative-order Rényi divergence expressed in `ℝ≥0∞` via positive-order `renyiDiv`:
$-D_\alpha^{\mathrm{neg}}(\mu \Vert \nu) =
  \frac{\alpha}{\alpha - 1} D_{1 - \alpha}(\nu \Vert \mu)$. -/
theorem neg_negRenyiDiv_eq {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α : ℝ} (hα : α < 0) :
    -negRenyiDiv α μ ν =
      ((ENNReal.ofReal (α / (α - 1)) * renyiDiv (ENNReal.ofReal (1 - α)) ν μ : ℝ≥0∞) : EReal) := by
  have h1α : 0 < 1 - α := by linarith
  have hα1_neg : α - 1 < 0 := sub_neg.2 (hα.trans zero_lt_one)
  have hcoef_pos : 0 < α / (α - 1) := div_pos_of_neg_of_neg hα hα1_neg
  have hneg_eq : -(α / (1 - α)) = α / (α - 1) := by
    field_simp [h1α.ne', hα1_neg.ne]
    ring
  rw [negRenyiDiv_eq_mul_renyiDiv_one_sub hα, ← EReal.neg_mul, ← EReal.coe_neg, hneg_eq,
    EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal, max_eq_left hcoef_pos.le]

/-- **Non-positivity of negative-order Rényi divergence**: for any probability measures $\nu, \mu$
and $\alpha < 0$, $D_\alpha^{\mathrm{neg}}(\nu \Vert \mu) \le 0$. -/
theorem negRenyiDiv_nonpos {ν μ : Measure X}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {α : ℝ} (hα : α < 0) :
    negRenyiDiv α ν μ ≤ 0 := by
  have h0 : (-0 : EReal) ≤ -negRenyiDiv α ν μ := by
    rw [neg_zero, neg_negRenyiDiv_eq hα]
    exact EReal.coe_ennreal_nonneg _
  exact EReal.neg_le_neg_iff.1 h0

/-- **Positive definiteness of negative-order Rényi divergence**: for probability measures
$\nu, \mu$ and $\alpha < 0$, $D_\alpha^{\mathrm{neg}}(\nu \Vert \mu) = 0$ if and only if
$\nu = \mu$. -/
theorem negRenyiDiv_eq_zero_iff {ν μ : Measure X}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {α : ℝ} (hα : α < 0) :
    negRenyiDiv α ν μ = 0 ↔ ν = μ := by
  have h1α : 0 < 1 - α := by linarith
  have hcoef_pos : 0 < α / (α - 1) := div_pos_of_neg_of_neg hα (sub_neg.2 (hα.trans zero_lt_one))
  have hiff : negRenyiDiv α ν μ = 0 ↔ -negRenyiDiv α ν μ = 0 :=
    ⟨fun h ↦ by simp [h], fun h ↦ by rw [← neg_neg (negRenyiDiv α ν μ), h, neg_zero]⟩
  rw [hiff, neg_negRenyiDiv_eq hα, EReal.coe_ennreal_eq_zero, mul_eq_zero,
    ENNReal.ofReal_eq_zero]
  exact ⟨fun h ↦ (renyiDiv_eq_zero_iff (ENNReal.ofReal_pos.2 h1α).ne').1
      (h.resolve_left hcoef_pos.not_ge) |>.symm,
    fun h ↦ Or.inr ((renyiDiv_eq_zero_iff (ENNReal.ofReal_pos.2 h1α).ne').2 h.symm)⟩

/-- Self negative-order Rényi divergence vanishes: $D_\alpha^{\mathrm{neg}}(\mu \Vert \mu) = 0$. -/
@[simp, grind =]
theorem negRenyiDiv_self (μ : Measure X) [IsProbabilityMeasure μ] {α : ℝ} (hα : α < 0) :
    negRenyiDiv α μ μ = 0 :=
  (negRenyiDiv_eq_zero_iff hα).2 rfl

/-- When $\neg \mu \ll \nu$ (for probability measures $\nu, \mu$ and $\alpha < 0$),
$D_\alpha^{\mathrm{neg}}(\nu \Vert \mu) = -\infty$ (`⊥`). -/
theorem negRenyiDiv_eq_bot_of_not_ac {ν μ : Measure X}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hμν : ¬ μ ≪ ν) {α : ℝ} (hα : α < 0) :
    negRenyiDiv α ν μ = ⊥ := by
  have hinv : (α - 1)⁻¹ < 0 := inv_lt_zero.2 (by linarith)
  rw [negRenyiDiv_def, negHellingerIntegral_of_not_ac_right hμν hα,
    ENNReal.log_top, EReal.coe_mul_top_of_neg hinv]

end NegRenyiDivergence

/-! ### Concavity in the first argument, setwise upper semi-continuity, and reverse DPI -/

section AxiomaticProperties

variable {X : Type*} [MeasurableSpace X]

private lemma negHellingerIntegral_smul_add_smul_le {ν₁ ν₂ μ : Measure X}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] [IsProbabilityMeasure μ]
    {α a b : ℝ} (hα : α < 0) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    negHellingerIntegral α (ENNReal.ofReal a • ν₁ + ENNReal.ofReal b • ν₂) μ ≤
      negHellingerIntegral α ν₁ μ ^ a * negHellingerIntegral α ν₂ μ ^ b := by
  have h1α : 0 < 1 - α := by linarith
  have hnegα : 0 < -α := neg_pos.2 hα
  let w₁ : ℝ≥0 := ⟨a, ha.le⟩
  let w₂ : ℝ≥0 := ⟨b, hb.le⟩
  have hw : w₁ + w₂ = 1 := NNReal.eq hab
  have hw₁ : (w₁ : ℝ≥0∞) = ENNReal.ofReal a := (ENNReal.ofReal_eq_coe_nnreal ha.le).symm
  have hw₂ : (w₂ : ℝ≥0∞) = ENNReal.ofReal b := (ENNReal.ofReal_eq_coe_nnreal hb.le).symm
  let ν : Measure X := (w₁ : ℝ≥0∞) • ν₁ + (w₂ : ℝ≥0∞) • ν₂
  have hν_eq : ENNReal.ofReal a • ν₁ + ENNReal.ofReal b • ν₂ = ν := by
    rw [← hw₁, ← hw₂]
  have : IsProbabilityMeasure ν :=
    ⟨by simp [ν, hw₁, hw₂, ← ENNReal.ofReal_add ha.le hb.le, hab]⟩
  let ρ : Measure X := ν₁ + ν₂ + μ
  have hν₁ρ : ν₁ ≪ ρ :=
    Measure.AbsolutelyContinuous.rfl.add_right ν₂ |>.add_right μ
  have hν₂ρ : ν₂ ≪ ρ :=
    (Measure.AbsolutelyContinuous.rfl.add_right' ν₁).add_right μ
  have hμρ : μ ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' (ν₁ + ν₂)
  have hνρ : ν ≪ ρ :=
    (Measure.smul_absolutelyContinuous.trans hν₁ρ).add_left
      (Measure.smul_absolutelyContinuous.trans hν₂ρ)
  have hν_rn : ν.rnDeriv ρ =ᵐ[ρ]
      fun x ↦ ENNReal.ofReal a * ν₁.rnDeriv ρ x + ENNReal.ofReal b * ν₂.rnDeriv ρ x := by
    have hadd := Measure.rnDeriv_add' (w₁ • ν₁) (w₂ • ν₂) ρ
    have hs₁ := Measure.rnDeriv_smul_left' ν₁ ρ w₁
    have hs₂ := Measure.rnDeriv_smul_left' ν₂ ρ w₂
    filter_upwards [hadd, hs₁, hs₂] with x h1 h2 h3
    rw [Pi.add_apply] at h1
    have h1' : (∂w₁ • ν₁ + w₂ • ν₂/∂ρ) x =
        (w₁ : ℝ≥0∞) * (∂ν₁/∂ρ) x + (w₂ : ℝ≥0∞) * (∂ν₂/∂ρ) x := by
      rw [h1, h2, h3]
      rfl
    change ((w₁ • ν₁ + w₂ • ν₂).rnDeriv ρ x) =
      ENNReal.ofReal a * ν₁.rnDeriv ρ x + ENNReal.ofReal b * ν₂.rnDeriv ρ x
    rw [h1', hw₁, hw₂]
  have hneg : ∀ y : ℝ≥0∞, y ^ α = (y ^ (-α))⁻¹ := fun y ↦ by
    rw [← ENNReal.rpow_neg, neg_neg]
  have hpt : ∀ᵐ x ∂ρ,
      ν.rnDeriv ρ x ^ α * μ.rnDeriv ρ x ^ (1 - α) ≤
        (ν₁.rnDeriv ρ x ^ α * μ.rnDeriv ρ x ^ (1 - α)) ^ a *
          (ν₂.rnDeriv ρ x ^ α * μ.rnDeriv ρ x ^ (1 - α)) ^ b := by
    filter_upwards [hν_rn, Measure.rnDeriv_ne_top ν₁ ρ, Measure.rnDeriv_ne_top ν₂ ρ,
      Measure.rnDeriv_ne_top μ ρ] with x hx hq₁_top hq₂_top hp_top
    rcases eq_or_ne (μ.rnDeriv ρ x) 0 with hp0 | hp0
    · simp only [hp0, ENNReal.zero_rpow_of_pos h1α, mul_zero, zero_mul,
        ENNReal.zero_rpow_of_pos ha, le_refl]
    have hp_pos : 0 < μ.rnDeriv ρ x := pos_iff_ne_zero.2 hp0
    have hp1α_pos : 0 < μ.rnDeriv ρ x ^ (1 - α) := ENNReal.rpow_pos hp_pos hp_top
    rcases eq_or_ne (ν₁.rnDeriv ρ x) 0 with hq₁0 | hq₁0
    · have hq₂_α_ne : ν₂.rnDeriv ρ x ^ α ≠ 0 := by
        rw [hneg]
        exact ENNReal.inv_ne_zero.2 (ENNReal.rpow_ne_top_of_nonneg hnegα.le hq₂_top)
      have hprod_pos : 0 < ν₂.rnDeriv ρ x ^ α * μ.rnDeriv ρ x ^ (1 - α) :=
        ENNReal.mul_pos hq₂_α_ne hp1α_pos.ne'
      have hq₂_pow_ne : (ν₂.rnDeriv ρ x ^ α * μ.rnDeriv ρ x ^ (1 - α)) ^ b ≠ 0 := by
        intro hzero
        exact hprod_pos.ne' ((ENNReal.rpow_eq_zero_iff.1 hzero).resolve_right
          (not_and_of_not_right _ hb.not_gt)).1
      have htop1 : (ν₁.rnDeriv ρ x ^ α * μ.rnDeriv ρ x ^ (1 - α)) ^ a = ∞ := by
        rw [hq₁0, ENNReal.zero_rpow_of_neg hα, ENNReal.top_mul hp1α_pos.ne',
          ENNReal.top_rpow_of_pos ha]
      rw [htop1, ENNReal.top_mul hq₂_pow_ne]
      exact le_top
    rcases eq_or_ne (ν₂.rnDeriv ρ x) 0 with hq₂0 | hq₂0
    · have hq₁_α_ne : ν₁.rnDeriv ρ x ^ α ≠ 0 := by
        rw [hneg]
        exact ENNReal.inv_ne_zero.2 (ENNReal.rpow_ne_top_of_nonneg hnegα.le hq₁_top)
      have hprod_pos : 0 < ν₁.rnDeriv ρ x ^ α * μ.rnDeriv ρ x ^ (1 - α) :=
        ENNReal.mul_pos hq₁_α_ne hp1α_pos.ne'
      have hq₁_pow_ne : (ν₁.rnDeriv ρ x ^ α * μ.rnDeriv ρ x ^ (1 - α)) ^ a ≠ 0 := by
        intro hzero
        exact hprod_pos.ne' ((ENNReal.rpow_eq_zero_iff.1 hzero).resolve_right
          (not_and_of_not_right _ ha.not_gt)).1
      have htop2 : (ν₂.rnDeriv ρ x ^ α * μ.rnDeriv ρ x ^ (1 - α)) ^ b = ∞ := by
        rw [hq₂0, ENNReal.zero_rpow_of_neg hα, ENNReal.top_mul hp1α_pos.ne',
          ENNReal.top_rpow_of_pos hb]
      rw [htop2, ENNReal.mul_top hq₁_pow_ne]
      exact le_top
    have hgm : ν₁.rnDeriv ρ x ^ a * ν₂.rnDeriv ρ x ^ b ≤ ν.rnDeriv ρ x := by
      have h := ENNReal.geom_mean_le_arith_mean2_weighted w₁ w₂ (ν₁.rnDeriv ρ x) (ν₂.rnDeriv ρ x) hw
      rwa [hw₁, hw₂, ← hx] at h
    have hrpow_le : ν.rnDeriv ρ x ^ α ≤ (ν₁.rnDeriv ρ x ^ a * ν₂.rnDeriv ρ x ^ b) ^ α := by
      rw [hneg (ν.rnDeriv ρ x), hneg (ν₁.rnDeriv ρ x ^ a * ν₂.rnDeriv ρ x ^ b)]
      exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow hgm hnegα.le)
    have ha_negα : 0 ≤ a * -α := mul_nonneg ha.le hnegα.le
    have hb_negα : 0 ≤ b * -α := mul_nonneg hb.le hnegα.le
    calc ν.rnDeriv ρ x ^ α * μ.rnDeriv ρ x ^ (1 - α)
        ≤ (ν₁.rnDeriv ρ x ^ a * ν₂.rnDeriv ρ x ^ b) ^ α * μ.rnDeriv ρ x ^ (1 - α) :=
          mul_le_mul_of_nonneg_right hrpow_le zero_le
      _ = (ν₁.rnDeriv ρ x ^ α * μ.rnDeriv ρ x ^ (1 - α)) ^ a *
            (ν₂.rnDeriv ρ x ^ α * μ.rnDeriv ρ x ^ (1 - α)) ^ b := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ ha.le, ENNReal.mul_rpow_of_nonneg _ _ hb.le]
          conv_lhs =>
            arg 1
            rw [hneg (ν₁.rnDeriv ρ x ^ a * ν₂.rnDeriv ρ x ^ b),
              ENNReal.mul_rpow_of_nonneg _ _ hnegα.le,
              ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
              ENNReal.mul_inv (.inr (ENNReal.rpow_ne_top_of_nonneg hb_negα hq₂_top))
                (.inl (ENNReal.rpow_ne_top_of_nonneg ha_negα hq₁_top)),
              ← ENNReal.rpow_neg, ← ENNReal.rpow_neg]
          conv_rhs =>
            rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          rw [show -(a * -α) = α * a by ring, show -(b * -α) = α * b by ring,
            show (ν₁.rnDeriv ρ x ^ (α * a) * μ.rnDeriv ρ x ^ ((1 - α) * a)) *
              (ν₂.rnDeriv ρ x ^ (α * b) * μ.rnDeriv ρ x ^ ((1 - α) * b)) =
              (ν₂.rnDeriv ρ x ^ (α * b) * ν₁.rnDeriv ρ x ^ (α * a)) *
              (μ.rnDeriv ρ x ^ ((1 - α) * a) * μ.rnDeriv ρ x ^ ((1 - α) * b)) by ring,
            ← ENNReal.rpow_add _ _ hp0 hp_top,
            show (1 - α) * a + (1 - α) * b = (1 - α) * (a + b) by ring, hab, mul_one]
          ring
  rw [hν_eq, negHellingerIntegral_eq_lintegral_rnDeriv_mul hνρ hμρ hα,
    negHellingerIntegral_eq_lintegral_rnDeriv_mul hν₁ρ hμρ hα,
    negHellingerIntegral_eq_lintegral_rnDeriv_mul hν₂ρ hμρ hα]
  exact (lintegral_mono_ae hpt).trans
    (ENNReal.lintegral_mul_norm_pow_le
      (((Measure.measurable_rnDeriv ν₁ ρ).pow_const α).mul
        ((Measure.measurable_rnDeriv μ ρ).pow_const (1 - α))).aemeasurable
      (((Measure.measurable_rnDeriv ν₂ ρ).pow_const α).mul
        ((Measure.measurable_rnDeriv μ ρ).pow_const (1 - α))).aemeasurable
      ha.le hb.le hab)

/-- **Concavity of negative-order Rényi divergence in its first argument**: for any probability
measures $\nu_1, \nu_2, \mu$, $\alpha < 0$, and $a, b \ge 0$ with $a + b = 1$,
$a D_\alpha^{\mathrm{neg}}(\nu_1 \Vert \mu) + b D_\alpha^{\mathrm{neg}}(\nu_2 \Vert \mu) \le
  D_\alpha^{\mathrm{neg}}(a \nu_1 + b \nu_2 \Vert \mu)$. -/
theorem negRenyiDiv_concave_left {ν₁ ν₂ μ : Measure X}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] [IsProbabilityMeasure μ]
    {α a b : ℝ} (hα : α < 0) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a : EReal) * negRenyiDiv α ν₁ μ + (b : EReal) * negRenyiDiv α ν₂ μ ≤
      negRenyiDiv α (ENNReal.ofReal a • ν₁ + ENNReal.ofReal b • ν₂) μ := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1
    simp
  set H₁ := negHellingerIntegral α ν₁ μ
  set H₂ := negHellingerIntegral α ν₂ μ
  set H := negHellingerIntegral α (ENNReal.ofReal a • ν₁ + ENNReal.ofReal b • ν₂) μ
  have hinv_neg : (α - 1)⁻¹ < 0 := inv_lt_zero.2 (by linarith)
  by_cases hH₁_top : H₁ = ∞
  · have hbot : negRenyiDiv α ν₁ μ = ⊥ := by
      change (((α - 1)⁻¹ : ℝ) : EReal) * ENNReal.log H₁ = ⊥
      rw [hH₁_top, ENNReal.log_top, EReal.coe_mul_top_of_neg hinv_neg]
    rw [hbot, EReal.coe_mul_bot_of_pos ha_pos, EReal.bot_add]
    exact bot_le
  by_cases hH₂_top : H₂ = ∞
  · have hbot : negRenyiDiv α ν₂ μ = ⊥ := by
      change (((α - 1)⁻¹ : ℝ) : EReal) * ENNReal.log H₂ = ⊥
      rw [hH₂_top, ENNReal.log_top, EReal.coe_mul_top_of_neg hinv_neg]
    rw [hbot, EReal.coe_mul_bot_of_pos hb_pos, EReal.add_bot]
    exact bot_le
  have h1_le_H₁ : 1 ≤ H₁ := one_le_negHellingerIntegral hα
  have h1_le_H₂ : 1 ≤ H₂ := one_le_negHellingerIntegral hα
  have h1_le_H : 1 ≤ H := by
    let : IsProbabilityMeasure (ENNReal.ofReal a • ν₁ + ENNReal.ofReal b • ν₂) :=
      ⟨by simp [← ENNReal.ofReal_add ha hb, hab]⟩
    exact one_le_negHellingerIntegral hα
  have hH₁_pos : 0 < H₁.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le h1_le_H₁).ne' hH₁_top
  have hH₂_pos : 0 < H₂.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le h1_le_H₂).ne' hH₂_top
  have hH_le : H ≤ H₁ ^ a * H₂ ^ b :=
    negHellingerIntegral_smul_add_smul_le hα ha_pos hb_pos hab
  have hH_top : H ≠ ∞ :=
    (hH_le.trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg ha hH₁_top)
      (ENNReal.rpow_lt_top_of_nonneg hb hH₂_top))).ne
  have hH_pos : 0 < H.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le h1_le_H).ne' hH_top
  have hH_eq : H = ENNReal.ofReal H.toReal := (ENNReal.ofReal_toReal hH_top).symm
  have hH₁_eq : H₁ = ENNReal.ofReal H₁.toReal := (ENNReal.ofReal_toReal hH₁_top).symm
  have hH₂_eq : H₂ = ENNReal.ofReal H₂.toReal := (ENNReal.ofReal_toReal hH₂_top).symm
  have hlog : Real.log H.toReal ≤ a * Real.log H₁.toReal + b * Real.log H₂.toReal := by
    have hreal_le : H.toReal ≤ H₁.toReal ^ a * H₂.toReal ^ b := by
      rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hH₁_pos.le a)
        (Real.rpow_nonneg hH₂_pos.le b)), ENNReal.ofReal_mul (Real.rpow_nonneg hH₁_pos.le a),
        ← ENNReal.ofReal_rpow_of_pos hH₁_pos, ← ENNReal.ofReal_rpow_of_pos hH₂_pos,
        ← hH_eq, ← hH₁_eq, ← hH₂_eq]
      exact hH_le
    calc Real.log H.toReal
        ≤ Real.log (H₁.toReal ^ a * H₂.toReal ^ b) := Real.log_le_log hH_pos hreal_le
      _ = a * Real.log H₁.toReal + b * Real.log H₂.toReal := by
          rw [Real.log_mul (Real.rpow_pos_of_pos hH₁_pos a).ne'
            (Real.rpow_pos_of_pos hH₂_pos b).ne',
            Real.log_rpow hH₁_pos, Real.log_rpow hH₂_pos]
  change (a : EReal) * ((((α - 1)⁻¹ : ℝ) : EReal) * ENNReal.log H₁) +
      (b : EReal) * ((((α - 1)⁻¹ : ℝ) : EReal) * ENNReal.log H₂) ≤
    (((α - 1)⁻¹ : ℝ) : EReal) * ENNReal.log H
  rw [hH_eq, hH₁_eq, hH₂_eq,
    ENNReal.log_ofReal_of_pos hH_pos, ENNReal.log_ofReal_of_pos hH₁_pos,
    ENNReal.log_ofReal_of_pos hH₂_pos]
  simp only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have h1 : (α - 1)⁻¹ * (a * Real.log H₁.toReal + b * Real.log H₂.toReal) ≤
      (α - 1)⁻¹ * Real.log H.toReal :=
    mul_le_mul_of_nonpos_left hlog hinv_neg.le
  linarith

private lemma sum_rpow_mul_rpow_one_sub_le_hellingerIntegral {μ ν : Measure X}
    [SigmaFinite μ] [SigmaFinite ν] {β : ℝ} (hβ : 1 < β) {ι : Type*} (s : Finset ι)
    {A : ι → Set X} (hAm : ∀ i ∈ s, MeasurableSet (A i))
    (hAd : PairwiseDisjoint (s : Set ι) A) :
    ∑ i ∈ s, μ (A i) ^ β * ν (A i) ^ (1 - β) ≤ hellingerIntegral β μ ν := by
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  have h1β_neg : 1 - β < 0 := sub_neg.2 hβ
  by_cases hμν : μ ≪ ν
  · rw [hellingerIntegral_of_one_lt_of_ac hβ hμν]
    have hterm : ∀ i ∈ s, μ (A i) ^ β * ν (A i) ^ (1 - β) ≤
        ∫⁻ x in A i, μ.rnDeriv ν x ^ β ∂ν := fun i hi ↦ by
      rcases eq_or_ne (μ (A i)) 0 with hμ0 | hμ0
      · simp [hμ0, ENNReal.zero_rpow_of_pos hβ_pos]
      rcases eq_or_ne (ν (A i)) 0 with hν0 | hν0
      · exact absurd (hμν hν0) hμ0
      rcases eq_or_ne (ν (A i)) ∞ with hν_top | hν_top
      · simp [hν_top, ENNReal.top_rpow_of_neg h1β_neg]
      have hμA_eq : μ (A i) = ∫⁻ x in A i, μ.rnDeriv ν x ∂ν :=
        (Measure.setLIntegral_rnDeriv' hμν (hAm i hi)).symm
      have hrs : β.HolderConjugate (β / (β - 1)) := by
        rw [Real.holderConjugate_iff]
        refine ⟨hβ, ?_⟩
        field_simp [hβ_pos.ne', (sub_pos.2 hβ).ne']
        ring
      have hholder : μ (A i) ≤ (∫⁻ x in A i, μ.rnDeriv ν x ^ β ∂ν) ^ (1 / β) *
          (ν (A i)) ^ (1 / (β / (β - 1))) := by
        rw [hμA_eq, ← lintegral_indicator (hAm i hi)]
        have hprod : (fun x ↦ (A i).indicator (μ.rnDeriv ν) x) =
            fun x ↦ (A i).indicator (μ.rnDeriv ν) x *
              (A i).indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
          ext x; by_cases hx : x ∈ A i <;> simp [hx]
        rw [hprod]
        refine (ENNReal.lintegral_mul_le_Lp_mul_Lq ν hrs
          ((Measure.measurable_rnDeriv μ ν).indicator (hAm i hi)).aemeasurable
          ((measurable_const : Measurable (fun _ : X ↦ (1 : ℝ≥0∞))).indicator
            (hAm i hi)).aemeasurable).trans_eq ?_
        congr 1
        · rw [← lintegral_indicator (hAm i hi)]
          congr 1
          refine lintegral_congr fun x ↦ ?_
          by_cases hx : x ∈ A i
          · simp [hx]
          · simp [hx, ENNReal.zero_rpow_of_pos hβ_pos]
        · have hind : (fun x ↦ (A i).indicator (fun _ : X ↦ (1 : ℝ≥0∞)) x ^ (β / (β - 1))) =
              (A i).indicator (fun _ : X ↦ (1 : ℝ≥0∞)) := by
            ext x
            by_cases hx : x ∈ A i
            · simp [hx]
            · simp [hx, ENNReal.zero_rpow_of_pos (div_pos hβ_pos (sub_pos.2 hβ))]
          rw [hind, lintegral_indicator (hAm i hi), setLIntegral_const, one_mul]
      have hpow := ENNReal.rpow_le_rpow hholder hβ_pos.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hβ_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel hβ_pos.ne', ENNReal.rpow_one,
        show 1 / (β / (β - 1)) * β = β - 1 by
          field_simp [hβ_pos.ne', (sub_pos.2 hβ).ne']] at hpow
      calc μ (A i) ^ β * ν (A i) ^ (1 - β)
          ≤ ((∫⁻ x in A i, μ.rnDeriv ν x ^ β ∂ν) * ν (A i) ^ (β - 1)) * ν (A i) ^ (1 - β) :=
            mul_le_mul_of_nonneg_right hpow zero_le
        _ = ∫⁻ x in A i, μ.rnDeriv ν x ^ β ∂ν := by
            rw [mul_assoc, ← ENNReal.rpow_add _ _ hν0 hν_top,
              show (β - 1) + (1 - β) = 0 by ring, ENNReal.rpow_zero, mul_one]
    calc ∑ i ∈ s, μ (A i) ^ β * ν (A i) ^ (1 - β)
        ≤ ∑ i ∈ s, ∫⁻ x in A i, μ.rnDeriv ν x ^ β ∂ν := Finset.sum_le_sum hterm
      _ = ∫⁻ x in ⋃ i ∈ s, A i, μ.rnDeriv ν x ^ β ∂ν :=
          (lintegral_biUnion_finset hAd hAm _).symm
      _ ≤ ∫⁻ x, μ.rnDeriv ν x ^ β ∂ν := setLIntegral_le_lintegral _ _
  · rw [hellingerIntegral_of_one_lt_of_not_ac hβ hμν]
    exact le_top

private lemma lintegral_eapprox_rpow_le_partition {μ ν : Measure X}
    [SigmaFinite μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) {β : ℝ} (hβ : 1 < β) (n : ℕ) :
    ∃ (s : Finset ℝ≥0∞) (A : ℝ≥0∞ → Set X),
      (∀ c ∈ s, MeasurableSet (A c)) ∧
      PairwiseDisjoint (s : Set ℝ≥0∞) A ∧
      ∫⁻ x, (SimpleFunc.eapprox (μ.rnDeriv ν) n x) ^ β ∂ν ≤
        ∑ c ∈ s, μ (A c) ^ β * ν (A c) ^ (1 - β) := by
  classical
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  let sf : SimpleFunc X ℝ≥0∞ := SimpleFunc.eapprox (μ.rnDeriv ν) n
  refine ⟨sf.range, fun c ↦ sf ⁻¹' {c}, fun c _ ↦ sf.measurableSet_preimage {c}, ?_, ?_⟩
  · intro c₁ _ c₂ _ hne
    exact (Set.disjoint_singleton.2 hne).preimage sf
  · have hsf_eq : ∀ x : X, sf x ^ β =
        ∑ c ∈ sf.range, (sf ⁻¹' {c}).indicator (fun _ ↦ c ^ β) x := fun x ↦ by
      rw [Finset.sum_eq_single (sf x)]
      · simp
      · intro c _ hne
        simp [hne.symm]
      · intro hnot
        exact absurd (SimpleFunc.mem_range_self sf x) hnot
    have hint_sum : ∀ s : Finset ℝ≥0∞,
        ∫⁻ x, ∑ c ∈ s, (sf ⁻¹' {c}).indicator (fun _ ↦ c ^ β) x ∂ν =
          ∑ c ∈ s, c ^ β * ν (sf ⁻¹' {c}) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          rw [lintegral_add_left (measurable_const.indicator (sf.measurableSet_preimage {a})),
            lintegral_indicator (sf.measurableSet_preimage {a}), setLIntegral_const, ih]
    have hint_sf : ∫⁻ x, sf x ^ β ∂ν = ∑ c ∈ sf.range, c ^ β * ν (sf ⁻¹' {c}) := by
      rw [lintegral_congr hsf_eq, hint_sum sf.range]
    rw [hint_sf]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    let Ac : Set X := sf ⁻¹' {c}
    have hAc : MeasurableSet Ac := sf.measurableSet_preimage {c}
    rcases eq_or_ne (ν Ac) 0 with hν0 | hν0
    · simp [Ac, hν0]
    have hν_top : ν Ac ≠ ∞ := measure_ne_top ν Ac
    have hle_on : ∀ x ∈ Ac, c ≤ μ.rnDeriv ν x := fun x hx ↦ by
      have hcx : sf x = c := hx
      rw [← hcx]
      exact ge_of_tendsto (SimpleFunc.tendsto_eapprox (Measure.measurable_rnDeriv μ ν) x)
        ((eventually_ge_atTop n).mono fun m hm ↦ SimpleFunc.monotone_eapprox (μ.rnDeriv ν) hm x)
    have hc_mul_le : c * ν Ac ≤ μ Ac := by
      calc c * ν Ac = ∫⁻ _ in Ac, c ∂ν := (setLIntegral_const Ac c).symm
        _ ≤ ∫⁻ x in Ac, μ.rnDeriv ν x ∂ν := setLIntegral_mono' hAc hle_on
        _ = μ Ac := Measure.setLIntegral_rnDeriv' hμν hAc
    have hc_le_div : c ≤ μ Ac / ν Ac :=
      (ENNReal.le_div_iff_mul_le (.inl hν0) (.inl hν_top)).2 hc_mul_le
    calc c ^ β * ν Ac
        ≤ (μ Ac / ν Ac) ^ β * ν Ac :=
          mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hc_le_div hβ_pos.le) zero_le
      _ = μ Ac ^ β * (ν Ac ^ (-β) * ν Ac) := by
          rw [div_eq_mul_inv, ENNReal.mul_rpow_of_nonneg _ _ hβ_pos.le,
            ENNReal.inv_rpow, ← ENNReal.rpow_neg]
          ring
      _ = μ Ac ^ β * ν Ac ^ (1 - β) := by
          nth_rw 2 [← ENNReal.rpow_one (ν Ac)]
          rw [← ENNReal.rpow_add _ _ hν0 hν_top, neg_add_eq_sub]

private lemma ennreal_add_liminf_le {ι : Type*} (f g : ι → ℝ≥0∞) (l : Filter ι) :
    Filter.liminf f l + Filter.liminf g l ≤ Filter.liminf (fun i ↦ f i + g i) l := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε htop ↦ ?_
  have hf_lt : Filter.liminf f l < ∞ :=
    lt_of_le_of_lt (Filter.liminf_le_liminf (Eventually.of_forall fun _ ↦ le_self_add)) htop
  have hg_lt : Filter.liminf g l < ∞ :=
    lt_of_le_of_lt (Filter.liminf_le_liminf (Eventually.of_forall fun _ ↦ le_add_self)) htop
  have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 := ENNReal.div_pos (ENNReal.coe_pos.2 hε).ne' (by norm_num)
  have hf_le : ∀ᶠ i in l, Filter.liminf f l - (ε : ℝ≥0∞) / 2 ≤ f i := by
    rcases eq_or_ne (Filter.liminf f l) 0 with hf0 | hf0
    · exact Eventually.of_forall fun _ ↦ by simp [hf0]
    exact (Filter.eventually_lt_of_lt_liminf (ENNReal.sub_lt_self hf_lt.ne hf0 hε2.ne')).mono
      fun _ h ↦ h.le
  have hg_le : ∀ᶠ i in l, Filter.liminf g l - (ε : ℝ≥0∞) / 2 ≤ g i := by
    rcases eq_or_ne (Filter.liminf g l) 0 with hg0 | hg0
    · exact Eventually.of_forall fun _ ↦ by simp [hg0]
    exact (Filter.eventually_lt_of_lt_liminf (ENNReal.sub_lt_self hg_lt.ne hg0 hε2.ne')).mono
      fun _ h ↦ h.le
  have hsum_le : (Filter.liminf f l - (ε : ℝ≥0∞) / 2) + (Filter.liminf g l - (ε : ℝ≥0∞) / 2) ≤
      Filter.liminf (fun i ↦ f i + g i) l :=
    Filter.le_liminf_of_le (by isBoundedDefault) ((hf_le.and hg_le).mono fun _ ⟨h1, h2⟩ ↦
      add_le_add h1 h2)
  calc Filter.liminf f l + Filter.liminf g l
      ≤ ((Filter.liminf f l - (ε : ℝ≥0∞) / 2) + (ε : ℝ≥0∞) / 2) +
        ((Filter.liminf g l - (ε : ℝ≥0∞) / 2) + (ε : ℝ≥0∞) / 2) :=
        add_le_add le_tsub_add le_tsub_add
    _ = ((Filter.liminf f l - (ε : ℝ≥0∞) / 2) + (Filter.liminf g l - (ε : ℝ≥0∞) / 2)) +
        ((ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2) := by ring
    _ = ((Filter.liminf f l - (ε : ℝ≥0∞) / 2) + (Filter.liminf g l - (ε : ℝ≥0∞) / 2)) +
        (ε : ℝ≥0∞) := by rw [ENNReal.add_halves]
    _ ≤ Filter.liminf (fun i ↦ f i + g i) l + (ε : ℝ≥0∞) := by gcongr

private lemma finset_sum_liminf_le {ι κ : Type*} (s : Finset κ) (f : κ → ι → ℝ≥0∞)
    (l : Filter ι) :
    ∑ k ∈ s, Filter.liminf (fun i ↦ f k i) l ≤ Filter.liminf (fun i ↦ ∑ k ∈ s, f k i) l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine (add_le_add_right ih _).trans ?_
      refine (ennreal_add_liminf_le _ _ l).trans_eq ?_
      refine Filter.liminf_congr (Eventually.of_forall fun i ↦ ?_)
      rw [Finset.sum_insert ha]

private lemma tendsto_le_liminf_rpow_mul_rpow_one_sub {ι : Type*} (l : Filter ι) [l.NeBot]
    {a b : ι → ℝ≥0∞} {a₀ b₀ : ℝ≥0∞} (ha₀_top : a₀ ≠ ∞) (hb₀_top : b₀ ≠ ∞)
    (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀)) {β : ℝ} (hβ : 1 < β) :
    a₀ ^ β * b₀ ^ (1 - β) ≤ Filter.liminf (fun i ↦ a i ^ β * b i ^ (1 - β)) l := by
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  have h1β_neg : 1 - β < 0 := sub_neg.2 hβ
  rcases eq_or_ne a₀ 0 with rfl | ha₀
  · simp [ENNReal.zero_rpow_of_pos hβ_pos]
  have ha_pow_ne : a₀ ^ β ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 ha₀) ha₀_top).ne'
  rcases eq_or_ne b₀ 0 with rfl | hb₀
  · rw [ENNReal.zero_rpow_of_neg h1β_neg, ENNReal.mul_top ha_pow_ne, le_liminf_iff]
    intro M hM
    have htend_top : Tendsto (fun i ↦ (b i) ^ (1 - β)) l (𝓝 ∞) := by
      have h0 : (0 : ℝ≥0∞) ^ (1 - β) = ∞ := ENNReal.zero_rpow_of_neg h1β_neg
      have h := (ENNReal.continuous_rpow_const (y := 1 - β)).tendsto 0 |>.comp hb
      rwa [h0] at h
    have hprod_top : Tendsto (fun i ↦ a i ^ β * b i ^ (1 - β)) l (𝓝 ∞) := by
      have ha_pow : Tendsto (fun i ↦ a i ^ β) l (𝓝 (a₀ ^ β)) :=
        (ENNReal.continuous_rpow_const (y := β)).tendsto a₀ |>.comp ha
      have hmul := ENNReal.Tendsto.mul ha_pow (.inl ha_pow_ne) htend_top (.inl ENNReal.top_ne_zero)
      rwa [ENNReal.mul_top ha_pow_ne] at hmul
    exact hprod_top.eventually (Ioi_mem_nhds hM)
  · have ha_pow : Tendsto (fun i ↦ a i ^ β) l (𝓝 (a₀ ^ β)) :=
      (ENNReal.continuous_rpow_const (y := β)).tendsto a₀ |>.comp ha
    have hb_pow : Tendsto (fun i ↦ b i ^ (1 - β)) l (𝓝 (b₀ ^ (1 - β))) :=
      (ENNReal.continuous_rpow_const (y := 1 - β)).tendsto b₀ |>.comp hb
    have hb_pow_ne : b₀ ^ (1 - β) ≠ 0 :=
      (ENNReal.rpow_pos (pos_iff_ne_zero.2 hb₀) hb₀_top).ne'
    have hprod : Tendsto (fun i ↦ a i ^ β * b i ^ (1 - β)) l (𝓝 (a₀ ^ β * b₀ ^ (1 - β))) :=
      ENNReal.Tendsto.mul ha_pow (.inl ha_pow_ne) hb_pow (.inl hb_pow_ne)
    exact hprod.liminf_eq.ge

/-- **Lower semi-continuity of supercritical Hellinger integrals ($\beta > 1$) under setwise
convergence**: if nets of probability measures $\mu_i \to \mu$ and $\nu_i \to \nu$ setwise
(i.e. $\mu_i(A) \to \mu(A)$ and $\nu_i(A) \to \nu(A)$ for every measurable $A$), then
$H_\beta(\mu \Vert \nu) \le \liminf_i H_\beta(\mu_i \Vert \nu_i)$. -/
theorem le_liminf_hellingerIntegral_of_setwise {ι : Type*} (l : Filter ι) [l.NeBot]
    {μs νs : ι → Measure X} {μ ν : Measure X}
    [∀ i, IsProbabilityMeasure (μs i)] [∀ i, IsProbabilityMeasure (νs i)]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ A : Set X, MeasurableSet A → Tendsto (fun i ↦ μs i A) l (𝓝 (μ A)))
    (hν : ∀ A : Set X, MeasurableSet A → Tendsto (fun i ↦ νs i A) l (𝓝 (ν A)))
    {β : ℝ} (hβ : 1 < β) :
    hellingerIntegral β μ ν ≤ Filter.liminf (fun i ↦ hellingerIntegral β (μs i) (νs i)) l := by
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  have hpart : ∀ {m : ℕ} (s : Finset (Fin m)) (A : Fin m → Set X),
      (∀ k ∈ s, MeasurableSet (A k)) → PairwiseDisjoint (s : Set (Fin m)) A →
      ∑ k ∈ s, μ (A k) ^ β * ν (A k) ^ (1 - β) ≤
        Filter.liminf (fun i ↦ hellingerIntegral β (μs i) (νs i)) l := by
    intro m s A hAm hAd
    calc ∑ k ∈ s, μ (A k) ^ β * ν (A k) ^ (1 - β)
        ≤ ∑ k ∈ s, Filter.liminf (fun i ↦ μs i (A k) ^ β * νs i (A k) ^ (1 - β)) l :=
          Finset.sum_le_sum fun k hk ↦
            tendsto_le_liminf_rpow_mul_rpow_one_sub l (measure_ne_top μ _) (measure_ne_top ν _)
              (hμ (A k) (hAm k hk)) (hν (A k) (hAm k hk)) hβ
      _ ≤ Filter.liminf (fun i ↦ ∑ k ∈ s, μs i (A k) ^ β * νs i (A k) ^ (1 - β)) l :=
          finset_sum_liminf_le s (fun k i ↦ μs i (A k) ^ β * νs i (A k) ^ (1 - β)) l
      _ ≤ Filter.liminf (fun i ↦ hellingerIntegral β (μs i) (νs i)) l :=
          Filter.liminf_le_liminf
            (Eventually.of_forall fun i ↦
              sum_rpow_mul_rpow_one_sub_le_hellingerIntegral hβ s hAm hAd)
  by_cases hμν : μ ≪ ν
  · rw [hellingerIntegral_of_one_lt_of_ac hβ hμν]
    have hiSup : ∫⁻ x, μ.rnDeriv ν x ^ β ∂ν =
        ⨆ n : ℕ, ∫⁻ x, (SimpleFunc.eapprox (μ.rnDeriv ν) n x) ^ β ∂ν := by
      have hmono : Monotone fun n (x : X) ↦ (SimpleFunc.eapprox (μ.rnDeriv ν) n x) ^ β :=
        fun m n hmn x ↦ ENNReal.rpow_le_rpow (SimpleFunc.monotone_eapprox _ hmn x) hβ_pos.le
      have hmeas : ∀ n : ℕ, Measurable fun x : X ↦ (SimpleFunc.eapprox (μ.rnDeriv ν) n x) ^ β :=
        fun n ↦ (SimpleFunc.measurable _).pow_const β
      have hsup : (fun x ↦ ⨆ n : ℕ, (SimpleFunc.eapprox (μ.rnDeriv ν) n x) ^ β) =
          fun x ↦ μ.rnDeriv ν x ^ β := by
        ext x
        have htend : Tendsto (fun n ↦ (SimpleFunc.eapprox (μ.rnDeriv ν) n x) ^ β) atTop
            (𝓝 (μ.rnDeriv ν x ^ β)) :=
          (ENNReal.continuous_rpow_const (y := β)).tendsto (μ.rnDeriv ν x) |>.comp
            (SimpleFunc.tendsto_eapprox (Measure.measurable_rnDeriv μ ν) x)
        exact tendsto_nhds_unique (tendsto_atTop_iSup fun m n hmn ↦ hmono hmn x) htend
      rw [← hsup, lintegral_iSup hmeas hmono]
    rw [hiSup]
    refine iSup_le fun n ↦ ?_
    obtain ⟨s, A, hAm, hAd, hle⟩ := lintegral_eapprox_rpow_le_partition hμν hβ n
    refine hle.trans ?_
    let m : ℕ := s.card
    let e : s ≃ Fin m := Finset.equivFin s
    let s' : Finset (Fin m) := Finset.univ
    let A' : Fin m → Set X := fun k ↦ A (e.symm k)
    have hAm' : ∀ k ∈ s', MeasurableSet (A' k) := fun k _ ↦ hAm _ (e.symm k).property
    have hAd' : PairwiseDisjoint (s' : Set (Fin m)) A' := fun k₁ _ k₂ _ hne ↦
      hAd (e.symm k₁).property (e.symm k₂).property (fun h ↦ hne (e.symm.injective (Subtype.ext h)))
    calc ∑ c ∈ s, μ (A c) ^ β * ν (A c) ^ (1 - β)
        = ∑ k ∈ s', μ (A' k) ^ β * ν (A' k) ^ (1 - β) := by
          rw [← Finset.sum_coe_sort s]
          refine Fintype.sum_equiv e _ _ fun k ↦ ?_
          change μ (A k.val) ^ β * ν (A k.val) ^ (1 - β) =
            μ (A (e.symm (e k)).val) ^ β * ν (A (e.symm (e k)).val) ^ (1 - β)
          rw [e.symm_apply_apply]
      _ ≤ Filter.liminf (fun i ↦ hellingerIntegral β (μs i) (νs i)) l :=
          hpart s' A' hAm' hAd'
  · have hex : ∃ A : Set X, MeasurableSet A ∧ ν A = 0 ∧ μ A ≠ 0 := by
      by_contra! hall
      exact hμν (Measure.AbsolutelyContinuous.mk fun A hA hνA ↦ hall A hA hνA)
    rcases hex with ⟨A, hA, hνA, hμA⟩
    rw [hellingerIntegral_of_one_lt_of_not_ac hβ hμν]
    have h1 : μ A ^ β * ν A ^ (1 - β) ≤
        Filter.liminf (fun i ↦ hellingerIntegral β (μs i) (νs i)) l := by
      have h := hpart Finset.univ (fun _ : Fin 1 ↦ A) (fun _ _ ↦ hA)
        (fun i _ j _ hij ↦ absurd (Subsingleton.elim i j) hij)
      simpa using h
    rw [hνA, ENNReal.zero_rpow_of_neg (sub_neg.2 hβ),
      ENNReal.mul_top (ENNReal.rpow_pos (pos_iff_ne_zero.2 hμA) (measure_ne_top μ A)).ne'] at h1
    exact h1

/-- **Upper semi-continuity of negative-order Rényi divergence in the pair $(\nu, \mu)$ under
setwise convergence**: if nets of probability measures $\nu_i \to \nu$ and $\mu_i \to \mu$
setwise on all measurable sets, then for any $\alpha < 0$,
$\limsup_i D_\alpha^{\mathrm{neg}}(\nu_i \Vert \mu_i) \le
  D_\alpha^{\mathrm{neg}}(\nu \Vert \mu)$. -/
theorem tendsto_limsup_negRenyiDiv_le {ι : Type*} (l : Filter ι) [l.NeBot]
    {νs μs : ι → Measure X} {ν μ : Measure X}
    [∀ i, IsProbabilityMeasure (νs i)] [∀ i, IsProbabilityMeasure (μs i)]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hν : ∀ A : Set X, MeasurableSet A → Tendsto (fun i ↦ νs i A) l (𝓝 (ν A)))
    (hμ : ∀ A : Set X, MeasurableSet A → Tendsto (fun i ↦ μs i A) l (𝓝 (μ A)))
    {α : ℝ} (hα : α < 0) :
    Filter.limsup (fun i ↦ negRenyiDiv α (νs i) (μs i)) l ≤ negRenyiDiv α ν μ := by
  have h1α : 1 < 1 - α := by linarith
  have hinv_neg : (α - 1)⁻¹ < 0 := inv_lt_zero.2 (by linarith)
  have hH_liminf : hellingerIntegral (1 - α) μ ν ≤
      Filter.liminf (fun i ↦ hellingerIntegral (1 - α) (μs i) (νs i)) l :=
    le_liminf_hellingerIntegral_of_setwise l hμ hν h1α
  rw [Filter.limsup_le_iff]
  intro b hb
  by_cases hb_bot : b = ⊥
  · exfalso
    exact (hb_bot ▸ hb).not_ge bot_le
  by_cases hb_top : b = ⊤
  · rw [hb_top]
    exact Eventually.of_forall fun _ ↦ (negRenyiDiv_nonpos hα).trans_lt (EReal.coe_lt_top 0)
  lift b to ℝ using ⟨hb_top, hb_bot⟩
  rcases lt_or_ge 0 b with hb_pos | _
  · exact Eventually.of_forall fun _ ↦
      (negRenyiDiv_nonpos hα).trans_lt (EReal.coe_lt_coe_iff.2 hb_pos)
  set M : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((α - 1) * b))
  have hM_lt : M < hellingerIntegral (1 - α) μ ν := by
    by_cases htop : hellingerIntegral (1 - α) μ ν = ∞
    · rw [htop]; exact ENNReal.ofReal_lt_top
    have h1 : 1 ≤ hellingerIntegral (1 - α) μ ν := one_le_hellingerIntegral h1α
    have hpos : 0 < (hellingerIntegral (1 - α) μ ν).toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le h1).ne' htop
    rw [negRenyiDiv_def, negHellingerIntegral_eq_hellingerIntegral_one_sub hα,
      ENNReal.log_pos_real (zero_lt_one.trans_le h1).ne' htop,
      ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hb
    have hlt_log : (α - 1) * b < Real.log (hellingerIntegral (1 - α) μ ν).toReal := by
      calc (α - 1) * b
          < (α - 1) * ((α - 1)⁻¹ * Real.log (hellingerIntegral (1 - α) μ ν).toReal) :=
            mul_lt_mul_of_neg_left hb (by linarith)
        _ = Real.log (hellingerIntegral (1 - α) μ ν).toReal := by
            rw [← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul]
    rw [← ENNReal.ofReal_toReal htop, ENNReal.ofReal_lt_ofReal_iff hpos]
    exact (Real.exp_lt_exp.2 hlt_log).trans_eq (Real.exp_log hpos)
  have hev : ∀ᶠ i in l, M < hellingerIntegral (1 - α) (μs i) (νs i) :=
    Filter.eventually_lt_of_lt_liminf (hM_lt.trans_le hH_liminf)
  filter_upwards [hev] with i hi
  rw [negRenyiDiv_def, negHellingerIntegral_eq_hellingerIntegral_one_sub hα]
  by_cases htopi : hellingerIntegral (1 - α) (μs i) (νs i) = ∞
  · rw [htopi, ENNReal.log_top, EReal.coe_mul_top_of_neg hinv_neg]
    exact EReal.bot_lt_coe b
  have h1i : 1 ≤ hellingerIntegral (1 - α) (μs i) (νs i) := one_le_hellingerIntegral h1α
  have hposi : 0 < (hellingerIntegral (1 - α) (μs i) (νs i)).toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le h1i).ne' htopi
  have hexp_lt : Real.exp ((α - 1) * b) < (hellingerIntegral (1 - α) (μs i) (νs i)).toReal := by
    rw [← ENNReal.ofReal_lt_ofReal_iff hposi, ENNReal.ofReal_toReal htopi]
    exact hi
  have hlogi : (α - 1) * b < Real.log (hellingerIntegral (1 - α) (μs i) (νs i)).toReal := by
    rw [← Real.log_exp ((α - 1) * b)]
    exact Real.log_lt_log (Real.exp_pos _) hexp_lt
  rw [ENNReal.log_pos_real (zero_lt_one.trans_le h1i).ne' htopi, ← EReal.coe_mul,
    EReal.coe_lt_coe_iff]
  calc (α - 1)⁻¹ * Real.log (hellingerIntegral (1 - α) (μs i) (νs i)).toReal
      < (α - 1)⁻¹ * ((α - 1) * b) := mul_lt_mul_of_neg_left hlogi hinv_neg
    _ = b := by rw [← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]

/-- **Reverse data processing inequality for Markov kernels ($\alpha < 0$)**: for any Markov
kernel $K : X \to Y$, probability measures $\nu, \mu$ on $X$, and $\alpha < 0$,
$D_\alpha^{\mathrm{neg}}(\nu \Vert \mu) \le D_\alpha^{\mathrm{neg}}(K \circ \nu \Vert K \circ \mu)$.
-/
theorem negRenyiDiv_le_comp {Y : Type*} [MeasurableSpace Y]
    {ν μ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (K : Kernel X Y) [IsMarkovKernel K] {α : ℝ} (hα : α < 0) :
    negRenyiDiv α ν μ ≤ negRenyiDiv α (K ∘ₘ ν) (K ∘ₘ μ) := by
  rw [negRenyiDiv_eq_mul_renyiDiv_one_sub hα, negRenyiDiv_eq_mul_renyiDiv_one_sub hα]
  exact ereal_mul_le_mul_of_neg (div_neg_of_neg_of_pos hα (by linarith))
    (EReal.coe_ennreal_le_coe_ennreal_iff.2 (renyiDiv_comp_right_le (ENNReal.ofReal (1 - α)) K))

/-- **Reverse data processing inequality for measurable maps ($\alpha < 0$)**: for any measurable
map $g : X \to Y$, probability measures $\nu, \mu$ on $X$, and $\alpha < 0$,
$D_\alpha^{\mathrm{neg}}(\nu \Vert \mu) \le D_\alpha^{\mathrm{neg}}(g_* \nu \Vert g_* \mu)$. -/
theorem negRenyiDiv_le_map {Y : Type*} [MeasurableSpace Y]
    {ν μ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {g : X → Y} (hg : Measurable g) {α : ℝ} (hα : α < 0) :
    negRenyiDiv α ν μ ≤ negRenyiDiv α (ν.map g) (μ.map g) := by
  rw [negRenyiDiv_eq_mul_renyiDiv_one_sub hα, negRenyiDiv_eq_mul_renyiDiv_one_sub hα]
  exact ereal_mul_le_mul_of_neg (div_neg_of_neg_of_pos hα (by linarith))
    (EReal.coe_ennreal_le_coe_ennreal_iff.2 (renyiDiv_map_le (ENNReal.ofReal (1 - α)) hg))

end AxiomaticProperties

/-! ### Global order monotonicity across $[-\infty, +\infty]$ and full skew symmetry -/

section GlobalMonotonicityAndSkewSymmetry

variable {X : Type*} [MeasurableSpace X]

private lemma negRenyiDiv_mono_of_neg {ν μ : Measure X}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {α₁ α₂ : ℝ} (h12 : α₁ ≤ α₂) (hα₂ : α₂ < 0) :
    negRenyiDiv α₁ ν μ ≤ negRenyiDiv α₂ ν μ := by
  have hα₁ : α₁ < 0 := h12.trans_lt hα₂
  have h1α₁ : 0 < 1 - α₁ := by linarith
  have h1α₂ : 0 < 1 - α₂ := by linarith
  have hcoef : α₂ / (α₂ - 1) ≤ α₁ / (α₁ - 1) := by
    have hdiff : 0 ≤ α₁ / (α₁ - 1) - α₂ / (α₂ - 1) := by
      have hid : α₁ / (α₁ - 1) - α₂ / (α₂ - 1) = (α₂ - α₁) / ((1 - α₁) * (1 - α₂)) := by
        field_simp [sub_ne_zero.2 (hα₁.trans zero_lt_one).ne,
          sub_ne_zero.2 (hα₂.trans zero_lt_one).ne, h1α₁.ne', h1α₂.ne']
        ring
      rw [hid]
      exact div_nonneg (sub_nonneg.2 h12) (mul_nonneg h1α₁.le h1α₂.le)
    linarith
  have hmul : ENNReal.ofReal (α₂ / (α₂ - 1)) * renyiDiv (ENNReal.ofReal (1 - α₂)) μ ν ≤
      ENNReal.ofReal (α₁ / (α₁ - 1)) * renyiDiv (ENNReal.ofReal (1 - α₁)) μ ν :=
    mul_le_mul' (ENNReal.ofReal_le_ofReal hcoef)
      (renyiDiv_le_renyiDiv (ENNReal.ofReal_le_ofReal (by linarith)))
  have hneg : -negRenyiDiv α₂ ν μ ≤ -negRenyiDiv α₁ ν μ := by
    rw [neg_negRenyiDiv_eq hα₁, neg_negRenyiDiv_eq hα₂, EReal.coe_ennreal_le_coe_ennreal_iff]
    exact hmul
  exact EReal.neg_le_neg_iff.1 hneg

/-- **Extended-order Rényi divergence** $D_\alpha(\nu \Vert \mu) \in [-\infty, +\infty]$ across all
orders $\alpha \in [-\infty, +\infty]$ (`EReal`):
- $-\mathrm{maxDiv}\,\mu\,\nu$ at $\alpha = -\infty$ (`⊥`),
- `negRenyiDiv α.toReal ν μ` for $-\infty < \alpha < 0$,
- `(renyiDiv (ENNReal.ofReal α.toReal) ν μ : EReal)` for $0 \le \alpha < +\infty$,
- `(maxDiv ν μ : EReal)` at $\alpha = +\infty$ (`⊤`). -/
noncomputable def extRenyiDiv (α : EReal) (ν μ : Measure X) : EReal :=
  if α = ⊥ then -(maxDiv μ ν : EReal)
  else if α = ⊤ then (maxDiv ν μ : EReal)
  else if α.toReal < 0 then negRenyiDiv α.toReal ν μ
  else (renyiDiv (ENNReal.ofReal α.toReal) ν μ : EReal)

/-- At $\alpha = -\infty$ (`⊥`), `extRenyiDiv ⊥ ν μ = -(maxDiv μ ν : EReal)`. -/
@[simp, grind =]
theorem extRenyiDiv_bot (ν μ : Measure X) :
    extRenyiDiv ⊥ ν μ = -(maxDiv μ ν : EReal) := by
  simp [extRenyiDiv]

/-- At $\alpha = +\infty$ (`⊤`), `extRenyiDiv ⊤ ν μ = (maxDiv ν μ : EReal)`. -/
@[simp, grind =]
theorem extRenyiDiv_top (ν μ : Measure X) :
    extRenyiDiv ⊤ ν μ = (maxDiv ν μ : EReal) := by
  simp [extRenyiDiv]

/-- For finite negative real order $\alpha < 0$, `extRenyiDiv (α : EReal) ν μ = negRenyiDiv α ν μ`.
-/
theorem extRenyiDiv_coe_of_neg {α : ℝ} (hα : α < 0) (ν μ : Measure X) :
    extRenyiDiv (α : EReal) ν μ = negRenyiDiv α ν μ := by
  simp [extRenyiDiv, EReal.coe_ne_bot, EReal.coe_ne_top, hα]

/-- For finite nonnegative real order $\alpha \ge 0$,
`extRenyiDiv (α : EReal) ν μ = (renyiDiv (ENNReal.ofReal α) ν μ : EReal)`. -/
theorem extRenyiDiv_coe_of_nonneg {α : ℝ} (hα : 0 ≤ α) (ν μ : Measure X) :
    extRenyiDiv (α : EReal) ν μ = (renyiDiv (ENNReal.ofReal α) ν μ : EReal) := by
  simp [extRenyiDiv, EReal.coe_ne_bot, EReal.coe_ne_top, not_lt.2 hα]

/-- **Global order monotonicity of extended Rényi divergence** (`Van Erven–Harremoës Theorem 39`):
for any probability measures $\nu, \mu$ and any extended orders $\alpha_1 \le \alpha_2$ in
$[-\infty, +\infty]$, $D_{\alpha_1}(\nu \Vert \mu) \le D_{\alpha_2}(\nu \Vert \mu)$. -/
theorem extRenyiDiv_mono {ν μ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    Monotone (fun α : EReal ↦ extRenyiDiv α ν μ) := by
  have hbot_neg : ∀ r : ℝ, r < 0 → -(maxDiv μ ν : EReal) ≤ negRenyiDiv r ν μ := fun r hr ↦ by
    rw [negRenyiDiv_eq_mul_renyiDiv_one_sub hr]
    have hle_max : renyiDiv (ENNReal.ofReal (1 - r)) μ ν ≤ maxDiv μ ν :=
      renyiDiv_top μ ν ▸ renyiDiv_mono le_top
    have hcoef_pos : 0 < (-r) / (1 - r) := div_pos (neg_pos.2 hr) (by linarith)
    have hcoef_le1 : (-r) / (1 - r) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have hprod : ENNReal.ofReal ((-r) / (1 - r)) * renyiDiv (ENNReal.ofReal (1 - r)) μ ν ≤
        maxDiv μ ν :=
      (mul_le_mul (ENNReal.ofReal_le_one.2 hcoef_le1) hle_max zero_le zero_le).trans_eq (one_mul _)
    have hneg := EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 hprod)
    rw [EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal, max_eq_left hcoef_pos.le,
      ← EReal.neg_mul, ← EReal.coe_neg, show -((-r) / (1 - r)) = r / (1 - r) by ring] at hneg
    exact hneg
  intro α β hαβ
  dsimp only
  induction α using EReal.rec with
  | bot =>
    rw [extRenyiDiv_bot]
    induction β using EReal.rec with
    | bot => rw [extRenyiDiv_bot]
    | coe r =>
      rcases lt_or_ge r 0 with hr | hr
      · rw [extRenyiDiv_coe_of_neg hr]
        exact hbot_neg r hr
      · rw [extRenyiDiv_coe_of_nonneg hr]
        exact (ereal_neg_coe_ennreal_nonpos _).trans (EReal.coe_ennreal_nonneg _)
    | top =>
      rw [extRenyiDiv_top]
      exact (ereal_neg_coe_ennreal_nonpos _).trans (EReal.coe_ennreal_nonneg _)
  | coe r₁ =>
    induction β using EReal.rec with
    | bot => exact absurd hαβ (not_le_of_gt (EReal.bot_lt_coe r₁))
    | coe r₂ =>
      have hr12 : r₁ ≤ r₂ := EReal.coe_le_coe_iff.1 hαβ
      rcases lt_or_ge r₁ 0 with hr₁ | hr₁ <;> rcases lt_or_ge r₂ 0 with hr₂ | hr₂
      · rw [extRenyiDiv_coe_of_neg hr₁, extRenyiDiv_coe_of_neg hr₂]
        exact negRenyiDiv_mono_of_neg hr12 hr₂
      · rw [extRenyiDiv_coe_of_neg hr₁, extRenyiDiv_coe_of_nonneg hr₂]
        exact (negRenyiDiv_nonpos hr₁).trans (EReal.coe_ennreal_nonneg _)
      · exfalso
        linarith
      · rw [extRenyiDiv_coe_of_nonneg hr₁, extRenyiDiv_coe_of_nonneg hr₂,
          EReal.coe_ennreal_le_coe_ennreal_iff]
        exact renyiDiv_mono (ENNReal.ofReal_le_ofReal hr12)
    | top =>
      rw [extRenyiDiv_top]
      rcases lt_or_ge r₁ 0 with hr₁ | hr₁
      · rw [extRenyiDiv_coe_of_neg hr₁]
        exact (negRenyiDiv_nonpos hr₁).trans (EReal.coe_ennreal_nonneg _)
      · rw [extRenyiDiv_coe_of_nonneg hr₁, ← renyiDiv_top ν μ,
          EReal.coe_ennreal_le_coe_ennreal_iff]
        exact renyiDiv_mono le_top
  | top =>
    have htop : β = ⊤ := top_le_iff.1 hαβ
    subst htop
    rfl

/-- **Full real-order skew symmetry** (`Van Erven–Harremoës Lemma 10`): for any probability measures
$\nu, \mu$ and any finite order $\alpha \in (-\infty, +\infty) \setminus \{0, 1\}$,
$D_\alpha(\nu \Vert \mu) = \frac{\alpha}{1 - \alpha} D_{1 - \alpha}(\mu \Vert \nu)$. -/
theorem extRenyiDiv_skewSymmetry {ν μ : Measure X}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {α : ℝ} (hα₀ : α ≠ 0) (hα₁ : α ≠ 1) :
    extRenyiDiv (α : EReal) ν μ =
      ((α / (1 - α) : ℝ) : EReal) * extRenyiDiv ((1 - α : ℝ) : EReal) μ ν := by
  have h1α₀ : 1 - α ≠ 0 := sub_ne_zero.2 hα₁.symm
  rcases lt_or_gt_of_ne hα₀ with hα_neg | hα_pos
  · have h1α_pos : 0 < 1 - α := by linarith
    rw [extRenyiDiv_coe_of_neg hα_neg, extRenyiDiv_coe_of_nonneg h1α_pos.le,
      negRenyiDiv_eq_mul_renyiDiv_one_sub hα_neg]
  · rcases lt_or_gt_of_ne hα₁ with hα_lt | hα_gt
    · have h1α_pos : 0 < 1 - α := sub_pos.2 hα_lt
      rw [extRenyiDiv_coe_of_nonneg hα_pos.le, extRenyiDiv_coe_of_nonneg h1α_pos.le]
      have hmul := congrArg (fun z : ℝ≥0∞ ↦ (z : EReal))
        (mul_renyiDiv_one_sub (μ := ν) (ν := μ) hα_pos hα_lt)
      simp only [EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal, max_eq_left h1α_pos.le,
        max_eq_left hα_pos.le] at hmul
      have h1 := congrArg (fun z : EReal ↦ (((1 - α)⁻¹ : ℝ) : EReal) * z) hmul
      rw [ereal_coe_mul_coe_mul (1 - α)⁻¹ (1 - α) (inv_ne_zero h1α₀) h1α₀,
        inv_mul_cancel₀ h1α₀, EReal.coe_one, one_mul,
        ereal_coe_mul_coe_mul (1 - α)⁻¹ α (inv_ne_zero h1α₀) hα₀] at h1
      rwa [show (1 - α)⁻¹ * α = α / (1 - α) by ring] at h1
    · have h1α_neg : 1 - α < 0 := sub_neg.2 hα_gt
      rw [extRenyiDiv_coe_of_nonneg hα_pos.le, extRenyiDiv_coe_of_neg h1α_neg]
      have hswap := negRenyiDiv_eq_mul_renyiDiv_one_sub (μ := μ) (ν := ν) h1α_neg
      rw [show (1 - (1 - α) : ℝ) = α by ring] at hswap
      have h1 := congrArg (fun z : EReal ↦ ((α / (1 - α) : ℝ) : EReal) * z) hswap
      rw [ereal_coe_mul_coe_mul (α / (1 - α)) ((1 - α) / α)
        (div_ne_zero hα₀ h1α₀) (div_ne_zero h1α₀ hα₀),
        show (α / (1 - α)) * ((1 - α) / α) = 1 by field_simp [hα₀, h1α₀],
        EReal.coe_one, one_mul] at h1
      exact h1.symm

end GlobalMonotonicityAndSkewSymmetry

/-! ### Univariate Gaussian negative-order Hellinger integral and Rényi divergence -/

section GaussianNegative

/-- **Closed-form negative-order Hellinger integral of univariate Gaussians**
($\sigma_\alpha^2 > 0$): for nonzero variances `v₁, v₂ ≠ 0` and negative order `α < 0`
satisfying `0 < (1 - α) * v₁ + α * v₂`,
$H_\alpha^{\mathrm{neg}}(\mathcal{N}(m_1, v_1) \Vert \mathcal{N}(m_2, v_2))$ is finite and given
by the Van Erven–Harremoës Gaussian formula. -/
theorem negHellingerIntegral_gaussianReal_of_pos (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) {α : ℝ} (hα : α < 0)
    (hσ : 0 < (1 - α) * (v₁ : ℝ) + α * (v₂ : ℝ)) :
    negHellingerIntegral α (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) =
      ENNReal.ofReal (((v₂ : ℝ) ^ (α / 2) * (v₁ : ℝ) ^ ((1 - α) / 2) /
          Real.sqrt ((1 - α) * (v₁ : ℝ) + α * (v₂ : ℝ))) *
        Real.exp (α * (α - 1) * (m₁ - m₂) ^ 2 /
          (2 * ((1 - α) * (v₁ : ℝ) + α * (v₂ : ℝ))))) := by
  have h1α : 0 < 1 - α := by linarith
  have hσ_eq : (1 - (1 - α)) * (v₂ : ℝ) + (1 - α) * (v₁ : ℝ) =
      (1 - α) * (v₁ : ℝ) + α * (v₂ : ℝ) := by
    ring
  have hσ' : 0 < (1 - (1 - α)) * (v₂ : ℝ) + (1 - α) * (v₁ : ℝ) := hσ_eq ▸ hσ
  rw [negHellingerIntegral_eq_hellingerIntegral_one_sub hα,
    hellingerIntegral_gaussianReal_of_pos m₂ m₁ hv₂ hv₁ h1α hσ']
  congr 3
  · rw [sub_sub_cancel]
  · rw [hσ_eq]
  · rw [hσ_eq]
    ring_nf

/-- **Infinite negative-order Hellinger integral of univariate Gaussians at or beyond the variance
threshold**: for nonzero variances `v₁, v₂ ≠ 0` and negative order `α < 0` satisfying
`(1 - α) * v₁ + α * v₂ ≤ 0`,
`negHellingerIntegral α (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) = ∞`. -/
theorem negHellingerIntegral_gaussianReal_of_nonpos (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) {α : ℝ} (hα : α < 0)
    (hσ : (1 - α) * (v₁ : ℝ) + α * (v₂ : ℝ) ≤ 0) :
    negHellingerIntegral α (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) = ∞ := by
  have h1α : 0 < 1 - α := by linarith
  have hσ_eq : (1 - (1 - α)) * (v₂ : ℝ) + (1 - α) * (v₁ : ℝ) =
      (1 - α) * (v₁ : ℝ) + α * (v₂ : ℝ) := by
    ring
  have hσ' : (1 - (1 - α)) * (v₂ : ℝ) + (1 - α) * (v₁ : ℝ) ≤ 0 := hσ_eq ▸ hσ
  rw [negHellingerIntegral_eq_hellingerIntegral_one_sub hα]
  exact hellingerIntegral_gaussianReal_of_nonpos m₂ m₁ hv₂ hv₁ h1α hσ'

/-- **Closed-form negative-order Rényi divergence of univariate Gaussians**: for nonzero variances
`v₁, v₂ ≠ 0` and negative order `α < 0` satisfying `0 < (1 - α) * v₁ + α * v₂`,
`negRenyiDiv α (gaussianReal m₁ v₁) (gaussianReal m₂ v₂)` is finite and given by the Van
Erven–Harremoës Gaussian formula. -/
theorem negRenyiDiv_gaussianReal_of_pos (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) {α : ℝ} (hα : α < 0)
    (hσ : 0 < (1 - α) * (v₁ : ℝ) + α * (v₂ : ℝ)) :
    negRenyiDiv α (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) =
      (((α * (m₁ - m₂) ^ 2 / (2 * ((1 - α) * (v₁ : ℝ) + α * (v₂ : ℝ))) +
        (1 - α)⁻¹ * (2⁻¹ * Real.log ((1 - α) * (v₁ : ℝ) + α * (v₂ : ℝ)) -
          (1 - α) / 2 * Real.log (v₁ : ℝ) - α / 2 * Real.log (v₂ : ℝ)) : ℝ) : EReal)) := by
  have h1α : 0 < 1 - α := by linarith
  have hv₁' : 0 < (v₁ : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv₁)
  have hv₂' : 0 < (v₂ : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv₂)
  have hpref : 0 < (v₂ : ℝ) ^ (α / 2) * (v₁ : ℝ) ^ ((1 - α) / 2) /
      Real.sqrt ((1 - α) * (v₁ : ℝ) + α * (v₂ : ℝ)) := by positivity
  have harg : 0 < ((v₂ : ℝ) ^ (α / 2) * (v₁ : ℝ) ^ ((1 - α) / 2) /
      Real.sqrt ((1 - α) * (v₁ : ℝ) + α * (v₂ : ℝ))) *
    Real.exp (α * (α - 1) * (m₁ - m₂) ^ 2 /
      (2 * ((1 - α) * (v₁ : ℝ) + α * (v₂ : ℝ)))) := by positivity
  rw [negRenyiDiv_def, negHellingerIntegral_gaussianReal_of_pos m₁ m₂ hv₁ hv₂ hα hσ,
    ENNReal.log_ofReal_of_pos harg, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
  rw [Real.log_mul hpref.ne' (Real.exp_pos _).ne',
    Real.log_div (mul_pos (Real.rpow_pos_of_pos hv₂' _) (Real.rpow_pos_of_pos hv₁' _)).ne'
      (Real.sqrt_pos.2 hσ).ne',
    Real.log_mul (Real.rpow_pos_of_pos hv₂' _).ne' (Real.rpow_pos_of_pos hv₁' _).ne',
    Real.log_rpow hv₂', Real.log_rpow hv₁', Real.log_sqrt hσ.le, Real.log_exp]
  field_simp [hα.ne, h1α.ne', (sub_ne_zero.2 (hα.trans zero_lt_one).ne), hσ.ne']
  ring

/-- **Divergent negative-order Rényi divergence of univariate Gaussians at or beyond the variance
threshold**: for nonzero variances `v₁, v₂ ≠ 0` and negative order `α < 0` satisfying
`(1 - α) * v₁ + α * v₂ ≤ 0`,
`negRenyiDiv α (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) = ⊥`. -/
theorem negRenyiDiv_gaussianReal_of_nonpos (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) {α : ℝ} (hα : α < 0)
    (hσ : (1 - α) * (v₁ : ℝ) + α * (v₂ : ℝ) ≤ 0) :
    negRenyiDiv α (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) = ⊥ := by
  have hinv : (α - 1)⁻¹ < 0 := inv_lt_zero.2 (by linarith)
  rw [negRenyiDiv_def, negHellingerIntegral_gaussianReal_of_nonpos m₁ m₂ hv₁ hv₂ hα hσ,
    ENNReal.log_top, EReal.coe_mul_top_of_neg hinv]

end GaussianNegative

/-! ### Non-concavity witness in the second argument at order $\alpha = -2$ -/

section Counterexample

private lemma negHellingerIntegral_neg2_bool (p₁ p₀ q₁ q₀ : ℝ≥0)
    (hp₁ : p₁ ≠ 0) (hp₀ : p₀ ≠ 0) :
    negHellingerIntegral (-2)
      (((p₁ : ℝ≥0∞) • Measure.dirac true + (p₀ : ℝ≥0∞) • Measure.dirac false))
      (((q₁ : ℝ≥0∞) • Measure.dirac true + (q₀ : ℝ≥0∞) • Measure.dirac false)) =
      (((p₁ ^ 2)⁻¹ * q₁ ^ 3 + (p₀ ^ 2)⁻¹ * q₀ ^ 3 : ℝ≥0) : ℝ≥0∞) := by
  let ν : Measure Bool := (p₁ : ℝ≥0∞) • Measure.dirac true + (p₀ : ℝ≥0∞) • Measure.dirac false
  let μ : Measure Bool := (q₁ : ℝ≥0∞) • Measure.dirac true + (q₀ : ℝ≥0∞) • Measure.dirac false
  have hν_fin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    change (p₁ : ℝ≥0∞) * Measure.dirac true univ + (p₀ : ℝ≥0∞) * Measure.dirac false univ < ⊤
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.coe_lt_top, ENNReal.coe_lt_top⟩
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    change (q₁ : ℝ≥0∞) * Measure.dirac true univ + (q₀ : ℝ≥0∞) * Measure.dirac false univ < ⊤
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.coe_lt_top, ENNReal.coe_lt_top⟩
  change negHellingerIntegral (-2) ν μ = _
  rw [negHellingerIntegral_fintype ν μ (by norm_num), Fintype.sum_bool]
  have hν1 : ν {true} = (p₁ : ℝ≥0∞) := by simp [ν]
  have hν0 : ν {false} = (p₀ : ℝ≥0∞) := by simp [ν]
  have hμ1 : μ {true} = (q₁ : ℝ≥0∞) := by simp [μ]
  have hμ0 : μ {false} = (q₀ : ℝ≥0∞) := by simp [μ]
  have hrneg : ∀ x : ℝ≥0∞, x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := fun x ↦ by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_neg, ENNReal.rpow_natCast]
  rw [hν1, hν0, hμ1, hμ0, hrneg, hrneg,
    show (1 - (-2 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
    ENNReal.rpow_natCast]
  simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_pow,
    ENNReal.coe_inv (pow_ne_zero 2 hp₁), ENNReal.coe_inv (pow_ne_zero 2 hp₀)]

/-- **Failure of concavity of $D_\alpha^{\mathrm{neg}}(\nu \Vert \mu)$ in the second argument
$\mu$**: at $\alpha = -2$, taking $\nu = (13/100, 87/100)$, $\mu_1 = (32/100, 68/100)$,
$\mu_2 = (1/2, 1/2)$, and $\lambda = 2/5$ on `Bool` yields
$D_{-2}^{\mathrm{neg}}(\nu \Vert (1 - \lambda)\mu_1 + \lambda \mu_2) <
  (1 - \lambda) D_{-2}^{\mathrm{neg}}(\nu \Vert \mu_1) +
    \lambda D_{-2}^{\mathrm{neg}}(\nu \Vert \mu_2)$. -/
theorem exists_bool_negRenyiDiv_not_concave_right :
    ∃ (ν μ₁ μ₂ : Measure Bool) (a b : ℝ),
      IsProbabilityMeasure ν ∧ IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧
      0 < a ∧ 0 < b ∧ a + b = 1 ∧
      negRenyiDiv (-2) ν (ENNReal.ofReal a • μ₁ + ENNReal.ofReal b • μ₂) <
        (a : EReal) * negRenyiDiv (-2) ν μ₁ + (b : EReal) * negRenyiDiv (-2) ν μ₂ := by
  let ν : Measure Bool := ((13 / 100 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true +
    ((87 / 100 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false
  let μ₁ : Measure Bool := ((32 / 100 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true +
    ((68 / 100 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false
  let μ₂ : Measure Bool := ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true +
    ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    change ((13 / 100 : ℝ≥0) : ℝ≥0∞) * Measure.dirac true univ +
      ((87 / 100 : ℝ≥0) : ℝ≥0∞) * Measure.dirac false univ = 1
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
    exact_mod_cast (by norm_num : (13 / 100 : ℝ≥0) + 87 / 100 = 1)⟩
  have hμ₁_prob : IsProbabilityMeasure μ₁ := ⟨by
    change ((32 / 100 : ℝ≥0) : ℝ≥0∞) * Measure.dirac true univ +
      ((68 / 100 : ℝ≥0) : ℝ≥0∞) * Measure.dirac false univ = 1
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
    exact_mod_cast (by norm_num : (32 / 100 : ℝ≥0) + 68 / 100 = 1)⟩
  have hμ₂_prob : IsProbabilityMeasure μ₂ := ⟨by
    change ((1 / 2 : ℝ≥0) : ℝ≥0∞) * Measure.dirac true univ +
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) * Measure.dirac false univ = 1
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
    exact_mod_cast (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1)⟩
  let a : ℝ := 3 / 5
  let b : ℝ := 2 / 5
  let μm : Measure Bool := ENNReal.ofReal a • μ₁ + ENNReal.ofReal b • μ₂
  have hμm_eq : μm = ((49 / 125 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true +
      ((76 / 125 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false := by
    have ha' : ENNReal.ofReal a = ((3 / 5 : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]; norm_num [a]
    have hb' : ENNReal.ofReal b = ((2 / 5 : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]; norm_num [b]
    ext s _
    change (ENNReal.ofReal a * (((32 / 100 : ℝ≥0) : ℝ≥0∞) * Measure.dirac true s +
        ((68 / 100 : ℝ≥0) : ℝ≥0∞) * Measure.dirac false s) +
      ENNReal.ofReal b * (((1 / 2 : ℝ≥0) : ℝ≥0∞) * Measure.dirac true s +
        ((1 / 2 : ℝ≥0) : ℝ≥0∞) * Measure.dirac false s)) =
      (((49 / 125 : ℝ≥0) : ℝ≥0∞) * Measure.dirac true s +
        ((76 / 125 : ℝ≥0) : ℝ≥0∞) * Measure.dirac false s)
    rw [ha', hb']
    have htrue : (((3 / 5 : ℝ≥0) : ℝ≥0∞) * (32 / 100 : ℝ≥0) +
        ((2 / 5 : ℝ≥0) : ℝ≥0∞) * (1 / 2 : ℝ≥0)) = (49 / 125 : ℝ≥0) := by
      exact_mod_cast (by norm_num :
        (3 / 5 : ℝ≥0) * (32 / 100) + (2 / 5 : ℝ≥0) * (1 / 2) = 49 / 125)
    have hfalse : (((3 / 5 : ℝ≥0) : ℝ≥0∞) * (68 / 100 : ℝ≥0) +
        ((2 / 5 : ℝ≥0) : ℝ≥0∞) * (1 / 2 : ℝ≥0)) = (76 / 125 : ℝ≥0) := by
      exact_mod_cast (by norm_num :
        (3 / 5 : ℝ≥0) * (68 / 100) + (2 / 5 : ℝ≥0) * (1 / 2) = 76 / 125)
    rw [← htrue, ← hfalse]
    ring
  have hH₁ : negHellingerIntegral (-2) ν μ₁ = ENNReal.ofReal (3011600 / 1279161) := by
    have hval : (((13 / 100 : ℝ≥0) ^ 2)⁻¹ * (32 / 100 : ℝ≥0) ^ 3 +
        ((87 / 100 : ℝ≥0) ^ 2)⁻¹ * (68 / 100 : ℝ≥0) ^ 3 : ℝ≥0) = 3011600 / 1279161 := by
      norm_num
    rw [negHellingerIntegral_neg2_bool (13 / 100) (87 / 100) (32 / 100) (68 / 100)
        (by norm_num) (by norm_num),
      hval, ← ENNReal.ofReal_coe_nnreal]
    norm_num
  have hH₂ : negHellingerIntegral (-2) ν μ₂ = ENNReal.ofReal (9672500 / 1279161) := by
    have hval : (((13 / 100 : ℝ≥0) ^ 2)⁻¹ * (1 / 2 : ℝ≥0) ^ 3 +
        ((87 / 100 : ℝ≥0) ^ 2)⁻¹ * (1 / 2 : ℝ≥0) ^ 3 : ℝ≥0) = 9672500 / 1279161 := by
      norm_num
    rw [negHellingerIntegral_neg2_bool (13 / 100) (87 / 100) (1 / 2) (1 / 2)
        (by norm_num) (by norm_num),
      hval, ← ENNReal.ofReal_coe_nnreal]
    norm_num
  have hHm : negHellingerIntegral (-2) ν μm = ENNReal.ofReal (617390224 / 159895125) := by
    have hval : (((13 / 100 : ℝ≥0) ^ 2)⁻¹ * (49 / 125 : ℝ≥0) ^ 3 +
        ((87 / 100 : ℝ≥0) ^ 2)⁻¹ * (76 / 125 : ℝ≥0) ^ 3 : ℝ≥0) = 617390224 / 159895125 := by
      norm_num
    rw [hμm_eq, negHellingerIntegral_neg2_bool (13 / 100) (87 / 100) (49 / 125) (76 / 125)
        (by norm_num) (by norm_num),
      hval, ← ENNReal.ofReal_coe_nnreal]
    norm_num
  refine ⟨ν, μ₁, μ₂, a, b, hν_prob, hμ₁_prob, hμ₂_prob, by norm_num, by norm_num, by norm_num, ?_⟩
  change negRenyiDiv (-2) ν μm <
    (a : EReal) * negRenyiDiv (-2) ν μ₁ + (b : EReal) * negRenyiDiv (-2) ν μ₂
  rw [negRenyiDiv_def, negRenyiDiv_def, negRenyiDiv_def, hHm, hH₁, hH₂,
    ENNReal.log_ofReal_of_pos (by norm_num),
    ENNReal.log_ofReal_of_pos (by norm_num),
    ENNReal.log_ofReal_of_pos (by norm_num)]
  simp only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_lt_coe_iff]
  have hinv : ((-2 - 1 : ℝ)⁻¹) = -(1 / 3 : ℝ) := by norm_num
  rw [hinv]
  have hpow_lt : (3011600 / 1279161 : ℝ) ^ 3 * (9672500 / 1279161 : ℝ) ^ 2 <
      (617390224 / 159895125 : ℝ) ^ 5 := by
    norm_num
  have hlog_lt : 3 * Real.log (3011600 / 1279161 : ℝ) + 2 * Real.log (9672500 / 1279161 : ℝ) <
      5 * Real.log (617390224 / 159895125 : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, ← Real.log_pow, ← Real.log_pow, ← Real.log_pow,
      ← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_lt_log (by positivity) hpow_lt
  dsimp only [a, b]
  linarith

end Counterexample

end InformationTheory
