module

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# Rate–Distortion Theory: Distortion Functionals, Block Source Codes, and Converse

This module develops measure-theoretic rate–distortion theory on arbitrary measurable alphabets,
together with finite-alphabet mutual information bounds, product-source mutual information
superadditivity, and Shannon's rate–distortion converse theorem for block source codes.

## Main declarations

- `InformationTheory.RateDistortion.expectedDistortion`: extended nonnegative expected distortion
  $\bar{\rho}(\pi) = \int \max\{\rho(x, \hat{x}), 0\}\,d\pi(x, \hat{x})$ in $[0, \infty]$.
- `InformationTheory.RateDistortion.rateDistortion`,
  `InformationTheory.RateDistortion.rateDistortionBits`: rate–distortion function $R_{\mu, \rho}(D)$
  (in nats and bits per symbol) over couplings $\pi$ with first marginal $\mu$ and expected
  distortion at most $\max\{D, 0\}$.
- `InformationTheory.RateDistortion.rateDistortion_antitone`,
  `InformationTheory.RateDistortion.rateDistortion_eq_zero_of_const_le`,
  `InformationTheory.RateDistortion.rateDistortion_convex_ennreal`,
  `InformationTheory.RateDistortion.rateDistortion_convexOn`,
  `InformationTheory.RateDistortion.rateDistortion_map`,
  `InformationTheory.RateDistortion.rateDistortion_eq_iInf_kernel`: antitonicity, zero-rate
  threshold, convexity on the effective domain, measurable-equivalence invariance, and
  Markov-kernel representation.
- `InformationTheory.RateDistortion.BlockSourceCode`: $(M, L)$ block source codes $(f, g)$ with
  code rate $\frac{1}{L}\log M$ nats ($\frac{1}{L}\log_2 M$ bits) and block-averaged expected
  distortion.
- `InformationTheory.RateDistortion.mutualInfo_le_log_card`,
  `InformationTheory.RateDistortion.sum_mutualInfo_map_eval_le`: finite-alphabet mutual information
  bound $I(\pi) \le \log |\hat{\mathcal{X}}|$ and coordinate superadditivity
  $\sum_{i \in \iota} I(\pi^{(i)}) \le I(\pi)$ under product first marginals.
- `InformationTheory.RateDistortion.BlockSourceCode.rateDistortion_le_rateNats`,
  `InformationTheory.RateDistortion.BlockSourceCode.rateDistortionBits_le_rateBits`,
  `InformationTheory.RateDistortion.BlockSourceCode.lt_expectedDistortion_of_rateNats_lt`,
  `InformationTheory.RateDistortion.BlockSourceCode.lt_expectedDistortion_of_rateBits_lt`:
  Shannon's rate–distortion converse theorem.
- `InformationTheory.RateDistortion.exists_blockSourceCode_admissible_bool`: non-vacuity witness on
  a binary source under Hamming distortion.

## References

* Eric Wendel, John Baillieul, Joseph Hollmann, *On the complexity of linear systems: an
  approach via rate distortion theory and emulating systems*, arXiv:2306.02435 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace InformationTheory

namespace RateDistortion

private lemma isProbabilityMeasure_map_of_aemeasurable {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → Y} (hf : AEMeasurable f μ) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

section ExpectedDistortion

variable {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace γ] [MeasurableSpace δ]

/-- Extended nonnegative expected distortion of a joint measure `π` on `α × β` under a distortion
function `ρ : α → β → ℝ`, defined as `∫⁻ p, ENNReal.ofReal (ρ p.1 p.2) ∂π`. -/
noncomputable def expectedDistortion (ρ : α → β → ℝ) (π : Measure (α × β)) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (ρ p.1 p.2) ∂π

/-- Definitional unfolding of `expectedDistortion`. -/
theorem expectedDistortion_def (ρ : α → β → ℝ) (π : Measure (α × β)) :
    expectedDistortion ρ π = ∫⁻ p, ENNReal.ofReal (ρ p.1 p.2) ∂π :=
  (rfl)

/-- Expected distortion under the zero measure vanishes. -/
@[simp, grind =]
theorem expectedDistortion_zero (ρ : α → β → ℝ) :
    expectedDistortion ρ (0 : Measure (α × β)) = 0 := by
  simp [expectedDistortion_def]

/-- Scaling a joint measure scales its expected distortion. -/
@[simp, grind =]
theorem expectedDistortion_smul (ρ : α → β → ℝ) (c : ℝ≥0∞) (π : Measure (α × β)) :
    expectedDistortion ρ (c • π) = c * expectedDistortion ρ π := by
  simp [expectedDistortion_def, lintegral_smul_measure]

/-- Expected distortion is additive in the joint measure. -/
@[simp, grind =]
theorem expectedDistortion_add (ρ : α → β → ℝ) (π₁ π₂ : Measure (α × β)) :
    expectedDistortion ρ (π₁ + π₂) =
      expectedDistortion ρ π₁ + expectedDistortion ρ π₂ := by
  simp [expectedDistortion_def, lintegral_add_measure]

/-- Expected distortion of a product coupling `μ.prod (Measure.dirac y₀)` with a deterministic
reconstruction `y₀`. -/
theorem expectedDistortion_prod_dirac (μ : Measure α)
    (ρ : α → β → ℝ) (y₀ : β) (hρ : Measurable (Function.uncurry ρ)) :
    expectedDistortion ρ (μ.prod (Measure.dirac y₀)) =
      ∫⁻ x, ENNReal.ofReal (ρ x y₀) ∂μ := by
  have hmeas : Measurable fun p : α × β ↦ ENNReal.ofReal (ρ p.1 p.2) :=
    ENNReal.measurable_ofReal.comp (hρ.comp (measurable_fst.prodMk measurable_snd))
  rw [expectedDistortion_def, lintegral_prod _ hmeas.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  exact lintegral_dirac' _ (ENNReal.measurable_ofReal.comp (hρ.comp measurable_prodMk_left))

/-- Pushforward invariance of expected distortion under measurable maps. -/
theorem expectedDistortion_map (π : Measure (α × β)) {f : α → γ} {g : β → δ}
    (hf : Measurable f) (hg : Measurable g) {ρ' : γ → δ → ℝ}
    (hρ' : Measurable (Function.uncurry ρ')) :
    expectedDistortion ρ' (π.map (Prod.map f g)) =
      expectedDistortion (fun x y ↦ ρ' (f x) (g y)) π := by
  have hmeas : Measurable fun p : γ × δ ↦ ENNReal.ofReal (ρ' p.1 p.2) :=
    ENNReal.measurable_ofReal.comp (hρ'.comp (measurable_fst.prodMk measurable_snd))
  rw [expectedDistortion_def, expectedDistortion_def, lintegral_map hmeas (hf.prodMap hg)]
  rfl

/-- Monotonicity of expected distortion in the joint measure. -/
theorem expectedDistortion_mono_measure {ρ : α → β → ℝ} {π₁ π₂ : Measure (α × β)}
    (h : π₁ ≤ π₂) : expectedDistortion ρ π₁ ≤ expectedDistortion ρ π₂ :=
  lintegral_mono' h le_rfl

/-- Monotonicity of expected distortion in the distortion function. -/
theorem expectedDistortion_mono_cost {ρ₁ ρ₂ : α → β → ℝ}
    (h : ∀ x y, ρ₁ x y ≤ ρ₂ x y) (π : Measure (α × β)) :
    expectedDistortion ρ₁ π ≤ expectedDistortion ρ₂ π :=
  lintegral_mono fun p ↦ ENNReal.ofReal_le_ofReal (h p.1 p.2)

/-- For a nonnegative integrable distortion function, `(expectedDistortion ρ π).toReal` agrees with
the Bochner integral `∫ p, ρ p.1 p.2 ∂π`. -/
theorem toReal_expectedDistortion_of_integrable {ρ : α → β → ℝ} {π : Measure (α × β)}
    (hρ : ∀ x y, 0 ≤ ρ x y) (hint : Integrable (Function.uncurry ρ) π) :
    (expectedDistortion ρ π).toReal = ∫ p, ρ p.1 p.2 ∂π := by
  have hint' : Integrable (fun p : α × β ↦ ρ p.1 p.2) π := hint
  rw [expectedDistortion_def]
  exact (integral_eq_lintegral_of_nonneg_ae (f := fun p : α × β ↦ ρ p.1 p.2)
    (Filter.Eventually.of_forall fun p ↦ hρ p.1 p.2) hint'.aestronglyMeasurable).symm

end ExpectedDistortion

section RateDistortionFunction

variable {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace γ] [MeasurableSpace δ]

/-- The **rate–distortion function** `rateDistortion μ ρ D` (in nats per symbol) of a source
measure `μ` on `α` with reproduction alphabet `β`, distortion cost `ρ : α → β → ℝ`, and maximum
admissible distortion `D : ℝ`, defined as the infimum of mutual information `I(π)` over all
probability couplings `π` on `α × β` with first marginal `μ` and expected distortion at most
`ENNReal.ofReal D`. -/
noncomputable def rateDistortion (μ : Measure α) (ρ : α → β → ℝ) (D : ℝ) : ℝ≥0∞ :=
  ⨅ (π : Measure (α × β)) (_ : IsProbabilityMeasure π) (_ : π.fst = μ)
    (_ : expectedDistortion ρ π ≤ ENNReal.ofReal D), mutualInfo π

/-- Definitional unfolding of `rateDistortion`. -/
theorem rateDistortion_def (μ : Measure α) (ρ : α → β → ℝ) (D : ℝ) :
    rateDistortion μ ρ D =
      ⨅ (π : Measure (α × β)) (_ : IsProbabilityMeasure π) (_ : π.fst = μ)
        (_ : expectedDistortion ρ π ≤ ENNReal.ofReal D), mutualInfo π :=
  (rfl)

/-- Any admissible coupling `π` with first marginal `μ` and expected distortion at most
`ENNReal.ofReal D` upper-bounds `rateDistortion μ ρ D` by `mutualInfo π`. -/
theorem rateDistortion_le_of_coupling {μ : Measure α} {ρ : α → β → ℝ} {D : ℝ}
    (π : Measure (α × β)) [hπ : IsProbabilityMeasure π] (hfst : π.fst = μ)
    (hdist : expectedDistortion ρ π ≤ ENNReal.ofReal D) :
    rateDistortion μ ρ D ≤ mutualInfo π := by
  rw [rateDistortion_def]
  exact iInf_le_of_le π (iInf_le_of_le hπ (iInf_le_of_le hfst (iInf_le _ hdist)))

/-- Characterization of lower bounds on `rateDistortion μ ρ D`. -/
theorem le_rateDistortion_iff {μ : Measure α} {ρ : α → β → ℝ} {D : ℝ} {r : ℝ≥0∞} :
    r ≤ rateDistortion μ ρ D ↔
      ∀ (π : Measure (α × β)) [IsProbabilityMeasure π],
        π.fst = μ → expectedDistortion ρ π ≤ ENNReal.ofReal D → r ≤ mutualInfo π := by
  rw [rateDistortion_def]
  simp only [le_iInf_iff]

/-- The rate–distortion function is antitone (non-increasing) in the distortion threshold `D`. -/
theorem rateDistortion_antitone (μ : Measure α) (ρ : α → β → ℝ) :
    Antitone (rateDistortion μ ρ) := by
  intro D₁ D₂ hD
  rw [le_rateDistortion_iff]
  intro π _ hfst hdist
  exact rateDistortion_le_of_coupling π hfst
    (hdist.trans (ENNReal.ofReal_le_ofReal hD))

/-- For `D ≤ 0`, `rateDistortion μ ρ D` equals `rateDistortion μ ρ 0`. -/
theorem rateDistortion_eq_of_nonpos (μ : Measure α) (ρ : α → β → ℝ) {D : ℝ} (hD : D ≤ 0) :
    rateDistortion μ ρ D = rateDistortion μ ρ 0 := by
  have h0 : ENNReal.ofReal D = ENNReal.ofReal 0 := by
    rw [ENNReal.ofReal_eq_zero.mpr hD, ENNReal.ofReal_zero]
  simp only [rateDistortion_def, h0]

/-- If a deterministic reconstruction `y₀ : β` achieves expected distortion at most
`ENNReal.ofReal D` under `μ`, then `rateDistortion μ ρ D = 0`. -/
theorem rateDistortion_eq_zero_of_const_le {μ : Measure α} [IsProbabilityMeasure μ]
    {ρ : α → β → ℝ} (hρ : Measurable (Function.uncurry ρ)) {D : ℝ} (y₀ : β)
    (hle : (∫⁻ x, ENNReal.ofReal (ρ x y₀) ∂μ) ≤ ENNReal.ofReal D) :
    rateDistortion μ ρ D = 0 := by
  rw [← nonpos_iff_eq_zero]
  have hfst : (μ.prod (Measure.dirac y₀)).fst = μ := by
    rw [Measure.fst, Measure.map_fst_prod, measure_univ, one_smul]
  have hdist : expectedDistortion ρ (μ.prod (Measure.dirac y₀)) ≤ ENNReal.ofReal D := by
    rwa [expectedDistortion_prod_dirac μ ρ y₀ hρ]
  calc
    rateDistortion μ ρ D ≤ mutualInfo (μ.prod (Measure.dirac y₀)) :=
      rateDistortion_le_of_coupling (μ.prod (Measure.dirac y₀)) hfst hdist
    _ = 0 := mutualInfo_prod μ (Measure.dirac y₀)

/-- Extended-real convexity inequality for `rateDistortion μ ρ` on `[0, ∞)`. -/
theorem rateDistortion_convex_ennreal {μ : Measure α} [IsProbabilityMeasure μ]
    (ρ : α → β → ℝ) {D₁ D₂ t : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    rateDistortion μ ρ ((1 - t) * D₁ + t * D₂) ≤
      ENNReal.ofReal (1 - t) * rateDistortion μ ρ D₁ +
        ENNReal.ofReal t * rateDistortion μ ρ D₂ := by
  obtain rfl | ht0' := eq_or_lt_of_le ht0
  · simp
  obtain rfl | ht1' := eq_or_lt_of_le ht1
  · simp
  have h1t : 0 < 1 - t := sub_pos.mpr ht1'
  by_cases htop1 : rateDistortion μ ρ D₁ = ⊤
  · simp [htop1, (ENNReal.ofReal_pos.mpr h1t).ne']
  by_cases htop2 : rateDistortion μ ρ D₂ = ⊤
  · simp [htop2, (ENNReal.ofReal_pos.mpr ht0').ne']
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hlt1 : rateDistortion μ ρ D₁ < rateDistortion μ ρ D₁ + ε :=
    ENNReal.lt_add_right htop1 (ENNReal.coe_pos.mpr hε).ne'
  have hlt2 : rateDistortion μ ρ D₂ < rateDistortion μ ρ D₂ + ε :=
    ENNReal.lt_add_right htop2 (ENNReal.coe_pos.mpr hε).ne'
  simp only [rateDistortion_def, iInf_lt_iff] at hlt1 hlt2
  rcases hlt1 with ⟨π₁, hprob₁, hfst₁, hdist₁, hmi₁⟩
  rcases hlt2 with ⟨π₂, hprob₂, hfst₂, hdist₂, hmi₂⟩
  let a : ℝ≥0 := ⟨1 - t, h1t.le⟩
  let b : ℝ≥0 := ⟨t, ht0'.le⟩
  have hab : a + b = 1 := NNReal.eq (by change (1 - t) + t = 1; ring)
  have hab' : (a : ℝ≥0∞) + (b : ℝ≥0∞) = 1 := by exact_mod_cast hab
  let π : Measure (α × β) := (a : ℝ≥0∞) • π₁ + (b : ℝ≥0∞) • π₂
  have huniv : π Set.univ = 1 := by
    simp [π, measure_univ, hab']
  have hprob : IsProbabilityMeasure π := ⟨huniv⟩
  have hfst : π.fst = μ := by
    rw [Measure.fst, Measure.map_add _ _ measurable_fst,
      Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_smul _ measurable_fst.aemeasurable,
      ← Measure.fst, ← Measure.fst, hfst₁, hfst₂, ← add_smul, hab', one_smul]
  have ha_coe : (a : ℝ≥0∞) = ENNReal.ofReal (1 - t) :=
    (ENNReal.ofReal_eq_coe_nnreal h1t.le).symm
  have hb_coe : (b : ℝ≥0∞) = ENNReal.ofReal t :=
    (ENNReal.ofReal_eq_coe_nnreal ht0'.le).symm
  have hdist : expectedDistortion ρ π ≤ ENNReal.ofReal ((1 - t) * D₁ + t * D₂) := by
    rw [expectedDistortion_add, expectedDistortion_smul, expectedDistortion_smul,
      ha_coe, hb_coe, ENNReal.ofReal_add (mul_nonneg h1t.le hD₁) (mul_nonneg ht0'.le hD₂),
      ENNReal.ofReal_mul h1t.le, ENNReal.ofReal_mul ht0'.le]
    exact add_le_add (mul_le_mul_of_nonneg_left hdist₁ bot_le)
      (mul_le_mul_of_nonneg_left hdist₂ bot_le)
  have hprod : π.fst.prod π.snd =
      (a : ℝ≥0∞) • (π₁.fst.prod π₁.snd) + (b : ℝ≥0∞) • (π₂.fst.prod π₂.snd) := by
    have hsnd : π.snd = (a : ℝ≥0∞) • π₁.snd + (b : ℝ≥0∞) • π₂.snd := by
      rw [Measure.snd, Measure.map_add _ _ measurable_snd,
        Measure.map_smul _ measurable_snd.aemeasurable,
        Measure.map_smul _ measurable_snd.aemeasurable,
        ← Measure.snd, ← Measure.snd]
    have hfin₁ : IsFiniteMeasure ((a : ℝ≥0∞) • π₁.snd) := ⟨by simp⟩
    have hfin₂ : IsFiniteMeasure ((b : ℝ≥0∞) • π₂.snd) := ⟨by simp⟩
    have hfin_snd : IsFiniteMeasure ((a : ℝ≥0∞) • π₁.snd + (b : ℝ≥0∞) • π₂.snd) := inferInstance
    rw [hfst, hsnd, hfst₁, hfst₂]
    refine Measure.prod_eq fun s t hs ht ↦ ?_
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.prod_prod]
    ring
  have hmi : mutualInfo π ≤
      ENNReal.ofReal (1 - t) * rateDistortion μ ρ D₁ +
        ENNReal.ofReal t * rateDistortion μ ρ D₂ + ε := by
    rw [mutualInfo_def, hprod]
    calc
      klDiv ((a : ℝ≥0∞) • π₁ + (b : ℝ≥0∞) • π₂)
          ((a : ℝ≥0∞) • (π₁.fst.prod π₁.snd) + (b : ℝ≥0∞) • (π₂.fst.prod π₂.snd))
        ≤ (a : ℝ≥0∞) * klDiv π₁ (π₁.fst.prod π₁.snd) +
            (b : ℝ≥0∞) * klDiv π₂ (π₂.fst.prod π₂.snd) :=
          klDiv_smul_add_smul_le_add hab
      _ = ENNReal.ofReal (1 - t) * mutualInfo π₁ + ENNReal.ofReal t * mutualInfo π₂ := by
          rw [ha_coe, hb_coe, mutualInfo_def, mutualInfo_def]
      _ ≤ ENNReal.ofReal (1 - t) * (rateDistortion μ ρ D₁ + ε) +
            ENNReal.ofReal t * (rateDistortion μ ρ D₂ + ε) :=
          add_le_add (mul_le_mul_of_nonneg_left hmi₁.le bot_le)
            (mul_le_mul_of_nonneg_left hmi₂.le bot_le)
      _ = ENNReal.ofReal (1 - t) * rateDistortion μ ρ D₁ +
            ENNReal.ofReal t * rateDistortion μ ρ D₂ +
            (ENNReal.ofReal (1 - t) + ENNReal.ofReal t) * ε := by
          ring
      _ = ENNReal.ofReal (1 - t) * rateDistortion μ ρ D₁ +
            ENNReal.ofReal t * rateDistortion μ ρ D₂ + ε := by
          rw [← ENNReal.ofReal_add h1t.le ht0'.le, sub_add_cancel, ENNReal.ofReal_one, one_mul]
  exact (rateDistortion_le_of_coupling π hfst hdist).trans hmi

/-- Real-valued convexity of `D ↦ (rateDistortion μ ρ D).toReal` on its nonnegative effective
domain `{D : ℝ | 0 ≤ D ∧ rateDistortion μ ρ D ≠ ∞}`. -/
theorem rateDistortion_convexOn {μ : Measure α} [IsProbabilityMeasure μ] (ρ : α → β → ℝ) :
    ConvexOn ℝ {D : ℝ | 0 ≤ D ∧ rateDistortion μ ρ D ≠ ∞}
      (fun D ↦ (rateDistortion μ ρ D).toReal) := by
  refine ⟨?_, ?_⟩
  · intro D₁ h₁ D₂ h₂ a b ha hb hab
    have hD₁ : 0 ≤ D₁ := h₁.1
    have hD₂ : 0 ≤ D₂ := h₂.1
    refine ⟨add_nonneg (mul_nonneg ha hD₁) (mul_nonneg hb hD₂), ?_⟩
    have ha_eq : a = 1 - b := eq_sub_of_add_eq hab
    subst ha_eq
    have hle := rateDistortion_convex_ennreal (μ := μ) (β := β) ρ hD₁ hD₂ hb (by linarith)
    refine ne_top_of_le_ne_top ?_ hle
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₁.2,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₂.2⟩
  · intro D₁ h₁ D₂ h₂ a b ha hb hab
    have ha_eq : a = 1 - b := eq_sub_of_add_eq hab
    subst ha_eq
    have hb1 : b ≤ 1 := by linarith
    have hle := rateDistortion_convex_ennreal (μ := μ) (β := β) ρ h₁.1 h₂.1 hb hb1
    have htop : ENNReal.ofReal (1 - b) * rateDistortion μ ρ D₁ +
        ENNReal.ofReal b * rateDistortion μ ρ D₂ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₁.2,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₂.2⟩
    have htoReal := ENNReal.toReal_mono htop hle
    rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₁.2)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₂.2),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha,
      ENNReal.toReal_ofReal hb] at htoReal

private lemma rateDistortion_map_le (μ : Measure α) (eα : α ≃ᵐ γ) (eβ : β ≃ᵐ δ)
    (ρ : α → β → ℝ) (ρ' : γ → δ → ℝ) (hρ' : Measurable (Function.uncurry ρ'))
    (hρ : ∀ x y, ρ' (eα x) (eβ y) = ρ x y) (D : ℝ) :
    rateDistortion (μ.map eα) ρ' D ≤ rateDistortion μ ρ D := by
  rw [le_rateDistortion_iff]
  intro π hprob hfst hdist
  let π' : Measure (γ × δ) := π.map (Prod.map eα eβ)
  have hprob' : IsProbabilityMeasure π' :=
    isProbabilityMeasure_map_of_aemeasurable (eα.measurable.prodMap eβ.measurable).aemeasurable
  have hfst' : π'.fst = μ.map eα := by
    rw [Measure.fst, Measure.map_map measurable_fst (eα.measurable.prodMap eβ.measurable),
      show Prod.fst ∘ Prod.map eα eβ = eα ∘ Prod.fst from rfl,
      ← Measure.map_map eα.measurable measurable_fst, ← Measure.fst, hfst]
  have hdist' : expectedDistortion ρ' π' ≤ ENNReal.ofReal D := by
    rw [expectedDistortion_map π eα.measurable eβ.measurable hρ']
    have hfun : (fun x y ↦ ρ' (eα x) (eβ y)) = ρ := funext₂ hρ
    rwa [hfun]
  exact (rateDistortion_le_of_coupling π' hfst' hdist').trans
    (mutualInfo_map_prodMap_le π eα.measurable eβ.measurable)

/-- Invariance of `rateDistortion` under measurable equivalences of the source and reproduction
alphabets preserving the measurable distortion cost. -/
theorem rateDistortion_map (μ : Measure α) (eα : α ≃ᵐ γ) (eβ : β ≃ᵐ δ)
    (ρ : α → β → ℝ) (hρ_meas : Measurable (Function.uncurry ρ))
    (ρ' : γ → δ → ℝ) (hρ : ∀ x y, ρ' (eα x) (eβ y) = ρ x y) (D : ℝ) :
    rateDistortion (μ.map eα) ρ' D = rateDistortion μ ρ D := by
  have hρ'_meas : Measurable (Function.uncurry ρ') := by
    have hcomp : Function.uncurry ρ' = Function.uncurry ρ ∘ Prod.map eα.symm eβ.symm := by
      ext ⟨x', y'⟩
      simpa using hρ (eα.symm x') (eβ.symm y')
    rw [hcomp]
    exact hρ_meas.comp (eα.symm.measurable.prodMap eβ.symm.measurable)
  refine le_antisymm (rateDistortion_map_le μ eα eβ ρ ρ' hρ'_meas hρ D) ?_
  have h := rateDistortion_map_le (μ.map eα) eα.symm eβ.symm ρ' ρ hρ_meas (fun x' y' ↦ by
    simpa [eα.apply_symm_apply, eβ.apply_symm_apply] using
      (hρ (eα.symm x') (eβ.symm y')).symm) D
  simpa [MeasurableEquiv.map_symm_map] using h

/-- **Markov-kernel representation** of the rate–distortion function: when `β` is a nonempty
standard Borel space, minimizing over couplings `π` with first marginal `μ` is equivalent to
minimizing over Markov kernels `κ : Kernel α β` via `π = μ ⊗ₘ κ`. -/
theorem rateDistortion_eq_iInf_kernel [StandardBorelSpace β] [Nonempty β]
    (μ : Measure α) [IsProbabilityMeasure μ] (ρ : α → β → ℝ) (D : ℝ) :
    rateDistortion μ ρ D =
      ⨅ (κ : Kernel α β) (_ : IsMarkovKernel κ)
        (_ : expectedDistortion ρ (μ ⊗ₘ κ) ≤ ENNReal.ofReal D), mutualInfo (μ ⊗ₘ κ) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun κ hκ ↦ le_iInf fun hdist ↦ ?_
    exact rateDistortion_le_of_coupling (μ ⊗ₘ κ) (Measure.fst_compProd μ κ) hdist
  · rw [le_rateDistortion_iff]
    intro π hprob hfst hdist
    let κ : Kernel α β := π.condKernel
    have hdis : μ ⊗ₘ κ = π := by
      have h := Measure.disintegrate π κ
      rwa [hfst] at h
    refine iInf_le_of_le κ (iInf_le_of_le inferInstance (iInf_le_of_le ?_ ?_))
    · rwa [hdis]
    · rw [hdis]

/-- The rate–distortion function in bits per symbol,
`rateDistortion μ ρ D / ENNReal.ofReal (Real.log 2)`. -/
noncomputable def rateDistortionBits (μ : Measure α) (ρ : α → β → ℝ) (D : ℝ) : ℝ≥0∞ :=
  rateDistortion μ ρ D / ENNReal.ofReal (Real.log 2)

/-- Definitional unfolding of `rateDistortionBits`. -/
theorem rateDistortionBits_def (μ : Measure α) (ρ : α → β → ℝ) (D : ℝ) :
    rateDistortionBits μ ρ D = rateDistortion μ ρ D / ENNReal.ofReal (Real.log 2) :=
  (rfl)

/-- `rateDistortionBits` is antitone in the distortion threshold `D`. -/
theorem rateDistortionBits_antitone (μ : Measure α) (ρ : α → β → ℝ) :
    Antitone (rateDistortionBits μ ρ) :=
  fun _ _ hD ↦ ENNReal.div_le_div_right (rateDistortion_antitone μ ρ hD) _

/-- Real-valued relation between `rateDistortionBits` and `rateDistortion`. -/
theorem toReal_rateDistortionBits (μ : Measure α) (ρ : α → β → ℝ) (D : ℝ) :
    (rateDistortionBits μ ρ D).toReal = (rateDistortion μ ρ D).toReal / Real.log 2 := by
  rw [rateDistortionBits_def, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]

end RateDistortionFunction

/-- An `(size, blockLength)` **block source code** with source alphabet `α` and reproduction
alphabet `β`, consisting of a measurable encoder `(Fin blockLength → α) → Fin size` and a decoder
`Fin size → (Fin blockLength → β)`. -/
public structure BlockSourceCode (α β : Type*) [MeasurableSpace α] [MeasurableSpace β]
    (size blockLength : ℕ) where
  /-- Measurable encoder mapping length-`blockLength` source blocks to codeword indices. -/
  encode : (Fin blockLength → α) → Fin size
  /-- Decoder mapping codeword indices to length-`blockLength` reproduction blocks. -/
  decode : Fin size → (Fin blockLength → β)
  /-- Measurability of the encoder. -/
  measurable_encode : Measurable encode

section BlockCodesAndConverse

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

namespace BlockSourceCode

/-- End-to-end reconstruction map `decode ∘ encode` of a block source code. -/
def reconstruct {M L : ℕ} (C : BlockSourceCode α β M L) :
    (Fin L → α) → (Fin L → β) :=
  C.decode ∘ C.encode

/-- Definitional unfolding of `BlockSourceCode.reconstruct`. -/
theorem reconstruct_def {M L : ℕ} (C : BlockSourceCode α β M L) :
    C.reconstruct = C.decode ∘ C.encode :=
  (rfl)

/-- Pointwise evaluation of `BlockSourceCode.reconstruct`. -/
@[simp, grind =]
theorem reconstruct_apply {M L : ℕ} (C : BlockSourceCode α β M L) (x : Fin L → α) :
    C.reconstruct x = C.decode (C.encode x) :=
  (rfl)

/-- Measurability of the reconstruction map of any block source code. -/
theorem measurable_reconstruct {M L : ℕ} (C : BlockSourceCode α β M L) :
    Measurable C.reconstruct :=
  (measurable_from_top).comp C.measurable_encode

/-- Code rate in nats per symbol, `Real.log M / L`. -/
noncomputable def rateNats {M L : ℕ} (_ : BlockSourceCode α β M L) : ℝ :=
  Real.log M / L

/-- Definitional unfolding of `BlockSourceCode.rateNats`. -/
theorem rateNats_def {M L : ℕ} (C : BlockSourceCode α β M L) :
    C.rateNats = Real.log M / L :=
  (rfl)

/-- Code rate in bits per symbol, `Real.logb 2 M / L`. -/
noncomputable def rateBits {M L : ℕ} (_ : BlockSourceCode α β M L) : ℝ :=
  Real.logb 2 M / L

/-- Definitional unfolding of `BlockSourceCode.rateBits`. -/
theorem rateBits_def {M L : ℕ} (C : BlockSourceCode α β M L) :
    C.rateBits = Real.logb 2 M / L :=
  (rfl)

/-- `rateBits` equals `rateNats / Real.log 2`. -/
theorem rateBits_eq_rateNats_div {M L : ℕ} (C : BlockSourceCode α β M L) :
    C.rateBits = C.rateNats / Real.log 2 := by
  rw [rateBits_def, rateNats_def, Real.logb]
  ring

/-- Block-averaged expected distortion of a block source code `C` under memoryless source `μ` and
distortion cost `ρ`. -/
noncomputable def expectedDistortion {M L : ℕ} (C : BlockSourceCode α β M L)
    (μ : Measure α) (ρ : α → β → ℝ) : ℝ≥0∞ :=
  (L : ℝ≥0∞)⁻¹ * ∑ i : Fin L,
    RateDistortion.expectedDistortion ρ
      ((Measure.pi fun _ : Fin L ↦ μ).map fun x ↦ (x i, C.reconstruct x i))

/-- Definitional unfolding of `BlockSourceCode.expectedDistortion`. -/
theorem expectedDistortion_def {M L : ℕ} (C : BlockSourceCode α β M L)
    (μ : Measure α) (ρ : α → β → ℝ) :
    C.expectedDistortion μ ρ =
      (L : ℝ≥0∞)⁻¹ * ∑ i : Fin L,
        RateDistortion.expectedDistortion ρ
          ((Measure.pi fun _ : Fin L ↦ μ).map fun x ↦ (x i, C.reconstruct x i)) :=
  (rfl)

/-- Admissibility of a block source code `C` at distortion level `D`: its block-averaged expected
distortion is at most `ENNReal.ofReal D`. -/
def IsAdmissible {M L : ℕ} (C : BlockSourceCode α β M L)
    (μ : Measure α) (ρ : α → β → ℝ) (D : ℝ) : Prop :=
  C.expectedDistortion μ ρ ≤ ENNReal.ofReal D

/-- Definitional unfolding of `BlockSourceCode.IsAdmissible`. -/
theorem isAdmissible_def {M L : ℕ} (C : BlockSourceCode α β M L)
    (μ : Measure α) (ρ : α → β → ℝ) (D : ℝ) :
    C.IsAdmissible μ ρ D = (C.expectedDistortion μ ρ ≤ ENNReal.ofReal D) :=
  (rfl)

/-- Characterization of `BlockSourceCode.IsAdmissible`. -/
@[simp]
theorem isAdmissible_iff {M L : ℕ} (C : BlockSourceCode α β M L)
    (μ : Measure α) (ρ : α → β → ℝ) (D : ℝ) :
    C.IsAdmissible μ ρ D ↔ C.expectedDistortion μ ρ ≤ ENNReal.ofReal D :=
  Iff.rfl

end BlockSourceCode

/-- **Finite-alphabet mutual information bound**: for any probability measure `π` on `α × β` where
`β` is a finite discrete measurable space,
`mutualInfo π ≤ ENNReal.ofReal (Real.log (Fintype.card β))`. -/
theorem mutualInfo_le_log_card (π : Measure (α × β)) [IsProbabilityMeasure π]
    [Fintype β] [MeasurableSingletonClass β] :
    mutualInfo π ≤ ENNReal.ofReal (Real.log (Fintype.card β)) := by
  by_cases hcard : Fintype.card β = 0
  · have hempty : IsEmpty β := Fintype.card_eq_zero_iff.mp hcard
    exact False.elim (IsProbabilityMeasure.ne_zero π (Measure.eq_zero_of_isEmpty π))
  have hpos : 0 < Fintype.card β := Nat.pos_of_ne_zero hcard
  have hM1 : (1 : ℝ) ≤ Fintype.card β := by exact_mod_cast hpos
  have hlog_nonneg : 0 ≤ Real.log (Fintype.card β) := Real.log_nonneg hM1
  let M : ℝ≥0∞ := Fintype.card β
  have hM_ne_zero : M ≠ 0 := Nat.cast_ne_zero.mpr hcard
  have hM_ne_top : M ≠ ⊤ := ENNReal.natCast_ne_top _
  let ν : Measure β := M⁻¹ • Measure.count
  have hν_univ : ν Set.univ = 1 := by
    simp [ν, M, Measure.count_univ, ENNReal.inv_mul_cancel hM_ne_zero hM_ne_top]
  have hν_prob : IsProbabilityMeasure ν := ⟨hν_univ⟩
  let μ₀ : Measure (α × β) := π.fst.prod ν
  have hμ₀_prob : IsProbabilityMeasure μ₀ := inferInstance
  have hle_smul : π ≤ M • μ₀ := by
    refine Measure.le_intro fun E hE _ ↦ ?_
    have hE_eq : E = ⋃ y : β, {x : α | (x, y) ∈ E} ×ˢ {y} := by
      ext ⟨x, y⟩
      simp
    have hdisj : Pairwise fun y₁ y₂ : β ↦
        Disjoint ({x : α | (x, y₁) ∈ E} ×ˢ {y₁}) ({x : α | (x, y₂) ∈ E} ×ˢ {y₂}) := by
      intro y₁ y₂ hy
      rw [Set.disjoint_left]
      intro p hp₁ hp₂
      exact hy (hp₁.2.symm.trans hp₂.2)
    have hmeas : ∀ y : β, MeasurableSet ({x : α | (x, y) ∈ E} ×ˢ {y}) := fun y ↦
      (hE.preimage (measurable_id.prodMk measurable_const)).prod (measurableSet_singleton y)
    rw [hE_eq, measure_iUnion hdisj hmeas, tsum_fintype]
    have hterm : ∀ y : β, π ({x : α | (x, y) ∈ E} ×ˢ {y}) ≤
        M * μ₀ ({x : α | (x, y) ∈ E} ×ˢ {y}) := by
      intro y
      have hEy : MeasurableSet {x : α | (x, y) ∈ E} :=
        hE.preimage (measurable_id.prodMk measurable_const)
      calc
        π ({x : α | (x, y) ∈ E} ×ˢ {y})
          ≤ π ({x : α | (x, y) ∈ E} ×ˢ Set.univ) :=
            measure_mono (Set.prod_mono_right (Set.subset_univ _))
        _ = π.fst {x : α | (x, y) ∈ E} := by
            rw [Measure.fst_apply hEy, Set.prod_univ]
        _ = M * (π.fst {x : α | (x, y) ∈ E} * M⁻¹) := by
            rw [mul_comm (π.fst _), ← mul_assoc, ENNReal.mul_inv_cancel hM_ne_zero hM_ne_top,
              one_mul]
        _ = M * μ₀ ({x : α | (x, y) ∈ E} ×ˢ {y}) := by
            dsimp only [μ₀]
            rw [Measure.prod_prod]
            simp [ν]
    calc
      ∑ y : β, π ({x : α | (x, y) ∈ E} ×ˢ {y})
        ≤ ∑ y : β, M * μ₀ ({x : α | (x, y) ∈ E} ×ˢ {y}) :=
          Finset.sum_le_sum fun y _ ↦ hterm y
      _ = M * ∑ y : β, μ₀ ({x : α | (x, y) ∈ E} ×ˢ {y}) := by
          rw [← Finset.mul_sum]
      _ = (M • μ₀) (⋃ y : β, {x : α | (x, y) ∈ E} ×ˢ {y}) := by
          rw [measure_iUnion hdisj hmeas, tsum_fintype]
          simp only [smul_apply, smul_eq_mul, Finset.mul_sum]
  have hac : π ≪ μ₀ := Measure.absolutelyContinuous_of_le_smul hle_smul
  have hrn_le : ∀ᵐ p ∂μ₀, π.rnDeriv μ₀ p ≤ M := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (π.measurable_rnDeriv μ₀)
      fun s hs _ ↦ ?_
    rw [Measure.setLIntegral_rnDeriv hac]
    simpa [smul_apply, smul_eq_mul] using hle_smul s
  have hpoint : ∀ᵐ p ∂μ₀,
      ENNReal.ofReal (klFun (π.rnDeriv μ₀ p).toReal) +
          ENNReal.ofReal (π.rnDeriv μ₀ p).toReal ≤
        ENNReal.ofReal (π.rnDeriv μ₀ p).toReal *
          ENNReal.ofReal (Real.log (Fintype.card β)) + 1 := by
    filter_upwards [hrn_le] with p hp
    set r : ℝ := (π.rnDeriv μ₀ p).toReal
    have hr_nonneg : 0 ≤ r := ENNReal.toReal_nonneg
    have hr_le : r ≤ Fintype.card β := by
      have h := ENNReal.toReal_mono hM_ne_top hp
      simpa [r, M] using h
    have hkl_nonneg : 0 ≤ klFun r := klFun_nonneg hr_nonneg
    have hreal : klFun r + r ≤ r * Real.log (Fintype.card β) + 1 := by
      rw [klFun_apply]
      have hmul : r * Real.log r ≤ r * Real.log (Fintype.card β) := by
        obtain hr_zero | hr_pos := eq_or_lt_of_le hr_nonneg
        · rw [← hr_zero]
          simp
        · exact mul_le_mul_of_nonneg_left (Real.log_le_log hr_pos hr_le) hr_nonneg
      linarith
    calc
      ENNReal.ofReal (klFun r) + ENNReal.ofReal r
        = ENNReal.ofReal (klFun r + r) := (ENNReal.ofReal_add hkl_nonneg hr_nonneg).symm
      _ ≤ ENNReal.ofReal (r * Real.log (Fintype.card β) + 1) := ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal r * ENNReal.ofReal (Real.log (Fintype.card β)) + 1 := by
          rw [ENNReal.ofReal_add (mul_nonneg hr_nonneg hlog_nonneg) zero_le_one,
            ENNReal.ofReal_mul hr_nonneg, ENNReal.ofReal_one]
  have hrn_int : ∫⁻ p, ENNReal.ofReal (π.rnDeriv μ₀ p).toReal ∂μ₀ = 1 := by
    have hae : (fun p ↦ ENNReal.ofReal (π.rnDeriv μ₀ p).toReal) =ᵐ[μ₀] π.rnDeriv μ₀ := by
      filter_upwards [π.rnDeriv_lt_top μ₀] with p hp
      exact ENNReal.ofReal_toReal hp.ne
    rw [lintegral_congr_ae hae, Measure.lintegral_rnDeriv hac, measure_univ]
  have hmeas_kl : Measurable fun p ↦ ENNReal.ofReal (klFun (π.rnDeriv μ₀ p).toReal) :=
    ENNReal.measurable_ofReal.comp
      (measurable_klFun.comp (π.measurable_rnDeriv μ₀).ennreal_toReal)
  have hmeas_rn : Measurable fun p ↦ ENNReal.ofReal (π.rnDeriv μ₀ p).toReal :=
    ENNReal.measurable_ofReal.comp (π.measurable_rnDeriv μ₀).ennreal_toReal
  have hint_le : klDiv π μ₀ + 1 ≤ ENNReal.ofReal (Real.log (Fintype.card β)) + 1 := by
    rw [klDiv_eq_lintegral_klFun_of_ac hac]
    calc
      (∫⁻ p, ENNReal.ofReal (klFun (π.rnDeriv μ₀ p).toReal) ∂μ₀) + 1
        = ∫⁻ p, ENNReal.ofReal (klFun (π.rnDeriv μ₀ p).toReal) +
            ENNReal.ofReal (π.rnDeriv μ₀ p).toReal ∂μ₀ := by
          rw [lintegral_add_left hmeas_kl, hrn_int]
      _ ≤ ∫⁻ p, ENNReal.ofReal (π.rnDeriv μ₀ p).toReal *
            ENNReal.ofReal (Real.log (Fintype.card β)) + 1 ∂μ₀ :=
          lintegral_mono_ae hpoint
      _ = ENNReal.ofReal (Real.log (Fintype.card β)) + 1 := by
          rw [lintegral_add_right _ measurable_const, lintegral_mul_const _ hmeas_rn,
            hrn_int, one_mul, lintegral_const, measure_univ, mul_one]
  exact (mutualInfo_le_klDiv_fst_prod π ν).trans
    ((ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp hint_le)

private lemma sum_mutualInfo_map_eval_fin_le :
    ∀ {n : ℕ} (μ : Fin n → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
      (π : Measure ((Fin n → α) × (Fin n → β))) [IsProbabilityMeasure π],
      π.fst = Measure.pi μ →
      ∑ i : Fin n, mutualInfo (π.map fun p ↦ (p.1 i, p.2 i)) ≤ mutualInfo π
  | 0, _, _, _, _, _ => by simp
  | n + 1, μ, _, π, hprob, hfst => by
    let eX : (Fin (n + 1) → α) ≃ᵐ α × (Fin n → α) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0
    let splitMap : (Fin (n + 1) → α) × (Fin (n + 1) → β) →
        α × ((Fin n → α) × (Fin (n + 1) → β)) :=
      fun p ↦ (p.1 0, (fun j : Fin n ↦ p.1 j.succ, p.2))
    have hsplit_meas : Measurable splitMap := by fun_prop
    let π' : Measure (α × ((Fin n → α) × (Fin (n + 1) → β))) := π.map splitMap
    have hprob' : IsProbabilityMeasure π' :=
      isProbabilityMeasure_map_of_aemeasurable hsplit_meas.aemeasurable
    let μTail : Fin n → Measure α := fun j ↦ μ j.succ
    have hprobTail : ∀ j, IsProbabilityMeasure (μTail j) := fun j ↦ inferInstance
    have hpi_split : (Measure.pi μ).map eX = (μ 0).prod (Measure.pi μTail) := by
      have hmp := measurePreserving_piFinSuccAbove (fun i : Fin (n + 1) ↦ μ i) 0
      simpa [eX, μTail] using hmp.map_eq
    have hπ'_fst : π'.fst = μ 0 := by
      rw [Measure.fst, Measure.map_map measurable_fst hsplit_meas]
      have h1 : Prod.fst ∘ splitMap = (Prod.fst ∘ eX) ∘ Prod.fst := rfl
      rw [h1, ← Measure.map_map (measurable_fst.comp eX.measurable) measurable_fst, ← Measure.fst,
        hfst, ← Measure.map_map measurable_fst eX.measurable, hpi_split, Measure.map_fst_prod,
        measure_univ, one_smul]
    let tailMap : (Fin n → α) × (Fin (n + 1) → β) → (Fin n → α) × (Fin n → β) :=
      fun q ↦ (q.1, fun j : Fin n ↦ q.2 j.succ)
    have htailMap_meas : Measurable tailMap := by fun_prop
    let πTail : Measure ((Fin n → α) × (Fin n → β)) := π'.snd.map tailMap
    have hprob_πTail : IsProbabilityMeasure πTail :=
      isProbabilityMeasure_map_of_aemeasurable htailMap_meas.aemeasurable
    have hπTail_fst : πTail.fst = Measure.pi μTail := by
      simp only [πTail, π', Measure.fst, Measure.snd]
      rw [Measure.map_map measurable_fst htailMap_meas,
        Measure.map_map (measurable_fst.comp htailMap_meas) measurable_snd,
        Measure.map_map ((measurable_fst.comp htailMap_meas).comp measurable_snd) hsplit_meas]
      have h1 : ((Prod.fst ∘ tailMap) ∘ Prod.snd) ∘ splitMap = (Prod.snd ∘ eX) ∘ Prod.fst := rfl
      rw [h1, ← Measure.map_map (measurable_snd.comp eX.measurable) measurable_fst, ← Measure.fst,
        hfst, ← Measure.map_map measurable_snd eX.measurable, hpi_split, Measure.map_snd_prod,
        measure_univ, one_smul]
    have ih := sum_mutualInfo_map_eval_fin_le μTail πTail hπTail_fst
    have hhead : mutualInfo (π.map fun p ↦ (p.1 0, p.2 0)) ≤ mutualInfo π' := by
      have hq0_meas : Measurable fun q : (Fin n → α) × (Fin (n + 1) → β) ↦ q.2 0 := by fun_prop
      have hmap_eq : (π.map fun p ↦ (p.1 0, p.2 0)) =
          π'.map (Prod.map id fun q : (Fin n → α) × (Fin (n + 1) → β) ↦ q.2 0) := by
        rw [Measure.map_map (measurable_id.prodMap hq0_meas) hsplit_meas]
        rfl
      rw [hmap_eq]
      exact mutualInfo_map_prodMap_le π' measurable_id hq0_meas
    have htail_sum : ∑ j : Fin n, mutualInfo (π.map fun p ↦ (p.1 j.succ, p.2 j.succ)) ≤
        mutualInfo π'.snd := by
      have hmap_eq : ∀ j : Fin n, (π.map fun p ↦ (p.1 j.succ, p.2 j.succ)) =
          πTail.map fun q ↦ (q.1 j, q.2 j) := by
        intro j
        have hj : Measurable fun q : (Fin n → α) × (Fin n → β) ↦ (q.1 j, q.2 j) := by fun_prop
        simp only [πTail, π', Measure.snd]
        rw [Measure.map_map hj htailMap_meas,
          Measure.map_map (hj.comp htailMap_meas) measurable_snd,
          Measure.map_map ((hj.comp htailMap_meas).comp measurable_snd) hsplit_meas]
        rfl
      simp_rw [hmap_eq]
      have hdp : mutualInfo πTail ≤ mutualInfo π'.snd := by
        have hq2 : Measurable fun y : Fin (n + 1) → β ↦ fun j : Fin n ↦ y j.succ := by fun_prop
        change mutualInfo (π'.snd.map
          (Prod.map id (fun y : Fin (n + 1) → β ↦ fun j : Fin n ↦ y j.succ))) ≤ mutualInfo π'.snd
        exact mutualInfo_map_prodMap_le π'.snd measurable_id hq2
      exact ih.trans hdp
    have hchain : mutualInfo π' + mutualInfo π'.snd = mutualInfo π := by
      let eProd : ((Fin (n + 1) → α) × (Fin (n + 1) → β)) ≃ᵐ
          (α × ((Fin n → α) × (Fin (n + 1) → β))) :=
        { toEquiv :=
            { toFun := splitMap
              invFun := fun q ↦ (eX.symm (q.1, q.2.1), q.2.2)
              left_inv := fun p ↦ by
                ext i
                · exact Fin.cases rfl (fun j ↦ rfl) i
                · rfl
              right_inv := fun q ↦ by
                ext
                · rfl
                · simp [eX, splitMap]
                · rfl }
          measurable_toFun := hsplit_meas
          measurable_invFun :=
            (eX.symm.measurable.comp (measurable_fst.prodMk
              (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd) }
      have href : ((Measure.pi μ).prod π.snd).map eProd =
          (μ 0).prod ((Measure.pi μTail).prod π.snd) := by
        have h2 : ((Measure.pi μ).prod π.snd).map (Prod.map eX id) =
            ((Measure.pi μ).map eX).prod (π.snd.map id) :=
          (Measure.map_prod_map (Measure.pi μ) π.snd eX.measurable measurable_id).symm
        rw [hpi_split, Measure.map_id] at h2
        have h3 := (MeasureTheory.measurePreserving_prodAssoc (μ 0) (Measure.pi μTail) π.snd).map_eq
        rw [← h2, Measure.map_map MeasurableEquiv.prodAssoc.measurable
          (eX.measurable.prodMap measurable_id)] at h3
        have hcomp : (⇑MeasurableEquiv.prodAssoc ∘ Prod.map ⇑eX id) = ⇑eProd := by
          ext p <;> rfl
        rwa [hcomp] at h3
      have hkl : mutualInfo π = klDiv π' ((μ 0).prod ((Measure.pi μTail).prod π.snd)) := by
        rw [mutualInfo_def, hfst, ← href]
        exact (klDiv_map_measurableEquiv π ((Measure.pi μ).prod π.snd) eProd).symm
      have hπ'_snd_fst : π'.snd.fst = Measure.pi μTail := by
        simp only [π', Measure.fst, Measure.snd]
        rw [Measure.map_map measurable_fst measurable_snd,
          Measure.map_map (measurable_fst.comp measurable_snd) hsplit_meas]
        have h1 : (Prod.fst ∘ Prod.snd) ∘ splitMap = (Prod.snd ∘ eX) ∘ Prod.fst := rfl
        rw [h1, ← Measure.map_map (measurable_snd.comp eX.measurable) measurable_fst, ← Measure.fst,
          hfst, ← Measure.map_map measurable_snd eX.measurable, hpi_split, Measure.map_snd_prod,
          measure_univ, one_smul]
      have hπ'_snd_snd : π'.snd.snd = π.snd := by
        simp only [π', Measure.snd]
        rw [Measure.map_map measurable_snd measurable_snd,
          Measure.map_map (measurable_snd.comp measurable_snd) hsplit_meas]
        rfl
      rw [hkl, ← hπ'_fst, klDiv_fst_prod_eq_mutualInfo_add π' ((Measure.pi μTail).prod π.snd),
        mutualInfo_def π'.snd, hπ'_snd_fst, hπ'_snd_snd]
    rw [Fin.sum_univ_succ]
    calc
      mutualInfo (π.map fun p ↦ (p.1 0, p.2 0)) +
          ∑ j : Fin n, mutualInfo (π.map fun p ↦ (p.1 j.succ, p.2 j.succ))
        ≤ mutualInfo π' + mutualInfo π'.snd := add_le_add hhead htail_sum
      _ = mutualInfo π := hchain

/-- **Product-source mutual information superadditivity**: for any finite product of probability
measures `Measure.pi μ` and any joint probability measure `π` on `(ι → α) × (ι → β)` with first
marginal `Measure.pi μ`, the sum of coordinate mutual informations is at most `mutualInfo π`. -/
theorem sum_mutualInfo_map_eval_le {ι : Type*} [Fintype ι]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    (π : Measure ((ι → α) × (ι → β))) [IsProbabilityMeasure π]
    (hfst : π.fst = Measure.pi μ) :
    ∑ i : ι, mutualInfo (π.map fun p ↦ (p.1 i, p.2 i)) ≤ mutualInfo π := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let eA : (ι → α) ≃ᵐ (Fin (Fintype.card ι) → α) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ α) e
  let eB : (ι → β) ≃ᵐ (Fin (Fintype.card ι) → β) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ β) e
  let μ' : Fin (Fintype.card ι) → Measure α := fun k ↦ μ (e.symm k)
  let π' : Measure ((Fin (Fintype.card ι) → α) × (Fin (Fintype.card ι) → β)) :=
    π.map (Prod.map eA eB)
  have hprob' : IsProbabilityMeasure π' :=
    isProbabilityMeasure_map_of_aemeasurable (eA.measurable.prodMap eB.measurable).aemeasurable
  have hpi' : (Measure.pi μ).map eA = Measure.pi μ' := by
    have hmp := MeasureTheory.measurePreserving_piCongrLeft μ' e
    have hμ : (fun i ↦ μ' (e i)) = μ := funext fun i ↦ by simp [μ']
    rw [hμ] at hmp
    exact hmp.map_eq
  have hfst' : π'.fst = Measure.pi μ' := by
    rw [Measure.fst, Measure.map_map measurable_fst (eA.measurable.prodMap eB.measurable),
      show Prod.fst ∘ Prod.map eA eB = eA ∘ Prod.fst from rfl,
      ← Measure.map_map eA.measurable measurable_fst, ← Measure.fst, hfst, hpi']
  have hfin := sum_mutualInfo_map_eval_fin_le μ' π' hfst'
  have hmi_le : mutualInfo π' ≤ mutualInfo π :=
    mutualInfo_map_prodMap_le π eA.measurable eB.measurable
  have hsum_eq : ∑ i : ι, mutualInfo (π.map fun p ↦ (p.1 i, p.2 i)) =
      ∑ k : Fin (Fintype.card ι), mutualInfo (π'.map fun p ↦ (p.1 k, p.2 k)) := by
    refine Fintype.sum_equiv e _ _ fun i ↦ ?_
    congr 1
    have hi : Measurable fun p : (Fin (Fintype.card ι) → α) × (Fin (Fintype.card ι) → β) ↦
        (p.1 (e i), p.2 (e i)) := by fun_prop
    rw [Measure.map_map hi (eA.measurable.prodMap eB.measurable)]
    congr 1
    ext p <;> simp [eA, eB, MeasurableEquiv.piCongrLeft_apply_apply]
  rw [hsum_eq]
  exact hfin.trans hmi_le

/-- **Shannon's Rate–Distortion Converse (nats)**: any `(M, L)` block source code (`M, L ≥ 1`)
that is `D`-admissible (`D ≥ 0`) for a memoryless source `μ` has code rate at least
`rateDistortion μ ρ D`. -/
theorem BlockSourceCode.rateDistortion_le_rateNats {M L : ℕ} (hM : 0 < M) (hL : 0 < L)
    (C : BlockSourceCode α β M L) (μ : Measure α) [IsProbabilityMeasure μ]
    (ρ : α → β → ℝ) {D : ℝ} (hD : 0 ≤ D) (hadm : C.IsAdmissible μ ρ D) :
    rateDistortion μ ρ D ≤ ENNReal.ofReal C.rateNats := by
  let μL : Measure (Fin L → α) := Measure.pi fun _ : Fin L ↦ μ
  let π : Measure ((Fin L → α) × (Fin L → β)) := μL.map fun x ↦ (x, C.reconstruct x)
  have hπ_meas : Measurable fun x : Fin L → α ↦ (x, C.reconstruct x) :=
    measurable_id.prodMk C.measurable_reconstruct
  have hπ_prob : IsProbabilityMeasure π :=
    isProbabilityMeasure_map_of_aemeasurable hπ_meas.aemeasurable
  have hπ_fst : π.fst = μL := by
    rw [Measure.fst, Measure.map_map measurable_fst hπ_meas]
    change μL.map id = μL
    exact Measure.map_id
  let πCode : Measure ((Fin L → α) × Fin M) := μL.map fun x ↦ (x, C.encode x)
  have hπCode_meas : Measurable fun x : Fin L → α ↦ (x, C.encode x) :=
    measurable_id.prodMk C.measurable_encode
  have hπCode_prob : IsProbabilityMeasure πCode :=
    isProbabilityMeasure_map_of_aemeasurable hπCode_meas.aemeasurable
  have hdec_meas : @Measurable (Fin M) (Fin L → β) ⊤ MeasurableSpace.pi C.decode :=
    measurable_from_top
  have hπ_eq : π = πCode.map (Prod.map id C.decode) := by
    rw [Measure.map_map (measurable_id.prodMap hdec_meas) hπCode_meas]
    rfl
  have hmi_π : mutualInfo π ≤ ENNReal.ofReal (Real.log M) := by
    rw [hπ_eq]
    calc
      mutualInfo (πCode.map (Prod.map id C.decode))
        ≤ mutualInfo πCode := mutualInfo_map_prodMap_le πCode measurable_id hdec_meas
      _ ≤ ENNReal.ofReal (Real.log (Fintype.card (Fin M))) := mutualInfo_le_log_card πCode
      _ = ENNReal.ofReal (Real.log M) := by rw [Fintype.card_fin]
  let πi : Fin L → Measure (α × β) := fun i ↦ π.map fun p ↦ (p.1 i, p.2 i)
  have hπi_eq : ∀ i : Fin L,
      πi i = μL.map fun x ↦ (x i, C.reconstruct x i) := by
    intro i
    have hi : Measurable fun p : (Fin L → α) × (Fin L → β) ↦ (p.1 i, p.2 i) := by fun_prop
    dsimp only [πi]
    rw [Measure.map_map hi hπ_meas]
    rfl
  have hπi_prob : ∀ i : Fin L, IsProbabilityMeasure (πi i) := by
    intro i
    rw [hπi_eq i]
    exact isProbabilityMeasure_map_of_aemeasurable
      ((measurable_pi_apply i).prodMk ((measurable_pi_apply i).comp C.measurable_reconstruct)
        |>.aemeasurable)
  have hπi_fst : ∀ i : Fin L, (πi i).fst = μ := by
    intro i
    have hmeas_i : Measurable fun x : Fin L → α ↦ (x i, C.reconstruct x i) :=
      (measurable_pi_apply i).prodMk ((measurable_pi_apply i).comp C.measurable_reconstruct)
    rw [hπi_eq i, Measure.fst, Measure.map_map measurable_fst hmeas_i]
    have hproj := MeasureTheory.measurePreserving_eval (fun _ : Fin L ↦ μ) i
    simpa [μL, Function.comp_def] using hproj.map_eq
  let d : Fin L → ℝ≥0∞ := fun i ↦ RateDistortion.expectedDistortion ρ (πi i)
  have hd_ne_top : ∀ i : Fin L, d i ≠ ⊤ := by
    intro i htop
    have hadm' : (L : ℝ≥0∞)⁻¹ * ∑ j : Fin L, d j ≤ ENNReal.ofReal D := by
      simpa [BlockSourceCode.IsAdmissible, BlockSourceCode.expectedDistortion, πi, hπi_eq, d]
        using hadm
    have hL_ne_top : (L : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top L
    have hsum_top : ∑ j : Fin L, d j = ⊤ := by
      have hle := Finset.single_le_sum (fun j _ ↦ (bot_le : 0 ≤ d j)) (Finset.mem_univ i)
      rwa [htop, top_le_iff] at hle
    have hprod_top : (L : ℝ≥0∞)⁻¹ * ∑ j : Fin L, d j = ⊤ := by
      rw [hsum_top, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr hL_ne_top)]
    rw [hprod_top] at hadm'
    exact ENNReal.ofReal_ne_top (top_unique hadm')
  have hsum_rd : ∑ i : Fin L, rateDistortion μ ρ (d i).toReal ≤ ENNReal.ofReal (Real.log M) := by
    calc
      ∑ i : Fin L, rateDistortion μ ρ (d i).toReal
        ≤ ∑ i : Fin L, mutualInfo (πi i) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact rateDistortion_le_of_coupling (πi i) (hπi_fst i)
            (le_of_eq (ENNReal.ofReal_toReal (hd_ne_top i)).symm)
      _ ≤ mutualInfo π := sum_mutualInfo_map_eval_le (fun _ ↦ μ) π hπ_fst
      _ ≤ ENNReal.ofReal (Real.log M) := hmi_π
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hlogM_ne_top : ENNReal.ofReal (Real.log M) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hrd_ne_top : ∀ i : Fin L, rateDistortion μ ρ (d i).toReal ≠ ⊤ := by
    intro i htop
    have hsum_top : ∑ j : Fin L, rateDistortion μ ρ (d j).toReal = ⊤ := by
      have hle := Finset.single_le_sum
        (fun j _ ↦ (bot_le : 0 ≤ rateDistortion μ ρ (d j).toReal)) (Finset.mem_univ i)
      rwa [htop, top_le_iff] at hle
    rw [hsum_top] at hsum_rd
    exact hlogM_ne_top (top_unique hsum_rd)
  let dAvg : ℝ := (L : ℝ)⁻¹ * ∑ i : Fin L, (d i).toReal
  have hdAvg_le : dAvg ≤ D := by
    have hadm' : (L : ℝ≥0∞)⁻¹ * ∑ i : Fin L, d i ≤ ENNReal.ofReal D := by
      simpa [BlockSourceCode.IsAdmissible, BlockSourceCode.expectedDistortion, πi, hπi_eq, d]
        using hadm
    have hsum_coe : (∑ i : Fin L, d i) = ENNReal.ofReal (∑ i : Fin L, (d i).toReal) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (ENNReal.ofReal_toReal (hd_ne_top i)).symm
    have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
    have hprod_coe : (L : ℝ≥0∞)⁻¹ * ∑ i : Fin L, d i = ENNReal.ofReal dAvg := by
      change (L : ℝ≥0∞)⁻¹ * ∑ i : Fin L, d i =
        ENNReal.ofReal ((L : ℝ)⁻¹ * ∑ i : Fin L, (d i).toReal)
      rw [hsum_coe, ENNReal.ofReal_mul (inv_nonneg.mpr hL_pos.le)]
      congr 1
      rw [← ENNReal.ofReal_natCast L, ENNReal.ofReal_inv_of_pos hL_pos]
    rw [hprod_coe] at hadm'
    exact (ENNReal.ofReal_le_ofReal_iff hD).mp hadm'
  have hconv : (L : ℝ) * (rateDistortion μ ρ dAvg).toReal ≤
      ∑ i : Fin L, (rateDistortion μ ρ (d i).toReal).toReal := by
    have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
    have hjensen := (rateDistortion_convexOn (μ := μ) ρ).map_sum_le
      (t := Finset.univ) (w := fun _ : Fin L ↦ (L : ℝ)⁻¹) (p := fun i : Fin L ↦ (d i).toReal)
      (fun _ _ ↦ inv_nonneg.mpr hL_pos.le)
      (by simp [hL_pos.ne'])
      (fun i _ ↦ ⟨ENNReal.toReal_nonneg, hrd_ne_top i⟩)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
    exact (le_inv_mul_iff₀ hL_pos).mp hjensen
  have hsum_toReal : ∑ i : Fin L, (rateDistortion μ ρ (d i).toReal).toReal ≤ Real.log M := by
    have h := ENNReal.toReal_mono hlogM_ne_top hsum_rd
    rw [ENNReal.toReal_sum (fun i _ ↦ hrd_ne_top i),
      ENNReal.toReal_ofReal (Real.log_nonneg hM1)] at h
    exact h
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hrd_dAvg_ne_top : rateDistortion μ ρ dAvg ≠ ⊤ := by
    induction L, hL using Nat.le_induction with
    | base =>
      have h0 : dAvg = (d 0).toReal := by simp [dAvg]
      rw [h0]
      exact hrd_ne_top 0
    | succ k _ _ =>
      have hmem : (∑ i : Fin (k + 1), (k + 1 : ℝ)⁻¹ • (d i).toReal) ∈
          {D : ℝ | 0 ≤ D ∧ rateDistortion μ ρ D ≠ ∞} :=
        (rateDistortion_convexOn (μ := μ) ρ).1.sum_mem
          (fun _ _ ↦ inv_nonneg.mpr (by positivity))
          (by simp [Nat.cast_add_one_ne_zero])
          (fun i _ ↦ ⟨ENNReal.toReal_nonneg, hrd_ne_top i⟩)
      simpa [dAvg, smul_eq_mul, ← Finset.mul_sum] using hmem.2
  calc
    rateDistortion μ ρ D ≤ rateDistortion μ ρ dAvg := rateDistortion_antitone μ ρ hdAvg_le
    _ = ENNReal.ofReal (rateDistortion μ ρ dAvg).toReal :=
        (ENNReal.ofReal_toReal hrd_dAvg_ne_top).symm
    _ ≤ ENNReal.ofReal C.rateNats := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [BlockSourceCode.rateNats_def, le_div_iff₀ hL_pos, mul_comm]
        exact hconv.trans hsum_toReal

/-- **Shannon's Rate–Distortion Converse (bits)**: any `(M, L)` block source code (`M, L ≥ 1`)
that is `D`-admissible (`D ≥ 0`) for a memoryless source `μ` has bit rate at least
`rateDistortionBits μ ρ D`. -/
theorem BlockSourceCode.rateDistortionBits_le_rateBits {M L : ℕ} (hM : 0 < M) (hL : 0 < L)
    (C : BlockSourceCode α β M L) (μ : Measure α) [IsProbabilityMeasure μ]
    (ρ : α → β → ℝ) {D : ℝ} (hD : 0 ≤ D) (hadm : C.IsAdmissible μ ρ D) :
    rateDistortionBits μ ρ D ≤ ENNReal.ofReal C.rateBits := by
  rw [rateDistortionBits_def, C.rateBits_eq_rateNats_div,
    ENNReal.ofReal_div_of_pos (Real.log_pos (by norm_num))]
  exact ENNReal.div_le_div_right (C.rateDistortion_le_rateNats hM hL μ ρ hD hadm) _

/-- **Contrapositive of Shannon's Converse (nats)**: any `(M, L)` block source code (`M, L ≥ 1`)
with rate strictly below `rateDistortion μ ρ D` (`D ≥ 0`) has expected distortion strictly greater
than `ENNReal.ofReal D`. -/
theorem BlockSourceCode.lt_expectedDistortion_of_rateNats_lt {M L : ℕ} (hM : 0 < M) (hL : 0 < L)
    (C : BlockSourceCode α β M L) (μ : Measure α) [IsProbabilityMeasure μ]
    (ρ : α → β → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hlt : ENNReal.ofReal C.rateNats < rateDistortion μ ρ D) :
    ENNReal.ofReal D < C.expectedDistortion μ ρ := by
  by_contra! hle
  exact not_le_of_gt hlt (C.rateDistortion_le_rateNats hM hL μ ρ hD hle)

/-- **Contrapositive of Shannon's Converse (bits)**: any `(M, L)` block source code (`M, L ≥ 1`)
with bit rate strictly below `rateDistortionBits μ ρ D` (`D ≥ 0`) has expected distortion strictly
greater than `ENNReal.ofReal D`. -/
theorem BlockSourceCode.lt_expectedDistortion_of_rateBits_lt {M L : ℕ} (hM : 0 < M) (hL : 0 < L)
    (C : BlockSourceCode α β M L) (μ : Measure α) [IsProbabilityMeasure μ]
    (ρ : α → β → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hlt : ENNReal.ofReal C.rateBits < rateDistortionBits μ ρ D) :
    ENNReal.ofReal D < C.expectedDistortion μ ρ := by
  by_contra! hle
  exact not_le_of_gt hlt (C.rateDistortionBits_le_rateBits hM hL μ ρ hD hle)

end BlockCodesAndConverse

section NonVacuityWitness

/-- Non-vacuity witness on a nontrivial binary alphabet `Bool` under Hamming distortion: for any
distortion budget `D ≥ 1`, there exists an explicit `(1, 1)` block source code that is
`D`-admissible and achieves `rateDistortion μ ρ D = 0`. -/
theorem exists_blockSourceCode_admissible_bool (μ : Measure Bool) [IsProbabilityMeasure μ]
    {D : ℝ} (hD : 1 ≤ D) :
    let ρ : Bool → Bool → ℝ := fun x y ↦ if x = y then 0 else 1
    (∃ C : BlockSourceCode Bool Bool 1 1, C.IsAdmissible μ ρ D ∧ C.rateNats = 0) ∧
      rateDistortion μ ρ D = 0 := by
  intro ρ
  have hρ_meas : Measurable (Function.uncurry ρ) := by fun_prop
  have hle : (∫⁻ x, ENNReal.ofReal (ρ x true) ∂μ) ≤ ENNReal.ofReal D := by
    calc
      (∫⁻ x, ENNReal.ofReal (ρ x true) ∂μ)
        ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂μ := by
          refine lintegral_mono fun x ↦ ?_
          by_cases hx : x = true <;> simp [ρ, hx]
      _ = 1 := by rw [lintegral_const, one_mul, measure_univ]
      _ ≤ ENNReal.ofReal D := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal hD
  let C : BlockSourceCode Bool Bool 1 1 := ⟨fun _ ↦ 0, fun _ _ ↦ true, measurable_const⟩
  refine ⟨⟨C, ?_, ?_⟩, rateDistortion_eq_zero_of_const_le hρ_meas true hle⟩
  · rw [BlockSourceCode.isAdmissible_iff, BlockSourceCode.expectedDistortion_def, Fin.sum_univ_one]
    simp only [Nat.cast_one, inv_one, one_mul]
    have hmap : ((Measure.pi fun _ : Fin 1 ↦ μ).map fun x : Fin 1 → Bool ↦
        (x 0, C.reconstruct x 0)) = μ.prod (Measure.dirac true) := by
      ext s hs
      have h1 : Measurable fun x : Fin 1 → Bool ↦ (x 0, C.reconstruct x 0) :=
        (measurable_pi_apply 0).prodMk ((measurable_pi_apply 0).comp C.measurable_reconstruct)
      rw [Measure.map_apply h1 hs, Measure.prod_apply_symm hs, lintegral_dirac]
      have hpre : (fun x : Fin 1 → Bool ↦ (x 0, C.reconstruct x 0)) ⁻¹' s =
          Set.pi Set.univ fun _ : Fin 1 ↦ (fun x ↦ (x, true)) ⁻¹' s := by
        ext x
        simp [Fin.forall_fin_one, C]
      rw [hpre, Measure.pi_pi]
      simp [Measure.map_apply (measurable_pi_apply 0)
        (hs.preimage (measurable_id.prodMk (measurable_const (b := true))))]
    rw [hmap, expectedDistortion_prod_dirac μ ρ true hρ_meas]
    exact hle
  · simp [BlockSourceCode.rateNats]

end NonVacuityWitness

end RateDistortion

end InformationTheory
