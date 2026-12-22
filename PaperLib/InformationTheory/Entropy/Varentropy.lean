/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Probability.Moments.Variance

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Discrete Information Content, Varentropy, and Tensorization

Discrete information content (surprisal) $-\log \mu(\{x\})$, extended and real-valued varentropy
of measures and random variables, invariance and uniform-vanishing laws, two-copy and
positive-part log-ratio integral formulas, tensorization on product and finite indexed product
measures as well as independent random variables, and relative varentropy with the finite-space
Chebyshev reverse-Pinsker KL bound.

## Main declarations

- `infoContent`, `infoContent_def`, `infoContent_apply`, `evarentropy`, `evarentropy_def`,
  `varentropy`, `varentropy_def`, `varentropy_eq_toReal_evarentropy`, `varentropy_nonneg`,
  `evarentropyRV`, `evarentropyRV_def`, `varentropyRV`, `varentropyRV_def`,
  `varentropyRV_eq_toReal_evarentropyRV`, `varentropyRV_nonneg`.
- `evarentropy_zero`, `varentropy_zero`, `evarentropy_dirac`, `varentropy_dirac`,
  `evarentropyRV_const`, `varentropyRV_const`, `evarentropy_uniformFintype`,
  `varentropy_uniformFintype`, `evarentropy_map_equiv`, `varentropy_map_equiv`,
  `evarentropy_map_equiv_discrete`, `varentropy_map_equiv_discrete`,
  `evarentropy_eq_evariance_log`, `varentropy_eq_variance_log`.
- `evarentropy_toMeasure_eq_half_lintegral_sub_sq`,
  `varentropy_toMeasure_eq_half_integral_sub_sq`,
  `evarentropy_toMeasure_eq_lintegral_log_pos_sq`,
  `varentropy_toMeasure_eq_integral_log_pos_sq`, `evarentropy_eq_half_lintegral_sub_sq`,
  `varentropy_eq_half_integral_sub_sq`, `evarentropy_eq_lintegral_log_pos_sq`,
  `varentropy_eq_integral_log_pos_sq`.
- `infoContent_prod_of_pos`, `evarentropy_prod_ne_top`, `varentropy_prod`,
  `evarentropy_prod_toMeasure_ne_top`, `varentropy_prod_toMeasure`, `evarentropy_pi_ne_top`,
  `varentropy_pi`, `evarentropy_pi_toMeasure_ne_top`, `varentropy_pi_toMeasure`,
  `varentropyRV_prod_of_indepFun`.
- `relVarentropy`, `relVarentropy_def`, `relVarentropy_nonneg`, `relVarentropy_self`,
  `relVarentropy_uniformFintype`, `kl_le_log_add_sqrt_relVarentropy`,
  `exists_bool_varentropy_zero_and_pos`.

## References

* Tyler Bell, Avinash Mudireddy, Ivan Johnson-Eversoll, Soura Dasgupta, Raghu Mudumbai, *Slaves
  to the Law of Large Numbers: An Asymptotic Equipartition Property for Perplexity in Generative
  Language Models*, arXiv:2405.13798 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Set

namespace InformationTheory

/-! ### 1. Information content and varentropy definitions and basic API -/

section DefinitionsAndBasicAPI

variable {X Y Ω : Type*}

/-- Discrete information content (surprisal) $-\log \mu(\{x\})$ of an atom $x \in X$ under a
measure $\mu$. -/
def infoContent [MeasurableSpace X] (μ : Measure X) (x : X) : ℝ :=
  -Real.log (μ.real {x})

/-- Definitional unfolding of `infoContent`. -/
lemma infoContent_def [MeasurableSpace X] (μ : Measure X) :
    infoContent μ = fun x ↦ -Real.log (μ.real {x}) := rfl

/-- Pointwise evaluation of `infoContent`. -/
@[simp, grind =] lemma infoContent_apply [MeasurableSpace X] (μ : Measure X) (x : X) :
    infoContent μ x = -Real.log (μ.real {x}) := rfl

/-- Extended nonnegative varentropy $\mathrm{eVar}_\mu(-\log \mu(\{x\})) \in [0, \infty]$ of a
measure $\mu$ on a measurable space $X$. -/
def evarentropy [MeasurableSpace X] (μ : Measure X) : ℝ≥0∞ :=
  eVar[infoContent μ; μ]

/-- Definitional unfolding of `evarentropy`. -/
lemma evarentropy_def [MeasurableSpace X] (μ : Measure X) :
    evarentropy μ = eVar[infoContent μ; μ] := rfl

/-- Real-valued varentropy $\mathrm{Var}_\mu(-\log \mu(\{x\})) \in [0, \infty)$ of a measure $\mu$
on a measurable space $X$ (set to `0` when infinite). -/
def varentropy [MeasurableSpace X] (μ : Measure X) : ℝ :=
  Var[infoContent μ; μ]

/-- Definitional unfolding of `varentropy`. -/
lemma varentropy_def [MeasurableSpace X] (μ : Measure X) :
    varentropy μ = Var[infoContent μ; μ] := rfl

/-- `varentropy μ` is `(evarentropy μ).toReal`. -/
lemma varentropy_eq_toReal_evarentropy [MeasurableSpace X] (μ : Measure X) :
    varentropy μ = (evarentropy μ).toReal := rfl

/-- Real-valued varentropy is nonnegative. -/
@[simp] theorem varentropy_nonneg [MeasurableSpace X] (μ : Measure X) :
    0 ≤ varentropy μ :=
  variance_nonneg _ _

/-- Extended varentropy $V_P(X) = V(X_\# P) \in [0, \infty]$ of a random variable $X : \Omega \to Y$
under a measure $P$ on $\Omega$. -/
def evarentropyRV [MeasurableSpace Ω] [MeasurableSpace Y] (X_rv : Ω → Y) (P : Measure Ω) :
    ℝ≥0∞ :=
  evarentropy (P.map X_rv)

/-- Definitional unfolding of `evarentropyRV`. -/
lemma evarentropyRV_def [MeasurableSpace Ω] [MeasurableSpace Y] (X_rv : Ω → Y) (P : Measure Ω) :
    evarentropyRV X_rv P = evarentropy (P.map X_rv) := rfl

/-- Real-valued varentropy $V_{P,\mathbb{R}}(X) = V_{\mathbb{R}}(X_\# P)$ of a random variable
$X : \Omega \to Y$ under a measure $P$ on $\Omega$. -/
def varentropyRV [MeasurableSpace Ω] [MeasurableSpace Y] (X_rv : Ω → Y) (P : Measure Ω) : ℝ :=
  varentropy (P.map X_rv)

/-- Definitional unfolding of `varentropyRV`. -/
lemma varentropyRV_def [MeasurableSpace Ω] [MeasurableSpace Y] (X_rv : Ω → Y) (P : Measure Ω) :
    varentropyRV X_rv P = varentropy (P.map X_rv) := rfl

/-- `varentropyRV X_rv P` is `(evarentropyRV X_rv P).toReal`. -/
lemma varentropyRV_eq_toReal_evarentropyRV [MeasurableSpace Ω] [MeasurableSpace Y]
    (X_rv : Ω → Y) (P : Measure Ω) :
    varentropyRV X_rv P = (evarentropyRV X_rv P).toReal := rfl

/-- Real-valued random-variable varentropy is nonnegative. -/
@[simp] theorem varentropyRV_nonneg [MeasurableSpace Ω] [MeasurableSpace Y]
    (X_rv : Ω → Y) (P : Measure Ω) : 0 ≤ varentropyRV X_rv P :=
  varentropy_nonneg _

/-- Extended varentropy of the zero measure vanishes. -/
@[simp, grind =] theorem evarentropy_zero [MeasurableSpace X] :
    evarentropy (0 : Measure X) = 0 := by
  simp [evarentropy_def]

/-- Real-valued varentropy of the zero measure vanishes. -/
@[simp, grind =] theorem varentropy_zero [MeasurableSpace X] :
    varentropy (0 : Measure X) = 0 := by
  simp [varentropy_def]

/-- Extended varentropy of a Dirac measure on a measurable singleton space vanishes. -/
@[simp, grind =] theorem evarentropy_dirac [MeasurableSpace X] [MeasurableSingletonClass X]
    (a : X) : evarentropy (Measure.dirac a) = 0 := by
  rw [evarentropy_def, evariance_eq_zero_iff aemeasurable_dirac]
  filter_upwards [ae_dirac_iff (MeasurableSet.singleton a) |>.2 rfl] with x hx
  have hconst : (Measure.dirac a)[infoContent (Measure.dirac a)] =
      infoContent (Measure.dirac a) a := by
    have hfun : infoContent (Measure.dirac a) =ᵐ[Measure.dirac a]
        fun _ ↦ infoContent (Measure.dirac a) a := by
      filter_upwards [ae_dirac_iff (MeasurableSet.singleton a) |>.2 rfl] with y hy
      simp [hy]
    rw [integral_congr_ae hfun, integral_const, probReal_univ, one_smul]
  rw [hconst, Set.mem_singleton_iff.mp hx]

/-- Real-valued varentropy of a Dirac measure on a measurable singleton space vanishes. -/
@[simp, grind =] theorem varentropy_dirac [MeasurableSpace X] [MeasurableSingletonClass X]
    (a : X) : varentropy (Measure.dirac a) = 0 := by
  rw [varentropy_eq_toReal_evarentropy, evarentropy_dirac, ENNReal.toReal_zero]

/-- Extended varentropy of a constant random variable under a probability measure vanishes. -/
@[simp] theorem evarentropyRV_const [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (c : Y) (P : Measure Ω) [IsProbabilityMeasure P] :
    evarentropyRV (fun _ : Ω ↦ c) P = 0 := by
  rw [evarentropyRV_def, Measure.map_const, measure_univ, one_smul, evarentropy_dirac]

/-- Real-valued varentropy of a constant random variable under a probability measure vanishes. -/
@[simp] theorem varentropyRV_const [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (c : Y) (P : Measure Ω) [IsProbabilityMeasure P] :
    varentropyRV (fun _ : Ω ↦ c) P = 0 := by
  rw [varentropyRV_eq_toReal_evarentropyRV, evarentropyRV_const, ENNReal.toReal_zero]

private lemma evariance_const_of_prob [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (c : ℝ) : eVar[fun _ ↦ c; μ] = 0 := by
  rw [evariance_eq_zero_iff aemeasurable_const]
  refine ae_of_all μ fun _ ↦ ?_
  rw [integral_const, probReal_univ, one_smul]

/-- Extended varentropy of the uniform distribution on a finite nonempty space vanishes. -/
@[simp] theorem evarentropy_uniformFintype [Fintype X] [Nonempty X] [MeasurableSpace X]
    [MeasurableSingletonClass X] :
    evarentropy (PMF.uniformFintype X).toMeasure = 0 := by
  rw [evarentropy_def]
  have hfun : infoContent (PMF.uniformFintype X).toMeasure =
      fun _ : X ↦ -Real.log ((Fintype.card X : ℝ)⁻¹) := by
    ext x
    rw [infoContent_apply, Measure.real,
      (PMF.uniformFintype X).toMeasure_apply_singleton x (measurableSet_singleton x),
      PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [hfun]
  exact evariance_const_of_prob _ _

/-- Real-valued varentropy of the uniform distribution on a finite nonempty space vanishes. -/
@[simp] theorem varentropy_uniformFintype [Fintype X] [Nonempty X] [MeasurableSpace X]
    [MeasurableSingletonClass X] :
    varentropy (PMF.uniformFintype X).toMeasure = 0 := by
  rw [varentropy_eq_toReal_evarentropy, evarentropy_uniformFintype, ENNReal.toReal_zero]

private lemma infoContent_map_equiv [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (e : X ≃ᵐ Y) (μ : Measure X) (x : X) :
    infoContent (μ.map e) (e x) = infoContent μ x := by
  have hpre : e ⁻¹' ({e x} : Set Y) = {x} := by ext z; simp
  rw [infoContent_apply, infoContent_apply, Measure.real, Measure.real,
    Measure.map_apply e.measurable (measurableSet_singleton (e x)), hpre]

/-- Extended varentropy is invariant under pushforward along a measurable equivalence. -/
theorem evarentropy_map_equiv [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (e : X ≃ᵐ Y) (μ : Measure X) :
    evarentropy (μ.map e) = evarentropy μ := by
  rw [evarentropy_def, evarentropy_def, evariance, evariance,
    lintegral_map_equiv, integral_map_equiv]
  simp only [infoContent_map_equiv e μ]

/-- Real-valued varentropy is invariant under pushforward along a measurable equivalence. -/
theorem varentropy_map_equiv [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (e : X ≃ᵐ Y) (μ : Measure X) :
    varentropy (μ.map e) = varentropy μ := by
  rw [varentropy_eq_toReal_evarentropy, evarentropy_map_equiv,
    ← varentropy_eq_toReal_evarentropy]

/-- Extended varentropy is invariant under pushforward along an equivalence on discrete spaces. -/
theorem evarentropy_map_equiv_discrete [MeasurableSpace X] [MeasurableSpace Y]
    [DiscreteMeasurableSpace X] [DiscreteMeasurableSpace Y] (e : X ≃ Y) (μ : Measure X) :
    evarentropy (μ.map e) = evarentropy μ :=
  evarentropy_map_equiv ⟨e, Measurable.of_discrete, Measurable.of_discrete⟩ μ

/-- Real-valued varentropy is invariant under pushforward along an equivalence on discrete
spaces. -/
theorem varentropy_map_equiv_discrete [MeasurableSpace X] [MeasurableSpace Y]
    [DiscreteMeasurableSpace X] [DiscreteMeasurableSpace Y] (e : X ≃ Y) (μ : Measure X) :
    varentropy (μ.map e) = varentropy μ :=
  varentropy_map_equiv ⟨e, Measurable.of_discrete, Measurable.of_discrete⟩ μ

/-- Extended varentropy equals the `evariance` of `fun x ↦ Real.log (μ.real {x})`. -/
theorem evarentropy_eq_evariance_log [MeasurableSpace X] (μ : Measure X) :
    evarentropy μ = eVar[fun x ↦ Real.log (μ.real {x}); μ] := by
  rw [evarentropy_def]
  have h : infoContent μ = fun x ↦ (-1 : ℝ) * Real.log (μ.real {x}) := by
    ext x; simp [infoContent_apply]
  rw [h, evariance_mul]
  simp

/-- Real-valued varentropy equals the `variance` of `fun x ↦ Real.log (μ.real {x})`. -/
theorem varentropy_eq_variance_log [MeasurableSpace X] (μ : Measure X) :
    varentropy μ = Var[fun x ↦ Real.log (μ.real {x}); μ] := by
  rw [varentropy_eq_toReal_evarentropy, evarentropy_eq_evariance_log, variance]

end DefinitionsAndBasicAPI

/-! ### 2. Independent-copy and positive-part log-ratio formulas -/

section TwoCopyFormulas

variable {X : Type*}

private lemma ae_pos_measureReal_singleton_of_pmf [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (p : PMF X) :
    ∀ᵐ x ∂p.toMeasure, 0 < p.toMeasure.real {x} := by
  have hsupp : ∀ᵐ x ∂p.toMeasure, x ∈ p.support := by
    rw [ae_iff, p.toMeasure_apply_eq_zero_iff MeasurableSet.of_discrete]
    exact (disjoint_compl_right : Disjoint p.support p.supportᶜ)
  filter_upwards [hsupp] with x hx
  rw [Measure.real, p.toMeasure_apply_singleton x (measurableSet_singleton x)]
  exact ENNReal.toReal_pos ((p.mem_support_iff x).1 hx) (p.apply_ne_top x)

private lemma ae_pos_measureReal_singleton_of_countable [Countable X] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] :
    ∀ᵐ x ∂μ, 0 < μ.real {x} := by
  rw [ae_iff]
  have hsub : {x : X | ¬ (0 < μ.real {x})} = ⋃ x ∈ {x : X | μ {x} = 0}, ({x} : Set X) := by
    ext x
    simp only [Set.mem_ofPred_eq, not_lt, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop,
      exists_eq_right']
    rw [← measureReal_eq_zero_iff (measure_ne_top μ {x}), le_antisymm_iff,
      and_iff_left measureReal_nonneg]
  rw [hsub]
  exact (measure_biUnion_null_iff (Set.to_countable _)).2 fun _ hx ↦ hx

private lemma variance_eq_half_integral_sub_sq_aux [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f) (hfin : eVar[f; μ] ≠ ⊤) :
    Var[f; μ] = (1 / 2 : ℝ) * ∫ z, (f z.1 - f z.2) ^ 2 ∂(μ.prod μ) ∧
      Integrable (fun z : X × X ↦ (f z.1 - f z.2) ^ 2) (μ.prod μ) := by
  have hLp : MemLp f 2 μ :=
    (evariance_lt_top_iff_memLp hf.aestronglyMeasurable).1 (lt_top_iff_ne_top.2 hfin)
  have hf_int : Integrable f μ := hLp.integrable one_le_two
  set m : ℝ := μ[f]
  set g : X → ℝ := fun x ↦ f x - m
  have hg_Lp : MemLp g 2 μ := hLp.sub (memLp_const m)
  have hg_int : Integrable g μ := hf_int.sub (integrable_const m)
  have hg_mean : ∫ x, g x ∂μ = 0 := by
    rw [integral_sub hf_int (integrable_const m), integral_const, probReal_univ, one_smul, sub_self]
  have hg_sq : ∫ x, g x ^ 2 ∂μ = Var[f; μ] := (variance_eq_integral hf.aemeasurable).symm
  have h1_int : Integrable (fun z : X × X ↦ g z.1 ^ 2) (μ.prod μ) :=
    (hg_Lp.comp_measurePreserving measurePreserving_fst).integrable_sq
  have h2_int : Integrable (fun z : X × X ↦ g z.2 ^ 2) (μ.prod μ) :=
    (hg_Lp.comp_measurePreserving measurePreserving_snd).integrable_sq
  have h12_int : Integrable (fun z : X × X ↦ 2 * (g z.1 * g z.2)) (μ.prod μ) :=
    (hg_int.smul_prod hg_int).const_mul 2
  have hdiff_eq : (fun z : X × X ↦ (f z.1 - f z.2) ^ 2) =
      fun z ↦ g z.1 ^ 2 + g z.2 ^ 2 - 2 * (g z.1 * g z.2) := by
    ext z; dsimp only [g]; ring
  have h_int : Integrable (fun z : X × X ↦ (f z.1 - f z.2) ^ 2) (μ.prod μ) := by
    rw [hdiff_eq]; exact (h1_int.add h2_int).sub h12_int
  have h_i1 : ∫ z : X × X, g z.1 ^ 2 ∂(μ.prod μ) = Var[f; μ] := by
    rw [integral_fun_fst (fun x ↦ g x ^ 2), probReal_univ, one_smul, hg_sq]
  have h_i2 : ∫ z : X × X, g z.2 ^ 2 ∂(μ.prod μ) = Var[f; μ] := by
    rw [integral_fun_snd (fun x ↦ g x ^ 2), probReal_univ, one_smul, hg_sq]
  have h_i12 : ∫ z : X × X, 2 * (g z.1 * g z.2) ∂(μ.prod μ) = 0 := by
    rw [integral_const_mul, integral_prod_mul, hg_mean, mul_zero, mul_zero]
  have hadd_int : Integrable (fun z : X × X ↦ g z.1 ^ 2 + g z.2 ^ 2) (μ.prod μ) :=
    h1_int.add h2_int
  have h_eq : ∫ z : X × X, (f z.1 - f z.2) ^ 2 ∂(μ.prod μ) = 2 * Var[f; μ] := by
    rw [hdiff_eq, integral_sub hadd_int h12_int, integral_add h1_int h2_int,
      h_i1, h_i2, h_i12, sub_zero, two_mul]
  exact ⟨by linarith, h_int⟩

private lemma evariance_eq_half_lintegral_sub_sq [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f) :
    eVar[f; μ] = (1 / 2 : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal ((f z.1 - f z.2) ^ 2) ∂(μ.prod μ) := by
  by_cases hfin : eVar[f; μ] = ⊤
  · rw [hfin]
    have hnot_Lp : ¬ MemLp f 2 μ := fun hLp ↦ (hfin ▸ evariance_ne_top hLp) rfl
    have hinner_top : ∀ x : X, ∫⁻ y, ENNReal.ofReal ((f x - f y) ^ 2) ∂μ = ⊤ := fun x ↦ by
      by_contra hne
      have hm : AEStronglyMeasurable (fun y ↦ f x - f y) μ :=
        (measurable_const.sub hf).aestronglyMeasurable
      have hsub_Lp : MemLp (fun y ↦ f x - f y) 2 μ := by
        rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm]
        simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, ← eNorm_pow,
          Real.eNorm_of_nonneg (sq_nonneg _)]
        exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hne
      have hf_eq : f = (fun _ ↦ f x) - (fun y ↦ f x - f y) := by ext y; simp
      exact hnot_Lp (hf_eq ▸ (memLp_const (f x)).sub hsub_Lp)
    have hmeas : Measurable fun z : X × X ↦ ENNReal.ofReal ((f z.1 - f z.2) ^ 2) :=
      ((hf.comp measurable_fst).sub (hf.comp measurable_snd)).pow_const 2 |>.ennreal_ofReal
    rw [lintegral_prod _ hmeas.aemeasurable]
    simp_rw [hinner_top]
    simp
  · obtain ⟨hvar, h_int⟩ := variance_eq_half_integral_sub_sq_aux μ hf hfin
    have hLp : MemLp f 2 μ :=
      (evariance_lt_top_iff_memLp hf.aestronglyMeasurable).1 (lt_top_iff_ne_top.2 hfin)
    rw [← ofReal_variance hLp, hvar, ← ofReal_integral_eq_lintegral_ofReal h_int
      (ae_of_all _ fun _ ↦ sq_nonneg _), ENNReal.ofReal_mul (by norm_num),
      one_div, ENNReal.ofReal_inv_of_pos zero_lt_two]
    norm_num

private lemma evariance_eq_lintegral_max_sub_sq [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f) :
    eVar[f; μ] = ∫⁻ z, ENNReal.ofReal ((max (f z.1 - f z.2) 0) ^ 2) ∂(μ.prod μ) := by
  have hpt : ∀ z : X × X, ENNReal.ofReal ((f z.1 - f z.2) ^ 2) =
      ENNReal.ofReal ((max (f z.1 - f z.2) 0) ^ 2) +
        ENNReal.ofReal ((max (f z.2 - f z.1) 0) ^ 2) := fun z ↦ by
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    congr 1
    rcases le_total (f z.1) (f z.2) with h | h
    · rw [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]; ring
    · rw [max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h)]; ring
  have hm1 : Measurable fun z : X × X ↦ ENNReal.ofReal ((max (f z.1 - f z.2) 0) ^ 2) :=
    (((hf.comp measurable_fst).sub (hf.comp measurable_snd)).max measurable_const).pow_const 2
      |>.ennreal_ofReal
  have hswap : ∫⁻ z, ENNReal.ofReal ((max (f z.2 - f z.1) 0) ^ 2) ∂(μ.prod μ) =
      ∫⁻ z, ENNReal.ofReal ((max (f z.1 - f z.2) 0) ^ 2) ∂(μ.prod μ) := by
    have := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).lintegral_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding
      (fun z : X × X ↦ ENNReal.ofReal ((max (f z.1 - f z.2) 0) ^ 2))
    simpa [Function.comp_def] using this
  rw [evariance_eq_half_lintegral_sub_sq μ hf]
  simp_rw [hpt]
  rw [lintegral_add_left hm1, hswap, ← two_mul, ← mul_assoc, one_div,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

private lemma variance_eq_integral_max_sub_sq [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f) (hfin : eVar[f; μ] ≠ ⊤) :
    Var[f; μ] = ∫ z, (max (f z.1 - f z.2) 0) ^ 2 ∂(μ.prod μ) := by
  obtain ⟨_, h_int⟩ := variance_eq_half_integral_sub_sq_aux μ hf hfin
  have hm1 : Measurable fun z : X × X ↦ (max (f z.1 - f z.2) 0) ^ 2 :=
    (((hf.comp measurable_fst).sub (hf.comp measurable_snd)).max measurable_const).pow_const 2
  have hle : ∀ z : X × X, ‖(max (f z.1 - f z.2) 0) ^ 2‖ ≤ ‖(f z.1 - f z.2) ^ 2‖ := fun z ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    rcases le_total (f z.1) (f z.2) with h | h
    · simp [max_eq_right (sub_nonpos.2 h), sq_nonneg]
    · rw [max_eq_left (sub_nonneg.2 h)]
  have hmax_int : Integrable (fun z : X × X ↦ (max (f z.1 - f z.2) 0) ^ 2) (μ.prod μ) :=
    h_int.mono hm1.aestronglyMeasurable (ae_of_all _ hle)
  have hLp : MemLp f 2 μ :=
    (evariance_lt_top_iff_memLp hf.aestronglyMeasurable).1 (lt_top_iff_ne_top.2 hfin)
  have hofReal : ENNReal.ofReal Var[f; μ] =
      ENNReal.ofReal (∫ z, (max (f z.1 - f z.2) 0) ^ 2 ∂(μ.prod μ)) := by
    rw [ofReal_variance hLp, evariance_eq_lintegral_max_sub_sq μ hf,
      ← ofReal_integral_eq_lintegral_ofReal hmax_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact (ENNReal.ofReal_eq_ofReal_iff (variance_nonneg _ _)
    (integral_nonneg fun _ ↦ sq_nonneg _)).1 hofReal

private lemma ae_prod_pos_measureReal [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, 0 < μ.real {x}) :
    ∀ᵐ z ∂(μ.prod μ), 0 < μ.real {z.1} ∧ 0 < μ.real {z.2} := by
  have h1 : ∀ᵐ z : X × X ∂(μ.prod μ), 0 < μ.real {z.1} :=
    measurePreserving_fst.quasiMeasurePreserving.ae hμ
  have h2 : ∀ᵐ z : X × X ∂(μ.prod μ), 0 < μ.real {z.2} :=
    measurePreserving_snd.quasiMeasurePreserving.ae hμ
  exact h1.and h2

private lemma evarentropy_eq_half_lintegral_sub_sq_of_discrete [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    evarentropy μ = (1 / 2 : ℝ≥0∞) *
      ∫⁻ z, ENNReal.ofReal ((Real.log (μ.real {z.1}) - Real.log (μ.real {z.2})) ^ 2)
        ∂(μ.prod μ) := by
  rw [evarentropy_eq_evariance_log]
  exact evariance_eq_half_lintegral_sub_sq μ Measurable.of_discrete

private lemma varentropy_eq_half_integral_sub_sq_of_discrete [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hfin : evarentropy μ ≠ ⊤) :
    varentropy μ = (1 / 2 : ℝ) *
      ∫ z, (Real.log (μ.real {z.1}) - Real.log (μ.real {z.2})) ^ 2 ∂(μ.prod μ) := by
  rw [varentropy_eq_variance_log]
  rw [evarentropy_eq_evariance_log] at hfin
  exact (variance_eq_half_integral_sub_sq_aux μ Measurable.of_discrete hfin).1

private lemma evarentropy_eq_lintegral_log_pos_sq_of_ae [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 < μ.real {x}) :
    evarentropy μ =
      ∫⁻ z, ENNReal.ofReal ((max (Real.log (μ.real {z.1} / μ.real {z.2})) 0) ^ 2)
        ∂(μ.prod μ) := by
  rw [evarentropy_eq_evariance_log, evariance_eq_lintegral_max_sub_sq μ Measurable.of_discrete]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_prod_pos_measureReal μ hμ] with z hz
  rw [Real.log_div hz.1.ne' hz.2.ne']

private lemma varentropy_eq_integral_log_pos_sq_of_ae [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 < μ.real {x}) (hfin : evarentropy μ ≠ ⊤) :
    varentropy μ =
      ∫ z, (max (Real.log (μ.real {z.1} / μ.real {z.2})) 0) ^ 2 ∂(μ.prod μ) := by
  rw [varentropy_eq_variance_log]
  rw [evarentropy_eq_evariance_log] at hfin
  rw [variance_eq_integral_max_sub_sq μ Measurable.of_discrete hfin]
  refine integral_congr_ae ?_
  filter_upwards [ae_prod_pos_measureReal μ hμ] with z hz
  rw [Real.log_div hz.1.ne' hz.2.ne']

/-- **Two-copy formula for extended varentropy of a `PMF`** on any discrete measurable space:
$\mathrm{eVar}(p) = \tfrac{1}{2} \iint (\log p(x) - \log p(y))^2\, d(p \otimes p)$. -/
theorem evarentropy_toMeasure_eq_half_lintegral_sub_sq [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (p : PMF X) :
    evarentropy p.toMeasure = (1 / 2 : ℝ≥0∞) *
      ∫⁻ z, ENNReal.ofReal
        ((Real.log (p.toMeasure.real {z.1}) - Real.log (p.toMeasure.real {z.2})) ^ 2)
        ∂(p.toMeasure.prod p.toMeasure) :=
  evarentropy_eq_half_lintegral_sub_sq_of_discrete p.toMeasure

/-- **Two-copy formula for real-valued varentropy of a `PMF`** with finite varentropy. -/
theorem varentropy_toMeasure_eq_half_integral_sub_sq [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (p : PMF X) (hfin : evarentropy p.toMeasure ≠ ⊤) :
    varentropy p.toMeasure = (1 / 2 : ℝ) *
      ∫ z, (Real.log (p.toMeasure.real {z.1}) - Real.log (p.toMeasure.real {z.2})) ^ 2
        ∂(p.toMeasure.prod p.toMeasure) :=
  varentropy_eq_half_integral_sub_sq_of_discrete p.toMeasure hfin

/-- **Positive-part two-copy formula for extended varentropy of a `PMF`**:
$\mathrm{eVar}(p) = \iint \max(\log(p(x)/p(y)), 0)^2\, d(p \otimes p)$. -/
theorem evarentropy_toMeasure_eq_lintegral_log_pos_sq [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (p : PMF X) :
    evarentropy p.toMeasure =
      ∫⁻ z, ENNReal.ofReal
        ((max (Real.log (p.toMeasure.real {z.1} / p.toMeasure.real {z.2})) 0) ^ 2)
        ∂(p.toMeasure.prod p.toMeasure) :=
  evarentropy_eq_lintegral_log_pos_sq_of_ae p.toMeasure (ae_pos_measureReal_singleton_of_pmf p)

/-- **Positive-part two-copy formula for real-valued varentropy of a `PMF`** with finite
varentropy. -/
theorem varentropy_toMeasure_eq_integral_log_pos_sq [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (p : PMF X) (hfin : evarentropy p.toMeasure ≠ ⊤) :
    varentropy p.toMeasure =
      ∫ z, (max (Real.log (p.toMeasure.real {z.1} / p.toMeasure.real {z.2})) 0) ^ 2
        ∂(p.toMeasure.prod p.toMeasure) :=
  varentropy_eq_integral_log_pos_sq_of_ae p.toMeasure (ae_pos_measureReal_singleton_of_pmf p) hfin

/-- **Two-copy formula for extended varentropy** of any probability measure on a discrete
measurable space. -/
theorem evarentropy_eq_half_lintegral_sub_sq [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    evarentropy μ = (1 / 2 : ℝ≥0∞) *
      ∫⁻ z, ENNReal.ofReal ((Real.log (μ.real {z.1}) - Real.log (μ.real {z.2})) ^ 2)
        ∂(μ.prod μ) :=
  evarentropy_eq_half_lintegral_sub_sq_of_discrete μ

/-- **Two-copy formula for real-valued varentropy** of a finite-varentropy probability measure on a
discrete measurable space. -/
theorem varentropy_eq_half_integral_sub_sq [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hfin : evarentropy μ ≠ ⊤) :
    varentropy μ = (1 / 2 : ℝ) *
      ∫ z, (Real.log (μ.real {z.1}) - Real.log (μ.real {z.2})) ^ 2 ∂(μ.prod μ) :=
  varentropy_eq_half_integral_sub_sq_of_discrete μ hfin

/-- **Positive-part two-copy formula for extended varentropy** of any probability measure on a
countable discrete measurable space. -/
theorem evarentropy_eq_lintegral_log_pos_sq [Countable X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    evarentropy μ =
      ∫⁻ z, ENNReal.ofReal ((max (Real.log (μ.real {z.1} / μ.real {z.2})) 0) ^ 2)
        ∂(μ.prod μ) :=
  evarentropy_eq_lintegral_log_pos_sq_of_ae μ (ae_pos_measureReal_singleton_of_countable μ)

/-- **Positive-part two-copy formula for real-valued varentropy** of a finite-varentropy
probability measure on a countable discrete measurable space. -/
theorem varentropy_eq_integral_log_pos_sq [Countable X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hfin : evarentropy μ ≠ ⊤) :
    varentropy μ =
      ∫ z, (max (Real.log (μ.real {z.1} / μ.real {z.2})) 0) ^ 2 ∂(μ.prod μ) :=
  varentropy_eq_integral_log_pos_sq_of_ae μ (ae_pos_measureReal_singleton_of_countable μ) hfin

end TwoCopyFormulas

/-! ### 3. Tensorization of information content and varentropy -/

section Tensorization

variable {X Y : Type*}

/-- On a product measure `μ.prod ν`, information content splits additively at every positive-mass
pair `(x, y)`. -/
theorem infoContent_prod_of_pos [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure ν] {x : X} {y : Y}
    (hx : 0 < μ.real {x}) (hy : 0 < ν.real {y}) :
    infoContent (μ.prod ν) (x, y) = infoContent μ x + infoContent ν y := by
  have hprod : (μ.prod ν).real {(x, y)} = μ.real {x} * ν.real {y} := by
    rw [Measure.real, Measure.real, Measure.real, ← Set.singleton_prod_singleton,
      Measure.prod_prod, ENNReal.toReal_mul]
  rw [infoContent_apply, infoContent_apply, infoContent_apply, hprod,
    Real.log_mul hx.ne' hy.ne', neg_add]

private lemma evarentropy_prod_ne_top_of_ae [MeasurableSpace X] [MeasurableSpace Y]
    [DiscreteMeasurableSpace X] [DiscreteMeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_ae : ∀ᵐ x ∂μ, 0 < μ.real {x}) (hν_ae : ∀ᵐ y ∂ν, 0 < ν.real {y})
    (hμ : evarentropy μ ≠ ⊤) (hν : evarentropy ν ≠ ⊤) :
    evarentropy (μ.prod ν) ≠ ⊤ := by
  have hμ_Lp : MemLp (infoContent μ) 2 μ :=
    (evariance_lt_top_iff_memLp (Measurable.of_discrete (α := X)).aestronglyMeasurable).1
      (lt_top_iff_ne_top.2 hμ)
  have hν_Lp : MemLp (infoContent ν) 2 ν :=
    (evariance_lt_top_iff_memLp (Measurable.of_discrete (α := Y)).aestronglyMeasurable).1
      (lt_top_iff_ne_top.2 hν)
  have hsum_Lp : MemLp (fun z : X × Y ↦ infoContent μ z.1 + infoContent ν z.2) 2 (μ.prod ν) :=
    (hμ_Lp.comp_measurePreserving measurePreserving_fst).add
      (hν_Lp.comp_measurePreserving measurePreserving_snd)
  have hae : infoContent (μ.prod ν) =ᵐ[μ.prod ν]
      fun z ↦ infoContent μ z.1 + infoContent ν z.2 := by
    have h1 := measurePreserving_fst (μ := μ) (ν := ν) |>.quasiMeasurePreserving.ae hμ_ae
    have h2 := measurePreserving_snd (μ := μ) (ν := ν) |>.quasiMeasurePreserving.ae hν_ae
    filter_upwards [h1, h2] with z hz1 hz2
    exact infoContent_prod_of_pos μ ν hz1 hz2
  exact evariance_ne_top (hsum_Lp.ae_eq hae.symm)

private lemma varentropy_prod_of_ae [MeasurableSpace X] [MeasurableSpace Y]
    [DiscreteMeasurableSpace X] [DiscreteMeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_ae : ∀ᵐ x ∂μ, 0 < μ.real {x}) (hν_ae : ∀ᵐ y ∂ν, 0 < ν.real {y})
    (hμ : evarentropy μ ≠ ⊤) (hν : evarentropy ν ≠ ⊤) :
    varentropy (μ.prod ν) = varentropy μ + varentropy ν := by
  have hμ_Lp : MemLp (infoContent μ) 2 μ :=
    (evariance_lt_top_iff_memLp (Measurable.of_discrete (α := X)).aestronglyMeasurable).1
      (lt_top_iff_ne_top.2 hμ)
  have hν_Lp : MemLp (infoContent ν) 2 ν :=
    (evariance_lt_top_iff_memLp (Measurable.of_discrete (α := Y)).aestronglyMeasurable).1
      (lt_top_iff_ne_top.2 hν)
  have hae : infoContent (μ.prod ν) =ᵐ[μ.prod ν]
      fun z ↦ infoContent μ z.1 + infoContent ν z.2 := by
    have h1 := measurePreserving_fst (μ := μ) (ν := ν) |>.quasiMeasurePreserving.ae hμ_ae
    have h2 := measurePreserving_snd (μ := μ) (ν := ν) |>.quasiMeasurePreserving.ae hν_ae
    filter_upwards [h1, h2] with z hz1 hz2
    exact infoContent_prod_of_pos μ ν hz1 hz2
  rw [varentropy_def, variance_congr hae, variance_add_prod hμ_Lp hν_Lp]
  rfl

/-- Product of two countable discrete probability measures with finite varentropy has finite
varentropy. -/
theorem evarentropy_prod_ne_top [Countable X] [Countable Y] [MeasurableSpace X]
    [MeasurableSpace Y] [DiscreteMeasurableSpace X] [DiscreteMeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : evarentropy μ ≠ ⊤) (hν : evarentropy ν ≠ ⊤) :
    evarentropy (μ.prod ν) ≠ ⊤ :=
  evarentropy_prod_ne_top_of_ae (ae_pos_measureReal_singleton_of_countable μ)
    (ae_pos_measureReal_singleton_of_countable ν) hμ hν

/-- **Tensorization of varentropy on a binary product** of countable discrete probability measures:
$V(\mu \otimes \nu) = V(\mu) + V(\nu)$. -/
theorem varentropy_prod [Countable X] [Countable Y] [MeasurableSpace X] [MeasurableSpace Y]
    [DiscreteMeasurableSpace X] [DiscreteMeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : evarentropy μ ≠ ⊤) (hν : evarentropy ν ≠ ⊤) :
    varentropy (μ.prod ν) = varentropy μ + varentropy ν :=
  varentropy_prod_of_ae (ae_pos_measureReal_singleton_of_countable μ)
    (ae_pos_measureReal_singleton_of_countable ν) hμ hν

/-- Product of two `PMF` measures with finite varentropy has finite varentropy (without
countability assumptions on the ambient types). -/
theorem evarentropy_prod_toMeasure_ne_top [MeasurableSpace X] [MeasurableSpace Y]
    [DiscreteMeasurableSpace X] [DiscreteMeasurableSpace Y] (p : PMF X) (q : PMF Y)
    (hp : evarentropy p.toMeasure ≠ ⊤) (hq : evarentropy q.toMeasure ≠ ⊤) :
    evarentropy (p.toMeasure.prod q.toMeasure) ≠ ⊤ :=
  evarentropy_prod_ne_top_of_ae (ae_pos_measureReal_singleton_of_pmf p)
    (ae_pos_measureReal_singleton_of_pmf q) hp hq

/-- **Tensorization of varentropy on a binary product of `PMF` measures**:
$V(p \otimes q) = V(p) + V(q)$. -/
theorem varentropy_prod_toMeasure [MeasurableSpace X] [MeasurableSpace Y]
    [DiscreteMeasurableSpace X] [DiscreteMeasurableSpace Y] (p : PMF X) (q : PMF Y)
    (hp : evarentropy p.toMeasure ≠ ⊤) (hq : evarentropy q.toMeasure ≠ ⊤) :
    varentropy (p.toMeasure.prod q.toMeasure) = varentropy p.toMeasure + varentropy q.toMeasure :=
  varentropy_prod_of_ae (ae_pos_measureReal_singleton_of_pmf p)
    (ae_pos_measureReal_singleton_of_pmf q) hp hq

private lemma infoContent_pi_of_pos {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsFiniteMeasure (μ i)]
    {x : ∀ i, X i} (hx : ∀ i, 0 < (μ i).real {x i}) :
    infoContent (Measure.pi μ) x = ∑ i, infoContent (μ i) (x i) := by
  have hpi : (Measure.pi μ).real {x} = ∏ i, (μ i).real {x i} := by
    rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
    rfl
  rw [infoContent_apply, hpi, Real.log_prod (fun i _ ↦ (hx i).ne'), ← Finset.sum_neg_distrib]
  rfl

private lemma evarentropy_pi_ne_top_of_ae {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, DiscreteMeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ_ae : ∀ i, ∀ᵐ x ∂(μ i), 0 < (μ i).real {x})
    (hμ : ∀ i, evarentropy (μ i) ≠ ⊤) :
    evarentropy (Measure.pi μ) ≠ ⊤ := by
  have hLp : ∀ i, MemLp (infoContent (μ i)) 2 (μ i) := fun i ↦
    (evariance_lt_top_iff_memLp (Measurable.of_discrete (α := X i)).aestronglyMeasurable).1
      (lt_top_iff_ne_top.2 (hμ i))
  have hsum_Lp : MemLp (fun x : ∀ i, X i ↦ ∑ i, infoContent (μ i) (x i)) 2 (Measure.pi μ) := by
    have hcomp : ∀ i ∈ Finset.univ,
        MemLp (fun x : ∀ j, X j ↦ infoContent (μ i) (x i)) 2 (Measure.pi μ) := fun i _ ↦
      (hLp i).comp_measurePreserving (measurePreserving_eval μ i)
    simpa only [Finset.sum_fn] using memLp_finsetSum Finset.univ hcomp
  have hae : infoContent (Measure.pi μ) =ᵐ[Measure.pi μ]
      fun x ↦ ∑ i, infoContent (μ i) (x i) := by
    have hcoord : ∀ i, ∀ᵐ x : ∀ j, X j ∂(Measure.pi μ), 0 < (μ i).real {x i} := fun i ↦
      (measurePreserving_eval μ i).quasiMeasurePreserving.ae (hμ_ae i)
    filter_upwards [ae_all_iff.2 hcoord] with x hx
    exact infoContent_pi_of_pos μ hx
  exact evariance_ne_top (hsum_Lp.ae_eq hae.symm)

private lemma varentropy_pi_of_ae {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, DiscreteMeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ_ae : ∀ i, ∀ᵐ x ∂(μ i), 0 < (μ i).real {x})
    (hμ : ∀ i, evarentropy (μ i) ≠ ⊤) :
    varentropy (Measure.pi μ) = ∑ i, varentropy (μ i) := by
  have hLp : ∀ i, MemLp (infoContent (μ i)) 2 (μ i) := fun i ↦
    (evariance_lt_top_iff_memLp (Measurable.of_discrete (α := X i)).aestronglyMeasurable).1
      (lt_top_iff_ne_top.2 (hμ i))
  have hae : infoContent (Measure.pi μ) =ᵐ[Measure.pi μ]
      ∑ i, fun x : ∀ j, X j ↦ infoContent (μ i) (x i) := by
    have hcoord : ∀ i, ∀ᵐ x : ∀ j, X j ∂(Measure.pi μ), 0 < (μ i).real {x i} := fun i ↦
      (measurePreserving_eval μ i).quasiMeasurePreserving.ae (hμ_ae i)
    filter_upwards [ae_all_iff.2 hcoord] with x hx
    simpa [Finset.sum_apply] using infoContent_pi_of_pos μ hx
  rw [varentropy_def, variance_congr hae, variance_sum_pi hLp]
  rfl

/-- Finite indexed product of countable discrete probability measures with finite varentropies has
finite varentropy. -/
theorem evarentropy_pi_ne_top {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, Countable (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, DiscreteMeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, evarentropy (μ i) ≠ ⊤) :
    evarentropy (Measure.pi μ) ≠ ⊤ :=
  evarentropy_pi_ne_top_of_ae μ (fun i ↦ ae_pos_measureReal_singleton_of_countable (μ i)) hμ

/-- **Tensorization of varentropy on a finite indexed product** of countable discrete probability
measures: $V(\bigotimes_{i \in \iota} \mu_i) = \sum_{i \in \iota} V(\mu_i)$. -/
theorem varentropy_pi {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, Countable (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, DiscreteMeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, evarentropy (μ i) ≠ ⊤) :
    varentropy (Measure.pi μ) = ∑ i, varentropy (μ i) :=
  varentropy_pi_of_ae μ (fun i ↦ ae_pos_measureReal_singleton_of_countable (μ i)) hμ

/-- Finite indexed product of `PMF` measures with finite varentropies has finite varentropy. -/
theorem evarentropy_pi_toMeasure_ne_top {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, DiscreteMeasurableSpace (X i)] (p : ∀ i, PMF (X i))
    (hp : ∀ i, evarentropy (p i).toMeasure ≠ ⊤) :
    evarentropy (Measure.pi fun i ↦ (p i).toMeasure) ≠ ⊤ :=
  evarentropy_pi_ne_top_of_ae (fun i ↦ (p i).toMeasure)
    (fun i ↦ ae_pos_measureReal_singleton_of_pmf (p i)) hp

/-- **Tensorization of varentropy on a finite indexed product of `PMF` measures**:
$V(\bigotimes_{i \in \iota} p_i) = \sum_{i \in \iota} V(p_i)$. -/
theorem varentropy_pi_toMeasure {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, DiscreteMeasurableSpace (X i)] (p : ∀ i, PMF (X i))
    (hp : ∀ i, evarentropy (p i).toMeasure ≠ ⊤) :
    varentropy (Measure.pi fun i ↦ (p i).toMeasure) = ∑ i, varentropy (p i).toMeasure :=
  varentropy_pi_of_ae (fun i ↦ (p i).toMeasure)
    (fun i ↦ ae_pos_measureReal_singleton_of_pmf (p i)) hp

/-- **Additivity of varentropy for independent discrete random variables**: if $X$ and $Y$ are
independent under $P$ and each has finite varentropy, then $V_P(X, Y) = V_P(X) + V_P(Y)$. -/
theorem varentropyRV_prod_of_indepFun {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [Countable α] [Countable β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X_rv : Ω → α} {Y_rv : Ω → β} (hX : AEMeasurable X_rv P) (hY : AEMeasurable Y_rv P)
    (hXY : X_rv ⟂ᵢ[P] Y_rv) (hX_fin : evarentropyRV X_rv P ≠ ⊤)
    (hY_fin : evarentropyRV Y_rv P ≠ ⊤) :
    varentropyRV (fun ω ↦ (X_rv ω, Y_rv ω)) P = varentropyRV X_rv P + varentropyRV Y_rv P := by
  have _ : IsProbabilityMeasure (P.map X_rv) :=
    (Measure.isProbabilityMeasure_map_iff hX).2 inferInstance
  have _ : IsProbabilityMeasure (P.map Y_rv) :=
    (Measure.isProbabilityMeasure_map_iff hY).2 inferInstance
  rw [varentropyRV_def, varentropyRV_def, varentropyRV_def,
    hXY.map_prod_eq_prod_map_map hX hY]
  exact varentropy_prod (P.map X_rv) (P.map Y_rv) hX_fin hY_fin

end Tensorization

/-! ### 4. Relative varentropy and Salez Chebyshev reverse-Pinsker bound -/

section RelativeVarentropy

variable {X : Type*}

/-- Relative varentropy $\mathrm{Var}_\mu(\log(\mu(\{x\}) / \pi(\{x\})))$ of $\mu$ with respect
to $\pi$. -/
def relVarentropy [MeasurableSpace X] (μ π : Measure X) : ℝ :=
  Var[fun x ↦ Real.log (μ.real {x} / π.real {x}); μ]

/-- Definitional unfolding of `relVarentropy`. -/
lemma relVarentropy_def [MeasurableSpace X] (μ π : Measure X) :
    relVarentropy μ π = Var[fun x ↦ Real.log (μ.real {x} / π.real {x}); μ] := rfl

/-- Relative varentropy is nonnegative. -/
@[simp] theorem relVarentropy_nonneg [MeasurableSpace X] (μ π : Measure X) :
    0 ≤ relVarentropy μ π :=
  variance_nonneg _ _

/-- Relative varentropy of a probability measure on a countable measurable space with respect to
itself vanishes. -/
@[simp] theorem relVarentropy_self [Countable X] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] : relVarentropy μ μ = 0 := by
  rw [relVarentropy_def]
  have hae : (fun x ↦ Real.log (μ.real {x} / μ.real {x})) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
    filter_upwards [ae_pos_measureReal_singleton_of_countable μ] with x hx
    rw [div_self hx.ne', Real.log_one]
  have h0 : (fun _ : X ↦ (0 : ℝ)) = 0 := rfl
  rw [variance_congr hae, h0, variance_zero]

/-- Relative varentropy with respect to the uniform distribution on a finite nonempty discrete space
coincides with varentropy. -/
theorem relVarentropy_uniformFintype [Fintype X] [Nonempty X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    relVarentropy μ (PMF.uniformFintype X).toMeasure = varentropy μ := by
  rw [relVarentropy_def, varentropy_eq_variance_log]
  have hae : (fun x ↦ Real.log (μ.real {x} / (PMF.uniformFintype X).toMeasure.real {x})) =ᵐ[μ]
      fun x ↦ Real.log (μ.real {x}) + Real.log (Fintype.card X) := by
    filter_upwards [ae_pos_measureReal_singleton_of_countable μ] with x hx
    have hu : (PMF.uniformFintype X).toMeasure.real {x} = (Fintype.card X : ℝ)⁻¹ := by
      rw [Measure.real,
        (PMF.uniformFintype X).toMeasure_apply_singleton x (measurableSet_singleton x),
        PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rw [hu, div_inv_eq_mul, Real.log_mul hx.ne' (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  rw [variance_congr hae, variance_add_const (Measurable.of_discrete (α := X)).aestronglyMeasurable]

private lemma sum_sub_le_half_sum_abs [Fintype X] {p q : X → ℝ}
    (hp : ∑ x : X, p x = 1) (hq : ∑ x : X, q x = 1) (E : Finset X) :
    ∑ x ∈ E, (p x - q x) ≤ (1 / 2 : ℝ) * ∑ x : X, |p x - q x| := by
  classical
  have hzero : ∑ x : X, (p x - q x) = 0 := by
    rw [Finset.sum_sub_distrib, hp, hq, sub_self]
  have hsplit : ∑ x ∈ E, (p x - q x) + ∑ x ∈ Eᶜ, (p x - q x) = 0 := by
    rwa [Finset.sum_add_sum_compl]
  have h1 : ∑ x ∈ E, (p x - q x) ≤ ∑ x ∈ E, |p x - q x| :=
    Finset.sum_le_sum fun x _ ↦ le_abs_self _
  have h2 : ∑ x ∈ E, (p x - q x) ≤ ∑ x ∈ Eᶜ, |p x - q x| := by
    have hneg : ∑ x ∈ E, (p x - q x) = ∑ x ∈ Eᶜ, (q x - p x) := by
      have hneg' : ∑ x ∈ Eᶜ, (q x - p x) = -∑ x ∈ Eᶜ, (p x - q x) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      linarith
    rw [hneg]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [abs_sub_comm]
    exact le_abs_self _
  have hadd := add_le_add h1 h2
  rw [Finset.sum_add_sum_compl] at hadd
  linarith

/-- **Salez Chebyshev reverse-Pinsker bound**: on a finite discrete space $X$, if $\pi$ has full
support and the normalized total-variation distance between $\mu$ and $\pi$ is at most
$1 - \varepsilon$ for $\varepsilon \in (0, 1)$, then
$$D(\mu \Vert \pi) \le \log\!\left(\frac{2}{\varepsilon}\right) +
  \sqrt{\frac{2\, \mathrm{relVarentropy}(\mu, \pi)}{\varepsilon}}.$$ -/
theorem kl_le_log_add_sqrt_relVarentropy [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (μ π : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure π] (hπ : ∀ x : X, 0 < π.real {x}) {ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε < 1) (htv : (1 / 2 : ℝ) * ∑ x : X, |μ.real {x} - π.real {x}| ≤ 1 - ε) :
    ∑ x : X, μ.real {x} * Real.log (μ.real {x} / π.real {x}) ≤
      Real.log (2 / ε) + Real.sqrt (2 * relVarentropy μ π / ε) := by
  classical
  let L : X → ℝ := fun x ↦ Real.log (μ.real {x} / π.real {x})
  have hL_meas : Measurable L := Measurable.of_discrete
  have hL_Lp : MemLp L 2 μ := MemLp.of_discrete
  have hL_mean : μ[L] = ∑ x : X, μ.real {x} * L x := by
    rw [integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [smul_eq_mul]
  have hV : relVarentropy μ π = Var[L; μ] := rfl
  by_contra! hgt
  set K : ℝ := ∑ x : X, μ.real {x} * L x
  set V : ℝ := relVarentropy μ π
  set c : ℝ := K - Real.log (2 / ε)
  have hc_gt_sqrt : Real.sqrt (2 * V / ε) < c := by dsimp [c]; linarith
  have hc_pos : 0 < c := lt_of_le_of_lt (Real.sqrt_nonneg _) hc_gt_sqrt
  have hsq_lt : 2 * V / ε < c ^ 2 := by
    have hV_nn : 0 ≤ 2 * V / ε := div_nonneg (mul_nonneg zero_le_two (relVarentropy_nonneg μ π))
      hε₀.le
    calc 2 * V / ε = (Real.sqrt (2 * V / ε)) ^ 2 := (Real.sq_sqrt hV_nn).symm
      _ < c ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 * V / ε)]) hc_gt_sqrt
  have hV_div_lt : V / c ^ 2 < ε / 2 := by
    rw [div_lt_iff₀ (sq_pos_of_pos hc_pos)]
    rw [div_lt_iff₀ hε₀] at hsq_lt
    linarith
  let E : Finset X := Finset.univ.filter fun x ↦ (2 / ε) * π.real {x} ≤ μ.real {x}
  have hπ_E : ∑ x ∈ E, π.real {x} ≤ ε / 2 := by
    have hmul : (2 / ε) * ∑ x ∈ E, π.real {x} ≤ ∑ x ∈ E, μ.real {x} := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.1 hx).2
    have hμ_le1 : ∑ x ∈ E, μ.real {x} ≤ 1 := by
      calc ∑ x ∈ E, μ.real {x} ≤ ∑ x : X, μ.real {x} :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
              fun _ _ _ ↦ measureReal_nonneg
        _ = 1 := by simp
    have h2ε_pos : 0 < 2 / ε := div_pos zero_lt_two hε₀
    calc ∑ x ∈ E, π.real {x} ≤ 1 / (2 / ε) := by
          rw [le_div_iff₀' h2ε_pos]; exact hmul.trans hμ_le1
      _ = ε / 2 := by field_simp
  have hμ_sum : ∑ x : X, μ.real {x} = 1 := by simp
  have hπ_sum : ∑ x : X, π.real {x} = 1 := by simp
  have hμ_E : ∑ x ∈ E, μ.real {x} ≤ 1 - ε / 2 := by
    have hdiff := (sum_sub_le_half_sum_abs hμ_sum hπ_sum E).trans htv
    rw [Finset.sum_sub_distrib] at hdiff
    linarith
  have hμ_Ec : ε / 2 ≤ ∑ x ∈ Eᶜ, μ.real {x} := by
    have hadd : ∑ x ∈ E, μ.real {x} + ∑ x ∈ Eᶜ, μ.real {x} = 1 :=
      (Finset.sum_add_sum_compl E (fun x ↦ μ.real {x})).trans hμ_sum
    linarith
  have hlog2ε_pos : 0 < Real.log (2 / ε) :=
    Real.log_pos ((one_lt_div hε₀).2 (by linarith))
  have hL_lt : ∀ x ∈ Eᶜ, L x < Real.log (2 / ε) := fun x hx ↦ by
    have hx' : μ.real {x} < (2 / ε) * π.real {x} := by
      simpa [E] using hx
    rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := {x})) with h0 | hpos
    · simpa [L, ← h0] using hlog2ε_pos
    · refine Real.log_lt_log (div_pos hpos (hπ x)) ?_
      rwa [div_lt_iff₀ (hπ x)]
  have hEc_sub : ((Eᶜ : Finset X) : Set X) ⊆ {x : X | c ≤ |L x - μ[L]|} := by
    intro x hx
    rw [Set.mem_ofPred_eq, hL_mean]
    have hlt := hL_lt x (Finset.mem_coe.1 hx)
    have hle : c ≤ K - L x := by dsimp [c]; linarith
    exact hle.trans ((le_abs_self (K - L x)).trans_eq (abs_sub_comm K (L x)))
  have hmeas_Ec : ENNReal.ofReal (ε / 2) ≤ μ ((Eᶜ : Finset X) : Set X) := by
    rw [← ofReal_measureReal, ← sum_measureReal_singleton]
    exact ENNReal.ofReal_le_ofReal hμ_Ec
  have hcheb := (meas_ge_le_variance_div_sq hL_Lp hc_pos).trans_eq' rfl
  have hle_cheb : ENNReal.ofReal (ε / 2) ≤ ENNReal.ofReal (V / c ^ 2) :=
    hmeas_Ec.trans ((measure_mono hEc_sub).trans (hcheb.trans_eq (by rw [hV])))
  have hcontra := (ENNReal.ofReal_le_ofReal_iff (div_nonneg (relVarentropy_nonneg μ π)
    (sq_nonneg c))).1 hle_cheb
  linarith

end RelativeVarentropy

/-! ### 5. Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- On `Bool`, the uniform `PMF` has `varentropy = 0`, whereas the biased `Bernoulli(1/3)` `PMF`
has strictly positive finite varentropy. -/
theorem exists_bool_varentropy_zero_and_pos :
    ∃ p₀ p₁ : PMF Bool, varentropy p₀.toMeasure = 0 ∧
      evarentropy p₁.toMeasure ≠ ⊤ ∧ 0 < varentropy p₁.toMeasure := by
  let p₀ : PMF Bool := PMF.uniformFintype Bool
  let p₁ : PMF Bool := PMF.ofFintype (fun b : Bool ↦ if b then (1 / 3 : ℝ≥0∞) else 2 / 3) (by
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [add_comm, ← ENNReal.add_div]
    norm_num
    exact ENNReal.div_self (by norm_num) (by norm_num))
  have hp₁_fin : evarentropy p₁.toMeasure ≠ ⊤ := by
    rw [evarentropy_def]
    exact evariance_ne_top (MemLp.of_discrete)
  have hp₁_pos : 0 < varentropy p₁.toMeasure := by
    refine lt_of_le_of_ne (varentropy_nonneg _) fun h0 ↦ ?_
    have he0 : evarentropy p₁.toMeasure = 0 := by
      have hLp : MemLp (infoContent p₁.toMeasure) 2 p₁.toMeasure := MemLp.of_discrete
      rw [evarentropy_def, ← ofReal_variance hLp, ← varentropy_def, ← h0, ENNReal.ofReal_zero]
    rw [evarentropy_def, evariance_eq_zero_iff (Measurable.of_discrete (α := Bool)).aemeasurable]
      at he0
    have htrue_pos : p₁.toMeasure {true} ≠ 0 := by
      rw [p₁.toMeasure_apply_singleton true (measurableSet_singleton true)]
      simp [p₁]
    have hfalse_pos : p₁.toMeasure {false} ≠ 0 := by
      rw [p₁.toMeasure_apply_singleton false (measurableSet_singleton false)]
      simp [p₁]
    have htrue_eq : infoContent p₁.toMeasure true =
        p₁.toMeasure[infoContent p₁.toMeasure] := by
      by_contra hne
      have hsub : {true} ⊆ {b : Bool | infoContent p₁.toMeasure b ≠
          p₁.toMeasure[infoContent p₁.toMeasure]} := by
        intro b hb; simp only [Set.mem_singleton_iff] at hb; subst hb; exact hne
      exact htrue_pos (measure_mono_null hsub he0)
    have hfalse_eq : infoContent p₁.toMeasure false =
        p₁.toMeasure[infoContent p₁.toMeasure] := by
      by_contra hne
      have hsub : {false} ⊆ {b : Bool | infoContent p₁.toMeasure b ≠
          p₁.toMeasure[infoContent p₁.toMeasure]} := by
        intro b hb; simp only [Set.mem_singleton_iff] at hb; subst hb; exact hne
      exact hfalse_pos (measure_mono_null hsub he0)
    have hlog_eq : -Real.log (p₁.toMeasure.real {true}) =
        -Real.log (p₁.toMeasure.real {false}) := by
      simpa [infoContent_apply] using htrue_eq.trans hfalse_eq.symm
    have hmass_t : p₁.toMeasure.real {true} = (1 / 3 : ℝ) := by
      rw [Measure.real, p₁.toMeasure_apply_singleton true (measurableSet_singleton true)]
      simp [p₁]
    have hmass_f : p₁.toMeasure.real {false} = (2 / 3 : ℝ) := by
      rw [Measure.real, p₁.toMeasure_apply_singleton false (measurableSet_singleton false)]
      simp [p₁]
    rw [hmass_t, hmass_f, neg_inj] at hlog_eq
    have hinj := Real.log_injOn_pos (by norm_num : (1 / 3 : ℝ) ∈ Set.Ioi 0)
      (by norm_num : (2 / 3 : ℝ) ∈ Set.Ioi 0) hlog_eq
    norm_num at hinj
  exact ⟨p₀, p₁, varentropy_uniformFintype, hp₁_fin, hp₁_pos⟩

end Witnesses

end InformationTheory

end
