module

public import PaperLib.InformationTheory.Renyi.Hellinger
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.RenyiEntropy

/-!
# Max-Divergence, Extended-Order Rényi Divergence, and Rényi Entropy Bridges

This module defines max-divergence $D_\infty(\mu \Vert \nu)$ and extended-order Rényi divergence
$D_\alpha(\mu \Vert \nu)$ for $\alpha \in [0, \infty]$ on general measurable spaces, proves their
domination, reconstruction, positive-definiteness, singularity, and skew-symmetry theorems, and
bridges `InformationTheory.renyiDiv` with `TauCeti.renyiEntropy`.

## Main declarations

* `InformationTheory.maxDiv`: max-divergence $D_\infty(\mu \Vert \nu)$, defined via the essential
  supremum of $\frac{d\mu}{d\nu}$ when $\mu \ll \nu$ and $\infty$ otherwise.
* `InformationTheory.maxDiv_le_iff`, `InformationTheory.maxDiv_le_ofReal_iff`,
  `InformationTheory.maxDiv_eq_zero_iff`: measure-domination characterizations and positive
  definiteness of $D_\infty$.
* `InformationTheory.renyiDiv`: extended-order Rényi divergence $D_\alpha(\mu \Vert \nu)$ for
  $\alpha \in [0, \infty]$, unifying order $0$, Kullback–Leibler divergence ($\alpha = 1$),
  max-divergence ($\alpha = \infty$), and finite orders $\alpha \in (0, 1) \cup (1, \infty)$.
* `InformationTheory.exp_mul_renyiDiv`: exponential reconstruction
  $\exp((\alpha - 1) D_\alpha(\mu \Vert \nu)) = H_\alpha(\mu \Vert \nu)$ for probability measures.
* `InformationTheory.renyiDiv_eq_zero_iff`, `InformationTheory.renyiDiv_zero_eq_zero_iff`,
  `InformationTheory.renyiDiv_eq_top_iff_mutuallySingular`: positive definiteness ($\alpha \ne 0$),
  order-zero domination characterization, and mutual-singularity characterization for $\alpha < 1$.
* `InformationTheory.mul_renyiDiv_one_sub`, `InformationTheory.renyiDiv_half`,
  `InformationTheory.renyiDiv_half_comm`, `InformationTheory.renyiDiv_two`: skew-symmetry and
  closed-form evaluations at $\alpha = \frac{1}{2}$ and $\alpha = 2$.
* `InformationTheory.hellingerIntegral_zero_fintype`,
  `InformationTheory.hellingerIntegral_fintype_of_pos_of_le_one`,
  `InformationTheory.hellingerIntegral_fintype_of_ac`,
  `InformationTheory.hellingerIntegral_fintype_of_one_lt`: finite-alphabet singleton summation
  formulas for Hellinger integrals across orders $\alpha = 0$, $0 < \alpha \le 1$, absolute
  continuity, and $\alpha > 1$.
* `InformationTheory.renyiEntropy_eq_neg_hellingerIntegral`,
  `InformationTheory.renyiEntropy_eq_neg_exp_renyiDiv`: bridges to `TauCeti.renyiEntropy`.

## References

* Rob Brekelmans, Frank Nielsen, *Variational Representations of Annealing Paths: Bregman
  Information under Monotonic Embedding*, arXiv:2209.07481 (2022) (source licensed under CC BY
  4.0).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### Private `EReal` arithmetic helpers -/

section ERealHelpers

private lemma ereal_le_coe_ennreal_iff {z : EReal} {c : ℝ≥0∞} :
    z.toENNReal ≤ c ↔ z ≤ (c : EReal) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simpa using EReal.toENNReal_le_toENNReal h⟩
  rcases le_total z 0 with hz | hz
  · exact hz.trans (EReal.coe_ennreal_nonneg c)
  · rw [← EReal.coe_toENNReal hz, EReal.coe_ennreal_le_coe_ennreal_iff]
    exact h

end ERealHelpers

/-! ### Max-divergence $D_\infty(\mu \Vert \nu)$ and measure domination -/

section MaxDivergence

variable {X : Type*} [MeasurableSpace X]

/-- The **max-divergence** $D_\infty(\mu \Vert \nu)$ between measures $\mu$ and $\nu$, equal to
$\log(\mathrm{ess\,sup}_\nu \frac{d\mu}{d\nu})^+$ when $\mu \ll \nu$ and $\infty$ otherwise. -/
noncomputable def maxDiv (μ ν : Measure X) : ℝ≥0∞ :=
  @ite ℝ≥0∞ (μ ≪ ν) (Classical.propDecidable _)
    (ENNReal.log (essSup (μ.rnDeriv ν) ν)).toENNReal ∞

/-- Definitional unfolding of `maxDiv` for measures $\mu, \nu$. -/
theorem maxDiv_def (μ ν : Measure X) :
    maxDiv μ ν = @ite ℝ≥0∞ (μ ≪ ν) (Classical.propDecidable _)
      (ENNReal.log (essSup (μ.rnDeriv ν) ν)).toENNReal ∞ := (rfl)

/-- When $\mu \ll \nu$, $D_\infty(\mu \Vert \nu) = (\log \mathrm{ess\,sup}_\nu (d\mu/d\nu))^+$. -/
theorem maxDiv_of_ac {μ ν : Measure X} (hμν : μ ≪ ν) :
    maxDiv μ ν = (ENNReal.log (essSup (μ.rnDeriv ν) ν)).toENNReal := by
  rw [maxDiv_def, ite_eq_left hμν]

/-- When $\mu \not\ll \nu$, the max-divergence $D_\infty(\mu \Vert \nu)$ equals $\infty$. -/
@[simp, grind =]
theorem maxDiv_of_not_ac {μ ν : Measure X} (hμν : ¬ μ ≪ ν) :
    maxDiv μ ν = ∞ := by rw [maxDiv_def, ite_eq_right hμν]

/-- For any $\sigma$-finite measure $\mu$, the self max-divergence $D_\infty(\mu \Vert \mu)$
vanishes. -/
@[simp, grind =]
theorem maxDiv_self (μ : Measure X) [SigmaFinite μ] : maxDiv μ μ = 0 := by
  rw [maxDiv_of_ac Measure.AbsolutelyContinuous.rfl]
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  · rw [essSup_congr_ae (Measure.rnDeriv_self μ), essSup_const (1 : ℝ≥0∞) hμ]
    simp

/-- **Measure-domination characterization of max-divergence**: for $\sigma$-finite measures
$\mu, \nu$ and any finite threshold $c \in [0, \infty)$, $D_\infty(\mu \Vert \nu) \le c$ if and
only if $\mu \le \exp(c) \cdot \nu$. -/
theorem maxDiv_le_iff {μ ν : Measure X} [SigmaFinite μ] [SigmaFinite ν]
    {c : ℝ≥0∞} (hc : c ≠ ∞) :
    maxDiv μ ν ≤ c ↔ μ ≤ EReal.exp (c : EReal) • ν := by
  set M : ℝ≥0∞ := EReal.exp (c : EReal)
  refine ⟨fun hle ↦ ?_, fun hdom ↦ ?_⟩
  · have hμν : μ ≪ ν := by
      by_contra hnot
      rw [maxDiv_of_not_ac hnot, top_le_iff] at hle
      exact hc hle
    rw [maxDiv_of_ac hμν, ereal_le_coe_ennreal_iff] at hle
    have hS : essSup (μ.rnDeriv ν) ν ≤ M := by
      simpa [M] using EReal.exp_monotone hle
    have hae : ∀ᵐ x ∂ν, μ.rnDeriv ν x ≤ M :=
      (ENNReal.ae_le_essSup (μ.rnDeriv ν)).mono fun _ hx ↦ hx.trans hS
    rw [Measure.le_iff]
    intro s hs
    calc
      μ s = ∫⁻ x in s, μ.rnDeriv ν x ∂ν := (Measure.setLIntegral_rnDeriv' hμν hs).symm
      _ ≤ ∫⁻ _ in s, M ∂ν := setLIntegral_mono_ae aemeasurable_const (hae.mono fun _ hx _ ↦ hx)
      _ = (M • ν) s := by simp [smul_eq_mul]
  · have hμν : μ ≪ ν := Measure.AbsolutelyContinuous.mk fun s _ hνs ↦ by
      have hle := hdom s
      simp only [_root_.smul_apply, smul_eq_mul, hνs, mul_zero, nonpos_iff_eq_zero] at hle
      exact hle
    rw [maxDiv_of_ac hμν, ereal_le_coe_ennreal_iff]
    have hae : μ.rnDeriv ν ≤ᵐ[ν] fun _ ↦ M := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv μ ν)
        fun s _ _ ↦ ?_
      calc
        ∫⁻ x in s, μ.rnDeriv ν x ∂ν ≤ μ s := Measure.setLIntegral_rnDeriv_le s
        _ ≤ (M • ν) s := hdom s
        _ = ∫⁻ _ in s, M ∂ν := by simp [_root_.smul_apply, smul_eq_mul]
    have hS : essSup (μ.rnDeriv ν) ν ≤ M := essSup_le_of_ae_le M hae
    calc
      ENNReal.log (essSup (μ.rnDeriv ν) ν) ≤ ENNReal.log M := ENNReal.log_monotone hS
      _ = (c : EReal) := by simp [M]

/-- **Real-threshold domination characterization of max-divergence**: for $\sigma$-finite measures
$\mu, \nu$ and $c \ge 0$, $D_\infty(\mu \Vert \nu) \le \mathrm{ofReal}(c)$ if and only if
$\mu \le \mathrm{ofReal}(e^c) \cdot \nu$. -/
theorem maxDiv_le_ofReal_iff {μ ν : Measure X} [SigmaFinite μ] [SigmaFinite ν]
    {c : ℝ} (hc : 0 ≤ c) :
    maxDiv μ ν ≤ ENNReal.ofReal c ↔ μ ≤ ENNReal.ofReal (Real.exp c) • ν := by
  rw [maxDiv_le_iff ENNReal.ofReal_ne_top]
  have hcoe : ((ENNReal.ofReal c : ℝ≥0∞) : EReal) = (c : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hc]
  rw [hcoe, EReal.exp_coe]

/-- Positive definiteness of max-divergence for probability measures. -/
theorem maxDiv_eq_zero_iff {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    maxDiv μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ maxDiv_self μ⟩
  have hdom : μ ≤ ν := by
    have hle : maxDiv μ ν ≤ 0 := h0.le
    rw [maxDiv_le_iff ENNReal.zero_ne_top] at hle
    simpa using hle
  ext A hA
  apply le_antisymm (hdom A)
  by_contra hlt
  have hstrict : μ A < ν A := not_le.1 hlt
  have hcompl : μ Aᶜ ≤ ν Aᶜ := hdom Aᶜ
  have h1 : μ A + μ Aᶜ < ν A + ν Aᶜ :=
    ENNReal.add_lt_add_of_lt_of_le (measure_ne_top μ Aᶜ) hstrict hcompl
  rw [measure_add_measure_compl hA, measure_add_measure_compl hA, measure_univ, measure_univ] at h1
  exact lt_irrefl 1 h1

end MaxDivergence

/-! ### Extended-order Rényi divergence $D_\alpha(\mu \Vert \nu)$ -/

section RenyiDivergence

variable {X : Type*} [MeasurableSpace X]

/-- **Rényi divergence** $D_\alpha(\mu \Vert \nu)$ of extended order $\alpha \in [0, \infty]$
between measures $\mu$ and $\nu$, taking values in $[0, \infty]$:
- $(-\log H_0(\mu \Vert \nu))^+$ at $\alpha = 0$,
- `klDiv μ ν` at $\alpha = 1$,
- `maxDiv μ ν` at $\alpha = \infty$,
- $((\alpha - 1)^{-1} \log H_\alpha(\mu \Vert \nu))^+$ for $\alpha \in (0, 1) \cup (1, \infty)$. -/
noncomputable def renyiDiv (α : ℝ≥0∞) (μ ν : Measure X) : ℝ≥0∞ :=
  if α = 0 then (-ENNReal.log (hellingerIntegral 0 μ ν)).toENNReal
  else if α = 1 then klDiv μ ν
  else if α = ∞ then maxDiv μ ν
  else (((α.toReal - 1)⁻¹ : ℝ) * ENNReal.log (hellingerIntegral α.toReal μ ν)).toENNReal

/-- Definitional unfolding of `renyiDiv` for extended order $\alpha \in [0, \infty]$ and measures
$\mu, \nu$. -/
theorem renyiDiv_def (α : ℝ≥0∞) (μ ν : Measure X) :
    renyiDiv α μ ν =
      if α = 0 then (-ENNReal.log (hellingerIntegral 0 μ ν)).toENNReal
      else if α = 1 then klDiv μ ν
      else if α = ∞ then maxDiv μ ν
      else (((α.toReal - 1)⁻¹ : ℝ) *
        ENNReal.log (hellingerIntegral α.toReal μ ν)).toENNReal := (rfl)

/-- At order $\alpha = 0$, $D_0(\mu \Vert \nu) = (-\log H_0(\mu \Vert \nu))^+$. -/
@[simp, grind =]
theorem renyiDiv_zero (μ ν : Measure X) :
    renyiDiv 0 μ ν = (-ENNReal.log (hellingerIntegral 0 μ ν)).toENNReal := by simp [renyiDiv_def]

/-- At order $\alpha = 1$, Rényi divergence agrees with Kullback–Leibler divergence
`klDiv μ ν`. -/
@[simp, grind =]
theorem renyiDiv_one (μ ν : Measure X) : renyiDiv 1 μ ν = klDiv μ ν := by simp [renyiDiv_def]

/-- At order $\alpha = \infty$, Rényi divergence agrees with max-divergence `maxDiv μ ν`. -/
@[simp, grind =]
theorem renyiDiv_top (μ ν : Measure X) : renyiDiv ∞ μ ν = maxDiv μ ν := by simp [renyiDiv_def]

/-- For $\alpha \in (0, 1) \cup (1, \infty)$,
$D_\alpha(\mu \Vert \nu) = ((\alpha - 1)^{-1} \log H_\alpha(\mu \Vert \nu))^+$. -/
theorem renyiDiv_of_ne {α : ℝ≥0∞} (hα₀ : α ≠ 0) (hα₁ : α ≠ 1) (hαtop : α ≠ ∞)
    (μ ν : Measure X) :
    renyiDiv α μ ν =
      (((α.toReal - 1)⁻¹ : ℝ) * ENNReal.log (hellingerIntegral α.toReal μ ν)).toENNReal := by
  rw [renyiDiv_def, ite_eq_right hα₀, ite_eq_right hα₁, ite_eq_right hαtop]

/-- Evaluation of `renyiDiv` at a finite positive real order $\alpha \ne 1$. -/
theorem renyiDiv_ofReal {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) (μ ν : Measure X) :
    renyiDiv (ENNReal.ofReal α) μ ν =
      (((α - 1)⁻¹ : ℝ) * ENNReal.log (hellingerIntegral α μ ν)).toENNReal := by
  have h0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.2 hα₀).ne'
  have h1 : ENNReal.ofReal α ≠ 1 := fun h ↦
    hα₁ (by simpa [hα₀.le] using congrArg ENNReal.toReal h)
  rw [renyiDiv_of_ne h0 h1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hα₀.le]

/-- For any probability measure $\mu$ and extended order $\alpha \in [0, \infty]$,
$D_\alpha(\mu \Vert \mu) = 0$. -/
@[simp, grind =]
theorem renyiDiv_self (α : ℝ≥0∞) (μ : Measure X) [IsProbabilityMeasure μ] :
    renyiDiv α μ μ = 0 := by
  by_cases h0 : α = 0
  · subst h0; simp
  by_cases h1 : α = 1
  · subst h1; simp
  by_cases htop : α = ∞
  · subst htop; simp
  rw [renyiDiv_of_ne h0 h1 htop, hellingerIntegral_self μ ENNReal.toReal_nonneg, measure_univ]
  simp

private lemma ereal_renyiDiv_nonneg {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α : ℝ≥0∞} (hα₁ : α ≠ 1) :
    0 ≤ (((α.toReal - 1)⁻¹ : ℝ) : EReal) * ENNReal.log (hellingerIntegral α.toReal μ ν) := by
  have hne1 : α.toReal ≠ 1 := fun h ↦ hα₁ ((ENNReal.toReal_eq_one_iff α).1 h)
  rcases lt_or_gt_of_ne hne1 with hlt | hgt
  · have h1α : 0 < (1 - α.toReal)⁻¹ := inv_pos.2 (sub_pos.2 hlt)
    have hlog_le : ENNReal.log (hellingerIntegral α.toReal μ ν) ≤ 0 :=
      ENNReal.log_le_zero_iff.2 (hellingerIntegral_le_one hlt.le)
    have hneg_nonneg : 0 ≤ -ENNReal.log (hellingerIntegral α.toReal μ ν) :=
      EReal.neg_nonneg.2 hlog_le
    have hinv : ((α.toReal - 1)⁻¹ : ℝ) = -((1 - α.toReal)⁻¹ : ℝ) := by
      rw [← inv_neg, neg_sub]
    rw [hinv, EReal.coe_neg, neg_mul, ← mul_neg]
    exact mul_nonneg (EReal.coe_nonneg.2 h1α.le) hneg_nonneg
  · have hpos : 0 < (α.toReal - 1)⁻¹ := inv_pos.2 (sub_pos.2 hgt)
    have hlog_ge : 0 ≤ ENNReal.log (hellingerIntegral α.toReal μ ν) :=
      ENNReal.zero_le_log_iff.2 (one_le_hellingerIntegral hgt)
    exact mul_nonneg (EReal.coe_nonneg.2 hpos.le) hlog_ge

/-- **Exponential reconstruction of Hellinger integrals from Rényi divergence**: for probability
measures $\mu, \nu$ and $\alpha \in (0, 1) \cup (1, \infty)$,
$\exp((\alpha - 1) D_\alpha(\mu \Vert \nu)) = H_\alpha(\mu \Vert \nu)$. -/
theorem exp_mul_renyiDiv {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α : ℝ≥0∞} (hα₀ : α ≠ 0) (hα₁ : α ≠ 1) (hαtop : α ≠ ∞) :
    EReal.exp (((α.toReal - 1 : ℝ) : EReal) * (renyiDiv α μ ν : EReal)) =
      hellingerIntegral α.toReal μ ν := by
  have hc : α.toReal - 1 ≠ 0 :=
    sub_ne_zero.2 fun h ↦ hα₁ ((ENNReal.toReal_eq_one_iff α).1 h)
  rw [renyiDiv_of_ne hα₀ hα₁ hαtop, EReal.coe_toENNReal (ereal_renyiDiv_nonneg hα₁),
    ← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hc, EReal.coe_one, one_mul, ENNReal.exp_log]

/-- **Positive definiteness of Rényi divergence for $\alpha \ne 0$**: for probability measures
$\mu, \nu$ and $\alpha \in (0, \infty]$, $D_\alpha(\mu \Vert \nu) = 0$ if and only if
$\mu = \nu$. -/
theorem renyiDiv_eq_zero_iff {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {α : ℝ≥0∞} (hα : α ≠ 0) :
    renyiDiv α μ ν = 0 ↔ μ = ν := by
  by_cases h1 : α = 1
  · subst h1; rw [renyiDiv_one, klDiv_eq_zero_iff]
  by_cases htop : α = ∞
  · subst htop; rw [renyiDiv_top, maxDiv_eq_zero_iff]
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ renyiDiv_self α μ⟩
  have hexp := exp_mul_renyiDiv (μ := μ) (ν := ν) hα h1 htop
  rw [h0, ENNReal.toEReal_zero, mul_zero, EReal.exp_zero] at hexp
  have hne1 : α.toReal ≠ 1 := fun h ↦ h1 ((ENNReal.toReal_eq_one_iff α).1 h)
  exact (hellingerIntegral_eq_one_iff (ENNReal.toReal_pos hα htop) hne1).1 hexp.symm

/-- **Order-zero vanishing characterization**: for probability measures $\mu, \nu$,
$D_0(\mu \Vert \nu) = 0$ if and only if $\nu \ll \mu$. -/
theorem renyiDiv_zero_eq_zero_iff {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    renyiDiv 0 μ ν = 0 ↔ ν ≪ μ := by
  rw [renyiDiv_zero, EReal.toENNReal_eq_zero_iff, EReal.neg_le, neg_zero]
  rw [ENNReal.zero_le_log_iff, ← hellingerIntegral_zero_eq_one_iff]
  exact ⟨fun h ↦ le_antisymm (hellingerIntegral_le_one zero_le_one) h, fun h ↦ h.ge⟩

/-- **Singularity characterization for $\alpha < 1$**: for probability measures $\mu, \nu$ and
$\alpha \in [0, 1)$, $D_\alpha(\mu \Vert \nu) = \infty$ if and only if $\mu \perp \nu$. -/
theorem renyiDiv_eq_top_iff_mutuallySingular {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {α : ℝ≥0∞} (hα : α < 1) :
    renyiDiv α μ ν = ∞ ↔ μ ⟂ₘ ν := by
  rcases eq_or_ne α 0 with rfl | hα₀
  · rw [renyiDiv_zero, EReal.toENNReal_eq_top_iff, EReal.neg_eq_top_iff,
      ENNReal.log_eq_bot_iff, hellingerIntegral_eq_zero_iff le_rfl zero_le_one]
  · have hαtop : α ≠ ∞ := (hα.trans ENNReal.one_lt_top).ne
    have hα_pos : 0 < α.toReal := ENNReal.toReal_pos hα₀ hαtop
    have hα_lt : α.toReal < 1 := by
      simpa using (ENNReal.toReal_lt_toReal hαtop ENNReal.one_ne_top).2 hα
    have hneg : (α.toReal - 1)⁻¹ < 0 := inv_lt_zero.2 (sub_lt_zero.2 hα_lt)
    rw [renyiDiv_of_ne hα₀ hα.ne hαtop, EReal.toENNReal_eq_top_iff]
    have hbot_iff : (((α.toReal - 1)⁻¹ : ℝ) : EReal) *
        ENNReal.log (hellingerIntegral α.toReal μ ν) = ⊤ ↔
          ENNReal.log (hellingerIntegral α.toReal μ ν) = ⊥ := by
      generalize ENNReal.log (hellingerIntegral α.toReal μ ν) = L
      induction L with
      | bot => simp [EReal.coe_mul_bot_of_neg hneg]
      | coe r =>
        rw [← EReal.coe_mul]
        exact ⟨fun h ↦ absurd h (EReal.coe_ne_top _), fun h ↦ absurd h (EReal.coe_ne_bot _)⟩
      | top => simp [EReal.coe_mul_top_of_neg hneg]
    rw [hbot_iff, ENNReal.log_eq_bot_iff, hellingerIntegral_eq_zero_iff hα_pos.le hα_lt.le]

/-- **Skew-symmetry of Rényi divergence ($0 < \alpha < 1$)**: for probability measures $\mu, \nu$,
$(1 - \alpha) D_\alpha(\mu \Vert \nu) = \alpha D_{1-\alpha}(\nu \Vert \mu)$. -/
theorem mul_renyiDiv_one_sub {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ENNReal.ofReal (1 - α) * renyiDiv (ENNReal.ofReal α) μ ν =
      ENNReal.ofReal α * renyiDiv (ENNReal.ofReal (1 - α)) ν μ := by
  have h1α₀ : 0 < 1 - α := sub_pos.2 hα₁
  have h1α₁ : 1 - α < 1 := sub_lt_self 1 hα₀
  have hlhs : ENNReal.ofReal (1 - α) * renyiDiv (ENNReal.ofReal α) μ ν =
      (-ENNReal.log (hellingerIntegral α μ ν)).toENNReal := by
    have hinv : ((α - 1)⁻¹ : ℝ) = -((1 - α)⁻¹ : ℝ) := by rw [← inv_neg, neg_sub]
    rw [renyiDiv_ofReal hα₀ hα₁.ne, hinv, EReal.coe_neg, neg_mul, ← mul_neg,
      EReal.toENNReal_mul (EReal.coe_nonneg.2 (inv_nonneg.2 h1α₀.le)), EReal.real_coe_toENNReal,
      ← mul_assoc, ← ENNReal.ofReal_mul h1α₀.le, mul_inv_cancel₀ h1α₀.ne', ENNReal.ofReal_one,
      one_mul]
  have hrhs : ENNReal.ofReal α * renyiDiv (ENNReal.ofReal (1 - α)) ν μ =
      (-ENNReal.log (hellingerIntegral (1 - α) ν μ)).toENNReal := by
    have hinv : ((1 - α - 1)⁻¹ : ℝ) = -(α⁻¹ : ℝ) := by
      have hsub : 1 - α - 1 = -α := by ring
      rw [hsub, inv_neg]
    rw [renyiDiv_ofReal h1α₀ h1α₁.ne, hinv, EReal.coe_neg, neg_mul, ← mul_neg,
      EReal.toENNReal_mul (EReal.coe_nonneg.2 (inv_nonneg.2 hα₀.le)), EReal.real_coe_toENNReal,
      ← mul_assoc, ← ENNReal.ofReal_mul hα₀.le, mul_inv_cancel₀ hα₀.ne', ENNReal.ofReal_one,
      one_mul]
  rw [hlhs, hrhs, hellingerIntegral_one_sub hα₀ hα₁]

/-- Closed-form evaluation $D_{1/2}(\mu \Vert \nu) = 2 (-\log H_{1/2}(\mu \Vert \nu))^+$. -/
theorem renyiDiv_half (μ ν : Measure X) :
    renyiDiv (1 / 2) μ ν = 2 * (-ENNReal.log (ehellingerAffinity μ ν)).toENNReal := by
  have h0 : (1 / 2 : ℝ≥0∞) ≠ 0 := by simp
  have h1 : (1 / 2 : ℝ≥0∞) ≠ 1 := by norm_num
  have htop : (1 / 2 : ℝ≥0∞) ≠ ∞ := by simp
  have htr : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
  rw [renyiDiv_of_ne h0 h1 htop, htr, ← ehellingerAffinity_def]
  have hc : ((1 / 2 - 1)⁻¹ : ℝ) = -(2 : ℝ) := by norm_num
  rw [hc, EReal.coe_neg, neg_mul, ← mul_neg,
    EReal.toENNReal_mul (EReal.coe_nonneg.2 zero_le_two), EReal.real_coe_toENNReal,
    ENNReal.ofReal_ofNat]

/-- Symmetry of Rényi divergence at order $\alpha = \frac{1}{2}$ for $\sigma$-finite measures. -/
theorem renyiDiv_half_comm {μ ν : Measure X} [SigmaFinite μ] [SigmaFinite ν] :
    renyiDiv (1 / 2) μ ν = renyiDiv (1 / 2) ν μ := by
  rw [renyiDiv_half, renyiDiv_half, ehellingerAffinity_comm]

/-- Closed-form evaluation $D_2(\mu \Vert \nu) = \log(\chi^2(\mu \Vert \nu) + 1)$ for probability
measures $\mu, \nu$. -/
theorem renyiDiv_two {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    renyiDiv 2 μ ν = (ENNReal.log (chiSqDiv μ ν + 1)).toENNReal := by
  have h1 : (2 : ℝ≥0∞) ≠ 1 := by norm_num
  rw [renyiDiv_of_ne two_ne_zero h1 ENNReal.ofNat_ne_top]
  have htr : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [htr, hellingerIntegral_two_eq_chiSqDiv_add_one]
  have hc : ((2 - 1)⁻¹ : ℝ) = 1 := by norm_num
  rw [hc, EReal.coe_one, one_mul]

end RenyiDivergence

/-! ### Finite-alphabet summation formulas for Hellinger integrals -/

section FiniteAlphabetHellinger

private lemma lintegral_rnDeriv_rpow_fintype {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) {ν : Measure X} [IsFiniteMeasure ν]
    {α : ℝ} (hα : 0 < α) :
    ∫⁻ x, μ.rnDeriv ν x ^ α ∂ν =
      ∑ x ∈ Finset.univ.filter (fun x : X ↦ 0 < ν {x}), μ {x} ^ α * ν {x} ^ (1 - α) := by
  classical
  rw [lintegral_fintype, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : X ↦ 0 < ν {x})]
  have hzero : ∑ x ∈ Finset.univ.filter (fun x : X ↦ ¬ 0 < ν {x}),
      μ.rnDeriv ν x ^ α * ν {x} = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      have hν0 : ν {x} = 0 := nonpos_iff_eq_zero.1 (not_lt.1 (Finset.mem_filter.1 hx).2)
      simp [hν0]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hν0 : ν {x} ≠ 0 := (Finset.mem_filter.1 hx).2.ne'
  have hν_top : ν {x} ≠ ∞ := measure_ne_top ν {x}
  rw [Measure.rnDeriv_eq_measure_singleton_div hν0 hν_top, div_eq_mul_inv,
    ENNReal.mul_rpow_of_nonneg _ _ hα.le, ENNReal.inv_rpow, ← ENNReal.rpow_neg, mul_assoc]
  congr 1
  nth_rw 2 [← ENNReal.rpow_one (ν {x})]
  rw [← ENNReal.rpow_add _ _ hν0 hν_top, neg_add_eq_sub]

/-- **Order-zero finite-alphabet Hellinger summation**: on a finite measurable space $X$ with
measurable singletons, for any measure $\mu$ and finite measure $\nu$,
$H_0(\mu \Vert \nu) = \sum_{x \in X : 0 < \mu(\{x\})} \nu(\{x\})$. -/
theorem hellingerIntegral_zero_fintype {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) {ν : Measure X} [IsFiniteMeasure ν] :
    hellingerIntegral 0 μ ν = ∑ x ∈ Finset.univ.filter (fun x : X ↦ 0 < μ {x}), ν {x} := by
  classical
  rw [hellingerIntegral_zero]
  let S : Finset X := Finset.univ.filter (fun x : X ↦ 0 < μ.rnDeriv ν x)
  have hS : (S : Set X) = {x : X | 0 < μ.rnDeriv ν x} := by ext x; simp [S]
  rw [← hS, ← sum_measure_singleton (μ := ν) (s := S)]
  refine Finset.sum_bij_ne_zero (fun x _ _ ↦ x) (fun x hx hνx ↦ ?_) (fun _ _ _ _ _ _ h ↦ h)
    (fun x hx hνx ↦ ⟨x, ?_, hνx, rfl⟩) (fun _ _ _ ↦ rfl)
  · have hpos : 0 < μ.rnDeriv ν x := (Finset.mem_filter.1 hx).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ x, ?_⟩
    rw [← Measure.rnDeriv_mul_measure_singleton hνx]
    exact ENNReal.mul_pos hpos.ne' hνx
  · have hμx : 0 < μ {x} := (Finset.mem_filter.1 hx).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ x, ?_⟩
    rw [Measure.rnDeriv_eq_measure_singleton_div hνx (measure_ne_top ν {x})]
    exact ENNReal.div_pos hμx.ne' (measure_ne_top ν {x})

/-- **Finite-alphabet Hellinger summation ($0 < \alpha \le 1$)**: on a finite measurable space $X$
with measurable singletons, for any measure $\mu$, finite measure $\nu$, and $0 < \alpha \le 1$,
$H_\alpha(\mu \Vert \nu) = \sum_{x \in X : 0 < \nu(\{x\})} \mu(\{x\})^\alpha \nu(\{x\})^{1-\alpha}$.
-/
theorem hellingerIntegral_fintype_of_pos_of_le_one {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) {ν : Measure X} [IsFiniteMeasure ν]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    hellingerIntegral α μ ν =
      ∑ x ∈ Finset.univ.filter (fun x : X ↦ 0 < ν {x}), μ {x} ^ α * ν {x} ^ (1 - α) := by
  rw [hellingerIntegral_of_pos_of_le_one hα₀ hα₁, lintegral_rnDeriv_rpow_fintype μ hα₀]

/-- **Finite-alphabet Hellinger summation under absolute continuity**: on a finite measurable
space $X$ with measurable singletons, for any measure $\mu$, finite measure $\nu$ with
$\mu \ll \nu$, and $\alpha > 0$,
$H_\alpha(\mu \Vert \nu) = \sum_{x \in X : 0 < \nu(\{x\})} \mu(\{x\})^\alpha \nu(\{x\})^{1-\alpha}$.
-/
theorem hellingerIntegral_fintype_of_ac {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {μ ν : Measure X} [IsFiniteMeasure ν]
    {α : ℝ} (hα : 0 < α) (hμν : μ ≪ ν) :
    hellingerIntegral α μ ν =
      ∑ x ∈ Finset.univ.filter (fun x : X ↦ 0 < ν {x}), μ {x} ^ α * ν {x} ^ (1 - α) := by
  rw [hellingerIntegral_of_pos_of_ac hα hμν, lintegral_rnDeriv_rpow_fintype μ hα]

/-- **Supercritical finite-alphabet Hellinger summation ($\alpha > 1$)**: on a finite measurable
space $X$ with measurable singletons, for any measure $\mu$, finite measure $\nu$, and $\alpha > 1$,
$H_\alpha(\mu \Vert \nu)$ equals
$\sum_{x \in X : 0 < \nu(\{x\})} \mu(\{x\})^\alpha \nu(\{x\})^{1-\alpha}$ when
$\forall x \in X,\; \nu(\{x\}) = 0 \implies \mu(\{x\}) = 0$, and $\infty$ otherwise. -/
theorem hellingerIntegral_fintype_of_one_lt {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) {ν : Measure X} [IsFiniteMeasure ν]
    {α : ℝ} (hα : 1 < α) :
    hellingerIntegral α μ ν =
      @ite ℝ≥0∞ (∀ x : X, ν {x} = 0 → μ {x} = 0) (Classical.propDecidable _)
        (∑ x ∈ Finset.univ.filter (fun x : X ↦ 0 < ν {x}), μ {x} ^ α * ν {x} ^ (1 - α)) ∞ := by
  have hac_iff : μ ≪ ν ↔ ∀ x : X, ν {x} = 0 → μ {x} = 0 := by
    refine ⟨fun h x hx ↦ h hx, fun h ↦ Measure.AbsolutelyContinuous.mk fun s _ hνs ↦ ?_⟩
    rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun x hx ↦ h x ?_
    exact measure_mono_null (Set.singleton_subset_iff.2 ((Set.toFinite s).mem_toFinset.1 hx)) hνs
  by_cases hdom : ∀ x : X, ν {x} = 0 → μ {x} = 0
  · rw [ite_eq_left hdom]
    exact hellingerIntegral_fintype_of_ac (zero_lt_one.trans hα) (hac_iff.2 hdom)
  · rw [ite_eq_right hdom]
    exact hellingerIntegral_of_one_lt_of_not_ac hα (mt hac_iff.1 hdom)

end FiniteAlphabetHellinger

/-! ### Bridge to `TauCeti.renyiEntropy` and non-vacuity witnesses -/

section RenyiEntropyBridgeAndWitnesses

variable {X : Type*} [MeasurableSpace X]

/-- **Bridge between `TauCeti.renyiEntropy` and `hellingerIntegral`**: for a $\sigma$-finite
measure $\mu$, reference measure $m$, and dimension parameter $N > 1$,
$S_N(\mu \mid m) = -H_{1 - 1/N}(\mu \Vert m)$. -/
theorem renyiEntropy_eq_neg_hellingerIntegral {m μ : Measure X} [SigmaFinite μ]
    {N : ℝ} (hN : 1 < N) :
    TauCeti.renyiEntropy N m μ = -(hellingerIntegral (1 - N⁻¹) μ m : EReal) := by
  have hpos : 0 < 1 - N⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hN)
  have hle : 1 - N⁻¹ ≤ 1 := sub_le_self 1 (inv_nonneg.2 (zero_le_one.trans hN.le))
  rw [TauCeti.renyiEntropy_eq_neg_lintegral_rpow hN, hellingerIntegral_of_pos_of_le_one hpos hle]

/-- **Bridge between `TauCeti.renyiEntropy` and `renyiDiv`**: for probability measures $\mu, m$
and dimension parameter $N > 1$,
$S_N(\mu \mid m) = -\exp(-N^{-1} D_{1 - 1/N}(\mu \Vert m))$. -/
theorem renyiEntropy_eq_neg_exp_renyiDiv {m μ : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure m] {N : ℝ} (hN : 1 < N) :
    TauCeti.renyiEntropy N m μ =
      -(EReal.exp (-(N⁻¹ : ℝ) * (renyiDiv (ENNReal.ofReal (1 - N⁻¹)) μ m : EReal)) : EReal) := by
  have hN₀ : 0 < N := zero_lt_one.trans hN
  have hpos : 0 < 1 - N⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hN)
  have hlt : 1 - N⁻¹ < 1 := sub_lt_self 1 (inv_pos.2 hN₀)
  let α : ℝ≥0∞ := ENNReal.ofReal (1 - N⁻¹)
  have hα₀ : α ≠ 0 := (ENNReal.ofReal_pos.2 hpos).ne'
  have hα₁ : α ≠ 1 := fun h ↦
    hlt.ne (by simpa [α, hpos.le] using congrArg ENNReal.toReal h)
  have htr : α.toReal = 1 - N⁻¹ := ENNReal.toReal_ofReal hpos.le
  have hexp := exp_mul_renyiDiv (μ := μ) (ν := m) hα₀ hα₁ ENNReal.ofReal_ne_top
  rw [htr] at hexp
  have hcoef : ((1 - N⁻¹ - 1 : ℝ) : EReal) = -(N⁻¹ : ℝ) := by
    have hsub : (1 : ℝ) - N⁻¹ - 1 = -N⁻¹ := by ring
    rw [hsub, EReal.coe_neg]
  rw [hcoef] at hexp
  rw [renyiEntropy_eq_neg_hellingerIntegral hN, ← hexp]

/-- Witness on `Bool`: distinct probability measures $\mu \ne \nu$ with $\nu \ll \mu$ and
$D_0(\mu \Vert \nu) = 0$, showing that $\alpha \ne 0$ in `renyiDiv_eq_zero_iff` is sharp. -/
theorem exists_bool_renyiDiv_zero_eq_zero_of_ne :
    ∃ μ ν : Measure Bool, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ ≠ ν ∧ renyiDiv 0 μ ν = 0 := by
  let μ : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  let ν : Measure Bool := Measure.dirac true
  have hμ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  have hne : μ ≠ ν := fun heq ↦ by
    have hfalse : μ {false} = ν {false} := congrArg (fun m : Measure Bool ↦ m {false}) heq
    simp only [μ, ν, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (MeasurableSet.singleton false), mem_singleton_iff,
      Bool.true_eq_false, not_false_eq_true, indicator_of_notMem, indicator_of_mem,
      Pi.one_apply, mul_zero, mul_one, zero_add] at hfalse
    exact (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top) hfalse
  have hνμ : ν ≪ μ := Measure.AbsolutelyContinuous.mk fun s _ hμs ↦ by
    simp only [μ, _root_.add_apply, _root_.smul_apply, smul_eq_mul, add_eq_zero,
      mul_eq_zero, ENNReal.inv_eq_zero, ENNReal.ofNat_ne_top, false_or] at hμs
    exact hμs.1
  exact ⟨μ, ν, hμ, inferInstance, hne, renyiDiv_zero_eq_zero_iff.2 hνμ⟩

/-- Non-vacuity witness on `Bool`: probability measures with strictly positive finite Rényi
divergence at $\alpha = 2$ and $\alpha = \infty$, alongside mutually singular probability measures
with infinite Rényi divergence at all orders $\alpha < 1$. -/
theorem exists_bool_renyiDiv_pos_lt_top :
    (∃ μ ν : Measure Bool, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      0 < renyiDiv 2 μ ν ∧ renyiDiv 2 μ ν < ∞ ∧
      0 < maxDiv μ ν ∧ maxDiv μ ν < ∞) ∧
    (∃ μ ν : Measure Bool, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      ∀ α : ℝ≥0∞, α < 1 → renyiDiv α μ ν = ∞) := by
  refine ⟨?_, ?_⟩
  · let μ : Measure Bool := Measure.dirac true
    let ν : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
    have hν : IsProbabilityMeasure ν := ⟨by
      simp only [ν, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
      exact ENNReal.inv_two_add_inv_two⟩
    have hne : μ ≠ ν := fun heq ↦ by
      have hfalse : μ {false} = ν {false} := congrArg (fun m : Measure Bool ↦ m {false}) heq
      simp only [μ, ν, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (MeasurableSet.singleton false), mem_singleton_iff,
        Bool.true_eq_false, not_false_eq_true, indicator_of_notMem, indicator_of_mem,
        Pi.one_apply, mul_zero, mul_one, zero_add] at hfalse
      exact (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top) hfalse.symm
    have hμν : μ ≪ ν := Measure.AbsolutelyContinuous.mk fun s _ hνs ↦ by
      simp only [ν, _root_.add_apply, _root_.smul_apply, smul_eq_mul, add_eq_zero,
        mul_eq_zero, ENNReal.inv_eq_zero, ENNReal.ofNat_ne_top, false_or] at hνs
      exact hνs.1
    have hchi_lt_top : chiSqDiv μ ν < ∞ := by
      rw [chiSqDiv_of_ac hμν, lintegral_fintype, Fintype.sum_bool]
      exact ENNReal.add_lt_top.2
        ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν _),
         ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν _)⟩
    have hd2_lt_top : renyiDiv 2 μ ν < ∞ := by
      rw [renyiDiv_two, lt_top_iff_ne_top, EReal.toENNReal_ne_top_iff, ne_eq,
        ENNReal.log_eq_top_iff]
      exact (ENNReal.add_lt_top.2 ⟨hchi_lt_top, ENNReal.one_lt_top⟩).ne
    have hmax_le : maxDiv μ ν ≤ ENNReal.ofReal (Real.log 2) := by
      rw [maxDiv_le_ofReal_iff (Real.log_nonneg one_le_two), Real.exp_log zero_lt_two,
        ENNReal.ofReal_ofNat, Measure.le_iff]
      intro s hs
      simp only [μ, ν, _root_.smul_apply, _root_.add_apply, smul_eq_mul]
      calc
        Measure.dirac true s = (2 : ℝ≥0∞) * (2⁻¹ * Measure.dirac true s) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
        _ ≤ 2 * (2⁻¹ * Measure.dirac true s + 2⁻¹ * Measure.dirac false s) :=
          mul_le_mul_right le_self_add 2
    exact ⟨μ, ν, inferInstance, hν,
      pos_iff_ne_zero.2 (mt (renyiDiv_eq_zero_iff two_ne_zero).1 hne), hd2_lt_top,
      pos_iff_ne_zero.2 (mt maxDiv_eq_zero_iff.1 hne),
      hmax_le.trans_lt ENNReal.ofReal_lt_top⟩
  · refine ⟨Measure.dirac true, Measure.dirac false, inferInstance, inferInstance, fun α hα ↦ ?_⟩
    rw [renyiDiv_eq_top_iff_mutuallySingular hα]
    exact ⟨{false}, MeasurableSet.singleton false, by simp, by simp⟩

end RenyiEntropyBridgeAndWitnesses

end InformationTheory
