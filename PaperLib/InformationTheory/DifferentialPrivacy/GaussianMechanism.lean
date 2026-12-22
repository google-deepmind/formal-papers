module

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.Probability.GaussianTail.MillsRatio

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Measure-Theoretic Gaussian Mechanism for Differential Privacy

This module formalizes the scalar Gaussian mechanism for $(\varepsilon, \delta)$-differential
privacy in the small-privacy-budget regime $0 < \varepsilon \le 1$, building on the
approximate-indistinguishability framework of
`PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability`, the standard Gaussian
upper-tail function `ProbabilityTheory.gaussianQ` of
`PaperLib.Probability.GaussianTail.MillsRatio`, and Mathlib's `ProbabilityTheory.gaussianReal`:

1. **Second central moment**: exact identity
   $\int_{\mathbb{R}} (x - \mu)^2 \, d\mathcal{N}(\mu, v)(x) = v$ derived from the mean and
   variance of `ProbabilityTheory.gaussianReal`.
2. **Gaussian tail indistinguishability**: for two equal-variance real Gaussian distributions
   $\mathcal{N}(\mu_1, \sigma^2)$ and $\mathcal{N}(\mu_2, \sigma^2)$ ($\sigma > 0$,
   $\mu_1 \ne \mu_2$) and any measurable event $E \subseteq \mathbb{R}$, splitting at the
   privacy-loss threshold yields the exact tail bound
   $\mathcal{N}(\mu_1, \sigma^2)(E) \le e^\varepsilon \mathcal{N}(\mu_2, \sigma^2)(E) +
   Q(\varepsilon / a - a / 2)$ with $a = |\mu_1 - \mu_2| / \sigma$.
3. **Dwork--Roth calibration and scalar Gaussian mechanism**: for $0 < \varepsilon \le 1$,
   $\delta > 0$, and $\kappa > 0$ satisfying $2 \ln(1.25 / \delta) \le \kappa^2$, setting
   $\sigma \ge \kappa \Delta / \varepsilon$ guarantees $(\varepsilon, \delta)$-indistinguishability
   whenever $|\mu_1 - \mu_2| \le \Delta$, and $(\varepsilon, \delta)$-differential privacy for any
   scalar query of global sensitivity at most $\Delta$.
4. **Witnesses**: a positive witness on `Fin 2 → Bool` for $0 < \varepsilon \le 1$, $\delta = 1/4$,
   and $\sigma = 2 / \varepsilon$, together with a negative sharpness witness showing that the
   Dwork--Roth calibration can fail when $\varepsilon > 1$.

All declarations are proved under standard Lean axioms.

## Main declarations

- `InformationTheory.integral_sq_sub_gaussianReal`: second central moment of
  `ProbabilityTheory.gaussianReal`.
- `InformationTheory.measureReal_gaussianReal_le_exp_mul_add_gaussianQ`: eventwise
  $(\varepsilon, Q(\varepsilon / a - a / 2))$-indistinguishability inequality for equal-variance
  real Gaussian laws.
- `InformationTheory.gaussianQ_sub_le_of_kappa_sq`: Dwork--Roth tail calibration bound
  $Q(\varepsilon / a - a / 2) \le \delta$ for $\varepsilon \le 1$, $0 < \delta < 1$, $\kappa > 0$
  with $2 \ln(1.25 / \delta) \le \kappa^2$, and $0 < a \le \varepsilon / \kappa$.
- `InformationTheory.isApproxIndistinguishable_gaussianReal`: $(\varepsilon, \delta)$-approximate
  indistinguishability of equal-variance real Gaussian distributions under bounded mean shift.
- `InformationTheory.isDifferentiallyPrivate_gaussianScalar`: $(\varepsilon, \delta)$-differential
  privacy of the scalar Gaussian mechanism for bounded-sensitivity queries.
- `InformationTheory.isDifferentiallyPrivate_bool_gaussianScalar`,
  `InformationTheory.not_isDifferentiallyPrivate_bool_gaussianScalar_gt_one`: positive witness for
  $\varepsilon \in (0, 1]$ and sharpness counterexample for $\varepsilon > 1$ on `Fin 2 → Bool`.

## References

* Daniel J. Spencer, Kaiyan Shi, Emil T. Khabiboulline, Gorjan Alagic, Alexey V. Gorshkov,
  *Differentially private quantum sensor networks*, arXiv:2607.06521 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace InformationTheory

/-! ### Second central moment and Gaussian tail indistinguishability -/

/-- The second central moment $\mathbb{E}[(X - \mu)^2]$ of the real Gaussian distribution
`gaussianReal μ v` equals its variance parameter `v`. -/
theorem integral_sq_sub_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    ∫ x, (x - μ) ^ 2 ∂(gaussianReal μ v) = (v : ℝ) := by
  have h := variance_eq_integral (μ := gaussianReal μ v) measurable_id.aemeasurable
  rw [variance_id_gaussianReal] at h
  simpa [integral_id_gaussianReal] using h.symm

private lemma measureReal_gaussianReal_Ioi_eq_gaussianQ {μ σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Ioi t) =
      ProbabilityTheory.gaussianQ ((t - μ) / σ) := by
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  change (gaussianReal μ v).real (Set.Ioi t) = ProbabilityTheory.gaussianQ ((t - μ) / σ)
  have hv : v ≠ 0 := by
    intro h
    have h0 : σ ^ 2 = 0 := congrArg NNReal.toReal h
    exact hσ.ne' (sq_eq_zero_iff.mp h0)
  have hsqrt : Real.sqrt (v : ℝ) = σ := by
    simpa [v] using Real.sqrt_sq hσ.le
  rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf μ hv t, hsqrt,
    ProbabilityTheory.gaussianQ_eq_cdf_neg]
  congr 1
  ring

private lemma gaussianPDFReal_le_exp_mul_of_le {μ₁ μ₂ σ ε x t₀ : ℝ} (hσ : 0 < σ)
    (hμ : μ₂ < μ₁) (ht₀ : t₀ = (μ₁ + μ₂) / 2 + ε * σ ^ 2 / (μ₁ - μ₂)) (hx : x ≤ t₀) :
    gaussianPDFReal μ₁ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) x ≤
      Real.exp ε * gaussianPDFReal μ₂ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) x := by
  rw [gaussianPDFReal_def, gaussianPDFReal_def]
  change (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(x - μ₁) ^ 2 / (2 * σ ^ 2)) ≤
    Real.exp ε * ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
      Real.exp (-(x - μ₂) ^ 2 / (2 * σ ^ 2)))
  rw [mul_left_comm (Real.exp ε), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hdiff : 0 < μ₁ - μ₂ := sub_pos.mpr hμ
  have h2s : 0 < 2 * σ ^ 2 := by positivity
  have hid : 2 * σ ^ 2 * ε - ((x - μ₂) ^ 2 - (x - μ₁) ^ 2) = 2 * (μ₁ - μ₂) * (t₀ - x) := by
    rw [ht₀]
    field_simp [hdiff.ne']
    ring
  have hnonneg : 0 ≤ 2 * (μ₁ - μ₂) * (t₀ - x) := mul_nonneg (by positivity) (sub_nonneg.mpr hx)
  have hpoly : -(x - μ₁) ^ 2 ≤ 2 * σ ^ 2 * ε - (x - μ₂) ^ 2 := by linarith
  have hdiv : -(x - μ₁) ^ 2 / (2 * σ ^ 2) ≤ (2 * σ ^ 2 * ε - (x - μ₂) ^ 2) / (2 * σ ^ 2) :=
    div_le_div_of_nonneg_right hpoly h2s.le
  refine hdiv.trans_eq ?_
  field_simp [hσ.ne']
  ring

private lemma measureReal_gaussianReal_le_exp_mul_add_gaussianQ_of_lt {μ₁ μ₂ σ : ℝ} (ε : ℝ)
    (hσ : 0 < σ) (hμ : μ₂ < μ₁) {E : Set ℝ} (hE : MeasurableSet E) :
    (gaussianReal μ₁ (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real E ≤
      Real.exp ε * (gaussianReal μ₂ (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real E +
        ProbabilityTheory.gaussianQ (ε / (|μ₁ - μ₂| / σ) - |μ₁ - μ₂| / (2 * σ)) := by
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hv : v ≠ 0 := by
    intro h
    have h0 : σ ^ 2 = 0 := congrArg NNReal.toReal h
    exact hσ.ne' (sq_eq_zero_iff.mp h0)
  let t₀ : ℝ := (μ₁ + μ₂) / 2 + ε * σ ^ 2 / (μ₁ - μ₂)
  let E₁ : Set ℝ := E ∩ Set.Iic t₀
  let E₂ : Set ℝ := E ∩ Set.Ioi t₀
  have hE₁ : MeasurableSet E₁ := hE.inter measurableSet_Iic
  have hE₂ : MeasurableSet E₂ := hE.inter measurableSet_Ioi
  have hdisj : Disjoint E₁ E₂ :=
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ not_lt_of_ge hx₁.2 hx₂.2
  have hEq : E = E₁ ∪ E₂ := by
    ext x
    simp only [E₁, E₂, Set.mem_union, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi]
    constructor
    · intro hx
      rcases le_or_gt x t₀ with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hsplit : (gaussianReal μ₁ v).real E =
      (gaussianReal μ₁ v).real E₁ + (gaussianReal μ₁ v).real E₂ := by
    rw [hEq, measureReal_union hdisj hE₂]
  have hreal_int : ∀ m : ℝ, ∀ s : Set ℝ, MeasurableSet s →
      (gaussianReal m v).real s = ∫ x in s, gaussianPDFReal m v x := by
    intro m s hs
    rw [measureReal_def, gaussianReal_apply_eq_integral m hv,
      ENNReal.toReal_ofReal (setIntegral_nonneg hs fun _ _ ↦ gaussianPDFReal_nonneg m v _)]
  have h1 : (gaussianReal μ₁ v).real E₁ ≤ Real.exp ε * (gaussianReal μ₂ v).real E := by
    rw [hreal_int μ₁ E₁ hE₁]
    have hmono : ∫ x in E₁, gaussianPDFReal μ₁ v x ≤
        ∫ x in E₁, Real.exp ε * gaussianPDFReal μ₂ v x :=
      setIntegral_mono_on (integrable_gaussianPDFReal μ₁ v).integrableOn
        ((integrable_gaussianPDFReal μ₂ v).const_mul (Real.exp ε)).integrableOn hE₁
        fun x hx ↦ gaussianPDFReal_le_exp_mul_of_le hσ hμ rfl hx.2
    rw [integral_const_mul, ← hreal_int μ₂ E₁ hE₁] at hmono
    exact hmono.trans
      (mul_le_mul_of_nonneg_left (measureReal_mono Set.inter_subset_left) (Real.exp_pos ε).le)
  have h2 : (gaussianReal μ₁ v).real E₂ ≤
      ProbabilityTheory.gaussianQ (ε / (|μ₁ - μ₂| / σ) - |μ₁ - μ₂| / (2 * σ)) := by
    have hmono : (gaussianReal μ₁ v).real E₂ ≤ (gaussianReal μ₁ v).real (Set.Ioi t₀) :=
      measureReal_mono Set.inter_subset_right
    have hioi : (gaussianReal μ₁ v).real (Set.Ioi t₀) =
        ProbabilityTheory.gaussianQ ((t₀ - μ₁) / σ) :=
      measureReal_gaussianReal_Ioi_eq_gaussianQ hσ t₀
    rw [hioi] at hmono
    have hdiff : 0 < μ₁ - μ₂ := sub_pos.mpr hμ
    have harg : (t₀ - μ₁) / σ = ε / (|μ₁ - μ₂| / σ) - |μ₁ - μ₂| / (2 * σ) := by
      rw [abs_of_pos hdiff]
      dsimp only [t₀]
      field_simp [hσ.ne', hdiff.ne']
      ring
    rwa [harg] at hmono
  change (gaussianReal μ₁ v).real E ≤ Real.exp ε * (gaussianReal μ₂ v).real E +
    ProbabilityTheory.gaussianQ (ε / (|μ₁ - μ₂| / σ) - |μ₁ - μ₂| / (2 * σ))
  linarith

/-- Gaussian tail indistinguishability lemma: for $\sigma > 0$, $\mu_1 \ne \mu_2$, $\varepsilon \in
\mathbb{R}$, and any measurable set $E \subseteq \mathbb{R}$,
$\mathcal{N}(\mu_1, \sigma^2)(E) \le e^\varepsilon \mathcal{N}(\mu_2, \sigma^2)(E) +
Q(\varepsilon / a - a / 2)$, where $a = |\mu_1 - \mu_2| / \sigma$. -/
theorem measureReal_gaussianReal_le_exp_mul_add_gaussianQ {μ₁ μ₂ σ : ℝ} (ε : ℝ) (hσ : 0 < σ)
    (hne : μ₁ ≠ μ₂) {E : Set ℝ} (hE : MeasurableSet E) :
    (gaussianReal μ₁ ⟨σ ^ 2, sq_nonneg σ⟩).real E ≤
      Real.exp ε * (gaussianReal μ₂ ⟨σ ^ 2, sq_nonneg σ⟩).real E +
        ProbabilityTheory.gaussianQ (ε / (|μ₁ - μ₂| / σ) - |μ₁ - μ₂| / (2 * σ)) := by
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  change (gaussianReal μ₁ v).real E ≤ Real.exp ε * (gaussianReal μ₂ v).real E +
    ProbabilityTheory.gaussianQ (ε / (|μ₁ - μ₂| / σ) - |μ₁ - μ₂| / (2 * σ))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let E' : Set ℝ := (fun x : ℝ ↦ -x) ⁻¹' E
    have hE' : MeasurableSet E' := measurable_neg hE
    have hspec :=
      measureReal_gaussianReal_le_exp_mul_add_gaussianQ_of_lt ε hσ (neg_lt_neg hlt) hE'
    have hm1 : (gaussianReal (-μ₁) v).real E' = (gaussianReal μ₁ v).real E := by
      rw [← map_measureReal_apply measurable_neg hE, gaussianReal_map_neg, neg_neg]
    have hm2 : (gaussianReal (-μ₂) v).real E' = (gaussianReal μ₂ v).real E := by
      rw [← map_measureReal_apply measurable_neg hE, gaussianReal_map_neg, neg_neg]
    have habs : |-μ₁ - -μ₂| = |μ₁ - μ₂| := by
      rw [show -μ₁ - -μ₂ = -(μ₁ - μ₂) by ring, abs_neg]
    rwa [hm1, hm2, habs] at hspec
  · exact measureReal_gaussianReal_le_exp_mul_add_gaussianQ_of_lt ε hσ hgt hE

/-! ### Dwork--Roth calibration, Gaussian indistinguishability, and mechanism privacy -/

/-- Dwork--Roth Gaussian tail calibration: if $\varepsilon \le 1$, $0 < \delta < 1$,
$\kappa > 0$ satisfies $2 \ln(1.25 / \delta) \le \kappa^2$, and $0 < a \le \varepsilon / \kappa$
(which in particular forces $0 < \varepsilon$), then $Q(\varepsilon / a - a / 2) \le \delta$. -/
theorem gaussianQ_sub_le_of_kappa_sq {ε δ κ a : ℝ} (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hδ1 : δ < 1) (hκ : 0 < κ) (hκ2 : 2 * Real.log (1.25 / δ) ≤ κ ^ 2) (ha : 0 < a)
    (ha_le : a ≤ ε / κ) :
    ProbabilityTheory.gaussianQ (ε / a - a / 2) ≤ δ := by
  have hka : κ ≤ ε / a := (le_div_iff₀ ha).mpr (by have := (le_div_iff₀ hκ).mp ha_le; linarith)
  have ha_inv : a ≤ 1 / κ := ha_le.trans (div_le_div_of_nonneg_right hε1 hκ.le)
  have ha2 : a / 2 ≤ 1 / (2 * κ) :=
    (div_le_div_of_nonneg_right ha_inv zero_le_two).trans_eq (by rw [div_div, mul_comm])
  have harg : κ - 1 / (2 * κ) ≤ ε / a - a / 2 := by linarith
  have hq_mono : ProbabilityTheory.gaussianQ (ε / a - a / 2) ≤
      ProbabilityTheory.gaussianQ (κ - 1 / (2 * κ)) :=
    ProbabilityTheory.antitone_gaussianQ harg
  by_cases hκ_half : 1 / 2 ≤ κ ^ 2
  · have hnonneg : 0 ≤ κ - 1 / (2 * κ) := by
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      linarith
    have hch := ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two hnonneg
    have hsq : (κ - 1 / (2 * κ)) ^ 2 = κ ^ 2 - 1 + (1 / (2 * κ)) ^ 2 := by
      field_simp [hκ.ne']
      ring
    have hexp_arg : -((κ - 1 / (2 * κ)) ^ 2) / 2 ≤ 1 / 2 - κ ^ 2 / 2 := by
      linarith [sq_nonneg (1 / (2 * κ))]
    have hexp_le : Real.exp (-((κ - 1 / (2 * κ)) ^ 2) / 2) ≤
        Real.exp (1 / 2) * Real.exp (-κ ^ 2 / 2) := by
      rw [← Real.exp_add, show 1 / 2 + -κ ^ 2 / 2 = 1 / 2 - κ ^ 2 / 2 by ring]
      exact Real.exp_le_exp.mpr hexp_arg
    have hexp_half : Real.exp (1 / 2) < 2 := by
      have hexp_sq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [hexp_sq]; linarith [Real.exp_one_lt_d9])
    have hexp_kappa : 1.25 * Real.exp (-κ ^ 2 / 2) ≤ δ := by
      have hlog : Real.log (1.25 / δ) ≤ κ ^ 2 / 2 := by linarith
      have h1 : 1.25 / δ ≤ Real.exp (κ ^ 2 / 2) := by
        rw [← Real.exp_log (div_pos (by norm_num) hδ)]
        exact Real.exp_le_exp.mpr hlog
      have hpos : 0 < δ * Real.exp (-κ ^ 2 / 2) := by positivity
      have h2 := mul_le_mul_of_nonneg_right h1 hpos.le
      have hlhs : 1.25 / δ * (δ * Real.exp (-κ ^ 2 / 2)) = 1.25 * Real.exp (-κ ^ 2 / 2) := by
        field_simp [hδ.ne']
      have hrhs : Real.exp (κ ^ 2 / 2) * (δ * Real.exp (-κ ^ 2 / 2)) = δ := by
        rw [mul_left_comm, ← Real.exp_add, show κ ^ 2 / 2 + -κ ^ 2 / 2 = 0 by ring, Real.exp_zero,
          mul_one]
      rwa [hlhs, hrhs] at h2
    have hbound : (1 / 2) * Real.exp (-((κ - 1 / (2 * κ)) ^ 2) / 2) ≤ δ := by
      have hexp_pos : 0 < Real.exp (-κ ^ 2 / 2) := Real.exp_pos _
      calc
        (1 / 2) * Real.exp (-((κ - 1 / (2 * κ)) ^ 2) / 2)
            ≤ (1 / 2) * (Real.exp (1 / 2) * Real.exp (-κ ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left hexp_le (by norm_num)
        _ ≤ (1 / 2) * (2 * Real.exp (-κ ^ 2 / 2)) := by
          gcongr
        _ = Real.exp (-κ ^ 2 / 2) := by ring
        _ ≤ 1.25 * Real.exp (-κ ^ 2 / 2) := by linarith
        _ ≤ δ := hexp_kappa
    exact hq_mono.trans (hch.trans hbound)
  · have hκ2_lt : κ ^ 2 < 1 / 2 := lt_of_not_ge hκ_half
    have hlog_lt : Real.log (1.25 / δ) < 1 / 4 := by linarith
    have hexp_lt : 1.25 / δ < Real.exp (1 / 4) := by
      rw [← Real.exp_log (div_pos (by norm_num) hδ)]
      exact Real.exp_lt_exp.mpr hlog_lt
    have hδ_gt : 15 / 16 < δ := by
      have h1 : 1.25 < Real.exp (1 / 4) * δ := (div_lt_iff₀ hδ).mp hexp_lt
      have h34 : 3 / 4 ≤ Real.exp (-1 / 4) := by linarith [Real.add_one_le_exp (-1 / 4 : ℝ)]
      have h2 := mul_lt_mul_of_pos_right h1 (Real.exp_pos (-1 / 4 : ℝ))
      have hrhs : Real.exp (1 / 4) * δ * Real.exp (-1 / 4) = δ := by
        rw [mul_right_comm, ← Real.exp_add, show (1 / 4 : ℝ) + -1 / 4 = 0 by ring, Real.exp_zero,
          one_mul]
      rw [hrhs] at h2
      have h3 : (15 : ℝ) / 16 ≤ 1.25 * Real.exp (-1 / 4) := by linarith
      exact h3.trans_lt h2
    have h54 : (5 / 4 : ℝ) < 1.25 / δ := (lt_div_iff₀ hδ).mpr (by linarith)
    have hlog54 : (1 / 5 : ℝ) ≤ Real.log (5 / 4) := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
      linarith
    have hlog_lb : (1 / 5 : ℝ) < Real.log (1.25 / δ) :=
      hlog54.trans_lt (Real.log_lt_log (by norm_num) h54)
    have hκ2_lb : 2 / 5 < κ ^ 2 := by linarith
    have hκ_lb : 3 / 5 < κ :=
      lt_of_pow_lt_pow_left₀ 2 hκ.le (by norm_num; linarith)
    have harg_gt : -1 / 4 < κ - 1 / (2 * κ) := by
      have h1 : 1 / (2 * κ) < κ + 1 / 4 := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
      linarith
    have hq_ub : ProbabilityTheory.gaussianQ (-1 / 4) ≤ 3 / 4 := by
      rw [ProbabilityTheory.gaussianQ_eq_half_sub_intervalIntegral, intervalIntegral.integral_symm]
      have hint_le : ∫ u in (-1 / 4 : ℝ)..0, Real.exp (-u ^ 2 / 2) ≤ 1 / 4 := by
        have hcont : Continuous (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) := by fun_prop
        have hle : ∫ u in (-1 / 4 : ℝ)..0, Real.exp (-u ^ 2 / 2) ≤
            ∫ _ in (-1 / 4 : ℝ)..0, (1 : ℝ) :=
          intervalIntegral.integral_mono_on (by norm_num)
            (hcont.intervalIntegrable (-1 / 4) 0) intervalIntegrable_const
            fun u _ ↦ Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
        exact hle.trans_eq (by simp; norm_num)
      have hint_nn : 0 ≤ ∫ u in (-1 / 4 : ℝ)..0, Real.exp (-u ^ 2 / 2) :=
        intervalIntegral.integral_nonneg (by norm_num) fun u _ ↦ (Real.exp_pos _).le
      have hsqrt_le : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi]))
      have hprod : (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in (-1 / 4 : ℝ)..0, Real.exp (-u ^ 2 / 2) ≤
          1 / 4 := by
        simpa using mul_le_mul hsqrt_le hint_le hint_nn zero_le_one
      linarith
    exact hq_mono.trans ((ProbabilityTheory.strictAnti_gaussianQ harg_gt).le.trans
      (hq_ub.trans (by linarith)))

/-- Gaussian $(\varepsilon, \delta)$-indistinguishability: for $|\mu_1 - \mu_2| \le \Delta$ with
$\Delta > 0$, $0 < \varepsilon \le 1$, $\delta > 0$, $\kappa > 0$ satisfying
$2 \ln(1.25 / \delta) \le \kappa^2$, and $\sigma \ge \kappa \Delta / \varepsilon$, the Gaussian
laws $\mathcal{N}(\mu_1, \sigma^2)$ and $\mathcal{N}(\mu_2, \sigma^2)$ are
$(\varepsilon, \delta)$-indistinguishable. -/
theorem isApproxIndistinguishable_gaussianReal {μ₁ μ₂ Δ ε δ κ σ : ℝ}
    (hμ : |μ₁ - μ₂| ≤ Δ) (hΔ : 0 < Δ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hκ : 0 < κ) (hκ2 : 2 * Real.log (1.25 / δ) ≤ κ ^ 2) (hσ : κ * Δ / ε ≤ σ) :
    IsApproxIndistinguishable ε δ
      (gaussianReal μ₁ ⟨σ ^ 2, sq_nonneg σ⟩)
      (gaussianReal μ₂ ⟨σ ^ 2, sq_nonneg σ⟩) := by
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  change IsApproxIndistinguishable ε δ (gaussianReal μ₁ v) (gaussianReal μ₂ v)
  have hσ_pos : 0 < σ := lt_of_lt_of_le (by positivity) hσ
  have hone : ∀ m₁ m₂ : ℝ, |m₁ - m₂| ≤ Δ → ∀ E : Set ℝ, MeasurableSet E →
      (gaussianReal m₁ v).real E ≤ Real.exp ε * (gaussianReal m₂ v).real E + δ := by
    intro m₁ m₂ hm_abs E hE
    by_cases hδ1 : 1 ≤ δ
    · have hm1 : (gaussianReal m₁ v).real E ≤ 1 :=
        (measureReal_mono (Set.subset_univ E)).trans_eq probReal_univ
      have hm2 : 0 ≤ Real.exp ε * (gaussianReal m₂ v).real E :=
        mul_nonneg (Real.exp_pos ε).le measureReal_nonneg
      linarith
    · push Not at hδ1
      by_cases hm : m₁ = m₂
      · subst hm
        exact (approxIndistinguishableReal_refl hε.le hδ.le measureReal_nonneg).1
      · have ha_pos : 0 < |m₁ - m₂| / σ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hm)) hσ_pos
        have ha_le : |m₁ - m₂| / σ ≤ ε / κ := by
          rw [div_le_div_iff₀ hσ_pos hκ]
          have hκεσ : κ * Δ ≤ ε * σ := by
            have := (div_le_iff₀ hε).mp hσ
            linarith
          have hmk : |m₁ - m₂| * κ ≤ Δ * κ := mul_le_mul_of_nonneg_right hm_abs hκ.le
          linarith
        have htail := measureReal_gaussianReal_le_exp_mul_add_gaussianQ ε hσ_pos hm hE
        change (gaussianReal m₁ v).real E ≤ Real.exp ε * (gaussianReal m₂ v).real E +
          ProbabilityTheory.gaussianQ (ε / (|m₁ - m₂| / σ) - |m₁ - m₂| / (2 * σ)) at htail
        have hq := gaussianQ_sub_le_of_kappa_sq hε1 hδ hδ1 hκ hκ2 ha_pos ha_le
        rw [div_div, mul_comm σ 2] at hq
        exact htail.trans (by gcongr)
  rw [isApproxIndistinguishable_iff_forall]
  intro E hE
  rw [approxIndistinguishableReal_iff]
  exact ⟨hone μ₁ μ₂ hμ E hE, hone μ₂ μ₁ (by rwa [abs_sub_comm]) E hE⟩

/-- Scalar Gaussian mechanism: if $q : (\mathrm{Fin}\,n \to Z) \to \mathbb{R}$ has global
sensitivity at most $\Delta > 0$, $0 < \varepsilon \le 1$, $\delta > 0$, $\kappa > 0$ satisfies
$2 \ln(1.25 / \delta) \le \kappa^2$, and $\sigma \ge \kappa \Delta / \varepsilon$, then
$x \mapsto \mathcal{N}(q(x), \sigma^2)$ is $(\varepsilon, \delta)$-differentially private. -/
theorem isDifferentiallyPrivate_gaussianScalar {Z : Type*} {n : ℕ} {q : (Fin n → Z) → ℝ}
    {Δ ε δ κ σ : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hκ : 0 < κ)
    (hκ2 : 2 * Real.log (1.25 / δ) ≤ κ ^ 2) (hσ : κ * Δ / ε ≤ σ)
    (hq : ∀ x x' : Fin n → Z, AdjacentDatasets x x' → |q x - q x'| ≤ Δ) :
    IsDifferentiallyPrivate (fun x ↦ gaussianReal (q x) ⟨σ ^ 2, sq_nonneg σ⟩) ε δ := by
  rw [isDifferentiallyPrivate_iff]
  intro x x' hAdj
  exact isApproxIndistinguishable_gaussianReal (hq x x' hAdj) hΔ hε hε1 hδ hκ hκ2 hσ

/-! ### Positive and negative Gaussian privacy witnesses on `Bool` -/

private lemma two_mul_log_five_lt_four :
    2 * Real.log (1.25 / (1 / 4 : ℝ)) < (2 : ℝ) ^ 2 := by
  rw [show (1.25 : ℝ) / (1 / 4 : ℝ) = 5 by norm_num]
  have h5 : (5 : ℝ) < Real.exp 2 := by
    have hexp1 : (2.5 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    nlinarith
  have hlog5 : Real.log 5 < 2 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr h5
  linarith

/-- Positive witness: on `Fin 2 → Bool`, the first-coordinate indicator query $x \mapsto
\mathbf{1}_{x(0)}$ perturbed by Gaussian noise of standard deviation $2 / \varepsilon$
($0 < \varepsilon \le 1$) is $(\varepsilon, 1 / 4)$-differentially private. -/
lemma isDifferentiallyPrivate_bool_gaussianScalar {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    IsDifferentiallyPrivate
      (fun (x : Fin 2 → Bool) ↦
        gaussianReal (if x 0 then (1 : ℝ) else 0) ⟨(2 / ε) ^ 2, sq_nonneg _⟩)
      ε (1 / 4) := by
  refine isDifferentiallyPrivate_gaussianScalar zero_lt_one hε hε1 (by norm_num) (by norm_num)
    two_mul_log_five_lt_four.le (by rw [mul_one]) fun x x' _ ↦ ?_
  cases x 0 <;> cases x' 0 <;> norm_num

/-- Negative sharpness witness: when $\varepsilon > 1$, the Dwork--Roth noise calibration
$\sigma = \kappa \Delta / \varepsilon$ with $2 \ln(1.25 / \delta) < \kappa^2$ can fail
$(\varepsilon, \delta)$-differential privacy. On `Fin 2 → Bool` with $\Delta = 1$,
$\delta = 1 / 4$, $\kappa = 2$, $\varepsilon = 16 > 1$, and $\sigma = 1 / 8$, the Gaussian
mechanism fails $(16, 1 / 4)$-differential privacy. -/
lemma not_isDifferentiallyPrivate_bool_gaussianScalar_gt_one :
    (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧
      2 * Real.log (1.25 / (1 / 4 : ℝ)) < (2 : ℝ) ^ 2 ∧
      ¬ IsDifferentiallyPrivate
        (fun x : Fin 2 → Bool ↦
          gaussianReal (if x 0 then (1 : ℝ) else 0) ⟨(1 / 8 : ℝ) ^ 2, sq_nonneg _⟩)
        16 (1 / 4) := by
  refine ⟨by norm_num, by norm_num, by norm_num, two_mul_log_five_lt_four, fun hDP ↦ ?_⟩
  let x : Fin 2 → Bool := fun _ ↦ true
  let x' : Fin 2 → Bool := Function.update x 0 false
  have hInd := ((isDifferentiallyPrivate_iff _ _ _).mp hDP x x'
    (adjacentDatasets_update x 0 false)).approxIndistinguishableReal
    (measurableSet_Ioi (a := (1 : ℝ)))
  have hle := hInd.1
  simp only [x, x', Function.update_self, ↓reduceIte, Bool.false_eq_true] at hle
  have h18 : (0 : ℝ) < 1 / 8 := by norm_num
  have hx1 : (gaussianReal (1 : ℝ) ⟨(1 / 8 : ℝ) ^ 2, sq_nonneg _⟩).real (Set.Ioi 1) = 1 / 2 := by
    rw [measureReal_gaussianReal_Ioi_eq_gaussianQ h18]
    simp
  have hx0 : (gaussianReal (0 : ℝ) ⟨(1 / 8 : ℝ) ^ 2, sq_nonneg _⟩).real (Set.Ioi 1) =
      ProbabilityTheory.gaussianQ 8 := by
    rw [measureReal_gaussianReal_Ioi_eq_gaussianQ h18]
    norm_num
  rw [hx1, hx0] at hle
  have hq8 : ProbabilityTheory.gaussianQ 8 ≤ (1 / 2) * Real.exp (-32) := by
    have hch :=
      ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two (by norm_num : (0 : ℝ) ≤ 8)
    norm_num at hch
    exact hch
  have hexp_mul : Real.exp 16 * ProbabilityTheory.gaussianQ 8 ≤ (1 / 2) * Real.exp (-16) := by
    have h1 := mul_le_mul_of_nonneg_left hq8 (Real.exp_pos 16).le
    have h2 : Real.exp 16 * ((1 / 2) * Real.exp (-32)) = (1 / 2) * Real.exp (-16) := by
      rw [mul_left_comm, ← Real.exp_add]
      norm_num
    exact h1.trans_eq h2
  have hexp_neg16 : Real.exp (-16) ≤ 1 / 17 := by
    have h17 : (17 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
    have hprod : Real.exp 16 * Real.exp (-16) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hpos : 0 < Real.exp (-16) := Real.exp_pos (-16)
    nlinarith
  linarith

end InformationTheory
