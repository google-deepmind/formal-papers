module

public import PaperLib.Analysis.LaplaceTransform.ExponentialConvex.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.ContinuousMap.CompactlySupported

import PaperLib.Analysis.LaplaceTransform.ExponentialConvex.HankelIntegral
import PaperLib.Analysis.LaplaceTransform.ExponentialConvex.PositiveDistribution
import PaperLib.Analysis.LaplaceTransform.ExponentialConvex.StieltjesMoment
import PaperLib.Analysis.LaplaceTransform.ExponentialConvex.WeightedCutoff
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Widder's Representation Theorem for Exponentially Convex Functions on $(0, \infty)$

This module proves bilateral Laplace measure uniqueness, holomorphic extension of bilateral Laplace
integrals to vertical strips and the open right half-plane, and Widder's 1934 representation
theorem characterizing continuous exponentially convex functions on $(0, \infty)$ as bilateral
Laplace transforms of unique positive Borel measures on $\mathbb{R}$.

## Main declarations

- `differentiableOn_bilateralLaplace_strip`, `analyticOnNhd_bilateralLaplace_rightHalfPlane`:
  holomorphicity and analyticity of $z \mapsto \int_{\mathbb{R}} e^{-z x}\,d\mu(x)$ on open
  vertical strips $\{z \in \mathbb{C} \mid a < \mathrm{Re} z < b\}$ and on
  $\{z \in \mathbb{C} \mid 0 < \mathrm{Re} z\}$.
- `eq_of_bilateralLaplace_eq_on_Ioo`, `eq_of_bilateralLaplace_eq_on_Ioi`: uniqueness of Borel
  measures on $\mathbb{R}$ whose bilateral Laplace transforms agree on a nonempty open interval
  $(a, b)$ or on $(0, \infty)$.
- `existsUnique_measure_of_isRealExponentiallyConvexOnIoi`,
  `existsUnique_measure_of_isExponentiallyConvexOnIoi`,
  `isRealExponentiallyConvexOnIoi_iff_exists_representingMeasure`,
  `isExponentiallyConvexOnIoi_iff_exists_representingMeasure`,
  `tfae_isExponentiallyConvexOnIoi`: Widder's representation theorem and
  equivalence between discrete exponential convexity, continuous/smooth Hankel form positivity,
  and bilateral Laplace representation on $(0, \infty)$.

## References

* João Fontinha, Jorge Buescu, Jaouen Ramalho, *Laplace measure transitions and ghosts for
  meromorphic functions*, arXiv:2604.04162 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

section BilateralLaplaceStrip

open Set Filter MeasureTheory
open scoped ENNReal

/-- Any Borel measure $\mu$ on $\mathbb{R}$ for which $x \mapsto e^{-t_0 x}$ is $\mu$-integrable at
some $t_0 \in \mathbb{R}$ is automatically locally finite (`IsLocallyFiniteMeasure` on $\mu$). -/
theorem isLocallyFiniteMeasure_of_integrable_exp_neg {μ : Measure ℝ} {t₀ : ℝ}
    (ht₀ : Integrable (fun x : ℝ ↦ Real.exp (-t₀ * x)) μ) :
    IsLocallyFiniteMeasure μ := by
  refine ⟨fun x₀ ↦ ⟨Icc (x₀ - 1) (x₀ + 1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩⟩
  let C₀ : ℝ := Real.exp (|t₀| * (|x₀| + 1))
  have hle : ∀ x ∈ Icc (x₀ - 1) (x₀ + 1), (1 : ℝ≥0∞) ≤
      ENNReal.ofReal (C₀ * Real.exp (-t₀ * x)) := by
    intro x hx
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp [C₀]
    rw [← Real.exp_add, Real.one_le_exp_iff]
    have habs_x : |x| ≤ |x₀| + 1 := by
      rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;>
        rcases abs_cases x₀ with ⟨h0, _⟩ | ⟨h0, _⟩ <;> linarith [hx.1, hx.2]
    have hmul : -(|t₀| * |x|) ≤ -t₀ * x := by
      have := neg_abs_le (-t₀ * x)
      rwa [abs_mul, abs_neg] at this
    nlinarith [abs_nonneg t₀]
  have h1 : μ (Icc (x₀ - 1) (x₀ + 1)) = ∫⁻ _ in Icc (x₀ - 1) (x₀ + 1), (1 : ℝ≥0∞) ∂μ := by
    simp
  rw [h1]
  refine (setLIntegral_mono' measurableSet_Icc hle).trans_lt ?_
  refine (setLIntegral_le_lintegral _ _).trans_lt ?_
  have hint := (ht₀.const_mul C₀).2
  rw [hasFiniteIntegral_iff_eNorm] at hint
  have heq : (fun x : ℝ ↦ ENNReal.ofReal (C₀ * Real.exp (-t₀ * x))) =
      fun x : ℝ ↦ ‖C₀ * Real.exp (-t₀ * x)‖ₑ :=
    funext fun x ↦ (Real.eNorm_eq_ofReal (by dsimp [C₀]; positivity)).symm
  rwa [heq]

/-- Pointwise bound $e^{-\sigma x} \le e^{-a x} + e^{-b x}$ for all $x \in \mathbb{R}$ whenever
$a \le \sigma \le b$. -/
theorem bilateral_exp_neg_mul_le_add_of_mem_Icc {a b σ : ℝ} (ha : a ≤ σ) (hb : σ ≤ b) (x : ℝ) :
    Real.exp (-σ * x) ≤ Real.exp (-a * x) + Real.exp (-b * x) := by
  rcases le_total 0 x with hx | hx
  · exact (Real.exp_le_exp.mpr (by nlinarith)).trans
      (le_add_of_nonneg_right (Real.exp_nonneg _))
  · exact (Real.exp_le_exp.mpr (by nlinarith)).trans
      (le_add_of_nonneg_left (Real.exp_nonneg _))

/-- Continuity on $(a, b)$ of the real bilateral Laplace integral
$t \mapsto \int_{\mathbb{R}} e^{-t x}\,d\mu(x)$ when $x \mapsto e^{-a x}$ and $x \mapsto e^{-b x}$
are $\mu$-integrable. -/
theorem continuousOn_bilateralLaplace_Ioo {μ : Measure ℝ} {a b : ℝ}
    (ha : Integrable (fun x : ℝ ↦ Real.exp (-a * x)) μ)
    (hb : Integrable (fun x : ℝ ↦ Real.exp (-b * x)) μ) :
    ContinuousOn (fun t : ℝ ↦ ∫ x : ℝ, Real.exp (-t * x) ∂μ) (Ioo a b) := by
  intro t₀ ht₀
  refine ContinuousAt.continuousWithinAt ?_
  refine continuousAt_of_dominated
    (bound := fun x : ℝ ↦ Real.exp (-a * x) + Real.exp (-b * x)) ?_ ?_ (ha.add hb) ?_
  · exact Eventually.of_forall fun t ↦
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhds ht₀.1 ht₀.2] with t ht
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact bilateral_exp_neg_mul_le_add_of_mem_Icc ht.1.le ht.2.le x
  · exact ae_of_all _ fun x ↦
      Real.continuous_exp.comp (continuous_id.neg.mul continuous_const) |>.continuousAt

/-- Complex differentiability of `complexTwoSidedLaplace` on the open vertical strip
$\{z \in \mathbb{C} \mid a < \mathrm{Re}\, z < b\}$ when $x \mapsto e^{-a x}$ and
$x \mapsto e^{-b x}$ are $\mu$-integrable. -/
theorem differentiableOn_bilateralLaplace_strip {μ : Measure ℝ} {a b : ℝ}
    (ha : Integrable (fun x : ℝ ↦ Real.exp (-a * x)) μ)
    (hb : Integrable (fun x : ℝ ↦ Real.exp (-b * x)) μ) :
    DifferentiableOn ℂ (complexTwoSidedLaplace μ) {z : ℂ | a < z.re ∧ z.re < b} := by
  rw [complexTwoSidedLaplace_def]
  intro z₀ ⟨hz₀_a, hz₀_b⟩
  let a₁ : ℝ := (a + z₀.re) / 2
  let b₁ : ℝ := (z₀.re + b) / 2
  have ha_int : Integrable (fun x : ℝ ↦ (1 + |x|) ^ (-(0 : ℝ)) * Real.exp (-a * x)) μ := by
    simpa using ha
  have hb_int : Integrable (fun x : ℝ ↦ (1 + |x|) ^ (-(0 : ℝ)) * Real.exp (-b * x)) μ := by
    simpa using hb
  have hdom_a₁ : Integrable (fun x : ℝ ↦ (1 + |x|) ^ (1 : ℝ) * Real.exp (-a₁ * x)) μ :=
    integrable_rpow_one_add_abs_mul_exp_of_endpoints ha_int hb_int
      (by dsimp [a₁]; linarith) (by dsimp [a₁]; linarith) 1
  have hdom_b₁ : Integrable (fun x : ℝ ↦ (1 + |x|) ^ (1 : ℝ) * Real.exp (-b₁ * x)) μ :=
    integrable_rpow_one_add_abs_mul_exp_of_endpoints ha_int hb_int
      (by dsimp [b₁]; linarith) (by dsimp [b₁]; linarith) 1
  let bound : ℝ → ℝ := fun x ↦
    (1 + |x|) ^ (1 : ℝ) * Real.exp (-a₁ * x) + (1 + |x|) ^ (1 : ℝ) * Real.exp (-b₁ * x)
  let s : Set ℂ := {w : ℂ | a₁ < w.re ∧ w.re < b₁}
  have hs_open : IsOpen s :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hs_nhds : s ∈ nhds z₀ :=
    hs_open.mem_nhds ⟨by dsimp [a₁]; linarith, by dsimp [b₁]; linarith⟩
  have hFz₀_int : Integrable (fun x : ℝ ↦ Complex.exp (-z₀ * (x : ℂ))) μ := by
    refine (ha.add hb).mono'
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Complex.norm_exp, show (-z₀ * (x : ℂ)).re = -z₀.re * x by simp]
    exact bilateral_exp_neg_mul_le_add_of_mem_Icc hz₀_a.le hz₀_b.le x
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
    (Eventually.of_forall fun z ↦
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
    hFz₀_int
    (F' := fun z x ↦ -(x : ℂ) * Complex.exp (-z * (x : ℂ)))
    ((continuous_neg.comp Complex.continuous_ofReal).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
    (ae_of_all _ fun x z ⟨hza₁, hzb₁⟩ ↦ by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
        show (-z * (x : ℂ)).re = -z.re * x by simp]
      have h1 : |x| ≤ (1 + |x|) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
      have h2 := bilateral_exp_neg_mul_le_add_of_mem_Icc hza₁.le hzb₁.le x
      dsimp [bound]
      rw [← mul_add]
      exact mul_le_mul h1 h2 (Real.exp_nonneg _) (by positivity))
    (hdom_a₁.add hdom_b₁)
    (ae_of_all _ fun x z _ ↦ by
      have hd : HasDerivAt (fun w : ℂ ↦ -w * (x : ℂ)) (-(1 : ℂ) * (x : ℂ)) z :=
        (hasDerivAt_id z).neg.mul_const (x : ℂ)
      simpa [mul_comm] using hd.cexp)).2
  exact hderiv.differentiableAt.differentiableWithinAt

/-- Analyticity of `complexTwoSidedLaplace` on the open vertical strip
$\{z \in \mathbb{C} \mid a < \mathrm{Re}\, z < b\}$. -/
theorem analyticOnNhd_bilateralLaplace_strip {μ : Measure ℝ} {a b : ℝ}
    (ha : Integrable (fun x : ℝ ↦ Real.exp (-a * x)) μ)
    (hb : Integrable (fun x : ℝ ↦ Real.exp (-b * x)) μ) :
    AnalyticOnNhd ℂ (complexTwoSidedLaplace μ) {z : ℂ | a < z.re ∧ z.re < b} :=
  (differentiableOn_bilateralLaplace_strip ha hb).analyticOnNhd
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const))

/-- Analyticity of `complexTwoSidedLaplace` on the open right half-plane
$\{z \in \mathbb{C} \mid 0 < \mathrm{Re}\, z\}$ whenever $x \mapsto e^{-t x}$ is $\mu$-integrable
for all $t > 0$. -/
theorem analyticOnNhd_bilateralLaplace_rightHalfPlane {μ : Measure ℝ}
    (hint : ∀ t > (0 : ℝ), Integrable (fun x : ℝ ↦ Real.exp (-t * x)) μ) :
    AnalyticOnNhd ℂ (complexTwoSidedLaplace μ) {z : ℂ | 0 < z.re} := by
  refine DifferentiableOn.analyticOnNhd (fun z₀ hz₀ ↦ ?_)
    (isOpen_lt continuous_const Complex.continuous_re)
  have hz₀_pos : 0 < z₀.re := mem_ofPred.mp hz₀
  let a : ℝ := z₀.re / 2
  let b : ℝ := z₀.re + 1
  have hdiff := differentiableOn_bilateralLaplace_strip (hint a (half_pos hz₀_pos))
    (hint b (by dsimp [b]; linarith)) z₀ ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hopen : IsOpen {z : ℂ | a < z.re ∧ z.re < b} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  exact (hdiff.differentiableAt
    (hopen.mem_nhds ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩)).differentiableWithinAt

/-- **Uniqueness of bilateral Laplace measures on an open interval $(a, b)$**: if two Borel
measures $\mu, \nu$ on $\mathbb{R}$ integrate $x \mapsto e^{-a x}$ and $x \mapsto e^{-b x}$ for
some $a < b$, and $\int_{\mathbb{R}} e^{-t x}\,d\mu(x) = \int_{\mathbb{R}} e^{-t x}\,d\nu(x)$ for
all $t \in (a, b)$, then $\mu = \nu$. -/
theorem eq_of_bilateralLaplace_eq_on_Ioo {μ ν : Measure ℝ} {a b : ℝ} (hab : a < b)
    (ha_μ : Integrable (fun x : ℝ ↦ Real.exp (-a * x)) μ)
    (hb_μ : Integrable (fun x : ℝ ↦ Real.exp (-b * x)) μ)
    (ha_ν : Integrable (fun x : ℝ ↦ Real.exp (-a * x)) ν)
    (hb_ν : Integrable (fun x : ℝ ↦ Real.exp (-b * x)) ν)
    (heq : ∀ t ∈ Ioo a b, ∫ x : ℝ, Real.exp (-t * x) ∂μ = ∫ x : ℝ, Real.exp (-t * x) ∂ν) :
    μ = ν := by
  let U : Set ℂ := {z : ℂ | a < z.re ∧ z.re < b}
  have hU_conv : Convex ℝ U := by
    have hpre : U = Complex.reCLM.toLinearMap ⁻¹' Ioo a b := rfl
    rw [hpre]
    exact (convex_Ioo a b).linear_preimage Complex.reCLM.toLinearMap
  let G_μ : ℂ → ℂ := complexTwoSidedLaplace μ
  let G_ν : ℂ → ℂ := complexTwoSidedLaplace ν
  have hG_real : ∀ t ∈ Ioo a b, G_μ (t : ℂ) = G_ν (t : ℂ) := fun t ht ↦ by
    dsimp only [G_μ, G_ν]
    rw [complexTwoSidedLaplace_ofReal, complexTwoSidedLaplace_ofReal, heq t ht]
  let c : ℝ := (a + b) / 2
  let δ : ℝ := (b - a) / 4
  have hc_mem : (c : ℂ) ∈ U := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  have hfreq : ∃ᶠ z in nhdsWithin (c : ℂ) {(c : ℂ)}ᶜ, G_μ z = G_ν z := by
    let t_seq : ℕ → ℝ := fun n ↦ c + δ / ((n : ℝ) + 1)
    let seq : ℕ → ℂ := fun n ↦ Complex.ofReal (t_seq n)
    have htend_real : Tendsto t_seq atTop (nhds c) := by
      have ht0 : Tendsto (fun n : ℕ ↦ c + δ * (1 / ((n : ℝ) + 1))) atTop (nhds (c + δ * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat)
      rw [mul_zero, add_zero] at ht0
      exact ht0.congr fun n ↦ by dsimp [t_seq]; ring
    have htend_nhdsWithin : Tendsto seq atTop (nhdsWithin (c : ℂ) {(c : ℂ)}ᶜ) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousAt.tendsto.comp
        htend_real, Eventually.of_forall fun n ↦ ?_⟩
      rw [mem_compl_singleton_iff]
      intro h_eq
      have hr : t_seq n = c := Complex.ofReal_injective h_eq
      have hδ_pos : 0 < δ / ((n : ℝ) + 1) := div_pos (by dsimp [δ]; linarith) (by positivity)
      dsimp [t_seq] at hr
      linarith
    refine htend_nhdsWithin.frequently (Frequently.of_forall fun n ↦ ?_)
    have hδ_pos : 0 < δ / ((n : ℝ) + 1) := div_pos (by dsimp [δ]; linarith) (by positivity)
    have hδ_le : δ / ((n : ℝ) + 1) ≤ δ := div_le_self (by dsimp [δ]; linarith) (by linarith)
    exact hG_real (t_seq n) ⟨by dsimp [t_seq, c]; linarith, by dsimp [t_seq, c, δ] at *; linarith⟩
  have hG_eq : EqOn G_μ G_ν U :=
    (analyticOnNhd_bilateralLaplace_strip ha_μ hb_μ).eqOn_of_preconnected_of_frequently_eq
      (analyticOnNhd_bilateralLaplace_strip ha_ν hb_ν) hU_conv.isPreconnected hc_mem hfreq
  -- Compare tilted finite measures `P = μ.withDensity (e^{-c x})`, `P' = ν.withDensity (e^{-c x})`:
  let w : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (-c * x))
  have hw_meas : Measurable w :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.ennreal_ofReal
  have hc_μ : Integrable (fun x : ℝ ↦ Real.exp (-c * x)) μ :=
    (ha_μ.add hb_μ).mono'
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact bilateral_exp_neg_mul_le_add_of_mem_Icc
          (by dsimp [c]; linarith) (by dsimp [c]; linarith) x)
  have hc_ν : Integrable (fun x : ℝ ↦ Real.exp (-c * x)) ν :=
    (ha_ν.add hb_ν).mono'
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact bilateral_exp_neg_mul_le_add_of_mem_Icc
          (by dsimp [c]; linarith) (by dsimp [c]; linarith) x)
  let P : Measure ℝ := μ.withDensity w
  let P' : Measure ℝ := ν.withDensity w
  have hP_fin : IsFiniteMeasure P := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hf := hc_μ.2
    rw [hasFiniteIntegral_iff_eNorm] at hf
    have heq_w : w = fun x ↦ ‖Real.exp (-c * x)‖ₑ :=
      funext fun x ↦ (Real.eNorm_eq_ofReal (Real.exp_nonneg _)).symm
    rwa [heq_w]
  have hP'_fin : IsFiniteMeasure P' := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hf := hc_ν.2
    rw [hasFiniteIntegral_iff_eNorm] at hf
    have heq_w : w = fun x ↦ ‖Real.exp (-c * x)‖ₑ :=
      funext fun x ↦ (Real.eNorm_eq_ofReal (Real.exp_nonneg _)).symm
    rwa [heq_w]
  have hchar_eq : charFun P = charFun P' := by
    ext s
    rw [charFun_apply_real, charFun_apply_real,
      integral_withDensity_eq_integral_toReal_smul hw_meas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul hw_meas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hz_mem : ((c : ℂ) - (s : ℂ) * Complex.I) ∈ U := by
      refine ⟨?_, ?_⟩ <;> simp [c] <;> linarith
    have hid : ∀ m : Measure ℝ,
        ∫ x : ℝ, (w x).toReal • Complex.exp ((s : ℂ) * (x : ℂ) * Complex.I) ∂m =
          ∫ x : ℝ, Complex.exp (-((c : ℂ) - (s : ℂ) * Complex.I) * (x : ℂ)) ∂m := by
      intro m
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [w]
      rw [Complex.real_smul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
        Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hid μ, hid ν]
    exact hG_eq hz_mem
  have hPP' : P = P' := Measure.ext_of_charFun hchar_eq
  -- Untilt via `w_inv x = e^{c x}`:
  let w_inv : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (c * x))
  have hw_inv_meas : Measurable w_inv :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.ennreal_ofReal
  have hprod_one : w * w_inv = 1 := by
    ext x
    simp only [Pi.mul_apply, Pi.one_apply]
    dsimp only [w, w_inv]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    have h0 : -c * x + c * x = 0 := by ring
    rw [h0, Real.exp_zero, ENNReal.ofReal_one]
  calc μ
    _ = μ.withDensity 1 := withDensity_one.symm
    _ = μ.withDensity (w * w_inv) := by rw [hprod_one]
    _ = P.withDensity w_inv := withDensity_mul μ hw_meas hw_inv_meas
    _ = P'.withDensity w_inv := by rw [hPP']
    _ = ν.withDensity (w * w_inv) := (withDensity_mul ν hw_meas hw_inv_meas).symm
    _ = ν.withDensity 1 := by rw [hprod_one]
    _ = ν := withDensity_one

/-- **Uniqueness of bilateral Laplace measures on $(0, \infty)$**: if two Borel measures
$\mu, \nu$ on $\mathbb{R}$ integrate $x \mapsto e^{-t x}$ for all $t > 0$ with equal bilateral
Laplace integrals on $(0, \infty)$, then $\mu = \nu$. -/
theorem eq_of_bilateralLaplace_eq_on_Ioi {μ ν : Measure ℝ}
    (hμ : ∀ t > (0 : ℝ), Integrable (fun x : ℝ ↦ Real.exp (-t * x)) μ)
    (hν : ∀ t > (0 : ℝ), Integrable (fun x : ℝ ↦ Real.exp (-t * x)) ν)
    (heq : ∀ t > (0 : ℝ), ∫ x : ℝ, Real.exp (-t * x) ∂μ = ∫ x : ℝ, Real.exp (-t * x) ∂ν) :
    μ = ν :=
  eq_of_bilateralLaplace_eq_on_Ioo one_lt_two (hμ 1 zero_lt_one) (hμ 2 zero_lt_two)
    (hν 1 zero_lt_one) (hν 2 zero_lt_two) fun t ht ↦ heq t (zero_lt_one.trans ht.1)

/-- Uniqueness of `IsRealTwoSidedLaplaceRepresentingMeasure` for a given $g : \mathbb{R} \to
\mathbb{R}$. -/
theorem IsRealTwoSidedLaplaceRepresentingMeasure.unique {g : ℝ → ℝ} {μ ν : Measure ℝ}
    (hμ : IsRealTwoSidedLaplaceRepresentingMeasure g μ)
    (hν : IsRealTwoSidedLaplaceRepresentingMeasure g ν) :
    μ = ν :=
  eq_of_bilateralLaplace_eq_on_Ioi (fun _ ht ↦ hμ.integrable ht) (fun _ ht ↦ hν.integrable ht)
    fun _ ht ↦ (hμ.apply_eq ht).symm.trans (hν.apply_eq ht)

/-- Uniqueness of `IsTwoSidedLaplaceRepresentingMeasure` for a given $f : \mathbb{R} \to
\mathbb{C}$. -/
theorem IsTwoSidedLaplaceRepresentingMeasure.unique {f : ℝ → ℂ} {μ ν : Measure ℝ}
    (hμ : IsTwoSidedLaplaceRepresentingMeasure f μ)
    (hν : IsTwoSidedLaplaceRepresentingMeasure f ν) :
    μ = ν :=
  eq_of_bilateralLaplace_eq_on_Ioi (fun _ ht ↦ hμ.integrable ht) (fun _ ht ↦ hν.integrable ht)
    fun _ ht ↦ Complex.ofReal_injective ((hμ.apply_eq ht).symm.trans (hν.apply_eq ht))

end BilateralLaplaceStrip

section WidderRepresentation

open Set Filter MeasureTheory
open scoped ENNReal CompactlySupported Distributions ContDiff

/-- **Dyadic grid Stieltjes–Laplace approximation**: for any $g : \mathbb{R} \to \mathbb{R}$
satisfying `IsRealExponentiallyConvexOnIoi` for $g$ and any scale $n \in \mathbb{N}$, there exists a
locally finite Borel measure $\mu_n$ on $\mathbb{R}$ such that for every natural number $k \ge 2$,
$x \mapsto e^{-(k \cdot 2^{-n}) x}$ is $\mu_n$-integrable with
$\int_{\mathbb{R}} e^{-(k \cdot 2^{-n}) x}\,d\mu_n(x) = g(k \cdot 2^{-n})$. -/
theorem exists_dyadic_bilateralLaplace_measure {g : ℝ → ℝ}
    (hg : IsRealExponentiallyConvexOnIoi g) (n : ℕ) :
    ∃ μ_n : Measure ℝ, IsLocallyFiniteMeasure μ_n ∧
      ∀ k : ℕ, 2 ≤ k →
        Integrable (fun x : ℝ ↦ Real.exp (-((k : ℝ) * (1 / 2 : ℝ) ^ n) * x)) μ_n ∧
          ∫ x : ℝ, Real.exp (-((k : ℝ) * (1 / 2 : ℝ) ^ n) * x) ∂μ_n =
            g ((k : ℝ) * (1 / 2 : ℝ) ^ n) := by
  let δ : ℝ := (1 / 2 : ℝ) ^ n
  have hδ_pos : 0 < δ := by positivity
  let s : ℕ → ℝ := fun m ↦ g (((m : ℝ) + 1) * δ)
  have hs0 : ∀ (N : ℕ) (c : Fin N → ℝ),
      0 ≤ ∑ j : Fin N, ∑ k : Fin N, s (j + k) * c j * c k := by
    intro N c
    let t : Fin N → ℝ := fun j ↦ ((j : ℝ) + 1 / 2) * δ
    have ht : ∀ j, 0 < t j := fun j ↦ mul_pos (by positivity) hδ_pos
    have heq : (∑ j : Fin N, ∑ k : Fin N, s (j + k) * c j * c k) =
        ∑ j : Fin N, ∑ k : Fin N, g (t j + t k) * c j * c k := by
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [s, t]
      congr 3
      push_cast
      ring
    rw [heq]
    exact hg N t ht c
  have hs1 : ∀ (N : ℕ) (c : Fin N → ℝ),
      0 ≤ ∑ j : Fin N, ∑ k : Fin N, s (j + k + 1) * c j * c k := by
    intro N c
    let t : Fin N → ℝ := fun j ↦ ((j : ℝ) + 1) * δ
    have ht : ∀ j, 0 < t j := fun j ↦ mul_pos (by positivity) hδ_pos
    have heq : (∑ j : Fin N, ∑ k : Fin N, s (j + k + 1) * c j * c k) =
        ∑ j : Fin N, ∑ k : Fin N, g (t j + t k) * c j * c k := by
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [s, t]
      congr 3
      push_cast
      ring
    rw [heq]
    exact hg N t ht c
  obtain ⟨σ, hσ_fin, hσ_neg, hσ_mom⟩ := exists_measure_Ici_of_stieltjes_moments hs0 hs1
  -- Reweight `σ.restrict (Ioi 0)` by `u⁻¹` and push forward by `u ↦ -(2 ^ n) * log u`:
  let w_u : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal u⁻¹
  have hw_meas : Measurable w_u := measurable_id.inv.ennreal_ofReal
  let τ : Measure ℝ := (σ.restrict (Ioi 0)).withDensity w_u
  let Φ : ℝ → ℝ := fun u ↦ -((2 : ℝ) ^ n) * Real.log u
  have hΦ_meas : Measurable Φ := (measurable_const.mul Real.measurable_log)
  let μ_n : Measure ℝ := τ.map Φ
  have hmom_k : ∀ k : ℕ, 2 ≤ k →
      Integrable (fun x : ℝ ↦ Real.exp (-((k : ℝ) * δ) * x)) μ_n ∧
        ∫ x : ℝ, Real.exp (-((k : ℝ) * δ) * x) ∂μ_n = g ((k : ℝ) * δ) := by
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, (Nat.sub_add_cancel hk).symm⟩
    have hexp_cont : Continuous (fun x : ℝ ↦ Real.exp (-(((m + 2 : ℕ) : ℝ) * δ) * x)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    -- Compute `exp (-((m + 2) * δ) * Φ u) = u ^ (m + 2)` on `u > 0`:
    have hcomp_Ioi : ∀ u > (0 : ℝ),
        (w_u u).toReal * Real.exp (-(((m + 2 : ℕ) : ℝ) * δ) * Φ u) = u ^ (m + 1) := by
      intro u hu
      dsimp [w_u, Φ, δ]
      rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hu.le)]
      have harg : -(((m + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n) * (-((2 : ℝ) ^ n) * Real.log u) =
          ((m + 2 : ℕ) : ℝ) * Real.log u := by
        have h2 : (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n = 1 := by
          rw [← mul_pow]
          norm_num
        calc -(((m + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n) * (-((2 : ℝ) ^ n) * Real.log u)
          _ = ((m + 2 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n) * Real.log u := by ring
          _ = ((m + 2 : ℕ) : ℝ) * Real.log u := by rw [h2, mul_one]
      rw [harg, Real.exp_natCast_mul, Real.exp_log hu, pow_succ', ← mul_assoc,
        inv_mul_cancel₀ hu.ne', one_mul]
    have hint_τ : Integrable (fun u : ℝ ↦ Real.exp (-(((m + 2 : ℕ) : ℝ) * δ) * Φ u)) τ := by
      rw [integrable_withDensity_iff_integrable_smul' hw_meas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine (hσ_mom (m + 1)).1.restrict.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      simpa [smul_eq_mul] using (hcomp_Ioi u (mem_Ioi.mp hu)).symm
    have hint_μn : Integrable (fun x : ℝ ↦ Real.exp (-(((m + 2 : ℕ) : ℝ) * δ) * x)) μ_n :=
      (integrable_map_measure hexp_cont.aestronglyMeasurable hΦ_meas.aemeasurable).mpr hint_τ
    refine ⟨hint_μn, ?_⟩
    rw [integral_map hΦ_meas.aemeasurable hexp_cont.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hw_meas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hint_Ioi : ∫ u in Ioi (0 : ℝ),
        (w_u u).toReal • Real.exp (-(((m + 2 : ℕ) : ℝ) * δ) * Φ u) ∂σ =
        ∫ u in Ioi (0 : ℝ), u ^ (m + 1) ∂σ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      simpa [smul_eq_mul] using hcomp_Ioi u (mem_Ioi.mp hu)
    rw [hint_Ioi]
    -- Show `∫ u in Ioi 0, u ^ (m + 1) ∂σ = ∫ u, u ^ (m + 1) ∂σ`:
    have hcompl_zero : ∫ u : ℝ, u ^ (m + 1) ∂σ = ∫ u in Ioi (0 : ℝ), u ^ (m + 1) ∂σ := by
      have huniv : (univ : Set ℝ) = Iic 0 ∪ Ioi 0 := (Iic_union_Ioi).symm
      rw [← setIntegral_univ, huniv,
        setIntegral_union (Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ not_lt_of_ge h1 h2)
          measurableSet_Ioi
          (hσ_mom (m + 1)).1.integrableOn (hσ_mom (m + 1)).1.integrableOn]
      have hIic_zero : ∫ u in Iic (0 : ℝ), u ^ (m + 1) ∂σ = 0 := by
        refine setIntegral_eq_zero_of_ae_eq_zero ?_
        have hae_nonneg : ∀ᵐ u ∂σ, 0 ≤ u := by
          rw [ae_iff]
          have heq : {u : ℝ | ¬ 0 ≤ u} = Iio 0 := by ext u; simp
          rwa [heq]
        filter_upwards [hae_nonneg] with u hu0 hu_le
        have hu_zero : u = 0 := le_antisymm hu_le hu0
        rw [hu_zero, zero_pow (Nat.succ_ne_zero m)]
      rw [hIic_zero, zero_add]
    rw [← hcompl_zero, (hσ_mom (m + 1)).2]
    dsimp [s]
    push_cast
    ring_nf
  have hloc : IsLocallyFiniteMeasure μ_n :=
    isLocallyFiniteMeasure_of_integrable_exp_neg (hmom_k 2 le_rfl).1
  exact ⟨μ_n, hloc, hmom_k⟩

/-- Ultrafilter weak-$*$ cluster point of a sequence of locally finite Borel measures $\mu_n$ on
$\mathbb{R}$ with uniformly bounded exponential moments $\int_{\mathbb{R}} e^{-x}\,d\mu_n \le B$
for $n \ge 1$. -/
theorem exists_ultrafilter_rieszMeasure_of_exp_neg_bounded (μ_seq : ℕ → Measure ℝ)
    (hμ_loc : ∀ n, IsLocallyFiniteMeasure (μ_seq n)) {B₀ : ℝ}
    (hμ_at_one : ∀ n ≥ 1, Integrable (fun x : ℝ ↦ Real.exp (-x)) (μ_seq n) ∧
      ∫ x : ℝ, Real.exp (-x) ∂(μ_seq n) ≤ B₀) :
    ∃ (U : Ultrafilter ℕ) (μ : Measure ℝ), (U : Filter ℕ) ≤ atTop ∧ IsLocallyFiniteMeasure μ ∧
      ∀ φ : C_c(ℝ, ℝ),
        Tendsto (fun n ↦ ∫ x : ℝ, φ x ∂(μ_seq n)) U (nhds (∫ x : ℝ, φ x ∂μ)) := by
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU_le : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hexists_lim : ∀ φ : C_c(ℝ, ℝ),
      ∃ l : ℝ, Tendsto (fun n ↦ ∫ x : ℝ, φ x ∂(μ_seq n)) U (nhds l) := by
    intro φ
    obtain ⟨R₀, _, hR₀_supp⟩ := exists_pos_tsupport_subset_Icc φ
    let B : ℝ := ‖φ.toBoundedContinuousFunction‖ * Real.exp R₀ * max B₀ 0
    have hmem : (fun n ↦ ∫ x : ℝ, φ x ∂(μ_seq n)) ⁻¹' Icc (-B) B ∈ (U : Filter ℕ) := by
      refine hU_le ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have : IsLocallyFiniteMeasure (μ_seq n) := hμ_loc n
      have hφ_int : Integrable φ (μ_seq n) :=
        φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
      refine abs_le.mp ?_
      calc |∫ x : ℝ, φ x ∂(μ_seq n)|
        _ ≤ ∫ x : ℝ, |φ x| ∂(μ_seq n) := abs_integral_le_integral_abs
        _ ≤ ∫ x : ℝ, (‖φ.toBoundedContinuousFunction‖ * Real.exp R₀) *
              Real.exp (-x) ∂(μ_seq n) := by
          refine integral_mono hφ_int.abs ((hμ_at_one n hn).1.const_mul _) fun x ↦ ?_
          by_cases hx : x ∈ Icc (-R₀) R₀
          · have h1 : |φ x| ≤ ‖φ.toBoundedContinuousFunction‖ :=
              φ.toBoundedContinuousFunction.norm_coe_le_norm x
            have h2 : 1 ≤ Real.exp R₀ * Real.exp (-x) := by
              rw [← Real.exp_add, Real.one_le_exp_iff]; linarith [hx.2]
            calc |φ x|
              _ ≤ ‖φ.toBoundedContinuousFunction‖ * 1 := by linarith
              _ ≤ ‖φ.toBoundedContinuousFunction‖ * (Real.exp R₀ * Real.exp (-x)) :=
                mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
              _ = ‖φ.toBoundedContinuousFunction‖ * Real.exp R₀ * Real.exp (-x) := by ring
          · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hR₀_supp hm), abs_zero]; positivity
        _ = (‖φ.toBoundedContinuousFunction‖ * Real.exp R₀) *
              ∫ x : ℝ, Real.exp (-x) ∂(μ_seq n) := integral_const_mul _ _
        _ ≤ B := mul_le_mul_of_nonneg_left
            ((hμ_at_one n hn).2.trans (le_max_left _ _)) (by positivity)
    obtain ⟨l, _, hl⟩ := isCompact_Icc.ultrafilter_le_nhds'
      (U.map (fun n ↦ ∫ x : ℝ, φ x ∂(μ_seq n))) (by simpa using hmem)
    exact ⟨l, hl⟩
  choose Λ_fun hΛ_tendsto using hexists_lim
  let Λ_cc : C_c(ℝ, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := Λ_fun
      map_add' φ ψ := tendsto_nhds_unique (hΛ_tendsto (φ + ψ))
        (((hΛ_tendsto φ).add (hΛ_tendsto ψ)).congr fun n ↦ by
          have : IsLocallyFiniteMeasure (μ_seq n) := hμ_loc n
          exact (integral_add
            (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
            (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport)).symm)
      map_smul' c φ := by
        rw [RingHom.id_apply, smul_eq_mul]
        exact tendsto_nhds_unique (hΛ_tendsto (c • φ))
          (((hΛ_tendsto φ).const_mul c).congr fun n ↦ (integral_const_mul c φ).symm)
      monotone' φ ψ hle := le_of_tendsto_of_tendsto (hΛ_tendsto φ) (hΛ_tendsto ψ)
        (Eventually.of_forall fun n ↦ by
          have : IsLocallyFiniteMeasure (μ_seq n) := hμ_loc n
          exact integral_mono
            (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
            (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport) hle) }
  refine ⟨U, RealRMK.rieszMeasure Λ_cc, hU_le, inferInstance, fun φ ↦ ?_⟩
  rw [RealRMK.integral_rieszMeasure Λ_cc φ]
  exact hΛ_tendsto φ

/-- Existence of a single locally finite Borel measure $\mu$ on $\mathbb{R}$ matching a real
exponentially convex function $g$ on all positive dyadic rationals $k_0 \cdot 2^{-n_0}$
($k_0 \ge 1$, $n_0 \in \mathbb{N}$). -/
theorem exists_dyadic_all_scales_bilateralLaplace_measure {g : ℝ → ℝ}
    (hg_ec : IsRealExponentiallyConvexOnIoi g) :
    ∃ μ : Measure ℝ, IsLocallyFiniteMeasure μ ∧
      ∀ (n₀ k₀ : ℕ), 1 ≤ k₀ →
        Integrable (fun x : ℝ ↦ Real.exp (-((k₀ : ℝ) * (1 / 2 : ℝ) ^ n₀) * x)) μ ∧
          ∫ x : ℝ, Real.exp (-((k₀ : ℝ) * (1 / 2 : ℝ) ^ n₀) * x) ∂μ =
            g ((k₀ : ℝ) * (1 / 2 : ℝ) ^ n₀) := by
  choose μ_seq hμ_loc hμ_dyadic using exists_dyadic_bilateralLaplace_measure hg_ec
  have hμ_at_one : ∀ n ≥ 1,
      Integrable (fun x : ℝ ↦ Real.exp (-x)) (μ_seq n) ∧
        ∫ x : ℝ, Real.exp (-x) ∂(μ_seq n) ≤ g 1 := by
    intro n hn
    have hk : 2 ≤ 2 ^ n := (pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by positivity) hn)
    have hprod : ((2 ^ n : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n = 1 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]; norm_num
    have h := hμ_dyadic n (2 ^ n) hk
    rw [hprod] at h
    exact ⟨by simpa using h.1, (by simpa using h.2 : ∫ x, Real.exp (-x) ∂(μ_seq n) = g 1).le⟩
  obtain ⟨U, μ, hU_le, hμ_isLoc, hμ_tendsto⟩ :=
    exists_ultrafilter_rieszMeasure_of_exp_neg_bounded μ_seq hμ_loc hμ_at_one
  have : IsLocallyFiniteMeasure μ := hμ_isLoc
  refine ⟨μ, hμ_isLoc, fun n₀ k₀ hk₀ ↦ ?_⟩
  let t : ℝ := (k₀ : ℝ) * (1 / 2 : ℝ) ^ n₀
  have ht_pos : 0 < t := mul_pos (Nat.cast_pos.mpr hk₀) (by positivity)
  let a : ℝ := t / 2
  let b : ℝ := 2 * t
  have ha_pos : 0 < a := half_pos ht_pos
  let W_t : ℝ → ℝ := fun x ↦ Real.exp (-t * x)
  have hWt_cd : ContDiff ℝ ∞ W_t := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hWt_nonneg : ∀ x, 0 ≤ W_t x := fun _ ↦ Real.exp_nonneg _
  have hscale : ∀ n ≥ n₀ + 2,
      (Integrable (fun x : ℝ ↦ Real.exp (-t * x)) (μ_seq n) ∧
        ∫ x : ℝ, Real.exp (-t * x) ∂(μ_seq n) = g t) ∧
      (Integrable (fun x : ℝ ↦ Real.exp (-a * x)) (μ_seq n) ∧
        ∫ x : ℝ, Real.exp (-a * x) ∂(μ_seq n) = g a) ∧
      (Integrable (fun x : ℝ ↦ Real.exp (-b * x)) (μ_seq n) ∧
        ∫ x : ℝ, Real.exp (-b * x) ∂(μ_seq n) = g b) := by
    intro n hn
    let q : ℕ := n - (n₀ + 1)
    have hn_eq : n = n₀ + 1 + q := by omega
    have hpow2_q : 2 ≤ 2 ^ q :=
      (pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by positivity) (by omega))
    have ha_eq : ((k₀ * 2 ^ q : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n = a := by
      dsimp [a, t]
      rw [hn_eq, pow_add, pow_add, pow_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have h2q : (2 : ℝ) ^ q * (1 / 2 : ℝ) ^ q = 1 := by rw [← mul_pow]; norm_num
      calc (k₀ : ℝ) * (2 : ℝ) ^ q * ((1 / 2 : ℝ) ^ n₀ * (1 / 2) * (1 / 2 : ℝ) ^ q)
        _ = ((k₀ : ℝ) * (1 / 2 : ℝ) ^ n₀ / 2) * ((2 : ℝ) ^ q * (1 / 2 : ℝ) ^ q) := by ring
        _ = (k₀ : ℝ) * (1 / 2 : ℝ) ^ n₀ / 2 := by rw [h2q, mul_one]
    have ht_eq : ((2 * k₀ * 2 ^ q : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n = t := by
      push_cast at ha_eq ⊢; dsimp [a] at ha_eq; linarith
    have hb_eq : ((4 * k₀ * 2 ^ q : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n = b := by
      push_cast at ht_eq ⊢; dsimp [b]; linarith
    refine ⟨?_, ?_, ?_⟩
    · have h := hμ_dyadic n (2 * k₀ * 2 ^ q) (by nlinarith); rwa [ht_eq] at h
    · have h := hμ_dyadic n (k₀ * 2 ^ q) (by nlinarith); rwa [ha_eq] at h
    · have h := hμ_dyadic n (4 * k₀ * 2 ^ q) (by nlinarith); rwa [hb_eq] at h
  have hcut_eq_lim : ∀ m : ℕ,
      Tendsto (fun n ↦ ∫ x : ℝ, cutoffTestFunction m hWt_cd x ∂(μ_seq n)) U
        (nhds (∫ x : ℝ, cutoffTestFunction m hWt_cd x ∂μ)) := fun m ↦
    hμ_tendsto ⟨⟨cutoffTestFunction m hWt_cd, (cutoffTestFunction m hWt_cd).continuous⟩,
      (cutoffTestFunction m hWt_cd).hasCompactSupport⟩
  have hcut_le_gt : ∀ m : ℕ, ∫ x : ℝ, cutoffTestFunction m hWt_cd x ∂μ ≤ g t := fun m ↦ by
    refine le_of_tendsto (hcut_eq_lim m) (hU_le ?_)
    filter_upwards [eventually_ge_atTop (n₀ + 2)] with n hn
    have : IsLocallyFiniteMeasure (μ_seq n) := hμ_loc n
    rw [← (hscale n hn).1.2]
    exact integral_mono
      ((cutoffTestFunction m hWt_cd).continuous.integrable_of_hasCompactSupport
        (cutoffTestFunction m hWt_cd).hasCompactSupport)
      (hscale n hn).1.1 (cutoffTestFunction_le_of_nonneg m hWt_cd hWt_nonneg)
  have hint_t : Integrable W_t μ :=
    integrable_of_cutoffTestFunction_integral_le hWt_cd hWt_nonneg hcut_le_gt
  have hle_gt : ∫ x : ℝ, W_t x ∂μ ≤ g t :=
    integral_le_of_cutoffTestFunction_integral_le hWt_cd hWt_nonneg
      (hg_ec.apply_nonneg ht_pos) hcut_le_gt
  have hm_tail : ∀ m : ℕ,
      g t - Real.exp (-a * ((m : ℝ) + 1)) * (g a + g b) ≤ ∫ x : ℝ, W_t x ∂μ := by
    intro m
    have hpt_tail : ∀ x : ℝ, W_t x - cutoffTestFunction m hWt_cd x ≤
        Real.exp (-a * ((m : ℝ) + 1)) * (Real.exp (-a * x) + Real.exp (-b * x)) := by
      intro x
      by_cases hx_in : |x| ≤ (m : ℝ) + 1
      · rw [cutoffTestFunction_eq_of_abs_le m hWt_cd hx_in, sub_self]; positivity
      · push Not at hx_in
        have hdiff_le : W_t x - cutoffTestFunction m hWt_cd x ≤ W_t x :=
          sub_le_self _ (cutoffTestFunction_nonneg m hWt_cd hWt_nonneg x)
        rcases lt_trichotomy x (-((m : ℝ) + 1)) with hx_neg | hx_eq | hx_gt
        · have hexp_le : W_t x ≤ Real.exp (-a * ((m : ℝ) + 1)) * Real.exp (-b * x) := by
            dsimp [W_t, a, b]; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
          exact hdiff_le.trans (hexp_le.trans
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.exp_nonneg _))
              (Real.exp_nonneg _)))
        · rw [hx_eq, abs_neg, abs_of_pos (by positivity)] at hx_in; exact absurd hx_in (lt_irrefl _)
        · have hx_pos : (m : ℝ) + 1 < x := by
            rcases lt_or_ge 0 x with hx0 | hx0
            · rwa [abs_of_pos hx0] at hx_in
            · rw [abs_of_nonpos hx0] at hx_in; linarith
          have hexp_le : W_t x ≤ Real.exp (-a * ((m : ℝ) + 1)) * Real.exp (-a * x) := by
            dsimp [W_t, a]; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
          exact hdiff_le.trans (hexp_le.trans
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_nonneg _))
              (Real.exp_nonneg _)))
    have hlim_ge : g t - Real.exp (-a * ((m : ℝ) + 1)) * (g a + g b) ≤
        ∫ x : ℝ, cutoffTestFunction m hWt_cd x ∂μ := by
      refine ge_of_tendsto (hcut_eq_lim m) (hU_le ?_)
      filter_upwards [eventually_ge_atTop (n₀ + 2)] with n hn
      have : IsLocallyFiniteMeasure (μ_seq n) := hμ_loc n
      have hcut_int_n : Integrable (cutoffTestFunction m hWt_cd) (μ_seq n) :=
        (cutoffTestFunction m hWt_cd).continuous.integrable_of_hasCompactSupport
          (cutoffTestFunction m hWt_cd).hasCompactSupport
      have hint_sub : g t - ∫ x : ℝ, cutoffTestFunction m hWt_cd x ∂(μ_seq n) =
          ∫ x : ℝ, (W_t x - cutoffTestFunction m hWt_cd x) ∂(μ_seq n) := by
        rw [integral_sub (hscale n hn).1.1 hcut_int_n, (hscale n hn).1.2]
      have hint_rhs : ∫ x : ℝ,
          Real.exp (-a * ((m : ℝ) + 1)) * (Real.exp (-a * x) + Real.exp (-b * x)) ∂(μ_seq n) =
          Real.exp (-a * ((m : ℝ) + 1)) * (g a + g b) := by
        rw [integral_const_mul, integral_add (hscale n hn).2.1.1 (hscale n hn).2.2.1,
          (hscale n hn).2.1.2, (hscale n hn).2.2.2]
      have hmono : ∫ x : ℝ, (W_t x - cutoffTestFunction m hWt_cd x) ∂(μ_seq n) ≤
          ∫ x : ℝ, Real.exp (-a * ((m : ℝ) + 1)) *
            (Real.exp (-a * x) + Real.exp (-b * x)) ∂(μ_seq n) :=
        integral_mono ((hscale n hn).1.1.sub hcut_int_n)
          (((hscale n hn).2.1.1.add (hscale n hn).2.2.1).const_mul _) hpt_tail
      linarith
    linarith [integral_mono
      ((cutoffTestFunction m hWt_cd).continuous.integrable_of_hasCompactSupport
        (cutoffTestFunction m hWt_cd).hasCompactSupport)
      hint_t (cutoffTestFunction_le_of_nonneg m hWt_cd hWt_nonneg)]
  have htend_tail : Tendsto
      (fun m : ℕ ↦ g t - Real.exp (-a * ((m : ℝ) + 1)) * (g a + g b)) atTop (nhds (g t)) := by
    have hexp_zero : Tendsto (fun m : ℕ ↦ Real.exp (-a * ((m : ℝ) + 1))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha_pos)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hprod0 := hexp_zero.mul_const (g a + g b)
    rw [zero_mul] at hprod0
    simpa using tendsto_const_nhds.sub hprod0
  exact ⟨hint_t, le_antisymm hle_gt (le_of_tendsto htend_tail (Eventually.of_forall hm_tail))⟩

/-- **Widder's representation theorem for real exponentially convex functions on $(0, \infty)$**:
if $g : \mathbb{R} \to \mathbb{R}$ is continuous on $(0, \infty)$ and satisfies
`IsRealExponentiallyConvexOnIoi` for $g$, then there exists a unique Borel measure $\mu$ on
$\mathbb{R}$ satisfying `IsRealTwoSidedLaplaceRepresentingMeasure` for $(g, \mu)$
($g(t) = \int_{\mathbb{R}} e^{-t x}\, d\mu(x)$ for all $t > 0$). -/
theorem existsUnique_measure_of_isRealExponentiallyConvexOnIoi {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ioi 0)) (hg_ec : IsRealExponentiallyConvexOnIoi g) :
    ∃! μ : Measure ℝ, IsRealTwoSidedLaplaceRepresentingMeasure g μ := by
  obtain ⟨μ, hμ_loc, hdyadic_eq⟩ := exists_dyadic_all_scales_bilateralLaplace_measure hg_ec
  have hrep : IsRealTwoSidedLaplaceRepresentingMeasure g μ := by
    refine isRealTwoSidedLaplaceRepresentingMeasure_iff g μ |>.mpr ⟨hμ_loc, fun t ht ↦ ?_⟩
    obtain ⟨m₁, hm₁⟩ := exists_pow_lt_of_lt_one ht (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨m₂, hm₂⟩ := exists_nat_gt t
    let a₀ : ℝ := ((1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m₁
    let b₀ : ℝ := ((2 ^ m₂ : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 0
    have ha₀_lt_t : a₀ < t := by simpa [a₀] using hm₁
    have ht_lt_b₀ : t < b₀ := by
      have hcast : (m₂ : ℝ) ≤ (2 ^ m₂ : ℕ) := Nat.cast_le.mpr Nat.lt_two_pow_self.le
      dsimp [b₀]; linarith
    have ha₀_int : Integrable (fun x : ℝ ↦ Real.exp (-a₀ * x)) μ := (hdyadic_eq m₁ 1 le_rfl).1
    have hb₀_int : Integrable (fun x : ℝ ↦ Real.exp (-b₀ * x)) μ :=
      (hdyadic_eq 0 (2 ^ m₂) (Nat.one_le_pow m₂ 2 (by positivity))).1
    have ht_int : Integrable (fun x : ℝ ↦ Real.exp (-t * x)) μ :=
      (ha₀_int.add hb₀_int).mono'
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact bilateral_exp_neg_mul_le_add_of_mem_Icc ha₀_lt_t.le ht_lt_b₀.le x)
    refine ⟨ht_int, ?_⟩
    let t_r : ℕ → ℝ := fun r ↦ ((Nat.floor (t * (2 : ℝ) ^ r) + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ r
    have htr_tend : Tendsto t_r atTop (nhds t) := by
      have hupper : Tendsto (fun r : ℕ ↦ t + (1 / 2 : ℝ) ^ r) atTop (nhds t) := by
        simpa using tendsto_const_nhds.add
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
        (fun r ↦ ?_) (fun r ↦ ?_)
      · dsimp [t_r]
        have hlt := Nat.lt_floor_add_one (t * (2 : ℝ) ^ r)
        have h2r : (2 : ℝ) ^ r * (1 / 2 : ℝ) ^ r = 1 := by rw [← mul_pow]; norm_num
        have hmul := mul_lt_mul_of_pos_right hlt (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ r)
        rw [mul_assoc, h2r, mul_one] at hmul
        push_cast; exact hmul.le
      · dsimp [t_r]
        have hle := Nat.floor_le (mul_nonneg ht.le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ r))
        have h2r : (2 : ℝ) ^ r * (1 / 2 : ℝ) ^ r = 1 := by rw [← mul_pow]; norm_num
        push_cast; rw [add_mul, one_mul]
        have hmul := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r)
        rw [mul_assoc, h2r, mul_one] at hmul
        linarith
    have hlap_at : ContinuousAt (fun s : ℝ ↦ ∫ x : ℝ, Real.exp (-s * x) ∂μ) t :=
      ((continuousOn_bilateralLaplace_Ioo ha₀_int hb₀_int) t ⟨ha₀_lt_t, ht_lt_b₀⟩).continuousAt
        (Ioo_mem_nhds ha₀_lt_t ht_lt_b₀)
    have hg_at : ContinuousAt g t := (hg_cont t ht).continuousAt (Ioi_mem_nhds ht)
    exact tendsto_nhds_unique (hg_at.tendsto.comp htr_tend)
      ((hlap_at.tendsto.comp htr_tend).congr fun r ↦
        (hdyadic_eq r (Nat.floor (t * (2 : ℝ) ^ r) + 1) (Nat.succ_pos _)).2)
  exact ⟨μ, hrep, fun ν hν ↦ hν.unique hrep⟩

/-- **Widder's representation theorem for complex-valued exponentially convex functions on
$(0, \infty)$**: if $f : \mathbb{R} \to \mathbb{C}$ is continuous on $(0, \infty)$ and satisfies
`IsExponentiallyConvexOnIoi` for $f$, then there exists a unique Borel measure $\mu$ on $\mathbb{R}$
satisfying `IsTwoSidedLaplaceRepresentingMeasure` for $(f, \mu)$. -/
theorem existsUnique_measure_of_isExponentiallyConvexOnIoi {f : ℝ → ℂ}
    (hf_cont : ContinuousOn f (Ioi 0)) (hf_ec : IsExponentiallyConvexOnIoi f) :
    ∃! μ : Measure ℝ, IsTwoSidedLaplaceRepresentingMeasure f μ := by
  have hre_cont : ContinuousOn (fun t ↦ (f t).re) (Ioi 0) :=
    Complex.continuous_re.comp_continuousOn hf_cont
  obtain ⟨μ, hμ_rep, hμ_uniq⟩ :=
    existsUnique_measure_of_isRealExponentiallyConvexOnIoi hre_cont
      hf_ec.isRealExponentiallyConvexOnIoi_re
  have hf_rep : IsTwoSidedLaplaceRepresentingMeasure f μ := by
    refine (isTwoSidedLaplaceRepresentingMeasure_iff f μ).mpr
      ⟨hμ_rep.isLocallyFiniteMeasure, fun t ht ↦ ⟨hμ_rep.integrable ht, ?_⟩⟩
    apply Complex.ext
    · simpa using (hμ_rep.apply_eq ht)
    · simp [hf_ec.apply_im_eq_zero ht]
  exact ⟨μ, hf_rep, fun ν hν ↦ hν.unique hf_rep⟩

/-- **Widder's equivalence theorem (real form)**: for $g : \mathbb{R} \to \mathbb{R}$ continuous on
$(0, \infty)$, $g$ is exponentially convex on $(0, \infty)$ if and only if $g$ admits a bilateral
Laplace representing measure on $\mathbb{R}$. -/
theorem isRealExponentiallyConvexOnIoi_iff_exists_representingMeasure {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ioi 0)) :
    IsRealExponentiallyConvexOnIoi g ↔
      ∃ μ : Measure ℝ, IsRealTwoSidedLaplaceRepresentingMeasure g μ :=
  ⟨fun hg ↦ (existsUnique_measure_of_isRealExponentiallyConvexOnIoi hg_cont hg).exists,
    fun ⟨_, hμ⟩ ↦ hμ.isRealExponentiallyConvexOnIoi⟩

/-- **Widder's equivalence theorem (complex form)**: for $f : \mathbb{R} \to \mathbb{C}$ continuous
on $(0, \infty)$, $f$ is exponentially convex on $(0, \infty)$ if and only if $f$ admits a
bilateral Laplace representing measure on $\mathbb{R}$. -/
theorem isExponentiallyConvexOnIoi_iff_exists_representingMeasure {f : ℝ → ℂ}
    (hf_cont : ContinuousOn f (Ioi 0)) :
    IsExponentiallyConvexOnIoi f ↔
      ∃ μ : Measure ℝ, IsTwoSidedLaplaceRepresentingMeasure f μ :=
  ⟨fun hf ↦ (existsUnique_measure_of_isExponentiallyConvexOnIoi hf_cont hf).exists,
    fun ⟨_, hμ⟩ ↦ hμ.isExponentiallyConvexOnIoi⟩

/-- **Four-way characterization of exponentially convex functions on $(0, \infty)$**: for any
$f : \mathbb{R} \to \mathbb{C}$ continuous on $(0, \infty)$, the following four conditions are
equivalent:
1. discrete exponential convexity `IsExponentiallyConvexOnIoi` for $f$;
2. Hermitian positive semidefiniteness of the Hankel integral form against all continuous compactly
   supported functions on $(0, \infty)$;
3. Hermitian positive semidefiniteness of the Hankel integral form against all smooth test functions
   $u \in \mathcal{D}((0, \infty), \mathbb{C})$;
4. existence and uniqueness of a locally finite positive Borel measure $\mu$ on $\mathbb{R}$
   representing $f(t) = \int_{\mathbb{R}} e^{-t x}\,d\mu(x)$ for all $t > 0$. -/
theorem tfae_isExponentiallyConvexOnIoi {f : ℝ → ℂ} (hf_cont : ContinuousOn f (Ioi 0)) :
    [IsExponentiallyConvexOnIoi f,
      ∀ u : ℝ → ℂ, Continuous u → HasCompactSupport u → tsupport u ⊆ Ioi 0 →
        (∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), f (t + s) * u t * star (u s)).im = 0 ∧
          0 ≤ (∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), f (t + s) * u t * star (u s)).re,
      ∀ u : 𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ),
        (∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), f (t + s) * u t * star (u s)).im = 0 ∧
          0 ≤ (∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), f (t + s) * u t * star (u s)).re,
      ∃! μ : Measure ℝ, IsTwoSidedLaplaceRepresentingMeasure f μ].TFAE := by
  tfae_have 1 ↔ 2 := isExponentiallyConvexOnIoi_iff_integral_hankel hf_cont
  tfae_have 1 ↔ 3 := isExponentiallyConvexOnIoi_iff_testFunction_hankel hf_cont
  tfae_have 1 → 4 := existsUnique_measure_of_isExponentiallyConvexOnIoi hf_cont
  tfae_have 4 → 1 := fun ⟨_, hμ, _⟩ ↦ hμ.isExponentiallyConvexOnIoi
  tfae_finish

end WidderRepresentation
