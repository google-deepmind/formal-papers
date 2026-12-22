module

public import PaperLib.Probability.LargeDeviations.Basic
public import PaperLib.Probability.LargeDeviations.CramerRate
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Moments.Tilted
import TauCeti.Data.EReal.Operations

/-!
# The One-Dimensional Gärtner–Ellis Theorem

Legendre–Fenchel rate functional `gartnerEllisRate Λ` of an arbitrary limiting scaled
cumulant-generating function `Λ : ℝ → ℝ`, its lower semicontinuity, convexity, linear coercivity,
unconditional goodness (`isGoodRateFunction_gartnerEllisRate`), and derivative-attainment identity;
the general one-dimensional Gärtner–Ellis theorem (`hasWeakLDP_of_tendsto_cgf`,
`isExponentiallyTight_of_tendsto_cgf`, `hasLDP_of_tendsto_cgf`) for arbitrary families of
probability measures on `ℝ` along a nontrivial filter `l` with speed `ε i → 0⁺`; Cramér's theorem
with all exponential moments as a corollary (`hasLDP_empiricalMean_of_tendsto_cgf`); nontrivial
continuous Gaussian witnesses (`hasLDP_gaussianReal_inv`, `hasLDP_gaussianReal_shifted_inv`); and a
sharp Rademacher counterexample (`not_hasWeakLDP_rademacherMeasure`,
`not_hasLDP_rademacherMeasure`) demonstrating failure when `Λ` fails to be differentiable at `0`.

## Main declarations

- `ProbabilityTheory.gartnerEllisRate`, `ProbabilityTheory.gartnerEllisRate_def`,
  `ProbabilityTheory.le_gartnerEllisRate`, `ProbabilityTheory.gartnerEllisRate_le_iff`,
  `ProbabilityTheory.lowerSemicontinuous_gartnerEllisRate`,
  `ProbabilityTheory.gartnerEllisRate_combo_le`, `ProbabilityTheory.convexOn_gartnerEllisRate`,
  `ProbabilityTheory.exists_linear_le_gartnerEllisRate`,
  `ProbabilityTheory.isGoodRateFunction_gartnerEllisRate`,
  `ProbabilityTheory.gartnerEllisRate_deriv_eq`,
  `ProbabilityTheory.gartnerEllisRate_deriv_zero_eq_zero`,
  `ProbabilityTheory.gartnerEllisRate_quadratic`.
- `ProbabilityTheory.eq_zero_of_tendsto_cgf`, `ProbabilityTheory.convexOn_of_tendsto_cgf`,
  `ProbabilityTheory.isExponentiallyTight_of_tendsto_cgf`,
  `ProbabilityTheory.hasWeakLDP_of_tendsto_cgf`, `ProbabilityTheory.hasLDP_of_tendsto_cgf`.
- `ProbabilityTheory.gartnerEllisRate_cgf_eq_cramerRate`,
  `ProbabilityTheory.hasLDP_empiricalMean_of_tendsto_cgf`.
- `ProbabilityTheory.hasLDP_gaussianReal_inv`, `ProbabilityTheory.hasLDP_gaussianReal_shifted_inv`,
  `ProbabilityTheory.tendsto_cgf_rademacherMeasure`, `ProbabilityTheory.gartnerEllisRate_abs`,
  `ProbabilityTheory.not_hasWeakLDP_rademacherMeasure`,
  `ProbabilityTheory.not_hasLDP_rademacherMeasure`,
  `ProbabilityTheory.exists_tendsto_cgf_not_differentiable_not_hasLDP`.

## References

* Viktor Skorniakov, Ugnė Čižikovienė, *On the Optimal Pairwise Group Testing Algorithm*,
  arXiv:2207.10331 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Legendre–Fenchel Gärtner–Ellis Rate Function and Structural Properties -/

section RateFunction

/-- One-dimensional Legendre–Fenchel Gärtner–Ellis rate function
`Λ^*(x) = sup_{t ∈ ℝ} (t x - Λ(t))` in `ℝ≥0∞`. -/
def gartnerEllisRate (Λ : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  sSup ((fun t : ℝ ↦ ENNReal.ofReal (t * x - Λ t)) '' univ)

/-- Definitional expansion of `gartnerEllisRate`. -/
theorem gartnerEllisRate_def (Λ : ℝ → ℝ) (x : ℝ) :
    gartnerEllisRate Λ x = sSup ((fun t : ℝ ↦ ENNReal.ofReal (t * x - Λ t)) '' univ) := rfl

/-- Pointwise Legendre–Fenchel lower bound for `gartnerEllisRate`. -/
theorem le_gartnerEllisRate (Λ : ℝ → ℝ) (t x : ℝ) :
    ENNReal.ofReal (t * x - Λ t) ≤ gartnerEllisRate Λ x :=
  le_sSup ⟨t, mem_univ t, rfl⟩

/-- Characterization of upper bounds on `gartnerEllisRate Λ x`. -/
theorem gartnerEllisRate_le_iff {Λ : ℝ → ℝ} {x : ℝ} {α : ℝ≥0∞} :
    gartnerEllisRate Λ x ≤ α ↔ ∀ t : ℝ, ENNReal.ofReal (t * x - Λ t) ≤ α := by
  rw [gartnerEllisRate_def, sSup_le_iff]
  exact ⟨fun h t ↦ h _ ⟨t, mem_univ t, rfl⟩, fun h _ ⟨t, _, ht⟩ ↦ ht ▸ h t⟩

/-- `gartnerEllisRate Λ` is lower semicontinuous on `ℝ` as a supremum of continuous functions. -/
theorem lowerSemicontinuous_gartnerEllisRate (Λ : ℝ → ℝ) :
    LowerSemicontinuous (gartnerEllisRate Λ) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro α
  have h_eq : (gartnerEllisRate Λ ⁻¹' Iic α) =
      ⋂ t : ℝ, (fun x : ℝ ↦ ENNReal.ofReal (t * x - Λ t)) ⁻¹' Iic α := by
    ext x; simp [gartnerEllisRate_le_iff]
  rw [h_eq]
  exact isClosed_iInter fun t ↦ isClosed_Iic.preimage
    (ENNReal.continuous_ofReal.comp ((continuous_const.mul continuous_id).sub continuous_const))

/-- Convexity inequality for `gartnerEllisRate Λ` in `ℝ≥0∞` for `a + b = 1` in `ℝ≥0`. -/
theorem gartnerEllisRate_combo_le (Λ : ℝ → ℝ) {x y : ℝ} {a b : ℝ≥0} (hab : a + b = 1) :
    gartnerEllisRate Λ ((a : ℝ) * x + (b : ℝ) * y) ≤
      (a : ℝ≥0∞) * gartnerEllisRate Λ x + (b : ℝ≥0∞) * gartnerEllisRate Λ y := by
  rw [gartnerEllisRate_le_iff]; intro t
  have habR : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  have hsplit : t * ((a : ℝ) * x + (b : ℝ) * y) - Λ t =
      (a : ℝ) * (t * x - Λ t) + (b : ℝ) * (t * y - Λ t) := by
    linear_combination Λ t * habR
  calc ENNReal.ofReal (t * ((a : ℝ) * x + (b : ℝ) * y) - Λ t)
    _ ≤ ENNReal.ofReal ((a : ℝ) * (t * x - Λ t)) + ENNReal.ofReal ((b : ℝ) * (t * y - Λ t)) :=
        hsplit ▸ ENNReal.ofReal_add_le
    _ = (a : ℝ≥0∞) * ENNReal.ofReal (t * x - Λ t) +
          (b : ℝ≥0∞) * ENNReal.ofReal (t * y - Λ t) := by
        rw [ENNReal.ofReal_mul a.coe_nonneg, ENNReal.ofReal_mul b.coe_nonneg,
          ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
    _ ≤ (a : ℝ≥0∞) * gartnerEllisRate Λ x + (b : ℝ≥0∞) * gartnerEllisRate Λ y := by
        gcongr <;> exact le_gartnerEllisRate Λ t _

/-- `gartnerEllisRate Λ` is convex on `ℝ` (`ConvexOn ℝ≥0 univ`). -/
theorem convexOn_gartnerEllisRate (Λ : ℝ → ℝ) : ConvexOn ℝ≥0 univ (gartnerEllisRate Λ) :=
  ⟨convex_univ, fun _ _ _ _ a b _ _ hab ↦ by
    rw [NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul,
      ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
    exact gartnerEllisRate_combo_le Λ hab⟩

/-- Linear coercivity of `gartnerEllisRate Λ` for every finite real function `Λ : ℝ → ℝ`. -/
theorem exists_linear_le_gartnerEllisRate (Λ : ℝ → ℝ) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ x : ℝ, ENNReal.ofReal (|x| - b) ≤ gartnerEllisRate Λ x := by
  let b : ℝ := max (max (Λ 1) (Λ (-1))) 0
  refine ⟨b, le_max_right _ _, fun x ↦ ?_⟩
  rcases le_total 0 x with hx | hx
  · refine (ENNReal.ofReal_le_ofReal ?_).trans (le_gartnerEllisRate Λ 1 x)
    rw [abs_of_nonneg hx, one_mul]
    linarith [(le_max_left _ _).trans (le_max_left _ _ : max (Λ 1) (Λ (-1)) ≤ b)]
  · refine (ENNReal.ofReal_le_ofReal ?_).trans (le_gartnerEllisRate Λ (-1) x)
    rw [abs_of_nonpos hx, neg_one_mul]
    linarith [(le_max_right _ _).trans (le_max_left _ _ : max (Λ 1) (Λ (-1)) ≤ b)]

/-- `gartnerEllisRate Λ` is unconditionally a good rate function on `ℝ` for every `Λ : ℝ → ℝ`. -/
theorem isGoodRateFunction_gartnerEllisRate (Λ : ℝ → ℝ) :
    IsGoodRateFunction (gartnerEllisRate Λ) := by
  obtain ⟨b, _, hcoerc⟩ := exists_linear_le_gartnerEllisRate Λ
  refine ⟨lowerSemicontinuous_gartnerEllisRate Λ, fun α hα ↦ ?_⟩
  lift α to ℝ≥0 using hα
  refine (isCompact_Icc (a := -((α : ℝ) + b)) (b := (α : ℝ) + b)).of_isClosed_subset
    ((lowerSemicontinuous_gartnerEllisRate Λ).isClosed_preimage _) fun x hx ↦ abs_le.mp ?_
  have hle : ENNReal.ofReal (|x| - b) ≤ ENNReal.ofReal (α : ℝ) := by
    simpa [ENNReal.ofReal_coe_nnreal] using (hcoerc x).trans hx
  have hreal : |x| - b ≤ (α : ℝ) := (le_total (|x| - b) 0).elim (·.trans α.coe_nonneg)
    fun _ ↦ (ENNReal.ofReal_le_ofReal_iff α.coe_nonneg).mp hle
  linarith

private lemma mul_sub_le_of_convexOn_hasDerivAt {Λ : ℝ → ℝ} (hΛ : ConvexOn ℝ univ Λ)
    {t x : ℝ} (hderiv : HasDerivAt Λ x t) (s : ℝ) : s * x - Λ s ≤ t * x - Λ t := by
  rcases lt_trichotomy s t with hst | rfl | hts
  · have hslope := hΛ.slope_le_of_hasDerivAt (mem_univ s) (mem_univ t) hst hderiv
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hst)] at hslope; linarith
  · exact le_rfl
  · have hslope := hΛ.le_slope_of_hasDerivAt (mem_univ t) (mem_univ s) hts hderiv
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hts)] at hslope; linarith

/-- For convex `Λ`, at any point `x = Λ'(t)`, `gartnerEllisRate Λ x` attains its supremum at `t`. -/
theorem gartnerEllisRate_deriv_eq {Λ : ℝ → ℝ} (hΛ : ConvexOn ℝ univ Λ) {t x : ℝ}
    (hderiv : HasDerivAt Λ x t) :
    gartnerEllisRate Λ x = ENNReal.ofReal (t * x - Λ t) :=
  le_antisymm (gartnerEllisRate_le_iff.mpr fun s ↦
    ENNReal.ofReal_le_ofReal (mul_sub_le_of_convexOn_hasDerivAt hΛ hderiv s))
    (le_gartnerEllisRate Λ t x)

/-- If `Λ` is convex on `ℝ` with `Λ 0 = 0` and differentiable at `0`, then
`gartnerEllisRate Λ (deriv Λ 0) = 0`. -/
theorem gartnerEllisRate_deriv_zero_eq_zero {Λ : ℝ → ℝ} (hΛ : ConvexOn ℝ univ Λ)
    (h0 : Λ 0 = 0) (hdiff : DifferentiableAt ℝ Λ 0) :
    gartnerEllisRate Λ (deriv Λ 0) = 0 := by
  rw [gartnerEllisRate_deriv_eq hΛ hdiff.hasDerivAt, zero_mul, h0, sub_zero, ENNReal.ofReal_zero]

/-- Explicit Gärtner–Ellis rate function for a quadratic cumulant-generating function
`t ↦ m * t + v * t ^ 2 / 2` with `v > 0`. -/
theorem gartnerEllisRate_quadratic (m : ℝ) {v : ℝ} (hv : 0 < v) (x : ℝ) :
    gartnerEllisRate (fun t : ℝ ↦ m * t + v * t ^ 2 / 2) x =
      ENNReal.ofReal ((x - m) ^ 2 / (2 * v)) := by
  refine le_antisymm (gartnerEllisRate_le_iff.mpr fun t ↦ ENNReal.ofReal_le_ofReal ?_)
    ((le_of_eq ?_).trans (le_gartnerEllisRate _ ((x - m) / v) x))
  · have hid : t * x - (m * t + v * t ^ 2 / 2) =
        (x - m) ^ 2 / (2 * v) - v / 2 * (t - (x - m) / v) ^ 2 := by field_simp [hv.ne']; ring
    linarith [show 0 ≤ v / 2 * (t - (x - m) / v) ^ 2 by positivity]
  · congr 1; field_simp [hv.ne']; ring

end RateFunction

/-! ### Convexity, Exponential Tightness, and the 1D Gärtner–Ellis Theorem -/

section GartnerEllis

variable {ι : Type*} {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} {μ : ι → Measure ℝ}

/-- If `ε i * cgf id (μ i) (t / ε i) → Λ t` along a nontrivial filter `l` for probability
measures `μ i`, then `Λ 0 = 0`. -/
theorem eq_zero_of_tendsto_cgf [∀ i, IsProbabilityMeasure (μ i)] {Λ : ℝ → ℝ}
    (hcgf : ∀ t : ℝ, Tendsto (fun i ↦ (ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ))) l (𝓝 (Λ t))) :
    Λ 0 = 0 :=
  tendsto_nhds_unique (hcgf 0) (by simp [zero_div, cgf_zero, mul_zero])

/-- **Convexity of the limiting scaled CGF**: via Hölder's inequality for `ENNReal.lintegral`,
any pointwise limit `Λ t` of `ε i * cgf id (μ i) (t / ε i)` is convex on `ℝ`. -/
theorem convexOn_of_tendsto_cgf [∀ i, IsProbabilityMeasure (μ i)] {Λ : ℝ → ℝ}
    (hε_pos : ∀ᶠ i in l, 0 < ε i)
    (hint : ∀ t : ℝ, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ exp ((t / (ε i : ℝ)) * x)) (μ i))
    (hcgf : ∀ t : ℝ, Tendsto (fun i ↦ (ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ))) l (𝓝 (Λ t))) :
    ConvexOn ℝ univ Λ := by
  refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hev : ∀ᶠ i in l, (ε i : ℝ) * cgf id (μ i) ((a * t₁ + b * t₂) / (ε i : ℝ)) ≤
      a * ((ε i : ℝ) * cgf id (μ i) (t₁ / (ε i : ℝ))) +
        b * ((ε i : ℝ) * cgf id (μ i) (t₂ / (ε i : ℝ))) := by
    filter_upwards [hε_pos, hint t₁, hint t₂, hint (a * t₁ + b * t₂)] with i hi ht₁ ht₂ ht
    have he : 0 < (ε i : ℝ) := NNReal.coe_pos.mpr hi
    let f : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (exp ((t₁ / (ε i : ℝ)) * x))
    let g : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (exp ((t₂ / (ε i : ℝ)) * x))
    have hholder := ENNReal.lintegral_mul_norm_pow_le (μ := μ i) (f := f) (g := g)
      (by fun_prop) (by fun_prop) ha hb hab
    have hlhs : ∫⁻ x, f x ^ a * g x ^ b ∂(μ i) =
        ENNReal.ofReal (mgf id (μ i) ((a * t₁ + b * t₂) / (ε i : ℝ))) := by
      have hfg : (fun x ↦ f x ^ a * g x ^ b) =
          fun x ↦ ENNReal.ofReal (exp (((a * t₁ + b * t₂) / (ε i : ℝ)) * x)) := by
        ext x; dsimp only [f, g]
        rw [ENNReal.ofReal_rpow_of_nonneg (exp_pos _).le ha,
          ENNReal.ofReal_rpow_of_nonneg (exp_pos _).le hb,
          ← exp_mul, ← exp_mul, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
        congr 2; ring
      rw [hfg, ← ofReal_integral_eq_lintegral_ofReal ht (ae_of_all _ fun _ ↦ (exp_pos _).le)]; rfl
    have hrhs1 : (∫⁻ x, f x ∂(μ i)) ^ a = ENNReal.ofReal (mgf id (μ i) (t₁ / (ε i : ℝ)) ^ a) := by
      rw [← ofReal_integral_eq_lintegral_ofReal ht₁ (ae_of_all _ fun _ ↦ (exp_pos _).le)]
      change (ENNReal.ofReal (mgf id (μ i) (t₁ / (ε i : ℝ)))) ^ a = _
      rw [ENNReal.ofReal_rpow_of_nonneg mgf_nonneg ha]
    have hrhs2 : (∫⁻ x, g x ∂(μ i)) ^ b = ENNReal.ofReal (mgf id (μ i) (t₂ / (ε i : ℝ)) ^ b) := by
      rw [← ofReal_integral_eq_lintegral_ofReal ht₂ (ae_of_all _ fun _ ↦ (exp_pos _).le)]
      change (ENNReal.ofReal (mgf id (μ i) (t₂ / (ε i : ℝ)))) ^ b = _
      rw [ENNReal.ofReal_rpow_of_nonneg mgf_nonneg hb]
    have hnn1 : 0 ≤ mgf id (μ i) (t₁ / (ε i : ℝ)) ^ a := rpow_nonneg mgf_nonneg a
    have hnn2 : 0 ≤ mgf id (μ i) (t₂ / (ε i : ℝ)) ^ b := rpow_nonneg mgf_nonneg b
    rw [hlhs, hrhs1, hrhs2, ← ENNReal.ofReal_mul hnn1] at hholder
    have hmgf_le : mgf id (μ i) ((a * t₁ + b * t₂) / (ε i : ℝ)) ≤
        mgf id (μ i) (t₁ / (ε i : ℝ)) ^ a * mgf id (μ i) (t₂ / (ε i : ℝ)) ^ b :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hnn1 hnn2)).mp hholder
    have hm1 : 0 < mgf id (μ i) (t₁ / (ε i : ℝ)) := mgf_pos ht₁
    have hm2 : 0 < mgf id (μ i) (t₂ / (ε i : ℝ)) := mgf_pos ht₂
    have hcgf_le : cgf id (μ i) ((a * t₁ + b * t₂) / (ε i : ℝ)) ≤
        a * cgf id (μ i) (t₁ / (ε i : ℝ)) + b * cgf id (μ i) (t₂ / (ε i : ℝ)) := by
      have hlog := Real.log_le_log (mgf_pos ht) hmgf_le
      rwa [log_mul (rpow_pos_of_pos hm1 a).ne' (rpow_pos_of_pos hm2 b).ne',
        log_rpow hm1, log_rpow hm2] at hlog
    calc (ε i : ℝ) * cgf id (μ i) ((a * t₁ + b * t₂) / (ε i : ℝ))
      _ ≤ (ε i : ℝ) * (a * cgf id (μ i) (t₁ / (ε i : ℝ)) +
            b * cgf id (μ i) (t₂ / (ε i : ℝ))) := mul_le_mul_of_nonneg_left hcgf_le he.le
      _ = _ := by ring
  exact le_of_tendsto_of_tendsto (hcgf (a * t₁ + b * t₂))
    (((hcgf t₁).const_mul a).add ((hcgf t₂).const_mul b)) hev

private lemma mul_log_le_of_measureReal_le_exp {ν : Measure ℝ} [IsFiniteMeasure ν] {S : Set ℝ}
    {e : ℝ≥0} (he : 0 < e) {y : ℝ} (hS : ν.real S ≤ exp y) :
    ((e : ℝ) : EReal) * ENNReal.log (ν S) ≤ (((e : ℝ) * y : ℝ) : EReal) := by
  have hlog : ENNReal.log (ν S) ≤ (y : EReal) := by
    calc ENNReal.log (ν S)
      _ = ENNReal.log (ENNReal.ofReal (ν.real S)) := by rw [ofReal_measureReal]
      _ ≤ ENNReal.log (ENNReal.ofReal (exp y)) := ENNReal.log_monotone (ENNReal.ofReal_le_ofReal hS)
      _ = (y : EReal) := by rw [ENNReal.log_ofReal_of_pos (exp_pos y), Real.log_exp]
  exact (mul_le_mul_of_nonneg_left hlog (EReal.coe_nonneg.mpr he.le)).trans_eq
    (EReal.coe_mul _ _).symm

private lemma limsup_mul_log_Ici_le [∀ i, IsProbabilityMeasure (μ i)] {Λ : ℝ → ℝ}
    (hε_pos : ∀ᶠ i in l, 0 < ε i)
    (hint : ∀ t : ℝ, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ exp ((t / (ε i : ℝ)) * x)) (μ i))
    (hcgf : ∀ t : ℝ, Tendsto (fun i ↦ (ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ))) l (𝓝 (Λ t)))
    {t : ℝ} (ht : 0 ≤ t) (x₀ : ℝ) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i {x | x₀ ≤ x})) l ≤
      ((-(t * x₀ - Λ t) : ℝ) : EReal) := by
  have hev : ∀ᶠ i in l, ((ε i : ℝ) : EReal) * ENNReal.log (μ i {x | x₀ ≤ x}) ≤
      (((ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ)) - t * x₀ : ℝ) : EReal) := by
    filter_upwards [hε_pos, hint t] with i hi hint_t
    have he : 0 < (ε i : ℝ) := NNReal.coe_pos.mpr hi
    refine (mul_log_le_of_measureReal_le_exp hi
      (measure_ge_le_exp_cgf (X := id) (μ := μ i) x₀ (div_nonneg ht he.le) hint_t)).trans_eq ?_
    congr 1; field_simp [he.ne']; ring
  have hlim : Tendsto
      (fun i ↦ (((ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ)) - t * x₀ : ℝ) : EReal)) l
      (𝓝 ((-(t * x₀ - Λ t) : ℝ) : EReal)) := by
    simpa [neg_sub] using EReal.tendsto_coe.mpr ((hcgf t).sub_const (t * x₀))
  exact (limsup_le_limsup hev).trans_eq hlim.limsup_eq

private lemma limsup_mul_log_Iic_le [∀ i, IsProbabilityMeasure (μ i)] {Λ : ℝ → ℝ}
    (hε_pos : ∀ᶠ i in l, 0 < ε i)
    (hint : ∀ t : ℝ, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ exp ((t / (ε i : ℝ)) * x)) (μ i))
    (hcgf : ∀ t : ℝ, Tendsto (fun i ↦ (ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ))) l (𝓝 (Λ t)))
    {t : ℝ} (ht : t ≤ 0) (x₀ : ℝ) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i {x | x ≤ x₀})) l ≤
      ((-(t * x₀ - Λ t) : ℝ) : EReal) := by
  have hev : ∀ᶠ i in l, ((ε i : ℝ) : EReal) * ENNReal.log (μ i {x | x ≤ x₀}) ≤
      (((ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ)) - t * x₀ : ℝ) : EReal) := by
    filter_upwards [hε_pos, hint t] with i hi hint_t
    have he : 0 < (ε i : ℝ) := NNReal.coe_pos.mpr hi
    refine (mul_log_le_of_measureReal_le_exp hi (measure_le_le_exp_cgf (X := id) (μ := μ i) x₀
      (div_nonpos_of_nonpos_of_nonneg ht he.le) hint_t)).trans_eq ?_
    congr 1; field_simp [he.ne']; ring
  have hlim : Tendsto
      (fun i ↦ (((ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ)) - t * x₀ : ℝ) : EReal)) l
      (𝓝 ((-(t * x₀ - Λ t) : ℝ) : EReal)) := by
    simpa [neg_sub] using EReal.tendsto_coe.mpr ((hcgf t).sub_const (t * x₀))
  exact (limsup_le_limsup hev).trans_eq hlim.limsup_eq

private lemma limsup_mul_log_ball_le [∀ i, IsProbabilityMeasure (μ i)] {Λ : ℝ → ℝ}
    (hε_pos : ∀ᶠ i in l, 0 < ε i)
    (hint : ∀ t : ℝ, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ exp ((t / (ε i : ℝ)) * x)) (μ i))
    (hcgf : ∀ t : ℝ, Tendsto (fun i ↦ (ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ))) l (𝓝 (Λ t)))
    (t x δ : ℝ) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.ball x δ))) l ≤
      ((-((t * x - Λ t) - |t| * δ) : ℝ) : EReal) := by
  rcases le_total 0 t with ht | ht
  · have hsub : Metric.ball x δ ⊆ {y : ℝ | x - δ ≤ y} := fun y hy ↦ by
      rw [Metric.mem_ball, Real.dist_eq] at hy; simp only [mem_ofPred_eq]
      linarith [(abs_lt.mp hy).1]
    refine (limsup_le_limsup (Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
      (ENNReal.log_monotone (measure_mono hsub)) (EReal.coe_nonneg.mpr (ε i).val_nonneg))).trans ?_
    refine (limsup_mul_log_Ici_le hε_pos hint hcgf ht (x - δ)).trans_eq ?_
    rw [abs_of_nonneg ht]; congr 1; ring
  · have hsub : Metric.ball x δ ⊆ {y : ℝ | y ≤ x + δ} := fun y hy ↦ by
      rw [Metric.mem_ball, Real.dist_eq] at hy; simp only [mem_ofPred_eq]
      linarith [(abs_lt.mp hy).2]
    refine (limsup_le_limsup (Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
      (ENNReal.log_monotone (measure_mono hsub)) (EReal.coe_nonneg.mpr (ε i).val_nonneg))).trans ?_
    refine (limsup_mul_log_Iic_le hε_pos hint hcgf ht (x + δ)).trans_eq ?_
    rw [abs_of_nonpos ht]; congr 1; ring

/-- **Exponential tightness under finite limiting scaled CGF**: Chernoff bounds at `t = ±1`
imply exponential tightness on `ℝ`. -/
theorem isExponentiallyTight_of_tendsto_cgf [∀ i, IsProbabilityMeasure (μ i)] {Λ : ℝ → ℝ}
    (hε_pos : ∀ᶠ i in l, 0 < ε i) (hε_tendsto : Tendsto ε l (𝓝 0))
    (hint : ∀ t : ℝ, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ exp ((t / (ε i : ℝ)) * x)) (μ i))
    (hcgf : ∀ t : ℝ, Tendsto (fun i ↦ (ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ))) l (𝓝 (Λ t))) :
    IsExponentiallyTight l ε μ := by
  rw [isExponentiallyTight_def]; intro M
  let R : ℝ := (M : ℝ) + max (Λ 1) (Λ (-1)) + 2
  refine ⟨Icc (-R) R, isCompact_Icc, ?_⟩
  have hsub : (Icc (-R) R)ᶜ ⊆ {x : ℝ | R ≤ x} ∪ {x : ℝ | x ≤ -R} := fun x hx ↦ by
    rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hx
    exact hx.elim (fun h ↦ Or.inr h.le) (fun h ↦ Or.inl h.le)
  have hmono : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Icc (-R) R)ᶜ)) l ≤
      max (limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i {x : ℝ | R ≤ x})) l)
          (limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i {x : ℝ | x ≤ -R})) l) :=
    (limsup_le_limsup (Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
      (ENNReal.log_monotone (measure_mono hsub)) (EReal.coe_nonneg.mpr (ε i).val_nonneg))).trans_eq
      (limsup_mul_log_measure_union hε_tendsto μ _ _)
  refine hmono.trans_lt (max_lt ?_ ?_)
  · refine (limsup_mul_log_Ici_le hε_pos hint hcgf zero_le_one R).trans_lt ?_
    rw [← EReal.coe_neg, EReal.coe_lt_coe_iff]; linarith [le_max_left (Λ 1) (Λ (-1))]
  · refine (limsup_mul_log_Iic_le hε_pos hint hcgf (by norm_num : (-1 : ℝ) ≤ 0) (-R)).trans_lt ?_
    rw [← EReal.coe_neg, EReal.coe_lt_coe_iff]; linarith [le_max_right (Λ 1) (Λ (-1))]

private lemma exists_mul_sub_gt_of_lt_gartnerEllisRate {Λ : ℝ → ℝ} (hΛ0 : Λ 0 = 0)
    {x r : ℝ} (hr : (r : EReal) < (gartnerEllisRate Λ x : EReal)) :
    ∃ t : ℝ, r < t * x - Λ t := by
  rcases lt_or_ge r 0 with hr0 | hr0
  · exact ⟨0, by simpa [hΛ0] using hr0⟩
  · have hofReal : ENNReal.ofReal r < gartnerEllisRate Λ x := by
      rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hr0]
      exact hr
    obtain ⟨_, ⟨t, _, rfl⟩, ht⟩ := lt_sSup_iff.mp hofReal
    have hpos : 0 < t * x - Λ t := by
      by_contra hle; push Not at hle
      simp [ENNReal.ofReal_of_nonpos hle] at ht
    exact ⟨t, (ENNReal.ofReal_lt_ofReal_iff hpos).mp ht⟩

private lemma gartnerEllis_compact_upper_bound [∀ i, IsProbabilityMeasure (μ i)] {Λ : ℝ → ℝ}
    (hε_pos : ∀ᶠ i in l, 0 < ε i) (hε_tendsto : Tendsto ε l (𝓝 0))
    (hint : ∀ t : ℝ, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ exp ((t / (ε i : ℝ)) * x)) (μ i))
    (hcgf : ∀ t : ℝ, Tendsto (fun i ↦ (ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ))) l (𝓝 (Λ t)))
    {K : Set ℝ} (hK : IsCompact K) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i K)) l ≤
      -(↑(sInf (gartnerEllisRate Λ '' K)) : EReal) := by
  have hΛ0 : Λ 0 = 0 := eq_zero_of_tendsto_cgf hcgf
  refine EReal.le_of_forall_lt_iff_le.1 fun r hr ↦ ?_
  have hball_spec : ∀ x : K, ∃ t δ : ℝ, 0 < δ ∧
      ((-((t * (x : ℝ) - Λ t) - |t| * δ) : ℝ) : EReal) ≤ (r : EReal) := by
    intro ⟨x, hx⟩
    have hr' : -((r : EReal)) < ↑(sInf (gartnerEllisRate Λ '' K)) := EReal.neg_lt_of_neg_lt hr
    rw [← EReal.coe_neg] at hr'
    obtain ⟨t, ht⟩ := exists_mul_sub_gt_of_lt_gartnerEllisRate hΛ0
      (hr'.trans_le (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (sInf_le (mem_image_of_mem _ hx))))
    let δ : ℝ := ((t * x - Λ t) + r) / (|t| + 1)
    refine ⟨t, δ, div_pos (by linarith) (by positivity), EReal.coe_le_coe_iff.mpr ?_⟩
    have hmul : |t| * δ ≤ (t * x - Λ t) + r := by
      dsimp only [δ]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg t]
    linarith
  choose t δ hδ_pos hδ_bound using hball_spec
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K ↦ Metric.ball (x : ℝ) (δ x))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hδ_pos ⟨x, hx⟩)⟩)
  exact ((limsup_le_limsup (Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
    (ENNReal.log_monotone (measure_mono hs)) (EReal.coe_nonneg.mpr (ε i).val_nonneg))).trans_eq
    (limsup_mul_log_measure_biUnion_finset hε_tendsto hε_pos μ s
      (fun x : K ↦ Metric.ball (x : ℝ) (δ x)))).trans (Finset.sup_le fun x _ ↦
        (limsup_mul_log_ball_le hε_pos hint hcgf (t x) x (δ x)).trans (hδ_bound x))

omit [l.NeBot] in
private lemma gartnerEllis_tilted_ball_ge_half [∀ i, IsProbabilityMeasure (μ i)] {Λ : ℝ → ℝ}
    (hε_pos : ∀ᶠ i in l, 0 < ε i) (hε_tendsto : Tendsto ε l (𝓝 0))
    (hint : ∀ t : ℝ, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ exp ((t / (ε i : ℝ)) * x)) (μ i))
    (hcgf : ∀ t : ℝ, Tendsto (fun i ↦ (ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ))) l (𝓝 (Λ t)))
    {t₁ x₁ r : ℝ} (hderiv : HasDerivAt Λ x₁ t₁) (hr : 0 < r) :
    ∀ᶠ i in l, ENNReal.ofReal (1 / 2) ≤
      ((μ i).tilted (fun x : ℝ ↦ (t₁ / (ε i : ℝ)) * x)) (Metric.ball x₁ r) := by
  have hslope := Metric.tendsto_nhds.mp hderiv.tendsto_slope_zero (r / 2) (half_pos hr)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hslope
  obtain ⟨ρ, hρ, hρ_spec⟩ := hslope
  let u : ℝ := ρ / 2
  have hu : 0 < u := half_pos hρ
  have hu_lt : u < ρ := half_lt_self hρ
  have hright_gap : u * r / 2 < u * (x₁ + r) - (Λ (t₁ + u) - Λ t₁) := by
    have hs := hρ_spec (y := u) (by rw [Real.dist_eq, sub_zero, abs_of_pos hu]; exact hu_lt) hu.ne'
    rw [Real.dist_eq, smul_eq_mul] at hs
    have hmul := mul_lt_mul_of_pos_left (abs_lt.mp hs).2 hu
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hu.ne', one_mul] at hmul; linarith
  have hleft_gap : u * r / 2 < (-u) * (x₁ - r) - (Λ (t₁ - u) - Λ t₁) := by
    have hs := hρ_spec (y := -u) (by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hu]; exact hu_lt) (neg_ne_zero.mpr hu.ne')
    rw [Real.dist_eq, smul_eq_mul, show t₁ + -u = t₁ - u by ring] at hs
    have hmul := mul_lt_mul_of_pos_left (abs_lt.mp hs).1 hu
    have hcancel : u * ((-u)⁻¹ * (Λ (t₁ - u) - Λ t₁)) = -(Λ (t₁ - u) - Λ t₁) := by
      field_simp [hu.ne']
    rw [mul_sub, hcancel] at hmul; linarith
  let c : ℝ := u * r / 4
  have hc : 0 < c := by positivity
  have hev_log4 : ∀ᶠ i in l, (ε i : ℝ) * Real.log 4 ≤ c :=
    (Metric.tendsto_nhds.mp (by
      simpa using (NNReal.tendsto_coe.mpr hε_tendsto).mul_const (Real.log 4) :
      Tendsto (fun i ↦ (ε i : ℝ) * Real.log 4) l (𝓝 0)) c hc).mono fun i hi ↦ by
      rw [Real.dist_eq, sub_zero] at hi; exact (le_abs_self _).trans hi.le
  have hev_right : ∀ᶠ i in l, (ε i : ℝ) * cgf id (μ i) ((t₁ + u) / (ε i : ℝ)) -
      (ε i : ℝ) * cgf id (μ i) (t₁ / (ε i : ℝ)) ≤ u * (x₁ + r) - c :=
    ((hcgf (t₁ + u)).sub (hcgf t₁)).eventually (ge_mem_nhds (by
      have hur : 0 < u * r := mul_pos hu hr; dsimp only [c]; linarith))
  have hev_left : ∀ᶠ i in l, (ε i : ℝ) * cgf id (μ i) ((t₁ - u) / (ε i : ℝ)) -
      (ε i : ℝ) * cgf id (μ i) (t₁ / (ε i : ℝ)) ≤ (-u) * (x₁ - r) - c :=
    ((hcgf (t₁ - u)).sub (hcgf t₁)).eventually (ge_mem_nhds (by
      have hur : 0 < u * r := mul_pos hu hr; dsimp only [c]; linarith))
  filter_upwards [hε_pos, hint t₁, hint (t₁ + u), hint (t₁ - u),
    hev_log4, hev_right, hev_left] with i hi ht₁ ht_pos ht_neg h4 hR hL
  have he : 0 < (ε i : ℝ) := NNReal.coe_pos.mpr hi
  let Q : Measure ℝ := (μ i).tilted (fun x : ℝ ↦ (t₁ / (ε i : ℝ)) * x)
  have hQ_prob : IsProbabilityMeasure Q := isProbabilityMeasure_tilted ht₁
  have hQ_int (s : ℝ) (hs : Integrable (fun x : ℝ ↦ exp (((t₁ + s) / (ε i : ℝ)) * x)) (μ i)) :
      Integrable (fun x : ℝ ↦ exp ((s / (ε i : ℝ)) * x)) Q :=
    (integrable_tilted_iff ht₁ (fun x : ℝ ↦ exp ((s / (ε i : ℝ)) * x))).mpr
      (hs.congr (ae_of_all _ fun x ↦ by simp only [smul_eq_mul, ← exp_add]; congr 2; ring))
  have hQ_cgf (s : ℝ) (hs : Integrable (fun x : ℝ ↦ exp (((t₁ + s) / (ε i : ℝ)) * x)) (μ i)) :
      cgf id Q (s / (ε i : ℝ)) =
        cgf id (μ i) ((t₁ + s) / (ε i : ℝ)) - cgf id (μ i) (t₁ / (ε i : ℝ)) := by
    have hmgf : mgf id Q (s / (ε i : ℝ)) =
        mgf id (μ i) ((t₁ + s) / (ε i : ℝ)) / mgf id (μ i) (t₁ / (ε i : ℝ)) := by
      rw [mgf, show Q = (μ i).tilted (fun x : ℝ ↦ (t₁ / (ε i : ℝ)) * id x) from rfl,
        integral_tilted_mul_eq_mgf, mgf, mgf, ← integral_div]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [id_def, smul_eq_mul, div_mul_eq_mul_div, ← exp_add]
      congr 2; ring
    rw [cgf, cgf, cgf, hmgf,
      Real.log_div (mgf_pos (X := id) hs).ne' (mgf_pos (X := id) ht₁).ne']
  have hlog4 : (1 / 4 : ℝ) = exp (-Real.log 4) := by rw [exp_neg, exp_log (by norm_num)]; norm_num
  have htail_R : Q.real {x : ℝ | x₁ + r ≤ x} ≤ 1 / 4 := by
    refine (measure_ge_le_exp_cgf (X := id) (μ := Q) (x₁ + r) (div_nonneg hu.le he.le)
      (hQ_int u ht_pos)).trans ?_
    rw [hlog4, exp_le_exp, hQ_cgf u ht_pos]
    refine le_of_mul_le_mul_left ?_ he
    have hid : (ε i : ℝ) * (-(u / (ε i : ℝ)) * (x₁ + r) + (cgf id (μ i) ((t₁ + u) / (ε i : ℝ)) -
        cgf id (μ i) (t₁ / (ε i : ℝ)))) = ((ε i : ℝ) * cgf id (μ i) ((t₁ + u) / (ε i : ℝ)) -
          (ε i : ℝ) * cgf id (μ i) (t₁ / (ε i : ℝ))) - u * (x₁ + r) := by
      field_simp [he.ne']; ring
    linarith
  have htail_L : Q.real {x : ℝ | x ≤ x₁ - r} ≤ 1 / 4 := by
    refine (measure_le_le_exp_cgf (X := id) (μ := Q) (x₁ - r)
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.le) he.le)
      (hQ_int (-u) (by simpa only [sub_eq_add_neg] using ht_neg))).trans ?_
    rw [hlog4, exp_le_exp, hQ_cgf (-u) (by simpa only [sub_eq_add_neg] using ht_neg)]
    refine le_of_mul_le_mul_left ?_ he
    have hid : (ε i : ℝ) * (-(-u / (ε i : ℝ)) * (x₁ - r) +
        (cgf id (μ i) ((t₁ + -u) / (ε i : ℝ)) - cgf id (μ i) (t₁ / (ε i : ℝ)))) =
        ((ε i : ℝ) * cgf id (μ i) ((t₁ - u) / (ε i : ℝ)) -
          (ε i : ℝ) * cgf id (μ i) (t₁ / (ε i : ℝ))) - (-u) * (x₁ - r) := by
      rw [← sub_eq_add_neg]; field_simp [he.ne']; ring
    linarith
  have hcompl : (Metric.ball x₁ r)ᶜ ⊆ {x : ℝ | x₁ + r ≤ x} ∪ {x : ℝ | x ≤ x₁ - r} := fun x hx ↦ by
    rw [mem_compl_iff, Metric.mem_ball, Real.dist_eq, not_lt] at hx
    simp only [mem_union, mem_ofPred_eq]
    exact (le_abs.mp hx).imp (fun h ↦ by linarith) (fun h ↦ by linarith)
  have hcompl_le : Q.real (Metric.ball x₁ r)ᶜ ≤ 1 / 2 :=
    (measureReal_mono hcompl).trans ((measureReal_union_le _ _).trans (by linarith))
  have hball_ge : 1 / 2 ≤ Q.real (Metric.ball x₁ r) := by
    have hsum := measureReal_add_measureReal_compl (μ := Q) (s := Metric.ball x₁ r)
      Metric.isOpen_ball.measurableSet
    rw [probReal_univ] at hsum; linarith
  rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal hball_ge

private lemma gartnerEllis_ball_lower_of_hasDerivAt [∀ i, IsProbabilityMeasure (μ i)] {Λ : ℝ → ℝ}
    (hε_pos : ∀ᶠ i in l, 0 < ε i) (hε_tendsto : Tendsto ε l (𝓝 0))
    (hint : ∀ t : ℝ, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ exp ((t / (ε i : ℝ)) * x)) (μ i))
    (hcgf : ∀ t : ℝ, Tendsto (fun i ↦ (ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ))) l (𝓝 (Λ t)))
    {t₁ x₁ δ : ℝ} (hderiv : HasDerivAt Λ x₁ t₁) (hδ : 0 < δ) :
    -(gartnerEllisRate Λ x₁ : EReal) ≤
      liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.ball x₁ δ))) l := by
  have hΛ_conv : ConvexOn ℝ univ Λ := convexOn_of_tendsto_cgf hε_pos hint hcgf
  have hΛ0 : Λ 0 = 0 := eq_zero_of_tendsto_cgf hcgf
  have hrate_ereal : -(gartnerEllisRate Λ x₁ : EReal) = ((-(t₁ * x₁ - Λ t₁) : ℝ) : EReal) := by
    rw [gartnerEllisRate_deriv_eq hΛ_conv hderiv, EReal.coe_ennreal_ofReal,
      max_eq_left (by simpa [hΛ0] using mul_sub_le_of_convexOn_hasDerivAt hΛ_conv hderiv 0),
      EReal.coe_neg]
  rw [hrate_ereal]
  by_contra hlt; push Not at hlt
  obtain ⟨z, hz_lim, hz_coe⟩ := EReal.exists_between_coe_real hlt
  rw [EReal.coe_lt_coe_iff] at hz_coe
  let α : ℝ := -(t₁ * x₁ - Λ t₁) - z
  have hα_def : α = -(t₁ * x₁ - Λ t₁) - z := rfl
  have hα : 0 < α := by linarith
  let r : ℝ := min δ (α / (2 * (|t₁| + 1)))
  have hr_pos : 0 < r := lt_min hδ (div_pos hα (by positivity))
  have htr : |t₁| * r ≤ α / 2 := calc |t₁| * r
    _ ≤ |t₁| * (α / (2 * (|t₁| + 1))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _)
    _ ≤ (|t₁| + 1) * (α / (2 * (|t₁| + 1))) := by gcongr; linarith
    _ = α / 2 := by field_simp [show (|t₁| + 1 : ℝ) ≠ 0 by positivity]
  have hQ_ge := gartnerEllis_tilted_ball_ge_half hε_pos hε_tendsto hint hcgf hderiv hr_pos
  have hev_cgf : ∀ᶠ i in l, Λ t₁ - α / 4 ≤ (ε i : ℝ) * cgf id (μ i) (t₁ / (ε i : ℝ)) :=
    (hcgf t₁).eventually (le_mem_nhds (by linarith))
  have hev_log2 : ∀ᶠ i in l, -(α / 4) ≤ (ε i : ℝ) * Real.log (1 / 2) :=
    (by simpa using (NNReal.tendsto_coe.mpr hε_tendsto).mul_const (Real.log (1 / 2)) :
      Tendsto (fun i ↦ (ε i : ℝ) * Real.log (1 / 2)) l (𝓝 0)).eventually
      (le_mem_nhds (by linarith))
  have hev_ball : ∀ᶠ i in l,
      (z : EReal) ≤ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.ball x₁ δ)) := by
    filter_upwards [hε_pos, hint t₁, hQ_ge, hev_cgf, hev_log2] with i hi ht₁ hQ hcgf_le hlog2
    have he : 0 < (ε i : ℝ) := NNReal.coe_pos.mpr hi
    let A : ℝ := t₁ * x₁ - (ε i : ℝ) * cgf id (μ i) (t₁ / (ε i : ℝ)) + |t₁| * r
    have hQ_le : ((μ i).tilted (fun x : ℝ ↦ (t₁ / (ε i : ℝ)) * x)) (Metric.ball x₁ r) ≤
        ENNReal.ofReal (exp (A / (ε i : ℝ))) * μ i (Metric.ball x₁ r) := by
      change ((μ i).tilted (fun x : ℝ ↦ (t₁ / (ε i : ℝ)) * id x)) (Metric.ball x₁ r) ≤ _
      rw [tilted_mul_apply_cgf' (X := id) (t := t₁ / (ε i : ℝ))
        Metric.isOpen_ball.measurableSet ht₁, ← setLIntegral_const]
      refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun x hx ↦
        ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
      rw [Metric.mem_ball, Real.dist_eq] at hx
      have hdiff : (t₁ / (ε i : ℝ)) * (x - x₁) ≤ |t₁| * r / (ε i : ℝ) := calc
        (t₁ / (ε i : ℝ)) * (x - x₁) ≤ |(t₁ / (ε i : ℝ)) * (x - x₁)| := le_abs_self _
        _ = (|t₁| / (ε i : ℝ)) * |x - x₁| := by rw [abs_mul, abs_div, abs_of_pos he]
        _ ≤ (|t₁| / (ε i : ℝ)) * r := mul_le_mul_of_nonneg_left hx.le (by positivity)
        _ = |t₁| * r / (ε i : ℝ) := by ring
      have hid : (t₁ / (ε i : ℝ)) * id x - cgf id (μ i) (t₁ / (ε i : ℝ)) =
          (t₁ * x₁ - (ε i : ℝ) * cgf id (μ i) (t₁ / (ε i : ℝ))) / (ε i : ℝ) +
            (t₁ / (ε i : ℝ)) * (x - x₁) := by simp only [id_def]; field_simp [he.ne']; ring
      have hA : A / (ε i : ℝ) = (t₁ * x₁ - (ε i : ℝ) * cgf id (μ i) (t₁ / (ε i : ℝ))) /
          (ε i : ℝ) + |t₁| * r / (ε i : ℝ) := by dsimp only [A]; ring
      linarith
    have hreal_ge : 1 / 2 ≤ exp (A / (ε i : ℝ)) * (μ i).real (Metric.ball x₁ r) :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (exp_pos _).le measureReal_nonneg)).mp (by
        rw [ENNReal.ofReal_mul (exp_pos _).le, ofReal_measureReal]; exact hQ.trans hQ_le)
    have hμ_pos : 0 < (μ i).real (Metric.ball x₁ r) := by
      by_contra hle; push Not at hle
      rw [le_antisymm hle measureReal_nonneg, mul_zero] at hreal_ge; linarith
    have hlog_ge : Real.log (1 / 2) ≤ A / (ε i : ℝ) + Real.log ((μ i).real (Metric.ball x₁ r)) := by
      simpa [log_mul (exp_pos _).ne' hμ_pos.ne', log_exp] using
        Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hreal_ge
    have hmul_ge : (ε i : ℝ) * Real.log (1 / 2) - A ≤
        (ε i : ℝ) * Real.log ((μ i).real (Metric.ball x₁ r)) := by
      have hm := mul_le_mul_of_nonneg_left hlog_ge he.le
      rw [mul_add, mul_div_cancel₀ _ he.ne'] at hm; linarith
    have hA_def : A = t₁ * x₁ - (ε i : ℝ) * cgf id (μ i) (t₁ / (ε i : ℝ)) + |t₁| * r := rfl
    have hz_le_real : z ≤ (ε i : ℝ) * Real.log ((μ i).real (Metric.ball x₁ r)) := by
      linarith [hα_def, hA_def, htr, hcgf_le, hlog2, hmul_ge]
    refine (EReal.coe_le_coe_iff.mpr hz_le_real).trans ?_
    rw [EReal.coe_mul, ← ENNReal.log_ofReal_of_pos hμ_pos, ofReal_measureReal]
    exact mul_le_mul_of_nonneg_left
      (ENNReal.log_monotone (measure_mono (Metric.ball_subset_ball (min_le_left _ _))))
      (EReal.coe_nonneg.mpr hi.le)
  exact hz_lim.not_ge ((liminf_const (z : EReal)).symm.le.trans (liminf_le_liminf hev_ball))

private lemma gartnerEllisRate_le_of_between {Λ : ℝ → ℝ} {m : ℝ} (hm : gartnerEllisRate Λ m = 0)
    {x y : ℝ} (hbet : (m ≤ x ∧ x ≤ y) ∨ (y ≤ x ∧ x ≤ m)) :
    gartnerEllisRate Λ x ≤ gartnerEllisRate Λ y := by
  rcases eq_or_ne m y with rfl | hne
  · rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [le_antisymm h1 h2]
  · have ha_nn : 0 ≤ (y - x) / (y - m) := hbet.elim
      (fun ⟨hmx, hxy⟩ ↦ div_nonneg (sub_nonneg.mpr hxy)
        (sub_pos.mpr (lt_of_le_of_ne (hmx.trans hxy) hne)).le)
      (fun ⟨hyx, hxm⟩ ↦ div_nonneg_of_nonpos (sub_nonpos.mpr hyx)
        (sub_neg.mpr (lt_of_le_of_ne (hyx.trans hxm) hne.symm)).le)
    have hb_nn : 0 ≤ (x - m) / (y - m) := hbet.elim
      (fun ⟨hmx, hxy⟩ ↦ div_nonneg (sub_nonneg.mpr hmx)
        (sub_pos.mpr (lt_of_le_of_ne (hmx.trans hxy) hne)).le)
      (fun ⟨hyx, hxm⟩ ↦ div_nonneg_of_nonpos (sub_nonpos.mpr hxm)
        (sub_neg.mpr (lt_of_le_of_ne (hyx.trans hxm) hne.symm)).le)
    let a : ℝ≥0 := ⟨(y - x) / (y - m), ha_nn⟩; let b : ℝ≥0 := ⟨(x - m) / (y - m), hb_nn⟩
    have hne' : y - m ≠ 0 := sub_ne_zero.mpr hne.symm
    have hab : a + b = 1 := NNReal.eq (by
      change (y - x) / (y - m) + (x - m) / (y - m) = 1; field_simp [hne']; ring)
    have hx_eq : (a : ℝ) * m + (b : ℝ) * y = x := by
      change (y - x) / (y - m) * m + (x - m) / (y - m) * y = x; field_simp [hne']; ring
    have hb_le : (b : ℝ≥0∞) ≤ 1 := by
      rw [← ENNReal.coe_one, ENNReal.coe_le_coe]
      have habR : (a : ℝ) + (b : ℝ) = 1 := congrArg NNReal.toReal hab
      exact NNReal.coe_le_coe.mp (by rw [NNReal.coe_one]; linarith [a.coe_nonneg])
    calc gartnerEllisRate Λ x
      _ = gartnerEllisRate Λ ((a : ℝ) * m + (b : ℝ) * y) := by rw [hx_eq]
      _ ≤ (a : ℝ≥0∞) * gartnerEllisRate Λ m + (b : ℝ≥0∞) * gartnerEllisRate Λ y :=
          gartnerEllisRate_combo_le Λ hab
      _ = (b : ℝ≥0∞) * gartnerEllisRate Λ y := by rw [hm, mul_zero, zero_add]
      _ ≤ 1 * gartnerEllisRate Λ y := mul_le_mul_of_nonneg_right hb_le bot_le
      _ = gartnerEllisRate Λ y := one_mul _

private lemma exists_mem_ball_hasDerivAt_le {Λ : ℝ → ℝ} (hΛ_conv : ConvexOn ℝ univ Λ)
    (hΛ_diff : Differentiable ℝ Λ) (hΛ0 : Λ 0 = 0) {x₀ δ : ℝ} (hδ : 0 < δ)
    (hI : gartnerEllisRate Λ x₀ ≠ ∞) :
    ∃ x₁ t₁ : ℝ, x₁ ∈ Metric.ball x₀ δ ∧ HasDerivAt Λ x₁ t₁ ∧
      gartnerEllisRate Λ x₁ ≤ gartnerEllisRate Λ x₀ := by
  by_cases hmem : x₀ ∈ range (deriv Λ)
  · obtain ⟨t₁, ht₁⟩ := hmem
    exact ⟨x₀, t₁, Metric.mem_ball_self hδ, ht₁ ▸ (hΛ_diff t₁).hasDerivAt, le_rfl⟩
  · have hmono : Monotone (deriv Λ) := fun a b hab ↦
      hΛ_conv.monotoneOn_deriv (fun x _ ↦ hΛ_diff x) (mem_univ a) (mem_univ b) hab
    have hm0 : gartnerEllisRate Λ (deriv Λ 0) = 0 :=
      gartnerEllisRate_deriv_zero_eq_zero hΛ_conv hΛ0 (hΛ_diff 0)
    have hor := hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne convex_univ
      (fun t _ ↦ (hΛ_diff t).hasDerivAt.hasDerivWithinAt) (fun t _ h ↦ hmem ⟨t, h⟩)
    have hlt_top : gartnerEllisRate Λ x₀ <
        ENNReal.ofReal ((gartnerEllisRate Λ x₀).toReal + 1) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hI]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    rcases hor with hlt | hgt
    · obtain ⟨t₁, ht₁_nn, ht₁_gt⟩ : ∃ t₁ : ℝ, 0 ≤ t₁ ∧ x₀ - δ < deriv Λ t₁ := by
        by_contra hno; push Not at hno
        let t : ℝ := ((gartnerEllisRate Λ x₀).toReal + 1) / δ
        have ht : 0 < t := div_pos (by positivity) hδ
        obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope Λ ht
          hΛ_diff.continuous.continuousOn hΛ_diff.differentiableOn
        have hc_le := hno c hc.1.le
        rw [hslope, hΛ0, sub_zero, sub_zero, div_le_iff₀ ht] at hc_le
        have htd : (gartnerEllisRate Λ x₀).toReal + 1 = t * δ := by
          dsimp only [t]; field_simp [hδ.ne']
        exact hlt_top.not_ge ((ENNReal.ofReal_le_ofReal (by linarith)).trans
          (le_gartnerEllisRate Λ t x₀))
      refine ⟨deriv Λ t₁, t₁, ?_, (hΛ_diff t₁).hasDerivAt,
        gartnerEllisRate_le_of_between hm0 (Or.inl ⟨hmono ht₁_nn, (hlt t₁ (mem_univ t₁)).le⟩)⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith [hlt t₁ (mem_univ t₁)]⟩
    · obtain ⟨t₁, ht₁_np, ht₁_lt⟩ : ∃ t₁ : ℝ, t₁ ≤ 0 ∧ deriv Λ t₁ < x₀ + δ := by
        by_contra hno; push Not at hno
        let t : ℝ := -(((gartnerEllisRate Λ x₀).toReal + 1) / δ)
        have ht : t < 0 := neg_lt_zero.mpr (div_pos (by positivity) hδ)
        obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope Λ ht
          hΛ_diff.continuous.continuousOn hΛ_diff.differentiableOn
        have hc_ge := hno c hc.2.le
        rw [hslope, hΛ0, zero_sub, zero_sub, le_div_iff₀ (neg_pos.mpr ht)] at hc_ge
        have htd : (-t) * δ = (gartnerEllisRate Λ x₀).toReal + 1 := by
          dsimp only [t]; field_simp [hδ.ne']
        exact hlt_top.not_ge ((ENNReal.ofReal_le_ofReal (by linarith)).trans
          (le_gartnerEllisRate Λ t x₀))
      refine ⟨deriv Λ t₁, t₁, ?_, (hΛ_diff t₁).hasDerivAt,
        gartnerEllisRate_le_of_between hm0 (Or.inr ⟨(hgt t₁ (mem_univ t₁)).le, hmono ht₁_np⟩)⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hgt t₁ (mem_univ t₁)], by linarith⟩

/-- **Weak one-dimensional Gärtner–Ellis theorem**: if `ε i * cgf id (μ i) (t / ε i) → Λ t`
for every `t : ℝ` along a nontrivial filter `l` with `ε i > 0` eventually and `ε i → 0`, and `Λ`
is differentiable on `ℝ`, then `μ` satisfies a weak large deviation principle with good rate
function `gartnerEllisRate Λ`. -/
theorem hasWeakLDP_of_tendsto_cgf [∀ i, IsProbabilityMeasure (μ i)] {Λ : ℝ → ℝ}
    (hε_pos : ∀ᶠ i in l, 0 < ε i) (hε_tendsto : Tendsto ε l (𝓝 0))
    (hΛ_diff : Differentiable ℝ Λ)
    (hint : ∀ t : ℝ, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ exp ((t / (ε i : ℝ)) * x)) (μ i))
    (hcgf : ∀ t : ℝ, Tendsto (fun i ↦ (ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ))) l (𝓝 (Λ t))) :
    HasWeakLDP l ε μ (gartnerEllisRate Λ) where
  lowerSemicontinuous := lowerSemicontinuous_gartnerEllisRate Λ
  lower_bound G hG := by
    rw [sInf_image, EReal.coe_ennreal_iInf, EReal.neg_le]
    refine le_iInf fun x₀ ↦ ?_
    rw [EReal.coe_ennreal_iInf]
    refine le_iInf fun hx₀G ↦ EReal.neg_le.mp ?_
    by_cases hI : gartnerEllisRate Λ x₀ = ∞
    · simp [hI]
    · obtain ⟨δ, hδ, hball_G⟩ := Metric.isOpen_iff.mp hG x₀ hx₀G
      obtain ⟨x₁, t₁, hx₁_ball, hderiv, hrate_le⟩ := exists_mem_ball_hasDerivAt_le
        (convexOn_of_tendsto_cgf hε_pos hint hcgf) hΛ_diff (eq_zero_of_tendsto_cgf hcgf) hδ hI
      have hδ₁ : 0 < δ - dist x₁ x₀ := sub_pos.mpr (Metric.mem_ball.mp hx₁_ball)
      have hsub : Metric.ball x₁ (δ - dist x₁ x₀) ⊆ G := fun y hy ↦
        hball_G (Metric.ball_subset_ball' (by rw [sub_add_cancel]) hy)
      exact (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hrate_le)).trans
        ((gartnerEllis_ball_lower_of_hasDerivAt hε_pos hε_tendsto hint hcgf hderiv hδ₁).trans
          (liminf_le_liminf (Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
            (ENNReal.log_monotone (measure_mono hsub)) (EReal.coe_nonneg.mpr (ε i).val_nonneg))))
  upper_bound K hK := gartnerEllis_compact_upper_bound hε_pos hε_tendsto hint hcgf hK

/-- **One-dimensional Gärtner–Ellis theorem**: under the hypotheses of
`hasWeakLDP_of_tendsto_cgf`, exponential tightness upgrades the weak LDP to the full large
deviation principle `HasLDP l ε μ (gartnerEllisRate Λ)`. -/
theorem hasLDP_of_tendsto_cgf [∀ i, IsProbabilityMeasure (μ i)] {Λ : ℝ → ℝ}
    (hε_pos : ∀ᶠ i in l, 0 < ε i) (hε_tendsto : Tendsto ε l (𝓝 0))
    (hΛ_diff : Differentiable ℝ Λ)
    (hint : ∀ t : ℝ, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ exp ((t / (ε i : ℝ)) * x)) (μ i))
    (hcgf : ∀ t : ℝ, Tendsto (fun i ↦ (ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ))) l (𝓝 (Λ t))) :
    HasLDP l ε μ (gartnerEllisRate Λ) :=
  (hasWeakLDP_of_tendsto_cgf hε_pos hε_tendsto hΛ_diff hint hcgf).hasLDP_of_isExponentiallyTight
    hε_tendsto (isExponentiallyTight_of_tendsto_cgf hε_pos hε_tendsto hint hcgf)

end GartnerEllis

/-! ### Cramér's Theorem under Global Exponential Moments as a Corollary -/

section CramerCorollary

/-- When `exp (t * X)` is `P`-integrable for all `t : ℝ`, `gartnerEllisRate (cgf X P)` coincides
with `cramerRate X P`. -/
theorem gartnerEllisRate_cgf_eq_cramerRate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : Ω → ℝ) (hexp : ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * X ω)) P) :
    gartnerEllisRate (cgf X P) = cramerRate X P := by
  ext x
  have huniv : integrableExpSet X P = univ := eq_univ_of_forall hexp
  rw [gartnerEllisRate_def, cramerRate_def, huniv]

/-- **Cramér's large deviation theorem** under global exponential integrability deduced from
the one-dimensional Gärtner–Ellis theorem `hasLDP_of_tendsto_cgf`. -/
theorem hasLDP_empiricalMean_of_tendsto_cgf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hexp : ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * X 0 ω)) P) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ P.map (fun ω ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω))
      (cramerRate (X 0) P) := by
  let ε : ℕ → ℝ≥0 := fun n ↦ ((n + 1 : ℝ≥0))⁻¹
  let S : ℕ → Ω → ℝ := fun n ω ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω
  let μ : ℕ → Measure ℝ := fun n ↦ P.map (S n)
  have hmeas_X (k : ℕ) : AEMeasurable (X k) P := (hident k).aemeasurable_fst
  have hmeas_S (n : ℕ) : AEMeasurable (S n) P := by
    have hsum : S n = fun ω ↦ ((n + 1 : ℝ))⁻¹ * (∑ k ∈ Finset.range (n + 1), X k) ω := by
      ext ω; simp [S]
    exact hsum ▸ (Finset.aemeasurable_sum (Finset.range (n + 1)) fun k _ ↦ hmeas_X k).const_mul _
  have hprob (n : ℕ) : IsProbabilityMeasure (μ n) :=
    (Measure.isProbabilityMeasure_map_iff (hmeas_S n)).mpr inferInstance
  have hε_tendsto : Tendsto ε atTop (𝓝 0) := NNReal.tendsto_coe.mp (by
    simpa [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have hΛ_diff : Differentiable ℝ (cgf (X 0) P) := fun t ↦ (analyticAt_cgf
    (by simp [show integrableExpSet (X 0) P = univ from eq_univ_of_forall hexp])).differentiableAt
  have hmgf_S (t : ℝ) (n : ℕ) : mgf id (μ n) (t / (ε n : ℝ)) = mgf (X 0) P t ^ (n + 1) := by
    have hcomp (ω : Ω) : (t / (ε n : ℝ)) * S n ω = t * (∑ k ∈ Finset.range (n + 1), X k) ω := by
      dsimp only [S, ε]; have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      simp only [Finset.sum_apply, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast,
        NNReal.coe_one, div_inv_eq_mul]; field_simp [hn]
    rw [mgf_id_map (hmeas_S n)]
    calc mgf (S n) P (t / (ε n : ℝ))
      _ = mgf (∑ k ∈ Finset.range (n + 1), X k) P t := by simp only [mgf, hcomp]
      _ = ∏ k ∈ Finset.range (n + 1), mgf (X k) P t :=
          hindep.mgf_sum₀ hmeas_X (Finset.range (n + 1))
      _ = mgf (X 0) P t ^ (n + 1) := by
          rw [Finset.prod_congr rfl fun k _ ↦ mgf_congr_of_identDistrib (X k) (X 0) (hident k) t,
            Finset.prod_const, Finset.card_range]
  have hint (t : ℝ) : ∀ᶠ n in atTop,
      Integrable (fun x : ℝ ↦ Real.exp ((t / (ε n : ℝ)) * x)) (μ n) :=
    Eventually.of_forall fun n ↦ by
      rw [← mgf_pos_iff]; change 0 < mgf id (μ n) (t / (ε n : ℝ))
      rw [hmgf_S t n]; exact pow_pos (mgf_pos (hexp t)) _
  have hcgf (t : ℝ) :
      Tendsto (fun n ↦ (ε n : ℝ) * cgf id (μ n) (t / (ε n : ℝ))) atTop (𝓝 (cgf (X 0) P t)) :=
    tendsto_const_nhds.congr fun n ↦ by
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      rw [cgf, cgf, hmgf_S t n, Real.log_pow]; dsimp only [ε]
      simp only [NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, Nat.cast_add,
        Nat.cast_one, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  rw [← gartnerEllisRate_cgf_eq_cramerRate (X 0) hexp]
  exact hasLDP_of_tendsto_cgf (Eventually.of_forall fun n ↦ by positivity) hε_tendsto
    hΛ_diff hint hcgf

end CramerCorollary

/-! ### Gaussian Positive Witnesses and Non-Differentiable Sharpness Counterexample -/

section Witnesses

private lemma hasLDP_gaussianReal_mean_inv (m : ℕ → ℝ) (hm : Tendsto m atTop (𝓝 0)) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n : ℕ ↦ gaussianReal (m n) ((n + 1 : ℝ≥0))⁻¹)
      (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2 / 2)) := by
  let ε : ℕ → ℝ≥0 := fun n ↦ ((n + 1 : ℝ≥0))⁻¹
  let μ : ℕ → Measure ℝ := fun n ↦ gaussianReal (m n) (ε n)
  let Λ : ℝ → ℝ := fun t ↦ t ^ 2 / 2
  have hε_pos : ∀ᶠ n in atTop, 0 < ε n := Eventually.of_forall fun n ↦ by positivity
  have hε_tendsto : Tendsto ε atTop (𝓝 0) := NNReal.tendsto_coe.mp (by
    simpa [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have hcgf (t : ℝ) :
      Tendsto (fun n ↦ (ε n : ℝ) * cgf id (μ n) (t / (ε n : ℝ))) atTop (𝓝 (Λ t)) := by
    have hrewrite : (fun n : ℕ ↦ (ε n : ℝ) * cgf id (μ n) (t / (ε n : ℝ))) =
        fun n : ℕ ↦ m n * t + Λ t := by
      ext n
      have hlaw : HasLaw (id : ℝ → ℝ) (μ n) (μ n) := ⟨measurable_id.aemeasurable, Measure.map_id⟩
      rw [cgf_gaussianReal hlaw]; dsimp only [Λ]
      field_simp [(NNReal.coe_pos.mpr (by positivity : 0 < ε n)).ne']
    rw [hrewrite]; simpa [zero_mul, zero_add] using (hm.mul_const t).add_const (Λ t)
  have hrate : gartnerEllisRate Λ = fun x : ℝ ↦ ENNReal.ofReal (x ^ 2 / 2) := by
    ext x; simpa [Λ] using gartnerEllisRate_quadratic 0 one_pos x
  rw [← hrate]
  exact hasLDP_of_tendsto_cgf hε_pos hε_tendsto (by fun_prop)
    (fun _ ↦ Eventually.of_forall fun n ↦ integrable_exp_mul_gaussianReal _) hcgf

/-- **Positive Gärtner–Ellis witness**: the shrinking centered Gaussian family
`gaussianReal 0 ((n + 1 : ℝ≥0)⁻¹)` at speed `((n + 1 : ℝ≥0))⁻¹` satisfies all hypotheses of
`hasLDP_of_tendsto_cgf` with `Λ t = t ^ 2 / 2` and rate `x ↦ ENNReal.ofReal (x ^ 2 / 2)`. -/
theorem hasLDP_gaussianReal_inv :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n : ℕ ↦ gaussianReal 0 ((n + 1 : ℝ≥0))⁻¹)
      (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2 / 2)) :=
  hasLDP_gaussianReal_mean_inv (fun _ ↦ 0) tendsto_const_nhds

/-- **Non-i.i.d. Gärtner–Ellis witness**: the shifted Gaussian family
`gaussianReal ((n + 1 : ℝ)⁻¹) ((n + 1 : ℝ≥0)⁻¹)` (which is not an i.i.d. sample mean) satisfies
the full LDP at speed `((n + 1 : ℝ≥0))⁻¹` with rate `x ↦ ENNReal.ofReal (x ^ 2 / 2)`. -/
theorem hasLDP_gaussianReal_shifted_inv :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n : ℕ ↦ gaussianReal ((n + 1 : ℝ)⁻¹) ((n + 1 : ℝ≥0))⁻¹)
      (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2 / 2)) :=
  hasLDP_gaussianReal_mean_inv (fun n ↦ ((n + 1 : ℝ))⁻¹) (by
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))

/-- The scaled CGF of `rademacherMeasure` converges pointwise to `t ↦ |t|` at speed
`((n + 1 : ℝ≥0))⁻¹`. -/
theorem tendsto_cgf_rademacherMeasure (t : ℝ) :
    Tendsto (fun n : ℕ ↦ (((n + 1 : ℝ≥0))⁻¹ : ℝ) *
        cgf id rademacherMeasure (t / (((n + 1 : ℝ≥0))⁻¹ : ℝ)))
      atTop (𝓝 |t|) := by
  have hlog_bd (u : ℝ) (hu : 0 ≤ u) :
      Real.log (1 / 2) ≤ Real.log ((1 + Real.exp (-2 * u)) / 2) ∧
        Real.log ((1 + Real.exp (-2 * u)) / 2) ≤ 0 := by
    have hpos : 0 < (1 + Real.exp (-2 * u)) / 2 := by positivity
    have h1 : 1 / 2 ≤ (1 + Real.exp (-2 * u)) / 2 := by linarith [exp_pos (-2 * u)]
    have h2 : (1 + Real.exp (-2 * u)) / 2 ≤ 1 := by
      linarith [exp_le_one_iff.mpr (by linarith : -2 * u ≤ 0)]
    exact ⟨Real.log_le_log (by norm_num) h1, Real.log_nonpos hpos.le h2⟩
  have hcgf_eq (u : ℝ) : cgf id rademacherMeasure u = cgf id rademacherMeasure |u| := by
    rw [cgf_id_rademacherMeasure, cgf_id_rademacherMeasure, Real.cosh_abs]
  have hcgf_abs (u : ℝ) :
      cgf id rademacherMeasure u = u + Real.log ((1 + Real.exp (-2 * u)) / 2) := by
    rw [cgf_id_rademacherMeasure, Real.cosh_eq]
    have hfac : (Real.exp u + Real.exp (-u)) / 2 = Real.exp u * ((1 + Real.exp (-2 * u)) / 2) := by
      have hid : Real.exp u * Real.exp (-2 * u) = Real.exp (-u) := by rw [← exp_add]; congr 1; ring
      linarith
    rw [hfac, Real.log_mul (exp_pos _).ne' (by positivity), Real.log_exp]
  have hrewrite : (fun n : ℕ ↦ (((n + 1 : ℝ≥0))⁻¹ : ℝ) *
        cgf id rademacherMeasure (t / (((n + 1 : ℝ≥0))⁻¹ : ℝ))) =
      fun n : ℕ ↦ |t| + ((n : ℝ) + 1)⁻¹ *
        Real.log ((1 + Real.exp (-2 * (|t| * ((n : ℝ) + 1)))) / 2) := by
    ext n; have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hdiv : |t / (((n + 1 : ℝ≥0))⁻¹ : ℝ)| = |t| * ((n : ℝ) + 1) := by
      simp only [NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, div_inv_eq_mul,
        abs_mul, abs_of_pos hn]
    rw [hcgf_eq, hdiv, hcgf_abs]
    simp only [NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]; field_simp [hn.ne']
  rw [hrewrite]
  have hlog_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * Real.log (1 / 2)) atTop (𝓝 0) := by
    simpa only [one_div, zero_mul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (Real.log (1 / 2))
  have hzero : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ *
      Real.log ((1 + Real.exp (-2 * (|t| * ((n : ℝ) + 1)))) / 2)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlog_lim tendsto_const_nhds
      (fun n ↦ mul_le_mul_of_nonneg_left (hlog_bd _ (by positivity)).1 (by positivity))
      (fun n ↦ mul_nonpos_of_nonneg_of_nonpos (by positivity) (hlog_bd _ (by positivity)).2)
  simpa using tendsto_const_nhds.add hzero

/-- Exact Gärtner–Ellis rate function of `t ↦ |t|`: vanishes on `[-1, 1]` and is `∞` outside. -/
theorem gartnerEllisRate_abs (x : ℝ) :
    gartnerEllisRate abs x = if |x| ≤ 1 then 0 else ∞ := by
  split_ifs with hx
  · rw [gartnerEllisRate_def]; refine le_antisymm (sSup_le ?_) bot_le
    rintro _ ⟨t, -, rfl⟩; rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
    nlinarith [(le_abs_self (t * x)).trans_eq (abs_mul t x), abs_nonneg t]
  · push Not at hx; refine eq_top_iff.mpr (le_of_forall_lt fun b hb ↦ ?_)
    lift b to ℝ≥0 using hb.ne_top
    let r : ℝ := ((b : ℝ) + 1) / (|x| - 1)
    have hr : 0 < r := div_pos (by positivity) (sub_pos.mpr hx)
    let t : ℝ := if 0 ≤ x then r else -r
    have hmul : t * x - |t| = (b : ℝ) + 1 := by
      dsimp only [t]; split_ifs with hx0
      · rw [abs_of_pos hr]; dsimp only [r]; rw [abs_of_nonneg hx0]
        field_simp [show x - 1 ≠ 0 by linarith [abs_of_nonneg hx0]]
      · push Not at hx0; rw [abs_neg, abs_of_pos hr]; dsimp only [r]
        rw [abs_of_neg hx0]; field_simp [show -x - 1 ≠ 0 by linarith [abs_of_neg hx0]]
    have hlt : (b : ℝ≥0∞) < ENNReal.ofReal (t * x - |t|) := by
      rw [hmul, ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    exact hlt.trans_le (le_gartnerEllisRate abs t x)

/-- The constant family `rademacherMeasure` fails `HasWeakLDP` with rate
`gartnerEllisRate abs` because `rademacherMeasure (Metric.ball 0 1) = 0` while
`gartnerEllisRate abs` vanishes on `[-1, 1]`. -/
theorem not_hasWeakLDP_rademacherMeasure :
    ¬ HasWeakLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun _ ↦ rademacherMeasure) (gartnerEllisRate abs) := by
  intro hweak
  have hlb := hweak.lower_bound (Metric.ball (0 : ℝ) 1) Metric.isOpen_ball
  have hinf : sInf (gartnerEllisRate abs '' Metric.ball (0 : ℝ) 1) = 0 :=
    le_antisymm (sInf_le ⟨0, Metric.mem_ball_self zero_lt_one, by simp [gartnerEllisRate_abs]⟩)
      bot_le
  have hzero : rademacherMeasure (Metric.ball (0 : ℝ) 1) = 0 := by
    rw [rademacherMeasure_apply]
    simp [Metric.mem_ball]
  rw [hinf, EReal.coe_ennreal_zero, neg_zero, hzero, ENNReal.log_zero] at hlb
  have hbot : (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) * ⊥) =
      fun _ ↦ (⊥ : EReal) := funext fun n ↦ EReal.mul_bot_of_pos (EReal.coe_pos.mpr
    (NNReal.coe_pos.mpr (inv_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) one_pos))))
  rw [hbot, liminf_const] at hlb
  exact not_le_of_gt EReal.bot_lt_zero hlb

/-- The constant family `rademacherMeasure` fails `HasLDP` with rate `gartnerEllisRate abs`
even though its scaled CGF converges everywhere to `t ↦ |t|`. -/
theorem not_hasLDP_rademacherMeasure :
    ¬ HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun _ ↦ rademacherMeasure) (gartnerEllisRate abs) :=
  fun hLDP ↦ not_hasWeakLDP_rademacherMeasure hLDP.hasWeakLDP

/-- **Sharpness of differentiability in the Gärtner–Ellis theorem**: there exists a sequence of
probability measures whose scaled CGF converges everywhere to a finite convex limit `Λ` with
`Λ 0 = 0`, yet `Λ` fails to be differentiable at `0` and `HasLDP` fails for `gartnerEllisRate Λ`. -/
theorem exists_tendsto_cgf_not_differentiable_not_hasLDP :
    ∃ (μ : ℕ → Measure ℝ) (Λ : ℝ → ℝ),
      (∀ n, IsProbabilityMeasure (μ n)) ∧
      (∀ (t : ℝ) (n : ℕ), Integrable (fun x : ℝ ↦ Real.exp (t * (n + 1 : ℝ) * x)) (μ n)) ∧
      (∀ t : ℝ, Tendsto (fun n : ℕ ↦ (((n + 1 : ℝ≥0))⁻¹ : ℝ) *
        cgf id (μ n) (t / (((n + 1 : ℝ≥0))⁻¹ : ℝ))) atTop (𝓝 (Λ t))) ∧
      Convex ℝ (univ : Set ℝ) ∧ ConvexOn ℝ univ Λ ∧ Λ 0 = 0 ∧
      ¬ DifferentiableAt ℝ Λ 0 ∧
      ¬ HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) μ (gartnerEllisRate Λ) :=
  ⟨fun _ ↦ rademacherMeasure, abs, fun _ ↦ inferInstance,
    fun _ _ ↦ by simp [mul_assoc],
    tendsto_cgf_rademacherMeasure, convex_univ,
    ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
      simpa [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
        abs_add_le (a * x) (b * y)⟩,
    abs_zero, not_differentiableAt_abs_zero, not_hasLDP_rademacherMeasure⟩

end Witnesses

end ProbabilityTheory

end
