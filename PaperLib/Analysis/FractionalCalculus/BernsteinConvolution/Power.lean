module

public import PaperLib.Analysis.FractionalCalculus.BernsteinConvolution.Basic
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

import PaperLib.Analysis.FractionalCalculus.BernsteinConvolution.Laplace

/-!
# Fractional Power Specialization and Witnesses for Bernstein Derivatives

Specializes the Bernstein convolution theory to the fractional power exponent
$f(x) = x^\alpha$ ($\alpha \in (0, 1)$) via the $\alpha$-stable Lévy measure on
$\mathbb{R}_{\ge 0}$, recovering the classical Caputo and Riemann–Liouville fractional
derivatives, and records positive non-vacuity and sharpness witnesses.

## Main declarations

- `MeasureTheory.alphaStableDensity`, `MeasureTheory.alphaStableBernsteinMeasure`,
  `MeasureTheory.alphaStableBernsteinMeasure_def`: density $\frac{\alpha}{\Gamma(1 - \alpha)}
  w^{-(\alpha + 1)}$ and resulting Lévy measure on $\mathbb{R}_{\ge 0}$.
- `MeasureTheory.isBernsteinLevyMeasure_alphaStableBernsteinMeasure`,
  `MeasureTheory.bernsteinTail_alphaStableBernsteinMeasure`,
  `MeasureTheory.bernsteinLevyKhintchineExponent_alphaStableBernsteinMeasure`: Lévy-measure
  property, tail kernel evaluation $s^{-\alpha} / \Gamma(1 - \alpha)$, and $f(x) = x^\alpha$.
- `MeasureTheory.bernsteinCaputoDeriv_alphaStableBernsteinMeasure_eq_caputoDeriv`,
  `MeasureTheory.bernsteinRLDeriv_alphaStableBernsteinMeasure_eq_riemannLiouvilleDeriv`: exact
  coincidence with `MeasureTheory.caputoDeriv` and `MeasureTheory.riemannLiouvilleDeriv`.
- `MeasureTheory.not_isBernsteinLevyMeasure_dirac_zero`,
  `MeasureTheory.alphaStableBernsteinMeasure_half_Ioi_zero_eq_top`,
  `MeasureTheory.bernsteinCaputoDeriv_ne_bernsteinRLDeriv_sub_at_atom`,
  `MeasureTheory.laplace_bernsteinCaputoDeriv_dirac_one_exp`: non-vacuity, guard sharpness, and
  concrete witnesses.

## References

* Fabrizio Cinque, Enzo Orsingher, *Interacting point processes*, arXiv:2510.12531 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set TauCeti
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Fractional Power Specialization ($f(x) = x^\alpha$) -/

section PowerSpecialization

/-- Density $\frac{\alpha}{\Gamma(1 - \alpha)} w^{-(\alpha + 1)}$ on $(0, \infty)$ for the
$\alpha$-stable Lévy measure corresponding to $f(x) = x^\alpha$. -/
noncomputable def alphaStableDensity (α w : ℝ) : ℝ :=
  if 0 < w then α * w ^ (-(α + 1)) / Real.Gamma (1 - α) else 0

/-- Canonical Lévy measure on $\mathbb{R}_{\ge 0}$ associated with the Bernstein function
$f(x) = x^\alpha$ for $\alpha \in (0, 1)$, defined as the pushforward along `Real.toNNReal` of
`alphaStableDensity α` against Lebesgue measure on $(0, \infty)$. -/
noncomputable def alphaStableBernsteinMeasure (α : ℝ) : Measure ℝ≥0 :=
  ((volume.restrict (Ioi (0 : ℝ))).withDensity
    (fun w : ℝ ↦ ENNReal.ofReal (alphaStableDensity α w))).map Real.toNNReal

/-- Definitional unfolding of `MeasureTheory.alphaStableBernsteinMeasure`. -/
lemma alphaStableBernsteinMeasure_def (α : ℝ) :
    alphaStableBernsteinMeasure α =
      ((volume.restrict (Ioi (0 : ℝ))).withDensity
        (fun w : ℝ ↦ ENNReal.ofReal (alphaStableDensity α w))).map Real.toNNReal := rfl

private lemma measurable_alphaStableDensity (α : ℝ) :
    Measurable (alphaStableDensity α) := by
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact ((measurable_const.mul (measurable_id.pow_const _)).div_const _)

private lemma alphaStableBernsteinMeasure_Ioi_toNNReal {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {s : ℝ} (hs : 0 < s) :
    alphaStableBernsteinMeasure α (Ioi s.toNNReal) =
      ENNReal.ofReal (s ^ (-α) / Real.Gamma (1 - α)) := by
  have hG_pos : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  rw [alphaStableBernsteinMeasure_def, Measure.map_apply measurable_real_toNNReal measurableSet_Ioi,
    withDensity_apply _ (measurable_real_toNNReal measurableSet_Ioi)]
  have hpre : Real.toNNReal ⁻¹' Ioi s.toNNReal ∩ Ioi 0 = Ioi s := by
    ext w
    simp only [mem_inter_iff, mem_preimage, mem_Ioi]
    constructor
    · rintro ⟨hw, hw0⟩
      rwa [← NNReal.coe_lt_coe, Real.coe_toNNReal s hs.le, Real.coe_toNNReal w hw0.le] at hw
    · intro hws
      have hw0 : 0 < w := hs.trans hws
      refine ⟨?_, hw0⟩
      rwa [← NNReal.coe_lt_coe, Real.coe_toNNReal s hs.le, Real.coe_toNNReal w hw0.le]
  rw [Measure.restrict_restrict (measurable_real_toNNReal measurableSet_Ioi), hpre]
  have hint_dens : IntegrableOn (fun w : ℝ ↦ α * w ^ (-(α + 1)) / Real.Gamma (1 - α)) (Ioi s) :=
    ((integrableOn_Ioi_rpow_of_lt (by linarith) hs).const_mul α).div_const (Real.Gamma (1 - α))
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi s)]
      fun w : ℝ ↦ α * w ^ (-(α + 1)) / Real.Gamma (1 - α) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : s < w)
    exact div_nonneg (mul_nonneg hα0.le (Real.rpow_pos_of_pos (hs.trans hw) _).le) hG_pos.le
  have hcongr : ∫⁻ w in Ioi s, ENNReal.ofReal (alphaStableDensity α w) =
      ∫⁻ w in Ioi s, ENNReal.ofReal (α * w ^ (-(α + 1)) / Real.Gamma (1 - α)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
    simp [alphaStableDensity, hs.trans hw]
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_dens hnonneg]
  congr 1
  have hderiv : ∀ w ∈ Ici s,
      HasDerivAt (fun r : ℝ ↦ -(r ^ (-α)) / Real.Gamma (1 - α))
        (α * w ^ (-(α + 1)) / Real.Gamma (1 - α)) w := by
    intro w hw
    have hw_pos : 0 < w := hs.trans_le (mem_Ici.mp hw)
    have hpow := (Real.hasDerivAt_rpow_const (p := -α) (Or.inl hw_pos.ne')).neg.div_const
      (Real.Gamma (1 - α))
    refine hpow.congr_deriv ?_
    rw [show -α - 1 = -(α + 1) by ring]
    ring
  have htop : Tendsto (fun r : ℝ ↦ -(r ^ (-α)) / Real.Gamma (1 - α)) atTop (𝓝 0) := by
    simpa only [neg_zero, zero_div] using
      (tendsto_rpow_neg_atTop hα0).neg.div_const (Real.Gamma (1 - α))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_dens htop]
  ring

/-- For $\alpha \in (0, 1)$, `alphaStableBernsteinMeasure α` is a Bernstein Lévy measure. -/
theorem isBernsteinLevyMeasure_alphaStableBernsteinMeasure {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsBernsteinLevyMeasure (alphaStableBernsteinMeasure α) := by
  have hG_pos : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  rw [isBernsteinLevyMeasure_iff]
  refine ⟨?_, ?_⟩
  · rw [alphaStableBernsteinMeasure_def,
      Measure.map_apply measurable_real_toNNReal (measurableSet_singleton 0),
      withDensity_apply _ (measurable_real_toNNReal (measurableSet_singleton 0))]
    have hpre : Real.toNNReal ⁻¹' ({0} : Set ℝ≥0) ∩ Ioi 0 = ∅ := by
      ext w
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_Ioi, mem_empty_iff_false,
        iff_false, not_and]
      intro hw hw0
      have : (w.toNNReal : ℝ) = (0 : ℝ) := by simp [hw]
      rw [Real.coe_toNNReal w hw0.le] at this
      linarith
    rw [Measure.restrict_restrict (measurable_real_toNNReal (measurableSet_singleton 0)), hpre]
    simp
  · have hmeas_min : AEMeasurable (fun w : ℝ≥0 ↦ ENNReal.ofReal (min 1 (w : ℝ)))
        (alphaStableBernsteinMeasure α) :=
      (ENNReal.measurable_ofReal.comp
        (measurable_const.min measurable_coe_nnreal_real)).aemeasurable
    have hint1 : IntegrableOn (fun w : ℝ ↦ min 1 w * alphaStableDensity α w) (Ioc 0 1) := by
      have hrpow : IntervalIntegrable (fun w : ℝ ↦ w ^ (-α)) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have hio : IntegrableOn (fun w : ℝ ↦ (α / Real.Gamma (1 - α)) * w ^ (-α)) (Ioc 0 1) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hrpow).const_mul _
      refine hio.congr_fun (fun w hw ↦ ?_) measurableSet_Ioc
      have hw_pos : 0 < w := hw.1
      rw [min_eq_right hw.2, alphaStableDensity,
        show (if 0 < w then α * w ^ (-(α + 1)) / Real.Gamma (1 - α) else 0) =
          α * w ^ (-(α + 1)) / Real.Gamma (1 - α) from by simp only [hw_pos, ↓reduceIte],
        show w * (α * w ^ (-(α + 1)) / Real.Gamma (1 - α)) =
          (α / Real.Gamma (1 - α)) * (w * w ^ (-(α + 1))) by ring,
        ← Real.rpow_one_add' hw_pos.le (by linarith : 1 + -(α + 1) ≠ 0)]
      ring_nf
    have hint2 : IntegrableOn (fun w : ℝ ↦ min 1 w * alphaStableDensity α w) (Ioi 1) := by
      have hio : IntegrableOn (fun w : ℝ ↦ (α / Real.Gamma (1 - α)) * w ^ (-(α + 1))) (Ioi 1) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
      refine hio.congr_fun (fun w hw ↦ ?_) measurableSet_Ioi
      have hw_pos : 0 < w := zero_lt_one.trans hw
      rw [min_eq_left hw.le, one_mul, alphaStableDensity]
      simp only [hw_pos, ↓reduceIte]
      ring
    have hint_union : IntegrableOn (fun w : ℝ ↦ min 1 w * alphaStableDensity α w) (Ioi 0) := by
      rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
      exact hint1.union hint2
    have hfin_real : ∫⁻ w : ℝ≥0, ENNReal.ofReal (min 1 (w : ℝ))
        ∂(alphaStableBernsteinMeasure α) < ⊤ := by
      rw [alphaStableBernsteinMeasure_def,
        lintegral_map' hmeas_min measurable_real_toNNReal.aemeasurable,
        lintegral_withDensity_eq_lintegral_mul₀
          (f := fun w : ℝ ↦ ENNReal.ofReal (alphaStableDensity α w))
          (g := fun w : ℝ ↦ ENNReal.ofReal (min 1 (w.toNNReal : ℝ)))
          (ENNReal.measurable_ofReal.comp (measurable_alphaStableDensity α)).aemeasurable
          (ENNReal.measurable_ofReal.comp
            (measurable_const.min
              (measurable_coe_nnreal_real.comp measurable_real_toNNReal))).aemeasurable]
      have hcongr : ∫⁻ w in Ioi (0 : ℝ),
          ENNReal.ofReal (alphaStableDensity α w) * ENNReal.ofReal (min 1 (w.toNNReal : ℝ)) =
          ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (min 1 w * alphaStableDensity α w) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
        rw [Real.coe_toNNReal w (mem_Ioi.mp hw).le, mul_comm,
          ← ENNReal.ofReal_mul (le_min zero_le_one (mem_Ioi.mp hw).le)]
      have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
          fun w : ℝ ↦ min 1 w * alphaStableDensity α w := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 0 < w)
        have hdens : 0 ≤ alphaStableDensity α w := by
          rw [alphaStableDensity]
          simp only [hw, ↓reduceIte]
          exact div_nonneg (mul_nonneg hα0.le (Real.rpow_pos_of_pos hw _).le) hG_pos.le
        exact mul_nonneg (le_min zero_le_one hw.le) hdens
      simp_rw [Pi.mul_apply]
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_union hnn]
      exact ENNReal.ofReal_lt_top
    refine ⟨(measurable_const.min measurable_coe_nnreal_real).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun w ↦ le_min zero_le_one w.coe_nonneg)]
    exact hfin_real

/-- Exact evaluation of the Stieltjes tail of `alphaStableBernsteinMeasure α`: for $\alpha \in
(0, 1)$ and $s > 0$, `bernsteinTail 0 (alphaStableBernsteinMeasure α) s = s ^ (-α) /
Real.Gamma (1 - α)`. -/
theorem bernsteinTail_alphaStableBernsteinMeasure {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hs : 0 < s) :
    bernsteinTail 0 (alphaStableBernsteinMeasure α) s = s ^ (-α) / Real.Gamma (1 - α) := by
  have hG_pos : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  rw [bernsteinTail_def, zero_add, alphaStableBernsteinMeasure_Ioi_toNNReal hα0 hα1 hs,
    ENNReal.toReal_ofReal (div_nonneg (Real.rpow_pos_of_pos hs _).le hG_pos.le)]

/-- Exact Lévy–Khintchine evaluation for the fractional power Bernstein function: for
$\alpha \in (0, 1)$ and $x \ge 0$, `bernsteinLevyKhintchineExponent 0 0
(alphaStableBernsteinMeasure α) x = x ^ α`. -/
theorem bernsteinLevyKhintchineExponent_alphaStableBernsteinMeasure {α x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 ≤ x) :
    bernsteinLevyKhintchineExponent 0 0 (alphaStableBernsteinMeasure α) x = x ^ α := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [Real.zero_rpow hα0.ne']
  · have hν := isBernsteinLevyMeasure_alphaStableBernsteinMeasure hα0 hα1
    have hG_pos : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
    rw [← laplace_bernsteinTail_eq 0 0 hν hx_pos, zero_add]
    have hcongr : ∫ s in Ioi 0, Real.exp (-(x * s)) *
        bernsteinTail 0 (alphaStableBernsteinMeasure α) s =
        (Real.Gamma (1 - α))⁻¹ *
          ∫ s in Ioi 0, s ^ ((1 - α) - 1) * Real.exp (-(x * s)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
      rw [bernsteinTail_alphaStableBernsteinMeasure hα0 hα1 hs, show (1 - α) - 1 = -α by ring]
      ring
    rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) hx_pos]
    calc x * ((Real.Gamma (1 - α))⁻¹ * ((1 / x) ^ (1 - α) * Real.Gamma (1 - α)))
        = x * (x ^ (-(1 - α))) := by
          rw [one_div, Real.inv_rpow hx_pos.le, ← Real.rpow_neg hx_pos.le]
          field_simp [hG_pos.ne']
      _ = x ^ α := by
          nth_rw 1 [← Real.rpow_one x]
          rw [← Real.rpow_add hx_pos]
          congr 1
          ring

private lemma integral_Ioc_mul_bernsteinTail_alphaStable_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (v : ℝ → ℝ) (τ : ℝ) :
    ∫ s in Ioc 0 τ, v (τ - s) * bernsteinTail 0 (alphaStableBernsteinMeasure α) s =
      riemannLiouvilleIntegral (1 - α) 0 v τ := by
  rw [riemannLiouvilleIntegral_def]
  rcases le_or_gt τ 0 with hτ | hτ
  · rw [Ioc_eq_empty_of_le hτ, Ioo_eq_empty_of_le hτ]
    simp
  · rw [← intervalIntegral.integral_of_le hτ.le, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hτ.le]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun r ↦ v (τ - r) * bernsteinTail 0 (alphaStableBernsteinMeasure α) r) τ (a := 0) (b := τ)
    simp only [sub_self, sub_zero] at hsub
    rw [← hsub, intervalIntegral.integral_of_le hτ.le, intervalIntegral.integral_of_le hτ.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hts : 0 < τ - t := sub_pos.mpr ht.2
    rw [bernsteinTail_alphaStableBernsteinMeasure hα0 hα1 hts, smul_eq_mul, sub_sub_cancel,
      show 1 - α - 1 = -α by ring]
    ring

/-- **Specialization to classical Caputo fractional derivative**: for $\alpha \in (0, 1)$,
`bernsteinCaputoDeriv 0 0 (alphaStableBernsteinMeasure α) u t = caputoDeriv α 0 u t`
for every $u : \mathbb{R} \to \mathbb{R}$ and every $t \in \mathbb{R}$. -/
theorem bernsteinCaputoDeriv_alphaStableBernsteinMeasure_eq_caputoDeriv {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (u : ℝ → ℝ) (t : ℝ) :
    bernsteinCaputoDeriv 0 0 (alphaStableBernsteinMeasure α) u t =
      caputoDeriv α 0 u t := by
  rw [bernsteinCaputoDeriv_def, zero_mul, zero_add, caputoDeriv_def]
  exact integral_Ioc_mul_bernsteinTail_alphaStable_eq hα0 hα1 (deriv u) t

/-- **Specialization to classical Riemann–Liouville fractional derivative**: for $\alpha \in
(0, 1)$, `bernsteinRLDeriv 0 0 (alphaStableBernsteinMeasure α) u t = riemannLiouvilleDeriv α 0 u t`
for every $u : \mathbb{R} \to \mathbb{R}$ and every $t \in \mathbb{R}$. -/
theorem bernsteinRLDeriv_alphaStableBernsteinMeasure_eq_riemannLiouvilleDeriv {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (u : ℝ → ℝ) (t : ℝ) :
    bernsteinRLDeriv 0 0 (alphaStableBernsteinMeasure α) u t =
      riemannLiouvilleDeriv α 0 u t := by
  rw [bernsteinRLDeriv_def, zero_mul, zero_add, riemannLiouvilleDeriv_def]
  have heq : (fun τ ↦ ∫ s in Ioc 0 τ, u (τ - s) *
      bernsteinTail 0 (alphaStableBernsteinMeasure α) s) =
      fun τ ↦ riemannLiouvilleIntegral (1 - α) 0 u τ :=
    funext (integral_Ioc_mul_bernsteinTail_alphaStable_eq hα0 hα1 u)
  rw [heq]

end PowerSpecialization

/-! ### Non-Vacuity, Guard Sharpness, and Concrete Witnesses -/

section Witnesses

/-- Negative Lévy-measure witness: $\delta_0$ fails `IsBernsteinLevyMeasure` because it charges
$\{0\}$. -/
theorem not_isBernsteinLevyMeasure_dirac_zero :
    ¬ IsBernsteinLevyMeasure (Measure.dirac (0 : ℝ≥0)) := by
  intro h
  have hz := h.measure_singleton_zero
  simp at hz

/-- Guard sharpness witness at $t = 0$: for $\alpha = 1/2$, `alphaStableBernsteinMeasure (1 / 2)`
assigns infinite mass to $(0, \infty)$, so `bernsteinTail 0 (alphaStableBernsteinMeasure (1 / 2)) 0`
collapses to $0$ only via Mathlib's totalized convention `ENNReal.toReal ⊤ = 0`, whereas at
$s = 1/4$ it evaluates to $2 / \Gamma(1/2) > 0$. -/
theorem alphaStableBernsteinMeasure_half_Ioi_zero_eq_top :
    alphaStableBernsteinMeasure (1 / 2) (Ioi (0 : ℝ≥0)) = ⊤ ∧
      bernsteinTail 0 (alphaStableBernsteinMeasure (1 / 2)) 0 = 0 ∧
      bernsteinTail 0 (alphaStableBernsteinMeasure (1 / 2)) (1 / 4) =
        2 / Real.Gamma (1 / 2) := by
  have h12_0 : (0 : ℝ) < 1 / 2 := by norm_num
  have h12_1 : (1 / 2 : ℝ) < 1 := by norm_num
  have htop : alphaStableBernsteinMeasure (1 / 2) (Ioi (0 : ℝ≥0)) = ⊤ := by
    rw [eq_top_iff]
    by_contra hlt
    push Not at hlt
    have hlt' : alphaStableBernsteinMeasure (1 / 2) (Ioi (0 : ℝ≥0)) < ⊤ := hlt
    obtain ⟨n, hn⟩ := exists_nat_gt
      ((alphaStableBernsteinMeasure (1 / 2) (Ioi (0 : ℝ≥0))).toReal * Real.Gamma (1 / 2))
    let k : ℕ := max n 1
    have hk_pos : (0 : ℝ) < k := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_right n 1))
    let s : ℝ := 1 / (k : ℝ) ^ 2
    have hs_pos : 0 < s := by positivity
    have hsub : Ioi s.toNNReal ⊆ Ioi (0 : ℝ≥0) := Ioi_subset_Ioi bot_le
    have hle := measure_mono hsub (μ := alphaStableBernsteinMeasure (1 / 2))
    have hreal : (alphaStableBernsteinMeasure (1 / 2) (Ioi s.toNNReal)).toReal ≤
        (alphaStableBernsteinMeasure (1 / 2) (Ioi (0 : ℝ≥0))).toReal :=
      ENNReal.toReal_mono hlt'.ne hle
    have hval : (alphaStableBernsteinMeasure (1 / 2) (Ioi s.toNNReal)).toReal =
        (k : ℝ) / Real.Gamma (1 / 2) := by
      have hbt := bernsteinTail_alphaStableBernsteinMeasure h12_0 h12_1 hs_pos
      rw [bernsteinTail_def, zero_add] at hbt
      rw [hbt]
      have hrpow : s ^ (-(1 / 2 : ℝ)) = (k : ℝ) := by
        dsimp only [s]
        rw [one_div, Real.rpow_neg (inv_nonneg.mpr (sq_nonneg _)),
          Real.inv_rpow (sq_nonneg _), inv_inv, ← Real.sqrt_eq_rpow, Real.sqrt_sq hk_pos.le]
      rw [hrpow, show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num]
    rw [hval] at hreal
    have hG : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    have hkn : (k : ℝ) ≤ (alphaStableBernsteinMeasure (1 / 2) (Ioi (0 : ℝ≥0))).toReal *
        Real.Gamma (1 / 2) := (div_le_iff₀ hG).mp hreal
    have hn_le : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left n 1
    linarith
  refine ⟨htop, ?_, ?_⟩
  · rw [bernsteinTail_def, zero_add, Real.toNNReal_zero, htop, ENNReal.toReal_top]
  · rw [bernsteinTail_alphaStableBernsteinMeasure h12_0 h12_1 (by norm_num)]
    have hrpow : (1 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) = 2 := by
      rw [one_div, Real.rpow_neg (by norm_num), Real.inv_rpow (by norm_num), inv_inv,
        show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by norm_num)]
    rw [hrpow, show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num]

/-- Sharpness witness for continuity of $\nu_f$ in `bernsteinCaputoDeriv_eq_bernsteinRLDeriv_sub`:
for $a = 1$, $b = 0$, $\nu = \delta_1$, and $u \equiv 1$, at the atom $t = 1$ (where
`ContinuousAt (bernsteinTail 1 (Measure.dirac 1)) 1` fails), the Caputo derivative is $0$ whereas
the Riemann–Liouville derivative minus $\nu_f(1) u(0)$ is $-1 \neq 0$. -/
theorem bernsteinCaputoDeriv_ne_bernsteinRLDeriv_sub_at_atom :
    bernsteinCaputoDeriv 1 0 (Measure.dirac (1 : ℝ≥0)) (fun _ ↦ 1) 1 ≠
      bernsteinRLDeriv 1 0 (Measure.dirac (1 : ℝ≥0)) (fun _ ↦ 1) 1 -
        bernsteinTail 1 (Measure.dirac (1 : ℝ≥0)) 1 * 1 := by
  have htail : ∀ s : ℝ, bernsteinTail 1 (Measure.dirac (1 : ℝ≥0)) s =
      if s < 1 then 2 else 1 := by
    intro s
    rw [bernsteinTail_def, Measure.dirac_apply' _ measurableSet_Ioi]
    by_cases hs : s < 1
    · have hmem : (1 : ℝ≥0) ∈ Ioi s.toNNReal := by
        rw [mem_Ioi, ← NNReal.coe_lt_coe, NNReal.coe_one]
        by_cases hs0 : 0 ≤ s
        · rw [Real.coe_toNNReal s hs0]
          exact hs
        · rw [Real.toNNReal_of_nonpos (not_le.mp hs0).le, NNReal.coe_zero]
          exact zero_lt_one
      rw [indicator_of_mem hmem]
      simp only [hs, ↓reduceIte]
      norm_num
    · have hnmem : (1 : ℝ≥0) ∉ Ioi s.toNNReal := by
        rw [mem_Ioi, ← NNReal.coe_lt_coe, NNReal.coe_one]
        have hs1 : 1 ≤ s := not_lt.mp hs
        rw [Real.coe_toNNReal s (zero_le_one.trans hs1)]
        exact hs
      rw [indicator_of_notMem hnmem]
      simp only [hs, ↓reduceIte]
      norm_num
  have hF_eq : ∀ τ : ℝ, 0 ≤ τ →
      (∫ s in Ioc 0 τ, (1 : ℝ) * bernsteinTail 1 (Measure.dirac (1 : ℝ≥0)) s) =
        if τ ≤ 1 then 2 * τ else τ + 1 := by
    intro τ hτ
    simp_rw [one_mul, htail]
    split_ifs with hτ1
    · rw [integral_Ioc_eq_integral_Ioo]
      have hcongr : ∫ s in Ioo 0 τ, (if s < 1 then (2 : ℝ) else 1) =
          ∫ s in Ioo 0 τ, (2 : ℝ) :=
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          simp only [hs.2.trans_le hτ1, ↓reduceIte]
      rw [hcongr, setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hτ, sub_zero]
      ring
    · push Not at hτ1
      have hsplit : Ioo (0 : ℝ) τ = Ioo 0 1 ∪ Ico 1 τ :=
        (Ioo_union_Ico_eq_Ioo zero_lt_one hτ1.le).symm
      have hdisj : Disjoint (Ioo (0 : ℝ) 1) (Ico 1 τ) :=
        Set.disjoint_left.mpr fun _ hx hy ↦ not_le.mpr hx.2 hy.1
      have hint1 : IntegrableOn (fun s : ℝ ↦ if s < 1 then (2 : ℝ) else 1) (Ioo 0 1) :=
        (integrableOn_const (C := (2 : ℝ)) (hs := measure_Ioo_lt_top.ne)).congr_fun
          (fun s hs ↦ by simp only [hs.2, ↓reduceIte]) measurableSet_Ioo
      have hint2 : IntegrableOn (fun s : ℝ ↦ if s < 1 then (2 : ℝ) else 1) (Ico 1 τ) :=
        (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ico_lt_top.ne)).congr_fun
          (fun s hs ↦ by simp only [not_lt.mpr hs.1, ↓reduceIte]) measurableSet_Ico
      rw [integral_Ioc_eq_integral_Ioo, hsplit,
        setIntegral_union hdisj measurableSet_Ico hint1 hint2]
      have h1 : ∫ s in Ioo (0 : ℝ) 1, (if s < 1 then (2 : ℝ) else 1) = 2 := by
        rw [setIntegral_congr_fun measurableSet_Ioo (g := fun _ ↦ (2 : ℝ))
            fun s hs ↦ by simp only [hs.2, ↓reduceIte],
          setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le zero_le_one]
        norm_num
      have h2 : ∫ s in Ico (1 : ℝ) τ, (if s < 1 then (2 : ℝ) else 1) = τ - 1 := by
        rw [setIntegral_congr_fun measurableSet_Ico (g := fun _ ↦ (1 : ℝ))
            fun s hs ↦ by simp only [not_lt.mpr hs.1, ↓reduceIte],
          setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le hτ1.le, mul_one]
      rw [h1, h2]
      ring
  have hnot_diff : ¬ DifferentiableAt ℝ
      (fun τ ↦ ∫ s in Ioc 0 τ, (1 : ℝ) * bernsteinTail 1 (Measure.dirac (1 : ℝ≥0)) s) 1 := by
    intro hdiff
    have hdw_left : HasDerivWithinAt
        (fun τ ↦ ∫ s in Ioc 0 τ, (1 : ℝ) * bernsteinTail 1 (Measure.dirac (1 : ℝ≥0)) s)
        2 (Icc 0 1) 1 := by
      have hd : HasDerivWithinAt (fun τ : ℝ ↦ 2 * τ) 2 (Icc 0 1) 1 :=
        ((hasDerivAt_id' (1 : ℝ)).const_mul 2).hasDerivWithinAt.congr_deriv (by ring)
      exact hd.congr (fun τ hτ ↦ by rw [hF_eq τ hτ.1]; simp only [hτ.2, ↓reduceIte])
        (by rw [hF_eq 1 zero_le_one]; norm_num)
    have hdw_right : HasDerivWithinAt
        (fun τ ↦ ∫ s in Ioc 0 τ, (1 : ℝ) * bernsteinTail 1 (Measure.dirac (1 : ℝ≥0)) s)
        1 (Ici 1) 1 := by
      have hd : HasDerivWithinAt (fun τ : ℝ ↦ τ + 1) 1 (Ici 1) 1 :=
        ((hasDerivAt_id' (1 : ℝ)).add_const 1).hasDerivWithinAt
      refine hd.congr (fun τ hτ ↦ ?_) (by rw [hF_eq 1 zero_le_one]; norm_num)
      rcases eq_or_lt_of_le (mem_Ici.mp hτ) with rfl | h1τ
      · rw [hF_eq 1 zero_le_one]; norm_num
      · rw [hF_eq τ (zero_le_one.trans h1τ.le)]; simp only [not_le.mpr h1τ, ↓reduceIte]
    have h2 : derivWithin
        (fun τ ↦ ∫ s in Ioc 0 τ, (1 : ℝ) * bernsteinTail 1 (Measure.dirac (1 : ℝ≥0)) s)
        (Icc 0 1) 1 = 2 :=
      hdw_left.derivWithin (uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_rfl⟩)
    have h1 : derivWithin
        (fun τ ↦ ∫ s in Ioc 0 τ, (1 : ℝ) * bernsteinTail 1 (Measure.dirac (1 : ℝ≥0)) s)
        (Ici 1) 1 = 1 :=
      hdw_right.derivWithin (uniqueDiffWithinAt_Ici 1)
    have h2' := hdiff.hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_rfl⟩)
    have h1' := hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 1)
    linarith
  rw [bernsteinCaputoDeriv_const, bernsteinRLDeriv_def, zero_mul, zero_add,
    deriv_zero_of_not_differentiableAt hnot_diff, htail 1]
  simp only [lt_self_iff_false, ↓reduceIte]
  norm_num

/-- Positive non-vacuity witness: for $f(x) = 1 + 2 x + (1 - \mathrm{e}^{-x})$ (with $a = 1$,
$b = 2$, $\nu = \delta_1$) and $u(t) = \mathrm{e}^{-t}$, $\delta_1$ is a Bernstein Lévy measure,
$f(x) = 1 + 2 x + (1 - \mathrm{e}^{-x})$ for $x \ge 0$, and the Laplace transform identity holds at
$x = 1$ with explicit value $\frac{\mathrm{e}^{-1}}{2} - 2$. -/
theorem laplace_bernsteinCaputoDeriv_dirac_one_exp :
    IsBernsteinLevyMeasure (Measure.dirac (1 : ℝ≥0)) ∧
      (∀ x ≥ 0, bernsteinLevyKhintchineExponent 1 2 (Measure.dirac (1 : ℝ≥0)) x =
        1 + 2 * x + (1 - Real.exp (-x))) ∧
      (∫ t in Ioi 0, Real.exp (-(1 * t)) *
        bernsteinCaputoDeriv 1 2 (Measure.dirac (1 : ℝ≥0)) (fun t ↦ Real.exp (-t)) t =
          Real.exp (-1) / 2 - 2) := by
  have hν : IsBernsteinLevyMeasure (Measure.dirac (1 : ℝ≥0)) := by
    rw [isBernsteinLevyMeasure_iff]
    refine ⟨?_, integrable_dirac (by simp)⟩
    rw [Measure.dirac_apply' _ (measurableSet_singleton 0)]
    simp
  have hf_eq : ∀ x ≥ 0, bernsteinLevyKhintchineExponent 1 2 (Measure.dirac (1 : ℝ≥0)) x =
      1 + 2 * x + (1 - Real.exp (-x)) := by
    intro x _
    rw [bernsteinLevyKhintchineExponent_apply, bernsteinLevyJumpExponent_apply, integral_dirac]
    simp
  refine ⟨hν, hf_eq, ?_⟩
  let u : ℝ → ℝ := fun t ↦ Real.exp (-t)
  have hu_cont : ContinuousWithinAt u (Ici 0) 0 :=
    (Real.continuous_exp.comp continuous_neg).continuousAt.continuousWithinAt
  have hu_diff : ∀ t > 0, DifferentiableAt ℝ u t := fun t _ ↦
    (hasDerivAt_neg t).exp.differentiableAt
  have hu_deriv : ∀ t : ℝ, deriv u t = -Real.exp (-t) := fun t ↦ by
    have hd : HasDerivAt u (-Real.exp (-t)) t :=
      (hasDerivAt_neg t).exp.congr_deriv (by ring)
    exact hd.deriv
  have hint_exp2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-2 * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by norm_num) 0
  have hint_u : IntegrableOn (fun t ↦ Real.exp (-(1 * t)) * u t) (Ioi 0) :=
    hint_exp2.congr_fun (fun t _ ↦ by
      dsimp only [u]; rw [← Real.exp_add, show -(1 * t) + -t = -2 * t by ring])
      measurableSet_Ioi
  have hint_u' : IntegrableOn (fun t ↦ Real.exp (-(1 * t)) * deriv u t) (Ioi 0) :=
    hint_exp2.neg.congr_fun (fun t _ ↦ by
      simp only [Pi.neg_apply]
      rw [hu_deriv t, mul_neg, ← Real.exp_add, show -(1 * t) + -t = -2 * t by ring])
      measurableSet_Ioi
  have hL : ∫ t in Ioi 0, Real.exp (-(1 * t)) * u t = 1 / 2 := by
    have he := integral_exp_mul_Ioi (a := (-2 : ℝ)) (by norm_num) 0
    simp only [mul_zero, Real.exp_zero] at he
    have hcongr : ∫ t in Ioi 0, Real.exp (-(1 * t)) * u t = ∫ t in Ioi 0, Real.exp (-2 * t) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        dsimp only [u]; rw [← Real.exp_add]; congr 1; ring
    rw [hcongr, he]
    norm_num
  rw [laplace_bernsteinCaputoDeriv 1 2 hν one_pos hu_cont hu_diff hint_u hint_u',
    hf_eq 1 zero_le_one, hL]
  simp only [u, neg_zero, Real.exp_zero, mul_one, div_one]
  ring

end Witnesses

end MeasureTheory
