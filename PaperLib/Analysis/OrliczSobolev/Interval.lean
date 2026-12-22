module

public import PaperLib.Analysis.OrliczSobolev.WeakGradient
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import TauCeti.Analysis.Sobolev.WeakDeriv.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.DifferenceQuotient
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.IntervalIndicator
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.Invariant
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.RadonNikodym
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# One-Dimensional Orlicz–Sobolev Spaces on Intervals and $\mathbb{R}$

Unconditional ($\Delta_2$-free) 1D Orlicz–Sobolev infrastructure for paths in a normed space `E`:
quantitative modular-to-Luxemburg bounds, `orliczIntervalModulus`, bundled interval Sobolev spaces
`W1PhiInterval E Φ a b`, and local Orlicz–Sobolev paths `MemW1PhiLoc u u' Φ`.

## Main declarations
* `eLuxemburgNorm_le_ofReal_max_one_of_orliczModular_le`,
  `luxemburgNorm_le_max_one_of_orliczModular_le`, `luxemburgNorm_le_max_one_of_integral_le`,
  `orliczIntervalModulus`, `OrliczSpace.norm_intervalIntegral_le`,
  `MemOrlicz.norm_intervalIntegral_le`.
* `w1PhiIntervalSubmodule`, `isClosed_w1PhiIntervalSubmodule`, `W1PhiInterval`,
  `W1PhiInterval.continuousRep`, `W1PhiInterval.norm_continuousRep_sub_le`,
  `W1PhiInterval.norm_continuousRep_le_orlicz`.
* `MemW1PhiLoc`, `memW1PhiLoc_iff_forall_Ioo`, `MemW1PhiLoc.toW1PhiInterval`,
  `MemW1PhiLoc.integral_eq_sub`, `MemW1PhiLoc.translate`, `MemW1PhiLoc.neg_comp`,
  `MemW1PhiLoc.piecewise`, `MemW1PhiLoc.clampLeft`, `MemW1PhiLoc.clampRight`.

## References

* Renan J. S. Isneri, Piero Montecchiari, *Prescribed--Energy Connecting Orbits for Quasilinear
  Conservative Systems*, arXiv:2606.22031 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public noncomputable section

open Filter Set Topology TopologicalSpace intervalIntegral
open scoped ENNReal NNReal Interval

namespace MeasureTheory

section ModularBoundsAndIntervalModulus

variable {α E : Type*} [MeasurableSpace α] [SeminormedAddCommGroup E]

/-- **Quantitative modular-to-Luxemburg bound (in `ℝ≥0∞`)**: `orliczModular ≤ ENNReal.ofReal C`
implies `eLuxemburgNorm ≤ ENNReal.ofReal (max 1 C)` without `Δ₂`. -/
theorem eLuxemburgNorm_le_ofReal_max_one_of_orliczModular_le {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {f : α → E} {μ : Measure α} {C : ℝ}
    (hmod : orliczModular (toYoungFunction Φ) f μ ≤ ENNReal.ofReal C) :
    eLuxemburgNorm (toYoungFunction Φ) f μ ≤ ENNReal.ofReal (max 1 C) := by
  let c : ℝ≥0 := ⟨max 1 C, le_max_of_le_left zero_le_one⟩
  have hc1 : (1 : ℝ≥0) ≤ c := le_max_left 1 C
  have hc0 : 0 < c := zero_lt_one.trans_le hc1
  have hc_pos : 0 < (c : ℝ) := NNReal.coe_pos.2 hc0
  have hint : ∫⁻ x, toYoungFunction Φ (‖f x‖₊ / c) ∂μ ≤ 1 := by
    calc ∫⁻ x, toYoungFunction Φ (‖f x‖₊ / c) ∂μ
        ≤ ∫⁻ x, ((c⁻¹ : ℝ≥0) : ℝ≥0∞) * toYoungFunction Φ ‖f x‖₊ ∂μ :=
          lintegral_mono fun x ↦ by
            simpa [div_eq_inv_mul] using
              hΦ.isYoungFunction.map_mul_le (inv_le_one_of_one_le₀ hc1) ‖f x‖₊
      _ = ((c⁻¹ : ℝ≥0) : ℝ≥0∞) * orliczModular (toYoungFunction Φ) f μ := by
          rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, orliczModular_def]
      _ ≤ ((c⁻¹ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (max 1 C) :=
          mul_le_mul_right (hmod.trans (ENNReal.ofReal_le_ofReal (le_max_right 1 C))) _
      _ ≤ 1 := by
          rw [show ((c⁻¹ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ((c : ℝ)⁻¹) by
              rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_inv],
            ← ENNReal.ofReal_mul (inv_nonneg.2 hc_pos.le), ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal ((inv_mul_le_iff₀ hc_pos).2 (by rw [mul_one]; rfl))
  rw [show ENNReal.ofReal (max 1 C) = (c : ℝ≥0∞) from ENNReal.ofReal_eq_coe_nnreal hc_pos.le,
    eLuxemburgNorm_def]
  exact iInf₂_le_of_le c hc0 (iInf_le _ hint)

/-- **Membership in `MemOrlicz` from a finite modular bound** (unconditional without `Δ₂`). -/
theorem memOrlicz_of_orliczModular_le {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {f : α → E}
    {μ : Measure α} {C : ℝ} (hf : AEStronglyMeasurable f μ)
    (hmod : orliczModular (toYoungFunction Φ) f μ ≤ ENNReal.ofReal C) :
    MemOrlicz (toYoungFunction Φ) f μ :=
  memOrlicz_iff.2 ⟨hf,
    (eLuxemburgNorm_le_ofReal_max_one_of_orliczModular_le hΦ hmod).trans_lt ENNReal.ofReal_lt_top⟩

/-- **Quantitative modular-to-Luxemburg norm bound**: `orliczModular ≤ ENNReal.ofReal C` implies
`luxemburgNorm Φ f μ ≤ max 1 C`. -/
theorem luxemburgNorm_le_max_one_of_orliczModular_le {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {f : α → E} {μ : Measure α} {C : ℝ}
    (hmod : orliczModular (toYoungFunction Φ) f μ ≤ ENNReal.ofReal C) :
    luxemburgNorm Φ f μ ≤ max 1 C := by
  rw [luxemburgNorm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLuxemburgNorm_le_ofReal_max_one_of_orliczModular_le hΦ hmod)).trans_eq
    (ENNReal.toReal_ofReal (le_max_of_le_left zero_le_one))

private lemma orliczModular_eq_ofReal_integral {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {f : α → E}
    {μ : Measure α} (hint : Integrable (fun x ↦ Φ ‖f x‖) μ) :
    orliczModular (toYoungFunction Φ) f μ = ENNReal.ofReal (∫ x, Φ ‖f x‖ ∂μ) := by
  rw [orliczModular_def,
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ hΦ.nonneg _)]
  exact lintegral_congr fun _ ↦ toYoungFunction_apply Φ _

/-- **Quantitative Bochner-modular-to-Luxemburg bound (in `ℝ≥0∞`)** when
`∫ x, Φ ‖f x‖ ∂μ ≤ C`. -/
theorem eLuxemburgNorm_le_max_one_of_integral_le {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {f : α → E} {μ : Measure α} (hint : Integrable (fun x ↦ Φ ‖f x‖) μ) {C : ℝ}
    (hle : ∫ x, Φ ‖f x‖ ∂μ ≤ C) :
    eLuxemburgNorm (toYoungFunction Φ) f μ ≤ ENNReal.ofReal (max 1 C) :=
  eLuxemburgNorm_le_ofReal_max_one_of_orliczModular_le hΦ <|
    (orliczModular_eq_ofReal_integral hΦ hint).trans_le (ENNReal.ofReal_le_ofReal hle)

/-- **Membership in `MemOrlicz` from an integrable Bochner modular bound**. -/
theorem memOrlicz_of_integral_le {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {f : α → E} {μ : Measure α}
    (hf : AEStronglyMeasurable f μ) (hint : Integrable (fun x ↦ Φ ‖f x‖) μ)
    {C : ℝ} (hle : ∫ x, Φ ‖f x‖ ∂μ ≤ C) : MemOrlicz (toYoungFunction Φ) f μ :=
  memOrlicz_of_orliczModular_le hΦ hf <|
    (orliczModular_eq_ofReal_integral hΦ hint).trans_le (ENNReal.ofReal_le_ofReal hle)

/-- **Quantitative Bochner-modular-to-Luxemburg norm bound** when `∫ x, Φ ‖f x‖ ∂μ ≤ C`. -/
theorem luxemburgNorm_le_max_one_of_integral_le {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {f : α → E} {μ : Measure α} (hint : Integrable (fun x ↦ Φ ‖f x‖) μ)
    {C : ℝ} (hle : ∫ x, Φ ‖f x‖ ∂μ ≤ C) : luxemburgNorm Φ f μ ≤ max 1 C :=
  luxemburgNorm_le_max_one_of_orliczModular_le hΦ <|
    (orliczModular_eq_ofReal_integral hΦ hint).trans_le (ENNReal.ofReal_le_ofReal hle)

/-- Explicit Orlicz interval continuity modulus `δ ↦ 2 / nFunctionInv (nComplement Φ) δ⁻¹`
for `0 < δ`, and `0` for `δ ≤ 0`. -/
def orliczIntervalModulus (Φ : ℝ → ℝ) (δ : ℝ) : ℝ :=
  if 0 < δ then 2 / nFunctionInv (nComplement Φ) δ⁻¹ else 0

theorem orliczIntervalModulus_def (Φ : ℝ → ℝ) (δ : ℝ) :
    orliczIntervalModulus Φ δ = if 0 < δ then 2 / nFunctionInv (nComplement Φ) δ⁻¹ else 0 := rfl

/-- Vanishing of `orliczIntervalModulus` on nonpositive step sizes `δ ≤ 0`. -/
theorem orliczIntervalModulus_of_nonpos (Φ : ℝ → ℝ) {δ : ℝ} (hδ : δ ≤ 0) :
    orliczIntervalModulus Φ δ = 0 := by simp [orliczIntervalModulus_def, not_lt.2 hδ]

@[simp, grind =]
theorem orliczIntervalModulus_zero (Φ : ℝ → ℝ) : orliczIntervalModulus Φ 0 = 0 :=
  orliczIntervalModulus_of_nonpos Φ le_rfl

/-- Explicit positive-argument formula for `orliczIntervalModulus`. -/
theorem orliczIntervalModulus_of_pos (Φ : ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    orliczIntervalModulus Φ δ = 2 / nFunctionInv (nComplement Φ) δ⁻¹ := by
  simp [orliczIntervalModulus_def, hδ]

/-- Nonnegativity of `orliczIntervalModulus` for any `N`-function `Φ`. -/
theorem orliczIntervalModulus_nonneg {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) (δ : ℝ) :
    0 ≤ orliczIntervalModulus Φ δ := by
  rw [orliczIntervalModulus_def]; split_ifs
  · exact div_nonneg zero_le_two (hΦ.nComplement.nFunctionInv_nonneg _)
  · exact le_rfl

/-- Strict positivity of `orliczIntervalModulus Φ δ` whenever `0 < δ`. -/
theorem orliczIntervalModulus_pos {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {δ : ℝ} (hδ : 0 < δ) :
    0 < orliczIntervalModulus Φ δ := by
  rw [orliczIntervalModulus_of_pos Φ hδ]
  exact div_pos zero_lt_two (by simpa [nFunctionInv_zero] using
    hΦ.nComplement.strictMonoOn_nFunctionInv le_rfl (inv_nonneg.2 hδ.le) (inv_pos.2 hδ))

/-- Monotonicity of `orliczIntervalModulus Φ` on `ℝ`. -/
theorem orliczIntervalModulus_mono {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) :
    Monotone (orliczIntervalModulus Φ) := by
  intro δ₁ δ₂ hδ; rcases le_or_gt δ₁ 0 with h₁ | h₁
  · rw [orliczIntervalModulus_of_nonpos Φ h₁]; exact orliczIntervalModulus_nonneg hΦ δ₂
  · have h₂ : 0 < δ₂ := h₁.trans_le hδ
    rw [orliczIntervalModulus_of_pos Φ h₁, orliczIntervalModulus_of_pos Φ h₂]
    have hinv₂ : 0 < nFunctionInv (nComplement Φ) δ₂⁻¹ := by
      simpa [nFunctionInv_zero] using
        hΦ.nComplement.strictMonoOn_nFunctionInv le_rfl (inv_nonneg.2 h₂.le) (inv_pos.2 h₂)
    exact div_le_div_of_nonneg_left zero_le_two hinv₂ <|
      hΦ.nComplement.strictMonoOn_nFunctionInv.monotoneOn (inv_nonneg.2 h₂.le)
        (inv_nonneg.2 h₁.le) ((inv_le_inv₀ h₂ h₁).2 hδ)

/-- Convergence of `orliczIntervalModulus Φ δ` to `0` as `δ → 0⁺`. -/
theorem tendsto_orliczIntervalModulus_nhdsWithin_zero {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) :
    Tendsto (orliczIntervalModulus Φ) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_const_nhds.div_atTop
    (hΦ.nComplement.tendsto_nFunctionInv_atTop.comp tendsto_inv_nhdsGT_zero)).congr' (by
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      exact (orliczIntervalModulus_of_pos Φ hδ).symm)

/-- Continuity of `orliczIntervalModulus Φ` at `0`:
`Tendsto (orliczIntervalModulus Φ) (𝓝 0) (𝓝 0)`. -/
theorem tendsto_orliczIntervalModulus_zero {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) :
    Tendsto (orliczIntervalModulus Φ) (𝓝 0) (𝓝 0) := by
  have hleft : Tendsto (orliczIntervalModulus Φ) (𝓝[≤] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : δ ≤ 0)
      exact (orliczIntervalModulus_of_nonpos Φ hδ).symm)
  nth_rw 1 [← nhdsWithin_univ, ← Iic_union_Ioi (a := (0 : ℝ)), nhdsWithin_union]
  exact hleft.sup (tendsto_orliczIntervalModulus_nhdsWithin_zero hΦ)

end ModularBoundsAndIntervalModulus

section IntervalOrliczIntegrals

variable {E : Type*} [NormedAddCommGroup E] {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)]

/-- Every `u : OrliczSpace E Φ (volume.restrict (Ioo a b))` is integrable on `Ioo a b`. -/
theorem OrliczSpace.integrableOn_Ioo {a b : ℝ}
    (u : OrliczSpace E Φ (volume.restrict (Ioo a b))) : IntegrableOn u (Ioo a b) volume := by
  have hvol : (volume.restrict (Ioo a b)) (Ioo a b) ≠ ∞ := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_self]; exact measure_Ioo_lt_top.ne
  have h := OrliczSpace.integrableOn_of_measure_ne_top u measurableSet_Ioo hvol
  rwa [IntegrableOn, Measure.restrict_restrict measurableSet_Ioo, inter_self] at h

/-- Every `u : OrliczSpace E Φ (volume.restrict (Ioo a b))` is interval-integrable on `a..b`
when `a ≤ b`. -/
theorem OrliczSpace.intervalIntegrable_of_le {a b : ℝ} (hab : a ≤ b)
    (u : OrliczSpace E Φ (volume.restrict (Ioo a b))) : IntervalIntegrable u volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 (OrliczSpace.integrableOn_Ioo u)

/-- Explicit `L¹` norm bound on `Ioo p q ⊆ Ioo a b` for
`u : OrliczSpace E Φ (volume.restrict (Ioo a b))`. -/
theorem OrliczSpace.setIntegral_norm_Ioo_le {a b p q : ℝ}
    (u : OrliczSpace E Φ (volume.restrict (Ioo a b))) (hp : a ≤ p) (hq : q ≤ b) :
    ∫ r in Ioo p q, ‖u r‖ ∂volume ≤ orliczIntervalModulus Φ (q - p) * ‖u‖ := by
  rcases le_or_gt q p with hqp | hpq
  · rw [Ioo_eq_empty_of_le hqp, setIntegral_empty,
      orliczIntervalModulus_of_nonpos Φ (sub_nonpos.2 hqp), zero_mul]
  · have hsub : Ioo p q ⊆ Ioo a b := Ioo_subset_Ioo hp hq
    have hvol : (volume.restrict (Ioo a b)) (Ioo p q) ≠ ∞ := by
      rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2 hsub]
      exact measure_Ioo_lt_top.ne
    have hset := OrliczSpace.setIntegral_norm_le u measurableSet_Ioo hvol
    rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2 hsub] at hset
    have hmeas : ((volume.restrict (Ioo a b)) (Ioo p q)).toReal = q - p := by
      rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2 hsub, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_pos.2 hpq).le]
    have hind : ‖OrliczSpace.indicatorConst (Φ := nComplement Φ)
        (μ := volume.restrict (Ioo a b)) measurableSet_Ioo hvol (1 : ℝ)‖ =
        1 / nFunctionInv (nComplement Φ) (q - p)⁻¹ := by
      rw [OrliczSpace.norm_indicatorConst, hmeas, norm_one]
    rw [hind] at hset; rw [orliczIntervalModulus_of_pos Φ (sub_pos.2 hpq)]
    simpa only [mul_assoc, mul_one_div] using hset

/-- **Explicit Orlicz-to-`L¹` interval integral estimate**: for `s, t ∈ Icc a b`,
`‖∫ r in s..t, u r‖ ≤ orliczIntervalModulus Φ |t - s| * ‖u‖`. -/
theorem OrliczSpace.norm_intervalIntegral_le [NormedSpace ℝ E] {a b : ℝ}
    (u : OrliczSpace E Φ (volume.restrict (Ioo a b))) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) :
    ‖∫ r in s..t, u r‖ ≤ orliczIntervalModulus Φ |t - s| * ‖u‖ := by
  rcases le_total s t with hst | hts
  · calc ‖∫ r in s..t, u r‖ ≤ ∫ r in s..t, ‖u r‖ :=
          intervalIntegral.norm_integral_le_integral_norm hst
      _ = ∫ r in Ioo s t, ‖u r‖ ∂volume := by
          rw [intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo]
      _ ≤ orliczIntervalModulus Φ (t - s) * ‖u‖ := OrliczSpace.setIntegral_norm_Ioo_le u hs.1 ht.2
      _ = orliczIntervalModulus Φ |t - s| * ‖u‖ := by rw [abs_of_nonneg (sub_nonneg.2 hst)]
  · rw [intervalIntegral.integral_symm, norm_neg]
    calc ‖∫ r in t..s, u r‖ ≤ ∫ r in t..s, ‖u r‖ :=
          intervalIntegral.norm_integral_le_integral_norm hts
      _ = ∫ r in Ioo t s, ‖u r‖ ∂volume := by
          rw [intervalIntegral.integral_of_le hts, integral_Ioc_eq_integral_Ioo]
      _ ≤ orliczIntervalModulus Φ (s - t) * ‖u‖ := OrliczSpace.setIntegral_norm_Ioo_le u ht.1 hs.2
      _ = orliczIntervalModulus Φ |t - s| * ‖u‖ := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hts)]

/-- Every `u` satisfying `MemOrlicz (toYoungFunction Φ) u (volume.restrict (Ioo a b))` is
integrable on `(a, b)`. -/
theorem MemOrlicz.integrableOn_Ioo {a b : ℝ} {u : ℝ → E}
    (hu : MemOrlicz (toYoungFunction Φ) u (volume.restrict (Ioo a b))) :
    IntegrableOn u (Ioo a b) volume :=
  (OrliczSpace.integrableOn_Ioo (hu.toOrliczSpace u)).congr (OrliczSpace.coeFn_toOrliczSpace hu)

/-- Every `u` satisfying `MemOrlicz (toYoungFunction Φ) u (volume.restrict (Ioo a b))` is
interval-integrable on `a..b` when `a ≤ b`. -/
theorem MemOrlicz.intervalIntegrable_of_le {a b : ℝ} (hab : a ≤ b) {u : ℝ → E}
    (hu : MemOrlicz (toYoungFunction Φ) u (volume.restrict (Ioo a b))) :
    IntervalIntegrable u volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hu.integrableOn_Ioo

/-- **Explicit Orlicz-to-`L¹` interval integral estimate for `MemOrlicz`**: for `s, t ∈ Icc a b`,
`‖∫ r in s..t, u r‖ ≤ orliczIntervalModulus Φ |t - s| * luxemburgNorm Φ u ...`. -/
theorem MemOrlicz.norm_intervalIntegral_le [NormedSpace ℝ E] {a b : ℝ} {u : ℝ → E}
    (hu : MemOrlicz (toYoungFunction Φ) u (volume.restrict (Ioo a b)))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖∫ r in s..t, u r‖ ≤
      orliczIntervalModulus Φ |t - s| * luxemburgNorm Φ u (volume.restrict (Ioo a b)) := by
  have hnull : volume ({a, b} : Set ℝ) = 0 :=
    (Set.toFinite ({a, b} : Set ℝ)).countable.measure_zero volume
  have hae_uIoc : ∀ᵐ r ∂volume, r ∈ uIoc s t → u r = (hu.toOrliczSpace u) r := by
    filter_upwards
      [(ae_restrict_iff' measurableSet_Ioo).1 (OrliczSpace.coeFn_toOrliczSpace hu).symm,
        measure_eq_zero_iff_ae_notMem.1 hnull] with r hr hnab hr_mem
    have h1 := (uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)) hr_mem
    exact hr ⟨lt_of_le_of_ne h1.1 (fun h ↦ hnab (by simp [h])),
      lt_of_le_of_ne h1.2 (fun h ↦ hnab (by simp [h]))⟩
  rw [intervalIntegral.integral_congr_ae hae_uIoc, ← OrliczSpace.norm_toOrliczSpace hu]
  exact OrliczSpace.norm_intervalIntegral_le (hu.toOrliczSpace u) hs ht

end IntervalOrliczIntegrals

section W1PhiIntervalSpace

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (Φ : ℝ → ℝ) [hΦ : Fact (IsNFunction Φ)] (a b : ℝ)

/-- Closed Sobolev submodule `w1PhiIntervalSubmodule E Φ a b` of pairs `(u, u')` in
`OrliczSpace E Φ (volume.restrict (Ioo a b))` satisfying
`HasWeakLineDerivOn volume ⟨Ioo a b, _⟩ u u' 1`. -/
def w1PhiIntervalSubmodule :
    Submodule ℝ
      (OrliczSpace E Φ (volume.restrict (Ioo a b)) ×
        OrliczSpace E Φ (volume.restrict (Ioo a b))) where
  carrier := {p | TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ p.1 p.2 1}
  zero_mem' := (TauCeti.hasWeakLineDerivOn_zero.congr_ae
    OrliczSpace.coeFn_zero.symm).congr_ae_deriv OrliczSpace.coeFn_zero.symm
  add_mem' {p q} hp hq := ((hp.add hq).congr_ae
    (OrliczSpace.coeFn_add p.1 q.1).symm).congr_ae_deriv (OrliczSpace.coeFn_add p.2 q.2).symm
  smul_mem' c {p} hp := ((hp.const_smul c).congr_ae
    (OrliczSpace.coeFn_smul c p.1).symm).congr_ae_deriv (OrliczSpace.coeFn_smul c p.2).symm

/-- **Bundled 1D Orlicz–Sobolev space `W1PhiInterval E Φ a b`** on `(a, b)` (without `Δ₂`). -/
abbrev W1PhiInterval := w1PhiIntervalSubmodule E Φ a b

variable {E Φ a b}

/-- Membership characterization in `w1PhiIntervalSubmodule E Φ a b`. -/
@[simp, grind =]
theorem mem_w1PhiIntervalSubmodule_iff
    (p : OrliczSpace E Φ (volume.restrict (Ioo a b)) ×
      OrliczSpace E Φ (volume.restrict (Ioo a b))) :
    p ∈ w1PhiIntervalSubmodule E Φ a b ↔
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ p.1 p.2 1 := Iff.rfl

/-- `w1PhiIntervalSubmodule E Φ a b` is closed in `OrliczSpace × OrliczSpace` without `Δ₂`. -/
theorem isClosed_w1PhiIntervalSubmodule :
    IsClosed (w1PhiIntervalSubmodule E Φ a b :
      Set (OrliczSpace E Φ (volume.restrict (Ioo a b)) ×
        OrliczSpace E Φ (volume.restrict (Ioo a b)))) := by
  refine isSeqClosed_iff_isClosed.1 fun p p₀ hp hlim ↦ ?_
  rw [SetLike.mem_coe, mem_w1PhiIntervalSubmodule_iff]
  have hvol : (volume.restrict (Ioo a b)) (Ioo a b) ≠ ∞ := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_self]; exact measure_Ioo_lt_top.ne
  let L₁ := OrliczSpace.toL1RestrictCLM (F := E) (Ψ := Φ) (μ := volume.restrict (Ioo a b))
    measurableSet_Ioo hvol
  have hL1 : ∀ {u : ℕ → OrliczSpace E Φ (volume.restrict (Ioo a b))}
      {u₀ : OrliczSpace E Φ (volume.restrict (Ioo a b))}, Tendsto u atTop (𝓝 u₀) →
      Tendsto (fun n ↦ ∫⁻ x in Ioo a b, ‖u n x - u₀ x‖ₑ ∂volume) atTop (𝓝 0) :=
    fun {u u₀} hu ↦ by
      have hL : Tendsto (fun n ↦ ‖L₁ (u n) - L₁ u₀‖ₑ) atTop (𝓝 0) := by
        simpa [tendsto_iff_eNorm_sub_tendsto_zero] using
          tendsto_iff_eNorm_sub_tendsto_zero.1 ((L₁.continuous.tendsto u₀).comp hu)
      refine hL.congr fun n ↦ ?_
      rw [← map_sub, Lp.eNorm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
        lintegral_congr_ae
          ((OrliczSpace.coeFn_toL1RestrictCLM measurableSet_Ioo hvol (u n - u₀)).mono
            fun x hx ↦ congrArg eNorm hx),
        Measure.restrict_restrict measurableSet_Ioo, inter_self]
      exact lintegral_congr_ae ((OrliczSpace.coeFn_sub (u n) u₀).mono fun x hx ↦ congrArg eNorm hx)
  exact TauCeti.hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub
    (OrliczSpace.integrableOn_Ioo p₀.1).locallyIntegrableOn
    (OrliczSpace.integrableOn_Ioo p₀.2).locallyIntegrableOn
    (fun n ↦ (mem_w1PhiIntervalSubmodule_iff _).1 (hp n))
    (hL1 ((continuous_fst.tendsto p₀).comp hlim)) (hL1 ((continuous_snd.tendsto p₀).comp hlim))

/-- Unconditional completeness of `W1PhiInterval E Φ a b` (without `Δ₂`). -/
instance W1PhiInterval.instCompleteSpace : CompleteSpace (W1PhiInterval E Φ a b) :=
  (isClosed_w1PhiIntervalSubmodule (E := E) (Φ := Φ) (a := a) (b := b)).completeSpace_coe

namespace W1PhiInterval

/-- Function component in `OrliczSpace E Φ (volume.restrict (Ioo a b))` of `w`. -/
def value (w : W1PhiInterval E Φ a b) : OrliczSpace E Φ (volume.restrict (Ioo a b)) := w.val.1

/-- Weak derivative component in `OrliczSpace E Φ (volume.restrict (Ioo a b))` of `w`. -/
def deriv (w : W1PhiInterval E Φ a b) : OrliczSpace E Φ (volume.restrict (Ioo a b)) := w.val.2

/-- Continuous linear projection onto the function component of `W1PhiInterval`. -/
def valueCLM : W1PhiInterval E Φ a b →L[ℝ] OrliczSpace E Φ (volume.restrict (Ioo a b)) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (w1PhiIntervalSubmodule E Φ a b).subtypeL

/-- Continuous linear projection onto the weak derivative component of `W1PhiInterval`. -/
def derivCLM : W1PhiInterval E Φ a b →L[ℝ] OrliczSpace E Φ (volume.restrict (Ioo a b)) :=
  (ContinuousLinearMap.snd ℝ _ _).comp (w1PhiIntervalSubmodule E Φ a b).subtypeL

@[simp] theorem valueCLM_apply (w : W1PhiInterval E Φ a b) : valueCLM w = value w := rfl

@[simp] theorem derivCLM_apply (w : W1PhiInterval E Φ a b) : derivCLM w = deriv w := rfl

theorem value_def (w : W1PhiInterval E Φ a b) : value w = w.val.1 := rfl

theorem deriv_def (w : W1PhiInterval E Φ a b) : deriv w = w.val.2 := rfl

@[simp] theorem value_zero : value (0 : W1PhiInterval E Φ a b) = 0 := rfl

@[simp] theorem deriv_zero : deriv (0 : W1PhiInterval E Φ a b) = 0 := rfl

@[simp] theorem value_neg (w : W1PhiInterval E Φ a b) : value (-w) = -value w := rfl

@[simp] theorem deriv_neg (w : W1PhiInterval E Φ a b) : deriv (-w) = -deriv w := rfl

@[simp] theorem value_add (u v : W1PhiInterval E Φ a b) : value (u + v) = value u + value v := rfl

@[simp] theorem deriv_add (u v : W1PhiInterval E Φ a b) : deriv (u + v) = deriv u + deriv v := rfl

@[simp] theorem value_sub (u v : W1PhiInterval E Φ a b) : value (u - v) = value u - value v := rfl

@[simp] theorem deriv_sub (u v : W1PhiInterval E Φ a b) : deriv (u - v) = deriv u - deriv v := rfl

@[simp] theorem value_smul (c : ℝ) (w : W1PhiInterval E Φ a b) :
    value (c • w) = c • value w := rfl

@[simp] theorem deriv_smul (c : ℝ) (w : W1PhiInterval E Φ a b) :
    deriv (c • w) = c • deriv w := rfl

@[ext] theorem ext {u v : W1PhiInterval E Φ a b} (hv : value u = value v)
    (hd : deriv u = deriv v) : u = v := Subtype.ext (Prod.ext hv hd)

/-- Constructor for `W1PhiInterval E Φ a b` from an `OrliczSpace` pair with weak derivative. -/
def mk (u u' : OrliczSpace E Φ (volume.restrict (Ioo a b)))
    (h : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u u' 1) :
    W1PhiInterval E Φ a b :=
  ⟨(u, u'), (mem_w1PhiIntervalSubmodule_iff _).2 h⟩

@[simp] theorem value_mk (u u' : OrliczSpace E Φ (volume.restrict (Ioo a b)))
    (h : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u u' 1) :
    value (mk u u' h) = u := rfl

@[simp] theorem deriv_mk (u u' : OrliczSpace E Φ (volume.restrict (Ioo a b)))
    (h : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u u' 1) :
    deriv (mk u u' h) = u' := rfl

/-- Weak derivative relation between `value w` and `deriv w` on `(a, b)`. -/
theorem hasWeakLineDerivOn (w : W1PhiInterval E Φ a b) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (value w) (deriv w) 1 :=
  (mem_w1PhiIntervalSubmodule_iff _).1 w.property

/-- Product-max formula for the norm of `w : W1PhiInterval E Φ a b`. -/
theorem norm_eq_max_norm_value_norm_deriv (w : W1PhiInterval E Φ a b) :
    ‖w‖ = max ‖value w‖ ‖deriv w‖ := rfl

/-- The norm of `value w` is bounded by `‖w‖`. -/
theorem norm_value_le_norm (w : W1PhiInterval E Φ a b) : ‖value w‖ ≤ ‖w‖ := le_max_left _ _

/-- The norm of `deriv w` is bounded by `‖w‖`. -/
theorem norm_deriv_le_norm (w : W1PhiInterval E Φ a b) : ‖deriv w‖ ≤ ‖w‖ := le_max_right _ _

/-- Sum bound `‖w‖ ≤ ‖value w‖ + ‖deriv w‖`. -/
theorem norm_le_norm_value_add_norm_deriv (w : W1PhiInterval E Φ a b) :
    ‖w‖ ≤ ‖value w‖ + ‖deriv w‖ :=
  max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

/-- Integrability of `value w` on `(a, b)`. -/
theorem integrableOn_value (w : W1PhiInterval E Φ a b) : IntegrableOn (value w) (Ioo a b) volume :=
  OrliczSpace.integrableOn_Ioo (value w)

/-- Integrability of `deriv w` on `(a, b)`. -/
theorem integrableOn_deriv (w : W1PhiInterval E Φ a b) : IntegrableOn (deriv w) (Ioo a b) volume :=
  OrliczSpace.integrableOn_Ioo (deriv w)

/-- Existence of a continuous representative on `[a, b]` agreeing a.e. with `value w` on
`(a, b)`. -/
theorem exists_continuousOn_ae_eq (w : W1PhiInterval E Φ a b) :
    ∃ v : ℝ → E, ContinuousOn v (Icc a b) ∧ value w =ᵐ[volume.restrict (Ioo a b)] v :=
  (hasWeakLineDerivOn w).exists_continuousOn_ae_eq (integrableOn_deriv w)

/-- Canonical continuous representative on `Icc a b` of `w : W1PhiInterval E Φ a b`. -/
def continuousRep (w : W1PhiInterval E Φ a b) : ℝ → E :=
  Classical.choose (exists_continuousOn_ae_eq w)

/-- Continuity of `continuousRep w` on `[a, b]`. -/
theorem continuousOn_continuousRep (w : W1PhiInterval E Φ a b) :
    ContinuousOn (continuousRep w) (Icc a b) :=
  (Classical.choose_spec (exists_continuousOn_ae_eq w)).1

/-- Almost everywhere agreement of `value w` and `continuousRep w` on `(a, b)`. -/
theorem continuousRep_ae_eq (w : W1PhiInterval E Φ a b) :
    value w =ᵐ[volume.restrict (Ioo a b)] continuousRep w :=
  (Classical.choose_spec (exists_continuousOn_ae_eq w)).2

/-- Fundamental theorem of calculus for `continuousRep w` on `[a, b]`. -/
theorem integral_deriv_eq_sub (w : W1PhiInterval E Φ a b) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) : ∫ r in s..t, deriv w r = continuousRep w t - continuousRep w s :=
  (hasWeakLineDerivOn w).integral_eq_sub (integrableOn_deriv w) (continuousOn_continuousRep w)
    (continuousRep_ae_eq w) hs ht

/-- Absolute continuity of `continuousRep w` on `[a, b]` when `a ≤ b`. -/
theorem absolutelyContinuousOnInterval (w : W1PhiInterval E Φ a b) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (continuousRep w) a b :=
  (hasWeakLineDerivOn w).absolutelyContinuousOnInterval (integrableOn_deriv w)
    (continuousOn_continuousRep w) (continuousRep_ae_eq w) hab

/-- Almost everywhere differentiability of `continuousRep w` with derivative `deriv w`. -/
theorem ae_hasDerivAt (w : W1PhiInterval E Φ a b) (hab : a ≤ b) :
    ∀ᵐ t, t ∈ uIoc a b → HasDerivAt (continuousRep w) (deriv w t) t :=
  (hasWeakLineDerivOn w).ae_hasDerivAt ((continuousOn_continuousRep w).mono Ioo_subset_Icc_self)
    (continuousRep_ae_eq w) hab

/-- **Explicit modulus of continuity on `Icc a b`** for `continuousRep w`. -/
theorem norm_continuousRep_sub_le (w : W1PhiInterval E Φ a b) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) :
    ‖continuousRep w t - continuousRep w s‖ ≤ orliczIntervalModulus Φ |t - s| * ‖deriv w‖ := by
  rw [← integral_deriv_eq_sub w hs ht]; exact OrliczSpace.norm_intervalIntegral_le (deriv w) hs ht

/-- **`W^{1,1}` pointwise sup-norm bound** for `continuousRep w` when `a < b`. -/
theorem norm_continuousRep_le (w : W1PhiInterval E Φ a b) (hab : a < b) {t : ℝ}
    (ht : t ∈ Icc a b) :
    ‖continuousRep w t‖ ≤ (⨍ s in Ioo a b, ‖value w s‖) + ∫ s in Ioo a b, ‖deriv w s‖ :=
  (hasWeakLineDerivOn w).norm_le_setAverage_add_integral hab (integrableOn_deriv w)
    (continuousOn_continuousRep w) (continuousRep_ae_eq w) ht

/-- **Explicit Orlicz sup-norm bound** for `continuousRep w` when `a < b`. -/
theorem norm_continuousRep_le_orlicz (w : W1PhiInterval E Φ a b) (hab : a < b) {t : ℝ}
    (ht : t ∈ Icc a b) :
    ‖continuousRep w t‖ ≤
      ((b - a)⁻¹ * ‖value w‖ + ‖deriv w‖) * orliczIntervalModulus Φ (b - a) := by
  have h1 := norm_continuousRep_le w hab ht
  have hlen : volume.real (Ioo a b) = b - a := by simp [Measure.real, hab.le]
  have havg : ⨍ s in Ioo a b, ‖value w s‖ = (b - a)⁻¹ * ∫ s in Ioo a b, ‖value w s‖ := by
    rw [setAverage_eq, hlen, smul_eq_mul]
  have hv := OrliczSpace.setIntegral_norm_Ioo_le (value w) le_rfl le_rfl
  have hd := OrliczSpace.setIntegral_norm_Ioo_le (deriv w) le_rfl le_rfl
  have hpos : 0 ≤ (b - a)⁻¹ := inv_nonneg.2 (sub_pos.2 hab).le
  rw [havg] at h1; nlinarith

end W1PhiInterval

end W1PhiIntervalSpace

section LocalOrliczSobolevInterval

/-- **Local Orlicz–Sobolev predicate on `ℝ`**: `u` has weak derivative `u'` on `ℝ` and both
`u` and `u'` belong to `MemOrlicz (toYoungFunction Φ) · (volume.restrict (Ioo a b))` on every
bounded open interval `(a, b)` (without `Δ₂`). -/
def MemW1PhiLoc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u u' : ℝ → E) (Φ : ℝ → ℝ) : Prop :=
  TauCeti.HasWeakLineDerivOn volume ⊤ u u' 1 ∧
    ∀ a b : ℝ, a < b →
      MemOrlicz (toYoungFunction Φ) u (volume.restrict (Ioo a b)) ∧
        MemOrlicz (toYoungFunction Φ) u' (volume.restrict (Ioo a b))

@[simp, grind =]
theorem memW1PhiLoc_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u u' : ℝ → E} {Φ : ℝ → ℝ} :
    MemW1PhiLoc u u' Φ ↔
      TauCeti.HasWeakLineDerivOn volume ⊤ u u' 1 ∧
        ∀ a b : ℝ, a < b →
          MemOrlicz (toYoungFunction Φ) u (volume.restrict (Ioo a b)) ∧
            MemOrlicz (toYoungFunction Φ) u' (volume.restrict (Ioo a b)) := Iff.rfl

section BasicAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u u' : ℝ → E} {Φ : ℝ → ℝ}

/-- Global weak derivative component of `MemW1PhiLoc u u' Φ`. -/
theorem MemW1PhiLoc.hasWeakLineDerivOn_top (h : MemW1PhiLoc u u' Φ) :
    TauCeti.HasWeakLineDerivOn volume ⊤ u u' 1 := h.1

/-- Weak derivative restriction of `MemW1PhiLoc u u' Φ` to any bounded open interval `(a, b)`. -/
theorem MemW1PhiLoc.hasWeakLineDerivOn_Ioo (h : MemW1PhiLoc u u' Φ) (a b : ℝ) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u u' 1 := h.1.mono le_top

/-- Local Orlicz integrability of `u` on `(a, b)` (for arbitrary `a, b : ℝ`). -/
theorem MemW1PhiLoc.memOrlicz_Ioo_left (h : MemW1PhiLoc u u' Φ) (a b : ℝ) :
    MemOrlicz (toYoungFunction Φ) u (volume.restrict (Ioo a b)) := by
  rcases lt_or_ge a b with hab | hba
  · exact (h.2 a b hab).1
  · simp [Ioo_eq_empty_of_le hba]

/-- Local Orlicz integrability of `u'` on `(a, b)` (for arbitrary `a, b : ℝ`). -/
theorem MemW1PhiLoc.memOrlicz_Ioo_right (h : MemW1PhiLoc u u' Φ) (a b : ℝ) :
    MemOrlicz (toYoungFunction Φ) u' (volume.restrict (Ioo a b)) := by
  rcases lt_or_ge a b with hab | hba
  · exact (h.2 a b hab).2
  · simp [Ioo_eq_empty_of_le hba]

/-- Interval-by-interval characterization of `MemW1PhiLoc u u' Φ`. -/
theorem memW1PhiLoc_iff_forall_Ioo [CompleteSpace E] :
    MemW1PhiLoc u u' Φ ↔
      ∀ a b : ℝ, a < b →
        TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u u' 1 ∧
          MemOrlicz (toYoungFunction Φ) u (volume.restrict (Ioo a b)) ∧
          MemOrlicz (toYoungFunction Φ) u' (volume.restrict (Ioo a b)) := by
  refine ⟨fun h a b hab ↦ ⟨h.hasWeakLineDerivOn_Ioo a b, (h.2 a b hab).1, (h.2 a b hab).2⟩,
    fun h ↦ ⟨?_, fun a b hab ↦ ⟨(h a b hab).2.1, (h a b hab).2.2⟩⟩⟩
  let V : ℕ → Opens ℝ := fun n ↦ ⟨Ioo (-(n + 1 : ℝ)) (n + 1), isOpen_Ioo⟩
  have htop : (⊤ : Opens ℝ) = ⨆ n, V n := by
    apply SetLike.coe_injective; rw [Opens.coe_top, Opens.coe_iSup]; ext x
    simp only [mem_univ, mem_iUnion, true_iff]
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    have hx := abs_lt.1 (hn.trans (lt_add_one _))
    exact ⟨n, by change -(n + 1 : ℝ) < x ∧ x < n + 1; constructor <;> linarith⟩
  rw [htop, TauCeti.hasWeakLineDerivOn_iSup_iff]
  exact fun n ↦ (h (-(n + 1 : ℝ)) (n + 1) (by linarith [n.cast_nonneg (α := ℝ)])).1

/-- Local `L¹` integrability of `u` on `(a, b)`. -/
theorem MemW1PhiLoc.integrableOn_Ioo (h : MemW1PhiLoc u u' Φ) (a b : ℝ) :
    IntegrableOn u (Ioo a b) volume :=
  (h.1.locallyIntegrableOn.integrableOn_compact_subset (fun _ _ ↦ trivial) isCompact_Icc).mono_set
    Ioo_subset_Icc_self

/-- Local `L¹` integrability of `u'` on `(a, b)`. -/
theorem MemW1PhiLoc.integrableOn_deriv_Ioo (h : MemW1PhiLoc u u' Φ) (a b : ℝ) :
    IntegrableOn u' (Ioo a b) volume :=
  (h.1.locallyIntegrableOn_deriv.integrableOn_compact_subset
    (fun _ _ ↦ trivial) isCompact_Icc).mono_set Ioo_subset_Icc_self

/-- Interval integrability of `u` on any compact interval `a..b`. -/
theorem MemW1PhiLoc.intervalIntegrable (h : MemW1PhiLoc u u' Φ) (a b : ℝ) :
    IntervalIntegrable u volume a b :=
  (h.1.locallyIntegrableOn.integrableOn_compact_subset
    (fun _ _ ↦ trivial) isCompact_uIcc).intervalIntegrable

/-- Interval integrability of `u'` on any compact interval `a..b`. -/
theorem MemW1PhiLoc.intervalIntegrable_deriv (h : MemW1PhiLoc u u' Φ) (a b : ℝ) :
    IntervalIntegrable u' volume a b :=
  (h.1.locallyIntegrableOn_deriv.integrableOn_compact_subset (fun _ _ ↦ trivial)
    isCompact_uIcc).intervalIntegrable

/-- Fundamental theorem of calculus for a continuous `MemW1PhiLoc` curve on `ℝ`. -/
theorem MemW1PhiLoc.integral_eq_sub (h : MemW1PhiLoc u u' Φ) (hu : Continuous u) (s t : ℝ) :
    ∫ r in s..t, u' r = u t - u s :=
  (h.hasWeakLineDerivOn_Ioo (min s t - 1) (max s t + 1)).integral_eq_sub
    (h.integrableOn_deriv_Ioo _ _) hu.continuousOn EventuallyEq.rfl
    ⟨by linarith [min_le_left s t], by linarith [le_max_left s t]⟩
    ⟨by linarith [min_le_right s t], by linarith [le_max_right s t]⟩

/-- Every continuous `MemW1PhiLoc` curve is absolutely continuous on every compact interval. -/
theorem MemW1PhiLoc.absolutelyContinuousOnInterval (h : MemW1PhiLoc u u' Φ) (hu : Continuous u)
    {a b : ℝ} (hab : a ≤ b) : AbsolutelyContinuousOnInterval u a b :=
  (h.hasWeakLineDerivOn_Ioo a b).absolutelyContinuousOnInterval (h.integrableOn_deriv_Ioo a b)
    hu.continuousOn EventuallyEq.rfl hab

/-- Every continuous `MemW1PhiLoc` curve is differentiable a.e. with derivative `u'`. -/
theorem MemW1PhiLoc.ae_hasDerivAt (h : MemW1PhiLoc u u' Φ) (hu : Continuous u) :
    ∀ᵐ t, HasDerivAt u (u' t) t := by
  have hn : ∀ n : ℕ, ∀ᵐ t, t ∈ uIoc (-(n + 1 : ℝ)) (n + 1) → HasDerivAt u (u' t) t := fun n ↦
    (h.hasWeakLineDerivOn_Ioo (-(n + 1 : ℝ)) (n + 1)).ae_hasDerivAt hu.continuousOn
      EventuallyEq.rfl (by linarith [n.cast_nonneg (α := ℝ)])
  filter_upwards [ae_all_iff.2 hn] with t ht
  obtain ⟨n, hn'⟩ := exists_nat_gt |t|
  have ht_abs := abs_lt.1 hn'
  exact ht n (by
    rw [uIoc_of_le (by linarith [n.cast_nonneg (α := ℝ)])]
    exact ⟨by linarith, by linarith⟩)

/-- **Explicit continuity modulus bound for a continuous `MemW1PhiLoc` curve** on `[a, b]`. -/
theorem MemW1PhiLoc.norm_sub_le [Fact (IsNFunction Φ)] (h : MemW1PhiLoc u u' Φ)
    (hu : Continuous u) {a b s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖u t - u s‖ ≤
      orliczIntervalModulus Φ |t - s| * luxemburgNorm Φ u' (volume.restrict (Ioo a b)) := by
  rw [← h.integral_eq_sub hu s t]; exact (h.memOrlicz_Ioo_right a b).norm_intervalIntegral_le hs ht

/-- Congruence modulo a.e. equality for `MemW1PhiLoc`. -/
theorem MemW1PhiLoc.congr_ae {v v' : ℝ → E} (h : MemW1PhiLoc u u' Φ)
    (huv : u =ᵐ[volume] v) (huv' : u' =ᵐ[volume] v') : MemW1PhiLoc v v' Φ :=
  ⟨(h.1.congr_ae (ae_restrict_of_ae huv)).congr_ae_deriv (ae_restrict_of_ae huv'),
    fun a b _ ↦ ⟨(h.memOrlicz_Ioo_left a b).congr_ae (ae_restrict_of_ae huv),
      (h.memOrlicz_Ioo_right a b).congr_ae (ae_restrict_of_ae huv')⟩⟩

/-- Restriction of `MemW1PhiLoc u u' Φ` to a bundled `W1PhiInterval E Φ a b` element. -/
def MemW1PhiLoc.toW1PhiInterval [CompleteSpace E] [Fact (IsNFunction Φ)]
    (h : MemW1PhiLoc u u' Φ) (a b : ℝ) : W1PhiInterval E Φ a b :=
  W1PhiInterval.mk ((h.memOrlicz_Ioo_left a b).toOrliczSpace u)
    ((h.memOrlicz_Ioo_right a b).toOrliczSpace u')
    (((h.hasWeakLineDerivOn_Ioo a b).congr_ae
      (OrliczSpace.coeFn_toOrliczSpace (h.memOrlicz_Ioo_left a b)).symm).congr_ae_deriv
      (OrliczSpace.coeFn_toOrliczSpace (h.memOrlicz_Ioo_right a b)).symm)

/-- Almost everywhere agreement between `value (h.toW1PhiInterval a b)` and `u` on `(a, b)`. -/
theorem MemW1PhiLoc.value_toW1PhiInterval_ae [CompleteSpace E] [Fact (IsNFunction Φ)]
    (h : MemW1PhiLoc u u' Φ) (a b : ℝ) :
    ⇑(W1PhiInterval.value (h.toW1PhiInterval a b)) =ᵐ[volume.restrict (Ioo a b)] u :=
  OrliczSpace.coeFn_toOrliczSpace (h.memOrlicz_Ioo_left a b)

/-- Almost everywhere agreement between `deriv (h.toW1PhiInterval a b)` and `u'` on `(a, b)`. -/
theorem MemW1PhiLoc.deriv_toW1PhiInterval_ae [CompleteSpace E] [Fact (IsNFunction Φ)]
    (h : MemW1PhiLoc u u' Φ) (a b : ℝ) :
    ⇑(W1PhiInterval.deriv (h.toW1PhiInterval a b)) =ᵐ[volume.restrict (Ioo a b)] u' :=
  OrliczSpace.coeFn_toOrliczSpace (h.memOrlicz_Ioo_right a b)

end BasicAPI

section Operations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : ℝ → ℝ}

omit [NormedSpace ℝ E] in
/-- Constant functions belong to `MemOrlicz (toYoungFunction Φ) · (volume.restrict (Ioo a b))`. -/
theorem memOrlicz_const_Ioo (hΦ : IsNFunction Φ) (c : E) (a b : ℝ) :
    MemOrlicz (toYoungFunction Φ) (fun _ : ℝ ↦ c) (volume.restrict (Ioo a b)) := by
  refine memOrlicz_of_orliczModular_le hΦ aestronglyMeasurable_const
    (C := Φ ‖c‖ * (volume (Ioo a b)).toReal) ?_
  rw [orliczModular_def, lintegral_const, Measure.restrict_apply_univ, toYoungFunction_apply,
    coe_nnNorm, ENNReal.ofReal_mul (hΦ.nonneg ‖c‖), ENNReal.ofReal_toReal measure_Ioo_lt_top.ne]

omit [NormedSpace ℝ E] in
private lemma memOrlicz_comp_of_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {φ : α → β}
    (hφ : MeasurePreserving φ μ ν) {Ψ : ℝ≥0 → ℝ≥0∞} (hΨ : Measurable Ψ) {f : β → E}
    (hf : MemOrlicz Ψ f ν) : MemOrlicz Ψ (f ∘ φ) μ := by
  refine memOrlicz_iff.2
    ⟨hf.aestronglyMeasurable.comp_quasiMeasurePreserving hφ.quasiMeasurePreserving, ?_⟩
  have heq : ∀ c : ℝ≥0, ∫⁻ x, Ψ (‖(f ∘ φ) x‖₊ / c) ∂μ = ∫⁻ y, Ψ (‖f y‖₊ / c) ∂ν := fun c ↦
    hφ.lintegral_comp'
      (hΨ.comp_aemeasurable ((hf.aestronglyMeasurable.nnNorm.aemeasurable).div_const c))
  rw [eLuxemburgNorm_def]; simp_rw [heq]; rw [← eLuxemburgNorm_def]; exact hf.eLuxemburgNorm_lt_top

/-- Zero curve belongs to `MemW1PhiLoc`. -/
theorem MemW1PhiLoc.zero [CompleteSpace E] (hΦ : IsNFunction Φ) : MemW1PhiLoc (0 : ℝ → E) 0 Φ :=
  ⟨TauCeti.hasWeakLineDerivOn_zero, fun a b _ ↦ ⟨memOrlicz_const_Ioo hΦ 0 a b,
    memOrlicz_const_Ioo hΦ 0 a b⟩⟩

/-- Constant curves belong to `MemW1PhiLoc`. -/
theorem MemW1PhiLoc.const [CompleteSpace E] (hΦ : IsNFunction Φ) (c : E) :
    MemW1PhiLoc (fun _ ↦ c) 0 Φ :=
  ⟨TauCeti.hasWeakLineDerivOn_const c, fun a b _ ↦ ⟨memOrlicz_const_Ioo hΦ c a b,
    memOrlicz_const_Ioo hΦ 0 a b⟩⟩

/-- Sum closure for `MemW1PhiLoc`. -/
theorem MemW1PhiLoc.add (hΦ : IsNFunction Φ) {u₁ u₁' u₂ u₂' : ℝ → E}
    (h₁ : MemW1PhiLoc u₁ u₁' Φ) (h₂ : MemW1PhiLoc u₂ u₂' Φ) :
    MemW1PhiLoc (u₁ + u₂) (u₁' + u₂') Φ :=
  ⟨h₁.1.add h₂.1, fun a b hab ↦ ⟨(h₁.2 a b hab).1.add hΦ.isYoungFunction (h₂.2 a b hab).1,
    (h₁.2 a b hab).2.add hΦ.isYoungFunction (h₂.2 a b hab).2⟩⟩

/-- Negation closure for `MemW1PhiLoc`. -/
theorem MemW1PhiLoc.neg {u u' : ℝ → E} (h : MemW1PhiLoc u u' Φ) : MemW1PhiLoc (-u) (-u') Φ :=
  ⟨h.1.neg, fun a b hab ↦ ⟨(h.2 a b hab).1.neg, (h.2 a b hab).2.neg⟩⟩

/-- Difference closure for `MemW1PhiLoc`. -/
theorem MemW1PhiLoc.sub (hΦ : IsNFunction Φ) {u₁ u₁' u₂ u₂' : ℝ → E}
    (h₁ : MemW1PhiLoc u₁ u₁' Φ) (h₂ : MemW1PhiLoc u₂ u₂' Φ) :
    MemW1PhiLoc (u₁ - u₂) (u₁' - u₂') Φ :=
  ⟨h₁.1.sub h₂.1, fun a b hab ↦ ⟨(h₁.2 a b hab).1.sub hΦ.isYoungFunction (h₂.2 a b hab).1,
    (h₁.2 a b hab).2.sub hΦ.isYoungFunction (h₂.2 a b hab).2⟩⟩

/-- Scalar multiplication closure for `MemW1PhiLoc`. -/
theorem MemW1PhiLoc.smul (hΦ : IsNFunction Φ) (c : ℝ) {u u' : ℝ → E}
    (h : MemW1PhiLoc u u' Φ) : MemW1PhiLoc (c • u) (c • u') Φ :=
  ⟨h.1.const_smul c, fun a b hab ↦ ⟨(h.2 a b hab).1.const_smul hΦ.isYoungFunction c,
    (h.2 a b hab).2.const_smul hΦ.isYoungFunction c⟩⟩

/-- Time translation preserves `MemW1PhiLoc`. -/
theorem MemW1PhiLoc.translate (hΦ : IsNFunction Φ) {u u' : ℝ → E}
    (h : MemW1PhiLoc u u' Φ) (τ : ℝ) : MemW1PhiLoc (fun t ↦ u (t + τ)) (fun t ↦ u' (t + τ)) Φ := by
  refine ⟨h.1.comp_add_right (V := ⊤) (fun _ _ ↦ trivial), fun a b hab ↦ ?_⟩
  have hpre : (· + τ) ⁻¹' Ioo (a + τ) (b + τ) = Ioo a b := by ext t; simp [mem_Ioo]
  have hmp : MeasurePreserving (· + τ) (volume.restrict (Ioo a b))
      (volume.restrict (Ioo (a + τ) (b + τ))) := by
    have h0 := (measurePreserving_add_right (volume : Measure ℝ) τ).restrict_preimage
      (s := Ioo (a + τ) (b + τ)) measurableSet_Ioo
    rwa [hpre] at h0
  exact ⟨memOrlicz_comp_of_measurePreserving hmp hΦ.isYoungFunction.measurable
      (h.2 (a + τ) (b + τ) (by linarith)).1,
    memOrlicz_comp_of_measurePreserving hmp hΦ.isYoungFunction.measurable
      (h.2 (a + τ) (b + τ) (by linarith)).2⟩

/-- Time reflection `t ↦ u (-t)` preserves `MemW1PhiLoc` with weak derivative `t ↦ -u' (-t)`. -/
theorem MemW1PhiLoc.neg_comp (hΦ : IsNFunction Φ) {u u' : ℝ → E} (h : MemW1PhiLoc u u' Φ) :
    MemW1PhiLoc (fun t ↦ u (-t)) (fun t ↦ -u' (-t)) Φ := by
  have := h.1.completeSpace
  have hmp : ∀ a b : ℝ, MeasurePreserving (fun t : ℝ ↦ -t) (volume.restrict (Ioo a b))
      (volume.restrict (Ioo (-b) (-a))) := fun a b ↦ by
    have hpre : (fun t : ℝ ↦ -t) ⁻¹' Ioo (-b) (-a) = Ioo a b := by
      ext t; simp only [mem_preimage, mem_Ioo]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have h0 := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
      (s := Ioo (-b) (-a)) measurableSet_Ioo
    rwa [hpre] at h0
  refine (memW1PhiLoc_iff_forall_Ioo).2 fun a b hab ↦ ?_
  refine ⟨?_,
    memOrlicz_comp_of_measurePreserving (hmp a b) hΦ.isYoungFunction.measurable
      (h.memOrlicz_Ioo_left (-b) (-a)),
    (memOrlicz_comp_of_measurePreserving (hmp a b) hΦ.isYoungFunction.measurable
      (h.memOrlicz_Ioo_right (-b) (-a))).neg⟩
  obtain ⟨c, hc⟩ := h.1.exists_ae_eq_add_intervalIntegral_top 0
  have hint_neg : IntegrableOn (fun t ↦ -u' (-t)) (Ioo a b) volume :=
    (((hmp a b).integrable_comp_emb measurableEmbedding_neg).2
      (h.integrableOn_deriv_Ioo (-b) (-a))).neg
  rw [TauCeti.hasWeakLineDerivOn_Ioo_iff_exists_ae_eq_add_intervalIntegral
    hint_neg.locallyIntegrableOn (t₀ := (a + b) / 2) ⟨by linarith, by linarith⟩]
  refine ⟨c + ∫ s in (0 : ℝ)..-((a + b) / 2), u' s, ?_⟩
  filter_upwards [ae_restrict_of_ae
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp hc)]
    with t ht
  dsimp only [Function.comp_apply] at ht
  rw [ht, ← intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable_deriv 0 (-((a + b) / 2)))
    (h.intervalIntegrable_deriv (-((a + b) / 2)) (-t))]
  have hneg_int : ∫ s in -((a + b) / 2)..-t, u' s = ∫ s in (a + b) / 2..t, -u' (-s) := by
    rw [intervalIntegral.integral_neg, ← intervalIntegral.integral_symm,
      intervalIntegral.integral_comp_neg]
  rw [hneg_int, add_assoc]

/-- Constructor for `MemW1PhiLoc` from fundamental theorem of calculus and local Orlicz bounds. -/
theorem MemW1PhiLoc.of_integral_eq_sub [CompleteSpace E] (hΦ : IsNFunction Φ)
    {u u' : ℝ → E} (hftc : ∀ s t : ℝ, ∫ r in s..t, u' r = u t - u s)
    (hu_mem : ∀ a b : ℝ, a < b → MemOrlicz (toYoungFunction Φ) u (volume.restrict (Ioo a b)))
    (hu'_mem : ∀ a b : ℝ, a < b → MemOrlicz (toYoungFunction Φ) u' (volume.restrict (Ioo a b))) :
    MemW1PhiLoc u u' Φ := by
  have : Fact (IsNFunction Φ) := ⟨hΦ⟩
  refine (memW1PhiLoc_iff_forall_Ioo).2 fun a b hab ↦ ?_
  have hloc : LocallyIntegrableOn u' (Ioo a b) :=
    (hu'_mem a b hab).integrableOn_Ioo.locallyIntegrableOn
  refine ⟨(TauCeti.hasWeakLineDerivOn_Ioo_iff_exists_ae_eq_add_intervalIntegral hloc
      (t₀ := (a + b) / 2) ⟨by linarith, by linarith⟩).2 ⟨u ((a + b) / 2),
      Eventually.of_forall fun t ↦ by dsimp only; rw [hftc ((a + b) / 2) t, add_sub_cancel]⟩,
    hu_mem a b hab, hu'_mem a b hab⟩

/-- Constructor for `MemW1PhiLoc` from absolute continuity on compact intervals and a.e.
differentiability (in finite-dimensional target `E`). -/
theorem MemW1PhiLoc.of_absolutelyContinuousOnInterval [FiniteDimensional ℝ E] (hΦ : IsNFunction Φ)
    {u u' : ℝ → E} (hac : ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval u a b)
    (hderiv : ∀ᵐ t, HasDerivAt u (u' t) t)
    (hu_mem : ∀ a b : ℝ, a < b → MemOrlicz (toYoungFunction Φ) u (volume.restrict (Ioo a b)))
    (hu'_mem : ∀ a b : ℝ, a < b → MemOrlicz (toYoungFunction Φ) u' (volume.restrict (Ioo a b))) :
    MemW1PhiLoc u u' Φ := by
  refine MemW1PhiLoc.of_integral_eq_sub hΦ (fun s t ↦ ?_) hu_mem hu'_mem
  rcases le_total s t with hst | hts
  · exact (hac s t hst).integral_eq_sub_of_ae_hasDerivAt
      (by filter_upwards [hderiv] with r hr _; exact hr)
  · rw [intervalIntegral.integral_symm,
      (hac t s hts).integral_eq_sub_of_ae_hasDerivAt
        (by filter_upwards [hderiv] with r hr _; exact hr),
      neg_sub]

/-- **Piecewise gluing of `MemW1PhiLoc` curves**: two continuous `MemW1PhiLoc` curves matching at
`t₀` glue along `t₀` into a `MemW1PhiLoc` curve. -/
theorem MemW1PhiLoc.piecewise (hΦ : IsNFunction Φ) {u₁ u₁' u₂ u₂' : ℝ → E} {t₀ : ℝ}
    (hc₁ : Continuous u₁) (hc₂ : Continuous u₂)
    (hm₁ : MemW1PhiLoc u₁ u₁' Φ) (hm₂ : MemW1PhiLoc u₂ u₂' Φ) (heq : u₁ t₀ = u₂ t₀) :
    MemW1PhiLoc (fun t ↦ if t ≤ t₀ then u₁ t else u₂ t)
      (fun t ↦ if t ≤ t₀ then u₁' t else u₂' t) Φ := by
  have := hm₁.1.completeSpace
  let u : ℝ → E := fun t ↦ if t ≤ t₀ then u₁ t else u₂ t
  let u' : ℝ → E := fun t ↦ if t ≤ t₀ then u₁' t else u₂' t
  have hmem_piece : ∀ {f₁ f₂ : ℝ → E} {a b : ℝ},
      MemOrlicz (toYoungFunction Φ) f₁ (volume.restrict (Ioo a b)) →
      MemOrlicz (toYoungFunction Φ) f₂ (volume.restrict (Ioo a b)) →
      MemOrlicz (toYoungFunction Φ) (fun t ↦ if t ≤ t₀ then f₁ t else f₂ t)
        (volume.restrict (Ioo a b)) := fun {f₁ f₂ a b} hf₁ hf₂ ↦ by
    have hind₁ : MemOrlicz (toYoungFunction Φ)
        ((Iic t₀).indicator f₁) (volume.restrict (Ioo a b)) :=
      memOrlicz_iff.2 ⟨hf₁.aestronglyMeasurable.indicator measurableSet_Iic,
        (eLuxemburgNorm_mono_ae hΦ.isYoungFunction.monotone (Eventually.of_forall fun t ↦ by
          by_cases ht : t ∈ Iic t₀ <;> simp [ht])).trans_lt hf₁.eLuxemburgNorm_lt_top⟩
    have hind₂ : MemOrlicz (toYoungFunction Φ)
        ((Ioi t₀).indicator f₂) (volume.restrict (Ioo a b)) :=
      memOrlicz_iff.2 ⟨hf₂.aestronglyMeasurable.indicator measurableSet_Ioi,
        (eLuxemburgNorm_mono_ae hΦ.isYoungFunction.monotone (Eventually.of_forall fun t ↦ by
          by_cases ht : t ∈ Ioi t₀ <;> simp [ht])).trans_lt hf₂.eLuxemburgNorm_lt_top⟩
    refine (hind₁.add hΦ.isYoungFunction hind₂).congr_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ≤ t₀ <;> simp [ht, mem_Iic, mem_Ioi, not_lt.2, lt_of_not_ge]
  have hu'_int : ∀ s t : ℝ, IntervalIntegrable u' volume s t := fun s t ↦ by
    let p := min s t; let q := max s t
    have h1 : IntegrableOn ((Iic t₀).indicator u₁') (Ioo p q) volume :=
      (hm₁.integrableOn_deriv_Ioo p q).indicator (measurableSet_Iic (a := t₀))
    have h2 : IntegrableOn ((Ioi t₀).indicator u₂') (Ioo p q) volume :=
      (hm₂.integrableOn_deriv_Ioo p q).indicator (measurableSet_Ioi (a := t₀))
    have hIoo : IntegrableOn u' (Ioo p q) volume := (h1.add h2).congr_fun (fun r _ ↦ by
      by_cases hr : r ≤ t₀
      · simp [u', hr, mem_Iic, mem_Ioi, not_lt.2 hr]
      · simp [u', hr, mem_Iic, mem_Ioi, lt_of_not_ge hr]) measurableSet_Ioo
    have hint_pq := (intervalIntegrable_iff_integrableOn_Ioo_of_le min_le_max).2 hIoo
    rcases le_total s t with hst | hts
    · simpa [p, q, min_eq_left hst, max_eq_right hst] using hint_pq
    · simpa [p, q, min_eq_right hts, max_eq_left hts] using hint_pq.symm
  have hbase : ∀ s : ℝ, ∫ r in t₀..s, u' r = u s - u t₀ := fun s ↦ by
    rcases le_or_gt s t₀ with hs | hs
    · have heq_int : ∫ r in s..t₀, u' r = ∫ r in s..t₀, u₁' r :=
        intervalIntegral.integral_congr fun r hr ↦ by rw [uIcc_of_le hs] at hr; simp [u', hr.2]
      rw [intervalIntegral.integral_symm, heq_int, hm₁.integral_eq_sub hc₁ s t₀]; simp [u, hs]
    · have heq_int : ∫ r in t₀..s, u' r = ∫ r in t₀..s, u₂' r :=
        intervalIntegral.integral_congr_ae (by
          filter_upwards [Measure.ae_ne volume t₀] with r _ hr
          rw [uIoc_of_le hs.le] at hr; simp [u', not_le.2 hr.1])
      rw [heq_int, hm₂.integral_eq_sub hc₂ t₀ s]; simp [u, not_le.2 hs, heq]
  exact MemW1PhiLoc.of_integral_eq_sub hΦ (fun s t ↦ by
    rw [← intervalIntegral.integral_interval_sub_left (hu'_int t₀ t) (hu'_int t₀ s),
      hbase t, hbase s]; abel)
    (fun a b _ ↦ hmem_piece (hm₁.memOrlicz_Ioo_left a b) (hm₂.memOrlicz_Ioo_left a b))
    (fun a b _ ↦ hmem_piece (hm₁.memOrlicz_Ioo_right a b) (hm₂.memOrlicz_Ioo_right a b))

/-- **Left clamping of a `MemW1PhiLoc` curve**: replace `u` on `(-∞, t₀]` by `u t₀`. -/
theorem MemW1PhiLoc.clampLeft (hΦ : IsNFunction Φ) {u u' : ℝ → E}
    (hc : Continuous u) (hm : MemW1PhiLoc u u' Φ) (t₀ : ℝ) :
    MemW1PhiLoc (fun t ↦ if t ≤ t₀ then u t₀ else u t) (fun t ↦ if t ≤ t₀ then 0 else u' t) Φ :=
  have := hm.1.completeSpace
  (MemW1PhiLoc.const hΦ (u t₀)).piecewise hΦ continuous_const hc hm rfl

/-- **Right clamping of a `MemW1PhiLoc` curve**: replace `u` on `[t₀, +∞)` by `u t₀`. -/
theorem MemW1PhiLoc.clampRight (hΦ : IsNFunction Φ) {u u' : ℝ → E}
    (hc : Continuous u) (hm : MemW1PhiLoc u u' Φ) (t₀ : ℝ) :
    MemW1PhiLoc (fun t ↦ if t ≤ t₀ then u t else u t₀) (fun t ↦ if t ≤ t₀ then u' t else 0) Φ :=
  have := hm.1.completeSpace
  hm.piecewise hΦ hc continuous_const (MemW1PhiLoc.const hΦ (u t₀)) rfl

end Operations

end LocalOrliczSobolevInterval

end MeasureTheory
