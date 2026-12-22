module

public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction

import PaperLib.Analysis.MetricMeasure.MaximalFunction
import TauCeti.MeasureTheory.Integral.Average

/-!
# Muckenhoupt $A_1$ and $A_p$ Characteristics, Algebra, Duality, and Monotonicity

This module defines the Muckenhoupt $A_1$ and $A_p$ ($1 < p < \infty$) characteristics and weight
classes on pseudometric measure spaces and establishes positive scalar invariance, unit lower
bounds, conjugate-exponent weight duality, nested exponent monotonicity $A_p \subseteq A_q$, and
the quantitative inclusion $A_1 \subseteq A_p$.

## Main declarations

* `MeasureTheory.IsMuckenhouptOneWith`, `MeasureTheory.IsMuckenhouptOne`,
  `MeasureTheory.muckenhouptOneConst`, `MeasureTheory.muckenhouptConst`,
  `MeasureTheory.IsMuckenhouptWeight`: Muckenhoupt $A_1$ and $A_p$ characteristics and weights.
* `MeasureTheory.ae_uncenteredMaximalFunction_le_muckenhouptOneConst_mul`,
  `MeasureTheory.muckenhouptOneConst_le_iff`,
  `MeasureTheory.isMuckenhouptOne_iff_muckenhouptOneConst_lt_top`,
  `MeasureTheory.muckenhouptOneConst_lt_top_iff`,
  `MeasureTheory.mul_rpow_setLAverage_le_muckenhouptConst`, `MeasureTheory.muckenhouptConst_le_iff`,
  `MeasureTheory.muckenhouptConst_congr_ae`, `MeasureTheory.IsMuckenhouptWeight.congr_ae`:
  characterizations and almost-everywhere congruence APIs.
* `MeasureTheory.IsMuckenhouptOneWith.mono`, `MeasureTheory.isMuckenhouptOneWith_one_const`,
  `MeasureTheory.isMuckenhouptOne_const`, `MeasureTheory.isMuckenhouptWeight_const`,
  `MeasureTheory.muckenhouptOneConst_const_mul`, `MeasureTheory.muckenhouptConst_const_mul`,
  `MeasureTheory.one_le_muckenhouptOneConst`, `MeasureTheory.one_le_muckenhouptConst`,
  `MeasureTheory.muckenhouptConst_dual_eq`, `MeasureTheory.isMuckenhouptWeight_dual_iff`,
  `MeasureTheory.muckenhouptConst_anti_exponent`, `MeasureTheory.IsMuckenhouptWeight.mono_exponent`,
  `MeasureTheory.muckenhouptConst_le_of_isMuckenhouptOneWith`,
  `MeasureTheory.IsMuckenhouptOne.isMuckenhouptWeight`: algebra, duality, and scale monotonicity.

## References

* Shusen Ding, Dylan Helliwell, Gavin Pandya, Arya Yae, *Further Study on Domains and
  Quasihyperbolic Distances*, arXiv:2207.08039 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Muckenhoupt $A_1$ and $A_p$ Characteristics and Weights -/

section Definitions

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- A weight `w : X → ℝ≥0∞` satisfies the Muckenhoupt $A_1$ condition with constant `C : ℝ≥0`
with respect to `μ` if `uncenteredMaximalFunction μ w x ≤ C * w x` for `μ`-almost every `x`. -/
def IsMuckenhouptOneWith (C : ℝ≥0) (μ : Measure X) (w : X → ℝ≥0∞) : Prop :=
  ∀ᵐ x ∂μ, TauCeti.uncenteredMaximalFunction μ w x ≤ (C : ℝ≥0∞) * w x

/-- Definitional unfolding of `MeasureTheory.IsMuckenhouptOneWith`. -/
theorem isMuckenhouptOneWith_def (C : ℝ≥0) (μ : Measure X) (w : X → ℝ≥0∞) :
    IsMuckenhouptOneWith C μ w =
      (∀ᵐ x ∂μ, TauCeti.uncenteredMaximalFunction μ w x ≤ (C : ℝ≥0∞) * w x) := rfl

@[simp, grind =]
theorem isMuckenhouptOneWith_iff {C : ℝ≥0} {μ : Measure X} {w : X → ℝ≥0∞} :
    IsMuckenhouptOneWith C μ w ↔
      ∀ᵐ x ∂μ, TauCeti.uncenteredMaximalFunction μ w x ≤ (C : ℝ≥0∞) * w x := Iff.rfl

/-- A weight `w : X → ℝ≥0∞` is a Muckenhoupt $A_1(\mu)$ weight if `w` is `μ`-almost everywhere
measurable, `0 < w x < ∞` `μ`-almost everywhere, and `IsMuckenhouptOneWith C μ w` holds for some
`C : ℝ≥0`. -/
def IsMuckenhouptOne (μ : Measure X) (w : X → ℝ≥0∞) : Prop :=
  AEMeasurable w μ ∧ (∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) ∧ ∃ C : ℝ≥0, IsMuckenhouptOneWith C μ w

/-- Definitional unfolding of `MeasureTheory.IsMuckenhouptOne`. -/
theorem isMuckenhouptOne_def (μ : Measure X) (w : X → ℝ≥0∞) :
    IsMuckenhouptOne μ w = (AEMeasurable w μ ∧ (∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) ∧
      ∃ C : ℝ≥0, IsMuckenhouptOneWith C μ w) := rfl

@[simp, grind =]
theorem isMuckenhouptOne_iff {μ : Measure X} {w : X → ℝ≥0∞} :
    IsMuckenhouptOne μ w ↔ AEMeasurable w μ ∧ (∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) ∧
      ∃ C : ℝ≥0, IsMuckenhouptOneWith C μ w := Iff.rfl

/-- The Muckenhoupt $A_1(\mu)$ characteristic `[w]_{A_1(μ)}` of `w : X → ℝ≥0∞`. -/
noncomputable def muckenhouptOneConst (μ : Measure X) (w : X → ℝ≥0∞) : ℝ≥0∞ :=
  sInf {K : ℝ≥0∞ | ∀ᵐ x ∂μ, TauCeti.uncenteredMaximalFunction μ w x ≤ K * w x}

/-- Definitional unfolding of `MeasureTheory.muckenhouptOneConst`. -/
theorem muckenhouptOneConst_def (μ : Measure X) (w : X → ℝ≥0∞) :
    muckenhouptOneConst μ w =
      sInf {K : ℝ≥0∞ | ∀ᵐ x ∂μ, TauCeti.uncenteredMaximalFunction μ w x ≤ K * w x} := rfl

/-- Attainment of `muckenhouptOneConst` when `0 < w x < ∞` `μ`-almost everywhere. -/
theorem ae_uncenteredMaximalFunction_le_muckenhouptOneConst_mul {μ : Measure X} {w : X → ℝ≥0∞}
    (hw : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) :
    ∀ᵐ x ∂μ, TauCeti.uncenteredMaximalFunction μ w x ≤ muckenhouptOneConst μ w * w x := by
  let S : Set ℝ≥0∞ := {K : ℝ≥0∞ | ∀ᵐ x ∂μ, TauCeti.uncenteredMaximalFunction μ w x ≤ K * w x}
  rcases eq_or_ne (muckenhouptOneConst μ w) ∞ with htop | hfin
  · filter_upwards [hw] with x ⟨hx0, _⟩; simp [htop, ENNReal.top_mul hx0.ne']
  · have hseq : ∀ n : ℕ, ∃ K ∈ S, K ≤ muckenhouptOneConst μ w + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun n ↦ by
      have hlt : muckenhouptOneConst μ w < muckenhouptOneConst μ w + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
        ENNReal.lt_add_right hfin (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (n + 1)))
      obtain ⟨K, hKS, hKlt⟩ := sInf_lt_iff.mp (muckenhouptOneConst_def μ w ▸ hlt)
      exact ⟨K, hKS, hKlt.le⟩
    choose K hKS hKle using hseq
    have htend0 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    have htendK : Tendsto (fun n : ℕ ↦ muckenhouptOneConst μ w + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹)
        atTop (𝓝 (muckenhouptOneConst μ w)) := by
      simpa only [add_zero] using tendsto_const_nhds.add htend0
    filter_upwards [hw, ae_all_iff.mpr hKS] with x ⟨_, hxtop⟩ hx
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds
      (ENNReal.Tendsto.mul_const htendK (.inr hxtop.ne))
      fun n ↦ (hx n).trans (mul_le_mul_left (hKle n) (w x))

/-- Universal bound characterization of `MeasureTheory.muckenhouptOneConst`. -/
theorem muckenhouptOneConst_le_iff {μ : Measure X} {w : X → ℝ≥0∞}
    (hw : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) {K : ℝ≥0∞} :
    muckenhouptOneConst μ w ≤ K ↔
      ∀ᵐ x ∂μ, TauCeti.uncenteredMaximalFunction μ w x ≤ K * w x :=
  ⟨fun hle ↦ (ae_uncenteredMaximalFunction_le_muckenhouptOneConst_mul hw).mono fun x hx ↦
    hx.trans (mul_le_mul_left hle (w x)), fun hK ↦ sInf_le hK⟩

/-- Characterization of `IsMuckenhouptOne` via finiteness of `muckenhouptOneConst`. -/
theorem isMuckenhouptOne_iff_muckenhouptOneConst_lt_top {μ : Measure X} {w : X → ℝ≥0∞} :
    IsMuckenhouptOne μ w ↔
      AEMeasurable w μ ∧ (∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) ∧ muckenhouptOneConst μ w < ∞ := by
  rw [isMuckenhouptOne_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hw ↦
    ⟨fun ⟨C, hC⟩ ↦ (sInf_le hC : muckenhouptOneConst μ w ≤ C).trans_lt ENNReal.coe_lt_top,
      fun hlt ↦ ⟨(muckenhouptOneConst μ w).toNNReal, ?_⟩⟩
  rw [isMuckenhouptOneWith_iff, ENNReal.coe_toNNReal hlt.ne]
  exact ae_uncenteredMaximalFunction_le_muckenhouptOneConst_mul hw

/-- Finiteness of `muckenhouptOneConst` characterizes `IsMuckenhouptOne` under `0 < w < ∞` a.e. -/
theorem muckenhouptOneConst_lt_top_iff {μ : Measure X} {w : X → ℝ≥0∞}
    (hw_meas : AEMeasurable w μ) (hw : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) :
    muckenhouptOneConst μ w < ∞ ↔ IsMuckenhouptOne μ w := by
  rw [isMuckenhouptOne_iff_muckenhouptOneConst_lt_top]
  exact ⟨fun h ↦ ⟨hw_meas, hw, h⟩, fun h ↦ h.2.2⟩

/-- The Muckenhoupt $A_p(\mu)$ characteristic `[w]_{A_p(μ)}` of a weight `w : X → ℝ≥0∞`. -/
noncomputable def muckenhouptConst (μ : Measure X) (p : ℝ) (w : X → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (x : X) (r : ℝ) (_ : 0 < r),
    (⨍⁻ y in ball x r, w y ∂μ) * (⨍⁻ y in ball x r, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1)

/-- Definitional unfolding of `MeasureTheory.muckenhouptConst`. -/
theorem muckenhouptConst_def (μ : Measure X) (p : ℝ) (w : X → ℝ≥0∞) :
    muckenhouptConst μ p w = ⨆ (x : X) (r : ℝ) (_ : 0 < r),
      (⨍⁻ y in ball x r, w y ∂μ) * (⨍⁻ y in ball x r, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) := rfl

/-- Every open ball `ball x r` (`0 < r`) has $A_p$ average product at most `muckenhouptConst μ p w`.
-/
theorem mul_rpow_setLAverage_le_muckenhouptConst (μ : Measure X) (p : ℝ) (w : X → ℝ≥0∞)
    (x : X) {r : ℝ} (hr : 0 < r) :
    (⨍⁻ y in ball x r, w y ∂μ) * (⨍⁻ y in ball x r, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) ≤
      muckenhouptConst μ p w :=
  le_iSup₂_of_le x r (le_iSup
    (fun _ : 0 < r ↦
      (⨍⁻ y in ball x r, w y ∂μ) * (⨍⁻ y in ball x r, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1)) hr)

/-- Universal ball-product bound characterization of `MeasureTheory.muckenhouptConst`. -/
theorem muckenhouptConst_le_iff {μ : Measure X} {p : ℝ} {w : X → ℝ≥0∞} {K : ℝ≥0∞} :
    muckenhouptConst μ p w ≤ K ↔ ∀ (x : X) {r : ℝ}, 0 < r →
      (⨍⁻ y in ball x r, w y ∂μ) * (⨍⁻ y in ball x r, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) ≤ K :=
  ⟨fun h x _ hr ↦ (mul_rpow_setLAverage_le_muckenhouptConst μ p w x hr).trans h,
    fun h ↦ iSup₂_le fun x _ ↦ iSup_le fun hr ↦ h x hr⟩

/-- Almost-everywhere congruence of `muckenhouptConst`. -/
theorem muckenhouptConst_congr_ae {μ : Measure X} {p : ℝ} {w₁ w₂ : X → ℝ≥0∞} (h : w₁ =ᵐ[μ] w₂) :
    muckenhouptConst μ p w₁ = muckenhouptConst μ p w₂ := by
  rw [muckenhouptConst_def, muckenhouptConst_def]
  refine iSup_congr fun x ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
  have hr : w₁ =ᵐ[μ.restrict (ball x r)] w₂ := ae_restrict_of_ae h
  have hrp : (fun y ↦ w₁ y ^ (-(1 / (p - 1)))) =ᵐ[μ.restrict (ball x r)]
      (fun y ↦ w₂ y ^ (-(1 / (p - 1)))) := hr.mono fun y hy ↦ by dsimp; rw [hy]
  rw [laverage_congr hr, laverage_congr hrp]

/-- A weight `w : X → ℝ≥0∞` is a Muckenhoupt $A_p(\mu)$ weight if `w` is `μ`-almost everywhere
measurable, `0 < w x < ∞` `μ`-almost everywhere, and `muckenhouptConst μ p w < ∞`. -/
def IsMuckenhouptWeight (μ : Measure X) (p : ℝ) (w : X → ℝ≥0∞) : Prop :=
  AEMeasurable w μ ∧ (∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) ∧ muckenhouptConst μ p w < ∞

/-- Definitional unfolding of `MeasureTheory.IsMuckenhouptWeight`. -/
theorem isMuckenhouptWeight_def (μ : Measure X) (p : ℝ) (w : X → ℝ≥0∞) :
    IsMuckenhouptWeight μ p w =
      (AEMeasurable w μ ∧ (∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) ∧ muckenhouptConst μ p w < ∞) := rfl

@[simp, grind =]
theorem isMuckenhouptWeight_iff {μ : Measure X} {p : ℝ} {w : X → ℝ≥0∞} :
    IsMuckenhouptWeight μ p w ↔
      AEMeasurable w μ ∧ (∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) ∧ muckenhouptConst μ p w < ∞ := Iff.rfl

/-- Almost-everywhere congruence of `IsMuckenhouptWeight`. -/
theorem IsMuckenhouptWeight.congr_ae {μ : Measure X} {p : ℝ} {w₁ w₂ : X → ℝ≥0∞}
    (h : IsMuckenhouptWeight μ p w₁) (heq : w₁ =ᵐ[μ] w₂) : IsMuckenhouptWeight μ p w₂ :=
  ⟨h.1.congr heq, by filter_upwards [h.2.1, heq] with x hx hxw; rwa [← hxw],
    muckenhouptConst_congr_ae heq ▸ h.2.2⟩

end Definitions

/-! ### 2. Algebra, Conjugate Duality, and Scale Monotonicity -/

section PowHelpers

private lemma ae_pos_lt_top_rpow_neg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : α → ℝ≥0∞} (hw : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) {s : ℝ} (hs : 0 ≤ s) :
    ∀ᵐ x ∂μ, 0 < w x ^ (-s) ∧ w x ^ (-s) < ∞ := by
  filter_upwards [hw] with x ⟨hx0, hxtop⟩
  rw [ENNReal.rpow_neg]
  exact ⟨ENNReal.inv_pos.mpr (ENNReal.rpow_ne_top_of_nonneg hs hxtop.ne),
    ENNReal.inv_lt_top.mpr (ENNReal.rpow_pos hx0 hxtop.ne)⟩

private lemma mul_rpow_sub_one_eq_rpow {a : ℝ≥0∞} (ha₀ : a ≠ 0) (ha_top : a ≠ ∞) (p : ℝ) :
    a * a ^ (p - 1) = a ^ p := by
  have h := (ENNReal.rpow_add (x := a) 1 (p - 1) ha₀ ha_top).symm
  rwa [ENNReal.rpow_one, add_sub_cancel] at h

end PowHelpers

section AlgebraDualityMonotonicity

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Monotonicity of `IsMuckenhouptOneWith` in the constant (`C₁ ≤ C₂`). -/
theorem IsMuckenhouptOneWith.mono {C₁ C₂ : ℝ≥0} {μ : Measure X} {w : X → ℝ≥0∞}
    (h : IsMuckenhouptOneWith C₁ μ w) (hC : C₁ ≤ C₂) : IsMuckenhouptOneWith C₂ μ w :=
  Eventually.mono h fun x hx ↦ hx.trans (mul_le_mul_left (ENNReal.coe_le_coe.mpr hC) (w x))

/-- Every constant function `fun _ ↦ c` (`c : ℝ≥0∞`) satisfies `IsMuckenhouptOneWith 1 μ`. -/
theorem isMuckenhouptOneWith_one_const (μ : Measure X) (c : ℝ≥0∞) :
    IsMuckenhouptOneWith 1 μ (fun _ ↦ c) :=
  .of_forall fun x ↦ by
    rw [ENNReal.coe_one, one_mul]
    exact (TauCeti.uncenteredMaximalFunction_le_eLpNormEssSup μ (fun _ ↦ c) x).trans
      (eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun _ ↦ by simp))

/-- Every positive finite constant `c : ℝ≥0∞` (`0 < c < ∞`) defines an $A_1(\mu)$ weight. -/
theorem isMuckenhouptOne_const (μ : Measure X) {c : ℝ≥0∞} (hc₀ : 0 < c) (hc_top : c < ∞) :
    IsMuckenhouptOne μ (fun _ ↦ c) :=
  ⟨aemeasurable_const, .of_forall fun _ ↦ ⟨hc₀, hc_top⟩, 1, isMuckenhouptOneWith_one_const μ c⟩

/-- Positive scalar invariance of `muckenhouptOneConst` for `0 < c < ∞`. -/
theorem muckenhouptOneConst_const_mul (μ : Measure X) {c : ℝ≥0∞} (hc₀ : 0 < c) (hc_top : c < ∞)
    (w : X → ℝ≥0∞) :
    muckenhouptOneConst μ (fun x ↦ c * w x) = muckenhouptOneConst μ w := by
  have hM : ∀ x, TauCeti.uncenteredMaximalFunction μ (fun y ↦ c * w y) x =
      c * TauCeti.uncenteredMaximalFunction μ w x := fun x ↦ by
    have hc_coe : (c.toNNReal : ℝ≥0∞) = c := ENNReal.coe_toNNReal hc_top.ne
    have hsmul : (fun y ↦ c * w y) = c.toNNReal • w := by
      ext y; simp [Pi.smul_apply, ENNReal.smul_def, hc_coe]
    rw [hsmul, TauCeti.uncenteredMaximalFunction_const_smul]; simp [hc_coe]
  rw [muckenhouptOneConst_def, muckenhouptOneConst_def]
  congr 1; ext K; simp only [mem_ofPred_eq]; refine ⟨fun hK ↦ ?_, fun hK ↦ ?_⟩
  · filter_upwards [hK] with x hx
    exact (ENNReal.mul_le_mul_iff_right hc₀.ne' hc_top.ne).mp
      (by rwa [← hM x, mul_left_comm c K (w x)])
  · filter_upwards [hK] with x hx
    rw [hM x, mul_left_comm K c (w x)]; exact mul_le_mul_right hx c

/-- Positive scalar invariance of `muckenhouptConst` for `1 < p` and `0 < c < ∞`. -/
theorem muckenhouptConst_const_mul (μ : Measure X) {p : ℝ} (hp : 1 < p) {c : ℝ≥0∞}
    (hc₀ : 0 < c) (hc_top : c < ∞) (w : X → ℝ≥0∞) :
    muckenhouptConst μ p (fun x ↦ c * w x) = muckenhouptConst μ p w := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hcinv_fin : c ^ (-(1 / (p - 1))) ≠ ∞ := by
    rw [ENNReal.rpow_neg]; exact ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos hc₀ hc_top.ne).ne'
  have hc_cancel : c * (c ^ (-(1 / (p - 1)))) ^ (p - 1) = 1 := by
    rw [← ENNReal.rpow_mul, show -(1 / (p - 1)) * (p - 1) = -1 by field_simp [hp1.ne'],
      ENNReal.rpow_neg_one, ENNReal.mul_inv_cancel hc₀.ne' hc_top.ne]
  rw [muckenhouptConst_def, muckenhouptConst_def]
  refine iSup_congr fun x ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
  have hmul_pow : (fun y ↦ (c * w y) ^ (-(1 / (p - 1)))) =
      fun y ↦ c ^ (-(1 / (p - 1))) * w y ^ (-(1 / (p - 1))) := by
    ext y; simp [ENNReal.mul_rpow_eq_ite, hc₀.ne', hc_top.ne]
  rw [TauCeti.laverage_const_mul hc_top.ne w, hmul_pow,
    TauCeti.laverage_const_mul hcinv_fin, ENNReal.mul_rpow_of_nonneg _ _ hp1.le,
    show (c * ⨍⁻ y in ball x r, w y ∂μ) * ((c ^ (-(1 / (p - 1)))) ^ (p - 1) *
        (⨍⁻ y in ball x r, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1)) =
      (c * (c ^ (-(1 / (p - 1)))) ^ (p - 1)) * ((⨍⁻ y in ball x r, w y ∂μ) *
        (⨍⁻ y in ball x r, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1)) by ring,
    hc_cancel, one_mul]

/-- Unit lower bound for `muckenhouptOneConst` when `μ ≠ 0`, `0 < w < ∞` `μ`-almost everywhere, and
`w ≤ᵐ[μ] uncenteredMaximalFunction μ w`. -/
theorem one_le_muckenhouptOneConst {μ : Measure X} (hμ : μ ≠ 0) {w : X → ℝ≥0∞}
    (hw : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) (hle : w ≤ᵐ[μ] TauCeti.uncenteredMaximalFunction μ w) :
    1 ≤ muckenhouptOneConst μ w := by
  refine le_sInf fun K hK ↦ ?_
  have hae : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞ ∧ w x ≤ K * w x := by
    filter_upwards [hw, hle, hK] with x ⟨hx0, hxtop⟩ hxM hxK; exact ⟨hx0, hxtop, hxM.trans hxK⟩
  obtain ⟨x, hx0, hxtop, hxK⟩ := nonempty_of_measure_ne_zero fun hnull ↦
    hμ <| Measure.measure_univ_eq_zero.mp <| by
      rw [← union_compl_self {x : X | 0 < w x ∧ w x < ∞ ∧ w x ≤ K * w x}]
      exact measure_union_null hnull (ae_iff.mp hae)
  exact (ENNReal.mul_le_mul_iff_left hx0.ne' hxtop.ne).mp (by simpa only [one_mul] using hxK)

/-- Unit lower bound for `muckenhouptConst` when `1 < p`, `w` is `μ`-almost everywhere measurable,
and some open ball `ball x₀ r₀` (`0 < r₀`) of positive finite measure has `0 < w < ∞` `μ`-almost
everywhere. -/
theorem one_le_muckenhouptConst {μ : Measure X} {p : ℝ} (hp : 1 < p) {w : X → ℝ≥0∞}
    (hw_meas : AEMeasurable w μ) {x₀ : X} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hB₀ : 0 < μ (ball x₀ r₀)) (hB_top : μ (ball x₀ r₀) < ∞)
    (hw_pos : ∀ᵐ y ∂μ.restrict (ball x₀ r₀), 0 < w y ∧ w y < ∞) :
    1 ≤ muckenhouptConst μ p w := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  let B := ball x₀ r₀
  let f : X → ℝ≥0∞ := fun y ↦ w y ^ (1 / p)
  let g : X → ℝ≥0∞ := fun y ↦ w y ^ (-(1 / p))
  have h1_ae : (fun _ : X ↦ (1 : ℝ≥0∞)) =ᵐ[μ.restrict B] f * g := by
    filter_upwards [hw_pos] with y ⟨hy0, hytop⟩
    dsimp [f, g]; rw [← ENNReal.rpow_add _ _ hy0.ne' hytop.ne, add_neg_cancel, ENNReal.rpow_zero]
  have hfp : ∀ y, f y ^ p = w y := fun y ↦ by
    dsimp [f]; rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
  have hgq : ∀ y, g y ^ (p / (p - 1)) = w y ^ (-(1 / (p - 1))) := fun y ↦ by
    dsimp [g]; rw [← ENNReal.rpow_mul]; congr 1; field_simp [hp_pos.ne', hp1.ne']
  have hμB : μ B ≤ (∫⁻ y in B, w y ∂μ) ^ (1 / p) *
      (∫⁻ y in B, w y ^ (-(1 / (p - 1))) ∂μ) ^ ((p - 1) / p) := by
    calc μ B = ∫⁻ y in B, (f * g) y ∂μ := (setLIntegral_one B).symm.trans (lintegral_congr_ae h1_ae)
      _ ≤ (∫⁻ y in B, f y ^ p ∂μ) ^ (1 / p) *
            (∫⁻ y in B, g y ^ (p / (p - 1)) ∂μ) ^ (1 / (p / (p - 1))) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict B) hpq
          (hw_meas.restrict.pow_const _) (hw_meas.restrict.pow_const _)
      _ = (∫⁻ y in B, w y ∂μ) ^ (1 / p) *
            (∫⁻ y in B, w y ^ (-(1 / (p - 1))) ∂μ) ^ ((p - 1) / p) := by
        simp_rw [hfp, hgq, one_div_div]
  have hμBp : μ B ^ p ≤ (∫⁻ y in B, w y ∂μ) *
      (∫⁻ y in B, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) :=
    (ENNReal.rpow_le_rpow hμB hp_pos.le).trans_eq <| by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp_pos.ne', div_mul_cancel₀ _ hp_pos.ne', ENNReal.rpow_one]
  refine (?_ : 1 ≤ (⨍⁻ y in B, w y ∂μ) *
      (⨍⁻ y in B, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1)).trans
    (mul_rpow_setLAverage_le_muckenhouptConst μ p w x₀ hr₀)
  rw [setLAverage_eq, setLAverage_eq, ENNReal.div_rpow_of_nonneg _ _ hp1.le]
  calc (1 : ℝ≥0∞)
    _ = μ B ^ p / μ B ^ p := (ENNReal.div_self (ENNReal.rpow_pos hB₀ hB_top.ne).ne'
          (ENNReal.rpow_ne_top_of_nonneg hp_pos.le hB_top.ne)).symm
    _ ≤ ((∫⁻ y in B, w y ∂μ) * (∫⁻ y in B, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1)) / μ B ^ p :=
      ENNReal.div_le_div_right hμBp _
    _ = ((∫⁻ y in B, w y ∂μ) / μ B) *
          ((∫⁻ y in B, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) / μ B ^ (p - 1)) := by
      rw [← mul_rpow_sub_one_eq_rpow hB₀.ne' hB_top.ne p, ENNReal.div_eq_inv_mul,
        ENNReal.mul_inv (.inl hB₀.ne') (.inl hB_top.ne), ENNReal.div_eq_inv_mul,
        ENNReal.div_eq_inv_mul]; ring

/-- Conjugate-exponent duality of the Muckenhoupt characteristic (`hpq : p.HolderConjugate q`). -/
theorem muckenhouptConst_dual_eq {μ : Measure X} {p q : ℝ} (hpq : p.HolderConjugate q)
    {w : X → ℝ≥0∞} (hw : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) :
    muckenhouptConst μ q (fun x ↦ w x ^ (-(1 / (p - 1)))) =
      muckenhouptConst μ p w ^ (q - 1) := by
  have hq1 : 0 < q - 1 := hpq.symm.sub_one_pos
  have hmul1 : (p - 1) * (q - 1) = 1 := by nlinarith [hpq.mul_eq_add]
  let σ : X → ℝ≥0∞ := fun x ↦ w x ^ (-(1 / (p - 1)))
  have hdual_inv : (fun y ↦ σ y ^ (-(1 / (q - 1)))) =ᵐ[μ] w := by
    filter_upwards [hw] with y _
    dsimp [σ]; rw [← ENNReal.rpow_mul,
      show -(1 / (p - 1)) * -(1 / (q - 1)) = 1 by
        rw [neg_mul_neg, one_div_mul_one_div, hmul1, div_one],
      ENNReal.rpow_one]
  rw [muckenhouptConst_def, muckenhouptConst_def, ENNReal.iSup_rpow_of_pos hq1]
  refine iSup_congr fun x ↦ ?_
  rw [ENNReal.iSup_rpow_of_pos hq1]; refine iSup_congr fun r ↦ ?_
  rw [ENNReal.iSup_rpow_of_pos hq1]; refine iSup_congr fun _ ↦ ?_
  rw [laverage_congr (ae_restrict_of_ae hdual_inv), ENNReal.mul_rpow_of_nonneg _ _ hq1.le,
    ← ENNReal.rpow_mul, hmul1, ENNReal.rpow_one, mul_comm]

/-- Conjugate-exponent duality of Muckenhoupt weights (`hpq : p.HolderConjugate q`). -/
theorem isMuckenhouptWeight_dual_iff {μ : Measure X} {p q : ℝ} (hpq : p.HolderConjugate q)
    {w : X → ℝ≥0∞} (hw_meas : AEMeasurable w μ) (hw : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) :
    IsMuckenhouptWeight μ q (fun x ↦ w x ^ (-(1 / (p - 1)))) ↔ IsMuckenhouptWeight μ p w := by
  have hp1 : 0 < p - 1 := hpq.sub_one_pos
  have hq1 : 0 < q - 1 := hpq.symm.sub_one_pos
  rw [isMuckenhouptWeight_iff, isMuckenhouptWeight_iff, muckenhouptConst_dual_eq hpq hw]
  refine ⟨fun ⟨_, _, hlt⟩ ↦ ⟨hw_meas, hw, ?_⟩, fun ⟨_, _, hlt⟩ ↦
    ⟨hw_meas.pow_const _, ae_pos_lt_top_rpow_neg hw (by positivity),
      ENNReal.rpow_lt_top_of_nonneg hq1.le hlt.ne⟩⟩
  by_contra hge; rw [not_lt, top_le_iff] at hge
  rw [hge, ENNReal.top_rpow_of_pos hq1] at hlt; exact lt_irrefl ∞ hlt

/-- Antitonicity of `muckenhouptConst` in the exponent (`1 < p ≤ q`). -/
theorem muckenhouptConst_anti_exponent (μ : Measure X) {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    (w : X → ℝ≥0∞) : muckenhouptConst μ q w ≤ muckenhouptConst μ p w := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq1 : 0 < q - 1 := sub_pos.mpr (hp.trans_le hpq)
  have hr_ge : 1 ≤ (q - 1) / (p - 1) := (one_le_div hp1).mpr (sub_le_sub_right hpq 1)
  refine muckenhouptConst_le_iff.mpr fun x r hr ↦ ?_
  have hjensen : (⨍⁻ y in ball x r, w y ^ (-(1 / (q - 1))) ∂μ) ^ ((q - 1) / (p - 1)) ≤
      ⨍⁻ y in ball x r, w y ^ (-(1 / (p - 1))) ∂μ :=
    (TauCeti.rpow_laverage_le_laverage_rpow hr_ge).trans_eq <|
      laverage_congr (.of_forall fun y ↦ by
        dsimp; rw [← ENNReal.rpow_mul]; congr 1; field_simp [hp1.ne', hq1.ne'])
  have hpow : (⨍⁻ y in ball x r, w y ^ (-(1 / (q - 1))) ∂μ) ^ (q - 1) ≤
      (⨍⁻ y in ball x r, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) := by
    calc (⨍⁻ y in ball x r, w y ^ (-(1 / (q - 1))) ∂μ) ^ (q - 1)
      _ = ((⨍⁻ y in ball x r, w y ^ (-(1 / (q - 1))) ∂μ) ^ ((q - 1) / (p - 1))) ^ (p - 1) := by
        rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ hp1.ne']
      _ ≤ (⨍⁻ y in ball x r, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) :=
        ENNReal.rpow_le_rpow hjensen hp1.le
  exact (mul_le_mul_right hpow _).trans (mul_rpow_setLAverage_le_muckenhouptConst μ p w x hr)

/-- Exponent monotonicity $A_p(\mu) \subseteq A_q(\mu)$ for `1 < p ≤ q`. -/
theorem IsMuckenhouptWeight.mono_exponent {μ : Measure X} {p q : ℝ} {w : X → ℝ≥0∞}
    (hw : IsMuckenhouptWeight μ p w) (hp : 1 < p) (hpq : p ≤ q) : IsMuckenhouptWeight μ q w :=
  ⟨hw.1, hw.2.1, (muckenhouptConst_anti_exponent μ hp hpq w).trans_lt hw.2.2⟩

end AlgebraDualityMonotonicity

section InclusionA1Ap

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Quantitative inclusion $A_1 \subseteq A_p$: if `IsMuckenhouptOneWith C μ w` and `0 < w < ∞`
`μ`-almost everywhere, then `muckenhouptConst μ p w ≤ C` for every `1 < p`. -/
theorem muckenhouptConst_le_of_isMuckenhouptOneWith {C : ℝ≥0} {μ : Measure X} {w : X → ℝ≥0∞}
    (h1 : IsMuckenhouptOneWith C μ w) (hw : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞)
    {p : ℝ} (hp : 1 < p) : muckenhouptConst μ p w ≤ C := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  refine muckenhouptConst_le_iff.mpr fun x r _ ↦ ?_
  rcases eq_or_ne (μ (ball x r)) 0 with hB0 | hB0
  · rw [setLAverage_eq, setLIntegral_measure_zero _ _ hB0, ENNReal.zero_div, zero_mul]
    exact zero_le
  rcases eq_or_ne (μ (ball x r)) ∞ with hBtop | hBtop
  · rw [setLAverage_eq, hBtop, ENNReal.div_top, zero_mul]; exact zero_le
  let A : ℝ≥0∞ := ⨍⁻ y in ball x r, w y ∂μ
  have hB_ae : ∀ᵐ y ∂μ.restrict (ball x r), 0 < w y ∧ w y < ∞ ∧ A ≤ (C : ℝ≥0∞) * w y := by
    filter_upwards [ae_restrict_of_ae hw, ae_restrict_of_ae h1, ae_restrict_mem measurableSet_ball]
      with y ⟨hy0, hytop⟩ hy1 hyB
    have havg : A ≤ TauCeti.uncenteredMaximalFunction μ w y := by
      simpa only [eNorm_eq_self] using
        TauCeti.setLAverage_le_uncenteredMaximalFunction μ w hyB
    exact ⟨hy0, hytop, havg.trans hy1⟩
  obtain ⟨y₀, _, hy₀_top, hy₀_le⟩ :
      {y : X | 0 < w y ∧ w y < ∞ ∧ A ≤ (C : ℝ≥0∞) * w y}.Nonempty := by
    refine nonempty_of_measure_ne_zero (μ := μ.restrict (ball x r)) fun hnull ↦ hB0 ?_
    have huniv : (μ.restrict (ball x r)) univ = 0 := by
      rw [← union_compl_self {y | 0 < w y ∧ w y < ∞ ∧ A ≤ (C : ℝ≥0∞) * w y}]
      exact measure_union_null hnull (ae_iff.mp hB_ae)
    rwa [Measure.restrict_apply_univ] at huniv
  have hA_top : A ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hy₀_top.ne) hy₀_le
  rcases eq_or_ne A 0 with hA0 | hA0
  · change A * _ ≤ _; rw [hA0, zero_mul]; exact zero_le
  have hpt : ∀ᵐ y ∂μ.restrict (ball x r),
      w y ^ (-(1 / (p - 1))) ≤ ((C : ℝ≥0∞) / A) ^ (1 / (p - 1)) := by
    filter_upwards [hB_ae] with y ⟨hy0, hytop, hyA⟩
    rw [ENNReal.rpow_neg, ← ENNReal.inv_rpow]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    rw [ENNReal.div_eq_inv_mul]
    calc (w y)⁻¹ = (A⁻¹ * A) * (w y)⁻¹ := by rw [ENNReal.inv_mul_cancel hA0 hA_top, one_mul]
      _ ≤ (A⁻¹ * ((C : ℝ≥0∞) * w y)) * (w y)⁻¹ := mul_le_mul_left (mul_le_mul_right hyA _) _
      _ = A⁻¹ * (C : ℝ≥0∞) := by
        rw [show (A⁻¹ * (↑C * w y)) * (w y)⁻¹ = A⁻¹ * ↑C * (w y * (w y)⁻¹) by ring,
          ENNReal.mul_inv_cancel hy0.ne' hytop.ne, mul_one]
  have havg_dual :
      ⨍⁻ y in ball x r, w y ^ (-(1 / (p - 1))) ∂μ ≤ ((C : ℝ≥0∞) / A) ^ (1 / (p - 1)) := by
    rw [setLAverage_eq]
    exact (ENNReal.div_le_div_right (lintegral_mono_ae hpt) _).trans_eq
      (by rw [setLIntegral_const, ENNReal.mul_div_cancel_right hB0 hBtop])
  calc A * (⨍⁻ y in ball x r, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1)
    _ ≤ A * (((C : ℝ≥0∞) / A) ^ (1 / (p - 1))) ^ (p - 1) :=
      mul_le_mul_right (ENNReal.rpow_le_rpow havg_dual hp1.le) A
    _ = C := by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp1.ne', ENNReal.rpow_one,
        ENNReal.mul_div_cancel hA0 hA_top]

/-- Inclusion $A_1(\mu) \subseteq A_p(\mu)$ for every `1 < p`. -/
theorem IsMuckenhouptOne.isMuckenhouptWeight {μ : Measure X} {w : X → ℝ≥0∞}
    (h : IsMuckenhouptOne μ w) {p : ℝ} (hp : 1 < p) : IsMuckenhouptWeight μ p w := by
  rcases h with ⟨hm, hpos, C, hC⟩
  exact ⟨hm, hpos, (muckenhouptConst_le_of_isMuckenhouptOneWith hC hpos hp).trans_lt
    ENNReal.coe_lt_top⟩

/-- Every positive finite constant `c : ℝ≥0∞` (`0 < c < ∞`) defines an $A_p(\mu)$ weight (`1 < p`).
-/
theorem isMuckenhouptWeight_const (μ : Measure X) {p : ℝ} (hp : 1 < p) {c : ℝ≥0∞}
    (hc₀ : 0 < c) (hc_top : c < ∞) : IsMuckenhouptWeight μ p (fun _ ↦ c) :=
  (isMuckenhouptOne_const μ hc₀ hc_top).isMuckenhouptWeight hp

end InclusionA1Ap

end MeasureTheory

end
