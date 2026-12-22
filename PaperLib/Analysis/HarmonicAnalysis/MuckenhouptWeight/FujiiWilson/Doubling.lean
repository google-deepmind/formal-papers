module

public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.FujiiWilson.ReverseHolder
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.WeightedMaximal

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Muckenhoupt $A_p \subseteq A_\infty$, Left-Openness, and Quantitative Flat Doubling

This module establishes the embedding $A_p \subseteq A_\infty$ on doubling metric measure spaces
and Euclidean spaces `(ι → ℝ)`, the asymptotically sharp left-openness of $A_p$, and the
flat quantitative doubling theorem of Parissis–Rela (`thm:Ainfty-doubling`) together with its
Hytönen–Pérez–Rela counterpart.

## Main declarations

* `MeasureTheory.IsMuckenhouptWeight.fujiiWilsonConst_le_of_isDoublingMeasureWith`,
  `MeasureTheory.IsMuckenhouptWeight.isFujiiWilsonWeight_of_isDoublingMeasureWith`,
  `MeasureTheory.IsMuckenhouptWeight.isFujiiWilsonWeight`: inclusion $A_p \subseteq A_\infty$
  with explicit maximal-bound control.
* `MeasureTheory.isMuckenhouptWeight_left_openness`: asymptotically sharp left-openness of $A_p$
  in terms of the dual Fujii–Wilson constant `[σ]_{A_∞}`.
* `MeasureTheory.withDensity_ball_two_mul_le_exp_fujiiWilson`,
  `MeasureTheory.withDensity_ball_two_mul_le_exp_hpr`: quantitative flat doubling of `w dx` on
  `(ι → ℝ)` in both Parissis–Rela (`κ = 1`) and Hytönen–Pérez–Rela forms.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Inclusion $A_p \subseteq A_\infty$ -/

section MuckenhouptToFujiiWilson

variable {X : Type*} [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Explicit Fujii–Wilson bound for an $A_p(\mu)$ weight (`1 < p`) on a separable doubling
pseudometric measure space `(X, μ)`. -/
theorem IsMuckenhouptWeight.fujiiWilsonConst_le_of_isDoublingMeasureWith
    {D : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith D μ)
    (hball : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (ball x r) ∧ μ (ball x r) < ∞)
    {p : ℝ} (hp : 1 < p) {w : X → ℝ≥0∞} (hw : IsMuckenhouptWeight μ p w) :
    fujiiWilsonConst μ w ≤
      muckenhouptMaximalBound D (p / (p - 1))
        ((muckenhouptConst μ (p / (p - 1)) (fun y ↦ w y ^ (-(1 / (p - 1))))).toNNReal) := by
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hq : 1 < q := hpq.symm.lt
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let σ : X → ℝ≥0∞ := fun y ↦ w y ^ (-(1 / (p - 1)))
  have hσ_wt : IsMuckenhouptWeight μ q σ :=
    (isMuckenhouptWeight_dual_iff hpq hw.1 hw.2.1).mpr hw
  let κ : ℝ≥0 := (muckenhouptConst μ q σ).toNNReal
  have hκ : muckenhouptConst μ q σ ≤ κ :=
    le_of_eq (ENNReal.coe_toNNReal hσ_wt.2.2.ne).symm
  let Cq : ℝ≥0∞ := muckenhouptMaximalBound D q κ
  refine fujiiWilsonConst_le_iff.mpr fun x r hr ↦ ?_
  obtain ⟨hB0, hBtop⟩ := hball x hr
  have hwB0 : 0 < (μ.withDensity w) (ball x r) := hw.withDensity_ball_pos hB0
  have hwBtop : (μ.withDensity w) (ball x r) < ∞ := hw.withDensity_ball_lt_top hp hr hBtop
  rw [fujiiWilsonTerm_def]
  split_ifs with h
  · exact absurd h hwBtop.ne
  let B := ball x r
  let f : X → ℝ≥0∞ := B.indicator w
  have hf_meas : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ := by
    simpa only [eNorm_eq_self] using hw.1.indicator measurableSet_ball
  have hmax := lintegral_rpow_uncenteredMaximalFunction_withDensity_le
    hD hball hq hσ_wt hκ hf_meas
  have hfq_int : ∫⁻ y, ‖f y‖ₑ ^ q ∂(μ.withDensity σ) = (μ.withDensity w) B := by
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ hσ_wt.1
      (hσ_wt.2.1.mono fun _ h ↦ h.2), withDensity_apply _ measurableSet_ball,
      ← lintegral_indicator measurableSet_ball]
    refine lintegral_congr_ae (hw.2.1.mono fun y ⟨hy0, hytop⟩ ↦ ?_)
    dsimp only [f, σ, Pi.mul_apply]
    simp only [eNorm_eq_self]
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy, ← ENNReal.rpow_add _ _ hy0.ne' hytop.ne,
        show -(1 / (p - 1)) + q = 1 by dsimp [q]; field_simp [hp1.ne']; ring,
        ENNReal.rpow_one]
    · rw [Set.indicator_of_notMem hy, ENNReal.zero_rpow_of_pos hq_pos, mul_zero]
  let M := TauCeti.uncenteredMaximalFunction μ f
  let g₁ : X → ℝ≥0∞ := fun y ↦ M y * σ y ^ (1 / q)
  let g₂ : X → ℝ≥0∞ := fun y ↦ σ y ^ (-(1 / q))
  have hg₁_meas : AEMeasurable g₁ (μ.restrict B) :=
    (TauCeti.measurable_uncenteredMaximalFunction μ f).aemeasurable.mul
      (hσ_wt.1.restrict.pow_const _)
  have hg₂_meas : AEMeasurable g₂ (μ.restrict B) := hσ_wt.1.restrict.pow_const _
  have hsplit_ae : M =ᵐ[μ.restrict B] g₁ * g₂ := by
    refine ae_restrict_of_ae (hσ_wt.2.1.mono fun y ⟨hy0, hytop⟩ ↦ ?_)
    dsimp [g₁, g₂]
    rw [mul_assoc, ← ENNReal.rpow_add _ _ hy0.ne' hytop.ne, add_neg_cancel, ENNReal.rpow_zero,
      mul_one]
  have hg₁q : ∫⁻ y in B, g₁ y ^ q ∂μ ≤ Cq ^ q * (μ.withDensity w) B := by
    calc ∫⁻ y in B, g₁ y ^ q ∂μ
      _ = ∫⁻ y in B, M y ^ q * σ y ∂μ := by
          refine lintegral_congr fun y ↦ ?_
          dsimp [g₁]
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
      _ ≤ ∫⁻ y, M y ^ q * σ y ∂μ := setLIntegral_le_lintegral B _
      _ = ∫⁻ y, M y ^ q ∂(μ.withDensity σ) := by
          rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ hσ_wt.1
            (hσ_wt.2.1.mono fun _ h ↦ h.2)]
          exact lintegral_congr fun _ ↦ mul_comm _ _
      _ ≤ Cq ^ q * (μ.withDensity w) B := hfq_int ▸ hmax
  have hg₂p : ∫⁻ y in B, g₂ y ^ p ∂μ = (μ.withDensity w) B := by
    rw [withDensity_apply _ measurableSet_ball]
    refine lintegral_congr_ae (ae_restrict_of_ae (hw.2.1.mono fun y _ ↦ ?_))
    dsimp [g₂, σ]
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show -(1 / (p - 1)) * (-(1 / q) * p) = 1 by dsimp [q]; field_simp [hp1.ne', hp_pos.ne'],
      ENNReal.rpow_one]
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict B) hpq.symm hg₁_meas hg₂_meas
  have hM_int : ∫⁻ y in B, M y ∂μ ≤ Cq * (μ.withDensity w) B := by
    calc ∫⁻ y in B, M y ∂μ
      _ = ∫⁻ y in B, (g₁ * g₂) y ∂μ := lintegral_congr_ae hsplit_ae
      _ ≤ (∫⁻ y in B, g₁ y ^ q ∂μ) ^ (1 / q) * (∫⁻ y in B, g₂ y ^ p ∂μ) ^ (1 / p) := hhold
      _ ≤ (Cq ^ q * (μ.withDensity w) B) ^ (1 / q) * ((μ.withDensity w) B) ^ (1 / p) := by
          rw [hg₂p]; exact mul_le_mul_left (ENNReal.rpow_le_rpow hg₁q (by positivity)) _
      _ = Cq * ((μ.withDensity w) B ^ (1 / q) * (μ.withDensity w) B ^ (1 / p)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one, mul_assoc]
      _ = Cq * (μ.withDensity w) B := by
          rw [← ENNReal.rpow_add _ _ hwB0.ne' hwBtop.ne]
          simp only [one_div, hpq.symm.inv_add_inv_eq_one, ENNReal.rpow_one]; rfl
  exact ENNReal.div_le_of_le_mul hM_int

/-- Every Muckenhoupt $A_p(\mu)$ weight (`1 < p`) on a separable doubling pseudometric measure
space with positive finite open balls is a Fujii–Wilson $A_\infty(\mu)$ weight. -/
theorem IsMuckenhouptWeight.isFujiiWilsonWeight_of_isDoublingMeasureWith
    {D : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith D μ)
    (hball : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (ball x r) ∧ μ (ball x r) < ∞)
    {p : ℝ} (hp : 1 < p) {w : X → ℝ≥0∞} (hw : IsMuckenhouptWeight μ p w) :
    IsFujiiWilsonWeight μ w :=
  ⟨hw.1, hw.2.1,
    (hw.fujiiWilsonConst_le_of_isDoublingMeasureWith hD hball hp).trans_lt ENNReal.coe_lt_top⟩

end MuckenhouptToFujiiWilson

section EuclideanMuckenhouptAndLeftOpenness

variable {ι : Type*} [Fintype ι]

/-- Lebesgue measure on `(ι → ℝ)` is globally doubling with constant `2 ^ Fintype.card ι`. -/
theorem isDoublingMeasureWith_volume_pi :
    IsDoublingMeasureWith (2 ^ Fintype.card ι) (volume : Measure (ι → ℝ)) := by
  intro x r hr
  rw [Real.volume_pi_closedBall x (by positivity), Real.volume_pi_closedBall x hr.le,
    ENNReal.coe_pow, ENNReal.coe_ofNat, ← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_pow zero_le_two, ← ENNReal.ofReal_mul (by positivity), mul_pow]

/-- Every Muckenhoupt $A_p$ weight (`1 < p`) on `(ι → ℝ)` with Lebesgue measure is a Fujii–Wilson
$A_\infty$ weight. -/
theorem IsMuckenhouptWeight.isFujiiWilsonWeight {p : ℝ} (hp : 1 < p) {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsMuckenhouptWeight volume p w) : IsFujiiWilsonWeight volume w :=
  hw.isFujiiWilsonWeight_of_isDoublingMeasureWith isDoublingMeasureWith_volume_pi
    (fun x _ hr ↦ ⟨Metric.measure_ball_pos volume x hr, measure_ball_lt_top⟩) hp

/-! ### 2. Left-Openness of $A_p$ (`cor:Ap-leftopen`) -/

/-- **Asymptotically sharp left-openness of $A_p$ (`cor:Ap-leftopen`)**: if `1 < p` and
`w ∈ A_p` on `(ι → ℝ)`, then for every `0 ≤ ε < p - 1` satisfying
`ε * (2^(n+1) * ([σ]_{A_∞} - 1) + 1) ≤ p - 1` (where `σ = w ^ (-(1 / (p - 1)))`), we have
`w ∈ A_{p - ε}` with `[w]_{A_{p - ε}} ≤ (2 * [σ]_{A_∞}) ^ (p - 1) * [w]_{A_p}`. -/
theorem isMuckenhouptWeight_left_openness {p : ℝ} (hp : 1 < p) {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsMuckenhouptWeight volume p w) {ε : ℝ} (hε : 0 ≤ ε) (hε_lt : ε < p - 1)
    (hε_le : ε * (2 ^ (Fintype.card ι + 1) *
      ((fujiiWilsonConst volume (fun z ↦ w z ^ (-(1 / (p - 1))))).toReal - 1) + 1) ≤ p - 1) :
    IsMuckenhouptWeight volume (p - ε) w ∧
      muckenhouptConst volume (p - ε) w ≤
        (2 * fujiiWilsonConst volume (fun z ↦ w z ^ (-(1 / (p - 1))))) ^ (p - 1) *
          muckenhouptConst volume p w := by
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  let σ : (ι → ℝ) → ℝ≥0∞ := fun z ↦ w z ^ (-(1 / (p - 1)))
  have hσ_wt : IsMuckenhouptWeight volume q σ :=
    (isMuckenhouptWeight_dual_iff hpq hw.1 hw.2.1).mpr hw
  have hσ_fw : IsFujiiWilsonWeight volume σ := hσ_wt.isFujiiWilsonWeight hpq.symm.lt
  have hσ_A1 : 1 ≤ fujiiWilsonConst volume σ :=
    one_le_fujiiWilsonConst one_pos measure_ball_lt_top
      (hσ_fw.withDensity_ball_pos (Metric.measure_ball_pos volume 0 one_pos))
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpε_sub : 0 < p - ε - 1 := by linarith
  let η : ℝ := ε / (p - 1 - ε)
  have hη : 0 ≤ η := div_nonneg hε (by linarith)
  have hη_le : η * (2 ^ (Fintype.card ι + 1) * ((fujiiWilsonConst volume σ).toReal - 1)) ≤ 1 := by
    have hδ : 0 ≤ (fujiiWilsonConst volume σ).toReal - 1 := by
      have h1 := ENNReal.toReal_mono hσ_fw.2.2.ne hσ_A1
      rw [ENNReal.toReal_one] at h1; linarith
    dsimp [η]
    rw [div_mul_eq_mul_div, div_le_one (by linarith)]
    linarith
  have hconst_bound : muckenhouptConst volume (p - ε) w ≤
      (2 * fujiiWilsonConst volume σ) ^ (p - 1) * muckenhouptConst volume p w := by
    refine muckenhouptConst_le_iff.mpr fun c r hr ↦ ?_
    have hrhi := setLIntegral_ball_rpow_le_parissisRela hσ_fw c hr hη hη_le
    have hpow_σ : (fun y ↦ w y ^ (-(1 / (p - ε - 1)))) = fun y ↦ σ y ^ (1 + η) := by
      ext y; dsimp [σ, η]
      rw [← ENNReal.rpow_mul]; congr 1
      have h1η : 1 + ε / (p - 1 - ε) = (p - 1) / (p - 1 - ε) := by
        field_simp [hpε_sub.ne']; ring
      rw [h1η]; field_simp [hp1.ne', hpε_sub.ne']; ring
    have hrhi_pow : (⨍⁻ y in ball c r, w y ^ (-(1 / (p - ε - 1))) ∂volume) ^ (p - ε - 1) ≤
        (2 * fujiiWilsonConst volume σ) ^ (p - 1) *
          (⨍⁻ y in ball c r, σ y ∂volume) ^ (p - 1) := by
      rw [hpow_σ]
      have h1 : (⨍⁻ y in ball c r, σ y ^ (1 + η) ∂volume) ^ (p - ε - 1) ≤
          (2 * fujiiWilsonConst volume σ * (⨍⁻ y in ball c r, σ y ∂volume) ^ (1 + η)) ^
            (p - ε - 1) :=
        ENNReal.rpow_le_rpow hrhi hpε_sub.le
      have h2 : (2 * fujiiWilsonConst volume σ) ^ (p - ε - 1) ≤
          (2 * fujiiWilsonConst volume σ) ^ (p - 1) :=
        ENNReal.rpow_le_rpow_of_exponent_le
          (one_le_mul_of_one_le_of_one_le one_le_two hσ_A1) (by linarith)
      calc (⨍⁻ y in ball c r, σ y ^ (1 + η) ∂volume) ^ (p - ε - 1)
        _ ≤ (2 * fujiiWilsonConst volume σ) ^ (p - ε - 1) *
              ((⨍⁻ y in ball c r, σ y ∂volume) ^ (1 + η)) ^ (p - ε - 1) :=
            h1.trans_eq (ENNReal.mul_rpow_of_nonneg _ _ hpε_sub.le)
        _ = (2 * fujiiWilsonConst volume σ) ^ (p - ε - 1) *
              (⨍⁻ y in ball c r, σ y ∂volume) ^ (p - 1) := by
            rw [← ENNReal.rpow_mul, show (1 + η) * (p - ε - 1) = p - 1 by
              dsimp [η]; field_simp [hpε_sub.ne']; ring]
        _ ≤ (2 * fujiiWilsonConst volume σ) ^ (p - 1) *
              (⨍⁻ y in ball c r, σ y ∂volume) ^ (p - 1) := mul_le_mul_left h2 _
    calc (⨍⁻ y in ball c r, w y ∂volume) *
          (⨍⁻ y in ball c r, w y ^ (-(1 / (p - ε - 1))) ∂volume) ^ (p - ε - 1)
      _ ≤ (⨍⁻ y in ball c r, w y ∂volume) *
            ((2 * fujiiWilsonConst volume σ) ^ (p - 1) *
              (⨍⁻ y in ball c r, σ y ∂volume) ^ (p - 1)) := mul_le_mul_right hrhi_pow _
      _ = (2 * fujiiWilsonConst volume σ) ^ (p - 1) *
            ((⨍⁻ y in ball c r, w y ∂volume) * (⨍⁻ y in ball c r, σ y ∂volume) ^ (p - 1)) := by
          ring
      _ ≤ (2 * fujiiWilsonConst volume σ) ^ (p - 1) * muckenhouptConst volume p w :=
          mul_le_mul_right (mul_rpow_setLAverage_le_muckenhouptConst volume p w c hr) _
  have hconst_lt : muckenhouptConst volume (p - ε) w < ∞ := by
    refine hconst_bound.trans_lt (ENNReal.mul_lt_top ?_ hw.2.2)
    exact ENNReal.rpow_lt_top_of_nonneg hp1.le
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hσ_fw.2.2.ne)
  exact ⟨⟨hw.1, hw.2.1, hconst_lt⟩, hconst_bound⟩

end EuclideanMuckenhouptAndLeftOpenness

/-! ### 3. Flat Quantitative Doubling (`thm:Ainfty-doubling`) -/

section FlatDoubling

variable {ι : Type*} [Fintype ι]

private lemma real_log_two_le_three_fourths : Real.log 2 ≤ 3 / 4 := by
  have hsum : ∑ i ∈ Finset.range 5, (1 : ℝ) ^ i / i.factorial ≤ Real.exp 1 :=
    Real.sum_le_exp_of_nonneg zero_le_one 5
  have hval : (∑ i ∈ Finset.range 5, (1 : ℝ) ^ i / i.factorial) = 65 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  have hexp1 : (65 / 24 : ℝ) ≤ Real.exp 1 := hval ▸ hsum
  have hpow : (2 : ℝ) ^ 4 < Real.exp 3 := by
    have h16 : (2 : ℝ) ^ 4 < (65 / 24 : ℝ) ^ 3 := by norm_num
    have h3 : (65 / 24 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := by gcongr
    have hexp3 : (Real.exp 1) ^ 3 = Real.exp 3 := by
      rw [← Real.exp_natCast_mul]; norm_num
    linarith
  have hlog : Real.log ((2 : ℝ) ^ 4) < 3 := (Real.log_lt_iff_lt_exp (by positivity)).mpr hpow
  rw [Real.log_pow] at hlog
  norm_num at hlog
  linarith

private lemma doubling_of_subset_concentration [Nonempty ι] {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsFujiiWilsonWeight volume w) {C θ : ℝ} (hC : 2 ≤ C) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hconc : ∀ (c : ι → ℝ) {r : ℝ}, 0 < r → ∀ {E : Set (ι → ℝ)},
      MeasurableSet E → E ⊆ ball c r →
        (volume.withDensity w) E / (volume.withDensity w) (ball c r) ≤
          ENNReal.ofReal C * (volume E / volume (ball c r)) ^ θ)
    (c : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    (volume.withDensity w) (ball c (2 * r)) ≤
      ENNReal.ofReal (Real.exp ((Fintype.card ι : ℝ) * (2 * C) ^ (1 / θ))) *
        (volume.withDensity w) (ball c r) := by
  let X : ℝ := (Fintype.card ι : ℝ) * (2 * C) ^ (1 / θ)
  let m : ℕ := ⌈X⌉₊
  have h2C4 : 4 ≤ 2 * C := by linarith
  have hpow4 : (4 : ℝ) ≤ (2 * C) ^ (1 / θ) := by
    have h1θ : 1 ≤ 1 / θ := one_le_div hθ0 |>.mpr hθ1
    calc (4 : ℝ) = (4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 4).symm
      _ ≤ (4 : ℝ) ^ (1 / θ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1θ
      _ ≤ (2 * C) ^ (1 / θ) := Real.rpow_le_rpow (by norm_num) h2C4 (by positivity)
  have hn1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hX4 : 4 ≤ X := by dsimp [X]; nlinarith
  have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) (hX4.trans (Nat.le_ceil X))
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) (hX4.trans (Nat.le_ceil X))
  have hstep : ∀ j : ℕ, j < m →
      (volume.withDensity w) (ball c ((1 + ((j + 1 : ℕ) : ℝ) / m) * r)) ≤
        2 * (volume.withDensity w) (ball c ((1 + (j : ℝ) / m) * r)) := fun j _ ↦ by
    let r₁ := (1 + (j : ℝ) / m) * r
    let r₂ := (1 + ((j + 1 : ℕ) : ℝ) / m) * r
    change (volume.withDensity w) (ball c r₂) ≤ 2 * (volume.withDensity w) (ball c r₁)
    have hr₁ : 0 < r₁ := by positivity
    have hr₂ : 0 < r₂ := by positivity
    have hsub : ball c r₁ ⊆ ball c r₂ := Metric.ball_subset_ball (by
      dsimp [r₁, r₂]; push_cast
      have hj : (j : ℝ) ≤ (j : ℝ) + 1 := by linarith
      exact mul_le_mul_of_nonneg_right
        (by linarith [div_le_div_of_nonneg_right hj hm_pos.le]) hr.le)
    have hratio : 1 - (Fintype.card ι : ℝ) / m ≤ (r₁ / r₂) ^ Fintype.card ι := by
      have h1 : 1 - 1 / (m : ℝ) ≤ r₁ / r₂ := by
        dsimp [r₁, r₂]; push_cast
        have hpos : 0 < 1 + ((j : ℝ) + 1) / m := by positivity
        rw [mul_div_mul_right _ _ hr.ne', le_div_iff₀ hpos]
        have h2 : (1 - 1 / (m : ℝ)) * (1 + ((j : ℝ) + 1) / m) =
            1 + (j : ℝ) / m - ((j : ℝ) + 1) / (m : ℝ) ^ 2 := by field_simp [hm_pos.ne']; ring
        rw [h2]; linarith [show (0 : ℝ) ≤ ((j : ℝ) + 1) / (m : ℝ) ^ 2 by positivity]
      have hbern : 1 - (Fintype.card ι : ℝ) / m ≤ (1 - 1 / (m : ℝ)) ^ Fintype.card ι := by
        have h := one_add_mul_le_pow (a := -(1 / (m : ℝ)))
          (by linarith [div_le_one_of_le₀ hm1 hm_pos.le]) (Fintype.card ι)
        have heq1 : (1 : ℝ) + -(1 / (m : ℝ)) = 1 - 1 / (m : ℝ) := by ring
        have heq2 : (1 : ℝ) + (Fintype.card ι : ℝ) * -(1 / (m : ℝ)) =
            1 - (Fintype.card ι : ℝ) / m := by ring
        rw [heq1, heq2] at h; exact h
      exact hbern.trans (pow_le_pow_left₀ (by linarith [div_le_one_of_le₀ hm1 hm_pos.le]) h1 _)
    have hvol_diff : volume (ball c r₂ \ ball c r₁) / volume (ball c r₂) ≤
        ENNReal.ofReal ((Fintype.card ι : ℝ) / m) := by
      rw [measure_sdiff hsub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
        Real.volume_pi_ball c hr₂, Real.volume_pi_ball c hr₁,
        ← ENNReal.ofReal_sub _ (by positivity),
        ← ENNReal.ofReal_div_of_pos (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [sub_div, div_self (by positivity), ← div_pow, mul_div_mul_left _ _ two_ne_zero]
      linarith
    have hsub_conc := hconc c hr₂ (E := ball c r₂ \ ball c r₁)
      (measurableSet_ball.diff measurableSet_ball) sdiff_subset
    have hhalf : ENNReal.ofReal C * (volume (ball c r₂ \ ball c r₁) / volume (ball c r₂)) ^ θ ≤
        (2 : ℝ≥0∞)⁻¹ := by
      have hnm : (Fintype.card ι : ℝ) / m ≤ (2 * C) ^ (-(1 / θ)) := by
        rw [div_le_iff₀ hm_pos, Real.rpow_neg (by positivity), inv_mul_eq_div,
          le_div_iff₀ (by positivity)]
        exact Nat.le_ceil X
      have hreal : C * ((Fintype.card ι : ℝ) / m) ^ θ ≤ 2⁻¹ := by
        calc C * ((Fintype.card ι : ℝ) / m) ^ θ
          _ ≤ C * ((2 * C) ^ (-(1 / θ))) ^ θ :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hnm hθ0.le) (by linarith)
          _ = C * (2 * C)⁻¹ := by
              rw [← Real.rpow_mul (by positivity), neg_mul, one_div_mul_cancel hθ0.ne',
                Real.rpow_neg_one]
          _ = 2⁻¹ := by field_simp [show C ≠ 0 by linarith]
      calc ENNReal.ofReal C * (volume (ball c r₂ \ ball c r₁) / volume (ball c r₂)) ^ θ
        _ ≤ ENNReal.ofReal C * (ENNReal.ofReal ((Fintype.card ι : ℝ) / m)) ^ θ :=
            mul_le_mul_right (ENNReal.rpow_le_rpow hvol_diff hθ0.le) _
        _ = ENNReal.ofReal (C * ((Fintype.card ι : ℝ) / m) ^ θ) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ0.le,
              ← ENNReal.ofReal_mul (by linarith)]
        _ ≤ ENNReal.ofReal 2⁻¹ := ENNReal.ofReal_le_ofReal hreal
        _ = (2 : ℝ≥0∞)⁻¹ := by rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    have hdiff_le : (volume.withDensity w) (ball c r₂ \ ball c r₁) ≤
        (2 : ℝ≥0∞)⁻¹ * (volume.withDensity w) (ball c r₂) := by
      have hwB₀ := hw.withDensity_ball_pos (Metric.measure_ball_pos volume c hr₂)
      have hwBtop := hw.withDensity_ball_lt_top (x := c) hr₂
      exact (ENNReal.div_le_iff hwB₀.ne' hwBtop.ne).mp (hsub_conc.trans hhalf)
    have hsplit : (volume.withDensity w) (ball c r₂) =
        (volume.withDensity w) (ball c r₁) + (volume.withDensity w) (ball c r₂ \ ball c r₁) := by
      rw [← measure_union disjoint_sdiff_self_right
        (measurableSet_ball.diff measurableSet_ball), union_sdiff_cancel hsub]
    have h2mul : 2 * (volume.withDensity w) (ball c r₂) ≤
        (volume.withDensity w) (ball c r₂) + 2 * (volume.withDensity w) (ball c r₁) := by
      calc 2 * (volume.withDensity w) (ball c r₂)
        _ = 2 * (volume.withDensity w) (ball c r₁) +
              2 * (volume.withDensity w) (ball c r₂ \ ball c r₁) := by rw [hsplit, mul_add]
        _ ≤ 2 * (volume.withDensity w) (ball c r₁) +
              2 * ((2 : ℝ≥0∞)⁻¹ * (volume.withDensity w) (ball c r₂)) :=
            add_le_add_right (mul_le_mul_right hdiff_le 2) _
        _ = (volume.withDensity w) (ball c r₂) + 2 * (volume.withDensity w) (ball c r₁) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul,
              add_comm]
    rw [two_mul] at h2mul
    exact (ENNReal.add_le_add_iff_left (hw.withDensity_ball_lt_top (x := c) hr₂).ne).mp h2mul
  have hind : ∀ j : ℕ, j ≤ m →
      (volume.withDensity w) (ball c ((1 + (j : ℝ) / m) * r)) ≤
        2 ^ j * (volume.withDensity w) (ball c r) := fun j hj ↦ by
    induction j with
    | zero => simp
    | succ k ih =>
      calc (volume.withDensity w) (ball c ((1 + ((k + 1 : ℕ) : ℝ) / m) * r))
        _ ≤ 2 * (volume.withDensity w) (ball c ((1 + (k : ℝ) / m) * r)) := hstep k (by omega)
        _ ≤ 2 * (2 ^ k * (volume.withDensity w) (ball c r)) := mul_le_mul_right (ih (by omega)) 2
        _ = 2 ^ (k + 1) * (volume.withDensity w) (ball c r) := by rw [pow_succ']; ring
  have h2m : (volume.withDensity w) (ball c (2 * r)) ≤
      2 ^ m * (volume.withDensity w) (ball c r) := by
    simpa [div_self hm_pos.ne', one_add_one_eq_two] using hind m le_rfl
  refine h2m.trans (mul_le_mul_left ?_ _)
  rw [show (2 : ℝ≥0∞) ^ m = ENNReal.ofReal ((2 : ℝ) ^ m) by norm_cast]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) by
    rw [Real.exp_natCast_mul, Real.exp_log two_pos]]
  refine Real.exp_le_exp.mpr ?_
  have hm_le : (m : ℝ) ≤ (5 / 4 : ℝ) * X := by
    have hm_ceil : (m : ℝ) ≤ X + 1 := (Nat.ceil_lt_add_one (by linarith : 0 ≤ X)).le
    linarith
  calc (m : ℝ) * Real.log 2 ≤ ((5 / 4 : ℝ) * X) * (3 / 4) :=
        mul_le_mul hm_le real_log_two_le_three_fourths (Real.log_nonneg one_le_two) (by linarith)
    _ ≤ X := by linarith

/-- **Parissis–Rela flat doubling (`thm:Ainfty-doubling`)** for a Fujii–Wilson $A_\infty$ weight
on `(ι → ℝ)`:
`w(ball c (2 * r)) ≤ exp(n * (4 * [w]_{A_∞}) ^ (1 + 2^(n+1) * ([w]_{A_∞} - 1))) * w(ball c r)`. -/
theorem withDensity_ball_two_mul_le_exp_fujiiWilson {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsFujiiWilsonWeight volume w) (c : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    (volume.withDensity w) (ball c (2 * r)) ≤
      ENNReal.ofReal (Real.exp ((Fintype.card ι : ℝ) *
        (4 * (fujiiWilsonConst volume w).toReal) ^
          (1 + (2 : ℝ) ^ (Fintype.card ι + 1) * ((fujiiWilsonConst volume w).toReal - 1)))) *
        (volume.withDensity w) (ball c r) := by
  rcases isEmpty_or_nonempty ι with hE | hNE
  · have hball_univ : ∀ s : ℝ, 0 < s → ball c s = univ := fun _ hs ↦ eq_univ_of_forall fun y ↦ by
      rw [Subsingleton.elim y c]; exact mem_ball_self hs
    rw [hball_univ (2 * r) (by positivity), hball_univ r hr, Fintype.card_eq_zero,
      Nat.cast_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  have h1_le_A : 1 ≤ fujiiWilsonConst volume w :=
    one_le_fujiiWilsonConst hr measure_ball_lt_top
      (hw.withDensity_ball_pos (Metric.measure_ball_pos volume c hr))
  have hA_fin : fujiiWilsonConst volume w ≠ ∞ := hw.2.2.ne
  have hA1R : 1 ≤ (fujiiWilsonConst volume w).toReal := by
    have h := ENNReal.toReal_mono hA_fin h1_le_A; simpa using h
  let C : ℝ := 2 * (fujiiWilsonConst volume w).toReal
  let θ : ℝ := 1 / (1 + 2 ^ (Fintype.card ι + 1) * ((fujiiWilsonConst volume w).toReal - 1))
  have hC : 2 ≤ C := by dsimp [C]; linarith
  have hθ0 : 0 < θ := by
    dsimp [θ]; have hδ : 0 ≤ (fujiiWilsonConst volume w).toReal - 1 := by linarith
    positivity
  have hθ1 : θ ≤ 1 := by
    dsimp [θ]; have hδ : 0 ≤ (fujiiWilsonConst volume w).toReal - 1 := by linarith
    exact div_le_one_of_le₀ (by linarith [show 0 ≤ 2 ^ (Fintype.card ι + 1) *
      ((fujiiWilsonConst volume w).toReal - 1) by positivity]) (by positivity)
  have hconc : ∀ (c' : ι → ℝ) {r' : ℝ}, 0 < r' → ∀ {E : Set (ι → ℝ)},
      MeasurableSet E → E ⊆ ball c' r' →
        (volume.withDensity w) E / (volume.withDensity w) (ball c' r') ≤
          ENNReal.ofReal C * (volume E / volume (ball c' r')) ^ θ := fun c' r' hr' E hE hEB ↦ by
    have hsub := hw.withDensity_div_le_of_subset hr' hE hEB
    refine hsub.trans_eq ?_
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hA_fin]
  have hdoub := doubling_of_subset_concentration hw hC hθ0 hθ1 hconc c hr
  simpa only [show 2 * C = 4 * (fujiiWilsonConst volume w).toReal by dsimp [C]; ring,
    show 1 / θ = 1 + (2 : ℝ) ^ (Fintype.card ι + 1) * ((fujiiWilsonConst volume w).toReal - 1) by
      dsimp [θ]; rw [one_div_one_div]] using hdoub

/-- **Hytönen–Pérez–Rela quantitative doubling** for a Fujii–Wilson $A_\infty$ weight on `(ι → ℝ)`:
`w(ball c (2 * r)) ≤ exp(n * 4 ^ (1 + 2^(n+1) * [w]_{A_∞})) * w(ball c r)`. -/
theorem withDensity_ball_two_mul_le_exp_hpr {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsFujiiWilsonWeight volume w) (c : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    (volume.withDensity w) (ball c (2 * r)) ≤
      ENNReal.ofReal (Real.exp ((Fintype.card ι : ℝ) *
        (4 : ℝ) ^ (1 + (2 : ℝ) ^ (Fintype.card ι + 1) * (fujiiWilsonConst volume w).toReal))) *
        (volume.withDensity w) (ball c r) := by
  rcases isEmpty_or_nonempty ι with hE | hNE
  · have hball_univ : ∀ s : ℝ, 0 < s → ball c s = univ := fun _ hs ↦ eq_univ_of_forall fun y ↦ by
      rw [Subsingleton.elim y c]; exact mem_ball_self hs
    rw [hball_univ (2 * r) (by positivity), hball_univ r hr, Fintype.card_eq_zero,
      Nat.cast_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  have hA0 : 0 ≤ (fujiiWilsonConst volume w).toReal := ENNReal.toReal_nonneg
  let θ : ℝ := 1 / (1 + 2 ^ (Fintype.card ι + 1) * (fujiiWilsonConst volume w).toReal)
  have hθ0 : 0 < θ := by dsimp [θ]; positivity
  have hθ1 : θ ≤ 1 := by
    dsimp [θ]
    exact div_le_one_of_le₀ (by linarith [show 0 ≤ 2 ^ (Fintype.card ι + 1) *
      (fujiiWilsonConst volume w).toReal by positivity]) (by positivity)
  have hconc : ∀ (c' : ι → ℝ) {r' : ℝ}, 0 < r' → ∀ {E : Set (ι → ℝ)},
      MeasurableSet E → E ⊆ ball c' r' →
        (volume.withDensity w) E / (volume.withDensity w) (ball c' r') ≤
          ENNReal.ofReal 2 * (volume E / volume (ball c' r')) ^ θ := fun c' r' hr' E hE hEB ↦ by
    simpa only [ENNReal.ofReal_ofNat] using hw.withDensity_div_le_of_subset_hpr hr' hE hEB
  have hdoub := doubling_of_subset_concentration hw le_rfl hθ0 hθ1 hconc c hr
  simpa only [show (2 : ℝ) * 2 = 4 by norm_num,
    show 1 / θ = 1 + (2 : ℝ) ^ (Fintype.card ι + 1) * (fujiiWilsonConst volume w).toReal by
      dsimp [θ]; rw [one_div_one_div]] using hdoub

end FlatDoubling

end MeasureTheory

end
