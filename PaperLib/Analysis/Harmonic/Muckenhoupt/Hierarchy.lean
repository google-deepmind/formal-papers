module

public import PaperLib.Analysis.Harmonic.Muckenhoupt.Defs

import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.Average

/-!
# Basic Properties, Conjugate Duality, Monotonicity, and Jones Factorization for Muckenhoupt Weights

This module establishes the foundational properties and structural hierarchy of Muckenhoupt $A_1$
and $A_p$ ($1 < p < \infty$) weights on pseudometric measure spaces: the sharp lower bound by $1$,
positive homothety invariance, constant weights, exact Hölder conjugate $A_p$–$A_{p'}$ duality, the
quantitative embedding $A_1 \subseteq A_p$, exponent monotonicity $A_p \subseteq A_q$ ($p \le q$),
and directional Jones factorization $w_1 w_2^{1 - p} \in A_p$.

## Main declarations

* `MeasureTheory.one_le_muckenhouptApChar`, `MeasureTheory.IsMuckenhouptApWith.one_le`,
  `MeasureTheory.IsMuckenhouptA1With.one_le`, `MeasureTheory.one_le_muckenhouptA1Char`: sharp
  lower bound by $1$ on spaces admitting a ball of finite positive measure.
* `MeasureTheory.muckenhouptA1Char_const_mul`, `MeasureTheory.muckenhouptApChar_const_mul`,
  `MeasureTheory.isMuckenhouptA1With_const_mul_iff`,
  `MeasureTheory.isMuckenhouptA1_const_mul_iff`,
  `MeasureTheory.isMuckenhouptApWith_const_mul_iff`,
  `MeasureTheory.isMuckenhouptAp_const_mul_iff`: positive homothety invariance.
* `MeasureTheory.isMuckenhouptA1With_const`, `MeasureTheory.isMuckenhouptA1_const`,
  `MeasureTheory.muckenhouptA1Char_const_eq_one`, `MeasureTheory.isMuckenhouptApWith_const`,
  `MeasureTheory.isMuckenhouptAp_const`, `MeasureTheory.muckenhouptApChar_const_eq_one`:
  constant-weight membership and exact unit characteristic.
* `MeasureTheory.ae_rpow_neg_one_div_sub_pos_lt_top`,
  `MeasureTheory.muckenhouptApChar_dual_of_holderConjugate`,
  `MeasureTheory.muckenhouptApChar_div_sub_dual`,
  `MeasureTheory.isMuckenhouptAp_iff_dual_of_holderConjugate`,
  `MeasureTheory.isMuckenhouptAp_iff_div_sub_dual`: Hölder conjugate $A_p$–$A_q$ duality.
* `MeasureTheory.IsMuckenhouptA1With.muckenhouptApChar_le`,
  `MeasureTheory.muckenhouptApChar_le_muckenhouptA1Char`,
  `MeasureTheory.IsMuckenhouptA1With.isMuckenhouptApWith`,
  `MeasureTheory.IsMuckenhouptA1.isMuckenhouptAp`: quantitative embedding $A_1 \subseteq A_p$.
* `MeasureTheory.muckenhouptApChar_le_of_le`,
  `MeasureTheory.IsMuckenhouptApWith.mono_exponent`,
  `MeasureTheory.IsMuckenhouptAp.mono_exponent`: exponent monotonicity $A_p \subseteq A_q$.
* `MeasureTheory.ae_mul_rpow_one_sub_pos_lt_top`,
  `MeasureTheory.muckenhouptApChar_mul_rpow_one_sub_le`,
  `MeasureTheory.IsMuckenhouptA1With.isMuckenhouptApWith_mul_rpow_one_sub`,
  `MeasureTheory.IsMuckenhouptA1With.isMuckenhouptAp_mul_rpow_one_sub`,
  `MeasureTheory.IsMuckenhouptA1.isMuckenhouptAp_mul_rpow_one_sub`: directional Jones factorization
  $w_1 w_2^{1 - p} \in A_p$.
-/

@[expose] public section

open Filter Metric Set
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Lower Bound, Positive Homothety Invariance, and Constant Weights
(`prop:harmonic-muckenhoupt-basic`) -/

section BasicProperties

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

omit [PseudoMetricSpace X] in
private lemma setLAverage_pos_of_ae_pos {μ : Measure X} {s : Set X} (hs0 : μ s ≠ 0)
    (hstop : μ s ≠ ∞) {w : X → ℝ≥0∞} (hwm : AEMeasurable w (μ.restrict s))
    (hw : ∀ᵐ x ∂μ.restrict s, 0 < w x) :
    0 < ⨍⁻ z in s, w z ∂μ := by
  have hν : NeZero (μ.restrict s) := ⟨Measure.measure_univ_ne_zero.mp (by simpa using hs0)⟩
  rw [setLAverage_eq]
  refine ENNReal.div_pos (fun hint0 ↦ ?_) hstop
  obtain ⟨y, hy0, hypos⟩ := (((lintegral_eq_zero_iff' hwm).mp hint0).and hw).exists
  exact hypos.ne' hy0

omit [PseudoMetricSpace X] in
private lemma one_le_mul_setLAverage_rpow {μ : Measure X} {s : Set X} {p : ℝ} (hp : 1 < p)
    (hs0 : μ s ≠ 0) (hstop : μ s ≠ ∞) {w : X → ℝ≥0∞} (hwm : AEMeasurable w (μ.restrict s))
    (hw : ∀ᵐ x ∂μ.restrict s, 0 < w x ∧ w x < ∞) :
    1 ≤ (⨍⁻ z in s, w z ∂μ) * (⨍⁻ y in s, w y ^ (-1 / (p - 1)) ∂μ) ^ (p - 1) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  set ν : Measure X := (μ s)⁻¹ • μ.restrict s
  have hν_univ : ν univ = 1 := by simp [ν, ENNReal.inv_mul_cancel hs0 hstop]
  have hwm_ν : AEMeasurable w ν := hwm.mono_ac Measure.smul_absolutelyContinuous
  have hw_ν : ∀ᵐ x ∂ν, 0 < w x ∧ w x < ∞ :=
    Measure.smul_absolutelyContinuous (c := (μ s)⁻¹) (μ := μ.restrict s) hw
  set q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hae : (fun z ↦ w z ^ (1 / p) * w z ^ (-1 / p)) =ᵐ[ν] fun _ ↦ (1 : ℝ≥0∞) := by
    filter_upwards [hw_ν] with z hz
    rw [← ENNReal.rpow_add _ _ hz.1.ne' hz.2.ne, show 1 / p + -1 / p = 0 by ring,
      ENNReal.rpow_zero]
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq
    (f := fun x ↦ w x ^ (1 / p)) (g := fun x ↦ w x ^ (-1 / p))
    (hwm_ν.pow_const _) (hwm_ν.pow_const _)
  have hfg : ∫⁻ z, ((fun x ↦ w x ^ (1 / p)) * (fun x ↦ w x ^ (-1 / p))) z ∂ν = 1 := by
    simpa [lintegral_const, hν_univ] using lintegral_congr_ae hae
  have hf_eq : (fun a ↦ (w a ^ (1 / p)) ^ p) = w := by
    ext a; rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  have hg_eq : (fun a ↦ (w a ^ (-1 / p)) ^ q) = fun a ↦ w a ^ (-1 / (p - 1)) := by
    ext a; rw [← ENNReal.rpow_mul]; congr 1; dsimp [q]; field_simp
  rw [hfg, hf_eq, hg_eq] at hhold
  have hrpow := ENNReal.rpow_le_rpow hhold hp0.le
  rw [ENNReal.one_rpow, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one, one_div_mul_eq_div,
    hpq.div_conj_eq_sub_one] at hrpow
  simpa only [setLAverage_eq', ν] using hrpow

/-- Lower bound by $1$ for `muckenhouptApChar`: if `1 < p`, `w` is `μ`-almost everywhere measurable
with `0 < w < ∞` `μ`-almost everywhere, and there exists an open ball of finite positive measure,
then `1 ≤ muckenhouptApChar μ p w`. -/
theorem one_le_muckenhouptApChar {μ : Measure X} {p : ℝ} (hp : 1 < p) {w : X → ℝ≥0∞}
    (hwm : AEMeasurable w μ) (hw : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞)
    (hB : ∃ (x₀ : X) (r₀ : ℝ), 0 < r₀ ∧ μ (ball x₀ r₀) ≠ 0 ∧ μ (ball x₀ r₀) ≠ ∞) :
    1 ≤ muckenhouptApChar μ p w := by
  obtain ⟨x₀, r₀, hr₀, h0, htop⟩ := hB
  exact (one_le_mul_setLAverage_rpow hp h0 htop hwm.restrict (ae_restrict_of_ae hw)).trans
    (mul_setLAverage_rpow_le_muckenhouptApChar p w hr₀ h0 htop)

/-- Lower bound `1 ≤ K` for `IsMuckenhouptApWith μ p K w` whenever `1 < p`, `w` is `μ`-almost
everywhere measurable, and an open ball of finite positive measure exists. -/
theorem IsMuckenhouptApWith.one_le {μ : Measure X} {p : ℝ} {K : ℝ≥0} {w : X → ℝ≥0∞}
    (h : IsMuckenhouptApWith μ p K w) (hp : 1 < p) (hwm : AEMeasurable w μ)
    (hB : ∃ (x₀ : X) (r₀ : ℝ), 0 < r₀ ∧ μ (ball x₀ r₀) ≠ 0 ∧ μ (ball x₀ r₀) ≠ ∞) :
    1 ≤ K :=
  ENNReal.coe_le_coe.mp <| (one_le_muckenhouptApChar hp hwm h.1 hB).trans h.2

/-- Lower bound `1 ≤ K` for `IsMuckenhouptA1With μ K w` whenever `w` is `μ`-almost everywhere
measurable and an open ball of finite positive measure exists. -/
theorem IsMuckenhouptA1With.one_le {μ : Measure X} {K : ℝ≥0} {w : X → ℝ≥0∞}
    (h : IsMuckenhouptA1With μ K w) (hwm : AEMeasurable w μ)
    (hB : ∃ (x₀ : X) (r₀ : ℝ), 0 < r₀ ∧ μ (ball x₀ r₀) ≠ 0 ∧ μ (ball x₀ r₀) ≠ ∞) :
    1 ≤ K := by
  obtain ⟨x₀, r₀, hr₀, h0, htop⟩ := hB
  set B := ball x₀ r₀
  have hν : NeZero (μ.restrict B) := ⟨Measure.measure_univ_ne_zero.mp (by simpa [B] using h0)⟩
  set A := ⨍⁻ z in B, w z ∂μ
  have hA0 : A ≠ 0 := (setLAverage_pos_of_ae_pos h0 htop hwm.restrict
    ((ae_restrict_of_ae h.1).mono fun _ hx ↦ hx.1)).ne'
  obtain ⟨y, hyK, hyw⟩ := ((h.2 x₀ r₀ hr₀ h0 htop).and (ae_restrict_of_ae h.1)).exists
  have hAtop : A ≠ ∞ := (hyK.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hyw.2)).ne
  have hAKA : 1 * A ≤ (K : ℝ≥0∞) * A := by
    calc 1 * A = ⨍⁻ _ in B, A ∂μ := by rw [one_mul, setLAverage_const h0 htop]
      _ ≤ ⨍⁻ y in B, (K : ℝ≥0∞) * w y ∂μ := laverage_mono_ae (h.2 x₀ r₀ hr₀ h0 htop)
      _ = (K : ℝ≥0∞) * A := TauCeti.laverage_const_mul ENNReal.coe_ne_top w
  exact ENNReal.coe_le_coe.mp ((ENNReal.mul_le_mul_iff_left hA0 hAtop).mp hAKA)

/-- Lower bound by $1$ for `muckenhouptA1Char`: if `w` is `μ`-almost everywhere measurable with
`0 < w < ∞` `μ`-almost everywhere and an open ball of finite positive measure exists, then
`1 ≤ muckenhouptA1Char μ w`. -/
theorem one_le_muckenhouptA1Char {μ : Measure X} {w : X → ℝ≥0∞} (hwm : AEMeasurable w μ)
    (hw : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞)
    (hB : ∃ (x₀ : X) (r₀ : ℝ), 0 < r₀ ∧ μ (ball x₀ r₀) ≠ 0 ∧ μ (ball x₀ r₀) ≠ ∞) :
    1 ≤ muckenhouptA1Char μ w := by
  rcases eq_or_ne (muckenhouptA1Char μ w) ∞ with htop | htop
  · simp [htop]
  have hA1 : IsMuckenhouptA1With μ (muckenhouptA1Char μ w).toNNReal w := by
    rw [isMuckenhouptA1With_iff_muckenhouptA1Char_le, ENNReal.coe_toNNReal htop]
    exact ⟨hw, le_rfl⟩
  exact (ENNReal.coe_le_coe.mpr (hA1.one_le hwm hB)).trans_eq (ENNReal.coe_toNNReal htop)

/-- Positive homothety invariance of `muckenhouptA1Char` under scaling by `c : ℝ≥0` (`c ≠ 0`). -/
theorem muckenhouptA1Char_const_mul (μ : Measure X) {c : ℝ≥0} (hc : c ≠ 0) (w : X → ℝ≥0∞) :
    muckenhouptA1Char μ (fun x ↦ (c : ℝ≥0∞) * w x) = muckenhouptA1Char μ w := by
  have hc0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc
  have hctop : (c : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  rw [muckenhouptA1Char_def, muckenhouptA1Char_def]
  congr 1; ext K
  refine forall₅_congr fun x r _ _ _ ↦ eventually_congr <| .of_forall fun y ↦ ?_
  rw [TauCeti.laverage_const_mul hctop, mul_left_comm K (c : ℝ≥0∞) (w y),
    ENNReal.mul_le_mul_iff_right hc0 hctop]

/-- Positive homothety invariance of `muckenhouptApChar` (`1 < p`) under scaling by `c : ℝ≥0`
(`c ≠ 0`). -/
theorem muckenhouptApChar_const_mul (μ : Measure X) {p : ℝ} (hp : 1 < p) {c : ℝ≥0} (hc : c ≠ 0)
    (w : X → ℝ≥0∞) :
    muckenhouptApChar μ p (fun x ↦ (c : ℝ≥0∞) * w x) = muckenhouptApChar μ p w := by
  have hc0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc
  have hctop : (c : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set s : ℝ := -1 / (p - 1)
  have hmul_rpow (y : X) : ((c : ℝ≥0∞) * w y) ^ s = (c : ℝ≥0∞) ^ s * w y ^ s := by
    simp [ENNReal.mul_rpow_eq_ite, hc0, hctop]
  have hcs_top : (c : ℝ≥0∞) ^ s ≠ ∞ := ENNReal.rpow_ne_top_of_ne_zero hc0 hctop
  have hc_cancel : (c : ℝ≥0∞) * ((c : ℝ≥0∞) ^ s) ^ (p - 1) = 1 := by
    rw [← ENNReal.rpow_mul, show s * (p - 1) = -1 by dsimp [s]; field_simp,
      ENNReal.rpow_neg_one, ENNReal.mul_inv_cancel hc0 hctop]
  rw [muckenhouptApChar_def, muckenhouptApChar_def]
  refine iSup_congr fun x ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦
    iSup_congr fun _ ↦ ?_
  have havg_s : ⨍⁻ y in ball x r, ((c : ℝ≥0∞) * w y) ^ (-1 / (p - 1)) ∂μ =
      (c : ℝ≥0∞) ^ s * ⨍⁻ y in ball x r, w y ^ s ∂μ := by
    change ⨍⁻ y in ball x r, ((c : ℝ≥0∞) * w y) ^ s ∂μ = _
    simp_rw [hmul_rpow]
    exact TauCeti.laverage_const_mul hcs_top _
  rw [TauCeti.laverage_const_mul hctop, havg_s, ENNReal.mul_rpow_of_nonneg _ _ hp1.le]
  calc (c : ℝ≥0∞) * (⨍⁻ z in ball x r, w z ∂μ) *
        (((c : ℝ≥0∞) ^ s) ^ (p - 1) * (⨍⁻ y in ball x r, w y ^ s ∂μ) ^ (p - 1))
    _ = ((c : ℝ≥0∞) * ((c : ℝ≥0∞) ^ s) ^ (p - 1)) *
        ((⨍⁻ z in ball x r, w z ∂μ) * (⨍⁻ y in ball x r, w y ^ s ∂μ) ^ (p - 1)) := by ring
    _ = (⨍⁻ z in ball x r, w z ∂μ) * (⨍⁻ y in ball x r, w y ^ s ∂μ) ^ (p - 1) := by
        rw [hc_cancel, one_mul]

private lemma pos_lt_top_const_mul_iff {c : ℝ≥0} (hc : c ≠ 0) (t : ℝ≥0∞) :
    (0 < (c : ℝ≥0∞) * t ∧ (c : ℝ≥0∞) * t < ∞) ↔ (0 < t ∧ t < ∞) := by
  simp only [ENNReal.mul_pos_iff, ENNReal.mul_lt_top_iff,
    ENNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc), ENNReal.coe_lt_top, ENNReal.coe_eq_zero, hc,
    true_and, false_or]
  exact ⟨fun ⟨ht, h⟩ ↦ ⟨ht, h.resolve_right ht.ne'⟩, fun ⟨ht, hlt⟩ ↦ ⟨ht, .inl hlt⟩⟩

/-- Positive homothety invariance of `IsMuckenhouptA1With`. -/
theorem isMuckenhouptA1With_const_mul_iff {μ : Measure X} {K c : ℝ≥0} (hc : c ≠ 0)
    {w : X → ℝ≥0∞} :
    IsMuckenhouptA1With μ K (fun x ↦ (c : ℝ≥0∞) * w x) ↔ IsMuckenhouptA1With μ K w := by
  rw [isMuckenhouptA1With_iff_muckenhouptA1Char_le,
    isMuckenhouptA1With_iff_muckenhouptA1Char_le, muckenhouptA1Char_const_mul μ hc]
  simp_rw [pos_lt_top_const_mul_iff hc]

/-- Positive homothety invariance of `IsMuckenhouptA1`. -/
theorem isMuckenhouptA1_const_mul_iff {μ : Measure X} {c : ℝ≥0} (hc : c ≠ 0) {w : X → ℝ≥0∞} :
    IsMuckenhouptA1 μ (fun x ↦ (c : ℝ≥0∞) * w x) ↔ IsMuckenhouptA1 μ w :=
  exists_congr fun _ ↦ isMuckenhouptA1With_const_mul_iff hc

/-- Positive homothety invariance of `IsMuckenhouptApWith` (`1 < p`). -/
theorem isMuckenhouptApWith_const_mul_iff {μ : Measure X} {p : ℝ} (hp : 1 < p) {K c : ℝ≥0}
    (hc : c ≠ 0) {w : X → ℝ≥0∞} :
    IsMuckenhouptApWith μ p K (fun x ↦ (c : ℝ≥0∞) * w x) ↔ IsMuckenhouptApWith μ p K w := by
  rw [isMuckenhouptApWith_iff, isMuckenhouptApWith_iff, muckenhouptApChar_const_mul μ hp hc]
  simp_rw [pos_lt_top_const_mul_iff hc]

/-- Positive homothety invariance of `IsMuckenhouptAp` (`1 < p`). -/
theorem isMuckenhouptAp_const_mul_iff {μ : Measure X} {p : ℝ} (hp : 1 < p) {c : ℝ≥0}
    (hc : c ≠ 0) {w : X → ℝ≥0∞} :
    IsMuckenhouptAp μ p (fun x ↦ (c : ℝ≥0∞) * w x) ↔ IsMuckenhouptAp μ p w := by
  rw [isMuckenhouptAp_iff, isMuckenhouptAp_iff, muckenhouptApChar_const_mul μ hp hc]
  simp_rw [pos_lt_top_const_mul_iff hc]

/-- Every positive finite constant weight `fun _ ↦ (c : ℝ≥0∞)` (`c ≠ 0`) satisfies
`IsMuckenhouptA1With μ 1`. -/
theorem isMuckenhouptA1With_const (μ : Measure X) {c : ℝ≥0} (hc : c ≠ 0) :
    IsMuckenhouptA1With μ 1 (fun _ ↦ (c : ℝ≥0∞)) := by
  refine ⟨.of_forall fun _ ↦ ⟨ENNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc), ENNReal.coe_lt_top⟩,
    fun x r _ h0 htop ↦ .of_forall fun _ ↦ ?_⟩
  rw [setLAverage_const h0 htop, ENNReal.coe_one, one_mul]

/-- Every positive finite constant weight `fun _ ↦ (c : ℝ≥0∞)` (`c ≠ 0`) belongs to $A_1(\mu)$. -/
theorem isMuckenhouptA1_const (μ : Measure X) {c : ℝ≥0} (hc : c ≠ 0) :
    IsMuckenhouptA1 μ (fun _ ↦ (c : ℝ≥0∞)) :=
  (isMuckenhouptA1With_const μ hc).isMuckenhouptA1

/-- Exact value `muckenhouptA1Char μ (fun _ ↦ (c : ℝ≥0∞)) = 1` when `c ≠ 0` and an open ball of
finite positive measure exists. -/
theorem muckenhouptA1Char_const_eq_one {μ : Measure X} {c : ℝ≥0} (hc : c ≠ 0)
    (hB : ∃ (x₀ : X) (r₀ : ℝ), 0 < r₀ ∧ μ (ball x₀ r₀) ≠ 0 ∧ μ (ball x₀ r₀) ≠ ∞) :
    muckenhouptA1Char μ (fun _ ↦ (c : ℝ≥0∞)) = 1 :=
  le_antisymm (isMuckenhouptA1With_const μ hc).muckenhouptA1Char_le
    (one_le_muckenhouptA1Char aemeasurable_const (isMuckenhouptA1With_const μ hc).1 hB)

/-- Every positive finite constant weight `fun _ ↦ (c : ℝ≥0∞)` (`c ≠ 0`) satisfies
`IsMuckenhouptApWith μ p 1` for `1 < p`. -/
theorem isMuckenhouptApWith_const (μ : Measure X) {p : ℝ} (hp : 1 < p) {c : ℝ≥0} (hc : c ≠ 0) :
    IsMuckenhouptApWith μ p 1 (fun _ ↦ (c : ℝ≥0∞)) := by
  refine ⟨(isMuckenhouptA1With_const μ hc).1, ?_⟩
  have h1 : (fun _ : X ↦ (c : ℝ≥0∞)) = fun x ↦ (c : ℝ≥0∞) * (fun _ ↦ (1 : ℝ≥0∞)) x := by
    ext x; simp
  rw [h1, muckenhouptApChar_const_mul μ hp hc]
  refine muckenhouptApChar_le_iff.mpr fun x r _ h0 htop ↦ ?_
  rw [ENNReal.one_rpow, setLAverage_const h0 htop, ENNReal.one_rpow, mul_one, ENNReal.coe_one]

/-- Every positive finite constant weight `fun _ ↦ (c : ℝ≥0∞)` (`c ≠ 0`) belongs to $A_p(\mu)$ for
`1 < p`. -/
theorem isMuckenhouptAp_const (μ : Measure X) {p : ℝ} (hp : 1 < p) {c : ℝ≥0} (hc : c ≠ 0) :
    IsMuckenhouptAp μ p (fun _ ↦ (c : ℝ≥0∞)) :=
  (isMuckenhouptApWith_const μ hp hc).isMuckenhouptAp

/-- Exact value `muckenhouptApChar μ p (fun _ ↦ (c : ℝ≥0∞)) = 1` when `1 < p`, `c ≠ 0`, and an
open ball of finite positive measure exists. -/
theorem muckenhouptApChar_const_eq_one {μ : Measure X} {p : ℝ} (hp : 1 < p) {c : ℝ≥0}
    (hc : c ≠ 0)
    (hB : ∃ (x₀ : X) (r₀ : ℝ), 0 < r₀ ∧ μ (ball x₀ r₀) ≠ 0 ∧ μ (ball x₀ r₀) ≠ ∞) :
    muckenhouptApChar μ p (fun _ ↦ (c : ℝ≥0∞)) = 1 :=
  le_antisymm (isMuckenhouptApWith_const μ hp hc).2
    (one_le_muckenhouptApChar hp aemeasurable_const (isMuckenhouptA1With_const μ hc).1 hB)

end BasicProperties

/-! ### 2. Conjugate Duality, `A₁` Embedding, Monotonicity, and Jones Factorization
(`thm:harmonic-muckenhoupt-hierarchy`) -/

section Hierarchy

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

private lemma rpow_le_rpow_neg_mul_of_le_mul {A K t : ℝ≥0∞} (hK0 : K ≠ 0) (hKtop : K ≠ ∞)
    (h : A ≤ K * t) {s : ℝ} (hs : s < 0) :
    t ^ s ≤ K ^ (-s) * A ^ s := by
  rw [ENNReal.rpow_neg, ← ENNReal.mul_le_iff_le_inv
    (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hK0) hKtop).ne'
    (ENNReal.rpow_ne_top_of_ne_zero hK0 hKtop)]
  simpa [ENNReal.mul_rpow_eq_ite, hK0, hKtop] using ENNReal.rpow_le_rpow_of_nonpos h hs.le

omit [PseudoMetricSpace X] in
/-- Almost-everywhere positivity and finiteness equivalence between `w` and the conjugate weight
`fun x ↦ w x ^ (-1 / (p - 1))` for `1 < p`. -/
theorem ae_rpow_neg_one_div_sub_pos_lt_top {μ : Measure X} {p : ℝ} (hp : 1 < p)
    {w : X → ℝ≥0∞} :
    (∀ᵐ x ∂μ, 0 < w x ^ (-1 / (p - 1)) ∧ w x ^ (-1 / (p - 1)) < ∞) ↔
      (∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) := by
  have hs : -1 / (p - 1) < 0 := div_neg_of_neg_of_pos neg_one_lt_zero (sub_pos.mpr hp)
  refine eventually_congr (.of_forall fun x ↦ ?_)
  simp [pos_iff_ne_zero, lt_top_iff_ne_top, ENNReal.rpow_eq_zero_iff, ENNReal.rpow_eq_top_iff,
    hs, hs.not_gt, and_comm]

/-- Exact Hölder conjugate $A_p$–$A_q$ characteristic identity (`p.HolderConjugate q`): for any
weight `w` with `0 < w < ∞` `μ`-almost everywhere and `σ x = w x ^ (-1 / (p - 1))`,
`muckenhouptApChar μ q σ = (muckenhouptApChar μ p w) ^ (1 / (p - 1))`. -/
theorem muckenhouptApChar_dual_of_holderConjugate {μ : Measure X} {p q : ℝ}
    (hpq : p.HolderConjugate q) {w : X → ℝ≥0∞} (hw : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) :
    muckenhouptApChar μ q (fun x ↦ w x ^ (-1 / (p - 1))) =
      muckenhouptApChar μ p w ^ (1 / (p - 1)) := by
  have hp1 : 0 < p - 1 := hpq.sub_one_pos
  have hq1 : 0 < q - 1 := hpq.symm.sub_one_pos
  have hs : 0 < 1 / (p - 1) := one_div_pos.mpr hp1
  have hpq_mul : (p - 1) * (q - 1) = 1 := by nlinarith [hpq.mul_eq_add]
  have hq_sub : q - 1 = 1 / (p - 1) := by field_simp [hp1.ne']; linarith
  have hexp_mul : (-1 / (p - 1)) * (-1 / (q - 1)) = 1 := by
    field_simp [hp1.ne', hq1.ne']; linarith
  rw [muckenhouptApChar_def, muckenhouptApChar_def]
  simp_rw [ENNReal.iSup_rpow_of_pos hs]
  refine iSup_congr fun x ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦
    iSup_congr fun _ ↦ ?_
  have hdual_ae :
      (fun y ↦ (w y ^ (-1 / (p - 1))) ^ (-1 / (q - 1))) =ᵐ[μ.restrict (ball x r)] w := by
    filter_upwards [ae_restrict_of_ae hw] with y _
    rw [← ENNReal.rpow_mul, hexp_mul, ENNReal.rpow_one]
  rw [laverage_congr hdual_ae, hq_sub, ENNReal.mul_rpow_of_nonneg _ _ hs.le,
    ← ENNReal.rpow_mul, mul_one_div_cancel hp1.ne', ENNReal.rpow_one, mul_comm]

/-- Explicit conjugate-exponent `p / (p - 1)` specialization of
`muckenhouptApChar_dual_of_holderConjugate` (`1 < p`). -/
theorem muckenhouptApChar_div_sub_dual {μ : Measure X} {p : ℝ} (hp : 1 < p) {w : X → ℝ≥0∞}
    (hw : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) :
    muckenhouptApChar μ (p / (p - 1)) (fun x ↦ w x ^ (-1 / (p - 1))) =
      muckenhouptApChar μ p w ^ (1 / (p - 1)) :=
  muckenhouptApChar_dual_of_holderConjugate
    ((Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl) hw

/-- Two-way Hölder conjugate weight duality (`p.HolderConjugate q`):
`w ∈ A_p(μ)` if and only if `fun x ↦ w x ^ (-1 / (p - 1)) ∈ A_q(μ)`. -/
theorem isMuckenhouptAp_iff_dual_of_holderConjugate {μ : Measure X} {p q : ℝ}
    (hpq : p.HolderConjugate q) {w : X → ℝ≥0∞} :
    IsMuckenhouptAp μ p w ↔ IsMuckenhouptAp μ q (fun x ↦ w x ^ (-1 / (p - 1))) := by
  have hs : 0 < 1 / (p - 1) := one_div_pos.mpr hpq.sub_one_pos
  rw [isMuckenhouptAp_iff, isMuckenhouptAp_iff, ae_rpow_neg_one_div_sub_pos_lt_top hpq.lt]
  refine and_congr_right fun hw ↦ ?_
  rw [muckenhouptApChar_dual_of_holderConjugate hpq hw, ENNReal.rpow_lt_top_iff_of_pos hs]

/-- Two-way conjugate weight duality at `p / (p - 1)` (`1 < p`):
`w ∈ A_p(μ)` if and only if `fun x ↦ w x ^ (-1 / (p - 1)) ∈ A_{p / (p - 1)}(μ)`. -/
theorem isMuckenhouptAp_iff_div_sub_dual {μ : Measure X} {p : ℝ} (hp : 1 < p)
    {w : X → ℝ≥0∞} :
    IsMuckenhouptAp μ p w ↔ IsMuckenhouptAp μ (p / (p - 1)) (fun x ↦ w x ^ (-1 / (p - 1))) :=
  isMuckenhouptAp_iff_dual_of_holderConjugate
    ((Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl)

/-- Quantitative embedding of $A_1(\mu)$ into $A_p(\mu)$ (`1 < p`): if `IsMuckenhouptA1With μ K w`,
then `muckenhouptApChar μ p w ≤ K`. -/
theorem IsMuckenhouptA1With.muckenhouptApChar_le {μ : Measure X} {K : ℝ≥0} {w : X → ℝ≥0∞}
    (h : IsMuckenhouptA1With μ K w) {p : ℝ} (hp : 1 < p) :
    muckenhouptApChar μ p w ≤ K := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set s : ℝ := -1 / (p - 1)
  have hs_neg : s < 0 := div_neg_of_neg_of_pos neg_one_lt_zero hp1
  refine muckenhouptApChar_le_iff.mpr fun x r hr h0 htop ↦ ?_
  set B := ball x r
  have hν : NeZero (μ.restrict B) := ⟨Measure.measure_univ_ne_zero.mp (by simpa [B] using h0)⟩
  set A := ⨍⁻ z in B, w z ∂μ
  rcases eq_or_ne A 0 with hA0 | hA0
  · simp [hA0]
  obtain ⟨y₀, hy₀K, hy₀w⟩ := ((h.2 x r hr h0 htop).and (ae_restrict_of_ae h.1)).exists
  have hAtop : A ≠ ∞ := (hy₀K.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hy₀w.2)).ne
  have hK0 : (K : ℝ≥0∞) ≠ 0 := fun hzero ↦ hA0 (nonpos_iff_eq_zero.mp (by simpa [hzero] using hy₀K))
  have hae_inv : ∀ᵐ y ∂μ.restrict B, w y ^ s ≤ (K : ℝ≥0∞) ^ (1 / (p - 1)) * A ^ s := by
    filter_upwards [h.2 x r hr h0 htop] with y hy
    simpa [s, neg_div] using rpow_le_rpow_neg_mul_of_le_mul hK0 ENNReal.coe_ne_top hy hs_neg
  have havg_le : ⨍⁻ y in B, w y ^ s ∂μ ≤ (K : ℝ≥0∞) ^ (1 / (p - 1)) * A ^ s :=
    (laverage_mono_ae hae_inv).trans_eq (setLAverage_const h0 htop _)
  have hrpow_le : (⨍⁻ y in B, w y ^ s ∂μ) ^ (p - 1) ≤ (K : ℝ≥0∞) * A⁻¹ := by
    calc (⨍⁻ y in B, w y ^ s ∂μ) ^ (p - 1)
      _ ≤ ((K : ℝ≥0∞) ^ (1 / (p - 1)) * A ^ s) ^ (p - 1) := ENNReal.rpow_le_rpow havg_le hp1.le
      _ = (K : ℝ≥0∞) * A⁻¹ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp1.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            one_div_mul_cancel hp1.ne', ENNReal.rpow_one,
            show s * (p - 1) = -1 by dsimp [s]; field_simp, ENNReal.rpow_neg_one]
  calc A * (⨍⁻ y in B, w y ^ s ∂μ) ^ (p - 1)
    _ ≤ A * ((K : ℝ≥0∞) * A⁻¹) := mul_le_mul_right hrpow_le A
    _ = K := by rw [mul_left_comm A, ENNReal.mul_inv_cancel hA0 hAtop, mul_one]

/-- Characteristic comparison `[w]_{A_p(μ)} ≤ [w]_{A_1(μ)}` for every `1 < p` and weight `w`
satisfying `0 < w < ∞` `μ`-almost everywhere. -/
theorem muckenhouptApChar_le_muckenhouptA1Char {μ : Measure X} {w : X → ℝ≥0∞}
    (hw : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) {p : ℝ} (hp : 1 < p) :
    muckenhouptApChar μ p w ≤ muckenhouptA1Char μ w := by
  rcases eq_or_ne (muckenhouptA1Char μ w) ∞ with htop | htop
  · simp [htop]
  have hA1 : IsMuckenhouptA1With μ (muckenhouptA1Char μ w).toNNReal w := by
    rw [isMuckenhouptA1With_iff_muckenhouptA1Char_le, ENNReal.coe_toNNReal htop]
    exact ⟨hw, le_rfl⟩
  exact (hA1.muckenhouptApChar_le hp).trans_eq (ENNReal.coe_toNNReal htop)

/-- Embedding `IsMuckenhouptA1With μ K w → IsMuckenhouptApWith μ p K w` for `1 < p`. -/
theorem IsMuckenhouptA1With.isMuckenhouptApWith {μ : Measure X} {K : ℝ≥0} {w : X → ℝ≥0∞}
    (h : IsMuckenhouptA1With μ K w) {p : ℝ} (hp : 1 < p) :
    IsMuckenhouptApWith μ p K w :=
  ⟨h.1, h.muckenhouptApChar_le hp⟩

/-- Class inclusion $A_1(\mu) \subseteq A_p(\mu)$ for every `1 < p`. -/
theorem IsMuckenhouptA1.isMuckenhouptAp {μ : Measure X} {w : X → ℝ≥0∞}
    (h : IsMuckenhouptA1 μ w) {p : ℝ} (hp : 1 < p) :
    IsMuckenhouptAp μ p w :=
  let ⟨_, hK⟩ := h
  (hK.isMuckenhouptApWith hp).isMuckenhouptAp

/-- Exponent monotonicity of `muckenhouptApChar`: for `1 < p ≤ q` and any `w : X → ℝ≥0∞`,
`muckenhouptApChar μ q w ≤ muckenhouptApChar μ p w`. -/
theorem muckenhouptApChar_le_of_le (μ : Measure X) {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    (w : X → ℝ≥0∞) :
    muckenhouptApChar μ q w ≤ muckenhouptApChar μ p w := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq1 : 0 < q - 1 := sub_pos.mpr (hp.trans_le hpq)
  set r : ℝ := (q - 1) / (p - 1)
  have hr1 : 1 ≤ r := (one_le_div hp1).mpr (sub_le_sub_right hpq 1)
  refine muckenhouptApChar_le_iff.mpr fun x R hR h0 htop ↦ ?_
  refine (mul_le_mul_right ?_ (⨍⁻ z in ball x R, w z ∂μ)).trans
    (mul_setLAverage_rpow_le_muckenhouptApChar p w hR h0 htop)
  have hjensen := TauCeti.rpow_laverage_le_laverage_rpow (μ := μ.restrict (ball x R))
    (u := fun y ↦ w y ^ (-1 / (q - 1))) hr1
  have hu_eq : (fun y ↦ (w y ^ (-1 / (q - 1))) ^ r) = fun y ↦ w y ^ (-1 / (p - 1)) := by
    ext y; rw [← ENNReal.rpow_mul]; congr 1; dsimp [r]; field_simp [hp1.ne', hq1.ne']
  rw [hu_eq] at hjensen
  have hrpow := ENNReal.rpow_le_rpow hjensen hp1.le
  rwa [← ENNReal.rpow_mul, div_mul_cancel₀ _ hp1.ne'] at hrpow

/-- Monotonicity of `IsMuckenhouptApWith` in the exponent (`1 < p ≤ q`). -/
theorem IsMuckenhouptApWith.mono_exponent {μ : Measure X} {p q : ℝ} {K : ℝ≥0} {w : X → ℝ≥0∞}
    (h : IsMuckenhouptApWith μ p K w) (hp : 1 < p) (hpq : p ≤ q) :
    IsMuckenhouptApWith μ q K w :=
  ⟨h.1, (muckenhouptApChar_le_of_le μ hp hpq w).trans h.2⟩

/-- Class inclusion $A_p(\mu) \subseteq A_q(\mu)$ for `1 < p ≤ q`. -/
theorem IsMuckenhouptAp.mono_exponent {μ : Measure X} {p q : ℝ} {w : X → ℝ≥0∞}
    (h : IsMuckenhouptAp μ p w) (hp : 1 < p) (hpq : p ≤ q) :
    IsMuckenhouptAp μ q w :=
  ⟨h.1, (muckenhouptApChar_le_of_le μ hp hpq w).trans_lt h.2⟩

omit [PseudoMetricSpace X] in
/-- Almost-everywhere positivity and finiteness of the Jones factored weight
`fun x ↦ w₁ x * w₂ x ^ (1 - p)` when `w₁` and `w₂` are almost everywhere positive and finite. -/
theorem ae_mul_rpow_one_sub_pos_lt_top {μ : Measure X} {w₁ w₂ : X → ℝ≥0∞}
    (hw₁ : ∀ᵐ x ∂μ, 0 < w₁ x ∧ w₁ x < ∞) (hw₂ : ∀ᵐ x ∂μ, 0 < w₂ x ∧ w₂ x < ∞) (p : ℝ) :
    ∀ᵐ x ∂μ, 0 < w₁ x * w₂ x ^ (1 - p) ∧ w₁ x * w₂ x ^ (1 - p) < ∞ := by
  filter_upwards [hw₁, hw₂] with x hx₁ hx₂
  have hpos₂ : 0 < w₂ x ^ (1 - p) := ENNReal.rpow_pos hx₂.1 hx₂.2.ne
  exact ⟨ENNReal.mul_pos hx₁.1.ne' hpos₂.ne',
    ENNReal.mul_lt_top hx₁.2 (ENNReal.rpow_ne_top_of_ne_zero hx₂.1.ne' hx₂.2.ne).lt_top⟩

/-- Directional Jones factorization bound: if `IsMuckenhouptA1With μ K₁ w₁`,
`IsMuckenhouptA1With μ K₂ w₂`, `w₁` is `μ`-almost everywhere measurable, and `1 < p`, then
`muckenhouptApChar μ p (fun x ↦ w₁ x * w₂ x ^ (1 - p)) ≤ K₁ * K₂ ^ (p - 1)`. -/
theorem muckenhouptApChar_mul_rpow_one_sub_le {μ : Measure X} {K₁ K₂ : ℝ≥0}
    {w₁ w₂ : X → ℝ≥0∞} (hw₁ : IsMuckenhouptA1With μ K₁ w₁) (hw₂ : IsMuckenhouptA1With μ K₂ w₂)
    (hw₁m : AEMeasurable w₁ μ) {p : ℝ} (hp : 1 < p) :
    muckenhouptApChar μ p (fun x ↦ w₁ x * w₂ x ^ (1 - p)) ≤
      (K₁ : ℝ≥0∞) * (K₂ : ℝ≥0∞) ^ (p - 1) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set s : ℝ := -1 / (p - 1)
  have hs_neg : s < 0 := div_neg_of_neg_of_pos neg_one_lt_zero hp1
  have h1p_neg : 1 - p < 0 := by linarith
  refine muckenhouptApChar_le_iff.mpr fun x r hr h0 htop ↦ ?_
  set B := ball x r
  have hν : NeZero (μ.restrict B) := ⟨Measure.measure_univ_ne_zero.mp (by simpa [B] using h0)⟩
  set A₁ := ⨍⁻ z in B, w₁ z ∂μ
  set A₂ := ⨍⁻ z in B, w₂ z ∂μ
  have hA₁0 : A₁ ≠ 0 := (setLAverage_pos_of_ae_pos h0 htop hw₁m.restrict
    ((ae_restrict_of_ae hw₁.1).mono fun _ hx ↦ hx.1)).ne'
  obtain ⟨y₁, hy₁K, hy₁w⟩ := ((hw₁.2 x r hr h0 htop).and (ae_restrict_of_ae hw₁.1)).exists
  have hA₁top : A₁ ≠ ∞ := (hy₁K.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hy₁w.2)).ne
  have hK₁0 : (K₁ : ℝ≥0∞) ≠ 0 :=
      fun hzero ↦ hA₁0 (nonpos_iff_eq_zero.mp (by simpa [hzero] using hy₁K))
  obtain ⟨y₂, hy₂K, hy₂w⟩ := ((hw₂.2 x r hr h0 htop).and (ae_restrict_of_ae hw₂.1)).exists
  have hA₂top : A₂ ≠ ∞ := (hy₂K.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hy₂w.2)).ne
  set C₁ : ℝ≥0∞ := (K₁ : ℝ≥0∞) ^ (1 / (p - 1)) * A₁ ^ s
  have hC₁top : C₁ ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top)
    (ENNReal.rpow_ne_top_of_ne_zero hA₁0 hA₁top)
  have havg₂ : ⨍⁻ y in B, (w₁ y * w₂ y ^ (1 - p)) ^ s ∂μ ≤ C₁ * A₂ := by
    refine (laverage_mono_ae ?_).trans_eq (TauCeti.laverage_const_mul hC₁top w₂)
    filter_upwards [hw₁.2 x r hr h0 htop, ae_restrict_of_ae hw₁.1, ae_restrict_of_ae hw₂.1]
      with y hy₁ hyw₁ hyw₂
    have hw₂p_top : w₂ y ^ (1 - p) ≠ ∞ := ENNReal.rpow_ne_top_of_ne_zero hyw₂.1.ne' hyw₂.2.ne
    rw [ENNReal.mul_rpow_of_ne_top hyw₁.2.ne hw₂p_top s, ← ENNReal.rpow_mul,
      show (1 - p) * s = 1 by dsimp [s]; field_simp; ring, ENNReal.rpow_one]
    exact mul_le_mul_left (by simpa [C₁, s, neg_div] using
      rpow_le_rpow_neg_mul_of_le_mul hK₁0 ENNReal.coe_ne_top hy₁ hs_neg) (w₂ y)
  rcases eq_or_ne A₂ 0 with hA₂0 | hA₂0
  · have hzero₂ : ⨍⁻ y in ball x r, (w₁ y * w₂ y ^ (1 - p)) ^ (-1 / (p - 1)) ∂μ = 0 :=
      nonpos_iff_eq_zero.mp (by simpa [B, s, hA₂0] using havg₂)
    rw [hzero₂, ENNReal.zero_rpow_of_pos hp1, mul_zero]
    exact zero_le
  have hK₂0 : (K₂ : ℝ≥0∞) ≠ 0 :=
      fun hzero ↦ hA₂0 (nonpos_iff_eq_zero.mp (by simpa [hzero] using hy₂K))
  set C₂ : ℝ≥0∞ := (K₂ : ℝ≥0∞) ^ (p - 1) * A₂ ^ (1 - p)
  have hC₂top : C₂ ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hp1.le ENNReal.coe_ne_top)
    (ENNReal.rpow_ne_top_of_ne_zero hA₂0 hA₂top)
  have havg₁ : ⨍⁻ z in B, w₁ z * w₂ z ^ (1 - p) ∂μ ≤ C₂ * A₁ := by
    refine (laverage_mono_ae ?_).trans_eq (TauCeti.laverage_const_mul hC₂top w₁)
    filter_upwards [hw₂.2 x r hr h0 htop] with z hy₂
    have hw₂_le : w₂ z ^ (1 - p) ≤ C₂ := by
      simpa [C₂, neg_sub] using
        rpow_le_rpow_neg_mul_of_le_mul hK₂0 ENNReal.coe_ne_top hy₂ h1p_neg
    rw [mul_comm (w₁ z)]
    exact mul_le_mul_left hw₂_le (w₁ z)
  have hrpow₂ : (⨍⁻ y in B, (w₁ y * w₂ y ^ (1 - p)) ^ s ∂μ) ^ (p - 1) ≤
      (K₁ : ℝ≥0∞) * A₁⁻¹ * A₂ ^ (p - 1) := by
    refine (ENNReal.rpow_le_rpow havg₂ hp1.le).trans_eq ?_
    dsimp [C₁]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp1.le, ENNReal.mul_rpow_of_nonneg _ _ hp1.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hp1.ne', ENNReal.rpow_one,
      show s * (p - 1) = -1 by dsimp [s]; field_simp, ENNReal.rpow_neg_one]
  calc (⨍⁻ z in B, w₁ z * w₂ z ^ (1 - p) ∂μ) *
        (⨍⁻ y in B, (w₁ y * w₂ y ^ (1 - p)) ^ s ∂μ) ^ (p - 1)
    _ ≤ (C₂ * A₁) * ((K₁ : ℝ≥0∞) * A₁⁻¹ * A₂ ^ (p - 1)) := mul_le_mul' havg₁ hrpow₂
    _ = (K₁ : ℝ≥0∞) * (K₂ : ℝ≥0∞) ^ (p - 1) * (A₁ * A₁⁻¹) * (A₂ ^ (1 - p) * A₂ ^ (p - 1)) := by
        dsimp [C₂]; ring
    _ = (K₁ : ℝ≥0∞) * (K₂ : ℝ≥0∞) ^ (p - 1) := by
        rw [ENNReal.mul_inv_cancel hA₁0 hA₁top, ← ENNReal.rpow_add _ _ hA₂0 hA₂top,
          show 1 - p + (p - 1) = 0 by ring, ENNReal.rpow_zero, mul_one, mul_one]

/-- Quantitative Jones factorization in `IsMuckenhouptApWith`: if `IsMuckenhouptA1With μ K₁ w₁`,
`IsMuckenhouptA1With μ K₂ w₂`, `w₁` is `μ`-almost everywhere measurable, and `1 < p`, then
`fun x ↦ w₁ x * w₂ x ^ (1 - p)` satisfies `IsMuckenhouptApWith μ p (K₁ * K₂ ^ (p - 1))`. -/
theorem IsMuckenhouptA1With.isMuckenhouptApWith_mul_rpow_one_sub {μ : Measure X}
    {K₁ K₂ : ℝ≥0} {w₁ w₂ : X → ℝ≥0∞} (hw₁ : IsMuckenhouptA1With μ K₁ w₁)
    (hw₂ : IsMuckenhouptA1With μ K₂ w₂) (hw₁m : AEMeasurable w₁ μ) {p : ℝ} (hp : 1 < p) :
    IsMuckenhouptApWith μ p (K₁ * K₂ ^ (p - 1)) (fun x ↦ w₁ x * w₂ x ^ (1 - p)) :=
  ⟨ae_mul_rpow_one_sub_pos_lt_top hw₁.1 hw₂.1 p,
    (muckenhouptApChar_mul_rpow_one_sub_le hw₁ hw₂ hw₁m hp).trans_eq
      (by rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (sub_pos.mpr hp).le])⟩

/-- Directional Jones factorization into $A_p(\mu)$ from `IsMuckenhouptA1With`. -/
theorem IsMuckenhouptA1With.isMuckenhouptAp_mul_rpow_one_sub {μ : Measure X}
    {K₁ K₂ : ℝ≥0} {w₁ w₂ : X → ℝ≥0∞} (hw₁ : IsMuckenhouptA1With μ K₁ w₁)
    (hw₂ : IsMuckenhouptA1With μ K₂ w₂) (hw₁m : AEMeasurable w₁ μ) {p : ℝ} (hp : 1 < p) :
    IsMuckenhouptAp μ p (fun x ↦ w₁ x * w₂ x ^ (1 - p)) :=
  (hw₁.isMuckenhouptApWith_mul_rpow_one_sub hw₂ hw₁m hp).isMuckenhouptAp

/-- Directional Jones factorization into $A_p(\mu)$ from `IsMuckenhouptA1`: if `w₁, w₂ ∈ A_1(μ)`
with `w₁` `μ`-almost everywhere measurable and `1 < p`, then `w₁ * w₂ ^ (1 - p) ∈ A_p(μ)`. -/
theorem IsMuckenhouptA1.isMuckenhouptAp_mul_rpow_one_sub {μ : Measure X}
    {w₁ w₂ : X → ℝ≥0∞} (hw₁ : IsMuckenhouptA1 μ w₁) (hw₂ : IsMuckenhouptA1 μ w₂)
    (hw₁m : AEMeasurable w₁ μ) {p : ℝ} (hp : 1 < p) :
    IsMuckenhouptAp μ p (fun x ↦ w₁ x * w₂ x ^ (1 - p)) :=
  let ⟨_, hK₁⟩ := hw₁; let ⟨_, hK₂⟩ := hw₂
  hK₁.isMuckenhouptAp_mul_rpow_one_sub hK₂ hw₁m hp

end Hierarchy

end MeasureTheory
