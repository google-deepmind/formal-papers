module

public import Mathlib.Basic.Real.Sign
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
public import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import TauCeti.MeasureTheory.Function.Sign
import TauCeti.MeasureTheory.Integral.JohnNirenberg

/-!
# Real-Variable Atomic Hardy Space and Fefferman's $\mathcal{H}^1$–$\mathrm{BMO}$ Duality

This module formalizes `(1, q)`-atoms, atomic Hardy decompositions, `MemAtomicHardy`, and the
extended atomic Hardy norm `eAtomicHardyNorm` on pseudometric measure spaces `(X, μ)` valued in a
normed `ℝ`-space `F`, proving `L¹` embedding, cancellation, series convergence, exponent
monotonicity, seminorm/submodule laws, Fefferman's `(1, ∞)` and Euclidean `(1, q)` (John–Nirenberg)
`BMO` pairings, the converse `(1, ∞)`-atom testing of `BMO`, and witnesses on `(ℝ, volume)`.

## Main declarations

* `MeasureTheory.IsBallHardyAtom`, `MeasureTheory.IsAtomicHardyDecomp`,
  `MeasureTheory.MemAtomicHardy`, `MeasureTheory.eAtomicHardyNorm`,
  `MeasureTheory.atomicHardySubmodule`.
* `MeasureTheory.IsBallHardyAtom.eLpNorm_one_le`, `MeasureTheory.IsBallHardyAtom.memAtomicHardy`,
  `MeasureTheory.IsBallHardyAtom.eAtomicHardyNorm_le_one`,
  `MeasureTheory.MemAtomicHardy.integrable`, `MeasureTheory.eLpNorm_one_le_eAtomicHardyNorm`,
  `MeasureTheory.MemAtomicHardy.integral_eq_zero`,
  `MeasureTheory.not_memAtomicHardy_of_integral_ne_zero`.
* `MeasureTheory.IsBallHardyAtom.mono_exponent`, `MeasureTheory.MemAtomicHardy.mono_exponent`,
  `MeasureTheory.eAtomicHardyNorm_anti_exponent`, `MeasureTheory.eAtomicHardyNorm_zero`,
  `MeasureTheory.memAtomicHardy_zero`, `MeasureTheory.eAtomicHardyNorm_congr_ae`,
  `MeasureTheory.MemAtomicHardy.congr_ae`, `MeasureTheory.eAtomicHardyNorm_const_smul`,
  `MeasureTheory.MemAtomicHardy.const_smul`, `MeasureTheory.eAtomicHardyNorm_neg`,
  `MeasureTheory.eAtomicHardyNorm_add_le`, `MeasureTheory.MemAtomicHardy.add`.
* `MeasureTheory.IsBallHardyAtom.integrable_mul_of_top`,
  `MeasureTheory.IsBallHardyAtom.enorm_integral_mul_le_bmoSeminorm`,
  `MeasureTheory.enorm_tsum_integral_mul_le_bmoSeminorm`,
  `MeasureTheory.enorm_integral_mul_le_bmoSeminorm_mul_eAtomicHardyNorm`,
  `MeasureTheory.exists_enorm_integral_mul_le_bmoSeminorm_of_isBallHardyAtom`.
* `MeasureTheory.bmoTestingAtom`, `MeasureTheory.isBallHardyAtom_bmoTestingAtom`,
  `MeasureTheory.two_inv_mul_setLAverage_eq_ofReal_integral_bmoTestingAtom`,
  `MeasureTheory.two_inv_mul_bmoSeminorm_le_sSup_hardyAtom_pairing`,
  `MeasureTheory.sSup_hardyAtom_pairing_le_bmoSeminorm`,
  `MeasureTheory.memBMO_iff_bdd_hardyAtom_pairing`.
* `MeasureTheory.realHaarAtom`, `MeasureTheory.isBallHardyAtom_realHaarAtom`,
  `MeasureTheory.memAtomicHardy_realHaarAtom`, `MeasureTheory.eAtomicHardyNorm_realHaarAtom_pos`,
  `MeasureTheory.integrable_indicator_Ioo_neg_one_one_real`,
  `MeasureTheory.not_memAtomicHardy_indicator_Ioo_neg_one_one_real`,
  `MeasureTheory.exists_memAtomicHardy_real`,
  `MeasureTheory.exists_integrable_not_memAtomicHardy_real`.
-/

@[expose] public section

open Filter Finset Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

private lemma mul_sign_eq_abs (r : ℝ) : r * Real.sign r = |r| := by
  obtain hn | rfl | hp := lt_trichotomy r 0
  · rw [Real.sign_of_neg hn, abs_of_neg hn]; ring
  · simp
  · rw [Real.sign_of_pos hp, abs_of_pos hp, mul_one]

private lemma abs_sign_le_one (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases Real.sign_apply_eq r with h | h | h <;> simp [h]

private lemma tsum_enorm_ne_top_of_summable_abs {lam : ℕ → ℝ} (h : Summable fun k ↦ |lam k|) :
    ∑' k, ‖lam k‖ₑ ≠ ∞ := by
  have hnn : Summable fun k ↦ ‖lam k‖₊ :=
    NNReal.summable_coe.1 (by simpa only [coe_nnNorm, Real.norm_eq_abs] using h)
  simpa only [eNorm_eq_nnNorm] using ENNReal.tsum_coe_ne_top_iff_summable.2 hnn

/-! ### 1. Real-Variable `(1, q)`-Atoms and the Atomic Hardy Space (`def:ha-atomic-hardy`) -/

section Defs
variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map `a : X → F` is a `(1, q)`-atom with respect to `μ` if `a` is Bochner integrable and
supported in a positive-radius ball `B(c, r)` of positive finite `μ`-measure with zero integral and
`eLpNorm a q μ ≤ μ (ball c r) ^ ((1 / q).toReal - 1)`. -/
def IsBallHardyAtom (μ : Measure X) (q : ℝ≥0∞) (a : X → F) : Prop :=
  Integrable a μ ∧ ∃ (c : X) (r : ℝ), 0 < r ∧ 0 < μ (ball c r) ∧ μ (ball c r) < ∞ ∧
    (∀ x ∉ ball c r, a x = 0) ∧ ∫ x, a x ∂μ = 0 ∧
    eLpNorm a q μ ≤ μ (ball c r) ^ ((1 / q).toReal - 1)

theorem isBallHardyAtom_def (μ : Measure X) (q : ℝ≥0∞) (a : X → F) :
    IsBallHardyAtom μ q a = (Integrable a μ ∧ ∃ (c : X) (r : ℝ), 0 < r ∧ 0 < μ (ball c r) ∧
      μ (ball c r) < ∞ ∧ (∀ x ∉ ball c r, a x = 0) ∧ ∫ x, a x ∂μ = 0 ∧
      eLpNorm a q μ ≤ μ (ball c r) ^ ((1 / q).toReal - 1)) := rfl

@[simp, grind =] theorem isBallHardyAtom_iff {μ : Measure X} {q : ℝ≥0∞} {a : X → F} :
    IsBallHardyAtom μ q a ↔ Integrable a μ ∧ ∃ (c : X) (r : ℝ), 0 < r ∧ 0 < μ (ball c r) ∧
      μ (ball c r) < ∞ ∧ (∀ x ∉ ball c r, a x = 0) ∧ ∫ x, a x ∂μ = 0 ∧
      eLpNorm a q μ ≤ μ (ball c r) ^ ((1 / q).toReal - 1) := Iff.rfl

/-- Characterization of `(1, ∞)`-atoms with bound `eLpNorm a ∞ μ ≤ (μ (ball c r))⁻¹`. -/
theorem isBallHardyAtom_top_iff {μ : Measure X} {a : X → F} :
    IsBallHardyAtom μ ∞ a ↔ Integrable a μ ∧ ∃ (c : X) (r : ℝ), 0 < r ∧ 0 < μ (ball c r) ∧
      μ (ball c r) < ∞ ∧ (∀ x ∉ ball c r, a x = 0) ∧ ∫ x, a x ∂μ = 0 ∧
      eLpNorm a ∞ μ ≤ (μ (ball c r))⁻¹ := by simp [IsBallHardyAtom, ENNReal.rpow_neg_one]

/-- Extraction of Bochner integrability from `IsBallHardyAtom`. -/
theorem IsBallHardyAtom.integrable {μ : Measure X} {q : ℝ≥0∞} {a : X → F}
    (h : IsBallHardyAtom μ q a) : Integrable a μ := h.1

/-- Extraction of vanishing Bochner integral from `IsBallHardyAtom`. -/
theorem IsBallHardyAtom.integral_eq_zero {μ : Measure X} {q : ℝ≥0∞} {a : X → F}
    (h : IsBallHardyAtom μ q a) : ∫ x, a x ∂μ = 0 := let ⟨_, _, _, _, _, _, _, hmean, _⟩ := h; hmean

/-- Negation preserves `(1, q)`-atoms. -/
theorem IsBallHardyAtom.neg {μ : Measure X} {q : ℝ≥0∞} {a : X → F} (h : IsBallHardyAtom μ q a) :
    IsBallHardyAtom μ q (-a) := by
  obtain ⟨ha, c, r, hr, hB0, hBtop, hsupp, hmean, hnorm⟩ := h
  exact ⟨ha.neg, c, r, hr, hB0, hBtop, fun x hx ↦ by simp [hsupp x hx],
    by simp [integral_neg, hmean], by simpa only [eLpNorm_neg] using hnorm⟩

/-- A pair `(lam, a)` is a `(1, q)`-atomic Hardy decomposition of `f : X → F` if `lam ∈ ℓ¹(ℕ; ℝ)`,
every `a k` is a `(1, q)`-atom, and `f =ᵐ[μ] fun x ↦ ∑' k, lam k • a k x`. -/
def IsAtomicHardyDecomp (μ : Measure X) (q : ℝ≥0∞) (f : X → F) (lam : ℕ → ℝ) (a : ℕ → X → F) :
    Prop := Summable (fun k ↦ |lam k|) ∧ (∀ k, IsBallHardyAtom μ q (a k)) ∧
      (f =ᵐ[μ] fun x ↦ ∑' k, lam k • a k x)

theorem isAtomicHardyDecomp_def (μ : Measure X) (q : ℝ≥0∞) (f : X → F) (lam : ℕ → ℝ)
    (a : ℕ → X → F) : IsAtomicHardyDecomp μ q f lam a = (Summable (fun k ↦ |lam k|) ∧
      (∀ k, IsBallHardyAtom μ q (a k)) ∧ (f =ᵐ[μ] fun x ↦ ∑' k, lam k • a k x)) := rfl

@[simp, grind =] theorem isAtomicHardyDecomp_iff {μ : Measure X} {q : ℝ≥0∞} {f : X → F}
    {lam : ℕ → ℝ} {a : ℕ → X → F} : IsAtomicHardyDecomp μ q f lam a ↔ Summable (fun k ↦ |lam k|) ∧
      (∀ k, IsBallHardyAtom μ q (a k)) ∧ (f =ᵐ[μ] fun x ↦ ∑' k, lam k • a k x) := Iff.rfl

/-- Membership in the `(1, q)`-atomic Hardy class $\mathcal{H}^{1, q}_{\mathrm{at}}(X, F; \mu)$. -/
def MemAtomicHardy (μ : Measure X) (q : ℝ≥0∞) (f : X → F) : Prop :=
  ∃ (lam : ℕ → ℝ) (a : ℕ → X → F), IsAtomicHardyDecomp μ q f lam a

theorem memAtomicHardy_def (μ : Measure X) (q : ℝ≥0∞) (f : X → F) :
    MemAtomicHardy μ q f = ∃ lam a, IsAtomicHardyDecomp μ q f lam a := rfl

@[simp, grind =] theorem memAtomicHardy_iff {μ : Measure X} {q : ℝ≥0∞} {f : X → F} :
    MemAtomicHardy μ q f ↔ ∃ lam a, IsAtomicHardyDecomp μ q f lam a := Iff.rfl

/-- Extended `(1, q)`-atomic Hardy norm in `[0, ∞]`, defined as the infimum of `∑' k, ‖lam k‖ₑ`
over all `(1, q)`-atomic Hardy decompositions of `f` (`∞` when none exist). -/
noncomputable def eAtomicHardyNorm (μ : Measure X) (q : ℝ≥0∞) (f : X → F) : ℝ≥0∞ :=
  sInf {S : ℝ≥0∞ | ∃ (lam : ℕ → ℝ) (a : ℕ → X → F),
    IsAtomicHardyDecomp μ q f lam a ∧ S = ∑' k, ‖lam k‖ₑ}

theorem eAtomicHardyNorm_def (μ : Measure X) (q : ℝ≥0∞) (f : X → F) :
    eAtomicHardyNorm μ q f = sInf {S : ℝ≥0∞ | ∃ (lam : ℕ → ℝ) (a : ℕ → X → F),
      IsAtomicHardyDecomp μ q f lam a ∧ S = ∑' k, ‖lam k‖ₑ} := rfl

/-- Any `(1, q)`-atomic decomposition bounds `eAtomicHardyNorm` by its `ℓ¹` coefficient sum. -/
theorem IsAtomicHardyDecomp.eAtomicHardyNorm_le {μ : Measure X} {q : ℝ≥0∞} {f : X → F}
    {lam : ℕ → ℝ} {a : ℕ → X → F} (h : IsAtomicHardyDecomp μ q f lam a) :
    eAtomicHardyNorm μ q f ≤ ∑' k, ‖lam k‖ₑ := sInf_le ⟨lam, a, h, rfl⟩

/-- `eAtomicHardyNorm μ q f < ∞` holds if and only if `f ∈ MemAtomicHardy μ q`. -/
theorem eAtomicHardyNorm_lt_top_iff_memAtomicHardy {μ : Measure X} {q : ℝ≥0∞} {f : X → F} :
    eAtomicHardyNorm μ q f < ∞ ↔ MemAtomicHardy μ q f := by
  rw [eAtomicHardyNorm_def, sInf_lt_iff]
  exact ⟨fun ⟨_, ⟨lam, a, h, _⟩, _⟩ ↦ ⟨lam, a, h⟩, fun ⟨lam, a, h⟩ ↦
    ⟨∑' k, ‖lam k‖ₑ, ⟨lam, a, h, rfl⟩, (tsum_enorm_ne_top_of_summable_abs h.1).lt_top⟩⟩

/-- `eAtomicHardyNorm μ q f = ∞` holds if and only if `¬ MemAtomicHardy μ q f`. -/
theorem eAtomicHardyNorm_eq_top_iff_not_memAtomicHardy {μ : Measure X} {q : ℝ≥0∞} {f : X → F} :
    eAtomicHardyNorm μ q f = ∞ ↔ ¬ MemAtomicHardy μ q f := by
  rw [← eAtomicHardyNorm_lt_top_iff_memAtomicHardy, not_lt, top_le_iff]

end Defs

/-! ### 2. `L¹` Embedding, Exponent Monotonicity, and Sublinearity (`prop:ha-atomic-hardy-basic`) -/

section BasicProperties
variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X}

/-- Exponent monotonicity for atoms: if `0 < q₁ ≤ q₂`, every `(1, q₂)`-atom is a `(1, q₁)`-atom. -/
theorem IsBallHardyAtom.mono_exponent {q₁ q₂ : ℝ≥0∞} (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) {a : X → F}
    (ha : IsBallHardyAtom μ q₂ a) : IsBallHardyAtom μ q₁ a := by
  obtain ⟨ha_int, c, r, hr, hB0, hBtop, hsupp, hmean, hnorm⟩ := ha
  refine ⟨ha_int, c, r, hr, hB0, hBtop, hsupp, hmean, ?_⟩
  have hsub : Function.support a ⊆ ball c r := fun x hx ↦ by by_contra hxB; exact hx (hsupp x hxB)
  have h1 := (eLpNorm_restrict_eq_of_support_subset (p := q₁) ha_int.1 hsub).symm
  have h2 := eLpNorm_restrict_eq_of_support_subset (p := q₂) ha_int.1 hsub
  have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (μ := μ.restrict (ball c r))
    (f := a) hq₁₂ hq₁
  rw [Measure.restrict_apply_univ, h2, ← h1] at hcmp
  calc eLpNorm a q₁ μ ≤ eLpNorm a q₂ μ * μ (ball c r) ^ (1 / q₁.toReal - 1 / q₂.toReal) := hcmp
    _ ≤ μ (ball c r) ^ ((1 / q₂).toReal - 1) *
          μ (ball c r) ^ (1 / q₁.toReal - 1 / q₂.toReal) := by gcongr
    _ = μ (ball c r) ^ (((1 / q₂).toReal - 1) + (1 / q₁.toReal - 1 / q₂.toReal)) :=
        (ENNReal.rpow_add _ _ hB0.ne' hBtop.ne).symm
    _ = μ (ball c r) ^ ((1 / q₁).toReal - 1) := by
        congr 1; simp only [one_div, ENNReal.toReal_inv]; ring

/-- Every `(1, q)`-atom (`1 ≤ q`) satisfies the uniform `L¹` bound `eLpNorm a 1 μ ≤ 1`. -/
theorem IsBallHardyAtom.eLpNorm_one_le {q : ℝ≥0∞} (hq : 1 ≤ q) {a : X → F}
    (ha : IsBallHardyAtom μ q a) : eLpNorm a 1 μ ≤ 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, hnorm⟩ := ha.mono_exponent zero_lt_one hq; simpa using hnorm

private lemma isAtomicHardyDecomp_single {q : ℝ≥0∞} {a : X → F} (ha : IsBallHardyAtom μ q a) :
    IsAtomicHardyDecomp μ q a (fun k ↦ if k = 0 then 1 else 0) (fun _ ↦ a) :=
  ⟨summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp [show k ≠ 0 by simpa using hk],
    fun _ ↦ ha, Filter.EventuallyEq.of_eq (funext fun _ ↦ by
      rw [tsum_eq_single 0 fun k hk ↦ by simp [hk]]; simp)⟩

/-- Every `(1, q)`-atom belongs to `MemAtomicHardy μ q` via a single-term decomposition. -/
theorem IsBallHardyAtom.memAtomicHardy {q : ℝ≥0∞} {a : X → F} (ha : IsBallHardyAtom μ q a) :
    MemAtomicHardy μ q a := ⟨_, _, isAtomicHardyDecomp_single ha⟩

/-- Every `(1, q)`-atom has extended atomic Hardy norm at most `1`. -/
theorem IsBallHardyAtom.eAtomicHardyNorm_le_one {q : ℝ≥0∞} {a : X → F}
    (ha : IsBallHardyAtom μ q a) : eAtomicHardyNorm μ q a ≤ 1 :=
  (isAtomicHardyDecomp_single ha).eAtomicHardyNorm_le.trans_eq
    (by rw [tsum_eq_single 0 fun k hk ↦ by simp [hk]]; simp)

/-- Exponent monotonicity for atomic decompositions (`0 < q₁ ≤ q₂`). -/
theorem IsAtomicHardyDecomp.mono_exponent {q₁ q₂ : ℝ≥0∞} (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂)
    {f : X → F} {lam : ℕ → ℝ} {a : ℕ → X → F} (h : IsAtomicHardyDecomp μ q₂ f lam a) :
    IsAtomicHardyDecomp μ q₁ f lam a := ⟨h.1, fun k ↦ (h.2.1 k).mono_exponent hq₁ hq₁₂, h.2.2⟩

/-- Exponent inclusion `MemAtomicHardy μ q₂ f → MemAtomicHardy μ q₁ f` (`0 < q₁ ≤ q₂`). -/
theorem MemAtomicHardy.mono_exponent {q₁ q₂ : ℝ≥0∞} (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) {f : X → F}
    (hf : MemAtomicHardy μ q₂ f) : MemAtomicHardy μ q₁ f :=
  let ⟨lam, a, h⟩ := hf; ⟨lam, a, h.mono_exponent hq₁ hq₁₂⟩

/-- Antitonicity of `eAtomicHardyNorm` in the exponent `q` (`0 < q₁ ≤ q₂`). -/
theorem eAtomicHardyNorm_anti_exponent {q₁ q₂ : ℝ≥0∞} (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (f : X → F) :
    eAtomicHardyNorm μ q₁ f ≤ eAtomicHardyNorm μ q₂ f :=
  sInf_le_sInf fun _ ⟨lam, a, h, hS⟩ ↦ ⟨lam, a, h.mono_exponent hq₁ hq₁₂, hS⟩

private lemma IsAtomicHardyDecomp.tsum_eLpNorm_one_le {q : ℝ≥0∞} (hq : 1 ≤ q) {f : X → F}
    {lam : ℕ → ℝ} {a : ℕ → X → F} (h : IsAtomicHardyDecomp μ q f lam a) :
    ∑' k, eLpNorm (fun x ↦ lam k • a k x) 1 μ ≤ ∑' k, ‖lam k‖ₑ :=
  _root_.tsum_le_tsum fun k ↦ by
    rw [show (fun x ↦ lam k • a k x) = lam k • a k from rfl, eLpNorm_const_smul]
    exact mul_le_of_le_one_right zero_le ((h.2.1 k).eLpNorm_one_le hq)

private lemma IsAtomicHardyDecomp.tsum_eLpNorm_one_ne_top {q : ℝ≥0∞} (hq : 1 ≤ q) {f : X → F}
    {lam : ℕ → ℝ} {a : ℕ → X → F} (h : IsAtomicHardyDecomp μ q f lam a) :
    ∑' k, eLpNorm (fun x ↦ lam k • a k x) 1 μ ≠ ∞ :=
  ne_top_of_le_ne_top (tsum_enorm_ne_top_of_summable_abs h.1) (h.tsum_eLpNorm_one_le hq)

/-- Cancellation property: every `f ∈ MemAtomicHardy μ q` (`1 ≤ q`) has vanishing integral. -/
theorem MemAtomicHardy.integral_eq_zero {q : ℝ≥0∞} (hq : 1 ≤ q) {f : X → F}
    (hf : MemAtomicHardy μ q f) : ∫ x, f x ∂μ = 0 := by
  obtain ⟨lam, a, h⟩ := hf
  have hg : ∀ k, Integrable (fun x ↦ lam k • a k x) μ := fun k ↦ (h.2.1 k).integrable.smul (lam k)
  have hsum_norm : Summable fun k ↦ ∫ x, ‖lam k • a k x‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_) h.1
    rw [← ENNReal.ofReal_le_ofReal_iff (abs_nonneg _),
      ofReal_integral_norm_eq_lintegral_eNorm (hg k), ← eLpNorm_one_eq_lintegral_eNorm (hg k).1,
      show (fun x ↦ lam k • a k x) = lam k • a k from rfl, eLpNorm_const_smul,
      ← Real.eNorm_eq_ofReal_abs]
    exact mul_le_of_le_one_right zero_le ((h.2.1 k).eLpNorm_one_le hq)
  have hterm : ∀ k, ∫ x, lam k • a k x ∂μ = 0 := fun k ↦ by
    rw [integral_smul, (h.2.1 k).integral_eq_zero, smul_zero]
  rw [integral_congr_ae h.2.2, ← integral_tsum_of_summable_integral_norm hg hsum_norm]; simp [hterm]

/-- No function with nonzero integral belongs to `MemAtomicHardy μ q` (`1 ≤ q`). -/
theorem not_memAtomicHardy_of_integral_ne_zero {q : ℝ≥0∞} (hq : 1 ≤ q) {f : X → F}
    (hint : ∫ x, f x ∂μ ≠ 0) : ¬ MemAtomicHardy μ q f := fun hf ↦ hint (hf.integral_eq_zero hq)

section CompleteSpace
variable [CompleteSpace F]

/-- Almost-everywhere unconditional summability of an atomic Hardy decomposition (`1 ≤ q`). -/
theorem IsAtomicHardyDecomp.summable_ae {q : ℝ≥0∞} (hq : 1 ≤ q) {f : X → F} {lam : ℕ → ℝ}
    {a : ℕ → X → F} (h : IsAtomicHardyDecomp μ q f lam a) :
    ∀ᵐ x ∂μ, Summable (fun k ↦ lam k • a k x) := by
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top le_rfl (h.tsum_eLpNorm_one_ne_top hq)]
    with x hx using hx.of_norm

/-- Almost-everywhere `HasSum` convergence of an atomic Hardy decomposition to `f` (`1 ≤ q`). -/
theorem IsAtomicHardyDecomp.hasSum_ae {q : ℝ≥0∞} (hq : 1 ≤ q) {f : X → F} {lam : ℕ → ℝ}
    {a : ℕ → X → F} (h : IsAtomicHardyDecomp μ q f lam a) :
    ∀ᵐ x ∂μ, HasSum (fun k ↦ lam k • a k x) (f x) := by
  filter_upwards [h.summable_ae hq, h.2.2] with x hsx hfx using hfx ▸ hsx.hasSum

private lemma IsAtomicHardyDecomp.exists_lp_sum {q : ℝ≥0∞} (hq : 1 ≤ q) {f : X → F} {lam : ℕ → ℝ}
    {a : ℕ → X → F} (h : IsAtomicHardyDecomp μ q f lam a) :
    ∃ L : ℕ → Lp F 1 μ, Summable L ∧ (∀ k, ‖L k‖ₑ = eLpNorm (fun x ↦ lam k • a k x) 1 μ) ∧
      (∀ᵐ x ∂μ, ∀ k, (L k) x = lam k • a k x) ∧ (⇑(∑' k, L k) =ᵐ[μ] f) := by
  have hg : ∀ k, Integrable (fun x ↦ lam k • a k x) μ := fun k ↦ (h.2.1 k).integrable.smul (lam k)
  let L : ℕ → Lp F 1 μ := fun k ↦ (memLp_one_iff_integrable.2 (hg k)).toLp _
  have hLn : ∀ k, ‖L k‖ₑ = eLpNorm (fun x ↦ lam k • a k x) 1 μ := fun k ↦
    MeasureTheory.Lp.eNorm_toLp (memLp_one_iff_integrable.2 (hg k))
  have hL_norm : ∑' k, ‖L k‖ₑ ≠ ∞ := by simpa only [hLn] using h.tsum_eLpNorm_one_ne_top hq
  have hLk : ∀ᵐ x ∂μ, ∀ k, (L k) x = lam k • a k x :=
    ae_all_iff.2 fun k ↦ MemLp.coeFn_toLp (memLp_one_iff_integrable.2 (hg k))
  refine ⟨L, Summable.of_eNorm hL_norm, hLn, hLk, ?_⟩
  filter_upwards [Lp.coeFn_tsum hL_norm, hLk, h.2.2] with x hx hxk hfx
  rw [hx, hfx]; exact tsum_congr hxk

/-- Unconditional `L¹` convergence along `Finset ℕ` for `(1, q)`-atomic decompositions (`1 ≤ q`). -/
theorem IsAtomicHardyDecomp.tendsto_eLpNorm_one_sub_sum {q : ℝ≥0∞} (hq : 1 ≤ q) {f : X → F}
    {lam : ℕ → ℝ} {a : ℕ → X → F} (h : IsAtomicHardyDecomp μ q f lam a) :
    Tendsto (fun s : Finset ℕ ↦ eLpNorm (fun x ↦ f x - ∑ k ∈ s, lam k • a k x) 1 μ)
      atTop (𝓝 0) := by
  obtain ⟨L, hL_sum, _, hLk, hcoe_tsum⟩ := h.exists_lp_sum hq
  have hh : Tendsto (fun s : Finset ℕ ↦ ∑ k ∈ s, L k) atTop (𝓝 (∑' k, L k)) := hL_sum.hasSum
  have htend0 : Tendsto (fun s : Finset ℕ ↦ (∑' k, L k) - ∑ k ∈ s, L k) atTop (𝓝 0) := by
    simpa [sub_self] using (tendsto_const_nhds (x := ∑' k, L k)).sub hh
  have htend1 : Tendsto (fun s : Finset ℕ ↦ ‖(∑' k, L k) - ∑ k ∈ s, L k‖ₑ) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_eNorm.tendsto (0 : Lp F 1 μ)).comp htend0
  refine htend1.congr fun s ↦ ?_
  rw [MeasureTheory.Lp.eNorm_def]; refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (∑' k, L k) (∑ k ∈ s, L k), hcoe_tsum,
    Lp.coeFn_fun_finsetSum s L, hLk] with x hsub hxf hfin hxk
  simp only [Pi.sub_apply] at hsub ⊢
  rw [hsub, hxf, hfin]; exact congrArg (f x - ·) (Finset.sum_congr rfl fun k _ ↦ hxk k)

/-- Bochner integrability of a function admitting a `(1, q)`-atomic decomposition (`1 ≤ q`). -/
theorem IsAtomicHardyDecomp.integrable {q : ℝ≥0∞} (hq : 1 ≤ q) {f : X → F} {lam : ℕ → ℝ}
    {a : ℕ → X → F} (h : IsAtomicHardyDecomp μ q f lam a) : Integrable f μ := by
  obtain ⟨L, _, _, _, hcoe_tsum⟩ := h.exists_lp_sum hq
  exact (memLp_one_iff_integrable.1 (Lp.memLp (∑' k, L k))).congr hcoe_tsum

/-- `L¹` norm bound `eLpNorm f 1 μ ≤ ∑' k, ‖lam k‖ₑ` for `(1, q)`-atomic decompositions. -/
theorem IsAtomicHardyDecomp.eLpNorm_one_le {q : ℝ≥0∞} (hq : 1 ≤ q) {f : X → F} {lam : ℕ → ℝ}
    {a : ℕ → X → F} (h : IsAtomicHardyDecomp μ q f lam a) : eLpNorm f 1 μ ≤ ∑' k, ‖lam k‖ₑ := by
  obtain ⟨L, _, hLn, _, hcoe_tsum⟩ := h.exists_lp_sum hq
  rw [← eLpNorm_congr_ae hcoe_tsum, ← MeasureTheory.Lp.eNorm_def]
  exact eNorm_tsum_le_tsum_eNorm.trans (by simpa only [hLn] using h.tsum_eLpNorm_one_le hq)

/-- Every function in `MemAtomicHardy μ q` (`1 ≤ q`) is Bochner integrable. -/
theorem MemAtomicHardy.integrable {q : ℝ≥0∞} (hq : 1 ≤ q) {f : X → F} (hf : MemAtomicHardy μ q f) :
    Integrable f μ := let ⟨_, _, h⟩ := hf; h.integrable hq

/-- Unconditional `L¹` embedding inequality `eLpNorm f 1 μ ≤ eAtomicHardyNorm μ q f` (`1 ≤ q`). -/
theorem eLpNorm_one_le_eAtomicHardyNorm {q : ℝ≥0∞} (hq : 1 ≤ q) (f : X → F) :
    eLpNorm f 1 μ ≤ eAtomicHardyNorm μ q f := le_sInf fun _ ⟨_, _, h, hS⟩ ↦ hS ▸ h.eLpNorm_one_le hq

end CompleteSpace
end BasicProperties

/-! ### 3. Seminorm Laws and Submodule Structure of $\mathcal{H}^{1, q}_{\mathrm{at}}$ -/

section SeminormLaws
variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X} {q : ℝ≥0∞}

/-- Almost-everywhere congruence of `IsAtomicHardyDecomp`. -/
theorem IsAtomicHardyDecomp.congr_ae {f g : X → F} {lam : ℕ → ℝ} {a : ℕ → X → F}
    (h : IsAtomicHardyDecomp μ q f lam a) (hfg : f =ᵐ[μ] g) :
    IsAtomicHardyDecomp μ q g lam a := ⟨h.1, h.2.1, hfg.symm.trans h.2.2⟩

/-- Almost-everywhere congruence of `MemAtomicHardy`. -/
theorem MemAtomicHardy.congr_ae {f g : X → F} (hf : MemAtomicHardy μ q f) (hfg : f =ᵐ[μ] g) :
    MemAtomicHardy μ q g := let ⟨lam, a, h⟩ := hf; ⟨lam, a, h.congr_ae hfg⟩

/-- Almost-everywhere invariance of `eAtomicHardyNorm`. -/
theorem eAtomicHardyNorm_congr_ae {f g : X → F} (hfg : f =ᵐ[μ] g) :
    eAtomicHardyNorm μ q f = eAtomicHardyNorm μ q g :=
  le_antisymm (sInf_le_sInf fun _ ⟨lam, a, h, hS⟩ ↦ ⟨lam, a, h.congr_ae hfg.symm, hS⟩)
    (sInf_le_sInf fun _ ⟨lam, a, h, hS⟩ ↦ ⟨lam, a, h.congr_ae hfg, hS⟩)

/-- Scalar multiplication of an atomic Hardy decomposition by `c : ℝ`. -/
theorem IsAtomicHardyDecomp.const_smul {f : X → F} {lam : ℕ → ℝ} {a : ℕ → X → F}
    (h : IsAtomicHardyDecomp μ q f lam a) (c : ℝ) :
    IsAtomicHardyDecomp μ q (c • f) (fun k ↦ c * lam k) a := by
  refine ⟨by simpa only [abs_mul] using h.1.mul_left |c|, h.2.1, ?_⟩
  filter_upwards [h.2.2] with x hx; simp only [Pi.smul_apply, hx, mul_smul, tsum_const_smul'' c]

/-- Closure of `MemAtomicHardy` under real scalar multiplication. -/
theorem MemAtomicHardy.const_smul {f : X → F} (hf : MemAtomicHardy μ q f) (c : ℝ) :
    MemAtomicHardy μ q (c • f) := let ⟨lam, a, h⟩ := hf; ⟨fun k ↦ c * lam k, a, h.const_smul c⟩

/-- Closure of `MemAtomicHardy` under negation. -/
theorem MemAtomicHardy.neg {f : X → F} (hf : MemAtomicHardy μ q f) : MemAtomicHardy μ q (-f) := by
  simpa only [neg_one_smul] using hf.const_smul (-1 : ℝ)

private lemma eAtomicHardyNorm_const_smul_le_of_ne_zero {c : ℝ} (hc : c ≠ 0) (f : X → F) :
    eAtomicHardyNorm μ q (c • f) ≤ ‖c‖ₑ * eAtomicHardyNorm μ q f := by
  have hc0 : ‖c‖ₑ ≠ 0 := eNorm_ne_zero.2 hc
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (.inl hc0) (.inl eNorm_ne_top)]
  refine le_sInf fun S ⟨lam, a, hdecomp, hS⟩ ↦ ?_
  rw [ENNReal.div_le_iff_le_mul (.inl hc0) (.inl eNorm_ne_top), mul_comm, hS,
    ← ENNReal.tsum_mul_left]
  exact sInf_le ⟨fun k ↦ c * lam k, a, hdecomp.const_smul c, by simp_rw [eNorm_mul]⟩

/-- Symmetry under negation: `eAtomicHardyNorm μ q (-f) = eAtomicHardyNorm μ q f`. -/
@[simp] theorem eAtomicHardyNorm_neg (f : X → F) :
    eAtomicHardyNorm μ q (-f) = eAtomicHardyNorm μ q f := by
  refine le_antisymm ?_ ?_
  · rw [show (-f) = (-1 : ℝ) • f from (neg_one_smul ℝ f).symm]
    simpa using eAtomicHardyNorm_const_smul_le_of_ne_zero (c := -1) (by norm_num) f
  · conv_lhs => rw [show f = (-1 : ℝ) • (-f) by simp]
    simpa using eAtomicHardyNorm_const_smul_le_of_ne_zero (c := -1) (by norm_num) (-f)

/-- Unconditional nonzero scalar homogeneity: for `c ≠ 0`,
`eAtomicHardyNorm μ q (c • f) = ‖c‖ₑ * eAtomicHardyNorm μ q f`. -/
theorem eAtomicHardyNorm_const_smul_of_ne_zero {c : ℝ} (hc : c ≠ 0) (f : X → F) :
    eAtomicHardyNorm μ q (c • f) = ‖c‖ₑ * eAtomicHardyNorm μ q f := by
  refine le_antisymm (eAtomicHardyNorm_const_smul_le_of_ne_zero hc f) ?_
  have hinv := eAtomicHardyNorm_const_smul_le_of_ne_zero (μ := μ) (q := q)
    (inv_ne_zero hc) (c • f)
  rwa [inv_smul_smul₀ hc, eNorm_inv hc, ← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (.inl (eNorm_ne_zero.2 hc)) (.inl eNorm_ne_top), mul_comm] at hinv

/-- Whenever an open ball of positive finite `μ`-measure exists, `0` is a `(1, q)`-atom. -/
theorem isBallHardyAtom_zero_of_exists_ball
    (hball : ∃ (c : X) (r : ℝ), 0 < r ∧ 0 < μ (ball c r) ∧ μ (ball c r) < ∞) :
    IsBallHardyAtom μ q (0 : X → F) := by
  obtain ⟨c, r, hr, hB0, hBtop⟩ := hball
  exact ⟨integrable_zero _ _ _, c, r, hr, hB0, hBtop, fun _ _ ↦ rfl, integral_zero _ _, by simp⟩

/-- Whenever an open ball of positive finite `μ`-measure exists, `0 ∈ MemAtomicHardy μ q`. -/
theorem memAtomicHardy_zero_of_exists_ball
    (hball : ∃ (c : X) (r : ℝ), 0 < r ∧ 0 < μ (ball c r) ∧ μ (ball c r) < ∞) :
    MemAtomicHardy μ q (0 : X → F) :=
  ⟨0, fun _ ↦ 0, by simp, fun _ ↦ isBallHardyAtom_zero_of_exists_ball hball,
    Filter.EventuallyEq.of_eq (funext fun _ ↦ by simp)⟩

/-- Whenever an open ball of positive finite `μ`-measure exists, `eAtomicHardyNorm μ q 0 = 0`. -/
theorem eAtomicHardyNorm_zero_of_exists_ball
    (hball : ∃ (c : X) (r : ℝ), 0 < r ∧ 0 < μ (ball c r) ∧ μ (ball c r) < ∞) :
    eAtomicHardyNorm μ q (0 : X → F) = 0 :=
  le_antisymm (sInf_le ⟨0, fun _ ↦ 0, ⟨by simp, fun _ ↦ isBallHardyAtom_zero_of_exists_ball hball,
    Filter.EventuallyEq.of_eq (funext fun _ ↦ by simp)⟩, by simp⟩) zero_le

/-- Positive homogeneity `eAtomicHardyNorm μ q (c • f) = ‖c‖ₑ * eAtomicHardyNorm μ q f` for all
`c : ℝ` whenever an open ball of positive finite `μ`-measure exists. -/
theorem eAtomicHardyNorm_const_smul_of_exists_ball
    (hball : ∃ (c : X) (r : ℝ), 0 < r ∧ 0 < μ (ball c r) ∧ μ (ball c r) < ∞)
    (c : ℝ) (f : X → F) :
    eAtomicHardyNorm μ q (c • f) = ‖c‖ₑ * eAtomicHardyNorm μ q f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [eAtomicHardyNorm_zero_of_exists_ball hball]
  · exact eAtomicHardyNorm_const_smul_of_ne_zero hc f

private lemma exists_ball_pos_lt_top (μ : Measure X) [Nonempty X] [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] : ∃ (c : X) (r : ℝ), 0 < r ∧ 0 < μ (ball c r) ∧ μ (ball c r) < ∞ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨U, hxU, hUo, hUtop⟩ := μ.exists_isOpen_measure_lt_top x₀
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hUo x₀ hxU
  exact ⟨x₀, r, hr, pos_iff_ne_zero.2 (isOpen_ball.measure_ne_zero μ ⟨x₀, mem_ball_self hr⟩),
    (measure_mono hrU).trans_lt hUtop⟩

/-- On a nonempty space with a locally finite open-positive measure, `0` is a `(1, q)`-atom. -/
theorem isBallHardyAtom_zero [Nonempty X] [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] :
    IsBallHardyAtom μ q (0 : X → F) :=
  isBallHardyAtom_zero_of_exists_ball (exists_ball_pos_lt_top μ)

/-- `0 ∈ MemAtomicHardy μ q` on a nonempty space with a locally finite open-positive measure. -/
theorem memAtomicHardy_zero [Nonempty X] [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] :
    MemAtomicHardy μ q (0 : X → F) :=
  memAtomicHardy_zero_of_exists_ball (exists_ball_pos_lt_top μ)

/-- `eAtomicHardyNorm μ q 0 = 0` on a nonempty space with a locally finite open-positive measure. -/
@[simp] theorem eAtomicHardyNorm_zero [Nonempty X] [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] :
    eAtomicHardyNorm μ q (0 : X → F) = 0 :=
  eAtomicHardyNorm_zero_of_exists_ball (exists_ball_pos_lt_top μ)

/-- Positive homogeneity `eAtomicHardyNorm μ q (c • f) = ‖c‖ₑ * eAtomicHardyNorm μ q f` on a
nonempty space with a locally finite open-positive measure. -/
@[simp] theorem eAtomicHardyNorm_const_smul [Nonempty X] [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (c : ℝ) (f : X → F) :
    eAtomicHardyNorm μ q (c • f) = ‖c‖ₑ * eAtomicHardyNorm μ q f :=
  eAtomicHardyNorm_const_smul_of_exists_ball (exists_ball_pos_lt_top μ) c f

/-- Subadditivity (triangle inequality) of `eAtomicHardyNorm` (`1 ≤ q`, `[CompleteSpace F]`). -/
theorem eAtomicHardyNorm_add_le [CompleteSpace F] (hq : 1 ≤ q) (f g : X → F) :
    eAtomicHardyNorm μ q (f + g) ≤ eAtomicHardyNorm μ q f + eAtomicHardyNorm μ q g := by
  rw [eAtomicHardyNorm_def, eAtomicHardyNorm_def, eAtomicHardyNorm_def, ENNReal.sInf_add]
  refine le_iInf₂ fun S₁ ⟨lam₁, a₁, hf, hS₁⟩ ↦ ?_
  rw [ENNReal.add_sInf]; refine le_iInf₂ fun S₂ ⟨lam₂, a₂, hg, hS₂⟩ ↦ ?_
  let lam : ℕ → ℝ := fun n ↦ if n % 2 = 0 then lam₁ (n / 2) else lam₂ (n / 2)
  let a : ℕ → X → F := fun n ↦ if n % 2 = 0 then a₁ (n / 2) else a₂ (n / 2)
  have hlam_even (k : ℕ) : lam (2 * k) = lam₁ k := by
    simp [lam, show (2 * k) % 2 = 0 by omega, show (2 * k) / 2 = k by omega]
  have hlam_odd (k : ℕ) : lam (2 * k + 1) = lam₂ k := by
    simp [lam, show (2 * k + 1) / 2 = k by omega]
  have ha_even (k : ℕ) : a (2 * k) = a₁ k := by
    simp [a, show (2 * k) % 2 = 0 by omega, show (2 * k) / 2 = k by omega]
  have ha_odd (k : ℕ) : a (2 * k + 1) = a₂ k := by simp [a, show (2 * k + 1) / 2 = k by omega]
  have hsum_lam : Summable (fun n ↦ |lam n|) :=
    Summable.even_add_odd (by simpa only [hlam_even] using hf.1)
      (by simpa only [hlam_odd] using hg.1)
  have hatom : ∀ n, IsBallHardyAtom μ q (a n) := fun n ↦ by
    dsimp [a]; split_ifs <;> [exact hf.2.1 _; exact hg.2.1 _]
  have hae : f + g =ᵐ[μ] fun x ↦ ∑' n, lam n • a n x := by
    filter_upwards [hf.2.2, hg.2.2, hf.summable_ae hq, hg.summable_ae hq] with x hfx hgx hs₁ hs₂
    simp only [Pi.add_apply, hfx, hgx]
    rw [← tsum_even_add_odd (f := fun n ↦ lam n • a n x)
      (by simpa only [hlam_even, ha_even] using hs₁) (by simpa only [hlam_odd, ha_odd] using hs₂)]
    simp_rw [hlam_even, ha_even, hlam_odd, ha_odd]
  refine sInf_le ⟨lam, a, ⟨hsum_lam, hatom, hae⟩, ?_⟩
  rw [hS₁, hS₂, ← tsum_even_add_odd (f := fun n ↦ ‖lam n‖ₑ)
    CompleteLattice.summable CompleteLattice.summable]
  simp_rw [hlam_even, hlam_odd]

/-- Closure of `MemAtomicHardy` under addition (`1 ≤ q`, `[CompleteSpace F]`). -/
theorem MemAtomicHardy.add [CompleteSpace F] (hq : 1 ≤ q) {f g : X → F}
    (hf : MemAtomicHardy μ q f) (hg : MemAtomicHardy μ q g) : MemAtomicHardy μ q (f + g) := by
  rw [← eAtomicHardyNorm_lt_top_iff_memAtomicHardy] at hf hg ⊢
  exact (eAtomicHardyNorm_add_le hq f g).trans_lt (ENNReal.add_lt_top.2 ⟨hf, hg⟩)

/-- Closure of `MemAtomicHardy` under subtraction (`1 ≤ q`, `[CompleteSpace F]`). -/
theorem MemAtomicHardy.sub [CompleteSpace F] (hq : 1 ≤ q) {f g : X → F}
    (hf : MemAtomicHardy μ q f) (hg : MemAtomicHardy μ q g) : MemAtomicHardy μ q (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hq hg.neg

end SeminormLaws

section Submodule
variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [Nonempty X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {μ : Measure X}
  [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]

variable (F μ) in
/-- The `ℝ`-submodule of `(1, q)`-atomic Hardy functions in `X → F` (`1 ≤ q`). -/
noncomputable def atomicHardySubmodule {q : ℝ≥0∞} (hq : 1 ≤ q) : Submodule ℝ (X → F) where
  carrier := {f | MemAtomicHardy μ q f}
  zero_mem' := memAtomicHardy_zero
  add_mem' hf hg := hf.add hq hg
  smul_mem' c _ hf := hf.const_smul c

@[simp, grind =] theorem mem_atomicHardySubmodule_iff {q : ℝ≥0∞} (hq : 1 ≤ q) {f : X → F} :
    f ∈ atomicHardySubmodule F μ hq ↔ MemAtomicHardy μ q f := Iff.rfl
end Submodule

/-! ### 4. Fefferman's $\mathcal{H}^1$–$\mathrm{BMO}$ Duality Pairing (`thm:ha-fefferman-h1-bmo`) -/

section UniversalPairing
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X}

private lemma integral_mul_eq_setIntegral_sub_setAverage {b a : X → ℝ} {c : X} {r : ℝ}
    (hba_on : IntegrableOn (fun x ↦ b x * a x) (ball c r) μ) (ha_int : Integrable a μ)
    (hsupp : ∀ x ∉ ball c r, a x = 0) (hmean : ∫ x, a x ∂μ = 0) :
    ∫ x, b x * a x ∂μ = ∫ x in ball c r, (b x - ⨍ y in ball c r, b y ∂μ) * a x ∂μ := by
  set B := ball c r; set bB := ⨍ y in B, b y ∂μ
  have hBm : MeasurableSet B := measurableSet_ball
  have hsub : Function.support a ⊆ B := fun x hx ↦ by by_contra hxB; exact hx (hsupp x hxB)
  have hsupp_ba := (Function.support_mul_subset_right b a).trans hsub
  have hint_a_B : ∫ x in B, a x ∂μ = 0 := by
    rw [← integral_indicator hBm, indicator_eq_self.2 hsub, hmean]
  have h1 : ∫ x, b x * a x ∂μ = ∫ x in B, b x * a x ∂μ := by
    rw [← integral_indicator hBm, indicator_eq_self.2 hsupp_ba]
  rw [h1, show (fun x ↦ (b x - bB) * a x) = fun x ↦ b x * a x - bB * a x by ext x; ring,
    integral_sub hba_on (ha_int.integrableOn.const_mul bB), integral_const_mul, hint_a_B,
    mul_zero, sub_zero]

private lemma integrable_mul_of_support_ball {b a : X → ℝ} {c : X} {r : ℝ} {p q : ℝ≥0∞}
    [p.HolderConjugate q] (hb : MemLp b p (μ.restrict (ball c r)))
    (ha : MemLp a q (μ.restrict (ball c r))) (hsupp : ∀ x ∉ ball c r, a x = 0) :
    Integrable (fun x ↦ b x * a x) μ := by
  have hsub : Function.support (fun x ↦ b x * a x) ⊆ ball c r :=
    (Function.support_mul_subset_right b a).trans fun x hx ↦ by by_contra h; exact hx (hsupp x h)
  have hba_on : IntegrableOn (fun x ↦ b x * a x) (ball c r) μ := hb.integrable_mul ha
  rwa [← integrable_indicator_iff measurableSet_ball, indicator_eq_self.2 hsub] at hba_on

/-- If `b` is integrable on finite-measure balls, `b * a` is integrable for `(1, ∞)`-atoms `a`. -/
theorem IsBallHardyAtom.integrable_mul_of_top {b a : X → ℝ}
    (hb : ∀ (c : X) {r : ℝ}, 0 < r → μ (ball c r) < ∞ → IntegrableOn b (ball c r) μ)
    (ha : IsBallHardyAtom μ ∞ a) : Integrable (fun x ↦ b x * a x) μ := by
  obtain ⟨_, c, r, hr, hB0, hBtop, hsupp, _, hnorm⟩ := isBallHardyAtom_top_iff.1 ha
  exact integrable_mul_of_support_ball (memLp_one_iff_integrable.2 (hb c hr hBtop))
    ((memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).2
      (((eLpNorm_restrict_le a ∞ μ (ball c r)).trans hnorm).trans_lt (ENNReal.inv_lt_top.2 hB0)))
    hsupp

/-- Universal `(1, ∞)`-atomic pairing bound `‖∫ x, b x * a x ∂μ‖ₑ ≤ TauCeti.bmoSeminorm b μ`. -/
theorem IsBallHardyAtom.enorm_integral_mul_le_bmoSeminorm {b a : X → ℝ}
    (hb : ∀ (c : X) {r : ℝ}, 0 < r → μ (ball c r) < ∞ → IntegrableOn b (ball c r) μ)
    (ha : IsBallHardyAtom μ ∞ a) : ‖∫ x, b x * a x ∂μ‖ₑ ≤ TauCeti.bmoSeminorm b μ := by
  obtain ⟨ha_int, c, r, _, hB0, _, hsupp, hmean, hnorm⟩ := isBallHardyAtom_top_iff.1 ha
  set B := ball c r; set bB := ⨍ y in B, b y ∂μ
  rw [integral_mul_eq_setIntegral_sub_setAverage (ha.integrable_mul_of_top hb).integrableOn
    ha_int hsupp hmean]
  have hae_a : ∀ᵐ x ∂μ.restrict B, ‖a x‖ₑ ≤ eLpNorm a ∞ μ :=
    ae_restrict_of_ae (ae_le_eLpNormEssSup.mono fun _ hx ↦ hx.trans eLpNormEssSup_le_eLpNorm_top)
  calc ‖∫ x in B, (b x - bB) * a x ∂μ‖ₑ
      ≤ ∫⁻ x in B, ‖(b x - bB) * a x‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ x in B, ‖b x - bB‖ₑ * ‖a x‖ₑ ∂μ := by simp_rw [eNorm_mul]
    _ ≤ ∫⁻ x in B, ‖b x - bB‖ₑ * eLpNorm a ∞ μ ∂μ :=
        lintegral_mono_ae (hae_a.mono fun _ hx ↦ by gcongr)
    _ = (∫⁻ x in B, ‖b x - bB‖ₑ ∂μ) * eLpNorm a ∞ μ :=
        lintegral_mul_const' _ _ (hnorm.trans_lt (ENNReal.inv_lt_top.2 hB0)).ne
    _ ≤ (∫⁻ x in B, ‖b x - bB‖ₑ ∂μ) * (μ B)⁻¹ := by gcongr
    _ = ⨍⁻ x in B, ‖b x - bB‖ₑ ∂μ := by rw [setLAverage_eq, ENNReal.div_eq_inv_mul, mul_comm]
    _ ≤ TauCeti.bmoSeminorm b μ := TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm b μ c r

/-- Absolute summability of `∑' k, lam k * ∫ x, b x * a k x ∂μ` when `bmoSeminorm b μ < ∞`. -/
theorem summable_abs_mul_integral_of_isAtomicHardyDecomp {b f : X → ℝ} {lam : ℕ → ℝ} {a : ℕ → X → ℝ}
    (hb_int : ∀ (c : X) {r : ℝ}, 0 < r → μ (ball c r) < ∞ → IntegrableOn b (ball c r) μ)
    (hb_bmo : TauCeti.bmoSeminorm b μ < ∞) (hf : IsAtomicHardyDecomp μ ∞ f lam a) :
    Summable fun k ↦ |lam k * ∫ x, b x * a k x ∂μ| := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
    (hf.1.mul_right (TauCeti.bmoSeminorm b μ).toReal)
  rw [abs_mul]; gcongr
  rw [← Real.norm_eq_abs, ← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
    ofReal_norm, ENNReal.ofReal_toReal hb_bmo.ne]
  exact (hf.2.1 k).enorm_integral_mul_le_bmoSeminorm hb_int

/-- Series pairing bound against `TauCeti.bmoSeminorm b μ * ∑' k, ‖lam k‖ₑ`. -/
theorem enorm_tsum_integral_mul_le_bmoSeminorm {b f : X → ℝ} {lam : ℕ → ℝ} {a : ℕ → X → ℝ}
    (hb_int : ∀ (c : X) {r : ℝ}, 0 < r → μ (ball c r) < ∞ → IntegrableOn b (ball c r) μ)
    (hf : IsAtomicHardyDecomp μ ∞ f lam a) :
    ‖∑' k, lam k * ∫ x, b x * a k x ∂μ‖ₑ ≤ TauCeti.bmoSeminorm b μ * ∑' k, ‖lam k‖ₑ :=
  calc ‖∑' k, lam k * ∫ x, b x * a k x ∂μ‖ₑ
      ≤ ∑' k, ‖lam k * ∫ x, b x * a k x ∂μ‖ₑ := eNorm_tsum_le_tsum_eNorm
    _ = ∑' k, ‖lam k‖ₑ * ‖∫ x, b x * a k x ∂μ‖ₑ := by simp_rw [eNorm_mul]
    _ ≤ ∑' k, ‖lam k‖ₑ * TauCeti.bmoSeminorm b μ :=
        _root_.tsum_le_tsum fun k ↦ mul_le_mul_right
          ((hf.2.1 k).enorm_integral_mul_le_bmoSeminorm hb_int) _
    _ = TauCeti.bmoSeminorm b μ * ∑' k, ‖lam k‖ₑ := by rw [ENNReal.tsum_mul_right, mul_comm]

/-- Pairing bound `‖∫ x, b x * f x ∂μ‖ₑ ≤ TauCeti.bmoSeminorm b μ * eAtomicHardyNorm μ ∞ f`. -/
theorem enorm_integral_mul_le_bmoSeminorm_mul_eAtomicHardyNorm {b f : X → ℝ} (hb : MemLp b ∞ μ)
    (hf : MemAtomicHardy μ ∞ f) :
    ‖∫ x, b x * f x ∂μ‖ₑ ≤ TauCeti.bmoSeminorm b μ * eAtomicHardyNorm μ ∞ f := by
  have hb_on : ∀ (c : X) {r : ℝ}, 0 < r → μ (ball c r) < ∞ → IntegrableOn b (ball c r) μ :=
    fun c {r} _ hBtop ↦ by
      have : IsFiniteMeasure (μ.restrict (ball c r)) := isFiniteMeasure_restrict.2 hBtop.ne
      exact (hb.restrict (ball c r)).integrable le_top
  have hb_bmo_ne_top : TauCeti.bmoSeminorm b μ ≠ ∞ :=
    ((TauCeti.bmoSeminorm_le_two_mul_eLpNorm_top b μ).trans_lt
      (ENNReal.mul_lt_top (by simp) hb.eLpNorm_lt_top)).ne
  have hdecomp_bound : ∀ {lam : ℕ → ℝ} {a : ℕ → X → ℝ}, IsAtomicHardyDecomp μ ∞ f lam a →
      ‖∫ x, b x * f x ∂μ‖ₑ ≤ TauCeti.bmoSeminorm b μ * ∑' k, ‖lam k‖ₑ := fun {lam a} hdec ↦ by
    let g : ℕ → X → ℝ := fun k x ↦ b x * (lam k * a k x)
    have hg_int : ∀ k, Integrable (g k) μ := fun k ↦
      hb.integrable_mul (memLp_one_iff_integrable.2 ((hdec.2.1 k).integrable.const_mul (lam k)))
    have hg_norm : ∀ k, ∫ x, ‖g k x‖ ∂μ ≤ (eLpNorm b ∞ μ).toReal * |lam k| := fun k ↦ by
      rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
        ofReal_integral_norm_eq_lintegral_eNorm (hg_int k),
        ← eLpNorm_one_eq_lintegral_eNorm (hg_int k).1]
      calc eLpNorm (g k) 1 μ ≤ eLpNorm b ∞ μ * eLpNorm (fun x ↦ lam k * a k x) 1 μ := by
            simpa [g] using eLpNorm_le_eLpNorm_top_mul_eLpNorm 1 (· * ·) 1 continuous_mul
              hb.aestronglyMeasurable (.of_forall fun _ ↦ by simp)
        _ = eLpNorm b ∞ μ * (‖lam k‖ₑ * eLpNorm (a k) 1 μ) := by
            rw [show (fun x ↦ lam k * a k x) = lam k • a k from rfl, eLpNorm_const_smul]
        _ ≤ eLpNorm b ∞ μ * (‖lam k‖ₑ * 1) := by gcongr; exact (hdec.2.1 k).eLpNorm_one_le le_top
        _ = ENNReal.ofReal ((eLpNorm b ∞ μ).toReal * |lam k|) := by
            rw [mul_one, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
              ENNReal.ofReal_toReal hb.eLpNorm_ne_top, Real.eNorm_eq_ofReal_abs]
    have hg_sum : Summable (fun k ↦ ∫ x, ‖g k x‖ ∂μ) :=
      Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hg_norm
        (hdec.1.mul_left _)
    have hbf_ae : (fun x ↦ b x * f x) =ᵐ[μ] fun x ↦ ∑' k, g k x := by
      filter_upwards [hdec.2.2] with x hfx; simp only [hfx, smul_eq_mul, g, tsum_mul_left]
    have hint_eq : ∫ x, b x * f x ∂μ = ∑' k, lam k * ∫ x, b x * a k x ∂μ := by
      rw [integral_congr_ae hbf_ae, ← integral_tsum_of_summable_integral_norm hg_int hg_sum]
      exact tsum_congr fun k ↦ by
        rw [show (fun x ↦ g k x) = fun x ↦ lam k * (b x * a k x) by ext x; simp [g]; ring,
          integral_const_mul]
    exact hint_eq ▸ enorm_tsum_integral_mul_le_bmoSeminorm hb_on hdec
  rcases eq_or_ne (TauCeti.bmoSeminorm b μ) 0 with hb0 | hb0
  · obtain ⟨_, _, hdec⟩ := hf; simpa [hb0] using hdecomp_bound hdec
  · rw [eAtomicHardyNorm_def, mul_comm, ← ENNReal.div_le_iff_le_mul (.inl hb0) (.inl hb_bmo_ne_top)]
    refine le_sInf fun S ⟨_, _, hdec, hS⟩ ↦ ?_
    rw [ENNReal.div_le_iff_le_mul (.inl hb0) (.inl hb_bmo_ne_top), mul_comm, hS]
    exact hdecomp_bound hdec

/-- Euclidean `(1, q)`-atomic `BMO` pairing (`1 < q ≤ ∞`) via John–Nirenberg. -/
theorem exists_enorm_integral_mul_le_bmoSeminorm_of_isBallHardyAtom (ι : Type*) [Fintype ι]
    {q : ℝ≥0∞} (hq : 1 < q) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
      {b a : EuclideanSpace ℝ ι → ℝ}, TauCeti.MemBMO b μ → IsBallHardyAtom μ q a →
      Integrable (fun x ↦ b x * a x) μ ∧ ‖∫ x, b x * a x ∂μ‖ₑ ≤ C * TauCeti.bmoSeminorm b μ := by
  rcases eq_or_ne q ∞ with rfl | hq_top
  · refine ⟨1, one_pos, fun {μ} _ {b a} hb ha ↦ ?_⟩
    have hb_on : ∀ (c : EuclideanSpace ℝ ι) {r : ℝ}, 0 < r → μ (ball c r) < ∞ →
        IntegrableOn b (ball c r) μ := fun c {r} _ _ ↦
      (hb.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall c r)).mono_set
        ball_subset_closedBall
    exact ⟨ha.integrable_mul_of_top hb_on,
      by simpa only [ENNReal.coe_one, one_mul] using ha.enorm_integral_mul_le_bmoSeminorm hb_on⟩
  · set p : ℝ≥0∞ := (1 - q⁻¹)⁻¹
    have hq_inv_lt : q⁻¹ < 1 := by simpa using ENNReal.inv_lt_inv.2 hq
    have hp_ne_zero : p ≠ 0 :=
      ENNReal.inv_ne_zero.2 (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
    have hp_ne_top : p ≠ ∞ := ENNReal.inv_ne_top.2 (tsub_pos_of_lt hq_inv_lt).ne'
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne_zero hp_ne_top
    have hpq_conj : p.HolderConjugate q := by
      rw [ENNReal.holderConjugate_iff]; simp only [p, inv_inv]
      exact tsub_add_cancel_of_le hq_inv_lt.le
    obtain ⟨C₀, hJN⟩ :=
      TauCeti.exists_setLAverage_enorm_sub_setAverage_rpow_le_mul_bmoSeminorm_rpow (ι := ι) hp_pos
    set C : ℝ≥0 := (C₀ + 1) ^ (1 / p.toReal)
    refine ⟨C, NNReal.rpow_pos (add_pos_of_nonneg_of_pos zero_le one_pos),
      fun {μ} _ {b a} hb ha ↦ ?_⟩
    obtain ⟨ha_int, c, r, _, hB0, hBtop, hsupp, hmean, hnorm⟩ := ha
    set B := ball c r; set bB := ⨍ y in B, b y ∂μ
    have hb_memLp : MemLp b p (μ.restrict B) := hb.memLp_restrict_ball hp_ne_top c r
    have ha_memLp : MemLp a q (μ.restrict B) :=
      (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans hq)).2 <|
        ((eLpNorm_restrict_le a q μ B).trans hnorm).trans_lt
          (ENNReal.rpow_ne_top_of_nonneg' hB0 hBtop.ne).lt_top
    have hba_int := integrable_mul_of_support_ball hb_memLp ha_memLp hsupp
    refine ⟨hba_int, ?_⟩
    rw [integral_mul_eq_setIntegral_sub_setAverage hba_int.integrableOn ha_int hsupp hmean]
    have hmeas_sub : AEStronglyMeasurable (fun x ↦ b x - bB) (μ.restrict B) :=
      hb_memLp.aestronglyMeasurable.sub aestronglyMeasurable_const
    have hhold : eLpNorm (fun x ↦ (b x - bB) * a x) 1 (μ.restrict B) ≤
        eLpNorm (fun x ↦ b x - bB) p (μ.restrict B) * eLpNorm a q (μ.restrict B) := by
      simpa using eLpNorm_le_eLpNorm_mul_eLpNorm (μ := μ.restrict B) (p := p) (q := q) (r := 1)
        (· * ·) 1 continuous_mul hmeas_sub ha_int.1.restrict (.of_forall fun _ ↦ by simp)
    have hp_inv_eq : 1 / p.toReal = 1 - (1 / q).toReal := by
      have h2 := congrArg ENNReal.toReal hpq_conj.inv_add_inv_eq_one
      rw [ENNReal.toReal_add (ENNReal.inv_ne_top.2 hp_ne_zero)
        (ENNReal.inv_ne_top.2 (zero_lt_one.trans hq).ne'), ENNReal.toReal_one,
        ENNReal.toReal_inv] at h2
      simp only [one_div]; linarith
    have hel_sub : eLpNorm (fun x ↦ b x - bB) p (μ.restrict B) ≤
        C * TauCeti.bmoSeminorm b μ * μ B ^ (1 / p.toReal) := by
      have hm_eq : ∫⁻ x in B, ‖b x - bB‖ₑ ^ p.toReal ∂μ =
          (⨍⁻ x in B, ‖b x - bB‖ₑ ^ p.toReal ∂μ) * μ B := by
        rw [setLAverage_eq, ENNReal.div_mul_cancel hB0.ne' hBtop.ne]
      rw [eLpNorm_eq_eLpNorm' hp_ne_zero hp_ne_top hmeas_sub, eLpNorm'_eq_lintegral_eNorm, hm_eq]
      calc ((⨍⁻ x in B, ‖b x - bB‖ₑ ^ p.toReal ∂μ) * μ B) ^ (1 / p.toReal)
          = (⨍⁻ x in B, ‖b x - bB‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) * μ B ^ (1 / p.toReal) :=
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
        _ ≤ (((C₀ + 1 : ℝ≥0) : ℝ≥0∞) * TauCeti.bmoSeminorm b μ ^ p.toReal) ^ (1 / p.toReal) *
              μ B ^ (1 / p.toReal) := by
            gcongr
            exact (hJN hb.locallyIntegrable c r).trans (by gcongr; exact_mod_cast le_self_add)
        _ = C * TauCeti.bmoSeminorm b μ * μ B ^ (1 / p.toReal) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
              mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one,
              ENNReal.coe_rpow_of_nonneg _ (by positivity)]
    calc ‖∫ x in B, (b x - bB) * a x ∂μ‖ₑ
        ≤ ∫⁻ x in B, ‖(b x - bB) * a x‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
      _ = eLpNorm (fun x ↦ (b x - bB) * a x) 1 (μ.restrict B) :=
          (eLpNorm_one_eq_lintegral_eNorm (hmeas_sub.mul ha_int.1.restrict)).symm
      _ ≤ eLpNorm (fun x ↦ b x - bB) p (μ.restrict B) * eLpNorm a q (μ.restrict B) := hhold
      _ ≤ (C * TauCeti.bmoSeminorm b μ * μ B ^ (1 / p.toReal)) * μ B ^ ((1 / q).toReal - 1) := by
          gcongr; exact (eLpNorm_restrict_le a q μ B).trans hnorm
      _ = C * TauCeti.bmoSeminorm b μ * (μ B ^ (1 / p.toReal) * μ B ^ ((1 / q).toReal - 1)) := by
          ring
      _ = C * TauCeti.bmoSeminorm b μ := by
          rw [← ENNReal.rpow_add _ _ hB0.ne' hBtop.ne, hp_inv_eq]; simp

end UniversalPairing

/-! ### 5. Converse `(1, ∞)`-Atom Testing Characterization of `BMO` -/

section ConverseBMO
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Extremal `(1, ∞)`-testing atom associated to `b : X → ℝ` on an open ball `B = ball c r`:
`a_B(x) = (2 * μ.real B)⁻¹ * (s(x) - (⨍_B s) 1_B(x))` with `s(x) = sgn(b(x) - ⨍_B b) 1_B(x)`. -/
noncomputable def bmoTestingAtom (μ : Measure X) (b : X → ℝ) (c : X) (r : ℝ) : X → ℝ :=
  let s : X → ℝ := (ball c r).indicator fun x ↦ Real.sign (b x - ⨍ y in ball c r, b y ∂μ)
  fun x ↦ (2 * μ.real (ball c r))⁻¹ *
    (s x - (ball c r).indicator (fun _ ↦ ⨍ y in ball c r, s y ∂μ) x)

theorem bmoTestingAtom_def (μ : Measure X) (b : X → ℝ) (c : X) (r : ℝ) :
    bmoTestingAtom μ b c r =
      (let s : X → ℝ := (ball c r).indicator fun x ↦ Real.sign (b x - ⨍ y in ball c r, b y ∂μ)
      fun x ↦ (2 * μ.real (ball c r))⁻¹ *
        (s x - (ball c r).indicator (fun _ ↦ ⨍ y in ball c r, s y ∂μ) x)) := rfl

@[simp, grind =] theorem bmoTestingAtom_apply (μ : Measure X) (b : X → ℝ) (c : X) (r : ℝ) (x : X) :
    bmoTestingAtom μ b c r x = (2 * μ.real (ball c r))⁻¹ *
      ((ball c r).indicator (fun z ↦ Real.sign (b z - ⨍ y in ball c r, b y ∂μ)) x -
        (ball c r).indicator (fun _ ↦ ⨍ y in ball c r,
          (ball c r).indicator (fun z ↦ Real.sign (b z - ⨍ w in ball c r, b w ∂μ)) y ∂μ) x) := rfl

/-- `bmoTestingAtom μ b c r` vanishes outside `ball c r`. -/
theorem bmoTestingAtom_of_notMem {μ : Measure X} {b : X → ℝ} {c : X} {r : ℝ} {x : X}
    (hx : x ∉ ball c r) : bmoTestingAtom μ b c r x = 0 := by
  simp [bmoTestingAtom_apply, indicator_of_notMem hx]

variable [OpensMeasurableSpace X]

/-- `bmoTestingAtom μ b c r` is a `(1, ∞)`-atom when `0 < r`, `0 < μ (ball c r) < ∞`, and `b` is
integrable on `ball c r`. -/
theorem isBallHardyAtom_bmoTestingAtom {μ : Measure X} {b : X → ℝ} {c : X} {r : ℝ} (hr : 0 < r)
    (hB0 : 0 < μ (ball c r)) (hBtop : μ (ball c r) < ∞) (hb : IntegrableOn b (ball c r) μ) :
    IsBallHardyAtom μ ∞ (bmoTestingAtom μ b c r) := by
  rw [isBallHardyAtom_top_iff]
  let B := ball c r; let bB := ⨍ y in B, b y ∂μ
  let s : X → ℝ := B.indicator fun x ↦ Real.sign (b x - bB); let sB := ⨍ y in B, s y ∂μ
  have hBm : MeasurableSet B := measurableSet_ball
  have hBreal_pos : 0 < μ.real B := ENNReal.toReal_pos hB0.ne' hBtop.ne
  have ha_eq : bmoTestingAtom μ b c r =
      fun x ↦ (2 * μ.real B)⁻¹ * (s x - B.indicator (fun _ ↦ sB) x) := rfl
  have hs_meas : AEStronglyMeasurable s μ := (aestronglyMeasurable_indicator_iff hBm).2
    (TauCeti.measurable_real_sign.comp_aemeasurable
      (hb.aestronglyMeasurable.aemeasurable.sub_const bB)).aestronglyMeasurable
  have hs_le_one : ∀ x, ‖s x‖ ≤ 1 := fun x ↦ by
    by_cases hx : x ∈ B
    · simp only [s, indicator_of_mem hx, Real.norm_eq_abs]; exact abs_sign_le_one _
    · simp [s, indicator_of_notMem hx]
  have hs_on : IntegrableOn s B μ :=
    Measure.integrableOn_of_bounded hBtop.ne hs_meas (M := 1) (.of_forall hs_le_one)
  have hs_int : Integrable s μ :=
    (integrable_indicator_iff hBm).2 (hs_on.congr_fun (fun x hx ↦ indicator_of_mem hx _) hBm)
  have hind_const_int : Integrable (B.indicator fun _ ↦ sB) μ :=
    (integrable_indicator_iff hBm).2 (integrableOn_const hBtop.ne)
  have ha_int : Integrable (bmoTestingAtom μ b c r) μ :=
    ha_eq ▸ (hs_int.sub hind_const_int).const_mul _
  have hsB_eq : sB = (μ.real B)⁻¹ * ∫ y in B, s y ∂μ := by simp [sB, setAverage_eq, smul_eq_mul]
  have ha_mean : ∫ x, bmoTestingAtom μ b c r x ∂μ = 0 := by
    rw [ha_eq, integral_const_mul, integral_sub hs_int hind_const_int]
    have h1 : ∫ x, s x ∂μ = ∫ x in B, s x ∂μ := by
      rw [← integral_indicator hBm, show B.indicator s = s by simp [s, indicator_indicator]]
    have h2 : ∫ x, B.indicator (fun _ ↦ sB) x ∂μ = ∫ _ in B, sB ∂μ := integral_indicator hBm
    rw [h1, h2, setIntegral_const, smul_eq_mul, hsB_eq,
      mul_inv_cancel_left₀ hBreal_pos.ne', sub_self, mul_zero]
  have hsB_le : |sB| ≤ 1 := by
    rw [hsB_eq, abs_mul, abs_inv, abs_of_pos hBreal_pos, inv_mul_le_iff₀ hBreal_pos, mul_one,
      ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae hs_on.norm (integrableOn_const hBtop.ne) (.of_forall hs_le_one)).trans_eq
        (by simp))
  have ha_pt : ∀ x, ‖bmoTestingAtom μ b c r x‖ ≤ (μ.real B)⁻¹ := fun x ↦ by
    rw [ha_eq, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (by positivity : 0 < 2 * μ.real B)]
    by_cases hx : x ∈ B
    · have hsx : |s x| ≤ 1 := by simpa only [Real.norm_eq_abs] using hs_le_one x
      have hdiff : |s x - B.indicator (fun _ ↦ sB) x| ≤ 2 := by
        rw [indicator_of_mem hx]
        exact (abs_sub _ _).trans ((add_le_add hsx hsB_le).trans_eq (by norm_num))
      exact (mul_le_mul_of_nonneg_left hdiff (by positivity)).trans_eq (by field_simp)
    · simp only [s, indicator_of_notMem hx, sub_self, abs_zero, mul_zero]; positivity
  have ha_norm : eLpNorm (bmoTestingAtom μ b c r) ∞ μ ≤ (μ B)⁻¹ := by
    rw [eLpNorm_exponent_top ha_int.1]
    refine (essSup_le_of_ae_le (ENNReal.ofReal (μ.real B)⁻¹) (.of_forall fun x ↦ ?_)).trans_eq ?_
    · exact (ofReal_norm _).symm.trans_le (ENNReal.ofReal_le_ofReal (ha_pt x))
    · rw [ENNReal.ofReal_inv_of_pos hBreal_pos, measureReal_def, ENNReal.ofReal_toReal hBtop.ne]
  exact ⟨ha_int, c, r, hr, hB0, hBtop, fun _ hx ↦ bmoTestingAtom_of_notMem hx, ha_mean, ha_norm⟩

/-- Exact oscillation identity pairing `b` against `bmoTestingAtom μ b c r`. -/
theorem two_inv_mul_setLAverage_eq_ofReal_integral_bmoTestingAtom {μ : Measure X} {b : X → ℝ}
    {c : X} {r : ℝ} (hr : 0 < r) (hB0 : 0 < μ (ball c r)) (hBtop : μ (ball c r) < ∞)
    (hb : IntegrableOn b (ball c r) μ) :
    2⁻¹ * ⨍⁻ x in ball c r, ‖b x - ⨍ y in ball c r, b y ∂μ‖ₑ ∂μ =
      ENNReal.ofReal (∫ x, b x * bmoTestingAtom μ b c r x ∂μ) := by
  have ha_atom := isBallHardyAtom_bmoTestingAtom hr hB0 hBtop hb
  obtain ⟨_, _, _, _, hB0', _, _, _, ha_norm⟩ := isBallHardyAtom_top_iff.1 ha_atom
  let B := ball c r; let bB := ⨍ y in B, b y ∂μ
  let s : X → ℝ := B.indicator fun x ↦ Real.sign (b x - bB); let sB := ⨍ y in B, s y ∂μ
  have hBm : MeasurableSet B := measurableSet_ball
  have hBreal_pos : 0 < μ.real B := ENNReal.toReal_pos hB0.ne' hBtop.ne
  have ha_eq : bmoTestingAtom μ b c r =
      fun x ↦ (2 * μ.real B)⁻¹ * (s x - B.indicator (fun _ ↦ sB) x) := rfl
  have ha_memLp : MemLp (bmoTestingAtom μ b c r) ∞ (μ.restrict B) :=
    (memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).2 <|
      ((eLpNorm_restrict_le _ ∞ μ B).trans ha_norm).trans_lt (ENNReal.inv_lt_top.2 hB0')
  have hba_on : IntegrableOn (fun x ↦ b x * bmoTestingAtom μ b c r x) B μ :=
    (memLp_one_iff_integrable.2 hb).integrable_mul ha_memLp
  have habs_int : IntegrableOn (fun x ↦ b x - bB) B μ := hb.sub (integrableOn_const hBtop.ne)
  have hint_eq : ∫ x, b x * bmoTestingAtom μ b c r x ∂μ =
      (2 * μ.real B)⁻¹ * ∫ x in B, |b x - bB| ∂μ := by
    rw [integral_mul_eq_setIntegral_sub_setAverage hba_on ha_atom.integrable
      (fun _ hx ↦ bmoTestingAtom_of_notMem hx) ha_atom.integral_eq_zero]
    have hcongr : ∫ x in B, (b x - bB) * bmoTestingAtom μ b c r x ∂μ =
        ∫ x in B, (2 * μ.real B)⁻¹ * (|b x - bB| - (b x - bB) * sB) ∂μ :=
      setIntegral_congr_fun hBm fun x hx ↦ by
        simp only [ha_eq, s, indicator_of_mem hx]
        rw [show (b x - bB) * ((2 * μ.real B)⁻¹ * (Real.sign (b x - bB) - sB)) =
          (2 * μ.real B)⁻¹ * ((b x - bB) * Real.sign (b x - bB) - (b x - bB) * sB) by ring,
          mul_sign_eq_abs]
    rw [hcongr, integral_const_mul]; congr 1
    have h1 : IntegrableOn (fun x ↦ |b x - bB|) B μ := habs_int.norm
    have h2 : IntegrableOn (fun x ↦ (b x - bB) * sB) B μ := habs_int.mul_const sB
    rw [integral_sub h1 h2, integral_mul_const]
    have hbB_eq : bB = (μ.real B)⁻¹ * ∫ y in B, b y ∂μ := by simp [bB, setAverage_eq, smul_eq_mul]
    rw [integral_sub hb (integrableOn_const hBtop.ne), setIntegral_const, smul_eq_mul,
      hbB_eq, mul_inv_cancel_left₀ hBreal_pos.ne', sub_self, zero_mul, sub_zero]
  rw [hint_eq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, measureReal_def,
    ENNReal.ofReal_toReal hBtop.ne, ENNReal.mul_inv (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top),
    mul_assoc]
  congr 1
  have hint_norm : ENNReal.ofReal (∫ x in B, |b x - bB| ∂μ) = ∫⁻ x in B, ‖b x - bB‖ₑ ∂μ := by
    simpa [Real.norm_eq_abs] using ofReal_integral_norm_eq_lintegral_eNorm habs_int
  rw [hint_norm, setLAverage_eq, ENNReal.div_eq_inv_mul]

/-- Lower `(1, ∞)`-atom testing bound on `TauCeti.bmoSeminorm`. -/
theorem two_inv_mul_bmoSeminorm_le_sSup_hardyAtom_pairing {μ : Measure X} {b : X → ℝ}
    (hb : ∀ (c : X) {r : ℝ}, 0 < r → μ (ball c r) < ∞ → IntegrableOn b (ball c r) μ) :
    2⁻¹ * TauCeti.bmoSeminorm b μ ≤
      sSup {S : ℝ≥0∞ | ∃ a : X → ℝ, IsBallHardyAtom μ ∞ a ∧ S = ‖∫ x, b x * a x ∂μ‖ₑ} := by
  rw [ENNReal.inv_mul_le_iff two_ne_zero ENNReal.ofNat_ne_top]
  refine TauCeti.bmoSeminorm_le fun c r ↦ ?_
  rw [← ENNReal.inv_mul_le_iff two_ne_zero ENNReal.ofNat_ne_top]
  rcases le_or_gt r 0 with hr | hr; · simp [ball_eq_empty.2 hr]
  rcases eq_or_ne (μ (ball c r)) 0 with hB0 | hB0; · simp [Measure.restrict_eq_zero.2 hB0]
  rcases eq_or_ne (μ (ball c r)) ∞ with hBtop | hBtop; · simp [setLAverage_eq, hBtop]
  rw [two_inv_mul_setLAverage_eq_ofReal_integral_bmoTestingAtom hr (pos_iff_ne_zero.2 hB0)
    hBtop.lt_top (hb c hr hBtop.lt_top)]
  refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
  rw [← Real.eNorm_eq_ofReal_abs]
  exact le_sSup ⟨bmoTestingAtom μ b c r,
    isBallHardyAtom_bmoTestingAtom hr (pos_iff_ne_zero.2 hB0) hBtop.lt_top (hb c hr hBtop.lt_top),
    rfl⟩

/-- Upper `(1, ∞)`-atom testing bound on `TauCeti.bmoSeminorm`. -/
theorem sSup_hardyAtom_pairing_le_bmoSeminorm {μ : Measure X} {b : X → ℝ}
    (hb : ∀ (c : X) {r : ℝ}, 0 < r → μ (ball c r) < ∞ → IntegrableOn b (ball c r) μ) :
    sSup {S : ℝ≥0∞ | ∃ a : X → ℝ, IsBallHardyAtom μ ∞ a ∧ S = ‖∫ x, b x * a x ∂μ‖ₑ} ≤
      TauCeti.bmoSeminorm b μ :=
  sSup_le fun _ ⟨_, ha, hS⟩ ↦ hS ▸ ha.enorm_integral_mul_le_bmoSeminorm hb

/-- Converse `(1, ∞)`-atom testing characterization of `TauCeti.MemBMO` on proper spaces. -/
theorem memBMO_iff_bdd_hardyAtom_pairing [ProperSpace X] {μ : Measure X}
    {b : X → ℝ} (hb : LocallyIntegrable b μ) :
    TauCeti.MemBMO b μ ↔
      sSup {S : ℝ≥0∞ | ∃ a : X → ℝ, IsBallHardyAtom μ ∞ a ∧ S = ‖∫ x, b x * a x ∂μ‖ₑ} < ∞ := by
  have hb_on : ∀ (c : X) {r : ℝ}, 0 < r → μ (ball c r) < ∞ → IntegrableOn b (ball c r) μ :=
    fun c {r} _ _ ↦ (hb.integrableOn_isCompact (isCompact_closedBall c r)).mono_set
      ball_subset_closedBall
  rw [TauCeti.memBMO_iff, and_iff_right hb]
  refine ⟨fun hlt ↦ (sSup_hardyAtom_pairing_le_bmoSeminorm hb_on).trans_lt hlt, fun hlt ↦ ?_⟩
  have hle := two_inv_mul_bmoSeminorm_le_sSup_hardyAtom_pairing hb_on
  rw [ENNReal.inv_mul_le_iff two_ne_zero ENNReal.ofNat_ne_top] at hle
  exact hle.trans_lt (ENNReal.mul_lt_top (by simp) hlt)

end ConverseBMO

/-! ### 6. Nontrivial Positive and Negative Witnesses on `(ℝ, volume)` -/

section RealWitnesses

/-- The canonical Haar `(1, q)`-atom on `ℝ`: `1/2` on `(-1, 0)`, `-1/2` on `(0, 1)`, `0` else. -/
noncomputable def realHaarAtom (x : ℝ) : ℝ :=
  if x ∈ Ioo (-1 : ℝ) 0 then (2 : ℝ)⁻¹ else if x ∈ Ioo (0 : ℝ) 1 then -(2 : ℝ)⁻¹ else 0

theorem realHaarAtom_def (x : ℝ) : realHaarAtom x =
    (if x ∈ Ioo (-1 : ℝ) 0 then (2 : ℝ)⁻¹ else if x ∈ Ioo (0 : ℝ) 1 then -(2 : ℝ)⁻¹ else 0) := rfl

@[simp] theorem realHaarAtom_of_mem_Ioo_neg_one_zero {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 0) :
    realHaarAtom x = (2 : ℝ)⁻¹ := by simp [realHaarAtom, hx]

@[simp] theorem realHaarAtom_of_mem_Ioo_zero_one {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    realHaarAtom x = -(2 : ℝ)⁻¹ := by
  simp [realHaarAtom, show x ∉ Ioo (-1 : ℝ) 0 from fun h ↦ hx.1.not_gt h.2, hx]

@[simp] theorem realHaarAtom_of_notMem {x : ℝ} (hx₁ : x ∉ Ioo (-1 : ℝ) 0)
    (hx₂ : x ∉ Ioo (0 : ℝ) 1) : realHaarAtom x = 0 := by simp [realHaarAtom, hx₁, hx₂]

private lemma realHaarAtom_eq_sub_indicator :
    realHaarAtom = (Ioo (-1 : ℝ) 0).indicator (fun _ ↦ (2 : ℝ)⁻¹) -
      (Ioo (0 : ℝ) 1).indicator (fun _ ↦ (2 : ℝ)⁻¹) := by
  ext x; by_cases hx₁ : x ∈ Ioo (-1 : ℝ) 0
  · simp [realHaarAtom, hx₁, show x ∉ Ioo (0 : ℝ) 1 from fun h ↦ hx₁.2.not_gt h.1]
  · by_cases hx₂ : x ∈ Ioo (0 : ℝ) 1 <;> simp [realHaarAtom, hx₁, hx₂]

/-- `realHaarAtom` is a `(1, ∞)`-atom on `(ℝ, volume)`. -/
theorem isBallHardyAtom_top_realHaarAtom : IsBallHardyAtom volume ∞ realHaarAtom := by
  rw [isBallHardyAtom_top_iff]
  have h1 : Integrable ((Ioo (-1 : ℝ) 0).indicator fun _ : ℝ ↦ (2 : ℝ)⁻¹) volume :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioo
  have h2 : Integrable ((Ioo (0 : ℝ) 1).indicator fun _ : ℝ ↦ (2 : ℝ)⁻¹) volume :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioo
  have hint : Integrable realHaarAtom volume := realHaarAtom_eq_sub_indicator ▸ h1.sub h2
  have hvol : volume (ball (0 : ℝ) 1) = 2 := by rw [Real.ball_eq_Ioo, Real.volume_Ioo]; norm_num
  refine ⟨hint, 0, 1, one_pos, by simp [hvol], by simp [hvol], fun x hx ↦ ?_, ?_, ?_⟩
  · rw [Real.ball_eq_Ioo, sub_eq_neg_add, zero_add, add_zero] at hx
    exact realHaarAtom_of_notMem (fun h ↦ hx ⟨h.1, h.2.trans zero_lt_one⟩)
      (fun h ↦ hx ⟨(neg_lt_zero.2 one_pos).trans h.1, h.2⟩)
  · rw [realHaarAtom_eq_sub_indicator, Pi.sub_def, integral_sub h1 h2,
      integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo,
      setIntegral_const, setIntegral_const]; simp [Real.volume_real_Ioo]
  · rw [hvol, eLpNorm_exponent_top hint.1]
    refine essSup_le_of_ae_le (2⁻¹ : ℝ≥0∞) (.of_forall fun x ↦ ?_)
    dsimp only; rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal ?_).trans_eq
      (by rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat])
    by_cases hx₁ : x ∈ Ioo (-1 : ℝ) 0
    · simp [realHaarAtom, hx₁]
    · by_cases hx₂ : x ∈ Ioo (0 : ℝ) 1 <;> simp [realHaarAtom, hx₁, hx₂]

/-- `realHaarAtom` is a `(1, q)`-atom on `(ℝ, volume)` for every `1 ≤ q ≤ ∞`. -/
theorem isBallHardyAtom_realHaarAtom {q : ℝ≥0∞} (hq : 1 ≤ q) :
    IsBallHardyAtom volume q realHaarAtom :=
  isBallHardyAtom_top_realHaarAtom.mono_exponent (zero_lt_one.trans_le hq) le_top

/-- `realHaarAtom` belongs to `MemAtomicHardy volume q` for every `1 ≤ q ≤ ∞`. -/
theorem memAtomicHardy_realHaarAtom {q : ℝ≥0∞} (hq : 1 ≤ q) :
    MemAtomicHardy volume q realHaarAtom := (isBallHardyAtom_realHaarAtom hq).memAtomicHardy

private lemma integral_indicator_Ioo_neg_one_zero_mul_realHaarAtom :
    ∫ x, (Ioo (-1 : ℝ) 0).indicator (1 : ℝ → ℝ) x * realHaarAtom x = (2 : ℝ)⁻¹ := by
  have heq : (fun x ↦ (Ioo (-1 : ℝ) 0).indicator (1 : ℝ → ℝ) x * realHaarAtom x) =
      (Ioo (-1 : ℝ) 0).indicator (fun _ ↦ (2 : ℝ)⁻¹) := by
    ext x; by_cases hx : x ∈ Ioo (-1 : ℝ) 0 <;> simp [hx]
  rw [heq, integral_indicator measurableSet_Ioo, setIntegral_const, Real.volume_real_Ioo]; norm_num

private lemma eLpNorm_top_indicator_Ioo_neg_one_zero_le :
    eLpNorm ((Ioo (-1 : ℝ) 0).indicator (1 : ℝ → ℝ)) ∞ volume ≤ 1 := by
  have hm : AEStronglyMeasurable ((Ioo (-1 : ℝ) 0).indicator (1 : ℝ → ℝ)) volume :=
    aestronglyMeasurable_const.indicator measurableSet_Ioo
  rw [eLpNorm_exponent_top hm]; refine essSup_le_of_ae_le 1 (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Ioo (-1 : ℝ) 0 <;> simp [hx]

/-- Strict positivity `0 < eAtomicHardyNorm volume q realHaarAtom` (`1 ≤ q ≤ ∞`) via pairing. -/
theorem eAtomicHardyNorm_realHaarAtom_pos {q : ℝ≥0∞} (hq : 1 ≤ q) :
    0 < eAtomicHardyNorm volume q realHaarAtom := by
  let b : ℝ → ℝ := (Ioo (-1 : ℝ) 0).indicator 1
  have hb_meas : AEStronglyMeasurable b volume :=
    aestronglyMeasurable_const.indicator measurableSet_Ioo
  have hpos_pair : (0 : ℝ≥0∞) < ‖∫ x, b x * realHaarAtom x‖ₑ := by
    rw [integral_indicator_Ioo_neg_one_zero_mul_realHaarAtom]; simp
  have ha_int : Integrable realHaarAtom volume := isBallHardyAtom_top_realHaarAtom.integrable
  refine hpos_pair.trans_le ?_
  calc ‖∫ x, b x * realHaarAtom x‖ₑ
      ≤ ∫⁻ x, ‖b x * realHaarAtom x‖ₑ ∂volume := eNorm_integral_le_lintegral_eNorm _
    _ = eLpNorm (fun x ↦ b x * realHaarAtom x) 1 volume :=
        (eLpNorm_one_eq_lintegral_eNorm (hb_meas.mul ha_int.1)).symm
    _ ≤ eLpNorm b ∞ volume * eLpNorm realHaarAtom 1 volume := by
        simpa using eLpNorm_le_eLpNorm_top_mul_eLpNorm 1 (· * ·) 1 continuous_mul
          hb_meas (.of_forall fun _ ↦ by simp)
    _ ≤ 1 * eAtomicHardyNorm volume q realHaarAtom :=
        mul_le_mul eLpNorm_top_indicator_Ioo_neg_one_zero_le
          (eLpNorm_one_le_eAtomicHardyNorm hq realHaarAtom) zero_le zero_le
    _ = eAtomicHardyNorm volume q realHaarAtom := one_mul _

/-- `Set.indicator (Ioo (-1 : ℝ) 1) 1` is integrable on `(ℝ, volume)`. -/
theorem integrable_indicator_Ioo_neg_one_one_real :
    Integrable ((Ioo (-1 : ℝ) 1).indicator (1 : ℝ → ℝ)) volume :=
  (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioo

/-- `Set.indicator (Ioo (-1 : ℝ) 1) 1` does not belong to `MemAtomicHardy volume q` for `1 ≤ q`. -/
theorem not_memAtomicHardy_indicator_Ioo_neg_one_one_real {q : ℝ≥0∞} (hq : 1 ≤ q) :
    ¬ MemAtomicHardy volume q ((Ioo (-1 : ℝ) 1).indicator (1 : ℝ → ℝ)) := by
  refine not_memAtomicHardy_of_integral_ne_zero hq ?_
  have heq : (Ioo (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) =
      (Ioo (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) := rfl
  rw [heq, integral_indicator measurableSet_Ioo, setIntegral_const, Real.volume_real_Ioo]; norm_num

/-- Non-vacuity witness in `MemAtomicHardy volume q` with positive finite norm (`1 ≤ q`). -/
theorem exists_memAtomicHardy_real {q : ℝ≥0∞} (hq : 1 ≤ q) :
    ∃ f : ℝ → ℝ, MemAtomicHardy volume q f ∧
      0 < eAtomicHardyNorm volume q f ∧ eAtomicHardyNorm volume q f < ∞ :=
  ⟨realHaarAtom, memAtomicHardy_realHaarAtom hq, eAtomicHardyNorm_realHaarAtom_pos hq,
    eAtomicHardyNorm_lt_top_iff_memAtomicHardy.2 (memAtomicHardy_realHaarAtom hq)⟩

/-- Separating witness: `∃ f : ℝ → ℝ, Integrable f volume ∧ ¬ MemAtomicHardy volume q f`. -/
theorem exists_integrable_not_memAtomicHardy_real {q : ℝ≥0∞} (hq : 1 ≤ q) :
    ∃ f : ℝ → ℝ, Integrable f volume ∧ ¬ MemAtomicHardy volume q f :=
  ⟨(Ioo (-1 : ℝ) 1).indicator 1, integrable_indicator_Ioo_neg_one_one_real,
    not_memAtomicHardy_indicator_Ioo_neg_one_one_real hq⟩

end RealWitnesses
end MeasureTheory
