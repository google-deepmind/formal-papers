/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Basic.Real.Pointwise
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.DifferenceQuotient
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.IntervalIndicator
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.Invariant
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.RadonNikodym
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Exponentially Weighted Half-Line Supremum Norm and `W^{1,\infty}` Spaces

This module introduces the exponentially weighted half-line supremum norm `expSupNorm ρ f`
(guarded by `ExpBoundedOnIci ρ f`) and the canonical exponentially weighted first-order `L^\infty`
Sobolev predicates `MemExpW1InftyPos ρ f` on `(0, ∞)` and `MemExpW1Infty ρ f` on `ℝ` built on
`TauCeti.W1p`.

## Main declarations

* `MeasureTheory.ExpBoundedOnIci`, `MeasureTheory.expBoundedOnIci_def`,
  `MeasureTheory.expBoundedOnIci_iff`: weighted boundedness on `[0, ∞)`.
* `MeasureTheory.expSupNorm`, `MeasureTheory.expSupNorm_def`, `MeasureTheory.expSupNorm_zero`,
  `MeasureTheory.expSupNorm_nonneg`, `MeasureTheory.mul_norm_le_expSupNorm`,
  `MeasureTheory.expSupNorm_le`, `MeasureTheory.expSupNorm_le_iff`,
  `MeasureTheory.ExpBoundedOnIci.mono`, `MeasureTheory.ExpBoundedOnIci.add`,
  `MeasureTheory.ExpBoundedOnIci.sub`, `MeasureTheory.ExpBoundedOnIci.smul`,
  `MeasureTheory.expSupNorm_smul`, `MeasureTheory.ExpBoundedOnIci.mul`,
  `MeasureTheory.expSupNorm_mul_le`, `MeasureTheory.ExpBoundedOnIci.tendsto_zero`,
  `MeasureTheory.ExpBoundedOnIci.mul_id_of_lt`,
  `MeasureTheory.expBoundedOnIci_exp_neg`, `MeasureTheory.expSupNorm_exp_neg`,
  `MeasureTheory.expBoundedOnIci_cexp_neg`, `MeasureTheory.expSupNorm_cexp_neg`,
  `MeasureTheory.ExpBoundedOnIci.integrableOn_Ioi`,
  `MeasureTheory.norm_integral_Ioi_le_of_expBoundedOnIci`,
  `MeasureTheory.ExpBoundedOnIci.tailIntegral`, `MeasureTheory.expSupNorm_tailIntegral_le`,
  `MeasureTheory.expSupNorm_eq_zero_of_not_expBoundedOnIci`, `MeasureTheory.expSupNorm_zero_id`.
* `MeasureTheory.MemExpW1InftyPos`, `MeasureTheory.memExpW1InftyPos_def`,
  `MeasureTheory.memExpW1InftyPos_iff`, `MeasureTheory.MemExpW1Infty`,
  `MeasureTheory.memExpW1Infty_def`, `MeasureTheory.memExpW1Infty_iff`: canonical `W^{1,\infty}`
  predicates and weak-derivative characterizations.
* `MeasureTheory.MemExpW1Infty.memLp_two`, `MeasureTheory.MemExpW1Infty.integrable`,
  `MeasureTheory.MemExpW1Infty.continuous_rep`, `MeasureTheory.MemExpW1Infty.expBoundedOnIci`,
  `MeasureTheory.MemExpW1Infty.translate_pos`,
  `MeasureTheory.memExpW1InftyPos_of_locallyLipschitzOn`,
  `MeasureTheory.memExpW1Infty_of_locallyLipschitzOn`.

## References

* J. Douglas Wright, *A simple model of radiating solitary waves*, arXiv:2202.06339 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval NNReal Pointwise Topology

/-! ### Section 1: Exponentially weighted half-line supremum norm -/

section ExpSupNorm

/-- Exponential weighted boundedness on `[0, ∞)`: `t ↦ exp (ρ * t) * ‖f t‖` is bounded above
on `Set.Ici 0`. -/
@[expose] def ExpBoundedOnIci (ρ : ℝ) {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) : Prop :=
  BddAbove ((fun t : ℝ ↦ Real.exp (ρ * t) * ‖f t‖) '' Set.Ici 0)

/-- Definitional unfolding of `ExpBoundedOnIci`. -/
theorem expBoundedOnIci_def (ρ : ℝ) {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) :
    ExpBoundedOnIci ρ f ↔ BddAbove ((fun t : ℝ ↦ Real.exp (ρ * t) * ‖f t‖) '' Set.Ici 0) :=
  Iff.rfl

/-- Characterization of `ExpBoundedOnIci ρ f` by a uniform pointwise bound on `[0, ∞)`. -/
@[simp, grind =]
theorem expBoundedOnIci_iff (ρ : ℝ) {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) :
    ExpBoundedOnIci ρ f ↔ ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → Real.exp (ρ * t) * ‖f t‖ ≤ C := by
  simp [ExpBoundedOnIci, bddAbove_def]

/-- Exponentially weighted half-line supremum norm `sup_{t ≥ 0} exp (ρ * t) * ‖f t‖`, returning
`0` when unbounded above. -/
@[expose] def expSupNorm (ρ : ℝ) {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) : ℝ :=
  sSup ((fun t : ℝ ↦ Real.exp (ρ * t) * ‖f t‖) '' Set.Ici 0)

/-- Definitional unfolding of `expSupNorm`. -/
theorem expSupNorm_def (ρ : ℝ) {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) :
    expSupNorm ρ f = sSup ((fun t : ℝ ↦ Real.exp (ρ * t) * ‖f t‖) '' Set.Ici 0) := rfl

/-- The weighted half-line supremum norm `expSupNorm ρ f` is always non-negative. -/
theorem expSupNorm_nonneg (ρ : ℝ) {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) :
    0 ≤ expSupNorm ρ f :=
  Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

/-- Pointwise weighted norm bound on `[0, ∞)` guarded by `ExpBoundedOnIci`. -/
theorem mul_norm_le_expSupNorm {ρ : ℝ} {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : ExpBoundedOnIci ρ f) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (ρ * t) * ‖f t‖ ≤ expSupNorm ρ f := le_csSup hf ⟨t, ht, rfl⟩

/-- Pointwise norm decay bound on `[0, ∞)` guarded by `ExpBoundedOnIci`. -/
theorem norm_le_expSupNorm_mul_exp_neg {ρ : ℝ} {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : ExpBoundedOnIci ρ f) {t : ℝ} (ht : 0 ≤ t) :
    ‖f t‖ ≤ expSupNorm ρ f * Real.exp (-(ρ * t)) :=
  (by rw [mul_assoc, mul_comm ‖f t‖, ← mul_assoc, Real.exp_neg,
      mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul] :
      ‖f t‖ = (Real.exp (ρ * t) * ‖f t‖) * Real.exp (-(ρ * t))) ▸
    mul_le_mul_of_nonneg_right (mul_norm_le_expSupNorm hf ht) (Real.exp_pos _).le

/-- Upper bound `expSupNorm ρ f ≤ C` from a uniform pointwise bound on `[0, ∞)`. -/
theorem expSupNorm_le {ρ : ℝ} {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {C : ℝ}
    (hC : ∀ t : ℝ, 0 ≤ t → Real.exp (ρ * t) * ‖f t‖ ≤ C) : expSupNorm ρ f ≤ C :=
  csSup_le ⟨_, 0, le_rfl, rfl⟩ fun _ ⟨t, ht, hx⟩ ↦ hx ▸ hC t ht

/-- Characterization of `expSupNorm ρ f ≤ C` under `ExpBoundedOnIci`. -/
theorem expSupNorm_le_iff {ρ : ℝ} {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : ExpBoundedOnIci ρ f) {C : ℝ} :
    expSupNorm ρ f ≤ C ↔ ∀ t : ℝ, 0 ≤ t → Real.exp (ρ * t) * ‖f t‖ ≤ C :=
  ⟨fun h _ ht ↦ (mul_norm_le_expSupNorm hf ht).trans h, expSupNorm_le⟩

/-- The weighted half-line supremum norm of the zero function is `0`. -/
@[simp] theorem expSupNorm_zero (ρ : ℝ) {E : Type*} [NormedAddCommGroup E] :
    expSupNorm ρ (0 : ℝ → E) = 0 :=
  le_antisymm (expSupNorm_le fun _ _ ↦ by simp) (expSupNorm_nonneg _ _)

/-- Negation preserves `expSupNorm`. -/
@[simp] theorem expSupNorm_neg (ρ : ℝ) {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) :
    expSupNorm ρ (-f) = expSupNorm ρ f := by simp [expSupNorm_def]

/-- Monotonicity of `ExpBoundedOnIci` under lowering the exponential weight `ρ' ≤ ρ`. -/
theorem ExpBoundedOnIci.mono {ρ ρ' : ℝ} {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : ExpBoundedOnIci ρ f) (hρ : ρ' ≤ ρ) : ExpBoundedOnIci ρ' f := by
  rw [expBoundedOnIci_iff] at hf ⊢; obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun t ht ↦ (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hρ ht)) (norm_nonneg _)).trans (hC t ht)⟩

/-- Monotonicity of `expSupNorm` in the weight parameter under `ExpBoundedOnIci`. -/
theorem expSupNorm_le_of_le {ρ ρ' : ℝ} {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : ExpBoundedOnIci ρ f) (hρ : ρ' ≤ ρ) : expSupNorm ρ' f ≤ expSupNorm ρ f :=
  expSupNorm_le fun _ ht ↦ (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hρ ht)) (norm_nonneg _)).trans
      (mul_norm_le_expSupNorm hf ht)

/-- Closure of `ExpBoundedOnIci` under negation. -/
theorem ExpBoundedOnIci.neg {ρ : ℝ} {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : ExpBoundedOnIci ρ f) : ExpBoundedOnIci ρ (-f) := by
  simpa [expBoundedOnIci_iff] using (expBoundedOnIci_iff ρ f).mp hf

/-- Closure of `ExpBoundedOnIci` under pointwise addition. -/
theorem ExpBoundedOnIci.add {ρ : ℝ} {E : Type*} [NormedAddCommGroup E] {f g : ℝ → E}
    (hf : ExpBoundedOnIci ρ f) (hg : ExpBoundedOnIci ρ g) : ExpBoundedOnIci ρ (f + g) :=
  (expBoundedOnIci_iff ρ (f + g)).mpr ⟨expSupNorm ρ f + expSupNorm ρ g, fun _ ht ↦
    (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le).trans
      ((mul_add (Real.exp _) _ _).symm ▸
        add_le_add (mul_norm_le_expSupNorm hf ht) (mul_norm_le_expSupNorm hg ht))⟩

/-- Triangle inequality for `expSupNorm` guarded by `ExpBoundedOnIci`. -/
theorem expSupNorm_add_le {ρ : ℝ} {E : Type*} [NormedAddCommGroup E] {f g : ℝ → E}
    (hf : ExpBoundedOnIci ρ f) (hg : ExpBoundedOnIci ρ g) :
    expSupNorm ρ (f + g) ≤ expSupNorm ρ f + expSupNorm ρ g :=
  expSupNorm_le fun _ ht ↦ (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le).trans
    ((mul_add (Real.exp _) _ _).symm ▸
      add_le_add (mul_norm_le_expSupNorm hf ht) (mul_norm_le_expSupNorm hg ht))

/-- Closure of `ExpBoundedOnIci` under scalar multiplication. -/
theorem ExpBoundedOnIci.smul {ρ : ℝ} {𝕜 E : Type*} [SeminormedRing 𝕜] [NormedAddCommGroup E]
    [Module 𝕜 E] [IsBoundedSMul 𝕜 E] {f : ℝ → E} (hf : ExpBoundedOnIci ρ f) (c : 𝕜) :
    ExpBoundedOnIci ρ (c • f) :=
  (expBoundedOnIci_iff ρ (c • f)).mpr ⟨‖c‖ * expSupNorm ρ f, fun t ht ↦
    (mul_le_mul_of_nonneg_left (norm_smul_le c (f t)) (Real.exp_pos _).le).trans
      ((by ring : Real.exp (ρ * t) * (‖c‖ * ‖f t‖) = ‖c‖ * (Real.exp (ρ * t) * ‖f t‖)) ▸
        mul_le_mul_of_nonneg_left (mul_norm_le_expSupNorm hf ht) (norm_nonneg c))⟩

/-- Quantitative exponential-absorption bound: `t * exp (-(δ * t)) ≤ δ⁻¹` for `δ > 0`. -/
theorem mul_exp_neg_le_inv {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : t * Real.exp (-(δ * t)) ≤ δ⁻¹ := by
  have h1 : δ * t ≤ Real.exp (δ * t) := by linarith [Real.add_one_le_exp (δ * t)]
  have h2 : δ * (t * Real.exp (-(δ * t))) ≤ 1 :=
    (by ring : δ * (t * Real.exp (-(δ * t))) = (δ * t) * Real.exp (-(δ * t))) ▸
      (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
  rwa [← le_div_iff₀' hδ, one_div] at h2

/-- Multiplying an `ExpBoundedOnIci ρ f` function by `t` preserves `ExpBoundedOnIci` at any
strictly smaller weight `ρ' < ρ`. -/
theorem ExpBoundedOnIci.mul_id_of_lt {ρ ρ' : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : ExpBoundedOnIci ρ f) (hρ : ρ' < ρ) :
    ExpBoundedOnIci ρ' (fun t ↦ t • f t) := by
  have hδ : 0 < ρ - ρ' := sub_pos.mpr hρ
  refine (expBoundedOnIci_iff ρ' (fun t ↦ t • f t)).mpr
    ⟨(ρ - ρ')⁻¹ * expSupNorm ρ f, fun t ht ↦ ?_⟩
  have hexp : Real.exp (ρ' * t) * t = (t * Real.exp (-((ρ - ρ') * t))) * Real.exp (ρ * t) := by
    rw [mul_comm (Real.exp (ρ' * t)) t, mul_assoc, ← Real.exp_add]; congr 2; ring
  calc Real.exp (ρ' * t) * ‖t • f t‖
      = (t * Real.exp (-((ρ - ρ') * t))) * (Real.exp (ρ * t) * ‖f t‖) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]; linear_combination ‖f t‖ * hexp
    _ ≤ (ρ - ρ')⁻¹ * expSupNorm ρ f := mul_le_mul (mul_exp_neg_le_inv hδ t)
        (mul_norm_le_expSupNorm hf ht) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
        (by positivity)

/-- Real-to-complex coercion preserves `ExpBoundedOnIci`. -/
theorem ExpBoundedOnIci.ofReal {ρ : ℝ} {f : ℝ → ℝ} (hf : ExpBoundedOnIci ρ f) :
    ExpBoundedOnIci ρ (fun t : ℝ ↦ (f t : ℂ)) := by
  simpa [ExpBoundedOnIci, Complex.norm_real] using hf

/-- Real-to-complex coercion preserves `expSupNorm`. -/
theorem expSupNorm_ofReal (ρ : ℝ) (f : ℝ → ℝ) :
    expSupNorm ρ (fun t : ℝ ↦ (f t : ℂ)) = expSupNorm ρ f := by
  simp [expSupNorm_def, Complex.norm_real]

/-- When `t ↦ exp (ρ * t) * ‖f t‖` is unbounded on `[0, ∞)`, `expSupNorm ρ f = 0`. -/
theorem expSupNorm_eq_zero_of_not_expBoundedOnIci {ρ : ℝ} {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : ¬ ExpBoundedOnIci ρ f) : expSupNorm ρ f = 0 :=
  Real.sSup_of_not_bddAbove hf

/-- Sharpness witness for the totalized `sSup` default: `expSupNorm 0 (fun t : ℝ ↦ t) = 0`. -/
theorem expSupNorm_zero_id : expSupNorm 0 (fun t : ℝ ↦ t) = 0 := by
  refine expSupNorm_eq_zero_of_not_expBoundedOnIci ?_
  rw [expBoundedOnIci_iff]; rintro ⟨C, hC⟩
  have hle := hC (max C 0 + 1) (by positivity)
  simp only [zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs] at hle
  rw [abs_of_pos (by positivity : 0 < max C 0 + 1)] at hle; linarith [le_max_left C 0]

/-- The image of `[0, ∞)` under `t ↦ exp (ρ * t) * ‖f t‖` is nonempty. -/
theorem nonempty_expWeight_image (ρ : ℝ) {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) :
    ((fun t : ℝ ↦ Real.exp (ρ * t) * ‖f t‖) '' Set.Ici 0).Nonempty :=
  ⟨Real.exp (ρ * 0) * ‖f 0‖, 0, Set.self_mem_Ici, rfl⟩

/-- The zero function satisfies `ExpBoundedOnIci ρ` for every `ρ : ℝ`. -/
theorem expBoundedOnIci_zero (ρ : ℝ) {E : Type*} [NormedAddCommGroup E] :
    ExpBoundedOnIci ρ (0 : ℝ → E) :=
  (expBoundedOnIci_iff ρ 0).mpr ⟨0, fun _ _ ↦ by simp⟩

/-- Closure of `ExpBoundedOnIci` under pointwise subtraction. -/
theorem ExpBoundedOnIci.sub {ρ : ℝ} {E : Type*} [NormedAddCommGroup E] {f g : ℝ → E}
    (hf : ExpBoundedOnIci ρ f) (hg : ExpBoundedOnIci ρ g) : ExpBoundedOnIci ρ (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- Triangle inequality for subtraction in `expSupNorm` guarded by `ExpBoundedOnIci`. -/
theorem expSupNorm_sub_le {ρ : ℝ} {E : Type*} [NormedAddCommGroup E] {f g : ℝ → E}
    (hf : ExpBoundedOnIci ρ f) (hg : ExpBoundedOnIci ρ g) :
    expSupNorm ρ (f - g) ≤ expSupNorm ρ f + expSupNorm ρ g := by
  rw [sub_eq_add_neg]; simpa [expSupNorm_neg] using expSupNorm_add_le hf hg.neg

/-- Homogeneity of `expSupNorm` under scalar multiplication. -/
theorem expSupNorm_smul (ρ : ℝ) {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (c : 𝕜) (f : ℝ → E) :
    expSupNorm ρ (c • f) = ‖c‖ * expSupNorm ρ f := by
  rw [expSupNorm_def, expSupNorm_def]
  have hset :
      (fun t : ℝ ↦ Real.exp (ρ * t) * ‖(c • f) t‖) '' Set.Ici (0 : ℝ) =
        ‖c‖ • ((fun t : ℝ ↦ Real.exp (ρ * t) * ‖f t‖) '' Set.Ici (0 : ℝ)) := by
    ext x
    simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul, Pi.smul_apply, norm_smul]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨Real.exp (ρ * t) * ‖f t‖, ⟨t, ht, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨t, ht, by ring⟩
  rw [hset, Real.sSup_smul_of_nonneg (norm_nonneg c), smul_eq_mul]

/-- Pointwise multiplication maps `ExpBoundedOnIci ρ₁` and `ExpBoundedOnIci ρ₂` into
`ExpBoundedOnIci (ρ₁ + ρ₂)` for any normed ring `R`. -/
theorem ExpBoundedOnIci.mul {ρ₁ ρ₂ : ℝ} {R : Type*} [NormedRing R] {f g : ℝ → R}
    (hf : ExpBoundedOnIci ρ₁ f) (hg : ExpBoundedOnIci ρ₂ g) :
    ExpBoundedOnIci (ρ₁ + ρ₂) (fun t ↦ f t * g t) := by
  refine (expBoundedOnIci_iff (ρ₁ + ρ₂) _).mpr
    ⟨expSupNorm ρ₁ f * expSupNorm ρ₂ g, fun t ht ↦ ?_⟩
  calc
    Real.exp ((ρ₁ + ρ₂) * t) * ‖f t * g t‖
        ≤ Real.exp ((ρ₁ + ρ₂) * t) * (‖f t‖ * ‖g t‖) :=
      mul_le_mul_of_nonneg_left (norm_mul_le _ _) (Real.exp_nonneg _)
    _ = (Real.exp (ρ₁ * t) * ‖f t‖) * (Real.exp (ρ₂ * t) * ‖g t‖) := by
      rw [add_mul, Real.exp_add]; ring
    _ ≤ expSupNorm ρ₁ f * expSupNorm ρ₂ g :=
      mul_le_mul (mul_norm_le_expSupNorm hf ht) (mul_norm_le_expSupNorm hg ht)
        (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) (expSupNorm_nonneg ρ₁ f)

/-- Submultiplicativity of `expSupNorm` across weights in a normed ring `R`. -/
theorem expSupNorm_mul_le {ρ₁ ρ₂ : ℝ} {R : Type*} [NormedRing R] {f g : ℝ → R}
    (hf : ExpBoundedOnIci ρ₁ f) (hg : ExpBoundedOnIci ρ₂ g) :
    expSupNorm (ρ₁ + ρ₂) (fun t ↦ f t * g t) ≤ expSupNorm ρ₁ f * expSupNorm ρ₂ g := by
  refine expSupNorm_le fun t ht ↦ ?_
  calc
    Real.exp ((ρ₁ + ρ₂) * t) * ‖f t * g t‖
        ≤ Real.exp ((ρ₁ + ρ₂) * t) * (‖f t‖ * ‖g t‖) :=
      mul_le_mul_of_nonneg_left (norm_mul_le _ _) (Real.exp_nonneg _)
    _ = (Real.exp (ρ₁ * t) * ‖f t‖) * (Real.exp (ρ₂ * t) * ‖g t‖) := by
      rw [add_mul, Real.exp_add]; ring
    _ ≤ expSupNorm ρ₁ f * expSupNorm ρ₂ g :=
      mul_le_mul (mul_norm_le_expSupNorm hf ht) (mul_norm_le_expSupNorm hg ht)
        (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (expSupNorm_nonneg ρ₁ f)

/-- Every function satisfying `ExpBoundedOnIci ρ f` with `0 < ρ` decays to `0` at `+∞`. -/
theorem ExpBoundedOnIci.tendsto_zero {ρ : ℝ} {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hρ : 0 < ρ) (hf : ExpBoundedOnIci ρ f) : Filter.Tendsto f Filter.atTop (nhds 0) := by
  have hmul : Filter.Tendsto (fun t : ℝ ↦ -(ρ * t)) Filter.atTop Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hρ Filter.tendsto_id)
  have hexp :
      Filter.Tendsto (fun t : ℝ ↦ expSupNorm ρ f * Real.exp (-(ρ * t)))
        Filter.atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hmul).const_mul (expSupNorm ρ f)
  refine squeeze_zero_norm' ?_ hexp
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  exact norm_le_expSupNorm_mul_exp_neg hf ht

/-- Real decaying exponentials `t ↦ Real.exp (-a * t)` satisfy `ExpBoundedOnIci ρ` whenever
`ρ ≤ a`. -/
theorem expBoundedOnIci_exp_neg {ρ a : ℝ} (h : ρ ≤ a) :
    ExpBoundedOnIci ρ (fun t : ℝ ↦ Real.exp (-a * t)) := by
  refine (expBoundedOnIci_iff ρ _).mpr ⟨1, fun t ht ↦ ?_⟩
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
  exact Real.exp_le_one_iff.mpr (by nlinarith)

/-- The `expSupNorm` of `t ↦ Real.exp (-a * t)` equals `1` whenever `ρ ≤ a`. -/
theorem expSupNorm_exp_neg {ρ a : ℝ} (h : ρ ≤ a) :
    expSupNorm ρ (fun t : ℝ ↦ Real.exp (-a * t)) = 1 := by
  apply le_antisymm
  · refine expSupNorm_le fun t ht ↦ ?_
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  · simpa using mul_norm_le_expSupNorm (expBoundedOnIci_exp_neg h) (le_refl (0 : ℝ))

/-- Complex decaying exponentials `t ↦ Complex.exp (-α * t)` satisfy `ExpBoundedOnIci ρ`
whenever `ρ ≤ α.re`. -/
theorem expBoundedOnIci_cexp_neg {ρ : ℝ} {α : ℂ} (h : ρ ≤ α.re) :
    ExpBoundedOnIci ρ (fun t : ℝ ↦ Complex.exp (-α * (t : ℂ))) := by
  refine (expBoundedOnIci_iff ρ _).mpr ⟨1, fun t ht ↦ ?_⟩
  rw [Complex.norm_exp]
  have hre : (-α * (t : ℂ)).re = -α.re * t := by simp
  rw [hre, ← Real.exp_add]
  exact Real.exp_le_one_iff.mpr (by nlinarith)

/-- The `expSupNorm` of `t ↦ Complex.exp (-α * t)` equals `1` whenever `ρ ≤ α.re`. -/
theorem expSupNorm_cexp_neg {ρ : ℝ} {α : ℂ} (h : ρ ≤ α.re) :
    expSupNorm ρ (fun t : ℝ ↦ Complex.exp (-α * (t : ℂ))) = 1 := by
  apply le_antisymm
  · refine expSupNorm_le fun t ht ↦ ?_
    rw [Complex.norm_exp]
    have hre : (-α * (t : ℂ)).re = -α.re * t := by simp
    rw [hre, ← Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  · simpa using mul_norm_le_expSupNorm (expBoundedOnIci_cexp_neg h) (le_refl (0 : ℝ))

/-- Any measurable function satisfying `ExpBoundedOnIci ρ f` with `0 < ρ` is Bochner integrable on
`(t₀, ∞)` for every `t₀ ≥ 0`. -/
theorem ExpBoundedOnIci.integrableOn_Ioi {ρ t₀ : ℝ} {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hρ : 0 < ρ)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi t₀)))
    (hf : ExpBoundedOnIci ρ f) (ht₀ : 0 ≤ t₀) :
    IntegrableOn f (Set.Ioi t₀) volume := by
  have hdom :
      IntegrableOn (fun s : ℝ ↦ Real.exp (-ρ * s) * expSupNorm ρ f)
        (Set.Ioi t₀) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hρ) t₀).mul_const (expSupNorm ρ f)
  refine hdom.mono' hf_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : 0 ≤ s := ht₀.trans (le_of_lt hs)
  simpa [neg_mul, mul_comm] using norm_le_expSupNorm_mul_exp_neg hf hs0

/-- Norm bound for the improper tail integral `∫ s in Set.Ioi t₀, f s` when `0 < ρ` and
`0 ≤ t₀`. -/
theorem norm_integral_Ioi_le_of_expBoundedOnIci {ρ t₀ : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hρ : 0 < ρ) (hf : ExpBoundedOnIci ρ f) (ht₀ : 0 ≤ t₀) :
    ‖∫ s in Set.Ioi t₀, f s‖ ≤ Real.exp (-(ρ * t₀)) / ρ * expSupNorm ρ f := by
  by_cases hint : IntegrableOn f (Set.Ioi t₀) volume
  · have hdom :
        IntegrableOn (fun s : ℝ ↦ Real.exp (-ρ * s) * expSupNorm ρ f)
          (Set.Ioi t₀) volume :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hρ) t₀).mul_const (expSupNorm ρ f)
    have hle :
        (∫ s in Set.Ioi t₀, ‖f s‖) ≤
          ∫ s in Set.Ioi t₀, Real.exp (-ρ * s) * expSupNorm ρ f := by
      refine integral_mono_ae hint.norm hdom ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 ≤ s := ht₀.trans (le_of_lt hs)
      simpa [neg_mul, mul_comm] using norm_le_expSupNorm_mul_exp_neg hf hs0
    have heval :
        (∫ s in Set.Ioi t₀, Real.exp (-ρ * s) * expSupNorm ρ f) =
          Real.exp (-(ρ * t₀)) / ρ * expSupNorm ρ f := by
      rw [integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.mpr hρ) t₀, neg_mul]
      ring
    exact (norm_integral_le_integral_norm _).trans (hle.trans_eq heval)
  · rw [integral_undef hint, norm_zero]
    exact mul_nonneg (div_nonneg (Real.exp_nonneg _) hρ.le) (expSupNorm_nonneg ρ f)

/-- The tail-integral operator `t₀ ↦ ∫ s in Set.Ioi t₀, f s` preserves `ExpBoundedOnIci ρ` for
`0 < ρ`. -/
theorem ExpBoundedOnIci.tailIntegral {ρ : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hρ : 0 < ρ) (hf : ExpBoundedOnIci ρ f) :
    ExpBoundedOnIci ρ (fun t₀ : ℝ ↦ ∫ s in Set.Ioi t₀, f s) := by
  refine (expBoundedOnIci_iff ρ _).mpr ⟨expSupNorm ρ f / ρ, fun t₀ ht₀ ↦ ?_⟩
  have h := norm_integral_Ioi_le_of_expBoundedOnIci hρ hf ht₀
  calc
    Real.exp (ρ * t₀) * ‖∫ s in Set.Ioi t₀, f s‖
        ≤ Real.exp (ρ * t₀) * (Real.exp (-(ρ * t₀)) / ρ * expSupNorm ρ f) :=
      mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)
    _ = (Real.exp (ρ * t₀) * Real.exp (-(ρ * t₀))) * (expSupNorm ρ f / ρ) := by ring
    _ = expSupNorm ρ f / ρ := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- Operator-norm bound for the tail integral under `ExpBoundedOnIci ρ f` when `0 < ρ`. -/
theorem expSupNorm_tailIntegral_le {ρ : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hρ : 0 < ρ) (hf : ExpBoundedOnIci ρ f) :
    expSupNorm ρ (fun t₀ : ℝ ↦ ∫ s in Set.Ioi t₀, f s) ≤ expSupNorm ρ f / ρ := by
  refine expSupNorm_le fun t₀ ht₀ ↦ ?_
  have h := norm_integral_Ioi_le_of_expBoundedOnIci hρ hf ht₀
  calc
    Real.exp (ρ * t₀) * ‖∫ s in Set.Ioi t₀, f s‖
        ≤ Real.exp (ρ * t₀) * (Real.exp (-(ρ * t₀)) / ρ * expSupNorm ρ f) :=
      mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)
    _ = (Real.exp (ρ * t₀) * Real.exp (-(ρ * t₀))) * (expSupNorm ρ f / ρ) := by ring
    _ = expSupNorm ρ f / ρ := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

end ExpSupNorm

/-! ### Section 2: Canonical exponentially weighted `W^{1,\infty}` spaces -/

section WeightedSobolev

/-- Derivative of `y ↦ Real.exp (c * |y|)` away from `0`. -/
theorem hasDerivAt_exp_mul_abs (c : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (c * |y|))
      ((if 0 < x then c else -c) * Real.exp (c * |x|)) x := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · have hev : (fun y : ℝ ↦ Real.exp (c * |y|)) =ᶠ[𝓝 x] fun y ↦ Real.exp (c * (-y)) :=
      eventuallyEq_of_mem (isOpen_Iio.mem_nhds hlt) fun y hy ↦ by rw [abs_of_neg hy]
    simp only [not_lt.mpr hlt.le, ↓reduceIte, abs_of_neg hlt]
    exact ((by simpa [mul_comm] using ((hasDerivAt_id x).neg.const_mul c).exp :
      HasDerivAt (fun y : ℝ ↦ Real.exp (c * (-y))) (-c * Real.exp (c * (-x))) x)
      ).congr_of_eventuallyEq hev
  · exact absurd rfl hx
  · have hev : (fun y : ℝ ↦ Real.exp (c * |y|)) =ᶠ[𝓝 x] fun y ↦ Real.exp (c * y) :=
      eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hgt) fun y hy ↦ by rw [abs_of_pos hy]
    simp only [hgt, ↓reduceIte, abs_of_pos hgt]
    exact ((by simpa [mul_comm] using ((hasDerivAt_id x).const_mul c).exp :
      HasDerivAt (fun y : ℝ ↦ Real.exp (c * y)) (c * Real.exp (c * x)) x)
      ).congr_of_eventuallyEq hev

private lemma hasWeakLineDerivOn_exp_mul_abs_smul (c : ℝ) {u u' : ℝ → ℝ}
    (h : TauCeti.HasWeakLineDerivOn volume ⊤ u u' 1) :
    TauCeti.HasWeakLineDerivOn volume ⊤ (fun x ↦ Real.exp (c * |x|) * u x)
      (fun x ↦ Real.exp (c * |x|) * u' x + (if 0 < x then c else -c) * Real.exp (c * |x|) * u x)
      1 := by
  have hlin : LipschitzWith ‖c‖₊ (fun x : ℝ ↦ c * |x|) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, ← mul_sub, abs_mul, coe_nnNorm, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y) (abs_nonneg c)
  have hloc := (Real.contDiff_exp.of_le le_top).locallyLipschitz.comp hlin.locallyLipschitz
  refine TauCeti.hasWeakLineDerivOn_iff_forall_isCompact_closure.mpr fun V hVc _ ↦ ?_
  obtain ⟨K, hK⟩ := (hloc.locallyLipschitzOn.mono subset_closure).exists_lipschitzOnWith_of_compact
    hVc
  refine (((h.mono (le_top : V ≤ ⊤)).lipschitzOnWith_smul (hK.mono subset_closure)).congr_ae
    (Eventually.of_forall fun _ ↦ rfl)).congr_ae_deriv ?_
  filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with x hx
  have hd := (hasDerivAt_exp_mul_abs c hx).deriv
  dsimp only [Function.comp_def, smul_eq_mul] at *
  rw [TauCeti.lineDeriv_one, hd]

private lemma hasWeakLineDerivOn_exp_mul_smul (c : ℝ) {Ω : Opens ℝ} {u u' : ℝ → ℝ}
    (h : TauCeti.HasWeakLineDerivOn volume Ω u u' 1) :
    TauCeti.HasWeakLineDerivOn volume Ω (fun t ↦ Real.exp (c * t) * u t)
      (fun t ↦ Real.exp (c * t) * u' t + c * Real.exp (c * t) * u t) 1 := by
  have hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ ↦ Real.exp (c * t)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  refine ((h.contDiff_smul hψ).congr_ae (Eventually.of_forall fun _ ↦ rfl)).congr_ae_deriv
    (Eventually.of_forall fun t ↦ ?_)
  have hd : HasDerivAt (fun y : ℝ ↦ Real.exp (c * y)) (c * Real.exp (c * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul c).exp
  simp only [smul_eq_mul, fderiv_eq_smul_deriv, hd.deriv]; ring

private lemma hasWeakFDerivOn_of_hasWeakLineDerivOn_one {Ω : Opens ℝ} {u u' : ℝ → ℝ}
    (h : TauCeti.HasWeakLineDerivOn volume Ω u u' 1) :
    TauCeti.HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (u' x)) :=
  TauCeti.hasWeakFDerivOn_iff.mpr fun v ↦ by
    have hv : TauCeti.HasWeakLineDerivOn volume Ω u (fun x ↦ innerSL ℝ (u' x) v) (v • 1) :=
      (h.smul_direction v).congr_ae_deriv (Eventually.of_forall fun x ↦ by simp [smul_eq_mul])
    simpa only [smul_eq_mul, mul_one] using hv

/-- Exponentially weighted `W^{1,\infty}` membership on the positive half-line `(0, ∞)`:
there exists `U ∈ W^{1,\infty}((0, ∞))` representing `t ↦ exp (ρ * t) * f t`. -/
@[expose] def MemExpW1InftyPos (ρ : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ U : TauCeti.W1p (volume : Measure ℝ) ⟨Set.Ioi 0, isOpen_Ioi⟩ ⊤,
    (TauCeti.W1p.value U : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioi 0)]
      fun t ↦ Real.exp (ρ * t) * f t

/-- Definitional unfolding of `MemExpW1InftyPos`. -/
theorem memExpW1InftyPos_def (ρ : ℝ) (f : ℝ → ℝ) :
    MemExpW1InftyPos ρ f ↔
      ∃ U : TauCeti.W1p (volume : Measure ℝ) ⟨Set.Ioi 0, isOpen_Ioi⟩ ⊤,
        (TauCeti.W1p.value U : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioi 0)]
          fun t ↦ Real.exp (ρ * t) * f t := Iff.rfl

/-- Characterization of `MemExpW1InftyPos ρ f` in terms of `L^\infty` exponential weights of `f`
and its weak derivative `f'` on `(0, ∞)`. -/
theorem memExpW1InftyPos_iff {ρ : ℝ} {f : ℝ → ℝ} :
    MemExpW1InftyPos ρ f ↔
      MemLp (fun t ↦ Real.exp (ρ * t) * f t) ⊤ (volume.restrict (Set.Ioi 0)) ∧
        ∃ f' : ℝ → ℝ,
          TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioi 0, isOpen_Ioi⟩ f f' 1 ∧
          MemLp (fun t ↦ Real.exp (ρ * t) * f' t) ⊤ (volume.restrict (Set.Ioi 0)) := by
  constructor
  · rintro ⟨U, hU⟩
    have hg := (Lp.memLp (TauCeti.W1p.value U)).ae_eq hU
    have hweakG : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioi 0, isOpen_Ioi⟩
        (fun t ↦ Real.exp (ρ * t) * f t) (TauCeti.W1p.gradient U) 1 :=
      (((TauCeti.W1p.hasWeakFDerivOn U).hasWeakLineDerivOn (1 : ℝ)).congr_ae hU).congr_ae_deriv
        (Eventually.of_forall fun _ ↦ by simp)
    have hweakF := hasWeakLineDerivOn_exp_mul_smul (-ρ) hweakG
    have hf_eq : (fun t ↦ Real.exp (-ρ * t) * (Real.exp (ρ * t) * f t)) = f := by
      ext t; rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
    rw [hf_eq] at hweakF
    refine ⟨hg, _, hweakF, ((Lp.memLp (TauCeti.W1p.gradient U)).add (hg.const_smul (-ρ))).ae_eq
      (Eventually.of_forall fun t ↦ ?_)⟩
    have h1 : Real.exp (ρ * t) * Real.exp (-ρ * t) = 1 := by
      rw [← Real.exp_add, show ρ * t + -ρ * t = 0 by ring, Real.exp_zero]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-TauCeti.W1p.gradient U t + ρ * (Real.exp (ρ * t) * f t)) * h1
  · rintro ⟨hf, f', hweak, hf'⟩
    have hg' : MemLp (fun t ↦ Real.exp (ρ * t) * f' t + ρ * Real.exp (ρ * t) * f t) ⊤
        (volume.restrict (Set.Ioi 0)) :=
      (hf'.add (hf.const_smul ρ)).ae_eq (Eventually.of_forall fun t ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
    obtain ⟨U, hU, _⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
      hf (hg'.continuousLinearMap_comp (innerSL ℝ))
      (hasWeakFDerivOn_of_hasWeakLineDerivOn_one (hasWeakLineDerivOn_exp_mul_smul ρ hweak))
    exact ⟨U, hU⟩

/-- Exponentially weighted whole-line `W^{1,\infty}` membership: there exists `U ∈ W^{1,\infty}(ℝ)`
representing `x ↦ exp (ρ * |x|) * f x`. -/
@[expose] def MemExpW1Infty (ρ : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ U : TauCeti.W1p (volume : Measure ℝ) ⊤ ⊤,
    (TauCeti.W1p.value U : ℝ → ℝ) =ᵐ[volume] fun x ↦ Real.exp (ρ * |x|) * f x

/-- Definitional unfolding of `MemExpW1Infty`. -/
theorem memExpW1Infty_def (ρ : ℝ) (f : ℝ → ℝ) :
    MemExpW1Infty ρ f ↔
      ∃ U : TauCeti.W1p (volume : Measure ℝ) ⊤ ⊤,
        (TauCeti.W1p.value U : ℝ → ℝ) =ᵐ[volume] fun x ↦ Real.exp (ρ * |x|) * f x := Iff.rfl

private lemma memLp_top_absSign_mul {c : ℝ} {g : ℝ → ℝ} (hg : MemLp g ⊤ volume) :
    MemLp (fun x ↦ (if 0 < x then c else -c) * g x) ⊤ volume := by
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ if 0 < x then c else -c) volume :=
    (measurable_const.ite measurableSet_Ioi measurable_const).aestronglyMeasurable
  refine MemLp.of_le (hg.const_mul |c|) (hm.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_abs]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _); split_ifs <;> simp

/-- Characterization of `MemExpW1Infty ρ f` in terms of `L^\infty` exponential weights of `f` and
its whole-line weak derivative `f'`. -/
theorem memExpW1Infty_iff {ρ : ℝ} {f : ℝ → ℝ} :
    MemExpW1Infty ρ f ↔
      MemLp (fun x ↦ Real.exp (ρ * |x|) * f x) ⊤ volume ∧
        ∃ f' : ℝ → ℝ,
          TauCeti.HasWeakLineDerivOn volume ⊤ f f' 1 ∧
          MemLp (fun x ↦ Real.exp (ρ * |x|) * f' x) ⊤ volume := by
  constructor
  · rintro ⟨U, hU⟩
    have hv : MemLp (TauCeti.W1p.value U : ℝ → ℝ) ⊤ volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (TauCeti.W1p.value U)
    have hg := hv.ae_eq hU
    have hU' : (TauCeti.W1p.value U : ℝ → ℝ) =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
        fun x ↦ Real.exp (ρ * |x|) * f x := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using hU
    have hweakG : TauCeti.HasWeakLineDerivOn volume ⊤
        (fun x ↦ Real.exp (ρ * |x|) * f x) (TauCeti.W1p.gradient U) 1 :=
      (((TauCeti.W1p.hasWeakFDerivOn U).hasWeakLineDerivOn (1 : ℝ)).congr_ae hU').congr_ae_deriv
        (Eventually.of_forall fun _ ↦ by simp)
    have hweakF := hasWeakLineDerivOn_exp_mul_abs_smul (-ρ) hweakG
    have hf_eq : (fun x ↦ Real.exp (-ρ * |x|) * (Real.exp (ρ * |x|) * f x)) = f := by
      ext x; rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
    rw [hf_eq] at hweakF
    have hG' : MemLp (TauCeti.W1p.gradient U : ℝ → ℝ) ⊤ volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (TauCeti.W1p.gradient U)
    refine ⟨hg, _, hweakF, (hG'.add (memLp_top_absSign_mul (c := -ρ) hg)).ae_eq
      (Eventually.of_forall fun x ↦ ?_)⟩
    have h1 : Real.exp (ρ * |x|) * Real.exp (-ρ * |x|) = 1 := by
      rw [← Real.exp_add, show ρ * |x| + -ρ * |x| = 0 by ring, Real.exp_zero]
    simp only [Pi.add_apply]
    linear_combination (-TauCeti.W1p.gradient U x -
      (if 0 < x then -ρ else - -ρ) * (Real.exp (ρ * |x|) * f x)) * h1
  · rintro ⟨hf, f', hweak, hf'⟩
    have hg' : MemLp (fun x ↦ Real.exp (ρ * |x|) * f' x +
        (if 0 < x then ρ else -ρ) * Real.exp (ρ * |x|) * f x) ⊤
        ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        (hf'.add (memLp_top_absSign_mul (c := ρ) hf)).ae_eq
          (Eventually.of_forall fun x ↦ by simp only [Pi.add_apply]; ring)
    have hf_top : MemLp (fun x ↦ Real.exp (ρ * |x|) * f x) ⊤
        ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using hf
    obtain ⟨U, hU, _⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
      hf_top (hg'.continuousLinearMap_comp (innerSL ℝ))
      (hasWeakFDerivOn_of_hasWeakLineDerivOn_one (hasWeakLineDerivOn_exp_mul_abs_smul ρ hweak))
    exact ⟨U, by simpa only [Opens.coe_top, Measure.restrict_univ] using hU⟩

/-- Congruence under almost-everywhere equality on `(0, ∞)` for `MemExpW1InftyPos`. -/
theorem MemExpW1InftyPos.congr_ae {ρ : ℝ} {f g : ℝ → ℝ}
    (hfg : f =ᵐ[volume.restrict (Set.Ioi 0)] g) (hf : MemExpW1InftyPos ρ f) :
    MemExpW1InftyPos ρ g :=
  let ⟨U, hU⟩ := hf; ⟨U, hU.trans (hfg.mono fun _ ht ↦ by dsimp only; rw [ht])⟩

/-- Congruence under almost-everywhere equality on `ℝ` for `MemExpW1Infty`. -/
theorem MemExpW1Infty.congr_ae {ρ : ℝ} {f g : ℝ → ℝ}
    (hfg : f =ᵐ[volume] g) (hf : MemExpW1Infty ρ f) : MemExpW1Infty ρ g :=
  let ⟨U, hU⟩ := hf; ⟨U, hU.trans (hfg.mono fun _ hx ↦ by dsimp only; rw [hx])⟩

/-- The zero function belongs to `MemExpW1InftyPos ρ` for every `ρ : ℝ`. -/
@[simp] theorem memExpW1InftyPos_zero (ρ : ℝ) : MemExpW1InftyPos ρ (0 : ℝ → ℝ) :=
  ⟨0, (TauCeti.W1p.value_zero_ae (mu := (volume : Measure ℝ))
    (Omega := ⟨Set.Ioi 0, isOpen_Ioi⟩) (p := ⊤)).mono fun _ ht ↦ by rw [ht]; simp⟩

/-- The zero function belongs to `MemExpW1Infty ρ` for every `ρ : ℝ`. -/
@[simp] theorem memExpW1Infty_zero (ρ : ℝ) : MemExpW1Infty ρ (0 : ℝ → ℝ) :=
  ⟨0, by
    have hz : ⇑(TauCeti.W1p.value (0 : TauCeti.W1p (volume : Measure ℝ) ⊤ ⊤)) =ᵐ[volume] 0 := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        (TauCeti.W1p.value_zero_ae (mu := (volume : Measure ℝ)) (Omega := ⊤) (p := ⊤))
    exact hz.mono fun _ hx ↦ by rw [hx]; simp⟩

/-- Closure of `MemExpW1InftyPos ρ` under negation. -/
theorem MemExpW1InftyPos.neg {ρ : ℝ} {f : ℝ → ℝ} (hf : MemExpW1InftyPos ρ f) :
    MemExpW1InftyPos ρ (-f) :=
  let ⟨U, hU⟩ := hf; ⟨-U, (TauCeti.W1p.value_neg_ae U).trans (hU.mono fun _ hv ↦ by simp [hv])⟩

/-- Closure of `MemExpW1InftyPos ρ` under pointwise addition. -/
theorem MemExpW1InftyPos.add {ρ : ℝ} {f g : ℝ → ℝ}
    (hf : MemExpW1InftyPos ρ f) (hg : MemExpW1InftyPos ρ g) : MemExpW1InftyPos ρ (f + g) := by
  obtain ⟨U, hU⟩ := hf; obtain ⟨V, hV⟩ := hg
  exact ⟨U + V, (TauCeti.W1p.value_add_ae U V).trans
    ((hU.and hV).mono fun _ ⟨h1, h2⟩ ↦ by simp only [Pi.add_apply, h1, h2]; ring)⟩

/-- Closure of `MemExpW1InftyPos ρ` under pointwise subtraction. -/
theorem MemExpW1InftyPos.sub {ρ : ℝ} {f g : ℝ → ℝ}
    (hf : MemExpW1InftyPos ρ f) (hg : MemExpW1InftyPos ρ g) : MemExpW1InftyPos ρ (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Closure of `MemExpW1InftyPos ρ` under real scalar multiplication. -/
theorem MemExpW1InftyPos.smul {ρ : ℝ} {f : ℝ → ℝ} (hf : MemExpW1InftyPos ρ f) (c : ℝ) :
    MemExpW1InftyPos ρ (c • f) :=
  let ⟨U, hU⟩ := hf
  ⟨c • U, (TauCeti.W1p.value_smul_ae c U).trans
    (hU.mono fun _ hv ↦ by simp only [Pi.smul_apply, smul_eq_mul, hv]; ring)⟩

/-- Closure of `MemExpW1Infty ρ` under negation. -/
theorem MemExpW1Infty.neg {ρ : ℝ} {f : ℝ → ℝ} (hf : MemExpW1Infty ρ f) : MemExpW1Infty ρ (-f) := by
  obtain ⟨U, hU⟩ := hf
  have hn : ⇑(TauCeti.W1p.value (-U)) =ᵐ[volume] -⇑(TauCeti.W1p.value U) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using TauCeti.W1p.value_neg_ae U
  exact ⟨-U, hn.trans (hU.mono fun _ hv ↦ by simp [hv])⟩

/-- Closure of `MemExpW1Infty ρ` under pointwise addition. -/
theorem MemExpW1Infty.add {ρ : ℝ} {f g : ℝ → ℝ}
    (hf : MemExpW1Infty ρ f) (hg : MemExpW1Infty ρ g) : MemExpW1Infty ρ (f + g) := by
  obtain ⟨U, hU⟩ := hf; obtain ⟨V, hV⟩ := hg
  have ha : ⇑(TauCeti.W1p.value (U + V)) =ᵐ[volume]
      ⇑(TauCeti.W1p.value U) + ⇑(TauCeti.W1p.value V) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using TauCeti.W1p.value_add_ae U V
  exact ⟨U + V, ha.trans ((hU.and hV).mono fun _ ⟨h1, h2⟩ ↦ by
    simp only [Pi.add_apply, h1, h2]; ring)⟩

/-- Closure of `MemExpW1Infty ρ` under pointwise subtraction. -/
theorem MemExpW1Infty.sub {ρ : ℝ} {f g : ℝ → ℝ}
    (hf : MemExpW1Infty ρ f) (hg : MemExpW1Infty ρ g) : MemExpW1Infty ρ (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Closure of `MemExpW1Infty ρ` under real scalar multiplication. -/
theorem MemExpW1Infty.smul {ρ : ℝ} {f : ℝ → ℝ} (hf : MemExpW1Infty ρ f) (c : ℝ) :
    MemExpW1Infty ρ (c • f) := by
  obtain ⟨U, hU⟩ := hf
  have hs : ⇑(TauCeti.W1p.value (c • U)) =ᵐ[volume] c • ⇑(TauCeti.W1p.value U) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using TauCeti.W1p.value_smul_ae c U
  exact ⟨c • U, hs.trans (hU.mono fun _ h ↦ by simp only [Pi.smul_apply, smul_eq_mul, h]; ring)⟩

/-- Lowering the exponential weight preserves `L^\infty(0, ∞)` membership. -/
theorem memLp_top_shrink_Ioi {ρ ρ' : ℝ} (hρ : ρ' ≤ ρ) {g : ℝ → ℝ}
    (hg : MemLp (fun t ↦ Real.exp (ρ * t) * g t) ⊤ (volume.restrict (Set.Ioi 0))) :
    MemLp (fun t ↦ Real.exp (ρ' * t) * g t) ⊤ (volume.restrict (Set.Ioi 0)) := by
  have hm : AEStronglyMeasurable (fun t ↦ Real.exp ((ρ' - ρ) * t)) (volume.restrict (Set.Ioi 0)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  refine MemLp.of_le hg ((hm.mul hg.aestronglyMeasurable).congr (Eventually.of_forall fun t ↦ by
    simp only [Pi.mul_apply, ← mul_assoc, ← Real.exp_add]; congr 2; ring)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hρ (le_of_lt ht))) (abs_nonneg _)

/-- Monotonicity of `MemExpW1InftyPos` under lowering the exponential rate `ρ' ≤ ρ`. -/
theorem MemExpW1InftyPos.mono {ρ ρ' : ℝ} {f : ℝ → ℝ}
    (hf : MemExpW1InftyPos ρ f) (hρ : ρ' ≤ ρ) : MemExpW1InftyPos ρ' f := by
  obtain ⟨hf_mem, f', hweak, hf'_mem⟩ := memExpW1InftyPos_iff.mp hf
  exact memExpW1InftyPos_iff.mpr
    ⟨memLp_top_shrink_Ioi hρ hf_mem, f', hweak, memLp_top_shrink_Ioi hρ hf'_mem⟩

private lemma memLp_top_shrink_abs {ρ ρ' : ℝ} (hρ : ρ' ≤ ρ) {g : ℝ → ℝ}
    (hg : MemLp (fun x ↦ Real.exp (ρ * |x|) * g x) ⊤ volume) :
    MemLp (fun x ↦ Real.exp (ρ' * |x|) * g x) ⊤ volume := by
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp ((ρ' - ρ) * |x|)) volume :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable
  refine MemLp.of_le hg ((hm.mul hg.aestronglyMeasurable).congr (Eventually.of_forall fun x ↦ by
    simp only [Pi.mul_apply, ← mul_assoc, ← Real.exp_add]; congr 2; ring))
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hρ (abs_nonneg x))) (abs_nonneg _))

/-- Monotonicity of `MemExpW1Infty` under lowering the exponential rate `ρ' ≤ ρ`. -/
theorem MemExpW1Infty.mono {ρ ρ' : ℝ} {f : ℝ → ℝ}
    (hf : MemExpW1Infty ρ f) (hρ : ρ' ≤ ρ) : MemExpW1Infty ρ' f := by
  obtain ⟨hf_mem, f', hweak, hf'_mem⟩ := memExpW1Infty_iff.mp hf
  exact memExpW1Infty_iff.mpr
    ⟨memLp_top_shrink_abs hρ hf_mem, f', hweak, memLp_top_shrink_abs hρ hf'_mem⟩

/-- Exponential `L^\infty` weight with `0 < ρ` implies `MemLp g p volume` for all `1 ≤ p ≤ ∞`. -/
theorem memLp_of_memLp_top_exp_mul_abs {ρ : ℝ} (hρ : 0 < ρ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E}
    (hg : MemLp (fun x : ℝ ↦ Real.exp (ρ * |x|) • g x) ⊤ volume)
    {p : ℝ≥0∞} (hp : 1 ≤ p) : MemLp g p volume := by
  have hm : AEStronglyMeasurable g volume := by
    have h1 : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-(ρ * |x|))) volume := by fun_prop
    refine (h1.smul hg.aestronglyMeasurable).congr (Eventually.of_forall fun x ↦ ?_)
    change Real.exp (-(ρ * |x|)) • (Real.exp (ρ * |x|) • g x) = g x
    rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  set U := hg.toLp (fun x ↦ Real.exp (ρ * |x|) • g x)
  set C := ‖U‖
  have hC : 0 ≤ C := norm_nonneg _
  have hae : ∀ᵐ x ∂volume, ‖g x‖ ≤ C * Real.exp (-ρ * |x|) := by
    filter_upwards [hg.coeFn_toLp, Lp.ae_norm_le_norm_top U] with x h1 h2
    rw [h1, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at h2
    calc ‖g x‖ = (Real.exp (ρ * |x|) * ‖g x‖) * Real.exp (-ρ * |x|) := by
          rw [mul_assoc, mul_comm ‖g x‖, ← mul_assoc, ← Real.exp_add,
            show ρ * |x| + -ρ * |x| = 0 by ring, Real.exp_zero, one_mul]
      _ ≤ C * Real.exp (-ρ * |x|) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  by_cases hp_top : p = ⊤
  · subst p
    exact memLp_top_of_bound hm C (hae.mono fun x hx ↦ hx.trans (mul_le_of_le_one_right hC
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ.le)
        (abs_nonneg x)))))
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hint : Integrable (fun x : ℝ ↦ ‖C * Real.exp (-ρ * |x|)‖ ^ p.toReal) volume := by
      have heq : (fun x : ℝ ↦ ‖C * Real.exp (-ρ * |x|)‖ ^ p.toReal) =
          fun x ↦ C ^ p.toReal * Real.exp (-(p.toReal * ρ * |x|)) := by
        ext x
        rw [Real.norm_of_nonneg (mul_nonneg hC (Real.exp_pos _).le),
          Real.mul_rpow hC (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring
      exact heq ▸ (TauCeti.integrable_exp_neg_mul_abs
        (mul_pos (ENNReal.toReal_pos hp0 hp_top) hρ)).const_mul _
    exact ((integrable_norm_rpow_iff
      (by fun_prop : Continuous fun x : ℝ ↦ C * Real.exp (-ρ * |x|)).aestronglyMeasurable
      hp0 hp_top).mp hint).of_le hm (hae.mono fun x hx ↦ by
        simpa only [Real.norm_of_nonneg (mul_nonneg hC (Real.exp_pos _).le)] using hx)

/-- Every `MemExpW1Infty ρ f` function with `0 < ρ` belongs to `Lᵖ(ℝ)` for all `1 ≤ p ≤ ∞`. -/
theorem MemExpW1Infty.memLp {ρ : ℝ} {f : ℝ → ℝ} (hρ : 0 < ρ) (hf : MemExpW1Infty ρ f)
    {p : ℝ≥0∞} (hp : 1 ≤ p) : MemLp f p volume :=
  memLp_of_memLp_top_exp_mul_abs hρ (memExpW1Infty_iff.mp hf).1 hp

/-- Every `MemExpW1Infty ρ f` function with `0 < ρ` belongs to `L²(ℝ)`. -/
theorem MemExpW1Infty.memLp_two {ρ : ℝ} {f : ℝ → ℝ} (hρ : 0 < ρ) (hf : MemExpW1Infty ρ f) :
    MemLp f 2 volume := hf.memLp hρ one_le_two

/-- Every `MemExpW1Infty ρ f` function with `0 < ρ` is integrable on `ℝ`. -/
theorem MemExpW1Infty.integrable {ρ : ℝ} {f : ℝ → ℝ} (hρ : 0 < ρ) (hf : MemExpW1Infty ρ f) :
    Integrable f volume := memLp_one_iff_integrable.mp (hf.memLp hρ le_rfl)

/-- Every `MemExpW1Infty ρ f` function admits a globally continuous representative `fRep` agreeing
with `f` almost everywhere on `ℝ` and satisfying `∀ x, Real.exp (ρ * |x|) * |fRep x| ≤ C`. -/
theorem MemExpW1Infty.continuous_rep {ρ : ℝ} {f : ℝ → ℝ} (hf : MemExpW1Infty ρ f) :
    ∃ (fRep : ℝ → ℝ) (C : ℝ), Continuous fRep ∧ f =ᵐ[volume] fRep ∧
      ∀ x : ℝ, Real.exp (ρ * |x|) * |fRep x| ≤ C := by
  obtain ⟨U, hU⟩ := hf
  have hweak : TauCeti.HasWeakLineDerivOn volume ⊤ (TauCeti.W1p.value U)
      (TauCeti.W1p.gradient U) 1 := by
    simpa using (TauCeti.W1p.hasWeakFDerivOn U).hasWeakLineDerivOn (1 : ℝ)
  obtain ⟨c, hc⟩ := hweak.exists_ae_eq_add_intervalIntegral_top 0
  let G : ℝ → ℝ := fun x ↦ c + ∫ s in (0 : ℝ)..x, TauCeti.W1p.gradient U s
  have hG_int : ∀ a b, IntervalIntegrable (TauCeti.W1p.gradient U) volume a b := by
    have hloc : LocallyIntegrable (TauCeti.W1p.gradient U) volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        (Lp.memLp (TauCeti.W1p.gradient U)).locallyIntegrable le_top
    exact fun a b ↦ intervalIntegrable_iff.2
      ((hloc.integrableOn_isCompact isCompact_uIcc).mono_set Set.uIoc_subset_uIcc)
  have hG_cont : Continuous G :=
    continuous_const.add (intervalIntegral.continuous_primitive hG_int 0)
  have hbd_ae : ∀ᵐ x ∂volume, |G x| ≤ ‖TauCeti.W1p.value U‖ := by
    have htop_bd : ∀ᵐ x ∂volume, ‖(TauCeti.W1p.value U : ℝ → ℝ) x‖ ≤ ‖TauCeti.W1p.value U‖ := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.ae_norm_le_norm_top (TauCeti.W1p.value U)
    filter_upwards [hc, htop_bd] with x h1 h2; dsimp only [G]; rwa [← h1]
  have hbd_all : ∀ x : ℝ, |G x| ≤ ‖TauCeti.W1p.value U‖ := fun x ↦ by
    have hmem : x ∈ closure {x : ℝ | |G x| ≤ ‖TauCeti.W1p.value U‖} :=
      volume.dense_of_ae hbd_ae x
    rwa [(isClosed_le hG_cont.abs continuous_const).closure_eq] at hmem
  let fRep : ℝ → ℝ := fun x ↦ Real.exp (-(ρ * |x|)) * G x
  refine ⟨fRep, ‖TauCeti.W1p.value U‖, by fun_prop, ?_, fun x ↦ ?_⟩
  · filter_upwards [hU, hc] with x h1 h2
    dsimp only [fRep, G]
    rw [← h2, h1, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  · dsimp only [fRep]
    rw [abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_mul]
    exact hbd_all x

/-- A continuous `MemExpW1Infty ρ f` function satisfies `ExpBoundedOnIci ρ f`. -/
theorem MemExpW1Infty.expBoundedOnIci {ρ : ℝ} {f : ℝ → ℝ}
    (hf : MemExpW1Infty ρ f) (hcont : Continuous f) : ExpBoundedOnIci ρ f := by
  obtain ⟨fRep, C, hcont', hae, hbd⟩ := hf.continuous_rep
  have heq : f = fRep := (Continuous.ae_eq_iff_eq volume hcont hcont').mp hae
  exact (expBoundedOnIci_iff ρ f).mpr ⟨C, fun t ht ↦ by
    simpa only [heq, Real.norm_eq_abs, abs_of_nonneg ht] using hbd t⟩

/-- Translating a `MemExpW1Infty ρ f` function by any `l : ℝ` gives a `MemExpW1InftyPos ρ`
function on `(0, ∞)`. -/
theorem MemExpW1Infty.translate_pos {ρ : ℝ} {f : ℝ → ℝ} (hf : MemExpW1Infty ρ f) (l : ℝ) :
    MemExpW1InftyPos ρ (fun t ↦ f (t + l)) := by
  obtain ⟨hf_mem, f', hweak, hf'_mem⟩ := memExpW1Infty_iff.mp hf
  have transfer : ∀ g : ℝ → ℝ, MemLp (fun x ↦ Real.exp (ρ * |x|) * g x) ⊤ volume →
      MemLp (fun t ↦ Real.exp (ρ * t) * g (t + l)) ⊤ (volume.restrict (Set.Ioi 0)) := by
    intro g hg
    have hg_tr := (hg.comp_measurePreserving (measurePreserving_add_right volume l)).restrict
      (Set.Ioi 0)
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (ρ * (t - (|t + l|))))
        (volume.restrict (Set.Ioi 0)) := by fun_prop
    refine MemLp.of_le (hg_tr.const_mul (Real.exp (|ρ| * |l|)))
      ((hmeas.mul hg_tr.aestronglyMeasurable).congr (Eventually.of_forall fun t ↦ by
        simp only [Pi.mul_apply, Function.comp_apply, ← mul_assoc, ← Real.exp_add]; congr 2; ring))
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
    have htri : |t - (|t + l|)| ≤ |l| := by
      have h := abs_abs_sub_abs_le_abs_sub t (t + l)
      rwa [abs_of_nonneg ht0, show t - (t + l) = -l by ring, abs_neg] at h
    have hexp_le : ρ * (t - (|t + l|)) ≤ |ρ| * |l| :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left htri (abs_nonneg ρ))
    dsimp only [Function.comp_apply]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    have hsplit : Real.exp (ρ * t) * |g (t + l)| =
        Real.exp (ρ * (t - (|t + l|))) * (Real.exp (ρ * |t + l|) * |g (t + l)|) := by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_le)
      (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
  exact memExpW1InftyPos_iff.mpr ⟨transfer f hf_mem, fun t ↦ f' (t + l),
    hweak.comp_add_right fun _ _ ↦ trivial, transfer f' hf'_mem⟩

/-- Constructor for `MemExpW1InftyPos` from `LocallyLipschitzOn` on `(0, ∞)` and an a.e.
derivative satisfying the exponential $L^\infty$ bound. -/
theorem memExpW1InftyPos_of_locallyLipschitzOn {ρ : ℝ} {f f' : ℝ → ℝ}
    (hloc : LocallyLipschitzOn (Set.Ioi (0 : ℝ)) f)
    (hderiv : ∀ᵐ t ∂volume, t ∈ Set.Ioi (0 : ℝ) → HasDerivAt f (f' t) t)
    (hf_bd : ∃ C : ℝ, ∀ t : ℝ, 0 < t → Real.exp (ρ * t) * |f t| ≤ C)
    (hf'_bd : ∃ C' : ℝ, ∀ᵐ t ∂volume, 0 < t → Real.exp (ρ * t) * |f' t| ≤ C') :
    MemExpW1InftyPos ρ f := by
  have hweak : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioi 0, isOpen_Ioi⟩ f f' 1 :=
    hloc.hasWeakLineDerivOn (hderiv.mono fun t ht hmem ↦ by
      simpa using (ht hmem).hasFDerivAt.hasLineDerivAt 1)
  have hmeas_exp : Continuous (fun t : ℝ ↦ Real.exp (ρ * t)) := by fun_prop
  obtain ⟨C, hC⟩ := hf_bd; obtain ⟨C', hC'⟩ := hf'_bd
  refine memExpW1InftyPos_iff.mpr ⟨memLp_top_of_bound
    (hmeas_exp.aestronglyMeasurable.mul hweak.locallyIntegrableOn.aestronglyMeasurable) C ?_,
    f', hweak, memLp_top_of_bound
      (hmeas_exp.aestronglyMeasurable.mul hweak.locallyIntegrableOn_deriv.aestronglyMeasurable)
      C' ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]; exact hC t ht
  · filter_upwards [ae_restrict_of_ae hC', ae_restrict_mem measurableSet_Ioi] with t ht hmem
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]; exact ht hmem

/-- Smooth `ContDiffOn ℝ 1` specialization for `MemExpW1InftyPos`. -/
theorem memExpW1InftyPos_of_contDiffOn {ρ : ℝ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Set.Ioi 0))
    (hf_bd : ∃ C : ℝ, ∀ t : ℝ, 0 < t → Real.exp (ρ * t) * |f t| ≤ C)
    (hf'_bd : ∃ C' : ℝ, ∀ t : ℝ, 0 < t → Real.exp (ρ * t) * |deriv f t| ≤ C') :
    MemExpW1InftyPos ρ f :=
  memExpW1InftyPos_of_locallyLipschitzOn (hf.locallyLipschitzOn (convex_Ioi 0))
    (Eventually.of_forall fun t ht ↦ ((hf.differentiableOn one_ne_zero t ht).differentiableAt
      (isOpen_Ioi.mem_nhds ht)).hasDerivAt)
    hf_bd (let ⟨C', hC'⟩ := hf'_bd; ⟨C', Eventually.of_forall hC'⟩)

/-- Constructor for `MemExpW1Infty` from `LocallyLipschitzOn` on `ℝ` and an a.e. derivative
satisfying the whole-line exponential $L^\infty$ bound. -/
theorem memExpW1Infty_of_locallyLipschitzOn {ρ : ℝ} {f f' : ℝ → ℝ}
    (hloc : LocallyLipschitzOn Set.univ f)
    (hderiv : ∀ᵐ x ∂volume, HasDerivAt f (f' x) x)
    (hf_bd : ∃ C : ℝ, ∀ x : ℝ, Real.exp (ρ * |x|) * |f x| ≤ C)
    (hf'_bd : ∃ C' : ℝ, ∀ᵐ x ∂volume, Real.exp (ρ * |x|) * |f' x| ≤ C') :
    MemExpW1Infty ρ f := by
  have hweak : TauCeti.HasWeakLineDerivOn volume ⊤ f f' 1 :=
    (hloc : LocallyLipschitzOn ((⊤ : Opens ℝ) : Set ℝ) f).hasWeakLineDerivOn
      (hderiv.mono fun x hx _ ↦ by simpa using hx.hasFDerivAt.hasLineDerivAt 1)
  have hmeas_exp : Continuous (fun x : ℝ ↦ Real.exp (ρ * |x|)) := by fun_prop
  obtain ⟨C, hC⟩ := hf_bd; obtain ⟨C', hC'⟩ := hf'_bd
  have hm : AEStronglyMeasurable f volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      hweak.locallyIntegrableOn.aestronglyMeasurable
  have hm' : AEStronglyMeasurable f' volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      hweak.locallyIntegrableOn_deriv.aestronglyMeasurable
  refine memExpW1Infty_iff.mpr ⟨memLp_top_of_bound (hmeas_exp.aestronglyMeasurable.mul hm) C
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]; exact hC x),
    f', hweak, memLp_top_of_bound (hmeas_exp.aestronglyMeasurable.mul hm') C'
      (hC'.mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]; exact hx)⟩

/-- Smooth `ContDiff ℝ 1` specialization for `MemExpW1Infty`. -/
theorem memExpW1Infty_of_contDiff {ρ : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hf_bd : ∃ C : ℝ, ∀ x : ℝ, Real.exp (ρ * |x|) * |f x| ≤ C)
    (hf'_bd : ∃ C' : ℝ, ∀ x : ℝ, Real.exp (ρ * |x|) * |deriv f x| ≤ C') : MemExpW1Infty ρ f :=
  memExpW1Infty_of_locallyLipschitzOn hf.locallyLipschitz.locallyLipschitzOn
    (Eventually.of_forall fun x ↦ (hf.differentiable one_ne_zero x).hasDerivAt) hf_bd
    (let ⟨C', hC'⟩ := hf'_bd; ⟨C', Eventually.of_forall hC'⟩)

end WeightedSobolev

end MeasureTheory
