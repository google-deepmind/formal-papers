/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.ConjugateSmoothness
public import PaperLib.Optimization.MonotoneOperator.Yosida
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus

import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Strong Convexity, Smoothness Duality, and the Scalar Resolvent Average

Extended-real strong convexity (`IsStronglyConvexWith`, `IsEpsConvex`), strong smoothness
(`IsStronglySmoothWith`, `IsEpsSmooth`), extended-real set-valued strong monotonicity
(`IsSetEpsMonotone`), the scalar resolvent average `scalarResolventAverage`
$r_\mu(\boldsymbol{\alpha}, w) = \bigl(\sum_{i \in s} w_i (\alpha_i + \mu^{-1})^{-1}\bigr)^{-1} -
\mu^{-1}$ over `[0, ∞]`, and Zălinescu's conjugate duality characterization across `0`, `(0, ∞)`,
and `∞` (including the affine `L = 0` boundary case).

## Main declarations

- Scalar resolvent average: `scalarResolventAverage`, `scalarResolventAverage_inv`,
  `scalarResolventAverage_mul`, `scalarResolventAverage_pos_iff`,
  `scalarResolventAverage_eq_top_iff`, `scalarResolventAverage_le_arithmetic_mean`,
  `harmonic_mean_le_scalarResolventAverage`.
- Strong convexity, smoothness, and extended monotonicity: `IsStronglyConvexWith`,
  `IsEpsConvex`, `IsStronglySmoothWith`, `IsEpsSmooth`, `IsSetEpsMonotone`,
  `opInv_subdifferential_fenchelConjugate`, `tfae_isStronglyConvexWith_pos`,
  `tfae_isEpsConvex_top`, `tfae_isEpsConvex`, `tfae_isStronglySmoothWith_nonneg`, plus
  nontrivial witnesses.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace VariationalAnalysis

/-! ### Scalar resolvent average on `[0, ∞]` -/

section ScalarResolventAverage

variable {ι : Type*}

/-- Extended-real scalar resolvent average
$r_\mu(\boldsymbol{\alpha}, w) = \bigl(\sum_{i \in s} w_i (\alpha_i + \mu^{-1})^{-1}\bigr)^{-1} -
\mu^{-1}$ on $[0, \infty]$ (`0⁻¹ = ∞`, `∞⁻¹ = 0`, `0 * ∞ = 0`). -/
noncomputable def scalarResolventAverage (s : Finset ι) (α w : ι → ℝ≥0∞) (μ : ℝ≥0∞) : ℝ≥0∞ :=
  (∑ i ∈ s, w i * (α i + μ⁻¹)⁻¹)⁻¹ - μ⁻¹

/-- Definitional unfolding of `scalarResolventAverage`. -/
theorem scalarResolventAverage_def (s : Finset ι) (α w : ι → ℝ≥0∞) (μ : ℝ≥0∞) :
    scalarResolventAverage s α w μ = (∑ i ∈ s, w i * (α i + μ⁻¹)⁻¹)⁻¹ - μ⁻¹ := rfl

/-- Evaluation formula for `scalarResolventAverage`. -/
@[simp, grind =] theorem scalarResolventAverage_apply (s : Finset ι) (α w : ι → ℝ≥0∞) (μ : ℝ≥0∞) :
    scalarResolventAverage s α w μ = (∑ i ∈ s, w i * (α i + μ⁻¹)⁻¹)⁻¹ - μ⁻¹ := rfl

variable {s : Finset ι} {α β w : ι → ℝ≥0∞} {μ : ℝ≥0∞}

/-- Non-clamping inequality: when $\sum_{i \in s} w_i \le 1$,
$\mu^{-1} \le \bigl(\sum_{i \in s} w_i (\alpha_i + \mu^{-1})^{-1}\bigr)^{-1}$. -/
theorem inv_le_inv_sum_mul_inv_add_inv (hw : ∑ i ∈ s, w i ≤ 1) :
    μ⁻¹ ≤ (∑ i ∈ s, w i * (α i + μ⁻¹)⁻¹)⁻¹ := by
  apply ENNReal.inv_le_inv.mpr
  calc ∑ i ∈ s, w i * (α i + μ⁻¹)⁻¹
      ≤ ∑ i ∈ s, w i * μ := Finset.sum_le_sum fun _ _ ↦ by
        gcongr; exact (ENNReal.inv_le_inv.mpr le_add_self).trans_eq (inv_inv μ)
    _ = (∑ i ∈ s, w i) * μ := (Finset.sum_mul s w μ).symm
    _ ≤ 1 * μ := by gcongr
    _ = μ := one_mul μ

/-- Exact additive cancellation when $\sum_{i \in s} w_i \le 1$. -/
theorem scalarResolventAverage_add_inv (hw : ∑ i ∈ s, w i ≤ 1) :
    scalarResolventAverage s α w μ + μ⁻¹ = (∑ i ∈ s, w i * (α i + μ⁻¹)⁻¹)⁻¹ :=
  tsub_add_cancel_of_le (inv_le_inv_sum_mul_inv_add_inv hw)

private lemma ennreal_resolvent_dual_term (hμ₀ : μ ≠ 0) (hμt : μ ≠ ⊤) (a : ℝ≥0∞) :
    μ⁻¹ * (a + μ⁻¹)⁻¹ + μ * (a⁻¹ + μ)⁻¹ = 1 := by
  by_cases ha0 : a = 0
  · subst ha0; simp [ENNReal.inv_zero, ENNReal.inv_mul_cancel hμ₀ hμt]
  by_cases hat : a = ⊤
  · subst hat; simp [ENNReal.inv_top, ENNReal.mul_inv_cancel hμ₀ hμt]
  have hμi : μ⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hμ₀
  have h1 : μ⁻¹ * (a + μ⁻¹)⁻¹ ≠ ⊤ := ENNReal.mul_ne_top hμi (ENNReal.inv_ne_top.mpr (by simp [ha0]))
  have h2 : μ * (a⁻¹ + μ)⁻¹ ≠ ⊤ := ENNReal.mul_ne_top hμt (ENNReal.inv_ne_top.mpr (by simp [hμ₀]))
  rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) ENNReal.one_ne_top,
    ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_add hat hμi, ENNReal.toReal_inv,
    ENNReal.toReal_add (ENNReal.inv_ne_top.mpr ha0) hμt, ENNReal.toReal_inv, ENNReal.toReal_one]
  have hμr := ENNReal.toReal_pos hμ₀ hμt; have har := ENNReal.toReal_pos ha0 hat
  field_simp [hμr.ne', har.ne', (add_pos har (inv_pos.mpr hμr)).ne',
    (add_pos (inv_pos.mpr har) hμr).ne']; ring

/-- Self-duality / inversion identity: for $\sum_{i \in s} w_i = 1$ and $0 < \mu < \infty$,
$r_\mu(\boldsymbol{\alpha}, w)^{-1} = r_{\mu^{-1}}(\boldsymbol{\alpha}^{-1}, w)$ across all
$\alpha_i \in [0, \infty]$. -/
theorem scalarResolventAverage_inv (hw : ∑ i ∈ s, w i = 1) (hμ₀ : μ ≠ 0) (hμt : μ ≠ ⊤) :
    (scalarResolventAverage s α w μ)⁻¹ = scalarResolventAverage s (fun i ↦ (α i)⁻¹) w μ⁻¹ := by
  simp only [scalarResolventAverage_apply, inv_inv]
  set S : ℝ≥0∞ := ∑ i ∈ s, w i * (α i + μ⁻¹)⁻¹; set T : ℝ≥0∞ := ∑ i ∈ s, w i * ((α i)⁻¹ + μ)⁻¹
  have hST : μ⁻¹ * S + μ * T = 1 := by
    simp only [S, T, Finset.mul_sum, ← Finset.sum_add_distrib]
    calc ∑ i ∈ s, (μ⁻¹ * (w i * (α i + μ⁻¹)⁻¹) + μ * (w i * ((α i)⁻¹ + μ)⁻¹))
        = ∑ i ∈ s, w i * (μ⁻¹ * (α i + μ⁻¹)⁻¹ + μ * ((α i)⁻¹ + μ)⁻¹) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ i ∈ s, w i * 1 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [ennreal_resolvent_dual_term hμ₀ hμt (α i)]
      _ = 1 := by simpa using hw
  have hμi : μ⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hμ₀
  by_cases hS0 : S = 0
  · have hT : T = μ⁻¹ := by
      have h : μ * T = 1 := by simpa [hS0] using hST
      rw [← one_mul T, ← ENNReal.inv_mul_cancel hμ₀ hμt, mul_assoc, h, mul_one]
    rw [hS0, ENNReal.inv_zero, ENNReal.top_sub hμi, ENNReal.inv_top, hT, inv_inv, tsub_self]
  by_cases hT0 : T = 0
  · have hS : S = μ := by
      have h : μ⁻¹ * S = 1 := by simpa [hT0] using hST
      rw [← one_mul S, ← ENNReal.mul_inv_cancel hμ₀ hμt, mul_assoc, h, mul_one]
    rw [hS, tsub_self, ENNReal.inv_zero, hT0, ENNReal.inv_zero, ENNReal.top_sub hμt]
  have hSle : S ≤ μ := ENNReal.inv_le_inv.mp (inv_le_inv_sum_mul_inv_add_inv hw.le)
  have hTle : T ≤ μ⁻¹ := ENNReal.inv_le_inv.mp (by
    simpa [inv_inv] using inv_le_inv_sum_mul_inv_add_inv (α := fun i ↦ (α i)⁻¹) (μ := μ⁻¹) hw.le)
  have hSt := ne_top_of_le_ne_top hμt hSle; have hTt := ne_top_of_le_ne_top hμi hTle
  have hSit := ENNReal.inv_ne_top.mpr hS0; have hTit := ENNReal.inv_ne_top.mpr hT0
  have hs1 := ne_top_of_le_ne_top hSit (tsub_le_self (a := S⁻¹) (b := μ⁻¹))
  have hs2 := ne_top_of_le_ne_top hTit (tsub_le_self (a := T⁻¹) (b := μ))
  have hprod : (S⁻¹ - μ⁻¹) * (T⁻¹ - μ) = 1 := by
    have hSTr : μ.toReal⁻¹ * S.toReal + μ.toReal * T.toReal = 1 := by
      have := congrArg ENNReal.toReal hST
      rwa [ENNReal.toReal_add (ENNReal.mul_ne_top hμi hSt) (ENNReal.mul_ne_top hμt hTt),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_one] at this
    rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top hs1 hs2) ENNReal.one_ne_top,
      ENNReal.toReal_mul, ENNReal.toReal_one,
      ENNReal.toReal_sub_of_le (ENNReal.inv_le_inv.mpr hSle) hSit,
      ENNReal.toReal_sub_of_le (by simpa using ENNReal.inv_le_inv.mpr hTle) hTit,
      ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_inv]
    have hμr := ENNReal.toReal_ne_zero.mpr ⟨hμ₀, hμt⟩
    have hSr := ENNReal.toReal_ne_zero.mpr ⟨hS0, hSt⟩
    have hTr := ENNReal.toReal_ne_zero.mpr ⟨hT0, hTt⟩
    have hlin : S.toReal + μ.toReal ^ 2 * T.toReal = μ.toReal := by
      have := congrArg (μ.toReal * ·) hSTr; field_simp [hμr] at this; linarith
    field_simp [hμr, hSr, hTr]; nlinarith
  have h1ne : S⁻¹ - μ⁻¹ ≠ 0 := fun h0 ↦ by simp [h0] at hprod
  rw [← mul_one (S⁻¹ - μ⁻¹)⁻¹, ← hprod, ← mul_assoc, ENNReal.inv_mul_cancel h1ne hs1, one_mul]

/-- Scaling identity: for $0 < c < \infty$,
$r_\mu(c \boldsymbol{\alpha}, w) = c \cdot r_{c\mu}(\boldsymbol{\alpha}, w)$. -/
theorem scalarResolventAverage_const_mul {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hct : c ≠ ⊤) :
    scalarResolventAverage s (fun i ↦ c * α i) w μ = c * scalarResolventAverage s α w (c * μ) := by
  simp only [scalarResolventAverage_apply]
  have hcm : c * (c * μ)⁻¹ = μ⁻¹ := by
    rw [ENNReal.mul_inv (Or.inl hc₀) (Or.inl hct), ← mul_assoc, ENNReal.mul_inv_cancel hc₀ hct,
      one_mul]
  have hterm : ∀ i ∈ s, w i * (c * α i + μ⁻¹)⁻¹ = c⁻¹ * (w i * (α i + (c * μ)⁻¹)⁻¹) := fun i _ ↦ by
    rw [show c * α i + μ⁻¹ = c * (α i + (c * μ)⁻¹) by rw [mul_add, hcm],
      ENNReal.mul_inv (Or.inl hc₀) (Or.inl hct)]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr hct)) (Or.inl (ENNReal.inv_ne_top.mpr hc₀)),
    inv_inv, ← hcm]; exact (ENNReal.mul_sub fun _ _ ↦ hct).symm

/-- Unit-parameter reduction: $r_\mu(\boldsymbol{\alpha}, w) = \mu^{-1} r_1(\mu \boldsymbol{\alpha},
w)$ for $0 < \mu < \infty$. -/
theorem scalarResolventAverage_eq_inv_mul_one (hμ₀ : μ ≠ 0) (hμt : μ ≠ ⊤) :
    scalarResolventAverage s α w μ = μ⁻¹ * scalarResolventAverage s (fun i ↦ μ * α i) w 1 := by
  have h := scalarResolventAverage_const_mul (s := s) (α := α) (w := w) (c := μ) (μ := 1) hμ₀ hμt
  rw [mul_one] at h; rw [h, ← mul_assoc, ENNReal.inv_mul_cancel hμ₀ hμt, one_mul]

/-- `scalarResolventAverage s α w μ = ⊤` iff `∀ i ∈ s, α i = ⊤` (positive weights, `μ ≠ 0`). -/
theorem scalarResolventAverage_eq_top_iff (hw : ∀ i ∈ s, 0 < w i) (hμ₀ : μ ≠ 0) :
    scalarResolventAverage s α w μ = ⊤ ↔ ∀ i ∈ s, α i = ⊤ := by
  simp only [scalarResolventAverage_apply, ENNReal.sub_eq_top_iff, ENNReal.inv_eq_top,
    Finset.sum_eq_zero_iff, mul_eq_zero, ENNReal.inv_eq_zero, ENNReal.add_eq_top]
  refine ⟨fun ⟨h, _⟩ i hi ↦ ?_,
    fun h ↦ ⟨fun i hi ↦ Or.inr (Or.inl (h i hi)), ENNReal.inv_ne_top.mpr hμ₀⟩⟩
  rcases h i hi with hw0 | hα | hμ'
  · exact absurd hw0 (hw i hi).ne'
  · exact hα
  · exact absurd hμ' hμ₀

/-- `scalarResolventAverage s α w μ < ⊤` iff `∃ i ∈ s, α i < ⊤` (positive weights, `μ ≠ 0`). -/
theorem scalarResolventAverage_lt_top_iff (hw : ∀ i ∈ s, 0 < w i) (hμ₀ : μ ≠ 0) :
    scalarResolventAverage s α w μ < ⊤ ↔ ∃ i ∈ s, α i < ⊤ := by
  rw [lt_top_iff_ne_top, ne_eq, scalarResolventAverage_eq_top_iff hw hμ₀]
  push Not; exact exists_congr fun _ ↦ and_congr_right fun _ ↦ lt_top_iff_ne_top.symm

/-- `scalarResolventAverage s α w μ = 0` iff `∀ i ∈ s, α i = 0`. -/
theorem scalarResolventAverage_eq_zero_iff (hw_pos : ∀ i ∈ s, 0 < w i)
    (hw_sum : ∑ i ∈ s, w i = 1) (hμ₀ : μ ≠ 0) (hμt : μ ≠ ⊤) :
    scalarResolventAverage s α w μ = 0 ↔ ∀ i ∈ s, α i = 0 := by
  rw [← ENNReal.inv_eq_top, scalarResolventAverage_inv hw_sum hμ₀ hμt,
    scalarResolventAverage_eq_top_iff hw_pos (ENNReal.inv_ne_zero.mpr hμt)]
  exact forall₂_congr fun _ _ ↦ ENNReal.inv_eq_top

/-- Dominance of positivity: `0 < scalarResolventAverage s α w μ` iff `∃ i ∈ s, 0 < α i`. -/
theorem scalarResolventAverage_pos_iff (hw_pos : ∀ i ∈ s, 0 < w i)
    (hw_sum : ∑ i ∈ s, w i = 1) (hμ₀ : μ ≠ 0) (hμt : μ ≠ ⊤) :
    0 < scalarResolventAverage s α w μ ↔ ∃ i ∈ s, 0 < α i := by
  rw [pos_iff_ne_zero, ne_eq, scalarResolventAverage_eq_zero_iff hw_pos hw_sum hμ₀ hμt]
  push Not; exact exists_congr fun _ ↦ and_congr_right fun _ ↦ pos_iff_ne_zero.symm

/-- Monotonicity of `scalarResolventAverage` in $\boldsymbol{\alpha}$. -/
theorem scalarResolventAverage_mono (h : ∀ i ∈ s, α i ≤ β i) :
    scalarResolventAverage s α w μ ≤ scalarResolventAverage s β w μ := by
  simp only [scalarResolventAverage_apply]
  refine tsub_le_tsub_right (ENNReal.inv_le_inv.mpr (Finset.sum_le_sum fun i hi ↦ ?_)) μ⁻¹
  gcongr; exact h i hi

/-- Constant-input identity: $r_\mu((a)_{i \in s}, w) = a$ when $\sum_{i \in s} w_i = 1$,
$\mu \ne 0$. -/
theorem scalarResolventAverage_const (hw : ∑ i ∈ s, w i = 1) (hμ₀ : μ ≠ 0) (a : ℝ≥0∞) :
    scalarResolventAverage s (fun _ ↦ a) w μ = a := by
  simp only [scalarResolventAverage_apply, ← Finset.sum_mul, hw, one_mul, inv_inv]
  exact ENNReal.add_sub_cancel_right (ENNReal.inv_ne_top.mpr hμ₀)

/-- Singleton formula for `scalarResolventAverage` when $w_i = 1$ and $\mu \ne 0$. -/
theorem scalarResolventAverage_singleton (i : ι) (α w : ι → ℝ≥0∞) (hw : w i = 1) (hμ₀ : μ ≠ 0) :
    scalarResolventAverage {i} α w μ = α i := by
  have h : scalarResolventAverage {i} α w μ = scalarResolventAverage {i} (fun _ ↦ α i) w μ := by
    simp [scalarResolventAverage_apply]
  rw [h]; exact scalarResolventAverage_const (by simpa using hw) hμ₀ (α i)

/-- Two-term formula for `scalarResolventAverage` on a pair `{i, j}` (`i ≠ j`). -/
theorem scalarResolventAverage_pair [DecidableEq ι] {i j : ι} (hij : i ≠ j)
    (α w : ι → ℝ≥0∞) (μ : ℝ≥0∞) :
    scalarResolventAverage {i, j} α w μ =
      (w i * (α i + μ⁻¹)⁻¹ + w j * (α j + μ⁻¹)⁻¹)⁻¹ - μ⁻¹ := by
  simp [scalarResolventAverage_apply, Finset.sum_pair hij]

/-- Two-term formula for `scalarResolventAverage` on `Fin 2`. -/
theorem scalarResolventAverage_finTwo (α w : Fin 2 → ℝ≥0∞) (μ : ℝ≥0∞) :
    scalarResolventAverage Finset.univ α w μ =
      (w 0 * (α 0 + μ⁻¹)⁻¹ + w 1 * (α 1 + μ⁻¹)⁻¹)⁻¹ - μ⁻¹ := by
  simp [scalarResolventAverage_apply, Fin.sum_univ_two]

/-- Lower bound: if $a \le \alpha_i$ for all $i \in s$, then $a \le r_\mu(\boldsymbol{\alpha}, w)$.
-/
theorem le_scalarResolventAverage_of_forall_le {a : ℝ≥0∞}
    (hw : ∑ i ∈ s, w i = 1) (hμ₀ : μ ≠ 0) (ha : ∀ i ∈ s, a ≤ α i) :
    a ≤ scalarResolventAverage s α w μ := by
  simpa only [scalarResolventAverage_const hw hμ₀ a] using
    scalarResolventAverage_mono (w := w) (μ := μ) ha

/-- Upper bound: if $\alpha_i \le b$ for all $i \in s$, then $r_\mu(\boldsymbol{\alpha}, w) \le b$.
-/
theorem scalarResolventAverage_le_of_forall_le {b : ℝ≥0∞}
    (hw : ∑ i ∈ s, w i = 1) (hμ₀ : μ ≠ 0) (hb : ∀ i ∈ s, α i ≤ b) :
    scalarResolventAverage s α w μ ≤ b := by
  simpa only [scalarResolventAverage_const hw hμ₀ b] using
    scalarResolventAverage_mono (w := w) (μ := μ) hb

/-- Minimum bound: $\min_{i \in s} \alpha_i \le r_\mu(\boldsymbol{\alpha}, w)$. -/
theorem inf'_le_scalarResolventAverage (hs : s.Nonempty) (hw : ∑ i ∈ s, w i = 1) (hμ₀ : μ ≠ 0) :
    s.inf' hs α ≤ scalarResolventAverage s α w μ :=
  le_scalarResolventAverage_of_forall_le hw hμ₀ fun _ hi ↦ Finset.inf'_le α hi

/-- Maximum bound: $r_\mu(\boldsymbol{\alpha}, w) \le \max_{i \in s} \alpha_i$. -/
theorem scalarResolventAverage_le_sup' (hs : s.Nonempty) (hw : ∑ i ∈ s, w i = 1) (hμ₀ : μ ≠ 0) :
    scalarResolventAverage s α w μ ≤ s.sup' hs α :=
  scalarResolventAverage_le_of_forall_le hw hμ₀ fun _ hi ↦ Finset.le_sup' α hi

/-- Arithmetic mean upper bound: $r_\mu(\boldsymbol{\alpha}, w) \le \sum_{i \in s} w_i \alpha_i$
for $\sum_{i \in s} w_i = 1$ and $0 < \mu < \infty$. -/
theorem scalarResolventAverage_le_sum_mul (hw : ∑ i ∈ s, w i = 1) (hμ₀ : μ ≠ 0) (hμt : μ ≠ ⊤) :
    scalarResolventAverage s α w μ ≤ ∑ i ∈ s, w i * α i := by
  by_cases htop : (∑ i ∈ s, w i * α i) = ⊤
  · rw [htop]; exact le_top
  have hμit := ENNReal.inv_ne_top.mpr hμ₀
  have hterm : ∀ i ∈ s, w i * α i ≠ ⊤ := fun i hi ↦
    (ENNReal.sum_lt_top.mp (lt_top_iff_ne_top.mpr htop) i hi).ne
  have hwt : ∀ i ∈ s, w i ≠ ⊤ := fun i hi ↦
    (ENNReal.sum_lt_top.mp (hw ▸ ENNReal.one_lt_top) i hi).ne
  set S : ℝ≥0∞ := ∑ i ∈ s, w i * (α i + μ⁻¹)⁻¹; set A : ℝ≥0∞ := ∑ i ∈ s, w i * α i
  have hSt : S ≠ ⊤ := ne_top_of_le_ne_top hμt
    (ENNReal.inv_le_inv.mp (inv_le_inv_sum_mul_inv_add_inv hw.le))
  have hCS : (1 : ℝ≥0∞) ≤ S * (A + μ⁻¹) := by
    rw [show A + μ⁻¹ = ∑ i ∈ s, w i * (α i + μ⁻¹) by
      simp only [A, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul]]
    have hSumt : ∀ i ∈ s, w i * (α i + μ⁻¹) ≠ ⊤ := fun i hi ↦ by
      rw [mul_add]; exact ENNReal.add_ne_top.mpr ⟨hterm i hi, ENNReal.mul_ne_top (hwt i hi) hμit⟩
    have hSti : ∀ i ∈ s, w i * (α i + μ⁻¹)⁻¹ ≠ ⊤ := fun i hi ↦
      (ENNReal.sum_lt_top.mp (lt_top_iff_ne_top.mpr hSt) i hi).ne
    have hPt : S * ∑ i ∈ s, w i * (α i + μ⁻¹) ≠ ⊤ :=
      ENNReal.mul_ne_top hSt (ENNReal.sum_lt_top.mpr fun i hi ↦ (hSumt i hi).lt_top).ne
    rw [← ENNReal.toReal_le_toReal ENNReal.one_ne_top hPt, ENNReal.toReal_one, ENNReal.toReal_mul,
      ENNReal.toReal_sum hSti, ENNReal.toReal_sum hSumt]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun i ↦ Real.sqrt (w i * (α i + μ⁻¹)⁻¹).toReal)
      (fun i ↦ Real.sqrt (w i * (α i + μ⁻¹)).toReal)
    have hu : ∑ i ∈ s, Real.sqrt (w i * (α i + μ⁻¹)⁻¹).toReal ^ 2 =
        ∑ i ∈ s, (w i * (α i + μ⁻¹)⁻¹).toReal :=
      Finset.sum_congr rfl fun _ _ ↦ Real.sq_sqrt ENNReal.toReal_nonneg
    have hv : ∑ i ∈ s, Real.sqrt (w i * (α i + μ⁻¹)).toReal ^ 2 =
        ∑ i ∈ s, (w i * (α i + μ⁻¹)).toReal :=
      Finset.sum_congr rfl fun _ _ ↦ Real.sq_sqrt ENNReal.toReal_nonneg
    have huv : ∑ i ∈ s, Real.sqrt (w i * (α i + μ⁻¹)⁻¹).toReal *
        Real.sqrt (w i * (α i + μ⁻¹)).toReal = 1 := by
      rw [← ENNReal.toReal_one, ← hw, ENNReal.toReal_sum hwt]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      by_cases hwi : w i = 0
      · simp [hwi]
      have hαt : α i ≠ ⊤ := fun h ↦ hterm i hi (by rw [h, ENNReal.mul_top hwi])
      have hxr := ENNReal.toReal_ne_zero.mpr
        ⟨by simp [ENNReal.inv_ne_zero.mpr hμt], ENNReal.add_ne_top.mpr ⟨hαt, hμit⟩⟩
      rw [← Real.sqrt_mul ENNReal.toReal_nonneg, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_inv, show (w i).toReal * (α i + μ⁻¹).toReal⁻¹ *
          ((w i).toReal * (α i + μ⁻¹).toReal) = (w i).toReal ^ 2 by field_simp [hxr],
        Real.sqrt_sq ENNReal.toReal_nonneg]
    rwa [huv, hu, hv, one_pow] at hsq
  refine tsub_le_iff_right.mpr ?_
  by_cases hS0 : S = 0
  · simp [hS0] at hCS
  calc S⁻¹ = S⁻¹ * 1 := (mul_one _).symm
    _ ≤ S⁻¹ * (S * (A + μ⁻¹)) := by gcongr
    _ = A + μ⁻¹ := by rw [← mul_assoc, ENNReal.inv_mul_cancel hS0 hSt, one_mul]

/-- Harmonic mean lower bound: $\bigl(\sum_{i \in s} w_i \alpha_i^{-1}\bigr)^{-1} \le
r_\mu(\boldsymbol{\alpha}, w)$ for $\sum_{i \in s} w_i = 1$ and $0 < \mu < \infty$. -/
theorem inv_sum_mul_inv_le_scalarResolventAverage (hw : ∑ i ∈ s, w i = 1) (hμ₀ : μ ≠ 0)
    (hμt : μ ≠ ⊤) : (∑ i ∈ s, w i * (α i)⁻¹)⁻¹ ≤ scalarResolventAverage s α w μ := by
  have h := scalarResolventAverage_le_sum_mul (α := fun i ↦ (α i)⁻¹) (μ := μ⁻¹) hw
    (ENNReal.inv_ne_zero.mpr hμt) (ENNReal.inv_ne_top.mpr hμ₀)
  rw [← scalarResolventAverage_inv hw hμ₀ hμt] at h
  simpa only [inv_inv] using ENNReal.inv_le_inv.mpr h

/-- Real-valued formula for `scalarResolventAverage` on finite nonnegative inputs. -/
theorem toReal_scalarResolventAverage_ofReal {a lam : ι → ℝ} {m : ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hlam : ∀ i ∈ s, 0 ≤ lam i) (hsum : ∑ i ∈ s, lam i = 1) (hm : 0 < m) :
    (scalarResolventAverage s (fun i ↦ ENNReal.ofReal (a i))
        (fun i ↦ ENNReal.ofReal (lam i)) (ENNReal.ofReal m)).toReal =
      (∑ i ∈ s, lam i * (a i + m⁻¹)⁻¹)⁻¹ - m⁻¹ := by
  have hnn : ∀ i ∈ s, 0 ≤ lam i * (a i + m⁻¹)⁻¹ := fun i hi ↦
    mul_nonneg (hlam i hi) (inv_nonneg.mpr (add_nonneg (ha i hi) (inv_nonneg.mpr hm.le)))
  have hw_sum : ∑ i ∈ s, ENNReal.ofReal (lam i) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg hlam, hsum, ENNReal.ofReal_one]
  have hS_pos : 0 < ∑ i ∈ s, lam i * (a i + m⁻¹)⁻¹ := by
    obtain ⟨i₀, hi₀, hlam0⟩ : ∃ i₀ ∈ s, 0 < lam i₀ := by
      by_contra hno; push Not at hno
      linarith [Finset.sum_eq_zero fun i hi ↦ le_antisymm (hno i hi) (hlam i hi)]
    exact Finset.sum_pos' hnn ⟨i₀, hi₀, mul_pos hlam0 (inv_pos.mpr
      (add_pos_of_nonneg_of_pos (ha i₀ hi₀) (inv_pos.mpr hm)))⟩
  have hS_eq : ∑ i ∈ s, ENNReal.ofReal (lam i) * (ENNReal.ofReal (a i) + (ENNReal.ofReal m)⁻¹)⁻¹ =
      ENNReal.ofReal (∑ i ∈ s, lam i * (a i + m⁻¹)⁻¹) := by
    rw [Finset.sum_congr rfl fun i hi ↦ by
      rw [← ENNReal.ofReal_inv_of_pos hm, ← ENNReal.ofReal_add (ha i hi) (inv_nonneg.mpr hm.le),
        ← ENNReal.ofReal_inv_of_pos (add_pos_of_nonneg_of_pos (ha i hi) (inv_pos.mpr hm)),
        ← ENNReal.ofReal_mul (hlam i hi)], ← ENNReal.ofReal_sum_of_nonneg hnn]
  have hle : (ENNReal.ofReal m)⁻¹ ≤ (ENNReal.ofReal (∑ i ∈ s, lam i * (a i + m⁻¹)⁻¹))⁻¹ := by
    rw [← hS_eq]; exact inv_le_inv_sum_mul_inv_add_inv hw_sum.le
  simp only [scalarResolventAverage_apply, hS_eq]
  rw [ENNReal.toReal_sub_of_le hle (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hS_pos).ne'),
    ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_ofReal hS_pos.le,
    ENNReal.toReal_ofReal hm.le]

end ScalarResolventAverage

/-! ### Strong convexity and extended-real strong monotonicity -/

section StrongConvexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An extended-real function $f : H \to \overline{\mathbb{R}}$ is *$\varepsilon$-strongly convex*
($\varepsilon \in \mathbb{R}$) if $x \mapsto f(x) - \frac{\varepsilon}{2}\|x\|^2$ has convex real
epigraph. -/
def IsStronglyConvexWith (ε : ℝ) (f : H → EReal) : Prop :=
  Convex ℝ {p : H × ℝ | f p.1 - (((ε / 2) * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2}

/-- Definitional unfolding of `IsStronglyConvexWith`. -/
theorem isStronglyConvexWith_def (ε : ℝ) (f : H → EReal) :
    IsStronglyConvexWith ε f =
      Convex ℝ {p : H × ℝ | f p.1 - (((ε / 2) * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} := rfl

/-- Characterization of `IsStronglyConvexWith`. -/
@[simp, grind =] theorem isStronglyConvexWith_iff {ε : ℝ} {f : H → EReal} :
    IsStronglyConvexWith ε f ↔
      Convex ℝ {p : H × ℝ | f p.1 - (((ε / 2) * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} := Iff.rfl

/-- At $\varepsilon = 0$, `IsStronglyConvexWith 0 f` is convexity of the real epigraph of $f$. -/
theorem isStronglyConvexWith_zero_iff {f : H → EReal} :
    IsStronglyConvexWith 0 f ↔ Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} := by
  simp [isStronglyConvexWith_iff]

/-- Antitonicity of `IsStronglyConvexWith` in $\varepsilon$. -/
theorem IsStronglyConvexWith.mono {ε₁ ε₂ : ℝ} {f : H → EReal}
    (h : ε₁ ≤ ε₂) (hf : IsStronglyConvexWith ε₂ f) : IsStronglyConvexWith ε₁ f := by
  intro p hp q hq a b ha hb hab; simp only [Set.mem_ofPred_eq] at hp hq ⊢
  set δ : ℝ := ε₂ - ε₁; have hδ : 0 ≤ δ := sub_nonneg.mpr h
  have hshift (z : H) (r : ℝ) (hz : f z - (((ε₁ / 2) * ‖z‖ ^ 2 : ℝ) : EReal) ≤ r) :
      f z - (((ε₂ / 2) * ‖z‖ ^ 2 : ℝ) : EReal) ≤ ((r - (δ / 2) * ‖z‖ ^ 2 : ℝ) : EReal) := by
    induction hfz : f z with
    | bot => simp
    | top => rw [hfz, EReal.top_sub_coe] at hz; exact absurd (top_le_iff.mp hz) (EReal.coe_ne_top _)
    | coe s =>
      rw [hfz, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hz
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]; dsimp only [δ]; linarith
  have hcomb := hf (x := (p.1, p.2 - (δ / 2) * ‖p.1‖ ^ 2))
    (y := (q.1, q.2 - (δ / 2) * ‖q.1‖ ^ 2)) (hshift p.1 p.2 hp) (hshift q.1 q.2 hq) ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hcomb ⊢
  have hqnorm : ‖a • p.1 + b • q.1‖ ^ 2 ≤ a * ‖p.1‖ ^ 2 + b * ‖q.1‖ ^ 2 := by
    have htri : ‖a • p.1 + b • q.1‖ ≤ a * ‖p.1‖ + b * ‖q.1‖ := (norm_add_le _ _).trans_eq <| by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have : a * ‖p.1‖ ^ 2 + b * ‖q.1‖ ^ 2 - (a * ‖p.1‖ + b * ‖q.1‖) ^ 2 =
        a * b * (‖p.1‖ - ‖q.1‖) ^ 2 := by
      linear_combination (a * ‖p.1‖ ^ 2 + b * ‖q.1‖ ^ 2) * hab.symm
    nlinarith [sq_nonneg (‖p.1‖ - ‖q.1‖), mul_nonneg ha hb]
  induction hfm : f (a • p.1 + b • q.1) with
  | bot => simp
  | top =>
    rw [hfm, EReal.top_sub_coe] at hcomb
    exact absurd (top_le_iff.mp hcomb) (EReal.coe_ne_top _)
  | coe s =>
    rw [hfm, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hcomb
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hmul := mul_le_mul_of_nonneg_left hqnorm (show 0 ≤ δ / 2 by positivity)
    dsimp only [δ] at hcomb hmul; linarith

/-- Every $\varepsilon$-strongly convex function with $\varepsilon \ge 0$ has convex epigraph. -/
theorem IsStronglyConvexWith.convex_epigraph {ε : ℝ} {f : H → EReal}
    (hε : 0 ≤ ε) (hf : IsStronglyConvexWith ε f) : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} :=
  isStronglyConvexWith_zero_iff.mp (hf.mono hε)

/-- Bridge with Mathlib's `StrongConvexOn` for $f$ never taking $-\infty$. -/
theorem isStronglyConvexWith_iff_strongConvexOn {ε : ℝ} {f : H → EReal} (hbot : ∀ x, f x ≠ ⊥) :
    IsStronglyConvexWith ε f ↔ StrongConvexOn {x : H | f x ≠ ⊤} ε (fun x ↦ (f x).toReal) := by
  classical
  let q : H → ℝ := fun x ↦ (ε / 2) * ‖x‖ ^ 2
  have hg_ite : ∀ x : H, f x - (q x : EReal) =
      if x ∈ {z : H | f z ≠ ⊤} then (((f x).toReal - q x : ℝ) : EReal) else ⊤ := fun x ↦ by
    simp only [Set.mem_ofPred_eq]; by_cases hx : f x = ⊤
    · simp [hx]
    · simp only [ne_eq, hx, not_false_eq_true, ↓reduceIte]
      conv_lhs => rw [← EReal.coe_toReal hx (hbot x)]
      rw [← EReal.coe_sub]
  rw [strongConvexOn_iff_convex, TauCeti.convexOn_iff_convex_epigraph_ite, isStronglyConvexWith_iff]
  exact iff_of_eq (congrArg (Convex ℝ) (Set.ext fun p ↦ by
    change f p.1 - (q p.1 : EReal) ≤ p.2 ↔ _; rw [hg_ite p.1]; rfl))

/-- Real-valued `StrongConvexOn` bridge for coerced functions `fun x ↦ (g x : EReal)`. -/
theorem isStronglyConvexWith_coe_iff {ε : ℝ} {g : H → ℝ} :
    IsStronglyConvexWith ε (fun x ↦ (g x : EReal)) ↔ StrongConvexOn Set.univ ε g := by
  rw [isStronglyConvexWith_iff_strongConvexOn (fun _ ↦ EReal.coe_ne_bot _)]
  simp only [ne_eq, EReal.coe_ne_top, not_false_eq_true, Set.ofPred_true, EReal.toReal_coe]

/-- Direct convex-combination inequality characterization of `IsStronglyConvexWith`. -/
theorem isStronglyConvexWith_iff_forall_comb {ε : ℝ} {f : H → EReal} (hbot : ∀ x, f x ≠ ⊥) :
    IsStronglyConvexWith ε f ↔
      ∀ ⦃x y : H⦄, f x ≠ ⊤ → f y ≠ ⊤ → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        f (a • x + b • y) + ((a * b * (ε / 2) * ‖x - y‖ ^ 2 : ℝ) : EReal) ≤
          ((a * (f x).toReal + b * (f y).toReal : ℝ) : EReal) := by
  rw [isStronglyConvexWith_iff_strongConvexOn hbot]
  refine ⟨fun hf x y hx hy a b ha hb hab ↦ ?_, fun h ↦ ⟨fun x hx y hy a b ha hb hab htop ↦ ?_,
    fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
  · have hle := hf.2 hx hy ha hb hab; simp only [smul_eq_mul] at hle
    rw [← EReal.coe_toReal (hf.1 hx hy ha hb hab) (hbot _), ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith
  · have hle := h hx hy ha hb hab; rw [htop, EReal.top_add_coe] at hle
    exact EReal.coe_ne_top _ (top_le_iff.mp hle)
  · have hle := h hx hy ha hb hab
    have hmem : f (a • x + b • y) ≠ ⊤ := fun ht ↦ by
      rw [ht, EReal.top_add_coe] at hle; exact EReal.coe_ne_top _ (top_le_iff.mp hle)
    rw [← EReal.coe_toReal hmem (hbot _), ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    simp only [smul_eq_mul]; linarith

/-- Paraboloid subgradient inequality for `IsStronglyConvexWith ε f` ($\varepsilon \in \mathbb{R}$).
-/
theorem IsStronglyConvexWith.toReal_add_inner_add_sq_le {ε : ℝ} {f : H → EReal}
    (hf : IsStronglyConvexWith ε f) {x y u : H}
    (hu : u ∈ TauCeti.subdifferential (innerₗ H) f x) (hy : f y ≠ ⊤) :
    (f x).toReal + ⟪y - x, u⟫_ℝ + (ε / 2) * ‖y - x‖ ^ 2 ≤ (f y).toReal := by
  have hsc := (isStronglyConvexWith_iff_strongConvexOn
    (TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ H) hu)).mp hf
  have hx := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hu
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (f x).toReal + ⟪y - x, u⟫_ℝ + (1 - t) * ((ε / 2) * ‖y - x‖ ^ 2) ≤ (f y).toReal := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
    have hcomb := hsc.2 hx hy h1t ht.1.le (sub_add_cancel 1 t)
    have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hu
      (hsc.1 hx hy h1t ht.1.le (sub_add_cancel 1 t))
    rw [innerₗ_apply_apply, show ((1 - t) • x + t • y) - x = t • (y - x) by module,
      real_inner_smul_left] at hsub
    simp only [smul_eq_mul, norm_sub_rev x y] at hcomb
    exact le_of_mul_le_mul_left (by nlinarith) ht.1
  have hlim : Tendsto (fun t : ℝ ↦ (f x).toReal + ⟪y - x, u⟫_ℝ +
      (1 - t) * ((ε / 2) * ‖y - x‖ ^ 2)) (𝓝[>] (0 : ℝ))
      (𝓝 ((f x).toReal + ⟪y - x, u⟫_ℝ + (1 - 0) * ((ε / 2) * ‖y - x‖ ^ 2))) :=
    (by fun_prop : Continuous _).continuousWithinAt
  simpa using le_of_tendsto hlim hev

/-- The subdifferential of an $\varepsilon$-strongly convex function is $\varepsilon$-strongly
monotone ($\varepsilon \in \mathbb{R}$, without completeness or lower semicontinuity). -/
theorem IsStronglyConvexWith.isSetStronglyMonotone_subdifferential {ε : ℝ} {f : H → EReal}
    (hf : IsStronglyConvexWith ε f) :
    MonotoneOperator.IsSetStronglyMonotone ε (TauCeti.subdifferential (innerₗ H) f) := by
  intro x y u v hu hv
  have h1 := hf.toReal_add_inner_add_sq_le hu (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hv)
  have h2 := hf.toReal_add_inner_add_sq_le hv (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hu)
  rw [norm_sub_rev y x, show y - x = -(x - y) by abel, inner_neg_left] at h1
  rw [inner_sub_right]; linarith

/-- Extended-real $\varepsilon$-convexity ($\varepsilon \in [0, \infty]$):
`IsStronglyConvexWith ε.toReal f` for $\varepsilon < \infty$; subsingleton effective domain for
$\varepsilon = \infty$. -/
def IsEpsConvex (ε : ℝ≥0∞) (f : H → EReal) : Prop :=
  if ε = ⊤ then {x : H | f x ≠ ⊤}.Subsingleton else IsStronglyConvexWith ε.toReal f

/-- Definitional unfolding of `IsEpsConvex`. -/
theorem isEpsConvex_def (ε : ℝ≥0∞) (f : H → EReal) :
    IsEpsConvex ε f =
      (if ε = ⊤ then {x : H | f x ≠ ⊤}.Subsingleton else IsStronglyConvexWith ε.toReal f) := rfl

/-- Characterization of `IsEpsConvex`. -/
@[simp, grind =] theorem isEpsConvex_iff {ε : ℝ≥0∞} {f : H → EReal} :
    IsEpsConvex ε f ↔
      if ε = ⊤ then {x : H | f x ≠ ⊤}.Subsingleton else IsStronglyConvexWith ε.toReal f := Iff.rfl

/-- At $\varepsilon = 0$, `IsEpsConvex 0 f` is convexity of the real epigraph of $f$. -/
theorem isEpsConvex_zero_iff {f : H → EReal} :
    IsEpsConvex 0 f ↔ Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} := by simp [isEpsConvex_iff]

/-- For $c \ge 0$, `IsEpsConvex (ENNReal.ofReal c) f` coincides with `IsStronglyConvexWith c f`. -/
theorem isEpsConvex_ofReal_iff {c : ℝ} (hc : 0 ≤ c) {f : H → EReal} :
    IsEpsConvex (ENNReal.ofReal c) f ↔ IsStronglyConvexWith c f := by
  simp [isEpsConvex_iff, ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hc]

/-- At $\varepsilon = \infty$, `IsEpsConvex ⊤ f` says `{x | f x ≠ ⊤}` is a subsingleton. -/
theorem isEpsConvex_top_iff {f : H → EReal} :
    IsEpsConvex ⊤ f ↔ {x : H | f x ≠ ⊤}.Subsingleton := by simp [isEpsConvex_iff]

/-- A subsingleton effective domain is `c`-strongly convex for every real `c`. -/
theorem isStronglyConvexWith_of_subsingleton_effDom {f : H → EReal}
    (hs : {x : H | f x ≠ ⊤}.Subsingleton) (c : ℝ) : IsStronglyConvexWith c f := by
  intro p hp q hq a b ha hb hab; simp only [Set.mem_ofPred_eq] at hp hq ⊢
  have hpx : f p.1 ≠ ⊤ := fun h ↦ by
    rw [h, EReal.top_sub_coe] at hp; exact EReal.coe_ne_top _ (top_le_iff.mp hp)
  have hqx : f q.1 ≠ ⊤ := fun h ↦ by
    rw [h, EReal.top_sub_coe] at hq; exact EReal.coe_ne_top _ (top_le_iff.mp hq)
  have hxy : p.1 = q.1 := hs hpx hqx
  have hcomb : a • p.1 + b • q.1 = p.1 := by rw [← hxy, ← add_smul, hab, one_smul]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hcomb]
  rw [← hxy] at hq
  induction hfz : f p.1 with
  | bot => simp
  | top => exact absurd hfz hpx
  | coe s =>
    rw [hfz, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hp hq
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    have h1 := mul_le_mul_of_nonneg_left hp ha; have h2 := mul_le_mul_of_nonneg_left hq hb
    have : a * (s - c / 2 * ‖p.1‖ ^ 2) + b * (s - c / 2 * ‖p.1‖ ^ 2) =
        s - c / 2 * ‖p.1‖ ^ 2 := by rw [← add_mul, hab, one_mul]
    linarith

/-- For $f$ never taking $-\infty$, `IsEpsConvex ⊤ f` iff `IsStronglyConvexWith c f` for all
$c \ge 0$. -/
theorem isEpsConvex_top_iff_forall {f : H → EReal} (hbot : ∀ x, f x ≠ ⊥) :
    IsEpsConvex ⊤ f ↔ ∀ c : ℝ, 0 ≤ c → IsStronglyConvexWith c f := by
  rw [isEpsConvex_top_iff]
  refine ⟨fun hs c _ ↦ isStronglyConvexWith_of_subsingleton_effDom hs c, fun hall x hx y hy ↦ ?_⟩
  by_contra hxy
  have hpos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)
  set m : H := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  set M : ℝ := ((f x).toReal + (f y).toReal) / 2 - (f m).toReal
  set c : ℝ := max 0 (8 * (M + 1) / ‖x - y‖ ^ 2)
  have hle := ((isStronglyConvexWith_iff_strongConvexOn hbot).mp (hall c (le_max_left _ _))).2
    hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hle
  have hgt : 8 * (M + 1) ≤ c * ‖x - y‖ ^ 2 := (div_le_iff₀ hpos).mp (le_max_right _ _)
  dsimp only [M, m] at hgt; linarith

/-- Antitonicity of `IsEpsConvex` in $\varepsilon \in [0, \infty]$. -/
theorem IsEpsConvex.mono {ε₁ ε₂ : ℝ≥0∞} {f : H → EReal}
    (h : ε₁ ≤ ε₂) (hf : IsEpsConvex ε₂ f) : IsEpsConvex ε₁ f := by
  by_cases h2 : ε₂ = ⊤
  · by_cases h1 : ε₁ = ⊤
    · rwa [h1, ← h2]
    · simp only [isEpsConvex_iff, h2, h1, ↓reduceIte] at hf ⊢
      exact isStronglyConvexWith_of_subsingleton_effDom hf ε₁.toReal
  · have h1 : ε₁ ≠ ⊤ := ne_top_of_le_ne_top h2 h
    simp only [isEpsConvex_iff, h2, h1, ↓reduceIte] at hf ⊢
    exact hf.mono (ENNReal.toReal_mono h2 h)

/-- Every $\varepsilon$-convex function ($\varepsilon \in [0, \infty]$) has convex epigraph. -/
theorem IsEpsConvex.convex_epigraph {ε : ℝ≥0∞} {f : H → EReal} (hf : IsEpsConvex ε f) :
    Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} := isEpsConvex_zero_iff.mp (hf.mono bot_le)

/-- Proper functions with `IsEpsConvex ⊤ f` are precisely shifted singleton indicators. -/
theorem isEpsConvex_top_iff_eq_indicator {f : H → EReal} (hprop : IsProperPotential f) :
    IsEpsConvex ⊤ f ↔ ∃ (x₀ : H) (c : ℝ), ∀ x : H,
      f x = by classical exact if x = x₀ then (c : EReal) else ⊤ := by
  rw [isEpsConvex_top_iff]
  refine ⟨fun hs ↦ ?_, fun ⟨x₀, _, heq⟩ x hx y hy ↦ ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hprop.exists_ne_top; refine ⟨x₀, (f x₀).toReal, fun x ↦ ?_⟩
    classical by_cases hxx : x = x₀
    · subst hxx; simp [EReal.coe_toReal hx₀ (hprop.ne_bot x)]
    · simp only [hxx, ↓reduceIte]; by_contra hnt; exact hxx (hs hnt hx₀)
  · have h1 : x = x₀ := by by_contra hne; apply hx; rw [heq x]; classical simp [hne]
    have h2 : y = x₀ := by by_contra hne; apply hy; rw [heq y]; classical simp [hne]
    exact h1.trans h2.symm

/-- Extended-real $\varepsilon$-monotonicity ($\varepsilon \in [0, \infty]$) of $A : H \to
\mathcal{P}(H)$: `IsSetStronglyMonotone ε.toReal A` for $\varepsilon < \infty$, and subsingleton
domain for $\varepsilon = \infty$. -/
def IsSetEpsMonotone (ε : ℝ≥0∞) (A : H → Set H) : Prop :=
  if ε = ⊤ then ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → x = y
  else MonotoneOperator.IsSetStronglyMonotone ε.toReal A

/-- Definitional unfolding of `IsSetEpsMonotone`. -/
theorem isSetEpsMonotone_def (ε : ℝ≥0∞) (A : H → Set H) :
    IsSetEpsMonotone ε A =
      (if ε = ⊤ then ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → x = y
        else MonotoneOperator.IsSetStronglyMonotone ε.toReal A) := rfl

/-- Characterization of `IsSetEpsMonotone`. -/
@[simp, grind =] theorem isSetEpsMonotone_iff {ε : ℝ≥0∞} {A : H → Set H} :
    IsSetEpsMonotone ε A ↔
      if ε = ⊤ then ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → x = y
      else MonotoneOperator.IsSetStronglyMonotone ε.toReal A := Iff.rfl

/-- At $\varepsilon = 0$, `IsSetEpsMonotone 0 A` is `MonotoneOperator.IsSetMonotone A`. -/
theorem isSetEpsMonotone_zero_iff {A : H → Set H} :
    IsSetEpsMonotone 0 A ↔ MonotoneOperator.IsSetMonotone A := by
  simp [isSetEpsMonotone_iff, MonotoneOperator.isSetStronglyMonotone_iff,
    MonotoneOperator.isSetMonotone_iff]

/-- For $c \ge 0$, `IsSetEpsMonotone (ENNReal.ofReal c) A` coincides with
`MonotoneOperator.IsSetStronglyMonotone c A`. -/
theorem isSetEpsMonotone_ofReal_iff {c : ℝ} (hc : 0 ≤ c) {A : H → Set H} :
    IsSetEpsMonotone (ENNReal.ofReal c) A ↔ MonotoneOperator.IsSetStronglyMonotone c A := by
  simp [isSetEpsMonotone_iff, ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hc]

/-- At $\varepsilon = \infty$, `IsSetEpsMonotone ⊤ A` means `dom A` is a subsingleton. -/
theorem isSetEpsMonotone_top_iff {A : H → Set H} :
    IsSetEpsMonotone ⊤ A ↔ ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → x = y := by
  simp [isSetEpsMonotone_iff]

/-- Antitonicity of `IsSetEpsMonotone` in $\varepsilon \in [0, \infty]$. -/
theorem IsSetEpsMonotone.mono {ε₁ ε₂ : ℝ≥0∞} {A : H → Set H}
    (h : ε₁ ≤ ε₂) (hA : IsSetEpsMonotone ε₂ A) : IsSetEpsMonotone ε₁ A := by
  by_cases h2 : ε₂ = ⊤
  · by_cases h1 : ε₁ = ⊤
    · rwa [h1, ← h2]
    · simp only [isSetEpsMonotone_iff, h2, h1, ↓reduceIte] at hA ⊢
      intro x y u v hu hv; rw [hA hu hv]; simp
  · have h1 : ε₁ ≠ ⊤ := ne_top_of_le_ne_top h2 h
    simp only [isSetEpsMonotone_iff, h2, h1, ↓reduceIte] at hA ⊢
    exact fun _ _ _ _ hu hv ↦
      (mul_le_mul_of_nonneg_right (ENNReal.toReal_mono h2 h) (sq_nonneg _)).trans (hA hu hv)

/-- Every $\varepsilon$-monotone set-valued operator ($\varepsilon \in [0, \infty]$) is monotone. -/
theorem IsSetEpsMonotone.isSetMonotone {ε : ℝ≥0∞} {A : H → Set H} (hA : IsSetEpsMonotone ε A) :
    MonotoneOperator.IsSetMonotone A := isSetEpsMonotone_zero_iff.mp (hA.mono bot_le)

/-- For any $\varepsilon \in [0, \infty]$, `IsEpsConvex ε f` implies `IsSetEpsMonotone ε (∂f)`. -/
theorem IsEpsConvex.isSetEpsMonotone_subdifferential {ε : ℝ≥0∞} {f : H → EReal}
    (hf : IsEpsConvex ε f) : IsSetEpsMonotone ε (TauCeti.subdifferential (innerₗ H) f) := by
  by_cases htop : ε = ⊤
  · subst htop; simp only [isEpsConvex_iff, isSetEpsMonotone_iff, ↓reduceIte] at hf ⊢
    exact fun _ _ _ _ hu hv ↦ hf (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hu)
      (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hv)
  · simp only [isEpsConvex_iff, isSetEpsMonotone_iff, htop, ↓reduceIte] at hf ⊢
    exact hf.isSetStronglyMonotone_subdifferential

end StrongConvexity

/-! ### Strong smoothness and inverse-Lipschitz smoothness -/

section StrongSmoothness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An extended-real function $f : H \to \overline{\mathbb{R}}$ is *$L$-strongly smooth*
($L \in \mathbb{R}$, gradient Lipschitz parameter) if it is everywhere finite and
$x \mapsto \frac{L}{2} \|x\|^2 - (f(x)).\mathrm{toReal}$ is convex on $H$. -/
def IsStronglySmoothWith (L : ℝ) (f : H → EReal) : Prop :=
  (∀ x : H, f x ≠ ⊥ ∧ f x ≠ ⊤) ∧
    ConvexOn ℝ Set.univ (fun x : H ↦ (L / 2) * ‖x‖ ^ 2 - (f x).toReal)

/-- Definitional unfolding of `IsStronglySmoothWith`. -/
theorem isStronglySmoothWith_def (L : ℝ) (f : H → EReal) :
    IsStronglySmoothWith L f =
      ((∀ x : H, f x ≠ ⊥ ∧ f x ≠ ⊤) ∧
        ConvexOn ℝ Set.univ (fun x : H ↦ (L / 2) * ‖x‖ ^ 2 - (f x).toReal)) := rfl

/-- Characterization of `IsStronglySmoothWith`. -/
@[simp, grind =] theorem isStronglySmoothWith_iff {L : ℝ} {f : H → EReal} :
    IsStronglySmoothWith L f ↔
      (∀ x : H, f x ≠ ⊥ ∧ f x ≠ ⊤) ∧
        ConvexOn ℝ Set.univ (fun x : H ↦ (L / 2) * ‖x‖ ^ 2 - (f x).toReal) := Iff.rfl

/-- An $L$-strongly smooth function never takes $-\infty$. -/
theorem IsStronglySmoothWith.ne_bot {L : ℝ} {f : H → EReal}
    (hf : IsStronglySmoothWith L f) (x : H) : f x ≠ ⊥ := (hf.1 x).1

/-- An $L$-strongly smooth function never takes $+\infty$. -/
theorem IsStronglySmoothWith.ne_top {L : ℝ} {f : H → EReal}
    (hf : IsStronglySmoothWith L f) (x : H) : f x ≠ ⊤ := (hf.1 x).2

/-- Every $L$-strongly smooth function is proper. -/
theorem IsStronglySmoothWith.isProperPotential {L : ℝ} {f : H → EReal}
    (hf : IsStronglySmoothWith L f) : IsProperPotential f := ⟨hf.ne_bot, 0, hf.ne_top 0⟩

/-- Equivalence between `IsStronglySmoothWith L f` and Mathlib's `StrongConcaveOn univ (-L)`. -/
theorem isStronglySmoothWith_iff_strongConcaveOn {L : ℝ} {f : H → EReal} :
    IsStronglySmoothWith L f ↔
      (∀ x : H, f x ≠ ⊥ ∧ f x ≠ ⊤) ∧ StrongConcaveOn Set.univ (-L) (fun x ↦ (f x).toReal) := by
  refine and_congr_right fun _ ↦ ?_
  rw [strongConcaveOn_iff_convex, ← neg_convexOn_iff]
  have hfun : -(fun x : H ↦ (f x).toReal + (-L) / 2 * ‖x‖ ^ 2) =
      fun x : H ↦ (L / 2) * ‖x‖ ^ 2 - (f x).toReal := by ext x; simp only [Pi.neg_apply]; ring
  rw [hfun]

/-- Monotonicity of `IsStronglySmoothWith` in $L$. -/
theorem IsStronglySmoothWith.mono {L₁ L₂ : ℝ} {f : H → EReal}
    (h : L₁ ≤ L₂) (hf : IsStronglySmoothWith L₁ f) : IsStronglySmoothWith L₂ f := by
  rw [isStronglySmoothWith_iff_strongConcaveOn] at hf ⊢; exact ⟨hf.1, hf.2.mono (neg_le_neg h)⟩

/-- At $L = 0$, `IsStronglySmoothWith 0 f` means $f$ is everywhere finite and concave. -/
theorem isStronglySmoothWith_zero_iff {f : H → EReal} :
    IsStronglySmoothWith 0 f ↔
      (∀ x : H, f x ≠ ⊥ ∧ f x ≠ ⊤) ∧ ConcaveOn ℝ Set.univ (fun x ↦ (f x).toReal) := by
  rw [isStronglySmoothWith_iff_strongConcaveOn, neg_zero, strongConcaveOn_zero]

/-- Smoothness convex-combination characterization of `IsStronglySmoothWith L f`. -/
theorem isStronglySmoothWith_iff_forall_comb {L : ℝ} {f : H → EReal} :
    IsStronglySmoothWith L f ↔
      (∀ x : H, f x ≠ ⊥ ∧ f x ≠ ⊤) ∧
        ∀ ⦃x y : H⦄, ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
          a * (f x).toReal + b * (f y).toReal ≤
            (f (a • x + b • y)).toReal + a * b * (L / 2) * ‖x - y‖ ^ 2 := by
  rw [isStronglySmoothWith_iff_strongConcaveOn]
  refine and_congr_right fun _ ↦ ⟨fun h x y a b ha hb hab ↦ ?_,
    fun h ↦ ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩⟩
  · have hle := h.2 (mem_univ x) (mem_univ y) ha hb hab; simp only [smul_eq_mul, neg_div] at hle
    linarith
  · have hle := h (x := x) (y := y) ha hb hab; simp only [smul_eq_mul, neg_div]; linarith

/-- Every everywhere-finite function with `HasLipschitzGrad L` is $L$-strongly smooth. -/
theorem isStronglySmoothWith_of_hasLipschitzGrad {L : ℝ} {f : H → EReal} {g : H → H}
    (hfin : ∀ x : H, f x ≠ ⊥ ∧ f x ≠ ⊤)
    (hLip : TauCeti.HasLipschitzGrad L (fun x ↦ (f x).toReal) g) : IsStronglySmoothWith L f := by
  rw [isStronglySmoothWith_iff_forall_comb]; refine ⟨hfin, fun x y a b ha hb hab ↦ ?_⟩
  set z : H := a • x + b • y
  have hxz : x - z = b • (x - y) := by
    calc x - z = (a + b) • x - (a • x + b • y) := by rw [hab, one_smul]
      _ = b • (x - y) := by module
  have hyz : y - z = (-a) • (x - y) := by
    calc y - z = (a + b) • y - (a • x + b • y) := by rw [hab, one_smul]
      _ = (-a) • (x - y) := by module
  have hx := hLip.apply_le_add_inner_add_div_norm_sq z x
  have hy := hLip.apply_le_add_inner_add_div_norm_sq z y
  rw [hxz, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hb, mul_pow] at hx
  rw [hyz, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg ha, mul_pow] at hy
  have h1 := mul_le_mul_of_nonneg_left hx ha; have h2 := mul_le_mul_of_nonneg_left hy hb
  have hsum : a * (f z).toReal + b * (f z).toReal = (f z).toReal := by rw [← add_mul, hab, one_mul]
  have hnorm : a * (L / 2 * (b ^ 2 * ‖x - y‖ ^ 2)) + b * (L / 2 * (a ^ 2 * ‖x - y‖ ^ 2)) =
      a * b * (L / 2) * ‖x - y‖ ^ 2 := by
    rw [show a * (L / 2 * (b ^ 2 * ‖x - y‖ ^ 2)) + b * (L / 2 * (a ^ 2 * ‖x - y‖ ^ 2)) =
      (a + b) * (a * b * (L / 2) * ‖x - y‖ ^ 2) by ring, hab, one_mul]
  linarith

/-- Sandwich differentiability (without completeness): if $g(y) \in \partial h(y)$ everywhere and
$g$ is $L$-Lipschitz ($L \ge 0$), then $h$ is finite everywhere with `HasLipschitzGrad L`. -/
theorem hasLipschitzGrad_of_mem_subdifferential_lipschitz {h : H → EReal} {g : H → H} {L : ℝ}
    (hL : 0 ≤ L) (hg_sub : ∀ y : H, g y ∈ TauCeti.subdifferential (innerₗ H) h y)
    (hg_lip : ∀ y₁ y₂ : H, ‖g y₁ - g y₂‖ ≤ L * ‖y₁ - y₂‖) :
    (∀ y : H, h y ≠ ⊥ ∧ h y ≠ ⊤) ∧ TauCeti.HasLipschitzGrad L (fun y ↦ (h y).toReal) g := by
  have hfin : ∀ y : H, h y ≠ ⊥ ∧ h y ≠ ⊤ := fun y ↦
    ⟨TauCeti.ne_bot_of_mem_subdifferential (innerₗ H) (hg_sub y),
     TauCeti.ne_top_of_mem_subdifferential (innerₗ H) (hg_sub y)⟩
  refine ⟨hfin, hL, fun y ↦ ?_, hg_lip⟩
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [Metric.ball_mem_nhds y (div_pos hc (by positivity : 0 < L + 1))] with z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hlow := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) (hg_sub y) (hfin z).2
  have hupp := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) (hg_sub z) (hfin y).2
  rw [innerₗ_apply_apply, real_inner_comm] at hlow
  rw [innerₗ_apply_apply, show y - z = -(z - y) by abel, inner_neg_left, real_inner_comm] at hupp
  have hdn : 0 ≤ (h z).toReal - (h y).toReal - ⟪g y, z - y⟫_ℝ := by linarith
  have hdl : (h z).toReal - (h y).toReal - ⟪g y, z - y⟫_ℝ ≤ L * ‖z - y‖ ^ 2 := by
    have h1 : (h z).toReal - (h y).toReal - ⟪g y, z - y⟫_ℝ ≤ ⟪g z - g y, z - y⟫_ℝ := by
      rw [inner_sub_left]; linarith
    have h2 := (real_inner_le_norm (g z - g y) (z - y)).trans
      (mul_le_mul_of_nonneg_right (hg_lip z y) (norm_nonneg _))
    linarith [show (L * ‖z - y‖) * ‖z - y‖ = L * ‖z - y‖ ^ 2 by ring]
  simp only [innerSL_apply_apply, Real.norm_eq_abs, abs_of_nonneg hdn]
  have hlt : (L + 1) * ‖z - y‖ < c := by
    have := (lt_div_iff₀ (by positivity : 0 < L + 1)).mp hz; linarith
  calc (h z).toReal - (h y).toReal - ⟪g y, z - y⟫_ℝ
      ≤ L * ‖z - y‖ ^ 2 := hdl
    _ ≤ (L + 1) * ‖z - y‖ * ‖z - y‖ := by nlinarith [sq_nonneg ‖z - y‖]
    _ ≤ c * ‖z - y‖ := mul_le_mul_of_nonneg_right hlt.le (norm_nonneg _)

/-- Direct conjugate strong convexity from strong smoothness ($L > 0$, without completeness or
lower semicontinuity): if $f$ is $L$-strongly smooth, then $f^\star$ is $L^{-1}$-strongly convex. -/
theorem isStronglyConvexWith_fenchelConjugate_of_isStronglySmoothWith {L : ℝ} (hL : 0 < L)
    {f : H → EReal} (hf : IsStronglySmoothWith L f) :
    IsStronglyConvexWith L⁻¹ (TauCeti.fenchelConjugate (innerₗ H) f) := by
  have hbot := TauCeti.fenchelConjugate_ne_bot (innerₗ H) (hf.ne_top 0)
  rw [isStronglyConvexWith_iff_forall_comb hbot]; intro y₁ y₂ hy₁ hy₂ a b ha hb hab
  have hcomb := (isStronglySmoothWith_iff_forall_comb.mp hf).2; set w : H := a • y₁ + b • y₂
  have hterm : ∀ z : H, ((innerₗ H z w : EReal) - f z) ≤
      ((a * (TauCeti.fenchelConjugate (innerₗ H) f y₁).toReal +
        b * (TauCeti.fenchelConjugate (innerₗ H) f y₂).toReal -
        a * b * (L⁻¹ / 2) * ‖y₁ - y₂‖ ^ 2 : ℝ) : EReal) := fun z ↦ by
    rw [← EReal.coe_toReal (hf.ne_top z) (hf.ne_bot z), ← EReal.coe_sub, EReal.coe_le_coe_iff,
      innerₗ_apply_apply]
    let x₁ : H := z + (b / L) • (y₁ - y₂); let x₂ : H := z - (a / L) • (y₁ - y₂)
    have havg : a • x₁ + b • x₂ = z := by
      calc a • (z + (b / L) • (y₁ - y₂)) + b • (z - (a / L) • (y₁ - y₂))
          = (a + b) • z + (a * (b / L) - b * (a / L)) • (y₁ - y₂) := by module
        _ = z := by rw [hab, one_smul]; ring_nf; simp
    have hdiff : x₁ - x₂ = L⁻¹ • (y₁ - y₂) := by
      calc (z + (b / L) • (y₁ - y₂)) - (z - (a / L) • (y₁ - y₂))
          = (b / L + a / L) • (y₁ - y₂) := by module
        _ = L⁻¹ • (y₁ - y₂) := by congr 1; rw [← add_div, add_comm, hab, one_div]
    have hsm := hcomb (x := x₁) (y := x₂) ha hb hab
    rw [havg, hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), mul_pow] at hsm
    have hfy1 := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ H) (hf.ne_top x₁) hy₁
    have hfy2 := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ H) (hf.ne_top x₂) hy₂
    rw [innerₗ_apply_apply] at hfy1 hfy2
    have hinner : a * ⟪x₁, y₁⟫_ℝ + b * ⟪x₂, y₂⟫_ℝ = ⟪z, w⟫_ℝ + a * b * L⁻¹ * ‖y₁ - y₂‖ ^ 2 := by
      have h1 : ⟪x₁, y₁⟫_ℝ = ⟪z, y₁⟫_ℝ + (b / L) * ⟪y₁ - y₂, y₁⟫_ℝ := by
        dsimp only [x₁]; rw [inner_add_left, real_inner_smul_left]
      have h2 : ⟪x₂, y₂⟫_ℝ = ⟪z, y₂⟫_ℝ - (a / L) * ⟪y₁ - y₂, y₂⟫_ℝ := by
        dsimp only [x₂]; rw [inner_sub_left, real_inner_smul_left]
      have hw_in : ⟪z, w⟫_ℝ = a * ⟪z, y₁⟫_ℝ + b * ⟪z, y₂⟫_ℝ := by
        dsimp only [w]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have hsq : ⟪y₁ - y₂, y₁⟫_ℝ - ⟪y₁ - y₂, y₂⟫_ℝ = ‖y₁ - y₂‖ ^ 2 := by
        rw [← inner_sub_right, real_inner_self_eq_norm_sq]
      rw [h1, h2, hw_in]; field_simp [hL.ne']; linear_combination (a * b) * hsq
    have hcoeff : a * b * (L / 2) * (L⁻¹ ^ 2 * ‖y₁ - y₂‖ ^ 2) =
        a * b * (L⁻¹ / 2) * ‖y₁ - y₂‖ ^ 2 := by field_simp [hL.ne']
    nlinarith [mul_le_mul_of_nonneg_left hfy1 ha, mul_le_mul_of_nonneg_left hfy2 hb]
  have hsup := TauCeti.fenchelConjugate_le (innerₗ H) hterm
  have hwt := ne_top_of_le_ne_top (EReal.coe_ne_top _) hsup
  rw [← EReal.coe_toReal hwt (hbot w), EReal.coe_le_coe_iff] at hsup
  rw [← EReal.coe_toReal hwt (hbot w), ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith

/-- Extended-real $\varepsilon$-smoothness ($\varepsilon \in [0, \infty]$) in the inverse-Lipschitz
convention conjugate to `IsEpsConvex`: epigraph-convex, and for $\varepsilon > 0$ also
`IsStronglySmoothWith (ε⁻¹).toReal f`. -/
def IsEpsSmooth (ε : ℝ≥0∞) (f : H → EReal) : Prop :=
  Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} ∧ (ε = 0 ∨ IsStronglySmoothWith (ε⁻¹).toReal f)

/-- Definitional unfolding of `IsEpsSmooth`. -/
theorem isEpsSmooth_def (ε : ℝ≥0∞) (f : H → EReal) :
    IsEpsSmooth ε f =
      (Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} ∧ (ε = 0 ∨ IsStronglySmoothWith (ε⁻¹).toReal f)) := rfl

/-- Characterization of `IsEpsSmooth`. -/
@[simp, grind =] theorem isEpsSmooth_iff {ε : ℝ≥0∞} {f : H → EReal} :
    IsEpsSmooth ε f ↔
      Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} ∧ (ε = 0 ∨ IsStronglySmoothWith (ε⁻¹).toReal f) := Iff.rfl

/-- Every $\varepsilon$-smooth function has convex real epigraph. -/
theorem IsEpsSmooth.convex_epigraph {ε : ℝ≥0∞} {f : H → EReal} (hf : IsEpsSmooth ε f) :
    Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} := hf.1

/-- At $\varepsilon = 0$, `IsEpsSmooth 0 f` is convexity of the real epigraph of $f$. -/
theorem isEpsSmooth_zero_iff {f : H → EReal} :
    IsEpsSmooth 0 f ↔ Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} := by simp [isEpsSmooth_iff]

/-- For $c > 0$, `IsEpsSmooth (ENNReal.ofReal c) f` means epigraph-convex and $c^{-1}$-smooth. -/
theorem isEpsSmooth_ofReal_iff {c : ℝ} (hc : 0 < c) {f : H → EReal} :
    IsEpsSmooth (ENNReal.ofReal c) f ↔
      Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} ∧ IsStronglySmoothWith c⁻¹ f := by
  simp [isEpsSmooth_iff, (ENNReal.ofReal_pos.mpr hc).ne', ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hc.le]

/-- At $\varepsilon = \infty$, `IsEpsSmooth ⊤ f` means epigraph-convex and $0$-strongly smooth. -/
theorem isEpsSmooth_top_iff {f : H → EReal} :
    IsEpsSmooth ⊤ f ↔ Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} ∧ IsStronglySmoothWith 0 f := by
  simp [isEpsSmooth_iff]

/-- Antitonicity of `IsEpsSmooth` in $\varepsilon \in [0, \infty]$. -/
theorem IsEpsSmooth.mono {ε₁ ε₂ : ℝ≥0∞} {f : H → EReal}
    (h : ε₁ ≤ ε₂) (hf : IsEpsSmooth ε₂ f) : IsEpsSmooth ε₁ f := by
  refine ⟨hf.1, ?_⟩
  by_cases h1 : ε₁ = 0
  · exact Or.inl h1
  · exact Or.inr ((hf.2.resolve_left (ne_of_gt ((pos_iff_ne_zero.mpr h1).trans_le h))).mono
      (ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr h1) (ENNReal.inv_le_inv.mpr h)))

end StrongSmoothness

/-! ### Conjugate duality for strong convexity and smoothness -/

section Duality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every maximally monotone, $\varepsilon$-strongly monotone ($\varepsilon > 0$) set-valued
operator on a real Hilbert space is uniquely surjective. -/
theorem existsUnique_mem_of_isMaximalMonotone_isSetStronglyMonotone {A : H → Set H} {ε : ℝ}
    (hA : MonotoneOperator.IsMaximalMonotone A) (hε : 0 < ε)
    (hstr : MonotoneOperator.IsSetStronglyMonotone ε A) (y : H) : ∃! x : H, y ∈ A x := by
  have hcon := hA.contractingWith_resolvent_of_isSetStronglyMonotone zero_lt_one hε hstr
  let T : H → H := fun z ↦ MonotoneOperator.resolvent A 1 (z + y)
  have hT_con : ContractingWith ⟨(1 + 1 * ε)⁻¹, inv_nonneg.mpr (by positivity)⟩ T :=
    ⟨hcon.1, fun z₁ z₂ ↦ by
      simpa [T, eDist_eq_eNorm_sub, add_sub_add_right_eq_sub] using hcon.2 (z₁ + y) (z₂ + y)⟩
  set x : H := hT_con.fixedPoint T
  have hx_mem : y ∈ A x := by
    have hfix : MonotoneOperator.resolvent A 1 (x + y) = x := hT_con.fixedPoint_isFixedPt
    simpa [add_sub_cancel_left] using (hA.eq_resolvent_iff_mem zero_lt_one).mp hfix.symm
  refine ⟨x, hx_mem, fun x' hx' ↦ ?_⟩
  have hle := hstr hx' hx_mem; rw [sub_self, inner_zero_right] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (by nlinarith [norm_nonneg (x' - x), nonpos_of_mul_nonpos_right hle hε]))

private lemma exists_affine_of_convex_concave_lsc {h : H → EReal}
    (hfin : ∀ x : H, h x ≠ ⊥ ∧ h x ≠ ⊤)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hlsc : LowerSemicontinuous h)
    (hconc : ConcaveOn ℝ Set.univ (fun x ↦ (h x).toReal)) :
    ∃ (c : H) (d : ℝ), ∀ x : H, h x = ((⟪c, x⟫_ℝ + d : ℝ) : EReal) := by
  let φ : H → ℝ := fun x ↦ (h x).toReal; let ℓ : H → ℝ := fun x ↦ φ x - φ 0
  have hdom : {x : H | h x ≠ ⊤} = Set.univ := Set.eq_univ_of_forall fun x ↦ (hfin x).2
  have hφc : ConvexOn ℝ Set.univ φ := hdom ▸ TauCeti.convexOn_toReal hconv fun x ↦ (hfin x).1
  have hℓc : ∀ (x y : H) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      ℓ (a • x + b • y) = a * ℓ x + b * ℓ y := fun x y a b ha hb hab ↦ by
    have haff : φ (a • x + b • y) = a * φ x + b * φ y := le_antisymm
      (by simpa [smul_eq_mul] using hφc.2 (mem_univ x) (mem_univ y) ha hb hab)
      (by simpa [smul_eq_mul] using hconc.2 (mem_univ x) (mem_univ y) ha hb hab)
    dsimp only [ℓ]; rw [haff]; linear_combination -(φ 0) * hab.symm
  have hℓ0 : ℓ 0 = 0 := sub_self _
  have hℓu : ∀ (x : H) (t : ℝ), 0 ≤ t → t ≤ 1 → ℓ (t • x) = t * ℓ x := fun x t ht0 ht1 ↦ by
    simpa [hℓ0] using hℓc 0 x (1 - t) t (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
  have hℓn : ∀ x : H, ℓ (-x) = -ℓ x := fun x ↦ by
    have := hℓc x (-x) (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    rw [show (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) = 0 by module, hℓ0] at this; linarith
  have hℓnn : ∀ (t : ℝ) (x : H), 0 ≤ t → ℓ (t • x) = t * ℓ x := fun t x ht ↦ by
    by_cases ht1 : t ≤ 1
    · exact hℓu x t ht ht1
    · have hp : 0 < t := lt_of_le_of_lt zero_le_one (not_le.mp ht1)
      have h1 := hℓu (t • x) t⁻¹ (inv_nonneg.mpr hp.le) (inv_le_one_of_one_le₀ (not_le.mp ht1).le)
      rw [inv_smul_smul₀ hp.ne'] at h1
      rw [← one_mul (ℓ (t • x)), ← mul_inv_cancel₀ hp.ne', mul_assoc, h1]
  have hℓs : ∀ (t : ℝ) (x : H), ℓ (t • x) = t * ℓ x := fun t x ↦ by
    by_cases ht : 0 ≤ t
    · exact hℓnn t x ht
    · have := hℓnn (-t) (-x) (by linarith); rw [neg_smul, smul_neg, neg_neg, hℓn] at this; linarith
  let Llin : H →ₗ[ℝ] ℝ :=
    { toFun := ℓ
      map_add' := fun x y ↦ by
        have h1 := hℓc x y (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
        have h2 := hℓs (1 / 2) (x + y); rw [smul_add] at h2; linarith
      map_smul' := fun t x ↦ (by simpa using hℓs t x) }
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp <| hlsc 0 ((φ 0 - 1 : ℝ) : EReal) (by
    change ((φ 0 - 1 : ℝ) : EReal) < h 0
    rw [← EReal.coe_toReal (hfin 0).2 (hfin 0).1, EReal.coe_lt_coe_iff]; dsimp only [φ]; linarith)
  have hgt : ∀ z : H, ‖z‖ < r → -1 < ℓ z := fun z hz ↦ by
    have h1 : ((φ 0 - 1 : ℝ) : EReal) < h z := hball (by simpa [dist_zero_right] using hz)
    rw [← EReal.coe_toReal (hfin z).2 (hfin z).1, EReal.coe_lt_coe_iff] at h1
    dsimp only [ℓ, φ]; linarith
  let Lclm : StrongDual ℝ H := Llin.mkContinuous (2 / r) fun x ↦ by
    rw [Real.norm_eq_abs]; by_cases hx : x = 0
    · simp [hx, Llin, hℓ0]
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hyr : ‖(r / (2 * ‖x‖)) • x‖ < r := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity),
          show r / (2 * ‖x‖) * ‖x‖ = r / 2 by field_simp [hxn.ne']]; linarith
      have hyb : |ℓ ((r / (2 * ‖x‖)) • x)| ≤ 1 := by
        have hp := hgt _ hyr
        have hn := hgt (-((r / (2 * ‖x‖)) • x)) (by simpa using hyr)
        rw [hℓn] at hn; exact abs_le.mpr ⟨by linarith, by linarith⟩
      rw [hℓs, abs_mul, abs_of_nonneg (by positivity)] at hyb
      have h1 := mul_le_mul_of_nonneg_right hyb (show 0 ≤ 2 * ‖x‖ / r by positivity)
      change |ℓ x| ≤ 2 / r * ‖x‖
      rw [show r / (2 * ‖x‖) * |ℓ x| * (2 * ‖x‖ / r) = |ℓ x| by field_simp [hr.ne', hxn.ne']] at h1
      linarith [show 1 * (2 * ‖x‖ / r) = 2 / r * ‖x‖ by ring]
  refine ⟨(InnerProductSpace.toDual ℝ H).symm Lclm, φ 0, fun x ↦ ?_⟩
  rw [← EReal.coe_toReal (hfin x).2 (hfin x).1, EReal.coe_eq_coe_iff]
  have hc : ⟪(InnerProductSpace.toDual ℝ H).symm Lclm, x⟫_ℝ = Lclm x :=
    InnerProductSpace.toDual_symm_apply
  change φ x = ⟪(InnerProductSpace.toDual ℝ H).symm Lclm, x⟫_ℝ + φ 0
  have hL : Lclm x = φ x - φ 0 := rfl; linarith

section RegularPotential

variable {f : H → EReal}
  (hprop : IsProperPotential f) (hconv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
  (hlsc : LowerSemicontinuous f)
include hprop hconv hlsc

/-- Conjugate-subgradient inversion: $(\partial f^\star)^{-1} = \partial f$. -/
theorem opInv_subdifferential_fenchelConjugate :
    MonotoneOperator.opInv
      (TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) f)) =
      TauCeti.subdifferential (innerₗ H) f := by
  have hbi := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hconv hlsc hprop.ne_bot
  funext x; ext y; rw [MonotoneOperator.mem_opInv_iff]
  simpa only [flip_innerₗ] using TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ H)
    (x := x) (y := y) (by simpa only [flip_innerₗ] using congrFun hbi x)

/-- Positive-modulus Zălinescu duality ($\varepsilon > 0$): five-way equivalence between
(1) `IsStronglyConvexWith ε f`, (2) `IsSetStronglyMonotone ε (∂f)`,
(3) `IsStronglySmoothWith ε⁻¹ f*`, (4) everywhere-finite `f*` with `ε⁻¹`-Lipschitz gradient, and
(5) single-valued everywhere `∂(f*)` with `ε`-cocoercive selection. -/
theorem tfae_isStronglyConvexWith_pos {ε : ℝ} (hε : 0 < ε) :
    List.TFAE [
      IsStronglyConvexWith ε f,
      MonotoneOperator.IsSetStronglyMonotone ε (TauCeti.subdifferential (innerₗ H) f),
      IsStronglySmoothWith ε⁻¹ (TauCeti.fenchelConjugate (innerₗ H) f),
      (∀ y : H, TauCeti.fenchelConjugate (innerₗ H) f y ≠ ⊤) ∧
        ∃ g : H → H, TauCeti.HasLipschitzGrad ε⁻¹
          (fun y ↦ (TauCeti.fenchelConjugate (innerₗ H) f y).toReal) g,
      ∃ g : H → H,
        (∀ y : H, TauCeti.subdifferential (innerₗ H)
          (TauCeti.fenchelConjugate (innerₗ H) f) y = {g y}) ∧ IsCocoercive ε g] := by
  set fstar : H → EReal := TauCeti.fenchelConjugate (innerₗ H) f
  have hreg := fenchelConjugate_innerₗ_regularity hprop hconv hlsc
  have hbi : TauCeti.fenchelConjugate (innerₗ H) fstar = f :=
    TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hconv hlsc hprop.ne_bot
  have hopInv := opInv_subdifferential_fenchelConjugate hprop hconv hlsc
  tfae_have 1 → 2 := fun hf ↦ hf.isSetStronglyMonotone_subdifferential
  tfae_have 2 → 5 := fun hstr ↦ by
    have hex := existsUnique_mem_of_isMaximalMonotone_isSetStronglyMonotone
      (MonotoneOperator.isMaximalMonotone_subdifferential hprop hconv hlsc) hε hstr
    classical
    let g : H → H := fun y ↦ (hex y).choose
    refine ⟨g, fun y ↦ ?_, fun y₁ y₂ ↦ hstr (hex y₁).choose_spec.1 (hex y₂).choose_spec.1⟩
    ext x; simp only [Set.mem_singleton_iff]
    have hrec : x ∈ TauCeti.subdifferential (innerₗ H) fstar y ↔
        y ∈ TauCeti.subdifferential (innerₗ H) f x := by
      rw [← MonotoneOperator.mem_opInv_iff]; exact Set.ext_iff.mp (congrFun hopInv x) y
    rw [hrec]; exact ⟨fun hx ↦ (hex y).choose_spec.2 x hx, fun h ↦ h ▸ (hex y).choose_spec.1⟩
  tfae_have 5 → 4 := by
    rintro ⟨g, hsing, hcoc⟩
    obtain ⟨hfin, hgrad⟩ := hasLipschitzGrad_of_mem_subdifferential_lipschitz (h := fstar)
      (inv_nonneg.mpr hε.le) (fun y ↦ by rw [hsing y]; exact mem_singleton (g y))
      (fun y₁ y₂ ↦ hcoc.norm_sub_le hε y₁ y₂)
    exact ⟨fun y ↦ (hfin y).2, g, hgrad⟩
  tfae_have 4 → 3 := fun ⟨htop, _, hLip⟩ ↦
    isStronglySmoothWith_of_hasLipschitzGrad (fun y ↦ ⟨hreg.1.ne_bot y, htop y⟩) hLip
  tfae_have 3 → 1 := fun hsm ↦ by
    have h := isStronglyConvexWith_fenchelConjugate_of_isStronglySmoothWith (inv_pos.mpr hε) hsm
    rwa [inv_inv, hbi] at h
  tfae_finish

/-- For $\varepsilon \ge 0$, `IsStronglyConvexWith ε f ↔ IsSetStronglyMonotone ε (∂f)`. -/
theorem isStronglyConvexWith_iff_isSetStronglyMonotone_subdifferential {ε : ℝ} (hε : 0 ≤ ε) :
    IsStronglyConvexWith ε f ↔
      MonotoneOperator.IsSetStronglyMonotone ε (TauCeti.subdifferential (innerₗ H) f) := by
  rcases hε.eq_or_lt with rfl | hpos
  · exact ⟨fun _ ↦ by
        simpa [MonotoneOperator.isSetStronglyMonotone_iff] using
          MonotoneOperator.isSetMonotone_subdifferential f,
      fun _ ↦ isStronglyConvexWith_zero_iff.mpr hconv⟩
  · exact (tfae_isStronglyConvexWith_pos hprop hconv hlsc hpos).out 1 2

/-- For $\varepsilon > 0$, `IsStronglyConvexWith ε f ↔ IsStronglySmoothWith ε⁻¹ f*`. -/
theorem isStronglyConvexWith_iff_isStronglySmoothWith_fenchelConjugate {ε : ℝ} (hε : 0 < ε) :
    IsStronglyConvexWith ε f ↔
      IsStronglySmoothWith ε⁻¹ (TauCeti.fenchelConjugate (innerₗ H) f) :=
  (tfae_isStronglyConvexWith_pos hprop hconv hlsc hε).out 1 3

/-- For $\varepsilon > 0$, `IsStronglyConvexWith ε f` iff $f^\star$ is everywhere finite with
$\varepsilon^{-1}$-Lipschitz Fréchet gradient. -/
theorem isStronglyConvexWith_iff_hasLipschitzGrad_fenchelConjugate {ε : ℝ} (hε : 0 < ε) :
    IsStronglyConvexWith ε f ↔
      (∀ y : H, TauCeti.fenchelConjugate (innerₗ H) f y ≠ ⊤) ∧
        ∃ g : H → H, TauCeti.HasLipschitzGrad ε⁻¹
          (fun y ↦ (TauCeti.fenchelConjugate (innerₗ H) f y).toReal) g :=
  (tfae_isStronglyConvexWith_pos hprop hconv hlsc hε).out 1 4

/-- For $\varepsilon > 0$, `IsStronglyConvexWith ε f` iff $\partial(f^\star)$ is single-valued and
$\varepsilon$-cocoercive. -/
theorem isStronglyConvexWith_iff_exists_isCocoercive_subdifferential_fenchelConjugate
    {ε : ℝ} (hε : 0 < ε) :
    IsStronglyConvexWith ε f ↔
      ∃ g : H → H,
        (∀ y : H, TauCeti.subdifferential (innerₗ H)
          (TauCeti.fenchelConjugate (innerₗ H) f) y = {g y}) ∧ IsCocoercive ε g :=
  (tfae_isStronglyConvexWith_pos hprop hconv hlsc hε).out 1 5

/-- Explicit gradient characterization of the conjugate of an $\varepsilon$-strongly convex
proper lsc function ($\varepsilon > 0$). -/
theorem isStronglyConvexWith_fenchelConjugate_gradient_spec {ε : ℝ} (hε : 0 < ε)
    (hstr : IsStronglyConvexWith ε f) :
    let φ : H → ℝ := fun y ↦ (TauCeti.fenchelConjugate (innerₗ H) f y).toReal
    (∀ y : H, TauCeti.fenchelConjugate (innerₗ H) f y ≠ ⊤) ∧
      (∀ y : H, HasGradientAt φ (gradient φ y) y) ∧
      TauCeti.HasLipschitzGrad ε⁻¹ φ (gradient φ) ∧
      (∀ y : H, TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) f) y =
        {gradient φ y}) ∧
      IsCocoercive ε (gradient φ) ∧ LipschitzWith (Real.toNNReal ε⁻¹) (gradient φ) := by
  intro φ
  obtain ⟨g, hsing, hcoc⟩ :=
    (isStronglyConvexWith_iff_exists_isCocoercive_subdifferential_fenchelConjugate
      hprop hconv hlsc hε).mp hstr
  obtain ⟨hfin, hLip⟩ := hasLipschitzGrad_of_mem_subdifferential_lipschitz
    (h := TauCeti.fenchelConjugate (innerₗ H) f) (inv_nonneg.mpr hε.le)
    (fun y ↦ by rw [hsing y]; exact mem_singleton _) (fun y₁ y₂ ↦ hcoc.norm_sub_le hε y₁ y₂)
  have hga : ∀ y : H, HasGradientAt φ (g y) y := fun y ↦
    hasGradientAt_iff_hasFDerivAt.mpr (hLip.hasFDerivAt y)
  rw [show gradient φ = g from funext fun y ↦ (hga y).gradient]
  exact ⟨fun y ↦ (hfin y).2, hga, hLip, hsing, hcoc, hcoc.lipschitzWith hε⟩

/-- Boundary duality (`ε = ∞` / affine `L = 0`): six-way equivalence between `IsEpsConvex ⊤ f`,
`IsSetEpsMonotone ⊤ (∂f)`, `IsEpsSmooth ⊤ f*`, everywhere-finite `HasLipschitzGrad 0 f*`,
continuous affinity of `f*`, and constant single-valued `∂(f*)`. -/
theorem tfae_isEpsConvex_top :
    List.TFAE [
      IsEpsConvex ⊤ f,
      IsSetEpsMonotone ⊤ (TauCeti.subdifferential (innerₗ H) f),
      IsEpsSmooth ⊤ (TauCeti.fenchelConjugate (innerₗ H) f),
      (∀ y : H, TauCeti.fenchelConjugate (innerₗ H) f y ≠ ⊤) ∧
        ∃ g : H → H, TauCeti.HasLipschitzGrad 0
          (fun y ↦ (TauCeti.fenchelConjugate (innerₗ H) f y).toReal) g,
      ∃ (c : H) (d : ℝ), ∀ y : H,
        TauCeti.fenchelConjugate (innerₗ H) f y = ((⟪c, y⟫_ℝ + d : ℝ) : EReal),
      ∃ c : H, ∀ y : H,
        TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) f) y = {c}] := by
  set fstar : H → EReal := TauCeti.fenchelConjugate (innerₗ H) f
  have hreg := fenchelConjugate_innerₗ_regularity hprop hconv hlsc
  have hopInv := opInv_subdifferential_fenchelConjugate hprop hconv hlsc
  tfae_have 1 → 2 := fun hf ↦ hf.isSetEpsMonotone_subdifferential
  tfae_have 2 → 1 := by
    rw [isSetEpsMonotone_top_iff, isEpsConvex_top_iff]; intro hdom
    set x₀ : H := proximalOp f 1 0
    have hps := smul_sub_proximalOp_mem_subdifferential hprop hconv hlsc zero_lt_one
    have hpc : ∀ y : H, proximalOp f 1 y = x₀ := fun y ↦ hdom (hps y) (hps 0)
    have hall : ∀ v : H, v ∈ TauCeti.subdifferential (innerₗ H) f x₀ := fun v ↦ by
      simpa [hpc (x₀ + v), add_sub_cancel_left] using hps (x₀ + v)
    have hsub : ∀ z : H, f z ≠ ⊤ → z = x₀ := fun z hz ↦ by
      by_contra hne
      have hpos : 0 < ‖z - x₀‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
      have hineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H)
        (hall ((((f z).toReal - (f x₀).toReal + 1) / ‖z - x₀‖ ^ 2) • (z - x₀))) hz
      rw [innerₗ_apply_apply, real_inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ hpos.ne'] at hineq
      linarith
    exact fun x hx y hy ↦ (hsub x hx).trans (hsub y hy).symm
  tfae_have 1 → 5 := by
    rw [isEpsConvex_top_iff_eq_indicator hprop]; rintro ⟨x₀, c, heq⟩
    refine ⟨x₀, -c, fun y ↦ le_antisymm (TauCeti.fenchelConjugate_le (innerₗ H) fun x ↦ ?_) ?_⟩
    · rw [heq x]; classical by_cases hx : x = x₀
      · subst hx; simp [sub_eq_add_neg]
      · simp [hx]
    · have h := TauCeti.sub_le_fenchelConjugate (innerₗ H) f x₀ y
      rw [heq x₀] at h; classical simp only [↓reduceIte, innerₗ_apply_apply] at h
      simpa [← EReal.coe_sub, sub_eq_add_neg] using h
  tfae_have 5 → 4 := by
    rintro ⟨c, d, heq⟩
    refine ⟨fun y ↦ by rw [heq y]; exact EReal.coe_ne_top _, fun _ ↦ c, le_rfl, fun y ↦ ?_,
      fun _ _ ↦ by simp⟩
    rw [show (fun z : H ↦ (fstar z).toReal) = fun z ↦ ⟪c, z⟫_ℝ + d from
      funext fun z ↦ by rw [heq z, EReal.toReal_coe]]
    simpa using (innerSL ℝ c).hasFDerivAt.add_const d
  tfae_have 4 → 3 := fun ⟨htop, _, hLip⟩ ↦ isEpsSmooth_top_iff.mpr
    ⟨hreg.2.1, isStronglySmoothWith_of_hasLipschitzGrad (fun y ↦ ⟨hreg.1.ne_bot y, htop y⟩) hLip⟩
  tfae_have 3 → 5 := by
    rw [isEpsSmooth_top_iff, isStronglySmoothWith_zero_iff]
    exact fun ⟨hcv, hfin, hconc⟩ ↦ exists_affine_of_convex_concave_lsc hfin hcv hreg.2.2 hconc
  tfae_have 5 → 6 := by
    rintro ⟨c, d, heq⟩; refine ⟨c, fun y ↦ ?_⟩
    rw [show fstar = fun z : H ↦ ((⟪c, z⟫_ℝ + d : ℝ) : EReal) from funext heq]; ext w
    have hcv : ConvexOn ℝ Set.univ (fun z : H ↦ ⟪c, z⟫_ℝ + d) :=
      ((innerSL ℝ c).toLinearMap.convexOn convex_univ).add (convexOn_const d convex_univ)
    simpa using TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt (g := fun _ ↦ c) hcv
      (by simpa using (innerSL ℝ c).hasFDerivAt.add_const d)
  tfae_have 6 → 2 := by
    rintro ⟨c, hsing⟩; rw [isSetEpsMonotone_top_iff]; intro x y u v hu hv
    have hx : x ∈ TauCeti.subdifferential (innerₗ H) fstar u := by
      rw [← MonotoneOperator.mem_opInv_iff]; exact (Set.ext_iff.mp (congrFun hopInv x) u).mpr hu
    have hy : y ∈ TauCeti.subdifferential (innerₗ H) fstar v := by
      rw [← MonotoneOperator.mem_opInv_iff]; exact (Set.ext_iff.mp (congrFun hopInv y) v).mpr hv
    rw [hsing u, Set.mem_singleton_iff] at hx; rw [hsing v, Set.mem_singleton_iff] at hy
    exact hx.trans hy.symm
  tfae_finish

/-- Characterization of $0$-strong smoothness: $f$ is $0$-strongly smooth iff continuously affine.
-/
theorem isStronglySmoothWith_zero_iff_affine :
    IsStronglySmoothWith 0 f ↔
      ∃ (c : H) (d : ℝ), ∀ x : H, f x = ((⟪c, x⟫_ℝ + d : ℝ) : EReal) := by
  have hreg := fenchelConjugate_innerₗ_regularity hprop hconv hlsc
  have hbi := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hconv hlsc hprop.ne_bot
  have h := (tfae_isEpsConvex_top hreg.1 hreg.2.1 hreg.2.2).out 3 5
  rw [hbi, isEpsSmooth_top_iff] at h; exact ⟨fun hf ↦ h.mp ⟨hconv, hf⟩, fun ha ↦ (h.mpr ha).2⟩

/-- Unified extended-real Zălinescu duality: four-way equivalence across all
$\varepsilon \in [0, \infty]$ between `IsEpsConvex ε f`, `IsSetEpsMonotone ε (∂f)`,
`IsEpsSmooth ε (f*)`, and `IsSetEpsMonotone ε (opInv (∂(f*)))`. -/
theorem tfae_isEpsConvex (ε : ℝ≥0∞) :
    List.TFAE [
      IsEpsConvex ε f,
      IsSetEpsMonotone ε (TauCeti.subdifferential (innerₗ H) f),
      IsEpsSmooth ε (TauCeti.fenchelConjugate (innerₗ H) f),
      IsSetEpsMonotone ε (MonotoneOperator.opInv
        (TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) f)))] := by
  rw [opInv_subdifferential_fenchelConjugate hprop hconv hlsc]
  have hreg := fenchelConjugate_innerₗ_regularity hprop hconv hlsc
  by_cases h0 : ε = 0
  · subst h0; have hm := MonotoneOperator.isSetMonotone_subdifferential f
    refine List.tfae_of_forall (b := True) fun p hp ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact iff_true_intro (isEpsConvex_zero_iff.mpr hconv)
    · exact iff_true_intro (isSetEpsMonotone_zero_iff.mpr hm)
    · exact iff_true_intro (isEpsSmooth_zero_iff.mpr hreg.2.1)
    · exact iff_true_intro (isSetEpsMonotone_zero_iff.mpr hm)
  by_cases htop : ε = ⊤
  · subst htop; have ht := tfae_isEpsConvex_top hprop hconv hlsc
    tfae_have 1 ↔ 2 := ht.out 1 2; tfae_have 1 ↔ 3 := ht.out 1 3; tfae_have 2 ↔ 4 := Iff.rfl
    tfae_finish
  · have ht := tfae_isStronglyConvexWith_pos hprop hconv hlsc (ENNReal.toReal_pos h0 htop)
    have h1 : IsEpsConvex ε f ↔ IsStronglyConvexWith ε.toReal f := by simp [isEpsConvex_iff, htop]
    have h2 : IsSetEpsMonotone ε (TauCeti.subdifferential (innerₗ H) f) ↔
        MonotoneOperator.IsSetStronglyMonotone ε.toReal (TauCeti.subdifferential (innerₗ H) f) := by
      simp [isSetEpsMonotone_iff, htop]
    have h3 : IsEpsSmooth ε (TauCeti.fenchelConjugate (innerₗ H) f) ↔
        IsStronglySmoothWith ε.toReal⁻¹ (TauCeti.fenchelConjugate (innerₗ H) f) := by
      simp [isEpsSmooth_iff, h0, hreg.2.1, ENNReal.toReal_inv]
    tfae_have 1 ↔ 2 := h1.trans ((ht.out 1 2).trans h2.symm)
    tfae_have 1 ↔ 3 := h1.trans ((ht.out 1 3).trans h3.symm)
    tfae_have 2 ↔ 4 := Iff.rfl; tfae_finish

/-- For any $\varepsilon \in [0, \infty]$, `IsEpsConvex ε f ↔ IsSetEpsMonotone ε (∂f)`. -/
theorem isEpsConvex_iff_isSetEpsMonotone_subdifferential (ε : ℝ≥0∞) :
    IsEpsConvex ε f ↔ IsSetEpsMonotone ε (TauCeti.subdifferential (innerₗ H) f) :=
  (tfae_isEpsConvex hprop hconv hlsc ε).out 1 2

/-- For any $\varepsilon \in [0, \infty]$, `IsEpsConvex ε f ↔ IsEpsSmooth ε (f*)`. -/
theorem isEpsConvex_iff_isEpsSmooth_fenchelConjugate (ε : ℝ≥0∞) :
    IsEpsConvex ε f ↔ IsEpsSmooth ε (TauCeti.fenchelConjugate (innerₗ H) f) :=
  (tfae_isEpsConvex hprop hconv hlsc ε).out 1 3

/-- Symmetric dual: for any $\varepsilon \in [0, \infty]$, `IsEpsSmooth ε f ↔ IsEpsConvex ε (f*)`.
-/
theorem isEpsSmooth_iff_isEpsConvex_fenchelConjugate (ε : ℝ≥0∞) :
    IsEpsSmooth ε f ↔ IsEpsConvex ε (TauCeti.fenchelConjugate (innerₗ H) f) := by
  have hreg := fenchelConjugate_innerₗ_regularity hprop hconv hlsc
  have hbi := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hconv hlsc hprop.ne_bot
  have h := isEpsConvex_iff_isEpsSmooth_fenchelConjugate hreg.1 hreg.2.1 hreg.2.2 ε
  rw [hbi] at h; exact h.symm

/-- Unified smoothness–conjugate duality for all $L \ge 0$ (including $L = 0$ affine functions). -/
theorem tfae_isStronglySmoothWith_nonneg {L : ℝ} (hL : 0 ≤ L) :
    List.TFAE [
      IsStronglySmoothWith L f,
      (∀ x : H, f x ≠ ⊤) ∧ ∃ g : H → H, TauCeti.HasLipschitzGrad L (fun x ↦ (f x).toReal) g,
      IsEpsConvex (ENNReal.ofReal L)⁻¹ (TauCeti.fenchelConjugate (innerₗ H) f),
      IsSetEpsMonotone (ENNReal.ofReal L)⁻¹
        (MonotoneOperator.opInv (TauCeti.subdifferential (innerₗ H) f))] := by
  have hreg := fenchelConjugate_innerₗ_regularity hprop hconv hlsc
  have hbi := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hconv hlsc hprop.ne_bot
  rw [show MonotoneOperator.opInv (TauCeti.subdifferential (innerₗ H) f) =
      TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) f) by
    rw [← opInv_subdifferential_fenchelConjugate hprop hconv hlsc, MonotoneOperator.opInv_opInv]]
  rcases hL.eq_or_lt with rfl | hpos
  · simp only [ENNReal.ofReal_zero, ENNReal.inv_zero]
    have ht := tfae_isEpsConvex_top hreg.1 hreg.2.1 hreg.2.2; rw [hbi] at ht
    have h1 : IsStronglySmoothWith 0 f ↔ IsEpsSmooth ⊤ f := by
      rw [isEpsSmooth_top_iff]; exact ⟨fun hf ↦ ⟨hconv, hf⟩, fun h ↦ h.2⟩
    tfae_have 1 ↔ 3 := h1.trans (ht.out 3 1); tfae_have 1 ↔ 2 := h1.trans (ht.out 3 4)
    tfae_have 3 ↔ 4 := ht.out 1 2; tfae_finish
  · rw [← ENNReal.ofReal_inv_of_pos hpos]
    have ht := tfae_isStronglyConvexWith_pos hreg.1 hreg.2.1 hreg.2.2 (inv_pos.mpr hpos)
    rw [inv_inv, hbi] at ht
    have h3 := isEpsConvex_ofReal_iff (inv_nonneg.mpr hpos.le)
      (f := TauCeti.fenchelConjugate (innerₗ H) f)
    have h4 := isSetEpsMonotone_ofReal_iff (inv_nonneg.mpr hpos.le)
      (A := TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) f))
    tfae_have 1 ↔ 3 := (ht.out 3 1).trans h3.symm; tfae_have 1 ↔ 2 := ht.out 3 4
    tfae_have 3 ↔ 4 := h3.trans ((ht.out 1 2).trans h4.symm); tfae_finish

end RegularPotential

end Duality

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Concrete witness separating the harmonic mean ($0$), scalar resolvent average ($1/2$), and
arithmetic mean ($1$) for $\alpha = (0, 2)$, $w = (1/2, 1/2)$, $\mu = 1$. -/
theorem scalarResolventAverage_witness_strict_bounds :
    (∑ i : Fin 2, (![(1 / 2 : ℝ≥0∞), 1 / 2] i) * (![(0 : ℝ≥0∞), 2] i)⁻¹)⁻¹ <
      scalarResolventAverage Finset.univ ![(0 : ℝ≥0∞), 2] ![1 / 2, 1 / 2] 1 ∧
    scalarResolventAverage Finset.univ ![(0 : ℝ≥0∞), 2] ![1 / 2, 1 / 2] 1 <
      ∑ i : Fin 2, (![(1 / 2 : ℝ≥0∞), 1 / 2] i) * ![(0 : ℝ≥0∞), 2] i := by
  have h12 : (1 / 2 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)
  have hval : scalarResolventAverage Finset.univ ![(0 : ℝ≥0∞), 2] ![1 / 2, 1 / 2] 1 = 1 / 2 := by
    have hα : (![(0 : ℝ≥0∞), 2] : Fin 2 → ℝ≥0∞) = fun i ↦ ENNReal.ofReal (![(0 : ℝ), 2] i) := by
      ext i; fin_cases i <;> simp
    have hw : (![(1 / 2 : ℝ≥0∞), 1 / 2] : Fin 2 → ℝ≥0∞) =
        fun i ↦ ENNReal.ofReal (![(1 / 2 : ℝ), 1 / 2] i) := by ext i; fin_cases i <;> simp
    have hto := toReal_scalarResolventAverage_ofReal (s := Finset.univ)
      (a := ![(0 : ℝ), 2]) (lam := ![(1 / 2 : ℝ), 1 / 2]) (m := 1)
      (fun i _ ↦ by fin_cases i <;> norm_num) (fun i _ ↦ by fin_cases i <;> norm_num)
      (by rw [Fin.sum_univ_two]; norm_num) zero_lt_one
    rw [ENNReal.ofReal_one, ← hα, ← hw, Fin.sum_univ_two] at hto
    have hnt : scalarResolventAverage Finset.univ ![(0 : ℝ≥0∞), 2] ![1 / 2, 1 / 2] 1 ≠ ⊤ := by
      rw [← lt_top_iff_ne_top, scalarResolventAverage_lt_top_iff
        (fun i _ ↦ by fin_cases i <;> exact ENNReal.div_pos one_ne_zero (by norm_num)) one_ne_zero]
      exact ⟨0, Finset.mem_univ 0, ENNReal.zero_lt_top⟩
    rw [← ENNReal.toReal_eq_toReal_iff' hnt h12, hto, ENNReal.toReal_div]; norm_num
  have hharm : (∑ i : Fin 2, (![(1 / 2 : ℝ≥0∞), 1 / 2] i) * (![(0 : ℝ≥0∞), 2] i)⁻¹)⁻¹ = 0 := by
    rw [Fin.sum_univ_two]; simp [ENNReal.inv_zero, ENNReal.mul_top]
  have harith : ∑ i : Fin 2, (![(1 / 2 : ℝ≥0∞), 1 / 2] i) * ![(0 : ℝ≥0∞), 2] i = 1 := by
    rw [Fin.sum_univ_two]; simp [one_div, ENNReal.inv_mul_cancel]
  rw [hval, hharm, harith]; refine ⟨ENNReal.div_pos one_ne_zero (by norm_num), ?_⟩
  rw [← ENNReal.toReal_lt_toReal h12 ENNReal.one_ne_top, ENNReal.toReal_div]; norm_num

/-- Concrete boundary witness: $r_1((0, \infty), (1/2, 1/2)) = 1$. -/
theorem scalarResolventAverage_witness_zero_top :
    scalarResolventAverage Finset.univ ![(0 : ℝ≥0∞), ⊤] ![1 / 2, 1 / 2] 1 = 1 := by
  rw [scalarResolventAverage_finTwo]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inv_one, zero_add, mul_one,
    top_add, ENNReal.inv_top, mul_zero, add_zero, one_div, inv_inv]
  rw [← one_add_one_eq_two]; exact ENNReal.add_sub_cancel_right ENNReal.one_ne_top

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The scaled half-squared norm $x \mapsto \frac{c}{2} \|x\|^2$ is $c$-strongly convex. -/
theorem isStronglyConvexWith_half_mul_norm_sq (c : ℝ) :
    IsStronglyConvexWith c (fun x : H ↦ (((c / 2) * ‖x‖ ^ 2 : ℝ) : EReal)) := by
  rw [isStronglyConvexWith_coe_iff, strongConvexOn_iff_convex]
  simpa using convexOn_const (0 : ℝ) (convex_univ (𝕜 := ℝ) (E := H))

/-- On a nontrivial inner product space, $x \mapsto \frac{c}{2} \|x\|^2$ is NOT $c'$-strongly
convex whenever $c < c'$. -/
theorem not_isStronglyConvexWith_half_mul_norm_sq_of_lt [Nontrivial H] {c c' : ℝ} (h : c < c') :
    ¬ IsStronglyConvexWith c' (fun x : H ↦ (((c / 2) * ‖x‖ ^ 2 : ℝ) : EReal)) := by
  rw [isStronglyConvexWith_coe_iff]; intro hsc; obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hle := hsc.2 (mem_univ v) (mem_univ (-v)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  dsimp only at hle
  rw [show (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • (-v) = 0 by module, norm_zero,
    show v - (-v) = (2 : ℝ) • v by module, norm_smul, Real.norm_ofNat, norm_neg] at hle
  simp only [smul_eq_mul] at hle
  have hvpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv); nlinarith

/-- Positive and negative witnesses for `IsStronglyConvexWith ε`. -/
theorem exists_nontrivial_isStronglyConvexWith_and_not [Nontrivial H] {ε : ℝ} :
    (∃ f : H → EReal, IsProperPotential f ∧ IsStronglyConvexWith ε f) ∧
      (∃ f : H → EReal, IsProperPotential f ∧ ¬ IsStronglyConvexWith ε f) :=
  ⟨⟨fun x ↦ (((ε / 2) * ‖x‖ ^ 2 : ℝ) : EReal), ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
      isStronglyConvexWith_half_mul_norm_sq ε⟩,
    ⟨fun x ↦ ((((ε - 1) / 2) * ‖x‖ ^ 2 : ℝ) : EReal),
      ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
      not_isStronglyConvexWith_half_mul_norm_sq_of_lt (by linarith)⟩⟩

/-- Positive and negative witnesses for `IsEpsConvex ε` across all $\varepsilon \in [0, \infty]$.
-/
theorem exists_nontrivial_isEpsConvex_and_not [Nontrivial H] (ε : ℝ≥0∞) :
    (∃ f : H → EReal, IsProperPotential f ∧ IsEpsConvex ε f) ∧
      (∃ f : H → EReal, IsProperPotential f ∧ ¬ IsEpsConvex ε f) := by
  refine ⟨⟨MonotoneOperator.indicatorEReal {(0 : H)},
      ⟨fun z ↦ by by_cases hz : z = 0 <;> simp [hz], 0, by simp⟩,
      IsEpsConvex.mono le_top <| isEpsConvex_top_iff.mpr fun x hx y hy ↦ by
        have hx0 : x = 0 := by by_contra h; exact hx (by simp [h])
        have hy0 : y = 0 := by by_contra h; exact hy (by simp [h])
        exact hx0.trans hy0.symm⟩, ?_⟩
  by_cases htop : ε = ⊤
  · subst htop; obtain ⟨v, hv⟩ := exists_ne (0 : H)
    refine ⟨fun _ ↦ (0 : EReal), ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩, ?_⟩
    rw [isEpsConvex_top_iff]
    exact fun hs ↦ hv (hs (EReal.coe_ne_top (0 : ℝ)) (EReal.coe_ne_top (0 : ℝ)))
  · refine ⟨fun x ↦ (((((ε.toReal - 1) / 2) * ‖x‖ ^ 2 : ℝ)) : EReal),
      ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩, ?_⟩
    simp only [isEpsConvex_iff, htop, ↓reduceIte]
    exact not_isStronglyConvexWith_half_mul_norm_sq_of_lt (by linarith)

/-- Positive and negative witnesses for `IsSetEpsMonotone ε` across all
$\varepsilon \in [0, \infty]$. -/
theorem exists_nontrivial_isSetEpsMonotone_and_not [Nontrivial H] (ε : ℝ≥0∞) :
    (∃ A : H → Set H, (MonotoneOperator.graph A).Nonempty ∧ IsSetEpsMonotone ε A) ∧
      (∃ A : H → Set H, (MonotoneOperator.graph A).Nonempty ∧ ¬ IsSetEpsMonotone ε A) := by
  classical
  refine ⟨⟨fun x ↦ if x = 0 then Set.univ else ∅, ⟨(0, 0), by simp⟩,
      IsSetEpsMonotone.mono le_top <| isSetEpsMonotone_top_iff.mpr fun x y _ _ hu hv ↦ by
        have hx : x = 0 := by by_contra h; simp [h] at hu
        have hy : y = 0 := by by_contra h; simp [h] at hv
        exact hx.trans hy.symm⟩, ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine ⟨MonotoneOperator.ofFun (fun x : H ↦ -x), ⟨(0, 0), by simp⟩, ?_⟩
  by_cases htop : ε = ⊤
  · subst htop; rw [isSetEpsMonotone_top_iff]
    exact fun h ↦ hv (h (x := v) (y := 0) (u := -v) (v := 0) rfl (by simp))
  · simp only [isSetEpsMonotone_iff, htop, ↓reduceIte, MonotoneOperator.isSetStronglyMonotone_iff]
    intro h; have hle := h (x := v) (y := 0) (u := -v) (v := 0) rfl (by simp)
    simp only [sub_zero, inner_neg_right, real_inner_self_eq_norm_sq] at hle
    have hvpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    nlinarith [ENNReal.toReal_nonneg (a := ε)]

/-- The scaled half-squared norm $x \mapsto \frac{L}{2} \|x\|^2$ is $L$-strongly smooth. -/
theorem isStronglySmoothWith_half_mul_norm_sq (L : ℝ) :
    IsStronglySmoothWith L (fun x : H ↦ (((L / 2) * ‖x‖ ^ 2 : ℝ) : EReal)) := by
  refine ⟨fun _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, ?_⟩
  have hfun : (fun x : H ↦ L / 2 * ‖x‖ ^ 2 - ((((L / 2) * ‖x‖ ^ 2 : ℝ) : EReal)).toReal) =
      fun _ ↦ 0 := funext fun x ↦ by rw [EReal.toReal_coe, sub_self]
  rw [hfun]; exact convexOn_const (0 : ℝ) convex_univ

/-- On a nontrivial inner product space, $x \mapsto \frac{L}{2} \|x\|^2$ is NOT $L'$-strongly
smooth whenever $L' < L$. -/
theorem not_isStronglySmoothWith_half_mul_norm_sq_of_lt [Nontrivial H] {L' L : ℝ} (h : L' < L) :
    ¬ IsStronglySmoothWith L' (fun x : H ↦ (((L / 2) * ‖x‖ ^ 2 : ℝ) : EReal)) := by
  rintro ⟨-, hconv⟩
  have h0 : ConvexOn ℝ Set.univ (fun x : H ↦ ((L' - L) / 2) * ‖x‖ ^ 2) := by
    convert hconv using 1; ext x; rw [EReal.toReal_coe]; ring
  exact not_isStronglyConvexWith_half_mul_norm_sq_of_lt (sub_neg.mpr h)
    (isStronglyConvexWith_coe_iff.mpr (strongConvexOn_zero.mpr h0))

/-- Positive and negative witnesses for `IsStronglySmoothWith L`. -/
theorem exists_nontrivial_isStronglySmoothWith_and_not [Nontrivial H] (L : ℝ) :
    (∃ f : H → EReal, IsProperPotential f ∧ IsStronglySmoothWith L f) ∧
      (∃ f : H → EReal, IsProperPotential f ∧ ¬ IsStronglySmoothWith L f) :=
  ⟨⟨fun x ↦ (((L / 2) * ‖x‖ ^ 2 : ℝ) : EReal), ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
      isStronglySmoothWith_half_mul_norm_sq L⟩,
    ⟨fun x ↦ ((((L + 1) / 2) * ‖x‖ ^ 2 : ℝ) : EReal),
      ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
      not_isStronglySmoothWith_half_mul_norm_sq_of_lt (by linarith)⟩⟩

/-- Positive and negative witnesses for `IsEpsSmooth ε` across all $\varepsilon \in [0, \infty]$.
-/
theorem exists_nontrivial_isEpsSmooth_and_not [Nontrivial H] (ε : ℝ≥0∞) :
    (∃ f : H → EReal, IsProperPotential f ∧ IsEpsSmooth ε f) ∧
      (∃ f : H → EReal, IsProperPotential f ∧ ¬ IsEpsSmooth ε f) := by
  refine ⟨⟨fun _ ↦ (0 : EReal), ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩, ?_⟩,
    ⟨fun x ↦ (((((-1 : ℝ) / 2) * ‖x‖ ^ 2 : ℝ)) : EReal),
      ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩, fun hs ↦
        not_isStronglyConvexWith_half_mul_norm_sq_of_lt (by norm_num : (-1 : ℝ) < 0)
          (isStronglyConvexWith_zero_iff.mpr hs.convex_epigraph)⟩⟩
  refine IsEpsSmooth.mono le_top <| isEpsSmooth_top_iff.mpr ⟨?_, isStronglySmoothWith_zero_iff.mpr
    ⟨fun _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, concaveOn_const _ convex_univ⟩⟩
  have h0 := (convexOn_const (0 : ℝ) (convex_univ (𝕜 := ℝ) (E := H))).convex_epigraph
  convert h0 using 1; ext ⟨z, r⟩; simp

end Witnesses

end VariationalAnalysis
