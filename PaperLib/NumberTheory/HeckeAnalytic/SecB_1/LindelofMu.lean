module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.NumberTheory.LSeries.Convergence
public import TauCeti.Analysis.Complex.VerticalStrip.Growth

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Lindelöf Growth Function, Half-Strip Phragmén–Lindelöf Convexity, and Cauchy Derivative Bounds

This module develops the Lindelöf growth exponent `μ_f(σ)` along vertical lines `Re s = σ` for
complex-valued functions, together with the half-strip Phragmén–Lindelöf maximum principle, sharp
linear interpolation of boundary vertical orders, convexity and continuity of `μ_f`, uniform
vertical-strip bounds, Dirichlet-series boundary vanishing, pole-clearing polynomial shifts, and
Cauchy derivative preservation.

## Main declarations

* `HasVerticalLineOrder`, `lindelofMu`, `poleClearingPoly`, `norm_le_of_upper_half_strip`,
  `norm_le_of_lower_half_strip`, `exists_uniform_strip_bound_of_boundary_orders`,
  `convexOn_lindelofMu`, `lindelofMu_convex_le`, `continuousOn_lindelofMu`,
  `exists_uniform_strip_bound_lindelofMu`, `lindelofMu_eq_zero_of_LSeries_ge`,
  `lindelofMu_of_finite_poles`, `hasVerticalStripGrowth_iteratedDeriv`,
  `exists_uniform_strip_bound_iteratedDeriv_lindelofMu`, `lindelofMu_iteratedDeriv_le`,
  `lindelofMu_const`, `lindelofMu_pow`, `lindelofMu_inv_sub_one`.

## References

* Adrian Barquero-Sanchez, Jack Heimrath, Bernd Sing, Nicolás Sirolli, Caylee Spivey, et al.,
  *The distribution of $k$-free ideals in ray class groups*, arXiv:2608.13509 (2026) (source
  licensed under CC BY 4.0).
-/

public noncomputable section

open Complex Filter Set Metric Asymptotics Bornology
open scoped Topology Real

namespace Lindelof

/-! ### Section 1: Definitions and basic API -/

/-- `f` has polynomial vertical-line growth of exponent at most `k` along `Re s = σ`. -/
def HasVerticalLineOrder (f : ℂ → ℂ) (σ k : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
    ∀ t : ℝ, T₀ ≤ |t| → ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ k

/-- The Lindelöf growth exponent `μ_f(σ) = inf {k ≥ 0 | HasVerticalLineOrder f σ k}`. -/
def lindelofMu (f : ℂ → ℂ) (σ : ℝ) : ℝ :=
  sInf {k : ℝ | 0 ≤ k ∧ HasVerticalLineOrder f σ k}

/-- Definitional characterization of `HasVerticalLineOrder`. -/
theorem hasVerticalLineOrder_def (f : ℂ → ℂ) (σ k : ℝ) :
    HasVerticalLineOrder f σ k ↔ ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ t : ℝ, T₀ ≤ |t| → ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ k := Iff.rfl

/-- Definitional characterization of `lindelofMu`. -/
theorem lindelofMu_def (f : ℂ → ℂ) (σ : ℝ) :
    lindelofMu f σ = sInf {k : ℝ | 0 ≤ k ∧ HasVerticalLineOrder f σ k} := by rfl

/-- Monotonicity of `HasVerticalLineOrder` in the growth exponent. -/
theorem HasVerticalLineOrder.mono {f : ℂ → ℂ} {σ k k' : ℝ}
    (h : HasVerticalLineOrder f σ k) (hk : k ≤ k') : HasVerticalLineOrder f σ k' := by
  obtain ⟨C, hC, T₀, hT₀, hbd⟩ := h
  exact ⟨C, hC, T₀, hT₀, fun t ht ↦ (hbd t ht).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (hT₀.trans ht) hk) hC.le)⟩

/-- The Lindelöf growth exponent is always nonnegative. -/
theorem lindelofMu_nonneg (f : ℂ → ℂ) (σ : ℝ) : 0 ≤ lindelofMu f σ :=
  Real.sInf_nonneg fun _ hx ↦ hx.1

/-- Any nonnegative admissible vertical-line order bounds `lindelofMu` from above. -/
theorem lindelofMu_le_of_hasVerticalLineOrder {f : ℂ → ℂ} {σ k : ℝ} (hk : 0 ≤ k)
    (h : HasVerticalLineOrder f σ k) : lindelofMu f σ ≤ k :=
  csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨hk, h⟩

/-- Any exponent strictly above `lindelofMu f σ` is an admissible vertical-line order, provided
`f` has some finite vertical-line order at `σ`. -/
theorem hasVerticalLineOrder_of_lindelofMu_lt {f : ℂ → ℂ} {σ k : ℝ}
    (hfin : ∃ ξ ≥ 0, HasVerticalLineOrder f σ ξ) (hk : lindelofMu f σ < k) :
    HasVerticalLineOrder f σ k := by
  obtain ⟨ξ, hξ, hξk⟩ := (csInf_lt_iff
    (⟨0, fun _ hx ↦ hx.1⟩ : BddBelow {ξ : ℝ | 0 ≤ ξ ∧ HasVerticalLineOrder f σ ξ}) hfin).mp hk
  exact hξ.2.mono hξk.le

/-- For every `ε > 0`, `lindelofMu f σ + ε` is an admissible vertical-line order whenever `f`
has finite vertical-line order at `σ`. -/
theorem hasVerticalLineOrder_lindelofMu_add {f : ℂ → ℂ} {σ ε : ℝ} (hε : 0 < ε)
    (hfin : ∃ ξ ≥ 0, HasVerticalLineOrder f σ ξ) :
    HasVerticalLineOrder f σ (lindelofMu f σ + ε) :=
  hasVerticalLineOrder_of_lindelofMu_lt hfin (lt_add_of_pos_right _ hε)

/-- If `f` is uniformly bounded for large `|t|` along `Re s = σ`, then `lindelofMu f σ = 0`. -/
theorem lindelofMu_eq_zero_of_bounded {f : ℂ → ℂ} {σ : ℝ}
    (h : ∃ M T₀ : ℝ, 1 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ |t| → ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M) :
    lindelofMu f σ = 0 := by
  obtain ⟨M, T₀, hT₀, hbd⟩ := h
  exact le_antisymm (lindelofMu_le_of_hasVerticalLineOrder le_rfl
    ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1), T₀, hT₀, fun t ht ↦ by
      simpa only [Real.rpow_zero, mul_one] using (hbd t ht).trans (le_max_left M 1)⟩)
    (lindelofMu_nonneg f σ)

/-- Vertical-strip polynomial growth implies a finite vertical-line order on every vertical line. -/
theorem hasVerticalLineOrder_of_hasVerticalStripGrowth {f : ℂ → ℂ}
    (hf : TauCeti.HasVerticalStripGrowth f) (σ : ℝ) : ∃ ξ ≥ 0, HasVerticalLineOrder f σ ξ := by
  obtain ⟨C, hC, A, hA, T₀, _, hbd⟩ := hf.exists_bound (le_refl σ)
  refine ⟨A, hA, C * (2 : ℝ) ^ A, by positivity, max 1 T₀, le_max_left _ _, fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ |t| := (le_max_left 1 T₀).trans ht
  have hstep := hbd ((σ : ℂ) + (t : ℂ) * I) (by simp) (by simpa using (le_max_right 1 T₀).trans ht)
  simp only [add_im, ofReal_im, mul_I_im, ofReal_re, zero_add] at hstep
  calc ‖f ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) ^ A := hstep
    _ ≤ C * (2 * |t|) ^ A := by gcongr; linarith
    _ = C * (2 : ℝ) ^ A * |t| ^ A := by rw [Real.mul_rpow zero_le_two (abs_nonneg t), mul_assoc]

/-- Two functions agreeing for large `|t|` on `Re s = σ` have the same Lindelöf exponent at `σ`. -/
theorem lindelofMu_congr {f g : ℂ → ℂ} {σ : ℝ}
    (h : ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ |t| →
      f ((σ : ℂ) + (t : ℂ) * Complex.I) = g ((σ : ℂ) + (t : ℂ) * Complex.I)) :
    lindelofMu f σ = lindelofMu g σ := by
  obtain ⟨T₀, hT₀, heq⟩ := h
  have hiff : ∀ k : ℝ, HasVerticalLineOrder f σ k ↔ HasVerticalLineOrder g σ k := fun k ↦ by
    constructor <;> rintro ⟨C, hC, T₁, hT₁, hbd⟩ <;>
      refine ⟨C, hC, max T₀ T₁, le_max_of_le_left hT₀, fun t ht ↦ ?_⟩
    · rw [← heq t ((le_max_left _ _).trans ht)]; exact hbd t ((le_max_right _ _).trans ht)
    · rw [heq t ((le_max_left _ _).trans ht)]; exact hbd t ((le_max_right _ _).trans ht)
  simp only [lindelofMu_def, hiff]

/-- Asymptotic norm domination along `Re s = σ` implies inequality of Lindelöf exponents, assuming
the dominating function has finite vertical-line order at `σ`. -/
theorem lindelofMu_le_of_norm_le {f g : ℂ → ℂ} {σ : ℝ}
    (h : ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ t : ℝ, T₀ ≤ |t| →
        ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * ‖g ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
    (hfin : ∃ ξ ≥ 0, HasVerticalLineOrder g σ ξ) :
    lindelofMu f σ ≤ lindelofMu g σ := by
  obtain ⟨C, hC, T₀, hT₀, hdom⟩ := h
  refine csInf_le_csInf ⟨0, fun _ hx ↦ hx.1⟩ hfin fun k hk ↦ ⟨hk.1, ?_⟩
  obtain ⟨D, hD, T₁, hT₁, hbd⟩ := hk.2
  refine ⟨C * D, mul_pos hC hD, max T₀ T₁, le_max_of_le_left hT₀, fun t ht ↦ ?_⟩
  calc ‖f ((σ : ℂ) + (t : ℂ) * I)‖
      ≤ C * ‖g ((σ : ℂ) + (t : ℂ) * I)‖ := hdom t ((le_max_left _ _).trans ht)
    _ ≤ C * (D * |t| ^ k) := mul_le_mul_of_nonneg_left (hbd t ((le_max_right _ _).trans ht)) hC.le
    _ = C * D * |t| ^ k := (mul_assoc C D _).symm

/-- Subadditivity of `lindelofMu` with respect to pointwise addition. -/
theorem lindelofMu_add_le {f g : ℂ → ℂ} {σ : ℝ}
    (hf : ∃ ξ ≥ 0, HasVerticalLineOrder f σ ξ)
    (hg : ∃ ξ ≥ 0, HasVerticalLineOrder g σ ξ) :
    lindelofMu (fun s ↦ f s + g s) σ ≤ max (lindelofMu f σ) (lindelofMu g σ) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set k : ℝ := max (lindelofMu f σ) (lindelofMu g σ) + ε
  obtain ⟨C₁, hC₁, T₁, hT₁, hbd₁⟩ := hasVerticalLineOrder_of_lindelofMu_lt hf
    ((le_max_left _ _).trans_lt (lt_add_of_pos_right _ hε))
  obtain ⟨C₂, hC₂, T₂, hT₂, hbd₂⟩ := hasVerticalLineOrder_of_lindelofMu_lt hg
    ((le_max_right _ _).trans_lt (lt_add_of_pos_right _ hε))
  refine lindelofMu_le_of_hasVerticalLineOrder
    (add_nonneg ((lindelofMu_nonneg f σ).trans (le_max_left _ _)) hε.le)
    ⟨C₁ + C₂, add_pos hC₁ hC₂, max T₁ T₂, le_max_of_le_left hT₁, fun t ht ↦ ?_⟩
  calc ‖f ((σ : ℂ) + (t : ℂ) * I) + g ((σ : ℂ) + (t : ℂ) * I)‖
      ≤ ‖f ((σ : ℂ) + (t : ℂ) * I)‖ + ‖g ((σ : ℂ) + (t : ℂ) * I)‖ := norm_add_le _ _
    _ ≤ C₁ * |t| ^ k + C₂ * |t| ^ k :=
        add_le_add (hbd₁ t ((le_max_left _ _).trans ht)) (hbd₂ t ((le_max_right _ _).trans ht))
    _ = (C₁ + C₂) * |t| ^ k := (add_mul C₁ C₂ _).symm

/-- Subadditivity of `lindelofMu` with respect to pointwise multiplication. -/
theorem lindelofMu_mul_le {f g : ℂ → ℂ} {σ : ℝ}
    (hf : ∃ ξ ≥ 0, HasVerticalLineOrder f σ ξ)
    (hg : ∃ ξ ≥ 0, HasVerticalLineOrder g σ ξ) :
    lindelofMu (fun s ↦ f s * g s) σ ≤ lindelofMu f σ + lindelofMu g σ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨C₁, hC₁, T₁, hT₁, hbd₁⟩ := hasVerticalLineOrder_lindelofMu_add (half_pos hε) hf
  obtain ⟨C₂, hC₂, T₂, hT₂, hbd₂⟩ := hasVerticalLineOrder_lindelofMu_add (half_pos hε) hg
  refine lindelofMu_le_of_hasVerticalLineOrder
    (add_nonneg (add_nonneg (lindelofMu_nonneg f σ) (lindelofMu_nonneg g σ)) hε.le)
    ⟨C₁ * C₂, mul_pos hC₁ hC₂, max T₁ T₂, le_max_of_le_left hT₁, fun t ht ↦ ?_⟩
  have htpos : 0 < |t| := lt_of_lt_of_le zero_lt_one ((le_max_of_le_left hT₁).trans ht)
  rw [norm_mul]
  calc ‖f ((σ : ℂ) + (t : ℂ) * I)‖ * ‖g ((σ : ℂ) + (t : ℂ) * I)‖
      ≤ (C₁ * |t| ^ (lindelofMu f σ + ε / 2)) * (C₂ * |t| ^ (lindelofMu g σ + ε / 2)) :=
        mul_le_mul (hbd₁ t ((le_max_left _ _).trans ht)) (hbd₂ t ((le_max_right _ _).trans ht))
          (norm_nonneg _) (mul_nonneg hC₁.le (Real.rpow_nonneg (abs_nonneg t) _))
    _ = (C₁ * C₂) * (|t| ^ (lindelofMu f σ + ε / 2) * |t| ^ (lindelofMu g σ + ε / 2)) := by ring
    _ = (C₁ * C₂) * |t| ^ (lindelofMu f σ + lindelofMu g σ + ε) := by
        rw [← Real.rpow_add htpos]; congr 2; ring

/-- Multiplication by a nonzero complex constant leaves `lindelofMu` unchanged. -/
theorem lindelofMu_const_mul {f : ℂ → ℂ} {σ : ℝ} {c : ℂ} (hc : c ≠ 0) :
    lindelofMu (fun s ↦ c * f s) σ = lindelofMu f σ := by
  have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hiff : ∀ k : ℝ, HasVerticalLineOrder (fun s ↦ c * f s) σ k ↔ HasVerticalLineOrder f σ k :=
    fun k ↦ by
      constructor <;> rintro ⟨C, hC, T₀, hT₀, hbd⟩
      · refine ⟨‖c‖⁻¹ * C, mul_pos (inv_pos.mpr hcn) hC, T₀, hT₀, fun t ht ↦ ?_⟩
        have h2 := mul_le_mul_of_nonneg_left (norm_mul c _ ▸ hbd t ht) (inv_nonneg.mpr hcn.le)
        rwa [inv_mul_cancel_left₀ hcn.ne', ← mul_assoc] at h2
      · refine ⟨‖c‖ * C, mul_pos hcn hC, T₀, hT₀, fun t ht ↦ ?_⟩
        rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hbd t ht) hcn.le
  simp only [lindelofMu_def, hiff]

private lemma hasVerticalLineOrder_comp_add_im_imp {f : ℂ → ℂ} {σ t₀ k : ℝ}
    (h : HasVerticalLineOrder f σ k) :
    HasVerticalLineOrder (fun s ↦ f (s + I * (t₀ : ℂ))) σ k := by
  obtain ⟨C, hC, T₀, hT₀, hbd⟩ := h
  refine ⟨C * (2 : ℝ) ^ |k|, by positivity, max (2 * T₀) (2 * |t₀| + 2),
    le_max_of_le_left (by linarith), fun t ht ↦ ?_⟩
  have h1 : 2 * T₀ ≤ |t| := (le_max_left _ _).trans ht
  have h2 : 2 * |t₀| + 2 ≤ |t| := (le_max_right _ _).trans ht
  have htpos : 0 < |t| := by linarith [abs_nonneg t₀]
  have hlo : (1 / 2 : ℝ) * |t| ≤ |t + t₀| := by
    have htri := abs_sub_abs_le_abs_sub t (-t₀); rw [sub_neg_eq_add, abs_neg] at htri; linarith
  have hhi : |t + t₀| ≤ 2 * |t| := (abs_add_le t t₀).trans (by linarith [abs_nonneg t₀])
  dsimp only
  rw [show ((σ : ℂ) + (t : ℂ) * I) + I * (t₀ : ℂ) = (σ : ℂ) + ((t + t₀ : ℝ) : ℂ) * I by
    push_cast; ring]
  refine (hbd (t + t₀) (by linarith)).trans ?_
  rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hC.le
  rcases le_or_gt 0 k with hk | hk
  · rw [abs_of_nonneg hk, ← Real.mul_rpow zero_le_two htpos.le]
    exact Real.rpow_le_rpow (by linarith) hhi hk
  · rw [abs_of_neg hk,
      show (2 : ℝ) ^ (-k) = (1 / 2 : ℝ) ^ k by
        rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two],
      ← Real.mul_rpow (by positivity) htpos.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hlo hk.le

/-- Vertical translation preserves `lindelofMu`. -/
theorem lindelofMu_comp_add_im (f : ℂ → ℂ) (σ t₀ : ℝ) :
    lindelofMu (fun s ↦ f (s + Complex.I * (t₀ : ℂ))) σ = lindelofMu f σ := by
  have hiff : ∀ k : ℝ,
      HasVerticalLineOrder (fun s ↦ f (s + I * (t₀ : ℂ))) σ k ↔ HasVerticalLineOrder f σ k :=
    fun k ↦ ⟨fun h ↦ by
      have heq : (fun s : ℂ ↦ f (s + I * ((-t₀ : ℝ) : ℂ) + I * (t₀ : ℂ))) = f := by
        ext s; congr 1; push_cast; ring
      simpa only [heq] using hasVerticalLineOrder_comp_add_im_imp (t₀ := -t₀) h,
      hasVerticalLineOrder_comp_add_im_imp⟩
  simp only [lindelofMu_def, hiff]

/-- Reflection `s ↦ 1 - s` reflects the argument of `lindelofMu` to `1 - σ`. -/
theorem lindelofMu_comp_one_sub (f : ℂ → ℂ) (σ : ℝ) :
    lindelofMu (fun s ↦ f (1 - s)) σ = lindelofMu f (1 - σ) := by
  have hiff : ∀ k : ℝ,
      HasVerticalLineOrder (fun s ↦ f (1 - s)) σ k ↔ HasVerticalLineOrder f (1 - σ) k :=
    fun k ↦ by
      constructor <;> rintro ⟨C, hC, T₀, hT₀, hbd⟩ <;> refine ⟨C, hC, T₀, hT₀, fun t ht ↦ ?_⟩
      · have h1 := hbd (-t) (by simpa only [abs_neg] using ht)
        simpa only [show (1 : ℂ) - ((σ : ℂ) + ((-t : ℝ) : ℂ) * I) =
          ((1 - σ : ℝ) : ℂ) + (t : ℂ) * I by push_cast; ring, abs_neg] using h1
      · have h1 := hbd (-t) (by simpa only [abs_neg] using ht)
        simpa only [show ((1 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I =
          (1 : ℂ) - ((σ : ℂ) + (t : ℂ) * I) by push_cast; ring, abs_neg] using h1
  simp only [lindelofMu_def, hiff]

/-- Schwarz reflection `s ↦ conj (f (conj s))` preserves `lindelofMu`. -/
theorem lindelofMu_comp_conj_conj (f : ℂ → ℂ) (σ : ℝ) :
    lindelofMu (fun s ↦ starRingEnd ℂ (f (starRingEnd ℂ s))) σ = lindelofMu f σ := by
  have hiff : ∀ k : ℝ,
      HasVerticalLineOrder (fun s ↦ starRingEnd ℂ (f (starRingEnd ℂ s))) σ k ↔
        HasVerticalLineOrder f σ k := fun k ↦ by
    have hconj : ∀ t : ℝ,
        starRingEnd ℂ ((σ : ℂ) + (t : ℂ) * I) = (σ : ℂ) + ((-t : ℝ) : ℂ) * I := fun t ↦ by simp
    constructor <;> rintro ⟨C, hC, T₀, hT₀, hbd⟩ <;> refine ⟨C, hC, T₀, hT₀, fun t ht ↦ ?_⟩
    · have h1 := hbd (-t) (by simpa only [abs_neg] using ht)
      rwa [Complex.norm_conj, hconj (-t), neg_neg, abs_neg] at h1
    · rw [Complex.norm_conj, hconj t]
      simpa only [abs_neg] using hbd (-t) (by simpa only [abs_neg] using ht)
  simp only [lindelofMu_def, hiff]

/-! ### Section 2: Pole-clearing polynomial shift -/

/-- The monic polynomial `∏_{p ∈ P} (s - p)` clearing poles at the multiset `P`. -/
def poleClearingPoly (P : Multiset ℂ) (s : ℂ) : ℂ := (P.map fun p ↦ s - p).prod

/-- Definitional formula for `poleClearingPoly`. -/
theorem poleClearingPoly_def (P : Multiset ℂ) (s : ℂ) :
    poleClearingPoly P s = (P.map fun p ↦ s - p).prod := by rfl

/-- The empty multiset has pole-clearing polynomial `1`. -/
@[simp] theorem poleClearingPoly_zero (s : ℂ) : poleClearingPoly 0 s = 1 := by
  simp [poleClearingPoly_def]

/-- Inserting a point `p` multiplies `poleClearingPoly` by `s - p`. -/
@[simp] theorem poleClearingPoly_cons (p : ℂ) (P : Multiset ℂ) (s : ℂ) :
    poleClearingPoly (p ::ₘ P) s = (s - p) * poleClearingPoly P s := by simp [poleClearingPoly_def]

/-- Every pole-clearing polynomial is entire. -/
theorem differentiable_poleClearingPoly (P : Multiset ℂ) :
    Differentiable ℂ (poleClearingPoly P) := by
  induction P using Multiset.induction with
  | empty => rw [funext poleClearingPoly_zero]; exact differentiable_const 1
  | cons p P ih =>
    rw [funext (poleClearingPoly_cons p P)]; exact (differentiable_id.sub_const p).mul ih

private lemma multiset_map_abs_le_sum {α : Type*} (m : Multiset α) (g : α → ℝ) {x : α}
    (hx : x ∈ m) : |g x| ≤ (m.map fun y ↦ |g y|).sum :=
  Multiset.single_le_sum (fun _ h ↦ by rcases Multiset.mem_map.mp h with ⟨_, _, rfl⟩; positivity)
    (|g x|) (Multiset.mem_map_of_mem (fun y ↦ |g y|) hx)

private lemma multiset_prod_norm_bounds {α : Type*} (m : Multiset α) (g : α → ℂ) (lo hi : ℝ)
    (hlo : 0 ≤ lo) (hbd : ∀ x ∈ m, lo ≤ ‖g x‖ ∧ ‖g x‖ ≤ hi) :
    lo ^ m.card ≤ ‖(m.map g).prod‖ ∧ ‖(m.map g).prod‖ ≤ hi ^ m.card := by
  induction m using Multiset.induction with
  | empty => simp
  | cons x m ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ', norm_mul]
    have hx := hbd x (Multiset.mem_cons_self x m)
    have ihm := ih fun y hy ↦ hbd y (Multiset.mem_cons_of_mem hy)
    exact ⟨mul_le_mul hx.1 ihm.1 (pow_nonneg hlo _) (norm_nonneg _),
      mul_le_mul hx.2 ihm.2 (norm_nonneg _) ((norm_nonneg _).trans hx.2)⟩

/-- Uniform two-sided polynomial bounds for `poleClearingPoly P` on any vertical strip
`σ ∈ [σ₁, σ₂]` at large height `|t|`. -/
theorem exists_norm_poleClearingPoly_bounds (P : Multiset ℂ) (σ₁ σ₂ : ℝ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
        c₁ * |t| ^ P.card ≤ ‖poleClearingPoly P ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ∧
          ‖poleClearingPoly P ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ c₂ * |t| ^ P.card := by
  let Mre : ℝ := max |σ₁| |σ₂| + (P.map fun p ↦ |p.re|).sum
  let Mim : ℝ := (P.map fun p ↦ |p.im|).sum
  refine ⟨(1 / 2 : ℝ) ^ P.card, by positivity, (2 : ℝ) ^ P.card, by positivity,
    max 1 (2 * (Mre + Mim)), le_max_left _ _, fun σ hσ t ht ↦ ?_⟩
  have hMre0 : 0 ≤ Mre := add_nonneg ((abs_nonneg σ₁).trans (le_max_left _ _))
    (Multiset.sum_nonneg fun _ h ↦ by rcases Multiset.mem_map.mp h with ⟨_, _, rfl⟩; positivity)
  have hMim0 : 0 ≤ Mim :=
    Multiset.sum_nonneg fun _ h ↦ by rcases Multiset.mem_map.mp h with ⟨_, _, rfl⟩; positivity
  have hT : 2 * (Mre + Mim) ≤ |t| := (le_max_right _ _).trans ht
  have hσ_abs : |σ| ≤ max |σ₁| |σ₂| := abs_le_max_abs_abs hσ.1 hσ.2
  have hfac : ∀ p ∈ P,
      (1 / 2 : ℝ) * |t| ≤ ‖((σ : ℂ) + (t : ℂ) * I) - p‖ ∧
        ‖((σ : ℂ) + (t : ℂ) * I) - p‖ ≤ 2 * |t| := fun p hp ↦ by
    have hpre : |p.re| ≤ (P.map fun q ↦ |q.re|).sum := multiset_map_abs_le_sum P Complex.re hp
    have hpim : |p.im| ≤ Mim := multiset_map_abs_le_sum P Complex.im hp
    have hre_diff : |(((σ : ℂ) + (t : ℂ) * I) - p).re| ≤ Mre := by
      simp only [sub_re, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
      exact (abs_sub σ p.re).trans (add_le_add hσ_abs hpre)
    have him_eq : (((σ : ℂ) + (t : ℂ) * I) - p).im = t - p.im := by simp
    constructor
    · exact (by have := abs_sub_abs_le_abs_sub t p.im; linarith :
        (1 / 2 : ℝ) * |t| ≤ |t - p.im|).trans (him_eq ▸ Complex.abs_im_le_norm _)
    · calc ‖((σ : ℂ) + (t : ℂ) * I) - p‖
          ≤ |(((σ : ℂ) + (t : ℂ) * I) - p).re| + |(((σ : ℂ) + (t : ℂ) * I) - p).im| :=
            Complex.norm_le_abs_re_add_abs_im _
        _ ≤ Mre + (|t| + |p.im|) := by rw [him_eq]; exact add_le_add hre_diff (abs_sub t p.im)
        _ ≤ 2 * |t| := by linarith
  simpa only [poleClearingPoly_def, mul_pow] using
    multiset_prod_norm_bounds P (fun p ↦ ((σ : ℂ) + (t : ℂ) * I) - p)
      ((1 / 2 : ℝ) * |t|) (2 * |t|) (by positivity) hfac

/-- Multiplying by `poleClearingPoly P` shifts vertical-line growth order by exactly `P.card`. -/
theorem hasVerticalLineOrder_poleClearingPoly_mul_iff (P : Multiset ℂ) (f : ℂ → ℂ) (σ k : ℝ) :
    HasVerticalLineOrder (fun s ↦ poleClearingPoly P s * f s) σ (k + (P.card : ℝ)) ↔
      HasVerticalLineOrder f σ k := by
  obtain ⟨c₁, hc₁, c₂, hc₂, T₁, hT₁, hP⟩ := exists_norm_poleClearingPoly_bounds P σ σ
  constructor <;> rintro ⟨C, hC, T₂, hT₂, hbd⟩
  · refine ⟨c₁⁻¹ * C, mul_pos (inv_pos.mpr hc₁) hC, max T₁ T₂, le_max_of_le_left hT₁, fun t ht ↦ ?_⟩
    have htpos : 0 < |t| := lt_of_lt_of_le zero_lt_one (hT₁.trans ((le_max_left _ _).trans ht))
    have hmul : (c₁ * |t| ^ P.card) * ‖f ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        C * (|t| ^ k * |t| ^ P.card) := by
      have hPf := hbd t ((le_max_right _ _).trans ht); rw [norm_mul] at hPf
      have h1 := (mul_le_mul_of_nonneg_right (hP σ ⟨le_rfl, le_rfl⟩ t
        ((le_max_left _ _).trans ht)).1 (norm_nonneg _)).trans hPf
      rwa [Real.rpow_add htpos, Real.rpow_natCast] at h1
    have hdiv : ‖f ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        C * |t| ^ k * |t| ^ P.card / (c₁ * |t| ^ P.card) := by
      rw [le_div_iff₀ (mul_pos hc₁ (pow_pos htpos P.card))]; linarith
    exact hdiv.trans_eq (by field_simp [hc₁.ne', (pow_pos htpos P.card).ne'])
  · refine ⟨c₂ * C, mul_pos hc₂ hC, max T₁ T₂, le_max_of_le_left hT₁, fun t ht ↦ ?_⟩
    have htpos : 0 < |t| := lt_of_lt_of_le zero_lt_one (hT₁.trans ((le_max_left _ _).trans ht))
    rw [norm_mul, Real.rpow_add htpos, Real.rpow_natCast]
    calc ‖poleClearingPoly P ((σ : ℂ) + (t : ℂ) * I)‖ * ‖f ((σ : ℂ) + (t : ℂ) * I)‖
        ≤ (c₂ * |t| ^ P.card) * (C * |t| ^ k) :=
          mul_le_mul (hP σ ⟨le_rfl, le_rfl⟩ t ((le_max_left _ _).trans ht)).2
            (hbd t ((le_max_right _ _).trans ht)) (norm_nonneg _) (by positivity)
      _ = c₂ * C * (|t| ^ k * |t| ^ P.card) := by ring

/-- Multiplying by `poleClearingPoly P` increases `lindelofMu` by at most `P.card`. -/
theorem lindelofMu_poleClearingPoly_mul_le (P : Multiset ℂ) {f : ℂ → ℂ} {σ : ℝ}
    (hfin : ∃ ξ ≥ 0, HasVerticalLineOrder f σ ξ) :
    lindelofMu (fun s ↦ poleClearingPoly P s * f s) σ ≤ lindelofMu f σ + (P.card : ℝ) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hord := (hasVerticalLineOrder_poleClearingPoly_mul_iff P f σ (lindelofMu f σ + ε)).mpr
    (hasVerticalLineOrder_lindelofMu_add hε hfin)
  linarith [lindelofMu_le_of_hasVerticalLineOrder
    (by linarith [lindelofMu_nonneg f σ, Nat.cast_nonneg (α := ℝ) P.card]) hord]

/-- Exact recovery of `lindelofMu f σ` from the Lindelöf exponent of `poleClearingPoly P * f`. -/
theorem lindelofMu_eq_max_zero_poleClearingPoly_mul_sub (P : Multiset ℂ) {f : ℂ → ℂ} {σ : ℝ}
    (hfin : ∃ ξ ≥ 0, HasVerticalLineOrder f σ ξ) :
    lindelofMu f σ =
      max 0 (lindelofMu (fun s ↦ poleClearingPoly P s * f s) σ - (P.card : ℝ)) := by
  refine le_antisymm ?_ (max_le (lindelofMu_nonneg f σ)
    (sub_le_iff_le_add.mpr (lindelofMu_poleClearingPoly_mul_le P hfin)))
  rcases eq_or_lt_of_le (lindelofMu_nonneg f σ) with h0 | hpos
  · rw [← h0]; exact le_max_left _ _
  · refine le_trans ?_ (le_max_right 0 _); rw [le_sub_iff_add_le]
    obtain ⟨ξ, hξ0, hξ⟩ := hfin
    refine le_csInf ⟨ξ + (P.card : ℝ), by positivity,
      (hasVerticalLineOrder_poleClearingPoly_mul_iff P f σ ξ).mpr hξ⟩ fun k hk ↦ ?_
    have hfk : HasVerticalLineOrder f σ (k - (P.card : ℝ)) :=
      (hasVerticalLineOrder_poleClearingPoly_mul_iff P f σ (k - (P.card : ℝ))).mp
        (by simpa only [sub_add_cancel] using hk.2)
    by_cases hneg : k - (P.card : ℝ) < 0
    · exfalso; linarith [lindelofMu_le_of_hasVerticalLineOrder le_rfl (hfk.mono hneg.le)]
    · push Not at hneg; linarith [lindelofMu_le_of_hasVerticalLineOrder hneg hfk]

/-- Multiplying by `poleClearingPoly P` shifts `lindelofMu` by exactly `P.card`, provided `f` does
not have negative vertical-line order at `σ`. -/
theorem lindelofMu_poleClearingPoly_mul (P : Multiset ℂ) {f : ℂ → ℂ} {σ : ℝ}
    (hfin : ∃ ξ ≥ 0, HasVerticalLineOrder f σ ξ)
    (hnd : ∀ k : ℝ, k < 0 → ¬ HasVerticalLineOrder f σ k) :
    lindelofMu (fun s ↦ poleClearingPoly P s * f s) σ = lindelofMu f σ + (P.card : ℝ) := by
  refine le_antisymm (lindelofMu_poleClearingPoly_mul_le P hfin) ?_
  obtain ⟨ξ, hξ0, hξ⟩ := hfin
  refine le_csInf ⟨ξ + (P.card : ℝ), by positivity,
    (hasVerticalLineOrder_poleClearingPoly_mul_iff P f σ ξ).mpr hξ⟩ fun k hk ↦ ?_
  have hfk : HasVerticalLineOrder f σ (k - (P.card : ℝ)) :=
    (hasVerticalLineOrder_poleClearingPoly_mul_iff P f σ (k - (P.card : ℝ))).mp
      (by simpa only [sub_add_cancel] using hk.2)
  have hnonneg : 0 ≤ k - (P.card : ℝ) := by
    by_contra hlt; push Not at hlt; exact hnd _ hlt hfk
  linarith [lindelofMu_le_of_hasVerticalLineOrder hnonneg hfk]

/-- Multiplying by `poleClearingPoly P` shifts `lindelofMu` by exactly `P.card` whenever
`0 < lindelofMu f σ`. -/
theorem lindelofMu_poleClearingPoly_mul_of_pos (P : Multiset ℂ) {f : ℂ → ℂ} {σ : ℝ}
    (hfin : ∃ ξ ≥ 0, HasVerticalLineOrder f σ ξ) (hpos : 0 < lindelofMu f σ) :
    lindelofMu (fun s ↦ poleClearingPoly P s * f s) σ = lindelofMu f σ + (P.card : ℝ) :=
  lindelofMu_poleClearingPoly_mul P hfin fun _ hk hord ↦
    not_lt_of_ge (lindelofMu_le_of_hasVerticalLineOrder le_rfl (hord.mono hk.le)) hpos

private lemma finset_prod_sub_eq_poleClearingPoly (S : Finset ℂ) (s : ℂ) :
    (∏ p ∈ S, (s - p)) = poleClearingPoly S.val s := rfl

/-- Multiplying by `∏ p ∈ S, (s - p)` increases `lindelofMu` by at most `S.card`. -/
theorem lindelofMu_finset_prod_sub_mul_le (S : Finset ℂ) {f : ℂ → ℂ} {σ : ℝ}
    (hfin : ∃ ξ ≥ 0, HasVerticalLineOrder f σ ξ) :
    lindelofMu (fun s ↦ (∏ p ∈ S, (s - p)) * f s) σ ≤ lindelofMu f σ + (S.card : ℝ) := by
  simpa only [finset_prod_sub_eq_poleClearingPoly, Finset.card_def] using
    lindelofMu_poleClearingPoly_mul_le S.val hfin

/-- Exact recovery of `lindelofMu f σ` from `∏ p ∈ S, (s - p)` times `f`. -/
theorem lindelofMu_eq_max_zero_finset_prod_sub_mul_sub (S : Finset ℂ) {f : ℂ → ℂ} {σ : ℝ}
    (hfin : ∃ ξ ≥ 0, HasVerticalLineOrder f σ ξ) :
    lindelofMu f σ = max 0 (lindelofMu (fun s ↦ (∏ p ∈ S, (s - p)) * f s) σ - (S.card : ℝ)) := by
  simpa only [finset_prod_sub_eq_poleClearingPoly, Finset.card_def] using
    lindelofMu_eq_max_zero_poleClearingPoly_mul_sub S.val hfin

/-- Multiplying by `∏ p ∈ S, (s - p)` shifts `lindelofMu` by `S.card` when `f` has no negative
vertical-line order at `σ`. -/
theorem lindelofMu_finset_prod_sub_mul (S : Finset ℂ) {f : ℂ → ℂ} {σ : ℝ}
    (hfin : ∃ ξ ≥ 0, HasVerticalLineOrder f σ ξ)
    (hnd : ∀ k : ℝ, k < 0 → ¬ HasVerticalLineOrder f σ k) :
    lindelofMu (fun s ↦ (∏ p ∈ S, (s - p)) * f s) σ = lindelofMu f σ + (S.card : ℝ) := by
  simpa only [finset_prod_sub_eq_poleClearingPoly, Finset.card_def] using
    lindelofMu_poleClearingPoly_mul S.val hfin hnd

/-- Multiplying by `∏ p ∈ S, (s - p)` shifts `lindelofMu` by `S.card` when `0 < lindelofMu f σ`. -/
theorem lindelofMu_finset_prod_sub_mul_of_pos (S : Finset ℂ) {f : ℂ → ℂ} {σ : ℝ}
    (hfin : ∃ ξ ≥ 0, HasVerticalLineOrder f σ ξ) (hpos : 0 < lindelofMu f σ) :
    lindelofMu (fun s ↦ (∏ p ∈ S, (s - p)) * f s) σ = lindelofMu f σ + (S.card : ℝ) := by
  simpa only [finset_prod_sub_eq_poleClearingPoly, Finset.card_def] using
    lindelofMu_poleClearingPoly_mul_of_pos S.val hfin hpos

/-! ### Section 3: Half-strip Phragmén–Lindelöf principle and sharp linear interpolation -/

private lemma upperHalfStrip_eq_reProdIm (σ₁ σ₂ T₀ : ℝ) :
    {z : ℂ | σ₁ < z.re ∧ z.re < σ₂ ∧ T₀ < z.im} = Ioo σ₁ σ₂ ×ℂ Ioi T₀ := by
  ext z; simp only [mem_ofPred_eq, mem_reProdIm, mem_Ioo, mem_Ioi, and_assoc]

private lemma lowerHalfStrip_eq_reProdIm (σ₁ σ₂ T₀ : ℝ) :
    {z : ℂ | σ₁ < z.re ∧ z.re < σ₂ ∧ z.im < T₀} = Ioo σ₁ σ₂ ×ℂ Iio T₀ := by
  ext z; simp only [mem_ofPred_eq, mem_reProdIm, mem_Ioo, mem_Iio, and_assoc]

/-- **Upper half-strip Phragmén–Lindelöf maximum principle**: if `h` is holomorphic on the open
upper half-strip `U = {z | σ₁ < Re z < σ₂, T₀ < Im z}`, continuous on its closure, satisfies an
exponential-of-power growth bound on `U`, and obeys `‖h w‖ ≤ M` on the three boundary rays of `U`,
then `‖h z‖ ≤ M` throughout the closed upper half-strip. -/
theorem norm_le_of_upper_half_strip {h : ℂ → ℂ} {σ₁ σ₂ T₀ M : ℝ} (hσ : σ₁ < σ₂)
    (hd : DiffContOnCl ℂ h {z : ℂ | σ₁ < z.re ∧ z.re < σ₂ ∧ T₀ < z.im})
    (hg : ∃ A B : ℝ,
      h =O[Bornology.cobounded ℂ ⊓ 𝓟 {z : ℂ | σ₁ < z.re ∧ z.re < σ₂ ∧ T₀ < z.im}]
        (fun w ↦ Real.exp (B * ‖w‖ ^ A)))
    (hleft : ∀ w : ℂ, w.re = σ₁ → T₀ ≤ w.im → ‖h w‖ ≤ M)
    (hright : ∀ w : ℂ, w.re = σ₂ → T₀ ≤ w.im → ‖h w‖ ≤ M)
    (hbot : ∀ w : ℂ, w.re ∈ Set.Icc σ₁ σ₂ → w.im = T₀ → ‖h w‖ ≤ M) :
    ∀ z : ℂ, z.re ∈ Set.Icc σ₁ σ₂ → T₀ ≤ z.im → ‖h z‖ ≤ M := by
  intro z hzre hzim
  rcases eq_or_lt_of_le hzre.1 with h1 | h1
  · exact hleft z h1.symm hzim
  rcases eq_or_lt_of_le hzre.2 with h2 | h2
  · exact hright z h2 hzim
  rcases eq_or_lt_of_le hzim with h3 | h3
  · exact hbot z hzre h3.symm
  wlog hM₀ : 0 < M generalizing M
  · refine le_of_forall_gt_imp_ge_of_dense fun M' hM' ↦
      this (fun w hre him ↦ (hleft w hre him).trans hM'.le)
        (fun w hre him ↦ (hright w hre him).trans hM'.le)
        (fun w hre him ↦ (hbot w hre him).trans hM'.le) ?_
    exact ((norm_nonneg (h ((σ₁ : ℂ) + (T₀ : ℂ) * I))).trans
      (hleft _ (by simp) (by simp))).trans_lt hM'
  let U : Set ℂ := {w : ℂ | σ₁ < w.re ∧ w.re < σ₂ ∧ T₀ < w.im}
  let m : ℝ := (σ₁ + σ₂) / 2
  let c : ℝ := Real.pi / (2 * (σ₂ - σ₁))
  have hc : 0 < c := div_pos Real.pi_pos (by linarith)
  let δ : ℝ := Real.cos (Real.pi / 4)
  have hδ : 0 < δ := by dsimp [δ]; rw [Real.cos_pi_div_four]; positivity
  let D : ℝ → ℂ → ℂ := fun ε w ↦
    Complex.exp (-(ε : ℂ) * Complex.exp ((c : ℂ) * (-Complex.I * (w - (m : ℂ)))))
  have hD_norm : ∀ ε : ℝ, ∀ w : ℂ,
      ‖D ε w‖ = Real.exp (-ε * Real.exp (c * w.im) * Real.cos (c * (w.re - m))) := fun ε w ↦ by
    dsimp [D]; rw [Complex.norm_exp]; congr 1
    have harg : (c : ℂ) * (-I * (w - (m : ℂ))) =
        ((c * w.im : ℝ) : ℂ) + (((-(c * (w.re - m))) : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp
    rw [harg, Complex.exp_add_mul_I]
    simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, add_re, exp_ofReal_re,
      exp_ofReal_im, mul_im, cos_ofReal_re, sin_ofReal_im, I_re, I_im, mul_zero, mul_one,
      zero_mul, sub_zero, add_zero, Real.cos_neg]; ring
  have hcos_ge : ∀ w : ℂ, w.re ∈ Icc σ₁ σ₂ → δ ≤ Real.cos (c * (w.re - m)) := fun w hw ↦ by
    have habs : |c * (w.re - m)| ≤ Real.pi / 4 := by
      rw [abs_mul, abs_of_pos hc]
      have hdiff : |w.re - m| ≤ (σ₂ - σ₁) / 2 :=
        abs_le.mpr (by dsimp [m]; constructor <;> linarith [hw.1, hw.2])
      calc c * |w.re - m| ≤ c * ((σ₂ - σ₁) / 2) := mul_le_mul_of_nonneg_left hdiff hc.le
        _ = Real.pi / 4 := by dsimp [c]; field_simp [show σ₂ - σ₁ ≠ 0 by linarith]; ring
    have hcos_abs : Real.cos (c * (w.re - m)) = Real.cos |c * (w.re - m)| := by
      rcases le_total 0 (c * (w.re - m)) with hx | hx
      · rw [abs_of_nonneg hx]
      · rw [abs_of_nonpos hx, Real.cos_neg]
    rw [hcos_abs]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, habs.trans (by linarith [Real.pi_pos])⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ habs
  have hD_le_exp : ∀ {ε : ℝ}, 0 < ε → ∀ w : ℂ, w.re ∈ Icc σ₁ σ₂ →
      ‖D ε w‖ ≤ Real.exp (-(ε * δ) * Real.exp (c * w.im)) := fun {ε} hε w hw ↦ by
    rw [hD_norm]
    exact Real.exp_le_exp.mpr (by
      have := mul_le_mul_of_nonneg_left (hcos_ge w hw)
        (mul_nonneg hε.le (Real.exp_pos (c * w.im)).le)
      linarith)
  have hD_le_one : ∀ {ε : ℝ}, 0 < ε → ∀ w : ℂ, w.re ∈ Icc σ₁ σ₂ → ‖D ε w‖ ≤ 1 :=
    fun {ε} hε w hw ↦ (hD_le_exp hε w hw).trans (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hε.le hδ.le))
        (Real.exp_pos _).le))
  suffices hε_bd : ∀ ε : ℝ, 0 < ε → ‖D ε z * h z‖ ≤ M by
    have htend : Tendsto (fun ε : ℝ ↦ ‖D ε z * h z‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖h z‖) := by
      have hcont : Continuous (fun ε : ℝ ↦ ‖D ε z * h z‖) := by dsimp [D]; fun_prop
      simpa only [show ‖D 0 z * h z‖ = ‖h z‖ by simp [D]] using
        (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    exact le_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε ↦ hε_bd ε hε)
  intro ε hε
  obtain ⟨A, B, hO⟩ := hg
  obtain ⟨C₀, hC₀, hC₀ev⟩ := hO.exists_pos
  have hR_exists : ∃ R : ℝ, max z.im (max T₀ 1) < R ∧
      ∀ w : ℂ, w.re ∈ Ioo σ₁ σ₂ → w.im = R → ‖D ε w * h w‖ ≤ M := by
    let p : ℝ := max A 0; let K : ℝ := |σ₁| + |σ₂| + 1
    have hK : 0 < K := by dsimp [K]; positivity
    rw [isBigOWith_iff, eventually_inf_principal] at hC₀ev
    obtain ⟨R₁, _, hR₁⟩ := (Filter.hasBasis_cobounded_norm (E := ℂ)).eventually_iff.mp hC₀ev
    have hlim : Tendsto (fun R : ℝ ↦
        C₀ * Real.exp (-(ε * δ) * Real.exp (c * R) + |B| * K ^ p * R ^ p)) atTop (𝓝 0) := by
      have hlo := ((isLittleO_rpow_exp_pos_mul_atTop p hc).const_mul_left
        (|B| * K ^ p)).tendsto_div_nhds_zero
      have hsub : Tendsto (fun R : ℝ ↦
          -(ε * δ) * Real.exp (c * R) + |B| * K ^ p * R ^ p) atTop atBot := by
        have hfac : Tendsto (fun R : ℝ ↦ -(ε * δ) + |B| * K ^ p * R ^ p / Real.exp (c * R))
            atTop (𝓝 (-(ε * δ))) := by simpa only [add_zero] using tendsto_const_nhds.add hlo
        refine (Tendsto.atTop_mul_neg (by nlinarith [hε, hδ])
          (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)) hfac).congr'
          (Eventually.of_forall fun R ↦ by
            dsimp only [Function.comp_def, id]; field_simp [(Real.exp_pos (c * R)).ne'])
      simpa only [Function.comp_def, mul_zero] using
        (Real.tendsto_exp_atBot.comp hsub).const_mul C₀
    obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp (hlim.eventually (ge_mem_nhds hM₀))
    let R : ℝ := max (max z.im (max T₀ 1)) (max R₁ R₂) + 1
    refine ⟨R, by dsimp [R]; linarith [le_max_left (max z.im (max T₀ 1)) (max R₁ R₂)],
      fun w hwre hwim ↦ ?_⟩
    have hR1 : 1 ≤ R := by dsimp [R]; grind
    have hRT₀ : T₀ < R := by dsimp [R]; grind
    have hRR₁ : R₁ ≤ R := by dsimp [R]; grind
    have hRR₂ : R₂ ≤ R := by dsimp [R]; grind
    have hwnorm_lo : R ≤ ‖w‖ :=
      (by rw [hwim, abs_of_pos (by linarith)] : R = |w.im|).trans_le (Complex.abs_im_le_norm w)
    have hwnorm_hi : ‖w‖ ≤ K * R := by
      have hwre_abs : |w.re| ≤ |σ₁| + |σ₂| := abs_le.mpr
        ⟨by linarith [hwre.1, neg_abs_le σ₁, abs_nonneg σ₂],
          by linarith [hwre.2, le_abs_self σ₂, abs_nonneg σ₁]⟩
      have hwim_abs : |w.im| = R := by rw [hwim, abs_of_pos (by linarith)]
      have := Complex.norm_le_abs_re_add_abs_im w
      dsimp [K]; nlinarith [abs_nonneg σ₁, abs_nonneg σ₂]
    have hexp_le : B * ‖w‖ ^ A ≤ |B| * K ^ p * R ^ p := by
      calc B * ‖w‖ ^ A ≤ |B| * ‖w‖ ^ p :=
            mul_le_mul (le_abs_self B)
              (Real.rpow_le_rpow_of_exponent_le (hR1.trans hwnorm_lo) (le_max_left A 0))
              (Real.rpow_nonneg (norm_nonneg w) _) (abs_nonneg B)
        _ ≤ |B| * (K * R) ^ p := by gcongr
        _ = |B| * K ^ p * R ^ p := by rw [Real.mul_rpow hK.le (by linarith)]; ring
    have hhw : ‖h w‖ ≤ C₀ * Real.exp (B * ‖w‖ ^ A) := by
      simpa only [Real.norm_eq_abs, Real.abs_exp] using
        hR₁ (hRR₁.trans hwnorm_lo) ⟨hwre.1, hwre.2, hwim ▸ hRT₀⟩
    rw [norm_mul]
    calc ‖D ε w‖ * ‖h w‖
        ≤ Real.exp (-(ε * δ) * Real.exp (c * R)) * (C₀ * Real.exp (|B| * K ^ p * R ^ p)) :=
          mul_le_mul (hwim ▸ hD_le_exp hε w (Ioo_subset_Icc_self hwre))
            (hhw.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hC₀.le))
            (norm_nonneg _) (Real.exp_pos _).le
      _ = C₀ * Real.exp (-(ε * δ) * Real.exp (c * R) + |B| * K ^ p * R ^ p) := by
          rw [Real.exp_add]; ring
      _ ≤ M := hR₂ R hRR₂
  obtain ⟨R, hRgt, hRbd⟩ := hR_exists
  have hT₀R : T₀ < R := lt_of_le_of_lt ((le_max_left T₀ 1).trans (le_max_right _ _)) hRgt
  have hzR : z.im < R := lt_of_le_of_lt (le_max_left _ _) hRgt
  have hD_diff : Differentiable ℂ (D ε) := by
    dsimp [D]
    exact (((differentiable_id.sub_const _).const_mul _).const_mul _).cexp.const_mul _ |>.cexp
  have hdiff_rect : DiffContOnCl ℂ (fun w ↦ D ε w * h w) (Ioo σ₁ σ₂ ×ℂ Ioo T₀ R) :=
    (hD_diff.diffContOnCl.smul hd).mono fun w hw ↦ ⟨hw.1.1, hw.1.2, hw.2.1⟩
  have hz_cl : z ∈ closure (Ioo σ₁ σ₂ ×ℂ Ioo T₀ R) := by
    rw [closure_reProdIm, closure_Ioo hσ.ne, closure_Ioo hT₀R.ne]
    exact ⟨⟨h1.le, h2.le⟩, ⟨h3.le, hzR.le⟩⟩
  refine Complex.norm_le_of_forall_mem_frontier_norm_le
    ((isBounded_Ioo σ₁ σ₂).reProdIm (isBounded_Ioo T₀ R)) hdiff_rect (fun w hw ↦ ?_) hz_cl
  rw [frontier_reProdIm, closure_Ioo hσ.ne, frontier_Ioo hσ, closure_Ioo hT₀R.ne,
    frontier_Ioo hT₀R] at hw
  have hwre_Icc : w.re ∈ Icc σ₁ σ₂ := by
    rcases hw with ⟨hre, _⟩ | ⟨hre, _⟩
    · exact hre
    · rcases hre with e | e <;> rw [e] <;>
        [exact left_mem_Icc.mpr hσ.le; exact right_mem_Icc.mpr hσ.le]
  have hwim_Icc : w.im ∈ Icc T₀ R := by
    rcases hw with ⟨_, him⟩ | ⟨_, him⟩
    · rcases him with e | e <;> rw [e] <;>
        [exact left_mem_Icc.mpr hT₀R.le; exact right_mem_Icc.mpr hT₀R.le]
    · exact him
  by_cases hside : w.re = σ₁ ∨ w.re = σ₂
  · rw [norm_mul, ← one_mul M]
    exact mul_le_mul (hD_le_one hε w hwre_Icc)
      (hside.elim (fun e ↦ hleft w e hwim_Icc.1) (fun e ↦ hright w e hwim_Icc.1))
      (norm_nonneg _) zero_le_one
  · by_cases hbottom : w.im = T₀
    · rw [norm_mul, ← one_mul M]
      exact mul_le_mul (hD_le_one hε w hwre_Icc) (hbot w hwre_Icc hbottom)
        (norm_nonneg _) zero_le_one
    · have hwre_Ioo : w.re ∈ Ioo σ₁ σ₂ := by
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hwre_Icc with e | e | e
        · exact (hside (Or.inl e)).elim
        · exact (hside (Or.inr e)).elim
        · exact e
      exact hRbd w hwre_Ioo (hw.elim (fun p ↦ p.2.resolve_left hbottom) (fun p ↦ (hside p.1).elim))

private lemma isBigO_conj_conj_exp_rpow {h : ℂ → ℂ} {U₁ U₂ : Set ℂ} {A B : ℝ}
    (hmaps : MapsTo (starRingEnd ℂ) U₁ U₂)
    (hO : h =O[Bornology.cobounded ℂ ⊓ 𝓟 U₂] (fun w ↦ Real.exp (B * ‖w‖ ^ A))) :
    (fun w ↦ starRingEnd ℂ (h (starRingEnd ℂ w))) =O[Bornology.cobounded ℂ ⊓ 𝓟 U₁]
      (fun w ↦ Real.exp (B * ‖w‖ ^ A)) := by
  obtain ⟨C, hC⟩ := hO.bound
  rw [eventually_inf_principal] at hC
  obtain ⟨R, _, hR⟩ := (Filter.hasBasis_cobounded_norm (E := ℂ)).eventually_iff.mp hC
  refine IsBigO.of_bound C ?_
  rw [eventually_inf_principal]
  filter_upwards [eventually_cobounded_le_norm R] with w hw hwU₁
  have h1 := hR (show R ≤ ‖starRingEnd ℂ w‖ by rwa [Complex.norm_conj]) (hmaps hwU₁)
  simpa only [Complex.norm_conj] using h1

/-- **Lower half-strip Phragmén–Lindelöf maximum principle**: symmetric counterpart of
`norm_le_of_upper_half_strip` for `{z | σ₁ < Re z < σ₂, Im z < T₀}`, deduced via Schwarz
reflection `z ↦ conj (h (conj z))`. -/
theorem norm_le_of_lower_half_strip {h : ℂ → ℂ} {σ₁ σ₂ T₀ M : ℝ} (hσ : σ₁ < σ₂)
    (hd : DiffContOnCl ℂ h {z : ℂ | σ₁ < z.re ∧ z.re < σ₂ ∧ z.im < T₀})
    (hg : ∃ A B : ℝ,
      h =O[Bornology.cobounded ℂ ⊓ 𝓟 {z : ℂ | σ₁ < z.re ∧ z.re < σ₂ ∧ z.im < T₀}]
        (fun w ↦ Real.exp (B * ‖w‖ ^ A)))
    (hleft : ∀ w : ℂ, w.re = σ₁ → w.im ≤ T₀ → ‖h w‖ ≤ M)
    (hright : ∀ w : ℂ, w.re = σ₂ → w.im ≤ T₀ → ‖h w‖ ≤ M)
    (htop : ∀ w : ℂ, w.re ∈ Set.Icc σ₁ σ₂ → w.im = T₀ → ‖h w‖ ≤ M) :
    ∀ z : ℂ, z.re ∈ Set.Icc σ₁ σ₂ → z.im ≤ T₀ → ‖h z‖ ≤ M := by
  let h' : ℂ → ℂ := fun w ↦ starRingEnd ℂ (h (starRingEnd ℂ w))
  let Uup : Set ℂ := {w : ℂ | σ₁ < w.re ∧ w.re < σ₂ ∧ -T₀ < w.im}
  let Ulo : Set ℂ := {w : ℂ | σ₁ < w.re ∧ w.re < σ₂ ∧ w.im < T₀}
  have hUlo_open : IsOpen Ulo := by
    rw [show Ulo = Ioo σ₁ σ₂ ×ℂ Iio T₀ from lowerHalfStrip_eq_reProdIm σ₁ σ₂ T₀]
    exact isOpen_Ioo.reProdIm isOpen_Iio
  have hmaps : MapsTo (starRingEnd ℂ) Uup Ulo := fun w hw ↦
    ⟨by simpa using hw.1, by simpa using hw.2.1, by simp only [conj_im]; linarith [hw.2.2]⟩
  have hd' : DiffContOnCl ℂ h' Uup :=
    ⟨fun w hw ↦ (differentiableAt_conj_conj_iff.mpr
        (hd.differentiableOn.differentiableAt (hUlo_open.mem_nhds
          (hmaps hw)))).differentiableWithinAt,
      Complex.continuous_conj.comp_continuousOn
        (hd.continuousOn.comp Complex.continuous_conj.continuousOn
          (hmaps.closure Complex.continuous_conj))⟩
  obtain ⟨A, B, hO⟩ := hg
  have hup := norm_le_of_upper_half_strip hσ hd' ⟨A, B, isBigO_conj_conj_exp_rpow hmaps hO⟩
    (fun w hre him ↦ by
      simpa only [h', Complex.norm_conj] using
        hleft (starRingEnd ℂ w) (by simpa using hre) (by simp; linarith))
    (fun w hre him ↦ by
      simpa only [h', Complex.norm_conj] using
        hright (starRingEnd ℂ w) (by simpa using hre) (by simp; linarith))
    (fun w hre him ↦ by
      simpa only [h', Complex.norm_conj] using
        htop (starRingEnd ℂ w) (by simpa using hre) (by simp [him]))
  intro z hzre hzim
  simpa only [h', Complex.norm_conj, starRingEnd_self_apply] using
    hup (starRingEnd ℂ z) (by simpa using hzre) (by simp; linarith)

/-- Polynomial growth on a vertical strip implies the exponential-of-power growth hypothesis used
in the half-strip Phragmén–Lindelöf maximum principle. -/
theorem isBigO_exp_rpow_of_strip_poly_bound {f : ℂ → ℂ} {σ₁ σ₂ T_p : ℝ}
    (hpoly : ∃ C ξ T₀ : ℝ,
      ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
        ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ ξ) :
    ∃ A B : ℝ,
      f =O[Bornology.cobounded ℂ ⊓ 𝓟 {z : ℂ | σ₁ < z.re ∧ z.re < σ₂ ∧ T_p < |z.im|}]
        (fun w ↦ Real.exp (B * ‖w‖ ^ A)) := by
  obtain ⟨C, ξ, T₀, hbd⟩ := hpoly
  let p : ℝ := max ξ 0
  refine ⟨1, p, IsBigO.of_bound (max C 0) ?_⟩
  rw [eventually_inf_principal]
  filter_upwards [eventually_cobounded_le_norm (max |σ₁| |σ₂| + max T₀ 1)] with w hw hmem
  have hwre : w.re ∈ Icc σ₁ σ₂ := ⟨hmem.1.le, hmem.2.1.le⟩
  have hwre_abs : |w.re| ≤ max |σ₁| |σ₂| := abs_le_max_abs_abs hwre.1 hwre.2
  have hwim_ge : max T₀ 1 ≤ |w.im| := by linarith [Complex.norm_le_abs_re_add_abs_im w]
  have hwim_1 : 1 ≤ |w.im| := (le_max_right T₀ 1).trans hwim_ge
  have hfw : ‖f w‖ ≤ C * |w.im| ^ ξ := by
    simpa only [Complex.re_add_im w] using hbd w.re hwre w.im ((le_max_left T₀ 1).trans hwim_ge)
  have hnorm_1 : 1 ≤ ‖w‖ := hwim_1.trans (Complex.abs_im_le_norm w)
  have hpow_le_exp : |w.im| ^ ξ ≤ Real.exp (p * ‖w‖ ^ (1 : ℝ)) := by
    have hp : 0 ≤ p := le_max_right ξ 0
    have hlog : Real.log ‖w‖ ≤ ‖w‖ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    calc |w.im| ^ ξ ≤ |w.im| ^ p := Real.rpow_le_rpow_of_exponent_le hwim_1 (le_max_left ξ 0)
      _ ≤ ‖w‖ ^ p := Real.rpow_le_rpow (by linarith) (Complex.abs_im_le_norm w) hp
      _ = Real.exp (Real.log ‖w‖ * p) := Real.rpow_def_of_pos (by linarith) p
      _ ≤ Real.exp (p * ‖w‖ ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; exact Real.exp_le_exp.mpr (by nlinarith)
  rw [Real.norm_eq_abs, Real.abs_exp]
  calc ‖f w‖ ≤ C * |w.im| ^ ξ := hfw
    _ ≤ max C 0 * |w.im| ^ ξ :=
        mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg (abs_nonneg _) _)
    _ ≤ max C 0 * Real.exp (p * ‖w‖ ^ (1 : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow_le_exp (le_max_right C 0)

private lemma abs_arg_le_abs_im_div_re {w : ℂ} (hw : 0 < w.re) :
    |Complex.arg w| ≤ |w.im| / w.re := by
  have hlt := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw))
  have harg : Complex.arg w = Real.arctan (w.im / w.re) := by
    rw [← Complex.tan_arg, Real.arctan_tan hlt.1 hlt.2]
  rw [harg]; exact Real.abs_arctan_le_abs.trans_eq (by rw [abs_div, abs_of_pos hw])

private lemma rpow_two_sided_of_bounds {x y e M : ℝ} (hy : 0 < y) (hlo : y ≤ x) (hhi : x ≤ 2 * y)
    (he : |e| ≤ M) :
    (2 : ℝ) ^ (-M) * y ^ e ≤ x ^ e ∧ x ^ e ≤ (2 : ℝ) ^ M * y ^ e := by
  have he' := abs_le.mp he
  have hM : 0 ≤ M := (abs_nonneg e).trans he
  rcases le_or_gt 0 e with h | h
  · constructor
    · calc (2 : ℝ) ^ (-M) * y ^ e
          ≤ 1 * y ^ e := mul_le_mul_of_nonneg_right
            (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))
            (Real.rpow_nonneg hy.le _)
        _ = y ^ e := one_mul _
        _ ≤ x ^ e := Real.rpow_le_rpow hy.le hlo h
    · calc x ^ e ≤ (2 * y) ^ e := Real.rpow_le_rpow (by linarith) hhi h
        _ = (2 : ℝ) ^ e * y ^ e := Real.mul_rpow zero_le_two hy.le
        _ ≤ (2 : ℝ) ^ M * y ^ e := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) he'.2) (Real.rpow_nonneg hy.le _)
  · constructor
    · calc (2 : ℝ) ^ (-M) * y ^ e
          ≤ (2 : ℝ) ^ e * y ^ e := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) he'.1) (Real.rpow_nonneg hy.le _)
        _ = (2 * y) ^ e := (Real.mul_rpow zero_le_two hy.le).symm
        _ ≤ x ^ e := Real.rpow_le_rpow_of_nonpos (by linarith) hhi h.le
    · calc x ^ e ≤ y ^ e := Real.rpow_le_rpow_of_nonpos hy hlo h.le
        _ = 1 * y ^ e := (one_mul _).symm
        _ ≤ (2 : ℝ) ^ M * y ^ e := mul_le_mul_of_nonneg_right
            (Real.one_le_rpow (by norm_num) hM) (Real.rpow_nonneg hy.le _)

private lemma exists_upper_strip_bound_of_boundary_orders {f : ℂ → ℂ} {σ₁ σ₂ T_p k₁ k₂ : ℝ}
    (hσ : σ₁ < σ₂) (hTp : 1 ≤ T_p)
    (hdiff : DifferentiableOn ℂ f {z : ℂ | σ₁ < z.re ∧ z.re < σ₂ ∧ T_p < |z.im|})
    (hcont : ContinuousOn f {z : ℂ | σ₁ ≤ z.re ∧ z.re ≤ σ₂ ∧ T_p ≤ |z.im|})
    (hgrow : ∃ A B : ℝ,
      f =O[Bornology.cobounded ℂ ⊓ 𝓟 {z : ℂ | σ₁ < z.re ∧ z.re < σ₂ ∧ T_p < |z.im|}]
        (fun w ↦ Real.exp (B * ‖w‖ ^ A)))
    (h1 : HasVerticalLineOrder f σ₁ k₁) (h2 : HasVerticalLineOrder f σ₂ k₂) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, max 1 T_p ≤ T₀ ∧
      ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ t →
        ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * t ^ (((σ₂ - σ) * k₁ + (σ - σ₁) * k₂) / (σ₂ - σ₁)) := by
  obtain ⟨C₁, hC₁, T₁', _, hbd₁⟩ := h1; obtain ⟨C₂, hC₂, T₂', _, hbd₂⟩ := h2
  let T₁ : ℝ := max (max T_p (max T₁' T₂')) (max 1 (max |σ₁| |σ₂| + 1))
  have hT₁_Tp : T_p ≤ T₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hT₁_1 : 1 ≤ T₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hT₁_T₁' : T₁' ≤ T₁ := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hT₁_T₂' : T₂' ≤ T₁ := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hT₁_σ : max |σ₁| |σ₂| + 1 ≤ T₁ := (le_max_right _ _).trans (le_max_right _ _)
  let s_slope : ℝ := (k₂ - k₁) / (σ₂ - σ₁)
  let ℓ : ℝ → ℝ := fun σ ↦ ((σ₂ - σ) * k₁ + (σ - σ₁) * k₂) / (σ₂ - σ₁)
  have hℓ_eq : ∀ σ : ℝ, ℓ σ = k₁ + s_slope * (σ - σ₁) := fun σ ↦ by
    dsimp [ℓ, s_slope]; field_simp [show σ₂ - σ₁ ≠ 0 by linarith]; ring
  let L : ℂ → ℂ := fun z ↦ (k₁ : ℂ) + (s_slope : ℂ) * (z - (σ₁ : ℂ))
  have hL_re : ∀ z : ℂ, (L z).re = ℓ z.re := fun z ↦ by rw [hℓ_eq]; simp [L]
  have hL_im : ∀ z : ℂ, (L z).im = s_slope * z.im := fun z ↦ by simp [L]
  let g : ℂ → ℂ := fun z ↦ (-Complex.I * z) ^ (-L z)
  let Kexp : ℝ := max |k₁| |k₂|
  have hKexp : 0 ≤ Kexp := (abs_nonneg k₁).trans (le_max_left _ _)
  let E₀ : ℝ := max |σ₁| |σ₂| * |s_slope|
  have hℓ_abs : ∀ σ ∈ Icc σ₁ σ₂, |ℓ σ| ≤ Kexp := fun σ hσm ↦ by
    have hden : 0 < σ₂ - σ₁ := sub_pos.mpr hσ
    have h1' : 0 ≤ (σ₂ - σ) / (σ₂ - σ₁) := div_nonneg (by linarith [hσm.2]) hden.le
    have h2' : 0 ≤ (σ - σ₁) / (σ₂ - σ₁) := div_nonneg (by linarith [hσm.1]) hden.le
    have hsum : (σ₂ - σ) / (σ₂ - σ₁) + (σ - σ₁) / (σ₂ - σ₁) = 1 := by
      field_simp [hden.ne']; ring
    rw [show ℓ σ = ((σ₂ - σ) / (σ₂ - σ₁)) * k₁ + ((σ - σ₁) / (σ₂ - σ₁)) * k₂ by
      dsimp [ℓ]; field_simp [hden.ne']]
    calc |((σ₂ - σ) / (σ₂ - σ₁)) * k₁ + ((σ - σ₁) / (σ₂ - σ₁)) * k₂|
        ≤ ((σ₂ - σ) / (σ₂ - σ₁)) * |k₁| + ((σ - σ₁) / (σ₂ - σ₁)) * |k₂| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg h1', abs_of_nonneg h2'])
      _ ≤ ((σ₂ - σ) / (σ₂ - σ₁)) * Kexp + ((σ - σ₁) / (σ₂ - σ₁)) * Kexp :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1')
            (mul_le_mul_of_nonneg_left (le_max_right _ _) h2')
      _ = Kexp := by rw [← add_mul, hsum, one_mul]
  have hg_bounds : ∀ z : ℂ, z.re ∈ Icc σ₁ σ₂ → T₁ ≤ z.im →
      (2 : ℝ) ^ (-Kexp) * Real.exp (-E₀) * z.im ^ (-ℓ z.re) ≤ ‖g z‖ ∧
        ‖g z‖ ≤ (2 : ℝ) ^ Kexp * Real.exp E₀ * z.im ^ (-ℓ z.re) := fun z hzre hzim ↦ by
    have him_pos : 0 < z.im := lt_of_lt_of_le (by linarith) hzim
    let w : ℂ := -I * z
    have hw_re : w.re = z.im := by simp [w]
    have hw_im : w.im = -z.re := by simp [w]
    have hw_ne : w ≠ 0 := fun h0 ↦ by linarith [show w.re = 0 by simp [h0]]
    have hw_norm_lo : z.im ≤ ‖w‖ :=
      (by rw [hw_re, abs_of_pos him_pos] : z.im = |w.re|).trans_le (Complex.abs_re_le_norm w)
    have hw_norm_hi : ‖w‖ ≤ 2 * z.im := by
      have hre_abs : |z.re| ≤ max |σ₁| |σ₂| := abs_le_max_abs_abs hzre.1 hzre.2
      calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
        _ = z.im + |z.re| := by rw [hw_re, hw_im, abs_of_pos him_pos, abs_neg]
        _ ≤ 2 * z.im := by linarith
    have hnorm_g : ‖g z‖ = ‖w‖ ^ (-ℓ z.re) / Real.exp (Complex.arg w * (-(L z).im)) := by
      dsimp [g, w]; rw [Complex.norm_cpow_of_ne_zero hw_ne, neg_re, neg_im, hL_re]
    have harg_bd : |Complex.arg w * (-(L z).im)| ≤ E₀ := by
      have ha : |Complex.arg w| ≤ |z.re| / z.im := by
        have h1' := abs_arg_le_abs_im_div_re (w := w) (by linarith [hw_re])
        rwa [hw_re, hw_im, abs_neg] at h1'
      rw [abs_mul, abs_neg, hL_im, abs_mul, abs_of_pos him_pos]
      calc |Complex.arg w| * (|s_slope| * z.im)
          ≤ (|z.re| / z.im) * (|s_slope| * z.im) := mul_le_mul_of_nonneg_right ha (by positivity)
        _ = |z.re| * |s_slope| := by field_simp [him_pos.ne']
        _ ≤ E₀ := mul_le_mul_of_nonneg_right (abs_le_max_abs_abs hzre.1 hzre.2) (abs_nonneg _)
    have hexp_lo := Real.exp_le_exp.mpr (abs_le.mp harg_bd).1
    have hexp_hi := Real.exp_le_exp.mpr (abs_le.mp harg_bd).2
    have hpow := rpow_two_sided_of_bounds (e := -ℓ z.re) (M := Kexp)
      him_pos hw_norm_lo hw_norm_hi (by rw [abs_neg]; exact hℓ_abs z.re hzre)
    rw [hnorm_g]; constructor
    · calc (2 : ℝ) ^ (-Kexp) * Real.exp (-E₀) * z.im ^ (-ℓ z.re)
          = ((2 : ℝ) ^ (-Kexp) * z.im ^ (-ℓ z.re)) / Real.exp E₀ := by
            rw [Real.exp_neg, div_eq_mul_inv]; ring
        _ ≤ ‖w‖ ^ (-ℓ z.re) / Real.exp (Complex.arg w * (-(L z).im)) :=
            div_le_div₀ (Real.rpow_nonneg (norm_nonneg w) _) hpow.1 (Real.exp_pos _) hexp_hi
    · calc ‖w‖ ^ (-ℓ z.re) / Real.exp (Complex.arg w * (-(L z).im))
          ≤ ((2 : ℝ) ^ Kexp * z.im ^ (-ℓ z.re)) / Real.exp (-E₀) :=
            div_le_div₀ (by positivity) hpow.2 (Real.exp_pos _) hexp_lo
        _ = (2 : ℝ) ^ Kexp * Real.exp E₀ * z.im ^ (-ℓ z.re) := by
            rw [Real.exp_neg, div_inv_eq_mul]; ring
  let h : ℂ → ℂ := fun z ↦ f z * g z
  let U₁ : Set ℂ := {z : ℂ | σ₁ < z.re ∧ z.re < σ₂ ∧ T₁ < z.im}
  have hcl_U₁ : closure U₁ ⊆ {z : ℂ | σ₁ ≤ z.re ∧ z.re ≤ σ₂ ∧ T₁ ≤ z.im} := by
    rw [show U₁ = Ioo σ₁ σ₂ ×ℂ Ioi T₁ from upperHalfStrip_eq_reProdIm σ₁ σ₂ T₁,
      closure_reProdIm, closure_Ioo hσ.ne, closure_Ioi]
    intro z hz; exact ⟨hz.1.1, hz.1.2, hz.2⟩
  have hg_diff_pos : DifferentiableOn ℂ g {z : ℂ | 0 < z.im} :=
    DifferentiableOn.cpow (differentiable_id.const_mul (-I)).differentiableOn
      (((differentiable_id.sub_const _).const_mul _).const_add _).neg.differentiableOn
      fun _ hz ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hz))
  have hd_h : DiffContOnCl ℂ h U₁ :=
    ⟨(hdiff.mono fun z (hz : z ∈ U₁) ↦
        ⟨hz.1, hz.2.1, lt_of_le_of_lt hT₁_Tp (hz.2.2.trans_le (le_abs_self _))⟩).mul
      (hg_diff_pos.mono fun z (hz : z ∈ U₁) ↦ lt_of_lt_of_le (by linarith) hz.2.2.le),
     (hcont.mono fun z hz ↦ let hz' := hcl_U₁ hz
        ⟨hz'.1, hz'.2.1, hT₁_Tp.trans (hz'.2.2.trans (le_abs_self _))⟩).mul
      (hg_diff_pos.continuousOn.mono fun z hz ↦ lt_of_lt_of_le (by linarith) (hcl_U₁ hz).2.2)⟩
  have hg_O : ∃ A' B' : ℝ,
      h =O[Bornology.cobounded ℂ ⊓ 𝓟 U₁] (fun w ↦ Real.exp (B' * ‖w‖ ^ A')) := by
    obtain ⟨A, B, hO⟩ := hgrow; obtain ⟨C₀, hC₀, hC₀ev⟩ := hO.exists_pos
    let A' : ℝ := max (max A 1) 0; let B' : ℝ := |B| + Kexp
    refine ⟨A', B', IsBigO.of_bound (C₀ * ((2 : ℝ) ^ Kexp * Real.exp E₀)) ?_⟩
    rw [isBigOWith_iff, eventually_inf_principal] at hC₀ev; rw [eventually_inf_principal]
    filter_upwards [hC₀ev, eventually_cobounded_le_norm 1] with w hfw hw1 hwU₁
    have hf_bd : ‖f w‖ ≤ C₀ * Real.exp (B * ‖w‖ ^ A) := by
      simpa only [Real.norm_eq_abs, Real.abs_exp] using
        hfw ⟨hwU₁.1, hwU₁.2.1, lt_of_le_of_lt hT₁_Tp (hwU₁.2.2.trans_le (le_abs_self w.im))⟩
    have hpow_g : w.im ^ (-ℓ w.re) ≤ Real.exp (Kexp * ‖w‖ ^ A') := by
      have hℓ_le : -ℓ w.re ≤ Kexp := by
        linarith [(abs_le.mp (hℓ_abs w.re ⟨hwU₁.1.le, hwU₁.2.1.le⟩)).1]
      have hlog : Real.log ‖w‖ ≤ ‖w‖ :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have hw1A' : ‖w‖ ≤ ‖w‖ ^ A' := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hw1 ((le_max_right A 1).trans (le_max_left _ _))
      calc w.im ^ (-ℓ w.re) ≤ w.im ^ Kexp :=
            Real.rpow_le_rpow_of_exponent_le (hT₁_1.trans hwU₁.2.2.le) hℓ_le
        _ ≤ ‖w‖ ^ Kexp := Real.rpow_le_rpow (by linarith [hT₁_1, hwU₁.2.2])
            ((le_abs_self w.im).trans (Complex.abs_im_le_norm w)) hKexp
        _ = Real.exp (Real.log ‖w‖ * Kexp) := Real.rpow_def_of_pos (by linarith) Kexp
        _ ≤ Real.exp (Kexp * ‖w‖ ^ A') := Real.exp_le_exp.mpr (by nlinarith)
    have hf_exp : Real.exp (B * ‖w‖ ^ A) ≤ Real.exp (|B| * ‖w‖ ^ A') :=
      Real.exp_le_exp.mpr (mul_le_mul (le_abs_self B)
        (Real.rpow_le_rpow_of_exponent_le hw1 ((le_max_left A 1).trans (le_max_left _ _)))
        (Real.rpow_nonneg (norm_nonneg w) _) (abs_nonneg B))
    rw [norm_mul, Real.norm_eq_abs, Real.abs_exp]
    calc ‖f w‖ * ‖g w‖
        ≤ (C₀ * Real.exp (|B| * ‖w‖ ^ A')) *
            ((2 : ℝ) ^ Kexp * Real.exp E₀ * Real.exp (Kexp * ‖w‖ ^ A')) :=
          mul_le_mul (hf_bd.trans (mul_le_mul_of_nonneg_left hf_exp hC₀.le))
            ((hg_bounds w ⟨hwU₁.1.le, hwU₁.2.1.le⟩ hwU₁.2.2.le).2.trans
              (mul_le_mul_of_nonneg_left hpow_g (by positivity)))
            (norm_nonneg _) (by positivity)
      _ = C₀ * ((2 : ℝ) ^ Kexp * Real.exp E₀) * Real.exp (B' * ‖w‖ ^ A') := by
          dsimp [B']; rw [add_mul, Real.exp_add]; ring
  have hbot_cont : ContinuousOn (fun x : ℝ ↦ h ((x : ℂ) + (T₁ : ℂ) * I)) (Icc σ₁ σ₂) := by
    refine hd_h.continuousOn.comp (continuous_ofReal.add continuous_const).continuousOn fun x hx ↦
      ?_
    rw [show U₁ = Ioo σ₁ σ₂ ×ℂ Ioi T₁ from upperHalfStrip_eq_reProdIm σ₁ σ₂ T₁,
      closure_reProdIm, closure_Ioo hσ.ne, closure_Ioi]
    exact ⟨by simpa using hx, by simp⟩
  obtain ⟨Mbot, hMbot⟩ := isCompact_Icc.exists_bound_of_continuousOn hbot_cont
  let Kconst : ℝ := (2 : ℝ) ^ Kexp * Real.exp E₀
  let M : ℝ := max (max (C₁ * Kconst) (C₂ * Kconst)) (max Mbot 1)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one ((le_max_right Mbot 1).trans (le_max_right _ _))
  have hside_M : ∀ {σ₀ k₀ C₀ T₀' : ℝ}, σ₀ ∈ Icc σ₁ σ₂ → ℓ σ₀ = k₀ → 0 < C₀ → T₀' ≤ T₁ →
      C₀ * Kconst ≤ M → (∀ t : ℝ, T₀' ≤ |t| → ‖f ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤ C₀ * |t| ^ k₀) →
      ∀ w : ℂ, w.re = σ₀ → T₁ ≤ w.im → ‖h w‖ ≤ M :=
    fun {σ₀ k₀ C₀ T₀'} hσ₀ hℓ₀ hC₀ hT₀' hCM hbd w hre him ↦ by
      have him_pos : 0 < w.im := lt_of_lt_of_le (by linarith) him
      have hweq : w = (σ₀ : ℂ) + (w.im : ℂ) * I := by apply Complex.ext <;> simp [hre]
      have hfw : ‖f w‖ ≤ C₀ * w.im ^ k₀ := by
        have h' := hbd w.im (by rw [abs_of_pos him_pos]; exact hT₀'.trans him)
        rwa [← hweq, abs_of_pos him_pos] at h'
      have hgw : ‖g w‖ ≤ Kconst * w.im ^ (-k₀) := by
        simpa only [hre, hℓ₀] using (hg_bounds w (hre ▸ hσ₀) him).2
      rw [show h w = f w * g w from rfl, norm_mul]
      calc ‖f w‖ * ‖g w‖ ≤ (C₀ * w.im ^ k₀) * (Kconst * w.im ^ (-k₀)) :=
            mul_le_mul hfw hgw (norm_nonneg _) (by positivity)
        _ = C₀ * Kconst * (w.im ^ k₀ * w.im ^ (-k₀)) := by ring
        _ = C₀ * Kconst := by rw [← Real.rpow_add him_pos, add_neg_cancel, Real.rpow_zero, mul_one]
        _ ≤ M := hCM
  have hPL := norm_le_of_upper_half_strip hσ hd_h hg_O
    (hside_M (left_mem_Icc.mpr hσ.le) (by rw [hℓ_eq]; ring) hC₁ hT₁_T₁'
      ((le_max_left _ _).trans (le_max_left _ _)) hbd₁)
    (hside_M (right_mem_Icc.mpr hσ.le)
      (by rw [hℓ_eq]; dsimp [s_slope]; field_simp [show σ₂ - σ₁ ≠ 0 by linarith]; ring)
      hC₂ hT₁_T₂' ((le_max_right _ _).trans (le_max_left _ _)) hbd₂)
    (fun w hre him ↦ by
      rw [show w = (w.re : ℂ) + (T₁ : ℂ) * I by apply Complex.ext <;> simp [him]]
      exact (hMbot w.re hre).trans ((le_max_left Mbot 1).trans (le_max_right _ _)))
  refine ⟨M * Kconst, mul_pos hM_pos (by positivity), T₁, max_le hT₁_1 hT₁_Tp, fun σ hσm t ht ↦ ?_⟩
  have htpos : 0 < t := lt_of_lt_of_le (by linarith) ht
  let z : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hzre : z.re = σ := by simp [z]
  have hzim : z.im = t := by simp [z]
  have hPLz : ‖f z‖ * ‖g z‖ ≤ M := by
    simpa only [h, norm_mul] using hPL z (hzre ▸ hσm) (hzim ▸ ht)
  have hgz_lo := (hg_bounds z (hzre ▸ hσm) (hzim ▸ ht)).1; rw [hzre, hzim] at hgz_lo
  refine ((le_div_iff₀ (by positivity)).mpr
    ((mul_le_mul_of_nonneg_left hgz_lo (norm_nonneg _)).trans hPLz)).trans_eq ?_
  rw [Real.rpow_neg zero_le_two, Real.exp_neg, Real.rpow_neg htpos.le]
  dsimp [Kconst, ℓ]; field_simp

/-- **Sharp vertical-strip interpolation theorem**: if `f` is holomorphic on the open vertical
strip `{z | σ₁ < Re z < σ₂, T_p < |Im z|}`, continuous on its closure, has exponential-of-power
growth on the strip, and has vertical-line orders `k₁` at `σ₁` and `k₂` at `σ₂`, then `f` obeys
the sharp linearly interpolated uniform bound throughout the closed strip `[σ₁, σ₂]`. -/
theorem exists_uniform_strip_bound_of_boundary_orders {f : ℂ → ℂ} {σ₁ σ₂ T_p k₁ k₂ : ℝ}
    (hσ : σ₁ < σ₂) (hTp : 1 ≤ T_p)
    (hdiff : DifferentiableOn ℂ f {z : ℂ | σ₁ < z.re ∧ z.re < σ₂ ∧ T_p < |z.im|})
    (hcont : ContinuousOn f {z : ℂ | σ₁ ≤ z.re ∧ z.re ≤ σ₂ ∧ T_p ≤ |z.im|})
    (hgrow : ∃ A B : ℝ,
      f =O[Bornology.cobounded ℂ ⊓ 𝓟 {z : ℂ | σ₁ < z.re ∧ z.re < σ₂ ∧ T_p < |z.im|}]
        (fun w ↦ Real.exp (B * ‖w‖ ^ A)))
    (h1 : HasVerticalLineOrder f σ₁ k₁) (h2 : HasVerticalLineOrder f σ₂ k₂) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, max 1 T_p ≤ T₀ ∧
      ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
        ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * |t| ^ (((σ₂ - σ) * k₁ + (σ - σ₁) * k₂) / (σ₂ - σ₁)) := by
  obtain ⟨Cup, hCup, Tup, hTup, hbd_up⟩ :=
    exists_upper_strip_bound_of_boundary_orders hσ hTp hdiff hcont hgrow h1 h2
  let fc : ℂ → ℂ := fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z))
  let U : Set ℂ := {z : ℂ | σ₁ < z.re ∧ z.re < σ₂ ∧ T_p < |z.im|}
  let V : Set ℂ := {z : ℂ | σ₁ ≤ z.re ∧ z.re ≤ σ₂ ∧ T_p ≤ |z.im|}
  have hU_open : IsOpen U := by
    rw [show U = (Ioo σ₁ σ₂ ×ℂ Ioi T_p) ∪ (Ioo σ₁ σ₂ ×ℂ Iio (-T_p)) by
      ext z; simp only [U, mem_ofPred_eq, mem_union, mem_reProdIm, mem_Ioo, mem_Ioi, mem_Iio,
        lt_abs, lt_neg]; tauto]
    exact (isOpen_Ioo.reProdIm isOpen_Ioi).union (isOpen_Ioo.reProdIm isOpen_Iio)
  have hmapsU : MapsTo (starRingEnd ℂ) U U := fun z hz ↦ by simpa [U] using hz
  have hmapsV : MapsTo (starRingEnd ℂ) V V := fun z hz ↦ by simpa [V] using hz
  obtain ⟨A, B, hO⟩ := hgrow
  have hconj_ord : ∀ {σ k : ℝ}, HasVerticalLineOrder f σ k → HasVerticalLineOrder fc σ k :=
    fun {σ k} ⟨C, hC, T₀, hT₀, hbd⟩ ↦ ⟨C, hC, T₀, hT₀, fun t ht ↦ by
      dsimp [fc]
      rw [Complex.norm_conj,
        show starRingEnd ℂ ((σ : ℂ) + (t : ℂ) * I) = (σ : ℂ) + ((-t : ℝ) : ℂ) * I by simp]
      simpa only [abs_neg] using hbd (-t) (by simpa only [abs_neg] using ht)⟩
  obtain ⟨Cdn, hCdn, Tdn, hTdn, hbd_dn⟩ :=
    exists_upper_strip_bound_of_boundary_orders hσ hTp
      (fun z hz ↦ (differentiableAt_conj_conj_iff.mpr
        (hdiff.differentiableAt (hU_open.mem_nhds (hmapsU hz)))).differentiableWithinAt)
      (Complex.continuous_conj.comp_continuousOn
        (hcont.comp Complex.continuous_conj.continuousOn hmapsV))
      ⟨A, B, isBigO_conj_conj_exp_rpow hmapsU hO⟩ (hconj_ord h1) (hconj_ord h2)
  refine ⟨max Cup Cdn, lt_of_lt_of_le hCup (le_max_left _ _), max Tup Tdn,
    le_max_of_le_left hTup, fun σ hσm t ht ↦ ?_⟩
  rcases le_total 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0] at ht ⊢
    exact (hbd_up σ hσm t ((le_max_left _ _).trans ht)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht0 _))
  · rw [abs_of_nonpos ht0] at ht ⊢
    have h1' := hbd_dn σ hσm (-t) ((le_max_right _ _).trans ht)
    dsimp [fc] at h1'
    rw [Complex.norm_conj,
      show starRingEnd ℂ ((σ : ℂ) + ((-t : ℝ) : ℂ) * I) = (σ : ℂ) + (t : ℂ) * I by simp] at h1'
    exact h1'.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by linarith) _))

/-! ### Section 4: Lindelöf convexity, continuity, uniform strip bounds, and boundary vanishing -/

section StripConvexity

variable {a : ℝ} {f : ℂ → ℂ}

private lemma hasVerticalLineOrder_of_strip_poly
    (hpoly : ∀ σ₁ σ₂ : ℝ, a < σ₁ → σ₁ < σ₂ →
      ∃ C : ℝ, 0 < C ∧ ∃ ξ : ℝ, 0 ≤ ξ ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
        ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
          ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ ξ)
    {σ : ℝ} (hσ : a < σ) : ∃ ξ ≥ 0, HasVerticalLineOrder f σ ξ := by
  obtain ⟨C, hC, ξ, hξ, T₀, hT₀, hbd⟩ := hpoly σ (σ + 1) hσ (lt_add_one σ)
  exact ⟨ξ, hξ, C, hC, T₀, hT₀, fun t ht ↦ hbd σ ⟨le_rfl, (lt_add_one σ).le⟩ t ht⟩

private lemma lindelofMu_convex_comb_of_lt {T_p : ℝ} (hTp : 1 ≤ T_p)
    (hdiff_f : DifferentiableOn ℂ f {z : ℂ | a < z.re ∧ T_p < |z.im|})
    (hpoly : ∀ σ₁ σ₂ : ℝ, a < σ₁ → σ₁ < σ₂ →
      ∃ C : ℝ, 0 < C ∧ ∃ ξ : ℝ, 0 ≤ ξ ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
        ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
          ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ ξ)
    {x y p q : ℝ} (hx : a < x) (hxy : x < y) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    lindelofMu f (p * x + q * y) ≤ p * lindelofMu f x + q * lindelofMu f y := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hx_ord :=
    hasVerticalLineOrder_lindelofMu_add hε (hasVerticalLineOrder_of_strip_poly hpoly hx)
  have hy_ord :=
    hasVerticalLineOrder_lindelofMu_add hε (hasVerticalLineOrder_of_strip_poly hpoly (hx.trans hxy))
  obtain ⟨Cp, _, ξp, _, Tp0, _, hbdp⟩ := hpoly x y hx hxy
  obtain ⟨C, hC, T₀, hT₀, hstrip⟩ := exists_uniform_strip_bound_of_boundary_orders
    (T_p := T_p + 1) hxy (by linarith)
    (hdiff_f.mono fun z hz ↦ ⟨hx.trans hz.1, by linarith [hz.2.2]⟩)
    (hdiff_f.continuousOn.mono fun z hz ↦ ⟨lt_of_lt_of_le hx hz.1, by linarith [hz.2.2]⟩)
    (isBigO_exp_rpow_of_strip_poly_bound (T_p := T_p + 1) ⟨Cp, ξp, Tp0, hbdp⟩) hx_ord hy_ord
  let σ : ℝ := p * x + q * y
  have h1 : σ - x = q * (y - x) := by dsimp [σ]; linear_combination x * hpq
  have h2 : y - σ = p * (y - x) := by dsimp [σ]; linear_combination -y * hpq
  have hexp_eq : ((y - σ) * (lindelofMu f x + ε) + (σ - x) * (lindelofMu f y + ε)) / (y - x) =
      p * lindelofMu f x + q * lindelofMu f y + ε := by
    rw [h1, h2]; field_simp [(sub_pos.mpr hxy).ne']; linear_combination ε * hpq
  exact lindelofMu_le_of_hasVerticalLineOrder
    (add_nonneg (add_nonneg (mul_nonneg hp (lindelofMu_nonneg f x))
      (mul_nonneg hq (lindelofMu_nonneg f y))) hε.le)
    ⟨C, hC, T₀, (le_max_left 1 (T_p + 1)).trans hT₀, fun t ht ↦ by
      simpa only [hexp_eq] using hstrip σ ⟨by nlinarith, by nlinarith⟩ t ht⟩

variable (hdiff : ∃ T_p : ℝ, 1 ≤ T_p ∧ DifferentiableOn ℂ f {z : ℂ | a < z.re ∧ T_p < |z.im|})
variable (hpoly : ∀ σ₁ σ₂ : ℝ, a < σ₁ → σ₁ < σ₂ →
  ∃ C : ℝ, 0 < C ∧ ∃ ξ : ℝ, 0 ≤ ξ ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
    ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
      ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ ξ)
include hdiff hpoly

/-- **Lindelöf convexity theorem**: if `f` is holomorphic on `{z | a < Re z, T_p < |Im z|}` and
has polynomial growth on every closed vertical strip `[σ₁, σ₂] ⊂ (a, ∞)`, then `lindelofMu f` is
convex on `(a, ∞)`. -/
theorem convexOn_lindelofMu : ConvexOn ℝ (Set.Ioi a) (lindelofMu f) := by
  obtain ⟨T_p, hTp, hdiff_f⟩ := hdiff
  refine ⟨convex_Ioi a, fun x hx y hy p q hp hq hpq ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact lindelofMu_convex_comb_of_lt hTp hdiff_f hpoly hx hxy hp hq hpq
  · rw [show p * x + q * x = x by linear_combination hpq * x,
      show p * lindelofMu f x + q * lindelofMu f x = lindelofMu f x by
        linear_combination hpq * lindelofMu f x]
  · rw [add_comm (p * x) (q * y), add_comm (p * lindelofMu f x) (q * lindelofMu f y)]
    exact lindelofMu_convex_comb_of_lt hTp hdiff_f hpoly hy hyx hq hp (by linarith)

/-- Explicit convex-combination inequality for `lindelofMu` on `(a, ∞)`. -/
theorem lindelofMu_convex_le {σ₁ σ₂ t : ℝ} (hσ₁ : a < σ₁) (hσ : σ₁ < σ₂)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    lindelofMu f (t * σ₂ + (1 - t) * σ₁) ≤
      t * lindelofMu f σ₂ + (1 - t) * lindelofMu f σ₁ := by
  simpa only [smul_eq_mul] using
    (convexOn_lindelofMu hdiff hpoly).2 (hσ₁.trans hσ) hσ₁ ht.1 (sub_nonneg.mpr ht.2)
      (add_sub_cancel t 1)

/-- Continuity of `lindelofMu f` on `(a, ∞)` under strip holomorphy and polynomial strip growth. -/
theorem continuousOn_lindelofMu : ContinuousOn (lindelofMu f) (Set.Ioi a) :=
  (convexOn_lindelofMu hdiff hpoly).continuousOn isOpen_Ioi

/-- **Uniform vertical-strip bound with exponent `μ_f(σ) + ε`**: on any compact strip
`[σ₁, σ₂] ⊂ (a, ∞)` and for every `ε > 0`, there exist uniform constants `C > 0` and `T₀ ≥ 1`
such that `‖f (σ + t * I)‖ ≤ C * |t| ^ (lindelofMu f σ + ε)` for all `σ ∈ [σ₁, σ₂]` and
`T₀ ≤ |t|`. -/
theorem exists_uniform_strip_bound_lindelofMu {σ₁ σ₂ ε : ℝ} (hσ₁ : a < σ₁) (hσ : σ₁ ≤ σ₂)
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
        ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ (lindelofMu f σ + ε) := by
  rcases eq_or_lt_of_le hσ with rfl | hσlt
  · obtain ⟨C, hC, T₀, hT₀, hbd⟩ :=
      hasVerticalLineOrder_lindelofMu_add hε (hasVerticalLineOrder_of_strip_poly hpoly hσ₁)
    exact ⟨C, hC, T₀, hT₀, fun σ hσm t ht ↦ le_antisymm hσm.2 hσm.1 ▸ hbd t ht⟩
  · obtain ⟨T_p, hTp, hdiff_f⟩ := hdiff
    have hcont_mu : ContinuousOn (lindelofMu f) (Icc σ₁ σ₂) :=
      (continuousOn_lindelofMu ⟨T_p, hTp, hdiff_f⟩ hpoly).mono fun x hx ↦ lt_of_lt_of_le hσ₁ hx.1
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff_le.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hcont_mu) (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_gt ((σ₂ - σ₁) / δ)
    have hNpos : 0 < N := Nat.cast_pos.mp ((div_pos (sub_pos.mpr hσlt) hδ).trans hN)
    have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
    let step : ℝ := (σ₂ - σ₁) / (N : ℝ)
    have hstep_pos : 0 < step := div_pos (sub_pos.mpr hσlt) hN_real
    have hstep_le : step ≤ δ := by
      dsimp [step]; rw [div_le_iff₀ hN_real]; linarith [(div_lt_iff₀ hδ).mp hN]
    let x : ℕ → ℝ := fun i ↦ σ₁ + (i : ℝ) * step
    have hx_mem : ∀ i : ℕ, i ≤ N → x i ∈ Icc σ₁ σ₂ := fun i hi ↦ by
      dsimp [x, step]
      refine ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) i, hstep_pos], ?_⟩
      have h1 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hi) hstep_pos.le
      rw [mul_div_cancel₀ _ hN_real.ne'] at h1; linarith
    have hsub_bd : ∀ i : Fin N,
        ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
          ∀ σ ∈ Icc (x i.val) (x (i.val + 1)), ∀ t : ℝ, T₀ ≤ |t| →
            ‖f ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * |t| ^ (lindelofMu f σ + ε) := fun i ↦ by
      have hi1 : i.val ≤ N := i.isLt.le; have hi2 : i.val + 1 ≤ N := i.isLt
      have hxi : a < x i.val := lt_of_lt_of_le hσ₁ (hx_mem i.val hi1).1
      have hxip : a < x (i.val + 1) := lt_of_lt_of_le hσ₁ (hx_mem (i.val + 1) hi2).1
      have hstep_eq : x (i.val + 1) - x i.val = step := by dsimp [x]; push_cast; ring
      have hxlt : x i.val < x (i.val + 1) := by linarith
      obtain ⟨Cp, _, ξp, _, Tp0, _, hbdp⟩ := hpoly (x i.val) (x (i.val + 1)) hxi hxlt
      obtain ⟨Ci, hCi, Ti, hTi, hstrip⟩ := exists_uniform_strip_bound_of_boundary_orders
        (T_p := T_p + 1) hxlt (by linarith)
        (hdiff_f.mono fun z hz ↦ ⟨hxi.trans hz.1, by linarith [hz.2.2]⟩)
        (hdiff_f.continuousOn.mono fun z hz ↦ ⟨lt_of_lt_of_le hxi hz.1, by linarith [hz.2.2]⟩)
        (isBigO_exp_rpow_of_strip_poly_bound (T_p := T_p + 1) ⟨Cp, ξp, Tp0, hbdp⟩)
        (hasVerticalLineOrder_lindelofMu_add (half_pos hε)
          (hasVerticalLineOrder_of_strip_poly hpoly hxi))
        (hasVerticalLineOrder_lindelofMu_add (half_pos hε)
          (hasVerticalLineOrder_of_strip_poly hpoly hxip))
      refine ⟨Ci, hCi, Ti, (le_max_left 1 (T_p + 1)).trans hTi, fun σ hσm t ht ↦ ?_⟩
      have hσ_Icc : σ ∈ Icc σ₁ σ₂ :=
        ⟨(hx_mem i.val hi1).1.trans hσm.1, hσm.2.trans (hx_mem (i.val + 1) hi2).2⟩
      have hmu1 : lindelofMu f (x i.val) ≤ lindelofMu f σ + ε / 2 := by
        have h1 := hδ_uc (x i.val) (hx_mem i.val hi1) σ hσ_Icc
          (by rw [Real.dist_eq, abs_of_nonpos (by linarith [hσm.1])]; linarith [hσm.2])
        rw [Real.dist_eq] at h1; linarith [(abs_le.mp h1).2]
      have hmu2 : lindelofMu f (x (i.val + 1)) ≤ lindelofMu f σ + ε / 2 := by
        have h1 := hδ_uc (x (i.val + 1)) (hx_mem (i.val + 1) hi2) σ hσ_Icc
          (by rw [Real.dist_eq, abs_of_nonneg (by linarith [hσm.2])]; linarith [hσm.1])
        rw [Real.dist_eq] at h1; linarith [(abs_le.mp h1).2]
      have hexp_le :
          ((x (i.val + 1) - σ) * (lindelofMu f (x i.val) + ε / 2) +
            (σ - x i.val) * (lindelofMu f (x (i.val + 1)) + ε / 2)) / (x (i.val + 1) - x i.val) ≤
          lindelofMu f σ + ε := by
        rw [div_le_iff₀ (sub_pos.mpr hxlt)]; nlinarith [hσm.1, hσm.2, hmu1, hmu2]
      exact (hstrip σ hσm t ht).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (((le_max_left 1 (T_p + 1)).trans hTi).trans ht) hexp_le)
        hCi.le)
    choose Cs hCs Ts hTs hbds using hsub_bd
    have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩
    refine ⟨Finset.univ.sup' hne Cs,
      lt_of_lt_of_le (hCs ⟨0, hNpos⟩) (Finset.le_sup' Cs (Finset.mem_univ _)),
      Finset.univ.sup' hne Ts, (hTs ⟨0, hNpos⟩).trans (Finset.le_sup' Ts (Finset.mem_univ _)),
      fun σ hσm t ht ↦ ?_⟩
    let k : ℕ := min (N - 1) ⌊(σ - σ₁) / step⌋₊
    let i : Fin N := ⟨k, lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hNpos zero_lt_one)⟩
    have hσ_sub : σ ∈ Icc (x i.val) (x (i.val + 1)) := by
      have hq0 : 0 ≤ (σ - σ₁) / step := div_nonneg (sub_nonneg.mpr hσm.1) hstep_pos.le
      constructor
      · have h1 : (k : ℝ) * step ≤ σ - σ₁ := (le_div_iff₀ hstep_pos).mp
          ((Nat.cast_le.mpr (min_le_right (N - 1) ⌊(σ - σ₁) / step⌋₊)).trans (Nat.floor_le hq0))
        dsimp [x, i]; linarith
      · rcases le_or_gt (N - 1) ⌊(σ - σ₁) / step⌋₊ with hge | hlt
        · have hk1 : k + 1 = N := by have := min_eq_left hge; omega
          have hxN : x (k + 1) = σ₂ := by
            rw [hk1]; dsimp [x, step]; rw [mul_div_cancel₀ _ hN_real.ne']; ring
          dsimp [i]; rw [hxN]; exact hσm.2
        · have h1 := (div_lt_iff₀ hstep_pos).mp
            (show (σ - σ₁) / step < (k : ℝ) + 1 by
              dsimp [k]; rw [min_eq_right hlt.le]; exact Nat.lt_floor_add_one _)
          dsimp [x, i]; push_cast; linarith
    exact (hbds i σ hσ_sub t ((Finset.le_sup' Ts (Finset.mem_univ i)).trans ht)).trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' Cs (Finset.mem_univ i))
        (Real.rpow_nonneg (abs_nonneg t) _))

end StripConvexity

/-- If `lindelofMu f` is continuous on `(a, ∞)` and vanishes for all `σ > b` (with `a < b`),
then it vanishes for all `σ ≥ b`, including at the boundary `σ = b`. -/
theorem lindelofMu_eq_zero_of_ge_of_forall_gt {f : ℂ → ℂ} {a b : ℝ}
    (hcont : ContinuousOn (lindelofMu f) (Set.Ioi a)) (hab : a < b)
    (hgt : ∀ σ : ℝ, b < σ → lindelofMu f σ = 0) :
    ∀ σ : ℝ, b ≤ σ → lindelofMu f σ = 0 := by
  intro σ hσ
  rcases eq_or_lt_of_le hσ with rfl | hlt
  · have hca : ContinuousAt (lindelofMu f) b := hcont.continuousAt (Ioi_mem_nhds hab)
    let u : ℕ → ℝ := fun n ↦ b + 1 / ((n : ℝ) + 1)
    have hu : Tendsto u atTop (𝓝 b) := by
      simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h2 : Tendsto (fun n : ℕ ↦ lindelofMu f (u n)) atTop (𝓝 (0 : ℝ)) := by
      rw [show (fun n : ℕ ↦ lindelofMu f (u n)) = fun _ ↦ (0 : ℝ) from
        funext fun n ↦ hgt (u n) (lt_add_of_pos_right b (by positivity))]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hca.tendsto.comp hu) h2
  · exact hgt σ hlt

/-- If `f` coincides with an `LSeries c` in the half-plane `Re s > b` above its abscissa of
absolute convergence, then `lindelofMu f σ = 0` for all `σ > b`. -/
theorem lindelofMu_eq_zero_of_LSeries {f : ℂ → ℂ} {c : ℕ → ℂ} {b : ℝ}
    (habs : LSeries.abscissaOfAbsConv c ≤ b)
    (heq : ∀ s : ℂ, b < s.re → f s = LSeries c s) :
    ∀ σ : ℝ, b < σ → lindelofMu f σ = 0 := by
  intro σ hσ
  have hlt : LSeries.abscissaOfAbsConv c < ((σ : ℂ).re : EReal) := by
    rw [Complex.ofReal_re]; exact habs.trans_lt (EReal.coe_lt_coe_iff.mpr hσ)
  have hsum : Summable (fun n : ℕ ↦ ‖LSeries.term c (σ : ℂ) n‖) :=
    (LSeriesSummable_of_abscissaOfAbsConv_lt_re hlt).norm
  refine lindelofMu_eq_zero_of_bounded
    ⟨∑' n : ℕ, ‖LSeries.term c (σ : ℂ) n‖, 1, le_rfl, fun t _ ↦ ?_⟩
  let s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hsre : s.re = σ := by simp [s]
  have hnorm_eq : ∀ n : ℕ, ‖LSeries.term c s n‖ = ‖LSeries.term c (σ : ℂ) n‖ := fun n ↦ by
    simp only [LSeries.norm_term_eq, hsre, Complex.ofReal_re]
  calc ‖f s‖ = ‖LSeries c s‖ := by rw [heq s (hsre ▸ hσ)]
    _ ≤ ∑' n : ℕ, ‖LSeries.term c s n‖ :=
        norm_tsum_le_tsum_norm (by simpa only [hnorm_eq] using hsum)
    _ = ∑' n : ℕ, ‖LSeries.term c (σ : ℂ) n‖ := tsum_congr hnorm_eq

/-- Under continuity of `lindelofMu f` on `(a, ∞)` with `a < b`, agreement with an absolutely
convergent `LSeries` for `Re s > b` implies `lindelofMu f σ = 0` for all `σ ≥ b`. -/
theorem lindelofMu_eq_zero_of_LSeries_ge {f : ℂ → ℂ} {c : ℕ → ℂ} {a b : ℝ}
    (hcont : ContinuousOn (lindelofMu f) (Set.Ioi a)) (hab : a < b)
    (habs : LSeries.abscissaOfAbsConv c ≤ b)
    (heq : ∀ s : ℂ, b < s.re → f s = LSeries c s) :
    ∀ σ : ℝ, b ≤ σ → lindelofMu f σ = 0 :=
  lindelofMu_eq_zero_of_ge_of_forall_gt hcont hab (lindelofMu_eq_zero_of_LSeries habs heq)

/-- If `f` is holomorphic on `{z | a < Re z}` away from a finite set `S` and obeys a uniform
polynomial bound in `|Im s|` for `Re s > a`, then `lindelofMu f` is convex and continuous on
`(a, ∞)` and satisfies uniform vertical-strip bounds on every compact subinterval `[σ₁, σ₂]`. -/
theorem lindelofMu_of_finite_poles {a : ℝ} {f : ℂ → ℂ} {S : Finset ℂ}
    (hdiff : DifferentiableOn ℂ f ({z : ℂ | a < z.re} \ (S : Set ℂ)))
    (hpoly : ∃ C : ℝ, 0 < C ∧ ∃ ξ : ℝ, 0 ≤ ξ ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ σ : ℝ, a < σ → ∀ t : ℝ, T₀ ≤ |t| →
        ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ ξ) :
    ConvexOn ℝ (Set.Ioi a) (lindelofMu f) ∧
    ContinuousOn (lindelofMu f) (Set.Ioi a) ∧
    ∀ σ₁ σ₂ : ℝ, a < σ₁ → σ₁ ≤ σ₂ → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
        ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
          ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ (lindelofMu f σ + ε) := by
  have hdiff' : ∃ T_p : ℝ, 1 ≤ T_p ∧ DifferentiableOn ℂ f {z : ℂ | a < z.re ∧ T_p < |z.im|} := by
    refine ⟨(∑ p ∈ S, |p.im|) + 1,
      by linarith [Finset.sum_nonneg (s := S) fun p _ ↦ abs_nonneg p.im],
      hdiff.mono fun z hz ↦ ⟨hz.1, fun hzS ↦ ?_⟩⟩
    have := Finset.single_le_sum (f := fun p : ℂ ↦ |p.im|) (fun p _ ↦ abs_nonneg p.im) hzS
    linarith [hz.2]
  have hpoly' : ∀ σ₁ σ₂ : ℝ, a < σ₁ → σ₁ < σ₂ →
      ∃ C : ℝ, 0 < C ∧ ∃ ξ : ℝ, 0 ≤ ξ ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
        ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
          ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ ξ := by
    obtain ⟨C, hC, ξ, hξ, T₀, hT₀, hbd⟩ := hpoly
    exact fun _ _ hσ₁ _ ↦ ⟨C, hC, ξ, hξ, T₀, hT₀,
      fun σ hσm t ht ↦ hbd σ (lt_of_lt_of_le hσ₁ hσm.1) t ht⟩
  exact ⟨convexOn_lindelofMu hdiff' hpoly', continuousOn_lindelofMu hdiff' hpoly',
    fun _ _ hσ₁ hσ _ hε ↦ exists_uniform_strip_bound_lindelofMu hdiff' hpoly' hσ₁ hσ hε⟩

/-! ### Section 5: Cauchy derivative preservation -/

private lemma coord_bounds_of_mem_closedBall {s z : ℂ} {r : ℝ} (hz : z ∈ closedBall s r) :
    |z.re - s.re| ≤ r ∧ |s.im| - r ≤ |z.im| ∧ |z.im| ≤ |s.im| + r := by
  rw [mem_closedBall, dist_eq_norm] at hz
  have hre : |z.re - s.re| ≤ r := by
    simpa only [sub_re] using (Complex.abs_re_le_norm (z - s)).trans hz
  have him : |z.im - s.im| ≤ r := by
    simpa only [sub_im] using (Complex.abs_im_le_norm (z - s)).trans hz
  have h1 := abs_sub_abs_le_abs_sub s.im z.im; rw [abs_sub_comm] at h1
  have h2 := abs_sub_abs_le_abs_sub z.im s.im
  exact ⟨hre, by linarith, by linarith⟩

/-- Cauchy estimates preserve `TauCeti.HasVerticalStripGrowth` for every iterated complex
derivative `iteratedDeriv k f`, provided `f` is holomorphic at sufficiently large height on each
vertical strip. -/
theorem hasVerticalStripGrowth_iteratedDeriv {f : ℂ → ℂ}
    (hf : TauCeti.HasVerticalStripGrowth f)
    (hdiff : ∀ a b : ℝ, a < b →
      ∃ T_p : ℝ, 0 ≤ T_p ∧ DifferentiableOn ℂ f {z : ℂ | a < z.re ∧ z.re < b ∧ T_p < |z.im|}) :
    ∀ k : ℕ, TauCeti.HasVerticalStripGrowth (iteratedDeriv k f) := by
  intro k; rw [TauCeti.hasVerticalStripGrowth_iff]; intro a b hab
  obtain ⟨T_p, hTp, hdiff_f⟩ := hdiff (a - 2) (b + 2) (by linarith)
  obtain ⟨C, hC, A, hA, T₁, _, hbd⟩ := hf.exists_bound (a := a - 1) (b := b + 1) (by linarith)
  refine ⟨(k.factorial : ℝ) * C * (2 : ℝ) ^ A, by positivity, A, hA,
    max (T_p + 2) (T₁ + 1), le_max_of_le_left (by linarith), fun s hs ht ↦ ?_⟩
  have hball_sub : closedBall s 1 ⊆ {z : ℂ | a - 2 < z.re ∧ z.re < b + 2 ∧ T_p < |z.im|} :=
    fun z hz ↦ by
      obtain ⟨hre, him_lo, _⟩ := coord_bounds_of_mem_closedBall hz
      exact ⟨by linarith [(abs_le.mp hre).1, hs.1], by linarith [(abs_le.mp hre).2, hs.2],
        by linarith [le_max_left (T_p + 2) (T₁ + 1)]⟩
  have hdf : DiffContOnCl ℂ f (ball s 1) :=
    ⟨hdiff_f.mono (ball_subset_closedBall.trans hball_sub),
      hdiff_f.continuousOn.mono (closure_ball_subset_closedBall.trans hball_sub)⟩
  have hsphere : ∀ z ∈ sphere s 1, ‖f z‖ ≤ C * (2 : ℝ) ^ A * (1 + |s.im|) ^ A := fun z hz ↦ by
    obtain ⟨hre, him_lo, him_hi⟩ := coord_bounds_of_mem_closedBall (sphere_subset_closedBall hz)
    have hre' := abs_le.mp hre
    calc ‖f z‖ ≤ C * (1 + |z.im|) ^ A :=
          hbd z ⟨by linarith [hs.1], by linarith [hs.2]⟩
            (by linarith [le_max_right (T_p + 2) (T₁ + 1)])
      _ ≤ C * (2 * (1 + |s.im|)) ^ A := by gcongr; linarith [abs_nonneg s.im]
      _ = C * (2 : ℝ) ^ A * (1 + |s.im|) ^ A := by
          rw [Real.mul_rpow zero_le_two (by positivity), mul_assoc]
  simpa only [one_pow, div_one, mul_assoc] using
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k zero_lt_one hdf hsphere

section DerivBounds

variable {a : ℝ} {f : ℂ → ℂ}
variable (hdiff : ∃ T_p : ℝ, 1 ≤ T_p ∧ DifferentiableOn ℂ f {z : ℂ | a < z.re ∧ T_p < |z.im|})
variable (hpoly : ∀ σ₁ σ₂ : ℝ, a < σ₁ → σ₁ < σ₂ →
  ∃ C : ℝ, 0 < C ∧ ∃ ξ : ℝ, 0 ≤ ξ ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
    ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
      ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ ξ)
include hdiff hpoly

/-- Uniform vertical-strip bound for every iterated derivative `iteratedDeriv k f` with the
Lindelöf exponent `lindelofMu f σ + ε` of `f`. -/
theorem exists_uniform_strip_bound_iteratedDeriv_lindelofMu
    (k : ℕ) {σ₁ σ₂ ε : ℝ} (hσ₁ : a < σ₁) (hσ : σ₁ ≤ σ₂) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
        ‖iteratedDeriv k f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * |t| ^ (lindelofMu f σ + ε) := by
  obtain ⟨T_p, hTp, hdiff_f⟩ := hdiff
  have hcont := continuousOn_lindelofMu ⟨T_p, hTp, hdiff_f⟩ hpoly
  let δ₀ : ℝ := (σ₁ - a) / 2; have hδ₀ : 0 < δ₀ := half_pos (sub_pos.mpr hσ₁)
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (hcont.mono fun x
      (hx : x ∈ Icc (σ₁ - δ₀) (σ₂ + δ₀)) ↦ show a < x by dsimp [δ₀] at hx; linarith [hx.1]))
    (ε / 2) (half_pos hε)
  let r : ℝ := min (min δ δ₀) 1; have hr : 0 < r := lt_min (lt_min hδ hδ₀) zero_lt_one
  have hr_δ : r ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hr_δ₀ : r ≤ δ₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hr_1 : r ≤ 1 := min_le_right _ _
  obtain ⟨C₁, hC₁, T₁, hT₁, hstrip⟩ := exists_uniform_strip_bound_lindelofMu
    ⟨T_p, hTp, hdiff_f⟩ hpoly (by dsimp [δ₀] at hr_δ₀; linarith) (by linarith : σ₁ - r ≤ σ₂ + r)
    (half_pos hε)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.mono (fun x hx ↦ lt_of_lt_of_le hσ₁ hx.1) : ContinuousOn (lindelofMu f) (Icc σ₁ σ₂))
  let M₀ : ℝ := max M 0
  let C : ℝ := (k.factorial : ℝ) * (C₁ * (2 : ℝ) ^ (M₀ + ε)) / r ^ k
  refine ⟨C, by positivity, max (max (T_p + 2) (T₁ + 1)) 2,
    le_max_of_le_right (by norm_num), fun σ hσm t ht ↦ ?_⟩
  let s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hsre : s.re = σ := by simp [s]
  have hsim : s.im = t := by simp [s]
  have hball_sub : closedBall s r ⊆ {z : ℂ | a < z.re ∧ T_p < |z.im|} := fun z hz ↦ by
    obtain ⟨hre, him_lo, _⟩ := coord_bounds_of_mem_closedBall hz
    rw [hsre] at hre; rw [hsim] at him_lo
    exact ⟨by dsimp [δ₀] at hr_δ₀; linarith [(abs_le.mp hre).1, hσm.1],
      by linarith [le_max_left (T_p + 2) (T₁ + 1), le_max_left (max (T_p + 2) (T₁ + 1)) 2]⟩
  have hdf : DiffContOnCl ℂ f (ball s r) :=
    ⟨hdiff_f.mono (ball_subset_closedBall.trans hball_sub),
      hdiff_f.continuousOn.mono (closure_ball_subset_closedBall.trans hball_sub)⟩
  have hsphere : ∀ z ∈ sphere s r,
      ‖f z‖ ≤ (C₁ * (2 : ℝ) ^ (M₀ + ε)) * |t| ^ (lindelofMu f σ + ε) := fun z hz ↦ by
    obtain ⟨hre, him_lo, him_hi⟩ := coord_bounds_of_mem_closedBall (sphere_subset_closedBall hz)
    rw [hsre] at hre; rw [hsim] at him_lo him_hi
    have hzre_r : z.re ∈ Icc (σ₁ - r) (σ₂ + r) :=
      ⟨by linarith [(abs_le.mp hre).1, hσm.1], by linarith [(abs_le.mp hre).2, hσm.2]⟩
    have hzim_T₁ : T₁ ≤ |z.im| := by
      linarith [le_max_right (T_p + 2) (T₁ + 1), le_max_left (max (T_p + 2) (T₁ + 1)) 2]
    have hmu_le : lindelofMu f z.re ≤ lindelofMu f σ + ε / 2 := by
      have h1 := hδ_uc z.re ⟨by linarith [hzre_r.1], by linarith [hzre_r.2]⟩
        σ ⟨by linarith [hσm.1], by linarith [hσm.2]⟩ (by rw [Real.dist_eq]; exact hre.trans hr_δ)
      rw [Real.dist_eq] at h1; linarith [(abs_le.mp h1).2]
    have hmu_σ_le : lindelofMu f σ ≤ M₀ := by
      have h1 := hM σ hσm
      rw [Real.norm_eq_abs, abs_of_nonneg (lindelofMu_nonneg f σ)] at h1
      exact h1.trans (le_max_left M 0)
    have hfz := hstrip z.re hzre_r z.im hzim_T₁; rw [Complex.re_add_im z] at hfz
    calc ‖f z‖ ≤ C₁ * |z.im| ^ (lindelofMu f z.re + ε / 2) := hfz
      _ ≤ C₁ * |z.im| ^ (lindelofMu f σ + ε) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (hT₁.trans hzim_T₁) (by linarith)) hC₁.le
      _ ≤ C₁ * (2 * |t|) ^ (lindelofMu f σ + ε) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) (by linarith [(le_max_right _ _).trans ht])
            (add_nonneg (lindelofMu_nonneg f σ) hε.le)) hC₁.le
      _ = C₁ * (2 : ℝ) ^ (lindelofMu f σ + ε) * |t| ^ (lindelofMu f σ + ε) := by
          rw [Real.mul_rpow zero_le_two (abs_nonneg t), mul_assoc]
      _ ≤ C₁ * (2 : ℝ) ^ (M₀ + ε) * |t| ^ (lindelofMu f σ + ε) := by gcongr; norm_num
  exact (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr hdf hsphere).trans_eq
    (by dsimp [C]; ring)

/-- Cauchy derivative monotonicity for the Lindelöf exponent: `μ_{f^{(k)}}(σ) ≤ μ_f(σ)` for
every `k : ℕ` and `σ > a`. -/
theorem lindelofMu_iteratedDeriv_le (k : ℕ) {σ : ℝ} (hσ : a < σ) :
    lindelofMu (iteratedDeriv k f) σ ≤ lindelofMu f σ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨C, hC, T₀, hT₀, hbd⟩ :=
    exists_uniform_strip_bound_iteratedDeriv_lindelofMu hdiff hpoly k hσ le_rfl hε
  exact lindelofMu_le_of_hasVerticalLineOrder (add_nonneg (lindelofMu_nonneg f σ) hε.le)
    ⟨C, hC, T₀, hT₀, fun t ht ↦ hbd σ ⟨le_rfl, le_rfl⟩ t ht⟩

end DerivBounds

/-! ### Section 6: Concrete non-vacuity and sharpness witnesses -/

/-- Every constant function has Lindelöf exponent `0` on every vertical line. -/
@[simp]
theorem lindelofMu_const (c : ℂ) (σ : ℝ) : lindelofMu (fun _ ↦ c) σ = 0 :=
  lindelofMu_eq_zero_of_bounded ⟨‖c‖, 1, le_rfl, fun _ _ ↦ le_rfl⟩

/-- The monomial `s ↦ s ^ n` has exact Lindelöf exponent `n` on every vertical line. -/
theorem lindelofMu_pow (n : ℕ) (σ : ℝ) : lindelofMu (fun s : ℂ ↦ s ^ n) σ = (n : ℝ) := by
  have hord : HasVerticalLineOrder (fun s : ℂ ↦ s ^ n) σ (n : ℝ) := by
    refine ⟨(2 : ℝ) ^ n, by positivity, max 1 |σ|, le_max_left _ _, fun t ht ↦ ?_⟩
    have hσt : |σ| ≤ |t| := (le_max_right 1 |σ|).trans ht
    have hnorm : ‖(σ : ℂ) + (t : ℂ) * I‖ ≤ 2 * |t| :=
      (Complex.norm_le_abs_re_add_abs_im _).trans (by simp; linarith)
    rw [norm_pow, Real.rpow_natCast, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm n
  refine le_antisymm (lindelofMu_le_of_hasVerticalLineOrder (Nat.cast_nonneg n) hord)
    (le_csInf ⟨(n : ℝ), Nat.cast_nonneg n, hord⟩ fun k hk ↦ ?_)
  by_contra hlt; push Not at hlt
  obtain ⟨C, hC, T₀, hT₀, hbd⟩ := hk.2
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (sub_pos.mpr hlt)).eventually_gt_atTop C)
  let t : ℝ := max T₀ T₁
  have ht_pos : 0 < t := lt_of_lt_of_le (by linarith) (le_max_left T₀ T₁)
  have h1 : t ^ (n : ℝ) ≤ C * t ^ k := by
    have hbd_t := hbd t (by rw [abs_of_pos ht_pos]; exact le_max_left T₀ T₁)
    rw [abs_of_pos ht_pos, norm_pow] at hbd_t
    have him : t ≤ ‖(σ : ℂ) + (t : ℂ) * I‖ := by
      simpa only [add_im, ofReal_im, mul_I_im, ofReal_re, zero_add, abs_of_pos ht_pos] using
        Complex.abs_im_le_norm ((σ : ℂ) + (t : ℂ) * I)
    calc t ^ (n : ℝ) = t ^ n := Real.rpow_natCast t n
      _ ≤ ‖(σ : ℂ) + (t : ℂ) * I‖ ^ n := pow_le_pow_left₀ ht_pos.le him n
      _ ≤ C * t ^ k := hbd_t
  have h2 : C < t ^ ((n : ℝ) - k) := hT₁ t (le_max_right T₀ T₁)
  rw [Real.rpow_sub ht_pos, lt_div_iff₀ (Real.rpow_pos_of_pos ht_pos k)] at h2; linarith

/-- The reciprocal `s ↦ (s - 1)⁻¹` has Lindelöf exponent `0` on every vertical line. -/
theorem lindelofMu_inv_sub_one (σ : ℝ) : lindelofMu (fun s : ℂ ↦ (s - 1)⁻¹) σ = 0 := by
  refine lindelofMu_eq_zero_of_bounded ⟨1, 1, le_rfl, fun t ht ↦ ?_⟩
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ (ht.trans
    (by simpa using Complex.abs_im_le_norm (((σ : ℂ) + (t : ℂ) * I) - 1)))

end Lindelof
