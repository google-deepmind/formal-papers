/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Quadratic Orlicz $N$-Functions, Legendre--Fenchel Conjugacy, and Stretched-Exponential Series

Self-contained convex-analytic and improper-integral theory for real-valued Orlicz $N$-functions,
Buldygin--Kozachenko--Zajkowski quadratic $N$-functions, Zajkowski's standardized power-quadratic
family $\varphi_p$, and stretched-exponential Gamma integrals and series summability.

## Main declarations

All public declarations live in `namespace PaperLib.Analysis.FunctionSpace`:

- **Scalar real Legendre--Fenchel conjugate**: `realConvexConjugate`, `realConvexConjugate_def`,
  `realConvexConjugate_apply`, `coe_realConvexConjugate_eq_fenchelConjugate`,
  `realConvexConjugate_eq_toReal_fenchelConjugate`, `mul_sub_le_realConvexConjugate`,
  `mul_le_add_realConvexConjugate`, `realConvexConjugate_neg`, `even_realConvexConjugate`,
  `realConvexConjugate_le_of_le`, `realConvexConjugate_scale`, `realConvexConjugate_eq_sSup_Ioi`,
  `realConvexConjugate_le_iff_forall_pos`, `realConvexConjugate_div_le_iff_forall_pos`.
- **Orlicz $N$-functions on `ℝ`**: `IsNFunction`, `isNFunction_def`, `isNFunction_iff`,
  `IsNFunction.continuous`, `IsNFunction.even`, `IsNFunction.convexOn`, `IsNFunction.map_zero`,
  `IsNFunction.strictMonoOn_Ioi`, `IsNFunction.tendsto_div_zero`, `IsNFunction.tendsto_div_atTop`,
  `IsNFunction.strictMonoOn_Ici`, `IsNFunction.eq_abs`, `IsNFunction.pos_of_ne_zero`,
  `IsNFunction.nonneg`, `IsNFunction.mono_abs`, `IsNFunction.hasDerivAt_zero`,
  `IsNFunction.bddAbove_range_mul_sub`, `IsNFunction.realConvexConjugate_div_le_iff_forall_pos`,
  `IsNFunction.realConvexConjugate`.
- **Quadratic $N$-functions**: `IsQuadraticNFunction`, `isQuadraticNFunction_def`,
  `isQuadraticNFunction_iff`, `IsQuadraticNFunction.isNFunction`,
  `isQuadraticNFunction_of_quad_near_zero`, `realConvexConjugate_eq_sq_div_of_quad_near_zero`,
  `IsQuadraticNFunction.realConvexConjugate`.
- **Standardized power-quadratic family $\varphi_p$**: `quadPowerNFunction`,
  `quadPowerNFunction_def`, `quadPowerNFunction_apply`, `quadPowerNFunction_of_abs_le_one`,
  `quadPowerNFunction_of_one_lt_abs`, `even_quadPowerNFunction`, `quadPowerNFunction_zero`,
  `quadPowerNFunction_two`, `continuous_quadPowerNFunction`, `convexOn_quadPowerNFunction`,
  `strictMonoOn_quadPowerNFunction_Ici`, `nonneg_quadPowerNFunction`,
  `isQuadraticNFunction_quadPowerNFunction`, `not_isNFunction_quadPowerNFunction_one`,
  `not_isQuadraticNFunction_quadPowerNFunction_one`, `realConvexConjugate_quadPowerNFunction`,
  `realConvexConjugate_quadPowerNFunction_of_holderConjugate`,
  `realConvexConjugate_quadPowerNFunction_two`.
- **Stretched-exponential Gamma integral and series summability**:
  `integrableOn_exp_neg_const_mul_rpow_Ioi`, `integral_exp_neg_const_mul_rpow_Ioi`,
  `summable_exp_neg_const_mul_rpow_nat`, `tsum_add_one_exp_neg_const_mul_rpow_le`.

## References

* Nyanga Honda Masasila, István Fazekas, *Strong law of large numbers for $φ$-sub-Gaussian
  random variables under sub-linear expectation spaces*, arXiv:2602.18175 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace PaperLib.Analysis.FunctionSpace

/-! ### Scalar real Legendre--Fenchel conjugate and positive-ray reduction -/

section RealConvexConjugate

/-- Scalar real Legendre--Fenchel conjugate `y ↦ sSup {x * y - φ x | x : ℝ}` of a function
`φ : ℝ → ℝ`. Semantically meaningful whenever `Set.range (fun x : ℝ ↦ x * y - φ x)` is bounded
above, where it coincides with `TauCeti.fenchelConjugate`. -/
@[expose] noncomputable def realConvexConjugate (φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  sSup (Set.range fun x : ℝ ↦ x * y - φ x)

/-- Function-level unfolding of `realConvexConjugate`. -/
theorem realConvexConjugate_def (φ : ℝ → ℝ) :
    realConvexConjugate φ = fun y : ℝ ↦ sSup (Set.range fun x : ℝ ↦ x * y - φ x) := rfl

@[simp, grind =]
theorem realConvexConjugate_apply (φ : ℝ → ℝ) (y : ℝ) :
    realConvexConjugate φ y = sSup (Set.range fun x : ℝ ↦ x * y - φ x) := rfl

/-- Exact bridge from `realConvexConjugate` to `TauCeti.fenchelConjugate` under the scalar
multiplication pairing `LinearMap.mul ℝ ℝ` whenever `x ↦ x * y - φ x` is bounded above. -/
theorem coe_realConvexConjugate_eq_fenchelConjugate {φ : ℝ → ℝ} {y : ℝ}
    (hbdd : BddAbove (Set.range fun x : ℝ ↦ x * y - φ x)) :
    ((realConvexConjugate φ y : ℝ) : EReal) =
      TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun x : ℝ ↦ (φ x : EReal)) y := by
  set F := TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun u : ℝ ↦ (φ u : EReal)) y
  have hle_coe : F ≤ (realConvexConjugate φ y : EReal) := by
    refine TauCeti.fenchelConjugate_le (LinearMap.mul ℝ ℝ) fun x ↦ ?_
    rw [LinearMap.mul_apply', ← EReal.coe_sub, EReal.coe_le_coe_iff, realConvexConjugate_apply]
    exact le_csSup hbdd (Set.mem_range_self x)
  have hne_top : F ≠ ⊤ := fun htop ↦
    EReal.coe_ne_top (realConvexConjugate φ y) (top_le_iff.mp (htop ▸ hle_coe))
  have hne_bot : F ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (LinearMap.mul ℝ ℝ) (x := 0) (EReal.coe_ne_top (φ 0)) y
  refine le_antisymm ?_ hle_coe
  rw [← EReal.coe_toReal hne_top hne_bot, EReal.coe_le_coe_iff, realConvexConjugate_apply]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro z ⟨x, rfl⟩
  dsimp only
  have hsub : ((LinearMap.mul ℝ ℝ x y : EReal) - (φ x : EReal)) ≤ F :=
    TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ) (fun u : ℝ ↦ (φ u : EReal)) x y
  rwa [LinearMap.mul_apply', ← EReal.coe_sub, ← EReal.coe_toReal hne_top hne_bot,
    EReal.coe_le_coe_iff] at hsub

/-- Real-projection form of the bridge to `TauCeti.fenchelConjugate` when `x ↦ x * y - φ x` is
bounded above. -/
theorem realConvexConjugate_eq_toReal_fenchelConjugate {φ : ℝ → ℝ} {y : ℝ}
    (hbdd : BddAbove (Set.range fun x : ℝ ↦ x * y - φ x)) :
    realConvexConjugate φ y =
      (TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun x : ℝ ↦ (φ x : EReal)) y).toReal := by
  rw [← coe_realConvexConjugate_eq_fenchelConjugate hbdd, EReal.toReal_coe]

/-- **Fenchel--Young inequality** in subtraction form: `x * y - φ x ≤ realConvexConjugate φ y`
whenever `x ↦ x * y - φ x` is bounded above. -/
theorem mul_sub_le_realConvexConjugate {φ : ℝ → ℝ} {y : ℝ}
    (hbdd : BddAbove (Set.range fun x : ℝ ↦ x * y - φ x)) (x : ℝ) :
    x * y - φ x ≤ realConvexConjugate φ y :=
  le_csSup hbdd (Set.mem_range_self x)

/-- **Fenchel--Young inequality** in additive form: `x * y ≤ φ x + realConvexConjugate φ y`
whenever `x ↦ x * y - φ x` is bounded above. -/
theorem mul_le_add_realConvexConjugate {φ : ℝ → ℝ} {y : ℝ}
    (hbdd : BddAbove (Set.range fun x : ℝ ↦ x * y - φ x)) (x : ℝ) :
    x * y ≤ φ x + realConvexConjugate φ y := by
  linarith [mul_sub_le_realConvexConjugate hbdd x]

/-- Negation invariance of `realConvexConjugate` for an even function `φ`. -/
theorem realConvexConjugate_neg {φ : ℝ → ℝ} (hφ : Function.Even φ) (y : ℝ) :
    realConvexConjugate φ (-y) = realConvexConjugate φ y := by
  simp only [realConvexConjugate_apply]; congr 1; ext z; simp only [Set.mem_range]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨-x, by rw [← hx, hφ x]; ring⟩,
    fun ⟨x, hx⟩ ↦ ⟨-x, by rw [← hx, hφ x]; ring⟩⟩

/-- The scalar real convex conjugate of an even function is even. -/
theorem even_realConvexConjugate {φ : ℝ → ℝ} (hφ : Function.Even φ) :
    Function.Even (realConvexConjugate φ) := realConvexConjugate_neg hφ

/-- Pointwise order reversal of `realConvexConjugate`, guarded by boundedness of the dominating
conjugate range `x ↦ x * y - φ₂ x`. -/
theorem realConvexConjugate_le_of_le {φ₁ φ₂ : ℝ → ℝ} {y : ℝ} (hle : ∀ x : ℝ, φ₂ x ≤ φ₁ x)
    (hbdd : BddAbove (Set.range fun x : ℝ ↦ x * y - φ₂ x)) :
    realConvexConjugate φ₁ y ≤ realConvexConjugate φ₂ y := by
  rw [realConvexConjugate_apply]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro z ⟨x, rfl⟩
  exact le_trans (sub_le_sub_left (hle x) (x * y)) (mul_sub_le_realConvexConjugate hbdd x)

/-- Two-parameter scaling identity for `realConvexConjugate`: for `0 < a` and `b ≠ 0`,
`realConvexConjugate (fun x ↦ a * φ (b * x)) y = a * realConvexConjugate φ (y / (a * b))`. -/
theorem realConvexConjugate_scale {φ : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) (y : ℝ) :
    realConvexConjugate (fun x : ℝ ↦ a * φ (b * x)) y =
      a * realConvexConjugate φ (y / (a * b)) := by
  simp only [realConvexConjugate_apply]
  set S := Set.range fun u : ℝ ↦ u * (y / (a * b)) - φ u
  have hset : (Set.range fun x : ℝ ↦ x * y - a * φ (b * x)) = (fun z : ℝ ↦ a * z) '' S := by
    ext w; simp only [Set.mem_range, Set.mem_image, S]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨b * x * (y / (a * b)) - φ (b * x), ⟨b * x, rfl⟩, ?_⟩,
      fun ⟨z, ⟨u, hu⟩, hw⟩ ↦ ⟨u / b, ?_⟩⟩
    · rw [← hx]; field_simp [ha.ne', hb]
    · rw [← hw, ← hu, mul_div_cancel₀ u hb]; field_simp [ha.ne', hb]
  rw [hset]
  by_cases hbdd : BddAbove S
  · have hbdd_img : BddAbove ((fun z : ℝ ↦ a * z) '' S) := by
      rcases hbdd with ⟨M, hM⟩
      exact ⟨a * M, by rintro _ ⟨z, hz, rfl⟩; exact mul_le_mul_of_nonneg_left (hM hz) ha.le⟩
    refine le_antisymm (csSup_le ((Set.range_nonempty _).image _) ?_) ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup hbdd hz) ha.le
    · rw [← le_div_iff₀' ha]
      refine csSup_le (Set.range_nonempty _) fun z hz ↦ ?_
      exact (le_div_iff₀' ha).mpr (le_csSup hbdd_img ⟨z, hz, rfl⟩)
  · have hnot_img : ¬ BddAbove ((fun z : ℝ ↦ a * z) '' S) := fun ⟨M, hM⟩ ↦ hbdd
      ⟨M / a, fun z hz ↦ (le_div_iff₀' ha).mpr (hM ⟨z, hz, rfl⟩)⟩
    rw [Real.sSup_of_not_bddAbove hnot_img, Real.sSup_of_not_bddAbove hbdd, mul_zero]

/-- Positive-ray reduction: for an even function `φ` continuous at `0`, if `0 < y` and
`x ↦ x * y - φ x` is bounded above on `ℝ`, then the global supremum equals the supremum over
`Set.Ioi 0`. -/
theorem realConvexConjugate_eq_sSup_Ioi {φ : ℝ → ℝ} (heven : Function.Even φ)
    (hcont : ContinuousAt φ 0) {y : ℝ} (hy : 0 < y)
    (hbdd : BddAbove (Set.range fun x : ℝ ↦ x * y - φ x)) :
    realConvexConjugate φ y = sSup ((fun x : ℝ ↦ x * y - φ x) '' Set.Ioi 0) := by
  rw [realConvexConjugate_apply]
  set P := (fun x : ℝ ↦ x * y - φ x) '' Set.Ioi 0
  have hP_nonempty : P.Nonempty := Set.nonempty_Ioi.image _
  have hP_bdd : BddAbove P := hbdd.mono (Set.image_subset_range _ _)
  refine le_antisymm ?_ (csSup_le_csSup hbdd hP_nonempty (Set.image_subset_range _ _))
  refine csSup_le (Set.range_nonempty _) ?_
  rintro z ⟨x, rfl⟩
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · have hlt : x * y - φ x < (-x) * y - φ (-x) := by rw [heven x]; nlinarith
    exact hlt.le.trans (le_csSup hP_bdd ⟨-x, neg_pos.mpr hx_neg, rfl⟩)
  · have htend : Tendsto (fun t : ℝ ↦ t * y - φ t) (𝓝[>] 0) (𝓝 (0 * y - φ 0)) :=
      ((continuousAt_id.mul continuousAt_const).sub hcont).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact le_csSup hP_bdd ⟨t, ht, rfl⟩
  · exact le_csSup hP_bdd ⟨x, hx_pos, rfl⟩

/-- Upper-bound characterization of `realConvexConjugate φ y` via positive arguments `x > 0` when
`φ` is even, continuous at `0`, `0 < y`, and `x ↦ x * y - φ x` is bounded above. -/
theorem realConvexConjugate_le_iff_forall_pos {φ : ℝ → ℝ} (heven : Function.Even φ)
    (hcont : ContinuousAt φ 0) {y : ℝ} (hy : 0 < y)
    (hbdd : BddAbove (Set.range fun x : ℝ ↦ x * y - φ x)) (B : ℝ) :
    realConvexConjugate φ y ≤ B ↔ ∀ x : ℝ, 0 < x → x * y - φ x ≤ B := by
  rw [realConvexConjugate_eq_sSup_Ioi heven hcont hy hbdd,
    csSup_le_iff (hbdd.mono (Set.image_subset_range _ _)) (Set.nonempty_Ioi.image _)]
  simp only [Set.mem_image, Set.mem_Ioi, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- Scaled positive-ray Chernoff characterization: for even `φ` continuous at `0`, `0 < a`,
`0 < ε`, and bounded-above range at `ε / a`, `realConvexConjugate φ (ε / a) ≤ B` holds if and
only if `lam * ε - φ (a * lam) ≤ B` for every `lam > 0`. -/
theorem realConvexConjugate_div_le_iff_forall_pos {φ : ℝ → ℝ} (heven : Function.Even φ)
    (hcont : ContinuousAt φ 0) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (hbdd : BddAbove (Set.range fun x : ℝ ↦ x * (ε / a) - φ x)) (B : ℝ) :
    realConvexConjugate φ (ε / a) ≤ B ↔ ∀ lam : ℝ, 0 < lam → lam * ε - φ (a * lam) ≤ B := by
  rw [realConvexConjugate_le_iff_forall_pos heven hcont (div_pos hε ha) hbdd]
  constructor
  · intro h lam hlam
    have hx := h (a * lam) (mul_pos ha hlam)
    have hmul : a * lam * (ε / a) = lam * ε := by field_simp [ha.ne']
    rwa [hmul] at hx
  · intro h x hx
    have hlam := h (x / a) (div_pos hx ha)
    have hmul1 : a * (x / a) = x := mul_div_cancel₀ x ha.ne'
    have hmul2 : x / a * ε = x * (ε / a) := by ring
    rwa [hmul1, hmul2] at hlam

end RealConvexConjugate

/-! ### Orlicz $N$-functions on `ℝ` -/

section OrliczNFunction

/-- A function `φ : ℝ → ℝ` is an *Orlicz $N$-function* on `ℝ` if it is continuous, even, convex on
`ℝ`, vanishes at `0`, is strictly increasing on `(0, ∞)`, satisfies `φ x / x → 0` as `x → 0`
(`x ≠ 0`), and satisfies `φ x / x → +∞` as `x → +∞`. -/
@[expose] def IsNFunction (φ : ℝ → ℝ) : Prop :=
  Continuous φ ∧ Function.Even φ ∧ ConvexOn ℝ Set.univ φ ∧ φ 0 = 0 ∧
    StrictMonoOn φ (Set.Ioi 0) ∧
    Filter.Tendsto (fun x : ℝ ↦ φ x / x) (𝓝[≠] 0) (𝓝 0) ∧
    Filter.Tendsto (fun x : ℝ ↦ φ x / x) Filter.atTop Filter.atTop

/-- Unfolding lemma for `IsNFunction`. -/
theorem isNFunction_def (φ : ℝ → ℝ) :
    IsNFunction φ ↔ Continuous φ ∧ Function.Even φ ∧ ConvexOn ℝ Set.univ φ ∧ φ 0 = 0 ∧
      StrictMonoOn φ (Set.Ioi 0) ∧ Filter.Tendsto (fun x : ℝ ↦ φ x / x) (𝓝[≠] 0) (𝓝 0) ∧
      Filter.Tendsto (fun x : ℝ ↦ φ x / x) Filter.atTop Filter.atTop := Iff.rfl

@[grind =]
theorem isNFunction_iff (φ : ℝ → ℝ) :
    IsNFunction φ ↔ Continuous φ ∧ Function.Even φ ∧ ConvexOn ℝ Set.univ φ ∧ φ 0 = 0 ∧
      StrictMonoOn φ (Set.Ioi 0) ∧ Filter.Tendsto (fun x : ℝ ↦ φ x / x) (𝓝[≠] 0) (𝓝 0) ∧
      Filter.Tendsto (fun x : ℝ ↦ φ x / x) Filter.atTop Filter.atTop := Iff.rfl

/-- Continuity projection of `IsNFunction`. -/
@[fun_prop] theorem IsNFunction.continuous {φ : ℝ → ℝ} (hφ : IsNFunction φ) : Continuous φ := hφ.1

/-- Evenness projection of `IsNFunction`. -/
theorem IsNFunction.even {φ : ℝ → ℝ} (hφ : IsNFunction φ) : Function.Even φ := hφ.2.1

/-- Global convexity projection of `IsNFunction`. -/
theorem IsNFunction.convexOn {φ : ℝ → ℝ} (hφ : IsNFunction φ) : ConvexOn ℝ Set.univ φ := hφ.2.2.1

/-- Origin normalization `φ 0 = 0` of `IsNFunction`. -/
theorem IsNFunction.map_zero {φ : ℝ → ℝ} (hφ : IsNFunction φ) : φ 0 = 0 := hφ.2.2.2.1

/-- Positive-ray strict monotonicity projection of `IsNFunction`. -/
theorem IsNFunction.strictMonoOn_Ioi {φ : ℝ → ℝ} (hφ : IsNFunction φ) :
    StrictMonoOn φ (Set.Ioi 0) := hφ.2.2.2.2.1

/-- Zero-slope-at-origin limit projection of `IsNFunction`. -/
theorem IsNFunction.tendsto_div_zero {φ : ℝ → ℝ} (hφ : IsNFunction φ) :
    Filter.Tendsto (fun x : ℝ ↦ φ x / x) (𝓝[≠] 0) (𝓝 0) := hφ.2.2.2.2.2.1

/-- Superlinear growth projection `φ x / x → +∞` as `x → +∞` of `IsNFunction`. -/
theorem IsNFunction.tendsto_div_atTop {φ : ℝ → ℝ} (hφ : IsNFunction φ) :
    Filter.Tendsto (fun x : ℝ ↦ φ x / x) Filter.atTop Filter.atTop := hφ.2.2.2.2.2.2

/-- Every Orlicz $N$-function is strictly increasing on the closed half-line `[0, ∞)`. -/
theorem IsNFunction.strictMonoOn_Ici {φ : ℝ → ℝ} (hφ : IsNFunction φ) :
    StrictMonoOn φ (Set.Ici 0) := by
  intro a ha b hb hab
  have hb_pos : 0 < b := lt_of_le_of_lt ha hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · set c := b / 2
    have hc_pos : 0 < c := half_pos hb_pos
    have hcb : c < b := half_lt_self hb_pos
    have hle_c : φ 0 ≤ φ c := by
      refine le_of_tendsto
        (hφ.continuous.continuousAt.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
      filter_upwards [Ioo_mem_nhdsGT hc_pos] with t ht
      exact (hφ.strictMonoOn_Ioi ht.1 hc_pos ht.2).le
    exact hle_c.trans_lt (hφ.strictMonoOn_Ioi hc_pos hb_pos hcb)
  · exact hφ.strictMonoOn_Ioi ha_pos hb_pos hab

/-- Absolute-value invariance `φ |x| = φ x` for an Orlicz $N$-function `φ`. -/
theorem IsNFunction.eq_abs {φ : ℝ → ℝ} (hφ : IsNFunction φ) (x : ℝ) : φ |x| = φ x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg hx, hφ.even x]

/-- Every Orlicz $N$-function is strictly positive away from `0`. -/
theorem IsNFunction.pos_of_ne_zero {φ : ℝ → ℝ} (hφ : IsNFunction φ) {x : ℝ} (hx : x ≠ 0) :
    0 < φ x := by
  rw [← hφ.eq_abs x, ← hφ.map_zero]
  exact hφ.strictMonoOn_Ici le_rfl (abs_nonneg x) (abs_pos.mpr hx)

/-- Every Orlicz $N$-function is nonnegative on `ℝ`. -/
theorem IsNFunction.nonneg {φ : ℝ → ℝ} (hφ : IsNFunction φ) (x : ℝ) : 0 ≤ φ x := by
  rw [← hφ.eq_abs x, ← hφ.map_zero]
  exact hφ.strictMonoOn_Ici.monotoneOn le_rfl (abs_nonneg x) (abs_nonneg x)

/-- Symmetric monotonicity: `|x| ≤ |y|` implies `φ x ≤ φ y` for any Orlicz $N$-function `φ`. -/
theorem IsNFunction.mono_abs {φ : ℝ → ℝ} (hφ : IsNFunction φ) {x y : ℝ} (hxy : |x| ≤ |y|) :
    φ x ≤ φ y := by
  rw [← hφ.eq_abs x, ← hφ.eq_abs y]
  exact hφ.strictMonoOn_Ici.monotoneOn (abs_nonneg x) (abs_nonneg y) hxy

/-- Every Orlicz $N$-function is differentiable at `0` with derivative `0`. -/
theorem IsNFunction.hasDerivAt_zero {φ : ℝ → ℝ} (hφ : IsNFunction φ) : HasDerivAt φ 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine hφ.tendsto_div_zero.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x _
  rw [slope_def_field, hφ.map_zero, sub_zero, sub_zero]

/-- Superlinear growth of an Orlicz $N$-function forces `x ↦ x * y - φ x` to be bounded above on
`ℝ` for every `y : ℝ`. -/
theorem IsNFunction.bddAbove_range_mul_sub {φ : ℝ → ℝ} (hφ : IsNFunction φ) (y : ℝ) :
    BddAbove (Set.range fun x : ℝ ↦ x * y - φ x) := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hφ.tendsto_div_atTop.eventually_ge_atTop |y|)
  set T := max T₀ 1
  have hcont_sub : Continuous (fun x : ℝ ↦ x * y - φ x) :=
    (continuous_id.mul continuous_const).sub hφ.continuous
  obtain ⟨M, hM⟩ := (isCompact_Icc.image (s := Set.Icc (-T) T) hcont_sub).bddAbove
  refine ⟨max M 0, ?_⟩
  rintro z ⟨x, rfl⟩
  rcases le_or_gt |x| T with hxT | hxT
  · exact le_trans (hM ⟨x, abs_le.mp hxT, rfl⟩) (le_max_left M 0)
  · have hx_pos : 0 < |x| := lt_of_lt_of_le zero_lt_one ((le_max_right T₀ 1).trans hxT.le)
    have hdiv : |y| ≤ φ |x| / |x| := hT₀ |x| ((le_max_left T₀ 1).trans hxT.le)
    have hmul_le : |x| * |y| ≤ φ x := by
      rw [← hφ.eq_abs x, mul_comm]
      exact (le_div_iff₀ hx_pos).mp hdiv
    have hxy_le : x * y ≤ |x| * |y| := by
      rw [← abs_mul]
      exact le_abs_self (x * y)
    exact le_trans (by linarith : x * y - φ x ≤ 0) (le_max_right M 0)

/-- Positive-ray Chernoff bound characterization specialized directly to an Orlicz $N$-function
`φ` (discharging continuity at `0`, evenness, and boundedness automatically). -/
theorem IsNFunction.realConvexConjugate_div_le_iff_forall_pos {φ : ℝ → ℝ} (hφ : IsNFunction φ)
    {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (B : ℝ) :
    realConvexConjugate φ (ε / a) ≤ B ↔ ∀ lam : ℝ, 0 < lam → lam * ε - φ (a * lam) ≤ B :=
  FunctionSpace.realConvexConjugate_div_le_iff_forall_pos hφ.even hφ.continuous.continuousAt ha hε
    (hφ.bddAbove_range_mul_sub (ε / a)) B

private lemma star_secant_le {φ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ φ) (h0 : φ 0 = 0)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) :
    φ a ≤ (a / b) * φ b := by
  have hc := hconv.2 (mem_univ (0 : ℝ)) (mem_univ b)
    (sub_nonneg.mpr ((div_le_one hb).mpr hab)) (div_nonneg ha hb.le) (sub_add_cancel 1 (a / b))
  simpa [smul_eq_mul, h0, div_mul_cancel₀ _ hb.ne'] using hc

/-- **Legendre--Fenchel duality for Orlicz $N$-functions**: if `φ` is an Orlicz $N$-function, then
`realConvexConjugate φ` is also an Orlicz $N$-function. -/
theorem IsNFunction.realConvexConjugate {φ : ℝ → ℝ} (hφ : IsNFunction φ) :
    IsNFunction (FunctionSpace.realConvexConjugate φ) := by
  have hbdd := hφ.bddAbove_range_mul_sub
  have heven : Function.Even (FunctionSpace.realConvexConjugate φ) :=
    even_realConvexConjugate hφ.even
  have hconv : ConvexOn ℝ Set.univ (FunctionSpace.realConvexConjugate φ) := by
    refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, realConvexConjugate_apply]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro z ⟨x, rfl⟩
    have h1 := mul_sub_le_realConvexConjugate (hbdd y₁) x
    have h2 := mul_sub_le_realConvexConjugate (hbdd y₂) x
    rw [realConvexConjugate_apply] at h1 h2
    have hlin : x * (a * y₁ + b * y₂) - φ x = a * (x * y₁ - φ x) + b * (x * y₂ - φ x) := by
      linear_combination φ x * hab
    dsimp only
    rw [hlin]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have hcont : Continuous (FunctionSpace.realConvexConjugate φ) :=
    continuousOn_univ.mp (hconv.continuousOn isOpen_univ)
  have hnonneg : ∀ y : ℝ, 0 ≤ FunctionSpace.realConvexConjugate φ y := fun y ↦ by
    have h0 := mul_sub_le_realConvexConjugate (hbdd y) 0
    linarith [hφ.map_zero]
  have hzero : FunctionSpace.realConvexConjugate φ 0 = 0 := by
    refine le_antisymm ?_ (hnonneg 0)
    rw [realConvexConjugate_apply]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro z ⟨x, rfl⟩
    dsimp only
    linarith [hφ.nonneg x]
  have hpos : ∀ {y : ℝ}, 0 < y → 0 < FunctionSpace.realConvexConjugate φ y := fun {y} hy ↦ by
    have hgt : ∃ x > 0, φ x / x < y / 2 := by
      have hsub_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 :=
        nhdsWithin_mono 0 fun x (hx : 0 < x) ↦ hx.ne'
      have hev := (tendsto_order.mp (hφ.tendsto_div_zero.mono_left hsub_nhds)).2
        (y / 2) (half_pos hy)
      exact (eventually_mem_nhdsWithin.and hev).exists
    obtain ⟨x₁, hx₁_pos, hx₁_lt⟩ := hgt
    have hlt_mul : φ x₁ < y / 2 * x₁ := (div_lt_iff₀ hx₁_pos).mp hx₁_lt
    have hle := mul_sub_le_realConvexConjugate (hbdd y) x₁
    have hpos_prod : 0 < x₁ * (y / 2) := mul_pos hx₁_pos (half_pos hy)
    linarith
  have hstrict : StrictMonoOn (FunctionSpace.realConvexConjugate φ) (Set.Ioi 0) :=
    fun y₁ hy₁ y₂ hy₂ hy₁₂ ↦ by
      have hsec := star_secant_le hconv hzero (mem_Ioi.mp hy₁).le hy₁₂.le hy₂
      have hmul_lt := mul_lt_mul_of_pos_right ((div_lt_one hy₂).mpr hy₁₂) (hpos hy₂)
      linarith
  have hdiv_zero :
      Tendsto (fun y : ℝ ↦ FunctionSpace.realConvexConjugate φ y / y) (𝓝[≠] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    set η := ε / 2
    have hη : 0 < η := half_pos hε
    set δ := φ η / η
    have hδ : 0 < δ := div_pos (hφ.pos_of_ne_zero hη.ne') hη
    refine ⟨δ, hδ, fun y (hy_ne : y ≠ 0) hy_dist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hy_dist ⊢
    have hy_abs_pos : 0 < |y| := abs_pos.mpr hy_ne
    have hψ_le : FunctionSpace.realConvexConjugate φ y ≤ η * |y| := by
      rw [realConvexConjugate_apply]
      refine csSup_le (Set.range_nonempty _) ?_
      rintro z ⟨x, rfl⟩
      dsimp only
      have hxy : x * y ≤ |x| * |y| := by rw [← abs_mul]; exact le_abs_self (x * y)
      rcases le_or_gt |x| η with hxη | hxη
      · have hmul : |x| * |y| ≤ η * |y| := mul_le_mul_of_nonneg_right hxη hy_abs_pos.le
        linarith [hφ.nonneg x]
      · have hx_pos : 0 < |x| := lt_trans hη hxη
        have hsec := star_secant_le hφ.convexOn hφ.map_zero hη.le hxη.le hx_pos
        have hδx : δ * |x| ≤ φ x := by
          rw [← hφ.eq_abs x]
          have h1 : φ η ≤ (η / |x|) * φ |x| := hsec
          dsimp [δ]
          rw [div_mul_eq_mul_div, div_le_iff₀ hη]
          have h2 := (le_div_iff₀ hx_pos).mp (by simpa [div_mul_eq_mul_div] using h1)
          linarith
        have hyδ : |x| * |y| ≤ δ * |x| := by
          rw [mul_comm δ]
          exact mul_le_mul_of_nonneg_left hy_dist.le hx_pos.le
        have hηy_nn : 0 ≤ η * |y| := mul_nonneg hη.le hy_abs_pos.le
        linarith
    rw [abs_div, abs_of_nonneg (hnonneg y)]
    have hdiv_le : FunctionSpace.realConvexConjugate φ y / |y| ≤ ε / 2 :=
      (div_le_iff₀ hy_abs_pos).mpr hψ_le
    linarith
  have hdiv_top :
      Tendsto (fun y : ℝ ↦ FunctionSpace.realConvexConjugate φ y / y) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    set T := max B 0 + 1
    refine eventually_atTop.mpr ⟨max (φ T) 1, fun y hy ↦ ?_⟩
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one ((le_max_right (φ T) 1).trans hy)
    have hφT_le : φ T ≤ y := (le_max_left (φ T) 1).trans hy
    have hsub := mul_sub_le_realConvexConjugate (hbdd y) T
    have hBT : B + 1 ≤ T := by dsimp [T]; linarith [le_max_left B 0]
    have hmul : (B + 1) * y ≤ T * y := mul_le_mul_of_nonneg_right hBT hy_pos.le
    rw [le_div_iff₀ hy_pos]
    linarith
  exact ⟨hcont, heven, hconv, hzero, hstrict, hdiv_zero, hdiv_top⟩

end OrliczNFunction

/-! ### Buldygin--Kozachenko--Zajkowski quadratic $N$-functions -/

section QuadraticNFunction

/-- A real function `φ : ℝ → ℝ` is a *quadratic $N$-function* (in the sense of Buldygin--Kozachenko
and Zajkowski) if `φ` is an Orlicz $N$-function that agrees with `c * x ^ 2` (`c > 0`) on a
symmetric neighborhood `|x| ≤ x₀` (`x₀ > 0`) of the origin. -/
@[expose] def IsQuadraticNFunction (φ : ℝ → ℝ) : Prop :=
  IsNFunction φ ∧ ∃ c > 0, ∃ x₀ > 0, ∀ x : ℝ, |x| ≤ x₀ → φ x = c * x ^ 2

/-- Unfolding lemma for `IsQuadraticNFunction`. -/
theorem isQuadraticNFunction_def (φ : ℝ → ℝ) :
    IsQuadraticNFunction φ ↔
      IsNFunction φ ∧ ∃ c > 0, ∃ x₀ > 0, ∀ x : ℝ, |x| ≤ x₀ → φ x = c * x ^ 2 := Iff.rfl

@[grind =]
theorem isQuadraticNFunction_iff (φ : ℝ → ℝ) :
    IsQuadraticNFunction φ ↔
      IsNFunction φ ∧ ∃ c > 0, ∃ x₀ > 0, ∀ x : ℝ, |x| ≤ x₀ → φ x = c * x ^ 2 := Iff.rfl

/-- Underlying Orlicz $N$-function projection of `IsQuadraticNFunction`. -/
theorem IsQuadraticNFunction.isNFunction {φ : ℝ → ℝ} (hφ : IsQuadraticNFunction φ) :
    IsNFunction φ := hφ.1

/-- Ergonomic constructor for `IsQuadraticNFunction`: if `φ` is continuous, even, convex on `ℝ`,
superlinear at `+∞`, and equal to `c * x ^ 2` (`0 < c`) on `|x| ≤ x₀` (`0 < x₀`), then `φ 0 = 0`,
strict monotonicity on `(0, ∞)`, and `φ x / x → 0` at `0` follow automatically. -/
theorem isQuadraticNFunction_of_quad_near_zero {φ : ℝ → ℝ} (hcont : Continuous φ)
    (heven : Function.Even φ) (hconv : ConvexOn ℝ Set.univ φ)
    (htop : Filter.Tendsto (fun x : ℝ ↦ φ x / x) Filter.atTop Filter.atTop)
    {c x₀ : ℝ} (hc : 0 < c) (hx₀ : 0 < x₀) (hquad : ∀ x : ℝ, |x| ≤ x₀ → φ x = c * x ^ 2) :
    IsQuadraticNFunction φ := by
  have h0 : φ 0 = 0 := by rw [hquad 0 (by simp [hx₀.le])]; ring
  have hpos : ∀ {b : ℝ}, 0 < b → 0 < φ b := fun {b} hb ↦ by
    rcases le_or_gt b x₀ with hbx | hbx
    · rw [hquad b (by rwa [abs_of_pos hb])]; positivity
    · have hsec := star_secant_le hconv h0 hx₀.le hbx.le hb
      rw [hquad x₀ (by rw [abs_of_pos hx₀])] at hsec
      exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hsec) (div_nonneg hx₀.le hb.le)
  have hstrict : StrictMonoOn φ (Set.Ioi 0) := fun a ha b hb hab ↦ by
    have hsec := star_secant_le hconv h0 (mem_Ioi.mp ha).le hab.le hb
    linarith [mul_lt_mul_of_pos_right ((div_lt_one hb).mpr hab) (hpos hb)]
  have hdiv_zero : Tendsto (fun x : ℝ ↦ φ x / x) (𝓝[≠] 0) (𝓝 0) := by
    have hcont_lin : Continuous (fun x : ℝ ↦ c * x) := by fun_prop
    have htend_lin : Tendsto (fun x : ℝ ↦ c * x) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (hcont_lin.continuousAt (x := 0)).mono_left nhdsWithin_le_nhds
    refine htend_lin.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Icc_mem_nhds (neg_lt_zero.mpr hx₀) hx₀),
      self_mem_nhdsWithin] with x hx hx_ne
    rw [hquad x (abs_le.mpr hx)]; field_simp [hx_ne]
  exact ⟨⟨hcont, heven, hconv, h0, hstrict, hdiv_zero, htop⟩, ⟨c, hc, x₀, hx₀, hquad⟩⟩

/-- Near-origin quadratic evaluation of `realConvexConjugate`: if `φ` is even and convex on `ℝ` and
equals `c * x ^ 2` (`0 < c`) for `|x| ≤ x₀` (`0 < x₀`), then for every `y` with `|y| ≤ 2 * c * x₀`
one has `realConvexConjugate φ y = y ^ 2 / (4 * c)`. -/
theorem realConvexConjugate_eq_sq_div_of_quad_near_zero {φ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ φ)
    (heven : Function.Even φ) {c x₀ : ℝ} (hc : 0 < c) (hx₀ : 0 < x₀)
    (hquad : ∀ x : ℝ, |x| ≤ x₀ → φ x = c * x ^ 2) {y : ℝ} (hy : |y| ≤ 2 * c * x₀) :
    realConvexConjugate φ y = y ^ 2 / (4 * c) := by
  have htan : ∀ {t : ℝ}, x₀ < t → c * x₀ ^ 2 + 2 * c * x₀ * (t - x₀) ≤ φ t := fun {t} ht ↦ by
    have htend : Tendsto (fun u : ℝ ↦ c * x₀ ^ 2 + c * (x₀ + u) * (t - x₀)) (𝓝[<] x₀)
        (𝓝 (c * x₀ ^ 2 + 2 * c * x₀ * (t - x₀))) := by
      have hcont_u : Continuous (fun u : ℝ ↦ c * x₀ ^ 2 + c * (x₀ + u) * (t - x₀)) := by fun_prop
      have heq_x0 : c * x₀ ^ 2 + c * (x₀ + x₀) * (t - x₀) =
          c * x₀ ^ 2 + 2 * c * x₀ * (t - x₀) := by ring
      exact heq_x0 ▸ hcont_u.continuousAt.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT hx₀] with u hu
    have htu_pos : 0 < t - u := by linarith [hu.2, ht]
    have hx0u_pos : 0 < x₀ - u := sub_pos.mpr hu.2
    have hcomb : (t - x₀) / (t - u) * u + (x₀ - u) / (t - u) * t = x₀ := by
      field_simp [htu_pos.ne']; ring
    have hw_sum : (t - x₀) / (t - u) + (x₀ - u) / (t - u) = 1 := by
      field_simp [htu_pos.ne']; ring
    have hc_ineq := hconv.2 (mem_univ u) (mem_univ t) (div_nonneg (sub_pos.mpr ht).le htu_pos.le)
      (div_nonneg hx0u_pos.le htu_pos.le) hw_sum
    simp only [smul_eq_mul] at hc_ineq
    rw [hcomb, hquad x₀ (by rw [abs_of_pos hx₀]),
      hquad u (by rw [abs_of_pos hu.1]; exact hu.2.le)] at hc_ineq
    have hmul := mul_le_mul_of_nonneg_left hc_ineq htu_pos.le
    have hsimp : (t - u) * ((t - x₀) / (t - u) * (c * u ^ 2) + (x₀ - u) / (t - u) * φ t) =
        (t - x₀) * (c * u ^ 2) + (x₀ - u) * φ t := by field_simp [htu_pos.ne']
    rw [hsimp] at hmul
    exact le_of_mul_le_mul_left (by nlinarith) hx0u_pos
  have hgreat : IsGreatest (Set.range fun x : ℝ ↦ x * y - φ x) (y ^ 2 / (4 * c)) := by
    refine ⟨⟨y / (2 * c), ?_⟩, ?_⟩
    · have habs_x : |y / (2 * c)| ≤ x₀ := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * c)]
        exact (div_le_iff₀ (by positivity)).mpr (by linarith)
      dsimp only; rw [hquad (y / (2 * c)) habs_x]; field_simp [hc.ne']; ring
    · rintro z ⟨x, rfl⟩; dsimp only
      rcases le_or_gt |x| x₀ with hx_le | hx_gt
      · rw [hquad x hx_le]
        have hsq : 0 ≤ c * (x - y / (2 * c)) ^ 2 := by positivity
        have hid : y ^ 2 / (4 * c) - (x * y - c * x ^ 2) = c * (x - y / (2 * c)) ^ 2 := by
          field_simp [hc.ne']; ring
        linarith
      · have hφ_abs : φ |x| = φ x := by
          rcases le_or_gt 0 x with hx0 | hx0
          · rw [abs_of_nonneg hx0]
          · rw [abs_of_neg hx0, heven x]
        have hφ_ge : c * x₀ ^ 2 + 2 * c * x₀ * (|x| - x₀) ≤ φ x := hφ_abs ▸ htan hx_gt
        have hxy_le : x * y ≤ |x| * |y| := by rw [← abs_mul]; exact le_abs_self (x * y)
        have hdiff_nonpos : (|x| - x₀) * (|y| - 2 * c * x₀) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hx_gt).le (sub_nonpos.mpr hy)
        have hsq : 0 ≤ c * (x₀ - |y| / (2 * c)) ^ 2 := by positivity
        have hid : y ^ 2 / (4 * c) - (x₀ * |y| - c * x₀ ^ 2) = c * (x₀ - |y| / (2 * c)) ^ 2 := by
          have hy_sq : |y| ^ 2 = y ^ 2 := sq_abs y
          field_simp [hc.ne']; nlinarith
        linarith
  exact hgreat.csSup_eq

/-- **Legendre--Fenchel duality for quadratic $N$-functions**: if `φ` is a quadratic $N$-function,
then `realConvexConjugate φ` is also a quadratic $N$-function. -/
theorem IsQuadraticNFunction.realConvexConjugate {φ : ℝ → ℝ} (hφ : IsQuadraticNFunction φ) :
    IsQuadraticNFunction (FunctionSpace.realConvexConjugate φ) := by
  rcases hφ with ⟨hN, c, hc, x₀, hx₀, hquad⟩
  refine ⟨hN.realConvexConjugate, 1 / (4 * c), by positivity, 2 * c * x₀, by positivity, ?_⟩
  intro y hy
  rw [realConvexConjugate_eq_sq_div_of_quad_near_zero hN.convexOn hN.even hc hx₀ hquad hy]; ring

end QuadraticNFunction

/-! ### Standardized power-quadratic family $\varphi_p$ and exact Hölder--Legendre conjugacy -/

section QuadPowerNFunction

/-- Zajkowski's standardized power-quadratic function `φ_p(x)`, equal to `x ^ 2 / 2` for `|x| ≤ 1`
and `|x| ^ p / p - 1 / p + 1 / 2` for `|x| > 1`. -/
@[expose] noncomputable def quadPowerNFunction (p x : ℝ) : ℝ :=
  if |x| ≤ 1 then x ^ 2 / 2 else |x| ^ p / p - 1 / p + 1 / 2

/-- Function-level unfolding of `quadPowerNFunction`. -/
theorem quadPowerNFunction_def (p : ℝ) :
    quadPowerNFunction p =
      fun x : ℝ ↦ if |x| ≤ 1 then x ^ 2 / 2 else |x| ^ p / p - 1 / p + 1 / 2 := rfl

@[simp, grind =]
theorem quadPowerNFunction_apply (p x : ℝ) :
    quadPowerNFunction p x = if |x| ≤ 1 then x ^ 2 / 2 else |x| ^ p / p - 1 / p + 1 / 2 := rfl

/-- Evaluation of `quadPowerNFunction p x` inside the quadratic core `|x| ≤ 1`. -/
theorem quadPowerNFunction_of_abs_le_one {p x : ℝ} (hx : |x| ≤ 1) :
    quadPowerNFunction p x = x ^ 2 / 2 := by simp [hx]

/-- Evaluation of `quadPowerNFunction p x` outside the unit interval (`1 < |x|`). -/
theorem quadPowerNFunction_of_one_lt_abs {p x : ℝ} (hx : 1 < |x|) :
    quadPowerNFunction p x = |x| ^ p / p - 1 / p + 1 / 2 := by simp [not_le.mpr hx]

/-- Every member `quadPowerNFunction p` of the standardized power-quadratic family is even. -/
theorem even_quadPowerNFunction (p : ℝ) : Function.Even (quadPowerNFunction p) := fun x ↦ by simp

/-- At the origin, `quadPowerNFunction p 0 = 0` for every `p : ℝ`. -/
theorem quadPowerNFunction_zero (p : ℝ) : quadPowerNFunction p 0 = 0 := by simp

/-- Gaussian specialization: at `p = 2`, `quadPowerNFunction 2 x = x ^ 2 / 2` for all `x : ℝ`. -/
theorem quadPowerNFunction_two (x : ℝ) : quadPowerNFunction 2 x = x ^ 2 / 2 := by
  rw [quadPowerNFunction_apply]; split_ifs with hx
  · rfl
  · rw [Real.rpow_two, sq_abs]; ring

/-- For `1 ≤ p`, `quadPowerNFunction p` is globally continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_quadPowerNFunction {p : ℝ} (hp : 1 ≤ p) :
    Continuous (quadPowerNFunction p) := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  refine Continuous.if_le (continuous_pow 2 |>.div_const 2)
    (((Real.continuous_rpow_const hp0).comp continuous_abs).div_const p |>.sub continuous_const
      |>.add continuous_const) continuous_abs continuous_const fun x hx ↦ ?_
  have hsq : x ^ 2 = 1 := by rw [← sq_abs, hx, one_pow]
  rw [hx, hsq, Real.one_rpow]; ring

private noncomputable def quadPowerDeriv (p x : ℝ) : ℝ :=
  if x < -1 then -(-x) ^ (p - 1) else if x ≤ 1 then x else x ^ (p - 1)

private lemma quadPowerDeriv_of_abs_le_one {p x : ℝ} (hx : |x| ≤ 1) :
    quadPowerDeriv p x = x := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx; simp [quadPowerDeriv, not_lt.mpr h1, h2]

private lemma quadPowerDeriv_of_one_lt {p x : ℝ} (hx : 1 < x) :
    quadPowerDeriv p x = x ^ (p - 1) := by
  simp [quadPowerDeriv, not_lt.mpr (by linarith : -1 ≤ x), not_le.mpr hx]

private lemma quadPowerDeriv_neg (p x : ℝ) :
    quadPowerDeriv p (-x) = -quadPowerDeriv p x := by
  rcases lt_trichotomy x (-1) with hx_lt | rfl | hx_ge
  · simp [quadPowerDeriv, hx_lt, not_lt.mpr (by linarith : -1 ≤ -x),
      not_le.mpr (by linarith : 1 < -x)]
  · simp [quadPowerDeriv]
  · rcases lt_or_ge 1 x with hx_gt1 | hx_le1
    · simp [quadPowerDeriv, (by linarith : -x < -1), not_lt.mpr (by linarith : -1 ≤ x),
        not_le.mpr hx_gt1]
    · have habs : |x| ≤ 1 := abs_le.mpr ⟨by linarith, hx_le1⟩
      rw [quadPowerDeriv_of_abs_le_one habs, quadPowerDeriv_of_abs_le_one (by rwa [abs_neg])]

private lemma quadPowerDeriv_nonneg_of_nonneg {p x : ℝ} (hx : 0 ≤ x) :
    0 ≤ quadPowerDeriv p x := by
  rcases le_or_gt x 1 with hx1 | hx1
  · rwa [quadPowerDeriv_of_abs_le_one (abs_le.mpr ⟨by linarith, hx1⟩)]
  · rw [quadPowerDeriv_of_one_lt hx1]; exact Real.rpow_nonneg hx (p - 1)

private lemma quadPowerDeriv_pos_of_pos {p x : ℝ} (hx : 0 < x) :
    0 < quadPowerDeriv p x := by
  rcases le_or_gt x 1 with hx1 | hx1
  · rwa [quadPowerDeriv_of_abs_le_one (abs_le.mpr ⟨by linarith, hx1⟩)]
  · rw [quadPowerDeriv_of_one_lt hx1]; exact Real.rpow_pos_of_pos hx (p - 1)

private lemma monotone_quadPowerDeriv {p : ℝ} (hp : 1 ≤ p) : Monotone (quadPowerDeriv p) := by
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp
  have hmono_nonneg : MonotoneOn (quadPowerDeriv p) (Set.Ici 0) := by
    intro a ha b hb hab
    rcases le_or_gt a 1 with ha1 | ha1
    · rcases le_or_gt b 1 with hb1 | hb1
      · rw [quadPowerDeriv_of_abs_le_one (abs_le.mpr ⟨by linarith [mem_Ici.mp ha], ha1⟩),
          quadPowerDeriv_of_abs_le_one (abs_le.mpr ⟨by linarith [mem_Ici.mp hb], hb1⟩)]
        exact hab
      · rw [quadPowerDeriv_of_abs_le_one (abs_le.mpr ⟨by linarith [mem_Ici.mp ha], ha1⟩),
          quadPowerDeriv_of_one_lt hb1]
        exact ha1.trans (Real.one_le_rpow hb1.le hp1)
    · have hb1 : 1 < b := ha1.trans_le hab
      rw [quadPowerDeriv_of_one_lt ha1, quadPowerDeriv_of_one_lt hb1]
      exact Real.rpow_le_rpow (by linarith) hab hp1
  intro x y hxy
  rcases le_or_gt 0 x with hx0 | hx0
  · exact hmono_nonneg hx0 (hx0.trans hxy) hxy
  · rcases le_or_gt y 0 with hy0 | hy0
    · have hle := hmono_nonneg (neg_nonneg.mpr hy0) (neg_nonneg.mpr hx0.le) (neg_le_neg hxy)
      rw [quadPowerDeriv_neg, quadPowerDeriv_neg] at hle
      linarith
    · have hneg_x : quadPowerDeriv p x ≤ 0 := by
        have hnn := quadPowerDeriv_nonneg_of_nonneg (p := p) (neg_nonneg.mpr hx0.le)
        rw [quadPowerDeriv_neg] at hnn
        linarith
      exact hneg_x.trans (quadPowerDeriv_nonneg_of_nonneg hy0.le)

private lemma hasDerivAt_quadPowerNFunction {p : ℝ} (hp : 1 ≤ p) (x : ℝ) :
    HasDerivAt (quadPowerNFunction p) (quadPowerDeriv p x) x := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hquad_deriv : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := fun t ↦ by
    simpa [pow_one] using (hasDerivAt_pow 2 t).div_const 2
  have hrpow_deriv : ∀ {t : ℝ}, 0 < t →
      HasDerivAt (fun u : ℝ ↦ u ^ p / p - 1 / p + 1 / 2) (t ^ (p - 1)) t := fun {t} ht ↦ by
    have hd := ((Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')).div_const p).sub_const
      (1 / p) |>.add_const (1 / 2)
    have hval : p * t ^ (p - 1) / p = t ^ (p - 1) := mul_div_cancel_left₀ _ hp_pos.ne'
    rwa [hval] at hd
  have hnonneg : ∀ {t : ℝ}, 0 ≤ t →
      HasDerivAt (quadPowerNFunction p) (quadPowerDeriv p t) t := fun {t} ht ↦ by
    rcases lt_trichotomy t 1 with ht_lt | rfl | ht_gt
    · rw [quadPowerDeriv_of_abs_le_one (abs_le.mpr ⟨by linarith, ht_lt.le⟩)]
      refine (hquad_deriv t).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (by linarith : -1 < t) ht_lt] with u hu
      exact quadPowerNFunction_of_abs_le_one (abs_le.mpr ⟨hu.1.le, hu.2.le⟩)
    · have hleft : HasDerivWithinAt (quadPowerNFunction p) 1 (Set.Iic 1) 1 := by
        refine (hquad_deriv 1).hasDerivWithinAt.congr_of_eventuallyEq ?_
          (quadPowerNFunction_of_abs_le_one (by norm_num))
        filter_upwards [Icc_mem_nhdsLE (by norm_num : (-1 : ℝ) < 1)] with u hu
        exact quadPowerNFunction_of_abs_le_one (abs_le.mpr hu)
      have hright : HasDerivWithinAt (quadPowerNFunction p) 1 (Set.Ici 1) 1 := by
        have hd1 : HasDerivWithinAt (fun u : ℝ ↦ u ^ p / p - 1 / p + 1 / 2) 1 (Set.Ici 1) 1 := by
          simpa using (hrpow_deriv zero_lt_one).hasDerivWithinAt
        refine hd1.congr (fun u hu ↦ ?_)
          (by rw [quadPowerNFunction_of_abs_le_one (by norm_num)]; norm_num)
        rcases eq_or_lt_of_le (mem_Ici.mp hu) with rfl | hu_gt
        · rw [quadPowerNFunction_of_abs_le_one (by norm_num), Real.one_rpow]
          ring
        · rw [quadPowerNFunction_of_one_lt_abs (by rwa [abs_of_pos (zero_lt_one.trans hu_gt)]),
            abs_of_pos (zero_lt_one.trans hu_gt)]
      have hunion : HasDerivWithinAt (quadPowerNFunction p) 1 (Set.Iic 1 ∪ Set.Ici 1) 1 :=
        hleft.union hright
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      rwa [quadPowerDeriv_of_abs_le_one (by norm_num)]
    · rw [quadPowerDeriv_of_one_lt ht_gt]
      refine (hrpow_deriv (zero_lt_one.trans ht_gt)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht_gt] with u hu
      have hu_pos : 0 < u := zero_lt_one.trans hu
      rw [quadPowerNFunction_of_one_lt_abs (by rwa [abs_of_pos hu_pos]), abs_of_pos hu_pos]
  rcases le_or_gt 0 x with hx0 | hx0
  · exact hnonneg hx0
  · have hcomp := (hnonneg (neg_pos.mpr hx0).le).comp x (hasDerivAt_neg x)
    have hfun : (quadPowerNFunction p ∘ Neg.neg) = quadPowerNFunction p :=
      funext fun u ↦ even_quadPowerNFunction p u
    have hval : quadPowerDeriv p (-x) * -1 = quadPowerDeriv p x := by
      rw [quadPowerDeriv_neg]
      ring
    rwa [hfun, hval] at hcomp

/-- For `1 ≤ p`, `quadPowerNFunction p` is convex on `ℝ`. -/
theorem convexOn_quadPowerNFunction {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (quadPowerNFunction p) := by
  have hdiff : Differentiable ℝ (quadPowerNFunction p) :=
    fun x ↦ (hasDerivAt_quadPowerNFunction hp x).differentiableAt
  have hderiv : deriv (quadPowerNFunction p) = quadPowerDeriv p :=
    funext fun x ↦ (hasDerivAt_quadPowerNFunction hp x).deriv
  exact (hderiv ▸ monotone_quadPowerDeriv hp).convexOn_univ_of_deriv hdiff

private lemma quadPowerNFunction_add_deriv_mul_sub_le {p : ℝ} (hp : 1 ≤ p) (z x : ℝ) :
    quadPowerNFunction p z + quadPowerDeriv p z * (x - z) ≤ quadPowerNFunction p x := by
  have hconv := convexOn_quadPowerNFunction hp
  have hd := hasDerivAt_quadPowerNFunction hp z
  rcases lt_trichotomy z x with hzx | rfl | hxz
  · have hsl := hconv.le_slope_of_hasDerivAt (mem_univ z) (mem_univ x) hzx hd
    rw [slope_def_field] at hsl
    have hmul := (le_div_iff₀ (sub_pos.mpr hzx)).mp hsl
    linarith
  · simp
  · have hsl := hconv.slope_le_of_hasDerivAt (mem_univ x) (mem_univ z) hxz hd
    rw [slope_def_field] at hsl
    have hmul := (div_le_iff₀ (sub_pos.mpr hxz)).mp hsl
    linarith

/-- For `1 ≤ p`, `quadPowerNFunction p` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_quadPowerNFunction_Ici {p : ℝ} (hp : 1 ≤ p) :
    StrictMonoOn (quadPowerNFunction p) (Set.Ici 0) := by
  intro a ha b _ hab
  set m := (a + b) / 2
  have hm_pos : 0 < m := by dsimp [m]; linarith [mem_Ici.mp ha]
  have h1 := quadPowerNFunction_add_deriv_mul_sub_le hp a m
  have h2 := quadPowerNFunction_add_deriv_mul_sub_le hp m b
  have hnn : 0 ≤ quadPowerDeriv p a * (m - a) :=
    mul_nonneg (quadPowerDeriv_nonneg_of_nonneg ha) (by dsimp [m]; linarith)
  have hpos : 0 < quadPowerDeriv p m * (b - m) :=
    mul_pos (quadPowerDeriv_pos_of_pos hm_pos) (by dsimp [m]; linarith)
  linarith

/-- For `1 ≤ p`, `quadPowerNFunction p x` is nonnegative for all `x : ℝ`. -/
theorem nonneg_quadPowerNFunction {p : ℝ} (hp : 1 ≤ p) (x : ℝ) :
    0 ≤ quadPowerNFunction p x := by
  have habs : quadPowerNFunction p |x| = quadPowerNFunction p x := by
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg hx, even_quadPowerNFunction p x]
  rw [← habs, ← quadPowerNFunction_zero p]
  exact (strictMonoOn_quadPowerNFunction_Ici hp).monotoneOn le_rfl (abs_nonneg x) (abs_nonneg x)

/-- For `1 < p`, `quadPowerNFunction p` is a quadratic $N$-function. -/
theorem isQuadraticNFunction_quadPowerNFunction {p : ℝ} (hp : 1 < p) :
    IsQuadraticNFunction (quadPowerNFunction p) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  refine isQuadraticNFunction_of_quad_near_zero (continuous_quadPowerNFunction hp.le)
    (even_quadPowerNFunction p) (convexOn_quadPowerNFunction hp.le) ?_
    (c := 1 / 2) (x₀ := 1) (by norm_num) zero_lt_one fun x hx ↦ ?_
  · have htend_main : Tendsto (fun x : ℝ ↦ x ^ (p - 1) / p + (1 / 2 - 1 / p) * x⁻¹)
        atTop atTop := by
      have h1 : Tendsto (fun x : ℝ ↦ x ^ (p - 1) / p) atTop atTop :=
        (tendsto_rpow_atTop (sub_pos.mpr hp)).atTop_div_const hp_pos
      have h2 : Tendsto (fun x : ℝ ↦ (1 / 2 - 1 / p) * x⁻¹) atTop (𝓝 (0 : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (1 / 2 - 1 / p : ℝ))).mul tendsto_inv_atTop_zero
      exact h1.atTop_add h2
    refine htend_main.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := zero_lt_one.trans hx
    rw [quadPowerNFunction_of_one_lt_abs (by rwa [abs_of_pos hx_pos]), abs_of_pos hx_pos]
    have hrpow : x ^ p / x = x ^ (p - 1) := by
      rw [← Real.rpow_sub_one hx_pos.ne']
    symm
    calc (x ^ p / p - 1 / p + 1 / 2) / x
        = (x ^ p / x) / p + (1 / 2 - 1 / p) * x⁻¹ := by field_simp [hx_pos.ne']; ring
      _ = x ^ (p - 1) / p + (1 / 2 - 1 / p) * x⁻¹ := by rw [hrpow]
  · rw [quadPowerNFunction_of_abs_le_one hx]
    ring

/-- Boundary sharpness at `p = 1`: `quadPowerNFunction 1` (the Huber loss) is not an Orlicz
$N$-function, because `quadPowerNFunction 1 x / x → 1` rather than `+∞` as `x → +∞`. -/
theorem not_isNFunction_quadPowerNFunction_one : ¬ IsNFunction (quadPowerNFunction 1) := by
  intro h
  obtain ⟨X, hX⟩ := eventually_atTop.mp (h.tendsto_div_atTop.eventually_ge_atTop (2 : ℝ))
  set x := max X 2
  have hx_gt1 : 1 < x := lt_of_lt_of_le one_lt_two (le_max_right X 2)
  have hx_pos : 0 < x := zero_lt_one.trans hx_gt1
  have hge : 2 ≤ quadPowerNFunction 1 x / x := hX x (le_max_left X 2)
  rw [quadPowerNFunction_of_one_lt_abs (by rwa [abs_of_pos hx_pos]), abs_of_pos hx_pos,
    Real.rpow_one] at hge
  have hle : (x / 1 - 1 / 1 + 1 / 2) / x ≤ 1 := by
    rw [div_le_one hx_pos]
    linarith
  linarith

/-- Boundary sharpness at `p = 1`: `quadPowerNFunction 1` is not a quadratic $N$-function. -/
theorem not_isQuadraticNFunction_quadPowerNFunction_one :
    ¬ IsQuadraticNFunction (quadPowerNFunction 1) :=
  fun h ↦ not_isNFunction_quadPowerNFunction_one h.isNFunction

/-- **Exact Hölder--Legendre conjugate identity**: for `1 < p`, `1 < q`, and `1 / p + 1 / q = 1`,
the scalar convex conjugate of `quadPowerNFunction p` is `quadPowerNFunction q`. -/
theorem realConvexConjugate_quadPowerNFunction {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hpq : 1 / p + 1 / q = 1) :
    realConvexConjugate (quadPowerNFunction p) = quadPowerNFunction q := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hqp_prod : (q - 1) * p = q := by
    have hclear : q + p = p * q := by
      have h1 := hpq; field_simp [hp_pos.ne', hq_pos.ne'] at h1; linarith
    linarith
  have hpq_mul : (q - 1) * (p - 1) = 1 := by nlinarith [hqp_prod]
  have hinv_nonneg : ∀ {y : ℝ}, 0 ≤ y → quadPowerDeriv p (quadPowerDeriv q y) = y := fun {y} hy ↦ by
    rcases le_or_gt y 1 with hy1 | hy1
    · have habs : |y| ≤ 1 := abs_le.mpr ⟨by linarith, hy1⟩
      rw [quadPowerDeriv_of_abs_le_one habs, quadPowerDeriv_of_abs_le_one habs]
    · have hqy_gt1 : 1 < y ^ (q - 1) := Real.one_lt_rpow hy1 (sub_pos.mpr hq)
      rw [quadPowerDeriv_of_one_lt hy1, quadPowerDeriv_of_one_lt hqy_gt1,
        ← Real.rpow_mul hy, hpq_mul, Real.rpow_one]
  have hinv : ∀ y : ℝ, quadPowerDeriv p (quadPowerDeriv q y) = y := fun y ↦ by
    rcases le_or_gt 0 y with hy0 | hy0
    · exact hinv_nonneg hy0
    · have hy_eq : y = -(-y) := (neg_neg y).symm
      calc quadPowerDeriv p (quadPowerDeriv q y)
          = -quadPowerDeriv p (quadPowerDeriv q (-y)) := by
              nth_rw 1 [hy_eq]; rw [quadPowerDeriv_neg, quadPowerDeriv_neg]
        _ = -(-y) := by rw [hinv_nonneg (neg_pos.mpr hy0).le]
        _ = y := neg_neg y
  have hcomp_nonneg : ∀ {y : ℝ}, 0 ≤ y →
      quadPowerDeriv q y * y - quadPowerNFunction p (quadPowerDeriv q y) =
        quadPowerNFunction q y := fun {y} hy ↦ by
    rcases le_or_gt y 1 with hy1 | hy1
    · have habs : |y| ≤ 1 := abs_le.mpr ⟨by linarith, hy1⟩
      rw [quadPowerDeriv_of_abs_le_one habs, quadPowerNFunction_of_abs_le_one habs,
        quadPowerNFunction_of_abs_le_one habs]; ring
    · have hqy_gt1 : 1 < y ^ (q - 1) := Real.one_lt_rpow hy1 (sub_pos.mpr hq)
      have hqy_pos : 0 < y ^ (q - 1) := zero_lt_one.trans hqy_gt1
      have hy_pos : 0 < y := zero_lt_one.trans hy1
      rw [quadPowerDeriv_of_one_lt hy1,
        quadPowerNFunction_of_one_lt_abs (by rwa [abs_of_pos hqy_pos]),
        quadPowerNFunction_of_one_lt_abs (by rwa [abs_of_pos hy_pos]),
        abs_of_pos hqy_pos, abs_of_pos hy_pos, ← Real.rpow_mul hy_pos.le, hqp_prod]
      have hyq : y ^ (q - 1) * y = y ^ q := by
        simpa [sub_add_cancel] using (Real.rpow_add_one hy_pos.ne' (q - 1)).symm
      rw [hyq]; linear_combination (1 - y ^ q) * hpq
  have hcomp : ∀ y : ℝ,
      quadPowerDeriv q y * y - quadPowerNFunction p (quadPowerDeriv q y) =
        quadPowerNFunction q y := fun y ↦ by
    rcases le_or_gt 0 y with hy0 | hy0
    · exact hcomp_nonneg hy0
    · have h1 := hcomp_nonneg (neg_pos.mpr hy0).le
      rw [quadPowerDeriv_neg, even_quadPowerNFunction p, even_quadPowerNFunction q] at h1; linarith
  ext y
  have hgreat : IsGreatest (Set.range fun x : ℝ ↦ x * y - quadPowerNFunction p x)
      (quadPowerNFunction q y) := by
    refine ⟨⟨quadPowerDeriv q y, hcomp y⟩, ?_⟩
    rintro w ⟨x, rfl⟩
    have htan := quadPowerNFunction_add_deriv_mul_sub_le hp.le (quadPowerDeriv q y) x
    rw [hinv y] at htan; linarith [hcomp y]
  exact hgreat.csSup_eq

/-- Bundled `Real.HolderConjugate` form of `realConvexConjugate_quadPowerNFunction`. -/
theorem realConvexConjugate_quadPowerNFunction_of_holderConjugate {p q : ℝ}
    (hpq : p.HolderConjugate q) :
    realConvexConjugate (quadPowerNFunction p) = quadPowerNFunction q :=
  realConvexConjugate_quadPowerNFunction hpq.lt hpq.symm.lt
    (by simpa using hpq.one_div_add_one_div)

/-- Self-duality benchmark at `p = 2`: `realConvexConjugate (quadPowerNFunction 2) =
quadPowerNFunction 2`. -/
theorem realConvexConjugate_quadPowerNFunction_two :
    realConvexConjugate (quadPowerNFunction 2) = quadPowerNFunction 2 :=
  realConvexConjugate_quadPowerNFunction_of_holderConjugate Real.HolderConjugate.two_two

end QuadPowerNFunction

/-! ### Stretched-exponential improper integral and series summability -/

section StretchedExponential

/-- Lebesgue integrability of the stretched exponential `x ↦ Real.exp (-K * x ^ β)` on `(0, ∞)`
for `0 < K` and `0 < β`. -/
theorem integrableOn_exp_neg_const_mul_rpow_Ioi {K β : ℝ} (hK : 0 < K) (hβ : 0 < β) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-K * x ^ β)) (Set.Ioi 0) := by
  simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) neg_one_lt_zero hβ hK

/-- Exact Gamma evaluation of the stretched-exponential improper integral on `(0, ∞)`:
for `0 < K` and `0 < β`,
`∫ x in Set.Ioi 0, Real.exp (-K * x ^ β) = (1 / β) * K ^ (-(1 / β)) * Real.Gamma (1 / β)`. -/
theorem integral_exp_neg_const_mul_rpow_Ioi {K β : ℝ} (hK : 0 < K) (hβ : 0 < β) :
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-K * x ^ β)) =
      (1 / β) * K ^ (-(1 / β)) * Real.Gamma (1 / β) := by
  rw [integral_exp_neg_mul_rpow hβ hK, Real.Gamma_add_one (one_div_ne_zero hβ.ne'), neg_div]
  ring

private lemma antitoneOn_exp_neg_const_mul_rpow_Ici {K β : ℝ} (hK : 0 < K) (hβ : 0 < β) :
    AntitoneOn (fun x : ℝ ↦ Real.exp (-K * x ^ β)) (Set.Ici 0) := by
  intro a ha b _ hab
  apply Real.exp_le_exp.mpr
  have hrpow : a ^ β ≤ b ^ β := Real.rpow_le_rpow ha hab hβ.le
  linarith [mul_le_mul_of_nonneg_left hrpow hK.le]

/-- Summability of the stretched-exponential series `n ↦ Real.exp (-K * (n : ℝ) ^ β)` for
`0 < K` and `0 < β`. -/
theorem summable_exp_neg_const_mul_rpow_nat {K β : ℝ} (hK : 0 < K) (hβ : 0 < β) :
    Summable (fun n : ℕ ↦ Real.exp (-K * (n : ℝ) ^ β)) :=
  (antitoneOn_exp_neg_const_mul_rpow_Ici hK hβ).summable_of_integrableOn_Ioi_zero
    (integrableOn_exp_neg_const_mul_rpow_Ioi hK hβ) fun t _ ↦ (Real.exp_pos (-K * t ^ β)).le

/-- Quantitative integral-test upper bound on the positive-index stretched-exponential tail sum for
`0 < K` and `0 < β`. -/
theorem tsum_add_one_exp_neg_const_mul_rpow_le {K β : ℝ} (hK : 0 < K) (hβ : 0 < β) :
    (∑' n : ℕ, Real.exp (-K * ((n + 1 : ℕ) : ℝ) ^ β)) ≤
      (1 / β) * K ^ (-(1 / β)) * Real.Gamma (1 / β) := by
  rw [← integral_exp_neg_const_mul_rpow_Ioi hK hβ]
  exact (antitoneOn_exp_neg_const_mul_rpow_Ici hK hβ).tsum_add_one_le_integral
    (integrableOn_exp_neg_const_mul_rpow_Ioi hK hβ) fun t _ ↦ (Real.exp_pos (-K * t ^ β)).le

end StretchedExponential

end PaperLib.Analysis.FunctionSpace
