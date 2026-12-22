/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Basic.Real.Sign
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.W1p.Restriction

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Topology.Algebra.Polynomial

/-!
# Whole-Line One-Dimensional Sobolev Theory `W^{1,1}(ℝ)`

This module develops the whole-line one-dimensional Sobolev space
`W^{1,p}(ℝ) = TauCeti.W1p (volume : Measure ℝ) ⊤ p` (for `1 ≤ p ≤ ∞`) and in particular the
first-order integrable Sobolev space `W^{1,1}(ℝ)` (`p = 1`):

1. **Canonical continuous representative (`wholeLineEval`)**: defined for every `1 ≤ p ≤ ∞` by
   localizing to `Ioo (-(|x| + 1)) (|x| + 1)` via `TauCeti.W1p.restrictL` and applying
   `TauCeti.W1p.intervalRepresentativeL`, together with interval agreement, global continuity,
   almost-everywhere agreement with `W1p.value`, injectivity, linearity, and the exact
   fundamental theorem of calculus on all of `ℝ`.
2. **Whole-line `W^{1,1}(ℝ)` calculus and sharp `L^\infty` embedding**: `L^1` integrability of
   `value`, `wholeLineEval`, and `gradient`, vanishing at `+∞` and `-∞`, zero total integral of the
   weak gradient, left- and right-tail integral formulas, and the sharp embedding bound
   `|wholeLineEval u x| ≤ (1 / 2 : ℝ) * ∫ t : ℝ, |(gradient u : ℝ → ℝ) t|`.
3. **FTC constructors**: `ofWholeLineFTC` from a global fundamental-theorem identity and
   `ofWholeLineFTCDeriv` allowing a single corner at `0`.
4. **Concrete positive and negative witnesses**: `realLineExpAbs` (`x ↦ exp (-|x|)`) attaining
   the sharp embedding constant `1/2`, `realLineExpNegPoly` (`x ↦ exp (-P(x))` for even-degree
   `P` with positive leading coefficient and `deg P ≥ 2`), the `W^{1,1}` Gaussian
   `realLineGaussianW11`, and the smooth vanishing counterexample `x ↦ (1 + x^2)^{-1/2}` whose
   derivative is integrable on `ℝ` yet which fails to lie in `L^1(ℝ)` and `W^{1,1}(ℝ)`.

## Main declarations

* `TauCeti.W1p.wholeLineEval`, `TauCeti.W1p.wholeLineEval_eq_intervalRepresentativeL`,
  `TauCeti.W1p.continuous_wholeLineEval`, `TauCeti.W1p.value_ae_eq_wholeLineEval`,
  `TauCeti.W1p.wholeLineEval_eq_of_continuous_ae_eq`, `TauCeti.W1p.wholeLineEval_injective`,
  `TauCeti.W1p.wholeLineEval_sub_eq_integral_gradient`
* `TauCeti.W1p.integrable_value_w11`, `TauCeti.W1p.integrable_wholeLineEval`,
  `TauCeti.W1p.integrable_gradient_w11`, `TauCeti.W1p.tendsto_wholeLineEval_atTop`,
  `TauCeti.W1p.tendsto_wholeLineEval_atBot`, `TauCeti.W1p.integral_gradient_eq_zero`,
  `TauCeti.W1p.wholeLineEval_eq_integral_Iic`, `TauCeti.W1p.wholeLineEval_eq_neg_integral_Ioi`,
  `TauCeti.W1p.abs_wholeLineEval_le_integral_abs_gradient`,
  `TauCeti.W1p.abs_wholeLineEval_le_half_integral_abs_gradient`
* `TauCeti.W1p.ofWholeLineFTC`, `TauCeti.W1p.value_ofWholeLineFTC_ae`,
  `TauCeti.W1p.wholeLineEval_ofWholeLineFTC`, `TauCeti.W1p.gradient_ofWholeLineFTC_ae`,
  `TauCeti.W1p.ofWholeLineFTCDeriv`
* `TauCeti.W1p.realLineExpAbs`, `TauCeti.W1p.realLineExpAbs_ne_zero`,
  `TauCeti.W1p.integral_realLineExpAbs_eq`, `TauCeti.W1p.realLineExpNegPoly`,
  `TauCeti.W1p.realLineGaussianW11`, `TauCeti.W1p.not_exists_w11_one_add_sq_neg_half`,
  `TauCeti.W1p.exists_smooth_vanishing_integrable_deriv_not_w11`

## References

* Evgeny Spodarev, *A Fubini-type limit theorem for the integrated hyperuniform infinitely
  divisible moving averages*, arXiv:2407.06806 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Polynomial Set TopologicalSpace intervalIntegral
open scoped Distributions ENNReal Interval Topology

namespace TauCeti.W1p

/-! ### Private interval and measure auxiliaries -/

private lemma restrict_top_volume_eq :
    (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = (volume : Measure ℝ) := by
  rw [Opens.coe_top, Measure.restrict_univ]

private lemma neg_abs_add_one_lt (x : ℝ) : -(|x| + 1) < |x| + 1 := by
  linarith [abs_nonneg x]

private lemma mem_Icc_abs_add_one (x : ℝ) : x ∈ Icc (-(|x| + 1)) (|x| + 1) :=
  ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩

private lemma intervalRepresentativeL_restrictL_eq_of_subset {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {a₁ b₁ a₂ b₂ : ℝ} (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂) (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂)
    (u : W1p (volume : Measure ℝ) ⊤ p) {x : ℝ} (hx : x ∈ Icc a₁ b₁) :
    intervalRepresentativeL hab₁
        (restrictL (le_top : (⟨Ioo a₁ b₁, isOpen_Ioo⟩ : Opens ℝ) ≤ ⊤) u) ⟨x, hx⟩ =
      intervalRepresentativeL hab₂
        (restrictL (le_top : (⟨Ioo a₂ b₂, isOpen_Ioo⟩ : Opens ℝ) ≤ ⊤) u)
        ⟨x, ha.trans hx.1, hx.2.trans hb⟩ := by
  have hsub : Ioo a₁ b₁ ⊆ Ioo a₂ b₂ := fun _ ht ↦ ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩
  have hae := ((value_ae_eq_intervalRepresentativeL hab₁
      (restrictL (le_top : (⟨Ioo a₁ b₁, isOpen_Ioo⟩ : Opens ℝ) ≤ ⊤) u)).symm.trans
      (value_restrictL_ae (le_top : (⟨Ioo a₁ b₁, isOpen_Ioo⟩ : Opens ℝ) ≤ ⊤) u)).trans
    (ae_restrict_of_ae_restrict_of_subset hsub
      ((value_restrictL_ae (le_top : (⟨Ioo a₂ b₂, isOpen_Ioo⟩ : Opens ℝ) ≤ ⊤) u).symm.trans
        (value_ae_eq_intervalRepresentativeL hab₂
          (restrictL (le_top : (⟨Ioo a₂ b₂, isOpen_Ioo⟩ : Opens ℝ) ≤ ⊤) u))))
  rw [restrict_Ioo_eq_restrict_Icc] at hae
  have heq := Measure.eqOn_Icc_of_ae_eq volume hab₁.ne hae
    ((intervalRepresentativeL hab₁ _).continuous.comp continuous_projIcc).continuousOn
    ((intervalRepresentativeL hab₂ _).continuous.comp continuous_projIcc).continuousOn hx
  simpa only [projIcc_of_mem hab₁.le hx,
    projIcc_of_mem hab₂.le (show x ∈ Icc a₂ b₂ from ⟨ha.trans hx.1, hx.2.trans hb⟩)] using heq

/-! ### Continuous representative on `ℝ` for `W^{1,p}(ℝ)` (`1 ≤ p ≤ ∞`) -/

section RealLineEval

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Canonical continuous representative on `ℝ` of `u ∈ W^{1,p}(ℝ)` (`1 ≤ p ≤ ∞`), defined by
restricting `u` to the open interval `(-(|x| + 1), |x| + 1)` and evaluating its continuous
interval representative at `x`. -/
def wholeLineEval (u : W1p (volume : Measure ℝ) ⊤ p) (x : ℝ) : ℝ :=
  intervalRepresentativeL (by linarith [abs_nonneg x] : -(|x| + 1) < |x| + 1)
    (restrictL (le_top : (⟨Ioo (-(|x| + 1)) (|x| + 1), isOpen_Ioo⟩ : Opens ℝ) ≤ ⊤) u)
    ⟨x, by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩

/-- Definitional formula for `TauCeti.W1p.wholeLineEval`. -/
theorem wholeLineEval_def (u : W1p (volume : Measure ℝ) ⊤ p) (x : ℝ) :
    wholeLineEval u x =
      intervalRepresentativeL (by linarith [abs_nonneg x] : -(|x| + 1) < |x| + 1)
        (restrictL (le_top : (⟨Ioo (-(|x| + 1)) (|x| + 1), isOpen_Ioo⟩ : Opens ℝ) ≤ ⊤) u)
        ⟨x, by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩ := by
  unfold wholeLineEval; rfl

/-- On any closed interval `[a, b]` with `a < b`, `wholeLineEval u` agrees with the canonical
interval representative `intervalRepresentativeL hab (restrictL _ u)` at every `x ∈ [a, b]`. -/
theorem wholeLineEval_eq_intervalRepresentativeL {a b : ℝ} (hab : a < b)
    (u : W1p (volume : Measure ℝ) ⊤ p) {x : ℝ} (hx : x ∈ Icc a b) :
    wholeLineEval u x =
      intervalRepresentativeL hab
        (restrictL (le_top : (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ≤ ⊤) u) ⟨x, hx⟩ := by
  let A : ℝ := min (-(|x| + 1)) a
  let B : ℝ := max (|x| + 1) b
  have hAB : A < B := (min_le_right _ _).trans_lt (hab.trans_le (le_max_right _ _))
  rw [wholeLineEval_def]
  exact (intervalRepresentativeL_restrictL_eq_of_subset (neg_abs_add_one_lt x) hAB
      (min_le_left _ _) (le_max_left _ _) u (mem_Icc_abs_add_one x)).trans
    (intervalRepresentativeL_restrictL_eq_of_subset hab hAB
      (min_le_right _ _) (le_max_right _ _) u hx).symm

/-- The canonical representative `wholeLineEval u` is continuous on `ℝ`. -/
theorem continuous_wholeLineEval (u : W1p (volume : Measure ℝ) ⊤ p) :
    Continuous (wholeLineEval u) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hlt : x - 1 < x + 1 := by linarith
  let F : ℝ → ℝ :=
    intervalRepresentativeL hlt
      (restrictL (le_top : (⟨Ioo (x - 1) (x + 1), isOpen_Ioo⟩ : Opens ℝ) ≤ ⊤) u) ∘
      projIcc (x - 1) (x + 1) hlt.le
  have hF : Continuous F := (intervalRepresentativeL hlt _).continuous.comp continuous_projIcc
  refine hF.continuousAt.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (by linarith : x - 1 < x) (by linarith : x < x + 1)] with t ht
  rw [wholeLineEval_eq_intervalRepresentativeL hlt u (Ioo_subset_Icc_self ht)]
  simp only [F, Function.comp_apply, projIcc_of_mem hlt.le (Ioo_subset_Icc_self ht)]

/-- The canonical representative `wholeLineEval u` agrees almost everywhere on `ℝ` with
`W1p.value u`. -/
theorem value_ae_eq_wholeLineEval (u : W1p (volume : Measure ℝ) ⊤ p) :
    (value u : ℝ → ℝ) =ᵐ[volume] wholeLineEval u := by
  have huniv : (univ : Set ℝ) = ⋃ n : ℕ, Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ) := by
    ext x
    simp only [mem_univ, mem_iUnion, mem_Ioo, true_iff]
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    have hlt : |x| < (n : ℝ) + 1 := hn.trans (lt_add_one _)
    exact ⟨n, by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  have hae : (value u : ℝ → ℝ) =ᵐ[volume.restrict univ] wholeLineEval u := by
    rw [huniv]
    refine (ae_restrict_iUnion_iff (fun n : ℕ ↦ Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ)) _).2 fun n ↦ ?_
    have hR : -(n + 1 : ℝ) < (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    filter_upwards [(value_restrictL_ae (le_top :
        (⟨Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ), isOpen_Ioo⟩ : Opens ℝ) ≤ ⊤) u).symm.trans
        (value_ae_eq_intervalRepresentativeL hR _),
      ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [ht, projIcc_of_mem hR.le (Ioo_subset_Icc_self hmem),
      ← wholeLineEval_eq_intervalRepresentativeL hR u (Ioo_subset_Icc_self hmem)]
  simpa only [Measure.restrict_univ] using hae

/-- Any continuous function `f : ℝ → ℝ` agreeing almost everywhere with `W1p.value u` coincides
everywhere with `wholeLineEval u`. -/
theorem wholeLineEval_eq_of_continuous_ae_eq (u : W1p (volume : Measure ℝ) ⊤ p) {f : ℝ → ℝ}
    (hf : Continuous f) (hae : (value u : ℝ → ℝ) =ᵐ[volume] f) (x : ℝ) :
    wholeLineEval u x = f x :=
  congrFun ((Continuous.ae_eq_iff_eq (volume : Measure ℝ) (continuous_wholeLineEval u) hf).mp
    ((value_ae_eq_wholeLineEval u).symm.trans hae)) x

/-- The canonical continuous representative `wholeLineEval` determines `u ∈ W^{1,p}(ℝ)` uniquely. -/
theorem wholeLineEval_injective : Function.Injective (wholeLineEval (p := p)) := fun u v h ↦ by
  apply ext_value
  apply Lp.ext
  exact ((value_ae_eq_wholeLineEval u).trans (h ▸ (value_ae_eq_wholeLineEval v).symm)).filter_mono
    (ae_mono restrict_top_volume_eq.le)

@[simp, grind =] theorem wholeLineEval_zero (x : ℝ) :
    wholeLineEval (0 : W1p (volume : Measure ℝ) ⊤ p) x = 0 := by
  simp only [wholeLineEval_def, map_zero, FunLike.coe_zero, Pi.zero_apply]

@[simp, grind =] theorem wholeLineEval_add (u v : W1p (volume : Measure ℝ) ⊤ p) (x : ℝ) :
    wholeLineEval (u + v) x = wholeLineEval u x + wholeLineEval v x := by
  simp only [wholeLineEval_def, map_add, add_apply]

@[simp, grind =] theorem wholeLineEval_neg (u : W1p (volume : Measure ℝ) ⊤ p) (x : ℝ) :
    wholeLineEval (-u) x = -wholeLineEval u x := by
  simp only [wholeLineEval_def, map_neg, neg_apply]

@[simp, grind =] theorem wholeLineEval_sub (u v : W1p (volume : Measure ℝ) ⊤ p) (x : ℝ) :
    wholeLineEval (u - v) x = wholeLineEval u x - wholeLineEval v x := by
  simp only [wholeLineEval_def, map_sub, sub_apply]

@[simp, grind =] theorem wholeLineEval_smul (c : ℝ) (u : W1p (volume : Measure ℝ) ⊤ p) (x : ℝ) :
    wholeLineEval (c • u) x = c * wholeLineEval u x := by
  simp only [wholeLineEval_def, map_smul, smul_apply, smul_eq_mul]

/-- **Exact whole-line fundamental theorem of calculus for `W^{1,p}(ℝ)`** (`1 ≤ p ≤ ∞`):
for all `a, b : ℝ`,
`wholeLineEval u b - wholeLineEval u a = ∫ t in a..b, (gradient u : ℝ → ℝ) t`. -/
theorem wholeLineEval_sub_eq_integral_gradient (u : W1p (volume : Measure ℝ) ⊤ p) (a b : ℝ) :
    wholeLineEval u b - wholeLineEval u a = ∫ t in a..b, (gradient u : ℝ → ℝ) t := by
  let R : ℝ := max |a| |b| + 1
  have hR : -R < R := by linarith [abs_nonneg a, le_max_left |a| |b|]
  have haIcc : a ∈ Icc (-R) R :=
    ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
     by linarith [le_abs_self a, le_max_left |a| |b|]⟩
  have hbIcc : b ∈ Icc (-R) R :=
    ⟨by linarith [neg_abs_le b, le_max_right |a| |b|],
     by linarith [le_abs_self b, le_max_right |a| |b|]⟩
  rw [wholeLineEval_eq_intervalRepresentativeL hR u hbIcc,
    wholeLineEval_eq_intervalRepresentativeL hR u haIcc,
    ← integral_gradient_eq_intervalRepresentativeL_sub hR _ ⟨a, haIcc⟩ ⟨b, hbIcc⟩]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
    (gradient_restrictL_ae (le_top : (⟨Ioo (-R) R, isOpen_Ioo⟩ : Opens ℝ) ≤ ⊤) u)] with t ht hmem
  exact ht ((mem_uIoc.mp hmem).elim
    (fun ⟨h1, h2⟩ ↦
      ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
       by linarith [le_abs_self b, le_max_right |a| |b|]⟩)
    (fun ⟨h1, h2⟩ ↦
      ⟨by linarith [neg_abs_le b, le_max_right |a| |b|],
       by linarith [le_abs_self a, le_max_left |a| |b|]⟩))

end RealLineEval

/-! ### Whole-line `W^{1,1}(ℝ)` calculus, boundary decay, and sharp `L^\infty` bound -/

section W11Calculus

/-- The value of `u ∈ W^{1,1}(ℝ)` is Lebesgue integrable on `ℝ`. -/
theorem integrable_value_w11 (u : W1p (volume : Measure ℝ) ⊤ 1) :
    Integrable (value u : ℝ → ℝ) volume :=
  memLp_one_iff_integrable.mp (memLp_value u)

/-- The continuous representative `wholeLineEval u` of `u ∈ W^{1,1}(ℝ)` is integrable on `ℝ`. -/
theorem integrable_wholeLineEval (u : W1p (volume : Measure ℝ) ⊤ 1) :
    Integrable (wholeLineEval u) volume :=
  (integrable_value_w11 u).congr (value_ae_eq_wholeLineEval u)

/-- The weak gradient of `u ∈ W^{1,1}(ℝ)` is Lebesgue integrable on `ℝ`. -/
theorem integrable_gradient_w11 (u : W1p (volume : Measure ℝ) ⊤ 1) :
    Integrable (gradient u : ℝ → ℝ) volume := by
  have hm : MemLp (gradient u : ℝ → ℝ) 1 (volume : Measure ℝ) := by
    simpa only [restrict_top_volume_eq] using Lp.memLp (gradient u)
  exact memLp_one_iff_integrable.mp hm

/-- **Decay at `+∞` in `W^{1,1}(ℝ)`**: `wholeLineEval u x → 0` as `x → +∞`. -/
theorem tendsto_wholeLineEval_atTop (u : W1p (volume : Measure ℝ) ⊤ 1) :
    Tendsto (wholeLineEval u) atTop (𝓝 0) := by
  let L : ℝ := wholeLineEval u 0 + ∫ t in Ioi (0 : ℝ), (gradient u : ℝ → ℝ) t
  have hlim : Tendsto (wholeLineEval u) atTop (𝓝 L) := by
    refine (tendsto_const_nhds.add (intervalIntegral_tendsto_integral_Ioi 0
      (integrable_gradient_w11 u).integrableOn tendsto_id)).congr' ?_
    filter_upwards with x
    dsimp only [id_eq]
    linarith [wholeLineEval_sub_eq_integral_gradient u 0 x]
  have hL0 : L = 0 := by
    refine ((integrable_wholeLineEval u).integrableAtFilter atTop).eq_zero_of_tendsto ?_ hlim
    intro s hs
    obtain ⟨b, hb⟩ := mem_atTop_sets.mp hs
    rw [← top_le_iff, ← Real.volume_Ici (a := b)]
    exact measure_mono hb
  rwa [hL0] at hlim

/-- **Decay at `-∞` in `W^{1,1}(ℝ)`**: `wholeLineEval u x → 0` as `x → -∞`. -/
theorem tendsto_wholeLineEval_atBot (u : W1p (volume : Measure ℝ) ⊤ 1) :
    Tendsto (wholeLineEval u) atBot (𝓝 0) := by
  let L : ℝ := wholeLineEval u 0 - ∫ t in Iic (0 : ℝ), (gradient u : ℝ → ℝ) t
  have hlim : Tendsto (wholeLineEval u) atBot (𝓝 L) := by
    refine (tendsto_const_nhds.sub (intervalIntegral_tendsto_integral_Iic 0
      (integrable_gradient_w11 u).integrableOn tendsto_id)).congr' ?_
    filter_upwards with x
    dsimp only [id_eq]
    linarith [wholeLineEval_sub_eq_integral_gradient u x 0]
  have hL0 : L = 0 := by
    refine ((integrable_wholeLineEval u).integrableAtFilter atBot).eq_zero_of_tendsto ?_ hlim
    intro s hs
    obtain ⟨b, hb⟩ := mem_atBot_sets.mp hs
    rw [← top_le_iff, ← Real.volume_Iic (a := b)]
    exact measure_mono hb
  rwa [hL0] at hlim

/-- **Left-tail integral representation in `W^{1,1}(ℝ)`**:
`wholeLineEval u x = ∫ t in Set.Iic x, (gradient u : ℝ → ℝ) t` for every `x : ℝ`. -/
theorem wholeLineEval_eq_integral_Iic (u : W1p (volume : Measure ℝ) ⊤ 1) (x : ℝ) :
    wholeLineEval u x = ∫ t in Set.Iic x, (gradient u : ℝ → ℝ) t := by
  have h1 : Tendsto (fun a ↦ ∫ t in a..x, (gradient u : ℝ → ℝ) t) atBot
      (𝓝 (∫ t in Set.Iic x, (gradient u : ℝ → ℝ) t)) :=
    intervalIntegral_tendsto_integral_Iic x (integrable_gradient_w11 u).integrableOn tendsto_id
  have h2 : Tendsto (fun a ↦ wholeLineEval u x - wholeLineEval u a) atBot
      (𝓝 (wholeLineEval u x)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_wholeLineEval_atBot u)
  refine tendsto_nhds_unique h2 (h1.congr' ?_)
  filter_upwards with a
  exact (wholeLineEval_sub_eq_integral_gradient u a x).symm

/-- **Right-tail integral representation in `W^{1,1}(ℝ)`**:
`wholeLineEval u x = -∫ t in Set.Ioi x, (gradient u : ℝ → ℝ) t` for every `x : ℝ`. -/
theorem wholeLineEval_eq_neg_integral_Ioi (u : W1p (volume : Measure ℝ) ⊤ 1) (x : ℝ) :
    wholeLineEval u x = -∫ t in Set.Ioi x, (gradient u : ℝ → ℝ) t := by
  have h1 : Tendsto (fun b ↦ ∫ t in x..b, (gradient u : ℝ → ℝ) t) atTop
      (𝓝 (∫ t in Set.Ioi x, (gradient u : ℝ → ℝ) t)) :=
    intervalIntegral_tendsto_integral_Ioi x (integrable_gradient_w11 u).integrableOn tendsto_id
  have h2 : Tendsto (fun b ↦ wholeLineEval u b - wholeLineEval u x) atTop
      (𝓝 (-wholeLineEval u x)) := by
    simpa only [zero_sub] using (tendsto_wholeLineEval_atTop u).sub_const (wholeLineEval u x)
  have heq : -wholeLineEval u x = ∫ t in Set.Ioi x, (gradient u : ℝ → ℝ) t :=
    tendsto_nhds_unique h2 (h1.congr' <| Eventually.of_forall fun b ↦
      (wholeLineEval_sub_eq_integral_gradient u x b).symm)
  linarith

/-- **Zero total integral of the weak derivative in `W^{1,1}(ℝ)`**:
`∫ x : ℝ, (gradient u : ℝ → ℝ) x = 0` for every `u ∈ W^{1,1}(ℝ)`. -/
theorem integral_gradient_eq_zero (u : W1p (volume : Measure ℝ) ⊤ 1) :
    ∫ x : ℝ, (gradient u : ℝ → ℝ) x = 0 := by
  rw [← integral_Iic_add_Ioi (integrable_gradient_w11 u).integrableOn
    (integrable_gradient_w11 u).integrableOn, ← wholeLineEval_eq_integral_Iic u 0]
  have hneg := wholeLineEval_eq_neg_integral_Ioi u 0
  linarith

/-- **Uniform `L^∞` bound in `W^{1,1}(ℝ)`**:
`|wholeLineEval u x| ≤ ∫ t : ℝ, |(gradient u : ℝ → ℝ) t|` for every `x : ℝ`. -/
theorem abs_wholeLineEval_le_integral_abs_gradient (u : W1p (volume : Measure ℝ) ⊤ 1) (x : ℝ) :
    |wholeLineEval u x| ≤ ∫ t : ℝ, |(gradient u : ℝ → ℝ) t| := by
  rw [wholeLineEval_eq_integral_Iic u x]
  calc |∫ t in Set.Iic x, (gradient u : ℝ → ℝ) t|
      ≤ ∫ t in Set.Iic x, |(gradient u : ℝ → ℝ) t| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun t ↦ (gradient u : ℝ → ℝ) t)
    _ ≤ ∫ t : ℝ, |(gradient u : ℝ → ℝ) t| :=
        setIntegral_le_integral (integrable_gradient_w11 u).abs
          (Eventually.of_forall fun _ ↦ abs_nonneg _)

/-- **Sharp `L^∞(ℝ)` Sobolev embedding bound for `W^{1,1}(ℝ)`**:
`|wholeLineEval u x| ≤ (1 / 2 : ℝ) * ∫ t : ℝ, |(gradient u : ℝ → ℝ) t|` for every `x : ℝ`
(attained with equality by `realLineExpAbs` at `x = 0`). -/
theorem abs_wholeLineEval_le_half_integral_abs_gradient
    (u : W1p (volume : Measure ℝ) ⊤ 1) (x : ℝ) :
    |wholeLineEval u x| ≤ (1 / 2 : ℝ) * ∫ t : ℝ, |(gradient u : ℝ → ℝ) t| := by
  have hleft : |wholeLineEval u x| ≤ ∫ t in Set.Iic x, |(gradient u : ℝ → ℝ) t| := by
    rw [wholeLineEval_eq_integral_Iic u x]
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun t ↦ (gradient u : ℝ → ℝ) t)
  have hright : |wholeLineEval u x| ≤ ∫ t in Set.Ioi x, |(gradient u : ℝ → ℝ) t| := by
    rw [wholeLineEval_eq_neg_integral_Ioi u x, abs_neg]
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun t ↦ (gradient u : ℝ → ℝ) t)
  have hsum :
      (∫ t in Set.Iic x, |(gradient u : ℝ → ℝ) t|) +
        (∫ t in Set.Ioi x, |(gradient u : ℝ → ℝ) t|) =
        ∫ t : ℝ, |(gradient u : ℝ → ℝ) t| :=
    integral_Iic_add_Ioi (integrable_gradient_w11 u).abs.integrableOn
      (integrable_gradient_w11 u).abs.integrableOn
  linarith

end W11Calculus

/-! ### Fundamental-theorem constructors for `W^{1,1}(ℝ)` -/

section Constructors

private theorem hasWeakFDerivOn_of_realLineFTC {f g : ℝ → ℝ} (hf_cont : Continuous f)
    (hg_int : Integrable g volume)
    (hftc : ∀ a b, a ≤ b → f b - f a = ∫ t in a..b, g t) :
    HasWeakFDerivOn volume ⊤ f (fun x ↦ innerSL ℝ (g x)) := by
  have hline : HasWeakLineDerivOn volume ⊤ f g 1 := by
    refine hasWeakLineDerivOn_iff_testFunction.mpr
      ⟨inferInstance, hf_cont.locallyIntegrable.locallyIntegrableOn _,
        hg_int.locallyIntegrable.locallyIntegrableOn _, fun φ ↦ ?_⟩
    obtain ⟨m, hm⟩ := φ.hasCompactSupport.bddBelow
    obtain ⟨M, hM⟩ := φ.hasCompactSupport.bddAbove
    let a : ℝ := min m 0 - 1
    let b : ℝ := max M 0 + 1
    have hweakab : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f g 1 := by
      refine (((hasWeakLineDerivOn_const (μ := volume)
          (Ω := ⟨Ioo a b, isOpen_Ioo⟩) (v := 1) (f a)).add
        (hasWeakLineDerivOn_intervalIntegral_left hg_int.integrableOn)).congr_ae ?_).congr_ae_deriv
        (EventuallyEq.of_eq (zero_add g))
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      dsimp only [Pi.add_apply]; linarith [hftc a t ht.1.le]
    exact hweakab.integral_lineDeriv_smul_eq_neg_integral_smul
      ⟨φ, φ.contDiff, φ.hasCompactSupport, fun x hx ↦
        ⟨by linarith [hm hx, min_le_left m 0], by linarith [hM hx, le_max_left M 0]⟩⟩
  refine hasWeakFDerivOn_iff.mpr fun v ↦ ?_
  simpa [Pi.smul_def, smul_eq_mul, real_inner_comm, mul_comm] using hline.smul_direction v

section OfRealLineFTC

variable {f g : ℝ → ℝ} (hf_cont : Continuous f) (hf_int : Integrable f volume)
  (hg_int : Integrable g volume) (hftc : ∀ a b, a ≤ b → f b - f a = ∫ t in a..b, g t)

include hf_cont hf_int hg_int hftc

/-- **Whole-line FTC constructor for `W^{1,1}(ℝ)`**: given continuous `f ∈ L^1(ℝ)` and `g ∈ L^1(ℝ)`
satisfying `f b - f a = ∫ t in a..b, g t` for all `a ≤ b`, produce the unique `u ∈ W^{1,1}(ℝ)`
with `wholeLineEval u = f` and `gradient u =ᵐ g`. -/
def ofWholeLineFTC : W1p (volume : Measure ℝ) ⊤ 1 :=
  have hf_lp : MemLp f 1 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rw [restrict_top_volume_eq]; exact memLp_one_iff_integrable.mpr hf_int
  have hg_lp : MemLp g 1 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rw [restrict_top_volume_eq]; exact memLp_one_iff_integrable.mpr hg_int
  W1p.mk (hf_lp.toLp f) (hg_lp.toLp g)
    (((hasWeakFDerivOn_of_realLineFTC hf_cont hg_int hftc).congr_ae
      hf_lp.coeFn_toLp.symm).congr_ae_deriv (hg_lp.coeFn_toLp.mono fun _ hx ↦ by
        dsimp only; rw [hx]))

/-- The Sobolev value of `ofWholeLineFTC` agrees almost everywhere on `ℝ` with `f`. -/
theorem value_ofWholeLineFTC_ae :
    (value (ofWholeLineFTC hf_cont hf_int hg_int hftc) : ℝ → ℝ) =ᵐ[volume] f := by
  have hf_lp : MemLp f 1 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rw [restrict_top_volume_eq]; exact memLp_one_iff_integrable.mpr hf_int
  have hae : (hf_lp.toLp f : ℝ → ℝ) =ᵐ[volume] f :=
    hf_lp.coeFn_toLp.filter_mono (ae_mono restrict_top_volume_eq.ge)
  rw [ofWholeLineFTC, value_mk]
  exact hae

/-- The canonical continuous representative of `ofWholeLineFTC` agrees everywhere with `f`. -/
theorem wholeLineEval_ofWholeLineFTC (x : ℝ) :
    wholeLineEval (ofWholeLineFTC hf_cont hf_int hg_int hftc) x = f x :=
  wholeLineEval_eq_of_continuous_ae_eq _ hf_cont
    (value_ofWholeLineFTC_ae hf_cont hf_int hg_int hftc) x

/-- The weak gradient of `ofWholeLineFTC` agrees almost everywhere on `ℝ` with `g`. -/
theorem gradient_ofWholeLineFTC_ae :
    (gradient (ofWholeLineFTC hf_cont hf_int hg_int hftc) : ℝ → ℝ) =ᵐ[volume] g := by
  have hg_lp : MemLp g 1 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rw [restrict_top_volume_eq]; exact memLp_one_iff_integrable.mpr hg_int
  have hae : (hg_lp.toLp g : ℝ → ℝ) =ᵐ[volume] g :=
    hg_lp.coeFn_toLp.filter_mono (ae_mono restrict_top_volume_eq.ge)
  rw [ofWholeLineFTC, gradient_mk]
  exact hae

end OfRealLineFTC

private lemma ftc_of_hasDerivAt_ne_zero {f g : ℝ → ℝ} (hf_cont : Continuous f)
    (hg_int : Integrable g volume) (hderiv : ∀ x ≠ 0, HasDerivAt f (g x) x)
    {a b : ℝ} (hab : a ≤ b) :
    f b - f a = ∫ t in a..b, g t := by
  have hsub : ∀ c d, c ≤ d → (∀ x ∈ Ioo c d, x ≠ 0) → f d - f c = ∫ t in c..d, g t := by
    intro c d hcd hne
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcd hf_cont.continuousOn
      (fun x hx ↦ hderiv x (hne x hx)) hg_int.intervalIntegrable).symm
  rcases le_or_gt b 0 with hb0 | hb0
  · exact hsub a b hab (fun x hx ↦ (hx.2.trans_le hb0).ne)
  · rcases le_or_gt 0 a with ha0 | ha0
    · exact hsub a b hab (fun x hx ↦ (ha0.trans_lt hx.1).ne')
    · rw [← intervalIntegral.integral_add_adjacent_intervals
          hg_int.intervalIntegrable hg_int.intervalIntegrable,
        ← hsub a 0 ha0.le (fun x hx ↦ hx.2.ne),
        ← hsub 0 b hb0.le (fun x hx ↦ hx.1.ne')]
      ring

section OfRealLineFTCDeriv

variable {f g : ℝ → ℝ} (hf_cont : Continuous f) (hf_int : Integrable f volume)
  (hg_int : Integrable g volume) (hderiv : ∀ x ≠ 0, HasDerivAt f (g x) x)

include hf_cont hf_int hg_int hderiv

/-- **Piecewise-smooth FTC constructor for `W^{1,1}(ℝ)`**: given continuous `f ∈ L^1(ℝ)` and
`g ∈ L^1(ℝ)` such that `HasDerivAt f (g x) x` for every `x ≠ 0`, produce the element of
`W^{1,1}(ℝ)` with `wholeLineEval u = f` and `gradient u =ᵐ g`. -/
def ofWholeLineFTCDeriv : W1p (volume : Measure ℝ) ⊤ 1 :=
  ofWholeLineFTC hf_cont hf_int hg_int
    (fun _ _ hab ↦ ftc_of_hasDerivAt_ne_zero hf_cont hg_int hderiv hab)

/-- The Sobolev value of `ofWholeLineFTCDeriv` agrees a.e. with `f`. -/
theorem value_ofWholeLineFTCDeriv_ae :
    (value (ofWholeLineFTCDeriv hf_cont hf_int hg_int hderiv) : ℝ → ℝ) =ᵐ[volume]
      f :=
  value_ofWholeLineFTC_ae hf_cont hf_int hg_int _

/-- The continuous representative of `ofWholeLineFTCDeriv` agrees with `f`. -/
theorem wholeLineEval_ofWholeLineFTCDeriv (x : ℝ) :
    wholeLineEval (ofWholeLineFTCDeriv hf_cont hf_int hg_int hderiv) x = f x :=
  wholeLineEval_ofWholeLineFTC hf_cont hf_int hg_int _ x

/-- The weak gradient of `ofWholeLineFTCDeriv` agrees a.e. with `g`. -/
theorem gradient_ofWholeLineFTCDeriv_ae :
    (gradient (ofWholeLineFTCDeriv hf_cont hf_int hg_int hderiv) : ℝ → ℝ)
      =ᵐ[volume] g :=
  gradient_ofWholeLineFTC_ae hf_cont hf_int hg_int _

end OfRealLineFTCDeriv

end Constructors

/-! ### Concrete positive and negative witnesses -/

section Witnesses

private lemma integrable_exp_neg_abs : Integrable (fun x : ℝ ↦ Real.exp (-|x|)) volume := by
  have hIic : IntegrableOn (fun x : ℝ ↦ Real.exp (-|x|)) (Iic 0) volume :=
    (integrableOn_exp_Iic 0).congr_fun
      (fun x hx ↦ by rw [abs_of_nonpos hx, neg_neg]) measurableSet_Iic
  have hIoi : IntegrableOn (fun x : ℝ ↦ Real.exp (-|x|)) (Ioi 0) volume :=
    (integrableOn_exp_neg_Ioi 0).congr_fun
      (fun x hx ↦ by rw [abs_of_pos hx]) measurableSet_Ioi
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

private lemma measurable_realSign : Measurable (Real.sign : ℝ → ℝ) := by
  have h : (Real.sign : ℝ → ℝ) = fun x ↦ if x < 0 then -1 else if 0 < x then 1 else 0 := by
    ext x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp [Real.sign_of_neg hx, hx]
    · simp
    · simp [Real.sign_of_pos hx, hx, hx.not_gt]
  rw [h]
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

private lemma integrable_neg_sign_mul_exp_neg_abs :
    Integrable (fun x : ℝ ↦ -Real.sign x * Real.exp (-|x|)) volume := by
  refine integrable_exp_neg_abs.mono'
    ((measurable_realSign.neg.mul (by fun_prop)).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (Real.exp_pos _).le]
  have hs : |Real.sign x| ≤ 1 := by
    rcases Real.sign_apply_eq x with h | h | h <;> rw [h] <;> norm_num
  exact mul_le_of_le_one_left (Real.exp_pos _).le hs

private lemma hasDerivAt_exp_neg_abs_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-|t|)) (-Real.sign x * Real.exp (-|x|)) x := by
  rcases hx.lt_or_gt with hlt | hgt
  · have hev : (fun t : ℝ ↦ Real.exp (-|t|)) =ᶠ[𝓝 x] Real.exp :=
      eventuallyEq_of_mem (isOpen_Iio.mem_nhds hlt) fun t ht ↦ by rw [abs_of_neg ht, neg_neg]
    have hd : HasDerivAt Real.exp (-Real.sign x * Real.exp (-|x|)) x := by
      rw [Real.sign_of_neg hlt, abs_of_neg hlt, neg_neg, neg_neg, one_mul]
      exact Real.hasDerivAt_exp x
    exact hd.congr_of_eventuallyEq hev
  · have hev : (fun t : ℝ ↦ Real.exp (-|t|)) =ᶠ[𝓝 x] fun t ↦ Real.exp (-t) :=
      eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hgt) fun t ht ↦ by rw [abs_of_pos ht]
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.sign x * Real.exp (-|x|)) x := by
      rw [Real.sign_of_pos hgt, abs_of_pos hgt]
      convert (hasDerivAt_neg x).exp using 1
      ring
    exact hd.congr_of_eventuallyEq hev

/-- **Explicit bilateral exponential witness `x ↦ exp (-|x|)` in `W^{1,1}(ℝ)`**. It attains
equality in the sharp Sobolev embedding bound `|wholeLineEval u x| ≤ (1 / 2) ∫ |u'|` at `x = 0`. -/
def realLineExpAbs : W1p (volume : Measure ℝ) ⊤ 1 :=
  ofWholeLineFTCDeriv (by fun_prop) integrable_exp_neg_abs
    integrable_neg_sign_mul_exp_neg_abs (fun _ hx ↦ hasDerivAt_exp_neg_abs_of_ne_zero hx)

/-- Pointwise evaluation of `realLineExpAbs` at every `x : ℝ`. -/
theorem wholeLineEval_realLineExpAbs (x : ℝ) :
    wholeLineEval realLineExpAbs x = Real.exp (-|x|) :=
  wholeLineEval_ofWholeLineFTCDeriv _ _ _ _ x

/-- Weak gradient of `realLineExpAbs`: `-Real.sign x * exp (-|x|)` almost everywhere on `ℝ`. -/
theorem gradient_realLineExpAbs_ae :
    (gradient realLineExpAbs : ℝ → ℝ) =ᵐ[volume] fun x ↦ -Real.sign x * Real.exp (-|x|) :=
  gradient_ofWholeLineFTCDeriv_ae _ _ _ _

/-- `realLineExpAbs` is nonzero in `W^{1,1}(ℝ)`. -/
theorem realLineExpAbs_ne_zero : realLineExpAbs ≠ 0 := fun h ↦ by
  have hev := congrArg (fun u ↦ wholeLineEval u 0) h
  simp [wholeLineEval_realLineExpAbs] at hev

/-- The total integral of `realLineExpAbs` over `ℝ` equals `2`. -/
theorem integral_realLineExpAbs_eq : ∫ x : ℝ, wholeLineEval realLineExpAbs x = 2 := by
  simp_rw [wholeLineEval_realLineExpAbs]
  have hIic : IntegrableOn (fun x : ℝ ↦ Real.exp (-|x|)) (Iic 0) volume :=
    integrable_exp_neg_abs.integrableOn
  have hIoi : IntegrableOn (fun x : ℝ ↦ Real.exp (-|x|)) (Ioi 0) volume :=
    integrable_exp_neg_abs.integrableOn
  have hi1 : ∫ x in Set.Iic (0 : ℝ), Real.exp (-|x|) = 1 := by
    rw [← integral_exp_Iic_zero]
    refine setIntegral_congr_fun measurableSet_Iic fun x hx ↦ ?_
    rw [abs_of_nonpos hx, neg_neg]
  have hi2 : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-|x|) = 1 := by
    rw [← integral_exp_neg_Ioi_zero]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [abs_of_pos hx]
  rw [← integral_Iic_add_Ioi hIic hIoi, hi1, hi2]
  norm_num

/-- Total variation `∫ |gradient realLineExpAbs|` over `ℝ` equals `2`. -/
theorem integral_abs_gradient_realLineExpAbs_eq :
    ∫ x : ℝ, |(gradient realLineExpAbs : ℝ → ℝ) x| = 2 := by
  have hae : (fun x : ℝ ↦ |(gradient realLineExpAbs : ℝ → ℝ) x|) =ᵐ[volume]
      fun x : ℝ ↦ wholeLineEval realLineExpAbs x := by
    filter_upwards [gradient_realLineExpAbs_ae, volume.ae_ne 0] with x hx hx0
    rw [hx, wholeLineEval_realLineExpAbs, abs_mul, abs_neg, abs_of_nonneg (Real.exp_pos _).le]
    rcases Real.sign_apply_eq_of_ne_zero x hx0 with hs | hs <;> simp [hs]
  exact (integral_congr_ae hae).trans integral_realLineExpAbs_eq

/-- Sharpness of `abs_wholeLineEval_le_half_integral_abs_gradient`: `realLineExpAbs` attains
exact equality `1 = (1 / 2) * 2` at `x = 0`. -/
theorem abs_wholeLineEval_realLineExpAbs_zero_eq :
    |wholeLineEval realLineExpAbs 0| =
      (1 / 2 : ℝ) * ∫ t : ℝ, |(gradient realLineExpAbs : ℝ → ℝ) t| := by
  rw [wholeLineEval_realLineExpAbs, abs_zero, neg_zero, Real.exp_zero, abs_one,
    integral_abs_gradient_realLineExpAbs_eq]
  norm_num

private lemma integrableOn_poly_mul_exp_neg_poly_Ioi {P Q : Polynomial ℝ}
    (hdeg : 2 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) :
    IntegrableOn (fun x : ℝ ↦ Q.eval x * Real.exp (-P.eval x)) (Ioi 0) volume := by
  have hPne : P ≠ 0 := by intro h; simp [h] at hdeg
  have hPdeg : (2 : WithBot ℕ) ≤ P.degree := by
    rw [degree_eq_natDegree hPne]; exact Nat.cast_le.mpr hdeg
  have h2X : (C (2 : ℝ) * Polynomial.X).degree < P.degree := by
    rw [degree_C_mul_X (by norm_num : (2 : ℝ) ≠ 0)]
    exact lt_of_lt_of_le (by decide : (1 : WithBot ℕ) < 2) hPdeg
  have hsub_deg : (P - C (2 : ℝ) * Polynomial.X).degree = P.degree :=
    degree_sub_eq_left_of_degree_lt h2X
  have hsub_lead : (P - C (2 : ℝ) * Polynomial.X).leadingCoeff = P.leadingCoeff :=
    leadingCoeff_sub_of_degree_lt h2X
  have hsub_dpos : 0 < (P - C (2 : ℝ) * Polynomial.X).degree :=
    hsub_deg ▸ lt_of_lt_of_le (by decide : (0 : WithBot ℕ) < 2) hPdeg
  have hsub_top : Tendsto (fun x : ℝ ↦ (P - C (2 : ℝ) * Polynomial.X).eval x) atTop atTop :=
    (P - C (2 : ℝ) * Polynomial.X).tendsto_atTop_of_leadingCoeff_nonneg hsub_dpos
      (hsub_lead ▸ hlead.le)
  have hev_lin : ∀ᶠ x in atTop, 2 * x ≤ P.eval x := by
    filter_upwards [hsub_top.eventually_ge_atTop 0] with x hx
    simp only [eval_sub, eval_mul, eval_C, eval_X] at hx
    linarith
  have hev_Q : ∀ᶠ x in atTop, |Q.eval x * Real.exp (-x)| ≤ 1 := by
    have hlim : Tendsto (fun x : ℝ ↦ Q.eval x * Real.exp (-x)) atTop (𝓝 0) := by
      simpa only [Real.exp_neg, div_eq_mul_inv] using Q.tendsto_div_exp_atTop
    filter_upwards [hlim.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with x hx
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hx.le
  have hbigO : (fun x : ℝ ↦ Q.eval x * Real.exp (-P.eval x)) =O[atTop]
      fun x : ℝ ↦ Real.exp (-1 * x) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hev_lin, hev_Q] with x hlin hQ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le,
      Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, one_mul, neg_one_mul]
    have hexp_le : Real.exp (-P.eval x) ≤ Real.exp (-x) * Real.exp (-x) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    calc |Q.eval x| * Real.exp (-P.eval x)
        ≤ |Q.eval x| * (Real.exp (-x) * Real.exp (-x)) :=
          mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)
      _ = |Q.eval x * Real.exp (-x)| * Real.exp (-x) := by
          rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]; ring
      _ ≤ 1 * Real.exp (-x) := mul_le_mul_of_nonneg_right hQ (Real.exp_pos _).le
      _ = Real.exp (-x) := one_mul _
  have hcont : Continuous (fun x : ℝ ↦ Q.eval x * Real.exp (-P.eval x)) :=
    Q.continuous.mul (Real.continuous_exp.comp P.continuous.neg)
  exact integrable_of_isBigO_exp_neg zero_lt_one hcont.continuousOn hbigO

private lemma integrable_poly_mul_exp_neg_poly {P Q : Polynomial ℝ}
    (hdeg : 2 ≤ P.natDegree) (heven : Even P.natDegree) (hlead : 0 < P.leadingCoeff) :
    Integrable (fun x : ℝ ↦ Q.eval x * Real.exp (-P.eval x)) volume := by
  have hIoi : IntegrableOn (fun x : ℝ ↦ Q.eval x * Real.exp (-P.eval x)) (Ioi 0) volume :=
    integrableOn_poly_mul_exp_neg_poly_Ioi hdeg hlead
  have hPneg_deg : 2 ≤ (P.comp (-Polynomial.X)).natDegree := by
    rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one]
    exact hdeg
  have hPneg_lead : 0 < (P.comp (-Polynomial.X)).leadingCoeff := by
    rw [comp_neg_X_leadingCoeff_eq, heven.neg_one_pow, one_mul]
    exact hlead
  have hIoi_neg :
      IntegrableOn (fun x : ℝ ↦ Q.eval (-x) * Real.exp (-P.eval (-x))) (Ioi 0) volume := by
    have heq : (fun x : ℝ ↦ Q.eval (-x) * Real.exp (-P.eval (-x))) =
        fun x : ℝ ↦ (Q.comp (-Polynomial.X)).eval x *
          Real.exp (-(P.comp (-Polynomial.X)).eval x) := by
      ext x; simp only [eval_comp, eval_neg, eval_X]
    rw [heq]
    exact integrableOn_poly_mul_exp_neg_poly_Ioi hPneg_deg hPneg_lead
  have hIic : IntegrableOn (fun x : ℝ ↦ Q.eval x * Real.exp (-P.eval x)) (Iic 0) volume := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    have hm : MeasurableEmbedding (fun x : ℝ ↦ -x) := (Homeomorph.neg ℝ).measurableEmbedding
    rw [hm.integrableOn_map_iff]
    simp only [Function.comp_def, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hIoi_neg
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

/-- **Polynomial-exponential `W^{1,1}(ℝ)` family**: for every real polynomial `P` of even degree
`≥ 2` with strictly positive leading coefficient, `x ↦ exp (-P(x))` belongs to `W^{1,1}(ℝ)`. -/
def realLineExpNegPoly (P : Polynomial ℝ) (hdeg : 2 ≤ P.natDegree) (heven : Even P.natDegree)
    (hlead : 0 < P.leadingCoeff) : W1p (volume : Measure ℝ) ⊤ 1 :=
  ofWholeLineFTCDeriv
    (f := fun x : ℝ ↦ Real.exp (-P.eval x))
    (g := fun x : ℝ ↦ -(P.derivative.eval x) * Real.exp (-P.eval x))
    (Real.continuous_exp.comp (continuous_neg.comp P.continuous))
    (by
      simpa only [eval_one, one_mul] using
        integrable_poly_mul_exp_neg_poly (Q := 1) hdeg heven hlead)
    (by
      simpa only [eval_neg, neg_mul] using
        integrable_poly_mul_exp_neg_poly (Q := -P.derivative) hdeg heven hlead)
    fun x _ ↦ by
      have hd := ((P.hasDerivAt x).fun_neg).exp
      convert hd using 1
      ring

/-- Pointwise evaluation of `realLineExpNegPoly` at every `x : ℝ`. -/
theorem wholeLineEval_realLineExpNegPoly (P : Polynomial ℝ) (hdeg : 2 ≤ P.natDegree)
    (heven : Even P.natDegree) (hlead : 0 < P.leadingCoeff) (x : ℝ) :
    wholeLineEval (realLineExpNegPoly P hdeg heven hlead) x = Real.exp (-P.eval x) := by
  unfold realLineExpNegPoly
  exact wholeLineEval_ofWholeLineFTCDeriv _ _ _ _ x

/-- Weak gradient of `realLineExpNegPoly`: `-P'(x) exp (-P(x))` almost everywhere on `ℝ`. -/
theorem gradient_realLineExpNegPoly_ae (P : Polynomial ℝ) (hdeg : 2 ≤ P.natDegree)
    (heven : Even P.natDegree) (hlead : 0 < P.leadingCoeff) :
    (gradient (realLineExpNegPoly P hdeg heven hlead) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ -(P.derivative.eval x) * Real.exp (-P.eval x) := by
  unfold realLineExpNegPoly
  exact gradient_ofWholeLineFTCDeriv_ae _ _ _ _

/-- Every member `realLineExpNegPoly` is nonzero in `W^{1,1}(ℝ)`. -/
theorem realLineExpNegPoly_ne_zero (P : Polynomial ℝ) (hdeg : 2 ≤ P.natDegree)
    (heven : Even P.natDegree) (hlead : 0 < P.leadingCoeff) :
    realLineExpNegPoly P hdeg heven hlead ≠ 0 := fun h ↦ by
  have hev := congrArg (fun u ↦ wholeLineEval u 0) h
  rw [wholeLineEval_realLineExpNegPoly, wholeLineEval_zero] at hev
  exact (Real.exp_pos _).ne' hev

/-- **Whole-line `W^{1,1}(ℝ)` Gaussian witness** `x ↦ exp (-x^2)`. -/
def realLineGaussianW11 : W1p (volume : Measure ℝ) ⊤ 1 :=
  realLineExpNegPoly (Polynomial.X ^ 2) (by simp) (by simp) (by simp)

/-- Pointwise evaluation of `realLineGaussianW11` at every `x : ℝ`. -/
theorem wholeLineEval_realLineGaussianW11 (x : ℝ) :
    wholeLineEval realLineGaussianW11 x = Real.exp (-x ^ 2) := by
  unfold realLineGaussianW11
  rw [wholeLineEval_realLineExpNegPoly]
  simp only [eval_pow, eval_X]

/-- Weak gradient of `realLineGaussianW11`: `-2 x exp (-x^2)` almost everywhere on `ℝ`. -/
theorem gradient_realLineGaussianW11_ae :
    (gradient realLineGaussianW11 : ℝ → ℝ) =ᵐ[volume] fun x ↦ -2 * x * Real.exp (-x ^ 2) := by
  unfold realLineGaussianW11
  filter_upwards [gradient_realLineExpNegPoly_ae (Polynomial.X ^ 2) _ _ _] with x hx
  rw [hx]
  simp only [derivative_X_pow, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, eval_mul,
    eval_C, eval_X, eval_pow]
  ring

/-- `realLineGaussianW11` is nonzero in `W^{1,1}(ℝ)`. -/
theorem realLineGaussianW11_ne_zero : realLineGaussianW11 ≠ 0 := by
  unfold realLineGaussianW11
  exact realLineExpNegPoly_ne_zero (Polynomial.X ^ 2) _ _ _

/-- The total integral of `realLineGaussianW11` over `ℝ` equals `√π`. -/
theorem integral_realLineGaussianW11_eq :
    ∫ x : ℝ, wholeLineEval realLineGaussianW11 x = Real.sqrt Real.pi := by
  simp_rw [wholeLineEval_realLineGaussianW11]
  simpa only [neg_one_mul, div_one] using integral_gaussian (1 : ℝ)

private lemma contDiff_one_add_sq_neg_half :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ (1 + x ^ 2) ^ (-(1 / 2 : ℝ))) :=
  (contDiff_const.add (contDiff_id.pow 2)).rpow_const_of_ne fun x ↦ by positivity

private lemma tendsto_one_add_sq_neg_half_atTop :
    Tendsto (fun x : ℝ ↦ (1 + x ^ 2) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
  have hbase : Tendsto (fun x : ℝ ↦ 1 + x ^ 2) atTop atTop :=
    tendsto_atTop_mono (f := fun x : ℝ ↦ x ^ 2) (g := fun x : ℝ ↦ 1 + x ^ 2)
      (fun x ↦ by linarith) (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hbase

private lemma tendsto_one_add_sq_neg_half_atBot :
    Tendsto (fun x : ℝ ↦ (1 + x ^ 2) ^ (-(1 / 2 : ℝ))) atBot (𝓝 0) := by
  have hsq : Tendsto (fun x : ℝ ↦ x ^ 2) atBot atTop := by
    simpa only [Function.comp_def, neg_sq] using
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_neg_atBot_atTop (G := ℝ))
  have hbase : Tendsto (fun x : ℝ ↦ 1 + x ^ 2) atBot atTop :=
    tendsto_atTop_mono (f := fun x : ℝ ↦ x ^ 2) (g := fun x : ℝ ↦ 1 + x ^ 2)
      (fun x ↦ by linarith) hsq
  exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hbase

private lemma integrable_deriv_one_add_sq_neg_half :
    Integrable (deriv fun x : ℝ ↦ (1 + x ^ 2) ^ (-(1 / 2 : ℝ))) volume := by
  have hd : ∀ x : ℝ,
      deriv (fun t : ℝ ↦ (1 + t ^ 2) ^ (-(1 / 2 : ℝ))) x =
        -(x * (1 + x ^ 2) ^ (-(3 / 2 : ℝ))) := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add 1
    have h2 := (h1.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (by positivity))).deriv
    rw [h2, show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]
    ring
  have hd' : deriv (fun t : ℝ ↦ (1 + t ^ 2) ^ (-(1 / 2 : ℝ))) =
      fun x ↦ -(x * (1 + x ^ 2) ^ (-(3 / 2 : ℝ))) := funext hd
  rw [hd']
  refine integrable_inv_one_add_sq.mono'
    ((contDiff_one_add_sq_neg_half.continuous_deriv le_top |>.congr fun x ↦ hd x)
      |>.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
  have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
  have hx_le : |x| ≤ (1 + x ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_sq_eq_abs, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow (sq_nonneg x) (le_add_of_nonneg_left zero_le_one) (by norm_num)
  calc |x| * (1 + x ^ 2) ^ (-(3 / 2 : ℝ))
      ≤ (1 + x ^ 2) ^ (1 / 2 : ℝ) * (1 + x ^ 2) ^ (-(3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hx_le (Real.rpow_nonneg hpos.le _)
    _ = (1 + x ^ 2)⁻¹ := by
        rw [← Real.rpow_add hpos, ← Real.rpow_neg_one]
        congr 1; norm_num

private lemma not_integrable_one_add_sq_neg_half :
    ¬ Integrable (fun x : ℝ ↦ (1 + x ^ 2) ^ (-(1 / 2 : ℝ))) volume := by
  intro hint
  have hIoi : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Ioi 1) volume := by
    refine (hint.integrableOn.const_mul (2 ^ (1 / 2 : ℝ))).mono'
      ((measurable_id.pow_const (-1 : ℝ)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : (1 : ℝ) < x := hx
    have hx0 : 0 < x := zero_lt_one.trans hx1
    have hle : 1 + x ^ 2 ≤ 2 * x ^ 2 := by nlinarith
    have hrpow : (2 * x ^ 2) ^ (-(1 / 2 : ℝ)) ≤ (1 + x ^ 2) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hle (by norm_num)
    have hsplit : (2 * x ^ 2) ^ (-(1 / 2 : ℝ)) = 2 ^ (-(1 / 2 : ℝ)) * x ^ (-1 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (sq_nonneg x), ← Real.rpow_natCast x 2,
        ← Real.rpow_mul hx0.le]
      norm_num
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
    calc x ^ (-1 : ℝ)
        = 2 ^ (1 / 2 : ℝ) * (2 ^ (-(1 / 2 : ℝ)) * x ^ (-1 : ℝ)) := by
          rw [← mul_assoc, ← Real.rpow_add zero_lt_two]; norm_num
      _ = 2 ^ (1 / 2 : ℝ) * (2 * x ^ 2) ^ (-(1 / 2 : ℝ)) := by rw [hsplit]
      _ ≤ 2 ^ (1 / 2 : ℝ) * (1 + x ^ 2) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg zero_le_two _)
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := 1) (s := -1) le_rfl hIoi

/-- **Non-membership in `W^{1,1}(ℝ)`**: although `x ↦ (1 + x^2)^{-1/2}` is smooth, vanishes at
`±∞`, and has an `L^1(ℝ)` derivative, it does not represent any element of `W^{1,1}(ℝ)`. -/
theorem not_exists_w11_one_add_sq_neg_half :
    ¬ ∃ u : W1p (volume : Measure ℝ) ⊤ 1,
      (value u : ℝ → ℝ) =ᵐ[volume] fun x : ℝ ↦ (1 + x ^ 2) ^ (-(1 / 2 : ℝ)) := by
  rintro ⟨u, hu⟩
  exact not_integrable_one_add_sq_neg_half ((integrable_value_w11 u).congr hu)

/-- **Witness to non-membership in `W^{1,1}(ℝ)`**: there exists `h : ℝ → ℝ` that is `C^∞` on
`ℝ`, vanishes at `±∞`, and has an `L^1(ℝ)` derivative, yet does not represent any element of
`W^{1,1}(ℝ)`. -/
theorem exists_smooth_vanishing_integrable_deriv_not_w11 :
    ∃ h : ℝ → ℝ, ContDiff ℝ ⊤ h ∧ Tendsto h atTop (𝓝 0) ∧ Tendsto h atBot (𝓝 0) ∧
      Integrable (deriv h) volume ∧
      ¬ ∃ u : W1p (volume : Measure ℝ) ⊤ 1, (value u : ℝ → ℝ) =ᵐ[volume] h :=
  ⟨fun x : ℝ ↦ (1 + x ^ 2) ^ (-(1 / 2 : ℝ)), contDiff_one_add_sq_neg_half,
    tendsto_one_add_sq_neg_half_atTop, tendsto_one_add_sq_neg_half_atBot,
    integrable_deriv_one_add_sq_neg_half, not_exists_w11_one_add_sq_neg_half⟩

end Witnesses

end TauCeti.W1p
