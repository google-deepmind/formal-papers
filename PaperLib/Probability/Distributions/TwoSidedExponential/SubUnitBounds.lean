/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Distributions.TwoSidedExponential.Crossings
public import PaperLib.Probability.Distributions.TwoSidedExponential.LowMoments
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Two-Sided Exponential Family: Sub-Unit Lower Bound and Large-`t` Domination

Three-crossing half-line moment comparison bridges for the unit-`L₁` normalized two-sided
exponential family `bar E_t`, geometric-mean limit as `p → 0⁺`, the sharp sub-unit lower bound
`expLpConst p ≤ ‖bar E_t‖_p` for `-1 < p ≤ 1` and `t ∈ [0, 1]`, the large-`t` sub-cubic
domination `‖bar E_t‖_p ≤ ‖bar E_1‖_p` for `1 ≤ p ≤ 3` and `t ∈ [1 / 5, 1]`, and an elementary
lower bound on `Gamma (p + 1)` on `[2, 3]`.

## Main declarations

- `ProbabilityTheory.expLpConst_lt_measureLpNorm_of_lt_one`,
  `ProbabilityTheory.expLpConst_le_measureLpNorm_of_le_one`: sharp lower bound
  `expLpConst p ≤ ‖bar E_t‖_p` for `-1 < p ≤ 1` and `t ∈ [0, 1]`.
- `ProbabilityTheory.measureLpNorm_lt_one_of_one_fifth_le`,
  `ProbabilityTheory.measureLpNorm_le_one_of_one_fifth_le`: large-`t` domination
  `‖bar E_t‖_p ≤ ‖bar E_1‖_p` for `1 ≤ p ≤ 3` and `t ∈ [1 / 5, 1]`.

## References

* James Melbourne, Michael Roysdon, Colin Tang, Tomasz Tkocz, *From simplex slicing to sharp
  reverse Hölder inequalities*, arXiv:2505.00944 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Half-Line Three-Crossing Moment Comparisons -/

/-- Strict three-crossing power-moment comparison on `(0, ∞)` with `(+, -, +, -)` pattern. -/
theorem integral_rpow_mul_pos_of_three_signChanges {h : ℝ → ℝ} {p q : ℝ}
    {x : Fin 3 → ℝ} (hq : 2 < q) (hp : p ∉ ({0, 1, q} : Set ℝ))
    (hh : Real.HasSignChangesAtOnIoi h 3 x 1)
    (hInt0 : IntegrableOn h (Ioi 0))
    (hInt1 : IntegrableOn (fun t ↦ t * h t) (Ioi 0))
    (hIntq : IntegrableOn (fun t ↦ t ^ q * h t) (Ioi 0))
    (hIntp : IntegrableOn (fun t ↦ t ^ p * h t) (Ioi 0))
    (hz0 : ∫ t in Ioi 0, h t = 0)
    (hz1 : ∫ t in Ioi 0, t * h t = 0)
    (hzq : ∫ t in Ioi 0, t ^ q * h t = 0) :
    ((p < 0 ∨ (1 < p ∧ p < q)) → 0 < ∫ t in Ioi 0, t ^ p * h t) ∧
      (((0 < p ∧ p < 1) ∨ q < p) → ∫ t in Ioi 0, t ^ p * h t < 0) := by
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hp
  rcases hp with ⟨hp0, hp1, hpq⟩
  obtain ⟨α, β, γ, _, _, hpat_pos, hpat_neg⟩ :=
    Real.exists_power_poly_signChanges hq hp0 hp1 hpq hh.2.1 hh.2.2.1
  let g : ℝ → ℝ := fun t ↦ t ^ p - (α + β * t + γ * t ^ q)
  have hprod_eq : (fun t ↦ g t * h t) =
      fun t ↦ t ^ p * h t - (α * h t + (β * (t * h t) + γ * (t ^ q * h t))) := by
    ext t
    simp [g]
    ring
  have hInt_tail : IntegrableOn (fun t ↦ β * (t * h t) + γ * (t ^ q * h t)) (Ioi 0) :=
    (hInt1.const_mul β).fun_add (hIntq.const_mul γ)
  have hInt_sum : IntegrableOn (fun t ↦ α * h t + (β * (t * h t) + γ * (t ^ q * h t))) (Ioi 0) :=
    (hInt0.const_mul α).fun_add hInt_tail
  have hInt_gh : IntegrableOn (fun t ↦ g t * h t) (Ioi 0) := by
    rw [hprod_eq]
    exact hIntp.sub hInt_sum
  have hint_gh : ∫ t in Ioi 0, g t * h t = ∫ t in Ioi 0, t ^ p * h t := by
    rw [hprod_eq, integral_sub hIntp hInt_sum,
      integral_add (hInt0.const_mul α) hInt_tail,
      integral_add (hInt1.const_mul β) (hIntq.const_mul γ),
      integral_const_mul, integral_const_mul, integral_const_mul, hz0, hz1, hzq]
    ring
  refine ⟨fun hp_range ↦ ?_, fun hp_range ↦ ?_⟩
  · have hlt := Real.integral_mul_pos_of_hasSignChangesAtOnIoi hInt_gh (hpat_pos hp_range) hh rfl
    rwa [hint_gh] at hlt
  · have hlt := Real.integral_mul_neg_of_hasSignChangesAtOnIoi hInt_gh (hpat_neg hp_range) hh rfl
    rwa [hint_gh] at hlt

/-- Integrability of `x ↦ x ^ r * (f_u(x) - f_v(x))` on `(0, ∞)` for `u, v ∈ [0, 1]` and
`-1 < r`. -/
theorem integrableOn_mul_sub_rpow_Ioi {u v r : ℝ} (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1)
    (hr : -1 < r) :
    IntegrableOn (fun x : ℝ ↦
      x ^ r * (normTwoSidedExpAbsPDFReal u x - normTwoSidedExpAbsPDFReal v x)) (Ioi 0) := by
  have h1 : IntegrableOn (fun x : ℝ ↦ normTwoSidedExpAbsPDFReal u x * x ^ r) (Ioi 0) :=
    integrableOn_normTwoSidedExpAbsPDFReal_mul_rpow_Ioi hu hr
  have h2 : IntegrableOn (fun x : ℝ ↦ normTwoSidedExpAbsPDFReal v x * x ^ r) (Ioi 0) :=
    integrableOn_normTwoSidedExpAbsPDFReal_mul_rpow_Ioi hv hr
  have hfn : (fun x : ℝ ↦
      x ^ r * (normTwoSidedExpAbsPDFReal u x - normTwoSidedExpAbsPDFReal v x)) =
      fun x : ℝ ↦
        normTwoSidedExpAbsPDFReal u x * x ^ r - normTwoSidedExpAbsPDFReal v x * x ^ r := by
    ext x
    ring
  rw [hfn]
  exact h1.sub h2

/-- Integral identity `∫ x in Ioi 0, x ^ r * (f_u(x) - f_v(x)) = E|bar E_u|^r - E|bar E_v|^r`
for `u, v ∈ [0, 1]` and `-1 < r`. -/
theorem integral_mul_sub_rpow_Ioi_eq {u v r : ℝ} (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1)
    (hr : -1 < r) :
    ∫ x in Ioi 0, x ^ r * (normTwoSidedExpAbsPDFReal u x - normTwoSidedExpAbsPDFReal v x) =
      ∫ x, |x| ^ r ∂normTwoSidedExpMeasure u - ∫ x, |x| ^ r ∂normTwoSidedExpMeasure v := by
  have h1 := integrableOn_normTwoSidedExpAbsPDFReal_mul_rpow_Ioi hu hr
  have h2 := integrableOn_normTwoSidedExpAbsPDFReal_mul_rpow_Ioi hv hr
  have hfn : (fun x : ℝ ↦
      x ^ r * (normTwoSidedExpAbsPDFReal u x - normTwoSidedExpAbsPDFReal v x)) =
      fun x : ℝ ↦
        normTwoSidedExpAbsPDFReal u x * x ^ r - normTwoSidedExpAbsPDFReal v x * x ^ r := by
    ext x
    ring
  rw [hfn, integral_sub h1 h2, integral_Ioi_normTwoSidedExpAbsPDFReal_mul_rpow hu hr,
    integral_Ioi_normTwoSidedExpAbsPDFReal_mul_rpow hv hr]

/-- Strict moment comparison between `bar E_1` and `bar E_t` (`t ∈ (0, 1)`) from equality at a
crossing exponent `q > 2`. -/
theorem integral_abs_rpow_normTwoSidedExpMeasure_lt_of_one_sub {t q p : ℝ}
    (ht : t ∈ Ioo 0 1) (hq : 2 < q) (hp_gt : -1 < p) (hp_ne : p ∉ ({0, 1, q} : Set ℝ))
    (hq_eq : ∫ x, |x| ^ q ∂normTwoSidedExpMeasure 1 = ∫ x, |x| ^ q ∂normTwoSidedExpMeasure t) :
    ((p < 0 ∨ (1 < p ∧ p < q)) →
        ∫ x, |x| ^ p ∂normTwoSidedExpMeasure t < ∫ x, |x| ^ p ∂normTwoSidedExpMeasure 1) ∧
      (((0 < p ∧ p < 1) ∨ q < p) →
        ∫ x, |x| ^ p ∂normTwoSidedExpMeasure 1 < ∫ x, |x| ^ p ∂normTwoSidedExpMeasure t) := by
  obtain ⟨x, hx⟩ := hasSignChangesOnIoi_normTwoSidedExpAbsPDFReal_one_sub ht
  have h1_mem : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have ht_mem : t ∈ Icc 0 1 := Ioo_subset_Icc_self ht
  let d : ℝ → ℝ := fun y ↦ normTwoSidedExpAbsPDFReal 1 y - normTwoSidedExpAbsPDFReal t y
  have h1_0 : IntegrableOn (normTwoSidedExpAbsPDFReal 1) (Ioi 0) :=
    (integrableOn_normTwoSidedExpAbsPDFReal_mul_rpow_Ioi h1_mem
      (by norm_num : (-1 : ℝ) < 0)).congr_fun
      (fun y _ ↦ by dsimp only; rw [Real.rpow_zero, mul_one]) measurableSet_Ioi
  have ht_0 : IntegrableOn (normTwoSidedExpAbsPDFReal t) (Ioi 0) :=
    (integrableOn_normTwoSidedExpAbsPDFReal_mul_rpow_Ioi ht_mem
      (by norm_num : (-1 : ℝ) < 0)).congr_fun
      (fun y _ ↦ by dsimp only; rw [Real.rpow_zero, mul_one]) measurableSet_Ioi
  have h1_1 : IntegrableOn (fun y ↦ normTwoSidedExpAbsPDFReal 1 y * y) (Ioi 0) :=
    (integrableOn_normTwoSidedExpAbsPDFReal_mul_rpow_Ioi h1_mem
      (by norm_num : (-1 : ℝ) < 1)).congr_fun
      (fun y _ ↦ by dsimp only; rw [Real.rpow_one]) measurableSet_Ioi
  have ht_1 : IntegrableOn (fun y ↦ normTwoSidedExpAbsPDFReal t y * y) (Ioi 0) :=
    (integrableOn_normTwoSidedExpAbsPDFReal_mul_rpow_Ioi ht_mem
      (by norm_num : (-1 : ℝ) < 1)).congr_fun
      (fun y _ ↦ by dsimp only; rw [Real.rpow_one]) measurableSet_Ioi
  have hInt0 : IntegrableOn d (Ioi 0) := h1_0.sub ht_0
  have hfn1 : (fun y ↦ y * d y) =
      fun y ↦ normTwoSidedExpAbsPDFReal 1 y * y - normTwoSidedExpAbsPDFReal t y * y := by
    ext y
    simp only [d]
    ring
  have hInt1 : IntegrableOn (fun y ↦ y * d y) (Ioi 0) := by
    rw [hfn1]
    exact h1_1.sub ht_1
  have hIntq : IntegrableOn (fun y ↦ y ^ q * d y) (Ioi 0) :=
    integrableOn_mul_sub_rpow_Ioi h1_mem ht_mem (by linarith)
  have hIntp : IntegrableOn (fun y ↦ y ^ p * d y) (Ioi 0) :=
    integrableOn_mul_sub_rpow_Ioi h1_mem ht_mem hp_gt
  have hz0 : ∫ y in Ioi 0, d y = 0 := by
    rw [integral_sub h1_0 ht_0, integral_Ioi_normTwoSidedExpAbsPDFReal_eq_one h1_mem,
      integral_Ioi_normTwoSidedExpAbsPDFReal_eq_one ht_mem, sub_self]
  have hz1 : ∫ y in Ioi 0, y * d y = 0 := by
    rw [hfn1, integral_sub h1_1 ht_1, integral_Ioi_mul_normTwoSidedExpAbsPDFReal_eq_one h1_mem,
      integral_Ioi_mul_normTwoSidedExpAbsPDFReal_eq_one ht_mem, sub_self]
  have hzq : ∫ y in Ioi 0, y ^ q * d y = 0 := by
    rw [integral_mul_sub_rpow_Ioi_eq h1_mem ht_mem (by linarith), hq_eq, sub_self]
  have hmain := integral_rpow_mul_pos_of_three_signChanges hq hp_ne hx hInt0 hInt1 hIntq hIntp
    hz0 hz1 hzq
  rw [integral_mul_sub_rpow_Ioi_eq h1_mem ht_mem hp_gt] at hmain
  exact ⟨fun hp_r ↦ sub_pos.mp (hmain.1 hp_r), fun hp_r ↦ sub_neg.mp (hmain.2 hp_r)⟩

/-- Weak moment comparison between `bar E_t` (`t ∈ (0, 1)`) and `bar E_0` from equality at a
crossing exponent `q > 2`. -/
theorem integral_abs_rpow_normTwoSidedExpMeasure_le_of_sub_zero {t q p : ℝ}
    (ht : t ∈ Ioo 0 1) (hq : 2 < q) (hp_gt : -1 < p) (hp_ne : p ∉ ({0, 1, q} : Set ℝ))
    (hq_eq : ∫ x, |x| ^ q ∂normTwoSidedExpMeasure t = ∫ x, |x| ^ q ∂normTwoSidedExpMeasure 0) :
    ((p < 0 ∨ (1 < p ∧ p < q)) →
        ∫ x, |x| ^ p ∂normTwoSidedExpMeasure 0 ≤ ∫ x, |x| ^ p ∂normTwoSidedExpMeasure t) ∧
      (((0 < p ∧ p < 1) ∨ q < p) →
        ∫ x, |x| ^ p ∂normTwoSidedExpMeasure t ≤ ∫ x, |x| ^ p ∂normTwoSidedExpMeasure 0) := by
  obtain ⟨x, hx⟩ := hasSignChangesOnIoi_normTwoSidedExpAbsPDFReal_sub_zero ht
  have h0_mem : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have ht_mem : t ∈ Icc 0 1 := Ioo_subset_Icc_self ht
  let d : ℝ → ℝ := fun y ↦ normTwoSidedExpAbsPDFReal t y - normTwoSidedExpAbsPDFReal 0 y
  have ht_0 : IntegrableOn (normTwoSidedExpAbsPDFReal t) (Ioi 0) :=
    (integrableOn_normTwoSidedExpAbsPDFReal_mul_rpow_Ioi ht_mem
      (by norm_num : (-1 : ℝ) < 0)).congr_fun
      (fun y _ ↦ by dsimp only; rw [Real.rpow_zero, mul_one]) measurableSet_Ioi
  have h0_0 : IntegrableOn (normTwoSidedExpAbsPDFReal 0) (Ioi 0) :=
    (integrableOn_normTwoSidedExpAbsPDFReal_mul_rpow_Ioi h0_mem
      (by norm_num : (-1 : ℝ) < 0)).congr_fun
      (fun y _ ↦ by dsimp only; rw [Real.rpow_zero, mul_one]) measurableSet_Ioi
  have ht_1 : IntegrableOn (fun y ↦ normTwoSidedExpAbsPDFReal t y * y) (Ioi 0) :=
    (integrableOn_normTwoSidedExpAbsPDFReal_mul_rpow_Ioi ht_mem
      (by norm_num : (-1 : ℝ) < 1)).congr_fun
      (fun y _ ↦ by dsimp only; rw [Real.rpow_one]) measurableSet_Ioi
  have h0_1 : IntegrableOn (fun y ↦ normTwoSidedExpAbsPDFReal 0 y * y) (Ioi 0) :=
    (integrableOn_normTwoSidedExpAbsPDFReal_mul_rpow_Ioi h0_mem
      (by norm_num : (-1 : ℝ) < 1)).congr_fun
      (fun y _ ↦ by dsimp only; rw [Real.rpow_one]) measurableSet_Ioi
  have hInt0 : IntegrableOn d (Ioi 0) := ht_0.sub h0_0
  have hfn1 : (fun y ↦ y * d y) =
      fun y ↦ normTwoSidedExpAbsPDFReal t y * y - normTwoSidedExpAbsPDFReal 0 y * y := by
    ext y
    simp only [d]
    ring
  have hInt1 : IntegrableOn (fun y ↦ y * d y) (Ioi 0) := by
    rw [hfn1]
    exact ht_1.sub h0_1
  have hIntq : IntegrableOn (fun y ↦ y ^ q * d y) (Ioi 0) :=
    integrableOn_mul_sub_rpow_Ioi ht_mem h0_mem (by linarith)
  have hIntp : IntegrableOn (fun y ↦ y ^ p * d y) (Ioi 0) :=
    integrableOn_mul_sub_rpow_Ioi ht_mem h0_mem hp_gt
  have hz0 : ∫ y in Ioi 0, d y = 0 := by
    rw [integral_sub ht_0 h0_0, integral_Ioi_normTwoSidedExpAbsPDFReal_eq_one ht_mem,
      integral_Ioi_normTwoSidedExpAbsPDFReal_eq_one h0_mem, sub_self]
  have hz1 : ∫ y in Ioi 0, y * d y = 0 := by
    rw [hfn1, integral_sub ht_1 h0_1, integral_Ioi_mul_normTwoSidedExpAbsPDFReal_eq_one ht_mem,
      integral_Ioi_mul_normTwoSidedExpAbsPDFReal_eq_one h0_mem, sub_self]
  have hzq : ∫ y in Ioi 0, y ^ q * d y = 0 := by
    rw [integral_mul_sub_rpow_Ioi_eq ht_mem h0_mem (by linarith), hq_eq, sub_self]
  have hmain := Real.integral_rpow_sub_nonneg_of_three_signChanges hq hp_ne
    hx.hasWeakSignChangesAtOnIoi hInt0 hInt1 hIntq hIntp hz0 hz1 hzq
  rw [integral_mul_sub_rpow_Ioi_eq ht_mem h0_mem hp_gt] at hmain
  exact ⟨fun hp_r ↦ sub_nonneg.mp (hmain.1 hp_r), fun hp_r ↦ sub_nonpos.mp (hmain.2 hp_r)⟩

/-- Convert a strict positive-power moment inequality to a strict `measureLpNorm` inequality. -/
theorem measureLpNorm_lt_of_integral_lt_of_pos {μ ν : Measure ℝ} {p : ℝ} (hp : 0 < p)
    (hμ : 0 ≤ ∫ x, |x| ^ p ∂μ) (hlt : ∫ x, |x| ^ p ∂μ < ∫ x, |x| ^ p ∂ν) :
    measureLpNorm μ p < measureLpNorm ν p := by
  rw [measureLpNorm_of_ne_zero _ hp.ne', measureLpNorm_of_ne_zero _ hp.ne']
  exact Real.rpow_lt_rpow hμ hlt (one_div_pos.mpr hp)

/-- Convert a strict negative-power moment inequality to a strict reversed `measureLpNorm`
inequality. -/
theorem measureLpNorm_lt_of_integral_lt_of_neg {μ ν : Measure ℝ} {p : ℝ} (hp : p < 0)
    (hμ : 0 < ∫ x, |x| ^ p ∂μ) (hlt : ∫ x, |x| ^ p ∂μ < ∫ x, |x| ^ p ∂ν) :
    measureLpNorm ν p < measureLpNorm μ p := by
  rw [measureLpNorm_of_ne_zero _ hp.ne, measureLpNorm_of_ne_zero _ hp.ne]
  exact Real.rpow_lt_rpow_of_neg hμ hlt (one_div_neg.mpr hp)

/-- Convert a strict positive-power `measureLpNorm` inequality on `bar E_u` and `bar E_v`
to a strict inequality of `p`-th absolute moments. -/
theorem integral_abs_rpow_le_of_measureLpNorm_lt {u v p : ℝ} (hp : 0 < p)
    (hlt : measureLpNorm (normTwoSidedExpMeasure u) p <
      measureLpNorm (normTwoSidedExpMeasure v) p) :
    ∫ x, |x| ^ p ∂normTwoSidedExpMeasure u < ∫ x, |x| ^ p ∂normTwoSidedExpMeasure v := by
  rw [measureLpNorm_of_ne_zero _ hp.ne', measureLpNorm_of_ne_zero _ hp.ne'] at hlt
  have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg
    (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) _) _) hlt hp
  rwa [← Real.rpow_mul (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) _),
    ← Real.rpow_mul (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) _),
    one_div_mul_cancel hp.ne', Real.rpow_one, Real.rpow_one] at hpow

/-- Existence of a crossing exponent `q ∈ [q₀, 4]` where `E|bar E_1|^q = E|bar E_t|^q` for
`t ∈ (0, 1)`. -/
theorem exists_crossing_exp_one_eq_of_lt_four {t q₀ : ℝ} (ht : t ∈ Ioo 0 1)
    (hq₀ : 2 ≤ q₀) (hq₀4 : q₀ < 4)
    (hle : ∫ x, |x| ^ q₀ ∂normTwoSidedExpMeasure t ≤ ∫ x, |x| ^ q₀ ∂normTwoSidedExpMeasure 1) :
    ∃ q ∈ Icc q₀ 4,
      ∫ x, |x| ^ q ∂normTwoSidedExpMeasure 1 = ∫ x, |x| ^ q ∂normTwoSidedExpMeasure t := by
  have h1_mem : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have ht_mem : t ∈ Icc 0 1 := Ioo_subset_Icc_self ht
  let φ : ℝ → ℝ := fun q ↦
    ∫ x, |x| ^ q ∂normTwoSidedExpMeasure 1 - ∫ x, |x| ^ q ∂normTwoSidedExpMeasure t
  have hφ_cont : ContinuousOn φ (Icc q₀ 4) :=
    (continuousOn_integral_abs_rpow_normTwoSidedExpMeasure_exp h1_mem (by linarith) hq₀4.le).sub
      (continuousOn_integral_abs_rpow_normTwoSidedExpMeasure_exp ht_mem (by linarith) hq₀4.le)
  have hφ_q₀ : 0 ≤ φ q₀ := sub_nonneg.mpr hle
  have hφ_4 : φ 4 < 0 := by
    have h4 := integral_abs_rpow_le_of_measureLpNorm_lt (by norm_num : (0 : ℝ) < 4)
      (strictAntiOn_measureLpNorm_four ht_mem h1_mem ht.2)
    exact sub_neg.mpr h4
  obtain ⟨q, hq_mem, hq_eq⟩ := intermediate_value_Icc' hq₀4.le hφ_cont ⟨hφ_4.le, hφ_q₀⟩
  exact ⟨q, hq_mem, sub_eq_zero.mp hq_eq⟩

/-! ### Sub-Unit Exponent Lower Bound (`-1 < p ≤ 1`) -/

private lemma integral_abs_rpow_normTwoSidedExpMeasure_pos {t p : ℝ}
    (ht : t ∈ Icc 0 1) (hp : -1 < p) :
    0 < ∫ x, |x| ^ p ∂normTwoSidedExpMeasure t := by
  rw [← integral_Ioi_normTwoSidedExpAbsPDFReal_mul_rpow ht hp]
  by_contra hle
  have hle0 : ∫ x in Ioi 0, normTwoSidedExpAbsPDFReal t x * x ^ p = 0 :=
    le_antisymm (not_lt.mp hle) (setIntegral_nonneg measurableSet_Ioi fun x hx ↦
      mul_nonneg (normTwoSidedExpAbsPDFReal_nonneg t x) (Real.rpow_nonneg hx.le _))
  have hae : ∀ᵐ x ∂volume.restrict (Ioi 0), normTwoSidedExpAbsPDFReal t x * x ^ p = 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae ?_
      (integrableOn_normTwoSidedExpAbsPDFReal_mul_rpow_Ioi ht hp)).mp hle0
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun x hx ↦
      mul_nonneg (normTwoSidedExpAbsPDFReal_nonneg t x) (Real.rpow_nonneg (mem_Ioi.mp hx).le _)
  rw [ae_restrict_iff' measurableSet_Ioi] at hae
  have hzero : ∀ᵐ x ∂volume.restrict (Ioi 0), normTwoSidedExpAbsPDFReal t x = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine hae.mono fun x hx hx0 ↦ ?_
    exact (mul_eq_zero.mp (hx hx0)).resolve_right (Real.rpow_pos_of_pos (mem_Ioi.mp hx0) p).ne'
  have hint1 := integral_Ioi_normTwoSidedExpAbsPDFReal_eq_one ht
  rw [integral_congr_ae hzero, integral_zero] at hint1
  norm_num at hint1

private lemma expLpConst_lt_measureLpNorm_of_lt_one_Ioo {t p : ℝ}
    (ht : t ∈ Ioo 0 1) (hp : p ∈ Ioo (-1 : ℝ) 1) (hp0 : p ≠ 0) :
    expLpConst p < measureLpNorm (normTwoSidedExpMeasure t) p := by
  have h1_mem : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have ht_mem : t ∈ Icc 0 1 := Ioo_subset_Icc_self ht
  rw [← measureLpNorm_normTwoSidedExpMeasure_one hp.1]
  have h2 := integral_abs_rpow_le_of_measureLpNorm_lt (by norm_num : (0 : ℝ) < 2)
    (strictMonoOn_measureLpNorm_two ht_mem h1_mem ht.2)
  obtain ⟨q, hq_mem, hq_eq⟩ := exists_crossing_exp_one_eq_of_lt_four ht le_rfl (by norm_num) h2.le
  have hq_gt2 : 2 < q := lt_of_le_of_ne hq_mem.1 fun heq ↦ by
    rw [← heq] at hq_eq
    exact h2.ne hq_eq.symm
  have hp_ne : p ∉ ({0, 1, q} : Set ℝ) := by
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨hp0, hp.2.ne, by linarith [hp.2]⟩
  have hcmp := integral_abs_rpow_normTwoSidedExpMeasure_lt_of_one_sub ht hq_gt2 hp.1 hp_ne hq_eq
  rcases lt_or_gt_of_ne hp0 with hp_neg | hp_pos
  · have hlt := hcmp.1 (Or.inl hp_neg)
    exact measureLpNorm_lt_of_integral_lt_of_neg hp_neg
      (integral_abs_rpow_normTwoSidedExpMeasure_pos ht_mem hp.1) hlt
  · have hlt := hcmp.2 (Or.inl ⟨hp_pos, hp.2⟩)
    exact measureLpNorm_lt_of_integral_lt_of_pos hp_pos
      (integral_abs_rpow_normTwoSidedExpMeasure_pos h1_mem hp.1).le hlt

private lemma abs_rpow_mul_abs_log_le {u p : ℝ} (hu : 0 < u) (hp : p ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    ‖u ^ p * Real.log u‖ ≤
      4 * (u ^ (-3 / 4 : ℝ) + u ^ (-1 / 4 : ℝ) + u ^ (1 / 4 : ℝ) + u ^ (3 / 4 : ℝ)) := by
  have hlog1 : Real.log u ≤ 4 * u ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu (1 / 4))
    have h2 : Real.log u = 4 * Real.log (u ^ (1 / 4 : ℝ)) := by
      rw [Real.log_rpow hu]
      ring
    linarith
  have hlog2 : -Real.log u ≤ 4 * u ^ (-1 / 4 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (inv_pos.mpr hu) (1 / 4))
    have h2 : -Real.log u = 4 * Real.log ((u⁻¹) ^ (1 / 4 : ℝ)) := by
      rw [Real.log_rpow (inv_pos.mpr hu), Real.log_inv]
      ring
    have h3 : (u⁻¹) ^ (1 / 4 : ℝ) = u ^ (-1 / 4 : ℝ) := by
      rw [Real.inv_rpow hu.le, ← Real.rpow_neg hu.le]
      norm_num
    linarith
  have habslog : |Real.log u| ≤ 4 * (u ^ (-1 / 4 : ℝ) + u ^ (1 / 4 : ℝ)) :=
    abs_le.mpr ⟨by linarith [Real.rpow_pos_of_pos hu (1 / 4 : ℝ)],
      by linarith [Real.rpow_pos_of_pos hu (-1 / 4 : ℝ)]⟩
  have hpow : u ^ p ≤ u ^ (-1 / 2 : ℝ) + u ^ (1 / 2 : ℝ) := by
    rcases le_total u 1 with hu1 | hu1
    · have hle := Real.rpow_le_rpow_of_exponent_ge hu hu1 hp.1.le
      linarith [Real.rpow_pos_of_pos hu (1 / 2 : ℝ)]
    · have hle := Real.rpow_le_rpow_of_exponent_le hu1 hp.2.le
      linarith [Real.rpow_pos_of_pos hu (-1 / 2 : ℝ)]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu p)]
  have hmul : u ^ p * |Real.log u| ≤
      (u ^ (-1 / 2 : ℝ) + u ^ (1 / 2 : ℝ)) * (4 * (u ^ (-1 / 4 : ℝ) + u ^ (1 / 4 : ℝ))) :=
    mul_le_mul hpow habslog (abs_nonneg _)
      (add_pos (Real.rpow_pos_of_pos hu _) (Real.rpow_pos_of_pos hu _)).le
  have hr1 : u ^ (-1 / 2 : ℝ) * u ^ (-1 / 4 : ℝ) = u ^ (-3 / 4 : ℝ) := by
    rw [← Real.rpow_add hu]
    norm_num
  have hr2 : u ^ (-1 / 2 : ℝ) * u ^ (1 / 4 : ℝ) = u ^ (-1 / 4 : ℝ) := by
    rw [← Real.rpow_add hu]
    norm_num
  have hr3 : u ^ (1 / 2 : ℝ) * u ^ (-1 / 4 : ℝ) = u ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hu]
    norm_num
  have hr4 : u ^ (1 / 2 : ℝ) * u ^ (1 / 4 : ℝ) = u ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hu]
    norm_num
  calc u ^ p * |Real.log u|
      ≤ (u ^ (-1 / 2 : ℝ) + u ^ (1 / 2 : ℝ)) * (4 * (u ^ (-1 / 4 : ℝ) + u ^ (1 / 4 : ℝ))) := hmul
    _ = 4 * (u ^ (-1 / 2 : ℝ) * u ^ (-1 / 4 : ℝ) + u ^ (-1 / 2 : ℝ) * u ^ (1 / 4 : ℝ) +
          u ^ (1 / 2 : ℝ) * u ^ (-1 / 4 : ℝ) + u ^ (1 / 2 : ℝ) * u ^ (1 / 4 : ℝ)) := by ring
    _ = 4 * (u ^ (-3 / 4 : ℝ) + u ^ (-1 / 4 : ℝ) + u ^ (1 / 4 : ℝ) + u ^ (3 / 4 : ℝ)) := by
        rw [hr1, hr2, hr3, hr4]

private lemma normTwoSidedExpMeasure_singleton_zero {t : ℝ} (ht : 0 ≤ t) :
    normTwoSidedExpMeasure t {0} = 0 := by
  have h0 : normTwoSidedExpMeasure t {0} = ((normTwoSidedExpMeasure t).map abs) {0} := by
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton 0)]
    congr 1
    ext x
    simp
  rw [h0, map_abs_normTwoSidedExpMeasure_eq_withDensity ht,
    withDensity_apply _ (measurableSet_singleton 0)]
  exact setLIntegral_measure_zero (s := ({0} : Set ℝ)) _ (measure_singleton 0)

private lemma tendsto_measureLpNorm_nhdsWithin_zero {t : ℝ} (ht : t ∈ Icc 0 1) :
    Tendsto (fun p : ℝ ↦ measureLpNorm (normTwoSidedExpMeasure t) p)
      (nhdsWithin 0 (Ioi 0)) (nhds (measureLpNorm (normTwoSidedExpMeasure t) 0)) := by
  let μ := normTwoSidedExpMeasure t
  have hae0 : ∀ᵐ x ∂μ, x ≠ 0 :=
    ae_iff.mpr (by simpa using normTwoSidedExpMeasure_singleton_zero ht.1)
  have hb_int : Integrable (fun x : ℝ ↦
      4 * (|x| ^ (-3 / 4 : ℝ) + |x| ^ (-1 / 4 : ℝ) + |x| ^ (1 / 4 : ℝ) + |x| ^ (3 / 4 : ℝ))) μ :=
    (((integrable_abs_rpow_normTwoSidedExpMeasure ht (by norm_num)).add
      (integrable_abs_rpow_normTwoSidedExpMeasure ht (by norm_num))).add
      (integrable_abs_rpow_normTwoSidedExpMeasure ht (by norm_num))).add
      (integrable_abs_rpow_normTwoSidedExpMeasure ht (by norm_num)) |>.const_mul 4
  have hF'_meas : AEStronglyMeasurable (fun x : ℝ ↦ |x| ^ (0 : ℝ) * Real.log |x|) μ :=
    ((continuous_abs.measurable.pow_const 0).mul continuous_abs.measurable.log).aestronglyMeasurable
  have hd_pair := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun p x : ℝ ↦ |x| ^ p) (F' := fun p x : ℝ ↦ |x| ^ p * Real.log |x|) (x₀ := (0 : ℝ))
    (s := Metric.ball (0 : ℝ) (1 / 2))
    (Metric.ball_mem_nhds 0 (by norm_num))
    (Filter.Eventually.of_forall fun p ↦
      (continuous_abs.measurable.pow_const p).aestronglyMeasurable)
    (by simp)
    hF'_meas
    (by
      filter_upwards [hae0] with x hx p hp
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hp
      exact abs_rpow_mul_abs_log_le (abs_pos.mpr hx)
        ⟨by linarith [hp.1], by linarith [hp.2]⟩)
    hb_int
    (by
      filter_upwards [hae0] with x hx p _
      have hx_pos : 0 < |x| := abs_pos.mpr hx
      have hfn : (fun q : ℝ ↦ |x| ^ q) = fun q : ℝ ↦ Real.exp (q * Real.log |x|) := by
        ext q
        rw [Real.rpow_def_of_pos hx_pos, mul_comm]
      rw [hfn]
      have hd_exp : HasDerivAt (fun q : ℝ ↦ Real.exp (q * Real.log |x|))
          (Real.exp (p * Real.log |x|) * Real.log |x|) p := by
        have hlin : HasDerivAt (fun q : ℝ ↦ q * Real.log |x|) (Real.log |x|) p := by
          simpa using (hasDerivAt_id' p).mul_const (Real.log |x|)
        exact hlin.exp
      refine hd_exp.congr_deriv ?_
      rw [Real.rpow_def_of_pos hx_pos, mul_comm (Real.log |x|) p, mul_comm])
  have hd1 : HasDerivAt (fun p : ℝ ↦ ∫ x, |x| ^ p ∂μ) (∫ x, Real.log |x| ∂μ) 0 := by
    simpa using hd_pair.2
  have hI0 : ∫ x, |x| ^ (0 : ℝ) ∂μ = 1 := by simp
  have hlog : HasDerivAt (fun p : ℝ ↦ Real.log (∫ x, |x| ^ p ∂μ)) (∫ x, Real.log |x| ∂μ) 0 := by
    have h := hd1.log (by rw [hI0]; exact one_ne_zero)
    simpa [hI0] using h
  have htend_log : Tendsto (fun p : ℝ ↦ (1 / p) * Real.log (∫ x, |x| ^ p ∂μ))
      (nhdsWithin 0 (Ioi 0)) (nhds (∫ x, Real.log |x| ∂μ)) := by
    have hsub : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun y hy h0 ↦ by
      rw [mem_singleton_iff.mp h0] at hy
      exact lt_irrefl 0 hy
    have ht0 := (hasDerivAt_iff_tendsto_slope_zero.mp hlog).mono_left (nhdsWithin_mono 0 hsub)
    refine ht0.congr fun p ↦ ?_
    simp [smul_eq_mul, one_div]
  have htend_exp : Tendsto (fun p : ℝ ↦ Real.exp ((1 / p) * Real.log (∫ x, |x| ^ p ∂μ)))
      (nhdsWithin 0 (Ioi 0)) (nhds (Real.exp (∫ x, Real.log |x| ∂μ))) :=
    (Real.continuous_exp.tendsto _).comp htend_log
  rw [measureLpNorm_zero]
  refine htend_exp.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with p hp
  have hpos : 0 < ∫ x, |x| ^ p ∂μ :=
    integral_abs_rpow_normTwoSidedExpMeasure_pos ht (by linarith [hp.1])
  rw [measureLpNorm_of_ne_zero _ hp.1.ne', Real.rpow_def_of_pos hpos, mul_comm]

/-- For `t ∈ [0, 1)` and `p ∈ (-1, 0) ∪ (0, 1)`, `expLpConst p < ‖bar E_t‖_p`. -/
theorem expLpConst_lt_measureLpNorm_of_lt_one {t p : ℝ}
    (ht : t ∈ Ico 0 1) (hp : p ∈ Ioo (-1 : ℝ) 1) (hp0 : p ≠ 0) :
    expLpConst p < measureLpNorm (normTwoSidedExpMeasure t) p := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · have hhalf_mem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    have hlt := expLpConst_lt_measureLpNorm_of_lt_one_Ioo hhalf_mem hp hp0
    have h2 := integral_abs_rpow_le_of_measureLpNorm_lt (by norm_num : (0 : ℝ) < 2)
      (strictMonoOn_measureLpNorm_two (left_mem_Icc.mpr zero_le_one)
        (Ioo_subset_Icc_self hhalf_mem) (by norm_num : (0 : ℝ) < 1 / 2))
    have h4 := integral_abs_rpow_le_of_measureLpNorm_lt (by norm_num : (0 : ℝ) < 4)
      (strictAntiOn_measureLpNorm_four (left_mem_Icc.mpr zero_le_one)
        (Ioo_subset_Icc_self hhalf_mem) (by norm_num : (0 : ℝ) < 1 / 2))
    let φ : ℝ → ℝ := fun q ↦
      ∫ x, |x| ^ q ∂normTwoSidedExpMeasure (1 / 2) - ∫ x, |x| ^ q ∂normTwoSidedExpMeasure 0
    have hφ_cont : ContinuousOn φ (Icc 2 4) :=
      (continuousOn_integral_abs_rpow_normTwoSidedExpMeasure_exp
        (Ioo_subset_Icc_self hhalf_mem) (by norm_num) (by norm_num)).sub
        (continuousOn_integral_abs_rpow_normTwoSidedExpMeasure_exp
          (left_mem_Icc.mpr zero_le_one) (by norm_num) (by norm_num))
    obtain ⟨q, hq_mem, hq_eq⟩ := intermediate_value_Icc' (by norm_num : (2 : ℝ) ≤ 4)
      hφ_cont ⟨(sub_neg.mpr h4).le, sub_nonneg.mpr h2.le⟩
    have hq_gt2 : 2 < q := lt_of_le_of_ne hq_mem.1 fun heq ↦ by
      rw [← heq] at hq_eq
      exact h2.ne (sub_eq_zero.mp hq_eq).symm
    have hp_ne : p ∉ ({0, 1, q} : Set ℝ) := by
      simp only [mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨hp0, hp.2.ne, by linarith [hp.2]⟩
    have hcmp := integral_abs_rpow_normTwoSidedExpMeasure_le_of_sub_zero hhalf_mem hq_gt2 hp.1 hp_ne
      (sub_eq_zero.mp hq_eq)
    rcases lt_or_gt_of_ne hp0 with hp_neg | hp_pos
    · have hle0 := hcmp.1 (Or.inl hp_neg)
      have hle_norm : measureLpNorm (normTwoSidedExpMeasure (1 / 2)) p ≤
          measureLpNorm (normTwoSidedExpMeasure 0) p := by
        rw [measureLpNorm_of_ne_zero _ hp_neg.ne, measureLpNorm_of_ne_zero _ hp_neg.ne]
        exact Real.rpow_le_rpow_of_nonpos
          (integral_abs_rpow_normTwoSidedExpMeasure_pos (left_mem_Icc.mpr zero_le_one) hp.1)
          hle0 (one_div_neg.mpr hp_neg).le
      exact lt_of_lt_of_le hlt hle_norm
    · have hle0 := hcmp.2 (Or.inl ⟨hp_pos, hp.2⟩)
      have hle_norm : measureLpNorm (normTwoSidedExpMeasure (1 / 2)) p ≤
          measureLpNorm (normTwoSidedExpMeasure 0) p := by
        rw [measureLpNorm_of_ne_zero _ hp_pos.ne', measureLpNorm_of_ne_zero _ hp_pos.ne']
        exact Real.rpow_le_rpow
          (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) _)
          hle0 (one_div_pos.mpr hp_pos).le
      exact lt_of_lt_of_le hlt hle_norm
  · exact expLpConst_lt_measureLpNorm_of_lt_one_Ioo ⟨ht0, ht.2⟩ hp hp0

/-- Sharp sub-unit `L_p` lower bound: for all `t ∈ [0, 1]` and `-1 < p ≤ 1`,
`expLpConst p ≤ ‖bar E_t‖_p`. -/
theorem expLpConst_le_measureLpNorm_of_le_one {t p : ℝ}
    (ht : t ∈ Icc 0 1) (hp : p ∈ Ioc (-1 : ℝ) 1) :
    expLpConst p ≤ measureLpNorm (normTwoSidedExpMeasure t) p := by
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · rw [measureLpNorm_normTwoSidedExpMeasure_one hp.1]
  · rcases eq_or_lt_of_le hp.2 with rfl | hp1
    · simp only [expLpConst_of_ne_zero one_ne_zero, measureLpNorm_of_ne_zero _ one_ne_zero,
        one_add_one_eq_two, Real.Gamma_two]
      simp [integral_abs_normTwoSidedExpMeasure ht]
    · rcases eq_or_ne p 0 with rfl | hp0
      · rw [← measureLpNorm_normTwoSidedExpMeasure_one (by norm_num : (-1 : ℝ) < 0)]
        refine le_of_tendsto_of_tendsto
          (tendsto_measureLpNorm_nhdsWithin_zero (right_mem_Icc.mpr zero_le_one))
          (tendsto_measureLpNorm_nhdsWithin_zero ht) ?_
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with q hq
        rw [measureLpNorm_normTwoSidedExpMeasure_one (by linarith [hq.1])]
        exact (expLpConst_lt_measureLpNorm_of_lt_one ⟨ht.1, ht1⟩ ⟨by linarith [hq.1], hq.2⟩
          hq.1.ne').le
      · exact (expLpConst_lt_measureLpNorm_of_lt_one ⟨ht.1, ht1⟩ ⟨hp.1, hp1⟩ hp0).le

/-! ### Large-`t` Sub-Cubic Domination (`1 ≤ p ≤ 3`, `1 / 5 ≤ t ≤ 1`) -/

/-- For `t ∈ [1 / 5, 1)` and `1 < p ≤ 3`, `‖bar E_t‖_p < ‖bar E_1‖_p`. -/
theorem measureLpNorm_lt_one_of_one_fifth_le {t p : ℝ}
    (ht : t ∈ Ico (1 / 5 : ℝ) 1) (hp : p ∈ Ioc (1 : ℝ) 3) :
    measureLpNorm (normTwoSidedExpMeasure t) p <
      measureLpNorm (normTwoSidedExpMeasure 1) p := by
  rcases eq_or_lt_of_le hp.2 with rfl | hp3
  · exact measureLpNorm_three_lt_one ht
  · have ht_ioo : t ∈ Ioo 0 1 := ⟨by linarith [ht.1], ht.2⟩
    have h3 := integral_abs_rpow_le_of_measureLpNorm_lt (by norm_num : (0 : ℝ) < 3)
      (measureLpNorm_three_lt_one ht)
    obtain ⟨q, hq_mem, hq_eq⟩ := exists_crossing_exp_one_eq_of_lt_four ht_ioo (by norm_num)
      (by norm_num) h3.le
    have hq_gt2 : 2 < q := lt_of_lt_of_le (by norm_num) hq_mem.1
    have hp_ne : p ∉ ({0, 1, q} : Set ℝ) := by
      simp only [mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨by linarith [hp.1], hp.1.ne', by linarith [hq_mem.1]⟩
    have hlt := (integral_abs_rpow_normTwoSidedExpMeasure_lt_of_one_sub ht_ioo hq_gt2
      (by linarith [hp.1]) hp_ne hq_eq).1 (Or.inr ⟨hp.1, by linarith [hq_mem.1]⟩)
    exact measureLpNorm_lt_of_integral_lt_of_pos (by linarith [hp.1])
      (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) _) hlt

/-- For `t ∈ [1 / 5, 1]` and `1 ≤ p ≤ 3`, `‖bar E_t‖_p ≤ ‖bar E_1‖_p`. -/
theorem measureLpNorm_le_one_of_one_fifth_le {t p : ℝ}
    (ht : t ∈ Icc (1 / 5 : ℝ) 1) (hp : p ∈ Icc (1 : ℝ) 3) :
    measureLpNorm (normTwoSidedExpMeasure t) p ≤
      measureLpNorm (normTwoSidedExpMeasure 1) p := by
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · exact le_rfl
  · rcases eq_or_lt_of_le hp.1 with rfl | hp1
    · rw [measureLpNorm_normTwoSidedExpMeasure_one_one, measureLpNorm_of_ne_zero _ one_ne_zero]
      simp [integral_abs_normTwoSidedExpMeasure ⟨by linarith [ht.1], ht1.le⟩]
    · exact (measureLpNorm_lt_one_of_one_fifth_le ⟨ht.1, ht1⟩ ⟨hp1, hp.2⟩).le

/-! ### Elementary Gamma Lower Bound on `[2, 3]` -/

/-- Elementary lower bound `1 - (2 - x) (1 - exp (-1)) ≤ Gamma x` for `x ∈ [1, 2]`. -/
theorem gamma_ge_of_mem_Icc_one_two {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) :
    1 - (2 - x) * (1 - Real.exp (-1)) ≤ Real.Gamma x := by
  rw [Real.Gamma_eq_integral (by linarith [hx.1])]
  have hlog_ge : ∀ u ∈ Ioi (1 : ℝ), Real.log u ≤ (u - u⁻¹) / 2 := by
    let g : ℝ → ℝ := fun u ↦ (u - u⁻¹) / 2 - Real.log u
    have hg_deriv : ∀ u ∈ interior (Ici (1 : ℝ)), 0 ≤ deriv g u := by
      intro u hu
      rw [interior_Ici] at hu
      have hu0 : u ≠ 0 := by linarith [mem_Ioi.mp hu]
      have hd : HasDerivAt g ((1 - u⁻¹) ^ 2 / 2) u := by
        have h1 : HasDerivAt (fun y : ℝ ↦ (y - y⁻¹) / 2) ((1 + u⁻¹ ^ 2) / 2) u :=
          ((hasDerivAt_id' u).sub (hasDerivAt_inv hu0)).div_const 2 |>.congr_deriv (by ring)
        refine (h1.sub (Real.hasDerivAt_log hu0)).congr_deriv ?_
        field_simp
        ring
      rw [hd.deriv]
      positivity
    have hg_mono : MonotoneOn g (Ici 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 1) (fun u hu ↦ ?_) (fun u hu ↦ ?_) hg_deriv
      · exact (((continuousAt_id.sub (continuousAt_inv₀ (by linarith [mem_Ici.mp hu]))).div_const
          2).sub (Real.continuousAt_log (by linarith [mem_Ici.mp hu]))).continuousWithinAt
      · rw [interior_Ici] at hu
        have hu0 : u ≠ 0 := by linarith [mem_Ioi.mp hu]
        exact (((hasDerivAt_id' u).sub (hasDerivAt_inv hu0)).div_const 2 |>.sub
          (Real.hasDerivAt_log hu0)).differentiableAt.differentiableWithinAt
    intro u hu
    have hle := hg_mono self_mem_Ici (Ioi_subset_Ici_self hu) hu.le
    simp only [g, inv_one, sub_self, zero_div, Real.log_one] at hle
    linarith
  have hpt1 : ∀ u ∈ Ioc (0 : ℝ) 1,
      (u - (2 - x) * (u ^ 2 - u)) * Real.exp (-u) ≤ Real.exp (-u) * u ^ (x - 1) := by
    intro u hu
    rw [mul_comm (Real.exp (-u)) (u ^ (x - 1))]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hur : u ^ (x - 1) = u * Real.exp (-(2 - x) * Real.log u) := by
      have hexp_eq : Real.log u * (x - 1) = Real.log u + -(2 - x) * Real.log u := by ring
      rw [Real.rpow_def_of_pos hu.1, hexp_eq, Real.exp_add, Real.exp_log hu.1]
    have hexp : 1 - (2 - x) * Real.log u ≤ Real.exp (-(2 - x) * Real.log u) := by
      linarith [Real.add_one_le_exp (-(2 - x) * Real.log u)]
    have hlog : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu.1
    have h2x : 0 ≤ 2 - x := sub_nonneg.mpr hx.2
    have h1 : u - (2 - x) * (u ^ 2 - u) ≤ u * (1 - (2 - x) * Real.log u) := by
      have hlog_mul : (2 - x) * (u * Real.log u) ≤ (2 - x) * (u * (u - 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hu.1.le) h2x
      linarith
    calc u - (2 - x) * (u ^ 2 - u)
        ≤ u * (1 - (2 - x) * Real.log u) := h1
      _ ≤ u * Real.exp (-(2 - x) * Real.log u) := mul_le_mul_of_nonneg_left hexp hu.1.le
      _ = u ^ (x - 1) := hur.symm
  have hpt2 : ∀ u ∈ Ioi (1 : ℝ),
      (u - (2 - x) * ((u ^ 2 - 1) / 2)) * Real.exp (-u) ≤ Real.exp (-u) * u ^ (x - 1) := by
    intro u hu
    have hu0 : 0 < u := by linarith [mem_Ioi.mp hu]
    rw [mul_comm (Real.exp (-u)) (u ^ (x - 1))]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hur : u ^ (x - 1) = u * Real.exp (-(2 - x) * Real.log u) := by
      have hexp_eq : Real.log u * (x - 1) = Real.log u + -(2 - x) * Real.log u := by ring
      rw [Real.rpow_def_of_pos hu0, hexp_eq, Real.exp_add, Real.exp_log hu0]
    have hexp : 1 - (2 - x) * Real.log u ≤ Real.exp (-(2 - x) * Real.log u) := by
      linarith [Real.add_one_le_exp (-(2 - x) * Real.log u)]
    have hlog := hlog_ge u hu
    have hulog : u * Real.log u ≤ (u ^ 2 - 1) / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hlog hu0.le
      have heq : u * ((u - u⁻¹) / 2) = (u ^ 2 - 1) / 2 := by
        field_simp
      linarith
    have h2x : 0 ≤ 2 - x := sub_nonneg.mpr hx.2
    calc u - (2 - x) * ((u ^ 2 - 1) / 2)
        ≤ u - (2 - x) * (u * Real.log u) := by nlinarith
      _ = u * (1 - (2 - x) * Real.log u) := by ring
      _ ≤ u * Real.exp (-(2 - x) * Real.log u) := mul_le_mul_of_nonneg_left hexp hu0.le
      _ = u ^ (x - 1) := hur.symm
  have hint_gamma : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ (x - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent (by linarith [hx.1] : 0 < x)
  have hint1 : IntervalIntegrable
      (fun u : ℝ ↦ (u - (2 - x) * (u ^ 2 - u)) * Real.exp (-u)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  let F₁ : ℝ → ℝ := fun u ↦ (-(u + 1) + (2 - x) * (u ^ 2 + u + 1)) * Real.exp (-u)
  have hF₁ : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F₁ ((u - (2 - x) * (u ^ 2 - u)) * Real.exp (-u)) u := by
    intro u _
    have hpoly : HasDerivAt (fun y : ℝ ↦ -(y + 1) + (2 - x) * (y ^ 2 + y + 1))
        (-1 + (2 - x) * (2 * u + 1)) u := by
      have ha : HasDerivAt (fun y : ℝ ↦ -(y + 1)) (-1) u :=
        ((hasDerivAt_id' u).add_const 1).neg |>.congr_deriv (by ring)
      have hb : HasDerivAt (fun y : ℝ ↦ (2 - x) * (y ^ 2 + y + 1))
          ((2 - x) * (2 * u + 1)) u :=
        (((hasDerivAt_pow 2 u).add (hasDerivAt_id' u)).add_const 1).const_mul (2 - x)
          |>.congr_deriv (by ring)
      exact ha.add hb
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-u)) u :=
      (hasDerivAt_neg u).exp |>.congr_deriv (by ring)
    refine (HasDerivAt.fun_mul hpoly hexp).congr_deriv ?_
    ring
  have hval1 : ∫ u in Ioc (0 : ℝ) 1, (u - (2 - x) * (u ^ 2 - u)) * Real.exp (-u) =
      (1 - 2 * Real.exp (-1)) - (2 - x) * (1 - 3 * Real.exp (-1)) := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF₁ hint1]
    simp only [F₁]
    norm_num
    ring
  let F₂ : ℝ → ℝ := fun u ↦ (-(u + 1) + (2 - x) * ((u ^ 2 + 2 * u + 1) / 2)) * Real.exp (-u)
  have hF₂ : ∀ u ∈ Ici (1 : ℝ),
      HasDerivAt F₂ ((u - (2 - x) * ((u ^ 2 - 1) / 2)) * Real.exp (-u)) u := by
    intro u _
    have hpoly : HasDerivAt (fun y : ℝ ↦ -(y + 1) + (2 - x) * ((y ^ 2 + 2 * y + 1) / 2))
        (-1 + (2 - x) * (u + 1)) u := by
      have ha : HasDerivAt (fun y : ℝ ↦ -(y + 1)) (-1) u :=
        ((hasDerivAt_id' u).add_const 1).neg |>.congr_deriv (by ring)
      have hb : HasDerivAt (fun y : ℝ ↦ (2 - x) * ((y ^ 2 + 2 * y + 1) / 2))
          ((2 - x) * (u + 1)) u :=
        ((((hasDerivAt_pow 2 u).add ((hasDerivAt_id' u).const_mul 2)).add_const 1).div_const
          2).const_mul (2 - x) |>.congr_deriv (by ring)
      exact ha.add hb
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-u)) u :=
      (hasDerivAt_neg u).exp |>.congr_deriv (by ring)
    refine (HasDerivAt.fun_mul hpoly hexp).congr_deriv ?_
    ring
  have htend2 : Tendsto F₂ atTop (nhds 0) := by
    have hfn : F₂ = fun u : ℝ ↦ (-1 + (2 - x) / 2) * (u ^ 0 * Real.exp (-u)) +
        (-1 + (2 - x)) * (u ^ 1 * Real.exp (-u)) +
        ((2 - x) / 2) * (u ^ 2 * Real.exp (-u)) := by
      ext u
      simp only [F₂]
      ring
    rw [hfn]
    have t0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).const_mul (-1 + (2 - x) / 2)
    have t1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (-1 + (2 - x))
    have t2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul ((2 - x) / 2)
    simpa using (t0.add t1).add t2
  have hint2 : IntegrableOn
      (fun u : ℝ ↦ (u - (2 - x) * ((u ^ 2 - 1) / 2)) * Real.exp (-u)) (Ioi 1) := by
    have hg0 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ ((1 : ℝ) - 1)) (Ioi 1) :=
      (Real.GammaIntegral_convergent zero_lt_one).mono_set (Ioi_subset_Ioi zero_le_one)
    have hg1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ ((2 : ℝ) - 1)) (Ioi 1) :=
      (Real.GammaIntegral_convergent (by norm_num)).mono_set (Ioi_subset_Ioi zero_le_one)
    have hg2 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ ((3 : ℝ) - 1)) (Ioi 1) :=
      (Real.GammaIntegral_convergent (by norm_num)).mono_set (Ioi_subset_Ioi zero_le_one)
    have hfn : (fun u : ℝ ↦ (u - (2 - x) * ((u ^ 2 - 1) / 2)) * Real.exp (-u)) =
        fun u : ℝ ↦ ((2 - x) / 2) * (Real.exp (-u) * u ^ ((1 : ℝ) - 1)) +
          1 * (Real.exp (-u) * u ^ ((2 : ℝ) - 1)) +
          (-(2 - x) / 2) * (Real.exp (-u) * u ^ ((3 : ℝ) - 1)) := by
      ext u
      simp only [sub_self, Real.rpow_zero, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
        show (3 : ℝ) - 1 = 2 by norm_num, Real.rpow_two]
      ring
    rw [hfn]
    exact ((hg0.const_mul _).add (hg1.const_mul _)).add (hg2.const_mul _)
  have hval2 : ∫ u in Ioi (1 : ℝ), (u - (2 - x) * ((u ^ 2 - 1) / 2)) * Real.exp (-u) =
      2 * Real.exp (-1) - (2 - x) * (2 * Real.exp (-1)) := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 1) hF₂ hint2 htend2
    rw [h]
    simp only [F₂]
    norm_num
    ring
  have hint_oc : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ (x - 1)) (Ioc 0 1) :=
    hint_gamma.mono_set Ioc_subset_Ioi_self
  have hint_oi : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ (x - 1)) (Ioi 1) :=
    hint_gamma.mono_set (Ioi_subset_Ioi zero_le_one)
  have hle1 : ∫ u in Ioc (0 : ℝ) 1, (u - (2 - x) * (u ^ 2 - u)) * Real.exp (-u) ≤
      ∫ u in Ioc (0 : ℝ) 1, Real.exp (-u) * u ^ (x - 1) :=
    setIntegral_mono_on ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint1)
      hint_oc measurableSet_Ioc hpt1
  have hle2 : ∫ u in Ioi (1 : ℝ), (u - (2 - x) * ((u ^ 2 - 1) / 2)) * Real.exp (-u) ≤
      ∫ u in Ioi (1 : ℝ), Real.exp (-u) * u ^ (x - 1) :=
    setIntegral_mono_on hint2 hint_oi measurableSet_Ioi hpt2
  have hsplit : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (x - 1) =
      (∫ u in Ioc (0 : ℝ) 1, Real.exp (-u) * u ^ (x - 1)) +
        ∫ u in Ioi (1 : ℝ), Real.exp (-u) * u ^ (x - 1) := by
    have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_oc hint_oi]
  linarith

/-- Elementary lower bound `p (p - 1) (1 - (3 - p) (1 - exp (-1))) ≤ Gamma (p + 1)` for
`p ∈ [2, 3]`. -/
theorem gamma_add_one_ge_of_mem_Icc_two_three {p : ℝ} (hp : p ∈ Icc (2 : ℝ) 3) :
    p * (p - 1) * (1 - (3 - p) * (1 - Real.exp (-1))) ≤ Real.Gamma (p + 1) := by
  have h1 := gamma_ge_of_mem_Icc_one_two (x := p - 1) ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hg1 : Real.Gamma (p + 1) = p * Real.Gamma p := Real.Gamma_add_one (by linarith [hp.1])
  have hg2 : Real.Gamma p = (p - 1) * Real.Gamma (p - 1) := by
    simpa [sub_add_cancel] using Real.Gamma_add_one (by linarith [hp.1] : p - 1 ≠ 0)
  rw [hg1, hg2]
  have hp0 : 0 ≤ p := by linarith [hp.1]
  have hp1 : 0 ≤ p - 1 := by linarith [hp.1]
  have hmul := mul_le_mul_of_nonneg_left h1 (mul_nonneg hp0 hp1)
  linarith

end ProbabilityTheory

end
