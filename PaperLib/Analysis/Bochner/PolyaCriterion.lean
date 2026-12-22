module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import TauCeti.Analysis.PositiveDefinite.AddGroup

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Measure.IntegralCharFun
import TauCeti.Analysis.Bochner.CharFun.Bochner
import TauCeti.Analysis.Bochner.Gaussian.Basic

/-!
# Triangular Tent Kernels, Dyadic Convex Interpolation, and Pólya's Criterion

This module develops Pólya's convexity criterion for characteristic functions on `ℝ` and symmetric
$\alpha$-stable laws ($\alpha \in (0, 1]$) via triangular tent kernels and dyadic convex
interpolation:

1. **Tent kernels (`TauCeti.unnormalizedTent`, `TauCeti.tentKernel`)**: $\tau_a$, $\Lambda_a$,
   $L^2$ indicator overlap, positive definiteness, and the Fejér probability law.
2. **Dyadic convex interpolation (`TauCeti.dyadicTentWeight`, `TauCeti.dyadicTentComb`)**:
   antitonicity, limit $\inf_{t \ge 0} f(t)$, and exact nonnegative tent-comb approximation.
3. **Pólya's criterion, symmetric $\alpha$-stable laws, and sharpness**: representing measures,
   atomlessness, $\mathrm{e}^{-c |t|^{\alpha}}$ ($\alpha \in (0, 1]$), and sharpness witnesses.

## Main declarations

* `TauCeti.unnormalizedTent`, `TauCeti.tentKernel`, `TauCeti.isPositiveDefiniteSub_tentKernel`.
* `TauCeti.dyadicTentWeight`, `TauCeti.dyadicTentComb`, `TauCeti.tendsto_dyadicTentComb`.
* `TauCeti.isPositiveDefiniteSub_of_polya`, `TauCeti.polya_criterion`,
  `TauCeti.nullSingletonClass_of_polya`,
  `TauCeti.existsUnique_probabilityMeasure_charFun_exp_neg_mul_abs_rpow`.

## References

* Jonghyeon Lee, Boumediene Hamzi, Boya Hou, Houman Owhadi, Gabriele Santin, et al., *Kernel
  Methods for the Approximation of the Eigenfunctions of the Koopman Operator*, arXiv:2412.16588
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ComplexOrder ENNReal Topology

namespace TauCeti

/-! ### 1. Unnormalized and normalized triangular tent kernels -/

section TentKernels

/-- The unnormalized triangular tent function $\tau_a(t) = \max(0, a - |t|)$ on `ℝ`. -/
def unnormalizedTent (a t : ℝ) : ℝ := max 0 (a - |t|)

/-- Function-level unfolding of `TauCeti.unnormalizedTent`. -/
theorem unnormalizedTent_def (a : ℝ) : unnormalizedTent a = fun t ↦ max 0 (a - |t|) := by
  ext t; rw [unnormalizedTent]

/-- Pointwise formula for `TauCeti.unnormalizedTent`. -/
@[grind =] theorem unnormalizedTent_apply (a t : ℝ) : unnormalizedTent a t = max 0 (a - |t|) := by
  rw [unnormalizedTent]

/-- `unnormalizedTent a` is invariant under negation of `t`. -/
@[simp, grind =] theorem unnormalizedTent_neg (a t : ℝ) :
    unnormalizedTent a (-t) = unnormalizedTent a t := by simp only [unnormalizedTent_apply, abs_neg]

/-- `unnormalizedTent a` depends on `t` only through `|t|`. -/
@[simp, grind =] theorem unnormalizedTent_abs (a t : ℝ) :
    unnormalizedTent a |t| = unnormalizedTent a t := by simp only [unnormalizedTent_apply, abs_abs]

/-- `unnormalizedTent a` is an even function on `ℝ`. -/
theorem even_unnormalizedTent (a : ℝ) : Function.Even (unnormalizedTent a) := unnormalizedTent_neg a

/-- `unnormalizedTent a t` is nonnegative for all `a t : ℝ`. -/
theorem unnormalizedTent_nonneg (a t : ℝ) : 0 ≤ unnormalizedTent a t := by
  rw [unnormalizedTent_apply]; exact le_max_left 0 (a - |t|)

/-- For `0 ≤ a`, `unnormalizedTent a t ≤ a`. -/
theorem unnormalizedTent_le_of_nonneg {a : ℝ} (ha : 0 ≤ a) (t : ℝ) : unnormalizedTent a t ≤ a := by
  rw [unnormalizedTent_apply]; exact max_le ha (sub_le_self a (abs_nonneg t))

/-- Value of `unnormalizedTent a` at the origin `t = 0`. -/
@[simp, grind =] theorem unnormalizedTent_zero_right (a : ℝ) :
    unnormalizedTent a 0 = max 0 a := by rw [unnormalizedTent_apply, abs_zero, sub_zero]

/-- For `0 ≤ a`, `unnormalizedTent a 0 = a`. -/
theorem unnormalizedTent_zero_right_of_nonneg {a : ℝ} (ha : 0 ≤ a) : unnormalizedTent a 0 = a := by
  rw [unnormalizedTent_zero_right, max_eq_right ha]

/-- For `a ≤ 0`, `unnormalizedTent a` vanishes identically. -/
theorem unnormalizedTent_of_nonpos {a : ℝ} (ha : a ≤ 0) (t : ℝ) : unnormalizedTent a t = 0 := by
  rw [unnormalizedTent_apply, max_eq_left_iff]; linarith [abs_nonneg t]

/-- At width `a = 0`, `unnormalizedTent 0` vanishes identically. -/
@[simp, grind =] theorem unnormalizedTent_zero_left (t : ℝ) : unnormalizedTent 0 t = 0 :=
  unnormalizedTent_of_nonpos le_rfl t

/-- `unnormalizedTent a t` vanishes whenever `a ≤ |t|`. -/
theorem unnormalizedTent_eq_zero_of_le_abs {a t : ℝ} (hat : a ≤ |t|) :
    unnormalizedTent a t = 0 := by rw [unnormalizedTent_apply, max_eq_left_iff]; linarith

/-- Inside `[-a, a]`, `unnormalizedTent a t = a - |t|`. -/
theorem unnormalizedTent_of_abs_le {a t : ℝ} (hat : |t| ≤ a) : unnormalizedTent a t = a - |t| := by
  rw [unnormalizedTent_apply, max_eq_right_iff]; linarith

/-- `unnormalizedTent a` is continuous on `ℝ`. -/
@[fun_prop] theorem continuous_unnormalizedTent (a : ℝ) : Continuous (unnormalizedTent a) := by
  rw [unnormalizedTent_def]; fun_prop

/-- The normalized triangular tent kernel $\Lambda_a(t) = \max(0, 1 - |t| / a)$ for `0 < a`,
extended by `0` for `a ≤ 0`. -/
noncomputable def tentKernel (a t : ℝ) : ℝ := if 0 < a then max 0 (1 - |t| / a) else 0

/-- Function-level unfolding of `TauCeti.tentKernel`. -/
theorem tentKernel_def (a : ℝ) :
    tentKernel a = fun t ↦ if 0 < a then max 0 (1 - |t| / a) else 0 := by ext t; rw [tentKernel]

/-- Pointwise formula for `TauCeti.tentKernel`. -/
@[grind =] theorem tentKernel_apply (a t : ℝ) :
    tentKernel a t = if 0 < a then max 0 (1 - |t| / a) else 0 := by rw [tentKernel]

/-- For `0 < a`, `tentKernel a t = max 0 (1 - |t| / a)`. -/
theorem tentKernel_of_pos {a : ℝ} (ha : 0 < a) (t : ℝ) : tentKernel a t = max 0 (1 - |t| / a) := by
  simp only [tentKernel_apply, ha, ↓reduceIte]

/-- For `a ≤ 0`, `tentKernel a` vanishes identically. -/
theorem tentKernel_of_nonpos {a : ℝ} (ha : a ≤ 0) (t : ℝ) : tentKernel a t = 0 := by
  simp only [tentKernel_apply, not_lt.mpr ha, ↓reduceIte]

/-- At width `a = 0`, `tentKernel 0` vanishes identically. -/
@[simp, grind =] theorem tentKernel_zero_left (t : ℝ) : tentKernel 0 t = 0 :=
  tentKernel_of_nonpos le_rfl t

/-- `tentKernel a` is invariant under negation of `t`. -/
@[simp, grind =] theorem tentKernel_neg (a t : ℝ) : tentKernel a (-t) = tentKernel a t := by
  simp only [tentKernel_apply, abs_neg]

/-- `tentKernel a` depends on `t` only through `|t|`. -/
@[simp, grind =] theorem tentKernel_abs (a t : ℝ) : tentKernel a |t| = tentKernel a t := by
  simp only [tentKernel_apply, abs_abs]

/-- `tentKernel a` is an even function on `ℝ`. -/
theorem even_tentKernel (a : ℝ) : Function.Even (tentKernel a) := tentKernel_neg a

/-- For `0 < a`, `tentKernel a 0 = 1`. -/
theorem tentKernel_zero_right {a : ℝ} (ha : 0 < a) : tentKernel a 0 = 1 := by
  rw [tentKernel_of_pos ha, abs_zero, zero_div, sub_zero, max_eq_right zero_le_one]

/-- `tentKernel a t` is nonnegative for all `a t : ℝ`. -/
theorem tentKernel_nonneg (a t : ℝ) : 0 ≤ tentKernel a t := by
  rw [tentKernel_apply]; split_ifs <;> [exact le_max_left 0 _; exact le_rfl]

/-- `tentKernel a t ≤ 1` for all `a t : ℝ`. -/
theorem tentKernel_le_one (a t : ℝ) : tentKernel a t ≤ 1 := by
  rw [tentKernel_apply]; split_ifs with ha
  · exact max_le zero_le_one (sub_le_self 1 (div_nonneg (abs_nonneg t) ha.le))
  · exact zero_le_one

/-- `tentKernel a t` vanishes whenever `a ≤ |t|`. -/
theorem tentKernel_eq_zero_of_le_abs {a t : ℝ} (hat : a ≤ |t|) : tentKernel a t = 0 := by
  by_cases ha : 0 < a
  · rw [tentKernel_of_pos ha, max_eq_left_iff, sub_nonpos, one_le_div ha]; exact hat
  · exact tentKernel_of_nonpos (not_lt.mp ha) t

/-- For `0 < a` and `|t| ≤ a`, `tentKernel a t = 1 - |t| / a`. -/
theorem tentKernel_of_abs_le {a t : ℝ} (ha : 0 < a) (hat : |t| ≤ a) :
    tentKernel a t = 1 - |t| / a := by
  rw [tentKernel_of_pos ha, max_eq_right_iff, sub_nonneg, div_le_one ha]; exact hat

/-- For `0 < a`, `tentKernel a t = a⁻¹ * unnormalizedTent a t`. -/
theorem tentKernel_eq_inv_mul_unnormalizedTent {a : ℝ} (ha : 0 < a) (t : ℝ) :
    tentKernel a t = a⁻¹ * unnormalizedTent a t := by
  rw [tentKernel_of_pos ha, unnormalizedTent_apply, mul_max_of_nonneg _ _ (inv_nonneg.mpr ha.le),
    mul_zero, mul_sub, inv_mul_cancel₀ ha.ne', inv_mul_eq_div]

/-- `tentKernel a` is continuous on `ℝ`. -/
@[fun_prop] theorem continuous_tentKernel (a : ℝ) : Continuous (tentKernel a) := by
  by_cases ha : 0 < a
  · rw [funext (tentKernel_eq_inv_mul_unnormalizedTent ha)]
    exact continuous_const.mul (continuous_unnormalizedTent a)
  · rw [funext (tentKernel_of_nonpos (not_lt.mp ha))]; exact continuous_const

end TentKernels

/-! ### 2. $L^2$ indicator-overlap identity and positive definiteness of tent kernels -/

section TentPositiveDefinite

private lemma indicator_Icc_sub_eq (a t u : ℝ) :
    (Set.Icc (0 : ℝ) a).indicator (fun _ ↦ (1 : ℝ)) (u - t) =
      (Set.Icc t (t + a)).indicator (fun _ ↦ (1 : ℝ)) u := by
  by_cases h : u - t ∈ Set.Icc (0 : ℝ) a
  · rw [Set.indicator_of_mem h,
      Set.indicator_of_mem (⟨by linarith [h.1], by linarith [h.2]⟩ : u ∈ Set.Icc t (t + a))]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem
      fun h' : u ∈ Set.Icc t (t + a) ↦ h ⟨by linarith [h'.1], by linarith [h'.2]⟩]

private lemma indicator_Icc_sub_mul_eq (a t s u : ℝ) :
    (Set.Icc (0 : ℝ) a).indicator (fun _ ↦ (1 : ℝ)) (u - t) *
        (Set.Icc (0 : ℝ) a).indicator (fun _ ↦ (1 : ℝ)) (u - s) =
      (Set.Icc (max t s) (min (t + a) (s + a))).indicator (fun _ ↦ (1 : ℝ)) u := by
  rw [indicator_Icc_sub_eq, indicator_Icc_sub_eq]
  by_cases h : u ∈ Set.Icc (max t s) (min (t + a) (s + a))
  · rw [Set.indicator_of_mem (⟨(le_max_left t s).trans h.1, h.2.trans (min_le_left _ _)⟩ :
        u ∈ Set.Icc t (t + a)),
      Set.indicator_of_mem (⟨(le_max_right t s).trans h.1, h.2.trans (min_le_right _ _)⟩ :
        u ∈ Set.Icc s (s + a)),
      Set.indicator_of_mem h, mul_one]
  · rw [Set.indicator_of_notMem h]
    by_cases ht_mem : u ∈ Set.Icc t (t + a)
    · rw [Set.indicator_of_notMem (fun hs_mem : u ∈ Set.Icc s (s + a) ↦
        h ⟨max_le ht_mem.1 hs_mem.1, le_min ht_mem.2 hs_mem.2⟩), mul_zero]
    · rw [Set.indicator_of_notMem ht_mem, zero_mul]

private lemma integral_finset_sum_and_integrable {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℂ}
    (hg : ∀ i ∈ s, Integrable (g i)) :
    Integrable (fun u : ℝ ↦ ∑ i ∈ s, g i u) ∧
      ∫ u : ℝ, ∑ i ∈ s, g i u = ∑ i ∈ s, ∫ u : ℝ, g i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hint, heq⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have ha_int := hg a (Finset.mem_insert_self a s)
    simp_rw [Finset.sum_insert ha]; exact ⟨ha_int.add hint, by rw [integral_add ha_int hint, heq]⟩

/-- Shifted indicators `u ↦ (Set.Icc 0 a).indicator 1 (u - t)` belong to $L^p(\mathbb{R})$. -/
theorem memLp_indicator_Icc_sub (a t : ℝ) (p : ℝ≥0∞) :
    MemLp (fun u : ℝ ↦ (Set.Icc (0 : ℝ) a).indicator (fun _ ↦ (1 : ℝ)) (u - t)) p := by
  rw [funext (indicator_Icc_sub_eq a t)]
  exact memLp_indicator_const p measurableSet_Icc.nullMeasurableSet 1
    (Or.inr (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))

/-- Shifted interval indicators `u ↦ (Set.Icc 0 a).indicator 1 (u - t)` are integrable on `ℝ`. -/
theorem integrable_indicator_Icc_sub (a t : ℝ) :
    Integrable (fun u : ℝ ↦ (Set.Icc (0 : ℝ) a).indicator (fun _ ↦ (1 : ℝ)) (u - t)) :=
  memLp_one_iff_integrable.mp (memLp_indicator_Icc_sub a t 1)

/-- **$L^2$ indicator-overlap identity for `unnormalizedTent`.** -/
theorem unnormalizedTent_sub_eq_integral_indicator_mul (a t s : ℝ) :
    unnormalizedTent a (t - s) =
      ∫ u : ℝ, (Set.Icc (0 : ℝ) a).indicator (fun _ ↦ (1 : ℝ)) (u - t) *
        (Set.Icc (0 : ℝ) a).indicator (fun _ ↦ (1 : ℝ)) (u - s) := by
  simp_rw [indicator_Icc_sub_mul_eq]
  rw [integral_indicator_const (1 : ℝ) measurableSet_Icc, smul_eq_mul, mul_one,
    Measure.real_def, Real.volume_Icc]
  have hlen : min (t + a) (s + a) - max t s = a - |t - s| := by
    rcases le_total t s with hts | hst
    · rw [min_eq_left (by linarith), max_eq_right hts, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right (by linarith), max_eq_left hst, abs_of_nonneg (by linarith)]; ring
  rw [hlen, unnormalizedTent_apply]
  rcases le_total 0 (a - |t - s|) with hnonneg | hnonpos
  · rw [ENNReal.toReal_ofReal hnonneg, max_eq_right hnonneg]
  · rw [ENNReal.ofReal_of_nonpos hnonpos, ENNReal.toReal_zero, max_eq_left hnonpos]

/-- For every `a : ℝ`, `t ↦ (unnormalizedTent a t : ℂ)` is positive definite on `ℝ`. -/
theorem isPositiveDefiniteSub_unnormalizedTent (a : ℝ) :
    IsPositiveDefiniteSub (fun t : ℝ ↦ (unnormalizedTent a t : ℂ)) := by
  refine isPositiveDefiniteSub_iff_forall_sum_nonneg.mpr fun n c v ↦ ?_
  let φ : Fin n → ℝ → ℂ :=
    fun i u ↦ Complex.ofReal ((Set.Icc (0 : ℝ) a).indicator (fun _ ↦ (1 : ℝ)) (u - v i))
  have hprod_int (i j : Fin n) :
      Integrable (fun u : ℝ ↦ c i * conj (c j) * (φ i u * conj (φ j u))) := by
    have hreal : Integrable (fun u : ℝ ↦ (Set.Icc (max (v i) (v j))
        (min (v i + a) (v j + a))).indicator (fun _ ↦ (1 : ℝ)) u) :=
      memLp_one_iff_integrable.mp (memLp_indicator_const 1 measurableSet_Icc.nullMeasurableSet 1
        (Or.inr (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)))
    have heq : (fun u : ℝ ↦ φ i u * conj (φ j u)) = fun u : ℝ ↦ Complex.ofReal
        ((Set.Icc (max (v i) (v j)) (min (v i + a) (v j + a))).indicator (fun _ ↦ (1 : ℝ)) u) := by
      ext u; dsimp only [φ]
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, indicator_Icc_sub_mul_eq]
    exact (heq ▸ hreal.ofReal).const_mul (c i * conj (c j))
  have hterm (i j : Fin n) :
      c i * conj (c j) * (unnormalizedTent a (v i - v j) : ℂ) =
        ∫ u : ℝ, c i * conj (c j) * (φ i u * conj (φ j u)) := by
    rw [unnormalizedTent_sub_eq_integral_indicator_mul, ← integral_complex_ofReal,
      ← integral_const_mul]
    congr 1 with u; dsimp only [φ]; rw [Complex.conj_ofReal, Complex.ofReal_mul]
  simp_rw [hterm]
  rw [show (∑ i, ∑ j, ∫ u : ℝ, c i * conj (c j) * (φ i u * conj (φ j u))) =
      ∫ u : ℝ, ∑ i, ∑ j, c i * conj (c j) * (φ i u * conj (φ j u)) by
      rw [(integral_finset_sum_and_integrable Finset.univ fun i _ ↦
        (integral_finset_sum_and_integrable Finset.univ fun j _ ↦ hprod_int i j).1).2]
      exact Finset.sum_congr rfl fun i _ ↦
        (integral_finset_sum_and_integrable Finset.univ fun j _ ↦ hprod_int i j).2.symm,
    show (fun u : ℝ ↦ ∑ i, ∑ j, c i * conj (c j) * (φ i u * conj (φ j u))) =
      fun u : ℝ ↦ ((Complex.normSq (∑ i, c i * φ i u) : ℝ) : ℂ) from funext fun u ↦ by
      rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [map_mul]; ring,
    integral_complex_ofReal]
  exact RCLike.ofReal_nonneg.mpr (integral_nonneg fun u ↦ Complex.normSq_nonneg _)

/-- For every `a : ℝ`, `t ↦ (tentKernel a t : ℂ)` is positive definite on `ℝ`. -/
theorem isPositiveDefiniteSub_tentKernel (a : ℝ) :
    IsPositiveDefiniteSub (fun t : ℝ ↦ (tentKernel a t : ℂ)) := by
  by_cases ha : 0 < a
  · rw [show (fun t : ℝ ↦ (tentKernel a t : ℂ)) = fun t : ℝ ↦ a⁻¹ • (unnormalizedTent a t : ℂ)
      from funext fun t ↦ by
        rw [tentKernel_eq_inv_mul_unnormalizedTent ha, Complex.real_smul, Complex.ofReal_mul]]
    exact (isPositiveDefiniteSub_unnormalizedTent a).real_smul (inv_nonneg.mpr ha.le)
  · rw [show (fun t : ℝ ↦ (tentKernel a t : ℂ)) = fun _ : ℝ ↦ (0 : ℂ) from funext fun t ↦ by
      rw [tentKernel_of_nonpos (not_lt.mp ha), Complex.ofReal_zero]]
    exact isPositiveDefiniteSub_zero

/-- **Fejér–Bochner representation of `tentKernel`.** For `0 < a`, `tentKernel a` is the
characteristic function of a unique Borel probability measure on `ℝ`. -/
theorem existsUnique_probabilityMeasure_charFun_tentKernel {a : ℝ} (ha : 0 < a) :
    ∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧ ∀ t : ℝ, charFun μ t = (tentKernel a t : ℂ) := by
  simp_rw [← funext_iff (f := charFun _)]
  exact (bochner_charFun_probabilityMeasure (fun t : ℝ ↦ (tentKernel a t : ℂ))).mp
    ⟨Complex.continuous_ofReal.comp (continuous_tentKernel a), isPositiveDefiniteSub_tentKernel a,
      by rw [tentKernel_zero_right ha, Complex.ofReal_one]⟩

end TentPositiveDefinite

/-! ### 3. Monotonicity, asymptotic limit, and dyadic tent-comb approximation -/

section ConvexInterpolation

/-- A convex function on `[a, ∞)` that is bounded above on `[a, ∞)` is antitone on `[a, ∞)`. -/
theorem antitoneOn_Ici_of_convexOn_of_bddAbove {f : ℝ → ℝ} {a : ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ici a) f) (hf_bdd : BddAbove (f '' Set.Ici a)) :
    AntitoneOn f (Set.Ici a) := by
  intro s hs t ht hst; rcases eq_or_lt_of_le hst with rfl | hst_lt
  · exact le_rfl
  by_contra! hlt; obtain ⟨B, hB⟩ := hf_bdd
  have hdiff_pos : 0 < f t - f s := sub_pos.mpr hlt
  have hts_pos : 0 < t - s := sub_pos.mpr hst_lt
  let u : ℝ := max (t + 1) (s + (max 0 (B - f s) + 1) * (t - s) / (f t - f s))
  have htu : t < u := lt_of_lt_of_le (lt_add_one t) (le_max_left _ _)
  have hsu : 0 < u - s := by linarith
  have hu_mem : u ∈ Set.Ici a := le_trans ht htu.le
  let θ : ℝ := (t - s) / (u - s)
  have hθ0 : 0 ≤ θ := div_nonneg hts_pos.le hsu.le
  have h1θ0 : 0 ≤ 1 - θ := by dsimp only [θ]; rw [sub_nonneg, div_le_one hsu]; linarith
  have hcomb : (1 - θ) * s + θ * u = t := by dsimp only [θ]; field_simp [hsu.ne']; ring
  have hcvx := hf_cvx.2 hs hu_mem h1θ0 hθ0 (by ring)
  simp only [smul_eq_mul, hcomb] at hcvx
  have hfu_le : f u ≤ B := hB ⟨u, hu_mem, rfl⟩
  have hsec : (f t - f s) * (u - s) ≤ (B - f s) * (t - s) := by
    have h3 : f t - f s ≤ (t - s) / (u - s) * (B - f s) :=
      (by linarith : f t - f s ≤ θ * (f u - f s)).trans
        (mul_le_mul_of_nonneg_left (by linarith) hθ0)
    rwa [div_mul_eq_mul_div, le_div_iff₀ hsu, mul_comm (t - s)] at h3
  have hlarge : (max 0 (B - f s) + 1) * (t - s) ≤ (f t - f s) * (u - s) := by
    have hsub : (max 0 (B - f s) + 1) * (t - s) / (f t - f s) ≤ u - s := by
      linarith [le_max_right (t + 1) (s + (max 0 (B - f s) + 1) * (t - s) / (f t - f s))]
    rwa [div_le_iff₀ hdiff_pos, mul_comm _ (f t - f s)] at hsub
  linarith [mul_le_mul_of_nonneg_right (le_max_right 0 (B - f s)) hts_pos.le]

/-- On `[a, ∞)`, a convex function is bounded above if and only if it is antitone. -/
theorem bddAbove_image_Ici_iff_antitoneOn_of_convexOn {f : ℝ → ℝ} {a : ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ici a) f) : BddAbove (f '' Set.Ici a) ↔ AntitoneOn f (Set.Ici a) :=
  ⟨antitoneOn_Ici_of_convexOn_of_bddAbove hf_cvx,
    fun hanti ↦ ⟨f a, by rintro _ ⟨t, ht, rfl⟩; exact hanti (le_rfl : a ∈ Set.Ici a) ht ht⟩⟩

/-- Every convex function on `[a, ∞)` is continuous on `(a, ∞)`. -/
theorem continuousOn_Ioi_of_convexOn {f : ℝ → ℝ} {a : ℝ} (hf_cvx : ConvexOn ℝ (Set.Ici a) f) :
    ContinuousOn f (Set.Ioi a) := by simpa only [interior_Ici] using hf_cvx.continuousOn_interior

/-- If `f` is bounded below on `[a, ∞)`, then `sInf (f '' Set.Ici a) ≤ f t` for all `t ≥ a`. -/
theorem sInf_image_Ici_le_of_bddBelow {f : ℝ → ℝ} {a t : ℝ}
    (hf_below : BddBelow (f '' Set.Ici a)) (ht : a ≤ t) : sInf (f '' Set.Ici a) ≤ f t :=
  csInf_le hf_below ⟨t, ht, rfl⟩

/-- Any antitone function bounded below on `[a, ∞)` tends to `sInf (f '' Set.Ici a)` at `+∞`. -/
theorem tendsto_atTop_sInf_of_antitoneOn_of_bddBelow {f : ℝ → ℝ} {a : ℝ}
    (hf_anti : AntitoneOn f (Set.Ici a)) (hf_below : BddBelow (f '' Set.Ici a)) :
    Tendsto f atTop (𝓝 (sInf (f '' Set.Ici a))) := by
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop a] with t ht
    exact hb.trans_le (sInf_image_Ici_le_of_bddBelow hf_below ht)
  · obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hft₀⟩ :=
      exists_lt_of_csInf_lt (⟨f a, a, le_rfl, rfl⟩ : (f '' Set.Ici a).Nonempty) hb
    filter_upwards [eventually_ge_atTop t₀] with t ht
    exact (hf_anti ht₀ (le_trans ht₀ ht) ht).trans_lt hft₀

/-- Every convex function bounded above and below on `[0, ∞)` tends to `sInf (f '' Set.Ici 0)` at
`+∞`. -/
theorem tendsto_atTop_sInf_of_convexOn_of_bddAbove {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (hf_bdd : BddAbove (f '' Set.Ici 0))
    (hf_below : BddBelow (f '' Set.Ici 0)) : Tendsto f atTop (𝓝 (sInf (f '' Set.Ici 0))) :=
  tendsto_atTop_sInf_of_antitoneOn_of_bddBelow
    (antitoneOn_Ici_of_convexOn_of_bddAbove hf_cvx hf_bdd) hf_below

/-- The `k`-th dyadic tent-comb weight $w_{n, k}$ at level `n` for `f : ℝ → ℝ`. -/
noncomputable def dyadicTentWeight (f : ℝ → ℝ) (n k : ℕ) : ℝ :=
  if 1 ≤ k ∧ k ≤ n * 2 ^ n then
    if k < n * 2 ^ n then (k : ℝ) * (f (((k - 1 : ℕ) : ℝ) / 2 ^ n) -
      2 * f ((k : ℝ) / 2 ^ n) + f (((k + 1 : ℕ) : ℝ) / 2 ^ n))
    else (k : ℝ) * (f (((k - 1 : ℕ) : ℝ) / 2 ^ n) - f ((k : ℝ) / 2 ^ n))
  else 0

/-- Definitional unfolding of `TauCeti.dyadicTentWeight`. -/
theorem dyadicTentWeight_def (f : ℝ → ℝ) (n k : ℕ) : dyadicTentWeight f n k =
    if 1 ≤ k ∧ k ≤ n * 2 ^ n then
      if k < n * 2 ^ n then (k : ℝ) * (f (((k - 1 : ℕ) : ℝ) / 2 ^ n) -
        2 * f ((k : ℝ) / 2 ^ n) + f (((k + 1 : ℕ) : ℝ) / 2 ^ n))
      else (k : ℝ) * (f (((k - 1 : ℕ) : ℝ) / 2 ^ n) - f ((k : ℝ) / 2 ^ n))
    else 0 := by rw [dyadicTentWeight]

/-- Interior evaluation of `dyadicTentWeight` for `1 ≤ k < n * 2 ^ n`. -/
theorem dyadicTentWeight_of_lt (f : ℝ → ℝ) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n * 2 ^ n) :
    dyadicTentWeight f n k = (k : ℝ) * (f (((k - 1 : ℕ) : ℝ) / (2 ^ n : ℝ)) -
      2 * f ((k : ℝ) / (2 ^ n : ℝ)) + f (((k + 1 : ℕ) : ℝ) / (2 ^ n : ℝ))) := by
  simp only [dyadicTentWeight_def, hk1, hkn.le, hkn, and_self, ↓reduceIte]

/-- Right-endpoint evaluation of `dyadicTentWeight` at `k = n * 2 ^ n` when `1 ≤ n`. -/
theorem dyadicTentWeight_mul_two_pow (f : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    dyadicTentWeight f n (n * 2 ^ n) = ((n * 2 ^ n : ℕ) : ℝ) *
      (f (((n * 2 ^ n - 1 : ℕ) : ℝ) / (2 ^ n : ℝ)) - f (((n * 2 ^ n : ℕ) : ℝ) / (2 ^ n : ℝ))) := by
  have hk1 : 1 ≤ n * 2 ^ n := Nat.mul_pos hn (by positivity)
  simp only [dyadicTentWeight_def, hk1, le_rfl, lt_irrefl, and_self, ↓reduceIte]

/-- The `k = 0` dyadic tent weight vanishes identically. -/
@[simp, grind =] theorem dyadicTentWeight_zero_right (f : ℝ → ℝ) (n : ℕ) :
    dyadicTentWeight f n 0 = 0 := by
  simp only [dyadicTentWeight_def, show ¬ (1 ≤ 0 ∧ 0 ≤ n * 2 ^ n) by omega, ↓reduceIte]

/-- `dyadicTentWeight f n k` vanishes for `k > n * 2 ^ n`. -/
theorem dyadicTentWeight_eq_zero_of_gt (f : ℝ → ℝ) {n k : ℕ} (hk : n * 2 ^ n < k) :
    dyadicTentWeight f n k = 0 := by
  simp only [dyadicTentWeight_def, show ¬ (1 ≤ k ∧ k ≤ n * 2 ^ n) by omega, ↓reduceIte]

/-- If `f` is convex and antitone on `[0, ∞)`, then `0 ≤ dyadicTentWeight f n k`. -/
theorem dyadicTentWeight_nonneg_of_antitoneOn {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (hf_anti : AntitoneOn f (Set.Ici 0)) (n k : ℕ) :
    0 ≤ dyadicTentWeight f n k := by
  rw [dyadicTentWeight_def]; split_ifs with hrange hlt
  · refine mul_nonneg (Nat.cast_nonneg k) ?_
    have hx : ((k - 1 : ℕ) : ℝ) / (2 ^ n : ℝ) ∈ Set.Ici (0 : ℝ) := show 0 ≤ _ by positivity
    have hz : ((k + 1 : ℕ) : ℝ) / (2 ^ n : ℝ) ∈ Set.Ici (0 : ℝ) := show 0 ≤ _ by positivity
    have hcvx := hf_cvx.2 hx hz (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, show (1 / 2 : ℝ) * (((k - 1 : ℕ) : ℝ) / 2 ^ n) +
      (1 / 2 : ℝ) * (((k + 1 : ℕ) : ℝ) / 2 ^ n) = (k : ℝ) / 2 ^ n by
        rw [Nat.cast_sub hrange.1, Nat.cast_add, Nat.cast_one]; ring] at hcvx
    linarith
  · exact mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr <|
      hf_anti (show (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) / 2 ^ n by positivity)
        (show (0 : ℝ) ≤ (k : ℝ) / 2 ^ n by positivity) (by gcongr; exact Nat.sub_le k 1))
  · exact le_rfl

/-- If `f` is convex and bounded above on `[0, ∞)`, then `0 ≤ dyadicTentWeight f n k`. -/
theorem dyadicTentWeight_nonneg {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (hf_bdd : BddAbove (f '' Set.Ici 0)) (n k : ℕ) :
    0 ≤ dyadicTentWeight f n k :=
  dyadicTentWeight_nonneg_of_antitoneOn hf_cvx
    (antitoneOn_Ici_of_convexOn_of_bddAbove hf_cvx hf_bdd) n k

/-- The level-`n` dyadic tent-comb approximant
$f_n(t) = f(n) + \sum_{k=1}^{n 2^n} w_{n, k}\, \Lambda_{k / 2^n}(t)$. -/
noncomputable def dyadicTentComb (f : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  f n + ∑ k ∈ Finset.Icc 1 (n * 2 ^ n),
    dyadicTentWeight f n k * tentKernel ((k : ℝ) / (2 ^ n : ℝ)) t

/-- Function-level unfolding of `TauCeti.dyadicTentComb`. -/
theorem dyadicTentComb_def (f : ℝ → ℝ) (n : ℕ) :
    dyadicTentComb f n = fun t ↦ f n + ∑ k ∈ Finset.Icc 1 (n * 2 ^ n),
      dyadicTentWeight f n k * tentKernel ((k : ℝ) / (2 ^ n : ℝ)) t := by ext t; rw [dyadicTentComb]

/-- Pointwise formula for `TauCeti.dyadicTentComb`. -/
@[grind =] theorem dyadicTentComb_apply (f : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    dyadicTentComb f n t = f n + ∑ k ∈ Finset.Icc 1 (n * 2 ^ n),
      dyadicTentWeight f n k * tentKernel ((k : ℝ) / (2 ^ n : ℝ)) t := by rw [dyadicTentComb]

/-- At level `n = 0`, `dyadicTentComb f 0` is identically equal to `f 0`. -/
@[simp, grind =] theorem dyadicTentComb_zero_left (f : ℝ → ℝ) (t : ℝ) :
    dyadicTentComb f 0 t = f 0 := by simp [dyadicTentComb_apply]

/-- `dyadicTentComb f n` is invariant under negation of `t`. -/
@[simp, grind =] theorem dyadicTentComb_neg (f : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    dyadicTentComb f n (-t) = dyadicTentComb f n t := by
  simp only [dyadicTentComb_apply, tentKernel_neg]

/-- `dyadicTentComb f n` depends on `t` only through `|t|`. -/
@[simp, grind =] theorem dyadicTentComb_abs (f : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    dyadicTentComb f n |t| = dyadicTentComb f n t := by
  simp only [dyadicTentComb_apply, tentKernel_abs]

/-- `dyadicTentComb f n` is an even function on `ℝ`. -/
theorem even_dyadicTentComb (f : ℝ → ℝ) (n : ℕ) : Function.Even (dyadicTentComb f n) :=
  dyadicTentComb_neg f n

/-- For `|t| ≥ n`, `dyadicTentComb f n t = f n`. -/
theorem dyadicTentComb_eq_of_le_abs (f : ℝ → ℝ) (n : ℕ) {t : ℝ} (ht : (n : ℝ) ≤ |t|) :
    dyadicTentComb f n t = f n := by
  rw [dyadicTentComb_apply, Finset.sum_eq_zero, add_zero]; intro k hk
  have hk_real : (k : ℝ) ≤ (n : ℝ) * (2 ^ n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
  rw [tentKernel_eq_zero_of_le_abs (((div_le_iff₀ (by positivity)).mpr hk_real).trans ht), mul_zero]

/-- For `t ≥ n`, `dyadicTentComb f n t = f n`. -/
theorem dyadicTentComb_eq_of_le (f : ℝ → ℝ) (n : ℕ) {t : ℝ} (ht : (n : ℝ) ≤ t) :
    dyadicTentComb f n t = f n := dyadicTentComb_eq_of_le_abs f n (ht.trans (le_abs_self t))

/-- **Exact piecewise-affine interpolation on dyadic subintervals.** -/
theorem dyadicTentComb_eq_affine_on_Icc (f : ℝ → ℝ) {n j : ℕ} {t : ℝ}
    (hj1 : 1 ≤ j) (hjn : j ≤ n * 2 ^ n)
    (ht_lo : ((j - 1 : ℕ) : ℝ) / (2 ^ n : ℝ) ≤ t) (ht_hi : t ≤ (j : ℝ) / (2 ^ n : ℝ)) :
    dyadicTentComb f n t = ((j : ℝ) - (2 ^ n : ℝ) * t) * f (((j - 1 : ℕ) : ℝ) / (2 ^ n : ℝ)) +
      ((2 ^ n : ℝ) * t - ((j - 1 : ℕ) : ℝ)) * f ((j : ℝ) / (2 ^ n : ℝ)) := by
  have hh_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have ht_nonneg : 0 ≤ t := le_trans (by positivity) ht_lo
  rw [dyadicTentComb_apply]
  rw [(Finset.sum_subset (Finset.Icc_subset_Icc_left hj1) fun k hk hnot ↦ by
    have hkj : k ≤ j - 1 := by rw [Finset.mem_Icc] at hk hnot; omega
    rw [tentKernel_eq_zero_of_le_abs
      (by rw [abs_of_nonneg ht_nonneg]; exact le_trans (by gcongr) ht_lo), mul_zero]).symm]
  let δ : ℕ → ℝ := fun r ↦
    if r ≤ n * 2 ^ n then f (((r - 1 : ℕ) : ℝ) / 2 ^ n) - f ((r : ℝ) / 2 ^ n) else 0
  have hδ_end : δ (n * 2 ^ n + 1) = 0 := by
    simp only [δ, show ¬ (n * 2 ^ n + 1 ≤ n * 2 ^ n) by omega, ↓reduceIte]
  have hweight_eq {k : ℕ} (hk : k ∈ Finset.Icc j (n * 2 ^ n)) :
      dyadicTentWeight f n k = (k : ℝ) * (δ k - δ (k + 1)) := by
    obtain ⟨hkj, hkM⟩ := Finset.mem_Icc.mp hk
    have hk1 : 1 ≤ k := le_trans hj1 hkj
    rcases lt_or_eq_of_le hkM with hlt | rfl
    · rw [dyadicTentWeight_of_lt f hk1 hlt]
      have hk1M : k + 1 ≤ n * 2 ^ n := hlt
      simp only [δ, hkM, hk1M, ↓reduceIte, Nat.add_sub_cancel]; ring
    · rw [hδ_end, sub_zero]
      simp only [dyadicTentWeight_def, hk1, le_rfl, lt_irrefl, and_self, δ, ↓reduceIte]
  have hterm_eq : (∑ k ∈ Finset.Icc j (n * 2 ^ n),
      dyadicTentWeight f n k * tentKernel ((k : ℝ) / 2 ^ n) t) = ∑ k ∈ Finset.Ico j (n * 2 ^ n + 1),
        ((((k : ℝ) - (2 ^ n : ℝ) * t) * δ k - (((k + 1 : ℕ) : ℝ) - (2 ^ n : ℝ) * t) * δ (k + 1)) +
          δ (k + 1)) := by
    rw [← Order.succ_eq_add_one, Finset.Ico_succ_right_eq_Icc j (n * 2 ^ n)]
    refine Finset.sum_congr rfl fun k hk_icc ↦ ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hj1.trans (Finset.mem_Icc.mp hk_icc).1))
    have hkh : |t| ≤ (k : ℝ) / 2 ^ n := by
      rw [abs_of_nonneg ht_nonneg]
      exact ht_hi.trans (by gcongr; exact (Finset.mem_Icc.mp hk_icc).1)
    rw [hweight_eq hk_icc, tentKernel_of_abs_le (div_pos hk_pos hh_pos) hkh,
      show 1 - |t| / ((k : ℝ) / (2 ^ n : ℝ)) = ((k : ℝ) - (2 ^ n : ℝ) * t) / (k : ℝ) by
        rw [abs_of_nonneg ht_nonneg]; field_simp [hk_pos.ne', hh_pos.ne'],
      Nat.cast_add, Nat.cast_one]
    field_simp [hk_pos.ne']; ring
  rw [hterm_eq, Finset.sum_add_distrib]
  have htel1 : ∑ k ∈ Finset.Ico j (n * 2 ^ n + 1), (((k : ℝ) - (2 ^ n : ℝ) * t) * δ k -
      (((k + 1 : ℕ) : ℝ) - (2 ^ n : ℝ) * t) * δ (k + 1)) = ((j : ℝ) - (2 ^ n : ℝ) * t) * δ j := by
    have hsum1 := Finset.sum_Ico_sub (fun k : ℕ ↦ -(((k : ℝ) - (2 ^ n : ℝ) * t) * δ k))
      (Nat.le_succ_of_le hjn)
    simp only [neg_sub_neg, Nat.succ_eq_add_one] at hsum1; rw [hsum1, hδ_end, mul_zero, sub_zero]
  have htel2 : ∑ k ∈ Finset.Ico j (n * 2 ^ n + 1), δ (k + 1) = f ((j : ℝ) / 2 ^ n) - f n := by
    rw [Finset.sum_Ico_succ_top hjn, hδ_end, add_zero, show ∑ k ∈ Finset.Ico j (n * 2 ^ n),
      δ (k + 1) = ∑ k ∈ Finset.Ico j (n * 2 ^ n), (f ((k : ℝ) / 2 ^ n) -
        f (((k + 1 : ℕ) : ℝ) / 2 ^ n)) from Finset.sum_congr rfl fun k hk ↦ by
          have hk1M : k + 1 ≤ n * 2 ^ n := (Finset.mem_Ico.mp hk).2
          simp only [δ, hk1M, ↓reduceIte, Nat.add_sub_cancel]]
    have hsum2 := Finset.sum_Ico_sub (fun k : ℕ ↦ -f ((k : ℝ) / 2 ^ n)) hjn
    simp only [neg_sub_neg] at hsum2; rw [hsum2]; congr 1
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_right₀ _ hh_pos.ne']
  have hδj : δ j = f (((j - 1 : ℕ) : ℝ) / 2 ^ n) - f ((j : ℝ) / 2 ^ n) := by
    simp only [δ, hjn, ↓reduceIte]
  rw [htel1, htel2, hδj, Nat.cast_sub hj1, Nat.cast_one]; ring

/-- **Node interpolation.** At every grid node `j / 2 ^ n` (`j ≤ n * 2 ^ n`), `dyadicTentComb f n`
agrees with `f`. -/
theorem dyadicTentComb_node (f : ℝ → ℝ) {n j : ℕ} (hjn : j ≤ n * 2 ^ n) :
    dyadicTentComb f n ((j : ℝ) / (2 ^ n : ℝ)) = f ((j : ℝ) / (2 ^ n : ℝ)) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp
    · simpa using dyadicTentComb_eq_affine_on_Icc f le_rfl (Nat.mul_pos hn_pos (by positivity))
        (t := 0) (by simp) (by positivity)
  · rw [dyadicTentComb_eq_affine_on_Icc f hj1 hjn (by gcongr; exact Nat.sub_le j 1) le_rfl,
      mul_div_cancel₀ _ (show (2 ^ n : ℝ) ≠ 0 by positivity), sub_self, zero_mul, zero_add,
      Nat.cast_sub hj1, Nat.cast_one]; ring

/-- At the origin `t = 0`, `dyadicTentComb f n 0 = f 0`. -/
@[simp, grind =] theorem dyadicTentComb_zero_right (f : ℝ → ℝ) (n : ℕ) :
    dyadicTentComb f n 0 = f 0 := by
  simpa using dyadicTentComb_node f (n := n) (j := 0) (Nat.zero_le _)

/-- `dyadicTentComb f n` is continuous on `ℝ`. -/
@[fun_prop] theorem continuous_dyadicTentComb (f : ℝ → ℝ) (n : ℕ) :
    Continuous (dyadicTentComb f n) := by
  rw [dyadicTentComb_def]; refine continuous_const.add ?_
  classical
  induction (Finset.Icc 1 (n * 2 ^ n)) using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]; exact (continuous_const.mul (continuous_tentKernel _)).add ih

/-- If `f` is convex, antitone, and nonnegative on `[0, ∞)`, then `0 ≤ dyadicTentComb f n t`. -/
theorem dyadicTentComb_nonneg_of_antitoneOn {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (hf_anti : AntitoneOn f (Set.Ici 0))
    (hf_nonneg : ∀ t ≥ 0, 0 ≤ f t) (n : ℕ) (t : ℝ) : 0 ≤ dyadicTentComb f n t := by
  rw [dyadicTentComb_apply]
  exact add_nonneg (hf_nonneg n (Nat.cast_nonneg n)) (Finset.sum_nonneg fun k _ ↦
    mul_nonneg (dyadicTentWeight_nonneg_of_antitoneOn hf_cvx hf_anti n k) (tentKernel_nonneg _ _))

/-- If `f` is convex, bounded above, and nonnegative on `[0, ∞)`, then
`0 ≤ dyadicTentComb f n t`. -/
theorem dyadicTentComb_nonneg {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (hf_bdd : BddAbove (f '' Set.Ici 0))
    (hf_nonneg : ∀ t ≥ 0, 0 ≤ f t) (n : ℕ) (t : ℝ) : 0 ≤ dyadicTentComb f n t :=
  dyadicTentComb_nonneg_of_antitoneOn hf_cvx
    (antitoneOn_Ici_of_convexOn_of_bddAbove hf_cvx hf_bdd) hf_nonneg n t

/-- **Pointwise convergence of dyadic tent-comb approximants** for `f` convex on `[0, ∞)`. -/
theorem tendsto_dyadicTentComb {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ici 0) f)
    {t : ℝ} (ht : 0 ≤ t) : Tendsto (fun n ↦ dyadicTentComb f n t) atTop (𝓝 (f t)) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [dyadicTentComb_zero_right]; exact tendsto_const_nhds
  · have hcont_t := (continuousOn_Ioi_of_convexOn hf_cvx).continuousAt (Ioi_mem_nhds ht_pos)
    let j : ℕ → ℕ := fun n ↦ ⌊(2 ^ n : ℝ) * t⌋₊ + 1
    let aSeq : ℕ → ℝ := fun n ↦ ((j n - 1 : ℕ) : ℝ) / (2 ^ n : ℝ)
    let bSeq : ℕ → ℝ := fun n ↦ (j n : ℝ) / (2 ^ n : ℝ)
    have hinv_tendsto : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    have ha_bounds (n : ℕ) : t - (1 / 2 : ℝ) ^ n ≤ aSeq n ∧ aSeq n ≤ t := by
      have hp : (0 : ℝ) < 2 ^ n := by positivity
      dsimp only [aSeq, j]; rw [Nat.add_sub_cancel]
      refine ⟨(le_div_iff₀ hp).mpr ?_,
        (div_le_iff₀ hp).mpr (by linarith [Nat.floor_le (show 0 ≤ (2 ^ n : ℝ) * t by positivity)])⟩
      have hs : (t - (1 / 2 : ℝ) ^ n) * (2 ^ n : ℝ) = (2 ^ n : ℝ) * t - 1 := by
        rw [one_div, inv_pow, sub_mul, inv_mul_cancel₀ hp.ne']; ring
      linarith [Nat.lt_floor_add_one ((2 ^ n : ℝ) * t)]
    have ha_tendsto : Tendsto aSeq atTop (𝓝 t) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_const_nhds.sub hinv_tendsto)
        tendsto_const_nhds (fun n ↦ (ha_bounds n).1) (fun n ↦ (ha_bounds n).2)
    have hb_tendsto : Tendsto bSeq atTop (𝓝 t) := by
      rw [show bSeq = fun n ↦ aSeq n + (1 / 2 : ℝ) ^ n from funext fun n ↦ by
        dsimp only [aSeq, bSeq, j]
        rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_div, one_div, ← inv_pow]; ring]
      simpa using ha_tendsto.add hinv_tendsto
    have hfa_tendsto : Tendsto (fun n ↦ f (aSeq n)) atTop (𝓝 (f t)) :=
      hcont_t.tendsto.comp ha_tendsto
    have hfb_tendsto : Tendsto (fun n ↦ f (bSeq n)) atTop (𝓝 (f t)) :=
      hcont_t.tendsto.comp hb_tendsto
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [eventually_gt_atTop ⌊t⌋₊,
      (Metric.tendsto_nhds.mp hfa_tendsto) (ε / 2) (half_pos hε),
      (Metric.tendsto_nhds.mp hfb_tendsto) (ε / 2) (half_pos hε)] with n hn hfa hfb
    have htn : t < (n : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one t) (by exact_mod_cast hn)
    have hjn : j n ≤ n * 2 ^ n := Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).mpr <| by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      nlinarith [show (0 : ℝ) < 2 ^ n by positivity])
    have hj1 : 1 ≤ j n := Nat.le_add_left 1 _
    have ht_lo : aSeq n ≤ t := (ha_bounds n).2
    have ht_hi : t ≤ bSeq n := (le_div_iff₀ (by positivity)).mpr
      (by have := (Nat.lt_floor_add_one ((2 ^ n : ℝ) * t)).le; dsimp only [j]; push_cast; linarith)
    change dist (dyadicTentComb f n t) (f t) < ε
    rw [dyadicTentComb_eq_affine_on_Icc f hj1 hjn ht_lo ht_hi, Real.dist_eq]
    let θ : ℝ := (2 ^ n : ℝ) * t - ((j n - 1 : ℕ) : ℝ)
    have hθ0 : 0 ≤ θ := by
      dsimp only [θ]; dsimp only [aSeq] at ht_lo
      linarith [(div_le_iff₀ (show (0 : ℝ) < 2 ^ n by positivity)).mp ht_lo]
    have h1θ0 : 0 ≤ 1 - θ := by
      dsimp only [θ]; dsimp only [bSeq] at ht_hi
      have := (le_div_iff₀ (show (0 : ℝ) < 2 ^ n by positivity)).mp ht_hi
      rw [Nat.cast_sub hj1, Nat.cast_one]; linarith
    change |((j n : ℝ) - (2 ^ n : ℝ) * t) * f (aSeq n) + θ * f (bSeq n) - f t| < ε
    rw [show (j n : ℝ) - (2 ^ n : ℝ) * t = 1 - θ by
        dsimp only [θ]; rw [Nat.cast_sub hj1, Nat.cast_one]; ring,
      show (1 - θ) * f (aSeq n) + θ * f (bSeq n) - f t =
        (1 - θ) * (f (aSeq n) - f t) + θ * (f (bSeq n) - f t) by ring]
    rw [Real.dist_eq] at hfa hfb; refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul, abs_mul, abs_of_nonneg h1θ0, abs_of_nonneg hθ0]
    rcases eq_or_lt_of_le h1θ0 with h0 | hpos
    · rw [← h0, show θ = 1 by linarith, zero_mul, zero_add, one_mul]
      exact hfb.trans (half_lt_self hε)
    · linarith [mul_le_mul_of_nonneg_left hfb.le hθ0, mul_lt_mul_of_pos_left hfa hpos,
        half_lt_self hε]

/-- Positive definiteness of `dyadicTentComb f n` when `f` is convex, antitone, and nonnegative. -/
theorem isPositiveDefiniteSub_dyadicTentComb_of_antitoneOn {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (hf_anti : AntitoneOn f (Set.Ici 0))
    (hf_nonneg : ∀ t ≥ 0, 0 ≤ f t) (n : ℕ) :
    IsPositiveDefiniteSub (fun t : ℝ ↦ (dyadicTentComb f n t : ℂ)) := by
  rw [show (fun t : ℝ ↦ (dyadicTentComb f n t : ℂ)) = fun t : ℝ ↦ (f n : ℂ) +
      ∑ k ∈ Finset.Icc 1 (n * 2 ^ n),
        dyadicTentWeight f n k • (tentKernel ((k : ℝ) / (2 ^ n : ℝ)) t : ℂ) from funext fun t ↦ by
      rw [dyadicTentComb_apply]; push_cast; simp [Complex.real_smul]]
  exact (isPositiveDefiniteSub_const
    (RCLike.ofReal_nonneg.mpr (hf_nonneg n (Nat.cast_nonneg n)))).add
    (IsPositiveDefiniteSub.sum fun k _ ↦ (isPositiveDefiniteSub_tentKernel _).real_smul
      (dyadicTentWeight_nonneg_of_antitoneOn hf_cvx hf_anti n k))

/-- Positive definiteness of `dyadicTentComb f n` when `f` is convex, bounded above, and
nonnegative on `[0, ∞)`. -/
theorem isPositiveDefiniteSub_dyadicTentComb {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (hf_bdd : BddAbove (f '' Set.Ici 0))
    (hf_nonneg : ∀ t ≥ 0, 0 ≤ f t) (n : ℕ) :
    IsPositiveDefiniteSub (fun t : ℝ ↦ (dyadicTentComb f n t : ℂ)) :=
  isPositiveDefiniteSub_dyadicTentComb_of_antitoneOn hf_cvx
    (antitoneOn_Ici_of_convexOn_of_bddAbove hf_cvx hf_bdd) hf_nonneg n

end ConvexInterpolation

/-! ### 4. Pólya's convexity criterion and symmetric $\alpha$-stable laws -/

section PolyaCriterion

private lemma apply_abs_of_even {F : ℝ → ℝ} (hEven : Function.Even F) (t : ℝ) : F |t| = F t := by
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_neg ht, hEven t]

private lemma tendsto_sinc_mul_atTop {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun r : ℝ ↦ Real.sinc (r * x)) atTop (𝓝 0) := by
  have hx_pos : 0 < |x| := abs_pos.mpr hx
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ⟨max 1 ((|x| * ε)⁻¹ + 1), fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hr)
  have hr_gt : (|x| * ε)⁻¹ < r := lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans hr)
  rw [Real.dist_eq, sub_zero, Real.sinc_of_ne_zero (mul_ne_zero hr_pos.ne' hx), abs_div, abs_mul,
    abs_of_pos hr_pos]
  exact (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)).trans_lt
    ((div_lt_iff₀ (mul_pos hr_pos hx_pos)).mpr
      (by linarith [(inv_lt_iff_one_lt_mul₀ (mul_pos hx_pos hε)).mp hr_gt]))

private lemma tendsto_inv_two_mul_integral_charFun_sub {μ : Measure ℝ} [IsFiniteMeasure μ]
    (x₀ : ℝ) :
    Tendsto (fun T : ℝ ↦ ((2 * T : ℝ)⁻¹ : ℂ) * ∫ t in -T..T, charFun (μ.map (· - x₀)) t)
      atTop (𝓝 (μ.real {x₀} : ℂ)) := by
  let ν : Measure ℝ := μ.map (· - x₀)
  have hsinc : Tendsto (fun T : ℝ ↦ ∫ x, Real.sinc (T * x) ∂ν)
      atTop (𝓝 (∫ x, ({0} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) x ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ (1 : ℝ))
      (Eventually.of_forall fun T ↦ (by fun_prop))
      (Eventually.of_forall fun T ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]; exact Real.abs_sinc_le_one (T * x))
      (integrable_const (1 : ℝ)) (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x = 0
    · subst hx; simp
    · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hx)]
      exact tendsto_sinc_mul_atTop hx
  have hind : ∫ x, ({0} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) x ∂ν = μ.real {x₀} := by
    rw [integral_indicator_const (1 : ℝ) (measurableSet_singleton 0), smul_eq_mul, mul_one,
      map_measureReal_apply (by fun_prop) (measurableSet_singleton 0)]
    congr 1; ext x; simp [sub_eq_zero]
  rw [hind] at hsinc
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp hsinc).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  dsimp only [Function.comp_apply]; rw [integral_charFun_Icc (μ := ν) hT]
  have h2T : (2 * (T : ℂ)) ≠ 0 := by norm_cast; positivity
  push_cast; rw [← mul_assoc, inv_mul_cancel₀ h2T, one_mul]

private lemma norm_charFun_map_sub (μ : Measure ℝ) (x₀ t : ℝ) :
    ‖charFun (μ.map (· - x₀)) t‖ = ‖charFun μ t‖ := by
  rw [charFun_apply_real, charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
  have heq : (fun x : ℝ ↦ Complex.exp ((t : ℂ) * ((x - x₀ : ℝ) : ℂ) * Complex.I)) =
      fun x : ℝ ↦ Complex.exp (-(t * x₀ * Complex.I)) * Complex.exp (t * x * Complex.I) := by
    ext x; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [heq, integral_const_mul, norm_mul,
    show -((t : ℂ) * x₀ * Complex.I) = ((-t * x₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma tendsto_cesaro_even_antitone {F : ℝ → ℝ}
    (hEven : Function.Even F) (hCont : Continuous F)
    (hAnti : AntitoneOn F (Set.Ici 0)) (hBelow : BddBelow (F '' Set.Ici 0)) :
    Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ t in -T..T, F t) atTop (𝓝 (sInf (F '' Set.Ici 0))) := by
  let c : ℝ := sInf (F '' Set.Ici 0)
  have hlim := tendsto_atTop_sInf_of_antitoneOn_of_bddBelow hAnti hBelow
  have hInt (a b : ℝ) := hCont.intervalIntegrable (μ := volume) a b
  have hsymm {T : ℝ} (hT : 0 < T) : (2 * T)⁻¹ * ∫ t in -T..T, F t = T⁻¹ * ∫ t in 0..T, F t := by
    have hc := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := T) F).symm
    rw [neg_zero] at hc
    rw [← intervalIntegral.integral_add_adjacent_intervals (hInt (-T) 0) (hInt 0 T),
      hc.trans (intervalIntegral.integral_congr fun t _ ↦ hEven t), ← two_mul]; field_simp [hT.ne']
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
  let M : ℝ := max 1 M₀
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  filter_upwards [eventually_gt_atTop (max M (2 * M * (F 0 - c) / ε + 1))] with T hT
  have hM_lt_T : M < T := lt_of_le_of_lt (le_max_left _ _) hT
  have hT_pos : 0 < T := hM_pos.trans hM_lt_T
  change dist ((2 * T)⁻¹ * ∫ t in -T..T, F t) c < ε
  rw [hsymm hT_pos, Real.dist_eq]
  have hlower : c ≤ T⁻¹ * ∫ t in (0 : ℝ)..T, F t := by
    have hge := intervalIntegral.integral_mono_on hT_pos.le (intervalIntegrable_const (c := c))
      (hInt 0 T) fun t ht ↦ sInf_image_Ici_le_of_bddBelow hBelow ht.1
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hge; rwa [le_inv_mul_iff₀ hT_pos]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hInt 0 M) (hInt M T)
  have h1 : ∫ t in (0 : ℝ)..M, F t ≤ M * F 0 := by
    have hm := intervalIntegral.integral_mono_on hM_pos.le (hInt 0 M)
      (intervalIntegrable_const (c := F 0))
      fun t ht ↦ hAnti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht.1 ht.1
    rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
  have h2 : ∫ t in M..T, F t ≤ (T - M) * (c + ε / 2) := by
    have hm := intervalIntegral.integral_mono_on hM_lt_T.le (hInt M T)
      (intervalIntegrable_const (c := c + ε / 2)) fun t ht ↦ by
        have hd := hM₀ t ((le_max_right _ _).trans ht.1)
        rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).2]
    rwa [intervalIntegral.integral_const, smul_eq_mul] at hm
  have hdiv_le : T⁻¹ * ∫ t in (0 : ℝ)..T, F t ≤ (c + ε / 2) + M * (F 0 - c) / T := by
    rw [inv_mul_le_iff₀ hT_pos, show T * ((c + ε / 2) + M * (F 0 - c) / T) =
      T * (c + ε / 2) + M * (F 0 - c) by field_simp [hT_pos.ne'], ← hsplit]
    nlinarith [hM_pos]
  have htail_lt : M * (F 0 - c) / T < ε / 2 := by
    rw [div_lt_iff₀ hT_pos]
    have h := mul_lt_mul_of_pos_left (lt_of_le_of_lt (le_max_right _ _) hT) hε
    field_simp [hε.ne'] at h; linarith
  rw [abs_of_nonneg (sub_nonneg.mpr hlower)]; linarith

/-- Every even function convex on `[0, ∞)` and continuous at `0` is continuous on `ℝ`. -/
theorem continuous_of_even_of_convexOn_of_continuousAt_zero {F : ℝ → ℝ}
    (hEven : Function.Even F) (hCvx : ConvexOn ℝ (Set.Ici 0) F) (hCont0 : ContinuousAt F 0) :
    Continuous F := by
  rw [show F = F ∘ abs from funext fun t ↦ (apply_abs_of_even hEven t).symm]
  exact (hCvx.continuousOn_Ici hCont0.continuousWithinAt).comp_continuous continuous_abs abs_nonneg

/-- **Pólya's positive-definiteness criterion (antitone form).** -/
theorem isPositiveDefiniteSub_of_polya_antitoneOn {F : ℝ → ℝ} (hEven : Function.Even F)
    (hNonneg : ∀ t ≥ 0, 0 ≤ F t) (hAnti : AntitoneOn F (Set.Ici 0))
    (hCvx : ConvexOn ℝ (Set.Ici 0) F) : IsPositiveDefiniteSub (fun t : ℝ ↦ (F t : ℂ)) := by
  refine IsPositiveDefiniteSub.of_tendsto (l := (atTop : Filter ℕ))
    (F := fun (n : ℕ) (t : ℝ) ↦ (dyadicTentComb F n t : ℂ))
    (Eventually.of_forall fun n ↦
      isPositiveDefiniteSub_dyadicTentComb_of_antitoneOn hCvx hAnti hNonneg n)
    fun t ↦ Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
  simp_rw [← dyadicTentComb_abs F _ t, ← apply_abs_of_even hEven t]
  exact tendsto_dyadicTentComb hCvx (abs_nonneg t)

/-- **Pólya's positive-definiteness criterion (bounded-above form).** -/
theorem isPositiveDefiniteSub_of_polya {F : ℝ → ℝ} (hEven : Function.Even F)
    (hNonneg : ∀ t ≥ 0, 0 ≤ F t) (hBdd : BddAbove (F '' Set.Ici 0))
    (hCvx : ConvexOn ℝ (Set.Ici 0) F) : IsPositiveDefiniteSub (fun t : ℝ ↦ (F t : ℂ)) :=
  isPositiveDefiniteSub_of_polya_antitoneOn hEven hNonneg
    (antitoneOn_Ici_of_convexOn_of_bddAbove hCvx hBdd) hCvx

/-- **Pólya's convexity criterion (antitone form).** -/
theorem polya_criterion_antitoneOn {F : ℝ → ℝ} (hEven : Function.Even F)
    (hNonneg : ∀ t ≥ 0, 0 ≤ F t) (hAnti : AntitoneOn F (Set.Ici 0))
    (hCvx : ConvexOn ℝ (Set.Ici 0) F) (hCont0 : ContinuousAt F 0) :
    Continuous F ∧ IsPositiveDefiniteSub (fun t : ℝ ↦ (F t : ℂ)) ∧
      (∃! μ : Measure ℝ, IsFiniteMeasure μ ∧ ∀ t : ℝ, charFun μ t = (F t : ℂ)) ∧
      ∀ μ : Measure ℝ, IsFiniteMeasure μ → (∀ t : ℝ, charFun μ t = (F t : ℂ)) →
        μ.real Set.univ = F 0 ∧ μ.real {0} = sInf (F '' Set.Ici 0) := by
  have hCont := continuous_of_even_of_convexOn_of_continuousAt_zero hEven hCvx hCont0
  have hPD := isPositiveDefiniteSub_of_polya_antitoneOn hEven hNonneg hAnti hCvx
  have hEx : ∃! μ : Measure ℝ, IsFiniteMeasure μ ∧ ∀ t : ℝ, charFun μ t = (F t : ℂ) := by
    simp_rw [← funext_iff (f := charFun _)]
    exact (bochner_charFun (fun t : ℝ ↦ (F t : ℂ))).mp ⟨Complex.continuous_ofReal.comp hCont, hPD⟩
  refine ⟨hCont, hPD, hEx, fun μ hμ hchar ↦ ⟨?_, ?_⟩⟩
  · have h0 := hchar 0; rw [charFun_zero] at h0; exact Complex.ofReal_injective h0
  · have hBelow : BddBelow (F '' Set.Ici 0) := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact hNonneg t ht⟩
    have h1 := tendsto_inv_two_mul_integral_charFun_sub (μ := μ) 0
    rw [show μ.map (· - (0 : ℝ)) = μ by simp] at h1
    have h2 : Tendsto (fun T : ℝ ↦ ((2 * T : ℝ)⁻¹ : ℂ) * ∫ t in -T..T, charFun μ t)
        atTop (𝓝 ((sInf (F '' Set.Ici 0) : ℝ) : ℂ)) := by
      refine (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_cesaro_even_antitone hEven hCont hAnti hBelow)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T _
      simp_rw [hchar, intervalIntegral.integral_ofReal]
      simp only [Function.comp_apply, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat]
    exact Complex.ofReal_injective (tendsto_nhds_unique h1 h2)

/-- **Pólya's convexity criterion.** Every even nonnegative function bounded above and convex on
`[0, ∞)` and continuous at `0` is continuous and positive definite, hence represented by a unique
finite Borel measure `μ` with `μ.real Set.univ = F 0` and `μ.real {0} = sInf (F '' Set.Ici 0)`. -/
theorem polya_criterion {F : ℝ → ℝ} (hEven : Function.Even F) (hNonneg : ∀ t ≥ 0, 0 ≤ F t)
    (hBdd : BddAbove (F '' Set.Ici 0)) (hCvx : ConvexOn ℝ (Set.Ici 0) F)
    (hCont0 : ContinuousAt F 0) :
    Continuous F ∧ IsPositiveDefiniteSub (fun t : ℝ ↦ (F t : ℂ)) ∧
      (∃! μ : Measure ℝ, IsFiniteMeasure μ ∧ ∀ t : ℝ, charFun μ t = (F t : ℂ)) ∧
      ∀ μ : Measure ℝ, IsFiniteMeasure μ → (∀ t : ℝ, charFun μ t = (F t : ℂ)) →
        μ.real Set.univ = F 0 ∧ μ.real {0} = sInf (F '' Set.Ici 0) :=
  polya_criterion_antitoneOn hEven hNonneg
    (antitoneOn_Ici_of_convexOn_of_bddAbove hCvx hBdd) hCvx hCont0

/-- **Normalized Pólya criterion for probability measures (`F 0 = 1`).** -/
theorem polya_criterion_probabilityMeasure {F : ℝ → ℝ} (hEven : Function.Even F)
    (hNonneg : ∀ t ≥ 0, 0 ≤ F t) (hBdd : BddAbove (F '' Set.Ici 0))
    (hCvx : ConvexOn ℝ (Set.Ici 0) F) (hCont0 : ContinuousAt F 0) (hF0 : F 0 = 1) :
    ∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧ ∀ t : ℝ, charFun μ t = (F t : ℂ) := by
  have hCont := continuous_of_even_of_convexOn_of_continuousAt_zero hEven hCvx hCont0
  have hPD := isPositiveDefiniteSub_of_polya hEven hNonneg hBdd hCvx
  simp_rw [← funext_iff (f := charFun _)]
  exact (bochner_charFun_probabilityMeasure (fun t : ℝ ↦ (F t : ℂ))).mp
    ⟨Complex.continuous_ofReal.comp hCont, hPD, by rw [hF0, Complex.ofReal_one]⟩

/-- **Atomlessness under Pólya's criterion (`Tendsto F atTop (𝓝 0)`).** -/
theorem nullSingletonClass_of_polya {F : ℝ → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hEven : Function.Even F) (hNonneg : ∀ t ≥ 0, 0 ≤ F t) (hBdd : BddAbove (F '' Set.Ici 0))
    (hCvx : ConvexOn ℝ (Set.Ici 0) F) (hCont0 : ContinuousAt F 0) (hlim0 : Tendsto F atTop (𝓝 0))
    (hchar : ∀ t : ℝ, charFun μ t = (F t : ℂ)) : NullSingletonClass μ := by
  have hCont := continuous_of_even_of_convexOn_of_continuousAt_zero hEven hCvx hCont0
  have hAnti := antitoneOn_Ici_of_convexOn_of_bddAbove hCvx hBdd
  have hBelow : BddBelow (F '' Set.Ici 0) := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact hNonneg t ht⟩
  have hsInf0 : sInf (F '' Set.Ici 0) = 0 :=
    tendsto_nhds_unique (tendsto_atTop_sInf_of_antitoneOn_of_bddBelow hAnti hBelow) hlim0
  have hces0 : Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ t in -T..T, F t) atTop (𝓝 0) := by
    simpa [hsInf0] using tendsto_cesaro_even_antitone hEven hCont hAnti hBelow
  refine ⟨fun x₀ ↦ ?_⟩
  have hnorm_lim : Tendsto
      (fun T : ℝ ↦ ‖((2 * T : ℝ)⁻¹ : ℂ) * ∫ t in -T..T, charFun (μ.map (· - x₀)) t‖)
      atTop (𝓝 (μ.real {x₀})) := by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg] using
      (tendsto_inv_two_mul_integral_charFun_sub (μ := μ) x₀).norm
  have hle : μ.real {x₀} ≤ 0 := by
    refine le_of_tendsto_of_tendsto hnorm_lim hces0 ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    gcongr
    refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans_eq
      (intervalIntegral.integral_congr fun t _ ↦ ?_)
    rw [norm_charFun_map_sub μ x₀ t, hchar t, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (apply_abs_of_even hEven t ▸ hNonneg |t| (abs_nonneg t))]
  exact (measureReal_eq_zero_iff (μ := μ) (s := {x₀})).mp (le_antisymm hle measureReal_nonneg)

private lemma bddAbove_exp_neg_mul_abs_rpow {α c : ℝ} (hc : 0 ≤ c) :
    BddAbove ((fun t : ℝ ↦ Real.exp (-c * |t| ^ α)) '' Set.Ici 0) := ⟨1, by
  rintro _ ⟨t, _, rfl⟩
  exact Real.exp_le_one_iff.mpr (by nlinarith [Real.rpow_nonneg (abs_nonneg t) α])⟩

/-- For `0 ≤ α ≤ 1` and `0 ≤ c`, `t ↦ Real.exp (-c * |t| ^ α)` is convex on `[0, ∞)`. -/
theorem convexOn_Ici_exp_neg_mul_abs_rpow {α c : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hc : 0 ≤ c) :
    ConvexOn ℝ (Set.Ici 0) (fun t : ℝ ↦ Real.exp (-c * |t| ^ α)) := by
  have hneg_cvx := ((Real.concaveOn_rpow hα0 hα1).smul hc).neg
  have hcvx : ConvexOn ℝ (Set.Ici 0) (fun t : ℝ ↦ Real.exp (-(c * t ^ α))) :=
    ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦
      (Real.exp_monotone (hneg_cvx.2 hx hy ha hb hab)).trans
        (convexOn_exp.2 (Set.mem_univ (-(c * x ^ α))) (Set.mem_univ (-(c * y ^ α))) ha hb hab)⟩
  exact hcvx.congr fun t ht ↦ by rw [abs_of_nonneg ht, neg_mul]

/-- For `0 ≤ α` and `c : ℝ`, `t ↦ Real.exp (-c * |t| ^ α)` is continuous on `ℝ`. -/
@[fun_prop] theorem continuous_exp_neg_mul_abs_rpow {α : ℝ} (hα0 : 0 ≤ α) (c : ℝ) :
    Continuous (fun t : ℝ ↦ Real.exp (-c * |t| ^ α)) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hα0))

/-- For `0 ≤ α ≤ 1` and `0 ≤ c`, `t ↦ (Real.exp (-c * |t| ^ α) : ℂ)` is positive definite on `ℝ`. -/
theorem isPositiveDefiniteSub_exp_neg_mul_abs_rpow {α c : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hc : 0 ≤ c) :
    IsPositiveDefiniteSub (fun t : ℝ ↦ (Real.exp (-c * |t| ^ α) : ℂ)) :=
  isPositiveDefiniteSub_of_polya (fun t ↦ by simp) (fun t _ ↦ (Real.exp_pos _).le)
    (bddAbove_exp_neg_mul_abs_rpow hc) (convexOn_Ici_exp_neg_mul_abs_rpow hα0 hα1 hc)

/-- **Symmetric $\alpha$-stable laws via Pólya's criterion (`0 < α ≤ 1`, `0 ≤ c`).** -/
theorem existsUnique_probabilityMeasure_charFun_exp_neg_mul_abs_rpow {α c : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hc : 0 ≤ c) :
    ∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧
      ∀ t : ℝ, charFun μ t = (Real.exp (-c * |t| ^ α) : ℂ) :=
  polya_criterion_probabilityMeasure (fun t ↦ by simp) (fun t _ ↦ (Real.exp_pos _).le)
    (bddAbove_exp_neg_mul_abs_rpow hc) (convexOn_Ici_exp_neg_mul_abs_rpow hα0.le hα1 hc)
    (continuous_exp_neg_mul_abs_rpow hα0.le c).continuousAt
    (by rw [abs_zero, Real.zero_rpow hα0.ne', mul_zero, Real.exp_zero])

/-- **Atomlessness of nondegenerate symmetric $\alpha$-stable laws (`0 < α ≤ 1`, `0 < c`).** -/
theorem nullSingletonClass_of_charFun_exp_neg_mul_abs_rpow {α c : ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hα0 : 0 < α) (hα1 : α ≤ 1) (hc : 0 < c)
    (hchar : ∀ t : ℝ, charFun μ t = (Real.exp (-c * |t| ^ α) : ℂ)) : NullSingletonClass μ := by
  have hlim0 : Tendsto (fun t : ℝ ↦ Real.exp (-c * |t| ^ α)) atTop (𝓝 0) := by
    have h1 := Filter.Tendsto.const_mul_atTop hc (tendsto_rpow_atTop hα0)
    refine (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    dsimp only [Function.comp_apply]; rw [abs_of_nonneg ht, neg_mul]
  exact nullSingletonClass_of_polya (fun t ↦ by simp) (fun t _ ↦ (Real.exp_pos _).le)
    (bddAbove_exp_neg_mul_abs_rpow hc.le) (convexOn_Ici_exp_neg_mul_abs_rpow hα0.le hα1 hc.le)
    (continuous_exp_neg_mul_abs_rpow hα0.le c).continuousAt hlim0 hchar

end PolyaCriterion

/-! ### 5. Sharpness and non-vacuity witnesses -/

section SharpnessWitnesses

/-- The Cauchy profile `t ↦ Real.exp (-|t|)` is convex on `[0, ∞)`. -/
theorem convexOn_Ici_exp_neg_abs : ConvexOn ℝ (Set.Ici 0) (fun t : ℝ ↦ Real.exp (-|t|)) := by
  simpa using convexOn_Ici_exp_neg_mul_abs_rpow (α := 1) (c := 1) zero_le_one le_rfl zero_le_one

/-- The Cauchy profile `t ↦ (Real.exp (-|t|) : ℂ)` is positive definite on `ℝ`. -/
theorem isPositiveDefiniteSub_exp_neg_abs :
    IsPositiveDefiniteSub (fun t : ℝ ↦ (Real.exp (-|t|) : ℂ)) := by
  simpa using isPositiveDefiniteSub_exp_neg_mul_abs_rpow zero_le_one le_rfl (c := 1) zero_le_one

/-- Unique Borel probability measure on `ℝ` with Cauchy characteristic function `e^{-|t|}`. -/
theorem existsUnique_probabilityMeasure_charFun_exp_neg_abs :
    ∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧ ∀ t : ℝ, charFun μ t = (Real.exp (-|t|) : ℂ) := by
  simpa using
    existsUnique_probabilityMeasure_charFun_exp_neg_mul_abs_rpow zero_lt_one le_rfl
      (c := 1) zero_le_one

/-- The standard Gaussian `t ↦ (Real.exp (-(t ^ 2 / 2)) : ℂ)` is positive definite on `ℝ`. -/
theorem isPositiveDefiniteSub_exp_neg_sq_div_two :
    IsPositiveDefiniteSub (fun t : ℝ ↦ (Real.exp (-(t ^ 2 / 2)) : ℂ)) := by
  refine IsPositiveDefiniteSub.of_posSemidef ?_
  have h := posSemidef_cexp_neg_mul_sq_norm (V := ℝ) (c := 1 / 2) (by positivity)
  have heq : (fun a b : ℝ ↦ Complex.exp (-((1 / 2 : ℝ) * ‖a - b‖ ^ 2 : ℝ))) =
      fun a b : ℝ ↦ (Real.exp (-((a - b) ^ 2 / 2)) : ℂ) := by
    ext a b; rw [Complex.ofReal_exp, Real.norm_eq_abs, sq_abs]; congr 1; push_cast; ring
  exact heq ▸ h

/-- The standard Gaussian `t ↦ Real.exp (-(t ^ 2 / 2))` is **not** convex on `[0, ∞)`. -/
theorem not_convexOn_Ici_exp_neg_sq_div_two :
    ¬ ConvexOn ℝ (Set.Ici 0) (fun t : ℝ ↦ Real.exp (-(t ^ 2 / 2))) := by
  intro hcvx
  have hmid := hcvx.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (show (1 : ℝ) ∈ Set.Ici 0 by norm_num)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hmid
  have hlo : (7 / 8 : ℝ) ≤ Real.exp (-((1 / 2 : ℝ) ^ 2 / 2)) := by
    rw [show -((1 / 2 : ℝ) ^ 2 / 2) = (-1 / 8 : ℝ) by norm_num]
    linarith [Real.add_one_le_exp (-1 / 8 : ℝ)]
  have hhi : Real.exp (-(1 ^ 2 / 2 : ℝ)) ≤ 2 / 3 := by
    rw [show -(1 ^ 2 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr
      (by linarith [Real.add_one_le_exp (1 / 2 : ℝ)])
  rw [show Real.exp (-((0 : ℝ) ^ 2 / 2)) = 1 by norm_num] at hmid; linarith

/-- Non-necessity witness for convexity in Pólya's criterion. -/
theorem exists_isPositiveDefiniteSub_not_convexOn_Ici :
    ∃ F : ℝ → ℝ, Function.Even F ∧ Continuous F ∧ (∀ t, 0 ≤ F t) ∧ BddAbove (F '' Set.Ici 0) ∧
      IsPositiveDefiniteSub (fun t : ℝ ↦ (F t : ℂ)) ∧ ¬ ConvexOn ℝ (Set.Ici 0) F := by
  refine ⟨fun t ↦ Real.exp (-(t ^ 2 / 2)), fun t ↦ by simp, by fun_prop,
    fun t ↦ (Real.exp_pos _).le, ⟨1, ?_⟩, isPositiveDefiniteSub_exp_neg_sq_div_two,
    not_convexOn_Ici_exp_neg_sq_div_two⟩
  rintro _ ⟨t, _, rfl⟩; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

private lemma two_mul_sq_le_one_add_of_isPositiveDefiniteSub {F : ℝ → ℝ}
    (hEven : Function.Even F) (h0 : F 0 = 1)
    (hPD : IsPositiveDefiniteSub (fun t : ℝ ↦ (F t : ℂ))) (t : ℝ) :
    2 * (F t) ^ 2 ≤ 1 + F (2 * t) := by
  have hre := (Complex.nonneg_iff.mp (isPositiveDefiniteSub_iff_forall_sum_nonneg.mp hPD 3
    ![1, (-2 * F t : ℝ), 1] ![0, t, 2 * t])).1
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    sub_self, zero_sub, sub_zero, show t - 2 * t = -t by ring, show 2 * t - t = t by ring,
    show 0 - 2 * t = -(2 * t) by ring, hEven t, hEven (2 * t), h0, map_one, Complex.conj_ofReal,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
    Complex.one_im] at hre
  linarith

/-- The quartic super-Gaussian `t ↦ Real.exp (-(t ^ 4))` is $C^\infty$-smooth on `ℝ`. -/
theorem contDiff_exp_neg_pow_four :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun t : ℝ ↦ Real.exp (-(t ^ 4))) := by fun_prop

/-- The quartic super-Gaussian `t ↦ Real.exp (-(t ^ 4))` tends to `0` as `t → +∞`. -/
theorem tendsto_exp_neg_pow_four_atTop : Tendsto (fun t : ℝ ↦ Real.exp (-(t ^ 4))) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num)))

/-- The super-Gaussian `t ↦ (Real.exp (-(t ^ 4)) : ℂ)` is **not** positive definite on `ℝ`. -/
theorem not_isPositiveDefiniteSub_exp_neg_pow_four :
    ¬ IsPositiveDefiniteSub (fun t : ℝ ↦ (Real.exp (-(t ^ 4)) : ℂ)) := by
  intro hPD
  have heven : Function.Even (fun t : ℝ ↦ Real.exp (-(t ^ 4))) :=
    fun t ↦ congrArg (fun x ↦ Real.exp (-x)) (by ring : (-t) ^ 4 = t ^ 4)
  have hineq := two_mul_sq_le_one_add_of_isPositiveDefiniteSub heven (by norm_num) hPD (1 / 2)
  have hlo : (15 / 16 : ℝ) ≤ Real.exp (-((1 / 2 : ℝ) ^ 4)) := by
    rw [show -((1 / 2 : ℝ) ^ 4) = (-1 / 16 : ℝ) by norm_num]
    linarith [Real.add_one_le_exp (-1 / 16 : ℝ)]
  have hhi : Real.exp (-((2 * (1 / 2 : ℝ)) ^ 4)) ≤ 1 / 2 := by
    rw [show -((2 * (1 / 2 : ℝ)) ^ 4) = -(1 : ℝ) by norm_num, Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos 1) (by norm_num)).mpr (by linarith [Real.add_one_le_exp 1])
  nlinarith

/-- Sharpness witness for Pólya's convexity hypothesis (`e^{-t^4}`). -/
theorem exists_smooth_even_tendsto_zero_not_isPositiveDefiniteSub :
    ∃ g : ℝ → ℝ, Function.Even g ∧ ContDiff ℝ (⊤ : WithTop ℕ∞) g ∧ g 0 = 1 ∧
      (∀ t, 0 < g t) ∧ (∀ t, g t ≤ 1) ∧ Tendsto g atTop (𝓝 0) ∧
      ¬ IsPositiveDefiniteSub (fun t : ℝ ↦ (g t : ℂ)) :=
  ⟨_, fun t ↦ congrArg (fun x ↦ Real.exp (-x)) (by ring : (-t) ^ 4 = t ^ 4),
    contDiff_exp_neg_pow_four, by norm_num, fun _ ↦ Real.exp_pos _,
    fun _ ↦ Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)),
    tendsto_exp_neg_pow_four_atTop, not_isPositiveDefiniteSub_exp_neg_pow_four⟩

/-- The quadratic function `t ↦ 1 + t ^ 2` is convex on `[0, ∞)`. -/
theorem convexOn_Ici_one_add_sq : ConvexOn ℝ (Set.Ici 0) (fun t : ℝ ↦ 1 + t ^ 2) :=
  (convexOn_const 1 (convex_Ici 0)).add (convexOn_pow 2)

/-- The convex function `t ↦ ((1 + t ^ 2 : ℝ) : ℂ)` is **not** positive definite on `ℝ`. -/
theorem not_isPositiveDefiniteSub_one_add_sq :
    ¬ IsPositiveDefiniteSub (fun t : ℝ ↦ ((1 + t ^ 2 : ℝ) : ℂ)) := fun hPD ↦ by
  have h := hPD.norm_apply_le_map_zero_re 1; norm_num [Complex.norm_real] at h

/-- Sharpness witness for Pólya's boundedness hypothesis (`1 + t^2`). -/
theorem exists_even_convexOn_Ici_not_isPositiveDefiniteSub :
    ∃ h : ℝ → ℝ, Function.Even h ∧ Continuous h ∧ (∀ t, 0 ≤ h t) ∧
      ConvexOn ℝ (Set.Ici 0) h ∧ ¬ IsPositiveDefiniteSub (fun t : ℝ ↦ (h t : ℂ)) :=
  ⟨fun t ↦ 1 + t ^ 2, fun t ↦ by simp, by fun_prop, fun t ↦ by positivity,
    convexOn_Ici_one_add_sq, not_isPositiveDefiniteSub_one_add_sq⟩

end SharpnessWitnesses

end TauCeti
