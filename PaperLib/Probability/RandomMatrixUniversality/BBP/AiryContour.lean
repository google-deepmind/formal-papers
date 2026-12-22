module

public import PaperLib.Analysis.SpecialFunctions.Airy

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Vertical-Line Contour Integrals for the Airy Function

This module proves exact vertical-line contour integral representations for `Real.airyAi`,
`deriv Real.airyAi`, and `x * Real.airyAi x = deriv (deriv Real.airyAi) x` along `Re z = c`
for every `c > 0` and every `x : ℝ`, using only foundations under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.ofReal_airyAi_eq_vertical_integral`: complex vertical-line integral for `Ai`.
* `ProbabilityTheory.airyAi_eq_vertical_integral`: real-part vertical-line integral for `Ai`.
* `ProbabilityTheory.ofReal_deriv_airyAi_eq_vertical_integral`,
  `ProbabilityTheory.deriv_airyAi_eq_vertical_integral`: vertical-line integral for `Ai'`.
* `ProbabilityTheory.ofReal_mul_airyAi_eq_vertical_integral`: vertical-line integral for `x Ai(x)`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory

/-! ### Vertical-line contour integrals for `Real.airyAi` and its derivatives -/

private def airyVertIntegrand (c x t : ℝ) : ℂ :=
  Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) ^ 3 / 3 -
    (x : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))

private lemma airyVertPhase_re (c x t : ℝ) :
    (((c : ℂ) + (t : ℂ) * Complex.I) ^ 3 / 3 -
      (x : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)).re =
      c ^ 3 / 3 - c * x - c * t ^ 2 := by
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have h3 : ((c : ℂ) + (t : ℂ) * Complex.I) ^ 3 =
      ((c ^ 3 - 3 * c * t ^ 2 : ℝ) : ℂ) + ((3 * c ^ 2 * t - t ^ 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring_nf; rw [Complex.I_sq, hI3]; ring
  rw [h3]
  simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
    sub_zero, add_zero, zero_mul]
  ring

private lemma norm_airyVertIntegrand (c x t : ℝ) :
    ‖airyVertIntegrand c x t‖ = Real.exp (c ^ 3 / 3 - c * x - c * t ^ 2) := by
  rw [airyVertIntegrand, Complex.norm_exp, airyVertPhase_re]

private lemma airyVertIntegrand_neg (c x t : ℝ) :
    airyVertIntegrand c x (-t) = starRingEnd ℂ (airyVertIntegrand c x t) := by
  simp only [airyVertIntegrand, ← Complex.exp_conj, map_sub, map_div₀, map_pow, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  congr 1; push_cast; ring

private lemma integrable_finset_sum_aux {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hf' : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have h1 := (hf a (Finset.mem_insert_self a s)).add (ih hf')
    refine h1.congr (.of_forall fun x ↦ ?_)
    simp [Finset.sum_insert ha]

private lemma integrable_abs_pow_mul_exp_neg_sq {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Integrable fun t : ℝ ↦ |t| ^ k * Real.exp (-b * t ^ 2) := by
  have hb2 : 0 < b / 2 := by positivity
  have hdom : Integrable fun t : ℝ ↦
      (1 + (k.factorial : ℝ) / (b / 2) ^ k) * Real.exp (-(b / 2) * t ^ 2) :=
    (integrable_exp_neg_mul_sq hb2).const_mul _
  refine hdom.mono' (by fun_prop) (.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hpow : |t| ^ k ≤ 1 + (t ^ 2) ^ k := by
    by_cases ht : |t| ≤ 1
    · have : |t| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
      have : 0 ≤ (t ^ 2) ^ k := by positivity
      linarith
    · push Not at ht
      have h1 : |t| ≤ t ^ 2 := by rw [← sq_abs]; nlinarith
      have h2 : |t| ^ k ≤ (t ^ 2) ^ k := pow_le_pow_left₀ (abs_nonneg t) h1 k
      linarith
  have hexp_ge : (b / 2 * t ^ 2) ^ k / (k.factorial : ℝ) ≤ Real.exp (b / 2 * t ^ 2) :=
    Real.pow_div_factorial_le_exp _ (by positivity) k
  have h2 : (t ^ 2) ^ k ≤ (k.factorial : ℝ) / (b / 2) ^ k * Real.exp (b / 2 * t ^ 2) := by
    rw [mul_pow] at hexp_ge
    have hfk : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hbk : (0 : ℝ) < (b / 2) ^ k := pow_pos hb2 k
    have hmul := (div_le_iff₀ hfk).mp hexp_ge
    rw [div_mul_eq_mul_div, le_div_iff₀ hbk]
    linarith
  have h1 : (1 : ℝ) ≤ 1 * Real.exp (b / 2 * t ^ 2) := by
    rw [one_mul]; exact Real.one_le_exp (by positivity)
  have htot : |t| ^ k ≤ (1 + (k.factorial : ℝ) / (b / 2) ^ k) * Real.exp (b / 2 * t ^ 2) := by
    linarith
  calc |t| ^ k * Real.exp (-b * t ^ 2)
      ≤ ((1 + (k.factorial : ℝ) / (b / 2) ^ k) * Real.exp (b / 2 * t ^ 2)) *
          Real.exp (-b * t ^ 2) :=
        mul_le_mul_of_nonneg_right htot (Real.exp_pos _).le
    _ = (1 + (k.factorial : ℝ) / (b / 2) ^ k) * Real.exp (-(b / 2) * t ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma integrable_pow_add_mul_exp_neg_sq {b : ℝ} (hb : 0 < b) (a : ℝ) (k : ℕ) :
    Integrable fun t : ℝ ↦ (a + |t|) ^ k * Real.exp (-b * t ^ 2) := by
  have hexp (t : ℝ) : (a + |t|) ^ k * Real.exp (-b * t ^ 2) =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * a ^ j * (|t| ^ (k - j) * Real.exp (-b * t ^ 2)) := by
    rw [add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hexp]
  exact integrable_finset_sum_aux _ _ fun j _ ↦
    (integrable_abs_pow_mul_exp_neg_sq hb (k - j)).const_mul _

private lemma norm_pow_add_I_le {c : ℝ} (hc : 0 ≤ c) (t : ℝ) (k : ℕ) :
    ‖((c : ℂ) + (t : ℂ) * Complex.I) ^ k‖ ≤ (c + |t|) ^ k := by
  rw [norm_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ k
  calc ‖(c : ℂ) + (t : ℂ) * Complex.I‖
      ≤ ‖(c : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = c + |t| := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]

private lemma integrable_pow_mul_airyVertIntegrand {c : ℝ} (hc : 0 < c) (x : ℝ) (k : ℕ) :
    Integrable fun t : ℝ ↦ ((c : ℂ) + (t : ℂ) * Complex.I) ^ k * airyVertIntegrand c x t := by
  have hcont : Continuous fun t : ℝ ↦
      ((c : ℂ) + (t : ℂ) * Complex.I) ^ k * airyVertIntegrand c x t := by
    unfold airyVertIntegrand; fun_prop
  refine ((integrable_pow_add_mul_exp_neg_sq hc c k).const_mul
    (Real.exp (c ^ 3 / 3 - c * x))).mono' hcont.aestronglyMeasurable (.of_forall fun t ↦ ?_)
  rw [norm_mul, norm_airyVertIntegrand, show c ^ 3 / 3 - c * x - c * t ^ 2 =
      (c ^ 3 / 3 - c * x) + (-c * t ^ 2) by ring, Real.exp_add]
  have hle := norm_pow_add_I_le hc.le t k
  have h1 : 0 ≤ Real.exp (c ^ 3 / 3 - c * x) := (Real.exp_pos _).le
  have h2 : 0 ≤ Real.exp (-c * t ^ 2) := (Real.exp_pos _).le
  calc ‖((c : ℂ) + (t : ℂ) * Complex.I) ^ k‖ *
        (Real.exp (c ^ 3 / 3 - c * x) * Real.exp (-c * t ^ 2))
      ≤ (c + |t|) ^ k * (Real.exp (c ^ 3 / 3 - c * x) * Real.exp (-c * t ^ 2)) :=
        mul_le_mul_of_nonneg_right hle (mul_nonneg h1 h2)
    _ = Real.exp (c ^ 3 / 3 - c * x) * ((c + |t|) ^ k * Real.exp (-c * t ^ 2)) := by ring

private lemma tendsto_add_pow_mul_exp_neg_sq {b : ℝ} (hb : 0 < b) (a : ℝ) (k : ℕ) :
    Tendsto (fun u : ℝ ↦ (a + u) ^ k * Real.exp (-b * u ^ 2)) atTop (nhds 0) := by
  have hexp : ∀ u : ℝ, (a + u) ^ k * Real.exp (-b * u ^ 2) =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * a ^ j * (u ^ (k - j) * Real.exp (-b * u ^ 2)) := fun u ↦ by
    rw [add_pow, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hexp]
  have hsum_zero : ∀ s : Finset ℕ, (∀ j ∈ s, Tendsto
        (fun u : ℝ ↦ (k.choose j : ℝ) * a ^ j * (u ^ (k - j) * Real.exp (-b * u ^ 2)))
        atTop (nhds 0)) →
      Tendsto (fun u : ℝ ↦ ∑ j ∈ s,
        (k.choose j : ℝ) * a ^ j * (u ^ (k - j) * Real.exp (-b * u ^ 2))) atTop (nhds 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert m s hm ih =>
      intro hs
      have h1 := hs m (Finset.mem_insert_self m s)
      have h2 := ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)
      simpa [Finset.sum_insert hm] using h1.add h2
  refine hsum_zero _ fun j _ ↦ ?_
  rw [← mul_zero ((k.choose j : ℝ) * a ^ j)]
  refine Tendsto.const_mul _ ?_
  have hdom : ∀ᶠ u : ℝ in atTop,
      u ^ (k - j) * Real.exp (-b * u ^ 2) ≤ u ^ (k - j) * Real.exp (-b * u) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have hsq : u ≤ u ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
  have h0 : Tendsto (fun u : ℝ ↦ u ^ (k - j) * Real.exp (-b * u)) atTop (nhds 0) := by
    have h' := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k - j)
    have hsc := (h'.comp (Tendsto.const_mul_atTop hb tendsto_id)).const_mul (b ^ (k - j))⁻¹
    rw [mul_zero] at hsc
    refine hsc.congr fun u ↦ ?_
    dsimp only [Function.comp_apply, id_eq]
    rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero (k - j) hb.ne'),
      one_mul, neg_mul]
  exact squeeze_zero' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu; positivity)
    hdom h0

private lemma tendsto_pow_mul_airyVertIntegrand_atTop {c : ℝ} (hc : 0 < c) (x : ℝ) (k : ℕ) :
    Tendsto (fun t : ℝ ↦ ((c : ℂ) + (t : ℂ) * Complex.I) ^ k * airyVertIntegrand c x t)
      atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (g := fun t : ℝ ↦ Real.exp (c ^ 3 / 3 - c * x) * ((c + t) ^ k * Real.exp (-c * t ^ 2))) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [norm_mul, norm_airyVertIntegrand,
      show c ^ 3 / 3 - c * x - c * t ^ 2 = (c ^ 3 / 3 - c * x) + (-c * t ^ 2) by ring,
      Real.exp_add]
    have hle := norm_pow_add_I_le hc.le t k
    rw [abs_of_nonneg ht] at hle
    have h1 : 0 ≤ Real.exp (c ^ 3 / 3 - c * x) := (Real.exp_pos _).le
    have h2 : 0 ≤ Real.exp (-c * t ^ 2) := (Real.exp_pos _).le
    calc ‖((c : ℂ) + (t : ℂ) * Complex.I) ^ k‖ *
          (Real.exp (c ^ 3 / 3 - c * x) * Real.exp (-c * t ^ 2))
        ≤ (c + t) ^ k * (Real.exp (c ^ 3 / 3 - c * x) * Real.exp (-c * t ^ 2)) :=
          mul_le_mul_of_nonneg_right hle (mul_nonneg h1 h2)
      _ = Real.exp (c ^ 3 / 3 - c * x) * ((c + t) ^ k * Real.exp (-c * t ^ 2)) := by ring
  · rw [← mul_zero (Real.exp (c ^ 3 / 3 - c * x))]
    exact (tendsto_add_pow_mul_exp_neg_sq hc c k).const_mul _

private lemma tendsto_pow_mul_airyVertIntegrand_atBot {c : ℝ} (hc : 0 < c) (x : ℝ) (k : ℕ) :
    Tendsto (fun t : ℝ ↦ ((c : ℂ) + (t : ℂ) * Complex.I) ^ k * airyVertIntegrand c x t)
      atBot (nhds 0) := by
  have htop := (tendsto_pow_mul_airyVertIntegrand_atTop hc x k).comp tendsto_neg_atBot_atTop
  have hconj := Complex.continuous_conj.continuousAt.tendsto.comp htop
  rw [map_zero] at hconj
  refine hconj.congr fun t ↦ ?_
  dsimp only [Function.comp_apply]
  rw [map_mul, map_pow, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I,
    ← airyVertIntegrand_neg, neg_neg]
  push_cast; ring

private lemma integral_deriv_airyVertIntegrand_eq_zero {c : ℝ} (hc : 0 < c) (x : ℝ) (k : ℕ) :
    ∫ t : ℝ, (k * ((c : ℂ) + (t : ℂ) * Complex.I) ^ (k - 1) +
        ((c : ℂ) + (t : ℂ) * Complex.I) ^ k * (((c : ℂ) + (t : ℂ) * Complex.I) ^ 2 - (x : ℂ))) *
      airyVertIntegrand c x t = 0 := by
  let F : ℝ → ℂ := fun t ↦ ((c : ℂ) + (t : ℂ) * Complex.I) ^ k * airyVertIntegrand c x t
  let F' : ℝ → ℂ := fun t ↦ Complex.I *
      ((k * ((c : ℂ) + (t : ℂ) * Complex.I) ^ (k - 1) +
        ((c : ℂ) + (t : ℂ) * Complex.I) ^ k * (((c : ℂ) + (t : ℂ) * Complex.I) ^ 2 - (x : ℂ))) *
      airyVertIntegrand c x t)
  have hderiv (t : ℝ) : HasDerivAt F (F' t) t := by
    have hz : HasDerivAt (fun s : ℝ ↦ (c : ℂ) + (s : ℂ) * Complex.I) Complex.I t := by
      simpa using (((hasDerivAt_id t).ofReal_comp).mul_const Complex.I).const_add (c : ℂ)
    have hpow := hz.pow k
    have hphase : HasDerivAt
        (fun s : ℝ ↦ ((c : ℂ) + (s : ℂ) * Complex.I) ^ 3 / 3 -
          (x : ℂ) * ((c : ℂ) + (s : ℂ) * Complex.I))
        ((((c : ℂ) + (t : ℂ) * Complex.I) ^ 2 - (x : ℂ)) * Complex.I) t := by
      have h3 := (hz.pow 3).div_const (3 : ℂ)
      have hx := hz.const_mul (x : ℂ)
      exact (h3.sub hx).congr_deriv (by norm_num; ring)
    have hexp : HasDerivAt (fun s : ℝ ↦ airyVertIntegrand c x s)
        (airyVertIntegrand c x t *
          ((((c : ℂ) + (t : ℂ) * Complex.I) ^ 2 - (x : ℂ)) * Complex.I)) t :=
      hphase.cexp
    exact (hpow.mul hexp).congr_deriv (by dsimp only [F', Pi.pow_apply]; ring)
  have hint : Integrable F' := by
    have h1 : Integrable fun t : ℝ ↦
        (k : ℂ) * (((c : ℂ) + (t : ℂ) * Complex.I) ^ (k - 1) * airyVertIntegrand c x t) :=
      (integrable_pow_mul_airyVertIntegrand hc x (k - 1)).const_mul _
    have h2 : Integrable fun t : ℝ ↦
        ((c : ℂ) + (t : ℂ) * Complex.I) ^ (k + 2) * airyVertIntegrand c x t :=
      integrable_pow_mul_airyVertIntegrand hc x (k + 2)
    have h3 : Integrable fun t : ℝ ↦
        (x : ℂ) * (((c : ℂ) + (t : ℂ) * Complex.I) ^ k * airyVertIntegrand c x t) :=
      (integrable_pow_mul_airyVertIntegrand hc x k).const_mul _
    have hsum := ((h1.add (h2.sub h3)).const_mul Complex.I)
    refine hsum.congr (.of_forall fun t ↦ ?_)
    dsimp only [F', Pi.add_apply, Pi.sub_apply]
    rw [pow_add]; ring
  have htop : Tendsto F atTop (nhds 0) :=
    tendsto_pow_mul_airyVertIntegrand_atTop hc x k
  have hbot : Tendsto F atBot (nhds 0) :=
    tendsto_pow_mul_airyVertIntegrand_atBot hc x k
  have hzero := integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop
  rw [sub_self] at hzero
  have hmul : Complex.I * ∫ t : ℝ,
      (k * ((c : ℂ) + (t : ℂ) * Complex.I) ^ (k - 1) +
        ((c : ℂ) + (t : ℂ) * Complex.I) ^ k * (((c : ℂ) + (t : ℂ) * Complex.I) ^ 2 - (x : ℂ))) *
      airyVertIntegrand c x t = 0 := by
    rw [← integral_const_mul]; exact hzero
  exact (mul_eq_zero.mp hmul).resolve_left Complex.I_ne_zero

private lemma hasDerivAt_integral_pow_airyVertIntegrand {c : ℝ} (hc : 0 < c) (k : ℕ) (x₀ : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ ∫ t : ℝ, ((c : ℂ) + (t : ℂ) * Complex.I) ^ k * airyVertIntegrand c x t)
      (∫ t : ℝ, -(((c : ℂ) + (t : ℂ) * Complex.I) ^ (k + 1) * airyVertIntegrand c x₀ t)) x₀ := by
  let F : ℝ → ℝ → ℂ := fun x t ↦ ((c : ℂ) + (t : ℂ) * Complex.I) ^ k * airyVertIntegrand c x t
  let F' : ℝ → ℝ → ℂ := fun x t ↦
    -(((c : ℂ) + (t : ℂ) * Complex.I) ^ (k + 1) * airyVertIntegrand c x t)
  let bound : ℝ → ℝ := fun t ↦
    Real.exp (c ^ 3 / 3 + c * (|x₀| + 1)) * ((c + |t|) ^ (k + 1) * Real.exp (-c * t ^ 2))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := F) (F' := F') (bound := bound)
    (s := Metric.ball x₀ 1) (Metric.ball_mem_nhds x₀ zero_lt_one) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun x ↦
      (integrable_pow_mul_airyVertIntegrand hc x k).aestronglyMeasurable
  · exact integrable_pow_mul_airyVertIntegrand hc x₀ k
  · exact (integrable_pow_mul_airyVertIntegrand hc x₀ (k + 1)).neg.aestronglyMeasurable
  · refine Eventually.of_forall fun t x hx ↦ ?_
    have hxb : -x ≤ |x₀| + 1 := by
      have hdist : |x - x₀| < 1 := by simpa [Real.dist_eq] using hx
      have h1 : x₀ - 1 < x := by linarith [(abs_lt.mp hdist).1]
      linarith [neg_abs_le x₀]
    dsimp only [F', bound]
    rw [norm_neg, norm_mul, norm_airyVertIntegrand,
      show c ^ 3 / 3 - c * x - c * t ^ 2 = (c ^ 3 / 3 + c * (-x)) + (-c * t ^ 2) by ring,
      Real.exp_add]
    have hle1 := norm_pow_add_I_le hc.le t (k + 1)
    have hle2 : Real.exp (c ^ 3 / 3 + c * (-x)) ≤ Real.exp (c ^ 3 / 3 + c * (|x₀| + 1)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have he1 : 0 ≤ Real.exp (c ^ 3 / 3 + c * (-x)) := (Real.exp_pos _).le
    have he2 : 0 ≤ Real.exp (-c * t ^ 2) := (Real.exp_pos _).le
    have hp0 : 0 ≤ (c + |t|) ^ (k + 1) := by positivity
    calc ‖((c : ℂ) + (t : ℂ) * Complex.I) ^ (k + 1)‖ *
          (Real.exp (c ^ 3 / 3 + c * (-x)) * Real.exp (-c * t ^ 2))
        ≤ (c + |t|) ^ (k + 1) * (Real.exp (c ^ 3 / 3 + c * (|x₀| + 1)) * Real.exp (-c * t ^ 2)) :=
          mul_le_mul hle1 (mul_le_mul_of_nonneg_right hle2 he2)
            (mul_nonneg he1 he2) hp0
      _ = Real.exp (c ^ 3 / 3 + c * (|x₀| + 1)) *
            ((c + |t|) ^ (k + 1) * Real.exp (-c * t ^ 2)) := by ring
  · exact (integrable_pow_add_mul_exp_neg_sq hc c (k + 1)).const_mul _
  · refine Eventually.of_forall fun t x _ ↦ ?_
    dsimp only [F, F', airyVertIntegrand]
    have hphase : HasDerivAt
        (fun y : ℝ ↦ ((c : ℂ) + (t : ℂ) * Complex.I) ^ 3 / 3 -
          (y : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))
        (-((c : ℂ) + (t : ℂ) * Complex.I)) x := by
      have h1 := ((hasDerivAt_id x).ofReal_comp).mul_const ((c : ℂ) + (t : ℂ) * Complex.I)
      simpa using h1.const_sub (((c : ℂ) + (t : ℂ) * Complex.I) ^ 3 / 3)
    exact (hphase.cexp.const_mul (((c : ℂ) + (t : ℂ) * Complex.I) ^ k)).congr_deriv
      (by rw [pow_succ]; ring)

private lemma im_integral_pow_airyVertIntegrand (c x : ℝ) (k : ℕ) :
    (∫ t : ℝ, ((c : ℂ) + (t : ℂ) * Complex.I) ^ k * airyVertIntegrand c x t).im = 0 := by
  have hconj : starRingEnd ℂ
      (∫ t : ℝ, ((c : ℂ) + (t : ℂ) * Complex.I) ^ k * airyVertIntegrand c x t) =
      ∫ t : ℝ, ((c : ℂ) + (t : ℂ) * Complex.I) ^ k * airyVertIntegrand c x t := by
    rw [← integral_conj]
    have hpt : (fun t : ℝ ↦ starRingEnd ℂ
          (((c : ℂ) + (t : ℂ) * Complex.I) ^ k * airyVertIntegrand c x t)) =
        fun t : ℝ ↦ ((c : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) ^ k *
          airyVertIntegrand c x (-t) := by
      ext t
      rw [map_mul, map_pow, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
        Complex.conj_I, ← airyVertIntegrand_neg]
      push_cast; ring
    rw [hpt, integral_neg_eq_self (fun t : ℝ ↦
      ((c : ℂ) + (t : ℂ) * Complex.I) ^ k * airyVertIntegrand c x t)]
  exact Complex.conj_eq_iff_im.mp hconj

private lemma airyVertMoment_const_in_c (k : ℕ) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∫ t : ℝ, ((c₁ : ℂ) + (t : ℂ) * Complex.I) ^ k * airyVertIntegrand c₁ 0 t =
      ∫ t : ℝ, ((c₂ : ℂ) + (t : ℂ) * Complex.I) ^ k * airyVertIntegrand c₂ 0 t := by
  let G : ℝ → ℂ := fun c ↦
    ∫ t : ℝ, ((c : ℂ) + (t : ℂ) * Complex.I) ^ k * airyVertIntegrand c 0 t
  have hderiv : ∀ c ∈ Set.Ioi (0 : ℝ), HasDerivAt G 0 c := by
    intro c₀ hc₀
    rw [Set.mem_Ioi] at hc₀
    let δ : ℝ := c₀ / 2
    have hδ : 0 < δ := by positivity
    let F : ℝ → ℝ → ℂ := fun c t ↦
      ((c : ℂ) + (t : ℂ) * Complex.I) ^ k * airyVertIntegrand c 0 t
    let F' : ℝ → ℝ → ℂ := fun c t ↦
      ((k : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I) ^ (k - 1) +
        ((c : ℂ) + (t : ℂ) * Complex.I) ^ k * ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2) *
        airyVertIntegrand c 0 t
    let M : ℝ := (2 * c₀) ^ 3 / 3
    let bound : ℝ → ℝ := fun t ↦
      Real.exp M * ((k : ℝ) * (2 * c₀ + |t|) ^ (k - 1) + (2 * c₀ + |t|) ^ (k + 2)) *
        Real.exp (-δ * t ^ 2)
    have hhd : HasDerivAt G (∫ t : ℝ, F' c₀ t) c₀ :=
      (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
        (F := F) (F' := F') (bound := bound)
        (s := Metric.ball c₀ δ) (Metric.ball_mem_nhds c₀ hδ) ?_ ?_ ?_ ?_ ?_ ?_).2
    · convert hhd using 1
      have hz := integral_deriv_airyVertIntegrand_eq_zero hc₀ 0 k
      simpa [F'] using hz.symm
    · filter_upwards [Metric.ball_mem_nhds c₀ hδ] with c hc
      have hcpos : 0 < c := by
        have := (abs_lt.mp (by simpa [Real.dist_eq] using hc : |c - c₀| < δ)).1
        dsimp only [δ] at this; linarith
      exact (integrable_pow_mul_airyVertIntegrand hcpos 0 k).aestronglyMeasurable
    · exact integrable_pow_mul_airyVertIntegrand hc₀ 0 k
    · have h1 := (integrable_pow_mul_airyVertIntegrand hc₀ 0 (k - 1)).const_mul (k : ℂ)
      have h2 := integrable_pow_mul_airyVertIntegrand hc₀ 0 (k + 2)
      refine (h1.add h2).aestronglyMeasurable.congr (.of_forall fun t ↦ ?_)
      dsimp only [F', Pi.add_apply]; rw [pow_add]; ring
    · refine Eventually.of_forall fun t c hc ↦ ?_
      have hdist : |c - c₀| < δ := by simpa [Real.dist_eq] using hc
      have hlo : δ ≤ c := by dsimp only [δ] at hdist ⊢; linarith [(abs_lt.mp hdist).1]
      have hhi : c ≤ 2 * c₀ := by dsimp only [δ] at hdist ⊢; linarith [(abs_lt.mp hdist).2]
      have hcpos : 0 ≤ c := hδ.le.trans hlo
      dsimp only [F', bound]
      rw [norm_mul, norm_airyVertIntegrand, mul_zero, sub_zero,
        show c ^ 3 / 3 - c * t ^ 2 = c ^ 3 / 3 + (-c * t ^ 2) by ring, Real.exp_add]
      have hsum_le : ‖(k : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I) ^ (k - 1) +
            ((c : ℂ) + (t : ℂ) * Complex.I) ^ k * ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2‖ ≤
          (k : ℝ) * (2 * c₀ + |t|) ^ (k - 1) + (2 * c₀ + |t|) ^ (k + 2) := by
        calc ‖(k : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I) ^ (k - 1) +
              ((c : ℂ) + (t : ℂ) * Complex.I) ^ k * ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2‖
            ≤ ‖(k : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I) ^ (k - 1)‖ +
              ‖((c : ℂ) + (t : ℂ) * Complex.I) ^ (k + 2)‖ := by
                rw [← pow_add]; exact norm_add_le _ _
          _ ≤ (k : ℝ) * (c + |t|) ^ (k - 1) + (c + |t|) ^ (k + 2) := by
                rw [norm_mul, Complex.norm_natCast]
                exact add_le_add (mul_le_mul_of_nonneg_left (norm_pow_add_I_le hcpos t (k - 1))
                  (Nat.cast_nonneg k)) (norm_pow_add_I_le hcpos t (k + 2))
          _ ≤ (k : ℝ) * (2 * c₀ + |t|) ^ (k - 1) + (2 * c₀ + |t|) ^ (k + 2) := by
                gcongr
      have he1 : Real.exp (c ^ 3 / 3) ≤ Real.exp M := by
        apply Real.exp_le_exp.mpr
        dsimp only [M]
        have : c ^ 3 ≤ (2 * c₀) ^ 3 := pow_le_pow_left₀ hcpos hhi 3
        linarith
      have he2 : Real.exp (-c * t ^ 2) ≤ Real.exp (-δ * t ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])
      have hpos_sum : 0 ≤ (k : ℝ) * (2 * c₀ + |t|) ^ (k - 1) + (2 * c₀ + |t|) ^ (k + 2) := by
        positivity
      calc ‖(k : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I) ^ (k - 1) +
            ((c : ℂ) + (t : ℂ) * Complex.I) ^ k * ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2‖ *
            (Real.exp (c ^ 3 / 3) * Real.exp (-c * t ^ 2))
          ≤ ((k : ℝ) * (2 * c₀ + |t|) ^ (k - 1) + (2 * c₀ + |t|) ^ (k + 2)) *
            (Real.exp M * Real.exp (-δ * t ^ 2)) :=
              mul_le_mul hsum_le (mul_le_mul he1 he2 (Real.exp_pos _).le (Real.exp_pos _).le)
                (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hpos_sum
        _ = Real.exp M * ((k : ℝ) * (2 * c₀ + |t|) ^ (k - 1) + (2 * c₀ + |t|) ^ (k + 2)) *
              Real.exp (-δ * t ^ 2) := by ring
    · have h1 := (integrable_pow_add_mul_exp_neg_sq hδ (2 * c₀) (k - 1)).const_mul
        (Real.exp M * (k : ℝ))
      have h2 := (integrable_pow_add_mul_exp_neg_sq hδ (2 * c₀) (k + 2)).const_mul (Real.exp M)
      refine (h1.add h2).congr (.of_forall fun t ↦ ?_)
      dsimp only [bound, Pi.add_apply]; ring
    · refine Eventually.of_forall fun t c _ ↦ ?_
      dsimp only [F, F', airyVertIntegrand]
      have hz : HasDerivAt (fun s : ℝ ↦ (s : ℂ) + (t : ℂ) * Complex.I) 1 c := by
        simpa using ((hasDerivAt_id c).ofReal_comp).add_const ((t : ℂ) * Complex.I)
      have hpow := hz.pow k
      have hphase : HasDerivAt
          (fun s : ℝ ↦ ((s : ℂ) + (t : ℂ) * Complex.I) ^ 3 / 3 -
            (0 : ℂ) * ((s : ℂ) + (t : ℂ) * Complex.I))
          (((c : ℂ) + (t : ℂ) * Complex.I) ^ 2) c := by
        have h3 := (hz.pow 3).div_const (3 : ℂ)
        simpa using h3.congr_deriv (by norm_num)
      exact (hpow.mul hphase.cexp).congr_deriv (by
        simp only [Pi.pow_apply, Complex.ofReal_zero, zero_mul, sub_zero]; ring)
  exact Convex.is_const_of_fderivWithin_eq_zero (f := G) (convex_Ioi 0)
    (fun c hc ↦ (hderiv c hc).differentiableAt.differentiableWithinAt)
    (fun c hc ↦ by
      rw [(hderiv c hc).hasFDerivAt.hasFDerivWithinAt.fderivWithin
        (isOpen_Ioi.uniqueDiffWithinAt hc)]
      ext; simp)
    hc₁ hc₂

private lemma rayPhase_re (c r θ : ℝ) :
    (((c : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 3 / 3).re =
      c ^ 3 / 3 + c ^ 2 * r * Real.cos θ + c * r ^ 2 * Real.cos (2 * θ) +
        r ^ 3 / 3 * Real.cos (3 * θ) := by
  have he (φ : ℝ) : (Complex.exp ((φ : ℂ) * Complex.I)).re = Real.cos φ := by
    rw [Complex.exp_mul_I]; simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have he2 : (Complex.exp ((θ : ℂ) * Complex.I) ^ 2).re = Real.cos (2 * θ) := by
    rw [← exp_natCast_mul, show (2 : ℕ) * ((θ : ℂ) * Complex.I) =
      ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring, he]
  have he3 : (Complex.exp ((θ : ℂ) * Complex.I) ^ 3).re = Real.cos (3 * θ) := by
    rw [← exp_natCast_mul, show (3 : ℕ) * ((θ : ℂ) * Complex.I) =
      ((3 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring, he]
  have hexp : ((c : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 3 / 3 =
      ((c ^ 3 / 3 : ℝ) : ℂ) +
      ((c ^ 2 * r : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) +
      ((c * r ^ 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ^ 2 +
      ((r ^ 3 / 3 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ^ 3 := by
    push_cast; ring
  rw [hexp, Complex.add_re, Complex.add_re, Complex.add_re, Complex.ofReal_re,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, he θ, he2, he3]

private lemma rayPhase_re_le_of_mem_Icc {c r θ : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hθ : θ ∈ Set.Icc (Real.pi / 3) (Real.pi / 2)) :
    (((c : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 3 / 3).re ≤
      c ^ 3 / 3 + c ^ 2 * r - c / 2 * r ^ 2 := by
  rw [rayPhase_re]
  have hcos1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hcos2 : Real.cos (2 * θ) ≤ -(1 / 2 : ℝ) := by
    have hmono := Real.strictAntiOn_cos.antitoneOn
    have hmem1 : (2 * Real.pi / 3 : ℝ) ∈ Set.Icc 0 Real.pi :=
      ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hmem2 : 2 * θ ∈ Set.Icc 0 Real.pi := ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
    have hle := hmono hmem1 hmem2 (by linarith [hθ.1])
    have hval : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]
    linarith
  have hcos3 : Real.cos (3 * θ) ≤ 0 := by
    rw [show 3 * θ = (3 * θ - Real.pi) + Real.pi by ring, Real.cos_add_pi]
    have hge : 0 ≤ Real.cos (3 * θ - Real.pi) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
    linarith
  have h1 : c ^ 2 * r * Real.cos θ ≤ c ^ 2 * r * 1 :=
    mul_le_mul_of_nonneg_left hcos1 (by positivity)
  have h2 : c * r ^ 2 * Real.cos (2 * θ) ≤ c * r ^ 2 * (-(1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_left hcos2 (by positivity)
  have h3 : r ^ 3 / 3 * Real.cos (3 * θ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hcos3
  linarith

private lemma integrableOn_ray_dom {c : ℝ} (hc : 0 < c) (k : ℕ) :
    IntegrableOn (fun r : ℝ ↦ (c + r) ^ k * Real.exp (c ^ 3 / 3 + c ^ 2 * r - c / 2 * r ^ 2))
      (Set.Ioi 0) volume := by
  have hsq : ∀ r : ℝ, c ^ 3 / 3 + c ^ 2 * r - c / 2 * r ^ 2 ≤
      (c ^ 3 / 3 + c ^ 3) + (-(c / 4) * r ^ 2) := fun r ↦ by
    have : 0 ≤ (c / 2 * r - c ^ 2) ^ 2 / c := by positivity
    have heq : (c / 2 * r - c ^ 2) ^ 2 / c = c / 4 * r ^ 2 - c ^ 2 * r + c ^ 3 := by
      field_simp [hc.ne']; ring
    linarith
  have hdom : Integrable fun r : ℝ ↦
      Real.exp (c ^ 3 / 3 + c ^ 3) * ((c + |r|) ^ k * Real.exp (-(c / 4) * r ^ 2)) :=
    (integrable_pow_add_mul_exp_neg_sq (by positivity : 0 < c / 4) c k).const_mul _
  refine hdom.integrableOn.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [Set.mem_Ioi] at hr
  rw [Real.norm_of_nonneg (by positivity), abs_of_pos hr]
  calc (c + r) ^ k * Real.exp (c ^ 3 / 3 + c ^ 2 * r - c / 2 * r ^ 2)
      ≤ (c + r) ^ k * Real.exp ((c ^ 3 / 3 + c ^ 3) + (-(c / 4) * r ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hsq r)) (by positivity)
    _ = Real.exp (c ^ 3 / 3 + c ^ 3) * ((c + r) ^ k * Real.exp (-(c / 4) * r ^ 2)) := by
        rw [Real.exp_add]; ring

private def airyRayIntegrand (k : ℕ) (c θ r : ℝ) : ℂ :=
  Complex.exp ((θ : ℂ) * Complex.I) *
    ((c : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k *
    Complex.exp (((c : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 3 / 3)

private lemma norm_airyRayIntegrand_le {c r θ : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hθ : θ ∈ Set.Icc (Real.pi / 3) (Real.pi / 2)) (k : ℕ) :
    ‖airyRayIntegrand k c θ r‖ ≤
      (c + r) ^ k * Real.exp (c ^ 3 / 3 + c ^ 2 * r - c / 2 * r ^ 2) := by
  dsimp only [airyRayIntegrand]
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_pow, Complex.norm_exp]
  have hz : ‖(c : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ c + r := by
    calc ‖(c : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖
        ≤ ‖(c : ℂ)‖ + ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ := norm_add_le _ _
      _ = c + r := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc, norm_mul,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr,
            Complex.norm_exp_ofReal_mul_I, mul_one]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz k)
    (Real.exp_le_exp.mpr (rayPhase_re_le_of_mem_Icc hc hr hθ))
    (Real.exp_pos _).le (by positivity)

private lemma norm_airyRayDeriv_le {c r θ : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hθ : θ ∈ Set.Icc (Real.pi / 3) (Real.pi / 2)) (k : ℕ) :
    ‖Complex.I * (Complex.exp ((θ : ℂ) * Complex.I) *
          ((c : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k *
          Complex.exp (((c : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 3 / 3) +
        (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ^ 2 *
          ((k : ℂ) * ((c : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (k - 1) +
            ((c : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (k + 2)) *
          Complex.exp (((c : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 3 / 3))‖ ≤
      ((c + r) ^ k + (k : ℝ) * (c + r) ^ k + (c + r) ^ (k + 3)) *
        Real.exp (c ^ 3 / 3 + c ^ 2 * r - c / 2 * r ^ 2) := by
  set eθ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  set z : ℂ := (c : ℂ) + (r : ℂ) * eθ
  rw [norm_mul, Complex.norm_I, one_mul]
  have henorm : ‖eθ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hzle : ‖z‖ ≤ c + r := by
    calc ‖z‖ ≤ ‖(c : ℂ)‖ + ‖(r : ℂ) * eθ‖ := norm_add_le _ _
      _ = c + r := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, norm_mul,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, henorm, mul_one]
  have hexple : ‖Complex.exp (z ^ 3 / 3)‖ ≤
      Real.exp (c ^ 3 / 3 + c ^ 2 * r - c / 2 * r ^ 2) := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (rayPhase_re_le_of_mem_Icc hc.le hr.le hθ)
  have hr_le : r ≤ c + r := by linarith
  have h1le : ‖eθ * z ^ k * Complex.exp (z ^ 3 / 3)‖ ≤
      (c + r) ^ k * Real.exp (c ^ 3 / 3 + c ^ 2 * r - c / 2 * r ^ 2) := by
    rw [norm_mul, norm_mul, henorm, one_mul, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hzle k) hexple
      (norm_nonneg _) (by positivity)
  have h2le : ‖(r : ℂ) * eθ ^ 2 * ((k : ℂ) * z ^ (k - 1) + z ^ (k + 2)) *
        Complex.exp (z ^ 3 / 3)‖ ≤
      ((k : ℝ) * (c + r) ^ k + (c + r) ^ (k + 3)) *
        Real.exp (c ^ 3 / 3 + c ^ 2 * r - c / 2 * r ^ 2) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      norm_pow, henorm, one_pow, mul_one]
    have hmid : r * ‖(k : ℂ) * z ^ (k - 1) + z ^ (k + 2)‖ ≤
        (k : ℝ) * (c + r) ^ k + (c + r) ^ (k + 3) := by
      have ha := norm_add_le ((k : ℂ) * z ^ (k - 1)) (z ^ (k + 2))
      rw [norm_mul, Complex.norm_natCast, norm_pow, norm_pow] at ha
      have ha1 : r * ((k : ℝ) * ‖z‖ ^ (k - 1)) ≤ (k : ℝ) * (c + r) ^ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        · have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
          calc r * ((k : ℝ) * ‖z‖ ^ (k - 1))
              ≤ (c + r) * ((k : ℝ) * (c + r) ^ (k - 1)) :=
                mul_le_mul hr_le (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg _) hzle _) (Nat.cast_nonneg k))
                  (by positivity) (by positivity)
            _ = (k : ℝ) * (c + r) ^ (k - 1 + 1) := by rw [pow_succ]; ring
            _ = (k : ℝ) * (c + r) ^ k := by rw [hk1]
      have ha2 : r * ‖z‖ ^ (k + 2) ≤ (c + r) ^ (k + 3) := by
        calc r * ‖z‖ ^ (k + 2)
            ≤ (c + r) * (c + r) ^ (k + 2) :=
              mul_le_mul hr_le (pow_le_pow_left₀ (norm_nonneg _) hzle _)
                (by positivity) (by positivity)
          _ = (c + r) ^ (k + 3) := by ring
      nlinarith
    exact mul_le_mul hmid hexple (norm_nonneg _) (by positivity)
  have htot := norm_add_le (eθ * z ^ k * Complex.exp (z ^ 3 / 3))
    ((r : ℂ) * eθ ^ 2 * ((k : ℂ) * z ^ (k - 1) + z ^ (k + 2)) * Complex.exp (z ^ 3 / 3))
  linarith

private lemma rayInt_eq_pi_div_three (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∫ r in Set.Ioi (0 : ℝ), airyRayIntegrand k c (Real.pi / 2) r =
      ∫ r in Set.Ioi (0 : ℝ), airyRayIntegrand k c (Real.pi / 3) r := by
  let H : ℝ → ℂ := fun θ ↦ ∫ r in Set.Ioi (0 : ℝ), airyRayIntegrand k c θ r
  have hcont : ContinuousOn H (Set.Icc (Real.pi / 3) (Real.pi / 2)) := by
    intro θ₀ hθ₀
    refine continuousWithinAt_of_dominated (bound := fun r : ℝ ↦
        (c + r) ^ k * Real.exp (c ^ 3 / 3 + c ^ 2 * r - c / 2 * r ^ 2)) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun θ ↦ (by unfold airyRayIntegrand; fun_prop :
        Continuous fun r : ℝ ↦ airyRayIntegrand k c θ r).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with θ hθ
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact norm_airyRayIntegrand_le hc.le (le_of_lt hr) hθ k
    · exact integrableOn_ray_dom hc k
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
      exact (by unfold airyRayIntegrand; fun_prop :
        Continuous fun θ : ℝ ↦ airyRayIntegrand k c θ r).continuousWithinAt
  have hderiv : ∀ θ ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2), HasDerivAt H 0 θ := by
    intro θ₀ hθ₀
    let eθ (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    let z (θ r : ℝ) : ℂ := (c : ℂ) + (r : ℂ) * eθ θ
    let F' : ℝ → ℝ → ℂ := fun θ r ↦
      Complex.I * (eθ θ * z θ r ^ k * Complex.exp (z θ r ^ 3 / 3) +
        (r : ℂ) * eθ θ ^ 2 * ((k : ℂ) * z θ r ^ (k - 1) + z θ r ^ (k + 2)) *
          Complex.exp (z θ r ^ 3 / 3))
    let bound : ℝ → ℝ := fun r ↦
      ((c + r) ^ k + (k : ℝ) * (c + r) ^ k + (c + r) ^ (k + 3)) *
        Real.exp (c ^ 3 / 3 + c ^ 2 * r - c / 2 * r ^ 2)
    have hbound_int : IntegrableOn bound (Set.Ioi 0) volume := by
      have h1 := integrableOn_ray_dom hc k
      have h2 := (integrableOn_ray_dom hc k).const_mul (k : ℝ)
      have h3 := integrableOn_ray_dom hc (k + 3)
      refine ((h1.add h2).add h3).congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
      dsimp only [bound, Pi.add_apply]; ring
    have hhd : HasDerivAt H (∫ r in Set.Ioi (0 : ℝ), F' θ₀ r) θ₀ :=
      (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := volume.restrict (Set.Ioi 0))
        (F := fun θ r ↦ airyRayIntegrand k c θ r) (F' := F') (bound := bound)
        (s := Set.Ioo (Real.pi / 3) (Real.pi / 2)) (isOpen_Ioo.mem_nhds hθ₀) ?_ ?_ ?_ ?_ ?_ ?_).2
    · convert hhd using 1
      let P : ℝ → ℂ := fun r ↦
        (r : ℂ) * eθ θ₀ * z θ₀ r ^ k * Complex.exp (z θ₀ r ^ 3 / 3)
      have hPd (r : ℝ) (_ : r ∈ Set.Ici (0 : ℝ)) : HasDerivAt P (F' θ₀ r / Complex.I) r := by
        have hz_d : HasDerivAt (fun s : ℝ ↦ z θ₀ s) (eθ θ₀) r := by
          simpa [z] using (((hasDerivAt_id r).ofReal_comp).mul_const (eθ θ₀)).const_add (c : ℂ)
        have hpow := hz_d.pow k
        have h3 := (hz_d.pow 3).div_const (3 : ℂ)
        have hexp := h3.cexp
        have hr_d : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * eθ θ₀) (eθ θ₀) r := by
          simpa using ((hasDerivAt_id r).ofReal_comp).mul_const (eθ θ₀)
        have hall := (hr_d.mul hpow).mul hexp
        refine hall.congr_deriv ?_
        dsimp only [F']
        rw [mul_div_cancel_left₀ _ Complex.I_ne_zero, pow_add]
        norm_num; ring
      have hP_int : IntegrableOn (fun r : ℝ ↦ F' θ₀ r / Complex.I) (Set.Ioi 0) volume := by
        refine hbound_int.mono' (by dsimp only [F', eθ, z]; fun_prop) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        rw [norm_div, Complex.norm_I, div_one]
        exact norm_airyRayDeriv_le hc hr (Set.Ioo_subset_Icc_self hθ₀) k
      have hP_top : Tendsto P atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (g := fun r : ℝ ↦ Real.exp (c ^ 3 / 3 + c ^ 3) *
            ((c + r) ^ (k + 1) * Real.exp (-(c / 4) * r ^ 2))) ?_ ?_
        · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
          dsimp only [P]
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr,
            show ‖eθ θ₀‖ = 1 from Complex.norm_exp_ofReal_mul_I θ₀, mul_one, norm_pow,
            Complex.norm_exp]
          have hzle : ‖z θ₀ r‖ ≤ c + r := by
            calc ‖z θ₀ r‖ ≤ ‖(c : ℂ)‖ + ‖(r : ℂ) * eθ θ₀‖ := norm_add_le _ _
              _ = c + r := by
                  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, norm_mul,
                    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr,
                    show ‖eθ θ₀‖ = 1 from Complex.norm_exp_ofReal_mul_I θ₀, mul_one]
          have hsq : c ^ 3 / 3 + c ^ 2 * r - c / 2 * r ^ 2 ≤
              (c ^ 3 / 3 + c ^ 3) + (-(c / 4) * r ^ 2) := by
            have : 0 ≤ (c / 2 * r - c ^ 2) ^ 2 / c := by positivity
            have heq : (c / 2 * r - c ^ 2) ^ 2 / c = c / 4 * r ^ 2 - c ^ 2 * r + c ^ 3 := by
              field_simp [hc.ne']; ring
            linarith
          have hexp := Real.exp_le_exp.mpr ((rayPhase_re_le_of_mem_Icc hc.le hr
            (Set.Ioo_subset_Icc_self hθ₀)).trans hsq)
          rw [Real.exp_add] at hexp
          have hr1 : r * ‖z θ₀ r‖ ^ k ≤ (c + r) ^ (k + 1) := by
            calc r * ‖z θ₀ r‖ ^ k ≤ (c + r) * (c + r) ^ k :=
                  mul_le_mul (by linarith) (pow_le_pow_left₀ (norm_nonneg _) hzle k)
                    (by positivity) (by positivity)
              _ = (c + r) ^ (k + 1) := by rw [pow_succ']
          have := mul_le_mul hr1 hexp (Real.exp_pos _).le (by positivity)
          linarith
        · rw [← mul_zero (Real.exp (c ^ 3 / 3 + c ^ 3))]
          exact (tendsto_add_pow_mul_exp_neg_sq (by positivity : 0 < c / 4) c (k + 1)).const_mul _
      have hint0 := integral_Ioi_of_hasDerivAt_of_tendsto' hPd hP_int hP_top
      have hP0 : P 0 = 0 := by simp [P]
      rw [hP0, sub_zero] at hint0
      have hmul : ∫ r in Set.Ioi (0 : ℝ), F' θ₀ r =
          Complex.I * ∫ r in Set.Ioi (0 : ℝ), F' θ₀ r / Complex.I := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦
          (mul_div_cancel₀ _ Complex.I_ne_zero).symm
      rw [hmul, hint0, mul_zero]
    · exact Eventually.of_forall fun θ ↦ (by unfold airyRayIntegrand; fun_prop :
        Continuous fun r : ℝ ↦ airyRayIntegrand k c θ r).aestronglyMeasurable
    · refine (integrableOn_ray_dom hc k).mono' (by unfold airyRayIntegrand; fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact norm_airyRayIntegrand_le hc.le (le_of_lt hr) (Set.Ioo_subset_Icc_self hθ₀) k
    · exact (by dsimp only [F', eθ, z]; fun_prop :
        Continuous fun r : ℝ ↦ F' θ₀ r).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr θ hθ
      exact norm_airyRayDeriv_le hc hr (Set.Ioo_subset_Icc_self hθ) k
    · exact hbound_int
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _ θ _
      have he_d : HasDerivAt eθ (Complex.I * eθ θ) θ := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) Complex.I θ := by
          simpa using ((hasDerivAt_id θ).ofReal_comp).mul_const Complex.I
        simpa [eθ, mul_comm] using h1.cexp
      have hz_d : HasDerivAt (fun s : ℝ ↦ z s r) ((r : ℂ) * (Complex.I * eθ θ)) θ := by
        simpa [z] using (he_d.const_mul (r : ℂ)).const_add (c : ℂ)
      have hpow := hz_d.pow k
      have h3 := (hz_d.pow 3).div_const (3 : ℂ)
      have hexp := h3.cexp
      exact ((he_d.mul hpow).mul hexp).congr_deriv (by
        dsimp only [F']; rw [pow_add]; norm_num; ring)
  have hpi_le : Real.pi / 3 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hre : (H (Real.pi / 2)).re = (H (Real.pi / 3)).re := by
    have hcre : ContinuousOn (fun θ ↦ (H θ).re) (Set.Icc (Real.pi / 3) (Real.pi / 2)) :=
      Complex.continuous_re.comp_continuousOn hcont
    have hdre : ∀ θ ∈ interior (Set.Icc (Real.pi / 3) (Real.pi / 2)),
        HasDerivAt (fun s ↦ (H s).re) 0 θ := fun θ hθ ↦ by
      rw [interior_Icc] at hθ
      exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ (hderiv θ hθ)).congr_deriv (by simp)
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcre
      (fun θ hθ ↦ (hdre θ hθ).differentiableAt.differentiableWithinAt)
      (fun θ hθ ↦ by rw [(hdre θ hθ).deriv])
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcre
      (fun θ hθ ↦ (hdre θ hθ).differentiableAt.differentiableWithinAt)
      (fun θ hθ ↦ by rw [(hdre θ hθ).deriv])
    exact le_antisymm (hanti ⟨le_rfl, hpi_le⟩ ⟨hpi_le, le_rfl⟩ hpi_le)
      (hmono ⟨le_rfl, hpi_le⟩ ⟨hpi_le, le_rfl⟩ hpi_le)
  have him : (H (Real.pi / 2)).im = (H (Real.pi / 3)).im := by
    have hcim : ContinuousOn (fun θ ↦ (H θ).im) (Set.Icc (Real.pi / 3) (Real.pi / 2)) :=
      Complex.continuous_im.comp_continuousOn hcont
    have hdim : ∀ θ ∈ interior (Set.Icc (Real.pi / 3) (Real.pi / 2)),
        HasDerivAt (fun s ↦ (H s).im) 0 θ := fun θ hθ ↦ by
      rw [interior_Icc] at hθ
      exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ (hderiv θ hθ)).congr_deriv (by simp)
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcim
      (fun θ hθ ↦ (hdim θ hθ).differentiableAt.differentiableWithinAt)
      (fun θ hθ ↦ by rw [(hdim θ hθ).deriv])
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcim
      (fun θ hθ ↦ (hdim θ hθ).differentiableAt.differentiableWithinAt)
      (fun θ hθ ↦ by rw [(hdim θ hθ).deriv])
    exact le_antisymm (hanti ⟨le_rfl, hpi_le⟩ ⟨hpi_le, le_rfl⟩ hpi_le)
      (hmono ⟨le_rfl, hpi_le⟩ ⟨hpi_le, le_rfl⟩ hpi_le)
  exact Complex.ext hre him

private lemma airyVertMoment_eval (k : ℕ) {c : ℝ} (hc : 0 < c) :
    (1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, ((c : ℂ) + (t : ℂ) * Complex.I) ^ k * airyVertIntegrand c 0 t =
      (((Real.sin ((k + 1 : ℝ) * Real.pi / 3) / Real.pi) *
        ∫ r in Set.Ioi (0 : ℝ), r ^ k * Real.exp (-(r ^ 3 / 3)) : ℝ) : ℂ) := by
  have hrel (c' : ℝ) (hc' : 0 < c') :
      (1 / (2 * Real.pi : ℂ)) *
          ∫ t : ℝ, ((c' : ℂ) + (t : ℂ) * Complex.I) ^ k * airyVertIntegrand c' 0 t =
        (1 / (2 * Real.pi * Complex.I)) *
          ((∫ r in Set.Ioi (0 : ℝ), airyRayIntegrand k c' (Real.pi / 3) r) -
            starRingEnd ℂ (∫ r in Set.Ioi (0 : ℝ), airyRayIntegrand k c' (Real.pi / 3) r)) := by
    rw [← rayInt_eq_pi_div_three k hc']
    have he : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
    have hpos : ∫ r in Set.Ioi (0 : ℝ), airyRayIntegrand k c' (Real.pi / 2) r =
        Complex.I * ∫ r in Set.Ioi (0 : ℝ),
          ((c' : ℂ) + (r : ℂ) * Complex.I) ^ k * airyVertIntegrand c' 0 r := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      simp only [airyRayIntegrand, airyVertIntegrand, he, Complex.ofReal_zero, zero_mul, sub_zero,
        mul_assoc]
    have hconj : starRingEnd ℂ (∫ r in Set.Ioi (0 : ℝ), airyRayIntegrand k c' (Real.pi / 2) r) =
        -Complex.I * ∫ r in Set.Iio (0 : ℝ),
          ((c' : ℂ) + (r : ℂ) * Complex.I) ^ k * airyVertIntegrand c' 0 r := by
      rw [hpos, map_mul, Complex.conj_I, ← integral_conj]
      congr 1
      have hpt : (fun r : ℝ ↦ starRingEnd ℂ
            (((c' : ℂ) + (r : ℂ) * Complex.I) ^ k * airyVertIntegrand c' 0 r)) =
          fun r : ℝ ↦ ((c' : ℂ) + ((-r : ℝ) : ℂ) * Complex.I) ^ k *
            airyVertIntegrand c' 0 (-r) := by
        ext r
        rw [map_mul, map_pow, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
          Complex.conj_I, ← airyVertIntegrand_neg]
        push_cast; ring
      rw [hpt, ← MeasureTheory.integral_Iic_eq_integral_Iio]
      simpa using _root_.integral_comp_neg_Ioi (c := (0 : ℝ))
        (f := fun r : ℝ ↦ ((c' : ℂ) + (r : ℂ) * Complex.I) ^ k * airyVertIntegrand c' 0 r)
    rw [hconj, hpos]
    have hsplit : (∫ t : ℝ, ((c' : ℂ) + (t : ℂ) * Complex.I) ^ k * airyVertIntegrand c' 0 t) =
        (∫ r in Set.Iio (0 : ℝ), ((c' : ℂ) + (r : ℂ) * Complex.I) ^ k * airyVertIntegrand c' 0 r) +
        (∫ r in Set.Ioi (0 : ℝ), ((c' : ℂ) + (r : ℂ) * Complex.I) ^ k *
          airyVertIntegrand c' 0 r) := by
      have hint := integrable_pow_mul_airyVertIntegrand hc' 0 k
      rw [← MeasureTheory.setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
        setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          hint.integrableOn hint.integrableOn,
        MeasureTheory.integral_Iic_eq_integral_Iio]
    rw [hsplit]
    set A := ∫ r in Set.Iio (0 : ℝ), ((c' : ℂ) + (r : ℂ) * Complex.I) ^ k * airyVertIntegrand c' 0 r
    set B := ∫ r in Set.Ioi (0 : ℝ), ((c' : ℂ) + (r : ℂ) * Complex.I) ^ k * airyVertIntegrand c' 0 r
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi, Complex.I_ne_zero]; ring
  have hlim : Tendsto
      (fun c' : ℝ ↦ ∫ r in Set.Ioi (0 : ℝ), airyRayIntegrand k c' (Real.pi / 3) r)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Complex.exp (((k + 1 : ℝ) * Real.pi / 3 : ℝ) * Complex.I) *
        ((∫ r in Set.Ioi (0 : ℝ), r ^ k * Real.exp (-(r ^ 3 / 3)) : ℝ) : ℂ))) := by
    have hdom_int : IntegrableOn
        (fun r : ℝ ↦ (1 + r) ^ k * Real.exp (1 / 3 + r / 2 - r ^ 3 / 3)) (Set.Ioi 0) volume := by
      have hbound : ∀ r : ℝ, 0 ≤ r →
          (1 + r) ^ k * Real.exp (1 / 3 + r / 2 - r ^ 3 / 3) ≤
            Real.exp (1 / 3 + 1) * ((1 + r) ^ k * Real.exp (-(1 / 6) * r ^ 3)) := fun r hr ↦ by
        have hcube : r / 2 - r ^ 3 / 3 ≤ 1 - (1 / 6) * r ^ 3 := by
          have : 0 ≤ (r - 1) ^ 2 * (r + 2) := by positivity
          nlinarith
        have he := Real.exp_le_exp.mpr (by linarith : 1 / 3 + r / 2 - r ^ 3 / 3 ≤
          (1 / 3 + 1) + (-(1 / 6) * r ^ 3))
        rw [Real.exp_add] at he
        calc (1 + r) ^ k * Real.exp (1 / 3 + r / 2 - r ^ 3 / 3)
            ≤ (1 + r) ^ k * (Real.exp (1 / 3 + 1) * Real.exp (-(1 / 6) * r ^ 3)) :=
              mul_le_mul_of_nonneg_left he (by positivity)
          _ = Real.exp (1 / 3 + 1) * ((1 + r) ^ k * Real.exp (-(1 / 6) * r ^ 3)) := by ring
      have hdom2 : IntegrableOn
          (fun r : ℝ ↦ Real.exp (1 / 3 + 1) * ((1 + r) ^ k * Real.exp (-(1 / 6) * r ^ 3)))
          (Set.Ioi 0) volume := by
        have hsum : ∀ r : ℝ, (1 + r) ^ k * Real.exp (-(1 / 6) * r ^ 3) =
            ∑ j ∈ Finset.range (k + 1),
              (k.choose j : ℝ) * (r ^ (k - j) * Real.exp (-(1 / 6) * r ^ 3)) := fun r ↦ by
          rw [add_pow, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by simp; ring
        simp_rw [hsum]
        refine (integrable_finset_sum_aux _ _ fun j _ ↦ ?_).const_mul _
        refine Integrable.const_mul ?_ _
        have hgam := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 3) (s := ((k - j : ℕ) : ℝ))
          (b := 1 / 6) (by linarith [Nat.cast_nonneg (α := ℝ) (k - j)]) (by norm_num) (by norm_num)
        refine hgam.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
        rw [Set.mem_Ioi] at hr
        simp only [Real.rpow_natCast, Real.rpow_ofNat, neg_mul]
      refine hdom2.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [Set.mem_Ioi] at hr
      rw [Real.norm_of_nonneg (by positivity)]
      exact hbound r hr.le
    have htend := tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Set.Ioi 0)) (l := nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (F := fun c' r ↦ airyRayIntegrand k c' (Real.pi / 3) r)
      (f := fun r ↦ Complex.exp (((k + 1 : ℝ) * Real.pi / 3 : ℝ) * Complex.I) *
        ((r ^ k * Real.exp (-(r ^ 3 / 3)) : ℝ) : ℂ))
      (bound := fun r ↦ (1 + r) ^ k * Real.exp (1 / 3 + r / 2 - r ^ 3 / 3))
      (Eventually.of_forall fun c' ↦ (by unfold airyRayIntegrand; fun_prop :
        Continuous fun r : ℝ ↦ airyRayIntegrand k c' (Real.pi / 3) r).aestronglyMeasurable)
      ?_ hdom_int ?_
    · rw [integral_const_mul] at htend
      have hreal : (∫ r in Set.Ioi (0 : ℝ), ((r ^ k * Real.exp (-(r ^ 3 / 3)) : ℝ) : ℂ)) =
          ((∫ r in Set.Ioi (0 : ℝ), r ^ k * Real.exp (-(r ^ 3 / 3)) : ℝ) : ℂ) := by
        have hint_r : IntegrableOn (fun r : ℝ ↦ r ^ k * Real.exp (-(r ^ 3 / 3)))
            (Set.Ioi 0) volume := by
          have hgam := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 3) (s := (k : ℝ))
            (b := 1 / 3) (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num) (by norm_num)
          refine hgam.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
          simp only [Real.rpow_natCast, Real.rpow_ofNat]; ring_nf
        simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint_r
      rw [hreal] at htend
      exact htend
    · have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
        Ioo_mem_nhdsGT zero_lt_one
      filter_upwards [hIoo] with c' hc'
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [Set.mem_Ioi] at hr
      dsimp only [airyRayIntegrand]
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_pow, Complex.norm_exp]
      have hzle : ‖(c' : ℂ) + (r : ℂ) * Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I)‖ ≤
          1 + r := by
        calc ‖(c' : ℂ) + (r : ℂ) * Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I)‖
            ≤ ‖(c' : ℂ)‖ + ‖(r : ℂ) * Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I)‖ :=
              norm_add_le _ _
          _ = c' + r := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc'.1, norm_mul,
                Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
                Complex.norm_exp_ofReal_mul_I, mul_one]
          _ ≤ 1 + r := by linarith [hc'.2]
      have hre : (((c' : ℂ) + (r : ℂ) * Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I)) ^ 3 /
            3).re ≤ 1 / 3 + r / 2 - r ^ 3 / 3 := by
        rw [rayPhase_re, Real.cos_pi_div_three,
          show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_three, show 3 * (Real.pi / 3) = Real.pi by ring, Real.cos_pi]
        have h1 : c' ^ 3 ≤ 1 := pow_le_one₀ hc'.1.le hc'.2.le
        have h2 : c' ^ 2 ≤ 1 := pow_le_one₀ hc'.1.le hc'.2.le
        have h3 : 0 ≤ c' * r ^ 2 := mul_nonneg hc'.1.le (sq_nonneg r)
        nlinarith
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hzle k) (Real.exp_le_exp.mpr hre)
        (Real.exp_pos _).le (by positivity)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
      have hcont : Continuous fun c' : ℝ ↦ airyRayIntegrand k c' (Real.pi / 3) r := by
        unfold airyRayIntegrand; fun_prop
      have hlim0 := (hcont.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      convert hlim0 using 1
      congr 1
      dsimp only [airyRayIntegrand]
      have h3 : (((r : ℂ) * Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I)) ^ 3 / 3) =
          ((-(r ^ 3 / 3) : ℝ) : ℂ) := by
        rw [mul_pow, ← exp_natCast_mul,
          show (3 : ℕ) * (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) = (Real.pi : ℂ) * Complex.I by
            push_cast; ring,
          Complex.exp_pi_mul_I]
        push_cast; ring
      rw [Complex.ofReal_zero, zero_add, mul_pow, ← exp_natCast_mul, h3, Complex.ofReal_mul,
        Complex.ofReal_pow, Complex.ofReal_exp]
      have hexp_mul : Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((k : ℕ) * (((Real.pi / 3 : ℝ) : ℂ) * Complex.I)) =
          Complex.exp ((((k + 1 : ℝ) * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination -(r : ℂ) ^ k * Complex.exp ((-(r ^ 3 / 3) : ℝ) : ℂ) * hexp_mul
  have hlim_full : Tendsto
      (fun c' : ℝ ↦ (1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, ((c' : ℂ) + (t : ℂ) * Complex.I) ^ k * airyVertIntegrand c' 0 t)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (((Real.sin ((k + 1 : ℝ) * Real.pi / 3) / Real.pi) *
        ∫ r in Set.Ioi (0 : ℝ), r ^ k * Real.exp (-(r ^ 3 / 3)) : ℝ) : ℂ)) := by
    have hsub := (hlim.sub (Complex.continuous_conj.continuousAt.tendsto.comp hlim)).const_mul
      (1 / (2 * Real.pi * Complex.I))
    have hval : (1 / (2 * Real.pi * Complex.I)) *
        (Complex.exp ((((k + 1 : ℝ) * Real.pi / 3 : ℝ) : ℂ) * Complex.I) *
            ((∫ r in Set.Ioi (0 : ℝ), r ^ k * Real.exp (-(r ^ 3 / 3)) : ℝ) : ℂ) -
          starRingEnd ℂ (Complex.exp ((((k + 1 : ℝ) * Real.pi / 3 : ℝ) : ℂ) * Complex.I) *
            ((∫ r in Set.Ioi (0 : ℝ), r ^ k * Real.exp (-(r ^ 3 / 3)) : ℝ) : ℂ))) =
        (((Real.sin ((k + 1 : ℝ) * Real.pi / 3) / Real.pi) *
          ∫ r in Set.Ioi (0 : ℝ), r ^ k * Real.exp (-(r ^ 3 / 3)) : ℝ) : ℂ) := by
      set α : ℝ := (k + 1 : ℝ) * Real.pi / 3
      rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_ofReal, Complex.exp_mul_I, show ((α : ℂ) * -Complex.I) =
          -((α : ℂ) * Complex.I) by ring, Complex.exp_neg, Complex.exp_mul_I]
      have hcs := Complex.cos_sq_add_sin_sq (α : ℂ)
      have hinv : (Complex.cos (α : ℂ) + Complex.sin (α : ℂ) * Complex.I)⁻¹ =
          Complex.cos (α : ℂ) - Complex.sin (α : ℂ) * Complex.I := by
        apply inv_eq_of_mul_eq_one_right
        linear_combination hcs - Complex.I_sq * Complex.sin (α : ℂ) ^ 2
      rw [hinv, ← Complex.ofReal_sin]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp [hpi, Complex.I_ne_zero]; ring
    rw [hval] at hsub
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c' hc'
    exact (hrel c' hc').symm
  have hconst : Tendsto
      (fun c' : ℝ ↦ (1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, ((c' : ℂ) + (t : ℂ) * Complex.I) ^ k * airyVertIntegrand c' 0 t)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, ((c : ℂ) + (t : ℂ) * Complex.I) ^ k * airyVertIntegrand c 0 t)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c' hc'
    rw [airyVertMoment_const_in_c k hc hc']
  exact tendsto_nhds_unique hconst hlim_full

/-- **Complex vertical-line contour integral for `Real.airyAi`**: for every `c > 0` and every
`x : ℝ`, `(Real.airyAi x : ℂ) = (1 / (2π)) ∫_{t : ℝ} exp((c + it)³ / 3 - x (c + it)) dt`. -/
theorem ofReal_airyAi_eq_vertical_integral {c : ℝ} (hc : 0 < c) (x : ℝ) :
    (Real.airyAi x : ℂ) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) ^ 3 / 3 -
          (x : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) := by
  let F : ℝ → ℂ := fun y ↦ (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, airyVertIntegrand c y t
  let f : ℝ → ℝ := fun y ↦ (F y).re
  have hF_real (y : ℝ) : F y = (f y : ℂ) := by
    have him : (F y).im = 0 := by
      dsimp only [F]
      rw [show (1 / (2 * Real.pi : ℂ)) = (((1 / (2 * Real.pi) : ℝ) : ℂ)) by push_cast; rfl,
        Complex.im_ofReal_mul]
      have h0 := im_integral_pow_airyVertIntegrand c y 0
      simp only [pow_zero, one_mul] at h0
      rw [h0, mul_zero]
    exact Complex.ext rfl (by simp [him])
  have hF_d1 (y : ℝ) : HasDerivAt F
      ((1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, -(((c : ℂ) + (t : ℂ) * Complex.I) * airyVertIntegrand c y t)) y := by
    have h := (hasDerivAt_integral_pow_airyVertIntegrand hc 0 y).const_mul (1 / (2 * Real.pi : ℂ))
    simpa only [F, pow_zero, one_mul, zero_add, pow_one] using h
  have hF_d2 (y : ℝ) : HasDerivAt (deriv F)
      ((1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2 * airyVertIntegrand c y t) y := by
    have hdeq : deriv F = fun u ↦ -(1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, ((c : ℂ) + (t : ℂ) * Complex.I) ^ 1 * airyVertIntegrand c u t := by
      ext u
      rw [(hF_d1 u).deriv, integral_neg]
      simp only [pow_one]; ring
    rw [hdeq]
    simpa [integral_neg] using
      (hasDerivAt_integral_pow_airyVertIntegrand hc 1 y).const_mul (-(1 / (2 * Real.pi : ℂ)))
  have hf_d1 (y : ℝ) : HasDerivAt f
      (((1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, -(((c : ℂ) + (t : ℂ) * Complex.I) * airyVertIntegrand c y t)).re) y :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hF_d1 y)
  have hf_d2 (y : ℝ) : HasDerivAt (deriv f)
      (((1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2 * airyVertIntegrand c y t).re) y := by
    have hdeq : deriv f = fun u ↦ (deriv F u).re := by
      ext u; rw [(hf_d1 u).deriv, (hF_d1 u).deriv]
    rw [hdeq]
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hF_d2 y)
  have hode (y : ℝ) : deriv (deriv f) y = y * f y := by
    rw [(hf_d2 y).deriv]
    have hz := integral_deriv_airyVertIntegrand_eq_zero hc y 0
    simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero, one_mul] at hz
    have hsplit : ∫ t : ℝ, ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2 * airyVertIntegrand c y t =
        (y : ℂ) * ∫ t : ℝ, airyVertIntegrand c y t := by
      have hsub : (fun t : ℝ ↦ (((c : ℂ) + (t : ℂ) * Complex.I) ^ 2 - (y : ℂ)) *
            airyVertIntegrand c y t) =
          fun t : ℝ ↦ ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2 * airyVertIntegrand c y t -
            (y : ℂ) * airyVertIntegrand c y t := funext fun t ↦ by ring
      rw [hsub, integral_sub (integrable_pow_mul_airyVertIntegrand hc y 2)
        ((integrable_pow_mul_airyVertIntegrand hc y 0).const_mul (y : ℂ) |>.congr
          (.of_forall fun t ↦ by simp)), integral_const_mul] at hz
      exact sub_eq_zero.mp hz
    rw [hsplit]
    dsimp only [f, F]
    rw [show (1 / (2 * Real.pi : ℂ)) * ((y : ℂ) * ∫ t : ℝ, airyVertIntegrand c y t) =
        (y : ℂ) * ((1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, airyVertIntegrand c y t) by ring,
      Complex.re_ofReal_mul]
  have hf0 : f 0 = Real.airyAi 0 := by
    have h0 := airyVertMoment_eval 0 hc
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_add] at h0
    have hre := congrArg Complex.re h0
    rw [Complex.ofReal_re] at hre
    change f 0 = _ at hre
    rw [hre, Real.airyAi_zero]
    have hint : ∫ r in Set.Ioi (0 : ℝ), Real.exp (-(r ^ 3 / 3)) =
        (3 : ℝ) ^ (-2 / 3 : ℝ) * Real.Gamma (1 / 3) := by
      have hgam := _root_.integral_exp_neg_mul_rpow (p := 3) (b := 1 / 3)
        (by norm_num) (by norm_num)
      have heq : (fun r : ℝ ↦ Real.exp (-(r ^ 3 / 3))) =
          fun r : ℝ ↦ Real.exp (-(1 / 3) * r ^ (3 : ℝ)) := by
        ext r; rw [Real.rpow_ofNat]; ring_nf
      rw [heq, hgam, Real.Gamma_add_one (by norm_num : (1 / 3 : ℝ) ≠ 0),
        one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3),
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
        show -(-1 / 3 : ℝ) = 1 / 3 by norm_num,
        show (3 : ℝ) ^ (1 / 3 : ℝ) * ((3 : ℝ)⁻¹ * Real.Gamma 3⁻¹) =
          ((3 : ℝ) ^ (1 / 3 : ℝ) * (3 : ℝ) ^ (-1 : ℝ)) * Real.Gamma 3⁻¹ by
            rw [Real.rpow_neg_one]; ring,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      norm_num
    rw [hint, Real.sin_pi_div_three]
    have href := Real.Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
      show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.sin_pi_div_three] at href
    have hG2 : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hsq3 : Real.sqrt 3 ≠ 0 := by positivity
    have href' : Real.sqrt 3 / 2 / Real.pi * Real.Gamma (1 / 3) = (Real.Gamma (2 / 3))⁻¹ := by
      have h1 : Real.sqrt 3 / 2 * (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) = Real.pi := by
        field_simp [hsq3] at href; linarith
      field_simp [Real.pi_ne_zero, hG2]; linarith
    calc Real.sqrt 3 / 2 / Real.pi * ((3 : ℝ) ^ (-2 / 3 : ℝ) * Real.Gamma (1 / 3))
        = (3 : ℝ) ^ (-2 / 3 : ℝ) * (Real.sqrt 3 / 2 / Real.pi * Real.Gamma (1 / 3)) := by ring
      _ = (3 : ℝ) ^ (-2 / 3 : ℝ) / Real.Gamma (2 / 3) := by rw [href', ← div_eq_mul_inv]
  have hfd0 : deriv f 0 = deriv Real.airyAi 0 := by
    rw [(hf_d1 0).deriv, integral_neg, mul_neg, Complex.neg_re]
    have h1 := airyVertMoment_eval 1 hc
    simp only [pow_one, Nat.cast_one] at h1
    have hre := congrArg Complex.re h1
    rw [Complex.ofReal_re] at hre
    rw [hre, Real.deriv_airyAi_zero]
    have hint : ∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-(r ^ 3 / 3)) =
        (3 : ℝ) ^ (-1 / 3 : ℝ) * Real.Gamma (2 / 3) := by
      have hgam := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 3) (q := 1) (b := 1 / 3)
        (by norm_num) (by norm_num) (by norm_num)
      have heq : (fun r : ℝ ↦ r * Real.exp (-(r ^ 3 / 3))) =
          fun r : ℝ ↦ r ^ (1 : ℝ) * Real.exp (-(1 / 3) * r ^ (3 : ℝ)) := by
        ext r; rw [Real.rpow_one, Real.rpow_ofNat]; ring_nf
      rw [heq, hgam, show (1 + 1 : ℝ) / 3 = 2 / 3 by norm_num,
        show -((1 : ℝ) + 1) / 3 = -(2 / 3) by norm_num,
        one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3),
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), neg_neg,
        show (3 : ℝ) ^ (2 / 3 : ℝ) * (3 : ℝ)⁻¹ * Real.Gamma (2 / 3) =
          ((3 : ℝ) ^ (2 / 3 : ℝ) * (3 : ℝ) ^ (-1 : ℝ)) * Real.Gamma (2 / 3) by
            rw [Real.rpow_neg_one],
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      norm_num
    rw [hint, show (1 + 1 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
    have href := Real.Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
      show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.sin_pi_div_three] at href
    have hG1 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hsq3 : Real.sqrt 3 ≠ 0 := by positivity
    have href' : Real.sqrt 3 / 2 / Real.pi * Real.Gamma (2 / 3) = (Real.Gamma (1 / 3))⁻¹ := by
      have h1 : Real.sqrt 3 / 2 * (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) = Real.pi := by
        field_simp [hsq3] at href; linarith
      field_simp [Real.pi_ne_zero, hG1]; linarith
    calc -(Real.sqrt 3 / 2 / Real.pi * ((3 : ℝ) ^ (-1 / 3 : ℝ) * Real.Gamma (2 / 3)))
        = -((3 : ℝ) ^ (-1 / 3 : ℝ) * (Real.sqrt 3 / 2 / Real.pi * Real.Gamma (2 / 3))) := by ring
      _ = -((3 : ℝ) ^ (-1 / 3 : ℝ) / Real.Gamma (1 / 3)) := by rw [href', ← div_eq_mul_inv]
      _ = -(3 : ℝ) ^ (-1 / 3 : ℝ) / Real.Gamma (1 / 3) := by ring
  have hfx : f x = Real.airyAi x := by
    have hsol := Real.eq_mul_airyAi_add_mul_airyBi_of_deriv_deriv_eq
      (fun y ↦ (hf_d1 y).differentiableAt) (fun y ↦ (hf_d2 y).differentiableAt) hode x
    rw [hf0, hfd0, Real.wronskian_airyAi_airyBi 0, mul_inv_cancel₀ Real.pi_ne_zero, one_mul,
      show Real.airyAi 0 * deriv Real.airyAi 0 - deriv Real.airyAi 0 * Real.airyAi 0 = 0 by ring,
      mul_zero, zero_mul, add_zero] at hsol
    exact hsol
  rw [← hfx, ← hF_real x]; rfl

/-- **Real vertical-line contour integral for `Real.airyAi`**: for every `c > 0` and `x : ℝ`,
`Real.airyAi x = ((1 / (2π)) ∫_{t : ℝ} exp((c + it)³ / 3 - x (c + it)) dt).re`. -/
theorem airyAi_eq_vertical_integral {c : ℝ} (hc : 0 < c) (x : ℝ) :
    Real.airyAi x =
      ((1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) ^ 3 / 3 -
          (x : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))).re := by
  have h := congrArg Complex.re (ofReal_airyAi_eq_vertical_integral hc x)
  simpa using h

/-- **Vertical-line contour integral for `deriv Real.airyAi`**: for every `c > 0` and `x : ℝ`,
`(deriv Real.airyAi x : ℂ) = (1 / (2π)) ∫_{t : ℝ} -(c + it) exp((c + it)³ / 3 - x (c + it)) dt`. -/
theorem ofReal_deriv_airyAi_eq_vertical_integral {c : ℝ} (hc : 0 < c) (x : ℝ) :
    ((deriv Real.airyAi x : ℝ) : ℂ) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, -(((c : ℂ) + (t : ℂ) * Complex.I) *
          Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) ^ 3 / 3 -
            (x : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))) := by
  have hfun : (fun y : ℝ ↦ (Real.airyAi y : ℂ)) = fun y ↦
      (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, airyVertIntegrand c y t :=
    funext fun y ↦ ofReal_airyAi_eq_vertical_integral hc y
  have hd1 : HasDerivAt (fun y : ℝ ↦ (Real.airyAi y : ℂ)) ((deriv Real.airyAi x : ℝ) : ℂ) x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (Real.differentiable_airyAi x).hasDerivAt
  have hd2 : HasDerivAt (fun y : ℝ ↦ (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, airyVertIntegrand c y t)
      ((1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, -(((c : ℂ) + (t : ℂ) * Complex.I) * airyVertIntegrand c x t)) x := by
    have h := (hasDerivAt_integral_pow_airyVertIntegrand hc 0 x).const_mul (1 / (2 * Real.pi : ℂ))
    simpa only [pow_zero, one_mul, zero_add, pow_one] using h
  rw [hfun] at hd1
  exact hd1.unique hd2

/-- **Real vertical-line contour integral for `deriv Real.airyAi`** valid for all `c > 0`. -/
theorem deriv_airyAi_eq_vertical_integral {c : ℝ} (hc : 0 < c) (x : ℝ) :
    deriv Real.airyAi x =
      ((1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, -(((c : ℂ) + (t : ℂ) * Complex.I) *
          Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) ^ 3 / 3 -
            (x : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)))).re := by
  have h := congrArg Complex.re (ofReal_deriv_airyAi_eq_vertical_integral hc x)
  simpa using h

/-- **Vertical-line contour integral for `x * Real.airyAi x = Ai''(x)`** valid for all `c > 0`. -/
theorem ofReal_mul_airyAi_eq_vertical_integral {c : ℝ} (hc : 0 < c) (x : ℝ) :
    ((x * Real.airyAi x : ℝ) : ℂ) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2 *
          Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) ^ 3 / 3 -
            (x : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) := by
  have hz := integral_deriv_airyVertIntegrand_eq_zero hc x 0
  simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero, one_mul] at hz
  have hsub : (fun t : ℝ ↦ (((c : ℂ) + (t : ℂ) * Complex.I) ^ 2 - (x : ℂ)) *
        airyVertIntegrand c x t) =
      fun t : ℝ ↦ ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2 * airyVertIntegrand c x t -
        (x : ℂ) * airyVertIntegrand c x t := funext fun t ↦ by ring
  rw [hsub, integral_sub (integrable_pow_mul_airyVertIntegrand hc x 2)
    ((integrable_pow_mul_airyVertIntegrand hc x 0).const_mul (x : ℂ) |>.congr
      (.of_forall fun t ↦ by simp)), integral_const_mul] at hz
  have heq := sub_eq_zero.mp hz
  rw [Complex.ofReal_mul, ofReal_airyAi_eq_vertical_integral hc x]
  change (x : ℂ) * ((1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, airyVertIntegrand c x t) =
    (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ,
      ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2 * airyVertIntegrand c x t
  rw [heq]; ring

/-! ### Exponential decay bounds and half-line Airy kernel integral representation -/


end ProbabilityTheory
