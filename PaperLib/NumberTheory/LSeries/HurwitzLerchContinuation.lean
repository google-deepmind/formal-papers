module

public import PaperLib.NumberTheory.LSeries.HurwitzLerchZeta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.NumberTheory.LSeries.HurwitzZeta

import PaperLib.NumberTheory.LSeries.DirichletEta.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Analytic Continuation of the Hurwitz–Lerch Zeta Function

This module constructs the entire analytic continuation in $s \in \mathbb{C}$ of the
Hurwitz–Lerch zeta function $\Phi(z, s, a)$ for $\{z \in \mathbb{C} : \|z\| \le 1,\, z \ne 1\}$
and $\{a \in \mathbb{C} : \mathrm{Re}(a) > 0\}$ via repeated integration by parts of the
Laplace–Mellin integral
$$\Phi(z, s, a) = \frac{(-1)^N}{\Gamma(s + N)} \int_0^\infty t^{s + N - 1}
  \frac{d^N}{dt^N}\!\left(\frac{e^{-a t}}{1 - z e^{-t}}\right) dt
  \qquad (\mathrm{Re}(s) + N > 0),$$
and derives classical specializations to the complex logarithm, inverse hyperbolic arctangent
series, Hurwitz zeta differences at $z = -1$, the Dirichlet eta / Riemann zeta relation, and the
$\log 2$ limit at $s = 1$.

## Main declarations

- `Complex.hurwitzLerchPhi`, `Complex.hurwitzLerchPhi_def`
- `Complex.hurwitzLerchPhi_eq_iteratedDeriv_integral`,
  `Complex.hurwitzLerchPhi_eq_gamma_inv_mul_integral`
- `Complex.hurwitzLerchPhi_eq_hurwitzLerchZeta_of_norm_lt_one`,
  `Complex.hurwitzLerchPhi_eq_hurwitzLerchZeta_of_one_lt_re`
- `Complex.differentiable_hurwitzLerchPhi_snd`, `Complex.hurwitzLerchPhi_zero_right`
- `Complex.mul_hurwitzLerchPhi_one_one_eq_neg_log`, `Complex.hurwitzLerchPhi_one_eq_log`,
  `Complex.exp_mul_hurwitzLerchPhi_one_half`, `Complex.hurwitzLerchPhi_neg_one_eq_two_cpow_mul_sub`,
  `Complex.hurwitzLerchPhi_neg_one_one_eq_one_sub_two_cpow_mul_riemannZeta`,
  `Complex.tendsto_hurwitzLerchPhi_neg_one_one_nhds_one`
- `Complex.hurwitzLerchPhi_neg_one_zero_half_witness`,
  `Complex.hurwitzLerchPhi_one_right_zero_guard_witness`
-/

@[expose] public section

namespace Complex

open Real Set Filter MeasureTheory PaperLib.DirichletEta
open scoped Topology

section Definition

/-- Analytic continuation of the Hurwitz–Lerch zeta function $\Phi(z, s, a)$ to
$\{z \in \mathbb{C} : \|z\| \le 1,\, z \ne 1\} \times \mathbb{C} \times
\{a \in \mathbb{C} : \mathrm{Re}(a) > 0\}$ via $N$-fold integration by parts of the
Laplace–Mellin integral with $N = \lfloor \max(0, 1 - \mathrm{Re}(s)) \rfloor + 1$, falling back
to `hurwitzLerchZeta` on $\|z\| < 1$ or $\|z\| \le 1,\, \mathrm{Re}(s) > 1$ and `0` elsewhere. -/
noncomputable def hurwitzLerchPhi (z s a : ℂ) : ℂ :=
  let _ := Classical.propDecidable
  if ‖z‖ ≤ 1 ∧ z ≠ 1 ∧ 0 < a.re then
    let N := Nat.floor (max 0 (1 - s.re)) + 1
    (-1 : ℂ) ^ N * (Complex.Gamma (s + (N : ℂ)))⁻¹ *
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + (N : ℂ) - 1) *
        iteratedDeriv N (fun u : ℝ ↦ Complex.exp (-a * (u : ℂ)) /
          (1 - z * Complex.exp (-(u : ℂ)))) t
  else if ‖z‖ < 1 ∨ (‖z‖ ≤ 1 ∧ 1 < s.re) then
    hurwitzLerchZeta z s a
  else 0

/-- Definitional unfolding of `Complex.hurwitzLerchPhi`. -/
theorem hurwitzLerchPhi_def (z s a : ℂ) :
    hurwitzLerchPhi z s a =
      let _ := Classical.propDecidable
      if ‖z‖ ≤ 1 ∧ z ≠ 1 ∧ 0 < a.re then
        let N := Nat.floor (max 0 (1 - s.re)) + 1
        (-1 : ℂ) ^ N * (Complex.Gamma (s + (N : ℂ)))⁻¹ *
          ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + (N : ℂ) - 1) *
            iteratedDeriv N (fun u : ℝ ↦ Complex.exp (-a * (u : ℂ)) /
              (1 - z * Complex.exp (-(u : ℂ)))) t
      else if ‖z‖ < 1 ∨ (‖z‖ ≤ 1 ∧ 1 < s.re) then
        hurwitzLerchZeta z s a
      else 0 := rfl

end Definition

section LaplaceMellinKernel

private noncomputable def hlKernel (z a : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-a * (t : ℂ)) / (1 - z * Complex.exp (-(t : ℂ)))

private noncomputable def hlTerm (z a c : ℂ) (k m : ℕ) (t : ℝ) : ℂ :=
  c * Complex.exp (-(a + (k : ℂ)) * (t : ℂ)) / (1 - z * Complex.exp (-(t : ℂ))) ^ (m + 1)

private lemma den_ne_zero_of_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) {t : ℝ} (ht : 0 ≤ t) :
    1 - z * Complex.exp (-(t : ℂ)) ≠ 0 := by
  rcases eq_or_lt_of_le ht with rfl | ht0
  · simp [sub_ne_zero, Ne.symm hz1]
  · intro h
    have heq : z * Complex.exp (-(t : ℂ)) = 1 := (sub_eq_zero.mp h).symm
    have hnorm : ‖z * Complex.exp (-(t : ℂ))‖ < 1 := by
      rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
      exact (mul_le_of_le_one_left (Real.exp_pos _).le hz).trans_lt
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht0))
    rw [heq, norm_one] at hnorm
    exact lt_irrefl 1 hnorm

private lemma exists_pos_le_norm_den {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, 0 ≤ t → η ≤ ‖1 - z * Complex.exp (-(t : ℂ))‖ := by
  have hcont : Continuous (fun t : ℝ ↦ ‖1 - z * Complex.exp (-(t : ℂ))‖) := by fun_prop
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr zero_le_one) hcont.continuousOn
  have hη₀ : 0 < ‖1 - z * Complex.exp (-(t₀ : ℂ))‖ :=
    norm_pos_iff.mpr (den_ne_zero_of_nonneg hz hz1 ht₀.1)
  have hη₁ : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  refine ⟨min ‖1 - z * Complex.exp (-(t₀ : ℂ))‖ (1 - Real.exp (-1)), lt_min hη₀ hη₁, fun t ht ↦ ?_⟩
  by_cases ht1 : t ≤ 1
  · exact (min_le_left _ _).trans (hmin ⟨ht, ht1⟩)
  · push Not at ht1
    refine (min_le_right _ _).trans ?_
    have hze : ‖z * Complex.exp (-(t : ℂ))‖ ≤ Real.exp (-1) := by
      rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
      exact (mul_le_of_le_one_left (Real.exp_pos _).le hz).trans
        (Real.exp_le_exp.mpr (by linarith))
    calc 1 - Real.exp (-1)
        ≤ 1 - ‖z * Complex.exp (-(t : ℂ))‖ := by linarith
      _ = ‖(1 : ℂ)‖ - ‖z * Complex.exp (-(t : ℂ))‖ := by rw [norm_one]
      _ ≤ ‖1 - z * Complex.exp (-(t : ℂ))‖ := norm_sub_norm_le _ _

private lemma hasDerivAt_hlTerm {z a c : ℂ} {k m : ℕ} {t : ℝ}
    (hden : 1 - z * Complex.exp (-(t : ℂ)) ≠ 0) :
    HasDerivAt (hlTerm z a c k m)
      (hlTerm z a (-c * (a + (k : ℂ))) k m t +
        hlTerm z a (-c * ((m + 1 : ℕ) : ℂ) * z) (k + 1) (m + 1) t) t := by
  let den : ℝ → ℂ := fun u ↦ 1 - z * Complex.exp (-(u : ℂ))
  have hofR : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
  have hexp1 : HasDerivAt (fun u : ℝ ↦ Complex.exp (-(a + (k : ℂ)) * (u : ℂ)))
      (-(a + (k : ℂ)) * Complex.exp (-(a + (k : ℂ)) * (t : ℂ))) t := by
    have h1 := (hofR.const_mul (-(a + (k : ℂ)))).cexp
    refine h1.congr_deriv ?_; ring
  have hexp2 : HasDerivAt (fun u : ℝ ↦ Complex.exp (-(u : ℂ))) (-Complex.exp (-(t : ℂ))) t := by
    have h1 := hofR.neg.cexp
    refine h1.congr_deriv ?_; simp
  have hden' : HasDerivAt den (z * Complex.exp (-(t : ℂ))) t := by
    have h1 := (hasDerivAt_const t (1 : ℂ)).sub (hexp2.const_mul z)
    refine h1.congr_deriv ?_; ring
  have hnum : HasDerivAt (fun u : ℝ ↦ c * Complex.exp (-(a + (k : ℂ)) * (u : ℂ)))
      (c * (-(a + (k : ℂ)) * Complex.exp (-(a + (k : ℂ)) * (t : ℂ)))) t :=
    hexp1.const_mul c
  have hpow : HasDerivAt (fun u : ℝ ↦ den u ^ (m + 1))
      (((m + 1 : ℕ) : ℂ) * den t ^ m * (z * Complex.exp (-(t : ℂ)))) t := by
    have h1 := hden'.pow (m + 1)
    refine h1.congr_deriv ?_; simp
  have hdiv := hnum.div hpow (pow_ne_zero (m + 1) hden)
  refine hdiv.congr_deriv ?_
  have hexp_add : Complex.exp (-(a + (k : ℂ)) * (t : ℂ)) * Complex.exp (-(t : ℂ)) =
      Complex.exp (-(a + ((k + 1 : ℕ) : ℂ)) * (t : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hpow_split : den t ^ (m + 1) = den t ^ m * den t := pow_succ (den t) m
  have hpow_split2 : den t ^ (m + 2) = den t ^ (m + 1) * den t := pow_succ (den t) (m + 1)
  dsimp only [hlTerm, den] at *
  rw [hpow_split, hpow_split2]
  field_simp [hden, pow_ne_zero m hden]
  have h1 : Complex.exp (-((a + (k : ℂ)) * (t : ℂ))) = Complex.exp (-(a + (k : ℂ)) * (t : ℂ)) := by
    congr 1; ring
  have h2 : Complex.exp (-((t : ℂ) * (a + ((k + 1 : ℕ) : ℂ)))) =
      Complex.exp (-(a + (k : ℂ)) * (t : ℂ)) * Complex.exp (-(t : ℂ)) := by
    rw [hexp_add]; congr 1; ring
  rw [h1, h2]
  ring

private lemma exists_list_iteratedDeriv_hlKernel (z a : ℂ) (n : ℕ) :
    ∃ L : List (ℂ × ℕ × ℕ), ∀ t : ℝ, 1 - z * Complex.exp (-(t : ℂ)) ≠ 0 →
      iteratedDeriv n (hlKernel z a) t = (L.map fun p ↦ hlTerm z a p.1 p.2.1 p.2.2 t).sum := by
  induction n with
  | zero =>
    refine ⟨[(1, 0, 0)], fun t _ ↦ ?_⟩
    simp [iteratedDeriv_zero, hlKernel, hlTerm]
  | succ n ih =>
    obtain ⟨L, hL⟩ := ih
    let step : ℂ × ℕ × ℕ → List (ℂ × ℕ × ℕ) := fun p ↦
      [(-p.1 * (a + (p.2.1 : ℂ)), p.2.1, p.2.2),
       (-p.1 * ((p.2.2 + 1 : ℕ) : ℂ) * z, p.2.1 + 1, p.2.2 + 1)]
    refine ⟨L.flatMap step, fun t ht ↦ ?_⟩
    have hU : IsOpen {u : ℝ | 1 - z * Complex.exp (-(u : ℂ)) ≠ 0} :=
      isOpen_ne.preimage (by fun_prop)
    have hev : iteratedDeriv n (hlKernel z a) =ᶠ[𝓝 t]
        fun u ↦ (L.map fun p ↦ hlTerm z a p.1 p.2.1 p.2.2 u).sum := by
      filter_upwards [hU.mem_nhds ht] with u hu
      exact hL u hu
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hsum_deriv : HasDerivAt (fun u ↦ (L.map fun p ↦ hlTerm z a p.1 p.2.1 p.2.2 u).sum)
        ((L.map fun p ↦ hlTerm z a (-p.1 * (a + (p.2.1 : ℂ))) p.2.1 p.2.2 t +
          hlTerm z a (-p.1 * ((p.2.2 + 1 : ℕ) : ℂ) * z) (p.2.1 + 1) (p.2.2 + 1) t).sum) t := by
      clear hL hev
      induction L with
      | nil => exact hasDerivAt_const t (0 : ℂ)
      | cons p ps ihps =>
        exact (hasDerivAt_hlTerm (z := z) (a := a) (c := p.1) (k := p.2.1) (m := p.2.2) ht).add
          ihps
    rw [hsum_deriv.deriv]
    clear hL hev hsum_deriv
    induction L with
    | nil => simp
    | cons p ps ihps =>
      dsimp only [step]
      rw [List.flatMap_cons, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [← ihps]

private lemma iteratedDeriv_hlKernel_properties {z a : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) (n : ℕ) :
    (∀ t : ℝ, 0 ≤ t →
      HasDerivAt (iteratedDeriv n (hlKernel z a)) (iteratedDeriv (n + 1) (hlKernel z a) t) t) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
      ‖iteratedDeriv n (hlKernel z a) t‖ ≤ C * Real.exp (-a.re * t)) := by
  obtain ⟨L, hL⟩ := exists_list_iteratedDeriv_hlKernel z a n
  have hU : IsOpen {u : ℝ | 1 - z * Complex.exp (-(u : ℂ)) ≠ 0} :=
    isOpen_ne.preimage (by fun_prop)
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · have htU : 1 - z * Complex.exp (-(t : ℂ)) ≠ 0 := den_ne_zero_of_nonneg hz hz1 ht
    have hdiff_sum : DifferentiableAt ℝ
        (fun u ↦ (L.map fun p ↦ hlTerm z a p.1 p.2.1 p.2.2 u).sum) t := by
      clear hL
      induction L with
      | nil => simp
      | cons p ps ihps =>
        exact (hasDerivAt_hlTerm (z := z) (a := a) (c := p.1) (k := p.2.1) (m := p.2.2)
          htU).differentiableAt.add ihps
    have hev : iteratedDeriv n (hlKernel z a) =ᶠ[𝓝 t]
        fun u ↦ (L.map fun p ↦ hlTerm z a p.1 p.2.1 p.2.2 u).sum := by
      filter_upwards [hU.mem_nhds htU] with u hu
      exact hL u hu
    rw [iteratedDeriv_succ]
    exact (hdiff_sum.congr_of_eventuallyEq hev).hasDerivAt
  · obtain ⟨η, hη, hη_le⟩ := exists_pos_le_norm_den hz hz1
    refine ⟨(L.map fun p ↦ ‖p.1‖ / η ^ (p.2.2 + 1)).sum,
      List.sum_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨p, _, rfl⟩; positivity),
      fun t ht ↦ ?_⟩
    rw [hL t (den_ne_zero_of_nonneg hz hz1 ht)]
    have hsum_mul : ∀ (M : List (ℂ × ℕ × ℕ)) (x : ℝ),
        (M.map fun p ↦ ‖p.1‖ / η ^ (p.2.2 + 1)).sum * x =
          (M.map fun p ↦ ‖p.1‖ / η ^ (p.2.2 + 1) * x).sum := fun M x ↦ by
      induction M with
      | nil => simp
      | cons p ps ihps => simp [add_mul, ihps]
    have hnorm_sum : ∀ M : List ℂ, ‖M.sum‖ ≤ (M.map fun x ↦ ‖x‖).sum := fun M ↦ by
      induction M with
      | nil => simp
      | cons x xs ihxs => simpa using (norm_add_le x xs.sum).trans (add_le_add_right ihxs _)
    rw [hsum_mul]
    refine (hnorm_sum _).trans ?_
    rw [List.map_map]
    refine List.Forall₂.sum_le_sum (List.forall₂_map_right_iff.mpr
      (List.forall₂_map_left_iff.mpr (List.forall₂_same.mpr fun p _ ↦ ?_)))
    dsimp only [Function.comp_def, hlTerm]
    rw [norm_div, norm_mul, norm_pow, Complex.norm_exp]
    have hexp_le : Real.exp ((-(a + (p.2.1 : ℂ)) * (t : ℂ)).re) ≤ Real.exp (-a.re * t) := by
      refine Real.exp_le_exp.mpr ?_
      simp only [neg_mul, neg_re, mul_re, add_re, natCast_re, ofReal_re, add_im, natCast_im,
        add_zero, ofReal_im, mul_zero, sub_zero]
      nlinarith [Nat.cast_nonneg (α := ℝ) p.2.1]
    have hden_le : η ^ (p.2.2 + 1) ≤ ‖1 - z * Complex.exp (-(t : ℂ))‖ ^ (p.2.2 + 1) :=
      pow_le_pow_left₀ hη.le (hη_le t ht) (p.2.2 + 1)
    calc ‖p.1‖ * Real.exp ((-(a + (p.2.1 : ℂ)) * (t : ℂ)).re) /
          ‖1 - z * Complex.exp (-(t : ℂ))‖ ^ (p.2.2 + 1)
        ≤ ‖p.1‖ * Real.exp (-a.re * t) / η ^ (p.2.2 + 1) :=
          div_le_div₀ (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
            (mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _))
            (pow_pos hη _) hden_le
      _ = ‖p.1‖ / η ^ (p.2.2 + 1) * Real.exp (-a.re * t) := by ring

end LaplaceMellinKernel

section IntegrabilityAndIBP

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    IntegrableOn (fun t : ℝ ↦ t ^ (σ - 1) * Real.exp (-α * t)) (Set.Ioi 0) := by
  have h1 : IntegrableOn (fun t : ℝ ↦ t ^ (σ - 1) * Real.exp (-α * t)) (Set.Ioc 0 1) := by
    have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ (σ - 1)) (Set.Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < σ - 1)).1
    refine hrpow.mono' (ContinuousOn.aestronglyMeasurable
      (fun t ht ↦ ((Real.continuousAt_rpow_const t (σ - 1) (Or.inl (ne_of_gt ht.1))).mul
        (by fun_prop)).continuousWithinAt) measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1.le _)
      (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))
  have h2 : IntegrableOn (fun t : ℝ ↦ t ^ (σ - 1) * Real.exp (-α * t)) (Set.Ioi 1) := by
    have htend := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (σ - 1) (α / 2) (half_pos hα)
    obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp htend) 1 zero_lt_one
    let M : ℝ := max 1 M₀
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (σ - 1) * Real.exp (-(α / 2) * t)) (Set.Icc 1 M) :=
      fun t ht ↦ ((Real.continuousAt_rpow_const t (σ - 1)
        (Or.inl (ne_of_gt (zero_lt_one.trans_le ht.1)))).mul (by fun_prop)).continuousWithinAt
    obtain ⟨t₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (le_max_left 1 M₀)) hcont
    let C : ℝ := max 1 (t₀ ^ (σ - 1) * Real.exp (-(α / 2) * t₀))
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hα)) 1).const_mul C).mono'
      (ContinuousOn.aestronglyMeasurable (fun t ht ↦
        ((Real.continuousAt_rpow_const t (σ - 1)
          (Or.inl (ne_of_gt (zero_lt_one.trans ht)))).mul (by fun_prop)).continuousWithinAt)
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [mem_Ioi] at ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
      (Real.exp_pos _).le)]
    have hexp_split : Real.exp (-α * t) = Real.exp (-(α / 2) * t) * Real.exp (-(α / 2) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hbound_half : t ^ (σ - 1) * Real.exp (-(α / 2) * t) ≤ C := by
      by_cases htM : t ≤ M
      · exact (hmax ⟨ht.le, htM⟩).trans (le_max_right _ _)
      · push Not at htM
        have h1 := hM₀ t ((le_max_right 1 M₀).trans htM.le)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg
          (Real.rpow_nonneg (zero_lt_one.trans ht).le _) (Real.exp_pos _).le)] at h1
        exact h1.le.trans (le_max_left _ _)
    calc t ^ (σ - 1) * Real.exp (-α * t)
        = (t ^ (σ - 1) * Real.exp (-(α / 2) * t)) * Real.exp (-(α / 2) * t) := by
          rw [hexp_split]; ring
      _ ≤ C * Real.exp (-(α / 2) * t) :=
          mul_le_mul_of_nonneg_right hbound_half (Real.exp_pos _).le
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact h1.union h2

private lemma integrableOn_cpow_mul_iteratedDeriv_hlKernel {z a w : ℂ} (hz : ‖z‖ ≤ 1)
    (hz1 : z ≠ 1) (ha : 0 < a.re) (hw : 0 < w.re) (n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (w - 1) * iteratedDeriv n (hlKernel z a) t)
      (Set.Ioi 0) := by
  obtain ⟨hderiv, C, _, hbound⟩ := iteratedDeriv_hlKernel_properties hz hz1 n
  have haesm : AEStronglyMeasurable
      (fun t : ℝ ↦ (t : ℂ) ^ (w - 1) * iteratedDeriv n (hlKernel z a) t)
      (volume.restrict (Set.Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    exact ((Complex.continuousAt_ofReal_cpow_const t (w - 1) (Or.inr (ne_of_gt ht))).mul
      (hderiv t (le_of_lt ht)).continuousAt).continuousWithinAt
  refine ((integrableOn_rpow_mul_exp_neg_mul_Ioi hw ha).const_mul C).mono' haesm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re]
  calc t ^ (w.re - 1) * ‖iteratedDeriv n (hlKernel z a) t‖
      ≤ t ^ (w.re - 1) * (C * Real.exp (-a.re * t)) :=
        mul_le_mul_of_nonneg_left (hbound t (le_of_lt ht)) (Real.rpow_nonneg (le_of_lt ht) _)
    _ = C * (t ^ (w.re - 1) * Real.exp (-a.re * t)) := by ring

private lemma laplaceMellin_step {z a w : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) (ha : 0 < a.re)
    (hw : 0 < w.re) (n : ℕ) :
    (Complex.Gamma w)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (w - 1) * iteratedDeriv n (hlKernel z a) t =
      -(Complex.Gamma (w + 1))⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((w + 1) - 1) *
          iteratedDeriv (n + 1) (hlKernel z a) t := by
  obtain ⟨hderiv_h, C, hC, hbound⟩ := iteratedDeriv_hlKernel_properties hz hz1 n
  let F : ℝ → ℂ := fun t ↦ if t = 0 then 0 else (t : ℂ) ^ w * iteratedDeriv n (hlKernel z a) t
  let F' : ℝ → ℂ := fun t ↦ w * (t : ℂ) ^ (w - 1) * iteratedDeriv n (hlKernel z a) t +
    (t : ℂ) ^ w * iteratedDeriv (n + 1) (hlKernel z a) t
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hF0 : F 0 = 0 := ite_eq_left rfl
  have hF_lim0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hr_pos : 0 < (ε / (C + 1)) ^ (1 / w.re) :=
      Real.rpow_pos_of_pos (div_pos hε (by linarith)) _
    refine ⟨(ε / (C + 1)) ^ (1 / w.re), hr_pos, fun t ht hdist ↦ ?_⟩
    rw [mem_Ioi] at ht
    rw [Real.dist_eq, sub_zero, abs_of_pos ht] at hdist
    simp only [F, ite_eq_right ht.ne', dist_zero_right, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos ht]
    have hexp1 : Real.exp (-a.re * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have htr : t ^ w.re < ε / (C + 1) := by
      calc t ^ w.re < ((ε / (C + 1)) ^ (1 / w.re)) ^ w.re :=
            Real.rpow_lt_rpow ht.le hdist hw
        _ = ε / (C + 1) := by
            rw [← Real.rpow_mul (div_nonneg hε.le (by linarith)), one_div_mul_cancel hw.ne',
              Real.rpow_one]
    calc t ^ w.re * ‖iteratedDeriv n (hlKernel z a) t‖
        ≤ t ^ w.re * (C * Real.exp (-a.re * t)) :=
          mul_le_mul_of_nonneg_left (hbound t ht.le) (Real.rpow_nonneg ht.le _)
      _ ≤ t ^ w.re * C := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hC hexp1)
            (Real.rpow_nonneg ht.le _)
      _ ≤ (ε / (C + 1)) * C := mul_le_mul_of_nonneg_right htr.le hC
      _ < (ε / (C + 1)) * (C + 1) :=
          mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by linarith))
      _ = ε := div_mul_cancel₀ ε (by linarith)
  have hF_cont : ContinuousWithinAt F (Set.Ici 0) 0 := by
    rw [continuousWithinAt_Ioi_iff_Ici.symm, ContinuousWithinAt, hF0]
    exact hF_lim0
  have hF_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt F (F' t) t := by
    intro t ht
    rw [mem_Ioi] at ht
    have hcpow : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ w) (w * (t : ℂ) ^ (w - 1)) t := by
      have hslit : ((t : ℝ) : ℂ) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by exact_mod_cast ht))
      have h := (differentiableAt_id.hasDerivAt.cpow_const (c := w) hslit).comp_ofReal
      rw [hasDerivAt_iff_tendsto_slope_zero] at h ⊢
      have ht_eq : ({ re := t, im := 0 } : ℂ) = (t : ℂ) := Complex.ext rfl rfl
      simpa [Complex.real_smul, mul_one, ht_eq] using h
    have hprod := hcpow.mul (hderiv_h t ht.le)
    refine hprod.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds ht.ne'] with u hu
    simp [F, hu]
  have hF'_int : IntegrableOn F' (Set.Ioi 0) := by
    have h1 := (integrableOn_cpow_mul_iteratedDeriv_hlKernel hz hz1 ha hw n).const_mul w
    have h2 : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (w + 1 - 1) *
        iteratedDeriv (n + 1) (hlKernel z a) t) (Set.Ioi 0) :=
      integrableOn_cpow_mul_iteratedDeriv_hlKernel hz hz1 ha (by simp; linarith) (n + 1)
    have hsum : IntegrableOn
        ((fun x : ℝ ↦ w * ((x : ℂ) ^ (w - 1) * iteratedDeriv n (hlKernel z a) x)) +
          fun t : ℝ ↦ (t : ℂ) ^ (w + 1 - 1) * iteratedDeriv (n + 1) (hlKernel z a) t)
        (Set.Ioi 0) := h1.add h2
    refine hsum.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [Pi.add_apply, F', add_sub_cancel_right, mul_assoc]
  have hF_top : Tendsto F atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hlim_rhs : Tendsto (fun t : ℝ ↦ C * (t ^ w.re * Real.exp (-a.re * t))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero w.re a.re ha).const_mul C
    refine squeeze_zero_norm' ?_ hlim_rhs
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [F, ite_eq_right ht.ne', norm_mul, norm_norm, Complex.norm_cpow_eq_rpow_re_of_pos ht,
      Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
    calc t ^ w.re * ‖iteratedDeriv n (hlKernel z a) t‖
        ≤ t ^ w.re * (C * Real.exp (-a.re * t)) :=
          mul_le_mul_of_nonneg_left (hbound t ht.le) (Real.rpow_nonneg ht.le _)
      _ = C * (t ^ w.re * Real.exp (-a.re * t)) := by ring
  have hibp := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hF_cont hF_deriv hF'_int hF_top
  rw [hF0, sub_self] at hibp
  have h1 := (integrableOn_cpow_mul_iteratedDeriv_hlKernel hz hz1 ha hw n).const_mul w
  have h2 : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (w + 1 - 1) *
      iteratedDeriv (n + 1) (hlKernel z a) t) (Set.Ioi 0) :=
    integrableOn_cpow_mul_iteratedDeriv_hlKernel hz hz1 ha (by simp; linarith) (n + 1)
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), F' t =
      (w * ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (w - 1) * iteratedDeriv n (hlKernel z a) t) +
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (w + 1 - 1) *
          iteratedDeriv (n + 1) (hlKernel z a) t := by
    have hcongr : ∫ t in Set.Ioi (0 : ℝ), F' t =
        ∫ t in Set.Ioi (0 : ℝ),
          (w * ((t : ℂ) ^ (w - 1) * iteratedDeriv n (hlKernel z a) t) +
            (t : ℂ) ^ (w + 1 - 1) * iteratedDeriv (n + 1) (hlKernel z a) t) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      simp only [F', add_sub_cancel_right, mul_assoc]
    rw [hcongr, MeasureTheory.integral_add h1 h2, MeasureTheory.integral_const_mul]
  rw [hsplit] at hibp
  have hint_eq : ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (w - 1) * iteratedDeriv n (hlKernel z a) t =
      -w⁻¹ * ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (w + 1 - 1) *
        iteratedDeriv (n + 1) (hlKernel z a) t := by
    have hmove : w * ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (w - 1) * iteratedDeriv n (hlKernel z a) t =
        -(∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (w + 1 - 1) *
          iteratedDeriv (n + 1) (hlKernel z a) t) :=
      eq_neg_of_add_eq_zero_left hibp
    calc ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (w - 1) * iteratedDeriv n (hlKernel z a) t
        = w⁻¹ * (w * ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (w - 1) *
            iteratedDeriv n (hlKernel z a) t) := by rw [inv_mul_cancel_left₀ hw0]
      _ = -w⁻¹ * ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (w + 1 - 1) *
            iteratedDeriv (n + 1) (hlKernel z a) t := by rw [hmove]; ring
  rw [hint_eq, Complex.Gamma_add_one w hw0, mul_inv]
  ring

private lemma laplaceMellin_iterated {z a s : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) (ha : 0 < a.re)
    {n : ℕ} (hn : 0 < (s + (n : ℂ)).re) (k : ℕ) :
    (-1 : ℂ) ^ n * (Complex.Gamma (s + (n : ℂ)))⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + (n : ℂ) - 1) * iteratedDeriv n (hlKernel z a) t =
      (-1 : ℂ) ^ (n + k) * (Complex.Gamma (s + ((n + k : ℕ) : ℂ)))⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + ((n + k : ℕ) : ℂ) - 1) *
          iteratedDeriv (n + k) (hlKernel z a) t := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hnk : 0 < (s + ((n + k : ℕ) : ℂ)).re := by
      simp only [add_re, natCast_re] at hn ⊢; push_cast; linarith
    have hstep := laplaceMellin_step hz hz1 ha hnk (n + k)
    calc (-1 : ℂ) ^ n * (Complex.Gamma (s + (n : ℂ)))⁻¹ *
          ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + (n : ℂ) - 1) * iteratedDeriv n (hlKernel z a) t
        = (-1 : ℂ) ^ (n + k) * ((Complex.Gamma (s + ((n + k : ℕ) : ℂ)))⁻¹ *
            ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + ((n + k : ℕ) : ℂ) - 1) *
              iteratedDeriv (n + k) (hlKernel z a) t) := by rw [ih]; ring
      _ = (-1 : ℂ) ^ (n + k) * (-(Complex.Gamma (s + ((n + k : ℕ) : ℂ) + 1))⁻¹ *
            ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((s + ((n + k : ℕ) : ℂ) + 1) - 1) *
              iteratedDeriv ((n + k) + 1) (hlKernel z a) t) := by rw [hstep]
      _ = (-1 : ℂ) ^ (n + (k + 1)) * (Complex.Gamma (s + ((n + (k + 1) : ℕ) : ℂ)))⁻¹ *
            ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + ((n + (k + 1) : ℕ) : ℂ) - 1) *
              iteratedDeriv (n + (k + 1)) (hlKernel z a) t := by
          rw [show n + (k + 1) = (n + k) + 1 by omega, pow_succ (-1 : ℂ) (n + k),
            show s + (((n + k) + 1 : ℕ) : ℂ) = s + ((n + k : ℕ) : ℂ) + 1 by push_cast; ring]
          ring

/-- For any $N \in \mathbb{N}$ with $\mathrm{Re}(s + N) > 0$, $\|z\| \le 1$, $z \ne 1$, and
$\mathrm{Re}(a) > 0$, `Complex.hurwitzLerchPhi z s a` equals the $N$-fold integrated-by-parts
Laplace–Mellin integral. -/
theorem hurwitzLerchPhi_eq_iteratedDeriv_integral {z s a : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1)
    (ha : 0 < a.re) {N : ℕ} (hN : 0 < (s + (N : ℂ)).re) :
    hurwitzLerchPhi z s a =
      (-1 : ℂ) ^ N * (Complex.Gamma (s + (N : ℂ)))⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + (N : ℂ) - 1) *
          iteratedDeriv N (fun u : ℝ ↦ Complex.exp (-a * (u : ℂ)) /
            (1 - z * Complex.exp (-(u : ℂ)))) t := by
  classical
  rw [hurwitzLerchPhi_def, ite_eq_left ⟨hz, hz1, ha⟩]
  set N₀ := Nat.floor (max 0 (1 - s.re)) + 1
  have hN₀ : 0 < (s + (N₀ : ℂ)).re := by
    have hle : max 0 (1 - s.re) < (N₀ : ℝ) := by
      simpa [N₀] using Nat.lt_floor_add_one (max 0 (1 - s.re))
    simp only [add_re, natCast_re]
    linarith [le_max_left (0 : ℝ) (1 - s.re), le_max_right (0 : ℝ) (1 - s.re)]
  change (-1 : ℂ) ^ N₀ * (Complex.Gamma (s + (N₀ : ℂ)))⁻¹ *
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + (N₀ : ℂ) - 1) *
        iteratedDeriv N₀ (hlKernel z a) t =
    (-1 : ℂ) ^ N * (Complex.Gamma (s + (N : ℂ)))⁻¹ *
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + (N : ℂ) - 1) *
        iteratedDeriv N (hlKernel z a) t
  rcases le_total N₀ N with hle | hle
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    rw [hk]
    exact laplaceMellin_iterated hz hz1 ha hN₀ k
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    rw [hk]
    exact (laplaceMellin_iterated hz hz1 ha hN k).symm

/-- Laplace–Mellin integral representation on the open right half-plane $\mathrm{Re}(s) > 0$:
for $\|z\| \le 1$, $z \ne 1$, $\mathrm{Re}(a) > 0$, and $\mathrm{Re}(s) > 0$,
$\Phi(z, s, a) = \Gamma(s)^{-1} \int_0^\infty t^{s - 1} \frac{e^{-a t}}{1 - z e^{-t}}\,dt$. -/
theorem hurwitzLerchPhi_eq_gamma_inv_mul_integral {z s a : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1)
    (ha : 0 < a.re) (hs : 0 < s.re) :
    hurwitzLerchPhi z s a =
      (Complex.Gamma s)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) *
          (Complex.exp (-a * (t : ℂ)) / (1 - z * Complex.exp (-(t : ℂ)))) := by
  have h := hurwitzLerchPhi_eq_iteratedDeriv_integral hz hz1 ha (N := 0) (by simpa using hs)
  simpa [iteratedDeriv_zero] using h

end IntegrabilityAndIBP

section AgreementAndHolomorphy

private lemma integral_cpow_mul_exp_neg_complex_Ioi {s w : ℂ} (hs : 0 < s.re) (hw : 0 < w.re) :
    ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-w * (t : ℂ)) =
      w ^ (-s) * Complex.Gamma s := by
  let U : Set ℂ := {ζ : ℂ | 0 < ζ.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have h_rhs : AnalyticOnNhd ℂ (fun ζ : ℂ ↦ ζ ^ (-s) * Complex.Gamma s) U := by
    refine DifferentiableOn.analyticOnNhd (fun ζ hζ ↦ ?_) hU_open
    have hslit : ζ ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hζ)
    exact ((differentiableAt_id.cpow_const hslit).mul_const _).differentiableWithinAt
  have h_lhs : AnalyticOnNhd ℂ
      (fun ζ : ℂ ↦ ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-ζ * (t : ℂ))) U := by
    refine DifferentiableOn.analyticOnNhd (fun ζ₀ hζ₀ ↦ ?_) hU_open
    let α : ℝ := ζ₀.re / 2
    have hα : 0 < α := half_pos hζ₀
    let V : Set ℂ := {ζ : ℂ | α < ζ.re}
    have hV_nhds : V ∈ 𝓝 ζ₀ :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (half_lt_self hζ₀)
    have hF_meas : ∀ᶠ ζ in 𝓝 ζ₀, AEStronglyMeasurable
        (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-ζ * (t : ℂ)))
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
      refine Eventually.of_forall fun ζ ↦ ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_)
        measurableSet_Ioi
      exact ((Complex.continuousAt_ofReal_cpow_const t (s - 1) (Or.inr (ne_of_gt ht))).mul
        (by fun_prop)).continuousWithinAt
    have hF_int : Integrable (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-ζ₀ * (t : ℂ)))
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
      refine ((integrableOn_rpow_mul_exp_neg_mul_Ioi hs hζ₀).const_mul 1).mono'
        (hF_meas.self_of_nhds) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
      rw [one_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re,
        Complex.norm_exp]
      simp
    let F' : ℂ → ℝ → ℂ := fun ζ t ↦ (t : ℂ) ^ (s - 1) * (-(t : ℂ) * Complex.exp (-ζ * (t : ℂ)))
    have hF'_meas : AEStronglyMeasurable (F' ζ₀) (volume.restrict (Set.Ioi (0 : ℝ))) := by
      refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
      exact ((Complex.continuousAt_ofReal_cpow_const t (s - 1) (Or.inr (ne_of_gt ht))).mul
        (by fun_prop)).continuousWithinAt
    have h_bound : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioi (0 : ℝ)), ∀ ζ ∈ V,
        ‖F' ζ t‖ ≤ t ^ ((s.re + 1) - 1) * Real.exp (-α * t) := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
      rw [mem_Ioi] at ht
      intro ζ hζ
      dsimp only [F']
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht,
        Complex.norm_real, Real.norm_of_nonneg ht.le, Complex.norm_exp,
        sub_re, one_re, add_sub_cancel_right]
      have hpow : t ^ (s.re - 1) * t = t ^ s.re := by
        calc t ^ (s.re - 1) * t = t ^ (s.re - 1) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = t ^ (s.re - 1 + 1) := (Real.rpow_add ht _ _).symm
          _ = t ^ s.re := by ring_nf
      have hre : (-ζ * (t : ℂ)).re ≤ -α * t := by
        have hζre : α < ζ.re := hζ
        simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
        nlinarith
      rw [← mul_assoc, hpow]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (Real.rpow_nonneg ht.le _)
    have h_diff : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioi (0 : ℝ)), ∀ ζ ∈ V,
        HasDerivAt (fun z : ℂ ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-z * (t : ℂ))) (F' ζ t) ζ := by
      filter_upwards with t ζ _
      have h1 : HasDerivAt (fun z : ℂ ↦ -z * (t : ℂ)) (-(t : ℂ)) ζ := by
        simpa using (differentiableAt_id.hasDerivAt.neg.mul_const (t : ℂ))
      refine (h1.cexp.const_mul ((t : ℂ) ^ (s - 1))).congr_deriv ?_
      dsimp only [F']
      ring
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hV_nhds hF_meas hF_int hF'_meas
      h_bound (integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith) hα)
      h_diff).2.differentiableAt.differentiableWithinAt
  have hfreq : ∃ᶠ ζ in 𝓝[≠] (1 : ℂ),
      (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-ζ * (t : ℂ))) =
        ζ ^ (-s) * Complex.Gamma s := by
    have htend : Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with r hr
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact_mod_cast (ne_of_gt hr)
    refine htend.frequently (Filter.Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : 0 < r := zero_lt_one.trans hr
    have h1 := Complex.integral_cpow_mul_exp_neg_mul_Ioi hs hr0
    have h1' : ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-(r : ℂ) * (t : ℂ)) =
        (1 / (r : ℂ)) ^ s * Complex.Gamma s := by
      convert h1 using 3
      ring
    rw [h1']
    congr 1
    have hr_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr0.ne'
    have hpow_ne : (r : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hr_ne)
    have hmul : (1 / (r : ℂ)) ^ s * (r : ℂ) ^ s = 1 := by
      rw [one_div, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul_cpow (inv_nonneg.mpr hr0.le) (r : ℂ) s,
        ← Complex.ofReal_mul, inv_mul_cancel₀ hr0.ne', Complex.ofReal_one, Complex.one_cpow]
    have hmul2 : (r : ℂ) ^ (-s) * (r : ℂ) ^ s = 1 := by
      rw [Complex.cpow_neg, inv_mul_cancel₀ hpow_ne]
    exact mul_right_cancel₀ hpow_ne (hmul.trans hmul2.symm)
  exact h_lhs.eqOn_of_preconnected_of_frequently_eq h_rhs hU_conn (by simp [U]) hfreq hw

private lemma laplaceMellin_eq_hurwitzLerchZeta {z s a : ℂ} (hz : ‖z‖ ≤ 1) (ha : 0 < a.re)
    (hs : 0 < s.re) (hsum : Summable (fun n : ℕ ↦ ‖z‖ ^ n / ((n : ℝ) + a.re) ^ s.re)) :
    (Complex.Gamma s)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) *
          (Complex.exp (-a * (t : ℂ)) / (1 - z * Complex.exp (-(t : ℂ)))) =
      hurwitzLerchZeta z s a := by
  have ha_ne : ∀ n : ℕ, (n : ℂ) + a ≠ 0 := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [add_re, natCast_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let F : ℕ → ℝ → ℂ := fun n t ↦
    (t : ℂ) ^ (s - 1) * (z ^ n * Complex.exp (-((n : ℂ) + a) * (t : ℂ)))
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Set.Ioi (0 : ℝ))) := fun n ↦ by
    have hna : 0 < ((n : ℂ) + a).re := by simp; linarith [Nat.cast_nonneg (α := ℝ) n]
    refine ((integrableOn_rpow_mul_exp_neg_mul_Ioi hs hna).const_mul (‖z‖ ^ n)).mono'
      (ContinuousOn.aestronglyMeasurable (fun t ht ↦
        ((Complex.continuousAt_ofReal_cpow_const t (s - 1) (Or.inr (ne_of_gt ht))).mul
          (by fun_prop)).continuousWithinAt) measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos ht,
      Complex.norm_exp, sub_re, one_re]
    have hre : (-((n : ℂ) + a) * (t : ℂ)).re = -((n : ℂ) + a).re * t := by
      simp [mul_re]
    rw [hre]; ring_nf; rfl
  have hF_norm_sum : Summable (fun n : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖) := by
    have hEq : (fun n : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖) =
        fun n : ℕ ↦ ‖z‖ ^ n * Real.Gamma s.re * (1 / ((n : ℝ) + a.re) ^ s.re) := by
      ext n
      have hcongr : ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖ =
          ∫ t in Set.Ioi (0 : ℝ),
            ‖z‖ ^ n * (t ^ (s.re - 1) * Real.exp (-(((n : ℝ) + a.re) * t))) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        dsimp only [F]
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos ht,
          Complex.norm_exp, sub_re, one_re]
        have hre : (-((n : ℂ) + a) * (t : ℂ)).re = -(((n : ℝ) + a.re) * t) := by
          simp [mul_re]; ring
        rw [hre]; ring
      have hna_pos : 0 < (n : ℝ) + a.re := by linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [hcongr, MeasureTheory.integral_const_mul,
        Real.integral_rpow_mul_exp_neg_mul_Ioi (a := s.re) (r := (n : ℝ) + a.re) hs hna_pos,
        Real.div_rpow zero_le_one hna_pos.le, Real.one_rpow]
      ring
    rw [hEq]
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm] using hsum.mul_left (Real.Gamma s.re)
  have htsum_int := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_norm_sum
  have hint_congr : ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) *
        (Complex.exp (-a * (t : ℂ)) / (1 - z * Complex.exp (-(t : ℂ)))) =
      ∫ t in Set.Ioi (0 : ℝ), ∑' n : ℕ, F n t := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [mem_Ioi] at ht
    have hze : ‖z * Complex.exp (-(t : ℂ))‖ < 1 := by
      rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
      exact (mul_le_of_le_one_left (Real.exp_pos _).le hz).trans_lt
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
    have hgeom : (1 - z * Complex.exp (-(t : ℂ)))⁻¹ = ∑' n : ℕ, (z * Complex.exp (-(t : ℂ))) ^ n :=
      (hasSum_geometric_of_norm_lt_one hze).tsum_eq.symm
    have hterm_eq : ∀ n : ℕ, F n t =
        (t : ℂ) ^ (s - 1) * Complex.exp (-a * (t : ℂ)) * (z * Complex.exp (-(t : ℂ))) ^ n := by
      intro n
      dsimp only [F]
      rw [mul_pow, ← exp_natCast_mul]
      have hexp : Complex.exp (-((n : ℂ) + a) * (t : ℂ)) =
          Complex.exp (-a * (t : ℂ)) * Complex.exp ((n : ℂ) * -(t : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [hexp]; ring
    simp_rw [hterm_eq, tsum_mul_left, div_eq_mul_inv, hgeom, mul_assoc]
  rw [hint_congr, ← htsum_int, hurwitzLerchZeta_of_forall_add_ne_zero z s ha_ne, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hna : 0 < ((n : ℂ) + a).re := by simp; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hterm_int : ∫ t in Set.Ioi (0 : ℝ), F n t =
      z ^ n * (((n : ℂ) + a) ^ (-s) * Complex.Gamma s) := by
    have hcongr : ∫ t in Set.Ioi (0 : ℝ), F n t =
        z ^ n * ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) *
          Complex.exp (-((n : ℂ) + a) * (t : ℂ)) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp only [F]; ring
    rw [hcongr, integral_cpow_mul_exp_neg_complex_Ioi hs hna]
  rw [hterm_int, Complex.cpow_neg, div_eq_mul_inv]
  have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs
  field_simp [hG]

/-- Entireness in the $s$-variable: for $\|z\| \le 1$, $z \ne 1$, and $\mathrm{Re}(a) > 0$,
$s \mapsto \Phi(z, s, a)$ is complex differentiable on all of $\mathbb{C}$. -/
theorem differentiable_hurwitzLerchPhi_snd {z a : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1)
    (ha : 0 < a.re) :
    Differentiable ℂ (fun s : ℂ ↦ hurwitzLerchPhi z s a) := by
  intro s₀
  obtain ⟨N, hN⟩ := exists_nat_gt (-s₀.re)
  have hs₀N : 0 < (s₀ + (N : ℂ)).re := by simp; linarith
  let U : Set ℂ := {s : ℂ | 0 < (s + (N : ℂ)).re}
  have hU_open : IsOpen U := isOpen_lt continuous_const
    (Complex.continuous_re.comp (continuous_id.add continuous_const))
  have hev : (fun s : ℂ ↦ (-1 : ℂ) ^ N * (Complex.Gamma (s + (N : ℂ)))⁻¹ *
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + (N : ℂ) - 1) *
        iteratedDeriv N (hlKernel z a) t) =ᶠ[𝓝 s₀]
      fun s : ℂ ↦ hurwitzLerchPhi z s a := by
    filter_upwards [hU_open.mem_nhds hs₀N] with s hs
    exact (hurwitzLerchPhi_eq_iteratedDeriv_integral hz hz1 ha hs).symm
  suffices hdiff : DifferentiableAt ℂ (fun s : ℂ ↦ (-1 : ℂ) ^ N * (Complex.Gamma (s + (N : ℂ)))⁻¹ *
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + (N : ℂ) - 1) *
        iteratedDeriv N (hlKernel z a) t) s₀ from hdiff.congr_of_eventuallyEq hev.symm
  have hGamma : DifferentiableAt ℂ (fun s : ℂ ↦ (Complex.Gamma (s + (N : ℂ)))⁻¹) s₀ := by
    have hnotneg : ∀ m : ℕ, s₀ + (N : ℂ) ≠ -(m : ℂ) := fun m hm ↦ by
      have hre := congrArg Complex.re hm; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
    exact ((Complex.differentiableAt_Gamma _ hnotneg).comp s₀
      (differentiableAt_id.add_const _)).inv (Complex.Gamma_ne_zero_of_re_pos hs₀N)
  refine (hGamma.const_mul ((-1 : ℂ) ^ N)).mul ?_
  obtain ⟨hderiv_h, C, _, hbound⟩ := iteratedDeriv_hlKernel_properties hz hz1 N
  let σ₁ : ℝ := (s₀ + (N : ℂ)).re / 2
  let σ₂ : ℝ := (s₀ + (N : ℂ)).re + 1
  have hσ₁ : 0 < σ₁ := half_pos hs₀N
  let V : Set ℂ := {s : ℂ | σ₁ < (s + (N : ℂ)).re ∧ (s + (N : ℂ)).re < σ₂}
  have hV_nhds : V ∈ 𝓝 s₀ := by
    refine IsOpen.mem_nhds ?_ ⟨half_lt_self hs₀N, by simp [σ₂]⟩
    exact (isOpen_lt continuous_const (Complex.continuous_re.comp
      (continuous_id.add continuous_const))).inter
      (isOpen_lt (Complex.continuous_re.comp (continuous_id.add continuous_const)) continuous_const)
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable
      (fun t : ℝ ↦ (t : ℂ) ^ (s + (N : ℂ) - 1) * iteratedDeriv N (hlKernel z a) t)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine Eventually.of_forall fun s ↦ ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_)
      measurableSet_Ioi
    exact ((Complex.continuousAt_ofReal_cpow_const t (s + (N : ℂ) - 1) (Or.inr (ne_of_gt ht))).mul
      (hderiv_h t (le_of_lt ht)).continuousAt).continuousWithinAt
  have hF_int : Integrable
      (fun t : ℝ ↦ (t : ℂ) ^ (s₀ + (N : ℂ) - 1) * iteratedDeriv N (hlKernel z a) t)
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    integrableOn_cpow_mul_iteratedDeriv_hlKernel hz hz1 ha hs₀N N
  let F' : ℂ → ℝ → ℂ := fun s t ↦
    (t : ℂ) ^ (s + (N : ℂ) - 1) * (Real.log t : ℂ) * iteratedDeriv N (hlKernel z a) t
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    exact (((Complex.continuousAt_ofReal_cpow_const t (s₀ + (N : ℂ) - 1)
      (Or.inr (ne_of_gt ht))).mul
      (Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log (ne_of_gt ht)))).mul
      (hderiv_h t (le_of_lt ht)).continuousAt).continuousWithinAt
  let dom : ℝ → ℝ := fun t ↦ C * ((2 / σ₁) * t ^ ((σ₁ / 2) - 1) * Real.exp (-a.re * t) +
    t ^ ((σ₁ + 1) - 1) * Real.exp (-a.re * t) +
    (2 / σ₁) * t ^ ((σ₂ - σ₁ / 2) - 1) * Real.exp (-a.re * t) +
    t ^ ((σ₂ + 1) - 1) * Real.exp (-a.re * t))
  have hdom_int : Integrable dom (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have i1 := (integrableOn_rpow_mul_exp_neg_mul_Ioi (half_pos hσ₁) ha).const_mul (2 / σ₁)
    have i2 := integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < σ₁ + 1) ha
    have hσ₂_sub : 0 < σ₂ - σ₁ / 2 := by dsimp [σ₁, σ₂]; linarith
    have i3 := (integrableOn_rpow_mul_exp_neg_mul_Ioi hσ₂_sub ha).const_mul (2 / σ₁)
    have i4 := integrableOn_rpow_mul_exp_neg_mul_Ioi (by dsimp [σ₂]; linarith : 0 < σ₂ + 1) ha
    simpa [dom, mul_assoc] using (((i1.add i2).add i3).add i4).const_mul C
  have h_bound : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioi (0 : ℝ)), ∀ s ∈ V, ‖F' s t‖ ≤ dom t := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    rw [mem_Ioi] at ht
    intro s hs
    dsimp only [F', dom]
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht,
      Complex.norm_real, Real.norm_eq_abs]
    have hpow_le : t ^ ((s + (N : ℂ) - 1).re) ≤ t ^ (σ₁ - 1) + t ^ (σ₂ - 1) := by
      rw [sub_re, one_re]
      by_cases ht1 : t ≤ 1
      · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith [hs.1]))
          (Real.rpow_nonneg ht.le _)
      · push Not at ht1
        exact le_add_of_nonneg_of_le (Real.rpow_nonneg ht.le _)
          (Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith [hs.2]))
    have hlog_le : |Real.log t| ≤ (2 / σ₁) * t ^ (-(σ₁ / 2)) + t := by
      by_cases ht1 : t ≤ 1
      · rw [abs_of_nonpos (Real.log_nonpos ht.le ht1), ← Real.log_inv]
        have h1 : (σ₁ / 2) * Real.log t⁻¹ ≤ t⁻¹ ^ (σ₁ / 2) := by
          rw [← Real.log_rpow (inv_pos.mpr ht)]
          exact (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (inv_pos.mpr ht) _)).trans
            (sub_le_self _ zero_le_one)
        rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le] at h1
        have h2 : Real.log t⁻¹ ≤ (2 / σ₁) * t ^ (-(σ₁ / 2)) := by
          calc Real.log t⁻¹ = (2 / σ₁) * ((σ₁ / 2) * Real.log t⁻¹) := by field_simp [hσ₁.ne']
            _ ≤ (2 / σ₁) * t ^ (-(σ₁ / 2)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        linarith [ht.le]
      · push Not at ht1
        rw [abs_of_pos (Real.log_pos ht1)]
        exact le_add_of_nonneg_of_le (by positivity)
          ((Real.log_le_sub_one_of_pos ht).trans (sub_le_self _ zero_le_one))
    have hmul_le : t ^ ((s + (N : ℂ) - 1).re) * |Real.log t| ≤
        (t ^ (σ₁ - 1) + t ^ (σ₂ - 1)) * ((2 / σ₁) * t ^ (-(σ₁ / 2)) + t) :=
      mul_le_mul hpow_le hlog_le (abs_nonneg _)
        (add_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg ht.le _))
    have hexpand : (t ^ (σ₁ - 1) + t ^ (σ₂ - 1)) * ((2 / σ₁) * t ^ (-(σ₁ / 2)) + t) =
        (2 / σ₁) * t ^ ((σ₁ / 2) - 1) + t ^ ((σ₁ + 1) - 1) +
        (2 / σ₁) * t ^ ((σ₂ - σ₁ / 2) - 1) + t ^ ((σ₂ + 1) - 1) := by
      have e1 : t ^ (σ₁ - 1) * t ^ (-(σ₁ / 2)) = t ^ ((σ₁ / 2) - 1) := by
        rw [← Real.rpow_add ht]; congr 1; ring
      have e2 : t ^ (σ₁ - 1) * t = t ^ ((σ₁ + 1) - 1) := by
        calc t ^ (σ₁ - 1) * t = t ^ (σ₁ - 1) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = t ^ ((σ₁ + 1) - 1) := by rw [← Real.rpow_add ht]; congr 1; ring
      have e3 : t ^ (σ₂ - 1) * t ^ (-(σ₁ / 2)) = t ^ ((σ₂ - σ₁ / 2) - 1) := by
        rw [← Real.rpow_add ht]; congr 1; ring
      have e4 : t ^ (σ₂ - 1) * t = t ^ ((σ₂ + 1) - 1) := by
        calc t ^ (σ₂ - 1) * t = t ^ (σ₂ - 1) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = t ^ ((σ₂ + 1) - 1) := by rw [← Real.rpow_add ht]; congr 1; ring
      calc (t ^ (σ₁ - 1) + t ^ (σ₂ - 1)) * ((2 / σ₁) * t ^ (-(σ₁ / 2)) + t)
          = (2 / σ₁) * (t ^ (σ₁ - 1) * t ^ (-(σ₁ / 2))) + t ^ (σ₁ - 1) * t +
              (2 / σ₁) * (t ^ (σ₂ - 1) * t ^ (-(σ₁ / 2))) + t ^ (σ₂ - 1) * t := by ring
        _ = _ := by rw [e1, e2, e3, e4]
    calc t ^ ((s + (N : ℂ) - 1).re) * |Real.log t| * ‖iteratedDeriv N (hlKernel z a) t‖
        ≤ ((t ^ (σ₁ - 1) + t ^ (σ₂ - 1)) * ((2 / σ₁) * t ^ (-(σ₁ / 2)) + t)) *
            (C * Real.exp (-a.re * t)) :=
          mul_le_mul hmul_le (hbound t ht.le) (norm_nonneg _)
            (mul_nonneg (add_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg ht.le _))
              (add_nonneg (by positivity) ht.le))
      _ = C * ((2 / σ₁) * t ^ ((σ₁ / 2) - 1) * Real.exp (-a.re * t) +
            t ^ ((σ₁ + 1) - 1) * Real.exp (-a.re * t) +
            (2 / σ₁) * t ^ ((σ₂ - σ₁ / 2) - 1) * Real.exp (-a.re * t) +
            t ^ ((σ₂ + 1) - 1) * Real.exp (-a.re * t)) := by rw [hexpand]; ring
  have h_diff : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioi (0 : ℝ)), ∀ s ∈ V,
      HasDerivAt (fun w : ℂ ↦ (t : ℂ) ^ (w + (N : ℂ) - 1) * iteratedDeriv N (hlKernel z a) t)
        (F' s t) s := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    rw [mem_Ioi] at ht
    intro s _
    have hlog : (t : ℂ).log = (Real.log t : ℂ) := (Complex.ofReal_log ht.le).symm
    have hcpow : HasDerivAt (fun w : ℂ ↦ (t : ℂ) ^ (w + (N : ℂ) - 1))
        ((t : ℂ) ^ (s + (N : ℂ) - 1) * (Real.log t : ℂ)) s := by
      have h1 : HasDerivAt (fun w : ℂ ↦ w + (N : ℂ) - 1) 1 s := by
        simpa using ((differentiableAt_id.add_const (N : ℂ)).sub_const 1).hasDerivAt
      simpa [hlog] using h1.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr ht.ne'))
    exact hcpow.mul_const (iteratedDeriv N (hlKernel z a) t)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hV_nhds hF_meas hF_int hF'_meas
    h_bound hdom_int h_diff).2.differentiableAt

private lemma differentiable_hurwitzLerchZeta_snd_of_norm_lt_one {z a : ℂ} (hz : ‖z‖ < 1)
    (ha : ∀ n : ℕ, (n : ℂ) + a ≠ 0) :
    Differentiable ℂ (fun s : ℂ ↦ hurwitzLerchZeta z s a) := by
  have heq : (fun s : ℂ ↦ hurwitzLerchZeta z s a) =
      fun s : ℂ ↦ ∑' n : ℕ, z ^ n / ((n : ℂ) + a) ^ s := by
    ext s; exact hurwitzLerchZeta_of_forall_add_ne_zero z s ha
  rw [heq]
  intro s₀
  let U : Set ℂ := Metric.ball s₀ 1
  suffices hU : DifferentiableOn ℂ (fun s : ℂ ↦ ∑' n : ℕ, z ^ n / ((n : ℂ) + a) ^ s) U from
    hU.differentiableAt (Metric.ball_mem_nhds s₀ zero_lt_one)
  let u : ℕ → ℝ := fun n ↦
    Real.exp (Real.pi * (|s₀.im| + 1)) * (‖z‖ ^ n *
      (‖(n : ℂ) + a‖ ^ (-(s₀.re - 1)) + ‖(n : ℂ) + a‖ ^ (-(s₀.re + 1))))
  have hu : Summable u := by
    have hsum_for : ∀ σ : ℝ, Summable (fun n : ℕ ↦ ‖z‖ ^ n * ‖(n : ℂ) + a‖ ^ (-σ)) := fun σ ↦ by
      have hbase := (summable_hurwitzLerchTerm_of_norm_lt_one hz (σ : ℂ) ha).norm
      refine hbase.congr fun n ↦ ?_
      rw [norm_div, norm_pow, Complex.norm_cpow_of_ne_zero (ha n), ofReal_re, ofReal_im]
      simp [Real.rpow_neg (norm_nonneg _), div_eq_mul_inv]
    simpa [u, mul_add] using
      ((hsum_for (s₀.re - 1)).add (hsum_for (s₀.re + 1))).mul_left
        (Real.exp (Real.pi * (|s₀.im| + 1)))
  refine Complex.differentiableOn_tsum_of_summable_norm hu (fun n ↦ ?_) Metric.isOpen_ball
    (fun n w hw ↦ ?_)
  · refine DifferentiableOn.div (differentiableOn_const _) (fun w _ ↦ ?_) (fun w _ ↦ ?_)
    · exact ((differentiableAt_id.const_cpow (Or.inl (ha n))).differentiableWithinAt)
    · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (ha n))
  · rw [Metric.mem_ball, Complex.dist_eq] at hw
    have hw_re_lo : s₀.re - 1 < w.re := by
      have h1 : |w.re - s₀.re| < 1 := by
        simpa [sub_re] using (Complex.abs_re_le_norm (w - s₀)).trans_lt hw
      linarith [(abs_lt.mp h1).1]
    have hw_re_hi : w.re < s₀.re + 1 := by
      have h1 : |w.re - s₀.re| < 1 := by
        simpa [sub_re] using (Complex.abs_re_le_norm (w - s₀)).trans_lt hw
      linarith [(abs_lt.mp h1).2]
    have hw_im : |w.im| ≤ |s₀.im| + 1 := by
      have h1 : |w.im - s₀.im| < 1 := by
        simpa [sub_im] using (Complex.abs_im_le_norm (w - s₀)).trans_lt hw
      calc |w.im| = |(w.im - s₀.im) + s₀.im| := by ring_nf
        _ ≤ |w.im - s₀.im| + |s₀.im| := abs_add_le _ _
        _ ≤ 1 + |s₀.im| := by linarith
        _ = |s₀.im| + 1 := add_comm _ _
    dsimp only [u]
    rw [norm_div, norm_pow, Complex.norm_cpow_of_ne_zero (ha n)]
    have harg : (Real.exp (Real.pi * (|s₀.im| + 1)))⁻¹ ≤
        Real.exp (Complex.arg ((n : ℂ) + a) * w.im) := by
      rw [← Real.exp_neg]
      refine Real.exp_le_exp.mpr ?_
      have h1 : |Complex.arg ((n : ℂ) + a) * w.im| ≤ Real.pi * (|s₀.im| + 1) := by
        rw [abs_mul]
        exact mul_le_mul (Complex.abs_arg_le_pi _) hw_im (abs_nonneg _) Real.pi_pos.le
      linarith [(abs_le.mp h1).1]
    have hrpow : ‖(n : ℂ) + a‖ ^ (-w.re) ≤
        ‖(n : ℂ) + a‖ ^ (-(s₀.re - 1)) + ‖(n : ℂ) + a‖ ^ (-(s₀.re + 1)) := by
      rcases le_or_gt 1 ‖(n : ℂ) + a‖ with hge | hlt
      · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_le hge (by linarith))
          (Real.rpow_nonneg (norm_nonneg _) _)
      · exact le_add_of_nonneg_of_le (Real.rpow_nonneg (norm_nonneg _) _)
          (Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr (ha n)) hlt.le (by linarith))
    rw [div_eq_mul_inv, inv_div]
    calc ‖z‖ ^ n * (Real.exp (Complex.arg ((n : ℂ) + a) * w.im) /
          ‖(n : ℂ) + a‖ ^ w.re)
        = ‖z‖ ^ n * ‖(n : ℂ) + a‖ ^ (-w.re) *
            Real.exp (Complex.arg ((n : ℂ) + a) * w.im) := by
          rw [div_eq_mul_inv, Real.rpow_neg (norm_nonneg _)]; ring
      _ ≤ ‖z‖ ^ n * (‖(n : ℂ) + a‖ ^ (-(s₀.re - 1)) + ‖(n : ℂ) + a‖ ^ (-(s₀.re + 1))) *
            Real.exp (Real.pi * (|s₀.im| + 1)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hrpow (pow_nonneg (norm_nonneg _) _)) ?_
            (Real.exp_pos _).le
            (mul_nonneg (pow_nonneg (norm_nonneg _) _)
              (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
                (Real.rpow_nonneg (norm_nonneg _) _)))
          refine Real.exp_le_exp.mpr ?_
          have h1 : |Complex.arg ((n : ℂ) + a) * w.im| ≤ Real.pi * (|s₀.im| + 1) := by
            rw [abs_mul]
            exact mul_le_mul (Complex.abs_arg_le_pi _) hw_im (abs_nonneg _) Real.pi_pos.le
          exact (abs_le.mp h1).2
      _ = _ := by ring

/-- Agreement with `hurwitzLerchZeta` on the open unit disk $\|z\| < 1$ for all $s \in \mathbb{C}$
and $a \notin \{0, -1, -2, \dots\}$. -/
theorem hurwitzLerchPhi_eq_hurwitzLerchZeta_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) (s : ℂ)
    {a : ℂ} (ha : ∀ n : ℕ, (n : ℂ) + a ≠ 0) :
    hurwitzLerchPhi z s a = hurwitzLerchZeta z s a := by
  classical
  have hz_le : ‖z‖ ≤ 1 := hz.le
  have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hz
  by_cases ha_re : 0 < a.re
  · have h_entire_phi : AnalyticOnNhd ℂ (fun w : ℂ ↦ hurwitzLerchPhi z w a) Set.univ :=
      (differentiable_hurwitzLerchPhi_snd hz_le hz1 ha_re).differentiableOn.analyticOnNhd
        isOpen_univ
    have h_entire_zeta : AnalyticOnNhd ℂ (fun w : ℂ ↦ hurwitzLerchZeta z w a) Set.univ :=
      (differentiable_hurwitzLerchZeta_snd_of_norm_lt_one hz ha).differentiableOn.analyticOnNhd
        isOpen_univ
    have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), hurwitzLerchPhi z w a = hurwitzLerchZeta z w a := by
      have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
      have hmem : {w : ℂ | 0 < w.re} ∈ 𝓝[≠] (1 : ℂ) :=
        nhdsWithin_le_nhds (hopen.mem_nhds (by simp))
      refine Filter.Eventually.frequently ?_
      filter_upwards [hmem] with w hw
      rw [hurwitzLerchPhi_eq_gamma_inv_mul_integral hz_le hz1 ha_re hw]
      have hsum : Summable (fun n : ℕ ↦ ‖z‖ ^ n / ((n : ℝ) + a.re) ^ w.re) := by
        have hbase := (summable_hurwitzLerchTerm_of_norm_lt_one hz (w.re : ℂ)
          (fun n (h : (n : ℂ) + (a.re : ℂ) = 0) ↦ by
            have hre := congrArg Complex.re h; simp at hre
            linarith [Nat.cast_nonneg (α := ℝ) n])).norm
        refine hbase.congr fun n ↦ ?_
        have hnonneg : 0 ≤ (n : ℝ) + a.re := by linarith [Nat.cast_nonneg (α := ℝ) n]
        rw [norm_div, norm_pow, Complex.norm_cpow_of_ne_zero
          (fun (h : (n : ℂ) + (a.re : ℂ) = 0) ↦ by
            have hre := congrArg Complex.re h; simp at hre; linarith),
          show (n : ℂ) + (a.re : ℂ) = (((n : ℝ) + a.re : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg hnonneg, Complex.arg_ofReal_of_nonneg hnonneg]
        simp
      exact laplaceMellin_eq_hurwitzLerchZeta hz_le ha_re hw hsum
    exact h_entire_phi.eqOn_of_preconnected_of_frequently_eq h_entire_zeta
      isPreconnected_univ (Set.mem_univ 1) hfreq (Set.mem_univ s)
  · rw [hurwitzLerchPhi_def, ite_eq_right (by tauto), ite_eq_left (Or.inl hz)]

/-- Agreement with `hurwitzLerchZeta` on the closed unit disk $\|z\| \le 1$ in the convergence
half-plane $\mathrm{Re}(s) > 1$. -/
theorem hurwitzLerchPhi_eq_hurwitzLerchZeta_of_one_lt_re {z : ℂ} (hz : ‖z‖ ≤ 1) {s : ℂ}
    (hs : 1 < s.re) (a : ℂ) :
    hurwitzLerchPhi z s a = hurwitzLerchZeta z s a := by
  classical
  by_cases hcond : z ≠ 1 ∧ 0 < a.re
  · rw [hurwitzLerchPhi_eq_gamma_inv_mul_integral hz hcond.1 hcond.2 (zero_lt_one.trans hs)]
    have hsum : Summable (fun n : ℕ ↦ ‖z‖ ^ n / ((n : ℝ) + a.re) ^ s.re) := by
      have hbase := (summable_hurwitzLerchTerm_of_norm_le_one_of_one_lt_re hz hs
        (fun n (h : (n : ℂ) + (a.re : ℂ) = 0) ↦ by
          have hre := congrArg Complex.re h; simp at hre
          linarith [Nat.cast_nonneg (α := ℝ) n])).norm
      refine hbase.congr fun n ↦ ?_
      have hnonneg : 0 ≤ (n : ℝ) + a.re := by linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [norm_div, norm_pow, Complex.norm_cpow_of_ne_zero
        (fun (h : (n : ℂ) + (a.re : ℂ) = 0) ↦ by
          have hre := congrArg Complex.re h; simp at hre; linarith),
        show (n : ℂ) + (a.re : ℂ) = (((n : ℝ) + a.re : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg hnonneg, Complex.arg_ofReal_of_nonneg hnonneg]
      simp
    exact laplaceMellin_eq_hurwitzLerchZeta hz hcond.2 (zero_lt_one.trans hs) hsum
  · rw [hurwitzLerchPhi_def, ite_eq_right (by tauto), ite_eq_left (Or.inr ⟨hz, hs⟩)]

/-- Evaluation at $s = 0$: for $\|z\| \le 1$, $z \ne 1$, and $\mathrm{Re}(a) > 0$,
$\Phi(z, 0, a) = 1 / (1 - z)$. -/
theorem hurwitzLerchPhi_zero_right {z a : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) (ha : 0 < a.re) :
    hurwitzLerchPhi z 0 a = 1 / (1 - z) := by
  rw [hurwitzLerchPhi_eq_iteratedDeriv_integral hz hz1 ha (N := 1) (by simp)]
  obtain ⟨hderiv_h, C, hC, hbound⟩ := iteratedDeriv_hlKernel_properties hz hz1 0
  have htop : Tendsto (hlKernel z a) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hlim_rhs : Tendsto (fun t : ℝ ↦ C * Real.exp (-a.re * t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop ha)).const_mul C
    refine squeeze_zero_norm' ?_ hlim_rhs
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simpa [iteratedDeriv_zero] using hbound t ht
  have hibp := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
    (hderiv_h 0 le_rfl).continuousAt.continuousWithinAt
    (fun t ht ↦ by
      have hd := hderiv_h t (le_of_lt ht)
      rw [iteratedDeriv_zero, iteratedDeriv_one] at hd
      exact hd)
    (by simpa [iteratedDeriv_one] using
      integrableOn_cpow_mul_iteratedDeriv_hlKernel hz hz1 ha (w := 1) (by simp) 1)
    htop
  have h0 : hlKernel z a 0 = 1 / (1 - z) := by simp [hlKernel]
  have hint : ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((1 : ℂ) - 1) *
      iteratedDeriv 1 (fun u : ℝ ↦ Complex.exp (-a * (u : ℂ)) /
        (1 - z * Complex.exp (-(u : ℂ)))) t = -(1 / (1 - z)) := by
    have hcongr : ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((1 : ℂ) - 1) *
        iteratedDeriv 1 (fun u : ℝ ↦ Complex.exp (-a * (u : ℂ)) /
          (1 - z * Complex.exp (-(u : ℂ)))) t =
        ∫ t in Set.Ioi (0 : ℝ), deriv (hlKernel z a) t := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [sub_self, cpow_zero, one_mul, iteratedDeriv_one]
      rfl
    rw [hcongr, hibp, iteratedDeriv_zero, h0, zero_sub]
  simp only [pow_one, zero_add, Complex.Gamma_one, inv_one, mul_one, Nat.cast_one]
  rw [hint]
  ring

end AgreementAndHolomorphy

section SpecializationsAndWitnesses

private lemma one_sub_mul_exp_neg_mem_slitPlane {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    1 - z * Complex.exp (-(t : ℂ)) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases eq_or_lt_of_le ht with rfl | ht0
  · simp only [ofReal_zero, neg_zero, Complex.exp_zero, mul_one, sub_re, one_re, sub_im, one_im,
      zero_sub, neg_ne_zero]
    by_cases him : z.im = 0
    · left
      have hre : z.re ≠ 1 := fun h ↦ hz1 (Complex.ext h him)
      have hle : z.re ≤ 1 := (Complex.re_le_norm z).trans hz
      have hlt : z.re < 1 := lt_of_le_of_ne hle hre
      linarith
    · exact Or.inr him
  · left
    have hnorm : ‖z * Complex.exp (-(t : ℂ))‖ < 1 := by
      rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
      exact (mul_le_of_le_one_left (Real.exp_pos _).le hz).trans_lt
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht0))
    simp only [sub_re, one_re]
    linarith [Complex.re_le_norm (z * Complex.exp (-(t : ℂ)))]

/-- Logarithmic evaluation at $s = 1, a = 1$: for $\|z\| \le 1$ and $z \ne 1$,
$z\,\Phi(z, 1, 1) = -\log(1 - z)$. -/
theorem mul_hurwitzLerchPhi_one_one_eq_neg_log {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) :
    z * hurwitzLerchPhi z 1 1 = -Complex.log (1 - z) := by
  rw [hurwitzLerchPhi_eq_gamma_inv_mul_integral hz hz1 (by simp) (by simp), Complex.Gamma_one,
    inv_one, one_mul, ← MeasureTheory.integral_const_mul]
  let F : ℝ → ℂ := fun t ↦ Complex.log (1 - z * Complex.exp (-(t : ℂ)))
  have hF_cont : ContinuousWithinAt F (Set.Ici 0) 0 := by
    have h1 : ContinuousAt (fun t : ℝ ↦ 1 - z * Complex.exp (-(t : ℂ))) 0 := by fun_prop
    have hlog : ContinuousAt Complex.log (1 - z * Complex.exp (-((0 : ℝ) : ℂ))) :=
      (Complex.differentiableAt_log (one_sub_mul_exp_neg_mem_slitPlane hz hz1 le_rfl)).continuousAt
    exact (hlog.comp (x := (0 : ℝ)) h1).continuousWithinAt
  have hF_deriv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt F (z * ((t : ℂ) ^ ((1 : ℂ) - 1) *
        (Complex.exp (-1 * (t : ℂ)) / (1 - z * Complex.exp (-(t : ℂ)))))) t := by
    intro t ht
    have hofR : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp (-(u : ℂ))) (-Complex.exp (-(t : ℂ))) t := by
      have h1 := hofR.neg.cexp
      refine h1.congr_deriv ?_; simp
    have hden : HasDerivAt (fun u : ℝ ↦ 1 - z * Complex.exp (-(u : ℂ)))
        (z * Complex.exp (-(t : ℂ))) t := by
      have h1 := (hasDerivAt_const t (1 : ℂ)).sub (hexp.const_mul z)
      refine h1.congr_deriv ?_; ring
    refine (hden.clog_real (one_sub_mul_exp_neg_mem_slitPlane hz hz1 (le_of_lt ht))).congr_deriv ?_
    simp [mul_div_assoc]
  have hF'_int : IntegrableOn (fun t : ℝ ↦ z * ((t : ℂ) ^ ((1 : ℂ) - 1) *
      (Complex.exp (-1 * (t : ℂ)) / (1 - z * Complex.exp (-(t : ℂ)))))) (Set.Ioi 0) := by
    have h1 : IntegrableOn (fun t : ℝ ↦ z * ((t : ℂ) ^ ((1 : ℂ) - 1) *
        iteratedDeriv 0 (hlKernel z 1) t)) (Set.Ioi 0) :=
      (integrableOn_cpow_mul_iteratedDeriv_hlKernel hz hz1
        (a := 1) (w := 1) (by simp) (by simp) 0).const_mul z
    simpa [iteratedDeriv_zero, hlKernel] using h1
  have hF_top : Tendsto F atTop (𝓝 0) := by
    have hlim : Tendsto (fun t : ℝ ↦ 1 - z * Complex.exp (-(t : ℂ))) atTop (𝓝 1) := by
      have hexp : Tendsto (fun t : ℝ ↦ Complex.exp (-(t : ℂ))) atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        simpa [← Complex.ofReal_neg, Complex.norm_exp_ofReal] using
          Real.tendsto_exp_neg_atTop_nhds_zero
      simpa using tendsto_const_nhds.sub (hexp.const_mul z)
    have hlog1 : Complex.log (1 : ℂ) = 0 := Complex.log_one
    rw [← hlog1]
    have hlogc : ContinuousAt Complex.log (1 : ℂ) :=
      (Complex.differentiableAt_log (by simp [Complex.mem_slitPlane_iff])).continuousAt
    exact hlogc.tendsto.comp hlim
  have hibp := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hF_cont hF_deriv hF'_int hF_top
  rw [hibp]
  simp [F]

/-- Logarithmic evaluation at $s = 1, a = 1$: for $\|z\| \le 1$ with $z \ne 0$ and $z \ne 1$,
$\Phi(z, 1, 1) = -\log(1 - z) / z$. -/
theorem hurwitzLerchPhi_one_eq_log {z : ℂ} (hz : ‖z‖ ≤ 1) (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    hurwitzLerchPhi z 1 1 = -Complex.log (1 - z) / z := by
  rw [eq_div_iff hz0, mul_comm, mul_hurwitzLerchPhi_one_one_eq_neg_log hz hz1]

private lemma one_add_div_one_sub_mem_slitPlane {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) (hζ1 : ζ ≠ 1)
    (hζm1 : ζ ≠ -1) :
    (1 + ζ) / (1 - ζ) ∈ Complex.slitPlane := by
  have hden : 1 - ζ ≠ 0 := sub_ne_zero.mpr (Ne.symm hζ1)
  have hre_nonneg : 0 ≤ ((1 + ζ) / (1 - ζ)).re := by
    rw [div_re, ← add_div]
    have hnum : 0 ≤ (1 + ζ).re * (1 - ζ).re + (1 + ζ).im * (1 - ζ).im := by
      simp only [add_re, one_re, sub_re, add_im, one_im, sub_im, zero_add, zero_sub]
      have h1 : Complex.normSq ζ ≤ 1 := by
        rw [Complex.normSq_eq_norm_sq]
        exact pow_le_one₀ (norm_nonneg ζ) hζ
      have hsq : ζ.re ^ 2 + ζ.im ^ 2 ≤ 1 := by
        simpa [Complex.normSq_apply, sq] using h1
      nlinarith
    exact div_nonneg hnum (Complex.normSq_nonneg _)
  rw [Complex.mem_slitPlane_iff]
  rcases eq_or_lt_of_le hre_nonneg with hre0 | hre_pos
  · right
    intro him0
    have hzero : (1 + ζ) / (1 - ζ) = 0 := Complex.ext hre0.symm him0
    have h1 : 1 + ζ = 0 := (div_eq_zero_iff.mp hzero).resolve_right hden
    exact hζm1 (eq_neg_of_add_eq_zero_right h1)
  · exact Or.inl hre_pos

/-- Half-parameter trigonometric/hyperbolic arctangent identity: for $0 < \mathrm{Re}(m) < 1$ and
$\mathrm{Im}(m) \ge 0$,
$e^{i \pi m}\,\Phi(e^{2 \pi i m}, 1, \tfrac{1}{2}) =
\log\!\left(\frac{1 + e^{i \pi m}}{1 - e^{i \pi m}}\right)$. -/
theorem exp_mul_hurwitzLerchPhi_one_half {m : ℂ} (hm0 : 0 < m.re) (hm1 : m.re < 1)
    (hmim : 0 ≤ m.im) :
    Complex.exp (Complex.I * Real.pi * m) *
        hurwitzLerchPhi (Complex.exp (2 * Real.pi * Complex.I * m)) 1 (1 / 2) =
      Complex.log ((1 + Complex.exp (Complex.I * Real.pi * m)) /
        (1 - Complex.exp (Complex.I * Real.pi * m))) := by
  let w : ℂ := Complex.exp (Complex.I * Real.pi * m)
  have hw2 : w ^ 2 = Complex.exp (2 * Real.pi * Complex.I * m) := by
    dsimp only [w]
    rw [sq, ← Complex.exp_add]; congr 1; ring
  have hw_norm : ‖w‖ ≤ 1 := by
    dsimp only [w]
    rw [Complex.norm_exp]
    exact Real.exp_le_one_iff.mpr (by simp [mul_re]; nlinarith [Real.pi_pos])
  have hw_ne_one : w ≠ 1 := by
    intro h
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
    have him := congrArg Complex.im hk
    simp only [mul_im, mul_re, I_re, zero_mul, ofReal_re, I_im, one_mul, ofReal_im, mul_zero,
      sub_self, zero_add, add_zero, intCast_im, intCast_re, re_ofNat, im_ofNat, sub_zero,
      mul_one] at him
    have hdiv : m.re = 2 * (k : ℝ) := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      calc m.re = (Real.pi * m.re) / Real.pi := by field_simp [hpi]
        _ = ((k : ℝ) * (2 * Real.pi)) / Real.pi := by rw [him]
        _ = 2 * (k : ℝ) := by field_simp [hpi]
    rcases le_or_gt k 0 with hk0 | hk1
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
      linarith
    · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      linarith
  have hw_ne_neg_one : w ≠ -1 := by
    intro h
    have hsq : w ^ 2 = 1 := by rw [h]; ring
    rw [hw2] at hsq
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hsq
    have him := congrArg Complex.im hk
    simp only [mul_im, mul_re, re_ofNat, ofReal_re, mul_zero, im_ofNat, ofReal_im, sub_self,
      I_re, I_im, mul_one, add_zero, zero_add, zero_mul, intCast_im, intCast_re, sub_zero] at him
    have hdiv : m.re = (k : ℝ) := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      calc m.re = (2 * Real.pi * m.re) / (2 * Real.pi) := by field_simp [hpi]
        _ = ((k : ℝ) * (2 * Real.pi)) / (2 * Real.pi) := by rw [him]
        _ = (k : ℝ) := by field_simp [hpi]
    rcases le_or_gt k 0 with hk0 | hk1
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
      linarith
    · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      linarith
  have hz_norm : ‖Complex.exp (2 * Real.pi * Complex.I * m)‖ ≤ 1 := by
    rw [← hw2, norm_pow]; exact pow_le_one₀ (norm_nonneg w) hw_norm
  have hz_ne_one : Complex.exp (2 * Real.pi * Complex.I * m) ≠ 1 := by
    rw [← hw2]; intro h
    rcases sq_eq_one_iff.mp h with h1 | h2
    · exact hw_ne_one h1
    · exact hw_ne_neg_one h2
  rw [hurwitzLerchPhi_eq_gamma_inv_mul_integral hz_norm hz_ne_one (by simp) (by simp),
    Complex.Gamma_one, inv_one, one_mul, ← MeasureTheory.integral_const_mul]
  let F : ℝ → ℂ := fun t ↦
    -Complex.log ((1 + w * Complex.exp (-(1 / 2 : ℂ) * (t : ℂ))) /
      (1 - w * Complex.exp (-(1 / 2 : ℂ) * (t : ℂ))))
  have hnorm_half_lt : ∀ t : ℝ, 0 < t →
      ‖w * Complex.exp (-(1 / 2 : ℂ) * (t : ℂ))‖ < 1 := by
    intro t ht
    rw [norm_mul, Complex.norm_exp (-(1 / 2 : ℂ) * (t : ℂ))]
    have hre : (-(1 / 2 : ℂ) * (t : ℂ)).re = -(t / 2) := by
      simp [neg_mul]; ring
    rw [hre]
    exact (mul_le_of_le_one_left (Real.exp_pos _).le hw_norm).trans_lt
      (Real.exp_lt_one_iff.mpr (by linarith))
  have hslit : ∀ t : ℝ, 0 ≤ t →
      (1 + w * Complex.exp (-(1 / 2 : ℂ) * (t : ℂ))) /
        (1 - w * Complex.exp (-(1 / 2 : ℂ) * (t : ℂ))) ∈ Complex.slitPlane := by
    intro t ht
    let ζ : ℂ := w * Complex.exp (-(1 / 2 : ℂ) * (t : ℂ))
    change (1 + ζ) / (1 - ζ) ∈ Complex.slitPlane
    rcases eq_or_lt_of_le ht with rfl | ht0
    · have hζ0 : ζ = w := by simp [ζ]
      rw [hζ0]
      exact one_add_div_one_sub_mem_slitPlane hw_norm hw_ne_one hw_ne_neg_one
    · have hζ_lt : ‖ζ‖ < 1 := hnorm_half_lt t ht0
      exact one_add_div_one_sub_mem_slitPlane hζ_lt.le
        (fun h ↦ by simp [h] at hζ_lt) (fun h ↦ by simp [h] at hζ_lt)
  have hF_cont : ContinuousWithinAt F (Set.Ici 0) 0 := by
    have h1 : ContinuousAt (fun t : ℝ ↦
        (1 + w * Complex.exp (-(1 / 2 : ℂ) * (t : ℂ))) /
          (1 - w * Complex.exp (-(1 / 2 : ℂ) * (t : ℂ)))) 0 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      have h0 : 1 - w * Complex.exp (-(1 / 2 : ℂ) * ((0 : ℝ) : ℂ)) = 1 - w := by simp
      rw [h0]
      exact sub_ne_zero.mpr (Ne.symm hw_ne_one)
    have hlog : ContinuousAt Complex.log
        ((1 + w * Complex.exp (-(1 / 2 : ℂ) * ((0 : ℝ) : ℂ))) /
          (1 - w * Complex.exp (-(1 / 2 : ℂ) * ((0 : ℝ) : ℂ)))) :=
      (Complex.differentiableAt_log (hslit 0 le_rfl)).continuousAt
    exact (hlog.comp (x := (0 : ℝ)) h1).neg.continuousWithinAt
  have hF_deriv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt F (w * ((t : ℂ) ^ ((1 : ℂ) - 1) *
        (Complex.exp (-(1 / 2 : ℂ) * (t : ℂ)) /
          (1 - Complex.exp (2 * Real.pi * Complex.I * m) * Complex.exp (-(t : ℂ)))))) t := by
    intro t ht
    rw [mem_Ioi] at ht
    let e : ℝ → ℂ := fun u ↦ w * Complex.exp (-(1 / 2 : ℂ) * (u : ℂ))
    have hofR : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    have he : HasDerivAt e (-(1 / 2 : ℂ) * e t) t := by
      have h1 := (hofR.const_mul (-(1 / 2 : ℂ))).cexp.const_mul w
      refine h1.congr_deriv ?_
      dsimp only [e]; ring
    have h1sub : 1 - e t ≠ 0 := by
      intro h
      have hnorm := hnorm_half_lt t ht
      rw [show w * Complex.exp (-(1 / 2 : ℂ) * (t : ℂ)) = e t from rfl,
        (sub_eq_zero.mp h).symm, norm_one] at hnorm
      exact lt_irrefl 1 hnorm
    have h1add : 1 + e t ≠ 0 := by
      intro h
      have hnorm := hnorm_half_lt t ht
      rw [show w * Complex.exp (-(1 / 2 : ℂ) * (t : ℂ)) = e t from rfl,
        eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at hnorm
      exact lt_irrefl 1 hnorm
    have hquot : HasDerivAt (fun u : ℝ ↦ (1 + e u) / (1 - e u))
        ((-(1 / 2 : ℂ) * e t * (1 - e t) - (1 + e t) * -(-(1 / 2 : ℂ) * e t)) /
          (1 - e t) ^ 2) t := by
      have h1 := ((hasDerivAt_const t (1 : ℂ)).add he).div
        ((hasDerivAt_const t (1 : ℂ)).sub he) h1sub
      refine h1.congr_deriv ?_; simp
    have hlog := (hquot.clog_real (hslit t ht.le)).neg
    refine hlog.congr_deriv ?_
    simp only [sub_self, cpow_zero, one_mul]
    rw [← hw2]
    have hsq_exp : w ^ 2 * Complex.exp (-(t : ℂ)) = e t ^ 2 := by
      dsimp only [e]
      rw [mul_pow, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]
      congr 2; push_cast; ring
    rw [hsq_exp]
    have hsq_fac : 1 - e t ^ 2 = (1 - e t) * (1 + e t) := by ring
    rw [hsq_fac]
    field_simp [h1sub, h1add]
    dsimp only [e]; ring
  have hF'_int : IntegrableOn (fun t : ℝ ↦ w * ((t : ℂ) ^ ((1 : ℂ) - 1) *
      (Complex.exp (-(1 / 2 : ℂ) * (t : ℂ)) /
        (1 - Complex.exp (2 * Real.pi * Complex.I * m) * Complex.exp (-(t : ℂ))))))
      (Set.Ioi 0) := by
    have h1 : IntegrableOn (fun t : ℝ ↦ w * ((t : ℂ) ^ ((1 : ℂ) - 1) *
        iteratedDeriv 0 (hlKernel (Complex.exp (2 * Real.pi * Complex.I * m)) (1 / 2)) t))
        (Set.Ioi 0) :=
      (integrableOn_cpow_mul_iteratedDeriv_hlKernel hz_norm hz_ne_one (a := 1 / 2) (w := 1)
        (by simp) (by simp) 0).const_mul w
    simpa [iteratedDeriv_zero, hlKernel] using h1
  have hF_top : Tendsto F atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ ↦ Complex.exp (-(1 / 2 : ℂ) * (t : ℂ))) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have hnorm_eq : (fun t : ℝ ↦ ‖Complex.exp (-(1 / 2 : ℂ) * (t : ℂ))‖) =
          fun t : ℝ ↦ Real.exp (-((1 / 2 : ℝ) * t)) := by
        ext t; rw [Complex.norm_exp]; simp [neg_mul]
      rw [hnorm_eq]
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    have hnum : Tendsto (fun t : ℝ ↦ 1 + w * Complex.exp (-(1 / 2 : ℂ) * (t : ℂ))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hexp.const_mul w)
    have hden : Tendsto (fun t : ℝ ↦ 1 - w * Complex.exp (-(1 / 2 : ℂ) * (t : ℂ))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (hexp.const_mul w)
    have hquot : Tendsto (fun t : ℝ ↦
        (1 + w * Complex.exp (-(1 / 2 : ℂ) * (t : ℂ))) /
          (1 - w * Complex.exp (-(1 / 2 : ℂ) * (t : ℂ)))) atTop (𝓝 1) := by
      convert hnum.div hden one_ne_zero using 1
      simp
    have hlog1 : -Complex.log (1 : ℂ) = 0 := by simp
    rw [← hlog1]
    have hlogc : ContinuousAt Complex.log (1 : ℂ) :=
      (Complex.differentiableAt_log (by simp [Complex.mem_slitPlane_iff])).continuousAt
    exact hlogc.neg.tendsto.comp hquot
  have hibp := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hF_cont hF_deriv hF'_int hF_top
  rw [hibp]
  simp [F, w]

/-- Hurwitz zeta difference identity at $z = -1$: for $a \in (0, 1]$ and $s \ne 1$,
$\Phi(-1, s, a) = 2^{-s}\bigl(\zeta_H(s, a/2) - \zeta_H(s, (a + 1)/2)\bigr)$. -/
theorem hurwitzLerchPhi_neg_one_eq_two_cpow_mul_sub {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    {s : ℂ} (hs : s ≠ 1) :
    hurwitzLerchPhi (-1) s (a : ℂ) =
      (2 : ℂ) ^ (-s) *
        (HurwitzZeta.hurwitzZeta ((a / 2 : ℝ) : UnitAddCircle) s -
          HurwitzZeta.hurwitzZeta (((a + 1) / 2 : ℝ) : UnitAddCircle) s) := by
  let U : Set ℂ := {(1 : ℂ)}ᶜ
  have hU_open : IsOpen U := isOpen_compl_singleton
  have hU_conn : IsPreconnected U := by
    have hrank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat
    exact (isConnected_compl_singleton_of_one_lt_rank hrank 1).isPreconnected
  have h_lhs : AnalyticOnNhd ℂ (fun w : ℂ ↦ hurwitzLerchPhi (-1) w (a : ℂ)) U :=
    ((differentiable_hurwitzLerchPhi_snd (z := (-1 : ℂ)) (a := (a : ℂ))
      (by simp) (by norm_num) (by simpa using ha0)).differentiableOn.analyticOnNhd
      isOpen_univ).mono (Set.subset_univ _)
  have h_rhs : AnalyticOnNhd ℂ (fun w : ℂ ↦ (2 : ℂ) ^ (-w) *
      (HurwitzZeta.hurwitzZeta ((a / 2 : ℝ) : UnitAddCircle) w -
        HurwitzZeta.hurwitzZeta (((a + 1) / 2 : ℝ) : UnitAddCircle) w)) U := by
    refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) hU_open
    have h2 : DifferentiableAt ℂ (fun ζ : ℂ ↦ (2 : ℂ) ^ (-ζ)) w :=
      (differentiableAt_id.neg.const_cpow (Or.inl two_ne_zero))
    exact (h2.mul ((HurwitzZeta.differentiableAt_hurwitzZeta _ hw).sub
      (HurwitzZeta.differentiableAt_hurwitzZeta _ hw))).differentiableWithinAt
  have hfreq : ∃ᶠ w in 𝓝[≠] (2 : ℂ), hurwitzLerchPhi (-1) w (a : ℂ) =
      (2 : ℂ) ^ (-w) *
        (HurwitzZeta.hurwitzZeta ((a / 2 : ℝ) : UnitAddCircle) w -
          HurwitzZeta.hurwitzZeta (((a + 1) / 2 : ℝ) : UnitAddCircle) w) := by
    have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : {w : ℂ | 1 < w.re} ∈ 𝓝[≠] (2 : ℂ) :=
      nhdsWithin_le_nhds (hopen.mem_nhds (by simp))
    refine Filter.Eventually.frequently ?_
    filter_upwards [hmem] with w hw
    have ha_ne : ∀ n : ℕ, (n : ℂ) + (a : ℂ) ≠ 0 := fun n h ↦ by
      have hre := congrArg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [hurwitzLerchPhi_eq_hurwitzLerchZeta_of_one_lt_re (by simp) hw (a : ℂ),
      hurwitzLerchZeta_of_forall_add_ne_zero _ _ ha_ne]
    have hsum_all := summable_hurwitzLerchTerm_of_norm_le_one_of_one_lt_re
      (z := (-1 : ℂ)) (by simp) hw ha_ne
    have h1 : HasSum (fun k : ℕ ↦ 1 / ((k + a / 2 : ℝ) : ℂ) ^ w)
        (HurwitzZeta.hurwitzZeta ((a / 2 : ℝ) : UnitAddCircle) w) :=
      hasSum_hurwitzZeta_Ioc_of_one_lt_re ⟨half_pos ha0, by linarith⟩ hw
    have h2 : HasSum (fun k : ℕ ↦ 1 / ((k + (a + 1) / 2 : ℝ) : ℂ) ^ w)
        (HurwitzZeta.hurwitzZeta (((a + 1) / 2 : ℝ) : UnitAddCircle) w) :=
      hasSum_hurwitzZeta_Ioc_of_one_lt_re ⟨by linarith, by linarith⟩ hw
    have h_even : HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ (2 * k) / (((2 * k : ℕ) : ℂ) + (a : ℂ)) ^ w)
        ((2 : ℂ) ^ (-w) * HurwitzZeta.hurwitzZeta ((a / 2 : ℝ) : UnitAddCircle) w) := by
      refine (h1.mul_left ((2 : ℂ) ^ (-w))).congr_fun fun k ↦ ?_
      have hsplit : (((2 * k : ℕ) : ℂ) + (a : ℂ)) = ((2 : ℝ) : ℂ) * ((k + a / 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [pow_mul, neg_one_sq, one_pow, hsplit,
        Complex.ofReal_mul_cpow zero_le_two _ w,
        Complex.cpow_neg, Complex.ofReal_ofNat]
      ring
    have h_odd : HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ (2 * k + 1) / (((2 * k + 1 : ℕ) : ℂ) + (a : ℂ)) ^ w)
        (-((2 : ℂ) ^ (-w) * HurwitzZeta.hurwitzZeta (((a + 1) / 2 : ℝ) : UnitAddCircle) w)) := by
      refine (h2.mul_left ((2 : ℂ) ^ (-w))).neg.congr_fun fun k ↦ ?_
      have hsplit : (((2 * k + 1 : ℕ) : ℂ) + (a : ℂ)) =
          ((2 : ℝ) : ℂ) * ((k + (a + 1) / 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, hsplit,
        Complex.ofReal_mul_cpow zero_le_two _ w,
        Complex.cpow_neg, Complex.ofReal_ofNat]
      ring
    have hpart : ∀ K : ℕ, ∑ n ∈ Finset.range (2 * K), (-1 : ℂ) ^ n / ((n : ℂ) + (a : ℂ)) ^ w =
        ∑ k ∈ Finset.range K, ((-1 : ℂ) ^ (2 * k) / (((2 * k : ℕ) : ℂ) + (a : ℂ)) ^ w +
          (-1 : ℂ) ^ (2 * k + 1) / (((2 * k + 1 : ℕ) : ℂ) + (a : ℂ)) ^ w) := by
      intro K
      induction K with
      | zero => simp
      | succ K ihK =>
        rw [show 2 * (K + 1) = (2 * K + 1) + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, ihK, add_assoc]
    have h2K : Tendsto (fun K : ℕ ↦ 2 * K) atTop atTop :=
      Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left 2 h)
        (fun n ↦ ⟨n, by omega⟩)
    have ht1 := (hsum_all.hasSum.tendsto_sum_nat).comp h2K
    have ht2 := (h_even.add h_odd).tendsto_sum_nat
    simp_rw [← hpart] at ht2
    rw [tendsto_nhds_unique ht1 ht2]
    ring
  exact h_lhs.eqOn_of_preconnected_of_frequently_eq h_rhs hU_conn (by simp [U]) hfreq hs

/-- Global Dirichlet eta / Riemann zeta relation at $z = -1, a = 1$: for every $s \ne 1$,
$\Phi(-1, s, 1) = (1 - 2^{1 - s})\,\zeta(s)$. -/
theorem hurwitzLerchPhi_neg_one_one_eq_one_sub_two_cpow_mul_riemannZeta {s : ℂ} (hs : s ≠ 1) :
    hurwitzLerchPhi (-1) s 1 = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
  let U : Set ℂ := {(1 : ℂ)}ᶜ
  have hU_open : IsOpen U := isOpen_compl_singleton
  have hU_conn : IsPreconnected U := by
    have hrank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat
    exact (isConnected_compl_singleton_of_one_lt_rank hrank 1).isPreconnected
  have h_lhs : AnalyticOnNhd ℂ (fun w : ℂ ↦ hurwitzLerchPhi (-1) w 1) U :=
    ((differentiable_hurwitzLerchPhi_snd (z := (-1 : ℂ)) (a := (1 : ℂ))
      (by simp) (by norm_num) (by simp)).differentiableOn.analyticOnNhd
      isOpen_univ).mono (Set.subset_univ _)
  have h_rhs : AnalyticOnNhd ℂ (fun w : ℂ ↦ (1 - (2 : ℂ) ^ (1 - w)) * riemannZeta w) U := by
    refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) hU_open
    have h2 : DifferentiableAt ℂ (fun ζ : ℂ ↦ 1 - (2 : ℂ) ^ (1 - ζ)) w :=
      (differentiableAt_const _).sub ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id
        |>.const_cpow (Or.inl two_ne_zero))
    exact (h2.mul (differentiableAt_riemannZeta hw)).differentiableWithinAt
  have hfreq : ∃ᶠ w in 𝓝[≠] (2 : ℂ),
      hurwitzLerchPhi (-1) w 1 = (1 - (2 : ℂ) ^ (1 - w)) * riemannZeta w := by
    have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : {w : ℂ | 1 < w.re} ∈ 𝓝[≠] (2 : ℂ) :=
      nhdsWithin_le_nhds (hopen.mem_nhds (by simp))
    refine Filter.Eventually.frequently ?_
    filter_upwards [hmem] with w hw
    rw [hurwitzLerchPhi_eq_hurwitzLerchZeta_of_one_lt_re (by simp) hw 1,
      hurwitzLerchZeta_neg_one_one_eq_riemannZeta hw]
  exact h_lhs.eqOn_of_preconnected_of_frequently_eq h_rhs hU_conn (by simp [U]) hfreq hs

/-- Removable-singularity limit at $s = 1$:
$\lim_{s \to 1,\, s \ne 1} \Phi(-1, s, 1) = \log 2$. -/
theorem tendsto_hurwitzLerchPhi_neg_one_one_nhds_one :
    Filter.Tendsto (fun s : ℂ ↦ hurwitzLerchPhi (-1) s 1) (nhdsWithin 1 {(1 : ℂ)}ᶜ)
      (nhds (Real.log 2 : ℂ)) := by
  refine tendsto_one_sub_two_cpow_mul_riemannZeta_nhdsNE_one.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (hurwitzLerchPhi_neg_one_one_eq_one_sub_two_cpow_mul_riemannZeta hs).symm

/-- Non-vacuity witness on the boundary $\|z\| = 1,\, z \ne 1$ at $s = 0, a = \tfrac{1}{2}$:
$\Phi(-1, 0, \tfrac{1}{2}) = \tfrac{1}{2}$. -/
theorem hurwitzLerchPhi_neg_one_zero_half_witness :
    hurwitzLerchPhi (-1) 0 (1 / 2) = 1 / 2 := by
  rw [hurwitzLerchPhi_zero_right (by simp) (by norm_num) (by simp)]
  norm_num

/-- Sharpness guard witness at the branch singularity $z = 1$, $s = 0$, $a = 1$:
$\Phi(1, 0, 1) = 0$. -/
theorem hurwitzLerchPhi_one_right_zero_guard_witness :
    hurwitzLerchPhi 1 0 1 = 0 := by
  classical
  rw [hurwitzLerchPhi_def, ite_eq_right (by simp), ite_eq_right (by simp)]

end SpecializationsAndWitnesses

end Complex
