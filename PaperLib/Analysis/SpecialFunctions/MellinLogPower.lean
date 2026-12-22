module

public import PaperLib.Analysis.SpecialFunctions.IncompleteGammaTail
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Truncated Mellin Transforms of Log-Power Monomials and Euler--Mellin Laplace Integrals

This module evaluates the exact truncated Mellin transforms of $x^{s - 1} (\log x)^m$ over
$(0, L)$ and $(0, 1)$ for real and complex exponents ($\mathrm{Re}\,s > 0$) via the exponential
change of variables $x = L\,\mathrm{e}^{-t}$, and evaluates the full-line and half-line
Euler--Mellin Laplace integrals $\int \exp(\alpha \tau - c\,\mathrm{e}^{-\tau})\,\mathrm{d}\tau$
($\alpha < 0$, $c > 0$) in terms of Euler's Gamma function, `Real.upperIncompleteGamma`, and
quantitative incomplete-Gamma tail bounds.

## Main declarations

* `Real.integrableOn_rpow_mul_log_pow_Ioo`, `Real.integral_Ioo_rpow_mul_log_pow`,
  `Real.integral_Ioo_zero_one_rpow_mul_log_pow`:
  Lebesgue integrability and exact closed-form truncated Mellin transforms
  $\int_0^L x^{s - 1} (\log x)^m\,\mathrm{d}x$ and
  $\int_0^1 x^{s - 1} (\log x)^m\,\mathrm{d}x = (-1)^m m!\,s^{-(m + 1)}$ for real $s > 0$.
* `Complex.integrableOn_cpow_mul_log_pow_Ioo`, `Complex.integral_Ioo_cpow_mul_log_pow`,
  `Complex.integral_Ioo_zero_one_cpow_mul_log_pow`:
  complex-exponent counterparts for all $s \in \mathbb{C}$ with $\mathrm{Re}\,s > 0$.
* `Real.integrable_exp_mul_sub_mul_exp_neg`, `Real.integral_exp_mul_sub_mul_exp_neg`,
  `Real.integrableOn_exp_mul_sub_mul_exp_neg_Ioi`, `Real.integral_Ioi_exp_mul_sub_mul_exp_neg`,
  `Real.integral_Ioi_exp_mul_sub_mul_exp_neg_eq_lower`,
  `Real.abs_integral_Ioi_exp_mul_sub_mul_exp_neg_sub_le`:
  full-line and half-line Euler--Mellin Laplace integrals
  $\int_{-\infty}^{\infty} \mathrm{e}^{\alpha\tau - c\mathrm{e}^{-\tau}}\,\mathrm{d}\tau
  = c^\alpha \Gamma(-\alpha)$ and
  $\int_0^\infty \mathrm{e}^{\alpha\tau - c\mathrm{e}^{-\tau}}\,\mathrm{d}\tau
  = c^\alpha (\Gamma(-\alpha) - \Gamma(-\alpha, c))$, together with the quantitative tail
  bound for $c \ge \max(-\alpha, 1)$.

## Source correspondence

* Truncated Mellin transforms of $x^{s - 1} (\log x)^m$ on $(0, L)$ and exponential-decay
  Euler--Mellin Laplace integrals.

## References

* Syo Kamata, Tatsuhiro Misumi, Naohisa Sueishi, Mithat Ünsal, *Exact-WKB analysis for SUSY and
  quantum deformed potentials: Quantum mechanics with Grassmann fields and Wess-Zumino terms*,
  arXiv:2111.05922 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped BigOperators Topology

/-! ### Auxiliary Exponential-Image and Complex Laplace Lemmas -/

section Helpers

private lemma image_mul_exp_neg_Ioi {L : ℝ} (hL : 0 < L) :
    (fun t : ℝ ↦ L * Real.exp (-t)) '' Ioi (0 : ℝ) = Ioo (0 : ℝ) L := by
  ext x
  simp only [mem_image, Set.mem_Ioi, Set.mem_Ioo]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    have hexp_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
    exact ⟨mul_pos hL hexp_pos, by simpa only [mul_one] using mul_lt_mul_of_pos_left hexp_lt hL⟩
  · rintro ⟨hx0, hxL⟩
    refine ⟨-Real.log (x / L), ?_, ?_⟩
    · have hdiv_pos : 0 < x / L := div_pos hx0 hL
      have hdiv_lt : x / L < 1 := (div_lt_one hL).mpr hxL
      exact neg_pos.mpr (Real.log_neg hdiv_pos hdiv_lt)
    · rw [neg_neg, Real.exp_log (div_pos hx0 hL), mul_div_cancel₀ _ hL.ne']

private lemma injOn_mul_exp_neg {c : ℝ} (hc : 0 < c) :
    InjOn (fun t : ℝ ↦ c * Real.exp (-t)) univ := by
  intro t₁ _ t₂ _ ht
  have h1 : Real.exp (-t₁) = Real.exp (-t₂) := mul_left_cancel₀ hc.ne' ht
  exact neg_inj.mp (Real.exp_injective h1)

private lemma hasDerivAt_mul_exp_neg (c t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ c * Real.exp (-u)) (-c * Real.exp (-t)) t := by
  have h := ((hasDerivAt_neg t).exp).const_mul c
  refine h.congr_deriv ?_
  ring

private lemma abs_neg_mul_exp_neg {c : ℝ} (hc : 0 < c) (t : ℝ) :
    |-c * Real.exp (-t)| = c * Real.exp (-t) := by
  have hpos : 0 < c * Real.exp (-t) := mul_pos hc (Real.exp_pos (-t))
  rw [show -c * Real.exp (-t) = -(c * Real.exp (-t)) by ring, abs_neg, abs_of_pos hpos]

private lemma image_mul_exp_neg_univ {c : ℝ} (hc : 0 < c) :
    (fun τ : ℝ ↦ c * Real.exp (-τ)) '' univ = Ioi (0 : ℝ) := by
  ext t
  simp only [mem_image, mem_univ, true_and, Set.mem_Ioi]
  constructor
  · rintro ⟨τ, rfl⟩
    exact mul_pos hc (Real.exp_pos (-τ))
  · intro ht
    refine ⟨-Real.log (t / c), ?_⟩
    rw [neg_neg, Real.exp_log (div_pos ht hc), mul_div_cancel₀ _ hc.ne']

private lemma integrableOn_pow_mul_cexp_neg_mul_Ioi (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ k * Complex.exp (-(s * (t : ℂ)))) (Ioi 0) := by
  have hmeas :
      AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ k * Complex.exp (-(s * (t : ℂ))))
        (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact (Complex.continuous_ofReal.pow k).continuousOn.mul (by fun_prop)
  refine (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi k hs).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le, Complex.norm_exp]
  have hre : (-(s * (t : ℂ))).re = -(s.re * t) := by simp
  rw [hre]

private lemma integral_Ioi_pow_mul_cexp_neg_mul (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ k * Complex.exp (-(s * (t : ℂ))) =
      (k.factorial : ℂ) / s ^ (k + 1) := by
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs
  induction k with
  | zero =>
    have hfun : (fun t : ℝ ↦ (t : ℂ) ^ 0 * Complex.exp (-(s * (t : ℂ)))) =
        fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) := by
      ext t
      simp [neg_mul]
    rw [hfun, integral_exp_mul_complex_Ioi (by simpa using hs) 0]
    simp [div_neg, neg_div]
  | succ m ih =>
    let F : ℝ → ℂ := fun t ↦ -((t : ℂ) ^ (m + 1) * Complex.exp (-(s * (t : ℂ))))
    let F' : ℝ → ℂ := fun t ↦
      s * ((t : ℂ) ^ (m + 1) * Complex.exp (-(s * (t : ℂ)))) -
        (m + 1 : ℂ) * ((t : ℂ) ^ m * Complex.exp (-(s * (t : ℂ))))
    have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (F' t) t := fun t _ ↦ by
      have ht : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have hpow : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ (m + 1))
          ((m + 1 : ℂ) * (t : ℂ) ^ m) t := by
        simpa using ht.fun_pow (m + 1)
      have harg : HasDerivAt (fun u : ℝ ↦ -(s * (u : ℂ))) (-s) t := by
        simpa using (ht.const_mul s).fun_neg
      have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp (-(s * (u : ℂ))))
          (Complex.exp (-(s * (t : ℂ))) * (-s)) t := harg.cexp
      refine (hpow.mul hexp).fun_neg.congr_deriv ?_
      dsimp only [F']
      ring
    have hint1 : IntegrableOn (fun t : ℝ ↦ s * ((t : ℂ) ^ (m + 1) * Complex.exp (-(s * (t : ℂ)))))
        (Ioi 0) :=
      (integrableOn_pow_mul_cexp_neg_mul_Ioi (m + 1) hs).const_mul s
    have hint2 : IntegrableOn
        (fun t : ℝ ↦ (m + 1 : ℂ) * ((t : ℂ) ^ m * Complex.exp (-(s * (t : ℂ))))) (Ioi 0) :=
      (integrableOn_pow_mul_cexp_neg_mul_Ioi m hs).const_mul (m + 1 : ℂ)
    have hintF' : IntegrableOn F' (Ioi 0) := hint1.sub hint2
    have htend : Tendsto F atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hlim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((m + 1 : ℕ) : ℝ) s.re hs
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      dsimp only [F]
      rw [norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht,
        Complex.norm_exp]
      have hre : (-(s * (t : ℂ))).re = -(s.re * t) := by simp
      rw [hre, Real.rpow_natCast, neg_mul]
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hintF' htend
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0, sub_zero] at hftc
    have hsub : ∫ t in Ioi (0 : ℝ), F' t =
        s * (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (m + 1) * Complex.exp (-(s * (t : ℂ)))) -
          (m + 1 : ℂ) * (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ m * Complex.exp (-(s * (t : ℂ)))) := by
      dsimp only [F']
      rw [integral_sub hint1 hint2, integral_const_mul, integral_const_mul]
    rw [hsub] at hftc
    have hrec : s * (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (m + 1) * Complex.exp (-(s * (t : ℂ)))) =
        (m + 1 : ℂ) * (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ m * Complex.exp (-(s * (t : ℂ)))) :=
      sub_eq_zero.mp hftc
    rw [ih] at hrec
    have hdiv := congrArg (fun z : ℂ ↦ z / s) hrec
    simp only [mul_div_cancel_left₀ _ hs_ne] at hdiv
    rw [hdiv, Nat.factorial_succ]
    push_cast
    rw [pow_succ s (m + 1)]
    field_simp [hs_ne]

end Helpers

/-! ### Real Truncated Mellin Transforms of $x^{s - 1} (\log x)^m$ -/

namespace Real

private lemma exp_subst_integrand_eq_real {L s : ℝ} (hL : 0 < L) (m : ℕ) (t : ℝ) :
    (L * Real.exp (-t)) •
        ((L * Real.exp (-t)) ^ (s - 1) * (Real.log (L * Real.exp (-t))) ^ m) =
      ∑ k ∈ Finset.range (m + 1),
        (L ^ s * (m.choose k : ℝ) * (-1 : ℝ) ^ k * (Real.log L) ^ (m - k)) *
          (t ^ k * Real.exp (-(s * t))) := by
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hx_pos : 0 < L * Real.exp (-t) := mul_pos hL hexp_pos
  have hpow : (L * Real.exp (-t)) * (L * Real.exp (-t)) ^ (s - 1) =
      L ^ s * Real.exp (-(s * t)) := by
    nth_rw 1 [← Real.rpow_one (L * Real.exp (-t))]
    rw [← Real.rpow_add hx_pos, add_sub_cancel, Real.mul_rpow hL.le hexp_pos.le,
      ← Real.exp_mul, show -t * s = -(s * t) by ring]
  have hlog : Real.log (L * Real.exp (-t)) = -t + Real.log L := by
    rw [Real.log_mul hL.ne' hexp_pos.ne', Real.log_exp]
    ring
  rw [smul_eq_mul, ← mul_assoc, hpow, hlog, add_pow (-t) (Real.log L) m, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show -t = (-1 : ℝ) * t by ring, mul_pow]
  ring

/-- Lebesgue integrability of $x \mapsto x^{s - 1} (\log x)^m$ on $(0, L)$ for $L > 0$,
$s > 0$, and $m \in \mathbb{N}$. -/
theorem integrableOn_rpow_mul_log_pow_Ioo {L s : ℝ} (hL : 0 < L) (hs : 0 < s) (m : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ (s - 1) * (Real.log x) ^ m) (Ioo (0 : ℝ) L) := by
  rw [← image_mul_exp_neg_Ioi hL]
  rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun t _ ↦ (hasDerivAt_mul_exp_neg L t).hasDerivWithinAt)
    ((injOn_mul_exp_neg hL).mono (subset_univ _))]
  have hsum : IntegrableOn (fun t : ℝ ↦ ∑ k ∈ Finset.range (m + 1),
      (L ^ s * (m.choose k : ℝ) * (-1 : ℝ) ^ k * (Real.log L) ^ (m - k)) *
        (t ^ k * Real.exp (-(s * t)))) (Ioi 0) := by
    refine integrable_finsetSum _ fun k _ ↦ ?_
    exact (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi k hs).const_mul _
  refine hsum.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  rw [abs_neg_mul_exp_neg hL t, exp_subst_integrand_eq_real hL m t]

/-- **Closed-form truncated Mellin transform** of $x^{s - 1} (\log x)^m$ on $(0, L)$ for
$L > 0$, $s > 0$, and $m \in \mathbb{N}$:
$\int_0^L x^{s - 1} (\log x)^m\,\mathrm{d}x =
L^s \sum_{k=0}^m \frac{m!}{(m - k)!} \frac{(-1)^k (\log L)^{m - k}}{s^{k + 1}}$. -/
theorem integral_Ioo_rpow_mul_log_pow {L s : ℝ} (hL : 0 < L) (hs : 0 < s) (m : ℕ) :
    ∫ x in Ioo (0 : ℝ) L, x ^ (s - 1) * (Real.log x) ^ m =
      L ^ s * ∑ k ∈ Finset.range (m + 1),
        ((m.factorial : ℝ) / ((m - k).factorial : ℝ)) *
          ((-1 : ℝ) ^ k * (Real.log L) ^ (m - k) / s ^ (k + 1)) := by
  rw [← image_mul_exp_neg_Ioi hL, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t _ ↦ (hasDerivAt_mul_exp_neg L t).hasDerivWithinAt)
    ((injOn_mul_exp_neg hL).mono (subset_univ _))]
  have hcongr : ∫ t in Ioi (0 : ℝ),
      |-L * Real.exp (-t)| •
        ((L * Real.exp (-t)) ^ (s - 1) * (Real.log (L * Real.exp (-t))) ^ m) =
      ∫ t in Ioi (0 : ℝ), ∑ k ∈ Finset.range (m + 1),
        (L ^ s * (m.choose k : ℝ) * (-1 : ℝ) ^ k * (Real.log L) ^ (m - k)) *
          (t ^ k * Real.exp (-(s * t))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [abs_neg_mul_exp_neg hL t, exp_subst_integrand_eq_real hL m t]
  rw [hcongr, integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [integral_const_mul, TauCeti.integral_pow_mul_exp_neg_mul_Ioi k hs]
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hfac : (m.choose k : ℝ) * (k.factorial : ℝ) =
        (m.factorial : ℝ) / ((m - k).factorial : ℝ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial hkm
      have hcast : (m.choose k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ) =
          (m.factorial : ℝ) := by exact_mod_cast hnat
      have hne : ((m - k).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
      exact eq_div_of_mul_eq hne hcast
    calc
      L ^ s * (m.choose k : ℝ) * (-1 : ℝ) ^ k * (Real.log L) ^ (m - k) *
          ((k.factorial : ℝ) / s ^ (k + 1))
        = L ^ s * (((m.choose k : ℝ) * (k.factorial : ℝ)) *
            ((-1 : ℝ) ^ k * (Real.log L) ^ (m - k) / s ^ (k + 1))) := by ring
      _ = L ^ s * (((m.factorial : ℝ) / ((m - k).factorial : ℝ)) *
            ((-1 : ℝ) ^ k * (Real.log L) ^ (m - k) / s ^ (k + 1))) := by rw [hfac]
  · intro k _
    exact (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi k hs).const_mul _

/-- Unit-interval specialization ($L = 1$) of the truncated Mellin transform:
$\int_0^1 x^{s - 1} (\log x)^m\,\mathrm{d}x = (-1)^m m!\,s^{-(m + 1)}$ for $s > 0$. -/
theorem integral_Ioo_zero_one_rpow_mul_log_pow {s : ℝ} (hs : 0 < s) (m : ℕ) :
    ∫ x in Ioo (0 : ℝ) 1, x ^ (s - 1) * (Real.log x) ^ m =
      (-1 : ℝ) ^ m * (m.factorial : ℝ) / s ^ (m + 1) := by
  rw [integral_Ioo_rpow_mul_log_pow zero_lt_one hs m, Real.one_rpow, one_mul, Real.log_one]
  rw [Finset.sum_eq_single m]
  · simp
    ring
  · intro k hk hkm
    have hle : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : m - k ≠ 0 := Nat.sub_ne_zero_iff_lt.mpr (lt_of_le_of_ne hle hkm)
    simp [zero_pow hsub]
  · intro hm
    exact (hm (Finset.mem_range.mpr (Nat.lt_succ_self m))).elim

end Real

/-! ### Complex Truncated Mellin Transforms of $x^{s - 1} (\log x)^m$ -/

namespace Complex

private lemma exp_subst_integrand_eq_complex {L : ℝ} (hL : 0 < L) (s : ℂ) (m : ℕ) (t : ℝ) :
    (L * Real.exp (-t)) •
        (((L * Real.exp (-t) : ℝ) : ℂ) ^ (s - 1) *
          (Complex.log ((L * Real.exp (-t) : ℝ) : ℂ)) ^ m) =
      ∑ k ∈ Finset.range (m + 1),
        ((L : ℂ) ^ s * (m.choose k : ℂ) * (-1 : ℂ) ^ k * (Complex.log (L : ℂ)) ^ (m - k)) *
          ((t : ℂ) ^ k * Complex.exp (-(s * (t : ℂ)))) := by
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hx_pos : 0 < L * Real.exp (-t) := mul_pos hL hexp_pos
  have hx_ne : ((L * Real.exp (-t) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
  have hpow : ((L * Real.exp (-t) : ℝ) : ℂ) * ((L * Real.exp (-t) : ℝ) : ℂ) ^ (s - 1) =
      (L : ℂ) ^ s * Complex.exp (-(s * (t : ℂ))) := by
    nth_rw 1 [← Complex.cpow_one ((L * Real.exp (-t) : ℝ) : ℂ)]
    rw [← Complex.cpow_add _ _ hx_ne, add_sub_cancel, Complex.ofReal_mul,
      Complex.ofReal_mul_cpow hL.le]
    congr 1
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hexp_pos.ne'),
      ← Complex.ofReal_log hexp_pos.le, Real.log_exp]
    congr 1
    push_cast
    ring
  have hlog : Complex.log ((L * Real.exp (-t) : ℝ) : ℂ) = -(t : ℂ) + Complex.log (L : ℂ) := by
    rw [← Complex.ofReal_log hx_pos.le, Real.log_mul hL.ne' hexp_pos.ne', Real.log_exp,
      ← Complex.ofReal_log hL.le]
    push_cast
    ring
  rw [Complex.real_smul, ← mul_assoc, hpow, hlog, add_pow (-(t : ℂ)) (Complex.log (L : ℂ)) m,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show -(t : ℂ) = (-1 : ℂ) * (t : ℂ) by ring, mul_pow]
  ring

/-- Lebesgue integrability of $x \mapsto x^{s - 1} (\log x)^m$ on $(0, L)$ for $L > 0$,
$s \in \mathbb{C}$ with $\mathrm{Re}\,s > 0$, and $m \in \mathbb{N}$. -/
theorem integrableOn_cpow_mul_log_pow_Ioo {L : ℝ} (hL : 0 < L) {s : ℂ} (hs : 0 < s.re) (m : ℕ) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * (Complex.log (x : ℂ)) ^ m) (Ioo (0 : ℝ) L) := by
  rw [← image_mul_exp_neg_Ioi hL]
  rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun t _ ↦ (hasDerivAt_mul_exp_neg L t).hasDerivWithinAt)
    ((injOn_mul_exp_neg hL).mono (subset_univ _))]
  have hsum : IntegrableOn (fun t : ℝ ↦ ∑ k ∈ Finset.range (m + 1),
      ((L : ℂ) ^ s * (m.choose k : ℂ) * (-1 : ℂ) ^ k * (Complex.log (L : ℂ)) ^ (m - k)) *
        ((t : ℂ) ^ k * Complex.exp (-(s * (t : ℂ))))) (Ioi 0) := by
    refine integrable_finsetSum _ fun k _ ↦ ?_
    exact (integrableOn_pow_mul_cexp_neg_mul_Ioi k hs).const_mul _
  refine hsum.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  rw [abs_neg_mul_exp_neg hL t, exp_subst_integrand_eq_complex hL s m t]

/-- **Complex closed-form truncated Mellin transform** of $x^{s - 1} (\log x)^m$ on $(0, L)$
for $L > 0$, $s \in \mathbb{C}$ with $\mathrm{Re}\,s > 0$, and $m \in \mathbb{N}$:
$\int_0^L x^{s - 1} (\log x)^m\,\mathrm{d}x =
L^s \sum_{k=0}^m \frac{m!}{(m - k)!} \frac{(-1)^k (\log L)^{m - k}}{s^{k + 1}}$. -/
theorem integral_Ioo_cpow_mul_log_pow {L : ℝ} (hL : 0 < L) {s : ℂ} (hs : 0 < s.re) (m : ℕ) :
    ∫ x in Ioo (0 : ℝ) L, (x : ℂ) ^ (s - 1) * (Complex.log (x : ℂ)) ^ m =
      (L : ℂ) ^ s * ∑ k ∈ Finset.range (m + 1),
        ((m.factorial : ℂ) / ((m - k).factorial : ℂ)) *
          ((-1 : ℂ) ^ k * (Complex.log (L : ℂ)) ^ (m - k) / s ^ (k + 1)) := by
  rw [← image_mul_exp_neg_Ioi hL, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t _ ↦ (hasDerivAt_mul_exp_neg L t).hasDerivWithinAt)
    ((injOn_mul_exp_neg hL).mono (subset_univ _))]
  have hcongr : ∫ t in Ioi (0 : ℝ),
      |-L * Real.exp (-t)| • (((L * Real.exp (-t) : ℝ) : ℂ) ^ (s - 1) *
        (Complex.log ((L * Real.exp (-t) : ℝ) : ℂ)) ^ m) =
      ∫ t in Ioi (0 : ℝ), ∑ k ∈ Finset.range (m + 1),
        ((L : ℂ) ^ s * (m.choose k : ℂ) * (-1 : ℂ) ^ k * (Complex.log (L : ℂ)) ^ (m - k)) *
          ((t : ℂ) ^ k * Complex.exp (-(s * (t : ℂ)))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [abs_neg_mul_exp_neg hL t, exp_subst_integrand_eq_complex hL s m t]
  rw [hcongr, integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [integral_const_mul, integral_Ioi_pow_mul_cexp_neg_mul k hs]
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hfac : (m.choose k : ℂ) * (k.factorial : ℂ) =
        (m.factorial : ℂ) / ((m - k).factorial : ℂ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial hkm
      have hcast : (m.choose k : ℂ) * (k.factorial : ℂ) * ((m - k).factorial : ℂ) =
          (m.factorial : ℂ) := by exact_mod_cast hnat
      have hne : ((m - k).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
      exact eq_div_of_mul_eq hne hcast
    calc
      (L : ℂ) ^ s * (m.choose k : ℂ) * (-1 : ℂ) ^ k * (Complex.log (L : ℂ)) ^ (m - k) *
          ((k.factorial : ℂ) / s ^ (k + 1))
        = (L : ℂ) ^ s * (((m.choose k : ℂ) * (k.factorial : ℂ)) *
            ((-1 : ℂ) ^ k * (Complex.log (L : ℂ)) ^ (m - k) / s ^ (k + 1))) := by ring
      _ = (L : ℂ) ^ s * (((m.factorial : ℂ) / ((m - k).factorial : ℂ)) *
            ((-1 : ℂ) ^ k * (Complex.log (L : ℂ)) ^ (m - k) / s ^ (k + 1))) := by rw [hfac]
  · intro k _
    exact (integrableOn_pow_mul_cexp_neg_mul_Ioi k hs).const_mul _

/-- Complex unit-interval specialization ($L = 1$) of the truncated Mellin transform:
$\int_0^1 x^{s - 1} (\log x)^m\,\mathrm{d}x = (-1)^m m!\,s^{-(m + 1)}$ for
$\mathrm{Re}\,s > 0$. -/
theorem integral_Ioo_zero_one_cpow_mul_log_pow {s : ℂ} (hs : 0 < s.re) (m : ℕ) :
    ∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (s - 1) * (Complex.log (x : ℂ)) ^ m =
      (-1 : ℂ) ^ m * (m.factorial : ℂ) / s ^ (m + 1) := by
  rw [integral_Ioo_cpow_mul_log_pow zero_lt_one hs m, Complex.ofReal_one, Complex.one_cpow,
    one_mul, Complex.log_one]
  rw [Finset.sum_eq_single m]
  · simp
    ring
  · intro k hk hkm
    have hle : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : m - k ≠ 0 := Nat.sub_ne_zero_iff_lt.mpr (lt_of_le_of_ne hle hkm)
    simp [zero_pow hsub]
  · intro hm
    exact (hm (Finset.mem_range.mpr (Nat.lt_succ_self m))).elim

end Complex

/-! ### Exponential-Decay Euler--Mellin Laplace Integrals and Tail Bounds -/

namespace Real

private lemma eulerMellin_subst_integrand {α c : ℝ} (hc : 0 < c) (τ : ℝ) :
    c ^ α * ((c * Real.exp (-τ)) *
        ((c * Real.exp (-τ)) ^ (-α - 1) * Real.exp (-(c * Real.exp (-τ))))) =
      Real.exp (α * τ - c * Real.exp (-τ)) := by
  have hexp_pos : 0 < Real.exp (-τ) := Real.exp_pos (-τ)
  have hu_pos : 0 < c * Real.exp (-τ) := mul_pos hc hexp_pos
  have h1 : (c * Real.exp (-τ)) * (c * Real.exp (-τ)) ^ (-α - 1) =
      (c * Real.exp (-τ)) ^ (-α) := by
    nth_rw 1 [← Real.rpow_one (c * Real.exp (-τ))]
    rw [← Real.rpow_add hu_pos]
    congr 1
    ring
  have h2 : c ^ α * (c * Real.exp (-τ)) ^ (-α) = Real.exp (α * τ) := by
    rw [Real.mul_rpow hc.le hexp_pos.le, ← mul_assoc, ← Real.rpow_add hc, add_neg_cancel,
      Real.rpow_zero, one_mul, ← Real.exp_mul]
    congr 1
    ring
  calc
    c ^ α * ((c * Real.exp (-τ)) *
        ((c * Real.exp (-τ)) ^ (-α - 1) * Real.exp (-(c * Real.exp (-τ)))))
      = (c ^ α * ((c * Real.exp (-τ)) * (c * Real.exp (-τ)) ^ (-α - 1))) *
          Real.exp (-(c * Real.exp (-τ))) := by ring
    _ = (c ^ α * (c * Real.exp (-τ)) ^ (-α)) * Real.exp (-(c * Real.exp (-τ))) := by rw [h1]
    _ = Real.exp (α * τ) * Real.exp (-(c * Real.exp (-τ))) := by rw [h2]
    _ = Real.exp (α * τ - c * Real.exp (-τ)) := by rw [← Real.exp_add, sub_eq_add_neg]

/-- Global Lebesgue integrability of $\tau \mapsto \exp(\alpha \tau - c\,\mathrm{e}^{-\tau})$
on $\mathbb{R}$ for $\alpha < 0$ and $c > 0$. -/
theorem integrable_exp_mul_sub_mul_exp_neg {α c : ℝ} (hα : α < 0) (hc : 0 < c) :
    Integrable (fun τ : ℝ ↦ Real.exp (α * τ - c * Real.exp (-τ))) := by
  rw [← integrableOn_univ]
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-α - 1) * Real.exp (-t)) (Ioi (0 : ℝ)) := by
    simpa [mul_comm] using GammaIntegral_convergent (neg_pos.mpr hα)
  rw [← image_mul_exp_neg_univ hc, integrableOn_image_iff_integrableOn_abs_deriv_smul
    MeasurableSet.univ (fun τ _ ↦ (hasDerivAt_mul_exp_neg c τ).hasDerivWithinAt)
    (injOn_mul_exp_neg hc)] at hint
  have hscaled : IntegrableOn (fun τ : ℝ ↦ c ^ α * (|-c * Real.exp (-τ)| •
      ((c * Real.exp (-τ)) ^ (-α - 1) * Real.exp (-(c * Real.exp (-τ)))))) univ :=
    hint.const_mul (c ^ α)
  refine hscaled.congr_fun (fun τ _ ↦ ?_) MeasurableSet.univ
  dsimp only
  rw [abs_neg_mul_exp_neg hc τ, smul_eq_mul, eulerMellin_subst_integrand hc τ]

/-- **Full-line Euler--Mellin Laplace integral**: for $\alpha < 0$ and $c > 0$,
$\int_{-\infty}^\infty \exp(\alpha \tau - c\,\mathrm{e}^{-\tau})\,\mathrm{d}\tau =
c^\alpha \Gamma(-\alpha)$. -/
theorem integral_exp_mul_sub_mul_exp_neg {α c : ℝ} (hα : α < 0) (hc : 0 < c) :
    ∫ τ : ℝ, Real.exp (α * τ - c * Real.exp (-τ)) = c ^ α * Real.Gamma (-α) := by
  rw [← setIntegral_univ, Gamma_eq_integral (neg_pos.mpr hα), ← image_mul_exp_neg_univ hc,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun τ _ ↦ (hasDerivAt_mul_exp_neg c τ).hasDerivWithinAt) (injOn_mul_exp_neg hc),
    ← integral_const_mul]
  refine setIntegral_congr_fun MeasurableSet.univ fun τ _ ↦ ?_
  rw [abs_neg_mul_exp_neg hc τ, smul_eq_mul,
    mul_comm (Real.exp (-(c * Real.exp (-τ)))) ((c * Real.exp (-τ)) ^ (-α - 1))]
  exact (eulerMellin_subst_integrand hc τ).symm

/-- Half-line Lebesgue integrability of $\tau \mapsto \exp(\alpha \tau - c\,\mathrm{e}^{-\tau})$
on $(0, \infty)$ for $\alpha < 0$ and $c > 0$. -/
theorem integrableOn_exp_mul_sub_mul_exp_neg_Ioi {α c : ℝ} (hα : α < 0) (hc : 0 < c) :
    IntegrableOn (fun τ : ℝ ↦ Real.exp (α * τ - c * Real.exp (-τ))) (Ioi (0 : ℝ)) :=
  (integrable_exp_mul_sub_mul_exp_neg hα hc).integrableOn

/-- **Half-line Euler--Mellin Laplace integral**: for $\alpha < 0$ and $c > 0$,
$\int_0^\infty \exp(\alpha \tau - c\,\mathrm{e}^{-\tau})\,\mathrm{d}\tau =
c^\alpha (\Gamma(-\alpha) - \Gamma(-\alpha, c))$. -/
theorem integral_Ioi_exp_mul_sub_mul_exp_neg {α c : ℝ} (hα : α < 0) (hc : 0 < c) :
    ∫ τ in Ioi (0 : ℝ), Real.exp (α * τ - c * Real.exp (-τ)) =
      c ^ α * (Real.Gamma (-α) - Real.upperIncompleteGamma (-α) c) := by
  have himg : (fun τ : ℝ ↦ c * Real.exp (-τ)) '' Ioi (0 : ℝ) = Ioo (0 : ℝ) c :=
    image_mul_exp_neg_Ioi hc
  have hint_Ioi : IntegrableOn (fun t : ℝ ↦ t ^ (-α - 1) * Real.exp (-t)) (Ioi (0 : ℝ)) := by
    simpa [mul_comm] using GammaIntegral_convergent (neg_pos.mpr hα)
  have hint_Ioo : IntegrableOn (fun t : ℝ ↦ t ^ (-α - 1) * Real.exp (-t)) (Ioo (0 : ℝ) c) :=
    hint_Ioi.mono_set Ioo_subset_Ioi_self
  have hint_Ici : IntegrableOn (fun t : ℝ ↦ t ^ (-α - 1) * Real.exp (-t)) (Ici c) :=
    hint_Ioi.mono_set (Ici_subset_Ioi.mpr hc)
  have hunion : Ioo (0 : ℝ) c ∪ Ici c = Ioi (0 : ℝ) := by
    ext t
    simp only [mem_union, Set.mem_Ioo, Set.mem_Ici, Set.mem_Ioi]
    constructor
    · rintro (⟨ht0, _⟩ | hct)
      · exact ht0
      · exact hc.trans_le hct
    · intro ht0
      rcases lt_or_ge t c with htc | hct
      · exact Or.inl ⟨ht0, htc⟩
      · exact Or.inr hct
  have hdisj : Disjoint (Ioo (0 : ℝ) c) (Ici c) :=
    Set.disjoint_left.mpr fun _ hx hcx ↦ hx.2.not_ge hcx
  have hsplit := setIntegral_union hdisj measurableSet_Ici hint_Ioo hint_Ici
  rw [hunion] at hsplit
  have hGamma : ∫ t in Ioi (0 : ℝ), t ^ (-α - 1) * Real.exp (-t) = Real.Gamma (-α) := by
    rw [Gamma_eq_integral (neg_pos.mpr hα)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [mul_comm]
  have hUpper : ∫ t in Ici c, t ^ (-α - 1) * Real.exp (-t) =
      Real.upperIncompleteGamma (-α) c := by
    rw [upperIncompleteGamma_eq_integral hc.le]
    exact setIntegral_congr_set Ioi_ae_eq_Ici.symm
  have hIoo : ∫ t in Ioo (0 : ℝ) c, t ^ (-α - 1) * Real.exp (-t) =
      Real.Gamma (-α) - Real.upperIncompleteGamma (-α) c := by
    linarith [hsplit, hGamma, hUpper]
  rw [← hIoo, ← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun τ _ ↦ (hasDerivAt_mul_exp_neg c τ).hasDerivWithinAt)
    ((injOn_mul_exp_neg hc).mono (subset_univ _)), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
  rw [abs_neg_mul_exp_neg hc τ, smul_eq_mul]
  exact (eulerMellin_subst_integrand hc τ).symm

/-- Lower-incomplete-Gamma form of the half-line Euler--Mellin Laplace integral:
$\int_0^\infty \exp(\alpha \tau - c\,\mathrm{e}^{-\tau})\,\mathrm{d}\tau =
c^\alpha \gamma(-\alpha, c)$. -/
theorem integral_Ioi_exp_mul_sub_mul_exp_neg_eq_lower {α c : ℝ} (hα : α < 0) (hc : 0 < c) :
    ∫ τ in Ioi (0 : ℝ), Real.exp (α * τ - c * Real.exp (-τ)) =
      c ^ α * TauCeti.lowerIncompleteGamma (-α) c := by
  rw [integral_Ioi_exp_mul_sub_mul_exp_neg hα hc,
    ← lowerIncompleteGamma_add_upperIncompleteGamma (neg_pos.mpr hα) c, add_sub_cancel_right]

/-- Quantitative tail bound for the half-line Euler--Mellin truncation error: whenever
$\alpha < 0$ and $c \ge \max(-\alpha, 1)$,
$\left|\int_0^\infty \exp(\alpha\tau - c\,\mathrm{e}^{-\tau})\,\mathrm{d}\tau -
c^\alpha \Gamma(-\alpha)\right| \le \max(-\alpha, 1)\,c^{-1}\mathrm{e}^{-c}$. -/
theorem abs_integral_Ioi_exp_mul_sub_mul_exp_neg_sub_le {α c : ℝ} (hα : α < 0)
    (hc : max (-α) 1 ≤ c) :
    |(∫ τ in Ioi (0 : ℝ), Real.exp (α * τ - c * Real.exp (-τ))) - c ^ α * Real.Gamma (-α)| ≤
      max (-α) 1 * c⁻¹ * Real.exp (-c) := by
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one ((le_max_right (-α) 1).trans hc)
  rw [integral_Ioi_exp_mul_sub_mul_exp_neg hα hc0, mul_sub, sub_sub_cancel_left, abs_neg,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hc0.le α)
      (upperIncompleteGamma_nonneg (-α) c))]
  have htail := upperIncompleteGamma_le_max_mul (-α) hc
  have hmul : c ^ α * upperIncompleteGamma (-α) c ≤
      c ^ α * (max (-α) 1 * c ^ (-α - 1) * Real.exp (-c)) :=
    mul_le_mul_of_nonneg_left htail (Real.rpow_nonneg hc0.le α)
  refine hmul.trans_eq ?_
  have hpow : c ^ α * c ^ (-α - 1) = c⁻¹ := by
    rw [← Real.rpow_add hc0, show α + (-α - 1) = (-1 : ℝ) by ring, Real.rpow_neg_one]
  calc
    c ^ α * (max (-α) 1 * c ^ (-α - 1) * Real.exp (-c))
      = max (-α) 1 * (c ^ α * c ^ (-α - 1)) * Real.exp (-c) := by ring
    _ = max (-α) 1 * c⁻¹ * Real.exp (-c) := by rw [hpow]

end Real
