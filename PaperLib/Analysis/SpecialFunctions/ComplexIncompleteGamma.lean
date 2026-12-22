module

public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Upper
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Tricomi
public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Complex
public import PaperLib.Analysis.SpecialFunctions.IncompleteGammaPochhammer

import PaperLib.Analysis.SpecialFunctions.ComplexIncompleteGammaExtra
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# The Complex Upper Incomplete Gamma Function $\Gamma(a, z)$

This module defines and develops the complex upper incomplete Gamma function
`Complex.incompleteGamma (a z : ℂ)` for arbitrary complex order `a : ℂ` and complex argument
`z : ℂ` (backed by `TauCeti`'s `Complex.upperIncompleteGamma` on `{0} ∪ Complex.slitPlane` and
analytically continued to $(-\infty, 0)$ along the upper bank), together with its multivalued
universal-cover lifts on the logarithmic covering $\mathbb{C}$:

- **Definition and branch evaluation**: equals `Complex.upperIncompleteGamma a z` on
  `z = 0 ∨ z ∈ Complex.slitPlane`; for $z \ne 0$ and $a \notin \{0, -1, -2, \dots\}$,
  $$\Gamma(a, z) = \Gamma(a)\bigl(1 - z^a \gamma^*(a, z)\bigr)$$
  via Tricomi's entire function `Complex.tricomiIncompleteGamma`; at nonpositive integers
  $a = -n$ ($n \in \mathbb{N}$),
  $$\Gamma(-n, z) = \frac{(-1)^n}{n!}\Bigl(E_1(z) - e^{-z}\sum_{k=0}^{n-1}
    \frac{(-1)^k k!}{z^{k+1}}\Bigr)$$
  via `Complex.expIntegralE1`; and at $z = 0$, $\Gamma(a, 0) = \Gamma(a)$ for $\mathrm{Re}(a) > 0$
  and $0$ otherwise.
- **Special values and recurrence**: `Complex.incompleteGamma_zero_left`
  ($\Gamma(0, z) = E_1(z)$),
  `Complex.incompleteGamma_one_left` ($\Gamma(1, z) = e^{-z}$),
  `Complex.incompleteGamma_nat_add_one` (Erlang series), and the global recurrence
  `Complex.incompleteGamma_add_one`:
  $\Gamma(a + 1, z) = a\,\Gamma(a, z) + z^a e^{-z}$ for all $a \in \mathbb{C}$ and $z \ne 0$.
- **Real specialization and right-half-plane Laplace integral**: compatibility with
  `PaperLib.IncompleteGamma.upperIncompleteGamma` and `Real.upperIncompleteGamma` for $x > 0$
  (and $x \ge 0$), and analytic continuation of the scaled Laplace tail integral
  $$\Gamma(a, z) = z^a \int_1^\infty t^{a-1} e^{-z t}\,dt \qquad (\mathrm{Re}(z) > 0)$$
  for every $a \in \mathbb{C}$.
- **Analyticity in both variables**: holomorphicity in $z$ on `Complex.slitPlane` with derivative
  $-z^{a-1} e^{-z}$, and entirety in $a \in \mathbb{C}$ for every fixed $z \ne 0$ via removal of
  the apparent singularities at $a \in \{0, -1, -2, \dots\}$.
- **Universal-cover monodromy (DLMF 8.2.9--8.2.10)**: `Complex.lowerIncompleteGammaLog` and
  `Complex.incompleteGammaLog`, shifting by $2\pi i m$ ($m \in \mathbb{Z}$) on the universal
  logarithmic cover $z = e^w$.

## Main declarations

- `Complex.incompleteGamma`, `Complex.incompleteGamma_def`,
  `Complex.incompleteGamma_eq_upperIncompleteGamma_of_mem_slitPlane`,
  `Complex.incompleteGamma_zero_right_eq_upperIncompleteGamma`,
  `Complex.incompleteGamma_zero_right_of_re_pos`,
  `Complex.incompleteGamma_zero_right_of_re_nonpos`,
  `Complex.incompleteGamma_of_ne_neg_nat`, `Complex.incompleteGamma_neg_nat`.
- `Complex.incompleteGamma_zero_left`, `Complex.incompleteGamma_one_left`,
  `Complex.incompleteGamma_nat_add_one`, `Complex.incompleteGamma_add_one`.
- `Complex.incompleteGamma_eq_upperIncompleteGamma`, `Complex.incompleteGamma_ofReal_eq`.
- `PaperLib.IncompleteGamma.integrableOn_cpow_mul_exp_neg_mul_Ioi_one`,
  `Complex.incompleteGamma_eq_cpow_mul_integral`.
- `Complex.hasDerivAt_incompleteGamma_right`, `Complex.differentiableOn_incompleteGamma_right`.
- `Complex.differentiable_incompleteGamma_left`, `Complex.analyticOnNhd_incompleteGamma_left`.
- `Complex.lowerIncompleteGammaLog`, `Complex.lowerIncompleteGammaLog_def`,
  `Complex.incompleteGammaLog`, `Complex.incompleteGammaLog_def`,
  `Complex.lowerIncompleteGammaLog_add_two_pi_I_mul`,
  `Complex.incompleteGammaLog_add_two_pi_I_mul`, `Complex.incompleteGammaLog_log_eq`.
- Concrete witnesses: `Complex.incompleteGamma_one_one`, `Complex.incompleteGamma_zero_I`,
  `Complex.incompleteGamma_neg_one_one`, `Complex.incompleteGamma_two_one`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Complex

/-! ### Definition and Branch Evaluations -/

private noncomputable def incompleteGammaCont (a z : ℂ) : ℂ :=
  @ite ℂ (z = 0) (Classical.propDecidable _)
    (@ite ℂ (0 < a.re) (Classical.propDecidable _) (Complex.Gamma a) 0)
    (@dite ℂ (∃ n : ℕ, a = -(n : ℂ)) (Classical.propDecidable _)
      (fun h ↦
        let n := Classical.choose h
        (-1 : ℂ) ^ n / (n.factorial : ℂ) *
          (Complex.expIntegralE1 z -
            Complex.exp (-z) *
              ∑ k ∈ Finset.range n, (-1 : ℂ) ^ k * (k.factorial : ℂ) / z ^ (k + 1)))
      (fun _ ↦ Complex.Gamma a * (1 - z ^ a * Complex.tricomiIncompleteGamma a z)))

private lemma incompleteGammaCont_zero_right_of_re_pos {a : ℂ} (ha : 0 < a.re) :
    incompleteGammaCont a 0 = Complex.Gamma a := by
  rw [incompleteGammaCont,
    (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr (fun h ↦ absurd rfl h),
    (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr (fun h ↦ absurd ha h)]

private lemma incompleteGammaCont_zero_right_of_re_nonpos {a : ℂ} (ha : a.re ≤ 0) :
    incompleteGammaCont a 0 = 0 := by
  rw [incompleteGammaCont,
    (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr (fun h ↦ absurd rfl h),
    (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr
      (fun h ↦ absurd h (not_lt.mpr ha))]

private lemma incompleteGammaCont_of_ne_neg_nat {a z : ℂ} (hz : z ≠ 0)
    (ha : ∀ n : ℕ, a ≠ -(n : ℂ)) :
    incompleteGammaCont a z =
      Complex.Gamma a * (1 - z ^ a * Complex.tricomiIncompleteGamma a z) := by
  rw [incompleteGammaCont,
    (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr (fun h ↦ absurd h hz),
    (@dite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr
      (fun ⟨n, hn⟩ ↦ absurd hn (ha n))]

private lemma incompleteGammaCont_neg_nat (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    incompleteGammaCont (-(n : ℂ)) z =
      (-1 : ℂ) ^ n / (n.factorial : ℂ) *
        (Complex.expIntegralE1 z -
          Complex.exp (-z) *
            ∑ k ∈ Finset.range n, (-1 : ℂ) ^ k * (k.factorial : ℂ) / z ^ (k + 1)) := by
  have hex : ∃ m : ℕ, -(n : ℂ) = -(m : ℂ) := ⟨n, rfl⟩
  rw [incompleteGammaCont,
    (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr (fun h ↦ absurd h hz),
    dite_eq_left hex]
  have hm : Classical.choose hex = n :=
    Nat.cast_injective (neg_inj.mp (Classical.choose_spec hex).symm)
  rw [hm]

private lemma incompleteGammaCont_zero_left {z : ℂ} (hz : z ≠ 0) :
    incompleteGammaCont 0 z = Complex.expIntegralE1 z := by
  simpa using incompleteGammaCont_neg_nat 0 hz

private lemma incompleteGammaCont_one_left (z : ℂ) :
    incompleteGammaCont 1 z = Complex.exp (-z) := by
  by_cases hz : z = 0
  · subst hz
    rw [incompleteGammaCont_zero_right_of_re_pos (by simp), Complex.Gamma_one, neg_zero,
      Complex.exp_zero]
  · have ha : ∀ n : ℕ, (1 : ℂ) ≠ -(n : ℂ) := fun n hn ↦ by
      have hre := congr_arg Complex.re hn
      simp only [one_re, neg_re, natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [incompleteGammaCont_of_ne_neg_nat hz ha, Complex.Gamma_one, one_mul, Complex.cpow_one,
      Complex.tricomiIncompleteGamma_one_left hz]
    field_simp [hz]
    ring

private lemma incompleteGammaCont_add_one (a : ℂ) {z : ℂ} (hz : z ≠ 0) :
    incompleteGammaCont (a + 1) z =
      a * incompleteGammaCont a z + z ^ a * Complex.exp (-z) := by
  by_cases ha : ∃ n : ℕ, a = -(n : ℂ)
  · rcases ha with ⟨n, rfl⟩
    cases n with
    | zero =>
      rw [Nat.cast_zero, neg_zero, zero_add, zero_mul, zero_add, incompleteGammaCont_one_left,
        Complex.cpow_zero, one_mul]
    | succ k =>
      have hsucc : -((k + 1 : ℕ) : ℂ) + 1 = -(k : ℂ) := by push_cast; ring
      rw [hsucc, incompleteGammaCont_neg_nat k hz, incompleteGammaCont_neg_nat (k + 1) hz]
      have hk_fac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hk1_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hpow_neg : z ^ (-((k + 1 : ℕ) : ℂ)) = (z ^ (k + 1))⁻¹ := by
        rw [Complex.cpow_neg, Complex.cpow_natCast]
      have hsign : (-1 : ℂ) ^ (k + 1) = -((-1 : ℂ) ^ k) := by rw [pow_succ']; ring
      have hfac : ((k + 1).factorial : ℂ) = ((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
        rw [← mul_pow, show (-1 : ℂ) * (-1 : ℂ) = 1 by ring, one_pow]
      rw [Finset.sum_range_succ, hpow_neg, hsign, hfac]
      set S : ℂ :=
        ∑ x ∈ Finset.range k, (-1 : ℂ) ^ x * (x.factorial : ℂ) / z ^ (x + 1)
      have hcoeff :
          (-((k + 1 : ℕ) : ℂ)) * (-((-1 : ℂ) ^ k) / (((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ))) =
            (-1 : ℂ) ^ k / (k.factorial : ℂ) := by
        field_simp [hk1_ne, hk_fac]
      rw [← mul_assoc (-((k + 1 : ℕ) : ℂ)), hcoeff]
      calc
        (-1 : ℂ) ^ k / (k.factorial : ℂ) * (Complex.expIntegralE1 z - Complex.exp (-z) * S)
          = (-1 : ℂ) ^ k / (k.factorial : ℂ) *
              (Complex.expIntegralE1 z -
                Complex.exp (-z) * (S + (-1 : ℂ) ^ k * (k.factorial : ℂ) / z ^ (k + 1))) +
              ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * ((k.factorial : ℂ) / (k.factorial : ℂ)) *
                ((z ^ (k + 1))⁻¹ * Complex.exp (-z)) := by
            ring
        _ = (-1 : ℂ) ^ k / (k.factorial : ℂ) *
              (Complex.expIntegralE1 z -
                Complex.exp (-z) * (S + (-1 : ℂ) ^ k * (k.factorial : ℂ) / z ^ (k + 1))) +
              (z ^ (k + 1))⁻¹ * Complex.exp (-z) := by
            rw [hsq, div_self hk_fac, one_mul, one_mul]
  · have ha' : ∀ n : ℕ, a ≠ -(n : ℂ) := fun n hn ↦ ha ⟨n, hn⟩
    have ha1 : ∀ m : ℕ, a + 1 ≠ -(m : ℂ) := fun m hm ↦
      ha' (m + 1) (by push_cast; linear_combination hm)
    have ha0 : a ≠ 0 := by simpa using ha' 0
    have hG1 : Complex.Gamma (a + 1) ≠ 0 := Complex.Gamma_ne_zero ha1
    rw [incompleteGammaCont_of_ne_neg_nat hz ha1, incompleteGammaCont_of_ne_neg_nat hz ha']
    have hT := Complex.tricomiIncompleteGamma_eq_mul_tricomiIncompleteGamma_add_one a z
    have hrec : z * Complex.tricomiIncompleteGamma (a + 1) z =
        Complex.tricomiIncompleteGamma a z - Complex.exp (-z) / Complex.Gamma (a + 1) := by
      linear_combination -hT
    calc
      Complex.Gamma (a + 1) * (1 - z ^ (a + 1) * Complex.tricomiIncompleteGamma (a + 1) z)
        = Complex.Gamma (a + 1) -
            Complex.Gamma (a + 1) * z ^ a * (z * Complex.tricomiIncompleteGamma (a + 1) z) := by
          rw [Complex.cpow_add a 1 hz, Complex.cpow_one]; ring
      _ = Complex.Gamma (a + 1) -
            Complex.Gamma (a + 1) * z ^ a *
              (Complex.tricomiIncompleteGamma a z -
                Complex.exp (-z) / Complex.Gamma (a + 1)) := by
          rw [hrec]
      _ = Complex.Gamma (a + 1) * (1 - z ^ a * Complex.tricomiIncompleteGamma a z) +
            z ^ a * Complex.exp (-z) := by
          field_simp [hG1]
          ring
      _ = a * (Complex.Gamma a * (1 - z ^ a * Complex.tricomiIncompleteGamma a z)) +
            z ^ a * Complex.exp (-z) := by
          rw [Complex.Gamma_add_one a ha0]; ring

private lemma isOpen_ne_neg_nat : IsOpen {a : ℂ | ∀ n : ℕ, a ≠ -(n : ℂ)} := by
  rw [isOpen_iff_mem_nhds]
  intro a ha
  obtain ⟨N, hN⟩ := exists_nat_gt (-a.re)
  let V : Set ℂ := {w : ℂ | -(N : ℝ) < w.re} ∩ ⋂ n ∈ Finset.range N, {w : ℂ | w ≠ -(n : ℂ)}
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_biInter_finset fun n _ ↦ isOpen_ne)
  have haV : a ∈ V := by
    refine ⟨by simpa [neg_lt] using hN, ?_⟩
    simp only [mem_iInter, mem_ofPred_eq]
    intro n _
    exact ha n
  refine mem_nhds_iff.mpr ⟨V, ?_, hV_open, haV⟩
  intro w hw m hm
  rcases lt_or_ge m N with hm_lt | hm_ge
  · have hneq := mem_iInter.mp hw.2 m
    simp only [mem_iInter, Finset.mem_range, mem_ofPred_eq] at hneq
    exact hneq hm_lt hm
  · have hre : -(N : ℝ) < w.re := hw.1
    rw [hm, neg_re, natCast_re] at hre
    have hle : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm_ge
    linarith

private lemma differentiableAt_incompleteGammaCont_left_of_ne_neg_nat {a z : ℂ} (hz : z ≠ 0)
    (ha : ∀ n : ℕ, a ≠ -(n : ℂ)) :
    DifferentiableAt ℂ (fun w : ℂ ↦ incompleteGammaCont w z) a := by
  have hev : (fun w : ℂ ↦ incompleteGammaCont w z) =ᶠ[𝓝 a]
      fun w : ℂ ↦ Complex.Gamma w * (1 - z ^ w * Complex.tricomiIncompleteGamma w z) := by
    filter_upwards [isOpen_ne_neg_nat.mem_nhds ha] with w hw
    exact incompleteGammaCont_of_ne_neg_nat hz hw
  have hG : DifferentiableAt ℂ Complex.Gamma a := Complex.differentiableAt_Gamma a ha
  have hcpow : DifferentiableAt ℂ (fun w : ℂ ↦ z ^ w) a :=
    ((Complex.hasStrictDerivAt_const_cpow (Or.inl hz)).hasDerivAt).differentiableAt
  have hT : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.tricomiIncompleteGamma w z) a :=
    Complex.differentiable_tricomiIncompleteGamma_left z a
  exact (hG.fun_mul
    ((differentiableAt_const (1 : ℂ)).fun_sub (hcpow.fun_mul hT))).congr_of_eventuallyEq hev

private lemma tendsto_incompleteGammaCont_left_zero {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun a : ℂ ↦ incompleteGammaCont a z) (𝓝[≠] 0) (𝓝 (incompleteGammaCont 0 z)) := by
  rw [incompleteGammaCont_zero_left hz, Complex.expIntegralE1_eq_tsum]
  have hGamma_slope :
      Tendsto (fun a : ℂ ↦ (Complex.Gamma (a + 1) - 1) / a) (𝓝[≠] 0)
        (𝓝 (-(Real.eulerMascheroniConstant : ℂ))) := by
    have hd : HasDerivAt (fun a : ℂ ↦ Complex.Gamma (a + 1))
        (-(Real.eulerMascheroniConstant : ℂ)) 0 := by
      have hG1 :
          HasDerivAt Complex.Gamma (-(Real.eulerMascheroniConstant : ℂ)) ((0 : ℂ) + 1) := by
        simpa [zero_add] using Complex.hasDerivAt_Gamma_one
      have hcomp := (hG1.comp 0 ((hasDerivAt_id (0 : ℂ)).add_const 1)).congr_deriv (mul_one _)
      convert hcomp using 1; rfl
    have hsl := hasDerivAt_iff_tendsto_slope_zero.mp hd
    refine hsl.congr' (Eventually.of_forall fun a ↦ ?_)
    simp [zero_add, Complex.Gamma_one, smul_eq_mul, div_eq_inv_mul]
  have hcpow_slope :
      Tendsto (fun a : ℂ ↦ (z ^ a - 1) / a) (𝓝[≠] 0) (𝓝 (Complex.log z)) := by
    have hd : HasDerivAt (fun a : ℂ ↦ z ^ a) (Complex.log z) 0 := by
      have h0 := (Complex.hasStrictDerivAt_const_cpow (x := z) (y := 0) (Or.inl hz)).hasDerivAt
      simpa [Complex.cpow_zero] using h0
    have hsl := hasDerivAt_iff_tendsto_slope_zero.mp hd
    refine hsl.congr' (Eventually.of_forall fun a ↦ ?_)
    simp [zero_add, Complex.cpow_zero, smul_eq_mul, div_eq_inv_mul]
  have hcpow_tend : Tendsto (fun a : ℂ ↦ z ^ a) (𝓝[≠] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun a : ℂ ↦ z ^ a) 0 :=
      ((Complex.hasStrictDerivAt_const_cpow (x := z) (y := 0)
        (Or.inl hz)).hasDerivAt).continuousAt
    simpa [Complex.cpow_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  let F : ℕ → ℂ → ℂ := fun m a ↦
    (-z) ^ (m + 1) / (((m + 1).factorial : ℂ) * (a + ((m + 1 : ℕ) : ℂ)))
  have hF_cont : ∀ m : ℕ, ContinuousOn (F m) (Metric.ball (0 : ℂ) (1 / 2)) := by
    intro m
    refine ContinuousOn.div continuousOn_const ?_ fun a ha ↦ ?_
    · exact continuousOn_const.mul (continuousOn_id.add continuousOn_const)
    · have hfac : ((m + 1).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
      have ha_norm : ‖a‖ < 1 / 2 := by simpa using Metric.mem_ball.mp ha
      have hden_ne : a + ((m + 1 : ℕ) : ℂ) ≠ 0 := by
        intro heq
        have h1 : ((m + 1 : ℕ) : ℂ) = -a := by linear_combination heq
        have hnorm := congr_arg norm h1
        rw [norm_neg, Complex.norm_natCast] at hnorm
        have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        linarith only [ha_norm, hnorm, hm1]
      exact mul_ne_zero hfac hden_ne
  let u : ℕ → ℝ := fun m ↦ 2 * ‖z‖ ^ (m + 1) / ((m + 1).factorial : ℝ)
  have hu_sum : Summable u := by
    have hshift : Summable (fun m : ℕ ↦ ‖z‖ ^ (m + 1) / ((m + 1).factorial : ℝ)) :=
      (Real.summable_pow_div_factorial ‖z‖).comp_injective Nat.succ_injective
    simpa [u, mul_div_assoc] using hshift.mul_left 2
  have hF_bound : ∀ m a, a ∈ Metric.ball (0 : ℂ) (1 / 2) → ‖F m a‖ ≤ u m := by
    intro m a ha
    have ha_norm : ‖a‖ < 1 / 2 := by simpa using Metric.mem_ball.mp ha
    have hden : (1 / 2 : ℝ) ≤ ‖a + ((m + 1 : ℕ) : ℂ)‖ := by
      have h1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
      have htri : ‖((m + 1 : ℕ) : ℂ)‖ ≤ ‖a + ((m + 1 : ℕ) : ℂ)‖ + ‖a‖ := by
        calc
          ‖((m + 1 : ℕ) : ℂ)‖ = ‖(a + ((m + 1 : ℕ) : ℂ)) - a‖ := by ring_nf
          _ ≤ ‖a + ((m + 1 : ℕ) : ℂ)‖ + ‖a‖ := norm_sub_le _ _
      rw [Complex.norm_natCast] at htri
      linarith
    dsimp only [F, u]
    rw [norm_div, norm_pow, norm_neg, norm_mul, Complex.norm_natCast, div_eq_mul_inv,
      mul_comm 2 (‖z‖ ^ (m + 1)), mul_div_assoc, mul_inv_rev, mul_comm (‖a + _‖⁻¹)]
    calc
      ‖z‖ ^ (m + 1) * (((m + 1).factorial : ℝ)⁻¹ * ‖a + ((m + 1 : ℕ) : ℂ)‖⁻¹)
        ≤ ‖z‖ ^ (m + 1) * (((m + 1).factorial : ℝ)⁻¹ * 2) := by
          gcongr
          rw [inv_le_iff_one_le_mul₀ (by linarith)]
          linarith
      _ = ‖z‖ ^ (m + 1) * (2 / ((m + 1).factorial : ℝ)) := by ring
  have hg_cont : ContinuousOn (fun a : ℂ ↦ ∑' m : ℕ, F m a) (Metric.ball (0 : ℂ) (1 / 2)) :=
    continuousOn_tsum hF_cont hu_sum hF_bound
  have hg_tend :
      Tendsto (fun a : ℂ ↦ ∑' m : ℕ, F m a) (𝓝[≠] 0) (𝓝 (∑' m : ℕ, F m 0)) := by
    have hca : ContinuousAt (fun a : ℂ ↦ ∑' m : ℕ, F m a) 0 :=
      hg_cont.continuousAt (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
    exact hca.tendsto.mono_left nhdsWithin_le_nhds
  have hsum_lim :
      Tendsto
        (fun a : ℂ ↦ (Complex.Gamma (a + 1) - 1) / a - (z ^ a - 1) / a -
          z ^ a * ∑' m : ℕ, F m a)
        (𝓝[≠] 0)
        (𝓝 (-(Real.eulerMascheroniConstant : ℂ) - Complex.log z - 1 * ∑' m : ℕ, F m 0)) :=
    (hGamma_slope.sub hcpow_slope).sub (hcpow_tend.mul hg_tend)
  have hlim_eq :
      -(Real.eulerMascheroniConstant : ℂ) - Complex.log z - 1 * ∑' m : ℕ, F m 0 =
        -(Real.eulerMascheroniConstant : ℂ) - Complex.log z +
          ∑' n : ℕ, (-1 : ℂ) ^ n * z ^ (n + 1) /
            (((n + 1 : ℕ) : ℂ) * ((n + 1).factorial : ℂ)) := by
    rw [one_mul, sub_eq_add_neg, ← tsum_neg]
    congr 1
    refine tsum_congr fun n ↦ ?_
    dsimp only [F]
    rw [zero_add, neg_pow, pow_succ, show (-1 : ℂ) ^ n * (-1 : ℂ) = -((-1 : ℂ) ^ n) by ring]
    ring
  rw [← hlim_eq]
  refine hsum_lim.congr' ?_
  have hmem : (Metric.ball (0 : ℂ) (1 / 2) ∩ {0}ᶜ) ∈ 𝓝[≠] (0 : ℂ) :=
    inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)))
      self_mem_nhdsWithin
  filter_upwards [hmem] with a ha
  have ha0 : a ≠ 0 := by simpa using ha.2
  have ha_ball : ‖a‖ < 1 / 2 := by simpa using Metric.mem_ball.mp ha.1
  have ha_ne : ∀ n : ℕ, a ≠ -(n : ℂ) := by
    intro n hn
    cases n with
    | zero => exact ha0 (by simpa using hn)
    | succ k =>
      have hnorm := congr_arg norm hn
      rw [norm_neg, Complex.norm_natCast] at hnorm
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      linarith only [ha_ball, hnorm, hk1]
  have hG_ne : Complex.Gamma a ≠ 0 := Complex.Gamma_ne_zero ha_ne
  have hT := Complex.hasSum_tricomiIncompleteGamma_of_ne_neg_natCast ha_ne z
  have hT_mul := hT.mul_left (Complex.Gamma a)
  have hsum_full :
      HasSum (fun k : ℕ ↦ (-z) ^ k / ((k.factorial : ℂ) * (a + (k : ℂ))))
        (Complex.Gamma a * Complex.tricomiIncompleteGamma a z) := by
    refine hT_mul.congr_fun fun k ↦ ?_
    rw [← mul_assoc, mul_inv_cancel₀ hG_ne, one_mul]
  have hsplit := hsum_full.summable.tsum_eq_zero_add
  rw [hsum_full.tsum_eq] at hsplit
  have hterm0 : (-z) ^ 0 / (((0 : ℕ).factorial : ℂ) * (a + ((0 : ℕ) : ℂ))) = a⁻¹ := by
    simp
  rw [hterm0] at hsplit
  have htail_eq :
      (∑' k : ℕ, (-z) ^ (k + 1) / (((k + 1).factorial : ℂ) * (a + ((k + 1 : ℕ) : ℂ)))) =
        ∑' m : ℕ, F m a := rfl
  rw [htail_eq] at hsplit
  rw [incompleteGammaCont_of_ne_neg_nat hz ha_ne, mul_sub, mul_one,
    show Complex.Gamma a * (z ^ a * Complex.tricomiIncompleteGamma a z) =
      z ^ a * (Complex.Gamma a * Complex.tricomiIncompleteGamma a z) by ring,
    hsplit, Complex.Gamma_add_one a ha0]
  field_simp [ha0]
  ring

private lemma differentiableAt_incompleteGammaCont_left_neg_nat (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ (fun a : ℂ ↦ incompleteGammaCont a z) (-(n : ℂ)) := by
  induction n with
  | zero =>
    have hcont : ContinuousAt (fun a : ℂ ↦ incompleteGammaCont a z) 0 :=
      continuousWithinAt_compl_self.mp (tendsto_incompleteGammaCont_left_zero hz)
    have hdiff : DifferentiableOn ℂ (fun a : ℂ ↦ incompleteGammaCont a z)
        (Metric.ball (0 : ℂ) 1 \ {0}) := by
      intro a ha
      have ha0 : a ≠ 0 := by simpa using ha.2
      have ha_ball : ‖a‖ < 1 := by simpa using Metric.mem_ball.mp ha.1
      have ha_ne : ∀ m : ℕ, a ≠ -(m : ℂ) := fun m hm ↦ by
        cases m with
        | zero => exact ha0 (by simpa using hm)
        | succ k =>
          have hnorm := congr_arg norm hm
          rw [norm_neg, Complex.norm_natCast] at hnorm
          have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          linarith only [ha_ball, hnorm, hk1]
      exact (differentiableAt_incompleteGammaCont_left_of_ne_neg_nat
        hz ha_ne).differentiableWithinAt
    have hd_ball := (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)).mp ⟨hdiff, hcont⟩
    simpa using hd_ball.differentiableAt (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)
  | succ k ih =>
    have hk1 : -((k + 1 : ℕ) : ℂ) ≠ 0 :=
      neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
    have hsucc : -((k + 1 : ℕ) : ℂ) + 1 = -(k : ℂ) := by push_cast; ring
    have hev : (fun a : ℂ ↦ incompleteGammaCont a z) =ᶠ[𝓝 (-((k + 1 : ℕ) : ℂ))]
        fun a : ℂ ↦ (incompleteGammaCont (a + 1) z - z ^ a * Complex.exp (-z)) / a := by
      filter_upwards [isOpen_ne.mem_nhds hk1] with a (ha0 : a ≠ 0)
      have hrec := incompleteGammaCont_add_one a hz
      rw [hrec, add_sub_cancel_right, mul_div_cancel_left₀ _ ha0]
    have hshift : DifferentiableAt ℂ (fun a : ℂ ↦ incompleteGammaCont (a + 1) z)
        (-((k + 1 : ℕ) : ℂ)) := by
      have hid : DifferentiableAt ℂ (fun a : ℂ ↦ a + 1) (-((k + 1 : ℕ) : ℂ)) :=
        differentiableAt_id.add_const 1
      have hih : DifferentiableAt ℂ (fun a : ℂ ↦ incompleteGammaCont a z)
          (-((k + 1 : ℕ) : ℂ) + 1) := by
        simpa [hsucc] using ih
      exact hih.comp (-((k + 1 : ℕ) : ℂ)) hid
    have hcpow : DifferentiableAt ℂ (fun a : ℂ ↦ z ^ a * Complex.exp (-z))
        (-((k + 1 : ℕ) : ℂ)) :=
      (((Complex.hasStrictDerivAt_const_cpow
        (Or.inl hz)).hasDerivAt).differentiableAt).mul_const _
    exact ((hshift.fun_sub hcpow).fun_div differentiableAt_id hk1).congr_of_eventuallyEq hev

private lemma differentiable_incompleteGammaCont_left {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ (fun a : ℂ ↦ incompleteGammaCont a z) := by
  intro a
  by_cases ha : ∃ n : ℕ, a = -(n : ℂ)
  · rcases ha with ⟨n, rfl⟩
    exact differentiableAt_incompleteGammaCont_left_neg_nat n hz
  · exact differentiableAt_incompleteGammaCont_left_of_ne_neg_nat hz (fun n hn ↦ ha ⟨n, hn⟩)

private lemma incompleteGammaCont_eq_upperIncompleteGamma_zero (a : ℂ) :
    incompleteGammaCont a 0 = Complex.upperIncompleteGamma a 0 := by
  by_cases ha : 0 < a.re
  · rw [incompleteGammaCont_zero_right_of_re_pos ha, Complex.upperIncompleteGamma_zero_right ha]
  · have ha' : a.re ≤ 0 := not_lt.mp ha
    have h0 := Complex.upperIncompleteGamma_ofReal a 0
    simp only [ofReal_zero] at h0
    rw [incompleteGammaCont_zero_right_of_re_nonpos ha', h0,
      integral_undef (Complex.not_integrableOn_cpow_mul_exp_neg_Ioi_zero ha')]

private lemma incompleteGammaCont_eq_upperIncompleteGamma_of_mem_slitPlane {a z : ℂ}
    (hz : z ∈ slitPlane) :
    incompleteGammaCont a z = Complex.upperIncompleteGamma a z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hne : ∀ {w : ℂ}, (∀ n : ℕ, w ≠ -(n : ℂ)) →
      incompleteGammaCont w z = Complex.upperIncompleteGamma w z := by
    intro w hw
    have hG : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero hw
    have hreg := Complex.regularizedUpperGamma_eq_one_sub w hz
    rw [Complex.regularizedUpperGamma_def,
      Complex.slitUpperIncompleteGamma_eq_upperIncompleteGamma] at hreg
    have hmul := congrArg (Complex.Gamma w * ·) hreg
    rw [mul_div_cancel₀ _ hG] at hmul
    rw [incompleteGammaCont_of_ne_neg_nat hz0 hw, hmul]
  by_cases ha : ∃ n : ℕ, a = -(n : ℂ)
  · rcases ha with ⟨n, rfl⟩
    let seq : ℕ → ℂ := fun k ↦ -(n : ℂ) + ((((k : ℝ) + 2)⁻¹ : ℝ) : ℂ)
    have hseq_ne : ∀ k m : ℕ, seq k ≠ -(m : ℂ) := fun k m heq ↦ by
      have hre := congrArg Complex.re heq
      simp only [seq, add_re, neg_re, natCast_re, ofReal_re] at hre
      have h0 : 0 < ((k : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity)
      have h1 : ((k : ℝ) + 2)⁻¹ < 1 :=
        inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hint : ((n : ℝ) - (m : ℝ)) = ((k : ℝ) + 2)⁻¹ := by linarith
      have : ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ)) = ((k : ℝ) + 2)⁻¹ := by push_cast; exact hint
      rcases Int.lt_or_le ((n : ℤ) - (m : ℤ)) 1 with hlt | hge
      · have hle : ((n : ℤ) - (m : ℤ)) ≤ 0 := by omega
        have hle0 : (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hle
        linarith
      · have hge1 : (1 : ℝ) ≤ (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) := by exact_mod_cast hge
        linarith
    have hseq_lim : Tendsto seq atTop (𝓝 (-(n : ℂ))) := by
      have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [seq] using tendsto_const_nhds.add (continuous_ofReal.continuousAt.tendsto.comp h0)
    have hcontL : Continuous (fun w : ℂ ↦ incompleteGammaCont w z) :=
      (differentiable_incompleteGammaCont_left hz0).continuous
    have hcontR : Continuous (fun w : ℂ ↦ Complex.upperIncompleteGamma w z) :=
      (Complex.differentiable_upperIncompleteGamma_left hz).continuous
    refine tendsto_nhds_unique (hcontL.continuousAt.tendsto.comp hseq_lim) ?_
    refine (hcontR.continuousAt.tendsto.comp hseq_lim).congr' (Eventually.of_forall fun k ↦ ?_)
    exact (hne (hseq_ne k)).symm
  · exact hne (fun n hn ↦ ha ⟨n, hn⟩)

section Definition

/-- The complex upper incomplete Gamma function $\Gamma(a, z)$ backed by
`TauCeti`'s `Complex.upperIncompleteGamma` on `{0} ∪ Complex.slitPlane` and analytically
continued to $(-\infty, 0)$ via Tricomi's entire function and `Complex.expIntegralE1`. -/
noncomputable def incompleteGamma (a z : ℂ) : ℂ :=
  @ite ℂ (z = 0 ∨ z ∈ Complex.slitPlane) (Classical.propDecidable _)
    (Complex.upperIncompleteGamma a z)
    (incompleteGammaCont a z)

private lemma incompleteGamma_eq_cont (a z : ℂ) :
    incompleteGamma a z = incompleteGammaCont a z := by
  rw [incompleteGamma]
  split_ifs with hz
  · rcases hz with rfl | hz_slit
    · exact (incompleteGammaCont_eq_upperIncompleteGamma_zero a).symm
    · exact (incompleteGammaCont_eq_upperIncompleteGamma_of_mem_slitPlane hz_slit).symm
  · rfl

/-- Identification of `Complex.incompleteGamma` with `TauCeti`'s `Complex.upperIncompleteGamma` on
`Complex.slitPlane`. -/
theorem incompleteGamma_eq_upperIncompleteGamma_of_mem_slitPlane {a z : ℂ} (hz : z ∈ slitPlane) :
    incompleteGamma a z = Complex.upperIncompleteGamma a z := by
  simp [incompleteGamma, hz]

/-- Identification of `Complex.incompleteGamma` with `TauCeti`'s `Complex.upperIncompleteGamma` at
`z = 0`. -/
theorem incompleteGamma_zero_right_eq_upperIncompleteGamma (a : ℂ) :
    incompleteGamma a 0 = Complex.upperIncompleteGamma a 0 := by
  simp [incompleteGamma]

/-- Definitional unfolding lemma for `Complex.incompleteGamma`. -/
theorem incompleteGamma_def (a z : ℂ) :
    incompleteGamma a z =
      @ite ℂ (z = 0) (Classical.propDecidable _)
        (@ite ℂ (0 < a.re) (Classical.propDecidable _) (Complex.Gamma a) 0)
        (@dite ℂ (∃ n : ℕ, a = -(n : ℂ)) (Classical.propDecidable _)
          (fun h ↦
            let n := Classical.choose h
            (-1 : ℂ) ^ n / (n.factorial : ℂ) *
              (Complex.expIntegralE1 z -
                Complex.exp (-z) *
                  ∑ k ∈ Finset.range n, (-1 : ℂ) ^ k * (k.factorial : ℂ) / z ^ (k + 1)))
          (fun _ ↦ Complex.Gamma a * (1 - z ^ a * Complex.tricomiIncompleteGamma a z))) :=
  incompleteGamma_eq_cont a z

end Definition

/-- At `z = 0` with `0 < a.re`, `incompleteGamma a 0 = Complex.Gamma a`. -/
@[simp, grind =]
theorem incompleteGamma_zero_right_of_re_pos {a : ℂ} (ha : 0 < a.re) :
    incompleteGamma a 0 = Complex.Gamma a := by
  rw [incompleteGamma_eq_cont]
  exact incompleteGammaCont_zero_right_of_re_pos ha

/-- At `z = 0` with `a.re ≤ 0`, `incompleteGamma a 0 = 0`. -/
@[simp, grind =]
theorem incompleteGamma_zero_right_of_re_nonpos {a : ℂ} (ha : a.re ≤ 0) :
    incompleteGamma a 0 = 0 := by
  rw [incompleteGamma_eq_cont]
  exact incompleteGammaCont_zero_right_of_re_nonpos ha

/-- Away from `z = 0` and nonpositive integer orders,
$\Gamma(a, z) = \Gamma(a)\bigl(1 - z^a \gamma^*(a, z)\bigr)$. -/
theorem incompleteGamma_of_ne_neg_nat {a z : ℂ} (hz : z ≠ 0) (ha : ∀ n : ℕ, a ≠ -(n : ℂ)) :
    incompleteGamma a z = Complex.Gamma a * (1 - z ^ a * Complex.tricomiIncompleteGamma a z) := by
  rw [incompleteGamma_eq_cont]
  exact incompleteGammaCont_of_ne_neg_nat hz ha

/-- At a nonpositive integer order `a = -n` and `z ≠ 0`,
$$\Gamma(-n, z) = \frac{(-1)^n}{n!} \Bigl(E_1(z) - e^{-z}\sum_{k=0}^{n-1}
  \frac{(-1)^k k!}{z^{k+1}}\Bigr).$$ -/
theorem incompleteGamma_neg_nat (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    incompleteGamma (-(n : ℂ)) z =
      (-1 : ℂ) ^ n / (n.factorial : ℂ) *
        (Complex.expIntegralE1 z -
          Complex.exp (-z) *
            ∑ k ∈ Finset.range n, (-1 : ℂ) ^ k * (k.factorial : ℂ) / z ^ (k + 1)) := by
  rw [incompleteGamma_eq_cont]
  exact incompleteGammaCont_neg_nat n hz

/-! ### Special Values and Functional Recurrence -/

/-- At order `a = 0` and `z ≠ 0`, `incompleteGamma 0 z = Complex.expIntegralE1 z`. -/
@[simp, grind =]
theorem incompleteGamma_zero_left {z : ℂ} (hz : z ≠ 0) :
    incompleteGamma 0 z = Complex.expIntegralE1 z := by
  rw [incompleteGamma_eq_cont]
  exact incompleteGammaCont_zero_left hz

/-- At order `a = 1`, `incompleteGamma 1 z = Complex.exp (-z)` for every `z : ℂ`. -/
@[simp, grind =]
theorem incompleteGamma_one_left (z : ℂ) : incompleteGamma 1 z = Complex.exp (-z) := by
  rw [incompleteGamma_eq_cont]
  exact incompleteGammaCont_one_left z

/-- Global functional recurrence $\Gamma(a + 1, z) = a\,\Gamma(a, z) + z^a e^{-z}$ for every
`a : ℂ` and `z ≠ 0`. -/
theorem incompleteGamma_add_one (a : ℂ) {z : ℂ} (hz : z ≠ 0) :
    incompleteGamma (a + 1) z = a * incompleteGamma a z + z ^ a * Complex.exp (-z) := by
  rw [incompleteGamma_eq_cont, incompleteGamma_eq_cont]
  exact incompleteGammaCont_add_one a hz

/-- Erlang polynomial closed form for nonnegative integer order `n + 1` and all `z : ℂ`:
$$\Gamma(n + 1, z) = n!\, e^{-z} \sum_{k=0}^{n} \frac{z^k}{k!}.$$ -/
theorem incompleteGamma_nat_add_one (n : ℕ) (z : ℂ) :
    incompleteGamma (n + 1 : ℂ) z =
      (n.factorial : ℂ) * Complex.exp (-z) *
        ∑ k ∈ Finset.range (n + 1), z ^ k / (k.factorial : ℂ) := by
  by_cases hz : z = 0
  · subst hz
    have hre : 0 < ((n + 1 : ℂ)).re := by
      simp only [add_re, natCast_re, one_re]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [incompleteGamma_zero_right_of_re_pos hre, Complex.Gamma_nat_eq_factorial,
      neg_zero, Complex.exp_zero, mul_one, Finset.sum_range_succ']
    simp
  · induction n with
    | zero =>
      simp [incompleteGamma_one_left z]
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : ℂ) + 1 = (k + 1 : ℂ) + 1 by push_cast; rfl,
        incompleteGamma_add_one (k + 1 : ℂ) hz, ih]
      have hpow : z ^ (k + 1 : ℂ) = z ^ (k + 1) := by
        rw [show (k + 1 : ℂ) = ((k + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.cpow_natCast]
      have hfac : ((k + 1).factorial : ℂ) = (k + 1 : ℂ) * (k.factorial : ℂ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; rfl
      have hk1 : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hk_fac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [Finset.sum_range_succ (n := k + 1), hpow, hfac]
      field_simp [hk1, hk_fac]

/-! ### Compatibility with Real and Half-Real Incomplete Gamma Functions -/

/-- Compatibility with `PaperLib.IncompleteGamma.upperIncompleteGamma` for every `a : ℂ` and
real `x > 0`. -/
theorem incompleteGamma_eq_upperIncompleteGamma (a : ℂ) {x : ℝ} (hx : 0 < x) :
    incompleteGamma a (x : ℂ) = PaperLib.IncompleteGamma.upperIncompleteGamma a x := by
  rw [incompleteGamma_eq_upperIncompleteGamma_of_mem_slitPlane (ofReal_mem_slitPlane.mpr hx),
    Complex.upperIncompleteGamma_ofReal,
    PaperLib.IncompleteGamma.upperIncompleteGamma_eq_integral hx.le (Or.inr hx)]

/-- Compatibility with `Real.upperIncompleteGamma` for all `s : ℝ` and `0 ≤ x`. -/
theorem incompleteGamma_ofReal_eq (s : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    incompleteGamma (s : ℂ) (x : ℂ) = (Real.upperIncompleteGamma s x : ℂ) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [ofReal_zero, Complex.ofReal_upperIncompleteGamma,
      PaperLib.IncompleteGamma.upperIncompleteGamma_def]
    split_ifs with h0 hs
    · exact absurd h0 (lt_irrefl 0)
    · exact incompleteGamma_zero_right_of_re_pos (by simpa using hs)
    · exact incompleteGamma_zero_right_of_re_nonpos (by simpa using not_lt.mp hs)
  · rw [incompleteGamma_eq_upperIncompleteGamma (s : ℂ) hx_pos,
      Complex.ofReal_upperIncompleteGamma]

/-! ### Holomorphicity in the Argument on the Slit Plane -/

/-- Complex derivative in the argument on `Complex.slitPlane`:
$\frac{\partial}{\partial z}\Gamma(a, z) = -z^{a-1} e^{-z}$ for every `a : ℂ` and
`z ∈ Complex.slitPlane`. -/
theorem hasDerivAt_incompleteGamma_right (a : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (incompleteGamma a) (-(z ^ (a - 1) * Complex.exp (-z))) z := by
  have hev : incompleteGamma a =ᶠ[𝓝 z] Complex.upperIncompleteGamma a := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    exact incompleteGamma_eq_upperIncompleteGamma_of_mem_slitPlane hw
  exact (Complex.hasDerivAt_upperIncompleteGamma hz a).congr_of_eventuallyEq hev

/-- For every `a : ℂ`, `incompleteGamma a` is holomorphic on `Complex.slitPlane`. -/
theorem differentiableOn_incompleteGamma_right (a : ℂ) :
    DifferentiableOn ℂ (incompleteGamma a) slitPlane :=
  fun _ hz ↦ (hasDerivAt_incompleteGamma_right a hz).differentiableAt.differentiableWithinAt

/-! ### Right-Half-Plane Laplace Integral Representation -/

end Complex

namespace PaperLib.IncompleteGamma

open Complex in
/-- Integrability of `t ↦ (t : ℂ) ^ (a - 1) * Complex.exp (-z * (t : ℂ))` on `Set.Ioi (1 : ℝ)`
for every `a : ℂ` and `0 < z.re`. -/
theorem integrableOn_cpow_mul_exp_neg_mul_Ioi_one (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (a - 1) * Complex.exp (-z * (t : ℂ))) (Ioi (1 : ℝ)) := by
  refine (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := a.re) hz zero_lt_one).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (continuousOn_of_forall_continuousAt fun t (ht : 1 < t) ↦
      (continuousAt_cpow_const (ofReal_mem_slitPlane.mpr (zero_lt_one.trans ht))).comp
        continuous_ofReal.continuousAt).mul ?_
    exact (continuous_exp.comp (continuous_const.mul continuous_ofReal)).continuousOn
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, sub_re, one_re, Complex.norm_exp,
      mul_re, neg_re, neg_im, ofReal_re, ofReal_im, mul_zero, sub_zero, neg_mul]

end PaperLib.IncompleteGamma

namespace Complex

private noncomputable def scaledLaplaceTail (a z : ℂ) : ℂ :=
  ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (a - 1) * Complex.exp (-z * (t : ℂ))

private lemma hasDerivAt_scaledLaplaceTail (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (scaledLaplaceTail a)
      (∫ t in Ioi (1 : ℝ), -((t : ℂ) ^ a * Complex.exp (-z * (t : ℂ)))) z := by
  let F : ℂ → ℝ → ℂ := fun w t ↦ (t : ℂ) ^ (a - 1) * Complex.exp (-w * (t : ℂ))
  let F' : ℂ → ℝ → ℂ := fun w t ↦ -((t : ℂ) ^ a * Complex.exp (-w * (t : ℂ)))
  let ε : ℝ := z.re / 2
  have hε : 0 < ε := half_pos hz
  have hmeas_F : ∀ w : ℂ,
      AEStronglyMeasurable (F w) (volume.restrict (Ioi (1 : ℝ))) := fun w ↦ by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (continuousOn_of_forall_continuousAt fun t (ht : 1 < t) ↦
      (continuousAt_cpow_const (ofReal_mem_slitPlane.mpr (zero_lt_one.trans ht))).comp
        continuous_ofReal.continuousAt).mul ?_
    exact (continuous_exp.comp (continuous_const.mul continuous_ofReal)).continuousOn
  have hmeas' : AEStronglyMeasurable (F' z) (volume.restrict (Ioi (1 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ((continuousOn_of_forall_continuousAt fun t (ht : 1 < t) ↦
      (continuousAt_cpow_const (ofReal_mem_slitPlane.mpr (zero_lt_one.trans ht))).comp
        continuous_ofReal.continuousAt).mul
      (continuous_exp.comp (continuous_const.mul continuous_ofReal)).continuousOn).neg
  have hbound : ∀ᵐ t ∂(volume.restrict (Ioi (1 : ℝ))),
      ∀ w ∈ Metric.ball z ε, ‖F' w t‖ ≤ t ^ ((a.re + 1) - 1) * Real.exp (-(ε * t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t) w hw
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hdist : ‖w - z‖ < ε := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
    have habs : |w.re - z.re| ≤ ‖w - z‖ := by
      simpa [sub_re] using Complex.abs_re_le_norm (w - z)
    have hw_re : ε ≤ w.re := by
      have h1 := (abs_le.mp (habs.trans hdist.le)).1
      dsimp only [ε] at h1 ⊢
      linarith
    dsimp only [F']
    rw [norm_neg, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_exp, mul_re,
      neg_re, neg_im, ofReal_re, ofReal_im, mul_zero, sub_zero, add_sub_cancel_right]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg ht0.le _)
    rw [neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_right hw_re ht0.le)
  have hdiff : ∀ᵐ t ∂(volume.restrict (Ioi (1 : ℝ))),
      ∀ w ∈ Metric.ball z ε, HasDerivAt (F · t) (F' w t) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t) w _
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
    have hlin : HasDerivAt (fun w : ℂ ↦ -w * (t : ℂ)) (-(t : ℂ)) w := by
      simpa using ((hasDerivAt_id w).neg).mul_const (t : ℂ)
    refine ((hlin.cexp).const_mul ((t : ℂ) ^ (a - 1))).congr_deriv ?_
    have hpow : (t : ℂ) ^ (a - 1) * (t : ℂ) = (t : ℂ) ^ a := by
      conv_rhs => rw [show a = (a - 1) + 1 by ring, Complex.cpow_add (a - 1) 1 ht0,
        Complex.cpow_one]
    dsimp only [F']
    rw [← hpow]
    ring
  have hdom_int :
      Integrable (fun t : ℝ ↦ t ^ ((a.re + 1) - 1) * Real.exp (-(ε * t)))
        (volume.restrict (Ioi (1 : ℝ))) :=
    Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := a.re + 1) hε zero_lt_one
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z hε)
    (Eventually.of_forall hmeas_F)
    (PaperLib.IncompleteGamma.integrableOn_cpow_mul_exp_neg_mul_Ioi_one a hz)
    hmeas' hbound hdom_int hdiff).2

private lemma incompleteGamma_ofReal_pos_eq_cpow_mul_scaledLaplaceTail (a : ℂ) {x : ℝ}
    (hx : 0 < x) :
    incompleteGamma a (x : ℂ) = (x : ℂ) ^ a * scaledLaplaceTail a (x : ℂ) := by
  have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  rw [incompleteGamma_eq_upperIncompleteGamma a hx,
    PaperLib.IncompleteGamma.upperIncompleteGamma_eq_integral hx.le (Or.inr hx)]
  let g : ℝ → ℂ := fun u ↦ (u : ℂ) ^ (a - 1) * Complex.exp (-u)
  have hcov : ∫ t in Ioi (1 : ℝ), g (x * t) = x⁻¹ • ∫ u in Ioi x, g u := by
    simpa [mul_one] using integral_comp_mul_left_Ioi g 1 hx
  have hcongr : (x : ℂ) ^ a * scaledLaplaceTail a (x : ℂ) =
      (x : ℂ) * ∫ t in Ioi (1 : ℝ), g (x * t) := by
    rw [scaledLaplaceTail, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [g]
    have hpow1 : (x : ℂ) ^ a = (x : ℂ) * (x : ℂ) ^ (a - 1) := by
      conv_lhs => rw [show a = 1 + (a - 1) by ring, Complex.cpow_add 1 (a - 1) hxC,
        Complex.cpow_one]
    have hpow2 : ((x * t : ℝ) : ℂ) ^ (a - 1) = (x : ℂ) ^ (a - 1) * (t : ℂ) ^ (a - 1) := by
      rw [ofReal_mul, Complex.ofReal_mul_cpow hx.le]
    rw [hpow1, hpow2, ofReal_mul, neg_mul]
    ring
  rw [hcongr, hcov, Complex.real_smul, ← mul_assoc, ofReal_inv, mul_inv_cancel₀ hxC, one_mul]

/-- Right-half-plane Laplace integral representation valid for every `a : ℂ` and `0 < z.re`:
$$\Gamma(a, z) = z^a \int_1^\infty t^{a-1} e^{-z t}\,dt.$$ -/
theorem incompleteGamma_eq_cpow_mul_integral (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    incompleteGamma a z =
      z ^ a * ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (a - 1) * Complex.exp (-z * (t : ℂ)) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hf_diff : DifferentiableOn ℂ (incompleteGamma a) U :=
    (differentiableOn_incompleteGamma_right a).mono fun w (hw : 0 < w.re) ↦
      mem_slitPlane_iff.mpr (Or.inl hw)
  have hg_diff : DifferentiableOn ℂ (fun w : ℂ ↦ w ^ a * scaledLaplaceTail a w) U := by
    intro w (hw : 0 < w.re)
    have hw_slit : w ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hw)
    have h1 : DifferentiableAt ℂ (fun y : ℂ ↦ y ^ a) w :=
      ((hasDerivAt_id w).cpow_const hw_slit).differentiableAt
    have h2 : DifferentiableAt ℂ (scaledLaplaceTail a) w :=
      (hasDerivAt_scaledLaplaceTail a hw).differentiableAt
    exact (h1.fun_mul h2).differentiableWithinAt
  have hf_an : AnalyticOnNhd ℂ (incompleteGamma a) U := hf_diff.analyticOnNhd hU_open
  have hg_an : AnalyticOnNhd ℂ (fun w : ℂ ↦ w ^ a * scaledLaplaceTail a w) U :=
    hg_diff.analyticOnNhd hU_open
  have h1_mem : (1 : ℂ) ∈ U := by simp [U]
  have hfreq :
      ∃ᶠ w in 𝓝[≠] (1 : ℂ), incompleteGamma a w = w ^ a * scaledLaplaceTail a w := by
    rw [frequently_nhdsWithin_iff, frequently_nhds_iff]
    intro V h1V hV_open
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open 1 h1V
    let r : ℝ := 1 + ε / 2
    have hr1 : 1 < r := by dsimp only [r]; linarith
    refine ⟨(r : ℂ), hball ?_, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm,
        show (r : ℂ) - 1 = (((r - 1 : ℝ) : ℂ)) by push_cast; rfl,
        norm_real, Real.norm_of_nonneg (by linarith)]
      dsimp only [r]
      linarith
    · exact incompleteGamma_ofReal_pos_eq_cpow_mul_scaledLaplaceTail a (zero_lt_one.trans hr1)
    · intro h
      have hre := congr_arg Complex.re h
      simp at hre
      linarith
  exact hf_an.eqOn_of_preconnected_of_frequently_eq hg_an hU_conn h1_mem hfreq hz

/-! ### Entirety in the Order Parameter -/

/-- For every fixed `z ≠ 0`, `a ↦ incompleteGamma a z` is entire on `ℂ`. -/
theorem differentiable_incompleteGamma_left {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ (fun a : ℂ ↦ incompleteGamma a z) := by
  simpa only [incompleteGamma_eq_cont] using differentiable_incompleteGammaCont_left hz

/-- For every fixed `z ≠ 0`, `a ↦ incompleteGamma a z` is complex analytic on all of `ℂ`. -/
theorem analyticOnNhd_incompleteGamma_left {z : ℂ} (hz : z ≠ 0) :
    AnalyticOnNhd ℂ (fun a : ℂ ↦ incompleteGamma a z) Set.univ :=
  (differentiable_incompleteGamma_left hz).differentiableOn.analyticOnNhd isOpen_univ

/-! ### Universal-Cover Monodromy on the Logarithmic Cover (DLMF 8.2.9--8.2.10) -/

/-- Universal-cover lower incomplete Gamma function on `ℂ` via $z = e^w$:
$\gamma_{\log}(a, w) = \Gamma(a)\, e^{a w}\, \gamma^*(a, e^w)$. -/
noncomputable def lowerIncompleteGammaLog (a w : ℂ) : ℂ :=
  Complex.Gamma a * Complex.exp (a * w) * Complex.tricomiIncompleteGamma a (Complex.exp w)

/-- Definitional unfolding lemma for `Complex.lowerIncompleteGammaLog`. -/
theorem lowerIncompleteGammaLog_def (a w : ℂ) :
    lowerIncompleteGammaLog a w =
      Complex.Gamma a * Complex.exp (a * w) *
        Complex.tricomiIncompleteGamma a (Complex.exp w) := by
  rfl

/-- Universal-cover upper incomplete Gamma function on `ℂ` via $z = e^w$:
$\Gamma_{\log}(a, w) = \Gamma(a)\bigl(1 - e^{a w}\, \gamma^*(a, e^w)\bigr)$. -/
noncomputable def incompleteGammaLog (a w : ℂ) : ℂ :=
  Complex.Gamma a * (1 - Complex.exp (a * w) * Complex.tricomiIncompleteGamma a (Complex.exp w))

/-- Definitional unfolding lemma for `Complex.incompleteGammaLog`. -/
theorem incompleteGammaLog_def (a w : ℂ) :
    incompleteGammaLog a w =
      Complex.Gamma a *
        (1 - Complex.exp (a * w) * Complex.tricomiIncompleteGamma a (Complex.exp w)) := by
  rfl

/-- Monodromy of `lowerIncompleteGammaLog` under sheet shifts $w \mapsto w + 2\pi i m$
($m \in \mathbb{Z}$, DLMF 8.2.9):
$\gamma_{\log}(a, w + 2\pi i m) = e^{2\pi i m a} \gamma_{\log}(a, w)$. -/
theorem lowerIncompleteGammaLog_add_two_pi_I_mul (a w : ℂ) (m : ℤ) :
    lowerIncompleteGammaLog a (w + 2 * Real.pi * I * (m : ℂ)) =
      Complex.exp (2 * Real.pi * I * (m : ℂ) * a) * lowerIncompleteGammaLog a w := by
  have hexp_per : Complex.exp (w + 2 * Real.pi * I * (m : ℂ)) = Complex.exp w := by
    rw [Complex.exp_add,
      show (2 : ℂ) * Real.pi * I * (m : ℂ) = (m : ℂ) * (2 * Real.pi * I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [lowerIncompleteGammaLog_def, lowerIncompleteGammaLog_def, hexp_per, mul_add,
    Complex.exp_add]
  have hcomm : Complex.exp (a * (2 * Real.pi * I * (m : ℂ))) =
      Complex.exp (2 * Real.pi * I * (m : ℂ) * a) := by
    congr 1; ring
  rw [hcomm]
  ring

/-- Monodromy of `incompleteGammaLog` under sheet shifts $w \mapsto w + 2\pi i m$
($m \in \mathbb{Z}$, DLMF 8.2.10):
$\Gamma_{\log}(a, w + 2\pi i m) = e^{2\pi i m a} \Gamma_{\log}(a, w) +
(1 - e^{2\pi i m a})\Gamma(a)$. -/
theorem incompleteGammaLog_add_two_pi_I_mul (a w : ℂ) (m : ℤ) :
    incompleteGammaLog a (w + 2 * Real.pi * I * (m : ℂ)) =
      Complex.exp (2 * Real.pi * I * (m : ℂ) * a) * incompleteGammaLog a w +
        (1 - Complex.exp (2 * Real.pi * I * (m : ℂ) * a)) * Complex.Gamma a := by
  have hrel : ∀ u : ℂ, incompleteGammaLog a u = Complex.Gamma a - lowerIncompleteGammaLog a u :=
    fun u ↦ by rw [incompleteGammaLog_def, lowerIncompleteGammaLog_def]; ring
  rw [hrel, hrel, lowerIncompleteGammaLog_add_two_pi_I_mul]
  ring

/-- Compatibility of `incompleteGammaLog` with `incompleteGamma` along the principal logarithm
`Complex.log z` for `z ≠ 0` and `a ∉ -ℕ`. -/
theorem incompleteGammaLog_log_eq {a z : ℂ} (hz : z ≠ 0) (ha : ∀ n : ℕ, a ≠ -(n : ℂ)) :
    incompleteGammaLog a (Complex.log z) = incompleteGamma a z := by
  rw [incompleteGammaLog_def, Complex.exp_log hz, mul_comm a (Complex.log z),
    ← Complex.cpow_def_of_ne_zero hz, incompleteGamma_of_ne_neg_nat hz ha]

/-! ### Concrete Evaluation and Monodromy Witnesses -/

/-- Concrete evaluation witness: `incompleteGamma 1 1 = Complex.exp (-1)`. -/
theorem incompleteGamma_one_one : incompleteGamma 1 1 = Complex.exp (-1) :=
  incompleteGamma_one_left 1

/-- Concrete non-real argument witness:
`incompleteGamma 0 Complex.I = Complex.expIntegralE1 Complex.I`. -/
theorem incompleteGamma_zero_I :
    incompleteGamma 0 Complex.I = Complex.expIntegralE1 Complex.I :=
  incompleteGamma_zero_left Complex.I_ne_zero

/-- Concrete negative-integer-order witness:
`incompleteGamma (-1) 1 = Complex.exp (-1) - Complex.expIntegralE1 1`. -/
theorem incompleteGamma_neg_one_one :
    incompleteGamma (-1) 1 = Complex.exp (-1) - Complex.expIntegralE1 1 := by
  simpa [Finset.sum_range_one] using incompleteGamma_neg_nat 1 (z := (1 : ℂ)) one_ne_zero

/-- Concrete Erlang evaluation witness: `incompleteGamma 2 1 = 2 * Complex.exp (-1)`. -/
theorem incompleteGamma_two_one : incompleteGamma 2 1 = 2 * Complex.exp (-1) := by
  have h := incompleteGamma_nat_add_one 1 (1 : ℂ)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  simpa [mul_comm] using h

/-- Concrete square-root monodromy witness at order `a = 1 / 2`: a single $2\pi i$ sheet shift
negates `lowerIncompleteGammaLog (1 / 2)`. -/
example (w : ℂ) :
    lowerIncompleteGammaLog (1 / 2) (w + 2 * Real.pi * I) =
      -lowerIncompleteGammaLog (1 / 2) w := by
  have h := lowerIncompleteGammaLog_add_two_pi_I_mul (1 / 2) w 1
  have hexp : Complex.exp (2 * Real.pi * I * ((1 : ℤ) : ℂ) * (1 / 2 : ℂ)) = -1 := by
    have harg : (2 * Real.pi * I * ((1 : ℤ) : ℂ) * (1 / 2 : ℂ)) = Real.pi * I := by
      push_cast; ring
    rw [harg, Complex.exp_pi_mul_I]
  have hw1 : w + 2 * Real.pi * I * ((1 : ℤ) : ℂ) = w + 2 * Real.pi * I := by
    push_cast; ring
  rw [hw1, hexp, neg_one_mul] at h
  exact h

end Complex
