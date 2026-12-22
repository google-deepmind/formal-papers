module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Darboux's Algebraic-Singularity Coefficient Transfer Theorem

This module proves Darboux's 1878 / Bender's 1974 algebraic-singularity transfer theorem for
power series $A(z) = \sum_{n \ge 0} a_n z^n$ analytic on the open disk $|z| < r$ and extending
analytically to every non-singular point of $|z| \le r$ away from finitely many algebraic
singularities $\alpha_i$ on $|z| = r$ ($r > 0$), completely from first principles under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Boundary smoothness of singular powers (`Combinatorics.Analytic.contDiff_one_sub_exp_cpow`)**:
   for every `K : ℕ` and real exponent `p > K`, the boundary profile
   `θ ↦ (1 - exp (θ * I)) ^ (p : ℂ)` belongs to `C^K(ℝ, ℂ)`.
2. **Unified circle-singularity carrier and Bender's Theorem 2
   (`PaperLib.Combinatorics.Analytic.AlgebraicSingularTerm`,
   `PaperLib.Combinatorics.Analytic.HasAlgebraicCircleSingularities`)**: allowing multiple algebraic
   singular terms $(1 - z / \alpha_i)^{-\omega_i} g_i(z)$ at shared or distinct loci $\alpha_i$
   with real weights $\omega_i \notin \{0, -1, -2, \dots\}$, yielding
   `a n - n⁻¹ * ∑ i, g i (α i) * n ^ ω i / (Γ(ω i) * α i ^ n) = o(r ^ (-n) * n ^ (w - 1))`
   (both all-terms and dominant-weight forms, and single-singularity asymptotic equivalence).
3. **Distinct-singularity Darboux transfer (`Combinatorics.Analytic.darboux_isLittleO_*`,
   `Combinatorics.Analytic.isEquivalent_coeff_real_of_single_algebraicSingularity`)**:
   specialization to holomorphic functions on an open neighborhood of `closedBall 0 ρ \ range α`.

## Main definitions

* `PaperLib.Combinatorics.Analytic.AlgebraicSingularTerm`: algebraic singular term
  $(1 - z / \alpha)^{-\omega} g(z)$ on $|z| = r$.
* `PaperLib.Combinatorics.Analytic.HasAlgebraicCircleSingularities`: hypothesis bundle for a
  power series with finitely many algebraic singularities on $|z| = r$.

## Main results

* `Combinatorics.Analytic.contDiff_one_sub_exp_cpow`: global `C^K` regularity of
  `θ ↦ (1 - exp (θ * I)) ^ (p : ℂ)` for `K < p`.
* `PaperLib.Combinatorics.Analytic.choose_sub_mainTerm_isLittleO`: generalized binomial asymptotic.
* `PaperLib.Combinatorics.Analytic.HasAlgebraicCircleSingularities.coeff_sub_sum_isLittleO`,
  `...coeff_sub_dominant_sum_isLittleO`, `...coeff_isEquivalent_of_unique`:
  unified multi-singularity circle transfer and single-singularity equivalence.
* `Combinatorics.Analytic.darboux_isLittleO_iteratedDeriv_div_factorial`,
  `Combinatorics.Analytic.darboux_isLittleO_coeff_complex`,
  `Combinatorics.Analytic.darboux_isLittleO_coeff_real`,
  `Combinatorics.Analytic.isEquivalent_coeff_real_of_single_algebraicSingularity`: Darboux
  transfer corollaries for `DifferentiableOn` domains.

## References

* G. Darboux, "Mémoire sur l'approximation des fonctions de très-grands nombres",
  *J. Math. Pures Appl.* (3) 4 (1878), 5–56.
* E. A. Bender, "Asymptotic methods in enumeration", *SIAM Review*, Vol. 16, No. 4 (1974),
  pp. 485–515, doi:10.1137/1016082.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  ISBN 978-0-521-89806-5, Chapter VI.
* Hebert Pérez-Rosés, *Asymptotic Analysis of Central Binomiacci Numbers*, arXiv:2503.17462
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Asymptotics Filter Finset Set
open scoped Topology Asymptotics

namespace Combinatorics.Analytic

/-! ### 1. Boundary Smoothness of Singular Powers -/

private lemma one_sub_exp_mul_I_mem_slitPlane_of_ne_zero {θ : ℝ}
    (hne : 1 - Complex.exp ((θ : ℂ) * Complex.I) ≠ 0) :
    1 - Complex.exp ((θ : ℂ) * Complex.I) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; left
  rw [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]
  refine lt_of_le_of_ne (sub_nonneg.mpr (Real.cos_le_one θ)) fun heq ↦ hne ?_
  have hcos : Real.cos θ = 1 := by linarith
  have hsin : Real.sin θ = 0 := by
    have hsq := Real.sin_sq_add_cos_sq θ
    rw [hcos, one_pow, add_eq_right] at hsq; exact sq_eq_zero_iff.mp hsq
  exact Complex.ext (by simp [Complex.exp_ofReal_mul_I_re, hcos])
    (by simp [Complex.exp_ofReal_mul_I_im, hsin])

private lemma norm_one_sub_exp_mul_I_le_abs_sub {θ θ₀ : ℝ}
    (h0 : 1 - Complex.exp ((θ₀ : ℂ) * Complex.I) = 0) :
    ‖1 - Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ |θ - θ₀| := by
  have hexp0 : Complex.exp ((θ₀ : ℂ) * Complex.I) = 1 := (sub_eq_zero.mp h0).symm
  have hfac : 1 - Complex.exp ((θ : ℂ) * Complex.I) =
      -(Complex.exp (((θ - θ₀ : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [show (((θ - θ₀ : ℝ) : ℂ) * Complex.I) = (θ : ℂ) * Complex.I - (θ₀ : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_sub, hexp0, div_one]; ring
  rw [hfac, norm_neg]
  simpa [mul_comm, Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ - θ₀))

private lemma continuous_one_sub_exp_cpow {p : ℝ} (hp : 0 < p) :
    Continuous (fun θ : ℝ ↦ (1 - Complex.exp ((θ : ℂ) * Complex.I)) ^ (p : ℂ)) := by
  rw [continuous_iff_continuousAt]; intro θ₀
  by_cases h0 : 1 - Complex.exp ((θ₀ : ℂ) * Complex.I) = 0
  · have hf0 : (1 - Complex.exp ((θ₀ : ℂ) * Complex.I)) ^ (p : ℂ) = 0 := by
      rw [h0, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hp.ne')]
    rw [ContinuousAt, hf0, tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∀ θ : ℝ, ‖(1 - Complex.exp ((θ : ℂ) * Complex.I)) ^ (p : ℂ)‖ ≤
        |θ - θ₀| ^ p := fun θ ↦ by
      rw [Complex.norm_cpow_real]
      exact Real.rpow_le_rpow (norm_nonneg _) (norm_one_sub_exp_mul_I_le_abs_sub h0) hp.le
    have hsub : Tendsto (fun θ : ℝ ↦ |θ - θ₀|) (𝓝 θ₀) (𝓝 0) := by
      have hc : ContinuousAt (fun θ : ℝ ↦ |θ - θ₀|) θ₀ := by fun_prop
      simpa [sub_self, abs_zero] using hc.tendsto
    have hlim : Tendsto (fun θ : ℝ ↦ |θ - θ₀| ^ p) (𝓝 θ₀) (𝓝 0) :=
      Real.zero_rpow hp.ne' ▸ (Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp hsub
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd hlim
  · exact ContinuousAt.comp (f := fun θ : ℝ ↦ 1 - Complex.exp ((θ : ℂ) * Complex.I))
      (continuousAt_cpow_const (one_sub_exp_mul_I_mem_slitPlane_of_ne_zero h0)) (by fun_prop)

private lemma hasDerivAt_one_sub_exp_cpow {p : ℝ} (hp : 1 < p) (θ₀ : ℝ) :
    HasDerivAt (fun θ : ℝ ↦ (1 - Complex.exp ((θ : ℂ) * Complex.I)) ^ (p : ℂ))
      (-Complex.I * (p : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) *
        (1 - Complex.exp ((θ₀ : ℂ) * Complex.I)) ^ ((p - 1 : ℝ) : ℂ)) θ₀ := by
  by_cases h0 : 1 - Complex.exp ((θ₀ : ℂ) * Complex.I) = 0
  · have hp0 : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hp1 : ((p - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hf0 : (1 - Complex.exp ((θ₀ : ℂ) * Complex.I)) ^ (p : ℂ) = 0 := by
      rw [h0, Complex.zero_cpow hp0]
    have hd0 : -Complex.I * (p : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) *
        (1 - Complex.exp ((θ₀ : ℂ) * Complex.I)) ^ ((p - 1 : ℝ) : ℂ) = 0 := by
      rw [h0, Complex.zero_cpow hp1, mul_zero]
    rw [hd0, hasDerivAt_iff_isLittleO_nhds_zero]
    have hpow_o : (fun h : ℝ ↦ |h| ^ p) =o[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h) := by
      rw [Asymptotics.isLittleO_iff]; intro ε hε
      have hz : (0 : ℝ) ^ (p - 1) = 0 := Real.zero_rpow (by linarith)
      have hlim : Tendsto (fun h : ℝ ↦ |h| ^ (p - 1)) (𝓝 0) (𝓝 0) := by
        have hc : Continuous (fun h : ℝ ↦ |h| ^ (p - 1)) :=
          (Real.continuous_rpow_const (by linarith)).comp continuous_abs
        simpa [hz] using hc.continuousAt (x := (0 : ℝ)) |>.tendsto
      filter_upwards [hlim.eventually (gt_mem_nhds hε)] with h hh
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg h) _), Real.norm_eq_abs]
      rcases eq_or_ne h 0 with rfl | hne
      · simp [Real.zero_rpow (by linarith : p ≠ 0)]
      · have hmul : |h| ^ p = |h| ^ (p - 1) * |h| := by
          conv_lhs => rw [show p = (p - 1) + 1 by ring]
          rw [Real.rpow_add (abs_pos.mpr hne), Real.rpow_one]
        rw [hmul]; exact mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
    refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun h ↦ ?_)).trans_isLittleO hpow_o
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg h) _), hf0, smul_zero,
      sub_zero, sub_zero, Complex.norm_cpow_real]
    have h1 := norm_one_sub_exp_mul_I_le_abs_sub (θ := θ₀ + h) h0
    rw [add_sub_cancel_left] at h1; exact Real.rpow_le_rpow (norm_nonneg _) h1 (by linarith)
  · have hslit := one_sub_exp_mul_I_mem_slitPlane_of_ne_zero h0
    have hexp : HasDerivAt (fun θ : ℝ ↦ 1 - Complex.exp ((θ : ℂ) * Complex.I))
        (-(Complex.I * Complex.exp ((θ₀ : ℂ) * Complex.I))) θ₀ := by
      have harg : HasDerivAt (fun θ : ℝ ↦ (θ : ℂ) * Complex.I) Complex.I θ₀ := by
        simpa using (hasDerivAt_id θ₀).ofReal_comp.mul_const Complex.I
      exact (harg.cexp.const_sub 1).congr_deriv (by ring)
    have hcpow : HasDerivAt (fun z : ℂ ↦ z ^ (p : ℂ))
        ((p : ℂ) * (1 - Complex.exp ((θ₀ : ℂ) * Complex.I)) ^ ((p : ℂ) - 1) * 1)
        (1 - Complex.exp ((θ₀ : ℂ) * Complex.I)) := (hasDerivAt_id _).cpow_const hslit
    refine (hcpow.comp θ₀ hexp).congr_deriv ?_; push_cast; ring

/-- For every `K : ℕ` and `p : ℝ` with `(K : ℝ) < p`, the complex-valued boundary function
`θ ↦ (1 - exp (θ * I)) ^ (p : ℂ)` is `C^K` on all of `ℝ`. -/
theorem contDiff_one_sub_exp_cpow {K : ℕ} {p : ℝ} (hp : (K : ℝ) < p) :
    ContDiff ℝ K (fun θ : ℝ ↦ (1 - Complex.exp ((θ : ℂ) * Complex.I)) ^ (p : ℂ)) := by
  induction K generalizing p with
  | zero => rw [Nat.cast_zero, contDiff_zero]; exact continuous_one_sub_exp_cpow (by simpa using hp)
  | succ k ih =>
    have hp' : (k : ℝ) + 1 < p := by exact_mod_cast hp
    have hp_gt1 : 1 < p := by linarith
    have hderiv_fun :
        deriv (fun θ : ℝ ↦ (1 - Complex.exp ((θ : ℂ) * Complex.I)) ^ (p : ℂ)) =
          fun θ : ℝ ↦ (-Complex.I * (p : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (1 - Complex.exp ((θ : ℂ) * Complex.I)) ^ ((p - 1 : ℝ) : ℂ) := by
      ext θ; exact (hasDerivAt_one_sub_exp_cpow hp_gt1 θ).deriv
    have hdiff : Differentiable ℝ
        (fun θ : ℝ ↦ (1 - Complex.exp ((θ : ℂ) * Complex.I)) ^ (p : ℂ)) :=
      fun θ ↦ (hasDerivAt_one_sub_exp_cpow hp_gt1 θ).differentiableAt
    have hsmooth_pre : ContDiff ℝ k
        (fun θ : ℝ ↦ -Complex.I * (p : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
      contDiff_const.mul ((Complex.ofRealCLM.contDiff.of_le le_top).mul contDiff_const).cexp
    have hp' : (k : ℝ) + 1 < p := by exact_mod_cast hp
    have hcd_deriv : ContDiff ℝ k
        (deriv (fun θ : ℝ ↦ (1 - Complex.exp ((θ : ℂ) * Complex.I)) ^ (p : ℂ))) := by
      rw [hderiv_fun]; exact hsmooth_pre.mul (ih (by linarith))
    rw [Nat.cast_add_one, contDiff_succ_iff_deriv]
    exact ⟨hdiff, fun hω ↦ absurd hω (by simp), hcd_deriv⟩

end Combinatorics.Analytic

namespace PaperLib.Combinatorics.Analytic

/-! ### 2. Algebraic Singular Terms and Generalized Binomial Asymptotics -/

/-- An algebraic singular term $(1 - z / \alpha)^{-\omega} g(z)$ located at $\alpha \in \mathbb{C}$
on the circle $|\alpha| = r$, with real weight $\omega \notin \{0, -1, -2, \dots\}$ and factor $g$
analytic at $\alpha$. -/
@[ext]
structure AlgebraicSingularTerm (r : ℝ) where
  /-- Location $\alpha$ of the singularity on the circle $|z| = r$. -/
  loc : ℂ
  /-- `loc` lies on the circle of radius `r`. -/
  norm_loc : ‖loc‖ = r
  /-- Algebraic weight $\omega \in \mathbb{R}$ in $(1 - z / \alpha)^{-\omega} g(z)$. -/
  weight : ℝ
  /-- Exclusion of nonpositive integer weights, where $(1 - z / \alpha)^{-\omega}$ is polynomial
  and $\Gamma(\omega)$ has poles. -/
  weight_ne_neg_nat : ∀ m : ℕ, weight ≠ -(m : ℝ)
  /-- Analytic factor $g(z)$ multiplying $(1 - z / \alpha)^{-\omega}$. -/
  factor : ℂ → ℂ
  /-- $g$ is complex analytic in a neighborhood of `loc`. -/
  analyticAt_factor : AnalyticAt ℂ factor loc

/-- `HasAlgebraicCircleSingularities A a r I t` states that $A(z) = \sum_{n \ge 0} a_n z^n$ has
positive radius $r > 0$, is analytic at every point of the closed disk $|z| \le r$ outside the
singular loci $\{(t_i).\mathrm{loc} : i \in I\}$, and near each singular point $\zeta$ on $|z| = r$
equals an analytic function plus $\sum_{(t_i).\mathrm{loc} = \zeta} (1 - z / \zeta)^{-\omega_i}
g_i(z)$ on the open disk $|z| < r$. -/
structure HasAlgebraicCircleSingularities (A : ℂ → ℂ) (a : ℕ → ℂ) (r : ℝ) {ι : Type*}
    (I : Finset ι) (t : ι → AlgebraicSingularTerm r) : Prop where
  /-- Positivity of the radius of convergence $r > 0$. -/
  radius_pos : 0 < r
  /-- Power series representation $A(z) = \sum_{n \ge 0} a_n z^n$ on $|z| < r$. -/
  hasFPowerSeriesOnBall : HasFPowerSeriesOnBall A (.ofScalars ℂ a) 0 (ENNReal.ofReal r)
  /-- Analytic continuation of $A$ to every non-singular point of the closed disk $|z| \le r$. -/
  analyticAt_closedBall :
    ∀ z ∈ Metric.closedBall (0 : ℂ) r, (∀ i ∈ I, z ≠ (t i).loc) → AnalyticAt ℂ A z
  /-- Local algebraic expansion on $|z| < r$ near every singular locus $\zeta$. -/
  local_expansion :
    ∀ i₀ ∈ I, ∃ (J : Finset ι) (h : ℂ → ℂ),
      (∀ i, i ∈ J ↔ i ∈ I ∧ (t i).loc = (t i₀).loc) ∧
      AnalyticAt ℂ h (t i₀).loc ∧
      ∀ᶠ z in 𝓝[Metric.ball (0 : ℂ) r] (t i₀).loc,
        A z = h z + ∑ i ∈ J,
          (1 - z / (t i₀).loc) ^ (-((t i).weight : ℂ)) * (t i).factor z

private lemma factorial_mul_choose_add_sub_one (s : ℂ) (n : ℕ) :
    (n.factorial : ℂ) * Ring.choose (s + n - 1) n = ∏ j ∈ Finset.range n, (s + j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := Ring.choose_smul_choose (r := s + (n : ℂ)) (n := n + 1) (k := 1) (by omega)
    simp only [Nat.choose_one_right, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      Ring.choose_one_right, Nat.add_sub_cancel] at hstep
    have h1 : (n.factorial : ℂ) * (((n : ℂ) + 1) * Ring.choose (s + (n : ℂ)) (n + 1)) =
        (s + (n : ℂ)) * ((n.factorial : ℂ) * Ring.choose (s + (n : ℂ) - 1) n) := by
      calc (n.factorial : ℂ) * (((n : ℂ) + 1) * Ring.choose (s + (n : ℂ)) (n + 1))
          = (n.factorial : ℂ) * ((s + (n : ℂ)) * Ring.choose (s + (n : ℂ) - 1) n) := by rw [hstep]
        _ = (s + (n : ℂ)) * ((n.factorial : ℂ) * Ring.choose (s + (n : ℂ) - 1) n) := by ring
    rw [ih] at h1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Finset.prod_range_succ,
      show s + ((n : ℂ) + 1) - 1 = s + (n : ℂ) by ring]
    linear_combination h1

private lemma norm_natCast_cpow_ofReal (n : ℕ) (hn : n ≠ 0) (x : ℝ) :
    ‖(n : ℂ) ^ (x : ℂ)‖ = (n : ℝ) ^ x := by
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.ofReal_re]

/-- For a real weight $\omega \notin \{0, -1, -2, \dots\}$, the generalized binomial coefficient
$\binom{\omega + n - 1}{n}$ satisfies
$$
  \binom{\omega + n - 1}{n} - \frac{1}{n} \frac{n^\omega}{\Gamma(\omega)}
  = o\!\left(n^{\omega - 1}\right) \qquad (n \to \infty).
$$ -/
theorem choose_sub_mainTerm_isLittleO {ω : ℝ} (hω : ∀ m : ℕ, ω ≠ -(m : ℝ)) :
    (fun n : ℕ ↦ Ring.choose ((ω : ℂ) + n - 1) n -
        (1 / (n : ℂ)) * ((n : ℂ) ^ (ω : ℂ) / Complex.Gamma (ω : ℂ)))
      =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (ω - 1)) := by
  let s : ℂ := (ω : ℂ)
  have hs : ∀ m : ℕ, s ≠ -(m : ℂ) := fun m hm ↦
    hω m (Complex.ofReal_injective (by simpa [s] using hm))
  have hGamma_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hs
  have hGammaSeq_tendsto := Complex.GammaSeq_tendsto_Gamma s
  have hGammaSeq_ne : ∀ᶠ n in atTop, Complex.GammaSeq s n ≠ 0 :=
    hGammaSeq_tendsto.eventually_ne hGamma_ne
  have hdiv_tendsto : Tendsto (fun n : ℕ ↦ (n : ℂ) / (s + n)) atTop (𝓝 1) := by
    convert tendsto_natCast_div_add_atTop s using 1; ext n; rw [add_comm]
  have hfactor_tendsto :
      Tendsto (fun n : ℕ ↦ (n : ℂ) / (s + n) * (Complex.GammaSeq s n)⁻¹ -
        (Complex.Gamma s)⁻¹) atTop (𝓝 0) := by
    have hmul := hdiv_tendsto.mul (hGammaSeq_tendsto.inv₀ hGamma_ne)
    rw [one_mul] at hmul
    simpa [sub_self] using hmul.sub
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (Complex.Gamma s)⁻¹) atTop (𝓝 (Complex.Gamma s)⁻¹))
  rw [← Asymptotics.isLittleO_norm_left, Asymptotics.isLittleO_iff_tendsto']
  · have hfnorm : Tendsto (fun n : ℕ ↦
        ‖(n : ℂ) / (s + n) * (Complex.GammaSeq s n)⁻¹ - (Complex.Gamma s)⁻¹‖) atTop (𝓝 0) := by
      simpa using hfactor_tendsto.norm
    refine hfnorm.congr' ?_
    filter_upwards [eventually_ne_atTop 0, hGammaSeq_ne] with n hn0 hseq0
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    have hsn : s + n ≠ 0 := fun h0 ↦ hs n (eq_neg_of_add_eq_zero_left h0)
    have hprod_ne : (∏ j ∈ Finset.range n, (s + j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ h0 ↦ hs j (eq_neg_of_add_eq_zero_left h0)
    have hpow : (n : ℂ) ^ s = (n : ℂ) ^ (s - 1) * (n : ℂ) := by
      conv_lhs => rw [show s = (s - 1) + 1 by ring]
      rw [Complex.cpow_add _ _ hnC, Complex.cpow_one]
    have hcpow_ne : (n : ℂ) ^ (s - 1) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hnC)
    have hseq_eq : Ring.choose (s + n - 1) n =
        (n : ℂ) ^ (s - 1) * ((n : ℂ) / (s + n) * (Complex.GammaSeq s n)⁻¹) := by
      have hgs : Complex.GammaSeq s n = (n : ℂ) ^ s / (Ring.choose (s + n - 1) n * (s + n)) := by
        rw [Complex.GammaSeq, Finset.prod_range_succ, ← factorial_mul_choose_add_sub_one]
        have hfact : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        field_simp
      have hch_ne : Ring.choose (s + n - 1) n ≠ 0 := fun h0 ↦ by
        have := factorial_mul_choose_add_sub_one s n; rw [h0, mul_zero] at this
        exact hprod_ne this.symm
      rw [hgs, hpow]; field_simp
    have hmain_eq : (1 / (n : ℂ)) * ((n : ℂ) ^ s / Complex.Gamma s) =
        (n : ℂ) ^ (s - 1) * (Complex.Gamma s)⁻¹ := by rw [hpow]; field_simp
    have hdiff : Ring.choose (s + n - 1) n - (1 / (n : ℂ)) * ((n : ℂ) ^ s / Complex.Gamma s) =
        (n : ℂ) ^ (s - 1) * ((n : ℂ) / (s + n) * (Complex.GammaSeq s n)⁻¹ -
          (Complex.Gamma s)⁻¹) := by rw [hseq_eq, hmain_eq, mul_sub]
    have hnorm_pow : ‖(n : ℂ) ^ (s - 1)‖ = (n : ℝ) ^ (ω - 1) := by
      rw [show s - 1 = ((ω - 1 : ℝ) : ℂ) by simp [s], norm_natCast_cpow_ofReal n hn0 (ω - 1)]
    have hrpow_pos : 0 < (n : ℝ) ^ (ω - 1) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) _
    simp only [s] at hdiff ⊢
    rw [hdiff, norm_mul, hnorm_pow, mul_div_cancel_left₀ _ hrpow_pos.ne']
  · filter_upwards [eventually_ne_atTop 0] with n hn0 h0
    have hrpow_pos : 0 < (n : ℝ) ^ (ω - 1) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) _
    linarith

private lemma rpow_natCast_isLittleO_of_lt {a b : ℝ} (hab : a < b) :
    (fun n : ℕ ↦ (n : ℝ) ^ a) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ b) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(b - a))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop
    refine hlim.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn0
    have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    rw [← Real.rpow_sub hpos, show a - b = -(b - a) by ring]
  · filter_upwards [eventually_ne_atTop 0] with n hn0 h0
    have hpos : (0 : ℝ) < (n : ℝ) ^ b :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) b
    linarith

private lemma choose_isLittleO_of_lt {β w : ℝ} (hβ : β < w) :
    (fun n : ℕ ↦ Ring.choose ((β : ℂ) + n - 1) n) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (w - 1)) := by
  by_cases hex : ∃ m : ℕ, β = -(m : ℝ)
  · obtain ⟨m, rfl⟩ := hex
    refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    filter_upwards [eventually_gt_atTop m] with n hn
    have hzero : Ring.choose (((-(m : ℝ) : ℝ) : ℂ) + n - 1) n = 0 := by
      have hprod := factorial_mul_choose_add_sub_one ((-(m : ℝ) : ℝ) : ℂ) n
      have hp0 : (∏ j ∈ Finset.range n, (((-(m : ℝ) : ℝ) : ℂ) + j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hn) (by simp)
      rw [hp0] at hprod
      exact (mul_eq_zero.mp hprod).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    rw [hzero, norm_zero]; positivity
  · push Not at hex
    have hsub := choose_sub_mainTerm_isLittleO hex
    have hmain : (fun n : ℕ ↦ (1 / (n : ℂ)) * ((n : ℂ) ^ (β : ℂ) / Complex.Gamma (β : ℂ)))
        =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (β - 1)) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨‖(Complex.Gamma (β : ℂ))⁻¹‖, ?_⟩
      filter_upwards [eventually_ne_atTop 0] with n hn0
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      have hpow : (1 / (n : ℂ)) * ((n : ℂ) ^ (β : ℂ) / Complex.Gamma (β : ℂ)) =
          (n : ℂ) ^ ((β - 1 : ℝ) : ℂ) * (Complex.Gamma (β : ℂ))⁻¹ := by
        have hp : (n : ℂ) ^ (β : ℂ) = (n : ℂ) ^ ((β - 1 : ℝ) : ℂ) * (n : ℂ) := by
          rw [show (β : ℂ) = ((β - 1 : ℝ) : ℂ) + 1 by push_cast; ring,
            Complex.cpow_add _ _ hnC, Complex.cpow_one]
        rw [hp]; field_simp
      have hrpow_pos : 0 ≤ (n : ℝ) ^ (β - 1) := Real.rpow_nonneg (Nat.cast_nonneg n) _
      rw [hpow, norm_mul, norm_natCast_cpow_ofReal n hn0 (β - 1),
        Real.norm_of_nonneg hrpow_pos, mul_comm]
    have hch_O : (fun n : ℕ ↦ Ring.choose ((β : ℂ) + n - 1) n) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (β - 1)) := by
      simpa using hsub.isBigO.add hmain
    exact hch_O.trans_isLittleO (rpow_natCast_isLittleO_of_lt (by linarith))

private lemma scale_div_pow_isLittleO {f : ℕ → ℂ} {g : ℕ → ℝ} {α : ℂ} {r : ℝ}
    (hr : 0 < r) (hα : ‖α‖ = r) (hf : f =o[atTop] g) :
    (fun n : ℕ ↦ f n / α ^ n) =o[atTop] (fun n : ℕ ↦ r ^ (-(n : ℤ)) * g n) := by
  rw [Asymptotics.isLittleO_iff] at hf ⊢
  intro c hc
  filter_upwards [hf hc] with n hn
  have hrn : 0 ≤ r ^ (-(n : ℤ)) := zpow_nonneg hr.le _
  rw [norm_div, norm_pow, hα, norm_mul, Real.norm_of_nonneg hrn, zpow_neg, zpow_natCast,
    div_eq_inv_mul, mul_left_comm c]
  exact mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr (pow_nonneg hr.le n))

/-! ### 3. Slit-Plane Analyticity, Difference-Quotient Expansion, and Derivative Bounds -/

private lemma mem_slitPlane_one_sub_div {r : ℝ} {α z : ℂ} (hr : 0 < r) (hα : ‖α‖ = r)
    (hz : z ∈ Metric.closedBall (0 : ℂ) r) (hne : z ≠ α) :
    1 - z / α ∈ Complex.slitPlane := by
  have hα0 : α ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hα; linarith
  let w : ℂ := z / α
  have hw_norm : ‖w‖ ≤ 1 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [norm_div, hα]
    exact div_le_one_of_le₀ hz hr.le
  have hw_ne : w ≠ 1 := fun hw1 ↦ hne ((div_eq_one_iff_eq hα0).mp hw1)
  rw [Complex.mem_slitPlane_iff]
  by_contra! h
  obtain ⟨hre, him⟩ := h
  have hw_im : w.im = 0 := by
    simp only [Complex.sub_im, Complex.one_im, zero_sub, neg_eq_zero] at him; exact him
  have hw_re_ge : 1 ≤ w.re := by
    simp only [Complex.sub_re, Complex.one_re] at hre; linarith
  have hw_re_le : w.re ≤ 1 := (le_abs_self w.re).trans ((Complex.abs_re_le_norm w).trans hw_norm)
  have hw_re : w.re = 1 := le_antisymm hw_re_le hw_re_ge
  exact hw_ne (Complex.ext (by simp [hw_re]) (by simp [hw_im]))

private lemma analyticAt_one_sub_div_cpow {r : ℝ} {α z : ℂ} (hr : 0 < r) (hα : ‖α‖ = r)
    (hz : z ∈ Metric.closedBall (0 : ℂ) r) (hne : z ≠ α) (s : ℂ) :
    AnalyticAt ℂ (fun w : ℂ ↦ (1 - w / α) ^ s) z := by
  refine AnalyticAt.cpow ?_ analyticAt_const (mem_slitPlane_one_sub_div hr hα hz hne)
  exact analyticAt_const.sub (analyticAt_id.mul analyticAt_const)

private lemma hasSum_one_sub_div_cpow_neg {r : ℝ} {α z : ℂ} (hr : 0 < r) (hα : ‖α‖ = r)
    (hz : z ∈ Metric.ball (0 : ℂ) r) (s : ℂ) :
    HasSum (fun n : ℕ ↦ z ^ n * (Ring.choose (s + n - 1) n / α ^ n))
      ((1 - z / α) ^ (-s)) := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hw : z / α ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, norm_div, hα, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ((div_lt_one hr).mpr hz)
  have hbin := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero s).hasSum hw
  simp only [zero_add, FormalMultilinearSeries.apply_eq_pow_smul_coeff,
    FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul] at hbin
  rw [Complex.cpow_neg, ← one_div]
  refine hbin.congr_fun fun n ↦ ?_
  rw [div_pow]; ring

private lemma factor_taylor_dslope {α : ℂ} (hα0 : α ≠ 0) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g α)
    (M : ℕ) :
    ∃ (b : ℕ → ℂ) (q : ℂ → ℂ),
      b 0 = g α ∧ AnalyticAt ℂ q α ∧
      ∀ z : ℂ, g z = (∑ ℓ ∈ Finset.range M, b ℓ * (1 - z / α) ^ ℓ) +
        (1 - z / α) ^ M * q z := by
  induction M with
  | zero => exact ⟨fun _ ↦ g α, g, rfl, hg, fun _ ↦ by simp⟩
  | succ M ih =>
    obtain ⟨b, q, hb0, hq, hgz⟩ := ih
    refine ⟨fun ℓ ↦ if ℓ = M then q α else b ℓ, fun z ↦ -α * dslope q α z, ?_, ?_, ?_⟩
    · rcases eq_or_ne M 0 with rfl | hM0
      · simp only [↓reduceIte]
        have h0 := hgz α; simp [div_self hα0] at h0; exact h0.symm
      · simp [hM0.symm, hb0]
    · exact analyticAt_const.mul (hq.dslope α)
    · intro z
      have hd := sub_smul_dslope q α z
      rw [smul_eq_mul] at hd
      have hqz : q z = q α + (1 - z / α) * (-α * dslope q α z) := by
        have hlin : (1 - z / α) * (-α) = z - α := by field_simp; ring
        calc q z = q α + (z - α) * dslope q α z := by linear_combination -hd
          _ = q α + (1 - z / α) * (-α) * dslope q α z := by rw [hlin]
          _ = q α + (1 - z / α) * (-α * dslope q α z) := by ring
      rw [hgz z, Finset.sum_range_succ, pow_succ, hqz]
      simp only [↓reduceIte]
      have hsum : ∑ x ∈ Finset.range M, (if x = M then q α else b x) * (1 - z / α) ^ x =
          ∑ x ∈ Finset.range M, b x * (1 - z / α) ^ x := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hne : x ≠ M := Nat.ne_of_lt (Finset.mem_range.mp hx)
        simp [hne]
      rw [hsum]; ring

private lemma exists_iteratedDeriv_one_sub_div_cpow {r : ℝ} {α : ℂ} (hr : 0 < r) (hα : ‖α‖ = r)
    (β : ℝ) (k : ℕ) :
    ∃ c : ℂ, ∀ z ∈ Metric.ball (0 : ℂ) r,
      iteratedDeriv k (fun w : ℂ ↦ (1 - w / α) ^ (β : ℂ)) z =
        c * (1 - z / α) ^ ((β - k : ℝ) : ℂ) := by
  have hα0 : α ≠ 0 := by intro h0; rw [h0, norm_zero] at hα; linarith
  induction k with
  | zero => refine ⟨1, fun z _ ↦ ?_⟩; simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c * ((β - k : ℝ) : ℂ) * (-α⁻¹), fun z hz ↦ ?_⟩
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv k (fun w : ℂ ↦ (1 - w / α) ^ (β : ℂ)) =ᶠ[𝓝 z]
        fun w : ℂ ↦ c * (1 - w / α) ^ ((β - k : ℝ) : ℂ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw; exact hc w hw
    rw [heq.deriv_eq]
    have hslit : 1 - z / α ∈ Complex.slitPlane := by
      refine mem_slitPlane_one_sub_div hr hα (Metric.ball_subset_closedBall hz) ?_
      intro hza; rw [Metric.mem_ball, dist_zero_right, hza, hα] at hz; exact lt_irrefl r hz
    have hdiff : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - w / α) z :=
      (differentiableAt_const _).sub (differentiableAt_id.div_const α)
    rw [deriv_const_mul_field, _root_.deriv_cpow_const hdiff hslit]
    have hd1 : deriv (fun w : ℂ ↦ 1 - w / α) z = -α⁻¹ := by
      have : (fun w : ℂ ↦ 1 - w / α) = fun w : ℂ ↦ 1 + (-α⁻¹) * w := by
        ext w; field_simp; ring
      rw [this, deriv_const_add, deriv_const_mul_field, deriv_id'']; ring
    rw [hd1, show ((β - k : ℝ) : ℂ) - 1 = ((β - (k + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring]
    ring

private lemma norm_iteratedDeriv_one_sub_div_cpow_mul_bounded {r : ℝ} {α : ℂ}
    (hr : 0 < r) (hα : ‖α‖ = r) {β : ℝ} {m : ℕ} (hβ : (m : ℝ) < β)
    {q : ℂ → ℂ} (hq : AnalyticAt ℂ q α) :
    ∃ U ∈ 𝓝 α, IsOpen U ∧ ∃ B : ℝ, ∀ z ∈ U ∩ Metric.ball (0 : ℂ) r,
      ‖iteratedDeriv m (fun w : ℂ ↦ (1 - w / α) ^ (β : ℂ) * q w) z‖ ≤ B := by
  obtain ⟨δ, hδ, hq_ball⟩ := hq.exists_ball_analyticOnNhd
  let U := Metric.ball α (δ / 2)
  have hU_sub : Metric.closedBall α (δ / 2) ⊆ Metric.ball α δ :=
    Metric.closedBall_subset_ball (half_lt_self hδ)
  have hq_bdd : ∀ j : ℕ, ∃ Q : ℝ, 0 ≤ Q ∧ ∀ z ∈ U, ‖iteratedDeriv j q z‖ ≤ Q := by
    intro j
    have han : AnalyticOnNhd ℂ (iteratedDeriv j q) (Metric.ball α δ) := by
      rw [iteratedDeriv_eq_iterate]; exact hq_ball.iterated_deriv j
    obtain ⟨Q, hQ⟩ := (isCompact_closedBall α (δ / 2)).exists_bound_of_continuousOn
      (han.continuousOn.mono hU_sub)
    exact ⟨max Q 0, le_max_right _ _, fun z hz ↦
      (hQ z (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _)⟩
  choose Q hQ0 hQbdd using hq_bdd
  choose c hc using fun k ↦ exists_iteratedDeriv_one_sub_div_cpow hr hα β k
  refine ⟨U, Metric.ball_mem_nhds α (half_pos hδ), Metric.isOpen_ball,
    ∑ k ∈ Finset.range (m + 1),
      (m.choose k : ℝ) * ‖c k‖ * (2 : ℝ) ^ (β - k) * Q (m - k), fun z ⟨hzU, hzB⟩ ↦ ?_⟩
  have hz_ne : z ≠ α := by
    intro hza; rw [Metric.mem_ball, dist_zero_right, hza, hα] at hzB; exact lt_irrefl r hzB
  have hf_an : AnalyticAt ℂ (fun w : ℂ ↦ (1 - w / α) ^ (β : ℂ)) z :=
    analyticAt_one_sub_div_cpow hr hα (Metric.ball_subset_closedBall hzB) hz_ne (β : ℂ)
  have hq_an : AnalyticAt ℂ q z := hq_ball z (hU_sub (Metric.ball_subset_closedBall hzU))
  rw [iteratedDeriv_fun_mul hf_an.contDiffAt hq_an.contDiffAt]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  have hk_le : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hβk_pos : 0 < β - k := by have : (k : ℝ) ≤ m := Nat.cast_le.mpr hk_le; linarith
  rw [norm_mul, norm_mul, RCLike.norm_natCast, hc k z hzB, norm_mul]
  have hslit : 1 - z / α ∈ Complex.slitPlane :=
    mem_slitPlane_one_sub_div hr hα (Metric.ball_subset_closedBall hzB) hz_ne
  have h1z_ne : 1 - z / α ≠ 0 := Complex.slitPlane_ne_zero hslit
  have h1z_pos : 0 < ‖1 - z / α‖ := norm_pos_iff.mpr h1z_ne
  have hnorm_cpow : ‖(1 - z / α) ^ ((β - k : ℝ) : ℂ)‖ ≤ (2 : ℝ) ^ (β - k) := by
    have hnorm_eq : ‖(1 - z / α) ^ ((β - k : ℝ) : ℂ)‖ = ‖1 - z / α‖ ^ (β - k) := by
      rw [Complex.cpow_def_of_ne_zero h1z_ne, Complex.norm_exp, Real.rpow_def_of_pos h1z_pos]
      congr 1; simp [Complex.mul_re, Complex.log_re]
    rw [hnorm_eq]
    have hle2 : ‖1 - z / α‖ ≤ 2 := by
      rw [Metric.mem_ball, dist_zero_right] at hzB
      calc ‖1 - z / α‖ ≤ ‖(1 : ℂ)‖ + ‖z / α‖ := norm_sub_le _ _
        _ = 1 + ‖z‖ / r := by rw [norm_one, norm_div, hα]
        _ ≤ 1 + 1 := by linarith [(div_lt_one hr).mpr hzB]
        _ = 2 := by norm_num
    exact Real.rpow_le_rpow h1z_pos.le hle2 hβk_pos.le
  rw [← mul_assoc (m.choose k : ℝ) ‖c k‖]
  refine mul_le_mul (mul_le_mul_of_nonneg_left hnorm_cpow (by positivity))
    (hQbdd (m - k) z hzU) (norm_nonneg _) (by positivity)

private lemma local_analytic_iteratedDeriv_bounded {f : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀)
    (m : ℕ) :
    ∃ U ∈ 𝓝 z₀, IsOpen U ∧ ∃ B : ℝ, ∀ z ∈ U, ‖iteratedDeriv m f z‖ ≤ B := by
  obtain ⟨δ, hδ, hball⟩ := hf.exists_ball_analyticOnNhd
  have han : AnalyticOnNhd ℂ (iteratedDeriv m f) (Metric.ball z₀ δ) := by
    rw [iteratedDeriv_eq_iterate]; exact hball.iterated_deriv m
  have hcont : ContinuousOn (iteratedDeriv m f) (Metric.closedBall z₀ (δ / 2)) :=
    han.continuousOn.mono (Metric.closedBall_subset_ball (half_lt_self hδ))
  obtain ⟨B, hB⟩ := (isCompact_closedBall z₀ (δ / 2)).exists_bound_of_continuousOn hcont
  exact ⟨Metric.ball z₀ (δ / 2), Metric.ball_mem_nhds z₀ (half_pos hδ), Metric.isOpen_ball, B,
    fun z hz ↦ hB z (Metric.ball_subset_closedBall hz)⟩

private lemma ratio_factorial_le_pow_mul_rpow (m n : ℕ) (hn : 2 * m + 1 ≤ n) :
    ((n - m).factorial : ℝ) / (n.factorial : ℝ) ≤ (2 : ℝ) ^ m * (n : ℝ) ^ (-(m : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have haux : ∀ k ≤ m,
      (n : ℝ) ^ k * ((n - k).factorial : ℝ) ≤ (2 : ℝ) ^ k * (n.factorial : ℝ) := by
    intro k hk
    induction k with
    | zero => simp
    | succ j ih =>
      have hstep := ih (Nat.le_of_succ_le hk)
      have hfact : (n - j).factorial = (n - j) * (n - (j + 1)).factorial := by
        have h1 : n - j = (n - (j + 1)) + 1 := by omega
        rw [h1, Nat.factorial_succ]
      have hn_le : (n : ℝ) ≤ 2 * ((n - j : ℕ) : ℝ) := by
        have hnj : n ≤ 2 * (n - j) := by omega
        exact_mod_cast hnj
      have hmul : (n : ℝ) * ((n - (j + 1)).factorial : ℝ) ≤ 2 * ((n - j).factorial : ℝ) := by
        rw [hfact, Nat.cast_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hn_le (Nat.cast_nonneg _)
      calc (n : ℝ) ^ (j + 1) * ((n - (j + 1)).factorial : ℝ)
          = (n : ℝ) ^ j * ((n : ℝ) * ((n - (j + 1)).factorial : ℝ)) := by ring
        _ ≤ (n : ℝ) ^ j * (2 * ((n - j).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul (pow_nonneg (Nat.cast_nonneg _) _)
        _ = 2 * ((n : ℝ) ^ j * ((n - j).factorial : ℝ)) := by ring
        _ ≤ 2 * ((2 : ℝ) ^ j * (n.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = (2 : ℝ) ^ (j + 1) * (n.factorial : ℝ) := by ring
  have hm := haux m le_rfl
  have hfact_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ m := pow_pos hn_pos m
  rw [Real.rpow_neg hn_pos.le, Real.rpow_natCast, div_le_iff₀ hfact_pos]
  calc ((n - m).factorial : ℝ)
      = ((n : ℝ) ^ m)⁻¹ * ((n : ℝ) ^ m * ((n - m).factorial : ℝ)) := by field_simp
    _ ≤ ((n : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m * (n.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hpow_pos.le)
    _ = (2 : ℝ) ^ m * ((n : ℝ) ^ m)⁻¹ * (n.factorial : ℝ) := by ring

private lemma analyticAt_fun_sum {ι' : Type*} (s : Finset ι') {f : ι' → ℂ → ℂ} {z : ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z) :
    AnalyticAt ℂ (fun w ↦ ∑ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ ↦ (0 : ℂ)) z)
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isLittleO_fun_sum {ι' : Type*} {E : Type*} [NormedAddCommGroup E]
    (s : Finset ι') {f : ι' → ℕ → E} {g : ℕ → ℝ}
    (hf : ∀ i ∈ s, f i =o[atTop] g) :
    (fun n ↦ ∑ i ∈ s, f i n) =o[atTop] g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Asymptotics.isLittleO_iff]
    intro c _; filter_upwards with n; simp only [Finset.sum_empty, norm_zero]; positivity
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 4. Bender's Algebraic Singularity Asymptotics Theorem -/

/-- **Bender's Algebraic Singularity Theorem (all terms form)** (Bender 1974, Theorem 2): if
$A(z) = \sum_{n \ge 0} a_n z^n$ has only algebraic singularities $\{(t_i)_{i \in I}\}$ on its
circle of convergence $|z| = r$ and $w = \max_{i \in I} \omega_i$, then
$$
  a_n - \frac{1}{n} \sum_{i \in I}
    \frac{g_i(\alpha_i) \, n^{\omega_i}}{\Gamma(\omega_i) \, \alpha_i^n}
  = o\!\left(r^{-n} n^{w - 1}\right) \qquad (n \to \infty).
$$ -/
theorem HasAlgebraicCircleSingularities.coeff_sub_sum_isLittleO
    {A : ℂ → ℂ} {a : ℕ → ℂ} {r : ℝ} {ι : Type*} {I : Finset ι}
    {t : ι → AlgebraicSingularTerm r}
    (hA : HasAlgebraicCircleSingularities A a r I t) (hI : I.Nonempty) :
    (fun n : ℕ ↦ a n - (1 / (n : ℂ)) * ∑ i ∈ I,
        (t i).factor (t i).loc * (n : ℂ) ^ ((t i).weight : ℂ) /
          (Complex.Gamma ((t i).weight : ℂ) * (t i).loc ^ n))
      =o[atTop]
      (fun n : ℕ ↦ r ^ (-(n : ℤ)) * (n : ℝ) ^ (I.sup' hI (fun j ↦ (t j).weight) - 1)) := by
  classical
  let w : ℝ := I.sup' hI (fun j ↦ (t j).weight)
  have hr : 0 < r := hA.radius_pos
  let m : ℕ := ⌊max (0 : ℝ) (2 - w)⌋₊ + 1
  have hm_lt : -(m : ℝ) < w - 1 := by
    have h1 : max (0 : ℝ) (2 - w) < (m : ℝ) := by
      dsimp [m]; push_cast; exact Nat.lt_floor_add_one _
    have h2 : 2 - w ≤ max (0 : ℝ) (2 - w) := le_max_right _ _
    linarith
  let M : ℕ := ⌊max (0 : ℝ) w⌋₊ + m + 2
  have hM_gt : ∀ i ∈ I, (m : ℝ) < (M : ℝ) - (t i).weight := by
    intro i hi
    have hwi : (t i).weight ≤ w := Finset.le_sup' (fun j ↦ (t j).weight) hi
    have hw_max : w ≤ max (0 : ℝ) w := le_max_right _ _
    have hfl : max (0 : ℝ) w < (⌊max (0 : ℝ) w⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hM_cast : (M : ℝ) = (⌊max (0 : ℝ) w⌋₊ : ℝ) + (m : ℝ) + 2 := by
      dsimp [M]; push_cast; ring
    linarith
  have hloc_ne : ∀ x : {i // i ∈ I}, (t x.val).loc ≠ 0 := by
    intro x h0
    have hn := (t x.val).norm_loc
    rw [h0, norm_zero] at hn; linarith
  choose b q hb0 hq_an hfactor_eq using fun x : {i // i ∈ I} ↦
    factor_taylor_dslope (hloc_ne x) (t x.val).analyticAt_factor M
  let P : ℂ → ℂ := fun z ↦
    ∑ x ∈ I.attach, ∑ ℓ ∈ Finset.range M,
      b x ℓ * (1 - z / (t x.val).loc) ^ (-(((t x.val).weight - (ℓ : ℝ) : ℝ) : ℂ))
  let H : ℂ → ℂ := fun z ↦ A z - P z
  let p_coeff : ℕ → ℂ := fun n ↦
    ∑ x ∈ I.attach, ∑ ℓ ∈ Finset.range M,
      b x ℓ * (Ring.choose ((((t x.val).weight - (ℓ : ℝ) : ℝ) : ℂ) + n - 1) n /
        (t x.val).loc ^ n)
  let h_coeff : ℕ → ℂ := fun n ↦ a n - p_coeff n
  -- Step 1: Power series of H on ball 0 r and relation to iteratedDeriv n H 0.
  have hA_sum : ∀ z ∈ Metric.ball (0 : ℂ) r, HasSum (fun n : ℕ ↦ z ^ n * a n) (A z) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have he : z ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal r) := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
      exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr hz
    have hs := hA.hasFPowerSeriesOnBall.hasSum he
    simp only [zero_add, FormalMultilinearSeries.apply_eq_pow_smul_coeff,
      FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul] at hs
    exact hs
  have hP_sum : ∀ z ∈ Metric.ball (0 : ℂ) r, HasSum (fun n : ℕ ↦ z ^ n * p_coeff n) (P z) := by
    intro z hz
    dsimp only [P, p_coeff]
    simp_rw [mul_sum]
    refine hasSum_sum fun x _ ↦ hasSum_sum fun ℓ _ ↦ ?_
    have hs := hasSum_one_sub_div_cpow_neg hr (t x.val).norm_loc hz
      ((((t x.val).weight - (ℓ : ℝ) : ℝ) : ℂ))
    refine (hs.mul_left (b x ℓ)).congr_fun fun n ↦ ?_
    ring
  have hH_fpower : HasFPowerSeriesAt H (.ofScalars ℂ h_coeff) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with z hz
    simp only [zero_add, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]
    refine ((hA_sum z hz).sub (hP_sum z hz)).congr_fun fun n ↦ ?_
    dsimp [h_coeff]; ring
  have hh_coeff_eq : ∀ n : ℕ, h_coeff n = iteratedDeriv n H 0 / (n.factorial : ℂ) := by
    intro n
    have hsub0 : HasFPowerSeriesAt 0
        (FormalMultilinearSeries.ofScalars ℂ h_coeff -
          FormalMultilinearSeries.ofScalars ℂ fun k ↦ iteratedDeriv k H 0 / (k.factorial : ℂ))
        0 := by
      simpa [sub_self] using hH_fpower.sub hH_fpower.analyticAt.hasFPowerSeriesAt
    have hdiff := hsub0.apply_eq_zero n (1 : ℂ)
    simp only [FormalMultilinearSeries.sub_apply, sub_apply,
      FormalMultilinearSeries.apply_eq_pow_smul_coeff, FormalMultilinearSeries.coeff_ofScalars,
      one_pow, smul_eq_mul, one_mul, sub_eq_zero] at hdiff
    exact hdiff
  have hH_an_ball : AnalyticOnNhd ℂ H (Metric.ball (0 : ℂ) r) := by
    intro z hz
    have hA_an : AnalyticAt ℂ A z := by
      rw [Metric.mem_ball, dist_zero_right] at hz
      have he : z ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal r) := by
        rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
        exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr hz
      simpa using hA.hasFPowerSeriesOnBall.analyticAt_of_mem he
    have hP_an : AnalyticAt ℂ P z := by
      dsimp only [P]
      refine analyticAt_fun_sum _ fun x _ ↦ analyticAt_fun_sum _ fun ℓ _ ↦ ?_
      refine analyticAt_const.mul (analyticAt_one_sub_div_cpow hr (t x.val).norm_loc
        (Metric.ball_subset_closedBall hz) ?_ _)
      intro hza
      rw [Metric.mem_ball, dist_zero_right, hza, (t x.val).norm_loc] at hz
      exact lt_irrefl r hz
    exact hA_an.sub hP_an
  -- Step 2: Local boundedness of iteratedDeriv m H around every point of closedBall 0 r.
  have hlocal_bdd : ∀ z₀ ∈ Metric.closedBall (0 : ℂ) r,
      ∃ U ∈ 𝓝 z₀, IsOpen U ∧ ∃ B : ℝ, ∀ z ∈ U ∩ Metric.ball (0 : ℂ) r,
        ‖iteratedDeriv m H z‖ ≤ B := by
    intro z₀ hz₀
    by_cases hex : ∃ i ∈ I, z₀ = (t i).loc
    · obtain ⟨i₀, hi₀, rfl⟩ := hex
      let ζ : ℂ := (t i₀).loc
      obtain ⟨J, h_bg, hJ_iff, hh_bg_an, hA_loc⟩ := hA.local_expansion i₀ hi₀
      rw [eventually_nhdsWithin_iff] at hA_loc
      obtain ⟨V, hV_eq, hV_open, hζV⟩ := eventually_nhds_iff.mp hA_loc
      let S_eq : Finset {i // i ∈ I} := I.attach.filter fun x ↦ (t x.val).loc = ζ
      let S_ne : Finset {i // i ∈ I} := I.attach.filter fun x ↦ (t x.val).loc ≠ ζ
      let G_an : ℂ → ℂ := fun z ↦ h_bg z - ∑ x ∈ S_ne, ∑ ℓ ∈ Finset.range M,
        b x ℓ * (1 - z / (t x.val).loc) ^ (-(((t x.val).weight - (ℓ : ℝ) : ℝ) : ℂ))
      let G_sing : {i // i ∈ I} → ℂ → ℂ := fun x z ↦
        (1 - z / ζ) ^ (((M : ℝ) - (t x.val).weight : ℝ) : ℂ) * q x z
      let G : ℂ → ℂ := fun z ↦ G_an z + ∑ x ∈ S_eq, G_sing x z
      have hHG_eqOn : Set.EqOn H G (V ∩ Metric.ball (0 : ℂ) r) := by
        intro z ⟨hzV, hzB⟩
        have hAz := hV_eq z hzV hzB
        have hJ_sum : (∑ i ∈ J, (1 - z / ζ) ^ (-((t i).weight : ℂ)) * (t i).factor z) =
            ∑ x ∈ S_eq, (1 - z / (t x.val).loc) ^ (-((t x.val).weight : ℂ)) *
              (t x.val).factor z := by
          refine Finset.sum_bij (fun i hi ↦ ⟨i, (hJ_iff i).mp hi |>.1⟩) ?_ ?_ ?_ ?_
          · intro i hi
            exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (hJ_iff i).mp hi |>.2⟩
          · intro i₁ _ i₂ _ h12; exact congrArg Subtype.val h12
          · intro x hx
            obtain ⟨_, hx_loc⟩ := Finset.mem_filter.mp hx
            exact ⟨x.val, (hJ_iff x.val).mpr ⟨x.property, hx_loc⟩, Subtype.ext rfl⟩
          · intro i hi; dsimp only; rw [(hJ_iff i).mp hi |>.2]
        have hP_split : P z =
            (∑ x ∈ S_eq, ∑ ℓ ∈ Finset.range M,
              b x ℓ * (1 - z / (t x.val).loc) ^ (-(((t x.val).weight - (ℓ : ℝ) : ℝ) : ℂ))) +
            (∑ x ∈ S_ne, ∑ ℓ ∈ Finset.range M,
              b x ℓ * (1 - z / (t x.val).loc) ^ (-(((t x.val).weight - (ℓ : ℝ) : ℝ) : ℂ))) := by
          dsimp only [P, S_eq, S_ne]
          exact (Finset.sum_filter_add_sum_filter_not I.attach (fun x ↦ (t x.val).loc = ζ) _).symm
        have hsing_cancel : ∀ x ∈ S_eq,
            (1 - z / (t x.val).loc) ^ (-((t x.val).weight : ℂ)) * (t x.val).factor z -
              (∑ ℓ ∈ Finset.range M,
                b x ℓ * (1 - z / (t x.val).loc) ^ (-(((t x.val).weight - (ℓ : ℝ) : ℝ) : ℂ))) =
              G_sing x z := by
          intro x hx
          have hx_loc : (t x.val).loc = ζ := (Finset.mem_filter.mp hx).2
          have hz_ne : z ≠ ζ := by
            intro hzζ
            rw [Metric.mem_ball, dist_zero_right, hzζ, (t i₀).norm_loc] at hzB
            exact lt_irrefl r hzB
          have hslit : 1 - z / ζ ∈ Complex.slitPlane :=
            mem_slitPlane_one_sub_div hr (t i₀).norm_loc (Metric.ball_subset_closedBall hzB) hz_ne
          have h1z_ne : 1 - z / ζ ≠ 0 := Complex.slitPlane_ne_zero hslit
          rw [hfactor_eq x z, hx_loc, mul_add, mul_sum]
          have hsum_eq : (∑ ℓ ∈ Finset.range M,
              (1 - z / ζ) ^ (-((t x.val).weight : ℂ)) * (b x ℓ * (1 - z / ζ) ^ ℓ)) =
              ∑ ℓ ∈ Finset.range M,
                b x ℓ * (1 - z / ζ) ^ (-(((t x.val).weight - (ℓ : ℝ) : ℝ) : ℂ)) := by
            refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
            have hexp : (1 - z / ζ) ^ (-((t x.val).weight : ℂ)) * (1 - z / ζ) ^ ℓ =
                (1 - z / ζ) ^ (-(((t x.val).weight - (ℓ : ℝ) : ℝ) : ℂ)) := by
              rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ h1z_ne]
              congr 1; push_cast; ring
            calc (1 - z / ζ) ^ (-((t x.val).weight : ℂ)) * (b x ℓ * (1 - z / ζ) ^ ℓ)
                = b x ℓ * ((1 - z / ζ) ^ (-((t x.val).weight : ℂ)) * (1 - z / ζ) ^ ℓ) := by ring
              _ = b x ℓ * (1 - z / ζ) ^ (-(((t x.val).weight - (ℓ : ℝ) : ℝ) : ℂ)) := by rw [hexp]
          have hrem_eq : (1 - z / ζ) ^ (-((t x.val).weight : ℂ)) * ((1 - z / ζ) ^ M * q x z) =
              G_sing x z := by
            dsimp [G_sing]
            rw [← mul_assoc, ← Complex.cpow_natCast, ← Complex.cpow_add _ _ h1z_ne]
            congr 2; push_cast; ring
          rw [hsum_eq, hrem_eq]; ring
        dsimp only [H, G, G_an]
        rw [hAz, hJ_sum, hP_split]
        have hdiff_sum :
            (∑ x ∈ S_eq, (1 - z / (t x.val).loc) ^ (-((t x.val).weight : ℂ)) * (t x.val).factor z) -
              (∑ x ∈ S_eq, ∑ ℓ ∈ Finset.range M,
                b x ℓ * (1 - z / (t x.val).loc) ^ (-(((t x.val).weight - (ℓ : ℝ) : ℝ) : ℂ))) =
              ∑ x ∈ S_eq, G_sing x z := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl hsing_cancel
        linear_combination hdiff_sum
      have hG_an_at : AnalyticAt ℂ G_an ζ := by
        refine hh_bg_an.sub
          (analyticAt_fun_sum _ fun x hx ↦ analyticAt_fun_sum _ fun ℓ _ ↦ ?_)
        have hx_ne : ζ ≠ (t x.val).loc := fun h ↦ (Finset.mem_filter.mp hx).2 h.symm
        exact analyticAt_const.mul
          (analyticAt_one_sub_div_cpow hr (t x.val).norm_loc hz₀ hx_ne _)
      obtain ⟨U₀, hU₀_nhds, hU₀_open, B₀, hB₀⟩ := local_analytic_iteratedDeriv_bounded hG_an_at m
      obtain ⟨δ₀, hδ₀, hG_an_ball⟩ := hG_an_at.exists_ball_analyticOnNhd
      have hsing_bdd : ∀ x : {x // x ∈ S_eq},
          ∃ Ux ∈ 𝓝 ζ, IsOpen Ux ∧ (∀ z ∈ Ux, AnalyticAt ℂ (q x.val) z) ∧
            ∃ Bx : ℝ, ∀ z ∈ Ux ∩ Metric.ball (0 : ℂ) r,
              ‖iteratedDeriv m (G_sing x.val) z‖ ≤ Bx := by
        intro x
        have hx_loc : (t x.val.val).loc = ζ := (Finset.mem_filter.mp x.property).2
        have hq_ζ : AnalyticAt ℂ (q x.val) ζ := hx_loc ▸ hq_an x.val
        obtain ⟨δq, hδq, hq_ball⟩ := hq_ζ.exists_ball_analyticOnNhd
        obtain ⟨Ux', hUx'_nhds, hUx'_open, Bx, hBx⟩ :=
          norm_iteratedDeriv_one_sub_div_cpow_mul_bounded hr (t i₀).norm_loc
            (hM_gt x.val.val x.val.property) hq_ζ
        refine ⟨Ux' ∩ Metric.ball ζ δq,
          Filter.inter_mem hUx'_nhds (Metric.ball_mem_nhds ζ hδq),
          hUx'_open.inter Metric.isOpen_ball, fun z hz ↦ hq_ball z hz.2, Bx,
          fun z ⟨hzU, hzB⟩ ↦ hBx z ⟨hzU.1, hzB⟩⟩
      choose Ux hUx_nhds hUx_open hUx_qan Bx hBx using hsing_bdd
      let U : Set ℂ := V ∩ (U₀ ∩ Metric.ball ζ δ₀) ∩ ⋂ x : {x // x ∈ S_eq}, Ux x
      have hU_open : IsOpen U :=
        (hV_open.inter (hU₀_open.inter Metric.isOpen_ball)).inter
          (isOpen_iInter_of_finite fun x ↦ hUx_open x)
      have hU_nhds : U ∈ 𝓝 ζ := by
        refine Filter.inter_mem (Filter.inter_mem (hV_open.mem_nhds hζV) ?_) ?_
        · exact Filter.inter_mem hU₀_nhds (Metric.ball_mem_nhds ζ hδ₀)
        · exact Filter.iInter_mem.mpr fun x ↦ hUx_nhds x
      refine ⟨U, hU_nhds, hU_open, B₀ + ∑ x : {x // x ∈ S_eq}, Bx x, fun z ⟨hzU, hzB⟩ ↦ ?_⟩
      have hzV : z ∈ V := hzU.1.1
      have hzU0 : z ∈ U₀ := hzU.1.2.1
      have hzδ0 : z ∈ Metric.ball ζ δ₀ := hzU.1.2.2
      have hUz : ∀ x : {x // x ∈ S_eq}, z ∈ Ux x := Set.mem_iInter.mp hzU.2
      have hopen_UB : IsOpen (U ∩ Metric.ball (0 : ℂ) r) := hU_open.inter Metric.isOpen_ball
      have heq_on_UB : Set.EqOn H G (U ∩ Metric.ball (0 : ℂ) r) :=
        fun w ⟨hwU, hwB⟩ ↦ hHG_eqOn ⟨hwU.1.1, hwB⟩
      rw [heq_on_UB.iteratedDeriv_of_isOpen hopen_UB m ⟨hzU, hzB⟩]
      have hz_ne : z ≠ ζ := by
        intro hzζ
        rw [Metric.mem_ball, dist_zero_right, hzζ, (t i₀).norm_loc] at hzB
        exact lt_irrefl r hzB
      have hsing_cd : ∀ x ∈ S_eq, ContDiffAt ℂ m (G_sing x) z := by
        intro x hx
        have hf1 : AnalyticAt ℂ
            (fun w : ℂ ↦ (1 - w / ζ) ^ (((M : ℝ) - (t x.val).weight : ℝ) : ℂ)) z :=
          analyticAt_one_sub_div_cpow hr (t i₀).norm_loc (Metric.ball_subset_closedBall hzB)
            hz_ne _
        have hf2 : AnalyticAt ℂ (q x) z := hUx_qan ⟨x, hx⟩ z (hUz ⟨x, hx⟩)
        exact (hf1.mul hf2).contDiffAt
      have hGan_cd : ContDiffAt ℂ m G_an z := (hG_an_ball z hzδ0).contDiffAt
      have hsum_cd : ContDiffAt ℂ m (fun w ↦ ∑ x ∈ S_eq, G_sing x w) z :=
        ContDiffAt.sum fun x hx ↦ hsing_cd x hx
      dsimp only [G]
      rw [iteratedDeriv_fun_add hGan_cd hsum_cd, iteratedDeriv_fun_sum hsing_cd]
      refine (norm_add_le _ _).trans (add_le_add (hB₀ z hzU0) ?_)
      refine (norm_sum_le _ _).trans ?_
      rw [← Finset.sum_coe_sort S_eq]
      exact Finset.sum_le_sum fun x _ ↦ hBx x z ⟨hUz x, hzB⟩
    · push Not at hex
      have hA_z0 : AnalyticAt ℂ A z₀ := hA.analyticAt_closedBall z₀ hz₀ hex
      have hP_z0 : AnalyticAt ℂ P z₀ := by
        dsimp only [P]
        refine analyticAt_fun_sum _ fun x _ ↦ analyticAt_fun_sum _ fun ℓ _ ↦ ?_
        exact analyticAt_const.mul
          (analyticAt_one_sub_div_cpow hr (t x.val).norm_loc hz₀ (hex x.val x.property) _)
      obtain ⟨U, hU_nhds, hU_open, B, hB⟩ :=
        local_analytic_iteratedDeriv_bounded (hA_z0.sub hP_z0) m
      exact ⟨U, hU_nhds, hU_open, B, fun z ⟨hzU, _⟩ ↦ hB z hzU⟩
  -- Step 3: Compactness of closedBall 0 r gives a global bound C on ball 0 r.
  choose U hU_nhds hU_open B hB using fun z : {z // z ∈ Metric.closedBall (0 : ℂ) r} ↦
    hlocal_bdd z.val z.property
  have hcover : Metric.closedBall (0 : ℂ) r ⊆ ⋃ z : {z // z ∈ Metric.closedBall (0 : ℂ) r},
    U z := fun z hz ↦ Set.mem_iUnion.mpr ⟨⟨z, hz⟩, mem_of_mem_nhds (hU_nhds ⟨z, hz⟩)⟩
  obtain ⟨F, hF_cover⟩ :=
    (isCompact_closedBall (0 : ℂ) r).elim_finite_subcover U (fun z ↦ hU_open z) hcover
  let C : ℝ := ∑ z ∈ F, max (B z) 0
  have hglobal_bdd : ∀ z ∈ Metric.ball (0 : ℂ) r, ‖iteratedDeriv m H z‖ ≤ C := by
    intro z hzB
    have hz_cl : z ∈ Metric.closedBall (0 : ℂ) r := Metric.ball_subset_closedBall hzB
    obtain ⟨z₀, hz₀F, hzU⟩ := Set.mem_iUnion₂.mp (hF_cover hz_cl)
    calc ‖iteratedDeriv m H z‖ ≤ B z₀ := hB z₀ z ⟨hzU, hzB⟩
      _ ≤ max (B z₀) 0 := le_max_left _ _
      _ ≤ ∑ x ∈ F, max (B x) 0 :=
          Finset.single_le_sum (fun x _ ↦ le_max_right (B x) 0) hz₀F
  -- Step 4: Cauchy estimate on concentric spheres ρ < r, letting ρ → r.
  have hderiv_bound : ∀ n : ℕ, m ≤ n →
      ‖iteratedDeriv n H 0‖ ≤ ((n - m).factorial : ℝ) * C / r ^ (n - m) := by
    intro n hmn
    have hfor_rho : ∀ ρ : ℝ, 0 < ρ → ρ < r →
        ‖iteratedDeriv n H 0‖ ≤ ((n - m).factorial : ℝ) * C / ρ ^ (n - m) := by
      intro ρ hρ0 hρr
      have hm_an : AnalyticOnNhd ℂ (iteratedDeriv m H) (Metric.ball (0 : ℂ) r) := by
        rw [iteratedDeriv_eq_iterate]; exact hH_an_ball.iterated_deriv m
      have hdiff_cl : DiffContOnCl ℂ (iteratedDeriv m H) (Metric.ball (0 : ℂ) ρ) := by
        refine ⟨(hm_an.mono (Metric.ball_subset_ball hρr.le)).differentiableOn, ?_⟩
        rw [closure_ball (0 : ℂ) hρ0.ne']
        exact hm_an.continuousOn.mono (Metric.closedBall_subset_ball hρr)
      have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, ‖iteratedDeriv m H z‖ ≤ C := by
        intro z hz; apply hglobal_bdd z
        rw [Metric.mem_sphere, dist_zero_right] at hz
        rw [Metric.mem_ball, dist_zero_right, hz]; exact hρr
      have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (n - m) hρ0
        hdiff_cl hsphere
      have hiter_add : iteratedDeriv (n - m) (iteratedDeriv m H) 0 = iteratedDeriv n H 0 := by
        rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
          ← Function.iterate_add_apply, Nat.sub_add_cancel hmn, ← iteratedDeriv_eq_iterate]
      rwa [hiter_add] at hcauchy
    let ρ_seq : ℕ → ℝ := fun k ↦ r * (1 - 1 / ((k : ℝ) + 2))
    have hρ_tendsto : Tendsto ρ_seq atTop (𝓝 r) := by
      have h1 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
          fun k ↦ ?_
        dsimp only [Function.comp_apply]; push_cast; ring
      have h2 := tendsto_const_nhds (x := (1 : ℝ)) |>.sub h1
      simpa [ρ_seq] using (tendsto_const_nhds (x := r)).mul h2
    have hlim_rhs : Tendsto (fun k ↦ ((n - m).factorial : ℝ) * C / (ρ_seq k) ^ (n - m))
        atTop (𝓝 (((n - m).factorial : ℝ) * C / r ^ (n - m))) :=
      tendsto_const_nhds.div (hρ_tendsto.pow (n - m)) (pow_ne_zero _ hr.ne')
    refine ge_of_tendsto hlim_rhs ?_
    filter_upwards with k
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hfrac_lt : 1 / ((k : ℝ) + 2) < 1 := by
      rw [div_lt_one hk2]; linarith [Nat.cast_nonneg (α := ℝ) k]
    exact hfor_rho (ρ_seq k) (mul_pos hr (sub_pos.mpr hfrac_lt)) (by
      dsimp [ρ_seq]; nlinarith [div_pos zero_lt_one hk2])
  -- Step 5: Deduce h_coeff = o(r ^ (-n) * n ^ (w - 1)).
  have hh_coeff_littleO :
      h_coeff =o[atTop] (fun n : ℕ ↦ r ^ (-(n : ℤ)) * (n : ℝ) ^ (w - 1)) := by
    have hh_bigO : h_coeff =O[atTop]
        (fun n : ℕ ↦ r ^ (-(n : ℤ)) * (n : ℝ) ^ (-(m : ℝ))) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨C * r ^ m * (2 : ℝ) ^ m, ?_⟩
      filter_upwards [eventually_ge_atTop (2 * m + 1)] with n hn
      have hmn : m ≤ n := by omega
      have hfact_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      have hdb := hderiv_bound n hmn
      have hrf := ratio_factorial_le_pow_mul_rpow m n hn
      have hrn_eq : 1 / r ^ (n - m) = r ^ m * r ^ (-(n : ℤ)) := by
        rw [one_div, ← zpow_natCast r (n - m), ← zpow_neg, ← zpow_natCast r m, ← zpow_add₀ hr.ne']
        congr 1; zify [hmn]; ring
      have hr_nonneg : 0 ≤ r ^ (-(n : ℤ)) * (n : ℝ) ^ (-(m : ℝ)) :=
        mul_nonneg (zpow_nonneg hr.le _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      rw [hh_coeff_eq n, norm_div, RCLike.norm_natCast, Real.norm_of_nonneg hr_nonneg]
      calc ‖iteratedDeriv n H 0‖ / (n.factorial : ℝ)
          ≤ (((n - m).factorial : ℝ) * C / r ^ (n - m)) / (n.factorial : ℝ) :=
            div_le_div_of_nonneg_right hdb hfact_pos.le
        _ = C * (1 / r ^ (n - m)) * (((n - m).factorial : ℝ) / (n.factorial : ℝ)) := by ring
        _ ≤ C * (1 / r ^ (n - m)) * ((2 : ℝ) ^ m * (n : ℝ) ^ (-(m : ℝ))) :=
            mul_le_mul_of_nonneg_left hrf (by positivity)
        _ = C * r ^ m * (2 : ℝ) ^ m * (r ^ (-(n : ℤ)) * (n : ℝ) ^ (-(m : ℝ))) := by
            rw [hrn_eq]; ring
    have hrpow_littleO :
        (fun n : ℕ ↦ r ^ (-(n : ℤ)) * (n : ℝ) ^ (-(m : ℝ))) =o[atTop]
          (fun n : ℕ ↦ r ^ (-(n : ℤ)) * (n : ℝ) ^ (w - 1)) := by
      have h0 := rpow_natCast_isLittleO_of_lt hm_lt
      rw [Asymptotics.isLittleO_iff] at h0 ⊢
      intro c hc; filter_upwards [h0 hc] with n hn
      have hrn : 0 ≤ r ^ (-(n : ℤ)) := zpow_nonneg hr.le _
      rw [norm_mul, norm_mul, Real.norm_of_nonneg hrn, mul_left_comm c]
      exact mul_le_mul_of_nonneg_left hn hrn
    exact hh_bigO.trans_isLittleO hrpow_littleO
  -- Step 6: Compare p_coeff n with the Bender main sum over I.
  have hp_diff_littleO :
      (fun n : ℕ ↦ p_coeff n - (1 / (n : ℂ)) * ∑ i ∈ I,
          (t i).factor (t i).loc * (n : ℂ) ^ ((t i).weight : ℂ) /
            (Complex.Gamma ((t i).weight : ℂ) * (t i).loc ^ n))
        =o[atTop] (fun n : ℕ ↦ r ^ (-(n : ℤ)) * (n : ℝ) ^ (w - 1)) := by
    have hM_pos : 0 < M := by omega
    have hrewrite : ∀ n : ℕ,
        p_coeff n - (1 / (n : ℂ)) * ∑ i ∈ I,
          (t i).factor (t i).loc * (n : ℂ) ^ ((t i).weight : ℂ) /
            (Complex.Gamma ((t i).weight : ℂ) * (t i).loc ^ n) =
        ∑ x ∈ I.attach,
          ((b x 0 * (Ring.choose (((t x.val).weight : ℂ) + n - 1) n -
              (1 / (n : ℂ)) * ((n : ℂ) ^ ((t x.val).weight : ℂ) /
                Complex.Gamma ((t x.val).weight : ℂ))) / (t x.val).loc ^ n) +
           ∑ ℓ ∈ Finset.Ico 1 M,
             b x ℓ * (Ring.choose ((((t x.val).weight - (ℓ : ℝ) : ℝ) : ℂ) + n - 1) n /
               (t x.val).loc ^ n)) := by
      intro n
      have hsum_attach : (∑ i ∈ I,
          (t i).factor (t i).loc * (n : ℂ) ^ ((t i).weight : ℂ) /
            (Complex.Gamma ((t i).weight : ℂ) * (t i).loc ^ n)) =
          ∑ x ∈ I.attach,
            b x 0 * ((n : ℂ) ^ ((t x.val).weight : ℂ) /
              (Complex.Gamma ((t x.val).weight : ℂ) * (t x.val).loc ^ n)) := by
        rw [← Finset.sum_attach I]
        refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [hb0 x, mul_div_assoc]
      rw [hsum_attach, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hsplit_M : (∑ ℓ ∈ Finset.range M,
          b x ℓ * (Ring.choose ((((t x.val).weight - (ℓ : ℝ) : ℝ) : ℂ) + n - 1) n /
            (t x.val).loc ^ n)) =
          b x 0 * (Ring.choose (((t x.val).weight : ℂ) + n - 1) n / (t x.val).loc ^ n) +
          ∑ ℓ ∈ Finset.Ico 1 M,
            b x ℓ * (Ring.choose ((((t x.val).weight - (ℓ : ℝ) : ℝ) : ℂ) + n - 1) n /
              (t x.val).loc ^ n) := by
        rw [← Finset.sum_range_add_sum_Ico _ hM_pos, Finset.sum_range_one]; simp
      rw [hsplit_M]; ring
    simp_rw [hrewrite]
    refine isLittleO_fun_sum _ fun x _ ↦ Asymptotics.IsLittleO.add ?_ ?_
    · have h0 := choose_sub_mainTerm_isLittleO (t x.val).weight_ne_neg_nat
      have h0_w : (fun n : ℕ ↦ Ring.choose (((t x.val).weight : ℂ) + n - 1) n -
          (1 / (n : ℂ)) * ((n : ℂ) ^ ((t x.val).weight : ℂ) /
            Complex.Gamma ((t x.val).weight : ℂ)))
          =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (w - 1)) := by
        have hle : (t x.val).weight ≤ w := Finset.le_sup' (fun j ↦ (t j).weight) x.property
        rcases eq_or_lt_of_le hle with heq | hlt
        · simpa [heq] using h0
        · exact h0.trans_isBigO (rpow_natCast_isLittleO_of_lt (by linarith)).isBigO
      have hsc := scale_div_pow_isLittleO hr (t x.val).norm_loc (h0_w.const_mul_left (b x 0))
      simpa [mul_div_assoc] using hsc
    · refine isLittleO_fun_sum _ fun ℓ hℓ ↦ ?_
      have hℓ_pos : 1 ≤ ℓ := (Finset.mem_Ico.mp hℓ).1
      have hlt : (t x.val).weight - (ℓ : ℝ) < w := by
        have hle : (t x.val).weight ≤ w := Finset.le_sup' (fun j ↦ (t j).weight) x.property
        have h1 : (1 : ℝ) ≤ ℓ := Nat.one_le_cast.mpr hℓ_pos
        linarith
      exact (scale_div_pow_isLittleO hr (t x.val).norm_loc
        (choose_isLittleO_of_lt hlt)).const_mul_left (b x ℓ)
  have htotal := hh_coeff_littleO.add hp_diff_littleO
  refine htotal.congr' ?_ EventuallyEq.rfl
  filter_upwards with n; dsimp [h_coeff]; ring

/-- **Bender's Algebraic Singularity Theorem (dominant-weight form)** (Bender 1974, Theorem 2):
retaining only the singular terms $I_{\max} = \{i \in I : \omega_i = w\}$ of maximum weight
$w = \max_{i \in I} \omega_i$,
$$
  a_n - \frac{1}{n} \sum_{i \in I_{\max}}
    \frac{g_i(\alpha_i) \, n^{\omega_i}}{\Gamma(\omega_i) \, \alpha_i^n}
  = o\!\left(r^{-n} n^{w - 1}\right) \qquad (n \to \infty).
$$ -/
theorem HasAlgebraicCircleSingularities.coeff_sub_dominant_sum_isLittleO
    {A : ℂ → ℂ} {a : ℕ → ℂ} {r : ℝ} {ι : Type*} {I I_max : Finset ι}
    {t : ι → AlgebraicSingularTerm r}
    (hA : HasAlgebraicCircleSingularities A a r I t) (hI : I.Nonempty)
    (hI_max : ∀ i, i ∈ I_max ↔ i ∈ I ∧ (t i).weight = I.sup' hI (fun j ↦ (t j).weight)) :
    (fun n : ℕ ↦ a n - (1 / (n : ℂ)) * ∑ i ∈ I_max,
        (t i).factor (t i).loc * (n : ℂ) ^ ((t i).weight : ℂ) /
          (Complex.Gamma ((t i).weight : ℂ) * (t i).loc ^ n))
      =o[atTop]
      (fun n : ℕ ↦ r ^ (-(n : ℤ)) * (n : ℝ) ^ (I.sup' hI (fun j ↦ (t j).weight) - 1)) := by
  classical
  let w : ℝ := I.sup' hI (fun j ↦ (t j).weight)
  have hr : 0 < r := hA.radius_pos
  have hI_max_eq : I_max = I.filter (fun i ↦ (t i).weight = w) := by ext i; simp [hI_max, w]
  have hall := hA.coeff_sub_sum_isLittleO hI
  have hsubdom :
      (fun n : ℕ ↦ (1 / (n : ℂ)) * ∑ i ∈ I.filter (fun i ↦ (t i).weight ≠ w),
          (t i).factor (t i).loc * (n : ℂ) ^ ((t i).weight : ℂ) /
            (Complex.Gamma ((t i).weight : ℂ) * (t i).loc ^ n))
        =o[atTop] (fun n : ℕ ↦ r ^ (-(n : ℤ)) * (n : ℝ) ^ (w - 1)) := by
    simp_rw [Finset.mul_sum]
    refine isLittleO_fun_sum _ fun i hi ↦ ?_
    obtain ⟨hiI, hne⟩ := Finset.mem_filter.mp hi
    have hlt : (t i).weight < w := lt_of_le_of_ne (Finset.le_sup' (fun j ↦ (t j).weight) hiI) hne
    have hterm_O :
        (fun n : ℕ ↦ (t i).factor (t i).loc * (n : ℂ) ^ ((t i).weight : ℂ) /
            Complex.Gamma ((t i).weight : ℂ) * (1 / (n : ℂ)))
          =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ ((t i).weight - 1)) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨‖(t i).factor (t i).loc / Complex.Gamma ((t i).weight : ℂ)‖, ?_⟩
      filter_upwards [eventually_ne_atTop 0] with n hn0
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      have hpow : (n : ℂ) ^ ((t i).weight : ℂ) * (1 / (n : ℂ)) =
          (n : ℂ) ^ (((t i).weight - 1 : ℝ) : ℂ) := by
        have hp : (n : ℂ) ^ ((t i).weight : ℂ) =
            (n : ℂ) ^ (((t i).weight - 1 : ℝ) : ℂ) * (n : ℂ) := by
          rw [show ((t i).weight : ℂ) = (((t i).weight - 1 : ℝ) : ℂ) + 1 by push_cast; ring,
            Complex.cpow_add _ _ hnC, Complex.cpow_one]
        rw [hp]; field_simp
      have heq : (t i).factor (t i).loc * (n : ℂ) ^ ((t i).weight : ℂ) /
            Complex.Gamma ((t i).weight : ℂ) * (1 / (n : ℂ)) =
          ((t i).factor (t i).loc / Complex.Gamma ((t i).weight : ℂ)) *
            ((n : ℂ) ^ ((t i).weight : ℂ) * (1 / (n : ℂ))) := by ring
      rw [heq, hpow, norm_mul, norm_natCast_cpow_ofReal n hn0 ((t i).weight - 1),
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    have hterm_o :=
      hterm_O.trans_isLittleO (rpow_natCast_isLittleO_of_lt (b := w - 1) (by linarith))
    refine (scale_div_pow_isLittleO hr (t i).norm_loc hterm_o).congr' ?_ EventuallyEq.rfl
    filter_upwards with n; ring
  have hsum := hall.add hsubdom
  rw [hI_max_eq]
  refine hsum.congr' ?_ EventuallyEq.rfl
  filter_upwards with n
  have hfilt : I.filter (fun i ↦ (t i).weight ≠ w) = I.filter (fun i ↦ ¬(t i).weight = w) := by
    ext i; simp
  rw [hfilt]
  have hsplit := Finset.sum_filter_add_sum_filter_not I (fun i ↦ (t i).weight = w)
    (fun i ↦ (t i).factor (t i).loc * (n : ℂ) ^ ((t i).weight : ℂ) /
      (Complex.Gamma ((t i).weight : ℂ) * (t i).loc ^ n))
  linear_combination (1 / (n : ℂ)) * hsplit

/-- **Single dominant algebraic singularity equivalence**: when $i_0 \in I$ is the unique
maximum-weight singularity ($\omega_i < \omega_{i_0}$ for all $i \in I \setminus \{i_0\}$) and
$g_{i_0}(\alpha_{i_0}) \ne 0$, the coefficients satisfy the asymptotic equivalence
$$
  a_n \sim \frac{1}{n} \frac{g_{i_0}(\alpha_{i_0}) \, n^{\omega_{i_0}}}
    {\Gamma(\omega_{i_0}) \, \alpha_{i_0}^n} \qquad (n \to \infty).
$$ -/
theorem HasAlgebraicCircleSingularities.coeff_isEquivalent_of_unique
    {A : ℂ → ℂ} {a : ℕ → ℂ} {r : ℝ} {ι : Type*} {I : Finset ι}
    {t : ι → AlgebraicSingularTerm r}
    (hA : HasAlgebraicCircleSingularities A a r I t) {i₀ : ι} (hi₀ : i₀ ∈ I)
    (hdom : ∀ i ∈ I, i ≠ i₀ → (t i).weight < (t i₀).weight)
    (hfac : (t i₀).factor (t i₀).loc ≠ 0) :
    a ~[atTop] fun n : ℕ ↦
      (1 / (n : ℂ)) * ((t i₀).factor (t i₀).loc * (n : ℂ) ^ ((t i₀).weight : ℂ) /
        (Complex.Gamma ((t i₀).weight : ℂ) * (t i₀).loc ^ n)) := by
  classical
  have hI : I.Nonempty := ⟨i₀, hi₀⟩
  have hw_eq : I.sup' hI (fun j ↦ (t j).weight) = (t i₀).weight := by
    refine le_antisymm (Finset.sup'_le _ _ fun i hi ↦ ?_)
      (Finset.le_sup' (fun j ↦ (t j).weight) hi₀)
    rcases eq_or_ne i i₀ with rfl | hne
    · exact le_rfl
    · exact (hdom i hi hne).le
  have hsingle : ∀ i, i ∈ ({i₀} : Finset ι) ↔
      i ∈ I ∧ (t i).weight = I.sup' hI (fun j ↦ (t j).weight) := by
    intro i; rw [Finset.mem_singleton, hw_eq]
    refine ⟨by rintro rfl; exact ⟨hi₀, rfl⟩, fun ⟨hiI, hweq⟩ ↦ ?_⟩
    by_contra hne; exact absurd hweq (hdom i hiI hne).ne
  have ho := hA.coeff_sub_dominant_sum_isLittleO hI hsingle
  simp only [Finset.sum_singleton, hw_eq] at ho
  rw [Asymptotics.IsEquivalent]
  refine ho.trans_isBigO ?_
  let c : ℂ := (t i₀).factor (t i₀).loc / Complex.Gamma ((t i₀).weight : ℂ)
  have hGamma_ne : Complex.Gamma ((t i₀).weight : ℂ) ≠ 0 := Complex.Gamma_ne_zero fun m hm ↦
    (t i₀).weight_ne_neg_nat m (Complex.ofReal_injective (by simpa using hm))
  have hc_ne : c ≠ 0 := div_ne_zero hfac hGamma_ne
  rw [Asymptotics.isBigO_iff]; refine ⟨‖c‖⁻¹, ?_⟩
  filter_upwards [eventually_ne_atTop 0] with n hn0
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have hpow : (1 / (n : ℂ)) * ((n : ℂ) ^ ((t i₀).weight : ℂ)) =
      (n : ℂ) ^ (((t i₀).weight - 1 : ℝ) : ℂ) := by
    have hp : (n : ℂ) ^ ((t i₀).weight : ℂ) =
        (n : ℂ) ^ (((t i₀).weight - 1 : ℝ) : ℂ) * (n : ℂ) := by
      rw [show ((t i₀).weight : ℂ) = (((t i₀).weight - 1 : ℝ) : ℂ) + 1 by push_cast; ring,
        Complex.cpow_add _ _ hnC, Complex.cpow_one]
    rw [hp]; field_simp
  have hrhs_eq :
      (1 / (n : ℂ)) * ((t i₀).factor (t i₀).loc * (n : ℂ) ^ ((t i₀).weight : ℂ) /
        (Complex.Gamma ((t i₀).weight : ℂ) * (t i₀).loc ^ n)) =
      c * ((n : ℂ) ^ (((t i₀).weight - 1 : ℝ) : ℂ) / (t i₀).loc ^ n) := by
    dsimp [c]; rw [← hpow]; ring
  have hrn : 0 ≤ r ^ (-(n : ℤ)) * (n : ℝ) ^ ((t i₀).weight - 1) :=
    mul_nonneg (zpow_nonneg hA.radius_pos.le _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hrhs_norm :
      ‖(1 / (n : ℂ)) * ((t i₀).factor (t i₀).loc * (n : ℂ) ^ ((t i₀).weight : ℂ) /
        (Complex.Gamma ((t i₀).weight : ℂ) * (t i₀).loc ^ n))‖ =
      ‖c‖ * (r ^ (-(n : ℤ)) * (n : ℝ) ^ ((t i₀).weight - 1)) := by
    rw [hrhs_eq, norm_mul,
      norm_div ((n : ℂ) ^ (((t i₀).weight - 1 : ℝ) : ℂ)) ((t i₀).loc ^ n),
      norm_natCast_cpow_ofReal n hn0 ((t i₀).weight - 1),
      norm_pow, (t i₀).norm_loc, zpow_neg, zpow_natCast]
    ring
  rw [Real.norm_of_nonneg hrn, hrhs_norm, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hc_ne)]

end PaperLib.Combinatorics.Analytic

namespace Combinatorics.Analytic

/-! ### 5. Distinct-Singularity Darboux Transfer Corollaries -/

private lemma hasFPowerSeriesOnBall_of_hasSum_ball
    {f : ℂ → ℂ} {c : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hsum : ∀ y : ℂ, ‖y‖ < R → HasSum (fun n : ℕ ↦ c n * y ^ n) (f y)) :
    HasFPowerSeriesOnBall f (.ofScalars ℂ c) 0 (ENNReal.ofReal R) := by
  refine ⟨ENNReal.le_of_forall_nnreal_lt fun r' hr' ↦ ?_,
    ENNReal.ofReal_pos.mpr hR, fun {y} hy ↦ ?_⟩
  · have hr'_lt : (r' : ℝ) < R := by
      rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hR] at hr'
    have hs := hsum (r' : ℂ) (by
      simpa [Complex.norm_real, Real.norm_of_nonneg r'.val_nonneg] using hr'_lt)
    have hbd : Tendsto (fun n : ℕ ↦ ‖c n * (r' : ℂ) ^ n‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hs.summable.tendsto_atTop_zero
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hbd) 1 zero_lt_one
    let C : ℝ := max 1 ((Finset.range (N + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ fun n ↦ ‖c n * (r' : ℂ) ^ n‖)
    refine FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    have hle : ‖c n * (r' : ℂ) ^ n‖ ≤ C := by
      rcases lt_or_ge n (N + 1) with hn | hn
      · exact (Finset.le_sup' (fun k ↦ ‖c k * (r' : ℂ) ^ k‖)
          (Finset.mem_range.mpr hn)).trans (le_max_right (1 : ℝ) _)
      · have := hN n (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
        exact this.le.trans (le_max_left _ _)
    simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg r'.val_nonneg] using hle
  · have hy_lt : ‖y‖ < R := by
      rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hR] at hy
    simpa [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
      hsum y hy_lt

/-- **Darboux's algebraic-singularity transfer theorem (Taylor coefficients).**
Suppose `ρ > 0`, `τ > 0`, and `α : Fin τ → ℂ` are pairwise distinct points on the circle
`‖α i‖ = ρ`. Let `f : ℂ → ℂ` be holomorphic on an open set `U` containing
`closedBall 0 ρ \ range α` such that near each `α i` inside `ball 0 ρ`,
`f s = f₀ i s + g i s / (1 - s / α i) ^ (ω i : ℂ)` with `f₀ i`, `g i` analytic at `α i` and
`ω i ∉ -ℕ`. Setting `Ω = sup_i ω i`, the Taylor coefficients `iteratedDeriv n f 0 / n!` satisfy
```
iteratedDeriv n f 0 / n! -
  n⁻¹ * ∑ i, g i (α i) * n ^ (ω i) / (Γ(ω i) * α i ^ n)
= o((ρ ^ n)⁻¹ * n ^ (Ω - 1))
```
as `n → ∞`. -/
theorem darboux_isLittleO_iteratedDeriv_div_factorial
    {ρ : ℝ} (hρ : 0 < ρ) {τ : ℕ} (hτ : 0 < τ)
    {α : Fin τ → ℂ} (hα_inj : Function.Injective α) (hα_norm : ∀ i, ‖α i‖ = ρ)
    {f : ℂ → ℂ} {U : Set ℂ} (hU_open : IsOpen U)
    (hU_sub : Metric.closedBall 0 ρ \ Set.range α ⊆ U) (hf_diff : DifferentiableOn ℂ f U)
    {f₀ g : Fin τ → ℂ → ℂ} {ω : Fin τ → ℝ} (hω : ∀ i, ∀ k : ℕ, ω i ≠ -(k : ℝ))
    (hf₀ : ∀ i, AnalyticAt ℂ (f₀ i) (α i)) (hg : ∀ i, AnalyticAt ℂ (g i) (α i))
    (hexp : ∀ i, ∀ᶠ s in 𝓝[Metric.ball 0 ρ] (α i),
      f s = f₀ i s + g i s / (1 - s / α i) ^ (ω i : ℂ)) :
    (fun n : ℕ ↦
      iteratedDeriv n f 0 / (n.factorial : ℂ) - (n : ℂ)⁻¹ * ∑ i : Fin τ,
        g i (α i) * (n : ℂ) ^ (ω i : ℂ) / (Complex.Gamma (ω i : ℂ) * α i ^ n))
      =o[atTop]
      (fun n : ℕ ↦ (ρ ^ n)⁻¹ *
        (n : ℝ) ^ (Finset.univ.sup' ⟨⟨0, hτ⟩, Finset.mem_univ _⟩ ω - 1)) := by
  classical
  let t : Fin τ → PaperLib.Combinatorics.Analytic.AlgebraicSingularTerm ρ := fun i ↦
    { loc := α i, norm_loc := hα_norm i, weight := ω i, weight_ne_neg_nat := hω i
      factor := g i, analyticAt_factor := hg i }
  let a : ℕ → ℂ := fun n ↦ iteratedDeriv n f 0 / (n.factorial : ℂ)
  have hfps : HasFPowerSeriesOnBall f (.ofScalars ℂ a) 0 (ENNReal.ofReal ρ) := by
    refine hasFPowerSeriesOnBall_of_hasSum_ball hρ fun y hy ↦ ?_
    let R' : NNReal := ⟨(‖y‖ + ρ) / 2, by positivity⟩
    have hR'_pos : (0 : NNReal) < R' := by
      change (0 : ℝ) < (‖y‖ + ρ) / 2; linarith [norm_nonneg y]
    have hy_lt : ‖y‖ < (R' : ℝ) := by change ‖y‖ < (‖y‖ + ρ) / 2; linarith
    have hR'_lt : (R' : ℝ) < ρ := by change (‖y‖ + ρ) / 2 < ρ; linarith
    have hsub : Metric.closedBall (0 : ℂ) R' ⊆ U := fun w hw ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      refine hU_sub
        ⟨Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hw.trans hR'_lt.le), ?_⟩
      rintro ⟨i, rfl⟩; have := hα_norm i; linarith
    have hfps' := (hf_diff.mono hsub).hasFPowerSeriesOnBall hR'_pos
    have hy_eb : y ∈ Metric.eball (0 : ℂ) R' := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg y)).mpr hy_lt
    have hs := hfps'.hasSum hy_eb
    rw [zero_add] at hs
    refine hs.congr_fun fun m ↦ ?_
    have hfac := hfps'.factorial_smul 1 m
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, one_pow, one_smul,
      ← iteratedDeriv_eq_iteratedFDeriv] at hfac
    have hne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hcoeff : (cauchyPowerSeries f 0 R').coeff m = a m := by
      dsimp [a]; rw [← hfac, nsmul_eq_mul, mul_div_cancel_left₀ _ hne]
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, hcoeff, mul_comm]
  have hA : PaperLib.Combinatorics.Analytic.HasAlgebraicCircleSingularities
      f a ρ Finset.univ t :=
    { radius_pos := hρ
      hasFPowerSeriesOnBall := hfps
      analyticAt_closedBall := fun z hz hne ↦ by
        have hzU : z ∈ U := hU_sub ⟨hz, by rintro ⟨i, rfl⟩; exact hne i (Finset.mem_univ i) rfl⟩
        exact hf_diff.analyticAt (hU_open.mem_nhds hzU)
      local_expansion := fun i₀ _ ↦ by
        refine ⟨{i₀}, f₀ i₀, fun i ↦ ?_, hf₀ i₀, ?_⟩
        · simp only [Finset.mem_singleton, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ h ▸ rfl, fun h ↦ hα_inj h⟩
        · filter_upwards [hexp i₀] with s hs
          simp only [Finset.sum_singleton, t]
          rw [hs, Complex.cpow_neg, ← one_div, div_eq_mul_inv, one_div, mul_comm (g i₀ s)] }
  have hres := hA.coeff_sub_sum_isLittleO ⟨⟨0, hτ⟩, Finset.mem_univ _⟩
  refine hres.congr' (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
  · simp [a, t, one_div]
  · simp [t, zpow_neg, zpow_natCast]

/-- **Darboux's algebraic-singularity transfer theorem (complex power series coefficients).**
Under the hypotheses of `darboux_isLittleO_iteratedDeriv_div_factorial`, if `a : ℕ → ℂ` satisfies
`HasSum (fun n ↦ a n * s ^ n) (f s)` in a neighborhood of `0`, then
```
a n - n⁻¹ * ∑ i, g i (α i) * n ^ (ω i) / (Γ(ω i) * α i ^ n) = o((ρ ^ n)⁻¹ * n ^ (Ω - 1))
```
as `n → ∞`. -/
theorem darboux_isLittleO_coeff_complex
    {ρ : ℝ} (hρ : 0 < ρ) {τ : ℕ} (hτ : 0 < τ)
    {α : Fin τ → ℂ} (hα_inj : Function.Injective α) (hα_norm : ∀ i, ‖α i‖ = ρ)
    {f : ℂ → ℂ} {U : Set ℂ} (hU_open : IsOpen U)
    (hU_sub : Metric.closedBall 0 ρ \ Set.range α ⊆ U) (hf_diff : DifferentiableOn ℂ f U)
    {f₀ g : Fin τ → ℂ → ℂ} {ω : Fin τ → ℝ} (hω : ∀ i, ∀ k : ℕ, ω i ≠ -(k : ℝ))
    (hf₀ : ∀ i, AnalyticAt ℂ (f₀ i) (α i)) (hg : ∀ i, AnalyticAt ℂ (g i) (α i))
    (hexp : ∀ i, ∀ᶠ s in 𝓝[Metric.ball 0 ρ] (α i),
      f s = f₀ i s + g i s / (1 - s / α i) ^ (ω i : ℂ))
    {a : ℕ → ℂ} (ha : ∀ᶠ s in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ a n * s ^ n) (f s)) :
    (fun n : ℕ ↦
      a n - (n : ℂ)⁻¹ * ∑ i : Fin τ,
        g i (α i) * (n : ℂ) ^ (ω i : ℂ) / (Complex.Gamma (ω i : ℂ) * α i ^ n))
      =o[atTop]
      (fun n : ℕ ↦ (ρ ^ n)⁻¹ *
        (n : ℝ) ^ (Finset.univ.sup' ⟨⟨0, hτ⟩, Finset.mem_univ _⟩ ω - 1)) := by
  rw [Metric.eventually_nhds_iff] at ha
  obtain ⟨r₀, hr₀, hsum_ball⟩ := ha
  have hfps : HasFPowerSeriesOnBall f (.ofScalars ℂ a) 0 (ENNReal.ofReal (r₀ / 2)) :=
    hasFPowerSeriesOnBall_of_hasSum_ball (half_pos hr₀) fun y hy ↦
      hsum_ball (by simpa [dist_zero_right] using hy.trans (half_lt_self hr₀))
  have ha_eq : ∀ n : ℕ, iteratedDeriv n f 0 / (n.factorial : ℂ) = a n := fun n ↦ by
    have hfac := hfps.factorial_smul 1 n
    rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
      ← iteratedDeriv_eq_iteratedFDeriv] at hfac
    have hne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [← hfac, nsmul_eq_mul, mul_div_cancel_left₀ _ hne]
  exact (darboux_isLittleO_iteratedDeriv_div_factorial hρ hτ hα_inj hα_norm hU_open hU_sub
    hf_diff hω hf₀ hg hexp).congr'
    (Eventually.of_forall fun n ↦ by dsimp only; rw [ha_eq n]) EventuallyEq.rfl

/-- **Darboux's algebraic-singularity transfer theorem (real power series coefficients).**
Real-coefficient specialization of `darboux_isLittleO_coeff_complex`. -/
theorem darboux_isLittleO_coeff_real
    {ρ : ℝ} (hρ : 0 < ρ) {τ : ℕ} (hτ : 0 < τ)
    {α : Fin τ → ℂ} (hα_inj : Function.Injective α) (hα_norm : ∀ i, ‖α i‖ = ρ)
    {f : ℂ → ℂ} {U : Set ℂ} (hU_open : IsOpen U)
    (hU_sub : Metric.closedBall 0 ρ \ Set.range α ⊆ U) (hf_diff : DifferentiableOn ℂ f U)
    {f₀ g : Fin τ → ℂ → ℂ} {ω : Fin τ → ℝ} (hω : ∀ i, ∀ k : ℕ, ω i ≠ -(k : ℝ))
    (hf₀ : ∀ i, AnalyticAt ℂ (f₀ i) (α i)) (hg : ∀ i, AnalyticAt ℂ (g i) (α i))
    (hexp : ∀ i, ∀ᶠ s in 𝓝[Metric.ball 0 ρ] (α i),
      f s = f₀ i s + g i s / (1 - s / α i) ^ (ω i : ℂ))
    {a : ℕ → ℝ} (ha : ∀ᶠ s in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ (a n : ℂ) * s ^ n) (f s)) :
    (fun n : ℕ ↦
      (a n : ℂ) - (n : ℂ)⁻¹ * ∑ i : Fin τ,
        g i (α i) * (n : ℂ) ^ (ω i : ℂ) / (Complex.Gamma (ω i : ℂ) * α i ^ n))
      =o[atTop]
      (fun n : ℕ ↦ (ρ ^ n)⁻¹ *
        (n : ℝ) ^ (Finset.univ.sup' ⟨⟨0, hτ⟩, Finset.mem_univ _⟩ ω - 1)) :=
  darboux_isLittleO_coeff_complex hρ hτ hα_inj hα_norm hU_open hU_sub hf_diff hω hf₀ hg hexp ha

/-- **Single-singularity real algebraic transfer.** When `f` is holomorphic on an open
neighborhood of `closedBall 0 ρ \ {(ρ : ℂ)}` (`ρ > 0`) with local singular expansion
`f s = f₀ s + g s / (1 - s / ρ) ^ (ω : ℂ)` inside `ball 0 ρ`, `g ρ = c ≠ 0`, and `ω ∉ -ℕ`,
the real Taylor coefficients `a n` satisfy
`a ~[atTop] (fun n ↦ c / Real.Gamma ω * (n : ℝ) ^ (ω - 1) * (ρ ^ n)⁻¹)`. -/
theorem isEquivalent_coeff_real_of_single_algebraicSingularity
    {ρ : ℝ} (hρ : 0 < ρ) {f f₀ g : ℂ → ℂ} {U : Set ℂ} (hU_open : IsOpen U)
    (hU_sub : Metric.closedBall 0 ρ \ {(ρ : ℂ)} ⊆ U) (hf_diff : DifferentiableOn ℂ f U)
    {ω c : ℝ} (hc : c ≠ 0) (hω : ∀ k : ℕ, ω ≠ -(k : ℝ))
    (hf₀ : AnalyticAt ℂ f₀ (ρ : ℂ)) (hg : AnalyticAt ℂ g (ρ : ℂ)) (hg_val : g (ρ : ℂ) = (c : ℂ))
    (hexp : ∀ᶠ s in 𝓝[Metric.ball 0 ρ] (ρ : ℂ), f s = f₀ s + g s / (1 - s / (ρ : ℂ)) ^ (ω : ℂ))
    {a : ℕ → ℝ} (ha : ∀ᶠ s in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ (a n : ℂ) * s ^ n) (f s)) :
    a ~[atTop] (fun n : ℕ ↦ c / Real.Gamma ω * (n : ℝ) ^ (ω - 1) * (ρ ^ n)⁻¹) := by
  let α : Fin 1 → ℂ := fun _ ↦ (ρ : ℂ)
  have hα_inj : Function.Injective α := fun i j _ ↦ Subsingleton.elim i j
  have hα_norm : ∀ i, ‖α i‖ = ρ := fun _ ↦ by
    simp [α, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have ho := darboux_isLittleO_coeff_real hρ zero_lt_one hα_inj hα_norm hU_open
    (by simpa [α, Set.range_const] using hU_sub) hf_diff (fun _ ↦ hω) (fun _ ↦ hf₀) (fun _ ↦ hg)
    (fun _ ↦ hexp) ha
  have hsup : Finset.univ.sup' ⟨⟨0, zero_lt_one⟩, Finset.mem_univ _⟩ (fun _ : Fin 1 ↦ ω) = ω := by
    simp [Finset.univ_unique]
  rw [hsup] at ho
  have hcΓ : c / Real.Gamma ω ≠ 0 := div_ne_zero hc (Real.Gamma_ne_zero hω)
  have hho : (fun n : ℕ ↦ a n - c / Real.Gamma ω * (n : ℝ) ^ (ω - 1) * (ρ ^ n)⁻¹) =o[atTop]
      (fun n : ℕ ↦ (ρ ^ n)⁻¹ * (n : ℝ) ^ (ω - 1)) := by
    rw [Asymptotics.isLittleO_iff] at ho ⊢
    intro ε hε
    filter_upwards [ho hε, eventually_ge_atTop 1] with n hn hge1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hge1
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hterm_eq : (n : ℂ)⁻¹ * ∑ i : Fin 1,
          g (α i) * (n : ℂ) ^ (ω : ℂ) / (Complex.Gamma (ω : ℂ) * α i ^ n) =
        ((c / Real.Gamma ω * (n : ℝ) ^ (ω - 1) * (ρ ^ n)⁻¹ : ℝ) : ℂ) := by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, α, hg_val]
      have hcpow : (n : ℂ)⁻¹ * (n : ℂ) ^ (ω : ℂ) = (((n : ℝ) ^ (ω - 1) : ℝ) : ℂ) := by
        conv_lhs => rw [show (ω : ℂ) = ((ω - 1 : ℝ) : ℂ) + 1 by push_cast; ring]
        rw [Complex.cpow_add _ _ hn_ne, Complex.cpow_one, mul_left_comm,
          inv_mul_cancel₀ hn_ne, mul_one]
        simpa using (Complex.ofReal_cpow hn_pos.le (ω - 1)).symm
      push_cast; rw [← Complex.Gamma_ofReal, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      calc (n : ℂ)⁻¹ * ((c : ℂ) * (n : ℂ) ^ (ω : ℂ) * ((Complex.Gamma (ω : ℂ))⁻¹ *
            ((ρ : ℂ) ^ n)⁻¹))
          = (c : ℂ) * (Complex.Gamma (ω : ℂ))⁻¹ * ((n : ℂ)⁻¹ * (n : ℂ) ^ (ω : ℂ)) *
              ((ρ : ℂ) ^ n)⁻¹ := by ring
        _ = (c : ℂ) * (Complex.Gamma (ω : ℂ))⁻¹ * (((n : ℝ) ^ (ω - 1) : ℝ) : ℂ) *
              ((ρ : ℂ) ^ n)⁻¹ := by rw [hcpow]
    rw [hterm_eq, ← Complex.ofReal_sub, Complex.norm_real] at hn
    exact hn
  refine hho.trans_isBigO (Asymptotics.IsBigO.of_bound ‖(c / Real.Gamma ω)⁻¹‖ ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hrhs_nn : 0 ≤ (ρ ^ n)⁻¹ * (n : ℝ) ^ (ω - 1) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  rw [Real.norm_of_nonneg hrhs_nn, show c / Real.Gamma ω * (n : ℝ) ^ (ω - 1) * (ρ ^ n)⁻¹ =
      (c / Real.Gamma ω) * ((ρ ^ n)⁻¹ * (n : ℝ) ^ (ω - 1)) by ring, norm_mul,
    Real.norm_of_nonneg hrhs_nn, ← mul_assoc, ← norm_mul, inv_mul_cancel₀ hcΓ, norm_one, one_mul]

-- Non-vacuity check for multi-singularity Darboux transfer (`τ = 2`, `ρ = 1`, `α = ![1, -1]`).
example :
    let α : Fin 2 → ℂ := ![1, -1]
    let ω : Fin 2 → ℝ := ![1 / 2, 1 / 3]
    let f : ℂ → ℂ := fun s ↦ (1 - s) ^ (-(1 / 2 : ℂ)) + 2 * (1 + s) ^ (-(1 / 3 : ℂ))
    ∃ (U : Set ℂ) (f₀ g : Fin 2 → ℂ → ℂ),
      IsOpen U ∧ Metric.closedBall (0 : ℂ) 1 \ Set.range α ⊆ U ∧
      DifferentiableOn ℂ f U ∧ Function.Injective α ∧ (∀ i, ‖α i‖ = 1) ∧
      (∀ i, ∀ k : ℕ, ω i ≠ -(k : ℝ)) ∧
      (∀ i, AnalyticAt ℂ (f₀ i) (α i)) ∧ (∀ i, AnalyticAt ℂ (g i) (α i)) ∧
      (∀ i, ∀ᶠ s in 𝓝[Metric.ball (0 : ℂ) 1] (α i),
        f s = f₀ i s + g i s / (1 - s / α i) ^ (ω i : ℂ)) ∧
      ((fun n : ℕ ↦ iteratedDeriv n f 0 / (n.factorial : ℂ) - (n : ℂ)⁻¹ * ∑ i : Fin 2,
          g i (α i) * (n : ℂ) ^ (ω i : ℂ) / (Complex.Gamma (ω i : ℂ) * α i ^ n))
        =o[atTop] (fun n : ℕ ↦ ((1 : ℝ) ^ n)⁻¹ *
          (n : ℝ) ^ (Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ ω - 1))) := by
  dsimp only
  let α : Fin 2 → ℂ := ![1, -1]
  let ω : Fin 2 → ℝ := ![1 / 2, 1 / 3]
  let f : ℂ → ℂ := fun s ↦ (1 - s) ^ (-(1 / 2 : ℂ)) + 2 * (1 + s) ^ (-(1 / 3 : ℂ))
  let U : Set ℂ := {s : ℂ | 1 - s ∈ Complex.slitPlane ∧ 1 + s ∈ Complex.slitPlane}
  let f₀ : Fin 2 → ℂ → ℂ :=
    ![fun s ↦ 2 * (1 + s) ^ (-(1 / 3 : ℂ)), fun s ↦ (1 - s) ^ (-(1 / 2 : ℂ))]
  let g : Fin 2 → ℂ → ℂ := ![fun _ ↦ 1, fun _ ↦ 2]
  have hU_open : IsOpen U := (Complex.isOpen_slitPlane.preimage (by fun_prop)).inter
    (Complex.isOpen_slitPlane.preimage (by fun_prop))
  have hslit : ∀ {w : ℂ}, ‖w‖ ≤ 1 → w ≠ 1 → 1 - w ∈ Complex.slitPlane := fun {w} hw hw1 ↦ by
    rw [Complex.mem_slitPlane_iff]
    by_contra! h
    have hre : w.re = 1 := le_antisymm
      ((le_abs_self w.re).trans ((Complex.abs_re_le_norm w).trans hw))
      (by simp only [Complex.sub_re, Complex.one_re] at h; linarith)
    have him : w.im = 0 := by
      simp only [Complex.sub_im, Complex.one_im, zero_sub, neg_eq_zero] at h; exact h.2
    exact hw1 (Complex.ext hre him)
  have hU_sub : Metric.closedBall (0 : ℂ) 1 \ Set.range α ⊆ U := fun s hs ↦ by
    have hsn : ‖s‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hs.1
    refine ⟨hslit hsn fun h ↦ hs.2 ⟨0, by simp [α, h]⟩, ?_⟩
    simpa [sub_neg_eq_add] using hslit (by simpa using hsn : ‖-s‖ ≤ 1) fun h ↦
      hs.2 ⟨1, by simp [α]; linear_combination h⟩
  have hf_diff : DifferentiableOn ℂ f U :=
    (((differentiableOn_const 1).sub differentiableOn_id).cpow_const (s := U)
      fun _ hs ↦ hs.1).add
      ((((differentiableOn_const 1).add differentiableOn_id).cpow_const (s := U)
        fun _ hs ↦ hs.2).const_mul 2)
  have hα_inj : Function.Injective α := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num [α] at h)
  have hα_norm : ∀ i, ‖α i‖ = 1 := fun i ↦ by fin_cases i <;> simp [α]
  have hω : ∀ i, ∀ k : ℕ, ω i ≠ -(k : ℝ) := fun i k hk ↦ by
    fin_cases i <;> simp [ω] at hk <;> linarith [Nat.cast_nonneg (α := ℝ) k]
  have hf₀ : ∀ i, AnalyticAt ℂ (f₀ i) (α i) := fun i ↦ by
    fin_cases i
    · refine ((((differentiableOn_const 1).add differentiableOn_id).cpow_const
        (s := Metric.ball (1 : ℂ) 1) fun s hs ↦ Complex.mem_slitPlane_iff.mpr (Or.inl ?_)).const_mul
          2).analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
      have hre : |(s - 1).re| < 1 :=
        (Complex.abs_re_le_norm _).trans_lt (by simpa [dist_eq_norm] using hs)
      change 0 < (1 + s).re; have : (1 + s).re = 2 + (s - 1).re := by simp; ring
      linarith [neg_lt_of_abs_lt hre]
    · refine (((differentiableOn_const 1).sub differentiableOn_id).cpow_const
        (s := Metric.ball (-1 : ℂ) 1) fun s hs ↦ Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
          ).analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
      have hre : |(s - (-1)).re| < 1 :=
        (Complex.abs_re_le_norm _).trans_lt (by simpa [dist_eq_norm] using hs)
      change 0 < (1 - s).re; have : (1 - s).re = 2 - (s - (-1)).re := by simp; ring
      linarith [lt_of_abs_lt hre]
  have hg : ∀ i, AnalyticAt ℂ (g i) (α i) := fun i ↦ by fin_cases i <;> exact analyticAt_const
  have hexp : ∀ i, ∀ᶠ s in 𝓝[Metric.ball (0 : ℂ) 1] (α i),
      f s = f₀ i s + g i s / (1 - s / α i) ^ (ω i : ℂ) := fun i ↦ Eventually.of_forall fun s ↦ by
    fin_cases i
    · change (1 - s) ^ (-(1 / 2 : ℂ)) + 2 * (1 + s) ^ (-(1 / 3 : ℂ)) =
        2 * (1 + s) ^ (-(1 / 3 : ℂ)) + 1 / (1 - s / 1) ^ ((1 / 2 : ℝ) : ℂ)
      rw [div_one, show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; ring, Complex.cpow_neg, one_div]
      ring
    · change (1 - s) ^ (-(1 / 2 : ℂ)) + 2 * (1 + s) ^ (-(1 / 3 : ℂ)) =
        (1 - s) ^ (-(1 / 2 : ℂ)) + 2 / (1 - s / (-1)) ^ ((1 / 3 : ℝ) : ℂ)
      rw [div_neg, div_one, sub_neg_eq_add, show ((1 / 3 : ℝ) : ℂ) = 1 / 3 by push_cast; ring]
      congr 1; rw [Complex.cpow_neg, ← div_eq_mul_inv]
  exact ⟨U, f₀, g, hU_open, hU_sub, hf_diff, hα_inj, hα_norm, hω, hf₀, hg, hexp,
    darboux_isLittleO_iteratedDeriv_div_factorial zero_lt_one (by norm_num) hα_inj hα_norm
      hU_open hU_sub hf_diff hω hf₀ hg hexp⟩
end Combinatorics.Analytic
