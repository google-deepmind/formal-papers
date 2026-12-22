module

public import PaperLib.NumberTheory.SelbergClass.ExtendedClass

import PaperLib.NumberTheory.BernoulliPolynomial.GeneratingKernel
import PaperLib.NumberTheory.SelbergClass.ConreyGhosh
import PaperLib.NumberTheory.SelbergClass.HurwitzChebyshev
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Gamma.Log
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector

/-!
# Kaczorowski–Perelli Classification of Admissible Gamma Factors by Basic Invariants

Proves Theorem 1 of Kaczorowski and Perelli (2002, *Acta Arith.* **104**, 97–116): if two
admissible Gamma factors $g_1$ and $g_2$ have equal invariant root number $\omega^*$, equal
structural conductor $q$, and equal Bernoulli polynomial invariants $H_n$ for all
$n \in \mathbb{N}$, then $g_1(s) = c\,g_2(s)$ identically on $\mathbb{C}$ for some
$c \in \mathbb{C}^\times$ with $\omega_2 = \omega_1 \overline{c} / c$.

The proof uses the Bernoulli exponential generating kernel $\Psi_g(u)$, analytic continuation from
a disk around $u = 0$ to $(0, \infty)$, the Bose–Einstein Laplace integral representation of
$(\log g)''(s)$ in terms of trigamma / Hurwitz zeta values, and Stirling's asymptotic expansion of
$\log\Gamma(\lambda \sigma + \mu)$ along $(0, \infty)$.

## Main declarations

* `SelbergClass.GammaFactor.eq_const_mul_of_invariants_eq`: Kaczorowski–Perelli (2002) Theorem 1
  reconstructing scalar equivalence of admissible Gamma factors from equality of $\omega^*$, $q$,
  and $(H_n)_{n \in \mathbb{N}}$.
* `SelbergClass.HasFunctionalEquation.of_invariants_eq`: transfer of the strip functional equation
  across admissible Gamma factors with identical basic invariants.
* `SelbergClass.exists_admissible_ne_omega_same_q_hInvariant`,
  `SelbergClass.exists_admissible_ne_q_same_omega_hInvariant`: sharpness witnesses showing that
  neither $\omega^*$ nor $q$ can be omitted from the basic invariant family.

## References

* Jerzy Kaczorowski, Alberto Perelli, *A note on the invariants of the $L$-functions*,
  arXiv:2603.13889 (2026) (source licensed under CC BY 4.0).
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate

namespace SelbergClass

/-! ### 1. Bernoulli Generating Kernel and Laplace Representation of `(log g)''` -/

private lemma integrableOn_multiset_sum {ι : Type*} (m : Multiset ι) {f : ι → ℝ → ℂ} {s : Set ℝ}
    (hf : ∀ p ∈ m, IntegrableOn (f p) s) : IntegrableOn (fun t ↦ (m.map fun p ↦ f p t).sum) s := by
  induction m using Multiset.induction_on with
  | empty => simp [IntegrableOn]
  | cons _ _ ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (hf _ (Multiset.mem_cons_self _ _)).add (ih fun _ hp ↦ hf _ (Multiset.mem_cons_of_mem hp))

private lemma integral_multiset_sum {ι : Type*} (m : Multiset ι) {f : ι → ℝ → ℂ} {s : Set ℝ}
    (hf : ∀ p ∈ m, IntegrableOn (f p) s) :
    (∫ t in s, (m.map fun p ↦ f p t).sum) = (m.map fun p ↦ ∫ t in s, f p t).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons _ m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [integral_add (hf _ (Multiset.mem_cons_self _ _))
      (integrableOn_multiset_sum m fun _ hp ↦ hf _ (Multiset.mem_cons_of_mem hp)),
      ih fun _ hp ↦ hf _ (Multiset.mem_cons_of_mem hp)]

private lemma hasDerivAt_multiset_sum {ι : Type*} (m : Multiset ι) {f : ι → ℂ → ℂ}
    {f' : ι → ℂ} {z : ℂ} (hf : ∀ p ∈ m, HasDerivAt (f p) (f' p) z) :
    HasDerivAt (fun w ↦ (m.map fun p ↦ f p w).sum) (m.map f').sum z := by
  induction m using Multiset.induction_on with
  | empty => simpa using hasDerivAt_const z (0 : ℂ)
  | cons _ _ ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (hf _ (Multiset.mem_cons_self _ _)).add (ih fun _ hp ↦ hf _ (Multiset.mem_cons_of_mem hp))

private lemma exp_multiset_sum {ι : Type*} (m : Multiset ι) (f : ι → ℂ) :
    Complex.exp (m.map f).sum = (m.map fun p ↦ Complex.exp (f p)).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons _ _ ih => simp [Complex.exp_add, ih]

private lemma exists_pos_lt_two_pi_mul_scale (m : Multiset (ℝ × ℂ)) (hm : ∀ p ∈ m, 0 < p.1) :
    ∃ R > (0 : ℝ), ∀ p ∈ m, R < 2 * Real.pi * p.1 := by
  induction m using Multiset.induction_on with
  | empty => exact ⟨1, zero_lt_one, fun _ h ↦ absurd h (Multiset.notMem_zero _)⟩
  | cons p m ih =>
    obtain ⟨R, hR, hmR⟩ := ih fun q hq ↦ hm q (Multiset.mem_cons_of_mem hq)
    refine ⟨min (Real.pi * p.1) R,
      lt_min (mul_pos Real.pi_pos (hm p (Multiset.mem_cons_self _ _))) hR, fun q hq ↦ ?_⟩
    rcases Multiset.mem_cons.mp hq with rfl | hqm
    · exact (min_le_left _ _).trans_lt (by linarith [mul_pos Real.pi_pos (hm q hq)])
    · exact (min_le_right _ _).trans_lt (hmR q hqm)

private noncomputable def psiKernel (g : GammaFactor) (u : ℂ) : ℂ :=
  (g.factors.map fun p ↦ (p.1 : ℂ) * Bernoulli.bernoulliGenKernel p.2 (-u / (p.1 : ℂ))).sum

private lemma psiKernel_hasSum {g : GammaFactor} (hg : g.IsAdmissible) {R : ℝ}
    (hR : ∀ p ∈ g.factors, R < 2 * Real.pi * p.1) {u : ℂ} (hu : ‖u‖ < R) :
    HasSum (fun n : ℕ ↦ (1 / 2 : ℂ) * g.hInvariant n * ((-u) ^ n / (n.factorial : ℂ)))
      (psiKernel g u) := by
  have hterm : ∀ p ∈ g.factors, HasSum (fun n : ℕ ↦ (Polynomial.aeval p.2 (Polynomial.bernoulli n) /
      ((p.1 : ℂ) ^ ((n : ℤ) - 1))) * ((-u) ^ n / (n.factorial : ℂ)))
      ((p.1 : ℂ) * Bernoulli.bernoulliGenKernel p.2 (-u / (p.1 : ℂ))) := fun p hp ↦ by
    have hpos := hg.scale_pos hp
    have hne : (p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    have hnorm : ‖-u / (p.1 : ℂ)‖ < 2 * Real.pi := by
      rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_lt_iff₀ hpos]
      exact hu.trans (hR p hp)
    refine ((Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial p.2 hnorm).mul_left
      (p.1 : ℂ)).congr_fun fun n ↦ ?_
    cases n with
    | zero => simp
    | succ k =>
      rw [div_pow, pow_succ]
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, zpow_natCast]
      field_simp [hne]
      ring
  have hms : HasSum (fun n ↦ (g.factors.map fun p ↦ (Polynomial.aeval p.2
      (Polynomial.bernoulli n) / ((p.1 : ℂ) ^ ((n : ℤ) - 1))) *
      ((-u) ^ n / (n.factorial : ℂ))).sum) (psiKernel g u) := by
    dsimp [psiKernel]
    generalize g.factors = m at hterm
    induction m using Multiset.induction_on with
    | empty => simp [hasSum_zero]
    | cons _ _ ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact (hterm _ (Multiset.mem_cons_self _ _)).add
        (ih fun _ hp ↦ hterm _ (Multiset.mem_cons_of_mem hp))
  refine hms.congr_fun fun n ↦ ?_
  rw [GammaFactor.hInvariant_def]
  rw [show (g.factors.map fun p ↦ Polynomial.aeval p.2 (Polynomial.bernoulli n) /
      ((p.1 : ℂ) ^ ((n : ℤ) - 1)) * ((-u) ^ n / (n.factorial : ℂ))).sum = (g.factors.map fun p ↦
        Polynomial.aeval p.2 (Polynomial.bernoulli n) / ((p.1 : ℂ) ^ ((n : ℤ) - 1))).sum *
        ((-u) ^ n / (n.factorial : ℂ)) from by
    generalize g.factors = m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons _ _ ih => simp [ih, add_mul]]
  ring

private lemma psiKernel_differentiableOn {g : GammaFactor} (hg : g.IsAdmissible) {R : ℝ}
    (hR : ∀ p ∈ g.factors, R < 2 * Real.pi * p.1) :
    DifferentiableOn ℂ (psiKernel g) (Metric.ball (0 : ℂ) R ∪ {u : ℂ | 0 < u.re}) := by
  have hterm : ∀ p ∈ g.factors, DifferentiableOn ℂ
      (fun u ↦ (p.1 : ℂ) * Bernoulli.bernoulliGenKernel p.2 (-u / (p.1 : ℂ)))
      (Metric.ball (0 : ℂ) R ∪ {u : ℂ | 0 < u.re}) := fun p hp u hu ↦ by
    have hpos := hg.scale_pos hp
    refine DifferentiableAt.differentiableWithinAt ?_
    rcases hu with hu_ball | hu_re
    · rw [Metric.mem_ball, dist_zero_right] at hu_ball
      have hnorm : ‖-u / (p.1 : ℂ)‖ < 2 * Real.pi := by
        rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_lt_iff₀ hpos]
        exact hu_ball.trans (hR p hp)
      exact ((Bernoulli.differentiableAt_bernoulliGenKernel p.2 hnorm).comp u
        ((differentiableAt_id.neg).div_const (p.1 : ℂ))).const_mul (p.1 : ℂ)
    · have hre_neg (w : ℂ) (hw : 0 < w.re) : (-w / (p.1 : ℂ)).re < 0 := by
        rw [div_eq_mul_inv, mul_comm, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.neg_re]
        exact mul_neg_of_pos_of_neg (inv_pos.mpr hpos) (neg_lt_zero.mpr hw)
      have hev : (fun w : ℂ ↦ (p.1 : ℂ) * Bernoulli.bernoulliGenKernel p.2 (-w / (p.1 : ℂ))) =ᶠ[𝓝 u]
          fun w ↦ (p.1 : ℂ) * ((-w / (p.1 : ℂ)) * Complex.exp (p.2 * (-w / (p.1 : ℂ))) /
            (Complex.exp (-w / (p.1 : ℂ)) - 1)) := by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hu_re] with w hw
        rw [Bernoulli.bernoulliGenKernel_of_ne_zero p.2 fun h0 ↦ by
          have := hre_neg w hw; rw [h0, Complex.zero_re] at this; linarith]
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
      have hden_ne : Complex.exp (-u / (p.1 : ℂ)) - 1 ≠ 0 := fun h0 ↦ by
        have hexp1 : ‖Complex.exp (-u / (p.1 : ℂ))‖ = 1 := by rw [sub_eq_zero.mp h0, norm_one]
        rw [Complex.norm_exp] at hexp1
        linarith [Real.exp_injective (by simpa using hexp1 : Real.exp (-u / (p.1 : ℂ)).re =
          Real.exp 0), hre_neg u hu_re]
      have hlin : DifferentiableAt ℂ (fun w : ℂ ↦ -w / (p.1 : ℂ)) u := by fun_prop
      exact ((hlin.mul (hlin.const_mul p.2).cexp).div (hlin.cexp.sub_const 1) hden_ne).const_mul _
  rw [show psiKernel g = fun u ↦ (g.factors.map fun p ↦ (p.1 : ℂ) *
      Bernoulli.bernoulliGenKernel p.2 (-u / (p.1 : ℂ))).sum from funext fun _ ↦ rfl]
  generalize g.factors = m at hterm
  induction m using Multiset.induction_on with
  | empty => simp [differentiableOn_const]
  | cons _ _ ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (hterm _ (Multiset.mem_cons_self _ _)).add
      (ih fun _ hp ↦ hterm _ (Multiset.mem_cons_of_mem hp))

private lemma psiKernel_eq_of_hInvariant_eq {g₁ g₂ : GammaFactor} (hg₁ : g₁.IsAdmissible)
    (hg₂ : g₂.IsAdmissible) (hh : ∀ n : ℕ, g₁.hInvariant n = g₂.hInvariant n)
    {t : ℝ} (ht : 0 < t) : psiKernel g₁ (t : ℂ) = psiKernel g₂ (t : ℂ) := by
  obtain ⟨R, hR_pos, hR⟩ := exists_pos_lt_two_pi_mul_scale (g₁.factors + g₂.factors) fun p hp ↦ by
    rcases Multiset.mem_add.mp hp with hp | hp <;> [exact hg₁.scale_pos hp; exact hg₂.scale_pos hp]
  have hR₁ : ∀ p ∈ g₁.factors, R < 2 * Real.pi * p.1 := fun p hp ↦
    hR p (Multiset.mem_add.mpr (Or.inl hp))
  have hR₂ : ∀ p ∈ g₂.factors, R < 2 * Real.pi * p.1 := fun p hp ↦
    hR p (Multiset.mem_add.mpr (Or.inr hp))
  let Ω : Set ℂ := Metric.ball (0 : ℂ) R ∪ {u : ℂ | 0 < u.re}
  have hΩ_open : IsOpen Ω :=
    Metric.isOpen_ball.union (isOpen_lt continuous_const Complex.continuous_re)
  have hmid_ball : ((R / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg (half_pos hR_pos).le]
    linarith
  have hev : psiKernel g₁ =ᶠ[𝓝 ((R / 2 : ℝ) : ℂ)] psiKernel g₂ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hmid_ball] with u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    have hs1 := psiKernel_hasSum hg₁ hR₁ hu
    simp_rw [hh] at hs1
    exact hs1.unique (psiKernel_hasSum hg₂ hR₂ hu)
  exact (((psiKernel_differentiableOn hg₁ hR₁).analyticOnNhd
      hΩ_open).eqOn_of_preconnected_of_eventuallyEq
    ((psiKernel_differentiableOn hg₂ hR₂).analyticOnNhd hΩ_open)
    ((convex_ball (0 : ℂ) R).isPreconnected.union ((R / 2 : ℝ) : ℂ) hmid_ball
      (by simpa using half_pos hR_pos) (convex_halfSpace_re_gt 0).isPreconnected)
    (Or.inl hmid_ball) hev) (Or.inr (by simpa using ht))

private noncomputable def logEval (g : GammaFactor) (s : ℂ) : ℂ :=
  s * (Real.log g.conductor : ℂ) +
    (g.factors.map fun p ↦ TauCeti.logGamma ((p.1 : ℂ) * s + p.2)).sum

private lemma exp_logEval {g : GammaFactor} (hg : g.IsAdmissible) {s : ℂ} (hs : 0 < s.re) :
    Complex.exp (logEval g s) = g.eval s := by
  rw [logEval, Complex.exp_add, exp_multiset_sum, GammaFactor.eval_def]
  congr 1
  · rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hg.conductor_pos.ne'),
      ← Complex.ofReal_log hg.conductor_pos.le, mul_comm]
  · refine congrArg Multiset.prod (Multiset.map_congr rfl fun p hp ↦ ?_)
    have hre : 0 < ((p.1 : ℂ) * s + p.2).re := by
      simpa using add_pos_of_pos_of_nonneg (mul_pos (hg.scale_pos hp) hs) (hg.shift_re_nonneg hp)
    exact TauCeti.exp_logGamma (Complex.mem_slitPlane_iff_not_le_zero.mpr fun h ↦ by
      linarith [(Complex.nonpos_iff.mp h).1])

private lemma hasDerivAt_logEval {g : GammaFactor} (hg : g.IsAdmissible) {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt (logEval g) ((Real.log g.conductor : ℂ) +
      (g.factors.map fun p ↦ (p.1 : ℂ) * Complex.digamma ((p.1 : ℂ) * s + p.2)).sum) s := by
  have h1 : HasDerivAt (fun w : ℂ ↦ w * (Real.log g.conductor : ℂ)) (Real.log g.conductor : ℂ)
      s := by simpa using (hasDerivAt_id' s).mul_const (Real.log g.conductor : ℂ)
  refine h1.add (hasDerivAt_multiset_sum g.factors fun p hp ↦ ?_)
  have hre : 0 < ((p.1 : ℂ) * s + p.2).re := by
    simpa using add_pos_of_pos_of_nonneg (mul_pos (hg.scale_pos hp) hs) (hg.shift_re_nonneg hp)
  have hL : HasDerivAt TauCeti.logGamma (Complex.digamma ((p.1 : ℂ) * s + p.2))
      ((p.1 : ℂ) * s + p.2) := by
    rw [← TauCeti.deriv_logGamma (Or.inl hre)]
    exact (TauCeti.differentiableOn_logGamma.differentiableAt
      (Complex.isOpen_slitPlane.mem_nhds (Or.inl hre))).hasDerivAt
  exact (hL.comp s (by simpa using
    ((hasDerivAt_id' s).const_mul (p.1 : ℂ)).add_const p.2)).congr_deriv (mul_comm _ _)

private lemma differentiableOn_logEval {g : GammaFactor} (hg : g.IsAdmissible) :
    DifferentiableOn ℂ (logEval g) {s : ℂ | 0 < s.re} :=
  fun _ hs ↦ (hasDerivAt_logEval hg hs).differentiableAt.differentiableWithinAt

private lemma deriv_deriv_logEval {g : GammaFactor} (hg : g.IsAdmissible) {s : ℂ} (hs : 0 < s.re) :
    deriv (deriv (logEval g)) s =
      (g.factors.map fun p ↦ (p.1 : ℂ) ^ 2 * Complex.polygamma 1 ((p.1 : ℂ) * s + p.2)).sum := by
  have hev : deriv (logEval g) =ᶠ[𝓝 s] fun w ↦ (Real.log g.conductor : ℂ) +
      (g.factors.map fun p ↦ (p.1 : ℂ) * Complex.digamma ((p.1 : ℂ) * w + p.2)).sum := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with w hw
    exact (hasDerivAt_logEval hg hw).deriv
  rw [hev.deriv_eq]
  refine ((hasDerivAt_multiset_sum g.factors fun p hp ↦ ?_).const_add _).deriv
  have hre : 0 < ((p.1 : ℂ) * s + p.2).re := by
    simpa using add_pos_of_pos_of_nonneg (mul_pos (hg.scale_pos hp) hs) (hg.shift_re_nonneg hp)
  have hnz : ∀ k : ℕ, (p.1 : ℂ) * s + p.2 ≠ -(k : ℂ) := fun k hk ↦ by
    have hrem := congr_arg Complex.re hk
    rw [Complex.neg_re, Complex.natCast_re] at hrem
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hdig_deriv : HasDerivAt Complex.digamma (Complex.polygamma 1 ((p.1 : ℂ) * s + p.2))
      ((p.1 : ℂ) * s + p.2) := by
    simpa only [Complex.polygamma_zero] using Complex.hasDerivAt_polygamma 0 hnz
  have hlin : HasDerivAt (fun w : ℂ ↦ (p.1 : ℂ) * w + p.2) (p.1 : ℂ) s := by
    simpa using ((hasDerivAt_id' s).const_mul (p.1 : ℂ)).add_const p.2
  exact ((hdig_deriv.comp s hlin).const_mul (p.1 : ℂ)).congr_deriv (by ring)

private lemma psiKernel_term_comp_mul {lam : ℝ} (hlam : 0 < lam) (mu s : ℂ) :
    EqOn (fun u : ℝ ↦ (lam : ℂ) * Bernoulli.bernoulliGenKernel mu
        (-((lam * u : ℝ) : ℂ) / (lam : ℂ)) * Complex.exp (-s * ((lam * u : ℝ) : ℂ)))
      (fun u : ℝ ↦ (lam : ℂ) * ((u : ℂ) ^ 1 *
        Complex.exp (-((lam : ℂ) * s + mu) * (u : ℂ)) / (1 - Complex.exp (-(u : ℂ)))))
      (Set.Ioi 0) := by
  intro u hu
  have hu0 : (u : ℝ) ≠ 0 := (Set.mem_Ioi.mp hu).ne'
  push_cast
  rw [show -((lam : ℂ) * (u : ℂ)) / (lam : ℂ) = -(u : ℂ) by
    field_simp [Complex.ofReal_ne_zero.mpr hlam.ne'], Bernoulli.bernoulliGenKernel_of_ne_zero mu
    (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hu0))]
  have hden_ne : 1 - Complex.exp (-(u : ℂ)) ≠ 0 := fun h0 ↦ by
    have h2 : (Real.exp (-u) : ℂ) = 1 := by
      simpa [Complex.ofReal_exp] using (by linear_combination -h0 : Complex.exp (-(u : ℂ)) = 1)
    exact hu0 (by linarith [Real.exp_injective ((Complex.ofReal_injective h2).trans
      Real.exp_zero.symm)])
  have hden_ne' : Complex.exp (-(u : ℂ)) - 1 ≠ 0 := fun h0 ↦ hden_ne (by linear_combination -h0)
  rw [pow_one]
  field_simp [hden_ne, hden_ne']
  rw [show -(Complex.exp (-((u : ℂ) * mu)) * Complex.exp (-((lam : ℂ) * (u : ℂ) * s)) *
      (1 - Complex.exp (-(u : ℂ)))) = (Complex.exp (-(u : ℂ)) - 1) *
      (Complex.exp (-((u : ℂ) * mu)) * Complex.exp (-((lam : ℂ) * (u : ℂ) * s))) by ring,
    ← Complex.exp_add]
  congr 2
  ring

private lemma deriv_deriv_logEval_eq_integral {g : GammaFactor} (hg : g.IsAdmissible) {s : ℂ}
    (hs : 0 < s.re) : deriv (deriv (logEval g)) s =
      ∫ t in Set.Ioi (0 : ℝ), psiKernel g (t : ℂ) * Complex.exp (-s * (t : ℂ)) := by
  have hz_re : ∀ p ∈ g.factors, 0 < ((p.1 : ℂ) * s + p.2).re := fun p hp ↦ by
    simpa using add_pos_of_pos_of_nonneg (mul_pos (hg.scale_pos hp) hs) (hg.shift_re_nonneg hp)
  have hint_p : ∀ p ∈ g.factors, IntegrableOn (fun t : ℝ ↦ (p.1 : ℂ) * Bernoulli.bernoulliGenKernel
      p.2 (-(t : ℂ) / (p.1 : ℂ)) * Complex.exp (-s * (t : ℂ))) (Set.Ioi 0) := fun p hp ↦ by
    let f : ℝ → ℂ := fun t ↦ (p.1 : ℂ) * Bernoulli.bernoulliGenKernel p.2 (-(t : ℂ) / (p.1 : ℂ)) *
      Complex.exp (-s * (t : ℂ))
    change IntegrableOn f (Set.Ioi 0)
    rw [← mul_zero p.1, ← integrableOn_Ioi_comp_mul_left_iff f 0 (hg.scale_pos hp)]
    exact (integrableOn_congr_fun (psiKernel_term_comp_mul (hg.scale_pos hp) p.2 s).symm
      measurableSet_Ioi).mp ((integrableOn_pow_mul_exp_div_one_sub_exp_complex (k := 1) le_rfl
        (hz_re p hp)).const_mul (p.1 : ℂ))
  have hint_eq : ∀ p ∈ g.factors, (p.1 : ℂ) ^ 2 * Complex.polygamma 1 ((p.1 : ℂ) * s + p.2) =
      ∫ t in Set.Ioi (0 : ℝ), (p.1 : ℂ) * Bernoulli.bernoulliGenKernel p.2
        (-(t : ℂ) / (p.1 : ℂ)) * Complex.exp (-s * (t : ℂ)) := fun p hp ↦ by
    have hnz : ∀ k : ℕ, (p.1 : ℂ) * s + p.2 + k ≠ 0 := fun k hk ↦ by
      have hrem := congr_arg Complex.re hk
      rw [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hrem
      linarith [hz_re p hp, Nat.cast_nonneg (α := ℝ) k]
    have hch := integral_comp_mul_left_Ioi' (fun t : ℝ ↦ (p.1 : ℂ) * Bernoulli.bernoulliGenKernel
      p.2 (-(t : ℂ) / (p.1 : ℂ)) * Complex.exp (-s * (t : ℂ))) 0 (hg.scale_pos hp)
    rw [mul_zero] at hch
    rw [← hch, Complex.real_smul, setIntegral_congr_fun measurableSet_Ioi
        (psiKernel_term_comp_mul (hg.scale_pos hp) p.2 s), integral_const_mul,
      integral_pow_mul_exp_div_one_sub_exp_Ioi (k := 1) le_rfl (hz_re p hp),
      polygamma_eq_hurwitzZetaNat (m := 1) le_rfl hnz]
    simp only [Nat.factorial_one, Nat.cast_one, one_mul, show (-1 : ℂ) ^ (1 + 1) = 1 by norm_num]
    ring
  rw [deriv_deriv_logEval hg hs, show (fun t : ℝ ↦ psiKernel g (t : ℂ) *
      Complex.exp (-s * (t : ℂ))) = fun t : ℝ ↦ (g.factors.map fun p ↦ (p.1 : ℂ) *
      Bernoulli.bernoulliGenKernel p.2 (-(t : ℂ) / (p.1 : ℂ)) * Complex.exp (-s * (t : ℂ))).sum
    from by
      ext t; simp only [psiKernel]; generalize g.factors = m
      induction m using Multiset.induction_on with
      | empty => simp
      | cons _ m ih => simp only [Multiset.map_cons, Multiset.sum_cons, add_mul]; rw [ih]]
  rw [integral_multiset_sum g.factors hint_p]
  exact congrArg Multiset.sum (Multiset.map_congr rfl hint_eq)

/-! ### 2. Positive-Axis Stirling Asymptotics and Kaczorowski–Perelli Theorem 1 -/

private lemma log_conductor_add_scale_sum_eq {g : GammaFactor} (hg : g.IsAdmissible) :
    Real.log g.conductor + (g.factors.map fun p ↦ p.1 * Real.log p.1 - p.1).sum =
      (1 / 2) * Real.log g.structuralConductor - (g.degree / 2) * Real.log (2 * Real.pi) -
        g.degree / 2 := by
  have hlog_lam : Real.log g.archLambdaProd =
      (g.factors.map fun p ↦ 2 * p.1 * Real.log p.1).sum := by
    rw [GammaFactor.archLambdaProd_def]
    have hmem : ∀ p ∈ g.factors, 0 < p.1 := fun p hp ↦ hg.scale_pos hp
    generalize g.factors = m at hmem
    induction m using Multiset.induction_on with
    | empty => simp
    | cons p m ih =>
      have hp := hmem p (Multiset.mem_cons_self _ _)
      have hm_pos : 0 < (m.map fun q ↦ q.1 ^ (2 * q.1)).prod := Multiset.prod_pos fun x hx ↦ by
        obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hx
        exact Real.rpow_pos_of_pos (hmem q (Multiset.mem_cons_of_mem hq)) _
      rw [Multiset.map_cons, Multiset.prod_cons, Real.log_mul (Real.rpow_pos_of_pos hp _).ne'
          hm_pos.ne', Real.log_rpow hp, Multiset.map_cons, Multiset.sum_cons,
        ih fun q hq ↦ hmem q (Multiset.mem_cons_of_mem hq)]
  have hsum_split : (g.factors.map fun p ↦ p.1 * Real.log p.1 - p.1).sum =
      (1 / 2) * (g.factors.map fun p ↦ 2 * p.1 * Real.log p.1).sum - g.degree / 2 := by
    rw [GammaFactor.degree_def]
    generalize g.factors = m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons _ _ ih => simp only [Multiset.map_cons, Multiset.sum_cons] at ih ⊢; linarith
  have hq : Real.log g.structuralConductor = g.degree * Real.log (2 * Real.pi) +
      2 * Real.log g.conductor + Real.log g.archLambdaProd := by
    rw [GammaFactor.structuralConductor_def, mul_assoc, Real.log_mul (Real.rpow_pos_of_pos
        (by positivity) _).ne' (mul_pos (pow_pos hg.conductor_pos 2) hg.archLambdaProd_pos).ne',
      Real.log_mul (pow_pos hg.conductor_pos 2).ne' hg.archLambdaProd_pos.ne',
      Real.log_rpow (by positivity), Real.log_pow, Nat.cast_ofNat]
    ring
  rw [hq, hlog_lam, hsum_split]
  ring

private lemma tendsto_logGamma_stirling_real {lam : ℝ} (hlam : 0 < lam) (mu : ℂ) :
    Tendsto (fun σ : ℝ ↦ TauCeti.logGamma ((lam : ℂ) * (σ : ℂ) + mu) -
      ((lam : ℂ) * (σ : ℂ) * Complex.log (σ : ℂ) + (((lam * Real.log lam - lam : ℝ) : ℂ) *
        (σ : ℂ)) + (mu - 1 / 2) * Complex.log (σ : ℂ) + (mu - 1 / 2) * (Real.log lam : ℂ) +
        (Real.log (2 * Real.pi) / 2 : ℂ))) atTop (𝓝 0) := by
  let z : ℝ → ℂ := fun σ ↦ (lam : ℂ) * (σ : ℂ) + mu
  have hz_re_pos : ∀ᶠ σ in atTop, 0 < (z σ).re := by
    filter_upwards [eventually_gt_atTop (max (-mu.re / lam) 0)] with σ hσ
    rw [show (z σ).re = lam * σ + mu.re by simp [z]]
    nlinarith [le_max_left (-mu.re / lam) 0, mul_div_cancel₀ (-mu.re) hlam.ne']
  have hz_norm_top : Tendsto (fun σ : ℝ ↦ ‖z σ‖) atTop atTop :=
    tendsto_atTop_mono (fun σ ↦ Complex.re_le_norm (z σ)) (by
      rw [show (fun σ : ℝ ↦ (z σ).re) = fun σ ↦ lam * σ + mu.re from funext fun σ ↦ by simp [z]]
      exact (tendsto_id.const_mul_atTop hlam).atTop_add tendsto_const_nhds)
  have hst : Tendsto (fun σ : ℝ ↦ TauCeti.logGamma (z σ) - ((z σ - 1 / 2) * Complex.log (z σ) -
      z σ + (Real.log (2 * Real.pi) / 2 : ℝ))) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
      norm_nonneg _) ?_ ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hz_norm_top))
    filter_upwards [hz_re_pos] with σ hσ
    have hne : z σ ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hσ; exact lt_irrefl 0 hσ
    have hbd := TauCeti.norm_stirlingRemainder_lt_of_re_nonneg hσ.le hne
    rw [TauCeti.stirlingRemainder_def] at hbd
    exact hbd.le.trans ((div_le_div_iff₀ (by positivity) (norm_pos_iff.mpr hne)).mpr
      (by linarith [norm_pos_iff.mpr hne]))
  let φ : ℂ → ℂ := fun w ↦ Complex.log (1 + mu * w)
  have hφ : HasDerivAt φ mu 0 := by
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 + mu * w) mu 0 := by
      simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul mu).const_add 1
    have h2 : HasDerivAt Complex.log (1 : ℂ)⁻¹ (1 + mu * 0) := by
      simpa using Complex.hasDerivAt_log Complex.one_mem_slitPlane
    change HasDerivAt (Complex.log ∘ fun w : ℂ ↦ 1 + mu * w) mu 0
    simpa using h2.comp (0 : ℂ) h1
  have hinv_tend : Tendsto (fun σ : ℝ ↦ (((lam * σ : ℝ) : ℂ)⁻¹)) atTop (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_zero_iff_norm_tendsto_zero.mpr ?_, ?_⟩
    · refine (tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop hlam)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
      rw [Function.comp_apply, id_eq, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (mul_pos hlam hσ).le]
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
      exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos hlam hσ).ne')
  have hu1 : Tendsto (fun σ : ℝ ↦ (lam : ℂ) * (σ : ℂ) * Complex.log (1 + mu *
      (((lam * σ : ℝ) : ℂ)⁻¹)) - mu) atTop (𝓝 0) := by
    have hlim := (hφ.tendsto_slope_zero.comp hinv_tend).sub_const mu
    rw [sub_self] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ _
    simp only [Function.comp_apply, φ, zero_add, mul_zero, add_zero, Complex.log_one, sub_zero,
      smul_eq_mul, inv_inv, Complex.ofReal_mul]
  have hu2 : Tendsto (fun σ : ℝ ↦ (mu - 1 / 2) * Complex.log (1 + mu *
      (((lam * σ : ℝ) : ℂ)⁻¹))) atTop (𝓝 0) := by
    have hc := (Complex.hasDerivAt_log Complex.one_mem_slitPlane).continuousAt.tendsto.comp
      (by simpa using tendsto_const_nhds.add ((hinv_tend.mono_right
        nhdsWithin_le_nhds).const_mul mu))
    rw [Complex.log_one] at hc
    simpa using hc.const_mul (mu - 1 / 2)
  have htot := (hst.add hu1).add hu2
  rw [add_zero, add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), (hinv_tend.mono_right nhdsWithin_le_nhds).eventually
    (Metric.ball_mem_nhds (0 : ℂ) (inv_pos.mpr (add_pos_of_nonneg_of_pos (norm_nonneg mu)
      zero_lt_one)))] with σ hσ1 hball
  have hσ0 : 0 < σ := zero_lt_one.trans hσ1
  have hmu_lt : ‖mu * (((lam * σ : ℝ) : ℂ)⁻¹)‖ < 1 := by
    rw [dist_zero_right] at hball
    rw [norm_mul]
    calc ‖mu‖ * ‖((lam * σ : ℝ) : ℂ)⁻¹‖ ≤ ‖mu‖ * (‖mu‖ + 1)⁻¹ :=
          mul_le_mul_of_nonneg_left hball.le (norm_nonneg _)
      _ < 1 := by rw [← div_eq_mul_inv, div_lt_one (by positivity)]; linarith
  have hx_ne : 1 + mu * (((lam * σ : ℝ) : ℂ)⁻¹) ≠ 0 := fun h0 ↦ by
    have hnorm := congr_arg norm (eq_neg_of_add_eq_zero_left h0)
    rw [norm_one, norm_neg] at hnorm
    linarith
  have hz_eq : z σ = ((lam * σ : ℝ) : ℂ) * (1 + mu * (((lam * σ : ℝ) : ℂ)⁻¹)) := by
    dsimp [z]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hlam.ne', Complex.ofReal_ne_zero.mpr hσ0.ne']
  rw [show Complex.log (z σ) = (Real.log lam : ℂ) + Complex.log (σ : ℂ) + Complex.log (1 + mu *
    (((lam * σ : ℝ) : ℂ)⁻¹)) from by
      rw [hz_eq, Complex.log_ofReal_mul (mul_pos hlam hσ0) hx_ne,
        Real.log_mul hlam.ne' hσ0.ne', Complex.ofReal_add, Complex.ofReal_log hσ0.le]]
  dsimp only [z]
  push_cast
  ring

private noncomputable def stirlingMainTerm (g : GammaFactor) (σ : ℝ) : ℂ :=
  ((g.degree : ℂ) / 2) * (σ : ℂ) * Complex.log (σ : ℂ) + ((1 / 2 *
    (Real.log g.structuralConductor : ℂ) - (g.degree : ℂ) / 2 * (Real.log (2 * Real.pi) : ℂ) -
    (g.degree : ℂ) / 2)) * (σ : ℂ) + (1 / 2 : ℂ) * g.hInvariant 1 * Complex.log (σ : ℂ) +
    (g.factors.map fun p ↦ (p.2 - 1 / 2) * (Real.log p.1 : ℂ)).sum +
    (((g.factors.card : ℂ) / 2) * (Real.log (2 * Real.pi) : ℂ))

private lemma tendsto_logEval_sub_stirlingMainTerm {g : GammaFactor} (hg : g.IsAdmissible) :
    Tendsto (fun σ : ℝ ↦ logEval g (σ : ℂ) - stirlingMainTerm g σ) atTop (𝓝 0) := by
  let term (p : ℝ × ℂ) (σ : ℝ) : ℂ := TauCeti.logGamma ((p.1 : ℂ) * (σ : ℂ) + p.2) -
    ((p.1 : ℂ) * (σ : ℂ) * Complex.log (σ : ℂ) + (((p.1 * Real.log p.1 - p.1 : ℝ) : ℂ) *
      (σ : ℂ)) + (p.2 - 1 / 2) * Complex.log (σ : ℂ) + (p.2 - 1 / 2) * (Real.log p.1 : ℂ) +
      (Real.log (2 * Real.pi) / 2 : ℂ))
  have hsum : Tendsto (fun σ : ℝ ↦ (g.factors.map fun p ↦ term p σ).sum) atTop (𝓝 0) := by
    have hterm : ∀ p ∈ g.factors, Tendsto (term p) atTop (𝓝 0) := fun p hp ↦
      tendsto_logGamma_stirling_real (hg.scale_pos hp) p.2
    generalize g.factors = m at hterm
    induction m using Multiset.induction_on with
    | empty => simp
    | cons _ _ ih =>
      simpa only [Multiset.map_cons, Multiset.sum_cons, add_zero] using
        (hterm _ (Multiset.mem_cons_self _ _)).add
          (ih fun _ hp ↦ hterm _ (Multiset.mem_cons_of_mem hp))
  refine hsum.congr fun σ ↦ ?_
  have hcond := congr_arg Complex.ofReal (log_conductor_add_scale_sum_eq hg)
  push_cast at hcond
  have hdeg : (g.factors.map fun p ↦ (p.1 : ℂ)).sum = (g.degree : ℂ) / 2 := by
    rw [GammaFactor.degree_def]
    push_cast
    generalize g.factors = m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons _ _ ih => simp [ih]
  have h1 : (g.factors.map fun p ↦ p.2 - 1 / 2).sum = (1 / 2 : ℂ) * g.hInvariant 1 := by
    rw [GammaFactor.hInvariant_one]
    ring
  have hsplit : ∀ m : Multiset (ℝ × ℂ), (m.map fun p ↦ term p σ).sum =
      (m.map fun p ↦ TauCeti.logGamma ((p.1 : ℂ) * (σ : ℂ) + p.2)).sum -
        ((m.map fun p ↦ (p.1 : ℂ)).sum * (σ : ℂ) * Complex.log (σ : ℂ) + ((m.map fun p ↦
          p.1 * Real.log p.1 - p.1).sum : ℂ) * (σ : ℂ) + (m.map fun p ↦ p.2 - 1 / 2).sum *
          Complex.log (σ : ℂ) + (m.map fun p ↦ (p.2 - 1 / 2) * (Real.log p.1 : ℂ)).sum +
          ((m.card : ℂ) / 2 * (Real.log (2 * Real.pi) : ℂ))) := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons p m ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, term] at ih ⊢
      push_cast at ih ⊢
      rw [ih]
      ring
  rw [hsplit g.factors, hdeg, h1, logEval, stirlingMainTerm]
  linear_combination -(σ : ℂ) * hcond

private lemma exp_conj_sub_eq_invRoot_prod {g : GammaFactor} (hg : g.IsAdmissible) :
    Complex.exp ((g.factors.map fun p ↦ starRingEnd ℂ ((p.2 - 1 / 2) * (Real.log p.1 : ℂ))).sum -
      (g.factors.map fun p ↦ (p.2 - 1 / 2) * (Real.log p.1 : ℂ)).sum) =
      (g.factors.map fun p ↦ (p.1 : ℂ) ^ (-(2 * Complex.I * (p.2.im : ℂ)))).prod := by
  have hsub : (g.factors.map fun p ↦ starRingEnd ℂ ((p.2 - 1 / 2) * (Real.log p.1 : ℂ))).sum -
      (g.factors.map fun p ↦ (p.2 - 1 / 2) * (Real.log p.1 : ℂ)).sum =
      (g.factors.map fun p ↦ (Real.log p.1 : ℂ) * -(2 * Complex.I * (p.2.im : ℂ))).sum := by
    generalize g.factors = m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons p m ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons] at ih ⊢
      have hitem : starRingEnd ℂ ((p.2 - 1 / 2) * (Real.log p.1 : ℂ)) - (p.2 - 1 / 2) *
          (Real.log p.1 : ℂ) = (Real.log p.1 : ℂ) * -(2 * Complex.I * (p.2.im : ℂ)) := by
        apply Complex.ext <;> [simp [Complex.conj_re]; (simp [Complex.conj_im]; ring)]
      linear_combination ih + hitem
  rw [hsub, exp_multiset_sum]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun p hp ↦ ?_)
  have hpos := hg.scale_pos hp
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
    ← Complex.ofReal_log hpos.le]

/-- **Kaczorowski–Perelli (2002), Theorem 1.** Two admissible Gamma factors with identical
invariant root number $\omega^*$, structural conductor $q$, and Bernoulli invariants $H_n$
($n \in \mathbb{N}$) are constant multiples of each other: $\gamma_1(s) = c\,\gamma_2(s)$
identically on $\mathbb{C}$ for some $c \in \mathbb{C}^\times$ with
$\omega_2 = \omega_1 \overline{c} / c$. -/
theorem GammaFactor.eq_const_mul_of_invariants_eq {g₁ g₂ : GammaFactor} (hg₁ : g₁.IsAdmissible)
    (hg₂ : g₂.IsAdmissible) (hω : g₁.invRootNumber = g₂.invRootNumber)
    (hq : g₁.structuralConductor = g₂.structuralConductor)
    (hh : ∀ n : ℕ, g₁.hInvariant n = g₂.hInvariant n) :
    ∃ c : ℂ, c ≠ 0 ∧ (∀ s : ℂ, g₁.eval s = c * g₂.eval s) ∧
      g₂.omega = g₁.omega * starRingEnd ℂ c / c := by
  let Hpos : Set ℂ := {s : ℂ | 0 < s.re}
  have hH_open : IsOpen Hpos := isOpen_lt continuous_const Complex.continuous_re
  have hH_conn : IsPreconnected Hpos := (convex_halfSpace_re_gt 0).isPreconnected
  have hd_diff : DifferentiableOn ℂ (fun s ↦ logEval g₁ s - logEval g₂ s) Hpos :=
    (differentiableOn_logEval hg₁).sub (differentiableOn_logEval hg₂)
  have hdd_eq : ∀ s ∈ Hpos, deriv (deriv (fun w ↦ logEval g₁ w - logEval g₂ w)) s = 0 :=
    fun s hs ↦ by
      have hev : deriv (fun w ↦ logEval g₁ w - logEval g₂ w) =ᶠ[𝓝 s]
          deriv (logEval g₁) - deriv (logEval g₂) := by
        filter_upwards [hH_open.mem_nhds hs] with w hw
        exact deriv_sub (hasDerivAt_logEval hg₁ hw).differentiableAt
          (hasDerivAt_logEval hg₂ hw).differentiableAt
      rw [hev.deriv_eq, deriv_sub
          (((differentiableOn_logEval hg₁).deriv hH_open s hs).differentiableAt
            (hH_open.mem_nhds hs)) (((differentiableOn_logEval hg₂).deriv hH_open s
            hs).differentiableAt (hH_open.mem_nhds hs)),
        deriv_deriv_logEval_eq_integral hg₁ hs, deriv_deriv_logEval_eq_integral hg₂ hs,
        setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
          rw [psiKernel_eq_of_hInvariant_eq hg₁ hg₂ hh ht], sub_self]
  obtain ⟨a, ha⟩ := hH_open.exists_eq_add_of_deriv_eq hH_conn (hd_diff.deriv hH_open)
    (differentiableOn_const 0) fun s hs ↦ by rw [hdd_eq s hs, deriv_const]
  obtain ⟨b, hb⟩ := hH_open.exists_eq_add_of_deriv_eq hH_conn hd_diff
    (differentiable_id.const_mul a).differentiableOn fun s hs ↦ by
      change deriv (fun w ↦ logEval g₁ w - logEval g₂ w) s = deriv (fun w ↦ a * w) s
      rw [ha hs, zero_add]
      simp
  let B : ℂ := (g₁.factors.map fun p ↦ (p.2 - 1 / 2) * (Real.log p.1 : ℂ)).sum -
      (g₂.factors.map fun p ↦ (p.2 - 1 / 2) * (Real.log p.1 : ℂ)).sum +
      (((g₁.factors.card : ℂ) - (g₂.factors.card : ℂ)) / 2 * (Real.log (2 * Real.pi) : ℂ))
  have hdeg_eq : g₁.degree = g₂.degree := by
    have h0 := hh 0
    simp only [GammaFactor.hInvariant_zero] at h0
    exact Complex.ofReal_injective h0
  have hlim_aff : Tendsto (fun σ : ℝ ↦ a * (σ : ℂ) + b) atTop (𝓝 B) := by
    have hlim_B := ((tendsto_logEval_sub_stirlingMainTerm hg₁).sub
      (tendsto_logEval_sub_stirlingMainTerm hg₂)).add_const B
    simp only [sub_self, zero_add] at hlim_B
    refine hlim_B.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
    have hms : stirlingMainTerm g₁ σ - stirlingMainTerm g₂ σ = B := by
      dsimp [stirlingMainTerm, B]
      rw [hdeg_eq, hq, hh 1]
      ring
    calc logEval g₁ (σ : ℂ) - stirlingMainTerm g₁ σ - (logEval g₂ (σ : ℂ) -
            stirlingMainTerm g₂ σ) + B = logEval g₁ (σ : ℂ) - logEval g₂ (σ : ℂ) := by
          rw [← hms]; ring
      _ = a * (σ : ℂ) + b := hb (show (σ : ℂ) ∈ Hpos by simp [Hpos, hσ])
  have ha0 : a = 0 := by
    have hinv_c : Tendsto (fun σ : ℝ ↦ ((σ : ℂ)⁻¹)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_inv_atTop_zero.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hσ.le]
    have hmula : Tendsto (fun σ : ℝ ↦ (a * (σ : ℂ) + b) * (σ : ℂ)⁻¹) atTop (𝓝 a) := by
      have hlim : Tendsto (fun σ : ℝ ↦ a + b * (σ : ℂ)⁻¹) atTop (𝓝 a) := by
        simpa using (tendsto_const_nhds (x := a)).add (hinv_c.const_mul b)
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
      field_simp [Complex.ofReal_ne_zero.mpr hσ.ne']
    exact tendsto_nhds_unique hmula (by simpa using hlim_aff.mul hinv_c)
  have hbB : b = B := tendsto_nhds_unique tendsto_const_nhds (by
    have hlim' : Tendsto (fun _ : ℝ ↦ b) atTop (𝓝 B) := by simpa [ha0] using hlim_aff
    exact hlim')
  refine ⟨Complex.exp B, Complex.exp_ne_zero B, ?_, ?_⟩
  · refine GammaFactor.eval_eq_const_mul_of_eqOn_re_pos hg₁ hg₂ (Complex.exp_ne_zero B)
      fun s hs ↦ ?_
    have hdiff_s := hb hs
    change logEval g₁ s - logEval g₂ s = a * s + b at hdiff_s
    rw [ha0, zero_mul, zero_add, hbB] at hdiff_s
    rw [← exp_logEval hg₁ hs, ← exp_logEval hg₂ hs, ← Complex.exp_add]
    congr 1
    linear_combination hdiff_s
  · have hexp_conj : starRingEnd ℂ (Complex.exp B) / Complex.exp B =
        (g₁.factors.map fun p ↦ (p.1 : ℂ) ^ (-(2 * Complex.I * (p.2.im : ℂ)))).prod /
          (g₂.factors.map fun p ↦ (p.1 : ℂ) ^ (-(2 * Complex.I * (p.2.im : ℂ)))).prod := by
      rw [← Complex.exp_conj, ← Complex.exp_sub, show starRingEnd ℂ B - B =
          ((g₁.factors.map fun p ↦ starRingEnd ℂ ((p.2 - 1 / 2) * (Real.log p.1 : ℂ))).sum -
            (g₁.factors.map fun p ↦ (p.2 - 1 / 2) * (Real.log p.1 : ℂ)).sum) -
          ((g₂.factors.map fun p ↦ starRingEnd ℂ ((p.2 - 1 / 2) * (Real.log p.1 : ℂ))).sum -
            (g₂.factors.map fun p ↦ (p.2 - 1 / 2) * (Real.log p.1 : ℂ)).sum) from by
        dsimp [B]
        simp only [map_add, map_sub, map_mul, map_div₀, map_ofNat, Complex.conj_ofReal,
          Complex.conj_natCast, map_multiset_sum, Multiset.map_map, Function.comp_def]
        ring,
        Complex.exp_sub, exp_conj_sub_eq_invRoot_prod hg₁, exp_conj_sub_eq_invRoot_prod hg₂]
    have hP₂ : (g₂.factors.map fun p ↦ (p.1 : ℂ) ^ (-(2 * Complex.I * (p.2.im : ℂ)))).prod ≠ 0 := by
      intro h0
      rw [Multiset.prod_eq_zero_iff] at h0
      obtain ⟨p, hp, hp0⟩ := Multiset.mem_map.mp h0
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (hg₂.scale_pos hp).ne')] at hp0
      exact Complex.exp_ne_zero _ hp0
    rw [show g₁.omega * starRingEnd ℂ (Complex.exp B) / Complex.exp B =
        g₁.omega * (starRingEnd ℂ (Complex.exp B) / Complex.exp B) by ring, hexp_conj]
    have hinv := hω
    rw [GammaFactor.invRootNumber_def, GammaFactor.invRootNumber_def] at hinv
    field_simp [hP₂]
    exact hinv.symm

/-- Equivalence of functional equations under Kaczorowski–Perelli invariant equality. -/
theorem HasFunctionalEquation.of_invariants_eq {F : ℂ → ℂ} {g₁ g₂ : GammaFactor}
    (hfe : HasFunctionalEquation F g₁) (hg₁ : g₁.IsAdmissible) (hg₂ : g₂.IsAdmissible)
    (hω : g₁.invRootNumber = g₂.invRootNumber)
    (hq : g₁.structuralConductor = g₂.structuralConductor)
    (hh : ∀ n : ℕ, g₁.hInvariant n = g₂.hInvariant n) : HasFunctionalEquation F g₂ := by
  obtain ⟨c, hc, hceval, hcomega⟩ := GammaFactor.eq_const_mul_of_invariants_eq hg₁ hg₂ hω hq hh
  rw [hasFunctionalEquation_def] at hfe ⊢
  intro s hs0 hs1
  have h1 := hfe s hs0 hs1
  rw [hceval s, show g₁.conjEval (1 - s) = starRingEnd ℂ c * g₂.conjEval (1 - s) by
    simp [GammaFactor.conjEval_def, hceval]] at h1
  rw [hcomega]
  field_simp [hc]
  linear_combination h1

/-! ### 3. Hypothesis-Sharpness Witnesses -/

/-- Two admissible Gamma factors with equal `structuralConductor` and equal `hInvariant` for all
$n \in \mathbb{N}$, yet unequal `invRootNumber`, cannot satisfy the conclusion of
`GammaFactor.eq_const_mul_of_invariants_eq`. -/
theorem exists_admissible_ne_omega_same_q_hInvariant :
    ∃ g₁ g₂ : GammaFactor, g₁.IsAdmissible ∧ g₂.IsAdmissible ∧
      g₁.structuralConductor = g₂.structuralConductor ∧
      (∀ n : ℕ, g₁.hInvariant n = g₂.hInvariant n) ∧
      ¬ ∃ c : ℂ, c ≠ 0 ∧ (∀ s : ℂ, g₁.eval s = c * g₂.eval s) ∧
        g₂.omega = g₁.omega * starRingEnd ℂ c / c := by
  let g₁ : GammaFactor := { omega := 1, conductor := 1, factors := 0 }
  let g₂ : GammaFactor := { omega := -1, conductor := 1, factors := 0 }
  refine ⟨g₁, g₂,
    (GammaFactor.isAdmissible_def _).mpr ⟨by simp [g₁], zero_lt_one, by simp [g₁]⟩,
    (GammaFactor.isAdmissible_def _).mpr ⟨by simp [g₂], zero_lt_one, by simp [g₂]⟩,
    by simp [GammaFactor.structuralConductor_def, GammaFactor.degree_def,
      GammaFactor.archLambdaProd_def, g₁, g₂],
    fun n ↦ by simp [GammaFactor.hInvariant_def, g₁, g₂], ?_⟩
  rintro ⟨c, _, heval, hω⟩
  have hc1 : c = 1 := by
    have h0 := heval 0
    simpa [GammaFactor.eval_def, g₁, g₂] using h0.symm
  subst hc1
  norm_num [g₁, g₂] at hω

/-- Two admissible Gamma factors with equal `invRootNumber` and equal `hInvariant` for all
$n \in \mathbb{N}$, yet unequal `structuralConductor`, cannot satisfy the conclusion of
`GammaFactor.eq_const_mul_of_invariants_eq`. -/
theorem exists_admissible_ne_q_same_omega_hInvariant :
    ∃ g₁ g₂ : GammaFactor, g₁.IsAdmissible ∧ g₂.IsAdmissible ∧
      g₁.invRootNumber = g₂.invRootNumber ∧
      (∀ n : ℕ, g₁.hInvariant n = g₂.hInvariant n) ∧
      ¬ ∃ c : ℂ, c ≠ 0 ∧ (∀ s : ℂ, g₁.eval s = c * g₂.eval s) ∧
        g₂.omega = g₁.omega * starRingEnd ℂ c / c := by
  let g₁ : GammaFactor := { omega := 1, conductor := 1, factors := 0 }
  let g₂ : GammaFactor := { omega := 1, conductor := 2, factors := 0 }
  refine ⟨g₁, g₂,
    (GammaFactor.isAdmissible_def _).mpr ⟨by simp [g₁], zero_lt_one, by simp [g₁]⟩,
    (GammaFactor.isAdmissible_def _).mpr ⟨by simp [g₂], zero_lt_two, by simp [g₂]⟩,
    by simp [GammaFactor.invRootNumber_def, g₁, g₂],
    fun n ↦ by simp [GammaFactor.hInvariant_def, g₁, g₂], ?_⟩
  rintro ⟨c, _, heval, _⟩
  have h0 := heval 0
  have h1 := heval 1
  simp only [GammaFactor.eval_def, g₁, g₂, Complex.ofReal_one,
    Multiset.map_zero, Multiset.prod_zero, mul_one, Complex.cpow_zero, Complex.cpow_one,
    Complex.ofReal_ofNat] at h0 h1
  norm_num [← h0] at h1

end SelbergClass
