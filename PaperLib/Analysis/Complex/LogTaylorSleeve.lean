module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Bounds

/-!
# Logarithmic Taylor Approximation, Cumulant Recurrence, and Strip-Mapping Sleeve Polynomials

This module develops quantitative complex-analytic and polynomial tools for approximating branches
of the complex logarithm by truncated Taylor polynomials and pulling back holomorphic strips via
explicit univariate polynomials:

1. **Logarithmic Taylor approximation for zero-free polynomials (`Polynomial.norm_sub_taylor_log_le`
   and degree bounds)**: if `g : Polynomial ℂ` has no roots in the closed disk of radius `β > 1`
   and `f` is a holomorphic logarithm of `g` on a disk around `0` of radius `β' > 1`, then the
   `m`-th Taylor polynomial of `f` at `0` approximates `f 1` within
   `g.natDegree / ((m + 1) * β ^ m * (β - 1))`. We also package an unconditional existential
   holomorphic branch (`Polynomial.exists_differentiableOn_log_taylor_bound`) and logarithmic
   truncation-degree bounds (`Real.exists_nat_le_gamma_one_add_log_sub_log`,
   `Real.exists_nat_le_gamma_log_sub_log`), together with a degree-`1` sharpness counterexample as
   `ε → 1⁻`.
2. **Cumulant recurrence and multivariate polynomial degree preservation**: for holomorphic `f, g`
   satisfying `exp ∘ f = g` near `0`, `Complex.iteratedDeriv_eq_sum_binomial_mul_iteratedDeriv_log`
   establishes the binomial recurrence relating `g⁽ᵏ⁾(0)` and `f⁽ʲ⁾(0)`. The recursive
   multivariate polynomials `MvPolynomial.cumulantMvPoly` invert this recurrence over any
   commutative ring while preserving `totalDegree ≤ k`, yielding a multivariate Taylor polynomial
   `MvPolynomial.cumulantTaylorMvPoly` of total degree at most `m`.
3. **Truncated polynomial composition (`MvPolynomial.compCoeffMvPoly`,
   `MvPolynomial.compDerivMvPoly`)**: when `φ` vanishes at `0`, the `k`-th coefficient and `k`-th
   derivative at `0` of `p ∘ φ` depend only on the coefficients of `p` of index at most `k`,
   preserving multivariate polynomial degree bounds `totalDegree ≤ k`.
4. **Strip-mapping sleeve polynomial (`Complex.sleevePoly`, `Complex.sleevePoly_strip_bounds`)**:
   explicit univariate polynomials of degree `⌊(1 + 1 / ρ) exp(1 + 1 / ρ)⌋` fixing `0` and `1`
   that map the disk of radius `sleeveBeta ρ > 1` into the strip
   `{w : -ρ ≤ w.re ≤ 1 + 2ρ, |w.im| ≤ 2ρ}` for every `0 < ρ < 1`.
5. **Non-vacuity and sharpness witnesses**: concrete verifications for quadratic zero-free
   polynomials, degree-`1` logarithmic-bound sharpness, degree-`2` cumulants and compositions, and
   `sleevePoly (1 / 2)`.

## Main declarations

* `Polynomial.norm_sub_taylor_log_le`, `Polynomial.exists_differentiableOn_log_taylor_bound`:
  truncated Taylor approximation for logarithms of zero-free complex polynomials.
* `Real.exists_nat_le_gamma_one_add_log_sub_log`, `Real.exists_nat_le_gamma_log_sub_log`,
  `Real.not_exists_gamma_log_sub_log_at_one`: logarithmic truncation-degree wrappers and degree-`1`
  sharpness witness.
* `Complex.iteratedDeriv_eq_sum_binomial_mul_iteratedDeriv_log`,
  `MvPolynomial.cumulantMvPoly`, `MvPolynomial.totalDegree_cumulantMvPoly_le`,
  `MvPolynomial.eval_cumulantMvPoly_eq`, `MvPolynomial.cumulantTaylorMvPoly`:
  holomorphic cumulant recurrence and degree-preserving multivariate inversion.
* `MvPolynomial.compCoeffMvPoly`, `MvPolynomial.compDerivMvPoly`,
  `MvPolynomial.totalDegree_compDerivMvPoly_le`,
  `MvPolynomial.eval_compDerivMvPoly_eq_iteratedDeriv`:
  degree-preserving truncated composition with a polynomial vanishing at `0`.
* `Complex.sleeveAlpha`, `Complex.sleeveBeta`, `Complex.sleeveDeg`, `Complex.sleeveSigma`,
  `Complex.sleevePoly`, `Complex.sleevePoly_strip_bounds`: explicit sleeve polynomials mapping
  enlarged disks into narrow horizontal strips.

## References

* Alexander Barvinok, *Approximating permanents and hafnians*, arXiv:1601.07518 (2017) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set Topology

/-! ### Section 1: Logarithmic Taylor Approximation for Zero-Free Complex Polynomials -/

namespace Polynomial

section LogTaylorApprox

private lemma exp_multiset_sum (m : Multiset ℂ) :
    Complex.exp m.sum = (m.map Complex.exp).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Complex.exp_add, ih]

private lemma eval_eq_eval_zero_mul_prod_one_sub_div (g : Polynomial ℂ)
    (hroots : ∀ a ∈ g.roots, a ≠ 0) (z : ℂ) :
    g.eval z = g.eval 0 * (g.roots.map fun a ↦ 1 - z / a).prod := by
  have hsplit := (IsAlgClosed.splits g).eq_prod_roots
  have heval (w : ℂ) : g.eval w = g.leadingCoeff * (g.roots.map fun a ↦ w - a).prod := by
    conv_lhs => rw [hsplit]
    simp [eval_multiset_prod, Multiset.map_map]
  have hcongr :
      g.roots.map (fun a ↦ z - a) = g.roots.map (fun a ↦ (-a) * (1 - z / a)) := by
    refine Multiset.map_congr rfl fun a ha ↦ ?_
    have ha0 : a ≠ 0 := hroots a ha
    field_simp [ha0]; ring
  have hzero : g.roots.map (fun a ↦ (0 : ℂ) - a) = g.roots.map (fun a ↦ -a) :=
    Multiset.map_congr rfl fun _ _ ↦ by ring
  rw [heval z, heval 0, hcongr, Multiset.prod_map_mul, hzero]; ring

private lemma one_sub_div_mem_slitPlane {a z : ℂ} (hz : ‖z‖ < ‖a‖) :
    1 - z / a ∈ Complex.slitPlane := by
  have ha0 : 0 < ‖a‖ := lt_of_le_of_lt (norm_nonneg z) hz
  have hdiv : ‖-(z / a)‖ < 1 := by rw [norm_neg, norm_div, div_lt_one ha0]; exact hz
  simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one hdiv

private lemma differentiableOn_log_one_sub_div {a : ℂ} (_ha : a ≠ 0) :
    DifferentiableOn ℂ (fun z ↦ Complex.log (1 - z / a)) (Metric.ball 0 ‖a‖) := by
  intro z hz
  have hz' : ‖z‖ < ‖a‖ := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hlin : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - w / a) z :=
    (differentiableAt_const 1).fun_sub (differentiableAt_id.div_const a)
  exact (hlin.clog (one_sub_div_mem_slitPlane hz')).differentiableWithinAt

private lemma analyticAt_log_one_sub_div_zero {a : ℂ} (ha : a ≠ 0) :
    AnalyticAt ℂ (fun z ↦ Complex.log (1 - z / a)) 0 :=
  (differentiableOn_log_one_sub_div ha).analyticAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (norm_pos_iff.mpr ha)))

private lemma differentiableAt_multiset_sum_log {m : Multiset ℂ} {z : ℂ}
    (hm : ∀ a ∈ m, a ≠ 0 ∧ ‖z‖ < ‖a‖) :
    DifferentiableAt ℂ (fun w ↦ (m.map fun a ↦ Complex.log (1 - w / a)).sum) z := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hm a (Multiset.mem_cons_self a s)
    have hza : z ∈ Metric.ball (0 : ℂ) ‖a‖ := by
      simpa [Metric.mem_ball, dist_zero_right] using ha.2
    have hda : DifferentiableAt ℂ (fun w ↦ Complex.log (1 - w / a)) z :=
      ((differentiableOn_log_one_sub_div ha.1) z hza).differentiableAt
        (Metric.isOpen_ball.mem_nhds hza)
    have hds := ih fun b hb ↦ hm b (Multiset.mem_cons_of_mem hb)
    simpa using hda.fun_add hds

private lemma contDiffAt_multiset_sum_log_zero (m : Multiset ℂ) (hm : ∀ a ∈ m, a ≠ 0) (k : ℕ) :
    ContDiffAt ℂ k (fun z ↦ (m.map fun a ↦ Complex.log (1 - z / a)).sum) 0 := by
  induction m using Multiset.induction_on with
  | empty => simpa using contDiffAt_const
  | cons a s ih =>
    have ha : a ≠ 0 := hm a (Multiset.mem_cons_self a s)
    have hs : ∀ b ∈ s, b ≠ 0 := fun b hb ↦ hm b (Multiset.mem_cons_of_mem hb)
    simpa using ((analyticAt_log_one_sub_div_zero ha).contDiffAt (n := k)).add (ih hs)

private lemma deriv_log_one_sub_div {a z : ℂ} (ha : a ≠ 0) (hz : ‖z‖ < ‖a‖) :
    deriv (fun w ↦ Complex.log (1 - w / a)) z = -(a - z)⁻¹ := by
  have hslit : 1 - z / a ∈ Complex.slitPlane := one_sub_div_mem_slitPlane hz
  have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w / a) (-a⁻¹) z := by
    have := (hasDerivAt_const z (1 : ℂ)).fun_sub ((hasDerivAt_id z).div_const a)
    simpa [one_div] using this
  rw [(hsub.clog hslit).deriv]
  have h1z : 1 - z / a ≠ 0 := Complex.slitPlane_ne_zero hslit
  have haz : a - z ≠ 0 := by
    have : a - z = a * (1 - z / a) := by field_simp [ha]
    rw [this]; exact mul_ne_zero ha h1z
  field_simp [ha, haz, h1z]

private lemma iteratedDeriv_neg_sub_inv {a : ℂ} (k : ℕ) {z : ℂ} (hz : ‖z‖ < ‖a‖) :
    iteratedDeriv k (fun w ↦ -(a - w)⁻¹) z = -(k.factorial : ℂ) * ((a - z) ^ (k + 1))⁻¹ := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have hnhds : Metric.ball (0 : ℂ) ‖a‖ ∈ nhds z :=
      Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hz)
    have heq : iteratedDeriv k (fun w ↦ -(a - w)⁻¹) =ᶠ[nhds z]
        fun w ↦ -(k.factorial : ℂ) * ((a - w) ^ (k + 1))⁻¹ := by
      filter_upwards [hnhds] with w hw
      exact ih (by simpa [Metric.mem_ball, dist_zero_right] using hw)
    have haz : a - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [h] at hz; exact lt_irrefl _ hz
    have hsub : HasDerivAt (fun w : ℂ ↦ a - w) (-1) z := by
      simpa using (hasDerivAt_const z a).fun_sub (hasDerivAt_id z)
    have hpow := hsub.fun_pow (k + 1)
    have hmul := (hpow.fun_inv (pow_ne_zero (k + 1) haz)).const_mul (-(k.factorial : ℂ))
    rw [iteratedDeriv_succ, heq.deriv_eq, hmul.deriv, Nat.factorial_succ]
    push_cast; field_simp [haz]; ring

private lemma iteratedDeriv_log_one_sub_div_zero_div_factorial {a : ℂ} (ha : a ≠ 0) (k : ℕ) :
    iteratedDeriv (k + 1) (fun w ↦ Complex.log (1 - w / a)) 0 /
        (((k + 1).factorial : ℕ) : ℂ) =
      -((a⁻¹) ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hderiv_eq : deriv (fun w ↦ Complex.log (1 - w / a)) =ᶠ[nhds 0]
      fun w ↦ -(a - w)⁻¹ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self ha_pos)] with w hw
    exact deriv_log_one_sub_div ha (by simpa [Metric.mem_ball, dist_zero_right] using hw)
  rw [iteratedDeriv_succ', hderiv_eq.iteratedDeriv_eq, iteratedDeriv_neg_sub_inv k
    (by simpa using ha_pos), sub_zero, Nat.factorial_succ]
  push_cast
  have hk_fac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [inv_pow]; field_simp [hk_fac, hk1, ha]

private lemma iteratedDeriv_multiset_sum_log_zero (m : Multiset ℂ) (hm : ∀ a ∈ m, a ≠ 0)
    (k : ℕ) :
    iteratedDeriv k (fun z ↦ (m.map fun a ↦ Complex.log (1 - z / a)).sum) 0 =
      (m.map fun a ↦ iteratedDeriv k (fun z ↦ Complex.log (1 - z / a)) 0).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a ≠ 0 := hm a (Multiset.mem_cons_self a s)
    have hs : ∀ b ∈ s, b ≠ 0 := fun b hb ↦ hm b (Multiset.mem_cons_of_mem hb)
    have hsum_fn : (fun z ↦ ((a ::ₘ s).map fun b ↦ Complex.log (1 - z / b)).sum) =
        fun z ↦ Complex.log (1 - z / a) + (s.map fun b ↦ Complex.log (1 - z / b)).sum := by
      ext z; simp
    rw [hsum_fn, iteratedDeriv_fun_add (analyticAt_log_one_sub_div_zero ha).contDiffAt
      (contDiffAt_multiset_sum_log_zero s hs k)]
    simp [ih hs]

private lemma sum_Icc_multiset_sum (m : Multiset ℂ) (f : ℂ → ℕ → ℂ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (m.map fun a ↦ f a k).sum =
      (m.map fun a ↦ ∑ k ∈ Finset.Icc 1 n, f a k).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Finset.sum_add_distrib, ih]

private lemma norm_multiset_sum_map_le (m : Multiset ℂ) (f : ℂ → ℂ) {C : ℝ}
    (hf : ∀ a ∈ m, ‖f a‖ ≤ C) : ‖(m.map f).sum‖ ≤ (m.card : ℝ) * C := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hf a (Multiset.mem_cons_self a s)
    have hs := ih fun b hb ↦ hf b (Multiset.mem_cons_of_mem hb)
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one]
    calc
      ‖f a + (s.map f).sum‖ ≤ ‖f a‖ + ‖(s.map f).sum‖ := norm_add_le _ _
      _ ≤ C + (s.card : ℝ) * C := add_le_add ha hs
      _ = ((s.card : ℝ) + 1) * C := by ring

private lemma rootLogBranch_props (g : Polynomial ℂ) {β : ℝ} (hβ : 1 < β)
    (hg₀ : ∀ z : ℂ, ‖z‖ ≤ β → g.eval z ≠ 0) (c : ℂ) (hc : Complex.exp c = g.eval 0) :
    let F : ℂ → ℂ := fun z ↦ c + (g.roots.map fun a ↦ Complex.log (1 - z / a)).sum
    DifferentiableOn ℂ F (Metric.ball 0 β) ∧
      Set.EqOn (Complex.exp ∘ F) g.eval (Metric.ball 0 β) ∧ F 0 = c := by
  have hroots_gt : ∀ a ∈ g.roots, β < ‖a‖ := fun a ha ↦
    lt_of_not_ge fun hle ↦ hg₀ a hle (isRoot_of_mem_roots ha)
  have hroots_ne : ∀ a ∈ g.roots, a ≠ 0 := fun a ha ↦
    norm_pos_iff.mp (by linarith [hroots_gt a ha])
  intro F
  have hdiff : DifferentiableOn ℂ F (Metric.ball 0 β) := fun z hz ↦ by
    have hzβ : ‖z‖ < β := by simpa [Metric.mem_ball, dist_zero_right] using hz
    exact ((differentiableAt_multiset_sum_log fun a ha ↦
      ⟨hroots_ne a ha, hzβ.trans (hroots_gt a ha)⟩).const_add c).differentiableWithinAt
  have hexp : Set.EqOn (Complex.exp ∘ F) g.eval (Metric.ball 0 β) := by
    intro z hz
    have hzβ : ‖z‖ < β := by simpa [Metric.mem_ball, dist_zero_right] using hz
    simp only [Function.comp_apply, F, Complex.exp_add, exp_multiset_sum, Multiset.map_map]
    have hprod_eq :
        (g.roots.map fun a ↦ Complex.exp (Complex.log (1 - z / a))).prod =
          (g.roots.map fun a ↦ 1 - z / a).prod := by
      congr 1
      exact Multiset.map_congr rfl fun a ha ↦ Complex.exp_log
        (Complex.slitPlane_ne_zero (one_sub_div_mem_slitPlane (hzβ.trans (hroots_gt a ha))))
    rw [hprod_eq, hc, ← eval_eq_eval_zero_mul_prod_one_sub_div g hroots_ne z]
  have h0 : F 0 = c := by simp [F]
  exact ⟨hdiff, hexp, h0⟩

/-- **Logarithmic Taylor approximation for zero-free complex polynomials.**
If `g : Polynomial ℂ` has no roots in `Metric.closedBall 0 β` with `1 < β`, and `f` is a
holomorphic logarithm of `g` on `Metric.ball 0 β'` with `1 < β'`, then the `m`-th Taylor
approximation to `f` at `0` evaluated at `1` differs from `f 1` by at most
`g.natDegree / ((m + 1) * β ^ m * (β - 1))`. -/
theorem norm_sub_taylor_log_le (g : Polynomial ℂ) {β : ℝ} (hβ : 1 < β)
    (hg₀ : ∀ z : ℂ, ‖z‖ ≤ β → g.eval z ≠ 0) {f : ℂ → ℂ} {β' : ℝ} (hβ' : 1 < β')
    (hf : DifferentiableOn ℂ f (Metric.ball 0 β'))
    (hfg : Set.EqOn (Complex.exp ∘ f) g.eval (Metric.closedBall 0 1)) (m : ℕ) :
    ‖f 1 - ∑ k ∈ Finset.range (m + 1), iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ≤
      (g.natDegree : ℝ) / (((m + 1 : ℕ) : ℝ) * β ^ m * (β - 1)) := by
  have hroots_gt : ∀ a ∈ g.roots, β < ‖a‖ := fun a ha ↦
    lt_of_not_ge fun hle ↦ hg₀ a hle (isRoot_of_mem_roots ha)
  have hroots_ne : ∀ a ∈ g.roots, a ≠ 0 := fun a ha ↦
    norm_pos_iff.mp (by linarith [hroots_gt a ha])
  let r : ℝ := min β β'
  have hr1 : 1 < r := lt_min hβ hβ'
  let U : Set ℂ := Metric.ball 0 r
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hU_conn : IsPreconnected U := (convex_ball (0 : ℂ) r).isPreconnected
  have h0U : (0 : ℂ) ∈ U := Metric.mem_ball_self (by linarith)
  have h1U : (1 : ℂ) ∈ U := by simpa [U, Metric.mem_ball, dist_zero_right] using hr1
  have hU_sub_β' : U ⊆ Metric.ball 0 β' := Metric.ball_subset_ball (min_le_right _ _)
  have hU_sub_β : U ⊆ Metric.ball 0 β := Metric.ball_subset_ball (min_le_left _ _)
  have hU_exp : Set.EqOn (Complex.exp ∘ f) g.eval U := by
    have hev : (Complex.exp ∘ f) =ᶠ[nhds (0 : ℂ)] g.eval := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos)] with z hz
      exact hfg (Metric.ball_subset_closedBall hz)
    exact ((Complex.differentiable_exp.comp_differentiableOn
      (hf.mono hU_sub_β')).analyticOnNhd hU_open).eqOn_of_preconnected_of_eventuallyEq
      (g.differentiable.differentiableOn.analyticOnNhd hU_open) hU_conn h0U hev
  have hf0_exp : Complex.exp (f 0) = g.eval 0 := by
    simpa using hfg (Metric.mem_closedBall_self zero_le_one)
  let F : ℂ → ℂ := fun z ↦ f 0 + (g.roots.map fun a ↦ Complex.log (1 - z / a)).sum
  obtain ⟨hF_diff_β, hF_exp_β, hF0⟩ := rootLogBranch_props g hβ hg₀ (f 0) hf0_exp
  have hfF : Set.EqOn f F U :=
    ((hf.mono hU_sub_β').continuousOn).eqOn_of_eqOn_exp_comp
      (hF_diff_β.mono hU_sub_β).continuousOn hU_conn
      (fun z hz ↦ (hU_exp hz).trans (hF_exp_β (hU_sub_β hz)).symm) h0U hF0.symm
  have hf_nhds : f =ᶠ[nhds (0 : ℂ)] F := by
    filter_upwards [hU_open.mem_nhds h0U] with z hz using hfF hz
  have hsum_taylor :
      ∑ k ∈ Finset.range (m + 1), iteratedDeriv k f 0 / (k.factorial : ℂ) =
        f 0 - (g.roots.map fun a ↦ ∑ k ∈ Finset.Icc 1 m, (a⁻¹) ^ k / (k : ℂ)).sum := by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m)]
    simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    change f 0 + ∑ k ∈ Finset.Icc 1 m, iteratedDeriv k f 0 / (k.factorial : ℂ) = _
    have hterm : ∀ k ∈ Finset.Icc 1 m,
        iteratedDeriv k f 0 / (k.factorial : ℂ) =
          -(g.roots.map fun a ↦ (a⁻¹) ^ k / (k : ℂ)).sum := by
      intro k hk
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := (Finset.mem_Icc.mp hk).1; omega⟩
      rw [hf_nhds.iteratedDeriv_eq (j + 1)]
      have h0_const : iteratedDeriv (j + 1) (fun _ : ℂ ↦ f 0) 0 = 0 := by
        simp [iteratedDeriv_succ']
      rw [show F = (fun z ↦ f 0 + (g.roots.map fun a ↦ Complex.log (1 - z / a)).sum) from rfl,
        iteratedDeriv_fun_add contDiffAt_const
          (contDiffAt_multiset_sum_log_zero g.roots hroots_ne (j + 1)),
        h0_const, zero_add, iteratedDeriv_multiset_sum_log_zero g.roots hroots_ne]
      have hdiv :
          (g.roots.map fun a ↦ iteratedDeriv (j + 1) (fun z ↦ Complex.log (1 - z / a)) 0).sum /
              (((j + 1).factorial : ℕ) : ℂ) =
            (g.roots.map fun a ↦ iteratedDeriv (j + 1) (fun z ↦ Complex.log (1 - z / a)) 0 /
              (((j + 1).factorial : ℕ) : ℂ)).sum := by
        simp [div_eq_mul_inv, Multiset.sum_map_mul_right]
      rw [hdiv, Multiset.map_congr rfl fun a ha ↦
        iteratedDeriv_log_one_sub_div_zero_div_factorial (hroots_ne a ha) j, Multiset.sum_map_neg]
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib,
      sum_Icc_multiset_sum g.roots (fun a k ↦ (a⁻¹) ^ k / (k : ℂ)) m, sub_eq_add_neg]
  rw [hfF h1U, hsum_taylor]
  have hdiff_eq :
      F 1 - (f 0 - (g.roots.map fun a ↦ ∑ k ∈ Finset.Icc 1 m, (a⁻¹) ^ k / (k : ℂ)).sum) =
        (g.roots.map fun a ↦
          Complex.log (1 - a⁻¹) + ∑ k ∈ Finset.Icc 1 m, (a⁻¹) ^ k / (k : ℂ)).sum := by
    simp only [F, one_div]
    have hadd :
        (g.roots.map fun a ↦ Complex.log (1 - a⁻¹)).sum +
            (g.roots.map fun a ↦ ∑ k ∈ Finset.Icc 1 m, (a⁻¹) ^ k / (k : ℂ)).sum =
          (g.roots.map fun a ↦
            Complex.log (1 - a⁻¹) + ∑ k ∈ Finset.Icc 1 m, (a⁻¹) ^ k / (k : ℂ)).sum := by
      induction g.roots using Multiset.induction_on with
      | empty => simp
      | cons a s ih => simp; ring
    linear_combination hadd
  rw [hdiff_eq]
  have hterm_bound : ∀ a ∈ g.roots,
      ‖Complex.log (1 - a⁻¹) + ∑ k ∈ Finset.Icc 1 m, (a⁻¹) ^ k / (k : ℂ)‖ ≤
        1 / (((m + 1 : ℕ) : ℝ) * β ^ m * (β - 1)) := by
    intro a ha
    have ha_inv_lt : ‖a⁻¹‖ < β⁻¹ := by
      rw [norm_inv]; exact inv_strictAnti₀ (by linarith) (hroots_gt a ha)
    have hβ_inv_lt : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
    have ha_inv_lt_one : ‖a⁻¹‖ < 1 := ha_inv_lt.trans hβ_inv_lt
    have hslit : 1 - a⁻¹ ∈ Complex.slitPlane := by
      simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one
        (by simpa [norm_neg] using ha_inv_lt_one)
    have hnorm_eq :
        ‖Complex.log (1 - a⁻¹) + ∑ k ∈ Finset.Icc 1 m, (a⁻¹) ^ k / (k : ℂ)‖ =
          ‖Complex.log (1 - a⁻¹)⁻¹ - ∑ k ∈ Finset.Icc 1 m, (a⁻¹) ^ k / (k : ℂ)‖ := by
      rw [Complex.log_inv _ (Complex.slitPlane_arg_ne_pi hslit), ← norm_neg]; congr 1; ring
    rw [hnorm_eq]
    have hbase := Complex.norm_log_one_sub_inv_sub_sum_Icc_le m ha_inv_lt_one
    have h1_sub_pos : 0 < 1 - β⁻¹ := sub_pos.mpr hβ_inv_lt
    have hpow_le : ‖a⁻¹‖ ^ (m + 1) ≤ (β⁻¹) ^ (m + 1) :=
      pow_le_pow_left₀ (norm_nonneg _) ha_inv_lt.le (m + 1)
    have hinv_le : (1 - ‖a⁻¹‖)⁻¹ ≤ (1 - β⁻¹)⁻¹ := inv_anti₀ h1_sub_pos (by linarith)
    have hcalc : (β⁻¹) ^ (m + 1) * (1 - β⁻¹)⁻¹ / ((m : ℝ) + 1) =
        1 / (((m + 1 : ℕ) : ℝ) * β ^ m * (β - 1)) := by
      have hβ0 : β ≠ 0 := by linarith
      have hβ1 : β - 1 ≠ 0 := by linarith
      rw [show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring, pow_succ', inv_pow]
      field_simp [hβ0, hβ1]
    refine hbase.trans (le_trans ?_ hcalc.le)
    gcongr
  have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  have hsum_le := norm_multiset_sum_map_le g.roots
    (fun a ↦ Complex.log (1 - a⁻¹) + ∑ k ∈ Finset.Icc 1 m, (a⁻¹) ^ k / (k : ℂ)) hterm_bound
  have hcard : (g.roots.card : ℝ) ≤ (g.natDegree : ℝ) := by
    exact_mod_cast Polynomial.card_roots' g
  calc
    ‖(g.roots.map fun a ↦
          Complex.log (1 - a⁻¹) + ∑ k ∈ Finset.Icc 1 m, (a⁻¹) ^ k / (k : ℂ)).sum‖
        ≤ (g.roots.card : ℝ) * (1 / (((m + 1 : ℕ) : ℝ) * β ^ m * (β - 1))) := hsum_le
    _ ≤ (g.natDegree : ℝ) * (1 / (((m + 1 : ℕ) : ℝ) * β ^ m * (β - 1))) := by gcongr
    _ = (g.natDegree : ℝ) / (((m + 1 : ℕ) : ℝ) * β ^ m * (β - 1)) := by ring

/-- **Existential holomorphic branch with quantitative Taylor approximation.**
If `g : Polynomial ℂ` has no roots in `Metric.closedBall 0 β` with `1 < β`, then there exists a
holomorphic branch `f` of `log ∘ g` on `Metric.ball 0 β` satisfying `f 0 = Complex.log (g.eval 0)`
and the truncated Taylor error bound of `Polynomial.norm_sub_taylor_log_le` for all `m : ℕ`. -/
theorem exists_differentiableOn_log_taylor_bound (g : Polynomial ℂ) {β : ℝ} (hβ : 1 < β)
    (hg₀ : ∀ z : ℂ, ‖z‖ ≤ β → g.eval z ≠ 0) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 β) ∧
      Set.EqOn (Complex.exp ∘ f) g.eval (Metric.ball 0 β) ∧
      f 0 = Complex.log (g.eval 0) ∧
      ∀ m : ℕ,
        ‖f 1 - ∑ k ∈ Finset.range (m + 1), iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ≤
          (g.natDegree : ℝ) / (((m + 1 : ℕ) : ℝ) * β ^ m * (β - 1)) := by
  have hg0_ne : g.eval 0 ≠ 0 := hg₀ 0 (by simp; linarith)
  obtain ⟨hf_diff, hf_exp, hf0⟩ :=
    rootLogBranch_props g hβ hg₀ (Complex.log (g.eval 0)) (Complex.exp_log hg0_ne)
  exact ⟨_, hf_diff, hf_exp, hf0, fun m ↦ norm_sub_taylor_log_le g hβ hg₀ hβ hf_diff
    (hf_exp.mono (Metric.closedBall_subset_ball hβ)) m⟩

end LogTaylorApprox

end Polynomial

namespace Real

section DegreeWrappers

private lemma exists_nat_le_gamma_of_one_le {β : ℝ} (hβ : 1 < β) :
    ∃ γ > 0, ∀ {d : ℕ}, 0 < d → ∀ {ε T : ℝ}, 0 < ε → ε < 1 →
      1 ≤ T → Real.log d - Real.log ε ≤ T →
      ∃ m : ℕ, (m : ℝ) ≤ γ * T ∧
        (d : ℝ) / (((m + 1 : ℕ) : ℝ) * β ^ m * (β - 1)) ≤ ε := by
  have hlogβ : 0 < Real.log β := Real.log_pos hβ
  have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  let C : ℝ := max 0 (-Real.log (β - 1))
  have hC0 : 0 ≤ C := le_max_left _ _
  refine ⟨(1 + C + Real.log β) / Real.log β, by positivity, ?_⟩
  intro d hd ε T hε0 hε1 hT1 hTlog
  have hlogd : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  have hlogε : Real.log ε < 0 := Real.log_neg hε0 hε1
  let x : ℝ := (Real.log d - Real.log ε + C) / Real.log β
  have hx0 : 0 ≤ x := div_nonneg (by linarith) hlogβ.le
  refine ⟨Nat.ceil x, ?_, ?_⟩
  · have hnum : Real.log d - Real.log ε + C + Real.log β ≤ (1 + C + Real.log β) * T := by nlinarith
    have hx1 : x + 1 ≤ ((1 + C + Real.log β) / Real.log β) * T := by
      have hx_add : x + 1 = (Real.log d - Real.log ε + C + Real.log β) / Real.log β := by
        simp [x]; field_simp [hlogβ.ne']
      rw [hx_add]
      exact (div_le_div_of_nonneg_right hnum hlogβ.le).trans_eq (by ring)
    exact (Nat.ceil_lt_add_one hx0).le.trans hx1
  · have hm_ge : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
    have hx_eq : x * Real.log β = Real.log d - Real.log ε + C := div_mul_cancel₀ _ hlogβ.ne'
    have hC_ge : -Real.log (β - 1) ≤ C := le_max_right _ _
    have hmul_ge : Real.log d - Real.log ε - Real.log (β - 1) ≤
        (Nat.ceil x : ℝ) * Real.log β := by nlinarith
    have hexp_ge : (d : ℝ) / (ε * (β - 1)) ≤ β ^ (Nat.ceil x) := by
      have hLHS : Real.exp (Real.log d - Real.log ε - Real.log (β - 1)) =
          (d : ℝ) / (ε * (β - 1)) := by
        rw [Real.exp_sub, Real.exp_sub, Real.exp_log (by positivity), Real.exp_log hε0,
          Real.exp_log hβ1, div_div]
      rw [← hLHS, ← Real.exp_log (by linarith : 0 < β), ← exp_natCast_mul]
      exact Real.exp_le_exp.mpr (by simpa [Real.exp_log (by linarith : 0 < β)] using hmul_ge)
    have hpow_ge : (d : ℝ) ≤ ε * (β ^ (Nat.ceil x) * (β - 1)) := by
      have := mul_le_mul_of_nonneg_right hexp_ge (by positivity : 0 ≤ ε * (β - 1))
      rw [div_mul_cancel₀ _ (by positivity)] at this; linarith
    have hm1 : (1 : ℝ) ≤ ((Nat.ceil x + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
    have hden_pos : 0 < ((Nat.ceil x + 1 : ℕ) : ℝ) * β ^ (Nat.ceil x) * (β - 1) := by positivity
    rw [div_le_iff₀ hden_pos]
    calc (d : ℝ) ≤ ε * (1 * β ^ (Nat.ceil x) * (β - 1)) := by linarith
      _ ≤ ε * (((Nat.ceil x + 1 : ℕ) : ℝ) * β ^ (Nat.ceil x) * (β - 1)) := by gcongr

/-- **Logarithmic Taylor degree bound with unit offset (valid for all `d ≥ 1` and `ε ∈ (0, 1)`).**
For every `β > 1`, there exists `γ > 0` such that for all `d ≥ 1` and `0 < ε < 1`, some degree
`m ≤ γ * (1 + Real.log d - Real.log ε)` achieves truncation error at most `ε`. -/
theorem exists_nat_le_gamma_one_add_log_sub_log {β : ℝ} (hβ : 1 < β) :
    ∃ γ > 0, ∀ {d : ℕ}, 0 < d → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∃ m : ℕ, (m : ℝ) ≤ γ * (1 + Real.log d - Real.log ε) ∧
        (d : ℝ) / (((m + 1 : ℕ) : ℝ) * β ^ m * (β - 1)) ≤ ε := by
  obtain ⟨γ, hγ, h⟩ := exists_nat_le_gamma_of_one_le hβ
  refine ⟨γ, hγ, fun {d} hd {ε} hε0 hε1 ↦ ?_⟩
  have hlogd : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  have hlogε : Real.log ε < 0 := Real.log_neg hε0 hε1
  exact h hd hε0 hε1 (by linarith) (by linarith)

/-- **Pure logarithmic Taylor degree bound when `d ≥ 2` or `ε ≤ 1 / 2`.**
Outside the regime `(d = 1, ε → 1⁻)`, no additive constant is needed: for every `β > 1` there
exists `γ > 0` such that `m ≤ γ * (Real.log d - Real.log ε)` suffices. -/
theorem exists_nat_le_gamma_log_sub_log {β : ℝ} (hβ : 1 < β) :
    ∃ γ > 0, ∀ {d : ℕ}, 0 < d → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      (2 ≤ d ∨ ε ≤ 1 / 2) →
      ∃ m : ℕ, (m : ℝ) ≤ γ * (Real.log d - Real.log ε) ∧
        (d : ℝ) / (((m + 1 : ℕ) : ℝ) * β ^ m * (β - 1)) ≤ ε := by
  obtain ⟨γ₀, hγ₀, h⟩ := exists_nat_le_gamma_of_one_le hβ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le_one : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  refine ⟨γ₀ / Real.log 2, div_pos hγ₀ hlog2_pos, fun {d} hd {ε} hε0 hε1 hcase ↦ ?_⟩
  have hlogd : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  have hlogε : Real.log ε < 0 := Real.log_neg hε0 hε1
  have hdiff_ge : Real.log 2 ≤ Real.log d - Real.log ε := by
    rcases hcase with hd2 | hε_half
    · linarith [Real.log_le_log (by norm_num) (by exact_mod_cast hd2 : (2 : ℝ) ≤ d)]
    · have hle : Real.log ε ≤ -Real.log 2 := by
        rw [← Real.log_inv (2 : ℝ)]; exact Real.log_le_log hε0 (by linarith)
      linarith
  have hT1 : 1 ≤ (Real.log d - Real.log ε) / Real.log 2 := (one_le_div hlog2_pos).mpr hdiff_ge
  have hTlog : Real.log d - Real.log ε ≤ (Real.log d - Real.log ε) / Real.log 2 :=
    (le_div_iff₀ hlog2_pos).mpr (mul_le_of_le_one_right (by linarith) hlog2_le_one)
  obtain ⟨m, hm1, hm2⟩ := h hd hε0 hε1 hT1 hTlog
  exact ⟨m, hm1.trans_eq (by ring), hm2⟩

/-- Specialization of `Real.exists_nat_le_gamma_log_sub_log` for `2 ≤ d`. -/
theorem exists_nat_le_gamma_log_sub_log_of_two_le {β : ℝ} (hβ : 1 < β) :
    ∃ γ > 0, ∀ {d : ℕ}, 2 ≤ d → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∃ m : ℕ, (m : ℝ) ≤ γ * (Real.log d - Real.log ε) ∧
        (d : ℝ) / (((m + 1 : ℕ) : ℝ) * β ^ m * (β - 1)) ≤ ε := by
  obtain ⟨γ, hγ, h⟩ := exists_nat_le_gamma_log_sub_log hβ
  exact ⟨γ, hγ, fun {d} hd {ε} hε0 hε1 ↦ h (by omega) hε0 hε1 (Or.inl hd)⟩

/-- Specialization of `Real.exists_nat_le_gamma_log_sub_log` for `ε ≤ 1 / 2`. -/
theorem exists_nat_le_gamma_log_sub_log_of_le_half {β : ℝ} (hβ : 1 < β) :
    ∃ γ > 0, ∀ {d : ℕ}, 0 < d → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
      ∃ m : ℕ, (m : ℝ) ≤ γ * (Real.log d - Real.log ε) ∧
        (d : ℝ) / (((m + 1 : ℕ) : ℝ) * β ^ m * (β - 1)) ≤ ε := by
  obtain ⟨γ, hγ, h⟩ := exists_nat_le_gamma_log_sub_log hβ
  exact ⟨γ, hγ, fun {d} hd {ε} hε0 hεh ↦ h hd hε0 (by linarith) (Or.inr hεh)⟩

end DegreeWrappers

end Real

namespace Polynomial

/-- Combined holomorphic logarithm branch and logarithmic Taylor truncation degree wrapper for a
zero-free complex polynomial. -/
theorem exists_nat_log_taylor_error_le {β : ℝ} (hβ : 1 < β) :
    ∃ γ > 0, ∀ (g : Polynomial ℂ), (∀ z : ℂ, ‖z‖ ≤ β → g.eval z ≠ 0) →
      ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        ∃ (f : ℂ → ℂ) (m : ℕ),
          DifferentiableOn ℂ f (Metric.ball 0 β) ∧
          Set.EqOn (Complex.exp ∘ f) g.eval (Metric.ball 0 β) ∧
          f 0 = Complex.log (g.eval 0) ∧
          (m : ℝ) ≤ γ * (1 + Real.log (max g.natDegree 1 : ℕ) - Real.log ε) ∧
          ‖f 1 - ∑ k ∈ Finset.range (m + 1), iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ≤ ε := by
  obtain ⟨γ, hγ, hdeg⟩ := Real.exists_nat_le_gamma_one_add_log_sub_log hβ
  refine ⟨γ, hγ, fun g hg₀ {ε} hε0 hε1 ↦ ?_⟩
  obtain ⟨f, hf, hfg, hf0, hbound⟩ := exists_differentiableOn_log_taylor_bound g hβ hg₀
  obtain ⟨m, hm_deg, hm_err⟩ := hdeg (Nat.lt_of_lt_of_le Nat.one_pos (le_max_right _ 1)) hε0 hε1
  refine ⟨f, m, hf, hfg, hf0, hm_deg, (hbound m).trans ?_⟩
  have hle : (g.natDegree : ℝ) ≤ ((max g.natDegree 1 : ℕ) : ℝ) := by
    exact_mod_cast le_max_left g.natDegree 1
  have hden : 0 < (((m + 1 : ℕ) : ℝ) * β ^ m * (β - 1)) := by
    have : 0 < β - 1 := sub_pos.mpr hβ; positivity
  exact (div_le_div_of_nonneg_right hle hden.le).trans hm_err

end Polynomial

/-! ### Section 2: Cumulant Recurrence and Multivariate Polynomial Degree Preservation -/

namespace Complex

/-- **Holomorphic cumulant recurrence.**
If `f` is differentiable on an open neighborhood `U` of `0` and `exp ∘ f = g` on `U`, then for
every `k ≥ 1`, `g⁽ᵏ⁾(0) = ∑ j ∈ Finset.range k, (k - 1).choose j * g⁽ʲ⁾(0) * f⁽ᵏ⁻ʲ⁾(0)`. -/
theorem iteratedDeriv_eq_sum_binomial_mul_iteratedDeriv_log
    {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hfg : Set.EqOn (Complex.exp ∘ f) g U)
    {k : ℕ} (hk : 1 ≤ k) :
    iteratedDeriv k g 0 =
      ∑ j ∈ Finset.range k,
        (((k - 1).choose j : ℕ) : ℂ) * iteratedDeriv j g 0 * iteratedDeriv (k - j) f 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hf_an : AnalyticOnNhd ℂ f U := hf.analyticOnNhd hU
  have hg_an : AnalyticAt ℂ g 0 := by
    have hexp_an : AnalyticAt ℂ (Complex.exp ∘ f) 0 :=
      (Complex.differentiable_exp.analyticAt _).comp (hf_an 0 h0)
    have hev : (Complex.exp ∘ f) =ᶠ[nhds (0 : ℂ)] g := by
      filter_upwards [hU.mem_nhds h0] with z hz using hfg hz
    exact hexp_an.congr hev
  have hderiv_eq : deriv g =ᶠ[nhds (0 : ℂ)] g * deriv f := by
    filter_upwards [hU.mem_nhds h0] with z hz
    have hev_z : g =ᶠ[nhds z] Complex.exp ∘ f := by
      filter_upwards [hU.mem_nhds hz] with w hw using (hfg hw).symm
    have hcexp : HasDerivAt (Complex.exp ∘ f) (Complex.exp (f z) * deriv f z) z :=
      (hf_an z hz).differentiableAt.hasDerivAt.cexp
    simp only [Pi.mul_apply]
    rw [hev_z.deriv_eq, hcexp.deriv, ← hfg hz, Function.comp_apply]
  have hmul := iteratedDeriv_mul hg_an.contDiffAt (hf_an 0 h0).deriv.contDiffAt (n := n)
  rw [iteratedDeriv_succ', hderiv_eq.iteratedDeriv_eq, hmul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [← iteratedDeriv_succ', show n - j + 1 = n + 1 - j by omega]

end Complex

namespace MvPolynomial

section Cumulant

/-- Recursive multivariate polynomial inverting the cumulant recurrence: given an inverse constant
`g0Inv` for `g(0)` and polynomials `G k` representing `g⁽ᵏ⁾(0)`, `cumulantMvPoly g0Inv G k`
computes `f⁽ᵏ⁾(0)` for `k ≥ 1` (and `0` at `k = 0`). -/
noncomputable def cumulantMvPoly {σ K : Type*} [CommRing K]
    (g0Inv : K) (G : ℕ → MvPolynomial σ K) : ℕ → MvPolynomial σ K
  | 0 => 0
  | k + 1 =>
    MvPolynomial.C g0Inv * (G (k + 1) - ∑ j ∈ Finset.Icc 1 k,
      if _ : 1 ≤ j ∧ j ≤ k then
        MvPolynomial.C (k.choose j : K) * G j * cumulantMvPoly g0Inv G (k + 1 - j)
      else 0)
termination_by k => k
decreasing_by omega

/-- Definitional value of `cumulantMvPoly` at `0`. -/
@[simp]
theorem cumulantMvPoly_zero {σ K : Type*} [CommRing K]
    (g0Inv : K) (G : ℕ → MvPolynomial σ K) :
    cumulantMvPoly g0Inv G 0 = 0 := by
  rw [cumulantMvPoly]

/-- Successor recurrence for `cumulantMvPoly`. -/
theorem cumulantMvPoly_succ {σ K : Type*} [CommRing K]
    (g0Inv : K) (G : ℕ → MvPolynomial σ K) (k : ℕ) :
    cumulantMvPoly g0Inv G (k + 1) =
      MvPolynomial.C g0Inv * (G (k + 1) - ∑ j ∈ Finset.Icc 1 k,
        MvPolynomial.C (k.choose j : K) * G j * cumulantMvPoly g0Inv G (k + 1 - j)) := by
  rw [cumulantMvPoly]
  congr 2
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  split_ifs with h
  · rfl
  · exact absurd (Finset.mem_Icc.mp hj) h

private theorem totalDegree_finsetSum_le' {σ R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) {d : ℕ}
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le
      (hf a (Finset.mem_insert_self a s)) (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)))

/-- **Degree preservation for `cumulantMvPoly`.**
If `(G j).totalDegree ≤ j` for all `1 ≤ j ≤ k`, then
`(cumulantMvPoly g0Inv G k).totalDegree ≤ k`. -/
theorem totalDegree_cumulantMvPoly_le {σ K : Type*} [CommRing K]
    (g0Inv : K) {G : ℕ → MvPolynomial σ K} {k : ℕ}
    (hdeg : ∀ j, 1 ≤ j → j ≤ k → (G j).totalDegree ≤ j) :
    (cumulantMvPoly g0Inv G k).totalDegree ≤ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp
    | succ n =>
      rw [cumulantMvPoly_succ]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add, sub_eq_add_neg]
      refine (MvPolynomial.totalDegree_add _ _).trans
        (max_le (hdeg (n + 1) (by omega) le_rfl) ?_)
      rw [MvPolynomial.totalDegree_neg]
      refine totalDegree_finsetSum_le' _ _ fun j hj ↦ ?_
      have hj' := Finset.mem_Icc.mp hj
      have hG : (G j).totalDegree ≤ j := hdeg j hj'.1 (by omega)
      have hrec : (cumulantMvPoly g0Inv G (n + 1 - j)).totalDegree ≤ n + 1 - j :=
        ih (n + 1 - j) (by omega) fun i hi1 hi2 ↦ hdeg i hi1 (by omega)
      calc
        (MvPolynomial.C (n.choose j : K) * G j *
            cumulantMvPoly g0Inv G (n + 1 - j)).totalDegree
            ≤ (MvPolynomial.C (n.choose j : K) * G j).totalDegree +
                (cumulantMvPoly g0Inv G (n + 1 - j)).totalDegree := MvPolynomial.totalDegree_mul _ _
        _ ≤ ((MvPolynomial.C (n.choose j : K)).totalDegree + (G j).totalDegree) + (n + 1 - j) :=
              Nat.add_le_add (MvPolynomial.totalDegree_mul _ _) hrec
        _ ≤ 0 + j + (n + 1 - j) := by rw [MvPolynomial.totalDegree_C]; omega
        _ = n + 1 := by omega

/-- **Evaluation and uniqueness for `cumulantMvPoly`.**
If `g0Inv * g0 = 1`, `G j` evaluates at `a` to `g_val j` for `1 ≤ j ≤ k`, and `(g_val, f_val)`
satisfy the binomial cumulant recurrence up to `k`, then `cumulantMvPoly g0Inv G k` evaluates at
`a` to `f_val k`. -/
theorem eval_cumulantMvPoly_eq {σ K : Type*} [CommRing K]
    {g0 g0Inv : K} (hg0 : g0Inv * g0 = 1) {G : ℕ → MvPolynomial σ K}
    (a : σ → K) {f_val g_val : ℕ → K} (hg_zero : g_val 0 = g0) {k : ℕ} (hk : 1 ≤ k)
    (hg_eval : ∀ j, 1 ≤ j → j ≤ k → MvPolynomial.eval a (G j) = g_val j)
    (hrec : ∀ m, 1 ≤ m → m ≤ k →
      g_val m = ∑ j ∈ Finset.range m, ((m - 1).choose j : K) * g_val j * f_val (m - j)) :
    MvPolynomial.eval a (cumulantMvPoly g0Inv G k) = f_val k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    rw [cumulantMvPoly_succ, map_mul, MvPolynomial.eval_C, map_sub, map_sum,
      hg_eval (n + 1) (by omega) le_rfl]
    have hrec_n :
        g_val (n + 1) = g0 * f_val (n + 1) +
          ∑ j ∈ Finset.Icc 1 n, (n.choose j : K) * g_val j * f_val (n + 1 - j) := by
      have h1 := hrec (n + 1) (by omega) le_rfl
      simp only [Nat.add_sub_cancel] at h1
      rw [h1, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)]
      have h0_term : (n.choose 0 : K) * g_val 0 * f_val (n + 1 - 0) = g0 * f_val (n + 1) := by
        simp [hg_zero]
      rw [h0_term]; rfl
    have hsum_eval :
        ∑ j ∈ Finset.Icc 1 n, MvPolynomial.eval a (MvPolynomial.C (n.choose j : K) * G j *
            cumulantMvPoly g0Inv G (n + 1 - j)) =
          ∑ j ∈ Finset.Icc 1 n, (n.choose j : K) * g_val j * f_val (n + 1 - j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_Icc.mp hj
      simp only [map_mul, MvPolynomial.eval_C]
      rw [hg_eval j hj'.1 (by omega), ih (n + 1 - j) (by omega) (by omega)
        (fun i hi1 hi2 ↦ hg_eval i hi1 (by omega)) (fun m hm1 hm2 ↦ hrec m hm1 (by omega))]
    rw [hsum_eval, hrec_n]
    calc
      g0Inv * (g0 * f_val (n + 1) +
          ∑ j ∈ Finset.Icc 1 n, (n.choose j : K) * g_val j * f_val (n + 1 - j) -
          ∑ j ∈ Finset.Icc 1 n, (n.choose j : K) * g_val j * f_val (n + 1 - j))
          = (g0Inv * g0) * f_val (n + 1) := by ring
      _ = f_val (n + 1) := by rw [hg0, one_mul]

/-- Field convenience specialization of `MvPolynomial.eval_cumulantMvPoly_eq` with
`g0Inv = g0⁻¹`. -/
theorem eval_cumulantMvPoly_inv_eq {σ K : Type*} [Field K]
    {g0 : K} (hg0 : g0 ≠ 0) {G : ℕ → MvPolynomial σ K}
    (a : σ → K) {f_val g_val : ℕ → K} (hg_zero : g_val 0 = g0) {k : ℕ} (hk : 1 ≤ k)
    (hg_eval : ∀ j, 1 ≤ j → j ≤ k → MvPolynomial.eval a (G j) = g_val j)
    (hrec : ∀ m, 1 ≤ m → m ≤ k →
      g_val m = ∑ j ∈ Finset.range m, ((m - 1).choose j : K) * g_val j * f_val (m - j)) :
    MvPolynomial.eval a (cumulantMvPoly g0⁻¹ G k) = f_val k :=
  eval_cumulantMvPoly_eq (inv_mul_cancel₀ hg0) a hg_zero hk hg_eval hrec

/-- Multivariate polynomial representing the `m`-th Taylor polynomial of `log ∘ g` evaluated at `1`,
built from `f0`, `g0`, and the derivative polynomials `G j`. -/
noncomputable def cumulantTaylorMvPoly {σ K : Type*} [Field K]
    (g0 f0 : K) (G : ℕ → MvPolynomial σ K) (m : ℕ) : MvPolynomial σ K :=
  MvPolynomial.C f0 + ∑ k ∈ Finset.Icc 1 m,
    MvPolynomial.C ((k.factorial : K)⁻¹) * cumulantMvPoly g0⁻¹ G k

/-- Definitional unfolding of `cumulantTaylorMvPoly`. -/
theorem cumulantTaylorMvPoly_def {σ K : Type*} [Field K]
    (g0 f0 : K) (G : ℕ → MvPolynomial σ K) (m : ℕ) :
    cumulantTaylorMvPoly g0 f0 G m =
      MvPolynomial.C f0 + ∑ k ∈ Finset.Icc 1 m,
        MvPolynomial.C ((k.factorial : K)⁻¹) * cumulantMvPoly g0⁻¹ G k := rfl

/-- Degree bound `(cumulantTaylorMvPoly g0 f0 G m).totalDegree ≤ m`. -/
theorem totalDegree_cumulantTaylorMvPoly_le {σ K : Type*} [Field K]
    (g0 f0 : K) {G : ℕ → MvPolynomial σ K} {m : ℕ}
    (hdeg : ∀ j, 1 ≤ j → j ≤ m → (G j).totalDegree ≤ j) :
    (cumulantTaylorMvPoly g0 f0 G m).totalDegree ≤ m := by
  rw [cumulantTaylorMvPoly_def]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp)
    (totalDegree_finsetSum_le' _ _ fun k hk ↦ ?_))
  have hk' := Finset.mem_Icc.mp hk
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (totalDegree_cumulantMvPoly_le g0⁻¹ fun j hj1 hj2 ↦ hdeg j hj1 (by omega)).trans hk'.2

/-- Evaluation of `cumulantTaylorMvPoly` equals the `m`-th Taylor polynomial at `1` of a
holomorphic logarithm `f` of `g`. -/
theorem eval_cumulantTaylorMvPoly_eq {σ : Type*}
    {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hfg : Set.EqOn (Complex.exp ∘ f) g U)
    {G : ℕ → MvPolynomial σ ℂ} (a : σ → ℂ) {m : ℕ}
    (hg_eval : ∀ k, 1 ≤ k → k ≤ m → MvPolynomial.eval a (G k) = iteratedDeriv k g 0) :
    MvPolynomial.eval a (cumulantTaylorMvPoly (g 0) (f 0) G m) =
      ∑ k ∈ Finset.range (m + 1), iteratedDeriv k f 0 / (k.factorial : ℂ) := by
  rw [cumulantTaylorMvPoly_def, map_add, MvPolynomial.eval_C, map_sum,
    Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m)]
  simp only [Nat.factorial_zero, Nat.cast_one, div_one]
  change f 0 + ∑ k ∈ Finset.Icc 1 m, _ = iteratedDeriv 0 f 0 + ∑ k ∈ Finset.Icc 1 m, _
  rw [iteratedDeriv_zero]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' := Finset.mem_Icc.mp hk
  have hg0 : g 0 ≠ 0 := by rw [← hfg h0, Function.comp_apply]; exact Complex.exp_ne_zero _
  have hev := eval_cumulantMvPoly_inv_eq hg0 a (f_val := fun j ↦ iteratedDeriv j f 0)
    (g_val := fun j ↦ iteratedDeriv j g 0) rfl hk'.1
    (fun j hj1 hj2 ↦ hg_eval j hj1 (by omega))
    (fun j hj1 _ ↦ Complex.iteratedDeriv_eq_sum_binomial_mul_iteratedDeriv_log hU h0 hf hfg hj1)
  rw [map_mul, MvPolynomial.eval_C, hev, inv_mul_eq_div]

end Cumulant

/-! ### Section 3: Truncated Polynomial Composition -/

section TruncatedComp

/-- Multivariate polynomial representing the `k`-th Taylor coefficient of `p ∘ φ` when `φ 0 = 0`
and the coefficients `p.coeff j` (`j ≤ k`) are represented by `r j`. -/
noncomputable def compCoeffMvPoly {σ R : Type*} [CommRing R]
    (φ : Polynomial R) (r : ℕ → MvPolynomial σ R) (k : ℕ) : MvPolynomial σ R :=
  ∑ j ∈ Finset.range (k + 1), MvPolynomial.C ((φ ^ j).coeff k) * r j

/-- Definitional unfolding of `compCoeffMvPoly`. -/
theorem compCoeffMvPoly_def {σ R : Type*} [CommRing R]
    (φ : Polynomial R) (r : ℕ → MvPolynomial σ R) (k : ℕ) :
    compCoeffMvPoly φ r k =
      ∑ j ∈ Finset.range (k + 1), MvPolynomial.C ((φ ^ j).coeff k) * r j := rfl

/-- Multivariate polynomial representing `iteratedDeriv k (fun z ↦ p.eval (φ.eval z)) 0`. -/
noncomputable def compDerivMvPoly {σ R : Type*} [CommRing R]
    (φ : Polynomial R) (r : ℕ → MvPolynomial σ R) (k : ℕ) : MvPolynomial σ R :=
  MvPolynomial.C (k.factorial : R) * compCoeffMvPoly φ r k

/-- Definitional unfolding of `compDerivMvPoly`. -/
theorem compDerivMvPoly_def {σ R : Type*} [CommRing R]
    (φ : Polynomial R) (r : ℕ → MvPolynomial σ R) (k : ℕ) :
    compDerivMvPoly φ r k =
      MvPolynomial.C (k.factorial : R) * compCoeffMvPoly φ r k := rfl

@[simp]
theorem compCoeffMvPoly_zero {σ R : Type*} [CommRing R]
    (φ : Polynomial R) (r : ℕ → MvPolynomial σ R) : compCoeffMvPoly φ r 0 = r 0 := by
  simp [compCoeffMvPoly_def]

@[simp]
theorem compDerivMvPoly_zero {σ R : Type*} [CommRing R]
    (φ : Polynomial R) (r : ℕ → MvPolynomial σ R) : compDerivMvPoly φ r 0 = r 0 := by
  simp [compDerivMvPoly_def]

/-- Degree bound for `compCoeffMvPoly`: `(compCoeffMvPoly φ r k).totalDegree ≤ k`. -/
theorem totalDegree_compCoeffMvPoly_le {σ R : Type*} [CommRing R]
    (φ : Polynomial R) {r : ℕ → MvPolynomial σ R} {k : ℕ}
    (hdeg : ∀ j ≤ k, (r j).totalDegree ≤ j) :
    (compCoeffMvPoly φ r k).totalDegree ≤ k := by
  rw [compCoeffMvPoly_def]
  refine totalDegree_finsetSum_le' _ _ fun j hj ↦ ?_
  have hj_le : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (hdeg j hj_le).trans hj_le

/-- Degree bound for `compDerivMvPoly`: `(compDerivMvPoly φ r k).totalDegree ≤ k`. -/
theorem totalDegree_compDerivMvPoly_le {σ R : Type*} [CommRing R]
    (φ : Polynomial R) {r : ℕ → MvPolynomial σ R} {k : ℕ}
    (hdeg : ∀ j ≤ k, (r j).totalDegree ≤ j) :
    (compDerivMvPoly φ r k).totalDegree ≤ k := by
  rw [compDerivMvPoly_def]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact totalDegree_compCoeffMvPoly_le φ hdeg

/-- **Algebraic truncated composition identity.**
If `φ.eval 0 = 0`, then `(p.comp φ).coeff k` equals `MvPolynomial.eval a (compCoeffMvPoly φ r k)`
whenever `p.coeff j = MvPolynomial.eval a (r j)` for all `j ≤ k`. -/
theorem eval_compCoeffMvPoly_eq_coeff_comp {σ R : Type*} [CommRing R]
    {φ p : Polynomial R} (hφ : φ.eval 0 = 0) {r : ℕ → MvPolynomial σ R}
    (a : σ → R) {k : ℕ} (hp : ∀ j ≤ k, p.coeff j = MvPolynomial.eval a (r j)) :
    (p.comp φ).coeff k = MvPolynomial.eval a (compCoeffMvPoly φ r k) := by
  have hXdvd : Polynomial.X ∣ φ :=
    Polynomial.X_dvd_iff.mpr (by rw [Polynomial.coeff_zero_eq_eval_zero, hφ])
  have hpow_coeff_zero : ∀ j : ℕ, k < j → (φ ^ j).coeff k = 0 := fun j hj ↦
    Polynomial.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hXdvd j) k hj
  have hcomp_sum : p.comp φ =
      ∑ j ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff j) * φ ^ j := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    simp only [Polynomial.comp, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  rw [hcomp_sum, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul]
  let N : ℕ := max (p.natDegree + 1) (k + 1)
  have hpad1 :
      ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * (φ ^ j).coeff k =
        ∑ j ∈ Finset.range N, p.coeff j * (φ ^ j).coeff k := by
    rw [← Finset.sum_subset (Finset.range_mono (le_max_left (p.natDegree + 1) (k + 1)))]
    intro j _ hj2
    rw [Finset.mem_range, not_lt] at hj2
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj2, zero_mul]
  have hpad2 :
      ∑ j ∈ Finset.range (k + 1), p.coeff j * (φ ^ j).coeff k =
        ∑ j ∈ Finset.range N, p.coeff j * (φ ^ j).coeff k := by
    rw [← Finset.sum_subset (Finset.range_mono (le_max_right (p.natDegree + 1) (k + 1)))]
    intro j _ hj2
    rw [Finset.mem_range, not_lt] at hj2
    rw [hpow_coeff_zero j hj2, mul_zero]
  rw [hpad1, ← hpad2, compCoeffMvPoly_def, map_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [map_mul, MvPolynomial.eval_C, ← hp j hj_le, mul_comm]

/-- **Analytic truncated composition identity.**
If `φ.eval 0 = 0`, then `iteratedDeriv k (fun z ↦ p.eval (φ.eval z)) 0` equals
`MvPolynomial.eval a (compDerivMvPoly φ r k)` whenever `p.coeff j = MvPolynomial.eval a (r j)`
for all `j ≤ k`. -/
theorem eval_compDerivMvPoly_eq_iteratedDeriv {σ 𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {φ p : Polynomial 𝕜} (hφ : φ.eval 0 = 0) {r : ℕ → MvPolynomial σ 𝕜}
    (a : σ → 𝕜) {k : ℕ} (hp : ∀ j ≤ k, p.coeff j = MvPolynomial.eval a (r j)) :
    iteratedDeriv k (fun z ↦ p.eval (φ.eval z)) 0 =
      MvPolynomial.eval a (compDerivMvPoly φ r k) := by
  have hfun : (fun z ↦ p.eval (φ.eval z)) = fun z ↦ (p.comp φ).eval z := by
    ext z; exact (Polynomial.eval_comp).symm
  rw [hfun, Polynomial.iteratedDeriv_eval_zero, eval_compCoeffMvPoly_eq_coeff_comp hφ a hp,
    compDerivMvPoly_def, map_mul, MvPolynomial.eval_C]

/-- Multivariate polynomial representing the degree-`m` Taylor polynomial of `p ∘ φ` evaluated at
`1`. -/
noncomputable def compTruncTaylorMvPoly {σ R : Type*} [CommRing R]
    (φ : Polynomial R) (r : ℕ → MvPolynomial σ R) (m : ℕ) : MvPolynomial σ R :=
  ∑ k ∈ Finset.range (m + 1), compCoeffMvPoly φ r k

/-- Degree bound `(compTruncTaylorMvPoly φ r m).totalDegree ≤ m`. -/
theorem totalDegree_compTruncTaylorMvPoly_le {σ R : Type*} [CommRing R]
    (φ : Polynomial R) {r : ℕ → MvPolynomial σ R} {m : ℕ}
    (hdeg : ∀ j ≤ m, (r j).totalDegree ≤ j) :
    (compTruncTaylorMvPoly φ r m).totalDegree ≤ m := by
  rw [compTruncTaylorMvPoly]
  refine totalDegree_finsetSum_le' _ _ fun k hk ↦ ?_
  have hk_le : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  exact (totalDegree_compCoeffMvPoly_le φ fun j hj ↦ hdeg j (hj.trans hk_le)).trans hk_le

/-- Evaluation of `compTruncTaylorMvPoly` agrees with the `m`-th Taylor approximation at `1` of
`z ↦ p.eval (φ.eval z)`. -/
theorem eval_compTruncTaylorMvPoly_eq {σ 𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {φ p : Polynomial 𝕜} (hφ : φ.eval 0 = 0) {r : ℕ → MvPolynomial σ 𝕜}
    (a : σ → 𝕜) {m : ℕ} (hp : ∀ j ≤ m, p.coeff j = MvPolynomial.eval a (r j)) :
    ∑ k ∈ Finset.range (m + 1),
        iteratedDeriv k (fun z ↦ p.eval (φ.eval z)) 0 / (k.factorial : 𝕜) =
      MvPolynomial.eval a (compTruncTaylorMvPoly φ r m) := by
  rw [compTruncTaylorMvPoly, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hk_fac : (k.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [eval_compDerivMvPoly_eq_iteratedDeriv hφ a (fun j hj ↦ hp j (hj.trans hk_le)),
    compDerivMvPoly_def, map_mul, MvPolynomial.eval_C, mul_div_cancel_left₀ _ hk_fac]

end TruncatedComp

end MvPolynomial

/-! ### Section 4: The Strip-Mapping Sleeve Polynomial -/

namespace Complex

section SleevePoly

/-- Contraction parameter `α(ρ) = 1 - exp(-1 / ρ)` in Barvinok's sleeve polynomial. -/
noncomputable def sleeveAlpha (ρ : ℝ) : ℝ := 1 - Real.exp (-1 / ρ)

/-- Enlarged disk radius `β(ρ) = (1 - exp(-1 - 1 / ρ)) / α(ρ) > 1` in Barvinok's sleeve
polynomial. -/
noncomputable def sleeveBeta (ρ : ℝ) : ℝ := (1 - Real.exp (-1 - 1 / ρ)) / sleeveAlpha ρ

/-- Degree `N(ρ) = ⌊(1 + 1 / ρ) exp(1 + 1 / ρ)⌋` of Barvinok's sleeve polynomial. -/
noncomputable def sleeveDeg (ρ : ℝ) : ℕ := Nat.floor ((1 + 1 / ρ) * Real.exp (1 + 1 / ρ))

/-- Normalization sum `σ(ρ) = ∑ m ∈ Icc 1 N(ρ), α(ρ) ^ m / m`. -/
noncomputable def sleeveSigma (ρ : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 (sleeveDeg ρ), sleeveAlpha ρ ^ m / (m : ℝ)

/-- Barvinok's strip-mapping sleeve polynomial `sleevePoly ρ : Polynomial ℂ` fixing `0` and `1`. -/
noncomputable def sleevePoly (ρ : ℝ) : Polynomial ℂ :=
  Polynomial.C ((sleeveSigma ρ : ℂ)⁻¹) *
    ∑ m ∈ Finset.Icc 1 (sleeveDeg ρ),
      Polynomial.C (((sleeveAlpha ρ ^ m / (m : ℝ) : ℝ) : ℂ)) * Polynomial.X ^ m

theorem sleeveAlpha_def (ρ : ℝ) : sleeveAlpha ρ = 1 - Real.exp (-1 / ρ) := rfl

theorem sleeveBeta_def (ρ : ℝ) :
    sleeveBeta ρ = (1 - Real.exp (-1 - 1 / ρ)) / sleeveAlpha ρ := rfl

theorem sleeveDeg_def (ρ : ℝ) :
    sleeveDeg ρ = Nat.floor ((1 + 1 / ρ) * Real.exp (1 + 1 / ρ)) := rfl

theorem sleeveSigma_def (ρ : ℝ) :
    sleeveSigma ρ = ∑ m ∈ Finset.Icc 1 (sleeveDeg ρ), sleeveAlpha ρ ^ m / (m : ℝ) := rfl

theorem sleevePoly_def (ρ : ℝ) :
    sleevePoly ρ = Polynomial.C ((sleeveSigma ρ : ℂ)⁻¹) *
      ∑ m ∈ Finset.Icc 1 (sleeveDeg ρ),
        Polynomial.C (((sleeveAlpha ρ ^ m / (m : ℝ) : ℝ) : ℂ)) * Polynomial.X ^ m := rfl

theorem sleeveAlpha_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < sleeveAlpha ρ := by
  rw [sleeveAlpha_def, sub_pos, Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (by norm_num) hρ

theorem sleeveAlpha_lt_one {ρ : ℝ} (_hρ : 0 < ρ) : sleeveAlpha ρ < 1 := by
  rw [sleeveAlpha_def]; linarith [Real.exp_pos (-1 / ρ)]

theorem sleeveAlpha_mul_sleeveBeta {ρ : ℝ} (hρ : 0 < ρ) :
    sleeveAlpha ρ * sleeveBeta ρ = 1 - Real.exp (-1 - 1 / ρ) := by
  rw [sleeveBeta_def, mul_div_cancel₀ _ (sleeveAlpha_pos hρ).ne']

theorem one_lt_sleeveBeta {ρ : ℝ} (hρ : 0 < ρ) : 1 < sleeveBeta ρ := by
  rw [sleeveBeta_def, one_lt_div (sleeveAlpha_pos hρ), sleeveAlpha_def]
  have hlt : -1 - 1 / ρ < -1 / ρ := by ring_nf; linarith
  linarith [Real.exp_lt_exp.mpr hlt]

theorem sleeveAlpha_mul_sleeveBeta_lt_one {ρ : ℝ} (hρ : 0 < ρ) :
    sleeveAlpha ρ * sleeveBeta ρ < 1 := by
  rw [sleeveAlpha_mul_sleeveBeta hρ]; linarith [Real.exp_pos (-1 - 1 / ρ)]

theorem fourteen_le_sleeveDeg {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : 14 ≤ sleeveDeg ρ := by
  rw [sleeveDeg_def]
  refine Nat.le_floor ?_
  have hx_gt : 2 < 1 + 1 / ρ := by have := (one_lt_div hρ0).mpr hρ1; linarith
  have hexp2 : (7.3 : ℝ) < Real.exp 2 := by
    have he1 : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    calc
      (7.3 : ℝ) < (2.71 : ℝ) * 2.71 := by norm_num
      _ < Real.exp 1 * Real.exp 1 := by gcongr
      _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
  have hexp_x : (7.3 : ℝ) < Real.exp (1 + 1 / ρ) := hexp2.trans (Real.exp_lt_exp.mpr hx_gt)
  nlinarith

private theorem two_le_sleeveDeg {ρ : ℝ} (hρ : 0 < ρ) : 2 ≤ sleeveDeg ρ := by
  rw [sleeveDeg_def]
  refine Nat.le_floor ?_
  have hx : 1 < 1 + 1 / ρ := by have := div_pos one_pos hρ; linarith
  have hexp : (2 : ℝ) < Real.exp (1 + 1 / ρ) :=
    (lt_trans (by norm_num) Real.exp_one_gt_d9).trans (Real.exp_lt_exp.mpr hx)
  nlinarith

theorem sleeveSigma_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < sleeveSigma ρ := by
  rw [sleeveSigma_def]
  have hα := sleeveAlpha_pos hρ
  have h1_mem : 1 ∈ Finset.Icc 1 (sleeveDeg ρ) :=
    Finset.mem_Icc.mpr ⟨le_rfl, le_trans (by omega) (two_le_sleeveDeg hρ)⟩
  have hle : sleeveAlpha ρ ^ 1 / ((1 : ℕ) : ℝ) ≤
      ∑ m ∈ Finset.Icc 1 (sleeveDeg ρ), sleeveAlpha ρ ^ m / (m : ℝ) :=
    Finset.single_le_sum (fun m _ ↦ div_nonneg (pow_nonneg hα.le m) (Nat.cast_nonneg m)) h1_mem
  have hterm : 0 < sleeveAlpha ρ ^ 1 / ((1 : ℕ) : ℝ) := by simpa using hα
  linarith

theorem natDegree_sleevePoly {ρ : ℝ} (hρ : 0 < ρ) : (sleevePoly ρ).natDegree = sleeveDeg ρ := by
  rw [sleevePoly_def, Polynomial.natDegree_C_mul
    (inv_ne_zero (ofReal_ne_zero.mpr (sleeveSigma_pos hρ).ne'))]
  let P : Polynomial ℂ := ∑ m ∈ Finset.Icc 1 (sleeveDeg ρ),
    Polynomial.C (((sleeveAlpha ρ ^ m / (m : ℝ) : ℝ) : ℂ)) * Polynomial.X ^ m
  have hdeg_le : P.natDegree ≤ sleeveDeg ρ :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Finset.mem_Icc.mp hm).2
  have hN_pos : 1 ≤ sleeveDeg ρ := le_trans (by omega) (two_le_sleeveDeg hρ)
  have hN_coeff : P.coeff (sleeveDeg ρ) ≠ 0 := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (sleeveDeg ρ)]
    · split_ifs
      · rw [ofReal_ne_zero]
        exact (div_pos (pow_pos (sleeveAlpha_pos hρ) _) (Nat.cast_pos.mpr hN_pos)).ne'
      · contradiction
    · intro m _ hm; simp [hm.symm]
    · intro hmem; exact False.elim (hmem (Finset.mem_Icc.mpr ⟨hN_pos, le_rfl⟩))
  exact le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero hN_coeff)

@[simp]
theorem sleevePoly_eval_zero (ρ : ℝ) : (sleevePoly ρ).eval 0 = 0 := by
  rw [sleevePoly_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
  have hsum :
      ∑ m ∈ Finset.Icc 1 (sleeveDeg ρ),
          (Polynomial.C (((sleeveAlpha ρ ^ m / (m : ℝ) : ℝ) : ℂ)) * Polynomial.X ^ m).eval 0 =
        0 := Finset.sum_eq_zero fun m hm ↦ by simp [Nat.ne_of_gt (Finset.mem_Icc.mp hm).1]
  rw [hsum, mul_zero]

theorem sleevePoly_eval_one {ρ : ℝ} (hρ : 0 < ρ) : (sleevePoly ρ).eval 1 = 1 := by
  rw [sleevePoly_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
  have hsum :
      ∑ m ∈ Finset.Icc 1 (sleeveDeg ρ),
          (Polynomial.C (((sleeveAlpha ρ ^ m / (m : ℝ) : ℝ) : ℂ)) * Polynomial.X ^ m).eval 1 =
        (sleeveSigma ρ : ℂ) := by
    rw [sleeveSigma_def, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by simp
  rw [hsum, inv_mul_cancel₀ (ofReal_ne_zero.mpr (sleeveSigma_pos hρ).ne')]

/-- **Strip-mapping bound for the sleeve polynomial.**
For every `0 < ρ < 1` and every `z : ℂ` with `‖z‖ ≤ sleeveBeta ρ`, the image
`w = (sleevePoly ρ).eval z` lies in the strip `-ρ ≤ w.re ≤ 1 + 2 * ρ` and `|w.im| ≤ 2 * ρ`. -/
theorem sleevePoly_strip_bounds {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {z : ℂ}
    (hz : ‖z‖ ≤ sleeveBeta ρ) :
    -ρ ≤ ((sleevePoly ρ).eval z).re ∧
      ((sleevePoly ρ).eval z).re ≤ 1 + 2 * ρ ∧
      |((sleevePoly ρ).eval z).im| ≤ 2 * ρ := by
  let α : ℝ := sleeveAlpha ρ
  let N : ℕ := sleeveDeg ρ
  let σ : ℝ := sleeveSigma ρ
  let x : ℝ := 1 + 1 / ρ
  have hα0 : 0 < α := sleeveAlpha_pos hρ0
  have hN14 : 14 ≤ N := fourteen_le_sleeveDeg hρ0 hρ1
  have hσ0 : 0 < σ := sleeveSigma_pos hρ0
  have hx0 : 0 < x := by positivity
  have hw_bound : ∀ u : ℂ, ‖u‖ ≤ sleeveBeta ρ →
      ‖-(ρ : ℂ) * Complex.log (1 - (α : ℂ) * u) -
          (ρ : ℂ) * ∑ m ∈ Finset.Icc 1 N, ((α : ℂ) * u) ^ m / (m : ℂ)‖ ≤ ρ / 15 := by
    intro u hu
    let w : ℂ := (α : ℂ) * u
    have hw_le : ‖w‖ ≤ 1 - Real.exp (-x) := by
      rw [norm_mul, Complex.norm_of_nonneg hα0.le]
      calc
        α * ‖u‖ ≤ α * sleeveBeta ρ := mul_le_mul_of_nonneg_left hu hα0.le
        _ = 1 - Real.exp (-x) := by
          simpa [α, x, sub_eq_add_neg, add_comm] using sleeveAlpha_mul_sleeveBeta hρ0
    have hw_lt : ‖w‖ < 1 := hw_le.trans_lt (by linarith [Real.exp_pos (-x)])
    have hslit : 1 - w ∈ Complex.slitPlane := by
      simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one
        (by simpa [norm_neg] using hw_lt)
    have hdiff_eq :
        -(ρ : ℂ) * Complex.log (1 - w) -
            (ρ : ℂ) * ∑ m ∈ Finset.Icc 1 N, w ^ m / (m : ℂ) =
          (ρ : ℂ) * (Complex.log (1 - w)⁻¹ - ∑ m ∈ Finset.Icc 1 N, w ^ m / (m : ℂ)) := by
      rw [Complex.log_inv _ (Complex.slitPlane_arg_ne_pi hslit)]; ring
    rw [hdiff_eq, norm_mul, Complex.norm_of_nonneg hρ0.le]
    have htail := Complex.norm_log_one_sub_inv_sub_sum_Icc_le N hw_lt
    have hexp_neg_x_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
    have h1_sub_w_pos : 0 < 1 - ‖w‖ := sub_pos.mpr hw_lt
    have hinv_le : (1 - ‖w‖)⁻¹ ≤ Real.exp x := by
      rw [inv_le_iff_one_le_mul₀ h1_sub_w_pos]
      have hmul := mul_le_mul_of_nonneg_right (by linarith : Real.exp (-x) ≤ 1 - ‖w‖)
        (Real.exp_pos x).le
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_comm] at hmul
    have hpow_le : ‖w‖ ^ (N + 1) ≤ Real.exp (-x) := by
      have h1 : 1 - Real.exp (-x) ≤ Real.exp (-Real.exp (-x)) := by
        linarith [Real.add_one_le_exp (-Real.exp (-x))]
      have h2 : (1 - Real.exp (-x)) ^ (N + 1) ≤ (Real.exp (-Real.exp (-x))) ^ (N + 1) :=
        pow_le_pow_left₀ ((norm_nonneg w).trans hw_le) h1 (N + 1)
      have h3 : (Real.exp (-Real.exp (-x))) ^ (N + 1) =
          Real.exp (-(((N + 1 : ℕ) : ℝ) * Real.exp (-x))) := by
        rw [← Real.exp_natCast_mul]; congr 1; ring
      have hfloor : x * Real.exp x < ((N + 1 : ℕ) : ℝ) := by
        simpa [N, sleeveDeg_def, x] using Nat.lt_floor_add_one (x * Real.exp x)
      have hmul : x < ((N + 1 : ℕ) : ℝ) * Real.exp (-x) := by
        calc
          x = (x * Real.exp x) * Real.exp (-x) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
          _ < ((N + 1 : ℕ) : ℝ) * Real.exp (-x) := mul_lt_mul_of_pos_right hfloor hexp_neg_x_pos
      calc
        ‖w‖ ^ (N + 1) ≤ (1 - Real.exp (-x)) ^ (N + 1) := pow_le_pow_left₀ (norm_nonneg w) hw_le _
        _ ≤ Real.exp (-(((N + 1 : ℕ) : ℝ) * Real.exp (-x))) := h2.trans_eq h3
        _ ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
    have hnum : ‖w‖ ^ (N + 1) * (1 - ‖w‖)⁻¹ ≤ 1 := by
      calc
        ‖w‖ ^ (N + 1) * (1 - ‖w‖)⁻¹ ≤ Real.exp (-x) * Real.exp x :=
          mul_le_mul hpow_le hinv_le (inv_nonneg.mpr h1_sub_w_pos.le) hexp_neg_x_pos.le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hden : (15 : ℝ) ≤ (N : ℝ) + 1 := by
      have hle15 : (15 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 15 ≤ N + 1)
      push_cast at hle15; exact hle15
    have hbound15 : ‖Complex.log (1 - w)⁻¹ - ∑ m ∈ Finset.Icc 1 N, w ^ m / (m : ℂ)‖ ≤ 1 / 15 :=
      htail.trans (div_le_div₀ zero_le_one hnum (by norm_num) hden)
    calc
      ρ * ‖Complex.log (1 - w)⁻¹ - ∑ m ∈ Finset.Icc 1 N, w ^ m / (m : ℂ)‖
          ≤ ρ * (1 / 15) := mul_le_mul_of_nonneg_left hbound15 hρ0.le
      _ = ρ / 15 := by ring
  have hQ_eval : ∀ u : ℂ, (sleevePoly ρ).eval u =
      ((ρ * σ : ℝ) : ℂ)⁻¹ * ((ρ : ℂ) * ∑ m ∈ Finset.Icc 1 N, ((α : ℂ) * u) ^ m / (m : ℂ)) := by
    intro u
    rw [sleevePoly_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
    have hsum :
        ∑ m ∈ Finset.Icc 1 N,
            (Polynomial.C (((α ^ m / (m : ℝ) : ℝ) : ℂ)) * Polynomial.X ^ m).eval u =
          ∑ m ∈ Finset.Icc 1 N, ((α : ℂ) * u) ^ m / (m : ℂ) :=
      Finset.sum_congr rfl fun m _ ↦ by simp [mul_pow]; ring
    have hρc : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hρ0.ne'
    have hσc : (σ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hσ0.ne'
    rw [hsum, ofReal_mul]
    change (σ : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 N, ((α : ℂ) * u) ^ m / (m : ℂ) = _
    field_simp [hρc, hσc]
  have hσ_bound : 1 - ρ / 15 ≤ ρ * σ := by
    have hone_le : ‖(1 : ℂ)‖ ≤ sleeveBeta ρ := by rw [norm_one]; exact (one_lt_sleeveBeta hρ0).le
    have h1 := hw_bound 1 hone_le
    have hlog1 : -(ρ : ℂ) * Complex.log (1 - (α : ℂ) * 1) = 1 := by
      have harg : (1 : ℂ) - (α : ℂ) * 1 = ((Real.exp (-1 / ρ) : ℝ) : ℂ) := by
        simp [α, sleeveAlpha_def]
      rw [harg, ← Complex.ofReal_log (Real.exp_pos (-1 / ρ)).le, Real.log_exp]
      push_cast; field_simp [hρ0.ne']
    have hsum1 :
        (ρ : ℂ) * ∑ m ∈ Finset.Icc 1 N, ((α : ℂ) * 1) ^ m / (m : ℂ) = ((ρ * σ : ℝ) : ℂ) := by
      rw [ofReal_mul]; congr 1
      rw [show σ = ∑ m ∈ Finset.Icc 1 N, α ^ m / (m : ℝ) from rfl, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by simp
    rw [hlog1, hsum1] at h1
    have hre : |(1 : ℝ) - ρ * σ| ≤ ρ / 15 := by
      simpa using (Complex.abs_re_le_norm (1 - ((ρ * σ : ℝ) : ℂ))).trans h1
    linarith [(abs_le.mp hre).2]
  have hσ_pos : 0 < ρ * σ := by linarith
  have hc_le_15_14 : (ρ * σ)⁻¹ ≤ 15 / 14 := (inv_le_iff_one_le_mul₀ hσ_pos).mpr (by linarith)
  have hc_le_inv : (ρ * σ)⁻¹ ≤ (1 - ρ / 15)⁻¹ := inv_anti₀ (by linarith) hσ_bound
  let w : ℂ := (α : ℂ) * z
  have hw_le : ‖w‖ ≤ 1 - Real.exp (-x) := by
    rw [norm_mul, Complex.norm_of_nonneg hα0.le]
    calc
      α * ‖z‖ ≤ α * sleeveBeta ρ := mul_le_mul_of_nonneg_left hz hα0.le
      _ = 1 - Real.exp (-x) := by
        simpa [α, x, sub_eq_add_neg, add_comm] using sleeveAlpha_mul_sleeveBeta hρ0
  have hw_lt : ‖w‖ < 1 := hw_le.trans_lt (by linarith [Real.exp_pos (-x)])
  have h1w_pos : 0 < ‖1 - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hw_lt; exact lt_irrefl _ hw_lt)
  have h1w_ge : Real.exp (-x) ≤ ‖1 - w‖ := by
    have := norm_sub_norm_le (1 : ℂ) w; rw [norm_one] at this; linarith
  have h1w_lt2 : ‖1 - w‖ < 2 := by
    calc
      ‖1 - w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_sub_le _ _
      _ < 1 + 1 := by rw [norm_one]; linarith
      _ = 2 := by norm_num
  have h1w_re_pos : 0 < (1 - w).re := by
    have := Complex.re_le_norm w; rw [Complex.sub_re, Complex.one_re]; linarith
  let Fw : ℂ := -(ρ : ℂ) * Complex.log (1 - w)
  let Rw : ℂ := (ρ : ℂ) * ∑ m ∈ Finset.Icc 1 N, w ^ m / (m : ℂ)
  have hFR : ‖Fw - Rw‖ ≤ ρ / 15 := hw_bound z hz
  have hFw_re_gt : -0.7 * ρ < Fw.re := by
    have hlog_lt : Real.log ‖1 - w‖ < 0.7 :=
      (Real.log_lt_log h1w_pos h1w_lt2).trans (Real.log_two_lt_d9.trans (by norm_num))
    rw [show Fw.re = -ρ * Real.log ‖1 - w‖ by simp [Fw, Complex.log_re]]
    nlinarith
  have hFw_re_le : Fw.re ≤ 1 + ρ := by
    have hlog_ge : -x ≤ Real.log ‖1 - w‖ := by
      rw [← Real.log_exp (-x)]; exact Real.log_le_log (Real.exp_pos (-x)) h1w_ge
    rw [show Fw.re = -ρ * Real.log ‖1 - w‖ by simp [Fw, Complex.log_re]]
    have hle : -ρ * Real.log ‖1 - w‖ ≤ ρ * x := by nlinarith
    calc
      -ρ * Real.log ‖1 - w‖ ≤ ρ * x := hle
      _ = 1 + ρ := by simp only [x]; field_simp [hρ0.ne']; ring
  have hFw_im : |Fw.im| ≤ 1.575 * ρ := by
    have harg : |(1 - w).arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1w_re_pos)
    have harg_le : |(1 - w).arg| ≤ 1.575 := by linarith [Real.pi_lt_d2]
    rw [show Fw.im = -ρ * (1 - w).arg by simp [Fw, Complex.log_im], abs_mul, abs_neg,
      abs_of_pos hρ0]
    nlinarith
  have hRw_re_ge : -0.77 * ρ ≤ Rw.re := by
    have hre : |Fw.re - Rw.re| ≤ ρ / 15 := (Complex.abs_re_le_norm (Fw - Rw)).trans hFR
    linarith [(abs_le.mp hre).2]
  have hRw_re_le : Rw.re ≤ 1 + (16 / 15) * ρ := by
    have hre : |Fw.re - Rw.re| ≤ ρ / 15 := (Complex.abs_re_le_norm (Fw - Rw)).trans hFR
    linarith [(abs_le.mp hre).1]
  have hRw_im : |Rw.im| ≤ 1.65 * ρ := by
    have him : |Fw.im - Rw.im| ≤ ρ / 15 := (Complex.abs_im_le_norm (Fw - Rw)).trans hFR
    have htri : |Rw.im| ≤ |Fw.im| + |Fw.im - Rw.im| := by
      calc |Rw.im| = |Fw.im - (Fw.im - Rw.im)| := by ring_nf
      _ ≤ |Fw.im| + |Fw.im - Rw.im| := abs_sub _ _
    linarith
  have hpoly_re : ((sleevePoly ρ).eval z).re = (ρ * σ)⁻¹ * Rw.re := by
    rw [hQ_eval z]
    change ((((ρ * σ : ℝ) : ℂ)⁻¹ * Rw)).re = (ρ * σ)⁻¹ * Rw.re
    rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
  have hpoly_im : ((sleevePoly ρ).eval z).im = (ρ * σ)⁻¹ * Rw.im := by
    rw [hQ_eval z]
    change ((((ρ * σ : ℝ) : ℂ)⁻¹ * Rw)).im = (ρ * σ)⁻¹ * Rw.im
    rw [← Complex.ofReal_inv, Complex.im_ofReal_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [hpoly_re]
    have h1 : (15 / 14 : ℝ) * (-0.77 * ρ) ≤ (ρ * σ)⁻¹ * (-0.77 * ρ) :=
      mul_le_mul_of_nonpos_right hc_le_15_14 (by linarith)
    have h2 : (ρ * σ)⁻¹ * (-0.77 * ρ) ≤ (ρ * σ)⁻¹ * Rw.re :=
      mul_le_mul_of_nonneg_left hRw_re_ge (inv_nonneg.mpr hσ_pos.le)
    linarith
  · rw [hpoly_re]
    rcases le_total 0 Rw.re with hRw_nn | hRw_neg
    · have hprod : (ρ * σ)⁻¹ * Rw.re ≤ (1 - ρ / 15)⁻¹ * (1 + (16 / 15) * ρ) :=
        mul_le_mul hc_le_inv hRw_re_le hRw_nn (inv_nonneg.mpr (by linarith))
      have hquad : 1 + (16 / 15) * ρ ≤ (1 - ρ / 15) * (1 + 2 * ρ) := by nlinarith
      exact hprod.trans ((inv_mul_le_iff₀ (by linarith)).mpr hquad)
    · have hle0 : (ρ * σ)⁻¹ * Rw.re ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hσ_pos.le) hRw_neg
      linarith
  · rw [hpoly_im, abs_mul, abs_of_pos (inv_pos.mpr hσ_pos)]
    calc
      (ρ * σ)⁻¹ * |Rw.im| ≤ (15 / 14 : ℝ) * (1.65 * ρ) :=
        mul_le_mul hc_le_15_14 hRw_im (abs_nonneg _) (by positivity)
      _ ≤ 2 * ρ := by linarith

end SleevePoly

end Complex

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

namespace Polynomial

/-- Non-vacuity witness for `Polynomial.norm_sub_taylor_log_le` at degree `2`:
for `g = 1 - (1 / 4) X ^ 2` and `β = 3 / 2`, `f(z) = log (1 - z ^ 2 / 4)` satisfies the
truncated Taylor approximation bound of order `m = 2`. -/
theorem norm_sub_taylor_log_le_quadratic_witness :
    let g : Polynomial ℂ := 1 - Polynomial.C (1 / 4 : ℂ) * Polynomial.X ^ 2
    let f : ℂ → ℂ := fun z ↦ Complex.log (1 - z ^ 2 / 4)
    ‖f 1 - ∑ k ∈ Finset.range 3, iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ≤
      (g.natDegree : ℝ) / (((3 : ℕ) : ℝ) * (3 / 2 : ℝ) ^ 2 * ((3 / 2 : ℝ) - 1)) := by
  intro g f
  have hnorm4 : ∀ w : ℂ, ‖w ^ 2 / 4‖ = ‖w‖ ^ 2 / 4 := fun w ↦ by
    rw [norm_div, norm_pow, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
  have hg₀ : ∀ z : ℂ, ‖z‖ ≤ (3 / 2 : ℝ) → g.eval z ≠ 0 := by
    intro z hz hgz
    have hnorm : ‖z ^ 2 / 4‖ < 1 := by
      rw [hnorm4]; have : ‖z‖ ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz 2
      linarith
    have hev : g.eval z = 1 - z ^ 2 / 4 := by simp [g]; ring
    rw [hev, sub_eq_zero] at hgz; rw [← hgz, norm_one] at hnorm; exact lt_irrefl _ hnorm
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 (3 / 2 : ℝ)) := by
    intro z hz
    have hz_lt : ‖z‖ < (3 / 2 : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hnorm : ‖-(z ^ 2 / 4)‖ < 1 := by
      rw [norm_neg, hnorm4]; nlinarith [norm_nonneg z]
    have hslit : 1 - z ^ 2 / 4 ∈ Complex.slitPlane := by
      simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one hnorm
    have hpoly : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - w ^ 2 / 4) z :=
      (differentiableAt_const 1).fun_sub ((differentiableAt_id.fun_pow 2).div_const 4)
    exact (hpoly.clog hslit).differentiableWithinAt
  have hfg : Set.EqOn (Complex.exp ∘ f) g.eval (Metric.closedBall 0 1) := by
    intro z hz
    have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hne : 1 - z ^ 2 / 4 ≠ 0 := by
      intro h
      have hn : ‖z ^ 2 / 4‖ ≤ 1 / 4 := by
        rw [hnorm4]; have : ‖z‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz1 2; linarith
      rw [(sub_eq_zero.mp h).symm, norm_one] at hn; norm_num at hn
    simp only [Function.comp_apply, f, Complex.exp_log hne, g, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]; ring
  exact norm_sub_taylor_log_le g (by norm_num) hg₀ (by norm_num) hf_diff hfg 2

end Polynomial

namespace Real

/-- **Sharpness of the `1 +` offset and `d ≥ 2 ∨ ε ≤ 1 / 2` hypothesis at `d = 1`.**
At `d = 1` and `β = 3 / 2`, no constant `γ > 0` satisfies the pure bound
`m ≤ γ * (Real.log 1 - Real.log ε)` uniformly as `ε → 1⁻`. -/
theorem not_exists_gamma_log_sub_log_at_one :
    ¬ ∃ γ > 0, ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∃ m : ℕ, (m : ℝ) ≤ γ * (Real.log 1 - Real.log ε) ∧
        (1 : ℝ) / (((m + 1 : ℕ) : ℝ) * (3 / 2 : ℝ) ^ m * ((3 / 2 : ℝ) - 1)) ≤ ε := by
  rintro ⟨γ, hγ, h⟩
  let ε : ℝ := max (3 / 4 : ℝ) ((1 + Real.exp (-(1 / (2 * γ)))) / 2)
  have hε_pos : 0 < ε := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hexp_lt : Real.exp (-(1 / (2 * γ))) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hε_lt : ε < 1 := max_lt (by norm_num) (by linarith)
  obtain ⟨m, hm_le, hm_err⟩ := h hε_pos hε_lt
  have hexp_lt_ε : Real.exp (-(1 / (2 * γ))) < ε :=
    (by linarith : Real.exp (-(1 / (2 * γ))) < (1 + Real.exp (-(1 / (2 * γ)))) / 2).trans_le
      (le_max_right _ _)
  have hlog_gt : -(1 / (2 * γ)) < Real.log ε := by
    rw [← Real.log_exp (-(1 / (2 * γ)))]; exact Real.log_lt_log (Real.exp_pos _) hexp_lt_ε
  have hm_lt1 : (m : ℝ) < 1 := by
    rw [Real.log_one, zero_sub] at hm_le
    calc
      (m : ℝ) ≤ γ * (-Real.log ε) := hm_le
      _ < γ * (1 / (2 * γ)) := by nlinarith
      _ = 1 / 2 := by field_simp [hγ.ne']
      _ < 1 := by norm_num
  have hm0 : m = 0 := by
    by_contra hm_ne
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm_ne
    linarith
  rw [hm0] at hm_err; norm_num at hm_err; linarith

end Real

namespace Complex

/-- Sharpness witness for `1 < β`: on `Metric.closedBall 0 1`, `g = 1 - X` vanishes at `1`, so no
continuous branch of `log ∘ g` exists on `Metric.closedBall 0 1`. -/
theorem not_exists_continuousOn_exp_comp_one_sub_X :
    ¬ ∃ f : ℂ → ℂ, ContinuousOn f (Metric.closedBall 0 1) ∧
      Set.EqOn (Complex.exp ∘ f)
        (fun z ↦ (1 - Polynomial.X : Polynomial ℂ).eval z) (Metric.closedBall 0 1) := by
  rintro ⟨f, -, hfg⟩
  have h1mem : (1 : ℂ) ∈ Metric.closedBall 0 1 := by simp [Metric.mem_closedBall, dist_zero_right]
  have h1 := hfg h1mem
  simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
    sub_self] at h1
  exact Complex.exp_ne_zero (f 1) h1

end Complex

namespace MvPolynomial

/-- Explicit order-`2` cumulant witness: `cumulantMvPoly 1 G 2 = G 2 - G 1 * G 1`, preserving
`totalDegree ≤ 2` and evaluating to `b - a ^ 2` at `(a, b)`. -/
theorem cumulantMvPoly_two_witness (a b : ℂ) :
    let G : ℕ → MvPolynomial (Fin 2) ℂ := fun k ↦
      if k = 1 then MvPolynomial.X 0 else if k = 2 then MvPolynomial.X 1 else 0
    (cumulantMvPoly (1 : ℂ) G 2).totalDegree ≤ 2 ∧
      MvPolynomial.eval ![a, b] (cumulantMvPoly (1 : ℂ) G 2) = b - a ^ 2 := by
  intro G
  have hdeg : ∀ j, 1 ≤ j → j ≤ 2 → (G j).totalDegree ≤ j := by
    intro j hj1 hj2
    have hj12 : j = 1 ∨ j = 2 := by omega
    rcases hj12 with rfl | rfl <;> simp [G, MvPolynomial.totalDegree_X]
  refine ⟨totalDegree_cumulantMvPoly_le 1 hdeg, ?_⟩
  rw [cumulantMvPoly_succ, Finset.Icc_self, Finset.sum_singleton, cumulantMvPoly_succ]
  simp [G, sq]

/-- Explicit truncated composition witness for `φ = X + X ^ 2`, `p = a X + (b / 2) X ^ 2`, and
`k = 2`: `compDerivMvPoly φ r 2` has `totalDegree ≤ 2` and evaluates to
`iteratedDeriv 2 (fun z ↦ p.eval (φ.eval z)) 0 = 2 * a + b`. -/
theorem compDerivMvPoly_two_witness (a b : ℂ) :
    let φ : Polynomial ℂ := Polynomial.X + Polynomial.X ^ 2
    let p : Polynomial ℂ :=
      Polynomial.C a * Polynomial.X + Polynomial.C (b / 2) * Polynomial.X ^ 2
    let r : ℕ → MvPolynomial (Fin 2) ℂ := fun j ↦
      if j = 1 then MvPolynomial.X 0 else
      if j = 2 then MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.X 1 else 0
    (compDerivMvPoly φ r 2).totalDegree ≤ 2 ∧
      iteratedDeriv 2 (fun z ↦ p.eval (φ.eval z)) 0 =
        MvPolynomial.eval ![a, b] (compDerivMvPoly φ r 2) ∧
      MvPolynomial.eval ![a, b] (compDerivMvPoly φ r 2) = 2 * a + b := by
  intro φ p r
  have hdeg : ∀ j ≤ 2, (r j).totalDegree ≤ j := by
    intro j hj
    interval_cases j
    · simp [r]
    · simp [r, MvPolynomial.totalDegree_X]
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])
  have hp : ∀ j ≤ 2, p.coeff j = MvPolynomial.eval ![a, b] (r j) := by
    intro j hj
    interval_cases j
    · simp [p, r]
    · simp [p, r]
    · simp [p, r]; ring
  have hφ0 : φ.eval 0 = 0 := by simp [φ]
  have hev := eval_compDerivMvPoly_eq_iteratedDeriv hφ0 ![a, b] hp
  refine ⟨totalDegree_compDerivMvPoly_le φ hdeg, hev, ?_⟩
  rw [← hev]
  have hcomp : p.comp φ =
      Polynomial.C a * (Polynomial.X + Polynomial.X ^ 2) +
        Polynomial.C (b / 2) * (Polynomial.X + Polynomial.X ^ 2) ^ 2 := by
    simp [p, φ, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
      Polynomial.pow_comp]
  have hfun : (fun z ↦ p.eval (φ.eval z)) = fun z ↦ (p.comp φ).eval z := by
    ext z; exact (Polynomial.eval_comp).symm
  rw [hfun, Polynomial.iteratedDeriv_eval_zero, hcomp]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, pow_two, Polynomial.coeff_X,
    Polynomial.coeff_mul_X]
  ring_nf; simp

end MvPolynomial

namespace Complex

/-- Concrete sleeve polynomial witness at `ρ = 1 / 2`: degree at least `14`, fixed endpoints `0`
and `1`, and strip inclusion at `z = -1` (since `1 < sleeveBeta (1 / 2)`). -/
theorem sleevePoly_half_witness :
    14 ≤ sleeveDeg (1 / 2) ∧
      (sleevePoly (1 / 2)).natDegree = sleeveDeg (1 / 2) ∧
      (sleevePoly (1 / 2)).eval 0 = 0 ∧
      (sleevePoly (1 / 2)).eval 1 = 1 ∧
      (-(1 / 2 : ℝ) ≤ ((sleevePoly (1 / 2)).eval (-1)).re ∧
        ((sleevePoly (1 / 2)).eval (-1)).re ≤ 2 ∧
        |((sleevePoly (1 / 2)).eval (-1)).im| ≤ 1) := by
  have h0 : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hle : ‖(-1 : ℂ)‖ ≤ sleeveBeta (1 / 2) := by
    rw [norm_neg, norm_one]; exact (one_lt_sleeveBeta h0).le
  rcases sleevePoly_strip_bounds h0 h1 hle with ⟨hre1, hre2, him⟩
  exact ⟨fourteen_le_sleeveDeg h0 h1, natDegree_sleevePoly h0, sleevePoly_eval_zero _,
    sleevePoly_eval_one h0, hre1, by linarith, by linarith⟩

end Complex

end Witnesses
