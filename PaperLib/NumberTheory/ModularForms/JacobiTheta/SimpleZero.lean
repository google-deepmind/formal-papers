module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
public import TauCeti.Analysis.SpecialFunctions.QPochhammer

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Pair

/-!
# Zero Locus and Simple Zeros of the Two-Variable Jacobi Theta Function

This module determines the exact zero locus of Mathlib's two-variable Jacobi theta function
$\theta(z, \tau) = \sum_{n \in \mathbb{Z}} \exp(2 \pi i n z + \pi i n^2 \tau)$ for
$\mathrm{Im}\,\tau > 0$ and proves that all of its zeros are simple.

First, integrating $\theta(x, \tau)$ over $[0, 1]$ via termwise integration yields
$\int_0^1 \theta(x, \tau)\,\mathrm{d}x = 1$, showing that $z \mapsto \theta(z, \tau)$ is not
identically zero. Next, comparing the shifted theta function
$z \mapsto \theta(z - (1 + \tau)/2, \tau)$ with the theta product
$z \mapsto \theta_q(e^{2\pi i z})$ ($q = e^{2\pi i \tau}$, `TauCeti.qTheta`) via
quasi-periodicity, removable singularities at the lattice $\mathbb{Z}\tau + \mathbb{Z}$, and
Liouville's theorem proves that the two functions differ by a nonzero constant depending only on
$\tau$. Because $\theta_q(e^{2\pi i z})$ vanishes precisely on $\mathbb{Z}\tau + \mathbb{Z}$ and
has a nonzero derivative at $z = 0$, the exact zero locus and simple-zero derivative nonvanishing
of $\theta(z, \tau)$, together with nonvanishing of $\theta(0, \tau)$, follow immediately.

## Main declarations

- `integral_jacobiTheta₂_unit`, `exists_jacobiTheta₂_ne_zero`: unit-interval integral
  $\int_0^1 \theta(x, \tau)\,\mathrm{d}x = 1$ and nonvanishing of $z \mapsto \theta(z, \tau)$ for
  $\mathrm{Im}\,\tau > 0$.
- `exists_jacobiTheta₂_eq_mul_qTheta`: proportionality of $z \mapsto \theta(z - (1 + \tau)/2, \tau)$
  to `TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp (2 * π * I * z))` by a nonzero constant.
- `jacobiTheta₂_eq_zero_iff`, `jacobiTheta₂_neg_one_add_div_two_eq_zero`,
  `jacobiTheta₂_zero_ne_zero`: exact zero locus
  $\theta(z, \tau) = 0 \iff z + (1 + \tau)/2 \in \mathbb{Z}\tau + \mathbb{Z}$, vanishing at
  $z = -(1 + \tau)/2$, and nonvanishing of $\theta(0, \tau)$ on the upper half-plane.
- `jacobiTheta₂'_neg_one_add_div_two_ne_zero`, `jacobiTheta₂'_one_add_div_two_ne_zero`,
  `deriv_jacobiTheta₂_periodPair_zero_ne_zero`: simple-zero derivative nonvanishing at
  $\mp(1 + \tau)/2$ and for the period-pair normalized shifted theta function at $z = 0$.
- `jacobiTheta₂_neg_one_add_I_div_two_eq_zero`, `jacobiTheta₂'_neg_one_add_I_div_two_ne_zero`,
  `jacobiTheta_I_ne_zero`: concrete vanishing and nonvanishing witnesses at $\tau = i$.

## References

* Minoru Wakimoto, *Mock theta functions and indefinite modular forms II*, arXiv:2210.02280
  (2022) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real

/-! ### Unit-Interval Integral and Nonvanishing -/

private lemma integral_jacobiTheta₂_term_zero (τ : ℂ) :
    ∫ x in (0 : ℝ)..1, jacobiTheta₂_term 0 (x : ℂ) τ = 1 := by
  simp [jacobiTheta₂_term]

private lemma integral_jacobiTheta₂_term_of_ne_zero {n : ℤ} (hn : n ≠ 0) (τ : ℂ) :
    ∫ x in (0 : ℝ)..1, jacobiTheta₂_term n (x : ℂ) τ = 0 := by
  set a : ℂ := 2 * π * I * (n : ℂ)
  have ha : a ≠ 0 := by
    simp [a, Real.pi_ne_zero, I_ne_zero, hn]
  let F : ℝ → ℂ := fun x ↦ cexp (a * (x : ℂ) + π * I * (n : ℂ) ^ 2 * τ) / a
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (jacobiTheta₂_term n (x : ℂ) τ) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ ↦ a * (y : ℂ) + π * I * (n : ℂ) ^ 2 * τ) a x := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
        (Complex.ofRealCLM.hasDerivAt.const_mul a).add_const (π * I * (n : ℂ) ^ 2 * τ)
    have h2 : HasDerivAt F (cexp (a * (x : ℂ) + π * I * (n : ℂ) ^ 2 * τ) * a / a) x :=
      h1.cexp.div_const a
    simpa only [jacobiTheta₂_term, a, mul_div_cancel_right₀ _ ha] using h2
  have hint : IntervalIntegrable (fun x : ℝ ↦ jacobiTheta₂_term n (x : ℂ) τ) volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    unfold jacobiTheta₂_term
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h1 : cexp (a * (1 : ℂ) + π * I * (n : ℂ) ^ 2 * τ) =
      cexp (π * I * (n : ℂ) ^ 2 * τ) := by
    rw [mul_one, Complex.exp_add, show a = (n : ℂ) * (2 * π * I) by simp [a]; ring,
      Complex.exp_int_mul_two_pi_mul_I, one_mul]
  simp only [F, Complex.ofReal_one, Complex.ofReal_zero, mul_zero, zero_add, h1, sub_self]

/-- The integral of $\theta(x, \tau)$ over the unit interval $[0, 1]$ equals $1$ for every
$\tau \in \mathbb{C}$ with $\mathrm{Im}\,\tau > 0$. -/
theorem integral_jacobiTheta₂_unit {τ : ℂ} (hτ : 0 < τ.im) :
    ∫ x in (0 : ℝ)..1, jacobiTheta₂ (x : ℂ) τ = 1 := by
  have hvol : ∫ x in Ioc (0 : ℝ) 1, jacobiTheta₂ (x : ℂ) τ =
      ∑' n : ℤ, ∫ x in Ioc (0 : ℝ) 1, jacobiTheta₂_term n (x : ℂ) τ := by
    have h_int : ∀ n : ℤ,
        Integrable (fun x : ℝ ↦ jacobiTheta₂_term n (x : ℂ) τ)
          (volume.restrict (Ioc (0 : ℝ) 1)) := by
      intro n
      have hcont : Continuous (fun x : ℝ ↦ jacobiTheta₂_term n (x : ℂ) τ) := by
        unfold jacobiTheta₂_term
        fun_prop
      exact hcont.integrableOn_Ioc
    have h_sum : Summable fun n : ℤ ↦
        ∫ x in Ioc (0 : ℝ) 1, ‖jacobiTheta₂_term n (x : ℂ) τ‖ := by
      have hconst : ∀ n : ℤ,
          ∫ x in Ioc (0 : ℝ) 1, ‖jacobiTheta₂_term n (x : ℂ) τ‖ =
            Real.exp (-π * (n : ℝ) ^ 2 * τ.im) := by
        intro n
        have hnorm : ∀ x : ℝ,
            ‖jacobiTheta₂_term n (x : ℂ) τ‖ = Real.exp (-π * (n : ℝ) ^ 2 * τ.im) := by
          intro x
          rw [norm_jacobiTheta₂_term]
          simp
        simp_rw [hnorm]
        simp
      simp_rw [hconst]
      have h0 := (summable_jacobiTheta₂_term_iff 0 τ).mpr hτ
      refine h0.norm.congr fun n ↦ ?_
      rw [norm_jacobiTheta₂_term]
      simp
    exact (integral_tsum_of_summable_integral_norm h_int h_sum).symm
  rw [intervalIntegral.integral_of_le zero_le_one, hvol]
  rw [tsum_eq_single (0 : ℤ)]
  · rw [← intervalIntegral.integral_of_le zero_le_one]
    exact integral_jacobiTheta₂_term_zero τ
  · intro n hn
    rw [← intervalIntegral.integral_of_le zero_le_one]
    exact integral_jacobiTheta₂_term_of_ne_zero hn τ

/-- For every $\tau \in \mathbb{C}$ with $\mathrm{Im}\,\tau > 0$, the function
$z \mapsto \theta(z, \tau)$ is not identically zero. -/
theorem exists_jacobiTheta₂_ne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    ∃ z : ℂ, jacobiTheta₂ z τ ≠ 0 := by
  by_contra h
  push Not at h
  have hint := integral_jacobiTheta₂_unit hτ
  simp only [h, intervalIntegral.integral_zero] at hint
  exact zero_ne_one hint

/-! ### Proportionality to `TauCeti.qTheta` -/

private noncomputable def shiftedTheta (τ z : ℂ) : ℂ :=
  jacobiTheta₂ (z - (1 + τ) / 2) τ

private noncomputable def qThetaExp (τ z : ℂ) : ℂ :=
  TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp (2 * π * I * z))

private lemma norm_exp_two_pi_I_mul_lt_one {τ : ℂ} (hτ : 0 < τ.im) :
    ‖cexp (2 * π * I * τ)‖ < 1 :=
  UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩

private lemma differentiable_shiftedTheta {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (shiftedTheta τ) := fun z ↦
  (differentiableAt_jacobiTheta₂_fst (z - (1 + τ) / 2) hτ).comp z
    ((differentiableAt_id).sub (differentiableAt_const _))

private lemma differentiable_qThetaExp {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (qThetaExp τ) :=
  TauCeti.differentiable_qTheta_exp (norm_exp_two_pi_I_mul_lt_one hτ)

private lemma shiftedTheta_add_one (τ z : ℂ) :
    shiftedTheta τ (z + 1) = shiftedTheta τ z := by
  simp only [shiftedTheta, add_sub_right_comm, jacobiTheta₂_add_left]

private lemma shiftedTheta_add_tau (τ z : ℂ) :
    shiftedTheta τ (z + τ) = -cexp (-2 * π * I * z) * shiftedTheta τ z := by
  rw [shiftedTheta, shiftedTheta, add_sub_right_comm, jacobiTheta₂_add_left']
  congr 1
  symm
  rw [← neg_one_mul, ← Complex.exp_pi_mul_I, ← Complex.exp_add]
  congr 1
  ring

private lemma shiftedTheta_zero (τ : ℂ) : shiftedTheta τ 0 = 0 := by
  have h1 : shiftedTheta τ (0 + τ) = -shiftedTheta τ 0 := by
    simpa using shiftedTheta_add_tau τ 0
  have h2 : shiftedTheta τ (0 + τ) = shiftedTheta τ 0 := by
    simp only [shiftedTheta, zero_add, zero_sub]
    have heq : τ - (1 + τ) / 2 = -(-(1 + τ) / 2) - 1 := by ring
    rw [heq, ← jacobiTheta₂_add_left (-(-(1 + τ) / 2) - 1) τ, sub_add_cancel,
      jacobiTheta₂_neg_left, neg_div]
  have h3 : shiftedTheta τ 0 + shiftedTheta τ 0 = 0 := by
    linear_combination h2.symm.trans h1
  have h4 : (2 : ℂ) * shiftedTheta τ 0 = 0 := by linear_combination h3
  exact (mul_eq_zero.mp h4).resolve_left two_ne_zero

private lemma qThetaExp_zero (τ : ℂ) : qThetaExp τ 0 = 0 := by
  simp [qThetaExp]

private lemma qThetaExp_add_one (τ z : ℂ) :
    qThetaExp τ (z + 1) = qThetaExp τ z := by
  simp only [qThetaExp, mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma qThetaExp_add_tau {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    qThetaExp τ (z + τ) = -cexp (-2 * π * I * z) * qThetaExp τ z := by
  have h := TauCeti.qTheta_mul_left (norm_exp_two_pi_I_mul_lt_one hτ) (Complex.exp_ne_zero _)
    (Complex.exp_ne_zero (2 * π * I * z))
  rw [← Complex.exp_add, ← mul_add, add_comm τ z, ← Complex.exp_neg] at h
  simpa only [qThetaExp, neg_mul] using h

private lemma qThetaExp_ne_zero_of_notMem_lattice {τ : ℂ} (hτ : 0 < τ.im) {z : ℂ}
    (hz : z ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) : qThetaExp τ z ≠ 0 := by
  refine TauCeti.qTheta_ne_zero (norm_exp_two_pi_I_mul_lt_one hτ) fun k hk ↦ hz ?_
  rw [← exp_intCast_mul, ← mul_assoc, mul_comm (k : ℂ), mul_assoc] at hk
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hk
  refine PeriodPair.mem_lattice.mpr ⟨k, n, ?_⟩
  have h2 : (2 : ℂ) * π * I ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  apply mul_left_cancel₀ h2
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one]
  linear_combination -hn

private lemma qThetaExp_eq_zero_of_mem_lattice {τ : ℂ} (hτ : 0 < τ.im) {z : ℂ}
    (hz : z ∈ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) : qThetaExp τ z = 0 := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one]
  have hstep : ∀ k : ℤ, qThetaExp τ ((k : ℂ) * τ) = 0 := by
    intro k
    induction k using Int.induction_on with
    | zero => simpa using qThetaExp_zero τ
    | succ a ih =>
      have hadd : ((((a : ℤ) + 1 : ℤ) : ℂ) * τ) = ((a : ℤ) : ℂ) * τ + τ := by push_cast; ring
      rw [hadd, qThetaExp_add_tau hτ, ih, mul_zero]
    | pred a ih =>
      have h' := qThetaExp_add_tau hτ (((-(a : ℤ) - 1 : ℤ) : ℂ) * τ)
      have hadd : ((-(a : ℤ) - 1 : ℤ) : ℂ) * τ + τ = ((-(a : ℤ) : ℤ) : ℂ) * τ := by
        push_cast; ring
      rw [hadd, ih] at h'
      exact (mul_eq_zero.mp h'.symm).resolve_left (neg_ne_zero.mpr (Complex.exp_ne_zero _))
  have hper1 : Function.Periodic (qThetaExp τ) 1 := qThetaExp_add_one τ
  have hn := hper1.int_mul n ((m : ℂ) * τ)
  simp only [mul_one] at hn
  rw [hn]
  exact hstep m

/-- For every $\tau \in \mathbb{C}$ with $\mathrm{Im}\,\tau > 0$, the shifted two-variable Jacobi
theta function $z \mapsto \theta(z - (1 + \tau)/2, \tau)$ is a nonzero constant multiple of
`TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp (2 * π * I * z))`. -/
theorem exists_jacobiTheta₂_eq_mul_qTheta {τ : ℂ} (hτ : 0 < τ.im) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ,
      jacobiTheta₂ (z - (1 + τ) / 2) τ =
        c * TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp (2 * π * I * z)) := by
  classical
  obtain ⟨L, hL⟩ : ∃ L, L = UpperHalfPlane.periodPair ⟨τ, hτ⟩ := ⟨_, rfl⟩
  have hω₁ : L.ω₁ = τ := by rw [hL, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.coe_mk]
  have hω₂ : L.ω₂ = 1 := by rw [hL, UpperHalfPlane.periodPair_ω₂]
  have hne {y : ℂ} (hy : y ∉ L.lattice) : qThetaExp τ y ≠ 0 :=
    qThetaExp_ne_zero_of_notMem_lattice hτ (hL ▸ hy)
  set b : ℂ := -(2 * π * I) * (∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1))) ^ 2
  have hb : b ≠ 0 := mul_ne_zero (by simp [Real.pi_ne_zero, I_ne_zero])
    (pow_ne_zero _ (TauCeti.tprod_one_sub_pow_ne_zero (norm_exp_two_pi_I_mul_lt_one hτ)))
  have hA : Differentiable ℂ (shiftedTheta τ) := differentiable_shiftedTheta hτ
  have hB : Differentiable ℂ (qThetaExp τ) := differentiable_qThetaExp hτ
  have hdB : HasDerivAt (qThetaExp τ) b 0 :=
    TauCeti.hasDerivAt_qTheta_exp_zero (norm_exp_two_pi_I_mul_lt_one hτ)
  set c : ℂ := deriv (shiftedTheta τ) 0 / b
  have hdA : HasDerivAt (shiftedTheta τ) (c * b) 0 := by
    rw [div_mul_cancel₀ _ hb]
    exact (hA 0).hasDerivAt
  let H : ℂ → ℂ := fun z ↦ if z ∈ L.lattice then c else shiftedTheta τ z / qThetaExp τ z
  have hper (w : ℂ) (hw : w ∈ L.lattice) (hmul : ∀ z, ∃ m ≠ 0,
      shiftedTheta τ (z + w) = m * shiftedTheta τ z ∧ qThetaExp τ (z + w) = m * qThetaExp τ z) :
      Function.Periodic H w := fun z ↦ by
    obtain ⟨m, hm, hA', hB'⟩ := hmul z
    simp only [H, L.lattice.add_mem_iff_left hw, hA', hB', mul_div_mul_left _ _ hm]
  have hper₁ : Function.Periodic H 1 := hper 1 (hω₂ ▸ L.ω₂_mem_lattice) fun z ↦
    ⟨1, one_ne_zero, by rw [one_mul, shiftedTheta_add_one], by rw [one_mul, qThetaExp_add_one]⟩
  have hperτ : Function.Periodic H τ := hper τ (hω₁ ▸ L.ω₁_mem_lattice) fun z ↦
    ⟨_, neg_ne_zero.mpr (Complex.exp_ne_zero _), shiftedTheta_add_tau τ z, qThetaExp_add_tau hτ z⟩
  have hperL (w : ℂ) (hw : w ∈ L.lattice) : Function.Periodic H w := by
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hw
    rw [hω₁, hω₂]
    exact hperτ.int_mul_add_int_mul hper₁ m n
  have hH₀ : DifferentiableAt ℂ H 0 :=
    TauCeti.differentiableAt_of_eventuallyEq_div (hA.analyticAt 0) (hB.analyticAt 0)
      (shiftedTheta_zero τ) (qThetaExp_zero τ) hdA hdB hb
      (by simp only [H, L.lattice.zero_mem, ite_true])
      ((L.eventually_notMem_lattice 0).mono fun x hx ↦ by simp only [H, hx, ite_false])
  have hH : Differentiable ℂ H := L.differentiable_of_periodic hperL hH₀ fun x hx ↦
    ((hA x).div (hB x) (hne hx)).congr_of_eventuallyEq <| by
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hx] with y hy
      simp [H, show y ∉ L.lattice from hy]
  have hconst (y : ℂ) : H y = c := by
    have := hH.apply_eq_apply_of_bounded (IsZLattice.isCompact_range_of_periodic L.lattice H
      hH.continuous fun z w hw ↦ hperL w hw z).isBounded y 0
    simpa [H, L.lattice.zero_mem] using this
  have hoff (y : ℂ) (hy : y ∉ L.lattice) : shiftedTheta τ y = c * qThetaExp τ y := by
    have := hconst y
    simp only [H, hy, ite_false] at this
    rw [← this, div_mul_cancel₀ _ (hne hy)]
  have hall : ∀ z : ℂ, shiftedTheta τ z = c * qThetaExp τ z := fun z ↦
    congrFun (hA.continuous.ext_on (L.countable_lattice.dense_compl ℂ)
      (continuous_const.mul hB.continuous) hoff) z
  have hc : c ≠ 0 := by
    intro hc0
    obtain ⟨z₀, hz₀⟩ := exists_jacobiTheta₂_ne_zero hτ
    have hval := hall (z₀ + (1 + τ) / 2)
    simp only [shiftedTheta, add_sub_cancel_right, hc0, zero_mul] at hval
    exact hz₀ hval
  exact ⟨c, hc, hall⟩

/-! ### Exact Zero Locus and Nonvanishing at the Origin -/

/-- Exact zero locus of the two-variable Jacobi theta function: for $\mathrm{Im}\,\tau > 0$ and
$z \in \mathbb{C}$, $\theta(z, \tau) = 0$ if and only if
$z + (1 + \tau)/2 \in \mathbb{Z}\tau + \mathbb{Z}$. -/
theorem jacobiTheta₂_eq_zero_iff {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta₂ z τ = 0 ↔ z + (1 + τ) / 2 ∈ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
  obtain ⟨c, hc, hprop⟩ := exists_jacobiTheta₂_eq_mul_qTheta hτ
  have hval : jacobiTheta₂ z τ = c * qThetaExp τ (z + (1 + τ) / 2) := by
    simpa only [add_sub_cancel_right, qThetaExp] using hprop (z + (1 + τ) / 2)
  rw [hval, mul_eq_zero, or_iff_right hc]
  constructor
  · intro h0
    by_contra hnot
    exact qThetaExp_ne_zero_of_notMem_lattice hτ hnot h0
  · exact qThetaExp_eq_zero_of_mem_lattice hτ

/-- For every $\tau \in \mathbb{C}$ with $\mathrm{Im}\,\tau > 0$,
$\theta(-(1 + \tau)/2, \tau) = 0$. -/
theorem jacobiTheta₂_neg_one_add_div_two_eq_zero {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta₂ (-(1 + τ) / 2) τ = 0 := by
  rw [jacobiTheta₂_eq_zero_iff hτ, neg_div, neg_add_cancel]
  exact zero_mem _

/-- For every $\tau \in \mathbb{C}$ with $\mathrm{Im}\,\tau > 0$, $\theta(0, \tau) \neq 0$. -/
theorem jacobiTheta₂_zero_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : jacobiTheta₂ 0 τ ≠ 0 := by
  rw [ne_eq, jacobiTheta₂_eq_zero_iff hτ, zero_add]
  intro hmem
  have hdiv : (((1 : ℤ) : ℂ) * (UpperHalfPlane.periodPair ⟨τ, hτ⟩).ω₁ +
      ((1 : ℤ) : ℂ) * (UpperHalfPlane.periodPair ⟨τ, hτ⟩).ω₂) / (2 : ℕ) ∈
      (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
    convert hmem using 1
    simp only [Int.cast_one, one_mul, UpperHalfPlane.periodPair_ω₁,
      UpperHalfPlane.periodPair_ω₂, Nat.cast_ofNat]
    ring
  have hzero := ((UpperHalfPlane.periodPair ⟨τ, hτ⟩).div_mem_lattice_iff_intCast_eq_zero
    (N := 2) (m := 1) (n := 1)).mp hdiv
  exact absurd hzero.1 (by decide)

/-! ### Simple-Zero Derivative Nonvanishing -/

/-- For every $\tau \in \mathbb{C}$ with $\mathrm{Im}\,\tau > 0$, the $z$-derivative of
$\theta(z, \tau)$ is nonzero at $z = -(1 + \tau)/2$. -/
theorem jacobiTheta₂'_neg_one_add_div_two_ne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta₂' (-(1 + τ) / 2) τ ≠ 0 := by
  obtain ⟨c, hc, hprop⟩ := exists_jacobiTheta₂_eq_mul_qTheta hτ
  have hlhs : HasDerivAt (fun z ↦ jacobiTheta₂ (z - (1 + τ) / 2) τ)
      (jacobiTheta₂' (-(1 + τ) / 2) τ) 0 := by
    have hcomp := (hasDerivAt_jacobiTheta₂_fst (0 - (1 + τ) / 2) hτ).comp (0 : ℂ)
      ((hasDerivAt_id (0 : ℂ)).sub_const ((1 + τ) / 2))
    simpa only [Function.comp_def, id_eq, zero_sub, neg_div, mul_one] using hcomp
  have hrhs : HasDerivAt
      (fun z ↦ c * TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp (2 * π * I * z)))
      (c * (-(2 * π * I) * (∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1))) ^ 2)) 0 :=
    (TauCeti.hasDerivAt_qTheta_exp_zero (norm_exp_two_pi_I_mul_lt_one hτ)).const_mul c
  have heq : jacobiTheta₂' (-(1 + τ) / 2) τ =
      c * (-(2 * π * I) * (∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1))) ^ 2) :=
    hlhs.unique (hrhs.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ (hprop z)))
  rw [heq]
  exact mul_ne_zero hc (mul_ne_zero (by simp [Real.pi_ne_zero, I_ne_zero])
    (pow_ne_zero _ (TauCeti.tprod_one_sub_pow_ne_zero (norm_exp_two_pi_I_mul_lt_one hτ))))

/-- For every $\tau \in \mathbb{C}$ with $\mathrm{Im}\,\tau > 0$, the $z$-derivative of
$\theta(z, \tau)$ is nonzero at $z = (1 + \tau)/2$. -/
theorem jacobiTheta₂'_one_add_div_two_ne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta₂' ((1 + τ) / 2) τ ≠ 0 := by
  have h := jacobiTheta₂'_neg_one_add_div_two_ne_zero hτ
  rwa [neg_div, jacobiTheta₂'_neg_left, neg_ne_zero] at h

/-- For a period pair $L = (\omega_1, \omega_2)$ with $\mathrm{Im}(\omega_2 / \omega_1) > 0$, the
normalized shifted theta function $z \mapsto \theta(z / \omega_1 - (1 + \tau)/2, \tau)$
($\tau = \omega_2 / \omega_1$) has nonzero derivative at $z = 0$. -/
theorem deriv_jacobiTheta₂_periodPair_zero_ne_zero (L : PeriodPair)
    (hL : 0 < (L.ω₂ / L.ω₁).im) :
    deriv (fun z ↦ jacobiTheta₂ (z / L.ω₁ - (1 + L.ω₂ / L.ω₁) / 2) (L.ω₂ / L.ω₁)) 0 ≠ 0 := by
  set τ : ℂ := L.ω₂ / L.ω₁
  have hderiv :
      HasDerivAt (fun z ↦ jacobiTheta₂ (z / L.ω₁ - (1 + τ) / 2) τ)
        (jacobiTheta₂' (-(1 + τ) / 2) τ * (1 / L.ω₁)) 0 := by
    have hinner : HasDerivAt (fun z : ℂ ↦ z / L.ω₁ - (1 + τ) / 2) (1 / L.ω₁) 0 :=
      ((hasDerivAt_id (0 : ℂ)).div_const L.ω₁).sub_const ((1 + τ) / 2)
    have hcomp := (hasDerivAt_jacobiTheta₂_fst (0 / L.ω₁ - (1 + τ) / 2) hL).comp (0 : ℂ) hinner
    simpa only [Function.comp_def, zero_div, zero_sub, neg_div] using hcomp
  rw [hderiv.deriv]
  exact mul_ne_zero (jacobiTheta₂'_neg_one_add_div_two_ne_zero hL)
    (one_div_ne_zero L.ω₁_ne_zero)

/-! ### Concrete Witnesses -/

/-- Concrete vanishing witness at $\tau = i$: $\theta(-(1 + i)/2, i) = 0$. -/
theorem jacobiTheta₂_neg_one_add_I_div_two_eq_zero :
    jacobiTheta₂ (-(1 + Complex.I) / 2) Complex.I = 0 :=
  jacobiTheta₂_neg_one_add_div_two_eq_zero (by simp)

/-- Concrete simple-zero witness at $\tau = i$: $\theta'(-(1 + i)/2, i) \neq 0$. -/
theorem jacobiTheta₂'_neg_one_add_I_div_two_ne_zero :
    jacobiTheta₂' (-(1 + Complex.I) / 2) Complex.I ≠ 0 :=
  jacobiTheta₂'_neg_one_add_div_two_ne_zero (by simp)

/-- Concrete nonvanishing witness at $\tau = i$: $\theta(i) \neq 0$. -/
theorem jacobiTheta_I_ne_zero : jacobiTheta Complex.I ≠ 0 := by
  rw [jacobiTheta_eq_jacobiTheta₂]
  exact jacobiTheta₂_zero_ne_zero (by simp)

end
