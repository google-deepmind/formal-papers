/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Padics.DegenerateExp
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.NumberTheory.Padics.Complex.Basic

import PaperLib.NumberTheory.Padics.FermionicIntegral
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.Padics.Basic

/-!
# The Iwasawa $p$-adic Logarithm on $\mathbb{C}_p^\times$ and $(1 + x)\log(1 + x)$

This module constructs the canonical **Iwasawa $p$-adic logarithm** $\log_p : \mathbb{C}_p^\times
\to \mathbb{C}_p$ (extended by $\log_p 0 = 0$) with normalization $\log_p(p) = 0$, together with
its local power-series theory on the open unit disc $\{z \in \mathbb{C}_p \mid \lVert z \rVert <
1\}$ and its closed-form expansion for $(1 + x)\log_p(1 + x)$:

1. **Principal-unit logarithm** `PadicComplex.logOneAdd`: for $a \in \mathbb{C}_p$ with
   $\lVert a \rVert < 1$, $\log(1 + a) = \sum_{n=0}^{\infty} (-1)^n a^{n+1} / (n + 1)$, agreeing
   with `Padic.degLog 1 a`. Via absolute summability and negative-binomial rearrangement, we prove
   the exact homomorphism law $\log(1 + a) + \log(1 + b) = \log((1 + a)(1 + b))$ on the full open
   unit disc $\lVert a \rVert, \lVert b \rVert < 1$, the inverse identities with `Padic.exp` on
   $\lVert z \rVert < r_p = p^{-1/(p-1)}$, differentiability with derivative $(1 + x)^{-1}$, and
   the $(1 + x)\log(1 + x)$ series
   $$(1 + x)\log(1 + x) = x + \sum_{n=0}^{\infty} \frac{(-1)^n}{(n + 1)(n + 2)} x^{n+2}.$$
2. **Value group and unit-root powers in $\mathbb{C}_p$**: every nonzero $x \in \mathbb{C}_p$
   admits $k > 0$ and $m \in \mathbb{Z}$ with $\lVert x^k \rVert = \lVert p^m \rVert$, and every
   $u \in \mathbb{C}_p$ with $\lVert u \rVert = 1$ admits $N > 0$ with $\lVert u^N - 1 \rVert < 1$
   (proved via density of $\overline{\mathbb{Q}}_p$, `spectralNorm_eq_norm_coeff_zero_rpow`, and
   compactness of the closed unit ball in finite extensions of $\mathbb{Q}_p$).
3. **Canonical Iwasawa logarithm** `PadicComplex.iwasawaLog`: the unique homomorphism
   $\mathbb{C}_p^\times \to (\mathbb{C}_p, +)$ sending $p \mapsto 0$ and agreeing with
   $\log(1 + a)$ for $\lVert a \rVert < 1$, together with its local expansion
   $\log_p(x + h) = \log_p(x) + \log(1 + h/x)$ for $\lVert h \rVert < \lVert x \rVert$,
   continuity, derivative $x^{-1}$, and uniqueness theorem.

## Main declarations

* `PadicComplex.logOneAdd`: principal-unit logarithm $\log(1 + a)$ on $\mathbb{C}_p$.
* `PadicComplex.logOneAdd_add_mul`: homomorphism law on the full open unit disc
  $\lVert a \rVert, \lVert b \rVert < 1$.
* `PadicComplex.logOneAdd_exp_sub_one`, `PadicComplex.exp_logOneAdd`: mutual inverses with
  `Padic.exp` on $\lVert z \rVert < r_p$.
* `PadicComplex.hasDerivAt_logOneAdd`, `PadicComplex.hasDerivAt_one_add_mul_logOneAdd`,
  `PadicComplex.one_add_mul_logOneAdd_eq_tsum`: derivatives and exact series expansion
  $(1 + x)\log(1 + x) = x + \sum_{n=0}^{\infty} \frac{(-1)^n}{(n+1)(n+2)} x^{n+2}$ on
  $\lVert x \rVert < 1$.
* `PadicComplex.exists_pow_mul_p_zpow_sub_one_lt_one`: every $x \in \mathbb{C}_p^\times$ has
  $N \ge 1$ and $m \in \mathbb{Z}$ with $\lVert x^N p^{-m} - 1 \rVert < 1$.
* `PadicComplex.iwasawaLog`: canonical Iwasawa $p$-adic logarithm $\mathbb{C}_p \to \mathbb{C}_p$
  with $\log_p(p) = 0$.
* `PadicComplex.iwasawaLog_mul`, `PadicComplex.iwasawaLog_div`, `PadicComplex.iwasawaLog_zpow`,
  `PadicComplex.iwasawaLog_p`, `PadicComplex.iwasawaLog_one_add`,
  `PadicComplex.iwasawaLog_of_pow_eq_one`, `PadicComplex.iwasawaLog_add_eq_add_logOneAdd`,
  `PadicComplex.continuousOn_iwasawaLog`, `PadicComplex.hasDerivAt_iwasawaLog`,
  `PadicComplex.eq_iwasawaLog`: complete algebraic, analytic, and uniqueness API.

## References

* Serkan Aracı, Mehmet Acikgoz, *q-Analogue of p-Adic log Γ type functions associated with
  Modified q-extension of Genocchi numbers with weight α and β*, arXiv:1201.1309 (2012) (source
  licensed under CC BY 3.0).
-/

@[expose] public section

open Filter Topology
open scoped Nat

namespace PadicComplex

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### 1. Principal-unit logarithm on the open unit disc in `ℂ_[p]` -/

section LogOneAdd

/-- The $p$-adic logarithm $\log(1 + a) = \sum_{n=0}^{\infty} (-1)^n a^{n+1} / (n + 1)$ in
`ℂ_[p]`, converging on the open unit disc `‖a‖ < 1`. -/
noncomputable def logOneAdd (a : ℂ_[p]) : ℂ_[p] :=
  Padic.degLog (1 : ℂ_[p]) a

/-- Definitional unfolding of `PadicComplex.logOneAdd`. -/
theorem logOneAdd_def (a : ℂ_[p]) :
    logOneAdd a = ∑' k : ℕ, (-1 : ℂ_[p]) ^ k * a ^ (k + 1) / ((k + 1 : ℕ) : ℂ_[p]) := rfl

/-- At `a = 0`, `logOneAdd 0 = 0`. -/
@[simp, grind =] theorem logOneAdd_zero : logOneAdd (0 : ℂ_[p]) = 0 :=
  Padic.degLog_zero_right (1 : ℂ_[p])

/-- Summability of the defining series of `logOneAdd a` on `‖a‖ < 1`. -/
theorem summable_logOneAdd_term {a : ℂ_[p]} (ha : ‖a‖ < 1) :
    Summable (fun k : ℕ ↦ (-1 : ℂ_[p]) ^ k * a ^ (k + 1) / ((k + 1 : ℕ) : ℂ_[p])) :=
  Padic.summable_degLog_term (p := p) (lam := (1 : ℂ_[p])) (by simpa only [one_mul] using ha)

/-- `HasSum` for `logOneAdd a` on `‖a‖ < 1`. -/
theorem hasSum_logOneAdd {a : ℂ_[p]} (ha : ‖a‖ < 1) :
    HasSum (fun k : ℕ ↦ (-1 : ℂ_[p]) ^ k * a ^ (k + 1) / ((k + 1 : ℕ) : ℂ_[p])) (logOneAdd a) :=
  (summable_logOneAdd_term ha).hasSum

/-- Exact isometry `‖logOneAdd a‖ = ‖a‖` on the sharp disc `‖a‖ < expRadius p`. -/
theorem norm_logOneAdd_eq {a : ℂ_[p]} (ha : ‖a‖ < Padic.expRadius p) :
    ‖logOneAdd a‖ = ‖a‖ :=
  Padic.norm_degLog_eq (p := p) (lam := (1 : ℂ_[p])) (by simpa only [one_mul] using ha)

private lemma norm_inv_natCast_succ_le (k : ℕ) :
    ‖(((k + 1 : ℕ) : ℂ_[p])⁻¹)‖ ≤ ((k + 1 : ℕ) : ℝ) := by
  have hk0 : ((k + 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [norm_inv, TauCeti.norm_natCast_eq_norm_padic (p := p),
    Padic.norm_eq_zpow_neg_valuation hk0, Padic.valuation_natCast, zpow_neg, inv_inv, zpow_natCast]
  exact_mod_cast Nat.le_of_dvd (Nat.succ_pos k) (pow_multiplicity_dvd p (k + 1))

private lemma summable_succ_mul_rpow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * r ^ k) := by
  have h1 : Summable (fun k : ℕ ↦ (k : ℝ) * r ^ k) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (by simpa only [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1)
  simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using
    h1.add (summable_geometric_of_lt_one hr0 hr1)

private lemma summable_quad_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * r ^ (k + 1)) := by
  have h2 : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * r ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one 2
      (by simpa only [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1)
  have h1 : Summable (fun k : ℕ ↦ (k : ℝ) * r ^ k) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (by simpa only [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1)
  have h0 : Summable (fun k : ℕ ↦ r ^ k) := summable_geometric_of_lt_one hr0 hr1
  have hcomb : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 2 + 3 * (k : ℝ) + 2) * r ^ k) := by
    have := (h2.add (h1.mul_left 3)).add (h0.mul_left 2)
    exact this.congr fun k ↦ by ring
  exact (hcomb.mul_right r).congr fun k ↦ by push_cast; rw [pow_succ]; ring

/-- Continuity of `logOneAdd` on the open unit ball `{a : ℂ_[p] | ‖a‖ < 1}`. -/
theorem continuousOn_logOneAdd : ContinuousOn (logOneAdd (p := p)) {a : ℂ_[p] | ‖a‖ < 1} := by
  intro a₀ ha₀
  obtain ⟨r, hr1, hr2⟩ := exists_between ha₀
  have hr0 : 0 ≤ r := (norm_nonneg a₀).trans hr1.le
  have hcont_ball : ContinuousOn (logOneAdd (p := p)) (Metric.closedBall 0 r) := by
    refine ContinuousOn.congr (f := fun z : ℂ_[p] ↦
      ∑' k : ℕ, (-1 : ℂ_[p]) ^ k * z ^ (k + 1) / ((k + 1 : ℕ) : ℂ_[p])) ?_ (fun _ _ ↦ rfl)
    have hnorm : ∀ k : ℕ, ∀ z ∈ Metric.closedBall (0 : ℂ_[p]) r,
        ‖(-1 : ℂ_[p]) ^ k * z ^ (k + 1) / ((k + 1 : ℕ) : ℂ_[p])‖ ≤
          ((k + 1 : ℕ) : ℝ) * r ^ (k + 1) := by
      intro k z hz
      have hzr : ‖z‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
      rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        norm_pow, mul_comm]
      exact mul_le_mul (norm_inv_natCast_succ_le (p := p) k)
        (pow_le_pow_left₀ (norm_nonneg z) hzr _) (by positivity) (by positivity)
    have hsum : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * r ^ (k + 1)) := by
      simpa only [pow_succ, mul_assoc] using (summable_succ_mul_rpow hr0 hr2).mul_right r
    exact continuousOn_tsum (fun k ↦ by fun_prop) hsum hnorm
  have hmem : Metric.closedBall (0 : ℂ_[p]) r ∈ 𝓝 a₀ :=
    Metric.closedBall_mem_nhds_of_mem (by simpa only [Metric.mem_ball, dist_zero_right] using hr1)
  exact (hcont_ball.continuousAt hmem).continuousWithinAt

private lemma degDescFac_one_one_eq_zero {k : ℕ} (hk : 2 ≤ k) :
    degenerateDescFactorial (1 : ℂ_[p]) (1 : ℂ_[p]) k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => simp [degenerateDescFactorial_succ]
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, degenerateDescFactorial_succ, ih (by omega),
      zero_mul]

/-- Left-inverse identity `Padic.exp (logOneAdd a) = 1 + a` on `‖a‖ < expRadius p`. -/
theorem exp_logOneAdd {a : ℂ_[p]} (ha : ‖a‖ < Padic.expRadius p) :
    Padic.exp (logOneAdd a) = 1 + a := by
  have h1 : Padic.degenerateExp (1 : ℂ_[p]) (1 : ℂ_[p]) a = Padic.exp (logOneAdd a) := by
    have h0 := Padic.degenerateExp_eq_exp_mul_degLog (p := p) (lam := (1 : ℂ_[p]))
      (x := (1 : ℂ_[p])) (t := a) (by simpa only [norm_one, max_self, one_mul] using ha)
    rw [one_mul] at h0
    exact h0
  rw [← h1, Padic.degenerateExp_def, tsum_eq_sum (s := Finset.range 2)]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [degenerateDescFactorial_zero, degenerateDescFactorial_one, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, mul_one, one_mul]
  · intro k hk
    rw [degDescFac_one_one_eq_zero (by rw [Finset.mem_range] at hk; omega), zero_mul]

/-- Right-inverse identity `logOneAdd (Padic.exp z - 1) = z` on `‖z‖ < expRadius p`. -/
theorem logOneAdd_exp_sub_one {z : ℂ_[p]} (hz : ‖z‖ < Padic.expRadius p) :
    logOneAdd (Padic.exp z - 1) = z := by
  have hnorm_sub : ‖Padic.exp z - 1‖ < Padic.expRadius p := by
    rwa [Padic.norm_exp_sub_one_eq hz]
  have hexp_eq : Padic.exp (logOneAdd (Padic.exp z - 1)) = Padic.exp z := by
    rw [exp_logOneAdd hnorm_sub, add_sub_cancel]
  have hlog_lt : ‖logOneAdd (Padic.exp z - 1)‖ < Padic.expRadius p := by
    rwa [norm_logOneAdd_eq hnorm_sub]
  have hneg_lt : ‖-z‖ < Padic.expRadius p := by rwa [norm_neg]
  have hdiff_lt : ‖logOneAdd (Padic.exp z - 1) - z‖ < Padic.expRadius p := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hlog_lt hneg_lt)
  have hdiff_exp : Padic.exp (logOneAdd (Padic.exp z - 1) - z) = 1 := by
    rw [sub_eq_add_neg, Padic.exp_add hlog_lt hneg_lt, Padic.exp_neg hz, hexp_eq,
      mul_inv_cancel₀ (Padic.exp_ne_zero hz)]
  have hnorm0 : ‖logOneAdd (Padic.exp z - 1) - z‖ = 0 := by
    rw [← Padic.norm_exp_sub_one_eq hdiff_lt, hdiff_exp, sub_self, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Negative binomial series in `ℂ_[p]`: for `‖a‖ < 1` and `m : ℕ`,
`∑' r : ℕ, ((m + r).choose m : ℂ_[p]) * (-a) ^ r = ((1 + a) ^ (m + 1))⁻¹`. -/
private lemma hasSum_choose_mul_neg_pow {a : ℂ_[p]} (ha : ‖a‖ < 1) (m : ℕ) :
    HasSum (fun r : ℕ ↦ (((m + r).choose m : ℕ) : ℂ_[p]) * (-a) ^ r) (((1 + a) ^ (m + 1))⁻¹) := by
  have ha1 : ‖1 + a‖ = 1 := by
    have hlt : ‖a‖ < ‖(1 : ℂ_[p])‖ := by simpa only [norm_one] using ha
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', norm_one, max_eq_left ha.le]
  have h1a0 : (1 + a : ℂ_[p]) ≠ 0 := norm_ne_zero_iff.mp (by rw [ha1]; exact one_ne_zero)
  have hsum : ∀ k : ℕ, Summable (fun r : ℕ ↦ (((k + r).choose k : ℕ) : ℂ_[p]) * (-a) ^ r) :=
    fun k ↦ Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg a) ha) fun r ↦ by
      rw [norm_mul, norm_pow, norm_neg]
      exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg a) r)
        (IsUltrametricDist.norm_natCast_le_one ℂ_[p] _)
  induction m with
  | zero =>
    have hgeo := hasSum_geometric_of_norm_lt_one (show ‖-a‖ < 1 by rwa [norm_neg])
    simpa only [zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_one, sub_neg_eq_add]
      using hgeo
  | succ m ih =>
    have hmul : (1 + a) * (∑' r : ℕ, (((m + 1 + r).choose (m + 1) : ℕ) : ℂ_[p]) * (-a) ^ r) =
        ∑' r : ℕ, (((m + r).choose m : ℕ) : ℂ_[p]) * (-a) ^ r := by
      have hs1 := (hsum (m + 1)).hasSum
      have hs2 := hs1.mul_left a
      have hs3 : HasSum (fun r : ℕ ↦ -((((m + 1 + r).choose (m + 1) : ℕ) : ℂ_[p]) * (-a) ^ (r + 1)))
          (a * ∑' r : ℕ, (((m + 1 + r).choose (m + 1) : ℕ) : ℂ_[p]) * (-a) ^ r) :=
        hs2.congr_fun fun r ↦ by rw [pow_succ]; ring
      have hshift : HasSum (fun r : ℕ ↦
          if r = 0 then (0 : ℂ_[p])
          else -((((m + 1 + (r - 1)).choose (m + 1) : ℕ) : ℂ_[p]) * (-a) ^ r))
          (a * ∑' r : ℕ, (((m + 1 + r).choose (m + 1) : ℕ) : ℂ_[p]) * (-a) ^ r) := by
        rw [← hasSum_nat_add_iff' 1]
        simpa only [Finset.sum_range_one, ↓reduceIte, sub_zero, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, Nat.add_sub_cancel] using hs3
      have hadd : HasSum (fun r : ℕ ↦ (((m + r).choose m : ℕ) : ℂ_[p]) * (-a) ^ r)
          ((∑' r : ℕ, (((m + 1 + r).choose (m + 1) : ℕ) : ℂ_[p]) * (-a) ^ r) +
            a * ∑' r : ℕ, (((m + 1 + r).choose (m + 1) : ℕ) : ℂ_[p]) * (-a) ^ r) := by
        refine (hs1.add hshift).congr_fun fun r ↦ ?_
        cases r with
        | zero => simp
        | succ r =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          have hch : (m + 1 + (r + 1)).choose (m + 1) =
              (m + 1 + r).choose (m + 1) + (m + (r + 1)).choose m := by
            rw [show m + 1 + (r + 1) = (m + 1 + r) + 1 by omega, Nat.choose_succ_succ,
              show m + 1 + r = m + (r + 1) by omega, add_comm]
          rw [hch, Nat.cast_add]; ring
      rw [add_mul, one_mul]
      exact hadd.tsum_eq.symm
    rw [ih.tsum_eq] at hmul
    have heq : ∑' r : ℕ, (((m + 1 + r).choose (m + 1) : ℕ) : ℂ_[p]) * (-a) ^ r =
        ((1 + a) ^ (m + 1 + 1))⁻¹ := by
      refine mul_left_cancel₀ h1a0 ?_
      rw [hmul, pow_succ]
      field_simp [h1a0]
      ring
    rw [← heq]
    exact (hsum (m + 1)).hasSum

/-- **Homomorphism law for `PadicComplex.logOneAdd` on the full open unit disc**:
for all `a, b : ℂ_[p]` with `‖a‖ < 1` and `‖b‖ < 1`,
`logOneAdd (a + b + a * b) = logOneAdd a + logOneAdd b`. -/
theorem logOneAdd_add_mul {a b : ℂ_[p]} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    logOneAdd (a + b + a * b) = logOneAdd a + logOneAdd b := by
  have h1a_norm : ‖1 + a‖ = 1 := by
    have hlt : ‖a‖ < ‖(1 : ℂ_[p])‖ := by simpa only [norm_one] using ha
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', norm_one, max_eq_left ha.le]
  have h1a0 : (1 + a : ℂ_[p]) ≠ 0 := norm_ne_zero_iff.mp (by rw [h1a_norm]; exact one_ne_zero)
  set c : ℂ_[p] := (1 + a) * b
  have hc_norm : ‖c‖ = ‖b‖ := by rw [norm_mul, h1a_norm, one_mul]
  set M : ℝ := max ‖a‖ ‖b‖
  have hM0 : 0 ≤ M := le_max_of_le_left (norm_nonneg a)
  have hM1 : M < 1 := max_lt ha hb
  let F : ℕ → ℕ → ℂ_[p] := fun k j ↦
    if j ≤ k + 1 then
      (-1 : ℂ_[p]) ^ k / ((k + 1 : ℕ) : ℂ_[p]) * (((k + 1).choose j : ℕ) : ℂ_[p]) *
        a ^ (k + 1 - j) * c ^ j
    else 0
  have hF_sum : Summable (Function.uncurry F) := by
    refine Summable.of_norm_bounded
      (g := fun q : ℕ × ℕ ↦ if q.2 ≤ q.1 + 1 then ((q.1 + 1 : ℕ) : ℝ) * M ^ (q.1 + 1) else 0)
      ((summable_prod_of_nonneg fun ⟨_, _⟩ ↦ by split_ifs <;> positivity).mpr ⟨fun k ↦
        summable_of_ne_finset_zero (s := Finset.range (k + 2)) fun j hj ↦
          ite_eq_right (by rw [Finset.mem_range, not_lt] at hj; omega), ?_⟩) ?_
    · have hrow_r : ∀ k : ℕ, (∑' j : ℕ, if j ≤ k + 1 then ((k + 1 : ℕ) : ℝ) * M ^ (k + 1) else 0) =
          ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * M ^ (k + 1) := fun k ↦ by
        rw [tsum_eq_sum (s := Finset.range (k + 2)) fun j hj ↦
          ite_eq_right (by rw [Finset.mem_range, not_lt] at hj; omega),
          Finset.sum_congr rfl fun j hj ↦ ite_eq_left (by have := Finset.mem_range.mp hj; omega)]
        simp [mul_assoc]
      simpa only [hrow_r] using summable_quad_mul_pow hM0 hM1
    · rintro ⟨k, j⟩
      dsimp only [Function.uncurry, F]
      split_ifs with hjk
      · rw [div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one,
          one_pow, one_mul, norm_pow, norm_pow, hc_norm]
        have hch1 : ‖(((k + 1).choose j : ℕ) : ℂ_[p])‖ ≤ 1 :=
          IsUltrametricDist.norm_natCast_le_one ℂ_[p] _
        have hpow : ‖a‖ ^ (k + 1 - j) * ‖b‖ ^ j ≤ M ^ (k + 1) := by
          calc ‖a‖ ^ (k + 1 - j) * ‖b‖ ^ j
            _ ≤ M ^ (k + 1 - j) * M ^ j := mul_le_mul
                (pow_le_pow_left₀ (norm_nonneg a) (le_max_left _ _) _)
                (pow_le_pow_left₀ (norm_nonneg b) (le_max_right _ _) _)
                (by positivity) (by positivity)
            _ = M ^ (k + 1) := by rw [← pow_add, Nat.sub_add_cancel hjk]
        calc ‖(((k + 1 : ℕ) : ℂ_[p])⁻¹)‖ * ‖(((k + 1).choose j : ℕ) : ℂ_[p])‖ *
              ‖a‖ ^ (k + 1 - j) * ‖b‖ ^ j
          _ = (‖(((k + 1 : ℕ) : ℂ_[p])⁻¹)‖ * ‖(((k + 1).choose j : ℕ) : ℂ_[p])‖) *
              (‖a‖ ^ (k + 1 - j) * ‖b‖ ^ j) := by ring
          _ ≤ ((k + 1 : ℕ) : ℝ) * M ^ (k + 1) := mul_le_mul
              ((mul_le_of_le_one_right (norm_nonneg _) hch1).trans (norm_inv_natCast_succ_le k))
              hpow (by positivity) (by positivity)
      · rw [norm_zero]
  have hrow : ∀ k : ℕ, ∑' j : ℕ, F k j =
      (-1 : ℂ_[p]) ^ k * (a + b + a * b) ^ (k + 1) / ((k + 1 : ℕ) : ℂ_[p]) := fun k ↦ by
    rw [tsum_eq_sum (s := Finset.range (k + 2)) fun j hj ↦
      ite_eq_right (by rw [Finset.mem_range, not_lt] at hj; omega)]
    have hbin : (a + b + a * b) ^ (k + 1) =
        ∑ j ∈ Finset.range (k + 2), (((k + 1).choose j : ℕ) : ℂ_[p]) * a ^ (k + 1 - j) * c ^ j := by
      rw [show a + b + a * b = c + a by simp only [c]; ring, add_pow]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hbin, Finset.mul_sum, show (∑ i ∈ Finset.range (k + 2),
      (-1 : ℂ_[p]) ^ k * ((((k + 1).choose i : ℕ) : ℂ_[p]) * a ^ (k + 1 - i) * c ^ i)) /
      ((k + 1 : ℕ) : ℂ_[p]) = (∑ i ∈ Finset.range (k + 2),
      (-1 : ℂ_[p]) ^ k * ((((k + 1).choose i : ℕ) : ℂ_[p]) * a ^ (k + 1 - i) * c ^ i)) *
      ((k + 1 : ℕ) : ℂ_[p])⁻¹ from div_eq_mul_inv _ _, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [ite_eq_left (by have := Finset.mem_range.mp hj; omega), div_eq_mul_inv]
    ring
  have hcol0 : ∑' k : ℕ, F k 0 = logOneAdd a := by
    rw [logOneAdd_def]
    exact tsum_congr fun k ↦ by
      dsimp only [F]
      rw [ite_eq_left (Nat.zero_le _), Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero,
        pow_zero, mul_one, div_mul_eq_mul_div]
  have hcol_succ : ∀ m : ℕ, ∑' k : ℕ, F k (m + 1) =
      (-1 : ℂ_[p]) ^ m * b ^ (m + 1) / ((m + 1 : ℕ) : ℂ_[p]) := fun m ↦ by
    have hshift : (∑' k : ℕ, F k (m + 1)) = ∑' r : ℕ, F (r + m) (m + 1) := by
      have hs : Summable (fun k ↦ F k (m + 1)) := hF_sum.prod_symm.prod_factor (m + 1)
      have hzero : ∑ k ∈ Finset.range m, F k (m + 1) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          dsimp only [F]
          exact ite_eq_right (by have := Finset.mem_range.mp hk; omega)
      have := hs.sum_add_tsum_nat_add m
      rw [hzero, zero_add] at this
      exact this.symm
    rw [hshift]
    have hterm : ∀ r : ℕ, F (r + m) (m + 1) =
        ((-1 : ℂ_[p]) ^ m * c ^ (m + 1) / ((m + 1 : ℕ) : ℂ_[p])) *
          ((((m + r).choose m : ℕ) : ℂ_[p]) * (-a) ^ r) := fun r ↦ by
      dsimp only [F]
      rw [ite_eq_left (by omega)]
      have hch : (((r + m + 1).choose (m + 1) : ℕ) : ℂ_[p]) * ((m + 1 : ℕ) : ℂ_[p]) =
          ((r + m + 1 : ℕ) : ℂ_[p]) * (((m + r).choose m : ℕ) : ℂ_[p]) := by
        have hnat := (Nat.add_one_mul_choose_eq (r + m) m).symm
        rw [add_comm r m] at hnat ⊢
        exact_mod_cast hnat
      have hm1 : ((m + 1 : ℕ) : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hrm1 : ((r + m + 1 : ℕ) : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      have hdiv_ch : (((r + m + 1).choose (m + 1) : ℕ) : ℂ_[p]) / ((r + m + 1 : ℕ) : ℂ_[p]) =
          (((m + r).choose m : ℕ) : ℂ_[p]) / ((m + 1 : ℕ) : ℂ_[p]) := by
        rw [div_eq_div_iff hrm1 hm1, hch, mul_comm]
      have hpow_neg : (-1 : ℂ_[p]) ^ (r + m) * a ^ (r + m + 1 - (m + 1)) =
          (-1 : ℂ_[p]) ^ m * (-a) ^ r := by
        rw [show r + m + 1 - (m + 1) = r by omega, pow_add, neg_eq_neg_one_mul a, mul_pow]
        ring
      calc (-1 : ℂ_[p]) ^ (r + m) / ((r + m + 1 : ℕ) : ℂ_[p]) *
            (((r + m + 1).choose (m + 1) : ℕ) : ℂ_[p]) * a ^ (r + m + 1 - (m + 1)) * c ^ (m + 1)
        _ = ((-1 : ℂ_[p]) ^ (r + m) * a ^ (r + m + 1 - (m + 1))) *
            ((((r + m + 1).choose (m + 1) : ℕ) : ℂ_[p]) / ((r + m + 1 : ℕ) : ℂ_[p])) *
            c ^ (m + 1) := by ring
        _ = ((-1 : ℂ_[p]) ^ m * (-a) ^ r) *
            ((((m + r).choose m : ℕ) : ℂ_[p]) / ((m + 1 : ℕ) : ℂ_[p])) * c ^ (m + 1) := by
            rw [hpow_neg, hdiv_ch]
        _ = ((-1 : ℂ_[p]) ^ m * c ^ (m + 1) / ((m + 1 : ℕ) : ℂ_[p])) *
            ((((m + r).choose m : ℕ) : ℂ_[p]) * (-a) ^ r) := by ring
    simp_rw [hterm]
    rw [tsum_mul_left, (hasSum_choose_mul_neg_pow ha m).tsum_eq]
    have hcpow : c ^ (m + 1) * ((1 + a) ^ (m + 1))⁻¹ = b ^ (m + 1) := by
      simp only [c, mul_pow, mul_comm ((1 + a) ^ (m + 1)) (b ^ (m + 1)), mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero (m + 1) h1a0), mul_one]
    rw [div_mul_eq_mul_div, mul_assoc, hcpow]
  have hcomm := (hF_sum.tsum_comm' hF_sum.prod_factor hF_sum.prod_symm.prod_factor).symm
  have hcol_sum : Summable (fun j : ℕ ↦ ∑' k : ℕ, F k j) := by
    rw [← summable_nat_add_iff 1]
    simpa only [hcol_succ] using summable_logOneAdd_term hb
  rw [logOneAdd_def, show ∑' k : ℕ, (-1 : ℂ_[p]) ^ k * (a + b + a * b) ^ (k + 1) /
      ((k + 1 : ℕ) : ℂ_[p]) = ∑' k : ℕ, ∑' j : ℕ, F k j from tsum_congr fun k ↦ (hrow k).symm,
    hcomm, hcol_sum.tsum_eq_zero_add, hcol0]
  congr 1
  rw [logOneAdd_def]
  exact tsum_congr hcol_succ

/-- Natural-power law on the open unit disc: for `‖u - 1‖ < 1` and `n : ℕ`,
`logOneAdd (u ^ n - 1) = n * logOneAdd (u - 1)`. -/
theorem logOneAdd_pow_sub_one {u : ℂ_[p]} (hu : ‖u - 1‖ < 1) (n : ℕ) :
    logOneAdd (u ^ n - 1) = (n : ℂ_[p]) * logOneAdd (u - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : ‖u ^ n - 1‖ < 1 := by
      simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hu n
    have hmul : (u ^ n - 1) + (u - 1) + (u ^ n - 1) * (u - 1) = u ^ (n + 1) - 1 := by
      rw [pow_succ]; ring
    rw [← hmul, logOneAdd_add_mul hpow hu, ih, Nat.cast_succ, add_mul, one_mul]

/-- Inversion law on the open unit disc: for `‖u - 1‖ < 1`,
`logOneAdd (u⁻¹ - 1) = -logOneAdd (u - 1)`. -/
theorem logOneAdd_inv {u : ℂ_[p]} (hu : ‖u - 1‖ < 1) :
    logOneAdd (u⁻¹ - 1) = -logOneAdd (u - 1) := by
  have hu0 : u ≠ 0 := PadicInt.ne_zero_of_norm_sub_one_lt_one hu
  have hinv : ‖u⁻¹ - 1‖ < 1 := PadicInt.norm_inv_sub_one_lt_one hu
  have h := logOneAdd_add_mul hu hinv
  have h0 : (u - 1) + (u⁻¹ - 1) + (u - 1) * (u⁻¹ - 1) = 0 := by
    have : (1 + (u - 1)) * (1 + (u⁻¹ - 1)) = 1 := by
      rw [add_sub_cancel, add_sub_cancel, mul_inv_cancel₀ hu0]
    linear_combination this
  rw [h0, logOneAdd_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- Integer-power law on the open unit disc: for `‖u - 1‖ < 1` and `m : ℤ`,
`logOneAdd (u ^ m - 1) = m * logOneAdd (u - 1)`. -/
theorem logOneAdd_zpow_sub_one {u : ℂ_[p]} (hu : ‖u - 1‖ < 1) (m : ℤ) :
    logOneAdd (u ^ m - 1) = (m : ℂ_[p]) * logOneAdd (u - 1) := by
  cases m with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast] using
      logOneAdd_pow_sub_one hu n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, logOneAdd_pow_sub_one (PadicInt.norm_inv_sub_one_lt_one hu),
      logOneAdd_inv hu, Int.cast_negSucc]; ring

/-- Derivative of `logOneAdd` at every `x : ℂ_[p]` with `‖x‖ < 1`:
`HasDerivAt logOneAdd (1 + x)⁻¹ x`. -/
theorem hasDerivAt_logOneAdd {x : ℂ_[p]} (hx : ‖x‖ < 1) :
    HasDerivAt (logOneAdd (p := p)) (1 + x)⁻¹ x := by
  have h1x_norm : ‖1 + x‖ = 1 := by
    have hlt : ‖x‖ < ‖(1 : ℂ_[p])‖ := by simpa only [norm_one] using hx
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', norm_one, max_eq_left hx.le]
  have h1x0 : (1 + x : ℂ_[p]) ≠ 0 := norm_ne_zero_iff.mp (by rw [h1x_norm]; exact one_ne_zero)
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set δ : ℝ := min (Padic.expRadius p) (c * Padic.expRadius p)
  have hδ : 0 < δ := lt_min Padic.expRadius_pos (mul_pos hc Padic.expRadius_pos)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ_[p]) hδ] with h hh
  have hhδ : ‖h‖ < δ := by simpa only [Metric.mem_ball, dist_zero_right] using hh
  have hh_r : ‖h‖ < Padic.expRadius p := hhδ.trans_le (min_le_left _ _)
  have hh_cr : ‖h‖ < c * Padic.expRadius p := hhδ.trans_le (min_le_right _ _)
  have hdiv_r : ‖h / (1 + x)‖ < Padic.expRadius p := by rwa [norm_div, h1x_norm, div_one]
  have hdiv_1 : ‖h / (1 + x)‖ < 1 := hdiv_r.trans Padic.expRadius_lt_one
  have hsub : logOneAdd (x + h) - logOneAdd x = logOneAdd (h / (1 + x)) := by
    have halg : x + h / (1 + x) + x * (h / (1 + x)) = x + h := by field_simp [h1x0]; ring
    rw [← halg, logOneAdd_add_mul hx hdiv_1, add_sub_cancel_left]
  rw [hsub, smul_eq_mul, mul_comm h (1 + x)⁻¹, show (1 + x)⁻¹ * h = h / (1 + x) by
    rw [div_eq_mul_inv, mul_comm]]
  have hbd := Padic.norm_degLog_sub_self_le (p := p) (lam := (1 : ℂ_[p])) (t := h / (1 + x))
    (by simpa only [one_mul] using hdiv_r)
  rw [one_mul, norm_div, h1x_norm, div_one] at hbd
  refine hbd.trans ?_
  rw [mul_comm ‖h‖ (‖h‖ / Padic.expRadius p)]
  exact mul_le_mul_of_nonneg_right
    ((div_le_iff₀ Padic.expRadius_pos).mpr hh_cr.le) (norm_nonneg h)

/-- Derivative of `x ↦ (1 + x) * logOneAdd x` on `‖x‖ < 1`:
`HasDerivAt (fun x ↦ (1 + x) * logOneAdd x) (1 + logOneAdd x) x`. -/
theorem hasDerivAt_one_add_mul_logOneAdd {x : ℂ_[p]} (hx : ‖x‖ < 1) :
    HasDerivAt (fun z : ℂ_[p] ↦ (1 + z) * logOneAdd z) (1 + logOneAdd x) x := by
  have h1x_norm : ‖1 + x‖ = 1 := by
    have hlt : ‖x‖ < ‖(1 : ℂ_[p])‖ := by simpa only [norm_one] using hx
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', norm_one, max_eq_left hx.le]
  have h1x0 : (1 + x : ℂ_[p]) ≠ 0 := norm_ne_zero_iff.mp (by rw [h1x_norm]; exact one_ne_zero)
  have h1 : HasDerivAt (fun z : ℂ_[p] ↦ 1 + z) 1 x :=
    (hasDerivAt_const_add_iff (1 : ℂ_[p])).mpr (hasDerivAt_id x)
  have hmul : HasDerivAt (fun z : ℂ_[p] ↦ (1 + z) * logOneAdd z)
      (1 * logOneAdd x + (1 + x) * (1 + x)⁻¹) x := h1.mul (hasDerivAt_logOneAdd hx)
  rw [one_mul, mul_inv_cancel₀ h1x0, add_comm] at hmul
  exact hmul

/-- Exact power-series expansion of `(1 + x) * logOneAdd x` on the open unit disc `‖x‖ < 1`:
`(1 + x) * logOneAdd x = x + ∑' n : ℕ, (-1)^n / ((n + 1) * (n + 2)) * x^(n + 2)`. -/
theorem one_add_mul_logOneAdd_eq_tsum {x : ℂ_[p]} (hx : ‖x‖ < 1) :
    (1 + x) * logOneAdd x =
      x + ∑' n : ℕ, (-1 : ℂ_[p]) ^ n / (((n + 1) * (n + 2) : ℕ) : ℂ_[p]) * x ^ (n + 2) := by
  have hs1 := hasSum_logOneAdd hx
  have hs_shift : HasSum (fun n : ℕ ↦ (-1 : ℂ_[p]) ^ (n + 1) * x ^ (n + 2) / ((n + 2 : ℕ) : ℂ_[p]))
      (logOneAdd x - x) := by
    have := (hasSum_nat_add_iff' 1).mpr hs1
    simpa only [Finset.sum_range_one, pow_zero, zero_add, pow_one, one_mul, Nat.cast_one,
      div_one] using this
  have hs2 : HasSum (fun n : ℕ ↦ (-1 : ℂ_[p]) ^ n * x ^ (n + 2) / ((n + 1 : ℕ) : ℂ_[p]))
      (x * logOneAdd x) :=
    (hs1.mul_left x).congr_fun fun n ↦ by rw [pow_succ]; ring
  have hcomb : HasSum (fun n : ℕ ↦ (-1 : ℂ_[p]) ^ n / (((n + 1) * (n + 2) : ℕ) : ℂ_[p]) *
      x ^ (n + 2)) ((logOneAdd x - x) + x * logOneAdd x) := by
    refine (hs_shift.add hs2).congr_fun fun n ↦ ?_
    have hn1 : ((n + 1 : ℕ) : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hn2 : ((n + 2 : ℕ) : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    rw [pow_succ (-1 : ℂ_[p]) n, Nat.cast_mul]
    field_simp [hn1, hn2]
    push_cast; ring
  rw [hcomb.tsum_eq]; ring

/-- Summability of the `(1 + x) * logOneAdd x` series on `‖x‖ < 1`. -/
theorem summable_one_add_mul_logOneAdd_term {x : ℂ_[p]} (hx : ‖x‖ < 1) :
    Summable (fun n : ℕ ↦ (-1 : ℂ_[p]) ^ n / (((n + 1) * (n + 2) : ℕ) : ℂ_[p]) * x ^ (n + 2)) := by
  have hs1 := summable_logOneAdd_term hx
  have hs_shift : Summable (fun n : ℕ ↦ (-1 : ℂ_[p]) ^ (n + 1) * x ^ (n + 2) /
      ((n + 2 : ℕ) : ℂ_[p])) := (summable_nat_add_iff 1).mpr hs1
  have hs2 : Summable (fun n : ℕ ↦ (-1 : ℂ_[p]) ^ n * x ^ (n + 2) / ((n + 1 : ℕ) : ℂ_[p])) :=
    (hs1.mul_left x).congr fun n ↦ by rw [pow_succ]; ring
  refine (hs_shift.add hs2).congr fun n ↦ ?_
  have hn1 : ((n + 1 : ℕ) : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hn2 : ((n + 2 : ℕ) : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [pow_succ (-1 : ℂ_[p]) n, Nat.cast_mul]
  field_simp [hn1, hn2]
  push_cast; ring

end LogOneAdd

/-! ### 2. Value group and unit-root powers in `ℂ_[p]` -/

section ValueGroupAndUnits

/-- For every nonzero `x : ℂ_[p]`, some positive power `x ^ k` has the same norm as an integer
power `p ^ m`. -/
theorem exists_pow_norm_eq_p_zpow {x : ℂ_[p]} (hx : x ≠ 0) :
    ∃ (k : ℕ) (m : ℤ), 0 < k ∧ ‖x ^ k‖ = ‖(p : ℂ_[p]) ^ m‖ := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hdense := UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p)
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.mp hdense x ‖x‖ hpos
  have hy_norm : ‖(y : ℂ_[p])‖ = ‖x‖ := by
    have hlt : ‖(y : ℂ_[p]) - x‖ < ‖x‖ := by
      rw [norm_sub_rev]; simpa only [dist_eq_norm] using hy
    rw [show (y : ℂ_[p]) = x + ((y : ℂ_[p]) - x) by abel,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le]
  have hy0 : y ≠ 0 := by
    intro h0; subst h0; simp only [PadicComplex.coe_zero, norm_zero] at hy_norm; linarith
  have hy_int : IsIntegral ℚ_[p] y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  set P := minpoly ℚ_[p] y
  set d := P.natDegree
  have hd : 0 < d := minpoly.natDegree_pos hy_int
  have hspec := spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow (K := ℚ_[p]) (L := PadicAlgCl p) y
  have hcoeff0 : P.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hy_int hy0
  have hnorm_y_pow : ‖y‖ ^ d = ‖P.coeff 0‖ := by
    rw [← PadicAlgCl.spectralNorm_eq p y, hspec, ← Real.rpow_natCast,
      ← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel (by exact_mod_cast hd.ne'), Real.rpow_one]
  refine ⟨d, (P.coeff 0).valuation, hd, ?_⟩
  rw [norm_pow, ← hy_norm, PadicComplex.norm_extends, hnorm_y_pow,
    Padic.norm_eq_zpow_neg_valuation hcoeff0, norm_zpow, PadicComplex.norm_p, inv_zpow, zpow_neg]

/-- For every `u : ℂ_[p]` with `‖u‖ = 1`, some positive power `u ^ N` lies in the open unit ball
around `1`: `‖u ^ N - 1‖ < 1`. -/
theorem exists_pow_sub_one_lt_one_of_norm_eq_one {u : ℂ_[p]} (hu : ‖u‖ = 1) :
    ∃ N : ℕ, 0 < N ∧ ‖u ^ N - 1‖ < 1 := by
  have hdense := UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p)
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.mp hdense u 1 one_pos
  have huy : ‖(y : ℂ_[p]) - u‖ < 1 := by
    rw [norm_sub_rev]; simpa only [dist_eq_norm] using hy
  have hy_norm : ‖y‖ = 1 := by
    have h1 : ‖(y : ℂ_[p])‖ = ‖u‖ := by
      rw [show (y : ℂ_[p]) = u + ((y : ℂ_[p]) - u) by abel,
        IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hu]; exact huy.ne'),
        max_eq_left (by rw [hu]; exact huy.le)]
    rw [← PadicComplex.norm_extends, h1, hu]
  set K : IntermediateField ℚ_[p] (PadicAlgCl p) := IntermediateField.adjoin ℚ_[p] {y}
  have : FiniteDimensional ℚ_[p] K :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  have : ProperSpace K := FiniteDimensional.proper ℚ_[p] K
  let yK : K := ⟨y, IntermediateField.subset_adjoin ℚ_[p] {y} (Set.mem_singleton y)⟩
  have hyK_norm : ‖yK‖ = 1 := hy_norm
  have hmem_ball : ∀ n : ℕ, yK ^ n ∈ Metric.closedBall (0 : K) 1 := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, norm_pow, hyK_norm, one_pow]
  rcases tendsto_subseq_of_bounded (Metric.isBounded_closedBall (x := (0 : K)) (r := 1)) hmem_ball
    with ⟨z, -, psi, hpsi_mono, hpsi_tendsto⟩
  obtain ⟨k, hk⟩ := Metric.cauchySeq_iff.mp hpsi_tendsto.cauchySeq 1 one_pos
  have hlt : psi k < psi (k + 1) := hpsi_mono (Nat.lt_succ_self k)
  have hdist : ‖yK ^ (psi (k + 1)) - yK ^ (psi k)‖ < 1 := by
    simpa only [Function.comp_apply, dist_eq_norm] using hk (k + 1) (Nat.le_succ k) k le_rfl
  set N : ℕ := psi (k + 1) - psi k
  have hN : 0 < N := Nat.sub_pos_of_lt hlt
  have hyK_pow : ‖yK ^ N - 1‖ < 1 := by
    have hfac : yK ^ (psi (k + 1)) - yK ^ (psi k) = yK ^ (psi k) * (yK ^ N - 1) := by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hlt.le]
    rw [hfac, norm_mul, norm_pow, hyK_norm, one_pow, one_mul] at hdist
    exact hdist
  have hy_pow : ‖((y : ℂ_[p]) ^ N) - 1‖ < 1 := by
    have : ‖y ^ N - 1‖ = ‖yK ^ N - 1‖ := rfl
    rw [show ((y : ℂ_[p]) ^ N) - 1 = ((y ^ N - 1 : PadicAlgCl p) : ℂ_[p]) by
        simp only [PadicComplex.coe_eq, map_sub, map_pow, map_one],
      PadicComplex.norm_extends, this]
    exact hyK_pow
  have hpow_diff : ‖u ^ N - (y : ℂ_[p]) ^ N‖ < 1 := by
    have htele : u ^ N - (y : ℂ_[p]) ^ N =
        (u - (y : ℂ_[p])) * ∑ i ∈ Finset.range N, u ^ i * (y : ℂ_[p]) ^ (N - 1 - i) := by
      simpa only [mul_comm] using (geom_sum₂_mul u (y : ℂ_[p]) N).symm
    rw [htele, norm_mul]
    have hsum_le : ‖∑ i ∈ Finset.range N, u ^ i * (y : ℂ_[p]) ^ (N - 1 - i)‖ ≤ 1 :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ ↦ by
        rw [norm_mul, norm_pow, norm_pow, hu, PadicComplex.norm_extends, hy_norm, one_pow, one_pow,
          mul_one]
    exact (mul_le_of_le_one_right (norm_nonneg _) hsum_le).trans_lt
      (by rwa [norm_sub_rev])
  refine ⟨N, hN, ?_⟩
  rw [show u ^ N - 1 = (u ^ N - (y : ℂ_[p]) ^ N) + ((y : ℂ_[p]) ^ N - 1) by abel]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hpow_diff hy_pow)

/-- Every nonzero `x : ℂ_[p]` admits `N > 0` and `m : ℤ` such that
`‖x ^ N * (p : ℂ_[p]) ^ (-m) - 1‖ < 1`. -/
theorem exists_pow_mul_p_zpow_sub_one_lt_one {x : ℂ_[p]} (hx : x ≠ 0) :
    ∃ (N : ℕ) (m : ℤ), 0 < N ∧ ‖x ^ N * (p : ℂ_[p]) ^ (-m) - 1‖ < 1 := by
  obtain ⟨k, m₀, hk, hnorm⟩ := exists_pow_norm_eq_p_zpow hx
  have hp0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  set u : ℂ_[p] := x ^ k * (p : ℂ_[p]) ^ (-m₀)
  have hu : ‖u‖ = 1 := by
    rw [norm_mul, hnorm, norm_zpow, norm_zpow, zpow_neg, mul_inv_cancel₀
      (zpow_ne_zero m₀ (norm_ne_zero_iff.mpr hp0))]
  obtain ⟨M, hM, hM_lt⟩ := exists_pow_sub_one_lt_one_of_norm_eq_one hu
  refine ⟨k * M, (M : ℤ) * m₀, Nat.mul_pos hk hM, ?_⟩
  have heq : u ^ M = x ^ (k * M) * (p : ℂ_[p]) ^ (-((M : ℤ) * m₀)) := by
    simp only [u, mul_pow, ← pow_mul, ← zpow_natCast ((p : ℂ_[p]) ^ (-m₀)), ← zpow_mul]
    congr 2; ring
  rwa [← heq]

end ValueGroupAndUnits

/-! ### 3. The canonical Iwasawa $p$-adic logarithm on `ℂ_[p]` -/

section IwasawaLog

/-- The canonical **Iwasawa $p$-adic logarithm** $\log_p : \mathbb{C}_p \to \mathbb{C}_p$
normalized by $\log_p(p) = 0$ (and extended by $\log_p(0) = 0$). For $x \ne 0$, choosing any
$N \ge 1$ and $m \in \mathbb{Z}$ with $\lVert x^N p^{-m} - 1 \rVert < 1$, it is given by
$\log_p(x) = N^{-1} \log(x^N p^{-m})$. -/
noncomputable def iwasawaLog (x : ℂ_[p]) : ℂ_[p] :=
  @dite _ (x = 0) (Classical.propDecidable _) (fun _ ↦ 0) fun hx ↦
    let h := exists_pow_mul_p_zpow_sub_one_lt_one hx
    ((h.choose : ℕ) : ℂ_[p])⁻¹ *
      logOneAdd (x ^ h.choose * (p : ℂ_[p]) ^ (-h.choose_spec.choose) - 1)

/-- At `0`, `iwasawaLog 0 = 0`. -/
@[simp, grind =] theorem iwasawaLog_zero : iwasawaLog (0 : ℂ_[p]) = 0 := by
  simp [iwasawaLog]

/-- Representation independence: for any `x ≠ 0`, `N > 0`, and `m : ℤ` with
`‖x ^ N * p ^ (-m) - 1‖ < 1`,
`iwasawaLog x = (N : ℂ_[p])⁻¹ * logOneAdd (x ^ N * p ^ (-m) - 1)`. -/
theorem iwasawaLog_eq_of_norm_sub_one_lt_one {x : ℂ_[p]} (hx : x ≠ 0) {N : ℕ} (hN : 0 < N)
    {m : ℤ} (h : ‖x ^ N * (p : ℂ_[p]) ^ (-m) - 1‖ < 1) :
    iwasawaLog x = (N : ℂ_[p])⁻¹ * logOneAdd (x ^ N * (p : ℂ_[p]) ^ (-m) - 1) := by
  have hp0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hlt_eq : ∀ {N₁ N₂ : ℕ} {m₁ m₂ : ℤ}, 0 < N₁ → 0 < N₂ →
      ‖x ^ N₁ * (p : ℂ_[p]) ^ (-m₁) - 1‖ < 1 → ‖x ^ N₂ * (p : ℂ_[p]) ^ (-m₂) - 1‖ < 1 →
      (N₁ : ℂ_[p])⁻¹ * logOneAdd (x ^ N₁ * (p : ℂ_[p]) ^ (-m₁) - 1) =
        (N₂ : ℂ_[p])⁻¹ * logOneAdd (x ^ N₂ * (p : ℂ_[p]) ^ (-m₂) - 1) := by
    intro N₁ N₂ m₁ m₂ hN₁ hN₂ h₁ h₂
    set u₁ := x ^ N₁ * (p : ℂ_[p]) ^ (-m₁)
    set u₂ := x ^ N₂ * (p : ℂ_[p]) ^ (-m₂)
    have hu₁_norm : ‖u₁‖ = 1 := PadicInt.norm_eq_one_of_norm_sub_one_lt_one h₁
    have hu₂_norm : ‖u₂‖ = 1 := PadicInt.norm_eq_one_of_norm_sub_one_lt_one h₂
    have hpow_norm : ∀ {K : ℕ} {r : ℤ}, ‖x ^ K * (p : ℂ_[p]) ^ (-r)‖ = 1 →
        ‖x‖ ^ K = (p : ℝ) ^ (-r) := by
      intro K r hKr
      rw [norm_mul, norm_pow, norm_zpow, PadicComplex.norm_p, inv_zpow, zpow_neg, inv_inv] at hKr
      have hp_pos : (0 : ℝ) < (p : ℝ) ^ r := zpow_pos (by exact_mod_cast hp.out.pos) r
      have := (mul_eq_one_iff_eq_inv₀ hp_pos.ne').mp hKr
      rwa [← zpow_neg] at this
    have hxN₁ := hpow_norm hu₁_norm
    have hxN₂ := hpow_norm hu₂_norm
    have hm_eq : (N₂ : ℤ) * m₁ = (N₁ : ℤ) * m₂ := by
      have h1 : (p : ℝ) ^ (-(N₂ : ℤ) * m₁) = (p : ℝ) ^ (-(N₁ : ℤ) * m₂) := by
        calc (p : ℝ) ^ (-(N₂ : ℤ) * m₁)
          _ = ((p : ℝ) ^ (-m₁)) ^ N₂ := by rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
          _ = (‖x‖ ^ N₁) ^ N₂ := by rw [hxN₁]
          _ = (‖x‖ ^ N₂) ^ N₁ := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ = ((p : ℝ) ^ (-m₂)) ^ N₁ := by rw [hxN₂]
          _ = (p : ℝ) ^ (-(N₁ : ℤ) * m₂) := by rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
      have hinj :=
        (zpow_right_strictMono₀ (by exact_mod_cast hp.out.one_lt : (1 : ℝ) < p)).injective h1
      linarith
    have hu_eq : u₁ ^ N₂ = u₂ ^ N₁ := by
      simp only [u₁, u₂, mul_pow, ← pow_mul, mul_comm N₁ N₂,
        ← zpow_natCast ((p : ℂ_[p]) ^ (-m₁)), ← zpow_natCast ((p : ℂ_[p]) ^ (-m₂)),
        ← zpow_mul]
      congr 2; linarith
    have hlog := congrArg (fun z ↦ logOneAdd (z - 1)) hu_eq
    rw [logOneAdd_pow_sub_one h₁ N₂, logOneAdd_pow_sub_one h₂ N₁] at hlog
    have hN₁0 : (N₁ : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hN₁.ne'
    have hN₂0 : (N₂ : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hN₂.ne'
    refine mul_left_cancel₀ hN₁0 (mul_left_cancel₀ hN₂0 ?_)
    calc (N₂ : ℂ_[p]) * ((N₁ : ℂ_[p]) * ((N₁ : ℂ_[p])⁻¹ * logOneAdd (u₁ - 1)))
      _ = (N₂ : ℂ_[p]) * logOneAdd (u₁ - 1) := by rw [mul_inv_cancel_left₀ hN₁0]
      _ = (N₁ : ℂ_[p]) * logOneAdd (u₂ - 1) := hlog
      _ = (N₂ : ℂ_[p]) * ((N₁ : ℂ_[p]) * ((N₂ : ℂ_[p])⁻¹ * logOneAdd (u₂ - 1))) := by
          rw [mul_left_comm (N₂ : ℂ_[p]), mul_inv_cancel_left₀ hN₂0]
  have hdef : iwasawaLog x =
      ((exists_pow_mul_p_zpow_sub_one_lt_one hx).choose : ℂ_[p])⁻¹ *
        logOneAdd (x ^ (exists_pow_mul_p_zpow_sub_one_lt_one hx).choose *
          (p : ℂ_[p]) ^ (-(exists_pow_mul_p_zpow_sub_one_lt_one hx).choose_spec.choose) - 1) := by
    simp only [iwasawaLog, hx, ↓reduceDIte]
  rw [hdef]
  exact hlt_eq (exists_pow_mul_p_zpow_sub_one_lt_one hx).choose_spec.choose_spec.1 hN
    (exists_pow_mul_p_zpow_sub_one_lt_one hx).choose_spec.choose_spec.2 h

/-- Normalization at `1`: `iwasawaLog 1 = 0`. -/
@[simp, grind =] theorem iwasawaLog_one : iwasawaLog (1 : ℂ_[p]) = 0 := by
  rw [iwasawaLog_eq_of_norm_sub_one_lt_one one_ne_zero one_pos (m := 0) (by simp)]
  simp

/-- Iwasawa normalization at `p`: `iwasawaLog (p : ℂ_[p]) = 0`. -/
@[simp, grind =] theorem iwasawaLog_p : iwasawaLog (p : ℂ_[p]) = 0 := by
  have hp0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [iwasawaLog_eq_of_norm_sub_one_lt_one hp0 one_pos (m := 1)
    (by rw [pow_one, zpow_neg_one, mul_inv_cancel₀ hp0, sub_self, norm_zero]; exact one_pos)]
  rw [pow_one, zpow_neg_one, mul_inv_cancel₀ hp0, sub_self, logOneAdd_zero, mul_zero]

/-- On the open unit ball around `1`, `iwasawaLog (1 + a) = logOneAdd a`. -/
theorem iwasawaLog_one_add {a : ℂ_[p]} (ha : ‖a‖ < 1) :
    iwasawaLog (1 + a) = logOneAdd a := by
  have h1a0 : (1 + a : ℂ_[p]) ≠ 0 :=
    PadicInt.ne_zero_of_norm_sub_one_lt_one (by simpa only [add_sub_cancel_left] using ha)
  rw [iwasawaLog_eq_of_norm_sub_one_lt_one h1a0 one_pos (m := 0) (by simpa using ha)]
  simp

/-- Multiplicativity of `PadicComplex.iwasawaLog` on `ℂ_[p]ˣ`:
for `x ≠ 0` and `y ≠ 0`, `iwasawaLog (x * y) = iwasawaLog x + iwasawaLog y`. -/
theorem iwasawaLog_mul {x y : ℂ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) :
    iwasawaLog (x * y) = iwasawaLog x + iwasawaLog y := by
  obtain ⟨N₁, m₁, hN₁, h₁⟩ := exists_pow_mul_p_zpow_sub_one_lt_one hx
  obtain ⟨N₂, m₂, hN₂, h₂⟩ := exists_pow_mul_p_zpow_sub_one_lt_one hy
  have hp0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  set u₁ := x ^ N₁ * (p : ℂ_[p]) ^ (-m₁)
  set u₂ := y ^ N₂ * (p : ℂ_[p]) ^ (-m₂)
  have hu₁ : ‖u₁ ^ N₂ - 1‖ < 1 := by
    simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one h₁ N₂
  have hu₂ : ‖u₂ ^ N₁ - 1‖ < 1 := by
    simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one h₂ N₁
  have hprod : (x * y) ^ (N₁ * N₂) * (p : ℂ_[p]) ^ (-((N₂ : ℤ) * m₁ + (N₁ : ℤ) * m₂)) =
      u₁ ^ N₂ * u₂ ^ N₁ := by
    simp only [u₁, u₂, mul_pow, ← pow_mul, ← zpow_natCast ((p : ℂ_[p]) ^ (-m₁)),
      ← zpow_natCast ((p : ℂ_[p]) ^ (-m₂)), ← zpow_mul, neg_add, zpow_add₀ hp0]
    rw [mul_comm N₂ N₁]
    have h1 : -m₁ * (N₂ : ℤ) = -((N₂ : ℤ) * m₁) := by ring
    have h2 : -m₂ * (N₁ : ℤ) = -((N₁ : ℤ) * m₂) := by ring
    rw [h1, h2]; ring
  have hlt :
      ‖(x * y) ^ (N₁ * N₂) * (p : ℂ_[p]) ^ (-((N₂ : ℤ) * m₁ + (N₁ : ℤ) * m₂)) - 1‖ < 1 := by
    rw [hprod]
    exact PadicInt.norm_mul_sub_one_lt_one hu₁ hu₂
  rw [iwasawaLog_eq_of_norm_sub_one_lt_one (mul_ne_zero hx hy) (Nat.mul_pos hN₁ hN₂) hlt,
    iwasawaLog_eq_of_norm_sub_one_lt_one hx hN₁ h₁,
    iwasawaLog_eq_of_norm_sub_one_lt_one hy hN₂ h₂, hprod]
  have halg : u₁ ^ N₂ * u₂ ^ N₁ - 1 =
      (u₁ ^ N₂ - 1) + (u₂ ^ N₁ - 1) + (u₁ ^ N₂ - 1) * (u₂ ^ N₁ - 1) := by ring
  rw [halg, logOneAdd_add_mul hu₁ hu₂, logOneAdd_pow_sub_one h₁ N₂, logOneAdd_pow_sub_one h₂ N₁]
  have hN₁0 : (N₁ : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hN₁.ne'
  have hN₂0 : (N₂ : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hN₂.ne'
  rw [Nat.cast_mul]; field_simp [hN₁0, hN₂0]; rfl

/-- Inversion law: `iwasawaLog x⁻¹ = -iwasawaLog x` for all `x : ℂ_[p]`. -/
@[simp] theorem iwasawaLog_inv (x : ℂ_[p]) : iwasawaLog x⁻¹ = -iwasawaLog x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have h := iwasawaLog_mul hx (inv_ne_zero hx)
    rw [mul_inv_cancel₀ hx, iwasawaLog_one] at h
    exact eq_neg_of_add_eq_zero_right h.symm

/-- Division law: for `x ≠ 0` and `y ≠ 0`, `iwasawaLog (x / y) = iwasawaLog x - iwasawaLog y`. -/
theorem iwasawaLog_div {x y : ℂ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) :
    iwasawaLog (x / y) = iwasawaLog x - iwasawaLog y := by
  rw [div_eq_mul_inv, iwasawaLog_mul hx (inv_ne_zero hy), iwasawaLog_inv, sub_eq_add_neg]

/-- Natural-power law: for `x ≠ 0` and `n : ℕ`, `iwasawaLog (x ^ n) = n * iwasawaLog x`. -/
theorem iwasawaLog_pow {x : ℂ_[p]} (hx : x ≠ 0) (n : ℕ) :
    iwasawaLog (x ^ n) = (n : ℂ_[p]) * iwasawaLog x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, iwasawaLog_mul (pow_ne_zero n hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

/-- Integer-power law: for `x ≠ 0` and `m : ℤ`, `iwasawaLog (x ^ m) = m * iwasawaLog x`. -/
theorem iwasawaLog_zpow {x : ℂ_[p]} (hx : x ≠ 0) (m : ℤ) :
    iwasawaLog (x ^ m) = (m : ℂ_[p]) * iwasawaLog x := by
  cases m with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast] using
      iwasawaLog_pow hx n
  | negSucc n =>
    rw [zpow_negSucc, iwasawaLog_inv, iwasawaLog_pow hx, Int.cast_negSucc]; ring

/-- Every root of unity lies in the kernel of `PadicComplex.iwasawaLog`. -/
theorem iwasawaLog_of_pow_eq_one {ζ : ℂ_[p]} {n : ℕ} (hn : 0 < n) (hζ : ζ ^ n = 1) :
    iwasawaLog ζ = 0 := by
  have hζ0 : ζ ≠ 0 := by intro h0; subst h0; rw [zero_pow hn.ne'] at hζ; exact zero_ne_one hζ
  have h := iwasawaLog_pow hζ0 n
  rw [hζ, iwasawaLog_one] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

/-- Sign invariance: `iwasawaLog (-x) = iwasawaLog x` for all `x : ℂ_[p]`. -/
@[simp] theorem iwasawaLog_neg (x : ℂ_[p]) : iwasawaLog (-x) = iwasawaLog x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hneg1 : iwasawaLog (-1 : ℂ_[p]) = 0 :=
      iwasawaLog_of_pow_eq_one (n := 2) (by decide) (by norm_num)
    rw [neg_eq_neg_one_mul, iwasawaLog_mul (neg_ne_zero.mpr one_ne_zero) hx, hneg1, zero_add]

/-- Local additive expansion: for `x ≠ 0` and `‖h‖ < ‖x‖`,
`iwasawaLog (x + h) = iwasawaLog x + logOneAdd (h / x)`. -/
theorem iwasawaLog_add_eq_add_logOneAdd {x h : ℂ_[p]} (hx : x ≠ 0) (hh : ‖h‖ < ‖x‖) :
    iwasawaLog (x + h) = iwasawaLog x + logOneAdd (h / x) := by
  have hdiv : ‖h / x‖ < 1 := by
    rw [norm_div]
    exact (div_lt_one (norm_pos_iff.mpr hx)).mpr hh
  have h1 : (1 + h / x : ℂ_[p]) ≠ 0 :=
    PadicInt.ne_zero_of_norm_sub_one_lt_one (by simpa only [add_sub_cancel_left] using hdiv)
  rw [show x + h = x * (1 + h / x) by field_simp [hx], iwasawaLog_mul hx h1,
    iwasawaLog_one_add hdiv]

/-- Continuity of `PadicComplex.iwasawaLog` on `ℂ_[p] \ {0}`. -/
theorem continuousOn_iwasawaLog : ContinuousOn (iwasawaLog (p := p)) {x : ℂ_[p] | x ≠ 0} := by
  intro x hx
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hball_mem : Metric.ball x ‖x‖ ∈ 𝓝 x := Metric.ball_mem_nhds x hpos
  have heq : (fun y : ℂ_[p] ↦ iwasawaLog x + logOneAdd ((y - x) / x)) =ᶠ[𝓝 x] iwasawaLog := by
    filter_upwards [hball_mem] with y hy
    have hlt : ‖y - x‖ < ‖x‖ := by simpa only [Metric.mem_ball, dist_eq_norm] using hy
    simpa only [add_sub_cancel] using (iwasawaLog_add_eq_add_logOneAdd hx hlt).symm
  have hlog0 : ContinuousAt (logOneAdd (p := p)) 0 :=
    continuousOn_logOneAdd.continuousAt
      ((isOpen_lt continuous_norm continuous_const).mem_nhds (by simp))
  have hlin : ContinuousAt (fun y : ℂ_[p] ↦ (y - x) / x) x :=
    (continuousAt_id.sub continuousAt_const).div_const x
  have hcomp : ContinuousAt (fun y : ℂ_[p] ↦ logOneAdd ((y - x) / x)) x := by
    have hlog0' : ContinuousAt (logOneAdd (p := p)) ((fun y : ℂ_[p] ↦ (y - x) / x) x) := by
      simpa only [sub_self, zero_div] using hlog0
    exact ContinuousAt.comp (f := fun y : ℂ_[p] ↦ (y - x) / x) (g := logOneAdd (p := p)) hlog0' hlin
  have hcont : ContinuousAt (fun y : ℂ_[p] ↦ iwasawaLog x + logOneAdd ((y - x) / x)) x :=
    continuousAt_const.add hcomp
  exact (hcont.congr heq).continuousWithinAt

/-- Exact derivative of `PadicComplex.iwasawaLog` at every nonzero `x : ℂ_[p]`:
`HasDerivAt iwasawaLog x⁻¹ x`. -/
theorem hasDerivAt_iwasawaLog {x : ℂ_[p]} (hx : x ≠ 0) :
    HasDerivAt (iwasawaLog (p := p)) x⁻¹ x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have heq : iwasawaLog =ᶠ[𝓝 x] fun y : ℂ_[p] ↦ iwasawaLog x + logOneAdd ((y - x) / x) := by
    filter_upwards [Metric.ball_mem_nhds x hpos] with y hy
    have hlt : ‖y - x‖ < ‖x‖ := by simpa only [Metric.mem_ball, dist_eq_norm] using hy
    simpa only [add_sub_cancel] using iwasawaLog_add_eq_add_logOneAdd hx hlt
  have hsub : HasDerivAt (fun y : ℂ_[p] ↦ y - x) 1 x := (hasDerivAt_id x).sub_const x
  have hlin : HasDerivAt (fun y : ℂ_[p] ↦ (y - x) / x) x⁻¹ x := by
    simpa only [one_div] using hsub.div_const x
  have hlog : HasDerivAt (logOneAdd (p := p)) (1 + (0 : ℂ_[p]))⁻¹ 0 :=
    hasDerivAt_logOneAdd (by simp)
  have h0 : (0 : ℂ_[p]) = (x - x) / x := by simp
  have hcomp1 : HasDerivAt (fun y : ℂ_[p] ↦ logOneAdd ((y - x) / x))
      ((1 + (0 : ℂ_[p]))⁻¹ * x⁻¹) x := by
    simpa only [Function.comp_def] using hlog.comp_of_eq x hlin h0
  have hcomp : HasDerivAt (fun y : ℂ_[p] ↦ iwasawaLog x + logOneAdd ((y - x) / x))
      ((1 + (0 : ℂ_[p]))⁻¹ * x⁻¹) x :=
    (hasDerivAt_const_add_iff (iwasawaLog x)).mpr hcomp1
  rw [add_zero, inv_one, one_mul] at hcomp
  exact hcomp.congr_of_eventuallyEq heq

/-- **Uniqueness of the Iwasawa $p$-adic logarithm**: any function `L : ℂ_[p] → ℂ_[p]` that is
multiplicative-to-additive on `ℂ_[p] \ {0}`, vanishes at `p`, and agrees with `logOneAdd` on
`‖a‖ < 1` coincides with `PadicComplex.iwasawaLog` on `ℂ_[p] \ {0}`. -/
theorem eq_iwasawaLog {L : ℂ_[p] → ℂ_[p]}
    (hmul : ∀ {x y : ℂ_[p]}, x ≠ 0 → y ≠ 0 → L (x * y) = L x + L y)
    (hp0 : L (p : ℂ_[p]) = 0)
    (hlocal : ∀ {a : ℂ_[p]}, ‖a‖ < 1 → L (1 + a) = logOneAdd a)
    {x : ℂ_[p]} (hx : x ≠ 0) : L x = iwasawaLog x := by
  have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hL1 : L 1 = 0 := by
    have h := hmul one_ne_zero one_ne_zero; rw [mul_one] at h; exact left_eq_add.mp h
  have hLinv : ∀ {y : ℂ_[p]}, y ≠ 0 → L y⁻¹ = -L y := fun {y} hy ↦ by
    have h := hmul hy (inv_ne_zero hy); rw [mul_inv_cancel₀ hy, hL1] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  have hLpow : ∀ {y : ℂ_[p]}, y ≠ 0 → ∀ n : ℕ, L (y ^ n) = (n : ℂ_[p]) * L y := fun {y} hy n ↦ by
    induction n with
    | zero => simp [hL1]
    | succ n ih => rw [pow_succ, hmul (pow_ne_zero n hy) hy, ih, Nat.cast_succ, add_mul, one_mul]
  have hLzpow_p : ∀ m : ℤ, L ((p : ℂ_[p]) ^ m) = 0 := fun m ↦ by
    cases m with
    | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, hLpow hp_ne, hp0, mul_zero]
    | negSucc n => rw [zpow_negSucc, hLinv (pow_ne_zero _ hp_ne), hLpow hp_ne, hp0, mul_zero,
        neg_zero]
  obtain ⟨N, m, hN, hlt⟩ := exists_pow_mul_p_zpow_sub_one_lt_one hx
  have h1 : L (x ^ N * (p : ℂ_[p]) ^ (-m)) = logOneAdd (x ^ N * (p : ℂ_[p]) ^ (-m) - 1) := by
    simpa only [add_sub_cancel] using hlocal hlt
  rw [hmul (pow_ne_zero N hx) (zpow_ne_zero (-m) hp_ne), hLpow hx N, hLzpow_p (-m), add_zero] at h1
  rw [iwasawaLog_eq_of_norm_sub_one_lt_one hx hN hlt, ← h1,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hN.ne')]

end IwasawaLog

/-! ### 4. Concrete witnesses on `ℂ_[3]` -/

section Witnesses

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Positive witness: `iwasawaLog (3 : ℂ_[3]) = 0`. -/
theorem iwasawaLog_three_padicComplex : iwasawaLog (3 : ℂ_[3]) = 0 := iwasawaLog_p

/-- Torsion-kernel witness: `iwasawaLog (-1 : ℂ_[3]) = 0`. -/
theorem iwasawaLog_neg_one_padicComplex : iwasawaLog (-1 : ℂ_[3]) = 0 := by
  rw [iwasawaLog_neg, iwasawaLog_one]

/-- Nonvanishing witness on `ℂ_[3]`: `iwasawaLog (4 : ℂ_[3]) ≠ 0` with exact norm `1 / 3`. -/
theorem iwasawaLog_four_padicComplex_ne_zero :
    iwasawaLog (4 : ℂ_[3]) ≠ 0 ∧ ‖iwasawaLog (4 : ℂ_[3])‖ = (3 : ℝ)⁻¹ := by
  have h3_norm : ‖(3 : ℂ_[3])‖ = (3 : ℝ)⁻¹ := PadicComplex.norm_p 3
  have h3_lt_r : ‖(3 : ℂ_[3])‖ < Padic.expRadius 3 := by
    rw [h3_norm]; exact Padic.inv_lt_expRadius (by decide)
  have h4 : iwasawaLog (4 : ℂ_[3]) = logOneAdd (3 : ℂ_[3]) := by
    rw [show (4 : ℂ_[3]) = 1 + 3 by norm_num]
    exact iwasawaLog_one_add (h3_lt_r.trans Padic.expRadius_lt_one)
  have hn : ‖iwasawaLog (4 : ℂ_[3])‖ = (3 : ℝ)⁻¹ := by
    rw [h4, norm_logOneAdd_eq h3_lt_r, h3_norm]
  exact ⟨norm_ne_zero_iff.mp (by rw [hn]; norm_num), hn⟩

end Witnesses

end PadicComplex
