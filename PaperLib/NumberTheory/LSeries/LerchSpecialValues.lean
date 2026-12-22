module

public import PaperLib.NumberTheory.LSeries.LerchFunctionalEquation
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Special Values of Alternating Hurwitz Zeta and Cotangent Iterated Derivatives

This module establishes special values of the alternating Hurwitz zeta function
`LerchZeta.alternatingHurwitzZeta` ($\phi(1/2, x; s)$) at nonpositive integers in terms of Euler
polynomials, proves the rational half-integer frequency evaluation
`LerchZeta.lerchPhi_one_sub_fract_div_neg_nat`, and expresses iterated derivatives of
$a \mapsto \cot(\pi a)$ in terms of `HurwitzZeta.expZeta`.

## Main declarations

- `LerchZeta.alternatingHurwitzZeta`: alternating Hurwitz zeta function $\phi(1/2, x; s)$, with
  `LerchZeta.alternatingHurwitzZeta_def`, `LerchZeta.alternatingHurwitzZeta_of_nonpos`,
  `LerchZeta.differentiable_alternatingHurwitzZeta`,
  `LerchZeta.hasSum_alternatingHurwitzZeta_of_one_lt_re`,
  `LerchZeta.tendsto_sum_alternatingHurwitzZeta_of_re_pos`, and
  `LerchZeta.alternatingHurwitzZeta_neg_nat`.
- `LerchZeta.lerchPhi_one_sub_fract_div_neg_nat`: rational half-integer frequency evaluation of
  `LerchZeta.lerchPhi` at nonpositive integers $1 - j$ ($j \ge 1$) in terms of Euler polynomials.
- `HurwitzZeta.iteratedDeriv_cot_pi_mul_eq_expZeta`: iterated derivative of $a \mapsto \cot(\pi a)$
  expressed in terms of `HurwitzZeta.expZeta`.

## References

* Yuan He, *Reciprocity formulas for certain generalized Hardy-Berndt sums*, arXiv:2401.00774
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Real Set Filter MeasureTheory intervalIntegral
open scoped Topology UpperHalfPlane Nat

namespace LerchZeta

section AlternatingHurwitzZeta

/-- The alternating Hurwitz zeta function $\zeta_E(s, x) := \phi(1/2, x; s)$, continuing
$\sum_{n=0}^{\infty} (-1)^n / (n + x)^s$ to all $s \in \mathbb{C}$ (vanishing for $x \le 0$ as
domain guard). -/
noncomputable def alternatingHurwitzZeta (s : ℂ) (x : ℝ) : ℂ :=
  lerchPhi (1 / 2) x s

/-- Definitional unfolding of `alternatingHurwitzZeta`. -/
theorem alternatingHurwitzZeta_def (s : ℂ) (x : ℝ) :
    alternatingHurwitzZeta s x = lerchPhi (1 / 2) x s := rfl

private lemma half_not_int (k : ℤ) : (1 / 2 : ℝ) ≠ k := fun hk ↦ by
  have h2z : (1 : ℤ) = 2 * k := by exact_mod_cast (by linarith : (1 : ℝ) = 2 * (k : ℝ))
  omega

/-- Domain guard: `alternatingHurwitzZeta s x = 0` whenever $x \le 0$. -/
@[simp, grind =]
theorem alternatingHurwitzZeta_of_nonpos (s : ℂ) {x : ℝ} (hx : x ≤ 0) :
    alternatingHurwitzZeta s x = 0 :=
  lerchPhi_of_nonpos (1 / 2) hx s

/-- For every $x > 0$, `s ↦ alternatingHurwitzZeta s x` is entire on $\mathbb{C}$. -/
theorem differentiable_alternatingHurwitzZeta {x : ℝ} (hx : 0 < x) :
    Differentiable ℂ (fun s ↦ alternatingHurwitzZeta s x) :=
  differentiable_lerchPhi_of_not_int half_not_int hx

private lemma exp_two_pi_I_mul_nat_half (n : ℕ) :
    Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * ((1 / 2 : ℝ) : ℂ)) = (-1 : ℂ) ^ n := by
  have h1 : Complex.exp (2 * (π : ℂ) * I * ((1 / 2 : ℝ) : ℂ)) = -1 := by
    rw [show 2 * (π : ℂ) * I * ((1 / 2 : ℝ) : ℂ) = (π : ℂ) * I by push_cast; ring,
      Complex.exp_pi_mul_I]
  rw [show 2 * (π : ℂ) * I * (n : ℂ) * ((1 / 2 : ℝ) : ℂ) =
      (n : ℂ) * (2 * (π : ℂ) * I * ((1 / 2 : ℝ) : ℂ)) by ring,
    Complex.exp_natCast_mul, h1]

/-- Dirichlet series for `alternatingHurwitzZeta` when $x > 0$ and $\mathrm{Re}(s) > 1$. -/
theorem hasSum_alternatingHurwitzZeta_of_one_lt_re {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n / ((n + x : ℝ) : ℂ) ^ s)
      (alternatingHurwitzZeta s x) := by
  refine (hasSum_lerchPhi_of_one_lt_re (1 / 2) hx hs).congr_fun fun n ↦ ?_
  rw [exp_two_pi_I_mul_nat_half]

/-- Partial-sum convergence of $\sum_{n=0}^{N-1} (-1)^n / (n + x)^s$ to `alternatingHurwitzZeta s x`
for all $x > 0$ and $\mathrm{Re}(s) > 0$. -/
theorem tendsto_sum_alternatingHurwitzZeta_of_re_pos {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n / ((n + x : ℝ) : ℂ) ^ s)
      atTop (𝓝 (alternatingHurwitzZeta s x)) := by
  rw [alternatingHurwitzZeta_def, lerchPhi_eq_lerchZeta_of_re_pos (1 / 2) x hs,
    lerchZeta_of_not_int_of_re_pos half_not_int hx hs]
  have hsum := summable_lerchAbelTerm half_not_int hx hs
  have habel : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, (-1 : ℂ) ^ n / ((n + x : ℝ) : ℂ) ^ s) =
      (∑ n ∈ Finset.range N, lerchExpSum (1 / 2) (n + 1) *
        ((((n : ℝ) + x : ℝ) : ℂ) ^ (-s) - (((n : ℝ) + 1 + x : ℝ) : ℂ) ^ (-s))) +
      lerchExpSum (1 / 2) N * (((N : ℝ) + x : ℝ) : ℂ) ^ (-s) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have hpow : (-1 : ℂ) ^ N =
          Complex.exp (2 * (π : ℂ) * I * ((1 / 2 : ℝ) : ℂ)) ^ N := by
        rw [show 2 * (π : ℂ) * I * ((1 / 2 : ℝ) : ℂ) = (π : ℂ) * I by push_cast; ring,
          Complex.exp_pi_mul_I]
      have hdiv : Complex.exp (2 * (π : ℂ) * I * ((1 / 2 : ℝ) : ℂ)) ^ N /
          ((N + x : ℝ) : ℂ) ^ s =
          Complex.exp (2 * (π : ℂ) * I * ((1 / 2 : ℝ) : ℂ)) ^ N *
            (((N : ℝ) + x : ℝ) : ℂ) ^ (-s) := by
        rw [div_eq_mul_inv, cpow_neg]
      rw [hpow, hdiv,
        show (((N + 1 : ℕ) : ℝ) + x) = (N : ℝ) + 1 + x by push_cast; ring,
        show lerchExpSum (1 / 2) (N + 1) = lerchExpSum (1 / 2) N +
          Complex.exp (2 * (π : ℂ) * I * ((1 / 2 : ℝ) : ℂ)) ^ N by
          simp [lerchExpSum_def, Finset.sum_range_succ]]
      ring
  have hbdy : Tendsto (fun N : ℕ ↦ lerchExpSum (1 / 2) N * (((N : ℝ) + x : ℝ) : ℂ) ^ (-s))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set C : ℝ := 2 / ‖1 - Complex.exp (2 * (π : ℂ) * I * ((1 / 2 : ℝ) : ℂ))‖
    have hpow_zero : Tendsto (fun N : ℕ ↦ ‖(((N : ℝ) + x : ℝ) : ℂ) ^ (-s)‖) atTop (𝓝 0) := by
      have hnorm : (fun N : ℕ ↦ ‖(((N : ℝ) + x : ℝ) : ℂ) ^ (-s)‖) =
          fun N : ℕ ↦ ((N : ℝ) + x) ^ (-s.re) := by
        ext N; rw [norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]
      rw [hnorm]
      exact (tendsto_rpow_neg_atTop hs).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      (by rw [← mul_zero C]; exact hpow_zero.const_mul C)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_lerchExpSum_le half_not_int N) (norm_nonneg _)
  simp_rw [habel]
  rw [← add_zero (∑' n : ℕ, _)]
  exact hsum.hasSum.tendsto_sum_nat.add hbdy

private lemma alternatingHurwitzZeta_add_one {x : ℝ} (hx : 0 < x) (s : ℂ) :
    alternatingHurwitzZeta s (x + 1) = (x : ℂ) ^ (-s) - alternatingHurwitzZeta s x := by
  rw [alternatingHurwitzZeta_def, alternatingHurwitzZeta_def, lerchPhi_beta_add_one (1 / 2) hx s,
    show -2 * (π : ℂ) * I * ((1 / 2 : ℝ) : ℂ) = -((π : ℂ) * I) by push_cast; ring,
    Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  ring

private lemma summable_two_mul_add_rpow_neg {x α : ℝ} (hx : 0 < x) (hα : 1 < α) :
    Summable (fun k : ℕ ↦ (2 * (k : ℝ) + x) ^ (-α)) := by
  have h1 : Summable (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ α) :=
    Real.summable_one_div_nat_rpow.mpr hα
  refine (summable_nat_add_iff 1).mp (Summable.of_nonneg_of_le
    (fun _ ↦ Real.rpow_nonneg (by positivity) _) (fun k ↦ ?_)
    ((summable_nat_add_iff 1).mpr h1))
  have hpos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  rw [Real.rpow_neg (by positivity), one_div]
  exact inv_anti₀ (Real.rpow_pos_of_pos hpos _)
    (Real.rpow_le_rpow hpos.le (by push_cast; linarith) (by linarith))

private lemma alternatingHurwitzZeta_zero_eq_half {x : ℝ} (hx : 0 < x) :
    alternatingHurwitzZeta 0 x = (1 / 2 : ℂ) := by
  have hcont : ContinuousAt (fun σ : ℝ ↦ alternatingHurwitzZeta (σ : ℂ) x) 0 :=
    ((differentiable_alternatingHurwitzZeta hx).continuous.comp
      Complex.continuous_ofReal).continuousAt
  have hlim_zero : Tendsto (fun σ : ℝ ↦ 2 * alternatingHurwitzZeta (σ : ℂ) x)
      (𝓝[>] 0) (𝓝 (2 * alternatingHurwitzZeta 0 x)) := by
    simpa using (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).const_mul (2 : ℂ)
  have hlim_one : Tendsto (fun σ : ℝ ↦ 2 * alternatingHurwitzZeta (σ : ℂ) x) (𝓝[>] 0) (𝓝 1) := by
    have hval : ∀ {σ : ℝ}, 0 < σ → σ < 1 →
        ‖2 * alternatingHurwitzZeta (σ : ℂ) x - 1‖ ≤
          |(x : ℝ) ^ (-σ) - 1| +
            σ * (σ + 1) * ∑' k : ℕ, ((2 * (k : ℝ) + x) ^ (-(σ + 2))) := fun {σ} hσ0 hσ1 ↦ by
      have hσC : 0 < (σ : ℂ).re := by simpa using hσ0
      have hconv := tendsto_sum_alternatingHurwitzZeta_of_re_pos hx hσC
      have heven : Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.range (2 * K),
          (-1 : ℂ) ^ n / ((n + x : ℝ) : ℂ) ^ (σ : ℂ)) atTop
          (𝓝 (alternatingHurwitzZeta (σ : ℂ) x)) :=
        hconv.comp (tendsto_atTop_mono (fun K ↦ Nat.le_mul_of_pos_left K two_pos) tendsto_id)
      have hodd : Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.range (2 * K + 1),
          (-1 : ℂ) ^ n / ((n + x : ℝ) : ℂ) ^ (σ : ℂ)) atTop
          (𝓝 (alternatingHurwitzZeta (σ : ℂ) x)) :=
        hconv.comp (tendsto_atTop_mono (fun K : ℕ ↦ show K ≤ 2 * K + 1 by omega) tendsto_id)
      have hsum_add : Tendsto (fun K : ℕ ↦
          (∑ n ∈ Finset.range (2 * K), (-1 : ℂ) ^ n / ((n + x : ℝ) : ℂ) ^ (σ : ℂ)) +
          (∑ n ∈ Finset.range (2 * K + 1), (-1 : ℂ) ^ n / ((n + x : ℝ) : ℂ) ^ (σ : ℂ))) atTop
          (𝓝 (2 * alternatingHurwitzZeta (σ : ℂ) x)) := by
        rw [two_mul]; exact heven.add hodd
      let d2 : ℕ → ℂ := fun k ↦
        (((2 * (k : ℝ) + x : ℝ) : ℂ) ^ (-(σ : ℂ)) -
          2 * (((2 * (k : ℝ) + 1 + x : ℝ) : ℂ) ^ (-(σ : ℂ))) +
          (((2 * (k : ℝ) + 2 + x : ℝ) : ℂ) ^ (-(σ : ℂ))))
      have hid : ∀ K : ℕ,
          (∑ n ∈ Finset.range (2 * K), (-1 : ℂ) ^ n / ((n + x : ℝ) : ℂ) ^ (σ : ℂ)) +
          (∑ n ∈ Finset.range (2 * K + 1), (-1 : ℂ) ^ n / ((n + x : ℝ) : ℂ) ^ (σ : ℂ)) =
          (x : ℂ) ^ (-(σ : ℂ)) + ∑ k ∈ Finset.range K, d2 k := by
        intro K
        induction K with
        | zero => simp [one_div, cpow_neg]
        | succ K ih =>
          have hlhs1 : ∑ n ∈ Finset.range (2 * (K + 1)),
              (-1 : ℂ) ^ n / ((n + x : ℝ) : ℂ) ^ (σ : ℂ) =
              (∑ n ∈ Finset.range (2 * K), (-1 : ℂ) ^ n / ((n + x : ℝ) : ℂ) ^ (σ : ℂ)) +
                (-1 : ℂ) ^ (2 * K) / (((2 * K : ℕ) + x : ℝ) : ℂ) ^ (σ : ℂ) +
                (-1 : ℂ) ^ (2 * K + 1) / (((2 * K + 1 : ℕ) + x : ℝ) : ℂ) ^ (σ : ℂ) := by
            rw [show 2 * (K + 1) = 2 * K + 2 by omega,
              Finset.sum_range_succ, Finset.sum_range_succ]
          have hlhs2 : ∑ n ∈ Finset.range (2 * (K + 1) + 1),
              (-1 : ℂ) ^ n / ((n + x : ℝ) : ℂ) ^ (σ : ℂ) =
              (∑ n ∈ Finset.range (2 * K + 1), (-1 : ℂ) ^ n / ((n + x : ℝ) : ℂ) ^ (σ : ℂ)) +
                (-1 : ℂ) ^ (2 * K + 1) / (((2 * K + 1 : ℕ) + x : ℝ) : ℂ) ^ (σ : ℂ) +
                (-1 : ℂ) ^ (2 * K + 2) / (((2 * K + 2 : ℕ) + x : ℝ) : ℂ) ^ (σ : ℂ) := by
            rw [show 2 * (K + 1) + 1 = (2 * K + 1) + 2 by omega,
              Finset.sum_range_succ, Finset.sum_range_succ]
          rw [hlhs1, hlhs2, Finset.sum_range_succ (f := d2)]
          have ht0 : (-1 : ℂ) ^ (2 * K) / (((2 * K : ℕ) + x : ℝ) : ℂ) ^ (σ : ℂ) =
              (((2 * (K : ℝ) + x : ℝ) : ℂ) ^ (-(σ : ℂ))) := by
            rw [Even.neg_one_pow ⟨K, by omega⟩, one_div, ← cpow_neg]; push_cast; rfl
          have ht1 : (-1 : ℂ) ^ (2 * K + 1) / (((2 * K + 1 : ℕ) + x : ℝ) : ℂ) ^ (σ : ℂ) =
              -(((2 * (K : ℝ) + 1 + x : ℝ) : ℂ) ^ (-(σ : ℂ))) := by
            rw [Odd.neg_one_pow ⟨K, by omega⟩, neg_div, one_div, ← cpow_neg]; push_cast; rfl
          have ht2 : (-1 : ℂ) ^ (2 * K + 2) / (((2 * K + 2 : ℕ) + x : ℝ) : ℂ) ^ (σ : ℂ) =
              (((2 * (K : ℝ) + 2 + x : ℝ) : ℂ) ^ (-(σ : ℂ))) := by
            rw [Even.neg_one_pow ⟨K + 1, by omega⟩, one_div, ← cpow_neg]; push_cast; rfl
          rw [ht0, ht1, ht2]
          dsimp only [d2]
          linear_combination ih
      have hd2_bound : ∀ k : ℕ, ‖d2 k‖ ≤ σ * (σ + 1) * (2 * (k : ℝ) + x) ^ (-(σ + 2)) := by
        intro k
        set y : ℝ := 2 * (k : ℝ) + x
        have hy : 0 < y := by positivity
        have hdiff1 := ofReal_cpow_neg_sub_add_one hy (σ : ℂ)
        have hdiff2 := ofReal_cpow_neg_sub_add_one (show 0 < y + 1 by linarith) (σ : ℂ)
        have hd2_eq : d2 k = ((y : ℂ) ^ (-(σ : ℂ)) - ((y + 1 : ℝ) : ℂ) ^ (-(σ : ℂ))) -
            (((y + 1 : ℝ) : ℂ) ^ (-(σ : ℂ)) - ((y + 1 + 1 : ℝ) : ℂ) ^ (-(σ : ℂ))) := by
          dsimp only [d2]
          rw [show (2 * (k : ℝ) + x : ℝ) = y from rfl,
            show (2 * (k : ℝ) + 1 + x : ℝ) = y + 1 by dsimp only [y]; ring,
            show (2 * (k : ℝ) + 2 + x : ℝ) = y + 1 + 1 by dsimp only [y]; ring]
          ring
        rw [hd2_eq, hdiff1, hdiff2, ← mul_sub]
        have hshift_int : (∫ u : ℝ in (y + 1)..(y + 1 + 1), (u : ℂ) ^ (-((σ : ℂ) + 1))) =
            ∫ u : ℝ in y..(y + 1), ((u + 1 : ℝ) : ℂ) ^ (-((σ : ℂ) + 1)) := by
          simpa only [ofReal_add, ofReal_one] using
            (integral_comp_add_right (fun u : ℝ ↦ (u : ℂ) ^ (-((σ : ℂ) + 1))) (1 : ℝ)
              (a := y) (b := y + 1)).symm
        have hcont1 : ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ (-((σ : ℂ) + 1))) (uIcc y (y + 1)) := by
          refine ContinuousOn.cpow continuous_ofReal.continuousOn continuousOn_const fun u hu ↦ ?_
          rw [uIcc_of_le (by linarith)] at hu
          exact Or.inl (by simp; linarith [hu.1])
        have hcont2 : ContinuousOn (fun u : ℝ ↦ ((u + 1 : ℝ) : ℂ) ^ (-((σ : ℂ) + 1)))
            (uIcc y (y + 1)) := by
          refine ContinuousOn.cpow
            (continuous_ofReal.comp (continuous_id.add continuous_const)).continuousOn
            continuousOn_const fun u hu ↦ ?_
          rw [uIcc_of_le (by linarith)] at hu
          exact Or.inl (by simp; linarith [hu.1])
        rw [hshift_int, ← integral_sub hcont1.intervalIntegrable hcont2.intervalIntegrable,
          norm_mul, Complex.norm_of_nonneg hσ0.le]
        have hint_le : ‖∫ u : ℝ in y..(y + 1),
            ((u : ℂ) ^ (-((σ : ℂ) + 1)) - ((u + 1 : ℝ) : ℂ) ^ (-((σ : ℂ) + 1)))‖ ≤
            ∫ u : ℝ in y..(y + 1),
              ‖(u : ℂ) ^ (-((σ : ℂ) + 1)) - ((u + 1 : ℝ) : ℂ) ^ (-((σ : ℂ) + 1))‖ :=
          norm_integral_le_integral_norm (by linarith)
        have hpt : ∀ u ∈ Icc y (y + 1),
            ‖(u : ℂ) ^ (-((σ : ℂ) + 1)) - ((u + 1 : ℝ) : ℂ) ^ (-((σ : ℂ) + 1))‖ ≤
              (σ + 1) * y ^ (-(σ + 2)) := fun u hu ↦ by
          have hu_pos : 0 < u := hy.trans_le hu.1
          have h1 := norm_ofReal_cpow_neg_sub_add_one_le hu_pos
            (show 0 < ((σ : ℂ) + 1).re by simp; linarith)
          have hnorm_s1 : ‖(σ : ℂ) + 1‖ = σ + 1 := by
            rw [show (σ : ℂ) + 1 = ((σ + 1 : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_of_nonneg (by linarith)]
          rw [hnorm_s1, add_re, ofReal_re, one_re] at h1
          have hpow_le : u ^ (-(σ + 1 + 1)) ≤ y ^ (-(σ + 1 + 1)) := by
            rw [Real.rpow_neg hu_pos.le, Real.rpow_neg hy.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hy _)
              (Real.rpow_le_rpow hy.le hu.1 (by linarith))
          refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
          simpa [add_assoc, one_add_one_eq_two] using hpow_le
        have hconst_int : (∫ u : ℝ in y..(y + 1),
            ‖(u : ℂ) ^ (-((σ : ℂ) + 1)) - ((u + 1 : ℝ) : ℂ) ^ (-((σ : ℂ) + 1))‖) ≤
            ∫ _ : ℝ in y..(y + 1), (σ + 1) * y ^ (-(σ + 2)) := by
          refine integral_mono_on (by linarith) (hcont1.sub hcont2).norm.intervalIntegrable
            intervalIntegrable_const fun u hu ↦ hpt u hu
        have hfinal : (∫ _ : ℝ in y..(y + 1), (σ + 1) * y ^ (-(σ + 2))) =
            (σ + 1) * y ^ (-(σ + 2)) := by simp
        calc σ * ‖∫ u : ℝ in y..(y + 1),
              ((u : ℂ) ^ (-((σ : ℂ) + 1)) - ((u + 1 : ℝ) : ℂ) ^ (-((σ : ℂ) + 1)))‖
            ≤ σ * ((σ + 1) * y ^ (-(σ + 2))) :=
              mul_le_mul_of_nonneg_left (hint_le.trans (hconst_int.trans_eq hfinal)) hσ0.le
          _ = σ * (σ + 1) * y ^ (-(σ + 2)) := by ring
      have hbase : Summable (fun k : ℕ ↦ (2 * (k : ℝ) + x) ^ (-(σ + 2))) :=
        summable_two_mul_add_rpow_neg hx (by linarith)
      have hsum_d2 : Summable d2 :=
        Summable.of_norm_bounded (hbase.mul_left (σ * (σ + 1))) hd2_bound
      have hlim_sum : Tendsto (fun K : ℕ ↦ (x : ℂ) ^ (-(σ : ℂ)) + ∑ k ∈ Finset.range K, d2 k)
          atTop (𝓝 ((x : ℂ) ^ (-(σ : ℂ)) + ∑' k : ℕ, d2 k)) :=
        tendsto_const_nhds.add hsum_d2.hasSum.tendsto_sum_nat
      simp_rw [hid] at hsum_add
      have h2eq : 2 * alternatingHurwitzZeta (σ : ℂ) x =
          (x : ℂ) ^ (-(σ : ℂ)) + ∑' k : ℕ, d2 k :=
        tendsto_nhds_unique hsum_add hlim_sum
      rw [h2eq, show (x : ℂ) ^ (-(σ : ℂ)) + (∑' k : ℕ, d2 k) - 1 =
          ((x : ℂ) ^ (-(σ : ℂ)) - 1) + ∑' k : ℕ, d2 k by ring]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [← ofReal_neg, ← ofReal_cpow hx.le, ← ofReal_one, ← ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs]
      · refine (norm_tsum_le_tsum_norm hsum_d2.norm).trans ?_
        have hbound_sum := hsum_d2.norm.tsum_le_tsum hd2_bound (hbase.mul_left (σ * (σ + 1)))
        simpa [tsum_mul_left] using hbound_sum
    have hupper : Tendsto (fun σ : ℝ ↦
        |(x : ℝ) ^ (-σ) - 1| + σ * (σ + 1) * ∑' k : ℕ, ((2 * (k : ℝ) + x) ^ (-(σ + 2))))
        (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun σ : ℝ ↦ |(x : ℝ) ^ (-σ) - 1|) (𝓝[>] 0) (𝓝 0) := by
        have hcont_pow : ContinuousAt (fun σ : ℝ ↦ |(x : ℝ) ^ (-σ) - 1|) 0 :=
          continuous_abs.continuousAt.comp
            (((Real.continuousAt_const_rpow hx.ne').comp continuous_neg.continuousAt).sub
              continuousAt_const)
        simpa using hcont_pow.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun σ : ℝ ↦ σ * (σ + 1) * ∑' k : ℕ, ((2 * (k : ℝ) + x) ^ (-(σ + 2))))
          (𝓝[>] 0) (𝓝 0) := by
        have hsum_R : ∀ σ : ℝ, Summable (fun k : ℕ ↦
            if k = 0 then x ^ (-(σ + 2)) else (2 * (k : ℝ)) ^ (-2 : ℝ)) := fun σ ↦ by
          have h1 : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (2 : ℝ)) :=
            (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr one_lt_two)
          refine (summable_nat_add_iff 1).mp (Summable.of_nonneg_of_le
            (fun k ↦ by rw [ite_eq_right (Nat.succ_ne_zero k)]; positivity)
            (fun k ↦ ?_) h1)
          rw [ite_eq_right (Nat.succ_ne_zero k), Real.rpow_neg (by positivity), one_div]
          have hkpos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
          exact inv_anti₀ (Real.rpow_pos_of_pos hkpos _)
            (Real.rpow_le_rpow hkpos.le (by linarith) zero_le_two)
        have hle_sum : ∀ {σ : ℝ}, 0 < σ → σ < 1 →
            σ * (σ + 1) * ∑' k : ℕ, ((2 * (k : ℝ) + x) ^ (-(σ + 2))) ≤
              σ * 2 * ∑' k : ℕ, (if k = 0 then x ^ (-(σ + 2)) else (2 * (k : ℝ)) ^ (-2 : ℝ)) := by
          intro σ hσ0 hσ1
          have hsum_L : Summable (fun k : ℕ ↦ (2 * (k : ℝ) + x) ^ (-(σ + 2))) :=
            summable_two_mul_add_rpow_neg hx (by linarith)
          refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hσ0.le) ?_
            (tsum_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _) (by positivity)
          refine hsum_L.tsum_le_tsum (fun k ↦ ?_) (hsum_R σ)
          by_cases hk0 : k = 0
          · subst hk0; simp
          · rw [ite_eq_right hk0]
            have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
            have h2k_ge : (1 : ℝ) ≤ 2 * (k : ℝ) := by
              have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
              linarith
            have hbase_le : 2 * (k : ℝ) ≤ 2 * (k : ℝ) + x := by linarith
            calc (2 * (k : ℝ) + x) ^ (-(σ + 2))
                ≤ (2 * (k : ℝ)) ^ (-(σ + 2)) := by
                  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
                  exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
                    (Real.rpow_le_rpow (by positivity) hbase_le (by linarith))
              _ ≤ (2 * (k : ℝ)) ^ (-2 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le h2k_ge (by linarith)
        have hbound_ev : ∀ᶠ σ : ℝ in 𝓝[>] 0,
            ‖σ * (σ + 1) * ∑' k : ℕ, ((2 * (k : ℝ) + x) ^ (-(σ + 2)))‖ ≤
              σ * 2 * (x ^ (-(σ + 2)) + ∑' k : ℕ, (2 * ((k + 1 : ℕ) : ℝ)) ^ (-2 : ℝ)) := by
          filter_upwards [Ioo_mem_nhdsGT (zero_lt_one)] with σ ⟨hσ0, hσ1⟩
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hσ0.le (by linarith))
            (tsum_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _))]
          refine (hle_sum hσ0 hσ1).trans_eq ?_
          congr 1
          rw [(hsum_R σ).tsum_eq_zero_add]
          simp only [ite_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
        have hzero : Tendsto (fun σ : ℝ ↦
            σ * 2 * (x ^ (-(σ + 2)) + ∑' k : ℕ, (2 * ((k + 1 : ℕ) : ℝ)) ^ (-2 : ℝ)))
            (𝓝[>] 0) (𝓝 0) := by
          have hc : ContinuousAt (fun σ : ℝ ↦
              σ * 2 * (x ^ (-(σ + 2)) + ∑' k : ℕ, (2 * ((k + 1 : ℕ) : ℝ)) ^ (-2 : ℝ))) 0 :=
            ((continuousAt_id.mul continuousAt_const).mul
              (((Real.continuousAt_const_rpow hx.ne').comp
                (continuous_neg.comp (continuous_id.add continuous_const)).continuousAt).add
                continuousAt_const))
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        exact squeeze_zero_norm' hbound_ev hzero
      simpa using h1.add h2
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hupper
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with σ ⟨hσ0, hσ1⟩
    exact hval hσ0 hσ1
  have heq : 2 * alternatingHurwitzZeta 0 x = 1 := tendsto_nhds_unique hlim_zero hlim_one
  linear_combination (1 / 2 : ℂ) * heq

private lemma alternatingHurwitzZeta_neg_nat_Ioc (j : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    alternatingHurwitzZeta (-(j : ℂ)) x = (1 / 2 : ℂ) * (eulerFun j x : ℂ) := by
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj
  · simp [alternatingHurwitzZeta_zero_eq_half hx0]
  · have h_agree : ∀ z : ℂ, 1 < z.re →
        alternatingHurwitzZeta z x =
          (2 : ℂ) ^ (-z) *
            (HurwitzZeta.hurwitzZeta ((x / 2 : ℝ) : UnitAddCircle) z -
              HurwitzZeta.hurwitzZeta (((x + 1) / 2 : ℝ) : UnitAddCircle) z) := fun z hz ↦ by
      have h1 := hasSum_alternatingHurwitzZeta_of_one_lt_re hx0 hz
      have h2 := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re
        (a := x / 2) ⟨by linarith, by linarith⟩ hz
      have h3 := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re
        (a := (x + 1) / 2) ⟨by linarith, by linarith⟩ hz
      have h2nz : (2 : ℂ) ^ z ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
      have he : HasSum (fun m : ℕ ↦ (-1 : ℂ) ^ (2 * m) / (((2 * m : ℕ) + x : ℝ) : ℂ) ^ z)
          ((2 : ℂ) ^ (-z) * HurwitzZeta.hurwitzZeta ((x / 2 : ℝ) : UnitAddCircle) z) := by
        refine (h2.mul_left ((2 : ℂ) ^ (-z))).congr_fun fun m ↦ ?_
        have hpow0 : (-1 : ℂ) ^ (2 * m) = 1 := Even.neg_one_pow ⟨m, by omega⟩
        have hmul0 : ((((2 * m : ℕ) + x : ℝ) : ℝ) : ℂ) ^ z =
            (2 : ℂ) ^ z * ((m : ℂ) + ((x / 2 : ℝ) : ℂ)) ^ z := by
          rw [show (((2 * m : ℕ) + x : ℝ) : ℝ) = (2 : ℝ) * ((m : ℝ) + x / 2) by push_cast; ring,
            ofReal_mul, ofReal_mul_cpow zero_le_two]
          push_cast; rfl
        rw [hpow0, hmul0, cpow_neg]
        field_simp [h2nz]
      have ho : HasSum (fun m : ℕ ↦ (-1 : ℂ) ^ (2 * m + 1) / (((2 * m + 1 : ℕ) + x : ℝ) : ℂ) ^ z)
          (-((2 : ℂ) ^ (-z) *
            HurwitzZeta.hurwitzZeta (((x + 1) / 2 : ℝ) : UnitAddCircle) z)) := by
        refine (h3.mul_left ((2 : ℂ) ^ (-z))).neg.congr_fun fun m ↦ ?_
        have hpow1 : (-1 : ℂ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, by omega⟩
        have hmul1 : ((((2 * m + 1 : ℕ) + x : ℝ) : ℝ) : ℂ) ^ z =
            (2 : ℂ) ^ z * ((m : ℂ) + (((x + 1) / 2 : ℝ) : ℂ)) ^ z := by
          rw [show (((2 * m + 1 : ℕ) + x : ℝ) : ℝ) = (2 : ℝ) * ((m : ℝ) + (x + 1) / 2) by
              push_cast; ring,
            ofReal_mul, ofReal_mul_cpow zero_le_two]
          push_cast; rfl
        rw [hpow1, hmul1, cpow_neg]
        field_simp [h2nz]
      rw [mul_sub, sub_eq_add_neg]
      exact h1.unique (he.even_add_odd ho)
    have ha1 : AnalyticOnNhd ℂ (fun z ↦ alternatingHurwitzZeta z x) Set.univ :=
      (differentiable_alternatingHurwitzZeta hx0).differentiableOn.analyticOnNhd isOpen_univ
    have ha2 : AnalyticOnNhd ℂ (fun z ↦ (2 : ℂ) ^ (-z) *
        (HurwitzZeta.hurwitzZeta ((x / 2 : ℝ) : UnitAddCircle) z -
          HurwitzZeta.hurwitzZeta (((x + 1) / 2 : ℝ) : UnitAddCircle) z)) Set.univ := by
      have hcp : Differentiable ℂ (fun z : ℂ ↦ (2 : ℂ) ^ (-z)) := by
        simp_rw [cpow_def_of_ne_zero (two_ne_zero' ℂ)]
        exact (differentiable_id.neg.const_mul _).cexp
      have hhz := HurwitzZeta.differentiable_hurwitzZeta_sub_hurwitzZeta
        ((x / 2 : ℝ) : UnitAddCircle) (((x + 1) / 2 : ℝ) : UnitAddCircle)
      exact (hcp.mul hhz).differentiableOn.analyticOnNhd isOpen_univ
    have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ),
        alternatingHurwitzZeta z x =
          (2 : ℂ) ^ (-z) *
            (HurwitzZeta.hurwitzZeta ((x / 2 : ℝ) : UnitAddCircle) z -
              HurwitzZeta.hurwitzZeta (((x + 1) / 2 : ℝ) : UnitAddCircle) z) := by
      refine (eventually_nhdsWithin_of_eventually_nhds ?_).frequently
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by simp : (1 : ℝ) < (2 : ℂ).re)] with z hz
      exact h_agree z hz
    have h_all := ha1.eqOn_of_preconnected_of_frequently_eq ha2 isPreconnected_univ
      (mem_univ (2 : ℂ)) hfreq (mem_univ (-(j : ℂ)))
    dsimp only at h_all
    have hv1 := HurwitzZeta.hurwitzZeta_neg_nat (k := j) (x := x / 2) hj.ne'
      ⟨by linarith, by linarith⟩
    have hv2 := HurwitzZeta.hurwitzZeta_neg_nat (k := j) (x := (x + 1) / 2) hj.ne'
      ⟨by linarith, by linarith⟩
    rw [h_all, neg_neg, hv1, hv2, cpow_natCast]
    have hb_eq : ∀ y : ℝ,
        (((Polynomial.bernoulli (j + 1)).map (algebraMap ℚ ℂ)).eval (y : ℂ)) =
          (bernoulliFun (j + 1) y : ℂ) := fun y ↦ by
      rw [Polynomial.eval_map_algebraMap, ← ofReal_bernoulliFun_eq_aeval]
    rw [hb_eq (x / 2), hb_eq ((x + 1) / 2), eulerFun_eq_bernoulliFun]
    have hdup := bernoulliFun_duplication (j + 1) x
    have hdupC : (2 : ℂ) ^ (j + 1) * ((bernoulliFun (j + 1) (x / 2) : ℂ) +
        (bernoulliFun (j + 1) ((x + 1) / 2) : ℂ)) =
        2 * (bernoulliFun (j + 1) x : ℂ) := by exact_mod_cast hdup
    push_cast
    have hj1 : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    field_simp [hj1]
    rw [pow_succ (2 : ℂ) j] at hdupC
    linear_combination (1 / 2 : ℂ) * hdupC

/-- Evaluation of `alternatingHurwitzZeta` at nonpositive integers in terms of `eulerFun`:
for all $j \in \mathbb{N}$ and $x > 0$,
$\zeta_E(-j, x) = \frac{1}{2} E_j(x)$. -/
theorem alternatingHurwitzZeta_neg_nat (j : ℕ) {x : ℝ} (hx : 0 < x) :
    alternatingHurwitzZeta (-(j : ℂ)) x = (1 / 2 : ℂ) * (eulerFun j x : ℂ) := by
  set m : ℕ := Nat.ceil (x - 1)
  set x₀ : ℝ := x - (m : ℝ)
  have hx₀ : x₀ ∈ Ioc (0 : ℝ) 1 := by
    refine ⟨?_, by linarith [Nat.le_ceil (x - 1)]⟩
    by_cases hle : x ≤ 1
    · dsimp only [x₀, m]
      rw [Nat.ceil_eq_zero.mpr (by linarith : x - 1 ≤ 0), Nat.cast_zero, sub_zero]
      exact hx
    · push Not at hle; linarith [Nat.ceil_lt_add_one (show 0 ≤ x - 1 by linarith)]
  have hx_eq : x = x₀ + (m : ℝ) := by dsimp only [x₀]; ring
  rw [hx_eq]
  clear hx_eq hx
  induction m with
  | zero => simpa using alternatingHurwitzZeta_neg_nat_Ioc j hx₀.1 hx₀.2
  | succ m ih =>
    have hx0m : 0 < x₀ + (m : ℝ) :=
      lt_of_lt_of_le hx₀.1 (le_add_of_nonneg_right (Nat.cast_nonneg m))
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, alternatingHurwitzZeta_add_one hx0m, ih,
      neg_neg, cpow_natCast]
    have heuler := eulerFun_add_one_add j (x₀ + (m : ℝ))
    have heulerC : (eulerFun j (x₀ + (m : ℝ) + 1) : ℂ) + (eulerFun j (x₀ + (m : ℝ)) : ℂ) =
        2 * ((x₀ + (m : ℝ) : ℝ) : ℂ) ^ j := by exact_mod_cast heuler
    push_cast at heulerC ⊢
    linear_combination -(1 / 2 : ℂ) * heulerC

/-- Rational half-integer frequency identity at nonpositive integers $1 - j$ ($j \ge 1$) in terms
of Euler polynomials `eulerFun`: for $b, r \in \mathbb{Z}$ with $b \neq 0$ and $x > 0$,
$$\phi\!\left(1 - \left\{\frac{r}{b} - \frac{1}{2b}\right\}, x; 1 - j\right)
  = \frac{1}{2 |b|^{1 - j}} \sum_{l=0}^{|b|-1}
    \exp\!\left(-\frac{2\pi i l r}{b} + \frac{\pi i l}{b}\right)
    E_{j-1}\!\left(\frac{l + x}{|b|}\right).$$ -/
theorem lerchPhi_one_sub_fract_div_neg_nat {j : ℕ} (hj : 0 < j) {b : ℤ} (hb : b ≠ 0) (r : ℤ)
    {x : ℝ} (hx : 0 < x) :
    lerchPhi (1 - Int.fract ((r : ℝ) / (b : ℝ) - 1 / (2 * (b : ℝ)))) x (1 - (j : ℂ)) =
      1 / (2 * ((|(b : ℝ)| : ℝ) : ℂ) ^ (1 - (j : ℤ))) *
        ∑ l ∈ Finset.range b.natAbs,
          Complex.exp (-2 * (π : ℂ) * I * (l : ℂ) * (r : ℂ) / (b : ℂ) +
              (π : ℂ) * I * (l : ℂ) / (b : ℂ)) *
            (eulerFun (j - 1) (((l : ℝ) + x) / |(b : ℝ)|) : ℂ) := by
  let θ : ℝ := (r : ℝ) / (b : ℝ) - 1 / (2 * (b : ℝ))
  let α : ℝ := 1 - Int.fract θ
  have hα_eq : α = -θ + ((1 + ⌊θ⌋ : ℤ) : ℝ) := by
    dsimp only [α]
    rw [Int.fract]; push_cast; ring
  have hθ_not_int : ∀ k : ℤ, (-θ) ≠ k := fun k hk ↦ by
    have h2b : (2 : ℤ) * b ≠ 0 := mul_ne_zero two_ne_zero hb
    have hnum : -((2 * r - 1 : ℤ) : ℝ) = (2 * b * k : ℤ) := by
      have hk' : -((r : ℝ) / (b : ℝ) - 1 / (2 * (b : ℝ))) = (k : ℝ) := hk
      have hbR : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
      push_cast; field_simp [hbR] at hk' ⊢; linarith
    have hZ : -(2 * r - 1) = 2 * (b * k) := by
      have hZ0 : -(2 * r - 1) = 2 * b * k := by exact_mod_cast hnum
      linarith
    omega
  have hα_not_int : ∀ k : ℤ, α ≠ k := fun k hk ↦ by
    rw [hα_eq] at hk
    exact hθ_not_int (k - (1 + ⌊θ⌋)) (by push_cast at hk ⊢; linarith)
  have hper : ∀ s : ℂ, lerchPhi α x s = lerchPhi (-θ) x s := fun s ↦ by
    rw [hα_eq, lerchPhi_add_intCast]
  let rhs : ℂ → ℂ := fun s ↦
    (((|(b : ℝ)| : ℝ) : ℂ) ^ (-s)) *
      ∑ l ∈ Finset.range b.natAbs,
        Complex.exp (-2 * (π : ℂ) * I * (l : ℂ) * (r : ℂ) / (b : ℂ) +
            (π : ℂ) * I * (l : ℂ) / (b : ℂ)) *
          alternatingHurwitzZeta s (((l : ℝ) + x) / |(b : ℝ)|)
  have hbabs_pos : (0 : ℝ) < |(b : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hb)
  have h_agree : ∀ s : ℂ, 1 < s.re → lerchPhi (-θ) x s = rhs s := fun s hs ↦ by
    have hN : 0 < b.natAbs := Int.natAbs_pos.mpr hb
    have : NeZero b.natAbs := ⟨hN.ne'⟩
    have hbabs_eq : (|(b : ℝ)| : ℝ) = (b.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
    have hsum_blocks : HasSum (fun m : ℕ ↦
        ∑ l : Fin b.natAbs,
          Complex.exp (2 * (π : ℂ) * I * ((m * b.natAbs + (l : ℕ) : ℕ) : ℂ) * ((-θ : ℝ) : ℂ)) /
            (((m * b.natAbs + (l : ℕ) : ℕ) + x : ℝ) : ℂ) ^ s) (lerchPhi (-θ) x s) :=
      (hasSum_lerchPhi_of_one_lt_re (-θ) hx hs).sum_fin_mul_add_nat b.natAbs
    have hterm : ∀ l : Fin b.natAbs,
        HasSum (fun m : ℕ ↦
          Complex.exp (2 * (π : ℂ) * I * ((m * b.natAbs + (l : ℕ) : ℕ) : ℂ) *
              ((-θ : ℝ) : ℂ)) /
            (((m * b.natAbs + (l : ℕ) : ℕ) + x : ℝ) : ℂ) ^ s)
          ((((|(b : ℝ)| : ℝ) : ℂ) ^ (-s)) *
            (Complex.exp (-2 * (π : ℂ) * I * ((l : ℕ) : ℂ) * (r : ℂ) / (b : ℂ) +
                (π : ℂ) * I * ((l : ℕ) : ℂ) / (b : ℂ)) *
              alternatingHurwitzZeta s ((((l : ℕ) : ℝ) + x) / |(b : ℝ)|))) := fun l ↦ by
      have hlx_pos : 0 < (((l : ℕ) : ℝ) + x) / |(b : ℝ)| := by positivity
      have h_alt := hasSum_alternatingHurwitzZeta_of_one_lt_re hlx_pos hs
      have h_alt_mul := h_alt.mul_left ((((|(b : ℝ)| : ℝ) : ℂ) ^ (-s)) *
        Complex.exp (-2 * (π : ℂ) * I * ((l : ℕ) : ℂ) * (r : ℂ) / (b : ℂ) +
          (π : ℂ) * I * ((l : ℕ) : ℂ) / (b : ℂ)))
      rw [← mul_assoc]
      refine h_alt_mul.congr_fun fun m ↦ ?_
      have hbC : (b : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hb
      have hpow_m : (-1 : ℂ) ^ m = Complex.exp (2 * (π : ℂ) * I * ((m * b.natAbs : ℕ) : ℂ) *
          ((-θ : ℝ) : ℂ)) := by
        have hsign : (b.natAbs : ℂ) / (b : ℂ) = 1 ∨ (b.natAbs : ℂ) / (b : ℂ) = -1 := by
          rcases le_or_gt 0 b with hb0 | hb0
          · left
            have : (b.natAbs : ℤ) = b := Int.natAbs_of_nonneg hb0
            rw [← Int.cast_natCast, this, div_self hbC]
          · right
            have : (b.natAbs : ℤ) = -b := Int.ofNat_natAbs_of_nonpos hb0.le
            rw [← Int.cast_natCast, this, Int.cast_neg, neg_div, div_self hbC]
        rcases hsign with h1 | h1
        · have harg : 2 * (π : ℂ) * I * ((m * b.natAbs : ℕ) : ℂ) * ((-θ : ℝ) : ℂ) =
              (m : ℂ) * ((π : ℂ) * I) + (((-m * r : ℤ) : ℂ) * (2 * (π : ℂ) * I)) := by
            dsimp only [θ]; push_cast
            have hbb : (b.natAbs : ℂ) = (b : ℂ) := (div_eq_one_iff_eq hbC).mp h1
            rw [hbb]; field_simp [hbC]; ring
          rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
            Complex.exp_natCast_mul, Complex.exp_pi_mul_I]
        · have harg : 2 * (π : ℂ) * I * ((m * b.natAbs : ℕ) : ℂ) * ((-θ : ℝ) : ℂ) =
              (m : ℂ) * ((π : ℂ) * I) + (((m * (r - 1) : ℤ) : ℂ) * (2 * (π : ℂ) * I)) := by
            dsimp only [θ]; push_cast
            have hbb : (b.natAbs : ℂ) = -(b : ℂ) := by
              linear_combination (div_eq_iff hbC).mp h1
            rw [hbb]; field_simp [hbC]; ring
          rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
            Complex.exp_natCast_mul, Complex.exp_pi_mul_I]
      have hexp_l : Complex.exp (-2 * (π : ℂ) * I * ((l : ℕ) : ℂ) * (r : ℂ) / (b : ℂ) +
          (π : ℂ) * I * ((l : ℕ) : ℂ) / (b : ℂ)) =
          Complex.exp (2 * (π : ℂ) * I * ((l : ℕ) : ℂ) * ((-θ : ℝ) : ℂ)) := by
        congr 1; dsimp only [θ]; push_cast; field_simp [hbC]; ring
      have hden : (((|(b : ℝ)| : ℝ) : ℂ) ^ s) *
          ((((m : ℝ) + (((l : ℕ) : ℝ) + x) / |(b : ℝ)| : ℝ) : ℂ) ^ s) =
          (((m * b.natAbs + (l : ℕ) : ℕ) + x : ℝ) : ℂ) ^ s := by
        rw [← ofReal_mul_cpow hbabs_pos.le, ← ofReal_mul, hbabs_eq]
        congr 2
        push_cast
        have hbnz : (b.natAbs : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        field_simp [hbnz]; ring
      rw [hpow_m, hexp_l, cpow_neg]
      exact (calc
        ((((|(b : ℝ)| : ℝ) : ℂ) ^ s)⁻¹ *
            Complex.exp (2 * (π : ℂ) * I * ((l : ℕ) : ℂ) * ((-θ : ℝ) : ℂ))) *
            (Complex.exp (2 * (π : ℂ) * I * ((m * b.natAbs : ℕ) : ℂ) * ((-θ : ℝ) : ℂ)) /
              (((m : ℝ) + (((l : ℕ) : ℝ) + x) / |(b : ℝ)| : ℝ) : ℂ) ^ s)
          = (Complex.exp (2 * (π : ℂ) * I * ((m * b.natAbs : ℕ) : ℂ) * ((-θ : ℝ) : ℂ)) *
              Complex.exp (2 * (π : ℂ) * I * ((l : ℕ) : ℂ) * ((-θ : ℝ) : ℂ))) /
            ((((|(b : ℝ)| : ℝ) : ℂ) ^ s) *
              ((((m : ℝ) + (((l : ℕ) : ℝ) + x) / |(b : ℝ)| : ℝ) : ℂ) ^ s)) := by ring
        _ = _ := by
            rw [← Complex.exp_add, hden,
              show 2 * (π : ℂ) * I * ((m * b.natAbs : ℕ) : ℂ) * ((-θ : ℝ) : ℂ) +
                2 * (π : ℂ) * I * ((l : ℕ) : ℂ) * ((-θ : ℝ) : ℂ) =
                2 * (π : ℂ) * I * ((m * b.natAbs + (l : ℕ) : ℕ) : ℂ) * ((-θ : ℝ) : ℂ) by
                push_cast; ring]).symm
    have hsum_rhs := hasSum_sum (s := Finset.univ) (fun l _ ↦ hterm l)
    rw [hsum_blocks.unique hsum_rhs]
    dsimp only [rhs]
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  have ha1 : AnalyticOnNhd ℂ (fun s ↦ lerchPhi (-θ) x s) Set.univ :=
    (differentiable_lerchPhi_of_not_int hθ_not_int hx).differentiableOn.analyticOnNhd isOpen_univ
  have ha2 : AnalyticOnNhd ℂ rhs Set.univ := by
    have hdiff : Differentiable ℂ rhs := by
      have hcp : Differentiable ℂ (fun s : ℂ ↦ ((|(b : ℝ)| : ℝ) : ℂ) ^ (-s)) := by
        simp_rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hbabs_pos.ne')]
        exact (differentiable_id.neg.const_mul _).cexp
      refine hcp.mul (Differentiable.fun_sum fun l _ ↦ ?_)
      exact (differentiable_alternatingHurwitzZeta (by positivity)).const_mul _
    exact hdiff.differentiableOn.analyticOnNhd isOpen_univ
  have hfreq : ∃ᶠ s in 𝓝[≠] (2 : ℂ), lerchPhi (-θ) x s = rhs s := by
    refine (eventually_nhdsWithin_of_eventually_nhds ?_).frequently
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simp : (1 : ℝ) < (2 : ℂ).re)] with s hs
    exact h_agree s hs
  have h_all := ha1.eqOn_of_preconnected_of_frequently_eq ha2 isPreconnected_univ
    (mem_univ (2 : ℂ)) hfreq (mem_univ (1 - (j : ℂ)))
  dsimp only at h_all
  rw [hper (1 - (j : ℂ)), h_all]
  dsimp only [rhs]
  have h1j : (1 - (j : ℂ)) = -((j - 1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub hj, Nat.cast_one]; ring
  have h1jZ : -(1 - (j : ℂ)) = (((j : ℤ) - 1 : ℤ) : ℂ) := by push_cast; ring
  have hpow_eq : ((|(b : ℝ)| : ℝ) : ℂ) ^ (-(1 - (j : ℂ))) =
      1 / ((|(b : ℝ)| : ℝ) : ℂ) ^ (1 - (j : ℤ)) := by
    rw [h1jZ, cpow_intCast, show ((j : ℤ) - 1) = -(1 - (j : ℤ)) by ring, zpow_neg, one_div]
  rw [hpow_eq, Finset.mul_sum]
  rw [show (1 / (2 * ((|(b : ℝ)| : ℝ) : ℂ) ^ (1 - (j : ℤ)))) =
      (1 / ((|(b : ℝ)| : ℝ) : ℂ) ^ (1 - (j : ℤ))) * (1 / 2) by ring, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [h1j, alternatingHurwitzZeta_neg_nat (j - 1) (by positivity)]
  ring

end AlternatingHurwitzZeta

end LerchZeta

section CotangentIteratedDeriv

namespace HurwitzZeta

private lemma periodic_cot_pi : Function.Periodic (fun a : ℝ ↦ Real.cot (Real.pi * a)) 1 := by
  intro a
  dsimp only
  rw [mul_add, mul_one, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
    Real.cos_add_pi, Real.sin_add_pi, neg_div_neg_eq]

private lemma iteratedDeriv_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {T : ℝ} (hf : Function.Periodic f T) (k : ℕ) :
    Function.Periodic (iteratedDeriv k f) T := by
  intro x
  have h1 : iteratedDeriv k (fun y ↦ f (y + T)) x = iteratedDeriv k f (x + T) := by
    rw [iteratedDeriv_comp_add_const]
  have h2 : (fun y ↦ f (y + T)) = f := funext hf
  rw [← h1, h2]

private lemma ofReal_mem_integerComplement {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    (u : ℂ) ∈ integerComplement := by
  rintro ⟨k, hk⟩
  have hkR : (k : ℝ) = u := by exact_mod_cast hk
  rcases le_or_gt k 0 with hk0 | hk0
  · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
    linarith
  · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
    linarith

private lemma cot_pi_eq_two_mul_hurwitzZetaOdd {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    ((Real.cot (Real.pi * u) : ℝ) : ℂ) = 2 / (π : ℂ) * hurwitzZetaOdd (u : UnitAddCircle) 1 := by
  let f : ℕ → ℂ → ℂ := fun m s ↦
    1 / (((m : ℝ) + 1 + u : ℝ) : ℂ) ^ s - 1 / (((m : ℝ) + 1 - u : ℝ) : ℂ) ^ s
  have hodd_gt : ∀ {σ : ℝ}, 1 < σ →
      2 * hurwitzZetaOdd (u : UnitAddCircle) (σ : ℂ) =
        1 / (u : ℂ) ^ (σ : ℂ) + ∑' m : ℕ, f m (σ : ℂ) := fun {σ} hσ ↦ by
    have hs : 1 < (σ : ℂ).re := by simpa using hσ
    have h_pos := hasSum_hurwitzZeta_of_one_lt_re ⟨hu0.le, hu1.le⟩ hs
    have h_pos_shift : HasSum (fun m : ℕ ↦ 1 / (((m : ℝ) + 1 + u : ℝ) : ℂ) ^ (σ : ℂ))
        (hurwitzZeta (u : UnitAddCircle) (σ : ℂ) - 1 / (u : ℂ) ^ (σ : ℂ)) := by
      refine ((hasSum_nat_add_iff' 1).mpr h_pos).congr_fun (fun m ↦ ?_) |>.trans_eq ?_
      · push_cast; ring_nf
      · simp
    have hcoe_neg : ((1 - u : ℝ) : UnitAddCircle) = -(u : UnitAddCircle) := by
      rw [sub_eq_add_neg, AddCircle.coe_add, AddCircle.coe_period, zero_add,
        QuotientAddGroup.mk_neg]
    have h_neg : HasSum (fun m : ℕ ↦ 1 / (((m : ℝ) + 1 - u : ℝ) : ℂ) ^ (σ : ℂ))
        (hurwitzZeta (-(u : UnitAddCircle)) (σ : ℂ)) := by
      rw [← hcoe_neg]
      refine (hasSum_hurwitzZeta_of_one_lt_re (a := 1 - u)
        ⟨by linarith, by linarith⟩ hs).congr_fun fun m ↦ ?_
      push_cast; ring_nf
    have h_sub := (h_pos_shift.sub h_neg).tsum_eq
    rw [hurwitzZetaOdd_eq]
    dsimp only [f]
    linear_combination -h_sub
  have hcont : ContinuousAt (fun σ : ℝ ↦ 2 * hurwitzZetaOdd (u : UnitAddCircle) (σ : ℂ)) 1 :=
    (((differentiable_hurwitzZetaOdd _).continuous.const_mul 2).comp
      Complex.continuous_ofReal).continuousAt
  have hlim_lhs : Tendsto (fun σ : ℝ ↦ 2 * hurwitzZetaOdd (u : UnitAddCircle) (σ : ℂ))
      (𝓝[>] 1) (𝓝 (2 * hurwitzZetaOdd (u : UnitAddCircle) 1)) := by
    simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 1))
  have hlim_series : Tendsto (fun σ : ℝ ↦
      1 / (u : ℂ) ^ (σ : ℂ) + ∑' m : ℕ, f m (σ : ℂ)) (𝓝[>] 1)
      (𝓝 (1 / (u : ℂ) ^ (1 : ℂ) + ∑' m : ℕ, f m 1)) := by
    have hu_nz : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu0.ne'
    have h1 : Tendsto (fun σ : ℝ ↦ 1 / (u : ℂ) ^ (σ : ℂ)) (𝓝[>] 1)
        (𝓝 (1 / (u : ℂ) ^ (1 : ℂ))) := by
      have hc : ContinuousAt (fun σ : ℝ ↦ 1 / (u : ℂ) ^ (σ : ℂ)) 1 :=
        continuousAt_const.div
          ((continuousAt_const_cpow hu_nz).comp Complex.continuous_ofReal.continuousAt)
          (cpow_ne_zero_iff.mpr (Or.inl hu_nz))
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun σ : ℝ ↦ ∑' m : ℕ, f m (σ : ℂ)) (𝓝[>] 1) (𝓝 (∑' m : ℕ, f m 1)) := by
      let M : ℕ → ℝ := fun m ↦ 4 / ((m : ℝ) + 1 - u) ^ 2
      have hM : Summable M := by
        have hbase : Summable (fun m : ℕ ↦ 4 * ((1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2)) :=
          ((summable_nat_add_iff 1).mpr
            (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left 4
        refine (summable_nat_add_iff 1).mp (Summable.of_nonneg_of_le
          (fun m ↦ by dsimp only [M]; positivity) (fun m ↦ ?_) hbase)
        dsimp only [M]
        rw [div_eq_mul_one_div]
        gcongr
        push_cast; linarith
      refine tendsto_tsum_of_dominated_convergence hM (fun m ↦ ?_) ?_
      · have hm1 : (((m : ℝ) + 1 + u : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
        have hm2 : (((m : ℝ) + 1 - u : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
        have hc : ContinuousAt (fun σ : ℝ ↦ f m (σ : ℂ)) 1 :=
          (continuousAt_const.div
            ((continuousAt_const_cpow hm1).comp Complex.continuous_ofReal.continuousAt)
            (cpow_ne_zero_iff.mpr (Or.inl hm1))).sub
          (continuousAt_const.div
            ((continuousAt_const_cpow hm2).comp Complex.continuous_ofReal.continuousAt)
            (cpow_ne_zero_iff.mpr (Or.inl hm2)))
        exact hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT one_lt_two] with σ ⟨hσ1, hσ2⟩ m
        set x₁ : ℝ := (m : ℝ) + 1 + u
        set x₂ : ℝ := (m : ℝ) + 1 - u
        have hx₂ : 0 < x₂ := by dsimp only [x₂]; linarith
        have hx₂_lt : x₂ < x₁ := by dsimp only [x₁, x₂]; linarith
        have hx₁ : 0 < x₁ := hx₂.trans hx₂_lt
        have hf_real : f m (σ : ℂ) = ((x₁ ^ (-σ) - x₂ ^ (-σ) : ℝ) : ℂ) := by
          dsimp only [f, x₁, x₂]
          rw [one_div, one_div, ← cpow_neg, ← cpow_neg, ← ofReal_neg,
            ← ofReal_cpow hx₁.le, ← ofReal_cpow hx₂.le, ofReal_sub]
        have hle_pow : x₁ ^ (-σ) ≤ x₂ ^ (-σ) := by
          rw [Real.rpow_neg hx₁.le, Real.rpow_neg hx₂.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hx₂ _)
            (Real.rpow_le_rpow hx₂.le hx₂_lt.le (by linarith))
        rw [hf_real, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr hle_pow)]
        have hM_eq : M m = 4 * x₂ ^ (-2 : ℝ) := by
          dsimp only [M, x₂]
          rw [Real.rpow_neg hx₂.le, Real.rpow_two, div_eq_mul_inv]
        rw [hM_eq]
        by_cases hx2_le1 : x₂ ≤ 1
        · have hp1 : 0 < x₁ ^ (-σ) := Real.rpow_pos_of_pos hx₁ _
          have hp2 : x₂ ^ (-σ) ≤ x₂ ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hx₂ hx2_le1 (by linarith)
          have hp3 : 0 ≤ x₂ ^ (-2 : ℝ) := Real.rpow_nonneg hx₂.le _
          linarith
        · push Not at hx2_le1
          have h0_not_mem : (0 : ℝ) ∉ uIcc x₂ x₁ := by
            rw [uIcc_of_le hx₂_lt.le]
            intro hm; linarith [hm.1]
          have hint_eq : x₂ ^ (-σ) - x₁ ^ (-σ) =
              σ * ∫ t : ℝ in x₂..x₁, t ^ (-(σ + 1)) := by
            rw [integral_rpow (Or.inr ⟨by linarith, h0_not_mem⟩),
              show -(σ + 1) + 1 = -σ by ring]
            have hσ_nz : -σ ≠ 0 := by linarith
            field_simp [hσ_nz]; ring
          have hcont_t : ContinuousOn (fun t : ℝ ↦ t ^ (-(σ + 1))) (uIcc x₂ x₁) := by
            refine continuousOn_id.rpow_const fun t ht ↦ Or.inl ?_
            rw [uIcc_of_le hx₂_lt.le] at ht
            dsimp only [id]
            linarith [ht.1]
          have hint_le : (∫ t : ℝ in x₂..x₁, t ^ (-(σ + 1))) ≤
              ∫ _ : ℝ in x₂..x₁, x₂ ^ (-2 : ℝ) := by
            refine integral_mono_on hx₂_lt.le hcont_t.intervalIntegrable
              intervalIntegrable_const fun t ht ↦ ?_
            have ht_pos : 0 < t := hx₂.trans_le ht.1
            calc t ^ (-(σ + 1))
                ≤ x₂ ^ (-(σ + 1)) := by
                  rw [Real.rpow_neg ht_pos.le, Real.rpow_neg hx₂.le]
                  exact inv_anti₀ (Real.rpow_pos_of_pos hx₂ _)
                    (Real.rpow_le_rpow hx₂.le ht.1 (by linarith))
              _ ≤ x₂ ^ (-2 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hx2_le1.le (by linarith)
          have hconst : (∫ _ : ℝ in x₂..x₁, x₂ ^ (-2 : ℝ)) = (x₁ - x₂) * x₂ ^ (-2 : ℝ) := by
            simp [smul_eq_mul]
          have hlen : x₁ - x₂ ≤ 2 := by dsimp only [x₁, x₂]; linarith
          calc x₂ ^ (-σ) - x₁ ^ (-σ)
              ≤ σ * ((x₁ - x₂) * x₂ ^ (-2 : ℝ)) := by
                rw [hint_eq]
                exact mul_le_mul_of_nonneg_left (hint_le.trans_eq hconst) (by linarith)
            _ = (σ * (x₁ - x₂)) * x₂ ^ (-2 : ℝ) := by ring
            _ ≤ 4 * x₂ ^ (-2 : ℝ) := by
                refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx₂.le _)
                nlinarith
    exact h1.add h2
  have hlim_eq : Tendsto (fun σ : ℝ ↦ 2 * hurwitzZetaOdd (u : UnitAddCircle) (σ : ℂ))
      (𝓝[>] 1) (𝓝 (1 / (u : ℂ) ^ (1 : ℂ) + ∑' m : ℕ, f m 1)) :=
    hlim_series.congr' (by
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      exact (hodd_gt hσ).symm)
  have hodd_one := tendsto_nhds_unique hlim_lhs hlim_eq
  have hcot := cot_series_rep' (ofReal_mem_integerComplement hu0 hu1)
  have htsum_eq : (∑' m : ℕ, f m 1) =
      ∑' m : ℕ, (1 / ((u : ℂ) - ((m : ℂ) + 1)) + 1 / ((u : ℂ) + ((m : ℂ) + 1))) := by
    refine tsum_congr fun m ↦ ?_
    dsimp only [f]
    rw [cpow_one, cpow_one]
    push_cast
    rw [show (u : ℂ) - ((m : ℂ) + 1) = -((m : ℂ) + 1 - (u : ℂ)) by ring, div_neg]
    ring
  rw [cpow_one, htsum_eq, ← hcot] at hodd_one
  have hpi_nz : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [Complex.ofReal_cot, ofReal_mul]
  field_simp [hpi_nz]
  linear_combination -hodd_one

private lemma differentiableOn_iteratedDeriv_pi_mul_cot (n : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv n (fun z : ℂ ↦ (π : ℂ) * Complex.cot ((π : ℂ) * z)))
      integerComplement := by
  have hcd : ContDiffOn ℂ (n + 1 : ℕ)
      (fun z : ℂ ↦ (π : ℂ) * Complex.cot ((π : ℂ) * z)) integerComplement := by
    simp_rw [Complex.cot]
    exact contDiffOn_const.mul
      (((Complex.contDiff_cos.comp (contDiff_const.mul contDiff_id)).contDiffOn).div
        ((Complex.contDiff_sin.comp (contDiff_const.mul contDiff_id)).contDiffOn)
        fun x hx ↦ sin_pi_mul_ne_zero hx)
  exact (hcd.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr n.lt_succ_self)
    Complex.isOpen_compl_range_intCast.uniqueDiffOn).congr fun z hz ↦
    (iteratedDerivWithin_of_isOpen Complex.isOpen_compl_range_intCast hz).symm

private lemma iteratedDeriv_pi_mul_ofReal_cot {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (m : ℕ) :
    iteratedDeriv m (fun a : ℝ ↦ (π : ℂ) * (Real.cot (Real.pi * a) : ℂ)) u =
      iteratedDeriv m (fun z : ℂ ↦ (π : ℂ) * Complex.cot ((π : ℂ) * z)) (u : ℂ) := by
  let F : ℂ → ℂ := fun z ↦ (π : ℂ) * Complex.cot ((π : ℂ) * z)
  have hfn : (fun a : ℝ ↦ (π : ℂ) * (Real.cot (Real.pi * a) : ℂ)) = fun a : ℝ ↦ F (a : ℂ) := by
    ext a
    simp [F, Complex.ofReal_cot]
  rw [hfn]
  suffices h : ∀ n : ℕ, ∀ a : ℝ, (a : ℂ) ∈ integerComplement →
      iteratedDeriv n (fun b : ℝ ↦ F (b : ℂ)) a = iteratedDeriv n F (a : ℂ) from
    h m u (ofReal_mem_integerComplement hu0 hu1)
  intro n
  induction n with
  | zero => intro a _; simp
  | succ n ih =>
    intro a ha
    have hdF : HasDerivAt (iteratedDeriv n F) (iteratedDeriv (n + 1) F (a : ℂ)) (a : ℂ) := by
      rw [iteratedDeriv_succ]
      exact ((differentiableOn_iteratedDeriv_pi_mul_cot n).differentiableAt
        (Complex.isOpen_compl_range_intCast.mem_nhds ha)).hasDerivAt
    have hV : Complex.ofReal ⁻¹' integerComplement ∈ 𝓝 a :=
      (Complex.isOpen_compl_range_intCast.preimage Complex.continuous_ofReal).mem_nhds ha
    have hev : iteratedDeriv n (fun b : ℝ ↦ F (b : ℂ)) =ᶠ[𝓝 a]
        fun b : ℝ ↦ iteratedDeriv n F (b : ℂ) := by
      filter_upwards [hV] with b hb
      exact ih b hb
    rw [iteratedDeriv_succ]
    exact (hdF.comp_ofReal.congr_of_eventuallyEq hev).deriv

private lemma iteratedDeriv_pi_mul_cot_eq_tsum {k : ℕ} (hk : 1 ≤ k) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) :
    iteratedDeriv k (fun a : ℝ ↦ (π : ℂ) * (Real.cot (Real.pi * a) : ℂ)) u =
      (-1 : ℂ) ^ k * (k ! : ℂ) * ∑' n : ℤ, 1 / ((u : ℂ) + (n : ℂ)) ^ (k + 1) := by
  rw [iteratedDeriv_pi_mul_ofReal_cot hu0 hu1 k]
  let F : ℂ → ℂ := fun z ↦ (π : ℂ) * Complex.cot ((π : ℂ) * z)
  let z : ℝ → ℂ := fun ε ↦ (u : ℂ) + I * (ε : ℂ)
  have hz_cont : Continuous z :=
    continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
  have hu_mem : (u : ℂ) ∈ integerComplement := ofReal_mem_integerComplement hu0 hu1
  have hF_contAt : ContinuousAt (iteratedDeriv k F) (u : ℂ) :=
    ((differentiableOn_iteratedDeriv_pi_mul_cot k).differentiableAt
      (Complex.isOpen_compl_range_intCast.mem_nhds hu_mem)).continuousAt
  have hlim_lhs : Tendsto (fun ε : ℝ ↦ iteratedDeriv k F (z ε)) (𝓝[>] 0)
      (𝓝 (iteratedDeriv k F (u : ℂ))) := by
    have hz0 : z 0 = (u : ℂ) := by simp [z]
    rw [← hz0] at hF_contAt ⊢
    exact (hF_contAt.comp hz_cont.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have h_uhp : ∀ {ε : ℝ}, 0 < ε →
      iteratedDeriv k F (z ε) =
        (-1 : ℂ) ^ k * (k ! : ℂ) * ∑' n : ℤ, 1 / (z ε + (n : ℂ)) ^ (k + 1) := fun {ε} hε ↦ by
    have hz_mem : z ε ∈ UpperHalfPlane.upperHalfPlaneSet := by
      simp [UpperHalfPlane.upperHalfPlaneSet, z, hε]
    rw [← iteratedDerivWithin_of_isOpen UpperHalfPlane.isOpen_upperHalfPlaneSet hz_mem]
    exact iteratedDerivWithin_cot_pi_mul_eq_mul_tsum_div_pow hk hz_mem
  have hlim_tsum : Tendsto (fun ε : ℝ ↦ ∑' n : ℤ, 1 / (z ε + (n : ℂ)) ^ (k + 1)) (𝓝[>] 0)
      (𝓝 (∑' n : ℤ, 1 / ((u : ℂ) + (n : ℂ)) ^ (k + 1))) := by
    let bound : ℤ → ℝ := fun n ↦ 1 / |(n : ℝ) + u| ^ (k + 1)
    have hbound_sum : Summable bound := by
      have h1 := (summable_one_div_int_add_rpow u ((k + 1 : ℕ) : ℝ)).mpr
        (by exact_mod_cast Nat.lt_succ_of_le hk)
      exact h1.congr fun n ↦ by dsimp only [bound]; rw [Real.rpow_natCast]
    refine tendsto_tsum_of_dominated_convergence hbound_sum (fun n ↦ ?_) ?_
    · have hun_nz : (u : ℂ) + (n : ℂ) ≠ 0 := integerComplement_add_ne_zero hu_mem n
      have hc : ContinuousAt (fun ε : ℝ ↦ 1 / (z ε + (n : ℂ)) ^ (k + 1)) 0 := by
        refine continuousAt_const.div (((hz_cont.add continuous_const).pow (k + 1)).continuousAt) ?_
        simpa [z] using pow_ne_zero (k + 1) hun_nz
      have hz0 : z 0 + (n : ℂ) = (u : ℂ) + (n : ℂ) := by simp [z]
      rw [← hz0]
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    · refine Eventually.of_forall fun ε n ↦ ?_
      have hun_R_nz : (n : ℝ) + u ≠ 0 := by
        intro h
        exact integerComplement_add_ne_zero hu_mem n
          (by exact_mod_cast (by linarith : u + (n : ℝ) = 0))
      have habs_pos : 0 < |(n : ℝ) + u| := abs_pos.mpr hun_R_nz
      have hre_le : |(n : ℝ) + u| ≤ ‖z ε + (n : ℂ)‖ := by
        have hre : (z ε + (n : ℂ)).re = (n : ℝ) + u := by simp [z, add_comm]
        rw [← hre]
        exact Complex.abs_re_le_norm _
      rw [norm_div, norm_one, norm_pow]
      dsimp only [bound]
      exact one_div_le_one_div_of_le (pow_pos habs_pos (k + 1))
        (pow_le_pow_left₀ habs_pos.le hre_le (k + 1))
  have hlim_rhs : Tendsto
      (fun ε : ℝ ↦ (-1 : ℂ) ^ k * (k ! : ℂ) * ∑' n : ℤ, 1 / (z ε + (n : ℂ)) ^ (k + 1))
      (𝓝[>] 0) (𝓝 ((-1 : ℂ) ^ k * (k ! : ℂ) * ∑' n : ℤ, 1 / ((u : ℂ) + (n : ℂ)) ^ (k + 1))) :=
    hlim_tsum.const_mul _
  exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (h_uhp hε).symm))

/-- Iterated derivative of $a \mapsto \cot(\pi a)$ at $u \in \mathbb{R} \setminus \mathbb{Z}$
in terms of `HurwitzZeta.expZeta`: for every integer $j \ge 1$ and $u \in \mathbb{R}$ with
$\forall k : \mathbb{Z},\, u \ne k$,
$$\left.\frac{d^{j-1}}{da^{j-1}} \cot(\pi a)\right|_{a = u}
  = \frac{\delta_{1, j}}{i} + 2^j \pi^{j-1} i^{j-2}\,\mathrm{expZeta}(u + \mathbb{Z}, 1 - j).$$ -/
theorem iteratedDeriv_cot_pi_mul_eq_expZeta {j : ℕ} (hj : 0 < j) {u : ℝ}
    (hu : ∀ k : ℤ, u ≠ k) :
    ((iteratedDeriv (j - 1) (fun a : ℝ ↦ Real.cot (Real.pi * a)) u : ℝ) : ℂ) =
      (if j = 1 then (1 : ℂ) else 0) / I +
        (2 : ℂ) ^ j * (Real.pi : ℂ) ^ (j - 1) * I ^ ((j : ℤ) - 2) *
          expZeta (u : UnitAddCircle) (1 - (j : ℂ)) := by
  have hsin_nz : Real.sin (Real.pi * u) ≠ 0 := by
    intro h0
    rcases Real.sin_eq_zero_iff.mp h0 with ⟨k, hk⟩
    exact hu k (mul_left_cancel₀ Real.pi_ne_zero (by linarith))
  have hcd_real : ContDiffAt ℝ (j - 1) (fun a : ℝ ↦ Real.cot (Real.pi * a)) u := by
    have h_eq : (fun a : ℝ ↦ Real.cot (Real.pi * a)) =
        fun a : ℝ ↦ Real.cos (Real.pi * a) / Real.sin (Real.pi * a) := by
      ext a; exact Real.cot_eq_cos_div_sin (Real.pi * a)
    rw [h_eq]
    exact ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).contDiffAt).div
      ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).contDiffAt) hsin_nz
  have hcast_lhs :
      ((iteratedDeriv (j - 1) (fun a : ℝ ↦ Real.cot (Real.pi * a)) u : ℝ) : ℂ) =
        iteratedDeriv (j - 1) (fun a : ℝ ↦ (Real.cot (Real.pi * a) : ℂ)) u := by
    have hsmul := iteratedDeriv_smul_const hcd_real (1 : ℂ)
    simpa [Complex.real_smul] using hsmul.symm
  rw [hcast_lhs]
  set u₀ : ℝ := Int.fract u
  have hu0 : 0 < u₀ := by
    rcases eq_or_lt_of_le (Int.fract_nonneg u) with h0 | hpos
    · exfalso
      rcases Int.fract_eq_zero_iff.mp h0.symm with ⟨k, hk⟩
      exact hu k hk.symm
    · exact hpos
  have hu1 : u₀ < 1 := Int.fract_lt_one u
  have hper_cotC : Function.Periodic (fun a : ℝ ↦ (Real.cot (Real.pi * a) : ℂ)) 1 := fun a ↦
    congrArg Complex.ofReal (periodic_cot_pi a)
  have hper_lhs : iteratedDeriv (j - 1) (fun a : ℝ ↦ (Real.cot (Real.pi * a) : ℂ)) u =
      iteratedDeriv (j - 1) (fun a : ℝ ↦ (Real.cot (Real.pi * a) : ℂ)) u₀ := by
    have hper := (iteratedDeriv_periodic hper_cotC (j - 1)).int_mul ⌊u⌋ u₀
    rw [mul_one, Int.fract_add_floor] at hper
    exact hper
  have hper_rhs : (u₀ : UnitAddCircle) = (u : UnitAddCircle) := AddCircle.coe_fract u
  rw [hper_lhs, ← hper_rhs]
  have hpi_nz : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with rfl | hj2
  · simp only [Nat.sub_self, iteratedDeriv_zero, ↓reduceIte, pow_one, pow_zero, mul_one,
      Nat.cast_one, sub_self]
    rw [cot_pi_eq_two_mul_hurwitzZetaOdd hu0 hu1, expZeta, cosZeta_apply_zero]
    have hs1 : ∀ n : ℕ, (1 : ℂ) ≠ -(n : ℂ) := fun n hn ↦ by
      have hre := congrArg Complex.re hn
      simp only [one_re, neg_re, natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hsin0 := sinZeta_one_sub (u₀ : UnitAddCircle) hs1
    rw [sub_self, cpow_neg_one, Complex.Gamma_one, mul_one,
      show (π : ℂ) * 1 / 2 = ((π / 2 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_sin, Real.sin_pi_div_two, ofReal_one, mul_one] at hsin0
    rw [hsin0, show ((1 : ℤ) - 2 : ℤ) = -1 by omega, zpow_neg_one, inv_I, div_I]
    field_simp [hpi_nz]
    ring_nf
    rw [I_sq]
    ring
  · set k : ℕ := j - 1
    have hk : 1 ≤ k := by omega
    have hj_eq : j = k + 1 := by omega
    rw [ite_eq_right (by omega : j ≠ 1), zero_div, zero_add]
    have hlhs_pi :
        (π : ℂ) * iteratedDeriv k (fun a : ℝ ↦ (Real.cot (Real.pi * a) : ℂ)) u₀ =
          iteratedDeriv k (fun a : ℝ ↦ (π : ℂ) * (Real.cot (Real.pi * a) : ℂ)) u₀ :=
      (iteratedDeriv_const_mul_field (π : ℂ) (fun a : ℝ ↦ (Real.cot (Real.pi * a) : ℂ))).symm
    have htsum_Z : (∑' n : ℤ, 1 / ((u₀ : ℂ) + (n : ℂ)) ^ (k + 1)) =
        hurwitzZeta (u₀ : UnitAddCircle) ((k + 1 : ℕ) : ℂ) +
          (-1 : ℂ) ^ (k + 1) * hurwitzZeta (-(u₀ : UnitAddCircle)) ((k + 1 : ℕ) : ℂ) := by
      have hs_re : 1 < (((k + 1 : ℕ) : ℂ)).re := by
        simp only [natCast_re]
        exact_mod_cast Nat.lt_succ_of_le hk
      have h_nat : HasSum (fun n : ℕ ↦ 1 / ((u₀ : ℂ) + ((n : ℤ) : ℂ)) ^ (k + 1))
          (hurwitzZeta (u₀ : UnitAddCircle) ((k + 1 : ℕ) : ℂ)) := by
        refine (hasSum_hurwitzZeta_of_one_lt_re ⟨hu0.le, hu1.le⟩ hs_re).congr_fun fun n ↦ ?_
        rw [cpow_natCast, add_comm, Int.cast_natCast]
      have hcoe_neg : ((1 - u₀ : ℝ) : UnitAddCircle) = -(u₀ : UnitAddCircle) := by
        rw [sub_eq_add_neg, AddCircle.coe_add, AddCircle.coe_period, zero_add,
          QuotientAddGroup.mk_neg]
      have h_neg : HasSum (fun n : ℕ ↦ 1 / ((u₀ : ℂ) + ((-((n : ℤ) + 1) : ℤ) : ℂ)) ^ (k + 1))
          ((-1 : ℂ) ^ (k + 1) * hurwitzZeta (-(u₀ : UnitAddCircle)) ((k + 1 : ℕ) : ℂ)) := by
        rw [← hcoe_neg]
        refine ((hasSum_hurwitzZeta_of_one_lt_re (a := 1 - u₀)
          ⟨by linarith, by linarith⟩ hs_re).mul_left ((-1 : ℂ) ^ (k + 1))).congr_fun fun n ↦ ?_
        rw [cpow_natCast]
        have harg : (u₀ : ℂ) + ((-((n : ℤ) + 1) : ℤ) : ℂ) =
            (-1 : ℂ) * ((n : ℂ) + ((1 - u₀ : ℝ) : ℂ)) := by push_cast; ring
        have hneg1 : ((-1 : ℂ) ^ (k + 1))⁻¹ = (-1 : ℂ) ^ (k + 1) := by
          rw [← inv_pow, inv_neg, inv_one]
        rw [harg, mul_pow, one_div, mul_inv, hneg1, one_div]
      exact (HasSum.of_nat_of_neg_add_one h_nat h_neg).tsum_eq
    have hfe : expZeta (u₀ : UnitAddCircle) (1 - ((k + 1 : ℕ) : ℂ)) =
        (2 * (π : ℂ)) ^ (-((k + 1 : ℕ) : ℂ)) * Complex.Gamma ((k + 1 : ℕ) : ℂ) *
          (I ^ (k + 1) * hurwitzZeta (u₀ : UnitAddCircle) ((k + 1 : ℕ) : ℂ) +
            (-1 : ℂ) ^ (k + 1) * I ^ (k + 1) *
              hurwitzZeta (-(u₀ : UnitAddCircle)) ((k + 1 : ℕ) : ℂ)) := by
      have hs_fe : ∀ n : ℕ, ((k + 1 : ℕ) : ℂ) ≠ 1 - (n : ℂ) := fun n hn ↦ by
        have hre := congrArg Complex.re hn
        simp only [natCast_re, sub_re, one_re] at hre
        have hkR : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hk
        linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [expZeta_one_sub (u₀ : UnitAddCircle) hs_fe]
      have hexp1 : Complex.exp ((π : ℂ) * I / 2) = I := by
        rw [show (π : ℂ) * I / 2 = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring,
          Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin,
          Real.cos_pi_div_two, Real.sin_pi_div_two]
        simp
      have hexp_pos : Complex.exp ((π : ℂ) * I * ((k + 1 : ℕ) : ℂ) / 2) = I ^ (k + 1) := by
        rw [show (π : ℂ) * I * ((k + 1 : ℕ) : ℂ) / 2 =
            ((k + 1 : ℕ) : ℂ) * ((π : ℂ) * I / 2) by ring,
          Complex.exp_natCast_mul, hexp1]
      have hexp_neg : Complex.exp (-(π : ℂ) * I * ((k + 1 : ℕ) : ℂ) / 2) =
          (-1 : ℂ) ^ (k + 1) * I ^ (k + 1) := by
        rw [show -(π : ℂ) * I * ((k + 1 : ℕ) : ℂ) / 2 =
            -((π : ℂ) * I * ((k + 1 : ℕ) : ℂ) / 2) by ring,
          Complex.exp_neg, hexp_pos, ← inv_pow, inv_I,
          show (-I : ℂ) = (-1 : ℂ) * I by ring, mul_pow]
      rw [hexp_pos, hexp_neg, mul_assoc ((-1 : ℂ) ^ (k + 1)) (I ^ (k + 1))]
    have hGamma : Complex.Gamma ((k + 1 : ℕ) : ℂ) = (k ! : ℂ) := by
      rw [Nat.cast_add, Nat.cast_one, Complex.Gamma_nat_eq_factorial]
    have hI_pow : I ^ (((k + 1 : ℕ) : ℤ) - 2) * I ^ (k + 1) = (-1 : ℂ) ^ k := by
      rw [← zpow_natCast I (k + 1), ← zpow_add₀ I_ne_zero,
        show (((k + 1 : ℕ) : ℤ) - 2) + ((k + 1 : ℕ) : ℤ) = ((2 * k : ℕ) : ℤ) by omega,
        zpow_natCast, pow_mul, I_sq]
    have h2pi_pow : (2 * (π : ℂ)) ^ (-((k + 1 : ℕ) : ℂ)) =
        ((2 : ℂ) ^ (k + 1) * (π : ℂ) ^ (k + 1))⁻¹ := by
      rw [cpow_neg, cpow_natCast, mul_pow]
    apply mul_left_cancel₀ hpi_nz
    rw [hlhs_pi, iteratedDeriv_pi_mul_cot_eq_tsum hk hu0 hu1, htsum_Z]
    conv_rhs => rw [hj_eq]
    rw [hfe, hGamma, h2pi_pow]
    have h2_nz : (2 : ℂ) ^ (k + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hpi_pow_nz : (π : ℂ) ^ (k + 1) ≠ 0 := pow_ne_zero _ hpi_nz
    have hfactor : (π : ℂ) * ((2 : ℂ) ^ (k + 1) * (π : ℂ) ^ k * I ^ (((k + 1 : ℕ) : ℤ) - 2) *
        (((2 : ℂ) ^ (k + 1) * (π : ℂ) ^ (k + 1))⁻¹ * (k ! : ℂ) *
          (I ^ (k + 1) * hurwitzZeta (u₀ : UnitAddCircle) ((k + 1 : ℕ) : ℂ) +
            (-1 : ℂ) ^ (k + 1) * I ^ (k + 1) *
              hurwitzZeta (-(u₀ : UnitAddCircle)) ((k + 1 : ℕ) : ℂ)))) =
        (I ^ (((k + 1 : ℕ) : ℤ) - 2) * I ^ (k + 1)) * (k ! : ℂ) *
          (hurwitzZeta (u₀ : UnitAddCircle) ((k + 1 : ℕ) : ℂ) +
            (-1 : ℂ) ^ (k + 1) * hurwitzZeta (-(u₀ : UnitAddCircle)) ((k + 1 : ℕ) : ℂ)) := by
      rw [pow_succ' (π : ℂ) k]
      field_simp [h2_nz, hpi_nz, pow_ne_zero k hpi_nz]
    rw [hfactor, hI_pow]

end HurwitzZeta

end CotangentIteratedDeriv
