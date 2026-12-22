module

public import PaperLib.Probability.MarkovChain.LampertiRecurrence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Lamperti's Transience and Non-Trapping Drift Criteria for Nonnegative Processes

This module formalizes J. Lamperti's transience criterion for discrete-time nonnegative
stochastic processes with diminishing $O(1/x)$ drift and its companion non-trapping criteria
(J. Lamperti, "Criteria for the recurrence or transience of stochastic process. I",
*J. Math. Anal. Appl.* 1(3) (1960), 314–330, Theorem 3.2(ii)), built on
`PaperLib.Probability.MarkovChain.LampertiRecurrence` and
`PaperLib.Probability.MarkovChain.LyapunovLocalization`:

1. **Block Borel–Cantelli escape criterion**:
   if $f(x) \ge -b$ for all $x \ge 0$ and $\mathbb{P}(\xi_0 \ge b + c) > 0$ for some $c > 0$,
   then $(X_n)$ is almost surely unbounded above regardless of $x_0$.
2. **Lamperti's transience criterion (Theorem 3.2(ii)) and non-trapping criteria**:
   for measurable $f$, i.i.d.\ innovations $\xi_n$ independent of $x_0$ with
   $\mathbb{E}[\xi_0] = 0$, $\sigma^2 = \mathbb{E}[\xi_0^2] > 0$, and
   $\mathbb{E}[|\xi_0|^{2+\varepsilon}] < \infty$ ($\varepsilon > 0$), if
   $f(x) \ge \theta \sigma^2 / (2x)$ for some $\theta > 1$ and all sufficiently large $x$, and
   $\limsup_{n \to \infty} X_n = +\infty$ almost surely (automatically satisfied whenever
   $\xi_0$ has unbounded upper support with $f$ bounded below on $[0, \infty)$, or whenever
   $f \ge 0$ on $[0, \infty)$), then $X_n \to +\infty$ almost surely.
3. **Non-vacuity and sharpness witnesses**:
   explicit i.i.d.\ Rademacher witnesses realizing both sides of Lamperti's critical dichotomy
   ($\theta = 1$ recurrence vs.\ $\theta = 2$ transience) and a trapped zero trajectory showing
   necessity of the non-trapping condition.

## Main declarations

* `ProbabilityTheory.ae_frequently_ge_lampertiDriftProcess_of_pos_step`,
  `ProbabilityTheory.ae_tendsto_lampertiDriftProcess_atTop`,
  `ProbabilityTheory.ae_tendsto_lampertiDriftProcess_atTop_of_unbounded`,
  `ProbabilityTheory.ae_tendsto_lampertiDriftProcess_atTop_of_nonneg`,
  `ProbabilityTheory.ae_tendsto_lampertiDriftProcess_const_of_unbounded`,
  `ProbabilityTheory.ae_tendsto_lampertiDriftProcess_const_of_nonneg`.
* `ProbabilityTheory.exists_recurrent_and_transient_lampertiDriftProcess`,
  `ProbabilityTheory.exists_trapped_lampertiDriftProcess_of_neg_drift`.

## References

* Kyriakos Lotidis, Panayotis Mertikopoulos, Nicholas Bambos, Jose Blanchet, *Robust equilibria
  in continuous games: From strategic to dynamic robustness*, arXiv:2512.08138 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

open Filter MeasureTheory Set

/-! ### 1. Lamperti's transience criterion (Lamperti 1960, Theorem 3.2(ii)) -/

section LampertiTransience

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

private lemma rpow_inv_mul_le {x a b c : ℝ} (hx : 1 ≤ x) (h : -a + b ≤ c) :
    x ^ (-a) * x ^ b ≤ x ^ c := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  rw [← Real.rpow_add hx0]
  exact Real.rpow_le_rpow_of_exponent_le hx h

private lemma rpow_neg_mul_four_div_le {x a p q : ℝ} (hx : 1 ≤ x) (h : -a - p ≤ q) :
    x ^ (-a) * (4 / x) ^ p ≤ 4 ^ p * x ^ q := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  rw [Real.div_rpow zero_le_four hx0.le]
  have hr : x ^ (-a) * (4 ^ p / x ^ p) = 4 ^ p * (x ^ (-a) * x ^ (-p)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hx0.le]
    ring
  rw [hr]
  exact mul_le_mul_of_nonneg_left (rpow_inv_mul_le hx (by linarith)) (by positivity)

private lemma mul_rpow_neg_four_div_le {c x a p q : ℝ} (hc : 0 ≤ c) (hx : 1 ≤ x)
    (h : -a - p ≤ q) :
    c * (x ^ (-a) * (4 / x) ^ p) ≤ (c * 4 ^ p) * x ^ q :=
  (mul_le_mul_of_nonneg_left (rpow_neg_mul_four_div_le hx h) hc).trans_eq (by ring)

private lemma one_div_pow_nat_eq_rpow_neg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    1 / x ^ n = x ^ (-(n : ℝ)) := by
  rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg hx]

private def trW0 (α u : ℝ) : ℝ := (u + 1) ^ (-α)

private def trW (α x : ℝ) : ℝ := trW0 α (max x 0)

private lemma hasDerivAt_trW0_chain {α u : ℝ} (hu : 0 < u) :
    HasDerivAt (trW0 α) (-α * (u + 1) ^ (-α - 1)) u ∧
      HasDerivAt (fun t ↦ -α * (t + 1) ^ (-α - 1)) (α * (α + 1) * (u + 1) ^ (-α - 2)) u ∧
      HasDerivAt (fun t ↦ α * (α + 1) * (t + 1) ^ (-α - 2))
        (-α * (α + 1) * (α + 2) * (u + 1) ^ (-α - 3)) u := by
  have hu1 : u + 1 ≠ 0 := by linarith
  have hshift : HasDerivAt (fun t : ℝ ↦ t + 1) 1 u := (hasDerivAt_id' u).add_const 1
  refine ⟨?_, ?_, ?_⟩
  · change HasDerivAt (fun t ↦ (t + 1) ^ (-α)) (-α * (u + 1) ^ (-α - 1)) u
    convert hshift.rpow_const (p := -α) (Or.inl hu1) using 1; ring
  · convert (hshift.rpow_const (p := -α - 1) (Or.inl hu1)).const_mul (-α) using 1; ring_nf
  · convert (hshift.rpow_const (p := -α - 2) (Or.inl hu1)).const_mul (α * (α + 1)) using 1
    ring_nf

private lemma trW_antitone {α : ℝ} (hα : 0 < α) : Antitone (trW α) := fun x y hxy ↦ by
  have hle : max x 0 + 1 ≤ max y 0 + 1 := by linarith [max_le_max_right 0 hxy]
  have hx1 : 0 < max x 0 + 1 := by linarith [le_max_right x 0]
  dsimp only [trW, trW0]
  rw [Real.rpow_neg hx1.le, Real.rpow_neg (hx1.le.trans hle)]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx1 α) (Real.rpow_le_rpow hx1.le hle hα.le)

private lemma abs_trW3_le {α x u : ℝ} (hα : 0 < α) (hx : 0 < x)
    (hu : u ∈ Icc (x / 2) (3 * x / 2)) :
    |-α * (α + 1) * (α + 2) * (u + 1) ^ (-α - 3)| ≤
      α * (α + 1) * (α + 2) * 2 ^ (α + 3) * x ^ (-α - 3) := by
  have hpow : (u + 1) ^ (-α - 3) ≤ 2 ^ (α + 3) * x ^ (-α - 3) := by
    have h1 : (u + 1) ^ (-α - 3) ≤ (x / 2) ^ (-α - 3) := by
      rw [show -α - 3 = -(α + 3) by ring, Real.rpow_neg (by linarith [hu.1]),
        Real.rpow_neg (by positivity)]
      exact inv_anti₀ (by positivity)
        (Real.rpow_le_rpow (by positivity) (by linarith [hu.1]) (by positivity))
    have h2 : (x / 2) ^ (-α - 3) = 2 ^ (α + 3) * x ^ (-α - 3) := by
      rw [Real.div_rpow hx.le zero_le_two, show -α - 3 = -(α + 3) by ring,
        Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]
    exact h2 ▸ h1
  have hneg : -α * (α + 1) * (α + 2) ≤ 0 := by
    have hpos : 0 ≤ α * (α + 1) * (α + 2) := by positivity
    linarith
  rw [abs_mul, abs_of_nonpos hneg, abs_of_pos (Real.rpow_pos_of_pos (by linarith [hu.1]) _)]
  calc -(-α * (α + 1) * (α + 2)) * (u + 1) ^ (-α - 3)
      = α * (α + 1) * (α + 2) * (u + 1) ^ (-α - 3) := by ring
    _ ≤ α * (α + 1) * (α + 2) * (2 ^ (α + 3) * x ^ (-α - 3)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = α * (α + 1) * (α + 2) * 2 ^ (α + 3) * x ^ (-α - 3) := by ring

private lemma trW_drift_main_cancel {α θ σ2 x : ℝ} (hα : 0 < α) (hθ : 0 ≤ θ) (hσ2 : 0 ≤ σ2)
    (hx : 0 < x) :
    (-α * (x + 1) ^ (-α - 1)) * (θ * σ2 / (2 * x)) +
        (1 / 2) * (α * (α + 1) * (x + 1) ^ (-α - 2)) * σ2 ≤
      -(α * (θ - 1 - α) * σ2 / 2) * (x + 1) ^ (-α - 2) := by
  have hx1_pos : 0 < x + 1 := by linarith
  have hsplit : (x + 1) ^ (-α - 1) = (x + 1) ^ (-α - 2) * (x + 1) := by
    have h := Real.rpow_add hx1_pos (-α - 2) 1
    rw [Real.rpow_one, show -α - 2 + 1 = -α - 1 by ring] at h
    exact h
  have hdiff : (x + 1) ^ (-α - 1) / x = (x + 1) ^ (-α - 2) + (x + 1) ^ (-α - 2) / x := by
    rw [hsplit]; field_simp [hx.ne']
  have hcalc : (-α * (x + 1) ^ (-α - 1)) * (θ * σ2 / (2 * x)) +
        (1 / 2) * (α * (α + 1) * (x + 1) ^ (-α - 2)) * σ2 =
      -(α * (θ - 1 - α) * σ2 / 2) * (x + 1) ^ (-α - 2) -
        (α * θ * σ2 / 2) * ((x + 1) ^ (-α - 2) / x) := by
    rw [show -α * (x + 1) ^ (-α - 1) * (θ * σ2 / (2 * x)) =
        -(α * θ * σ2 / 2) * ((x + 1) ^ (-α - 1) / x) by ring, hdiff]
    ring
  rw [hcalc]
  linarith [show 0 ≤ (α * θ * σ2 / 2) * ((x + 1) ^ (-α - 2) / x) by positivity]

private lemma trW_err_combine {x α δ B_cap M_mom C_cube gap : ℝ}
    (hx1 : 1 ≤ x) (hα0 : 0 < α) (hδ1 : δ ≤ 1) (hα_d : α ≤ δ / 2)
    (hB_cap : 0 ≤ B_cap) (hM_mom : 0 ≤ M_mom) (hC_cube : 0 ≤ C_cube)
    (h_small : 2 ^ (α + 2) *
      (4 ^ (2 + δ) * M_mom + α * B_cap * 4 ^ (2 + δ) * M_mom + α * 4 ^ (1 + δ) * M_mom +
        α * (α + 1) * (B_cap ^ 2 / 2 + B_cap * 4 ^ (1 + δ) * M_mom) +
        α * (α + 1) * (α + 2) * 2 ^ (α + 3) * C_cube) * x ^ (-δ / 2) < gap) :
    (4 / x) ^ (2 + δ) * M_mom +
      (α * (x + 1) ^ (-α - 1)) *
        (B_cap * ((4 / x) ^ (2 + δ) * M_mom) + (4 / x) ^ (1 + δ) * M_mom) +
      (1 / 2) * (α * (α + 1) * (x + 1) ^ (-α - 2)) *
        (B_cap ^ 2 / x ^ 2 + 2 * B_cap * ((4 / x) ^ (1 + δ) * M_mom)) +
      (α * (α + 1) * (α + 2) * 2 ^ (α + 3) * x ^ (-α - 3)) * (x ^ (1 - δ) * C_cube) ≤
        gap * (x + 1) ^ (-α - 2) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hx1_pos : 0 < x + 1 := by linarith
  have hxp1_le : ∀ p : ℝ, 0 ≤ p → (x + 1) ^ (-p) ≤ x ^ (-p) := fun p hp ↦ by
    rw [Real.rpow_neg hx1_pos.le, Real.rpow_neg hx0.le]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hx0.le (by linarith) hp)
  have hx2_pow := one_div_pow_nat_eq_rpow_neg hx0.le 2
  simp only [Nat.cast_ofNat] at hx2_pow
  have he1 : (4 / x) ^ (2 + δ) * M_mom ≤ (4 ^ (2 + δ) * M_mom) * x ^ (-α - 2 - δ / 2) := by
    have h := rpow_neg_mul_four_div_le (a := 0) (p := 2 + δ) (q := -α - 2 - δ / 2) hx1
      (by linarith)
    simp only [neg_zero, Real.rpow_zero, one_mul] at h
    exact (mul_le_mul_of_nonneg_right h hM_mom).trans_eq (by ring)
  have he2 : (α * (x + 1) ^ (-α - 1)) *
        (B_cap * ((4 / x) ^ (2 + δ) * M_mom) + (4 / x) ^ (1 + δ) * M_mom) ≤
      (α * B_cap * 4 ^ (2 + δ) * M_mom + α * 4 ^ (1 + δ) * M_mom) * x ^ (-α - 2 - δ / 2) := by
    have hw1 : α * (x + 1) ^ (-α - 1) ≤ α * x ^ (-(α + 1)) := by
      rw [show -α - 1 = -(α + 1) by ring]
      exact mul_le_mul_of_nonneg_left (hxp1_le (α + 1) (by positivity)) hα0.le
    have ha' := mul_rpow_neg_four_div_le (c := α * B_cap * M_mom) (a := α + 1) (p := 2 + δ)
      (q := -α - 2 - δ / 2) (by positivity) hx1 (by linarith)
    have hb' := mul_rpow_neg_four_div_le (c := α * M_mom) (a := α + 1) (p := 1 + δ)
      (q := -α - 2 - δ / 2) (by positivity) hx1 (by linarith)
    calc (α * (x + 1) ^ (-α - 1)) *
          (B_cap * ((4 / x) ^ (2 + δ) * M_mom) + (4 / x) ^ (1 + δ) * M_mom)
        ≤ (α * x ^ (-(α + 1))) *
            (B_cap * ((4 / x) ^ (2 + δ) * M_mom) + (4 / x) ^ (1 + δ) * M_mom) :=
          mul_le_mul_of_nonneg_right hw1 (by positivity)
      _ = α * B_cap * M_mom * (x ^ (-(α + 1)) * (4 / x) ^ (2 + δ)) +
            α * M_mom * (x ^ (-(α + 1)) * (4 / x) ^ (1 + δ)) := by ring
      _ ≤ α * B_cap * M_mom * 4 ^ (2 + δ) * x ^ (-α - 2 - δ / 2) +
            α * M_mom * 4 ^ (1 + δ) * x ^ (-α - 2 - δ / 2) := add_le_add ha' hb'
      _ = (α * B_cap * 4 ^ (2 + δ) * M_mom + α * 4 ^ (1 + δ) * M_mom) *
            x ^ (-α - 2 - δ / 2) := by ring
  have he3 : (1 / 2) * (α * (α + 1) * (x + 1) ^ (-α - 2)) *
        (B_cap ^ 2 / x ^ 2 + 2 * B_cap * ((4 / x) ^ (1 + δ) * M_mom)) ≤
      (α * (α + 1) * (B_cap ^ 2 / 2 + B_cap * 4 ^ (1 + δ) * M_mom)) * x ^ (-α - 2 - δ / 2) := by
    have hw2 : (1 / 2) * (α * (α + 1) * (x + 1) ^ (-α - 2)) ≤
        (1 / 2) * (α * (α + 1) * x ^ (-(α + 2))) := by
      rw [show -α - 2 = -(α + 2) by ring]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hxp1_le (α + 2) (by positivity)) (by positivity))
        (by norm_num)
    have ha' : x ^ (-(α + 2)) * (1 / x ^ 2) ≤ x ^ (-α - 2 - δ / 2) := by
      rw [hx2_pow]; exact rpow_inv_mul_le hx1 (by linarith)
    have hb' := rpow_neg_mul_four_div_le (a := α + 2) (p := 1 + δ) (q := -α - 2 - δ / 2) hx1
      (by linarith)
    calc (1 / 2) * (α * (α + 1) * (x + 1) ^ (-α - 2)) *
          (B_cap ^ 2 / x ^ 2 + 2 * B_cap * ((4 / x) ^ (1 + δ) * M_mom))
        ≤ ((1 / 2) * (α * (α + 1) * x ^ (-(α + 2)))) *
            (B_cap ^ 2 / x ^ 2 + 2 * B_cap * ((4 / x) ^ (1 + δ) * M_mom)) :=
          mul_le_mul_of_nonneg_right hw2 (by positivity)
      _ = α * (α + 1) * (B_cap ^ 2 / 2) * (x ^ (-(α + 2)) * (1 / x ^ 2)) +
            α * (α + 1) * B_cap * M_mom * (x ^ (-(α + 2)) * (4 / x) ^ (1 + δ)) := by ring
      _ ≤ α * (α + 1) * (B_cap ^ 2 / 2) * x ^ (-α - 2 - δ / 2) +
            α * (α + 1) * B_cap * M_mom * (4 ^ (1 + δ) * x ^ (-α - 2 - δ / 2)) :=
          add_le_add (mul_le_mul_of_nonneg_left ha' (by positivity))
            (mul_le_mul_of_nonneg_left hb' (by positivity))
      _ = (α * (α + 1) * (B_cap ^ 2 / 2 + B_cap * 4 ^ (1 + δ) * M_mom)) *
            x ^ (-α - 2 - δ / 2) := by ring
  have he4 : (α * (α + 1) * (α + 2) * 2 ^ (α + 3) * x ^ (-α - 3)) * (x ^ (1 - δ) * C_cube) ≤
      (α * (α + 1) * (α + 2) * 2 ^ (α + 3) * C_cube) * x ^ (-α - 2 - δ / 2) := by
    rw [show (α * (α + 1) * (α + 2) * 2 ^ (α + 3) * x ^ (-α - 3)) * (x ^ (1 - δ) * C_cube) =
        (α * (α + 1) * (α + 2) * 2 ^ (α + 3) * C_cube) * (x ^ (-(α + 3)) * x ^ (1 - δ)) by
      rw [show -(α + 3) = -α - 3 by ring]; ring]
    exact mul_le_mul_of_nonneg_left (rpow_inv_mul_le hx1 (by linarith)) (by positivity)
  have hprod : (x + 1) ^ (α + 2) * x ^ (-α - 2 - δ / 2) ≤ 2 ^ (α + 2) * x ^ (-δ / 2) := by
    have hpow_cmp : (x + 1) ^ (α + 2) ≤ 2 ^ (α + 2) * x ^ (α + 2) :=
      (Real.rpow_le_rpow hx1_pos.le (by linarith) (by positivity)).trans_eq
        (Real.mul_rpow zero_le_two hx0.le)
    calc (x + 1) ^ (α + 2) * x ^ (-α - 2 - δ / 2)
        ≤ (2 ^ (α + 2) * x ^ (α + 2)) * x ^ (-α - 2 - δ / 2) :=
          mul_le_mul_of_nonneg_right hpow_cmp (by positivity)
      _ = 2 ^ (α + 2) * (x ^ (α + 2) * x ^ (-α - 2 - δ / 2)) := by ring
      _ = 2 ^ (α + 2) * x ^ (-δ / 2) := by rw [← Real.rpow_add hx0]; congr 2; ring
  have hinv : (x + 1) ^ (-α - 2) = ((x + 1) ^ (α + 2))⁻¹ := by
    rw [show -α - 2 = -(α + 2) by ring, Real.rpow_neg hx1_pos.le]
  set C_err := 4 ^ (2 + δ) * M_mom + α * B_cap * 4 ^ (2 + δ) * M_mom +
    α * 4 ^ (1 + δ) * M_mom + α * (α + 1) * (B_cap ^ 2 / 2 + B_cap * 4 ^ (1 + δ) * M_mom) +
    α * (α + 1) * (α + 2) * 2 ^ (α + 3) * C_cube
  have hgap_rhs : gap * (x + 1) ^ (-α - 2) = gap / (x + 1) ^ (α + 2) := by
    rw [hinv, div_eq_mul_inv]
  have hsum_err : (4 / x) ^ (2 + δ) * M_mom +
      (α * (x + 1) ^ (-α - 1)) *
        (B_cap * ((4 / x) ^ (2 + δ) * M_mom) + (4 / x) ^ (1 + δ) * M_mom) +
      (1 / 2) * (α * (α + 1) * (x + 1) ^ (-α - 2)) *
        (B_cap ^ 2 / x ^ 2 + 2 * B_cap * ((4 / x) ^ (1 + δ) * M_mom)) +
      (α * (α + 1) * (α + 2) * 2 ^ (α + 3) * x ^ (-α - 3)) * (x ^ (1 - δ) * C_cube) ≤
      C_err * x ^ (-α - 2 - δ / 2) := by
    calc _ ≤ (4 ^ (2 + δ) * M_mom) * x ^ (-α - 2 - δ / 2) +
            (α * B_cap * 4 ^ (2 + δ) * M_mom + α * 4 ^ (1 + δ) * M_mom) *
              x ^ (-α - 2 - δ / 2) +
            (α * (α + 1) * (B_cap ^ 2 / 2 + B_cap * 4 ^ (1 + δ) * M_mom)) *
              x ^ (-α - 2 - δ / 2) +
            (α * (α + 1) * (α + 2) * 2 ^ (α + 3) * C_cube) * x ^ (-α - 2 - δ / 2) :=
          add_le_add (add_le_add (add_le_add he1 he2) he3) he4
      _ = C_err * x ^ (-α - 2 - δ / 2) := by dsimp only [C_err]; ring
  rw [hgap_rhs, le_div_iff₀ (Real.rpow_pos_of_pos hx1_pos _)]
  calc ((4 / x) ^ (2 + δ) * M_mom +
          (α * (x + 1) ^ (-α - 1)) *
            (B_cap * ((4 / x) ^ (2 + δ) * M_mom) + (4 / x) ^ (1 + δ) * M_mom) +
          (1 / 2) * (α * (α + 1) * (x + 1) ^ (-α - 2)) *
            (B_cap ^ 2 / x ^ 2 + 2 * B_cap * ((4 / x) ^ (1 + δ) * M_mom)) +
          (α * (α + 1) * (α + 2) * 2 ^ (α + 3) * x ^ (-α - 3)) * (x ^ (1 - δ) * C_cube)) *
        (x + 1) ^ (α + 2)
      ≤ (C_err * x ^ (-α - 2 - δ / 2)) * (x + 1) ^ (α + 2) := by gcongr
    _ = C_err * ((x + 1) ^ (α + 2) * x ^ (-α - 2 - δ / 2)) := by ring
    _ ≤ C_err * (2 ^ (α + 2) * x ^ (-δ / 2)) := mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = 2 ^ (α + 2) * C_err * x ^ (-δ / 2) := by ring
    _ ≤ gap := h_small.le

private lemma exists_trW_drift_threshold [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : Measurable f) {ξ₀ : Ω → ℝ} (hξ₀ : Measurable ξ₀)
    (hmean : ∫ ω, ξ₀ ω ∂μ = 0) (hvar : 0 < ∫ ω, ξ₀ ω ^ 2 ∂μ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hint : Integrable (fun ω ↦ |ξ₀ ω| ^ (2 + δ)) μ)
    {θ x_max : ℝ} (hθ : 1 < θ) (hxmax : 0 < x_max)
    (hf_lower : ∀ x ≥ x_max, θ * (∫ ω, ξ₀ ω ^ 2 ∂μ) / (2 * x) ≤ f x) :
    let α := min ((θ - 1) / 2) (δ / 2)
    0 < α ∧ ∃ M₀ ≥ max x_max 1, ∀ x ≥ M₀,
      ∫ ω, (trW α (lampertiStep f x (ξ₀ ω)) - trW α x) ∂μ ≤ 0 := by
  set σ2 := ∫ ω, ξ₀ ω ^ 2 ∂μ
  set M_mom := ∫ ω, |ξ₀ ω| ^ (2 + δ) ∂μ
  set α := min ((θ - 1) / 2) (δ / 2)
  have hα0 : 0 < α := lt_min (by linarith) (by positivity)
  have hα_th : α ≤ (θ - 1) / 2 := min_le_left _ _
  have hα_d : α ≤ δ / 2 := min_le_right _ _
  have hM_mom_nn : 0 ≤ M_mom := integral_nonneg fun _ ↦ by positivity
  set B_cap := θ * σ2 / 2
  have hB_cap : 0 ≤ B_cap := by positivity
  set gap := α * (θ - 1 - α) * σ2 / 2
  have hgap : 0 < gap := by
    have hθα : 0 < θ - 1 - α := by linarith
    positivity
  set C_cube := 8 * (B_cap ^ (2 + δ) + M_mom)
  set C_err := 4 ^ (2 + δ) * M_mom + α * B_cap * 4 ^ (2 + δ) * M_mom +
    α * 4 ^ (1 + δ) * M_mom + α * (α + 1) * (B_cap ^ 2 / 2 + B_cap * 4 ^ (1 + δ) * M_mom) +
    α * (α + 1) * (α + 2) * 2 ^ (α + 3) * C_cube
  have htend : Tendsto (fun x : ℝ ↦ 2 ^ (α + 2) * C_err * x ^ (-δ / 2)) atTop (𝓝 0) := by
    simpa only [neg_div, mul_zero] using
      (tendsto_rpow_neg_atTop (by positivity : 0 < δ / 2)).const_mul (2 ^ (α + 2) * C_err)
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds hgap))
  set M₀ := max (max x_max 1) (max (max (4 * B_cap) 4) X₁)
  refine ⟨hα0, M₀, le_max_left _ _, fun x hx ↦ ?_⟩
  have hx_max : x_max ≤ x := le_trans (by grind) hx
  have hx1 : 1 ≤ x := le_trans (by grind) hx
  have hx4B : 4 * B_cap ≤ x := le_trans (by grind) hx
  have hxX₁ : X₁ ≤ x := le_trans (by grind) hx
  have hx0 : 0 < x := hxmax.trans_le hx_max
  have hx1_pos : 0 < x + 1 := by linarith
  set d₀ : ℝ := θ * σ2 / (2 * x)
  have hd₀_nn : 0 ≤ d₀ := by positivity
  have hd₀_le_B : d₀ ≤ B_cap := by
    rw [show d₀ = B_cap / x by dsimp only [d₀, B_cap]; ring]
    exact div_le_self hB_cap hx1
  have hd₀_abs : |d₀| ≤ B_cap := by rwa [abs_of_nonneg hd₀_nn]
  set S : Set Ω := {ω | |ξ₀ ω| ≤ x / 4}
  have hS : MeasurableSet S := hξ₀.norm measurableSet_Iic
  have hW_meas : Measurable (trW α) :=
    ((measurable_id.max measurable_const).add measurable_const).pow_const (-α)
  have hW_bdd : ∀ y, 0 < trW α y ∧ trW α y ≤ 1 := fun y ↦
    ⟨Real.rpow_pos_of_pos (by linarith [le_max_right y 0]) _,
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [le_max_right y 0]) (by linarith)⟩
  set g_cap : Ω → ℝ := fun ω ↦ trW α (max (x + d₀ + ξ₀ ω) 0) - trW α x
  have hg_int : Integrable (fun ω ↦ trW α (lampertiStep f x (ξ₀ ω)) - trW α x) μ :=
    Integrable.mono' (integrable_const (2 : ℝ))
      (((hW_meas.comp ((measurable_lampertiStep hf).comp (measurable_const.prodMk hξ₀))).sub
        measurable_const).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [(hW_bdd (lampertiStep f x (ξ₀ ω))).1,
          (hW_bdd (lampertiStep f x (ξ₀ ω))).2, (hW_bdd x).1, (hW_bdd x).2])
  have hgcap_int : Integrable g_cap μ :=
    Integrable.mono' (integrable_const (2 : ℝ))
      (((hW_meas.comp ((hξ₀.const_add (x + d₀)).max measurable_const)).sub
        measurable_const).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [(hW_bdd (max (x + d₀ + ξ₀ ω) 0)).1,
          (hW_bdd (max (x + d₀ + ξ₀ ω) 0)).2, (hW_bdd x).1, (hW_bdd x).2])
  have hmono_int : ∫ ω, (trW α (lampertiStep f x (ξ₀ ω)) - trW α x) ∂μ ≤ ∫ ω, g_cap ω ∂μ :=
    integral_mono hg_int hgcap_int fun ω ↦ by
      rw [lampertiStep_apply]
      exact sub_le_sub_right
        (trW_antitone hα0 (max_le_max_right 0 (by linarith [hf_lower x hx_max]))) _
  refine hmono_int.trans ?_
  obtain ⟨htail0, _, _⟩ := truncated_tail_bounds hξ₀ hδ0 hint hx0
  obtain ⟨hlin_abs, _, _⟩ :=
    setIntegral_linear_and_quad_bounds hξ₀ hδ0 hB_cap hd₀_abs hmean hint hx0
  have hSc_le : ∫ ω in Sᶜ, g_cap ω ∂μ ≤ (4 / x) ^ (2 + δ) * M_mom := by
    calc ∫ ω in Sᶜ, g_cap ω ∂μ
        ≤ ∫ _ω in Sᶜ, (1 : ℝ) ∂μ :=
          setIntegral_mono_on hgcap_int.integrableOn (integrable_const 1).integrableOn hS.compl
            fun ω _ ↦ by linarith [(hW_bdd (max (x + d₀ + ξ₀ ω) 0)).2, (hW_bdd x).1]
      _ = μ.real Sᶜ := by rw [setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ (4 / x) ^ (2 + δ) * M_mom := htail0
  have hS_le : ∫ ω in S, g_cap ω ∂μ ≤
      (-α * (x + 1) ^ (-α - 1)) * (∫ ω in S, (d₀ + ξ₀ ω) ∂μ) +
        (1 / 2) * (α * (α + 1) * (x + 1) ^ (-α - 2)) * (∫ ω in S, (d₀ + ξ₀ ω) ^ 2 ∂μ) +
        (α * (α + 1) * (α + 2) * 2 ^ (α + 3) * x ^ (-α - 3)) * (x ^ (1 - δ) * C_cube) :=
    setIntegral_taylor2_le hξ₀ (fun u hu ↦ hasDerivAt_trW0_chain hu) hδ0 hδ1 hB_cap hint
      hd₀_abs (max_le hx4B hx1) (by positivity) (fun u hu ↦ abs_trW3_le hα0 hx0 hu) hgcap_int
      fun ω hω ↦ by
        have hd : |d₀ + ξ₀ ω| ≤ x / 2 := by linarith [abs_add_le d₀ (ξ₀ ω)]
        have hpos_step : 0 ≤ x + (d₀ + ξ₀ ω) := by linarith [(abs_le.mp hd).1]
        dsimp only [g_cap, trW]
        rw [add_assoc, max_eq_left hpos_step, max_eq_left hpos_step, max_eq_left hx0.le]
  have hquad_cap : ∫ ω in S, (d₀ + ξ₀ ω) ^ 2 ∂μ ≤
      σ2 + B_cap ^ 2 / x ^ 2 + 2 * B_cap * ((4 / x) ^ (1 + δ) * M_mom) := by
    have hsub := (setIntegral_linear_and_quad_bounds hξ₀ hδ0 hd₀_nn
      (by rw [abs_of_nonneg hd₀_nn]) hmean hint hx0).2.2
    have hd0_sq : d₀ ^ 2 = B_cap ^ 2 / x ^ 2 := by dsimp only [d₀, B_cap]; ring
    have hd0_mul : 2 * d₀ * ((4 / x) ^ (1 + δ) * M_mom) ≤
        2 * B_cap * ((4 / x) ^ (1 + δ) * M_mom) := by gcongr
    linarith
  have hlin_mul : (-α * (x + 1) ^ (-α - 1)) * (∫ ω in S, (d₀ + ξ₀ ω) ∂μ) ≤
      (-α * (x + 1) ^ (-α - 1)) * d₀ +
        (α * (x + 1) ^ (-α - 1)) *
          (B_cap * ((4 / x) ^ (2 + δ) * M_mom) + (4 / x) ^ (1 + δ) * M_mom) := by
    have hlb : d₀ - (B_cap * ((4 / x) ^ (2 + δ) * M_mom) + (4 / x) ^ (1 + δ) * M_mom) ≤
        ∫ ω in S, (d₀ + ξ₀ ω) ∂μ := by linarith [(abs_le.mp hlin_abs).1]
    have hw1_np : -α * (x + 1) ^ (-α - 1) ≤ 0 := by
      have hpow : 0 ≤ (x + 1) ^ (-α - 1) := by positivity
      have hneg : -α ≤ 0 := by linarith
      exact mul_nonpos_of_nonpos_of_nonneg hneg hpow
    calc (-α * (x + 1) ^ (-α - 1)) * (∫ ω in S, (d₀ + ξ₀ ω) ∂μ)
        ≤ (-α * (x + 1) ^ (-α - 1)) *
            (d₀ - (B_cap * ((4 / x) ^ (2 + δ) * M_mom) + (4 / x) ^ (1 + δ) * M_mom)) :=
          mul_le_mul_of_nonpos_left hlb hw1_np
      _ = _ := by ring
  have hquad_mul :
      (1 / 2) * (α * (α + 1) * (x + 1) ^ (-α - 2)) * (∫ ω in S, (d₀ + ξ₀ ω) ^ 2 ∂μ) ≤
      (1 / 2) * (α * (α + 1) * (x + 1) ^ (-α - 2)) * σ2 +
        (1 / 2) * (α * (α + 1) * (x + 1) ^ (-α - 2)) *
          (B_cap ^ 2 / x ^ 2 + 2 * B_cap * ((4 / x) ^ (1 + δ) * M_mom)) := by
    have hw2_nn : 0 ≤ (1 / 2) * (α * (α + 1) * (x + 1) ^ (-α - 2)) := by positivity
    calc (1 / 2) * (α * (α + 1) * (x + 1) ^ (-α - 2)) * (∫ ω in S, (d₀ + ξ₀ ω) ^ 2 ∂μ)
        ≤ (1 / 2) * (α * (α + 1) * (x + 1) ^ (-α - 2)) *
            (σ2 + B_cap ^ 2 / x ^ 2 + 2 * B_cap * ((4 / x) ^ (1 + δ) * M_mom)) :=
          mul_le_mul_of_nonneg_left hquad_cap hw2_nn
      _ = _ := by ring
  have hsplit_g := (integral_add_compl hS hgcap_int).symm
  have hmain := trW_drift_main_cancel (θ := θ) hα0 (by linarith) hvar.le hx0
  have herr := trW_err_combine hx1 hα0 hδ1 hα_d hB_cap hM_mom_nn (by positivity)
    (Set.mem_Iio.mp (hX₁ x hxX₁))
  have hgap_eq : -(α * (θ - 1 - α) * σ2 / 2) * (x + 1) ^ (-α - 2) =
      -(gap * (x + 1) ^ (-α - 2)) := by
    dsimp only [gap]; ring
  linarith only [hsplit_g, hS_le, hSc_le, hlin_mul, hquad_mul, hmain, herr, hgap_eq]

/-- **Block Borel–Cantelli escape criterion**: if `f x ≥ -b` for all `x ≥ 0` and the i.i.d.
innovations `ξ` satisfy `0 < μ {ω | b + c ≤ ξ 0 ω}` for some `c > 0`, then starting from any
measurable `x₀`, the Lamperti drift process `X_n` is almost surely unbounded above
(`∀ R, ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, R ≤ X n ω`). -/
theorem ae_frequently_ge_lampertiDriftProcess_of_pos_step [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {b c : ℝ} (hc : 0 < c) (hf_lb : ∀ x ≥ 0, -b ≤ f x)
    {x₀ : Ω → ℝ} {ξ : ℕ → Ω → ℝ} (hξ_meas : ∀ n, Measurable (ξ n))
    (hξ_indep : iIndepFun ξ μ) (hξ_id : ∀ n, IdentDistrib (ξ n) (ξ 0) μ μ)
    (hpos : 0 < μ {ω | b + c ≤ ξ 0 ω}) :
    ∀ R : ℝ, ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, R ≤ lampertiDriftProcess f x₀ ξ n ω := by
  intro R
  obtain ⟨m, hm⟩ := exists_nat_gt (max R 0 / c)
  set m' := m + 1
  have hm'_pos : 0 < m' := Nat.succ_pos m
  have hmR : R ≤ (m' : ℝ) * c := by
    have h1 : max R 0 < (m : ℝ) * c := (div_lt_iff₀ hc).mp hm
    have h2 : (m : ℝ) * c ≤ (m' : ℝ) * c :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hc.le
    linarith [le_max_left R 0]
  set E : ℕ → Set Ω := fun k ↦ ⋂ j ∈ Finset.range m', {ω | b + c ≤ ξ (k * m' + j + 1) ω}
  have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦
    MeasurableSet.biInter (Finset.range m').countable_toSet fun j _ ↦
      hξ_meas (k * m' + j + 1) measurableSet_Ici
  have hE_indep_and_prob : iIndepSet E μ ∧ ∀ k, μ (E k) = (μ {ω | b + c ≤ ξ 0 ω}) ^ m' := by
    have hdisj_idx : ∀ {k₁ k₂ j₁ j₂}, j₁ < m' → j₂ < m' →
        k₁ * m' + j₁ + 1 = k₂ * m' + j₂ + 1 → k₁ = k₂ ∧ j₁ = j₂ := by
      intro k₁ k₂ j₁ j₂ hj₁ hj₂ heq
      have h1 : m' * k₁ + j₁ = m' * k₂ + j₂ := by nlinarith
      have hq : k₁ = k₂ := by
        have := congrArg (· / m') h1
        rwa [Nat.mul_add_div hm'_pos, Nat.mul_add_div hm'_pos,
          Nat.div_eq_of_lt hj₁, Nat.div_eq_of_lt hj₂, add_zero, add_zero] at this
      subst hq; exact ⟨rfl, by omega⟩
    have hfin_prod : ∀ (S : Finset ℕ),
        μ (⋂ k ∈ S, E k) = ∏ k ∈ S, (μ {ω | b + c ≤ ξ 0 ω}) ^ m' := by
      intro S
      set T : Finset ℕ := S.biUnion fun k ↦ (Finset.range m').image fun j ↦ k * m' + j + 1
      have hinter : (⋂ k ∈ S, E k) = ⋂ i ∈ T, ξ i ⁻¹' Ici (b + c) := by
        ext ω
        simp only [E, T, Set.mem_iInter, Finset.mem_biUnion, Finset.mem_image,
          Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq]
        exact ⟨fun h i ⟨k, hkS, j, hj, hEq⟩ ↦ hEq ▸ h k hkS j hj,
          fun h k hkS j hj ↦ h (k * m' + j + 1) ⟨k, hkS, j, hj, rfl⟩⟩
      rw [hinter, iIndepFun_iff_measure_inter_preimage_eq_mul.mp hξ_indep T
        (fun _ _ ↦ measurableSet_Ici)]
      have hconst : ∀ i ∈ T, μ (ξ i ⁻¹' Ici (b + c)) = μ {ω | b + c ≤ ξ 0 ω} := fun i _ ↦
        (hξ_id i).measure_mem_eq measurableSet_Ici
      rw [Finset.prod_congr rfl hconst, Finset.prod_const]
      have hcard : T.card = S.card * m' := by
        rw [Finset.card_biUnion]
        · have hci : ∀ k ∈ S, ((Finset.range m').image fun j ↦ k * m' + j + 1).card = m' :=
            fun k _ ↦ by
              rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range]
          rw [Finset.sum_congr rfl hci, Finset.sum_const, smul_eq_mul]
        · intro k₁ _ k₂ _ hne
          refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
          obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hi₁
          obtain ⟨j₂, hj₂, heq⟩ := Finset.mem_image.mp hi₂
          exact hne (hdisj_idx (Finset.mem_range.mp hj₁) (Finset.mem_range.mp hj₂) heq.symm).1
      rw [hcard, Finset.prod_const, ← pow_mul, mul_comm]
    have hEk : ∀ k, μ (E k) = (μ {ω | b + c ≤ ξ 0 ω}) ^ m' := fun k ↦ by
      simpa only [Finset.mem_singleton, Set.iInter_iInter_eq_left, Finset.prod_singleton] using
        hfin_prod {k}
    refine ⟨(iIndepSet_iff_meas_biInter hE_meas).mpr fun S ↦ ?_, hEk⟩
    rw [hfin_prod S]; exact Finset.prod_congr rfl fun k _ ↦ (hEk k).symm
  have hsum_top : (∑' k, μ (E k)) = ∞ := by
    simp_rw [hE_indep_and_prob.2]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (pow_ne_zero m' hpos.ne')
  have hlimsup : μ (limsup E atTop) = 1 :=
    measure_limsup_eq_one hE_meas hE_indep_and_prob.1 hsum_top
  have hls_meas : MeasurableSet (limsup E atTop) := by
    rw [limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion
      fun _ ↦ hE_meas _
  have hae_E : ∀ᵐ ω ∂μ, ∃ᶠ k in atTop, ω ∈ E k := by
    have hmem : ∀ᵐ ω ∂μ, ω ∈ limsup E atTop := by
      rw [ae_iff]; change μ (limsup E atTop)ᶜ = 0
      rw [prob_compl_eq_zero_iff hls_meas]; exact hlimsup
    filter_upwards [hmem] with ω hω using Filter.mem_limsup_iff_frequently_mem.mp hω
  filter_upwards [hae_E] with ω hω
  refine Filter.frequently_atTop.mpr fun N ↦ ?_
  obtain ⟨k, hkN, hkE⟩ := Filter.frequently_atTop.mp hω N
  have hclimb : ∀ j ≤ m', (j : ℝ) * c ≤ lampertiDriftProcess f x₀ ξ (k * m' + 1 + j) ω := by
    intro j hj
    induction j with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero]
      exact lampertiDriftProcess_succ_nonneg f x₀ ξ (k * m') ω
    | succ j ih =>
      have hj_lt : j < m' := Nat.lt_of_succ_le hj
      have hprev := ih hj_lt.le
      have hprev_nn : 0 ≤ lampertiDriftProcess f x₀ ξ (k * m' + 1 + j) ω :=
        (mul_nonneg (Nat.cast_nonneg j) hc.le).trans hprev
      have hξ_ge : b + c ≤ ξ (k * m' + 1 + j) ω := by
        rw [show k * m' + 1 + j = k * m' + j + 1 by omega]
        exact Set.mem_iInter₂.mp hkE j (Finset.mem_range.mpr hj_lt)
      have hstep_eq : k * m' + 1 + (j + 1) = (k * m' + 1 + j) + 1 := by omega
      rw [hstep_eq, lampertiDriftProcess_succ, lampertiStep_apply]
      have hfx := hf_lb _ hprev_nn
      calc ((j + 1 : ℕ) : ℝ) * c = (j : ℝ) * c + c := by push_cast; ring
        _ ≤ lampertiDriftProcess f x₀ ξ (k * m' + 1 + j) ω +
              f (lampertiDriftProcess f x₀ ξ (k * m' + 1 + j) ω) +
              ξ (k * m' + 1 + j) ω := by linarith
        _ ≤ max _ 0 := le_max_left _ _
  refine ⟨k * m' + 1 + m', ?_, hmR.trans (hclimb m' le_rfl)⟩
  calc N ≤ k := hkN
    _ ≤ k * m' := Nat.le_mul_of_pos_right k hm'_pos
    _ ≤ k * m' + 1 + m' := by omega

/-- **Lamperti's transience criterion (Lamperti 1960, Theorem 3.2(ii))**: let `f : ℝ → ℝ` be
measurable, let `x₀ : Ω → ℝ` be measurable, and let `ξ : ℕ → Ω → ℝ` be an i.i.d. sequence
independent of `x₀` with `∫ ξ₀ = 0`, `σ² := ∫ ξ₀² > 0`, and `∫ |ξ₀|^(2 + ε) < ∞` for some `ε > 0`.
If `f x ≥ θ * σ² / (2 * x)` for some `θ > 1` and all `x ≥ x_max` (`x_max > 0`), and `X` is almost
surely unbounded above (`∀ R, ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, R ≤ X n ω`, Lamperti's non-trapping
assumption `(2.1)`), then `X_n → +∞` almost surely. -/
theorem ae_tendsto_lampertiDriftProcess_atTop [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : Measurable f)
    {x₀ : Ω → ℝ} (hx₀ : Measurable x₀)
    {ξ : ℕ → Ω → ℝ} (hξ_meas : ∀ n, Measurable (ξ n))
    (hx₀_indep : IndepFun x₀ (fun ω n ↦ ξ n ω) μ) (hξ_indep : iIndepFun ξ μ)
    (hξ_id : ∀ n, IdentDistrib (ξ n) (ξ 0) μ μ)
    (hmean : ∫ ω, ξ 0 ω ∂μ = 0) (hvar : 0 < ∫ ω, ξ 0 ω ^ 2 ∂μ)
    {ε : ℝ} (hε : 0 < ε) (hmom : Integrable (fun ω ↦ |ξ 0 ω| ^ (2 + ε)) μ)
    {θ x_max : ℝ} (hθ : 1 < θ) (hxmax : 0 < x_max)
    (hf_lower : ∀ x ≥ x_max, θ * (∫ ω, ξ 0 ω ^ 2 ∂μ) / (2 * x) ≤ f x)
    (hunbdd : ∀ R : ℝ, ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, R ≤ lampertiDriftProcess f x₀ ξ n ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ lampertiDriftProcess f x₀ ξ n ω) atTop atTop := by
  set δ := min ε 1
  have hδ0 : 0 < δ := lt_min hε zero_lt_one
  have hint_δ : Integrable (fun ω ↦ |ξ 0 ω| ^ (2 + δ)) μ :=
    integrable_abs_rpow_of_le (hξ_meas 0) (by positivity)
      (add_le_add_right (min_le_left _ _) 2) hmom
  obtain ⟨hα0, M₀, _, hM₀_drift⟩ := exists_trW_drift_threshold hf (hξ_meas 0) hmean hvar
    hδ0 (min_le_right _ _) hint_δ hθ hxmax hf_lower
  set α := min ((θ - 1) / 2) (δ / 2)
  set ℱ := lampertiFiltration hx₀ hξ_meas
  set X := lampertiDriftProcess f x₀ ξ
  have hW_meas : Measurable (trW α) :=
    ((measurable_id.max measurable_const).add measurable_const).pow_const (-α)
  have hW_pos : ∀ x, 0 < trW α x := fun x ↦
    Real.rpow_pos_of_pos (by linarith [le_max_right x 0]) _
  have hW_le1 : ∀ x, trW α x ≤ 1 := fun x ↦
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [le_max_right x 0]) (by linarith)
  have hW_zero : Tendsto (trW α) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hα0).comp (tendsto_atTop_add_const_right atTop 1
      (tendsto_atTop_mono (fun x ↦ le_max_left x 0) tendsto_id))
  have hW_drift : ∀ n, ∀ᵐ ω ∂μ,
      M₀ ≤ X n ω → μ[fun ω' ↦ trW α (X (n + 1) ω') - trW α (X n ω') | ℱ n] ω ≤ 0 := fun n ↦ by
    have hΦ : Measurable fun p : ℝ × ℝ ↦ trW α (lampertiStep f p.1 p.2) - trW α p.1 :=
      (hW_meas.comp (measurable_lampertiStep hf)).sub (hW_meas.comp measurable_fst)
    have hint_diff : Integrable (fun ω ↦ trW α (X (n + 1) ω) - trW α (X n ω)) μ :=
      Integrable.mono' (integrable_const (2 : ℝ))
        ((hW_meas.comp (measurable_lampertiDriftProcess hf hx₀ hξ_meas (n + 1))).sub
          (hW_meas.comp (measurable_lampertiDriftProcess hf hx₀ hξ_meas n))).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> linarith [hW_pos (X (n + 1) ω), hW_le1 (X (n + 1) ω),
            hW_pos (X n ω), hW_le1 (X n ω)])
    have hint_step : Integrable (fun ω ↦ trW α (lampertiStep f (X n ω) (ξ n ω)) - trW α (X n ω))
        μ := by
      simpa only [X, lampertiDriftProcess_succ] using hint_diff
    have hce := condExp_comp_lampertiDriftProcess_ae_eq hf hx₀ hξ_meas hx₀_indep hξ_indep hξ_id
      hΦ n hint_step
    have heq : (fun ω' ↦ trW α (X (n + 1) ω') - trW α (X n ω')) =
        fun ω' ↦ trW α (lampertiStep f (X n ω') (ξ n ω')) - trW α (X n ω') := by
      ext ω'; dsimp only [X]; rw [lampertiDriftProcess_succ]
    filter_upwards [hce] with ω hω hMω
    rw [heq, hω]
    exact hM₀_drift (X n ω) hMω
  exact ae_tendsto_atTop_of_lyapunov_drift
    (stronglyAdapted_lampertiDriftProcess hf hx₀ hξ_meas)
    hW_meas hW_pos ⟨1, hW_le1⟩ (trW_antitone hα0) hW_zero hW_drift hunbdd

/-- **Lamperti's transience criterion with unbounded upper noise support**: when `f` is bounded
below on `[0, ∞)` and `ξ 0` has unbounded upper support (`∀ R, 0 < μ {ω | R < ξ 0 ω}`), the
non-trapping condition holds automatically and `X_n → +∞` almost surely. -/
theorem ae_tendsto_lampertiDriftProcess_atTop_of_unbounded [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : Measurable f) (hf_lb : ∃ b : ℝ, ∀ x ≥ 0, -b ≤ f x)
    {x₀ : Ω → ℝ} (hx₀ : Measurable x₀)
    {ξ : ℕ → Ω → ℝ} (hξ_meas : ∀ n, Measurable (ξ n))
    (hx₀_indep : IndepFun x₀ (fun ω n ↦ ξ n ω) μ) (hξ_indep : iIndepFun ξ μ)
    (hξ_id : ∀ n, IdentDistrib (ξ n) (ξ 0) μ μ)
    (hmean : ∫ ω, ξ 0 ω ∂μ = 0) (hvar : 0 < ∫ ω, ξ 0 ω ^ 2 ∂μ)
    {ε : ℝ} (hε : 0 < ε) (hmom : Integrable (fun ω ↦ |ξ 0 ω| ^ (2 + ε)) μ)
    {θ x_max : ℝ} (hθ : 1 < θ) (hxmax : 0 < x_max)
    (hf_lower : ∀ x ≥ x_max, θ * (∫ ω, ξ 0 ω ^ 2 ∂μ) / (2 * x) ≤ f x)
    (hsupp : ∀ R : ℝ, 0 < μ {ω | R < ξ 0 ω}) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ lampertiDriftProcess f x₀ ξ n ω) atTop atTop := by
  obtain ⟨b, hb⟩ := hf_lb
  have hpos : 0 < μ {ω | b + 1 ≤ ξ 0 ω} :=
    lt_of_lt_of_le (hsupp (b + 1)) (measure_mono fun _ (h : b + 1 < _) ↦ h.le)
  exact ae_tendsto_lampertiDriftProcess_atTop hf hx₀ hξ_meas hx₀_indep hξ_indep hξ_id
    hmean hvar hε hmom hθ hxmax hf_lower
    (ae_frequently_ge_lampertiDriftProcess_of_pos_step zero_lt_one hb hξ_meas hξ_indep hξ_id hpos)

/-- **Lamperti's transience criterion with nonnegative drift**: when `0 ≤ f x` for all `x ≥ 0`,
zero-mean positive-variance noise automatically yields a positive step probability, so the
non-trapping condition holds without unbounded noise support and `X_n → +∞` almost surely. -/
theorem ae_tendsto_lampertiDriftProcess_atTop_of_nonneg [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : Measurable f) (hf_nn : ∀ x ≥ 0, 0 ≤ f x)
    {x₀ : Ω → ℝ} (hx₀ : Measurable x₀)
    {ξ : ℕ → Ω → ℝ} (hξ_meas : ∀ n, Measurable (ξ n))
    (hx₀_indep : IndepFun x₀ (fun ω n ↦ ξ n ω) μ) (hξ_indep : iIndepFun ξ μ)
    (hξ_id : ∀ n, IdentDistrib (ξ n) (ξ 0) μ μ)
    (hmean : ∫ ω, ξ 0 ω ∂μ = 0) (hvar : 0 < ∫ ω, ξ 0 ω ^ 2 ∂μ)
    {ε : ℝ} (hε : 0 < ε) (hmom : Integrable (fun ω ↦ |ξ 0 ω| ^ (2 + ε)) μ)
    {θ x_max : ℝ} (hθ : 1 < θ) (hxmax : 0 < x_max)
    (hf_lower : ∀ x ≥ x_max, θ * (∫ ω, ξ 0 ω ^ 2 ∂μ) / (2 * x) ≤ f x) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ lampertiDriftProcess f x₀ ξ n ω) atTop atTop := by
  have hint1 : Integrable (ξ 0) μ := integrable_of_abs_rpow (hξ_meas 0) hε hmom
  obtain ⟨c, hc, hpos⟩ := measure_pos_of_integral_eq_zero_of_sq_pos hint1 hmean hvar
  have hf_lb : ∀ x ≥ 0, -(0 : ℝ) ≤ f x := fun x hx ↦ by simpa only [neg_zero] using hf_nn x hx
  have hpos' : 0 < μ {ω | (0 : ℝ) + c ≤ ξ 0 ω} := by simpa only [zero_add] using hpos
  exact ae_tendsto_lampertiDriftProcess_atTop hf hx₀ hξ_meas hx₀_indep hξ_indep hξ_id
    hmean hvar hε hmom hθ hxmax hf_lower
    (ae_frequently_ge_lampertiDriftProcess_of_pos_step hc hf_lb hξ_meas hξ_indep hξ_id hpos')

/-- Deterministic-initial-state form of Lamperti's transience criterion with unbounded upper noise
support. -/
theorem ae_tendsto_lampertiDriftProcess_const_of_unbounded [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : Measurable f) (hf_lb : ∃ b : ℝ, ∀ x ≥ 0, -b ≤ f x) (z₀ : ℝ)
    {ξ : ℕ → Ω → ℝ} (hξ_meas : ∀ n, Measurable (ξ n)) (hξ_indep : iIndepFun ξ μ)
    (hξ_id : ∀ n, IdentDistrib (ξ n) (ξ 0) μ μ)
    (hmean : ∫ ω, ξ 0 ω ∂μ = 0) (hvar : 0 < ∫ ω, ξ 0 ω ^ 2 ∂μ)
    {ε : ℝ} (hε : 0 < ε) (hmom : Integrable (fun ω ↦ |ξ 0 ω| ^ (2 + ε)) μ)
    {θ x_max : ℝ} (hθ : 1 < θ) (hxmax : 0 < x_max)
    (hf_lower : ∀ x ≥ x_max, θ * (∫ ω, ξ 0 ω ^ 2 ∂μ) / (2 * x) ≤ f x)
    (hsupp : ∀ R : ℝ, 0 < μ {ω | R < ξ 0 ω}) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ lampertiDriftProcess f (fun _ ↦ z₀) ξ n ω) atTop atTop :=
  ae_tendsto_lampertiDriftProcess_atTop_of_unbounded hf hf_lb measurable_const hξ_meas
    (indepFun_const_left z₀ (fun ω n ↦ ξ n ω)) hξ_indep hξ_id hmean hvar hε hmom hθ hxmax
    hf_lower hsupp

/-- Deterministic-initial-state form of Lamperti's transience criterion with nonnegative drift. -/
theorem ae_tendsto_lampertiDriftProcess_const_of_nonneg [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : Measurable f) (hf_nn : ∀ x ≥ 0, 0 ≤ f x) (z₀ : ℝ)
    {ξ : ℕ → Ω → ℝ} (hξ_meas : ∀ n, Measurable (ξ n)) (hξ_indep : iIndepFun ξ μ)
    (hξ_id : ∀ n, IdentDistrib (ξ n) (ξ 0) μ μ)
    (hmean : ∫ ω, ξ 0 ω ∂μ = 0) (hvar : 0 < ∫ ω, ξ 0 ω ^ 2 ∂μ)
    {ε : ℝ} (hε : 0 < ε) (hmom : Integrable (fun ω ↦ |ξ 0 ω| ^ (2 + ε)) μ)
    {θ x_max : ℝ} (hθ : 1 < θ) (hxmax : 0 < x_max)
    (hf_lower : ∀ x ≥ x_max, θ * (∫ ω, ξ 0 ω ^ 2 ∂μ) / (2 * x) ≤ f x) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ lampertiDriftProcess f (fun _ ↦ z₀) ξ n ω) atTop atTop :=
  ae_tendsto_lampertiDriftProcess_atTop_of_nonneg hf hf_nn measurable_const hξ_meas
    (indepFun_const_left z₀ (fun ω n ↦ ξ n ω)) hξ_indep hξ_id hmean hvar hε hmom hθ hxmax
    hf_lower

end LampertiTransience

/-! ### 2. Non-vacuity and sharpness witnesses on the infinite Rademacher product space -/

section Witnesses

private lemma rademacher_infinitePi_properties :
    let μ : Measure (ℕ → ℝ) :=
      Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
    let ξ : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
    IsProbabilityMeasure μ ∧ (∀ n, Measurable (ξ n)) ∧ iIndepFun ξ μ ∧
      (∀ n, IdentDistrib (ξ n) (ξ 0) μ μ) ∧
      (∫ ω, ξ 0 ω ∂μ = 0) ∧ (∫ ω, ξ 0 ω ^ 2 ∂μ = 1) ∧
      Integrable (fun ω ↦ |ξ 0 ω| ^ (3 : ℝ)) μ ∧ (∀ n, ∀ᵐ ω ∂μ, |ξ n ω| ≤ 1) := by
  intro μ ξ
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hmeas : ∀ n, Measurable (ξ n) := fun n ↦ measurable_pi_apply n
  have hindep : iIndepFun ξ μ := iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have hmap : ∀ n, μ.map (ξ n) = TauCeti.Probability.rademacherMeasure := fun n ↦
    Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) n
  have hid : ∀ n, IdentDistrib (ξ n) (ξ 0) μ μ := fun n ↦
    ⟨(hmeas n).aemeasurable, (hmeas 0).aemeasurable, by rw [hmap n, hmap 0]⟩
  have hmean : ∫ ω, ξ 0 ω ∂μ = 0 := by
    have h := integral_map (μ := μ) (hmeas 0).aemeasurable (f := fun x : ℝ ↦ x)
      measurable_id.stronglyMeasurable.aestronglyMeasurable
    rw [hmap 0, TauCeti.Probability.integral_id_rademacherMeasure] at h
    exact h.symm
  have hvar : ∫ ω, ξ 0 ω ^ 2 ∂μ = 1 := by
    have h := integral_map (μ := μ) (hmeas 0).aemeasurable (f := fun x : ℝ ↦ x ^ 2)
      (continuous_pow 2).measurable.stronglyMeasurable.aestronglyMeasurable
    rw [hmap 0, TauCeti.Probability.integral_pow_rademacherMeasure 2] at h
    simpa only [even_two, ↓reduceIte] using h.symm
  have hmom : Integrable (fun ω ↦ |ξ 0 ω| ^ (3 : ℝ)) μ := by
    have hrpow : Measurable fun ω ↦ |ξ 0 ω| ^ (3 : ℝ) :=
      (Real.continuous_rpow_const (by norm_num)).measurable.comp (hmeas 0).norm
    refine Integrable.mono' (integrable_const (1 : ℝ)) hrpow.aestronglyMeasurable
      ((TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hmap 0)).mono
        fun ω hω ↦ by rw [Real.norm_of_nonneg (by positivity)]; rcases hω with h | h <;> simp [h])
  have hae_le : ∀ n, ∀ᵐ ω ∂μ, |ξ n ω| ≤ 1 := fun n ↦
    (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hmap n)).mono
      fun ω hω ↦ by rcases hω with h | h <;> simp [h]
  exact ⟨hprob, hmeas, hindep, hid, hmean, hvar, hmom, hae_le⟩

/-- **Non-vacuity witness for Lamperti's critical dichotomy**: on the infinite i.i.d. Rademacher
product space `(ℕ → ℝ, ⨂ rademacherMeasure)` (where `σ² = 1`), the critical-boundary drift
`f_rec x = (2 * max x 1)⁻¹` (`θ = 1`) yields a recurrent Lamperti drift process with finite
threshold `C ≥ 0` visited infinitely often a.s. and `μ.real {X_n → +∞} = 0`, whereas the
supercritical drift `f_tr x = (max x 1)⁻¹` (`θ = 2 > 1`) yields a transient Lamperti drift process
satisfying `X_n → +∞` a.s. -/
theorem exists_recurrent_and_transient_lampertiDriftProcess :
    ∃ (μ : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure μ) (f_rec f_tr : ℝ → ℝ)
      (ξ : ℕ → (ℕ → ℝ) → ℝ),
      Measurable f_rec ∧ Measurable f_tr ∧ (∀ n, Measurable (ξ n)) ∧
      (∃ C ≥ 0, (∀ᵐ ω ∂μ, ∃ᶠ n in atTop,
          lampertiDriftProcess f_rec (fun _ ↦ 0) ξ n ω ≤ C) ∧
        μ.real {ω | Tendsto (fun n ↦ lampertiDriftProcess f_rec (fun _ ↦ 0) ξ n ω)
          atTop atTop} = 0) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ lampertiDriftProcess f_tr (fun _ ↦ 0) ξ n ω) atTop atTop) := by
  set μ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
  set ξ : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
  obtain ⟨hprob, hmeas, hindep, hid, hmean, hvar, hmom, _⟩ := rademacher_infinitePi_properties
  set f_rec : ℝ → ℝ := fun x ↦ (2 * max x 1)⁻¹
  set f_tr : ℝ → ℝ := fun x ↦ (max x 1)⁻¹
  have hf_rec_m : Measurable f_rec := ((measurable_id.max measurable_const).const_mul 2).inv
  have hf_tr_m : Measurable f_tr := (measurable_id.max measurable_const).inv
  have hmom' : Integrable (fun ω ↦ |ξ 0 ω| ^ (2 + (1 : ℝ))) μ := by
    simpa only [show (2 : ℝ) + 1 = 3 by norm_num] using hmom
  obtain ⟨C, hC0, hC⟩ := ae_frequently_lampertiDriftProcess_const_le hf_rec_m
    ⟨1, zero_le_one, fun x ↦ by
      rw [abs_of_nonneg (inv_nonneg.mpr (by linarith [le_max_right x 1]))]
      exact inv_le_one_of_one_le₀ (by linarith [le_max_right x 1])⟩
    hmeas hindep hid hmean (by linarith) zero_lt_one hmom' zero_lt_one
    (fun x hx ↦ by dsimp only [f_rec]; rw [max_eq_left hx, hvar, one_div])
  have htr := ae_tendsto_lampertiDriftProcess_const_of_nonneg hf_tr_m
    (fun x _ ↦ inv_nonneg.mpr (by linarith [le_max_right x 1])) 0
    hmeas hindep hid hmean (by linarith) zero_lt_one hmom'
    (by norm_num : (1 : ℝ) < 2) zero_lt_one
    (fun x hx ↦ by
      dsimp only [f_tr]; rw [max_eq_left hx, hvar]
      have hx_ne : x ≠ 0 := by linarith
      field_simp; exact le_rfl)
  exact ⟨μ, hprob, f_rec, f_tr, ξ, hf_rec_m, hf_tr_m, hmeas, ⟨C, hC0, hC 0⟩, htr⟩

/-- **Sharpness witness for Lamperti's non-trapping condition**: on the infinite i.i.d. Rademacher
product space (`σ² = 1`), the bounded measurable drift `f(x) = -2` on `(-∞, 10)` and `f(x) = 1/x`
on `[10, ∞)` satisfies `f(x) ≥ 2 * σ² / (2x)` for all `x ≥ 10` (`θ = 2 > 1`), yet starting from
`x₀ = 0` the trajectory is trapped identically at `0` almost surely (`∀ᵐ ω ∂μ, ∀ n, X_n ω = 0`),
demonstrating that Lamperti's non-trapping assumption `(2.1)` cannot be dropped for bounded noise
without a lower bound on `f` near the boundary. -/
theorem exists_trapped_lampertiDriftProcess_of_neg_drift :
    ∃ (μ : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure μ) (f : ℝ → ℝ) (ξ : ℕ → (ℕ → ℝ) → ℝ),
      Measurable f ∧ (∃ B ≥ 0, ∀ x, |f x| ≤ B) ∧
      (∀ n, Measurable (ξ n)) ∧ iIndepFun ξ μ ∧ (∀ n, IdentDistrib (ξ n) (ξ 0) μ μ) ∧
      (∫ ω, ξ 0 ω ∂μ = 0) ∧ (0 < ∫ ω, ξ 0 ω ^ 2 ∂μ) ∧
      (Integrable (fun ω ↦ |ξ 0 ω| ^ (2 + (1 : ℝ))) μ) ∧
      (∀ x ≥ (10 : ℝ), 2 * (∫ ω, ξ 0 ω ^ 2 ∂μ) / (2 * x) ≤ f x) ∧
      (∀ᵐ ω ∂μ, ∀ n, lampertiDriftProcess f (fun _ ↦ 0) ξ n ω = 0) := by
  set μ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
  set ξ : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
  obtain ⟨hprob, hmeas, hindep, hid, hmean, hvar, hmom, hae_le⟩ :=
    rademacher_infinitePi_properties
  set f : ℝ → ℝ := fun x ↦ if x < 10 then -2 else x⁻¹
  have hf_m : Measurable f := Measurable.ite measurableSet_Iio measurable_const measurable_inv
  have hf_bdd : ∃ B ≥ 0, ∀ x, |f x| ≤ B := ⟨2, by norm_num, fun x ↦ by
    dsimp only [f]; split_ifs with h
    · norm_num
    · push Not at h; rw [abs_of_nonneg (inv_nonneg.mpr (by linarith))]
      exact (inv_le_one_of_one_le₀ (by linarith)).trans (by norm_num)⟩
  have hmom' : Integrable (fun ω ↦ |ξ 0 ω| ^ (2 + (1 : ℝ))) μ := by
    simpa only [show (2 : ℝ) + 1 = 3 by norm_num] using hmom
  have hf_lower : ∀ x ≥ (10 : ℝ), 2 * (∫ ω, ξ 0 ω ^ 2 ∂μ) / (2 * x) ≤ f x := fun x hx ↦ by
    dsimp only [f]; rw [ite_eq_right_iff.mpr (fun hlt ↦ (hlt.not_ge hx).elim), hvar]
    have hx_ne : x ≠ 0 := by linarith
    field_simp; exact le_rfl
  have htrapped : ∀ᵐ ω ∂μ, ∀ n, lampertiDriftProcess f (fun _ ↦ 0) ξ n ω = 0 := by
    filter_upwards [ae_all_iff.mpr hae_le] with ω hω n
    induction n with
    | zero => simp [lampertiDriftProcess_zero]
    | succ n ih =>
      rw [lampertiDriftProcess_succ, ih, lampertiStep_apply, show f 0 = -2 by simp [f]]
      exact max_eq_right (by linarith [(abs_le.mp (hω n)).2])
  exact ⟨μ, hprob, f, ξ, hf_m, hf_bdd, hmeas, hindep, hid, hmean, by linarith, hmom', hf_lower,
    htrapped⟩

end Witnesses

end ProbabilityTheory
