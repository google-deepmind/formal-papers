module

public import PaperLib.Combinatorics.Enumerative.CentralBinomial
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-!
# Kazarinoff's Central Binomial Inequality and Asymptotic Equivalence

This module establishes D. K. Kazarinoff's sharp upper bound for central binomial coefficients,
$$\binom{2m}{m} < \frac{4^m}{\sqrt{\pi (m + 1 / 4)}} \qquad (m \in \mathbb{N}),$$
by proving that the Kazarinoff--Wallis ratio
$K_m = \left(m + \frac{1}{4}\right)\left(\frac{\binom{2m}{m}}{4^m}\right)^2$ is strictly
monotone increasing and converges to $1 / \pi$. It also proves the asymptotic equivalence
$\binom{2m}{m} \sim 4^m / \sqrt{\pi m}$ as $m \to \infty$ and establishes asymptotic sharpness of
the shift constant $1 / 4$ (every $c > 1 / 4$ violates the upper bound eventually).

## Main declarations

- `Nat.strictMono_add_quarter_mul_centralBinom_div_pow_sq`: strict monotonicity of
  $m \mapsto (m + 1 / 4) (\binom{2m}{m} / 4^m)^2$ on $\mathbb{N}$.
- `Nat.tendsto_add_quarter_mul_centralBinom_div_pow_sq`: limit
  $(m + 1 / 4) (\binom{2m}{m} / 4^m)^2 \to 1 / \pi$ as $m \to \infty$.
- `Nat.add_quarter_mul_centralBinom_div_pow_sq_lt_inv_pi`: strict inequality
  $(m + 1 / 4) (\binom{2m}{m} / 4^m)^2 < 1 / \pi$ for every $m \in \mathbb{N}$.
- `Nat.centralBinom_lt_four_pow_div_sqrt_pi_add_quarter`,
  `Nat.centralBinom_le_four_pow_div_sqrt_pi_add_quarter`,
  `Nat.two_mul_choose_lt_four_pow_div_sqrt_pi_add_quarter`,
  `Nat.two_mul_choose_le_four_pow_div_sqrt_pi_add_quarter`: Kazarinoff's sharp upper bound
  $\binom{2m}{m} < 4^m / \sqrt{\pi (m + 1 / 4)}$ for all $m \in \mathbb{N}$.
- `Nat.centralBinom_isEquivalent_four_pow_div_sqrt_pi_mul`: asymptotic equivalence
  $\binom{2m}{m} \sim 4^m / \sqrt{\pi m}$ as $m \to \infty$.
- `Nat.four_pow_div_sqrt_pi_add_lt_centralBinom_eventually`: asymptotic sharpness of $1 / 4$
  showing $4^m / \sqrt{\pi (m + c)} < \binom{2m}{m}$ eventually for every $c > 1 / 4$.

## References

* Gergő Nemes, *Simple error bounds for an asymptotic expansion of the partition function*,
  arXiv:2402.07115 (2024) (source licensed under CC BY 4.0).
-/

open Asymptotics Filter Finset
open scoped Asymptotics Nat Topology

namespace Nat

private noncomputable def kazarinoffSeq (m : ℕ) : ℝ :=
  ((m : ℝ) + 1 / 4) * ((m.centralBinom : ℝ) / 4 ^ m) ^ 2

private lemma centralBinom_div_four_pow_succ (m : ℕ) :
    ((m + 1).centralBinom : ℝ) / 4 ^ (m + 1) =
      ((2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1))) * ((m.centralBinom : ℝ) / 4 ^ m) := by
  have hnat := congrArg (Nat.cast : ℕ → ℝ) (Nat.succ_mul_centralBinom_succ m)
  push_cast at hnat
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  rw [pow_succ (4 : ℝ) m]
  field_simp [hm1, h4]
  linarith [hnat]

private lemma kazarinoffSeq_succ_sub (m : ℕ) :
    kazarinoffSeq (m + 1) - kazarinoffSeq m =
      kazarinoffSeq m / ((4 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2) ^ 2) := by
  simp only [kazarinoffSeq]
  rw [centralBinom_div_four_pow_succ, Nat.cast_add, Nat.cast_one]
  have hm1 : 4 * (m : ℝ) + 1 ≠ 0 := by positivity
  have hm2 : 2 * (m : ℝ) + 2 ≠ 0 := by positivity
  have hm1' : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hm1, hm2, hm1']
  ring

private lemma kazarinoffSeq_pos (m : ℕ) : 0 < kazarinoffSeq m := by
  simp only [kazarinoffSeq]
  have hcb : (0 : ℝ) < m.centralBinom := Nat.cast_pos.mpr m.centralBinom_pos
  positivity

private lemma kazarinoffSeq_eq_wallis (m : ℕ) :
    kazarinoffSeq m = ((m : ℝ) + 1 / 4) / (2 * (m : ℝ) + 1) / Real.Wallis.W m := by
  simp only [kazarinoffSeq]
  rw [wallis_W_eq_four_pow_div_centralBinom_sq]
  have hcb : (m.centralBinom : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.centralBinom_ne_zero
  have h4 : (4 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have h42 : (4 : ℝ) ^ (2 * m) = ((4 : ℝ) ^ m) ^ 2 := by rw [mul_comm, pow_mul]
  have hodd : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
  rw [h42]
  field_simp [hcb, h4, hodd]

/-- The Kazarinoff--Wallis sequence $m \mapsto (m + 1 / 4)(\binom{2m}{m} / 4^m)^2$ is strictly
increasing on $\mathbb{N}$. -/
public theorem strictMono_add_quarter_mul_centralBinom_div_pow_sq :
    StrictMono (fun m : ℕ ↦ ((m : ℝ) + 1 / 4) * ((m.centralBinom : ℝ) / 4 ^ m) ^ 2) := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  change kazarinoffSeq m < kazarinoffSeq (m + 1)
  rw [← sub_pos, kazarinoffSeq_succ_sub]
  have hden : 0 < (4 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2) ^ 2 :=
    mul_pos (add_pos_of_nonneg_of_pos (by positivity) one_pos)
      (sq_pos_of_pos (add_pos_of_nonneg_of_pos (by positivity) two_pos))
  exact _root_.div_pos (kazarinoffSeq_pos m) hden

/-- The Kazarinoff--Wallis sequence converges to $1 / \pi$ as $m \to \infty$. -/
public theorem tendsto_add_quarter_mul_centralBinom_div_pow_sq :
    Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1 / 4) * ((m.centralBinom : ℝ) / 4 ^ m) ^ 2)
      atTop (𝓝 (1 / Real.pi)) := by
  have hhalf : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1 / 4) / (2 * (m : ℝ) + 1)) atTop (𝓝 (1 / 2)) := by
    have hnum : Tendsto (fun m : ℕ ↦ 1 + (1 / 4 : ℝ) / (m : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have hden : Tendsto (fun m : ℕ ↦ 2 + (1 : ℝ) / (m : ℝ)) atTop (𝓝 (2 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have hdiv : Tendsto (fun m : ℕ ↦ (1 + (1 / 4 : ℝ) / (m : ℝ)) / (2 + (1 : ℝ) / (m : ℝ)))
        atTop (𝓝 ((1 + 0) / (2 + 0))) :=
      hnum.div hden (by norm_num)
    rw [add_zero, add_zero] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hm_ne]
  have hpi2 : Real.pi / 2 ≠ 0 := (half_pos Real.pi_pos).ne'
  have hlim : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1 / 4) / (2 * (m : ℝ) + 1) / Real.Wallis.W m)
      atTop (𝓝 ((1 / 2) / (Real.pi / 2))) :=
    hhalf.div Real.Wallis.tendsto_W_nhds_pi_div_two hpi2
  have hpi_lim : (1 / 2 : ℝ) / (Real.pi / 2) = 1 / Real.pi := by
    field_simp [Real.pi_ne_zero]
  rw [hpi_lim] at hlim
  exact hlim.congr fun m ↦ (kazarinoffSeq_eq_wallis m).symm

/-- For every $m \in \mathbb{N}$,
$(m + 1 / 4)(\binom{2m}{m} / 4^m)^2 < 1 / \pi$. -/
public theorem add_quarter_mul_centralBinom_div_pow_sq_lt_inv_pi (m : ℕ) :
    ((m : ℝ) + 1 / 4) * ((m.centralBinom : ℝ) / 4 ^ m) ^ 2 < 1 / Real.pi := by
  have hle : kazarinoffSeq (m + 1) ≤ 1 / Real.pi :=
    ge_of_tendsto tendsto_add_quarter_mul_centralBinom_div_pow_sq
      (eventually_atTop.mpr ⟨m + 1, fun j hj ↦
        strictMono_add_quarter_mul_centralBinom_div_pow_sq.monotone hj⟩)
  exact (strictMono_add_quarter_mul_centralBinom_div_pow_sq (Nat.lt_succ_self m)).trans_le hle

/-- **Kazarinoff's central binomial inequality**: for every $m \in \mathbb{N}$,
$$\binom{2m}{m} < \frac{4^m}{\sqrt{\pi (m + 1 / 4)}}.$$ -/
public theorem centralBinom_lt_four_pow_div_sqrt_pi_add_quarter (m : ℕ) :
    (m.centralBinom : ℝ) < 4 ^ m / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 4)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hq : 0 < (m : ℝ) + 1 / 4 := by positivity
  have hpq : 0 < Real.pi * ((m : ℝ) + 1 / 4) := mul_pos hpi hq
  have h4 : (4 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have hlt := add_quarter_mul_centralBinom_div_pow_sq_lt_inv_pi m
  have hsq : (m.centralBinom : ℝ) ^ 2 < (4 ^ m / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 4))) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hpq.le, lt_div_iff₀ hpq]
    rw [div_pow, lt_div_iff₀ hpi] at hlt
    have hmul : ((m : ℝ) + 1 / 4) * ((m.centralBinom : ℝ) ^ 2 / ((4 : ℝ) ^ m) ^ 2) * Real.pi *
        ((4 : ℝ) ^ m) ^ 2 < 1 * ((4 : ℝ) ^ m) ^ 2 :=
      mul_lt_mul_of_pos_right hlt (by positivity)
    field_simp [h4] at hmul
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

/-- Non-strict form of Kazarinoff's central binomial inequality:
$\binom{2m}{m} \le 4^m / \sqrt{\pi (m + 1 / 4)}$ for all $m \in \mathbb{N}$. -/
public theorem centralBinom_le_four_pow_div_sqrt_pi_add_quarter (m : ℕ) :
    (m.centralBinom : ℝ) ≤ 4 ^ m / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 4)) :=
  (centralBinom_lt_four_pow_div_sqrt_pi_add_quarter m).le

/-- Kazarinoff's central binomial inequality in `Nat.choose` form:
$\binom{2m}{m} < 4^m / \sqrt{\pi (m + 1 / 4)}$ for all $m \in \mathbb{N}$. -/
public theorem two_mul_choose_lt_four_pow_div_sqrt_pi_add_quarter (m : ℕ) :
    ((2 * m).choose m : ℝ) < 4 ^ m / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 4)) :=
  centralBinom_lt_four_pow_div_sqrt_pi_add_quarter m

/-- Non-strict `Nat.choose` form of Kazarinoff's central binomial inequality:
$\binom{2m}{m} \le 4^m / \sqrt{\pi (m + 1 / 4)}$ for all $m \in \mathbb{N}$. -/
public theorem two_mul_choose_le_four_pow_div_sqrt_pi_add_quarter (m : ℕ) :
    ((2 * m).choose m : ℝ) ≤ 4 ^ m / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 4)) :=
  (centralBinom_lt_four_pow_div_sqrt_pi_add_quarter m).le

/-- Standard asymptotic equivalence for central binomial coefficients:
$$\binom{2m}{m} \sim \frac{4^m}{\sqrt{\pi m}} \qquad (m \to \infty).$$ -/
public theorem centralBinom_isEquivalent_four_pow_div_sqrt_pi_mul :
    (fun m : ℕ ↦ (m.centralBinom : ℝ)) ~[atTop]
      (fun m : ℕ ↦ 4 ^ m / Real.sqrt (Real.pi * m)) := by
  refine isEquivalent_of_tendsto_one ?_
  have hlo : Tendsto (fun m : ℕ ↦ Real.sqrt ((m : ℝ) / ((m : ℝ) + 1 / 2))) atTop (𝓝 1) := by
    have hin : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((m : ℝ) + 1 / 2)) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (1 + (1 / 2 : ℝ) / (m : ℝ))) atTop
          (𝓝 (1 / (1 + 0))) :=
        tendsto_const_nhds.div
          (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
          (by norm_num)
      rw [add_zero, div_one] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hm_ne]
    have hsqrt : Tendsto (fun m : ℕ ↦ Real.sqrt ((m : ℝ) / ((m : ℝ) + 1 / 2))) atTop
        (𝓝 (Real.sqrt 1)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hin
    rwa [Real.sqrt_one] at hsqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hpi : 0 < Real.pi := Real.pi_pos
    have h4pos : (0 : ℝ) < 4 ^ m := by positivity
    have hlo_cb := four_pow_div_sqrt_pi_mul_lt_centralBinom m
    rw [Pi.div_apply, div_div_eq_mul_div, mul_comm (m.centralBinom : ℝ), le_div_iff₀ h4pos]
    calc Real.sqrt ((m : ℝ) / ((m : ℝ) + 1 / 2)) * 4 ^ m
        = Real.sqrt (Real.pi * m) * (4 ^ m / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2))) := by
          rw [Real.sqrt_div hm_pos.le, Real.sqrt_mul hpi.le, Real.sqrt_mul hpi.le]
          have hs1 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
          have hs2 : Real.sqrt ((m : ℝ) + 1 / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          field_simp [hs1, hs2]
      _ ≤ Real.sqrt (Real.pi * m) * (m.centralBinom : ℝ) := by
          gcongr
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hpi : 0 < Real.pi := Real.pi_pos
    have h4pos : (0 : ℝ) < 4 ^ m := by positivity
    have hhi_cb := centralBinom_lt_four_pow_div_sqrt_pi_mul hm
    rw [Pi.div_apply, div_div_eq_mul_div, mul_comm (m.centralBinom : ℝ), div_le_one h4pos]
    calc Real.sqrt (Real.pi * m) * (m.centralBinom : ℝ)
        ≤ Real.sqrt (Real.pi * m) * (4 ^ m / Real.sqrt (Real.pi * m)) := by
          gcongr
      _ = 4 ^ m := by
          have hs : Real.sqrt (Real.pi * m) ≠ 0 :=
            (Real.sqrt_pos.mpr (mul_pos hpi hm_pos)).ne'
          field_simp [hs]

private lemma sum_Ico_sub_eq (f : ℕ → ℝ) {m M : ℕ} (h : m ≤ M) :
    ∑ j ∈ Finset.Ico m M, (f (j + 1) - f j) = f M - f m := by
  rw [Finset.sum_Ico_eq_sub _ h, Finset.sum_range_sub, Finset.sum_range_sub]
  ring

/-- Asymptotic sharpness of Kazarinoff's constant $1 / 4$: for every $c > 1 / 4$, the reversed
inequality $4^m / \sqrt{\pi (m + c)} < \binom{2m}{m}$ holds for all sufficiently large $m$. -/
public theorem four_pow_div_sqrt_pi_add_lt_centralBinom_eventually {c : ℝ} (hc : 1 / 4 < c) :
    ∀ᶠ m : ℕ in atTop, 4 ^ m / Real.sqrt (Real.pi * ((m : ℝ) + c)) < (m.centralBinom : ℝ) := by
  have hstep : ∀ j : ℕ, 1 ≤ j →
      kazarinoffSeq (j + 1) - kazarinoffSeq j ≤
        (1 / (4 * Real.pi)) *
          (1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) - 1 / (((j : ℝ) + 2) * ((j : ℝ) + 3))) := by
    intro j hj
    have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
    have hpoly : 2 * ((j : ℝ) + 1) * ((j : ℝ) + 2) * ((j : ℝ) + 3) ≤
        (4 * (j : ℝ) + 1) * (2 * (j : ℝ) + 2) ^ 2 := by
      have hid : (4 * (j : ℝ) + 1) * (2 * (j : ℝ) + 2) ^ 2 -
          2 * ((j : ℝ) + 1) * ((j : ℝ) + 2) * ((j : ℝ) + 3) =
          2 * ((j : ℝ) + 1) * (7 * (j : ℝ) ^ 2 + 5 * (j : ℝ) - 4) := by ring
      have hnn : 0 ≤ 7 * (j : ℝ) ^ 2 + 5 * (j : ℝ) - 4 := by nlinarith
      linarith [mul_nonneg (by positivity : 0 ≤ 2 * ((j : ℝ) + 1)) hnn]
    have hK_lt : kazarinoffSeq j ≤ 1 / Real.pi :=
      (add_quarter_mul_centralBinom_div_pow_sq_lt_inv_pi j).le
    have htele : 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) - 1 / (((j : ℝ) + 2) * ((j : ℝ) + 3)) =
        2 / (((j : ℝ) + 1) * ((j : ℝ) + 2) * ((j : ℝ) + 3)) := by
      have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (j : ℝ) + 2 ≠ 0 := by positivity
      have h3 : (j : ℝ) + 3 ≠ 0 := by positivity
      field_simp [h1, h2, h3]
      ring
    rw [kazarinoffSeq_succ_sub, htele]
    calc kazarinoffSeq j / ((4 * (j : ℝ) + 1) * (2 * (j : ℝ) + 2) ^ 2)
        ≤ (1 / Real.pi) / ((4 * (j : ℝ) + 1) * (2 * (j : ℝ) + 2) ^ 2) := by
          gcongr
      _ ≤ (1 / Real.pi) / (2 * ((j : ℝ) + 1) * ((j : ℝ) + 2) * ((j : ℝ) + 3)) := by
          gcongr
      _ = (1 / (4 * Real.pi)) * (2 / (((j : ℝ) + 1) * ((j : ℝ) + 2) * ((j : ℝ) + 3))) := by
          have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
          have h2 : (j : ℝ) + 2 ≠ 0 := by positivity
          have h3 : (j : ℝ) + 3 ≠ 0 := by positivity
          field_simp [Real.pi_ne_zero, h1, h2, h3]
          ring
  have htail : ∀ {m : ℕ}, 1 ≤ m →
      1 / Real.pi - kazarinoffSeq m ≤ 1 / (4 * Real.pi * ((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
    intro m hm
    have hfin : ∀ M : ℕ, m ≤ M →
        kazarinoffSeq M - kazarinoffSeq m ≤
          1 / (4 * Real.pi * ((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
      intro M hM
      have hsum_eq : kazarinoffSeq M - kazarinoffSeq m =
          ∑ j ∈ Finset.Ico m M, (kazarinoffSeq (j + 1) - kazarinoffSeq j) :=
        (sum_Ico_sub_eq kazarinoffSeq hM).symm
      have hsum_ub :
          ∑ j ∈ Finset.Ico m M, (kazarinoffSeq (j + 1) - kazarinoffSeq j) ≤
            (1 / (4 * Real.pi)) * ∑ j ∈ Finset.Ico m M,
              (1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) - 1 / (((j : ℝ) + 2) * ((j : ℝ) + 3))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjm : 1 ≤ j := hm.trans (Finset.mem_Ico.mp hj).1
        exact hstep j hjm
      have htele_sum :
          ∑ j ∈ Finset.Ico m M,
              (1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) - 1 / (((j : ℝ) + 2) * ((j : ℝ) + 3))) =
            1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) - 1 / (((M : ℝ) + 1) * ((M : ℝ) + 2)) := by
        let g : ℕ → ℝ := fun k ↦ -(1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)))
        have hdiff : ∀ j : ℕ,
            g (j + 1) - g j =
              1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) - 1 / (((j : ℝ) + 2) * ((j : ℝ) + 3)) := by
          intro j
          simp only [g, Nat.cast_add, Nat.cast_one]
          ring
        simp_rw [← hdiff]
        rw [sum_Ico_sub_eq g hM]
        simp only [g]
        ring
      rw [hsum_eq]
      refine hsum_ub.trans ?_
      rw [htele_sum]
      have hnonneg : 0 ≤ 1 / (((M : ℝ) + 1) * ((M : ℝ) + 2)) := by positivity
      calc (1 / (4 * Real.pi)) *
              (1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) - 1 / (((M : ℝ) + 1) * ((M : ℝ) + 2)))
          ≤ (1 / (4 * Real.pi)) * (1 / (((m : ℝ) + 1) * ((m : ℝ) + 2))) := by
            gcongr
            linarith
        _ = 1 / (4 * Real.pi * ((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
            have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
            have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
            field_simp [Real.pi_ne_zero, hm1, hm2]
    have hlim : Tendsto (fun M : ℕ ↦ kazarinoffSeq M - kazarinoffSeq m)
        atTop (𝓝 (1 / Real.pi - kazarinoffSeq m)) :=
      tendsto_add_quarter_mul_centralBinom_div_pow_sq.sub tendsto_const_nhds
    exact le_of_tendsto hlim (eventually_atTop.mpr ⟨m, fun M hM ↦ hfin M hM⟩)
  have hlim_zero :
      Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1 / 2) / (4 * ((m : ℝ) + 1) * ((m : ℝ) + 2)))
        atTop (𝓝 0) := by
    have hhalf_recip : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have htwo_recip : Tendsto (fun m : ℕ ↦ (2 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hnum : Tendsto (fun m : ℕ ↦ 1 + (1 / 2 : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
      have h : Tendsto (fun m : ℕ ↦ 1 + (1 / 2 : ℝ) / (m : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add hhalf_recip
      rwa [add_zero] at h
    have hden2 : Tendsto (fun m : ℕ ↦ 1 + (2 : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
      have h : Tendsto (fun m : ℕ ↦ 1 + (2 : ℝ) / (m : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add htwo_recip
      rwa [add_zero] at h
    have hratio :
        Tendsto (fun m : ℕ ↦ (1 + (1 / 2 : ℝ) / (m : ℝ)) / (1 + (2 : ℝ) / (m : ℝ)))
          atTop (𝓝 1) := by
      have h := hnum.div hden2 one_ne_zero
      rwa [div_one] at h
    have hden1 : Tendsto (fun m : ℕ ↦ 4 * ((m : ℝ) + 1)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
        (by norm_num : (0 : ℝ) < 4)
    refine (hratio.div_atTop hden1).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hm_ne, hm1, hm2]
  have hev_lt : ∀ᶠ m : ℕ in atTop,
      ((m : ℝ) + 1 / 2) / (4 * ((m : ℝ) + 1) * ((m : ℝ) + 2)) < c - 1 / 4 :=
    hlim_zero.eventually (Iio_mem_nhds (sub_pos.mpr hc))
  filter_upwards [eventually_ge_atTop 1, hev_lt] with m hm hratio
  have hcb_lo := four_pow_div_sqrt_pi_mul_lt_centralBinom m
  have hpi : 0 < Real.pi := Real.pi_pos
  have h4pos : (0 : ℝ) < 4 ^ m := by positivity
  have hsq_lo : 1 / (Real.pi * ((m : ℝ) + 1 / 2)) < ((m.centralBinom : ℝ) / 4 ^ m) ^ 2 := by
    have hlt_sq : (4 ^ m / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2))) ^ 2 <
        (m.centralBinom : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hcb_lo (by positivity) two_ne_zero
    have hpi_m : 0 < Real.pi * ((m : ℝ) + 1 / 2) := by positivity
    rw [div_pow, Real.sq_sqrt hpi_m.le, div_lt_iff₀ hpi_m] at hlt_sq
    rw [div_pow, div_lt_div_iff₀ hpi_m (pow_pos h4pos 2), one_mul]
    exact hlt_sq
  have hgap_lt : 1 / Real.pi - kazarinoffSeq m <
      (c - 1 / 4) * ((m.centralBinom : ℝ) / 4 ^ m) ^ 2 := by
    calc 1 / Real.pi - kazarinoffSeq m
        ≤ 1 / (4 * Real.pi * ((m : ℝ) + 1) * ((m : ℝ) + 2)) := htail hm
      _ = (((m : ℝ) + 1 / 2) / (4 * ((m : ℝ) + 1) * ((m : ℝ) + 2))) *
            (1 / (Real.pi * ((m : ℝ) + 1 / 2))) := by
          have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
          have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
          have hm12 : (m : ℝ) + 1 / 2 ≠ 0 := by positivity
          field_simp [hpi.ne', hm1, hm2, hm12]
      _ < (c - 1 / 4) * ((m.centralBinom : ℝ) / 4 ^ m) ^ 2 :=
          mul_lt_mul' hratio.le hsq_lo (by positivity) (sub_pos.mpr hc)
  have hK_c : 1 / Real.pi < ((m : ℝ) + c) * ((m.centralBinom : ℝ) / 4 ^ m) ^ 2 := by
    have hcomb : ((m : ℝ) + c) * ((m.centralBinom : ℝ) / 4 ^ m) ^ 2 =
        kazarinoffSeq m + (c - 1 / 4) * ((m.centralBinom : ℝ) / 4 ^ m) ^ 2 := by
      simp only [kazarinoffSeq]
      ring
    linarith
  have hmc_pos : 0 < Real.pi * ((m : ℝ) + c) := by
    have : 0 < (m : ℝ) + c := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    exact mul_pos hpi this
  have hsq : (4 ^ m / Real.sqrt (Real.pi * ((m : ℝ) + c))) ^ 2 < (m.centralBinom : ℝ) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hmc_pos.le, div_lt_iff₀ hmc_pos]
    rw [div_pow, div_lt_iff₀ hpi] at hK_c
    have hmul : 1 * ((4 : ℝ) ^ m) ^ 2 <
        (((m : ℝ) + c) * ((m.centralBinom : ℝ) ^ 2 / ((4 : ℝ) ^ m) ^ 2) * Real.pi) *
          ((4 : ℝ) ^ m) ^ 2 :=
      mul_lt_mul_of_pos_right hK_c (pow_pos h4pos 2)
    calc ((4 : ℝ) ^ m) ^ 2
        = 1 * ((4 : ℝ) ^ m) ^ 2 := (one_mul _).symm
      _ < (((m : ℝ) + c) * ((m.centralBinom : ℝ) ^ 2 / ((4 : ℝ) ^ m) ^ 2) * Real.pi) *
            ((4 : ℝ) ^ m) ^ 2 := hmul
      _ = (m.centralBinom : ℝ) ^ 2 * (Real.pi * ((m : ℝ) + c)) := by
            field_simp [h4pos.ne']
  exact lt_of_pow_lt_pow_left₀ 2 (Nat.cast_nonneg _) hsq

end Nat
