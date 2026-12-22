module

public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries

/-!
# Rational Digamma Difference and Double Rational Beta Bounds

This module establishes the paired Gauss partial-fraction series for real digamma differences
$\psi(b) - \psi(a)$ ($a, b > 0$), Alzer's rational lower bounds for $\psi(x + 1) - \psi(x + s)$ on
$s \in (0, 1)$ together with strict reversal on $s > 1$, and Iv\'ady's sharp two-sided rational
bounds for Euler's beta function $B(x, y)$ on $(0, 1]^2$, including strict interior inequalities on
$(0, 1)^2$, exact boundary equality characterizations, and Alzer's rational upper bound.

## Main declarations

- `Real.hasSum_sub_div_mul_digamma_sub_digamma`: combined-denominator Gauss partial-fraction series
  $\sum_{k=0}^\infty (b - a) / ((a + k)(b + k)) = \psi(b) - \psi(a)$ for $a, b > 0$ (deduced from
  `Real.hasSum_digamma_sub_digamma` in `TauCeti`).
- `Real.div_lt_digamma_add_one_sub_digamma_add`, `Real.alzer_digamma_sub_gt`,
  `Real.digamma_add_one_sub_digamma_add_lt_div`, `Real.alzer_digamma_sub_lt`,
  `Real.one_third_lt_digamma_two_sub_digamma_three_halves`: Alzer's digamma difference inequalities
  for $0 < s < 1$, strict reversal for $s > 1$, and concrete evaluation at $(x, s) = (1, 1/2)$.
- `ProbabilityTheory.ivady_beta_lower_strict`, `ProbabilityTheory.ivady_beta_upper_strict`,
  `ProbabilityTheory.ivady_beta_lower`, `ProbabilityTheory.ivady_beta_upper`,
  `ProbabilityTheory.ivady_beta_lower_eq_iff`, `ProbabilityTheory.ivady_beta_upper_eq_iff`,
  `ProbabilityTheory.beta_lt_inv_mul_one_sub_ratio`,
  `ProbabilityTheory.beta_le_inv_mul_one_sub_ratio`: Iv\'ady's double rational beta bounds on
  $(0, 1)^2$ and $(0, 1]^2$, exact equality locus $x = 1 \lor y = 1$, and Alzer's rational upper
  bound.

## References

* Tiehong Zhao, Miaokun Wang, *A lower bound for the beta function*, arXiv:2305.02754 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Real

private theorem ne_neg_nat_of_pos {u : ℝ} (hu : 0 < u) : ∀ m : ℕ, u ≠ -(m : ℝ) := by
  intro m
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- **Combined-denominator Gauss series for real digamma differences**: for `0 < a` and `0 < b`,
`∑_{k=0}^∞ (b - a) / ((a + k) * (b + k))` has sum `ψ(b) - ψ(a)`. -/
theorem hasSum_sub_div_mul_digamma_sub_digamma {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasSum (fun k : ℕ ↦ (b - a) / ((a + k) * (b + k))) (digamma b - digamma a) := by
  refine (hasSum_digamma_sub_digamma (ne_neg_nat_of_pos hb)
    (ne_neg_nat_of_pos ha)).congr_fun fun k ↦ ?_
  have hak : a + k ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hbk : b + k ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  field_simp [hak, hbk]
  ring

private theorem hasSum_telescoping_inv_mul {u : ℝ} (hu : 0 < u) :
    HasSum (fun k : ℕ ↦ 1 / ((u + k) * (u + k + 1))) (1 / u) := by
  have hterm (k : ℕ) :
      1 / ((u + k) * (u + k + 1)) = 1 / (u + k) - 1 / (u + ((k + 1 : ℕ) : ℝ)) := by
    have h1 : u + k ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h2 : u + ((k + 1 : ℕ) : ℝ) ≠ 0 := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    push_cast
    field_simp [h1, h2]
    ring
  rw [_root_.hasSum_iff_tendsto_nat_of_nonneg fun k ↦ by
    have : 0 < u + k := by linarith [Nat.cast_nonneg (α := ℝ) k]
    positivity]
  have hsum (N : ℕ) :
      ∑ k ∈ Finset.range N, 1 / ((u + k) * (u + k + 1)) = 1 / u - 1 / (u + N) := by
    simp_rw [hterm]
    simpa [add_zero] using Finset.sum_range_sub' (fun k : ℕ ↦ 1 / (u + k)) N
  simp_rw [hsum]
  have hinv : Tendsto (fun N : ℕ ↦ 1 / (u + N)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop u tendsto_natCast_atTop_atTop)
  simpa only [sub_zero] using tendsto_const_nhds.sub hinv

/-- **Alzer's base digamma difference inequality**: for `0 < x` and `s ∈ (0, 1)`,
`(1 - s) / (x + s) < ψ(x + 1) - ψ(x + s)`. -/
theorem div_lt_digamma_add_one_sub_digamma_add {x s : ℝ} (hx : 0 < x) (hs : s ∈ Set.Ioo 0 1) :
    (1 - s) / (x + s) < digamma (x + 1) - digamma (x + s) := by
  have hxs : 0 < x + s := add_pos hx hs.1
  have hx1 : 0 < x + 1 := by linarith
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have hdig : HasSum (fun k : ℕ ↦ (1 - s) / ((x + s + k) * (x + 1 + k)))
      (digamma (x + 1) - digamma (x + s)) := by
    refine (hasSum_sub_div_mul_digamma_sub_digamma hxs hx1).congr_fun fun k ↦ ?_
    congr 1; ring
  have htel : HasSum (fun k : ℕ ↦ (1 - s) / ((x + s + k) * (x + s + k + 1)))
      ((1 - s) / (x + s)) := by
    have h := (hasSum_telescoping_inv_mul hxs).mul_left (1 - s)
    rw [mul_one_div] at h
    exact h.congr_fun fun k ↦ by ring
  have hterm_lt (k : ℕ) :
      (1 - s) / ((x + s + k) * (x + s + k + 1)) <
        (1 - s) / ((x + s + k) * (x + 1 + k)) := by
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have hd1 : 0 < (x + s + k) * (x + 1 + k) := mul_pos (by linarith) (by linarith)
    have hlt_den : (x + s + k) * (x + 1 + k) < (x + s + k) * (x + s + k + 1) :=
      mul_lt_mul_of_pos_left (by linarith [hs.1]) (by linarith)
    exact div_lt_div_of_pos_left h1s hd1 hlt_den
  exact hasSum_lt (fun k ↦ (hterm_lt k).le) (hterm_lt 0) htel hdig

private theorem digamma_add_one_sub_digamma_add_shift_nat (n : ℕ) {x s : ℝ} (hx : 0 < x)
    (hxs : 0 < x + s) :
    digamma (x + 1) - digamma (x + s) =
      digamma (x + n + 1) - digamma (x + n + s) +
        (1 - s) * ∑ i ∈ Finset.range n, 1 / ((x + i + 1) * (x + i + s)) := by
  have hx1 : 0 < x + 1 := by linarith
  have hrec1 := digamma_apply_add_nat (ne_neg_nat_of_pos hx1) n
  have hrecs := digamma_apply_add_nat (ne_neg_nat_of_pos hxs) n
  rw [show x + 1 + (n : ℝ) = x + n + 1 by ring] at hrec1
  rw [show x + s + (n : ℝ) = x + n + s by ring] at hrecs
  have hsum :
      ∑ i ∈ Finset.range n, ((x + s + i)⁻¹ - (x + 1 + i)⁻¹) =
        (1 - s) * ∑ i ∈ Finset.range n, 1 / ((x + i + 1) * (x + i + s)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
    have h1 : x + 1 + i ≠ 0 := by linarith
    have h2 : x + s + i ≠ 0 := by linarith
    have h1' : x + i + 1 ≠ 0 := by linarith
    have h2' : x + i + s ≠ 0 := by linarith
    field_simp [h1, h2, h1', h2']
    ring
  have hsub :
      (∑ i ∈ Finset.range n, (x + s + i)⁻¹) - ∑ i ∈ Finset.range n, (x + 1 + i)⁻¹ =
        (1 - s) * ∑ i ∈ Finset.range n, 1 / ((x + i + 1) * (x + i + s)) := by
    rw [← Finset.sum_sub_distrib, hsum]
  linarith

/-- **Alzer's iterated rational digamma difference inequality**: for every `n : ℕ`, `0 < x`, and
`s ∈ (0, 1)`,
`(1 - s) * (1 / (x + s + n) + ∑_{i < n} 1 / ((x + i + 1) * (x + i + s))) < ψ(x + 1) - ψ(x + s)`. -/
theorem alzer_digamma_sub_gt (n : ℕ) {x s : ℝ} (hx : 0 < x) (hs : s ∈ Set.Ioo 0 1) :
    (1 - s) * (1 / (x + s + n) +
        ∑ i ∈ Finset.range n, 1 / ((x + i + 1) * (x + i + s))) <
      digamma (x + 1) - digamma (x + s) := by
  have hxn : 0 < x + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hbase := div_lt_digamma_add_one_sub_digamma_add hxn hs
  rw [show (1 - s) / (x + n + s) = (1 - s) * (1 / (x + s + n)) by ring] at hbase
  rw [digamma_add_one_sub_digamma_add_shift_nat n hx (add_pos hx hs.1)]
  linarith

/-- **Reversed digamma difference inequality above `1`**: for `0 < x` and `1 < s`,
`ψ(x + 1) - ψ(x + s) < (1 - s) / (x + s)`. -/
theorem digamma_add_one_sub_digamma_add_lt_div {x s : ℝ} (hx : 0 < x) (hs : 1 < s) :
    digamma (x + 1) - digamma (x + s) < (1 - s) / (x + s) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hxs : 0 < x + s := add_pos hx hs0
  have hx1 : 0 < x + 1 := by linarith
  have hs1 : 0 < s - 1 := sub_pos.mpr hs
  have hdig : HasSum (fun k : ℕ ↦ (1 - s) / ((x + s + k) * (x + 1 + k)))
      (digamma (x + 1) - digamma (x + s)) := by
    refine (hasSum_sub_div_mul_digamma_sub_digamma hxs hx1).congr_fun fun k ↦ ?_
    congr 1; ring
  have htel : HasSum (fun k : ℕ ↦ (1 - s) / ((x + s + k) * (x + s + k + 1)))
      ((1 - s) / (x + s)) := by
    have h := (hasSum_telescoping_inv_mul hxs).mul_left (1 - s)
    rw [mul_one_div] at h
    exact h.congr_fun fun k ↦ by ring
  have hterm_lt (k : ℕ) :
      (1 - s) / ((x + s + k) * (x + 1 + k)) <
        (1 - s) / ((x + s + k) * (x + s + k + 1)) := by
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have hd1 : 0 < (x + s + k) * (x + 1 + k) := mul_pos (by linarith) (by linarith)
    have hlt_den : (x + s + k) * (x + 1 + k) < (x + s + k) * (x + s + k + 1) :=
      mul_lt_mul_of_pos_left (by linarith) (by linarith)
    have hpos_div :
        (s - 1) / ((x + s + k) * (x + s + k + 1)) <
          (s - 1) / ((x + s + k) * (x + 1 + k)) :=
      div_lt_div_of_pos_left hs1 hd1 hlt_den
    linarith [show (1 - s) / ((x + s + k) * (x + 1 + k)) =
        -((s - 1) / ((x + s + k) * (x + 1 + k))) by ring,
      show (1 - s) / ((x + s + k) * (x + s + k + 1)) =
        -((s - 1) / ((x + s + k) * (x + s + k + 1))) by ring]
  exact hasSum_lt (fun k ↦ (hterm_lt k).le) (hterm_lt 0) hdig htel

/-- **Reversed iterated rational digamma difference inequality above `1`**: for every `n : ℕ`,
`0 < x`, and `1 < s`,
`ψ(x + 1) - ψ(x + s) < (1 - s) * (1 / (x + s + n) + ∑_{i < n} 1 / ((x + i + 1) * (x + i + s)))`. -/
theorem alzer_digamma_sub_lt (n : ℕ) {x s : ℝ} (hx : 0 < x) (hs : 1 < s) :
    digamma (x + 1) - digamma (x + s) <
      (1 - s) * (1 / (x + s + n) +
        ∑ i ∈ Finset.range n, 1 / ((x + i + 1) * (x + i + s))) := by
  have hxn : 0 < x + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hbase := digamma_add_one_sub_digamma_add_lt_div hxn hs
  rw [show (1 - s) / (x + n + s) = (1 - s) * (1 / (x + s + n)) by ring] at hbase
  rw [digamma_add_one_sub_digamma_add_shift_nat n hx (add_pos hx (zero_lt_one.trans hs))]
  linarith

/-- Concrete evaluation of Alzer's digamma difference inequality at `x = 1` and `s = 1 / 2`:
`1 / 3 < ψ(2) - ψ(3 / 2)`. -/
theorem one_third_lt_digamma_two_sub_digamma_three_halves :
    (1 : ℝ) / 3 < digamma 2 - digamma (3 / 2) := by
  have h := div_lt_digamma_add_one_sub_digamma_add (x := 1) (s := 1 / 2)
    zero_lt_one ⟨by norm_num, by norm_num⟩
  norm_num at h
  exact h

end Real

namespace ProbabilityTheory

private theorem mul_mul_beta_div_add_eq_Gamma {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * y * beta x y / (x + y) =
      Real.Gamma (x + 1) * Real.Gamma (y + 1) / Real.Gamma (x + y + 1) := by
  have hxy : 0 < x + y := add_pos hx hy
  rw [beta, Real.Gamma_add_one hx.ne', Real.Gamma_add_one hy.ne', Real.Gamma_add_one hxy.ne']
  field_simp [hx.ne', hy.ne', hxy.ne', (Real.Gamma_pos_of_pos hxy).ne']

private theorem hasDerivAt_log_Gamma_comp {g : ℝ → ℝ} {t g' : ℝ} (hg : HasDerivAt g g' t)
    (hgt : 0 < g t) :
    HasDerivAt (fun s : ℝ ↦ Real.log (Real.Gamma (g s))) (Real.digamma (g t) * g') t := by
  have hpole : ∀ m : ℕ, g t ≠ -(m : ℝ) := by
    intro m; linarith [Nat.cast_nonneg (α := ℝ) m]
  exact (Real.hasDerivAt_log_Gamma hpole).comp t hg

private theorem ivady_beta_upper_strict_of_le {x y : ℝ} (hx0 : 0 < x) (hxy : x ≤ y)
    (hy1 : y < 1) :
    beta x y < (x + y) / (x * y * (1 + x * y)) := by
  have hy0 : 0 < y := hx0.trans_le hxy
  have hxy_pos : 0 < x + y := add_pos hx0 hy0
  let p : ℝ := x * y
  have hp0 : 0 < p := mul_pos hx0 hy0
  have hpx : p < x := by
    dsimp only [p]
    nlinarith
  let K : ℝ → ℝ := fun t ↦
    Real.log (Real.Gamma (t + 1)) + Real.log (Real.Gamma (p / t + 1)) -
      Real.log (Real.Gamma (t + p / t + 1))
  have hK_deriv : ∀ t ∈ Icc p x,
      HasDerivAt K
        ((Real.digamma (t + 1) - Real.digamma (t + p / t + 1)) -
          (p / t / t) * (Real.digamma (p / t + 1) - Real.digamma (t + p / t + 1))) t := by
    intro t ht
    have ht0 : 0 < t := hp0.trans_le ht.1
    have hpt0 : 0 < p / t := div_pos hp0 ht0
    have hd1 : HasDerivAt (fun s : ℝ ↦ s + 1) 1 t := (hasDerivAt_id t).add_const 1
    have hd_pt : HasDerivAt (fun s : ℝ ↦ p / s) (-(p / t ^ 2)) t := by
      simpa [div_eq_mul_inv, pow_two, mul_assoc] using (hasDerivAt_inv ht0.ne').const_mul p
    have hd2 : HasDerivAt (fun s : ℝ ↦ p / s + 1) (-(p / t ^ 2)) t := hd_pt.add_const 1
    have hd3 : HasDerivAt (fun s : ℝ ↦ s + p / s + 1) (1 - p / t ^ 2) t :=
      ((hasDerivAt_id t).add hd_pt).add_const 1
    have hL1 := hasDerivAt_log_Gamma_comp hd1 (by linarith)
    have hL2 := hasDerivAt_log_Gamma_comp hd2 (by linarith)
    have hL3 := hasDerivAt_log_Gamma_comp hd3 (by linarith)
    refine ((hL1.add hL2).sub hL3).congr_deriv ?_
    have : p / t ^ 2 = p / t / t := by rw [div_div, sq]
    rw [this]; ring
  have hK_cont : ContinuousOn K (Icc p x) :=
    fun t ht ↦ (hK_deriv t ht).continuousAt.continuousWithinAt
  have hK_anti : StrictAntiOn K (Icc p x) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc p x) hK_cont fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hK_deriv t ⟨ht.1.le, ht.2.le⟩).deriv]
    have ht0 : 0 < t := hp0.trans ht.1
    let u : ℝ := p / t
    have hu0 : 0 < u := div_pos hp0 ht0
    have hut : t < u := by
      dsimp only [u]
      rw [lt_div_iff₀ ht0]
      have htx : t < x := ht.2
      nlinarith
    have hs1 := Real.hasSum_sub_div_mul_digamma_sub_digamma
      (a := t + u + 1) (b := t + 1) (by linarith) (by linarith)
    have hs2 := (Real.hasSum_sub_div_mul_digamma_sub_digamma
      (a := t + u + 1) (b := u + 1) (by linarith) (by linarith)).mul_left (u / t)
    have hcomb := (hs1.sub hs2).congr_fun fun k ↦ by
      have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      have h1 : t + 1 + k ≠ 0 := by linarith
      have h2 : u + 1 + k ≠ 0 := by linarith
      have h3 : t + u + 1 + k ≠ 0 := by linarith
      have h_eq :
          (t + 1 - (t + u + 1)) / ((t + u + 1 + k) * (t + 1 + k)) -
            u / t * ((u + 1 - (t + u + 1)) / ((t + u + 1 + k) * (u + 1 + k))) =
          -(u * (u - t)) / ((t + 1 + k) * (u + 1 + k) * (t + u + 1 + k)) := by
        field_simp [ht0.ne', h1, h2, h3]
        ring
      exact h_eq.symm
    have hneg (k : ℕ) :
        -(u * (u - t)) / ((t + 1 + k) * (u + 1 + k) * (t + u + 1 + k)) < 0 := by
      have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      have hnum : 0 < u * (u - t) := mul_pos hu0 (sub_pos.mpr hut)
      have hden : 0 < (t + 1 + k) * (u + 1 + k) * (t + u + 1 + k) :=
        mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      exact div_neg_of_neg_of_pos (neg_neg_of_pos hnum) hden
    exact hasSum_lt (fun k ↦ (hneg k).le) (hneg 0) hcomb hasSum_zero
  have hKx_lt : K x < K p := hK_anti ⟨le_rfl, hpx.le⟩ ⟨hpx.le, le_rfl⟩ hpx
  have hpx_eq : p / x = y := by dsimp only [p]; field_simp [hx0.ne']
  have hpp_eq : p / p = 1 := div_self hp0.ne'
  have hGp1 : 0 < Real.Gamma (p + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hGx1 : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hGy1 : 0 < Real.Gamma (y + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hGxy1 : 0 < Real.Gamma (x + y + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hKp : K p = Real.log (1 / (1 + p)) := by
    have hG2 : Real.Gamma (p + 1 + 1) = (p + 1) * Real.Gamma (p + 1) :=
      Real.Gamma_add_one (by linarith)
    dsimp only [K]
    rw [hpp_eq, show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, Real.log_one, add_zero, hG2,
      ← Real.log_div hGp1.ne' (mul_ne_zero (by linarith) hGp1.ne')]
    congr 1
    field_simp [hGp1.ne', (by linarith : p + 1 ≠ 0)]
    ring
  have hKx : K x = Real.log (Real.Gamma (x + 1) * Real.Gamma (y + 1) / Real.Gamma (x + y + 1)) := by
    dsimp only [K]
    rw [hpx_eq, ← Real.log_mul hGx1.ne' hGy1.ne',
      ← Real.log_div (mul_ne_zero hGx1.ne' hGy1.ne') hGxy1.ne']
  rw [hKx, hKp] at hKx_lt
  have hrat_lt : Real.Gamma (x + 1) * Real.Gamma (y + 1) / Real.Gamma (x + y + 1) <
      1 / (1 + p) :=
    (Real.log_lt_log_iff (div_pos (mul_pos hGx1 hGy1) hGxy1) (by positivity)).mp hKx_lt
  rw [← mul_mul_beta_div_add_eq_Gamma hx0 hy0] at hrat_lt
  have h1p : 0 < 1 + p := by positivity
  rw [div_lt_iff₀ hxy_pos] at hrat_lt
  rw [lt_div_iff₀ (mul_pos (mul_pos hx0 hy0) h1p)]
  have hrat_lt' := mul_lt_mul_of_pos_right hrat_lt h1p
  dsimp only [p] at hrat_lt' ⊢
  have hrhs : 1 / (1 + x * y) * (x + y) * (1 + x * y) = x + y := by
    field_simp [(by positivity : 1 + x * y ≠ 0)]
  linarith

private theorem ivady_beta_lower_strict_of_le {x y : ℝ} (hx0 : 0 < x) (hxy : x ≤ y)
    (hy1 : y < 1) :
    (x + y - x * y) / (x * y) < beta x y := by
  have hy0 : 0 < y := hx0.trans_le hxy
  have hxy_pos : 0 < x + y := add_pos hx0 hy0
  have hxy_sub_pos : 0 < x + y - x * y := by nlinarith
  let c : ℝ := x * y / (x + y)
  have hc0 : 0 < c := div_pos (mul_pos hx0 hy0) hxy_pos
  have hc_half : c < 1 / 2 := by
    dsimp only [c]
    rw [div_lt_iff₀ hxy_pos]
    nlinarith
  have h1c : 0 < 1 - c := by linarith
  let t₀ : ℝ := c / (1 - c)
  have ht₀_eq : t₀ = x * y / (x + y - x * y) := by
    dsimp only [t₀, c]
    field_simp [hxy_pos.ne', hxy_sub_pos.ne']
  have hct₀ : c < t₀ := by
    dsimp only [t₀]
    rw [lt_div_iff₀ h1c]
    nlinarith
  have ht₀x : t₀ < x := by
    rw [ht₀_eq, div_lt_iff₀ hxy_sub_pos]
    have hdiff : x * (x + y - x * y) - x * y = x ^ 2 * (1 - y) := by ring
    have hpos : 0 < x ^ 2 * (1 - y) := mul_pos (sq_pos_of_pos hx0) (sub_pos.mpr hy1)
    linarith
  have h2cx : x ≤ 2 * c := by
    dsimp only [c]
    rw [show 2 * (x * y / (x + y)) = 2 * x * y / (x + y) by ring, le_div_iff₀ hxy_pos]
    nlinarith
  let w : ℝ → ℝ := fun t ↦ c * t / (t - c)
  have hw_deriv : ∀ t ∈ Icc t₀ x, HasDerivAt w (-(w t ^ 2 / t ^ 2)) t := by
    intro t ht
    have ht0 : 0 < t := (hc0.trans hct₀).trans_le ht.1
    have htc : 0 < t - c := sub_pos.mpr (hct₀.trans_le ht.1)
    have hnum : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    have hden : HasDerivAt (fun s : ℝ ↦ s - c) 1 t := (hasDerivAt_id t).sub_const c
    refine (hnum.div hden htc.ne').congr_deriv ?_
    dsimp only [w]
    field_simp [ht0.ne', htc.ne']
    ring
  let H : ℝ → ℝ := fun t ↦
    Real.log (Real.Gamma (t + 1)) + Real.log (Real.Gamma (w t + 1)) -
      Real.log (Real.Gamma (t + w t + 1))
  have hH_deriv : ∀ t ∈ Icc t₀ x,
      HasDerivAt H
        ((Real.digamma (t + 1) - Real.digamma (t + w t + 1)) -
          (w t ^ 2 / t ^ 2) * (Real.digamma (w t + 1) - Real.digamma (t + w t + 1))) t := by
    intro t ht
    have ht0 : 0 < t := (hc0.trans hct₀).trans_le ht.1
    have htc : 0 < t - c := sub_pos.mpr (hct₀.trans_le ht.1)
    have hwt0 : 0 < w t := div_pos (mul_pos hc0 ht0) htc
    have hd1 : HasDerivAt (fun s : ℝ ↦ s + 1) 1 t := (hasDerivAt_id t).add_const 1
    have hd2 : HasDerivAt (fun s : ℝ ↦ w s + 1) (-(w t ^ 2 / t ^ 2)) t :=
      (hw_deriv t ht).add_const 1
    have hd3 : HasDerivAt (fun s : ℝ ↦ s + w s + 1) (1 - w t ^ 2 / t ^ 2) t :=
      ((hasDerivAt_id t).add (hw_deriv t ht)).add_const 1
    have hL1 := hasDerivAt_log_Gamma_comp hd1 (by linarith)
    have hL2 := hasDerivAt_log_Gamma_comp hd2 (by linarith)
    have hL3 := hasDerivAt_log_Gamma_comp hd3 (by linarith)
    exact ((hL1.add hL2).sub hL3).congr_deriv (by ring)
  have hH_cont : ContinuousOn H (Icc t₀ x) :=
    fun t ht ↦ (hH_deriv t ht).continuousAt.continuousWithinAt
  have hH_mono : StrictMonoOn H (Icc t₀ x) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc t₀ x) hH_cont fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hH_deriv t ⟨ht.1.le, ht.2.le⟩).deriv]
    have ht0 : 0 < t := (hc0.trans hct₀).trans ht.1
    have htc : 0 < t - c := sub_pos.mpr (hct₀.trans ht.1)
    let u : ℝ := w t
    have hu0 : 0 < u := div_pos (mul_pos hc0 ht0) htc
    have hut : t < u := by
      have hdiff : u - t = t * (2 * c - t) / (t - c) := by
        dsimp only [u, w]
        field_simp [htc.ne']
        ring
      have h2ct : 0 < 2 * c - t := by linarith [ht.2]
      linarith [div_pos (mul_pos ht0 h2ct) htc]
    have hs1 := Real.hasSum_sub_div_mul_digamma_sub_digamma
      (a := t + u + 1) (b := t + 1) (by linarith) (by linarith)
    have hs2 := (Real.hasSum_sub_div_mul_digamma_sub_digamma
      (a := t + u + 1) (b := u + 1) (by linarith) (by linarith)).mul_left (u ^ 2 / t ^ 2)
    have hcomb := (hs1.sub hs2).congr_fun fun k ↦ by
      have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      have h1 : t + 1 + k ≠ 0 := by linarith
      have h2 : u + 1 + k ≠ 0 := by linarith
      have h3 : t + u + 1 + k ≠ 0 := by linarith
      have h_eq :
          (t + 1 - (t + u + 1)) / ((t + u + 1 + k) * (t + 1 + k)) -
            u ^ 2 / t ^ 2 * ((u + 1 - (t + u + 1)) / ((t + u + 1 + k) * (u + 1 + k))) =
          ((k : ℝ) + 1) * u * (u - t) /
            (t * (t + 1 + k) * (u + 1 + k) * (t + u + 1 + k)) := by
        field_simp [ht0.ne', h1, h2, h3]
        ring
      exact h_eq.symm
    have hpos (k : ℕ) :
        0 < ((k : ℝ) + 1) * u * (u - t) /
          (t * (t + 1 + k) * (u + 1 + k) * (t + u + 1 + k)) := by
      have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      have hnum : 0 < ((k : ℝ) + 1) * u * (u - t) :=
        mul_pos (mul_pos (by linarith) hu0) (sub_pos.mpr hut)
      have hden : 0 < t * (t + 1 + k) * (u + 1 + k) * (t + u + 1 + k) :=
        mul_pos (mul_pos (mul_pos ht0 (by linarith)) (by linarith)) (by linarith)
      exact div_pos hnum hden
    exact hasSum_lt (fun k ↦ (hpos k).le) (hpos 0) hasSum_zero hcomb
  have hHt₀_lt : H t₀ < H x := hH_mono ⟨le_rfl, ht₀x.le⟩ ⟨ht₀x.le, le_rfl⟩ ht₀x
  have ht₀_sub_c : t₀ - c = c ^ 2 / (1 - c) := by
    dsimp only [t₀]; field_simp [h1c.ne']; ring
  have hwt₀ : w t₀ = 1 := by
    rw [show w t₀ = c * t₀ / (t₀ - c) from rfl, ht₀_sub_c]
    dsimp only [t₀]; field_simp [hc0.ne', h1c.ne']
  have hx_sub_c : x - c = x ^ 2 / (x + y) := by
    dsimp only [c]; field_simp [hxy_pos.ne']; ring
  have hwx : w x = y := by
    rw [show w x = c * x / (x - c) from rfl, hx_sub_c]
    dsimp only [c]; field_simp [hx0.ne', hxy_pos.ne']
  have hGt₀ : 0 < Real.Gamma (t₀ + 1) := Real.Gamma_pos_of_pos (by linarith [hc0.trans hct₀])
  have hGx1 : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hGy1 : 0 < Real.Gamma (y + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hGxy1 : 0 < Real.Gamma (x + y + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hHt₀ : H t₀ = Real.log (1 - c) := by
    have ht₀1_pos : 0 < t₀ + 1 := by linarith [hc0.trans hct₀]
    have hG2 : Real.Gamma (t₀ + 1 + 1) = (t₀ + 1) * Real.Gamma (t₀ + 1) :=
      Real.Gamma_add_one ht₀1_pos.ne'
    dsimp only [H]
    rw [hwt₀, show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, Real.log_one, add_zero, hG2,
      ← Real.log_div hGt₀.ne' (mul_ne_zero ht₀1_pos.ne' hGt₀.ne')]
    congr 1
    dsimp only [t₀]
    field_simp [hGt₀.ne', h1c.ne']
    ring
  have hHx : H x = Real.log (Real.Gamma (x + 1) * Real.Gamma (y + 1) / Real.Gamma (x + y + 1)) := by
    dsimp only [H]
    rw [hwx, ← Real.log_mul hGx1.ne' hGy1.ne',
      ← Real.log_div (mul_ne_zero hGx1.ne' hGy1.ne') hGxy1.ne']
  rw [hHt₀, hHx] at hHt₀_lt
  have hrat_gt : 1 - c < Real.Gamma (x + 1) * Real.Gamma (y + 1) / Real.Gamma (x + y + 1) :=
    (Real.log_lt_log_iff h1c (div_pos (mul_pos hGx1 hGy1) hGxy1)).mp hHt₀_lt
  rw [← mul_mul_beta_div_add_eq_Gamma hx0 hy0] at hrat_gt
  have h1c_eq : 1 - c = (x + y - x * y) / (x + y) := by
    dsimp only [c]; field_simp [hxy_pos.ne']
  rw [h1c_eq, div_lt_div_iff_of_pos_right hxy_pos] at hrat_gt
  rw [div_lt_iff₀ (mul_pos hx0 hy0)]
  linarith

/-- **Iv\'ady's strict rational lower bound for Euler's beta function**: for `x, y ∈ (0, 1)`,
`(x + y - x * y) / (x * y) < B(x, y)`. -/
theorem ivady_beta_lower_strict {x y : ℝ} (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1) :
    (x + y - x * y) / (x * y) < beta x y := by
  rcases le_total x y with hxy | hyx
  · exact ivady_beta_lower_strict_of_le hx.1 hxy hy.2
  · have h := ivady_beta_lower_strict_of_le hy.1 hyx hx.2
    rwa [beta_comm, add_comm y x, mul_comm y x] at h

/-- **Iv\'ady's strict rational upper bound for Euler's beta function**: for `x, y ∈ (0, 1)`,
`B(x, y) < (x + y) / (x * y * (1 + x * y))`. -/
theorem ivady_beta_upper_strict {x y : ℝ} (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1) :
    beta x y < (x + y) / (x * y * (1 + x * y)) := by
  rcases le_total x y with hxy | hyx
  · exact ivady_beta_upper_strict_of_le hx.1 hxy hy.2
  · have h := ivady_beta_upper_strict_of_le hy.1 hyx hx.2
    rwa [beta_comm, add_comm y x, mul_comm y x] at h

private theorem beta_eq_ivady_lower_of_eq_one {x y : ℝ} (hx0 : 0 < x) (hy0 : 0 < y)
    (h1 : x = 1 ∨ y = 1) :
    beta x y = (x + y - x * y) / (x * y) := by
  rcases h1 with rfl | rfl
  · rw [beta_one_left hy0.le]; field_simp [hy0.ne']; ring
  · rw [beta_one_right hx0.le]; field_simp [hx0.ne']; ring

private theorem beta_eq_ivady_upper_of_eq_one {x y : ℝ} (hx0 : 0 < x) (hy0 : 0 < y)
    (h1 : x = 1 ∨ y = 1) :
    beta x y = (x + y) / (x * y * (1 + x * y)) := by
  rcases h1 with rfl | rfl
  · rw [beta_one_left hy0.le]; field_simp [hy0.ne', (by positivity : 1 + y ≠ 0)]
  · rw [beta_one_right hx0.le]; field_simp [hx0.ne', (by positivity : 1 + x ≠ 0)]; ring

/-- **Iv\'ady's rational lower bound for Euler's beta function on `(0, 1]²`**: for `x, y ∈ (0, 1]`,
`(x + y - x * y) / (x * y) ≤ B(x, y)`. -/
theorem ivady_beta_lower {x y : ℝ} (hx : x ∈ Set.Ioc 0 1) (hy : y ∈ Set.Ioc 0 1) :
    (x + y - x * y) / (x * y) ≤ beta x y := by
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · exact (beta_eq_ivady_lower_of_eq_one zero_lt_one hy.1 (Or.inl rfl)).symm.le
  · rcases eq_or_lt_of_le hy.2 with rfl | hy1
    · exact (beta_eq_ivady_lower_of_eq_one hx.1 zero_lt_one (Or.inr rfl)).symm.le
    · exact (ivady_beta_lower_strict ⟨hx.1, hx1⟩ ⟨hy.1, hy1⟩).le

/-- **Iv\'ady's rational upper bound for Euler's beta function on `(0, 1]²`**: for `x, y ∈ (0, 1]`,
`B(x, y) ≤ (x + y) / (x * y * (1 + x * y))`. -/
theorem ivady_beta_upper {x y : ℝ} (hx : x ∈ Set.Ioc 0 1) (hy : y ∈ Set.Ioc 0 1) :
    beta x y ≤ (x + y) / (x * y * (1 + x * y)) := by
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · exact (beta_eq_ivady_upper_of_eq_one zero_lt_one hy.1 (Or.inl rfl)).le
  · rcases eq_or_lt_of_le hy.2 with rfl | hy1
    · exact (beta_eq_ivady_upper_of_eq_one hx.1 zero_lt_one (Or.inr rfl)).le
    · exact (ivady_beta_upper_strict ⟨hx.1, hx1⟩ ⟨hy.1, hy1⟩).le

/-- **Equality characterization in Iv\'ady's lower beta bound**: for `x, y ∈ (0, 1]`,
`B(x, y) = (x + y - x * y) / (x * y)` holds if and only if `x = 1 ∨ y = 1`. -/
theorem ivady_beta_lower_eq_iff {x y : ℝ} (hx : x ∈ Set.Ioc 0 1) (hy : y ∈ Set.Ioc 0 1) :
    beta x y = (x + y - x * y) / (x * y) ↔ x = 1 ∨ y = 1 := by
  refine ⟨fun heq ↦ ?_, beta_eq_ivady_lower_of_eq_one hx.1 hy.1⟩
  by_contra hne
  push Not at hne
  exact (ivady_beta_lower_strict ⟨hx.1, lt_of_le_of_ne hx.2 hne.1⟩
    ⟨hy.1, lt_of_le_of_ne hy.2 hne.2⟩).ne' heq

/-- **Equality characterization in Iv\'ady's upper beta bound**: for `x, y ∈ (0, 1]`,
`B(x, y) = (x + y) / (x * y * (1 + x * y))` holds if and only if `x = 1 ∨ y = 1`. -/
theorem ivady_beta_upper_eq_iff {x y : ℝ} (hx : x ∈ Set.Ioc 0 1) (hy : y ∈ Set.Ioc 0 1) :
    beta x y = (x + y) / (x * y * (1 + x * y)) ↔ x = 1 ∨ y = 1 := by
  refine ⟨fun heq ↦ ?_, beta_eq_ivady_upper_of_eq_one hx.1 hy.1⟩
  by_contra hne
  push Not at hne
  exact (ivady_beta_upper_strict ⟨hx.1, lt_of_le_of_ne hx.2 hne.1⟩
    ⟨hy.1, lt_of_le_of_ne hy.2 hne.2⟩).ne heq

private theorem alzer_sub_ivady_upper_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1 / (x * y) * (1 - (1 - x) * (1 - y) / ((1 + x) * (1 + y))) -
        (x + y) / (x * y * (1 + x * y)) =
      (x + y) * (1 - x) * (1 - y) / (x * y * (1 + x) * (1 + y) * (1 + x * y)) := by
  have hx1 : 1 + x ≠ 0 := by positivity
  have hy1 : 1 + y ≠ 0 := by positivity
  have hxy1 : 1 + x * y ≠ 0 := by positivity
  field_simp [hx.ne', hy.ne', hx1, hy1, hxy1]
  ring

/-- **Alzer's strict rational upper bound (`β = 1`) on `(0, 1)²`**: for `x, y ∈ (0, 1)`,
`B(x, y) < (1 / (x * y)) * (1 - (1 - x) * (1 - y) / ((1 + x) * (1 + y)))`. -/
theorem beta_lt_inv_mul_one_sub_ratio {x y : ℝ} (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1) :
    beta x y < 1 / (x * y) * (1 - (1 - x) * (1 - y) / ((1 + x) * (1 + y))) := by
  have hup := ivady_beta_upper_strict hx hy
  have hdiff := alzer_sub_ivady_upper_eq hx.1 hy.1
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have h1y : 0 < 1 - y := sub_pos.mpr hy.2
  have hx0 : 0 < x := hx.1
  have hy0 : 0 < y := hy.1
  have hpos : 0 < (x + y) * (1 - x) * (1 - y) / (x * y * (1 + x) * (1 + y) * (1 + x * y)) := by
    positivity
  linarith

/-- **Alzer's rational upper bound (`β = 1`) on `(0, 1]²`**: for `x, y ∈ (0, 1]`,
`B(x, y) ≤ (1 / (x * y)) * (1 - (1 - x) * (1 - y) / ((1 + x) * (1 + y)))`. -/
theorem beta_le_inv_mul_one_sub_ratio {x y : ℝ} (hx : x ∈ Set.Ioc 0 1) (hy : y ∈ Set.Ioc 0 1) :
    beta x y ≤ 1 / (x * y) * (1 - (1 - x) * (1 - y) / ((1 + x) * (1 + y))) := by
  have hup := ivady_beta_upper hx hy
  have hdiff := alzer_sub_ivady_upper_eq hx.1 hy.1
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have h1y : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
  have hx0 : 0 < x := hx.1
  have hy0 : 0 < y := hy.1
  have hnn : 0 ≤ (x + y) * (1 - x) * (1 - y) / (x * y * (1 + x) * (1 + y) * (1 + x * y)) := by
    positivity
  linarith

end ProbabilityTheory
