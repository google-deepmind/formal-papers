module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Combinatorics.Enumerative.Stirling

import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Fixed-Column Asymptotics of Stirling Numbers of the Second Kind

This module develops characteristic-zero field versions of the alternating-sum formula for Stirling
numbers of the second kind, sharp quantitative two-sided bounds obtained via the twelvefold-way
surjection enumeration, and the classical fixed-column asymptotic equivalence
$\genfrac{\{}{\}}{0pt}{}{n}{r} \sim r^n / r!$ as $n \to \infty$ for fixed $r \ge 1$.

## Main declarations

- `Nat.stirlingSecond_eq_sum_range_div_mul_factorial`,
  `Nat.stirlingSecond_eq_sum_Icc_div_mul_factorial`,
  `Nat.stirlingSecond_sub_pow_div_factorial`: alternating-sum identities and leading-term remainder
  for `Nat.stirlingSecond n r` over any characteristic-zero field `K`.
- `Nat.factorial_mul_stirlingSecond_le_pow`, `Nat.pow_le_factorial_mul_stirlingSecond_add`,
  `Nat.stirlingSecond_le_pow_div_factorial`, `Nat.pow_div_factorial_sub_le_stirlingSecond`,
  `Nat.abs_stirlingSecond_sub_pow_div_factorial_le`,
  `Nat.abs_stirlingSecond_div_pow_div_factorial_sub_one_le`: quantitative upper, lower, absolute,
  and relative error bounds for $\genfrac{\{}{\}}{0pt}{}{n}{r}$ relative to $r^n / r!$.
- `Nat.tendsto_stirlingSecond_div_pow_div_factorial`,
  `Nat.isEquivalent_stirlingSecond_pow_div_factorial`,
  `Nat.tendsto_factorial_mul_stirlingSecond_div_pow`: fixed-column ratio limits and asymptotic
  equivalence $\genfrac{\{}{\}}{0pt}{}{n}{r} \sim r^n / r!$ as $n \to \infty$ for $1 \le r$.
- `Nat.stirlingSecond_succ_two`, `Nat.stirlingSecond_asymptotics_witnesses`: explicit column-2
  evaluation and sharpness/non-vacuity witnesses for $r = 0, 1, 2$ and $n = 0$.
-/

@[expose] public section

open scoped Asymptotics Finset Topology

namespace Nat

/-! ### Characteristic-zero alternating-sum formulas -/

section AlternatingSum

variable {K : Type*} [Field K] [CharZero K]

/-- Over any field `K` of characteristic zero, the Stirling number of the second kind satisfies
$\genfrac{\{}{\}}{0pt}{}{n}{r} = \sum_{k=0}^{r} (-1)^{r - k} \frac{k^n}{k! (r - k)!}$ for all
$n, r \in \mathbb{N}$. -/
theorem stirlingSecond_eq_sum_range_div_mul_factorial (n r : ℕ) :
    (n.stirlingSecond r : K) =
      ∑ k ∈ Finset.range (r + 1),
        (-1 : K) ^ (r - k) * ((k : K) ^ n / ((k.factorial : K) * ((r - k).factorial : K))) := by
  have hcast := congrArg (Int.cast (R := K)) (factorial_mul_stirlingSecond_eq_alternating_sum n r)
  simp only [Int.cast_natCast, Nat.cast_mul, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one] at hcast
  have hr_ne : (r.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 r.factorial_ne_zero
  have hdiv : (n.stirlingSecond r : K) =
      (∑ k ∈ Finset.range (r + 1), (-1 : K) ^ (r - k) * (r.choose k : K) * (k : K) ^ n) /
        (r.factorial : K) := by
    rw [eq_div_iff hr_ne, mul_comm, hcast]
  rw [hdiv, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkr : k ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hchoose : (r.choose k : K) * (k.factorial : K) * ((r - k).factorial : K) =
      (r.factorial : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkr
  have hch_ne : (r.choose k : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hkr).ne'
  have hk_ne : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have hrk_ne : ((r - k).factorial : K) ≠ 0 := Nat.cast_ne_zero.2 (r - k).factorial_ne_zero
  rw [← hchoose]
  field_simp [hch_ne, hk_ne, hrk_ne]

/-- Over any field `K` of characteristic zero, for every $n \ge 1$ and $r \in \mathbb{N}$, the
$k = 0$ term vanishes and the alternating-sum formula restricts to $1 \le k \le r$:
$\genfrac{\{}{\}}{0pt}{}{n}{r} = \sum_{k=1}^{r} (-1)^{r - k} \frac{k^n}{k! (r - k)!}$. -/
theorem stirlingSecond_eq_sum_Icc_div_mul_factorial {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    (n.stirlingSecond r : K) =
      ∑ k ∈ Finset.Icc 1 r,
        (-1 : K) ^ (r - k) * ((k : K) ^ n / ((k.factorial : K) * ((r - k).factorial : K))) := by
  rw [stirlingSecond_eq_sum_range_div_mul_factorial]
  have hset : Finset.range (r + 1) = insert 0 (Finset.Icc 1 r) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0_notMem : (0 : ℕ) ∉ Finset.Icc 1 r := by simp
  rw [hset, Finset.sum_insert h0_notMem, Nat.cast_zero, zero_pow (by omega : n ≠ 0), zero_div,
    mul_zero, zero_add]

/-- Over any field `K` of characteristic zero, peeling off the leading $k = r$ term in the
alternating-sum formula expresses the remainder
$\genfrac{\{}{\}}{0pt}{}{n}{r} - r^n / r!$ as an alternating sum over $0 \le k < r$. -/
theorem stirlingSecond_sub_pow_div_factorial (n r : ℕ) :
    (n.stirlingSecond r : K) - (r : K) ^ n / (r.factorial : K) =
      ∑ k ∈ Finset.range r,
        (-1 : K) ^ (r - k) * ((k : K) ^ n / ((k.factorial : K) * ((r - k).factorial : K))) := by
  rw [stirlingSecond_eq_sum_range_div_mul_factorial, Finset.sum_range_succ]
  simp

end AlternatingSum

/-! ### Quantitative upper, lower, and error bounds -/

section QuantitativeBounds

/-- Combinatorial upper bound $r! \genfrac{\{}{\}}{0pt}{}{n}{r} \le r^n$ for all
$n, r \in \mathbb{N}$: the surjections $\mathrm{Fin}\, n \twoheadrightarrow \mathrm{Fin}\, r$ form
a subset of all maps $\mathrm{Fin}\, n \to \mathrm{Fin}\, r$. -/
theorem factorial_mul_stirlingSecond_le_pow (n r : ℕ) :
    r.factorial * n.stirlingSecond r ≤ r ^ n := by
  have hsurj := Finset.card_filter_surjective (α := Fin n) (β := Fin r)
  simp only [Fintype.card_fin] at hsurj
  rw [← hsurj]
  calc
    #{f : Fin n → Fin r | Function.Surjective f}
        ≤ #(Finset.univ : Finset (Fin n → Fin r)) := Finset.card_filter_le _ _
    _ = r ^ n := by simp

/-- Combinatorial union-bound lower estimate
$r^n \le r! \genfrac{\{}{\}}{0pt}{}{n}{r} + r (r - 1)^n$ for all $n, r \in \mathbb{N}$: every
non-surjective map $\mathrm{Fin}\, n \to \mathrm{Fin}\, r$ omits at least one codomain value. -/
theorem pow_le_factorial_mul_stirlingSecond_add (n r : ℕ) :
    r ^ n ≤ r.factorial * n.stirlingSecond r + r * (r - 1) ^ n := by
  have hsurj := Finset.card_filter_surjective (α := Fin n) (β := Fin r)
  simp only [Fintype.card_fin] at hsurj
  have hsplit :
      #{f : Fin n → Fin r | Function.Surjective f} +
        #{f : Fin n → Fin r | ¬Function.Surjective f} = r ^ n := by
    rw [Finset.card_filter_add_card_filter_not]
    simp
  rw [← hsplit, hsurj]
  refine Nat.add_le_add_left ?_ _
  have hsub : Finset.univ.filter (fun f : Fin n → Fin r ↦ ¬Function.Surjective f) ⊆
      Finset.univ.biUnion fun b : Fin r ↦ Finset.univ.filter (fun f : Fin n → Fin r ↦
        ∀ x : Fin n, f x ≠ b) := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.Surjective, not_forall,
      not_exists] at hf
    obtain ⟨b, hb⟩ := hf
    exact Finset.mem_biUnion.2 ⟨b, Finset.mem_univ b,
      Finset.mem_filter.2 ⟨Finset.mem_univ f, hb⟩⟩
  have hcard_avoid : ∀ b : Fin r,
      #{f : Fin n → Fin r | ∀ x : Fin n, f x ≠ b} = (r - 1) ^ n := by
    intro b
    rw [← Fintype.card_subtype]
    let e : {f : Fin n → Fin r // ∀ x : Fin n, f x ≠ b} ≃ (Fin n → {y : Fin r // y ≠ b}) :=
      { toFun := fun f x ↦ ⟨f.val x, f.property x⟩
        invFun := fun g ↦ ⟨fun x ↦ (g x).val, fun x ↦ (g x).property⟩
        left_inv := fun f ↦ Subtype.ext rfl
        right_inv := fun g ↦ funext fun x ↦ Subtype.ext rfl }
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, Fintype.card_fin, Fintype.card_fin]
  calc
    #{f : Fin n → Fin r | ¬Function.Surjective f}
        ≤ #(Finset.univ.biUnion fun b : Fin r ↦
            Finset.univ.filter (fun f : Fin n → Fin r ↦ ∀ x : Fin n, f x ≠ b)) :=
          Finset.card_le_card hsub
    _ ≤ ∑ b : Fin r, #{f : Fin n → Fin r | ∀ x : Fin n, f x ≠ b} := Finset.card_biUnion_le
    _ = ∑ _b : Fin r, (r - 1) ^ n := Finset.sum_congr rfl fun b _ ↦ hcard_avoid b
    _ = r * (r - 1) ^ n := by simp

/-- Real-valued upper bound $\genfrac{\{}{\}}{0pt}{}{n}{r} \le r^n / r!$ for all
$n, r \in \mathbb{N}$. -/
theorem stirlingSecond_le_pow_div_factorial (n r : ℕ) :
    (n.stirlingSecond r : ℝ) ≤ (r : ℝ) ^ n / (r.factorial : ℝ) := by
  have hr_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.2 r.factorial_pos
  rw [le_div_iff₀ hr_pos, mul_comm]
  exact_mod_cast factorial_mul_stirlingSecond_le_pow n r

/-- Quantitative lower bound
$r^n / r! - (r - 1)^n / (r - 1)! \le \genfrac{\{}{\}}{0pt}{}{n}{r}$ for all $n \in \mathbb{N}$
and $r \ge 1$. -/
theorem pow_div_factorial_sub_le_stirlingSecond (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (r : ℝ) ^ n / (r.factorial : ℝ) - ((r : ℝ) - 1) ^ n / ((r - 1).factorial : ℝ) ≤
      (n.stirlingSecond r : ℝ) := by
  have hr_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.2 r.factorial_pos
  have hfac : (r.factorial : ℝ) = (r : ℝ) * ((r - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : r ≠ 0)).symm
  have hsub_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub hr, Nat.cast_one]
  have hnat : (r : ℝ) ^ n ≤
      (r.factorial : ℝ) * (n.stirlingSecond r : ℝ) + (r : ℝ) * ((r : ℝ) - 1) ^ n := by
    rw [← hsub_cast]
    exact_mod_cast pow_le_factorial_mul_stirlingSecond_add n r
  have hdiv : (r : ℝ) ^ n / (r.factorial : ℝ) ≤
      (n.stirlingSecond r : ℝ) + ((r : ℝ) - 1) ^ n / ((r - 1).factorial : ℝ) := by
    rw [div_le_iff₀ hr_pos, add_mul, mul_comm (n.stirlingSecond r : ℝ)]
    have hpred_ne : ((r - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (r - 1).factorial_ne_zero
    have hterm : ((r : ℝ) - 1) ^ n / ((r - 1).factorial : ℝ) * (r.factorial : ℝ) =
        (r : ℝ) * ((r : ℝ) - 1) ^ n := by
      rw [hfac]
      field_simp [hpred_ne]
    linarith
  linarith

/-- Quantitative absolute error bound
$\left|\genfrac{\{}{\}}{0pt}{}{n}{r} - \frac{r^n}{r!}\right| \le \frac{(r - 1)^n}{(r - 1)!}$
for all $n \in \mathbb{N}$ and $r \ge 1$. -/
theorem abs_stirlingSecond_sub_pow_div_factorial_le (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    |(n.stirlingSecond r : ℝ) - (r : ℝ) ^ n / (r.factorial : ℝ)| ≤
      ((r : ℝ) - 1) ^ n / ((r - 1).factorial : ℝ) := by
  have hle := stirlingSecond_le_pow_div_factorial n r
  have hge := pow_div_factorial_sub_le_stirlingSecond n hr
  rw [abs_of_nonpos (sub_nonpos.2 hle)]
  linarith

/-- Quantitative relative error bound
$\left|\frac{\genfrac{\{}{\}}{0pt}{}{n}{r}}{r^n / r!} - 1\right|
\le r \left(\frac{r - 1}{r}\right)^n$ for all $n \in \mathbb{N}$ and $r \ge 1$. -/
theorem abs_stirlingSecond_div_pow_div_factorial_sub_one_le (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    |(n.stirlingSecond r : ℝ) / ((r : ℝ) ^ n / (r.factorial : ℝ)) - 1| ≤
      (r : ℝ) * (((r : ℝ) - 1) / (r : ℝ)) ^ n := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 (by omega)
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.2 r.factorial_pos
  have hden_pos : (0 : ℝ) < (r : ℝ) ^ n / (r.factorial : ℝ) :=
    _root_.div_pos (pow_pos hr_pos n) hfac_pos
  have hden_ne : (r : ℝ) ^ n / (r.factorial : ℝ) ≠ 0 := hden_pos.ne'
  have hfac : (r.factorial : ℝ) = (r : ℝ) * ((r - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : r ≠ 0)).symm
  have hpred_ne : ((r - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (r - 1).factorial_ne_zero
  calc
    |(n.stirlingSecond r : ℝ) / ((r : ℝ) ^ n / (r.factorial : ℝ)) - 1|
        = |((n.stirlingSecond r : ℝ) - (r : ℝ) ^ n / (r.factorial : ℝ)) /
            ((r : ℝ) ^ n / (r.factorial : ℝ))| := by
          rw [sub_div, div_self hden_ne]
    _ = |(n.stirlingSecond r : ℝ) - (r : ℝ) ^ n / (r.factorial : ℝ)| /
          ((r : ℝ) ^ n / (r.factorial : ℝ)) := by
          rw [abs_div, abs_of_pos hden_pos]
    _ ≤ (((r : ℝ) - 1) ^ n / ((r - 1).factorial : ℝ)) /
          ((r : ℝ) ^ n / (r.factorial : ℝ)) :=
          div_le_div_of_nonneg_right (abs_stirlingSecond_sub_pow_div_factorial_le n hr) hden_pos.le
    _ = (r : ℝ) * (((r : ℝ) - 1) / (r : ℝ)) ^ n := by
          rw [div_pow, hfac]
          field_simp [hpred_ne, hr_pos.ne']

end QuantitativeBounds

/-! ### Fixed-column asymptotic equivalence and ratio limits -/

section Asymptotics

/-- For every fixed integer $r \ge 1$, the ratio
$\genfrac{\{}{\}}{0pt}{}{n}{r} / (r^n / r!)$ converges to $1$ as $n \to \infty$. -/
theorem tendsto_stirlingSecond_div_pow_div_factorial {r : ℕ} (hr : 1 ≤ r) :
    Filter.Tendsto
      (fun n : ℕ ↦ (n.stirlingSecond r : ℝ) / ((r : ℝ) ^ n / (r.factorial : ℝ)))
      Filter.atTop (𝓝 1) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 (by omega)
  have hq_nonneg : 0 ≤ ((r : ℝ) - 1) / (r : ℝ) := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    exact div_nonneg (sub_nonneg.2 hr1) hr_pos.le
  have hq_lt_one : ((r : ℝ) - 1) / (r : ℝ) < 1 := by
    rw [div_lt_one hr_pos]
    linarith
  have hpow : Filter.Tendsto (fun n : ℕ ↦ (((r : ℝ) - 1) / (r : ℝ)) ^ n) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one
  have hupper : Filter.Tendsto (fun n : ℕ ↦ (r : ℝ) * (((r : ℝ) - 1) / (r : ℝ)) ^ n)
      Filter.atTop (𝓝 0) := by
    simpa only [mul_zero] using hpow.const_mul (r : ℝ)
  have hdist : Filter.Tendsto
      (fun n : ℕ ↦ |(n.stirlingSecond r : ℝ) / ((r : ℝ) ^ n / (r.factorial : ℝ)) - 1|)
      Filter.atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ abs_nonneg _)
      (fun n ↦ abs_stirlingSecond_div_pow_div_factorial_sub_one_le n hr) hupper
  exact tendsto_iff_norm_sub_tendsto_zero.2 (by simpa [Real.norm_eq_abs] using hdist)

/-- Fixed-column asymptotic equivalence for Stirling numbers of the second kind: for every fixed
integer $r \ge 1$, $\genfrac{\{}{\}}{0pt}{}{n}{r} \sim \frac{r^n}{r!}$ as $n \to \infty$. -/
theorem isEquivalent_stirlingSecond_pow_div_factorial {r : ℕ} (hr : 1 ≤ r) :
    (fun n : ℕ ↦ (n.stirlingSecond r : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (r : ℝ) ^ n / (r.factorial : ℝ)) :=
  Asymptotics.isEquivalent_of_tendsto_one (tendsto_stirlingSecond_div_pow_div_factorial hr)

/-- For every fixed integer $r \ge 1$, the fraction of maps $\mathrm{Fin}\, n \to \mathrm{Fin}\, r$
that are surjective, namely $r! \genfrac{\{}{\}}{0pt}{}{n}{r} / r^n$, tends to $1$ as
$n \to \infty$. -/
theorem tendsto_factorial_mul_stirlingSecond_div_pow {r : ℕ} (hr : 1 ≤ r) :
    Filter.Tendsto
      (fun n : ℕ ↦ ((r.factorial * n.stirlingSecond r : ℕ) : ℝ) / (r : ℝ) ^ n)
      Filter.atTop (𝓝 1) := by
  refine (tendsto_stirlingSecond_div_pow_div_factorial hr).congr fun n ↦ ?_
  rw [Nat.cast_mul, div_div_eq_mul_div, mul_comm]

end Asymptotics

/-! ### Explicit small-column evaluations and sharpness witnesses -/

section Witnesses

/-- Closed formula $\genfrac{\{}{\}}{0pt}{}{n + 1}{2} = 2^n - 1$ for the second column of Stirling
numbers of the second kind. -/
theorem stirlingSecond_succ_two (n : ℕ) : (n + 1).stirlingSecond 2 = 2 ^ n - 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [stirlingSecond_succ_succ, stirlingSecond_one_right, ih, pow_succ']
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega

/-- Non-vacuity and hypothesis-sharpness witnesses for fixed-column Stirling asymptotics:
- at $r = 1$, $\genfrac{\{}{\}}{0pt}{}{n}{1} = 1^n / 1!$ holds with exact equality for all $n \ge 1$
  (and the sequences are asymptotically equivalent);
- at $r = 2$, $\genfrac{\{}{\}}{0pt}{}{n}{2} = 2^n / 2! - 1 < 2^n / 2!$ strictly for all $n \ge 1$,
  while $\genfrac{\{}{\}}{0pt}{}{n}{2} \sim 2^n / 2!$;
- at $r = 0$, the ratio $\genfrac{\{}{\}}{0pt}{}{n}{0} / (0^n / 0!)$ does not tend to $1$, showing
  sharpness of `1 ≤ r` in `Nat.tendsto_stirlingSecond_div_pow_div_factorial`;
- at $n = 0$ and $r = 0$, the restricted `Finset.Icc 1 r` alternating sum vanishes while
  $\genfrac{\{}{\}}{0pt}{}{0}{0} = 1$, showing sharpness of `1 ≤ n` in
  `Nat.stirlingSecond_eq_sum_Icc_div_mul_factorial`. -/
theorem stirlingSecond_asymptotics_witnesses :
    (∀ n : ℕ, 1 ≤ n → (n.stirlingSecond 1 : ℝ) = (1 : ℝ) ^ n / (Nat.factorial 1 : ℝ)) ∧
    ((fun n : ℕ ↦ (n.stirlingSecond 1 : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (1 : ℝ) ^ n / (Nat.factorial 1 : ℝ))) ∧
    (∀ n : ℕ, 1 ≤ n →
      (n.stirlingSecond 2 : ℝ) = (2 : ℝ) ^ n / (Nat.factorial 2 : ℝ) - 1 ∧
      (n.stirlingSecond 2 : ℝ) < (2 : ℝ) ^ n / (Nat.factorial 2 : ℝ)) ∧
    ((fun n : ℕ ↦ (n.stirlingSecond 2 : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (2 : ℝ) ^ n / (Nat.factorial 2 : ℝ))) ∧
    ¬Filter.Tendsto
      (fun n : ℕ ↦ (n.stirlingSecond 0 : ℝ) / ((0 : ℝ) ^ n / (Nat.factorial 0 : ℝ)))
      Filter.atTop (𝓝 1) ∧
    ((Nat.stirlingSecond 0 0 : ℚ) ≠
      ∑ k ∈ Finset.Icc (1 : ℕ) 0,
        (-1 : ℚ) ^ (0 - k) * ((k : ℚ) ^ 0 / ((k.factorial : ℚ) * ((0 - k).factorial : ℚ)))) := by
  refine ⟨?_, by simpa using isEquivalent_stirlingSecond_pow_div_factorial le_rfl, ?_,
    by simpa using isEquivalent_stirlingSecond_pow_div_factorial (by decide : 1 ≤ 2), ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [stirlingSecond_one_right]
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hpow : (1 : ℕ) ≤ 2 ^ m := Nat.one_le_two_pow
    have heq : ((m + 1).stirlingSecond 2 : ℝ) = (2 : ℝ) ^ (m + 1) / (Nat.factorial 2 : ℝ) - 1 := by
      rw [stirlingSecond_succ_two, Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
        pow_succ]
      norm_num
    exact ⟨heq, by linarith⟩
  · intro htend
    have hzero : Filter.Tendsto
        (fun n : ℕ ↦ (n.stirlingSecond 0 : ℝ) / ((0 : ℝ) ^ n / (Nat.factorial 0 : ℝ)))
        Filter.atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      simp
    exact zero_ne_one (tendsto_nhds_unique hzero htend)
  · simp

end Witnesses

end Nat
