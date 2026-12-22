module

public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import PaperLib.Combinatorics.Enumerative.RStirling
public import PaperLib.Combinatorics.Enumerative.StirlingGenerating

import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# $r$-Bell Polynomials and Spivey's Generalized Recurrence

This module develops binomial-Stirling expansions, shifted falling Pochhammer basis expansions, and
formal and convergent exponential generating series for Broder's $r$-Stirling numbers of the second
kind, introduces Mező's $r$-Bell numbers `Nat.rBell` and $r$-Bell polynomials
`Combinatorics.rBellPoly` together with their Touchard convolutions, binomial recurrences, and
exponential generating functions, and proves Spivey's generalized Bell recurrence alongside its
Touchard and $r$-Bell polynomial extensions over arbitrary commutative semirings.

## Main declarations

- `Nat.rStirlingSecond_add_add_eq_sum_range`, `Nat.rStirlingSecond_add_add_eq_sum_Icc`,
  `X_add_pow_eq_sum_rStirlingSecond_descPochhammer`,
  `add_pow_eq_sum_rStirlingSecond_mul_descPochhammer_eval`: binomial-Stirling decomposition and
  shifted falling Pochhammer basis expansion for `Nat.rStirlingSecond`.
- `PowerSeries.rStirlingSecondPow`, `PowerSeries.rStirlingSecondPow_def`,
  `PowerSeries.coeff_rStirlingSecondPow`, `PowerSeries.constantCoeff_rStirlingSecondPow`,
  `PowerSeries.map_rStirlingSecondPow`, `PowerSeries.rStirlingSecondPow_zero_left`,
  `PowerSeries.rStirlingSecondPow_eq_stirlingSecondPow_mul_rescale_exp`,
  `PowerSeries.exp_sub_one_pow_mul_rescale_exp_eq_factorial_smul_rStirlingSecondPow`,
  `Real.hasSum_rStirlingSecond_div_factorial`, `Real.hasSum_rStirlingSecond_add_div_factorial`:
  formal and convergent real exponential generating series for $r$-Stirling numbers.
- `Nat.rBell`, `Nat.rBell_def`, `Nat.rBell_zero_left`, `Nat.rBell_one_left`,
  `Nat.rBell_zero_right`, `Nat.rBell_eq_sum_choose_mul_bell`, `Nat.rBell_succ`: $r$-Bell numbers,
  boundary specializations, binomial-Bell convolution, and successor recurrence.
- `Combinatorics.touchardBellPoly_one`, `Combinatorics.touchardBellPoly_succ`,
  `Combinatorics.rBellPoly`, `Combinatorics.rBellPoly_def`, `Combinatorics.rBellPoly_zero_left`,
  `Combinatorics.rBellPoly_zero_right`, `Combinatorics.rBellPoly_one`,
  `Combinatorics.map_rBellPoly`, `Combinatorics.rBellPoly_eq_sum_choose_mul_touchardBellPoly`,
  `Combinatorics.rBellPoly_succ`: Touchard and $r$-Bell polynomial evaluations, convolutions, and
  binomial recurrences.
- `PowerSeries.rBellSeries`, `PowerSeries.rBellSeries_def`, `PowerSeries.coeff_rBellSeries`,
  `PowerSeries.constantCoeff_rBellSeries`, `PowerSeries.map_rBellSeries`,
  `PowerSeries.subst_exp_C_mul_exp_sub_one_eq_rBellSeries_zero`,
  `PowerSeries.rescale_exp_mul_subst_exp_eq_rBellSeries`,
  `Real.hasSum_touchardBellPoly_div_factorial`, `Real.hasSum_rBellPoly_div_factorial`: formal and
  convergent real exponential generating series for Touchard and $r$-Bell polynomials.
- `Nat.bell_add_spivey`, `Combinatorics.touchardBellPoly_add`, `Combinatorics.rBellPoly_add`,
  `Combinatorics.exists_rBell_spivey_witness`: Spivey's recurrence, its Touchard and $r$-Bell
  polynomial generalizations, and concrete separation witnesses.

## References

* Taekyun Kim, Dae San Kim, *Generalization of Spivey's recurrence relation*, arXiv:2404.02413
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset
open scoped Polynomial

/-! ### 1. $r$-Stirling binomial-Stirling, Pochhammer, and EGF identities -/

namespace Nat

/-- Binomial-Stirling expansion of Broder's $r$-Stirling numbers of the second kind:
$\genfrac{\{}{\}}{0pt}{}{n + r}{l + r}_r = \sum_{k=0}^{n} \binom{n}{k}
\genfrac{\{}{\}}{0pt}{}{k}{l} r^{n - k}$ for all $r, n, l \in \mathbb{N}$. -/
theorem rStirlingSecond_add_add_eq_sum_range (r n l : ℕ) :
    Nat.rStirlingSecond r (n + r) (l + r) =
      ∑ k ∈ Finset.range (n + 1), n.choose k * k.stirlingSecond l * r ^ (n - k) := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos l)
  rw [← Int.natCast_inj, factorial_mul_rStirlingSecond_eq_alternating_sum]
  have hexp :
      ∑ i ∈ Finset.range (l + 1),
          (-1 : ℤ) ^ (l - i) * (l.choose i : ℤ) * ((i + r : ℕ) : ℤ) ^ n =
        ∑ i ∈ Finset.range (l + 1), ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℤ) * ((-1 : ℤ) ^ (l - i) * (l.choose i : ℤ) * (i : ℤ) ^ k) *
            (r : ℤ) ^ (n - k) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_add, add_pow (i : ℤ) (r : ℤ) n, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hexp, Finset.sum_comm, Finset.mul_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinner :
      ∑ i ∈ Finset.range (l + 1),
          (n.choose k : ℤ) * ((-1 : ℤ) ^ (l - i) * (l.choose i : ℤ) * (i : ℤ) ^ k) *
            (r : ℤ) ^ (n - k) =
        (n.choose k : ℤ) *
          (∑ i ∈ Finset.range (l + 1), (-1 : ℤ) ^ (l - i) * (l.choose i : ℤ) * (i : ℤ) ^ k) *
          (r : ℤ) ^ (n - k) := by
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hinner, ← factorial_mul_stirlingSecond_eq_alternating_sum k l]
  push_cast
  ring

/-- Interval-indexed binomial-Stirling expansion of `Nat.rStirlingSecond` for $l \le n$:
$\genfrac{\{}{\}}{0pt}{}{n + r}{l + r}_r = \sum_{k=l}^{n} \binom{n}{k}
\genfrac{\{}{\}}{0pt}{}{k}{l} r^{n - k}$. -/
theorem rStirlingSecond_add_add_eq_sum_Icc (r : ℕ) {n l : ℕ} (hln : l ≤ n) :
    Nat.rStirlingSecond r (n + r) (l + r) =
      ∑ k ∈ Finset.Icc l n, n.choose k * k.stirlingSecond l * r ^ (n - k) := by
  rw [rStirlingSecond_add_add_eq_sum_range,
    ← Finset.sum_range_add_sum_Ico _ (Nat.le_succ_of_le hln)]
  have hlow : ∑ k ∈ Finset.range l, n.choose k * k.stirlingSecond l * r ^ (n - k) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [Nat.stirlingSecond_eq_zero_of_lt (Finset.mem_range.mp hk), mul_zero, zero_mul]
  have hIco : Finset.Ico l (n + 1) = Finset.Icc l n := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hlow, zero_add, hIco]

end Nat

section PochhammerRBell

/-- Shifted falling Pochhammer basis expansion in $R[X]$ over any commutative ring $R$:
$(X + r)^n = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_r X^{\underline{k}}$. -/
theorem X_add_pow_eq_sum_rStirlingSecond_descPochhammer (R : Type*) [CommRing R] (r n : ℕ) :
    (Polynomial.X + Polynomial.C (r : R)) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.rStirlingSecond r (n + r) (k + r) : R) • descPochhammer R k := by
  rw [add_pow]
  have hterm : ∀ m ∈ Finset.range (n + 1),
      (Polynomial.X : R[X]) ^ m * Polynomial.C (r : R) ^ (n - m) * (n.choose m : R[X]) =
        ∑ k ∈ Finset.range (n + 1),
          ((n.choose m * m.stirlingSecond k * r ^ (n - m) : ℕ) : R) • descPochhammer R k := by
    intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [X_pow_eq_sum_stirlingSecond_descPochhammer R m]
    have hext :
        ∑ k ∈ Finset.range (m + 1), (m.stirlingSecond k : R) • descPochhammer R k =
          ∑ k ∈ Finset.range (n + 1), (m.stirlingSecond k : R) • descPochhammer R k := by
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hmn)) fun k _ hkm ↦ ?_
      have hlt : m < k := by simp only [Finset.mem_range, not_lt] at hkm; omega
      rw [Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.cast_zero, zero_smul]
    rw [hext, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, ← Polynomial.C_pow,
      ← Polynomial.C_eq_natCast]
    push_cast
    simp only [map_mul, map_natCast, map_pow]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_smul, ← Nat.cast_sum, ← Nat.rStirlingSecond_add_add_eq_sum_range]

/-- Pointwise evaluation of `X_add_pow_eq_sum_rStirlingSecond_descPochhammer` over any commutative
ring $R$: $(x + r)^n = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_r x^{\underline{k}}$. -/
theorem add_pow_eq_sum_rStirlingSecond_mul_descPochhammer_eval {R : Type*} [CommRing R]
    (r n : ℕ) (x : R) :
    (x + (r : R)) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.rStirlingSecond r (n + r) (k + r) : R) * (descPochhammer R k).eval x := by
  have h := congrArg (Polynomial.eval x) (X_add_pow_eq_sum_rStirlingSecond_descPochhammer R r n)
  simpa [Polynomial.eval_finsetSum] using h

end PochhammerRBell

namespace PowerSeries

section RStirlingSeries

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The $(r, k)$-th formal exponential generating series
$\sum_{n=0}^{\infty} \genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_r \frac{X^n}{n!} \in
R\llbracket X \rrbracket$ of Broder's $r$-Stirling numbers of the second kind over a commutative
$\mathbb{Q}$-algebra $R$. -/
def rStirlingSecondPow (r k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    algebraMap ℚ R ((Nat.rStirlingSecond r (n + r) (k + r) : ℚ) / (n.factorial : ℚ))

variable {R}

/-- Definitional unfolding of `PowerSeries.rStirlingSecondPow`. -/
theorem rStirlingSecondPow_def (r k : ℕ) :
    rStirlingSecondPow R r k =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R ((Nat.rStirlingSecond r (n + r) (k + r) : ℚ) / (n.factorial : ℚ)) :=
  rfl

/-- Coefficient of $X^n$ in `PowerSeries.rStirlingSecondPow R r k`. -/
@[simp, grind =]
theorem coeff_rStirlingSecondPow (r k n : ℕ) :
    coeff n (rStirlingSecondPow R r k) =
      algebraMap ℚ R ((Nat.rStirlingSecond r (n + r) (k + r) : ℚ) / (n.factorial : ℚ)) :=
  coeff_mk _ _

/-- Constant term of `PowerSeries.rStirlingSecondPow R r k`. -/
@[simp]
theorem constantCoeff_rStirlingSecondPow (r k : ℕ) :
    constantCoeff (rStirlingSecondPow R r k) = if k = 0 then 1 else 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rStirlingSecondPow, zero_add]
  cases k with
  | zero => simp
  | succ k => simp [Nat.rStirlingSecond_eq_zero_of_lt (by omega : r < k + 1 + r)]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `rStirlingSecondPow`. -/
@[simp]
theorem map_rStirlingSecondPow {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (r k : ℕ) :
    map f (rStirlingSecondPow R r k) = rStirlingSecondPow S r k := by
  ext n; simp [RingHom.map_rat_algebraMap]

/-- Specialization at $r = 0$: `rStirlingSecondPow R 0 k = stirlingSecondPow R k`. -/
@[simp]
theorem rStirlingSecondPow_zero_left (k : ℕ) :
    rStirlingSecondPow R 0 k = stirlingSecondPow R k := by
  ext n; simp

private lemma choose_div_factorial_rat {n j : ℕ} (hjn : j ≤ n) :
    (j.factorial : ℚ)⁻¹ * ((n - j).factorial : ℚ)⁻¹ =
      (n.choose j : ℚ) / (n.factorial : ℚ) := by
  have hj : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hnj : ((n - j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hch : (n.choose j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) = (n.factorial : ℚ) :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  field_simp [hj, hnj, hn]
  linarith

/-- Formal series factorization
$\sum_{n=0}^{\infty} \genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_r \frac{X^n}{n!} =
\left(\sum_{n=0}^{\infty} \genfrac{\{}{\}}{0pt}{}{n}{k} \frac{X^n}{n!}\right) e^{r X}$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem rStirlingSecondPow_eq_stirlingSecondPow_mul_rescale_exp (r k : ℕ) :
    rStirlingSecondPow R r k =
      stirlingSecondPow R k * PowerSeries.rescale (r : R) (PowerSeries.exp R) := by
  ext n
  rw [coeff_rStirlingSecondPow, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Nat.rStirlingSecond_add_add_eq_sum_range, Nat.cast_sum, Finset.sum_div, map_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  dsimp only
  rw [coeff_stirlingSecondPow, coeff_rescale, coeff_exp, one_div,
    show (r : R) ^ (n - j) = algebraMap ℚ R ((r : ℚ) ^ (n - j)) by simp, ← map_mul, ← map_mul]
  congr 1
  calc
    ((n.choose j * j.stirlingSecond k * r ^ (n - j) : ℕ) : ℚ) / (n.factorial : ℚ)
        = (j.stirlingSecond k : ℚ) * (r : ℚ) ^ (n - j) *
            ((n.choose j : ℚ) / (n.factorial : ℚ)) := by push_cast; ring
    _ = (j.stirlingSecond k : ℚ) * (r : ℚ) ^ (n - j) *
          ((j.factorial : ℚ)⁻¹ * ((n - j).factorial : ℚ)⁻¹) := by
          rw [← choose_div_factorial_rat hjn]
    _ = (j.stirlingSecond k : ℚ) / (j.factorial : ℚ) *
          ((r : ℚ) ^ (n - j) * ((n - j).factorial : ℚ)⁻¹) := by rw [div_eq_mul_inv]; ring

/-- Formal exponential generating identity $(e^X - 1)^k e^{r X} = k!\, S_{2, r}(k)$ over any
commutative $\mathbb{Q}$-algebra $R$. -/
theorem exp_sub_one_pow_mul_rescale_exp_eq_factorial_smul_rStirlingSecondPow (r k : ℕ) :
    (PowerSeries.exp R - 1) ^ k * PowerSeries.rescale (r : R) (PowerSeries.exp R) =
      (k.factorial : R) • rStirlingSecondPow R r k := by
  rw [exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow, smul_mul_assoc,
    ← rStirlingSecondPow_eq_stirlingSecondPow_mul_rescale_exp]

end RStirlingSeries

end PowerSeries

namespace Real

private lemma hasSum_pow_div_factorial_exp (u : ℝ) :
    HasSum (fun m : ℕ ↦ u ^ m / (m.factorial : ℝ)) (Real.exp u) := by
  rw [Real.exp_eq_exp_ℝ]
  simpa [div_eq_inv_mul, mul_comm] using NormedSpace.expSeries_div_hasSum_exp u

/-- Convergent real exponential generating series for $r$-Stirling numbers of the second kind:
$\sum_{n=0}^{\infty} \genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_r \frac{t^n}{n!} =
\frac{(e^t - 1)^k e^{r t}}{k!}$ for all $r, k \in \mathbb{N}$ and $t \in \mathbb{R}$. -/
theorem hasSum_rStirlingSecond_div_factorial (r k : ℕ) (t : ℝ) :
    HasSum (fun n : ℕ ↦ (Nat.rStirlingSecond r (n + r) (k + r) : ℝ) * t ^ n / (n.factorial : ℝ))
      ((Real.exp t - 1) ^ k * Real.exp ((r : ℝ) * t) / (k.factorial : ℝ)) := by
  let f : ℕ → ℝ := fun j ↦ (j.stirlingSecond k : ℝ) * t ^ j / (j.factorial : ℝ)
  let g : ℕ → ℝ := fun m ↦ ((r : ℝ) * t) ^ m / (m.factorial : ℝ)
  have hf_sum : HasSum f ((Real.exp t - 1) ^ k / (k.factorial : ℝ)) :=
    Real.hasSum_stirlingSecond_div_factorial k t
  have hg_sum : HasSum g (Real.exp ((r : ℝ) * t)) := hasSum_pow_div_factorial_exp ((r : ℝ) * t)
  have hf_norm : Summable (fun j ↦ ‖f j‖) := by
    refine (Real.hasSum_stirlingSecond_div_factorial k |t|).summable.congr fun j ↦ ?_
    simp [f, Real.norm_eq_abs]
  have hg_norm : Summable (fun m ↦ ‖g m‖) := by
    refine (hasSum_pow_div_factorial_exp |(r : ℝ) * t|).summable.congr fun m ↦ ?_
    simp [g, Real.norm_eq_abs]
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
  rw [hf_sum.tsum_eq, hg_sum.tsum_eq, div_mul_eq_mul_div] at hcauchy
  refine hcauchy.congr_fun fun n ↦ ?_
  rw [Nat.rStirlingSecond_add_add_eq_sum_range, Nat.cast_sum, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hnjf : ((n - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hch : (n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) = (n.factorial : ℝ) :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  have ht_pow : t ^ j * t ^ (n - j) = t ^ n := by rw [← pow_add, Nat.add_sub_cancel' hjn]
  dsimp [f, g]
  rw [mul_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
  symm
  calc
    ((j.stirlingSecond k : ℝ) * t ^ j / (j.factorial : ℝ)) *
        (((r : ℝ) ^ (n - j) * t ^ (n - j)) / ((n - j).factorial : ℝ))
        = (j.stirlingSecond k : ℝ) * (r : ℝ) ^ (n - j) * (t ^ j * t ^ (n - j)) /
            ((j.factorial : ℝ) * ((n - j).factorial : ℝ)) := by ring
    _ = (n.choose j : ℝ) * (j.stirlingSecond k : ℝ) * (r : ℝ) ^ (n - j) * t ^ n /
          (n.factorial : ℝ) := by
          rw [ht_pow, div_eq_div_iff (mul_ne_zero hjf hnjf) hnf, ← hch]; ring

/-- Index-shifted real exponential generating series for $r$-Stirling numbers starting at $n = k$:
$\sum_{m=0}^{\infty} \genfrac{\{}{\}}{0pt}{}{m + k + r}{k + r}_r \frac{t^{m + k}}{(m + k)!} =
\frac{(e^t - 1)^k e^{r t}}{k!}$. -/
theorem hasSum_rStirlingSecond_add_div_factorial (r k : ℕ) (t : ℝ) :
    HasSum (fun m : ℕ ↦
        (Nat.rStirlingSecond r (m + k + r) (k + r) : ℝ) * t ^ (m + k) / ((m + k).factorial : ℝ))
      ((Real.exp t - 1) ^ k * Real.exp ((r : ℝ) * t) / (k.factorial : ℝ)) := by
  let F : ℕ → ℝ := fun n ↦ (Nat.rStirlingSecond r (n + r) (k + r) : ℝ) * t ^ n / (n.factorial : ℝ)
  change HasSum (F ∘ fun m : ℕ ↦ m + k) _
  rw [(add_left_injective k).hasSum_iff]
  · exact hasSum_rStirlingSecond_div_factorial r k t
  · intro n hn
    have hlt : n < k := by
      by_contra hge
      exact hn ⟨n - k, Nat.sub_add_cancel (Nat.le_of_not_lt hge)⟩
    dsimp [F]
    rw [Nat.rStirlingSecond_eq_zero_of_lt (Nat.add_lt_add_right hlt r), Nat.cast_zero, zero_mul,
      zero_div]

end Real

/-! ### 2. $r$-Bell numbers, Touchard and $r$-Bell polynomials, and EGFs -/

namespace Nat

/-- Mező's $r$-Bell number $B_{r, n} = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_r$,
counting partitions of an $(n + r)$-element set whose $r$ distinguished elements lie in pairwise
distinct blocks. -/
def rBell (r n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), rStirlingSecond r (n + r) (k + r)

/-- Definitional unfolding of `Nat.rBell`. -/
theorem rBell_def (r n : ℕ) :
    rBell r n = ∑ k ∈ Finset.range (n + 1), rStirlingSecond r (n + r) (k + r) :=
  rfl

/-- Specialization at $r = 0$: `Nat.rBell 0 n = n.bell`. -/
@[simp, grind =]
theorem rBell_zero_left (n : ℕ) : rBell 0 n = n.bell := by
  rw [rBell_def, bell_eq_sum_stirlingSecond]; simp

/-- Specialization at $r = 1$: `Nat.rBell 1 n = (n + 1).bell`. -/
@[simp, grind =]
theorem rBell_one_left (n : ℕ) : rBell 1 n = (n + 1).bell := by
  rw [rBell_def, bell_eq_sum_stirlingSecond]
  conv_rhs => rw [Finset.sum_range_succ', stirlingSecond_succ_zero, add_zero]
  exact Finset.sum_congr rfl fun k _ ↦ rStirlingSecond_one_left (Nat.succ_pos n) (Nat.succ_pos k)

/-- Base evaluation at $n = 0$: `Nat.rBell r 0 = 1`. -/
@[simp, grind =]
theorem rBell_zero_right (r : ℕ) : rBell r 0 = 1 := by
  rw [rBell_def, Finset.sum_range_one, zero_add, rStirlingSecond_self_self]

/-- Binomial-Bell convolution for $r$-Bell numbers:
$B_{r, n} = \sum_{l=0}^{n} \binom{n}{l} r^{n - l} B_l$. -/
theorem rBell_eq_sum_choose_mul_bell (r n : ℕ) :
    rBell r n = ∑ l ∈ Finset.range (n + 1), n.choose l * r ^ (n - l) * l.bell := by
  rw [rBell_def]
  simp_rw [rStirlingSecond_add_add_eq_sum_range]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hsum :
      ∑ k ∈ Finset.range (n + 1), n.choose l * l.stirlingSecond k * r ^ (n - l) =
        n.choose l * r ^ (n - l) * ∑ k ∈ Finset.range (n + 1), l.stirlingSecond k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum, bell_eq_sum_stirlingSecond]
  congr 1
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hln)) fun k _ hkl ↦ ?_).symm
  have hlt : l < k := by simp only [Finset.mem_range, not_lt] at hkl; omega
  exact stirlingSecond_eq_zero_of_lt hlt

end Nat

namespace Combinatorics

section TouchardRecurrence

private lemma stirlingSecond_succ_succ_eq_sum_choose (n k : ℕ) :
    (n + 1).stirlingSecond (k + 1) =
      ∑ j ∈ Finset.range (n + 1), n.choose j * (n - j).stirlingSecond k := by
  apply Nat.cast_injective (R := ℚ)
  have h := incompleteBellPoly_succ_succ n k (fun _ ↦ (1 : ℚ))
  simp only [incompleteBellPoly_const_one, mul_one] at h
  exact_mod_cast h

/-- Evaluation of the Touchard polynomial at $1$ recovers the Bell number:
$T_n(1) = B_n$ over any semiring $R$. -/
@[simp, grind =]
theorem touchardBellPoly_one {R : Type*} [Semiring R] (n : ℕ) :
    touchardBellPoly n (1 : R) = (n.bell : R) := by
  rw [touchardBellPoly_def, Nat.bell_eq_sum_stirlingSecond, Nat.cast_sum]; simp

/-- Binomial recurrence for Touchard polynomials over any commutative semiring $R$:
$T_{n + 1}(x) = x \sum_{k=0}^{n} \binom{n}{k} T_{n - k}(x)$. -/
theorem touchardBellPoly_succ {R : Type*} [CommSemiring R] (n : ℕ) (x : R) :
    touchardBellPoly (n + 1) x =
      x * ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * touchardBellPoly (n - k) x := by
  rw [touchardBellPoly_def, Finset.sum_range_succ', Nat.stirlingSecond_succ_zero, Nat.cast_zero,
    zero_mul, add_zero]
  simp_rw [stirlingSecond_succ_succ_eq_sum_choose, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [touchardBellPoly_def]
  have hext :
      ∑ j ∈ Finset.range (n - k + 1), ((n - k).stirlingSecond j : R) * x ^ j =
        ∑ j ∈ Finset.range (n + 1), ((n - k).stirlingSecond j : R) * x ^ j := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hjk ↦ ?_
    have hlt : n - k < j := by simp only [Finset.mem_range, not_lt] at hjk; omega
    rw [Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
  rw [hext, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ, Nat.cast_mul]; ring

end TouchardRecurrence

section RBellPoly

/-- The $r$-Bell polynomial
$B_{r, n}(x) = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_r x^k$ over any semiring $R$. -/
def rBellPoly {R : Type*} [Semiring R] (r n : ℕ) (x : R) : R :=
  ∑ k ∈ Finset.range (n + 1), (Nat.rStirlingSecond r (n + r) (k + r) : R) * x ^ k

/-- Definitional unfolding of `Combinatorics.rBellPoly`. -/
theorem rBellPoly_def {R : Type*} [Semiring R] (r n : ℕ) (x : R) :
    rBellPoly r n x =
      ∑ k ∈ Finset.range (n + 1), (Nat.rStirlingSecond r (n + r) (k + r) : R) * x ^ k :=
  rfl

/-- At $r = 0$, `Combinatorics.rBellPoly` specializes to `Combinatorics.touchardBellPoly`. -/
@[simp, grind =]
theorem rBellPoly_zero_left {R : Type*} [Semiring R] (n : ℕ) (x : R) :
    rBellPoly 0 n x = touchardBellPoly n x := by
  rw [rBellPoly_def, touchardBellPoly_def]; simp

/-- Base evaluation $B_{r, 0}(x) = 1$ over any semiring $R$. -/
@[simp, grind =]
theorem rBellPoly_zero_right {R : Type*} [Semiring R] (r : ℕ) (x : R) :
    rBellPoly r 0 x = 1 := by
  simp [rBellPoly_def]

/-- Evaluation at $1$ recovers the $r$-Bell number: $B_{r, n}(1) = B_{r, n}$. -/
@[simp, grind =]
theorem rBellPoly_one {R : Type*} [Semiring R] (r n : ℕ) :
    rBellPoly r n (1 : R) = (Nat.rBell r n : R) := by
  rw [rBellPoly_def, Nat.rBell_def, Nat.cast_sum]; simp

/-- Semiring homomorphism compatibility of `Combinatorics.rBellPoly`. -/
theorem map_rBellPoly {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (r n : ℕ) (x : R) :
    f (rBellPoly r n x) = rBellPoly r n (f x) := by
  rw [rBellPoly_def, rBellPoly_def, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_mul, map_natCast, map_pow]

/-- Binomial-Touchard convolution for $r$-Bell polynomials over any commutative semiring $R$:
$B_{r, n}(x) = \sum_{l=0}^{n} \binom{n}{l} r^{n - l} T_l(x)$. -/
theorem rBellPoly_eq_sum_choose_mul_touchardBellPoly {R : Type*} [CommSemiring R]
    (r n : ℕ) (x : R) :
    rBellPoly r n x =
      ∑ l ∈ Finset.range (n + 1), (n.choose l : R) * (r : R) ^ (n - l) * touchardBellPoly l x := by
  rw [rBellPoly_def]
  simp_rw [Nat.rStirlingSecond_add_add_eq_sum_range, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [touchardBellPoly_def]
  have hext :
      ∑ k ∈ Finset.range (l + 1), (l.stirlingSecond k : R) * x ^ k =
        ∑ k ∈ Finset.range (n + 1), (l.stirlingSecond k : R) * x ^ k := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hln)) fun k _ hkl ↦ ?_
    have hlt : l < k := by simp only [Finset.mem_range, not_lt] at hkl; omega
    rw [Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
  rw [hext, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring

/-- Binomial successor recurrence for $r$-Bell polynomials over any commutative semiring $R$:
$B_{r, n + 1}(x) = x \sum_{k=0}^{n} \binom{n}{k} B_{r, n - k}(x) + r\, B_{r, n}(x)$. -/
theorem rBellPoly_succ {R : Type*} [CommSemiring R] (r n : ℕ) (x : R) :
    rBellPoly r (n + 1) x =
      x * (∑ k ∈ Finset.range (n + 1), (n.choose k : R) * rBellPoly r (n - k) x) +
        (r : R) * rBellPoly r n x := by
  rw [rBellPoly_eq_sum_choose_mul_touchardBellPoly r (n + 1) x, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul, touchardBellPoly_zero,
    mul_one, Nat.choose_succ_succ, Nat.succ_sub_succ_eq_sub, Nat.cast_add, add_mul,
    Finset.sum_add_distrib]
  have hright :
      ∑ l ∈ Finset.range (n + 1),
          (n.choose (l + 1) : R) * (r : R) ^ (n - l) * touchardBellPoly (l + 1) x +
        (r : R) ^ (n + 1) = (r : R) * rBellPoly r n x := by
    rw [rBellPoly_eq_sum_choose_mul_touchardBellPoly r n x]
    conv_rhs => rw [Finset.sum_range_succ', mul_add, Finset.mul_sum]
    have h0 : (r : R) * ((n.choose 0 : R) * (r : R) ^ (n - 0) * touchardBellPoly 0 x) =
        (r : R) ^ (n + 1) := by simp [pow_succ']
    rw [h0]; congr 1
    rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlt : l < n := Finset.mem_range.mp hl
    rw [show n - l = (n - (l + 1)) + 1 by omega, pow_succ']; ring
  have hleft :
      ∑ l ∈ Finset.range (n + 1),
          (n.choose l : R) * (r : R) ^ (n - l) * touchardBellPoly (l + 1) x =
        x * ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * rBellPoly r (n - k) x := by
    simp_rw [touchardBellPoly_succ, rBellPoly_eq_sum_choose_mul_touchardBellPoly, Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1 - p.2⟩) (fun q ↦ ⟨q.1 + q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
    · intro q hq; simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢; omega
    · intro p hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp
      rw [Sigma.ext_iff, heq_eq_eq]; dsimp only; exact ⟨by omega, by omega⟩
    · intro q hq; simp only [Finset.mem_sigma, Finset.mem_range] at hq
      rw [Sigma.ext_iff, heq_eq_eq]; dsimp only; exact ⟨by omega, by omega⟩
    · intro p hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp; dsimp only
      have hch : n.choose p.1 * p.1.choose p.2 = n.choose p.2 * (n - p.2).choose (p.1 - p.2) := by
        simpa using Nat.choose_mul (by omega : p.2 ≤ p.1) (n := n)
      have hchR : (n.choose p.1 : R) * (p.1.choose p.2 : R) =
          (n.choose p.2 : R) * ((n - p.2).choose (p.1 - p.2) : R) := by
        rw [← Nat.cast_mul, hch, Nat.cast_mul]
      rw [show n - p.2 - (p.1 - p.2) = n - p.1 by omega]
      calc (n.choose p.1 : R) * (r : R) ^ (n - p.1) *
            (x * ((p.1.choose p.2 : R) * touchardBellPoly (p.1 - p.2) x))
          = x * (((n.choose p.1 : R) * (p.1.choose p.2 : R)) * (r : R) ^ (n - p.1) *
              touchardBellPoly (p.1 - p.2) x) := by ring
        _ = _ := by rw [hchR]; ring
  rw [add_assoc, hright, hleft]

end RBellPoly

end Combinatorics

namespace Nat

/-- Binomial successor recurrence for $r$-Bell numbers:
$B_{r, n + 1} = \left(\sum_{k=0}^{n} \binom{n}{k} B_{r, n - k}\right) + r\, B_{r, n}$. -/
theorem rBell_succ (r n : ℕ) :
    rBell r (n + 1) =
      (∑ k ∈ Finset.range (n + 1), n.choose k * rBell r (n - k)) + r * rBell r n := by
  simpa [Combinatorics.rBellPoly_one, one_mul] using Combinatorics.rBellPoly_succ r n (1 : ℕ)

end Nat

namespace PowerSeries

section RBellSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The formal exponential generating series
$\sum_{n=0}^{\infty} \frac{B_{r, n}(x)}{n!} X^n \in R\llbracket X \rrbracket$ of the $r$-Bell
polynomials over a commutative $\mathbb{Q}$-algebra $R$. -/
def rBellSeries (r : ℕ) (x : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * Combinatorics.rBellPoly r n x

/-- Definitional unfolding of `PowerSeries.rBellSeries`. -/
theorem rBellSeries_def (r : ℕ) (x : R) :
    rBellSeries r x =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * Combinatorics.rBellPoly r n x :=
  rfl

/-- Coefficient of $X^n$ in `PowerSeries.rBellSeries`. -/
@[simp, grind =]
theorem coeff_rBellSeries (r n : ℕ) (x : R) :
    PowerSeries.coeff n (rBellSeries r x) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * Combinatorics.rBellPoly r n x :=
  coeff_mk _ _

/-- Constant term of `PowerSeries.rBellSeries` equals `1`. -/
@[simp]
theorem constantCoeff_rBellSeries (r : ℕ) (x : R) :
    PowerSeries.constantCoeff (rBellSeries r x) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_rBellSeries]; simp

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `rBellSeries`. -/
@[simp]
theorem map_rBellSeries {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (r : ℕ) (x : R) :
    PowerSeries.map f (rBellSeries r x) = rBellSeries r (f x) := by
  ext n; simp [RingHom.map_rat_algebraMap, Combinatorics.map_rBellPoly]

/-- Formal exponential generating series for Touchard polynomials:
$\exp(x (e^X - 1)) = \sum_{n=0}^{\infty} \frac{T_n(x)}{n!} X^n = \mathrm{rBellSeries}(0, x)$. -/
theorem subst_exp_C_mul_exp_sub_one_eq_rBellSeries_zero (x : R) :
    (PowerSeries.exp R).subst (PowerSeries.C x * (PowerSeries.exp R - 1)) =
      PowerSeries.rBellSeries 0 x := by
  have hexp : expGenSeries (fun _ : ℕ ↦ x) = PowerSeries.C x * (PowerSeries.exp R - 1) := by
    ext n; cases n with | zero => simp [constantCoeff_exp] | succ n => simp [mul_comm]
  rw [← hexp, subst_exp_expGenSeries_eq_completeBellSeries]; ext n
  rw [coeff_completeBellSeries, coeff_rBellSeries, Combinatorics.rBellPoly_zero_left,
    Combinatorics.completeBellPoly_const_eq_touchardBellPoly]

/-- Formal exponential generating series for $r$-Bell polynomials:
$e^{r X} \exp(x (e^X - 1)) = \sum_{n=0}^{\infty} \frac{B_{r, n}(x)}{n!} X^n$. -/
theorem rescale_exp_mul_subst_exp_eq_rBellSeries (r : ℕ) (x : R) :
    PowerSeries.rescale (r : R) (PowerSeries.exp R) *
        (PowerSeries.exp R).subst (PowerSeries.C x * (PowerSeries.exp R - 1)) =
      PowerSeries.rBellSeries r x := by
  rw [subst_exp_C_mul_exp_sub_one_eq_rBellSeries_zero, mul_comm]; ext n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_rBellSeries,
    Combinatorics.rBellPoly_eq_sum_choose_mul_touchardBellPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  dsimp only
  rw [coeff_rBellSeries, Combinatorics.rBellPoly_zero_left, coeff_rescale, coeff_exp, one_div]
  have hq :
      algebraMap ℚ R ((l.factorial : ℚ)⁻¹) *
          ((r : R) ^ (n - l) * algebraMap ℚ R (((n - l).factorial : ℚ)⁻¹)) =
        algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * ((n.choose l : R) * (r : R) ^ (n - l)) := by
    have hch := choose_div_factorial_rat hln
    rw [div_eq_mul_inv, mul_comm (n.choose l : ℚ)] at hch
    rw [show (r : R) ^ (n - l) = algebraMap ℚ R ((r : ℚ) ^ (n - l)) by simp,
      show (n.choose l : R) = algebraMap ℚ R (n.choose l : ℚ) by simp, ← map_mul, ← map_mul,
      ← map_mul, ← map_mul]
    exact congrArg (algebraMap ℚ R) (by linear_combination (r : ℚ) ^ (n - l) * hch)
  linear_combination Combinatorics.touchardBellPoly l x * hq

end RBellSeries

end PowerSeries

namespace Real

/-- Convergent real exponential generating series for $r$-Bell polynomials:
$\sum_{n=0}^{\infty} B_{r, n}(x) \frac{t^n}{n!} = e^{r t} \exp(x (e^t - 1))$ for all
$r \in \mathbb{N}$ and $x, t \in \mathbb{R}$. -/
theorem hasSum_rBellPoly_div_factorial (r : ℕ) (x t : ℝ) :
    HasSum (fun n : ℕ ↦ Combinatorics.rBellPoly r n x * t ^ n / (n.factorial : ℝ))
      (Real.exp ((r : ℝ) * t) * Real.exp (x * (Real.exp t - 1))) := by
  let b : ℕ × ℕ → ℝ := fun p ↦
    (Nat.rStirlingSecond r (p.2 + r) (p.1 + r) : ℝ) * x ^ p.1 * t ^ p.2 / (p.2.factorial : ℝ)
  have hk (k : ℕ) : HasSum (fun n : ℕ ↦ b (k, n))
      (Real.exp ((r : ℝ) * t) * ((x * (Real.exp t - 1)) ^ k / (k.factorial : ℝ))) := by
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    refine (((hasSum_rStirlingSecond_div_factorial r k t).mul_left (x ^ k)).congr_fun
      fun n ↦ by dsimp [b]; ring).trans_eq ?_
    rw [mul_pow]; field_simp [hkf]
  have hk_norm (k : ℕ) : HasSum (fun n : ℕ ↦ ‖b (k, n)‖)
      (Real.exp ((r : ℝ) * |t|) * ((|x| * (Real.exp |t| - 1)) ^ k / (k.factorial : ℝ))) := by
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    refine (((hasSum_rStirlingSecond_div_factorial r k |t|).mul_left (|x| ^ k)).congr_fun
      fun n ↦ ?_).trans_eq (by rw [mul_pow]; field_simp [hkf])
    simp only [b, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast]; ring
  have hsum_k_norm := ((hasSum_pow_div_factorial_exp (|x| * (Real.exp |t| - 1))).mul_left
    (Real.exp ((r : ℝ) * |t|))).summable
  have hb : Summable b := ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
    ⟨fun k ↦ (hk_norm k).summable, hsum_k_norm.congr fun k ↦ (hk_norm k).tsum_eq.symm⟩).of_norm
  have hS_eq : ∑' p, b p = Real.exp ((r : ℝ) * t) * Real.exp (x * (Real.exp t - 1)) :=
    (hb.hasSum.prod_fiberwise hk).unique
      ((hasSum_pow_div_factorial_exp (x * (Real.exp t - 1))).mul_left (Real.exp ((r : ℝ) * t)))
  rw [← hS_eq]
  refine ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hb.hasSum).prod_fiberwise fun n ↦ ?_
  rw [Combinatorics.rBellPoly_def, Finset.sum_mul, Finset.sum_div]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  have hlt : n < k := by simp only [Finset.mem_range, not_lt] at hk; omega
  dsimp [b]
  rw [Nat.rStirlingSecond_eq_zero_of_lt (Nat.add_lt_add_right hlt r), Nat.cast_zero, zero_mul,
    zero_mul, zero_div]

/-- Convergent real exponential generating series for Touchard polynomials:
$\sum_{n=0}^{\infty} T_n(x) \frac{t^n}{n!} = \exp(x (e^t - 1))$ for all $x, t \in \mathbb{R}$. -/
theorem hasSum_touchardBellPoly_div_factorial (x t : ℝ) :
    HasSum (fun n : ℕ ↦ Combinatorics.touchardBellPoly n x * t ^ n / (n.factorial : ℝ))
      (Real.exp (x * (Real.exp t - 1))) := by
  simpa using hasSum_rBellPoly_div_factorial 0 x t

end Real

/-! ### 3. Spivey's recurrence and polynomial / $r$-Bell generalizations -/

namespace Combinatorics

section Spivey

private lemma descPochhammer_int_mul_comp_sub (k i : ℕ) :
    descPochhammer ℤ k * (descPochhammer ℤ i).comp (Polynomial.X - (k : ℤ[X])) =
      descPochhammer ℤ (k + i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [descPochhammer_succ_right, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.natCast_comp, ← mul_assoc, ih, show k + (i + 1) = (k + i) + 1 by omega,
      descPochhammer_succ_right]
    push_cast; ring

private lemma X_pow_add_int_eq_sum_descPochhammer (l n : ℕ) :
    (Polynomial.X : ℤ[X]) ^ (l + n) =
      ∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (l + 1), ∑ i ∈ Finset.range (m + 1),
        ((l.choose m * n.stirlingSecond k * k ^ (l - m) * m.stirlingSecond i : ℕ) : ℤ) •
          descPochhammer ℤ (k + i) := by
  rw [add_comm l n, pow_add, X_pow_eq_sum_stirlingSecond_descPochhammer ℤ n, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (Polynomial.X : ℤ[X]) ^ l = ((Polynomial.X - (k : ℤ[X])) + (k : ℤ[X])) ^ l by
    rw [sub_add_cancel], add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hcomp : (Polynomial.X - (k : ℤ[X])) ^ m =
      ∑ i ∈ Finset.range (m + 1),
        (m.stirlingSecond i : ℤ) • (descPochhammer ℤ i).comp (Polynomial.X - (k : ℤ[X])) := by
    simpa [Polynomial.sum_comp, Polynomial.smul_eq_C_mul, Polynomial.mul_comp] using
      congrArg (fun p : ℤ[X] ↦ p.comp (Polynomial.X - (k : ℤ[X])))
        (X_pow_eq_sum_stirlingSecond_descPochhammer ℤ m)
  rw [hcomp, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, ← descPochhammer_int_mul_comp_sub]
  push_cast; ring

private noncomputable def touchardUmbralMap (N : ℕ) (P : ℤ[X]) : ℤ[X] :=
  ∑ p ∈ Finset.range (N + 1), P.coeff p • touchardBellPoly p (Polynomial.X : ℤ[X])

private lemma touchardUmbralMap_X_pow (N : ℕ) :
    touchardUmbralMap N ((Polynomial.X : ℤ[X]) ^ N) =
      touchardBellPoly N (Polynomial.X : ℤ[X]) := by
  simp [touchardUmbralMap, Polynomial.coeff_X_pow]

private lemma touchardUmbralMap_descPochhammer {N r : ℕ} (hrN : r ≤ N) :
    touchardUmbralMap N (descPochhammer ℤ r) = (Polynomial.X : ℤ[X]) ^ r := by
  rw [touchardUmbralMap]
  have hext :
      ∑ p ∈ Finset.range (r + 1),
          (descPochhammer ℤ r).coeff p • touchardBellPoly p (Polynomial.X : ℤ[X]) =
        ∑ p ∈ Finset.range (N + 1),
          (descPochhammer ℤ r).coeff p • touchardBellPoly p (Polynomial.X : ℤ[X]) := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hrN)) fun p _ hpr ↦ ?_
    have hlt : r < p := by simp only [Finset.mem_range, not_lt] at hpr; omega
    rw [coeff_descPochhammer, Nat.signedStirlingFirst_eq_zero_of_lt hlt, Int.cast_id, zero_smul]
  rw [← hext]
  have hterm (p : ℕ) (hp : p ∈ Finset.range (r + 1)) :
      (descPochhammer ℤ r).coeff p • touchardBellPoly p (Polynomial.X : ℤ[X]) =
        ∑ q ∈ Finset.range (r + 1),
          (Nat.signedStirlingFirst r p * (p.stirlingSecond q : ℤ)) • (Polynomial.X : ℤ[X]) ^ q := by
    have hpr : p ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    rw [coeff_descPochhammer, Int.cast_id, touchardBellPoly_def]
    have hqext : ∑ q ∈ Finset.range (p + 1), (p.stirlingSecond q : ℤ[X]) * Polynomial.X ^ q =
        ∑ q ∈ Finset.range (r + 1), (p.stirlingSecond q : ℤ[X]) * Polynomial.X ^ q := by
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hpr)) fun q _ hqp ↦ ?_
      have hlt : p < q := by simp only [Finset.mem_range, not_lt] at hqp; omega
      rw [Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
    rw [hqext, Finset.smul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [zsmul_eq_mul, zsmul_eq_mul]; push_cast; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have horth (q : ℕ) (_ : q ∈ Finset.range (r + 1)) :
      ∑ p ∈ Finset.range (r + 1),
          (Nat.signedStirlingFirst r p * (p.stirlingSecond q : ℤ)) • (Polynomial.X : ℤ[X]) ^ q =
        if r = q then (Polynomial.X : ℤ[X]) ^ q else 0 := by
    rw [← Finset.sum_smul, Nat.sum_signedStirlingFirst_mul_stirlingSecond]; split_ifs <;> simp
  rw [Finset.sum_congr rfl horth]; simp

private lemma touchardUmbralMap_sum {ι : Type*} (N : ℕ) (s : Finset ι) (f : ι → ℤ[X]) :
    touchardUmbralMap N (∑ i ∈ s, f i) = ∑ i ∈ s, touchardUmbralMap N (f i) := by
  simp only [touchardUmbralMap, Polynomial.finsetSum_coeff, Finset.sum_smul]; exact Finset.sum_comm

private lemma touchardUmbralMap_zsmul (N : ℕ) (c : ℤ) (P : ℤ[X]) :
    touchardUmbralMap N (c • P) = c • touchardUmbralMap N P := by
  simp only [touchardUmbralMap, AddMonoidAlgebra.coeff_smul_apply, smul_assoc, Finset.smul_sum]

/-- Generalized Spivey addition formula for Touchard polynomials over any commutative semiring $R$:
$T_{l + n}(y) = \sum_{k=0}^{n} \sum_{m=0}^{l} \binom{l}{m} y^k \genfrac{\{}{\}}{0pt}{}{n}{k}
k^{l - m} T_m(y)$. -/
theorem touchardBellPoly_add {R : Type*} [CommSemiring R] (l n : ℕ) (y : R) :
    touchardBellPoly (l + n) y =
      ∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (l + 1),
        (l.choose m : R) * y ^ k * (n.stirlingSecond k : R) * (k : R) ^ (l - m) *
          touchardBellPoly m y := by
  let Y : ℤ[X] := Polynomial.X
  have hZ : touchardBellPoly (l + n) Y =
      ∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (l + 1),
        (l.choose m : ℤ[X]) * Y ^ k * (n.stirlingSecond k : ℤ[X]) *
          (k : ℤ[X]) ^ (l - m) * touchardBellPoly m Y := by
    have h := congrArg (touchardUmbralMap (l + n)) (X_pow_add_int_eq_sum_descPochhammer l n)
    rw [touchardUmbralMap_X_pow] at h
    simp only [touchardUmbralMap_sum, touchardUmbralMap_zsmul] at h
    dsimp only [Y]; rw [h]
    refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun m hm ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hml : m ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [touchardBellPoly_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [touchardUmbralMap_descPochhammer (by omega : k + i ≤ l + n), pow_add, zsmul_eq_mul]
    dsimp [Y]; push_cast; ring
  have hNat : touchardBellPoly (l + n) (Polynomial.X : ℕ[X]) =
      ∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (l + 1),
        (l.choose m : ℕ[X]) * Polynomial.X ^ k * (n.stirlingSecond k : ℕ[X]) *
          (k : ℕ[X]) ^ (l - m) * touchardBellPoly m (Polynomial.X : ℕ[X]) := by
    apply Polynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective
    have hmap (q : ℕ) : Polynomial.map (Nat.castRingHom ℤ)
        (touchardBellPoly q (Polynomial.X : ℕ[X])) = touchardBellPoly q Y := by
      simpa [Y] using map_touchardBellPoly (Polynomial.mapRingHom (Nat.castRingHom ℤ)) q
        (Polynomial.X : ℕ[X])
    simpa [Polynomial.map_sum, Y, hmap] using hZ
  have haeval (q : ℕ) :
      Polynomial.aeval y (touchardBellPoly q (Polynomial.X : ℕ[X])) = touchardBellPoly q y := by
    simpa using map_touchardBellPoly (Polynomial.aeval y).toRingHom q (Polynomial.X : ℕ[X])
  simpa [map_sum, haeval] using congrArg (Polynomial.aeval y) hNat

private lemma sum_choose_add_pow_mul {S : Type*} [CommRing S] (r j n : ℕ) (g : ℕ → S) :
    ∑ p ∈ Finset.range (j + n + 1), ((j + n).choose p : S) * (r : S) ^ (j + n - p) * g p =
      ∑ l ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (j + 1),
        (n.choose l : S) * (j.choose q : S) * (r : S) ^ (n - l) * (r : S) ^ (j - q) *
          g (q + l) := by
  simp_rw [Nat.add_choose_eq j n, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_sigma', ← Finset.sum_product']; symm
  refine Finset.sum_bij_ne_zero (fun p _ _ ↦ ⟨p.2 + p.1, (p.2, p.1)⟩) ?_ ?_ ?_ ?_
  · intro p hp _
    simp only [Finset.mem_product, Finset.mem_range] at hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal]
    exact ⟨by omega, trivial⟩
  · rintro ⟨l₁, q₁⟩ _ _ ⟨l₂, q₂⟩ _ _ hEq
    have h2 := (Sigma.mk.inj_iff.mp hEq).2
    rw [heq_eq_eq, Prod.mk.injEq] at h2; exact Prod.ext h2.2 h2.1
  · rintro ⟨s, ⟨q, l⟩⟩ hs hne
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hs
    have hqj : q ≤ j := by
      by_contra hgt; rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hgt)] at hne; simp at hne
    have hln : l ≤ n := by
      by_contra hgt; rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hgt)] at hne; simp at hne
    refine ⟨(l, q), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩, ?_, Sigma.ext hs.2 (heq_of_eq rfl)⟩
    intro hzero; apply hne; dsimp only at hzero ⊢
    rw [← hs.2, show j + n - (q + l) = (n - l) + (j - q) by omega, pow_add, Nat.cast_mul]
    linear_combination hzero
  · rintro ⟨l, q⟩ hp _; simp only [Finset.mem_product, Finset.mem_range] at hp; dsimp only
    rw [show j + n - (q + l) = (n - l) + (j - q) by omega, pow_add, Nat.cast_mul]; ring

/-- Generalized Spivey addition formula for $r$-Bell polynomials over any commutative semiring $R$:
$$B_{r, j + n}(y) = \sum_{l=0}^{n} \sum_{m=0}^{j} \sum_{k=0}^{l} \binom{n}{l} \binom{j}{m}
r^{n - l} B_{r, m}(y)\, y^k k^{j - m} \genfrac{\{}{\}}{0pt}{}{l}{k}.$$ -/
theorem rBellPoly_add {R : Type*} [CommSemiring R] (r j n : ℕ) (y : R) :
    rBellPoly r (j + n) y =
      ∑ l ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (j + 1), ∑ k ∈ Finset.range (l + 1),
        (n.choose l : R) * (j.choose m : R) * (r : R) ^ (n - l) *
          rBellPoly r m y * y ^ k * (k : R) ^ (j - m) * (l.stirlingSecond k : R) := by
  let Y : ℤ[X] := Polynomial.X
  have hZ : rBellPoly r (j + n) Y =
      ∑ l ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (j + 1), ∑ k ∈ Finset.range (l + 1),
        (n.choose l : ℤ[X]) * (j.choose m : ℤ[X]) * (r : ℤ[X]) ^ (n - l) *
          rBellPoly r m Y * Y ^ k * (k : ℤ[X]) ^ (j - m) * (l.stirlingSecond k : ℤ[X]) := by
    rw [rBellPoly_eq_sum_choose_mul_touchardBellPoly r (j + n) Y,
      sum_choose_add_pow_mul r j n (fun p ↦ touchardBellPoly p Y)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp_rw [touchardBellPoly_add _ l Y, Finset.mul_sum]
    rw [Finset.sum_comm, eq_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hL :
        ∑ m ∈ Finset.range (j + 1),
            (n.choose l : ℤ[X]) * (j.choose m : ℤ[X]) * (r : ℤ[X]) ^ (n - l) *
              rBellPoly r m Y * Y ^ k * (k : ℤ[X]) ^ (j - m) * (l.stirlingSecond k : ℤ[X]) =
          ((n.choose l : ℤ[X]) * (r : ℤ[X]) ^ (n - l) * Y ^ k * (l.stirlingSecond k : ℤ[X])) *
            ∑ m ∈ Finset.range (j + 1), ∑ s ∈ Finset.range (m + 1),
              (j.choose m : ℤ[X]) * (m.choose s : ℤ[X]) * (r : ℤ[X]) ^ (m - s) *
                (k : ℤ[X]) ^ (j - m) * touchardBellPoly s Y := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [rBellPoly_eq_sum_choose_mul_touchardBellPoly r m Y]
      simp_rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ ↦ by ring
    have hR :
        ∑ q ∈ Finset.range (j + 1), ∑ s ∈ Finset.range (q + 1),
            (n.choose l : ℤ[X]) * (j.choose q : ℤ[X]) * (r : ℤ[X]) ^ (n - l) *
              (r : ℤ[X]) ^ (j - q) *
              ((q.choose s : ℤ[X]) * Y ^ k * (l.stirlingSecond k : ℤ[X]) *
                (k : ℤ[X]) ^ (q - s) * touchardBellPoly s Y) =
          ((n.choose l : ℤ[X]) * (r : ℤ[X]) ^ (n - l) * Y ^ k * (l.stirlingSecond k : ℤ[X])) *
            ∑ q ∈ Finset.range (j + 1), ∑ s ∈ Finset.range (q + 1),
              (j.choose q : ℤ[X]) * (q.choose s : ℤ[X]) * (r : ℤ[X]) ^ (j - q) *
                (k : ℤ[X]) ^ (q - s) * touchardBellPoly s Y := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hL, hR]; refine congrArg _ ?_; symm
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun p ↦ ⟨j + p.2 - p.1, p.2⟩) (fun p ↦ ⟨j + p.2 - p.1, p.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
    · intro p hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
    · intro p hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp
      rw [Sigma.ext_iff, heq_eq_eq]; dsimp only; exact ⟨by omega, rfl⟩
    · intro p hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp
      rw [Sigma.ext_iff, heq_eq_eq]; dsimp only; exact ⟨by omega, rfl⟩
    · intro p hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp; dsimp only
      have hch1 : j.choose p.1 * p.1.choose p.2 = j.choose p.2 * (j - p.2).choose (p.1 - p.2) := by
        simpa using Nat.choose_mul (by omega : p.2 ≤ p.1) (n := j)
      have hch2 : j.choose (j + p.2 - p.1) * (j + p.2 - p.1).choose p.2 =
          j.choose p.2 * (j - p.2).choose (j + p.2 - p.1 - p.2) := by
        simpa using Nat.choose_mul (by omega : p.2 ≤ j + p.2 - p.1) (n := j)
      have hsymm : (j - p.2).choose (p.1 - p.2) = (j - p.2).choose (j + p.2 - p.1 - p.2) := by
        rw [show j + p.2 - p.1 - p.2 = (j - p.2) - (p.1 - p.2) by omega]
        exact (Nat.choose_symm (by omega : p.1 - p.2 ≤ j - p.2)).symm
      have hch_eq : (j.choose p.1 : ℤ[X]) * (p.1.choose p.2 : ℤ[X]) =
          (j.choose (j + p.2 - p.1) : ℤ[X]) * ((j + p.2 - p.1).choose p.2 : ℤ[X]) := by
        rw [← Nat.cast_mul, hch1, hsymm, ← hch2, Nat.cast_mul]
      rw [show j + p.2 - p.1 - p.2 = j - p.1 by omega,
        show j - (j + p.2 - p.1) = p.1 - p.2 by omega]
      linear_combination
        ((r : ℤ[X]) ^ (j - p.1) * (k : ℤ[X]) ^ (p.1 - p.2) * touchardBellPoly p.2 Y) * hch_eq
  have hNat : rBellPoly r (j + n) (Polynomial.X : ℕ[X]) =
      ∑ l ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (j + 1), ∑ k ∈ Finset.range (l + 1),
        (n.choose l : ℕ[X]) * (j.choose m : ℕ[X]) * (r : ℕ[X]) ^ (n - l) *
          rBellPoly r m (Polynomial.X : ℕ[X]) * Polynomial.X ^ k * (k : ℕ[X]) ^ (j - m) *
          (l.stirlingSecond k : ℕ[X]) := by
    apply Polynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective
    have hmap (q : ℕ) : Polynomial.map (Nat.castRingHom ℤ)
        (rBellPoly r q (Polynomial.X : ℕ[X])) = rBellPoly r q Y := by
      simpa [Y] using map_rBellPoly (Polynomial.mapRingHom (Nat.castRingHom ℤ)) r q
        (Polynomial.X : ℕ[X])
    simpa [Polynomial.map_sum, Y, hmap] using hZ
  have haeval (q : ℕ) :
      Polynomial.aeval y (rBellPoly r q (Polynomial.X : ℕ[X])) = rBellPoly r q y := by
    simpa using map_rBellPoly (Polynomial.aeval y).toRingHom r q (Polynomial.X : ℕ[X])
  simpa [map_sum, haeval] using congrArg (Polynomial.aeval y) hNat

end Spivey

end Combinatorics

namespace Nat

/-- **Spivey's generalized Bell recurrence**:
$B_{n + k} = \sum_{l=0}^{k} \sum_{j=0}^{n} j^{k - l} \binom{k}{l}
\genfrac{\{}{\}}{0pt}{}{n}{j} B_l$ for all $n, k \in \mathbb{N}$. -/
theorem bell_add_spivey (n k : ℕ) :
    (n + k).bell =
      ∑ l ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (n + 1),
        j ^ (k - l) * k.choose l * n.stirlingSecond j * l.bell := by
  have h := Combinatorics.touchardBellPoly_add k n (1 : ℕ)
  rw [Combinatorics.touchardBellPoly_one, Nat.cast_id, add_comm k n, Finset.sum_comm] at h
  rw [h]; refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Combinatorics.touchardBellPoly_one]; simp only [Nat.cast_id, one_pow]; ring

end Nat

namespace Combinatorics

/-- Concrete non-vacuity and separation witness for $r$-Bell numbers, $r$-Bell polynomials, and
Spivey's recurrence: verifies `Nontrivial ℚ`, `Nat.rBell 2 1 = 3`, `Nat.rBell 2 2 = 10`, strict
separation `Nat.rBell 2 2 ≠ Nat.bell 3` (`5`) and `Nat.rBell 2 2 ≠ Nat.bell 4` (`15`), polynomial
separation `rBellPoly 2 2 (2 : ℚ) = 18 ≠ 6 = touchardBellPoly 2 (2 : ℚ)`, and Spivey's identity
at `(n, k) = (2, 2)`. -/
theorem exists_rBell_spivey_witness :
    Nontrivial ℚ ∧ Nat.rBell 2 1 = 3 ∧ Nat.rBell 2 2 = 10 ∧ Nat.bell 3 = 5 ∧ Nat.bell 4 = 15 ∧
      Nat.rBell 2 2 ≠ Nat.bell 3 ∧ Nat.rBell 2 2 ≠ Nat.bell 4 ∧
      rBellPoly 2 2 (2 : ℚ) = 18 ∧ touchardBellPoly 2 (2 : ℚ) = 6 ∧
      rBellPoly 2 2 (2 : ℚ) ≠ touchardBellPoly 2 (2 : ℚ) ∧
      (∑ l ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
        j ^ (2 - l) * Nat.choose 2 l * Nat.stirlingSecond 2 j * l.bell) = 15 := by
  have hrb1 : Nat.rBell 2 1 = 3 := by decide
  have hrb2 : Nat.rBell 2 2 = 10 := by decide
  have hb3 : Nat.bell 3 = 5 := by rw [Nat.bell_eq_sum_stirlingSecond]; decide
  have hb4 : Nat.bell 4 = 15 := by rw [Nat.bell_eq_sum_stirlingSecond]; decide
  have hrb : rBellPoly 2 2 (2 : ℚ) = 18 := by
    simpa using (map_rBellPoly (Nat.castRingHom ℚ) 2 2 2).symm.trans
      (congrArg (Nat.castRingHom ℚ) (by decide : rBellPoly 2 2 2 = 18))
  have htb : touchardBellPoly 2 (2 : ℚ) = 6 := by
    simpa using (map_touchardBellPoly (Nat.castRingHom ℚ) 2 2).symm.trans
      (congrArg (Nat.castRingHom ℚ) (by decide : touchardBellPoly 2 2 = 6))
  refine ⟨inferInstance, hrb1, hrb2, hb3, hb4, by omega, by omega, hrb, htb, ?_, ?_⟩
  · rw [hrb, htb]; norm_num
  · simpa using (Nat.bell_add_spivey 2 2).symm.trans hb4

end Combinatorics
