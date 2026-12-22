module

public import PaperLib.NumberTheory.Harmonic.ZetaSubalgebra

import PaperLib.NumberTheory.Harmonic.EulerSum
import PaperLib.NumberTheory.MultipleZeta.Duality

/-!
# General Linear Euler Sums, Au-Yeung's Quadratic Series, and Consecutive Harmonic Products

This module extends the classical and quadratic Euler-sum theory in
`PaperLib.NumberTheory.Harmonic` in three directions:
* **Euler's general linear Euler-sum formula**: proves `Harmonic.linearEulerSum_one_eq` evaluating
  $S_{1,n} = \sum_{k=1}^\infty \frac{H_k}{k^n}$ for **every** integer $n \ge 2$ (both even and
  odd $n$), specializes it to classical harmonic numbers (`Harmonic.tsum_harmonic_div_pow`) and
  weight $6$ (`Harmonic.linearEulerSum_one_five`), and proves membership $S_{1,n} \in \mathcal{Z}$
  (`Harmonic.linearEulerSum_one_mem_zetaSubalgebra`);
* **Quadratic linear Euler sums and Au-Yeung's series**: defines `Harmonic.quadraticEulerSum`
  $Q_{p,q} = \sum_{k=1}^\infty \frac{H_{k,p}^2}{k^q}$, establishes sharp convergence and divergence
  thresholds, order-zero evaluations, strict positivity, and antitonicity, evaluates the strict-tail
  quadratic series $\sum_{k=0}^\infty \frac{H_{k,1}^2}{(k + 1)^2} = \frac{11}{4}\,\mathrm{Re}\,
  \zeta(4)$ via `MultipleZeta.multipleZeta_duality_of_two_le` ($\zeta(2, 1, 1) = \zeta(4)$), and
  deduces Au-Yeung's identity $Q_{1,2} = \sum_{k=1}^\infty (H_k / k)^2 = \frac{17}{4}\,\mathrm{Re}\,
  \zeta(4) \in \mathcal{Z}$;
* **Consecutive two-factor harmonic series**: proves summability and evaluates
  $\sum_{k=1}^\infty \frac{H_k H_{k+1}}{k(k + 1)} = \mathrm{Re}\,\zeta(2) +
  2\,\mathrm{Re}\,\zeta(3)$ via partial fractions, telescoping, and $S_{1,2} = 2\,\mathrm{Re}\,
  \zeta(3)$.

## Main declarations

- `Harmonic.linearEulerSum_one_eq`, `Harmonic.tsum_harmonic_div_pow`,
  `Harmonic.linearEulerSum_one_five`, `Harmonic.linearEulerSum_one_mem_zetaSubalgebra`: Euler's
  general linear Euler-sum evaluation for all $n \ge 2$, weight-$6$ specialization, and
  membership in `Harmonic.zetaSubalgebra`
- `Harmonic.quadraticEulerSum`, `Harmonic.quadraticEulerSum_def`,
  `Harmonic.summable_quadraticEulerSum`, `Harmonic.not_summable_quadraticEulerSum_of_lt_two`,
  `Harmonic.not_summable_quadraticEulerSum_zero_of_le_three`,
  `Harmonic.quadraticEulerSum_zero_left`, `Harmonic.quadraticEulerSum_zero_add_four`: quadratic
  linear Euler sums, convergence thresholds, and order-zero evaluations
- `Harmonic.one_lt_quadraticEulerSum`, `Harmonic.quadraticEulerSum_pos`,
  `Harmonic.quadraticEulerSum_nonneg`, `Harmonic.quadraticEulerSum_anti_left`,
  `Harmonic.quadraticEulerSum_anti_right`: strict positivity and monotonicity of
  `Harmonic.quadraticEulerSum`
- `Harmonic.tsum_genHarmonic_sub_one_sq_div_sq`, `Harmonic.quadraticEulerSum_one_two`,
  `Harmonic.tsum_harmonic_div_sq`, `Harmonic.quadraticEulerSum_one_two_mem_zetaSubalgebra`:
  strict-tail weight-$4$ evaluation via Nielsen duality and Au-Yeung's quadratic series evaluation
- `Harmonic.summable_harmonic_mul_succ_div`, `Harmonic.tsum_harmonic_mul_succ_div`,
  `Harmonic.tsum_harmonic_mul_succ_div_mem_zetaSubalgebra`: consecutive two-factor harmonic product
  series

## References

* Wilson J. Chen, Vincent Nguyen, *A series involving a product of four consecutive harmonic
  numbers*, arXiv:2507.19502 (2025) (source licensed under CC BY 4.0).
-/

namespace Harmonic

/-! ### Euler's General Linear Euler-Sum Formula -/

section GeneralLinearEulerSum

open Finset

/-- Euler's general formula for classical linear Euler sums $S_{1,n}$ for every integer $n \ge 2$
(both even and odd):
$S_{1,n} = \left(\frac{n}{2} + 1\right)\mathrm{Re}\,\zeta(n + 1) -
\frac{1}{2}\sum_{k=1}^{n-2} \mathrm{Re}\,\zeta(n - k)\,\mathrm{Re}\,\zeta(k + 1)$. -/
public theorem linearEulerSum_one_eq {n : ℕ} (hn : 2 ≤ n) :
    linearEulerSum 1 n =
      ((n : ℝ) / 2 + 1) * (riemannZeta ((n + 1 : ℕ) : ℂ)).re -
        1 / 2 * ∑ k ∈ Icc 1 (n - 2),
          (riemannZeta ((n - k : ℕ) : ℂ)).re * (riemannZeta ((k + 1 : ℕ) : ℂ)).re := by
  have h1n : 1 + n - 1 = n := by omega
  have hP := hurwitzDoubleSum_eq_head_add_sum
    (x := fun j : ℕ ↦ (j : ℝ) + 1) (y := fun r : ℕ ↦ (r : ℝ) + 1)
    (g := fun r ↦ genHarmonic (r + 1) 1) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (a := 1) (b := n) le_rfl hn hasSum_one_div_nat_add_one_sub_add
    (by simpa [h1n] using summable_linearEulerSum le_rfl hn)
  have h1 : 1 + n - 2 = n - 1 := by omega
  have hIcc1 : Icc 2 1 = (∅ : Finset ℕ) := by decide
  rw [h1, h1n, Nat.choose_self, hIcc1] at hP
  simp only [Nat.sub_self, pow_zero, Nat.cast_one, one_mul, sum_empty, add_zero, pow_one,
    neg_one_mul, Nat.choose_zero_right] at hP
  have hlin1 : (∑' r : ℕ, genHarmonic (r + 1) 1 / ((r : ℝ) + 1) ^ n) = linearEulerSum 1 n := by
    rw [linearEulerSum_def]; push_cast; rfl
  have hw_lhs : hurwitzDoubleSum (fun j : ℕ ↦ (j : ℝ) + 1) (fun r : ℕ ↦ (r : ℝ) + 1) 1 n =
      linearEulerSum 1 n - (riemannZeta ((n + 1 : ℕ) : ℂ)).re := by
    simpa [Nat.add_comm] using hurwitzDoubleSum_nat_add_one (a := 1) (b := n) le_rfl hn
  have hsplit : Icc 2 n = insert n (Icc 2 (n - 1)) := by
    ext d; simp only [mem_Icc, mem_insert]; omega
  have htop : 1 + n - n = 1 := by omega
  rw [hlin1, hsplit, sum_insert (by rw [mem_Icc]; omega), htop, hw_lhs] at hP
  have hrev : (∑ d ∈ Icc 2 (n - 1),
      hurwitzDoubleSum (fun j : ℕ ↦ (j : ℝ) + 1) (fun r : ℕ ↦ (r : ℝ) + 1) (1 + n - d) d) =
      ∑ d ∈ Icc 2 (n - 1),
        hurwitzDoubleSum (fun j : ℕ ↦ (j : ℝ) + 1) (fun r : ℕ ↦ (r : ℝ) + 1)
          d (1 + n - d) := by
    refine sum_bij (fun d _ ↦ 1 + n - d)
      (fun d hd ↦ by rw [mem_Icc] at hd ⊢; omega)
      (fun d₁ hd₁ d₂ hd₂ heq ↦ by rw [mem_Icc] at hd₁ hd₂; omega)
      (fun d hd ↦ ⟨1 + n - d, mem_Icc.mpr ⟨by rw [mem_Icc] at hd; omega,
        by rw [mem_Icc] at hd; omega⟩, by rw [mem_Icc] at hd; omega⟩)
      fun d hd ↦ by rw [mem_Icc] at hd; congr 1; omega
  have hterm : ∀ d ∈ Icc 2 (n - 1),
      hurwitzDoubleSum (fun j : ℕ ↦ (j : ℝ) + 1) (fun r : ℕ ↦ (r : ℝ) + 1) (1 + n - d) d +
        hurwitzDoubleSum (fun j : ℕ ↦ (j : ℝ) + 1) (fun r : ℕ ↦ (r : ℝ) + 1) d (1 + n - d) =
        (riemannZeta (d : ℂ)).re * (riemannZeta ((n + 1 - d : ℕ) : ℂ)).re -
          (riemannZeta ((n + 1 : ℕ) : ℂ)).re := fun d hd ↦ by
    rw [mem_Icc] at hd
    have hw1 := hurwitzDoubleSum_nat_add_one (a := 1 + n - d) (b := d) (by omega) hd.1
    have hw2 := hurwitzDoubleSum_nat_add_one (a := d) (b := 1 + n - d) (by omega) (by omega)
    have hst := linearEulerSum_add_symm (n := d) (m := 1 + n - d) hd.1 (by omega)
    have hadd1 : 1 + n - d + d = n + 1 := by omega
    have hadd2 : d + (1 + n - d) = n + 1 := by omega
    have hsub : 1 + n - d = n + 1 - d := by omega
    rw [hadd1] at hw1; rw [hadd2] at hw2 hst; rw [hsub] at hw1 hw2 hst ⊢; linarith
  have hcard : n - 1 + 1 - 2 = n - 2 := by omega
  have hmid : 2 * ∑ d ∈ Icc 2 (n - 1),
      hurwitzDoubleSum (fun j : ℕ ↦ (j : ℝ) + 1) (fun r : ℕ ↦ (r : ℝ) + 1) (1 + n - d) d =
      (∑ d ∈ Icc 2 (n - 1),
          (riemannZeta (d : ℂ)).re * (riemannZeta ((n + 1 - d : ℕ) : ℂ)).re) -
        ((n : ℝ) - 2) * (riemannZeta ((n + 1 : ℕ) : ℂ)).re := by
    calc 2 * ∑ d ∈ Icc 2 (n - 1),
          hurwitzDoubleSum (fun j : ℕ ↦ (j : ℝ) + 1) (fun r : ℕ ↦ (r : ℝ) + 1) (1 + n - d) d
        = ∑ d ∈ Icc 2 (n - 1),
            (hurwitzDoubleSum (fun j : ℕ ↦ (j : ℝ) + 1) (fun r : ℕ ↦ (r : ℝ) + 1)
              (1 + n - d) d +
              hurwitzDoubleSum (fun j : ℕ ↦ (j : ℝ) + 1) (fun r : ℕ ↦ (r : ℝ) + 1)
                d (1 + n - d)) := by rw [sum_add_distrib, ← hrev, two_mul]
      _ = (∑ d ∈ Icc 2 (n - 1),
            (riemannZeta (d : ℂ)).re * (riemannZeta ((n + 1 - d : ℕ) : ℂ)).re) -
          ((n : ℝ) - 2) * (riemannZeta ((n + 1 : ℕ) : ℂ)).re := by
            rw [sum_congr rfl hterm, sum_sub_distrib, sum_const, Nat.card_Icc, hcard, nsmul_eq_mul,
              Nat.cast_sub hn]
            push_cast; ring
  have hreindex : (∑ d ∈ Icc 2 (n - 1),
      (riemannZeta (d : ℂ)).re * (riemannZeta ((n + 1 - d : ℕ) : ℂ)).re) =
      ∑ k ∈ Icc 1 (n - 2),
        (riemannZeta ((n - k : ℕ) : ℂ)).re * (riemannZeta ((k + 1 : ℕ) : ℂ)).re := by
    refine sum_bij (fun d _ ↦ d - 1)
      (fun d hd ↦ by rw [mem_Icc] at hd ⊢; omega)
      (fun d₁ hd₁ d₂ hd₂ heq ↦ by rw [mem_Icc] at hd₁ hd₂; omega)
      (fun k hk ↦ ⟨k + 1, mem_Icc.mpr ⟨by rw [mem_Icc] at hk; omega,
        by rw [mem_Icc] at hk; omega⟩, by omega⟩)
      fun d hd ↦ ?_
    rw [mem_Icc] at hd
    have hd1 : d - 1 + 1 = d := by omega
    have hsub : n - (d - 1) = n + 1 - d := by omega
    rw [hd1, hsub, mul_comm]
  rw [hreindex] at hmid
  linarith

/-- Euler's general formula expressed directly on rational `harmonic` numbers for all $n \ge 2$:
$\sum_{k=0}^\infty \frac{H_{k+1}}{(k + 1)^n} =
\left(\frac{n}{2} + 1\right)\mathrm{Re}\,\zeta(n + 1) -
\frac{1}{2}\sum_{k=1}^{n-2} \mathrm{Re}\,\zeta(n - k)\,\mathrm{Re}\,\zeta(k + 1)$. -/
public theorem tsum_harmonic_div_pow {n : ℕ} (hn : 2 ≤ n) :
    (∑' k : ℕ, (harmonic (k + 1) : ℝ) / ((k : ℝ) + 1) ^ n) =
      ((n : ℝ) / 2 + 1) * (riemannZeta ((n + 1 : ℕ) : ℂ)).re -
        1 / 2 * ∑ k ∈ Icc 1 (n - 2),
          (riemannZeta ((n - k : ℕ) : ℂ)).re * (riemannZeta ((k + 1 : ℕ) : ℂ)).re := by
  rw [← linearEulerSum_one_eq hn, linearEulerSum_def, Nat.cast_one]
  exact tsum_congr fun k ↦ by rw [genHarmonic_one]

/-- Weight-$6$ specialization of Euler's general formula at $n = 5$:
$S_{1,5} = \frac{7}{4}\,\mathrm{Re}\,\zeta(6) - \frac{1}{2}\,(\mathrm{Re}\,\zeta(3))^2$. -/
public theorem linearEulerSum_one_five :
    linearEulerSum 1 5 = 7 / 4 * (riemannZeta 6).re - 1 / 2 * (riemannZeta 3).re ^ 2 := by
  have h := linearEulerSum_one_eq (n := 5) (by omega)
  have hIcc : Icc (1 : ℕ) (5 - 2) = {1, 2, 3} := by decide
  rw [hIcc, sum_insert (by decide), sum_insert (by decide), sum_singleton] at h
  norm_num [Nat.cast_ofNat] at h
  have h42 : (riemannZeta 4).re * (riemannZeta 2).re = 7 / 4 * (riemannZeta 6).re := by
    rw [mul_comm, riemannZeta_two_re_mul_four_re]
  linarith

/-- For every integer $n \ge 2$, the classical linear Euler sum $S_{1,n}$ belongs to
`zetaSubalgebra`. -/
public theorem linearEulerSum_one_mem_zetaSubalgebra {n : ℕ} (hn : 2 ≤ n) :
    linearEulerSum 1 n ∈ zetaSubalgebra := by
  rw [linearEulerSum_one_eq hn]
  have hc : (n : ℝ) / 2 + 1 = algebraMap ℚ ℝ ((n : ℚ) / 2 + 1) := by simp
  have hhalf : (1 / 2 : ℝ) = algebraMap ℚ ℝ (1 / 2 : ℚ) := by simp
  rw [hc, hhalf]
  refine zetaSubalgebra.sub_mem
    (zetaSubalgebra.mul_mem (zetaSubalgebra.algebraMap_mem _)
      (riemannZeta_re_mem_zetaSubalgebra (by omega)))
    (zetaSubalgebra.mul_mem (zetaSubalgebra.algebraMap_mem _)
      (zetaSubalgebra.sum_mem fun k hk ↦ ?_))
  rw [mem_Icc] at hk
  exact zetaSubalgebra.mul_mem
    (riemannZeta_re_mem_zetaSubalgebra (by omega))
    (riemannZeta_re_mem_zetaSubalgebra (by omega))

end GeneralLinearEulerSum

/-! ### Quadratic Linear Euler Sums and Au-Yeung's Quadratic Series -/

section QuadraticEulerSums

open Finset

/-- For $p, q \in \mathbb{N}$, the quadratic linear Euler sum $Q_{p,q}$ is
$\sum_{k=0}^\infty \frac{H_{k+1,p}^2}{(k + 1)^q} = \sum_{k=1}^\infty \frac{H_{k,p}^2}{k^q}$. -/
@[expose]
public noncomputable def quadraticEulerSum (p q : ℕ) : ℝ :=
  ∑' k : ℕ, genHarmonic (k + 1) (p : ℝ) ^ 2 / ((k : ℝ) + 1) ^ q

/-- Unfolding identity for `quadraticEulerSum`. -/
public theorem quadraticEulerSum_def (p q : ℕ) :
    quadraticEulerSum p q =
      ∑' k : ℕ, genHarmonic (k + 1) (p : ℝ) ^ 2 / ((k : ℝ) + 1) ^ q := rfl

/-- For integers $p \ge 1$ and $q \ge 2$, the series defining `quadraticEulerSum` at $(p, q)$ is
summable. -/
public theorem summable_quadraticEulerSum {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) :
    Summable (fun k : ℕ ↦ genHarmonic (k + 1) (p : ℝ) ^ 2 / ((k : ℝ) + 1) ^ q) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  exact summable_genHarmonic_sq_div_pow_of_lt hq (by linarith)

/-- For every $p \in \mathbb{N}$ and $q < 2$,
$\sum_{k=0}^\infty \frac{H_{k+1,p}^2}{(k + 1)^q}$ is not summable. -/
public theorem not_summable_quadraticEulerSum_of_lt_two {p q : ℕ} (hq : q < 2) :
    ¬ Summable (fun k : ℕ ↦ genHarmonic (k + 1) (p : ℝ) ^ 2 / ((k : ℝ) + 1) ^ q) := by
  intro hs
  have h1 : ∀ k : ℕ, 1 ≤ genHarmonic (k + 1) (p : ℝ) ^ 2 := fun k ↦ by
    have hge := (genHarmonic_one_left (p : ℝ)).symm.trans_le
      (genHarmonic_mono_left (Nat.succ_pos k) (p : ℝ))
    nlinarith
  have hle : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ q) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ by simpa using div_le_div_of_nonneg_right (h1 k) (by positivity)) hs
  have hp : 1 < q := Real.summable_one_div_nat_pow.mp ((summable_nat_add_iff 1).mp hle)
  omega

/-- At numerator order $p = 0$ and $q \le 3$, $\sum_{k=0}^\infty \frac{H_{k+1,0}^2}{(k + 1)^q}$
is not summable. -/
public theorem not_summable_quadraticEulerSum_zero_of_le_three {q : ℕ} (hq : q ≤ 3) :
    ¬ Summable (fun k : ℕ ↦ genHarmonic (k + 1) (0 : ℝ) ^ 2 / ((k : ℝ) + 1) ^ q) := by
  intro hs
  have hinv : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ))⁻¹) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hs
    rw [genHarmonic_zero, Nat.cast_add, Nat.cast_one, ← one_div]
    have hpow : ((k : ℝ) + 1) ^ q ≤ ((k : ℝ) + 1) ^ 3 :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) hq
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  exact Real.not_summable_natCast_inv
    ((summable_nat_add_iff (f := fun m : ℕ ↦ (m : ℝ)⁻¹) 1).mp hinv)

/-- At $p = 0$ and $q \ge 4$, $\sum_{k=0}^\infty \frac{H_{k+1,0}^2}{(k + 1)^q}$ has sum
$\mathrm{Re}\,\zeta(q - 2)$. -/
public theorem hasSum_genHarmonic_zero_sq_div_pow {q : ℕ} (hq : 4 ≤ q) :
    HasSum (fun k : ℕ ↦ genHarmonic (k + 1) (0 : ℝ) ^ 2 / ((k : ℝ) + 1) ^ q)
      (riemannZeta ((q - 2 : ℕ) : ℂ)).re := by
  refine (hasSum_one_div_nat_add_one_pow (n := q - 2) (by omega)).congr_fun fun k ↦ ?_
  have hexp : q = 2 + (q - 2) := by omega
  have hk_ne : ((k : ℝ) + 1) ^ 2 ≠ 0 := by positivity
  conv_lhs =>
    rw [genHarmonic_zero, Nat.cast_add, Nat.cast_one, hexp, pow_add,
      div_mul_eq_div_div, div_self hk_ne]

/-- At $p = 0$ and $q \ge 4$, $Q_{0,q} = \mathrm{Re}\,\zeta(q - 2)$. -/
public theorem quadraticEulerSum_zero_left {q : ℕ} (hq : 4 ≤ q) :
    quadraticEulerSum 0 q = (riemannZeta ((q - 2 : ℕ) : ℂ)).re := by
  rw [quadraticEulerSum_def, Nat.cast_zero]
  exact (hasSum_genHarmonic_zero_sq_div_pow hq).tsum_eq

/-- Convergent order-zero specialization $Q_{0,q+4} = \mathrm{Re}\,\zeta(q + 2)$. -/
@[simp, grind =]
public theorem quadraticEulerSum_zero_add_four (q : ℕ) :
    quadraticEulerSum 0 (q + 4) = (riemannZeta ((q + 2 : ℕ) : ℂ)).re := by
  have h := quadraticEulerSum_zero_left (q := q + 4) (by omega)
  rwa [show q + 4 - 2 = q + 2 by omega] at h

/-- For $p \ge 1$ and $q \ge 2$, $Q_{p,q} > 1$. -/
public theorem one_lt_quadraticEulerSum {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) :
    1 < quadraticEulerSum p q := by
  have hsum := (summable_quadraticEulerSum hp hq).sum_le_tsum ({0, 1} : Finset ℕ) fun _ _ ↦ by
    positivity
  rw [sum_pair (by decide), ← quadraticEulerSum_def] at hsum
  have h0 : genHarmonic (0 + 1) (p : ℝ) ^ 2 / (((0 : ℕ) : ℝ) + 1) ^ q = 1 := by simp
  have h1 : 0 < genHarmonic (1 + 1) (p : ℝ) ^ 2 / (((1 : ℕ) : ℝ) + 1) ^ q :=
    div_pos (pow_pos (genHarmonic_pos (Nat.succ_pos 1) (p : ℝ)) 2) (by positivity)
  linarith

/-- For $p \ge 1$ and $q \ge 2$, $Q_{p,q} > 0$. -/
public theorem quadraticEulerSum_pos {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) :
    0 < quadraticEulerSum p q :=
  zero_lt_one.trans (one_lt_quadraticEulerSum hp hq)

/-- For all $p, q \in \mathbb{N}$, $0 \le Q_{p,q}$. -/
public theorem quadraticEulerSum_nonneg (p q : ℕ) : 0 ≤ quadraticEulerSum p q :=
  tsum_nonneg fun k ↦ div_nonneg (sq_nonneg _) (by positivity)

/-- Antitonicity of `quadraticEulerSum` in its first argument on $p \ge 1$ for $q \ge 2$. -/
public theorem quadraticEulerSum_anti_left {p₁ p₂ q : ℕ} (hp₁ : 1 ≤ p₁) (hp : p₁ ≤ p₂)
    (hq : 2 ≤ q) :
    quadraticEulerSum p₂ q ≤ quadraticEulerSum p₁ q := by
  rw [quadraticEulerSum_def, quadraticEulerSum_def]
  refine (summable_quadraticEulerSum (hp₁.trans hp) hq).tsum_le_tsum (fun k ↦ ?_)
    (summable_quadraticEulerSum hp₁ hq)
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (genHarmonic_nonneg _ _)
      (genHarmonic_anti_right (k + 1) (Nat.cast_le.mpr hp)) 2) (by positivity)

/-- Antitonicity of `quadraticEulerSum` in its second argument on $q \ge 2$ for $p \ge 1$. -/
public theorem quadraticEulerSum_anti_right {p q₁ q₂ : ℕ} (hp : 1 ≤ p) (hq₁ : 2 ≤ q₁)
    (hq : q₁ ≤ q₂) :
    quadraticEulerSum p q₂ ≤ quadraticEulerSum p q₁ := by
  rw [quadraticEulerSum_def, quadraticEulerSum_def]
  refine (summable_quadraticEulerSum hp (hq₁.trans hq)).tsum_le_tsum (fun k ↦ ?_)
    (summable_quadraticEulerSum hp hq₁)
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) hq)

private lemma genHarmonic_sq_one_eq (k : ℕ) :
    genHarmonic k 1 ^ 2 = genHarmonic k 2 + 2 * MultipleZeta.multipleHarmonicUnit k 2 := by
  rw [genHarmonic_sq_eq_add_two_mul_sum_lt k 1]
  have h2 : (2 : ℝ) * 1 = ((2 : ℕ) : ℝ) := by norm_num
  rw [h2]
  congr 2
  rw [MultipleZeta.multipleHarmonicUnit_succ_eq_sum_range k 1]
  refine sum_bij (fun j _ ↦ j - 1)
    (fun j hj ↦ by rw [mem_Icc] at hj; rw [mem_range]; omega)
    (fun j₁ hj₁ j₂ hj₂ heq ↦ by rw [mem_Icc] at hj₁ hj₂; omega)
    (fun m hm ↦ ⟨m + 1, mem_Icc.mpr ⟨by omega, by rw [mem_range] at hm; omega⟩, by omega⟩)
    fun j hj ↦ ?_
  rw [mem_Icc] at hj
  have hfilt : (Icc 1 k).filter (· < j) = Icc 1 (j - 1) := by
    ext i; simp only [mem_filter, mem_Icc]; omega
  have hj_cast : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by
    rw [Nat.cast_sub hj.1, Nat.cast_one]; ring
  rw [hfilt, MultipleZeta.multipleHarmonicUnit_one_right, hj_cast, genHarmonic_def, sum_div]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_mul, Real.rpow_neg_one, Real.rpow_neg_one, mul_inv, mul_comm, div_eq_mul_inv]

private lemma tsum_multipleHarmonicUnit_two_div_sq :
    (∑' k : ℕ, MultipleZeta.multipleHarmonicUnit k 2 / ((k : ℝ) + 1) ^ 2) =
      (riemannZeta 4).re := by
  have hpoly : MultipleZeta.multiplePolylog (2 :: List.replicate 2 1) 1 =
      ∑' k : ℕ, (MultipleZeta.multipleHarmonicUnit k 2 : ℂ) * (1 : ℂ) ^ (k + 1) /
        ((k + 1 : ℂ) ^ 2) :=
    MultipleZeta.multiplePolylog_cons_replicate_one (Or.inl ⟨le_rfl, by simp⟩) 2
  have hcast : (∑' k : ℕ, (MultipleZeta.multipleHarmonicUnit k 2 : ℂ) * (1 : ℂ) ^ (k + 1) /
        ((k + 1 : ℂ) ^ 2)) =
      ((∑' k : ℕ, MultipleZeta.multipleHarmonicUnit k 2 / ((k : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun k ↦ ?_
    push_cast
    simp
  have hmzv : MultipleZeta.multipleZeta [2, 1, 1] =
      ∑' k : ℕ, MultipleZeta.multipleHarmonicUnit k 2 / ((k : ℝ) + 1) ^ 2 := by
    apply Complex.ofReal_injective
    rw [← MultipleZeta.multiplePolylog_one]
    change MultipleZeta.multiplePolylog (2 :: List.replicate 2 1) 1 = _
    rw [hpoly, hcast]
  have hdual : MultipleZeta.multipleZeta [2, 1, 1] = MultipleZeta.multipleZeta [4] := by
    simpa using MultipleZeta.multipleZeta_duality_of_two_le (k := 2) le_rfl 2
  have hz4 : MultipleZeta.multipleZeta [4] = (riemannZeta 4).re := by
    have h := congrArg Complex.re (MultipleZeta.multipleZeta_singleton_eq_riemannZeta (s := 4)
      (by omega))
    simpa using h
  rw [← hmzv, hdual, hz4]

/-- Strict-tail weight-$4$ quadratic evaluation via Nielsen MZV duality
$\zeta(2, 1, 1) = \zeta(4)$:
$\sum_{k=0}^\infty \frac{H_{k,1}^2}{(k + 1)^2} = \frac{11}{4}\,\mathrm{Re}\,\zeta(4)$. -/
public theorem tsum_genHarmonic_sub_one_sq_div_sq :
    (∑' k : ℕ, genHarmonic k 1 ^ 2 / ((k : ℝ) + 1) ^ 2) = 11 / 4 * (riemannZeta 4).re := by
  have hs1 : Summable (fun k : ℕ ↦ genHarmonic k 2 / ((k : ℝ) + 1) ^ 2) := by
    simpa using summable_genHarmonic_sub_one_div_pow (n := 2) (m := 2) (by omega) le_rfl
  have hs2 : Summable (fun k : ℕ ↦
      2 * (MultipleZeta.multipleHarmonicUnit k 2 / ((k : ℝ) + 1) ^ 2)) :=
    (MultipleZeta.summable_multipleHarmonicUnit_div_pow (k := 2) le_rfl 2).mul_left 2
  have hterm : (fun k : ℕ ↦ genHarmonic k 1 ^ 2 / ((k : ℝ) + 1) ^ 2) =
      fun k : ℕ ↦ genHarmonic k 2 / ((k : ℝ) + 1) ^ 2 +
        2 * (MultipleZeta.multipleHarmonicUnit k 2 / ((k : ℝ) + 1) ^ 2) := funext fun k ↦ by
    rw [genHarmonic_sq_one_eq]; ring
  rw [hterm, hs1.tsum_add hs2, tsum_mul_left, tsum_multipleHarmonicUnit_two_div_sq]
  have he22 : (∑' k : ℕ, genHarmonic k 2 / ((k : ℝ) + 1) ^ 2) =
      linearEulerSum 2 2 - (riemannZeta (((2 + 2 : ℕ) : ℂ))).re := by
    simpa using tsum_genHarmonic_sub_one_div_pow (n := 2) (m := 2) (by omega) le_rfl
  rw [he22, linearEulerSum_two_two]
  norm_num [Nat.cast_ofNat]
  ring

/-- Au-Yeung's quadratic Euler-sum evaluation:
$Q_{1,2} = \sum_{k=1}^\infty \frac{H_k^2}{k^2} = \frac{17}{4}\,\mathrm{Re}\,\zeta(4)$. -/
public theorem quadraticEulerSum_one_two :
    quadraticEulerSum 1 2 = 17 / 4 * (riemannZeta 4).re := by
  rw [quadraticEulerSum_def, Nat.cast_one]
  have hs1 : Summable (fun k : ℕ ↦ genHarmonic k 1 ^ 2 / ((k : ℝ) + 1) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (genHarmonic_nonneg _ _) (genHarmonic_mono_left (Nat.le_succ k) 1) 2)
        (by positivity))
      ((summable_quadraticEulerSum le_rfl le_rfl).congr fun k ↦ by rw [Nat.cast_one])
  have hs2 : Summable (fun k : ℕ ↦ 2 * (genHarmonic k 1 / ((k : ℝ) + 1) ^ 3)) :=
    ((summable_genHarmonic_sub_one_div_pow (n := 1) (m := 3) le_rfl (by omega)).mul_left 2).congr
      fun k ↦ by rw [Nat.cast_one]
  have hs3 : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 4) :=
    summable_one_div_nat_add_one_pow (n := 4) (by omega)
  have hterm : (fun k : ℕ ↦ genHarmonic (k + 1) 1 ^ 2 / ((k : ℝ) + 1) ^ 2) =
      fun k : ℕ ↦ (genHarmonic k 1 ^ 2 / ((k : ℝ) + 1) ^ 2 +
        2 * (genHarmonic k 1 / ((k : ℝ) + 1) ^ 3)) + 1 / ((k : ℝ) + 1) ^ 4 := funext fun k ↦ by
    rw [genHarmonic_succ, Real.rpow_neg_one, Nat.cast_add, Nat.cast_one]
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk]
    ring
  rw [hterm, (hs1.add hs2).tsum_add hs3, hs1.tsum_add hs2, tsum_mul_left,
    tsum_genHarmonic_sub_one_sq_div_sq, tsum_one_div_nat_add_one_pow (n := 4) (by omega)]
  have he13 : (∑' k : ℕ, genHarmonic k 1 / ((k : ℝ) + 1) ^ 3) =
      linearEulerSum 1 3 - (riemannZeta (((1 + 3 : ℕ) : ℂ))).re := by
    simpa using tsum_genHarmonic_sub_one_div_pow (n := 1) (m := 3) le_rfl (by omega)
  rw [he13, linearEulerSum_one_three]
  norm_num [Nat.cast_ofNat]
  ring

/-- Au-Yeung's quadratic Euler-sum evaluation in terms of rational `harmonic` numbers:
$\sum_{k=0}^\infty \left(\frac{H_{k+1}}{k + 1}\right)^2 = \frac{17}{4}\,\mathrm{Re}\,\zeta(4)$. -/
public theorem tsum_harmonic_div_sq :
    (∑' k : ℕ, ((harmonic (k + 1) : ℝ) / ((k : ℝ) + 1)) ^ 2) = 17 / 4 * (riemannZeta 4).re := by
  have heq : (fun k : ℕ ↦ ((harmonic (k + 1) : ℝ) / ((k : ℝ) + 1)) ^ 2) =
      fun k : ℕ ↦ genHarmonic (k + 1) (1 : ℕ) ^ 2 / ((k : ℝ) + 1) ^ 2 := funext fun k ↦ by
    rw [div_pow, Nat.cast_one, genHarmonic_one]
  rw [heq, ← quadraticEulerSum_def 1 2, quadraticEulerSum_one_two]

/-- Au-Yeung's quadratic Euler sum $Q_{1,2}$ belongs to `zetaSubalgebra`. -/
public theorem quadraticEulerSum_one_two_mem_zetaSubalgebra :
    quadraticEulerSum 1 2 ∈ zetaSubalgebra := by
  rw [quadraticEulerSum_one_two]
  have h174 : (17 / 4 : ℝ) = algebraMap ℚ ℝ (17 / 4 : ℚ) := by simp
  rw [h174]
  exact zetaSubalgebra.mul_mem (zetaSubalgebra.algebraMap_mem _)
    (by simpa using riemannZeta_re_mem_zetaSubalgebra (s := 4) (by omega))

end QuadraticEulerSums

/-! ### Consecutive Two-Factor Harmonic Series -/

section ConsecutiveHarmonicProduct

open Filter Finset
open scoped Topology

private lemma harmonic_succ_real (k : ℕ) :
    (harmonic (k + 1) : ℝ) = (harmonic k : ℝ) + 1 / ((k : ℝ) + 1) := by
  rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add, Nat.cast_one,
    one_div]

private lemma harmonic_mul_succ_div_eq (k : ℕ) :
    (harmonic (k + 1) : ℝ) * (harmonic (k + 2) : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) =
      ((((harmonic (k + 1) : ℝ) ^ 2 + (harmonic (k + 1) : ℝ)) / ((k : ℝ) + 1)) -
        (((harmonic (k + 2) : ℝ) ^ 2 + (harmonic (k + 2) : ℝ)) / ((k : ℝ) + 2))) +
        1 / ((k : ℝ) + 2) ^ 2 + (harmonic (k + 2) : ℝ) / ((k : ℝ) + 2) ^ 2 := by
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have hs : (harmonic (k + 2) : ℝ) = (harmonic (k + 1) : ℝ) + 1 / ((k : ℝ) + 2) := by
    rw [harmonic_succ_real (k + 1)]; push_cast; ring
  rw [hs]
  field_simp [hk1, hk2]
  ring

private lemma tendsto_harmonic_sq_add_harmonic_div :
    Tendsto (fun N : ℕ ↦ ((harmonic (N + 1) : ℝ) ^ 2 + (harmonic (N + 1) : ℝ)) / ((N : ℝ) + 1))
      atTop (𝓝 0) := by
  have hbound : ∀ N : ℕ, 0 ≤ ((harmonic (N + 1) : ℝ) ^ 2 + (harmonic (N + 1) : ℝ)) /
        ((N : ℝ) + 1) ∧
      ((harmonic (N + 1) : ℝ) ^ 2 + (harmonic (N + 1) : ℝ)) / ((N : ℝ) + 1) ≤
        32 * ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := fun N ↦ by
    have hH1 : 1 ≤ genHarmonic (N + 1) 1 :=
      (genHarmonic_one_left 1).symm.trans_le (genHarmonic_mono_left (Nat.succ_pos N) 1)
    have hHbd : genHarmonic (N + 1) 1 ≤ 4 * ((N : ℝ) + 1) ^ (1 / 4 : ℝ) := by
      have h1 := genHarmonic_anti_right (N + 1) (by norm_num : (3 / 4 : ℝ) ≤ 1)
      have h2 := genHarmonic_le_rpow_div_one_sub (N + 1) (s := 3 / 4) (by norm_num) (by norm_num)
      have hcast : (((N + 1 : ℕ) : ℝ) ^ (1 - 3 / 4 : ℝ)) / (1 - 3 / 4 : ℝ) =
          4 * ((N : ℝ) + 1) ^ (1 / 4 : ℝ) := by
        push_cast; norm_num; ring
      exact h1.trans (h2.trans_eq hcast)
    have hHsq : genHarmonic (N + 1) 1 ^ 2 ≤ 16 * ((N : ℝ) + 1) ^ (1 / 2 : ℝ) := by
      have hsq := pow_le_pow_left₀ (genHarmonic_nonneg _ _) hHbd 2
      have hk_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hrpow : (((N : ℝ) + 1) ^ (1 / 4 : ℝ)) ^ 2 = ((N : ℝ) + 1) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num
      rw [mul_pow, hrpow] at hsq
      linarith
    have hHar_le : (harmonic (N + 1) : ℝ) ≤ (harmonic (N + 1) : ℝ) ^ 2 := by
      rw [← genHarmonic_one]; nlinarith
    have hHar_nn : 0 ≤ (harmonic (N + 1) : ℝ) := by
      rw [← genHarmonic_one]; exact genHarmonic_nonneg _ _
    have hnum : (harmonic (N + 1) : ℝ) ^ 2 + (harmonic (N + 1) : ℝ) ≤
        32 * ((N : ℝ) + 1) ^ (1 / 2 : ℝ) := by
      rw [← genHarmonic_one] at hHar_le ⊢
      linarith
    have hk_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    refine ⟨div_nonneg (add_nonneg (sq_nonneg _) hHar_nn) hk_pos.le, ?_⟩
    calc ((harmonic (N + 1) : ℝ) ^ 2 + (harmonic (N + 1) : ℝ)) / ((N : ℝ) + 1)
        ≤ (32 * ((N : ℝ) + 1) ^ (1 / 2 : ℝ)) / ((N : ℝ) + 1) :=
          div_le_div_of_nonneg_right hnum hk_pos.le
      _ = 32 * ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
          rw [mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hk_pos]
          congr 2; norm_num
  have hlim : Tendsto (fun N : ℕ ↦ 32 * ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    have hbase : Tendsto (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    have hadd : Tendsto (fun N : ℕ ↦ (N : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa using (hbase.comp hadd).const_mul 32
  exact squeeze_zero (fun N ↦ (hbound N).1) (fun N ↦ (hbound N).2) hlim

/-- The consecutive two-factor harmonic series
$\sum_{k=0}^\infty \frac{H_{k+1} H_{k+2}}{(k + 1)(k + 2)}$ is summable. -/
public theorem summable_harmonic_mul_succ_div :
    Summable (fun k : ℕ ↦
      (harmonic (k + 1) : ℝ) * (harmonic (k + 2) : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
  refine Summable.of_nonneg_of_le (fun k ↦ div_nonneg (mul_nonneg
      (by rw [← genHarmonic_one]; exact genHarmonic_nonneg _ _)
      (by rw [← genHarmonic_one]; exact genHarmonic_nonneg _ _)) (by positivity))
    (fun k ↦ ?_)
    (((summable_quadraticEulerSum (p := 1) (q := 2) le_rfl le_rfl).congr
      fun k ↦ by rw [Nat.cast_one]).mul_left 2)
  have hH1 : 1 ≤ (harmonic (k + 1) : ℝ) := by
    rw [← genHarmonic_one]
    exact (genHarmonic_one_left 1).symm.trans_le (genHarmonic_mono_left (Nat.succ_pos k) 1)
  have hH2_le : (harmonic (k + 2) : ℝ) ≤ 2 * (harmonic (k + 1) : ℝ) := by
    have hs : (harmonic (k + 2) : ℝ) = (harmonic (k + 1) : ℝ) + 1 / ((k : ℝ) + 2) := by
      rw [harmonic_succ_real (k + 1)]; push_cast; ring
    have hinv : 1 / ((k : ℝ) + 2) ≤ (harmonic (k + 1) : ℝ) :=
      (div_le_one_of_le₀ (by linarith) (by positivity)).trans hH1
    linarith
  have hnum : (harmonic (k + 1) : ℝ) * (harmonic (k + 2) : ℝ) ≤
      2 * genHarmonic (k + 1) 1 ^ 2 := by
    calc (harmonic (k + 1) : ℝ) * (harmonic (k + 2) : ℝ)
        ≤ (harmonic (k + 1) : ℝ) * (2 * (harmonic (k + 1) : ℝ)) :=
          mul_le_mul_of_nonneg_left hH2_le (by linarith)
      _ = 2 * genHarmonic (k + 1) 1 ^ 2 := by rw [genHarmonic_one]; ring
  have hden : ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [← mul_div_assoc]
  exact div_le_div₀ (by positivity) hnum (by positivity) hden

/-- Evaluation of the consecutive two-factor harmonic series:
$\sum_{k=0}^\infty \frac{H_{k+1} H_{k+2}}{(k + 1)(k + 2)} =
\mathrm{Re}\,\zeta(2) + 2\,\mathrm{Re}\,\zeta(3)$. -/
public theorem tsum_harmonic_mul_succ_div :
    (∑' k : ℕ,
      (harmonic (k + 1) : ℝ) * (harmonic (k + 2) : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) =
      (riemannZeta 2).re + 2 * (riemannZeta 3).re := by
  let b : ℕ → ℝ := fun k ↦
    ((harmonic (k + 1) : ℝ) ^ 2 + (harmonic (k + 1) : ℝ)) / ((k : ℝ) + 1)
  have hb0 : b 0 = 2 := by
    dsimp [b]
    norm_num [harmonic_succ]
  have hpart : ∀ N : ℕ,
      (∑ k ∈ range N,
        (harmonic (k + 1) : ℝ) * (harmonic (k + 2) : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) =
        (b 0 - b N) + (∑ k ∈ range N, 1 / ((k : ℝ) + 2) ^ 2) +
          ∑ k ∈ range N, (harmonic (k + 2) : ℝ) / ((k : ℝ) + 2) ^ 2 := fun N ↦ by
    have htel_eq : ∀ k : ℕ,
        ((((harmonic (k + 1) : ℝ) ^ 2 + (harmonic (k + 1) : ℝ)) / ((k : ℝ) + 1)) -
          (((harmonic (k + 2) : ℝ) ^ 2 + (harmonic (k + 2) : ℝ)) / ((k : ℝ) + 2))) =
          b k - b (k + 1) := fun k ↦ by
      dsimp [b]; push_cast; ring
    simp_rw [harmonic_mul_succ_div_eq, htel_eq, sum_add_distrib]
    have htel : (∑ k ∈ range N, (b k - b (k + 1))) = b 0 - b N := by
      simpa using sum_range_sub' b N
    rw [htel]
  have h_inv_sq : Tendsto (fun N : ℕ ↦ ∑ k ∈ range N, 1 / ((k : ℝ) + 2) ^ 2)
      atTop (𝓝 ((riemannZeta 2).re - 1)) := by
    have hshift : ∀ N : ℕ, (∑ k ∈ range N, 1 / ((k : ℝ) + 2) ^ 2) =
        (∑ m ∈ range (N + 1), 1 / ((m : ℝ) + 1) ^ 2) - 1 := fun N ↦ by
      rw [sum_range_succ']
      simp only [Nat.cast_zero, zero_add, one_pow, div_one, add_sub_cancel_right]
      refine sum_congr rfl fun k _ ↦ ?_
      push_cast; ring
    simp_rw [hshift]
    have hlim := ((hasSum_one_div_nat_add_one_pow (n := 2) le_rfl).tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1)).sub_const 1
    simpa using hlim
  have h_har_sq : Tendsto (fun N : ℕ ↦ ∑ k ∈ range N, (harmonic (k + 2) : ℝ) / ((k : ℝ) + 2) ^ 2)
      atTop (𝓝 (2 * (riemannZeta 3).re - 1)) := by
    have hshift : ∀ N : ℕ, (∑ k ∈ range N, (harmonic (k + 2) : ℝ) / ((k : ℝ) + 2) ^ 2) =
        (∑ m ∈ range (N + 1), genHarmonic (m + 1) 1 / ((m : ℝ) + 1) ^ 2) - 1 := fun N ↦ by
      rw [sum_range_succ']
      simp only [zero_add, genHarmonic_one_left, Nat.cast_zero, one_pow, div_one,
        add_sub_cancel_right]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [genHarmonic_one]
      push_cast; ring
    simp_rw [hshift]
    have hlin : Tendsto (fun m : ℕ ↦
        ∑ j ∈ range m, genHarmonic (j + 1) 1 / ((j : ℝ) + 1) ^ 2)
        atTop (𝓝 (linearEulerSum 1 2)) := by
      rw [linearEulerSum_def, Nat.cast_one]
      exact ((summable_linearEulerSum (n := 1) (m := 2) le_rfl le_rfl).congr
        fun j ↦ by rw [Nat.cast_one]).hasSum.tendsto_sum_nat
    have hlim := (hlin.comp (tendsto_add_atTop_nat 1)).sub_const 1
    rw [linearEulerSum_one_two] at hlim
    simpa using hlim
  have h_tel : Tendsto (fun N : ℕ ↦ b 0 - b N) atTop (𝓝 2) := by
    have h := tendsto_const_nhds (x := b 0).sub tendsto_harmonic_sq_add_harmonic_div
    simpa only [hb0, sub_zero] using h
  have h_sum_lim : Tendsto (fun N : ℕ ↦ ∑ k ∈ range N,
        (harmonic (k + 1) : ℝ) * (harmonic (k + 2) : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)))
      atTop (𝓝 (2 + ((riemannZeta 2).re - 1) + (2 * (riemannZeta 3).re - 1))) := by
    simp_rw [hpart]
    exact (h_tel.add h_inv_sq).add h_har_sq
  have h_lhs := summable_harmonic_mul_succ_div.hasSum.tendsto_sum_nat
  have heq := tendsto_nhds_unique h_lhs h_sum_lim
  linarith

/-- The consecutive two-factor harmonic series belongs to `zetaSubalgebra`. -/
public theorem tsum_harmonic_mul_succ_div_mem_zetaSubalgebra :
    (∑' k : ℕ,
      (harmonic (k + 1) : ℝ) * (harmonic (k + 2) : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) ∈
      zetaSubalgebra := by
  rw [tsum_harmonic_mul_succ_div]
  have h2 : (2 : ℝ) = algebraMap ℚ ℝ 2 := by simp
  refine zetaSubalgebra.add_mem
    (by simpa using riemannZeta_re_mem_zetaSubalgebra (s := 2) le_rfl)
    (zetaSubalgebra.mul_mem (h2 ▸ zetaSubalgebra.algebraMap_mem 2)
      (by simpa using riemannZeta_re_mem_zetaSubalgebra (s := 3) (by omega)))

end ConsecutiveHarmonicProduct

end Harmonic
