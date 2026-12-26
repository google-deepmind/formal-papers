module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.NumberTheory.DiophantineApproximation.VinogradovBootstrap
import PaperLib.NumberTheory.DiophantineApproximation.Zaharescu.ZaharescuProof
import PaperLib.NumberTheory.LegendreSymbol.QuadraticWeilBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Zaharescu's Quadratic Diophantine Approximation Theorem

This module formalizes Zaharescu's theorem (1995, Theorem 2) on small fractional parts of
$n^2 \xi$ uniformly in $\xi \in \mathbb{R}$ and $N \ge 1$ with exponent $4/7 - \varepsilon$,
strengthening Heilbronn's (1948) uniform exponent $1/2 - \varepsilon$. The proof
combines the Burgess estimate for squarefree moduli, Iwaniec's appendix, the small-coefficient
representations of squares in Lemmas 3 and 4, and the finite-field quadratic Weil bound.
The nearest-integer and rational forms are consequences of this unconditional bound.
We also give base cases, a metric estimate and counterexamples to stronger bounds.

## Main results

* `PaperLib.Real.zaharescu_quad_distInt_bound_one`: unconditional $N = 1$ base case with
  $C = 1 / 2$.
* `PaperLib.Real.zaharescu_quad_distInt_bound_of_four_div_seven_le`: unconditional uniform bound
  for $\varepsilon \ge 4 / 7$ with $C = 1 / 2$.
* `PaperLib.Real.not_zaharescu_quad_distInt_zero`: sharpness counterexample showing $1 \le N$ is
  necessary.
* `PaperLib.Real.volume_setOf_exists_sq_distInt_mul_le`: Lebesgue measure upper bound
  $\le 2 \eta N$ on $[0, 1]$ for quadratic fractional-part hits $\|n^2 \xi\|_{\mathbb{Z}} \le \eta$.
* `PaperLib.Real.not_zaharescu_quad_exponent_gt_one`: metric sharpness showing no uniform exponent
  $\theta > 1$ can hold.
* `PaperLib.Real.zaharescu_quad_distInt_bound`: Zaharescu's uniform quadratic Diophantine
  approximation theorem with exponent $4 / 7 - \varepsilon$.
* `PaperLib.Real.zaharescu_quad_exists_int_approx`: explicit nearest-integer witness form
  $\lvert n^2 \xi - k \rvert \le C N^{-4/7 + \varepsilon}$.
* `PaperLib.Real.zaharescu_quad_distInt_rat_bound`: rational specialization for $\xi = p / q$ with
  $q \ge 2$ and $1 \le n^2 < q$.

## References

* A. Zaharescu, *Small values of $n^2 \alpha \pmod{1}$*, *Inventiones Mathematicae* **121** (1995),
  379–388, Theorem 2 (DOI: `10.1007/BF01884304`).
* H. Heilbronn, *On the distribution of the sequence $n^2 \theta \pmod{1}$*, *The Quarterly Journal
  of Mathematics* **os-19** (1948), 249–256 (DOI: `10.1093/qmath/os-19.1.249`).
* R. C. Vaughan, *The Hardy–Littlewood Method*, 2nd ed., Cambridge Tracts in Mathematics **125**,
  Cambridge University Press, 1997 (DOI: `10.1017/CBO9780511470929`, ISBN `978-0-521-57347-4`).
* G. Harman, *Metric Number Theory*, London Mathematical Society Monographs, New Series **18**,
  Oxford University Press, 1998 (DOI: `10.1093/oso/9780198500834.001.0001`).
* Chance Sanford, *On a Notion of Density Related to Restricted Diophantine Approximation*,
  arXiv:2610.27497 (2026) (source licensed under CC BY 4.0).

## Tags

Diophantine approximation, fractional parts, Heilbronn problem, Zaharescu theorem
-/

public section

open Filter Finset MeasureTheory Real
open scoped Topology

namespace PaperLib.Real

/-! ### Unconditional Base Cases and Sharpness Counterexamples -/

section BaseCasesAndSharpness

/-- Unconditional $N = 1$ base case of Zaharescu's theorem with explicit constant $C = 1 / 2$. -/
theorem zaharescu_quad_distInt_bound_one (ξ : ℝ) (ε : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ 1 ∧
      distInt ((n : ℝ) ^ 2 * ξ) ≤ (1 / 2 : ℝ) * (1 : ℝ) ^ (-(4 / 7 : ℝ) + ε) := by
  refine ⟨1, le_rfl, le_rfl, ?_⟩
  simp only [Nat.cast_one, one_pow, one_mul, one_rpow, mul_one]
  exact distInt_le_half ξ

/-- Unconditional regime $\varepsilon \ge 4 / 7$ of Zaharescu's theorem with explicit constant
$C = 1 / 2$ uniformly over all $\xi \in \mathbb{R}$ and $N \ge 1$. -/
theorem zaharescu_quad_distInt_bound_of_four_div_seven_le {ε : ℝ} (hε : (4 / 7 : ℝ) ≤ ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ξ : ℝ) (N : ℕ), 1 ≤ N →
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧ distInt ((n : ℝ) ^ 2 * ξ) ≤ C * (N : ℝ) ^ (-(4 / 7 : ℝ) + ε) := by
  refine ⟨1 / 2, by norm_num, fun ξ N hN ↦ ⟨1, le_rfl, hN, ?_⟩⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hexp : 0 ≤ -(4 / 7 : ℝ) + ε := by linarith
  have hrpow : (1 : ℝ) ≤ (N : ℝ) ^ (-(4 / 7 : ℝ) + ε) := Real.one_le_rpow hN1 hexp
  have hdist : distInt (((1 : ℕ) : ℝ) ^ 2 * ξ) ≤ 1 / 2 := by
    simp only [Nat.cast_one, one_pow, one_mul]
    exact distInt_le_half ξ
  exact hdist.trans (le_mul_of_one_le_right (by norm_num) hrpow)

/-- **Sharpness counterexample (necessity of `1 ≤ N`)**: at `N = 0`, the nonempty range
`1 ≤ n ≤ N` is empty, so no approximation witness can exist regardless of `C`. -/
theorem not_zaharescu_quad_distInt_zero (ξ C ε : ℝ) :
    ¬ ∃ n : ℕ, 1 ≤ n ∧ n ≤ 0 ∧
      distInt ((n : ℝ) ^ 2 * ξ) ≤ C * ((0 : ℕ) : ℝ) ^ (-(4 / 7 : ℝ) + ε) := by
  rintro ⟨n, hn1, hn0, -⟩
  omega

/-- Metric measure upper bound on $[0, 1]$ for quadratic fractional-part hits
$\|n^2 \xi\|_{\mathbb{Z}} \le \eta$ over $1 \le n \le N$. -/
theorem volume_setOf_exists_sq_distInt_mul_le (N : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    MeasureTheory.volume
        {ξ ∈ Set.Icc (0 : ℝ) 1 | ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧ distInt ((n : ℝ) ^ 2 * ξ) ≤ η} ≤
      ENNReal.ofReal (2 * η * N) := by
  have heq : {ξ ∈ Set.Icc (0 : ℝ) 1 |
        ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧ distInt ((n : ℝ) ^ 2 * ξ) ≤ η} =
      ⋃ n ∈ Finset.Icc 1 N, {ξ ∈ Set.Icc (0 : ℝ) 1 | distInt (ξ * ((n ^ 2 : ℕ) : ℝ)) ≤ η} := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc, exists_prop]
    constructor
    · rintro ⟨hξ, n, hn1, hnN, hdist⟩
      refine ⟨n, ⟨hn1, hnN⟩, hξ, ?_⟩
      simpa only [Nat.cast_pow, mul_comm] using hdist
    · rintro ⟨n, ⟨hn1, hnN⟩, hξ, hdist⟩
      refine ⟨hξ, n, hn1, hnN, ?_⟩
      simpa only [Nat.cast_pow, mul_comm] using hdist
  rw [heq]
  calc MeasureTheory.volume
          (⋃ n ∈ Finset.Icc 1 N, {ξ ∈ Set.Icc (0 : ℝ) 1 | distInt (ξ * ((n ^ 2 : ℕ) : ℝ)) ≤ η})
      ≤ ∑ n ∈ Finset.Icc 1 N,
          MeasureTheory.volume {ξ ∈ Set.Icc (0 : ℝ) 1 | distInt (ξ * ((n ^ 2 : ℕ) : ℝ)) ≤ η} :=
        MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 N, ENNReal.ofReal (2 * η) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        exact volume_setOf_distInt_mul_le (n ^ 2) (Nat.one_le_pow 2 n hn1) hη
    _ = ENNReal.ofReal (2 * η * N) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N), mul_comm (N : ℝ)]

/-- **Sharpness counterexample (impossibility of exponent $\theta > 1$)**: no uniform bound
$\min_{1 \le n \le N} \|n^2 \xi\|_{\mathbb{Z}} \le C N^{-\theta}$ can hold across all
$\xi \in \mathbb{R}$ and $N \ge 1$ when $\theta > 1$. -/
theorem not_zaharescu_quad_exponent_gt_one {θ : ℝ} (hθ : 1 < θ) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (ξ : ℝ) (N : ℕ), 1 ≤ N →
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧ distInt ((n : ℝ) ^ 2 * ξ) ≤ C * (N : ℝ) ^ (-θ) := by
  rintro ⟨C, hCpos, hbound⟩
  have htend : Tendsto (fun N : ℕ ↦ 2 * C * (N : ℝ) ^ (1 - θ)) atTop (𝓝 0) := by
    have hr : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 - θ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_sub] using
        (tendsto_rpow_neg_atTop (sub_pos.mpr hθ)).comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using hr.const_mul (2 * C)
  obtain ⟨N, hN1, hNsmall⟩ :=
    ((eventually_ge_atTop 1).and (htend.eventually (gt_mem_nhds zero_lt_one))).exists
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  let η : ℝ := C * (N : ℝ) ^ (-θ)
  have hη : 0 ≤ η := mul_nonneg hCpos.le (Real.rpow_nonneg hNR_pos.le _)
  let E : Set ℝ :=
    {ξ ∈ Set.Icc (0 : ℝ) 1 | ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧ distInt ((n : ℝ) ^ 2 * ξ) ≤ η}
  have hvol_eq : 2 * η * N = 2 * C * (N : ℝ) ^ (1 - θ) := by
    dsimp [η]
    have hrpow : (N : ℝ) ^ (-θ) * (N : ℝ) = (N : ℝ) ^ (1 - θ) := by
      conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hNR_pos, neg_add_eq_sub]
    rw [mul_assoc (2 : ℝ) (C * (N : ℝ) ^ (-θ)) (N : ℝ),
      mul_assoc C ((N : ℝ) ^ (-θ)) (N : ℝ), hrpow, ← mul_assoc]
  have hvol_lt : MeasureTheory.volume E < 1 := by
    refine (volume_setOf_exists_sq_distInt_mul_le N hη).trans_lt ?_
    rw [hvol_eq, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hNsmall
  have hIcc_vol : MeasureTheory.volume (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  have hnot_sub : ¬ Set.Icc (0 : ℝ) 1 ⊆ E := fun hsub ↦
    hvol_lt.not_ge (hIcc_vol ▸ MeasureTheory.measure_mono hsub)
  obtain ⟨ξ, hξIcc, hξnot⟩ := Set.not_subset.mp hnot_sub
  obtain ⟨n, hn1, hnN, hdist⟩ := hbound ξ N hN1
  exact hξnot ⟨hξIcc, n, hn1, hnN, hdist⟩

end BaseCasesAndSharpness

/-! ### Zaharescu's Quadratic Approximation Theorem -/

section QuadraticApproximation

/-- **Zaharescu's Quadratic Diophantine Approximation Theorem**
(A. Zaharescu, *Small values of $n^2 \alpha \pmod{1}$*, *Inventiones Mathematicae* **121** (1995),
379–388, Theorem 2, DOI: `10.1007/BF01884304`): for every $\varepsilon > 0$, there exists a
constant $C > 0$ depending only on $\varepsilon$ such that for every real $\xi$ and every integer
$N \ge 1$, there exists $n \in \{1, \dots, N\}$ with
$\|n^2 \xi\|_{\mathbb{Z}} \le C N^{-4/7 + \varepsilon}$. -/
theorem zaharescu_quad_distInt_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ξ : ℝ) (N : ℕ), 1 ≤ N →
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧ distInt ((n : ℝ) ^ 2 * ξ) ≤ C * (N : ℝ) ^ (-(4 / 7 : ℝ) + ε) := by
  have hWeil : Zaharescu.QuadraticWeilHyp := fun _ _ _ _ hchar {_} hmon hdeg hnsq ↦
    FiniteField.abs_sum_quadraticChar_eval_le_of_monic_not_isSquare hchar hmon hdeg hnsq
  exact Zaharescu.zaharescu_quad_distInt_bound_of_weil hWeil hε

end QuadraticApproximation

/-! ### Consequences -/

section Consequences

/-- Explicit nearest-integer witness form of Zaharescu's theorem: produces $n \in \{1, \dots, N\}$
and $k \in \mathbb{Z}$ with $\lvert n^2 \xi - k \rvert \le C N^{-4/7 + \varepsilon}$. -/
theorem zaharescu_quad_exists_int_approx {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ξ : ℝ) (N : ℕ), 1 ≤ N →
      ∃ n : ℕ, ∃ k : ℤ, 1 ≤ n ∧ n ≤ N ∧
        |(n : ℝ) ^ 2 * ξ - k| ≤ C * (N : ℝ) ^ (-(4 / 7 : ℝ) + ε) := by
  obtain ⟨C, hC, hbound⟩ := zaharescu_quad_distInt_bound hε
  refine ⟨C, hC, fun ξ N hN ↦ ?_⟩
  obtain ⟨n, hn1, hnN, hdist⟩ := hbound ξ N hN
  obtain ⟨k, hk⟩ := exists_int_distInt_eq ((n : ℝ) ^ 2 * ξ)
  exact ⟨n, k, hn1, hnN, hk ▸ hdist⟩

/-- Rational specialization of Zaharescu's theorem with quadratic denominator window
$1 \le n^2 < q$: for every $\varepsilon > 0$, there exists $C > 0$ such that for all
$p \in \mathbb{Z}$ and $q \ge 2$, some $1 \le n$ with $n^2 < q$ satisfies
$\|n^2 p / q\|_{\mathbb{Z}} \le C q^{-2/7 + \varepsilon}$. -/
theorem zaharescu_quad_distInt_rat_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℤ) (q : ℕ), 2 ≤ q →
      ∃ n : ℕ, 1 ≤ n ∧ n ^ 2 < q ∧
        distInt ((n : ℝ) ^ 2 * (p : ℝ) / (q : ℝ)) ≤ C * (q : ℝ) ^ (-(2 / 7 : ℝ) + ε) := by
  have h2ε : 0 < 2 * ε := by linarith
  obtain ⟨C₀, hC₀pos, hbound⟩ := zaharescu_quad_distInt_bound h2ε
  refine ⟨max (C₀ * (2 : ℝ) ^ (4 / 7 : ℝ)) (1 / 2), by positivity, fun p q hq ↦ ?_⟩
  let N : ℕ := Nat.sqrt (q - 1)
  have hN1 : 1 ≤ N := by
    change 1 ≤ Nat.sqrt (q - 1)
    rw [Nat.le_sqrt]
    omega
  have hNsq_lt : N ^ 2 < q := by
    have hle : N ^ 2 ≤ q - 1 := by simpa [N, sq] using Nat.sqrt_le (q - 1)
    omega
  obtain ⟨n, hn1, hnN, hdist⟩ := hbound ((p : ℝ) / (q : ℝ)) N hN1
  have hnsq_lt : n ^ 2 < q := (Nat.pow_le_pow_left hnN 2).trans_lt hNsq_lt
  refine ⟨n, hn1, hnsq_lt, ?_⟩
  rw [mul_div_assoc]
  by_cases hexp : (0 : ℝ) ≤ -(2 / 7 : ℝ) + ε
  · have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
    have h1 : distInt ((n : ℝ) ^ 2 * ((p : ℝ) / (q : ℝ))) ≤ 1 / 2 := distInt_le_half _
    have h2 : (1 / 2 : ℝ) ≤ max (C₀ * (2 : ℝ) ^ (4 / 7 : ℝ)) (1 / 2) := le_max_right _ _
    have h3 : (1 : ℝ) ≤ (q : ℝ) ^ (-(2 / 7 : ℝ) + ε) := Real.one_le_rpow hq1 hexp
    exact h1.trans (h2.trans (le_mul_of_one_le_right (by positivity) h3))
  · push Not at hexp
    have h2exp_neg : -(4 / 7 : ℝ) + 2 * ε < 0 := by linarith
    have hsucc : q ≤ (N + 1) ^ 2 := by
      have hgt : q - 1 < (N + 1) * (N + 1) := Nat.lt_succ_sqrt (q - 1)
      rw [sq]
      omega
    have h2N : q ≤ (2 * N) ^ 2 := hsucc.trans (Nat.pow_le_pow_left (by omega) 2)
    have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hsqrt_le : Real.sqrt q ≤ 2 * (N : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      exact_mod_cast h2N
    have hdiv_le : Real.sqrt q / 2 ≤ (N : ℝ) := by linarith
    have hrpow_le : (N : ℝ) ^ (-(4 / 7 : ℝ) + 2 * ε) ≤
        (Real.sqrt q / 2) ^ (-(4 / 7 : ℝ) + 2 * ε) :=
      Real.rpow_le_rpow_of_nonpos (div_pos (Real.sqrt_pos.mpr hqR_pos) zero_lt_two)
        hdiv_le h2exp_neg.le
    have hpow_split : (Real.sqrt q / 2) ^ (-(4 / 7 : ℝ) + 2 * ε) =
        (Real.sqrt q) ^ (-(4 / 7 : ℝ) + 2 * ε) * (2 : ℝ) ^ ((4 / 7 : ℝ) - 2 * ε) := by
      rw [div_eq_mul_inv, Real.mul_rpow (Real.sqrt_nonneg _) (by positivity),
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
      ring_nf
    have hsqrt_rpow : (Real.sqrt q) ^ (-(4 / 7 : ℝ) + 2 * ε) = (q : ℝ) ^ (-(2 / 7 : ℝ) + ε) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hqR_pos.le]
      congr 1; ring
    have h2pow_le : (2 : ℝ) ^ ((4 / 7 : ℝ) - 2 * ε) ≤ (2 : ℝ) ^ (4 / 7 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc distInt ((n : ℝ) ^ 2 * ((p : ℝ) / (q : ℝ)))
        ≤ C₀ * (N : ℝ) ^ (-(4 / 7 : ℝ) + 2 * ε) := hdist
      _ ≤ C₀ * (Real.sqrt q / 2) ^ (-(4 / 7 : ℝ) + 2 * ε) :=
          mul_le_mul_of_nonneg_left hrpow_le hC₀pos.le
      _ = (C₀ * (2 : ℝ) ^ ((4 / 7 : ℝ) - 2 * ε)) * (q : ℝ) ^ (-(2 / 7 : ℝ) + ε) := by
          rw [hpow_split, hsqrt_rpow]; ring
      _ ≤ (C₀ * (2 : ℝ) ^ (4 / 7 : ℝ)) * (q : ℝ) ^ (-(2 / 7 : ℝ) + ε) := by
          gcongr
      _ ≤ max (C₀ * (2 : ℝ) ^ (4 / 7 : ℝ)) (1 / 2) * (q : ℝ) ^ (-(2 / 7 : ℝ) + ε) := by
          gcongr
          exact le_max_left _ _

end Consequences

end PaperLib.Real
