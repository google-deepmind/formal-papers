module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Confluent Hypergeometric Function and Truncated Exponential Series

This module defines the truncated exponential series
$$e_k(x) := \sum_{r=0}^{k-1} \frac{x^r}{r!}$$
and Kummer's confluent hypergeometric function
$${}_1\mathrm{F}_1(a; b; x) := \sum_{n=0}^{\infty} \frac{(a)_n}{(b)_n} \frac{x^n}{n!}$$
in a topological algebra $\mathbb{A}$ over a field $\mathbb{K}$, using ascending Pochhammer
symbols `ascPochhammer`. It also develops the complex Taylor partial sums
$P_n(z) = e_{n+1}(z) = \sum_{k=0}^n z^k / k!$ and proves the Szegő–Rudin asymptotic distribution
theorems for the zeros of $P_n$ and $P_n - 1$.

## Main declarations

* `SpecialFunctions.expPartialSum`: the $k$-term partial exponential sum
  $e_k(x) = \sum_{r=0}^{k-1} x^r / r!$, with evaluation lemmas, strict positivity for $k \ge 1$
  and $x \ge 0$, derivative identity `SpecialFunctions.hasDerivAt_expPartialSum_succ`,
  convergence to `NormedSpace.exp`, and polynomial divisibility of $1 - e_k(x) e_k(-x)$ by
  $x^k$ via `SpecialFunctions.expPartialSumRecipPoly`.
* `SpecialFunctions.confluentHypergeometricCoefficient`,
  `SpecialFunctions.confluentHypergeometricSeries`,
  `SpecialFunctions.confluentHypergeometric`: coefficients, `FormalMultilinearSeries`, and sum
  ${}_1\mathrm{F}_1(a; b; x)$, with scoped notation `₁F₁`.
* `SpecialFunctions.confluentHypergeometricSeries_radius_top`,
  `SpecialFunctions.summable_confluentHypergeometric`: entire convergence for
  $b \notin -\mathbb{N}$.
* `SpecialFunctions.confluentHypergeometric_diag_eq_exp`,
  `SpecialFunctions.confluentHypergeometric_one_nat_succ`,
  `SpecialFunctions.kummer_scaled_one_nat_succ_real`,
  `SpecialFunctions.kummer_scaled_one_nat_succ_complex`,
  `SpecialFunctions.kummer_one_two_neg_real`: diagonal identity ${}_1\mathrm{F}_1(a; a; x) = e^x$,
  upper-parameter-$1$ tail formula, and Kummer transformation identities.
* `SpecialFunctions.confluentHypergeometric_contiguous`: DLMF 13.3.2 contiguous recurrence
  relation for ${}_1\mathrm{F}_1(a; b; x)$.
* `Complex.expPartialSum`: the $n$-th complex Taylor partial sum $P_n(z) = \sum_{k=0}^n z^k / k!$,
  with evaluation, recurrence, and derivative API.
* `Complex.eventually_expPartialSum_ne_zero_of_norm_le`: all zeros of $P_n$ leave every bounded
  disk.
* `Complex.eventually_exists_expPartialSum_eq_one_near`: every $2\pi i k$ is a limit point of
  roots of $P_n(z) = 1$.
* `Complex.eventually_expPartialSum_eq_one_near_two_pi_I_mul_int`: every bounded sequence of roots
  of $P_n(z) = 1$ clusters exclusively at $2\pi i \mathbb{Z}$.

## References

* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, 1987, Ch. 10.
* G. Szegő, *Über eine Eigenschaft der Exponentialreihe*, Sitzungsber. Berl. Math. Ges. 23
  (1924), 50–64.
* A. Zygmund, *Trigonometric Series*, Cambridge University Press, 2003.
* H. Buchholz, *The Confluent Hypergeometric Function*, Springer-Verlag, 1969.
* G. E. Andrews, R. Askey, and R. Roy, *Special Functions*, Cambridge University Press, 1999.
* N. M. Temme, *Special Functions*, John Wiley & Sons, 1996.
* R B Paris, *The numerical evaluation of the Riesz function*, arXiv:2107.02800 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Filter FormalMultilinearSeries Nat
open scoped Topology

namespace SpecialFunctions

/-! ### Truncated exponential partial sums -/

section ExpPartialSum

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℚ 𝔸]

/-- The $k$-term partial sum of the exponential series,
$e_k(x) = \sum_{r=0}^{k-1} \frac{x^r}{r!}$. -/
@[expose] noncomputable def expPartialSum (k : ℕ) (x : 𝔸) : 𝔸 :=
  ∑ r ∈ Finset.range k, (r !⁻¹ : ℚ) • x ^ r

theorem expPartialSum_def (k : ℕ) (x : 𝔸) :
    expPartialSum k x = ∑ r ∈ Finset.range k, (r !⁻¹ : ℚ) • x ^ r :=
  rfl

@[simp]
theorem expPartialSum_zero (x : 𝔸) : expPartialSum 0 x = 0 := by
  simp [expPartialSum_def]

@[simp]
theorem expPartialSum_one (x : 𝔸) : expPartialSum 1 x = 1 := by
  simp [expPartialSum_def]

@[simp]
theorem expPartialSum_two (x : 𝔸) : expPartialSum 2 x = 1 + x := by
  simp [expPartialSum_def, Finset.sum_range_succ]

theorem expPartialSum_succ (k : ℕ) (x : 𝔸) :
    expPartialSum (k + 1) x = expPartialSum k x + (k !⁻¹ : ℚ) • x ^ k := by
  simp [expPartialSum_def, Finset.sum_range_succ]

@[simp]
theorem expPartialSum_at_zero {k : ℕ} (hk : 1 ≤ k) : expPartialSum k (0 : 𝔸) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 1 + (m + 1) = (1 + m) + 1 by omega, expPartialSum_succ]
    simp [ih]

/-- Coefficient polynomial $Q_k \in \mathbb{Q}[X]$ of degree at most $k - 2$ such that
$1 - e_k(x) e_k(-x) = x^k Q_k(x)$ for $k \ge 1$. -/
noncomputable def expPartialSumRecipPoly (k : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range (k - 1),
    Polynomial.monomial j
      ((k ! : ℚ) * (- ∑ p ∈ Finset.range k ×ˢ Finset.range k with p.1 + p.2 = k + j,
        (p.1 !⁻¹ : ℚ) * ((-1 : ℚ) ^ p.2 * (p.2 !⁻¹ : ℚ))))

theorem expPartialSumRecipPoly_def (k : ℕ) :
    expPartialSumRecipPoly k =
      ∑ j ∈ Finset.range (k - 1),
        Polynomial.monomial j
          ((k ! : ℚ) * (- ∑ p ∈ Finset.range k ×ˢ Finset.range k with p.1 + p.2 = k + j,
            (p.1 !⁻¹ : ℚ) * ((-1 : ℚ) ^ p.2 * (p.2 !⁻¹ : ℚ)))) := by
  rfl

private lemma natDegree_finset_sum_le {R : Type*} [Semiring R] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial R) (d : ℕ) (h : ∀ j ∈ s, (f j).natDegree ≤ d) :
    (∑ j ∈ s, f j).natDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)))

theorem natDegree_expPartialSumRecipPoly_le (k : ℕ) :
    (expPartialSumRecipPoly k).natDegree ≤ k - 2 := by
  rw [expPartialSumRecipPoly]
  refine natDegree_finset_sum_le _ _ _ fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  exact (Polynomial.natDegree_monomial_le _).trans (by omega)

end ExpPartialSum

section ExpPartialSumDeriv

/-- The derivative of the $(k+1)$-term exponential partial sum $e_{k+1}$ on an archimedean local
field $\mathbb{K}$ is $e_k$. -/
theorem hasDerivAt_expPartialSum_succ {𝕂 : Type*} [RCLike 𝕂] (k : ℕ) (z : 𝕂) :
    HasDerivAt (expPartialSum (k + 1)) (expPartialSum k z) z := by
  induction k with
  | zero =>
    simpa [expPartialSum_one, expPartialSum_zero] using
      (hasDerivAt_const z (1 : 𝕂)).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ expPartialSum_one w)
  | succ k ih =>
    have hterm : HasDerivAt (fun w : 𝕂 ↦ ((k + 1)!⁻¹ : ℚ) • w ^ (k + 1))
        ((k !⁻¹ : ℚ) • z ^ k) z := by
      have hpow : HasDerivAt (fun w : 𝕂 ↦ ((k + 1)!⁻¹ : 𝕂) * w ^ (k + 1))
          (((k + 1)!⁻¹ : 𝕂) * (((k + 1 : ℕ) : 𝕂) * z ^ k)) z :=
        (hasDerivAt_pow (k + 1) z).const_mul ((k + 1)!⁻¹ : 𝕂)
      have hfun : (fun w : 𝕂 ↦ ((k + 1)!⁻¹ : ℚ) • w ^ (k + 1)) =
          (fun w : 𝕂 ↦ ((k + 1)!⁻¹ : 𝕂) * w ^ (k + 1)) := by
        ext w
        simp [Algebra.smul_def]
      rw [hfun]
      convert hpow using 1
      have hfac_ne : ((k + 1 : ℕ) : 𝕂) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hk_ne : (k ! : 𝕂) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      rw [Algebra.smul_def, map_inv₀, map_natCast, Nat.factorial_succ, Nat.cast_mul]
      field_simp [hfac_ne, hk_ne]
    have hadd : HasDerivAt
        (fun w : 𝕂 ↦ expPartialSum (k + 1) w + ((k + 1)!⁻¹ : ℚ) • w ^ (k + 1))
        (expPartialSum k z + (k !⁻¹ : ℚ) • z ^ k) z :=
      ih.add hterm
    refine (hadd.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
    · exact expPartialSum_succ (k + 1) w
    · exact (expPartialSum_succ k z).symm

end ExpPartialSumDeriv

section ExpPartialSumOrder

variable {𝔸 : Type*} [Field 𝔸] [LinearOrder 𝔸] [IsStrictOrderedRing 𝔸] [Algebra ℚ 𝔸]

/-- For $k \ge 1$ and $0 \le x$, the truncated exponential sum satisfies $1 \le e_k(x)$. -/
theorem one_le_expPartialSum_of_nonneg {k : ℕ} (hk : 1 ≤ k) {x : 𝔸} (hx : 0 ≤ x) :
    1 ≤ expPartialSum k x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 1 + (m + 1) = (1 + m) + 1 by omega, expPartialSum_succ]
    have hnonneg : (0 : 𝔸) ≤ ((1 + m)!⁻¹ : ℚ) • x ^ (1 + m) := by
      rw [Algebra.smul_def, map_inv₀ (algebraMap ℚ 𝔸), map_natCast (algebraMap ℚ 𝔸)]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (pow_nonneg hx _)
    linarith [ih (by omega)]

/-- For $k \ge 1$ and $0 \le x$, the truncated exponential sum $e_k(x)$ is strictly positive. -/
theorem expPartialSum_pos_of_nonneg {k : ℕ} (hk : 1 ≤ k) {x : 𝔸} (hx : 0 ≤ x) :
    0 < expPartialSum k x :=
  zero_lt_one.trans_le (one_le_expPartialSum_of_nonneg hk hx)

end ExpPartialSumOrder

section ExpPartialSumConverge

/-- In a complete normed `ℚ`-algebra, `expPartialSum k x` converges to `NormedSpace.exp x`. -/
theorem tendsto_expPartialSum_exp {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸]
    [CompleteSpace 𝔸] (x : 𝔸) :
    Tendsto (fun k ↦ expPartialSum k x) atTop (𝓝 (NormedSpace.exp x)) := by
  have hsum := NormedSpace.expSeries_hasSum_exp (𝕂 := ℚ) x
  have heq : (fun k : ℕ ↦ ∑ r ∈ Finset.range k, NormedSpace.expSeries ℚ 𝔸 r fun _ ↦ x) =
      fun k ↦ expPartialSum k x := by
    ext k
    simp [expPartialSum_def, NormedSpace.expSeries_apply_eq]
  rw [← heq]
  exact hsum.tendsto_sum_nat

private lemma sum_antidiagonal_inv_factorial_neg (m : ℕ) (hm : 1 ≤ m) :
    ∑ p ∈ Finset.range (m + 1) ×ˢ Finset.range (m + 1) with p.1 + p.2 = m,
      (p.1 !⁻¹ : ℚ) * ((-1 : ℚ) ^ p.2 * (p.2 !⁻¹ : ℚ)) = 0 := by
  have hconv :
      ∑ p ∈ Finset.range (m + 1) ×ˢ Finset.range (m + 1) with p.1 + p.2 = m,
        (p.1 !⁻¹ : ℚ) * ((-1 : ℚ) ^ p.2 * (p.2 !⁻¹ : ℚ)) =
      (m !⁻¹ : ℚ) * ∑ r ∈ Finset.range (m + 1), (m.choose r : ℚ) * (-1 : ℚ) ^ (m - r) := by
    rw [Finset.mul_sum]
    have hbij :
        ∑ p ∈ Finset.range (m + 1) ×ˢ Finset.range (m + 1) with p.1 + p.2 = m,
          (p.1 !⁻¹ : ℚ) * ((-1 : ℚ) ^ p.2 * (p.2 !⁻¹ : ℚ)) =
        ∑ r ∈ Finset.range (m + 1),
          (r !⁻¹ : ℚ) * ((-1 : ℚ) ^ (m - r) * ((m - r)!⁻¹ : ℚ)) := by
      refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        exact Finset.mem_range.mpr hp.1.1
      · intro p₁ hp₁ p₂ hp₂ h
        rw [Finset.mem_filter] at hp₁ hp₂
        ext
        · exact h
        · omega
      · intro r hr
        rw [Finset.mem_range] at hr
        refine ⟨(r, m - r), ?_, rfl⟩
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨⟨hr, by omega⟩, by omega⟩
      · intro p hp
        rw [Finset.mem_filter] at hp
        have hp2 : p.2 = m - p.1 := by omega
        rw [hp2]
    rw [hbij]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    have hle : r ≤ m := Nat.lt_succ_iff.mp hr
    have hchoose : (m.choose r : ℚ) * (r ! : ℚ) * ((m - r)! : ℚ) = (m ! : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
    have hfac1 : (r ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hfac2 : ((m - r)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - r))
    have hfacm : (m ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hfac1, hfac2, hfacm]
    linarith
  rw [hconv]
  have hbin : ∑ r ∈ Finset.range (m + 1), (m.choose r : ℚ) * (-1 : ℚ) ^ (m - r) = 0 := by
    have h := add_pow (1 : ℚ) (-1 : ℚ) m
    simpa [mul_comm, Nat.ne_of_gt hm] using h.symm
  rw [hbin, mul_zero]

private lemma eval₂_finset_sum {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (x : S)
    {ι : Type*} (s : Finset ι) (g : ι → Polynomial R) :
    Polynomial.eval₂ f x (∑ j ∈ s, g j) = ∑ j ∈ s, Polynomial.eval₂ f x (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Polynomial.eval₂_add, ih, Finset.sum_insert ha]

/-- For every $k \ge 1$ and $x$ in a commutative `ℚ`-algebra,
$1 - e_k(x) e_k(-x) = x^k \frac{Q_k(x)}{k!}$ where $Q_k = \mathrm{expPartialSumRecipPoly}(k)$
has degree at most $k - 2$. -/
theorem expPartialSum_mul_neg_sub {𝔸 : Type*} [CommRing 𝔸] [Algebra ℚ 𝔸]
    {k : ℕ} (hk : 1 ≤ k) (x : 𝔸) :
    1 - expPartialSum k x * expPartialSum k (-x) =
      (k !⁻¹ : ℚ) • (x ^ k * Polynomial.eval₂ (algebraMap ℚ 𝔸) x (expPartialSumRecipPoly k)) := by
  have hprod : expPartialSum k x * expPartialSum k (-x) =
      ∑ m ∈ Finset.range (2 * k - 1),
        (∑ p ∈ Finset.range k ×ˢ Finset.range k with p.1 + p.2 = m,
          (p.1 !⁻¹ : ℚ) * ((-1 : ℚ) ^ p.2 * (p.2 !⁻¹ : ℚ))) • x ^ m := by
    rw [mul_comm]
    simp only [expPartialSum_def, Finset.sum_mul, Finset.mul_sum]
    rw [← Finset.sum_product']
    have hterm : ∀ p : ℕ × ℕ,
        ((p.2 !⁻¹ : ℚ) • (-x) ^ p.2) * ((p.1 !⁻¹ : ℚ) • x ^ p.1) =
          ((p.1 !⁻¹ : ℚ) * ((-1 : ℚ) ^ p.2 * (p.2 !⁻¹ : ℚ))) • x ^ (p.1 + p.2) := by
      intro p
      rw [neg_eq_neg_one_mul x, mul_pow]
      simp only [Algebra.smul_def, map_mul, pow_add]
      have hneg : ((-1 : 𝔸) ^ p.2) = algebraMap ℚ 𝔸 ((-1 : ℚ) ^ p.2) := by
        rw [map_pow, map_neg, map_one]
      rw [hneg]
      ring
    rw [Finset.sum_congr rfl fun p _ ↦ hterm p]
    symm
    simp_rw [Finset.sum_smul]
    conv_lhs =>
      enter [2, m]
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [← (Finset.mem_filter.mp hi).2]]
    apply Finset.sum_fiberwise_of_maps_to
    intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
    omega
  have hsplit : ∑ m ∈ Finset.range (2 * k - 1),
      (∑ p ∈ Finset.range k ×ˢ Finset.range k with p.1 + p.2 = m,
        (p.1 !⁻¹ : ℚ) * ((-1 : ℚ) ^ p.2 * (p.2 !⁻¹ : ℚ))) • x ^ m =
      1 + ∑ j ∈ Finset.range (k - 1),
        (∑ p ∈ Finset.range k ×ˢ Finset.range k with p.1 + p.2 = k + j,
          (p.1 !⁻¹ : ℚ) * ((-1 : ℚ) ^ p.2 * (p.2 !⁻¹ : ℚ))) • x ^ (k + j) := by
    have hle : k ≤ 2 * k - 1 := by omega
    rw [← Finset.sum_range_add_sum_Ico _ hle]
    have hlow : ∑ m ∈ Finset.range k,
        (∑ p ∈ Finset.range k ×ˢ Finset.range k with p.1 + p.2 = m,
          (p.1 !⁻¹ : ℚ) * ((-1 : ℚ) ^ p.2 * (p.2 !⁻¹ : ℚ))) • x ^ m = 1 := by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [Nat.add_comm 1 k', Finset.sum_range_succ']
      have hzero : (∑ p ∈ Finset.range (k' + 1) ×ˢ Finset.range (k' + 1) with p.1 + p.2 = 0,
          (p.1 !⁻¹ : ℚ) * ((-1 : ℚ) ^ p.2 * (p.2 !⁻¹ : ℚ))) • x ^ 0 = 1 := by
        have hfilt : (Finset.range (k' + 1) ×ˢ Finset.range (k' + 1)).filter
            (fun p ↦ p.1 + p.2 = 0) = {(0, 0)} := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            Finset.mem_singleton, Prod.mk.injEq]
          omega
        rw [hfilt]
        simp
      rw [hzero]
      have hmid : ∑ i ∈ Finset.range k',
          (∑ p ∈ Finset.range (k' + 1) ×ˢ Finset.range (k' + 1) with p.1 + p.2 = i + 1,
            (p.1 !⁻¹ : ℚ) * ((-1 : ℚ) ^ p.2 * (p.2 !⁻¹ : ℚ))) • x ^ (i + 1) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        have hfilt : (Finset.range (k' + 1) ×ˢ Finset.range (k' + 1)).filter
            (fun p ↦ p.1 + p.2 = i + 1) =
            (Finset.range (i + 2) ×ˢ Finset.range (i + 2)).filter
              (fun p ↦ p.1 + p.2 = i + 1) := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          omega
        rw [hfilt, sum_antidiagonal_inv_factorial_neg (i + 1) (by omega), zero_smul]
      rw [hmid, zero_add]
    rw [hlow]
    congr 1
    have hico : Finset.Ico k (2 * k - 1) = Finset.image (fun j ↦ k + j) (Finset.range (k - 1)) := by
      ext m
      simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨m - k, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        omega
    rw [hico, Finset.sum_image (fun a _ b _ h ↦ by omega)]
  rw [hprod, hsplit]
  have hrhs :
      (k !⁻¹ : ℚ) • (x ^ k * Polynomial.eval₂ (algebraMap ℚ 𝔸) x (expPartialSumRecipPoly k)) =
      - ∑ j ∈ Finset.range (k - 1),
        (∑ p ∈ Finset.range k ×ˢ Finset.range k with p.1 + p.2 = k + j,
          (p.1 !⁻¹ : ℚ) * ((-1 : ℚ) ^ p.2 * (p.2 !⁻¹ : ℚ))) • x ^ (k + j) := by
    rw [expPartialSumRecipPoly, eval₂_finset_sum]
    simp only [Polynomial.eval₂_monomial]
    rw [Finset.mul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfac : (k ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    simp only [Algebra.smul_def, map_mul, map_neg, pow_add]
    calc
      algebraMap ℚ 𝔸 (k !⁻¹ : ℚ) *
          (x ^ k * (algebraMap ℚ 𝔸 (k ! : ℚ) *
            -algebraMap ℚ 𝔸 (∑ p ∈ Finset.range k ×ˢ Finset.range k with p.1 + p.2 = k + j,
              (p.1 !⁻¹ : ℚ) * ((-1 : ℚ) ^ p.2 * (p.2 !⁻¹ : ℚ))) * x ^ j))
        = (algebraMap ℚ 𝔸 ((k !⁻¹ : ℚ) * (k ! : ℚ))) *
            (-(algebraMap ℚ 𝔸 (∑ p ∈ Finset.range k ×ˢ Finset.range k with p.1 + p.2 = k + j,
              (p.1 !⁻¹ : ℚ) * ((-1 : ℚ) ^ p.2 * (p.2 !⁻¹ : ℚ))) * (x ^ k * x ^ j))) := by
          rw [map_mul]; ring
      _ = -(algebraMap ℚ 𝔸 (∑ p ∈ Finset.range k ×ˢ Finset.range k with p.1 + p.2 = k + j,
            (p.1 !⁻¹ : ℚ) * ((-1 : ℚ) ^ p.2 * (p.2 !⁻¹ : ℚ))) * (x ^ k * x ^ j)) := by
          rw [inv_mul_cancel₀ hfac, map_one, one_mul]
  rw [hrhs]
  abel

end ExpPartialSumConverge

/-! ### Confluent hypergeometric function ${}_1\mathrm{F}_1(a; b; x)$ -/

section Field

variable {𝕂 : Type*} (𝔸 : Type*) [Field 𝕂] [Ring 𝔸] [Algebra 𝕂 𝔸] [TopologicalSpace 𝔸]
  [IsTopologicalRing 𝔸]

/-- The $n$-th series coefficient $\frac{(a)_n}{n! (b)_n}$ of the confluent hypergeometric
function ${}_1\mathrm{F}_1(a; b; x)$. -/
@[expose] noncomputable def confluentHypergeometricCoefficient (a b : 𝕂) (n : ℕ) : 𝕂 :=
  (n !⁻¹ : 𝕂) * (ascPochhammer 𝕂 n).eval a * ((ascPochhammer 𝕂 n).eval b)⁻¹

/-- `confluentHypergeometricSeries 𝔸 a b` is the `FormalMultilinearSeries` whose sum is
the confluent hypergeometric function ${}_1\mathrm{F}_1(a; b; x)$. -/
@[expose] noncomputable def confluentHypergeometricSeries (a b : 𝕂) :
    FormalMultilinearSeries 𝕂 𝔸 𝔸 :=
  ofScalars 𝔸 (confluentHypergeometricCoefficient a b)

variable {𝔸} (a b : 𝕂)

/-- Kummer's confluent hypergeometric function
${}_1\mathrm{F}_1(a; b; x) = \sum_{n=0}^{\infty} \frac{(a)_n}{(b)_n} \frac{x^n}{n!}$. -/
@[expose] noncomputable def confluentHypergeometric (x : 𝔸) : 𝔸 :=
  (confluentHypergeometricSeries 𝔸 a b).sum x

@[inherit_doc]
scoped notation "₁F₁" => confluentHypergeometric

theorem confluentHypergeometricSeries_apply_eq (x : 𝔸) (n : ℕ) :
    (confluentHypergeometricSeries 𝔸 a b n fun _ ↦ x) =
      confluentHypergeometricCoefficient a b n • x ^ n := by
  rw [confluentHypergeometricSeries, ofScalars_apply_eq]

theorem confluentHypergeometric_sum_eq (x : 𝔸) :
    (confluentHypergeometricSeries 𝔸 a b).sum x =
      ∑' n : ℕ, confluentHypergeometricCoefficient a b n • x ^ n :=
  tsum_congr fun n ↦ confluentHypergeometricSeries_apply_eq a b x n

theorem confluentHypergeometric_eq_tsum :
    ₁F₁ a b = fun (x : 𝔸) ↦ ∑' n : ℕ, confluentHypergeometricCoefficient a b n • x ^ n :=
  funext (confluentHypergeometric_sum_eq a b)

@[simp]
theorem confluentHypergeometric_zero : ₁F₁ a b (0 : 𝔸) = 1 := by
  rw [confluentHypergeometric_eq_tsum]
  dsimp only
  have h0 : confluentHypergeometricCoefficient a b 0 • (0 : 𝔸) ^ 0 = 1 := by
    simp [confluentHypergeometricCoefficient]
  have hpos : ∀ n : ℕ, n ≠ 0 → confluentHypergeometricCoefficient a b n • (0 : 𝔸) ^ n = 0 := by
    intro n hn
    simp [zero_pow hn]
  rw [tsum_eq_single 0 hpos, h0]

end Field

section EntireConvergence

open Real

variable {𝕂 : Type*} (𝔸 : Type*) [RCLike 𝕂] [NormedDivisionRing 𝔸] [NormedAlgebra 𝕂 𝔸]
  (a b : 𝕂)

/-- When $b$ is not a non-positive integer, `confluentHypergeometricSeries 𝔸 a b` has infinite
radius of convergence (`⊤`). -/
theorem confluentHypergeometricSeries_radius_top (hb : ∀ kn : ℕ, (kn : 𝕂) ≠ -b) :
    (confluentHypergeometricSeries 𝔸 a b).radius = ⊤ := by
  by_cases ha : ∃ kn : ℕ, (kn : 𝕂) = -a
  · obtain ⟨kn, hkn⟩ := ha
    refine FormalMultilinearSeries.radius_eq_top_of_forall_image_add_eq_zero _ (kn + 1) fun n ↦ ?_
    rw [confluentHypergeometricSeries, ofScalars]
    ext
    have hev : (ascPochhammer 𝕂 (n + (kn + 1))).eval a = 0 :=
      (ascPochhammer_eval_eq_zero_iff (n + (kn + 1)) a).2 ⟨kn, by omega, hkn⟩
    simp [confluentHypergeometricCoefficient, hev]
  · push Not at ha
    rw [confluentHypergeometricSeries]
    have hne : ∀ᶠ n : ℕ in atTop, confluentHypergeometricCoefficient a b n ≠ 0 := by
      refine Eventually.of_forall fun n ↦ ?_
      simp only [confluentHypergeometricCoefficient, ne_eq, _root_.mul_eq_zero, inv_eq_zero]
      push Not
      refine ⟨⟨Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n), ?_⟩, ?_⟩
      · exact (ascPochhammer_eval_eq_zero_iff n a).not.2 (by push Not; exact fun k _ ↦ ha k)
      · exact (ascPochhammer_eval_eq_zero_iff n b).not.2 (by push Not; exact fun k _ ↦ hb k)
    refine ofScalars_radius_eq_top_of_tendsto 𝔸 _ hne ?_
    have heq : ∀ n : ℕ,
        ‖confluentHypergeometricCoefficient a b (n + 1)‖ /
          ‖confluentHypergeometricCoefficient a b n‖ =
        ‖(a + (n : 𝕂)) / ((1 : 𝕂) + (n : 𝕂))‖ * ‖b + (n : 𝕂)‖⁻¹ := by
      intro n
      simp only [confluentHypergeometricCoefficient, mul_inv_rev, factorial_succ, cast_mul,
        cast_add, cast_one, ascPochhammer_succ_eval, norm_mul, norm_inv, norm_div]
      have ha_ne : ‖Polynomial.eval a (ascPochhammer 𝕂 n)‖ ≠ 0 := by
        rw [norm_ne_zero_iff]
        exact (ascPochhammer_eval_eq_zero_iff n a).not.2 (by push Not; exact fun k _ ↦ ha k)
      have hb_ne : ‖Polynomial.eval b (ascPochhammer 𝕂 n)‖ ≠ 0 := by
        rw [norm_ne_zero_iff]
        exact (ascPochhammer_eval_eq_zero_iff n b).not.2 (by push Not; exact fun k _ ↦ hb k)
      have hf_ne : ‖(n ! : 𝕂)‖ ≠ 0 := by
        rw [norm_ne_zero_iff]
        exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      rw [add_comm (n : 𝕂) 1]
      field_simp [ha_ne, hb_ne, hf_ne]
    simp_rw [heq]
    have h1 : Tendsto (fun n : ℕ ↦ (a + (n : 𝕂)) / ((1 : 𝕂) + (n : 𝕂))) atTop (𝓝 1) := by
      simpa using tendsto_add_mul_div_add_mul_atTop_nhds a (1 : 𝕂) (1 : 𝕂) one_ne_zero
    have h2 : Tendsto (fun n : ℕ ↦ ‖b + (n : 𝕂)‖⁻¹) atTop (𝓝 0) := by
      refine tendsto_inv_atTop_zero.comp ?_
      have htri : ∀ n : ℕ, (n : ℝ) - ‖b‖ ≤ ‖b + (n : 𝕂)‖ := by
        intro n
        have h := norm_sub_norm_le (n : 𝕂) (-b)
        have hnat : ‖(n : 𝕂)‖ = (n : ℝ) := RCLike.norm_natCast n
        rw [norm_neg, sub_neg_eq_add, hnat, add_comm] at h
        linarith
      refine tendsto_atTop_mono htri ?_
      exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [norm_one] using (h1.norm).mul h2

/-- For every $x \in \mathbb{A}$ in a complete normed algebra and every $b \notin -\mathbb{N}$,
the confluent hypergeometric series for ${}_1\mathrm{F}_1(a; b; x)$ is summable. -/
theorem summable_confluentHypergeometric [CompleteSpace 𝔸]
    (hb : ∀ kn : ℕ, (kn : 𝕂) ≠ -b) (x : 𝔸) :
    Summable (fun n : ℕ ↦ confluentHypergeometricCoefficient a b n • x ^ n) := by
  have hrad := confluentHypergeometricSeries_radius_top 𝔸 a b hb
  have hx : x ∈ Metric.eball (0 : 𝔸) (confluentHypergeometricSeries 𝔸 a b).radius := by
    rw [hrad, Metric.mem_eball]
    exact edist_lt_top x 0
  have hsum := (confluentHypergeometricSeries 𝔸 a b).summable hx
  simpa only [confluentHypergeometricSeries_apply_eq] using hsum

end EntireConvergence

/-! ### Special parameter identities and Kummer transformation -/

section Identities

private lemma ascPochhammer_eval_one_eq_factorial {𝕂 : Type*} [Field 𝕂] (n : ℕ) :
    (ascPochhammer 𝕂 n).eval (1 : 𝕂) = (n ! : 𝕂) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma ascPochhammer_eval_nat_succ_mul_factorial {𝕂 : Type*} [Field 𝕂] (k n : ℕ) :
    (ascPochhammer 𝕂 n).eval ((k + 1 : ℕ) : 𝕂) * (k ! : 𝕂) = ((k + n)! : 𝕂) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval]
    have hstep : ((k + (m + 1))! : 𝕂) = ((k + m)! : 𝕂) * (((k + 1 : ℕ) : 𝕂) + (m : 𝕂)) := by
      have hnat : (k + (m + 1))! = (k + m)! * (k + 1 + m) := by
        rw [show k + (m + 1) = (k + m) + 1 by omega, Nat.factorial_succ]
        ring
      have hcast : ((k + (m + 1))! : 𝕂) = (((k + m)! * (k + 1 + m) : ℕ) : 𝕂) :=
        congrArg Nat.cast hnat
      rw [hcast]
      push_cast
      ring
    calc
      ((ascPochhammer 𝕂 m).eval ((k + 1 : ℕ) : 𝕂) * (((k + 1 : ℕ) : 𝕂) + (m : 𝕂))) * (k ! : 𝕂)
        = ((ascPochhammer 𝕂 m).eval ((k + 1 : ℕ) : 𝕂) * (k ! : 𝕂)) *
            (((k + 1 : ℕ) : 𝕂) + (m : 𝕂)) := by ring
      _ = ((k + m)! : 𝕂) * (((k + 1 : ℕ) : 𝕂) + (m : 𝕂)) := by rw [ih]
      _ = ((k + (m + 1))! : 𝕂) := hstep.symm

/-- Diagonal identity ${}_1\mathrm{F}_1(a; a; x) = \mathrm{NormedSpace.exp}\, x$ whenever
$a \notin -\mathbb{N}$. -/
theorem confluentHypergeometric_diag_eq_exp {𝕂 : Type*} {𝔸 : Type*} [RCLike 𝕂]
    [NormedDivisionRing 𝔸] [NormedAlgebra 𝕂 𝔸]
    {a : 𝕂} (ha : ∀ kn : ℕ, (kn : 𝕂) ≠ -a) (x : 𝔸) :
    ₁F₁ a a x = NormedSpace.exp x := by
  rw [confluentHypergeometric_eq_tsum, NormedSpace.exp_eq_tsum (𝕂 := 𝕂)]
  refine tsum_congr fun n ↦ ?_
  have hne : (ascPochhammer 𝕂 n).eval a ≠ 0 :=
    (ascPochhammer_eval_eq_zero_iff n a).not.2 (by push Not; exact fun k _ ↦ ha k)
  simp [confluentHypergeometricCoefficient, mul_assoc, mul_inv_cancel₀ hne]

/-- For upper parameter $1$ and lower parameter $k + 1$ ($k \in \mathbb{N}$),
${}_1\mathrm{F}_1(1; k + 1; x) = k! \sum_{n=0}^{\infty} \frac{x^n}{(k + n)!}$. -/
theorem confluentHypergeometric_one_nat_succ {𝕂 : Type*} {𝔸 : Type*} [RCLike 𝕂]
    [NormedDivisionRing 𝔸] [NormedAlgebra 𝕂 𝔸] [CompleteSpace 𝔸]
    (k : ℕ) (x : 𝔸) :
    ₁F₁ (1 : 𝕂) ((k + 1 : ℕ) : 𝕂) x =
      (k ! : 𝕂) • ∑' n : ℕ, (((k + n)!⁻¹ : 𝕂) • x ^ n) := by
  rw [confluentHypergeometric_eq_tsum]
  dsimp only
  have hb : ∀ kn : ℕ, (kn : 𝕂) ≠ -((k + 1 : ℕ) : 𝕂) := by
    intro kn h
    have hzero : ((kn : 𝕂) + ((k + 1 : ℕ) : 𝕂)) = 0 := by linear_combination h
    have hre := congrArg RCLike.re hzero
    rw [map_add, map_zero, ← RCLike.ofReal_natCast kn, RCLike.ofReal_re,
      ← RCLike.ofReal_natCast (k + 1), RCLike.ofReal_re] at hre
    have hpos : (0 : ℝ) < (kn : ℝ) + ((k + 1 : ℕ) : ℝ) := by positivity
    linarith
  have hsum := summable_confluentHypergeometric (𝔸 := 𝔸) (1 : 𝕂) ((k + 1 : ℕ) : 𝕂) hb x
  have hfk : (k ! : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hcoeff_eq : ∀ n : ℕ,
      confluentHypergeometricCoefficient (1 : 𝕂) ((k + 1 : ℕ) : 𝕂) n =
        (k ! : 𝕂) * ((k + n)!⁻¹ : 𝕂) := by
    intro n
    have hp1 := ascPochhammer_eval_one_eq_factorial (𝕂 := 𝕂) n
    have hpk := ascPochhammer_eval_nat_succ_mul_factorial (𝕂 := 𝕂) k n
    have hfn : (n ! : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hfkn : ((k + n)! : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + n))
    have hpk_ne : (ascPochhammer 𝕂 n).eval ((k + 1 : ℕ) : 𝕂) ≠ 0 := by
      intro hzero; rw [hzero, zero_mul] at hpk; exact hfkn hpk.symm
    rw [confluentHypergeometricCoefficient, hp1, inv_mul_cancel₀ hfn, one_mul]
    field_simp [hfk, hfkn, hpk_ne]
    exact hpk.symm
  have hterm :
      (fun n : ℕ ↦ confluentHypergeometricCoefficient (1 : 𝕂) ((k + 1 : ℕ) : 𝕂) n • x ^ n) =
      fun n : ℕ ↦ (k ! : 𝕂) • (((k + n)!⁻¹ : 𝕂) • x ^ n) := by
    ext n
    rw [hcoeff_eq, smul_smul]
  have hsum' : Summable (fun n : ℕ ↦ ((k + n)!⁻¹ : 𝕂) • x ^ n) := by
    have hback : (fun n : ℕ ↦ ((k + n)!⁻¹ : 𝕂) • x ^ n) =
        fun n : ℕ ↦ (k !⁻¹ : 𝕂) •
          (confluentHypergeometricCoefficient (1 : 𝕂) ((k + 1 : ℕ) : 𝕂) n • x ^ n) := by
      ext n
      rw [hcoeff_eq, smul_smul, ← mul_assoc, inv_mul_cancel₀ hfk, one_mul]
    rw [hback]
    exact hsum.const_smul _
  rw [hterm, hsum'.tsum_const_smul]

/-- Real Kummer tail identity: for all $k \in \mathbb{N}$ and $x \in \mathbb{R}$,
$$\frac{x^k}{k!} e^{-x} {}_1\mathrm{F}_1(1; k + 1; x) = 1 - e^{-x} e_k(x).$$ -/
theorem kummer_scaled_one_nat_succ_real (k : ℕ) (x : ℝ) :
    (x ^ k / (k ! : ℝ)) * (Real.exp (-x) * ₁F₁ (1 : ℝ) ((k + 1 : ℕ) : ℝ) x) =
      1 - Real.exp (-x) * expPartialSum k x := by
  rw [confluentHypergeometric_one_nat_succ (𝕂 := ℝ) k x]
  have hfk : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hcancel : (x ^ k / (k ! : ℝ)) * (Real.exp (-x) * ((k ! : ℝ) •
      ∑' n : ℕ, (((k + n)!⁻¹ : ℝ) • x ^ n))) =
      Real.exp (-x) * ∑' n : ℕ, x ^ (k + n) / ((k + n)! : ℝ) := by
    rw [smul_eq_mul]
    have hmul : (x ^ k / (k ! : ℝ)) * (Real.exp (-x) * ((k ! : ℝ) *
        ∑' n : ℕ, (((k + n)!⁻¹ : ℝ) • x ^ n))) =
        Real.exp (-x) * (x ^ k * ∑' n : ℕ, (((k + n)!⁻¹ : ℝ) • x ^ n)) := by
      field_simp [hfk]
    rw [hmul, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun n ↦ ?_
    rw [smul_eq_mul, pow_add, div_eq_inv_mul]
    ring
  rw [hcancel]
  have hexp : Real.exp x = expPartialSum k x + ∑' n : ℕ, x ^ (k + n) / ((k + n)! : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    dsimp only
    rw [← (NormedSpace.expSeries_div_hasSum_exp x).summable.sum_add_tsum_nat_add k]
    simp only [expPartialSum_def, Algebra.smul_def, map_inv₀, map_natCast, div_eq_inv_mul]
    congr 1
    refine tsum_congr fun n ↦ ?_
    rw [Nat.add_comm n k]
  calc
    Real.exp (-x) * ∑' n : ℕ, x ^ (k + n) / ((k + n)! : ℝ)
      = Real.exp (-x) * (Real.exp x - expPartialSum k x) := by
        rw [hexp]; ring
    _ = Real.exp (-x) * Real.exp x - Real.exp (-x) * expPartialSum k x := by ring
    _ = 1 - Real.exp (-x) * expPartialSum k x := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Complex Kummer tail identity: for all $k \in \mathbb{N}$ and $z \in \mathbb{C}$,
$$\frac{z^k}{k!} e^{-z} {}_1\mathrm{F}_1(1; k + 1; z) = 1 - e^{-z} e_k(z).$$ -/
theorem kummer_scaled_one_nat_succ_complex (k : ℕ) (z : ℂ) :
    (z ^ k / (k ! : ℂ)) * (Complex.exp (-z) * ₁F₁ (1 : ℂ) ((k + 1 : ℕ) : ℂ) z) =
      1 - Complex.exp (-z) * expPartialSum k z := by
  rw [confluentHypergeometric_one_nat_succ (𝕂 := ℂ) k z]
  have hfk : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hcancel : (z ^ k / (k ! : ℂ)) * (Complex.exp (-z) * ((k ! : ℂ) •
      ∑' n : ℕ, (((k + n)!⁻¹ : ℂ) • z ^ n))) =
      Complex.exp (-z) * ∑' n : ℕ, z ^ (k + n) / ((k + n)! : ℂ) := by
    rw [smul_eq_mul]
    have hmul : (z ^ k / (k ! : ℂ)) * (Complex.exp (-z) * ((k ! : ℂ) *
        ∑' n : ℕ, (((k + n)!⁻¹ : ℂ) • z ^ n))) =
        Complex.exp (-z) * (z ^ k * ∑' n : ℕ, (((k + n)!⁻¹ : ℂ) • z ^ n)) := by
      field_simp [hfk]
    rw [hmul, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun n ↦ ?_
    rw [smul_eq_mul, pow_add, div_eq_inv_mul]
    ring
  rw [hcancel]
  have hexp : Complex.exp z = expPartialSum k z + ∑' n : ℕ, z ^ (k + n) / ((k + n)! : ℂ) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    dsimp only
    rw [← (NormedSpace.expSeries_div_hasSum_exp z).summable.sum_add_tsum_nat_add k]
    simp only [expPartialSum_def, Algebra.smul_def, map_inv₀, map_natCast, div_eq_inv_mul]
    congr 1
    refine tsum_congr fun n ↦ ?_
    rw [Nat.add_comm n k]
  calc
    Complex.exp (-z) * ∑' n : ℕ, z ^ (k + n) / ((k + n)! : ℂ)
      = Complex.exp (-z) * (Complex.exp z - expPartialSum k z) := by
        rw [hexp]; ring
    _ = Complex.exp (-z) * Complex.exp z - Complex.exp (-z) * expPartialSum k z := by ring
    _ = 1 - Complex.exp (-z) * expPartialSum k z := by
        rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

/-- Special case $k = 1$ of Kummer's identity: $1 - e^{-x} = x e^{-x} {}_1\mathrm{F}_1(1; 2; x)$
and ${}_1\mathrm{F}_1(1; 2; -x) = e^{-x} {}_1\mathrm{F}_1(1; 2; x)$ for all $x \in \mathbb{R}$. -/
theorem kummer_one_two_neg_real (x : ℝ) :
    1 - Real.exp (-x) = x * (Real.exp (-x) * ₁F₁ (1 : ℝ) (2 : ℝ) x) ∧
      ₁F₁ (1 : ℝ) (2 : ℝ) (-x) = Real.exp (-x) * ₁F₁ (1 : ℝ) (2 : ℝ) x := by
  have h1 := kummer_scaled_one_nat_succ_real 1 x
  have h2 := kummer_scaled_one_nat_succ_real 1 (-x)
  norm_num [expPartialSum_one] at h1 h2
  refine ⟨h1.symm, ?_⟩
  by_cases hx : x = 0
  · subst hx; simp
  · have h3 : (-x) * (Real.exp x * ₁F₁ (1 : ℝ) (2 : ℝ) (-x)) = 1 - Real.exp x := by
      linarith [h2]
    have h4 : (-x) * ₁F₁ (1 : ℝ) (2 : ℝ) (-x) = (-x) * (Real.exp (-x) * ₁F₁ (1 : ℝ) (2 : ℝ) x) := by
      have he : Real.exp (-x) * Real.exp x = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc
        (-x) * ₁F₁ (1 : ℝ) (2 : ℝ) (-x)
          = (Real.exp (-x) * Real.exp x) * ((-x) * ₁F₁ (1 : ℝ) (2 : ℝ) (-x)) := by
            rw [he, one_mul]
        _ = Real.exp (-x) * ((-x) * (Real.exp x * ₁F₁ (1 : ℝ) (2 : ℝ) (-x))) := by ring
        _ = Real.exp (-x) * (1 - Real.exp x) := by rw [h3]
        _ = -(1 - Real.exp (-x)) := by linarith [he]
        _ = -(x * (Real.exp (-x) * ₁F₁ (1 : ℝ) (2 : ℝ) x)) := by rw [h1.symm]
        _ = (-x) * (Real.exp (-x) * ₁F₁ (1 : ℝ) (2 : ℝ) x) := by ring
    exact mul_left_cancel₀ (neg_ne_zero.mpr hx) h4

end Identities

/-! ### Contiguous recurrence relation (DLMF 13.3.2) -/

section Contiguous

private lemma ascPochhammer_eval_shift_one {𝕂 : Type*} [Field 𝕂] (b : 𝕂) (n : ℕ) :
    (ascPochhammer 𝕂 (n + 1)).eval (b - 1) = (b - 1) * (ascPochhammer 𝕂 n).eval b := by
  induction n with
  | zero => simp
  | succ m ih =>
    conv_lhs => rw [ascPochhammer_succ_eval]
    rw [ih, ascPochhammer_succ_eval]
    push_cast
    ring

private lemma ascPochhammer_eval_shift_succ {𝕂 : Type*} [Field 𝕂] (b : 𝕂) (n : ℕ) :
    b * (ascPochhammer 𝕂 n).eval (b + 1) = (ascPochhammer 𝕂 n).eval b * (b + (n : 𝕂)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    calc
      b * ((ascPochhammer 𝕂 m).eval (b + 1) * ((b + 1) + (m : 𝕂)))
        = (b * (ascPochhammer 𝕂 m).eval (b + 1)) * ((b + 1) + (m : 𝕂)) := by ring
      _ = ((ascPochhammer 𝕂 m).eval b * (b + (m : 𝕂))) * ((b + 1) + (m : 𝕂)) := by rw [ih]
      _ = ((ascPochhammer 𝕂 m).eval b * (b + (m : 𝕂))) * (b + ((m + 1 : ℕ) : 𝕂)) := by
          push_cast; ring

/-- Contiguous recurrence relation (DLMF 13.3.2) for Kummer's confluent hypergeometric function:
$$b(b - 1)\,{}_1\mathrm{F}_1(a; b - 1; x) + b(1 - b - x)\,{}_1\mathrm{F}_1(a; b; x)
  + (b - a) x\,{}_1\mathrm{F}_1(a; b + 1; x) = 0$$
whenever $b - 1, b, b + 1 \notin -\mathbb{N}$. -/
theorem confluentHypergeometric_contiguous {𝕂 : Type*} {𝔸 : Type*} [RCLike 𝕂]
    [NormedDivisionRing 𝔸] [NormedAlgebra 𝕂 𝔸] [CompleteSpace 𝔸]
    (a b : 𝕂) (hb : ∀ kn : ℕ, (kn : 𝕂) ≠ -(b - 1) ∧ (kn : 𝕂) ≠ -b ∧ (kn : 𝕂) ≠ -(b + 1))
    (x : 𝔸) :
    (b * (b - 1)) • ₁F₁ a (b - 1) x + (b * (1 - b)) • ₁F₁ a b x -
      b • (x * ₁F₁ a b x) + (b - a) • (x * ₁F₁ a (b + 1) x) = 0 := by
  have hb_sub : ∀ kn : ℕ, (kn : 𝕂) ≠ -(b - 1) := fun kn ↦ (hb kn).1
  have hb_mid : ∀ kn : ℕ, (kn : 𝕂) ≠ -b := fun kn ↦ (hb kn).2.1
  have hb_add : ∀ kn : ℕ, (kn : 𝕂) ≠ -(b + 1) := fun kn ↦ (hb kn).2.2
  have hb0 : b ≠ 0 := by
    intro h
    exact hb_mid 0 (by simp [h])
  have hb1 : b - 1 ≠ 0 := by
    intro h
    exact hb_sub 0 (by simp [h])
  have hs1 := summable_confluentHypergeometric (𝔸 := 𝔸) a (b - 1) hb_sub x
  have hs2 := summable_confluentHypergeometric (𝔸 := 𝔸) a b hb_mid x
  have hs3 := summable_confluentHypergeometric (𝔸 := 𝔸) a (b + 1) hb_add x
  rw [confluentHypergeometric_eq_tsum, confluentHypergeometric_eq_tsum,
    confluentHypergeometric_eq_tsum]
  dsimp only
  rw [← hs2.tsum_mul_left x, ← hs3.tsum_mul_left x]
  rw [← hs1.tsum_const_smul (b * (b - 1)), ← hs2.tsum_const_smul (b * (1 - b)),
    ← (hs2.mul_left x).tsum_const_smul b, ← (hs3.mul_left x).tsum_const_smul (b - a)]
  have hs1' := hs1.const_smul (b * (b - 1))
  have hs2' := hs2.const_smul (b * (1 - b))
  have hs2x' := (hs2.mul_left x).const_smul b
  have hs3x' := (hs3.mul_left x).const_smul (b - a)
  rw [← hs1'.tsum_add hs2', ← (hs1'.add hs2').tsum_sub hs2x',
    ← ((hs1'.add hs2').sub hs2x').tsum_add hs3x']
  have hcomb : Summable (fun n : ℕ ↦
      (b * (b - 1)) • (confluentHypergeometricCoefficient a (b - 1) n • x ^ n) +
      (b * (1 - b)) • (confluentHypergeometricCoefficient a b n • x ^ n) -
      b • (x * (confluentHypergeometricCoefficient a b n • x ^ n)) +
      (b - a) • (x * (confluentHypergeometricCoefficient a (b + 1) n • x ^ n))) :=
    ((hs1'.add hs2').sub hs2x').add hs3x'
  have hpartial : ∀ N : ℕ,
      ∑ n ∈ Finset.range (N + 1),
        ((b * (b - 1)) • (confluentHypergeometricCoefficient a (b - 1) n • x ^ n) +
         (b * (1 - b)) • (confluentHypergeometricCoefficient a b n • x ^ n) -
         b • (x * (confluentHypergeometricCoefficient a b n • x ^ n)) +
         (b - a) • (x * (confluentHypergeometricCoefficient a (b + 1) n • x ^ n))) =
      (-b * confluentHypergeometricCoefficient a b N +
        (b - a) * confluentHypergeometricCoefficient a (b + 1) N) • x ^ (N + 1) := by
    intro N
    induction N with
    | zero =>
      rw [Finset.sum_range_one]
      simp only [confluentHypergeometricCoefficient, Nat.factorial_zero, Nat.cast_one, inv_one,
        ascPochhammer_zero, Polynomial.eval_one, mul_one, pow_zero, one_smul]
      rw [← add_smul]
      have h0 : b * (b - 1) + b * (1 - b) = 0 := by ring
      rw [h0, zero_smul, zero_sub, ← neg_smul, ← add_smul]
      conv_lhs => rw [← _root_.pow_one x]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hstep :
          (b * (b - 1)) * confluentHypergeometricCoefficient a (b - 1) (m + 1) +
          (b * (1 - b)) * confluentHypergeometricCoefficient a b (m + 1) +
          (-b * confluentHypergeometricCoefficient a b m +
            (b - a) * confluentHypergeometricCoefficient a (b + 1) m) = 0 := by
        have hp_b : (ascPochhammer 𝕂 m).eval b ≠ 0 :=
          (ascPochhammer_eval_eq_zero_iff m b).not.2 (by push Not; exact fun k _ ↦ hb_mid k)
        have hp_bm : (b + (m : 𝕂)) ≠ 0 := by
          intro h
          exact hb_mid m (by linear_combination h)
        have hfm : (m ! : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have hfm1 : ((m + 1)! : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
        have h_c1 : confluentHypergeometricCoefficient a (b - 1) (m + 1) =
            ((m + 1)!⁻¹ : 𝕂) * ((ascPochhammer 𝕂 m).eval a * (a + (m : 𝕂))) *
              ((b - 1) * (ascPochhammer 𝕂 m).eval b)⁻¹ := by
          rw [confluentHypergeometricCoefficient, ascPochhammer_succ_eval,
            ascPochhammer_eval_shift_one]
        have h_c2 : confluentHypergeometricCoefficient a b (m + 1) =
            ((m + 1)!⁻¹ : 𝕂) * ((ascPochhammer 𝕂 m).eval a * (a + (m : 𝕂))) *
              ((ascPochhammer 𝕂 m).eval b * (b + (m : 𝕂)))⁻¹ := by
          rw [confluentHypergeometricCoefficient, ascPochhammer_succ_eval,
            ascPochhammer_succ_eval]
        have h_c3 : confluentHypergeometricCoefficient a (b + 1) m =
            (m !⁻¹ : 𝕂) * (ascPochhammer 𝕂 m).eval a * b *
              ((ascPochhammer 𝕂 m).eval b * (b + (m : 𝕂)))⁻¹ := by
          rw [confluentHypergeometricCoefficient, ← ascPochhammer_eval_shift_succ]
          have hpa_add : (ascPochhammer 𝕂 m).eval (b + 1) ≠ 0 :=
            (ascPochhammer_eval_eq_zero_iff m (b + 1)).not.2 (by push Not; exact fun k _ ↦ hb_add k)
          field_simp [hb0, hpa_add, hp_b, hp_bm]
        rw [h_c1, h_c2, h_c3, confluentHypergeometricCoefficient]
        have hfac_rel : ((m + 1)! : 𝕂) = (m ! : 𝕂) * ((m : 𝕂) + 1) := by
          rw [Nat.factorial_succ]
          push_cast
          ring
        field_simp [hb0, hb1, hp_b, hp_bm, hfm, hfm1]
        rw [hfac_rel]
        ring
      have hmulx : ∀ (c : 𝕂) (y : 𝔸), x * (c • y) = c • (x * y) := fun c y ↦ mul_smul_comm c x y
      rw [hmulx, hmulx, ← _root_.pow_succ']
      simp only [smul_smul, ← add_smul]
      have hcoeff_id :
          (-b * confluentHypergeometricCoefficient a b m +
            (b - a) * confluentHypergeometricCoefficient a (b + 1) m) +
          ((b * (b - 1)) * confluentHypergeometricCoefficient a (b - 1) (m + 1) +
            (b * (1 - b)) * confluentHypergeometricCoefficient a b (m + 1)) =
          0 := by
        linear_combination hstep
      have hcomb_m1 :
          ((-b * confluentHypergeometricCoefficient a b m +
              (b - a) * confluentHypergeometricCoefficient a (b + 1) m) • x ^ (m + 1) +
            ((b * (b - 1)) * confluentHypergeometricCoefficient a (b - 1) (m + 1) +
              (b * (1 - b)) * confluentHypergeometricCoefficient a b (m + 1)) • x ^ (m + 1)) =
          0 := by
        rw [← add_smul, hcoeff_id, zero_smul]
      rw [← add_assoc, ← add_sub_assoc, hcomb_m1, zero_sub, ← neg_smul, ← add_smul, neg_mul]
  have htail_lim : Tendsto
      (fun N : ℕ ↦ (-b * confluentHypergeometricCoefficient a b N +
        (b - a) * confluentHypergeometricCoefficient a (b + 1) N) • x ^ (N + 1))
      atTop (𝓝 0) := by
    have hterm_eq : ∀ N : ℕ,
        (-b * confluentHypergeometricCoefficient a b N +
          (b - a) * confluentHypergeometricCoefficient a (b + 1) N) • x ^ (N + 1) =
        (-b) • (x * (confluentHypergeometricCoefficient a b N • x ^ N)) +
          (b - a) • (x * (confluentHypergeometricCoefficient a (b + 1) N • x ^ N)) := by
      intro N
      rw [mul_smul_comm, mul_smul_comm, ← _root_.pow_succ', add_smul, smul_smul, smul_smul]
    simp_rw [hterm_eq]
    have hlim1 := ((hs2.mul_left x).tendsto_atTop_zero.const_smul (-b))
    have hlim2 := ((hs3.mul_left x).tendsto_atTop_zero.const_smul (b - a))
    simpa using hlim1.add hlim2
  have ht1 := (tendsto_add_atTop_iff_nat 1).mpr hcomb.hasSum.tendsto_sum_nat
  have ht2 : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1),
      ((b * (b - 1)) • (confluentHypergeometricCoefficient a (b - 1) n • x ^ n) +
       (b * (1 - b)) • (confluentHypergeometricCoefficient a b n • x ^ n) -
       b • (x * (confluentHypergeometricCoefficient a b n • x ^ n)) +
       (b - a) • (x * (confluentHypergeometricCoefficient a (b + 1) n • x ^ n))))
      atTop (𝓝 0) :=
    htail_lim.congr fun N ↦ (hpartial N).symm
  exact tendsto_nhds_unique ht1 ht2

end Contiguous

end SpecialFunctions

/-! ### Complex exponential partial sums and Szegő–Rudin theorems -/

namespace Complex

open Filter Topology

/-- The `n`-th Taylor partial sum of the complex exponential function,
`P_n(z) = ∑ k ∈ Finset.range (n + 1), z ^ k / k!`. -/
noncomputable def expPartialSum (n : ℕ) (z : ℂ) : ℂ :=
  SpecialFunctions.expPartialSum (n + 1) z

/-- Definitional unfolding of `Complex.expPartialSum`. -/
theorem expPartialSum_def (n : ℕ) (z : ℂ) :
    expPartialSum n z = ∑ k ∈ Finset.range (n + 1), z ^ k / (Nat.factorial k : ℂ) := by
  rw [expPartialSum, SpecialFunctions.expPartialSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Algebra.smul_def, map_inv₀, map_natCast, div_eq_inv_mul]

/-- The zeroth exponential partial sum is identically `1`. -/
@[simp, grind =]
theorem expPartialSum_zero (z : ℂ) : expPartialSum 0 z = 1 :=
  SpecialFunctions.expPartialSum_one z

/-- Recurrence relation for `Complex.expPartialSum`. -/
theorem expPartialSum_succ (n : ℕ) (z : ℂ) :
    expPartialSum (n + 1) z = expPartialSum n z + z ^ (n + 1) / (Nat.factorial (n + 1) : ℂ) := by
  rw [expPartialSum, expPartialSum, SpecialFunctions.expPartialSum_succ, Algebra.smul_def,
    map_inv₀, map_natCast, div_eq_inv_mul]

/-- Every exponential partial sum takes the value `1` at the origin. -/
@[simp, grind =]
theorem expPartialSum_at_zero (n : ℕ) : expPartialSum n 0 = 1 :=
  SpecialFunctions.expPartialSum_at_zero (Nat.succ_pos n)

/-- Concrete root witness: `P_1(-1) = 0`. -/
theorem expPartialSum_one_neg_one : expPartialSum 1 (-1) = 0 := by
  simp [expPartialSum_succ, expPartialSum_zero]

/-- The derivative of `P_{m+1}` is `P_m`. -/
theorem hasDerivAt_expPartialSum_succ (m : ℕ) (z : ℂ) :
    HasDerivAt (expPartialSum (m + 1)) (expPartialSum m z) z :=
  SpecialFunctions.hasDerivAt_expPartialSum_succ (m + 1) z

private lemma uniform_approx_expPartialSum (R δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ z : ℂ, ‖z‖ ≤ R → ‖exp z - expPartialSum n z‖ < δ := by
  let M : ℝ := max R 0
  have _hM_nonneg : 0 ≤ M := le_max_right R 0
  have hR_le_M : R ≤ M := le_max_left R 0
  let g : ℕ → ℝ := fun k ↦ M ^ k / (Nat.factorial k : ℝ)
  have hg_nonneg : ∀ k, 0 ≤ g k := fun k ↦ by positivity
  have hg : Summable g := Real.summable_pow_div_factorial M
  have h_tendsto :
      Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), g k) atTop (𝓝 (∑' k, g k)) :=
    hg.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  rw [Metric.tendsto_atTop] at h_tendsto
  obtain ⟨N, hN⟩ := h_tendsto δ hδ
  refine ⟨N, fun n hn z hz ↦ ?_⟩
  have hzM : ‖z‖ ≤ M := hz.trans hR_le_M
  let f : ℕ → ℂ := fun k ↦ z ^ k / (Nat.factorial k : ℂ)
  have hf_le : ∀ k, ‖f k‖ ≤ g k := by
    intro k
    simp only [f, g, norm_div, norm_pow, Complex.norm_natCast]
    gcongr
  have hf_norm : Summable (fun k ↦ ‖f k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hf_le hg
  have hf : Summable f := hf_norm.of_norm
  have hexp : exp z = ∑' k, f k := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  have h_diff : exp z - expPartialSum n z = ∑' k, f (k + (n + 1)) := by
    rw [hexp, ← hf.sum_add_tsum_nat_add (n + 1), expPartialSum_def]
    simp only [f, add_sub_cancel_left]
  have hg_diff : ∑' k, g (k + (n + 1)) = ∑' k, g k - ∑ k ∈ Finset.range (n + 1), g k := by
    linarith [hg.sum_add_tsum_nat_add (n + 1)]
  have hg_tail_nonneg : 0 ≤ ∑' k, g (k + (n + 1)) :=
    tsum_nonneg fun k ↦ hg_nonneg (k + (n + 1))
  have hdist : dist (∑ k ∈ Finset.range (n + 1), g k) (∑' k, g k) < δ := hN n hn
  rw [Real.dist_eq, abs_sub_comm] at hdist
  have htail_lt : ∑' k, g (k + (n + 1)) < δ := by
    rw [← hg_diff] at hdist
    rwa [abs_of_nonneg hg_tail_nonneg] at hdist
  calc
    ‖exp z - expPartialSum n z‖ = ‖∑' k, f (k + (n + 1))‖ := by rw [h_diff]
    _ ≤ ∑' k, ‖f (k + (n + 1))‖ :=
      norm_tsum_le_tsum_norm ((summable_nat_add_iff (n + 1)).mpr hf_norm)
    _ ≤ ∑' k, g (k + (n + 1)) :=
      ((summable_nat_add_iff (n + 1)).mpr hf_norm).tsum_le_tsum (fun k ↦ hf_le (k + (n + 1)))
        ((summable_nat_add_iff (n + 1)).mpr hg)
    _ < δ := htail_lt

/-- **Szegő–Rudin theorem, part I (escape of zeros of `P_n`).** For every radius `R : ℝ`, there
exists `N : ℕ` such that for all `n ≥ N`, the partial sum `expPartialSum n` has no zeros in the
closed disk `{z : ℂ | ‖z‖ ≤ R}`. -/
theorem eventually_expPartialSum_ne_zero_of_norm_le (R : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ z : ℂ, ‖z‖ ≤ R → expPartialSum n z ≠ 0 := by
  have hδ : 0 < Real.exp (-R) / 2 := by positivity
  obtain ⟨N, hN⟩ := uniform_approx_expPartialSum R (Real.exp (-R) / 2) hδ
  refine ⟨N, fun n hn z hz hPz ↦ ?_⟩
  have h_lt := hN n hn z hz
  rw [hPz, sub_zero, Complex.norm_exp] at h_lt
  have hre : -R ≤ z.re := by
    have h1 : |z.re| ≤ R := (Complex.abs_re_le_norm z).trans hz
    linarith [neg_abs_le z.re]
  have hexp_le : Real.exp (-R) ≤ Real.exp z.re := Real.exp_le_exp.mpr hre
  linarith [Real.exp_pos (-R)]

/-- **Szegő–Rudin theorem, part II (accumulation of roots of `P_n(z) = 1` at `2πiℤ`).** For every
integer `k : ℤ` and every `ε > 0`, eventually `expPartialSum n z = 1` has a solution within `ε`
of `2 * π * I * k`. -/
theorem eventually_exists_expPartialSum_eq_one_near (k : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ z : ℂ,
      ‖z - 2 * (Real.pi : ℂ) * I * (k : ℂ)‖ < ε ∧ expPartialSum n z = 1 := by
  let z₀ : ℂ := 2 * (Real.pi : ℂ) * I * (k : ℂ)
  have hz₀ : exp z₀ = 1 := by
    rw [Complex.exp_eq_one_iff]
    exact ⟨k, by ring⟩
  have h_cont : ContinuousAt exp z₀ := Complex.continuous_exp.continuousAt
  rw [Metric.continuousAt_iff] at h_cont
  obtain ⟨δ₁, hδ₁, h_exp_near⟩ := h_cont (1 / 4) (by norm_num)
  let r : ℝ := min (ε / 2) (δ₁ / 2)
  have hr_pos : 0 < r := by positivity
  have hr_nonneg : 0 ≤ r := le_of_lt hr_pos
  have hr_lt_ε : r < ε := (min_le_left _ _).trans_lt (by linarith)
  have hr_lt_δ₁ : r < δ₁ := (min_le_right _ _).trans_lt (by linarith)
  let R : ℝ := ‖z₀‖ + r
  obtain ⟨N₁, hN₁⟩ := uniform_approx_expPartialSum R (min (1 / 4) (r / 2)) (by positivity)
  refine ⟨N₁ + 1, fun n hn ↦ ?_⟩
  have hn1 : n - 1 ≥ N₁ := by omega
  have hn0 : n ≥ N₁ := by omega
  have hn_succ : (n - 1) + 1 = n := by omega
  let T : ℂ → ℂ := fun w ↦ w - (expPartialSum n w - 1)
  have hT_deriv : ∀ w : ℂ, HasDerivAt T (1 - expPartialSum (n - 1) w) w := by
    intro w
    have hPw : HasDerivAt (expPartialSum n) (expPartialSum (n - 1) w) w := by
      rw [← hn_succ]
      exact hasDerivAt_expPartialSum_succ (n - 1) w
    exact (hasDerivAt_id' w).sub (hPw.sub_const 1)
  have h_ball_R : ∀ w ∈ Metric.closedBall z₀ r, ‖w‖ ≤ R := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    calc
      ‖w‖ = ‖z₀ + (w - z₀)‖ := by ring_nf
      _ ≤ ‖z₀‖ + ‖w - z₀‖ := norm_add_le _ _
      _ ≤ ‖z₀‖ + r := by linarith
  have hT_bound : ∀ w ∈ Metric.closedBall z₀ r, ‖deriv T w‖ ≤ (1 / 2 : ℝ) := by
    intro w hw
    rw [(hT_deriv w).deriv]
    have hw_δ₁ : dist w z₀ < δ₁ := (Metric.mem_closedBall.mp hw).trans_lt hr_lt_δ₁
    have h1 : ‖1 - exp w‖ ≤ 1 / 4 := by
      have := h_exp_near hw_δ₁
      rw [hz₀, dist_eq_norm, norm_sub_rev] at this
      exact le_of_lt this
    have h2 : ‖exp w - expPartialSum (n - 1) w‖ ≤ 1 / 4 := by
      have := hN₁ (n - 1) hn1 w (h_ball_R w hw)
      exact (le_of_lt this).trans (min_le_left _ _)
    calc
      ‖1 - expPartialSum (n - 1) w‖
          = ‖(1 - exp w) + (exp w - expPartialSum (n - 1) w)‖ := by ring_nf
      _ ≤ ‖1 - exp w‖ + ‖exp w - expPartialSum (n - 1) w‖ := norm_add_le _ _
      _ ≤ 1 / 4 + 1 / 4 := by linarith
      _ = 1 / 2 := by norm_num
  have hT_lip : ∀ x ∈ Metric.closedBall z₀ r, ∀ y ∈ Metric.closedBall z₀ r,
      ‖T x - T y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_deriv_le
      (fun w _ ↦ (hT_deriv w).differentiableAt) hT_bound (convex_closedBall z₀ r) hy hx
  have h_maps : ∀ w ∈ Metric.closedBall z₀ r, T w ∈ Metric.closedBall z₀ r := by
    intro w hw
    have hw' : ‖w - z₀‖ ≤ r := by rwa [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hz₀_mem : z₀ ∈ Metric.closedBall z₀ r := Metric.mem_closedBall_self hr_nonneg
    have h_step1 : ‖T w - T z₀‖ ≤ (1 / 2 : ℝ) * ‖w - z₀‖ := hT_lip w hw z₀ hz₀_mem
    have h_step2 : ‖T z₀ - z₀‖ ≤ r / 2 := by
      have hTz₀ : T z₀ - z₀ = exp z₀ - expPartialSum n z₀ := by
        simp only [T, hz₀]
        ring
      rw [hTz₀]
      have := hN₁ n hn0 z₀ (h_ball_R z₀ hz₀_mem)
      exact (le_of_lt this).trans (min_le_right _ _)
    calc
      ‖T w - z₀‖ = ‖(T w - T z₀) + (T z₀ - z₀)‖ := by ring_nf
      _ ≤ ‖T w - T z₀‖ + ‖T z₀ - z₀‖ := norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * r + r / 2 := by linarith
      _ = r := by ring
  have : Nonempty (Metric.closedBall z₀ r) := ⟨⟨z₀, Metric.mem_closedBall_self hr_nonneg⟩⟩
  let g : Metric.closedBall z₀ r → Metric.closedBall z₀ r :=
    fun w ↦ ⟨T w.val, h_maps w.val w.property⟩
  have hg : ContractingWith (1 / 2) g := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    push_cast
    exact hT_lip x.val x.property y.val y.property
  let w := ContractingWith.fixedPoint g hg
  have hw : g w = w := ContractingWith.fixedPoint_isFixedPt hg
  have hT_fix : T w.val = w.val := congrArg Subtype.val hw
  have hQ_zero : expPartialSum n w.val = 1 := by
    dsimp [T] at hT_fix
    exact sub_eq_zero.mp (sub_eq_self.mp hT_fix)
  refine ⟨w.val, ?_, hQ_zero⟩
  rw [← dist_eq_norm]
  exact (Metric.mem_closedBall.mp w.property).trans_lt hr_lt_ε

/-- **Szegő–Rudin theorem, part III (localization of bounded roots of `P_n(z) = 1`).** For every
radius `R : ℝ` and tolerance `ε > 0`, eventually every root of `expPartialSum n z = 1` with
`‖z‖ ≤ R` lies within `ε` of `2 * π * I * k` for some integer `k : ℤ`. -/
theorem eventually_expPartialSum_eq_one_near_two_pi_I_mul_int (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ z : ℂ, ‖z‖ ≤ R → expPartialSum n z = 1 →
      ∃ k : ℤ, ‖z - 2 * (Real.pi : ℂ) * I * (k : ℂ)‖ < ε := by
  let S : Set ℂ :=
    {z : ℂ | ‖z‖ ≤ R ∧ ∀ k : ℤ, ε ≤ ‖z - 2 * (Real.pi : ℂ) * I * (k : ℂ)‖}
  have hS_eq : S = Metric.closedBall (0 : ℂ) R ∩
      ⋂ k : ℤ, {z : ℂ | ε ≤ ‖z - 2 * (Real.pi : ℂ) * I * (k : ℂ)‖} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Metric.mem_closedBall, dist_eq_norm, sub_zero,
      Set.mem_iInter, S]
  have hS_compact : IsCompact S := by
    rw [hS_eq]
    exact (isCompact_closedBall (0 : ℂ) R).inter_right
      (isClosed_iInter fun k ↦
        isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have hS_pos : ∀ z ∈ S, 0 < ‖exp z - 1‖ := by
    intro z hz
    rw [norm_pos_iff, sub_ne_zero]
    intro hexp
    rw [Complex.exp_eq_one_iff] at hexp
    obtain ⟨k, rfl⟩ := hexp
    have hle := hz.2 k
    have heq :
        (k : ℂ) * (2 * (Real.pi : ℂ) * I) - 2 * (Real.pi : ℂ) * I * (k : ℂ) = 0 := by ring
    rw [heq, norm_zero] at hle
    linarith
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · refine ⟨0, fun _ _ z hz _ ↦ ?_⟩
    by_contra! h_all
    have hzS : z ∈ S := ⟨hz, h_all⟩
    rw [hS_empty] at hzS
    exact hzS
  · have h_cont : ContinuousOn (fun z : ℂ ↦ ‖exp z - 1‖) S :=
      (Complex.continuous_exp.sub continuous_const).norm.continuousOn
    obtain ⟨z_min, hz_min_S, hz_min_le⟩ := hS_compact.exists_isMinOn hS_ne h_cont
    let δ : ℝ := ‖exp z_min - 1‖
    have hδ_pos : 0 < δ := hS_pos z_min hz_min_S
    obtain ⟨N, hN⟩ := uniform_approx_expPartialSum R δ hδ_pos
    refine ⟨N, fun n hn z hz hPz ↦ ?_⟩
    by_contra! h_all
    have hzS : z ∈ S := ⟨hz, h_all⟩
    have hle : δ ≤ ‖exp z - 1‖ := hz_min_le hzS
    have hlt : ‖exp z - 1‖ < δ := by simpa [hPz] using hN n hn z hz
    linarith

end Complex

end
