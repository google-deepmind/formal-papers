module

public import PaperLib.NumberTheory.SmoothNumbers.Basic

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Smooth Integer Intervals and Saddle-Point Rankin Upper Bounds

This module formalizes finite sets of $z$-smooth positive integers in real intervals together with
general and quantitative saddle-point Rankin Euler-product upper bounds on smooth integer counts
and reciprocal sums, following:
* real-threshold and real-interval smooth integer sets `Nat.smoothUpToReal`, `Nat.smoothIcc`, and
  `Nat.smoothIco`, their characterizations via prime divisors and the greatest prime factor
  `Nat.maxPrimeFac`, and their exact agreement for $z \ge 0$ with `Nat.smoothNumbersUpTo` and
  `Nat.factoredNumbersIcc`;
* general Rankin Euler-product upper bounds over `Nat.primesLE ⌊z⌋₊` for negative real moments
  $\sum_{d \in \mathcal{S}(X, z)} d^{-\sigma}$, interval reciprocal sums over $[Y, X]$ and
  $[Y, X)$ (both for $0 < \sigma \le 1$ and unconditionally via
  $\max(Y^{\sigma - 1}, X^{\sigma - 1})$), and the smooth counting function $|\mathcal{S}(X, z)|$;
* the saddle-point Rankin exponent `Nat.rankinExponent` ($\sigma(z, u) = 1 - \log(u + 2) / \log z$)
  and quantitative saddle-point upper bounds on the prime Euler product, $|\mathcal{S}(z^u, z)|$,
  $\sum_{d \in \mathcal{S}([z^u, X], z)} d^{-1}$, and $z$-adic block reciprocal sums
  $\sum_{d \in \mathcal{S}([z^N, z^{N + 1}), z)} d^{-1}$ in the range $z \ge 3$, $u \ge 0$,
  $u + 2 \le z^{1 / 4}$.

## Main declarations

- `Nat.smoothUpToReal`, `Nat.smoothIcc`, `Nat.smoothIco`: finite sets $\mathcal{S}(X, z)$,
  $\mathcal{S}([Y, X], z)$, and $\mathcal{S}([Y, X), z)$ of $z$-smooth positive integers on real
  intervals
- `Nat.smoothUpToReal_eq_smoothNumbersUpTo`, `Nat.smoothUpToReal_eq_factoredNumbersIcc`,
  `Nat.mem_smoothUpToReal_iff_maxPrimeFac_le`: bridges to `Nat.smoothNumbersUpTo`,
  `Nat.factoredNumbersIcc`, and `Nat.maxPrimeFac`
- `Nat.sum_smoothUpToReal_rpow_neg_le_prod`, `Nat.sum_smoothIcc_inv_le`,
  `Nat.sum_smoothIco_inv_le`, `Nat.sum_smoothIcc_inv_le_max`, `Nat.card_smoothUpToReal_le`:
  general Rankin Euler-product upper bounds for smooth moments, reciprocal sums, and counts
- `Nat.rankinExponent`, `Nat.prod_primesLE_inv_one_sub_rpow_neg_le_exp`,
  `Nat.prod_primesLE_inv_one_sub_rpow_neg_rankinExponent_le`: saddle-point Rankin exponent and
  quantitative Euler-product estimates
- `Nat.card_smoothUpToReal_rpow_le`, `Nat.sum_smoothIcc_rpow_inv_le`,
  `Nat.sum_smoothIco_pow_inv_le`: quantitative saddle-point bounds for $|\mathcal{S}(z^u, z)|$
  and smooth reciprocal sums on $[z^u, X]$ and $[z^N, z^{N + 1})$

## References

* Andrew Shallue, Jonathan Webster, *Advances in Tabulating Carmichael Numbers*,
  arXiv:2401.14495 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Nat

/-! ### Smooth Integer Sets on Real Intervals -/

section SmoothRealIntervals

/-- The finite set $\mathcal{S}(X, z)$ of $z$-smooth positive integers up to $X$, consisting of all
integers $d \in \{1, \dots, \lfloor X \rfloor_+\}$ whose prime factors satisfy $p \le z$. -/
noncomputable def smoothUpToReal (X z : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊X⌋₊).filter (fun d ↦ ∀ p ∈ d.primeFactors, (p : ℝ) ≤ z)

/-- Explicit definition of `Nat.smoothUpToReal`. -/
theorem smoothUpToReal_def (X z : ℝ) :
    smoothUpToReal X z =
      (Finset.Icc 1 ⌊X⌋₊).filter (fun d : ℕ ↦ ∀ p : ℕ, p ∈ d.primeFactors → (p : ℝ) ≤ z) :=
  rfl

/-- A natural number `d` belongs to `Nat.smoothUpToReal X z` if and only if `1 ≤ d ≤ ⌊X⌋₊` and
every prime factor `p ∈ d.primeFactors` satisfies `(p : ℝ) ≤ z`. -/
@[simp, grind =]
theorem mem_smoothUpToReal {X z : ℝ} {d : ℕ} :
    d ∈ smoothUpToReal X z ↔ (1 ≤ d ∧ d ≤ ⌊X⌋₊) ∧ ∀ p ∈ d.primeFactors, (p : ℝ) ≤ z := by
  simp [smoothUpToReal]

/-- A natural number $d$ belongs to `Nat.smoothUpToReal X z` if and only if $1 \le d$,
$(d : \mathbb{R}) \le X$, and every prime divisor $p \mid d$ satisfies $(p : \mathbb{R}) \le z$. -/
theorem mem_smoothUpToReal_iff_prime_dvd {X z : ℝ} {d : ℕ} :
    d ∈ smoothUpToReal X z ↔
      1 ≤ d ∧ (d : ℝ) ≤ X ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ z := by
  rw [mem_smoothUpToReal]
  constructor
  · rintro ⟨⟨hd1, hdX⟩, hp⟩
    have hX0 : 0 ≤ X := by
      by_contra! hlt
      rw [Nat.floor_of_nonpos hlt.le] at hdX
      omega
    refine ⟨hd1, (Nat.le_floor_iff hX0).mp hdX, fun p hp_prime hpd ↦ ?_⟩
    exact hp p (Nat.mem_primeFactors.mpr ⟨hp_prime, hpd, by omega⟩)
  · rintro ⟨hd1, hdX, hp⟩
    have hX0 : 0 ≤ X := le_trans (by positivity : (0 : ℝ) ≤ d) hdX
    refine ⟨⟨hd1, (Nat.le_floor_iff hX0).mpr hdX⟩, fun p hp_mem ↦ ?_⟩
    exact hp p (Nat.prime_of_mem_primeFactors hp_mem) (Nat.dvd_of_mem_primeFactors hp_mem)

/-- For $z \ge 0$, `Nat.smoothUpToReal X z` coincides with
`Nat.smoothNumbersUpTo ⌊X⌋₊ (⌊z⌋₊ + 1)`. -/
theorem smoothUpToReal_eq_smoothNumbersUpTo {X z : ℝ} (hz : 0 ≤ z) :
    smoothUpToReal X z = Nat.smoothNumbersUpTo ⌊X⌋₊ (⌊z⌋₊ + 1) := by
  ext d
  rw [mem_smoothUpToReal, Nat.mem_smoothNumbersUpTo, Nat.mem_smoothNumbers_succ_iff]
  constructor
  · rintro ⟨⟨hd1, hdX⟩, hp⟩
    refine ⟨hdX, hd1, fun p hp_prime hpd ↦ (Nat.le_floor_iff hz).mpr ?_⟩
    exact hp p (Nat.mem_primeFactors.mpr ⟨hp_prime, hpd, by omega⟩)
  · rintro ⟨hdX, hd0, hp⟩
    refine ⟨⟨hd0, hdX⟩, fun p hp_mem ↦ (Nat.le_floor_iff hz).mp ?_⟩
    exact hp p (Nat.prime_of_mem_primeFactors hp_mem) (Nat.dvd_of_mem_primeFactors hp_mem)

/-- For $z \ge 1$, a natural number $d$ belongs to `Nat.smoothUpToReal X z` if and only if
$1 \le d$, $(d : \mathbb{R}) \le X$, and its greatest prime factor satisfies
$(d.\mathrm{maxPrimeFac} : \mathbb{R}) \le z$. -/
theorem mem_smoothUpToReal_iff_maxPrimeFac_le {X z : ℝ} (hz : 1 ≤ z) {d : ℕ} :
    d ∈ smoothUpToReal X z ↔ 1 ≤ d ∧ (d : ℝ) ≤ X ∧ (d.maxPrimeFac : ℝ) ≤ z := by
  have hz0 : 0 ≤ z := zero_le_one.trans hz
  have hfz1 : 1 ≤ ⌊z⌋₊ := (Nat.one_le_floor_iff z).mpr hz
  rw [smoothUpToReal_eq_smoothNumbersUpTo hz0, Nat.mem_smoothNumbersUpTo,
    Nat.mem_smoothNumbers_succ_iff_maxPrimeFac_le hfz1, Nat.le_floor_iff hz0]
  constructor
  · rintro ⟨hdX, hd0, hgpf⟩
    have hX0 : 0 ≤ X := by
      by_contra! hlt
      rw [Nat.floor_of_nonpos hlt.le] at hdX
      omega
    exact ⟨Nat.one_le_iff_ne_zero.mpr hd0, (Nat.le_floor_iff hX0).mp hdX, hgpf⟩
  · rintro ⟨hd1, hdX, hgpf⟩
    have hX0 : 0 ≤ X := le_trans (by positivity : (0 : ℝ) ≤ d) hdX
    exact ⟨(Nat.le_floor_iff hX0).mpr hdX, by omega, hgpf⟩

/-- For $z \ge 0$, `Nat.smoothUpToReal X z` coincides with
`Nat.factoredNumbersIcc (Nat.primesLE ⌊z⌋₊) ⌊X⌋₊`. -/
theorem smoothUpToReal_eq_factoredNumbersIcc {X z : ℝ} (hz : 0 ≤ z) :
    smoothUpToReal X z = Nat.factoredNumbersIcc (Nat.primesLE ⌊z⌋₊) ⌊X⌋₊ := by
  ext d
  rw [mem_smoothUpToReal, Nat.mem_factoredNumbersIcc]
  refine and_congr_right fun _ ↦ ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
  · exact Nat.mem_primesLE.mpr
      ⟨(Nat.le_floor_iff hz).mpr (h p hp), Nat.prime_of_mem_primeFactors hp⟩
  · exact (Nat.le_floor_iff hz).mp (Nat.le_of_mem_primesLE (h hp))

/-- When $X < 1$, there are no positive integers at most $X$, so `Nat.smoothUpToReal X z` is
empty. -/
@[simp]
theorem smoothUpToReal_of_lt_one {X : ℝ} (hX : X < 1) (z : ℝ) :
    smoothUpToReal X z = ∅ := by
  ext d
  simp only [mem_smoothUpToReal_iff_prime_dvd, Finset.notMem_empty, iff_false]
  rintro ⟨hd1, hdX, _⟩
  have hd_ge : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  linarith

/-- The finite set $\mathcal{S}([Y, X], z)$ of $z$-smooth positive integers in the closed real
interval $[Y, X]$. -/
noncomputable def smoothIcc (Y X z : ℝ) : Finset ℕ :=
  (smoothUpToReal X z).filter (fun d ↦ Y ≤ (d : ℝ))

/-- Explicit definition of `Nat.smoothIcc`. -/
theorem smoothIcc_def (Y X z : ℝ) :
    smoothIcc Y X z = (smoothUpToReal X z).filter (fun d : ℕ ↦ Y ≤ (d : ℝ)) :=
  rfl

/-- A natural number `d` belongs to `Nat.smoothIcc Y X z` if and only if
`d ∈ Nat.smoothUpToReal X z` and `Y ≤ (d : ℝ)`. -/
@[simp, grind =]
theorem mem_smoothIcc {Y X z : ℝ} {d : ℕ} :
    d ∈ smoothIcc Y X z ↔ d ∈ smoothUpToReal X z ∧ Y ≤ (d : ℝ) := by
  simp [smoothIcc]

/-- A natural number $d$ belongs to `Nat.smoothIcc Y X z` if and only if $1 \le d$,
$Y \le (d : \mathbb{R}) \le X$, and every prime divisor $p \mid d$ satisfies
$(p : \mathbb{R}) \le z$. -/
theorem mem_smoothIcc_iff_prime_dvd {Y X z : ℝ} {d : ℕ} :
    d ∈ smoothIcc Y X z ↔
      1 ≤ d ∧ Y ≤ (d : ℝ) ∧ (d : ℝ) ≤ X ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ z := by
  rw [mem_smoothIcc, mem_smoothUpToReal_iff_prime_dvd]
  tauto

/-- For $z \ge 1$, a natural number $d$ belongs to `Nat.smoothIcc Y X z` if and only if
$1 \le d$, $Y \le (d : \mathbb{R}) \le X$, and $(d.\mathrm{maxPrimeFac} : \mathbb{R}) \le z$. -/
theorem mem_smoothIcc_iff_maxPrimeFac_le {Y X z : ℝ} (hz : 1 ≤ z) {d : ℕ} :
    d ∈ smoothIcc Y X z ↔
      1 ≤ d ∧ Y ≤ (d : ℝ) ∧ (d : ℝ) ≤ X ∧ (d.maxPrimeFac : ℝ) ≤ z := by
  rw [mem_smoothIcc, mem_smoothUpToReal_iff_maxPrimeFac_le hz]
  tauto

/-- The finite set $\mathcal{S}([Y, X), z)$ of $z$-smooth positive integers in the half-open real
interval $[Y, X)$. -/
noncomputable def smoothIco (Y X z : ℝ) : Finset ℕ :=
  (smoothUpToReal X z).filter (fun d ↦ Y ≤ (d : ℝ) ∧ (d : ℝ) < X)

/-- Explicit definition of `Nat.smoothIco`. -/
theorem smoothIco_def (Y X z : ℝ) :
    smoothIco Y X z = (smoothUpToReal X z).filter (fun d : ℕ ↦ Y ≤ (d : ℝ) ∧ (d : ℝ) < X) :=
  rfl

/-- A natural number `d` belongs to `Nat.smoothIco Y X z` if and only if
`d ∈ Nat.smoothUpToReal X z` and `Y ≤ (d : ℝ) < X`. -/
@[simp, grind =]
theorem mem_smoothIco {Y X z : ℝ} {d : ℕ} :
    d ∈ smoothIco Y X z ↔ d ∈ smoothUpToReal X z ∧ Y ≤ (d : ℝ) ∧ (d : ℝ) < X := by
  simp [smoothIco]

/-- A natural number $d$ belongs to `Nat.smoothIco Y X z` if and only if $1 \le d$,
$Y \le (d : \mathbb{R}) < X$, and every prime divisor $p \mid d$ satisfies
$(p : \mathbb{R}) \le z$. -/
theorem mem_smoothIco_iff_prime_dvd {Y X z : ℝ} {d : ℕ} :
    d ∈ smoothIco Y X z ↔
      1 ≤ d ∧ Y ≤ (d : ℝ) ∧ (d : ℝ) < X ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ z := by
  rw [mem_smoothIco, mem_smoothUpToReal_iff_prime_dvd]
  exact ⟨fun ⟨⟨hd1, _, hp⟩, hY, hX⟩ ↦ ⟨hd1, hY, hX, hp⟩,
    fun ⟨hd1, hY, hX, hp⟩ ↦ ⟨⟨hd1, hX.le, hp⟩, hY, hX⟩⟩

/-- For $z \ge 1$, a natural number $d$ belongs to `Nat.smoothIco Y X z` if and only if
$1 \le d$, $Y \le (d : \mathbb{R}) < X$, and $(d.\mathrm{maxPrimeFac} : \mathbb{R}) \le z$. -/
theorem mem_smoothIco_iff_maxPrimeFac_le {Y X z : ℝ} (hz : 1 ≤ z) {d : ℕ} :
    d ∈ smoothIco Y X z ↔
      1 ≤ d ∧ Y ≤ (d : ℝ) ∧ (d : ℝ) < X ∧ (d.maxPrimeFac : ℝ) ≤ z := by
  rw [mem_smoothIco, mem_smoothUpToReal_iff_maxPrimeFac_le hz]
  exact ⟨fun ⟨⟨hd1, _, hp⟩, hY, hX⟩ ↦ ⟨hd1, hY, hX, hp⟩,
    fun ⟨hd1, hY, hX, hp⟩ ↦ ⟨⟨hd1, hX.le, hp⟩, hY, hX⟩⟩

/-- Every $z$-smooth integer in $[Y, X)$ belongs to `Nat.smoothIcc Y X z`. -/
theorem smoothIco_subset_smoothIcc (Y X z : ℝ) :
    smoothIco Y X z ⊆ smoothIcc Y X z := fun _ hd ↦
  mem_smoothIcc.mpr ⟨(mem_smoothIco.mp hd).1, (mem_smoothIco.mp hd).2.1⟩

/-- Every $z$-smooth integer in $[Y, X]$ belongs to `Nat.smoothUpToReal X z`. -/
theorem smoothIcc_subset_smoothUpToReal (Y X z : ℝ) :
    smoothIcc Y X z ⊆ smoothUpToReal X z :=
  Finset.filter_subset _ _

/-- Positive non-vacuity witness: $6 = 2 \cdot 3$ belongs to `Nat.smoothIco 2 10 3`. -/
theorem mem_smoothIco_two_ten_three_six : 6 ∈ smoothIco 2 10 3 := by
  rw [mem_smoothIco_iff_prime_dvd]
  refine ⟨by decide, by norm_num, by norm_num, fun p hp hpd ↦ ?_⟩
  have hp6 : p ≤ 6 := Nat.le_of_dvd (by decide) hpd
  interval_cases p
  all_goals first | contradiction | norm_num

/-- Negative separation witness: $7$ does not belong to `Nat.smoothUpToReal 10 3` because $7$ is a
prime divisor exceeding $3$. -/
theorem not_mem_smoothUpToReal_ten_three_seven : 7 ∉ smoothUpToReal 10 3 := by
  rw [mem_smoothUpToReal_iff_prime_dvd]
  rintro ⟨_, _, h⟩
  have h7 : (7 : ℝ) ≤ 3 := h 7 (by decide) dvd_rfl
  norm_num at h7

end SmoothRealIntervals

/-! ### General Rankin Euler-Product Upper Bounds -/

section RankinEulerProductBounds

/-- Rankin Euler-product upper bound on the negative $\sigma$-moment of $z$-smooth integers up to
$X$: for any $z \ge 0$ and $\sigma > 0$,
$\sum_{d \in \mathcal{S}(X, z)} d^{-\sigma}
  \le \prod_{p \le \lfloor z \rfloor_+} (1 - p^{-\sigma})^{-1}$. -/
theorem sum_smoothUpToReal_rpow_neg_le_prod {X z σ : ℝ} (hz : 0 ≤ z) (hσ : 0 < σ) :
    ∑ d ∈ smoothUpToReal X z, (d : ℝ) ^ (-σ) ≤
      ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  rw [smoothUpToReal_eq_factoredNumbersIcc hz]
  exact (Nat.sum_factoredNumbersIcc_rpow_neg_le_prod (Nat.primesLE ⌊z⌋₊)
    (fun _ hp ↦ Nat.prime_of_mem_primesLE hp) ⌊X⌋₊ σ).trans
    (Nat.prod_sum_range_rpow_neg_le_prod_inv_one_sub (Nat.primesLE ⌊z⌋₊)
      (fun _ hp ↦ Nat.prime_of_mem_primesLE hp) ⌊X⌋₊ hσ)

/-- Inclusion bound between reciprocal sums over $z$-smooth integers in $[Y, X)$ and $[Y, X]$:
for all $Y, X, z \in \mathbb{R}$,
$\sum_{d \in \mathcal{S}([Y, X), z)} \frac{1}{d}
  \le \sum_{d \in \mathcal{S}([Y, X], z)} \frac{1}{d}$. -/
theorem sum_smoothIco_inv_le_sum_smoothIcc_inv (Y X z : ℝ) :
    ∑ d ∈ smoothIco Y X z, (d : ℝ)⁻¹ ≤ ∑ d ∈ smoothIcc Y X z, (d : ℝ)⁻¹ :=
  Finset.sum_le_sum_of_subset_of_nonneg (smoothIco_subset_smoothIcc Y X z) fun _ _ _ ↦ by
    positivity

/-- Rankin upper bound on the reciprocal sum of $z$-smooth integers in $[Y, X]$ for
$0 < \sigma \le 1$: for any $Y > 0$, $X \in \mathbb{R}$, $z \ge 0$, and $0 < \sigma \le 1$,
$\sum_{d \in \mathcal{S}([Y, X], z)} \frac{1}{d}
  \le Y^{\sigma - 1} \prod_{p \le \lfloor z \rfloor_+} (1 - p^{-\sigma})^{-1}$. -/
theorem sum_smoothIcc_inv_le {Y X z σ : ℝ} (hY : 0 < Y) (hz : 0 ≤ z) (hσ0 : 0 < σ)
    (hσ1 : σ ≤ 1) :
    ∑ d ∈ smoothIcc Y X z, (d : ℝ)⁻¹ ≤
      Y ^ (σ - 1) * ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  calc
    ∑ d ∈ smoothIcc Y X z, (d : ℝ)⁻¹
      ≤ ∑ d ∈ smoothIcc Y X z, Y ^ (σ - 1) * (d : ℝ) ^ (-σ) := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        rcases mem_smoothIcc.mp hd with ⟨hd_up, hdY⟩
        have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (mem_smoothUpToReal.mp hd_up).1.1
        have hexp : (d : ℝ)⁻¹ = (d : ℝ) ^ (σ - 1) * (d : ℝ) ^ (-σ) := by
          have hsub : σ - 1 + -σ = -1 := by ring
          rw [← Real.rpow_add hd_pos, hsub, Real.rpow_neg_one]
        rw [hexp]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hY hdY (by linarith)) (by positivity)
    _ = Y ^ (σ - 1) * ∑ d ∈ smoothIcc Y X z, (d : ℝ) ^ (-σ) := (Finset.mul_sum _ _ _).symm
    _ ≤ Y ^ (σ - 1) * ∑ d ∈ smoothUpToReal X z, (d : ℝ) ^ (-σ) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (smoothIcc_subset_smoothUpToReal Y X z)
            fun _ _ _ ↦ by positivity) (by positivity)
    _ ≤ Y ^ (σ - 1) * ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - (p : ℝ) ^ (-σ))⁻¹ :=
        mul_le_mul_of_nonneg_left (sum_smoothUpToReal_rpow_neg_le_prod hz hσ0) (by positivity)

/-- Rankin upper bound on the reciprocal sum of $z$-smooth integers in $[Y, X)$ for
$0 < \sigma \le 1$: for any $Y > 0$, $X \in \mathbb{R}$, $z \ge 0$, and $0 < \sigma \le 1$,
$\sum_{d \in \mathcal{S}([Y, X), z)} \frac{1}{d}
  \le Y^{\sigma - 1} \prod_{p \le \lfloor z \rfloor_+} (1 - p^{-\sigma})^{-1}$. -/
theorem sum_smoothIco_inv_le {Y X z σ : ℝ} (hY : 0 < Y) (hz : 0 ≤ z) (hσ0 : 0 < σ)
    (hσ1 : σ ≤ 1) :
    ∑ d ∈ smoothIco Y X z, (d : ℝ)⁻¹ ≤
      Y ^ (σ - 1) * ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - (p : ℝ) ^ (-σ))⁻¹ :=
  (sum_smoothIco_inv_le_sum_smoothIcc_inv Y X z).trans (sum_smoothIcc_inv_le hY hz hσ0 hσ1)

/-- Unconditional Rankin reciprocal-sum bound over $[Y, X]$ valid for arbitrary $\sigma > 0$ and
$0 < Y \le X$:
$\sum_{d \in \mathcal{S}([Y, X], z)} \frac{1}{d}
  \le \max(Y^{\sigma - 1}, X^{\sigma - 1})
    \prod_{p \le \lfloor z \rfloor_+} (1 - p^{-\sigma})^{-1}$. -/
theorem sum_smoothIcc_inv_le_max {Y X z σ : ℝ} (hY : 0 < Y) (hYX : Y ≤ X) (hz : 0 ≤ z)
    (hσ : 0 < σ) :
    ∑ d ∈ smoothIcc Y X z, (d : ℝ)⁻¹ ≤
      max (Y ^ (σ - 1)) (X ^ (σ - 1)) * ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  have hprod_nn : 0 ≤ ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - (p : ℝ) ^ (-σ))⁻¹ :=
    Finset.prod_nonneg fun p hp ↦ by
      have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
      have hlt : (p : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
      exact inv_nonneg.mpr (by linarith)
  by_cases hσ1 : σ ≤ 1
  · exact (sum_smoothIcc_inv_le hY hz hσ hσ1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hprod_nn)
  · push Not at hσ1
    calc
      ∑ d ∈ smoothIcc Y X z, (d : ℝ)⁻¹
        ≤ ∑ d ∈ smoothIcc Y X z, X ^ (σ - 1) * (d : ℝ) ^ (-σ) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have hd_mem := mem_smoothIcc_iff_prime_dvd.mp hd
          have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_mem.1
          have hexp : (d : ℝ)⁻¹ = (d : ℝ) ^ (σ - 1) * (d : ℝ) ^ (-σ) := by
            have hsub : σ - 1 + -σ = -1 := by ring
            rw [← Real.rpow_add hd_pos, hsub, Real.rpow_neg_one]
          rw [hexp]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hd_pos.le hd_mem.2.2.1 (by linarith)) (by positivity)
      _ = X ^ (σ - 1) * ∑ d ∈ smoothIcc Y X z, (d : ℝ) ^ (-σ) := (Finset.mul_sum _ _ _).symm
      _ ≤ X ^ (σ - 1) * ∑ d ∈ smoothUpToReal X z, (d : ℝ) ^ (-σ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (smoothIcc_subset_smoothUpToReal Y X z)
              fun _ _ _ ↦ by positivity) (Real.rpow_nonneg (hY.le.trans hYX) _)
      _ ≤ X ^ (σ - 1) * ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - (p : ℝ) ^ (-σ))⁻¹ :=
          mul_le_mul_of_nonneg_left (sum_smoothUpToReal_rpow_neg_le_prod hz hσ)
            (Real.rpow_nonneg (hY.le.trans hYX) _)
      _ ≤ max (Y ^ (σ - 1)) (X ^ (σ - 1)) * ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - (p : ℝ) ^ (-σ))⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hprod_nn

/-- Rankin upper bound on the count $|\mathcal{S}(X, z)|$ of $z$-smooth positive integers up to
$X$: for any $X \ge 0$, $z \ge 0$, and $\sigma > 0$,
$|\mathcal{S}(X, z)| \le X^\sigma \prod_{p \le \lfloor z \rfloor_+} (1 - p^{-\sigma})^{-1}$. -/
theorem card_smoothUpToReal_le {X z σ : ℝ} (hX : 0 ≤ X) (hz : 0 ≤ z) (hσ : 0 < σ) :
    ((smoothUpToReal X z).card : ℝ) ≤
      X ^ σ * ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  calc
    ((smoothUpToReal X z).card : ℝ) = ∑ _d ∈ smoothUpToReal X z, (1 : ℝ) := by simp
    _ ≤ ∑ d ∈ smoothUpToReal X z, X ^ σ * (d : ℝ) ^ (-σ) := by
      refine Finset.sum_le_sum fun d hd ↦ ?_
      have hd_mem := mem_smoothUpToReal_iff_prime_dvd.mp hd
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_mem.1
      have h1 : (1 : ℝ) = (d : ℝ) ^ σ * (d : ℝ) ^ (-σ) := by
        rw [← Real.rpow_add hd_pos, add_neg_cancel, Real.rpow_zero]
      rw [h1]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd_pos.le hd_mem.2.1 hσ.le)
        (by positivity)
    _ = X ^ σ * ∑ d ∈ smoothUpToReal X z, (d : ℝ) ^ (-σ) := (Finset.mul_sum _ _ _).symm
    _ ≤ X ^ σ * ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - (p : ℝ) ^ (-σ))⁻¹ :=
      mul_le_mul_of_nonneg_left (sum_smoothUpToReal_rpow_neg_le_prod hz hσ) (Real.rpow_nonneg hX σ)

end RankinEulerProductBounds

/-! ### Quantitative Saddle-Point Rankin Bounds -/

section SaddlePointRankinBounds

/-- The saddle-point Rankin exponent $\sigma(z, u) := 1 - \frac{\log(u + 2)}{\log z}$.

For $z > 1$ and $u > -2$, both logarithms are evaluated in their positive classical domain
($\log z > 0$ and $u + 2 > 0$); all quantitative saddle-point theorems below guard this domain
explicitly via $z \ge 3$ and $u \ge 0$. -/
noncomputable def rankinExponent (z u : ℝ) : ℝ :=
  1 - Real.log (u + 2) / Real.log z

/-- Explicit closed-form evaluation of `Nat.rankinExponent`. -/
@[simp, grind =]
theorem rankinExponent_apply (z u : ℝ) :
    rankinExponent z u = 1 - Real.log (u + 2) / Real.log z :=
  rfl

/-- For $z \ge 3$ and $u \ge 0$ satisfying $u + 2 \le z^{1/4}$, the saddle-point Rankin exponent
satisfies $\frac{3}{4} \le \sigma(z, u)$. -/
theorem three_fourths_le_rankinExponent {z u : ℝ} (hz : 3 ≤ z) (hu : 0 ≤ u)
    (huz : u + 2 ≤ z ^ (1 / 4 : ℝ)) :
    3 / 4 ≤ rankinExponent z u := by
  have hz_pos : 0 < z := by linarith
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
  have hL_le : Real.log (u + 2) ≤ (1 / 4 : ℝ) * Real.log z := by
    calc
      Real.log (u + 2) ≤ Real.log (z ^ (1 / 4 : ℝ)) := Real.log_le_log (by linarith) huz
      _ = (1 / 4 : ℝ) * Real.log z := Real.log_rpow hz_pos (1 / 4 : ℝ)
  have hdiv : Real.log (u + 2) / Real.log z ≤ 1 / 4 := (div_le_iff₀ hlogz_pos).mpr hL_le
  rw [rankinExponent_apply]
  linarith

/-- For $z \ge 3$ and $u \ge 0$, the saddle-point Rankin exponent satisfies $\sigma(z, u) < 1$. -/
theorem rankinExponent_lt_one {z u : ℝ} (hz : 3 ≤ z) (hu : 0 ≤ u) :
    rankinExponent z u < 1 := by
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
  have hL_pos : 0 < Real.log (u + 2) := Real.log_pos (by linarith)
  have hdiv_pos : 0 < Real.log (u + 2) / Real.log z := _root_.div_pos hL_pos hlogz_pos
  rw [rankinExponent_apply]
  linarith

/-- For any real $z \in \mathbb{R}$ and exponent $\sigma \ge 3 / 4$, the prime Euler product
$\prod_{p \le \lfloor z \rfloor_+} (1 - p^{-\sigma})^{-1}$ is bounded by
$\exp\bigl(\sum_{p \le \lfloor z \rfloor_+} p^{-\sigma} + 6\bigr)$. -/
theorem prod_primesLE_inv_one_sub_rpow_neg_le_exp (z : ℝ) {σ : ℝ} (hσ_ge : 3 / 4 ≤ σ) :
    ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤
      Real.exp ((∑ p ∈ Nat.primesLE ⌊z⌋₊, (p : ℝ) ^ (-σ)) + 6) := by
  have h2_rpow : (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 2 / 3 := by
    have h4 : (3 / 2 : ℝ) ^ (4 : ℕ) ≤ ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul two_pos.le]
      norm_num
    have h32 : (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 / 4 : ℝ) :=
      le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) h4
    rw [Real.rpow_neg two_pos.le]
    simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 2) h32
  have hp_rpow_le : ∀ p ∈ Nat.primesLE ⌊z⌋₊, (p : ℝ) ^ (-σ) ≤ 2 / 3 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    calc
      (p : ℝ) ^ (-σ) ≤ (p : ℝ) ^ (-(3 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos two_pos hp2 (by norm_num)
      _ ≤ 2 / 3 := h2_rpow
  have hprod_le_exp : ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤
      Real.exp ((∑ p ∈ Nat.primesLE ⌊z⌋₊, (p : ℝ) ^ (-σ)) +
        3 * ∑ p ∈ Nat.primesLE ⌊z⌋₊, ((p : ℝ) ^ (-σ)) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · have hx := hp_rpow_le p hp
      exact inv_nonneg.mpr (by linarith)
    · set x := (p : ℝ) ^ (-σ)
      have hx_le : x ≤ 2 / 3 := hp_rpow_le p hp
      have h1x_pos : 0 < 1 - x := by linarith
      have halg : (1 - x)⁻¹ ≤ 1 + (x + 3 * x ^ 2) := by
        rw [inv_eq_one_div, div_le_iff₀ h1x_pos]
        nlinarith [sq_nonneg x]
      exact halg.trans (by linarith [Real.add_one_le_exp (x + 3 * x ^ 2)])
  have hquad_le : ∑ p ∈ Nat.primesLE ⌊z⌋₊, ((p : ℝ) ^ (-σ)) ^ 2 ≤ 2 := by
    calc
      ∑ p ∈ Nat.primesLE ⌊z⌋₊, ((p : ℝ) ^ (-σ)) ^ 2
        ≤ ∑ p ∈ Nat.primesLE ⌊z⌋₊, 1 / ((p : ℝ) * Real.sqrt p) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
          have hp_pos : (0 : ℝ) < p := by linarith
          have hsq : ((p : ℝ) ^ (-σ)) ^ 2 = (p : ℝ) ^ (-(2 * σ)) := by
            rw [← Real.rpow_natCast ((p : ℝ) ^ (-σ)) 2, ← Real.rpow_mul hp_pos.le]
            ring_nf
          have h32 : (p : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / ((p : ℝ) * Real.sqrt p) := by
            rw [Real.rpow_neg hp_pos.le, one_div, Real.sqrt_eq_rpow]
            congr 1
            calc
              (p : ℝ) ^ (3 / 2 : ℝ) = (p : ℝ) ^ ((1 : ℝ) + 1 / 2) := by norm_num
              _ = (p : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) := by
                rw [Real.rpow_add hp_pos, Real.rpow_one]
          rw [hsq, ← h32]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ ∑ m ∈ Finset.Icc 2 ⌊z⌋₊, 1 / ((m : ℝ) * Real.sqrt m) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun p hp ↦ Finset.mem_Icc.mpr
              ⟨(Nat.prime_of_mem_primesLE hp).two_le, Nat.le_of_mem_primesLE hp⟩)
            fun _ _ _ ↦ by positivity
      _ ≤ 2 := Real.sum_Icc_two_inv_mul_sqrt_le ⌊z⌋₊
  exact hprod_le_exp.trans (Real.exp_le_exp.mpr (by linarith))

/-- Quantitative upper bound on the Rankin Euler product at $\sigma = \sigma(z, u)$: for every
$z \ge 3$ and $u \ge 0$ with $u + 2 \le z^{1/4}$,
$\prod_{p \le \lfloor z \rfloor_+} \bigl(1 - p^{-\sigma(z, u)}\bigr)^{-1}
  \le e^{30} (\log z)^3 e^{3 u}$. -/
theorem prod_primesLE_inv_one_sub_rpow_neg_rankinExponent_le {z u : ℝ} (hz : 3 ≤ z)
    (hu : 0 ≤ u) (huz : u + 2 ≤ z ^ (1 / 4 : ℝ)) :
    ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - (p : ℝ) ^ (-rankinExponent z u))⁻¹ ≤
      Real.exp 30 * (Real.log z) ^ 3 * Real.exp (3 * u) := by
  have hz_pos : 0 < z := by linarith
  have hexp1_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hlogz_gt1 : 1 < Real.log z := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) (hexp1_lt3.trans_le hz)
  have hlogz_pos : 0 < Real.log z := zero_lt_one.trans hlogz_gt1
  set L := Real.log (u + 2)
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  set σ := rankinExponent z u with hσ_def
  have hσ_ge : 3 / 4 ≤ σ := three_fourths_le_rankinExponent hz hu huz
  have hsmall_le : ∑ p ∈ (Nat.primesLE ⌊z⌋₊).filter (fun p : ℕ ↦ (p : ℝ) ≤ z ^ (1 / L)),
      (p : ℝ) ^ (-σ) ≤ 3 * Real.log (Real.log z) + 18 := by
    calc
      ∑ p ∈ (Nat.primesLE ⌊z⌋₊).filter (fun p : ℕ ↦ (p : ℝ) ≤ z ^ (1 / L)), (p : ℝ) ^ (-σ)
        ≤ ∑ p ∈ (Nat.primesLE ⌊z⌋₊).filter (fun p : ℕ ↦ (p : ℝ) ≤ z ^ (1 / L)),
            3 * ((p : ℝ)⁻¹) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          rcases Finset.mem_filter.mp hp with ⟨hp_mem, hp_le⟩
          have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hp_mem).pos
          have hlogp_le : Real.log (p : ℝ) ≤ Real.log z / L := by
            calc
              Real.log (p : ℝ) ≤ Real.log (z ^ (1 / L)) := Real.log_le_log hp_pos hp_le
              _ = Real.log z / L := by rw [Real.log_rpow hz_pos, one_div_mul_eq_div]
          have h1σ : 1 - σ = L / Real.log z := by dsimp [σ, rankinExponent]; ring
          have hexp_p : (p : ℝ) ^ (1 - σ) ≤ 3 := by
            rw [Real.rpow_def_of_pos hp_pos, h1σ]
            have hmul_le : Real.log (p : ℝ) * (L / Real.log z) ≤ 1 := by
              have :=
                mul_le_mul_of_nonneg_right hlogp_le (_root_.div_nonneg hL_pos.le hlogz_pos.le)
              rwa [div_mul_div_cancel₀ hL_pos.ne', div_self hlogz_pos.ne'] at this
            exact (Real.exp_le_exp.mpr hmul_le).trans hexp1_lt3.le
          have hsplit_p : (p : ℝ) ^ (-σ) = (p : ℝ) ^ (1 - σ) * (p : ℝ)⁻¹ := by
            rw [← Real.rpow_neg_one (p : ℝ), ← Real.rpow_add hp_pos]
            congr 1; ring
          rw [hsplit_p]
          exact mul_le_mul_of_nonneg_right hexp_p (by positivity)
      _ ≤ ∑ p ∈ Nat.primesLE ⌊z⌋₊, 3 * ((p : ℝ)⁻¹) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ by positivity
      _ = 3 * ∑ p ∈ Nat.primesLE ⌊z⌋₊, ((p : ℝ)⁻¹) := (Finset.mul_sum _ _ _).symm
      _ ≤ 3 * (Real.log (Real.log z) + 6) :=
          mul_le_mul_of_nonneg_left (Nat.sum_primesLE_floor_inv_le (by linarith)) (by norm_num)
      _ = 3 * Real.log (Real.log z) + 18 := by ring
  have hlarge_le : ∑ p ∈ (Nat.primesLE ⌊z⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ z ^ (1 / L)),
      (p : ℝ) ^ (-σ) ≤ 3 * u + 6 := by
    calc
      ∑ p ∈ (Nat.primesLE ⌊z⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ z ^ (1 / L)), (p : ℝ) ^ (-σ)
        ≤ ∑ p ∈ (Nat.primesLE ⌊z⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ z ^ (1 / L)),
            ((u + 2) / Real.log z) * (Real.log (p : ℝ) / (p : ℝ)) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          rcases Finset.mem_filter.mp hp with ⟨hp_mem, hp_gt⟩
          push Not at hp_gt
          have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hp_mem).pos
          have hp_le_z : (p : ℝ) ≤ z :=
            (Nat.le_floor_iff hz_pos.le).mp (Nat.le_of_mem_primesLE hp_mem)
          have hlogp_gt : Real.log z / L < Real.log (p : ℝ) := by
            have := Real.log_lt_log (Real.rpow_pos_of_pos hz_pos _) hp_gt
            rwa [Real.log_rpow hz_pos, one_div_mul_eq_div] at this
          have hlogp_le : Real.log (p : ℝ) ≤ Real.log z := Real.log_le_log hp_pos hp_le_z
          have hlogp_pos : 0 < Real.log (p : ℝ) :=
            Real.log_pos (by exact_mod_cast (Nat.prime_of_mem_primesLE hp_mem).one_lt)
          set w := (L / Real.log z) * Real.log (p : ℝ)
          have hw_gt1 : 1 < w := by
            have h1 : (L / Real.log z) * (Real.log z / L) = 1 := by
              field_simp [hL_pos.ne', hlogz_pos.ne']
            exact h1 ▸ mul_lt_mul_of_pos_left hlogp_gt (_root_.div_pos hL_pos hlogz_pos)
          have hw_pos : 0 < w := zero_lt_one.trans hw_gt1
          have hw_le_L : w ≤ L := by
            have := mul_le_mul_of_nonneg_left hlogp_le (_root_.div_nonneg hL_pos.le hlogz_pos.le)
            rwa [div_mul_cancel₀ _ hlogz_pos.ne'] at this
          have hexp_ratio : Real.exp w / w ≤ Real.exp L / L := by
            rw [div_le_div_iff₀ hw_pos hL_pos]
            have h1 : 1 + (L - w) ≤ Real.exp (L - w) := by
              linarith [Real.add_one_le_exp (L - w)]
            have h2 : L ≤ w * (1 + (L - w)) := by nlinarith
            have h3 : Real.exp w * L ≤ Real.exp w * (w * Real.exp (L - w)) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos w).le
              exact h2.trans (mul_le_mul_of_nonneg_left h1 hw_pos.le)
            have hexp_add : Real.exp w * (w * Real.exp (L - w)) = Real.exp L * w := by
              rw [mul_left_comm (Real.exp w), ← Real.exp_add, add_sub_cancel, mul_comm]
            linarith
          have hexpL : Real.exp L = u + 2 := Real.exp_log (by linarith)
          have h1σ : 1 - σ = L / Real.log z := by dsimp [σ, rankinExponent]; ring
          have hp_eq : (p : ℝ) ^ (-σ) =
              (Real.exp w / w) * ((L / Real.log z) * (Real.log (p : ℝ) / (p : ℝ))) := by
            have hrpow : (p : ℝ) ^ (1 - σ) = Real.exp w := by
              rw [Real.rpow_def_of_pos hp_pos, h1σ, mul_comm]
            have hsplit : (p : ℝ) ^ (-σ) = (p : ℝ) ^ (1 - σ) / (p : ℝ) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg_one (p : ℝ), ← Real.rpow_add hp_pos]
              congr 1; ring
            rw [hsplit, hrpow]
            dsimp [w]
            field_simp [hw_pos.ne', hL_pos.ne', hlogz_pos.ne', hlogp_pos.ne', hp_pos.ne']
          rw [hp_eq]
          refine (mul_le_mul_of_nonneg_right hexp_ratio (by positivity)).trans_eq ?_
          rw [hexpL]
          field_simp [hL_pos.ne', hlogz_pos.ne', hp_pos.ne']
      _ ≤ ∑ p ∈ Nat.primesLE ⌊z⌋₊,
            ((u + 2) / Real.log z) * (Real.log (p : ℝ) / (p : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ by positivity
      _ = ((u + 2) / Real.log z) * ∑ p ∈ Nat.primesLE ⌊z⌋₊, Real.log (p : ℝ) / (p : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((u + 2) / Real.log z) * (3 * Real.log z) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hfz1 : 1 ≤ ⌊z⌋₊ := (Nat.one_le_floor_iff z).mpr (by linarith)
          have hlog_fz : Real.log (⌊z⌋₊ : ℝ) ≤ Real.log z :=
            Real.log_le_log (by positivity) (Nat.floor_le hz_pos.le)
          linarith [Nat.sum_primesLE_log_div_le hfz1]
      _ = 3 * u + 6 := by field_simp [hlogz_pos.ne']; ring
  have hsum_split := (Finset.sum_filter_add_sum_filter_not (Nat.primesLE ⌊z⌋₊)
    (fun p : ℕ ↦ (p : ℝ) ≤ z ^ (1 / L)) (fun p : ℕ ↦ (p : ℝ) ^ (-σ))).symm
  have hexp_bound : (∑ p ∈ Nat.primesLE ⌊z⌋₊, (p : ℝ) ^ (-σ)) + 6 ≤
      30 + 3 * Real.log (Real.log z) + 3 * u := by
    linarith
  have hlog3 : Real.exp (3 * Real.log (Real.log z)) = (Real.log z) ^ 3 := by
    have h3 : (3 : ℝ) * Real.log (Real.log z) = (3 : ℕ) * Real.log (Real.log z) := by norm_num
    rw [h3, Real.exp_natCast_mul, Real.exp_log hlogz_pos]
  calc
    ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - (p : ℝ) ^ (-σ))⁻¹
      ≤ Real.exp ((∑ p ∈ Nat.primesLE ⌊z⌋₊, (p : ℝ) ^ (-σ)) + 6) :=
        prod_primesLE_inv_one_sub_rpow_neg_le_exp z hσ_ge
    _ ≤ Real.exp (30 + 3 * Real.log (Real.log z) + 3 * u) := Real.exp_le_exp.mpr hexp_bound
    _ = Real.exp 30 * (Real.log z) ^ 3 * Real.exp (3 * u) := by
      rw [Real.exp_add, Real.exp_add, hlog3]

/-- Quantitative Rankin upper bound on $|\mathcal{S}(z^u, z)|$: for every $z \ge 3$ and $u \ge 0$
with $u + 2 \le z^{1/4}$,
$|\mathcal{S}(z^u, z)|
  \le e^{30}\, z^u (\log z)^3 \exp\bigl(-u \log(u + 2) + 3 u\bigr)$. -/
theorem card_smoothUpToReal_rpow_le {z u : ℝ} (hz : 3 ≤ z) (hu : 0 ≤ u)
    (huz : u + 2 ≤ z ^ (1 / 4 : ℝ)) :
    ((smoothUpToReal (z ^ u) z).card : ℝ) ≤
      Real.exp 30 * z ^ u * (Real.log z) ^ 3 * Real.exp (-u * Real.log (u + 2) + 3 * u) := by
  have hz_pos : 0 < z := by linarith
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
  set σ := rankinExponent z u with hσ_def
  have hσ_pos : 0 < σ := by linarith [three_fourths_le_rankinExponent hz hu huz]
  have hrpow_eq : (z ^ u) ^ σ = z ^ u * Real.exp (-u * Real.log (u + 2)) := by
    rw [← Real.rpow_mul hz_pos.le]
    have hsplit : u * σ = u + u * (σ - 1) := by ring
    rw [hsplit, Real.rpow_add hz_pos]
    congr 1
    rw [Real.rpow_def_of_pos hz_pos]
    congr 1
    rw [hσ_def, rankinExponent_apply]
    field_simp [hlogz_pos.ne']
    ring
  calc
    ((smoothUpToReal (z ^ u) z).card : ℝ)
      ≤ (z ^ u) ^ σ * ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - (p : ℝ) ^ (-σ))⁻¹ :=
        card_smoothUpToReal_le (Real.rpow_nonneg hz_pos.le u) hz_pos.le hσ_pos
    _ ≤ (z ^ u) ^ σ * (Real.exp 30 * (Real.log z) ^ 3 * Real.exp (3 * u)) :=
        mul_le_mul_of_nonneg_left
          (prod_primesLE_inv_one_sub_rpow_neg_rankinExponent_le hz hu huz) (by positivity)
    _ = Real.exp 30 * z ^ u * (Real.log z) ^ 3 * Real.exp (-u * Real.log (u + 2) + 3 * u) := by
        rw [hrpow_eq, Real.exp_add]
        ring

/-- Existential form of the quantitative Rankin bound on $|\mathcal{S}(z^u, z)|$: there exist
absolute constants $C_0, C_1 > 0$ such that for all $z \ge 3$ and $u \ge 0$ with
$u + 2 \le z^{1/4}$,
$|\mathcal{S}(z^u, z)| \le C_0\, z^u (\log z)^3 \exp\bigl(-u \log(u + 2) + C_1 u\bigr)$. -/
theorem exists_card_smoothUpToReal_rpow_le :
    ∃ C₀ > 0, ∃ C₁ > 0, ∀ z u : ℝ, 3 ≤ z → 0 ≤ u → u + 2 ≤ z ^ (1 / 4 : ℝ) →
      ((smoothUpToReal (z ^ u) z).card : ℝ) ≤
        C₀ * z ^ u * (Real.log z) ^ 3 * Real.exp (-u * Real.log (u + 2) + C₁ * u) :=
  ⟨Real.exp 30, Real.exp_pos 30, 3, by norm_num, fun _ _ hz hu huz ↦
    card_smoothUpToReal_rpow_le hz hu huz⟩

/-- Quantitative Rankin upper bound on the reciprocal sum of $z$-smooth integers in $[z^u, X]$:
for every $z \ge 3$, $u \ge 0$ with $u + 2 \le z^{1/4}$, and $X \in \mathbb{R}$,
$\sum_{d \in \mathcal{S}([z^u, X], z)} \frac{1}{d}
  \le e^{30} (\log z)^3 \exp\bigl(-u \log(u + 2) + 3 u\bigr)$. -/
theorem sum_smoothIcc_rpow_inv_le {z u X : ℝ} (hz : 3 ≤ z) (hu : 0 ≤ u)
    (huz : u + 2 ≤ z ^ (1 / 4 : ℝ)) :
    ∑ d ∈ smoothIcc (z ^ u) X z, (d : ℝ)⁻¹ ≤
      Real.exp 30 * (Real.log z) ^ 3 * Real.exp (-u * Real.log (u + 2) + 3 * u) := by
  have hz_pos : 0 < z := by linarith
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
  set σ := rankinExponent z u with hσ_def
  have hσ_pos : 0 < σ := by linarith [three_fourths_le_rankinExponent hz hu huz]
  have hσ_le1 : σ ≤ 1 := (rankinExponent_lt_one hz hu).le
  have hrpow_eq : (z ^ u) ^ (σ - 1) = Real.exp (-u * Real.log (u + 2)) := by
    rw [← Real.rpow_mul hz_pos.le, Real.rpow_def_of_pos hz_pos]
    congr 1
    rw [hσ_def, rankinExponent_apply]
    field_simp [hlogz_pos.ne']
    ring
  calc
    ∑ d ∈ smoothIcc (z ^ u) X z, (d : ℝ)⁻¹
      ≤ (z ^ u) ^ (σ - 1) * ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - (p : ℝ) ^ (-σ))⁻¹ :=
        sum_smoothIcc_inv_le (Real.rpow_pos_of_pos hz_pos u) hz_pos.le hσ_pos hσ_le1
    _ ≤ (z ^ u) ^ (σ - 1) * (Real.exp 30 * (Real.log z) ^ 3 * Real.exp (3 * u)) :=
        mul_le_mul_of_nonneg_left
          (prod_primesLE_inv_one_sub_rpow_neg_rankinExponent_le hz hu huz) (by positivity)
    _ = Real.exp 30 * (Real.log z) ^ 3 * Real.exp (-u * Real.log (u + 2) + 3 * u) := by
        rw [hrpow_eq, Real.exp_add]
        ring

/-- Existential form of the quantitative Rankin bound on the reciprocal sum of $z$-smooth
integers in $[z^u, X]$: there exist absolute constants $C_0, C_1 > 0$ such that for all
$z \ge 3$, $u \ge 0$ with $u + 2 \le z^{1/4}$, and $X \in \mathbb{R}$,
$\sum_{d \in \mathcal{S}([z^u, X], z)} \frac{1}{d}
  \le C_0 (\log z)^3 \exp\bigl(-u \log(u + 2) + C_1 u\bigr)$. -/
theorem exists_sum_smoothIcc_rpow_inv_le :
    ∃ C₀ > 0, ∃ C₁ > 0,
      ∀ z u X : ℝ, 3 ≤ z → 0 ≤ u → u + 2 ≤ z ^ (1 / 4 : ℝ) →
        ∑ d ∈ smoothIcc (z ^ u) X z, (d : ℝ)⁻¹ ≤
          C₀ * (Real.log z) ^ 3 * Real.exp (-u * Real.log (u + 2) + C₁ * u) :=
  ⟨Real.exp 30, Real.exp_pos 30, 3, by norm_num, fun _ _ _ hz hu huz ↦
    sum_smoothIcc_rpow_inv_le hz hu huz⟩

/-- Quantitative Rankin upper bound on the $z$-adic block reciprocal sum over $[z^N, z^{N+1})$:
for every $z \ge 3$ and $N \in \mathbb{N}$ with $N + 2 \le z^{1/4}$,
$\sum_{d \in \mathcal{S}([z^N, z^{N+1}), z)} \frac{1}{d}
  \le e^{30} (\log z)^3 \exp\bigl(-N \log(N + 2) + 3 N\bigr)$. -/
theorem sum_smoothIco_pow_inv_le {z : ℝ} (hz : 3 ≤ z) (N : ℕ)
    (hNz : (N : ℝ) + 2 ≤ z ^ (1 / 4 : ℝ)) :
    ∑ d ∈ smoothIco (z ^ N) (z ^ (N + 1)) z, (d : ℝ)⁻¹ ≤
      Real.exp 30 * (Real.log z) ^ 3 *
        Real.exp (-(N : ℝ) * Real.log ((N : ℝ) + 2) + 3 * (N : ℝ)) := by
  refine (sum_smoothIco_inv_le_sum_smoothIcc_inv (z ^ N) (z ^ (N + 1)) z).trans ?_
  rw [← Real.rpow_natCast z N]
  exact sum_smoothIcc_rpow_inv_le hz (Nat.cast_nonneg N) hNz

/-- Existential form of the quantitative Rankin bound on the $z$-adic block reciprocal sum over
$[z^N, z^{N+1})$: there exist absolute constants $C_0, C_1 > 0$ such that for every $z \ge 3$ and
$N \in \mathbb{N}$ with $N + 2 \le z^{1/4}$,
$\sum_{d \in \mathcal{S}([z^N, z^{N+1}), z)} \frac{1}{d}
  \le C_0 (\log z)^3 \exp\bigl(-N \log(N + 2) + C_1 N\bigr)$. -/
theorem exists_sum_smoothIco_pow_inv_le :
    ∃ C₀ > 0, ∃ C₁ > 0, ∀ z : ℝ, 3 ≤ z → ∀ N : ℕ,
      (N : ℝ) + 2 ≤ z ^ (1 / 4 : ℝ) →
        ∑ d ∈ smoothIco (z ^ N) (z ^ (N + 1)) z, (d : ℝ)⁻¹ ≤
          C₀ * (Real.log z) ^ 3 *
            Real.exp (-(N : ℝ) * Real.log ((N : ℝ) + 2) + C₁ * (N : ℝ)) :=
  ⟨Real.exp 30, Real.exp_pos 30, 3, by norm_num, fun _ hz N hNz ↦
    sum_smoothIco_pow_inv_le hz N hNz⟩

end SaddlePointRankinBounds

end Nat
