module

public import TauCeti.NumberTheory.Padics.Division
public import TauCeti.NumberTheory.Padics.PrincipalUnits

import TauCeti.NumberTheory.Padics.PadicInt.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# Canonical Base-$p$ Digit Periodicity, Rationality Criteria, and $p$-adic Fermat Quotients

This module develops the canonical base-$p$ digit expansion and digit-shift dynamics on
$\mathbb{Z}_p$, characterizes finite, cofinite, purely periodic, and eventually periodic base-$p$
digit sequences (including the Conrad--Gouv\^ea rationality criterion and explicit rational and
lacunary irrational witnesses), and establishes the $1$-cocycle identity, Eisenstein modulo-$p$
homomorphism, Teichm\"uller kernel, and open Wieferich subgroup structure of $p$-adic Fermat
quotients on $\mathbb{Z}_p^\times$.

## Main declarations

- `PadicInt.digit`, `PadicInt.digitShift`, `PadicInt.HasPurelyPeriodicDigits`,
  `PadicInt.HasEventuallyPeriodicDigits`: canonical base-$p$ digits, exact digit shift $T_p$, and
  periodicity predicates on $\mathbb{Z}_p$.
- `PadicInt.appr_tsum_natCast_mul_pow`, `PadicInt.digit_tsum_natCast_mul_pow`, `PadicInt.ext_digit`,
  `PadicInt.eq_appr_add_pow_mul_iterate_digitShift`, `PadicInt.digit_iterate_digitShift`:
  uniqueness of canonical base-$p$ series and iterated shift identities.
- `PadicInt.exists_forall_ge_digit_eq_zero_iff`, `PadicInt.exists_forall_ge_digit_eq_sub_one_iff`,
  `PadicInt.hasPurelyPeriodicDigits_iff_exists_pow_sub_one_mul_eq_neg`,
  `PadicInt.hasPurelyPeriodicDigits_iff_exists_rat_mem_Icc_neg_one_zero`: classifications of
  eventually zero, eventually $(p - 1)$, and purely periodic digit expansions.
- `PadicInt.coe_mem_range_ratCast_iff_hasEventuallyPeriodicDigits`,
  `PadicInt.neg_inv_three_two_digit_even`, `PadicInt.neg_inv_three_two_digit_odd`,
  `PadicInt.lacunaryTriangular`, `PadicInt.coe_lacunaryTriangular_notMem_range_ratCast`:
  Conrad--Gouv\^ea rationality criterion, period-$2$ dyadic digits of $-1/3 \in \mathbb{Z}_2$, and
  irrationality of $\sum_{k=0}^{\infty} p^{k(k+1)/2} \in \mathbb{Z}_p$.
- `PadicInt.fermatQuotient`, `PadicInt.IsWieferichUnit`, `PadicInt.fermatQuotient_mul`,
  `PadicInt.fermatQuotientMod`, `PadicInt.fermatQuotientModMulHom`,
  `PadicInt.fermatQuotient_eq_zero_iff_mem_rootsOfUnity`, `PadicInt.wieferichSubgroup`,
  `PadicInt.isOpen_wieferichSubgroup`, `PadicInt.one_add_p_notMem_wieferichSubgroup`: $p$-adic
  Fermat quotients, $1$-cocycle law, Eisenstein reduction modulo $p$, Teichm\"uller kernel, and
  open Wieferich subgroup $W_p \le \mathbb{Z}_p^\times$.

## References

* U. A. Rozikov, I. A. Sattarov, A. M. Tukhtabaev, *Periodic points of a $p$-adic operator and
  their $p$-adic Gibbs measures*, arXiv:2207.04379 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology

namespace PadicInt

section DigitPeriodicity

variable {p : ℕ} [hp : Fact p.Prime]

/-- The $n$-th canonical base-$p$ digit $d_n(x) = (s_{n+1}(x) - s_n(x)) / p^n \in
\{0, \dots, p - 1\}$ of $x \in \mathbb{Z}_p$, where $s_n(x)$ is the truncation modulo $p^n$. -/
noncomputable def digit (x : ℤ_[p]) (n : ℕ) : ℕ :=
  (x.appr (n + 1) - x.appr n) / p ^ n

/-- Definitional unfolding of `PadicInt.digit`. -/
theorem digit_def (x : ℤ_[p]) (n : ℕ) :
    x.digit n = (x.appr (n + 1) - x.appr n) / p ^ n := by rfl

/-- Successive canonical truncations satisfy $s_{n+1}(x) = s_n(x) + d_n(x) p^n$. -/
theorem appr_succ_eq_add_digit_mul_pow (x : ℤ_[p]) (n : ℕ) :
    x.appr (n + 1) = x.appr n + x.digit n * p ^ n := by
  rw [digit_def, Nat.div_mul_cancel (dvd_appr_sub_appr x n (n + 1) (Nat.le_succ n)),
    Nat.add_sub_of_le (x.appr_mono (Nat.le_succ n))]

/-- The $n$-th canonical base-$p$ digit equals the quotient $s_{n+1}(x) / p^n$. -/
theorem digit_eq_appr_div (x : ℤ_[p]) (n : ℕ) :
    x.digit n = x.appr (n + 1) / p ^ n := by
  rw [appr_succ_eq_add_digit_mul_pow, Nat.add_mul_div_right _ _ (pow_pos hp.out.pos n),
    Nat.div_eq_of_lt (x.appr_lt n), zero_add]

/-- Every canonical base-$p$ digit $d_n(x)$ is strictly less than $p$. -/
theorem digit_lt (x : ℤ_[p]) (n : ℕ) : x.digit n < p := by
  refine Nat.lt_of_mul_lt_mul_right (a := p ^ n) ?_
  calc x.digit n * p ^ n ≤ x.appr n + x.digit n * p ^ n := Nat.le_add_left _ _
    _ = x.appr (n + 1) := (appr_succ_eq_add_digit_mul_pow x n).symm
    _ < p ^ (n + 1) := x.appr_lt (n + 1)
    _ = p * p ^ n := pow_succ' p n

/-- The $0$-th canonical base-$p$ digit of $x$ equals the first truncation $s_1(x)$. -/
@[simp, grind =]
theorem digit_zero (x : ℤ_[p]) : x.digit 0 = x.appr 1 := by simp [digit_def]

/-- The $k$-th canonical truncation is the finite base-$p$ partial sum
$s_k(x) = \sum_{j=0}^{k-1} d_j(x) p^j$. -/
theorem appr_eq_sum_digit_mul_pow (x : ℤ_[p]) (k : ℕ) :
    x.appr k = ∑ j ∈ Finset.range k, x.digit j * p ^ j := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ← ih, appr_succ_eq_add_digit_mul_pow]

private lemma summable_natCast_mul_pow (a : ℕ → ℕ) :
    Summable (fun n ↦ (a n : ℤ_[p]) * (p : ℤ_[p]) ^ n) := by
  simpa only [mul_comm] using summable_pow_mul (fun n ↦ (a n : ℤ_[p]))

/-- Every $x \in \mathbb{Z}_p$ is the sum of its canonical base-$p$ digit series
$\sum_{n=0}^{\infty} d_n(x) p^n$. -/
theorem hasSum_digit_mul_pow (x : ℤ_[p]) :
    HasSum (fun n ↦ (x.digit n : ℤ_[p]) * (p : ℤ_[p]) ^ n) x := by
  refine (summable_natCast_mul_pow x.digit).hasSum_iff_tendsto_nat.mpr ?_
  convert tendsto_appr x using 1
  ext k; rw [appr_eq_sum_digit_mul_pow]; push_cast; rfl

/-- Topological sum evaluation $\sum_{n=0}^{\infty} d_n(x) p^n = x$ in $\mathbb{Z}_p$. -/
theorem tsum_digit_mul_pow (x : ℤ_[p]) :
    (∑' n : ℕ, (x.digit n : ℤ_[p]) * (p : ℤ_[p]) ^ n) = x :=
  (hasSum_digit_mul_pow x).tsum_eq

/-- The base-$p$ digit shift operator $T_p : \mathbb{Z}_p \to \mathbb{Z}_p$ defined by exact
division $T_p(x) = (x - d_0(x)) / p$. -/
noncomputable def digitShift (x : ℤ_[p]) : ℤ_[p] :=
  divideByP p (x - x.digit 0)

/-- Definitional unfolding of `PadicInt.digitShift`. -/
theorem digitShift_def (x : ℤ_[p]) : x.digitShift = divideByP p (x - x.digit 0) := by rfl

/-- The base-$p$ digit shift $T_p : \mathbb{Z}_p \to \mathbb{Z}_p$ is continuous. -/
theorem continuous_digitShift : Continuous (digitShift (p := p)) := by
  have h : digitShift (p := p) = fun x ↦ divideByP p (x - (x.appr 1 : ℤ_[p])) := by
    ext x; simp [digitShift_def]
  rw [h]
  exact (divideByP p).continuous.comp
    (continuous_id.sub (continuous_of_discreteTopology.comp (continuous_appr 1)))

/-- Multiplying $T_p(x)$ by $p$ recovers $x - d_0(x)$. -/
@[simp, grind =]
theorem mul_digitShift (x : ℤ_[p]) : (p : ℤ_[p]) * x.digitShift = x - x.digit 0 := by
  rw [digitShift_def, digit_zero]
  exact mul_divideByP p (by simpa using dvd_sub_appr x 1)

/-- Single-step base-$p$ decomposition $x = d_0(x) + p\,T_p(x)$ in $\mathbb{Z}_p$. -/
theorem eq_digit_zero_add_mul_digitShift (x : ℤ_[p]) :
    x = x.digit 0 + (p : ℤ_[p]) * x.digitShift := by
  rw [mul_digitShift, add_sub_cancel]

/-- A $p$-adic integer $x \in \mathbb{Z}_p$ has purely periodic canonical base-$p$ digits if there
exists an integer $T \ge 1$ such that $d_{n+T}(x) = d_n(x)$ for all $n \ge 0$. -/
def HasPurelyPeriodicDigits (x : ℤ_[p]) : Prop :=
  ∃ T ≥ 1, ∀ n, x.digit (n + T) = x.digit n

/-- Unfolding characterization of `PadicInt.HasPurelyPeriodicDigits`. -/
@[simp, grind =]
theorem hasPurelyPeriodicDigits_iff {x : ℤ_[p]} :
    x.HasPurelyPeriodicDigits ↔ ∃ T ≥ 1, ∀ n, x.digit (n + T) = x.digit n := by rfl

/-- A $p$-adic integer $x \in \mathbb{Z}_p$ has eventually periodic canonical base-$p$ digits if
there exist integers $N \ge 0$ and $T \ge 1$ such that $d_{n+T}(x) = d_n(x)$ for all $n \ge N$. -/
def HasEventuallyPeriodicDigits (x : ℤ_[p]) : Prop :=
  ∃ N : ℕ, ∃ T ≥ 1, ∀ n ≥ N, x.digit (n + T) = x.digit n

/-- Unfolding characterization of `PadicInt.HasEventuallyPeriodicDigits`. -/
@[simp, grind =]
theorem hasEventuallyPeriodicDigits_iff {x : ℤ_[p]} :
    x.HasEventuallyPeriodicDigits ↔ ∃ N : ℕ, ∃ T ≥ 1, ∀ n ≥ N, x.digit (n + T) = x.digit n := by
  rfl

/-- Every purely periodic canonical base-$p$ digit expansion is eventually periodic. -/
theorem HasPurelyPeriodicDigits.hasEventuallyPeriodicDigits {x : ℤ_[p]}
    (hx : x.HasPurelyPeriodicDigits) : x.HasEventuallyPeriodicDigits := by
  obtain ⟨T, hT, h⟩ := hx; exact ⟨0, T, hT, fun n _ ↦ h n⟩

private lemma appr_eq_of_lt_of_dvd_sub {x : ℤ_[p]} {k A : ℕ} (hA : A < p ^ k)
    (hdvd : (p : ℤ_[p]) ^ k ∣ x - (A : ℤ_[p])) : x.appr k = A := by
  have hval := congrArg ZMod.val ((toZModPow_eq_iff_dvd_sub k).mpr hdvd).symm
  rwa [val_toZModPow_eq_appr, map_natCast, ZMod.val_natCast_of_lt hA] at hval

private lemma add_digit_mul_pow_lt {r d k : ℕ} (hr : r < p ^ k) (hd : d < p) :
    r + d * p ^ k < p ^ (k + 1) := by
  have hmul : d * p ^ k ≤ (p - 1) * p ^ k := Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt hd)
  have hp1 : 1 + (p - 1) = p := Nat.add_sub_of_le hp.out.pos
  calc r + d * p ^ k < p ^ k + (p - 1) * p ^ k := Nat.add_lt_add_of_lt_of_le hr hmul
    _ = (1 + (p - 1)) * p ^ k := by rw [Nat.add_mul, one_mul]
    _ = p ^ (k + 1) := by rw [hp1, pow_succ']

private lemma sum_mul_pow_lt_pow {a : ℕ → ℕ} (ha : ∀ n, a n < p) (k : ℕ) :
    ∑ j ∈ Finset.range k, a j * p ^ j < p ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ]; exact add_digit_mul_pow_lt ih (ha k)

/-- Uniqueness of canonical truncations for base-$p$ series: if $a_n < p$ for all $n$, then the
$k$-th truncation of $\sum_{n=0}^{\infty} a_n p^n \in \mathbb{Z}_p$ equals
$\sum_{j=0}^{k-1} a_j p^j$. -/
theorem appr_tsum_natCast_mul_pow {a : ℕ → ℕ} (ha : ∀ n, a n < p) (k : ℕ) :
    (∑' n, (a n : ℤ_[p]) * (p : ℤ_[p]) ^ n).appr k = ∑ j ∈ Finset.range k, a j * p ^ j := by
  refine appr_eq_of_lt_of_dvd_sub (sum_mul_pow_lt_pow ha k) ?_
  rw [← (summable_natCast_mul_pow (p := p) a).sum_add_tsum_nat_add k]
  push_cast; rw [add_sub_cancel_left]
  refine ⟨∑' i : ℕ, (a (i + k) : ℤ_[p]) * (p : ℤ_[p]) ^ i, ?_⟩
  have hterm : (fun i : ℕ ↦ (a (i + k) : ℤ_[p]) * (p : ℤ_[p]) ^ (i + k)) =
      fun i : ℕ ↦ (p : ℤ_[p]) ^ k * ((a (i + k) : ℤ_[p]) * (p : ℤ_[p]) ^ i) :=
    funext fun i ↦ by rw [pow_add]; ring
  rw [hterm, (summable_natCast_mul_pow (fun i ↦ a (i + k))).tsum_mul_left]

/-- Uniqueness of canonical base-$p$ digits: if $a_n < p$ for all $n$, then the $n$-th canonical
digit of $\sum_{k=0}^{\infty} a_k p^k \in \mathbb{Z}_p$ equals $a_n$. -/
theorem digit_tsum_natCast_mul_pow {a : ℕ → ℕ} (ha : ∀ n, a n < p) (n : ℕ) :
    (∑' k, (a k : ℤ_[p]) * (p : ℤ_[p]) ^ k).digit n = a n := by
  rw [digit_def, appr_tsum_natCast_mul_pow ha (n + 1), appr_tsum_natCast_mul_pow ha n,
    Finset.sum_range_succ, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (pow_pos hp.out.pos n)]

/-- Two $p$-adic integers are equal when all of their canonical base-$p$ digits agree. -/
theorem ext_digit {x y : ℤ_[p]} (h : ∀ n, x.digit n = y.digit n) : x = y := by
  rw [← tsum_digit_mul_pow x, ← tsum_digit_mul_pow y]; simp_rw [h]

/-- Two $p$-adic integers are equal if and only if all of their canonical base-$p$ digits agree. -/
theorem ext_digit_iff {x y : ℤ_[p]} : (∀ n, x.digit n = y.digit n) ↔ x = y :=
  ⟨ext_digit, fun h _ ↦ h ▸ rfl⟩

/-- Iterated base-$p$ shift expansion $x = s_k(x) + p^k T_p^k(x)$ for every $k \ge 0$. -/
theorem eq_appr_add_pow_mul_iterate_digitShift (x : ℤ_[p]) (k : ℕ) :
    x = x.appr k + (p : ℤ_[p]) ^ k * (digitShift (p := p))^[k] x := by
  induction k with
  | zero => simp
  | succ k ih =>
    set y := (digitShift (p := p))^[k] x
    have hy : y = y.digit 0 + (p : ℤ_[p]) * y.digitShift := eq_digit_zero_add_mul_digitShift y
    have hlt := add_digit_mul_pow_lt (x.appr_lt k) (y.digit_lt 0)
    have hsplit : x = ((x.appr k + y.digit 0 * p ^ k : ℕ) : ℤ_[p]) +
        (p : ℤ_[p]) ^ (k + 1) * (digitShift (p := p))^[k + 1] x := by
      rw [Function.iterate_succ_apply', pow_succ]
      push_cast
      calc x = x.appr k + (p : ℤ_[p]) ^ k * (y.digit 0 + (p : ℤ_[p]) * y.digitShift) := by
            rw [← hy]; exact ih
        _ = x.appr k + y.digit 0 * (p : ℤ_[p]) ^ k +
            (p : ℤ_[p]) ^ k * (p : ℤ_[p]) * y.digitShift := by ring
    rw [appr_eq_of_lt_of_dvd_sub hlt
      ⟨(digitShift (p := p))^[k + 1] x, by linear_combination hsplit⟩]
    exact hsplit

/-- The $k$-th iterate of the base-$p$ shift shifts canonical digits by $k$ positions:
$d_n(T_p^k(x)) = d_{n+k}(x)$. -/
@[simp, grind =]
theorem digit_iterate_digitShift (x : ℤ_[p]) (k n : ℕ) :
    ((digitShift (p := p))^[k] x).digit n = x.digit (n + k) := by
  have h0 (z : ℤ_[p]) (m : ℕ) : ((digitShift (p := p))^[m] z).digit 0 = z.digit m := by
    set y := (digitShift (p := p))^[m] z
    have hlt := add_digit_mul_pow_lt (z.appr_lt m) (y.digit_lt 0)
    have hsplit : z - ((z.appr m + y.digit 0 * p ^ m : ℕ) : ℤ_[p]) =
        (p : ℤ_[p]) ^ (m + 1) * y.digitShift := by
      have h1 := eq_appr_add_pow_mul_iterate_digitShift z m
      push_cast; rw [pow_succ]
      calc z - (↑(z.appr m) + ↑(y.digit 0) * (p : ℤ_[p]) ^ m)
          = (p : ℤ_[p]) ^ m * (y - ↑(y.digit 0)) := by linear_combination h1
        _ = (p : ℤ_[p]) ^ m * ((p : ℤ_[p]) * y.digitShift) := by rw [← mul_digitShift]
        _ = (p : ℤ_[p]) ^ m * (p : ℤ_[p]) * y.digitShift := by ring
    symm
    rw [digit_def, appr_eq_of_lt_of_dvd_sub hlt ⟨y.digitShift, hsplit⟩,
      Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (pow_pos hp.out.pos m)]
  rw [← h0 ((digitShift (p := p))^[k] x) n, ← Function.iterate_add_apply, h0]

/-- The base-$p$ digit shift advances every canonical digit index by $1$:
$d_n(T_p(x)) = d_{n+1}(x)$. -/
@[simp, grind =]
theorem digit_digitShift (x : ℤ_[p]) (n : ℕ) : x.digitShift.digit n = x.digit (n + 1) :=
  digit_iterate_digitShift x 1 n

/-- Periodicity of canonical base-$p$ digits of period $T$ is equivalent to $T_p^T(x) = x$. -/
theorem forall_digit_add_eq_iff_iterate_digitShift_eq (x : ℤ_[p]) (T : ℕ) :
    (∀ n, x.digit (n + T) = x.digit n) ↔ (digitShift (p := p))^[T] x = x := by
  rw [← ext_digit_iff]; simp_rw [digit_iterate_digitShift]

/-- Pure periodicity of canonical base-$p$ digits is equivalent to existence of a fixed-point
iterate $T_p^T(x) = x$ with $T \ge 1$. -/
theorem hasPurelyPeriodicDigits_iff_iterate_digitShift (x : ℤ_[p]) :
    x.HasPurelyPeriodicDigits ↔ ∃ T ≥ 1, (digitShift (p := p))^[T] x = x := by
  simp_rw [hasPurelyPeriodicDigits_iff, forall_digit_add_eq_iff_iterate_digitShift_eq]

/-- Eventual periodicity of canonical base-$p$ digits with preperiod $N$ and period $T$ is
equivalent to $T_p^{N+T}(x) = T_p^N(x)$. -/
theorem forall_ge_digit_add_eq_iff_iterate_digitShift_eq (x : ℤ_[p]) (N T : ℕ) :
    (∀ n ≥ N, x.digit (n + T) = x.digit n) ↔
      (digitShift (p := p))^[N + T] x = (digitShift (p := p))^[N] x := by
  rw [add_comm N T, Function.iterate_add_apply,
    ← forall_digit_add_eq_iff_iterate_digitShift_eq ((digitShift (p := p))^[N] x) T]
  simp_rw [digit_iterate_digitShift]
  refine ⟨fun h n ↦ ?_, fun h n hn ↦ ?_⟩
  · rw [show n + T + N = (n + N) + T by omega]
    exact h (n + N) (Nat.le_add_left N n)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    simpa only [add_comm N m, add_right_comm] using h m

/-- Eventual periodicity of canonical base-$p$ digits is equivalent to preperiodicity under
$T_p$. -/
theorem hasEventuallyPeriodicDigits_iff_iterate_digitShift (x : ℤ_[p]) :
    x.HasEventuallyPeriodicDigits ↔
      ∃ N : ℕ, ∃ T ≥ 1, (digitShift (p := p))^[N + T] x = (digitShift (p := p))^[N] x := by
  simp_rw [hasEventuallyPeriodicDigits_iff, forall_ge_digit_add_eq_iff_iterate_digitShift_eq]

/-- Every canonical base-$p$ digit of $0 \in \mathbb{Z}_p$ equals $0$. -/
@[simp, grind =]
theorem zero_digit (n : ℕ) : (0 : ℤ_[p]).digit n = 0 := by
  have h0 (k : ℕ) : (0 : ℤ_[p]).appr k = 0 := by simpa using appr_natCast (p := p) 0 k
  rw [digit_def, h0, h0, Nat.zero_div]

/-- Every canonical base-$p$ digit of $-1 \in \mathbb{Z}_p$ equals $p - 1$. -/
@[simp, grind =]
theorem neg_one_digit (n : ℕ) : (-1 : ℤ_[p]).digit n = p - 1 := by
  have happr (m : ℕ) : (-1 : ℤ_[p]).appr m = p ^ m - 1 := by
    refine appr_eq_of_lt_of_dvd_sub (Nat.sub_lt (pow_pos hp.out.pos m) one_pos) ⟨-1, ?_⟩
    have hcast : ((p ^ m - 1 : ℕ) : ℤ_[p]) + 1 = (p : ℤ_[p]) ^ m := by
      exact_mod_cast Nat.sub_add_cancel (pow_pos hp.out.pos m)
    linear_combination -hcast
  have hsub : p ^ (n + 1) - 1 - (p ^ n - 1) = (p - 1) * p ^ n := by
    have hp1 : 1 ≤ p ^ n := pow_pos hp.out.pos n
    have hmul : (p - 1) * p ^ n + p ^ n = p ^ (n + 1) := by
      rw [Nat.sub_mul, one_mul, pow_succ',
        Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hp.out.pos)]
    omega
  rw [digit_def, happr (n + 1), happr n, hsub, Nat.mul_div_cancel _ (pow_pos hp.out.pos n)]

/-- The canonical base-$p$ digits of $x \in \mathbb{Z}_p$ vanish eventually if and only if $x$ lies
in the image of the canonical inclusion $\mathbb{N} \hookrightarrow \mathbb{Z}_p$. -/
theorem exists_forall_ge_digit_eq_zero_iff (x : ℤ_[p]) :
    (∃ N, ∀ n ≥ N, x.digit n = 0) ↔ x ∈ Set.range (Nat.cast : ℕ → ℤ_[p]) := by
  refine ⟨fun ⟨N, hN⟩ ↦ ?_, ?_⟩
  · have hshift : (digitShift (p := p))^[N] x = 0 := ext_digit fun n ↦ by
      rw [digit_iterate_digitShift, zero_digit]; exact hN (n + N) (Nat.le_add_left N n)
    refine ⟨x.appr N, ?_⟩
    have heq := eq_appr_add_pow_mul_iterate_digitShift x N
    rw [hshift, mul_zero, add_zero] at heq; exact heq.symm
  · rintro ⟨m, rfl⟩
    refine ⟨m, fun n hn ↦ ?_⟩
    have hm1 : m < p ^ n := lt_of_le_of_lt hn (Nat.lt_pow_self hp.out.one_lt)
    have hm2 : m < p ^ (n + 1) :=
      hm1.trans (Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self n))
    rw [digit_def, appr_natCast, appr_natCast, Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt hm2,
      tsub_self, Nat.zero_div]

/-- The canonical base-$p$ digits of $x \in \mathbb{Z}_p$ are eventually equal to $p - 1$ if and
only if $x = -(m + 1)$ in $\mathbb{Z}_p$ for some $m \in \mathbb{N}$. -/
theorem exists_forall_ge_digit_eq_sub_one_iff (x : ℤ_[p]) :
    (∃ N, ∀ n ≥ N, x.digit n = p - 1) ↔ ∃ m : ℕ, x = -((m + 1 : ℕ) : ℤ_[p]) := by
  refine ⟨fun ⟨N, hN⟩ ↦ ?_, ?_⟩
  · have hshift : (digitShift (p := p))^[N] x = -1 := ext_digit fun n ↦ by
      rw [digit_iterate_digitShift, neg_one_digit]; exact hN (n + N) (Nat.le_add_left N n)
    have hlt := x.appr_lt N
    refine ⟨p ^ N - 1 - x.appr N, ?_⟩
    have heq := eq_appr_add_pow_mul_iterate_digitShift x N
    rw [hshift] at heq
    have hcast : ((p ^ N - 1 - x.appr N + 1 : ℕ) : ℤ_[p]) + x.appr N = (p : ℤ_[p]) ^ N := by
      exact_mod_cast (by omega : (p ^ N - 1 - x.appr N + 1) + x.appr N = p ^ N)
    linear_combination heq + hcast
  · rintro ⟨m, rfl⟩
    refine ⟨m + 1, fun n hn ↦ ?_⟩
    have hm : m < p ^ (m + 1) := (Nat.lt_succ_self m).trans (Nat.lt_pow_self hp.out.one_lt)
    have hx : (-((m + 1 : ℕ) : ℤ_[p])) =
        ((p ^ (m + 1) - 1 - m : ℕ) : ℤ_[p]) + (p : ℤ_[p]) ^ (m + 1) * (-1) := by
      have hcast : ((p ^ (m + 1) - 1 - m : ℕ) : ℤ_[p]) + ((m + 1 : ℕ) : ℤ_[p]) =
          (p : ℤ_[p]) ^ (m + 1) := by
        exact_mod_cast (by omega : (p ^ (m + 1) - 1 - m) + (m + 1) = p ^ (m + 1))
      linear_combination -hcast
    have happr : (-((m + 1 : ℕ) : ℤ_[p])).appr (m + 1) = p ^ (m + 1) - 1 - m :=
      appr_eq_of_lt_of_dvd_sub (by omega) ⟨-1, by linear_combination hx⟩
    have hshift : (digitShift (p := p))^[m + 1] (-((m + 1 : ℕ) : ℤ_[p])) = -1 := by
      have heq := eq_appr_add_pow_mul_iterate_digitShift (-((m + 1 : ℕ) : ℤ_[p])) (m + 1)
      rw [happr] at heq
      have hp0 : (p : ℤ_[p]) ^ (m + 1) ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
      exact mul_left_cancel₀ hp0 (by linear_combination -heq + hx)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm (m + 1) k, ← digit_iterate_digitShift, hshift, neg_one_digit]

/-- A $p$-adic integer $x \in \mathbb{Z}_p$ has purely periodic canonical base-$p$ digits if and
only if $(p^T - 1) x = -A$ in $\mathbb{Z}_p$ for some $T \ge 1$ and $0 \le A < p^T$. -/
theorem hasPurelyPeriodicDigits_iff_exists_pow_sub_one_mul_eq_neg (x : ℤ_[p]) :
    x.HasPurelyPeriodicDigits ↔
      ∃ T ≥ 1, ∃ A < p ^ T, ((p : ℤ_[p]) ^ T - 1) * x = -(A : ℤ_[p]) := by
  rw [hasPurelyPeriodicDigits_iff_iterate_digitShift]
  refine ⟨fun ⟨T, hT, hx⟩ ↦ ⟨T, hT, x.appr T, x.appr_lt T, ?_⟩, fun ⟨T, hT, A, hA, hx⟩ ↦ ?_⟩
  · have heq := eq_appr_add_pow_mul_iterate_digitShift x T
    rw [hx] at heq; linear_combination -heq
  · refine ⟨T, hT, ?_⟩
    have hsplit : x - (A : ℤ_[p]) = (p : ℤ_[p]) ^ T * x := by linear_combination -hx
    have heq := eq_appr_add_pow_mul_iterate_digitShift x T
    rw [appr_eq_of_lt_of_dvd_sub hA ⟨x, hsplit⟩] at heq
    have hp0 : (p : ℤ_[p]) ^ T ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    exact mul_left_cancel₀ hp0 (by linear_combination -heq + hsplit)

/-- A $p$-adic integer $x \in \mathbb{Z}_p$ has purely periodic canonical base-$p$ digits if and
only if $x$ represents a rational number $q \in \mathbb{Q}$ satisfying $-1 \le q \le 0$ and
$p \nmid q.\mathrm{den}$. -/
theorem hasPurelyPeriodicDigits_iff_exists_rat_mem_Icc_neg_one_zero (x : ℤ_[p]) :
    x.HasPurelyPeriodicDigits ↔
      ∃ q : ℚ, -1 ≤ q ∧ q ≤ 0 ∧ ¬ p ∣ q.den ∧ (x : ℚ_[p]) = (q : ℚ_[p]) := by
  rw [hasPurelyPeriodicDigits_iff_exists_pow_sub_one_mul_eq_neg]
  refine ⟨fun ⟨T, hT, A, hA, hx⟩ ↦ ?_, fun ⟨q, hq_lo, hq_hi, hq_den, hxq⟩ ↦ ?_⟩
  · have hpT_gt : 1 < p ^ T := Nat.one_lt_pow (by omega) hp.out.one_lt
    let B : ℕ := p ^ T - 1
    have hB_pos : 0 < B := Nat.sub_pos_of_lt hpT_gt
    have hB_q : (B : ℚ) = (p : ℚ) ^ T - 1 := by dsimp [B]; exact_mod_cast Nat.cast_sub hpT_gt.le
    have hBq_pos : (0 : ℚ) < B := by exact_mod_cast hB_pos
    refine ⟨-(A : ℚ) / (B : ℚ), ?_, ?_, ?_, ?_⟩
    · rw [le_div_iff₀ hBq_pos]
      have : (A : ℚ) ≤ B := by exact_mod_cast Nat.le_sub_one_of_lt hA
      linarith
    · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg A)) hBq_pos.le
    · intro hp_den
      have hden_dvd : ((-(A : ℚ) / (B : ℚ)).den : ℤ) ∣ (B : ℤ) := by
        simpa [Rat.divInt_eq_div] using Rat.den_dvd (-(A : ℤ)) (B : ℤ)
      have hp_B : p ∣ p ^ T - 1 := hp_den.trans (Int.natCast_dvd_natCast.mp hden_dvd)
      have hsub := Nat.dvd_sub (dvd_pow_self p (show T ≠ 0 by omega)) hp_B
      rw [Nat.sub_sub_self hpT_gt.le] at hsub
      exact hp.out.not_dvd_one hsub
    · have hB_qp : ((p : ℚ_[p]) ^ T - 1) ≠ 0 := by
        have hcast : ((p : ℚ_[p]) ^ T - 1) = ((B : ℕ) : ℚ_[p]) := by
          dsimp [B]; rw [Nat.cast_sub hpT_gt.le, Nat.cast_pow, Nat.cast_one]
        rw [hcast]; exact Nat.cast_ne_zero.mpr hB_pos.ne'
      have hx_qp : ((p : ℚ_[p]) ^ T - 1) * (x : ℚ_[p]) = -(A : ℚ_[p]) := by
        simpa using congrArg (Subtype.val : ℤ_[p] → ℚ_[p]) hx
      have hq_qp :
          ((p : ℚ_[p]) ^ T - 1) * (((-(A : ℚ) / (B : ℚ) : ℚ) : ℚ_[p])) = -(A : ℚ_[p]) := by
        have hq_eq : ((p : ℚ) ^ T - 1) * (-(A : ℚ) / (B : ℚ)) = -(A : ℚ) := by
          rw [← hB_q, mul_div_cancel₀ _ hBq_pos.ne']
        simpa using congrArg (Rat.cast : ℚ → ℚ_[p]) hq_eq
      exact mul_left_cancel₀ hB_qp (hx_qp.trans hq_qp.symm)
  · have hb_pos : 0 < q.den := q.den_pos
    have hnum_nonpos : q.num ≤ 0 := Rat.num_nonpos.mpr hq_hi
    obtain ⟨a, ha_eq⟩ : ∃ a : ℕ, q.num = -(a : ℤ) := ⟨(-q.num).natAbs, by omega⟩
    have ha_le_b : a ≤ q.den := by
      have h1 : (-1 : ℚ) ≤ (-(a : ℤ) : ℚ) / (q.den : ℚ) := by rwa [← q.num_div_den, ha_eq] at hq_lo
      rw [le_div_iff₀ (by exact_mod_cast hb_pos : (0 : ℚ) < q.den)] at h1
      exact_mod_cast neg_le_neg_iff.mp (by simpa using h1 : -(q.den : ℚ) ≤ -(a : ℚ))
    let T := Nat.totient q.den
    have hT_pos : 1 ≤ T := Nat.totient_pos.mpr hb_pos
    have hpT_gt : 1 < p ^ T := Nat.one_lt_pow (by omega) hp.out.one_lt
    obtain ⟨r, hr⟩ : q.den ∣ p ^ T - 1 :=
      (Nat.modEq_iff_dvd' hpT_gt.le).mp
        (Nat.ModEq.pow_totient (hp.out.coprime_iff_not_dvd.mpr hq_den)).symm
    refine ⟨T, hT_pos, a * r, ?_, ?_⟩
    · calc a * r ≤ q.den * r := Nat.mul_le_mul_right r ha_le_b
        _ = p ^ T - 1 := hr.symm
        _ < p ^ T := Nat.sub_lt (by omega) one_pos
    · apply Subtype.coe_injective
      push_cast; rw [hxq]
      have hsub_q : ((p : ℚ) ^ T - 1) = (q.den : ℚ) * (r : ℚ) := by
        have : ((p ^ T - 1 : ℕ) : ℚ) = (q.den * r : ℕ) := by exact_mod_cast hr
        rwa [Nat.cast_sub hpT_gt.le, Nat.cast_pow, Nat.cast_one, Nat.cast_mul] at this
      have hq_rat : ((p : ℚ) ^ T - 1) * q = -(a * r : ℚ) := by
        calc ((p : ℚ) ^ T - 1) * q = (r : ℚ) * (q * (q.den : ℚ)) := by rw [hsub_q]; ring
          _ = (r : ℚ) * (q.num : ℚ) := by rw [Rat.mul_den_eq_num]
          _ = -(a * r : ℚ) := by rw [ha_eq]; push_cast; ring
      simpa using congrArg (Rat.cast : ℚ → ℚ_[p]) hq_rat

private noncomputable def ratShiftNumAux (b : ℕ) (c₀ : ℤ) (x : ℤ_[p]) : ℕ → ℤ
  | 0 => c₀
  | k + 1 =>
    (ratShiftNumAux b c₀ x k - (b : ℤ) * (((digitShift (p := p))^[k] x).digit 0 : ℤ)) / (p : ℤ)

/-- **Conrad--Gouv\^ea rationality criterion**: for $x \in \mathbb{Z}_p$, its image in
$\mathbb{Q}_p$ lies in the canonical embedding $\mathbb{Q} \hookrightarrow \mathbb{Q}_p$ if and
only if its canonical base-$p$ digit expansion is eventually periodic. -/
theorem coe_mem_range_ratCast_iff_hasEventuallyPeriodicDigits (x : ℤ_[p]) :
    (x : ℚ_[p]) ∈ Set.range (Rat.cast : ℚ → ℚ_[p]) ↔ x.HasEventuallyPeriodicDigits := by
  refine ⟨?_, fun ⟨N, T, hT, hper⟩ ↦ ?_⟩
  · rintro ⟨r, hr⟩
    have hb_pos : 0 < r.den := r.den_pos
    have hstep (y : ℤ_[p]) (c : ℤ) (hy : (r.den : ℤ_[p]) * y = (c : ℤ_[p])) :
        (p : ℤ) * ((c - (r.den : ℤ) * (y.digit 0 : ℤ)) / (p : ℤ)) =
          c - (r.den : ℤ) * (y.digit 0 : ℤ) ∧
        (r.den : ℤ_[p]) * y.digitShift =
          (((c - (r.den : ℤ) * (y.digit 0 : ℤ)) / (p : ℤ) : ℤ) : ℤ_[p]) := by
      have hdvd_zp : (p : ℤ_[p]) ∣ ((c - (r.den : ℤ) * (y.digit 0 : ℤ) : ℤ) : ℤ_[p]) := by
        push_cast; rw [← hy]
        exact ⟨(r.den : ℤ_[p]) * y.digitShift,
          by linear_combination -(r.den : ℤ_[p]) * mul_digitShift y⟩
      have hdvd_z : (p : ℤ) ∣ c - (r.den : ℤ) * (y.digit 0 : ℤ) := by
        simpa using (pow_p_dvd_int_iff (p := p) 1 (c - (r.den : ℤ) * (y.digit 0 : ℤ))).mp
          (by simpa using hdvd_zp)
      have hmul_div := Int.mul_ediv_cancel' hdvd_z
      refine ⟨hmul_div, mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℤ_[p]) ≠ 0) ?_⟩
      have hc'_zp : (p : ℤ_[p]) * (((c - (r.den : ℤ) * (y.digit 0 : ℤ)) / (p : ℤ) : ℤ) : ℤ_[p]) =
          (c : ℤ_[p]) - (r.den : ℤ_[p]) * (y.digit 0 : ℤ_[p]) := by exact_mod_cast hmul_div
      calc (p : ℤ_[p]) * ((r.den : ℤ_[p]) * y.digitShift)
          = (r.den : ℤ_[p]) * ((p : ℤ_[p]) * y.digitShift) := by ring
        _ = (r.den : ℤ_[p]) * y - (r.den : ℤ_[p]) * y.digit 0 := by rw [mul_digitShift]; ring
        _ = (p : ℤ_[p]) * (((c - (r.den : ℤ) * (y.digit 0 : ℤ)) / (p : ℤ) : ℤ) : ℤ_[p]) := by
          rw [hy, hc'_zp]
    have h0 : (r.den : ℤ_[p]) * x = (r.num : ℤ_[p]) := by
      apply Subtype.coe_injective; push_cast; rw [← hr]
      have hrat : (r.den : ℚ) * r = (r.num : ℚ) := by rw [mul_comm, Rat.mul_den_eq_num]
      exact_mod_cast congrArg (Rat.cast : ℚ → ℚ_[p]) hrat
    let cSeq := ratShiftNumAux r.den r.num x
    have hcSeq : ∀ k, (r.den : ℤ_[p]) * (digitShift (p := p))^[k] x = (cSeq k : ℤ_[p]) ∧
        (p : ℤ) * cSeq (k + 1) =
          cSeq k - (r.den : ℤ) * (((digitShift (p := p))^[k] x).digit 0 : ℤ) := by
      intro k
      induction k with
      | zero => exact ⟨h0, by simpa [cSeq, ratShiftNumAux] using (hstep x r.num h0).1⟩
      | succ k ih =>
        have h1 : (r.den : ℤ_[p]) * (digitShift (p := p))^[k + 1] x = (cSeq (k + 1) : ℤ_[p]) := by
          rw [Function.iterate_succ_apply']
          simpa [cSeq, ratShiftNumAux] using (hstep ((digitShift (p := p))^[k] x) (cSeq k) ih.1).2
        exact ⟨h1, by simpa [cSeq, ratShiftNumAux] using
          (hstep ((digitShift (p := p))^[k + 1] x) (cSeq (k + 1)) h1).1⟩
    have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.out.two_le
    have hb0 : (0 : ℤ) < r.den := by exact_mod_cast hb_pos
    have hdig_bounds (k : ℕ) :
        0 ≤ (((digitShift (p := p))^[k] x).digit 0 : ℤ) ∧
          (((digitShift (p := p))^[k] x).digit 0 : ℤ) ≤ (p : ℤ) - 1 := by
      have := ((digitShift (p := p))^[k] x).digit_lt 0; omega
    have hN₁ : ∀ k ≥ (cSeq 0).toNat, cSeq k ≤ 0 := by
      have hbound : ∀ m : ℕ, cSeq m ≤ max 0 (cSeq 0 - (m : ℤ)) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          have heq := (hcSeq m).2; have hd := (hdig_bounds m).1
          by_cases hm : cSeq m ≤ 0
          · exact (by nlinarith : cSeq (m + 1) ≤ 0).trans (le_max_left _ _)
          · push Not at hm
            have hlt : cSeq (m + 1) < cSeq m := by nlinarith
            omega
      intro k hk; have := hbound k; omega
    let N₁ := (cSeq 0).toNat
    let N : ℕ := N₁ + (-(r.den : ℤ) - cSeq N₁).toNat
    have hN_in (k : ℕ) (hk : N ≤ k) : -(r.den : ℤ) ≤ cSeq k ∧ cSeq k ≤ 0 := by
      refine ⟨?_, hN₁ k (by omega)⟩
      have hbound_lo : ∀ m : ℕ, min (-(r.den : ℤ)) (cSeq N₁ + (m : ℤ)) ≤ cSeq (N₁ + m) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [← Nat.add_assoc]
          have heq := (hcSeq (N₁ + m)).2
          have hmul : (r.den : ℤ) * (((digitShift (p := p))^[N₁ + m] x).digit 0 : ℤ) ≤
              (r.den : ℤ) * ((p : ℤ) - 1) :=
            mul_le_mul_of_nonneg_left (hdig_bounds (N₁ + m)).2 hb0.le
          by_cases hm : -(r.den : ℤ) ≤ cSeq (N₁ + m)
          · exact (min_le_left _ _).trans (by nlinarith)
          · push Not at hm
            have hgt : cSeq (N₁ + m) < cSeq (N₁ + m + 1) := by nlinarith
            omega
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      have := hbound_lo ((N - N₁) + d)
      rw [show N₁ + (N - N₁ + d) = N + d by omega] at this
      omega
    let f : Fin (r.den + 2) → Fin (r.den + 1) := fun i ↦
      ⟨(-cSeq (N + i.val)).toNat, by have := hN_in (N + i.val) (Nat.le_add_right N i.val); omega⟩
    obtain ⟨i, j, hij_ne, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    wlog hij : i < j generalizing i j
    · exact this j i hij_ne.symm hfij.symm (lt_of_le_of_ne (le_of_not_gt hij) hij_ne.symm)
    have hci := hN_in (N + i.val) (Nat.le_add_right N i.val)
    have hcj := hN_in (N + j.val) (Nat.le_add_right N j.val)
    have hceq : cSeq (N + i.val) = cSeq (N + j.val) := by
      have hval := congrArg Fin.val hfij; dsimp [f] at hval; omega
    have hshift_eq : (digitShift (p := p))^[N + j.val] x = (digitShift (p := p))^[N + i.val] x :=
      mul_left_cancel₀ (Nat.cast_ne_zero.mpr hb_pos.ne' : (r.den : ℤ_[p]) ≠ 0)
        (by rw [(hcSeq (N + j.val)).1, (hcSeq (N + i.val)).1, hceq])
    rw [hasEventuallyPeriodicDigits_iff_iterate_digitShift]
    refine ⟨N + i.val, j.val - i.val, by omega, ?_⟩
    rwa [show N + i.val + (j.val - i.val) = N + j.val by omega]
  · have hy_per : ((digitShift (p := p))^[N] x).HasPurelyPeriodicDigits := by
      rw [hasPurelyPeriodicDigits_iff_iterate_digitShift]
      exact ⟨T, hT, by
        rw [← Function.iterate_add_apply, add_comm T N]
        exact (forall_ge_digit_add_eq_iff_iterate_digitShift_eq x N T).mp hper⟩
    obtain ⟨q₀, -, -, -, hq₀⟩ :=
      (hasPurelyPeriodicDigits_iff_exists_rat_mem_Icc_neg_one_zero _).mp hy_per
    refine ⟨(x.appr N : ℚ) + (p : ℚ) ^ N * q₀, ?_⟩
    have heq := congrArg (Subtype.val : ℤ_[p] → ℚ_[p]) (eq_appr_add_pow_mul_iterate_digitShift x N)
    push_cast at heq ⊢
    rw [heq, hq₀]

variable (p) in
/-- The lacunary triangular series $\sum_{k=0}^{\infty} p^{k(k+1)/2} \in \mathbb{Z}_p$. -/
noncomputable def lacunaryTriangular : ℤ_[p] :=
  ∑' k : ℕ, (p : ℤ_[p]) ^ (k * (k + 1) / 2)

/-- Definitional unfolding of `PadicInt.lacunaryTriangular`. -/
theorem lacunaryTriangular_def :
    lacunaryTriangular p = ∑' k : ℕ, (p : ℤ_[p]) ^ (k * (k + 1) / 2) := by rfl

private lemma tri_succ (k : ℕ) :
    (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
  have h1 : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
  rw [h1, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]

private lemma tri_strictMono : StrictMono (fun k : ℕ ↦ k * (k + 1) / 2) :=
  strictMono_nat_of_lt_succ fun k ↦ by rw [tri_succ]; omega

private lemma lacunaryTriangular_eq_tsum_ite :
    have : DecidablePred (fun m : ℕ ↦ ∃ j : ℕ, j * (j + 1) / 2 = m) := Classical.decPred _
    lacunaryTriangular p =
      ∑' m : ℕ, ((if ∃ j : ℕ, j * (j + 1) / 2 = m then 1 else 0 : ℕ) : ℤ_[p]) *
        (p : ℤ_[p]) ^ m := by
  classical
  rw [lacunaryTriangular_def]
  let a : ℕ → ℕ := fun m ↦ if ∃ j : ℕ, j * (j + 1) / 2 = m then 1 else 0
  let f : ℕ → ℤ_[p] := fun m ↦ (a m : ℤ_[p]) * (p : ℤ_[p]) ^ m
  have hfg : ∀ j : ℕ, f (j * (j + 1) / 2) = (p : ℤ_[p]) ^ (j * (j + 1) / 2) := fun j ↦ by
    have hex : ∃ i : ℕ, i * (i + 1) / 2 = j * (j + 1) / 2 := ⟨j, rfl⟩
    simp [f, a, hex]
  simp_rw [← hfg]
  refine tri_strictMono.injective.tsum_eq fun m hm ↦ ?_
  simp only [Function.mem_support, ne_eq, f] at hm
  by_contra hnot
  simp only [Set.mem_range, not_exists] at hnot
  exact hm (by simp [a, hnot])

/-- At every triangular index $n = k(k + 1)/2$, the canonical base-$p$ digit of
`lacunaryTriangular p` is $1$. -/
@[simp]
theorem lacunaryTriangular_digit_triangular (k : ℕ) :
    (lacunaryTriangular p).digit (k * (k + 1) / 2) = 1 := by
  classical
  have ha : ∀ m : ℕ, (if ∃ j : ℕ, j * (j + 1) / 2 = m then 1 else 0) < p := fun m ↦ by
    split_ifs <;> exact hp.out.one_lt.trans_le' (by omega)
  rw [lacunaryTriangular_eq_tsum_ite, digit_tsum_natCast_mul_pow ha]
  have hex : ∃ j : ℕ, j * (j + 1) / 2 = k * (k + 1) / 2 := ⟨k, rfl⟩
  simp [hex]

/-- Away from triangular numbers, the canonical base-$p$ digit of `lacunaryTriangular p` is $0$. -/
theorem lacunaryTriangular_digit_eq_zero_of_forall_ne {n : ℕ}
    (hn : ∀ k : ℕ, k * (k + 1) / 2 ≠ n) :
    (lacunaryTriangular p).digit n = 0 := by
  classical
  have ha : ∀ m : ℕ, (if ∃ j : ℕ, j * (j + 1) / 2 = m then 1 else 0) < p := fun m ↦ by
    split_ifs <;> exact hp.out.one_lt.trans_le' (by omega)
  rw [lacunaryTriangular_eq_tsum_ite, digit_tsum_natCast_mul_pow ha]
  simp [hn]

/-- For every prime $p$, the lacunary triangular series $\sum_{k=0}^{\infty} p^{k(k+1)/2} \in
\mathbb{Z}_p$ does not have eventually periodic base-$p$ digits. -/
theorem not_hasEventuallyPeriodicDigits_lacunaryTriangular :
    ¬ (lacunaryTriangular p).HasEventuallyPeriodicDigits := by
  rintro ⟨N, T, hT, hper⟩
  let k := N + T
  let M := k * (k + 1) / 2
  have hk_pos : 1 ≤ k := by omega
  have hk_le_M : k ≤ M := by
    dsimp [M]; have : 2 * k ≤ k * (k + 1) := by nlinarith
    omega
  have hdM : (lacunaryTriangular p).digit M = 1 := lacunaryTriangular_digit_triangular k
  have hdMT : (lacunaryTriangular p).digit (M + T) = 0 := by
    refine lacunaryTriangular_digit_eq_zero_of_forall_ne fun j hj ↦ ?_
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · have hlt := tri_strictMono hjk
      change j * (j + 1) / 2 < M at hlt; omega
    · change M = M + T at hj; omega
    · have htri_le := tri_strictMono.monotone (show k + 1 ≤ j from hkj)
      rw [tri_succ k] at htri_le
      change M + (k + 1) ≤ j * (j + 1) / 2 at htri_le; omega
  have heq := hper M (by omega)
  omega

/-- For every prime $p$, the lacunary triangular series $\sum_{k=0}^{\infty} p^{k(k+1)/2}$ does not
have purely periodic base-$p$ digits. -/
theorem not_hasPurelyPeriodicDigits_lacunaryTriangular :
    ¬ (lacunaryTriangular p).HasPurelyPeriodicDigits := fun h ↦
  not_hasEventuallyPeriodicDigits_lacunaryTriangular h.hasEventuallyPeriodicDigits

/-- For every prime $p$, the lacunary triangular series $\sum_{k=0}^{\infty} p^{k(k+1)/2} \in
\mathbb{Z}_p$ is irrational in $\mathbb{Q}_p$. -/
theorem coe_lacunaryTriangular_notMem_range_ratCast :
    ((lacunaryTriangular p : ℤ_[p]) : ℚ_[p]) ∉ Set.range (Rat.cast : ℚ → ℚ_[p]) := by
  rw [coe_mem_range_ratCast_iff_hasEventuallyPeriodicDigits]
  exact not_hasEventuallyPeriodicDigits_lacunaryTriangular

end DigitPeriodicity

section DyadicRationalWitness

private lemma three_mul_neg_inv_three_two : (3 : ℤ_[2]) * -((3 : ℤ_[2]).inv) = -1 := by
  have h3 : IsUnit (3 : ℤ_[2]) := by
    simpa using isUnit_natCast_of_coprime (p := 2) (by decide : Nat.Coprime 2 3)
  obtain ⟨u, hu⟩ := h3
  rw [mul_neg, inv_eq_inverse, ← hu, Ring.inverse_unit]
  simp

/-- In $\mathbb{Z}_2$, the negative inverse $-3^{-1}$ coerces to $-1/3 \in \mathbb{Q}_2$. -/
theorem coe_neg_inv_three_two :
    ((-((3 : ℤ_[2]).inv) : ℤ_[2]) : ℚ_[2]) = ((-1 / 3 : ℚ) : ℚ_[2]) := by
  have hmul_qp : (3 : ℚ_[2]) * ((-((3 : ℤ_[2]).inv) : ℤ_[2]) : ℚ_[2]) = -1 := by
    calc (3 : ℚ_[2]) * ((-((3 : ℤ_[2]).inv) : ℤ_[2]) : ℚ_[2])
        = (((3 : ℤ_[2]) * -((3 : ℤ_[2]).inv) : ℤ_[2]) : ℚ_[2]) := by push_cast; rfl
      _ = ((-1 : ℤ_[2]) : ℚ_[2]) := by rw [three_mul_neg_inv_three_two]
      _ = -1 := by simp
  apply mul_left_cancel₀ (by norm_num : (3 : ℚ_[2]) ≠ 0)
  rw [hmul_qp]; push_cast; norm_num

private lemma appr_two_neg_inv_three_two : (-((3 : ℤ_[2]).inv)).appr 2 = 1 := by
  refine appr_eq_of_lt_of_dvd_sub (by decide : 1 < 2 ^ 2) ⟨-((3 : ℤ_[2]).inv), ?_⟩
  push_cast; linear_combination -three_mul_neg_inv_three_two

private lemma iterate_two_mul_digitShift_neg_inv_three_two (m : ℕ) :
    (digitShift (p := 2))^[2 * m] (-((3 : ℤ_[2]).inv)) = -((3 : ℤ_[2]).inv) := by
  set x : ℤ_[2] := -((3 : ℤ_[2]).inv)
  have h2 : (digitShift (p := 2))^[2] x = x := by
    have hsplit : x - ((1 : ℕ) : ℤ_[2]) = (2 : ℤ_[2]) ^ 2 * x := by
      push_cast; linear_combination -three_mul_neg_inv_three_two
    have heq := eq_appr_add_pow_mul_iterate_digitShift x 2
    rw [appr_two_neg_inv_three_two] at heq
    exact mul_left_cancel₀ (by norm_num : (2 : ℤ_[2]) ^ 2 ≠ 0) (by linear_combination -heq + hsplit)
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, h2]

/-- Even-indexed $2$-adic digits of $-1/3 \in \mathbb{Z}_2$ equal $1$. -/
@[simp]
theorem neg_inv_three_two_digit_even (m : ℕ) :
    (-((3 : ℤ_[2]).inv)).digit (2 * m) = 1 := by
  set x : ℤ_[2] := -((3 : ℤ_[2]).inv)
  have happr1 : x.appr 1 = 1 := by
    rw [← appr_mod_pow x (by decide : 1 ≤ 2), appr_two_neg_inv_three_two]; rfl
  have h := (digit_iterate_digitShift x (2 * m) 0).symm
  rwa [zero_add, iterate_two_mul_digitShift_neg_inv_three_two m, digit_zero, happr1] at h

/-- Odd-indexed $2$-adic digits of $-1/3 \in \mathbb{Z}_2$ equal $0$. -/
@[simp]
theorem neg_inv_three_two_digit_odd (m : ℕ) :
    (-((3 : ℤ_[2]).inv)).digit (2 * m + 1) = 0 := by
  set x : ℤ_[2] := -((3 : ℤ_[2]).inv)
  have happr1 : x.appr 1 = 1 := by
    rw [← appr_mod_pow x (by decide : 1 ≤ 2), appr_two_neg_inv_three_two]; rfl
  have hd1 : x.digit 1 = 0 := by rw [digit_def, appr_two_neg_inv_three_two, happr1]; rfl
  have h := (digit_iterate_digitShift x (2 * m) 1).symm
  rwa [add_comm 1 (2 * m), iterate_two_mul_digitShift_neg_inv_three_two m, hd1] at h

/-- The element $-1/3 \in \mathbb{Z}_2$ has purely periodic $2$-adic digits
($1, 0, 1, 0, \dots$). -/
theorem hasPurelyPeriodicDigits_neg_inv_three_two :
    (-((3 : ℤ_[2]).inv)).HasPurelyPeriodicDigits := by
  rw [hasPurelyPeriodicDigits_iff_iterate_digitShift]
  exact ⟨2, by omega, iterate_two_mul_digitShift_neg_inv_three_two 1⟩

/-- Any positive period $T \ge 1$ of the $2$-adic digit sequence of $-1/3 \in \mathbb{Z}_2$
satisfies $T \ge 2$, witnessing that $2$ is its minimal period and its digits are non-constant. -/
theorem minimal_period_neg_inv_three_two {T : ℕ} (hT : 1 ≤ T)
    (hper : ∀ n, (-((3 : ℤ_[2]).inv)).digit (n + T) = (-((3 : ℤ_[2]).inv)).digit n) :
    2 ≤ T := by
  by_contra hlt
  have h0 := hper 0
  rw [show T = 1 by omega, zero_add, neg_inv_three_two_digit_odd 0,
    neg_inv_three_two_digit_even 0] at h0
  omega

end DyadicRationalWitness

section FermatQuotient

variable {p : ℕ} [hp : Fact p.Prime]

private lemma dvd_pow_sub_one_of_unit (u : ℤ_[p]ˣ) :
    (p : ℤ_[p]) ∣ (u : ℤ_[p]) ^ (p - 1) - 1 := by
  rw [← toZMod_eq_zero_iff_dvd, map_sub, map_pow, map_one, sub_eq_zero]
  refine ZMod.pow_card_sub_one_eq_one ?_
  rw [ne_eq, toZMod_eq_zero_iff_dvd]
  exact irreducible_p.not_dvd_isUnit u.isUnit

/-- The $p$-adic Fermat quotient $q_p(u) = (u^{p-1} - 1) / p \in \mathbb{Z}_p$ of a $p$-adic unit
$u \in \mathbb{Z}_p^\times$. -/
noncomputable def fermatQuotient (u : ℤ_[p]ˣ) : ℤ_[p] :=
  divideByP p ((u : ℤ_[p]) ^ (p - 1) - 1)

/-- Definitional unfolding of `PadicInt.fermatQuotient`. -/
theorem fermatQuotient_def (u : ℤ_[p]ˣ) :
    fermatQuotient u = divideByP p ((u : ℤ_[p]) ^ (p - 1) - 1) := by rfl

/-- Defining relation $p\,q_p(u) = u^{p-1} - 1$ in $\mathbb{Z}_p$ for every $u \in
\mathbb{Z}_p^\times$. -/
@[simp, grind =]
theorem mul_fermatQuotient (u : ℤ_[p]ˣ) :
    (p : ℤ_[p]) * fermatQuotient u = (u : ℤ_[p]) ^ (p - 1) - 1 :=
  mul_divideByP p (dvd_pow_sub_one_of_unit u)

/-- The $p$-adic Fermat quotient $q_p : \mathbb{Z}_p^\times \to \mathbb{Z}_p$ is continuous. -/
theorem continuous_fermatQuotient : Continuous (fermatQuotient (p := p)) := by
  change Continuous (fun u : ℤ_[p]ˣ ↦ divideByP p ((u : ℤ_[p]) ^ (p - 1) - 1))
  exact (divideByP p).continuous.comp ((Units.continuous_val.pow (p - 1)).sub continuous_const)

/-- A $p$-adic unit $u \in \mathbb{Z}_p^\times$ is a $p$-adic Wieferich unit if $p \mid q_p(u)$ in
$\mathbb{Z}_p$. -/
def IsWieferichUnit (u : ℤ_[p]ˣ) : Prop :=
  (p : ℤ_[p]) ∣ fermatQuotient u

/-- Unfolding characterization of `PadicInt.IsWieferichUnit`. -/
@[simp, grind =]
theorem isWieferichUnit_iff {u : ℤ_[p]ˣ} :
    IsWieferichUnit u ↔ (p : ℤ_[p]) ∣ fermatQuotient u := by rfl

/-- A unit $u \in \mathbb{Z}_p^\times$ is a $p$-adic Wieferich unit if and only if
$p^2 \mid u^{p-1} - 1$ in $\mathbb{Z}_p$. -/
theorem isWieferichUnit_iff_sq_dvd {u : ℤ_[p]ˣ} :
    IsWieferichUnit u ↔ (p : ℤ_[p]) ^ 2 ∣ (u : ℤ_[p]) ^ (p - 1) - 1 := by
  rw [isWieferichUnit_iff, sq, ← mul_fermatQuotient u,
    mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hp.out.ne_zero)]

/-- Multiplicative-to-additive $1$-cocycle identity
$q_p(u v) = q_p(u) + q_p(v) + p\,q_p(u)\,q_p(v)$ in $\mathbb{Z}_p$. -/
theorem fermatQuotient_mul (u v : ℤ_[p]ˣ) :
    fermatQuotient (u * v) =
      fermatQuotient u + fermatQuotient v + (p : ℤ_[p]) * fermatQuotient u * fermatQuotient v := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℤ_[p]) ≠ 0)
  have hu : (u : ℤ_[p]) ^ (p - 1) = 1 + (p : ℤ_[p]) * fermatQuotient u := by
    linear_combination -(mul_fermatQuotient u)
  have hv : (v : ℤ_[p]) ^ (p - 1) = 1 + (p : ℤ_[p]) * fermatQuotient v := by
    linear_combination -(mul_fermatQuotient v)
  rw [mul_fermatQuotient, Units.val_mul, mul_pow, hu, hv]
  ring

/-- The $p$-adic Fermat quotient vanishes at $1 \in \mathbb{Z}_p^\times$. -/
@[simp, grind =]
theorem fermatQuotient_one : fermatQuotient (1 : ℤ_[p]ˣ) = 0 := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℤ_[p]) ≠ 0)
  rw [mul_fermatQuotient, Units.val_one, one_pow, sub_self, mul_zero]

/-- Inversion law $q_p(u^{-1}) = -u^{-(p-1)} q_p(u)$ for the $p$-adic Fermat quotient. -/
theorem fermatQuotient_inv (u : ℤ_[p]ˣ) :
    fermatQuotient u⁻¹ = -((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ (p - 1) * fermatQuotient u := by
  have h1 := fermatQuotient_mul u u⁻¹
  rw [mul_inv_cancel, fermatQuotient_one] at h1
  have hu : 1 + (p : ℤ_[p]) * fermatQuotient u = (u : ℤ_[p]) ^ (p - 1) := by
    linear_combination mul_fermatQuotient u
  have h2 : fermatQuotient u + (u : ℤ_[p]) ^ (p - 1) * fermatQuotient u⁻¹ = 0 := by
    calc fermatQuotient u + (u : ℤ_[p]) ^ (p - 1) * fermatQuotient u⁻¹
        = fermatQuotient u + (1 + (p : ℤ_[p]) * fermatQuotient u) * fermatQuotient u⁻¹ := by
          rw [← hu]
      _ = 0 := by linear_combination -h1
  have hinv : ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ (p - 1) * (u : ℤ_[p]) ^ (p - 1) = 1 := by
    rw [← mul_pow, Units.inv_mul, one_pow]
  calc fermatQuotient u⁻¹
      = ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ (p - 1) * ((u : ℤ_[p]) ^ (p - 1) * fermatQuotient u⁻¹) := by
        rw [← mul_assoc, hinv, one_mul]
    _ = -((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ (p - 1) * fermatQuotient u := by
        linear_combination ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ (p - 1) * h2

/-- Eisenstein's modulo-$p$ Fermat quotient $\overline{q}_p(u) \in \mathbb{Z}/p\mathbb{Z}$, obtained
by reducing $q_p(u)$ modulo $p\mathbb{Z}_p$. -/
noncomputable def fermatQuotientMod (u : ℤ_[p]ˣ) : ZMod p :=
  toZMod (fermatQuotient u)

/-- Definitional unfolding of `PadicInt.fermatQuotientMod`. -/
theorem fermatQuotientMod_def (u : ℤ_[p]ˣ) :
    fermatQuotientMod u = toZMod (fermatQuotient u) := by rfl

/-- Eisenstein's modulo-$p$ Fermat quotient vanishes at $1 \in \mathbb{Z}_p^\times$. -/
@[simp, grind =]
theorem fermatQuotientMod_one : fermatQuotientMod (1 : ℤ_[p]ˣ) = 0 := by
  simp [fermatQuotientMod_def]

/-- Eisenstein's logarithmic law modulo $p$:
$\overline{q}_p(u v) = \overline{q}_p(u) + \overline{q}_p(v)$ in $\mathbb{Z}/p\mathbb{Z}$. -/
@[simp, grind =]
theorem fermatQuotientMod_mul (u v : ℤ_[p]ˣ) :
    fermatQuotientMod (u * v) = fermatQuotientMod u + fermatQuotientMod v := by
  have hp0 : toZMod (p : ℤ_[p]) = 0 := (toZMod_eq_zero_iff_dvd _).mpr dvd_rfl
  rw [fermatQuotientMod_def, fermatQuotientMod_def, fermatQuotientMod_def, fermatQuotient_mul,
    map_add, map_add, map_mul, map_mul, hp0, zero_mul, zero_mul, add_zero]

/-- Bundled multiplicative-to-additive homomorphism $\mathbb{Z}_p^\times \to
\mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z})$ induced by Eisenstein's modulo-$p$ Fermat
quotient. -/
noncomputable def fermatQuotientModMulHom : ℤ_[p]ˣ →* Multiplicative (ZMod p) where
  toFun u := Multiplicative.ofAdd (fermatQuotientMod u)
  map_one' := by simp
  map_mul' u v := by simp [ofAdd_add]

/-- Evaluation of `PadicInt.fermatQuotientModMulHom` at a unit $u \in \mathbb{Z}_p^\times$. -/
@[simp, grind =]
theorem fermatQuotientModMulHom_apply (u : ℤ_[p]ˣ) :
    fermatQuotientModMulHom u = Multiplicative.ofAdd (fermatQuotientMod u) := by rfl

/-- Inversion law $\overline{q}_p(u^{-1}) = -\overline{q}_p(u)$ in $\mathbb{Z}/p\mathbb{Z}$. -/
@[simp, grind =]
theorem fermatQuotientMod_inv (u : ℤ_[p]ˣ) :
    fermatQuotientMod u⁻¹ = -fermatQuotientMod u :=
  congrArg Multiplicative.toAdd (map_inv fermatQuotientModMulHom u)

/-- Natural-number power law $\overline{q}_p(u^k) = k\,\overline{q}_p(u)$ in
$\mathbb{Z}/p\mathbb{Z}$. -/
@[simp, grind =]
theorem fermatQuotientMod_pow (u : ℤ_[p]ˣ) (k : ℕ) :
    fermatQuotientMod (u ^ k) = k • fermatQuotientMod u :=
  congrArg Multiplicative.toAdd (map_pow fermatQuotientModMulHom u k)

/-- Integer power law $\overline{q}_p(u^k) = k\,\overline{q}_p(u)$ in $\mathbb{Z}/p\mathbb{Z}$ for
all $k \in \mathbb{Z}$. -/
@[simp, grind =]
theorem fermatQuotientMod_zpow (u : ℤ_[p]ˣ) (k : ℤ) :
    fermatQuotientMod (u ^ k) = k • fermatQuotientMod u :=
  congrArg Multiplicative.toAdd (map_zpow fermatQuotientModMulHom u k)

/-- The $p$-adic Fermat quotient $q_p(u)$ vanishes iff $u^{p-1} = 1$ in $\mathbb{Z}_p$. -/
theorem fermatQuotient_eq_zero_iff_pow_eq_one {u : ℤ_[p]ˣ} :
    fermatQuotient u = 0 ↔ (u : ℤ_[p]) ^ (p - 1) = 1 := by
  rw [← mul_right_inj' (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℤ_[p]) ≠ 0),
    mul_fermatQuotient, mul_zero, sub_eq_zero]

/-- The $p$-adic Fermat quotient $q_p(u)$ vanishes if and only if $u$ lies in the Teichm\"uller
subgroup $\mu_{p-1}(\mathbb{Z}_p)$ of $(p - 1)$-st roots of unity. -/
theorem fermatQuotient_eq_zero_iff_mem_rootsOfUnity {u : ℤ_[p]ˣ} :
    fermatQuotient u = 0 ↔ u ∈ rootsOfUnity (p - 1) ℤ_[p] := by
  let _ : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt hp.out.one_lt⟩
  rw [fermatQuotient_eq_zero_iff_pow_eq_one, mem_rootsOfUnity, Units.ext_iff,
    Units.val_pow_eq_pow_val, Units.val_one]

variable (p) in
/-- The subgroup $W_p \le \mathbb{Z}_p^\times$ of $p$-adic Wieferich units, defined as the kernel
of Eisenstein's homomorphism $\overline{q}_p$. -/
noncomputable def wieferichSubgroup : Subgroup ℤ_[p]ˣ :=
  fermatQuotientModMulHom.ker

variable (p) in
/-- Definitional identification of `PadicInt.wieferichSubgroup` as the kernel of
`PadicInt.fermatQuotientModMulHom`. -/
theorem wieferichSubgroup_eq_ker :
    wieferichSubgroup p = fermatQuotientModMulHom.ker := by rfl

/-- Membership in `PadicInt.wieferichSubgroup p` is equivalent to `PadicInt.IsWieferichUnit`. -/
@[simp, grind =]
theorem mem_wieferichSubgroup_iff {u : ℤ_[p]ˣ} :
    u ∈ wieferichSubgroup p ↔ IsWieferichUnit u := by
  rw [wieferichSubgroup_eq_ker, MonoidHom.mem_ker, fermatQuotientModMulHom_apply, ofAdd_eq_one,
    fermatQuotientMod_def, toZMod_eq_zero_iff_dvd, isWieferichUnit_iff]

variable (p) in
/-- The subgroup $W_p$ of $p$-adic Wieferich units is open in $\mathbb{Z}_p^\times$. -/
theorem isOpen_wieferichSubgroup : IsOpen (wieferichSubgroup p : Set ℤ_[p]ˣ) := by
  have hset : (wieferichSubgroup p : Set ℤ_[p]ˣ) = fermatQuotientMod ⁻¹' {0} := by
    ext u
    simp [mem_wieferichSubgroup_iff, isWieferichUnit_iff, fermatQuotientMod_def,
      toZMod_eq_zero_iff_dvd]
  rw [hset]
  exact (isOpen_discrete {0}).preimage (continuous_toZMod.comp continuous_fermatQuotient)

/-- Principal-unit characterization of the Wieferich subgroup:
$u \in W_p \iff u^{p-1} \in 1 + p^2 \mathbb{Z}_p$. -/
theorem mem_wieferichSubgroup_iff_pow_mem_unitsPrincipal {u : ℤ_[p]ˣ} :
    u ∈ wieferichSubgroup p ↔ u ^ (p - 1) ∈ TauCeti.unitsPrincipal p 2 := by
  rw [mem_wieferichSubgroup_iff, isWieferichUnit_iff_sq_dvd, TauCeti.mem_unitsPrincipal_iff,
    Units.val_pow_eq_pow_val]

variable (p) in
/-- Every level-$2$ principal unit in $1 + p^2 \mathbb{Z}_p$ is a $p$-adic Wieferich unit. -/
theorem unitsPrincipal_two_le_wieferichSubgroup :
    TauCeti.unitsPrincipal p 2 ≤ wieferichSubgroup p := fun _ hu ↦
  mem_wieferichSubgroup_iff_pow_mem_unitsPrincipal.mpr
    ((TauCeti.unitsPrincipal p 2).pow_mem hu (p - 1))

variable (p) in
/-- Every Teichm\"uller representative in $\mu_{p-1}(\mathbb{Z}_p)$ is a $p$-adic Wieferich unit. -/
theorem rootsOfUnity_le_wieferichSubgroup :
    rootsOfUnity (p - 1) ℤ_[p] ≤ wieferichSubgroup p := fun _ hu ↦ by
  rw [mem_wieferichSubgroup_iff, isWieferichUnit_iff,
    fermatQuotient_eq_zero_iff_mem_rootsOfUnity.mpr hu]
  exact dvd_zero _

/-- The identity unit $1 \in \mathbb{Z}_p^\times$ belongs to the Wieferich subgroup $W_p$. -/
theorem one_mem_wieferichSubgroup : (1 : ℤ_[p]ˣ) ∈ wieferichSubgroup p :=
  (wieferichSubgroup p).one_mem

/-- For every prime $p$, the principal unit $1 + p \in \mathbb{Z}_p^\times$ does not belong to the
Wieferich subgroup $W_p$. -/
theorem one_add_p_notMem_wieferichSubgroup {u : ℤ_[p]ˣ} (hu : (u : ℤ_[p]) = 1 + p) :
    u ∉ wieferichSubgroup p := by
  rw [mem_wieferichSubgroup_iff_pow_mem_unitsPrincipal, TauCeti.mem_unitsPrincipal_iff,
    Units.val_pow_eq_pow_val, hu]
  intro hdvd
  have hexp : ∀ n : ℕ, ∃ z : ℤ_[p],
      (1 + (p : ℤ_[p])) ^ n = 1 + (n : ℤ_[p]) * p + (p : ℤ_[p]) ^ 2 * z := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ihn =>
      obtain ⟨z, hz⟩ := ihn
      exact ⟨(n : ℤ_[p]) + z + (p : ℤ_[p]) * z, by rw [pow_succ, hz]; push_cast; ring⟩
  obtain ⟨z, hz⟩ := hexp (p - 1)
  have hsub : (1 + (p : ℤ_[p])) ^ (p - 1) - 1 =
      ((p - 1 : ℕ) : ℤ_[p]) * p + (p : ℤ_[p]) ^ 2 * z := by linear_combination hz
  rw [hsub] at hdvd
  have hdvd1 : (p : ℤ_[p]) ^ 2 ∣ ((p - 1 : ℕ) : ℤ_[p]) * p :=
    (dvd_add_left (dvd_mul_right _ _)).mp hdvd
  rw [sq, mul_comm ((p - 1 : ℕ) : ℤ_[p]),
    mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hp.out.ne_zero)] at hdvd1
  have hdvd_nat : p ∣ p - 1 := by
    simpa using (pow_p_dvd_natCast_iff (p := p) 1 (p - 1)).mp (by simpa using hdvd1)
  exact Nat.not_dvd_of_pos_of_lt
    (Nat.sub_pos_of_lt hp.out.one_lt) (Nat.sub_lt hp.out.pos one_pos) hdvd_nat

/-- Explicit non-Wieferich unit witness: there exists a principal unit $u \in \mathbb{Z}_p^\times$
with underlying value $1 + p$ satisfying $\neg\,\mathrm{IsWieferichUnit}(u)$. -/
theorem exists_one_add_p_not_isWieferichUnit :
    ∃ u : ℤ_[p]ˣ, (u : ℤ_[p]) = 1 + p ∧ ¬ IsWieferichUnit u := by
  obtain ⟨u, hu⟩ := isUnit_one_add_of_dvd (dvd_refl (p : ℤ_[p]))
  exact ⟨u, hu, mt mem_wieferichSubgroup_iff.mpr (one_add_p_notMem_wieferichSubgroup hu)⟩

end FermatQuotient

end PadicInt
