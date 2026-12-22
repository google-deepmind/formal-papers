/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ArithmeticFunction.PowerFree
public import PaperLib.NumberTheory.LSeries.Classical

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.Positivity

/-!
# $k$-Free Indicator, Counting Remainder, and Dirichlet Series

This module develops the general $k$-free arithmetic indicator $\mu^{(k)}$ on top of
`PaperLib.NumberTheory.ArithmeticFunction.PowerFree` (`Nat.IsKFree` and `Nat.kFreeCount`), its
Möbius divisor-power representation, its Dirichlet series $\zeta(s)/\zeta(ks)$ and iterated
derivatives, the averaged step counting function $Q_k^{\mathrm{avg}}(x)$ and remainder
$f_k(x) = Q_k(x) - x/\Re(\zeta(k))$, the density asymptotic $Q_k(x) \sim x/\Re(\zeta(k))$, and the
open $k$-free counting error conjecture. All results are proved unconditionally under standard Lean
axioms.

## Main definitions

- `PaperLib.ArithmeticFunction.powerFreeInd`: the computable $k$-free indicator
  $\mu^{(k)} \in \mathcal{A}(\mathbb{N})$ built directly on `Nat.IsKFree`.
- `PaperLib.ArithmeticFunction.isPowInd`: indicator of positive $k$-th powers in
  `ArithmeticFunction ℕ`.
- `PaperLib.Nat.powerFreeCountingAvg`, `PaperLib.Nat.powerFreeError`: averaged step counting
  function $Q_k^{\mathrm{avg}}(x)$ and remainder $f_k(x) = Q_k(x) - x / \Re(\zeta(k))$.
- `PaperLib.Nat.PowerFreeErrorConjecture`: open conjecture
  $f_k(x) = O_\varepsilon(x^{1/(2k) + \varepsilon})$.

## Main results

- `PaperLib.ArithmeticFunction.powerFreeInd_two_eq_sqfree`: specialization
  $\mu^{(2)} = \mathrm{sqfree}$.
- `PaperLib.ArithmeticFunction.powerFreeInd_eq_sum_moebius`: Möbius representation
  $\mu^{(k)}(n) = \sum_{d^k \mid n} \mu(d)$ for $k \ge 1$ and $n \ge 1$.
- `PaperLib.ArithmeticFunction.isMultiplicative_powerFreeInd`: multiplicativity of $\mu^{(k)}$.
- `PaperLib.ArithmeticFunction.LSeries_powerFreeInd`,
  `PaperLib.ArithmeticFunction.abscissaOfAbsConv_powerFreeInd`: Dirichlet series identity
  $\sum_{n=1}^{\infty} \mu^{(k)}(n) n^{-s} = \zeta(s)/\zeta(ks)$ for $\Re(s) > 1$ and abscissa
  of absolute convergence $1$.
- `PaperLib.ArithmeticFunction.iteratedDeriv_zeta_div_zeta_mul`: $m$-th derivative identity
  $(-1)^m (\zeta(s)/\zeta(ks))^{(m)} = \sum_{n=1}^{\infty} \mu^{(k)}(n) \log^m(n) n^{-s}$.
- `PaperLib.Nat.cast_kFreeCount_eq_sum_powerFreeInd`: bridge
  $(Q_k(x) : \mathbb{R}) = \sum_{n=1}^{\lfloor x \rfloor} \mu^{(k)}(n)$.
- `PaperLib.Nat.abs_powerFreeError_le`, `PaperLib.Nat.isBigO_powerFreeError`,
  `PaperLib.Nat.tendsto_kFreeCount_div`, `PaperLib.Nat.isEquivalent_kFreeCount`: $O(x^{1/k})$
  remainder bound and density asymptotic derived from `Nat.abs_kFreeCount_sub_le` and
  `Nat.isBigO_kFreeCount_sub`.

## References

- T. M. Apostol, *Introduction to Analytic Number Theory*, Springer-Verlag, New York (1976),
  doi:10.1007/978-3-662-28579-4.
- S. W. Graham, *The distribution of squarefree numbers*, J. London Math. Soc. (2) **24** (1981),
  54–64, doi:10.1112/jlms/s2-24.1.54.
- L. Mirsky, *Note on an asymptotic formula connected with $r$-free integers*, Quart. J. Math.
  Oxford Ser. **18** (1947), 178–182, doi:10.1093/qmath/os-18.1.178.
- H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*, Cambridge
  University Press (2006), doi:10.1017/cbo9780511618314.
- M. J. Mossinghoff, T. Oliveira e Silva, and T. S. Trudgian, *The distribution of $k$-free
  numbers*, Math. Comp. **90** (2021), 907–929, doi:10.1090/mcom/3581.
* Artur Kawalec, *On the series expansion of k-free Dirichlet series and its analytical
  continuation*, arXiv:2603.22775 (2026) (source licensed under CC BY 4.0).

## Tags

arithmetic function, k-free integers, Dirichlet series, Riemann zeta function, Möbius function
-/

public section

namespace PaperLib

open Filter Finset Nat
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta LSeries.notation Topology

namespace ArithmeticFunction

open _root_.ArithmeticFunction

/-! ### The $k$-free indicator function -/

/-- The $k$-free indicator function $\mu^{(k)} \in \mathcal{A}(\mathbb{N})$, returning $1$
if `Nat.IsKFree k n` and $0$ otherwise. -/
def powerFreeInd (k : ℕ) : _root_.ArithmeticFunction ℕ :=
  ⟨fun n ↦ if _root_.Nat.IsKFree k n then 1 else 0,
    ite_eq_right_iff.mpr fun h ↦ (_root_.Nat.not_isKFree_zero_right k h).elim⟩

/-- Pointwise evaluation formula for `PaperLib.ArithmeticFunction.powerFreeInd`. -/
theorem powerFreeInd_def (k n : ℕ) :
    powerFreeInd k n = if _root_.Nat.IsKFree k n then 1 else 0 := by
  rfl

/-- Pointwise evaluation of `PaperLib.ArithmeticFunction.powerFreeInd` on a $k$-free integer. -/
theorem powerFreeInd_apply_of_isKFree {k n : ℕ} (h : _root_.Nat.IsKFree k n) :
    powerFreeInd k n = 1 := by
  rw [powerFreeInd_def]
  exact ite_eq_left_iff.mpr fun hn ↦ (hn h).elim

/-- Pointwise evaluation of `PaperLib.ArithmeticFunction.powerFreeInd` on a non-$k$-free integer. -/
theorem powerFreeInd_apply_of_not_isKFree {k n : ℕ} (h : ¬ _root_.Nat.IsKFree k n) :
    powerFreeInd k n = 0 := by
  rw [powerFreeInd_def]
  exact ite_eq_right_iff.mpr fun hn ↦ (h hn).elim

@[simp]
theorem powerFreeInd_zero_left (n : ℕ) : powerFreeInd 0 n = 0 :=
  powerFreeInd_apply_of_not_isKFree (_root_.Nat.not_isKFree_zero_left n)

@[simp]
theorem powerFreeInd_one_right {k : ℕ} (hk : 1 ≤ k) : powerFreeInd k 1 = 1 :=
  powerFreeInd_apply_of_isKFree (_root_.Nat.isKFree_one_right hk)

theorem powerFreeInd_le_one (k n : ℕ) : powerFreeInd k n ≤ 1 := by
  by_cases h : _root_.Nat.IsKFree k n
  · rw [powerFreeInd_apply_of_isKFree h]
  · rw [powerFreeInd_apply_of_not_isKFree h]; exact zero_le_one

theorem powerFreeInd_eq_one_iff {k n : ℕ} :
    powerFreeInd k n = 1 ↔ _root_.Nat.IsKFree k n := by
  by_cases h : _root_.Nat.IsKFree k n
  · rw [powerFreeInd_apply_of_isKFree h]; exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · rw [powerFreeInd_apply_of_not_isKFree h]
    exact ⟨fun h0 ↦ absurd h0 (by norm_num), fun hn ↦ (h hn).elim⟩

theorem powerFreeInd_eq_zero_iff {k n : ℕ} :
    powerFreeInd k n = 0 ↔ ¬ _root_.Nat.IsKFree k n := by
  by_cases h : _root_.Nat.IsKFree k n
  · rw [powerFreeInd_apply_of_isKFree h]
    exact ⟨fun h0 ↦ absurd h0 (by norm_num), fun hn ↦ (hn h).elim⟩
  · rw [powerFreeInd_apply_of_not_isKFree h]; exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

theorem powerFreeInd_one_left : powerFreeInd 1 = (1 : _root_.ArithmeticFunction ℕ) := by
  ext n
  by_cases h : n = 1
  · subst h; simp
  · have hnp : ¬ _root_.Nat.IsKFree 1 n := by rwa [_root_.Nat.isKFree_one_left_iff]
    rw [powerFreeInd_apply_of_not_isKFree hnp, _root_.ArithmeticFunction.one_apply,
      ite_eq_right_iff.mpr fun hn ↦ (h hn).elim]

/-- For $k = 2$, the $2$-free indicator coincides with `ArithmeticFunction.sqfree`. -/
theorem powerFreeInd_two_eq_sqfree : powerFreeInd 2 = _root_.ArithmeticFunction.sqfree := by
  ext n
  simp only [powerFreeInd_def, _root_.ArithmeticFunction.sqfree_eq_ite_squarefree,
    _root_.Nat.isKFree_two_iff_squarefree]

/-- For $k = 2$, the integer cast of $\mu^{(2)}(n)$ equals $\mu(n)^2$. -/
theorem intCast_powerFreeInd_two (n : ℕ) : (powerFreeInd 2 n : ℤ) = μ n ^ 2 := by
  rw [powerFreeInd_two_eq_sqfree, _root_.ArithmeticFunction.intCast_sqfree_apply]

/-- For $k = 2$, the integer cast of $\mu^{(2)}(n)$ equals $|\mu(n)|$. -/
theorem intCast_powerFreeInd_two_eq_abs_moebius (n : ℕ) : (powerFreeInd 2 n : ℤ) = |μ n| := by
  rw [intCast_powerFreeInd_two, _root_.ArithmeticFunction.moebius_sq,
    _root_.ArithmeticFunction.abs_moebius]

/-- Prime-power evaluation of $\mu^{(k)}$: $\mu^{(k)}(p^e) = 1$ for $e < k$ and $0$ for
$k \le e$. -/
theorem powerFreeInd_apply_prime_pow {k p e : ℕ} (hp : p.Prime) :
    powerFreeInd k (p ^ e) = if e < k then 1 else 0 := by
  by_cases h : e < k
  · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim), powerFreeInd_eq_one_iff,
      _root_.Nat.isKFree_iff]
    intro q hq hdvd
    have hqp : q ∣ p := hq.dvd_of_dvd_pow ((dvd_pow_self q (by omega : k ≠ 0)).trans hdvd)
    have hqeq : q = p := (_root_.Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
    subst hqeq
    have hkle : k ≤ e := (_root_.Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
    omega
  · rw [ite_eq_right_iff.mpr (fun hl ↦ (h hl).elim), powerFreeInd_eq_zero_iff,
      _root_.Nat.isKFree_iff]
    push Not
    exact ⟨p, hp, _root_.Nat.pow_dvd_pow p (_root_.Nat.le_of_not_lt h)⟩

/-- For $k \ge 2$ and any prime $p$, $\mu^{(k)}(p) = 1$. -/
theorem powerFreeInd_apply_prime {k p : ℕ} (hk : 2 ≤ k) (hp : p.Prime) :
    powerFreeInd k p = 1 := by
  simpa [show 1 < k by omega] using powerFreeInd_apply_prime_pow (k := k) (e := 1) hp

/-- For $k \ge 1$, the $k$-free indicator $\mu^{(k)}$ is multiplicative. -/
@[arith_mult]
theorem isMultiplicative_powerFreeInd {k : ℕ} (hk : 1 ≤ k) :
    (powerFreeInd k).IsMultiplicative := by
  refine ⟨powerFreeInd_one_right hk, fun {a b} hab ↦ ?_⟩
  by_cases h : _root_.Nat.IsKFree k (a * b)
  · have ha : _root_.Nat.IsKFree k a := h.of_dvd (dvd_mul_right a b)
    have hb : _root_.Nat.IsKFree k b := h.of_dvd (dvd_mul_left b a)
    rw [powerFreeInd_apply_of_isKFree h, powerFreeInd_apply_of_isKFree ha,
      powerFreeInd_apply_of_isKFree hb, mul_one]
  · rw [powerFreeInd_apply_of_not_isKFree h]
    by_cases ha0 : a = 0
    · simp [ha0]
    by_cases hb0 : b = 0
    · simp [hb0]
    rw [_root_.Nat.isKFree_iff] at h
    push Not at h
    obtain ⟨p, hp, hdvd⟩ := h
    have hcop : _root_.Nat.Coprime (p ^ k) a ∨ _root_.Nat.Coprime (p ^ k) b := by
      by_cases hpa : p ∣ a
      · right
        exact (hp.coprime_iff_not_dvd.mpr fun hpb ↦
          hp.not_dvd_one (hab ▸ _root_.Nat.dvd_gcd hpa hpb)).pow_left k
      · left
        exact (hp.coprime_iff_not_dvd.mpr hpa).pow_left k
    rcases hcop with hca | hcb
    · have hpb : p ^ k ∣ b := hca.dvd_of_dvd_mul_left hdvd
      have hnb : ¬ _root_.Nat.IsKFree k b := fun hb ↦ _root_.Nat.isKFree_iff.mp hb p hp hpb
      rw [powerFreeInd_apply_of_not_isKFree hnb, mul_zero]
    · have hpa : p ^ k ∣ a := hcb.dvd_of_dvd_mul_right hdvd
      have hna : ¬ _root_.Nat.IsKFree k a := fun ha ↦ _root_.Nat.isKFree_iff.mp ha p hp hpa
      rw [powerFreeInd_apply_of_not_isKFree hna, zero_mul]

/-- Möbius divisor-power representation: for $k \ge 1$ and $n \ge 1$,
$\mu^{(k)}(n) = \sum_{d \mid n,\, d^k \mid n} \mu(d)$. -/
theorem powerFreeInd_eq_sum_moebius {k n : ℕ} (hk : 1 ≤ k) (hn : n ≠ 0) :
    (powerFreeInd k n : ℤ) = ∑ d ∈ n.divisors.filter (fun d ↦ d ^ k ∣ n), μ d := by
  rw [Finset.sum_filter,
    _root_.Nat.sum_divisors_ite_pow_dvd_moebius hk (_root_.Nat.pos_of_ne_zero hn),
    powerFreeInd_def]
  split_ifs <;> simp

/-- Indicator function of positive $k$-th powers in `ArithmeticFunction ℕ`. -/
noncomputable def isPowInd (k : ℕ) : _root_.ArithmeticFunction ℕ := by
  classical
  exact ⟨fun n ↦ if n ≠ 0 ∧ ∃ d : ℕ, d ^ k = n then 1 else 0, by simp⟩

/-- Evaluation of `PaperLib.ArithmeticFunction.isPowInd` on a positive $k$-th power. -/
theorem isPowInd_apply_of_exists {k n : ℕ} (hn : n ≠ 0) (h : ∃ d : ℕ, d ^ k = n) :
    isPowInd k n = 1 := by
  classical
  change (if n ≠ 0 ∧ ∃ d : ℕ, d ^ k = n then 1 else 0) = 1
  exact ite_eq_left_iff.mpr fun hnot ↦ (hnot ⟨hn, h⟩).elim

/-- Evaluation of `PaperLib.ArithmeticFunction.isPowInd` off positive $k$-th powers. -/
theorem isPowInd_apply_of_not_exists {k n : ℕ} (h : ¬ (n ≠ 0 ∧ ∃ d : ℕ, d ^ k = n)) :
    isPowInd k n = 0 := by
  classical
  change (if n ≠ 0 ∧ ∃ d : ℕ, d ^ k = n then 1 else 0) = 0
  exact ite_eq_right_iff.mpr fun hex ↦ (h hex).elim

/-- Characterization of when `PaperLib.ArithmeticFunction.isPowInd k n = 1`. -/
theorem isPowInd_eq_one_iff {k n : ℕ} :
    isPowInd k n = 1 ↔ n ≠ 0 ∧ ∃ d : ℕ, d ^ k = n := by
  by_cases h : n ≠ 0 ∧ ∃ d : ℕ, d ^ k = n
  · simp [isPowInd_apply_of_exists h.1 h.2, h]
  · simp [isPowInd_apply_of_not_exists h, h]

/-- Characterization of when `PaperLib.ArithmeticFunction.isPowInd k n = 0`. -/
theorem isPowInd_eq_zero_iff {k n : ℕ} :
    isPowInd k n = 0 ↔ ¬ (n ≠ 0 ∧ ∃ d : ℕ, d ^ k = n) := by
  by_cases h : n ≠ 0 ∧ ∃ d : ℕ, d ^ k = n
  · simp [isPowInd_apply_of_exists h.1 h.2, h]
  · simp [isPowInd_apply_of_not_exists h, h]

/-- For $k \ge 1$, the Dirichlet convolution $\mu^{(k)} * \mathbf{1}_k$ equals $\zeta = 1$. -/
theorem powerFreeInd_mul_isPowInd {k : ℕ} (hk : 1 ≤ k) :
    powerFreeInd k * isPowInd k = (ζ : _root_.ArithmeticFunction ℕ) := by
  ext n
  by_cases hn : n = 0
  · simp [hn]
  rw [_root_.ArithmeticFunction.zeta_apply]
  simp only [hn, ↓reduceIte, _root_.ArithmeticFunction.mul_apply]
  obtain ⟨⟨m, r⟩, ⟨hm, hr, hmr⟩, huniq⟩ := _root_.Nat.existsUnique_pow_mul_isKFree hk hn
  have hmem : (r, m ^ k) ∈ n.divisorsAntidiagonal := by
    rw [_root_.Nat.mem_divisorsAntidiagonal]
    exact ⟨by rw [mul_comm, ← hmr], hn⟩
  rw [Finset.sum_eq_single (r, m ^ k)]
  · rw [powerFreeInd_apply_of_isKFree hr,
      isPowInd_apply_of_exists (pow_ne_zero k hm.ne') ⟨m, rfl⟩, mul_one]
  · rintro ⟨a, b⟩ hab hne
    rw [_root_.Nat.mem_divisorsAntidiagonal] at hab
    by_cases ha : _root_.Nat.IsKFree k a
    · by_cases hb : b ≠ 0 ∧ ∃ d : ℕ, d ^ k = b
      · obtain ⟨hb0, d, rfl⟩ := hb
        have hd_pos : 0 < d := by
          rcases _root_.Nat.eq_zero_or_pos d with rfl | hd
          · exfalso; exact hb0 (zero_pow (by omega : k ≠ 0))
          · exact hd
        have heq : (d, a) = (m, r) :=
          huniq (d, a) ⟨hd_pos, ha, by rw [mul_comm, hab.1]⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact (hne rfl).elim
      · rw [isPowInd_apply_of_not_exists hb, mul_zero]
    · rw [powerFreeInd_apply_of_not_isKFree ha, zero_mul]
  · intro hnot; exact (hnot hmem).elim

/-! ### Dirichlet series of $\mu^{(k)}$ and its derivatives -/

private lemma term_isPowInd_eq_zero_of_notMem_range {k n : ℕ} (s : ℂ)
    (hn : n ∉ Set.range (fun d : ℕ ↦ d ^ k)) :
    LSeries.term ↗(isPowInd k) s n = 0 := by
  have h0 : isPowInd k n = 0 :=
    isPowInd_apply_of_not_exists fun ⟨_, d, hd⟩ ↦ hn ⟨d, hd⟩
  simp [LSeries.term, h0]

private lemma term_isPowInd_pow {k d : ℕ} (hk : 1 ≤ k) (s : ℂ) :
    LSeries.term ↗(isPowInd k) s (d ^ k) = LSeries.term 1 ((k : ℂ) * s) d := by
  by_cases hd : d = 0
  · subst hd
    simp [zero_pow (by omega : k ≠ 0)]
  · have hdk : d ^ k ≠ 0 := pow_ne_zero k hd
    have hind : isPowInd k (d ^ k) = 1 := isPowInd_apply_of_exists hdk ⟨d, rfl⟩
    simp only [LSeries.term, hdk, hd, ↓reduceIte, Pi.one_apply, _root_.Nat.cast_one, one_div, hind]
    congr 1
    have harg : (d : ℂ).arg = 0 := by
      rw [← Complex.ofReal_natCast]
      exact Complex.arg_ofReal_of_nonneg (_root_.Nat.cast_nonneg d)
    have him : (Complex.log (d : ℂ) * (k : ℂ)).im = 0 := by
      simp [Complex.mul_im, Complex.log_im, harg]
    rw [_root_.Nat.cast_pow, ← Complex.cpow_natCast, ← Complex.cpow_mul]
    · rw [him]; exact neg_lt_zero.mpr Real.pi_pos
    · rw [him]; exact Real.pi_pos.le

/-- For $k \ge 1$ and $\Re(s) > 1/k$, the Dirichlet series of $\mathbf{1}_k$ converges
absolutely. -/
theorem LSeriesSummable_isPowInd {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : 1 / (k : ℝ) < s.re) :
    LSeriesSummable ↗(isPowInd k) s := by
  have hks : 1 < ((k : ℂ) * s).re := by
    rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    have hkpos : (0 : ℝ) < k := _root_.Nat.cast_pos.mpr hk
    exact (div_lt_iff₀' hkpos).mp hs
  have hζ : LSeriesSummable 1 ((k : ℂ) * s) := LSeriesSummable_one_iff.mpr hks
  have h_inj : Function.Injective (fun d : ℕ ↦ d ^ k) :=
    _root_.Nat.pow_left_injective (by omega : k ≠ 0)
  rw [LSeriesSummable,
    ← h_inj.summable_iff (fun _ hn ↦ term_isPowInd_eq_zero_of_notMem_range s hn),
    Function.comp_def]
  simp_rw [term_isPowInd_pow hk s]
  exact hζ

/-- For $k \ge 1$ and $\Re(s) > 1/k$, $L(\mathbf{1}_k, s) = \zeta(ks)$. -/
theorem LSeries_isPowInd {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : 1 / (k : ℝ) < s.re) :
    LSeries ↗(isPowInd k) s = riemannZeta ((k : ℂ) * s) := by
  have hks : 1 < ((k : ℂ) * s).re := by
    rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    have hkpos : (0 : ℝ) < k := _root_.Nat.cast_pos.mpr hk
    exact (div_lt_iff₀' hkpos).mp hs
  have h_inj : Function.Injective (fun d : ℕ ↦ d ^ k) :=
    _root_.Nat.pow_left_injective (by omega : k ≠ 0)
  have hsupp : Function.support (LSeries.term ↗(isPowInd k) s) ⊆
      Set.range (fun d : ℕ ↦ d ^ k) :=
    fun _ hn ↦ by_contra fun hnr ↦ hn (term_isPowInd_eq_zero_of_notMem_range s hnr)
  rw [LSeries, ← h_inj.tsum_eq hsupp]
  simp_rw [term_isPowInd_pow hk s]
  exact LSeries_one_eq_riemannZeta hks

/-- For $k \ge 2$, the Dirichlet series of $\mu^{(k)}$ converges absolutely iff $\Re(s) > 1$. -/
theorem LSeriesSummable_powerFreeInd_iff {k : ℕ} (hk : 2 ≤ k) {s : ℂ} :
    LSeriesSummable ↗(powerFreeInd k) s ↔ 1 < s.re := by
  constructor
  · intro hs
    by_contra hle
    push Not at hle
    have h2 : LSeriesSummable ↗_root_.ArithmeticFunction.sqfree s := by
      refine Summable.of_norm_bounded hs.norm fun n ↦ ?_
      rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
      split_ifs
      · rfl
      · refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (_root_.Nat.cast_nonneg _) _)
        rw [← powerFreeInd_two_eq_sqfree, Complex.norm_natCast, Complex.norm_natCast]
        by_cases hpf2 : _root_.Nat.IsKFree 2 n
        · have hpfk : _root_.Nat.IsKFree k n := hpf2.mono hk
          rw [powerFreeInd_apply_of_isKFree hpf2, powerFreeInd_apply_of_isKFree hpfk]
        · rw [powerFreeInd_apply_of_not_isKFree hpf2]
          simp
    exact hle.not_gt (_root_.ArithmeticFunction.LSeriesSummable_sqfree_iff.mp h2)
  · intro hs
    refine Summable.of_norm_bounded (LSeriesSummable_one_iff.mpr hs).norm fun n ↦ ?_
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
    split_ifs
    · rfl
    · refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (_root_.Nat.cast_nonneg _) _)
      have hle : (powerFreeInd k n : ℝ) ≤ 1 := by exact_mod_cast powerFreeInd_le_one k n
      simpa [Complex.norm_natCast] using hle

/-- For $k \ge 2$, the abscissa of absolute convergence of $\mu^{(k)}$ is $1$. -/
theorem abscissaOfAbsConv_powerFreeInd {k : ℕ} (hk : 2 ≤ k) :
    LSeries.abscissaOfAbsConv ↗(powerFreeInd k) = 1 := by
  simpa only [LSeries.abscissaOfAbsConv, LSeriesSummable_powerFreeInd_iff hk,
    Complex.ofReal_re, Set.Ioi_def, EReal.image_coe_Ioi, EReal.coe_one] using
    csInf_Ioo (EReal.coe_lt_top (1 : ℝ))

/-- For $k \ge 2$ and $\Re(s) > 1$,
$\sum_{n=1}^{\infty} \mu^{(k)}(n) n^{-s} = \zeta(s)/\zeta(ks)$. -/
theorem LSeries_powerFreeInd {k : ℕ} (hk : 2 ≤ k) {s : ℂ} (hs : 1 < s.re) :
    LSeries ↗(powerFreeInd k) s = riemannZeta s / riemannZeta ((k : ℂ) * s) := by
  have hk1 : 1 ≤ k := by omega
  have h1k : 1 / (k : ℝ) < s.re := by
    have hkpos : (0 : ℝ) < k := _root_.Nat.cast_pos.mpr hk1
    have hle : 1 / (k : ℝ) ≤ 1 := (div_le_one hkpos).mpr (by exact_mod_cast hk1)
    linarith
  have hsum1 : LSeriesSummable ↗(powerFreeInd k) s :=
    (LSeriesSummable_powerFreeInd_iff hk).mpr hs
  have hsum2 : LSeriesSummable ↗(isPowInd k) s := LSeriesSummable_isPowInd hk1 h1k
  have hconv := _root_.ArithmeticFunction.LSeries_mul'
    (f := (powerFreeInd k : _root_.ArithmeticFunction ℂ))
    (g := (isPowInd k : _root_.ArithmeticFunction ℂ)) hsum1 hsum2
  rw [← _root_.ArithmeticFunction.natCoe_mul, powerFreeInd_mul_isPowInd hk1] at hconv
  have hpow : LSeries (isPowInd k : _root_.ArithmeticFunction ℂ) s =
      riemannZeta ((k : ℂ) * s) :=
    LSeries_isPowInd hk1 h1k
  have hζ : LSeries (ζ : _root_.ArithmeticFunction ℂ) s = riemannZeta s := by
    have hcongr : LSeries (ζ : _root_.ArithmeticFunction ℂ) s = LSeries 1 s :=
      LSeries_congr (fun {n} hn ↦ by simp [_root_.ArithmeticFunction.zeta_apply, hn]) s
    rw [hcongr, LSeries_one_eq_riemannZeta hs]
  rw [hpow, hζ] at hconv
  have hks : 1 < ((k : ℂ) * s).re := by
    rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    have h2 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    nlinarith
  have hne : riemannZeta ((k : ℂ) * s) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hks
  exact eq_div_of_mul_eq hne hconv.symm

/-- Termwise $m$-th derivative of $\zeta(s)/\zeta(ks)$ for $\Re(s) > 1$:
$(-1)^m (\zeta(s)/\zeta(ks))^{(m)} = \sum_{n=1}^{\infty} \mu^{(k)}(n) \log^m(n) n^{-s}$. -/
theorem iteratedDeriv_zeta_div_zeta_mul {k : ℕ} (hk : 2 ≤ k) (m : ℕ) {s : ℂ} (hs : 1 < s.re) :
    (-1 : ℂ) ^ m * iteratedDeriv m (fun z ↦ riemannZeta z / riemannZeta ((k : ℂ) * z)) s =
      ∑' n : ℕ, LSeries.term (fun j ↦ (powerFreeInd k j : ℂ) * (Real.log j : ℂ) ^ m) s n := by
  have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have heq : Set.EqOn (fun z ↦ riemannZeta z / riemannZeta ((k : ℂ) * z))
      (LSeries ↗(powerFreeInd k)) {z : ℂ | 1 < z.re} :=
    fun z hz ↦ (LSeries_powerFreeInd hk hz).symm
  have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 s := hopen.mem_nhds hs
  have hderiv_eq : iteratedDeriv m (fun z ↦ riemannZeta z / riemannZeta ((k : ℂ) * z)) s =
      iteratedDeriv m (LSeries ↗(powerFreeInd k)) s :=
    (Filter.eventuallyEq_of_mem hmem heq).iteratedDeriv_eq m
  have habs : LSeries.abscissaOfAbsConv ↗(powerFreeInd k) < s.re := by
    rw [abscissaOfAbsConv_powerFreeInd hk]
    exact_mod_cast hs
  rw [hderiv_eq, LSeries_iteratedDeriv m habs, ← mul_assoc, ← mul_pow]
  have hneg : (-1 : ℂ) * (-1 : ℂ) = 1 := by ring
  rw [hneg, one_pow, one_mul, LSeries]
  refine tsum_congr fun n ↦ ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp only [LSeries.term, hn, ↓reduceIte]
    congr 1
    clear hderiv_eq
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', LSeries.logMul, ih,
        Complex.ofReal_log (_root_.Nat.cast_nonneg n), Complex.ofReal_natCast]
      ring

end ArithmeticFunction

namespace Nat

open PaperLib.ArithmeticFunction
open _root_.Nat

/-! ### Counting bridge, averaged counting function, remainder, and density -/

/-- Bridge between the canonical counting function `Nat.kFreeCount` and the indicator sum:
$(Q_k(x) : \mathbb{R}) = \sum_{n=1}^{\lfloor x \rfloor} \mu^{(k)}(n)$. -/
theorem cast_kFreeCount_eq_sum_powerFreeInd (k : ℕ) (x : ℝ) :
    (kFreeCount k x : ℝ) = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (powerFreeInd k n : ℝ) := by
  rw [kFreeCount_eq_card_filter_Icc, Finset.card_eq_sum_ones, _root_.Nat.cast_sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [powerFreeInd_def]
  split_ifs <;> simp

/-- At $x = 1$, $Q_k(1) = 1$ for $k \ge 1$. -/
@[simp]
theorem kFreeCount_one {k : ℕ} (hk : 1 ≤ k) : kFreeCount k 1 = 1 := by
  rw [kFreeCount_eq_card_filter_Icc, _root_.Nat.floor_one, Finset.Icc_self,
    Finset.filter_singleton, ite_eq_left_iff.mpr fun h ↦ (h (isKFree_one_right hk)).elim,
    Finset.card_singleton]

/-- The averaged step $k$-free counting function
$Q_k^{\mathrm{avg}}(x) = \frac{1}{2}(\sum_{1 \le n < x} \mu^{(k)}(n) + Q_k(x))$. -/
noncomputable def powerFreeCountingAvg (k : ℕ) (x : ℝ) : ℝ :=
  ((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ (n : ℝ) < x), (powerFreeInd k n : ℝ)) +
    (kFreeCount k x : ℝ)) / 2

/-- Definition unfolding lemma for `PaperLib.Nat.powerFreeCountingAvg`. -/
theorem powerFreeCountingAvg_def (k : ℕ) (x : ℝ) :
    powerFreeCountingAvg k x =
      ((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ (n : ℝ) < x), (powerFreeInd k n : ℝ)) +
        (kFreeCount k x : ℝ)) / 2 := by
  rfl

/-- For non-integer $x$, $Q_k^{\mathrm{avg}}(x) = Q_k(x)$. -/
theorem powerFreeCountingAvg_eq_of_not_nat {k : ℕ} {x : ℝ} (hx : ∀ n : ℕ, (n : ℝ) ≠ x) :
    powerFreeCountingAvg k x = (kFreeCount k x : ℝ) := by
  rw [powerFreeCountingAvg_def, cast_kFreeCount_eq_sum_powerFreeInd]
  have hfilt : (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ (n : ℝ) < x) = Finset.Icc 1 ⌊x⌋₊ := by
    rw [Finset.filter_eq_self]
    intro n hn
    have hle : (n : ℝ) ≤ x := by
      have h1 : n ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp hn).2
      have hx0 : 0 ≤ x := by
        by_contra hlt
        push Not at hlt
        have hfl : ⌊x⌋₊ = 0 := _root_.Nat.floor_eq_zero.mpr (by linarith)
        have h1' := (Finset.mem_Icc.mp hn).1
        omega
      exact (_root_.Nat.le_floor_iff hx0).mp h1
    exact lt_of_le_of_ne hle (hx n)
  rw [hfilt]
  ring

/-- For a positive integer $N \ge 1$,
$Q_k^{\mathrm{avg}}(N) = Q_k(N) - \frac{1}{2} \mu^{(k)}(N)$. -/
theorem powerFreeCountingAvg_natCast {k N : ℕ} (hN : 1 ≤ N) :
    powerFreeCountingAvg k (N : ℝ) = (kFreeCount k N : ℝ) - (powerFreeInd k N : ℝ) / 2 := by
  rw [powerFreeCountingAvg_def, cast_kFreeCount_eq_sum_powerFreeInd, _root_.Nat.floor_natCast]
  have hfilt : (Finset.Icc 1 N).filter (fun n : ℕ ↦ (n : ℝ) < (N : ℝ)) = Finset.Ico 1 N := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, _root_.Nat.cast_lt]
    omega
  rw [hfilt]
  have hsplit : ∑ n ∈ Finset.Icc 1 N, (powerFreeInd k n : ℝ) =
      (∑ n ∈ Finset.Ico 1 N, (powerFreeInd k n : ℝ)) + (powerFreeInd k N : ℝ) := by
    have hsub : Finset.Icc 1 N = insert N (Finset.Ico 1 N) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsub, Finset.sum_insert (by simp), add_comm]
  linarith

/-- The $k$-free counting remainder $f_k(x) = Q_k(x) - x / \Re(\zeta(k))$. -/
noncomputable def powerFreeError (k : ℕ) (x : ℝ) : ℝ :=
  (kFreeCount k x : ℝ) - x / (riemannZeta (k : ℂ)).re

/-- Definition unfolding lemma for `PaperLib.Nat.powerFreeError`. -/
theorem powerFreeError_def (k : ℕ) (x : ℝ) :
    powerFreeError k x = (kFreeCount k x : ℝ) - x / (riemannZeta (k : ℂ)).re := by
  rfl

/-- Left limit of $f_k(t)$ as $t \to 1^-$: since $Q_k(t) = 0$ for $t < 1$,
$f_k(t) \to -1 / \Re(\zeta(k))$ as $t \to 1^-$. -/
theorem tendsto_powerFreeError_nhdsLT_one (k : ℕ) :
    Tendsto (powerFreeError k) (𝓝[<] (1 : ℝ)) (𝓝 (-(1 / (riemannZeta (k : ℂ)).re))) := by
  have hev : powerFreeError k =ᶠ[𝓝[<] (1 : ℝ)] fun t ↦ -(t / (riemannZeta (k : ℂ)).re) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [powerFreeError_def, kFreeCount_eq_zero_of_lt_one ht, _root_.Nat.cast_zero, zero_sub]
  refine Tendsto.congr' hev.symm ?_
  have hcont : Continuous (fun t : ℝ ↦ -(t / (riemannZeta (k : ℂ)).re)) := by fun_prop
  exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- For $k \ge 2$, $\zeta(k)$ is real and strictly greater than $1$. -/
theorem riemannZeta_natCast_re_gt_one {k : ℕ} (hk : 2 ≤ k) :
    1 < (riemannZeta (k : ℂ)).re := by
  have hsum : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) ^ k)) (riemannZeta (k : ℂ)).re := by
    have h1 := zeta_nat_eq_tsum_of_gt_one (by omega : 1 < k)
    have hsr : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) ^ k)) := by
      simpa [one_div] using Real.summable_nat_pow_inv.mpr (by omega : 1 < k)
    have hre : (riemannZeta (k : ℂ)).re = ∑' n : ℕ, (1 / (n : ℂ) ^ k).re := by
      rw [h1, Complex.re_tsum]
      refine Summable.of_norm (hsr.congr fun n ↦ ?_)
      simp
    have hterm : (fun n : ℕ ↦ (1 / (n : ℂ) ^ k).re) = fun n : ℕ ↦ 1 / ((n : ℝ) ^ k) := by
      ext n
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_one,
        ← Complex.ofReal_div, Complex.ofReal_re]
    rw [hterm] at hre
    rw [hre]
    exact hsr.hasSum
  have hlt : ∑ n ∈ Finset.Icc (1 : ℕ) 2, 1 / ((n : ℝ) ^ k) ≤ (riemannZeta (k : ℂ)).re := by
    rw [← hsum.tsum_eq]
    exact hsum.summable.sum_le_tsum (Finset.Icc 1 2) (fun n _ ↦ by positivity)
  have h12 : (1 : ℝ) < ∑ n ∈ Finset.Icc (1 : ℕ) 2, 1 / ((n : ℝ) ^ k) := by
    have hset : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
    rw [hset, Finset.sum_pair (by decide)]
    have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ k := by positivity
    simp only [_root_.Nat.cast_one, one_pow, div_one, _root_.Nat.cast_ofNat]
    linarith
  exact lt_of_lt_of_le h12 hlt

/-- For $k \ge 2$, $\zeta(k)$ equals the real cast of its real part. -/
theorem riemannZeta_natCast_eq_ofReal_re {k : ℕ} (hk : 2 ≤ k) :
    riemannZeta (k : ℂ) = ((riemannZeta (k : ℂ)).re : ℂ) := by
  have him : (riemannZeta (k : ℂ)).im = 0 := by
    have h1 := zeta_nat_eq_tsum_of_gt_one (by omega : 1 < k)
    rw [h1, Complex.im_tsum]
    · convert tsum_zero with n
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_one,
        ← Complex.ofReal_div, Complex.ofReal_im]
    · have hsr : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) ^ k)) := by
        simpa [one_div] using Real.summable_nat_pow_inv.mpr (by omega : 1 < k)
      refine Summable.of_norm (hsr.congr fun n ↦ ?_)
      simp
  exact Complex.ext rfl (by simp [him])

/-- Explicit elementary bound on the $k$-free counting remainder: for $k \ge 2$ and $x \ge 1$,
$|f_k(x)| \le \bigl(1 + \frac{k}{k - 1}\bigr) x^{1/k}$. -/
theorem abs_powerFreeError_le {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 1 ≤ x) :
    |powerFreeError k x| ≤ (1 + (k : ℝ) / ((k : ℝ) - 1)) * x ^ ((1 : ℝ) / k) := by
  have hkm1 : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hconst : (2 * (k : ℝ) - 1) / ((k : ℝ) - 1) = 1 + (k : ℝ) / ((k : ℝ) - 1) := by
    field_simp [hkm1]
    ring
  rw [powerFreeError_def, ← hconst]
  exact abs_kFreeCount_sub_le hk (zero_le_one.trans hx)

/-- Big-O form of the elementary $k$-free remainder bound: $f_k(x) = O(x^{1/k})$ as
$x \to \infty$. -/
theorem isBigO_powerFreeError {k : ℕ} (hk : 2 ≤ k) :
    powerFreeError k =O[atTop] fun x : ℝ ↦ x ^ ((1 : ℝ) / k) :=
  isBigO_kFreeCount_sub hk

/-- Density of $k$-free integers: $\lim_{x \to \infty} Q_k(x)/x = 1/\Re(\zeta(k))$ for $k \ge 2$. -/
theorem tendsto_kFreeCount_div {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun x : ℝ ↦ (kFreeCount k x : ℝ) / x) atTop
      (𝓝 (1 / (riemannZeta (k : ℂ)).re)) := by
  have h1 : Tendsto (fun x : ℝ ↦ powerFreeError k x / x) atTop (𝓝 0) := by
    have hpow : Tendsto (fun x : ℝ ↦ (1 + (k : ℝ) / ((k : ℝ) - 1)) * x ^ ((1 : ℝ) / k - 1))
        atTop (𝓝 0) := by
      have hexp : (1 : ℝ) / k - 1 < 0 := by
        have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
        have : (1 : ℝ) / k ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk2
        linarith
      simpa using (tendsto_rpow_neg_atTop (neg_pos.mpr hexp)).const_mul
        (1 + (k : ℝ) / ((k : ℝ) - 1))
    refine squeeze_zero_norm' ?_ hpow
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    have hxpos : 0 < x := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hxpos]
    calc
      |powerFreeError k x| / x
          ≤ ((1 + (k : ℝ) / ((k : ℝ) - 1)) * x ^ ((1 : ℝ) / k)) / x :=
            div_le_div_of_nonneg_right (abs_powerFreeError_le hk hx) hxpos.le
      _ = (1 + (k : ℝ) / ((k : ℝ) - 1)) * x ^ ((1 : ℝ) / k - 1) := by
            rw [Real.rpow_sub hxpos, Real.rpow_one]; ring
  have h2 : Tendsto (fun x : ℝ ↦ powerFreeError k x / x + 1 / (riemannZeta (k : ℂ)).re)
      atTop (𝓝 (0 + 1 / (riemannZeta (k : ℂ)).re)) := h1.add tendsto_const_nhds
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : x ≠ 0 := by linarith
  rw [powerFreeError_def]
  field_simp [hx0]
  ring

/-- Asymptotic equivalence $Q_k(x) \sim x / \Re(\zeta(k))$ as $x \to \infty$ for $k \ge 2$. -/
theorem isEquivalent_kFreeCount {k : ℕ} (hk : 2 ≤ k) :
    Asymptotics.IsEquivalent atTop (fun x : ℝ ↦ (kFreeCount k x : ℝ))
      (fun x : ℝ ↦ x / (riemannZeta (k : ℂ)).re) := by
  have hζ : (riemannZeta (k : ℂ)).re ≠ 0 :=
    (zero_lt_one.trans (riemannZeta_natCast_re_gt_one hk)).ne'
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have h := (tendsto_kFreeCount_div hk).mul_const (riemannZeta (k : ℂ)).re
    rw [one_div_mul_cancel hζ] at h
    refine h.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : x ≠ 0 := by linarith
    change ((kFreeCount k x : ℝ) / x) * (riemannZeta (k : ℂ)).re =
      (kFreeCount k x : ℝ) / (x / (riemannZeta (k : ℂ)).re)
    field_simp [hx0, hζ]
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_ne_zero (by linarith) hζ

/-- The $k$-free counting error conjecture (for $k \ge 2$): for every $\varepsilon > 0$,
$f_k(x) = Q_k(x) - x / \zeta(k) = O_\varepsilon(x^{1/(2k) + \varepsilon})$ as $x \to \infty$.
This open conjecture (cf. Graham 1981; Montgomery--Vaughan 2006; Mossinghoff--Oliveira e
Silva--Trudgian, Math. Comp. 90 (2021), 907--929) is strictly stronger than what is currently known
under `RiemannHypothesis` alone and gives the exact half-plane $\Re(s) > 1/(2k)$ of convergence
for partial-sum analytic continuation of $\zeta(s)/\zeta(ks)$. -/
def PowerFreeErrorConjecture (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → powerFreeError k =O[atTop] fun x : ℝ ↦ x ^ ((1 : ℝ) / (2 * k) + ε)

/-- Definition unfolding lemma for `PaperLib.Nat.PowerFreeErrorConjecture`. -/
theorem powerFreeErrorConjecture_def (k : ℕ) :
    PowerFreeErrorConjecture k =
      (∀ ε : ℝ, 0 < ε → powerFreeError k =O[atTop] fun x : ℝ ↦ x ^ ((1 : ℝ) / (2 * k) + ε)) := by
  rfl

/-- Characterization of `PaperLib.Nat.PowerFreeErrorConjecture`. -/
theorem powerFreeErrorConjecture_iff {k : ℕ} :
    PowerFreeErrorConjecture k ↔
      ∀ ε : ℝ, 0 < ε → powerFreeError k =O[atTop] fun x : ℝ ↦ x ^ ((1 : ℝ) / (2 * k) + ε) := by
  rfl

end Nat

end PaperLib

end
