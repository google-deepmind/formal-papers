module

public import PaperLib.NumberTheory.Bernoulli.QHyperharmonic.Defs

import Mathlib.Tactic.LinearCombination

/-!
# Identities for Hyperharmonic and $q$-Hyperharmonic Numbers

Algebraic and combinatorial identities of Conway--Guy, Benjamin--Gaebler--Gaebler, and
Mansour--Shattuck for hyperharmonic numbers $H_n^{(r)}$ and $q$-hyperharmonic numbers
$H_n^{(r)}(q)$, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `PaperLib.QAnalogue.qHyperharmonic_eq_qBinom_mul_sub_qHarmonic`:
  $H_n^{(r)}(q) = \binom{n + r - 1}{r - 1}_q \bigl(H_{n + r - 1}(q) - H_{r - 1}(q)\bigr)$ for
  $r \ge 1$ under $q \ne 0$ and $[m]_q \ne 0$ for $m \ge 1$.
* `PaperLib.QAnalogue.qHyperharmonic_eq_sum_qBinom_mul_qHyperharmonic`:
  $H_n^{(r)}(q) = \sum_{j = 1}^n q^{j(r - m)} \binom{n + r - m - j - 1}{r - m - 1}_q
  H_j^{(m)}(q)$ for $m < r$.
* `PaperLib.QAnalogue.qHyperharmonic_eq_sum_qBinom`:
  $H_n^{(r)}(q) = \sum_{j = 1}^n \binom{n + r - j - 1}{r - 1}_q \frac{q^{r j - 1}}{[j]_q}$
  for $r \ge 1$ and $q \ne 0$.
* `PaperLib.QAnalogue.qHyperharmonic_succ_eq_sub`,
  `PaperLib.QAnalogue.qInt_mul_qHyperharmonic_eq_sub`,
  `PaperLib.QAnalogue.qHyperharmonic_succ_pred_eq_sub`: order-shift and index-shift recurrences
  for $H_n^{(r)}(q)$.
* `PaperLib.Harmonic.hyperharmonic_eq_choose_mul_sub_harmonic`,
  `PaperLib.Harmonic.hyperharmonic_eq_sum_choose`, `PaperLib.Harmonic.hyperharmonic_succ_eq_sub`,
  `PaperLib.Harmonic.hyperharmonic_succ_pred_eq_sub`,
  `PaperLib.Harmonic.hyperharmonic_eq_sum_choose_mul_hyperharmonic`: classical ($q = 1$)
  Conway--Guy and Benjamin--Gaebler--Gaebler specializations over $\mathbb{Q}$.

## References

* J. H. Conway and R. K. Guy, *The Book of Numbers*, Springer, 1996,
  `doi:10.1007/978-1-4612-4072-3`.
* T. Mansour and M. Shattuck, *A q-analog of the hyperharmonic numbers*, Afrika Matematika
  (2012), `doi:10.1007/s13370-012-0106-6`.
* A. Dil and I. Mező, *A symmetric algorithm for hyperharmonic and Fibonacci numbers*, Applied
  Mathematics and Computation (2008), `doi:10.1016/j.amc.2008.10.013`.
* I. Mező and A. Dil, *Hyperharmonic series involving Hurwitz zeta function*, Journal of Number
  Theory (2009), `doi:10.1016/j.jnt.2009.08.005`.
* A. Dil and K. N. Boyadzhiev, *Euler sums of hyperharmonic numbers*, Journal of Number Theory
  (2014), `doi:10.1016/j.jnt.2014.07.018`.
* V. Kac and P. Cheung, *Quantum Calculus*, Springer, 2002, `doi:10.1007/978-1-4613-0071-7`.
* G. Gasper and M. Rahman, *Basic Hypergeometric Series*, Cambridge University Press, 2004,
  `doi:10.1017/cbo9780511526251`.
* Takao Komatsu, Rusen Li, *Summation formulas of $q$-hyperharmonic numbers*, arXiv:2102.12688
  (2021) (source licensed under CC0 1.0).
-/

public section

namespace PaperLib.QAnalogue

section Identities

open _root_.QAnalogue (qInt qBinom qBinom_zero_right qBinom_succ_succ' qBinom_succ_mul_qInt
  qBinom_mul_qInt_sub)

variable {K : Type*} [Field K]

/-- $q$-analogue of the Conway--Guy formula (Mansour--Shattuck): for $r \ge 1$,
$H_n^{(r)}(q) = \binom{n + r - 1}{r - 1}_q \bigl(H_{n + r - 1}(q) - H_{r - 1}(q)\bigr)$
whenever $q \ne 0$ and $[m]_q \ne 0$ for all $m \ge 1$. -/
theorem qHyperharmonic_eq_qBinom_mul_sub_qHarmonic {q : K} (hq0 : q ≠ 0)
    (hq : ∀ m : ℕ, 1 ≤ m → qInt q m ≠ 0) {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    qHyperharmonic q r n =
      qBinom q (n + r - 1) (r - 1) * (qHarmonic q (n + r - 1) - qHarmonic q (r - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  clear hr
  induction k generalizing n with
  | zero =>
    rw [Nat.zero_add, Nat.add_sub_cancel, Nat.sub_self, qHyperharmonic_one_left_eq_qHarmonic hq0,
      qBinom_zero_right, qHarmonic_zero, one_mul, sub_zero]
  | succ k ihk =>
    induction n with
    | zero =>
      rw [Nat.zero_add, qHyperharmonic_zero_right, sub_self, mul_zero]
    | succ n ihn =>
      have hk1 : qInt q (k + 1) ≠ 0 := hq (k + 1) (Nat.succ_pos k)
      have hnk2 : qInt q (n + k + 2) ≠ 0 := hq (n + k + 2) (Nat.succ_pos _)
      have hsub_ih : n + (k + 1 + 1) - 1 = n + k + 1 := by omega
      have hsub_ih2 : n + 1 + (k + 1) - 1 = n + k + 1 := by omega
      have hsub_k : k + 1 - 1 = k := by omega
      have hsub_k1 : k + 1 + 1 - 1 = k + 1 := by omega
      have hsub_lhs : n + 1 + (k + 1 + 1) - 1 = n + k + 2 := by omega
      have ihn' := ihn
      rw [hsub_ih, hsub_k1] at ihn'
      have ihk' := ihk (n + 1)
      rw [hsub_ih2, hsub_k] at ihk'
      have hharm1 : qHarmonic q (k + 1) = qHarmonic q k + q ^ k / qInt q (k + 1) :=
        qHarmonic_succ q k
      have hharm2 : qHarmonic q (n + k + 2) =
          qHarmonic q (n + k + 1) + q ^ (n + k + 1) / qInt q (n + k + 2) :=
        qHarmonic_succ q (n + k + 1)
      have hbinom1 : qBinom q (n + k + 2) (k + 1) =
          qBinom q (n + k + 1) (k + 1) + q ^ (n + 1) * qBinom q (n + k + 1) k := by
        simpa only [show n + k + 1 - k = n + 1 by omega] using
          qBinom_succ_succ' q (n + k + 1) k
      have hbinom2 : qBinom q (n + k + 2) (k + 1) * qInt q (k + 1) =
          qInt q (n + k + 2) * qBinom q (n + k + 1) k :=
        qBinom_succ_mul_qInt q (n + k + 1) k
      have hpow : q ^ (n + k + 1) = q ^ (n + 1) * q ^ k := by
        rw [← pow_add, show (n + 1) + k = n + k + 1 by omega]
      have hfrac : q ^ (n + 1) * (qBinom q (n + k + 1) k * (q ^ k / qInt q (k + 1))) =
          qBinom q (n + k + 2) (k + 1) * (q ^ (n + k + 1) / qInt q (n + k + 2)) := by
        have hrat : qBinom q (n + k + 1) k / qInt q (k + 1) =
            qBinom q (n + k + 2) (k + 1) / qInt q (n + k + 2) := by
          rw [div_eq_div_iff hk1 hnk2, mul_comm (qBinom q (n + k + 1) k), hbinom2]
        calc
          q ^ (n + 1) * (qBinom q (n + k + 1) k * (q ^ k / qInt q (k + 1)))
            = (q ^ (n + 1) * q ^ k) * (qBinom q (n + k + 1) k / qInt q (k + 1)) := by ring
          _ = q ^ (n + k + 1) * (qBinom q (n + k + 2) (k + 1) / qInt q (n + k + 2)) := by
                rw [← hpow, hrat]
          _ = qBinom q (n + k + 2) (k + 1) * (q ^ (n + k + 1) / qInt q (n + k + 2)) := by ring
      rw [qHyperharmonic_succ_right, ihn', ihk', hsub_lhs, hsub_k1, hharm2, hharm1]
      linear_combination
        -(qHarmonic q (n + k + 1) - (qHarmonic q k + q ^ k / qInt q (k + 1))) * hbinom1 + hfrac

private lemma sum_range_pow_mul_qBinom (q : K) (M k : ℕ) :
    ∑ t ∈ Finset.range (M + 1), q ^ t * qBinom q (t + k) k =
      qBinom q (M + k + 1) (k + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, show M + 1 + k = M + k + 1 by omega,
      show M + k + 1 + 1 = (M + k + 1) + 1 by rfl, qBinom_succ_succ' q (M + k + 1) k]
    have hsub : M + k + 1 - k = M + 1 := by omega
    rw [hsub, add_comm]

private lemma sum_Icc_sum_Icc_comm {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → M) :
    (∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 i, f i j) =
      ∑ j ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc j n, f i j := by
  have hL : ∀ i ∈ Finset.Icc 1 n,
      (∑ j ∈ Finset.Icc 1 i, f i j) =
        ∑ j ∈ Finset.Icc 1 n, if j ≤ i then f i j else 0 := fun i hi ↦ by
    rw [Finset.mem_Icc] at hi
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext j; simp only [Finset.mem_Icc, Finset.mem_filter]; omega)
      fun _ _ ↦ rfl
  have hR : ∀ j ∈ Finset.Icc 1 n,
      (∑ i ∈ Finset.Icc j n, f i j) =
        ∑ i ∈ Finset.Icc 1 n, if j ≤ i then f i j else 0 := fun j hj ↦ by
    rw [Finset.mem_Icc] at hj
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext i; simp only [Finset.mem_Icc, Finset.mem_filter]; omega)
      fun _ _ ↦ rfl
  rw [Finset.sum_congr rfl hL, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j hj ↦ (hR j hj).symm

/-- Order-reduction identity (Mansour--Shattuck): for all $m < r$ and $n \in \mathbb{N}$,
$H_n^{(r)}(q) = \sum_{j = 1}^n q^{j(r - m)} \binom{n + r - m - j - 1}{r - m - 1}_q
H_j^{(m)}(q)$. -/
theorem qHyperharmonic_eq_sum_qBinom_mul_qHyperharmonic (q : K) {m r : ℕ} (hmr : m < r)
    (n : ℕ) :
    qHyperharmonic q r n =
      ∑ j ∈ Finset.Icc 1 n,
        q ^ (j * (r - m)) * qBinom q (n + r - m - j - 1) (r - m - 1) *
          qHyperharmonic q m j := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, r = m + d + 1 := ⟨r - m - 1, by omega⟩
  clear hmr
  induction d generalizing n with
  | zero =>
    rw [Nat.add_zero, qHyperharmonic_succ_left]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show m + 1 - m = 1 by omega, Nat.mul_one, show 1 - 1 = 0 by rfl, qBinom_zero_right,
      mul_one]
  | succ d ih =>
    rw [show m + (d + 1) + 1 = (m + d + 1) + 1 by omega, qHyperharmonic_succ_left]
    have hexpand :
        (∑ i ∈ Finset.Icc 1 n, q ^ i * qHyperharmonic q (m + d + 1) i) =
          ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 i,
            q ^ i * (q ^ (j * (m + d + 1 - m)) *
              qBinom q (i + (m + d + 1) - m - j - 1) (m + d + 1 - m - 1) *
              qHyperharmonic q m j) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ih i, Finset.mul_sum]
    rw [hexpand, sum_Icc_sum_Icc_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have h1 : m + d + 1 - m = d + 1 := by omega
    have h2 : m + d + 1 - m - 1 = d := by omega
    have h3 : (m + d + 1) + 1 - m = d + 2 := by omega
    have h4 : (m + d + 1) + 1 - m - 1 = d + 1 := by omega
    have h5 : n + ((m + d + 1) + 1) - m - j - 1 = n - j + d + 1 := by omega
    have hpull :
        (∑ i ∈ Finset.Icc j n,
          q ^ i * (q ^ (j * (m + d + 1 - m)) *
            qBinom q (i + (m + d + 1) - m - j - 1) (m + d + 1 - m - 1) *
            qHyperharmonic q m j)) =
          (∑ i ∈ Finset.Icc j n, q ^ i * qBinom q (i + d - j) d) *
            q ^ (j * (d + 1)) * qHyperharmonic q m j := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      rw [h2, h1, show i + (m + d + 1) - m - j - 1 = i + d - j by omega]
      ring
    have hIco : Finset.Icc j n = Finset.Ico j (n + 1) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    have hinner :
        (∑ i ∈ Finset.Icc j n, q ^ i * qBinom q (i + d - j) d) =
          q ^ j * qBinom q (n - j + d + 1) (d + 1) := by
      rw [hIco, Finset.sum_Ico_eq_sum_range, show n + 1 - j = (n - j) + 1 by omega]
      calc
        ∑ t ∈ Finset.range ((n - j) + 1), q ^ (j + t) * qBinom q (j + t + d - j) d
          = ∑ t ∈ Finset.range ((n - j) + 1), q ^ j * (q ^ t * qBinom q (t + d) d) := by
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              rw [pow_add, mul_assoc, show j + t + d - j = t + d by omega]
        _ = q ^ j * ∑ t ∈ Finset.range ((n - j) + 1), q ^ t * qBinom q (t + d) d :=
              (Finset.mul_sum _ _ _).symm
        _ = q ^ j * qBinom q (n - j + d + 1) (d + 1) := by
              rw [sum_range_pow_mul_qBinom]
    rw [hpull, hinner, h4, h3, h5]
    rw [show j * (d + 2) = j + j * (d + 1) by ring, pow_add]
    ring

/-- Gaussian binomial sum expansion (Mansour--Shattuck): for $r \ge 1$ and $q \ne 0$,
$H_n^{(r)}(q) = \sum_{j = 1}^n \binom{n + r - j - 1}{r - 1}_q \frac{q^{r j - 1}}{[j]_q}$. -/
theorem qHyperharmonic_eq_sum_qBinom {q : K} (hq0 : q ≠ 0) {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    qHyperharmonic q r n =
      ∑ j ∈ Finset.Icc 1 n,
        qBinom q (n + r - j - 1) (r - 1) * (q ^ (r * j - 1) / qInt q j) := by
  rw [qHyperharmonic_eq_sum_qBinom_mul_qHyperharmonic q hr n]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  have hjne : j ≠ 0 := Nat.ne_of_gt hj.1
  have hrj : 1 ≤ r * j := Nat.mul_pos hr hj.1
  have hmul : j * r = (r * j - 1) + 1 := by rw [mul_comm, Nat.sub_add_cancel hrj]
  rw [Nat.sub_zero, Nat.sub_zero, qHyperharmonic_zero_left]
  simp only [hjne, ↓reduceIte]
  rw [hmul, pow_add, pow_one, mul_inv, div_eq_mul_inv]
  calc
    q ^ (r * j - 1) * q * qBinom q (n + r - j - 1) (r - 1) * (q⁻¹ * (qInt q j)⁻¹)
      = qBinom q (n + r - j - 1) (r - 1) * (q ^ (r * j - 1) * (q * q⁻¹) * (qInt q j)⁻¹) := by
          ring
    _ = qBinom q (n + r - j - 1) (r - 1) * (q ^ (r * j - 1) * (qInt q j)⁻¹) := by
          rw [mul_inv_cancel₀ hq0, mul_one]

/-- Order-step recurrence for $q$-hyperharmonic numbers: for $r \ge 1$, $q \ne 0$, and
$[m]_q \ne 0$ for all $m \ge 1$,
$H_n^{(r + 1)}(q) = \frac{[n + r]_q}{[r]_q} H_n^{(r)}(q) -
\frac{q^{r - 1}}{[r]_q} \binom{n + r - 1}{r}_q$. -/
theorem qHyperharmonic_succ_eq_sub {q : K} (hq0 : q ≠ 0)
    (hq : ∀ m : ℕ, 1 ≤ m → qInt q m ≠ 0) {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    qHyperharmonic q (r + 1) n =
      (qInt q (n + r) / qInt q r) * qHyperharmonic q r n -
        (q ^ (r - 1) / qInt q r) * qBinom q (n + r - 1) r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  clear hr
  have hk1 : qInt q (k + 1) ≠ 0 := hq (k + 1) (Nat.succ_pos k)
  have hnk1 : qInt q (n + (k + 1)) ≠ 0 := hq (n + (k + 1)) (by omega)
  rw [qHyperharmonic_eq_qBinom_mul_sub_qHarmonic hq0 hq (Nat.succ_pos (k + 1)) n,
    qHyperharmonic_eq_qBinom_mul_sub_qHarmonic hq0 hq (Nat.succ_pos k) n]
  have hsub1 : n + (k + 1 + 1) - 1 = n + k + 1 := by omega
  have hsub2 : k + 1 + 1 - 1 = k + 1 := by omega
  have hsub3 : n + (k + 1) - 1 = n + k := by omega
  have hsub4 : k + 1 - 1 = k := by omega
  rw [hsub1, hsub2, hsub3, hsub4]
  have hharm1 : qHarmonic q (k + 1) = qHarmonic q k + q ^ k / qInt q (k + 1) :=
    qHarmonic_succ q k
  have hharm2 : qHarmonic q (n + k + 1) =
      qHarmonic q (n + k) + q ^ (n + k) / qInt q (n + k + 1) :=
    qHarmonic_succ q (n + k)
  have hbinom1 : qBinom q (n + k + 1) (k + 1) =
      qBinom q (n + k) (k + 1) + q ^ n * qBinom q (n + k) k := by
    simpa only [show n + k - k = n by omega] using qBinom_succ_succ' q (n + k) k
  have hbinom2 : qBinom q (n + k + 1) (k + 1) * qInt q (k + 1) =
      qInt q (n + k + 1) * qBinom q (n + k) k :=
    qBinom_succ_mul_qInt q (n + k) k
  rw [show n + (k + 1) = n + k + 1 by omega] at hnk1 ⊢
  rw [hharm2, hharm1, show q ^ (n + k) = q ^ n * q ^ k by rw [pow_add]]
  have hrat1 : qBinom q (n + k + 1) (k + 1) =
      (qInt q (n + k + 1) / qInt q (k + 1)) * qBinom q (n + k) k := by
    rw [div_mul_eq_mul_div, eq_div_iff hk1, hbinom2]
  have hrat2 : qBinom q (n + k + 1) (k + 1) / qInt q (n + k + 1) =
      qBinom q (n + k) k / qInt q (k + 1) := by
    rw [div_eq_div_iff hnk1 hk1, hbinom2, mul_comm]
  have hdiff : qBinom q (n + k + 1) (k + 1) *
      (q ^ n * q ^ k / qInt q (n + k + 1) - q ^ k / qInt q (k + 1)) =
      -(q ^ k / qInt q (k + 1)) * qBinom q (n + k) (k + 1) := by
    calc
      qBinom q (n + k + 1) (k + 1) *
          (q ^ n * q ^ k / qInt q (n + k + 1) - q ^ k / qInt q (k + 1))
        = q ^ n * q ^ k * (qBinom q (n + k + 1) (k + 1) / qInt q (n + k + 1)) -
            (q ^ k / qInt q (k + 1)) * qBinom q (n + k + 1) (k + 1) := by ring
      _ = q ^ n * q ^ k * (qBinom q (n + k) k / qInt q (k + 1)) -
            (q ^ k / qInt q (k + 1)) * qBinom q (n + k + 1) (k + 1) := by rw [hrat2]
      _ = (q ^ k / qInt q (k + 1)) *
            (q ^ n * qBinom q (n + k) k - qBinom q (n + k + 1) (k + 1)) := by ring
      _ = -(q ^ k / qInt q (k + 1)) * qBinom q (n + k) (k + 1) := by
            rw [hbinom1]; ring
  calc
    qBinom q (n + k + 1) (k + 1) *
        (qHarmonic q (n + k) + q ^ n * q ^ k / qInt q (n + k + 1) -
          (qHarmonic q k + q ^ k / qInt q (k + 1)))
      = qBinom q (n + k + 1) (k + 1) * (qHarmonic q (n + k) - qHarmonic q k) +
          qBinom q (n + k + 1) (k + 1) *
            (q ^ n * q ^ k / qInt q (n + k + 1) - q ^ k / qInt q (k + 1)) := by ring
    _ = (qInt q (n + k + 1) / qInt q (k + 1) * qBinom q (n + k) k) *
          (qHarmonic q (n + k) - qHarmonic q k) +
          -(q ^ k / qInt q (k + 1)) * qBinom q (n + k) (k + 1) := by
          rw [hdiff, hrat1]
    _ = (qInt q (n + k + 1) / qInt q (k + 1)) *
          (qBinom q (n + k) k * (qHarmonic q (n + k) - qHarmonic q k)) -
          (q ^ k / qInt q (k + 1)) * qBinom q (n + k) (k + 1) := by ring

/-- Index-shift identity for $q$-hyperharmonic numbers: for $r \ge 1$, $q \ne 0$, and
$[m]_q \ne 0$ for all $m \ge 1$,
$[n + r]_q H_n^{(r)}(q) = [n + 1]_q H_{n + 1}^{(r)}(q) -
q^{n + r - 1} \binom{n + r - 1}{r - 1}_q$. -/
theorem qInt_mul_qHyperharmonic_eq_sub {q : K} (hq0 : q ≠ 0)
    (hq : ∀ m : ℕ, 1 ≤ m → qInt q m ≠ 0) {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    qInt q (n + r) * qHyperharmonic q r n =
      qInt q (n + 1) * qHyperharmonic q r (n + 1) -
        q ^ (n + r - 1) * qBinom q (n + r - 1) (r - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  clear hr
  have hnk1 : qInt q (n + k + 1) ≠ 0 := hq (n + k + 1) (Nat.succ_pos _)
  rw [qHyperharmonic_eq_qBinom_mul_sub_qHarmonic hq0 hq (Nat.succ_pos k) n,
    qHyperharmonic_eq_qBinom_mul_sub_qHarmonic hq0 hq (Nat.succ_pos k) (n + 1)]
  have hsub1 : n + (k + 1) - 1 = n + k := by omega
  have hsub2 : n + 1 + (k + 1) - 1 = n + k + 1 := by omega
  have hsub3 : k + 1 - 1 = k := by omega
  rw [hsub1, hsub2, hsub3, show n + (k + 1) = n + k + 1 by omega]
  have hharm : qHarmonic q (n + k + 1) =
      qHarmonic q (n + k) + q ^ (n + k) / qInt q (n + k + 1) :=
    qHarmonic_succ q (n + k)
  have hbinom : qBinom q (n + k + 1) k * qInt q (n + 1) =
      qInt q (n + k + 1) * qBinom q (n + k) k := by
    simpa only [show n + k + 1 - k = n + 1 by omega] using qBinom_mul_qInt_sub q (n + k) k
  rw [hharm]
  field_simp [hnk1]
  linear_combination
    (qInt q (n + k + 1) * (qHarmonic q (n + k) - qHarmonic q k) + q ^ (n + k)) * hbinom.symm

/-- Backward-shifted order-step recurrence: for $n \ge 1$, $r \ge 1$, $q \ne 0$, and
$[m]_q \ne 0$ for all $m \ge 1$,
$H_{n - 1}^{(r + 1)}(q) = \frac{[n]_q}{[r]_q} H_n^{(r)}(q) -
\frac{q^{r - 1}}{[r]_q} \binom{n + r - 1}{r}_q$. -/
theorem qHyperharmonic_succ_pred_eq_sub {q : K} (hq0 : q ≠ 0)
    (hq : ∀ m : ℕ, 1 ≤ m → qInt q m ≠ 0) {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    qHyperharmonic q (r + 1) (n - 1) =
      (qInt q n / qInt q r) * qHyperharmonic q r n -
        (q ^ (r - 1) / qInt q r) * qBinom q (n + r - 1) r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  clear hn hr
  rw [Nat.add_sub_cancel]
  have hsucc := qHyperharmonic_succ_eq_sub hq0 hq (Nat.succ_pos k) m
  have hshift := qInt_mul_qHyperharmonic_eq_sub hq0 hq (Nat.succ_pos k) m
  have hbinom : qBinom q (m + 1 + (k + 1) - 1) (k + 1) =
      qBinom q (m + (k + 1) - 1) (k + 1) + q ^ m * qBinom q (m + (k + 1) - 1) k := by
    have h1 : m + 1 + (k + 1) - 1 = m + k + 1 := by omega
    have h2 : m + (k + 1) - 1 = m + k := by omega
    rw [h1, h2]
    simpa only [show m + k - k = m by omega] using qBinom_succ_succ' q (m + k) k
  have hk1 : qInt q (k + 1) ≠ 0 := hq (k + 1) (Nat.succ_pos k)
  rw [hsucc, hbinom]
  have hsub_r : k + 1 - 1 = k := by omega
  have hsub_mr : m + (k + 1) - 1 = m + k := by omega
  rw [hsub_r, hsub_mr] at hshift ⊢
  have hpow : q ^ (m + k) = q ^ k * q ^ m := by rw [pow_add, mul_comm (q ^ m)]
  rw [hpow] at hshift
  field_simp [hk1]
  linear_combination hshift

end Identities

end PaperLib.QAnalogue

/-! ### Classical Hyperharmonic Specializations over $\mathbb{Q}$ -/

namespace PaperLib.Harmonic

private lemma qInt_rat_one_ne_zero (m : ℕ) (hm : 1 ≤ m) :
    _root_.QAnalogue.qInt (1 : ℚ) m ≠ 0 := by
  rw [_root_.QAnalogue.qInt_one_left]
  exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)

/-- Conway--Guy closed form: for $r \ge 1$ and $n \in \mathbb{N}$,
$H_n^{(r)} = \binom{n + r - 1}{r - 1} (H_{n + r - 1} - H_{r - 1})$. -/
theorem hyperharmonic_eq_choose_mul_sub_harmonic {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    hyperharmonic r n =
      ((n + r - 1).choose (r - 1) : ℚ) * (harmonic (n + r - 1) - harmonic (r - 1)) := by
  have h := PaperLib.QAnalogue.qHyperharmonic_eq_qBinom_mul_sub_qHarmonic (q := (1 : ℚ))
    one_ne_zero qInt_rat_one_ne_zero hr n
  simpa only [PaperLib.QAnalogue.qHyperharmonic_one_param, _root_.QAnalogue.qBinom_one_left,
    PaperLib.QAnalogue.qHarmonic_one_left, Rat.cast_id] using h

/-- Benjamin--Gaebler--Gaebler binomial sum formula: for $r \ge 1$ and $n \in \mathbb{N}$,
$H_n^{(r)} = \sum_{j = 1}^n \binom{n + r - j - 1}{r - 1} \frac{1}{j}$. -/
theorem hyperharmonic_eq_sum_choose {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    hyperharmonic r n =
      ∑ j ∈ Finset.Icc 1 n, (((n + r - j - 1).choose (r - 1) : ℚ) / j) := by
  have h := PaperLib.QAnalogue.qHyperharmonic_eq_sum_qBinom (q := (1 : ℚ)) one_ne_zero hr n
  simpa only [PaperLib.QAnalogue.qHyperharmonic_one_param, _root_.QAnalogue.qBinom_one_left,
    _root_.QAnalogue.qInt_one_left, one_pow, div_eq_mul_inv, one_mul, Rat.cast_id] using h

/-- Classical order-step recurrence: for $r \ge 1$ and $n \in \mathbb{N}$,
$H_n^{(r + 1)} = \frac{n + r}{r} H_n^{(r)} - \frac{1}{r} \binom{n + r - 1}{r}$. -/
theorem hyperharmonic_succ_eq_sub {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    hyperharmonic (r + 1) n =
      ((n + r : ℚ) / r) * hyperharmonic r n - ((n + r - 1).choose r : ℚ) / r := by
  have h := PaperLib.QAnalogue.qHyperharmonic_succ_eq_sub (q := (1 : ℚ)) one_ne_zero
    qInt_rat_one_ne_zero hr n
  simpa only [PaperLib.QAnalogue.qHyperharmonic_one_param, _root_.QAnalogue.qInt_one_left,
    _root_.QAnalogue.qBinom_one_left, one_pow, Nat.cast_add, one_div, inv_mul_eq_div,
    Rat.cast_id] using h

/-- Classical backward-shifted recurrence: for $n \ge 1$ and $r \ge 1$,
$H_{n - 1}^{(r + 1)} = \frac{n}{r} H_n^{(r)} - \frac{1}{r} \binom{n + r - 1}{r}$. -/
theorem hyperharmonic_succ_pred_eq_sub {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    hyperharmonic (r + 1) (n - 1) =
      ((n : ℚ) / r) * hyperharmonic r n - ((n + r - 1).choose r : ℚ) / r := by
  have h := PaperLib.QAnalogue.qHyperharmonic_succ_pred_eq_sub (q := (1 : ℚ)) one_ne_zero
    qInt_rat_one_ne_zero hn hr
  simpa only [PaperLib.QAnalogue.qHyperharmonic_one_param, _root_.QAnalogue.qInt_one_left,
    _root_.QAnalogue.qBinom_one_left, one_pow, one_div, inv_mul_eq_div, Rat.cast_id] using h

/-- Classical order-reduction identity (Benjamin--Gaebler--Gaebler): for $m < r$ and
$n \in \mathbb{N}$,
$H_n^{(r)} = \sum_{j = 1}^n \binom{n + r - m - j - 1}{r - m - 1} H_j^{(m)}$. -/
theorem hyperharmonic_eq_sum_choose_mul_hyperharmonic {m r : ℕ} (hmr : m < r) (n : ℕ) :
    hyperharmonic r n =
      ∑ j ∈ Finset.Icc 1 n, ((n + r - m - j - 1).choose (r - m - 1) : ℚ) * hyperharmonic m j := by
  have h := PaperLib.QAnalogue.qHyperharmonic_eq_sum_qBinom_mul_qHyperharmonic (1 : ℚ) hmr n
  simpa only [PaperLib.QAnalogue.qHyperharmonic_one_param, _root_.QAnalogue.qBinom_one_left,
    one_pow, one_mul, Rat.cast_id] using h

end PaperLib.Harmonic
