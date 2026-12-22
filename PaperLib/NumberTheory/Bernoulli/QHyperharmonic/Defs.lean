module

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Analysis.Complex.Norm

import PaperLib.Analysis.QCalculus.ClassicalLimit

/-!
# Hyperharmonic and $q$-Hyperharmonic Numbers

Foundational definitions, basic recurrences, positivity, ring-homomorphism compatibility,
classical specializations at $q = 1$, and analytic $q \uparrow 1$ limits for hyperharmonic numbers
$H_n^{(r)}$, $q$-harmonic numbers $H_n(q)$, and $q$-hyperharmonic numbers $H_n^{(r)}(q)$,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Harmonic.hyperharmonic`: the $r$-th order hyperharmonic number
  $H_n^{(r)} \in \mathbb{Q}$, defined recursively by $H_n^{(0)} = 1/n$ ($n \ge 1$) and
  $H_n^{(r+1)} = \sum_{j=1}^n H_j^{(r)}$.
* `PaperLib.QAnalogue.qHarmonic`: the $q$-harmonic number
  $H_n(q) = \sum_{j=1}^n q^{j-1} / [j]_q$ over a field `K`.
* `PaperLib.QAnalogue.qHyperharmonic`: the $r$-th order $q$-hyperharmonic number $H_n^{(r)}(q)$
  over a field `K`, defined recursively by $H_n^{(0)}(q) = (q [n]_q)^{-1}$ ($n \ge 1$) and
  $H_n^{(r+1)}(q) = \sum_{j=1}^n q^j H_j^{(r)}(q)$.

## Main results

* `PaperLib.Harmonic.hyperharmonic_def`, `PaperLib.Harmonic.hyperharmonic_zero_left`,
  `PaperLib.Harmonic.hyperharmonic_zero_right`, `PaperLib.Harmonic.hyperharmonic_succ_left`,
  `PaperLib.Harmonic.hyperharmonic_one_left`, `PaperLib.Harmonic.hyperharmonic_one_right`,
  `PaperLib.Harmonic.hyperharmonic_succ_right`, `PaperLib.Harmonic.hyperharmonic_nonneg`,
  `PaperLib.Harmonic.hyperharmonic_pos`, `PaperLib.Harmonic.hyperharmonic_three_two`,
  `PaperLib.Harmonic.hyperharmonic_two_three`: algebraic API, positivity, and concrete rational
  evaluations for `PaperLib.Harmonic.hyperharmonic`.
* `PaperLib.QAnalogue.qHarmonic_def`, `PaperLib.QAnalogue.qHarmonic_zero`,
  `PaperLib.QAnalogue.qHarmonic_succ`, `PaperLib.QAnalogue.qHarmonic_one_right`,
  `PaperLib.QAnalogue.qHarmonic_one_left`, `PaperLib.QAnalogue.map_qHarmonic`,
  `PaperLib.QAnalogue.qHyperharmonic_def`, `PaperLib.QAnalogue.qHyperharmonic_zero_left`,
  `PaperLib.QAnalogue.qHyperharmonic_zero_right`, `PaperLib.QAnalogue.qHyperharmonic_succ_left`,
  `PaperLib.QAnalogue.qHyperharmonic_succ_right`,
  `PaperLib.QAnalogue.qHyperharmonic_one_left_eq_qHarmonic`,
  `PaperLib.QAnalogue.qHyperharmonic_one_right`, `PaperLib.QAnalogue.qHyperharmonic_one_param`,
  `PaperLib.QAnalogue.map_qHyperharmonic`: algebraic API, classical specialization, and
  ring-homomorphism preservation for `PaperLib.QAnalogue.qHarmonic` and
  `PaperLib.QAnalogue.qHyperharmonic`.
* `PaperLib.QAnalogue.tendsto_qHarmonic_nhdsLT_one`,
  `PaperLib.QAnalogue.tendsto_qHyperharmonic_nhdsLT_one`: analytic $q \to 1^-$ limits on
  $\mathbb{C}$ recovering `harmonic n` and `PaperLib.Harmonic.hyperharmonic r n`.

## References

* J. H. Conway and R. K. Guy, *The Book of Numbers*, Springer, 1996,
  `doi:10.1007/978-1-4612-4072-3`.
* T. Mansour and M. Shattuck, *A q-analog of the hyperharmonic numbers*, Afrika Matematika (2012),
  `doi:10.1007/s13370-012-0106-6`.
* A. Dil and I. Mező, *A symmetric algorithm for hyperharmonic and Fibonacci numbers*, Applied
  Mathematics and Computation (2008), `doi:10.1016/j.amc.2008.10.013`.
* I. Mező and A. Dil, *Hyperharmonic series involving Hurwitz zeta function*, Journal of Number
  Theory (2009), `doi:10.1016/j.jnt.2009.08.005`.
* V. Kac and P. Cheung, *Quantum Calculus*, Springer, 2002, `doi:10.1007/978-1-4613-0071-7`.
* G. Gasper and M. Rahman, *Basic Hypergeometric Series*, Cambridge University Press, 2004,
  `doi:10.1017/cbo9780511526251`.
* Takao Komatsu, Rusen Li, *Summation formulas of $q$-hyperharmonic numbers*, arXiv:2102.12688
  (2021) (source licensed under CC0 1.0).
-/

public section

/-! ### Classical Hyperharmonic Numbers -/

namespace PaperLib.Harmonic

/-- The $r$-th order hyperharmonic number $H_n^{(r)} \in \mathbb{Q}$, defined recursively by
$H_0^{(r)} = 0$, $H_n^{(0)} = 1/n$ for $n \ge 1$, and $H_n^{(r+1)} = \sum_{j=1}^n H_j^{(r)}$. -/
@[expose] def hyperharmonic : ℕ → ℕ → ℚ
  | 0, n => if n = 0 then 0 else (n : ℚ)⁻¹
  | r + 1, n => ∑ j ∈ Finset.Icc 1 n, hyperharmonic r j

/-- Explicit structural unfolding of `PaperLib.Harmonic.hyperharmonic`. -/
theorem hyperharmonic_def (r n : ℕ) :
    hyperharmonic r n =
      match r with
      | 0 => if n = 0 then 0 else (n : ℚ)⁻¹
      | r + 1 => ∑ j ∈ Finset.Icc 1 n, hyperharmonic r j := by
  cases r <;> rfl

/-- At order $r = 0$, $H_n^{(0)} = 1 / n$ for $n \ge 1$ and $H_0^{(0)} = 0$. -/
@[simp, grind =]
theorem hyperharmonic_zero_left (n : ℕ) :
    hyperharmonic 0 n = if n = 0 then 0 else (n : ℚ)⁻¹ :=
  rfl

/-- Order-step summation formula $H_n^{(r + 1)} = \sum_{j = 1}^n H_j^{(r)}$. -/
theorem hyperharmonic_succ_left (r n : ℕ) :
    hyperharmonic (r + 1) n = ∑ j ∈ Finset.Icc 1 n, hyperharmonic r j :=
  rfl

/-- At index $n = 0$, $H_0^{(r)} = 0$ for every order $r \in \mathbb{N}$. -/
@[simp, grind =]
theorem hyperharmonic_zero_right (r : ℕ) : hyperharmonic r 0 = 0 := by
  cases r with
  | zero => simp
  | succ r => simp [hyperharmonic_succ_left]

/-- Order $r = 1$ recovers the classical harmonic numbers: $H_n^{(1)} = H_n$. -/
@[simp, grind =]
theorem hyperharmonic_one_left (n : ℕ) : hyperharmonic 1 n = harmonic n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hyperharmonic_succ_left, Finset.sum_Icc_succ_top (Nat.succ_pos n),
      ← hyperharmonic_succ_left, ih, hyperharmonic_zero_left,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)), harmonic_succ]

/-- At index $n = 1$, $H_1^{(r)} = 1$ for every $r \ge 1$. -/
@[simp, grind =]
theorem hyperharmonic_one_right {r : ℕ} (hr : 1 ≤ r) : hyperharmonic r 1 = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hyperharmonic_succ_left, Finset.Icc_self, Finset.sum_singleton]
    exact ih (Nat.succ_pos k)

/-- Index-step recurrence $H_{n + 1}^{(r + 1)} = H_n^{(r + 1)} + H_{n + 1}^{(r)}$. -/
theorem hyperharmonic_succ_right (r n : ℕ) :
    hyperharmonic (r + 1) (n + 1) = hyperharmonic (r + 1) n + hyperharmonic r (n + 1) := by
  rw [hyperharmonic_succ_left, Finset.sum_Icc_succ_top (Nat.succ_pos n), ← hyperharmonic_succ_left]

/-- Every hyperharmonic number $H_n^{(r)}$ is nonnegative. -/
theorem hyperharmonic_nonneg (r n : ℕ) : 0 ≤ hyperharmonic r n := by
  induction r generalizing n with
  | zero =>
    rw [hyperharmonic_zero_left]
    split_ifs <;> positivity
  | succ r ih =>
    rw [hyperharmonic_succ_left]
    exact Finset.sum_nonneg fun j _ ↦ ih j

/-- Every hyperharmonic number $H_n^{(r)}$ with $n \ge 1$ is strictly positive. -/
theorem hyperharmonic_pos {r n : ℕ} (hn : 1 ≤ n) : 0 < hyperharmonic r n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction r with
  | zero =>
    rw [hyperharmonic_zero_left, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m)]
    positivity
  | succ r ih =>
    rw [hyperharmonic_succ_right]
    exact add_pos_of_nonneg_of_pos (hyperharmonic_nonneg (r + 1) m) ih

/-- Concrete evaluation $H_2^{(3)} = 7 / 2$. -/
theorem hyperharmonic_three_two : hyperharmonic 3 2 = 7 / 2 := by
  simp only [hyperharmonic_succ_left, Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
    Finset.Icc_self, Finset.sum_singleton, hyperharmonic_zero_left]
  norm_num

/-- Concrete evaluation $H_3^{(2)} = 13 / 3$. -/
theorem hyperharmonic_two_three : hyperharmonic 2 3 = 13 / 3 := by
  simp only [hyperharmonic_succ_left, Finset.sum_Icc_succ_top (by decide : 1 ≤ 3),
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
    hyperharmonic_zero_left]
  norm_num

end PaperLib.Harmonic

/-! ### $q$-Harmonic and $q$-Hyperharmonic Numbers -/

namespace PaperLib.QAnalogue

section Field

variable {K L : Type*} [Field K] [Field L]

/-- The $q$-harmonic number $H_n(q) = \sum_{j = 1}^n \frac{q^{j - 1}}{[j]_q}$ in a field `K`. -/
@[expose] def qHarmonic (q : K) (n : ℕ) : K :=
  ∑ j ∈ Finset.Icc 1 n, q ^ (j - 1) / _root_.QAnalogue.qInt q j

/-- Explicit summation unfolding of `PaperLib.QAnalogue.qHarmonic`. -/
theorem qHarmonic_def (q : K) (n : ℕ) :
    qHarmonic q n = ∑ j ∈ Finset.Icc 1 n, q ^ (j - 1) / _root_.QAnalogue.qInt q j :=
  rfl

/-- Base case $H_0(q) = 0$ in a field `K`. -/
@[simp, grind =]
theorem qHarmonic_zero (q : K) : qHarmonic q 0 = 0 := by
  simp [qHarmonic_def]

/-- Step recurrence $H_{n + 1}(q) = H_n(q) + \frac{q^n}{[n + 1]_q}$ in a field `K`. -/
theorem qHarmonic_succ (q : K) (n : ℕ) :
    qHarmonic q (n + 1) = qHarmonic q n + q ^ n / _root_.QAnalogue.qInt q (n + 1) := by
  rw [qHarmonic_def, Finset.sum_Icc_succ_top (Nat.succ_pos n), ← qHarmonic_def, Nat.add_sub_cancel]

/-- Evaluation $H_1(q) = 1$ in a field `K`. -/
@[simp, grind =]
theorem qHarmonic_one_right (q : K) : qHarmonic q 1 = 1 := by
  rw [qHarmonic_succ q 0, qHarmonic_zero, zero_add, pow_zero, _root_.QAnalogue.qInt_one_right,
    div_one]

/-- Classical specialization $H_n(1) = H_n$ at $q = 1$ in any characteristic-zero field `K`. -/
@[simp, grind =]
theorem qHarmonic_one_left [CharZero K] (n : ℕ) : qHarmonic (1 : K) n = (harmonic n : K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qHarmonic_succ, ih, one_pow, _root_.QAnalogue.qInt_one_left, harmonic_succ, Rat.cast_add,
      Rat.cast_inv, Rat.cast_natCast, one_div]

/-- Every field homomorphism preserves `PaperLib.QAnalogue.qHarmonic`. -/
theorem map_qHarmonic (f : K →+* L) (q : K) (n : ℕ) : f (qHarmonic q n) = qHarmonic (f q) n := by
  simp only [qHarmonic_def, map_sum, map_div₀, map_pow, _root_.QAnalogue.map_qInt]

/-- The $r$-th order $q$-hyperharmonic number $H_n^{(r)}(q)$ in a field `K`, defined recursively
by $H_0^{(r)}(q) = 0$, $H_n^{(0)}(q) = (q [n]_q)^{-1}$ for $n \ge 1$, and
$H_n^{(r + 1)}(q) = \sum_{j = 1}^n q^j H_j^{(r)}(q)$. -/
@[expose] def qHyperharmonic (q : K) : ℕ → ℕ → K
  | 0, n => if n = 0 then 0 else (q * _root_.QAnalogue.qInt q n)⁻¹
  | r + 1, n => ∑ j ∈ Finset.Icc 1 n, q ^ j * qHyperharmonic q r j

/-- Explicit structural unfolding of `PaperLib.QAnalogue.qHyperharmonic`. -/
theorem qHyperharmonic_def (q : K) (r n : ℕ) :
    qHyperharmonic q r n =
      match r with
      | 0 => if n = 0 then 0 else (q * _root_.QAnalogue.qInt q n)⁻¹
      | r + 1 => ∑ j ∈ Finset.Icc 1 n, q ^ j * qHyperharmonic q r j := by
  cases r <;> rfl

/-- At order $r = 0$, $H_n^{(0)}(q) = (q [n]_q)^{-1}$ for $n \ge 1$ and $H_0^{(0)}(q) = 0$. -/
theorem qHyperharmonic_zero_left (q : K) (n : ℕ) :
    qHyperharmonic q 0 n = if n = 0 then 0 else (q * _root_.QAnalogue.qInt q n)⁻¹ :=
  rfl

/-- Order-step summation formula $H_n^{(r + 1)}(q) = \sum_{j = 1}^n q^j H_j^{(r)}(q)$. -/
theorem qHyperharmonic_succ_left (q : K) (r n : ℕ) :
    qHyperharmonic q (r + 1) n = ∑ j ∈ Finset.Icc 1 n, q ^ j * qHyperharmonic q r j :=
  rfl

/-- At index $n = 0$, $H_0^{(r)}(q) = 0$ for every order $r \in \mathbb{N}$. -/
@[simp, grind =]
theorem qHyperharmonic_zero_right (q : K) (r : ℕ) : qHyperharmonic q r 0 = 0 := by
  cases r with
  | zero => simp [qHyperharmonic_zero_left]
  | succ r => simp [qHyperharmonic_succ_left]

/-- Index-step recurrence
$H_{n + 1}^{(r + 1)}(q) = H_n^{(r + 1)}(q) + q^{n + 1} H_{n + 1}^{(r)}(q)$. -/
theorem qHyperharmonic_succ_right (q : K) (r n : ℕ) :
    qHyperharmonic q (r + 1) (n + 1) =
      qHyperharmonic q (r + 1) n + q ^ (n + 1) * qHyperharmonic q r (n + 1) := by
  rw [qHyperharmonic_succ_left, Finset.sum_Icc_succ_top (Nat.succ_pos n),
    ← qHyperharmonic_succ_left]

/-- Order $r = 1$ recovers the $q$-harmonic numbers whenever $q \ne 0$:
$H_n^{(1)}(q) = H_n(q)$. -/
theorem qHyperharmonic_one_left_eq_qHarmonic {q : K} (hq : q ≠ 0) (n : ℕ) :
    qHyperharmonic q 1 n = qHarmonic q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qHyperharmonic_succ_right, ih, qHarmonic_succ, qHyperharmonic_zero_left,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n), pow_succ']
    field_simp [hq]

/-- At index $n = 1$, $H_1^{(r)}(q) = q^{r - 1}$ for every $r \ge 1$ whenever $q \ne 0$. -/
theorem qHyperharmonic_one_right {q : K} (hq : q ≠ 0) {r : ℕ} (hr : 1 ≤ r) :
    qHyperharmonic q r 1 = q ^ (r - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction k with
  | zero =>
    rw [Nat.zero_add, qHyperharmonic_one_left_eq_qHarmonic hq, qHarmonic_one_right, Nat.sub_self,
      pow_zero]
  | succ k ih =>
    rw [qHyperharmonic_succ_left, Finset.Icc_self, Finset.sum_singleton, ih (Nat.succ_pos k),
      pow_one, Nat.add_sub_cancel, Nat.add_sub_cancel, pow_succ']

/-- Classical specialization $H_n^{(r)}(1) = H_n^{(r)}$ at $q = 1$ in any characteristic-zero
field `K`. -/
theorem qHyperharmonic_one_param [CharZero K] (r n : ℕ) :
    qHyperharmonic (1 : K) r n = (PaperLib.Harmonic.hyperharmonic r n : K) := by
  induction r generalizing n with
  | zero =>
    rw [qHyperharmonic_zero_left, PaperLib.Harmonic.hyperharmonic_zero_left]
    split_ifs with hn
    · simp
    · simp [Rat.cast_inv]
  | succ r ih =>
    rw [qHyperharmonic_succ_left, PaperLib.Harmonic.hyperharmonic_succ_left, Rat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, one_mul, ih j]

/-- Every field homomorphism preserves `PaperLib.QAnalogue.qHyperharmonic`. -/
theorem map_qHyperharmonic (f : K →+* L) (q : K) (r n : ℕ) :
    f (qHyperharmonic q r n) = qHyperharmonic (f q) r n := by
  induction r generalizing n with
  | zero =>
    rw [qHyperharmonic_zero_left, qHyperharmonic_zero_left]
    split_ifs with hn
    · exact map_zero f
    · simp [map_inv₀, _root_.QAnalogue.map_qInt]
  | succ r ih =>
    simp only [qHyperharmonic_succ_left, map_sum, map_mul, map_pow, ih]

end Field

/-! ### Classical $q \uparrow 1$ Limits and Rational Witness -/

section ClassicalLimit

open Filter
open scoped Topology

private lemma tendsto_ofReal_nhdsLT_one :
    Tendsto (fun q : ℝ ↦ (q : ℂ)) (𝓝[<] 1) (𝓝 (1 : ℂ)) :=
  (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds

/-- Classical $q \uparrow 1$ limit of the $q$-harmonic number:
$\lim_{q \to 1^-} H_n(q) = H_n$ in $\mathbb{C}$. -/
theorem tendsto_qHarmonic_nhdsLT_one (n : ℕ) :
    Tendsto (fun q : ℝ ↦ qHarmonic (q : ℂ) n) (𝓝[<] 1) (𝓝 (harmonic n : ℂ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hterm :
        Tendsto (fun q : ℝ ↦ (q : ℂ) ^ n / _root_.QAnalogue.qInt (q : ℂ) (n + 1))
          (𝓝[<] 1) (𝓝 (((n + 1 : ℕ) : ℂ)⁻¹)) := by
      have hnum : Tendsto (fun q : ℝ ↦ (q : ℂ) ^ n) (𝓝[<] 1) (𝓝 (1 : ℂ)) := by
        simpa only [one_pow] using tendsto_ofReal_nhdsLT_one.pow n
      have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      simpa only [Pi.div_def, one_div] using
        hnum.div (QCalculus.tendsto_qInt_nhdsLT_one (n + 1)) hne
    simpa only [qHarmonic_succ, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast] using
      ih.add hterm

/-- Classical $q \uparrow 1$ limit of the $q$-hyperharmonic number:
$\lim_{q \to 1^-} H_n^{(r)}(q) = H_n^{(r)}$ in $\mathbb{C}$. -/
theorem tendsto_qHyperharmonic_nhdsLT_one (r n : ℕ) :
    Tendsto (fun q : ℝ ↦ qHyperharmonic (q : ℂ) r n)
      (𝓝[<] 1) (𝓝 (PaperLib.Harmonic.hyperharmonic r n : ℂ)) := by
  induction r generalizing n with
  | zero =>
    cases n with
    | zero => simp
    | succ n =>
      have hmul :
          Tendsto (fun q : ℝ ↦ (q : ℂ) * _root_.QAnalogue.qInt (q : ℂ) (n + 1))
            (𝓝[<] 1) (𝓝 (((n + 1 : ℕ) : ℂ))) := by
        simpa only [one_mul] using
          tendsto_ofReal_nhdsLT_one.mul (QCalculus.tendsto_qInt_nhdsLT_one (n + 1))
      have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      simpa only [qHyperharmonic_zero_left, PaperLib.Harmonic.hyperharmonic_zero_left,
        Nat.succ_ne_zero, ↓reduceIte, Rat.cast_inv, Rat.cast_natCast] using hmul.inv₀ hne
  | succ r ih =>
    have hsum :
        Tendsto (fun q : ℝ ↦ ∑ j ∈ Finset.Icc 1 n, (q : ℂ) ^ j * qHyperharmonic (q : ℂ) r j)
          (𝓝[<] 1) (𝓝 (∑ j ∈ Finset.Icc 1 n, (PaperLib.Harmonic.hyperharmonic r j : ℂ))) := by
      refine tendsto_finsetSum (Finset.Icc 1 n) fun j _ ↦ ?_
      have hpow : Tendsto (fun q : ℝ ↦ (q : ℂ) ^ j) (𝓝[<] 1) (𝓝 (1 : ℂ)) := by
        simpa only [one_pow] using tendsto_ofReal_nhdsLT_one.pow j
      simpa only [one_mul] using hpow.mul (ih j)
    simpa only [qHyperharmonic_succ_left, PaperLib.Harmonic.hyperharmonic_succ_left,
      Rat.cast_sum] using hsum

-- Concrete rational evaluation $H_2^{(2)}(2) = 26 / 3$.
example : qHyperharmonic (2 : ℚ) 2 2 = 26 / 3 := by
  simp only [qHyperharmonic_succ_left, Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
    Finset.Icc_self, Finset.sum_singleton, qHyperharmonic_zero_left, _root_.QAnalogue.qInt_def,
    Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

end ClassicalLimit

end PaperLib.QAnalogue
