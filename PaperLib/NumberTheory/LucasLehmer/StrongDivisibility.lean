module

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import PaperLib.NumberTheory.Divisor.StrongDivisibility.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strong Divisibility of Lucas Sequences of the First Kind

This module proves that the Lucas sequence of the first kind $U_n(P, Q)$ over $\mathbb{Z}$ with
coprime parameters $\gcd(P, Q) = 1$ satisfies the strong divisibility identity
$\gcd(U_m(P, Q), U_n(P, Q)) = |U_{\gcd(m, n)}(P, Q)|$ for all $m, n \in \mathbb{N}$, and hence
defines a `PaperLib.StrongDivisibility.IsStrongDivisibilitySeq` whenever $U_n(P, Q) \ne 0$ for all
$n \ge 1$ (in particular, whenever $P \ge 2$ and $Q = 1$).

## Main declarations

* `PaperLib.LucasSequence.isCoprime_lucasU_Q`: for $k \ge 1$ and `IsCoprime P Q`,
  `IsCoprime (lucasU P Q k) Q`.
* `PaperLib.LucasSequence.isCoprime_lucasU_succ`: for `IsCoprime P Q`,
  `IsCoprime (lucasU P Q (n + 1)) (lucasU P Q n)`.
* `PaperLib.LucasSequence.gcd_lucasU`: strong divisibility
  `Int.gcd (lucasU P Q m) (lucasU P Q n) = (lucasU P Q (Nat.gcd m n)).natAbs` for `IsCoprime P Q`.
* `PaperLib.LucasSequence.isStrongDivisibilitySeq_lucasU`:
  `PaperLib.StrongDivisibility.IsStrongDivisibilitySeq` for non-degenerate `lucasU P Q` with
  `IsCoprime P Q`.
* `PaperLib.LucasSequence.lucasU_pos_of_pos_one`: positivity $1 \le U_n(P, 1)$ for $P \ge 2$ and
  $n \ge 1$.
* `PaperLib.LucasSequence.isStrongDivisibilitySeq_lucasU_one`:
  `PaperLib.StrongDivisibility.IsStrongDivisibilitySeq` for `lucasU P 1` whenever $P \ge 2$.

## References

* Franco Golfieri, Victor N. Schvöllner, *On the $Δ$-primitive squares conjecture*,
  arXiv:2611.11574 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.LucasSequence

open LinearRecurrence

/-- For coprime parameters $P, Q \in \mathbb{Z}$ and $k \ge 1$, $\gcd(U_k(P, Q), Q) = 1$. -/
theorem isCoprime_lucasU_Q {P Q : ℤ} (hPQ : IsCoprime P Q) {k : ℕ} (hk : 1 ≤ k) :
    IsCoprime (lucasU P Q k) Q := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · omega
    · simp [isCoprime_one_left]
    · rcases k with _ | k
      · simpa [lucasU_two] using hPQ
      · have hprev : IsCoprime (lucasU P Q (k + 2)) Q := ih (k + 2) (by omega) (by omega)
        have hmul : IsCoprime (P * lucasU P Q (k + 2)) Q := hPQ.mul_left hprev
        obtain ⟨a, b, hab⟩ := hmul
        refine ⟨a, b + a * lucasU P Q (k + 1), ?_⟩
        rw [lucasU_add_two]
        linear_combination hab

/-- Consecutive terms of a Lucas sequence with coprime parameters are coprime:
$\gcd(U_{n + 1}(P, Q), U_n(P, Q)) = 1$. -/
theorem isCoprime_lucasU_succ {P Q : ℤ} (hPQ : IsCoprime P Q) (n : ℕ) :
    IsCoprime (lucasU P Q (n + 1)) (lucasU P Q n) := by
  rcases n with _ | n
  · simp [isCoprime_one_left]
  · have hQ : IsCoprime (lucasU P Q (n + 2)) Q := isCoprime_lucasU_Q hPQ (by omega)
    have hQn : IsCoprime (lucasU P Q (n + 2)) (Q ^ (n + 1)) := hQ.pow_right
    obtain ⟨a, b, hab⟩ := hQn
    have hcass := lucasU_sq_sub_mul P Q (n + 1)
    refine ⟨a + b * lucasU P Q (n + 2), -b * lucasU P Q (n + 3), ?_⟩
    linear_combination hab + b * hcass

private lemma gcd_lucasU_step {P Q : ℤ} (hPQ : IsCoprime P Q) {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) :
    Int.gcd (lucasU P Q n) (lucasU P Q m) = Int.gcd (lucasU P Q (n - m)) (lucasU P Q m) := by
  have hn : n = (m - 1) + (n - m) + 1 := by omega
  have h1 := lucasU_add_one P Q (m - 1) (n - m)
  rw [← hn, Nat.sub_add_cancel hm] at h1
  have hg1 : Int.gcd (lucasU P Q n) (lucasU P Q m) =
      Int.gcd (-(Q * lucasU P Q (m - 1) * lucasU P Q (n - m))) (lucasU P Q m) := by
    rw [h1, sub_eq_add_neg, add_comm]
    exact Int.gcd_add_mul_left_left (lucasU P Q m) _ (lucasU P Q (n - m + 1))
  have hcop : Nat.Coprime (Q * lucasU P Q (m - 1)).natAbs (lucasU P Q m).natAbs := by
    have hcop1 : IsCoprime (Q * lucasU P Q (m - 1)) (lucasU P Q m) := by
      have hQ : IsCoprime Q (lucasU P Q m) := (isCoprime_lucasU_Q hPQ hm).symm
      have hU : IsCoprime (lucasU P Q (m - 1)) (lucasU P Q m) := by
        have h := (isCoprime_lucasU_succ hPQ (m - 1)).symm
        rwa [Nat.sub_add_cancel hm] at h
      exact hQ.mul_left hU
    obtain ⟨u, v, huv⟩ := hcop1
    have hdvd1 : (Int.gcd (Q * lucasU P Q (m - 1)) (lucasU P Q m) : ℤ) ∣ 1 := by
      have hdvd := dvd_add
        (dvd_mul_of_dvd_right (Int.gcd_dvd_left (Q * lucasU P Q (m - 1)) (lucasU P Q m)) u)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right (Q * lucasU P Q (m - 1)) (lucasU P Q m)) v)
      rwa [huv] at hdvd
    exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp hdvd1)
  rw [hg1, Int.gcd, Int.natAbs_neg, Int.natAbs_mul, Int.gcd]
  exact hcop.gcd_mul_left_cancel _

/-- Strong divisibility of `LinearRecurrence.lucasU`: for any coprime $P, Q \in \mathbb{Z}$
and all $m, n \in \mathbb{N}$, $\gcd(U_m(P, Q), U_n(P, Q)) = |U_{\gcd(m, n)}(P, Q)|$. -/
theorem gcd_lucasU {P Q : ℤ} (hPQ : IsCoprime P Q) (m n : ℕ) :
    Int.gcd (lucasU P Q m) (lucasU P Q n) = (lucasU P Q (Nat.gcd m n)).natAbs := by
  suffices h : ∀ s m n : ℕ, m + n = s →
      Int.gcd (lucasU P Q m) (lucasU P Q n) = (lucasU P Q (Nat.gcd m n)).natAbs from
    h (m + n) m n rfl
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro m n hs
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rcases lt_trichotomy m n with hnm | rfl | hnm
    · rw [Int.gcd_comm, gcd_lucasU_step hPQ hm hnm.le,
        ih ((n - m) + m) (by omega) (n - m) m rfl, Nat.gcd_sub_self_left hnm.le, Nat.gcd_comm]
    · simp
    · rw [gcd_lucasU_step hPQ hn hnm.le,
        ih ((m - n) + n) (by omega) (m - n) n rfl, Nat.gcd_sub_self_left hnm.le]

/-- Any non-degenerate integer Lucas sequence `lucasU P Q` with $\gcd(P, Q) = 1$ is a strong
divisibility sequence in the sense of `PaperLib.StrongDivisibility.IsStrongDivisibilitySeq`. -/
theorem isStrongDivisibilitySeq_lucasU {P Q : ℤ} (hPQ : IsCoprime P Q)
    (hne : ∀ n : ℕ, 1 ≤ n → lucasU P Q n ≠ 0) :
    PaperLib.StrongDivisibility.IsStrongDivisibilitySeq (lucasU P Q) :=
  ⟨hne, fun m n _ _ ↦ gcd_lucasU hPQ m n⟩

/-- When $P \ge 2$ and $Q = 1$, the Lucas sequence `lucasU P 1` is nondecreasing on $\mathbb{N}$
and strictly positive on $n \ge 1$: $1 \le U_n(P, 1)$ and $U_n(P, 1) \le U_{n + 1}(P, 1)$. -/
theorem lucasU_pos_of_pos_one {P : ℤ} (hP : 2 ≤ P) :
    ∀ n : ℕ, (1 ≤ n → 1 ≤ lucasU P 1 n) ∧ lucasU P 1 n ≤ lucasU P 1 (n + 1) := by
  suffices h : ∀ n : ℕ, 0 ≤ lucasU P 1 n ∧ (1 ≤ n → 1 ≤ lucasU P 1 n) ∧
      lucasU P 1 n ≤ lucasU P 1 (n + 1) from
    fun n ↦ ⟨(h n).2.1, (h n).2.2⟩
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : 0 ≤ lucasU P 1 (n + 1) := le_trans ih.1 ih.2.2
    have h1 : 1 ≤ lucasU P 1 (n + 1) := by
      rcases n with _ | n
      · simp
      · exact le_trans (ih.2.1 (by omega)) ih.2.2
    have hle : lucasU P 1 (n + 1) ≤ lucasU P 1 (n + 2) := by
      rw [lucasU_add_two, one_mul]
      have hmul : 2 * lucasU P 1 (n + 1) ≤ P * lucasU P 1 (n + 1) :=
        mul_le_mul_of_nonneg_right hP h0
      linarith [ih.1, ih.2.2, hmul]
    exact ⟨h0, fun _ ↦ h1, hle⟩

/-- For every integer $P \ge 2$, `lucasU P 1` is a strong divisibility sequence. -/
theorem isStrongDivisibilitySeq_lucasU_one {P : ℤ} (hP : 2 ≤ P) :
    PaperLib.StrongDivisibility.IsStrongDivisibilitySeq (lucasU P 1) :=
  isStrongDivisibilitySeq_lucasU isCoprime_one_right fun n hn ↦
    ne_of_gt (lt_of_lt_of_le zero_lt_one ((lucasU_pos_of_pos_one hP n).1 hn))

-- Concrete witness for $(P, Q) = (4, 1)$: $\gcd(U_4(4, 1), U_6(4, 1)) = U_2(4, 1) = 4$.
example :
    Int.gcd (lucasU (4 : ℤ) 1 4) (lucasU (4 : ℤ) 1 6) = (lucasU (4 : ℤ) 1 2).natAbs ∧
      lucasU (4 : ℤ) 1 2 = 4 := by
  refine ⟨?_, by simp⟩
  simpa using gcd_lucasU (P := 4) (Q := 1) isCoprime_one_right 4 6

end PaperLib.LucasSequence
