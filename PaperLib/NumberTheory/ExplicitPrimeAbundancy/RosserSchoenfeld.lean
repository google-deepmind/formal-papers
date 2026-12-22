module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.Chebyshev
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.NumberTheory.PrimeCounting

/-!
# Rosser–Schoenfeld Prime-Counting, $n$-th Prime, and Prime-Square Tail Bounds

This module develops unconditional prime-square reciprocal and Euler-product tail foundations
alongside the explicit prime-counting and $n$-th prime lower-bound interfaces of Rosser and
Schoenfeld:
* `Nat.primeSqTailSum` ($M(q) = \sum_{p \ge q} 1 / p^2$), `Nat.primeEulerSqTailProd`
  ($E(q) = \prod_{p \ge q} p^2 / (p^2 - 1)$), and `Nat.primeSqLogAux`
  ($B(y) = \bigl(y((\log y)^2 + 2 \log y - 2)\bigr)^{-1}$), with unconditional summability,
  multipliability, $n$-th prime reindexing, $\log E(q) \le M(q) + 4 / q^3$ ($q \ge 3$), and
  $\bigl((y + 1)\log(y + 1)\bigr)^{-2} < B(y) - B(y + 1)$ ($y \ge 3$);
* `Nat.HasRosserSchoenfeldPrimeLowerBound`, `Nat.HasRosserSchoenfeldNthPrimeLowerBound`,
  `Nat.RosserSchoenfeldPrimeCountingBound`, `Nat.RosserSchoenfeldNthPrimeBound`, parameter
  monotonicity, and unconditional witnesses ($c = 1 / 8$, $\neg c = 4$, $\neg c = 20$);
* architectural context: deriving $c = 1$ down to
  $x = 59$ and $n \ge 0$ rests on the explicit Riemann–von Mangoldt zero-counting formula,
  certified isolation of the first $3.5 \times 10^6$ critical-line zeros of $\zeta(s)$, an explicit
  classical zero-free region, and Mellin–Perron smoothing with partial summation;
* conditional consequences: $\frac{p}{\log p} + 1 \le \pi(p)$ and $\frac{p}{\log p} \le \pi'(p)$
  for primes $p \ge 19$, one-indexed and reciprocal bounds, $M(q) < B(\pi'(q))$ ($q \ge 7$), and
  explicit upper bounds on $M(q)$ and $\log E(q)$ for primes $q \ge 3$.

## Main declarations

- `Nat.primeSqTailSum`, `Nat.primeEulerSqTailProd`, `Nat.primeSqLogAux`
- `Nat.HasRosserSchoenfeldPrimeLowerBound`, `Nat.HasRosserSchoenfeldNthPrimeLowerBound`,
  `Nat.RosserSchoenfeldPrimeCountingBound`, `Nat.RosserSchoenfeldNthPrimeBound`
- `Nat.summable_primeSqTailTerm`, `Nat.multipliable_primeEulerSqTailFactor`,
  `Nat.log_primeEulerSqTailProd_le_primeSqTailSum_add`,
  `Nat.one_div_mul_log_sq_lt_sub_primeSqLogAux`
- `Nat.hasRosserSchoenfeldNthPrimeLowerBound_one_eighth`,
  `Nat.div_log_add_one_le_primeCounting_of_rosserSchoenfeld`,
  `Nat.primeSqTailSum_lt_of_rosserSchoenfeld`, `Nat.log_primeEulerSqTailProd_lt_of_rosserSchoenfeld`
-/

@[expose] public section

open Finset

namespace Nat

section Definitions

/-- The prime-square reciprocal tail sum $M(q) = \sum_{p \ge q} 1 / p^2$ over primes $p \ge q$. -/
noncomputable def primeSqTailSum (q : ℕ) : ℝ :=
  ∑' p : ℕ, if p.Prime ∧ q ≤ p then 1 / (p : ℝ) ^ 2 else 0

/-- Defining series formula for `Nat.primeSqTailSum`. -/
theorem primeSqTailSum_def (q : ℕ) :
    primeSqTailSum q = ∑' p : ℕ, if p.Prime ∧ q ≤ p then 1 / (p : ℝ) ^ 2 else 0 := rfl

/-- The prime-square Euler product tail $E(q) = \prod_{p \ge q} \frac{p^2}{p^2 - 1}$ over primes
$p \ge q$, guarded by `Nat.multipliable_primeEulerSqTailFactor`. -/
noncomputable def primeEulerSqTailProd (q : ℕ) : ℝ :=
  ∏' p : ℕ, if p.Prime ∧ q ≤ p then (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1) else 1

/-- Defining infinite-product formula for `Nat.primeEulerSqTailProd`. -/
theorem primeEulerSqTailProd_def (q : ℕ) :
    primeEulerSqTailProd q =
      ∏' p : ℕ, if p.Prime ∧ q ≤ p then (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1) else 1 := rfl

/-- The logarithmic majorant $B(y) = \frac{1}{y\bigl((\log y)^2 + 2 \log y - 2\bigr)}$. -/
noncomputable def primeSqLogAux (y : ℝ) : ℝ := 1 / (y * (Real.log y ^ 2 + 2 * Real.log y - 2))

/-- Defining formula for `Nat.primeSqLogAux`. -/
theorem primeSqLogAux_def (y : ℝ) :
    primeSqLogAux y = 1 / (y * (Real.log y ^ 2 + 2 * Real.log y - 2)) := rfl

/-- Parameterized Rosser–Schoenfeld prime-counting lower bound ($x \ge 59$). -/
def HasRosserSchoenfeldPrimeLowerBound (c : ℝ) : Prop :=
  ∀ x : ℝ, 59 ≤ x → x / Real.log x * (1 + c / (2 * Real.log x)) ≤ ((Nat.floor x).primeCounting : ℝ)

/-- Unfolding characterization of `Nat.HasRosserSchoenfeldPrimeLowerBound`. -/
@[grind =]
theorem hasRosserSchoenfeldPrimeLowerBound_iff {c : ℝ} :
    HasRosserSchoenfeldPrimeLowerBound c ↔ ∀ x : ℝ, 59 ≤ x →
      x / Real.log x * (1 + c / (2 * Real.log x)) ≤ ((Nat.floor x).primeCounting : ℝ) := Iff.rfl

/-- Parameterized Rosser–Schoenfeld $n$-th prime lower bound: $c(n + 1)\log(n + 1) \le p_n$. -/
def HasRosserSchoenfeldNthPrimeLowerBound (c : ℝ) : Prop :=
  ∀ n : ℕ, c * (n + 1 : ℝ) * Real.log (n + 1 : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ)

/-- Unfolding characterization of `Nat.HasRosserSchoenfeldNthPrimeLowerBound`. -/
@[grind =]
theorem hasRosserSchoenfeldNthPrimeLowerBound_iff {c : ℝ} :
    HasRosserSchoenfeldNthPrimeLowerBound c ↔
      ∀ n : ℕ, c * (n + 1 : ℝ) * Real.log (n + 1 : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) := Iff.rfl

/-- The Rosser–Schoenfeld explicit prime-counting lower bound ($c = 1$, $x \ge 59$). -/
def RosserSchoenfeldPrimeCountingBound : Prop :=
  ∀ x : ℝ, 59 ≤ x → x / Real.log x * (1 + 1 / (2 * Real.log x)) ≤ ((Nat.floor x).primeCounting : ℝ)

/-- Unfolding characterization of `Nat.RosserSchoenfeldPrimeCountingBound`. -/
@[grind =]
theorem rosserSchoenfeldPrimeCountingBound_iff :
    RosserSchoenfeldPrimeCountingBound ↔ ∀ x : ℝ, 59 ≤ x →
      x / Real.log x * (1 + 1 / (2 * Real.log x)) ≤ ((Nat.floor x).primeCounting : ℝ) := Iff.rfl

/-- Pointwise eliminator for `Nat.RosserSchoenfeldPrimeCountingBound` ($x \ge 59$). -/
theorem div_log_mul_le_primeCounting_floor_of_rosserSchoenfeld
    (hRS : RosserSchoenfeldPrimeCountingBound) (x : ℝ) (hx : 59 ≤ x) :
    x / Real.log x * (1 + 1 / (2 * Real.log x)) ≤ ((Nat.floor x).primeCounting : ℝ) := hRS x hx

/-- The Rosser–Schoenfeld explicit $n$-th prime lower bound: $(n + 1)\log(n + 1) \le p_n$. -/
def RosserSchoenfeldNthPrimeBound : Prop :=
  ∀ n : ℕ, (n + 1 : ℝ) * Real.log (n + 1 : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ)

/-- Unfolding characterization of `Nat.RosserSchoenfeldNthPrimeBound`. -/
@[grind =]
theorem rosserSchoenfeldNthPrimeBound_iff :
    RosserSchoenfeldNthPrimeBound ↔
      ∀ n : ℕ, (n + 1 : ℝ) * Real.log (n + 1 : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) := Iff.rfl

/-- Zero-indexed eliminator for `Nat.RosserSchoenfeldNthPrimeBound`. -/
theorem mul_log_le_nth_prime_of_rosserSchoenfeld
    (hNth : RosserSchoenfeldNthPrimeBound) (n : ℕ) :
    (n + 1 : ℝ) * Real.log (n + 1 : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) := hNth n

end Definitions

section UnconditionalTailFoundations

/-- For every cutoff $q \in \mathbb{N}$, the prime-square reciprocal tail summand is summable. -/
theorem summable_primeSqTailTerm (q : ℕ) :
    Summable (fun p : ℕ ↦ if p.Prime ∧ q ≤ p then 1 / (p : ℝ) ^ 2 else 0) :=
  (Real.summable_one_div_nat_pow.mpr one_lt_two).of_nonneg_of_le
    (fun _ ↦ by split_ifs <;> positivity) (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])

/-- The prime-square reciprocal tail sum $M(q)$ is nonnegative for every $q \in \mathbb{N}$. -/
theorem primeSqTailSum_nonneg (q : ℕ) : 0 ≤ primeSqTailSum q :=
  tsum_nonneg fun _ ↦ by split_ifs <;> positivity

/-- The prime-square reciprocal tail sum $M(q)$ is strictly positive for all $q \in \mathbb{N}$. -/
theorem primeSqTailSum_pos (q : ℕ) : 0 < primeSqTailSum q := by
  obtain ⟨p, hqp, hp⟩ := Nat.exists_infinite_primes q
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hle := (summable_primeSqTailTerm q).sum_le_tsum ({p} : Finset ℕ)
    (fun _ _ ↦ by split_ifs <;> positivity)
  rw [sum_singleton, ite_eq_left ⟨hp, hqp⟩] at hle
  exact (_root_.div_pos _root_.zero_lt_one (sq_pos_of_pos hp_pos)).trans_le hle

/-- The prime-square reciprocal tail sum $q \mapsto M(q)$ is antitone on $\mathbb{N}$. -/
theorem primeSqTailSum_antitone : Antitone primeSqTailSum := fun q₁ q₂ hq ↦
  (summable_primeSqTailTerm q₂).tsum_le_tsum
    (fun _ ↦ by split_ifs with h₂ h₁ <;>
      [exact le_rfl; exact absurd ⟨h₂.1, hq.trans h₂.2⟩ h₁; positivity; exact le_rfl])
    (summable_primeSqTailTerm q₁)

/-- Reindexing along `Nat.nth Nat.Prime` gives $M(q) = \sum_{k = 0}^\infty p_{\pi'(q) + k}^{-2}$. -/
theorem primeSqTailSum_eq_tsum_nth_prime (q : ℕ) :
    primeSqTailSum q = ∑' k : ℕ, (1 : ℝ) / (Nat.nth Nat.Prime (q.primeCounting' + k) : ℝ) ^ 2 := by
  let g : ℕ → ℕ := fun k ↦ Nat.nth Nat.Prime (q.primeCounting' + k)
  let f : ℕ → ℝ := fun p ↦ if p.Prime ∧ q ≤ p then 1 / (p : ℝ) ^ 2 else 0
  have hg_inj : Function.Injective g :=
    (Nat.nth_injective Nat.infinite_setOfPred_prime).comp (add_right_injective q.primeCounting')
  have hfg (k : ℕ) : f (g k) = (1 : ℝ) / (g k : ℝ) ^ 2 := by
    refine ite_eq_left ⟨Nat.prime_nth_prime _, ?_⟩
    by_contra! hlt
    have hle := Nat.monotone_primeCounting' (by omega : g k + 1 ≤ q)
    have heq : (g k + 1).primeCounting' = q.primeCounting' + k + 1 := by
      simpa [g, Nat.primeCounting_eq_primeCounting'_succ] using
        Nat.primeCounting_nth_prime (q.primeCounting' + k)
    omega
  have hsupp : Function.support f ⊆ Set.range g := fun p hp ↦ by
    have hp' : p.Prime ∧ q ≤ p := by
      by_contra hnot; exact Function.mem_support.mp hp (ite_eq_right hnot)
    exact ⟨p.primeCounting' - q.primeCounting', by
      dsimp [g]; rw [Nat.add_sub_of_le (Nat.monotone_primeCounting' hp'.2), primeCounting',
        Nat.nth_count hp'.1]⟩
  rw [primeSqTailSum_def, ← hg_inj.tsum_eq hsupp]; exact tsum_congr fun k ↦ hfg k

private lemma primeEulerSqTailFactor_pos (q p : ℕ) :
    0 < (if p.Prime ∧ q ≤ p then (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1) else 1) := by
  split_ifs with hp
  · have : (2 : ℝ) ≤ p := by exact_mod_cast hp.1.two_le
    exact _root_.div_pos (by positivity) (by nlinarith)
  · exact _root_.zero_lt_one

private lemma summable_log_primeEulerSqTailFactor (q : ℕ) :
    Summable (fun p : ℕ ↦
      Real.log (if p.Prime ∧ q ≤ p then (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1) else 1)) := by
  refine ((summable_primeSqTailTerm q).mul_left 2).of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_)
  · split_ifs with hp
    · have : (2 : ℝ) ≤ p := by exact_mod_cast hp.1.two_le
      exact Real.log_nonneg ((one_le_div (by nlinarith)).mpr (by linarith))
    · simp
  · split_ifs with hp
    · have : (2 : ℝ) ≤ p := by exact_mod_cast hp.1.two_le
      have hd : 0 < (p : ℝ) ^ 2 - 1 := by nlinarith
      refine (Real.log_le_sub_one_of_pos (_root_.div_pos (by positivity) hd)).trans ?_
      rw [show (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1) - 1 = 1 / ((p : ℝ) ^ 2 - 1) by field_simp; ring,
        mul_one_div, div_le_div_iff₀ hd (by positivity)]; nlinarith
    · simp

private lemma exp_tsum_log_eq_primeEulerSqTailProd (q : ℕ) :
    Real.exp (∑' p : ℕ,
      Real.log (if p.Prime ∧ q ≤ p then (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1) else 1)) =
      primeEulerSqTailProd q :=
  Real.rexp_tsum_eq_tprod (primeEulerSqTailFactor_pos q) (summable_log_primeEulerSqTailFactor q)

/-- The factor family of `Nat.primeEulerSqTailProd` is unconditionally multipliable on
$\mathbb{R}$. -/
theorem multipliable_primeEulerSqTailFactor (q : ℕ) :
    Multipliable (fun p : ℕ ↦ if p.Prime ∧ q ≤ p then (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1) else 1) :=
  Real.multipliable_of_summable_log (primeEulerSqTailFactor_pos q)
    (summable_log_primeEulerSqTailFactor q)

/-- The prime-square Euler product tail $E(q)$ is strictly positive for all $q \in \mathbb{N}$. -/
theorem primeEulerSqTailProd_pos (q : ℕ) : 0 < primeEulerSqTailProd q :=
  exp_tsum_log_eq_primeEulerSqTailProd q ▸ Real.exp_pos _

/-- For every $q \in \mathbb{N}$, $\log E(q) = \sum_{p \ge q} \log\bigl(p^2 / (p^2 - 1)\bigr)$. -/
theorem log_primeEulerSqTailProd_eq_tsum (q : ℕ) :
    Real.log (primeEulerSqTailProd q) =
      ∑' p : ℕ, if p.Prime ∧ q ≤ p then Real.log ((p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1)) else 0 := by
  rw [← exp_tsum_log_eq_primeEulerSqTailProd q, Real.log_exp]
  exact tsum_congr fun _ ↦ by split_ifs <;> simp

/-- The prime-square Euler product tail satisfies $1 < E(q)$ for every $q \in \mathbb{N}$. -/
theorem one_lt_primeEulerSqTailProd (q : ℕ) : 1 < primeEulerSqTailProd q := by
  obtain ⟨p, hqp, hp⟩ := Nat.exists_infinite_primes q
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hsum : Summable (fun r : ℕ ↦
      if r.Prime ∧ q ≤ r then Real.log ((r : ℝ) ^ 2 / ((r : ℝ) ^ 2 - 1)) else 0) :=
    (summable_log_primeEulerSqTailFactor q).congr fun _ ↦ by split_ifs <;> simp
  have hle := hsum.sum_le_tsum ({p} : Finset ℕ) fun r _ ↦ by
    split_ifs with hr
    · have : (2 : ℝ) ≤ r := by exact_mod_cast hr.1.two_le
      exact Real.log_nonneg ((one_le_div (by nlinarith)).mpr (by linarith))
    · exact le_rfl
  rw [sum_singleton, ite_eq_left ⟨hp, hqp⟩, ← log_primeEulerSqTailProd_eq_tsum] at hle
  have hlog_pos := (Real.log_pos ((one_lt_div (by nlinarith)).mpr (by linarith))).trans_le hle
  rw [← exp_tsum_log_eq_primeEulerSqTailProd q] at hlog_pos ⊢
  rw [Real.log_exp] at hlog_pos; exact Real.one_lt_exp_iff.mpr hlog_pos

/-- For every integer $q \ge 3$, $\log E(q) \le M(q) + 4 / q^3$. -/
theorem log_primeEulerSqTailProd_le_primeSqTailSum_add {q : ℕ} (hq : 3 ≤ q) :
    Real.log (primeEulerSqTailProd q) ≤ primeSqTailSum q + 4 / (q : ℝ) ^ 3 := by
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hsum4 : Summable (fun k : ℕ ↦ if q ≤ k then 1 / (k : ℝ) ^ 4 else 0) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 4)).of_nonneg_of_le
      (fun _ ↦ by split_ifs <;> positivity) (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])
  have hlog_sum : Summable (fun p : ℕ ↦
      if p.Prime ∧ q ≤ p then Real.log ((p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1)) else 0) :=
    (summable_log_primeEulerSqTailFactor q).congr fun _ ↦ by split_ifs <;> simp
  have hterm_le (p : ℕ) :
      (if p.Prime ∧ q ≤ p then Real.log ((p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1)) else 0) ≤
        (if p.Prime ∧ q ≤ p then 1 / (p : ℝ) ^ 2 else 0) +
          (if q ≤ p then 1 / (p : ℝ) ^ 4 else 0) := by
    by_cases hp : p.Prime ∧ q ≤ p
    · rw [ite_eq_left hp, ite_eq_left hp, ite_eq_left hp.2]
      have hp3 : (3 : ℝ) ≤ p := hq3.trans (by exact_mod_cast hp.2)
      let x : ℝ := 1 / (p : ℝ) ^ 2
      have hx_le : x ≤ 1 / 9 := by
        dsimp [x]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      have hrew : (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1) = (1 - x)⁻¹ := by
        dsimp [x]; have : (p : ℝ) ^ 2 ≠ 0 := by positivity
        have : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
        field_simp
      rw [hrew, Real.log_inv]
      have hquad := Real.neg_log_one_sub_sub_le (by positivity : 0 ≤ x) (by linarith : x < 1)
      have hrem : x ^ 2 / (2 * (1 - x)) ≤ 1 / (p : ℝ) ^ 4 :=
        (_root_.div_le_self (sq_nonneg x) (by linarith)).trans_eq (by dsimp [x]; ring)
      linarith
    · rw [ite_eq_right hp]; split_ifs <;> positivity
  have htsum_le : Real.log (primeEulerSqTailProd q) ≤
      primeSqTailSum q + ∑' k : ℕ, if q ≤ k then 1 / (k : ℝ) ^ 4 else 0 := by
    rw [log_primeEulerSqTailProd_eq_tsum, primeSqTailSum_def,
      ← (summable_primeSqTailTerm q).tsum_add hsum4]
    exact hlog_sum.tsum_le_tsum hterm_le ((summable_primeSqTailTerm q).add hsum4)
  let H : ℕ → ℝ := fun k ↦ if q ≤ k then 1 / ((k : ℝ) - 1) ^ 3 else 1 / ((q : ℝ) - 1) ^ 3
  have hstep (k : ℕ) : (if q ≤ k then 1 / (k : ℝ) ^ 4 else 0) ≤ H k - H (k + 1) := by
    by_cases hqk : q ≤ k
    · have hqk1 : q ≤ k + 1 := by omega
      dsimp [H]; rw [ite_eq_left hqk, ite_eq_left hqk, ite_eq_left hqk1]; push_cast
      have hk_ge3 : (3 : ℝ) ≤ k := hq3.trans (Nat.cast_le.mpr hqk)
      set t : ℝ := (k : ℝ)
      have ht1 : 0 < t - 1 := by linarith
      have ht0 : 0 < t := by linarith
      rw [add_sub_cancel_right, div_sub_div _ _ (pow_pos ht1 3).ne' (pow_pos ht0 3).ne',
        div_le_div_iff₀ (pow_pos ht0 4) (mul_pos (pow_pos ht1 3) (pow_pos ht0 3))]
      have hid : (1 * t ^ 3 - (t - 1) ^ 3 * 1) * t ^ 4 - 1 * ((t - 1) ^ 3 * t ^ 3) =
          t ^ 3 * (2 * t * (t - 1) * (t + 1) + 1) := by ring
      have : 0 ≤ t ^ 3 * (2 * t * (t - 1) * (t + 1) + 1) := by positivity
      linarith
    · dsimp [H]; rw [ite_eq_right hqk, ite_eq_right hqk]
      by_cases hqk1 : q ≤ k + 1
      · rw [ite_eq_left hqk1, show ((k + 1 : ℕ) : ℝ) = q by exact_mod_cast (by omega : k + 1 = q),
          sub_self]
      · rw [ite_eq_right hqk1, sub_self]
  have hH_nn (K : ℕ) : 0 ≤ H K := by
    dsimp [H]; split_ifs with hK
    · have : (3 : ℝ) ≤ K := hq3.trans (by exact_mod_cast hK)
      exact div_nonneg zero_le_one (pow_nonneg (by linarith) 3)
    · exact div_nonneg zero_le_one (pow_nonneg (by linarith) 3)
  have hle_H0 : (∑' k : ℕ, if q ≤ k then 1 / (k : ℝ) ^ 4 else 0) ≤ H 0 :=
    hsum4.tsum_le_of_sum_range_le fun K ↦
      (sum_le_sum fun k _ ↦ hstep k).trans ((sum_range_sub' H K).trans_le (sub_le_self _ (hH_nn K)))
  have hH0_le : H 0 ≤ 4 / (q : ℝ) ^ 3 := by
    dsimp [H]; rw [ite_eq_right (by omega : ¬ q ≤ 0),
      div_le_div_iff₀ (pow_pos (by linarith) 3) (pow_pos (by linarith) 3)]
    nlinarith [sq_nonneg ((q : ℝ) - 3)]
  linarith

private lemma one_lt_log_of_three_le {y : ℝ} (hy : 3 ≤ y) : 1 < Real.log y :=
  (Real.lt_log_iff_exp_lt (by linarith)).mpr
    ((by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 3).trans_le hy)

/-- For every real number $y \ge 3$, $y\bigl((\log y)^2 + 2 \log y - 2\bigr) > 0$. -/
theorem primeSqLogAux_denom_pos {y : ℝ} (hy : 3 ≤ y) :
    0 < y * (Real.log y ^ 2 + 2 * Real.log y - 2) := by
  have hL : 1 < Real.log y := one_lt_log_of_three_le hy
  exact mul_pos (by linarith) (by nlinarith)

/-- For every real number $y \ge 3$, `Nat.primeSqLogAux y` is strictly positive. -/
theorem primeSqLogAux_pos {y : ℝ} (hy : 3 ≤ y) : 0 < primeSqLogAux y :=
  _root_.div_pos _root_.zero_lt_one (primeSqLogAux_denom_pos hy)

private lemma hasDerivAt_primeSqLogAux {t : ℝ} (ht : 3 ≤ t) :
    HasDerivAt primeSqLogAux (-(Real.log t ^ 2 + 4 * Real.log t) /
      (t * (Real.log t ^ 2 + 2 * Real.log t - 2)) ^ 2) t := by
  have ht0 : 0 < t := by linarith
  have hlog : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0.ne'
  have hquad : HasDerivAt (fun u : ℝ ↦ Real.log u ^ 2 + 2 * Real.log u - 2)
      (2 * Real.log t * t⁻¹ + 2 * t⁻¹) t := by
    simpa using ((hlog.pow 2).add (hlog.const_mul 2)).sub_const 2
  have hden : HasDerivAt (fun u : ℝ ↦ u * (Real.log u ^ 2 + 2 * Real.log u - 2))
      (Real.log t ^ 2 + 4 * Real.log t) t := by
    refine ((hasDerivAt_id' t).mul hquad).congr_deriv ?_
    have : t ≠ 0 := ht0.ne'; field_simp; ring
  have heq : primeSqLogAux = fun u ↦ (u * (Real.log u ^ 2 + 2 * Real.log u - 2))⁻¹ :=
    funext fun u ↦ by rw [primeSqLogAux_def, one_div]
  rw [heq]; exact hden.inv (primeSqLogAux_denom_pos ht).ne'

/-- Telescoping comparison inequality: for all $y \ge 3$,
$\frac{1}{((y + 1)\log(y + 1))^2} < B(y) - B(y + 1)$. -/
theorem one_div_mul_log_sq_lt_sub_primeSqLogAux {y : ℝ} (hy : 3 ≤ y) :
    1 / ((y + 1) * Real.log (y + 1)) ^ 2 < primeSqLogAux y - primeSqLogAux (y + 1) := by
  have hcont : ContinuousOn primeSqLogAux (Set.Icc y (y + 1)) := fun t ht ↦
    (hasDerivAt_primeSqLogAux (hy.trans ht.1)).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope primeSqLogAux _ (by linarith) hcont
    fun t ht ↦ hasDerivAt_primeSqLogAux (hy.trans ht.1.le)
  have hξ3 : 3 ≤ ξ := hy.trans hξ.1.le
  have hξ0 : 0 < ξ := by linarith
  have hL : 1 < Real.log ξ := one_lt_log_of_three_le hξ3
  rw [add_sub_cancel_left, div_one, neg_div] at hslope
  rw [show primeSqLogAux y - primeSqLogAux (y + 1) = (Real.log ξ ^ 2 + 4 * Real.log ξ) /
    (ξ * (Real.log ξ ^ 2 + 2 * Real.log ξ - 2)) ^ 2 by linarith]
  have hstep1 : 1 / (ξ * Real.log ξ) ^ 2 < (Real.log ξ ^ 2 + 4 * Real.log ξ) /
      (ξ * (Real.log ξ ^ 2 + 2 * Real.log ξ - 2)) ^ 2 := by
    rw [div_lt_div_iff₀ (sq_pos_of_pos (mul_pos hξ0 (by linarith)))
      (sq_pos_of_pos (primeSqLogAux_denom_pos hξ3)), one_mul]
    have hpoly : (Real.log ξ ^ 2 + 2 * Real.log ξ - 2) ^ 2 <
        (Real.log ξ ^ 2 + 4 * Real.log ξ) * Real.log ξ ^ 2 := by nlinarith
    calc (ξ * (Real.log ξ ^ 2 + 2 * Real.log ξ - 2)) ^ 2
        = ξ ^ 2 * (Real.log ξ ^ 2 + 2 * Real.log ξ - 2) ^ 2 := by ring
      _ < ξ ^ 2 * ((Real.log ξ ^ 2 + 4 * Real.log ξ) * Real.log ξ ^ 2) :=
          mul_lt_mul_of_pos_left hpoly (sq_pos_of_pos hξ0)
      _ = (Real.log ξ ^ 2 + 4 * Real.log ξ) * (ξ * Real.log ξ) ^ 2 := by ring
  have hlt_prod : ξ * Real.log ξ < (y + 1) * Real.log (y + 1) :=
    _root_.mul_lt_mul'' hξ.2 (Real.log_lt_log hξ0 hξ.2) hξ0.le (by linarith)
  have hpos_ξ : 0 < ξ * Real.log ξ := mul_pos hξ0 (by linarith)
  exact (one_div_lt_one_div_of_lt (sq_pos_of_pos hpos_ξ)
    (pow_lt_pow_left₀ hlt_prod hpos_ξ.le two_ne_zero)).trans hstep1

end UnconditionalTailFoundations

section WitnessesAndBridges

/-- Monotonicity of `Nat.HasRosserSchoenfeldPrimeLowerBound` in the secondary constant $c$. -/
theorem HasRosserSchoenfeldPrimeLowerBound.mono {c₁ c₂ : ℝ}
    (h : HasRosserSchoenfeldPrimeLowerBound c₂) (hc : c₁ ≤ c₂) :
    HasRosserSchoenfeldPrimeLowerBound c₁ := by
  intro x hx; have : 0 < Real.log x := Real.log_pos (by linarith)
  refine (?_ : _ ≤ x / Real.log x * (1 + c₂ / (2 * Real.log x))).trans (h x hx); gcongr

/-- Monotonicity of `Nat.HasRosserSchoenfeldNthPrimeLowerBound` in the leading constant $c$. -/
theorem HasRosserSchoenfeldNthPrimeLowerBound.mono {c₁ c₂ : ℝ}
    (h : HasRosserSchoenfeldNthPrimeLowerBound c₂) (hc : c₁ ≤ c₂) :
    HasRosserSchoenfeldNthPrimeLowerBound c₁ := by
  intro n
  have : 0 ≤ Real.log (n + 1 : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 n)
  refine (?_ : _ ≤ c₂ * (n + 1 : ℝ) * Real.log (n + 1 : ℝ)).trans (h n); gcongr

/-- Equivalence between `Nat.RosserSchoenfeldPrimeCountingBound` and $c = 1$. -/
@[simp, grind =]
theorem rosserSchoenfeldPrimeCountingBound_iff_hasLowerBound :
    RosserSchoenfeldPrimeCountingBound ↔ HasRosserSchoenfeldPrimeLowerBound 1 := by
  simp only [rosserSchoenfeldPrimeCountingBound_iff, hasRosserSchoenfeldPrimeLowerBound_iff]

/-- `Nat.RosserSchoenfeldPrimeCountingBound` implies `Nat.HasRosserSchoenfeldPrimeLowerBound c`
for $c \le 1$. -/
theorem hasRosserSchoenfeldPrimeLowerBound_of_rosserSchoenfeld
    (hRS : RosserSchoenfeldPrimeCountingBound) {c : ℝ} (hc : c ≤ 1) :
    HasRosserSchoenfeldPrimeLowerBound c :=
  (rosserSchoenfeldPrimeCountingBound_iff_hasLowerBound.mp hRS).mono hc

/-- Equivalence between `Nat.RosserSchoenfeldNthPrimeBound` and $c = 1$. -/
@[simp, grind =]
theorem rosserSchoenfeldNthPrimeBound_iff_hasLowerBound :
    RosserSchoenfeldNthPrimeBound ↔ HasRosserSchoenfeldNthPrimeLowerBound 1 := by
  simp only [rosserSchoenfeldNthPrimeBound_iff, hasRosserSchoenfeldNthPrimeLowerBound_iff, one_mul]

/-- `Nat.RosserSchoenfeldNthPrimeBound` implies `Nat.HasRosserSchoenfeldNthPrimeLowerBound c`
for $c \le 1$. -/
theorem hasRosserSchoenfeldNthPrimeLowerBound_of_rosserSchoenfeld
    (hNth : RosserSchoenfeldNthPrimeBound) {c : ℝ} (hc : c ≤ 1) :
    HasRosserSchoenfeldNthPrimeLowerBound c :=
  (rosserSchoenfeldNthPrimeBound_iff_hasLowerBound.mp hNth).mono hc

/-- Unconditional positive witness: `Nat.HasRosserSchoenfeldNthPrimeLowerBound (1 / 8)`. -/
theorem hasRosserSchoenfeldNthPrimeLowerBound_one_eighth :
    HasRosserSchoenfeldNthPrimeLowerBound (1 / 8) := by
  intro n; set p : ℕ := Nat.nth Nat.Prime n
  have hp_ge : n + 2 ≤ p := Nat.add_two_le_nth_prime n
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hp0 : (0 : ℝ) < p := _root_.zero_lt_one.trans hp1
  have hlog_le : Real.log (n + 1 : ℝ) ≤ Real.log p :=
    Real.log_le_log (by positivity) (by exact_mod_cast (by omega : n + 1 ≤ p))
  have hcheb := Chebyshev.pi_le_log4_mul_div hp1
  rw [Nat.floor_natCast, show p.primeCounting = n + 1 from Nat.primeCounting_nth_prime n,
    Nat.cast_add, Nat.cast_one] at hcheb
  have hlogp_pos : 0 < Real.log p := Real.log_pos hp1
  have hmul_cheb : (n + 1 : ℝ) * Real.log p ≤ 2 * Real.log 4 * p + Real.sqrt p * Real.log p := by
    have h1 := mul_le_mul_of_nonneg_right hcheb hlogp_pos.le
    have hrew : (Real.log 4 * (p : ℝ) / Real.log (Real.sqrt p) + Real.sqrt p) * Real.log p =
        2 * Real.log 4 * p + Real.sqrt p * Real.log p := by
      rw [Real.log_sqrt hp0.le]; have : Real.log p ≠ 0 := hlogp_pos.ne'; field_simp
    linarith
  have hsqrt_log : Real.sqrt p * Real.log p ≤ 2 * p := by
    have hls : Real.log (Real.sqrt p) ≤ Real.sqrt p :=
      (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp0)).trans (by linarith)
    nlinarith [Real.log_sqrt hp0.le, Real.mul_self_sqrt hp0.le]
  have hlog4_p : 2 * Real.log 4 * p ≤ 4 * p := by
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    exact mul_le_mul_of_nonneg_right (by linarith [Real.log_two_lt_d9]) hp0.le
  linarith [mul_le_mul_of_nonneg_left hlog_le (by positivity : (0 : ℝ) ≤ n + 1)]

/-- Unconditional negative witness: `Nat.HasRosserSchoenfeldNthPrimeLowerBound 4` is false. -/
theorem not_hasRosserSchoenfeldNthPrimeLowerBound_four :
    ¬ HasRosserSchoenfeldNthPrimeLowerBound 4 := by
  intro h; have h1 := h 1
  rw [Nat.nth_prime_one_eq_three] at h1; norm_num at h1; linarith [Real.log_two_gt_d9]

/-- Unconditional negative witness: `Nat.HasRosserSchoenfeldPrimeLowerBound 20` is false. -/
theorem not_hasRosserSchoenfeldPrimeLowerBound_twenty :
    ¬ HasRosserSchoenfeldPrimeLowerBound 20 := by
  intro h; have h59 := h 59 le_rfl
  rw [show ⌊(59 : ℝ)⌋₊ = 59 by norm_num, show (59 : ℕ).primeCounting = 17 by decide] at h59
  have hlog_pos : 0 < Real.log (59 : ℝ) := Real.log_pos (by norm_num)
  have hlog_lt : Real.log (59 : ℝ) < 6 := by
    have hle : Real.log (59 : ℝ) ≤ 6 * Real.log 2 := by
      simpa [Real.log_pow] using Real.log_le_log (by norm_num) (by norm_num : (59 : ℝ) ≤ 2 ^ 6)
    linarith [Real.log_two_lt_d9]
  have h1 : (59 : ℝ) / 6 < 59 / Real.log 59 := div_lt_div_of_pos_left (by norm_num) hlog_pos hlog_lt
  have h2 : 1 + (20 : ℝ) / 12 < 1 + 20 / (2 * Real.log 59) := by gcongr; linarith
  nlinarith

end WitnessesAndBridges

section Consequences

private lemma div_lt_log_of_pow_lt {x : ℝ} {a b : ℕ} (hx : 0 < x) (hb : 0 < b)
    (h : (68 / 25 : ℝ) ^ a < x ^ b) : (a : ℝ) / b < Real.log x := by
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have hexp_le : Real.exp a ≤ (68 / 25 : ℝ) ^ a := by
    rw [← mul_one (a : ℝ), Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) a
  have hpow_eq : x ^ b = Real.exp (b * Real.log x) := by rw [Real.exp_natCast_mul, Real.exp_log hx]
  exact (div_lt_iff₀ hb_pos).mpr (by linarith [Real.exp_lt_exp.mp (hexp_le.trans_lt (hpow_eq ▸ h))])

private lemma log_lt_div_of_pow_lt {x : ℝ} {a b : ℕ} (hx : 0 < x) (hb : 0 < b)
    (h : x ^ b < (2718 / 1000 : ℝ) ^ a) : Real.log x < (a : ℝ) / b := by
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have hexp_ge : (2718 / 1000 : ℝ) ^ a ≤ Real.exp a := by
    rw [← mul_one (a : ℝ), Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) a
  have hpow_eq : x ^ b = Real.exp (b * Real.log x) := by rw [Real.exp_natCast_mul, Real.exp_log hx]
  exact (lt_div_iff₀ hb_pos).mpr (by linarith [Real.exp_lt_exp.mp ((hpow_eq ▸ h).trans_le hexp_ge)])

/-- Integer specialization of `Nat.RosserSchoenfeldPrimeCountingBound` ($m \ge 59$). -/
theorem div_log_mul_le_primeCounting_of_rosserSchoenfeld
    (hRS : RosserSchoenfeldPrimeCountingBound) {m : ℕ} (hm : 59 ≤ m) :
    (m : ℝ) / Real.log (m : ℝ) * (1 + 1 / (2 * Real.log (m : ℝ))) ≤ (m.primeCounting : ℝ) := by
  simpa using div_log_mul_le_primeCounting_floor_of_rosserSchoenfeld hRS m (by exact_mod_cast hm)

private lemma div_log_add_one_le_of_small_prime {p : ℕ} (hp : p.Prime) (hp19 : 19 ≤ p)
    (hp59 : p < 59) : (p : ℝ) / Real.log (p : ℝ) + 1 ≤ (p.primeCounting : ℝ) := by
  have hsmall (k : ℕ) (hk : p.primeCounting = k + 1) (hk0 : 0 < k)
      (hpow : (68 / 25 : ℝ) ^ p < (p : ℝ) ^ k) :
      (p : ℝ) / Real.log (p : ℝ) + 1 ≤ (p.primeCounting : ℝ) := by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk0
    have hlog_gt : (p : ℝ) / k < Real.log p := div_lt_log_of_pow_lt hp0 hk0 hpow
    have hlog_pos : 0 < Real.log p := (_root_.div_pos hp0 hk_pos).trans hlog_gt
    have hdiv_lt : (p : ℝ) / Real.log p < k :=
      (div_lt_iff₀ hlog_pos).mpr (by linarith [(div_lt_iff₀ hk_pos).mp hlog_gt])
    rw [hk, Nat.cast_add, Nat.cast_one]; linarith
  have hmem : p ∈ ({19, 23, 29, 31, 37, 41, 43, 47, 53} : Finset ℕ) := by
    rw [← (by decide : (Ico 19 59).filter Nat.Prime = {19, 23, 29, 31, 37, 41, 43, 47, 53})]
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hp19, hp59⟩, hp⟩
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hsmall 7 (by decide) (by decide) (by norm_num)
  · exact hsmall 8 (by decide) (by decide) (by norm_num)
  · exact hsmall 9 (by decide) (by decide) (by norm_num)
  · exact hsmall 10 (by decide) (by decide) (by norm_num)
  · exact hsmall 11 (by decide) (by decide) (by norm_num)
  · exact hsmall 12 (by decide) (by decide) (by norm_num)
  · exact hsmall 13 (by decide) (by decide) (by norm_num)
  · exact hsmall 14 (by decide) (by decide) (by norm_num)
  · exact hsmall 15 (by decide) (by decide) (by norm_num)

/-- Full-range prime-counting lower bound for primes $p \ge 19$: assuming
`Nat.RosserSchoenfeldPrimeCountingBound`, $\frac{p}{\log p} + 1 \le \pi(p)$. -/
theorem div_log_add_one_le_primeCounting_of_rosserSchoenfeld
    (hRS : RosserSchoenfeldPrimeCountingBound) {p : ℕ} (hp : p.Prime) (hp19 : 19 ≤ p) :
    (p : ℝ) / Real.log (p : ℝ) + 1 ≤ (p.primeCounting : ℝ) := by
  by_cases hp59 : 59 ≤ p
  · have hmain := div_log_mul_le_primeCounting_of_rosserSchoenfeld hRS hp59
    have hx59 : (59 : ℝ) ≤ p := Nat.cast_le.mpr hp59
    let x : ℝ := (p : ℝ)
    have hx0 : 0 < x := by linarith
    let s : ℝ := Real.sqrt x
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hx0
    have hs_sq : s ^ 2 = x := Real.sq_sqrt hx0.le
    have hs_ge : 132 / 25 ≤ s := by nlinarith
    have hlog_s8 : Real.log (s / 8) ≤ s / 8 - 1 :=
      Real.log_le_sub_one_of_pos (_root_.div_pos hs_pos (by norm_num))
    have hlog_s8_eq : Real.log (s / 8) = Real.log x / 2 - 3 * Real.log 2 := by
      rw [Real.log_div hs_pos.ne' (by norm_num), Real.log_sqrt hx0.le,
        show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; ring
    have hlog_ub : Real.log x ≤ 2 / 3 * s := by linarith [Real.log_two_lt_d9]
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have h2log_sq : 2 * Real.log x ^ 2 ≤ x :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_pos.le hlog_ub 2) zero_le_two).trans
        (by nlinarith)
    have hone_le : 1 ≤ x / (2 * Real.log x ^ 2) := (one_le_div (by positivity)).mpr h2log_sq
    have hrew : x / Real.log x * (1 + 1 / (2 * Real.log x)) =
        x / Real.log x + x / (2 * Real.log x ^ 2) := by
      have : Real.log x ≠ 0 := hlog_pos.ne'; field_simp
    linarith
  · exact div_log_add_one_le_of_small_prime hp hp19 (not_le.mp hp59)

/-- Strict prime-counting lower bound for primes $p \ge 19$: assuming
`Nat.RosserSchoenfeldPrimeCountingBound`, $\frac{p}{\log p} \le \pi'(p)$. -/
theorem div_log_le_primeCounting'_of_rosserSchoenfeld
    (hRS : RosserSchoenfeldPrimeCountingBound) {p : ℕ} (hp : p.Prime) (hp19 : 19 ≤ p) :
    (p : ℝ) / Real.log (p : ℝ) ≤ (p.primeCounting' : ℝ) := by
  have heq : p.primeCounting = p.primeCounting' + 1 := by
    rw [primeCounting_eq_primeCounting'_succ, primeCounting', Nat.count_succ, ite_eq_left hp]
  have h := div_log_add_one_le_primeCounting_of_rosserSchoenfeld hRS hp hp19
  rw [heq, Nat.cast_add, Nat.cast_one] at h; linarith

/-- One-indexed prime lower bound: assuming `Nat.RosserSchoenfeldNthPrimeBound`, for every
$k \ge 1$, $k \log k \le p_{k - 1}$. -/
theorem mul_log_le_nth_prime_sub_one_of_rosserSchoenfeld
    (hNth : RosserSchoenfeldNthPrimeBound) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * Real.log (k : ℝ) ≤ (Nat.nth Nat.Prime (k - 1) : ℝ) := by
  cases k with
  | zero => omega
  | succ n => simpa using mul_log_le_nth_prime_of_rosserSchoenfeld hNth n

/-- Zero-indexed prime reciprocal upper bound ($n \ge 1$). -/
theorem nth_prime_inv_le_of_rosserSchoenfeld
    (hNth : RosserSchoenfeldNthPrimeBound) {n : ℕ} (hn : 1 ≤ n) :
    (Nat.nth Nat.Prime n : ℝ)⁻¹ ≤ ((n + 1 : ℝ) * Real.log (n + 1 : ℝ))⁻¹ :=
  inv_anti₀ (mul_pos (by positivity) (Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))))
    (mul_log_le_nth_prime_of_rosserSchoenfeld hNth n)

/-- One-indexed prime reciprocal upper bound ($k \ge 2$). -/
theorem nth_prime_sub_one_inv_le_of_rosserSchoenfeld
    (hNth : RosserSchoenfeldNthPrimeBound) {k : ℕ} (hk : 2 ≤ k) :
    (Nat.nth Nat.Prime (k - 1) : ℝ)⁻¹ ≤ ((k : ℝ) * Real.log (k : ℝ))⁻¹ := by
  cases k with
  | zero => omega
  | succ n => simpa using nth_prime_inv_le_of_rosserSchoenfeld hNth (by omega)

/-- Index-form prime-square reciprocal tail bound ($q \ge 7$) from
`Nat.RosserSchoenfeldNthPrimeBound`. -/
theorem primeSqTailSum_lt_primeSqLogAux_of_rosserSchoenfeld
    (hNth : RosserSchoenfeldNthPrimeBound) {q : ℕ} (hq : 7 ≤ q) :
    primeSqTailSum q < primeSqLogAux (q.primeCounting' : ℝ) := by
  let M : ℕ := q.primeCounting'
  have hM3 : 3 ≤ M := (by decide : (7 : ℕ).primeCounting' = 3) ▸ Nat.monotone_primeCounting' hq
  have hy3 (k : ℕ) : 3 ≤ (M : ℝ) + k := by exact_mod_cast Nat.le_add_right_of_le hM3
  let g : ℕ → ℝ := fun k ↦ 1 / (((M : ℝ) + k + 1) * Real.log ((M : ℝ) + k + 1)) ^ 2
  let B : ℕ → ℝ := fun k ↦ primeSqLogAux ((M : ℝ) + k)
  have hg_step (k : ℕ) : g k < B k - B (k + 1) := by
    simpa [g, B, add_assoc] using one_div_mul_log_sq_lt_sub_primeSqLogAux (hy3 k)
  have hB_nn (K : ℕ) : 0 ≤ B K := (primeSqLogAux_pos (hy3 K)).le
  have hdom (k : ℕ) : (1 : ℝ) / (Nat.nth Nat.Prime (M + k) : ℝ) ^ 2 ≤ g k := by
    have hnth : ((M : ℝ) + k + 1) * Real.log ((M : ℝ) + k + 1) ≤
        (Nat.nth Nat.Prime (M + k) : ℝ) := by
      simpa [add_assoc] using mul_log_le_nth_prime_of_rosserSchoenfeld hNth (M + k)
    have hpos : 0 < ((M : ℝ) + k + 1) * Real.log ((M : ℝ) + k + 1) :=
      mul_pos (by positivity) (Real.log_pos (by linarith [hy3 k]))
    exact one_div_le_one_div_of_le (pow_pos hpos 2) (pow_le_pow_left₀ hpos.le hnth 2)
  have hg_sum : Summable g :=
    summable_of_sum_range_le (fun k ↦ by dsimp [g]; positivity) (c := B 0) fun K ↦
      (sum_le_sum fun k _ ↦ (hg_step k).le).trans
        ((sum_range_sub' B K).trans_le (sub_le_self _ (hB_nn K)))
  have hnth_sum : Summable (fun k : ℕ ↦ (1 : ℝ) / (Nat.nth Nat.Prime (M + k) : ℝ) ^ 2) :=
    hg_sum.of_nonneg_of_le (fun _ ↦ by positivity) hdom
  have hg_shift_le : (∑' k : ℕ, g (k + 1)) ≤ B 1 :=
    ((summable_nat_add_iff 1).mpr hg_sum).tsum_le_of_sum_range_le fun K ↦
      (sum_le_sum fun k _ ↦ (hg_step (k + 1)).le).trans
        ((sum_range_sub' (fun k ↦ B (k + 1)) K).trans_le (sub_le_self _ (hB_nn (K + 1))))
  have htsum_lt : (∑' k : ℕ, g k) < B 0 := by rw [hg_sum.tsum_eq_zero_add]; linarith [hg_step 0]
  exact (primeSqTailSum_eq_tsum_nth_prime q).trans_lt
    ((hnth_sum.tsum_le_tsum hdom hg_sum).trans_lt (htsum_lt.trans_eq (by simp [B, M])))

private lemma primeSqLogAux_antitone {y₁ y₂ : ℝ} (hy₁ : 3 ≤ y₁) (hy : y₁ ≤ y₂) :
    primeSqLogAux y₂ ≤ primeSqLogAux y₁ := by
  have hL₁ : 1 < Real.log y₁ := one_lt_log_of_three_le hy₁
  have hL_le : Real.log y₁ ≤ Real.log y₂ := Real.log_le_log (by linarith) hy
  exact one_div_le_one_div_of_le (primeSqLogAux_denom_pos hy₁)
    (mul_le_mul hy (by nlinarith) (by nlinarith) (by linarith))

private lemma primeSqTailSum_eq_sum_Ico_add {q N : ℕ} (hqN : q ≤ N) :
    primeSqTailSum q = (∑ p ∈ (Ico q N).filter Nat.Prime, 1 / (p : ℝ) ^ 2) + primeSqTailSum N := by
  let S : Finset ℕ := (Ico q N).filter Nat.Prime
  let f₁ : ℕ → ℝ := fun p ↦ if p ∈ S then 1 / (p : ℝ) ^ 2 else 0
  let f₂ : ℕ → ℝ := fun p ↦ if p.Prime ∧ N ≤ p then 1 / (p : ℝ) ^ 2 else 0
  have hf₁ : Summable f₁ := summable_of_ne_finset_zero fun _ hp ↦ ite_eq_right hp
  have hpt (p : ℕ) : (if p.Prime ∧ q ≤ p then 1 / (p : ℝ) ^ 2 else 0) = f₁ p + f₂ p := by
    dsimp [f₁, f₂, S]; simp only [mem_filter, mem_Ico]
    by_cases hp : p.Prime ∧ q ≤ p
    · by_cases hpN : p < N
      · rw [ite_eq_left hp, ite_eq_left ⟨⟨hp.2, hpN⟩, hp.1⟩, ite_eq_right (by omega), add_zero]
      · rw [ite_eq_left hp, ite_eq_right (by omega), ite_eq_left ⟨hp.1, by omega⟩, zero_add]
    · rw [ite_eq_right hp, ite_eq_right (fun h ↦ hp ⟨h.2, h.1.1⟩),
        ite_eq_right (fun h ↦ hp ⟨h.1, hqN.trans h.2⟩), add_zero]
  rw [primeSqTailSum_def, show (fun p : ℕ ↦ if p.Prime ∧ q ≤ p then 1 / (p : ℝ) ^ 2 else 0) =
      fun p ↦ f₁ p + f₂ p from funext hpt, hf₁.tsum_add (summable_primeSqTailTerm N),
    tsum_eq_sum fun _ hp ↦ ite_eq_right hp, sum_congr rfl fun _ hp ↦ ite_eq_left hp,
    primeSqTailSum_def]

private lemma primeSqTailSum_lt_of_small_prime (hNth : RosserSchoenfeldNthPrimeBound)
    {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (hq19 : q < 19) :
    primeSqTailSum q < 1 / ((q : ℝ) * Real.log (q : ℝ)) *
      (1 + 2 * Real.log (Real.log (q : ℝ)) / Real.log (q : ℝ)) := by
  have h19_lt : primeSqTailSum 19 < 100 / 3787 := by
    have haux := primeSqTailSum_lt_primeSqLogAux_of_rosserSchoenfeld hNth (by decide : 7 ≤ 19)
    rw [show (19 : ℕ).primeCounting' = 7 by decide, Nat.cast_ofNat] at haux
    have hlog7 : (19 : ℝ) / 10 < Real.log 7 :=
      div_lt_log_of_pow_lt (by norm_num) (by decide) (by norm_num)
    refine haux.trans ?_
    rw [primeSqLogAux_def, div_lt_div_iff₀ (primeSqLogAux_denom_pos (by norm_num)) (by norm_num)]
    nlinarith
  have hcheck (a b : ℕ) (hb : 0 < b) (hpow : (q : ℝ) ^ b < (2718 / 1000 : ℝ) ^ a)
      (ll_lo : ℝ) (hll : ll_lo ≤ Real.log (Real.log (q : ℝ))) (hll_nn : 0 ≤ ll_lo)
      (hnum : (∑ p ∈ (Ico q 19).filter Nat.Prime, 1 / (p : ℝ) ^ 2) + 100 / 3787 ≤
        1 / ((q : ℝ) * ((a : ℝ) / b)) * (1 + 2 * ll_lo / ((a : ℝ) / b))) :
      primeSqTailSum q < 1 / ((q : ℝ) * Real.log (q : ℝ)) *
        (1 + 2 * Real.log (Real.log (q : ℝ)) / Real.log (q : ℝ)) := by
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
    have hlog_lt : Real.log (q : ℝ) < (a : ℝ) / b := log_lt_div_of_pow_lt hq0 hb hpow
    have hlog_pos : 0 < Real.log (q : ℝ) :=
      _root_.zero_lt_one.trans (one_lt_log_of_three_le (by exact_mod_cast hq3))
    rw [primeSqTailSum_eq_sum_Ico_add hq19.le]
    refine (by linarith : _ < 1 / ((q : ℝ) * ((a : ℝ) / b)) *
        (1 + 2 * ll_lo / ((a : ℝ) / b))).trans_le ?_
    have h1 := one_div_le_one_div_of_le (mul_pos hq0 hlog_pos)
      (mul_le_mul_of_nonneg_left hlog_lt.le hq0.le)
    have h2 : 1 + 2 * ll_lo / ((a : ℝ) / b) ≤
        1 + 2 * Real.log (Real.log (q : ℝ)) / Real.log (q : ℝ) :=
      add_le_add_right (div_le_div₀ (by linarith) (by linarith) hlog_pos hlog_lt.le) 1
    have hab_pos : 0 < (a : ℝ) / b := hlog_pos.trans hlog_lt
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hll_pos : 0 ≤ Real.log (Real.log (q : ℝ)) :=
    (Real.log_pos (one_lt_log_of_three_le (by exact_mod_cast hq3))).le
  have hll_ge11 (hq11 : 11 ≤ q) : (69 / 100 : ℝ) ≤ Real.log (Real.log (q : ℝ)) := by
    have h11 : (2 : ℝ) < Real.log 11 := by
      simpa using div_lt_log_of_pow_lt (x := 11) (a := 2) (b := 1)
        (by norm_num) (by decide) (by norm_num)
    have hlog2 := h11.trans_le (Real.log_le_log (by norm_num) (Nat.cast_le.mpr hq11))
    linarith [Real.log_lt_log two_pos hlog2, Real.log_two_gt_d9]
  have hmem : q ∈ ({3, 5, 7, 11, 13, 17} : Finset ℕ) := by
    rw [← (by decide : (Ico 3 19).filter Nat.Prime = {3, 5, 7, 11, 13, 17})]
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hq3, hq19⟩, hq⟩
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hcheck 6 5 (by decide) (by norm_num) 0 hll_pos le_rfl
      (by rw [show (Ico 3 19).filter Nat.Prime = {3, 5, 7, 11, 13, 17} by decide]; norm_num)
  · exact hcheck 5 3 (by decide) (by norm_num) 0 hll_pos le_rfl
      (by rw [show (Ico 5 19).filter Nat.Prime = {5, 7, 11, 13, 17} by decide]; norm_num)
  · exact hcheck 2 1 (by decide) (by norm_num) 0 hll_pos le_rfl
      (by rw [show (Ico 7 19).filter Nat.Prime = {7, 11, 13, 17} by decide]; norm_num)
  · exact hcheck 5 2 (by decide) (by norm_num) (69 / 100) (hll_ge11 le_rfl) (by norm_num)
      (by rw [show (Ico 11 19).filter Nat.Prime = {11, 13, 17} by decide]; norm_num)
  · exact hcheck 13 5 (by decide) (by norm_num) (69 / 100) (hll_ge11 (by decide)) (by norm_num)
      (by rw [show (Ico 13 19).filter Nat.Prime = {13, 17} by decide]; norm_num)
  · have hll17 : (1 : ℝ) ≤ Real.log (Real.log (17 : ℝ)) := by
      have h16 : 4 * Real.log 2 < Real.log (17 : ℝ) := by
        simpa [Real.log_pow] using Real.log_lt_log (by norm_num) (by norm_num : (2 : ℝ) ^ 4 < 17)
      exact ((Real.lt_log_iff_exp_lt (Real.log_pos (by norm_num))).mpr
        (by linarith [Real.log_two_gt_d9, Real.exp_one_lt_d9])).le
    exact hcheck 29 10 (by decide) (by norm_num) 1 hll17 (by norm_num)
      (by rw [show (Ico 17 19).filter Nat.Prime = {17} by decide]; norm_num)

/-- Explicit prime-square reciprocal tail upper bound: assuming
`Nat.RosserSchoenfeldPrimeCountingBound` and `Nat.RosserSchoenfeldNthPrimeBound`, every prime
$q \ge 3$ satisfies $M(q) < \frac{1}{q \log q}\bigl(1 + \frac{2 \log\log q}{\log q}\bigr)$. -/
theorem primeSqTailSum_lt_of_rosserSchoenfeld
    (hPi : RosserSchoenfeldPrimeCountingBound) (hNth : RosserSchoenfeldNthPrimeBound)
    {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) :
    primeSqTailSum q < 1 / ((q : ℝ) * Real.log (q : ℝ)) *
      (1 + 2 * Real.log (Real.log (q : ℝ)) / Real.log (q : ℝ)) := by
  by_cases hq19 : 19 ≤ q
  · have hlt_aux := primeSqTailSum_lt_primeSqLogAux_of_rosserSchoenfeld hNth (by omega : 7 ≤ q)
    have hpi'_ge := div_log_le_primeCounting'_of_rosserSchoenfeld hPi hq hq19
    have hx19 : (19 : ℝ) ≤ q := Nat.cast_le.mpr hq19
    let x : ℝ := (q : ℝ)
    have hx0 : 0 < x := by linarith
    set L : ℝ := Real.log x
    have hL_gt_e : Real.exp 1 < L := by
      have h16 : 4 * Real.log 2 < L := by
        simpa [Real.log_pow] using Real.log_lt_log (by norm_num) (by linarith : (2 : ℝ) ^ 4 < x)
      linarith [Real.log_two_gt_d9, Real.exp_one_lt_d9]
    have hL_pos : 0 < L := (Real.exp_pos 1).trans hL_gt_e
    set u : ℝ := Real.log L
    have hu1 : 1 < u := (Real.lt_log_iff_exp_lt hL_pos).mpr hL_gt_e
    have hy0_ge3 : 3 ≤ x / L := by
      have hlog8 : Real.log (x / 8) ≤ x / 8 - 1 := Real.log_le_sub_one_of_pos (by linarith)
      have hlog8_eq : Real.log (x / 8) = L - 3 * Real.log 2 := by
        rw [Real.log_div hx0.ne' (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
        ring
      exact (le_div_iff₀ hL_pos).mpr (by linarith [Real.log_two_lt_d9])
    refine (hlt_aux.trans_le (primeSqLogAux_antitone hy0_ge3 hpi'_ge)).trans_le ?_
    let P : ℝ := 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24
    have hP_le_L : P ≤ L := by
      have ht := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ u) 5
      simp only [sum_range_succ, sum_range_zero, Nat.factorial] at ht
      rw [Real.exp_log hL_pos] at ht; dsimp [P]; linarith
    set v : ℝ := u - 1
    have hv : 0 ≤ v := by linarith
    have hu_eq : u = v + 1 := by ring
    have h2P_pos : 0 ≤ 2 * P - (3 * u ^ 2 - 2 * u + 2) := by
      rw [show 2 * P - (3 * u ^ 2 - 2 * u + 2) =
          29 / 12 + v * (2 / 3 * (v - 3 / 8) ^ 2 + 119 / 96) + v ^ 4 / 12 by
        dsimp [P]; rw [hu_eq]; ring]; positivity
    have hQ_pos : 0 ≤ P * (2 * P - (3 * u ^ 2 - 2 * u + 2)) + (2 * u ^ 3 - 4 * u ^ 2 - 4 * u) := by
      rw [show P * (2 * P - (3 * u ^ 2 - 2 * u + 2)) + (2 * u ^ 3 - 4 * u ^ 2 - 4 * u) =
          157 / 288 + 73 / 18 * v + 65 / 9 * v ^ 2 + 89 / 18 * v ^ 3 + 277 / 144 * v ^ 4 +
            17 / 18 * v ^ 5 + 11 / 36 * v ^ 6 + 1 / 18 * v ^ 7 + 1 / 288 * v ^ 8 by
        dsimp [P]; rw [hu_eq]; ring]; positivity
    have hL3 : L ^ 3 ≤ (L + 2 * u) * ((L - u) ^ 2 + 2 * (L - u) - 2) := by
      have hprod := mul_le_mul hP_le_L (by linarith : 2 * P - (3 * u ^ 2 - 2 * u + 2) ≤
        2 * L - (3 * u ^ 2 - 2 * u + 2)) h2P_pos hL_pos.le
      have hid : (L + 2 * u) * ((L - u) ^ 2 + 2 * (L - u) - 2) - L ^ 3 =
          L * (2 * L - (3 * u ^ 2 - 2 * u + 2)) + (2 * u ^ 3 - 4 * u ^ 2 - 4 * u) := by ring
      linarith
    rw [primeSqLogAux_def, show 1 / (x * L) * (1 + 2 * u / L) = (L + 2 * u) / (x * L ^ 2) by
      have : x ≠ 0 := hx0.ne'; have : L ≠ 0 := hL_pos.ne'; field_simp]
    rw [div_le_div_iff₀ (primeSqLogAux_denom_pos hy0_ge3) (mul_pos hx0 (sq_pos_of_pos hL_pos)),
      one_mul, Real.log_div hx0.ne' hL_pos.ne']
    calc x * L ^ 2
        = x / L * L ^ 3 := by have : L ≠ 0 := hL_pos.ne'; field_simp
      _ ≤ x / L * ((L + 2 * u) * ((L - u) ^ 2 + 2 * (L - u) - 2)) :=
          mul_le_mul_of_nonneg_left hL3 (div_nonneg hx0.le hL_pos.le)
      _ = (L + 2 * u) * (x / L * ((L - u) ^ 2 + 2 * (L - u) - 2)) := by ring
  · exact primeSqTailSum_lt_of_small_prime hNth hq hq3 (not_le.mp hq19)

/-- Explicit strict upper bound on $\log E(q)$ for primes $q \ge 3$ under both Rosser–Schoenfeld
bounds. -/
theorem log_primeEulerSqTailProd_lt_of_rosserSchoenfeld
    (hPi : RosserSchoenfeldPrimeCountingBound) (hNth : RosserSchoenfeldNthPrimeBound)
    {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) :
    Real.log (primeEulerSqTailProd q) < 1 / ((q : ℝ) * Real.log (q : ℝ)) *
      (1 + 2 * Real.log (Real.log (q : ℝ)) / Real.log (q : ℝ)) + 4 / (q : ℝ) ^ 3 := by
  linarith [log_primeEulerSqTailProd_le_primeSqTailSum_add hq3,
    primeSqTailSum_lt_of_rosserSchoenfeld hPi hNth hq hq3]

/-- Non-strict upper bound on $\log E(q)$ for primes $q \ge 3$ under both Rosser–Schoenfeld
bounds. -/
theorem log_primeEulerSqTailProd_le_of_rosserSchoenfeld
    (hPi : RosserSchoenfeldPrimeCountingBound) (hNth : RosserSchoenfeldNthPrimeBound)
    {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) :
    Real.log (primeEulerSqTailProd q) ≤ 1 / ((q : ℝ) * Real.log (q : ℝ)) *
      (1 + 2 * Real.log (Real.log (q : ℝ)) / Real.log (q : ℝ)) + 4 / (q : ℝ) ^ 3 :=
  (log_primeEulerSqTailProd_lt_of_rosserSchoenfeld hPi hNth hq hq3).le

end Consequences

end Nat
