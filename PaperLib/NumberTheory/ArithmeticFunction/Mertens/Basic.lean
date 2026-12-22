module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# The Mertens Function, Mertens's Conjecture, and Elementary Persistence Bounds

This module develops the elementary foundations of the summatory Möbius (Mertens) function
$M(x) = \sum_{1 \le n \le x} \mu(n)$, its normalized quotient $q(x) = M(x) x^{-1/2}$, Mertens's
conjecture $|M(x)| < x^{1/2}$ ($x > 1$), the smallest counterexample $\mathfrak{x}$, two-sided
shift persistence of counterexamples, and the canonical open iterated-logarithm growth-rate
conjecture predicate `PaperLib.ArithmeticFunction.MertensIteratedLogGrowth`.

Every theorem in this module is proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.ArithmeticFunction.mertensNat`, `PaperLib.ArithmeticFunction.mertens`,
  `PaperLib.ArithmeticFunction.mertensQuotient`,
  `PaperLib.ArithmeticFunction.MertensConjecture`,
  `PaperLib.ArithmeticFunction.mertensCounterexampleSet`,
  `PaperLib.ArithmeticFunction.smallestMertensCounterexample`:
  summatory Möbius functions, normalized quotient $q(x)$, Mertens's conjecture, counterexample set,
  and smallest counterexample $\mathfrak{x}$.
- `PaperLib.ArithmeticFunction.mertens_eq_cast_mertensNat`,
  `PaperLib.ArithmeticFunction.mertens_natCast`,
  `PaperLib.ArithmeticFunction.mertensNat_succ`,
  `PaperLib.ArithmeticFunction.abs_mertensNat_add_sub_le`,
  `PaperLib.ArithmeticFunction.abs_mertensNat_le`,
  `PaperLib.ArithmeticFunction.abs_mertens_le_natFloor`,
  `PaperLib.ArithmeticFunction.abs_mertens_le`,
  `PaperLib.ArithmeticFunction.abs_mertensQuotient_le_rpow_half`,
  `PaperLib.ArithmeticFunction.mertensConjecture_iff_abs_mertensQuotient_lt_one`:
  cast bridges, step recurrence, Lipschitz step bound, trivial bounds, and quotient reformulation.
- `PaperLib.ArithmeticFunction.mertensNat_sq_lt_of_le_2500`,
  `PaperLib.ArithmeticFunction.abs_mertens_lt_rpow_half_of_le_2500`,
  `PaperLib.ArithmeticFunction.abs_mertensQuotient_lt_one_of_le_2500`:
  finite verification of $|M(x)| < x^{1/2}$ on $(1, 2500]$.
- `PaperLib.ArithmeticFunction.gt_2500_of_mem_mertensCounterexampleSet`,
  `PaperLib.ArithmeticFunction.bddBelow_mertensCounterexampleSet`,
  `PaperLib.ArithmeticFunction.natFloor_mem_mertensCounterexampleSet`,
  `PaperLib.ArithmeticFunction.not_mertensConjecture_iff_nonempty`,
  `PaperLib.ArithmeticFunction.isLeast_smallestMertensCounterexample`,
  `PaperLib.ArithmeticFunction.gt_2500_smallestMertensCounterexample`,
  `PaperLib.ArithmeticFunction.exists_nat_squarefree_smallestMertensCounterexample`:
  structure of `mertensCounterexampleSet` and squarefree integer attainment of $\mathfrak{x}$.
- `PaperLib.ArithmeticFunction.abs_mertens_sub_le_abs_mertens_add_natCast`,
  `PaperLib.ArithmeticFunction.abs_mertens_sub_le_abs_mertens_sub_natCast`,
  `PaperLib.ArithmeticFunction.le_abs_mertensQuotient_add_natCast`,
  `PaperLib.ArithmeticFunction.le_abs_mertensQuotient_sub_natCast`,
  `PaperLib.ArithmeticFunction.one_lt_sub_and_one_le_abs_mertensQuotient_sub`,
  `PaperLib.ArithmeticFunction.one_lt_sub_and_one_lt_abs_mertensQuotient_sub`,
  `PaperLib.ArithmeticFunction.one_lt_abs_mertensQuotient_add_and_sub`,
  `PaperLib.ArithmeticFunction.smallestMertensCounterexample_lt_sub_mul_rpow`:
  shift inequalities, backward and two-sided $c$-persistence ($c \in (0, 1)$), and tightened
  upper bound on $\mathfrak{x}$.
- `PaperLib.ArithmeticFunction.MertensIteratedLogGrowth`,
  `PaperLib.ArithmeticFunction.mertensIteratedLogGrowth_iff_not_isLittleO`,
  `PaperLib.ArithmeticFunction.MertensIteratedLogGrowth.mono`,
  `PaperLib.ArithmeticFunction.MertensIteratedLogGrowth.unbounded_and_not_mertensConjecture`:
  open iterated-logarithm growth conjecture, little-$o$ equivalence, monotonicity, and conditional
  refutation of `MertensConjecture` for $\theta > 0$.

## References

* Seungki Kim, Phong Q. Nguyen, *On counterexamples to the Mertens conjecture*, arXiv:2502.21021
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Asymptotics
open ArithmeticFunction

namespace PaperLib.ArithmeticFunction

/-! ### 1. Core Definitions and Unfolding API -/

/-- The integer-valued Mertens function $M_{\mathbb{N}}(N) = \sum_{n=1}^{N} \mu(n)$ summing the
Möbius function over $\{1, \dots, N\}$. -/
@[expose]
noncomputable def mertensNat (N : ℕ) : ℤ :=
  ∑ n ∈ Finset.Icc 1 N, moebius n

/-- The real-variable Mertens function $M(x) = \sum_{1 \le n \le \lfloor x \rfloor} \mu(n)$
(vanishing for $x < 1$). -/
@[expose]
noncomputable def mertens (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (moebius n : ℝ)

/-- The normalized Mertens quotient $q(x) = M(x) / x^{1 / 2}$. -/
@[expose]
noncomputable def mertensQuotient (x : ℝ) : ℝ :=
  mertens x / x ^ (1 / 2 : ℝ)

/-- **Mertens's Conjecture** (Stieltjes 1885; Mertens 1897; disproved by Odlyzko–te Riele 1985):
the assertion that $|M(x)| < x^{1 / 2}$ holds for every real $x > 1$. -/
@[expose]
def MertensConjecture : Prop :=
  ∀ x : ℝ, 1 < x → |mertens x| < x ^ (1 / 2 : ℝ)

/-- The set of real counterexamples $\{x > 1 : x^{1 / 2} \le |M(x)|\}$ to Mertens's conjecture. -/
@[expose]
def mertensCounterexampleSet : Set ℝ :=
  {x : ℝ | 1 < x ∧ x ^ (1 / 2 : ℝ) ≤ |mertens x|}

/-- The smallest real counterexample $\mathfrak{x} = \inf \{x > 1 : x^{1 / 2} \le |M(x)|\}$ to
Mertens's conjecture. -/
@[expose]
noncomputable def smallestMertensCounterexample : ℝ :=
  sInf mertensCounterexampleSet

/-- Definitional unfolding of `PaperLib.ArithmeticFunction.mertensNat`. -/
lemma mertensNat_def (N : ℕ) : mertensNat N = ∑ n ∈ Finset.Icc 1 N, moebius n := rfl

/-- Definitional unfolding of `PaperLib.ArithmeticFunction.mertens`. -/
lemma mertens_def (x : ℝ) : mertens x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (moebius n : ℝ) := rfl

/-- Definitional unfolding of `PaperLib.ArithmeticFunction.mertensQuotient`. -/
lemma mertensQuotient_def (x : ℝ) : mertensQuotient x = mertens x / x ^ (1 / 2 : ℝ) := rfl

/-- Definitional equality for `PaperLib.ArithmeticFunction.MertensConjecture`. -/
lemma mertensConjecture_def :
    MertensConjecture = ∀ x : ℝ, 1 < x → |mertens x| < x ^ (1 / 2 : ℝ) := rfl

/-- Unfolding characterization of `PaperLib.ArithmeticFunction.MertensConjecture`. -/
theorem mertensConjecture_iff :
    MertensConjecture ↔ ∀ x : ℝ, 1 < x → |mertens x| < x ^ (1 / 2 : ℝ) := Iff.rfl

/-- Definitional unfolding of `PaperLib.ArithmeticFunction.mertensCounterexampleSet`. -/
lemma mertensCounterexampleSet_def :
    mertensCounterexampleSet = {x : ℝ | 1 < x ∧ x ^ (1 / 2 : ℝ) ≤ |mertens x|} := rfl

@[simp, grind =]
theorem mem_mertensCounterexampleSet {x : ℝ} :
    x ∈ mertensCounterexampleSet ↔ 1 < x ∧ x ^ (1 / 2 : ℝ) ≤ |mertens x| := Iff.rfl

/-- Definitional unfolding of `PaperLib.ArithmeticFunction.smallestMertensCounterexample`. -/
lemma smallestMertensCounterexample_def :
    smallestMertensCounterexample = sInf mertensCounterexampleSet := rfl

/-! ### 2. Basic API, Exact Small Values, and Trivial Bounds -/

/-- The real Mertens function at `x` equals the integer Mertens function at `⌊x⌋₊` cast to `ℝ`. -/
theorem mertens_eq_cast_mertensNat (x : ℝ) : mertens x = (mertensNat ⌊x⌋₊ : ℝ) := by
  simp [mertens_def, mertensNat_def]

/-- At a natural number `n`, `mertens n` agrees with `mertensNat n` cast to `ℝ`. -/
theorem mertens_natCast (n : ℕ) : mertens n = (mertensNat n : ℝ) := by
  rw [mertens_eq_cast_mertensNat, Nat.floor_natCast]

/-- Evaluating `mertens` at `⌊x⌋₊` leaves its value unchanged. -/
theorem mertens_natFloor (x : ℝ) : mertens (⌊x⌋₊ : ℝ) = mertens x := by
  rw [mertens_natCast, mertens_eq_cast_mertensNat]

@[simp]
theorem mertensNat_zero : mertensNat 0 = 0 := by
  simp [mertensNat_def]

/-- Step recurrence $M_{\mathbb{N}}(n + 1) = M_{\mathbb{N}}(n) + \mu(n + 1)$ for all
$n \in \mathbb{N}$. -/
theorem mertensNat_succ (n : ℕ) : mertensNat (n + 1) = mertensNat n + moebius (n + 1) := by
  rw [mertensNat_def, mertensNat_def, Finset.sum_Icc_succ_top (Nat.succ_pos n)]

@[simp]
theorem mertensNat_one : mertensNat 1 = 1 := by
  rw [mertensNat_succ, mertensNat_zero, zero_add, moebius_apply_one]

/-- Exact evaluation $M_{\mathbb{N}}(2) = 0$. -/
theorem mertensNat_two : mertensNat 2 = 0 := by
  rw [mertensNat_succ 1, mertensNat_one, moebius_apply_prime Nat.prime_two]; norm_num

/-- Exact evaluation $M_{\mathbb{N}}(3) = -1$. -/
theorem mertensNat_three : mertensNat 3 = -1 := by
  rw [mertensNat_succ 2, mertensNat_two, moebius_apply_prime Nat.prime_three]; norm_num

/-- Exact evaluation $M_{\mathbb{N}}(4) = -1$. -/
theorem mertensNat_four : mertensNat 4 = -1 := by
  have h4 : moebius 4 = 0 := by
    simpa using moebius_apply_prime_pow Nat.prime_two (k := 2) (by decide)
  rw [mertensNat_succ 3, mertensNat_three, h4, add_zero]

/-- Exact evaluation $M_{\mathbb{N}}(5) = -2$. -/
theorem mertensNat_five : mertensNat 5 = -2 := by
  rw [mertensNat_succ 4, mertensNat_four, moebius_apply_prime Nat.prime_five]; norm_num

/-- Exact evaluation $M_{\mathbb{N}}(6) = -1$. -/
theorem mertensNat_six : mertensNat 6 = -1 := by
  have h6 : moebius 6 = 1 := by
    have hcop : Nat.Coprime 2 3 := by decide
    calc moebius 6 = moebius 2 * moebius 3 := isMultiplicative_moebius.map_mul_of_coprime hcop
      _ = 1 := by rw [moebius_apply_prime Nat.prime_two, moebius_apply_prime Nat.prime_three]; ring
  rw [mertensNat_succ 5, mertensNat_five, h6]; norm_num

/-- For $x < 1$, the Mertens function vanishes identically. -/
@[simp]
theorem mertens_of_lt_one {x : ℝ} (hx : x < 1) : mertens x = 0 := by
  have hfl : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx
  rw [mertens_eq_cast_mertensNat, hfl, mertensNat_zero, Int.cast_zero]

/-- Exact evaluation $M(0) = 0$. -/
theorem mertens_zero : mertens 0 = 0 := mertens_of_lt_one zero_lt_one

/-- Exact evaluation $M(1) = 1$. -/
@[simp]
theorem mertens_one : mertens 1 = 1 := by simpa using mertens_natCast 1

/-- Exact evaluation $M(2) = 0$. -/
theorem mertens_two : mertens 2 = 0 := by simpa [mertensNat_two] using mertens_natCast 2

/-- Exact evaluation $M(3) = -1$. -/
theorem mertens_three : mertens 3 = -1 := by simpa [mertensNat_three] using mertens_natCast 3

/-- Exact evaluation $M(4) = -1$. -/
theorem mertens_four : mertens 4 = -1 := by simpa [mertensNat_four] using mertens_natCast 4

/-- Exact evaluation $M(5) = -2$. -/
theorem mertens_five : mertens 5 = -2 := by simpa [mertensNat_five] using mertens_natCast 5

/-- Exact evaluation $M(6) = -1$. -/
theorem mertens_six : mertens 6 = -1 := by simpa [mertensNat_six] using mertens_natCast 6

/-- For $x < 1$, the normalized Mertens quotient vanishes identically. -/
@[simp]
theorem mertensQuotient_of_lt_one {x : ℝ} (hx : x < 1) : mertensQuotient x = 0 := by
  rw [mertensQuotient_def, mertens_of_lt_one hx, zero_div]

/-- Exact evaluation $q(0) = 0$. -/
theorem mertensQuotient_zero : mertensQuotient 0 = 0 := mertensQuotient_of_lt_one zero_lt_one

/-- Exact evaluation $q(1) = 1$. -/
@[simp]
theorem mertensQuotient_one : mertensQuotient 1 = 1 := by
  rw [mertensQuotient_def, mertens_one, Real.one_rpow, div_one]

private lemma sq_rpow_half {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  calc (x ^ (1 / 2 : ℝ)) ^ 2
      = (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := (Real.rpow_two _).symm
    _ = x ^ ((1 / 2 : ℝ) * 2) := (Real.rpow_mul hx _ _).symm
    _ = x := by norm_num

/-- For $x \ge 0$, the normalized Mertens quotient $q(x)$ equals $M(x) / \sqrt{x}$. -/
theorem mertensQuotient_eq_div_sqrt {x : ℝ} (hx : 0 ≤ x) :
    mertensQuotient x = mertens x / Real.sqrt x := by
  have hsq : (x ^ (1 / 2 : ℝ)) ^ 2 = Real.sqrt x ^ 2 := by
    rw [sq_rpow_half hx, Real.sq_sqrt hx]
  have heq : x ^ (1 / 2 : ℝ) = Real.sqrt x := by
    nlinarith [Real.rpow_nonneg hx (1 / 2 : ℝ), Real.sqrt_nonneg x]
  rw [mertensQuotient_def, heq]

/-- Discrete Lipschitz bound $|M_{\mathbb{N}}(n + k) - M_{\mathbb{N}}(n)| \le k$ for all
$n, k \in \mathbb{N}$. -/
theorem abs_mertensNat_add_sub_le (n k : ℕ) :
    |mertensNat (n + k) - mertensNat n| ≤ (k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep :
        mertensNat (n + (k + 1)) - mertensNat n =
          (mertensNat (n + k) - mertensNat n) + moebius (n + k + 1) := by
      rw [← Nat.add_assoc, mertensNat_succ]
      ring
    rw [hstep]
    calc |(mertensNat (n + k) - mertensNat n) + moebius (n + k + 1)|
        ≤ |mertensNat (n + k) - mertensNat n| + |moebius (n + k + 1)| := abs_add_le _ _
      _ ≤ (k : ℤ) + 1 := add_le_add ih abs_moebius_le_one
      _ = ((k + 1 : ℕ) : ℤ) := by push_cast; ring

/-- Trivial integer bound $|M_{\mathbb{N}}(N)| \le N$ for all $N \in \mathbb{N}$. -/
theorem abs_mertensNat_le (N : ℕ) : |mertensNat N| ≤ (N : ℤ) := by
  simpa using abs_mertensNat_add_sub_le 0 N

/-- Trivial floor bound $|M(x)| \le \lfloor x \rfloor$ for all $x \in \mathbb{R}$. -/
theorem abs_mertens_le_natFloor (x : ℝ) : |mertens x| ≤ (⌊x⌋₊ : ℝ) := by
  rw [mertens_eq_cast_mertensNat, ← Int.cast_abs, ← Int.cast_natCast]
  exact Int.cast_mono (abs_mertensNat_le ⌊x⌋₊)

/-- Trivial linear bound $|M(x)| \le x$ for all $x \ge 0$. -/
theorem abs_mertens_le {x : ℝ} (hx : 0 ≤ x) : |mertens x| ≤ x :=
  (abs_mertens_le_natFloor x).trans (Nat.floor_le hx)

/-- Trivial normalized bound $|q(x)| \le x^{1 / 2}$ for all $x \ge 0$. -/
theorem abs_mertensQuotient_le_rpow_half {x : ℝ} (hx : 0 ≤ x) :
    |mertensQuotient x| ≤ x ^ (1 / 2 : ℝ) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [mertensQuotient_zero, abs_zero, Real.zero_rpow (by norm_num)]
  · have hrp : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx_pos _
    rw [mertensQuotient_def, abs_div, abs_of_pos hrp, div_le_iff₀ hrp, ← sq, sq_rpow_half hx]
    exact abs_mertens_le hx

/-- Equivalence between Mertens's conjecture and the uniform bound $|q(x)| < 1$ for all $x > 1$. -/
theorem mertensConjecture_iff_abs_mertensQuotient_lt_one :
    MertensConjecture ↔ ∀ x : ℝ, 1 < x → |mertensQuotient x| < 1 := by
  rw [mertensConjecture_iff]
  refine forall_congr' fun x ↦ imp_congr_right fun hx ↦ ?_
  have hrp : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (zero_lt_one.trans hx) _
  rw [mertensQuotient_def, abs_div, abs_of_pos hrp, div_lt_one hrp]

/-- Characterization of `mertensCounterexampleSet` in terms of the normalized quotient $q(x)$. -/
theorem mem_mertensCounterexampleSet_iff_one_le_abs_mertensQuotient {x : ℝ} :
    x ∈ mertensCounterexampleSet ↔ 1 < x ∧ 1 ≤ |mertensQuotient x| := by
  rw [mem_mertensCounterexampleSet]
  refine and_congr_right fun hx ↦ ?_
  have hrp : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (zero_lt_one.trans hx) _
  rw [mertensQuotient_def, abs_div, abs_of_pos hrp, one_le_div hrp]

/-! ### 3. Pure-Kernel Verification up to `2500` -/

private def minFacLoop (n k : ℕ) : ℕ → ℕ
  | 0 => n
  | fuel + 1 =>
    if n < k * k then n
    else if n % k == 0 then k
    else minFacLoop n (k + 2) fuel

private def minFacFast (n : ℕ) : ℕ :=
  if n % 2 == 0 then 2 else minFacLoop n 3 n

private lemma minFacLoop_eq_minFacAux (n : ℕ) :
    ∀ fuel k, n.sqrt + 2 - k ≤ fuel → minFacLoop n k fuel = Nat.minFacAux n k
  | 0, k, hfuel => by
    rw [minFacLoop, Nat.minFacAux]
    by_cases hlt : n < k * k
    · simp [hlt]
    · exfalso
      have hk : k ≤ n.sqrt := Nat.le_sqrt.mpr (Nat.not_lt.mp hlt)
      omega
  | fuel + 1, k, hfuel => by
    rw [minFacLoop, Nat.minFacAux]
    by_cases hlt : n < k * k
    · rw [ite_eq_left hlt, ite_eq_left hlt]
    · rw [ite_eq_right hlt, ite_eq_right hlt]
      have hk : k ≤ n.sqrt := Nat.le_sqrt.mpr (Nat.not_lt.mp hlt)
      by_cases hdvd : k ∣ n
      · have hmod : (n % k == 0) = true := beq_iff_eq.mpr (Nat.dvd_iff_mod_eq_zero.mp hdvd)
        rw [ite_eq_left hmod, ite_eq_left hdvd]
      · have hmod : ¬(n % k == 0) = true := by
          rw [beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero]
          exact hdvd
        rw [ite_eq_right hmod, ite_eq_right hdvd]
        exact minFacLoop_eq_minFacAux n fuel (k + 2) (by omega)

private lemma minFacFast_eq_minFac (n : ℕ) : minFacFast n = n.minFac := by
  rw [minFacFast, Nat.minFac_eq]
  by_cases hdvd : 2 ∣ n
  · have hmod : (n % 2 == 0) = true := beq_iff_eq.mpr (Nat.dvd_iff_mod_eq_zero.mp hdvd)
    rw [ite_eq_left hmod, ite_eq_left hdvd]
  · have hmod : ¬(n % 2 == 0) = true := by
      rw [beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero]
      exact hdvd
    rw [ite_eq_right hmod, ite_eq_right hdvd]
    have hle : n.sqrt ≤ n := Nat.sqrt_le_self n
    exact minFacLoop_eq_minFacAux n n 3 (by omega)

private def moebiusFuel : ℕ → ℕ → ℤ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | _ + 1, 1 => 1
  | fuel + 1, n =>
    let p := minFacFast n
    let m := n / p
    if m % p == 0 then 0 else -moebiusFuel fuel m

/- Computable Möbius function $\mu : \mathbb{N} \to \mathbb{Z}$ evaluated by structural trial
division via least prime factors, proved equal to `ArithmeticFunction.moebius` for every
$n \in \mathbb{N}$. -/
private def moebiusComp (n : ℕ) : ℤ :=
  moebiusFuel (n + 1) n

private lemma moebiusFuel_eq_moebius :
    ∀ fuel n, n < fuel → moebiusFuel fuel n = moebius n
  | 0, _, hlt => by omega
  | fuel + 1, 0, _ => by simp [moebiusFuel]
  | fuel + 1, 1, _ => by simp [moebiusFuel]
  | fuel + 1, k + 2, hlt => by
    let n := k + 2
    have hn2 : 2 ≤ n := by omega
    have hn1 : n ≠ 1 := by omega
    change (if ((n / minFacFast n) % minFacFast n == 0) = true then 0
      else -moebiusFuel fuel (n / minFacFast n)) = moebius n
    rw [minFacFast_eq_minFac]
    set p := n.minFac
    set m := n / p
    have hp : p.Prime := Nat.minFac_prime hn1
    have hdvd : p ∣ n := Nat.minFac_dvd n
    have hmul : p * m = n := Nat.mul_div_cancel' hdvd
    have hm_lt : m < n := Nat.div_lt_self (by omega) hp.one_lt
    by_cases hpm : p ∣ m
    · have hmod : (m % p == 0) = true := beq_iff_eq.mpr (Nat.dvd_iff_mod_eq_zero.mp hpm)
      have hnsq : ¬Squarefree n := by
        rcases hpm with ⟨q, hq⟩
        intro hsq
        have hunit : IsUnit p := hsq p ⟨q, by rw [← hmul, hq, mul_assoc]⟩
        exact hp.ne_one (Nat.isUnit_iff.mp hunit)
      rw [ite_eq_left hmod, moebius_eq_zero_of_not_squarefree hnsq]
    · have hmod : ¬(m % p == 0) = true := by
        rw [beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero]
        exact hpm
      have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hpm
      have ih : moebiusFuel fuel m = moebius m := moebiusFuel_eq_moebius fuel m (by omega)
      rw [ite_eq_right hmod, ih, ← hmul, isMultiplicative_moebius.map_mul_of_coprime hcop,
        moebius_apply_prime hp]
      ring

/- `moebiusComp` agrees with `ArithmeticFunction.moebius` on all natural numbers. -/
private lemma moebiusComp_eq_moebius (n : ℕ) : moebiusComp n = moebius n := by
  rw [moebiusComp]
  exact moebiusFuel_eq_moebius (n + 1) n (Nat.lt_succ_self n)

private def stepMertens (k : ℕ) : ℕ → ℤ → ℤ × Bool
  | 0, acc => (acc, true)
  | fuel + 1, acc =>
    let k' := k + 1
    let acc' := acc + moebiusComp k'
    let ok := decide (k' < 2) || decide (acc' * acc' < (k' : ℤ))
    let res := stepMertens k' fuel acc'
    (res.1, ok && res.2)

private def runMertensBlocks (k step : ℕ) : ℕ → ℤ → ℤ × Bool
  | 0, acc => (acc, true)
  | blocks + 1, acc =>
    let res := stepMertens k step acc
    if res.2 then runMertensBlocks (k + step) step blocks res.1
    else (res.1, false)

/- Single-pass cumulative Boolean verifier checking that $M_{\mathbb{N}}(k)^2 < k$ holds for
every integer $k$ with $2 \le k \le \mathrm{limit}$, blocked into chunks of `50` steps for low
kernel recursion depth. -/
private def checkMertensSqLt (limit : ℕ) : Bool :=
  let blocks := limit / 50
  let rem := limit % 50
  let res := runMertensBlocks 0 50 blocks 0
  res.snd && (stepMertens (50 * blocks) rem res.fst).snd

private lemma stepMertens_fst :
    ∀ k fuel (acc : ℤ), acc = mertensNat k → (stepMertens k fuel acc).1 = mertensNat (k + fuel)
  | k, 0, acc, hacc => by simpa [stepMertens] using hacc
  | k, fuel + 1, acc, hacc => by
    have hacc' : acc + moebiusComp (k + 1) = mertensNat (k + 1) := by
      rw [hacc, moebiusComp_eq_moebius, mertensNat_succ]
    have ih := stepMertens_fst (k + 1) fuel (acc + moebiusComp (k + 1)) hacc'
    simpa [stepMertens, Nat.add_right_comm, Nat.add_assoc] using ih

private lemma stepMertens_snd_spec :
    ∀ k fuel (acc : ℤ),
      acc = mertensNat k →
      (stepMertens k fuel acc).2 = true →
      ∀ n : ℕ, k < n → n ≤ k + fuel → 2 ≤ n → (mertensNat n) ^ 2 < (n : ℤ)
  | k, 0, _, _, _, n, hkn, hle, _ => by omega
  | k, fuel + 1, acc, hacc, hcheck, n, hkn, hle, hn2 => by
    rw [stepMertens, Bool.and_eq_true] at hcheck
    rcases hcheck with ⟨hcur, hrest⟩
    have hacc' : acc + moebiusComp (k + 1) = mertensNat (k + 1) := by
      rw [hacc, moebiusComp_eq_moebius, mertensNat_succ]
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hkn) with rfl | hlt
    · rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hcur
      rcases hcur with hlt2 | hsq
      · omega
      · rw [hacc'] at hsq
        simpa [sq] using hsq
    · exact stepMertens_snd_spec (k + 1) fuel (acc + moebiusComp (k + 1)) hacc' hrest n hlt
        (by omega) hn2

private lemma runMertensBlocks_spec :
    ∀ k step blocks (acc : ℤ),
      acc = mertensNat k →
      (runMertensBlocks k step blocks acc).2 = true →
      (runMertensBlocks k step blocks acc).1 = mertensNat (k + step * blocks) ∧
        ∀ n : ℕ, k < n → n ≤ k + step * blocks → 2 ≤ n → (mertensNat n) ^ 2 < (n : ℤ)
  | k, step, 0, acc, hacc, _ => by
    refine ⟨by simpa [runMertensBlocks] using hacc, fun n hkn hle _ ↦ by omega⟩
  | k, step, blocks + 1, acc, hacc, hrun => by
    rw [runMertensBlocks] at hrun ⊢
    by_cases hstep : (stepMertens k step acc).2 = true
    · rw [ite_eq_left hstep] at hrun ⊢
      have hfst := stepMertens_fst k step acc hacc
      have ih := runMertensBlocks_spec (k + step) step blocks (stepMertens k step acc).1 hfst hrun
      have hidx : k + step + step * blocks = k + step * (blocks + 1) := by ring
      refine ⟨hidx ▸ ih.1, fun n hkn hle hn2 ↦ ?_⟩
      by_cases hmid : n ≤ k + step
      · exact stepMertens_snd_spec k step acc hacc hstep n hkn hmid hn2
      · exact ih.2 n (by omega) (by rw [← hidx] at hle; omega) hn2
    · rw [ite_eq_right hstep] at hrun
      exact absurd hrun Bool.false_ne_true

/- Soundness of `checkMertensSqLt`: if `checkMertensSqLt limit` evaluates to `true`, then
$M_{\mathbb{N}}(n)^2 < n$ holds for every $2 \le n \le \mathrm{limit}$. -/
private lemma checkMertensSqLt_spec {limit : ℕ} (h : checkMertensSqLt limit = true)
    {n : ℕ} (hn₂ : 2 ≤ n) (hn : n ≤ limit) : (mertensNat n) ^ 2 < (n : ℤ) := by
  rw [checkMertensSqLt, Bool.and_eq_true] at h
  rcases h with ⟨hblocks, hrem⟩
  have hspec := runMertensBlocks_spec 0 50 (limit / 50) 0 mertensNat_zero.symm hblocks
  have hfst : (runMertensBlocks 0 50 (limit / 50) 0).1 = mertensNat (50 * (limit / 50)) := by
    simpa using hspec.1
  by_cases hmid : n ≤ 50 * (limit / 50)
  · exact hspec.2 n (by omega) (by simpa using hmid) hn₂
  · exact stepMertens_snd_spec (50 * (limit / 50)) (limit % 50) _ hfst hrem n (by omega)
      (by have := Nat.div_add_mod limit 50; omega) hn₂

private lemma checkMertensSqLt_2500 : checkMertensSqLt 2500 = true := by
  decide

/-- Finite verification that $M_{\mathbb{N}}(n)^2 < n$ for every integer $2 \le n \le 2500$. -/
theorem mertensNat_sq_lt_of_le_2500 {n : ℕ} (hn₂ : 2 ≤ n) (hn : n ≤ 2500) :
    (mertensNat n) ^ 2 < (n : ℤ) :=
  checkMertensSqLt_spec checkMertensSqLt_2500 hn₂ hn

/-- Mertens's inequality $|M(x)| < x^{1 / 2}$ holds unconditionally for all $1 < x \le 2500$. -/
theorem abs_mertens_lt_rpow_half_of_le_2500 {x : ℝ} (hx₁ : 1 < x) (hx : x ≤ 2500) :
    |mertens x| < x ^ (1 / 2 : ℝ) := by
  have hx0 : 0 ≤ x := by linarith
  have hfl_ge : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx₁.le)
  have hfl_le : ⌊x⌋₊ ≤ 2500 := Nat.floor_le_of_le hx
  rcases eq_or_lt_of_le hfl_ge with h1 | h2
  · rw [mertens_eq_cast_mertensNat, ← h1, mertensNat_one, Int.cast_one, abs_one]
    calc (1 : ℝ) = (1 : ℝ) ^ (1 / 2 : ℝ) := (Real.one_rpow _).symm
      _ < x ^ (1 / 2 : ℝ) := Real.rpow_lt_rpow zero_le_one hx₁ (by norm_num)
  · have hsq_int : (mertensNat ⌊x⌋₊) ^ 2 < (⌊x⌋₊ : ℤ) :=
      mertensNat_sq_lt_of_le_2500 h2 hfl_le
    have hsq_real : |mertens x| ^ 2 < (x ^ (1 / 2 : ℝ)) ^ 2 := by
      rw [sq_abs, mertens_eq_cast_mertensNat, sq_rpow_half hx0]
      have hcast : ((mertensNat ⌊x⌋₊ : ℝ)) ^ 2 < (⌊x⌋₊ : ℝ) := by exact_mod_cast hsq_int
      exact hcast.trans_le (Nat.floor_le hx0)
    have hrp_nn : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx0 _
    nlinarith [abs_nonneg (mertens x)]

/-- The normalized Mertens quotient satisfies $|q(x)| < 1$ unconditionally for all
$1 < x \le 2500$. -/
theorem abs_mertensQuotient_lt_one_of_le_2500 {x : ℝ} (hx₁ : 1 < x) (hx : x ≤ 2500) :
    |mertensQuotient x| < 1 := by
  have hrp : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (zero_lt_one.trans hx₁) _
  rw [mertensQuotient_def, abs_div, abs_of_pos hrp, div_lt_one hrp]
  exact abs_mertens_lt_rpow_half_of_le_2500 hx₁ hx

/-! ### 4. The Smallest Counterexample $\mathfrak{x}$ -/

/-- Every counterexample $x$ in `mertensCounterexampleSet` satisfies $2500 < x$. -/
theorem gt_2500_of_mem_mertensCounterexampleSet {x : ℝ} (hx : x ∈ mertensCounterexampleSet) :
    2500 < x := by
  by_contra hle
  push Not at hle
  exact (abs_mertens_lt_rpow_half_of_le_2500 hx.1 hle).not_ge hx.2

/-- The counterexample set `mertensCounterexampleSet` is bounded below (by `2500`). -/
theorem bddBelow_mertensCounterexampleSet : BddBelow mertensCounterexampleSet :=
  ⟨2500, fun _ hx ↦ (gt_2500_of_mem_mertensCounterexampleSet hx).le⟩

/-- If $x$ belongs to `mertensCounterexampleSet`, then its integer part $\lfloor x \rfloor$ also
belongs to `mertensCounterexampleSet` (and satisfies $2 \le \lfloor x \rfloor$). -/
theorem natFloor_mem_mertensCounterexampleSet {x : ℝ} (hx : x ∈ mertensCounterexampleSet) :
    (⌊x⌋₊ : ℝ) ∈ mertensCounterexampleSet := by
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have hfl_ge1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx.1.le)
  have hfl_ne1 : ⌊x⌋₊ ≠ 1 := by
    intro h1
    have hm1 : |mertens x| = 1 := by
      rw [mertens_eq_cast_mertensNat, h1, mertensNat_one, Int.cast_one, abs_one]
    have hrp : (1 : ℝ) < x ^ (1 / 2 : ℝ) := by
      simpa using Real.rpow_lt_rpow zero_le_one hx.1 (by norm_num : (0 : ℝ) < 1 / 2)
    linarith [hx.2]
  have hfl2 : 2 ≤ ⌊x⌋₊ := by omega
  refine ⟨by exact_mod_cast (by omega : 1 < ⌊x⌋₊), ?_⟩
  rw [mertens_natFloor]
  exact (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hx0) (by norm_num)).trans hx.2

/-- Mertens's conjecture fails if and only if `mertensCounterexampleSet` is nonempty. -/
theorem not_mertensConjecture_iff_nonempty :
    ¬MertensConjecture ↔ mertensCounterexampleSet.Nonempty := by
  rw [mertensConjecture_iff, Set.Nonempty]
  push Not
  rfl

/-- Whenever `mertensCounterexampleSet` is nonempty, `smallestMertensCounterexample` is its least
element (the infimum is attained). -/
theorem isLeast_smallestMertensCounterexample (hne : mertensCounterexampleSet.Nonempty) :
    IsLeast mertensCounterexampleSet smallestMertensCounterexample := by
  classical
  rcases hne with ⟨x₁, hx₁⟩
  have hex : ∃ n : ℕ, (n : ℝ) ∈ mertensCounterexampleSet :=
    ⟨⌊x₁⌋₊, natFloor_mem_mertensCounterexampleSet hx₁⟩
  let n₀ : ℕ := Nat.find hex
  have hn₀_mem : (n₀ : ℝ) ∈ mertensCounterexampleSet := Nat.find_spec hex
  have hn₀_least : IsLeast mertensCounterexampleSet (n₀ : ℝ) := by
    refine ⟨hn₀_mem, fun x hx ↦ ?_⟩
    have hfl_mem : (⌊x⌋₊ : ℝ) ∈ mertensCounterexampleSet :=
      natFloor_mem_mertensCounterexampleSet hx
    have hle_fl : n₀ ≤ ⌊x⌋₊ := Nat.find_min' hex hfl_mem
    exact (Nat.cast_le.mpr hle_fl).trans (Nat.floor_le (by linarith [hx.1]))
  rwa [smallestMertensCounterexample_def, hn₀_least.csInf_eq]

/-- Whenever `mertensCounterexampleSet` is nonempty, the smallest counterexample satisfies
$2500 < \mathfrak{x}$. -/
theorem gt_2500_smallestMertensCounterexample (hne : mertensCounterexampleSet.Nonempty) :
    2500 < smallestMertensCounterexample :=
  gt_2500_of_mem_mertensCounterexampleSet (isLeast_smallestMertensCounterexample hne).1

/-- Whenever `mertensCounterexampleSet` is nonempty, the smallest counterexample $\mathfrak{x}$ is
a squarefree natural number $n_0 \ge 2$ satisfying the strict inequality
$n_0^{1 / 2} < |M(n_0)|$. -/
theorem exists_nat_squarefree_smallestMertensCounterexample
    (hne : mertensCounterexampleSet.Nonempty) :
    ∃ n₀ : ℕ,
      smallestMertensCounterexample = (n₀ : ℝ) ∧
        2 ≤ n₀ ∧ Squarefree n₀ ∧ (n₀ : ℝ) ^ (1 / 2 : ℝ) < |mertens n₀| := by
  have hleast : IsLeast mertensCounterexampleSet smallestMertensCounterexample :=
    isLeast_smallestMertensCounterexample hne
  have hfl_mem : (⌊smallestMertensCounterexample⌋₊ : ℝ) ∈ mertensCounterexampleSet :=
    natFloor_mem_mertensCounterexampleSet hleast.1
  have hx0 : 0 ≤ smallestMertensCounterexample := by linarith [hleast.1.1]
  let n₀ : ℕ := ⌊smallestMertensCounterexample⌋₊
  have heq : smallestMertensCounterexample = (n₀ : ℝ) :=
    le_antisymm (hleast.2 hfl_mem) (Nat.floor_le hx0)
  have hn₀_2 : 2 ≤ n₀ := by
    have hlt_nat : 1 < n₀ := by exact_mod_cast (heq ▸ hleast.1.1 : (1 : ℝ) < n₀)
    omega
  have hsq : Squarefree n₀ := by
    by_contra hnsq
    have hn₀_ne2 : n₀ ≠ 2 := fun h ↦ hnsq (h ▸ Nat.prime_two.squarefree)
    let m : ℕ := n₀ - 1
    have hm_succ : m + 1 = n₀ := by omega
    have hm_eq : mertens (m : ℝ) = mertens (n₀ : ℝ) := by
      rw [mertens_natCast, mertens_natCast, ← hm_succ, mertensNat_succ, hm_succ,
        moebius_eq_zero_of_not_squarefree hnsq, add_zero]
    have hm_mem : (m : ℝ) ∈ mertensCounterexampleSet := ⟨by exact_mod_cast (by omega : 1 < m),
      hm_eq ▸ (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega))
        (by norm_num)).trans hfl_mem.2⟩
    have hle_nat : n₀ ≤ m := Nat.cast_le.mp (heq ▸ hleast.2 hm_mem)
    omega
  have hstrict : (n₀ : ℝ) ^ (1 / 2 : ℝ) < |mertens n₀| := by
    refine lt_of_le_of_ne hfl_mem.2 fun heq_rp ↦ ?_
    let k : ℕ := (mertensNat n₀).natAbs
    have hkk_real : ((k * k : ℕ) : ℝ) = (n₀ : ℝ) := by
      have hsq_eq : |mertens n₀| ^ 2 = ((n₀ : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by rw [heq_rp]
      rw [sq_abs, mertens_natCast, sq_rpow_half (Nat.cast_nonneg n₀)] at hsq_eq
      have hint : (mertensNat n₀) ^ 2 = ((k * k : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Int.natCast_natAbs, sq, abs_mul_abs_self]
      have hreal : ((mertensNat n₀ : ℝ)) ^ 2 = ((k * k : ℕ) : ℝ) := by exact_mod_cast hint
      linarith
    have hkk : k * k = n₀ := Nat.cast_injective hkk_real
    have hk1 : k = 1 := Nat.isUnit_iff.mp (hsq k ⟨1, by rw [hkk, mul_one]⟩)
    rw [hk1, mul_one] at hkk
    omega
  exact ⟨n₀, heq, hn₀_2, hsq, hstrict⟩

/-! ### 5. Shift Bounds, Two-Sided Persistence, and Counterexample Localization -/

/-- Forward step bound $|M(x + n) - M(x)| \le n$ for $x \ge 0$ and $n \in \mathbb{N}$. -/
theorem abs_mertens_add_natCast_sub_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    |mertens (x + n) - mertens x| ≤ (n : ℝ) := by
  rw [mertens_eq_cast_mertensNat, mertens_eq_cast_mertensNat, Nat.floor_add_natCast hx,
    ← Int.cast_sub, ← Int.cast_abs, ← Int.cast_natCast]
  exact Int.cast_mono (abs_mertensNat_add_sub_le ⌊x⌋₊ n)

/-- Forward reverse-triangle shift bound $|M(x)| - n \le |M(x + n)|$ for $x \ge 0$ and
$n \in \mathbb{N}$. -/
theorem abs_mertens_sub_le_abs_mertens_add_natCast {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    |mertens x| - (n : ℝ) ≤ |mertens (x + n)| := by
  have hdiff := abs_mertens_add_natCast_sub_le hx n
  have htri : |mertens x| - |mertens (x + n)| ≤ |mertens (x + n) - mertens x| :=
    abs_sub_comm (mertens x) (mertens (x + n)) ▸ abs_sub_abs_le_abs_sub _ _
  linarith

/-- Backward step bound $|M(x - n) - M(x)| \le n$ for $n \in \mathbb{N}$ with $n \le x$. -/
theorem abs_mertens_sub_natCast_sub_le {x : ℝ} {n : ℕ} (hn : (n : ℝ) ≤ x) :
    |mertens (x - n) - mertens x| ≤ (n : ℝ) := by
  have hadd := abs_mertens_add_natCast_sub_le (sub_nonneg.mpr hn) n
  rwa [sub_add_cancel, abs_sub_comm] at hadd

/-- Backward reverse-triangle shift bound $|M(x)| - n \le |M(x - n)|$ for $n \in \mathbb{N}$ with
$n \le x$. -/
theorem abs_mertens_sub_le_abs_mertens_sub_natCast {x : ℝ} {n : ℕ} (hn : (n : ℝ) ≤ x) :
    |mertens x| - (n : ℝ) ≤ |mertens (x - n)| := by
  have hdiff := abs_mertens_sub_natCast_sub_le hn
  have htri : |mertens x| - |mertens (x - n)| ≤ |mertens (x - n) - mertens x| :=
    abs_sub_comm (mertens x) (mertens (x - n)) ▸ abs_sub_abs_le_abs_sub _ _
  linarith

private lemma mul_rpow_half_le_abs_mertens {x c : ℝ} (hx : 0 < x)
    (hq : c ≤ |mertensQuotient x|) : c * x ^ (1 / 2 : ℝ) ≤ |mertens x| := by
  have hrp : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx _
  rwa [mertensQuotient_def, abs_div, abs_of_pos hrp, le_div_iff₀ hrp] at hq

/-- Normalized forward shift lower bound on $|q(x + n)|$ given $1 + \alpha \le |q(x)|$ at
$x > 1$. -/
theorem le_abs_mertensQuotient_add_natCast {x α : ℝ} (hx : 1 < x)
    (hq : 1 + α ≤ |mertensQuotient x|) (n : ℕ) :
    (1 - (n : ℝ) / (x + n)) ^ (1 / 2 : ℝ) * (1 + α) - (n : ℝ) / (x + n) ^ (1 / 2 : ℝ) ≤
      |mertensQuotient (x + n)| := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hxn0 : 0 < x + (n : ℝ) := by positivity
  have hrp_xn : 0 < (x + n) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hxn0 _
  have hshift : (1 + α) * x ^ (1 / 2 : ℝ) - (n : ℝ) ≤ |mertens (x + n)| :=
    (sub_le_sub_right (mul_rpow_half_le_abs_mertens hx0 hq) _).trans
      (abs_mertens_sub_le_abs_mertens_add_natCast hx0.le n)
  have hratio : 1 - (n : ℝ) / (x + n) = x / (x + n) := by field_simp [hxn0.ne']; ring
  rw [hratio, Real.div_rpow hx0.le hxn0.le, mertensQuotient_def, abs_div, abs_of_pos hrp_xn]
  calc x ^ (1 / 2 : ℝ) / (x + n) ^ (1 / 2 : ℝ) * (1 + α) - (n : ℝ) / (x + n) ^ (1 / 2 : ℝ)
      = ((1 + α) * x ^ (1 / 2 : ℝ) - (n : ℝ)) / (x + n) ^ (1 / 2 : ℝ) := by ring
    _ ≤ |mertens (x + n)| / (x + n) ^ (1 / 2 : ℝ) :=
      div_le_div_of_nonneg_right hshift hrp_xn.le

/-- Normalized backward shift lower bound on $|q(x - n)|$ given $1 + \alpha \le |q(x)|$ and
$n < x$. -/
theorem le_abs_mertensQuotient_sub_natCast {x α : ℝ} (hq : 1 + α ≤ |mertensQuotient x|) {n : ℕ}
    (hn : (n : ℝ) < x) :
    (1 + (n : ℝ) / (x - n)) ^ (1 / 2 : ℝ) * (1 + α) - (n : ℝ) / (x - n) ^ (1 / 2 : ℝ) ≤
      |mertensQuotient (x - n)| := by
  have hx0 : 0 < x := (Nat.cast_nonneg n).trans_lt hn
  have hxn0 : 0 < x - (n : ℝ) := sub_pos.mpr hn
  have hrp_xn : 0 < (x - n) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hxn0 _
  have hshift : (1 + α) * x ^ (1 / 2 : ℝ) - (n : ℝ) ≤ |mertens (x - n)| :=
    (sub_le_sub_right (mul_rpow_half_le_abs_mertens hx0 hq) _).trans
      (abs_mertens_sub_le_abs_mertens_sub_natCast hn.le)
  have hratio : 1 + (n : ℝ) / (x - n) = x / (x - n) := by field_simp [hxn0.ne']; ring
  rw [hratio, Real.div_rpow hx0.le hxn0.le, mertensQuotient_def, abs_div, abs_of_pos hrp_xn]
  calc x ^ (1 / 2 : ℝ) / (x - n) ^ (1 / 2 : ℝ) * (1 + α) - (n : ℝ) / (x - n) ^ (1 / 2 : ℝ)
      = ((1 + α) * x ^ (1 / 2 : ℝ) - (n : ℝ)) / (x - n) ^ (1 / 2 : ℝ) := by ring
    _ ≤ |mertens (x - n)| / (x - n) ^ (1 / 2 : ℝ) :=
      div_le_div_of_nonneg_right hshift hrp_xn.le

/-- **Unconditional weak backward persistence**: if $1 < x$, $1 + \alpha \le |q(x)|$, and
$n \le \alpha x^{1 / 2}$, then $1 < x - n$ and $1 \le |q(x - n)|$. -/
theorem one_lt_sub_and_one_le_abs_mertensQuotient_sub {x α : ℝ} (hx : 1 < x)
    (hq : 1 + α ≤ |mertensQuotient x|) {n : ℕ} (hn : (n : ℝ) ≤ α * x ^ (1 / 2 : ℝ)) :
    1 < x - (n : ℝ) ∧ 1 ≤ |mertensQuotient (x - n)| := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hrp_gt1 : 1 < x ^ (1 / 2 : ℝ) := by
    simpa using Real.rpow_lt_rpow zero_le_one hx (by norm_num : (0 : ℝ) < 1 / 2)
  have hM : (1 + α) * x ^ (1 / 2 : ℝ) ≤ |mertens x| := mul_rpow_half_le_abs_mertens hx0 hq
  have hMx : |mertens x| ≤ x := abs_mertens_le hx0.le
  have hsub_gt1 : 1 < x - (n : ℝ) := by linarith
  have hxn0 : 0 < x - (n : ℝ) := zero_lt_one.trans hsub_gt1
  have hrp_xn : 0 < (x - n) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hxn0 _
  refine ⟨hsub_gt1, ?_⟩
  rw [mertensQuotient_def, abs_div, abs_of_pos hrp_xn, one_le_div hrp_xn]
  have hshift := abs_mertens_sub_le_abs_mertens_sub_natCast (x := x) (n := n) (by linarith)
  have hrp_mono := Real.rpow_le_rpow hxn0.le (sub_le_self x (Nat.cast_nonneg n))
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  linarith

/-- **Unconditional strict backward persistence**: if $1 < x$, $1 + \alpha \le |q(x)|$, $0 < n$,
and $n \le \alpha x^{1 / 2}$, then $1 < x - n$ and $1 < |q(x - n)|$. -/
theorem one_lt_sub_and_one_lt_abs_mertensQuotient_sub {x α : ℝ} (hx : 1 < x)
    (hq : 1 + α ≤ |mertensQuotient x|) {n : ℕ} (hn₀ : 0 < n)
    (hn : (n : ℝ) ≤ α * x ^ (1 / 2 : ℝ)) :
    1 < x - (n : ℝ) ∧ 1 < |mertensQuotient (x - n)| := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hsub_gt1 : 1 < x - (n : ℝ) := (one_lt_sub_and_one_le_abs_mertensQuotient_sub hx hq hn).1
  have hxn0 : 0 < x - (n : ℝ) := zero_lt_one.trans hsub_gt1
  have hrp_xn : 0 < (x - n) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hxn0 _
  refine ⟨hsub_gt1, ?_⟩
  rw [mertensQuotient_def, abs_div, abs_of_pos hrp_xn, one_lt_div hrp_xn]
  have hM : (1 + α) * x ^ (1 / 2 : ℝ) ≤ |mertens x| := mul_rpow_half_le_abs_mertens hx0 hq
  have hshift := abs_mertens_sub_le_abs_mertens_sub_natCast (x := x) (n := n) (by linarith)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn₀
  have hrp_strict : (x - n) ^ (1 / 2 : ℝ) < x ^ (1 / 2 : ℝ) :=
    Real.rpow_lt_rpow hxn0.le (by linarith) (by norm_num)
  linarith

/-- **Unconditional forward and two-sided $c$-persistence**: if $1 < x$, $0 < \alpha$,
$c \in (0, 1)$, $c \le 2(1 - c) x^{1 / 2}$, $1 + \alpha \le |q(x)|$, and
$n \le c \alpha x^{1 / 2}$, then $1 < x - n$, $1 < |q(x + n)|$, and $1 < |q(x - n)|$. -/
theorem one_lt_abs_mertensQuotient_add_and_sub {x α c : ℝ} (hx : 1 < x) (hα : 0 < α)
    (hc₀ : 0 < c) (hc₁ : c < 1) (hcx : c ≤ 2 * (1 - c) * x ^ (1 / 2 : ℝ))
    (hq : 1 + α ≤ |mertensQuotient x|) {n : ℕ}
    (hn : (n : ℝ) ≤ c * α * x ^ (1 / 2 : ℝ)) :
    1 < x - (n : ℝ) ∧ 1 < |mertensQuotient (x + n)| ∧ 1 < |mertensQuotient (x - n)| := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  let s : ℝ := x ^ (1 / 2 : ℝ)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hx0 _
  have hs_sq : s ^ 2 = x := sq_rpow_half hx0.le
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc₁
  have hcx_le : (n : ℝ) ≤ α * s := by
    have hcs : c * α * s ≤ 1 * α * s := by gcongr
    linarith
  have hsub_gt1 : 1 < x - (n : ℝ) :=
    (one_lt_sub_and_one_le_abs_mertensQuotient_sub hx hq hcx_le).1
  have hM : (1 + α) * s ≤ |mertens x| := mul_rpow_half_le_abs_mertens hx0 hq
  refine ⟨hsub_gt1, ?_, ?_⟩
  · have hxn0 : 0 < x + (n : ℝ) := by positivity
    have hrp_add : 0 < (x + n) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hxn0 _
    rw [mertensQuotient_def, abs_div, abs_of_pos hrp_add, one_lt_div hrp_add]
    have hshift_add : (1 + α) * s - (n : ℝ) ≤ |mertens (x + n)| :=
      (sub_le_sub_right hM _).trans (abs_mertens_sub_le_abs_mertens_add_natCast hx0.le n)
    have hsq_add : ((x + n) ^ (1 / 2 : ℝ)) ^ 2 = x + (n : ℝ) := sq_rpow_half hxn0.le
    have hn_upper : (n : ℝ) ≤ 2 * (1 - c) * α * s ^ 2 := by
      calc (n : ℝ) ≤ c * (α * s) := by linarith
        _ ≤ (2 * (1 - c) * s) * (α * s) := mul_le_mul_of_nonneg_right hcx (by positivity)
        _ = 2 * (1 - c) * α * s ^ 2 := by ring
    have hrem_pos : 0 < (1 - c) * α * s := by positivity
    have hbase_le : (1 + (1 - c) * α) * s ≤ (1 + α) * s - (n : ℝ) := by
      have hnc : (n : ℝ) ≤ c * α * s := hn
      nlinarith
    have hsq_min : ((1 + (1 - c) * α) * s) ^ 2 ≤ ((1 + α) * s - (n : ℝ)) ^ 2 := by
      have hnn : 0 ≤ (1 + (1 - c) * α) * s := by positivity
      nlinarith
    have hsq_lt : ((x + n) ^ (1 / 2 : ℝ)) ^ 2 < ((1 + α) * s - (n : ℝ)) ^ 2 := by
      rw [hsq_add, ← hs_sq]
      have hexp : ((1 + (1 - c) * α) * s) ^ 2 =
          s ^ 2 + 2 * (1 - c) * α * s ^ 2 + ((1 - c) * α * s) ^ 2 := by ring
      nlinarith [sq_pos_of_pos hrem_pos]
    have hlt_add : (x + n) ^ (1 / 2 : ℝ) < (1 + α) * s - (n : ℝ) := by nlinarith
    exact hlt_add.trans_le hshift_add
  · have hxn_sub0 : 0 < x - (n : ℝ) := zero_lt_one.trans hsub_gt1
    have hrp_sub : 0 < (x - n) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hxn_sub0 _
    rw [mertensQuotient_def, abs_div, abs_of_pos hrp_sub, one_lt_div hrp_sub]
    have hshift_sub : (1 + α) * s - (n : ℝ) ≤ |mertens (x - n)| :=
      (sub_le_sub_right hM _).trans (abs_mertens_sub_le_abs_mertens_sub_natCast (by linarith))
    have hrp_mono : (x - n) ^ (1 / 2 : ℝ) ≤ s :=
      Real.rpow_le_rpow hxn_sub0.le (sub_le_self x (Nat.cast_nonneg n)) (by norm_num)
    have hrem_pos : 0 < (1 - c) * α * s := by positivity
    have hnc : (n : ℝ) ≤ c * α * s := hn
    have hbase_le : (1 + (1 - c) * α) * s ≤ (1 + α) * s - (n : ℝ) := by nlinarith
    have hs_lt : s < (1 + (1 - c) * α) * s := by linarith
    exact (hrp_mono.trans_lt (hs_lt.trans_le hbase_le)).trans_le hshift_sub

/-- **Tightened upper bound on the smallest Mertens counterexample**: if $0 < \alpha$,
$c \in (0, 1)$, $1 \le (1 - c)\alpha X^{1 / 2}$, and there exists $x \in (1, X)$ with
$1 + \alpha \le |q(x)|$, then $\mathfrak{x} < X - c \alpha X^{1 / 2}$. -/
theorem smallestMertensCounterexample_lt_sub_mul_rpow {α c X : ℝ} (hα : 0 < α)
    (hc₀ : 0 < c) (hc₁ : c < 1) (hX : 1 ≤ (1 - c) * α * X ^ (1 / 2 : ℝ))
    (hex : ∃ x ∈ Set.Ioo 1 X, 1 + α ≤ |mertensQuotient x|) :
    smallestMertensCounterexample < X - c * α * X ^ (1 / 2 : ℝ) := by
  rcases hex with ⟨x, ⟨hx1, hxX⟩, hq⟩
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hX0 : 0 < X := hx0.trans hxX
  let s : ℝ := x ^ (1 / 2 : ℝ)
  let S : ℝ := X ^ (1 / 2 : ℝ)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hx0 _
  have hS_pos : 0 < S := Real.rpow_pos_of_pos hX0 _
  have hs_sq : s ^ 2 = x := sq_rpow_half hx0.le
  have hS_sq : S ^ 2 = X := sq_rpow_half hX0.le
  have hs_lt_S : s < S := Real.rpow_lt_rpow hx0.le hxX (by norm_num)
  have hx_mem : x ∈ mertensCounterexampleSet :=
    mem_mertensCounterexampleSet_iff_one_le_abs_mertensQuotient.mpr ⟨hx1, by linarith⟩
  have hne : mertensCounterexampleSet.Nonempty := ⟨x, hx_mem⟩
  have hleast : IsLeast mertensCounterexampleSet smallestMertensCounterexample :=
    isLeast_smallestMertensCounterexample hne
  have hα_le_s : 1 + α ≤ s := hq.trans (abs_mertensQuotient_le_rpow_half hx0.le)
  let n : ℕ := ⌊α * s⌋₊
  have hn_le : (n : ℝ) ≤ α * s := Nat.floor_le (by positivity)
  have hn_gt : α * s - 1 < (n : ℝ) := by linarith [Nat.lt_floor_add_one (α * s)]
  have hpers := one_lt_sub_and_one_le_abs_mertensQuotient_sub hx1 hq hn_le
  have hy_mem : x - (n : ℝ) ∈ mertensCounterexampleSet :=
    mem_mertensCounterexampleSet_iff_one_le_abs_mertensQuotient.mpr ⟨hpers.1, hpers.2⟩
  have hmin_le : smallestMertensCounterexample ≤ x - (n : ℝ) := hleast.2 hy_mem
  have hy_lt : x - (n : ℝ) < X - c * α * S := by
    have hprod_pos : 0 < (S - s) * (S + s - α) := mul_pos (by linarith) (by linarith)
    have hgap : 1 ≤ (1 - c) * α * S := hX
    have hc_pos : 0 < c := hc₀
    have hc_lt : c < 1 := hc₁
    nlinarith
  exact hmin_le.trans_lt hy_lt

/-! ### 6. Canonical Open Iterated-Logarithm Growth Conjecture -/

/-- **Open Iterated-Logarithm Growth Conjecture** for the Mertens quotient at exponent
$\theta \in \mathbb{R}$ (Kotnik and van de Lune, *Exp. Math.* 13 (2004), 473–481, $\theta = 1 / 2$;
Ng, *Proc. London Math. Soc.* 89 (2004), 361–389, $\theta = 5 / 4$): there exists $c > 0$ and
arbitrarily large $x > e^{e}$ with $c (\log \log \log x)^{\theta} \le |q(x)|$. -/
@[expose]
def MertensIteratedLogGrowth (θ : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧ Real.exp (Real.exp 1) < x ∧
      c * (Real.log (Real.log (Real.log x))) ^ θ ≤ |mertensQuotient x|

/-- Definitional equality for `PaperLib.ArithmeticFunction.MertensIteratedLogGrowth`. -/
lemma mertensIteratedLogGrowth_def (θ : ℝ) :
    MertensIteratedLogGrowth θ = (∃ c : ℝ, 0 < c ∧ ∀ X : ℝ, ∃ x : ℝ,
      X ≤ x ∧ Real.exp (Real.exp 1) < x ∧
        c * (Real.log (Real.log (Real.log x))) ^ θ ≤ |mertensQuotient x|) := rfl

/-- Unfolding characterization of `PaperLib.ArithmeticFunction.MertensIteratedLogGrowth`. -/
theorem mertensIteratedLogGrowth_iff (θ : ℝ) :
    MertensIteratedLogGrowth θ ↔ ∃ c : ℝ, 0 < c ∧ ∀ X : ℝ, ∃ x : ℝ,
      X ≤ x ∧ Real.exp (Real.exp 1) < x ∧
        c * (Real.log (Real.log (Real.log x))) ^ θ ≤ |mertensQuotient x| := Iff.rfl

private lemma rpow_log_log_log_pos {x : ℝ} (hx : Real.exp (Real.exp 1) < x) (θ : ℝ) :
    0 < (Real.log (Real.log (Real.log x))) ^ θ := by
  have hlog1 : Real.exp 1 < Real.log x := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hx
  have hlog2 : 1 < Real.log (Real.log x) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlog1
  exact Real.rpow_pos_of_pos (Real.log_pos hlog2) θ

/-- `MertensIteratedLogGrowth θ` is equivalent to the negation of the little-$o$ asymptotic bound
$q(x) = o((\log \log \log x)^{\theta})$ as $x \to +\infty$. -/
theorem mertensIteratedLogGrowth_iff_not_isLittleO (θ : ℝ) :
    MertensIteratedLogGrowth θ ↔
      ¬Asymptotics.IsLittleO Filter.atTop mertensQuotient
        (fun x ↦ (Real.log (Real.log (Real.log x))) ^ θ) := by
  rw [mertensIteratedLogGrowth_iff, Asymptotics.isLittleO_iff]; push Not
  constructor
  · rintro ⟨c, hc, hX⟩
    refine ⟨c / 2, half_pos hc, Filter.frequently_atTop.mpr fun X₀ ↦ ?_⟩
    rcases hX X₀ with ⟨x, hxX₀, hx_ee, hcx⟩
    have hrp_pos := rpow_log_log_log_pos hx_ee θ
    refine ⟨x, hxX₀, ?_⟩
    simp only [Real.norm_eq_abs, abs_of_pos hrp_pos]
    nlinarith
  · rintro ⟨c, hc, h_not_ev⟩
    refine ⟨c, hc, fun X ↦ ?_⟩
    rcases Filter.frequently_atTop.mp h_not_ev (max X (Real.exp (Real.exp 1) + 1)) with
      ⟨x, hxmax, hlt⟩
    have hx_ee : Real.exp (Real.exp 1) < x := by
      linarith [le_max_right X (Real.exp (Real.exp 1) + 1)]
    simp only [Real.norm_eq_abs, abs_of_pos (rpow_log_log_log_pos hx_ee θ)] at hlt
    exact ⟨x, (le_max_left _ _).trans hxmax, hx_ee, hlt.le⟩

private lemma le_log_log_log_of_exp_exp_exp_le {u x : ℝ}
    (hx : Real.exp (Real.exp (Real.exp u)) ≤ x) :
    u ≤ Real.log (Real.log (Real.log x)) := by
  have hlog1 : Real.exp (Real.exp u) ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx
  have hlog2 : Real.exp u ≤ Real.log (Real.log x) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlog1
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlog2

/-- Monotonicity of `MertensIteratedLogGrowth` in the exponent $\theta$: if $\theta_1 \le \theta_2$,
then `MertensIteratedLogGrowth θ₂` implies `MertensIteratedLogGrowth θ₁`. -/
theorem MertensIteratedLogGrowth.mono {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂)
    (h : MertensIteratedLogGrowth θ₂) : MertensIteratedLogGrowth θ₁ := by
  rcases h with ⟨c, hc, hX⟩
  refine ⟨c, hc, fun X ↦ ?_⟩
  let E₃ : ℝ := Real.exp (Real.exp (Real.exp 1))
  rcases hX (max X E₃) with ⟨x, hxmax, hx_ee, hcx⟩
  have hlog3 := le_log_log_log_of_exp_exp_exp_le ((le_max_right X E₃).trans hxmax)
  have hrp_le := Real.rpow_le_rpow_of_exponent_le hlog3 hθ
  exact ⟨x, (le_max_left X E₃).trans hxmax, hx_ee,
    (mul_le_mul_of_nonneg_left hrp_le hc.le).trans hcx⟩

/-- For any positive exponent $\theta > 0$, `MertensIteratedLogGrowth θ` implies that the
normalized Mertens quotient $q(x)$ is unbounded on $(1, +\infty)$. -/
theorem MertensIteratedLogGrowth.exists_gt_abs_mertensQuotient {θ : ℝ} (hθ : 0 < θ)
    (h : MertensIteratedLogGrowth θ) (B : ℝ) :
    ∃ x : ℝ, 1 < x ∧ B < |mertensQuotient x| := by
  rcases h with ⟨c, hc, hX⟩
  let A : ℝ := max B 0 / c + 1
  have hA_pos : 0 < A := by linarith [div_nonneg (le_max_right B 0) hc.le]
  let u₀ : ℝ := A ^ (1 / θ)
  have hu₀_pos : 0 < u₀ := Real.rpow_pos_of_pos hA_pos _
  rcases hX (Real.exp (Real.exp (Real.exp u₀))) with ⟨x, hxX₀, hx_ee, hcx⟩
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)).trans hx_ee
  have hu₀_rpow : u₀ ^ θ = A := by
    rw [← Real.rpow_mul hA_pos.le, one_div_mul_cancel hθ.ne', Real.rpow_one]
  have hrp_ge : A ≤ (Real.log (Real.log (Real.log x))) ^ θ :=
    hu₀_rpow ▸ Real.rpow_le_rpow hu₀_pos.le (le_log_log_log_of_exp_exp_exp_le hxX₀) hθ.le
  have hcA : B < c * A := by
    have hc_eq : c * A = max B 0 + c := by dsimp [A]; field_simp [hc.ne']
    linarith [le_max_left B 0]
  exact ⟨x, hx1, hcA.trans_le ((mul_le_mul_of_nonneg_left hrp_ge hc.le).trans hcx)⟩

/-- For any positive exponent $\theta > 0$, `MertensIteratedLogGrowth θ` refutes
`MertensConjecture`. -/
theorem MertensIteratedLogGrowth.not_mertensConjecture {θ : ℝ} (hθ : 0 < θ)
    (h : MertensIteratedLogGrowth θ) : ¬MertensConjecture := by
  rw [mertensConjecture_iff_abs_mertensQuotient_lt_one]; push Not
  rcases h.exists_gt_abs_mertensQuotient hθ 1 with ⟨x, hx1, hgt1⟩
  exact ⟨x, hx1, hgt1.le⟩

/-- Combined conditional consequence for $\theta > 0$: `MertensIteratedLogGrowth θ` implies both
unboundedness of $|q(x)|$ on $(1, +\infty)$ and the failure of `MertensConjecture`. -/
theorem MertensIteratedLogGrowth.unbounded_and_not_mertensConjecture {θ : ℝ} (hθ : 0 < θ)
    (h : MertensIteratedLogGrowth θ) :
    (∀ B : ℝ, ∃ x : ℝ, 1 < x ∧ B < |mertensQuotient x|) ∧ ¬MertensConjecture :=
  ⟨h.exists_gt_abs_mertensQuotient hθ, h.not_mertensConjecture hθ⟩

end PaperLib.ArithmeticFunction
