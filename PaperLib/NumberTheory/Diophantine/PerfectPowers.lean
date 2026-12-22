module

public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.IntervalCases

/-!
# Perfect Powers in Multiplicative Monoids, Integers, and Rationals

This module defines the perfect-power predicate `IsPerfectPower` and the set `perfectPowers M`
($\mathcal{P}_M := \{a^n : a \in M,\; n \ge 2\}$) in an arbitrary multiplicative monoid $M$, and
develops their algebraic functoriality and Diophantine arithmetic over $\mathbb{N}$, $\mathbb{Z}$,
and $\mathbb{Q}$.

Specifically, we prove:
1. Closure of `IsPerfectPower` under powers $x \mapsto x^k$, squares (`IsSquare.isPerfectPower`),
   special elements ($1 \in \mathcal{P}_M$, $0 \in \mathcal{P}_M$ in monoids with zero, and
   $-1 \in \mathcal{P}_R$ in rings), monoid homomorphisms (`IsPerfectPower.map`,
   `image_perfectPowers_subset`), and multiplicative equivalences (`IsPerfectPower.map_equiv_iff`).
2. Exact reduced-fraction descent over $\mathbb{Q}$ (`Rat.isPerfectPower_div_iff`,
   `Rat.isPerfectPower_num_and_den_of_div`, `Rat.isPerfectPower_num_and_den`), together with full
   faithfulness of the casts $\mathbb{N} \hookrightarrow \mathbb{Z} \hookrightarrow \mathbb{Q}$ on
   perfect powers (`Nat.isPerfectPower_intCast_iff`, `Rat.isPerfectPower_intCast_iff`).
3. Non-power dyadic witnesses: $2 \notin \mathcal{P}_{\mathbb{N}}$,
   $2 \notin \mathcal{P}_{\mathbb{Z}}$, $2 \notin \mathcal{P}_{\mathbb{Q}}$, and
   $-2^{2^\kappa} \notin \mathcal{P}_{\mathbb{Z}}$ / $-2^{2^\kappa} \notin \mathcal{P}_{\mathbb{Q}}$
   for every $\kappa \ge 1$ (`Int.not_isPerfectPower_neg_two_pow_two_pow`,
   `Rat.not_isPerfectPower_neg_two_pow_two_pow`), contrasted with
   $+2^{2^\kappa} \in \mathcal{P}_{\mathbb{Q}}$ (`1 ≤ κ`) and
   $-2^3 = -8 \in \mathcal{P}_{\mathbb{Q}}$, as well as the reduced-fraction converse
   counterexample $4 / 27 \notin \mathcal{P}_{\mathbb{Q}}$
   (`Rat.not_isPerfectPower_four_div_twentySeven`).

## Main declarations

- `IsPerfectPower`, `isPerfectPower_def`, `isPerfectPower_iff`: perfect-power predicate
  $\exists a \in M,\; \exists n \ge 2,\; a^n = x$ in a multiplicative monoid.
- `perfectPowers`, `perfectPowers_def`, `mem_perfectPowers_iff`: the set $\mathcal{P}_M \subseteq M$
  of perfect powers in $M$.
- `IsPerfectPower.pow_of_two_le`, `isPerfectPower_sq`, `IsSquare.isPerfectPower`,
  `IsPerfectPower.pow`, `isPerfectPower_pow_two_pow`, `isPerfectPower_one`, `one_mem_perfectPowers`,
  `isPerfectPower_zero`, `zero_mem_perfectPowers`, `isPerfectPower_neg_one`,
  `neg_one_mem_perfectPowers`, `IsPerfectPower.map`, `IsPerfectPower.map_equiv_iff`,
  `image_perfectPowers_subset`: basic monoid, ring, and homomorphism properties.
- `Rat.isPerfectPower_div_iff`, `Rat.isPerfectPower_num_and_den_of_div`,
  `Rat.isPerfectPower_num_and_den`, `Rat.isPerfectPower_intCast_iff`,
  `Nat.isPerfectPower_intCast_iff`: reduced-fraction characterization and cast equivalences.
- `Nat.not_isPerfectPower_two`, `Int.not_isPerfectPower_two`, `Rat.not_isPerfectPower_two`,
  `Int.not_isPerfectPower_neg_two_pow_two_pow`, `Rat.not_isPerfectPower_neg_two_pow_two_pow`:
  dyadic non-perfect-power theorems over $\mathbb{N}$, $\mathbb{Z}$, and $\mathbb{Q}$.
- `Int.two_pow_two_pow_mem_perfectPowers`, `Rat.two_pow_two_pow_mem_perfectPowers`,
  `Int.neg_two_pow_three_mem_perfectPowers`, `Rat.neg_two_pow_three_mem_perfectPowers`,
  `Rat.isPerfectPower_neg_eight_div_twentySeven`, `Rat.not_isPerfectPower_four_div_twentySeven`,
  `Rat.exists_coprime_isPerfectPower_not_isPerfectPower_div`: intended-domain and sharpness
  witnesses.

## References

* Katerina Santicola, *Reverse Engineered Diophantine Equations over $\mathbb{Q}$*,
  arXiv:2208.05145 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Monoid Perfect Powers -/

section Monoid

/-- An element `x` of a multiplicative monoid `M` is a **perfect power** if `x = a ^ n` for some
base `a : M` and exponent `n : ℕ` with `2 ≤ n`. -/
def IsPerfectPower {M : Type*} [Monoid M] (x : M) : Prop :=
  ∃ (a : M) (n : ℕ), 2 ≤ n ∧ a ^ n = x

theorem isPerfectPower_def {M : Type*} [Monoid M] (x : M) :
    IsPerfectPower x = (∃ (a : M) (n : ℕ), 2 ≤ n ∧ a ^ n = x) :=
  rfl

@[grind =]
theorem isPerfectPower_iff {M : Type*} [Monoid M] {x : M} :
    IsPerfectPower x ↔ ∃ (a : M) (n : ℕ), 2 ≤ n ∧ a ^ n = x :=
  Iff.rfl

/-- The set $\mathcal{P}_M := \{x \in M : \mathrm{IsPerfectPower}(x)\}$ of perfect powers in a
multiplicative monoid `M`. -/
def perfectPowers (M : Type*) [Monoid M] : Set M :=
  {x | IsPerfectPower x}

theorem perfectPowers_def (M : Type*) [Monoid M] :
    perfectPowers M = {x | IsPerfectPower x} :=
  rfl

@[simp, grind =]
theorem mem_perfectPowers_iff {M : Type*} [Monoid M] {x : M} :
    x ∈ perfectPowers M ↔ IsPerfectPower x :=
  Iff.rfl

/-- Any $n$-th power $a^n$ in a monoid with $n \ge 2$ is a perfect power. -/
theorem IsPerfectPower.pow_of_two_le {M : Type*} [Monoid M] (a : M) {n : ℕ} (hn : 2 ≤ n) :
    IsPerfectPower (a ^ n) :=
  ⟨a, n, hn, rfl⟩

/-- Every square $a^2$ in a monoid is a perfect power. -/
theorem isPerfectPower_sq {M : Type*} [Monoid M] (a : M) : IsPerfectPower (a ^ 2) :=
  .pow_of_two_le a le_rfl

/-- Every square element (`IsSquare x`) in a monoid is a perfect power. -/
theorem IsSquare.isPerfectPower {M : Type*} [Monoid M] {x : M} (hx : IsSquare x) :
    IsPerfectPower x := by
  rcases hx with ⟨a, rfl⟩
  rw [← pow_two]
  exact isPerfectPower_sq a

/-- Perfect powers in a monoid are closed under arbitrary natural-number powers $x \mapsto x^k$
(including $k = 0$, since $x^0 = 1 = 1^2$). -/
theorem IsPerfectPower.pow {M : Type*} [Monoid M] {x : M} (hx : IsPerfectPower x) (k : ℕ) :
    IsPerfectPower (x ^ k) := by
  rcases hx with ⟨a, n, hn, rfl⟩
  refine ⟨a ^ k, n, hn, ?_⟩
  rw [← pow_mul, Nat.mul_comm, pow_mul]

/-- For every $\kappa \ge 1$ and $a \in M$, the dyadic-exponent power $a^{2^\kappa}$ is a perfect
power. -/
theorem isPerfectPower_pow_two_pow {M : Type*} [Monoid M] (a : M) {κ : ℕ} (hκ : 1 ≤ κ) :
    IsPerfectPower (a ^ (2 ^ κ)) :=
  .pow_of_two_le a (by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ κ := Nat.pow_le_pow_right (by decide) hκ)

/-- The identity element $1 = 1^2$ is a perfect power in every monoid. -/
@[simp]
theorem isPerfectPower_one {M : Type*} [Monoid M] : IsPerfectPower (1 : M) :=
  ⟨1, 2, le_rfl, one_pow 2⟩

/-- The identity element $1$ belongs to $\mathcal{P}_M$ in every monoid $M$. -/
theorem one_mem_perfectPowers (M : Type*) [Monoid M] : (1 : M) ∈ perfectPowers M :=
  isPerfectPower_one

/-- Every monoid homomorphism preserves perfect powers. -/
theorem IsPerfectPower.map {M N F : Type*} [Monoid M] [Monoid N] [FunLike F M N]
    [MonoidHomClass F M N] {x : M} (hx : IsPerfectPower x) (f : F) : IsPerfectPower (f x) := by
  rcases hx with ⟨a, n, hn, rfl⟩
  exact ⟨f a, n, hn, (map_pow f a n).symm⟩

/-- Every multiplicative equivalence preserves and reflects perfect powers. -/
theorem IsPerfectPower.map_equiv_iff {M N E : Type*} [Monoid M] [Monoid N] [EquivLike E M N]
    [MulEquivClass E M N] (e : E) {x : M} : IsPerfectPower (e x) ↔ IsPerfectPower x :=
  ⟨fun h ↦ by simpa using h.map (MulEquivClass.toMulEquiv e).symm, fun h ↦ h.map e⟩

/-- Every monoid homomorphism $f : M \to N$ maps $\mathcal{P}_M$ into $\mathcal{P}_N$. -/
theorem image_perfectPowers_subset {M N F : Type*} [Monoid M] [Monoid N] [FunLike F M N]
    [MonoidHomClass F M N] (f : F) : f '' perfectPowers M ⊆ perfectPowers N := by
  rintro _ ⟨x, hx, rfl⟩
  exact hx.map f

end Monoid

section MonoidWithZeroAndRing

/-- In any monoid with zero, $0 = 0^2$ is a perfect power. -/
@[simp]
theorem isPerfectPower_zero {M : Type*} [MonoidWithZero M] : IsPerfectPower (0 : M) :=
  ⟨0, 2, le_rfl, zero_pow (by decide)⟩

/-- In any monoid with zero, $0$ belongs to $\mathcal{P}_M$. -/
theorem zero_mem_perfectPowers (M : Type*) [MonoidWithZero M] : (0 : M) ∈ perfectPowers M :=
  isPerfectPower_zero

/-- In any ring $R$, $-1 = (-1)^3$ is a perfect power. -/
@[simp]
theorem isPerfectPower_neg_one {R : Type*} [Ring R] : IsPerfectPower (-1 : R) :=
  ⟨-1, 3, by decide, Odd.neg_one_pow (by decide)⟩

/-- In any ring $R$, $-1$ belongs to $\mathcal{P}_R$. -/
theorem neg_one_mem_perfectPowers (R : Type*) [Ring R] : (-1 : R) ∈ perfectPowers R :=
  isPerfectPower_neg_one

end MonoidWithZeroAndRing

/-! ### 2. Reduced Fractions and Cast Equivalences over `ℕ`, `ℤ`, and `ℚ` -/

namespace Nat

/-- A natural number $n$ is a perfect power in $\mathbb{Z}$ if and only if it is a perfect power
in $\mathbb{N}$. -/
@[simp]
theorem isPerfectPower_intCast_iff {n : ℕ} : IsPerfectPower (n : ℤ) ↔ IsPerfectPower n := by
  constructor
  · rintro ⟨a, k, hk, hpow⟩
    refine ⟨a.natAbs, k, hk, ?_⟩
    rw [← Int.natAbs_pow, hpow, Int.natAbs_natCast]
  · exact fun hn ↦ hn.map (Nat.castRingHom ℤ)

/-- The prime $2$ is not a perfect power in $\mathbb{N}$. -/
theorem not_isPerfectPower_two : ¬ IsPerfectPower (2 : ℕ) := by
  rintro ⟨a, n, hn, hpow⟩
  rcases a with _ | _ | b
  · rw [zero_pow (by omega)] at hpow
    omega
  · simp only [zero_add, one_pow] at hpow
    omega
  · have h4 : 4 ≤ (b + 1 + 1) ^ n := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ (b + 1 + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ (b + 1 + 1) ^ n := Nat.pow_le_pow_right (by omega) hn
    omega

end Nat

namespace Int

/-- The integer $2$ is not a perfect power in $\mathbb{Z}$. -/
theorem not_isPerfectPower_two : ¬ IsPerfectPower (2 : ℤ) :=
  mt (Nat.isPerfectPower_intCast_iff (n := 2)).mp Nat.not_isPerfectPower_two

/-- For every $\kappa \ge 1$, the negative dyadic integer $-2^{2^\kappa}$ is not a perfect power in
$\mathbb{Z}$. -/
theorem not_isPerfectPower_neg_two_pow_two_pow {κ : ℕ} (hκ : 1 ≤ κ) :
    ¬ IsPerfectPower (-(2 : ℤ) ^ (2 ^ κ)) := by
  rw [← Nat.sub_add_cancel hκ]
  set m := κ - 1
  rintro ⟨a, n, hn, hpow⟩
  have habs : a.natAbs ^ n = 2 ^ (2 ^ (m + 1)) := by
    have h1 := congrArg Int.natAbs hpow
    simpa [Int.natAbs_pow] using h1
  have hdvd_a : a.natAbs ∣ 2 ^ (2 ^ (m + 1)) := by
    rw [← habs]
    exact dvd_pow_self a.natAbs (by omega)
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_a with ⟨r, _, ha_eq⟩
  have hrn : r * n = 2 ^ (m + 1) := by
    apply Nat.pow_right_injective (by decide : 1 < 2)
    dsimp only
    rw [pow_mul, ← ha_eq, habs]
  have hdvd_n : n ∣ 2 ^ (m + 1) := ⟨r, by rw [Nat.mul_comm, hrn]⟩
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_n with ⟨j, _, rfl⟩
  have hj : 1 ≤ j := by
    rcases j with _ | j
    · simp at hn
    · omega
  have heven : Even (2 ^ j) := by
    rw [← Nat.sub_add_cancel hj, pow_succ']
    exact even_two_mul (2 ^ (j - 1))
  have hnonneg : (0 : ℤ) ≤ a ^ (2 ^ j) := heven.pow_nonneg a
  have hpos : (0 : ℤ) < (2 : ℤ) ^ (2 ^ (m + 1)) := by positivity
  rw [hpow] at hnonneg
  omega

/-- Positive counterpart to `Int.not_isPerfectPower_neg_two_pow_two_pow`: for every $\kappa \ge 1$,
$+2^{2^\kappa}$ lies in $\mathcal{P}_{\mathbb{Z}}$. -/
theorem two_pow_two_pow_mem_perfectPowers {κ : ℕ} (hκ : 1 ≤ κ) :
    (2 : ℤ) ^ (2 ^ κ) ∈ perfectPowers ℤ :=
  isPerfectPower_pow_two_pow (2 : ℤ) hκ

/-- Exponent-parity sharpness witness: unlike $-2^{2^\kappa}$ ($\kappa \ge 1$), the odd-exponent
negative power $-2^3 = -8 = (-2)^3$ lies in $\mathcal{P}_{\mathbb{Z}}$. -/
theorem neg_two_pow_three_mem_perfectPowers : -(2 : ℤ) ^ 3 ∈ perfectPowers ℤ :=
  ⟨-2, 3, by decide, by norm_num⟩

end Int

namespace Rat

private lemma int_eq_of_dvd_of_nonneg {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a ∣ b) (hba : b ∣ a) : a = b := by
  have hnat : a.natAbs = b.natAbs :=
    Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr hab) (Int.natAbs_dvd_natAbs.mpr hba)
  rw [← Int.natAbs_of_nonneg ha, ← Int.natAbs_of_nonneg hb, hnat]

/-- Reduced-fraction characterization of rational perfect powers: for coprime integers $u, v$ with
$v \ge 1$, the fraction $u / v \in \mathbb{Q}$ is a perfect power if and only if there exist a
common exponent $n \ge 2$ and coprime integers $r, s$ with $s \ge 1$ such that $r^n = u$ and
$s^n = v$. -/
theorem isPerfectPower_div_iff {u v : ℤ} (hv : 1 ≤ v) (hcop : IsCoprime u v) :
    IsPerfectPower ((u : ℚ) / v) ↔
      ∃ (r s : ℤ) (n : ℕ), 2 ≤ n ∧ 1 ≤ s ∧ IsCoprime r s ∧ r ^ n = u ∧ s ^ n = v := by
  constructor
  · rintro ⟨q, n, hn, hq⟩
    set r : ℤ := q.num
    set s : ℤ := (q.den : ℤ)
    have hs_pos : 1 ≤ s := by
      have hden : 0 < q.den := q.den_pos
      omega
    have hcop_rs : IsCoprime r s := Int.isCoprime_iff_gcd_eq_one.mpr q.reduced
    have hq_eq : ((r : ℚ) / s) ^ n = (u : ℚ) / v := by
      simpa [r, s, Int.cast_natCast, Rat.num_div_den] using hq
    have hv_ne : (v : ℚ) ≠ 0 := by exact_mod_cast (by omega : v ≠ 0)
    have hs_pow_ne : (s : ℚ) ^ n ≠ 0 := pow_ne_zero n (by exact_mod_cast (by omega : s ≠ 0))
    have hcross_rat : (r : ℚ) ^ n * v = u * (s : ℚ) ^ n := by
      rw [div_pow] at hq_eq
      exact (div_eq_div_iff hs_pow_ne hv_ne).mp hq_eq
    have hcross : r ^ n * v = u * s ^ n := by exact_mod_cast hcross_rat
    have hcop_pow : IsCoprime (r ^ n) (s ^ n) := hcop_rs.pow
    have hs_dvd_v : s ^ n ∣ v :=
      hcop_pow.symm.dvd_of_dvd_mul_left ⟨u, by rw [hcross, mul_comm]⟩
    have hv_dvd_s : v ∣ s ^ n :=
      hcop.symm.dvd_of_dvd_mul_left ⟨r ^ n, by rw [← hcross, mul_comm]⟩
    have hs_eq_v : s ^ n = v :=
      int_eq_of_dvd_of_nonneg (pow_nonneg (by omega) n) (by omega) hs_dvd_v hv_dvd_s
    have hr_eq_u : r ^ n = u := by
      apply mul_right_cancel₀ (by omega : v ≠ 0)
      rw [hcross, hs_eq_v]
    exact ⟨r, s, n, hn, hs_pos, hcop_rs, hr_eq_u, hs_eq_v⟩
  · rintro ⟨r, s, n, hn, _, _, rfl, rfl⟩
    refine ⟨(r : ℚ) / s, n, hn, ?_⟩
    rw [div_pow]
    push_cast
    rfl

/-- If $u, v \in \mathbb{Z}$ satisfy $v \ge 1$, $\gcd(u, v) = 1$, and $u / v \in
\mathcal{P}_{\mathbb{Q}}$, then both $u \in \mathcal{P}_{\mathbb{Z}}$ and $v \in
\mathcal{P}_{\mathbb{Z}}$. -/
theorem isPerfectPower_num_and_den_of_div {u v : ℤ} (hv : 1 ≤ v) (hcop : IsCoprime u v)
    (h : IsPerfectPower ((u : ℚ) / v)) : IsPerfectPower u ∧ IsPerfectPower v := by
  rcases (isPerfectPower_div_iff hv hcop).mp h with ⟨r, s, n, hn, _, _, rfl, rfl⟩
  exact ⟨.pow_of_two_le r hn, .pow_of_two_le s hn⟩

/-- If a rational number $q \in \mathbb{Q}$ is a perfect power, then its reduced numerator `q.num`
and denominator `(q.den : ℤ)` are both integer perfect powers. -/
theorem isPerfectPower_num_and_den {q : ℚ} (hq : IsPerfectPower q) :
    IsPerfectPower q.num ∧ IsPerfectPower (q.den : ℤ) := by
  have hden : 1 ≤ (q.den : ℤ) := by
    have hpos : 0 < q.den := q.den_pos
    omega
  have hcop : IsCoprime q.num (q.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr q.reduced
  refine isPerfectPower_num_and_den_of_div hden hcop ?_
  simpa [Int.cast_natCast, Rat.num_div_den] using hq

/-- An integer $x$ is a perfect power in $\mathbb{Q}$ if and only if it is a perfect power in
$\mathbb{Z}$. -/
@[simp]
theorem isPerfectPower_intCast_iff {x : ℤ} : IsPerfectPower (x : ℚ) ↔ IsPerfectPower x := by
  constructor
  · intro hx
    simpa [Rat.num_intCast] using (isPerfectPower_num_and_den hx).1
  · exact fun hx ↦ hx.map (Int.castRingHom ℚ)

/-- The rational number $2$ is not a perfect power in $\mathbb{Q}$. -/
theorem not_isPerfectPower_two : ¬ IsPerfectPower (2 : ℚ) :=
  mt (isPerfectPower_intCast_iff (x := 2)).mp Int.not_isPerfectPower_two

/-- For every $\kappa \ge 1$, the negative dyadic rational $-2^{2^\kappa}$ is not a perfect power
in $\mathbb{Q}$. -/
theorem not_isPerfectPower_neg_two_pow_two_pow {κ : ℕ} (hκ : 1 ≤ κ) :
    ¬ IsPerfectPower (-(2 : ℚ) ^ (2 ^ κ)) := by
  have hcast : (-(2 : ℚ) ^ (2 ^ κ)) = ((-(2 : ℤ) ^ (2 ^ κ) : ℤ) : ℚ) := by push_cast; rfl
  rw [hcast, isPerfectPower_intCast_iff]
  exact Int.not_isPerfectPower_neg_two_pow_two_pow hκ

/-- Positive counterpart to `Rat.not_isPerfectPower_neg_two_pow_two_pow`: for every $\kappa \ge 1$,
$+2^{2^\kappa}$ lies in $\mathcal{P}_{\mathbb{Q}}$. -/
theorem two_pow_two_pow_mem_perfectPowers {κ : ℕ} (hκ : 1 ≤ κ) :
    (2 : ℚ) ^ (2 ^ κ) ∈ perfectPowers ℚ :=
  isPerfectPower_pow_two_pow (2 : ℚ) hκ

/-- Exponent-parity sharpness witness: unlike $-2^{2^\kappa}$ ($\kappa \ge 1$), the odd-exponent
negative dyadic rational $-2^3 = -8 = (-2)^3$ lies in $\mathcal{P}_{\mathbb{Q}}$. -/
theorem neg_two_pow_three_mem_perfectPowers : -(2 : ℚ) ^ 3 ∈ perfectPowers ℚ :=
  ⟨-2, 3, by decide, by norm_num⟩

/-- Non-degenerate negative non-integer witness satisfying all hypotheses of
`Rat.isPerfectPower_num_and_den_of_div`: $(-8) / 27 = (-2 / 3)^3 \in \mathcal{P}_{\mathbb{Q}}$. -/
theorem isPerfectPower_neg_eight_div_twentySeven : IsPerfectPower ((-8 : ℚ) / 27) :=
  ⟨(-2 : ℚ) / 3, 3, by decide, by norm_num⟩

/-- Converse-sharpness counterexample for `Rat.isPerfectPower_num_and_den_of_div`: $4 = 2^2$ and
$27 = 3^3$ are coprime integer perfect powers, yet $4 / 27 \notin \mathcal{P}_{\mathbb{Q}}$ because
their exponents have no common divisor $\ge 2$. -/
theorem not_isPerfectPower_four_div_twentySeven : ¬ IsPerfectPower ((4 : ℚ) / 27) := by
  have hcop : IsCoprime (4 : ℤ) 27 := ⟨7, -1, by decide⟩
  rw [show ((4 : ℚ) / 27) = ((4 : ℤ) : ℚ) / (27 : ℤ) by norm_num]
  rw [isPerfectPower_div_iff (by decide) hcop]
  rintro ⟨r, s, n, hn, hs, _, hr, hs_pow⟩
  have hr_abs : r.natAbs ^ n = 4 := by
    have h1 := congrArg Int.natAbs hr
    simpa [Int.natAbs_pow] using h1
  have hr_eq : r.natAbs = 2 := by
    by_contra hne
    rcases lt_trichotomy r.natAbs 2 with hlt | heq | hgt
    · interval_cases hval : r.natAbs
      · rw [zero_pow (by omega)] at hr_abs
        omega
      · rw [one_pow] at hr_abs
        omega
    · exact hne heq
    · have h9 : 9 ≤ r.natAbs ^ n := by
        calc 9 = 3 ^ 2 := rfl
          _ ≤ r.natAbs ^ 2 := Nat.pow_le_pow_left hgt 2
          _ ≤ r.natAbs ^ n := Nat.pow_le_pow_right (by omega) hn
      omega
  have hn_eq : n = 2 := by
    apply Nat.pow_right_injective (by decide : 1 < 2)
    simpa [hr_eq] using hr_abs
  subst hn_eq
  by_cases hs5 : s ≤ 5
  · interval_cases s <;> norm_num at hs_pow
  · have h36 : (36 : ℤ) ≤ s ^ 2 := by
      calc (36 : ℤ) = 6 ^ 2 := rfl
        _ ≤ s ^ 2 := pow_le_pow_left₀ (by omega) (by omega) 2
    omega

/-- Packaging of the converse failure of `Rat.isPerfectPower_num_and_den_of_div`: there exist
coprime integers $u, v$ with $v \ge 1$, $u \in \mathcal{P}_{\mathbb{Z}}$, and $v \in
\mathcal{P}_{\mathbb{Z}}$ such that $u / v \notin \mathcal{P}_{\mathbb{Q}}$. -/
theorem exists_coprime_isPerfectPower_not_isPerfectPower_div :
    ∃ u v : ℤ, 1 ≤ v ∧ IsCoprime u v ∧ IsPerfectPower u ∧ IsPerfectPower v ∧
      ¬ IsPerfectPower ((u : ℚ) / v) :=
  ⟨4, 27, by decide, ⟨7, -1, by decide⟩, ⟨2, 2, le_rfl, by norm_num⟩,
    ⟨3, 3, by decide, by norm_num⟩, by simpa using not_isPerfectPower_four_div_twentySeven⟩

end Rat
