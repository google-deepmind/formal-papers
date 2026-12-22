module

public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Base-$p$ Digitwise Partial Order and Lucas--Pardue Non-Divisibility Criteria

This module develops the base-$p$ digitwise partial order `Nat.padicDigitLE p m n`
($m \preceq_p n$), defined by requiring $m / p^k \bmod p \le n / p^k \bmod p$ for every digit
index $k \in \mathbb{N}$, together with its decidability, order and base-$p$ shift properties,
single-digit and carry-free
addition characterizations, Lucas's prime non-divisibility criterion for binomial coefficients
(Lucas 1878), and Pardue's carry-free and prefix-sum criteria for multinomial coefficients
(Pardue 1994, *Nonstandard Borel-fixed ideals*, Corollary II.3), all proved under standard Lean
axioms.

## Main declarations

- `Nat.padicDigitLE`, `Nat.padicDigitLE_def`, `Nat.padicDigitLE_iff_forall_lt_max_add_one`,
  `Nat.instDecidablePadicDigitLE`: definition, unfolding characterization, finite digit bound, and
  computable `Decidable` instance for $m \preceq_p n$.
- `Nat.padicDigitLE_zero_left`, `Nat.padicDigitLE_self`, `Nat.padicDigitLE_refl`,
  `Nat.padicDigitLE_trans`, `Nat.padicDigitLE_zero_right_iff`,
  `Nat.padicDigitLE_iff_mod_and_div`, `Nat.padicDigitLE_antisymm`, `Nat.padicDigitLE_le`,
  `Nat.padicDigitLE_mul_pow`: partial order axioms for $p \ge 2$, base-$p$ shift recurrence, and
  scalar domination $m \preceq_p n \implies m \le n$.
- `Nat.div_pow_mod_add_pow_succ_mul`, `Nat.div_pow_mod_sub_pow_succ_mul`,
  `Nat.div_pow_mod_add_mul_pow_of_lt`, `Nat.div_pow_mod_single_digit_pow_mul`,
  `Nat.padicDigitLE_single_digit_pow_mul`: invariance of lower base-$p$ digits under higher-digit
  perturbations and isolation of single-digit powers $d p^r \preceq_p n$.
- `Nat.padicDigitLE_add_iff_disjoint`, `Nat.padicDigitLE_add_iff_right`,
  `Nat.div_pow_mod_add_of_padicDigitLE`, `Nat.padicDigitLE_sub_of_padicDigitLE`,
  `Nat.div_pow_mod_sub_of_padicDigitLE`: carry-free base-$p$ addition and subtraction identities.
- `Nat.not_prime_dvd_choose_iff_padicDigitLE`:
  Lucas's binomial non-divisibility criterion $p \nmid \binom{n}{k} \iff k \preceq_p n$.
- `Nat.not_prime_dvd_multinomial_iff`, `Nat.not_prime_dvd_multinomial_iff_eq_sum`,
  `Nat.padicDigitLE_sum_of_not_prime_dvd_multinomial`, `Nat.not_prime_dvd_multinomial_pair_iff`,
  `Nat.multinomial_fin_eq_prod_choose`, `Nat.not_prime_dvd_multinomial_fin_iff_Ici`,
  `Nat.not_prime_dvd_multinomial_fin_iff_prefix`: Pardue's carry-free digit sum and prefix-sum
  non-divisibility characterizations for multinomial coefficients.

## References

* Eduardo Camps-Moreno, Hiram H. López, Eliseo Sarmiento, Ivan Soprunov, *On the affine
  permutation group of certain decreasing Cartesian codes*, arXiv:2405.08112 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Nat

/-! ### Definition and decidability of base-$p$ digitwise order -/

/-- Base-$p$ digitwise partial order $m \preceq_p n$: every base-$p$ digit of $m$ is less than
or equal to the corresponding base-$p$ digit of $n$. -/
def padicDigitLE (p m n : ℕ) : Prop :=
  ∀ k : ℕ, m / p ^ k % p ≤ n / p ^ k % p

/-- Unfolding equivalence for `Nat.padicDigitLE`. -/
theorem padicDigitLE_def (p m n : ℕ) :
    padicDigitLE p m n ↔ ∀ k : ℕ, m / p ^ k % p ≤ n / p ^ k % p :=
  Iff.rfl

/-- For any base $p \in \mathbb{N}$, all digits at indices $k \ge \max(m, n) + 1$ vanish on the
left-hand side, so `Nat.padicDigitLE p m n` reduces to checking $k < \max(m, n) + 1$. -/
theorem padicDigitLE_iff_forall_lt_max_add_one (p m n : ℕ) :
    padicDigitLE p m n ↔ ∀ k < max m n + 1, m / p ^ k % p ≤ n / p ^ k % p := by
  refine ⟨fun h k _ ↦ h k, fun h k ↦ ?_⟩
  by_cases hk : k < max m n + 1
  · exact h k hk
  · rcases eq_or_ne p 0 with rfl | hp0
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp
    · rcases eq_or_ne p 1 with rfl | hp1
      · simp [Nat.mod_one]
      · have hp2 : 2 ≤ p := by omega
        have hm_lt_pow : m < p ^ k := by
          calc
            m < max m n + 1 := by omega
            _ < 2 ^ (max m n + 1) := Nat.lt_two_pow_self
            _ ≤ p ^ (max m n + 1) := Nat.pow_le_pow_left hp2 _
            _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        simp [Nat.div_eq_of_lt hm_lt_pow]

/-- Computable `Decidable` instance for `Nat.padicDigitLE` via the finite digit bound
`max m n + 1`. -/
instance instDecidablePadicDigitLE (p m n : ℕ) : Decidable (padicDigitLE p m n) :=
  decidable_of_iff (∀ k < max m n + 1, m / p ^ k % p ≤ n / p ^ k % p)
    (padicDigitLE_iff_forall_lt_max_add_one p m n).symm

/-! ### Basic order properties and base-$p$ shift recurrence -/

/-- Zero is the bottom element for `Nat.padicDigitLE p` for every base $p$. -/
@[simp]
theorem padicDigitLE_zero_left (p n : ℕ) : padicDigitLE p 0 n := by
  intro k
  simp

/-- Reflexivity of `Nat.padicDigitLE p` as a `@[simp]` lemma. -/
@[simp]
theorem padicDigitLE_self (p n : ℕ) : padicDigitLE p n n :=
  fun _ ↦ le_rfl

/-- Reflexivity of `Nat.padicDigitLE p`. -/
theorem padicDigitLE_refl (p n : ℕ) : padicDigitLE p n n :=
  padicDigitLE_self p n

/-- Transitivity of `Nat.padicDigitLE p`. -/
theorem padicDigitLE_trans {p a b c : ℕ}
    (hab : padicDigitLE p a b) (hbc : padicDigitLE p b c) :
    padicDigitLE p a c :=
  fun k ↦ (hab k).trans (hbc k)

/-- Splitting `Nat.padicDigitLE p m n` into the units digit $m \bmod p \le n \bmod p$ and the
shifted quotient $m / p \preceq_p n / p$. -/
theorem padicDigitLE_iff_mod_and_div {p m n : ℕ} :
    padicDigitLE p m n ↔ m % p ≤ n % p ∧ padicDigitLE p (m / p) (n / p) := by
  constructor
  · intro h
    refine ⟨by simpa using h 0, fun k ↦ ?_⟩
    have hk := h (k + 1)
    rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hk
  · rintro ⟨h0, hdiv⟩ k
    cases k with
    | zero => simpa using h0
    | succ k =>
      have hk := hdiv k
      rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]

/-- For $p \ge 2$, the only natural number with $m \preceq_p 0$ is $m = 0$. -/
theorem padicDigitLE_zero_right_iff {p m : ℕ} (hp : 2 ≤ p) :
    padicDigitLE p m 0 ↔ m = 0 := by
  constructor
  · intro h
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · rfl
      · obtain ⟨hmod, hdiv⟩ := padicDigitLE_iff_mod_and_div.mp h
        simp only [Nat.zero_mod, Nat.zero_div, nonpos_iff_eq_zero] at hmod hdiv
        have hdiv_zero : m / p = 0 :=
          ih (m / p) (Nat.div_lt_self (Nat.pos_of_ne_zero hm0) hp) hdiv
        have hdecomp := Nat.div_add_mod m p
        rw [hdiv_zero, hmod] at hdecomp
        simpa using hdecomp.symm
  · rintro rfl
    exact padicDigitLE_zero_left p 0

/-- Antisymmetry of `Nat.padicDigitLE p` for every base $p \ge 2$. -/
theorem padicDigitLE_antisymm {p m n : ℕ} (hp : 2 ≤ p)
    (hmn : padicDigitLE p m n) (hnm : padicDigitLE p n m) : m = n := by
  induction m using Nat.strong_induction_on generalizing n with
  | ind m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · exact ((padicDigitLE_zero_right_iff hp).mp hnm).symm
    · obtain ⟨hmod₁, hdiv₁⟩ := padicDigitLE_iff_mod_and_div.mp hmn
      obtain ⟨hmod₂, hdiv₂⟩ := padicDigitLE_iff_mod_and_div.mp hnm
      have hmod : m % p = n % p := le_antisymm hmod₁ hmod₂
      have hdiv : m / p = n / p :=
        ih (m / p) (Nat.div_lt_self (Nat.pos_of_ne_zero hm0) hp) hdiv₁ hdiv₂
      calc
        m = p * (m / p) + m % p := (Nat.div_add_mod m p).symm
        _ = p * (n / p) + n % p := by rw [hdiv, hmod]
        _ = n := Nat.div_add_mod n p

/-- Digitwise domination $m \preceq_p n$ implies standard integer order $m \le n$ whenever
$p \ge 2$. -/
theorem padicDigitLE_le {p m n : ℕ} (hp : 2 ≤ p) (h : padicDigitLE p m n) : m ≤ n := by
  induction m using Nat.strong_induction_on generalizing n with
  | ind m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · exact Nat.zero_le n
    · obtain ⟨hmod, hdiv⟩ := padicDigitLE_iff_mod_and_div.mp h
      have hdiv_le : m / p ≤ n / p :=
        ih (m / p) (Nat.div_lt_self (Nat.pos_of_ne_zero hm0) hp) hdiv
      calc
        m = p * (m / p) + m % p := (Nat.div_add_mod m p).symm
        _ ≤ p * (n / p) + n % p := by gcongr
        _ = n := Nat.div_add_mod n p

/-- Multiplying both sides by $p^r$ ($p > 0$) preserves and reflects `Nat.padicDigitLE p`. -/
theorem padicDigitLE_mul_pow {p m n r : ℕ} (hp : 0 < p) :
    padicDigitLE p (m * p ^ r) (n * p ^ r) ↔ padicDigitLE p m n := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc, padicDigitLE_iff_mod_and_div]
    simp only [Nat.mul_mod_left, le_refl, Nat.mul_div_cancel _ hp, true_and]
    exact ih

/-! ### Base-$p$ digit isolation and invariance under higher-digit shifts -/

/-- Adding a multiple of $p^{r+1}$ does not change the $r$-th base-$p$ digit. -/
theorem div_pow_mod_add_pow_succ_mul (p x c r : ℕ) :
    (x + c * p ^ (r + 1)) / p ^ r % p = x / p ^ r % p := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · have hp : 0 < p := Nat.pos_of_ne_zero hp0
    have hmul : c * p ^ (r + 1) = (c * p) * p ^ r := by
      rw [pow_succ]
      ring
    rw [hmul, Nat.add_mul_div_right _ _ (Nat.pow_pos hp), Nat.add_mul_mod_self_right]

/-- Subtracting a multiple of $p^{r+1}$ does not change the $r$-th base-$p$ digit. -/
theorem div_pow_mod_sub_pow_succ_mul {p x c r : ℕ} (h : c * p ^ (r + 1) ≤ x) :
    (x - c * p ^ (r + 1)) / p ^ r % p = x / p ^ r % p := by
  have hx : x - c * p ^ (r + 1) + c * p ^ (r + 1) = x := Nat.sub_add_cancel h
  calc
    (x - c * p ^ (r + 1)) / p ^ r % p
        = (x - c * p ^ (r + 1) + c * p ^ (r + 1)) / p ^ r % p :=
          (div_pow_mod_add_pow_succ_mul p (x - c * p ^ (r + 1)) c r).symm
    _ = x / p ^ r % p := by rw [hx]

/-- Adding a multiple of $p^s$ with $r < s$ does not change the $r$-th base-$p$ digit. -/
theorem div_pow_mod_add_mul_pow_of_lt (p x c r s : ℕ) (hrs : r < s) :
    (x + c * p ^ s) / p ^ r % p = x / p ^ r % p := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + (r + 1) := ⟨s - (r + 1), by omega⟩
  have hmul : c * p ^ (t + (r + 1)) = (c * p ^ t) * p ^ (r + 1) := by
    rw [pow_add]
    ring
  rw [hmul, div_pow_mod_add_pow_succ_mul]

/-- Exact formula for the $k$-th base-$p$ digit of a single-digit power $d \cdot p^r$
($0 \le d < p$). -/
theorem div_pow_mod_single_digit_pow_mul {p d r : ℕ} (hp : 0 < p) (hd : d < p) (k : ℕ) :
    (d * p ^ r) / p ^ k % p = if k = r then d else 0 := by
  split_ifs with hkr
  · subst hkr
    rw [Nat.mul_div_cancel _ (Nat.pow_pos hp), Nat.mod_eq_of_lt hd]
  · rcases lt_or_gt_of_ne hkr with hlt | hgt
    · have h0 := div_pow_mod_add_mul_pow_of_lt p 0 d k r hlt
      simpa using h0
    · have hlt_pow : d * p ^ r < p ^ k := by
        calc
          d * p ^ r < p * p ^ r := Nat.mul_lt_mul_of_pos_right hd (Nat.pow_pos hp)
          _ = p ^ (r + 1) := by rw [pow_succ']
          _ ≤ p ^ k := Nat.pow_le_pow_right hp hgt
      simp [Nat.div_eq_of_lt hlt_pow]

/-- Single-digit isolation: for $0 < p$ and $d < p$, $d \cdot p^r \preceq_p n$ holds if and only if
$d \le n / p^r \bmod p$. -/
theorem padicDigitLE_single_digit_pow_mul {p d r n : ℕ} (hp : 0 < p) (hd : d < p) :
    padicDigitLE p (d * p ^ r) n ↔ d ≤ n / p ^ r % p := by
  constructor
  · intro h
    have hr := h r
    rw [div_pow_mod_single_digit_pow_mul hp hd r, ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne)]
      at hr
    exact hr
  · intro hdr k
    rw [div_pow_mod_single_digit_pow_mul hp hd k]
    split_ifs with hkr
    · subst hkr
      exact hdr
    · exact Nat.zero_le _

/-! ### Carry-free base-$p$ addition and subtraction -/

private lemma mod_lt_add_of_mod_le_add {p a b : ℕ} (hp : 2 ≤ p)
    (h : a % p ≤ (a + b) % p) : a % p + b % p < p := by
  have hp0 : 0 < p := by omega
  have ha : a % p < p := Nat.mod_lt a hp0
  have hb : b % p < p := Nat.mod_lt b hp0
  have hmod : (a + b) % p = (a % p + b % p) % p := Nat.add_mod a b p
  by_contra! hge
  have hlt2p : a % p + b % p < p + p := by omega
  have hsub : (a % p + b % p) % p = a % p + b % p - p := by
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem padicDigitLE_add_iff_disjoint_aux {p a b : ℕ} (hp : 2 ≤ p) :
    (∀ k : ℕ, a / p ^ k % p + b / p ^ k % p < p) ↔ padicDigitLE p a (a + b) := by
  have hp0 : 0 < p := by omega
  induction hsum : a + b using Nat.strong_induction_on generalizing a b with
  | ind s ih =>
    rcases eq_or_ne s 0 with rfl | hs0
    · have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0 hb0
      simp only [Nat.zero_div, Nat.zero_mod, add_zero, padicDigitLE_zero_left, iff_true]
      intro _
      omega
    · constructor
      · intro hdisj
        have h0 : a % p + b % p < p := by simpa using hdisj 0
        have hmod : (a + b) % p = a % p + b % p := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt h0]
        have hdiv : (a + b) / p = a / p + b / p := by
          rw [Nat.add_div hp0, ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr h0)),
            add_zero]
        have hs_pos : 0 < a + b := by omega
        have hlt_sum : a / p + b / p < s := by
          rw [← hdiv]
          exact hsum ▸ Nat.div_lt_self hs_pos hp
        have hdiv_le : padicDigitLE p (a / p) (a / p + b / p) := by
          refine (ih (a / p + b / p) hlt_sum rfl).mp fun k ↦ ?_
          have hk := hdisj (k + 1)
          rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hk
        refine padicDigitLE_iff_mod_and_div.mpr ⟨?_, ?_⟩
        · rw [← hsum, hmod]
          omega
        · rw [← hsum, hdiv]
          exact hdiv_le
      · intro hle
        rw [← hsum] at hle
        obtain ⟨hmod0, hdiv_le⟩ := padicDigitLE_iff_mod_and_div.mp hle
        have h0 : a % p + b % p < p := mod_lt_add_of_mod_le_add hp hmod0
        have hdiv : (a + b) / p = a / p + b / p := by
          rw [Nat.add_div hp0, ite_eq_right_iff.mpr (fun hle' ↦ absurd hle' (not_le.mpr h0)),
            add_zero]
        have hs_pos : 0 < a + b := by omega
        have hlt_sum : a / p + b / p < s := by
          rw [← hdiv]
          exact hsum ▸ Nat.div_lt_self hs_pos hp
        rw [hdiv] at hdiv_le
        have hdisj_div : ∀ k : ℕ, (a / p) / p ^ k % p + (b / p) / p ^ k % p < p :=
          (ih (a / p + b / p) hlt_sum rfl).mpr hdiv_le
        intro k
        cases k with
        | zero => simpa using h0
        | succ k =>
          have hk := hdisj_div k
          rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]

/-- Carry-free base-$p$ addition characterization ($p \ge 2$): when $a + b = c$, there are no
base-$p$ carries in $a + b$ if and only if $a \preceq_p c$. -/
theorem padicDigitLE_add_iff_disjoint {p a b c : ℕ} (hp : 2 ≤ p) (habc : a + b = c) :
    (∀ k : ℕ, a / p ^ k % p + b / p ^ k % p < p) ↔ padicDigitLE p a c := by
  subst habc
  exact padicDigitLE_add_iff_disjoint_aux hp

/-- Symmetry of carry-free summands: when $a + b = c$ ($p \ge 2$), $a \preceq_p c$ holds if and
only if $b \preceq_p c$. -/
theorem padicDigitLE_add_iff_right {p a b c : ℕ} (hp : 2 ≤ p) (habc : a + b = c) :
    padicDigitLE p a c ↔ padicDigitLE p b c := by
  rw [← padicDigitLE_add_iff_disjoint hp habc,
    ← padicDigitLE_add_iff_disjoint hp (add_comm b a |>.trans habc)]
  simp only [add_comm]

/-- When $a + b = c$ ($p \ge 2$) and $a \preceq_p c$, every base-$p$ digit of $c$ is the exact
sum of the corresponding base-$p$ digits of $a$ and $b$. -/
theorem div_pow_mod_add_of_padicDigitLE {p a b c : ℕ} (hp : 2 ≤ p) (habc : a + b = c)
    (h : padicDigitLE p a c) (k : ℕ) :
    c / p ^ k % p = a / p ^ k % p + b / p ^ k % p := by
  induction k generalizing a b c with
  | zero =>
    have hdisj := ((padicDigitLE_add_iff_disjoint hp habc).mpr h) 0
    subst habc
    simp only [pow_zero, Nat.div_one] at hdisj ⊢
    rw [Nat.add_mod, Nat.mod_eq_of_lt hdisj]
  | succ k ih =>
    have hp0 : 0 < p := by omega
    have h0 : a % p + b % p < p := by
      simpa using ((padicDigitLE_add_iff_disjoint hp habc).mpr h) 0
    have hdiv_add : a / p + b / p = c / p := by
      subst habc
      rw [Nat.add_div hp0, ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr h0)), add_zero]
    have hle_div : padicDigitLE p (a / p) (c / p) := (padicDigitLE_iff_mod_and_div.mp h).2
    simpa only [pow_succ', ← Nat.div_div_eq_div_mul] using ih hdiv_add hle_div

/-- Subtraction closure for `Nat.padicDigitLE p` ($p \ge 2$): if $a \preceq_p c$, then
$c - a \preceq_p c$. -/
theorem padicDigitLE_sub_of_padicDigitLE {p a c : ℕ} (hp : 2 ≤ p) (h : padicDigitLE p a c) :
    padicDigitLE p (c - a) c :=
  (padicDigitLE_add_iff_right hp (Nat.add_sub_of_le (padicDigitLE_le hp h))).mp h

/-- Digitwise subtraction identity ($p \ge 2$): if $a \preceq_p c$, then every base-$p$ digit of
$c - a$ is the difference of the corresponding base-$p$ digits of $c$ and $a$. -/
theorem div_pow_mod_sub_of_padicDigitLE {p a c : ℕ} (hp : 2 ≤ p) (h : padicDigitLE p a c)
    (k : ℕ) :
    (c - a) / p ^ k % p = c / p ^ k % p - a / p ^ k % p := by
  have hadd := div_pow_mod_add_of_padicDigitLE hp (Nat.add_sub_of_le (padicDigitLE_le hp h)) h k
  omega

/-! ### Lucas's theorem and prime non-divisibility of binomial coefficients -/

/-- **Lucas's Non-Divisibility Criterion** (Lucas 1878): for a prime $p$ and $k, n \in \mathbb{N}$,
$p \nmid \binom{n}{k}$ if and only if $k \preceq_p n$. -/
theorem not_prime_dvd_choose_iff_padicDigitLE {p k n : ℕ} [Fact p.Prime] :
    ¬ p ∣ n.choose k ↔ padicDigitLE p k n := by
  have hp : p.Prime := Fact.out
  by_cases hkn : k ≤ n
  · let a : ℕ := max n k + 1
    have hn_lt : n < p ^ a := by
      calc
        n < a := by omega
        _ < 2 ^ a := Nat.lt_two_pow_self
        _ ≤ p ^ a := Nat.pow_le_pow_left hp.two_le a
    have hk_lt : k < p ^ a := by
      calc
        k < a := by omega
        _ < 2 ^ a := Nat.lt_two_pow_self
        _ ≤ p ^ a := Nat.pow_le_pow_left hp.two_le a
    have hlucas : n.choose k ≡
        ∏ i ∈ Finset.range a, (n / p ^ i % p).choose (k / p ^ i % p) [MOD p] :=
      Choose.lucas_theorem_nat hn_lt hk_lt
    have hdvd_iff :
        p ∣ n.choose k ↔ p ∣ ∏ i ∈ Finset.range a, (n / p ^ i % p).choose (k / p ^ i % p) := by
      rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
      exact ⟨fun h ↦ hlucas.symm.trans h, fun h ↦ hlucas.trans h⟩
    rw [hdvd_iff, _root_.Prime.dvd_finsetProd_iff hp.prime]
    push Not
    constructor
    · intro h i
      by_cases hi : i < a
      · have hndvd := h i (Finset.mem_range.mpr hi)
        by_contra! hgt
        exact hndvd (by simp [Nat.choose_eq_zero_of_lt hgt])
      · have hk_pow : k < p ^ i := lt_of_lt_of_le hk_lt (Nat.pow_le_pow_right hp.pos (by omega))
        simp [Nat.div_eq_of_lt hk_pow]
    · intro h i _
      have hle : k / p ^ i % p ≤ n / p ^ i % p := h i
      have hn_dig : n / p ^ i % p < p := Nat.mod_lt _ hp.pos
      have hnot_fac : ¬ p ∣ (n / p ^ i % p)! := hp.dvd_factorial.not.mpr (not_le.mpr hn_dig)
      exact fun hdvd ↦ hnot_fac
        (dvd_trans hdvd ⟨(k / p ^ i % p)! * (n / p ^ i % p - k / p ^ i % p)!,
          by rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hle]⟩)
  · have hch : n.choose k = 0 := Nat.choose_eq_zero_of_lt (not_le.mp hkn)
    simp only [hch, dvd_zero, not_true_eq_false, false_iff]
    exact fun h ↦ hkn (padicDigitLE_le hp.two_le h)

/-! ### Pardue's multinomial non-divisibility criteria -/

private lemma div_pow_mod_sum_eq_of_forall_sum_lt {ι : Type*} {p : ℕ} (hp : 0 < p)
    {s : Finset ι} {f : ι → ℕ}
    (h : ∀ r : ℕ, ∑ x ∈ s, (f x / p ^ r % p) < p) :
    ∀ r : ℕ, (∑ x ∈ s, f x) / p ^ r % p = ∑ x ∈ s, (f x / p ^ r % p) := by
  induction s using Finset.cons_induction with
  | empty => intro r; simp
  | cons a s ha ih =>
    simp only [Finset.sum_cons] at h ⊢
    have hs_lt : ∀ r' : ℕ, ∑ x ∈ s, (f x / p ^ r' % p) < p := fun r' ↦ by
      have hr' := h r'
      omega
    have hS_eq := ih hs_lt
    intro r
    rcases eq_or_ne p 1 with rfl | hp1
    · simp [Nat.mod_one]
    · have hp2 : 2 ≤ p := by omega
      have hdisj : ∀ r' : ℕ, f a / p ^ r' % p + (∑ x ∈ s, f x) / p ^ r' % p < p := fun r' ↦ by
        rw [hS_eq r']
        exact h r'
      rw [div_pow_mod_add_of_padicDigitLE hp2 rfl
        ((padicDigitLE_add_iff_disjoint hp2 rfl).mp hdisj) r, hS_eq r]

/-- **Multinomial Carry-Free Non-Divisibility Theorem** (Pardue 1994, Corollary II.3): for a
prime $p$, a finite set $s$, and multiplicities $f : \iota \to \mathbb{N}$,
$p \nmid \binom{\sum_{x \in s} f(x)}{(f(x))_{x \in s}}$ if and only if there are no base-$p$ carries
when summing $(f(x))_{x \in s}$, i.e., $\sum_{x \in s} (f(x) / p^r \bmod p) < p$ for all
$r \in \mathbb{N}$. -/
theorem not_prime_dvd_multinomial_iff {ι : Type*} {p : ℕ} [Fact p.Prime]
    (s : Finset ι) (f : ι → ℕ) :
    ¬ p ∣ Nat.multinomial s f ↔ ∀ r : ℕ, ∑ x ∈ s, (f x / p ^ r % p) < p := by
  have hp : p.Prime := Fact.out
  induction s using Finset.cons_induction with
  | empty =>
    simp [hp.not_dvd_one, hp.pos]
  | cons a s ha ih =>
    have ih' : ¬ p ∣ Nat.multinomial s f ↔ ∀ r : ℕ, ∑ x ∈ s, (f x / p ^ r % p) < p := ih
    rw [Nat.multinomial_cons ha f, hp.prime.dvd_mul, not_or,
      not_prime_dvd_choose_iff_padicDigitLE, ih']
    simp only [Finset.sum_cons]
    constructor
    · rintro ⟨ha_le, hs_lt⟩ r
      have hS_eq := div_pow_mod_sum_eq_of_forall_sum_lt hp.pos hs_lt r
      have hdisj := ((padicDigitLE_add_iff_disjoint hp.two_le rfl).mpr ha_le) r
      omega
    · intro hall
      have hs_lt : ∀ r : ℕ, ∑ x ∈ s, (f x / p ^ r % p) < p := fun r ↦ by
        have hr := hall r
        omega
      refine ⟨(padicDigitLE_add_iff_disjoint hp.two_le rfl).mp fun r ↦ ?_, hs_lt⟩
      rw [div_pow_mod_sum_eq_of_forall_sum_lt hp.pos hs_lt r]
      exact hall r

/-- Equivalent digit-additivity formulation of `Nat.not_prime_dvd_multinomial_iff`:
$p \nmid \binom{\sum_{x \in s} f(x)}{(f(x))_{x \in s}}$ if and only if every base-$p$ digit of the
total sum equals the sum of the corresponding base-$p$ digits of the parts. -/
theorem not_prime_dvd_multinomial_iff_eq_sum {ι : Type*} {p : ℕ} [Fact p.Prime]
    (s : Finset ι) (f : ι → ℕ) :
    ¬ p ∣ Nat.multinomial s f ↔
      ∀ r : ℕ, (∑ x ∈ s, f x) / p ^ r % p = ∑ x ∈ s, (f x / p ^ r % p) := by
  have hp : p.Prime := Fact.out
  rw [not_prime_dvd_multinomial_iff]
  refine ⟨fun h ↦ div_pow_mod_sum_eq_of_forall_sum_lt hp.pos h, fun heq r ↦ ?_⟩
  rw [← heq r]
  exact Nat.mod_lt _ hp.pos

/-- If $p \nmid \binom{\sum_{x \in s} f(x)}{(f(x))_{x \in s}}$, then every part $f(x)$ ($x \in s$)
is base-$p$ digitwise dominated by the total sum $\sum_{y \in s} f(y)$. -/
theorem padicDigitLE_sum_of_not_prime_dvd_multinomial {ι : Type*} {p : ℕ} [Fact p.Prime]
    {s : Finset ι} {f : ι → ℕ} (h : ¬ p ∣ Nat.multinomial s f) {x : ι} (hx : x ∈ s) :
    padicDigitLE p (f x) (∑ y ∈ s, f y) := by
  have heq := (not_prime_dvd_multinomial_iff_eq_sum s f).mp h
  intro r
  rw [heq r]
  exact Finset.single_le_sum (f := fun y ↦ f y / p ^ r % p) (fun _ _ ↦ Nat.zero_le _) hx

/-- For a two-element set $\{a, b\}$ ($a \ne b$), $p \nmid \binom{f(a)+f(b)}{f(a), f(b)}$ holds if
and only if $f(a) \preceq_p f(a) + f(b)$ (equivalently $f(b) \preceq_p f(a) + f(b)$). -/
theorem not_prime_dvd_multinomial_pair_iff {ι : Type*} [DecidableEq ι] {p : ℕ} [Fact p.Prime]
    {a b : ι} (hab : a ≠ b) (f : ι → ℕ) :
    ¬ p ∣ Nat.multinomial {a, b} f ↔ padicDigitLE p (f a) (f a + f b) := by
  rw [Nat.binomial_eq_choose hab]
  exact not_prime_dvd_choose_iff_padicDigitLE

/-- Decomposition of an ordered multinomial coefficient on `Fin m` into a product of sequential
binomial coefficients $\prod_{t=0}^{m-1} \binom{\sum_{s \ge t} k(s)}{k(t)}$. -/
theorem multinomial_fin_eq_prod_choose :
    ∀ {m : ℕ} (k : Fin m → ℕ),
      Nat.multinomial Finset.univ k = ∏ t : Fin m, (∑ s ∈ Finset.Ici t, k s).choose (k t)
  | 0, _ => by simp
  | m + 1, k => by
    have huniv : (Finset.univ : Finset (Fin (m + 1))) =
        (Finset.univ.map (Fin.succEmb m)).cons 0 (by simp) := by
      ext x
      cases x using Fin.cases with
      | zero => simp
      | succ i => simp
    nth_rw 1 [huniv]
    rw [Nat.multinomial_cons (by simp) k, Finset.sum_map, Fin.prod_univ_succ]
    congr 1
    · dsimp only [Fin.succEmb]
      congr 1
      have hici0 : Finset.Ici (0 : Fin (m + 1)) = Finset.univ := by
        ext x
        simp
      rw [hici0, huniv, Finset.sum_cons, Finset.sum_map]
      simp
    · have hmap : Nat.multinomial (Finset.univ.map (Fin.succEmb m)) k =
          Nat.multinomial Finset.univ (fun i : Fin m ↦ k i.succ) := by
        simp [Nat.multinomial, Finset.sum_map, Finset.prod_map]
      rw [hmap, multinomial_fin_eq_prod_choose (fun i : Fin m ↦ k i.succ)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      congr 1
      have hici : Finset.Ici i.succ = (Finset.Ici i).map (Fin.succEmb m) := by
        ext x
        cases x using Fin.cases with
        | zero => simp
        | succ j => simp [Fin.succ_le_succ_iff]
      rw [hici, Finset.sum_map]
      simp

/-- **Pardue's Ordered Multinomial Criterion (Tail-Sum Form)** (Pardue 1994, Corollary II.3):
for a prime $p$ and $k : \mathrm{Fin}\, m \to \mathbb{N}$,
$p \nmid \binom{\sum_t k(t)}{k(0), \dots, k(m-1)}$ if and only if
$k(t) \preceq_p \sum_{s \ge t} k(s)$ for every $t \in \mathrm{Fin}\, m$. -/
theorem not_prime_dvd_multinomial_fin_iff_Ici {p m : ℕ} [Fact p.Prime] (k : Fin m → ℕ) :
    ¬ p ∣ Nat.multinomial Finset.univ k ↔
      ∀ t : Fin m, padicDigitLE p (k t) (∑ s ∈ Finset.Ici t, k s) := by
  have hp : p.Prime := Fact.out
  rw [multinomial_fin_eq_prod_choose k, _root_.Prime.dvd_finsetProd_iff hp.prime]
  push Not
  exact ⟨fun h t ↦ not_prime_dvd_choose_iff_padicDigitLE.mp (h t (Finset.mem_univ t)),
    fun h t _ ↦ not_prime_dvd_choose_iff_padicDigitLE.mpr (h t)⟩

/-- **Pardue's Ordered Multinomial Criterion (Prefix-Sum Form)** (Pardue 1994, Corollary II.3):
for a prime $p$, $k : \mathrm{Fin}\, m \to \mathbb{N}$, and $v = \sum_{t} k(t)$,
$p \nmid \binom{v}{k(0), \dots, k(m-1)}$ if and only if
$k(t) \preceq_p v - \sum_{s < t} k(s)$ for every $t \in \mathrm{Fin}\, m$. -/
theorem not_prime_dvd_multinomial_fin_iff_prefix {p m v : ℕ} [Fact p.Prime]
    (k : Fin m → ℕ) (hv : ∑ t : Fin m, k t = v) :
    ¬ p ∣ Nat.multinomial Finset.univ k ↔
      ∀ t : Fin m, padicDigitLE p (k t) (v - ∑ s ∈ Finset.Iio t, k s) := by
  rw [not_prime_dvd_multinomial_fin_iff_Ici k]
  refine forall_congr' fun t ↦ ?_
  have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin m ↦ s < t) k
  have hiio : Finset.univ.filter (fun s : Fin m ↦ s < t) = Finset.Iio t := by
    ext s
    simp
  have hici : Finset.univ.filter (fun s : Fin m ↦ ¬ s < t) = Finset.Ici t := by
    ext s
    simp [not_lt]
  rw [hiio, hici, hv] at hpart
  have hsub : ∑ s ∈ Finset.Ici t, k s = v - ∑ s ∈ Finset.Iio t, k s :=
    Nat.eq_sub_of_add_eq' hpart
  rw [hsub]

/-! ### Concrete verification examples -/

/-- Concrete base-$3$ digit domination example: $5 = (12)_3 \preceq_3 (112)_3 = 14$, matching
$3 \nmid \binom{14}{5} = 2002$. -/
theorem padicDigitLE_three_five_fourteen : padicDigitLE 3 5 14 := by
  decide

/-- Concrete base-$3$ non-domination example: $7 = (21)_3 \npreceq_3 (112)_3 = 14$, matching
$3 \mid \binom{14}{7} = 3432$. -/
theorem not_padicDigitLE_three_seven_fourteen : ¬ padicDigitLE 3 7 14 := by
  decide

end Nat
