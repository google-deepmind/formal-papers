module

public import Mathlib.NumberTheory.Dioph

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Int

/-!
# Binomial Coefficients, Factorials, and Davis's Bounded Universal Quantifier Theorem

This module builds on Mathlib's `Mathlib.NumberTheory.Dioph` (in particular Matiyasevič's
exponential theorem `Dioph.pow_dioph`) to establish Diophantine definability of binomial
coefficients `Nat.choose`, factorials `Nat.factorial`, finite arithmetic-progression products
$\prod_{j < b} (1 + (j + 1) t)$, and **Davis's Bounded Universal Quantifier Elimination Theorem**:
if $S \subseteq (\mathrm{Option}\,\alpha \to \mathbb{N})$ is Diophantine and
$b : (\alpha \to \mathbb{N}) \to \mathbb{N}$ is a Diophantine function, then both
$\{v \mid \forall y < b(v),\; (y ::ₒ v) \in S\}$ and
$\{v \mid \forall y \le b(v),\; (y ::ₒ v) \in S\}$ are Diophantine.

## Main declarations

- `Nat.choose_eq_div_pow_mod`, `Dioph.choose_dioph`: explicit base-$(2^n + 1)$ extraction of
  binomial coefficients and Diophantine definability of `Nat.choose`.
- `Nat.factorial_eq_pow_div_choose`, `Dioph.factorial_dioph`: Robinson's asymptotic quotient
  formula $n! = \lfloor r^n / \binom{r}{n} \rfloor$ for $r = 2 (n + 1)^{n + 2} + 1$ and
  Diophantine definability of `Nat.factorial`.
- `Nat.prod_one_add_succ_mul_eq`, `Dioph.prod_one_add_succ_mul_dioph`: modular binomial identity
  and Diophantine definability of $\prod_{j < b} (1 + (j + 1) t)$.
- `Dioph.forall_lt`, `Dioph.forall_le`: Davis's bounded universal quantifier elimination theorems
  for strict (`<`) and non-strict (`≤`) Diophantine bounds.
-/

public section

open scoped Dioph
open Finset

/-! ### Binomial coefficients are Diophantine -/

private theorem sum_range_pred_mul_pow (B k : ℕ) (hB : 1 ≤ B) :
    ∑ j ∈ range k, (B - 1) * B ^ j + 1 = B ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, add_right_comm, ih, pow_succ']
    have hmul : (B - 1) * B ^ k + B ^ k = B * B ^ k := by
      have hsub := Nat.sub_add_cancel hB
      calc
        (B - 1) * B ^ k + B ^ k = (B - 1 + 1) * B ^ k := by ring
        _ = B * B ^ k := by rw [hsub]
    omega

/-- Explicit base-$(2^n + 1)$ extraction of binomial coefficients: for every `n k : ℕ`,
`n.choose k = ((2 ^ n + 2) ^ n / (2 ^ n + 1) ^ k) % (2 ^ n + 1)`. -/
theorem Nat.choose_eq_div_pow_mod (n k : ℕ) :
    n.choose k = ((2 ^ n + 2) ^ n / (2 ^ n + 1) ^ k) % (2 ^ n + 1) := by
  set B : ℕ := 2 ^ n + 1
  have hB_pos : 0 < B := Nat.succ_pos _
  have hB_ge : 1 ≤ B := hB_pos
  have hB_sub : B - 1 = 2 ^ n := Nat.add_sub_cancel _ 1
  have hchoose_le : ∀ j, n.choose j ≤ 2 ^ n := fun j ↦ by
    by_cases hj : j ≤ n
    · calc
        n.choose j ≤ ∑ i ∈ range (n + 1), n.choose i :=
          single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hj))
        _ = 2 ^ n := Nat.sum_range_choose n
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hj)]
      exact Nat.zero_le _
  have hchoose_lt : ∀ j, n.choose j < B := fun j ↦
    Nat.lt_succ_of_le (hchoose_le j)
  have hexp : (2 ^ n + 2) ^ n = ∑ j ∈ range (n + 1), n.choose j * B ^ j := by
    have h1 : 2 ^ n + 2 = B + 1 := by omega
    rw [h1, add_pow]
    refine sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  have htail_lt : ∀ m, ∑ j ∈ range m, n.choose j * B ^ j < B ^ m := fun m ↦ by
    have hle : ∑ j ∈ range m, n.choose j * B ^ j ≤ ∑ j ∈ range m, (B - 1) * B ^ j :=
      sum_le_sum fun j _ ↦ Nat.mul_le_mul_right _ (hB_sub.symm ▸ hchoose_le j)
    have hsum := sum_range_pred_mul_pow B m hB_ge
    omega
  rw [hexp]
  by_cases hk : k ≤ n
  · have hsplit :
        ∑ j ∈ range (n + 1), n.choose j * B ^ j =
          ∑ j ∈ range k, n.choose j * B ^ j +
            (n.choose k + (∑ i ∈ range (n - k), n.choose (k + 1 + i) * B ^ i) * B) * B ^ k := by
      have h1 : k ≤ n + 1 := Nat.le_succ_of_le hk
      rw [← sum_range_add_sum_Ico _ h1]
      congr 1
      have h2 : k < n + 1 := Nat.lt_succ_of_le hk
      rw [sum_eq_sum_Ico_succ_bot h2]
      have h3 :
          ∑ j ∈ Ico (k + 1) (n + 1), n.choose j * B ^ j =
            (∑ i ∈ range (n - k), n.choose (k + 1 + i) * B ^ i) * B * B ^ k := by
        rw [sum_Ico_eq_sum_range]
        have hsub : n + 1 - (k + 1) = n - k := by omega
        rw [hsub, sum_mul, sum_mul]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [pow_add, pow_add, pow_one]
        ring
      rw [h3]
      ring
    rw [hsplit]
    have hBk_pos : 0 < B ^ k := pow_pos hB_pos k
    rw [Nat.add_mul_div_right _ _ hBk_pos, Nat.div_eq_of_lt (htail_lt k), zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hchoose_lt k)]
  · have hgt : n + 1 ≤ k := Nat.lt_of_not_ge hk
    have hlt : ∑ j ∈ range (n + 1), n.choose j * B ^ j < B ^ k :=
      (htail_lt (n + 1)).trans_le (Nat.pow_le_pow_right hB_pos hgt)
    rw [Nat.div_eq_of_lt hlt, Nat.zero_mod, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]

/-- Binomial coefficients `Nat.choose` preserve `DiophFn`. -/
theorem Dioph.choose_dioph {α : Type} {f g : (α → ℕ) → ℕ} (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v ↦ (f v).choose (g v) := by
  have hB : DiophFn fun v ↦ 2 ^ f v + 1 :=
    (Dioph.pow_dioph (Dioph.const_dioph 2) df) D+ D.1
  have hB1 : DiophFn fun v ↦ 2 ^ f v + 2 :=
    (Dioph.pow_dioph (Dioph.const_dioph 2) df) D+ D.2
  have hfn : DiophFn fun v ↦ ((2 ^ f v + 2) ^ f v / (2 ^ f v + 1) ^ g v) % (2 ^ f v + 1) :=
    ((Dioph.pow_dioph hB1 df) D/ (Dioph.pow_dioph hB dg)) D% hB
  exact Dioph.ext hfn fun v ↦ by
    change ((2 ^ f (v ∘ some) + 2) ^ f (v ∘ some) /
      (2 ^ f (v ∘ some) + 1) ^ g (v ∘ some)) % (2 ^ f (v ∘ some) + 1) = v none ↔
      (f (v ∘ some)).choose (g (v ∘ some)) = v none
    rw [← Nat.choose_eq_div_pow_mod]

/-! ### Factorials are Diophantine -/

private theorem pow_sub_descFactorial_mul_le (r m : ℕ) (hm : m ≤ r) :
    (r ^ m - r.descFactorial m) * r ≤ m ^ 2 * r ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmr : m ≤ r := Nat.le_of_succ_le hm
    have hdesc_le : r.descFactorial m ≤ r ^ m := Nat.descFactorial_le_pow r m
    have hdesc_succ : r.descFactorial (m + 1) = (r - m) * r.descFactorial m :=
      Nat.descFactorial_succ r m
    have hstep :
        (r ^ (m + 1) - r.descFactorial (m + 1)) =
          (r ^ m - r.descFactorial m) * r + m * r.descFactorial m := by
      have h1 : r.descFactorial (m + 1) + m * r.descFactorial m = r * r.descFactorial m := by
        rw [hdesc_succ, ← add_mul, Nat.sub_add_cancel hmr]
      have h2 : r * r.descFactorial m ≤ r ^ (m + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_left r hdesc_le
      have h3 : (r ^ m - r.descFactorial m) * r = r ^ (m + 1) - r * r.descFactorial m := by
        rw [Nat.sub_mul, pow_succ, mul_comm (r.descFactorial m) r]
      omega
    rw [hstep, add_mul]
    calc
      (r ^ m - r.descFactorial m) * r * r + m * r.descFactorial m * r
          ≤ m ^ 2 * r ^ m * r + m * r ^ m * r :=
        Nat.add_le_add (Nat.mul_le_mul_right r (ih hmr))
          (Nat.mul_le_mul_right r (Nat.mul_le_mul_left m hdesc_le))
      _ = (m ^ 2 + m) * r ^ (m + 1) := by rw [pow_succ]; ring
      _ ≤ (m + 1) ^ 2 * r ^ (m + 1) :=
        Nat.mul_le_mul_right _ (by nlinarith)

private theorem factorial_le_succ_pow (n : ℕ) : n.factorial ≤ (n + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ']
    calc
      (n + 1) * n.factorial ≤ (n + 1) * (n + 1) ^ n := Nat.mul_le_mul_left _ ih
      _ ≤ (n + 1 + 1) * (n + 1 + 1) ^ n :=
        Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_left (Nat.le_succ _) n)

/-- Robinson's quotient formula for the factorial: setting `r = 2 * (n + 1) ^ (n + 2) + 1`,
`n.factorial = r ^ n / r.choose n` for every `n : ℕ`. -/
theorem Nat.factorial_eq_pow_div_choose (n : ℕ) :
    n.factorial =
      (2 * (n + 1) ^ (n + 2) + 1) ^ n / (2 * (n + 1) ^ (n + 2) + 1).choose n := by
  set r : ℕ := 2 * (n + 1) ^ (n + 2) + 1
  have hr_pos : 0 < r := Nat.succ_pos _
  have hfac_bound : 2 * n ^ 2 * n.factorial < r := by
    have h1 : n ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ n) 2
    have h2 : n.factorial ≤ (n + 1) ^ n := factorial_le_succ_pow n
    have h3 : 2 * n ^ 2 * n.factorial ≤ 2 * (n + 1) ^ (n + 2) := by
      calc
        2 * n ^ 2 * n.factorial ≤ 2 * (n + 1) ^ 2 * (n + 1) ^ n :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) h2
        _ = 2 * (n + 1) ^ (n + 2) := by rw [pow_add]; ring
    omega
  have h2n2_lt : 2 * n ^ 2 < r := by
    have hfac_pos : 1 ≤ n.factorial := Nat.factorial_pos n
    calc
      2 * n ^ 2 = 2 * n ^ 2 * 1 := (mul_one _).symm
      _ ≤ 2 * n ^ 2 * n.factorial := Nat.mul_le_mul_left _ hfac_pos
      _ < r := hfac_bound
  have hnr : n ≤ r := by
    have hpow : n + 1 ≤ (n + 1) ^ (n + 2) := by
      calc
        n + 1 = (n + 1) ^ 1 := (pow_one _).symm
        _ ≤ (n + 1) ^ (n + 2) := Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
    omega
  set P : ℕ := r.descFactorial n
  have hP_eq : P = n.factorial * r.choose n := Nat.descFactorial_eq_factorial_mul_choose r n
  have hP_le : P ≤ r ^ n := Nat.descFactorial_le_pow r n
  have hdiff := pow_sub_descFactorial_mul_le r n hnr
  have hpow_lt_2P : r ^ n < 2 * P := by
    have h1 : 2 * (r ^ n - P) * r < r * r ^ n := by
      calc
        2 * (r ^ n - P) * r = 2 * ((r ^ n - P) * r) := by ring
        _ ≤ 2 * (n ^ 2 * r ^ n) := Nat.mul_le_mul_left 2 hdiff
        _ = (2 * n ^ 2) * r ^ n := by ring
        _ < r * r ^ n := Nat.mul_lt_mul_of_pos_right h2n2_lt (pow_pos hr_pos n)
    have h2 : 2 * (r ^ n - P) < r ^ n :=
      Nat.lt_of_mul_lt_mul_right (by rwa [mul_comm r (r ^ n)] at h1)
    omega
  have hstrict : (r ^ n - P) * n.factorial < P := by
    have h1 : (r ^ n - P) * n.factorial * (2 * r) < P * (2 * r) := by
      calc
        (r ^ n - P) * n.factorial * (2 * r)
            = 2 * n.factorial * ((r ^ n - P) * r) := by ring
        _ ≤ 2 * n.factorial * (n ^ 2 * r ^ n) := Nat.mul_le_mul_left _ hdiff
        _ = (2 * n ^ 2 * n.factorial) * r ^ n := by ring
        _ < r * r ^ n := Nat.mul_lt_mul_of_pos_right hfac_bound (pow_pos hr_pos n)
        _ < r * (2 * P) := Nat.mul_lt_mul_of_pos_left hpow_lt_2P hr_pos
        _ = P * (2 * r) := by ring
    exact Nat.lt_of_mul_lt_mul_right h1
  have hchoose_pos : 0 < r.choose n := Nat.choose_pos hnr
  have hdiff_lt_choose : r ^ n - P < r.choose n := by
    have hlt : (r ^ n - P) * n.factorial < r.choose n * n.factorial := by
      simpa [hP_eq, mul_comm] using hstrict
    exact Nat.lt_of_mul_lt_mul_right hlt
  symm
  rw [Nat.div_eq_iff hchoose_pos]
  rw [hP_eq] at hP_le hdiff_lt_choose
  exact ⟨hP_le, by omega⟩

/-- Factorials `Nat.factorial` preserve `DiophFn`. -/
theorem Dioph.factorial_dioph {α : Type} {f : (α → ℕ) → ℕ} (df : DiophFn f) :
    DiophFn fun v ↦ (f v).factorial := by
  have hr : DiophFn fun v ↦ 2 * (f v + 1) ^ (f v + 2) + 1 :=
    (D.2 D* Dioph.pow_dioph (df D+ D.1) (df D+ D.2)) D+ D.1
  have hfn : DiophFn fun v ↦
      (2 * (f v + 1) ^ (f v + 2) + 1) ^ f v /
        (2 * (f v + 1) ^ (f v + 2) + 1).choose (f v) :=
    (Dioph.pow_dioph hr df) D/ (Dioph.choose_dioph hr df)
  exact Dioph.ext hfn fun v ↦ by
    change (2 * (f (v ∘ some) + 1) ^ (f (v ∘ some) + 2) + 1) ^ f (v ∘ some) /
        (2 * (f (v ∘ some) + 1) ^ (f (v ∘ some) + 2) + 1).choose (f (v ∘ some)) = v none ↔
      (f (v ∘ some)).factorial = v none
    rw [← Nat.factorial_eq_pow_div_choose]

/-! ### Finite arithmetic-progression products $\prod_{j < b} (1 + (j + 1) t)$ -/

private theorem prod_range_add_eq_factorial_mul_choose (u b : ℕ) :
    ∏ j ∈ range b, (u + (j + 1)) = b.factorial * (u + b).choose b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [prod_range_succ, ih, ← Nat.descFactorial_eq_factorial_mul_choose,
      ← Nat.descFactorial_eq_factorial_mul_choose]
    have h1 : (u + (b + 1)).descFactorial (b + 1) = (u + b + 1) * (u + b).descFactorial b := by
      have := Nat.succ_descFactorial_succ (u + b) b
      simpa [Nat.add_assoc] using this
    rw [h1]
    ring

private theorem modEq_finset_prod {ι : Type*} {s : Finset ι} {f g : ι → ℕ} {M : ℕ}
    (h : ∀ i ∈ s, f i ≡ g i [MOD M]) :
    ∏ i ∈ s, f i ≡ ∏ i ∈ s, g i [MOD M] := by
  classical
  induction s using Finset.induction with
  | empty => simp [Nat.ModEq.refl]
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun i hi ↦ h i (mem_insert_of_mem hi))

/-- Modular binomial identity for the CRT product $\prod_{j < b} (1 + (j + 1) t)$:
when `0 < t`, setting `u = (1 + b * t) ^ b + 2`,
`∏ j ∈ range b, (1 + (j + 1) * t) = (t ^ b * b.factorial * (u + b).choose b) % (t * u - 1)`. -/
theorem Nat.prod_one_add_succ_mul_eq {b t : ℕ} (ht : 0 < t) :
    ∏ j ∈ range b, (1 + (j + 1) * t) =
      (t ^ b * b.factorial * (((1 + b * t) ^ b + 2) + b).choose b) %
        (t * ((1 + b * t) ^ b + 2) - 1) := by
  set u : ℕ := (1 + b * t) ^ b + 2
  set M : ℕ := t * u - 1
  have htu : 2 ≤ t * u := by
    have hu : 2 ≤ u := by omega
    calc
      2 = 1 * 2 := (one_mul 2).symm
      _ ≤ t * u := Nat.mul_le_mul ht hu
  have hM_add : M + 1 = t * u := Nat.sub_add_cancel (by omega)
  have hprod_le : ∏ j ∈ range b, (1 + (j + 1) * t) ≤ (1 + b * t) ^ b := by
    calc
      ∏ j ∈ range b, (1 + (j + 1) * t) ≤ ∏ _j ∈ range b, (1 + b * t) :=
        prod_le_prod fun j hj ↦ Nat.add_le_add_left
          (Nat.mul_le_mul_right t (Nat.succ_le_of_lt (mem_range.mp hj))) 1
      _ = (1 + b * t) ^ b := by simp
  have hprod_lt_M : ∏ j ∈ range b, (1 + (j + 1) * t) < M := by
    have h1 : u ≤ t * u := Nat.le_mul_of_pos_left u ht
    omega
  have hcong :
      ∏ j ∈ range b, (1 + (j + 1) * t) ≡
        ∏ j ∈ range b, (t * (u + (j + 1))) [MOD M] := by
    refine modEq_finset_prod fun j _ ↦ ?_
    have heq : t * (u + (j + 1)) = (1 + (j + 1) * t) + M := by
      have : t * (u + (j + 1)) = t * u + (j + 1) * t := by ring
      omega
    rw [heq]
    change (1 + (j + 1) * t) % M = ((1 + (j + 1) * t) + M) % M
    rw [Nat.add_mod_right]
  have hrhs_eq :
      ∏ j ∈ range b, (t * (u + (j + 1))) = t ^ b * b.factorial * (u + b).choose b := by
    rw [prod_mul_distrib, prod_const, card_range, prod_range_add_eq_factorial_mul_choose,
      mul_assoc]
  rw [hrhs_eq] at hcong
  have hcong_eq :
      (∏ j ∈ range b, (1 + (j + 1) * t)) % M = (t ^ b * b.factorial * (u + b).choose b) % M :=
    hcong
  rw [← hcong_eq, Nat.mod_eq_of_lt hprod_lt_M]

/-- The finite product `fun v ↦ ∏ j ∈ range (b v), (1 + (j + 1) * t v)` is a Diophantine
function whenever `b` and `t` are Diophantine functions. -/
theorem Dioph.prod_one_add_succ_mul_dioph {α : Type} {b t : (α → ℕ) → ℕ}
    (db : DiophFn b) (dt : DiophFn t) :
    DiophFn fun v ↦ ∏ j ∈ range (b v), (1 + (j + 1) * t v) := by
  have hu : DiophFn fun v ↦ (1 + b v * t v) ^ b v + 2 :=
    (Dioph.pow_dioph (D.1 D+ (db D* dt)) db) D+ D.2
  have hval : DiophFn fun v ↦
      (t v ^ b v * (b v).factorial * (((1 + b v * t v) ^ b v + 2) + b v).choose (b v)) %
        (t v * ((1 + b v * t v) ^ b v + 2) - 1) :=
    (((Dioph.pow_dioph dt db) D* (Dioph.factorial_dioph db)) D*
      (Dioph.choose_dioph (hu D+ db) db)) D% ((dt D* hu) D- D.1)
  have hset : Dioph {v : Option α → ℕ |
      (t (v ∘ some) = 0 ∧ v none = 1) ∨
        (0 < t (v ∘ some) ∧
          (t (v ∘ some) ^ b (v ∘ some) * (b (v ∘ some)).factorial *
            (((1 + b (v ∘ some) * t (v ∘ some)) ^ b (v ∘ some) + 2) + b (v ∘ some)).choose
              (b (v ∘ some))) %
            (t (v ∘ some) * ((1 + b (v ∘ some) * t (v ∘ some)) ^ b (v ∘ some) + 2) - 1) =
          v none)} :=
    ((Dioph.reindex_diophFn some dt D= D.0) D∧ (Dioph.proj_dioph none D= D.1)) D∨
      ((D.0 D< Dioph.reindex_diophFn some dt) D∧ hval)
  refine Dioph.ext hset fun v ↦ ?_
  change ((t (v ∘ some) = 0 ∧ v none = 1) ∨
      (0 < t (v ∘ some) ∧
        (t (v ∘ some) ^ b (v ∘ some) * (b (v ∘ some)).factorial *
          (((1 + b (v ∘ some) * t (v ∘ some)) ^ b (v ∘ some) + 2) + b (v ∘ some)).choose
            (b (v ∘ some))) %
          (t (v ∘ some) * ((1 + b (v ∘ some) * t (v ∘ some)) ^ b (v ∘ some) + 2) - 1) =
        v none)) ↔
    (∏ j ∈ range (b (v ∘ some)), (1 + (j + 1) * t (v ∘ some))) = v none
  rcases Nat.eq_zero_or_pos (t (v ∘ some)) with ht0 | htpos
  · simp [ht0, eq_comm]
  · simp only [Nat.ne_of_gt htpos, false_and, htpos, true_and, false_or]
    rw [← Nat.prod_one_add_succ_mul_eq htpos]

/-! ### Davis's Bounded Universal Quantifier Elimination Theorem -/

private theorem exists_finset_mvPolynomial_of_poly_option {α β : Type}
    (p : Poly (Option α ⊕ β)) :
    ∃ (A : Finset α) (B : Finset β) (P : MvPolynomial (A ⊕ Option B) ℤ),
      ∀ (v : α → ℕ) (y : ℕ) (t : β → ℕ),
        p (Sum.elim (Option.elim' y v) t) =
          MvPolynomial.eval
            (Sum.elim (fun a : A ↦ (v a.val : ℤ))
              (Option.elim' (y : ℤ) (fun b : B ↦ (t b.val : ℤ)))) P := by
  classical
  have hBin {A₁ A₂ : Finset α} {B₁ B₂ : Finset β} {f g : Poly (Option α ⊕ β)}
      {P₁ : MvPolynomial (A₁ ⊕ Option B₁) ℤ} {P₂ : MvPolynomial (A₂ ⊕ Option B₂) ℤ}
      {op : ℤ → ℤ → ℤ}
      {opP : MvPolynomial (↥(A₁ ∪ A₂) ⊕ Option ↥(B₁ ∪ B₂)) ℤ →
        MvPolynomial (↥(A₁ ∪ A₂) ⊕ Option ↥(B₁ ∪ B₂)) ℤ →
        MvPolynomial (↥(A₁ ∪ A₂) ⊕ Option ↥(B₁ ∪ B₂)) ℤ}
      (hop : ∀ x Q₁ Q₂, MvPolynomial.eval x (opP Q₁ Q₂) =
        op (MvPolynomial.eval x Q₁) (MvPolynomial.eval x Q₂))
      (hP₁ : ∀ v y t, f (Sum.elim (Option.elim' y v) t) =
        MvPolynomial.eval (Sum.elim (fun a : A₁ ↦ (v a.val : ℤ))
          (Option.elim' (y : ℤ) (fun b : B₁ ↦ (t b.val : ℤ)))) P₁)
      (hP₂ : ∀ v y t, g (Sum.elim (Option.elim' y v) t) =
        MvPolynomial.eval (Sum.elim (fun a : A₂ ↦ (v a.val : ℤ))
          (Option.elim' (y : ℤ) (fun b : B₂ ↦ (t b.val : ℤ)))) P₂) :
      ∃ (A : Finset α) (B : Finset β) (P : MvPolynomial (A ⊕ Option B) ℤ), ∀ v y t,
        op (f (Sum.elim (Option.elim' y v) t)) (g (Sum.elim (Option.elim' y v) t)) =
          MvPolynomial.eval (Sum.elim (fun a : A ↦ (v a.val : ℤ))
            (Option.elim' (y : ℤ) (fun b : B ↦ (t b.val : ℤ)))) P := by
    let ι₁ : A₁ ⊕ Option B₁ → ↥(A₁ ∪ A₂) ⊕ Option ↥(B₁ ∪ B₂) :=
      Sum.map (fun a ↦ ⟨a.val, mem_union_left A₂ a.property⟩)
        (Option.map fun b ↦ ⟨b.val, mem_union_left B₂ b.property⟩)
    let ι₂ : A₂ ⊕ Option B₂ → ↥(A₁ ∪ A₂) ⊕ Option ↥(B₁ ∪ B₂) :=
      Sum.map (fun a ↦ ⟨a.val, mem_union_right A₁ a.property⟩)
        (Option.map fun b ↦ ⟨b.val, mem_union_right B₁ b.property⟩)
    refine ⟨A₁ ∪ A₂, B₁ ∪ B₂, opP (MvPolynomial.rename ι₁ P₁) (MvPolynomial.rename ι₂ P₂),
      fun v y t ↦ ?_⟩
    have he₁ : (Sum.elim (fun a : ↥(A₁ ∪ A₂) ↦ (v a.val : ℤ))
          (Option.elim' (y : ℤ) (fun b : ↥(B₁ ∪ B₂) ↦ (t b.val : ℤ))) ∘ ι₁) =
        Sum.elim (fun a : A₁ ↦ (v a.val : ℤ))
          (Option.elim' (y : ℤ) (fun b : B₁ ↦ (t b.val : ℤ))) := by
      ext s; rcases s with a | (_ | b) <;> rfl
    have he₂ : (Sum.elim (fun a : ↥(A₁ ∪ A₂) ↦ (v a.val : ℤ))
          (Option.elim' (y : ℤ) (fun b : ↥(B₁ ∪ B₂) ↦ (t b.val : ℤ))) ∘ ι₂) =
        Sum.elim (fun a : A₂ ↦ (v a.val : ℤ))
          (Option.elim' (y : ℤ) (fun b : B₂ ↦ (t b.val : ℤ))) := by
      ext s; rcases s with a | (_ | b) <;> rfl
    rw [hop, MvPolynomial.eval_rename, MvPolynomial.eval_rename, he₁, he₂, hP₁, hP₂]
  refine Poly.induction
    (C := fun f : Poly (Option α ⊕ β) ↦
      ∃ (A : Finset α) (B : Finset β) (P : MvPolynomial (A ⊕ Option B) ℤ),
        ∀ v y t, f (Sum.elim (Option.elim' y v) t) =
          MvPolynomial.eval (Sum.elim (fun a : A ↦ (v a.val : ℤ))
            (Option.elim' (y : ℤ) (fun b : B ↦ (t b.val : ℤ)))) P)
    (fun s ↦ match s with
      | Sum.inl none => ⟨∅, ∅, MvPolynomial.X (Sum.inr none), fun _ _ _ ↦ by simp⟩
      | Sum.inl (some a) =>
        ⟨{a}, ∅, MvPolynomial.X (Sum.inl ⟨a, mem_singleton_self a⟩), fun _ _ _ ↦ by simp⟩
      | Sum.inr b =>
        ⟨∅, {b}, MvPolynomial.X (Sum.inr (some ⟨b, mem_singleton_self b⟩)), fun _ _ _ ↦ by simp⟩)
    (fun c ↦ ⟨∅, ∅, MvPolynomial.C c, fun _ _ _ ↦ by simp⟩)
    (fun _ _ ⟨_, _, _, h₁⟩ ⟨_, _, _, h₂⟩ ↦ hBin (fun _ _ _ ↦ map_sub _ _ _) h₁ h₂)
    (fun _ _ ⟨_, _, _, h₁⟩ ⟨_, _, _, h₂⟩ ↦ hBin (fun _ _ _ ↦ map_mul _ _ _) h₁ h₂) p

private theorem exists_fin_mvPolynomial_of_dioph_option {α : Type} {S : Set (Option α → ℕ)}
    (hS : Dioph S) :
    ∃ (k m : ℕ) (g : Fin k → α) (P : MvPolynomial (Fin k ⊕ Option (Fin m)) ℤ),
      ∀ (v : α → ℕ) (y : ℕ),
        Option.elim' y v ∈ S ↔
          ∃ w : Fin m → ℕ,
            MvPolynomial.eval
              (Sum.elim (fun i ↦ (v (g i) : ℤ))
                (Option.elim' (y : ℤ) (fun j ↦ (w j : ℤ)))) P = 0 := by
  classical
  obtain ⟨β, p, hp⟩ := hS
  obtain ⟨A, B, P₀, hP₀⟩ := exists_finset_mvPolynomial_of_poly_option p
  let eA : Fin A.card ≃ A := A.equivFin.symm
  let eB : Fin B.card ≃ B := B.equivFin.symm
  let P : MvPolynomial (Fin A.card ⊕ Option (Fin B.card)) ℤ :=
    MvPolynomial.rename (Sum.map eA.symm (Option.map eB.symm)) P₀
  refine ⟨A.card, B.card, fun i ↦ (eA i).val, P, fun v y ↦ (hp (Option.elim' y v)).trans ?_⟩
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨fun j ↦ t (eB j).val, ?_⟩
    rw [MvPolynomial.eval_rename]
    have hEq :
        (Sum.elim (fun i ↦ (v (eA i).val : ℤ))
            (Option.elim' (y : ℤ) (fun j ↦ (t (eB j).val : ℤ))) ∘
          Sum.map eA.symm (Option.map eB.symm)) =
        Sum.elim (fun a : A ↦ (v a.val : ℤ))
          (Option.elim' (y : ℤ) (fun b : B ↦ (t b.val : ℤ))) := by
      ext s; rcases s with a | (_ | b) <;> simp
    rw [hEq, ← hP₀ v y t]
    exact ht
  · rintro ⟨w, hw⟩
    let t : β → ℕ := fun b ↦ if hb : b ∈ B then w (eB.symm ⟨b, hb⟩) else 0
    refine ⟨t, ?_⟩
    rw [hP₀ v y t]
    rw [MvPolynomial.eval_rename] at hw
    have hEq :
        Sum.elim (fun a : A ↦ (v a.val : ℤ))
          (Option.elim' (y : ℤ) (fun b : B ↦ (t b.val : ℤ))) =
        (Sum.elim (fun i ↦ (v (eA i).val : ℤ))
            (Option.elim' (y : ℤ) (fun j ↦ (w j : ℤ))) ∘
          Sum.map eA.symm (Option.map eB.symm)) := by
      ext s; rcases s with a | (_ | ⟨b, hb⟩)
      · simp
      · rfl
      · simp [t]
    rwa [hEq]

private theorem natAbs_sum_le_sum_natAbs {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem natAbs_prod_eq {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, Int.natAbs_mul, ih]

private def polyBoundCoeffSum {σ : Type*} (P : MvPolynomial σ ℤ) : ℕ :=
  ∑ μ ∈ P.support, (P.coeff μ).natAbs

private def polyBound {k m : ℕ} (P : MvPolynomial (Fin k ⊕ Option (Fin m)) ℤ)
    (x : Fin k → ℕ) (b c : ℕ) : ℕ :=
  (polyBoundCoeffSum P + 1) * (1 + b + c + ∑ i : Fin k, x i) ^ P.totalDegree + b + c + 1

private theorem natAbs_eval_lt_polyBound {k m : ℕ}
    (P : MvPolynomial (Fin k ⊕ Option (Fin m)) ℤ)
    (x : Fin k → ℕ) {b c y : ℕ} (hy : y ≤ b) {w : Fin m → ℕ} (hw : ∀ j, w j ≤ c) :
    (MvPolynomial.eval
      (Sum.elim (fun i ↦ (x i : ℤ)) (Option.elim' (y : ℤ) (fun j ↦ (w j : ℤ)))) P).natAbs <
      polyBound P x b c := by
  set S : ℕ := 1 + b + c + ∑ i : Fin k, x i
  have hS_pos : 1 ≤ S := by omega
  let u : Fin k ⊕ Option (Fin m) → ℤ :=
    Sum.elim (fun i ↦ (x i : ℤ)) (Option.elim' (y : ℤ) (fun j ↦ (w j : ℤ)))
  have hu_le : ∀ s, (u s).natAbs ≤ S := fun s ↦ by
    rcases s with i | (_ | j)
    · have hi : x i ≤ ∑ r : Fin k, x r :=
        single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
      simp only [u, Sum.elim_inl, Int.natAbs_natCast]
      omega
    · simp only [u, Sum.elim_inr, Option.elim'_none, Int.natAbs_natCast]
      omega
    · have hj := hw j
      simp only [u, Sum.elim_inr, Option.elim'_some, Int.natAbs_natCast]
      omega
  have heval_le :
      (MvPolynomial.eval u P).natAbs ≤ polyBoundCoeffSum P * S ^ P.totalDegree := by
    rw [MvPolynomial.eval_eq]
    calc
      (∑ μ ∈ P.support, P.coeff μ * ∏ s ∈ μ.support, u s ^ μ s).natAbs
          ≤ ∑ μ ∈ P.support, (P.coeff μ * ∏ s ∈ μ.support, u s ^ μ s).natAbs :=
        natAbs_sum_le_sum_natAbs _ _
      _ = ∑ μ ∈ P.support, (P.coeff μ).natAbs * ∏ s ∈ μ.support, (u s).natAbs ^ μ s := by
        refine sum_congr rfl fun μ _ ↦ ?_
        rw [Int.natAbs_mul, natAbs_prod_eq]
        congr 1
        refine prod_congr rfl fun s _ ↦ Int.natAbs_pow _ _
      _ ≤ ∑ μ ∈ P.support, (P.coeff μ).natAbs * S ^ P.totalDegree := by
        refine sum_le_sum fun μ hμ ↦ Nat.mul_le_mul_left _ ?_
        calc
          ∏ s ∈ μ.support, (u s).natAbs ^ μ s
              ≤ ∏ s ∈ μ.support, S ^ μ s :=
            prod_le_prod fun s _ ↦ Nat.pow_le_pow_left (hu_le s) (μ s)
          _ = S ^ (∑ s ∈ μ.support, μ s) := prod_pow_eq_pow_sum _ _ _
          _ ≤ S ^ P.totalDegree :=
            Nat.pow_le_pow_right hS_pos (MvPolynomial.le_totalDegree hμ)
      _ = polyBoundCoeffSum P * S ^ P.totalDegree := by
        rw [← sum_mul, polyBoundCoeffSum]
  have hpow_pos : 1 ≤ S ^ P.totalDegree := Nat.one_le_pow _ _ hS_pos
  have hgoal : (MvPolynomial.eval u P).natAbs <
      (polyBoundCoeffSum P + 1) * S ^ P.totalDegree + b + c + 1 := by
    nlinarith
  exact hgoal

private theorem descFactorial_eq_prod_range_sub (a k : ℕ) :
    a.descFactorial k = ∏ w ∈ range k, (a - w) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, prod_range_succ, ih, mul_comm]

private theorem prod_range_sub_eq_factorial_mul_choose (a c : ℕ) :
    ∏ w ∈ range (c + 1), ((a : ℤ) - (w : ℤ)) =
      (((c + 1).factorial * a.choose (c + 1) : ℕ) : ℤ) := by
  by_cases ha : a ≤ c
  · have hmem : a ∈ range (c + 1) := mem_range.mpr (Nat.lt_succ_of_le ha)
    rw [prod_eq_zero hmem (sub_self (a : ℤ)),
      Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le ha), mul_zero, Nat.cast_zero]
  · have hca : c + 1 ≤ a := Nat.lt_of_not_ge ha
    have heq :
        ∏ w ∈ range (c + 1), ((a : ℤ) - (w : ℤ)) =
          ((∏ w ∈ range (c + 1), (a - w) : ℕ) : ℤ) := by
      rw [Nat.cast_prod]
      refine prod_congr rfl fun w hw ↦ ?_
      have hwa : w ≤ a := (Nat.le_of_lt (mem_range.mp hw)).trans hca
      exact (Int.ofNat_sub hwa).symm
    rw [heq, ← descFactorial_eq_prod_range_sub, Nat.descFactorial_eq_factorial_mul_choose]

private theorem eval_intModEq {σ : Type*} (P : MvPolynomial σ ℤ)
    {u₁ u₂ : σ → ℤ} {d : ℤ} (h : ∀ s, u₁ s ≡ u₂ s [ZMOD d]) :
    MvPolynomial.eval u₁ P ≡ MvPolynomial.eval u₂ P [ZMOD d] := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [Int.ModEq.refl]
  | add p q ihp ihq =>
    simp only [map_add]
    exact ihp.add ihq
  | mul_X p s ih =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact ih.mul (h s)

private theorem nat_prod_dvd_of_coprime {ι : Type*} {s : Finset ι} {f : ι → ℕ} {n : ℕ}
    (hcop : Set.Pairwise (s : Set ι) fun i j ↦ Nat.Coprime (f i) (f j))
    (hdvd : ∀ i ∈ s, f i ∣ n) :
    (∏ i ∈ s, f i) ∣ n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    have ha_cop : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun i hi ↦
        hcop (mem_insert_self a s) (mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    refine ha_cop.mul_dvd_of_dvd_of_dvd (hdvd a (mem_insert_self a s)) ?_
    exact ih (hcop.mono (subset_insert a s)) fun i hi ↦ hdvd i (mem_insert_of_mem hi)

private theorem prime_dvd_finset_prod {ι : Type*} {s : Finset ι} {f : ι → ℤ} {p : ℤ}
    (hp : Prime p) (h : p ∣ ∏ i ∈ s, f i) :
    ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [prod_empty] at h
    exact (hp.not_isUnit (isUnit_of_dvd_one h)).elim
  | insert a s ha ih =>
    rw [prod_insert ha] at h
    rcases hp.dvd_or_dvd h with ha_dvd | hs_dvd
    · exact ⟨a, mem_insert_self a s, ha_dvd⟩
    · obtain ⟨i, hi, hid⟩ := ih hs_dvd
      exact ⟨i, mem_insert_of_mem hi, hid⟩

private theorem coprime_one_add_succ_mul_factorial {Q y₁ y₂ : ℕ}
    (hy₁ : y₁ < Q) (hy₂ : y₂ < Q) (hne : y₁ ≠ y₂) :
    Nat.Coprime (1 + (y₁ + 1) * Q.factorial) (1 + (y₂ + 1) * Q.factorial) := by
  suffices h : ∀ a b, a < b → b < Q →
      Nat.Coprime (1 + (a + 1) * Q.factorial) (1 + (b + 1) * Q.factorial) by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h y₁ y₂ hlt hy₂
    · exact (h y₂ y₁ hgt hy₁).symm
  intro a b hab hbQ
  by_contra hnc
  have hne1 : Nat.gcd (1 + (a + 1) * Q.factorial) (1 + (b + 1) * Q.factorial) ≠ 1 := hnc
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
  have hp1 : p ∣ 1 + (a + 1) * Q.factorial := hpdvd.trans (Nat.gcd_dvd_left _ _)
  have hp2 : p ∣ 1 + (b + 1) * Q.factorial := hpdvd.trans (Nat.gcd_dvd_right _ _)
  have hsub :
      (1 + (b + 1) * Q.factorial) - (1 + (a + 1) * Q.factorial) = (b - a) * Q.factorial := by
    have hle : (a + 1) * Q.factorial ≤ (b + 1) * Q.factorial :=
      Nat.mul_le_mul_right _ (by omega)
    have h1 : (b + 1) * Q.factorial - (a + 1) * Q.factorial = (b - a) * Q.factorial := by
      rw [← Nat.sub_mul]
      congr 1
      omega
    omega
  have hp_diff : p ∣ (b - a) * Q.factorial := hsub ▸ Nat.dvd_sub hp2 hp1
  have hp_fac : p ∣ Q.factorial := by
    rcases hp.dvd_mul.mp hp_diff with hba | hfac
    · exact hba.trans (Nat.dvd_factorial (by omega) (by omega))
    · exact hfac
  have hp_mul : p ∣ (a + 1) * Q.factorial := dvd_mul_of_dvd_right hp_fac (a + 1)
  have hp_one : p ∣ 1 := (Nat.dvd_add_left hp_mul).mp hp1
  exact hp.not_dvd_one hp_one

private lemma forall_lt_mvPolynomial_mp {k m : ℕ}
    (P : MvPolynomial (Fin k ⊕ Option (Fin m)) ℤ) (x : Fin k → ℕ) (b : ℕ)
    (hall : ∀ y < b, ∃ w : Fin m → ℕ,
      MvPolynomial.eval
        (Sum.elim (fun i ↦ (x i : ℤ)) (Option.elim' (y : ℤ) (fun j ↦ (w j : ℤ)))) P = 0) :
    ∃ (c aY : ℕ) (a : Fin m → ℕ),
      let Q := polyBound P x b c
      let t := Q.factorial
      let D := ∏ y ∈ range b, (1 + (y + 1) * t)
      D ∣ (t * aY + t + 1) ∧
      (∀ j : Fin m, D ∣ (c + 1).factorial * (a j).choose (c + 1)) ∧
      D ∣ (MvPolynomial.eval
        (Sum.elim (fun i ↦ (x i : ℤ)) (Option.elim' (aY : ℤ) (fun j ↦ (a j : ℤ)))) P).natAbs := by
  classical
  choose w hw using hall
  let c : ℕ :=
    ((range b).attach.biUnion fun y ↦ (univ : Finset (Fin m)).image fun j ↦
      w y.val (mem_range.mp y.property) j).sup id
  have hw_le : ∀ (y : ℕ) (hy : y < b) (j : Fin m), w y hy j ≤ c := fun y hy j ↦
    le_sup (f := id) <| mem_biUnion.mpr
      ⟨⟨y, mem_range.mpr hy⟩, mem_attach _ _, mem_image.mpr ⟨j, mem_univ j, rfl⟩⟩
  set Q : ℕ := polyBound P x b c
  set t : ℕ := Q.factorial
  set D : ℕ := ∏ y ∈ range b, (1 + (y + 1) * t)
  have hbQ : b < Q := by unfold Q polyBound; omega
  have hcop_pair : Set.Pairwise (range b : Set ℕ) fun y₁ y₂ ↦
      Nat.Coprime (1 + (y₁ + 1) * t) (1 + (y₂ + 1) * t) := by
    intro y₁ hy₁ y₂ hy₂ hne
    exact coprime_one_add_succ_mul_factorial
      ((mem_range.mp hy₁).trans hbQ) ((mem_range.mp hy₂).trans hbQ) hne
  have hcop_list :
      (List.range b).Pairwise (Function.onFun Nat.Coprime fun y ↦ 1 + (y + 1) * t) :=
    List.nodup_range.pairwise_of_forall_ne fun y₁ hy₁ y₂ hy₂ hne ↦
      coprime_one_add_succ_mul_factorial
        ((List.mem_range.mp hy₁).trans hbQ) ((List.mem_range.mp hy₂).trans hbQ) hne
  let aY_sub := Nat.chineseRemainderOfList (fun y ↦ y) (fun y ↦ 1 + (y + 1) * t)
    (List.range b) hcop_list
  let aY : ℕ := aY_sub.val
  have haY_mod : ∀ y < b, aY ≡ y [MOD 1 + (y + 1) * t] := fun y hy ↦
    aY_sub.property y (List.mem_range.mpr hy)
  let wExt : Fin m → ℕ → ℕ := fun j y ↦ if hy : y < b then w y hy j else 0
  let aSub : (j : Fin m) → { k // ∀ y ∈ List.range b, k ≡ wExt j y [MOD 1 + (y + 1) * t] } :=
    fun j ↦ Nat.chineseRemainderOfList (wExt j) (fun y ↦ 1 + (y + 1) * t)
      (List.range b) hcop_list
  let a : Fin m → ℕ := fun j ↦ (aSub j).val
  have ha_mod : ∀ (j : Fin m) {y : ℕ} (hy : y < b),
      a j ≡ w y hy j [MOD 1 + (y + 1) * t] := fun j y hy ↦ by
    have h := (aSub j).property y (List.mem_range.mpr hy)
    simpa [wExt, hy] using h
  refine ⟨c, aY, a, ?_, ?_, ?_⟩
  · refine nat_prod_dvd_of_coprime hcop_pair fun y hy ↦ ?_
    have hyb : y < b := mem_range.mp hy
    have h1 : t * aY + t + 1 ≡ t * y + t + 1 [MOD 1 + (y + 1) * t] :=
      (((haY_mod y hyb).mul_left t).add_right t).add_right 1
    have h2 : t * y + t + 1 = 1 + (y + 1) * t := by ring
    rw [h2] at h1
    have hmod_eq :
        (t * aY + t + 1) % (1 + (y + 1) * t) = (1 + (y + 1) * t) % (1 + (y + 1) * t) := h1
    exact Nat.dvd_of_mod_eq_zero (by rw [hmod_eq, Nat.mod_self])
  · intro j
    refine nat_prod_dvd_of_coprime hcop_pair fun y hy ↦ ?_
    have hyb : y < b := mem_range.mp hy
    set dy : ℕ := 1 + (y + 1) * t
    have hmodZ : (a j : ℤ) ≡ (w y hyb j : ℤ) [ZMOD (dy : ℤ)] :=
      Int.natCast_modEq_iff.mpr (ha_mod j hyb)
    have hdvdZ : (dy : ℤ) ∣ ((a j : ℤ) - (w y hyb j : ℤ)) :=
      Int.modEq_iff_dvd.mp hmodZ.symm
    have hmem : w y hyb j ∈ range (c + 1) :=
      mem_range.mpr (Nat.lt_succ_of_le (hw_le y hyb j))
    have hdvdProd : (dy : ℤ) ∣ ∏ r ∈ range (c + 1), ((a j : ℤ) - (r : ℤ)) :=
      hdvdZ.trans (dvd_prod_of_mem _ hmem)
    rw [prod_range_sub_eq_factorial_mul_choose] at hdvdProd
    exact Int.ofNat_dvd.mp hdvdProd
  · refine nat_prod_dvd_of_coprime hcop_pair fun y hy ↦ ?_
    have hyb : y < b := mem_range.mp hy
    set dy : ℕ := 1 + (y + 1) * t
    have hcong := eval_intModEq P (d := (dy : ℤ))
      (u₁ := Sum.elim (fun i ↦ (x i : ℤ)) (Option.elim' (aY : ℤ) (fun j ↦ (a j : ℤ))))
      (u₂ := Sum.elim (fun i ↦ (x i : ℤ)) (Option.elim' (y : ℤ) (fun j ↦ (w y hyb j : ℤ))))
      (fun s ↦ by
        rcases s with i | (_ | j)
        · exact Int.ModEq.refl _
        · exact Int.natCast_modEq_iff.mpr (haY_mod y hyb)
        · exact Int.natCast_modEq_iff.mpr (ha_mod j hyb))
    rw [hw y hyb] at hcong
    have hdvdZ : (dy : ℤ) ∣
        MvPolynomial.eval
          (Sum.elim (fun i ↦ (x i : ℤ)) (Option.elim' (aY : ℤ) (fun j ↦ (a j : ℤ)))) P := by
      simpa using Int.modEq_zero_iff_dvd.mp hcong
    exact Int.natCast_dvd.mp hdvdZ

private lemma forall_lt_mvPolynomial_mpr {k m : ℕ}
    (P : MvPolynomial (Fin k ⊕ Option (Fin m)) ℤ) (x : Fin k → ℕ) (b : ℕ)
    (h : ∃ (c aY : ℕ) (a : Fin m → ℕ),
      let Q := polyBound P x b c
      let t := Q.factorial
      let D := ∏ y ∈ range b, (1 + (y + 1) * t)
      D ∣ (t * aY + t + 1) ∧
      (∀ j : Fin m, D ∣ (c + 1).factorial * (a j).choose (c + 1)) ∧
      D ∣ (MvPolynomial.eval
        (Sum.elim (fun i ↦ (x i : ℤ)) (Option.elim' (aY : ℤ) (fun j ↦ (a j : ℤ)))) P).natAbs) :
    ∀ y < b, ∃ w : Fin m → ℕ,
      MvPolynomial.eval
        (Sum.elim (fun i ↦ (x i : ℤ)) (Option.elim' (y : ℤ) (fun j ↦ (w j : ℤ)))) P = 0 := by
  rcases h with ⟨c, aY, a, haY_dvd, ha_dvd, hP_dvd⟩
  intro y hyb
  set Q : ℕ := polyBound P x b c
  set t : ℕ := Q.factorial
  set D : ℕ := ∏ r ∈ range b, (1 + (r + 1) * t)
  set dy : ℕ := 1 + (y + 1) * t
  have ht_pos : 1 ≤ t := Nat.factorial_pos Q
  have hdy_ge2 : 2 ≤ dy := by
    have : 1 ≤ (y + 1) * t := Nat.mul_pos (Nat.succ_pos y) ht_pos
    omega
  obtain ⟨p, hp, hp_dy⟩ := Nat.exists_prime_and_dvd (by omega : dy ≠ 1)
  have hdy_dvd_D : dy ∣ D := dvd_prod_of_mem _ (mem_range.mpr hyb)
  have hp_D : p ∣ D := hp_dy.trans hdy_dvd_D
  have hp_not_dvd_t : ¬ p ∣ t := fun hpt ↦
    hp.not_dvd_one ((Nat.dvd_add_left (dvd_mul_of_dvd_right hpt (y + 1))).mp hp_dy)
  have hQ_lt_p : Q < p := by
    by_contra hle
    exact hp_not_dvd_t (Nat.dvd_factorial hp.pos (Nat.le_of_not_lt hle))
  have hp_aY_mod : (aY : ℤ) ≡ (y : ℤ) [ZMOD (p : ℤ)] := by
    have h1 : (p : ℤ) ∣ ((t * aY + t + 1 : ℕ) : ℤ) :=
      Int.ofNat_dvd.mpr (hp_D.trans haY_dvd)
    have h2 : (p : ℤ) ∣ ((1 + (y + 1) * t : ℕ) : ℤ) :=
      Int.ofNat_dvd.mpr hp_dy
    have hsub : (p : ℤ) ∣ (t : ℤ) * ((aY : ℤ) - (y : ℤ)) := by
      have heq :
          ((t * aY + t + 1 : ℕ) : ℤ) - ((1 + (y + 1) * t : ℕ) : ℤ) =
            (t : ℤ) * ((aY : ℤ) - (y : ℤ)) := by push_cast; ring
      exact heq ▸ dvd_sub h1 h2
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hp_int.dvd_or_dvd hsub with hpt | hdiff
    · exact (hp_not_dvd_t (Int.ofNat_dvd.mp hpt)).elim
    · exact (Int.modEq_iff_dvd.mpr hdiff).symm
  have hex_w : ∀ j : Fin m, ∃ wj ≤ c, (a j : ℤ) ≡ (wj : ℤ) [ZMOD (p : ℤ)] := by
    intro j
    have hdvd_nat : p ∣ (c + 1).factorial * (a j).choose (c + 1) :=
      hp_D.trans (ha_dvd j)
    have hdvd_prod : (p : ℤ) ∣ ∏ r ∈ range (c + 1), ((a j : ℤ) - (r : ℤ)) := by
      rw [prod_range_sub_eq_factorial_mul_choose]
      exact Int.ofNat_dvd.mpr hdvd_nat
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    obtain ⟨wj, hwj_mem, hp_wj⟩ := prime_dvd_finset_prod hp_int hdvd_prod
    exact ⟨wj, Nat.le_of_lt_succ (mem_range.mp hwj_mem), (Int.modEq_iff_dvd.mpr hp_wj).symm⟩
  choose w hw_le hw_mod using hex_w
  refine ⟨w, ?_⟩
  have hP_cong := eval_intModEq P (d := (p : ℤ))
    (u₁ := Sum.elim (fun i ↦ (x i : ℤ)) (Option.elim' (aY : ℤ) (fun j ↦ (a j : ℤ))))
    (u₂ := Sum.elim (fun i ↦ (x i : ℤ)) (Option.elim' (y : ℤ) (fun j ↦ (w j : ℤ))))
    (fun s ↦ by
      rcases s with i | (_ | j)
      · exact Int.ModEq.refl _
      · exact hp_aY_mod
      · exact hw_mod j)
  have hp_eval_a : (p : ℤ) ∣
      MvPolynomial.eval
        (Sum.elim (fun i ↦ (x i : ℤ)) (Option.elim' (aY : ℤ) (fun j ↦ (a j : ℤ)))) P :=
    Int.natCast_dvd.mpr (hp_D.trans hP_dvd)
  have hp_eval_w : (p : ℤ) ∣
      MvPolynomial.eval
        (Sum.elim (fun i ↦ (x i : ℤ)) (Option.elim' (y : ℤ) (fun j ↦ (w j : ℤ)))) P :=
    Int.modEq_zero_iff_dvd.mp (hP_cong.symm.trans (Int.modEq_zero_iff_dvd.mpr hp_eval_a))
  have hp_abs : p ∣
      (MvPolynomial.eval
        (Sum.elim (fun i ↦ (x i : ℤ)) (Option.elim' (y : ℤ) (fun j ↦ (w j : ℤ)))) P).natAbs :=
    Int.natCast_dvd.mp hp_eval_w
  have habs_lt :
      (MvPolynomial.eval
        (Sum.elim (fun i ↦ (x i : ℤ)) (Option.elim' (y : ℤ) (fun j ↦ (w j : ℤ)))) P).natAbs <
        p :=
    (natAbs_eval_lt_polyBound P x hyb.le hw_le).trans hQ_lt_p
  exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hp_abs habs_lt)

private theorem forall_lt_mvPolynomial_iff {k m : ℕ}
    (P : MvPolynomial (Fin k ⊕ Option (Fin m)) ℤ) (x : Fin k → ℕ) (b : ℕ) :
    (∀ y < b, ∃ w : Fin m → ℕ,
      MvPolynomial.eval
        (Sum.elim (fun i ↦ (x i : ℤ)) (Option.elim' (y : ℤ) (fun j ↦ (w j : ℤ)))) P = 0) ↔
    ∃ (c aY : ℕ) (a : Fin m → ℕ),
      let Q := polyBound P x b c
      let t := Q.factorial
      let D := ∏ y ∈ range b, (1 + (y + 1) * t)
      D ∣ (t * aY + t + 1) ∧
      (∀ j : Fin m, D ∣ (c + 1).factorial * (a j).choose (c + 1)) ∧
      D ∣ (MvPolynomial.eval
        (Sum.elim (fun i ↦ (x i : ℤ)) (Option.elim' (aY : ℤ) (fun j ↦ (a j : ℤ)))) P).natAbs :=
  ⟨forall_lt_mvPolynomial_mp P x b, forall_lt_mvPolynomial_mpr P x b⟩

private theorem sum_fin_dioph {α : Type} {k : ℕ} (f : Fin k → (α → ℕ) → ℕ)
    (hf : ∀ i, Dioph.DiophFn (f i)) :
    Dioph.DiophFn fun v ↦ ∑ i : Fin k, f i v := by
  induction k with
  | zero =>
    exact Dioph.ext (Dioph.const_dioph (α := α) 0) fun _ ↦ by simp
  | succ k ih =>
    have hrest : Dioph.DiophFn fun v ↦ ∑ i : Fin k, f i.castSucc v :=
      ih (fun i ↦ f i.castSucc) (fun i ↦ hf i.castSucc)
    have hsum : Dioph.DiophFn fun v ↦ (∑ i : Fin k, f i.castSucc v) + f (Fin.last k) v :=
      hrest D+ hf (Fin.last k)
    exact Dioph.ext hsum fun v ↦ by simp [Fin.sum_univ_castSucc]

private theorem isPoly_eval_mvPolynomial_local {σ : Type*} (P : MvPolynomial σ ℤ) :
    IsPoly (fun u : σ → ℕ ↦ MvPolynomial.eval (fun s ↦ (u s : ℤ)) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using IsPoly.const c
  | add p q hp hq =>
    convert hp.add hq using 1
    ext u
    exact MvPolynomial.eval_add
  | mul_X p s hp =>
    convert hp.mul (IsPoly.proj s) using 1
    ext u
    simp

private theorem dioph_forall_lt_mvPolynomial {k m : ℕ}
    (P : MvPolynomial (Fin k ⊕ Option (Fin m)) ℤ) :
    Dioph {v : Option (Fin k) → ℕ |
      ∀ y < v none, ∃ w : Fin m → ℕ,
        MvPolynomial.eval
          (Sum.elim (fun i ↦ (v (some i) : ℤ))
            (Option.elim' (y : ℤ) (fun j ↦ (w j : ℤ)))) P = 0} := by
  let β := Option (Option (Fin m))
  let getB : (Option (Fin k) ⊕ β → ℕ) → ℕ := fun u ↦ u (Sum.inl none)
  let getX : Fin k → (Option (Fin k) ⊕ β → ℕ) → ℕ := fun i u ↦ u (Sum.inl (some i))
  let getC : (Option (Fin k) ⊕ β → ℕ) → ℕ := fun u ↦ u (Sum.inr none)
  let getAY : (Option (Fin k) ⊕ β → ℕ) → ℕ := fun u ↦ u (Sum.inr (some none))
  let getA : Fin m → (Option (Fin k) ⊕ β → ℕ) → ℕ := fun j u ↦ u (Sum.inr (some (some j)))
  have dB : Dioph.DiophFn getB := Dioph.proj_dioph _
  have dX : ∀ i, Dioph.DiophFn (getX i) := fun i ↦ Dioph.proj_dioph _
  have dC : Dioph.DiophFn getC := Dioph.proj_dioph _
  have dAY : Dioph.DiophFn getAY := Dioph.proj_dioph _
  have dA : ∀ j, Dioph.DiophFn (getA j) := fun j ↦ Dioph.proj_dioph _
  have dSumX : Dioph.DiophFn fun u ↦ ∑ i : Fin k, getX i u := sum_fin_dioph getX dX
  have dQ : Dioph.DiophFn fun u ↦ polyBound P (fun i ↦ getX i u) (getB u) (getC u) := by
    unfold polyBound
    exact (((Dioph.const_dioph (polyBoundCoeffSum P + 1)) D*
      Dioph.pow_dioph (((D.1 D+ dB) D+ dC) D+ dSumX) (Dioph.const_dioph P.totalDegree)) D+
      dB) D+ dC D+ D.1
  have dT : Dioph.DiophFn fun u ↦ (polyBound P (fun i ↦ getX i u) (getB u) (getC u)).factorial :=
    Dioph.factorial_dioph dQ
  have dD : Dioph.DiophFn fun u ↦
      ∏ y ∈ range (getB u),
        (1 + (y + 1) * (polyBound P (fun i ↦ getX i u) (getB u) (getC u)).factorial) :=
    Dioph.prod_one_add_succ_mul_dioph dB dT
  have hcond1 : Dioph {u : Option (Fin k) ⊕ β → ℕ |
      (∏ y ∈ range (getB u),
          (1 + (y + 1) * (polyBound P (fun i ↦ getX i u) (getB u) (getC u)).factorial)) ∣
        ((polyBound P (fun i ↦ getX i u) (getB u) (getC u)).factorial * getAY u +
          (polyBound P (fun i ↦ getX i u) (getB u) (getC u)).factorial + 1)} :=
    dD D∣ ((dT D* dAY) D+ dT D+ D.1)
  have hcond2_each : ∀ j : Fin m, Dioph {u : Option (Fin k) ⊕ β → ℕ |
      (∏ y ∈ range (getB u),
          (1 + (y + 1) * (polyBound P (fun i ↦ getX i u) (getB u) (getC u)).factorial)) ∣
        ((getC u + 1).factorial * (getA j u).choose (getC u + 1))} := fun j ↦
    dD D∣ (Dioph.factorial_dioph (dC D+ D.1) D* Dioph.choose_dioph (dA j) (dC D+ D.1))
  have hcond2 : Dioph {u : Option (Fin k) ⊕ β → ℕ |
      ∀ j : Fin m,
        (∏ y ∈ range (getB u),
            (1 + (y + 1) * (polyBound P (fun i ↦ getX i u) (getB u) (getC u)).factorial)) ∣
          ((getC u + 1).factorial * (getA j u).choose (getC u + 1))} := by
    let l : List (Set (Option (Fin k) ⊕ β → ℕ)) :=
      (List.finRange m).map fun j ↦ {u |
        (∏ y ∈ range (getB u),
            (1 + (y + 1) * (polyBound P (fun i ↦ getX i u) (getB u) (getC u)).factorial)) ∣
          ((getC u + 1).factorial * (getA j u).choose (getC u + 1))}
    have hl : l.Forall Dioph := by
      rw [List.forall_iff_forall_mem]
      rintro S hS
      rcases List.mem_map.mp hS with ⟨j, _, rfl⟩
      exact hcond2_each j
    refine Dioph.ext (Dioph.DiophList.forall l hl) fun u ↦ ?_
    simp only [Set.mem_ofPred_eq, l, List.forall_iff_forall_mem, List.mem_map,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact ⟨fun h j ↦ h j (List.mem_finRange j), fun h j _ ↦ h j⟩
  let idxMap : Fin k ⊕ Option (Fin m) → Option (Fin k) ⊕ β :=
    Sum.elim (fun i ↦ Sum.inl (some i))
      (Option.elim' (Sum.inr (some none)) (fun j ↦ Sum.inr (some (some j))))
  let pPoly : Poly (Option (Fin k) ⊕ β) :=
    Poly.map idxMap ⟨fun u ↦ MvPolynomial.eval (fun s ↦ (u s : ℤ)) P,
      isPoly_eval_mvPolynomial_local P⟩
  have dEval : Dioph.DiophFn fun u : Option (Fin k) ⊕ β → ℕ ↦
      (MvPolynomial.eval
        (Sum.elim (fun i ↦ (getX i u : ℤ))
          (Option.elim' (getAY u : ℤ) (fun j ↦ (getA j u : ℤ)))) P).natAbs := by
    refine Dioph.ext (Dioph.abs_poly_dioph pPoly) fun w ↦ ?_
    have hEq : (fun s : Fin k ⊕ Option (Fin m) ↦ (((w ∘ some) (idxMap s) : ℕ) : ℤ)) =
        Sum.elim (fun i ↦ (getX i (w ∘ some) : ℤ))
          (Option.elim' (getAY (w ∘ some) : ℤ) (fun j ↦ (getA j (w ∘ some) : ℤ))) := by
      ext s; rcases s with i | (_ | j) <;> rfl
    change (MvPolynomial.eval (fun s ↦ (((w ∘ some) (idxMap s) : ℕ) : ℤ)) P).natAbs = w none ↔ _
    rw [hEq]
    rfl
  have hcond3 : Dioph {u : Option (Fin k) ⊕ β → ℕ |
      (∏ y ∈ range (getB u),
          (1 + (y + 1) * (polyBound P (fun i ↦ getX i u) (getB u) (getC u)).factorial)) ∣
        (MvPolynomial.eval
          (Sum.elim (fun i ↦ (getX i u : ℤ))
            (Option.elim' (getAY u : ℤ) (fun j ↦ (getA j u : ℤ)))) P).natAbs} :=
    dD D∣ dEval
  have hEx := Dioph.ex_dioph ((hcond1 D∧ hcond2) D∧ hcond3)
  refine Dioph.ext hEx fun v ↦ ?_
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    forall_lt_mvPolynomial_iff P (fun i ↦ v (some i)) (v none)]
  constructor
  · rintro ⟨w, ⟨h1, h2⟩, h3⟩
    exact ⟨w none, w (some none), fun j ↦ w (some (some j)), h1, h2, h3⟩
  · rintro ⟨c, aY, a, h1, h2, h3⟩
    let w : β → ℕ := Option.elim' c (Option.elim' aY a)
    exact ⟨w, ⟨h1, h2⟩, h3⟩

/-- **Davis's Bounded Universal Quantifier Elimination Theorem (strict bound)**:
if `S : Set (Option α → ℕ)` is Diophantine and `b : (α → ℕ) → ℕ` is a Diophantine function,
then `{v : α → ℕ | ∀ y < b v, Option.elim' y v ∈ S}` is Diophantine. -/
theorem Dioph.forall_lt {α : Type} {S : Set (Option α → ℕ)} (hS : Dioph S)
    {b : (α → ℕ) → ℕ} (hb : DiophFn b) :
    Dioph {v : α → ℕ | ∀ y < b v, Option.elim' y v ∈ S} := by
  obtain ⟨k, m, g, P, hP⟩ := exists_fin_mvPolynomial_of_dioph_option hS
  have hCore : Dioph {u : Option (Fin k) → ℕ |
      ∀ y < u none, ∃ w : Fin m → ℕ,
        MvPolynomial.eval
          (Sum.elim (fun i ↦ (u (some i) : ℤ))
            (Option.elim' (y : ℤ) (fun j ↦ (w j : ℤ)))) P = 0} :=
    dioph_forall_lt_mvPolynomial P
  have hPull : Dioph {u : Option α → ℕ |
      ∀ y < u none, ∃ w : Fin m → ℕ,
        MvPolynomial.eval
          (Sum.elim (fun i ↦ (u (some (g i)) : ℤ))
            (Option.elim' (y : ℤ) (fun j ↦ (w j : ℤ)))) P = 0} :=
    Dioph.reindex_dioph (Option α) (Option.map g) hCore
  have hComp := Dioph.diophFn_comp1 hPull hb
  refine Dioph.ext hComp fun v ↦ ?_
  simp only [Set.mem_ofPred_eq, Option.elim'_none, Option.elim'_some]
  exact forall₂_congr fun y _ ↦ (hP v y).symm

/-- **Davis's Bounded Universal Quantifier Elimination Theorem (non-strict bound)**:
if `S : Set (Option α → ℕ)` is Diophantine and `b : (α → ℕ) → ℕ` is a Diophantine function,
then `{v : α → ℕ | ∀ y ≤ b v, Option.elim' y v ∈ S}` is Diophantine. -/
theorem Dioph.forall_le {α : Type} {S : Set (Option α → ℕ)} (hS : Dioph S)
    {b : (α → ℕ) → ℕ} (hb : DiophFn b) :
    Dioph {v : α → ℕ | ∀ y ≤ b v, Option.elim' y v ∈ S} := by
  refine Dioph.ext (Dioph.forall_lt hS (hb D+ D.1)) fun v ↦ ?_
  simp only [Set.mem_ofPred_eq]
  exact forall_congr' fun y ↦ ⟨fun h hy ↦ h (Nat.lt_succ_of_le hy),
    fun h hy ↦ h (Nat.le_of_lt_succ hy)⟩

end
