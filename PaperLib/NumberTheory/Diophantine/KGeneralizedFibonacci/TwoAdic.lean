module

public import PaperLib.NumberTheory.Diophantine.KGeneralizedFibonacci.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Data.Nat.Choose.Factorization

/-!
# Cooper--Howard Expansions and $2$-Adic Congruences for $k$-Generalized Fibonacci and Lucas Numbers

This module establishes the integer-indexed binomial helper `PaperLib.Int.zchoose`, proves the
Cooper--Howard alternating binomial expansions for the $k$-generalized Fibonacci and Lucas
sequences `PaperLib.Int.kGenFib` and `PaperLib.Int.kGenLucas` ($k \ge 2$, $n \ge 2$), introduces
the congruence polynomial factor `PaperLib.Int.kGenLucasCongFactor`, proves its algebraic product
identity and Kummer-type $2$-adic valuation upper bounds, and deduces the four-case $2$-adic
congruence theorem for $L_{r + m(k+1)}^{(k)}$ across $0 \le r \le k$.

## Main declarations

- `PaperLib.Int.zchoose`: integer-indexed binomial coefficient extending `Nat.choose` by `0`
  outside the first quadrant, with `@[simp]` lemmas and Pascal's identity
  `PaperLib.Int.zchoose_add_one_add_one`.
- `PaperLib.Int.cooperHowardCoeff`, `PaperLib.Int.kGenFib_eq_cooperHoward`,
  `PaperLib.Int.kGenLucas_eq_cooperHoward`: the Cooper--Howard binomial expansions of
  $F_n^{(k)}$ and $L_n^{(k)}$ for $k \ge 2$ and $n \ge 2$, together with the sharpness witness
  `PaperLib.Int.kGenFib_one_ne_cooperHoward_two` at $n = 1$.
- `PaperLib.Int.kGenLucasCongFactor`, `PaperLib.Int.mul_kGenLucasCongFactor_eq`,
  `PaperLib.Int.kGenLucasCongFactor_pos`, `PaperLib.Int.two_pow_padicValInt_choose_le`,
  `PaperLib.Int.two_pow_padicValInt_kGenLucasCongFactor_le`,
  `PaperLib.Int.padicValInt_kGenLucasCongFactor_le`: the congruence factor $C_{m, r}$, its
  explicit product factorization in terms of $\binom{m+r-2}{m-2}$, positivity, and $2$-adic
  upper bounds via Kummer's theorem (`Nat.pow_factorization_choose_le`).
- `PaperLib.Int.kGenLucas_modEq_of_r_eq_zero`, `PaperLib.Int.kGenLucas_modEq_of_r_eq_one`,
  `PaperLib.Int.kGenLucas_modEq_of_r_eq_two`, `PaperLib.Int.kGenLucas_modEq_of_three_le_r`: the
  four residue cases modulo $2^{k + r - 2}$ for $L_{r + m(k+1)}^{(k)}$ ($k \ge 2$,
  $0 \le r \le k$), together with exact $2$-adic valuation corollaries and concrete witnesses at
  $k = 3, 4$.

## References

* Herbert Batte, Florian Luca, *The Discriminant of the Characteristic Polynomial of the $k$th
  Fibonacci sequence is not a member of the $k$th Lucas sequence*, arXiv:2504.02514 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Int

/-! ### Integer-indexed binomial coefficients -/

/-- Integer-indexed binomial coefficient extending `Nat.choose` by `0` whenever `n < 0` or
`m < 0`. -/
@[expose]
def zchoose (n m : ℤ) : ℤ :=
  if 0 ≤ n ∧ 0 ≤ m then (n.toNat.choose m.toNat : ℤ) else 0

/-- Definitional unfolding lemma for `PaperLib.Int.zchoose`. -/
theorem zchoose_def (n m : ℤ) :
    zchoose n m = if 0 ≤ n ∧ 0 ≤ m then (n.toNat.choose m.toNat : ℤ) else 0 := rfl

/-- Vanishing of `PaperLib.Int.zchoose n m` when `n < 0`. -/
@[simp]
theorem zchoose_of_neg_left {n m : ℤ} (hn : n < 0) : zchoose n m = 0 := by
  rw [zchoose_def]
  split_ifs with h
  · omega
  · rfl

/-- Vanishing of `PaperLib.Int.zchoose n m` when `m < 0`. -/
@[simp]
theorem zchoose_of_neg_right {n m : ℤ} (hm : m < 0) : zchoose n m = 0 := by
  rw [zchoose_def]
  split_ifs with h
  · omega
  · rfl

/-- Vanishing of `PaperLib.Int.zchoose n m` when `n < m`. -/
@[simp]
theorem zchoose_of_lt {n m : ℤ} (h : n < m) : zchoose n m = 0 := by
  rw [zchoose_def]
  split_ifs with hnm
  · have hlt : n.toNat < m.toNat := by omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    rfl
  · rfl

/-- Reduction of `PaperLib.Int.zchoose n m` to `Nat.choose` when `0 ≤ n` and `0 ≤ m`. -/
@[simp]
theorem zchoose_of_nonneg {n m : ℤ} (hn : 0 ≤ n) (hm : 0 ≤ m) :
    zchoose n m = (n.toNat.choose m.toNat : ℤ) := by
  rw [zchoose_def]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨hn, hm⟩)

/-- Base value `PaperLib.Int.zchoose n 0 = 1` for `0 ≤ n`. -/
theorem zchoose_zero_right {n : ℤ} (hn : 0 ≤ n) : zchoose n 0 = 1 := by
  rw [zchoose_of_nonneg hn le_rfl]
  simp

/-- Natural-number cast evaluation `PaperLib.Int.zchoose (n : ℤ) (m : ℤ) = (n.choose m : ℤ)`. -/
theorem zchoose_natCast (n m : ℕ) : zchoose (n : ℤ) (m : ℤ) = (n.choose m : ℤ) := by
  rw [zchoose_of_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg m),
    Int.toNat_natCast, Int.toNat_natCast]

/-- Self-evaluation `PaperLib.Int.zchoose n n = 1` for `0 ≤ n`. -/
theorem zchoose_self {n : ℤ} (hn : 0 ≤ n) : zchoose n n = 1 := by
  rw [zchoose_of_nonneg hn hn, Nat.choose_self]
  rfl

/-- First-column evaluation `PaperLib.Int.zchoose n 1 = n` for `0 ≤ n`. -/
theorem zchoose_one_right {n : ℤ} (hn : 0 ≤ n) : zchoose n 1 = n := by
  rw [zchoose_of_nonneg hn (by omega)]
  simp only [show (1 : ℤ).toNat = 1 by rfl, Nat.choose_one_right]
  omega

/-- Nonnegativity `0 ≤ PaperLib.Int.zchoose n m` for all `n, m : ℤ`. -/
theorem zchoose_nonneg (n m : ℤ) : 0 ≤ zchoose n m := by
  rw [zchoose_def]
  split_ifs <;> positivity

/-- Pascal's identity for `PaperLib.Int.zchoose`, valid for all `m : ℤ` whenever `0 ≤ n`. -/
theorem zchoose_add_one_add_one {n m : ℤ} (hn : 0 ≤ n) :
    zchoose (n + 1) (m + 1) = zchoose n (m + 1) + zchoose n m := by
  by_cases hm : m < -1
  · have hm1 : m + 1 < 0 := by omega
    have hm0 : m < 0 := by omega
    rw [zchoose_of_neg_right hm1, zchoose_of_neg_right hm1, zchoose_of_neg_right hm0, add_zero]
  · by_cases hm1 : m = -1
    · subst hm1
      simp [hn, show 0 ≤ n + 1 by omega]
    · have hm0 : 0 ≤ m := by omega
      obtain ⟨a, rfl⟩ : ∃ a : ℕ, n = (a : ℤ) := ⟨n.toNat, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b : ℕ, m = (b : ℤ) := ⟨m.toNat, by omega⟩
      rw [show (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) by push_cast; ring,
        show (b : ℤ) + 1 = ((b + 1 : ℕ) : ℤ) by push_cast; ring,
        zchoose_natCast, zchoose_natCast, zchoose_natCast,
        Nat.choose_succ_succ]
      push_cast
      ring

/-! ### Cooper--Howard binomial expansions -/

/-- The alternating binomial coefficient appearing in the Cooper--Howard expansion of the
$k$-generalized Fibonacci sequence:
`(-1)^j * (zchoose (n - j * k) j - zchoose (n - j * k - 2) (j - 2))`. -/
@[expose]
def cooperHowardCoeff (k n j : ℕ) : ℤ :=
  (-1 : ℤ) ^ j *
    (zchoose ((n : ℤ) - (j : ℤ) * (k : ℤ)) (j : ℤ) -
      zchoose ((n : ℤ) - (j : ℤ) * (k : ℤ) - 2) ((j : ℤ) - 2))

/-- Definitional unfolding lemma for `PaperLib.Int.cooperHowardCoeff`. -/
theorem cooperHowardCoeff_def (k n j : ℕ) :
    cooperHowardCoeff k n j =
      (-1 : ℤ) ^ j *
        (zchoose ((n : ℤ) - (j : ℤ) * (k : ℤ)) (j : ℤ) -
          zchoose ((n : ℤ) - (j : ℤ) * (k : ℤ) - 2) ((j : ℤ) - 2)) := rfl

private lemma cooperHowardCoeff_one {k n : ℕ} (hn : k + 3 ≤ n) :
    cooperHowardCoeff k n 1 = cooperHowardCoeff k (n - 1) 1 - 1 := by
  rw [cooperHowardCoeff_def, cooperHowardCoeff_def]
  have hn1 : 1 ≤ n := by omega
  rw [Nat.cast_sub hn1, Nat.cast_one]
  simp only [one_mul, pow_one]
  rw [zchoose_of_neg_right (by norm_num : (1 : ℤ) - 2 < 0),
    zchoose_of_neg_right (by norm_num : (1 : ℤ) - 2 < 0)]
  have h0 : 0 ≤ (n : ℤ) - (k : ℤ) := by omega
  have h1 : 0 ≤ (n : ℤ) - 1 - (k : ℤ) := by omega
  rw [zchoose_one_right h0, zchoose_one_right h1]
  ring

private lemma cooperHowardCoeff_rec {k n j : ℕ} (hj : 2 ≤ j)
    (hn : j * k + j + 1 ≤ n) :
    cooperHowardCoeff k n j =
      cooperHowardCoeff k (n - 1) j - cooperHowardCoeff k (n - (k + 1)) (j - 1) := by
  have hk1 : k + 1 ≤ n := by nlinarith
  have hn1 : 1 ≤ n := by omega
  have hj1 : 1 ≤ j := by omega
  rw [cooperHowardCoeff_def, cooperHowardCoeff_def, cooperHowardCoeff_def]
  set A : ℤ := (n : ℤ) - (j : ℤ) * (k : ℤ)
  have hA : (3 : ℤ) ≤ A := by
    have : (j : ℤ) * (k : ℤ) + (j : ℤ) + 1 ≤ (n : ℤ) := by exact_mod_cast hn
    have : (2 : ℤ) ≤ (j : ℤ) := by exact_mod_cast hj
    omega
  have hA1 : ((n - 1 : ℕ) : ℤ) - (j : ℤ) * (k : ℤ) = A - 1 := by
    rw [Nat.cast_sub hn1, Nat.cast_one]
    dsimp [A]
    ring
  have hA2 : ((n - (k + 1) : ℕ) : ℤ) - ((j - 1 : ℕ) : ℤ) * (k : ℤ) = A - 1 := by
    rw [Nat.cast_sub hk1, Nat.cast_sub hj1]
    push_cast
    dsimp [A]
    ring
  have hj_sub : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by
    rw [Nat.cast_sub hj1, Nat.cast_one]
  have hpow : (-1 : ℤ) ^ j = -((-1 : ℤ) ^ (j - 1)) := by
    have hsplit : j = (j - 1) + 1 := by omega
    conv_lhs => rw [hsplit, pow_succ]
    ring
  have hpas1 : zchoose A (j : ℤ) =
      zchoose (A - 1) (j : ℤ) + zchoose (A - 1) ((j : ℤ) - 1) := by
    have h := zchoose_add_one_add_one (n := A - 1) (m := (j : ℤ) - 1) (by omega)
    simpa [sub_add_cancel] using h
  have hpas2 : zchoose (A - 2) ((j : ℤ) - 2) =
      zchoose (A - 3) ((j : ℤ) - 2) + zchoose (A - 3) ((j : ℤ) - 3) := by
    have h := zchoose_add_one_add_one (n := A - 3) (m := (j : ℤ) - 3) (by omega)
    simpa [show A - 3 + 1 = A - 2 by ring, show (j : ℤ) - 3 + 1 = (j : ℤ) - 2 by ring] using h
  rw [hA1, hA2, hj_sub]
  rw [show A - 1 - 2 = A - 3 by ring, show (j : ℤ) - 1 - 2 = (j : ℤ) - 3 by ring]
  rw [hpas1, hpas2, hpow]
  ring

private lemma cooperHowardCoeff_boundary {k n M : ℕ} (hM : 2 ≤ M)
    (heq : n + k = (M + 1) * (k + 1)) :
    cooperHowardCoeff k (n - 1) M = 0 := by
  have hn1 : 1 ≤ n := by nlinarith
  rw [cooperHowardCoeff_def]
  have h1 : ((n - 1 : ℕ) : ℤ) - (M : ℤ) * (k : ℤ) = (M : ℤ) := by
    have : (n : ℤ) + (k : ℤ) = ((M : ℤ) + 1) * ((k : ℤ) + 1) := by exact_mod_cast heq
    rw [Nat.cast_sub hn1, Nat.cast_one]
    linarith
  rw [h1, show (M : ℤ) - 2 = (M : ℤ) - 2 by rfl,
    zchoose_self (by omega), zchoose_self (by omega), sub_self, mul_zero]

private lemma cooperHoward_sum_step {k n : ℕ} (hk : 2 ≤ k) (hn : k + 3 ≤ n) :
    ∑ j ∈ Finset.Icc 1 ((n - 1 + k) / (k + 1) - 1),
        (cooperHowardCoeff k (n - 1) j : ℚ) *
          (2 : ℚ) ^ ((n : ℤ) - (j : ℤ) * ((k : ℤ) + 1) - 2) =
      ∑ j ∈ Finset.Icc 1 ((n + k) / (k + 1) - 1),
        (cooperHowardCoeff k (n - 1) j : ℚ) *
          (2 : ℚ) ^ ((n : ℤ) - (j : ℤ) * ((k : ℤ) + 1) - 2) := by
  set M := (n + k) / (k + 1) - 1
  set M1 := (n - 1 + k) / (k + 1) - 1
  have hnk_eq : n + k = (n - 1 + k) + 1 := by omega
  have : 2 ≤ (n + k) / (k + 1) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  by_cases hdvd : (k + 1) ∣ (n + k)
  · obtain ⟨q, hq⟩ := hdvd
    rw [mul_comm] at hq
    have hq_ge : 3 ≤ q := by nlinarith
    have hdiv1 : (n + k) / (k + 1) = q := by
      rw [hq, Nat.mul_div_cancel q (by omega)]
    have hrem : n - 1 + k = (q - 1) * (k + 1) + k := by
      have hq1 : 1 ≤ q := by omega
      have hqk1 : 1 ≤ q * (k + 1) := Nat.mul_pos hq1 (by omega)
      zify [hq1, hqk1]
      have : (n : ℤ) + (k : ℤ) = (q : ℤ) * ((k : ℤ) + 1) := by exact_mod_cast hq
      have : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast (by omega : 1 ≤ n)
      linarith
    have hdiv2 : (n - 1 + k) / (k + 1) = q - 1 := by
      rw [hrem, add_comm, Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_of_lt (by omega : k < k + 1), zero_add]
    have hM_eq : M = q - 1 := by dsimp [M]; omega
    have hM1_eq : M1 = M - 1 := by dsimp [M1]; omega
    have hM_ge : 2 ≤ M := by omega
    have hIcc : Finset.Icc 1 M = insert M (Finset.Icc 1 M1) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : M ∉ Finset.Icc 1 M1 := by
      simp only [Finset.mem_Icc]
      omega
    have hbd : cooperHowardCoeff k (n - 1) M = 0 :=
      cooperHowardCoeff_boundary hM_ge (by rw [hq, show q = M + 1 by omega])
    rw [hIcc, Finset.sum_insert hnot, hbd, Int.cast_zero, zero_mul, zero_add]
  · have hdiv_eq : (n - 1 + k) / (k + 1) = (n + k) / (k + 1) := by
      have h1 := Nat.div_add_mod (n - 1 + k) (k + 1)
      have hmod : (n - 1 + k) % (k + 1) < k := by
        have hlt := Nat.mod_lt (n - 1 + k) (by omega : 0 < k + 1)
        by_contra hge
        have heq : (n - 1 + k) % (k + 1) = k := by omega
        apply hdvd
        refine ⟨(n - 1 + k) / (k + 1) + 1, ?_⟩
        calc
          n + k = (n - 1 + k) + 1 := by omega
          _ = (k + 1) * ((n - 1 + k) / (k + 1)) + (n - 1 + k) % (k + 1) + 1 := by rw [h1]
          _ = (k + 1) * ((n - 1 + k) / (k + 1) + 1) := by rw [heq]; ring
      have hcalc : n + k =
          (k + 1) * ((n - 1 + k) / (k + 1)) + ((n - 1 + k) % (k + 1) + 1) := by
        linarith
      conv_rhs =>
        rw [hcalc, add_comm, Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt (by omega : (n - 1 + k) % (k + 1) + 1 < k + 1), zero_add]
    have hM_eq : M1 = M := by dsimp [M, M1]; rw [hdiv_eq]
    rw [hM_eq]

/-- The Cooper--Howard alternating binomial expansion of the $k$-generalized Fibonacci numbers
$F_n^{(k)}$ for all $k \ge 2$ and $n \ge 2$:
$F_n^{(k)} = 2^{n-2} + \sum_{j=1}^{\lfloor (n+k)/(k+1) \rfloor - 1}
C_{n,j}^{(k)} 2^{n - j(k+1) - 2}$
(with the sum empty when $2 \le n \le k + 1$). -/
theorem kGenFib_eq_cooperHoward {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) :
    ((kGenFib k n : ℤ) : ℚ) =
      (2 : ℚ) ^ ((n : ℤ) - 2) +
        ∑ j ∈ Finset.Icc 1 ((n + k) / (k + 1) - 1),
          (cooperHowardCoeff k n j : ℚ) *
            (2 : ℚ) ^ ((n : ℤ) - (j : ℤ) * ((k : ℤ) + 1) - 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hle : n ≤ k + 1
    · have hlt : n + k < 2 * (k + 1) := by omega
      have hdiv : (n + k) / (k + 1) ≤ 1 := by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
        omega
      have hIcc : Finset.Icc 1 ((n + k) / (k + 1) - 1) = ∅ := by
        ext x
        simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
        omega
      rw [hIcc, Finset.sum_empty, add_zero]
      have hfib : kGenFib k n = (2 : ℤ) ^ (n - 2) := by
        by_cases hnk : n ≤ k
        · exact kGenFib_eq_two_pow hk hn hnk
        · have hsucc : n = k + 1 := by omega
          subst hsucc
          rw [kGenFib_succ_self hk, show k + 1 - 2 = k - 1 by omega]
      rw [hfib, show (n : ℤ) - 2 = ((n - 2 : ℕ) : ℤ) by omega, zpow_natCast]
      push_cast
      rfl
    · by_cases hk2 : n = k + 2
      · subst hk2
        have hdiv : (k + 2 + k) / (k + 1) - 1 = 1 := by
          have : k + 2 + k = 2 * (k + 1) := by ring
          rw [this, Nat.mul_div_left 2 (by omega)]
        rw [hdiv, Finset.Icc_self, Finset.sum_singleton]
        have hcoeff : cooperHowardCoeff k (k + 2) 1 = -2 := by
          rw [cooperHowardCoeff_def]
          simp only [Nat.cast_one, one_mul, pow_one]
          rw [zchoose_of_neg_right (by norm_num : (1 : ℤ) - 2 < 0),
            show ((k + 2 : ℕ) : ℤ) - (k : ℤ) = 2 by push_cast; ring,
            zchoose_one_right (by omega)]
          norm_num
        have hfib : kGenFib k (k + 2 : ℕ) = (2 : ℤ) ^ k - 1 := by
          have hrec := kGenFib_eq_two_mul_pred_sub hk ((k + 2 : ℕ) : ℤ)
          rw [show ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring,
            show ((k + 2 : ℕ) : ℤ) - ((k : ℤ) + 1) = 1 by push_cast; ring,
            kGenFib_succ_self hk, kGenFib_one hk] at hrec
          have h2p : 2 * (2 : ℤ) ^ (k - 1) = (2 : ℤ) ^ k := by
            rw [← pow_succ', Nat.sub_add_cancel (by omega)]
          rw [hrec, h2p]
        rw [hfib, hcoeff]
        have hexp1 : ((k + 2 : ℕ) : ℤ) - 2 = (k : ℤ) := by push_cast; ring
        have hexp2 : ((k + 2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) * ((k : ℤ) + 1) - 2 = -1 := by
          push_cast; ring
        rw [hexp1, hexp2, zpow_natCast, zpow_neg_one]
        push_cast
        ring
      · have hn3 : k + 3 ≤ n := by omega
        have hn1 : 2 ≤ n - 1 := by omega
        have hn2 : 2 ≤ n - (k + 1) := by omega
        have hrec := kGenFib_eq_two_mul_pred_sub hk (n : ℤ)
        have h1eq : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
        have h2eq : (n : ℤ) - ((k : ℤ) + 1) = ((n - (k + 1) : ℕ) : ℤ) := by omega
        rw [h1eq, h2eq] at hrec
        have ih1 := ih (n - 1) (by omega) hn1
        have ih2 := ih (n - (k + 1)) (by omega) hn2
        have hcast : ((kGenFib k n : ℤ) : ℚ) =
            2 * ((kGenFib k ((n - 1 : ℕ) : ℤ) : ℤ) : ℚ) -
              ((kGenFib k ((n - (k + 1) : ℕ) : ℤ) : ℤ) : ℚ) := by
          exact_mod_cast hrec
        rw [hcast, ih1, ih2]
        have hpow_lead :
            (2 : ℚ) * (2 : ℚ) ^ (((n - 1 : ℕ) : ℤ) - 2) = (2 : ℚ) ^ ((n : ℤ) - 2) := by
          rw [← h1eq, show (n : ℤ) - 1 - 2 = ((n : ℤ) - 2) - 1 by ring,
            zpow_sub_one₀ (by norm_num : (2 : ℚ) ≠ 0)]
          ring
        have hsum1_pow :
            2 * ∑ j ∈ Finset.Icc 1 ((n - 1 + k) / (k + 1) - 1),
                (cooperHowardCoeff k (n - 1) j : ℚ) *
                  (2 : ℚ) ^ (((n - 1 : ℕ) : ℤ) - (j : ℤ) * ((k : ℤ) + 1) - 2) =
              ∑ j ∈ Finset.Icc 1 ((n + k) / (k + 1) - 1),
                (cooperHowardCoeff k (n - 1) j : ℚ) *
                  (2 : ℚ) ^ ((n : ℤ) - (j : ℤ) * ((k : ℤ) + 1) - 2) := by
          rw [Finset.mul_sum, ← cooperHoward_sum_step hk hn3]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← h1eq,
            show (n : ℤ) - 1 - (j : ℤ) * ((k : ℤ) + 1) - 2 =
              ((n : ℤ) - (j : ℤ) * ((k : ℤ) + 1) - 2) - 1 by ring,
            zpow_sub_one₀ (by norm_num : (2 : ℚ) ≠ 0)]
          ring
        set M := (n + k) / (k + 1) - 1
        have hM_ge : 1 ≤ M := by
          dsimp [M]
          have : 2 ≤ (n + k) / (k + 1) := by
            rw [Nat.le_div_iff_mul_le (by omega)]
            omega
          omega
        have hM2_eq : (n - (k + 1) + k) / (k + 1) - 1 = M - 1 := by
          dsimp [M]
          have hnk_eq : n + k = (n - (k + 1) + k) + (k + 1) := by omega
          rw [hnk_eq, Nat.add_div_right _ (by omega)]
          have : 1 ≤ (n - (k + 1) + k) / (k + 1) := by
            rw [Nat.le_div_iff_mul_le (by omega)]
            omega
          omega
        have hsum2_shift :
            ∑ j ∈ Finset.Icc 1 ((n - (k + 1) + k) / (k + 1) - 1),
                (cooperHowardCoeff k (n - (k + 1)) j : ℚ) *
                  (2 : ℚ) ^ (((n - (k + 1) : ℕ) : ℤ) - (j : ℤ) * ((k : ℤ) + 1) - 2) =
              ∑ j ∈ Finset.Icc 2 M,
                (cooperHowardCoeff k (n - (k + 1)) (j - 1) : ℚ) *
                  (2 : ℚ) ^ ((n : ℤ) - (j : ℤ) * ((k : ℤ) + 1) - 2) := by
          rw [hM2_eq]
          refine Finset.sum_bij (fun j _ ↦ j + 1)
            (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
            (fun _ _ _ _ h ↦ by omega)
            (fun j hj ↦ ⟨j - 1, Finset.mem_Icc.mpr (by
              simp only [Finset.mem_Icc] at hj; omega), by
              simp only [Finset.mem_Icc] at hj; omega⟩)
            (fun j hj ↦ ?_)
          have := Finset.mem_Icc.mp hj
          rw [Nat.add_sub_cancel, ← h2eq]
          congr 2
          push_cast
          ring
        have hIcc_split (f : ℕ → ℚ) :
            ∑ j ∈ Finset.Icc 1 M, f j = f 1 + ∑ j ∈ Finset.Icc 2 M, f j := by
          have hIcc : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
            ext x
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          rw [hIcc, Finset.sum_insert (by simp)]
        have hlead2 :
            (2 : ℚ) ^ (((n - (k + 1) : ℕ) : ℤ) - 2) =
              (2 : ℚ) ^ ((n : ℤ) - (1 : ℤ) * ((k : ℤ) + 1) - 2) := by
          rw [← h2eq]
          congr 1
          ring
        have hcoeff1 :
            (cooperHowardCoeff k n 1 : ℚ) = (cooperHowardCoeff k (n - 1) 1 : ℚ) - 1 := by
          exact_mod_cast cooperHowardCoeff_one hn3
        have hsum_rec :
            ∑ j ∈ Finset.Icc 2 M,
                ((cooperHowardCoeff k (n - 1) j : ℚ) *
                    (2 : ℚ) ^ ((n : ℤ) - (j : ℤ) * ((k : ℤ) + 1) - 2) -
                  (cooperHowardCoeff k (n - (k + 1)) (j - 1) : ℚ) *
                    (2 : ℚ) ^ ((n : ℤ) - (j : ℤ) * ((k : ℤ) + 1) - 2)) =
              ∑ j ∈ Finset.Icc 2 M,
                (cooperHowardCoeff k n j : ℚ) *
                  (2 : ℚ) ^ ((n : ℤ) - (j : ℤ) * ((k : ℤ) + 1) - 2) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_mem := Finset.mem_Icc.mp hj
          have hj_le : j + 1 ≤ (n + k) / (k + 1) := by omega
          have hmul : (j + 1) * (k + 1) ≤ n + k :=
            (Nat.le_div_iff_mul_le (by omega)).mp hj_le
          have hcrec := cooperHowardCoeff_rec (k := k) (n := n) hj_mem.1 (by nlinarith)
          have hqrec : (cooperHowardCoeff k n j : ℚ) =
              (cooperHowardCoeff k (n - 1) j : ℚ) -
                (cooperHowardCoeff k (n - (k + 1)) (j - 1) : ℚ) := by
            exact_mod_cast hcrec
          rw [hqrec]
          ring
        rw [mul_add, hpow_lead, hsum1_pow, hsum2_shift, hlead2]
        rw [hIcc_split (fun j ↦ (cooperHowardCoeff k (n - 1) j : ℚ) *
            (2 : ℚ) ^ ((n : ℤ) - (j : ℤ) * ((k : ℤ) + 1) - 2))]
        rw [hIcc_split (fun j ↦ (cooperHowardCoeff k n j : ℚ) *
            (2 : ℚ) ^ ((n : ℤ) - (j : ℤ) * ((k : ℤ) + 1) - 2))]
        rw [hcoeff1, sub_mul, one_mul]
        simp only [Nat.cast_one, one_mul]
        linarith [Finset.sum_sub_distrib
          (s := Finset.Icc 2 M)
          (f := fun j ↦ (cooperHowardCoeff k (n - 1) j : ℚ) *
            (2 : ℚ) ^ ((n : ℤ) - (j : ℤ) * ((k : ℤ) + 1) - 2))
          (g := fun j ↦ (cooperHowardCoeff k (n - (k + 1)) (j - 1) : ℚ) *
            (2 : ℚ) ^ ((n : ℤ) - (j : ℤ) * ((k : ℤ) + 1) - 2)), hsum_rec]

/-- The Cooper--Howard alternating binomial expansion of the $k$-generalized Lucas numbers
$L_n^{(k)}$ for all $k \ge 2$ and $n \ge 2$. -/
theorem kGenLucas_eq_cooperHoward {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) :
    ((kGenLucas k n : ℤ) : ℚ) =
      3 * (2 : ℚ) ^ ((n : ℤ) - 2) +
        ∑ j ∈ Finset.Icc 1 ((n + 1 + k) / (k + 1) - 1),
          4 * (cooperHowardCoeff k (n + 1) j : ℚ) *
            (2 : ℚ) ^ ((n : ℤ) - (j : ℤ) * ((k : ℤ) + 1) - 2) -
        ∑ j ∈ Finset.Icc 1 ((n + k) / (k + 1) - 1),
          (cooperHowardCoeff k n j : ℚ) *
            (2 : ℚ) ^ ((n : ℤ) - (j : ℤ) * ((k : ℤ) + 1) - 2) := by
  have hrel : ((kGenLucas k n : ℤ) : ℚ) =
      2 * ((kGenFib k (n + 1 : ℕ) : ℤ) : ℚ) - ((kGenFib k n : ℤ) : ℚ) := by
    exact_mod_cast kGenLucas_eq_two_mul_kGenFib_succ_sub hk (n : ℤ)
  rw [hrel, kGenFib_eq_cooperHoward hk (by omega), kGenFib_eq_cooperHoward hk hn]
  have hlead :
      2 * (2 : ℚ) ^ (((n + 1 : ℕ) : ℤ) - 2) - (2 : ℚ) ^ ((n : ℤ) - 2) =
        3 * (2 : ℚ) ^ ((n : ℤ) - 2) := by
    rw [show ((n + 1 : ℕ) : ℤ) - 2 = ((n : ℤ) - 2) + 1 by push_cast; ring,
      zpow_add_one₀ (by norm_num : (2 : ℚ) ≠ 0)]
    ring
  have hsum :
      2 * ∑ j ∈ Finset.Icc 1 ((n + 1 + k) / (k + 1) - 1),
          (cooperHowardCoeff k (n + 1) j : ℚ) *
            (2 : ℚ) ^ (((n + 1 : ℕ) : ℤ) - (j : ℤ) * ((k : ℤ) + 1) - 2) =
        ∑ j ∈ Finset.Icc 1 ((n + 1 + k) / (k + 1) - 1),
          4 * (cooperHowardCoeff k (n + 1) j : ℚ) *
            (2 : ℚ) ^ ((n : ℤ) - (j : ℤ) * ((k : ℤ) + 1) - 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show ((n + 1 : ℕ) : ℤ) - (j : ℤ) * ((k : ℤ) + 1) - 2 =
        ((n : ℤ) - (j : ℤ) * ((k : ℤ) + 1) - 2) + 1 by push_cast; ring,
      zpow_add_one₀ (by norm_num : (2 : ℚ) ≠ 0)]
    ring
  linarith

/-- Sharpness witness for the lower bound `2 ≤ n` in `PaperLib.Int.kGenFib_eq_cooperHoward`:
at `k = 2` and `n = 1`, `F_1^{(2)} = 1 ≠ 1/2`. -/
theorem kGenFib_one_ne_cooperHoward_two :
    ((kGenFib 2 1 : ℤ) : ℚ) ≠
      (2 : ℚ) ^ ((1 : ℤ) - 2) +
        ∑ j ∈ Finset.Icc 1 ((1 + 2) / (2 + 1) - 1),
          (cooperHowardCoeff 2 1 j : ℚ) *
            (2 : ℚ) ^ ((1 : ℤ) - (j : ℤ) * ((2 : ℤ) + 1) - 2) := by
  have hfib : kGenFib 2 1 = 1 := kGenFib_one (k := 2) le_rfl
  have hIcc : Finset.Icc 1 ((1 + 2) / (2 + 1) - 1) = ∅ := by decide
  rw [hfib, hIcc, Finset.sum_empty, add_zero]
  norm_num

/-! ### 2-adic congruence factor and Kummer valuation bounds -/

/-- The integer polynomial/binomial factor governing the residue of $L_{r + m(k+1)}^{(k)}$
modulo $2^{k + r - 2}$ when $3 \le r \le k$:
$4(\binom{m+r+1}{m} - \binom{m+r-1}{m-2}) - (\binom{m+r}{m} - \binom{m+r-2}{m-2})$. -/
@[expose]
def kGenLucasCongFactor (m r : ℕ) : ℤ :=
  4 * (zchoose ((m : ℤ) + r + 1) m - zchoose ((m : ℤ) + r - 1) ((m : ℤ) - 2)) -
    (zchoose ((m : ℤ) + r) m - zchoose ((m : ℤ) + r - 2) ((m : ℤ) - 2))

/-- Definitional unfolding lemma for `PaperLib.Int.kGenLucasCongFactor`. -/
theorem kGenLucasCongFactor_def (m r : ℕ) :
    kGenLucasCongFactor m r =
      4 * (zchoose ((m : ℤ) + r + 1) m - zchoose ((m : ℤ) + r - 1) ((m : ℤ) - 2)) -
        (zchoose ((m : ℤ) + r) m - zchoose ((m : ℤ) + r - 2) ((m : ℤ) - 2)) := rfl

/-- Exact evaluation `PaperLib.Int.kGenLucasCongFactor 0 r = 3`. -/
@[simp]
theorem kGenLucasCongFactor_zero_left (r : ℕ) : kGenLucasCongFactor 0 r = 3 := by
  rw [kGenLucasCongFactor_def]
  simp only [Nat.cast_zero, zero_add, zchoose_of_neg_right (by norm_num : (0 : ℤ) - 2 < 0),
    zchoose_zero_right (by omega : 0 ≤ (r : ℤ) + 1),
    zchoose_zero_right (by omega : 0 ≤ (r : ℤ))]
  norm_num

/-- Exact evaluation `PaperLib.Int.kGenLucasCongFactor 1 r = 3 * r + 7`. -/
@[simp]
theorem kGenLucasCongFactor_one_left (r : ℕ) :
    kGenLucasCongFactor 1 r = 3 * (r : ℤ) + 7 := by
  rw [kGenLucasCongFactor_def]
  simp only [Nat.cast_one, zchoose_of_neg_right (by norm_num : (1 : ℤ) - 2 < 0),
    zchoose_one_right (by omega : 0 ≤ (1 : ℤ) + r + 1),
    zchoose_one_right (by omega : 0 ≤ (1 : ℤ) + r)]
  ring

/-- Explicit polynomial-binomial factorization of `m * (m - 1) * (r + 1) * kGenLucasCongFactor m r`
for all `2 ≤ m` and `r : ℕ`. -/
theorem mul_kGenLucasCongFactor_eq {m r : ℕ} (hm : 2 ≤ m) :
    (m : ℤ) * ((m : ℤ) - 1) * ((r : ℤ) + 1) * kGenLucasCongFactor m r =
      ((m + r - 2).choose (m - 2) : ℤ) *
        (3 * (r : ℤ) ^ 3 + 10 * (m : ℤ) * (r : ℤ) ^ 2 + 8 * (m : ℤ) ^ 2 * (r : ℤ) +
          2 * (m : ℤ) * (r : ℤ) - 3 * (r : ℤ) + 8 * (m : ℤ) ^ 2 - 8 * (m : ℤ)) := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, m = a + 2 := ⟨m - 2, by omega⟩
  rw [kGenLucasCongFactor_def]
  have hm_cast : ((a + 2 : ℕ) : ℤ) = (a : ℤ) + 2 := by push_cast; ring
  have hc1 : ((a + 2 : ℕ) : ℤ) + r + 1 = ((a + r + 3 : ℕ) : ℤ) := by push_cast; ring
  have hc2 : ((a + 2 : ℕ) : ℤ) + r - 1 = ((a + r + 1 : ℕ) : ℤ) := by push_cast; ring
  have hc3 : ((a + 2 : ℕ) : ℤ) + r = ((a + r + 2 : ℕ) : ℤ) := by push_cast; ring
  have hc4 : ((a + 2 : ℕ) : ℤ) + r - 2 = ((a + r : ℕ) : ℤ) := by push_cast; ring
  have hm2 : ((a + 2 : ℕ) : ℤ) - 2 = (a : ℤ) := by push_cast; ring
  rw [hc1, hc2, hc4, hc3, hm2, zchoose_natCast, zchoose_natCast, zchoose_natCast, zchoose_natCast]
  have hsub : a + 2 + r - 2 = a + r := by omega
  have ha2 : a + 2 - 2 = a := by omega
  rw [hsub, ha2]
  set B : ℕ := (a + r).choose a
  have hB1 : (a + r + 1).choose a * (r + 1) = (a + r + 1) * B := by
    have hsym : (a + r + 1).choose a = (a + r + 1).choose (r + 1) := by
      refine Nat.choose_symm_of_eq_add ?_
      omega
    have hsym0 : (a + r).choose r = B := by
      dsimp [B]
      exact Nat.choose_symm_of_eq_add (add_comm a r)
    rw [hsym, ← Nat.add_one_mul_choose_eq (a + r) r, hsym0]
  have hB2 : (a + 2) * (a + 1) * (a + r + 2).choose (a + 2) =
      (a + r + 2) * (a + r + 1) * B := by
    calc
      (a + 2) * (a + 1) * (a + r + 2).choose (a + 2)
          = (a + 1) * ((a + r + 2).choose (a + 2) * (a + 2)) := by ring
      _ = (a + 1) * ((a + r + 2) * (a + r + 1).choose (a + 1)) := by
          rw [← Nat.add_one_mul_choose_eq (a + r + 1) (a + 1)]
      _ = (a + r + 2) * ((a + r + 1).choose (a + 1) * (a + 1)) := by ring
      _ = (a + r + 2) * ((a + r + 1) * B) := by
          rw [← Nat.add_one_mul_choose_eq (a + r) a]
      _ = (a + r + 2) * (a + r + 1) * B := by ring
  have hB3 : (a + 2) * (a + 1) * (r + 1) * (a + r + 3).choose (a + 2) =
      (a + r + 3) * (a + r + 2) * (a + r + 1) * B := by
    calc
      (a + 2) * (a + 1) * (r + 1) * (a + r + 3).choose (a + 2)
          = (a + 1) * (r + 1) * ((a + r + 3).choose (a + 2) * (a + 2)) := by ring
      _ = (a + 1) * (r + 1) * ((a + r + 3) * (a + r + 2).choose (a + 1)) := by
          rw [← Nat.add_one_mul_choose_eq (a + r + 2) (a + 1)]
      _ = (a + r + 3) * (r + 1) * ((a + r + 2).choose (a + 1) * (a + 1)) := by ring
      _ = (a + r + 3) * (r + 1) * ((a + r + 2) * (a + r + 1).choose a) := by
          rw [← Nat.add_one_mul_choose_eq (a + r + 1) a]
      _ = (a + r + 3) * (a + r + 2) * ((a + r + 1).choose a * (r + 1)) := by ring
      _ = (a + r + 3) * (a + r + 2) * ((a + r + 1) * B) := by rw [hB1]
      _ = (a + r + 3) * (a + r + 2) * (a + r + 1) * B := by ring
  have hzB1 : ((a + r + 1).choose a : ℤ) * ((r : ℤ) + 1) = ((a : ℤ) + r + 1) * (B : ℤ) := by
    exact_mod_cast hB1
  have hzB2 : ((a : ℤ) + 2) * ((a : ℤ) + 1) * ((a + r + 2).choose (a + 2) : ℤ) =
      ((a : ℤ) + r + 2) * ((a : ℤ) + r + 1) * (B : ℤ) := by
    exact_mod_cast hB2
  have hzB3 : ((a : ℤ) + 2) * ((a : ℤ) + 1) * ((r : ℤ) + 1) *
      ((a + r + 3).choose (a + 2) : ℤ) =
      ((a : ℤ) + r + 3) * ((a : ℤ) + r + 2) * ((a : ℤ) + r + 1) * (B : ℤ) := by
    exact_mod_cast hB3
  rw [hm_cast]
  calc
    ((a : ℤ) + 2) * ((a : ℤ) + 2 - 1) * ((r : ℤ) + 1) *
        (4 * (((a + r + 3).choose (a + 2) : ℤ) - ((a + r + 1).choose a : ℤ)) -
          (((a + r + 2).choose (a + 2) : ℤ) - (B : ℤ)))
        = 4 * (((a : ℤ) + 2) * ((a : ℤ) + 1) * ((r : ℤ) + 1) *
            ((a + r + 3).choose (a + 2) : ℤ)) -
          4 * ((a : ℤ) + 2) * ((a : ℤ) + 1) *
            (((a + r + 1).choose a : ℤ) * ((r : ℤ) + 1)) -
          ((r : ℤ) + 1) * (((a : ℤ) + 2) * ((a : ℤ) + 1) *
            ((a + r + 2).choose (a + 2) : ℤ)) +
          ((a : ℤ) + 2) * ((a : ℤ) + 1) * ((r : ℤ) + 1) * (B : ℤ) := by ring
    _ = 4 * (((a : ℤ) + r + 3) * ((a : ℤ) + r + 2) * ((a : ℤ) + r + 1) * (B : ℤ)) -
          4 * ((a : ℤ) + 2) * ((a : ℤ) + 1) * (((a : ℤ) + r + 1) * (B : ℤ)) -
          ((r : ℤ) + 1) * (((a : ℤ) + r + 2) * ((a : ℤ) + r + 1) * (B : ℤ)) +
          ((a : ℤ) + 2) * ((a : ℤ) + 1) * ((r : ℤ) + 1) * (B : ℤ) := by
        rw [hzB3, hzB1, hzB2]
    _ = (B : ℤ) *
          (3 * (r : ℤ) ^ 3 + 10 * ((a : ℤ) + 2) * (r : ℤ) ^ 2 +
            8 * ((a : ℤ) + 2) ^ 2 * (r : ℤ) + 2 * ((a : ℤ) + 2) * (r : ℤ) - 3 * (r : ℤ) +
            8 * ((a : ℤ) + 2) ^ 2 - 8 * ((a : ℤ) + 2)) := by ring

private lemma congFactorPoly_pos {m r : ℕ} (hm : 2 ≤ m) :
    0 < 3 * (r : ℤ) ^ 3 + 10 * (m : ℤ) * (r : ℤ) ^ 2 + 8 * (m : ℤ) ^ 2 * (r : ℤ) +
      2 * (m : ℤ) * (r : ℤ) - 3 * (r : ℤ) + 8 * (m : ℤ) ^ 2 - 8 * (m : ℤ) := by
  have : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have : (0 : ℤ) ≤ (r : ℤ) := Int.natCast_nonneg r
  have h1 : 0 ≤ 3 * (r : ℤ) ^ 3 := by positivity
  have h2 : 0 ≤ 10 * (m : ℤ) * (r : ℤ) ^ 2 := by positivity
  have h3 : 0 ≤ (8 * (m : ℤ) ^ 2 + 2 * (m : ℤ) - 3) * (r : ℤ) := by nlinarith
  have h4 : 0 < 8 * (m : ℤ) ^ 2 - 8 * (m : ℤ) := by nlinarith
  linarith

private lemma kGenLucasCongFactor_pos_all (m r : ℕ) : 0 < kGenLucasCongFactor m r := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · rcases eq_or_ne m 1 with rfl | hm1
    · simp only [kGenLucasCongFactor_one_left]
      omega
    · have hm2 : 2 ≤ m := by omega
      have hmul := mul_kGenLucasCongFactor_eq (r := r) hm2
      have hden : 0 < (m : ℤ) * ((m : ℤ) - 1) * ((r : ℤ) + 1) := by
        have : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm2
        have hr' : (0 : ℤ) ≤ (r : ℤ) := Int.natCast_nonneg r
        exact mul_pos (mul_pos (by omega) (by omega)) (by omega)
      have hchoose : 0 < ((m + r - 2).choose (m - 2) : ℤ) := by
        exact_mod_cast Nat.choose_pos (by omega : m - 2 ≤ m + r - 2)
      have hpoly := congFactorPoly_pos (r := r) hm2
      have hrhs : 0 < (m : ℤ) * ((m : ℤ) - 1) * ((r : ℤ) + 1) * kGenLucasCongFactor m r := by
        rw [hmul]
        exact mul_pos hchoose hpoly
      exact pos_of_mul_pos_right hrhs hden.le

/-- Strict positivity `0 < PaperLib.Int.kGenLucasCongFactor m r` whenever `m = 0` or `1 ≤ r`
(in fact unconditionally for all `m, r : ℕ`). -/
theorem kGenLucasCongFactor_pos {m r : ℕ} (hmr : m = 0 ∨ 1 ≤ r) :
    0 < kGenLucasCongFactor m r := by
  rcases hmr with rfl | _
  · simp
  · exact kGenLucasCongFactor_pos_all m r

/-- Unconditional nonvanishing `PaperLib.Int.kGenLucasCongFactor m r ≠ 0` for all `m, r : ℕ`. -/
theorem kGenLucasCongFactor_ne_zero (m r : ℕ) : kGenLucasCongFactor m r ≠ 0 :=
  (kGenLucasCongFactor_pos_all m r).ne'

/-- Kummer-type bound on the binomial factor appearing in
`PaperLib.Int.mul_kGenLucasCongFactor_eq`: for `2 ≤ m` and `3 ≤ r`,
`(2 : ℤ) ^ padicValInt 2 ((m + r - 2).choose (m - 2) : ℤ) ≤ m + r - 2`. -/
theorem two_pow_padicValInt_choose_le {m r : ℕ} (hm : 2 ≤ m) (hr : 3 ≤ r) :
    (2 : ℤ) ^ (padicValInt 2 ((m + r - 2).choose (m - 2) : ℤ)) ≤ (m : ℤ) + r - 2 := by
  have hpos : 0 < m + r - 2 := by omega
  have hnat : 2 ^ ((m + r - 2).choose (m - 2)).factorization 2 ≤ m + r - 2 :=
    Nat.pow_factorization_choose_le hpos
  have hfac : ((m + r - 2).choose (m - 2)).factorization 2 =
      padicValInt 2 ((m + r - 2).choose (m - 2) : ℤ) := by
    rw [padicValInt.of_nat, Nat.factorization_def _ Nat.prime_two]
  rw [← hfac]
  have hle : (2 : ℤ) ^ ((m + r - 2).choose (m - 2)).factorization 2 ≤ ((m + r - 2 : ℕ) : ℤ) := by
    exact_mod_cast hnat
  rwa [Nat.cast_sub (by omega : 2 ≤ m + r), Nat.cast_add, Nat.cast_ofNat] at hle

/-- Upper bound on the $2$-power dividing `PaperLib.Int.kGenLucasCongFactor m r` for `2 ≤ m` and
`3 ≤ r`, combining `PaperLib.Int.mul_kGenLucasCongFactor_eq` with Kummer's bound
`PaperLib.Int.two_pow_padicValInt_choose_le`:
`(2 : ℤ) ^ padicValInt 2 (kGenLucasCongFactor m r) ≤ 2 * (m + r) ^ 4`. -/
theorem two_pow_padicValInt_kGenLucasCongFactor_le {m r : ℕ} (hm : 2 ≤ m) (hr : 3 ≤ r) :
    (2 : ℤ) ^ (padicValInt 2 (kGenLucasCongFactor m r)) ≤ 2 * ((m : ℤ) + r) ^ 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set C : ℤ := ((m + r - 2).choose (m - 2) : ℤ)
  set P : ℤ := 3 * (r : ℤ) ^ 3 + 10 * (m : ℤ) * (r : ℤ) ^ 2 + 8 * (m : ℤ) ^ 2 * (r : ℤ) +
    2 * (m : ℤ) * (r : ℤ) - 3 * (r : ℤ) + 8 * (m : ℤ) ^ 2 - 8 * (m : ℤ)
  have hC_pos : 0 < C := by
    dsimp [C]
    exact_mod_cast Nat.choose_pos (by omega : m - 2 ≤ m + r - 2)
  have hP_pos : 0 < P := congFactorPoly_pos (r := r) hm
  have hm_ne : (m : ℤ) ≠ 0 := by omega
  have hm1_ne : (m : ℤ) - 1 ≠ 0 := by omega
  have hr1_ne : (r : ℤ) + 1 ≠ 0 := by omega
  have hF_ne : kGenLucasCongFactor m r ≠ 0 := kGenLucasCongFactor_ne_zero m r
  have hden_ne : (m : ℤ) * ((m : ℤ) - 1) * ((r : ℤ) + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hm_ne hm1_ne) hr1_ne
  have hmul := mul_kGenLucasCongFactor_eq (r := r) hm
  change (m : ℤ) * ((m : ℤ) - 1) * ((r : ℤ) + 1) * kGenLucasCongFactor m r = C * P at hmul
  have hlhs := padicValInt.mul (p := 2) hden_ne hF_ne
  have hrhs := padicValInt.mul (p := 2) hC_pos.ne' hP_pos.ne'
  rw [hmul, hrhs] at hlhs
  have heven : (2 : ℤ) ∣ (m : ℤ) * ((m : ℤ) - 1) := by
    obtain ⟨t, ht⟩ := Int.even_mul_pred_self (m : ℤ)
    exact ⟨t, by linarith⟩
  have hdvd_den : (2 : ℤ) ^ 1 ∣ (m : ℤ) * ((m : ℤ) - 1) * ((r : ℤ) + 1) := by
    rw [pow_one]
    exact heven.mul_right _
  have hv_den : 1 ≤ padicValInt 2 ((m : ℤ) * ((m : ℤ) - 1) * ((r : ℤ) + 1)) := by
    simpa [hden_ne] using (padicValInt_dvd_iff (p := 2) 1 _).mp hdvd_den
  have hv_le : padicValInt 2 (kGenLucasCongFactor m r) + 1 ≤
      padicValInt 2 C + padicValInt 2 P := by omega
  have h2C : (2 : ℤ) ^ padicValInt 2 C ≤ (m : ℤ) + r - 2 :=
    two_pow_padicValInt_choose_le hm hr
  have h2P : (2 : ℤ) ^ padicValInt 2 P ≤ P :=
    Int.le_of_dvd hP_pos (padicValInt_dvd P)
  have hP_le : P ≤ 4 * ((m : ℤ) + r) ^ 3 := by
    have : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    have : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
    have : 4 * ((m : ℤ) + r) ^ 3 - P =
        4 * (m : ℤ) ^ 2 * ((m : ℤ) - 2) + (4 * (m : ℤ) ^ 2 - 2 * (m : ℤ) + 3) * (r : ℤ) +
          2 * (m : ℤ) * (r : ℤ) ^ 2 + (r : ℤ) ^ 3 + 8 * (m : ℤ) := by
      dsimp [P]
      ring
    have h1 : 0 ≤ 4 * (m : ℤ) ^ 2 * ((m : ℤ) - 2) := by nlinarith
    have h2 : 0 ≤ (4 * (m : ℤ) ^ 2 - 2 * (m : ℤ) + 3) * (r : ℤ) := by nlinarith
    have h3 : 0 ≤ 2 * (m : ℤ) * (r : ℤ) ^ 2 + (r : ℤ) ^ 3 + 8 * (m : ℤ) := by positivity
    linarith
  have hpow_le : 2 * (2 : ℤ) ^ padicValInt 2 (kGenLucasCongFactor m r) ≤
      (2 : ℤ) ^ (padicValInt 2 C + padicValInt 2 P) := by
    rw [← pow_succ']
    exact pow_right_mono₀ (by norm_num : (1 : ℤ) ≤ 2) hv_le
  have hprod_le : (2 : ℤ) ^ (padicValInt 2 C + padicValInt 2 P) ≤
      ((m : ℤ) + r) * (4 * ((m : ℤ) + r) ^ 3) := by
    rw [pow_add]
    exact mul_le_mul (by omega) (h2P.trans hP_le) (by positivity) (by positivity)
  have : 2 * (2 : ℤ) ^ padicValInt 2 (kGenLucasCongFactor m r) ≤
      2 * (2 * ((m : ℤ) + r) ^ 4) := by
    linarith [show ((m : ℤ) + r) * (4 * ((m : ℤ) + r) ^ 3) = 2 * (2 * ((m : ℤ) + r) ^ 4) by ring]
  linarith

/-- Logarithmic upper bound `padicValInt 2 (kGenLucasCongFactor m r) ≤ Nat.log 2 (2 * (m + r) ^ 4)`
for `2 ≤ m` and `3 ≤ r`. -/
theorem padicValInt_kGenLucasCongFactor_le {m r : ℕ} (hm : 2 ≤ m) (hr : 3 ≤ r) :
    padicValInt 2 (kGenLucasCongFactor m r) ≤ Nat.log 2 (2 * (m + r) ^ 4) := by
  have hpow : 2 ^ padicValInt 2 (kGenLucasCongFactor m r) ≤ 2 * (m + r) ^ 4 := by
    exact_mod_cast two_pow_padicValInt_kGenLucasCongFactor_le hm hr
  exact Nat.le_log_of_pow_le (by omega) hpow

/-! ### Four-case 2-adic congruences for $L_{r + m(k+1)}^{(k)}$ -/

private lemma zpow_ge_mul_eq {a b : ℕ} (hab : a ≤ b) :
    ∃ q : ℤ, (2 : ℚ) ^ (b : ℤ) = ((2 : ℤ) ^ a : ℚ) * (q : ℚ) := by
  refine ⟨(2 : ℤ) ^ (b - a), ?_⟩
  rw [show (b : ℤ) = (a : ℤ) + ((b - a : ℕ) : ℤ) by omega, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0),
    zpow_natCast, zpow_natCast]
  push_cast
  ring

private lemma zpow_int_ge_mul_eq {a : ℕ} {e : ℤ} (hae : (a : ℤ) ≤ e) :
    ∃ q : ℤ, (2 : ℚ) ^ e = ((2 : ℤ) ^ a : ℚ) * (q : ℚ) := by
  obtain ⟨b, hb⟩ : ∃ b : ℕ, e = (b : ℤ) := ⟨e.toNat, by omega⟩
  rw [hb]
  exact zpow_ge_mul_eq (by omega)

private lemma sum_int_mul_zpow_factor {S : Finset ℕ} {c : ℕ → ℤ} {e : ℕ → ℤ} {a : ℕ}
    (he : ∀ j ∈ S, (a : ℤ) ≤ e j) :
    ∃ q : ℤ, ∑ j ∈ S, (c j : ℚ) * (2 : ℚ) ^ (e j) = ((2 : ℤ) ^ a : ℚ) * (q : ℚ) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert x S hx ih =>
    have hx_ge : (a : ℤ) ≤ e x := he x (Finset.mem_insert_self x S)
    have hS_ge : ∀ j ∈ S, (a : ℤ) ≤ e j := fun j hj ↦ he j (Finset.mem_insert_of_mem hj)
    obtain ⟨qx, hqx⟩ := zpow_int_ge_mul_eq hx_ge
    obtain ⟨qS, hqS⟩ := ih hS_ge
    refine ⟨c x * qx + qS, ?_⟩
    rw [Finset.sum_insert hx, hqx, hqS]
    push_cast
    ring

private lemma cooperHoward_div_succ {k r m : ℕ} (hk : 2 ≤ k) (hr : r ≤ k) :
    (r + m * (k + 1) + 1 + k) / (k + 1) - 1 = m := by
  have h1 : r + m * (k + 1) + 1 + k = (m + 1) * (k + 1) + r := by ring
  rw [h1, add_comm, Nat.add_mul_div_right _ _ (by omega),
    Nat.div_eq_of_lt (by omega : r < k + 1), zero_add, Nat.add_sub_cancel]

private lemma cooperHoward_div_self_of_pos {k r m : ℕ} (hk : 2 ≤ k) (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    (r + m * (k + 1) + k) / (k + 1) - 1 = m := by
  have h1 : r + m * (k + 1) + k = (m + 1) * (k + 1) + (r - 1) := by
    zify [hr1]
    ring
  rw [h1, add_comm, Nat.add_mul_div_right _ _ (by omega),
    Nat.div_eq_of_lt (by omega : r - 1 < k + 1), zero_add, Nat.add_sub_cancel]

private lemma cooperHoward_div_self_of_zero {k m : ℕ} (hk : 2 ≤ k) :
    (0 + m * (k + 1) + k) / (k + 1) - 1 = m - 1 := by
  rw [zero_add, add_comm, Nat.add_mul_div_right _ _ (by omega),
    Nat.div_eq_of_lt (by omega : k < k + 1), zero_add]

private lemma kGenLucas_cooperHoward_split_tail {k r m : ℕ} (hk : 2 ≤ k) (hr : r ≤ k)
    (hm : 1 ≤ m) :
    ∃ q : ℤ, ((kGenLucas k (r + m * (k + 1)) : ℤ) : ℚ) =
      ((2 : ℤ) ^ (k + r - 2) * q : ℤ) +
        (4 * (cooperHowardCoeff k (r + m * (k + 1) + 1) m : ℚ) -
          (if r = 0 then (0 : ℚ) else (cooperHowardCoeff k (r + m * (k + 1)) m : ℚ))) *
          (2 : ℚ) ^ ((r : ℤ) - 2) := by
  set n := r + m * (k + 1)
  have hn : 2 ≤ n := by
    dsimp [n]
    nlinarith
  have hn_cast : (r : ℤ) + (m : ℤ) * ((k : ℤ) + 1) = (n : ℤ) := by
    simp [n]
  have hk_cast : ((k + r - 2 : ℕ) : ℤ) = (k : ℤ) + (r : ℤ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_add]
    push_cast
    rfl
  have hco := kGenLucas_eq_cooperHoward hk hn
  have hdiv1 : (n + 1 + k) / (k + 1) - 1 = m := cooperHoward_div_succ hk hr
  have hIcc : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hm_not_mem : m ∉ Finset.Icc 1 (m - 1) := by
    simp only [Finset.mem_Icc]
    omega
  have hlead_ge : ((k + r - 2 : ℕ) : ℤ) ≤ (n : ℤ) - 2 := by
    rw [hk_cast]
    dsimp [n]
    have : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    have : (2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
    have : (0 : ℤ) ≤ (r : ℤ) := Int.natCast_nonneg r
    nlinarith
  obtain ⟨q0, hq0⟩ := zpow_int_ge_mul_eq hlead_ge
  have hexp_ge : ∀ j ∈ Finset.Icc 1 (m - 1),
      ((k + r - 2 : ℕ) : ℤ) ≤ (n : ℤ) - (j : ℤ) * ((k : ℤ) + 1) - 2 := by
    intro j hj
    rw [hk_cast]
    have hj_mem := Finset.mem_Icc.mp hj
    have hj_le : (j : ℤ) + 1 ≤ (m : ℤ) := by exact_mod_cast (by omega : j + 1 ≤ m)
    have : (2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
    dsimp [n]
    nlinarith
  obtain ⟨q1, hq1⟩ := sum_int_mul_zpow_factor (S := Finset.Icc 1 (m - 1))
    (c := fun j ↦ 4 * cooperHowardCoeff k (n + 1) j)
    (e := fun j ↦ (n : ℤ) - (j : ℤ) * ((k : ℤ) + 1) - 2) hexp_ge
  obtain ⟨q2, hq2⟩ := sum_int_mul_zpow_factor (S := Finset.Icc 1 (m - 1))
    (c := fun j ↦ cooperHowardCoeff k n j)
    (e := fun j ↦ (n : ℤ) - (j : ℤ) * ((k : ℤ) + 1) - 2) hexp_ge
  have hm_exp : (n : ℤ) - (m : ℤ) * ((k : ℤ) + 1) - 2 = (r : ℤ) - 2 := by
    dsimp [n]
    ring
  rw [hdiv1, hIcc, Finset.sum_insert hm_not_mem] at hco
  have hsum1 :
      ∑ j ∈ Finset.Icc 1 (m - 1),
          4 * (cooperHowardCoeff k (n + 1) j : ℚ) *
            (2 : ℚ) ^ ((n : ℤ) - (j : ℤ) * ((k : ℤ) + 1) - 2) =
        ((2 : ℤ) ^ (k + r - 2) : ℚ) * (q1 : ℚ) := by
    rw [← hq1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    ring
  by_cases hr0 : r = 0
  · have hdiv2 : (n + k) / (k + 1) - 1 = m - 1 := by
      dsimp [n]
      rw [hr0]
      exact cooperHoward_div_self_of_zero hk
    rw [hdiv2] at hco
    have hsum2 :
        ∑ j ∈ Finset.Icc 1 (m - 1),
            (cooperHowardCoeff k n j : ℚ) *
              (2 : ℚ) ^ ((n : ℤ) - (j : ℤ) * ((k : ℤ) + 1) - 2) =
          ((2 : ℤ) ^ (k + r - 2) : ℚ) * (q2 : ℚ) := hq2
    refine ⟨3 * q0 + q1 - q2, ?_⟩
    rw [hn_cast, hco, hq0, hsum1, hsum2, hm_exp]
    simp only [hr0, ↓reduceIte, sub_zero]
    push_cast
    ring
  · have hr1 : 1 ≤ r := by omega
    have hdiv2 : (n + k) / (k + 1) - 1 = m := by
      dsimp [n]
      exact cooperHoward_div_self_of_pos hk hr1 hr
    rw [hdiv2, hIcc, Finset.sum_insert hm_not_mem] at hco
    have hsum2 :
        ∑ j ∈ Finset.Icc 1 (m - 1),
            (cooperHowardCoeff k n j : ℚ) *
              (2 : ℚ) ^ ((n : ℤ) - (j : ℤ) * ((k : ℤ) + 1) - 2) =
          ((2 : ℤ) ^ (k + r - 2) : ℚ) * (q2 : ℚ) := hq2
    refine ⟨3 * q0 + q1 - q2, ?_⟩
    rw [hn_cast, hco, hq0, hsum1, hsum2, hm_exp]
    simp only [hr0, ↓reduceIte]
    push_cast
    ring

private lemma cooperHowardCoeff_succ_step_zero {k m : ℕ} (hm : 1 ≤ m) :
    cooperHowardCoeff k (m * (k + 1) + 1) m = 2 * (-1 : ℤ) ^ m := by
  rw [cooperHowardCoeff_def]
  have h1 : ((m * (k + 1) + 1 : ℕ) : ℤ) - (m : ℤ) * (k : ℤ) = (m : ℤ) + 1 := by
    push_cast; ring
  rw [h1, show (m : ℤ) + 1 - 2 = (m : ℤ) - 1 by ring]
  rcases eq_or_ne m 1 with rfl | hm1
  · simp only [Nat.cast_one]
    rw [zchoose_of_neg_right (by norm_num : (1 : ℤ) - 2 < 0),
      zchoose_one_right (by omega : 0 ≤ (1 : ℤ) + 1)]
    norm_num
  · have hm2 : 2 ≤ m := by omega
    rw [show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
      zchoose_natCast (m + 1) m, Nat.choose_succ_self_right,
      show (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) by omega,
      show (m : ℤ) - 2 = ((m - 2 : ℕ) : ℤ) by omega,
      zchoose_natCast (m - 1) (m - 2),
      show m - 1 = (m - 2) + 1 by omega, Nat.choose_succ_self_right]
    push_cast
    rw [Nat.cast_sub hm2]
    push_cast
    ring

private lemma cooperHowardCoeff_succ_step_one {k m : ℕ} (hm : 1 ≤ m) :
    cooperHowardCoeff k (1 + m * (k + 1) + 1) m = (2 * (m : ℤ) + 1) * (-1 : ℤ) ^ m := by
  rw [cooperHowardCoeff_def]
  have h1 : ((1 + m * (k + 1) + 1 : ℕ) : ℤ) - (m : ℤ) * (k : ℤ) = (m : ℤ) + 2 := by
    push_cast; ring
  rw [h1, show (m : ℤ) + 2 - 2 = (m : ℤ) by ring]
  rcases eq_or_ne m 1 with rfl | hm1
  · simp only [Nat.cast_one]
    rw [zchoose_of_neg_right (by norm_num : (1 : ℤ) - 2 < 0),
      zchoose_one_right (by omega : 0 ≤ (1 : ℤ) + 2)]
    norm_num
  · have hm2 : 2 ≤ m := by omega
    rw [show (m : ℤ) + 2 = ((m + 2 : ℕ) : ℤ) by push_cast; ring, zchoose_natCast (m + 2) m,
      show (m : ℤ) - 2 = ((m - 2 : ℕ) : ℤ) by omega,
      zchoose_natCast m (m - 2)]
    have hch1 : (m + 2).choose m = (m + 2).choose 2 := by
      refine Nat.choose_symm_of_eq_add ?_
      omega
    have hch2 : m.choose (m - 2) = m.choose 2 := by
      refine Nat.choose_symm_of_eq_add ?_
      omega
    rw [hch1, hch2]
    have hd1 : 2 ∣ (m + 2) * (m + 1) := by
      obtain ⟨t, ht⟩ := Nat.even_mul_succ_self (m + 1)
      exact ⟨t, by linarith⟩
    have hd2 : 2 ∣ m * (m - 1) := by
      obtain ⟨t, ht⟩ := Nat.even_mul_pred_self m
      exact ⟨t, by linarith⟩
    have heq1 : (2 : ℤ) * (((m + 2).choose 2 : ℕ) : ℤ) = ((m : ℤ) + 2) * ((m : ℤ) + 1) := by
      rw [Nat.choose_two_right, show m + 2 - 1 = m + 1 by omega]
      exact_mod_cast Nat.mul_div_cancel' hd1
    have heq2 : (2 : ℤ) * ((m.choose 2 : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
      rw [Nat.choose_two_right]
      have hz : (2 : ℤ) * ((m * (m - 1) / 2 : ℕ) : ℤ) = (m : ℤ) * ((m - 1 : ℕ) : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' hd2
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at hz
    have hdiff : (((m + 2).choose 2 : ℕ) : ℤ) - ((m.choose 2 : ℕ) : ℤ) = 2 * (m : ℤ) + 1 := by
      linarith
    rw [hdiff]
    ring

private lemma cooperHowardCoeff_succ_step_two {k m : ℕ} (hm : 1 ≤ m) :
    cooperHowardCoeff k (2 + m * (k + 1) + 1) m = ((m : ℤ) + 1) ^ 2 * (-1 : ℤ) ^ m := by
  rw [cooperHowardCoeff_def]
  have h1 : ((2 + m * (k + 1) + 1 : ℕ) : ℤ) - (m : ℤ) * (k : ℤ) = (m : ℤ) + 3 := by
    push_cast; ring
  rw [h1, show (m : ℤ) + 3 - 2 = (m : ℤ) + 1 by ring]
  rcases eq_or_ne m 1 with rfl | hm1
  · simp only [Nat.cast_one]
    rw [zchoose_of_neg_right (by norm_num : (1 : ℤ) - 2 < 0),
      zchoose_one_right (by omega : 0 ≤ (1 : ℤ) + 3)]
    norm_num
  · have hm2 : 2 ≤ m := by omega
    rw [show (m : ℤ) + 3 = ((m + 3 : ℕ) : ℤ) by push_cast; ring, zchoose_natCast (m + 3) m,
      show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
      show (m : ℤ) - 2 = ((m - 2 : ℕ) : ℤ) by omega,
      zchoose_natCast (m + 1) (m - 2)]
    have hch1 : (m + 3).choose m = (m + 3).choose 3 :=
      Nat.choose_symm_of_eq_add rfl
    have hch2 : (m + 1).choose (m - 2) = (m + 1).choose 3 := by
      refine Nat.choose_symm_of_eq_add ?_
      omega
    rw [hch1, hch2]
    have hmul3 (x : ℕ) : 6 * (x + 3).choose 3 = (x + 3) * (x + 2) * (x + 1) := by
      have := Nat.descFactorial_eq_factorial_mul_choose (x + 3) 3
      have hd : (x + 3).descFactorial 3 = (x + 3) * (x + 2) * (x + 1) := by
        simp [Nat.descFactorial_succ]
        ring
      rw [hd, show Nat.factorial 3 = 6 by decide] at this
      linarith
    have heq1 : (6 : ℤ) * ((m + 3).choose 3 : ℤ) =
        ((m : ℤ) + 3) * ((m : ℤ) + 2) * ((m : ℤ) + 1) := by
      exact_mod_cast hmul3 m
    have heq2 : (6 : ℤ) * ((m + 1).choose 3 : ℤ) =
        ((m : ℤ) + 1) * (m : ℤ) * ((m : ℤ) - 1) := by
      have h := hmul3 (m - 2)
      have hm_eq : m - 2 + 3 = m + 1 := by omega
      have hm_eq2 : m - 2 + 2 = m := by omega
      have hm_eq1 : m - 2 + 1 = m - 1 := by omega
      rw [hm_eq, hm_eq2, hm_eq1] at h
      have h' : (6 : ℤ) * ((m + 1).choose 3 : ℤ) =
          ((m + 1 : ℕ) : ℤ) * (m : ℤ) * ((m - 1 : ℕ) : ℤ) := by exact_mod_cast h
      rw [Nat.cast_sub (by omega), Nat.cast_one] at h'
      push_cast at h'
      exact h'
    have hdiff : ((m + 3).choose 3 : ℤ) - ((m + 1).choose 3 : ℤ) = ((m : ℤ) + 1) ^ 2 := by
      linarith
    rw [hdiff]
    push_cast
    ring

/-- Case $r = 0$ of the $2$-adic congruence for $L_{r + m(k+1)}^{(k)}$ ($k \ge 2$):
$L_{m(k+1)}^{(k)} \equiv 2 (-1)^m \pmod{2^{k-2}}$. -/
theorem kGenLucas_modEq_of_r_eq_zero {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    kGenLucas k (m * (k + 1) : ℕ) ≡ 2 * (-1 : ℤ) ^ m [ZMOD (2 : ℤ) ^ (k - 2)] := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [hk]
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    obtain ⟨q, hq⟩ := kGenLucas_cooperHoward_split_tail (r := 0) hk (Nat.zero_le k) hm
    simp only [zero_add, ↓reduceIte, sub_zero, Nat.cast_zero, zero_sub] at hq
    have hcoeff : cooperHowardCoeff k (m * (k + 1) + 1) m = 2 * (-1 : ℤ) ^ m :=
      cooperHowardCoeff_succ_step_zero hm
    rw [hcoeff] at hq
    have hterm : 4 * ((2 * (-1 : ℤ) ^ m : ℤ) : ℚ) * (2 : ℚ) ^ (-2 : ℤ) =
        ((2 * (-1 : ℤ) ^ m : ℤ) : ℚ) := by
      rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast]
      push_cast
      ring
    rw [hterm] at hq
    have hint : kGenLucas k (m * (k + 1) : ℕ) =
        (2 : ℤ) ^ (k - 2) * q + 2 * (-1 : ℤ) ^ m := by
      exact_mod_cast hq
    rw [Int.modEq_iff_dvd]
    exact ⟨-q, by linarith⟩

/-- Case $r = 1$ of the $2$-adic congruence for $L_{r + m(k+1)}^{(k)}$ ($k \ge 2$):
$L_{1 + m(k+1)}^{(k)} \equiv (4m + 1)(-1)^m \pmod{2^{k-1}}$. -/
theorem kGenLucas_modEq_of_r_eq_one {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    kGenLucas k (1 + m * (k + 1) : ℕ) ≡
      (4 * (m : ℤ) + 1) * (-1 : ℤ) ^ m [ZMOD (2 : ℤ) ^ (k - 1)] := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [hk]
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    obtain ⟨q, hq⟩ := kGenLucas_cooperHoward_split_tail (r := 1) hk (by omega : 1 ≤ k) hm
    simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Nat.cast_one,
      show (1 : ℤ) - 2 = -1 by ring, show k + 1 - 2 = k - 1 by omega] at hq
    have hc1 := cooperHowardCoeff_succ_step_one (k := k) hm
    have hc2 : cooperHowardCoeff k (1 + m * (k + 1)) m = 2 * (-1 : ℤ) ^ m := by
      simpa [add_comm 1 (m * (k + 1))] using cooperHowardCoeff_succ_step_zero (k := k) hm
    rw [hc1, hc2] at hq
    have hterm :
        (4 * (((2 * (m : ℤ) + 1) * (-1 : ℤ) ^ m : ℤ) : ℚ) -
            ((2 * (-1 : ℤ) ^ m : ℤ) : ℚ)) * (2 : ℚ) ^ (-1 : ℤ) =
          (((4 * (m : ℤ) + 1) * (-1 : ℤ) ^ m : ℤ) : ℚ) := by
      rw [zpow_neg_one]
      push_cast
      ring
    rw [hterm] at hq
    have hint : kGenLucas k (1 + m * (k + 1) : ℕ) =
        (2 : ℤ) ^ (k - 1) * q + (4 * (m : ℤ) + 1) * (-1 : ℤ) ^ m := by
      exact_mod_cast hq
    rw [Int.modEq_iff_dvd]
    exact ⟨-q, by linarith⟩

/-- Case $r = 2$ of the $2$-adic congruence for $L_{r + m(k+1)}^{(k)}$ ($k \ge 2$):
$L_{2 + m(k+1)}^{(k)} \equiv (4m^2 + 6m + 3)(-1)^m \pmod{2^k}$. -/
theorem kGenLucas_modEq_of_r_eq_two {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    kGenLucas k (2 + m * (k + 1) : ℕ) ≡
      (4 * (m : ℤ) ^ 2 + 6 * (m : ℤ) + 3) * (-1 : ℤ) ^ m [ZMOD (2 : ℤ) ^ k] := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [hk]
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    obtain ⟨q, hq⟩ := kGenLucas_cooperHoward_split_tail (r := 2) hk hk hm
    simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte] at hq
    have hexp : ((2 : ℕ) : ℤ) - 2 = 0 := by norm_num
    have hk2 : k + 2 - 2 = k := by omega
    rw [hexp, hk2, zpow_zero, mul_one] at hq
    have hc1 := cooperHowardCoeff_succ_step_two (k := k) hm
    have hc2 : cooperHowardCoeff k (2 + m * (k + 1)) m = (2 * (m : ℤ) + 1) * (-1 : ℤ) ^ m := by
      simpa [show 1 + m * (k + 1) + 1 = 2 + m * (k + 1) by ring] using
        cooperHowardCoeff_succ_step_one (k := k) hm
    rw [hc1, hc2] at hq
    have hterm :
        4 * ((((m : ℤ) + 1) ^ 2 * (-1 : ℤ) ^ m : ℤ) : ℚ) -
            (((2 * (m : ℤ) + 1) * (-1 : ℤ) ^ m : ℤ) : ℚ) =
          (((4 * (m : ℤ) ^ 2 + 6 * (m : ℤ) + 3) * (-1 : ℤ) ^ m : ℤ) : ℚ) := by
      push_cast
      ring
    rw [hterm] at hq
    have hint : kGenLucas k (2 + m * (k + 1) : ℕ) =
        (2 : ℤ) ^ k * q + (4 * (m : ℤ) ^ 2 + 6 * (m : ℤ) + 3) * (-1 : ℤ) ^ m := by
      exact_mod_cast hq
    rw [Int.modEq_iff_dvd]
    exact ⟨-q, by linarith⟩

/-- Case $3 \le r \le k$ of the $2$-adic congruence for $L_{r + m(k+1)}^{(k)}$ ($k \ge 2$):
$L_{r + m(k+1)}^{(k)} \equiv (-1)^m 2^{r-2} C_{m,r} \pmod{2^{k+r-2}}$. -/
theorem kGenLucas_modEq_of_three_le_r {k r : ℕ} (hk : 2 ≤ k) (hr3 : 3 ≤ r) (hrk : r ≤ k)
    (m : ℕ) :
    kGenLucas k (r + m * (k + 1) : ℕ) ≡
      (-1 : ℤ) ^ m * (2 : ℤ) ^ (r - 2) * kGenLucasCongFactor m r [ZMOD (2 : ℤ) ^ (k + r - 2)] := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [zero_mul, add_zero, pow_zero, one_mul, kGenLucasCongFactor_zero_left]
    rw [kGenLucas_eq_three_mul_two_pow hk (by omega) hrk, mul_comm]
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    obtain ⟨q, hq⟩ := kGenLucas_cooperHoward_split_tail (r := r) hk hrk hm
    simp only [show r ≠ 0 by omega, ↓reduceIte] at hq
    have hc1 : ((r + m * (k + 1) + 1 : ℕ) : ℤ) - (m : ℤ) * (k : ℤ) = (m : ℤ) + r + 1 := by
      push_cast; ring
    have hc2 : ((r + m * (k + 1) : ℕ) : ℤ) - (m : ℤ) * (k : ℤ) = (m : ℤ) + r := by
      push_cast; ring
    have hfac : 4 * cooperHowardCoeff k (r + m * (k + 1) + 1) m -
        cooperHowardCoeff k (r + m * (k + 1)) m = (-1 : ℤ) ^ m * kGenLucasCongFactor m r := by
      rw [cooperHowardCoeff_def, cooperHowardCoeff_def, kGenLucasCongFactor_def, hc1, hc2]
      rw [show (m : ℤ) + r + 1 - 2 = (m : ℤ) + r - 1 by ring]
      ring
    have hq_fac :
        (4 * (cooperHowardCoeff k (r + m * (k + 1) + 1) m : ℚ) -
            (cooperHowardCoeff k (r + m * (k + 1)) m : ℚ)) * (2 : ℚ) ^ ((r : ℤ) - 2) =
          (((-1 : ℤ) ^ m * (2 : ℤ) ^ (r - 2) * kGenLucasCongFactor m r : ℤ) : ℚ) := by
      have : ((4 * cooperHowardCoeff k (r + m * (k + 1) + 1) m -
          cooperHowardCoeff k (r + m * (k + 1)) m : ℤ) : ℚ) =
          (((-1 : ℤ) ^ m * kGenLucasCongFactor m r : ℤ) : ℚ) := by
        exact_mod_cast hfac
      rw [show (r : ℤ) - 2 = ((r - 2 : ℕ) : ℤ) by omega, zpow_natCast]
      calc
        (4 * (cooperHowardCoeff k (r + m * (k + 1) + 1) m : ℚ) -
            (cooperHowardCoeff k (r + m * (k + 1)) m : ℚ)) * (2 : ℚ) ^ (r - 2)
            = ((4 * cooperHowardCoeff k (r + m * (k + 1) + 1) m -
                cooperHowardCoeff k (r + m * (k + 1)) m : ℤ) : ℚ) * (2 : ℚ) ^ (r - 2) := by
              push_cast; rfl
        _ = (((-1 : ℤ) ^ m * kGenLucasCongFactor m r : ℤ) : ℚ) * (2 : ℚ) ^ (r - 2) := by
              rw [this]
        _ = (((-1 : ℤ) ^ m * (2 : ℤ) ^ (r - 2) * kGenLucasCongFactor m r : ℤ) : ℚ) := by
              push_cast; ring
    rw [hq_fac] at hq
    have hint : kGenLucas k (r + m * (k + 1) : ℕ) =
        (2 : ℤ) ^ (k + r - 2) * q + (-1 : ℤ) ^ m * (2 : ℤ) ^ (r - 2) * kGenLucasCongFactor m r := by
      exact_mod_cast hq
    rw [Int.modEq_iff_dvd]
    exact ⟨-q, by linarith⟩

/-! ### Valuation corollaries and concrete witnesses at `k = 3, 4` -/

private lemma padicValInt_eq_of_modEq {a b : ℤ} {M v : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hmod : a ≡ b [ZMOD (2 : ℤ) ^ M]) (hv_lt : v < M) (hvb : padicValInt 2 b = v) :
    padicValInt 2 a = v := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : (2 : ℤ) ^ v ∣ b := by
    rw [← hvb]
    exact padicValInt_dvd b
  have h2 : ¬ (2 : ℤ) ^ (v + 1) ∣ b := by
    intro hd
    have hle : v + 1 ≤ padicValInt 2 b := by
      simpa [hb] using (padicValInt_dvd_iff (p := 2) (v + 1) b).mp hd
    omega
  rw [Int.modEq_iff_dvd] at hmod
  have hM1 : (2 : ℤ) ^ v ∣ (2 : ℤ) ^ M := pow_dvd_pow (2 : ℤ) (by omega)
  have hM2 : (2 : ℤ) ^ (v + 1) ∣ (2 : ℤ) ^ M := pow_dvd_pow (2 : ℤ) (by omega)
  have ha1 : (2 : ℤ) ^ v ∣ a := by
    have := dvd_sub h1 (dvd_trans hM1 hmod)
    simpa [sub_sub_cancel] using this
  have ha2 : ¬ (2 : ℤ) ^ (v + 1) ∣ a := by
    intro hd
    apply h2
    have := dvd_add (dvd_trans hM2 hmod) hd
    simpa using this
  have hle : v ≤ padicValInt 2 a := by
    simpa [ha] using (padicValInt_dvd_iff (p := 2) v a).mp ha1
  have hlt : ¬ v + 1 ≤ padicValInt 2 a := by
    intro hle1
    exact ha2 ((padicValInt_dvd_iff (p := 2) (v + 1) a).mpr (Or.inr hle1))
  omega

/-- Exact $2$-adic valuation `padicValInt 2 (kGenLucas k (m * (k + 1))) = 1` for all `4 ≤ k`
and `m : ℕ`. -/
theorem padicValInt_kGenLucas_of_r_eq_zero {k : ℕ} (hk : 4 ≤ k) (m : ℕ) :
    padicValInt 2 (kGenLucas k (m * (k + 1) : ℕ)) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ha : kGenLucas k (m * (k + 1) : ℕ) ≠ 0 :=
    (kGenLucas_pos (by omega) (by positivity)).ne'
  have hb : 2 * (-1 : ℤ) ^ m ≠ 0 := by
    rcases neg_one_pow_eq_or ℤ m with h | h <;> rw [h] <;> norm_num
  have hvb : padicValInt 2 (2 * (-1 : ℤ) ^ m) = 1 := by
    rcases neg_one_pow_eq_or ℤ m with h | h <;> rw [h]
    · simpa using padicValInt_self (p := 2)
    · simp only [mul_neg, mul_one, padicValInt, Int.natAbs_neg]
      simp
  exact padicValInt_eq_of_modEq ha hb (kGenLucas_modEq_of_r_eq_zero (by omega) m)
    (by omega : 1 < k - 2) hvb

/-- Exact $2$-adic valuation formula
`padicValInt 2 (kGenLucas k (r + m * (k + 1))) = r - 2 + padicValInt 2 (kGenLucasCongFactor m r)`
whenever `2 ≤ k`, `3 ≤ r ≤ k`, and `padicValInt 2 (kGenLucasCongFactor m r) < k`. -/
theorem padicValInt_kGenLucas_of_three_le_r {k r m : ℕ} (hk : 2 ≤ k) (hr3 : 3 ≤ r) (hrk : r ≤ k)
    (hv : padicValInt 2 (kGenLucasCongFactor m r) < k) :
    padicValInt 2 (kGenLucas k (r + m * (k + 1) : ℕ)) =
      (r - 2) + padicValInt 2 (kGenLucasCongFactor m r) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ha : kGenLucas k (r + m * (k + 1) : ℕ) ≠ 0 :=
    (kGenLucas_pos hk (by positivity)).ne'
  have hF : kGenLucasCongFactor m r ≠ 0 := kGenLucasCongFactor_ne_zero m r
  have hb : (-1 : ℤ) ^ m * (2 : ℤ) ^ (r - 2) * kGenLucasCongFactor m r ≠ 0 := by
    have hs : (-1 : ℤ) ^ m ≠ 0 := by
      rcases neg_one_pow_eq_or ℤ m with h | h <;> rw [h] <;> norm_num
    exact mul_ne_zero (mul_ne_zero hs (pow_ne_zero _ (by norm_num))) hF
  have hvb : padicValInt 2 ((-1 : ℤ) ^ m * (2 : ℤ) ^ (r - 2) * kGenLucasCongFactor m r) =
      (r - 2) + padicValInt 2 (kGenLucasCongFactor m r) := by
    have hs : (-1 : ℤ) ^ m ≠ 0 := by
      rcases neg_one_pow_eq_or ℤ m with h | h <;> rw [h] <;> norm_num
    have hpow_ne : (2 : ℤ) ^ (r - 2) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [padicValInt.mul (mul_ne_zero hs hpow_ne) hF, padicValInt.mul hs hpow_ne]
    have hvs : padicValInt 2 ((-1 : ℤ) ^ m) = 0 := by
      rcases neg_one_pow_eq_or ℤ m with h | h <;> rw [h] <;> simp
    have hvp : padicValInt 2 ((2 : ℤ) ^ (r - 2)) = r - 2 := by
      rw [show (2 : ℤ) ^ (r - 2) = ((2 ^ (r - 2) : ℕ) : ℤ) by push_cast; rfl,
        padicValInt.of_nat, Nat.multiplicity_prime_pow]
    rw [hvs, hvp, zero_add]
  exact padicValInt_eq_of_modEq ha hb (kGenLucas_modEq_of_three_le_r hk hr3 hrk m)
    (by omega : (r - 2) + padicValInt 2 (kGenLucasCongFactor m r) < k + r - 2) hvb

/-- Concrete $r = 0$ witness at `k = 3, m = 2`: `L_8^{(3)} = 118 ≡ 2 [ZMOD 2]`. -/
theorem kGenLucas_three_eight_modEq :
    kGenLucas 3 (2 * (3 + 1) : ℕ) ≡ 2 * (-1 : ℤ) ^ 2 [ZMOD (2 : ℤ) ^ (3 - 2)] :=
  kGenLucas_modEq_of_r_eq_zero (k := 3) (by omega) 2

/-- Concrete $r = 1$ witness at `k = 3, m = 2`: `L_9^{(3)} = 217 ≡ 9 [ZMOD 4]`. -/
theorem kGenLucas_three_nine_modEq :
    kGenLucas 3 (1 + 2 * (3 + 1) : ℕ) ≡
      (4 * (2 : ℤ) + 1) * (-1 : ℤ) ^ 2 [ZMOD (2 : ℤ) ^ (3 - 1)] :=
  kGenLucas_modEq_of_r_eq_one (k := 3) (by omega) 2

/-- Concrete $r = 2$ witness at `k = 3, m = 2`: `L_{10}^{(3)} = 399 ≡ 31 [ZMOD 8]`. -/
theorem kGenLucas_three_ten_modEq :
    kGenLucas 3 (2 + 2 * (3 + 1) : ℕ) ≡
      (4 * (2 : ℤ) ^ 2 + 6 * (2 : ℤ) + 3) * (-1 : ℤ) ^ 2 [ZMOD (2 : ℤ) ^ 3] :=
  kGenLucas_modEq_of_r_eq_two (k := 3) (by omega) 2

/-- Concrete $r = 3$ witness at `k = 3, m = 2`: `L_{11}^{(3)} = 734 ≡ 94 [ZMOD 16]`. -/
theorem kGenLucas_three_eleven_modEq :
    kGenLucas 3 (3 + 2 * (3 + 1) : ℕ) ≡
      (-1 : ℤ) ^ 2 * (2 : ℤ) ^ (3 - 2) * kGenLucasCongFactor 2 3
        [ZMOD (2 : ℤ) ^ (3 + 3 - 2)] :=
  kGenLucas_modEq_of_three_le_r (k := 3) (r := 3) (by omega) le_rfl le_rfl 2

/-- Concrete $r = 4$ witness at `k = 4, m = 1`: `L_9^{(4)} = 308 ≡ -76 [ZMOD 64]`. -/
theorem kGenLucas_four_nine_modEq :
    kGenLucas 4 (4 + 1 * (4 + 1) : ℕ) ≡
      (-1 : ℤ) ^ 1 * (2 : ℤ) ^ (4 - 2) * kGenLucasCongFactor 1 4
        [ZMOD (2 : ℤ) ^ (4 + 4 - 2)] :=
  kGenLucas_modEq_of_three_le_r (k := 4) (r := 4) (by omega) (by omega) le_rfl 1

end PaperLib.Int
