module

public import PaperLib.NumberTheory.Sieve.Kloosterman

import PaperLib.NumberTheory.Kloosterman.PrimePowerBound
import PaperLib.NumberTheory.Kloosterman.WeilBound.SharpBound

/-!
# Estermann's Composite-Modulus Kloosterman Bound

This module establishes Estermann's universal composite-modulus Kloosterman bound via coprime
Chinese-remainder factorization (`Int.kloostermanSum_mul_of_coprime`), unit-scaling invariance and
multiplicativity of the three-term greatest common divisor $\gcd(a, b, c)$, and induction across
coprime prime-power factorizations on top of `PrimePowerBound` and `WeilBound`:

- **Three-term gcd invariance and multiplicativity**:
  `Nat.gcd_intGcd_mul_coprime_left_eq`, `Nat.gcd_intGcd_mul_coprime_sq_right_eq`,
  `Nat.gcd_intGcd_mul_of_modEq`, and `Nat.gcd_intGcd_mul_of_coprime`.
- **Refined universal composite Kloosterman bound**:
  `Int.norm_kloostermanSum_le_dyadic_two_pow_primeFactors`, showing
  $\Vert S(a, b; c) \Vert \le \sqrt{2}^{\mathbf{1}_{32 \mid c}}\,2^{\omega(c)}$
  $\times \sqrt{\gcd(a, b, c)}\sqrt{c}$
  for every $c \ge 1$ and $a, b \in \mathbb{Z}$.
- **Sharper $32 \nmid c$ / odd-modulus bound and Estermann's divisor-count bound**:
  `Int.norm_kloostermanSum_le_two_pow_primeFactors_of_not_dvd`,
  `Int.norm_kloostermanSum_le_two_pow_primeFactors_of_odd`, and
  `Int.norm_kloostermanSum_le_card_divisors`
  ($\Vert S(a, b; c) \Vert \le \tau(c)\sqrt{\gcd(a, b, c)}\sqrt{c}$).
- **Sharpness of the dyadic obstruction**:
  `Int.not_forall_norm_kloostermanSum_le_two_pow_primeFactors` witnessed at $(64, 1, 9)$.

## Main declarations

- `Nat.gcd_intGcd_mul_coprime_left_eq`, `Nat.gcd_intGcd_mul_coprime_sq_right_eq`,
  `Nat.gcd_intGcd_mul_of_modEq`, `Nat.gcd_intGcd_mul_of_coprime`
- `Int.norm_kloostermanSum_le_dyadic_two_pow_primeFactors`,
  `Int.norm_kloostermanSum_le_two_pow_primeFactors_of_not_dvd`,
  `Int.norm_kloostermanSum_le_two_pow_primeFactors_of_odd`,
  `Int.norm_kloostermanSum_le_card_divisors`
- `Int.not_forall_norm_kloostermanSum_le_two_pow_primeFactors`

## References

* Dimitrios Chatzakos, Gergely Harcos, Ikuya Kaneko, *The Prime Geodesic Theorem in Arithmetic
  Progressions*, arXiv:2309.04186 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

/-! ### Three-Term Greatest Common Divisor Invariance and Multiplicativity -/

namespace Nat

private lemma gcd_mul_coprime_eq_gcd {g q v : ℕ} (hv : Nat.Coprime v q) :
    Nat.gcd (g * v) q = Nat.gcd g q := by
  refine Nat.dvd_antisymm (Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _))
    (Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) v) (Nat.gcd_dvd_right _ _))
  have hcop : Nat.Coprime (Nat.gcd (g * v) q) v := hv.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _)
  exact hcop.dvd_of_dvd_mul_right (Nat.gcd_dvd_left _ _)

/-- Unit-scaling invariance of $\gcd(a, b, q_1)$: multiplying both arguments by an integer $v$
with $\gcd(|v|, q_1) = 1$ preserves $\gcd(\gcd(a, b), q_1)$. -/
theorem gcd_intGcd_mul_coprime_left_eq (a b v : ℤ) {q₁ : ℕ} (hv : Nat.Coprime v.natAbs q₁) :
    Nat.gcd (Int.gcd (a * v) (b * v)) q₁ = Nat.gcd (Int.gcd a b) q₁ := by
  have hgcd : Int.gcd (a * v) (b * v) = Int.gcd a b * v.natAbs := by
    simp [Int.gcd_def, Int.natAbs_mul, Nat.gcd_mul_right]
  rw [hgcd, gcd_mul_coprime_eq_gcd hv]

/-- Squared-unit invariance of $\gcd(a, b, q_1)$: multiplying $b$ by $v^2$ with $\gcd(|v|, q_1) = 1$
preserves $\gcd(\gcd(a, b), q_1)$. -/
theorem gcd_intGcd_mul_coprime_sq_right_eq (a b v : ℤ) {q₁ : ℕ}
    (hv : Nat.Coprime v.natAbs q₁) :
    Nat.gcd (Int.gcd a (b * v ^ 2)) q₁ = Nat.gcd (Int.gcd a b) q₁ := by
  have hsq : (b * v ^ 2).natAbs = b.natAbs * v.natAbs ^ 2 := by
    rw [Int.natAbs_mul, Int.natAbs_pow]
  change Nat.gcd (Nat.gcd a.natAbs (b * v ^ 2).natAbs) q₁ = Nat.gcd (Nat.gcd a.natAbs b.natAbs) q₁
  rw [hsq, Nat.gcd_comm a.natAbs (b.natAbs * v.natAbs ^ 2), Nat.gcd_assoc]
  calc
    Nat.gcd (b.natAbs * v.natAbs ^ 2) (Nat.gcd a.natAbs q₁)
      = Nat.gcd b.natAbs (Nat.gcd a.natAbs q₁) :=
          gcd_mul_coprime_eq_gcd ((hv.pow_left 2).coprime_dvd_right (Nat.gcd_dvd_right _ _))
    _ = Nat.gcd (Nat.gcd a.natAbs b.natAbs) q₁ := by
          rw [← Nat.gcd_assoc, Nat.gcd_comm b.natAbs a.natAbs]

/-- Specialization of three-term gcd unit invariance along $q_2 \bar{q}_2 \equiv 1 \pmod{q_1}$. -/
theorem gcd_intGcd_mul_of_modEq (a b : ℤ) {q₁ q₂ : ℕ} {qbar₂ : ℤ}
    (hmod : (q₂ : ℤ) * qbar₂ ≡ 1 [ZMOD (q₁ : ℤ)]) :
    Nat.gcd (Int.gcd (a * qbar₂) (b * qbar₂)) q₁ = Nat.gcd (Int.gcd a b) q₁ ∧
      Nat.gcd (Int.gcd a (b * qbar₂ ^ 2)) q₁ = Nat.gcd (Int.gcd a b) q₁ := by
  have hcop : Nat.Coprime qbar₂.natAbs q₁ := by
    rcases Int.modEq_iff_dvd.mp hmod.symm with ⟨k, hk⟩
    have hc : IsCoprime qbar₂ (q₁ : ℤ) := ⟨q₂, -k, by linarith⟩
    simpa [Int.gcd_def] using Int.isCoprime_iff_gcd_eq_one.mp hc
  exact ⟨gcd_intGcd_mul_coprime_left_eq a b qbar₂ hcop,
    gcd_intGcd_mul_coprime_sq_right_eq a b qbar₂ hcop⟩

/-- Coprime multiplicativity of the three-term greatest common divisor:
when $\gcd(q_1, q_2) = 1$,
$\gcd(\gcd(a, b), q_1 q_2) = \gcd(\gcd(a, b), q_1)\,\gcd(\gcd(a, b), q_2)$. -/
theorem gcd_intGcd_mul_of_coprime (a b : ℤ) {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂) :
    Nat.gcd (Int.gcd a b) (q₁ * q₂) =
      Nat.gcd (Int.gcd a b) q₁ * Nat.gcd (Int.gcd a b) q₂ :=
  hcop.gcd_mul (Int.gcd a b)

end Nat

/-! ### Estermann's Composite-Modulus Kloosterman Bounds -/

namespace Int

private lemma thirtyTwo_dvd_mul_iff_of_coprime {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂) :
    32 ∣ q₁ * q₂ ↔ 32 ∣ q₁ ∨ 32 ∣ q₂ := by
  constructor
  · intro hdvd
    have h2q : 2 ∣ q₁ * q₂ := dvd_trans (by decide : 2 ∣ 32) hdvd
    rcases Nat.prime_two.dvd_mul.mp h2q with h21 | h22
    · have hc2 : Nat.Coprime (2 ^ 5) q₂ :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦
          Nat.not_coprime_of_dvd_of_dvd (by decide) h21 h hcop).pow_left 5
      exact Or.inl (hc2.dvd_of_dvd_mul_right hdvd)
    · have hc1 : Nat.Coprime (2 ^ 5) q₁ :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦
          Nat.not_coprime_of_dvd_of_dvd (by decide) h h22 hcop).pow_left 5
      exact Or.inr (hc1.dvd_of_dvd_mul_left hdvd)
  · rintro (hdvd | hdvd)
    · exact hdvd.mul_right q₂
    · exact hdvd.mul_left q₁

private lemma dyadicConst_mul_of_coprime {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂) :
    (if 32 ∣ q₁ * q₂ then Real.sqrt 2 else 1) =
      (if 32 ∣ q₁ then Real.sqrt 2 else 1) * (if 32 ∣ q₂ then Real.sqrt 2 else 1) := by
  have h32_iff := thirtyTwo_dvd_mul_iff_of_coprime hcop
  by_cases d1 : 32 ∣ q₁ <;> by_cases d2 : 32 ∣ q₂
  · exfalso
    exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2)
      (dvd_trans (by decide : 2 ∣ 32) d1) (dvd_trans (by decide : 2 ∣ 32) d2) hcop
  · simp [h32_iff, d1, d2]
  · simp [h32_iff, d1, d2]
  · simp [h32_iff, d1, d2]

private lemma two_pow_primeFactors_le_card_divisors {c : ℕ} (hc : 1 ≤ c) :
    (if 32 ∣ c then Real.sqrt 2 else 1) * (2 : ℝ) ^ c.primeFactors.card ≤
      (c.divisors.card : ℝ) := by
  classical
  induction c using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
    rw [Nat.divisors_prime_pow hp, card_map, card_range]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [Nat.dvd_one]
    · have hpf : (p ^ k).primeFactors = {p} := Nat.primeFactors_prime_pow hk0 hp
      rw [hpf, card_singleton, pow_one]
      by_cases h32 : 32 ∣ p ^ k
      · have hp2 : p = 2 := by
          have hd2 : 2 ∣ p ^ k := dvd_trans (by decide : 2 ∣ 32) h32
          exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
            (Nat.prime_two.dvd_of_dvd_pow hd2)).symm
        subst hp2
        have hk5 : 5 ≤ k := by
          have : 2 ^ 5 ∣ 2 ^ k := by simpa using h32
          exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp this
        have hsqrt2 : 2 * Real.sqrt 2 ≤ 3 := by
          rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)],
            show (2 : ℝ) * Real.sqrt 2 = Real.sqrt (2 ^ 2) * Real.sqrt 2 by
              rw [Real.sqrt_sq (by norm_num)],
            ← Real.sqrt_mul (by norm_num)]
          exact Real.sqrt_le_sqrt (by norm_num)
        rw [ite_eq_left h32, mul_comm (Real.sqrt 2) 2]
        have hk6 : (3 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast (by omega : 3 ≤ k + 1)
        exact hsqrt2.trans hk6
      · rw [ite_eq_right h32, one_mul]
        exact_mod_cast (by omega : 2 ≤ k + 1)
  | coprime q₁ q₂ hq₁ hq₂ hcop ih₁ ih₂ =>
    have h1 : 1 ≤ q₁ := by omega
    have h2 : 1 ≤ q₂ := by omega
    rw [hcop.primeFactors_mul, card_union_of_disjoint hcop.disjoint_primeFactors, pow_add,
      hcop.card_divisors_mul, Nat.cast_mul, dyadicConst_mul_of_coprime hcop]
    calc
      ((if 32 ∣ q₁ then Real.sqrt 2 else 1) * (if 32 ∣ q₂ then Real.sqrt 2 else 1)) *
          ((2 : ℝ) ^ q₁.primeFactors.card * (2 : ℝ) ^ q₂.primeFactors.card)
        = ((if 32 ∣ q₁ then Real.sqrt 2 else 1) * (2 : ℝ) ^ q₁.primeFactors.card) *
            ((if 32 ∣ q₂ then Real.sqrt 2 else 1) * (2 : ℝ) ^ q₂.primeFactors.card) := by ring
      _ ≤ (q₁.divisors.card : ℝ) * (q₂.divisors.card : ℝ) :=
            mul_le_mul (ih₁ h1) (ih₂ h2) (by positivity) (by positivity)

/-- **Refined universal composite Kloosterman bound**: for $c \ge 1$ and $a, b \in \mathbb{Z}$,
$\Vert S(a, b; c) \Vert \le \sqrt{2}^{\,\mathbf{1}_{32 \mid c}}\,2^{\omega(c)}$
$\times \sqrt{\gcd(a, b, c)}\sqrt{c}$. -/
theorem norm_kloostermanSum_le_dyadic_two_pow_primeFactors {c : ℕ} (hc : 1 ≤ c) (a b : ℤ) :
    ‖kloostermanSum a b c‖ ≤
      (if 32 ∣ c then Real.sqrt 2 else 1) * (2 : ℝ) ^ c.primeFactors.card *
        Real.sqrt (Nat.gcd (Int.gcd a b) c) * Real.sqrt c := by
  classical
  induction c using Nat.recOnPrimeCoprime generalizing a b with
  | zero => omega
  | prime_pow p k hp =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [pow_zero, Nat.primeFactors_one, card_empty, Nat.gcd_one_right,
        Nat.cast_one, Real.sqrt_one, mul_one]
      have hndvd : ¬ 32 ∣ 1 := by decide
      rw [ite_eq_right hndvd]
      exact (norm_kloostermanSum_le a b 1).trans (by norm_num)
    · have hpf : (p ^ k).primeFactors = {p} := Nat.primeFactors_prime_pow hk0 hp
      rw [hpf, card_singleton, pow_one]
      rcases eq_or_ne p 2 with rfl | hp2
      · by_cases hk4 : k ≤ 4
        · have hndvd : ¬ 32 ∣ 2 ^ k := by
            rw [show (32 : ℕ) = 2 ^ 5 by norm_num,
              Nat.pow_dvd_pow_iff_le_right (by norm_num)]
            omega
          rw [ite_eq_right hndvd, one_mul]
          exact norm_kloostermanSum_two_pow_le_two_of_le_four hk4 a b
        · have hdvd : 32 ∣ 2 ^ k := by
            rw [show (32 : ℕ) = 2 ^ 5 by norm_num,
              Nat.pow_dvd_pow_iff_le_right (by norm_num)]
            omega
          rw [ite_eq_left hdvd, mul_comm (Real.sqrt 2) 2]
          exact norm_kloostermanSum_two_pow_le k a b
      · have hndvd : ¬ 32 ∣ p ^ k := fun hd ↦ by
          have hd2 : 2 ∣ p ^ k := dvd_trans (by decide : 2 ∣ 32) hd
          exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
            (Nat.prime_two.dvd_of_dvd_pow hd2)).symm
        rw [ite_eq_right hndvd, one_mul]
        refine norm_kloostermanSum_odd_prime_pow_le_of_prime_bound hp hp2
          (fun a' b' hab' ↦ norm_kloostermanSum_prime_le_of_not_dvd hp hab') k a b
  | coprime q₁ q₂ hq₁ hq₂ hcop ih₁ ih₂ =>
    have h1 : 1 ≤ q₁ := by omega
    have h2 : 1 ≤ q₂ := by omega
    have hcopZ : IsCoprime (q₁ : ℤ) (q₂ : ℤ) :=
      Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd_def] using hcop)
    obtain ⟨qbar₁, qbar₂, hbez⟩ := hcopZ
    have hmod₁ : (q₂ : ℤ) * qbar₂ ≡ 1 [ZMOD (q₁ : ℤ)] := by
      rw [Int.modEq_iff_dvd]; exact ⟨qbar₁, by linarith⟩
    have hmod₂ : (q₁ : ℤ) * qbar₁ ≡ 1 [ZMOD (q₂ : ℤ)] := by
      rw [Int.modEq_iff_dvd]; exact ⟨qbar₂, by linarith⟩
    rw [kloostermanSum_mul_of_coprime hcop hmod₁ hmod₂ a b, norm_mul]
    have hb₁ := ih₁ h1 (a * qbar₂) (b * qbar₂)
    have hb₂ := ih₂ h2 (a * qbar₁) (b * qbar₁)
    rw [(Nat.gcd_intGcd_mul_of_modEq a b hmod₁).1] at hb₁
    rw [(Nat.gcd_intGcd_mul_of_modEq a b hmod₂).1] at hb₂
    have hmul := mul_le_mul hb₁ hb₂ (norm_nonneg _) (by positivity)
    rw [hcop.primeFactors_mul, card_union_of_disjoint hcop.disjoint_primeFactors, pow_add,
      dyadicConst_mul_of_coprime hcop, Nat.gcd_intGcd_mul_of_coprime a b hcop,
      Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
    refine hmul.trans_eq ?_
    ring

/-- **Sharper composite Kloosterman bound when $32 \nmid c$** (in particular when $v_2(c) \le 4$):
$\Vert S(a, b; c) \Vert \le 2^{\omega(c)}\sqrt{\gcd(a, b, c)}\sqrt{c}$. -/
theorem norm_kloostermanSum_le_two_pow_primeFactors_of_not_dvd {c : ℕ} (hc : 1 ≤ c)
    (h32 : ¬ 32 ∣ c) (a b : ℤ) :
    ‖kloostermanSum a b c‖ ≤
      (2 : ℝ) ^ c.primeFactors.card * Real.sqrt (Nat.gcd (Int.gcd a b) c) * Real.sqrt c := by
  simpa [h32] using norm_kloostermanSum_le_dyadic_two_pow_primeFactors hc a b

/-- **Odd-modulus Estermann–Weil Kloosterman bound**: for every odd integer $c \ge 1$ and all
$a, b \in \mathbb{Z}$, $\Vert S(a, b; c) \Vert \le 2^{\omega(c)}\sqrt{\gcd(a, b, c)}\sqrt{c}$. -/
theorem norm_kloostermanSum_le_two_pow_primeFactors_of_odd {c : ℕ} (hc : 1 ≤ c) (hodd : Odd c)
    (a b : ℤ) :
    ‖kloostermanSum a b c‖ ≤
      (2 : ℝ) ^ c.primeFactors.card * Real.sqrt (Nat.gcd (Int.gcd a b) c) * Real.sqrt c := by
  refine norm_kloostermanSum_le_two_pow_primeFactors_of_not_dvd hc (fun h32 ↦ ?_) a b
  exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 32) h32)))
    hodd

/-- **Estermann's universal composite Kloosterman bound**: for every integer $c \ge 1$ and all
$a, b \in \mathbb{Z}$, $\Vert S(a, b; c) \Vert \le \tau(c)\sqrt{\gcd(a, b, c)}\sqrt{c}$. -/
theorem norm_kloostermanSum_le_card_divisors {c : ℕ} (hc : 1 ≤ c) (a b : ℤ) :
    ‖kloostermanSum a b c‖ ≤
      (c.divisors.card : ℝ) * Real.sqrt (Nat.gcd (Int.gcd a b) c) * Real.sqrt c := by
  refine (norm_kloostermanSum_le_dyadic_two_pow_primeFactors hc a b).trans ?_
  have hcomp := two_pow_primeFactors_le_card_divisors hc
  have hnn : 0 ≤ Real.sqrt (Nat.gcd (Int.gcd a b) c) * Real.sqrt c := by positivity
  rw [mul_assoc ((c.divisors.card : ℝ)),
    mul_assoc ((if 32 ∣ c then Real.sqrt 2 else 1) * (2 : ℝ) ^ c.primeFactors.card)]
  exact mul_le_mul_of_nonneg_right hcomp hnn

/-- **Dyadic obstruction witness**: the sharper bound
$\Vert S(a, b; c) \Vert \le 2^{\omega(c)}\sqrt{\gcd(a, b, c)}\sqrt{c}$ fails for general even
moduli divisible by $64$, witnessed explicitly by $(c, a, b) = (64, 1, 9)$. -/
theorem not_forall_norm_kloostermanSum_le_two_pow_primeFactors :
    ¬ ∀ c : ℕ, 1 ≤ c → ∀ a b : ℤ,
      ‖kloostermanSum a b c‖ ≤
        (2 : ℝ) ^ c.primeFactors.card * Real.sqrt (Nat.gcd (Int.gcd a b) c) * Real.sqrt c := by
  intro h
  have h64 := h 64 (by decide) 1 9
  have hpf : (64 : ℕ).primeFactors = {2} := by
    simpa using Nat.primeFactors_prime_pow (by decide : 6 ≠ 0) Nat.prime_two
  have hgcd : Nat.gcd (Int.gcd 1 9) 64 = 1 := by decide
  rw [hpf, card_singleton, pow_one, hgcd, Nat.cast_one, Real.sqrt_one, mul_one,
    show ((64 : ℕ) : ℝ) = (8 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h64
  linarith [sixteen_lt_norm_kloostermanSum_one_nine_sixtyFour]

end Int
