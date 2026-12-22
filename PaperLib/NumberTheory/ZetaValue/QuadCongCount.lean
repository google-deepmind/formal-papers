module

public import Mathlib.NumberTheory.FundamentalDiscriminant
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Character

import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.Ring

/-!
# Quadratic Congruence Counting for Fundamental Discriminants

For an integer $D$ and a positive integer $m$, let
$$N_D(m) := \#\bigl\{B \in \{0, 1, \dots, 2m - 1\} : B^2 \equiv D \pmod{4m}\bigr\}.$$
When $D$ is a fundamental discriminant with primitive quadratic character $\chi_D$, the function
$N_D$ is multiplicative on coprime positive integers and satisfies the classical divisor-sum
identity
$$\sum_{d \mid n} \chi_D(d) = \sum_{g^2 \mid n} N_D(n / g^2)$$
for every positive integer $n \ge 1$.

## Main results

- `PaperLib.NumberTheory.quadCongCount`: the finite count $N_D(m)$.
- `PaperLib.NumberTheory.quadCongCount_mul`: multiplicativity $N_D(mn) = N_D(m) N_D(n)$ for
  coprime positive integers $m, n$.
- `PaperLib.NumberTheory.sum_divisors_fundamentalDiscriminantChar_eq_sum_quadCongCount`:
  for any fundamental discriminant $D$ and $n \ge 1$,
  $\sum_{d \mid n} \chi_D(d) = \sum_{g^2 \mid n} N_D(n / g^2)$.

## References

- D. Zagier, *On the values at negative integers of the zeta-function of a real quadratic field*,
  L'Enseignement Mathématique (2) **22** (1976), 55–95, §2, DOI `10.5169/seals-48175`,
  zbMATH `0327.12008`.
- D. Zagier, *Zetafunktionen und quadratische Körper*, Springer-Verlag, Berlin, 1981, §8,
  ISBN `978-3-540-10603-6`, zbMATH `0459.10001`.
-/

public section

open TauCeti.Multiquadratic

namespace PaperLib.NumberTheory

/-- The number of residue classes $B \in \{0, 1, \dots, 2m - 1\}$ satisfying
$B^2 \equiv D \pmod{4m}$. -/
@[expose] def quadCongCount (D : ℤ) (m : ℕ) : ℕ :=
  ((Finset.range (2 * m)).filter fun B : ℕ ↦ ((B : ℤ) ^ 2 - D) % (4 * (m : ℤ)) = 0).card

/-- Definitional unfolding of `PaperLib.NumberTheory.quadCongCount`. -/
theorem quadCongCount_def (D : ℤ) (m : ℕ) :
    quadCongCount D m =
      ((Finset.range (2 * m)).filter
        fun B : ℕ ↦ ((B : ℤ) ^ 2 - D) % (4 * (m : ℤ)) = 0).card := rfl

private lemma quadCongCount_mem_iff {D : ℤ} {m B : ℕ} :
    B ∈ (Finset.range (2 * m)).filter
        (fun B : ℕ ↦ ((B : ℤ) ^ 2 - D) % (4 * (m : ℤ)) = 0) ↔
      B < 2 * m ∧ (4 * (m : ℤ)) ∣ (B : ℤ) ^ 2 - D := by
  simp only [Finset.mem_filter, Finset.mem_range, Int.dvd_iff_emod_eq_zero]

private lemma mod_two_eq_of_sq_sub_dvd {a b : ℕ}
    (h : (2 : ℤ) ∣ (a : ℤ) ^ 2 - (b : ℤ) ^ 2) : a % 2 = b % 2 := by
  have h1 : (a : ℤ) = 2 * ((a / 2 : ℕ) : ℤ) + ((a % 2 : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod a 2).symm
  have h2 : (b : ℤ) = 2 * ((b / 2 : ℕ) : ℤ) + ((b % 2 : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod b 2).symm
  obtain ⟨k, hk⟩ := h
  have hdiff : ((a % 2 : ℕ) : ℤ) ^ 2 - ((b % 2 : ℕ) : ℤ) ^ 2 =
      2 * (k - 2 * ((a / 2 : ℕ) : ℤ) ^ 2 - 2 * ((a / 2 : ℕ) : ℤ) * ((a % 2 : ℕ) : ℤ) +
        2 * ((b / 2 : ℕ) : ℤ) ^ 2 + 2 * ((b / 2 : ℕ) : ℤ) * ((b % 2 : ℕ) : ℤ)) := by
    rw [h1, h2] at hk; linarith
  have ha2 : a % 2 < 2 := Nat.mod_lt a (by omega)
  have hb2 : b % 2 < 2 := Nat.mod_lt b (by omega)
  set ra := a % 2
  set rb := b % 2
  interval_cases ra <;> interval_cases rb <;> omega

private lemma odd_of_two_dvd_sq_sub_odd {B : ℕ} {D : ℤ} (hD : D % 2 = 1)
    (h2 : (2 : ℤ) ∣ (B : ℤ) ^ 2 - D) : (B : ℤ) % 2 = 1 := by
  have h1 : (B : ℤ) = 2 * ((B / 2 : ℕ) : ℤ) + ((B % 2 : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod B 2).symm
  obtain ⟨k, hk⟩ := h2
  have hdiff : ((B % 2 : ℕ) : ℤ) ^ 2 - D =
      2 * (k - 2 * ((B / 2 : ℕ) : ℤ) ^ 2 -
        2 * ((B / 2 : ℕ) : ℤ) * ((B % 2 : ℕ) : ℤ)) := by
    rw [h1] at hk; linarith
  have hB2 : B % 2 < 2 := Nat.mod_lt B (by omega)
  have hmod : B % 2 = 1 := by
    set r := B % 2
    interval_cases r <;> omega
  omega

private lemma sq_sub_dvd_of_modEq {D : ℤ} {m : ℕ} {a b : ℕ}
    (hmod : a ≡ b [MOD 2 * m]) (hdvd : (4 * (m : ℤ)) ∣ (b : ℤ) ^ 2 - D) :
    (4 * (m : ℤ)) ∣ (a : ℤ) ^ 2 - D := by
  have hsub : ((2 * m : ℕ) : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
    rw [← Int.modEq_iff_dvd]
    exact (Int.natCast_modEq_iff.mpr hmod).symm
  obtain ⟨k, hk⟩ := hsub
  have hab : (a : ℤ) = (b : ℤ) + 2 * (m : ℤ) * k := by
    push_cast at hk; linarith
  have heq : (a : ℤ) ^ 2 - D =
      ((b : ℤ) ^ 2 - D) + 4 * (m : ℤ) * (k * ((b : ℤ) + (m : ℤ) * k)) := by
    rw [hab]; ring
  rw [heq]
  exact dvd_add hdvd (dvd_mul_right _ _)

private lemma quadCongCount_mul_of_odd_left {D : ℤ} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) (hodd : Odd m) :
    quadCongCount D (m * n) = quadCongCount D m * quadCongCount D n := by
  unfold quadCongCount
  rw [← Finset.card_product]
  have hm2 : Nat.Coprime m 2 := (Nat.odd_iff.mp hodd |> fun h ↦ by
    rw [Nat.coprime_two_right]; exact hodd)
  have hm2n : Nat.Coprime m (2 * n) := hm2.mul_right hcop
  have hm4n : Nat.Coprime m (4 * n) := (hm2.pow_right 2).mul_right hcop
  refine Finset.card_bij (fun B _ ↦ (B % (2 * m), B % (2 * n))) ?_ ?_ ?_
  · intro B hB
    rw [quadCongCount_mem_iff] at hB
    rw [Finset.mem_product, quadCongCount_mem_iff, quadCongCount_mem_iff]
    have hd1 : (4 * (m : ℤ)) ∣ (B : ℤ) ^ 2 - D :=
      dvd_trans (by exact ⟨(n : ℤ), by push_cast; ring⟩) hB.2
    have hd2 : (4 * (n : ℤ)) ∣ (B : ℤ) ^ 2 - D :=
      dvd_trans (by exact ⟨(m : ℤ), by push_cast; ring⟩) hB.2
    exact ⟨⟨Nat.mod_lt _ (by omega), sq_sub_dvd_of_modEq (Nat.mod_modEq B (2 * m)) hd1⟩,
      ⟨Nat.mod_lt _ (by omega), sq_sub_dvd_of_modEq (Nat.mod_modEq B (2 * n)) hd2⟩⟩
  · intro B₁ hB₁ B₂ hB₂ heq
    rw [quadCongCount_mem_iff] at hB₁ hB₂
    have h1 : B₁ % (2 * m) = B₂ % (2 * m) := congrArg Prod.fst heq
    have h2 : B₁ % (2 * n) = B₂ % (2 * n) := congrArg Prod.snd heq
    have hm_eq : B₁ ≡ B₂ [MOD m] :=
      (Nat.ModEq.of_mul_left 2 h1)
    have h2n_eq : B₁ ≡ B₂ [MOD 2 * n] := h2
    have hprod : B₁ ≡ B₂ [MOD m * (2 * n)] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hm2n).mp ⟨hm_eq, h2n_eq⟩
    have hlt1 : B₁ < m * (2 * n) := by linarith [hB₁.1]
    have hlt2 : B₂ < m * (2 * n) := by linarith [hB₂.1]
    rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hprod
    exact hprod
  · intro p hp
    rw [Finset.mem_product, quadCongCount_mem_iff, quadCongCount_mem_iff] at hp
    rcases hp with ⟨⟨h1lt, h1dvd⟩, ⟨h2lt, h2dvd⟩⟩
    let cr := Nat.chineseRemainder hm2n p.1 p.2
    have hcr_lt : cr.val < 2 * (m * n) := by
      have h := Nat.chineseRemainder_lt_mul hm2n p.1 p.2 (by omega) (by omega)
      linarith
    have hcr_m : cr.val ≡ p.1 [MOD m] := cr.property.1
    have hcr_2n : cr.val ≡ p.2 [MOD 2 * n] := cr.property.2
    have hpar12 : p.1 % 2 = p.2 % 2 := by
      have h41 : (4 : ℤ) ∣ (p.1 : ℤ) ^ 2 - D := dvd_trans ⟨(m : ℤ), by ring⟩ h1dvd
      have h42 : (4 : ℤ) ∣ (p.2 : ℤ) ^ 2 - D := dvd_trans ⟨(n : ℤ), by ring⟩ h2dvd
      have h2 : (2 : ℤ) ∣ (p.1 : ℤ) ^ 2 - (p.2 : ℤ) ^ 2 := by
        have := dvd_sub h41 h42
        have h24 : (2 : ℤ) ∣ 4 := by norm_num
        exact dvd_trans h24 (by convert this using 1; ring)
      exact mod_two_eq_of_sq_sub_dvd h2
    have hcr_2 : cr.val ≡ p.1 [MOD 2] := by
      have h2 := Nat.ModEq.of_mul_right n hcr_2n
      rw [Nat.ModEq] at h2 ⊢
      omega
    have hcr_2m : cr.val ≡ p.1 [MOD 2 * m] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hm2.symm).mp ⟨hcr_2, hcr_m⟩
    have hd1 : (4 * (m : ℤ)) ∣ (cr.val : ℤ) ^ 2 - D := sq_sub_dvd_of_modEq hcr_2m h1dvd
    have hd2 : (4 * (n : ℤ)) ∣ (cr.val : ℤ) ^ 2 - D := sq_sub_dvd_of_modEq hcr_2n h2dvd
    have hdm : (m : ℤ) ∣ (cr.val : ℤ) ^ 2 - D := dvd_trans ⟨4, by ring⟩ hd1
    have hcop_int : IsCoprime (m : ℤ) (4 * (n : ℤ)) := by
      have h := (Nat.isCoprime_iff_coprime (m := m) (n := 4 * n)).mpr hm4n
      simpa using h
    have hdmn : (4 * ((m * n : ℕ) : ℤ)) ∣ (cr.val : ℤ) ^ 2 - D := by
      have hprod := hcop_int.mul_dvd hdm hd2
      convert hprod using 1; push_cast; ring
    refine ⟨cr.val, quadCongCount_mem_iff.mpr ⟨hcr_lt, hdmn⟩, Prod.ext ?_ ?_⟩
    · rw [Nat.ModEq] at hcr_2m
      rw [hcr_2m, Nat.mod_eq_of_lt h1lt]
    · rw [Nat.ModEq] at hcr_2n
      rw [hcr_2n, Nat.mod_eq_of_lt h2lt]

/-- **Multiplicativity of `quadCongCount`**: if $\gcd(m, n) = 1$ with $m, n \ge 1$, then
$N_D(mn) = N_D(m) N_D(n)$. -/
theorem quadCongCount_mul (D : ℤ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :
    quadCongCount D (m * n) = quadCongCount D m * quadCongCount D n := by
  rcases Nat.even_or_odd m with hm_ev | hm_odd
  · have hn_odd : Odd n := by
      by_contra h
      rw [Nat.not_odd_iff_even] at h
      have h2 : 2 ∣ Nat.gcd m n := Nat.dvd_gcd (even_iff_two_dvd.mp hm_ev) (even_iff_two_dvd.mp h)
      rw [hcop.gcd_eq_one] at h2
      omega
    rw [mul_comm m n, quadCongCount_mul_of_odd_left hn hm hcop.symm hn_odd, mul_comm]
  · exact quadCongCount_mul_of_odd_left hm hn hcop hm_odd

private lemma quadCongCount_one {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1) :
    quadCongCount D 1 = 1 := by
  unfold quadCongCount
  rcases hD with h0 | h1
  · have heq : (Finset.range 2).filter
        (fun B : ℕ ↦ ((B : ℤ) ^ 2 - D) % (4 * ((1 : ℕ) : ℤ)) = 0) = {0} := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · intro ⟨hB, hmod⟩; interval_cases B <;> omega
      · rintro rfl; exact ⟨by omega, by omega⟩
    rw [show 2 * 1 = 2 by rfl, heq, Finset.card_singleton]
  · have heq : (Finset.range 2).filter
        (fun B : ℕ ↦ ((B : ℤ) ^ 2 - D) % (4 * ((1 : ℕ) : ℤ)) = 0) = {1} := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · intro ⟨hB, hmod⟩; interval_cases B <;> omega
      · rintro rfl; exact ⟨by omega, by omega⟩
    rw [show 2 * 1 = 2 by rfl, heq, Finset.card_singleton]

/-! ### Prime-Power Evaluation at $p = 2$ -/

private lemma quadCongCount_two_pow_of_mod_eight_eq_one {D : ℤ} (hD : D % 8 = 1) :
    ∀ k ≥ 1, quadCongCount D (2 ^ k) = 2 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    unfold quadCongCount
    have heq : (Finset.range 4).filter
        (fun B : ℕ ↦ ((B : ℤ) ^ 2 - D) % (4 * ((2 : ℕ) : ℤ)) = 0) = {1, 3} := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro ⟨hB, hmod⟩; interval_cases B <;> omega
      · rintro (rfl | rfl) <;> exact ⟨by omega, by omega⟩
    rw [show 2 ^ 1 = 2 by rfl, show 2 * 2 = 4 by rfl, heq]
    decide
  | succ k hk ih =>
    suffices hstep : quadCongCount D (2 ^ (k + 1)) = quadCongCount D (2 ^ k) by
      rw [hstep, ih]
    unfold quadCongCount
    set M := 2 ^ (k + 1)
    have hM_pos : 0 < M := by positivity
    have hM_eq : 2 * 2 ^ k = M := by dsimp only [M]; ring
    have h4M_eq : (4 * ((2 ^ (k + 1) : ℕ) : ℤ)) = 2 * (4 * ((2 ^ k : ℕ) : ℤ)) := by
      push_cast; ring
    have h4k_eq : (4 * ((2 ^ k : ℕ) : ℤ)) = 2 * (M : ℤ) := by
      dsimp only [M]; push_cast; ring
    refine Finset.card_bij (fun B _ ↦ B % M) ?_ ?_ ?_
    · intro B hB
      rw [quadCongCount_mem_iff] at hB ⊢
      rw [hM_eq]
      refine ⟨Nat.mod_lt _ hM_pos, ?_⟩
      have hd : (4 * ((2 ^ k : ℕ) : ℤ)) ∣ (B : ℤ) ^ 2 - D :=
        dvd_trans ⟨2, by rw [h4M_eq]; ring⟩ hB.2
      exact sq_sub_dvd_of_modEq (by simpa [hM_eq] using Nat.mod_modEq B M) hd
    · intro B₁ hB₁ B₂ hB₂ heq
      rw [quadCongCount_mem_iff] at hB₁ hB₂
      have h1lt : B₁ < 2 * M := hB₁.1
      have h2lt : B₂ < 2 * M := hB₂.1
      have hcase : B₁ = B₂ ∨ B₁ = B₂ + M ∨ B₂ = B₁ + M := by
        have hq1_lt : B₁ / M < 2 := Nat.div_lt_of_lt_mul (by linarith)
        have hq2_lt : B₂ / M < 2 := Nat.div_lt_of_lt_mul (by linarith)
        have h1d := Nat.div_add_mod B₁ M
        have h2d := Nat.div_add_mod B₂ M
        set q1 := B₁ / M
        set q2 := B₂ / M
        interval_cases q1 <;> interval_cases q2 <;> omega
      rcases hcase with rfl | h12 | h21
      · rfl
      · exfalso
        have hdiff : (4 * ((2 ^ (k + 1) : ℕ) : ℤ)) ∣ (B₁ : ℤ) ^ 2 - (B₂ : ℤ) ^ 2 := by
          have := dvd_sub hB₁.2 hB₂.2
          convert this using 1; ring
        have hB2_odd : (B₂ : ℤ) % 2 = 1 := by
          have h2 : (2 : ℤ) ∣ (B₂ : ℤ) ^ 2 - D :=
            dvd_trans ⟨2 * ((2 ^ (k + 1) : ℕ) : ℤ), by ring⟩ hB₂.2
          exact odd_of_two_dvd_sq_sub_odd (by omega) h2
        have hsq : (B₁ : ℤ) ^ 2 - (B₂ : ℤ) ^ 2 =
            (M : ℤ) * (2 * (B₂ : ℤ) + (M : ℤ)) := by
          rw [h12]; push_cast; ring
        rw [hsq, h4M_eq, h4k_eq] at hdiff
        have h4div : (4 : ℤ) ∣ 2 * (B₂ : ℤ) + (M : ℤ) := by
          obtain ⟨t, ht⟩ := hdiff
          refine ⟨t, ?_⟩
          have hMne : (M : ℤ) ≠ 0 := by positivity
          exact mul_left_cancel₀ hMne (by linarith)
        have hM4 : (4 : ℤ) ∣ (M : ℤ) := by
          have h22 : 2 ^ 2 ∣ 2 ^ (k + 1) := Nat.pow_dvd_pow 2 (by omega)
          exact Int.ofNat_dvd.mpr (by simpa using h22)
        have h4_2B : (4 : ℤ) ∣ 2 * (B₂ : ℤ) := by
          have := dvd_sub h4div hM4
          simpa using this
        omega
      · exfalso
        have hdiff : (4 * ((2 ^ (k + 1) : ℕ) : ℤ)) ∣ (B₂ : ℤ) ^ 2 - (B₁ : ℤ) ^ 2 := by
          have := dvd_sub hB₂.2 hB₁.2
          convert this using 1; ring
        have hB1_odd : (B₁ : ℤ) % 2 = 1 := by
          have h2 : (2 : ℤ) ∣ (B₁ : ℤ) ^ 2 - D :=
            dvd_trans ⟨2 * ((2 ^ (k + 1) : ℕ) : ℤ), by ring⟩ hB₁.2
          exact odd_of_two_dvd_sq_sub_odd (by omega) h2
        have hsq : (B₂ : ℤ) ^ 2 - (B₁ : ℤ) ^ 2 =
            (M : ℤ) * (2 * (B₁ : ℤ) + (M : ℤ)) := by
          rw [h21]; push_cast; ring
        rw [hsq, h4M_eq, h4k_eq] at hdiff
        have h4div : (4 : ℤ) ∣ 2 * (B₁ : ℤ) + (M : ℤ) := by
          obtain ⟨t, ht⟩ := hdiff
          refine ⟨t, ?_⟩
          have hMne : (M : ℤ) ≠ 0 := by positivity
          exact mul_left_cancel₀ hMne (by linarith)
        have hM4 : (4 : ℤ) ∣ (M : ℤ) := by
          have h22 : 2 ^ 2 ∣ 2 ^ (k + 1) := Nat.pow_dvd_pow 2 (by omega)
          exact Int.ofNat_dvd.mpr (by simpa using h22)
        have h4_2B : (4 : ℤ) ∣ 2 * (B₁ : ℤ) := by
          have := dvd_sub h4div hM4
          simpa using this
        omega
    · intro B hB
      rw [quadCongCount_mem_iff] at hB
      have hBlt : B < M := by simpa [hM_eq] using hB.1
      obtain ⟨q, hq⟩ := hB.2
      have hB_odd : (B : ℤ) % 2 = 1 := by
        have h2 : (2 : ℤ) ∣ (B : ℤ) ^ 2 - D :=
          dvd_trans ⟨2 * ((2 ^ k : ℕ) : ℤ), by ring⟩ ⟨q, hq⟩
        exact odd_of_two_dvd_sq_sub_odd (by omega) h2
      by_cases hq_ev : q % 2 = 0
      · refine ⟨B, quadCongCount_mem_iff.mpr ⟨by omega, ?_⟩, Nat.mod_eq_of_lt hBlt⟩
        refine ⟨q / 2, ?_⟩
        rw [hq, h4M_eq]
        have hqm : 2 * (q / 2) = q := by omega
        calc 4 * ((2 ^ k : ℕ) : ℤ) * q
            = 4 * ((2 ^ k : ℕ) : ℤ) * (2 * (q / 2)) := by rw [hqm]
          _ = 2 * (4 * ((2 ^ k : ℕ) : ℤ)) * (q / 2) := by ring
      · refine ⟨B + M, quadCongCount_mem_iff.mpr ⟨by omega, ?_⟩, ?_⟩
        · have hM4 : (4 : ℤ) ∣ (M : ℤ) := by
            have h22 : 2 ^ 2 ∣ 2 ^ (k + 1) := Nat.pow_dvd_pow 2 (by omega)
            exact Int.ofNat_dvd.mpr (by simpa using h22)
          obtain ⟨r, hr⟩ := hM4
          have hcalc : ((B + M : ℕ) : ℤ) ^ 2 - D =
              (4 * ((2 ^ k : ℕ) : ℤ)) * (q + (B : ℤ) + 2 * r) := by
            push_cast
            have : ((B : ℤ) + (M : ℤ)) ^ 2 - D =
                ((B : ℤ) ^ 2 - D) + 2 * (M : ℤ) * (B : ℤ) + (M : ℤ) * (M : ℤ) := by ring
            have hM2 : (M : ℤ) * (M : ℤ) = (4 * ((2 ^ k : ℕ) : ℤ)) * (2 * r) := by
              rw [h4k_eq, hr]; ring
            have h2M : 2 * (M : ℤ) = 4 * ((2 ^ k : ℕ) : ℤ) := h4k_eq.symm
            rw [this, hq, hM2, h2M]
            push_cast
            ring
          rw [hcalc, h4M_eq]
          refine ⟨(q + (B : ℤ) + 2 * r) / 2, ?_⟩
          have hev : (q + (B : ℤ) + 2 * r) % 2 = 0 := by omega
          have hmul : 2 * ((q + (B : ℤ) + 2 * r) / 2) = q + (B : ℤ) + 2 * r := by omega
          calc 4 * ((2 ^ k : ℕ) : ℤ) * (q + (B : ℤ) + 2 * r)
              = 4 * ((2 ^ k : ℕ) : ℤ) * (2 * ((q + (B : ℤ) + 2 * r) / 2)) := by rw [hmul]
            _ = 2 * (4 * ((2 ^ k : ℕ) : ℤ)) * ((q + (B : ℤ) + 2 * r) / 2) := by ring
        · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hBlt]

private lemma quadCongCount_two_pow_of_mod_eight_eq_five {D : ℤ} (hD : D % 8 = 5)
    {k : ℕ} (hk : 1 ≤ k) : quadCongCount D (2 ^ k) = 0 := by
  unfold quadCongCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro B _ hmod
  have hdvd : (4 * ((2 ^ k : ℕ) : ℤ)) ∣ (B : ℤ) ^ 2 - D := Int.dvd_iff_emod_eq_zero.mpr hmod
  have h8 : (8 : ℤ) ∣ (B : ℤ) ^ 2 - D := by
    have h2 : (2 : ℤ) ∣ (2 ^ k : ℕ) := Int.ofNat_dvd.mpr (dvd_pow_self 2 (by omega))
    obtain ⟨t, ht⟩ := h2
    exact dvd_trans ⟨t, by rw [ht]; ring⟩ hdvd
  have hB8 : ((B : ℤ) ^ 2) % 8 = 0 ∨ ((B : ℤ) ^ 2) % 8 = 1 ∨ ((B : ℤ) ^ 2) % 8 = 4 := by
    have h := Int.emod_nonneg (B : ℤ) (by norm_num : (8 : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos (B : ℤ) (by norm_num : (0 : ℤ) < 8)
    have hsq : ((B : ℤ) ^ 2) % 8 = (((B : ℤ) % 8) ^ 2) % 8 := by
      rw [sq, sq, Int.mul_emod]
    rw [hsq]
    set r := (B : ℤ) % 8
    interval_cases r <;> omega
  omega

private lemma quadCongCount_two_pow_of_even {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (heven : D % 4 = 0) :
    quadCongCount D 2 = 1 ∧ ∀ k ≥ 2, quadCongCount D (2 ^ k) = 0 := by
  have hmod16 : D % 16 = 8 ∨ D % 16 = 12 := by
    obtain ⟨x, hx⟩ : 4 ∣ D := Int.dvd_iff_emod_eq_zero.mpr heven
    obtain ⟨h4x, hx1⟩ := hD.2.1 x hx
    have : x % 4 = 2 ∨ x % 4 = 3 := by
      have := Int.dvd_iff_emod_eq_zero.not.mp h4x
      omega
    omega
  constructor
  · unfold quadCongCount
    rcases hmod16 with h8 | h12
    · have heq : (Finset.range 4).filter
          (fun B : ℕ ↦ ((B : ℤ) ^ 2 - D) % (4 * ((2 : ℕ) : ℤ)) = 0) = {0} := by
        ext B
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · intro ⟨hB, hmod⟩; interval_cases B <;> omega
        · rintro rfl; exact ⟨by omega, by omega⟩
      rw [show 2 * 2 = 4 by rfl, heq, Finset.card_singleton]
    · have heq : (Finset.range 4).filter
          (fun B : ℕ ↦ ((B : ℤ) ^ 2 - D) % (4 * ((2 : ℕ) : ℤ)) = 0) = {2} := by
        ext B
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · intro ⟨hB, hmod⟩; interval_cases B <;> omega
        · rintro rfl; exact ⟨by omega, by omega⟩
      rw [show 2 * 2 = 4 by rfl, heq, Finset.card_singleton]
  · intro k hk
    unfold quadCongCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro B _ hmod
    have hdvd : (4 * ((2 ^ k : ℕ) : ℤ)) ∣ (B : ℤ) ^ 2 - D :=
      Int.dvd_iff_emod_eq_zero.mpr hmod
    have h16 : (16 : ℤ) ∣ (B : ℤ) ^ 2 - D := by
      have h4 : (4 : ℤ) ∣ (2 ^ k : ℕ) :=
        Int.ofNat_dvd.mpr (by simpa using Nat.pow_dvd_pow 2 hk)
      obtain ⟨t, ht⟩ := h4
      exact dvd_trans ⟨t, by rw [ht]; ring⟩ hdvd
    have hB16 : ((B : ℤ) ^ 2) % 16 = 0 ∨ ((B : ℤ) ^ 2) % 16 = 1 ∨
        ((B : ℤ) ^ 2) % 16 = 4 ∨ ((B : ℤ) ^ 2) % 16 = 9 := by
      have h := Int.emod_nonneg (B : ℤ) (by norm_num : (16 : ℤ) ≠ 0)
      have hlt := Int.emod_lt_of_pos (B : ℤ) (by norm_num : (0 : ℤ) < 16)
      have hsq : ((B : ℤ) ^ 2) % 16 = (((B : ℤ) % 16) ^ 2) % 16 := by
        rw [sq, sq, Int.mul_emod]
      rw [hsq]
      set r := (B : ℤ) % 16
      interval_cases r <;> omega
    omega

/-! ### Prime-Power Evaluation at Odd Primes -/

private def sqCountMod (D : ℤ) (m : ℕ) : ℕ :=
  ((Finset.range m).filter fun x : ℕ ↦ ((x : ℤ) ^ 2 - D) % (m : ℤ) = 0).card

private lemma quadCongCount_eq_sqCountMod_of_odd {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1)
    {m : ℕ} (hodd : Odd m) :
    quadCongCount D m = sqCountMod D m := by
  have hm_pos : 0 < m := by
    rcases hodd with ⟨k, rfl⟩; omega
  unfold quadCongCount sqCountMod
  refine Finset.card_bij (fun B _ ↦ B % m) ?_ ?_ ?_
  · intro B hB
    rw [quadCongCount_mem_iff] at hB
    rw [Finset.mem_filter, Finset.mem_range, ← Int.dvd_iff_emod_eq_zero]
    refine ⟨Nat.mod_lt _ hm_pos, ?_⟩
    have hdm : (m : ℤ) ∣ (B : ℤ) ^ 2 - D := dvd_trans ⟨4, by ring⟩ hB.2
    have hsub : (m : ℤ) ∣ (B : ℤ) - ((B % m : ℕ) : ℤ) := by
      rw [← Int.modEq_iff_dvd]
      exact Int.natCast_modEq_iff.mpr (Nat.mod_modEq B m)
    obtain ⟨t, ht⟩ := hsub
    have heq : ((B % m : ℕ) : ℤ) ^ 2 - D =
        ((B : ℤ) ^ 2 - D) - (m : ℤ) * (t * ((B : ℤ) + ((B % m : ℕ) : ℤ))) := by
      have : (B : ℤ) = ((B % m : ℕ) : ℤ) + (m : ℤ) * t := by linarith
      rw [this]; ring
    rw [heq]
    exact dvd_sub hdm (dvd_mul_right _ _)
  · intro B₁ hB₁ B₂ hB₂ heq
    rw [quadCongCount_mem_iff] at hB₁ hB₂
    have hpar : B₁ % 2 = B₂ % 2 := by
      have h41 : (4 : ℤ) ∣ (B₁ : ℤ) ^ 2 - D := dvd_trans ⟨(m : ℤ), by ring⟩ hB₁.2
      have h42 : (4 : ℤ) ∣ (B₂ : ℤ) ^ 2 - D := dvd_trans ⟨(m : ℤ), by ring⟩ hB₂.2
      have h2 : (2 : ℤ) ∣ (B₁ : ℤ) ^ 2 - (B₂ : ℤ) ^ 2 :=
        dvd_trans (by norm_num : (2 : ℤ) ∣ 4) (by convert dvd_sub h41 h42 using 1; ring)
      exact mod_two_eq_of_sq_sub_dvd h2
    have hq1_lt : B₁ / m < 2 := Nat.div_lt_of_lt_mul (by linarith [hB₁.1])
    have hq2_lt : B₂ / m < 2 := Nat.div_lt_of_lt_mul (by linarith [hB₂.1])
    have h1 := Nat.div_add_mod B₁ m
    have h2 := Nat.div_add_mod B₂ m
    rcases hodd with ⟨k, rfl⟩
    set q1 := B₁ / (2 * k + 1)
    set q2 := B₂ / (2 * k + 1)
    interval_cases q1 <;> interval_cases q2 <;> omega
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_range, ← Int.dvd_iff_emod_eq_zero] at hx
    let B := if ((x : ℤ) % 2 = D % 2) then x else x + m
    have hB_lt : B < 2 * m := by
      dsimp only [B]; split_ifs <;> omega
    have hB_mod : B % m = x := by
      dsimp only [B]; split_ifs
      · exact Nat.mod_eq_of_lt hx.1
      · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hx.1]
    have hB_par : (B : ℤ) % 2 = D % 2 := by
      dsimp only [B]; split_ifs with h
      · exact h
      · rcases hodd with ⟨k, rfl⟩; push_cast; omega
    have hB_4 : (4 : ℤ) ∣ (B : ℤ) ^ 2 - D := by
      rcases hD with h0 | h1
      · have : (B : ℤ) % 2 = 0 := by omega
        obtain ⟨t, ht⟩ : (2 : ℤ) ∣ (B : ℤ) := Int.dvd_iff_emod_eq_zero.mpr this
        rw [ht]
        have : (2 * t) ^ 2 - D = 4 * (t ^ 2) - D := by ring
        rw [this]; omega
      · have hB1 : (B : ℤ) % 2 = 1 := by omega
        have hsq4 : ((B : ℤ) ^ 2) % 4 = 1 := by
          obtain ⟨q, hq⟩ : (2 : ℤ) ∣ (B : ℤ) - 1 :=
            Int.dvd_iff_emod_eq_zero.mpr (by omega)
          have hB_eq : (B : ℤ) = 2 * q + 1 := by linarith
          rw [hB_eq]
          have : (2 * q + 1) ^ 2 = 4 * (q ^ 2 + q) + 1 := by ring
          rw [this]; omega
        omega
    have hB_m : (m : ℤ) ∣ (B : ℤ) ^ 2 - D := by
      dsimp only [B]; split_ifs
      · exact hx.2
      · push_cast
        have heq : ((x : ℤ) + (m : ℤ)) ^ 2 - D =
            ((x : ℤ) ^ 2 - D) + (m : ℤ) * (2 * (x : ℤ) + (m : ℤ)) := by ring
        rw [heq]
        exact dvd_add hx.2 (dvd_mul_right _ _)
    have hcop : IsCoprime (4 : ℤ) (m : ℤ) := by
      have hc : Nat.Coprime 4 m := by
        have h2 : Nat.Coprime 2 m := (Nat.coprime_two_left).mpr hodd
        simpa using h2.pow_left 2
      exact (Nat.isCoprime_iff_coprime (m := 4) (n := m)).mpr hc
    exact ⟨B, quadCongCount_mem_iff.mpr ⟨hB_lt, hcop.mul_dvd hB_4 hB_m⟩, hB_mod⟩

private lemma sqCountMod_prime_pow_of_dvd {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    {p : ℕ} (hp : p.Prime) (hodd : Odd p) (hdvd : (p : ℤ) ∣ D) :
    sqCountMod D p = 1 ∧ ∀ k ≥ 2, sqCountMod D (p ^ k) = 0 := by
  constructor
  · unfold sqCountMod
    have heq : (Finset.range p).filter
        (fun x : ℕ ↦ ((x : ℤ) ^ 2 - D) % (p : ℤ) = 0) = {0} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton,
        ← Int.dvd_iff_emod_eq_zero]
      constructor
      · intro ⟨hx, hd⟩
        have hpx2 : (p : ℤ) ∣ (x : ℤ) ^ 2 := by
          have := dvd_add hd hdvd
          simpa using this
        have hpx : (p : ℤ) ∣ (x : ℤ) :=
          (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_of_dvd_pow hpx2
        have hpx_nat : p ∣ x := Int.ofNat_dvd.mp hpx
        exact Nat.eq_zero_of_dvd_of_lt hpx_nat hx
      · rintro rfl
        exact ⟨hp.pos, by simpa using dvd_neg.mpr hdvd⟩
    rw [heq, Finset.card_singleton]
  · intro k hk
    unfold sqCountMod
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hmod
    have hdk : ((p ^ k : ℕ) : ℤ) ∣ (x : ℤ) ^ 2 - D := Int.dvd_iff_emod_eq_zero.mpr hmod
    have hd2 : (p : ℤ) ^ 2 ∣ (x : ℤ) ^ 2 - D := by
      have hpow : p ^ 2 ∣ p ^ k := Nat.pow_dvd_pow p hk
      exact dvd_trans (by simpa using Int.ofNat_dvd.mpr hpow) hdk
    have hpx2 : (p : ℤ) ∣ (x : ℤ) ^ 2 := by
      have hdp : (p : ℤ) ∣ (x : ℤ) ^ 2 - D := dvd_trans ⟨(p : ℤ), by ring⟩ hd2
      have := dvd_add hdp hdvd
      simpa using this
    have hpx : (p : ℤ) ∣ (x : ℤ) :=
      (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_of_dvd_pow hpx2
    have hpx_sq : (p : ℤ) ^ 2 ∣ (x : ℤ) ^ 2 := pow_dvd_pow_of_dvd hpx 2
    have hp2D : (p : ℤ) ^ 2 ∣ D := by
      have := dvd_sub hpx_sq hd2
      simpa using this
    exact hD.2.2 p hp hodd hp2D

private lemma sqCountMod_prime_pow_lift {D : ℤ} {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hndvd : ¬ (p : ℤ) ∣ D) :
    ∀ k ≥ 1, sqCountMod D (p ^ (k + 1)) = sqCountMod D (p ^ k) := by
  intro k hk
  let _ : Fact p.Prime := ⟨hp⟩
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  unfold sqCountMod
  refine Finset.card_bij (fun x _ ↦ x % p ^ k) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_range, ← Int.dvd_iff_emod_eq_zero] at hx ⊢
    refine ⟨Nat.mod_lt _ hpk_pos, ?_⟩
    have hdk : ((p ^ k : ℕ) : ℤ) ∣ (x : ℤ) ^ 2 - D :=
      dvd_trans ⟨(p : ℤ), by push_cast; ring⟩ hx.2
    have hsub : ((p ^ k : ℕ) : ℤ) ∣ (x : ℤ) - ((x % p ^ k : ℕ) : ℤ) := by
      rw [← Int.modEq_iff_dvd]
      exact Int.natCast_modEq_iff.mpr (Nat.mod_modEq x (p ^ k))
    obtain ⟨t, ht⟩ := hsub
    have heq : ((x % p ^ k : ℕ) : ℤ) ^ 2 - D =
        ((x : ℤ) ^ 2 - D) -
          ((p ^ k : ℕ) : ℤ) * (t * ((x : ℤ) + ((x % p ^ k : ℕ) : ℤ))) := by
      have : (x : ℤ) = ((x % p ^ k : ℕ) : ℤ) + ((p ^ k : ℕ) : ℤ) * t := by linarith
      rw [this]; ring
    rw [heq]
    exact dvd_sub hdk (dvd_mul_right _ _)
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [Finset.mem_filter, Finset.mem_range, ← Int.dvd_iff_emod_eq_zero] at hx₁ hx₂
    have h1 := Nat.div_add_mod x₁ (p ^ k)
    have h2 := Nat.div_add_mod x₂ (p ^ k)
    have hq1_lt : x₁ / p ^ k < p := by
      have : x₁ < p ^ k * p := by simpa [pow_succ] using hx₁.1
      exact Nat.div_lt_of_lt_mul (by linarith)
    have hq2_lt : x₂ / p ^ k < p := by
      have : x₂ < p ^ k * p := by simpa [pow_succ] using hx₂.1
      exact Nat.div_lt_of_lt_mul (by linarith)
    have hdiff : ((p ^ (k + 1) : ℕ) : ℤ) ∣ (x₁ : ℤ) ^ 2 - (x₂ : ℤ) ^ 2 := by
      have := dvd_sub hx₁.2 hx₂.2
      convert this using 1; ring
    have hfact : (x₁ : ℤ) ^ 2 - (x₂ : ℤ) ^ 2 =
        ((p ^ k : ℕ) : ℤ) * (((x₁ / p ^ k : ℕ) : ℤ) - ((x₂ / p ^ k : ℕ) : ℤ)) *
          ((x₁ : ℤ) + (x₂ : ℤ)) := by
      have h1z : (x₁ : ℤ) =
          ((p ^ k : ℕ) : ℤ) * ((x₁ / p ^ k : ℕ) : ℤ) + ((x₁ % p ^ k : ℕ) : ℤ) := by
        exact_mod_cast h1.symm
      have h2z : (x₂ : ℤ) =
          ((p ^ k : ℕ) : ℤ) * ((x₂ / p ^ k : ℕ) : ℤ) + ((x₁ % p ^ k : ℕ) : ℤ) := by
        rw [heq]; exact_mod_cast h2.symm
      rw [h1z, h2z]; ring
    rw [hfact] at hdiff
    have hp_dvd : (p : ℤ) ∣
        (((x₁ / p ^ k : ℕ) : ℤ) - ((x₂ / p ^ k : ℕ) : ℤ)) *
          ((x₁ : ℤ) + (x₂ : ℤ)) := by
      obtain ⟨t, ht⟩ := hdiff
      refine ⟨t, ?_⟩
      have hne : ((p ^ k : ℕ) : ℤ) ≠ 0 := by positivity
      have hpow : ((p ^ (k + 1) : ℕ) : ℤ) = ((p ^ k : ℕ) : ℤ) * (p : ℤ) := by
        push_cast; ring
      rw [hpow] at ht
      exact mul_left_cancel₀ hne (by linarith)
    have hp_not_sum : ¬ (p : ℤ) ∣ (x₁ : ℤ) + (x₂ : ℤ) := by
      intro hps
      have hsub : (p : ℤ) ∣ (x₁ : ℤ) - (x₂ : ℤ) := by
        have hpk_div : (p : ℤ) ∣ ((p ^ k : ℕ) : ℤ) :=
          Int.ofNat_dvd.mpr (dvd_pow_self p (by omega))
        have hpk_sub : ((p ^ k : ℕ) : ℤ) ∣ (x₁ : ℤ) - (x₂ : ℤ) := by
          rw [← Int.modEq_iff_dvd]
          exact (Int.natCast_modEq_iff.mpr heq).symm
        exact dvd_trans hpk_div hpk_sub
      have h2x1 : (p : ℤ) ∣ 2 * (x₁ : ℤ) := by
        have := dvd_add hps hsub
        convert this using 1; ring
      have hp_prime : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
      have hp2 : ¬ (p : ℤ) ∣ 2 := by
        intro h2
        have : p ∣ 2 := Int.ofNat_dvd.mp h2
        have hple := Nat.le_of_dvd (by omega) this
        have hpge := hp.two_le
        rcases hodd with ⟨m, rfl⟩
        omega
      have hpx1 : (p : ℤ) ∣ (x₁ : ℤ) := (hp_prime.dvd_or_dvd h2x1).resolve_left hp2
      have hpD : (p : ℤ) ∣ D := by
        have hpx1_sq : (p : ℤ) ∣ (x₁ : ℤ) ^ 2 := dvd_trans hpx1 ⟨(x₁ : ℤ), by ring⟩
        have hpd : (p : ℤ) ∣ (x₁ : ℤ) ^ 2 - D :=
          dvd_trans (Int.ofNat_dvd.mpr (dvd_pow_self p (by omega))) hx₁.2
        have := dvd_sub hpx1_sq hpd
        simpa using this
      exact hndvd hpD
    have hp_prime : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hq_div : (p : ℤ) ∣ ((x₁ / p ^ k : ℕ) : ℤ) - ((x₂ / p ^ k : ℕ) : ℤ) :=
      (hp_prime.dvd_or_dvd hp_dvd).resolve_right hp_not_sum
    have hq_eq : x₁ / p ^ k = x₂ / p ^ k := by
      obtain ⟨t, ht⟩ := hq_div
      have h1lt : ((x₁ / p ^ k : ℕ) : ℤ) < (p : ℤ) := Nat.cast_lt.mpr hq1_lt
      have h2lt : ((x₂ / p ^ k : ℕ) : ℤ) < (p : ℤ) := Nat.cast_lt.mpr hq2_lt
      have h1nn : (0 : ℤ) ≤ ((x₁ / p ^ k : ℕ) : ℤ) := Nat.cast_nonneg _
      have h2nn : (0 : ℤ) ≤ ((x₂ / p ^ k : ℕ) : ℤ) := Nat.cast_nonneg _
      have ht0 : t = 0 := by nlinarith
      rw [ht0, mul_zero] at ht
      have hzeq : ((x₁ / p ^ k : ℕ) : ℤ) = ((x₂ / p ^ k : ℕ) : ℤ) := by linarith
      exact Nat.cast_injective hzeq
    rw [← h1, ← h2, hq_eq, heq]
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_range, ← Int.dvd_iff_emod_eq_zero] at hx
    obtain ⟨q, hq⟩ := hx.2
    have hpx_ne : ((2 * (x : ℤ) : ℤ) : ZMod p) ≠ 0 := by
      intro hzero
      have hpdvd : (p : ℤ) ∣ 2 * (x : ℤ) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * (x : ℤ)) p).mp hzero
      have hp_prime : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
      have hp2 : ¬ (p : ℤ) ∣ 2 := by
        intro h2
        have : p ∣ 2 := Int.ofNat_dvd.mp h2
        have hple := Nat.le_of_dvd (by omega) this
        have hpge := hp.two_le
        rcases hodd with ⟨m, rfl⟩
        omega
      have hpx : (p : ℤ) ∣ (x : ℤ) := (hp_prime.dvd_or_dvd hpdvd).resolve_left hp2
      have hpd : (p : ℤ) ∣ (x : ℤ) ^ 2 - D :=
        dvd_trans (Int.ofNat_dvd.mpr (dvd_pow_self p (by omega))) ⟨q, hq⟩
      have hpD : (p : ℤ) ∣ D := by
        have hpx_sq : (p : ℤ) ∣ (x : ℤ) ^ 2 := dvd_trans hpx ⟨(x : ℤ), by ring⟩
        have := dvd_sub hpx_sq hpd
        simpa using this
      exact hndvd hpD
    let tz : ZMod p := -((q : ZMod p)) * (((2 * (x : ℤ) : ℤ) : ZMod p))⁻¹
    let t : ℕ := tz.val
    have ht_lt : t < p := ZMod.val_lt tz
    have ht_eq : (p : ℤ) ∣ q + 2 * (x : ℤ) * (t : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have ht_cast : ((t : ℕ) : ZMod p) = tz := ZMod.natCast_zmod_val tz
      have hmul : (((2 * (x : ℤ) : ℤ) : ZMod p)) * tz = -(q : ZMod p) := by
        dsimp only [tz]
        rw [mul_comm, mul_assoc, inv_mul_cancel₀ hpx_ne, mul_one]
      have hgoal : ((q + 2 * (x : ℤ) * (t : ℤ) : ℤ) : ZMod p) =
          (q : ZMod p) + (((2 * (x : ℤ) : ℤ) : ZMod p)) * ((t : ℕ) : ZMod p) := by
        push_cast; ring
      rw [hgoal, ht_cast, hmul, add_neg_cancel]
    refine ⟨x + p ^ k * t, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range, ← Int.dvd_iff_emod_eq_zero]
      refine ⟨?_, ?_⟩
      · calc x + p ^ k * t < p ^ k + p ^ k * t := Nat.add_lt_add_right hx.1 _
          _ = p ^ k * (t + 1) := by ring
          _ ≤ p ^ k * p := Nat.mul_le_mul_left _ ht_lt
          _ = p ^ (k + 1) := by rw [pow_succ]
      · obtain ⟨r, hr⟩ := ht_eq
        have hpk_div : (p : ℤ) ∣ ((p ^ k : ℕ) : ℤ) :=
          Int.ofNat_dvd.mpr (dvd_pow_self p (by omega))
        obtain ⟨u, hu⟩ := hpk_div
        have heq : ((x + p ^ k * t : ℕ) : ℤ) ^ 2 - D =
            ((p ^ (k + 1) : ℕ) : ℤ) * (r + u * (t : ℤ) ^ 2) := by
          push_cast
          have h1 : ((x : ℤ) + (p : ℤ) ^ k * (t : ℤ)) ^ 2 - D =
              ((x : ℤ) ^ 2 - D) + (p : ℤ) ^ k * (2 * (x : ℤ) * (t : ℤ)) +
                (p : ℤ) ^ k * (p : ℤ) ^ k * (t : ℤ) ^ 2 := by ring
          rw [h1, hq]
          have hcast : ((p ^ k : ℕ) : ℤ) = (p : ℤ) ^ k := by push_cast; rfl
          rw [hcast] at hu ⊢
          calc (p : ℤ) ^ k * q + (p : ℤ) ^ k * (2 * (x : ℤ) * (t : ℤ)) +
                  (p : ℤ) ^ k * (p : ℤ) ^ k * (t : ℤ) ^ 2
              = (p : ℤ) ^ k * (q + 2 * (x : ℤ) * (t : ℤ)) +
                  (p : ℤ) ^ k * ((p : ℤ) * u) * (t : ℤ) ^ 2 := by rw [← hu]; ring
            _ = (p : ℤ) ^ k * ((p : ℤ) * r) +
                  (p : ℤ) ^ k * ((p : ℤ) * u) * (t : ℤ) ^ 2 := by rw [hr]
            _ = (p : ℤ) ^ (k + 1) * (r + u * (t : ℤ) ^ 2) := by rw [pow_succ]; ring
        exact ⟨r + u * (t : ℤ) ^ 2, heq⟩
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx.1]

private lemma sqCountMod_prime_of_not_dvd {D : ℤ} {p : ℕ} [hp_fact : Fact p.Prime]
    (hodd : Odd p) (hndvd : ¬ (p : ℤ) ∣ D) :
    (legendreSym p D = 1 → sqCountMod D p = 2) ∧
    (legendreSym p D = -1 → sqCountMod D p = 0) := by
  have hp : p.Prime := hp_fact.out
  have hp2 : p ≠ 2 := by rcases hodd with ⟨m, rfl⟩; omega
  have hD0 : (D : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hcard : sqCountMod D p =
      ((Finset.univ : Finset (ZMod p)).filter fun x ↦ x ^ 2 = (D : ZMod p)).card := by
    unfold sqCountMod
    refine Finset.card_bij (fun x _ ↦ (x : ZMod p)) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_range, ← Int.dvd_iff_emod_eq_zero] at hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have h0 : (((x : ℤ) ^ 2 - D : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hx.2
      push_cast at h0
      exact sub_eq_zero.mp h0
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [Finset.mem_filter, Finset.mem_range] at hx₁ hx₂
      have hval := congrArg ZMod.val heq
      simpa [ZMod.val_natCast_of_lt hx₁.1, ZMod.val_natCast_of_lt hx₂.1] using hval
    · intro z hz
      rw [Finset.mem_filter] at hz
      refine ⟨z.val, ?_, ZMod.natCast_zmod_val z⟩
      rw [Finset.mem_filter, Finset.mem_range, ← Int.dvd_iff_emod_eq_zero]
      refine ⟨ZMod.val_lt z, ?_⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val z, hz.2, sub_self]
  constructor
  · intro hleg
    have hsq : IsSquare (D : ZMod p) := (legendreSym.eq_one_iff p hD0).mp hleg
    obtain ⟨r, hr⟩ := hsq
    have hr2 : r ^ 2 = (D : ZMod p) := by rw [sq, hr]
    have hr_ne : r ≠ 0 := by
      intro h0; rw [h0, zero_pow two_ne_zero] at hr2; exact hD0 hr2.symm
    have hne_neg : r ≠ -r := by
      intro h
      have h2r : (2 : ZMod p) * r = 0 := by
        calc (2 : ZMod p) * r = r + r := by ring
          _ = r + -r := by nth_rw 2 [h]
          _ = 0 := add_neg_cancel r
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h2z
        have h2d : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z
        have := Nat.le_of_dvd (by omega) h2d
        have := hp.two_le
        omega
      exact (mul_eq_zero.mp h2r).elim h2ne hr_ne
    have hset : ((Finset.univ : Finset (ZMod p)).filter fun x ↦ x ^ 2 = (D : ZMod p)) =
        {r, -r} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rw [← hr2, sq_eq_sq_iff_eq_or_eq_neg]
    rw [hcard, hset, Finset.card_pair hne_neg]
  · intro hleg
    have hnsq : ¬ IsSquare (D : ZMod p) := (legendreSym.eq_neg_one_iff p).mp hleg
    rw [hcard, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    exact hnsq ⟨x, by rw [← sq, hx]⟩

/-! ### Prime-Power Identity and Global Divisor-Sum Theorem -/

private lemma sum_neg_one_pow_two_mul_add_one (m : ℕ) :
    ∑ i ∈ Finset.range (2 * m + 1), (-1 : ℤ) ^ i = 1 := by
  induction m with
  | zero => simp
  | succ m ihm =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ihm]
    have h1 : (-1 : ℤ) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, (even_two_mul m).neg_one_pow]; ring
    have h2 : (-1 : ℤ) ^ (2 * m + 2) = 1 := by
      rw [pow_succ, h1]; ring
    rw [h1, h2]; ring

private lemma sum_neg_one_pow_two_mul_add_two (m : ℕ) :
    ∑ i ∈ Finset.range (2 * m + 2), (-1 : ℤ) ^ i = 0 := by
  rw [Finset.sum_range_succ, sum_neg_one_pow_two_mul_add_one]
  have h1 : (-1 : ℤ) ^ (2 * m + 1) = -1 := by
    rw [pow_succ, (even_two_mul m).neg_one_pow]; ring
  rw [h1]; ring

private lemma sum_sqDiv_quadCongCount_prime_pow {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, fundamentalDiscriminantChar D hD d =
      ∑ g ∈ (p ^ e).divisors.filter (fun g ↦ g ^ 2 ∣ p ^ e),
        (quadCongCount D (p ^ e / g ^ 2) : ℤ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  -- Rewrite LHS as ∑ i ∈ range (e + 1), χ(p)^i
  have hlhs : ∑ d ∈ (p ^ e).divisors, fundamentalDiscriminantChar D hD d =
      ∑ i ∈ Finset.range (e + 1), (fundamentalDiscriminantChar D hD p) ^ i := by
    rw [Nat.sum_divisors_prime_pow hp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_pow, map_pow]
  -- Rewrite RHS as ∑ j ∈ range (e / 2 + 1), quadCongCount D (p ^ (e - 2 * j))
  have hrhs : ∑ g ∈ (p ^ e).divisors.filter (fun g ↦ g ^ 2 ∣ p ^ e),
        (quadCongCount D (p ^ e / g ^ 2) : ℤ) =
      ∑ j ∈ Finset.range (e / 2 + 1), (quadCongCount D (p ^ (e - 2 * j)) : ℤ) := by
    refine (Finset.sum_bij (fun j _ ↦ p ^ j) ?_ ?_ ?_ ?_).symm
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨Nat.pow_dvd_pow p (by omega), pow_ne_zero e hp.ne_zero⟩, ?_⟩
      rw [← pow_mul]
      exact Nat.pow_dvd_pow p (by omega)
    · intro j₁ _ j₂ _ heq
      exact Nat.pow_right_injective hp.two_le heq
    · intro g hg
      rw [Finset.mem_filter, Nat.mem_divisors] at hg
      obtain ⟨j, hj_le, rfl⟩ := (Nat.dvd_prime_pow hp).mp hg.1.1
      rw [← pow_mul] at hg
      have h2j : 2 * j ≤ e := by
        have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hg.2
        linarith
      exact ⟨j, Finset.mem_range.mpr (by omega), rfl⟩
    · intro j hj
      rw [Finset.mem_range] at hj
      have h2j : 2 * j ≤ e := by omega
      rw [← pow_mul, mul_comm j 2, Nat.pow_div h2j hp.pos]
  rw [hlhs, hrhs]
  have hq0 : quadCongCount D (p ^ 0) = 1 := by
    simpa using quadCongCount_one hD.emod_four_eq_zero_or_one
  -- Helper lemmas for summing over range (e/2 + 1) when quadCongCount is constant on k ≥ 1
  have hsum_two : ∀ (f : ℕ → ℕ), f 0 = 1 → (∀ k ≥ 1, f k = 2) →
      ∑ j ∈ Finset.range (e / 2 + 1), (f (e - 2 * j) : ℤ) = (e : ℤ) + 1 := by
    intro f hf0 hf1
    rcases Nat.even_or_odd e with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm : (m + m) / 2 = m := by omega
      rw [hm, Finset.sum_range_succ]
      have hlast : m + m - 2 * m = 0 := by omega
      rw [hlast, hf0]
      have hprev : ∑ j ∈ Finset.range m, (f (m + m - 2 * j) : ℤ) =
          ∑ _j ∈ Finset.range m, (2 : ℤ) :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [Finset.mem_range] at hj; rw [hf1 _ (by omega)]; norm_num
      rw [hprev, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; ring
    · have hm : (2 * m + 1) / 2 = m := by omega
      rw [hm]
      have hall : ∑ j ∈ Finset.range (m + 1), (f (2 * m + 1 - 2 * j) : ℤ) =
          ∑ _j ∈ Finset.range (m + 1), (2 : ℤ) :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [Finset.mem_range] at hj; rw [hf1 _ (by omega)]; norm_num
      rw [hall, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; ring
  have hsum_zero : ∀ (f : ℕ → ℕ), f 0 = 1 → (∀ k ≥ 1, f k = 0) →
      ∑ j ∈ Finset.range (e / 2 + 1), (f (e - 2 * j) : ℤ) =
        ∑ i ∈ Finset.range (e + 1), (-1 : ℤ) ^ i := by
    intro f hf0 hf1
    rcases Nat.even_or_odd e with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm : (m + m) / 2 = m := by omega
      rw [hm, Finset.sum_range_succ]
      have hlast : m + m - 2 * m = 0 := by omega
      rw [hlast, hf0]
      have hprev : ∑ j ∈ Finset.range m, (f (m + m - 2 * j) : ℤ) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [Finset.mem_range] at hj; rw [hf1 _ (by omega)]; norm_num
      rw [hprev, zero_add, show m + m + 1 = 2 * m + 1 by omega,
        sum_neg_one_pow_two_mul_add_one]
      norm_num
    · have hm : (2 * m + 1) / 2 = m := by omega
      rw [hm]
      have hprev : ∑ j ∈ Finset.range (m + 1), (f (2 * m + 1 - 2 * j) : ℤ) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [Finset.mem_range] at hj; rw [hf1 _ (by omega)]; norm_num
      rw [hprev, show 2 * m + 1 + 1 = 2 * m + 2 by omega,
        sum_neg_one_pow_two_mul_add_two]
  have hsum_ram : ∀ (f : ℕ → ℕ), f 0 = 1 → f 1 = 1 → (∀ k ≥ 2, f k = 0) →
      ∑ j ∈ Finset.range (e / 2 + 1), (f (e - 2 * j) : ℤ) = 1 := by
    intro f hf0 hf1 hf2
    rcases Nat.even_or_odd e with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm : (m + m) / 2 = m := by omega
      rw [hm, Finset.sum_range_succ]
      have hlast : m + m - 2 * m = 0 := by omega
      rw [hlast, hf0]
      have hprev : ∑ j ∈ Finset.range m, (f (m + m - 2 * j) : ℤ) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [Finset.mem_range] at hj; rw [hf2 _ (by omega)]; norm_num
      rw [hprev]; norm_num
    · have hm : (2 * m + 1) / 2 = m := by omega
      rw [hm, Finset.sum_range_succ]
      have hlast : 2 * m + 1 - 2 * m = 1 := by omega
      rw [hlast, hf1]
      have hprev : ∑ j ∈ Finset.range m, (f (2 * m + 1 - 2 * j) : ℤ) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [Finset.mem_range] at hj; rw [hf2 _ (by omega)]; norm_num
      rw [hprev]; norm_num
  have hsum_zero_pow : ∑ i ∈ Finset.range (e + 1), (0 : ℤ) ^ i = 1 := by
    rw [Finset.sum_range_succ']
    simp
  -- Split into p = 2 and odd primes p
  by_cases hp2 : p = 2
  · subst hp2
    have hχ2 : fundamentalDiscriminantChar D hD (2 : ℕ) = ZMod.χ₈ (D : ZMod 8) := by
      simp [fundamentalDiscriminantChar_two]
    rw [hχ2, ZMod.χ₈_int_eq_if_mod_eight]
    rcases hD.emod_four_eq_zero_or_one with h0 | h1
    · have h8 : D % 8 = 0 ∨ D % 8 = 4 := by omega
      have hval : (if D % 2 = 0 then (0 : ℤ)
          else if D % 8 = 1 ∨ D % 8 = 7 then 1 else -1) = 0 := by
        split_ifs <;> omega
      rw [hval, hsum_zero_pow]
      obtain ⟨hq1, hq2⟩ := quadCongCount_two_pow_of_even hD h0
      exact (hsum_ram (fun k ↦ quadCongCount D (2 ^ k)) hq0 (by simpa using hq1) hq2).symm
    · have h8 : D % 8 = 1 ∨ D % 8 = 5 := by omega
      rcases h8 with h81 | h85
      · have hval : (if D % 2 = 0 then (0 : ℤ)
            else if D % 8 = 1 ∨ D % 8 = 7 then 1 else -1) = 1 := by
          split_ifs <;> omega
        rw [hval]
        simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        rw [hsum_two (fun k ↦ quadCongCount D (2 ^ k)) hq0
          (quadCongCount_two_pow_of_mod_eight_eq_one h81)]
        push_cast; ring
      · have hval : (if D % 2 = 0 then (0 : ℤ)
            else if D % 8 = 1 ∨ D % 8 = 7 then 1 else -1) = -1 := by
          split_ifs <;> omega
        rw [hval]
        exact (hsum_zero (fun k ↦ quadCongCount D (2 ^ k)) hq0
          (fun k hk ↦ quadCongCount_two_pow_of_mod_eight_eq_five h85 hk)).symm
  · have hodd : Odd p := hp.odd_of_ne_two hp2
    have hχp : fundamentalDiscriminantChar D hD (p : ℕ) = legendreSym p D := by
      simpa using fundamentalDiscriminantChar_natCast_eq_legendreSym hD hp2
    rw [hχp]
    have hq_eq : ∀ k : ℕ, quadCongCount D (p ^ k) = sqCountMod D (p ^ k) := fun k ↦
      quadCongCount_eq_sqCountMod_of_odd hD.emod_four_eq_zero_or_one (hodd.pow)
    by_cases hdvd : (p : ℤ) ∣ D
    · have hleg0 : legendreSym p D = 0 :=
        (legendreSym.eq_zero_iff p D).mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mpr hdvd)
      rw [hleg0, hsum_zero_pow]
      obtain ⟨hs1, hs2⟩ := sqCountMod_prime_pow_of_dvd hD hp hodd hdvd
      have h1 : quadCongCount D (p ^ 1) = 1 := by rw [hq_eq 1, pow_one, hs1]
      have h2 : ∀ k ≥ 2, quadCongCount D (p ^ k) = 0 := fun k hk ↦ by rw [hq_eq k, hs2 k hk]
      exact (hsum_ram (fun k ↦ quadCongCount D (p ^ k)) hq0 h1 h2).symm
    · have hlift := sqCountMod_prime_pow_lift hp hodd hdvd
      have hconst : ∀ k ≥ 1, quadCongCount D (p ^ k) = sqCountMod D p := by
        intro k hk
        rw [hq_eq k]
        induction k, hk using Nat.le_induction with
        | base => simp
        | succ k hk ih => rw [hlift k hk, ih]
      obtain ⟨hleg1, hlegm1⟩ := sqCountMod_prime_of_not_dvd hodd hdvd
      have hD_ne : (D : ZMod p) ≠ 0 := by
        rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      rcases legendreSym.eq_one_or_neg_one p hD_ne with h1 | hm1
      · rw [h1]
        simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        rw [hsum_two (fun k ↦ quadCongCount D (p ^ k)) hq0
          (fun k hk ↦ by rw [hconst k hk, hleg1 h1])]
        push_cast; ring
      · rw [hm1]
        exact (hsum_zero (fun k ↦ quadCongCount D (p ^ k)) hq0
          (fun k hk ↦ by rw [hconst k hk, hlegm1 hm1])).symm

/-- **Fundamental-discriminant divisor-sum identity**: for every fundamental discriminant $D$ and
every positive integer $n \ge 1$,
$$\sum_{d \mid n} \chi_D(d) = \sum_{g^2 \mid n} N_D(n / g^2).$$ -/
theorem sum_divisors_fundamentalDiscriminantChar_eq_sum_quadCongCount {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, fundamentalDiscriminantChar D hD d =
      ∑ g ∈ n.divisors.filter (fun g ↦ g ^ 2 ∣ n),
        (quadCongCount D (n / g ^ 2) : ℤ) := by
  let f : ℕ → ℤ := fun m ↦ ∑ d ∈ m.divisors, fundamentalDiscriminantChar D hD d
  let G : ℕ → ℤ := fun m ↦
    ∑ g ∈ m.divisors.filter (fun g ↦ g ^ 2 ∣ m), (quadCongCount D (m / g ^ 2) : ℤ)
  change f n = G n
  have hf_mul : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a * b) = f a * f b := by
    intro a b ha hb hcop
    dsimp only [f]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine (Finset.sum_bij (fun p _ ↦ p.1 * p.2) ?_ ?_ ?_ ?_).symm
    · intro p hp
      rw [Finset.mem_product] at hp
      rw [Nat.mem_divisors]
      exact ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hp.1) (Nat.dvd_of_mem_divisors hp.2),
        Nat.mul_ne_zero ha.ne' hb.ne'⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_product] at hp₁ hp₂
      have hd1 : p₁.1 ∣ a := Nat.dvd_of_mem_divisors hp₁.1
      have hd2 : p₂.1 ∣ a := Nat.dvd_of_mem_divisors hp₂.1
      have he1 : p₁.2 ∣ b := Nat.dvd_of_mem_divisors hp₁.2
      have he2 : p₂.2 ∣ b := Nat.dvd_of_mem_divisors hp₂.2
      have hc12 : Nat.Coprime p₁.1 p₂.2 := (hcop.coprime_dvd_left hd1).coprime_dvd_right he2
      have hc21 : Nat.Coprime p₂.1 p₁.2 := (hcop.coprime_dvd_left hd2).coprime_dvd_right he1
      have h1 : p₁.1 = p₂.1 := Nat.dvd_antisymm
        (hc12.dvd_of_dvd_mul_right ⟨p₁.2, by linarith⟩)
        (hc21.dvd_of_dvd_mul_right ⟨p₂.2, by linarith⟩)
      have h2 : p₁.2 = p₂.2 := Nat.dvd_antisymm
        (hc21.symm.dvd_of_dvd_mul_left ⟨p₁.1, by linarith⟩)
        (hc12.symm.dvd_of_dvd_mul_left ⟨p₂.1, by linarith⟩)
      exact Prod.ext h1 h2
    · intro d hd
      rw [Nat.mem_divisors] at hd
      let d₁ := Nat.gcd d a
      let d₂ := Nat.gcd d b
      have hd_eq : d = d₁ * d₂ := by
        have h1 : d₁ * d₂ = Nat.gcd d (a * b) := (Nat.Coprime.gcd_mul d hcop).symm
        rw [h1, Nat.gcd_eq_left hd.1]
      refine ⟨(d₁, d₂), ?_, hd_eq.symm⟩
      rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
      exact ⟨⟨Nat.gcd_dvd_right d a, ha.ne'⟩, ⟨Nat.gcd_dvd_right d b, hb.ne'⟩⟩
    · intro p _
      rw [Nat.cast_mul, map_mul]
  have hG_mul : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → G (a * b) = G a * G b := by
    intro a b ha hb hcop
    dsimp only [G]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine (Finset.sum_bij (fun p _ ↦ p.1 * p.2) ?_ ?_ ?_ ?_).symm
    · intro p hp
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
      rw [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hp.1.1) (Nat.dvd_of_mem_divisors hp.2.1),
        Nat.mul_ne_zero ha.ne' hb.ne'⟩, ?_⟩
      rw [mul_pow]
      exact mul_dvd_mul hp.1.2 hp.2.2
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp₁ hp₂
      have hd1 : p₁.1 ∣ a := Nat.dvd_of_mem_divisors hp₁.1.1
      have hd2 : p₂.1 ∣ a := Nat.dvd_of_mem_divisors hp₂.1.1
      have he1 : p₁.2 ∣ b := Nat.dvd_of_mem_divisors hp₁.2.1
      have he2 : p₂.2 ∣ b := Nat.dvd_of_mem_divisors hp₂.2.1
      have hc12 : Nat.Coprime p₁.1 p₂.2 := (hcop.coprime_dvd_left hd1).coprime_dvd_right he2
      have hc21 : Nat.Coprime p₂.1 p₁.2 := (hcop.coprime_dvd_left hd2).coprime_dvd_right he1
      have h1 : p₁.1 = p₂.1 := Nat.dvd_antisymm
        (hc12.dvd_of_dvd_mul_right ⟨p₁.2, by linarith⟩)
        (hc21.dvd_of_dvd_mul_right ⟨p₂.2, by linarith⟩)
      have h2 : p₁.2 = p₂.2 := Nat.dvd_antisymm
        (hc21.symm.dvd_of_dvd_mul_left ⟨p₁.1, by linarith⟩)
        (hc12.symm.dvd_of_dvd_mul_left ⟨p₂.1, by linarith⟩)
      exact Prod.ext h1 h2
    · intro g hg
      rw [Finset.mem_filter, Nat.mem_divisors] at hg
      let g₁ := Nat.gcd g a
      let g₂ := Nat.gcd g b
      have hg_eq : g = g₁ * g₂ := by
        have h1 : g₁ * g₂ = Nat.gcd g (a * b) := (Nat.Coprime.gcd_mul g hcop).symm
        rw [h1, Nat.gcd_eq_left hg.1.1]
      have hsq : g₁ ^ 2 * g₂ ^ 2 ∣ a * b := by
        rw [← mul_pow, ← hg_eq]; exact hg.2
      have hg1_dvd : g₁ ^ 2 ∣ a :=
        ((hcop.coprime_dvd_left (Nat.gcd_dvd_right g a)).pow_left 2).dvd_of_dvd_mul_right
          (dvd_trans (dvd_mul_right _ _) hsq)
      have hg2_dvd : g₂ ^ 2 ∣ b :=
        ((hcop.symm.coprime_dvd_left (Nat.gcd_dvd_right g b)).pow_left 2).dvd_of_dvd_mul_right
          (by rw [mul_comm b a]; exact dvd_trans (dvd_mul_left (g₂ ^ 2) (g₁ ^ 2)) hsq)
      refine ⟨(g₁, g₂), ?_, hg_eq.symm⟩
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter, Nat.mem_divisors,
        Nat.mem_divisors]
      exact ⟨⟨⟨Nat.gcd_dvd_right g a, ha.ne'⟩, hg1_dvd⟩,
        ⟨⟨Nat.gcd_dvd_right g b, hb.ne'⟩, hg2_dvd⟩⟩
    · intro p hp
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
      have hdiv : a * b / (p.1 * p.2) ^ 2 = (a / p.1 ^ 2) * (b / p.2 ^ 2) := by
        rw [mul_pow]
        obtain ⟨u, hu⟩ := hp.1.2
        obtain ⟨v, hv⟩ := hp.2.2
        have hp1_pos : 0 < p.1 ^ 2 :=
          pow_pos (Nat.pos_of_mem_divisors hp.1.1) 2
        have hp2_pos : 0 < p.2 ^ 2 :=
          pow_pos (Nat.pos_of_mem_divisors hp.2.1) 2
        rw [hu, hv, Nat.mul_div_cancel_left _ hp1_pos, Nat.mul_div_cancel_left _ hp2_pos]
        rw [show p.1 ^ 2 * u * (p.2 ^ 2 * v) = (p.1 ^ 2 * p.2 ^ 2) * (u * v) by ring,
          Nat.mul_div_cancel_left _ (mul_pos hp1_pos hp2_pos)]
      have hcop_q : Nat.Coprime (a / p.1 ^ 2) (b / p.2 ^ 2) :=
        (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hp.1.2)).coprime_dvd_right
          (Nat.div_dvd_of_dvd hp.2.2)
      have ha_q : 0 < a / p.1 ^ 2 :=
        Nat.div_pos (Nat.le_of_dvd ha hp.1.2) (pow_pos (Nat.pos_of_mem_divisors hp.1.1) 2)
      have hb_q : 0 < b / p.2 ^ 2 :=
        Nat.div_pos (Nat.le_of_dvd hb hp.2.2) (pow_pos (Nat.pos_of_mem_divisors hp.2.1) 2)
      rw [hdiv, quadCongCount_mul D ha_q hb_q hcop_q, Nat.cast_mul]
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    dsimp only [f, G]
    have h1 : (1 : ℕ).divisors.filter (fun g ↦ g ^ 2 ∣ 1) = {1} := by decide
    rw [h1, Nat.divisors_one, Finset.sum_singleton, Finset.sum_singleton]
    simp [quadCongCount_one hD.emod_four_eq_zero_or_one]
  | prime_pow p k hp _ =>
    exact sum_sqDiv_quadCongCount_prime_pow hD hp k
  | coprime a b ha hb hcop iha ihb =>
    rw [hf_mul a b (by omega) (by omega) hcop, hG_mul a b (by omega) (by omega) hcop,
      iha (by omega), ihb (by omega)]

end PaperLib.NumberTheory
