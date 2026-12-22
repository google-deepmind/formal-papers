/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.Diophantine.NonnegLinear
import PaperLib.NumberTheory.Diophantine.SquaresProgression

/-!
# Euler's Theorem on Products of Four Terms in Arithmetic Progression

This module proves Euler's theorem that the product $c(c + \delta)(c + 2\delta)(c + 3\delta)$ of
four positive integers in arithmetic progression with $\gcd(c, \delta) = 1$ is never a perfect
square. The proof combines the four-squares-in-arithmetic-progression theorem from
`PaperLib.NumberTheory.Diophantine.SquaresProgression` with a Fermat infinite descent ruling out
simultaneous integer solutions to $p^2 + q^2 = r^2$ and $p^2 + 4q^2 = s^2$ with $\gcd(p, q) = 1$,
$p$ odd, and $q$ even.

## Main results

* `Nat.not_sq_add_sq_and_add_four_sq`: no positive coprime integers $p, q$ with $p$ odd and $q$
  even satisfy $p^2 + q^2 = r^2$ and $p^2 + 4q^2 = s^2$.
* `Nat.not_isSquare_four_ap_prod`: for $c, \delta \ge 1$ with `Nat.Coprime c δ`,
  `¬ IsSquare (c * (c + δ) * (c + 2 * δ) * (c + 3 * δ))`.
* `Int.not_isSquare_four_ap_prod`: integer counterpart for $0 < c$, $0 < \delta$, and
  `IsCoprime c δ`.
* `Nat.isSquare_four_ap_prod_zero_delta` and `Nat.isSquare_four_ap_prod_zero_start`: sharpness
  witnesses for $c \ge 1$ and $\delta \ge 1$.

## References

* L. Euler, *De resolutione aequationum per numeros rationales*; cf. L. E. Dickson, *History of the
  Theory of Numbers*, Vol. II, Ch. XXI–XXII, Carnegie Institution of Washington, 1920.
* `PaperLib.NumberTheory.Diophantine.SquaresProgression` (Fermat–Euler theorem on four squares in
  arithmetic progression).
* Franco Golfieri, Victor N. Schvöllner, *On the $Δ$-primitive squares conjecture*,
  arXiv:2611.11574 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Nat

private lemma sq_mod_four_eq_one_of_odd {n : ℕ} (hn : n % 2 = 1) : n ^ 2 % 4 = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
  have hsq : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
  omega

private lemma dvd_three_of_sq_add_sq_dvd {x y : ℕ} (h : 3 ∣ x ^ 2 + y ^ 2) :
    3 ∣ x ∧ 3 ∣ y := by
  have hmod : (x ^ 2 + y ^ 2) % 3 = 0 := Nat.mod_eq_zero_of_dvd h
  have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hy : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  have hmod' : ((x % 3) ^ 2 + (y % 3) ^ 2) % 3 = 0 := by
    simpa [Nat.add_mod, Nat.pow_mod] using hmod
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> simp [hx, hy] at hmod'
  exact ⟨Nat.dvd_of_mod_eq_zero hx, Nat.dvd_of_mod_eq_zero hy⟩

private lemma even_of_sq_add_odd_sq_eq_sq {p q r : ℕ} (hp : p % 2 = 1)
    (h : p ^ 2 + q ^ 2 = r ^ 2) : q % 2 = 0 := by
  by_contra hq
  have hp4 : p ^ 2 % 4 = 1 := sq_mod_four_eq_one_of_odd hp
  have hq4 : q ^ 2 % 4 = 1 := sq_mod_four_eq_one_of_odd (by omega)
  have hr4 : r ^ 2 % 4 = 0 ∨ r ^ 2 % 4 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one r with h0 | h1
    · obtain ⟨c, rfl⟩ : ∃ c, r = 2 * c := ⟨r / 2, by omega⟩
      left
      have hsq : (2 * c) ^ 2 = 4 * c ^ 2 := by ring
      omega
    · right
      exact sq_mod_four_eq_one_of_odd h1
  omega

private lemma odd_of_sq_eq_odd_add_even {p k s : ℕ} (hp : p % 2 = 1)
    (hs : p + 2 * k = s ^ 2) : s % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one s with h0 | h1
  · exfalso
    obtain ⟨b, rfl⟩ : ∃ b, s = 2 * b := ⟨s / 2, by omega⟩
    have hsq : (2 * b) ^ 2 = 2 * (2 * b ^ 2) := by ring
    omega
  · exact h1

private lemma odd_sq_mod_two {p : ℕ} (hp : p % 2 = 1) : p ^ 2 % 2 = 1 := by
  rw [Nat.pow_mod, hp]

private lemma isSquare_left_of_coprime_mul {a b : ℕ} (hab : a.Coprime b)
    (h : IsSquare (a * b)) : IsSquare a := by
  rcases h with ⟨w, hw⟩
  have hsq : a * b = w ^ 2 := by rw [hw, sq]
  by_cases ha0 : a = 0
  · subst ha0; exact ⟨0, by simp⟩
  by_cases hb0 : b = 0
  · subst hb0; simp only [Nat.coprime_zero_right] at hab; subst hab; exact ⟨1, by simp⟩
  refine Nat.isSquare_iff_even_factorization.mpr fun p hp ↦ ?_
  have heq : a.factorization p + b.factorization p = 2 * w.factorization p := by
    have h1 : (a * b).factorization p = (w ^ 2).factorization p := by rw [hsq]
    rwa [Nat.factorization_mul ha0 hb0, Nat.factorization_pow, FunLike.coe_add,
      FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
  have hdisj : a.factorization p = 0 ∨ b.factorization p = 0 := by
    by_contra hboth
    push Not at hboth
    have hpa : p ∣ a := (hp.dvd_iff_one_le_factorization ha0).mpr (Nat.pos_of_ne_zero hboth.1)
    have hpb : p ∣ b := (hp.dvd_iff_one_le_factorization hb0).mpr (Nat.pos_of_ne_zero hboth.2)
    exact hp.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
  rcases hdisj with ha | hb
  · rw [ha]; exact Even.zero
  · rw [hb, add_zero] at heq; exact ⟨w.factorization p, by omega⟩

private lemma isSquare_of_coprime_mul_isSquare {a b : ℕ} (hab : a.Coprime b)
    (h : IsSquare (a * b)) : IsSquare a ∧ IsSquare b :=
  ⟨isSquare_left_of_coprime_mul hab h,
    isSquare_left_of_coprime_mul hab.symm (mul_comm a b ▸ h)⟩

private lemma pythagorean_param_of_odd_add_four_sq {p m t : ℕ}
    (hm1 : 1 ≤ m) (hcop : p.Coprime m) (hp_odd : p % 2 = 1)
    (ht : p ^ 2 + 4 * m ^ 2 = t ^ 2) :
    ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ u < v ∧ u.Coprime v ∧
      m = u * v ∧ p = v ^ 2 - u ^ 2 ∧ t = v ^ 2 + u ^ 2 := by
  have hpt : p < t := by
    have hm2 : 1 ≤ m ^ 2 := Nat.pow_pos hm1
    by_contra hle
    push Not at hle
    have : t ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  have ht_odd : t % 2 = 1 :=
    odd_of_sq_eq_odd_add_even (odd_sq_mod_two hp_odd)
      (by rw [show 4 * m ^ 2 = 2 * (2 * m ^ 2) by ring] at ht; exact ht)
  let a := (t - p) / 2
  let b := (t + p) / 2
  have ha2 : 2 * a = t - p := by omega
  have hb2 : 2 * b = t + p := by omega
  have hb1 : 1 ≤ b := by omega
  have hab_mul : a * b = m ^ 2 := by
    have h4 : 4 * (a * b) = (2 * a) * (2 * b) := by ring
    rw [ha2, hb2, mul_comm (t - p) (t + p), ← Nat.sq_sub_sq] at h4
    omega
  have hp_eq_ab : p = b - a := by omega
  have ht_eq_ab : t = a + b := by omega
  have hab_cop : a.Coprime b := by
    refine Nat.coprime_of_dvd fun ℓ hℓ hℓa hℓb ↦ ?_
    have hℓp : ℓ ∣ p := hp_eq_ab ▸ Nat.dvd_sub hℓb hℓa
    have hℓm : ℓ ∣ m := hℓ.dvd_of_dvd_pow (hab_mul ▸ dvd_mul_of_dvd_left hℓa b)
    exact hℓ.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hℓp hℓm)
  obtain ⟨ha_sq, hb_sq⟩ := isSquare_of_coprime_mul_isSquare hab_cop ⟨m, by rw [hab_mul, sq]⟩
  obtain ⟨u, hu⟩ := ha_sq.exists_sq
  obtain ⟨v, hv⟩ := hb_sq.exists_sq
  have hu1 : 1 ≤ u := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hu; omega
  have hv1 : 1 ≤ v := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hv; omega
  have huv_cop : u.Coprime v := by
    refine Nat.coprime_of_dvd fun ℓ hℓ hℓu hℓv ↦ ?_
    have hℓa : ℓ ∣ a := hu ▸ dvd_pow hℓu (by decide)
    have hℓb : ℓ ∣ b := hv ▸ dvd_pow hℓv (by decide)
    exact hℓ.not_dvd_one (hab_cop.gcd_eq_one ▸ Nat.dvd_gcd hℓa hℓb)
  have hm_eq_uv : m = u * v := by
    have hsq : m ^ 2 = (u * v) ^ 2 := by rw [← hab_mul, hu, hv]; ring
    exact Nat.pow_left_injective two_ne_zero hsq
  have huv_lt : u < v := by
    have hlt : a < b := by omega
    rw [hu, hv] at hlt
    by_contra hle
    push Not at hle
    have : v ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  exact ⟨u, v, hu1, hv1, huv_lt, huv_cop, hm_eq_uv,
    by rw [hp_eq_ab, hu, hv], by rw [ht_eq_ab, hu, hv, add_comm]⟩

private lemma descent_gcd_step {r : ℕ}
    (ih : ∀ r' : ℕ, r' < r → ∀ p' q' s' : ℕ,
      1 ≤ p' → 1 ≤ q' → p'.Coprime q' → p' % 2 = 1 → q' % 2 = 0 →
      p' ^ 2 + q' ^ 2 = r' ^ 2 → p' ^ 2 + 4 * q' ^ 2 = s' ^ 2 → False)
    {g₁ g₂ g₃ g₄ : ℕ} (hg₂ : 1 ≤ g₂) (hg₃ : 1 ≤ g₃)
    (hg₁₄ : g₁.Coprime g₄) (hg₂₃ : g₂.Coprime g₃)
    (hrel : g₄ ^ 2 * (g₂ ^ 2 + g₃ ^ 2) = g₁ ^ 2 * (4 * g₂ ^ 2 + g₃ ^ 2))
    (hg₃₄_odd : (g₃ * g₄) % 2 = 1) (hg₁r : g₁ < r) : False := by
  let A := g₂ ^ 2 + g₃ ^ 2
  let B := 4 * g₂ ^ 2 + g₃ ^ 2
  let d := A.gcd B
  have hA_pos : 0 < A := by positivity
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left B hA_pos
  have hd_A : d ∣ A := Nat.gcd_dvd_left A B
  have hd_B : d ∣ B := Nat.gcd_dvd_right A B
  have hd_3g₂ : d ∣ 3 * g₂ ^ 2 := by
    have hsum : A + 3 * g₂ ^ 2 = B := by dsimp [A, B]; ring
    exact (Nat.dvd_add_right hd_A).mp (hsum ▸ hd_B)
  have hd_3g₃ : d ∣ 3 * g₃ ^ 2 := by
    have hsum : B + 3 * g₃ ^ 2 = 4 * A := by dsimp [A, B]; ring
    exact (Nat.dvd_add_right hd_B).mp (hsum ▸ dvd_mul_of_dvd_right hd_A 4)
  have hd_3 : d ∣ 3 := by
    have h := Nat.dvd_gcd hd_3g₂ hd_3g₃
    rwa [Nat.gcd_mul_left, (hg₂₃.pow 2 2).gcd_eq_one, mul_one] at h
  have hA_eq : A = d * (A / d) := (Nat.mul_div_cancel' hd_A).symm
  have hB_eq : B = d * (B / d) := (Nat.mul_div_cancel' hd_B).symm
  have hAB_cop : (A / d).Coprime (B / d) := Nat.coprime_div_gcd_div_gcd hd_pos
  have hrel' : g₄ ^ 2 * (A / d) = g₁ ^ 2 * (B / d) := Nat.eq_of_mul_eq_mul_left hd_pos <| by
    calc d * (g₄ ^ 2 * (A / d)) = g₄ ^ 2 * (d * (A / d)) := by ring
      _ = g₄ ^ 2 * A := congrArg (g₄ ^ 2 * ·) hA_eq.symm
      _ = g₁ ^ 2 * B := hrel
      _ = g₁ ^ 2 * (d * (B / d)) := congrArg (g₁ ^ 2 * ·) hB_eq
      _ = d * (g₁ ^ 2 * (B / d)) := by ring
  have hg₁₄_sq : (g₁ ^ 2).Coprime (g₄ ^ 2) := hg₁₄.pow 2 2
  have hAd_eq : A / d = g₁ ^ 2 := Nat.dvd_antisymm
    (hAB_cop.dvd_of_dvd_mul_right ⟨g₄ ^ 2, by rw [← hrel', mul_comm]⟩)
    (hg₁₄_sq.dvd_of_dvd_mul_left ⟨B / d, hrel'⟩)
  have hBd_eq : B / d = g₄ ^ 2 := Nat.dvd_antisymm
    (hAB_cop.symm.dvd_of_dvd_mul_right ⟨g₁ ^ 2, by rw [hrel', mul_comm]⟩)
    (hg₁₄_sq.symm.dvd_of_dvd_mul_left ⟨A / d, hrel'.symm⟩)
  rcases (Nat.dvd_prime Nat.prime_three).mp hd_3 with hd1 | hd3
  · have hA1 : g₃ ^ 2 + g₂ ^ 2 = g₁ ^ 2 := by simpa [A, hd1, add_comm] using hAd_eq
    have hB1 : g₃ ^ 2 + 4 * g₂ ^ 2 = g₄ ^ 2 := by simpa [B, hd1, add_comm] using hBd_eq
    have hg₃_odd : g₃ % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one g₃ with h0 | h1
      · have hdvd2 : 2 ∣ g₃ * g₄ := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) g₄
        omega
      · exact h1
    have hg₂_even : g₂ % 2 = 0 := even_of_sq_add_odd_sq_eq_sq hg₃_odd hA1
    exact ih g₁ hg₁r g₃ g₂ g₄ hg₃ hg₂ hg₂₃.symm hg₃_odd hg₂_even hA1 hB1
  · have hA3 : g₂ ^ 2 + g₃ ^ 2 = 3 * g₁ ^ 2 := by
      calc g₂ ^ 2 + g₃ ^ 2 = A := rfl
        _ = d * (A / d) := hA_eq
        _ = 3 * g₁ ^ 2 := by rw [← hAd_eq, ← hd3]
    obtain ⟨h3g₂, h3g₃⟩ := dvd_three_of_sq_add_sq_dvd ⟨g₁ ^ 2, hA3⟩
    have h31 : 3 ∣ 1 := hg₂₃.gcd_eq_one ▸ Nat.dvd_gcd h3g₂ h3g₃
    omega

private lemma not_sq_add_sq_step
    {p q r s : ℕ} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hcop : p.Coprime q)
    (hp_odd : p % 2 = 1) (hq_even : q % 2 = 0)
    (hr : p ^ 2 + q ^ 2 = r ^ 2) (hs : p ^ 2 + 4 * q ^ 2 = s ^ 2)
    (ih : ∀ r' : ℕ, r' < r → ∀ p' q' s' : ℕ,
      1 ≤ p' → 1 ≤ q' → p'.Coprime q' → p' % 2 = 1 → q' % 2 = 0 →
      p' ^ 2 + q' ^ 2 = r' ^ 2 → p' ^ 2 + 4 * q' ^ 2 = s' ^ 2 → False) : False := by
  -- Step 1: Parameterize both Pythagorean equations `p^2 + 4q^2 = s^2` and `p^2 + (2q')^2 = r^2`.
  obtain ⟨u, v, hu1, hv1, huv_lt, huv_cop, hq_eq_uv, hp_eq_uv, _⟩ :=
    pythagorean_param_of_odd_add_four_sq hq1 hcop hp_odd hs
  let q' := q / 2
  have hq2 : q = 2 * q' := by omega
  have hq'1 : 1 ≤ q' := by omega
  have hpq'_cop : p.Coprime q' := hcop.coprime_dvd_right ⟨2, by rw [hq2, mul_comm]⟩
  have hr' : p ^ 2 + 4 * q' ^ 2 = r ^ 2 := by
    have hqsq : q ^ 2 = 4 * q' ^ 2 := by rw [hq2]; ring
    linarith
  obtain ⟨l, k, hl1, hk1, hlk_lt, hlk_cop, hq'_eq, hp_eq_kl, hr_eq_kl⟩ :=
    pythagorean_param_of_odd_add_four_sq hq'1 hpq'_cop hp_odd hr'
  have hkl_cop : k.Coprime l := hlk_cop.symm
  have hq_eq_kl : q = 2 * k * l := by rw [hq2, hq'_eq]; ring
  -- Step 2: Determine which of `u, v` is even; at least one is even since `q = u * v` is even.
  have huv_parity : u % 2 = 0 ∨ v % 2 = 0 := by
    have huv_even : (u * v) % 2 = 0 := by rw [← hq_eq_uv]; exact hq_even
    rcases Nat.mod_two_eq_zero_or_one u with hu0 | hu1' <;>
      rcases Nat.mod_two_eq_zero_or_one v with hv0 | hv1'
    · exact Or.inl hu0
    · exact Or.inl hu0
    · exact Or.inr hv0
    · obtain ⟨a', rfl⟩ : ∃ a', u = 2 * a' + 1 := ⟨u / 2, by omega⟩
      obtain ⟨b', rfl⟩ : ∃ b', v = 2 * b' + 1 := ⟨v / 2, by omega⟩
      exfalso
      have hprod : (2 * a' + 1) * (2 * b' + 1) = 2 * (2 * a' * b' + a' + b') + 1 := by ring
      omega
  -- Step 3: Factor `u' * v = k * l` or `u * v' = k * l` and apply `descent_gcd_step`.
  rcases huv_parity with hu_even | hv_even
  · let u' := u / 2
    have hu2 : u = 2 * u' := by omega
    have hv_odd : v % 2 = 1 := by
      have hle : u ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left huv_lt.le 2
      have hvp : p + 2 * (2 * u' ^ 2) = v ^ 2 := by
        have hpu : p + (2 * u') ^ 2 = v ^ 2 := by rw [← hu2, hp_eq_uv]; omega
        linarith
      exact odd_of_sq_eq_odd_add_even hp_odd hvp
    have hu'v_cop : u'.Coprime v := huv_cop.coprime_dvd_left ⟨2, by rw [hu2, mul_comm]⟩
    have hmul : u' * v = k * l := by
      have h2 : 2 * (u' * v) = 2 * (k * l) := by
        calc 2 * (u' * v) = u * v := by rw [hu2]; ring
          _ = q := hq_eq_uv.symm
          _ = 2 * k * l := hq_eq_kl
          _ = 2 * (k * l) := by ring
      omega
    obtain ⟨g₁, g₂, g₃, g₄, hg₁₂, hg₃₄, hg₁₃, hg₂₄⟩ := Nat.mul_eq_mul_iff_exists_mul.mp hmul
    have hg₂ : 1 ≤ g₂ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hg₁₂; omega
    have hg₃ : 1 ≤ g₃ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hg₃₄; omega
    have hcop_uv : (g₁ * g₂).Coprime (g₃ * g₄) := by rw [← hg₁₂, ← hg₃₄]; exact hu'v_cop
    rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right,
      Nat.coprime_mul_iff_right] at hcop_uv
    have hcop_kl : (g₁ * g₃).Coprime (g₂ * g₄) := by rw [← hg₁₃, ← hg₂₄]; exact hkl_cop
    rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right,
      Nat.coprime_mul_iff_right] at hcop_kl
    have hrelZ :
        (g₄ : ℤ) ^ 2 * (g₂ ^ 2 + g₃ ^ 2) =
          (g₁ : ℤ) ^ 2 * (4 * g₂ ^ 2 + g₃ ^ 2) := by
      have hpZ1 : (p : ℤ) = (v : ℤ) ^ 2 - (2 * (u' : ℤ)) ^ 2 := by
        have hle : u ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left huv_lt.le 2
        have hpN : p + (2 * u') ^ 2 = v ^ 2 := by rw [← hu2, hp_eq_uv]; omega
        have : (p : ℤ) + (2 * (u' : ℤ)) ^ 2 = (v : ℤ) ^ 2 := by exact_mod_cast hpN
        linarith
      have hpZ2 : (p : ℤ) = (k : ℤ) ^ 2 - (l : ℤ) ^ 2 := by
        have hle : l ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hlk_lt.le 2
        have hpN : p + l ^ 2 = k ^ 2 := by rw [hp_eq_kl]; omega
        have : (p : ℤ) + (l : ℤ) ^ 2 = (k : ℤ) ^ 2 := by exact_mod_cast hpN
        linarith
      have hu'Z : (u' : ℤ) = g₁ * g₂ := by exact_mod_cast hg₁₂
      have hvZ : (v : ℤ) = g₃ * g₄ := by exact_mod_cast hg₃₄
      have hkZ : (k : ℤ) = g₁ * g₃ := by exact_mod_cast hg₁₃
      have hlZ : (l : ℤ) = g₂ * g₄ := by exact_mod_cast hg₂₄
      have hdiff : (v : ℤ) ^ 2 - (2 * (u' : ℤ)) ^ 2 = (k : ℤ) ^ 2 - (l : ℤ) ^ 2 := by
        linarith only [hpZ1, hpZ2]
      rw [hu'Z, hvZ, hkZ, hlZ] at hdiff
      linarith only [show
        (g₄ : ℤ) ^ 2 * (g₂ ^ 2 + g₃ ^ 2) - (g₁ : ℤ) ^ 2 * (4 * g₂ ^ 2 + g₃ ^ 2) =
        ((g₃ * g₄ : ℤ) ^ 2 - (2 * (g₁ * g₂ : ℤ)) ^ 2) -
          ((g₁ * g₃ : ℤ) ^ 2 - (g₂ * g₄ : ℤ) ^ 2) by ring, hdiff]
    have hrel : g₄ ^ 2 * (g₂ ^ 2 + g₃ ^ 2) = g₁ ^ 2 * (4 * g₂ ^ 2 + g₃ ^ 2) := by
      exact_mod_cast hrelZ
    have hg₁r : g₁ < r := by
      have hg₁k : g₁ ≤ k := hg₁₃ ▸ Nat.le_mul_of_pos_right g₁ hg₃
      have hk2 : k ≤ k ^ 2 := Nat.le_self_pow (by decide) k
      have hl2 : 1 ≤ l ^ 2 := Nat.pow_pos hl1
      omega
    exact descent_gcd_step ih hg₂ hg₃ hcop_uv.1.2 hcop_uv.2.1 hrel
      (by rw [← hg₃₄]; exact hv_odd) hg₁r
  · let v' := v / 2
    have hv2 : v = 2 * v' := by omega
    have hu_odd : u % 2 = 1 := by
      have hle : u ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left huv_lt.le 2
      have hpu : p + u ^ 2 = (2 * v') ^ 2 := by rw [← hv2, hp_eq_uv]; omega
      rcases Nat.mod_two_eq_zero_or_one u with h0 | h1
      · obtain ⟨a', rfl⟩ : ∃ a', u = 2 * a' := ⟨u / 2, by omega⟩
        obtain ⟨b', rfl⟩ : ∃ b', p = 2 * b' + 1 := ⟨p / 2, by omega⟩
        have hsq : (2 * a') ^ 2 = 2 * (2 * a' ^ 2) := by ring
        have hsq' : (2 * v') ^ 2 = 2 * (2 * v' ^ 2) := by ring
        omega
      · exact h1
    have huv'_cop : u.Coprime v' := huv_cop.coprime_dvd_right ⟨2, by rw [hv2, mul_comm]⟩
    have hmul : u * v' = k * l := by
      have h2 : 2 * (u * v') = 2 * (k * l) := by
        calc 2 * (u * v') = u * v := by rw [hv2]; ring
          _ = q := hq_eq_uv.symm
          _ = 2 * k * l := hq_eq_kl
          _ = 2 * (k * l) := by ring
      omega
    obtain ⟨g₁, g₂, g₃, g₄, hg₁₂, hg₃₄, hg₁₃, hg₂₄⟩ := Nat.mul_eq_mul_iff_exists_mul.mp hmul
    have hg₂ : 1 ≤ g₂ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hg₁₂; omega
    have hg₃ : 1 ≤ g₃ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hg₃₄; omega
    have hcop_uv : (g₁ * g₂).Coprime (g₃ * g₄) := by rw [← hg₁₂, ← hg₃₄]; exact huv'_cop
    rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right,
      Nat.coprime_mul_iff_right] at hcop_uv
    have hcop_kl : (g₁ * g₃).Coprime (g₂ * g₄) := by rw [← hg₁₃, ← hg₂₄]; exact hkl_cop
    rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right,
      Nat.coprime_mul_iff_right] at hcop_kl
    have hrelZ :
        (g₁ : ℤ) ^ 2 * (g₃ ^ 2 + g₂ ^ 2) =
          (g₄ : ℤ) ^ 2 * (4 * g₃ ^ 2 + g₂ ^ 2) := by
      have hpZ1 : (p : ℤ) = (2 * (v' : ℤ)) ^ 2 - (u : ℤ) ^ 2 := by
        have hle : u ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left huv_lt.le 2
        have hpN : p + u ^ 2 = (2 * v') ^ 2 := by rw [← hv2, hp_eq_uv]; omega
        have : (p : ℤ) + (u : ℤ) ^ 2 = (2 * (v' : ℤ)) ^ 2 := by exact_mod_cast hpN
        linarith
      have hpZ2 : (p : ℤ) = (k : ℤ) ^ 2 - (l : ℤ) ^ 2 := by
        have hle : l ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hlk_lt.le 2
        have hpN : p + l ^ 2 = k ^ 2 := by rw [hp_eq_kl]; omega
        have : (p : ℤ) + (l : ℤ) ^ 2 = (k : ℤ) ^ 2 := by exact_mod_cast hpN
        linarith
      have huZ : (u : ℤ) = g₁ * g₂ := by exact_mod_cast hg₁₂
      have hv'Z : (v' : ℤ) = g₃ * g₄ := by exact_mod_cast hg₃₄
      have hkZ : (k : ℤ) = g₁ * g₃ := by exact_mod_cast hg₁₃
      have hlZ : (l : ℤ) = g₂ * g₄ := by exact_mod_cast hg₂₄
      have hdiff : (2 * (v' : ℤ)) ^ 2 - (u : ℤ) ^ 2 = (k : ℤ) ^ 2 - (l : ℤ) ^ 2 := by
        linarith only [hpZ1, hpZ2]
      rw [huZ, hv'Z, hkZ, hlZ] at hdiff
      linarith only [show
        (g₁ : ℤ) ^ 2 * (g₃ ^ 2 + g₂ ^ 2) - (g₄ : ℤ) ^ 2 * (4 * g₃ ^ 2 + g₂ ^ 2) =
        ((g₁ * g₃ : ℤ) ^ 2 - (g₂ * g₄ : ℤ) ^ 2) -
          ((2 * (g₃ * g₄ : ℤ)) ^ 2 - (g₁ * g₂ : ℤ) ^ 2) by ring, hdiff]
    have hrel : g₁ ^ 2 * (g₃ ^ 2 + g₂ ^ 2) = g₄ ^ 2 * (4 * g₃ ^ 2 + g₂ ^ 2) := by
      exact_mod_cast hrelZ
    have hg₄r : g₄ < r := by
      have hg₄l : g₄ ≤ l := hg₂₄ ▸ Nat.le_mul_of_pos_left g₄ hg₂
      have hl2 : l ≤ l ^ 2 := Nat.le_self_pow (by decide) l
      have hk2 : 1 ≤ k ^ 2 := Nat.pow_pos hk1
      omega
    exact descent_gcd_step ih hg₃ hg₂ hcop_uv.1.2.symm hcop_kl.2.1
      hrel (by rw [mul_comm, ← hg₁₂]; exact hu_odd) hg₄r

/-- Fermat's simultaneous squares impossibility: no positive coprime integers $p, q$ with $p$ odd
and $q$ even satisfy $p^2 + q^2 = r^2$ and $p^2 + 4q^2 = s^2$. -/
theorem not_sq_add_sq_and_add_four_sq {p q r s : ℕ} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hcop : p.Coprime q) (hp_odd : p % 2 = 1) (hq_even : q % 2 = 0)
    (hr : p ^ 2 + q ^ 2 = r ^ 2) (hs : p ^ 2 + 4 * q ^ 2 = s ^ 2) : False := by
  suffices h : ∀ r : ℕ, ∀ p q s : ℕ,
      1 ≤ p → 1 ≤ q → p.Coprime q → p % 2 = 1 → q % 2 = 0 →
      p ^ 2 + q ^ 2 = r ^ 2 → p ^ 2 + 4 * q ^ 2 = s ^ 2 → False from
    h r p q s hp1 hq1 hcop hp_odd hq_even hr hs
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro p q s hp1 hq1 hcop hp_odd hq_even hr hs
    exact not_sq_add_sq_step hp1 hq1 hcop hp_odd hq_even hr hs ih

private lemma isSquare_div_mul_cancel {n k : ℕ} (hk : 1 ≤ k) (hdiv : k ^ 2 ∣ n)
    (hsq : IsSquare n) : IsSquare (n / k ^ 2) := by
  rcases hsq with ⟨w, hw⟩
  have hn : n = w ^ 2 := by rw [hw, sq]
  have hkw : k ^ 2 ∣ w ^ 2 := hn ▸ hdiv
  have hk_dvd_w : k ∣ w := (Nat.pow_dvd_pow_iff two_ne_zero).mp hkw
  obtain ⟨m, hm⟩ := hk_dvd_w
  refine ⟨m, ?_⟩
  have hmul : k ^ 2 * (n / k ^ 2) = k ^ 2 * m ^ 2 := by
    rw [Nat.mul_div_cancel' hdiv, hn, hm]; ring
  have hk2_pos : 0 < k ^ 2 := pow_pos hk 2
  rw [Nat.eq_of_mul_eq_mul_left hk2_pos hmul, sq]

private lemma odd_four_ap_core {a₀ a₁ a₂ a₃ : ℕ} (ha₃ : 1 ≤ a₃)
    (ha₀_odd : a₀ % 2 = 1) (ha₁_even : a₁ % 2 = 0) (ha₃_even : a₃ % 2 = 0)
    (h01 : a₀.Coprime a₁) (h02 : a₀.Coprime a₂)
    (h12 : a₁.Coprime a₂) (h23 : a₂.Coprime a₃)
    (h03_dvd : a₀.gcd a₃ ∣ 3) (h13_half : (a₁ / 2).Coprime (a₃ / 2))
    (hrel1 : 3 * a₁ = 2 * a₀ + a₃) (hrel2 : 3 * a₂ = a₀ + 2 * a₃)
    (hsq : IsSquare (a₀ * a₁ * a₂ * a₃)) : False := by
  by_cases h3 : 3 ∣ a₀
  · have h3a₃ : 3 ∣ a₃ := by omega
    have h6a₃ : 6 ∣ a₃ := by omega
    have h2a₁ : 2 ∣ a₁ := by omega
    have h03_eq : a₀.gcd a₃ = 3 := Nat.dvd_antisymm h03_dvd (Nat.dvd_gcd h3 h3a₃)
    let X := a₀ / 3
    let Y := a₁ / 2
    let Z := a₂
    let W := a₃ / 6
    have ha₀_eq : a₀ = 3 * X := (Nat.mul_div_cancel' h3).symm
    have ha₁_eq : a₁ = 2 * Y := (Nat.mul_div_cancel' h2a₁).symm
    have ha₃_eq : a₃ = 6 * W := (Nat.mul_div_cancel' h6a₃).symm
    have hXY : X.Coprime Y :=
      (h01.coprime_dvd_left ⟨3, by rw [ha₀_eq, mul_comm]⟩).coprime_dvd_right
        ⟨2, by rw [ha₁_eq, mul_comm]⟩
    have hXZ : X.Coprime Z := h02.coprime_dvd_left ⟨3, by rw [ha₀_eq, mul_comm]⟩
    have hYZ : Y.Coprime Z := h12.coprime_dvd_left ⟨2, by rw [ha₁_eq, mul_comm]⟩
    have hZW : Z.Coprime W := h23.coprime_dvd_right ⟨6, by rw [ha₃_eq, mul_comm]⟩
    have hYW : Y.Coprime W := h13_half.coprime_dvd_right ⟨3, by omega⟩
    have hXW : X.Coprime W := by
      have h03_cop : (a₀ / 3).Coprime (a₃ / 3) := by
        rw [← h03_eq]
        exact Nat.coprime_div_gcd_div_gcd (by omega)
      exact h03_cop.coprime_dvd_right ⟨2, by omega⟩
    have hprod_eq : a₀ * a₁ * a₂ * a₃ = 6 ^ 2 * (X * Y * Z * W) := by
      rw [ha₀_eq, ha₁_eq, ha₃_eq]; ring
    have hXYZW_sq : IsSquare (X * Y * Z * W) := by
      have hdiv : X * Y * Z * W = a₀ * a₁ * a₂ * a₃ / 6 ^ 2 := by
        rw [hprod_eq]
        exact (Nat.mul_div_cancel_left _ (by decide)).symm
      rw [hdiv]
      exact isSquare_div_mul_cancel (by decide) ⟨X * Y * Z * W, hprod_eq⟩ hsq
    have hX_cop_YZW : X.Coprime (Y * Z * W) := (hXY.mul_right hXZ).mul_right hXW
    obtain ⟨hX_sq, hYZW_sq⟩ := isSquare_of_coprime_mul_isSquare hX_cop_YZW
      (by simpa [mul_assoc] using hXYZW_sq)
    have hY_cop_ZW : Y.Coprime (Z * W) := hYZ.mul_right hYW
    obtain ⟨hY_sq, hZW_sq⟩ := isSquare_of_coprime_mul_isSquare hY_cop_ZW
      (by simpa [mul_assoc] using hYZW_sq)
    obtain ⟨hZ_sq, hW_sq⟩ := isSquare_of_coprime_mul_isSquare hZW hZW_sq
    obtain ⟨p, hp⟩ := hX_sq.exists_sq
    obtain ⟨r, hr⟩ := hY_sq.exists_sq
    obtain ⟨s, hs⟩ := hZ_sq.exists_sq
    obtain ⟨q, hq⟩ := hW_sq.exists_sq
    have hp1 : 1 ≤ p := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hp; omega
    have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hq; omega
    have hpq_cop : p.Coprime q := by
      refine Nat.coprime_of_dvd fun ℓ hℓ hℓp hℓq ↦ ?_
      exact hℓ.not_dvd_one (hXW.gcd_eq_one ▸
        Nat.dvd_gcd (hp ▸ dvd_pow hℓp (by decide)) (hq ▸ dvd_pow hℓq (by decide)))
    have hp_odd : p % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
      · have : X % 2 = 0 := by rw [hp, sq, Nat.mul_mod, h0]
        omega
      · exact h1
    have hpqr : p ^ 2 + q ^ 2 = r ^ 2 := by
      have : 6 * (p ^ 2 + q ^ 2) = 6 * r ^ 2 := by
        calc 6 * (p ^ 2 + q ^ 2) = 2 * a₀ + a₃ := by rw [ha₀_eq, ha₃_eq, hp, hq]; ring
          _ = 3 * a₁ := hrel1.symm
          _ = 6 * r ^ 2 := by rw [ha₁_eq, hr]; ring
      omega
    have hpqs : p ^ 2 + 4 * q ^ 2 = s ^ 2 := by
      have : 3 * (p ^ 2 + 4 * q ^ 2) = 3 * s ^ 2 := by
        calc 3 * (p ^ 2 + 4 * q ^ 2) = a₀ + 2 * a₃ := by rw [ha₀_eq, ha₃_eq, hp, hq]; ring
          _ = 3 * a₂ := hrel2.symm
          _ = 3 * s ^ 2 := by rw [show a₂ = s ^ 2 from hs]
      omega
    have hq_even : q % 2 = 0 := even_of_sq_add_odd_sq_eq_sq hp_odd hpqr
    exact not_sq_add_sq_and_add_four_sq hp1 hq1 hpq_cop hp_odd hq_even hpqr hpqs
  · have h03 : a₀.Coprime a₃ := by
      rcases (Nat.dvd_prime Nat.prime_three).mp h03_dvd with h1 | h3'
      · exact h1
      · exfalso; exact h3 (h3' ▸ Nat.gcd_dvd_left a₀ a₃)
    have h2a₁ : 2 ∣ a₁ := by omega
    have h2a₃ : 2 ∣ a₃ := by omega
    let X := a₁ / 2
    let Y := a₃ / 2
    have ha₁_eq : a₁ = 2 * X := (Nat.mul_div_cancel' h2a₁).symm
    have ha₃_eq : a₃ = 2 * Y := (Nat.mul_div_cancel' h2a₃).symm
    have ha₀X : a₀.Coprime X := h01.coprime_dvd_right ⟨2, by rw [ha₁_eq, mul_comm]⟩
    have ha₀Y : a₀.Coprime Y := h03.coprime_dvd_right ⟨2, by rw [ha₃_eq, mul_comm]⟩
    have ha₂X : a₂.Coprime X := h12.symm.coprime_dvd_right ⟨2, by rw [ha₁_eq, mul_comm]⟩
    have ha₂Y : a₂.Coprime Y := h23.coprime_dvd_right ⟨2, by rw [ha₃_eq, mul_comm]⟩
    have hprod_eq : a₀ * a₁ * a₂ * a₃ = 2 ^ 2 * (a₀ * a₂ * X * Y) := by
      rw [ha₁_eq, ha₃_eq]; ring
    have h_sq : IsSquare (a₀ * a₂ * X * Y) := by
      have hdiv : a₀ * a₂ * X * Y = a₀ * a₁ * a₂ * a₃ / 2 ^ 2 := by
        rw [hprod_eq]
        exact (Nat.mul_div_cancel_left _ (by decide)).symm
      rw [hdiv]
      exact isSquare_div_mul_cancel (by decide) ⟨a₀ * a₂ * X * Y, hprod_eq⟩ hsq
    have h0_cop : a₀.Coprime (a₂ * X * Y) := (h02.mul_right ha₀X).mul_right ha₀Y
    obtain ⟨ha₀_sq, h2XY_sq⟩ := isSquare_of_coprime_mul_isSquare h0_cop
      (by simpa [mul_assoc] using h_sq)
    have h2_cop : a₂.Coprime (X * Y) := ha₂X.mul_right ha₂Y
    obtain ⟨_, hXY_sq⟩ :=
      isSquare_of_coprime_mul_isSquare h2_cop (by simpa [mul_assoc] using h2XY_sq)
    obtain ⟨hX_sq, hY_sq⟩ := isSquare_of_coprime_mul_isSquare h13_half hXY_sq
    obtain ⟨p, hp⟩ := ha₀_sq.exists_sq
    obtain ⟨r, hr⟩ := hX_sq.exists_sq
    obtain ⟨q, hq⟩ := hY_sq.exists_sq
    have hsum : p ^ 2 + q ^ 2 = 3 * r ^ 2 := by
      have hY_eq : Y = q ^ 2 := hq
      have hX_eq : X = r ^ 2 := hr
      have : 2 * (p ^ 2 + q ^ 2) = 2 * (3 * r ^ 2) := by
        calc 2 * (p ^ 2 + q ^ 2) = 2 * a₀ + a₃ := by rw [ha₃_eq, hY_eq, hp]; ring
          _ = 3 * a₁ := hrel1.symm
          _ = 2 * (3 * r ^ 2) := by rw [ha₁_eq, hX_eq]; ring
      omega
    obtain ⟨h3p, _⟩ := dvd_three_of_sq_add_sq_dvd ⟨r ^ 2, hsum⟩
    have h3a₀ : 3 ∣ a₀ := by
      rw [hp, sq]
      exact dvd_mul_of_dvd_left h3p p
    exact h3 h3a₀

private lemma coprime_add_self_mul {a b k : ℕ} (hcop : a.Coprime b) :
    a.gcd (a + k * b) ∣ k := by
  have h1 : a.gcd (a + k * b) ∣ a := Nat.gcd_dvd_left _ _
  have h2 : a.gcd (a + k * b) ∣ a + k * b := Nat.gcd_dvd_right _ _
  have h3 : a.gcd (a + k * b) ∣ k * b := (Nat.dvd_add_right h1).mp h2
  exact (hcop.coprime_dvd_left h1).dvd_of_dvd_mul_right h3

private lemma coprime_add_two_mul_of_odd {a b : ℕ} (ha : a % 2 = 1) (hcop : a.Coprime b) :
    a.Coprime (a + 2 * b) := by
  rcases (Nat.dvd_prime Nat.prime_two).mp (coprime_add_self_mul (k := 2) hcop) with h1 | h2
  · exact h1
  · exfalso
    have : 2 ∣ a := h2 ▸ Nat.gcd_dvd_left _ _
    omega

private lemma coprime_ap_terms {c δ : ℕ} (hcop : c.Coprime δ) :
    c.Coprime (c + δ) ∧ (c + δ).Coprime (c + 2 * δ) ∧ (c + 2 * δ).Coprime (c + 3 * δ) ∧
      c.gcd (c + 3 * δ) ∣ 3 := by
  have h01 : c.Coprime (c + δ) := by simpa [Nat.coprime_add_self_left] using hcop
  have h1δ : (c + δ).Coprime δ := by rw [Nat.coprime_add_self_left]; exact hcop
  have h12 : (c + δ).Coprime (c + 2 * δ) := by
    have heq : c + 2 * δ = δ + (c + δ) := by ring
    rw [heq, Nat.coprime_add_self_right]
    exact h1δ
  have h23 : (c + 2 * δ).Coprime (c + 3 * δ) := by
    have heq : c + 3 * δ = δ + (c + 2 * δ) := by ring
    have h2δ_gcd : (c + 2 * δ).gcd δ = c.gcd δ := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.gcd_mul_left_add_left]
    have h2δ : (c + 2 * δ).Coprime δ :=
      Nat.coprime_iff_gcd_eq_one.mpr (h2δ_gcd.trans hcop.gcd_eq_one)
    rw [heq, Nat.coprime_add_self_right]
    exact h2δ
  exact ⟨h01, h12, h23, coprime_add_self_mul hcop⟩

private lemma even_four_ap_case {c δ : ℕ} (hδ1 : 1 ≤ δ) (hcop : c.Coprime δ) (hδ_even : δ % 2 = 0)
    (hsq : IsSquare (c * (c + δ) * (c + 2 * δ) * (c + 3 * δ))) : False := by
  have hc_odd : c % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one c with h0 | h1
    · have h21 : 2 ∣ 1 :=
        hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (Nat.dvd_of_mod_eq_zero hδ_even)
      omega
    · exact h1
  obtain ⟨h01, h12, h23, h03_dvd⟩ := coprime_ap_terms hcop
  have h02 : c.Coprime (c + 2 * δ) := coprime_add_two_mul_of_odd hc_odd hcop
  have h13 : (c + δ).Coprime (c + 3 * δ) := by
    have heq : c + 3 * δ = (c + δ) + 2 * δ := by ring
    have h1δ : (c + δ).Coprime δ := by rw [Nat.coprime_add_self_left]; exact hcop
    rw [heq]
    exact coprime_add_two_mul_of_odd (by omega) h1δ
  by_cases h3 : 3 ∣ c
  · have h3_not_c1 : ¬ 3 ∣ c + δ := fun h ↦ by
      have h31 : 3 ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd h3 ((Nat.dvd_add_right h3).mp h)
      omega
    have hc1_cop : (c + δ).Coprime (c * (c + 2 * δ) * (c + 3 * δ)) :=
      (h01.symm.mul_right h12).mul_right h13
    have hc2_cop : (c + 2 * δ).Coprime (c * (c + δ) * (c + 3 * δ)) :=
      (h02.symm.mul_right h12.symm).mul_right h23
    have hsq1 : IsSquare ((c + δ) * (c * (c + 2 * δ) * (c + 3 * δ))) := by
      rwa [show (c + δ) * (c * (c + 2 * δ) * (c + 3 * δ)) =
        c * (c + δ) * (c + 2 * δ) * (c + 3 * δ) by ring]
    have hsq2 : IsSquare ((c + 2 * δ) * (c * (c + δ) * (c + 3 * δ))) := by
      rwa [show (c + 2 * δ) * (c * (c + δ) * (c + 3 * δ)) =
        c * (c + δ) * (c + 2 * δ) * (c + 3 * δ) by ring]
    obtain ⟨h1_sq, _⟩ := isSquare_of_coprime_mul_isSquare hc1_cop hsq1
    obtain ⟨h2_sq, _⟩ := isSquare_of_coprime_mul_isSquare hc2_cop hsq2
    obtain ⟨r, hr⟩ := h1_sq.exists_sq
    obtain ⟨s, hs⟩ := h2_sq.exists_sq
    have hsum : r ^ 2 + s ^ 2 = 2 * c + 3 * δ := by linarith [hr, hs]
    have h3sum : 3 ∣ r ^ 2 + s ^ 2 := by
      rw [hsum]
      obtain ⟨k, rfl⟩ := h3
      exact ⟨2 * k + δ, by ring⟩
    obtain ⟨h3r, _⟩ := dvd_three_of_sq_add_sq_dvd h3sum
    exact h3_not_c1 (hr ▸ sq r ▸ dvd_mul_of_dvd_left h3r r)
  · have h03 : c.Coprime (c + 3 * δ) := by
      rcases (Nat.dvd_prime Nat.prime_three).mp h03_dvd with h1 | h3'
      · exact h1
      · exfalso; exact h3 (h3' ▸ Nat.gcd_dvd_left _ _)
    have hc_cop : c.Coprime ((c + δ) * ((c + 2 * δ) * (c + 3 * δ))) :=
      h01.mul_right (h02.mul_right h03)
    obtain ⟨hc_sq, hrest_sq⟩ := isSquare_of_coprime_mul_isSquare hc_cop
      (by simpa [mul_assoc] using hsq)
    have hc1_cop : (c + δ).Coprime ((c + 2 * δ) * (c + 3 * δ)) := h12.mul_right h13
    obtain ⟨hc1_sq, hc23_sq⟩ := isSquare_of_coprime_mul_isSquare hc1_cop hrest_sq
    obtain ⟨hc2_sq, hc3_sq⟩ := isSquare_of_coprime_mul_isSquare h23 hc23_sq
    have heq := Nat.not_four_ap_isSquare (a := c) (b := c + δ) (c := c + 2 * δ) (d := c + 3 * δ)
      (by ring) (by ring) hc_sq hc1_sq hc2_sq hc3_sq
    omega

/-- **Euler's theorem**: for coprime positive integers $c, \delta \ge 1$, the product
$c(c + \delta)(c + 2\delta)(c + 3\delta)$ is not a perfect square. -/
theorem not_isSquare_four_ap_prod {c δ : ℕ}
    (hc : 1 ≤ c) (hδ : 1 ≤ δ) (hcop : c.Coprime δ) :
    ¬ IsSquare (c * (c + δ) * (c + 2 * δ) * (c + 3 * δ)) := by
  intro hsq
  rcases Nat.mod_two_eq_zero_or_one δ with hδ_even | hδ_odd
  · exact even_four_ap_case hδ hcop hδ_even hsq
  · obtain ⟨h01, h12, h23, h03_dvd⟩ := coprime_ap_terms hcop
    rcases Nat.mod_two_eq_zero_or_one c with hc_even | hc_odd
    · have h02_half : ((c + 2 * δ) / 2).Coprime (c / 2) := by
        have hcop_half : (c / 2).Coprime δ := hcop.coprime_dvd_left ⟨2, by omega⟩
        have heq : (c + 2 * δ) / 2 = δ + c / 2 := by omega
        rw [heq, Nat.coprime_add_self_left]
        exact hcop_half.symm
      have h02 : (c + 3 * δ).Coprime (c + δ) := by
        have h1δ : (c + δ).Coprime δ := by rw [Nat.coprime_add_self_left]; exact hcop
        have h13 : (c + δ).Coprime ((c + δ) + 2 * δ) :=
          coprime_add_two_mul_of_odd (by omega) h1δ
        have heq : (c + δ) + 2 * δ = c + 3 * δ := by ring
        exact (heq ▸ h13).symm
      have hsq' : IsSquare ((c + 3 * δ) * (c + 2 * δ) * (c + δ) * c) := by
        rwa [show (c + 3 * δ) * (c + 2 * δ) * (c + δ) * c =
          c * (c + δ) * (c + 2 * δ) * (c + 3 * δ) by ring]
      exact odd_four_ap_core hc (by omega) (by omega) hc_even
        h23.symm h02 h12.symm h01.symm
        (by rw [Nat.gcd_comm]; exact h03_dvd) h02_half
        (by ring) (by ring) hsq'
    · have h13_half : ((c + δ) / 2).Coprime ((c + 3 * δ) / 2) := by
        have hcop1 : (c + δ).Coprime δ := by rw [Nat.coprime_add_self_left]; exact hcop
        have hcop_half : ((c + δ) / 2).Coprime δ := hcop1.coprime_dvd_left ⟨2, by omega⟩
        have heq : (c + 3 * δ) / 2 = δ + (c + δ) / 2 := by omega
        rw [heq, Nat.coprime_add_self_right]
        exact hcop_half
      have h02 : c.Coprime (c + 2 * δ) := coprime_add_two_mul_of_odd hc_odd hcop
      exact odd_four_ap_core (by omega) hc_odd (by omega) (by omega)
        h01 h02 h12 h23 h03_dvd h13_half (by ring) (by ring) hsq

/-- Sharpness witness for `1 ≤ δ`: when $\delta = 0$, $c^4$ is a square. -/
theorem isSquare_four_ap_prod_zero_delta (c : ℕ) :
    IsSquare (c * (c + 0) * (c + 2 * 0) * (c + 3 * 0)) :=
  ⟨c ^ 2, by ring⟩

/-- Sharpness witness for `1 ≤ c`: when $c = 0$, the product is $0$, which is a square. -/
theorem isSquare_four_ap_prod_zero_start (δ : ℕ) :
    IsSquare (0 * (0 + δ) * (0 + 2 * δ) * (0 + 3 * δ)) :=
  ⟨0, by simp⟩

end Nat

namespace Int

/-- Integer counterpart of Euler's theorem: for coprime positive integers $c, \delta > 0$,
$c(c + \delta)(c + 2\delta)(c + 3\delta)$ is not a perfect square in $\mathbb{Z}$. -/
theorem not_isSquare_four_ap_prod {c δ : ℤ} (hc : 0 < c) (hδ : 0 < δ) (hcop : IsCoprime c δ) :
    ¬ IsSquare (c * (c + δ) * (c + 2 * δ) * (c + 3 * δ)) := by
  intro hsq
  rcases hsq with ⟨w, hw⟩
  obtain ⟨c₀, rfl⟩ := Int.eq_ofNat_of_zero_le hc.le
  obtain ⟨δ₀, rfl⟩ := Int.eq_ofNat_of_zero_le hδ.le
  have hc1 : 1 ≤ c₀ := by omega
  have hδ1 : 1 ≤ δ₀ := by omega
  have hcopN : c₀.Coprime δ₀ := by
    obtain ⟨u, v, huv⟩ := hcop
    refine Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one ?_)
    have hg1 : ((c₀.gcd δ₀ : ℕ) : ℤ) ∣ (c₀ : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
    have hg2 : ((c₀.gcd δ₀ : ℕ) : ℤ) ∣ (δ₀ : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
    have hdvd : ((c₀.gcd δ₀ : ℕ) : ℤ) ∣ 1 := by
      simpa [huv] using dvd_add (hg1.mul_left u) (hg2.mul_left v)
    exact Int.natCast_dvd_natCast.mp hdvd
  have hsqN : IsSquare (c₀ * (c₀ + δ₀) * (c₀ + 2 * δ₀) * (c₀ + 3 * δ₀)) := by
    refine ⟨w.natAbs, ?_⟩
    have hZ : (c₀ : ℤ) * (c₀ + δ₀) * (c₀ + 2 * δ₀) * (c₀ + 3 * δ₀) =
        (w.natAbs : ℤ) * (w.natAbs : ℤ) := by
      have hw2 : (w.natAbs : ℤ) * w.natAbs = w * w := by simp
      rw [hw2, ← hw]
    exact_mod_cast hZ
  exact Nat.not_isSquare_four_ap_prod hc1 hδ1 hcopN hsqN

end Int
