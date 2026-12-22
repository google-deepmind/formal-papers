module

public import PaperLib.GroupTheory.FiniteSimpleGroup.Classification
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Projective

import PaperLib.Meta.Megatheorem
import PaperLib.NumberTheory.Cyclotomic.Zsigmondy
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Classification of Three-Prime and Odd-Square-Free Finite Simple Groups

Classifies two families of finite nonabelian simple groups via `TauCeti.CFSGIndex`, expected
orders, and Zsigmondy's theorem:

1. **Pure `TauCeti.CFSGIndex` arithmetic (standard Lean axioms)**:
   Herzog's three-prime index classification
   (`TauCeti.CFSGIndex.primeFactors_card_eq_three_cases` and `primeFactors_card_eq_three_iff` —
   $A_5$, $A_6$, $A_1(7)$, $A_1(8)$, $A_1(17)$, $A_2(3)$, ${}^2 A_2(3)$, ${}^2 A_3(2)$) and
   Suzuki's $2^a p q r$ reduction
   (`TauCeti.CFSGIndex.not_sixteen_dvd_and_forall_odd_sq_cases` — $A_5$, $J_1$, $A_1(p)$,
   $p \ge 7$).
2. **Concrete witnesses and $\mathrm{PSL}$ bridges (standard Lean axioms)**:
   orders, prime-factor counts, and nonabelian simplicity for $A_5$, $A_6$, $J_1$,
   $\mathrm{PSL}_2(\mathbb{Z}/p\mathbb{Z})$ ($p \ge 5$), $\mathrm{PSL}_2(\mathbb{F}_8)$,
   $\mathrm{PSL}_3(\mathbb{Z}/3\mathbb{Z})$, and the four-prime witness
   $\mathrm{PSL}_2(\mathbb{Z}/11\mathbb{Z})$ of order $660$
   (`Matrix.ProjectiveSpecialLinearGroup.primeFactors_card_fin_two_zmod_eleven`,
   `not_sixteen_dvd_natCard_fin_two_zmod_eleven`).
3. **Group-level CFSG corollaries (`@[megatheorem_corollary]`)**:
   `Group.IsNonabelianSimple.eq_three_prime_of_primeFactors_card_eq_three`,
   `Group.IsNonabelianSimple.eq_alternating_five_or_j1_or_psl2_of_not_sixteen_dvd`,
   `Group.IsNonabelianSimple.exists_psl2_prime_of_primeFactors_card_eq_four_of_not_sixteen_dvd`,
   and CFSG orders of ${}^2 A_2(3)$ ($6{,}048$) and ${}^2 A_3(2)$ ($25{,}920$).

## References

* Maria Loukaki, *Groups with 5 nontrivial conjugacy classes of non self-normalizing subgroups
  are solvable*, arXiv:2502.14480 (2025) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Pure arithmetic and Zsigmondy elimination on `TauCeti.CFSGIndex` -/

namespace TauCeti.CFSGIndex

section Arithmetic

open TauCeti (PrimePower LieTypeIndex ValidLieTypeIndex SporadicName)
open LieTypeIndex (valid_iff inStandardRange_iff isDuplicateRepresentative_iff centerOrder_def
  chevalleyOrder_A centerOrder_A characteristic_A chevalleyOrder_twistedA centerOrder_twistedA
  characteristic_twistedA chevalleyOrder_B chevalleyOrder_C chevalleyOrder_D
  chevalleyOrder_twistedD chevalleyOrder_E6 chevalleyOrder_twistedE6 chevalleyOrder_E7
  chevalleyOrder_E8 chevalleyOrder_F4 chevalleyOrder_G2 chevalleyOrder_trialityD4
  chevalleyOrder_suzuki characteristic_suzuki chevalleyOrder_reeG2 characteristic_reeG2
  chevalleyOrder_reeF4 characteristic_reeF4 chevalleyOrder_tits centerOrder_tits)
open ValidLieTypeIndex (chevalleyOrder_mk centerOrder_mk expectedOrder_mk expectedOrder_def)
open PrimePower (card_def)
open Nat (exists_isZsigmondyPrime_of_three_le exists_isZsigmondyPrime_two)

private lemma p_dvd_card (q : PrimePower) : q.p ∣ q.card :=
  card_def q ▸ dvd_pow_self q.p q.exponent_pos.ne'
private lemma sq_sub_one_eq (n : ℕ) : n ^ 2 - 1 = (n - 1) * (n + 1) := by
  have h := Nat.sq_sub_sq n 1; rwa [one_pow, mul_comm] at h
private lemma ne_three_of_four_primes {n p₁ p₂ p₃ p₄ : ℕ} (hcard : n.primeFactors.card = 3)
    (hp₁ : p₁.Prime) (hd₁ : p₁ ∣ n) (hp₂ : p₂.Prime) (hd₂ : p₂ ∣ n) (hp₃ : p₃.Prime)
    (hd₃ : p₃ ∣ n) (hp₄ : p₄.Prime) (hd₄ : p₄ ∣ n) (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃)
    (h₁₄ : p₁ ≠ p₄) (h₂₃ : p₂ ≠ p₃) (h₂₄ : p₂ ≠ p₄) (h₃₄ : p₃ ≠ p₄) : False := by
  have hn : n ≠ 0 := by rintro rfl; simp at hcard
  have hsub : ({p₁, p₂, p₃, p₄} : Finset ℕ) ⊆ n.primeFactors := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact Nat.mem_primeFactors.mpr ⟨‹_›, ‹_›, hn⟩
  have := (Finset.card_eq_four.mpr ⟨p₁, p₂, p₃, p₄, h₁₂, h₁₃, h₁₄, h₂₃, h₂₄, h₃₄, rfl⟩) ▸
    Finset.card_le_card hsub; omega
private lemma ne_three_of_lt_primes {n p₁ p₂ p₃ p₄ : ℕ} (hcard : n.primeFactors.card = 3)
    (hp₁ : p₁.Prime) (hd₁ : p₁ ∣ n) (hp₂ : p₂.Prime) (hd₂ : p₂ ∣ n) (hp₃ : p₃.Prime)
    (hd₃ : p₃ ∣ n) (hp₄ : p₄.Prime) (hd₄ : p₄ ∣ n) (h₁₂ : p₁ < p₂) (h₂₃ : p₂ < p₃)
    (h₃₄ : p₃ < p₄) : False :=
  ne_three_of_four_primes hcard hp₁ hd₁ hp₂ hd₂ hp₃ hd₃ hp₄ hd₄ h₁₂.ne (by omega)
    (by omega) h₂₃.ne (by omega) h₃₄.ne
private lemma d_ne_three_of_three_odd (d : ValidLieTypeIndex)
    (hcard : d.expectedOrder.primeFactors.card = 3) {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime) (h2₁ : p₁ ≠ 2)
    (hd₁ : p₁ ∣ d.expectedOrder) (hp₂ : p₂.Prime) (h2₂ : p₂ ≠ 2) (hd₂ : p₂ ∣ d.expectedOrder)
    (hp₃ : p₃.Prime) (h2₃ : p₃ ≠ 2) (hd₃ : p₃ ∣ d.expectedOrder) (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃)
    (h₂₃ : p₂ ≠ p₃) : False :=
  ne_three_of_four_primes hcard Nat.prime_two d.two_dvd_expectedOrder hp₁ hd₁ hp₂ hd₂ hp₃ hd₃
    h2₁.symm h2₂.symm h2₃.symm h₁₂ h₁₃ h₂₃
private lemma d_ne_three_of_lt (d : ValidLieTypeIndex)
    (hcard : d.expectedOrder.primeFactors.card = 3) {p₁ p₂ p₃ : ℕ} (hd₁ : p₁ ∣ d.expectedOrder)
    (hd₂ : p₂ ∣ d.expectedOrder) (hd₃ : p₃ ∣ d.expectedOrder) (hp : p₁.Prime ∧ p₂.Prime ∧
      p₃.Prime ∧ 2 < p₁ ∧ p₁ < p₂ ∧ p₂ < p₃ := by decide) : False :=
  d_ne_three_of_three_odd d hcard hp.1 (by omega) hd₁ hp.2.1 (by omega) hd₂ hp.2.2.1 (by omega)
    hd₃ hp.2.2.2.2.1.ne (by omega) hp.2.2.2.2.2.ne
private lemma d_ne_three_of_eq (d : ValidLieTypeIndex)
    (hcard : d.expectedOrder.primeFactors.card = 3) (N : ℕ) (hN : d.expectedOrder = N)
    (p₁ p₂ p₃ : ℕ)
    (hp : p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ 2 < p₁ ∧ p₁ < p₂ ∧ p₂ < p₃ := by decide)
    (hd : p₁ ∣ N ∧ p₂ ∣ N ∧ p₃ ∣ N := by decide) : False :=
  d_ne_three_of_lt d hcard (hN ▸ hd.1) (hN ▸ hd.2.1) (hN ▸ hd.2.2) hp
private lemma minFac_odd_prime {n : ℕ} (hn : 3 ≤ n) (ho : ¬ 2 ∣ n) :
    n.minFac.Prime ∧ n.minFac ≠ 2 ∧ n.minFac ∣ n :=
  ⟨Nat.minFac_prime (by omega), fun h ↦ ho (h ▸ Nat.minFac_dvd n), Nat.minFac_dvd n⟩
private lemma not_dvd_gcd_pow_sub_one (q : PrimePower) {r : ℕ} (hr : 1 ≤ r) (c : ℕ) :
    ¬ q.p ∣ Nat.gcd c (q.card ^ r - 1) := fun hd ↦ q.prime_p.not_dvd_one <| by
  have hs := Nat.dvd_sub ((p_dvd_card q).trans (dvd_pow_self _ (by omega : r ≠ 0)))
    (hd.trans (Nat.gcd_dvd_right _ _))
  rwa [Nat.sub_sub_self (Nat.one_le_pow r q.card q.isPrimePow_card.pos)] at hs
private lemma not_dvd_gcd_pow_add_one (q : PrimePower) {r : ℕ} (hr : 1 ≤ r) (c : ℕ) :
    ¬ q.p ∣ Nat.gcd c (q.card ^ r + 1) := fun hd ↦ q.prime_p.not_dvd_one <| by
  simpa using Nat.dvd_sub (hd.trans (Nat.gcd_dvd_right _ _))
    ((p_dvd_card q).trans (dvd_pow_self _ (by omega : r ≠ 0)))
private lemma not_char_dvd_centerOrder (d : ValidLieTypeIndex) :
    ¬ d.val.characteristic ∣ d.centerOrder := by
  obtain ⟨d, hv⟩ := d; change ¬ d.characteristic ∣ d.centerOrder; cases d with
  | A _ q | B _ q | C _ q | E6 q | E7 q =>
    simpa [centerOrder_def] using not_dvd_gcd_pow_sub_one q (le_refl 1) _
  | twistedA _ q | twistedE6 q =>
    simpa [centerOrder_def] using not_dvd_gcd_pow_add_one q (le_refl 1) _
  | D _ q | twistedD _ q =>
    have := (inStandardRange_iff _).mp ((valid_iff _).mp hv).1
    first | simpa [centerOrder_def] using not_dvd_gcd_pow_sub_one q (by omega) _
          | simpa [centerOrder_def] using not_dvd_gcd_pow_add_one q (by omega) _
  | E8 q | F4 q | G2 q | trialityD4 q => simp [centerOrder_def, q.prime_p.ne_one]
  | suzuki _ | reeG2 _ | reeF4 _ | tits => simp [centerOrder_def]
private lemma char_pow_dvd_expectedOrder (d : ValidLieTypeIndex) {k : ℕ} (hdvd :
    d.val.characteristic ^ k ∣ d.chevalleyOrder) : d.val.characteristic ^ k ∣ d.expectedOrder :=
  ((d.characteristic_prime.coprime_iff_not_dvd.mpr (not_char_dvd_centerOrder d)).pow_left
    k).dvd_of_dvd_mul_left (d.centerOrder_mul_expectedOrder.symm ▸ hdvd)
private lemma prime_pow_dvd_expectedOrder (d : ValidLieTypeIndex) (q : PrimePower)
    (hq : d.val.characteristic = q.p) {k : ℕ} (hdvd : q.card ^ k ∣ d.chevalleyOrder) :
    q.p ^ (k * q.exponent) ∣ d.expectedOrder := hq ▸ char_pow_dvd_expectedOrder d
  (k := k * q.exponent) (by rw [hq, mul_comm, pow_mul, ← card_def]; exact hdvd)
private lemma prime_dvd_expectedOrder (d : ValidLieTypeIndex) (q : PrimePower) (hq :
    d.val.characteristic = q.p) {k : ℕ} (hk : 1 ≤ k) (hdvd : q.card ^ k ∣ d.chevalleyOrder) :
    q.p ∣ d.expectedOrder := (dvd_pow_self q.p (Nat.mul_pos hk q.exponent_pos).ne').trans
  (prime_pow_dvd_expectedOrder d q hq hdvd)
private lemma dvd_expectedOrder (d : ValidLieTypeIndex) {r : ℕ} (hr : r.Prime)
    (hdvd : r ∣ d.chevalleyOrder) (hnc : ¬ r ∣ d.centerOrder) : r ∣ d.expectedOrder :=
  (hr.coprime_iff_not_dvd.mpr hnc).dvd_of_dvd_mul_left
    (d.centerOrder_mul_expectedOrder.symm ▸ hdvd)
private lemma zsigmondy_ne_prime {q : PrimePower} {m r : ℕ}
    (hz : Nat.IsZsigmondyPrime q.card m r) : r ≠ q.p := fun h ↦ hz.not_dvd_base (h ▸ p_dvd_card q)
private lemma zsigmondy_not_dvd_gcd_sub_one {q m r c : ℕ} (hz : Nat.IsZsigmondyPrime q m r)
    (hm : 2 ≤ m) : ¬ r ∣ Nat.gcd c (q - 1) := fun hd ↦
  hz.not_dvd_of_lt zero_lt_one (by omega) (by simpa using hd.trans (Nat.gcd_dvd_right _ _))
private lemma zsigmondy_not_dvd_gcd_add_one {q m r c : ℕ} (hz : Nat.IsZsigmondyPrime q m r)
    (hm : 3 ≤ m) : ¬ r ∣ Nat.gcd c (q + 1) := fun hd ↦ hz.not_dvd_of_lt (by decide : 0 < 2)
  (by omega) ((hd.trans (Nat.gcd_dvd_right _ _)).trans ⟨q - 1, by rw [sq_sub_one_eq, mul_comm]⟩)
private lemma zsigmondy_not_dvd_four {a m r : ℕ} (hz : Nat.IsZsigmondyPrime a m r)
    (hm : 2 ≤ m) : ¬ r ∣ 4 := fun hd ↦ hz.ne_two_of_two_le hm <|
  (Nat.prime_dvd_prime_iff_eq hz.prime Nat.prime_two).mp <|
    hz.prime.dvd_of_dvd_pow (show r ∣ 2 ^ 2 by simpa using hd)
private lemma zsigmondy_not_dvd_gcd_three {a m r c : ℕ} (hz : Nat.IsZsigmondyPrime a m r)
    (hm : 3 ≤ m) : ¬ r ∣ Nat.gcd 3 c := fun hd ↦ Nat.not_dvd_of_pos_of_lt (by decide)
  (by have := hz.lt_prime; omega) (hd.trans (Nat.gcd_dvd_left _ _))
private lemma exists_odd_prime_dvd_or_eq_two_pow {n : ℕ} (hn : n ≠ 0) :
    (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ n) ∨ ∃ j : ℕ, n = 2 ^ j := by
  by_cases h1 : ordCompl[2] n = 1
  · exact Or.inr ⟨_, (Nat.ordProj_mul_ordCompl_eq_self n 2).symm.trans (by rw [h1, mul_one])⟩
  · have hd := Nat.minFac_dvd (ordCompl[2] n)
    exact Or.inl ⟨_, Nat.minFac_prime h1, fun h2 ↦ Nat.not_dvd_ordCompl Nat.prime_two hn
      (by rwa [h2] at hd), hd.trans (Nat.ordCompl_dvd n 2)⟩
private lemma pow_sub_one_dvd_pow_mul_sub_one (q k m : ℕ) : q ^ k - 1 ∣ q ^ (k * m) - 1 := by
  simpa [pow_mul] using Nat.sub_dvd_pow_sub_pow (q ^ k) 1 m
private lemma zsig_two_dvd_card_pow_sub_one {q : PrimePower} (hp2 : q.p = 2) {n m r : ℕ}
    (hz : Nat.IsZsigmondyPrime 2 n r) (hnm : n ∣ m * q.exponent) : r ∣ q.card ^ m - 1 := by
  obtain ⟨t, ht⟩ := hnm; rw [card_def, hp2, ← pow_mul, mul_comm q.exponent m, ht]
  exact hz.dvd.trans (pow_sub_one_dvd_pow_mul_sub_one 2 n t)
private lemma zsig_two_dvd_card_pow_add_one {q : PrimePower} (hp2 : q.p = 2) {k r : ℕ}
    (hk : 0 < k) (hz : Nat.IsZsigmondyPrime 2 (2 * (k * q.exponent)) r) : r ∣ q.card ^ k + 1 := by
  rw [card_def, hp2, ← pow_mul, mul_comm q.exponent k]
  exact hz.dvd_pow_add_one_of_two_mul (Nat.mul_pos hk q.exponent_pos)
private lemma two_le_exp_of_ne_card {q : PrimePower} {p : ℕ} (hp : q.p = p) (hqp : q.card ≠ p) :
    2 ≤ q.exponent := by
  by_contra; have := q.exponent_pos
  exact hqp (by rw [card_def, hp, show q.exponent = 1 by omega, pow_one])
private lemma lie_three_zsig_gen (d : ValidLieTypeIndex)
    (hcard : d.expectedOrder.primeFactors.card = 3) {a u v w r₁ r₂ r₃ : ℕ} (hu2 : 2 ≤ u)
    (huv : u < v) (hvw : v < w) (z₁ : Nat.IsZsigmondyPrime a u r₁)
    (hd₁ : r₁ ∣ d.expectedOrder) (z₂ : Nat.IsZsigmondyPrime a v r₂) (hd₂ : r₂ ∣ d.expectedOrder)
    (z₃ : Nat.IsZsigmondyPrime a w r₃) (hd₃ : r₃ ∣ d.expectedOrder) : False :=
  d_ne_three_of_three_odd d hcard z₁.prime (z₁.ne_two_of_two_le hu2) hd₁ z₂.prime
    (z₂.ne_two_of_two_le (by omega)) hd₂ z₃.prime (z₃.ne_two_of_two_le (by omega)) hd₃
    (z₁.ne_of_ne z₂ huv.ne) (z₁.ne_of_ne z₃ (by omega)) (z₂.ne_of_ne z₃ hvw.ne)
private lemma lie_three_zsig (d : ValidLieTypeIndex)
    (hcard : d.expectedOrder.primeFactors.card = 3) (a : ℕ) (ha : 3 ≤ a) {u v w : ℕ}
    (hu : 3 ≤ u) (huv : u < v) (hvw : v < w)
    (hdu : ∀ r, Nat.IsZsigmondyPrime a u r → r ∣ d.expectedOrder)
    (hdv : ∀ r, Nat.IsZsigmondyPrime a v r → r ∣ d.expectedOrder)
    (hdw : ∀ r, Nat.IsZsigmondyPrime a w r → r ∣ d.expectedOrder) : False :=
  let ⟨_, z₁⟩ := exists_isZsigmondyPrime_of_three_le ha hu
  let ⟨_, z₂⟩ := exists_isZsigmondyPrime_of_three_le ha (by omega : 3 ≤ v)
  let ⟨_, z₃⟩ := exists_isZsigmondyPrime_of_three_le ha (by omega : 3 ≤ w)
  lie_three_zsig_gen d hcard (by omega) huv hvw z₁ (hdu _ z₁) z₂ (hdv _ z₂) z₃ (hdw _ z₃)
private lemma lie_prime_two_zsig (d : ValidLieTypeIndex)
    (hcard : d.expectedOrder.primeFactors.card = 3) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hpd : p ∣ d.expectedOrder) (a : ℕ) (ha : 3 ≤ a) {u v : ℕ} (hu : 3 ≤ u) (huv : u < v)
    (hpu : ∀ r, Nat.IsZsigmondyPrime a u r → r ≠ p)
    (hpv : ∀ r, Nat.IsZsigmondyPrime a v r → r ≠ p)
    (hdu : ∀ r, Nat.IsZsigmondyPrime a u r → r ∣ d.expectedOrder)
    (hdv : ∀ r, Nat.IsZsigmondyPrime a v r → r ∣ d.expectedOrder) : False :=
  let ⟨_, z₁⟩ := exists_isZsigmondyPrime_of_three_le ha hu
  let ⟨_, z₂⟩ := exists_isZsigmondyPrime_of_three_le ha (by omega : 3 ≤ v)
  d_ne_three_of_three_odd d hcard hp hp2 hpd z₁.prime (z₁.ne_two_of_two_le (by omega)) (hdu _ z₁)
    z₂.prime (z₂.ne_two_of_two_le (by omega)) (hdv _ z₂) (hpu _ z₁).symm (hpv _ z₂).symm
    (z₁.ne_of_ne z₂ huv.ne)
private lemma lie_four_primes_of_zsig (d : ValidLieTypeIndex)
    (hcard : d.expectedOrder.primeFactors.card = 3) (q : PrimePower) (hq3 : 3 ≤ q.card) (m n : ℕ)
    (hm : 3 ≤ m) (hmn : m < n) (hp_dvd : q.p ≠ 2 → q.p ∣ d.expectedOrder)
    (hz2 : q.p = 2 → ∀ r, Nat.IsZsigmondyPrime q.card 2 r → r ∣ d.expectedOrder)
    (hzm : ∀ r, Nat.IsZsigmondyPrime q.card m r → r ∣ d.expectedOrder)
    (hzn : ∀ r, Nat.IsZsigmondyPrime q.card n r → r ∣ d.expectedOrder) : False := by
  by_cases hp2 : q.p = 2
  · obtain ⟨r₂, hz₂⟩ := Nat.exists_isZsigmondyPrime_pow_of_two_le q.prime_p
      (two_le_exp_of_ne_card hp2 (by omega)) (N := 2) (by decide); rw [← card_def] at hz₂
    exact lie_prime_two_zsig d hcard r₂ hz₂.prime (hz₂.ne_two_of_two_le (by decide))
      (hz2 hp2 _ hz₂) q.card hq3 hm hmn (fun _ z ↦ (hz₂.ne_of_ne z (by omega)).symm)
      (fun _ z ↦ (hz₂.ne_of_ne z (by omega)).symm) hzm hzn
  · exact lie_prime_two_zsig d hcard q.p q.prime_p hp2 (hp_dvd hp2) q.card hq3 hm hmn
      (fun _ z ↦ zsigmondy_ne_prime z) (fun _ z ↦ zsigmondy_ne_prime z) hzm hzn
private lemma lie_two_pow_three_zsig (d : ValidLieTypeIndex)
    (hcard : d.expectedOrder.primeFactors.card = 3) {u v w : ℕ} (hu2 : 2 ≤ u) (huv : u < v)
    (hvw : v < w) (hu6 : u ≠ 6) (hv6 : v ≠ 6) (hw6 : w ≠ 6)
    (hdu : ∀ r, Nat.IsZsigmondyPrime 2 u r → r ∣ d.expectedOrder)
    (hdv : ∀ r, Nat.IsZsigmondyPrime 2 v r → r ∣ d.expectedOrder)
    (hdw : ∀ r, Nat.IsZsigmondyPrime 2 w r → r ∣ d.expectedOrder) : False :=
  let ⟨_, z₁⟩ := exists_isZsigmondyPrime_two hu2 hu6
  let ⟨_, z₂⟩ := exists_isZsigmondyPrime_two (by omega : 2 ≤ v) hv6
  let ⟨_, z₃⟩ := exists_isZsigmondyPrime_two (by omega : 2 ≤ w) hw6
  lie_three_zsig_gen d hcard hu2 huv hvw z₁ (hdu _ z₁) z₂ (hdv _ z₂) z₃ (hdw _ z₃)
private lemma two_le_of_three_le_two_pow {j : ℕ} (h : 3 ≤ 2 ^ j) : 2 ≤ j :=
  Nat.lt_of_not_ge fun hj ↦ by have := Nat.pow_le_pow_right Nat.zero_lt_two hj; omega
private lemma ne_of_odd_prime_dvd_diff_two {p q a b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpa : p ∣ a) (hqb : q ∣ b) (hdiff : b - a = 2) : p ≠ q := fun h ↦ hp2 <|
  (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp <| hdiff ▸ Nat.dvd_sub (h ▸ hqb) hpa
private lemma two_pow_sub_add_primes {t : ℕ} (ht : 2 ≤ t) : ∃ p₁ p₂ : ℕ,
    p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ 2 ∧ p₂ ≠ 2 ∧ p₁ ≠ p₂ ∧ p₁ ∣ 2 ^ t - 1 ∧ p₂ ∣ 2 ^ t + 1 := by
  have h4t : 4 ≤ 2 ^ t := Nat.pow_le_pow_right Nat.zero_lt_two ht
  have h2t : 2 ∣ 2 ^ t := dvd_pow_self 2 (by omega)
  obtain ⟨hp₁, hp₁2, hd₁⟩ := minFac_odd_prime (n := 2 ^ t - 1) (by omega) (fun _ ↦ by omega)
  obtain ⟨hp₂, hp₂2, hd₂⟩ := minFac_odd_prime (n := 2 ^ t + 1) (by omega) (fun _ ↦ by omega)
  exact ⟨_, _, hp₁, hp₂, hp₁2, hp₂2, ne_of_odd_prime_dvd_diff_two hp₁ hp₁2 hd₁ hd₂ (by omega),
    hd₁, hd₂⟩
private lemma three_dvd_two_pow_odd_add_one (s : ℕ) : 3 ∣ 2 ^ (2 * s + 1) + 1 := by
  refine Nat.dvd_of_mod_eq_zero ?_; rw [pow_add, pow_mul]
  norm_num [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
private lemma three_dvd_sq_sub_one {q : ℕ} (hq : ¬ 3 ∣ q) : 3 ∣ q ^ 2 - 1 := by
  rw [sq_sub_one_eq]; rcases (by omega : q % 3 = 1 ∨ q % 3 = 2) with h | h <;>
    [exact dvd_mul_of_dvd_left (by omega) _; exact dvd_mul_of_dvd_right (by omega) _]
private lemma nine_dvd_cube_sub_one {q : ℕ} (hq : 3 ∣ q - 1) (hq1 : 1 ≤ q) : 9 ∣ q ^ 3 - 1 := by
  obtain ⟨k, _⟩ := hq; exact ⟨k * (3 * k ^ 2 + 3 * k + 1), by
    zify [Nat.one_le_pow 3 q hq1]; rw [show (q : ℤ) = 3 * k + 1 by omega]; ring⟩
private lemma nine_dvd_cube_add_one {q : ℕ} (hq : 3 ∣ q + 1) : 9 ∣ q ^ 3 + 1 := by
  obtain ⟨k, _⟩ := hq; exact Int.natCast_dvd_natCast.mp ⟨3 * (k : ℤ) ^ 3 - 3 * k ^ 2 + k, by
    push_cast; rw [show (q : ℤ) = 3 * k - 1 by omega]; ring⟩
private lemma dvd_mul_prod_Icc (f : ℕ → ℕ) {c a b i : ℕ} (hai : a ≤ i) (hib : i ≤ b) :
    f i ∣ c * ∏ j ∈ Finset.Icc a b, f j :=
  dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem f (Finset.mem_Icc.mpr ⟨hai, hib⟩)) _
private lemma dvd_chevalleyOrder_twistedA {r i : ℕ} (q : PrimePower) (hi2 : 2 ≤ i)
    (hir : i ≤ r + 1) : (if Even i then q.card ^ i - 1 else q.card ^ i + 1) ∣
      (LieTypeIndex.twistedA r q).chevalleyOrder := chevalleyOrder_twistedA r q ▸
  dvd_mul_prod_Icc (fun j ↦ if Even j then q.card ^ j - 1 else q.card ^ j + 1) hi2 hir
private lemma primePower_eq_of_card_eq_prime {q : PrimePower} {p : ℕ} (hp : p.Prime)
    (hcard : q.card = p) : q = ⟨p, 1, hp, Nat.one_pos⟩ :=
  have hpq : q.p = p := (Nat.prime_dvd_prime_iff_eq q.prime_p hp).mp (hcard ▸ p_dvd_card q)
  PrimePower.ext hpq (Nat.pow_right_injective hp.one_lt (by simpa [hpq, card_def] using hcard))

private lemma A_one_even_ge_four_four_primes (q : PrimePower) (hv : (LieTypeIndex.A 1 q).Valid)
    (hcard : (ValidLieTypeIndex.expectedOrder ⟨.A 1 q, hv⟩).primeFactors.card = 3)
    (hp2 : q.p = 2) (he4 : 4 ≤ q.exponent) : False := by
  let d : ValidLieTypeIndex := ⟨.A 1 q, hv⟩; have hgcd : Nat.gcd 2 (2 ^ q.exponent - 1) = 1 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦ by
      have := Nat.one_le_pow q.exponent 2 Nat.zero_lt_two
      have := dvd_pow_self 2 q.exponent_pos.ne'; omega).gcd_eq_one
  have hN : d.expectedOrder = 2 ^ q.exponent * (2 ^ (2 * q.exponent) - 1) := by
    simp only [d, expectedOrder_mk, chevalleyOrder_A, centerOrder_A,
      show 1 * (1 + 1) / 2 = 1 by decide, pow_one, show Finset.Icc 2 (1 + 1) = {2} by decide,
      Finset.prod_singleton, card_def, hp2, show (1 + 1 : ℕ) = 2 by decide, hgcd, Nat.div_one]
    rw [← pow_mul, mul_comm q.exponent 2]
  by_cases he6 : q.exponent = 6
  · exact d_ne_three_of_eq d hcard 262080 (by rw [hN, he6]; decide) 3 5 7
  · have hsub {x} (hx : x ∣ 2 ^ (2 * q.exponent) - 1) := hN ▸ dvd_mul_of_dvd_right hx _
    obtain ⟨_, z₁⟩ := exists_isZsigmondyPrime_two (by omega : 2 ≤ q.exponent) he6
    obtain ⟨_, z₂⟩ := exists_isZsigmondyPrime_two (by omega : 2 ≤ 2 * q.exponent) (by omega)
    have hpow2 := mul_comm q.exponent 2 ▸ pow_sub_one_dvd_pow_mul_sub_one 2 q.exponent 2
    exact d_ne_three_of_three_odd d hcard Nat.prime_three (by decide)
      (hsub ((by decide : 3 ∣ 2 ^ 2 - 1).trans (pow_sub_one_dvd_pow_mul_sub_one 2 2 q.exponent)))
      z₁.prime z₁.ne_two_of_two (hsub (z₁.dvd.trans hpow2)) z₂.prime z₂.ne_two_of_two
      (hsub z₂.dvd) (by have := z₁.lt_prime; omega) (by have := z₂.lt_prime; omega)
      (z₁.ne_of_ne z₂ (by omega))
private lemma prime_sq_eq_two_pow_add_one {p k : ℕ} (hp : p.Prime) (h : p ^ 2 = 2 ^ k + 1) :
    p = 3 := by
  have hk0 : k ≠ 0 := by rintro rfl; nlinarith [hp.two_le]
  have hsq : (p - 1) * (p + 1) = 2 ^ k := by rw [← sq_sub_one_eq, h, Nat.add_sub_cancel]
  obtain ⟨u, _, hu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨p + 1, hsq.symm⟩
  obtain ⟨v, _, hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨p - 1, hsq.symm.trans (mul_comm _ _)⟩
  have huv : u < v := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (by rw [← hu, ← hv]; have := hp.two_le; omega)
  have hd2 : 2 ^ u ∣ 2 := by
    conv_rhs => rw [show (2 : ℕ) = p + 1 - (p - 1) by have := hp.two_le; omega, hv, hu]
    exact Nat.dvd_sub (Nat.pow_dvd_pow 2 huv.le) (dvd_refl _)
  have hu2 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (lt_of_le_of_lt (Nat.le_of_dvd (by decide) hd2) (by decide : 2 < 2 ^ 2))
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl
  · rw [pow_zero] at hu; have := dvd_pow_self 2 hk0; rw [show p = 2 by omega] at h; omega
  · rw [pow_one] at hu; omega
private lemma A_one_odd_cases (q : PrimePower) (hv : (LieTypeIndex.A 1 q).Valid) (hp2 : q.p ≠ 2)
    (hcard : (ValidLieTypeIndex.expectedOrder ⟨.A 1 q, hv⟩).primeFactors.card = 3) :
    (q.p = 7 ∧ q.exponent = 1) ∨ (q.p = 17 ∧ q.exponent = 1) := by
  let d : ValidLieTypeIndex := ⟨.A 1 q, hv⟩; obtain ⟨hrange, hndup⟩ := (valid_iff _).mp hv
  simp only [inStandardRange_iff, isDuplicateRepresentative_iff] at hrange hndup
  have hq_ne9 : q.card ≠ 9 := fun h ↦ hndup (Or.inl ⟨trivial, Or.inr (Or.inr h)⟩)
  have hp3 : 3 ≤ q.p := by have := q.prime_p.two_le; omega
  obtain ⟨m, _⟩ : Odd q.card := card_def q ▸ (q.prime_p.odd_of_ne_two hp2).pow
  have hq7 : 7 ≤ q.card := by_contra fun _ ↦
    have := hrange.2 trivial; hndup (Or.inl ⟨trivial, Or.inr (Or.inl (by omega))⟩)
  let a := (q.card - 1) / 2; let b := (q.card + 1) / 2
  have hN : d.expectedOrder = 2 * q.card * a * b := by
    have hgcd : Nat.gcd 2 (q.card - 1) = 2 := Nat.gcd_eq_left ⟨m, by omega⟩
    have hsq : q.card ^ 2 - 1 = 2 * (2 * a * b) := by
      rw [sq_sub_one_eq, show q.card - 1 = 2 * a by omega, show q.card + 1 = 2 * b by omega]; ring
    simp only [d, expectedOrder_mk, chevalleyOrder_A, centerOrder_A,
      show 1 * (1 + 1) / 2 = 1 by decide, pow_one, show Finset.Icc 2 (1 + 1) = {2} by decide,
      Finset.prod_singleton, hgcd, hsq]
    rw [← mul_assoc, mul_comm q.card 2, mul_assoc 2, Nat.mul_div_cancel_left _ (by decide)]; ring
  have hpdvd : q.p ∣ d.expectedOrder :=
    hN ▸ (p_dvd_card q).trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  have hda {r} (hd : r ∣ a) := hN ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _
  have hdb {r} (hd : r ∣ b) := hN ▸ dvd_mul_of_dvd_right hd _
  have hcop_ap {r} (hd : r ∣ a) : r ≠ q.p := fun h ↦ q.prime_p.not_dvd_one <| (show q.card - 2 * a
    = 1 by omega) ▸ Nat.dvd_sub (p_dvd_card q) ((h ▸ hd).trans (dvd_mul_left a 2))
  have hcop_bp {r} (hd : r ∣ b) : r ≠ q.p := fun h ↦ q.prime_p.not_dvd_one <| (show 2 * b - q.card
    = 1 by omega) ▸ Nat.dvd_sub ((h ▸ hd).trans (dvd_mul_left b 2)) (p_dvd_card q)
  rcases exists_odd_prime_dvd_or_eq_two_pow (by omega : a ≠ 0) with
      ⟨r₁, hr₁, hr₁2, hda'⟩ | ⟨j, ha2⟩
  · rcases exists_odd_prime_dvd_or_eq_two_pow (by omega : b ≠ 0) with
        ⟨r₂, hr₂, hr₂2, hdb'⟩ | ⟨j, hb2⟩
    · exact False.elim <| d_ne_three_of_three_odd d hcard q.prime_p hp2 hpdvd hr₁ hr₁2 (hda hda')
        hr₂ hr₂2 (hdb hdb') (hcop_ap hda').symm (hcop_bp hdb').symm fun h ↦
        hr₁.not_dvd_one <| (show b - a = 1 by omega) ▸ Nat.dvd_sub (h ▸ hdb') hda'
    · have hj2 := two_le_of_three_le_two_pow (by omega : 3 ≤ 2 ^ j)
      have hpow : q.p ^ q.exponent = 2 ^ (j + 1) - 1 := by
        have := hb2 ▸ pow_succ' 2 j; rw [← card_def]; omega
      have he1 := Nat.eq_one_of_prime_pow_eq_two_pow_sub_one q.prime_p (by omega) hpow
      have hqp : q.p = 2 ^ (j + 1) - 1 := by simpa [he1] using hpow
      rcases eq_or_lt_of_le hj2 with rfl | hj3
      · exact Or.inl ⟨by omega, he1⟩
      · obtain ⟨t, ht⟩ : Odd (j + 1) := by_contra fun hev ↦ by
          obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hev
          have : 4 ≤ 2 ^ t := Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 2 ≤ t)
          exact @Nat.not_prime_mul (2 ^ t - 1) (2 ^ t + 1) (by omega) (by omega) (by
            rw [← sq_sub_one_eq, ← pow_mul, show t * 2 = j + 1 by omega, ← hqp]; exact q.prime_p)
        have hfa : a = (2 ^ t - 1) * (2 ^ t + 1) := by
          rw [show a = 2 ^ j - 1 by omega, show j = 2 * t by omega, mul_comm 2 t, pow_mul,
            sq_sub_one_eq]
        obtain ⟨s₁, s₂, hs₁, hs₂, hs₁2, hs₂2, hs₁s₂, hdm₁, hdm₂⟩ :=
          two_pow_sub_add_primes (by omega : 2 ≤ t)
        have hds₁ := hfa ▸ dvd_mul_of_dvd_left hdm₁ _
        have hds₂ := hfa ▸ dvd_mul_of_dvd_right hdm₂ _
        exact False.elim <| d_ne_three_of_three_odd d hcard q.prime_p hp2 hpdvd hs₁ hs₁2
          (hda hds₁) hs₂ hs₂2 (hda hds₂) (hcop_ap hds₁).symm (hcop_ap hds₂).symm hs₁s₂
  · have hj2 := two_le_of_three_le_two_pow (by omega : 3 ≤ 2 ^ j)
    have hpow : q.p ^ q.exponent = 2 ^ (j + 1) + 1 := by
      have := ha2 ▸ pow_succ' 2 j; rw [← card_def]; omega
    have he1 : q.exponent = 1 := by_contra fun hne ↦ by
      rcases eq_or_lt_of_le (by have := q.exponent_pos; omega : 2 ≤ q.exponent) with h2 | h3
      · exact hq_ne9 (by rw [card_def, ← h2,
          prime_sq_eq_two_pow_add_one q.prime_p (h2.symm ▸ hpow)]; decide)
      · obtain ⟨r, hz⟩ := exists_isZsigmondyPrime_of_three_le hp3 h3
        exact absurd ((Nat.prime_dvd_prime_iff_eq hz.prime Nat.prime_two).mp
          (hz.prime.dvd_of_dvd_pow (by have := hz.dvd; rwa [hpow, Nat.add_sub_cancel] at this)))
          (hz.ne_two_of_two_le (by omega))
    have hqp : q.p = 2 ^ (j + 1) + 1 := by simpa [he1] using hpow
    obtain ⟨t, ht⟩ : Even (j + 1) := by_contra fun hev ↦ by
      obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp hev
      have : q.p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three q.prime_p).mp
        (hqp ▸ ht ▸ three_dvd_two_pow_odd_add_one t)).symm
      rw [card_def, he1, this] at hq7; omega
    rcases eq_or_lt_of_le (show 2 ≤ t by omega) with rfl | ht3
    · exact Or.inr ⟨by rw [hqp, ht]; decide, he1⟩
    · obtain ⟨r, hz⟩ := exists_isZsigmondyPrime_two (by omega : 2 ≤ 2 * j) (by omega)
      have hdrb : r ∣ b :=
        (show b = 2 ^ j + 1 by omega) ▸ hz.dvd_pow_add_one_of_two_mul (by omega)
      exact False.elim <| d_ne_three_of_three_odd d hcard q.prime_p hp2 hpdvd Nat.prime_three
        (by decide) (hdb ((show b = 2 ^ j + 1 by omega) ▸
          (show j = 2 * (t - 1) + 1 by omega) ▸ three_dvd_two_pow_odd_add_one (t - 1)))
        hz.prime hz.ne_two_of_two (hdb hdrb)
        (fun h ↦ by rw [card_def, he1, h] at hq7; omega) (hcop_bp hdrb).symm
        (by have := hz.lt_prime; omega)
private lemma A2_twistedA2_odd_ne_three (d : ValidLieTypeIndex)
    (hcard : d.expectedOrder.primeFactors.card = 3) (q : PrimePower) (hqc3 : q.card ≠ 3)
    (hp2 : q.p ≠ 2) (hpdvd : q.p ∣ d.expectedOrder) (hcen : d.centerOrder ∣ 3)
    (hd2 : q.card ^ 2 - 1 ∣ d.chevalleyOrder)
    (h27 : ¬ 3 ∣ q.card → 3 ∣ d.centerOrder → 27 ∣ d.chevalleyOrder) {r_hi : ℕ}
    (hrp : r_hi.Prime) (_ : 3 < r_hi) (hr2 : r_hi ≠ 2) (hrq : r_hi ≠ q.p)
    (hdr : r_hi ∣ d.expectedOrder) (hr2_ne : ∀ r₂, Nat.IsZsigmondyPrime q.card 2 r₂ → r₂ ≠ r_hi) :
    False := by
  by_cases hp3 : q.p = 3
  · obtain ⟨r₂, hz₂⟩ := Nat.exists_isZsigmondyPrime_pow_of_two_le q.prime_p
      (two_le_exp_of_ne_card hp3 hqc3) (N := 2) (by decide); rw [← card_def] at hz₂
    exact d_ne_three_of_three_odd d hcard q.prime_p hp2 hpdvd hz₂.prime
      (hz₂.ne_two_of_two_le (by decide)) (dvd_expectedOrder d hz₂.prime (hz₂.dvd.trans hd2)
        fun h ↦ (hp3 ▸ zsigmondy_ne_prime hz₂)
          ((Nat.prime_dvd_prime_iff_eq hz₂.prime Nat.prime_three).mp (h.trans hcen)))
      hrp hr2 hdr (zsigmondy_ne_prime hz₂).symm hrq.symm (hr2_ne _ hz₂)
  · have hnot3q : ¬ 3 ∣ q.card := fun h3 ↦ hp3 <| ((Nat.prime_dvd_prime_iff_eq Nat.prime_three
      q.prime_p).mp (Nat.prime_three.dvd_of_dvd_pow (by rwa [← card_def]))).symm
    have hd3 : 3 ∣ d.expectedOrder := by
      by_cases h3c : 3 ∣ d.centerOrder
      · have h27' := h27 hnot3q h3c
        rw [← d.centerOrder_mul_expectedOrder, Nat.dvd_antisymm hcen h3c] at h27'
        obtain ⟨t, _⟩ := h27'; exact ⟨3 * t, by linarith⟩
      · exact dvd_expectedOrder d Nat.prime_three ((three_dvd_sq_sub_one hnot3q).trans hd2) h3c
    exact d_ne_three_of_three_odd d hcard q.prime_p hp2 hpdvd Nat.prime_three (by decide) hd3
      hrp hr2 hdr hp3 hrq.symm (by omega)
private lemma A2_twistedA2_two_pow_ne_three (d : ValidLieTypeIndex)
    (hcard : d.expectedOrder.primeFactors.card = 3) (q : PrimePower) (hp2 : q.p = 2)
    (he2 : 2 ≤ q.exponent) (hcen3 : d.centerOrder ∣ 3) (hd2 : q.card ^ 2 - 1 ∣ d.chevalleyOrder)
    (hcen_gcd : ∃ c, d.centerOrder = Nat.gcd 3 c) (h2 : q.exponent = 2 → False)
    (h3 : q.exponent = 3 → False) {w : ℕ} (hw : 2 * q.exponent < w)
    (hw6 : 2 ≤ q.exponent → q.exponent ≠ 2 → q.exponent ≠ 6 → w ≠ 6)
    (hdw : ∀ r, Nat.IsZsigmondyPrime 2 w r → r ∣ d.chevalleyOrder) : False := by
  by_cases he2' : q.exponent = 2; · exact h2 he2'
  by_cases he3' : q.exponent = 3; · exact h3 he3'
  by_cases he6 : q.exponent = 6
  · have hqc : q.card = 64 := by rw [card_def, hp2, he6]; decide
    have hdf (r : ℕ) (h : r.Prime ∧ r ∣ 64 ^ 2 - 1 ∧ ¬ r ∣ 3 := by decide) := dvd_expectedOrder
      d h.1 (h.2.1.trans (hqc ▸ hd2)) fun hm ↦ h.2.2 (hm.trans hcen3)
    exact d_ne_three_of_lt d hcard (Nat.dvd_of_mul_dvd_mul_left d.centerOrder_pos <|
      d.centerOrder_mul_expectedOrder.symm ▸ (mul_dvd_mul hcen3 (by decide : 3 ∣ 3)).trans
        ((by decide : 9 ∣ 64 ^ 2 - 1).trans (hqc ▸ hd2))) (hdf 5) (hdf 7)
  · obtain ⟨c, hc⟩ := hcen_gcd
    have hof {m r} (hm : 3 ≤ m) (z : Nat.IsZsigmondyPrime 2 m r) (hd : r ∣ d.chevalleyOrder) :=
      dvd_expectedOrder d z.prime hd (hc ▸ zsigmondy_not_dvd_gcd_three z hm)
    exact lie_two_pow_three_zsig d hcard (u := q.exponent) (v := 2 * q.exponent) (w := w) he2
      (by omega) hw he6 (by omega) (hw6 he2 he2' he6)
      (fun _ z ↦ hof (by omega) z ((zsig_two_dvd_card_pow_sub_one hp2 z
        (m := 2) (dvd_mul_left _ 2)).trans hd2))
      (fun _ z ↦ hof (by omega) z ((zsig_two_dvd_card_pow_sub_one hp2 z
        (m := 2) (dvd_refl _)).trans hd2))
      (fun _ z ↦ hof (by omega) z (hdw _ z))
private lemma A_two_ne_three (q : PrimePower) (hv : (LieTypeIndex.A 2 q).Valid)
    (hcard : (ValidLieTypeIndex.expectedOrder ⟨.A 2 q, hv⟩).primeFactors.card = 3) :
    q = ⟨3, 1, Nat.prime_three, Nat.one_pos⟩ := by
  let d : ValidLieTypeIndex := ⟨.A 2 q, hv⟩
  by_cases hq3 : q.card = 3; · exact primePower_eq_of_card_eq_prime Nat.prime_three hq3
  exfalso; have hndup := ((valid_iff _).mp hv).2; rw [isDuplicateRepresentative_iff] at hndup
  have hq4 : 4 ≤ q.card := by
    have : q.card ≠ 2 := fun h ↦ hndup (Or.inr (Or.inl ⟨rfl, h⟩))
    have := q.isPrimePow_card.two_le; omega
  have hdA {i} (hi2 : 2 ≤ i) (hi3 : i ≤ 3) : q.card ^ i - 1 ∣ d.chevalleyOrder :=
    chevalleyOrder_mk _ hv ▸ chevalleyOrder_A 2 q ▸ dvd_mul_prod_Icc _ hi2 hi3
  have hcen3 : d.centerOrder ∣ 3 := centerOrder_mk _ hv ▸ centerOrder_A 2 q ▸ Nat.gcd_dvd_left _ _
  by_cases hp2 : q.p = 2
  · refine A2_twistedA2_two_pow_ne_three d hcard q hp2 (two_le_exp_of_ne_card hp2 (by omega))
      hcen3 (hdA (by decide) (by decide)) ⟨q.card - 1, by rw [centerOrder_mk, centerOrder_A]⟩
      (fun he ↦ d_ne_three_of_eq d hcard 20160 (by simp only [d, expectedOrder_mk,
        chevalleyOrder_A, centerOrder_A, card_def, hp2, he]; decide) 3 5 7)
      (fun he ↦ d_ne_three_of_eq d hcard 16482816 (by simp only [d, expectedOrder_mk,
        chevalleyOrder_A, centerOrder_A, card_def, hp2, he]; decide) 3 7 73)
      (w := 3 * q.exponent) (by have := q.exponent_pos; omega) (fun _ _ _ ↦ by omega)
      (fun _ z ↦ (zsig_two_dvd_card_pow_sub_one hp2 z (m := 3) (dvd_refl _)).trans
        (hdA (by decide) (by decide)))
  · obtain ⟨r₃, hz₃⟩ := exists_isZsigmondyPrime_of_three_le (a := q.card) (n := 3) (by omega)
      (by decide)
    refine A2_twistedA2_odd_ne_three d hcard q hq3 hp2 (prime_dvd_expectedOrder d q
      (characteristic_A 2 q) (k := 3) (by decide) (by rw [chevalleyOrder_mk]; simp))
      hcen3 (hdA (by decide) (by decide)) (fun _ h3c ↦ ?_) hz₃.prime
      (by have := hz₃.lt_prime; omega) (hz₃.ne_two_of_two_le (by decide))
      (zsigmondy_ne_prime hz₃) (dvd_expectedOrder d hz₃.prime (hz₃.dvd.trans (hdA (by decide)
        (by decide))) (zsigmondy_not_dvd_gcd_sub_one hz₃ (by decide)))
      (fun _ hz₂ ↦ hz₂.ne_of_ne hz₃ (by decide))
    have h3_1 : 3 ∣ q.card - 1 := by
      rw [centerOrder_mk, centerOrder_A] at h3c; exact h3c.trans (Nat.gcd_dvd_right _ _)
    rw [chevalleyOrder_mk, chevalleyOrder_A, show Finset.Icc 2 3 = {2, 3} by decide,
      Finset.prod_pair (by decide), sq_sub_one_eq]
    exact dvd_mul_of_dvd_right ((by decide : 27 = 3 * 9) ▸ mul_dvd_mul
      (h3_1.trans (dvd_mul_right _ _)) (nine_dvd_cube_sub_one h3_1 q.isPrimePow_card.pos)) _
private lemma twistedA_two_ne_three (q : PrimePower) (hv : (LieTypeIndex.twistedA 2 q).Valid)
    (hcard : (ValidLieTypeIndex.expectedOrder ⟨.twistedA 2 q, hv⟩).primeFactors.card = 3) :
    q = ⟨3, 1, Nat.prime_three, Nat.one_pos⟩ := by
  let d : ValidLieTypeIndex := ⟨.twistedA 2 q, hv⟩
  by_cases hqc3 : q.card = 3; · exact primePower_eq_of_card_eq_prime Nat.prime_three hqc3
  exfalso; have hq3 : 3 ≤ q.card := ((inStandardRange_iff _).mp ((valid_iff _).mp hv).1).2 rfl
  have hdE : q.card ^ 2 - 1 ∣ d.chevalleyOrder := chevalleyOrder_mk _ hv ▸ by
    simpa using dvd_chevalleyOrder_twistedA (r := 2) (i := 2) q (by decide) (by decide)
  have hdO : q.card ^ 3 + 1 ∣ d.chevalleyOrder := chevalleyOrder_mk _ hv ▸ by
    simpa [show ¬ Even 3 by decide] using
      dvd_chevalleyOrder_twistedA (r := 2) (i := 3) q (by decide) (by decide)
  have hcen3 : d.centerOrder ∣ 3 :=
    centerOrder_mk _ hv ▸ centerOrder_twistedA 2 q ▸ Nat.gcd_dvd_left _ _; by_cases hp2 : q.p = 2
  · refine A2_twistedA2_two_pow_ne_three d hcard q hp2 (two_le_exp_of_ne_card hp2 (by omega))
      hcen3 hdE ⟨q.card + 1, by rw [centerOrder_mk, centerOrder_twistedA]⟩
      (fun he ↦ d_ne_three_of_eq d hcard 62400 (by simp only [d, expectedOrder_mk,
        chevalleyOrder_twistedA, centerOrder_twistedA, card_def, hp2, he]; decide) 3 5 13)
      (fun he ↦ d_ne_three_of_eq d hcard 5515776 (by simp only [d, expectedOrder_mk,
        chevalleyOrder_twistedA, centerOrder_twistedA, card_def, hp2, he]; decide) 3 7 19)
      (w := 2 * (3 * q.exponent)) (by have := q.exponent_pos; omega) (fun _ _ _ ↦ by omega)
      (fun _ z ↦ (zsig_two_dvd_card_pow_add_one hp2 (by decide : 0 < 3) z).trans hdO)
  · obtain ⟨r₆, hz₆⟩ := exists_isZsigmondyPrime_of_three_le (a := q.card) (n := 6) (by omega)
      (by decide)
    refine A2_twistedA2_odd_ne_three d hcard q hqc3 hp2 (prime_dvd_expectedOrder d q
      (characteristic_twistedA 2 q) (k := 3) (by decide) (by rw [chevalleyOrder_mk]; simp))
      hcen3 hdE (fun _ h3c ↦ ?_) hz₆.prime (by have := hz₆.lt_prime; omega)
      (hz₆.ne_two_of_two_le (by decide)) (zsigmondy_ne_prime hz₆)
      (dvd_expectedOrder d hz₆.prime ((hz₆.dvd_pow_add_one_of_two_mul (by decide : 0 < 3)).trans
        hdO) (zsigmondy_not_dvd_gcd_add_one hz₆ (by decide)))
      (fun _ hz₂ ↦ hz₂.ne_of_ne hz₆ (by decide))
    have h3_1 : 3 ∣ q.card + 1 := by
      rw [centerOrder_mk, centerOrder_twistedA] at h3c; exact h3c.trans (Nat.gcd_dvd_right _ _)
    rw [chevalleyOrder_mk, chevalleyOrder_twistedA, show Finset.Icc 2 3 = {2, 3} by decide,
      Finset.prod_pair (by decide)]
    simp only [show Even 2 by decide, show ¬ Even 3 by decide, ↓reduceIte, sq_sub_one_eq]
    exact dvd_mul_of_dvd_right ((by decide : 27 = 3 * 9) ▸ mul_dvd_mul
      (h3_1.trans (dvd_mul_left _ _)) (nine_dvd_cube_add_one h3_1)) _
private lemma twistedA_ge_three_ne_three (r : ℕ) (q : PrimePower)
    (hv : (LieTypeIndex.twistedA r q).Valid) (hr3 : 3 ≤ r)
    (hcard : (ValidLieTypeIndex.expectedOrder ⟨.twistedA r q, hv⟩).primeFactors.card = 3) :
    r = 3 ∧ q = ⟨2, 1, Nat.prime_two, Nat.one_pos⟩ := by
  let d : ValidLieTypeIndex := ⟨.twistedA r q, hv⟩
  have hdE {i} (he : Even i) (hi2 : 2 ≤ i) (hir : i ≤ r + 1) :
      q.card ^ i - 1 ∣ d.chevalleyOrder :=
    chevalleyOrder_mk _ hv ▸ by simpa [he] using dvd_chevalleyOrder_twistedA q hi2 hir
  have hdO {i} (ho : ¬ Even i) (hi2 : 2 ≤ i) (hir : i ≤ r + 1) :
      q.card ^ i + 1 ∣ d.chevalleyOrder :=
    chevalleyOrder_mk _ hv ▸ by simpa [ho] using dvd_chevalleyOrder_twistedA q hi2 hir
  have h23 : (q.card ^ 2 - 1) * (q.card ^ 3 + 1) ∣ d.chevalleyOrder := by
    have hp := Finset.prod_dvd_prod_of_subset ({2, 3} : Finset ℕ) (Finset.Icc 2 (r + 1))
      (fun j ↦ if Even j then q.card ^ j - 1 else q.card ^ j + 1)
      (fun x hx ↦ by simp at hx ⊢; omega); rw [Finset.prod_pair (by decide)] at hp
    simp only [show Even 2 by decide, show ¬ Even 3 by decide, ↓reduceIte] at hp
    rw [chevalleyOrder_mk, chevalleyOrder_twistedA]; exact dvd_mul_of_dvd_right hp _
  by_cases hq2 : q.card = 2
  · rcases eq_or_lt_of_le hr3 with rfl | hr4
    · exact ⟨rfl, primePower_eq_of_card_eq_prime Nat.prime_two hq2⟩
    · exfalso; have hc3 : d.centerOrder ∣ 3 :=
        centerOrder_mk _ hv ▸ centerOrder_twistedA r q ▸ hq2 ▸ Nat.gcd_dvd_right _ _
      have hof {p} (hp : p.Prime) (hp3 : ¬ p ∣ 3) (hdc : p ∣ d.chevalleyOrder) :=
        dvd_expectedOrder d hp hdc fun h ↦ hp3 (h.trans hc3)
      have hd3 : 3 ∣ d.expectedOrder := Nat.dvd_of_mul_dvd_mul_left d.centerOrder_pos <|
        d.centerOrder_mul_expectedOrder.symm ▸ (mul_dvd_mul hc3 (dvd_refl 3)).trans
          ((by rw [hq2]; decide : 3 * 3 ∣ (q.card ^ 2 - 1) * (q.card ^ 3 + 1)).trans h23)
      exact d_ne_three_of_lt d hcard hd3 (hof Nat.prime_five (by decide) ((by rw [hq2]; decide :
        5 ∣ q.card ^ 4 - 1).trans (hdE (by decide) (by decide) (by omega)))) (hof (by decide :
        Nat.Prime 11) (by decide) ((by rw [hq2]; decide : 11 ∣ q.card ^ 5 + 1).trans (hdO
        (by decide) (by decide) (by omega))))
  · exfalso; have hq3 : 3 ≤ q.card := by have := q.isPrimePow_card.two_le; omega
    have ⟨p, hp, hp2', hpd, hp3_or⟩ : ∃ p, p.Prime ∧ p ≠ 2 ∧ p ∣ d.expectedOrder ∧
        (p = 3 ∨ p = q.p) := by
      by_cases hp2 : q.p = 2
      · refine ⟨3, Nat.prime_three, by decide, ?_, Or.inl rfl⟩; by_cases h3c : 3 ∣ d.centerOrder
        · have hc_dvd : d.centerOrder ∣ q.card ^ 2 - 1 := by
            rw [centerOrder_mk, centerOrder_twistedA, sq_sub_one_eq]
            exact (Nat.gcd_dvd_right _ _).trans (dvd_mul_left _ _)
          have h3_add : 3 ∣ q.card ^ 3 + 1 := (by decide : 3 ∣ 9).trans <| nine_dvd_cube_add_one
            (h3c.trans (centerOrder_mk _ hv ▸ centerOrder_twistedA r q ▸ Nat.gcd_dvd_right _ _))
          exact Nat.dvd_of_mul_dvd_mul_left d.centerOrder_pos <|
            d.centerOrder_mul_expectedOrder.symm ▸ (mul_dvd_mul hc_dvd h3_add).trans h23
        · have hnot3q : ¬ 3 ∣ q.card := fun h3 ↦ (by decide : ¬ 3 ∣ 2) <|
            Nat.prime_three.dvd_of_dvd_pow (by rwa [← hp2, ← card_def])
          exact dvd_expectedOrder d Nat.prime_three ((three_dvd_sq_sub_one hnot3q).trans
            (hdE (by decide) (by decide) (by omega))) h3c
      · exact ⟨q.p, q.prime_p, hp2, prime_dvd_expectedOrder d q (characteristic_twistedA r q)
          (k := r * (r + 1) / 2) (Nat.div_pos (by nlinarith) (by decide))
          (by rw [chevalleyOrder_mk]; simp), Or.inr rfl⟩
    have hdiff {m r'} (z : Nat.IsZsigmondyPrime q.card m r') (_ : 3 ≤ m) : r' ≠ p :=
      hp3_or.elim (fun h ↦ by have := z.lt_prime; subst h; omega)
        (fun h ↦ h ▸ zsigmondy_ne_prime z)
    exact lie_prime_two_zsig d hcard p hp hp2' hpd q.card hq3 (u := 4) (v := 6) (by decide)
      (by decide) (fun _ z ↦ hdiff z (by decide)) (fun _ z ↦ hdiff z (by decide))
      (fun _ z ↦ dvd_expectedOrder d z.prime (z.dvd.trans (hdE (by decide) (by decide)
        (by omega))) (zsigmondy_not_dvd_gcd_add_one z (by decide)))
      (fun _ z ↦ dvd_expectedOrder d z.prime ((z.dvd_pow_add_one_of_two_mul
        (by decide : 0 < 3)).trans (hdO (by decide) (by decide) (by omega)))
        (zsigmondy_not_dvd_gcd_add_one z (by decide)))
private lemma exists_odd_prime_dvd_sq_sub_one {q : PrimePower} (hp2 : q.p ≠ 2)
    (hq4 : 4 ≤ q.card) : ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ q.p ∧ r ∣ q.card ^ 2 - 1 := by
  obtain ⟨k, hk⟩ : Odd q.card := card_def q ▸ (q.prime_p.odd_of_ne_two hp2).pow
  have hsq : q.card ^ 2 - 1 = 4 * (k * (k + 1)) := by
    zify [Nat.one_le_pow 2 q.card q.isPrimePow_card.pos]; rw [hk]; push_cast; ring
  have ⟨m, ⟨t, _⟩, hm3, hm_dvd⟩ : ∃ m : ℕ, Odd m ∧ 3 ≤ m ∧ m ∣ q.card ^ 2 - 1 := by
    rcases Nat.even_or_odd k with ⟨t, _⟩ | ⟨t, rfl⟩
    · exact ⟨k + 1, ⟨t, by omega⟩, by omega, hsq ▸ (dvd_mul_left _ _).trans (dvd_mul_left _ 4)⟩
    · exact ⟨2 * t + 1, ⟨t, rfl⟩, by omega, hsq ▸ (dvd_mul_right _ _).trans (dvd_mul_left _ 4)⟩
  obtain ⟨hr, hr2, hdr'⟩ := minFac_odd_prime hm3 (fun _ ↦ by omega)
  refine ⟨m.minFac, hr, hr2, fun h ↦ q.prime_p.not_dvd_one ?_, hdr'.trans hm_dvd⟩
  have := Nat.dvd_sub ((p_dvd_card q).trans (dvd_pow_self _ (by decide : 2 ≠ 0)))
    (h ▸ hdr'.trans hm_dvd)
  rwa [Nat.sub_sub_self (Nat.one_le_pow 2 q.card q.isPrimePow_card.pos)] at this
private lemma B_C_ne_three (d : ValidLieTypeIndex) (hcard : d.expectedOrder.primeFactors.card = 3)
    (r : ℕ) (q : PrimePower) (hq_char : d.val.characteristic = q.p) (hr2 : 2 ≤ r)
    (hne22 : ¬ (r = 2 ∧ q.card = 2)) (hne23 : ¬ (r = 2 ∧ q.card = 3))
    (hcen : d.centerOrder = Nat.gcd 2 (q.card - 1)) (hqp : q.card ^ (r ^ 2) ∣ d.chevalleyOrder)
    (hd2 : q.card ^ 2 - 1 ∣ d.chevalleyOrder) (hd4 : q.card ^ 4 - 1 ∣ d.chevalleyOrder)
    (hd6 : 3 ≤ r → q.card ^ 6 - 1 ∣ d.chevalleyOrder) : False := by
  have hpdvd := prime_dvd_expectedOrder d q hq_char (k := r ^ 2) (by nlinarith) hqp
  have hnc {r} (hr : r.Prime) (hr2 : r ≠ 2) : ¬ r ∣ d.centerOrder := fun h ↦ hr2 <|
    (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (h.trans (hcen ▸ Nat.gcd_dvd_left _ _))
  have hofc (c m p : ℕ) (hqc : q.card = c) (hp : p.Prime ∧ p ≠ 2 ∧ p ∣ c ^ m - 1)
      (hdc : q.card ^ m - 1 ∣ d.chevalleyOrder) :=
    dvd_expectedOrder d hp.1 ((hqc ▸ hp.2.2).trans hdc) (hnc hp.1 hp.2.1)
  by_cases hq2 : q.card = 2
  · exact d_ne_three_of_lt d hcard (hofc 2 2 3 hq2 (by decide) hd2)
      (hofc 2 4 5 hq2 (by decide) hd4)
      (hofc 2 6 7 hq2 (by decide) (hd6 (by_contra fun _ ↦ hne22 ⟨by omega, hq2⟩)))
  · by_cases hq3 : q.card = 3
    · have hp3 : q.p = 3 :=
        (Nat.prime_dvd_prime_iff_eq q.prime_p Nat.prime_three).mp (hq3 ▸ p_dvd_card q)
      exact d_ne_three_of_lt d hcard (hp3 ▸ hpdvd) (hofc 3 4 5 hq3 (by decide) hd4)
        (hofc 3 6 7 hq3 (by decide) (hd6 (by_contra fun _ ↦ hne23 ⟨by omega, hq3⟩)))
    · have hq4 : 4 ≤ q.card := by have := q.isPrimePow_card.two_le; omega
      by_cases hp2 : q.p = 2
      · have he2 := two_le_exp_of_ne_card hp2 (by omega)
        have hcen1 : d.centerOrder = 1 := hcen ▸ (Nat.prime_two.coprime_iff_not_dvd.mpr fun _ ↦ by
          have := hp2 ▸ p_dvd_card q; have := q.isPrimePow_card.pos; omega).gcd_eq_one
        have hof {p} (hp : p.Prime) (hdc : p ∣ d.chevalleyOrder) :=
          dvd_expectedOrder d hp hdc (hcen1 ▸ hp.not_dvd_one)
        by_cases he36 : q.exponent = 3 ∨ q.exponent = 6
        · have h357 : 3 ∣ q.card ^ 2 - 1 ∧ 5 ∣ q.card ^ 4 - 1 ∧ 7 ∣ q.card ^ 2 - 1 := by
            rcases he36 with he | he <;> rw [card_def, hp2, he] <;> decide
          exact d_ne_three_of_lt d hcard (hof Nat.prime_three (h357.1.trans hd2))
            (hof Nat.prime_five (h357.2.1.trans hd4)) (hof Nat.prime_seven (h357.2.2.trans hd2))
        · let hzm {n m} (hm : n ∣ m * q.exponent) (hd : q.card ^ m - 1 ∣ d.chevalleyOrder) :=
            fun r (z : Nat.IsZsigmondyPrime 2 n r) ↦
              hof z.prime ((zsig_two_dvd_card_pow_sub_one hp2 z hm).trans hd)
          exact lie_two_pow_three_zsig d hcard (u := q.exponent) (v := 2 * q.exponent)
            (w := 4 * q.exponent) he2 (by omega) (by omega) (by omega) (by omega) (by omega)
            (hzm (m := 2) (dvd_mul_left _ 2) hd2) (hzm (m := 2) (dvd_refl _) hd2)
            (hzm (m := 4) (dvd_refl _) hd4)
      · obtain ⟨r₂, hr₂, hr₂2, hr₂p, hdr₂⟩ := exists_odd_prime_dvd_sq_sub_one hp2 hq4
        obtain ⟨r₄, hz₄⟩ :=
          exists_isZsigmondyPrime_of_three_le (n := 4) (by omega : 3 ≤ q.card) (by decide)
        exact d_ne_three_of_three_odd d hcard q.prime_p hp2 hpdvd hr₂ hr₂2
          (dvd_expectedOrder d hr₂ (hdr₂.trans hd2) (hnc hr₂ hr₂2)) hz₄.prime
          (hz₄.ne_two_of_two_le (by decide)) (dvd_expectedOrder d hz₄.prime (hz₄.dvd.trans hd4)
            (hnc hz₄.prime (hz₄.ne_two_of_two_le (by decide)))) hr₂p.symm
          (zsigmondy_ne_prime hz₄).symm
          (fun h ↦ hz₄.not_dvd_of_lt (by decide : 0 < 2) (by decide) (h ▸ hdr₂))
private lemma suzuki_ne_three (m : ℕ) (hv : (LieTypeIndex.suzuki m).Valid)
    (hcard : (ValidLieTypeIndex.expectedOrder ⟨.suzuki m, hv⟩).primeFactors.card = 3) :
    False := by
  let d : ValidLieTypeIndex := ⟨.suzuki m, hv⟩; let q := 2 ^ (2 * m + 1)
  have hm1 : 1 ≤ m := (inStandardRange_iff _).mp ((valid_iff _).mp hv).1
  have hN : d.expectedOrder = q ^ 2 * (q ^ 2 + 1) * (q - 1) := by rw [expectedOrder_mk]; simp [q]
  have : 2 * 2 ^ (m + 1) ≤ q :=
    (pow_succ' 2 (m + 1)).symm ▸ Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have : 4 ≤ 2 ^ (m + 1) := (by decide : 4 ≤ 2 ^ 2).trans
    (Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 2 ≤ m + 1))
  let A := q - 2 ^ (m + 1) + 1; let B := q + 2 ^ (m + 1) + 1; have hAB : A * B = q ^ 2 + 1 := by
    have h2q : ((2 : ℤ) ^ (m + 1)) ^ 2 = 2 * (q : ℤ) := by exact_mod_cast (by
      dsimp [q]; rw [← pow_mul, ← pow_succ']; congr 1; omega : (2 ^ (m + 1)) ^ 2 = 2 * q)
    exact_mod_cast (by dsimp [A, B]; zify [show 2 ^ (m + 1) ≤ q by omega]
                       linear_combination -h2q : (A : ℤ) * (B : ℤ) = q ^ 2 + 1)
  have : 2 ∣ q := dvd_pow_self 2 (by omega); have : 2 ∣ 2 ^ (m + 1) := dvd_pow_self 2 (by omega)
  obtain ⟨hp₁, hp₁2, hd₁⟩ := minFac_odd_prime (n := q - 1) (by omega) (fun _ ↦ by omega)
  obtain ⟨hp₂, hp₂2, hd₂⟩ := minFac_odd_prime (n := A) (by omega) (fun _ ↦ by omega)
  obtain ⟨hp₃, hp₃2, hd₃⟩ := minFac_odd_prime (n := B) (by omega) (fun _ ↦ by omega)
  have hp₂₃ : A.minFac ≠ B.minFac := fun h ↦ hp₂2 <| by
    have hsub := Nat.dvd_sub (h ▸ hd₃) hd₂
    rw [show B - A = 2 * 2 ^ (m + 1) by omega, ← pow_succ'] at hsub
    exact (Nat.prime_dvd_prime_iff_eq hp₂ Nat.prime_two).mp (hp₂.dvd_of_dvd_pow hsub)
  have : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q (by omega)
  have hcop {r} (hdr : r ∣ q ^ 2 + 1) := (ne_of_odd_prime_dvd_diff_two hp₁ hp₁2
    (hd₁.trans (sq_sub_one_eq q ▸ dvd_mul_right _ _)) hdr (by omega)).symm
  have hdp₂ := hAB ▸ hd₂.trans (dvd_mul_right _ _)
  have hdp₃ := hAB ▸ hd₃.trans (dvd_mul_left _ _)
  exact d_ne_three_of_three_odd d hcard hp₁ hp₁2 (hN ▸ dvd_mul_of_dvd_right hd₁ _) hp₂ hp₂2
    (hN ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdp₂ _) _) hp₃ hp₃2
    (hN ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdp₃ _) _)
    (hcop hdp₂).symm (hcop hdp₃).symm hp₂₃

private lemma lie_primeFactors_ne_three (d : ValidLieTypeIndex)
    (hcard : d.expectedOrder.primeFactors.card = 3) :
    d = ⟨.A 1 ⟨7, 1, Nat.prime_seven, Nat.one_pos⟩, by simp⟩ ∨
      d = ⟨.A 1 ⟨2, 3, Nat.prime_two, by decide⟩, by simp⟩ ∨
      d = ⟨.A 1 ⟨17, 1, by decide, Nat.one_pos⟩, by simp⟩ ∨
      d = ⟨.A 2 ⟨3, 1, Nat.prime_three, Nat.one_pos⟩, by simp⟩ ∨
      d = ⟨.twistedA 2 ⟨3, 1, Nat.prime_three, Nat.one_pos⟩, by simp⟩ ∨
      d = ⟨.twistedA 3 ⟨2, 1, Nat.prime_two, Nat.one_pos⟩, by simp⟩ := by
  obtain ⟨d0, hv⟩ := d; obtain ⟨hrange, hndup⟩ := (valid_iff _).mp hv
  simp only [inStandardRange_iff] at hrange; simp only [isDuplicateRepresentative_iff] at hndup
  cases d0 with
  | A r q =>
    have mkA {r' q'} hv' (hr : r = r') (hq : q = q') :
        (⟨.A r q, hv⟩ : ValidLieTypeIndex) = ⟨.A r' q', hv'⟩ := by subst hr hq; rfl
    rcases eq_or_lt_of_le hrange.1 with rfl | hr2
    · by_cases hp2 : q.p = 2
      · have hq4 := hrange.2 rfl
        have hqne4 : q.card ≠ 4 := fun h ↦ hndup (Or.inl ⟨rfl, Or.inl h⟩)
        rw [card_def, hp2] at hq4 hqne4; have := q.exponent_pos
        rcases lt_trichotomy q.exponent 3 with h | h | h
        · rcases (by omega : q.exponent = 1 ∨ q.exponent = 2) with h1 | h1 <;>
            [exact absurd (h1 ▸ hq4) (by decide); exact absurd (h1 ▸ hqne4) (by decide)]
        · exact Or.inr (Or.inl (mkA _ rfl (PrimePower.ext hp2 h)))
        · exact False.elim (A_one_even_ge_four_four_primes q hv hcard hp2 h)
      · rcases A_one_odd_cases q hv hp2 hcard with ⟨h7, h1⟩ | ⟨h17, h1⟩
        · exact Or.inl (mkA _ rfl (PrimePower.ext h7 h1))
        · exact Or.inr (Or.inr (Or.inl (mkA _ rfl (PrimePower.ext h17 h1))))
    · rcases eq_or_lt_of_le (show 2 ≤ r by omega) with rfl | hr3
      · exact Or.inr (Or.inr (Or.inr (Or.inl (mkA _ rfl (A_two_ne_three q hv hcard)))))
      · let d' : ValidLieTypeIndex := ⟨.A r q, hv⟩; exfalso
        have hdA (i : ℕ) (hi : 2 ≤ i ∧ i ≤ 4 := by decide) : q.card ^ i - 1 ∣ d'.chevalleyOrder :=
          chevalleyOrder_mk _ hv ▸ chevalleyOrder_A r q ▸ dvd_mul_prod_Icc _ hi.1 (by omega)
        by_cases hq2 : q.card = 2
        · have : 4 ≤ r := by_contra fun _ ↦ hndup (Or.inr (Or.inr ⟨by omega, hq2⟩))
          have hf (i p : ℕ) (hi : 2 ≤ i ∧ i ≤ 4 := by decide) (hp : p ∣ 2 ^ i - 1 := by
              decide) : p ∣ d'.expectedOrder := by
            rw [ValidLieTypeIndex.expectedOrder_def, centerOrder_mk, centerOrder_A, hq2]
            simpa using (hq2 ▸ hp).trans (hdA i hi)
          exact d_ne_three_of_lt d' hcard (hf 2 3) (hf 4 5) (hf 3 7)
        · have hzA {i r'} (hi : 2 ≤ i ∧ i ≤ 4) (hz : Nat.IsZsigmondyPrime q.card i r') :=
            dvd_expectedOrder d' hz.prime (hz.dvd.trans (hdA i hi))
              (zsigmondy_not_dvd_gcd_sub_one hz (by omega))
          exact lie_four_primes_of_zsig d' hcard q (by have := q.isPrimePow_card.two_le; omega)
            3 4 (by decide) (by decide)
            (fun _ ↦ prime_dvd_expectedOrder d' q (characteristic_A r q) (k := r * (r + 1) / 2)
              (Nat.div_pos (by nlinarith) (by decide)) (by rw [chevalleyOrder_mk]; simp))
            (fun _ _ ↦ hzA (by decide)) (fun _ ↦ hzA (by decide)) (fun _ ↦ hzA (by decide))
  | twistedA r q =>
    have mkT {r' q'} hv' (hr : r = r') (hq : q = q') :
        (⟨.twistedA r q, hv⟩ : ValidLieTypeIndex) = ⟨.twistedA r' q', hv'⟩ := by subst hr hq; rfl
    rcases eq_or_lt_of_le hrange.1 with rfl | hr3
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
        (mkT _ rfl (twistedA_two_ne_three q hv hcard))
    · rcases twistedA_ge_three_ne_three r q hv hr3 hcard with ⟨rfl, hqeq⟩
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr (mkT _ rfl hqeq)
  | B r q | C r q =>
    let d' : ValidLieTypeIndex := ⟨_, hv⟩; exfalso
    have hdBC (i : ℕ) (h1 : 1 ≤ i) (hir : i ≤ r) : q.card ^ (2 * i) - 1 ∣ d'.chevalleyOrder := by
      simp only [d', chevalleyOrder_mk, chevalleyOrder_B, chevalleyOrder_C]
      exact dvd_mul_prod_Icc _ h1 hir
    exact B_C_ne_three d' hcard r q (by simp [d']) (by omega)
      (by first | exact hrange.2 | (rintro ⟨rfl, _⟩; exact absurd hrange.1 (by decide)))
      (by first | exact hndup | (rintro ⟨rfl, _⟩; exact absurd hrange.1 (by decide)))
      (by simp [d', centerOrder_mk, centerOrder_def]) (by simp [d', chevalleyOrder_mk])
      (hdBC 1 (by decide) (by omega)) (hdBC 2 (by decide) (by omega))
      (fun h ↦ hdBC 3 (by decide) h)
  | D r q | twistedD r q =>
    let d' : ValidLieTypeIndex := ⟨_, hv⟩; exfalso
    have hcen : d'.centerOrder ∣ 4 := by
      simp only [d', centerOrder_mk, centerOrder_def]; exact Nat.gcd_dvd_left _ _
    have hdm (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 3 := by decide) :
        q.card ^ (2 * i) - 1 ∣ d'.chevalleyOrder := by
      simp only [d', chevalleyOrder_mk, chevalleyOrder_D, chevalleyOrder_twistedD]
      exact dvd_mul_prod_Icc _ hi.1 (by omega)
    by_cases hq2 : q.card = 2
    · have hf (m p : ℕ) (hp : p.Prime ∧ p ≠ 2 ∧ p ∣ 2 ^ m - 1 := by decide)
          (hdc : q.card ^ m - 1 ∣ d'.chevalleyOrder) := dvd_expectedOrder d' hp.1
        ((hq2 ▸ hp.2.2).trans hdc) fun h ↦ hp.2.1 <| (Nat.prime_dvd_prime_iff_eq hp.1
          Nat.prime_two).mp <| hp.1.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h.trans hcen)
      exact d_ne_three_of_lt d' hcard (hf 2 3 (hdc := hdm 1)) (hf 4 5 (hdc := hdm 2))
        (hf 6 7 (hdc := hdm 3))
    · have hz {m r} (hm : 2 ≤ m) (hz : Nat.IsZsigmondyPrime q.card m r)
          (hdc : q.card ^ m - 1 ∣ d'.chevalleyOrder) := dvd_expectedOrder d' hz.prime
        (hz.dvd.trans hdc) fun h ↦ zsigmondy_not_dvd_four hz hm (h.trans hcen)
      exact lie_four_primes_of_zsig d' hcard q (by have := q.isPrimePow_card.two_le; omega) 4 6
        (by decide) (by decide) (fun _ ↦ prime_dvd_expectedOrder d' q (by simp [d'])
          (k := r * (r - 1)) (Nat.mul_pos (by omega) (by omega)) (by
            simp only [d', chevalleyOrder_mk, chevalleyOrder_D, chevalleyOrder_twistedD]
            exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _))
        (fun _ _ z ↦ hz (by decide) z (hdm 1)) (fun _ z ↦ hz (by decide) z (hdm 2))
        (fun _ z ↦ hz (by decide) z (hdm 3))
  | E6 q | twistedE6 q | E7 q | E8 q | F4 q =>
    let d' : ValidLieTypeIndex := ⟨_, hv⟩; exfalso
    have hcen : d'.centerOrder ∣ 2 ∨ d'.centerOrder ∣ 3 := by
      simp only [d', centerOrder_mk, centerOrder_def]
      first | exact Or.inl (by decide) | exact Or.inl (Nat.gcd_dvd_left _ _) |
        exact Or.inr (Nat.gcd_dvd_left _ _)
    have h8_12 : q.card ^ 8 - 1 ∣ d'.chevalleyOrder ∧ q.card ^ 12 - 1 ∣ d'.chevalleyOrder := by
      simp only [d', chevalleyOrder_mk, chevalleyOrder_E6, chevalleyOrder_twistedE6,
        chevalleyOrder_E7, chevalleyOrder_E8, chevalleyOrder_F4, mul_assoc]
      constructor <;> repeat' (first | exact dvd_refl _ | exact dvd_mul_right _ _ |
        apply dvd_mul_of_dvd_right)
    have hf (r : ℕ) (hr : r.Prime) (hr5 : 5 ≤ r) (hdc : r ∣ d'.chevalleyOrder) :=
      dvd_expectedOrder d' hr hdc fun h ↦ by
        rcases hcen with hc | hc <;> have := Nat.le_of_dvd (by decide) (h.trans hc) <;> omega
    by_cases hq2 : q.card = 2
    · have hd (p m : ℕ) (hp : p.Prime := by decide) (h5 : 5 ≤ p := by decide)
          (hm : p ∣ 2 ^ m - 1 := by decide) (hdc : q.card ^ m - 1 ∣ d'.chevalleyOrder) :=
        hf p hp h5 ((hq2 ▸ hm).trans hdc)
      exact d_ne_three_of_lt d' hcard (hd 5 8 (hdc := h8_12.1)) (hd 7 12 (hdc := h8_12.2))
        (hd 13 12 (hdc := h8_12.2))
    · have hzE {m r'} (hz : Nat.IsZsigmondyPrime q.card m r') (_ : 4 ≤ m)
          (hd : r' ∣ d'.chevalleyOrder) := hf r' hz.prime (by have := hz.lt_prime; omega) hd
      exact lie_three_zsig d' hcard q.card (by have := q.isPrimePow_card.two_le; omega)
        (u := 6) (v := 8) (w := 12) (by decide) (by decide) (by decide)
        (fun _ z ↦ hzE z (by decide)
          ((z.dvd.trans (pow_sub_one_dvd_pow_mul_sub_one q.card 6 2)).trans h8_12.2))
        (fun _ z ↦ hzE z (by decide) (z.dvd.trans h8_12.1))
        (fun _ z ↦ hzE z (by decide) (z.dvd.trans h8_12.2))
  | G2 q =>
    let d' : ValidLieTypeIndex := ⟨.G2 q, hv⟩
    have hN : d'.expectedOrder = q.card ^ 6 * (q.card ^ 2 - 1) * (q.card ^ 6 - 1) := by
      rw [expectedOrder_mk]; simp
    exact False.elim <| lie_four_primes_of_zsig d' hcard q hrange 3 6 (by decide) (by decide)
      (fun _ ↦ prime_dvd_expectedOrder d' q (by simp [d']) (k := 6) (by decide) (by
        rw [chevalleyOrder_mk, chevalleyOrder_G2]
        exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _))
      (fun _ _ z ↦ hN ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right z.dvd _) _)
      (fun _ z ↦ hN ▸ dvd_mul_of_dvd_right
        (z.dvd.trans (pow_sub_one_dvd_pow_mul_sub_one _ 3 2)) _)
      (fun _ z ↦ hN ▸ dvd_mul_of_dvd_right z.dvd _)
  | trialityD4 q =>
    let d' : ValidLieTypeIndex := ⟨.trialityD4 q, hv⟩; exfalso
    have hN : d'.expectedOrder = q.card ^ 12 * (q.card ^ 2 - 1) * (q.card ^ 6 - 1) *
        (q.card ^ 8 + q.card ^ 4 + 1) := by rw [expectedOrder_mk]; simp
    by_cases hq2 : q.card = 2
    · exact d_ne_three_of_eq d' hcard 211341312 (by rw [hN, hq2]; decide) 3 7 13
    · have hfac : q.card ^ 12 - 1 = (q.card ^ 4 - 1) * (q.card ^ 8 + q.card ^ 4 + 1) := by
        have h1 := q.isPrimePow_card.pos
        zify [Nat.one_le_pow 12 q.card h1, Nat.one_le_pow 4 q.card h1]; ring
      exact lie_three_zsig d' hcard q.card (by have := q.isPrimePow_card.two_le; omega)
        (u := 3) (v := 6) (w := 12) (by decide) (by decide) (by decide)
        (fun _ z ↦ hN ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
          (z.dvd.trans (pow_sub_one_dvd_pow_mul_sub_one q.card 3 2)) _) _)
        (fun _ z ↦ hN ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right z.dvd _) _)
        (fun _ z ↦ hN ▸ dvd_mul_of_dvd_right ((z.prime.dvd_mul.mp (hfac ▸ z.dvd)).resolve_left
          (z.not_dvd_of_lt (by decide) (by decide))) _)
  | suzuki m => exact False.elim (suzuki_ne_three m hv hcard)
  | reeG2 m =>
    let d' : ValidLieTypeIndex := ⟨.reeG2 m, hv⟩; let e := 2 * m + 1; exfalso
    have hN : d'.expectedOrder = (3 ^ e) ^ 3 * ((3 ^ e) ^ 3 + 1) * (3 ^ e - 1) := by
      rw [expectedOrder_mk]; simp [e]
    refine lie_prime_two_zsig d' hcard 3 Nat.prime_three (by decide) (hN ▸
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ((dvd_pow_self 3 (by omega)).trans (dvd_pow_self _
        (by decide))) _) _) 3 (le_refl 3) (u := e) (v := 2 * (3 * e)) (by omega) (by omega)
      (fun _ z ↦ by have := z.lt_prime; omega) (fun _ z ↦ by have := z.lt_prime; omega)
      (fun _ z ↦ hN ▸ dvd_mul_of_dvd_right z.dvd _) (fun _ z ↦ by
        rw [hN, ← pow_mul, mul_comm e 3]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (z.dvd_pow_add_one_of_two_mul (by omega))
          _) _)
  | reeF4 m =>
    let d' : ValidLieTypeIndex := ⟨.reeF4 m, hv⟩; let e := 2 * m + 1
    have hm1 : 1 ≤ m := hrange
    have hN : d'.expectedOrder = (2 ^ e) ^ 12 * ((2 ^ e) ^ 6 + 1) * ((2 ^ e) ^ 4 - 1) *
        ((2 ^ e) ^ 3 + 1) * (2 ^ e - 1) := by rw [expectedOrder_mk]; simp [e]
    have hpow (k) : (2 ^ e) ^ k = 2 ^ (k * e) := by rw [← pow_mul, mul_comm]
    exact False.elim <| lie_two_pow_three_zsig d' hcard (u := 4 * e) (v := 2 * (3 * e))
      (w := 2 * (6 * e)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun _ z ↦ hN ▸ hpow 4 ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right z.dvd _) _) _)
      (fun _ z ↦ hN ▸ hpow 3 ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (z.dvd_pow_add_one_of_two_mul (by omega)) _) _)
      (fun _ z ↦ hN ▸ hpow 6 ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (z.dvd_pow_add_one_of_two_mul (by omega)) _) _) _) _)
  | tits => exact False.elim <| d_ne_three_of_eq ⟨.tits, hv⟩ hcard 17971200 (by
      rw [expectedOrder_mk, chevalleyOrder_tits, centerOrder_tits]; decide) 3 5 13
open SporadicName in
private lemma sporadic_primeFactors_ne_three (s : SporadicName)
    (hcard : s.expectedOrder.primeFactors.card = 3) : False := by
  have hlt (p : ℕ) (hp : p.Prime := by decide) (hp5 : 5 < p := by decide)
      (h : 3 ∣ s.expectedOrder ∧ 5 ∣ s.expectedOrder ∧ p ∣ s.expectedOrder := by
        rw [SporadicName.expectedOrder_def]; decide) :=
    ne_three_of_lt_primes hcard Nat.prime_two (even_iff_two_dvd.mp s.even_expectedOrder)
      Nat.prime_three h.1 Nat.prime_five h.2.1 hp h.2.2 (by decide) (by decide) hp5
  cases s with | M11 | M12 => exact hlt 11 | J3 => exact hlt 17 | _ => exact hlt 7
private lemma alternating_primeFactors_cases {n : ℕ} (hn : 5 ≤ n)
    (hcard : (n.factorial / 2).primeFactors.card = 3) : n = 5 ∨ n = 6 := by
  by_contra hne
  obtain ⟨k, hk⟩ : 5040 ∣ n.factorial :=
    (by decide : 5040 = Nat.factorial 7) ▸ Nat.factorial_dvd_factorial (by omega)
  have hd (p : ℕ) (hp : p ∣ 2520 := by decide) : p ∣ n.factorial / 2 := hp.trans ⟨k, by omega⟩
  exact ne_three_of_lt_primes hcard Nat.prime_two (hd 2) Nat.prime_three (hd 3) Nat.prime_five
    (hd 5) Nat.prime_seven (hd 7) (by decide) (by decide) (by decide)
private lemma primeFactors_prime_pow_mul {p k m : ℕ} (hp : p.Prime) (hk : k ≠ 0) (hm : m ≠ 0) :
    (p ^ k * m).primeFactors = insert p m.primeFactors := by
  rw [Nat.primeFactors_mul (pow_ne_zero k hp.ne_zero) hm, Nat.primeFactors_pow p hk,
    hp.primeFactors, Finset.singleton_union]
private lemma primeFactors_prime_mul {p m : ℕ} (hp : p.Prime := by decide)
    (hm : m ≠ 0 := by decide) : (p * m).primeFactors = insert p m.primeFactors := by
  simpa using primeFactors_prime_pow_mul hp one_ne_zero hm
private lemma primeFactors_card_three_of_lt {n : ℕ} (p₁ k₁ p₂ k₂ p₃ k₃ : ℕ)
    (hn : n = p₁ ^ k₁ * (p₂ ^ k₂ * p₃ ^ k₃)) (hp : p₁.Prime ∧ p₂.Prime ∧ p₃.Prime := by decide)
    (hk : k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ k₃ ≠ 0 := by decide)
    (hlt : p₁ < p₂ ∧ p₂ < p₃ := by decide) : n.primeFactors.card = 3 := by
  rw [hn, primeFactors_prime_pow_mul hp.1 hk.1 (mul_ne_zero (pow_ne_zero k₂ hp.2.1.ne_zero)
    (pow_ne_zero k₃ hp.2.2.ne_zero)), primeFactors_prime_pow_mul hp.2.1 hk.2.1
    (pow_ne_zero k₃ hp.2.2.ne_zero), Nat.primeFactors_pow p₃ hk.2.2, hp.2.2.primeFactors,
    Finset.card_insert_of_notMem (by simp [hlt.1.ne, (hlt.1.trans hlt.2).ne]),
    Finset.card_insert_of_notMem (by simp [hlt.2.ne]), Finset.card_singleton]
private lemma lie_not_sixteen_dvd_and_forall_odd_sq (d : ValidLieTypeIndex)
    (h16 : ¬ 16 ∣ d.expectedOrder)
    (hodd : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ¬ ℓ ^ 2 ∣ d.expectedOrder) :
    ∃ (p : ℕ) (hp : p.Prime) (_ : 7 ≤ p)
      (hv' : (LieTypeIndex.A 1 ⟨p, 1, hp, Nat.one_pos⟩).Valid),
      d = ⟨.A 1 ⟨p, 1, hp, Nat.one_pos⟩, hv'⟩ := by
  have no_char (k) (hd : d.val.characteristic ^ k ∣ d.chevalleyOrder)
      (h2 : d.val.characteristic = 2 → 4 ≤ k) (ho : d.val.characteristic ≠ 2 → 2 ≤ k) : False := by
    have hexp := char_pow_dvd_expectedOrder d hd; by_cases hc2 : d.val.characteristic = 2
    · exact h16 ((by decide : 16 ∣ 2 ^ 4).trans ((Nat.pow_dvd_pow 2 (h2 hc2)).trans (hc2 ▸ hexp)))
    · exact hodd _ d.characteristic_prime hc2 ((Nat.pow_dvd_pow _ (ho hc2)).trans hexp)
  have no_card (q : PrimePower) (m) (hq : d.val.characteristic = q.p)
      (hd : q.card ^ m ∣ d.chevalleyOrder) (h2 : q.p = 2 → 4 ≤ m * q.exponent) (hm2 : 2 ≤ m) :=
    no_char (m * q.exponent) (by rw [hq, mul_comm, pow_mul, ← card_def]; exact hd) (hq ▸ h2)
      fun _ ↦ by nlinarith [q.exponent_pos]
  have no_six (q : PrimePower) (m) (hm : 6 ≤ m) (hq : d.val.characteristic = q.p)
      (hd : q.card ^ m ∣ d.chevalleyOrder) :=
    no_card q m hq hd (fun _ ↦ by nlinarith [q.exponent_pos]) (by omega)
  obtain ⟨d0, hv⟩ := d; obtain ⟨hrange, hndup⟩ := (valid_iff _).mp hv
  simp only [inStandardRange_iff] at hrange; simp only [isDuplicateRepresentative_iff] at hndup
  cases d0 with
  | A r q =>
    rcases eq_or_lt_of_le hrange.1 with rfl | hr2
    · have hsub := one_mul q.exponent ▸ prime_pow_dvd_expectedOrder ⟨.A 1 q, hv⟩ q
        (characteristic_A 1 q) (k := 1) (by simp)
      by_cases hp2 : q.p = 2
      · exfalso; have hq4 := hrange.2 rfl
        have hqne4 : q.card ≠ 4 := fun h ↦ hndup (Or.inl ⟨rfl, Or.inl h⟩)
        rw [card_def, hp2] at hq4 hqne4; have := q.exponent_pos
        rcases lt_trichotomy q.exponent 3 with h | h | h
        · rcases (by omega : q.exponent = 1 ∨ q.exponent = 2) with h1 | h1 <;>
            [exact absurd (h1 ▸ hq4) (by decide); exact absurd (h1 ▸ hqne4) (by decide)]
        · have h504 : ValidLieTypeIndex.expectedOrder ⟨.A 1 q, hv⟩ = 504 := by
            simp only [expectedOrder_mk, chevalleyOrder_A, centerOrder_A, card_def, hp2, h]
            decide
          exact hodd 3 Nat.prime_three (by decide) (h504 ▸ by decide)
        · exact h16 ((by decide : 16 ∣ 2 ^ 4).trans ((Nat.pow_dvd_pow 2 h).trans (hp2 ▸ hsub)))
      · by_cases he2 : 2 ≤ q.exponent
        · exact absurd ((Nat.pow_dvd_pow q.p he2).trans hsub) (hodd q.p q.prime_p hp2)
        · have he1 : q.exponent = 1 := by have := q.exponent_pos; omega
          have hq4 : 4 ≤ q.p := by rw [← pow_one q.p, ← he1, ← card_def]; exact hrange.2 rfl
          have h5 : q.p ≠ 5 := fun h ↦
            hndup (Or.inl ⟨rfl, Or.inr (Or.inl (by rw [card_def, he1, pow_one, h]))⟩)
          have := (Nat.Prime.eq_two_or_odd q.prime_p).resolve_left hp2
          have hq_eq : q = ⟨q.p, 1, q.prime_p, Nat.one_pos⟩ := PrimePower.ext rfl he1
          exact ⟨q.p, q.prime_p, by omega, hq_eq ▸ hv,
            Subtype.ext (congrArg (LieTypeIndex.A 1) hq_eq)⟩
    · refine False.elim (no_card q (r * (r + 1) / 2) (characteristic_A r q)
        (by rw [chevalleyOrder_mk]; simp) (fun hp2 ↦ by_contra fun _ ↦ ?_)
        ((Nat.le_div_iff_mul_le (by decide)).mpr (by nlinarith)))
      have := q.exponent_pos; rcases eq_or_lt_of_le (by omega : 2 ≤ r) with rfl | hr3
      · have hq1 : q.exponent = 1 := by rw [show 2 * (2 + 1) / 2 = 3 by decide] at *; omega
        exact hndup (Or.inr (Or.inl ⟨rfl, by rw [card_def, hp2, hq1, pow_one]⟩))
      · have : 6 ≤ r * (r + 1) / 2 := (Nat.le_div_iff_mul_le (by decide)).mpr (by nlinarith)
        nlinarith [q.exponent_pos]
  | twistedA r q =>
    refine False.elim (no_card q (r * (r + 1) / 2) (characteristic_twistedA r q)
      (by rw [chevalleyOrder_mk]; simp) (fun hp2 ↦ ?_)
      ((Nat.le_div_iff_mul_le (by decide)).mpr (by nlinarith [hrange.1])))
    rcases eq_or_lt_of_le hrange.1 with rfl | hr3
    · have := two_le_exp_of_ne_card hp2 (by have := hrange.2 rfl; omega); nlinarith
    · have := (Nat.le_div_iff_mul_le (by decide)).mpr (by nlinarith : 4 * 2 ≤ r * (r + 1))
      nlinarith [q.exponent_pos]
  | B r q | C r q => exact False.elim (no_card q (r ^ 2) (by simp) (by simp)
      (fun _ ↦ by nlinarith [hrange.1, q.exponent_pos]) (by nlinarith [hrange.1]))
  | D r q | twistedD r q => exact False.elim (no_six q (r * (r - 1))
      (Nat.mul_le_mul (by omega : 3 ≤ r) (by omega : 2 ≤ r - 1)) (by simp) (by
        simp only [chevalleyOrder_mk, chevalleyOrder_D, chevalleyOrder_twistedD]
        exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _))
  | E6 q | twistedE6 q | E7 q | E8 q | F4 q | G2 q | trialityD4 q =>
    exact False.elim (no_six q 6 (le_refl 6) (by simp) (by
      simp only [chevalleyOrder_mk, chevalleyOrder_E6, chevalleyOrder_E7,
        chevalleyOrder_twistedE6, chevalleyOrder_E8, chevalleyOrder_F4, chevalleyOrder_G2,
        chevalleyOrder_trialityD4, mul_assoc]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow q.card (by decide)) _))
  | suzuki m => exact False.elim (no_char (2 * (2 * m + 1)) (by
      rw [characteristic_suzuki, chevalleyOrder_mk, chevalleyOrder_suzuki, ← pow_mul,
        mul_comm (2 * m + 1) 2]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      (fun _ ↦ by omega) (fun h ↦ absurd (characteristic_suzuki m) h))
  | reeG2 m => exact False.elim (no_char (3 * (2 * m + 1)) (by
      rw [characteristic_reeG2, chevalleyOrder_mk, chevalleyOrder_reeG2, ← pow_mul,
        mul_comm (2 * m + 1) 3]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      (fun h ↦ absurd h (by rw [characteristic_reeG2]; decide)) (fun _ ↦ by omega))
  | reeF4 m => exact False.elim (no_char (12 * (2 * m + 1)) (by
      rw [characteristic_reeF4, chevalleyOrder_mk, chevalleyOrder_reeF4, ← pow_mul,
        mul_comm (2 * m + 1) 12]; simp only [mul_assoc]; exact dvd_mul_right _ _)
      (fun _ ↦ by omega) (fun h ↦ absurd (characteristic_reeF4 m) h))
  | tits => exact False.elim (h16 (by rw [expectedOrder_mk]; simp))
end Arithmetic

/-- **Herzog's three-prime CFSG index classification**: every non-cyclic `TauCeti.CFSGIndex` whose
expected order has exactly three distinct prime divisors is one of the eight indices
$A_5$, $A_6$, $A_1(7)$, $A_1(8)$, $A_1(17)$, $A_2(3)$, ${}^2 A_2(3)$, or ${}^2 A_3(2)$. -/
theorem primeFactors_card_eq_three_cases {i : CFSGIndex}
    (hnc : ¬ i.IsCyclicFamily) (hcard : i.expectedOrder.primeFactors.card = 3) :
    i = .alternating 5 (by decide) ∨ i = .alternating 6 (by decide) ∨
      i = .lie ⟨.A 1 ⟨7, 1, Nat.prime_seven, Nat.one_pos⟩, by simp⟩ ∨
      i = .lie ⟨.A 1 ⟨2, 3, Nat.prime_two, by decide⟩, by simp⟩ ∨
      i = .lie ⟨.A 1 ⟨17, 1, by decide, Nat.one_pos⟩, by simp⟩ ∨
      i = .lie ⟨.A 2 ⟨3, 1, Nat.prime_three, Nat.one_pos⟩, by simp⟩ ∨
      i = .lie ⟨.twistedA 2 ⟨3, 1, Nat.prime_three, Nat.one_pos⟩, by simp⟩ ∨
      i = .lie ⟨.twistedA 3 ⟨2, 1, Nat.prime_two, Nat.one_pos⟩, by simp⟩ := by
  cases i with
  | cyclic => exact False.elim (hnc (by simp))
  | alternating _ hn =>
    rw [expectedOrder_alternating] at hcard
    rcases alternating_primeFactors_cases hn hcard with rfl | rfl <;> simp
  | lie d =>
    rw [expectedOrder_lie] at hcard
    rcases lie_primeFactors_ne_three d hcard with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  | sporadic s => exact False.elim (sporadic_primeFactors_ne_three s hcard)

/-- **Exact characterization of three-prime non-cyclic `TauCeti.CFSGIndex` entries**: a
classification index is non-cyclic with `i.expectedOrder.primeFactors.card = 3` if and only if
it is one of the eight Herzog indices $A_5$, $A_6$, $A_1(7)$, $A_1(8)$, $A_1(17)$, $A_2(3)$,
${}^2 A_2(3)$, or ${}^2 A_3(2)$. -/
theorem primeFactors_card_eq_three_iff (i : CFSGIndex) :
    (¬ i.IsCyclicFamily ∧ i.expectedOrder.primeFactors.card = 3) ↔
      i = .alternating 5 (by decide) ∨ i = .alternating 6 (by decide) ∨
        i = .lie ⟨.A 1 ⟨7, 1, Nat.prime_seven, Nat.one_pos⟩, by simp⟩ ∨
        i = .lie ⟨.A 1 ⟨2, 3, Nat.prime_two, by decide⟩, by simp⟩ ∨
        i = .lie ⟨.A 1 ⟨17, 1, by decide, Nat.one_pos⟩, by simp⟩ ∨
        i = .lie ⟨.A 2 ⟨3, 1, Nat.prime_three, Nat.one_pos⟩, by simp⟩ ∨
        i = .lie ⟨.twistedA 2 ⟨3, 1, Nat.prime_three, Nat.one_pos⟩, by simp⟩ ∨
        i = .lie ⟨.twistedA 3 ⟨2, 1, Nat.prime_two, Nat.one_pos⟩, by simp⟩ := by
  refine ⟨fun ⟨hnc, hc⟩ ↦ primeFactors_card_eq_three_cases hnc hc, fun h ↦ ?_⟩
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by simp, ?_⟩
  · exact primeFactors_card_three_of_lt 2 2 3 1 5 1 (by rw [expectedOrder_alternating]; decide)
  · exact primeFactors_card_three_of_lt 2 3 3 2 5 1 (by rw [expectedOrder_alternating]; decide)
  all_goals simp only [expectedOrder_lie, ValidLieTypeIndex.expectedOrder_mk,
    PrimePower.card_def, LieTypeIndex.chevalleyOrder_A, LieTypeIndex.centerOrder_A,
    LieTypeIndex.chevalleyOrder_twistedA, LieTypeIndex.centerOrder_twistedA]
  · exact primeFactors_card_three_of_lt 2 3 3 1 7 1 (by decide)
  · exact primeFactors_card_three_of_lt 2 3 3 2 7 1 (by decide)
  · exact primeFactors_card_three_of_lt 2 4 3 2 17 1 (by decide)
  · exact primeFactors_card_three_of_lt 2 4 3 3 13 1 (by decide)
  · exact primeFactors_card_three_of_lt 2 5 3 3 7 1 (by decide)
  · exact primeFactors_card_three_of_lt 2 6 3 4 5 1 (by decide)

open SporadicName in
/-- **Suzuki's $2^a p q r$ arithmetic reduction on `TauCeti.CFSGIndex`**: every non-cyclic
classification index whose expected order is divisible neither by $16$ nor by $\ell^2$ for any
odd prime $\ell$ is $A_5$, $J_1$, or $A_1(p)$ for a prime $p \ge 7$. -/
theorem not_sixteen_dvd_and_forall_odd_sq_cases {i : CFSGIndex}
    (hnc : ¬ i.IsCyclicFamily) (h16 : ¬ 16 ∣ i.expectedOrder)
    (hodd : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ¬ ℓ ^ 2 ∣ i.expectedOrder) :
    i = .alternating 5 (by decide) ∨ i = .sporadic .J1 ∨
      ∃ (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p),
        i = .lie ⟨.A 1 ⟨p, 1, hp, Nat.one_pos⟩, by
          norm_num [LieTypeIndex.valid_iff, LieTypeIndex.inStandardRange_iff,
            LieTypeIndex.isDuplicateRepresentative_iff, PrimePower.card_def]
          exact ⟨by omega, by omega, by omega, fun h ↦ absurd (h ▸ hp) (by decide)⟩⟩ := by
  cases i with
  | cyclic => exact False.elim (hnc (by simp))
  | alternating n hn =>
    rcases eq_or_lt_of_le hn with rfl | hn6; · exact Or.inl rfl
    obtain ⟨k, hk⟩ : 720 ∣ n.factorial :=
      (by decide : 720 = Nat.factorial 6) ▸ Nat.factorial_dvd_factorial hn6
    exact False.elim (hodd 3 Nat.prime_three (by decide)
      ⟨40 * k, by simp only [expectedOrder_alternating, hk]; omega⟩)
  | sporadic s =>
    cases s with
    | J1 => exact Or.inr (Or.inl rfl)
    | _ =>
      rw [expectedOrder_sporadic, SporadicName.expectedOrder_def] at h16
      exact False.elim (h16 (by simp only [mul_assoc]; exact ((by decide : 16 ∣ 2 ^ 4).trans
        (Nat.pow_dvd_pow 2 (by decide))).trans (dvd_mul_right _ _)))
  | lie d =>
    rw [expectedOrder_lie] at h16 hodd
    obtain ⟨p, hp, hp7, hv', hd⟩ := lie_not_sixteen_dvd_and_forall_odd_sq d h16 hodd
    exact Or.inr (Or.inr ⟨p, hp, hp7, congrArg CFSGIndex.lie hd⟩)

end TauCeti.CFSGIndex

/-! ### 2. Concrete cardinalities, prime-factor witnesses, simplicity, and `PSL` bridges -/

section ConcreteWitnesses

open TauCeti.CFSGIndex (primeFactors_card_three_of_lt primeFactors_prime_pow_mul
  primeFactors_prime_mul)

private lemma not_odd_prime_sq_dvd_of_primeFactors {N : ℕ} {S : Finset ℕ} (hN : N ≠ 0)
    (hpf : N.primeFactors = S) (hsq : ∀ p ∈ S, p ≠ 2 → ¬ p ^ 2 ∣ N) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) : ¬ ℓ ^ 2 ∣ N := fun h ↦
  hsq ℓ (hpf ▸ Nat.mem_primeFactors.mpr ⟨hℓ, (dvd_pow_self ℓ (by decide)).trans h, hN⟩) hℓ2 h

/-- The alternating group $A_5$ (order $60$) has exactly three distinct prime divisors. -/
theorem alternatingGroup.primeFactors_card_fin_five :
    (Nat.card (alternatingGroup (Fin 5))).primeFactors.card = 3 :=
  primeFactors_card_three_of_lt 2 2 3 1 5 1
    (by rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]; decide)

/-- The alternating group $A_6$ (order $360$) has exactly three distinct prime divisors. -/
theorem alternatingGroup.primeFactors_card_fin_six :
    (Nat.card (alternatingGroup (Fin 6))).primeFactors.card = 3 :=
  primeFactors_card_three_of_lt 2 3 3 2 5 1
    (by rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]; decide)

namespace Group.IsNonabelianSimple

open TauCeti (SporadicName LieTypeIndex ValidLieTypeIndex PrimePower)

private lemma j1_primeFactors_eq :
    SporadicName.J1.expectedOrder.primeFactors = {2, 3, 5, 7, 11, 19} := by
  rw [SporadicName.expectedOrder_J1,
    show 2 ^ 3 * 3 * 5 * 7 * 11 * 19 = 2 ^ 3 * (3 * (5 * (7 * (11 * 19)))) by ring,
    primeFactors_prime_pow_mul Nat.prime_two (by decide) (by decide),
    primeFactors_prime_mul, primeFactors_prime_mul, primeFactors_prime_mul,
    primeFactors_prime_mul, Nat.Prime.primeFactors (by decide : Nat.Prime 19)]

/-- The Janko group $J_1$ has expected order $175{,}560 = 2^3 \cdot 3 \cdot 5 \cdot 7 \cdot 11
\cdot 19$ with six distinct prime divisors. -/
theorem expectedOrder_J1_primeFactors_card :
    SporadicName.J1.expectedOrder.primeFactors.card = 6 := by
  rw [j1_primeFactors_eq]; decide

/-- The expected order of $J_1$ is not divisible by $16$. -/
theorem not_sixteen_dvd_expectedOrder_J1 : ¬ 16 ∣ SporadicName.J1.expectedOrder := by
  rw [SporadicName.expectedOrder_J1]; decide

/-- The expected order of $J_1$ is not divisible by $\ell^2$ for any odd prime $\ell$. -/
theorem not_odd_prime_sq_dvd_expectedOrder_J1 :
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ¬ ℓ ^ 2 ∣ SporadicName.J1.expectedOrder :=
  not_odd_prime_sq_dvd_of_primeFactors (by rw [SporadicName.expectedOrder_J1]; decide)
    j1_primeFactors_eq fun p hp hp2 ↦ by
      rw [SporadicName.expectedOrder_J1] at *
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hp2 | decide

/-- Exact expected order $6{,}048$ for ${}^2 A_2(3)$. -/
theorem expectedOrder_twistedA_two_three :
    ValidLieTypeIndex.expectedOrder
      ⟨LieTypeIndex.twistedA 2 ⟨3, 1, Nat.prime_three, Nat.one_pos⟩, by simp⟩ = 6048 := by
  simp only [ValidLieTypeIndex.expectedOrder_mk, LieTypeIndex.chevalleyOrder_twistedA,
    LieTypeIndex.centerOrder_twistedA, PrimePower.card_def]
  decide

/-- Exact expected order $25{,}920$ for ${}^2 A_3(2)$. -/
theorem expectedOrder_twistedA_three_two :
    ValidLieTypeIndex.expectedOrder
      ⟨LieTypeIndex.twistedA 3 ⟨2, 1, Nat.prime_two, Nat.one_pos⟩, by simp⟩ = 25920 := by
  simp only [ValidLieTypeIndex.expectedOrder_mk, LieTypeIndex.chevalleyOrder_twistedA,
    LieTypeIndex.centerOrder_twistedA, PrimePower.card_def]
  decide

end Group.IsNonabelianSimple

namespace Matrix.ProjectiveSpecialLinearGroup

section TypeABridges

open _root_.TauCeti

private noncomputable def pslCongr {n₁ n₂ p₁ p₂ e₁ e₂ : ℕ} [h1 : Fact p₁.Prime]
    [h2 : Fact p₂.Prime] (hn : n₁ = n₂) (hp : p₁ = p₂) (he : e₁ = e₂) :
    ProjectiveSpecialLinearGroup (Fin n₁) (GaloisField p₁ e₁) ≃*
      ProjectiveSpecialLinearGroup (Fin n₂) (GaloisField p₂ e₂) := by
  subst hn hp he; cases Subsingleton.elim h1 h2; exact MulEquiv.refl _

private lemma pslCongr_apply {n₁ n₂ p₁ p₂ e₁ e₂ : ℕ} [h1 : Fact p₁.Prime] [h2 : Fact p₂.Prime]
    (hn : n₁ = n₂) (hp : p₁ = p₂) (he : e₁ = e₂)
    (hEq : ProjectiveSpecialLinearGroup (Fin n₁) (GaloisField p₁ e₁) =
      ProjectiveSpecialLinearGroup (Fin n₂) (GaloisField p₂ e₂))
    (x : ProjectiveSpecialLinearGroup (Fin n₁) (GaloisField p₁ e₁)) :
    pslCongr hn hp he x = cast hEq x := by subst hn hp he; cases Subsingleton.elim h1 h2; rfl

private noncomputable def pslGaloisEquivGroupA (r p e : ℕ) [Fact p.Prime] (he : 0 < e)
    (hv : (LieTypeIndex.A r ⟨p, e, Fact.out, he⟩).Valid) :
    ProjectiveSpecialLinearGroup (Fin (r + 1)) (GaloisField p e) ≃*
      ValidLieTypeIndex.Group ⟨LieTypeIndex.A r ⟨p, e, Fact.out, he⟩, hv⟩ :=
  (pslCongr rfl (by simp only [ValidLieTypeIndex.characteristic, LieTypeIndex.characteristic_A])
    (by simp only [ValidLieTypeIndex.fieldExponent, LieTypeIndex.fieldExponent_A])).trans
    (ValidLieTypeIndex.projectiveSpecialLinearEquivGroupA r ⟨p, e, Fact.out, he⟩ hv)

private noncomputable def pslZModEquivGaloisField (n p : ℕ) [Fact p.Prime] :
    ProjectiveSpecialLinearGroup (Fin n) (ZMod p) ≃*
      ProjectiveSpecialLinearGroup (Fin n) (GaloisField p 1) :=
  let e := GaloisField.equivZmodP p
  let f := e.symm.toRingEquiv.toRingHom; let g := e.toRingEquiv.toRingHom
  (SpecialLinear.projectiveMap n f).toMulEquiv (SpecialLinear.projectiveMap n g)
    (by rw [SpecialLinear.projectiveMap_comp, show g.comp f = RingHom.id _ from
      RingHom.ext fun _ ↦ by simp [f, g], SpecialLinear.projectiveMap_id])
    (by rw [SpecialLinear.projectiveMap_comp, show f.comp g = RingHom.id _ from
      RingHom.ext fun _ ↦ by simp [f, g], SpecialLinear.projectiveMap_id])

/-- Explicit isomorphism $\mathrm{PSL}_{r+1}(\mathbb{Z}/p\mathbb{Z}) \simeq* G(A_r(p))$ onto the
assembled classification carrier `TauCeti.ValidLieTypeIndex.Group`. -/
noncomputable def zmodEquivValidLieTypeGroupA (r p : ℕ) [Fact p.Prime]
    (hv : (LieTypeIndex.A r ⟨p, 1, Fact.out, Nat.one_pos⟩).Valid) :
    ProjectiveSpecialLinearGroup (Fin (r + 1)) (ZMod p) ≃*
      ValidLieTypeIndex.Group ⟨LieTypeIndex.A r ⟨p, 1, Fact.out, Nat.one_pos⟩, hv⟩ :=
  (pslZModEquivGaloisField (r + 1) p).trans (pslGaloisEquivGroupA r p 1 Nat.one_pos hv)

/-- Pointwise evaluation formula for
`Matrix.ProjectiveSpecialLinearGroup.zmodEquivValidLieTypeGroupA`. -/
@[simp]
theorem zmodEquivValidLieTypeGroupA_apply (r p : ℕ) [Fact p.Prime]
    (hv : (LieTypeIndex.A r ⟨p, 1, Fact.out, Nat.one_pos⟩).Valid)
    (g : ProjectiveSpecialLinearGroup (Fin (r + 1)) (ZMod p)) :
    zmodEquivValidLieTypeGroupA r p hv g =
      FixedPointCandidate.congr (MulEquiv.refl _)
        (MonoidHom.ext <| DFunLike.congr_fun <|
          (GraphTwistedIndex.steinberg_A hv).symm.trans
            (ValidLieTypeIndex.steinberg_A hv).symm)
        (TypeALieIndex.projectiveSpecialLinearEquivGroup r ⟨p, 1, Fact.out, Nat.one_pos⟩ hv
          (cast (by
              have heq : ∀ {p₁ p₂ e₁ e₂ : ℕ} [Fact p₁.Prime] [Fact p₂.Prime],
                  p₁ = p₂ → e₁ = e₂ →
                  ProjectiveSpecialLinearGroup (Fin (r + 1)) (GaloisField p₁ e₁) =
                    ProjectiveSpecialLinearGroup (Fin (r + 1)) (GaloisField p₂ e₂) := by
                intro p₁ p₂ e₁ e₂ h1 h2 hp he; subst hp he; cases Subsingleton.elim h1 h2; rfl
              exact heq
                (by simp only [ValidLieTypeIndex.characteristic, LieTypeIndex.characteristic_A])
                (by simp only [ValidLieTypeIndex.fieldExponent, LieTypeIndex.fieldExponent_A]))
            (SpecialLinear.projectiveMap (r + 1)
              (GaloisField.equivZmodP p).symm.toRingEquiv.toRingHom g))) := by
  change ValidLieTypeIndex.projectiveSpecialLinearEquivGroupA r _ hv (pslCongr _ _ _ _) = _
  rw [ValidLieTypeIndex.projectiveSpecialLinearEquivGroupA_apply]
  congr 2; apply pslCongr_apply

end TypeABridges

private lemma natCard_of_center_subsingleton {n : ℕ} {F : Type*} [Field F]
    (hsub : Subsingleton (Subgroup.center (SpecialLinearGroup (Fin n) F))) :
    Nat.card (ProjectiveSpecialLinearGroup (Fin n) F) = Nat.card (SpecialLinearGroup (Fin n) F) :=
  let h := (Subgroup.card_eq_card_quotient_mul_card_subgroup
    (Subgroup.center (SpecialLinearGroup (Fin n) F))).symm
  by rwa [Nat.card_eq_one_iff_unique.mpr ⟨hsub, ⟨1⟩⟩, mul_one] at h
private lemma natCard_fin_two_of_neg_one_eq_one {F : Type*} [Field F]
    (hneg : (-1 : SpecialLinearGroup (Fin 2) F) = 1) :
    Nat.card (ProjectiveSpecialLinearGroup (Fin 2) F) =
      Nat.card (SpecialLinearGroup (Fin 2) F) :=
  natCard_of_center_subsingleton ⟨fun a b ↦ Subtype.ext <| by
    rcases SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp a.property with ha | ha <;>
      rcases SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp b.property with hb | hb <;>
      simp [ha, hb, hneg]⟩

/-- Unconditional cardinality of $\mathrm{PSL}_2(\mathbb{Z}/p\mathbb{Z})$ for every prime $p$. -/
theorem natCard_fin_two_zmod (p : ℕ) [Fact p.Prime] :
    Nat.card (ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) =
      p * (p ^ 2 - 1) / Nat.gcd 2 (p - 1) := by
  let S := SpecialLinearGroup (Fin 2) (ZMod p); have hp : p.Prime := Fact.out
  have hSL : Nat.card S = p * (p ^ 2 - 1) := by
    have hp2 := hp.two_le; rw [card_SL_field, ZMod.card p, Fin.prod_univ_two]
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, Nat.one_mod, pow_one]
    refine Nat.div_eq_of_eq_mul_left (by omega) ?_
    zify [hp.pos, Nat.one_le_pow 2 p hp.pos, show p ≤ p ^ 2 by nlinarith]; ring
  by_cases hp2 : p = 2
  · subst hp2
    have hneg : (-1 : ZMod 2) = 1 :=
      by linear_combination -(by simpa using CharP.cast_eq_zero (ZMod 2) 2 : (2 : ZMod 2) = 0)
    have hnegS : (-1 : S) = 1 := Subtype.ext <| by
      rw [SpecialLinearGroup.coe_neg, SpecialLinearGroup.coe_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp [hneg]
    exact (natCard_fin_two_of_neg_one_eq_one hnegS).trans (by rw [hSL]; decide)
  · obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    have hne : (-1 : S) ≠ 1 := fun h ↦ by
      have h00 := congrArg (fun g : S ↦ (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0) h
      rw [SpecialLinearGroup.coe_neg, SpecialLinearGroup.coe_one] at h00
      simp only [Matrix.neg_apply, Matrix.one_apply_eq] at h00
      have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp
        (by linear_combination -h00 : (2 : ZMod p) = 0)); have := hp.two_le; omega
    have hmul := (Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center S)).symm
    rw [SpecialLinearGroup.card_center_eq_two hne, hSL] at hmul
    rw [Nat.gcd_eq_left ⟨k, by omega⟩, ← hmul, Nat.mul_div_cancel _ (by decide)]

/-- Unconditional cardinality of $\mathrm{PSL}_2(\mathbb{F}_8)$:
$|\mathrm{PSL}_2(\mathbb{F}_8)| = 504$. -/
theorem natCard_fin_two_galoisField_two_three :
    Nat.card (ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 2 3)) = 504 := by
  let F := GaloisField 2 3; let _ := Fintype.ofFinite F
  let S := SpecialLinearGroup (Fin 2) F
  have hF : Fintype.card F = 8 :=
    Nat.card_eq_fintype_card.symm.trans (by simpa using GaloisField.card 2 3 (by decide))
  have hnegS : (-1 : S) = 1 := Subtype.ext <| by
    have hneg : (-1 : F) = 1 :=
      by linear_combination -(by simpa using CharP.cast_eq_zero F 2 : (2 : F) = 0)
    rw [SpecialLinearGroup.coe_neg, SpecialLinearGroup.coe_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [hneg]
  exact (natCard_fin_two_of_neg_one_eq_one hnegS).trans
    (by rw [card_SL_field, hF, Fin.prod_univ_two]; decide)

/-- Unconditional cardinality of $\mathrm{PSL}_3(\mathbb{Z}/3\mathbb{Z})$:
$|\mathrm{PSL}_3(\mathbb{Z}/3\mathbb{Z})| = 5{,}616$. -/
theorem natCard_fin_three_zmod_three :
    Nat.card (ProjectiveSpecialLinearGroup (Fin 3) (ZMod 3)) = 5616 := by
  have hcube : ∀ x : ZMod 3, x ^ 3 = 1 → x = 1 := by decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine (natCard_of_center_subsingleton ⟨fun a b ↦ Subtype.ext <| Subtype.ext ?_⟩).trans
    (by rw [card_SL_field, ZMod.card 3, Fin.prod_univ_three]; decide)
  rcases SpecialLinearGroup.mem_center_iff.mp a.property with ⟨ra, hra, ha⟩
  rcases SpecialLinearGroup.mem_center_iff.mp b.property with ⟨rb, hrb, hb⟩
  rw [Fintype.card_fin] at hra hrb; rw [← ha, ← hb, hcube ra hra, hcube rb hrb]

private lemma isNonabelianSimple_of_not_prime_card {G : Type*} [Group G] [IsSimpleGroup G]
    (hnp : ¬ (Nat.card G).Prime) : Group.IsNonabelianSimple G :=
  (IsSimpleGroup.isPrimeCyclicSimple_or_isNonabelianSimple G).resolve_left
    fun h ↦ hnp h.prime_natCard

/-- Unconditional nonabelian simplicity of $\mathrm{PSL}_2(\mathbb{Z}/p\mathbb{Z})$ for every
prime $p \ge 5$. -/
theorem isNonabelianSimple_fin_two_zmod_of_five_le {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    Group.IsNonabelianSimple (ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) := by
  have : IsSimpleGroup (ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) :=
    isSimpleGroup_of_four_le_natCard (by rw [Nat.card_zmod]; omega)
  refine isNonabelianSimple_of_not_prime_card fun hpr ↦ ?_
  have hp_prime : p.Prime := Fact.out; obtain ⟨k, hk⟩ := hp_prime.odd_of_ne_two (by omega)
  have hcard := natCard_fin_two_zmod p; rw [Nat.gcd_eq_left ⟨k, by omega⟩] at hcard
  have hsq : p ^ 2 - 1 = 4 * (k * (k + 1)) := by
    zify [Nat.one_le_pow 2 p hp_prime.pos]; rw [hk]; push_cast; ring
  rw [hcard, hsq, show p * (4 * (k * (k + 1))) = p * (2 * k * (k + 1)) * 2 by ring,
    Nat.mul_div_cancel _ (by decide)] at hpr
  exact @Nat.not_prime_mul p (2 * k * (k + 1)) (by omega) (by nlinarith) hpr

/-- Unconditional nonabelian simplicity of $\mathrm{PSL}_2(\mathbb{F}_8)$. -/
theorem isNonabelianSimple_fin_two_galoisField_two_three :
    Group.IsNonabelianSimple (ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 2 3)) :=
  have : IsSimpleGroup (ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 2 3)) :=
    isSimpleGroup_of_four_le_natCard (by rw [GaloisField.card 2 3 (by decide)]; decide)
  isNonabelianSimple_of_not_prime_card <|
    natCard_fin_two_galoisField_two_three ▸ @Nat.not_prime_mul 2 252 (by decide) (by decide)

/-- Unconditional nonabelian simplicity of $\mathrm{PSL}_3(\mathbb{Z}/3\mathbb{Z})$. -/
theorem isNonabelianSimple_fin_three_zmod_three :
    Group.IsNonabelianSimple (ProjectiveSpecialLinearGroup (Fin 3) (ZMod 3)) :=
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : IsSimpleGroup (ProjectiveSpecialLinearGroup (Fin 3) (ZMod 3)) :=
    isSimpleGroup_of_three_le_card (by rw [Fintype.card_fin])
  isNonabelianSimple_of_not_prime_card <|
    natCard_fin_three_zmod_three ▸ @Nat.not_prime_mul 2 2808 (by decide) (by decide)

/-- $\mathrm{PSL}_2(\mathbb{Z}/7\mathbb{Z})$ (order $168$) has three distinct prime divisors. -/
theorem primeFactors_card_fin_two_zmod_seven :
    (Nat.card (ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7))).primeFactors.card = 3 :=
  primeFactors_card_three_of_lt 2 3 3 1 7 1
    (by have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩; rw [natCard_fin_two_zmod 7]; decide)

/-- $\mathrm{PSL}_2(\mathbb{F}_8)$ (order $504$) has three distinct prime divisors. -/
theorem primeFactors_card_fin_two_galoisField_two_three :
    (Nat.card (ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 2 3))).primeFactors.card = 3 :=
  primeFactors_card_three_of_lt 2 3 3 2 7 1
    (by rw [natCard_fin_two_galoisField_two_three]; decide)

/-- $\mathrm{PSL}_2(\mathbb{Z}/17\mathbb{Z})$ (order $2{,}448$) has three distinct prime
divisors. -/
theorem primeFactors_card_fin_two_zmod_seventeen :
    (Nat.card (ProjectiveSpecialLinearGroup (Fin 2) (ZMod 17))).primeFactors.card = 3 :=
  primeFactors_card_three_of_lt 2 4 3 2 17 1
    (by have : Fact (Nat.Prime 17) := ⟨by decide⟩; rw [natCard_fin_two_zmod 17]; decide)

/-- $\mathrm{PSL}_3(\mathbb{Z}/3\mathbb{Z})$ (order $5{,}616$) has three distinct prime
divisors. -/
theorem primeFactors_card_fin_three_zmod_three :
    (Nat.card (ProjectiveSpecialLinearGroup (Fin 3) (ZMod 3))).primeFactors.card = 3 :=
  primeFactors_card_three_of_lt 2 4 3 3 13 1 (by rw [natCard_fin_three_zmod_three]; decide)

private lemma psl2_eleven_card :
    Nat.card (ProjectiveSpecialLinearGroup (Fin 2) (ZMod 11)) = 660 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩; rw [natCard_fin_two_zmod 11]; decide
private lemma psl2_eleven_primeFactors_eq :
    (Nat.card (ProjectiveSpecialLinearGroup (Fin 2) (ZMod 11))).primeFactors =
      {2, 3, 5, 11} := by
  rw [psl2_eleven_card, show (660 : ℕ) = 2 ^ 2 * (3 * (5 * 11)) by decide,
    primeFactors_prime_pow_mul Nat.prime_two (by decide) (by decide),
    primeFactors_prime_mul, primeFactors_prime_mul,
    Nat.Prime.primeFactors (by decide : Nat.Prime 11)]

/-- Sharpness witness for Suzuki's $2^a p q r$ corollary:
$\mathrm{PSL}_2(\mathbb{Z}/11\mathbb{Z})$ has order $660 = 2^2 \cdot 3 \cdot 5 \cdot 11$ with
four distinct prime divisors. -/
theorem primeFactors_card_fin_two_zmod_eleven :
    (Nat.card (ProjectiveSpecialLinearGroup (Fin 2) (ZMod 11))).primeFactors.card = 4 := by
  rw [psl2_eleven_primeFactors_eq]; decide

/-- The order $660$ of $\mathrm{PSL}_2(\mathbb{Z}/11\mathbb{Z})$ is not divisible by $16$. -/
theorem not_sixteen_dvd_natCard_fin_two_zmod_eleven :
    ¬ 16 ∣ Nat.card (ProjectiveSpecialLinearGroup (Fin 2) (ZMod 11)) := by
  rw [psl2_eleven_card]; decide

/-- The order $660$ of $\mathrm{PSL}_2(\mathbb{Z}/11\mathbb{Z})$ is not divisible by $\ell^2$
for any odd prime $\ell$. -/
theorem not_odd_prime_sq_dvd_natCard_fin_two_zmod_eleven :
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 →
      ¬ ℓ ^ 2 ∣ Nat.card (ProjectiveSpecialLinearGroup (Fin 2) (ZMod 11)) :=
  not_odd_prime_sq_dvd_of_primeFactors (by rw [psl2_eleven_card]; decide)
    psl2_eleven_primeFactors_eq fun p hp hp2 ↦ by
      rw [psl2_eleven_card]; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hp2 | decide

end Matrix.ProjectiveSpecialLinearGroup

end ConcreteWitnesses

/-! ### 3. Group-level CFSG corollaries (`@[megatheorem_corollary]`) -/

section GroupLevelCorollaries

open TauCeti (CFSGIndex LieTypeIndex ValidLieTypeIndex PrimePower)
open Matrix (ProjectiveSpecialLinearGroup)

/-- Cardinality of the CFSG carrier for ${}^2 A_2(3)$ ($6{,}048$). -/
@[megatheorem_corollary]
theorem Group.IsNonabelianSimple.natCard_twistedA_two_three :
    Nat.card (ValidLieTypeIndex.Group
      ⟨LieTypeIndex.twistedA 2 ⟨3, 1, Nat.prime_three, Nat.one_pos⟩, by simp⟩) = 6048 := by
  rw [CFSGIndex.natCard_group_eq_expectedOrder (.lie _), CFSGIndex.expectedOrder_lie,
    Group.IsNonabelianSimple.expectedOrder_twistedA_two_three]

/-- Cardinality of the CFSG carrier for ${}^2 A_3(2)$ ($25{,}920$). -/
@[megatheorem_corollary]
theorem Group.IsNonabelianSimple.natCard_twistedA_three_two :
    Nat.card (ValidLieTypeIndex.Group
      ⟨LieTypeIndex.twistedA 3 ⟨2, 1, Nat.prime_two, Nat.one_pos⟩, by simp⟩) = 25920 := by
  rw [CFSGIndex.natCard_group_eq_expectedOrder (.lie _), CFSGIndex.expectedOrder_lie,
    Group.IsNonabelianSimple.expectedOrder_twistedA_three_two]

/-- **Herzog's three-prime theorem**: every finite nonabelian simple group whose order has exactly
three distinct prime divisors is isomorphic to one of the eight groups $A_5$, $A_6$,
$\mathrm{PSL}_2(\mathbb{Z}/7\mathbb{Z})$, $\mathrm{PSL}_2(\mathbb{F}_8)$,
$\mathrm{PSL}_2(\mathbb{Z}/17\mathbb{Z})$, $\mathrm{PSL}_3(\mathbb{Z}/3\mathbb{Z})$,
$G({}^2 A_2(3))$, or $G({}^2 A_3(2))$. -/
@[megatheorem_corollary]
theorem Group.IsNonabelianSimple.eq_three_prime_of_primeFactors_card_eq_three
    {G : Type*} [Group G] [Finite G] [Group.IsNonabelianSimple G]
    (hcard : (Nat.card G).primeFactors.card = 3) :
    Nonempty (G ≃* alternatingGroup (Fin 5)) ∨
      Nonempty (G ≃* alternatingGroup (Fin 6)) ∨
      Nonempty (G ≃* ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)) ∨
      Nonempty (G ≃* ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 2 3)) ∨
      Nonempty (G ≃* ProjectiveSpecialLinearGroup (Fin 2) (ZMod 17)) ∨
      Nonempty (G ≃* ProjectiveSpecialLinearGroup (Fin 3) (ZMod 3)) ∨
      Nonempty (G ≃* ValidLieTypeIndex.Group
        ⟨LieTypeIndex.twistedA 2 ⟨3, 1, Nat.prime_three, Nat.one_pos⟩, by simp⟩) ∨
      Nonempty (G ≃* ValidLieTypeIndex.Group
        ⟨LieTypeIndex.twistedA 3 ⟨2, 1, Nat.prime_two, Nat.one_pos⟩, by simp⟩) := by
  obtain ⟨i, hi, ⟨e⟩⟩ := TauCeti.exists_cfsgIndex_not_isCyclicFamily_of_isNonabelianSimple G
  rw [(Nat.card_congr e.toEquiv).trans (CFSGIndex.natCard_group_eq_expectedOrder i)] at hcard
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩; have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 17) := ⟨by decide⟩; have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let psl := ProjectiveSpecialLinearGroup.zmodEquivValidLieTypeGroupA
  let pslG := _root_.Matrix.ProjectiveSpecialLinearGroup.pslGaloisEquivGroupA
  rcases CFSGIndex.primeFactors_card_eq_three_cases hi hcard with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨e⟩
  · exact Or.inr <| Or.inl ⟨e⟩
  · exact Or.inr <| Or.inr <| Or.inl ⟨e.trans (psl 1 7 _).symm⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨e.trans (pslG 1 2 3 (by decide) _).symm⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨e.trans (psl 1 17 _).symm⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨e.trans (psl 2 3 _).symm⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨e⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨e⟩

/-- **Suzuki's odd-Sylow-squarefree classification**: every finite nonabelian simple group whose
order is divisible neither by $16$ nor by $\ell^2$ for any odd prime $\ell$ is isomorphic to
$A_5$, $J_1$, or $\mathrm{PSL}_2(\mathbb{Z}/p\mathbb{Z})$ for some prime $p \ge 7$. -/
@[megatheorem_corollary]
theorem Group.IsNonabelianSimple.eq_alternating_five_or_j1_or_psl2_of_not_sixteen_dvd
    {G : Type*} [Group G] [Finite G] [Group.IsNonabelianSimple G]
    (h16 : ¬ 16 ∣ Nat.card G)
    (hodd : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ¬ ℓ ^ 2 ∣ Nat.card G) :
    Nonempty (G ≃* alternatingGroup (Fin 5)) ∨
      Nonempty (G ≃* TauCeti.SporadicName.J1.Group) ∨
      ∃ (p : ℕ) (_ : Fact p.Prime), 7 ≤ p ∧
        Nonempty (G ≃* ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) := by
  obtain ⟨i, hi, ⟨e⟩⟩ := TauCeti.exists_cfsgIndex_not_isCyclicFamily_of_isNonabelianSimple G
  rw [(Nat.card_congr e.toEquiv).trans (CFSGIndex.natCard_group_eq_expectedOrder i)] at h16 hodd
  rcases CFSGIndex.not_sixteen_dvd_and_forall_odd_sq_cases hi h16 hodd with
    rfl | rfl | ⟨p, hp, hp7, hi_eq⟩
  · exact Or.inl ⟨e⟩
  · exact Or.inr (Or.inl ⟨e⟩)
  · rw [hi_eq] at e; have : Fact p.Prime := ⟨hp⟩; exact Or.inr <| Or.inr ⟨p, ⟨hp⟩, hp7,
      ⟨e.trans (ProjectiveSpecialLinearGroup.zmodEquivValidLieTypeGroupA 1 p _).symm⟩⟩

/-- **Suzuki's $2^a p q r$ corollary**: every finite nonabelian simple group whose order has four
distinct prime divisors and is divisible neither by $16$ nor by $\ell^2$ for any odd prime $\ell$
is isomorphic to $\mathrm{PSL}_2(\mathbb{Z}/p\mathbb{Z})$ for some prime $p \ge 11$. -/
@[megatheorem_corollary]
theorem Group.IsNonabelianSimple.exists_psl2_prime_of_primeFactors_card_eq_four_of_not_sixteen_dvd
    {G : Type*} [Group G] [Finite G] [Group.IsNonabelianSimple G]
    (hcard : (Nat.card G).primeFactors.card = 4) (h16 : ¬ 16 ∣ Nat.card G)
    (hodd : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ¬ ℓ ^ 2 ∣ Nat.card G) :
    ∃ (p : ℕ) (_ : Fact p.Prime), 11 ≤ p ∧
      Nonempty (G ≃* ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) := by
  rcases eq_alternating_five_or_j1_or_psl2_of_not_sixteen_dvd h16 hodd with
    ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨p, hp, hp7, ⟨e⟩⟩
  · rw [Nat.card_congr e.toEquiv, alternatingGroup.primeFactors_card_fin_five] at hcard
    exact absurd hcard (by decide)
  · rw [Nat.card_congr e.toEquiv, CFSGIndex.natCard_group_eq_expectedOrder (.sporadic .J1),
      CFSGIndex.expectedOrder_sporadic, Group.IsNonabelianSimple.expectedOrder_J1_primeFactors_card]
      at hcard; exact absurd hcard (by decide)
  · refine ⟨p, hp, ?_, ⟨e⟩⟩
    have hp_prime := hp.out; by_contra hlt; interval_cases p
    · rw [Nat.card_congr e.toEquiv,
        ProjectiveSpecialLinearGroup.primeFactors_card_fin_two_zmod_seven] at hcard
      exact absurd hcard (by decide)
    all_goals exact absurd hp_prime (by decide)

end GroupLevelCorollaries

end
