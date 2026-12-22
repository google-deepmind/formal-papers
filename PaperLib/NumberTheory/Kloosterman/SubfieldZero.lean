module

public import PaperLib.NumberTheory.Kloosterman.BinaryKloosterman
import PaperLib.NumberTheory.Kloosterman.WeilBound.ExtensionIdentity
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Subfield Zeros of Binary Kloosterman Sums

This module proves the characterization of zeros of binary Kloosterman sums over proper field
extensions due to Lisoněk and Moisio (*Designs, Codes and Cryptography* 59 (2011), 223–230).
For a proper extension $E / K$ of finite fields of characteristic $2$ ($[E : K] > 1$) and a
nonzero element $a \in K^\times$, the completed binary Kloosterman sum
$\mathcal{K}_{|E|}(a)$ vanishes if and only if $[E : \mathbb{F}_2] = 4$ and $a = 1$. All
declarations are proved under standard Lean axioms.

## Main declarations

- `FiniteField.binaryDegree_eq_four_and_eq_one_of_binaryKloostermanSum_algebraMap_eq_zero`:
  if $1 < [E : K]$, $a \in K^\times$, and $\mathcal{K}_{|E|}(\iota_{K/E}(a)) = 0$, then
  $[E : \mathbb{F}_2] = 4$ and $a = 1$.
- `FiniteField.binaryKloostermanSum_one_of_binaryDegree_eq_four_ext`: conversely, for every
  finite field $E$ of characteristic $2$ with $[E : \mathbb{F}_2] = 4$, $\mathcal{K}_{16}(1) = 0$.
- `FiniteField.binaryKloostermanSum_algebraMap_eq_zero_iff`: complete equivalence
  $\mathcal{K}_{|E|}(\iota_{K/E}(a)) = 0 \iff [E : \mathbb{F}_2] = 4 \wedge a = 1$ for
  $1 < [E : K]$ and $a \in K^\times$.
- `FiniteField.binaryKloostermanSum_ne_zero_of_binaryDegree_ne_four_of_mem_proper_subfield`:
  nonvanishing of $\mathcal{K}_{|E|}(\iota_{K/E}(a))$ whenever $[E : \mathbb{F}_2] \neq 4$,
  $1 < [E : K]$, and $a \in K^\times$.
- `FiniteField.exists_ne_one_binaryKloostermanSum_eq_zero_of_binaryDegree_eq_two`,
  `FiniteField.exists_ne_one_binaryKloostermanSum_galoisField_two_two_eq_zero`: sharpness of
  $1 < [E : K]$ at $[E : K] = 1$ over any degree-$2$ characteristic-$2$ finite field (and
  concretely $\mathrm{GF}(2^2)$), where a nonzero element $a \neq 1$ satisfies
  $\mathcal{K}_4(a) = 0$.

## References

* Lucien Lapierre, Petr Lisonek, *Non-existence results for vectorial bent functions with Dillon
  exponent*, arXiv:2110.15585 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace FiniteField

/-! ### 1. Integer Lucas Sequences and Carlitz Reduction -/

private def lucasSeq (m q : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => m
  | n + 2 => m * lucasSeq m q (n + 1) - q * lucasSeq m q n

private lemma cast_lucasSeq_eq_pow_add_pow (m q : ℤ) {α β : ℂ} (hsum : α + β = m)
    (hmul : α * β = q) (n : ℕ) :
    (lucasSeq m q n : ℂ) = α ^ n + β ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp [lucasSeq]
      norm_num
    · simp [lucasSeq, hsum]
    · simp only [lucasSeq, Int.cast_sub, Int.cast_mul]
      rw [ih (n + 1) (by omega), ih n (by omega), ← hsum, ← hmul]
      ring

private lemma exists_quadratic_roots (s p : ℂ) :
    ∃ α β : ℂ, α + β = s ∧ α * β = p := by
  let f : Polynomial ℂ := Polynomial.X ^ 2 + Polynomial.C (-s) * Polynomial.X + Polynomial.C p
  have hf_deg : 0 < f.degree := by
    have hlt : (Polynomial.C (-s) * Polynomial.X + Polynomial.C p).degree <
        (Polynomial.X ^ 2 : Polynomial ℂ).degree := by
      rw [Polynomial.degree_X_pow]
      exact (Polynomial.degree_add_le _ _).trans_lt (max_lt
        ((Polynomial.degree_C_mul_X_le (-s)).trans_lt (by norm_num))
        (Polynomial.degree_C_le.trans_lt (by norm_num)))
    rw [show f = Polynomial.X ^ 2 + (Polynomial.C (-s) * Polynomial.X + Polynomial.C p) from
        add_assoc _ _ _,
      Polynomial.degree_add_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
    norm_num
  obtain ⟨α, hα⟩ := Complex.exists_root hf_deg
  refine ⟨α, s - α, by ring, ?_⟩
  simp only [Polynomial.IsRoot.def, f, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, map_neg, Polynomial.eval_neg] at hα
  linear_combination -hα

private lemma lucasSeq_mul (m q : ℤ) (r n : ℕ) :
    lucasSeq m q (r * n) = lucasSeq (lucasSeq m q r) (q ^ r) n := by
  obtain ⟨α, β, hsum, hmul⟩ := exists_quadratic_roots (m : ℂ) (q : ℂ)
  have hsum_r : α ^ r + β ^ r = (lucasSeq m q r : ℂ) :=
    (cast_lucasSeq_eq_pow_add_pow m q hsum hmul r).symm
  have hmul_r : α ^ r * β ^ r = ((q ^ r : ℤ) : ℂ) := by
    rw [← mul_pow, hmul, Int.cast_pow]
  apply Int.cast_injective (α := ℂ)
  rw [cast_lucasSeq_eq_pow_add_pow m q hsum hmul (r * n),
    cast_lucasSeq_eq_pow_add_pow (lucasSeq m q r) (q ^ r) hsum_r hmul_r n,
    pow_mul, pow_mul]

private lemma binaryKloostermanSum_algebraMap_eq_one_sub_lucasSeq {K E : Type*} [Field K]
    [Fintype K] [CharP K 2] [Field E] [Fintype E] [CharP E 2] [Algebra K E] {a : K}
    (ha : a ≠ 0) :
    binaryKloostermanSum E (algebraMap K E a) =
      1 - lucasSeq (1 - binaryKloostermanSum K a) ((2 : ℤ) ^ binaryDegree K)
        (Module.finrank K E) := by
  let _ := Classical.decEq K
  let _ := Classical.decEq E
  have hψ : binaryAddChar K ℂ ≠ 1 := binaryAddChar_ne_one (by norm_num : (2 : ℂ) ≠ 0)
  obtain ⟨α, β, hsum, hmul⟩ :=
    exists_quadratic_roots (-AddChar.kloostermanSum (binaryAddChar K ℂ) a 1) (Fintype.card K)
  have hm : α + β = ((1 - binaryKloostermanSum K a : ℤ) : ℂ) := by
    have hK := intCast_binaryKloostermanSum_eq_one_add_kloostermanSum K a
    push_cast
    linear_combination hsum + hK
  have hq : α * β = (((2 : ℤ) ^ binaryDegree K : ℤ) : ℂ) := by
    rw [hmul, card_eq_two_pow_binaryDegree]
    push_cast
    rfl
  have hcomp : (binaryAddChar K ℂ).compAddMonoidHom (Algebra.trace K E).toAddMonoidHom =
      binaryAddChar E ℂ := by
    ext x
    exact (binaryAddChar_comp_trace x).symm
  have ht_pos : 1 ≤ Module.finrank K E := Module.finrank_pos
  have hcarlitz := AddChar.kloostermanSum_comp_trace_eq_neg_pow_add_pow hψ ha one_ne_zero
    hsum hmul ht_pos (rfl : Module.finrank K E = Module.finrank K E)
  rw [hcomp, map_one] at hcarlitz
  apply Int.cast_injective (α := ℂ)
  rw [intCast_binaryKloostermanSum_eq_one_add_kloostermanSum, hcarlitz, Int.cast_sub,
    Int.cast_one, cast_lucasSeq_eq_pow_add_pow _ _ hm hq]
  ring

/-! ### 2. Divisibility and Congruence Elimination of Lucas Sequences -/

private lemma dvd_lucasSeq_odd (m q : ℤ) : ∀ j : ℕ, m ∣ lucasSeq m q (2 * j + 1)
  | 0 => by simp [lucasSeq]
  | j + 1 => by
    have hstep : lucasSeq m q (2 * (j + 1) + 1) =
        m * lucasSeq m q (2 * j + 2) - q * lucasSeq m q (2 * j + 1) := rfl
    rw [hstep]
    exact dvd_sub (dvd_mul_right m _) (dvd_mul_of_dvd_right (dvd_lucasSeq_odd m q j) q)

private lemma lucasSeq_neg_one_two_mod_eight :
    ∀ r : ℕ, 1 ≤ r →
      lucasSeq (-1) 2 (2 * r + 1) % 8 = 5 ∧ lucasSeq (-1) 2 (2 * r + 2) % 8 = 1
  | 0, hr => absurd hr (by omega)
  | 1, _ => by decide
  | r + 2, _ => by
    obtain ⟨ih1, ih2⟩ := lucasSeq_neg_one_two_mod_eight (r + 1) (by omega)
    have hs1 : lucasSeq (-1) 2 (2 * (r + 2) + 1) =
        (-1) * lucasSeq (-1) 2 (2 * (r + 1) + 2) - 2 * lucasSeq (-1) 2 (2 * (r + 1) + 1) := rfl
    have hs2 : lucasSeq (-1) 2 (2 * (r + 2) + 2) =
        (-1) * lucasSeq (-1) 2 (2 * (r + 2) + 1) - 2 * lucasSeq (-1) 2 (2 * (r + 1) + 2) := rfl
    omega

private lemma lucasSeq_two_pow_mod_four {m : ℤ} {k : ℕ} (hm : m % 4 = 1) (hk : 2 ≤ k) :
    ∀ e : ℕ, lucasSeq m ((2 : ℤ) ^ k) (2 ^ e) % 4 = 1
  | 0 => by simpa [lucasSeq] using hm
  | e + 1 => by
    have ih := lucasSeq_two_pow_mod_four hm hk e
    have hmul : 2 ^ (e + 1) = 2 ^ e * 2 := by ring
    rw [hmul, lucasSeq_mul]
    set s := lucasSeq m ((2 : ℤ) ^ k) (2 ^ e)
    set Q := ((2 : ℤ) ^ k) ^ 2 ^ e
    have hstep : lucasSeq s Q 2 = s * s - Q * 2 := by simp [lucasSeq]
    rw [hstep]
    have hQ2 : (4 : ℤ) ∣ Q * 2 := by
      have hpos : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by omega)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k * 2 ^ e by nlinarith)
      have hpow : Q = (2 : ℤ) ^ (k * 2 ^ e) := by
        dsimp only [Q]
        rw [← pow_mul]
      rw [hpow, hd, pow_add]
      exact ⟨(2 : ℤ) ^ d * 2, by ring⟩
    rcases hQ2 with ⟨c, hc⟩
    set q := s / 4
    have hs : s - (4 * q + 1) = 0 := by omega
    have hexp : s * s - Q * 2 = 4 * (4 * q ^ 2 + 2 * q - c) + 1 := by
      linear_combination (s + 4 * q + 1) * hs - hc
    rw [hexp]
    omega

private lemma lucasSeq_one_modEq_q (Q : ℤ) :
    ∀ n : ℕ, 1 ≤ n → lucasSeq 1 Q n ≡ 1 [ZMOD Q]
  | 0, hn => absurd hn (by omega)
  | 1, _ => by simp [lucasSeq, Int.ModEq.refl]
  | n + 2, _ => by
    have hstep : lucasSeq 1 Q (n + 2) = 1 * lucasSeq 1 Q (n + 1) - Q * lucasSeq 1 Q n := rfl
    rw [hstep, one_mul]
    have ih : lucasSeq 1 Q (n + 1) ≡ 1 [ZMOD Q] := lucasSeq_one_modEq_q Q (n + 1) (by omega)
    have hsub : lucasSeq 1 Q (n + 1) - Q * lucasSeq 1 Q n ≡ 1 - 0 [ZMOD Q] :=
      ih.sub (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right Q _))
    simpa using hsub

private lemma lucasSeq_one_modEq_sq (Q : ℤ) :
    ∀ n : ℕ, 2 ≤ n → lucasSeq 1 Q n ≡ 1 - (n : ℤ) * Q [ZMOD Q ^ 2]
  | 0, hn => absurd hn (by omega)
  | 1, hn => absurd hn (by omega)
  | 2, _ => by
    have h2 : lucasSeq 1 Q 2 = 1 - 2 * Q := by simp [lucasSeq]; ring
    rw [h2]
    push_cast
    exact Int.ModEq.refl _
  | n + 3, _ => by
    have ih := lucasSeq_one_modEq_sq Q (n + 2) (by omega)
    have hprev := lucasSeq_one_modEq_q Q (n + 1) (by omega)
    have hQdvd : Q ∣ lucasSeq 1 Q (n + 1) - 1 := Int.ModEq.dvd hprev.symm
    have hQ2dvd : Q ^ 2 ∣ Q * lucasSeq 1 Q (n + 1) - Q := by
      rcases hQdvd with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      linear_combination Q * hc
    have hQmod : Q * lucasSeq 1 Q (n + 1) ≡ Q [ZMOD Q ^ 2] :=
      (Int.modEq_iff_dvd.mpr (by
        rcases hQ2dvd with ⟨c, hc⟩
        exact ⟨-c, by linear_combination -hc⟩))
    have hstep : lucasSeq 1 Q (n + 3) =
        lucasSeq 1 Q (n + 2) - Q * lucasSeq 1 Q (n + 1) := by
      simp [lucasSeq]
    rw [hstep]
    have hcomb := ih.sub hQmod
    convert hcomb using 1
    push_cast
    ring

private lemma int_eq_one_or_neg_one_of_dvd_one {z : ℤ} (h : z ∣ 1) : z = 1 ∨ z = -1 := by
  have habs : z.natAbs ∣ 1 := Int.natAbs_dvd_natAbs.mpr h
  have habs1 : z.natAbs = 1 := Nat.eq_one_of_dvd_one habs
  omega

private lemma lucasSeq_mod_four_one_odd_ne_one {m' q' : ℤ} {u : ℕ} (hm' : m' % 4 = 1)
    (hq'_pos : 0 < q') (h2_q' : (2 : ℤ) ∣ q') (hu_odd : Odd u) (hu_gt : 1 < u) :
    lucasSeq m' q' u ≠ 1 := by
  intro h1
  rcases hu_odd with ⟨j, rfl⟩
  have hdvd : m' ∣ 1 := by
    rw [← h1]
    exact dvd_lucasSeq_odd m' q' j
  have hm'_unit : m' = 1 ∨ m' = -1 := int_eq_one_or_neg_one_of_dvd_one hdvd
  have hm'_one : m' = 1 := by omega
  rw [hm'_one] at h1
  have hmod_sq := lucasSeq_one_modEq_sq q' (2 * j + 1) (by omega)
  rw [h1] at hmod_sq
  have hq2_dvd : q' ^ 2 ∣ ((2 * j + 1 : ℕ) : ℤ) * q' := by
    rcases Int.ModEq.dvd hmod_sq with ⟨c, hc⟩
    refine ⟨-c, ?_⟩
    linear_combination -hc
  have hq'_ne : q' ≠ 0 := ne_of_gt hq'_pos
  have hq'_dvd : q' ∣ ((2 * j + 1 : ℕ) : ℤ) := by
    rcases hq2_dvd with ⟨c, hc⟩
    refine ⟨c, mul_right_cancel₀ hq'_ne ?_⟩
    linear_combination hc
  have h2_dvd_odd : (2 : ℤ) ∣ ((2 * j + 1 : ℕ) : ℤ) := dvd_trans h2_q' hq'_dvd
  omega

private lemma no_odd_factor_lucasSeq_eq_one {m : ℤ} {k e u : ℕ} (hk : 1 ≤ k)
    (hm_k1 : k = 1 → m = -1) (hm_k2 : 2 ≤ k → m % 4 = 1) (hu_odd : Odd u) (hu_gt : 1 < u) :
    lucasSeq m ((2 : ℤ) ^ k) (2 ^ e * u) ≠ 1 := by
  intro h1
  rw [lucasSeq_mul] at h1
  set m' := lucasSeq m ((2 : ℤ) ^ k) (2 ^ e)
  set q' := ((2 : ℤ) ^ k) ^ 2 ^ e
  rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
  · rcases e with _ | e
    · have hm1 : m = -1 := hm_k1 rfl
      subst hm1
      change lucasSeq (-1) 2 u = 1 at h1
      rcases hu_odd with ⟨r, rfl⟩
      have hr : 1 ≤ r := by omega
      have hmod := (lucasSeq_neg_one_two_mod_eight r hr).1
      rw [h1] at hmod
      omega
    · have hm1 : m = -1 := hm_k1 rfl
      subst hm1
      have hmul_e : 2 ^ (e + 1) = 2 * 2 ^ e := by ring
      have hm'_eq : m' = lucasSeq (-3) 4 (2 ^ e) := by
        dsimp only [m']
        rw [hmul_e, lucasSeq_mul]
        rfl
      have hm'_mod : m' % 4 = 1 := by
        rw [hm'_eq]
        exact lucasSeq_two_pow_mod_four (m := -3) (k := 2) (by decide) (by omega) e
      have hq'_pos : 0 < q' := by dsimp only [q']; positivity
      have h2_q' : (2 : ℤ) ∣ q' := by
        dsimp only [q']
        rw [pow_one]
        exact dvd_pow_self 2 (by positivity)
      exact lucasSeq_mod_four_one_odd_ne_one hm'_mod hq'_pos h2_q' hu_odd hu_gt h1
  · have hm'_mod : m' % 4 = 1 := lucasSeq_two_pow_mod_four (hm_k2 hk2) hk2 e
    have hq'_pos : 0 < q' := by dsimp only [q']; positivity
    have h2_q' : (2 : ℤ) ∣ q' := by
      dsimp only [q']
      rw [← pow_mul]
      have hpos : 1 ≤ k * 2 ^ e := Nat.mul_pos (by omega) (Nat.one_le_pow e 2 (by omega))
      exact dvd_pow_self 2 (by omega)
    exact lucasSeq_mod_four_one_odd_ne_one hm'_mod hq'_pos h2_q' hu_odd hu_gt h1

private lemma sq_sub_one_eq_two_pow {s : ℤ} {n : ℕ} (hn : 2 ≤ n)
    (hs : s ^ 2 - (2 : ℤ) ^ n = 1) :
    |s| = 3 ∧ n = 3 := by
  have hsq : |s| ^ 2 = (2 : ℤ) ^ n + 1 := by
    rw [sq_abs]
    linarith
  have habs_ge : 3 ≤ |s| := by
    have hge5 : (5 : ℤ) ≤ |s| ^ 2 := by
      have h4 : (4 : ℤ) ≤ (2 : ℤ) ^ n := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
        rw [pow_add]
        have hd : (1 : ℤ) ≤ (2 : ℤ) ^ d := one_le_pow₀ (by norm_num)
        linarith
      linarith
    nlinarith [abs_nonneg s]
  let a₁ : ℕ := (|s| - 1).toNat
  let a₂ : ℕ := (|s| + 1).toNat
  have ha₁_cast : (a₁ : ℤ) = |s| - 1 := Int.toNat_of_nonneg (by omega)
  have ha₂_cast : (a₂ : ℤ) = |s| + 1 := Int.toNat_of_nonneg (by omega)
  have hprod_int : (a₁ : ℤ) * (a₂ : ℤ) = (2 : ℤ) ^ n := by
    rw [ha₁_cast, ha₂_cast]
    linear_combination hsq
  have hprod : a₁ * a₂ = 2 ^ n := by exact_mod_cast hprod_int
  have hdiff : a₂ - a₁ = 2 := by omega
  have hdvd₁ : a₁ ∣ 2 ^ n := ⟨a₂, hprod.symm⟩
  have hdvd₂ : a₂ ∣ 2 ^ n := ⟨a₁, by rw [mul_comm, hprod]⟩
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd₁
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd₂
  have hij_lt : i < j := by
    have hlt : a₁ < a₂ := by omega
    rw [hi, hj] at hlt
    exact (Nat.pow_lt_pow_iff_right (by omega)).mp hlt
  have hi_eq : i = 1 := by
    rcases i with _ | _ | i
    · rw [pow_zero] at hi
      have ha₂_eq : a₂ = 3 := by omega
      rw [ha₂_eq] at hj
      have hodd : ¬ 2 ∣ 2 ^ j := by
        rw [← hj]
        decide
      have hj_pos : 1 ≤ j := by omega
      exact absurd (dvd_pow_self 2 (by omega : j ≠ 0)) hodd
    · rfl
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij_lt
      have hdiv4 : 4 ∣ 2 ^ (i + 2 + 1 + d) - 2 ^ (i + 2) := by
        have h1 : 4 ∣ 2 ^ (i + 2 + 1 + d) := ⟨2 ^ (i + 1 + d), by ring⟩
        have h2 : 4 ∣ 2 ^ (i + 2) := ⟨2 ^ i, by ring⟩
        exact Nat.dvd_sub h1 h2
      rw [← hj, ← hi, hdiff] at hdiv4
      omega
  subst hi_eq
  have ha₁_val : a₁ = 2 := by simpa using hi
  have ha₂_val : a₂ = 4 := by omega
  have hpow8 : 2 ^ n = 8 := by nlinarith
  have hn3 : n = 3 := Nat.pow_right_injective (by omega : 1 < 2) (by simpa using hpow8)
  exact ⟨by omega, hn3⟩

private lemma eq_one_of_binaryDegree_eq_one {K : Type*} [Field K] [Finite K] [CharP K 2]
    (hk : binaryDegree K = 1) {a : K} (ha : a ≠ 0) :
    a = 1 := by
  let _ := Fintype.ofFinite K
  have hcard : Fintype.card K = 2 := by
    rw [card_eq_two_pow_binaryDegree, hk]
    norm_num
  let _ := Classical.decEq K
  have hcard_u : Fintype.card Kˣ = 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_units, Nat.card_eq_fintype_card, hcard]
  have hsub : Subsingleton Kˣ := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have hu : Units.mk0 a ha = 1 := Subsingleton.elim _ _
  exact congrArg Units.val hu

/-! ### 3. Main Characterization of Subfield Zeros -/

/-- **Lisoněk–Moisio Subfield Zero Theorem**: for a proper extension $E / K$ of finite fields of
characteristic $2$ ($1 < [E : K]$) and any nonzero $a \in K^\times$, if the binary Kloosterman
sum $\mathcal{K}_{|E|}(\iota_{K/E}(a))$ vanishes, then $[E : \mathbb{F}_2] = 4$ and $a = 1$. -/
theorem binaryDegree_eq_four_and_eq_one_of_binaryKloostermanSum_algebraMap_eq_zero
    {K E : Type*} [Field K] [CharP K 2] [Field E] [Fintype E] [CharP E 2]
    [Algebra K E] (ht : 1 < Module.finrank K E) {a : K} (ha : a ≠ 0)
    (hzero : binaryKloostermanSum E (algebraMap K E a) = 0) :
    binaryDegree E = 4 ∧ a = 1 := by
  have _ : Finite K := Finite.of_injective (algebraMap K E) (algebraMap K E).injective
  let _ : Fintype K := Fintype.ofFinite K
  set k := binaryDegree K
  set t := Module.finrank K E
  set m : ℤ := 1 - binaryKloostermanSum K a
  have hk_pos : 1 ≤ k := binaryDegree_pos K
  have hlucas : lucasSeq m ((2 : ℤ) ^ k) t = 1 := by
    have hbridge := binaryKloostermanSum_algebraMap_eq_one_sub_lucasSeq (E := E) ha
    rw [hzero] at hbridge
    dsimp only [m, k, t]
    linarith
  have hm_k1 : k = 1 → m = -1 := by
    intro hk1
    have ha1 : a = 1 := eq_one_of_binaryDegree_eq_one hk1 ha
    subst ha1
    let _ := ZMod.algebra K 2
    have hbij : Function.Bijective (algebraMap (ZMod 2) K) := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨FaithfulSMul.algebraMap_injective (ZMod 2) K, ?_⟩
      rw [ZMod.card, card_eq_two_pow_binaryDegree]
      change 2 = 2 ^ k
      rw [hk1, pow_one]
    let e : ZMod 2 ≃+* K := RingEquiv.ofBijective (algebraMap (ZMod 2) K) hbij
    have hK2 : binaryKloostermanSum K 1 = 2 := by
      have he1 : e 1 = 1 := map_one e
      rw [← he1, binaryKloostermanSum_ringEquiv e 1, binaryKloostermanSum_zmod_two_one]
    dsimp only [m]
    omega
  have hm_k2 : 2 ≤ k → m % 4 = 1 := by
    intro hk2
    rcases four_dvd_binaryKloostermanSum hk2 ha with ⟨c, hc⟩
    dsimp only [m]
    rw [hc]
    omega
  obtain ⟨e, u, hu_odd, ht_eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : t ≠ 0)
  have hu_one : u = 1 := by
    by_contra hu_ne
    have hu_gt : 1 < u := by
      rcases hu_odd with ⟨j, rfl⟩
      omega
    rw [ht_eq] at hlucas
    exact no_odd_factor_lucasSeq_eq_one hk_pos hm_k1 hm_k2 hu_odd hu_gt hlucas
  subst hu_one
  rw [mul_one] at ht_eq
  have he_pos : 1 ≤ e := by
    rcases e with _ | e
    · simp at ht_eq; omega
    · omega
  set r := 2 ^ (e - 1)
  have hr_pos : 1 ≤ r := Nat.one_le_pow (e - 1) 2 (by omega)
  have ht_2r : t = r * 2 := by
    dsimp only [r]
    rw [← pow_succ, Nat.sub_add_cancel he_pos, ht_eq]
  rw [ht_2r, lucasSeq_mul] at hlucas
  set s := lucasSeq m ((2 : ℤ) ^ k) r
  have hstep : lucasSeq s (((2 : ℤ) ^ k) ^ r) 2 = s ^ 2 - (2 : ℤ) ^ (k * r + 1) := by
    simp only [lucasSeq, ← pow_mul, pow_succ]
    ring
  rw [hstep] at hlucas
  have hkr_ge : 2 ≤ k * r + 1 := by
    have hkr_pos : 1 ≤ k * r := Nat.mul_pos hk_pos hr_pos
    omega
  obtain ⟨hs_abs, hkr_eq⟩ := sq_sub_one_eq_two_pow hkr_ge hlucas
  have hkr : k * r = 2 := by omega
  have hdegE : binaryDegree E = 4 := by
    rw [binaryDegree_eq_mul_finrank K E]
    change k * t = 4
    rw [ht_2r, ← mul_assoc, hkr]
    norm_num
  refine ⟨hdegE, ?_⟩
  rcases (by omega : k = 1 ∨ 2 ≤ k) with hk1 | hk2
  · exact eq_one_of_binaryDegree_eq_one hk1 ha
  · have hk_eq2 : k = 2 := by nlinarith
    have hr_eq1 : r = 1 := by nlinarith
    have hs_eq_m : s = m := by simp [s, hr_eq1, lucasSeq]
    rw [hs_eq_m] at hs_abs
    have hm_mod : m % 4 = 1 := hm_k2 hk2
    have hm_or : m = 3 ∨ m = -3 := abs_eq (by norm_num) |>.mp hs_abs
    have hm_val : m = -3 := by omega
    have hK_val : binaryKloostermanSum K a = 4 := by
      dsimp only [m] at hm_val
      omega
    by_contra ha1
    have hK0 := binaryKloostermanSum_eq_zero_of_binaryDegree_eq_two hk_eq2 ha ha1
    omega

/-- Over every finite field $E$ of characteristic $2$ with $[E : \mathbb{F}_2] = 4$ ($|E| = 16$),
the element $1 \in E^\times$ is a binary Kloosterman zero: $\mathcal{K}_{16}(1) = 0$. -/
theorem binaryKloostermanSum_one_of_binaryDegree_eq_four_ext {E : Type*} [Field E] [Fintype E]
    [CharP E 2] (hE : binaryDegree E = 4) :
    binaryKloostermanSum E 1 = 0 := by
  let _ := ZMod.algebra E 2
  have hfin : Module.finrank (ZMod 2) E = 4 := by
    rwa [← binaryDegree_eq_finrank]
  have hbridge := binaryKloostermanSum_algebraMap_eq_one_sub_lucasSeq (K := ZMod 2) (E := E)
    (one_ne_zero : (1 : ZMod 2) ≠ 0)
  rw [map_one, hfin, binaryKloostermanSum_zmod_two_one, binaryDegree_zmod_two] at hbridge
  rw [hbridge]
  decide

/-- Complete equivalence for subfield zeros of binary Kloosterman sums in proper extensions:
for $1 < [E : K]$ and $a \in K^\times$, $\mathcal{K}_{|E|}(\iota_{K/E}(a)) = 0$ if and only if
$[E : \mathbb{F}_2] = 4$ and $a = 1$. -/
theorem binaryKloostermanSum_algebraMap_eq_zero_iff {K E : Type*} [Field K] [CharP K 2]
    [Field E] [Fintype E] [CharP E 2] [Algebra K E] (ht : 1 < Module.finrank K E)
    {a : K} (ha : a ≠ 0) :
    binaryKloostermanSum E (algebraMap K E a) = 0 ↔ binaryDegree E = 4 ∧ a = 1 := by
  refine ⟨binaryDegree_eq_four_and_eq_one_of_binaryKloostermanSum_algebraMap_eq_zero ht ha, ?_⟩
  rintro ⟨hE, rfl⟩
  rw [map_one]
  exact binaryKloostermanSum_one_of_binaryDegree_eq_four_ext hE

/-- For any finite field $E$ of characteristic $2$ with $[E : \mathbb{F}_2] \neq 4$, no nonzero
element coming from a proper subfield $K \subsetneq E$ can be a zero of the binary Kloosterman
sum over $E$. -/
theorem binaryKloostermanSum_ne_zero_of_binaryDegree_ne_four_of_mem_proper_subfield
    {K E : Type*} [Field K] [CharP K 2] [Field E] [Fintype E] [CharP E 2]
    [Algebra K E] (hE : binaryDegree E ≠ 4) (ht : 1 < Module.finrank K E) {a : K} (ha : a ≠ 0) :
    binaryKloostermanSum E (algebraMap K E a) ≠ 0 := by
  intro hzero
  exact hE
    (binaryDegree_eq_four_and_eq_one_of_binaryKloostermanSum_algebraMap_eq_zero ht ha hzero).1

/-- Sharpness of the proper-extension hypothesis $1 < [E : K]$: at $[E : K] = 1$ over any finite
field $F$ of characteristic $2$ with $[F : \mathbb{F}_2] = 2$ (where $[F : \mathbb{F}_2] \neq 4$
and $[F : F] = 1$), there exists $a \in F^\times$ with $a \neq 1$ and $\mathcal{K}_4(a) = 0$. -/
theorem exists_ne_one_binaryKloostermanSum_eq_zero_of_binaryDegree_eq_two {F : Type*} [Field F]
    [Fintype F] [CharP F 2] (hF : binaryDegree F = 2) :
    ∃ a : F, a ≠ 0 ∧ a ≠ 1 ∧ binaryKloostermanSum F a = 0 := by
  have hcard : Fintype.card F = 4 := by
    rw [card_eq_two_pow_binaryDegree, hF]
    norm_num
  let _ := Classical.decEq F
  have hpair_card : ({0, 1} : Finset F).card ≤ 2 := Finset.card_le_two
  have hsub_lt : ({0, 1} : Finset F) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, fun heq ↦ ?_⟩
    have h4 : ({0, 1} : Finset F).card = 4 := by
      rw [heq, Finset.card_univ, hcard]
    omega
  obtain ⟨a, _, ha_not⟩ := Finset.exists_of_ssubset hsub_lt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha_not
  exact ⟨a, ha_not.1, ha_not.2,
    binaryKloostermanSum_eq_zero_of_binaryDegree_eq_two hF ha_not.1 ha_not.2⟩

/-- Concrete sharpness witness over $\mathrm{GF}(2^2)$ at $[E : K] = 1$: equipping
$\mathrm{GF}(2^2)$ with `Fintype.ofFinite`, there exists $a \in \mathrm{GF}(2^2)$ with
$a \neq 0$, $a \neq 1$, and $\mathcal{K}_4(a) = 0$. -/
theorem exists_ne_one_binaryKloostermanSum_galoisField_two_two_eq_zero :
    ∃ a : GaloisField 2 2, a ≠ 0 ∧ a ≠ 1 ∧
      @binaryKloostermanSum (GaloisField 2 2) _ (Fintype.ofFinite (GaloisField 2 2)) _ a = 0 := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  let _ : Fact (0 < 2) := ⟨by omega⟩
  exact exists_ne_one_binaryKloostermanSum_eq_zero_of_binaryDegree_eq_two binaryDegree_galoisField

end FiniteField
