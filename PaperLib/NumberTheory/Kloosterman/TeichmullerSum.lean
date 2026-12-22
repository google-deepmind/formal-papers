module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.WittVector.Teichmuller

import Mathlib.Algebra.CharP.Two
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Teichmüller Sum Decompositions and 2-Adic Divisibility in Characteristic Two

Over a commutative ring $R$ of characteristic $2$, the ring of $2$-typical Witt vectors
$W(R) = \mathrm{WittVector}\ 2\ R$ lifts characteristic-$2$ arithmetic to characteristic $0$
via the multiplicative Teichmüller representative $\tau : R \to W(R)$. While $\tau$ is
multiplicative, its failure to be additive is governed by the Witt addition polynomials.

This module establishes explicit formulas for the first three Witt components ($k = 0, 1, 2$)
of $X + \tau(a)$ and of finite sums $\sum_{i=0}^{n-1} \tau(f_i)$ over any commutative
$\mathbb{F}_2$-algebra, proves $2$-adic divisibility criteria in $W(F)$ over finite fields $F$
of characteristic $2$ (together with faithful integer divisibility transfer between
$\mathbb{Z}$ and $W(F)$), and derives the modulo-$8$ and modulo-$4$ Teichmüller sum
decompositions expressing $\tau\!\left(\sum_i f_i\right)$ in terms of $\sum_i \tau(f_i)$ and
elementary symmetric correction lifts of order $2$ and $4$. All results are proved under
standard Lean axioms.

## Main declarations

* `WittVector.two_pow_dvd_of_coeff_eq_zero`: over a finite field `F` of characteristic `2`, if
  `w.coeff k = 0` for all `k < n`, then `(2 : WittVector 2 F) ^ n ∣ w`.
* `WittVector.two_pow_dvd_intCast_iff`: over any nontrivial commutative ring `F` of
  characteristic `2`, `(2 : WittVector 2 F) ^ n ∣ (z : WittVector 2 F) ↔ (2 : ℤ) ^ n ∣ z`.
* `WittVector.add_teichmuller_coeff_zero`, `WittVector.add_teichmuller_coeff_one`,
  `WittVector.add_teichmuller_coeff_two`: explicit Witt components `0`, `1`, `2` of
  `X + WittVector.teichmuller 2 a` in characteristic `2`.
* `WittVector.four_mul_sub_four_mul_teichmuller_dvd_eight`,
  `WittVector.four_mul_sum_teichmuller_sub_four_mul_teichmuller_sum_dvd_eight`: modulo-$8$
  congruences between `4 * w` and `4 * WittVector.teichmuller 2 (w.coeff 0)` and for finite
  sums.
* `WittVector.sum_teichmuller_coeffs`: Witt components `0`, `1`, `2` of
  `∑ i : Fin n, WittVector.teichmuller 2 (f i)` in characteristic `2`.
* `WittVector.teichmuller_sum_decomp_mod_eight`, `WittVector.teichmuller_sum_decomp_mod_four`:
  modulo-$8$ and modulo-$4$ decompositions of `WittVector.teichmuller 2 (∑ i : Fin n, f i)`.
* `WittVector.teichmuller_sum_ones_zmod_two_sharpness`: concrete sharpness verification over
  `ZMod 2` demonstrating that both the order-$2$ and order-$4$ Teichmüller correction terms are
  nonzero and essential.

## References

* Lucien Lapierre, Petr Lisonek, *Non-existence results for vectorial bent functions with Dillon
  exponent*, arXiv:2110.15585 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace WittVector

/-! ### 1. 2-Adic Divisibility in `WittVector 2 F` -/

/-- Over a finite field `F` of characteristic `2`, a $2$-typical Witt vector `w` whose first `n`
Witt components vanish is divisible by `2 ^ n` in `WittVector 2 F`. -/
theorem two_pow_dvd_of_coeff_eq_zero {F : Type*} [Field F] [Finite F] [CharP F 2] :
    ∀ (n : ℕ) (w : WittVector 2 F), (∀ k < n, w.coeff k = 0) → (2 : WittVector 2 F) ^ n ∣ w
  | 0, w, _ => by simp
  | n + 1, w, hw => by
    have hsurj : Function.Surjective (fun x : F ↦ x ^ 2) :=
      Finite.surjective_of_injective (frobenius_inj F 2)
    choose invSq hinvSq using hsurj
    let w' : WittVector 2 F := WittVector.mk 2 fun i ↦ invSq (w.coeff (i + 1))
    have hw_eq : w = (2 : WittVector 2 F) * w' := by
      rw [mul_comm]
      ext i
      rcases i with _ | i
      · have h0 : (w' * (2 : ℕ)).coeff 0 = 0 := WittVector.mul_charP_coeff_zero w'
        simpa [hw 0 (Nat.zero_lt_succ n)] using h0.symm
      · have hs : (w' * (2 : ℕ)).coeff (i + 1) = w'.coeff i ^ 2 :=
          WittVector.mul_charP_coeff_succ w' i
        simpa [w', hinvSq (w.coeff (i + 1))] using hs.symm
    have hw' : ∀ k < n, w'.coeff k = 0 := by
      intro k hk
      have hsq0 : w'.coeff k ^ 2 = 0 := by
        simpa [w', hinvSq] using hw (k + 1) (Nat.succ_lt_succ hk)
      exact sq_eq_zero_iff.mp hsq0
    obtain ⟨q, hq⟩ := two_pow_dvd_of_coeff_eq_zero n w' hw'
    refine ⟨q, ?_⟩
    rw [hw_eq, hq, pow_succ', mul_assoc]

/-- Over any nontrivial commutative ring `F` of characteristic `2`, an integer cast
`(z : WittVector 2 F)` is divisible by `2 ^ n` in `WittVector 2 F` if and only if `2 ^ n ∣ z`
in `ℤ`. -/
theorem two_pow_dvd_intCast_iff {F : Type*} [CommRing F] [Nontrivial F] [CharP F 2]
    (n : ℕ) (z : ℤ) :
    (2 : WittVector 2 F) ^ n ∣ (z : WittVector 2 F) ↔ (2 : ℤ) ^ n ∣ z := by
  constructor
  · intro hdvd
    by_contra hndvd
    set q := z / (2 : ℤ) ^ n
    set r := z % (2 : ℤ) ^ n
    have hpos : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
    have hr_nonneg : 0 ≤ r := Int.emod_nonneg z hpos.ne'
    have hr_lt : r < (2 : ℤ) ^ n := Int.emod_lt_of_pos z hpos
    have hr_ne : r ≠ 0 := fun hr0 ↦ hndvd (Int.dvd_of_emod_eq_zero hr0)
    have hr_eq :
        (r : WittVector 2 F) = (z : WittVector 2 F) - (2 : WittVector 2 F) ^ n * q := by
      have hdiv : r = z - (2 : ℤ) ^ n * q := by
        have h := Int.mul_ediv_add_emod z ((2 : ℤ) ^ n)
        dsimp only [q, r]
        linarith
      rw [hdiv]
      push_cast
      ring
    have hdvd_r : (2 : WittVector 2 F) ^ n ∣ (r : WittVector 2 F) := by
      rw [hr_eq]
      exact dvd_sub hdvd (dvd_mul_right _ _)
    obtain ⟨w, hw⟩ := hdvd_r
    have hcoeff_zero : ∀ k < n, (r : WittVector 2 F).coeff k = 0 := by
      intro k hk
      rw [hw, mul_comm]
      simpa using WittVector.mul_pow_charP_coeff_zero w hk
    obtain ⟨m, hm_eq⟩ := Int.eq_ofNat_of_zero_le hr_nonneg
    have hm_pos : 0 < m := by omega
    have hm_lt : m < 2 ^ n := by exact_mod_cast (hm_eq ▸ hr_lt)
    have hex_odd : ∀ x : ℕ, 0 < x → ∃ k u : ℕ, ¬ 2 ∣ u ∧ x = u * 2 ^ k := by
      intro x
      induction x using Nat.strong_induction_on with
      | ind x ih =>
        intro hx
        by_cases h2 : 2 ∣ x
        · obtain ⟨y, rfl⟩ := h2
          have hy_pos : 0 < y := by omega
          obtain ⟨k, u, hu_odd, rfl⟩ := ih y (by omega) hy_pos
          exact ⟨k + 1, u, hu_odd, by ring⟩
        · exact ⟨0, x, h2, by ring⟩
    obtain ⟨k, u, hu_odd, hm_decomp⟩ := hex_odd m hm_pos
    have hk_lt : k < n := by
      by_contra hk_ge
      rw [not_lt] at hk_ge
      have hpow_le : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk_ge
      have hu_pos : 1 ≤ u := Nat.pos_of_ne_zero (fun hu0 ↦ hu_odd (hu0 ▸ dvd_zero 2))
      nlinarith
    have hu_coeff0 : (u : WittVector 2 F).coeff 0 = (1 : F) := by
      have hconst : (u : WittVector 2 F).coeff 0 = (u : F) := by
        have h := map_natCast (WittVector.constantCoeff (p := 2) (R := F)) u
        rwa [WittVector.constantCoeff_apply] at h
      rw [hconst]
      rcases Nat.even_or_odd u with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact (hu_odd ⟨t, by ring⟩).elim
      · push_cast
        have h2F : (2 : F) = 0 := CharP.cast_eq_zero F 2
        rw [h2F, zero_mul, zero_add]
    have hm_coeff_k : (m : WittVector 2 F).coeff k = (1 : F) := by
      rw [hm_decomp]
      push_cast
      have hs :
          ((u : WittVector 2 F) * ((2 : ℕ) : WittVector 2 F) ^ k).coeff (0 + k) =
            ((u : WittVector 2 F).coeff 0) ^ (2 ^ k) :=
        WittVector.mul_pow_charP_coeff_succ (u : WittVector 2 F)
      rw [zero_add, Nat.cast_ofNat] at hs
      rw [hs, hu_coeff0, one_pow]
    have hr_coeff_k : (r : WittVector 2 F).coeff k = 0 := hcoeff_zero k hk_lt
    rw [hm_eq] at hr_coeff_k
    push_cast at hr_coeff_k
    rw [hm_coeff_k] at hr_coeff_k
    exact one_ne_zero hr_coeff_k
  · rintro ⟨q, rfl⟩
    push_cast
    exact dvd_mul_right _ _

/-! ### 2. Teichmüller Addition & Sum Coefficients in Characteristic 2 -/

private lemma add_teichmuller_coeffs_aux {F : Type*} [CommRing F] [CharP F 2]
    (X : WittVector 2 F) (a : F) :
    (X + WittVector.teichmuller 2 a).coeff 0 = X.coeff 0 + a ∧
    (X + WittVector.teichmuller 2 a).coeff 1 = X.coeff 1 + X.coeff 0 * a ∧
    (X + WittVector.teichmuller 2 a).coeff 2 =
      X.coeff 2 + X.coeff 0 ^ 3 * a + X.coeff 0 * a ^ 3 + X.coeff 0 * X.coeff 1 * a := by
  let P := MvPolynomial (Fin 4) ℤ
  let v : Fin 4 → P := MvPolynomial.X
  let Xp : WittVector 2 P := WittVector.mk 2 fun n ↦
    if n = 0 then v 0 else if n = 1 then v 1 else if n = 2 then v 2 else 0
  let Yp : WittVector 2 P := WittVector.teichmuller 2 (v 3)
  let Sp : WittVector 2 P := Xp + Yp
  have hghost : ∀ n, WittVector.ghostComponent n Sp =
      WittVector.ghostComponent n Xp + WittVector.ghostComponent n Yp :=
    fun n ↦ (WittVector.ghostComponent n).map_add Xp Yp
  have hc0 : Sp.coeff 0 = v 0 + v 3 := by
    have h0 := hghost 0
    rw [WittVector.ghostComponent_apply, wittPolynomial_eq_sum_C_mul_X_pow,
      Finset.sum_range_one] at h0
    rw [WittVector.ghostComponent_apply, wittPolynomial_eq_sum_C_mul_X_pow,
      Finset.sum_range_one] at h0
    rw [WittVector.ghostComponent_teichmuller] at h0
    simpa [Xp, Yp, v] using h0
  have hc1 : Sp.coeff 1 = v 1 - v 0 * v 3 := by
    have h1 := hghost 1
    have hW1 : wittPolynomial 2 ℤ 1 = MvPolynomial.X 0 ^ 2 + 2 * MvPolynomial.X 1 := by
      rw [wittPolynomial_eq_sum_C_mul_X_pow, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num
    rw [WittVector.ghostComponent_apply, WittVector.ghostComponent_apply, hW1,
      WittVector.ghostComponent_teichmuller] at h1
    simp only [map_add, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_ofNat,
      show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, Xp] at h1
    rw [hc0] at h1
    have hmul : (2 : P) * Sp.coeff 1 = (2 : P) * (v 1 - v 0 * v 3) := by
      linear_combination h1
    exact mul_left_cancel₀ (by norm_num) hmul
  have hc2 : Sp.coeff 2 = v 2 - v 0 ^ 3 * v 3 - 2 * v 0 ^ 2 * v 3 ^ 2 - v 0 * v 3 ^ 3 +
      v 0 * v 1 * v 3 := by
    have h2 := hghost 2
    have hW2 : wittPolynomial 2 ℤ 2 =
        MvPolynomial.X 0 ^ 4 + 2 * MvPolynomial.X 1 ^ 2 + 4 * MvPolynomial.X 2 := by
      rw [wittPolynomial_eq_sum_C_mul_X_pow, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
      norm_num
    rw [WittVector.ghostComponent_apply, WittVector.ghostComponent_apply, hW2,
      WittVector.ghostComponent_teichmuller] at h2
    simp only [map_add, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_ofNat,
      show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
      ↓reduceIte, Xp] at h2
    rw [hc0, hc1] at h2
    have hmul : (4 : P) * Sp.coeff 2 =
        (4 : P) * (v 2 - v 0 ^ 3 * v 3 - 2 * v 0 ^ 2 * v 3 ^ 2 - v 0 * v 3 ^ 3 +
          v 0 * v 1 * v 3) := by
      linear_combination h2
    exact mul_left_cancel₀ (by norm_num) hmul
  let valF : Fin 4 → F := fun i ↦
    match i with
    | 0 => X.coeff 0
    | 1 => X.coeff 1
    | 2 => X.coeff 2
    | 3 => a
  let evalF : P →+* F := (MvPolynomial.aeval valF).toRingHom
  let X3 : WittVector 2 F := WittVector.map evalF Xp
  have heval_v0 : evalF (v 0) = X.coeff 0 := MvPolynomial.aeval_X valF 0
  have heval_v1 : evalF (v 1) = X.coeff 1 := MvPolynomial.aeval_X valF 1
  have heval_v2 : evalF (v 2) = X.coeff 2 := MvPolynomial.aeval_X valF 2
  have heval_v3 : evalF (v 3) = a := MvPolynomial.aeval_X valF 3
  have hX3 : ∀ j < 3, X3.coeff j = X.coeff j := by
    intro j hj
    rw [WittVector.map_coeff]
    rcases j with _ | _ | _ | j
    · simpa [Xp] using heval_v0
    · simpa [Xp] using heval_v1
    · simpa [Xp] using heval_v2
    · omega
  have htr_eq : WittVector.truncate 3 X = WittVector.truncate 3 X3 := by
    ext i
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact (hX3 i.val i.isLt).symm
  have hmap_Yp : WittVector.map evalF Yp = WittVector.teichmuller 2 a := by
    dsimp [Yp]
    rw [WittVector.map_teichmuller, heval_v3]
  have hmap_Xp : X3 + WittVector.teichmuller 2 a = WittVector.map evalF Sp := by
    rw [← hmap_Yp, ← (WittVector.map evalF).map_add]
  have hcoeff_eq : ∀ (k : ℕ) (hk : k < 3),
      (X + WittVector.teichmuller 2 a).coeff k = evalF (Sp.coeff k) := by
    intro k hk
    let ik : Fin 3 := ⟨k, hk⟩
    calc (X + WittVector.teichmuller 2 a).coeff k
        = (WittVector.truncate 3 (X + WittVector.teichmuller 2 a)).coeff ik :=
          (WittVector.coeff_truncate _ ik).symm
      _ = (WittVector.truncate 3 X +
            WittVector.truncate 3 (WittVector.teichmuller 2 a)).coeff ik := by
          rw [map_add]
      _ = (WittVector.truncate 3 X3 +
            WittVector.truncate 3 (WittVector.teichmuller 2 a)).coeff ik := by
          rw [htr_eq]
      _ = (WittVector.truncate 3 (X3 + WittVector.teichmuller 2 a)).coeff ik := by
          rw [← map_add]
      _ = (X3 + WittVector.teichmuller 2 a).coeff k := WittVector.coeff_truncate _ ik
      _ = (WittVector.map evalF Sp).coeff k := by rw [hmap_Xp]
      _ = evalF (Sp.coeff k) := WittVector.map_coeff evalF Sp k
  have h2F : (2 : F) = 0 := CharP.cast_eq_zero F 2
  refine ⟨?_, ?_, ?_⟩
  · rw [hcoeff_eq 0 (by norm_num), hc0, map_add, heval_v0, heval_v3]
  · rw [hcoeff_eq 1 (by norm_num), hc1, map_sub, map_mul, heval_v1, heval_v0, heval_v3,
      sub_eq_add_neg, CharTwo.neg_eq]
  · rw [hcoeff_eq 2 (by norm_num), hc2]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, heval_v0, heval_v1, heval_v2,
      heval_v3]
    rw [h2F, zero_mul, zero_mul, sub_zero, sub_eq_add_neg, CharTwo.neg_eq,
      sub_eq_add_neg, CharTwo.neg_eq]

/-- Zeroth Witt component of `X + WittVector.teichmuller 2 a` in characteristic `2`. -/
theorem add_teichmuller_coeff_zero {F : Type*} [CommRing F] [CharP F 2]
    (X : WittVector 2 F) (a : F) :
    (X + WittVector.teichmuller 2 a).coeff 0 = X.coeff 0 + a :=
  (add_teichmuller_coeffs_aux X a).1

/-- First Witt component of `X + WittVector.teichmuller 2 a` in characteristic `2`. -/
theorem add_teichmuller_coeff_one {F : Type*} [CommRing F] [CharP F 2]
    (X : WittVector 2 F) (a : F) :
    (X + WittVector.teichmuller 2 a).coeff 1 = X.coeff 1 + X.coeff 0 * a :=
  (add_teichmuller_coeffs_aux X a).2.1

/-- Second Witt component of `X + WittVector.teichmuller 2 a` in characteristic `2`. -/
theorem add_teichmuller_coeff_two {F : Type*} [CommRing F] [CharP F 2]
    (X : WittVector 2 F) (a : F) :
    (X + WittVector.teichmuller 2 a).coeff 2 =
      X.coeff 2 + X.coeff 0 ^ 3 * a + X.coeff 0 * a ^ 3 + X.coeff 0 * X.coeff 1 * a :=
  (add_teichmuller_coeffs_aux X a).2.2

/-- Over a finite field `F` of characteristic `2`, `4 * w` is congruent modulo `8` to
`4 * WittVector.teichmuller 2 (w.coeff 0)`. -/
theorem four_mul_sub_four_mul_teichmuller_dvd_eight
    {F : Type*} [Field F] [Finite F] [CharP F 2] (w : WittVector 2 F) :
    (8 : WittVector 2 F) ∣ 4 * w - 4 * WittVector.teichmuller 2 (w.coeff 0) := by
  set d : WittVector 2 F := w - WittVector.teichmuller 2 (w.coeff 0)
  have hd0 : d.coeff 0 = 0 := by
    have hw_eq : w = d + WittVector.teichmuller 2 (w.coeff 0) := (sub_add_cancel w _).symm
    have h0 : w.coeff 0 = d.coeff 0 + w.coeff 0 := by
      conv_lhs => rw [hw_eq]
      exact add_teichmuller_coeff_zero d (w.coeff 0)
    linear_combination -h0
  obtain ⟨q, hq⟩ := two_pow_dvd_of_coeff_eq_zero 1 d fun k hk ↦ by
    have hk0 : k = 0 := by omega
    subst hk0
    exact hd0
  refine ⟨q, ?_⟩
  rw [pow_one] at hq
  calc 4 * w - 4 * WittVector.teichmuller 2 (w.coeff 0)
      = 4 * d := by ring
    _ = 4 * (2 * q) := by rw [hq]
    _ = 8 * q := by ring

/-- Over a finite field `F` of characteristic `2`, the sum of
`4 * WittVector.teichmuller 2 (g i)` over a finite set `s` is congruent modulo `8` to
`4 * WittVector.teichmuller 2 (∑ i ∈ s, g i)`. -/
theorem four_mul_sum_teichmuller_sub_four_mul_teichmuller_sum_dvd_eight
    {F : Type*} [Field F] [Finite F] [CharP F 2] {ι : Type*} (s : Finset ι) (g : ι → F) :
    (8 : WittVector 2 F) ∣
      (∑ i ∈ s, 4 * WittVector.teichmuller 2 (g i)) -
        4 * WittVector.teichmuller 2 (∑ i ∈ s, g i) := by
  rw [← Finset.mul_sum]
  set w : WittVector 2 F := ∑ i ∈ s, WittVector.teichmuller 2 (g i)
  have hw0 : w.coeff 0 = ∑ i ∈ s, g i := by
    have h := map_sum (WittVector.constantCoeff (p := 2) (R := F))
      (fun i ↦ WittVector.teichmuller 2 (g i)) s
    simpa only [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero] using h
  rw [← hw0]
  exact four_mul_sub_four_mul_teichmuller_dvd_eight w

private lemma sum_cube_mul_char_two {F : Type*} [CommRing F] [CharP F 2]
    {n : ℕ} (g : Fin n → F) (z : F) :
    (∑ i : Fin n, g i) ^ 3 * z =
      (∑ i : Fin n, g i ^ 3 * z) +
        ∑ i : Fin n, ∑ j : Fin n,
          (if i < j then (g i ^ 2 * g j + g i * g j ^ 2) * z else 0) := by
  have hsq : (∑ i : Fin n, g i) ^ 2 = ∑ i : Fin n, g i ^ 2 := by
    have h := map_sum (_root_.frobenius F 2) g Finset.univ
    simp only [_root_.frobenius_def] at h
    exact h
  rw [pow_succ, hsq, Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  have htri : ∀ i j : Fin n,
      g i ^ 2 * g j * z =
        (if i = j then g i ^ 3 * z else 0) +
          ((if i < j then g i ^ 2 * g j * z else 0) +
           (if j < i then g i ^ 2 * g j * z else 0)) := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij.ne, hij, lt_asymm hij]
    · simp; ring
    · simp [hji.ne', hji, lt_asymm hji]
  have hdiag_sum : ∀ i : Fin n, (∑ j : Fin n, if i = j then g i ^ 3 * z else 0) = g i ^ 3 * z :=
    fun i ↦ by simp
  have hswap :
      (∑ i : Fin n, ∑ j : Fin n, (if j < i then g i ^ 2 * g j * z else 0)) =
        ∑ i : Fin n, ∑ j : Fin n, (if i < j then g i * g j ^ 2 * z else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]; ring
    · simp only [hij, ↓reduceIte]
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ htri i j]
  simp_rw [Finset.sum_add_distrib, hdiag_sum]
  rw [hswap]
  congr 1
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i < j
  · simp only [hij, ↓reduceIte]; ring
  · simp only [hij, ↓reduceIte, add_zero]

private lemma sum_mul_sym2_char_two {F : Type*} [CommRing F] [CharP F 2]
    {n : ℕ} (g : Fin n → F) (z : F) :
    (∑ i : Fin n, g i) * (∑ i : Fin n, ∑ j : Fin n, if i < j then g i * g j else 0) * z =
      (∑ i : Fin n, ∑ j : Fin n,
        (if i < j then (g i ^ 2 * g j + g i * g j ^ 2) * z else 0)) +
      ∑ q : Fin n, ∑ r : Fin n, ∑ s : Fin n,
        (if q < r ∧ r < s then g q * g r * g s * z else 0) := by
  simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  have hterm : ∀ k i j : Fin n,
      g k * (if i < j then g i * g j else 0) * z =
        (if i < j ∧ k = i then g i ^ 2 * g j * z else 0) +
        (if i < j ∧ k = j then g i * g j ^ 2 * z else 0) +
        (if k < i ∧ i < j then g k * g i * g j * z else 0) +
        (if i < k ∧ k < j then g i * g k * g j * z else 0) +
        (if i < j ∧ j < k then g i * g j * g k * z else 0) := by
    intro k i j
    by_cases hij : i < j
    · rcases lt_trichotomy k i with hki | rfl | hik
      · have hkj : k < j := hki.trans hij
        simp only [hij, hki.ne, hkj.ne, hki, not_lt.mpr hki.le, not_lt.mpr hkj.le,
          and_self, and_false, false_and, ↓reduceIte, zero_add, add_zero]
        ring
      · simp only [hij, hij.ne, lt_irrefl, not_lt.mpr hij.le, and_self, and_false,
          false_and, ↓reduceIte, add_zero]
        ring
      · rcases lt_trichotomy k j with hkj | rfl | hjk
        · simp only [hij, hik.ne', hkj.ne, not_lt.mpr hik.le, hik, hkj, not_lt.mpr hkj.le,
            and_self, and_false, false_and, ↓reduceIte, zero_add, add_zero]
          ring
        · simp only [hij, hij.ne', not_lt.mpr hij.le, lt_irrefl, and_self, and_false,
            false_and, ↓reduceIte, zero_add, add_zero]
          ring
        · simp only [hij, (hij.trans hjk).ne', hjk.ne', not_lt.mpr (hij.trans hjk).le,
            not_lt.mpr hjk.le, hjk, and_self, and_false, false_and, ↓reduceIte, zero_add]
          ring
    · have hnot : ¬ (i < k ∧ k < j) := fun ⟨h1, h2⟩ ↦ hij (h1.trans h2)
      simp only [hij, hnot, false_and, and_false, ↓reduceIte, mul_zero, zero_mul, add_zero]
  rw [Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ hterm k i j]
  simp_rw [Finset.sum_add_distrib]
  have hki :
      (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        (if i < j ∧ k = i then g i ^ 2 * g j * z else 0)) =
        ∑ i : Fin n, ∑ j : Fin n, (if i < j then g i ^ 2 * g j * z else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i < j <;>
      simp only [hij, true_and, false_and, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ,
        Finset.sum_const_zero]
  have hkj :
      (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        (if i < j ∧ k = j then g i * g j ^ 2 * z else 0)) =
        ∑ i : Fin n, ∑ j : Fin n, (if i < j then g i * g j ^ 2 * z else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i < j <;>
      simp only [hij, true_and, false_and, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ,
        Finset.sum_const_zero]
  have htri2 :
      (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        (if i < k ∧ k < j then g i * g k * g j * z else 0)) =
        ∑ q : Fin n, ∑ r : Fin n, ∑ s : Fin n,
          (if q < r ∧ r < s then g q * g r * g s * z else 0) :=
    Finset.sum_comm
  have htri3 :
      (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        (if i < j ∧ j < k then g i * g j * g k * z else 0)) =
        ∑ q : Fin n, ∑ r : Fin n, ∑ s : Fin n,
          (if q < r ∧ r < s then g q * g r * g s * z else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hki, hkj, htri2, htri3]
  have hpair :
      (∑ i : Fin n, ∑ j : Fin n, (if i < j then (g i ^ 2 * g j + g i * g j ^ 2) * z else 0)) =
        (∑ i : Fin n, ∑ j : Fin n, (if i < j then g i ^ 2 * g j * z else 0)) +
          ∑ i : Fin n, ∑ j : Fin n, (if i < j then g i * g j ^ 2 * z else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]; ring
    · simp only [hij, ↓reduceIte, add_zero]
  rw [hpair]
  set S3 := ∑ q : Fin n, ∑ r : Fin n, ∑ s : Fin n,
    (if q < r ∧ r < s then g q * g r * g s * z else 0)
  have hS3 : S3 + S3 = 0 := CharTwo.add_self_eq_zero S3
  linear_combination hS3

private lemma sym4_fin_succ {F : Type*} [CommRing F] {n : ℕ} (f : Fin (n + 1) → F) :
    (∑ q : Fin (n + 1), ∑ r : Fin (n + 1), ∑ s : Fin (n + 1), ∑ t : Fin (n + 1),
      (if q < r ∧ r < s ∧ s < t then f q * f r * f s * f t else 0)) =
    (∑ q : Fin n, ∑ r : Fin n, ∑ s : Fin n, ∑ t : Fin n,
      (if q < r ∧ r < s ∧ s < t then
        f q.castSucc * f r.castSucc * f s.castSucc * f t.castSucc else 0)) +
    ∑ q : Fin n, ∑ r : Fin n, ∑ s : Fin n,
      (if q < r ∧ r < s then
        f q.castSucc * f r.castSucc * f s.castSucc * f (Fin.last n) else 0) := by
  rw [Fin.sum_univ_castSucc]
  have hlast_q :
      (∑ r : Fin (n + 1), ∑ s : Fin (n + 1), ∑ t : Fin (n + 1),
        (if Fin.last n < r ∧ r < s ∧ s < t then f (Fin.last n) * f r * f s * f t else 0)) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun t _ ↦
      ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr (Fin.le_last r) h.1).elim
  rw [hlast_q, add_zero]
  have hinner_q : ∀ q : Fin n,
      (∑ r : Fin (n + 1), ∑ s : Fin (n + 1), ∑ t : Fin (n + 1),
        (if q.castSucc < r ∧ r < s ∧ s < t then f q.castSucc * f r * f s * f t else 0)) =
      (∑ r : Fin n, ∑ s : Fin n, ∑ t : Fin n,
        (if q < r ∧ r < s ∧ s < t then
          f q.castSucc * f r.castSucc * f s.castSucc * f t.castSucc else 0)) +
      ∑ r : Fin n, ∑ s : Fin n,
        (if q < r ∧ r < s then
          f q.castSucc * f r.castSucc * f s.castSucc * f (Fin.last n) else 0) := by
    intro q
    rw [Fin.sum_univ_castSucc]
    have hlast_r :
        (∑ s : Fin (n + 1), ∑ t : Fin (n + 1),
          (if q.castSucc < Fin.last n ∧ Fin.last n < s ∧ s < t then
            f q.castSucc * f (Fin.last n) * f s * f t else 0)) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun t _ ↦
        ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr (Fin.le_last s) h.2.1).elim
    rw [hlast_r, add_zero]
    have hinner_r : ∀ r : Fin n,
        (∑ s : Fin (n + 1), ∑ t : Fin (n + 1),
          (if q.castSucc < r.castSucc ∧ r.castSucc < s ∧ s < t then
            f q.castSucc * f r.castSucc * f s * f t else 0)) =
        (∑ s : Fin n, ∑ t : Fin n,
          (if q < r ∧ r < s ∧ s < t then
            f q.castSucc * f r.castSucc * f s.castSucc * f t.castSucc else 0)) +
        ∑ s : Fin n,
          (if q < r ∧ r < s then
            f q.castSucc * f r.castSucc * f s.castSucc * f (Fin.last n) else 0) := by
      intro r
      rw [Fin.sum_univ_castSucc]
      have hlast_s :
          (∑ t : Fin (n + 1),
            (if q.castSucc < r.castSucc ∧ r.castSucc < Fin.last n ∧ Fin.last n < t then
              f q.castSucc * f r.castSucc * f (Fin.last n) * f t else 0)) = 0 :=
        Finset.sum_eq_zero fun t _ ↦
          ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr (Fin.le_last t) h.2.2).elim
      rw [hlast_s, add_zero]
      have hinner_s : ∀ s : Fin n,
          (∑ t : Fin (n + 1),
            (if q.castSucc < r.castSucc ∧ r.castSucc < s.castSucc ∧ s.castSucc < t then
              f q.castSucc * f r.castSucc * f s.castSucc * f t else 0)) =
          (∑ t : Fin n,
            (if q < r ∧ r < s ∧ s < t then
              f q.castSucc * f r.castSucc * f s.castSucc * f t.castSucc else 0)) +
          (if q < r ∧ r < s then
            f q.castSucc * f r.castSucc * f s.castSucc * f (Fin.last n) else 0) := by
        intro s
        rw [Fin.sum_univ_castSucc]
        simp [Fin.castSucc_lt_last]
      simp_rw [hinner_s, Finset.sum_add_distrib]
    simp_rw [hinner_r, Finset.sum_add_distrib]
  simp_rw [hinner_q, Finset.sum_add_distrib]

/-- Explicit formulas for Witt components `0`, `1`, and `2` of a finite sum of Teichmüller lifts
`∑ i : Fin n, WittVector.teichmuller 2 (f i)` over any commutative ring `F` of
characteristic `2`. -/
theorem sum_teichmuller_coeffs {F : Type*} [CommRing F] [CharP F 2] :
    ∀ (n : ℕ) (f : Fin n → F),
      (∑ i : Fin n, WittVector.teichmuller 2 (f i)).coeff 0 = ∑ i : Fin n, f i ∧
      (∑ i : Fin n, WittVector.teichmuller 2 (f i)).coeff 1 =
        ∑ i : Fin n, ∑ j : Fin n, (if i < j then f i * f j else 0) ∧
      (∑ i : Fin n, WittVector.teichmuller 2 (f i)).coeff 2 =
        (∑ i : Fin n, ∑ j : Fin n, (if i < j then f i ^ 3 * f j + f i * f j ^ 3 else 0)) +
          ∑ q : Fin n, ∑ r : Fin n, ∑ s : Fin n, ∑ t : Fin n,
            (if q < r ∧ r < s ∧ s < t then f q * f r * f s * f t else 0)
  | 0, f => by simp
  | n + 1, f => by
    obtain ⟨ih0, ih1, ih2⟩ := sum_teichmuller_coeffs n (fun i : Fin n ↦ f i.castSucc)
    rw [Fin.sum_univ_castSucc]
    set Xn : WittVector 2 F := ∑ i : Fin n, WittVector.teichmuller 2 (f i.castSucc)
    have hc0 := add_teichmuller_coeff_zero Xn (f (Fin.last n))
    have hc1 := add_teichmuller_coeff_one Xn (f (Fin.last n))
    have hc2 := add_teichmuller_coeff_two Xn (f (Fin.last n))
    rw [ih0] at hc0 hc1 hc2
    rw [ih1] at hc1 hc2
    rw [ih2] at hc2
    refine ⟨?_, ?_, ?_⟩
    · rw [hc0, Fin.sum_univ_castSucc]
    · rw [hc1, Fin.sum_univ_castSucc]
      have hinner : ∀ i : Fin n,
          (∑ j : Fin (n + 1), (if i.castSucc < j then f i.castSucc * f j else 0)) =
            (∑ j : Fin n, (if i < j then f i.castSucc * f j.castSucc else 0)) +
              f i.castSucc * f (Fin.last n) := by
        intro i
        rw [Fin.sum_univ_castSucc]
        simp [Fin.castSucc_lt_last]
      have hlast :
          (∑ j : Fin (n + 1), (if Fin.last n < j then f (Fin.last n) * f j else 0)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦
          ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr (Fin.le_last j) hlt).elim
      rw [hlast, add_zero]
      simp_rw [hinner, Finset.sum_add_distrib, ← Finset.sum_mul]
    · rw [hc2]
      have hrhs2_pair :
          (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            (if i < j then f i ^ 3 * f j + f i * f j ^ 3 else 0)) =
          (∑ i : Fin n, ∑ j : Fin n,
            (if i < j then f i.castSucc ^ 3 * f j.castSucc +
              f i.castSucc * f j.castSucc ^ 3 else 0)) +
            ((∑ i : Fin n, f i.castSucc ^ 3 * f (Fin.last n)) +
              ∑ i : Fin n, f i.castSucc * f (Fin.last n) ^ 3) := by
        rw [Fin.sum_univ_castSucc]
        have hinner : ∀ i : Fin n,
            (∑ j : Fin (n + 1),
              (if i.castSucc < j then f i.castSucc ^ 3 * f j + f i.castSucc * f j ^ 3 else 0)) =
            (∑ j : Fin n,
              (if i < j then f i.castSucc ^ 3 * f j.castSucc +
                f i.castSucc * f j.castSucc ^ 3 else 0)) +
              (f i.castSucc ^ 3 * f (Fin.last n) + f i.castSucc * f (Fin.last n) ^ 3) := by
          intro i
          rw [Fin.sum_univ_castSucc]
          simp [Fin.castSucc_lt_last]
        have hlast :
            (∑ j : Fin (n + 1),
              (if Fin.last n < j then
                f (Fin.last n) ^ 3 * f j + f (Fin.last n) * f j ^ 3 else 0)) = 0 :=
          Finset.sum_eq_zero fun j _ ↦
            ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr (Fin.le_last j) hlt).elim
        rw [hlast, add_zero]
        simp_rw [hinner, Finset.sum_add_distrib]
      rw [hrhs2_pair, sym4_fin_succ f,
        sum_cube_mul_char_two (fun i : Fin n ↦ f i.castSucc) (f (Fin.last n)),
        sum_mul_sym2_char_two (fun i : Fin n ↦ f i.castSucc) (f (Fin.last n)), Finset.sum_mul]
      set C4 : F := ∑ i : Fin n, ∑ j : Fin n,
        (if i < j then
          (f i.castSucc ^ 2 * f j.castSucc + f i.castSucc * f j.castSucc ^ 2) * f (Fin.last n)
         else 0)
      have hC4_cancel : C4 + C4 = 0 := CharTwo.add_self_eq_zero C4
      linear_combination hC4_cancel

/-! ### 3. Teichmüller Sum Decompositions Modulo 8 and Modulo 4 -/

/-- Modulo-`8` Teichmüller sum decomposition over a finite field `F` of characteristic `2`:
for any `f : Fin n → F`, the Teichmüller lift of `∑ i, f i` differs modulo `8` from
`∑ i, WittVector.teichmuller 2 (f i)` by `-2 * WittVector.teichmuller 2 b` and
`-4 * WittVector.teichmuller 2 c`, where `b ^ 2` is the second elementary symmetric sum of `f`
and `c ^ 4` is the sum of the `(3, 1)`-symmetric sum and the fourth elementary symmetric sum. -/
theorem teichmuller_sum_decomp_mod_eight {F : Type*} [Field F] [Finite F] [CharP F 2]
    (n : ℕ) (f : Fin n → F) :
    ∃ b c : F, ∃ E : WittVector 2 F,
      b ^ 2 = (∑ i : Fin n, ∑ j : Fin n, if i < j then f i * f j else 0) ∧
      c ^ 4 =
        (∑ i : Fin n, ∑ j : Fin n, if i < j then f i ^ 3 * f j + f i * f j ^ 3 else 0) +
          (∑ q : Fin n, ∑ r : Fin n, ∑ s : Fin n, ∑ t : Fin n,
            if q < r ∧ r < s ∧ s < t then f q * f r * f s * f t else 0) ∧
      WittVector.teichmuller 2 (∑ i : Fin n, f i) =
        (∑ i : Fin n, WittVector.teichmuller 2 (f i)) -
          2 * WittVector.teichmuller 2 b - 4 * WittVector.teichmuller 2 c - 8 * E := by
  obtain ⟨hc0, hc1, hc2⟩ := sum_teichmuller_coeffs n f
  set W : WittVector 2 F := ∑ i : Fin n, WittVector.teichmuller 2 (f i)
  set S : F := ∑ i : Fin n, f i
  set D1 : WittVector 2 F := W - WittVector.teichmuller 2 S
  have hW_eq : W = D1 + WittVector.teichmuller 2 S := (sub_add_cancel W _).symm
  have hD1_0 := add_teichmuller_coeff_zero D1 S
  have hD1_1 := add_teichmuller_coeff_one D1 S
  have hD1_2 := add_teichmuller_coeff_two D1 S
  rw [← hW_eq, hc0] at hD1_0
  have hD1_0_zero : D1.coeff 0 = 0 := by linear_combination -hD1_0
  rw [← hW_eq, hD1_0_zero, zero_mul, add_zero] at hD1_1
  simp only [← hW_eq, hD1_0_zero, zero_pow (by norm_num : 3 ≠ 0), zero_mul, add_zero] at hD1_2
  obtain ⟨E1, hE1⟩ := two_pow_dvd_of_coeff_eq_zero 1 D1 fun k hk ↦ by
    have hk0 : k = 0 := by omega
    subst hk0
    exact hD1_0_zero
  rw [pow_one] at hE1
  set b : F := E1.coeff 0
  have hb_sq : b ^ 2 = D1.coeff 1 := by
    have hs : (E1 * (2 : ℕ)).coeff (0 + 1) = E1.coeff 0 ^ 2 :=
      WittVector.mul_charP_coeff_succ E1 0
    rw [zero_add, Nat.cast_ofNat, mul_comm, ← hE1] at hs
    exact hs.symm
  have hE1_sub0 : (E1 - WittVector.teichmuller 2 b).coeff 0 = 0 := by
    have hE1_eq : E1 = (E1 - WittVector.teichmuller 2 b) + WittVector.teichmuller 2 b :=
      (sub_add_cancel E1 _).symm
    have h0 := add_teichmuller_coeff_zero (E1 - WittVector.teichmuller 2 b) b
    rw [← hE1_eq] at h0
    dsimp only [b] at h0 ⊢
    linear_combination -h0
  obtain ⟨E2, hE2⟩ := two_pow_dvd_of_coeff_eq_zero 1 (E1 - WittVector.teichmuller 2 b)
    fun k hk ↦ by
      have hk0 : k = 0 := by omega
      subst hk0
      exact hE1_sub0
  rw [pow_one] at hE2
  set c : F := E2.coeff 0
  have hc_four : c ^ 4 = D1.coeff 2 := by
    have hE1_sub1 : (E1 - WittVector.teichmuller 2 b).coeff 1 = E1.coeff 1 := by
      have hE1_eq : E1 = (E1 - WittVector.teichmuller 2 b) + WittVector.teichmuller 2 b :=
        (sub_add_cancel E1 _).symm
      have h1 := add_teichmuller_coeff_one (E1 - WittVector.teichmuller 2 b) b
      rw [← hE1_eq, hE1_sub0, zero_mul, add_zero] at h1
      exact h1.symm
    have hs2 : (E2 * (2 : ℕ)).coeff (0 + 1) = E2.coeff 0 ^ 2 :=
      WittVector.mul_charP_coeff_succ E2 0
    rw [zero_add, Nat.cast_ofNat, mul_comm, ← hE2] at hs2
    have hs1 : (E1 * (2 : ℕ)).coeff (1 + 1) = E1.coeff 1 ^ 2 :=
      WittVector.mul_charP_coeff_succ E1 1
    rw [Nat.cast_ofNat, mul_comm, ← hE1] at hs1
    calc c ^ 4 = (c ^ 2) ^ 2 := by ring
      _ = ((E1 - WittVector.teichmuller 2 b).coeff 1) ^ 2 := by rw [← hs2]
      _ = E1.coeff 1 ^ 2 := by rw [hE1_sub1]
      _ = D1.coeff 2 := hs1.symm
  have hE2_sub0 : (E2 - WittVector.teichmuller 2 c).coeff 0 = 0 := by
    have hE2_eq : E2 = (E2 - WittVector.teichmuller 2 c) + WittVector.teichmuller 2 c :=
      (sub_add_cancel E2 _).symm
    have h0 := add_teichmuller_coeff_zero (E2 - WittVector.teichmuller 2 c) c
    rw [← hE2_eq] at h0
    dsimp only [c] at h0 ⊢
    linear_combination -h0
  obtain ⟨E3, hE3⟩ := two_pow_dvd_of_coeff_eq_zero 1 (E2 - WittVector.teichmuller 2 c)
    fun k hk ↦ by
      have hk0 : k = 0 := by omega
      subst hk0
      exact hE2_sub0
  rw [pow_one] at hE3
  refine ⟨b, c, E3, ?_, ?_, ?_⟩
  · rw [hb_sq, ← hD1_1, hc1]
  · rw [hc_four, ← hD1_2, hc2]
  · have hD1_decomp :
        D1 = 2 * WittVector.teichmuller 2 b + 4 * WittVector.teichmuller 2 c + 8 * E3 := by
      calc D1 = 2 * E1 := hE1
        _ = 2 * ((E1 - WittVector.teichmuller 2 b) + WittVector.teichmuller 2 b) := by
            rw [sub_add_cancel]
        _ = 2 * (2 * E2 + WittVector.teichmuller 2 b) := by rw [hE2]
        _ = 2 * WittVector.teichmuller 2 b + 4 * ((E2 - WittVector.teichmuller 2 c) +
            WittVector.teichmuller 2 c) := by rw [sub_add_cancel]; ring
        _ = 2 * WittVector.teichmuller 2 b + 4 * (2 * E3 + WittVector.teichmuller 2 c) := by
            rw [hE3]
        _ = 2 * WittVector.teichmuller 2 b + 4 * WittVector.teichmuller 2 c + 8 * E3 := by
            ring
    dsimp only [D1, W, S] at hD1_decomp
    linear_combination -hD1_decomp

/-- Modulo-`4` Teichmüller sum decomposition over a finite field `F` of characteristic `2`:
for any `f : Fin n → F`, the Teichmüller lift of `∑ i, f i` differs modulo `4` from
`∑ i, WittVector.teichmuller 2 (f i)` by `-2 * WittVector.teichmuller 2 b`, where `b ^ 2` is the
second elementary symmetric sum of `f`. -/
theorem teichmuller_sum_decomp_mod_four {F : Type*} [Field F] [Finite F] [CharP F 2]
    (n : ℕ) (f : Fin n → F) :
    ∃ b : F, ∃ E : WittVector 2 F,
      b ^ 2 = (∑ i : Fin n, ∑ j : Fin n, if i < j then f i * f j else 0) ∧
      WittVector.teichmuller 2 (∑ i : Fin n, f i) =
        (∑ i : Fin n, WittVector.teichmuller 2 (f i)) -
          2 * WittVector.teichmuller 2 b - 4 * E := by
  obtain ⟨b, c, E3, hb, _, hdecomp⟩ := teichmuller_sum_decomp_mod_eight n f
  refine ⟨b, WittVector.teichmuller 2 c + 2 * E3, hb, ?_⟩
  linear_combination hdecomp

/-- Concrete sharpness check over `ZMod 2`:
1. For `f = ![1, 1] : Fin 2 → ZMod 2`, `WittVector.teichmuller 2 (∑ i, f i) = 0` whereas
   `∑ i, WittVector.teichmuller 2 (f i) = 2`, which is not divisible by `4` in
   `WittVector 2 (ZMod 2)` (showing the `-2 * WittVector.teichmuller 2 b` correction is
   essential modulo `4`).
2. For `g = ![1, 1, 1, 1] : Fin 4 → ZMod 2`, `WittVector.teichmuller 2 (∑ i, g i) = 0` whereas
   `∑ i, WittVector.teichmuller 2 (g i) = 4`, which is divisible by `4` (`b = 0`) yet not
   divisible by `8` in `WittVector 2 (ZMod 2)` (showing the `-4 * WittVector.teichmuller 2 c`
   correction is essential modulo `8`). -/
theorem teichmuller_sum_ones_zmod_two_sharpness :
    let f : Fin 2 → ZMod 2 := ![1, 1]
    let g : Fin 4 → ZMod 2 := ![1, 1, 1, 1]
    WittVector.teichmuller 2 (∑ i : Fin 2, f i) = 0 ∧
      (∑ i : Fin 2, WittVector.teichmuller 2 (f i)) = 2 ∧
      ¬ (4 : WittVector 2 (ZMod 2)) ∣
        ((∑ i : Fin 2, WittVector.teichmuller 2 (f i)) -
          WittVector.teichmuller 2 (∑ i : Fin 2, f i)) ∧
      WittVector.teichmuller 2 (∑ i : Fin 4, g i) = 0 ∧
      (∑ i : Fin 4, WittVector.teichmuller 2 (g i)) = 4 ∧
      ¬ (8 : WittVector 2 (ZMod 2)) ∣
        ((∑ i : Fin 4, WittVector.teichmuller 2 (g i)) -
          WittVector.teichmuller 2 (∑ i : Fin 4, g i)) := by
  dsimp only
  have hf_sum : (∑ i : Fin 2, (![1, 1] : Fin 2 → ZMod 2) i) = 0 := by decide
  have hg_sum : (∑ i : Fin 4, (![1, 1, 1, 1] : Fin 4 → ZMod 2) i) = 0 := by decide
  have hf_witt :
      (∑ i : Fin 2, WittVector.teichmuller 2 ((![1, 1] : Fin 2 → ZMod 2) i)) = 2 := by
    rw [Fin.sum_univ_two]
    simp [one_add_one_eq_two]
  have hg_witt :
      (∑ i : Fin 4, WittVector.teichmuller 2 ((![1, 1, 1, 1] : Fin 4 → ZMod 2) i)) = 4 := by
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_one]
    norm_num
  refine ⟨?_, hf_witt, ?_, ?_, hg_witt, ?_⟩
  · rw [hf_sum, WittVector.teichmuller_zero]
  · rw [hf_sum, WittVector.teichmuller_zero, sub_zero, hf_witt]
    have hiff :
        ((4 : WittVector 2 (ZMod 2)) ∣ (2 : WittVector 2 (ZMod 2))) ↔
          ((2 : WittVector 2 (ZMod 2)) ^ 2 ∣ ((2 : ℤ) : WittVector 2 (ZMod 2))) := by
      norm_num
    rw [hiff, two_pow_dvd_intCast_iff]
    decide
  · rw [hg_sum, WittVector.teichmuller_zero]
  · rw [hg_sum, WittVector.teichmuller_zero, sub_zero, hg_witt]
    have hiff :
        ((8 : WittVector 2 (ZMod 2)) ∣ (4 : WittVector 2 (ZMod 2))) ↔
          ((2 : WittVector 2 (ZMod 2)) ^ 3 ∣ ((4 : ℤ) : WittVector 2 (ZMod 2))) := by
      norm_num
    rw [hiff, two_pow_dvd_intCast_iff]
    decide

end WittVector
