module

public import PaperLib.NumberTheory.QuadraticForm.BinaryRepresentation.Defs
public import Mathlib.NumberTheory.LSeries.Basic

import PaperLib.NumberTheory.QuadraticForm.BinaryRepresentation.Prime
import Mathlib.Data.ZMod.Basic
import TauCeti.Algebra.QuadraticDiscriminant
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Epstein Zeta Higher Moments and Convergence

This module defines the higher-moment Epstein zeta Dirichlet series `Z_{f, k}(s)` for positive-
definite integral binary quadratic forms `f : TauCeti.BinaryQuadraticForm ℤ`, proves the universal
divisor bound `f.reprCount n ≤ 24 * (-f.discrim).natAbs * n.divisors.card ^ 2`, establishes
absolute convergence (`LSeriesSummable`) on the half-plane `1 < s.re` for every `k : ℕ`, and
proves the punctured lattice double-sum identity at `k = 1`.

## Main declarations

* `TauCeti.BinaryQuadraticForm.reprCount_le_mul_card_divisors_sq`: universal divisor bound
  `f.reprCount n ≤ 24 * (-f.discrim).natAbs * n.divisors.card ^ 2` for `n ≥ 1`.
* `TauCeti.BinaryQuadraticForm.epsteinZetaMoment`, `TauCeti.BinaryQuadraticForm.epsteinZeta`:
  the `k`-th Epstein zeta moment `Z_{f, k}(s)` and Epstein zeta function `Z_f(s) = Z_{f, 1}(s)`.
* `TauCeti.BinaryQuadraticForm.LSeriesSummable_reprCount_pow`: absolute convergence of `Z_{f, k}(s)`
  on `1 < s.re`.
* `TauCeti.BinaryQuadraticForm.epsteinZeta_eq_tsum_ne_zero`: punctured lattice double-series
  identity `Z_f(s) = ∑' p : {p : ℤ × ℤ // p ≠ 0}, (f.eval p.1.1 p.1.2 : ℂ) ^ (-s)` for
  `1 < s.re`.

## References

* Zhipeng Lu, Xianchang Meng, *Asymptotic estimate on the distance energy of lattices*,
  arXiv:2211.12682 (2022) (source licensed under CC0 1.0).
-/

open Finset
open scoped MatrixGroups

namespace TauCeti.BinaryQuadraticForm

private theorem sqRoots_zmod_prime_pow_card_le {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) {D : ℤ}
    (hD : D ≠ 0) :
    let : NeZero (p ^ e) := ⟨(pow_pos hp.pos e).ne'⟩
    #{x : ZMod (p ^ e) | x ^ 2 = (D : ZMod (p ^ e))} ≤
      2 * (if p = 2 then 2 else 1) * ((p ^ e).gcd D.natAbs) := by
  classical
  let : NeZero (p ^ e) := ⟨(pow_pos hp.pos e).ne'⟩
  set a : ℕ := D.natAbs.factorization p
  have hDabs0 : D.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hD
  have hpa_dvd : p ^ a ∣ D.natAbs := Nat.ordProj_dvd D.natAbs p
  have hp_ndvd : ¬ p ^ (a + 1) ∣ D.natAbs := Nat.pow_succ_factorization_not_dvd hDabs0 hp
  have hgcd_eq : (p ^ e).gcd D.natAbs = p ^ min e a := by
    have h1 : p ^ min e a ∣ (p ^ e).gcd D.natAbs :=
      Nat.dvd_gcd (Nat.pow_dvd_pow p (min_le_left e a))
        ((Nat.pow_dvd_pow p (min_le_right e a)).trans hpa_dvd)
    have h2 : (p ^ e).gcd D.natAbs ∣ p ^ min e a := by
      rcases (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p ^ e) D.natAbs) with ⟨j, hj_le, hj_eq⟩
      rw [hj_eq]
      refine Nat.pow_dvd_pow p (le_min hj_le ?_)
      exact (hp.pow_dvd_iff_le_factorization hDabs0).mp (hj_eq ▸ Nat.gcd_dvd_right _ _)
    exact Nat.dvd_antisymm h2 h1
  rw [hgcd_eq]
  let c2 : ℕ := if p = 2 then 1 else 0
  by_cases hsmall : e ≤ a + 2 * c2
  · calc #{x : ZMod (p ^ e) | x ^ 2 = (D : ZMod (p ^ e))}
        ≤ Fintype.card (ZMod (p ^ e)) := Finset.card_filter_le _ _
      _ = p ^ e := ZMod.card (p ^ e)
      _ ≤ 2 * (if p = 2 then 2 else 1) * p ^ min e a := by
          rcases le_or_gt e a with hea | hae
          · rw [min_eq_left hea]
            exact Nat.le_mul_of_pos_left _ (by positivity)
          · rw [min_eq_right hae.le]
            by_cases hp2 : p = 2
            · subst hp2
              have hc2_1 : c2 = 1 := ite_eq_left rfl
              rw [hc2_1] at hsmall
              have hpow : 2 ^ e ≤ 2 ^ (a + 2) := Nat.pow_le_pow_right (by decide) hsmall
              have h4 : 2 ^ (a + 2) = 2 * 2 * 2 ^ a := by ring
              simpa [h4] using hpow
            · have hc2_0 : c2 = 0 := ite_eq_right hp2
              rw [hc2_0, mul_zero, add_zero] at hsmall
              omega
  · push Not at hsmall
    have ha_lt_e : a < e := by omega
    rw [min_eq_right ha_lt_e.le]
    let S := (Finset.univ : Finset (ZMod (p ^ e))).filter fun x ↦ x ^ 2 = (D : ZMod (p ^ e))
    change #S ≤ 2 * (if p = 2 then 2 else 1) * p ^ a
    by_cases hS : S.Nonempty
    · obtain ⟨x0, hx0⟩ := hS
      have hx0_sq : x0 ^ 2 = (D : ZMod (p ^ e)) := (Finset.mem_filter.mp hx0).2
      have hdvd_x0 : ((p ^ e : ℕ) : ℤ) ∣ (x0.val : ℤ) ^ 2 - D := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val, hx0_sq, sub_self]
      have hpa1_dvd : (p ^ (a + 1) : ℤ) ∣ (x0.val : ℤ) ^ 2 - D :=
        (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p ha_lt_e)).trans
          (by simpa using hdvd_x0)
      have hx0_ne0 : x0.val ≠ 0 := by
        intro hz
        have hpa1_D : (p ^ (a + 1) : ℤ) ∣ D := by
          simpa [hz] using dvd_sub (dvd_zero ((p ^ (a + 1) : ℤ))) hpa1_dvd
        exact hp_ndvd (Int.natCast_dvd.mp hpa1_D)
      have hv_sq_lt : (x0.val ^ 2).factorization p < a + 1 := by
        by_contra hge
        have hpa1_x0 : (p ^ (a + 1) : ℤ) ∣ (x0.val : ℤ) ^ 2 :=
          Int.natCast_dvd_natCast.mpr ((hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 hx0_ne0)).mpr
            (by omega))
        have hpa1_D : (p ^ (a + 1) : ℤ) ∣ D := by
          simpa using dvd_sub hpa1_x0 hpa1_dvd
        exact hp_ndvd (Int.natCast_dvd.mp hpa1_D)
      have hv_x0 : 2 * x0.val.factorization p ≤ a := by
        rw [Nat.factorization_pow, smul_apply, smul_eq_mul] at hv_sq_lt
        omega
      let k : ℕ := c2 + a / 2
      have hk_le_e : k ≤ e := by dsimp [k]; omega
      have h2x0_ndvd : ¬ p ^ (k + 1) ∣ 2 * x0.val := by
        intro hdvd
        have hle := (hp.pow_dvd_iff_le_factorization (mul_ne_zero two_ne_zero hx0_ne0)).mp hdvd
        rw [Nat.factorization_mul two_ne_zero hx0_ne0, add_apply] at hle
        by_cases hp2 : p = 2
        · subst hp2
          have hc2_1 : c2 = 1 := ite_eq_left rfl
          have hf2 : (2 : ℕ).factorization 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
          rw [hf2] at hle
          dsimp [k] at hle; rw [hc2_1] at hle; omega
        · have hc2_0 : c2 = 0 := ite_eq_right hp2
          have hf2 : (2 : ℕ).factorization p = 0 :=
            Nat.factorization_eq_zero_of_not_dvd fun hd2 ↦
              hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd2)
          rw [hf2, zero_add] at hle
          dsimp [k] at hle; rw [hc2_0] at hle; omega
      have hsub_or : ∀ x ∈ S,
          (p ^ (e - k) : ℤ) ∣ (x.val : ℤ) - (x0.val : ℤ) ∨
            (p ^ (e - k) : ℤ) ∣ (x.val : ℤ) + (x0.val : ℤ) := by
        intro x hx
        have hx_sq : x ^ 2 = (D : ZMod (p ^ e)) := (Finset.mem_filter.mp hx).2
        have hdvd_diff :
            ((p ^ e : ℕ) : ℤ) ∣ ((x.val : ℤ) - (x0.val : ℤ)) * ((x.val : ℤ) + (x0.val : ℤ)) := by
          have hz : (((x.val : ℤ) ^ 2 - (x0.val : ℤ) ^ 2 : ℤ) : ZMod (p ^ e)) = 0 := by
            push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hx_sq, hx0_sq, sub_self]
          have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ e)).mp hz
          convert hd using 1
          ring
        let a1 : ℤ := (x.val : ℤ) - (x0.val : ℤ)
        let a2 : ℤ := (x.val : ℤ) + (x0.val : ℤ)
        let d₁ := Int.gcd a1 ((p ^ e : ℕ) : ℤ)
        let d₂ := Int.gcd a2 ((p ^ e : ℕ) : ℤ)
        have hd1_nat : d₁ ∣ p ^ e :=
          Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right a1 ((p ^ e : ℕ) : ℤ))
        have hd2_nat : d₂ ∣ p ^ e :=
          Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right a2 ((p ^ e : ℕ) : ℤ))
        obtain ⟨i, _, hdi⟩ := (Nat.dvd_prime_pow hp).mp hd1_nat
        obtain ⟨j, _, hdj⟩ := (Nat.dvd_prime_pow hp).mp hd2_nat
        have he_le_ij : e ≤ i + j := by
          have hd_prod : ((p ^ e : ℕ) : ℤ) ∣ (d₁ : ℤ) * (d₂ : ℤ) := by
            have hb1 : (d₁ : ℤ) =
                a1 * Int.gcdA a1 ((p ^ e : ℕ) : ℤ) +
                  ((p ^ e : ℕ) : ℤ) * Int.gcdB a1 ((p ^ e : ℕ) : ℤ) :=
              Int.gcd_eq_gcd_ab a1 ((p ^ e : ℕ) : ℤ)
            have hb2 : (d₂ : ℤ) =
                a2 * Int.gcdA a2 ((p ^ e : ℕ) : ℤ) +
                  ((p ^ e : ℕ) : ℤ) * Int.gcdB a2 ((p ^ e : ℕ) : ℤ) :=
              Int.gcd_eq_gcd_ab a2 ((p ^ e : ℕ) : ℤ)
            have hexp : (a1 * Int.gcdA a1 ((p ^ e : ℕ) : ℤ) +
                    ((p ^ e : ℕ) : ℤ) * Int.gcdB a1 ((p ^ e : ℕ) : ℤ)) *
                  (a2 * Int.gcdA a2 ((p ^ e : ℕ) : ℤ) +
                    ((p ^ e : ℕ) : ℤ) * Int.gcdB a2 ((p ^ e : ℕ) : ℤ)) =
                (a1 * a2) * (Int.gcdA a1 ((p ^ e : ℕ) : ℤ) * Int.gcdA a2 ((p ^ e : ℕ) : ℤ)) +
                  ((p ^ e : ℕ) : ℤ) * (a1 * Int.gcdA a1 ((p ^ e : ℕ) : ℤ) *
                      Int.gcdB a2 ((p ^ e : ℕ) : ℤ) +
                    Int.gcdB a1 ((p ^ e : ℕ) : ℤ) * a2 * Int.gcdA a2 ((p ^ e : ℕ) : ℤ) +
                    ((p ^ e : ℕ) : ℤ) * Int.gcdB a1 ((p ^ e : ℕ) : ℤ) *
                      Int.gcdB a2 ((p ^ e : ℕ) : ℤ)) := by
              ring
            rw [hb1, hb2, hexp]
            exact dvd_add (hdvd_diff.mul_right _) (dvd_mul_right _ _)
          have hd_nat : p ^ e ∣ d₁ * d₂ := Int.natCast_dvd_natCast.mp hd_prod
          rw [hdi, hdj, ← pow_add] at hd_nat
          exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hd_nat
        have hmin_le_k : min i j ≤ k := by
          by_contra hgt
          have h1 : k + 1 ≤ min i j := by omega
          have hd1_m : (p ^ (k + 1) : ℤ) ∣ (d₁ : ℤ) :=
            Int.natCast_dvd_natCast.mpr (hdi ▸ Nat.pow_dvd_pow p (le_trans h1 (min_le_left i j)))
          have hd2_m : (p ^ (k + 1) : ℤ) ∣ (d₂ : ℤ) :=
            Int.natCast_dvd_natCast.mpr (hdj ▸ Nat.pow_dvd_pow p (le_trans h1 (min_le_right i j)))
          have ha1_m : (p ^ (k + 1) : ℤ) ∣ a1 := hd1_m.trans (Int.gcd_dvd_left a1 _)
          have ha2_m : (p ^ (k + 1) : ℤ) ∣ a2 := hd2_m.trans (Int.gcd_dvd_left a2 _)
          have h2x0_m : (p ^ (k + 1) : ℤ) ∣ (2 * x0.val : ℕ) := by
            have hsub : a2 - a1 = ((2 * x0.val : ℕ) : ℤ) := by dsimp [a1, a2]; ring
            exact hsub ▸ dvd_sub ha2_m ha1_m
          exact h2x0_ndvd (Int.natCast_dvd_natCast.mp h2x0_m)
        rcases le_or_gt i j with hij | hji
        · right
          have hjk : e - k ≤ j := by rw [min_eq_left hij] at hmin_le_k; omega
          exact (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hjk)).trans
            (hdj ▸ Int.gcd_dvd_left a2 _)
        · left
          have hik : e - k ≤ i := by rw [min_eq_right hji.le] at hmin_le_k; omega
          exact (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hik)).trans
            (hdi ▸ Int.gcd_dvd_left a1 _)
      let S1 := S.filter fun x ↦ (p ^ (e - k) : ℤ) ∣ (x.val : ℤ) - (x0.val : ℤ)
      let S2 := S.filter fun x ↦ (p ^ (e - k) : ℤ) ∣ (x.val : ℤ) + (x0.val : ℤ)
      have hS_sub : S ⊆ S1 ∪ S2 := fun x hx ↦
        Finset.mem_union.mpr (by
          rcases hsub_or x hx with h1 | h2
          · exact Or.inl (Finset.mem_filter.mpr ⟨hx, h1⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨hx, h2⟩))
      have hcard_half (c : ℤ) :
          #(S.filter fun x ↦ (p ^ (e - k) : ℤ) ∣ (x.val : ℤ) + c) ≤ p ^ k := by
        have hdek_pos : 0 < p ^ (e - k) := pow_pos hp.pos (e - k)
        refine (Finset.card_le_card_of_injOn (fun x ↦ x.val / p ^ (e - k))
          (fun x _ ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr ?_)) ?_).trans
          (by rw [Finset.card_range])
        · have hlt : x.val < p ^ (e - k) * p ^ k := by
            rw [← pow_add, add_comm, Nat.add_sub_cancel' hk_le_e]; exact ZMod.val_lt x
          exact Nat.div_lt_of_lt_mul hlt
        · intro x hx y hy hdiv
          have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
          have hy' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
          have hdvd_xy : (p ^ (e - k) : ℤ) ∣ (x.val : ℤ) - (y.val : ℤ) := by
            convert dvd_sub hx' hy' using 1; ring
          have h1 := Nat.div_add_mod x.val (p ^ (e - k))
          have h2 := Nat.div_add_mod y.val (p ^ (e - k))
          have hdiv' : x.val / p ^ (e - k) = y.val / p ^ (e - k) := hdiv
          have hsubZ : (x.val : ℤ) - (y.val : ℤ) =
              ((x.val % p ^ (e - k) : ℕ) : ℤ) - ((y.val % p ^ (e - k) : ℕ) : ℤ) := by
            have h1Z : (x.val : ℤ) =
                (p ^ (e - k) : ℤ) * (x.val / p ^ (e - k) : ℕ) + (x.val % p ^ (e - k) : ℕ) := by
              exact_mod_cast h1.symm
            have h2Z : (y.val : ℤ) =
                (p ^ (e - k) : ℤ) * (y.val / p ^ (e - k) : ℕ) + (y.val % p ^ (e - k) : ℕ) := by
              exact_mod_cast h2.symm
            rw [h1Z, h2Z, hdiv']
            ring
          rw [hsubZ] at hdvd_xy
          have hx_lt : ((x.val % p ^ (e - k) : ℕ) : ℤ) < (p ^ (e - k) : ℤ) :=
            Int.ofNat_lt.mpr (Nat.mod_lt x.val hdek_pos)
          have hy_lt : ((y.val % p ^ (e - k) : ℕ) : ℤ) < (p ^ (e - k) : ℤ) :=
            Int.ofNat_lt.mpr (Nat.mod_lt y.val hdek_pos)
          have hx_nn : (0 : ℤ) ≤ ((x.val % p ^ (e - k) : ℕ) : ℤ) := Int.natCast_nonneg _
          have hy_nn : (0 : ℤ) ≤ ((y.val % p ^ (e - k) : ℕ) : ℤ) := Int.natCast_nonneg _
          have hmod_eq : x.val % p ^ (e - k) = y.val % p ^ (e - k) := by
            obtain ⟨q, hq⟩ := hdvd_xy
            have hq0 : q = 0 := by
              rcases lt_trichotomy q 0 with hqn | rfl | hqp
              · have hqle : q ≤ -1 := by omega
                have hneg : (p ^ (e - k) : ℤ) * q ≤ -(p ^ (e - k) : ℤ) := by
                  nlinarith [show (0 : ℤ) ≤ (p ^ (e - k) : ℤ) by positivity]
                linarith
              · rfl
              · have hqge : 1 ≤ q := by omega
                have hpos : (p ^ (e - k) : ℤ) ≤ (p ^ (e - k) : ℤ) * q := by
                  nlinarith [show (0 : ℤ) ≤ (p ^ (e - k) : ℤ) by positivity]
                linarith
            rw [hq0, mul_zero] at hq
            exact Int.ofNat.inj (sub_eq_zero.mp hq)
          have hval_eq : x.val = y.val := by rw [← h1, ← h2, hdiv', hmod_eq]
          exact ZMod.val_injective (p ^ e) hval_eq
      have hS1_le : #S1 ≤ p ^ k := by
        simpa [S1, sub_eq_add_neg] using hcard_half (-x0.val)
      have hS2_le : #S2 ≤ p ^ k := hcard_half x0.val
      have hpk_le : p ^ k ≤ (if p = 2 then 2 else 1) * p ^ a := by
        by_cases hp2 : p = 2
        · subst hp2
          have hc2_1 : c2 = 1 := ite_eq_left rfl
          have hk_eq : k = 1 + a / 2 := by simp [k, hc2_1]
          rw [hk_eq, pow_add, pow_one, ite_eq_left rfl]
          exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (Nat.div_le_self a 2))
        · have hc2_0 : c2 = 0 := ite_eq_right hp2
          have hk_eq : k = a / 2 := by simp [k, hc2_0]
          rw [hk_eq, ite_eq_right hp2, one_mul]
          exact Nat.pow_le_pow_right hp.pos (Nat.div_le_self a 2)
      calc #S ≤ #(S1 ∪ S2) := Finset.card_le_card hS_sub
        _ ≤ #S1 + #S2 := Finset.card_union_le _ _
        _ ≤ p ^ k + p ^ k := add_le_add hS1_le hS2_le
        _ = 2 * p ^ k := (two_mul _).symm
        _ ≤ 2 * ((if p = 2 then 2 else 1) * p ^ a) := Nat.mul_le_mul_left 2 hpk_le
        _ = 2 * (if p = 2 then 2 else 1) * p ^ a := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
      exact Nat.zero_le _

private theorem sqRoots_zmod_card_le {N : ℕ} (hN : 1 ≤ N) {D : ℤ} (hD : D ≠ 0) :
    let : NeZero N := ⟨by omega⟩
    #{x : ZMod N | x ^ 2 = (D : ZMod N)} ≤
      (if 2 ∣ N then 2 else 1) * 2 ^ N.primeFactors.card * N.gcd D.natAbs := by
  classical
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    let : NeZero N := ⟨by omega⟩
    rcases eq_or_lt_of_le hN with rfl | hN1
    · calc #{x : ZMod 1 | x ^ 2 = (D : ZMod 1)}
          ≤ Fintype.card (ZMod 1) := Finset.card_filter_le _ _
        _ = 1 := ZMod.card 1
        _ ≤ (if 2 ∣ 1 then 2 else 1) * 2 ^ (1 : ℕ).primeFactors.card * (1 : ℕ).gcd D.natAbs := by
            simp
    · let p := N.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      let e := N.factorization p
      have he1 : 1 ≤ e := hp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd N)
      let M := ordCompl[p] N
      have hM_pos : 1 ≤ M := Nat.ordCompl_pos p (by omega)
      let : NeZero (p ^ e) := ⟨(pow_pos hp.pos e).ne'⟩
      let : NeZero M := ⟨by omega⟩
      have hN_eq : p ^ e * M = N := Nat.ordProj_mul_ordCompl_eq_self N p
      have hcop : (p ^ e).Coprime M :=
        (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp (by omega))).pow_left e
      have hM_lt : M < N := by
        have hpe1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
        calc M = 1 * M := (one_mul M).symm
          _ < p ^ e * M := Nat.mul_lt_mul_of_pos_right hpe1 hM_pos
          _ = N := hN_eq
      have hih := ih M hM_lt hM_pos
      have hbij : #{x : ZMod N | x ^ 2 = (D : ZMod N)} =
          #{x : ZMod (p ^ e) | x ^ 2 = (D : ZMod (p ^ e))} *
            #{y : ZMod M | y ^ 2 = (D : ZMod M)} := by
        rw [← Finset.card_product]
        let eCast : ZMod N ≃+* ZMod (p ^ e * M) := ZMod.ringEquivCongr hN_eq.symm
        let eCRT := eCast.trans (ZMod.chineseRemainder hcop)
        refine Finset.card_nbij' (fun x ↦ eCRT x) (fun q ↦ eCRT.symm q) ?_ ?_ ?_ ?_
        · intro x hx
          have hx' : x ^ 2 = (D : ZMod N) := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
          have hmap : eCRT (x ^ 2) = eCRT (D : ZMod N) := congrArg eCRT hx'
          rw [map_pow, map_intCast] at hmap
          exact Finset.mem_coe.mpr (Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst hmap⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.snd hmap⟩⟩)
        · intro q hq
          obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hq)
          have h1 : q.1 ^ 2 = (D : ZMod (p ^ e)) := (Finset.mem_filter.mp hq1).2
          have h2 : q.2 ^ 2 = (D : ZMod M) := (Finset.mem_filter.mp hq2).2
          have hpair : eCRT ((eCRT.symm q) ^ 2) = eCRT (D : ZMod N) := by
            rw [map_pow, eCRT.apply_symm_apply, map_intCast]
            exact Prod.ext h1 h2
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, eCRT.injective hpair⟩)
        · intro x _; simp
        · intro q _; simp
      have hpe_le := sqRoots_zmod_prime_pow_card_le hp he1 hD
      have hpf : N.primeFactors.card = M.primeFactors.card + 1 := by
        rw [← hN_eq, hcop.primeFactors_mul, Nat.primeFactors_pow p (by omega), hp.primeFactors,
          Finset.card_union_of_disjoint]
        · simp [add_comm]
        · rw [Finset.disjoint_singleton_left]
          intro hpm
          exact Nat.not_dvd_ordCompl hp (by omega) (Nat.dvd_of_mem_primeFactors hpm)
      have hgcd : (p ^ e).gcd D.natAbs * M.gcd D.natAbs = N.gcd D.natAbs := by
        rw [Nat.gcd_comm (p ^ e), Nat.gcd_comm M, Nat.gcd_comm N, ← hN_eq]
        exact (hcop.gcd_mul D.natAbs).symm
      have h2_eq : (if p = 2 then 2 else 1) * (if 2 ∣ M then 2 else 1) =
          if 2 ∣ N then 2 else 1 := by
        by_cases hp2 : p = 2
        · have h2N : 2 ∣ N := hp2 ▸ Nat.minFac_dvd N
          have hn2M : ¬ 2 ∣ M := hp2 ▸ Nat.not_dvd_ordCompl hp (by omega)
          simp [hp2, h2N, hn2M]
        · have h2pe : ¬ 2 ∣ p ^ e := fun hd ↦ hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two
            hp).mp (Nat.Prime.dvd_of_dvd_pow Nat.prime_two hd)).symm
          have h2NM : 2 ∣ N ↔ 2 ∣ M := by
            rw [← hN_eq]
            exact ⟨fun hd ↦ (Nat.prime_two.dvd_mul.mp hd).resolve_left h2pe,
              fun hd ↦ hd.mul_left _⟩
          by_cases h2M : 2 ∣ M <;> simp [hp2, h2NM, h2M]
      calc #{x : ZMod N | x ^ 2 = (D : ZMod N)}
          = #{x : ZMod (p ^ e) | x ^ 2 = (D : ZMod (p ^ e))} *
              #{y : ZMod M | y ^ 2 = (D : ZMod M)} := hbij
        _ ≤ (2 * (if p = 2 then 2 else 1) * (p ^ e).gcd D.natAbs) *
              ((if 2 ∣ M then 2 else 1) * 2 ^ M.primeFactors.card * M.gcd D.natAbs) :=
            Nat.mul_le_mul hpe_le hih
        _ = ((if p = 2 then 2 else 1) * (if 2 ∣ M then 2 else 1)) *
              (2 * 2 ^ M.primeFactors.card) * ((p ^ e).gcd D.natAbs * M.gcd D.natAbs) := by ring
        _ = (if 2 ∣ N then 2 else 1) * 2 ^ N.primeFactors.card * N.gcd D.natAbs := by
            rw [h2_eq, hpf, pow_succ', hgcd]

private theorem card_modRootFinset_le_mul_card_divisors {D : ℤ} (hD : D ≠ 0)
    (hD4 : D % 4 = 0 ∨ D % 4 = 1) {m : ℕ} (hm : 1 ≤ m) :
    #(modRootFinset D m) ≤ 4 * D.natAbs * m.divisors.card := by
  have h4m : 1 ≤ 4 * m := by omega
  let : NeZero (4 * m) := ⟨by omega⟩
  have hinj : Set.InjOn (fun r : ℕ ↦ ((2 * (r : ℤ) + discrParity D : ℤ) : ZMod (4 * m)))
      (modRootFinset D m : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have hr₁m := (mem_modRootFinset.mp (Finset.mem_coe.mp hr₁)).1
    have hr₂m := (mem_modRootFinset.mp (Finset.mem_coe.mp hr₂)).1
    have hdiff : ((2 * ((r₁ : ℤ) - (r₂ : ℤ)) : ℤ) : ZMod (4 * m)) = 0 := by
      have h1 : (((2 * (r₁ : ℤ) + discrParity D) - (2 * (r₂ : ℤ) + discrParity D) : ℤ) :
          ZMod (4 * m)) = 0 := by
        rw [Int.cast_sub]; exact sub_eq_zero.mpr heq
      convert h1 using 2; ring
    have hdvd : ((4 * m : ℕ) : ℤ) ∣ 2 * ((r₁ : ℤ) - (r₂ : ℤ)) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (4 * m)).mp hdiff
    obtain ⟨q, hq⟩ := hdvd
    have hq2 : 2 * (m : ℤ) * q = (r₁ : ℤ) - (r₂ : ℤ) := by
      push_cast at hq; linarith
    have hq0 : q = 0 := by
      rcases lt_trichotomy q 0 with hqn | rfl | hqp
      · nlinarith [show (m : ℤ) ≥ 1 from by exact_mod_cast hm]
      · rfl
      · nlinarith [show (m : ℤ) ≥ 1 from by exact_mod_cast hm]
    rw [hq0, mul_zero] at hq2
    omega
  have himg : ∀ r ∈ (modRootFinset D m : Set ℕ),
      ((2 * (r : ℤ) + discrParity D : ℤ) : ZMod (4 * m)) ∈
        ((Finset.univ : Finset (ZMod (4 * m))).filter fun x ↦ x ^ 2 = (D : ZMod (4 * m))) := by
    intro r hr
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hdvd_m := (mem_modRootFinset.mp (Finset.mem_coe.mp hr)).2
    have h4dvd : ((4 * m : ℕ) : ℤ) ∣ (2 * (r : ℤ) + discrParity D) ^ 2 - D := by
      rw [← four_mul_normPoly hD4 r]
      push_cast; exact mul_dvd_mul_left 4 hdvd_m
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (4 * m)).mpr h4dvd
    rw [Int.cast_sub, Int.cast_pow] at hz
    exact sub_eq_zero.mp hz
  have hcard1 : #(modRootFinset D m) ≤
      #{x : ZMod (4 * m) | x ^ 2 = (D : ZMod (4 * m))} :=
    Finset.card_le_card_of_injOn _ himg hinj
  have hcard2 := sqRoots_zmod_card_le h4m hD
  have hpf4m : (4 * m).primeFactors ⊆ insert 2 m.primeFactors := by
    intro p hp
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    rcases hp_pr.dvd_mul.mp hpd with h2 | hm_dvd
    · have hp2 : p = 2 :=
        (Nat.prime_dvd_prime_iff_eq hp_pr Nat.prime_two).mp (hp_pr.dvd_of_dvd_pow (n := 2) h2)
      rw [hp2]; exact Finset.mem_insert_self 2 _
    · exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hp_pr, hm_dvd, by omega⟩)
  have hpf_le : (4 * m).primeFactors.card ≤ m.primeFactors.card + 1 :=
    (Finset.card_le_card hpf4m).trans (Finset.card_insert_le 2 m.primeFactors)
  have h2pow_le : 2 ^ m.primeFactors.card ≤ m.divisors.card := by
    have hprod_eq : ∏ _p ∈ m.primeFactors, 2 = 2 ^ m.primeFactors.card := by simp
    rw [← hprod_eq, Nat.card_divisors (by omega)]
    refine Finset.prod_le_prod fun p hp ↦ ?_
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hf1 : 1 ≤ m.factorization p :=
      hpr.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
    omega
  have hgcd_le : (4 * m).gcd D.natAbs ≤ D.natAbs :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hD)) (Nat.gcd_dvd_right _ _)
  have hif_le : (if 2 ∣ 4 * m then 2 else 1) ≤ 2 := by split_ifs <;> decide
  calc #(modRootFinset D m)
      ≤ #{x : ZMod (4 * m) | x ^ 2 = (D : ZMod (4 * m))} := hcard1
    _ ≤ (if 2 ∣ 4 * m then 2 else 1) * 2 ^ (4 * m).primeFactors.card * (4 * m).gcd D.natAbs :=
        hcard2
    _ ≤ 2 * 2 ^ (m.primeFactors.card + 1) * D.natAbs :=
        Nat.mul_le_mul (Nat.mul_le_mul hif_le (Nat.pow_le_pow_right (by decide) hpf_le)) hgcd_le
    _ = 4 * D.natAbs * 2 ^ m.primeFactors.card := by rw [pow_succ']; ring
    _ ≤ 4 * D.natAbs * m.divisors.card := Nat.mul_le_mul_left _ h2pow_le

private theorem eq_T_zpow_mul_of_bottom_eq {γ₁ γ₂ : SL(2, ℤ)}
    (h10 : γ₂ 1 0 = γ₁ 1 0) (h11 : γ₂ 1 1 = γ₁ 1 1) :
    ∃ k : ℤ, γ₂ = ModularGroup.T ^ k * γ₁ := by
  set M : SL(2, ℤ) := γ₂ * γ₁⁻¹
  have hmul10 := congrArg (fun g : SL(2, ℤ) ↦ g 1 0) (mul_inv_cancel γ₁)
  have hmul11 := congrArg (fun g : SL(2, ℤ) ↦ g 1 1) (mul_inv_cancel γ₁)
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
    Matrix.one_apply_eq] at hmul10 hmul11
  have hM10 : M 1 0 = 0 := by
    simp only [M, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, h10, h11]
    exact hmul10
  have hM11 : M 1 1 = 1 := by
    simp only [M, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, h10, h11]
    exact hmul11
  have hM00 : M 0 0 = 1 := by
    have hdet := Matrix.det_fin_two (M : Matrix (Fin 2) (Fin 2) ℤ)
    have hdet1 : (M : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := M.property
    rw [hM10, hM11] at hdet; linarith
  refine ⟨M 0 1, ?_⟩
  have hMT : ModularGroup.T ^ (M 0 1) = M := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, hM00, hM10, hM11]
  rw [hMT]; simp [M]

private theorem card_primReprShell_le {f : BinaryQuadraticForm ℤ} (ha : 0 < f.a)
    (hD : f.discrim < 0) {m : ℕ} (hm : 1 ≤ m) :
    #((f.reprShell m).filter fun v ↦ IsCoprime v.1 v.2) ≤
      6 * #(modRootFinset f.discrim m) := by
  let P : Set SL(2, ℤ) :=
    {γ | ∃ r ∈ f.equivModRootFinset m, γ • f = primeNormForm f.discrim m r}
  let primShell := (f.reprShell m).filter fun v ↦ IsCoprime v.1 v.2
  have hfin_stab : (MulAction.stabilizer SL(2, ℤ) f).carrier.Finite :=
    finite_stabilizer_of_discrim_lt_zero hD
  have hbij1 : Function.Bijective (fun γ : P ↦
      (⟨(γ.val.val 1 1, -γ.val.val 1 0), by
        obtain ⟨r, -, hγ⟩ := γ.property
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨(mem_reprShell_iff_of_posDef ha hD).mpr ?_, ?_⟩)
        · calc
            f.eval (γ.val.val 1 1) (-γ.val.val 1 0) = (γ.val • f).eval 1 0 := by
              rw [eval_smul]; simp
            _ = (m : ℤ) := by rw [eval_one_zero, hγ, primeNormForm_a]
        · refine ⟨γ.val.val 0 0, γ.val.val 0 1, ?_⟩
          have hdet := Matrix.det_fin_two (γ.val.val : Matrix (Fin 2) (Fin 2) ℤ)
          have hdet1 : (γ.val.val : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := γ.val.property
          dsimp only
          linarith⟩ : ↥(primShell : Set (ℤ × ℤ)))) := by
    constructor
    · rintro ⟨γ₁, r₁, hr₁, hγ₁⟩ ⟨γ₂, r₂, hr₂, hγ₂⟩ heq
      have hpair := Prod.mk.inj (congrArg Subtype.val heq); dsimp only at hpair
      obtain ⟨k, hk⟩ := eq_T_zpow_mul_of_bottom_eq (by linarith [hpair.2]) hpair.1.symm
      have hb_eq : (γ₂ • f).b = (ModularGroup.T ^ k • (γ₁ • f)).b := by rw [hk, mul_smul]
      rw [hγ₁, hγ₂, T_zpow_smul, primeNormForm_a, primeNormForm_b, primeNormForm_b] at hb_eq
      dsimp only at hb_eq
      have hr₁m := (mem_modRootFinset.mp (mem_equivModRootFinset.mp hr₁).1).1
      have hr₂m := (mem_modRootFinset.mp (mem_equivModRootFinset.mp hr₂).1).1
      have hmk : (m : ℤ) * k = (r₁ : ℤ) - (r₂ : ℤ) := by linarith
      have hk0 : k = 0 := by
        rcases lt_trichotomy k 0 with hkn | rfl | hkp
        · nlinarith [show (m : ℤ) ≥ 1 from by exact_mod_cast hm]
        · rfl
        · nlinarith [show (m : ℤ) ≥ 1 from by exact_mod_cast hm]
      exact Subtype.ext (by dsimp only; rw [hk, hk0, zpow_zero, one_mul])
    · rintro ⟨⟨s, t⟩, hst⟩
      have hst_mem := Finset.mem_filter.mp (Finset.mem_coe.mp hst)
      have heval : f.eval s t = (m : ℤ) := (mem_reprShell_iff_of_posDef ha hD).mp hst_mem.1
      have hcop : IsCoprime s t := hst_mem.2
      obtain ⟨u, v, huv⟩ := hcop
      let γ₀ : SL(2, ℤ) := ⟨Matrix.of ![![u, v], ![-t, s]], by
        simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination huv⟩
      have hγ₀a : (γ₀ • f).a = (m : ℤ) := by
        rw [← eval_one_zero, eval_smul]; simpa [γ₀] using heval
      have hpar : ((γ₀ • f).b - discrParity f.discrim) % 2 = 0 := by
        have hmod := Int.discrim_emod_four (γ₀ • f).a (γ₀ • f).b (γ₀ • f).c
        rw [← discrim_def, discrim_smul] at hmod; rw [discrParity_def]
        rcases f.discrim_emod_four_eq_zero_or_one with h4 | h4 <;> simp [h4] at hmod ⊢ <;> omega
      set m0 : ℤ := ((γ₀ • f).b - discrParity f.discrim) / 2
      have hm0 : (γ₀ • f).b = 2 * m0 + discrParity f.discrim := by omega
      have hm_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
      set k : ℤ := m0 / (m : ℤ)
      set r : ℕ := (m0 % (m : ℤ)).toNat
      have hr_lt : r < m := by
        have := Int.emod_nonneg m0 hm_pos.ne'; have := Int.emod_lt_of_pos m0 hm_pos; omega
      have hr_eq : (r : ℤ) = m0 - (m : ℤ) * k := by
        linarith [Int.toNat_of_nonneg (Int.emod_nonneg m0 hm_pos.ne'), Int.mul_ediv_add_emod m0 m]
      set γ : SL(2, ℤ) := ModularGroup.T ^ k * γ₀
      have hγa : (γ • f).a = (m : ℤ) := by rw [mul_smul, T_zpow_smul, hγ₀a]
      have hγb : (γ • f).b = 2 * (r : ℤ) + discrParity f.discrim := by
        rw [mul_smul, T_zpow_smul, hγ₀a, hm0, hr_eq]; dsimp only; ring
      have hmc : (m : ℤ) * (γ • f).c = normPoly f.discrim r := by
        have hd := discrim_smul γ f; rw [discrim_def, _root_.discrim, hγa, hγb] at hd
        linarith [four_mul_normPoly f.discrim_emod_four_eq_zero_or_one r]
      have hγ_form : γ • f = primeNormForm f.discrim m r := by
        ext
        exacts [hγa, hγb, by rw [primeNormForm_c, ← hmc, Int.mul_ediv_cancel_left _ hm_pos.ne']]
      refine ⟨⟨γ, r, mem_equivModRootFinset.mpr
          ⟨mem_modRootFinset.mpr ⟨hr_lt, ⟨_, hmc.symm⟩⟩, ⟨γ, hγ_form⟩⟩, hγ_form⟩,
        Subtype.ext (Prod.ext ?_ ?_)⟩
      · change ((ModularGroup.T ^ k * γ₀ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = s
        rw [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow]
        simp [γ₀, Matrix.mul_apply, Fin.sum_univ_two]
      · change -(((ModularGroup.T ^ k * γ₀ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0) = t
        rw [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow]
        simp [γ₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hbij2 : Function.Bijective (fun x : ↥(f.equivModRootFinset m) ×
      ↥(MulAction.stabilizer SL(2, ℤ) f) ↦
      (⟨Classical.choose (mem_equivModRootFinset.mp x.1.property).2 * x.2.val, x.1.val,
        x.1.property, by
        rw [mul_smul, MulAction.mem_stabilizer_iff.mp x.2.property]
        exact Classical.choose_spec (mem_equivModRootFinset.mp x.1.property).2⟩ : P)) := by
    constructor
    · rintro ⟨⟨r₁, hr₁⟩, ⟨σ₁, hσ₁⟩⟩ ⟨⟨r₂, hr₂⟩, ⟨σ₂, hσ₂⟩⟩ heq
      have hmat := congrArg Subtype.val heq; dsimp only at hmat
      have hforms : primeNormForm f.discrim m r₁ = primeNormForm f.discrim m r₂ := by
        calc primeNormForm f.discrim m r₁
            = (Classical.choose (mem_equivModRootFinset.mp hr₁).2 * σ₁) • f := by
                rw [mul_smul, MulAction.mem_stabilizer_iff.mp hσ₁]
                exact (Classical.choose_spec (mem_equivModRootFinset.mp hr₁).2).symm
          _ = primeNormForm f.discrim m r₂ := by
                rw [hmat, mul_smul, MulAction.mem_stabilizer_iff.mp hσ₂]
                exact Classical.choose_spec (mem_equivModRootFinset.mp hr₂).2
      have hr_eq : r₁ = r₂ := by
        have hb := congrArg BinaryQuadraticForm.b hforms; simp only [primeNormForm_b] at hb; omega
      subst hr_eq; exact Prod.ext rfl (Subtype.ext (mul_left_cancel hmat))
    · rintro ⟨γ, r, hr, hγ⟩
      set γ_r := Classical.choose (mem_equivModRootFinset.mp hr).2
      have hstab : γ_r⁻¹ * γ ∈ MulAction.stabilizer SL(2, ℤ) f := by
        rw [MulAction.mem_stabilizer_iff, mul_smul, hγ,
          ← Classical.choose_spec (mem_equivModRootFinset.mp hr).2, inv_smul_smul]
      exact ⟨(⟨r, hr⟩, ⟨γ_r⁻¹ * γ, hstab⟩), Subtype.ext (mul_inv_cancel_left γ_r γ)⟩
  have hcard_eq : #primShell = Nat.card (MulAction.stabilizer SL(2, ℤ) f) *
      #(f.equivModRootFinset m) := by
    have h1 := (Nat.card_eq_of_bijective _ hbij1).trans (Nat.card_eq_finsetCard _)
    have h2 := Nat.card_eq_of_bijective _ hbij2
    rw [← h1, ← h2, Nat.card_prod, Nat.card_eq_finsetCard, mul_comm]
  rw [hcard_eq]
  exact Nat.mul_le_mul (card_stabilizer_le_six hD)
    (Finset.card_le_card (equivModRootFinset_subset_modRootFinset f m))

/-- Universal polynomial-divisor bound on representation numbers of any positive-definite
integral binary quadratic form `f` (`0 < f.a`, `f.discrim < 0`):
`f.reprCount n ≤ 24 * (-f.discrim).natAbs * n.divisors.card ^ 2` for every `n ≥ 1`. -/
public theorem reprCount_le_mul_card_divisors_sq {f : BinaryQuadraticForm ℤ} (ha : 0 < f.a)
    (hD : f.discrim < 0) {n : ℕ} (hn : 1 ≤ n) :
    f.reprCount n ≤ 24 * (-f.discrim).natAbs * n.divisors.card ^ 2 := by
  let prim (m : ℕ) := (f.reprShell m).filter fun v ↦ IsCoprime v.1 v.2
  let sqDivs := n.divisors.filter fun g ↦ g ^ 2 ∣ n
  have hmap : f.reprShell n ⊆
      (sqDivs.biUnion fun g ↦
        (prim (n / g ^ 2)).image fun v ↦ (v.1 * (g : ℤ), v.2 * (g : ℤ))) := by
    intro ⟨x, y⟩ hxy
    have hev := (mem_reprShell_iff_of_posDef ha hD).mp hxy
    have hne : x ≠ 0 ∨ y ≠ 0 := by
      by_contra! h0; rcases h0 with ⟨rfl, rfl⟩
      simp [eval_def] at hev; omega
    obtain ⟨u, v, huv, hx, hy, hscale⟩ := exists_isCoprime_eval_eq_gcd_sq_mul f x y hne
    set g := Int.gcd x y
    have hg_pos : 0 < g := by
      rcases hne with hx0 | hy0
      · exact Int.gcd_pos_of_ne_zero_left y hx0
      · exact Int.gcd_pos_of_ne_zero_right x hy0
    have hgsq_dvd : g ^ 2 ∣ n := by
      rw [← Int.natCast_dvd_natCast, Nat.cast_pow, ← hev, hscale]
      exact dvd_mul_right _ _
    have hg_dvd : g ∣ n := (dvd_pow_self g two_ne_zero).trans hgsq_dvd
    have heval_uv : f.eval u v = ((n / g ^ 2 : ℕ) : ℤ) := by
      have h1 : (g : ℤ) ^ 2 * f.eval u v = (g : ℤ) ^ 2 * ((n / g ^ 2 : ℕ) : ℤ) := by
        rw [← hscale, hev, ← Nat.cast_pow, ← Nat.cast_mul, Nat.mul_div_cancel' hgsq_dvd]
      exact mul_left_cancel₀ (pow_ne_zero 2 (Int.natCast_ne_zero.mpr hg_pos.ne')) h1
    refine Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hg_dvd, by omega⟩, hgsq_dvd⟩,
      Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr
        ⟨(mem_reprShell_iff_of_posDef ha hD).mpr heval_uv, huv⟩, Prod.ext hx.symm hy.symm⟩⟩
  have hle_sum : f.reprCount n ≤ ∑ g ∈ sqDivs, #(prim (n / g ^ 2)) := by
    rw [reprCount_def]
    calc #(f.reprShell n)
        ≤ #(sqDivs.biUnion fun g ↦
            (prim (n / g ^ 2)).image fun v ↦ (v.1 * (g : ℤ), v.2 * (g : ℤ))) :=
          Finset.card_le_card hmap
      _ ≤ ∑ g ∈ sqDivs, #((prim (n / g ^ 2)).image fun v ↦ (v.1 * (g : ℤ), v.2 * (g : ℤ))) :=
          Finset.card_biUnion_le
      _ ≤ ∑ g ∈ sqDivs, #(prim (n / g ^ 2)) :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
  have hterm_le : ∀ g ∈ sqDivs,
      #(prim (n / g ^ 2)) ≤ 24 * (-f.discrim).natAbs * n.divisors.card := by
    intro g hg
    obtain ⟨hg_div, hgsq⟩ := Finset.mem_filter.mp hg
    have hm1 : 1 ≤ n / g ^ 2 := Nat.div_pos (Nat.le_of_dvd (by omega) hgsq)
      (pow_pos (Nat.pos_of_mem_divisors hg_div) 2)
    have hm_dvd : n / g ^ 2 ∣ n := Nat.div_dvd_of_dvd hgsq
    have hdiv_le : (n / g ^ 2).divisors.card ≤ n.divisors.card :=
      Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) hm_dvd)
    have hDne : f.discrim ≠ 0 := hD.ne
    have hD_abs : f.discrim.natAbs = (-f.discrim).natAbs := (Int.natAbs_neg f.discrim).symm
    calc #(prim (n / g ^ 2))
        ≤ 6 * #(modRootFinset f.discrim (n / g ^ 2)) := card_primReprShell_le ha hD hm1
      _ ≤ 6 * (4 * f.discrim.natAbs * (n / g ^ 2).divisors.card) :=
          Nat.mul_le_mul_left 6 (card_modRootFinset_le_mul_card_divisors hDne
            f.discrim_emod_four_eq_zero_or_one hm1)
      _ = 24 * (-f.discrim).natAbs * (n / g ^ 2).divisors.card := by rw [hD_abs]; ring
      _ ≤ 24 * (-f.discrim).natAbs * n.divisors.card := Nat.mul_le_mul_left _ hdiv_le
  calc f.reprCount n
      ≤ ∑ g ∈ sqDivs, #(prim (n / g ^ 2)) := hle_sum
    _ ≤ ∑ _g ∈ sqDivs, (24 * (-f.discrim).natAbs * n.divisors.card) :=
        Finset.sum_le_sum hterm_le
    _ = sqDivs.card * (24 * (-f.discrim).natAbs * n.divisors.card) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ n.divisors.card * (24 * (-f.discrim).natAbs * n.divisors.card) :=
        Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
    _ = 24 * (-f.discrim).natAbs * n.divisors.card ^ 2 := by ring

/-- For any positive-definite integral binary quadratic form `f` (`0 < f.a`, `f.discrim < 0`),
`k ≥ 1`, and `s ∈ ℂ`, the `k`-th Epstein zeta moment `Z_{f, k}(s) = ∑_{n=1}^∞ r_f(n)^k / n^s`
(via Mathlib's `LSeries`). -/
@[expose] public noncomputable def epsteinZetaMoment (f : BinaryQuadraticForm ℤ) (k : ℕ)
    (s : ℂ) : ℂ :=
  LSeries (fun n ↦ (f.reprCount n : ℂ) ^ k) s

/-- Defining formula for `TauCeti.BinaryQuadraticForm.epsteinZetaMoment`. -/
public theorem epsteinZetaMoment_def (f : BinaryQuadraticForm ℤ) (k : ℕ) (s : ℂ) :
    epsteinZetaMoment f k s = LSeries (fun n ↦ (f.reprCount n : ℂ) ^ k) s := rfl

/-- The Epstein zeta function `Z_f(s) = Z_{f, 1}(s) = ∑_{n=1}^∞ r_f(n) / n^s`. -/
@[expose] public noncomputable def epsteinZeta (f : BinaryQuadraticForm ℤ) (s : ℂ) : ℂ :=
  epsteinZetaMoment f 1 s

/-- Defining formula for `TauCeti.BinaryQuadraticForm.epsteinZeta`. -/
public theorem epsteinZeta_def (f : BinaryQuadraticForm ℤ) (s : ℂ) :
    epsteinZeta f s = epsteinZetaMoment f 1 s := rfl

/-- Absolute convergence of `Z_{f, k}(s)` on the half-plane `1 < s.re` for every positive-definite
integral binary quadratic form `f` (`0 < f.a`, `f.discrim < 0`) and every `k : ℕ` (in fact
for `k = 0` as well, since `LSeriesSummable 1 s` holds for `1 < s.re`). -/
public theorem LSeriesSummable_reprCount_pow {f : BinaryQuadraticForm ℤ} (ha : 0 < f.a)
    (hD : f.discrim < 0) (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (f.reprCount n : ℂ) ^ k) s := by
  let δ : ℝ := (s.re - 1) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let ε : ℝ := if k = 0 then δ else δ / (2 * (k : ℝ))
  have hε : 0 < ε := by
    dsimp [ε]
    split_ifs with hk
    · exact hδ
    · positivity
  obtain ⟨C, hC_pos, hC⟩ := TauCeti.exists_pos_card_divisors_le_rpow hε
  let M : ℝ := (24 * ((-f.discrim).natAbs : ℝ) * C ^ 2) ^ k
  have hsigma : 1 < s.re - δ := by dsimp [δ]; linarith
  have hbase : Summable (fun n : ℕ ↦ M * ((n : ℝ) ^ (s.re - δ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr hsigma).mul_left M
  rw [LSeriesSummable]
  refine Summable.of_norm_bounded hbase fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [LSeries.term_zero, norm_zero]
    positivity
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  rw [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_pow, Complex.norm_natCast,
    Complex.norm_natCast_cpow_of_pos hn1]
  have hrep_le : (f.reprCount n : ℝ) ≤
      24 * ((-f.discrim).natAbs : ℝ) * C ^ 2 * (n : ℝ) ^ (2 * ε) := by
    have h1 : (f.reprCount n : ℝ) ≤
        24 * ((-f.discrim).natAbs : ℝ) * ((n.divisors.card : ℝ) ^ 2) := by
      exact_mod_cast reprCount_le_mul_card_divisors_sq ha hD hn1
    have h2 : (n.divisors.card : ℝ) ^ 2 ≤ (C * (n : ℝ) ^ ε) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (hC n) 2
    have h3 : (C * (n : ℝ) ^ ε) ^ 2 = C ^ 2 * (n : ℝ) ^ (2 * ε) := by
      rw [mul_pow, ← Real.rpow_two ((n : ℝ) ^ ε), ← Real.rpow_mul hn_pos.le]
      congr 2; ring
    calc (f.reprCount n : ℝ)
        ≤ 24 * ((-f.discrim).natAbs : ℝ) * ((n.divisors.card : ℝ) ^ 2) := h1
      _ ≤ 24 * ((-f.discrim).natAbs : ℝ) * (C ^ 2 * (n : ℝ) ^ (2 * ε)) := by
          gcongr; exact h2.trans_eq h3
      _ = 24 * ((-f.discrim).natAbs : ℝ) * C ^ 2 * (n : ℝ) ^ (2 * ε) := by ring
  have hpow_le : (f.reprCount n : ℝ) ^ k ≤ M * (n : ℝ) ^ δ := by
    by_cases hk0 : k = 0
    · subst hk0
      simp only [pow_zero, M, one_mul]
      exact Real.one_le_rpow (by exact_mod_cast hn1 : (1 : ℝ) ≤ (n : ℝ)) hδ.le
    · have h2kε : (2 * ε) * (k : ℝ) = δ := by
        dsimp [ε]; rw [ite_eq_right hk0]; field_simp
      calc (f.reprCount n : ℝ) ^ k
          ≤ (24 * ((-f.discrim).natAbs : ℝ) * C ^ 2 * (n : ℝ) ^ (2 * ε)) ^ k :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hrep_le k
        _ = M * ((n : ℝ) ^ (2 * ε)) ^ (k : ℝ) := by
            rw [mul_pow, Real.rpow_natCast]
        _ = M * (n : ℝ) ^ ((2 * ε) * (k : ℝ)) := by
            rw [← Real.rpow_mul hn_pos.le]
        _ = M * (n : ℝ) ^ δ := by rw [h2kε]
  rw [div_eq_mul_inv]
  calc (f.reprCount n : ℝ) ^ k * ((n : ℝ) ^ s.re)⁻¹
      ≤ (M * (n : ℝ) ^ δ) * ((n : ℝ) ^ s.re)⁻¹ := by gcongr
    _ = M * ((n : ℝ) ^ (s.re - δ))⁻¹ := by
        rw [Real.rpow_sub hn_pos, inv_div]; ring

/-- On `1 < s.re`, the Epstein zeta function `epsteinZeta f s` equals the punctured lattice double
series `∑' p : {p : ℤ × ℤ // p ≠ 0}, (f.eval p.1.1 p.1.2 : ℂ) ^ (-s)`. -/
public theorem epsteinZeta_eq_tsum_ne_zero {f : BinaryQuadraticForm ℤ} (ha : 0 < f.a)
    (hD : f.discrim < 0) {s : ℂ} (hs : 1 < s.re) :
    epsteinZeta f s =
      ∑' p : {p : ℤ × ℤ // p ≠ 0}, ((f.eval p.val.1 p.val.2 : ℂ) ^ (-s)) := by
  have hLs := LSeriesSummable_reprCount_pow ha hD 1 hs
  let φ : {p : ℤ × ℤ // p ≠ 0} → ℕ := fun p ↦ (f.eval p.val.1 p.val.2).toNat
  have hpos_eval (p : {p : ℤ × ℤ // p ≠ 0}) : 0 < f.eval p.val.1 p.val.2 := by
    have hnn : 0 ≤ f.eval p.val.1 p.val.2 := by
      have h4 : 4 * f.a * f.eval p.val.1 p.val.2 =
          (2 * f.a * p.val.1 + f.b * p.val.2) ^ 2 + (-f.discrim) * p.val.2 ^ 2 := by
        rw [eval_def, discrim_def, _root_.discrim]; ring
      have h4nn : 0 ≤ 4 * f.a * f.eval p.val.1 p.val.2 := by
        rw [h4]
        exact add_nonneg (sq_nonneg _) (mul_nonneg (by omega) (sq_nonneg _))
      nlinarith
    have hne : f.eval p.val.1 p.val.2 ≠ 0 := by
      intro h0
      exact p.property ((eval_eq_zero_iff_of_posDef ha hD).mp h0 |> fun ⟨hx, hy⟩ ↦ Prod.ext hx hy)
    omega
  have hφ_eq (p : {p : ℤ × ℤ // p ≠ 0}) : ((φ p : ℕ) : ℤ) = f.eval p.val.1 p.val.2 :=
    Int.toNat_of_nonneg (hpos_eval p).le
  have hφ_pos (p : {p : ℤ × ℤ // p ≠ 0}) : 1 ≤ φ p := by
    have h1 := hpos_eval p
    have h2 := hφ_eq p
    omega
  have hfib_bij (n : ℕ) :
      ((φ ⁻¹' {n}) : Set {p : ℤ × ℤ // p ≠ 0}).ncard = if n = 0 then 0 else f.reprCount n := by
    rcases eq_or_ne n 0 with rfl | hn0
    · have hempty : φ ⁻¹' {0} = ∅ := by
        ext p; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]
        have := hφ_pos p; omega
      simp [hempty]
    · rw [ite_eq_right hn0, reprCount_def]
      have himg : Subtype.val '' (φ ⁻¹' {n}) = (f.reprShell n : Set (ℤ × ℤ)) := by
        ext ⟨x, y⟩
        simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff, Subtype.exists,
          Finset.mem_coe, mem_reprShell_iff_of_posDef ha hD]
        constructor
        · rintro ⟨⟨a, b⟩, hne_a, hφa, hpair⟩
          obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hpair
          exact (hφ_eq ⟨(a, b), hne_a⟩).symm.trans (congrArg Nat.cast hφa)
        · intro hev
          have hne : (x, y) ≠ 0 := by
            intro h0
            have hx : x = 0 := congrArg Prod.fst h0
            have hy : y = 0 := congrArg Prod.snd h0
            subst hx hy
            simp [eval_def] at hev; omega
          refine ⟨(x, y), hne, ?_, rfl⟩
          dsimp [φ]; rw [hev]; simp
      rw [← Set.ncard_coe_finset, ← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hfib_fin (n : ℕ) : (φ ⁻¹' {n}).Finite := by
    rcases eq_or_ne n 0 with rfl | hn0
    · have hempty : φ ⁻¹' {0} = ∅ := by
        ext p; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]
        have := hφ_pos p; omega
      simp [hempty]
    · have hsub : φ ⁻¹' {n} ⊆ {p : {p : ℤ × ℤ // p ≠ 0} | p.val ∈ f.reprShell n} := by
        intro p hp
        have hp' : φ p = n := hp
        rw [Set.mem_ofPred_eq, mem_reprShell_iff_of_posDef ha hD, ← hφ_eq p, hp']
      exact ((f.reprShell n).finite_toSet.preimage Subtype.val_injective.injOn).subset hsub
  have hnorm_sum : Summable (fun p : {p : ℤ × ℤ // p ≠ 0} ↦
      ‖((f.eval p.val.1 p.val.2 : ℂ) ^ (-s))‖) := by
    rw [summable_partition (fun _ ↦ norm_nonneg _)
      (s := fun n ↦ φ ⁻¹' {n}) (fun p ↦ ⟨φ p, rfl, fun _ hn ↦ hn.symm⟩)]
    refine ⟨fun n ↦ (hfib_fin n).summable (fun p ↦ ‖((f.eval p.val.1 p.val.2 : ℂ) ^ (-s))‖), ?_⟩
    have hcongr : (fun n : ℕ ↦ ∑' p : φ ⁻¹' {n}, ‖((f.eval p.val.val.1 p.val.val.2 : ℂ) ^ (-s))‖) =
        fun n : ℕ ↦ ‖LSeries.term (fun m ↦ (f.reprCount m : ℂ) ^ 1) s n‖ := by
      funext n
      rcases eq_or_ne n 0 with rfl | hn0
      · have hempty : φ ⁻¹' {0} = ∅ := by
          ext p; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
            iff_false]
          have := hφ_pos p; omega
        simp [hempty]
      · have hconst : ∀ p : φ ⁻¹' {n},
            ‖((f.eval p.val.val.1 p.val.val.2 : ℂ) ^ (-s))‖ = (n : ℝ) ^ (-s.re) := by
          rintro ⟨p, hp⟩
          have hp' : φ p = n := hp
          have hev : (f.eval p.val.1 p.val.2 : ℂ) = (n : ℂ) := by
            exact_mod_cast (hφ_eq p).symm.trans (congrArg Nat.cast hp')
          rw [hev, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0), Complex.neg_re]
        have : Finite (φ ⁻¹' {n}) := (hfib_fin n).to_subtype
        rw [tsum_congr hconst, tsum_const, nsmul_eq_mul, Nat.card_coe_set_eq]
        have hnc : (φ ⁻¹' {n}).ncard = f.reprCount n := by
          simpa [hn0] using hfib_bij n
        rw [hnc, LSeries.term_of_ne_zero hn0, norm_div, pow_one, Complex.norm_natCast,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0),
          Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
    rw [hcongr]
    exact hLs.norm
  have hsum : Summable (fun p : {p : ℤ × ℤ // p ≠ 0} ↦ ((f.eval p.val.1 p.val.2 : ℂ) ^ (-s))) :=
    hnorm_sum.of_norm
  have hfib := hsum.hasSum.tsum_fiberwise φ
  have hlhs : (∑' n : ℕ, ∑' p : φ ⁻¹' {n}, ((f.eval p.val.val.1 p.val.val.2 : ℂ) ^ (-s))) =
      epsteinZeta f s := by
    rw [epsteinZeta_def, epsteinZetaMoment_def, LSeries]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · have hempty : φ ⁻¹' {0} = ∅ := by
        ext p; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]
        have := hφ_pos p; omega
      simp [hempty]
    · have hconst : ∀ p : φ ⁻¹' {n},
          ((f.eval p.val.val.1 p.val.val.2 : ℂ) ^ (-s)) = (n : ℂ) ^ (-s) := by
        rintro ⟨p, hp⟩
        have hp' : φ p = n := hp
        have hev : (f.eval p.val.1 p.val.2 : ℂ) = (n : ℂ) := by
          exact_mod_cast (hφ_eq p).symm.trans (congrArg Nat.cast hp')
        rw [hev]
      have : Finite (φ ⁻¹' {n}) := (hfib_fin n).to_subtype
      rw [tsum_congr hconst, tsum_const, nsmul_eq_mul, Nat.card_coe_set_eq]
      have hnc : (φ ⁻¹' {n}).ncard = f.reprCount n := by
        simpa [hn0] using hfib_bij n
      rw [hnc, LSeries.term_of_ne_zero hn0, pow_one, div_eq_mul_inv, Complex.cpow_neg]
  exact hlhs.symm.trans hfib.tsum_eq

end TauCeti.BinaryQuadraticForm
