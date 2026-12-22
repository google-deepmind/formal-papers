module

public import PaperLib.RepresentationTheory.Quiver.Nullcone
public import PaperLib.RepresentationTheory.Quiver.StackVolume

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nullcone and Representation Stack Volume for One-Vertex Loopless Quivers

This module computes the exact nullcone counting polynomial and nilpotent representation stack
volume for any one-vertex loopless quiver `Q` (`[Unique Q]`, `[∀ a b : Q, IsEmpty (a ⟶ b)]`):

1. **Nullcone counting polynomial**: `Quiver.nullconeCountingPoly Q d = 1`.
2. **Representation stack volume**:
   $$\mathrm{vol}(\underline{C}_n) = \frac{(-1)^n q^{-\binom{n}{2}}}{(q)_n},$$
   derived from the Euler-twisted inverse identity via the alternating $q$-binomial sum.

## Main declarations

* `Quiver.nullconeCountingPoly_of_unique_isEmpty`
* `Quiver.nilpotentRepStackVol_of_unique_isEmpty`

## Source correspondence

* T. Bozec, O. Schiffmann, and E. Vasserot, *On the number of points of nilpotent quiver
  varieties over finite fields*, Ann. Sci. Éc. Norm. Supér. **53** (2020), no. 6, 1501--1544.
* L. Gösmann and M. Reineke, *Motives of nullcones of quiver representations*, SIGMA **22**
  (2026), 020.

## References

* Lydia Gösmann, *A nilpotent version of the first Kac conjecture*, arXiv:2610.37207 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace Quiver

open HahnSeries

/-! ### 1. Nullcone Counting Polynomial and Representation Stack Volume -/

section NullconeAndRepVol

private lemma invQPochhammer_mul_qPochhammer (m : ℕ) :
    invQPochhammer m *
      TauCeti.qPochhammer (HahnSeries.single (1 : ℤ) (1 : ℚ))
        (HahnSeries.single (1 : ℤ) (1 : ℚ)) m = 1 := by
  induction m with
  | zero => simp [TauCeti.qPochhammer_zero]
  | succ m ih =>
    have hpow :
        HahnSeries.single (1 : ℤ) (1 : ℚ) * HahnSeries.single (1 : ℤ) (1 : ℚ) ^ m =
          HahnSeries.single ((m : ℤ) + 1) (1 : ℚ) := by
      rw [← pow_succ', HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]
      push_cast; rfl
    calc
      invQPochhammer (m + 1) *
          TauCeti.qPochhammer (HahnSeries.single (1 : ℤ) (1 : ℚ))
            (HahnSeries.single (1 : ℤ) (1 : ℚ)) (m + 1)
          = (invQPochhammer (m + 1) * (1 - HahnSeries.single ((m : ℤ) + 1) 1)) *
              TauCeti.qPochhammer (HahnSeries.single (1 : ℤ) (1 : ℚ))
                (HahnSeries.single (1 : ℤ) (1 : ℚ)) m := by
            rw [TauCeti.qPochhammer_succ, hpow]; ring
      _ = invQPochhammer m *
            TauCeti.qPochhammer (HahnSeries.single (1 : ℤ) (1 : ℚ))
              (HahnSeries.single (1 : ℤ) (1 : ℚ)) m := by
            rw [invQPochhammer_mul_one_sub]
      _ = 1 := ih

private lemma qPochhammer_ne_zero' (m : ℕ) :
    TauCeti.qPochhammer (HahnSeries.single (1 : ℤ) (1 : ℚ))
      (HahnSeries.single (1 : ℤ) (1 : ℚ)) m ≠ 0 := by
  intro h0
  have h1 := congrArg (invQPochhammer m * ·) h0
  rw [invQPochhammer_mul_qPochhammer, mul_zero] at h1
  exact one_ne_zero h1

private lemma invQPochhammer_eq_inv (m : ℕ) :
    invQPochhammer m =
      (TauCeti.qPochhammer (HahnSeries.single (1 : ℤ) (1 : ℚ))
        (HahnSeries.single (1 : ℤ) (1 : ℚ)) m)⁻¹ := by
  apply mul_right_cancel₀ (qPochhammer_ne_zero' m)
  rw [invQPochhammer_mul_qPochhammer, inv_mul_cancel₀ (qPochhammer_ne_zero' m)]

private lemma qBinom_mul_qPochhammer' (n k : ℕ) (hk : k ≤ n) :
    qBinom (HahnSeries.single (1 : ℤ) (1 : ℚ)) n k *
        (TauCeti.qPochhammer (HahnSeries.single (1 : ℤ) (1 : ℚ))
            (HahnSeries.single (1 : ℤ) (1 : ℚ)) k *
          TauCeti.qPochhammer (HahnSeries.single (1 : ℤ) (1 : ℚ))
            (HahnSeries.single (1 : ℤ) (1 : ℚ)) (n - k)) =
      TauCeti.qPochhammer (HahnSeries.single (1 : ℤ) (1 : ℚ))
        (HahnSeries.single (1 : ℤ) (1 : ℚ)) n := by
  let qX : LaurentSeries ℚ := HahnSeries.single (1 : ℤ) (1 : ℚ)
  change qBinom qX n k *
      (TauCeti.qPochhammer qX qX k * TauCeti.qPochhammer qX qX (n - k)) =
    TauCeti.qPochhammer qX qX n
  induction k with
  | zero => simp [TauCeti.qPochhammer_zero]
  | succ k ih =>
    have hstep :
        qBinom qX n (k + 1) * (1 - qX ^ (k + 1)) = qBinom qX n k * (1 - qX ^ (n - k)) := by
      have hring := qBinom_mul_pow_sub_one_ring qX n k
      calc
        qBinom qX n (k + 1) * (1 - qX ^ (k + 1))
            = -(qBinom qX n (k + 1) * (qX ^ (k + 1) - 1)) := by ring
        _ = -(qBinom qX n k * (qX ^ (n - k) - 1)) := by rw [hring]
        _ = qBinom qX n k * (1 - qX ^ (n - k)) := by ring
    have hsucc : ∀ m : ℕ,
        TauCeti.qPochhammer qX qX (m + 1) = TauCeti.qPochhammer qX qX m * (1 - qX ^ (m + 1)) :=
      fun m ↦ by rw [TauCeti.qPochhammer_succ, ← pow_succ']
    rw [hsucc k, show qBinom qX n (k + 1) *
        (TauCeti.qPochhammer qX qX k * (1 - qX ^ (k + 1)) *
          TauCeti.qPochhammer qX qX (n - (k + 1))) =
      (qBinom qX n (k + 1) * (1 - qX ^ (k + 1))) *
        (TauCeti.qPochhammer qX qX k * TauCeti.qPochhammer qX qX (n - (k + 1))) by ring, hstep,
      show qBinom qX n k * (1 - qX ^ (n - k)) *
          (TauCeti.qPochhammer qX qX k * TauCeti.qPochhammer qX qX (n - (k + 1))) =
        qBinom qX n k * (TauCeti.qPochhammer qX qX k *
          (TauCeti.qPochhammer qX qX (n - (k + 1)) * (1 - qX ^ (n - (k + 1) + 1)))) by
        rw [show n - (k + 1) + 1 = n - k by omega]; ring,
      ← hsucc (n - (k + 1)), show n - (k + 1) + 1 = n - k by omega]
    exact ih (Nat.le_of_succ_le hk)

/-- For any one-vertex loopless quiver `Q` and dimension vector `d`, the nullcone counting
polynomial `Quiver.nullconeCountingPoly Q d` is identically `1`. -/
theorem nullconeCountingPoly_of_unique_isEmpty (Q : Type*) [Quiver Q] [Unique Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [∀ a b : Q, IsEmpty (a ⟶ b)] (d : Q → ℕ) :
    nullconeCountingPoly Q d = 1 := by
  let P : Polynomial ℤ := nullconeCountingPoly Q d - 1
  have hroot_prime : ∀ p : ℕ, p.Prime → (p : ℤ) ∈ P.roots ∨ P = 0 := by
    intro p hp
    have _ : Fact p.Prime := ⟨hp⟩
    have hcard_rep :
        Nat.card { x : TauCeti.dimensionRepSpace (ZMod p) Q d // x.IsNilpotent } = 1 := by
      refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun ⟨x, _⟩ ⟨y, _⟩ ↦ Subtype.ext (by
        ext i j a; exact False.elim ((‹∀ a b : Q, IsEmpty (a ⟶ b)› i j).false a))⟩,
        ⟨⟨0, TauCeti.RepSpace.isNilpotent_zero⟩⟩⟩
    have heval := card_nilpotentRepSpace_eq_eval_nullconeCountingPoly (ZMod p) Q d
    rw [hcard_rep, Nat.cast_one, ZMod.card] at heval
    by_cases hP0 : P = 0
    · exact Or.inr hP0
    · left
      rw [Polynomial.mem_roots hP0, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_one,
        ← heval, sub_self]
  by_contra hd1
  have hP0 : P ≠ 0 := sub_ne_zero.mpr hd1
  let B : ℕ := P.roots.toFinset.sup Int.natAbs
  obtain ⟨p, hp_gt, hp_prime⟩ := Nat.exists_infinite_primes (B + 1)
  have hmem : (p : ℤ) ∈ P.roots := (hroot_prime p hp_prime).resolve_right hP0
  have hmem' : (p : ℤ) ∈ P.roots.toFinset := Multiset.mem_toFinset.mpr hmem
  have hle : Int.natAbs (p : ℤ) ≤ B := Finset.le_sup (f := Int.natAbs) hmem'
  rw [Int.natAbs_natCast] at hle
  omega

private lemma eulerForm_unique_isEmpty {Q : Type*} [Quiver Q] [Unique Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [∀ a b : Q, IsEmpty (a ⟶ b)] (u v : Q → ℤ) :
    TauCeti.eulerForm Q u v = u default * v default := by
  rw [TauCeti.eulerForm_eq_sum_card]
  simp only [Finset.univ_unique, Finset.sum_singleton, Fintype.card_eq_zero, Nat.cast_zero,
    zero_mul, sub_zero]

/-- **Representation stack volume of a one-vertex loopless quiver**: for any `[Unique Q]` quiver
with no arrows,
$$\mathrm{vol}(\underline{C}_d) = \frac{(-1)^{d(\ast)} q^{-\binom{d(\ast)}{2}}}{(q)_{d(\ast)}}.$$ -/
theorem nilpotentRepStackVol_of_unique_isEmpty (Q : Type*) [Quiver Q] [Unique Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [∀ a b : Q, IsEmpty (a ⟶ b)] (d : Q → ℕ) :
    nilpotentRepStackVol Q d =
      (-1 : LaurentSeries ℚ) ^ (d default) *
        HahnSeries.single (-((d default).choose 2 : ℤ)) 1 *
        invQPochhammer (d default) := by
  classical
  suffices h : ∀ n : ℕ,
      nilpotentRepStackVol Q (fun _ : Q ↦ n) =
        (-1 : LaurentSeries ℚ) ^ n * HahnSeries.single (-(n.choose 2 : ℤ)) 1 *
          invQPochhammer n by
    have heq : d = fun _ : Q ↦ d default := funext fun i ↦ by rw [Unique.eq_default i]
    simpa only [← heq] using h (d default)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [show (fun _ : Q ↦ (0 : ℕ)) = 0 from rfl]
    · let d_n : Q → ℕ := fun _ ↦ n
      have hd_ne : d_n ≠ 0 := fun h0 ↦ hn (congrFun h0 default)
      have hsum := sum_nilpotentRepStackVol_mul_vecInvQPochhammer Q d_n
      rw [ite_eq_right hd_ne] at hsum
      let E := Fintype.piFinset fun i : Q ↦ Finset.Iic (d_n i)
      let eEquiv : Finset.Iic n ≃ { e : Q → ℕ // e ∈ E } :=
        { toFun := fun k ↦ ⟨fun _ ↦ k.val, Fintype.mem_piFinset.mpr fun _ ↦ k.property⟩
          invFun := fun e ↦ ⟨e.val default, Fintype.mem_piFinset.mp e.property default⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun e ↦ Subtype.ext (funext fun i ↦ by rw [Unique.eq_default i]) }
      have hsum' :
          (∑ k ∈ Finset.Iic n,
            nilpotentRepStackVol Q (fun _ ↦ n - k) *
              HahnSeries.single (-(((n - k : ℕ) : ℤ) * (k : ℤ))) 1 *
              invQPochhammer k) = 0 := by
        rw [← Finset.sum_coe_sort E] at hsum
        rw [← Finset.sum_coe_sort (Finset.Iic n)]
        rw [Fintype.sum_equiv eEquiv _ _ fun k ↦ ?_]
        · exact hsum
        · have hsub : d_n - (fun _ : Q ↦ k.val) = fun _ : Q ↦ n - k.val := rfl
          have hvec : vecInvQPochhammer (fun _ : Q ↦ k.val) = invQPochhammer k.val := by
            rw [vecInvQPochhammer_def, Finset.univ_unique, Finset.prod_singleton]
          have heul : TauCeti.eulerForm Q (Nat.cast ∘ (fun _ : Q ↦ n - k.val))
              (Nat.cast ∘ (fun _ : Q ↦ k.val)) = ((n - k.val : ℕ) : ℤ) * (k.val : ℤ) :=
            eulerForm_unique_isEmpty _ _
          change nilpotentRepStackVol Q (fun _ ↦ n - k.val) *
              HahnSeries.single (-(((n - k.val : ℕ) : ℤ) * (k.val : ℤ))) 1 *
              invQPochhammer k.val =
            nilpotentRepStackVol Q (d_n - (fun _ ↦ k.val)) *
              HahnSeries.single (-TauCeti.eulerForm Q (Nat.cast ∘ (d_n - (fun _ ↦ k.val)))
                (Nat.cast ∘ (fun _ ↦ k.val))) 1 *
              vecInvQPochhammer (fun _ ↦ k.val)
          rw [hsub, hvec, heul]
      rw [← Finset.insert_erase (Finset.mem_Iic.mpr (Nat.zero_le n)),
        Finset.sum_insert (Finset.notMem_erase 0 _)] at hsum'
      have hzero :
          nilpotentRepStackVol Q (fun _ : Q ↦ n - 0) *
            HahnSeries.single (-(((n - 0 : ℕ) : ℤ) * ((0 : ℕ) : ℤ))) 1 *
            invQPochhammer 0 = nilpotentRepStackVol Q (fun _ : Q ↦ n) := by
        simp
      rw [hzero] at hsum'
      have halt :
          (-1 : LaurentSeries ℚ) ^ n * HahnSeries.single (-(n.choose 2 : ℤ)) 1 *
              invQPochhammer n +
            ∑ k ∈ (Finset.Iic n).erase 0,
              nilpotentRepStackVol Q (fun _ ↦ n - k) *
                HahnSeries.single (-(((n - k : ℕ) : ℤ) * (k : ℤ))) 1 *
                invQPochhammer k = 0 := by
        have hrest :
            ∑ k ∈ (Finset.Iic n).erase 0,
              nilpotentRepStackVol Q (fun _ ↦ n - k) *
                HahnSeries.single (-(((n - k : ℕ) : ℤ) * (k : ℤ))) 1 *
                invQPochhammer k =
            ∑ k ∈ (Finset.Iic n).erase 0,
              ((-1 : LaurentSeries ℚ) ^ (n - k) *
                HahnSeries.single (-((n - k).choose 2 : ℤ)) 1 *
                invQPochhammer (n - k)) *
                HahnSeries.single (-(((n - k : ℕ) : ℤ) * (k : ℤ))) 1 *
                invQPochhammer k := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
          have hkn : k ≤ n := Finset.mem_Iic.mp (Finset.mem_erase.mp hk).2
          rw [ih (n - k) (by omega)]
        have hsimp0 :
            ((-1 : LaurentSeries ℚ) ^ (n - 0) *
                HahnSeries.single (-((n - 0).choose 2 : ℤ)) 1 * invQPochhammer (n - 0)) *
              HahnSeries.single (-(((n - 0 : ℕ) : ℤ) * ((0 : ℕ) : ℤ))) 1 *
              invQPochhammer 0 =
            (-1 : LaurentSeries ℚ) ^ n * HahnSeries.single (-(n.choose 2 : ℤ)) 1 *
              invQPochhammer n := by
          simp
        let g : ℕ → LaurentSeries ℚ := fun k ↦
          (-1 : LaurentSeries ℚ) ^ (n - k) *
            HahnSeries.single (-((n - k).choose 2 : ℤ)) 1 * invQPochhammer (n - k) *
            HahnSeries.single (-(((n - k : ℕ) : ℤ) * (k : ℤ))) 1 * invQPochhammer k
        have hsum_ins :
            g 0 + ∑ k ∈ (Finset.Iic n).erase 0, g k = ∑ k ∈ Finset.Iic n, g k := by
          rw [← Finset.sum_insert (Finset.notMem_erase 0 (Finset.Iic n)),
            Finset.insert_erase (Finset.mem_Iic.mpr (Nat.zero_le n))]
        rw [hrest, ← hsimp0]
        change g 0 + ∑ k ∈ (Finset.Iic n).erase 0, g k = 0
        rw [hsum_ins]
        clear hsum hsum' hrest hsimp0 hsum_ins
        let qX : LaurentSeries ℚ := HahnSeries.single 1 1
        have hIic : Finset.Iic n = Finset.range (n + 1) := by
          ext k; simp only [Finset.mem_Iic, Finset.mem_range]; omega
        rw [hIic]
        have hterm : ∀ k ∈ Finset.range (n + 1),
            g k =
              ((-1 : LaurentSeries ℚ) ^ n * HahnSeries.single (-(n.choose 2 : ℤ)) 1 *
                  invQPochhammer n) *
                ((-1 : LaurentSeries ℚ) ^ k * qX ^ k.choose 2 * qBinom qX n k) := by
          intro k hk
          have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
          have hchoose_nat : n.choose 2 = (n - k).choose 2 + k.choose 2 + (n - k) * k := by
            have hadd : ∀ a b : ℕ, (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
              intro a b
              induction b with
              | zero => simp
              | succ b ihb =>
                rw [← add_assoc, Nat.choose_succ_succ, Nat.choose_one_right,
                  Nat.choose_succ_succ b 1, Nat.choose_one_right, ihb]
                ring
            simpa [Nat.sub_add_cancel hkn] using hadd (n - k) k
          have hchoose : (n.choose 2 : ℤ) =
              ((n - k).choose 2 : ℤ) + (k.choose 2 : ℤ) + ((n - k : ℕ) : ℤ) * (k : ℤ) := by
            exact_mod_cast hchoose_nat
          have hexp :
              HahnSeries.single (-((n - k).choose 2 : ℤ)) (1 : ℚ) *
                  HahnSeries.single (-(((n - k : ℕ) : ℤ) * (k : ℤ))) 1 =
                HahnSeries.single (-(n.choose 2 : ℤ)) 1 * qX ^ k.choose 2 := by
            have hqpow : qX ^ k.choose 2 = HahnSeries.single (k.choose 2 : ℤ) 1 := by
              simp [qX, HahnSeries.single_pow]
            rw [hqpow, HahnSeries.single_mul_single, HahnSeries.single_mul_single]
            simp only [one_mul]
            congr 1
            rw [hchoose]
            ring
          have hinv :
              invQPochhammer (n - k) * invQPochhammer k =
                invQPochhammer n * qBinom qX n k := by
            rw [invQPochhammer_eq_inv, invQPochhammer_eq_inv, invQPochhammer_eq_inv]
            apply mul_right_cancel₀
              (mul_ne_zero (qPochhammer_ne_zero' k) (qPochhammer_ne_zero' (n - k)))
            calc
              ((TauCeti.qPochhammer qX qX (n - k))⁻¹ * (TauCeti.qPochhammer qX qX k)⁻¹) *
                  (TauCeti.qPochhammer qX qX k * TauCeti.qPochhammer qX qX (n - k))
                  = ((TauCeti.qPochhammer qX qX (n - k))⁻¹ * TauCeti.qPochhammer qX qX (n - k)) *
                      ((TauCeti.qPochhammer qX qX k)⁻¹ * TauCeti.qPochhammer qX qX k) := by ring
              _ = 1 := by
                  rw [inv_mul_cancel₀ (qPochhammer_ne_zero' (n - k)),
                    inv_mul_cancel₀ (qPochhammer_ne_zero' k), mul_one]
              _ = (TauCeti.qPochhammer qX qX n)⁻¹ * TauCeti.qPochhammer qX qX n :=
                  (inv_mul_cancel₀ (qPochhammer_ne_zero' n)).symm
              _ = ((TauCeti.qPochhammer qX qX n)⁻¹ * qBinom qX n k) *
                    (TauCeti.qPochhammer qX qX k * TauCeti.qPochhammer qX qX (n - k)) := by
                  rw [mul_assoc, qBinom_mul_qPochhammer' n k hkn]
          have hsign : (-1 : LaurentSeries ℚ) ^ (n - k) =
              (-1 : LaurentSeries ℚ) ^ n * (-1 : LaurentSeries ℚ) ^ k := by
            have h2k : (-1 : LaurentSeries ℚ) ^ (2 * k) = 1 := by
              rw [pow_mul]; norm_num
            calc
              (-1 : LaurentSeries ℚ) ^ (n - k)
                  = (-1 : LaurentSeries ℚ) ^ (n - k) * (-1 : LaurentSeries ℚ) ^ (2 * k) := by
                    rw [h2k, mul_one]
              _ = (-1 : LaurentSeries ℚ) ^ (n - k + (k + k)) := by rw [← pow_add, two_mul]
              _ = (-1 : LaurentSeries ℚ) ^ (n + k) := by
                    rw [show n - k + (k + k) = n + k by omega]
              _ = (-1 : LaurentSeries ℚ) ^ n * (-1 : LaurentSeries ℚ) ^ k := pow_add _ _ _
          dsimp only [g]
          calc
            ((-1 : LaurentSeries ℚ) ^ (n - k) *
                HahnSeries.single (-((n - k).choose 2 : ℤ)) 1 * invQPochhammer (n - k)) *
              HahnSeries.single (-(((n - k : ℕ) : ℤ) * (k : ℤ))) 1 * invQPochhammer k
                = (-1 : LaurentSeries ℚ) ^ (n - k) *
                    (HahnSeries.single (-((n - k).choose 2 : ℤ)) 1 *
                      HahnSeries.single (-(((n - k : ℕ) : ℤ) * (k : ℤ))) 1) *
                    (invQPochhammer (n - k) * invQPochhammer k) := by ring
            _ = ((-1 : LaurentSeries ℚ) ^ n * (-1 : LaurentSeries ℚ) ^ k) *
                  (HahnSeries.single (-(n.choose 2 : ℤ)) 1 * qX ^ k.choose 2) *
                  (invQPochhammer n * qBinom qX n k) := by rw [hsign, hexp, hinv]
            _ = ((-1 : LaurentSeries ℚ) ^ n * HahnSeries.single (-(n.choose 2 : ℤ)) 1 *
                  invQPochhammer n) *
                  ((-1 : LaurentSeries ℚ) ^ k * qX ^ k.choose 2 * qBinom qX n k) := by ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, qBinom_alternating_sum qX n,
          ite_eq_right hn, mul_zero]
      exact add_right_cancel (hsum'.trans halt.symm)

end NullconeAndRepVol

end Quiver
