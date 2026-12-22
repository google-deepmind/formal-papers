/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HardyZCert

/-!
# Pure-`Nat` Signed Fixed-Point Zeta Evaluator and Certified Turing Grid Verifiers

This module implements (under standard Lean axioms) a pure-`Nat` signed fixed-point kernel
evaluator (`fpS = 10^9`) proved equivalent to the `ℤ`-based evaluators in `ZetaFixedPoint`,
`ZetaNumericCert`, and `HardyZCert`, together with generic alternating-sign grid and
reciprocal-ordinate sum verifiers for Turing-method zero isolation and Backlund top-line checks:

* `PaperLib.NumberTheory.RiemannZeta.SInt`, `SPair`, `Acc4` — pure-`Nat` signed integers, pairs,
  and four-component unsigned accumulators.
* `PaperLib.NumberTheory.RiemannZeta.sExpSplit`, `sCosSinR`, `sCosSinS`, `sZetaEM5Core` —
  kernel-reducible pure-`Nat` fixed-point evaluators.
* `PaperLib.NumberTheory.RiemannZeta.sCheckHardyZList`, `sCheckHardyZList_sound` — certified
  Hardy `Z` sign-list verification.
* `PaperLib.NumberTheory.RiemannZeta.sCheckTopLineRange`, `sCheckTopLineRange_sound` — certified
  Backlund top-line midpoint lower-bound verification on `Im s = 671`.
* `PaperLib.NumberTheory.RiemannZeta.checkGridStep`, `checkGridStep_sound`,
  `sumInvDropLast`, `sumInvDropLast_sound` — generic strict-monotonicity, sign-alternation,
  endpoint, and reciprocal-ordinate sum verification for rational grids `(a_k, b_k)`.
-/

open Complex
open PaperLib.NumberTheory.ExplicitPrimeAbundancy

namespace PaperLib.NumberTheory.RiemannZeta

public section

/-! ### 1. Pure-`Nat` Signed Fixed-Point Arithmetic -/

/-- Pure-`Nat` representation of a signed integer `ℤ`. -/
inductive SInt where
  /-- Nonnegative integer `n : ℕ`. -/
  | pos : ℕ → SInt
  /-- Negative integer `-(n + 1) : ℤ`. -/
  | neg : ℕ → SInt

/-- Pure-`Nat` representation of a pair of signed integers `ℤ × ℤ`. -/
inductive SPair where
  /-- Pair `(re, im)` of `SInt` values. -/
  | mk : SInt → SInt → SPair

/-- Four-part unsigned accumulator `(re⁺, re⁻, im⁺, im⁻)` avoiding signed carries during tree
sums. -/
inductive Acc4 where
  /-- Four nonnegative partial sums `(re⁺, re⁻, im⁺, im⁻)`. -/
  | mk : ℕ → ℕ → ℕ → ℕ → Acc4

/-- Decode an `SInt` to `ℤ`. -/
@[expose] def toZ : SInt → ℤ
  | .pos n => Int.ofNat n
  | .neg n => Int.negSucc n

/-- Encode a `ℤ` as an `SInt`. -/
@[expose] def ofZ : ℤ → SInt
  | Int.ofNat n => .pos n
  | Int.negSucc n => .neg n

/-- `toZ ∘ ofZ = id`. -/
@[simp] theorem toZ_ofZ (x : ℤ) : toZ (ofZ x) = x := by cases x <;> rfl

/-- Decoding `.pos n` yields `(n : ℤ)`. -/
@[simp] theorem toZ_pos (n : ℕ) : toZ (.pos n) = (n : ℤ) := rfl

/-- Decode an `SPair` to `ℤ × ℤ`. -/
@[expose] def toZPair : SPair → ℤ × ℤ
  | .mk a b => (toZ a, toZ b)

/-- Negate a natural number into `SInt`. -/
@[expose] def sNegOfNat (n : ℕ) : SInt :=
  if Nat.beq n 0 then .pos 0 else .neg (Nat.sub n 1)

private lemma toZ_sNegOfNat (n : ℕ) : toZ (sNegOfNat n) = -(n : ℤ) := by cases n <;> rfl

/-- Negate an `SInt`. -/
@[expose] def sNeg : SInt → SInt
  | .pos n => sNegOfNat n
  | .neg m => .pos (Nat.add m 1)

/-- `toZ` commutes with `sNeg`. -/
@[simp] theorem toZ_sNeg (x : SInt) : toZ (sNeg x) = -toZ x := by
  cases x with | pos n => exact toZ_sNegOfNat n | neg _ => rfl

/-- Subtract two natural numbers into `SInt`. -/
@[expose] def sSubNatNat (m n : ℕ) : SInt :=
  if Nat.ble n m then .pos (Nat.sub m n) else .neg (Nat.sub (Nat.sub n m) 1)

private lemma toZ_sSubNatNat (m n : ℕ) : toZ (sSubNatNat m n) = (m : ℤ) - (n : ℤ) := by
  unfold sSubNatNat
  by_cases h : n ≤ m
  · simp only [Nat.ble_eq.mpr h, ↓reduceIte]
    change ((m - n : ℕ) : ℤ) = (m : ℤ) - (n : ℤ); omega
  · simp only [Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp h), Bool.false_eq_true, ↓reduceIte]
    change Int.negSucc ((n - m) - 1) = (m : ℤ) - (n : ℤ); omega

/-- Add two `SInt` values. -/
@[expose] def sAdd : SInt → SInt → SInt
  | .pos m, .pos n => .pos (Nat.add m n)
  | .pos m, .neg n => sSubNatNat m (Nat.add n 1)
  | .neg m, .pos n => sSubNatNat n (Nat.add m 1)
  | .neg m, .neg n => .neg (Nat.add (Nat.add m n) 1)

/-- `toZ` commutes with `sAdd`. -/
@[simp] theorem toZ_sAdd (x y : SInt) : toZ (sAdd x y) = toZ x + toZ y := by
  cases x with
  | pos m =>
    cases y with
    | pos n => rfl
    | neg n =>
      rw [sAdd, toZ_sSubNatNat]
      change (m : ℤ) - ((n + 1 : ℕ) : ℤ) = (m : ℤ) + Int.negSucc n; omega
  | neg m =>
    cases y with
    | pos n =>
      rw [sAdd, toZ_sSubNatNat]
      change (n : ℤ) - ((m + 1 : ℕ) : ℤ) = Int.negSucc m + (n : ℤ); omega
    | neg n => rfl

/-- Subtract two `SInt` values. -/
@[expose] def sSub (x y : SInt) : SInt := sAdd x (sNeg y)

/-- `toZ` commutes with `sSub`. -/
@[simp] theorem toZ_sSub (x y : SInt) : toZ (sSub x y) = toZ x - toZ y := by
  rw [sSub, toZ_sAdd, toZ_sNeg, Int.sub_eq_add_neg]

/-- Multiply two `SInt` values. -/
@[expose] def sMul : SInt → SInt → SInt
  | .pos m, .pos n => .pos (Nat.mul m n)
  | .pos m, .neg n => sNegOfNat (Nat.mul m (Nat.add n 1))
  | .neg m, .pos n => sNegOfNat (Nat.mul (Nat.add m 1) n)
  | .neg m, .neg n => .pos (Nat.mul (Nat.add m 1) (Nat.add n 1))

/-- `toZ` commutes with `sMul`. -/
@[simp] theorem toZ_sMul (x y : SInt) : toZ (sMul x y) = toZ x * toZ y := by
  cases x with
  | pos m =>
    cases y with
    | pos _ => rfl
    | neg n => exact toZ_sNegOfNat (Nat.mul m (Nat.add n 1))
  | neg m =>
    cases y with
    | pos n => exact toZ_sNegOfNat (Nat.mul (Nat.add m 1) n)
    | neg _ => rfl

/-- Euclidean division of an `SInt` by a `ℕ`. -/
@[expose] def sDivNat : SInt → ℕ → SInt
  | .pos m, d => .pos (Nat.div m d)
  | .neg m, d => if Nat.beq d 0 then .pos 0 else .neg (Nat.div m d)

private lemma toZ_sDivNat (x : SInt) (d : ℕ) : toZ (sDivNat x d) = toZ x / (d : ℤ) := by
  cases x <;> cases d <;> rfl

/-- Euclidean division of two `SInt` values. -/
@[expose] def sEdiv : SInt → SInt → SInt
  | .pos m, .pos n => .pos (Nat.div m n)
  | .pos m, .neg n => sNegOfNat (Nat.div m (Nat.add n 1))
  | .neg m, .pos n => if Nat.beq n 0 then .pos 0 else .neg (Nat.div m n)
  | .neg m, .neg n => .pos (Nat.add (Nat.div m (Nat.add n 1)) 1)

private lemma toZ_sEdiv (x y : SInt) : toZ (sEdiv x y) = toZ x / toZ y := by
  cases x with
  | pos m =>
    cases y with
    | pos n => cases n <;> rfl
    | neg n =>
      cases n with
      | zero => exact toZ_sNegOfNat (Nat.div m 1)
      | succ k => exact toZ_sNegOfNat (Nat.div m (Nat.add k.succ 1))
  | neg m =>
    cases y with
    | pos n => cases n <;> rfl
    | neg n => rfl

/-- Nonnegative remainder `(toZ x % d).toNat` for positive `d`. -/
@[expose] def sModPosToNat : SInt → ℕ → ℕ
  | .pos m, d => Nat.mod m d
  | .neg m, d => Nat.sub d (Nat.add (Nat.mod m d) 1)

private lemma sModPosToNat_eq (x : SInt) {d : ℕ} (hd : 0 < d) :
    sModPosToNat x d = (toZ x % (d : ℤ)).toNat := by
  cases x with
  | pos m => rfl
  | neg m =>
    change d - (m % d + 1) = (Int.subNatNat d (m % d + 1)).toNat
    rw [Int.subNatNat_of_le (Nat.mod_lt m hd)]; rfl

/-- Natural-number absolute value of an `SInt`. -/
@[expose] def sNatAbs : SInt → ℕ
  | .pos m => m
  | .neg m => Nat.add m 1

private lemma sNatAbs_eq (x : SInt) : sNatAbs x = (toZ x).natAbs := by cases x <;> rfl

private lemma ble_eq_decide (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_eq]

private lemma blt_eq_decide (a b : ℕ) : Nat.blt a b = decide (a < b) := by
  rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_eq]

/-- Boolean `≤` comparison on `SInt`. -/
@[expose] def sLe : SInt → SInt → Bool
  | .pos mx, .pos my => Nat.ble mx my
  | .pos _, .neg _ => false
  | .neg _, .pos _ => true
  | .neg mx, .neg my => Nat.ble my mx

private lemma sLe_eq (x y : SInt) : sLe x y = decide (toZ x ≤ toZ y) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  cases x with
  | pos mx =>
    cases y with
    | pos my =>
      change Nat.ble mx my = true ↔ (mx : ℤ) ≤ (my : ℤ)
      rw [Nat.ble_eq]; omega
    | neg my =>
      change false = true ↔ (mx : ℤ) ≤ Int.negSucc my
      exact ⟨fun h => Bool.noConfusion h, fun h => by omega⟩
  | neg mx =>
    cases y with
    | pos my =>
      change true = true ↔ Int.negSucc mx ≤ (my : ℤ)
      exact ⟨fun _ => by omega, fun _ => rfl⟩
    | neg my =>
      change Nat.ble my mx = true ↔ Int.negSucc mx ≤ Int.negSucc my
      rw [Nat.ble_eq]; omega

/-- Boolean `<` comparison on `SInt`. -/
@[expose] def sLt (x y : SInt) : Bool := !sLe y x

private lemma sLt_eq (x y : SInt) : sLt x y = decide (toZ x < toZ y) := by
  simp only [sLt, sLe_eq, ← decide_not, not_le]

/-! ### 2. Pure-`Nat` Fixed-Point Elementary and Zeta Evaluators -/

/-- Pure-`Nat` fixed-point multiplication matching `Complex.fpMul`. -/
@[expose] def sFpMul (a b : SInt) : SInt := sDivNat (sMul a b) 1000000000

/-- Equivalence between `sFpMul` and `Complex.fpMul`. -/
theorem toZ_sFpMul (a b : SInt) : toZ (sFpMul a b) = fpMul (toZ a) (toZ b) := by
  rw [sFpMul, fpMul_def, toZ_sDivNat, toZ_sMul]; rfl

/-- Pure-`Nat` fixed-point multiplication by a nonnegative `m : ℕ`. -/
@[expose] def sFpMulNat (m : ℕ) : SInt → SInt
  | .pos x => .pos (Nat.div (Nat.mul m x) 1000000000)
  | .neg x =>
    let p := Nat.mul m (Nat.add x 1)
    if Nat.beq p 0 then .pos 0 else .neg (Nat.div (Nat.sub p 1) 1000000000)

private lemma toZ_sFpMulNat (m : ℕ) (x : SInt) :
    toZ (sFpMulNat m x) = fpMul (m : ℤ) (toZ x) := by
  rw [← toZ_pos, ← toZ_sFpMul]
  cases x with
  | pos n => rfl
  | neg n =>
    simp only [sFpMulNat, sFpMul, sMul, sNegOfNat]
    cases Nat.mul m (Nat.add n 1) <;> rfl

/-- Pure-`Nat` fixed-point complex multiplication matching `Complex.fpCMul`. -/
@[expose] def sFpCMul : SPair → SPair → SPair
  | .mk x1 x2, .mk y1 y2 =>
    .mk (sSub (sFpMul x1 y1) (sFpMul x2 y2)) (sAdd (sFpMul x1 y2) (sFpMul x2 y1))

/-- Equivalence between `sFpCMul` and `Complex.fpCMul`. -/
theorem toZPair_sFpCMul (a b : SPair) :
    toZPair (sFpCMul a b) = fpCMul (toZPair a) (toZPair b) := by
  cases a; cases b
  simp only [sFpCMul, toZPair, fpCMul_def, toZ_sSub, toZ_sAdd, toZ_sFpMul]

private lemma natCast_fpMul (a b : ℕ) :
    ((Nat.div (Nat.mul a b) 1000000000 : ℕ) : ℤ) = fpMul (a : ℤ) (b : ℤ) := by
  rw [fpMul_def]; rfl

/-- Pure-`Nat` iterated fixed-point multiplication by `c`. -/
@[expose] def nFpMulPow (c : ℕ) : ℕ → ℕ → ℕ
  | 0, y => y
  | k + 1, y => nFpMulPow c k (Nat.div (Nat.mul c y) 1000000000)

private lemma nFpMulPow_eq (c : ℕ) :
    ∀ (k y : ℕ), (nFpMulPow c k y : ℤ) = fpMulPow (c : ℤ) k (y : ℤ)
  | 0, _ => rfl
  | k + 1, y => by
    rw [nFpMulPow, fpMulPow_succ, nFpMulPow_eq c k, natCast_fpMul, fpMul_def, fpMul_def,
      Int.mul_comm]

/-- Pure-`Nat` Horner accumulator for `exp (r / fpS)` on `0 ≤ r < fpS`. -/
@[expose] def nExpPosHorner (r : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc =>
    nExpPosHorner r k
      (Nat.add 1000000000 (Nat.div (Nat.div (Nat.mul r acc) 1000000000) (Nat.add k 1)))

private lemma nExpPosHorner_eq (r : ℕ) :
    ∀ (k acc : ℕ), (nExpPosHorner r k acc : ℤ) = expHorner (r : ℤ) k (acc : ℤ)
  | 0, _ => rfl
  | k + 1, acc => by rw [nExpPosHorner, expHorner_succ, nExpPosHorner_eq r k, fpMul_def]; rfl

private lemma neg_natCast_ediv (a d : ℕ) (hd : 0 < d) :
    -(a : ℤ) / (d : ℤ) = -(((a + (d - 1)) / d : ℕ) : ℤ) := by
  cases a with
  | zero =>
    have h0 : (d - 1) / d = 0 := Nat.div_eq_of_lt (by omega)
    simp [h0]
  | succ m =>
    have heq : m + 1 + (d - 1) = m + d := by omega
    rw [heq, Nat.add_div_right m hd]
    change Int.negSucc m / (d : ℤ) = -(((m / d + 1 : ℕ)) : ℤ)
    cases d with
    | zero => omega
    | succ k => change Int.negSucc (m / (k + 1)) = -(((m / (k + 1) + 1 : ℕ)) : ℤ); omega

/-- Pure-`Nat` Horner accumulator for `exp (-r / fpS)` on `0 ≤ r < fpS`. -/
@[expose] def nExpNegHorner (r : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc =>
    let m1 := Nat.div (Nat.add 999999999 (Nat.mul r acc)) 1000000000
    let m2 := Nat.div (Nat.add m1 k) (Nat.add k 1)
    nExpNegHorner r k (Nat.sub 1000000000 m2)

private lemma nExpNegHorner_eq {r : ℕ} (hr : r < 1000000000) :
    ∀ (k acc : ℕ), acc ≤ 1000000000 →
      (nExpNegHorner r k acc : ℤ) = expHorner (-(r : ℤ)) k (acc : ℤ)
  | 0, _, _ => rfl
  | k + 1, acc, hacc => by
    have hracc : r * acc ≤ 999999999 * 1000000000 :=
      Nat.mul_le_mul (Nat.le_pred_of_lt hr) hacc
    have hm1_le : Nat.div (Nat.add 999999999 (Nat.mul r acc)) 1000000000 ≤ 1000000000 := by
      change (999999999 + r * acc) / 1000000000 ≤ 1000000000
      exact Nat.div_le_of_le_mul (by omega)
    set m1 := Nat.div (Nat.add 999999999 (Nat.mul r acc)) 1000000000
    have hm2_le : Nat.div (Nat.add m1 k) (Nat.add k 1) ≤ 1000000000 := by
      change (m1 + k) / (k + 1) ≤ 1000000000
      exact Nat.div_le_of_le_mul (by
        calc m1 + k ≤ 1000000000 + 1000000000 * k := by omega
          _ = (k + 1) * 1000000000 := by ring)
    set m2 := Nat.div (Nat.add m1 k) (Nat.add k 1)
    dsimp only [nExpNegHorner]; rw [expHorner_succ]
    rw [nExpNegHorner_eq hr k (Nat.sub 1000000000 m2) (Nat.sub_le _ _)]
    congr 1
    have hm1_eq : (r * acc + (1000000000 - 1)) / 1000000000 = m1 := by
      change (r * acc + 999999999) / 1000000000 = (999999999 + r * acc) / 1000000000
      rw [Nat.add_comm]
    have hfp : fpMul (-(r : ℤ)) (acc : ℤ) = -(m1 : ℤ) := by
      rw [fpMul_def, neg_mul, ← Nat.cast_mul, fpS_def,
        neg_natCast_ediv (r * acc) 1000000000 (by omega), hm1_eq]
    have hdiv : -(m1 : ℤ) / ((k + 1 : ℕ) : ℤ) = -(m2 : ℤ) :=
      neg_natCast_ediv m1 (k + 1) (by omega)
    change ((1000000000 - m2 : ℕ) : ℤ) = _
    rw [hfp, hdiv, Nat.cast_sub hm2_le, fpS_def]; omega

/-- Pure-`Nat` fixed-point approximation to `exp (x / fpS)` for `x ≥ 0`. -/
@[expose] def nExpPosSplit (x : ℕ) : ℕ :=
  nFpMulPow 2718281828 (Nat.div x 1000000000)
    (nExpPosHorner (Nat.mod x 1000000000) 12 1000000000)

private lemma nExpPosSplit_eq (x : ℕ) : (nExpPosSplit x : ℤ) = expPosSplit x := by
  unfold nExpPosSplit; rw [expPosSplit_def]
  refine (nFpMulPow_eq _ _ _).trans ?_
  congr 1; rw [expSmall_def]
  exact nExpPosHorner_eq (x % fpS) 12 fpS

/-- Pure-`Nat` fixed-point approximation to `exp (-x / fpS)` for `x ≥ 0`. -/
@[expose] def nExpNegSplit (x : ℕ) : ℕ :=
  nFpMulPow 367879441 (Nat.div x 1000000000)
    (nExpNegHorner (Nat.mod x 1000000000) 12 1000000000)

private lemma nExpNegSplit_eq (x : ℕ) : (nExpNegSplit x : ℤ) = expNegSplit x := by
  have hmod : x % fpS < 1000000000 := Nat.mod_lt x (by decide : 0 < fpS)
  unfold nExpNegSplit; rw [expNegSplit_def]
  refine (nFpMulPow_eq _ _ _).trans ?_
  congr 1; rw [expSmall_def]
  exact nExpNegHorner_eq hmod 12 fpS (le_refl _)

/-- Pure-`Nat` fixed-point approximation to `exp (toZ x / fpS)` matching `Complex.expSplit`. -/
@[expose] def sExpSplit : SInt → SInt
  | .pos m => .pos (nExpPosSplit m)
  | .neg m => .pos (nExpNegSplit (Nat.add m 1))

/-- Equivalence between `sExpSplit` and `Complex.expSplit`. -/
theorem toZ_sExpSplit (x : SInt) : toZ (sExpSplit x) = expSplit (toZ x) := by
  cases x with
  | pos m =>
    simp only [sExpSplit, expSplit_def, toZ, Int.ofNat_eq_natCast, Nat.cast_nonneg,
      ↓reduceIte, Int.toNat_natCast, nExpPosSplit_eq]
  | neg m =>
    have hnot : ¬ (0 : ℤ) ≤ Int.negSucc m := by omega
    have htn : (-Int.negSucc m).toNat = Nat.add m 1 := rfl
    simp only [sExpSplit, expSplit_def, toZ, hnot, ↓reduceIte, htn, Int.ofNat_eq_natCast,
      nExpNegSplit_eq]

/-- Pure-`Nat` cosine coordinate of `cosSinSmall`. -/
@[expose] def nCosSinSmallC (v2 : ℕ) : ℕ :=
  let c4 := Nat.sub 1000000000 (Nat.div v2 56)
  let c3 := Nat.sub 1000000000 (Nat.div (Nat.div (Nat.mul v2 c4) 1000000000) 30)
  let c2 := Nat.sub 1000000000 (Nat.div (Nat.div (Nat.mul v2 c3) 1000000000) 12)
  Nat.sub 1000000000 (Nat.div (Nat.div (Nat.mul v2 c2) 1000000000) 2)

/-- Pure-`Nat` sine coordinate of `cosSinSmall`. -/
@[expose] def nCosSinSmallS (v v2 : ℕ) : ℕ :=
  let s4 := Nat.sub 1000000000 (Nat.div v2 72)
  let s3 := Nat.sub 1000000000 (Nat.div (Nat.div (Nat.mul v2 s4) 1000000000) 42)
  let s2 := Nat.sub 1000000000 (Nat.div (Nat.div (Nat.mul v2 s3) 1000000000) 20)
  let s1 := Nat.sub 1000000000 (Nat.div (Nat.div (Nat.mul v2 s2) 1000000000) 6)
  Nat.div (Nat.mul v s1) 1000000000

private lemma sub_fpMul_div_eq {v2 x : ℕ} (hv2 : v2 ≤ 1000000000) (hx : x ≤ 1000000000)
    (d : ℕ) :
    ((Nat.sub 1000000000 (Nat.div (Nat.div (Nat.mul v2 x) 1000000000) d) : ℕ) : ℤ) =
      (fpS : ℤ) - fpMul (v2 : ℤ) (x : ℤ) / (d : ℤ) := by
  have h1 : (v2 * x) / 1000000000 ≤ 1000000000 :=
    Nat.div_le_of_le_mul (Nat.mul_le_mul hv2 hx)
  have h2 : ((v2 * x) / 1000000000) / d ≤ 1000000000 := (Nat.div_le_self _ d).trans h1
  change ((1000000000 - ((v2 * x) / 1000000000) / d : ℕ) : ℤ) = _
  rw [Nat.cast_sub h2, Int.natCast_ediv, ← natCast_fpMul]; rfl

private lemma nCosSinSmall_eq {v : ℕ} (hv : v ≤ 1000000000) :
    let v2 := Nat.div (Nat.mul v v) 1000000000
    ((nCosSinSmallC v2 : ℤ), (nCosSinSmallS v v2 : ℤ)) = cosSinSmall v := by
  have hv2 : Nat.div (Nat.mul v v) 1000000000 ≤ 1000000000 := by
    change (v * v) / 1000000000 ≤ 1000000000
    exact Nat.div_le_of_le_mul (Nat.mul_le_mul hv hv)
  set v2 := Nat.div (Nat.mul v v) 1000000000
  have hsub_le (a b : ℕ) : Nat.sub a b ≤ a := Nat.sub_le a b
  have hc4 : ((Nat.sub 1000000000 (Nat.div v2 56) : ℕ) : ℤ) =
      (fpS : ℤ) - ((Nat.div v2 56 : ℕ) : ℤ) := by
    change ((1000000000 - v2 / 56 : ℕ) : ℤ) = _
    rw [Nat.cast_sub ((Nat.div_le_self v2 56).trans hv2)]; rfl
  have hs4 : ((Nat.sub 1000000000 (Nat.div v2 72) : ℕ) : ℤ) =
      (fpS : ℤ) - ((Nat.div v2 72 : ℕ) : ℤ) := by
    change ((1000000000 - v2 / 72 : ℕ) : ℤ) = _
    rw [Nat.cast_sub ((Nat.div_le_self v2 72).trans hv2)]; rfl
  have hcs_rhs : cosSinSmall v =
      (let c4 : ℤ := (fpS : ℤ) - ((Nat.div v2 56 : ℕ) : ℤ)
       let c3 : ℤ := (fpS : ℤ) - fpMul (v2 : ℤ) c4 / 30
       let c2 : ℤ := (fpS : ℤ) - fpMul (v2 : ℤ) c3 / 12
       let c : ℤ := (fpS : ℤ) - fpMul (v2 : ℤ) c2 / 2
       let s4 : ℤ := (fpS : ℤ) - ((Nat.div v2 72 : ℕ) : ℤ)
       let s3 : ℤ := (fpS : ℤ) - fpMul (v2 : ℤ) s4 / 42
       let s2 : ℤ := (fpS : ℤ) - fpMul (v2 : ℤ) s3 / 20
       let s1 : ℤ := (fpS : ℤ) - fpMul (v2 : ℤ) s2 / 6
       (c, fpMul (v : ℤ) s1)) := by
    rw [cosSinSmall_def]; rfl
  rw [hcs_rhs]; dsimp only; unfold nCosSinSmallC nCosSinSmallS; dsimp only
  rw [sub_fpMul_div_eq hv2 (hsub_le _ _) 2,
    sub_fpMul_div_eq hv2 (hsub_le _ _) 12,
    sub_fpMul_div_eq hv2 (hsub_le _ _) 30, hc4,
    natCast_fpMul v (Nat.sub 1000000000 _),
    sub_fpMul_div_eq hv2 (hsub_le _ _) 6,
    sub_fpMul_div_eq hv2 (hsub_le _ _) 20,
    sub_fpMul_div_eq hv2 (hsub_le _ _) 42, hs4]
  rfl

/-- Pure-`Nat` reduced-range `(cos (r / fpS), sin (r / fpS))` evaluator for `0 ≤ r < fpTwoPi`. -/
@[expose] def sCosSinR (r : ℕ) : SPair :=
  let q := Nat.div r 1570796327
  let u := Nat.mod r 1570796327
  let v := Nat.div u 2
  let v2 := Nat.div (Nat.mul v v) 1000000000
  let c0 := nCosSinSmallC v2
  let s0 := nCosSinSmallS v v2
  let c := sSubNatNat (Nat.mul 2 (Nat.div (Nat.mul c0 c0) 1000000000)) 1000000000
  let s := SInt.pos (Nat.mul 2 (Nat.div (Nat.mul s0 c0) 1000000000))
  if Nat.beq q 0 then .mk c s
  else if Nat.beq q 1 then .mk (sNeg s) c
  else if Nat.beq q 2 then .mk (sNeg c) (sNeg s)
  else .mk s (sNeg c)

private lemma toZPair_sCosSinR (r : ℕ) :
    toZPair (sCosSinR r) =
      let q := r / fpHalfPi
      match cosSinQuad (r % fpHalfPi) with
      | (c, s) =>
        if q == 0 then (c, s)
        else if q == 1 then (-s, c)
        else if q == 2 then (-c, -s)
        else (s, -c) := by
  have hu : Nat.mod r 1570796327 < 1570796327 := Nat.mod_lt r (by decide)
  have hv : Nat.div (Nat.mod r 1570796327) 2 ≤ 1000000000 := by
    change (r % 1570796327) / 2 ≤ 1000000000; omega
  set u := Nat.mod r 1570796327
  set v := Nat.div u 2
  set v2 := Nat.div (Nat.mul v v) 1000000000
  have hsm : ((nCosSinSmallC v2 : ℤ), (nCosSinSmallS v v2 : ℤ)) = cosSinSmall v :=
    nCosSinSmall_eq hv
  set c := sSubNatNat (Nat.mul 2 (Nat.div (Nat.mul (nCosSinSmallC v2) (nCosSinSmallC v2))
      1000000000)) 1000000000
  set s := SInt.pos (Nat.mul 2 (Nat.div (Nat.mul (nCosSinSmallS v v2) (nCosSinSmallC v2))
      1000000000))
  have hquad : (toZ c, toZ s) = cosSinQuad u := by
    rw [cosSinQuad_def]
    have hv_eq : u / 2 = v := rfl
    rw [hv_eq, ← hsm]
    simp only [c, s, toZ_sSubNatNat, toZ_pos, fpMul_def]; rfl
  have hcs : sCosSinR r =
      (let q := Nat.div r 1570796327
       if Nat.beq q 0 then .mk c s
       else if Nat.beq q 1 then .mk (sNeg s) c
       else if Nat.beq q 2 then .mk (sNeg c) (sNeg s)
       else .mk s (sNeg c)) := rfl
  rw [hcs, show r % fpHalfPi = u from rfl]
  rcases hq_pair : cosSinQuad u with ⟨cq, sq⟩
  rw [hq_pair] at hquad; injection hquad with hcq hsq; dsimp only
  have hbeq (k : ℕ) : Nat.beq (Nat.div r 1570796327) k = (r / fpHalfPi == k) := rfl
  simp only [hbeq]
  by_cases h0 : (r / fpHalfPi == 0) = true
  · simp only [h0, ↓reduceIte, toZPair, hcq, hsq]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : (r / fpHalfPi == 1) = true
    · simp only [h1, ↓reduceIte, toZPair, toZ_sNeg, hcq, hsq]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (r / fpHalfPi == 2) = true
      · simp only [h2, ↓reduceIte, toZPair, toZ_sNeg, hcq, hsq]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte, toZPair, toZ_sNeg, hcq, hsq]

/-- Pure-`Nat` signed fixed-point `(cos (a / fpS), sin (a / fpS))` evaluator. -/
@[expose] def sCosSinS (a : SInt) : SPair := sCosSinR (sModPosToNat a 6283185307)

/-- Equivalence between `sCosSinS` and `Complex.cosSinS`. -/
theorem toZPair_sCosSinS (a : SInt) : toZPair (sCosSinS a) = cosSinS (toZ a) := by
  have hmod : sModPosToNat a 6283185307 = (toZ a % (fpTwoPi : ℤ)).toNat :=
    sModPosToNat_eq a (d := fpTwoPi) (by decide)
  rw [sCosSinS, hmod, toZPair_sCosSinR, cosSinS_def]

/-- Pure-`Nat` single Euler–Maclaurin Dirichlet-series term matching
`PaperLib.NumberTheory.ExplicitPrimeAbundancy.emTerm`. -/
@[expose] def sEmTerm (sigNum sigDen tNum tDen : ℕ) (useInvSqrt : Bool) (invSq lg : ℕ) : SPair :=
  let m := if useInvSqrt then invSq else nExpNegSplit (Nat.div (Nat.mul sigNum lg) sigDen)
  match sCosSinR (Nat.mod (Nat.div (Nat.mul tNum lg) tDen) 6283185307) with
  | .mk c s => .mk (sFpMulNat m c) (sNeg (sFpMulNat m s))

private lemma toZPair_sEmTerm (sigNum sigDen tNum tDen : ℕ) (useInvSqrt : Bool) (invSq lg : ℕ) :
    toZPair (sEmTerm sigNum sigDen tNum tDen useInvSqrt invSq lg) =
      emTerm sigNum sigDen tNum tDen useInvSqrt invSq lg := by
  unfold sEmTerm; rw [emTerm_def]
  have hmd (a b c : ℕ) : Nat.div (Nat.mul a b) c = (a * b) / c := rfl
  have hm : ((if useInvSqrt then invSq
      else nExpNegSplit (Nat.div (Nat.mul sigNum lg) sigDen) : ℕ) : ℤ) =
      (if useInvSqrt then (invSq : ℤ) else expNegSplit ((sigNum * lg) / sigDen)) := by
    rw [hmd]; cases useInvSqrt <;> simp [nExpNegSplit_eq]
  have hcs := toZPair_sCosSinS (.pos (Nat.div (Nat.mul tNum lg) tDen))
  unfold sCosSinS sModPosToNat at hcs; rw [toZ_pos] at hcs
  rcases h1 : sCosSinR (Nat.mod (Nat.div (Nat.mul tNum lg) tDen) 6283185307) with ⟨c, s⟩
  rw [h1, hmd] at hcs
  rcases h2 : cosSinS (((tNum * lg) / tDen : ℕ) : ℤ) with ⟨c', s'⟩
  rw [h2] at hcs; injection hcs with hc hs
  simp only [toZPair, toZ_sNeg, toZ_sFpMulNat, hm, hc, hs]

/-- Convert an `SPair` into a 4-component unsigned accumulator `Acc4`. -/
@[expose] def acc4OfSPair : SPair → Acc4
  | .mk (.pos r) (.pos i) => .mk r 0 i 0
  | .mk (.pos r) (.neg i) => .mk r 0 0 (Nat.add i 1)
  | .mk (.neg r) (.pos i) => .mk 0 (Nat.add r 1) i 0
  | .mk (.neg r) (.neg i) => .mk 0 (Nat.add r 1) 0 (Nat.add i 1)

/-- Convert an `Acc4` back to an `SPair`. -/
@[expose] def acc4ToSPair : Acc4 → SPair
  | .mk rp rn ip inn => .mk (sSubNatNat rp rn) (sSubNatNat ip inn)

private lemma toZPair_acc4OfSPair (p : SPair) :
    toZPair (acc4ToSPair (acc4OfSPair p)) = toZPair p := by
  rcases p with ⟨_ | r, _ | i⟩ <;>
    simp only [acc4OfSPair, acc4ToSPair, toZPair, toZ_sSubNatNat] <;>
    simp only [toZ] <;> ext <;> dsimp <;> omega

/-- Pure-`Nat` balanced-tree Dirichlet partial sum matching
`PaperLib.NumberTheory.ExplicitPrimeAbundancy.sumZTree`. -/
@[expose] def nSumZTree (sigNum sigDen tNum tDen : ℕ) (useInvSqrt : Bool) (N : ℕ) :
    ZTree → Acc4
  | .leaf n invSq lg =>
    if Nat.blt n N then acc4OfSPair (sEmTerm sigNum sigDen tNum tDen useInvSqrt invSq lg)
    else .mk 0 0 0 0
  | .node lo _ l r =>
    if Nat.ble N lo then .mk 0 0 0 0
    else
      match nSumZTree sigNum sigDen tNum tDen useInvSqrt N l,
            nSumZTree sigNum sigDen tNum tDen useInvSqrt N r with
      | .mk a1 b1 c1 d1, .mk a2 b2 c2 d2 =>
        .mk (Nat.add a1 a2) (Nat.add b1 b2) (Nat.add c1 c2) (Nat.add d1 d2)

private lemma toZPair_nSumZTree (sigNum sigDen tNum tDen : ℕ) (useInvSqrt : Bool) (N : ℕ) :
    ∀ t : ZTree,
      toZPair (acc4ToSPair (nSumZTree sigNum sigDen tNum tDen useInvSqrt N t)) =
        sumZTree sigNum sigDen tNum tDen useInvSqrt N t
  | .leaf n invSq lg => by
    simp only [nSumZTree, sumZTree_leaf, blt_eq_decide]
    by_cases h : n < N
    · simp only [h, decide_true, ↓reduceIte, toZPair_acc4OfSPair, toZPair_sEmTerm]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, acc4ToSPair, toZPair,
        toZ_sSubNatNat, Nat.cast_zero, sub_self]
  | .node lo hi l r => by
    simp only [nSumZTree, sumZTree_node, ble_eq_decide]
    by_cases h : N ≤ lo
    · simp only [h, decide_true, ↓reduceIte, acc4ToSPair, toZPair, toZ_sSubNatNat,
        Nat.cast_zero, sub_self]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hl := toZPair_nSumZTree sigNum sigDen tNum tDen useInvSqrt N l
      have hr := toZPair_nSumZTree sigNum sigDen tNum tDen useInvSqrt N r
      rcases hl_eq : nSumZTree sigNum sigDen tNum tDen useInvSqrt N l with ⟨a1, b1, c1, d1⟩
      rcases hr_eq : nSumZTree sigNum sigDen tNum tDen useInvSqrt N r with ⟨a2, b2, c2, d2⟩
      rw [hl_eq] at hl; rw [hr_eq] at hr; rw [← hl, ← hr]
      simp only [acc4ToSPair, toZPair, toZ_sSubNatNat]
      change (((a1 + a2 : ℕ) : ℤ) - ((b1 + b2 : ℕ) : ℤ),
              ((c1 + c2 : ℕ) : ℤ) - ((d1 + d2 : ℕ) : ℤ)) = _
      push_cast; ring_nf

/-- Pure-`Nat` lookup in a `ZTree` matching
`PaperLib.NumberTheory.ExplicitPrimeAbundancy.lookupZTree`. -/
@[expose] def sLookupZTree (N : ℕ) : ZTree → ℕ × ℕ
  | .leaf _ invSq lg => (invSq, lg)
  | .node lo hi l r =>
    if Nat.blt N (Nat.div (Nat.add lo hi) 2) then sLookupZTree N l else sLookupZTree N r

private lemma sLookupZTree_eq (N : ℕ) : ∀ t : ZTree, sLookupZTree N t = lookupZTree N t
  | .leaf n invSq lg => (lookupZTree_leaf N n invSq lg).symm
  | .node lo hi l r => by
    simp only [sLookupZTree, lookupZTree_node, blt_eq_decide]
    change (if decide (N < (lo + hi) / 2) then _ else _) = _
    by_cases h : N < (lo + hi) / 2 <;> simp [h, sLookupZTree_eq N l, sLookupZTree_eq N r]

/-- Pure-`Nat` Bernoulli ratio factor matching
`PaperLib.NumberTheory.ExplicitPrimeAbundancy.emBernFactor`. -/
@[expose] def sEmBernFactor (sigNum sigDen tNum tDen N m : ℕ) : SPair :=
  .mk (.pos (Nat.div (Nat.mul 1000000000 (Nat.add sigNum (Nat.mul (Nat.sub m 1) sigDen)))
        (Nat.mul (Nat.mul sigDen N) m)))
      (.pos (Nat.div (Nat.mul 1000000000 tNum) (Nat.mul (Nat.mul tDen N) m)))

private lemma toZPair_sEmBernFactor (sigNum sigDen tNum tDen N m : ℕ) :
    toZPair (sEmBernFactor sigNum sigDen tNum tDen N m) =
      emBernFactor sigNum sigDen tNum tDen N m := by
  simp only [sEmBernFactor, emBernFactor_def, toZPair, toZ_pos, Prod.mk.injEq]
  change (((1000000000 * (sigNum + (m - 1) * sigDen)) / (sigDen * N * m) : ℕ) : ℤ) =
      ((((sigNum + (m - 1) * sigDen) * fpS) / (sigDen * N * m) : ℕ) : ℤ) ∧
    (((1000000000 * tNum) / (tDen * N * m) : ℕ) : ℤ) =
      (((tNum * fpS) / (tDen * N * m) : ℕ) : ℤ)
  rw [fpS_def, Nat.mul_comm 1000000000 _, Nat.mul_comm 1000000000 tNum]; exact ⟨rfl, rfl⟩

/-- Pure-`Nat` order-10 Euler–Maclaurin Bernoulli correction sum matching
`PaperLib.NumberTheory.ExplicitPrimeAbundancy.emBernSum`. -/
@[expose] def sEmBernSum (sigNum sigDen tNum tDen N : ℕ) : SPair :=
  let q1 := sEmBernFactor sigNum sigDen tNum tDen N 1
  let q2 := sFpCMul q1 (sEmBernFactor sigNum sigDen tNum tDen N 2)
  let q3 := sFpCMul q2 (sEmBernFactor sigNum sigDen tNum tDen N 3)
  let q4 := sFpCMul q3 (sEmBernFactor sigNum sigDen tNum tDen N 4)
  let q5 := sFpCMul q4 (sEmBernFactor sigNum sigDen tNum tDen N 5)
  let q6 := sFpCMul q5 (sEmBernFactor sigNum sigDen tNum tDen N 6)
  let q7 := sFpCMul q6 (sEmBernFactor sigNum sigDen tNum tDen N 7)
  let q8 := sFpCMul q7 (sEmBernFactor sigNum sigDen tNum tDen N 8)
  let q9 := sFpCMul q8 (sEmBernFactor sigNum sigDen tNum tDen N 9)
  match q1, q3, q5, q7, q9 with
  | .mk q11 q12, .mk q31 q32, .mk q51 q52, .mk q71 q72, .mk q91 q92 =>
    .mk (sAdd (sSub (sAdd (sSub (sDivNat q11 12) (sDivNat q31 120))
          (sDivNat q51 252)) (sDivNat q71 240)) (sDivNat q91 132))
        (sAdd (sSub (sAdd (sSub (sDivNat q12 12) (sDivNat q32 120))
          (sDivNat q52 252)) (sDivNat q72 240)) (sDivNat q92 132))

private lemma sEmBernSum_aux (f : ℕ → SPair) (g : ℕ → ℤ × ℤ)
    (hf : ∀ m, toZPair (f m) = g m) :
    toZPair (let q1 := f 1
      let q2 := sFpCMul q1 (f 2); let q3 := sFpCMul q2 (f 3)
      let q4 := sFpCMul q3 (f 4); let q5 := sFpCMul q4 (f 5)
      let q6 := sFpCMul q5 (f 6); let q7 := sFpCMul q6 (f 7)
      let q8 := sFpCMul q7 (f 8); let q9 := sFpCMul q8 (f 9)
      match q1, q3, q5, q7, q9 with
      | .mk q11 q12, .mk q31 q32, .mk q51 q52, .mk q71 q72, .mk q91 q92 =>
        .mk (sAdd (sSub (sAdd (sSub (sDivNat q11 12) (sDivNat q31 120))
              (sDivNat q51 252)) (sDivNat q71 240)) (sDivNat q91 132))
            (sAdd (sSub (sAdd (sSub (sDivNat q12 12) (sDivNat q32 120))
              (sDivNat q52 252)) (sDivNat q72 240)) (sDivNat q92 132))) =
    (let (q1a, q1b) := g 1
     strictInt q1a fun q11 => strictInt q1b fun q12 =>
     let q2 := fpCMul (q11, q12) (g 2)
     let (q3a, q3b) := fpCMul q2 (g 3)
     strictInt q3a fun q31 => strictInt q3b fun q32 =>
     let q4 := fpCMul (q31, q32) (g 4)
     let (q5a, q5b) := fpCMul q4 (g 5)
     strictInt q5a fun q51 => strictInt q5b fun q52 =>
     let q6 := fpCMul (q51, q52) (g 6)
     let (q7a, q7b) := fpCMul q6 (g 7)
     strictInt q7a fun q71 => strictInt q7b fun q72 =>
     let q8 := fpCMul (q71, q72) (g 8)
     let (q9a, q9b) := fpCMul q8 (g 9)
     (q11 / 12 - q31 / 120 + q51 / 252 - q71 / 240 + q9a / 132,
      q12 / 12 - q32 / 120 + q52 / 252 - q72 / 240 + q9b / 132)) := by
  have step (p : SPair) (r : ℤ × ℤ) (hp : toZPair p = r) (m : ℕ) :
      toZPair (sFpCMul p (f m)) = fpCMul r (g m) := by rw [toZPair_sFpCMul, hp, hf m]
  have h1 : toZPair (f 1) = g 1 := hf 1
  rcases hq1 : f 1 with ⟨q11, q12⟩; rw [hq1] at h1
  rcases hg1 : g 1 with ⟨g11, g12⟩; rw [hg1] at h1
  have h3 := step _ _ (step _ _ h1 2) 3
  rcases hq3 : sFpCMul (sFpCMul (.mk q11 q12) (f 2)) (f 3) with ⟨q31, q32⟩; rw [hq3] at h3
  rcases hg3 : fpCMul (fpCMul (g11, g12) (g 2)) (g 3) with ⟨g31, g32⟩; rw [hg3] at h3
  have h5 := step _ _ (step _ _ h3 4) 5
  rcases hq5 : sFpCMul (sFpCMul (.mk q31 q32) (f 4)) (f 5) with ⟨q51, q52⟩; rw [hq5] at h5
  rcases hg5 : fpCMul (fpCMul (g31, g32) (g 4)) (g 5) with ⟨g51, g52⟩; rw [hg5] at h5
  have h7 := step _ _ (step _ _ h5 6) 7
  rcases hq7 : sFpCMul (sFpCMul (.mk q51 q52) (f 6)) (f 7) with ⟨q71, q72⟩; rw [hq7] at h7
  rcases hg7 : fpCMul (fpCMul (g51, g52) (g 6)) (g 7) with ⟨g71, g72⟩; rw [hg7] at h7
  have h9 := step _ _ (step _ _ h7 8) 9
  rcases hq9 : sFpCMul (sFpCMul (.mk q71 q72) (f 8)) (f 9) with ⟨q91, q92⟩; rw [hq9] at h9
  rcases hg9 : fpCMul (fpCMul (g71, g72) (g 8)) (g 9) with ⟨g91, g92⟩; rw [hg9] at h9
  dsimp only
  simp only [strictInt_eq]
  rw [hq3, hg3, hq5, hg5, hq7, hg7, hq9, hg9]
  simp only [toZPair, Prod.mk.injEq] at h1 h3 h5 h7 h9
  simp only [toZPair, toZ_sAdd, toZ_sSub, toZ_sDivNat,
    h1.1, h1.2, h3.1, h3.2, h5.1, h5.2, h7.1, h7.2, h9.1, h9.2]
  rfl

private lemma toZPair_sEmBernSum (sigNum sigDen tNum tDen N : ℕ) :
    toZPair (sEmBernSum sigNum sigDen tNum tDen N) = emBernSum sigNum sigDen tNum tDen N := by
  rw [emBernSum_def]
  exact sEmBernSum_aux (sEmBernFactor sigNum sigDen tNum tDen N)
    (emBernFactor sigNum sigDen tNum tDen N) (toZPair_sEmBernFactor sigNum sigDen tNum tDen N)

/-- Combine partial sum, `N`-th term, pole factor, and Bernoulli sum into `sZetaEM5Core`. -/
@[expose] def sZetaEM5Combine (N : ℕ) (sPair nPair invSm1 bernPair : SPair) (invSqN : ℕ) :
    SPair × ℕ :=
  match sPair, nPair with
  | .mk s1 s2, .mk nms1 nms2 =>
    match sFpCMul (.mk (sMul (.pos N) nms1) (sMul (.pos N) nms2)) invSm1,
          sFpCMul (.mk nms1 nms2) bernPair with
    | .mk p1 p2, .mk b1 b2 =>
      (.mk (sAdd (sAdd (sAdd s1 (sDivNat nms1 2)) p1) b1)
           (sAdd (sAdd (sAdd s2 (sDivNat nms2 2)) p2) b2), invSqN)

private lemma sZetaEM5Combine_eq (N : ℕ) (sPair nPair invSm1 bernPair : SPair) (invSqN : ℕ) :
    let res := sZetaEM5Combine N sPair nPair invSm1 bernPair invSqN
    (toZPair res.1, res.2) =
      zetaEM5Combine N (toZPair sPair) (toZPair nPair) (toZPair invSm1) (toZPair bernPair)
        invSqN := by
  rcases sPair with ⟨s1, s2⟩; rcases nPair with ⟨n1, n2⟩
  simp only [sZetaEM5Combine, zetaEM5Combine_def, toZPair]
  have hp := toZPair_sFpCMul (.mk (sMul (.pos N) n1) (sMul (.pos N) n2)) invSm1
  have hb := toZPair_sFpCMul (.mk n1 n2) bernPair
  rcases h1 : sFpCMul (.mk (sMul (.pos N) n1) (sMul (.pos N) n2)) invSm1 with ⟨p1, p2⟩
  rcases h2 : sFpCMul (.mk n1 n2) bernPair with ⟨b1, b2⟩
  rw [h1] at hp; rw [h2] at hb; simp only [toZPair, toZ_sMul, toZ_pos] at hp hb
  rw [← hp, ← hb]; simp [toZ_sAdd, toZ_sDivNat]

/-- Pure-`Nat` order-10 Euler–Maclaurin approximation matching
`PaperLib.NumberTheory.ExplicitPrimeAbundancy.zetaEM5Core`. -/
@[expose] def sZetaEM5Core (sigNum sigDen tNum tDen N : ℕ) (useInvSqrt : Bool) : SPair × ℕ :=
  let sPair := acc4ToSPair (nSumZTree sigNum sigDen tNum tDen useInvSqrt N zetaTree)
  match sLookupZTree N zetaTree with
  | (invSqN, lgN) =>
    let nPair := sEmTerm sigNum sigDen tNum tDen useInvSqrt invSqN lgN
    let a := sMul (sSubNatNat sigNum sigDen) (.pos tDen)
    let b := SInt.pos (Nat.mul tNum sigDen)
    let d := SInt.pos (Nat.mul sigDen tDen)
    let den := sAdd (sMul a a) (sMul b b)
    let invSm1 := SPair.mk (sEdiv (sMul (.pos 1000000000) (sMul a d)) den)
                           (sEdiv (sNeg (sMul (.pos 1000000000) (sMul b d))) den)
    sZetaEM5Combine N sPair nPair invSm1 (sEmBernSum sigNum sigDen tNum tDen N) invSqN

/-- Equivalence between `sZetaEM5Core` and
`PaperLib.NumberTheory.ExplicitPrimeAbundancy.zetaEM5Core`. -/
theorem sZetaEM5Core_eq (sigNum sigDen tNum tDen N : ℕ) (useInvSqrt : Bool) :
    let res := sZetaEM5Core sigNum sigDen tNum tDen N useInvSqrt
    (toZPair res.1, res.2) = zetaEM5Core sigNum sigDen tNum tDen N useInvSqrt := by
  simp only [sZetaEM5Core, zetaEM5Core_def, zetaEM5CoreAux_def, sLookupZTree_eq]
  rcases lookupZTree N zetaTree with ⟨invSqN, lgN⟩
  rw [sZetaEM5Combine_eq]
  congr 1
  · exact toZPair_nSumZTree sigNum sigDen tNum tDen useInvSqrt N zetaTree
  · exact toZPair_sEmTerm sigNum sigDen tNum tDen useInvSqrt invSqN lgN
  · have hm (x y : ℕ) : Nat.mul x y = x * y := rfl
    simp only [toZPair, toZ_sEdiv, toZ_sNeg, toZ_sMul, toZ_sAdd, toZ_sSubNatNat, toZ_pos,
      fpS_def, hm]
    push_cast; congr 1 <;> congr 1 <;> ring
  · exact toZPair_sEmBernSum sigNum sigDen tNum tDen N

/-! ### 3. Pure-`Nat` Certified Hardy `Z` and Backlund Top-Line Checkers -/

/-- Pure-`Nat` Stirling phase checker matching
`PaperLib.NumberTheory.ExplicitPrimeAbundancy.checkStirlingTheta`. -/
@[expose] def sCheckStirlingTheta (tNum tDen : ℕ) (θ : SInt) : Bool :=
  let l0 := sDivNat (sMul (sMul (.pos 2) (sAdd (.pos 392699081) θ)) (.pos tDen)) tNum
  let delta := SInt.pos (Nat.div (Nat.mul 1000000000 tDen) (Nat.mul 2 tNum))
  let lo := sSub l0 delta
  let hi := sAdd l0 delta
  sLe (.neg 999999999) lo &&
  sLe hi (.pos 6000000000) &&
  sLt (sMul (sMul (.pos 17079500) (sExpSplit lo)) (.pos tDen))
    (sMul (.pos 1000000) (sMul (.pos 1000000000) (.pos tNum))) &&
  sLt (sMul (.pos 1000000) (sMul (.pos 1000000000) (.pos tNum)))
    (sMul (sMul (.pos 17079400) (sExpSplit hi)) (.pos tDen))

private lemma sCheckStirlingTheta_eq (tNum tDen : ℕ) (θ : SInt) :
    sCheckStirlingTheta tNum tDen θ = checkStirlingTheta tNum tDen (toZ θ) := by
  unfold sCheckStirlingTheta; rw [checkStirlingTheta_def]
  simp only [sLe_eq, sLt_eq, toZ_sSub, toZ_sAdd, toZ_sMul, toZ_sExpSplit]
  have hl0 : toZ (sDivNat (sMul (sMul (.pos 2) (sAdd (.pos 392699081) θ)) (.pos tDen)) tNum) =
      (2 * (toZ θ + ((fpPi / 8 : ℕ) : ℤ)) * (tDen : ℤ)) / (tNum : ℤ) := by
    simp only [toZ_sDivNat, toZ_sMul, toZ_sAdd, toZ_pos]
    have hpi : ((392699081 : ℕ) : ℤ) = ((fpPi / 8 : ℕ) : ℤ) := rfl
    rw [hpi]; congr 1; ring
  have hdel : toZ (.pos (Nat.div (Nat.mul 1000000000 tDen) (Nat.mul 2 tNum))) =
      ((fpS : ℤ) * (tDen : ℤ)) / (2 * (tNum : ℤ)) := rfl
  have hnS : toZ (.neg 999999999) = -(fpS : ℤ) := rfl
  have h6S : toZ (.pos 6000000000) = 6 * (fpS : ℤ) := rfl
  have hm (c : ℕ) (x : ℤ) : toZ (.pos c) * x * toZ (.pos tDen) = x * (c : ℤ) * (tDen : ℤ) := by
    simp only [toZ_pos]; ring
  have hrhs : toZ (.pos 1000000) * (toZ (.pos 1000000000) * toZ (.pos tNum)) =
      (tNum : ℤ) * (fpS : ℤ) * 1000000 := by
    simp only [toZ_pos, fpS_def]; ring
  rw [hl0, hdel, hnS, h6S, hm 17079500, hm 17079400, hrhs]; rfl

/-- Pure-`Nat` Hardy `Z`-sign checker matching
`PaperLib.NumberTheory.ExplicitPrimeAbundancy.checkHardyZSign`. -/
@[expose] def sCheckHardyZSign (tNum tDen N : ℕ) (θ : SInt) (pos : Bool) : Bool :=
  Nat.blt 0 tDen &&
  Nat.ble (Nat.mul 12 tDen) tNum &&
  Nat.ble tNum (Nat.mul 671 tDen) &&
  Nat.ble 8 N &&
  Nat.ble N 168 &&
  Nat.ble tNum (Nat.mul (Nat.mul 4 N) tDen) &&
  sLe (.neg 9999999999999) θ &&
  sLe θ (.pos 10000000000000) &&
  sCheckStirlingTheta tNum tDen θ &&
  match sZetaEM5Core 1 2 tNum tDen N true, sCosSinS θ with
  | (.mk z1 z2, invSqN), .mk cTh sTh =>
    let proj := sSub (sFpMul cTh z1) (sFpMul sTh z2)
    let remS : ℕ :=
      Nat.add (Nat.div (Nat.mul (Nat.mul 5 (Nat.pow (Nat.add tNum (Nat.mul 10 tDen)) 10))
        (Nat.add invSqN 1)) (Nat.mul (Nat.mul 2155507200 (Nat.pow tDen 10)) (Nat.pow N 9))) 1
    let totErr := SInt.pos (Nat.add 2000000 (Nat.add remS (Nat.mul 80000 N)))
    Nat.ble (Nat.add (sNatAbs z1) (sNatAbs z2)) 200000000000 &&
    if pos then sLt totErr proj else sLt totErr (sNeg proj)

private lemma sCheckHardyZSign_eq (tNum tDen N : ℕ) (θS : ℤ) (pos : Bool) :
    sCheckHardyZSign tNum tDen N (ofZ θS) pos = checkHardyZSign tNum tDen N θS pos := by
  have hcore := sZetaEM5Core_eq 1 2 tNum tDen N true
  have hcs := toZPair_sCosSinS (ofZ θS)
  rw [toZ_ofZ] at hcs
  simp only [sCheckHardyZSign, checkHardyZSign_def, blt_eq_decide, ble_eq_decide,
    sLe_eq, sCheckStirlingTheta_eq, toZ_ofZ]
  have hn13 : toZ (.neg 9999999999999) = -(10 ^ 13 : ℤ) := rfl
  have hp13 : toZ (.pos 10000000000000) = (10 ^ 13 : ℤ) := rfl
  rw [hn13, hp13]
  rcases hz : sZetaEM5Core 1 2 tNum tDen N true with ⟨⟨z1, z2⟩, invSqN⟩
  rcases hc : sCosSinS (ofZ θS) with ⟨cTh, sTh⟩
  rw [hz] at hcore; rw [hc] at hcs; rw [← hcore, ← hcs]
  simp only [toZPair, sNatAbs_eq, sLt_eq, toZ_sNeg, toZ_sSub, toZ_sFpMul, toZ_pos]
  have htot (r : ℕ) : Nat.add 2000000 (Nat.add r (Nat.mul 80000 N)) =
      r + N * 80000 + 2000000 := by
    change 2000000 + (r + 80000 * N) = r + N * 80000 + 2000000; omega
  rw [htot]; rfl

/-- Pure-`Nat` list Hardy `Z`-sign checker matching
`PaperLib.NumberTheory.ExplicitPrimeAbundancy.checkHardyZList`. -/
@[expose] def sCheckHardyZList : List (ℕ × ℕ × ℕ × ℤ × Bool) → Bool
  | [] => true
  | (tNum, tDen, N, θS, pos) :: rest =>
    sCheckHardyZSign tNum tDen N (ofZ θS) pos && sCheckHardyZList rest

/-- `sCheckHardyZList` succeeds vacuously on the empty list. -/
@[simp] theorem sCheckHardyZList_nil : sCheckHardyZList [] = true := rfl

/-- `sCheckHardyZList` distributes over list concatenation. -/
@[simp] theorem sCheckHardyZList_append (l₁ l₂ : List (ℕ × ℕ × ℕ × ℤ × Bool)) :
    sCheckHardyZList (l₁ ++ l₂) = (sCheckHardyZList l₁ && sCheckHardyZList l₂) := by
  induction l₁ with
  | nil => simp [sCheckHardyZList]
  | cons p rest ih =>
    rcases p with ⟨tNum, tDen, N, θS, pos⟩
    simp [sCheckHardyZList, ih, Bool.and_assoc]

/-- Equivalence between `sCheckHardyZList` and
`PaperLib.NumberTheory.ExplicitPrimeAbundancy.checkHardyZList`. -/
theorem sCheckHardyZList_eq (pts : List (ℕ × ℕ × ℕ × ℤ × Bool)) :
    sCheckHardyZList pts = checkHardyZList pts := by
  induction pts with
  | nil => rw [checkHardyZList_nil]; rfl
  | cons p rest ih =>
    rcases p with ⟨tNum, tDen, N, θS, pos⟩
    rw [checkHardyZList_cons]
    simp only [sCheckHardyZList, sCheckHardyZSign_eq, ih]

/-- Soundness of `sCheckHardyZList`: every point in a certified list has the stated `hardyZ`
sign. -/
theorem sCheckHardyZList_sound {pts : List (ℕ × ℕ × ℕ × ℤ × Bool)}
    (hchk : sCheckHardyZList pts = true) :
    ∀ p ∈ pts,
      if p.2.2.2.2 then 0 < hardyZ ((p.1 : ℝ) / (p.2.1 : ℝ))
      else hardyZ ((p.1 : ℝ) / (p.2.1 : ℝ)) < 0 :=
  checkHardyZList_sound (sCheckHardyZList_eq pts ▸ hchk)

/-- Pure-`Nat` Backlund top-line midpoint checker matching
`PaperLib.NumberTheory.ExplicitPrimeAbundancy.checkTopLinePt`. -/
@[expose] def sCheckTopLinePt (sigNum sigDen N marginS : ℕ) : Bool :=
  Nat.blt 0 sigDen &&
  Nat.ble sigDen (Nat.mul 2 sigNum) &&
  Nat.ble sigNum (Nat.mul 2 sigDen) &&
  Nat.ble 160 N &&
  Nat.ble N 168 &&
  match sZetaEM5Core sigNum sigDen 671 1 N false with
  | (.mk z1 _, invSqN) =>
    let remS : ℕ :=
      Nat.add (Nat.div (Nat.mul 108846320099385937265077253120 (Nat.add invSqN 1))
        (Nat.mul 2155507200 (Nat.pow N 9))) 1
    let tot := SInt.pos (Nat.add marginS (Nat.add 2000000 (Nat.add remS (Nat.mul 80000 N))))
    sLt tot z1

private lemma sCheckTopLinePt_eq (sigNum sigDen N marginS : ℕ) :
    sCheckTopLinePt sigNum sigDen N marginS = checkTopLinePt sigNum sigDen N marginS := by
  have hcore := sZetaEM5Core_eq sigNum sigDen 671 1 N false
  simp only [sCheckTopLinePt, checkTopLinePt_def, blt_eq_decide, ble_eq_decide]
  rcases hz : sZetaEM5Core sigNum sigDen 671 1 N false with ⟨⟨z1, z2⟩, invSqN⟩
  rw [hz] at hcore; rw [← hcore]; simp only [toZPair, sLt_eq]
  have hc1 : (108846320099385937265077253120 : ℕ) = 5 * 682 ^ 10 := by norm_num
  have hc2 : (2155507200 : ℕ) = 66 * 3628800 * 9 := by norm_num
  have htot (r : ℕ) : toZ (.pos (Nat.add marginS (Nat.add 2000000 (Nat.add r (Nat.mul 80000 N))))) =
      (marginS : ℤ) + ((r + N * 80000 + 2000000 : ℕ) : ℤ) := by
    rw [toZ_pos]
    have hn : Nat.add marginS (Nat.add 2000000 (Nat.add r (Nat.mul 80000 N))) =
        marginS + (r + N * 80000 + 2000000) := by
      change marginS + (2000000 + (r + 80000 * N)) = _; omega
    rw [hn, Nat.cast_add]
  rw [htot, hc1, hc2]; rfl

/-- Pure-`Nat` range checker matching
`PaperLib.NumberTheory.ExplicitPrimeAbundancy.checkTopLineRange`. -/
@[expose] def sCheckTopLineRange (base den count N marginS : ℕ) : Bool :=
  match count with
  | 0 => true
  | k + 1 =>
    sCheckTopLinePt (Nat.add (Nat.add base (Nat.mul 2 k)) 1) den N marginS &&
      sCheckTopLineRange base den k N marginS

/-- `sCheckTopLineRange` succeeds vacuously for zero points. -/
@[simp] theorem sCheckTopLineRange_zero (base den N marginS : ℕ) :
    sCheckTopLineRange base den 0 N marginS = true := rfl

/-- Equivalence between `sCheckTopLineRange` and
`PaperLib.NumberTheory.ExplicitPrimeAbundancy.checkTopLineRange`. -/
theorem sCheckTopLineRange_eq (base den : ℕ) :
    ∀ (count N marginS : ℕ),
      sCheckTopLineRange base den count N marginS = checkTopLineRange base den count N marginS
  | 0, _, _ => by rw [checkTopLineRange_zero]; rfl
  | k + 1, N, marginS => by
    rw [sCheckTopLineRange, checkTopLineRange_succ, sCheckTopLinePt_eq,
      sCheckTopLineRange_eq base den k]
    rfl

/-- Soundness of `sCheckTopLineRange`: certifies every midpoint `(base + 2 * k + 1) / den`,
`k < count`, on `Im s = 671`. -/
theorem sCheckTopLineRange_sound {base den count N marginS : ℕ}
    (hchk : sCheckTopLineRange base den count N marginS = true) :
    ∀ k < count,
      (marginS : ℝ) / (fpS : ℝ) <
        (riemannZeta ((((base + 2 * k + 1 : ℕ) : ℝ) / (den : ℝ) : ℂ) + (671 : ℂ) * I)).re :=
  checkTopLineRange_sound ((sCheckTopLineRange_eq base den count N marginS) ▸ hchk)

/-! ### 4. Generic Alternating-Sign Grid and Reciprocal-Sum Verifiers -/

/-- Check that two adjacent rational grid entries `(a₁, b₁, ..., p₁)` and `(a₂, b₂, ..., p₂)` are
positive, strictly increasing (`a₁ / b₁ < a₂ / b₂`), and have opposite signs (`p₁ ≠ p₂`). -/
@[expose] def checkJoin (p1 p2 : ℕ × ℕ × ℕ × ℤ × Bool) : Bool :=
  Nat.blt 0 p1.1 && Nat.blt 0 p1.2.1 && Nat.blt 0 p2.2.1 &&
    Nat.blt (Nat.mul p1.1 p2.2.1) (Nat.mul p2.1 p1.2.1) && (p1.2.2.2.2 != p2.2.2.2.2)

/-- Verify strict monotonicity, sign alternation, and final endpoint `(tEndNum, tEndDen)` for a
nonempty rational grid list. -/
@[expose] def checkGridStep (tEndNum tEndDen : ℕ) : List (ℕ × ℕ × ℕ × ℤ × Bool) → Bool
  | [] => false
  | [(a, b, _, _, _)] => Nat.blt 0 b && Nat.beq a tEndNum && Nat.beq b tEndDen
  | p1 :: p2 :: rest => checkJoin p1 p2 && checkGridStep tEndNum tEndDen (p2 :: rest)

/-- Verify `checkJoin` along a chunk and across its junction with a trailing head element `h2`. -/
@[expose] def checkGridChunk : List (ℕ × ℕ × ℕ × ℤ × Bool) → (ℕ × ℕ × ℕ × ℤ × Bool) → Bool
  | [], _ => true
  | [p1], h2 => checkJoin p1 h2
  | p1 :: p2 :: rest, h2 => checkJoin p1 p2 && checkGridChunk (p2 :: rest) h2

/-- Append decomposition for `checkGridStep`. -/
theorem checkGridStep_append (tEndNum tEndDen : ℕ) :
    ∀ (l₁ : List (ℕ × ℕ × ℕ × ℤ × Bool)) (h₂ : ℕ × ℕ × ℕ × ℤ × Bool)
      (t₂ : List (ℕ × ℕ × ℕ × ℤ × Bool)),
      l₁ ≠ [] →
      checkGridStep tEndNum tEndDen (l₁ ++ h₂ :: t₂) =
        (checkGridChunk l₁ h₂ && checkGridStep tEndNum tEndDen (h₂ :: t₂))
  | [], _, _, hne => absurd rfl hne
  | [_], _, _, _ => rfl
  | p1 :: p2 :: rest, h₂, t₂, _ => by
    have ih := checkGridStep_append tEndNum tEndDen (p2 :: rest) h₂ t₂ (List.cons_ne_nil _ _)
    change (checkJoin p1 p2 && checkGridStep tEndNum tEndDen ((p2 :: rest) ++ h₂ :: t₂)) =
      ((checkJoin p1 p2 && checkGridChunk (p2 :: rest) h₂) &&
        checkGridStep tEndNum tEndDen (h₂ :: t₂))
    rw [ih, Bool.and_assoc]

/-- Scaled upper-bound accumulator for `∑_{k=0}^{n-2} 2 / (a_k / b_k)` omitting the last grid
point. -/
@[expose] def sumInvDropLast : List (ℕ × ℕ × ℕ × ℤ × Bool) → ℕ
  | [] => 0
  | [_] => 0
  | (a, b, _, _, _) :: rest =>
    Nat.add (Nat.add (Nat.div (Nat.mul 2000000000 b) a) 1) (sumInvDropLast rest)

/-- Scaled upper-bound accumulator for `∑ 2 / (a_k / b_k)` over all points in a grid chunk. -/
@[expose] def sumInvAll : List (ℕ × ℕ × ℕ × ℤ × Bool) → ℕ
  | [] => 0
  | (a, b, _, _, _) :: rest =>
    Nat.add (Nat.add (Nat.div (Nat.mul 2000000000 b) a) 1) (sumInvAll rest)

/-- Append decomposition for `sumInvDropLast`. -/
theorem sumInvDropLast_append :
    ∀ (l₁ : List (ℕ × ℕ × ℕ × ℤ × Bool)) (h₂ : ℕ × ℕ × ℕ × ℤ × Bool)
      (t₂ : List (ℕ × ℕ × ℕ × ℤ × Bool)),
      sumInvDropLast (l₁ ++ h₂ :: t₂) = sumInvAll l₁ + sumInvDropLast (h₂ :: t₂)
  | [], _, _ => by simp [sumInvAll]
  | [(a, b, _, _, _)], h₂, t₂ => by
    change (((2000000000 * b) / a + 1) + sumInvDropLast (h₂ :: t₂)) =
      (((2000000000 * b) / a + 1) + 0) + sumInvDropLast (h₂ :: t₂)
    omega
  | (a, b, _, _, _) :: p2 :: rest, h₂, t₂ => by
    have ih := sumInvDropLast_append (p2 :: rest) h₂ t₂
    change ((2000000000 * b) / a + 1) + sumInvDropLast ((p2 :: rest) ++ h₂ :: t₂) =
      (((2000000000 * b) / a + 1) + sumInvAll (p2 :: rest)) + sumInvDropLast (h₂ :: t₂)
    rw [ih]; omega

/-- Soundness of `checkGridStep`: certifies positivity, strict monotonicity, sign alternation,
and the terminal endpoint `(tEndNum, tEndDen)`. -/
theorem checkGridStep_sound (tEndNum tEndDen : ℕ) :
    ∀ (l : List (ℕ × ℕ × ℕ × ℤ × Bool)), checkGridStep tEndNum tEndDen l = true →
      (∀ (k : ℕ) (hk : k + 1 < l.length),
        0 < l[k].1 ∧ 0 < l[k].2.1 ∧ 0 < l[k + 1].2.1 ∧
        (l[k].1 : ℝ) / (l[k].2.1 : ℝ) < (l[k + 1].1 : ℝ) / (l[k + 1].2.1 : ℝ) ∧
        l[k].2.2.2.2 ≠ l[k + 1].2.2.2.2) ∧
      (∀ (_ : 0 < l.length),
        l[l.length - 1].1 = tEndNum ∧ l[l.length - 1].2.1 = tEndDen)
  | [], h => by simp [checkGridStep] at h
  | [(a, b, _, _, _)], hchk => by
      simp only [checkGridStep, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hchk
      exact ⟨fun _ hk => by simp at hk, fun _ => ⟨hchk.1.2, hchk.2⟩⟩
  | (a1, b1, n1, th1, p1) :: (a2, b2, n2, th2, p2) :: rest, hchk => by
      simp only [checkGridStep, checkJoin, Bool.and_eq_true, Nat.blt_eq, bne_iff_ne] at hchk
      obtain ⟨⟨⟨⟨⟨ha1, hb1⟩, hb2⟩, hlt⟩, hne⟩, hrest⟩ := hchk
      obtain ⟨ih_step, ih_last⟩ :=
        checkGridStep_sound tEndNum tEndDen ((a2, b2, n2, th2, p2) :: rest) hrest
      refine ⟨fun k hk => ?_, fun _ => by simpa using ih_last (by simp)⟩
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero, Nat.zero_add, List.getElem_cons_succ]
        refine ⟨ha1, hb1, hb2, ?_, hne⟩
        have hb1R : (0 : ℝ) < (b1 : ℝ) := by exact_mod_cast hb1
        have hb2R : (0 : ℝ) < (b2 : ℝ) := by exact_mod_cast hb2
        rw [div_lt_div_iff₀ hb1R hb2R]; exact_mod_cast hlt
      | succ k' => exact ih_step k' (by simpa using hk)

/-- Soundness of `sumInvDropLast`: bounds the reciprocal-ordinate sum `∑ 2 / t_k` by
`sumInvDropLast l / fpS`. -/
theorem sumInvDropLast_sound :
    ∀ (l : List (ℕ × ℕ × ℕ × ℤ × Bool)),
      (∀ (k : ℕ) (hk : k + 1 < l.length), 0 < l[k].1 ∧ 0 < l[k].2.1) →
      ∑ k : Fin (l.length - 1),
        (2 : ℝ) / ((l[k.val]'(by omega)).1 / ((l[k.val]'(by omega)).2.1 : ℝ)) ≤
        (sumInvDropLast l : ℝ) / (fpS : ℝ)
  | [], _ => by simp [sumInvDropLast]
  | [_], _ => by simp [sumInvDropLast]
  | (a1, b1, n1, th1, p1) :: (a2, b2, n2, th2, p2) :: rest, hpos => by
      have h0 : 0 < a1 ∧ 0 < b1 := by simpa using hpos 0 (by simp)
      have ha1_pos : (0 : ℝ) < (a1 : ℝ) := by exact_mod_cast h0.1
      have hrest := sumInvDropLast_sound ((a2, b2, n2, th2, p2) :: rest) (fun k hk =>
        hpos (k + 1) (by simpa using hk))
      have h2S : 2 * fpS = 2000000000 := rfl
      have hterm : (2 : ℝ) / ((a1 : ℝ) / (b1 : ℝ)) ≤
          (((2000000000 * b1) / a1 + 1 : ℕ) : ℝ) / (fpS : ℝ) := by
        have hdiv : 2 * fpS * b1 < ((2 * fpS * b1) / a1 + 1) * a1 := by
          have h := Nat.lt_div_mul_add (a := 2 * fpS * b1) h0.1; linarith
        rw [h2S] at hdiv
        have hdivR : (2 : ℝ) * (fpS : ℝ) * (b1 : ℝ) <
            (((2000000000 * b1) / a1 + 1 : ℕ) : ℝ) * (a1 : ℝ) := by
          have hS : (2 : ℝ) * (fpS : ℝ) = 2000000000 := by norm_num [fpS_def]
          rw [hS]; exact_mod_cast hdiv
        rw [div_div_eq_mul_div, div_le_div_iff₀ ha1_pos fpS_pos_real]; linarith
      change ∑ k : Fin (rest.length + 1), _ ≤ _
      rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, List.getElem_cons_zero]
      have hcast_rhs :
          (sumInvDropLast ((a1, b1, n1, th1, p1) :: (a2, b2, n2, th2, p2) :: rest) : ℝ) /
            (fpS : ℝ) =
          (((2000000000 * b1) / a1 + 1 : ℕ) : ℝ) / (fpS : ℝ) +
          (sumInvDropLast ((a2, b2, n2, th2, p2) :: rest) : ℝ) / (fpS : ℝ) := by
        change (((((2000000000 * b1) / a1 + 1) +
          sumInvDropLast ((a2, b2, n2, th2, p2) :: rest) : ℕ) : ℝ) / (fpS : ℝ)) = _
        rw [Nat.cast_add, add_div]
      rw [hcast_rhs]; exact add_le_add hterm (by simpa using hrest)

end

end PaperLib.NumberTheory.RiemannZeta
