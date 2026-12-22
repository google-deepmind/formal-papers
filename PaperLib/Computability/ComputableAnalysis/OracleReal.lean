module

public import PaperLib.Computability.ComputableAnalysis.CauchyReal
public import PaperLib.Computability.TuringDegree.SingleOracle.Use.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Computability.Primrec.Arithmetic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.List.GetD
import TauCeti.Computability.SingleOracle.Primrec

/-!
# Dyadic Real Oracles, Oracle Turing Machines on Reals, and Continuity

This module develops the oracle-Turing-machine model of real-number computability over dyadic
rational approximations (`TauCeti.Oracle.Single.Code`) and bridges it to `cauchyRepReal`:
- Dyadic rationals `IsDyadicRat` (`dyadicRat`, subring closure, witnesses) and dyadic real oracles
  `IsDyadicOracle` (including strict half-modulus oracle existence for every `x : ℝ`).
- Real evaluation `ComputesRealAt` / `ComputesRealAtLe` via `encodeRatOracle`, pointwise/uniform
  computability `IsOracleComputableAt` / `IsOracleComputableOn`, and `IsOracleComputableReal`.
- Continuity (`IsOracleComputableOn.continuousOn`), equivalence with `IsComputableMap` on
  `cauchyRepReal.subtype`, and analytic closure (`abs`, `exp`, `log`, `rpow`, `inv`, `fract`,
  `floor` away from `ℤ`, and `Int.fract (1 / x)`).

## Main declarations

- `Computability.dyadicRat`, `Computability.IsDyadicRat`, `Computability.IsDyadicOracle`,
  `Computability.exists_isDyadicOracle_half`, `Computability.exists_isDyadicOracle`.
- `Computability.encodeRatOracle`, `Computability.ComputesRealAt`,
  `Computability.ComputesRealAtLe`, `Computability.IsOracleComputableAt`,
  `Computability.IsOracleComputableOn`, `Computability.IsOracleComputableReal`,
  `Computability.IsOracleComputableAt_iff_le`, `Computability.isOracleComputableOn_iff_le`,
  `Computability.isOracleComputableReal_iff_isComputablePoint_cauchyRepReal`.
- `Computability.IsOracleComputableOn.continuousOn`,
  `Computability.isOracleComputableOn_iff_isComputableMap_cauchyRepReal`,
  `Computability.isComputableMap_realAbs`, `Computability.isComputableMap_realInv`,
  `Computability.isComputableMap_realExp`, `Computability.isComputableMap_realLog_Ioi`,
  `Computability.isComputableMap_fract`, `Computability.isOracleComputableOn_intFloor_compl`,
  `Computability.isOracleComputableOn_fract_one_div`.

## References

* Ivan O. Shevchenko, Michael Yampolsky, *Computability of Brjuno-like functions*,
  arXiv:2501.04195 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Topology

namespace Computability

open Weihrauch TauCeti.Oracle.Single PaperLib.Oracle.Single

private abbrev encodeRatDen (q : ℚ) : ℕ := @Encodable.encode ℚ Primcodable.toEncodable q
private lemma ofNat_encodeRatDen (q : ℚ) : Denumerable.ofNat ℚ (encodeRatDen q) = q :=
  Denumerable.ofNat_encode q
private lemma computable_encodeRat_std : Computable (Encodable.encode : ℚ → ℕ) :=
  Primrec₂.natPair.to_comp.comp (Computable.encode.comp computable_rat_num) computable_rat_den
private def decodeRatStd (k : ℕ) : ℚ := Rat.divInt (Denumerable.ofNat ℤ k.unpair.1) k.unpair.2
private lemma computable_decodeRatStd : Computable decodeRatStd :=
  computable_divInt.comp ((Primrec.ofNat ℤ).to_comp.comp (Computable.fst.comp Computable.unpair))
    (primrec_int_ofNat.to_comp.comp (Computable.snd.comp Computable.unpair))
private lemma decodeRatStd_encode (q : ℚ) : decodeRatStd (Encodable.encode q) = q := by
  have heq : Encodable.encode q = Nat.pair (@Encodable.encode ℤ Int.encodable q.num) q.den := rfl
  have hz : Denumerable.ofNat ℤ (@Encodable.encode ℤ Int.encodable q.num) = q.num :=
    Equiv.intEquivNat.symm_apply_apply q.num
  rw [heq, decodeRatStd, Nat.unpair_pair, hz]; exact Rat.num_divInt_den q
private lemma getD_eq_of_isPrefix {u v : List ℕ} (huv : u <+: v) {k : ℕ} (hk : k < u.length) :
    v.getD k 0 = u.getD k 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (hk.trans_le huv.length_le), List.getElem?_eq_getElem hk,
    Option.getD_some, Option.getD_some, huv.getElem hk]
private lemma tendsto_two_zpow_neg :
    Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℤ))) Filter.atTop (𝓝 0) := by
  simpa only [zpow_neg, zpow_natCast, inv_pow] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)
private lemma two_zpow_neg_eq_double (k : ℤ) : (2 : ℝ) ^ (-k) = 2 * (2 : ℝ) ^ (-(k + 1)) := by
  rw [show -k = -(k + 1) + 1 by omega, zpow_add₀ (by norm_num), zpow_one]; ring
private lemma abs_le_abs_sub_add (a b : ℝ) : |a| ≤ |a - b| + |b| := by
  simpa only [sub_zero] using abs_sub_le a b 0
private lemma computable_decide_rat_rel {α : Type*} [Primcodable α] {R : ℚ × ℚ → Prop}
    [DecidablePred R] (hR : ComputablePred R) {f g : α → ℚ}
    (hf : Computable f) (hg : Computable g) : Computable fun a ↦ decide (R (f a, g a)) := by
  obtain ⟨b, hb, heq⟩ := ComputablePred.computable_iff.mp
    (ComputablePred.computable_of_manyOneReducible ⟨_, hf.pair hg, fun _ ↦ Iff.rfl⟩ hR)
  exact hb.of_eq fun a ↦ Bool.eq_iff_iff.mpr (by simpa using (congrFun heq a).symm)
private lemma computable_decide_rat_lt {α : Type*} [Primcodable α] {f g : α → ℚ}
    (hf : Computable f) (hg : Computable g) : Computable fun a ↦ decide (f a < g a) :=
  computable_decide_rat_rel computablePred_rat_lt hf hg
private lemma computable_decide_rat_le {α : Type*} [Primcodable α] {f g : α → ℚ}
    (hf : Computable f) (hg : Computable g) : Computable fun a ↦ decide (f a ≤ g a) :=
  computable_decide_rat_rel computablePred_rat_le hf hg
private lemma computable_rat_floor : Computable (Int.floor : ℚ → ℤ) := by
  have hz : Computable fun p : ℚ × ℕ ↦ (Denumerable.ofNat ℤ p.2 : ℚ) :=
    computable_rat_ofInt.comp ((Primrec.ofNat ℤ).to_comp.comp Computable.snd)
  have hpred : ComputablePred fun p : ℚ × ℕ ↦
      (Denumerable.ofNat ℤ p.2 : ℚ) ≤ p.1 ∧ p.1 < (Denumerable.ofNat ℤ p.2 : ℚ) + 1 :=
    ComputablePred.computable_iff.mpr ⟨_, Primrec.and.to_comp.comp
      (computable_decide_rat_le hz Computable.fst)
      (computable_decide_rat_lt Computable.fst (computable_rat_add.comp hz (Computable.const 1))),
      funext fun _ ↦ propext (by simp)⟩
  have hex : ∀ q : ℚ, ∃ k : ℕ,
      (Denumerable.ofNat ℤ k : ℚ) ≤ q ∧ q < (Denumerable.ofNat ℤ k : ℚ) + 1 := fun q ↦
    ⟨@Encodable.encode ℤ Primcodable.toEncodable ⌊q⌋,
      by rw [Denumerable.ofNat_encode]; exact ⟨Int.floor_le q, Int.lt_floor_add_one q⟩⟩
  exact ((Primrec.ofNat ℤ).to_comp.comp (Computable.find hpred hex)).of_eq fun q ↦
    (Int.floor_eq_iff.mpr (Nat.find_spec (hex q))).symm
private lemma computable_rat_sum_range {α : Type*} [Primcodable α] {b : α → ℕ} {g : α → ℕ → ℚ}
    (hb : Computable b) (hg : Computable₂ g) :
    Computable fun a ↦ ∑ i ∈ Finset.range (b a), g a i := by
  refine (Computable.nat_rec hb (Computable.const (0 : ℚ))
    (computable_rat_add.comp (Computable.snd.comp Computable.snd)
      (hg.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂).of_eq fun a ↦ ?_
  induction b a with
  | zero => simp
  | succ k ih => simp [Finset.sum_range_succ, ih]
private lemma rat_abs_le_natAbs_num (q : ℚ) : |(q : ℝ)| ≤ (q.num.natAbs : ℝ) := by
  rw [Rat.cast_def q, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (q.den : ℝ)),
    ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact div_le_self (by positivity) (by exact_mod_cast q.den_pos)

/-! ### Dyadic rationals and real oracles -/

section Dyadic

/-- Explicit dyadic rational $p \cdot 2^k \in \mathbb{Q}$ from mantissa $p$ and exponent $k$. -/
def dyadicRat (p k : ℤ) : ℚ := (p : ℚ) * (2 : ℚ) ^ k
/-- Definitional equality for `dyadicRat`. -/
theorem dyadicRat_def (p k : ℤ) : dyadicRat p k = (p : ℚ) * (2 : ℚ) ^ k := by rfl
@[simp, grind =] theorem dyadicRat_apply (p k : ℤ) : dyadicRat p k = (p : ℚ) * (2 : ℚ) ^ k := by rfl
/-- Evaluating `dyadicRat` is computable in `(p, k)`. -/
theorem computable_dyadicRat : Computable₂ dyadicRat :=
  (computable_rat_mul.comp (computable_rat_ofInt.comp Computable.fst)
    (computable_rat_zpow.comp (Computable.const (2 : ℚ)) Computable.snd)).to₂

/-- A rational $q \in \mathbb{Q}$ is dyadic if $q = p \cdot 2^k$ for some $p, k \in \mathbb{Z}$. -/
def IsDyadicRat (q : ℚ) : Prop := ∃ p k : ℤ, q = (p : ℚ) * (2 : ℚ) ^ k
/-- Definitional equality for `IsDyadicRat`. -/
theorem isDyadicRat_def (q : ℚ) : IsDyadicRat q = ∃ p k : ℤ, q = (p : ℚ) * (2 : ℚ) ^ k := by rfl
@[simp, grind =] theorem isDyadicRat_iff {q : ℚ} :
    IsDyadicRat q ↔ ∃ p k : ℤ, q = (p : ℚ) * (2 : ℚ) ^ k := Iff.rfl
/-- Every `dyadicRat p k` is a dyadic rational. -/
theorem isDyadicRat_dyadicRat (p k : ℤ) : IsDyadicRat (dyadicRat p k) := ⟨p, k, rfl⟩
/-- Every integer power `(2 : ℚ) ^ k` is a dyadic rational. -/
theorem isDyadicRat_two_zpow (k : ℤ) : IsDyadicRat ((2 : ℚ) ^ k) := ⟨1, k, by simp⟩
/-- Every natural-number power `(2 : ℚ) ^ n` is a dyadic rational. -/
theorem isDyadicRat_two_pow (n : ℕ) : IsDyadicRat ((2 : ℚ) ^ n) := ⟨1, n, by simp⟩
/-- Every integer is a dyadic rational. -/
theorem isDyadicRat_intCast (p : ℤ) : IsDyadicRat (p : ℚ) := ⟨p, 0, by simp⟩
/-- Every natural number is a dyadic rational. -/
theorem isDyadicRat_natCast (n : ℕ) : IsDyadicRat (n : ℚ) := ⟨n, 0, by simp⟩
/-- Zero is a dyadic rational. -/
theorem isDyadicRat_zero : IsDyadicRat 0 := ⟨0, 0, by simp⟩
/-- One is a dyadic rational. -/
theorem isDyadicRat_one : IsDyadicRat 1 := ⟨1, 0, by simp⟩
/-- Dyadic rationals are closed under negation. -/
theorem IsDyadicRat.neg {q : ℚ} (hq : IsDyadicRat q) : IsDyadicRat (-q) := by
  obtain ⟨p, k, rfl⟩ := hq; exact ⟨-p, k, by push_cast; ring⟩
/-- Dyadic rationals are closed under addition. -/
theorem IsDyadicRat.add {q₁ q₂ : ℚ} (h₁ : IsDyadicRat q₁) (h₂ : IsDyadicRat q₂) :
    IsDyadicRat (q₁ + q₂) := by
  obtain ⟨p₁, k₁, rfl⟩ := h₁; obtain ⟨p₂, k₂, rfl⟩ := h₂; let k := min k₁ k₂
  refine ⟨p₁ * 2 ^ (k₁ - k).toNat + p₂ * 2 ^ (k₂ - k).toNat, k, ?_⟩
  have hk₁ : ((k₁ - k).toNat : ℤ) + k = k₁ := by omega
  have hk₂ : ((k₂ - k).toNat : ℤ) + k = k₂ := by omega
  push_cast; rw [add_mul, mul_assoc, mul_assoc, ← zpow_natCast, ← zpow_natCast,
    ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), hk₁, hk₂]
/-- Dyadic rationals are closed under subtraction. -/
theorem IsDyadicRat.sub {q₁ q₂ : ℚ} (h₁ : IsDyadicRat q₁) (h₂ : IsDyadicRat q₂) :
    IsDyadicRat (q₁ - q₂) := sub_eq_add_neg q₁ q₂ ▸ h₁.add h₂.neg
/-- Dyadic rationals are closed under multiplication. -/
theorem IsDyadicRat.mul {q₁ q₂ : ℚ} (h₁ : IsDyadicRat q₁) (h₂ : IsDyadicRat q₂) :
    IsDyadicRat (q₁ * q₂) := by
  obtain ⟨p₁, k₁, rfl⟩ := h₁; obtain ⟨p₂, k₂, rfl⟩ := h₂
  exact ⟨p₁ * p₂, k₁ + k₂, by push_cast; rw [zpow_add₀ (by norm_num)]; ring⟩
/-- Positive non-vacuity witness for `IsDyadicRat`. -/
theorem exists_isDyadicRat : ∃ q : ℚ, IsDyadicRat q := ⟨1, isDyadicRat_one⟩
/-- Negative non-tautology witness: `1 / 3` is not a dyadic rational. -/
theorem exists_not_isDyadicRat : ∃ q : ℚ, ¬ IsDyadicRat q := by
  refine ⟨1 / 3, fun ⟨p, k, hp⟩ ↦ ?_⟩
  rcases le_or_gt 0 k with hk | hk
  · have hz : (1 : ℤ) = 3 * (p * 2 ^ k.toNat) := Rat.intCast_inj.mp (by
      push_cast; rw [← zpow_natCast, Int.toNat_of_nonneg hk]; linarith)
    omega
  · have hq : ((2 ^ (-k).toNat : ℤ) : ℚ) = ((3 * p : ℤ) : ℚ) := by
      push_cast; rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg]
      have hpos : (0 : ℚ) < (2 : ℚ) ^ (-k) := by positivity
      field_simp [hpos.ne'] at hp ⊢; linarith
    have hm : ((2 ^ (-k).toNat : ℕ) : ℤ) = 3 * p := Rat.intCast_inj.mp (by simpa using hq)
    have hpos2 : (0 : ℤ) < ((2 ^ (-k).toNat : ℕ) : ℤ) := by positivity
    have hdvd : 3 ∣ 2 ^ (-k).toNat := ⟨p.toNat, by omega⟩
    have := Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) hdvd; omega

private lemma abs_dyadicMidpoint_sub_le (x : ℝ) (m : ℕ) :
    |(dyadicRat (2 * ⌊x * (2 : ℝ) ^ m⌋ + 1) (-((m : ℤ) + 1)) : ℝ) - x| ≤
      (2 : ℝ) ^ (-((m : ℤ) + 1)) := by
  set y : ℝ := x * (2 : ℝ) ^ m
  have hcast : (dyadicRat (2 * ⌊y⌋ + 1) (-((m : ℤ) + 1)) : ℝ) =
      (2 * (⌊y⌋ : ℝ) + 1) * (2 : ℝ) ^ (-((m : ℤ) + 1)) := by
    simp only [dyadicRat_apply]; push_cast; rfl
  have hmul : x = y * (2 : ℝ) ^ (-(m : ℤ)) := by
    dsimp only [y]; rw [mul_assoc, ← zpow_natCast (2 : ℝ) m, ← zpow_add₀ (by norm_num)]; simp
  rw [hcast, hmul, two_zpow_neg_eq_double m, abs_le]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-((m : ℤ) + 1)) := by positivity
  constructor <;> nlinarith [Int.floor_le y, Int.lt_floor_add_one y]
private def roundDyadic (q : ℚ) (n : ℕ) : ℚ :=
  dyadicRat (2 * ⌊q * (2 : ℚ) ^ n⌋ + 1) (-((n : ℤ) + 1))
private lemma computable_roundDyadic : Computable₂ roundDyadic :=
  (computable_dyadicRat.comp
    (primrec_int_add.to_comp.comp
      (primrec_int_mul.to_comp.comp (Computable.const 2)
        (computable_rat_floor.comp (computable_rat_mul.comp Computable.fst
          (computable_rat_pow.comp (Computable.const (2 : ℚ)) Computable.snd))))
      (Computable.const 1))
    (primrec_int_neg.to_comp.comp (primrec_int_add.to_comp.comp
      (primrec_int_ofNat.to_comp.comp Computable.snd) (Computable.const 1)))).to₂
private lemma abs_roundDyadic_sub_le (q : ℚ) (n : ℕ) :
    |(roundDyadic q n : ℝ) - (q : ℝ)| ≤ (2 : ℝ) ^ (-((n : ℤ) + 1)) := by
  have hfl : ⌊(q : ℝ) * (2 : ℝ) ^ n⌋ = ⌊q * (2 : ℚ) ^ n⌋ :=
    Int.floor_eq_iff.mpr ⟨by exact_mod_cast Int.floor_le (q * (2 : ℚ) ^ n),
      by exact_mod_cast Int.lt_floor_add_one (q * (2 : ℚ) ^ n)⟩
  simpa only [roundDyadic, hfl] using abs_dyadicMidpoint_sub_le (q : ℝ) n

/-- A stream $\phi : \mathbb{N} \to \mathbb{Q}$ is a dyadic oracle for $x \in \mathbb{R}$ if
every $\phi(n)$ is dyadic and $|\phi(n) - x| < 2^{-n}$ for all $n \in \mathbb{N}$. -/
def IsDyadicOracle (φ : ℕ → ℚ) (x : ℝ) : Prop :=
  (∀ n : ℕ, IsDyadicRat (φ n)) ∧ ∀ n : ℕ, |(φ n : ℝ) - x| < (2 : ℝ) ^ (-(n : ℤ))
/-- Definitional equality for `IsDyadicOracle`. -/
theorem isDyadicOracle_def (φ : ℕ → ℚ) (x : ℝ) : IsDyadicOracle φ x =
    ((∀ n : ℕ, IsDyadicRat (φ n)) ∧ ∀ n : ℕ, |(φ n : ℝ) - x| < (2 : ℝ) ^ (-(n : ℤ))) := by rfl
@[simp, grind =] theorem isDyadicOracle_iff {φ : ℕ → ℚ} {x : ℝ} : IsDyadicOracle φ x ↔
    (∀ n : ℕ, IsDyadicRat (φ n)) ∧ ∀ n : ℕ, |(φ n : ℝ) - x| < (2 : ℝ) ^ (-(n : ℤ)) := Iff.rfl
/-- Every real $x$ has a dyadic oracle with strict half-modulus $|\phi(n) - x| < 2^{-(n + 1)}$. -/
theorem exists_isDyadicOracle_half (x : ℝ) :
    ∃ φ : ℕ → ℚ, (∀ n : ℕ, IsDyadicRat (φ n)) ∧
      ∀ n : ℕ, |(φ n : ℝ) - x| < (2 : ℝ) ^ (-((n : ℤ) + 1)) :=
  ⟨fun n ↦ dyadicRat (2 * ⌊x * (2 : ℝ) ^ (n + 2)⌋ + 1) (-((n : ℤ) + 3)),
    fun _ ↦ isDyadicRat_dyadicRat _ _, fun n ↦ by
      have h := abs_dyadicMidpoint_sub_le x (n + 2)
      rw [show -(((n + 2 : ℕ) : ℤ) + 1) = -((n : ℤ) + 3) by omega] at h
      exact h.trans_lt (zpow_lt_zpow_right₀ (by norm_num) (by omega))⟩
/-- Every real number $x$ admits a dyadic oracle `IsDyadicOracle φ x`. -/
theorem exists_isDyadicOracle (x : ℝ) : ∃ φ : ℕ → ℚ, IsDyadicOracle φ x := by
  obtain ⟨φ, hdy, hlt⟩ := exists_isDyadicOracle_half x
  exact ⟨φ, hdy, fun n ↦ (hlt n).trans (zpow_lt_zpow_right₀ (by norm_num) (by omega))⟩
/-- Negative non-tautology witness for `IsDyadicOracle`. -/
theorem exists_not_isDyadicOracle : ∃ φ : ℕ → ℚ, ∃ x : ℝ, ¬ IsDyadicOracle φ x :=
  ⟨fun _ ↦ 0, 2, fun ⟨_, hlt⟩ ↦ by have h0 := hlt 0; norm_num at h0⟩

end Dyadic

/-! ### Oracle Turing machines on reals -/

section OracleMachines

/-- Encodes a rational stream $\phi : \mathbb{N} \to \mathbb{Q}$ via `Encodable.encode`. -/
def encodeRatOracle (φ : ℕ → ℚ) : ℕ → ℕ := fun n ↦ Encodable.encode (φ n)
/-- Definitional equality for `encodeRatOracle`. -/
theorem encodeRatOracle_def (φ : ℕ → ℚ) :
    encodeRatOracle φ = fun n ↦ Encodable.encode (φ n) := by rfl
@[simp, grind =] theorem encodeRatOracle_apply (φ : ℕ → ℚ) (n : ℕ) :
    encodeRatOracle φ n = Encodable.encode (φ n) := by rfl
/-- Program `c : TauCeti.Oracle.Single.Code` computes $y \in \mathbb{R}$ from every dyadic oracle
for $x \in \mathbb{R}$ with strict precision $2^{-n}$. -/
def ComputesRealAt (c : Code) (x y : ℝ) : Prop :=
  ∀ ⦃φ : ℕ → ℚ⦄, IsDyadicOracle φ x → ∀ n : ℕ,
    ∃ q : ℚ, IsDyadicRat q ∧ Encodable.encode q ∈ c.eval (encodeRatOracle φ) n ∧
      |(q : ℝ) - y| < (2 : ℝ) ^ (-(n : ℤ))
/-- Definitional equality for `ComputesRealAt`. -/
theorem computesRealAt_def (c : Code) (x y : ℝ) : ComputesRealAt c x y =
    (∀ ⦃φ : ℕ → ℚ⦄, IsDyadicOracle φ x → ∀ n : ℕ,
      ∃ q : ℚ, IsDyadicRat q ∧ Encodable.encode q ∈ c.eval (encodeRatOracle φ) n ∧
        |(q : ℝ) - y| < (2 : ℝ) ^ (-(n : ℤ))) := by rfl
@[simp, grind =] theorem computesRealAt_iff {c : Code} {x y : ℝ} : ComputesRealAt c x y ↔
    ∀ ⦃φ : ℕ → ℚ⦄, IsDyadicOracle φ x → ∀ n : ℕ,
      ∃ q : ℚ, IsDyadicRat q ∧ Encodable.encode q ∈ c.eval (encodeRatOracle φ) n ∧
        |(q : ℝ) - y| < (2 : ℝ) ^ (-(n : ℤ)) := Iff.rfl
/-- Program `c : TauCeti.Oracle.Single.Code` computes $y \in \mathbb{R}$ from every dyadic oracle
for $x \in \mathbb{R}$ with non-strict precision $2^{-n}$. -/
def ComputesRealAtLe (c : Code) (x y : ℝ) : Prop :=
  ∀ ⦃φ : ℕ → ℚ⦄, IsDyadicOracle φ x → ∀ n : ℕ,
    ∃ q : ℚ, IsDyadicRat q ∧ Encodable.encode q ∈ c.eval (encodeRatOracle φ) n ∧
      |(q : ℝ) - y| ≤ (2 : ℝ) ^ (-(n : ℤ))
/-- Definitional equality for `ComputesRealAtLe`. -/
theorem computesRealAtLe_def (c : Code) (x y : ℝ) : ComputesRealAtLe c x y =
    (∀ ⦃φ : ℕ → ℚ⦄, IsDyadicOracle φ x → ∀ n : ℕ,
      ∃ q : ℚ, IsDyadicRat q ∧ Encodable.encode q ∈ c.eval (encodeRatOracle φ) n ∧
        |(q : ℝ) - y| ≤ (2 : ℝ) ^ (-(n : ℤ))) := by rfl
@[simp, grind =] theorem computesRealAtLe_iff {c : Code} {x y : ℝ} : ComputesRealAtLe c x y ↔
    ∀ ⦃φ : ℕ → ℚ⦄, IsDyadicOracle φ x → ∀ n : ℕ,
      ∃ q : ℚ, IsDyadicRat q ∧ Encodable.encode q ∈ c.eval (encodeRatOracle φ) n ∧
        |(q : ℝ) - y| ≤ (2 : ℝ) ^ (-(n : ℤ)) := Iff.rfl
/-- Strict precision computation implies non-strict precision computation. -/
theorem ComputesRealAt.to_le {c : Code} {x y : ℝ} (hc : ComputesRealAt c x y) :
    ComputesRealAtLe c x y := fun _ hφ n ↦
  let ⟨q, hdy, hmem, hlt⟩ := hc hφ n; ⟨q, hdy, hmem, hlt.le⟩
/-- Stepping precision by one converts `ComputesRealAtLe c x y` into
`ComputesRealAt (Code.comp c Code.succ) x y`. -/
theorem ComputesRealAtLe.comp_succ {c : Code} {x y : ℝ} (hc : ComputesRealAtLe c x y) :
    ComputesRealAt (Code.comp c Code.succ) x y := fun φ hφ n ↦ by
  obtain ⟨q, hdy, hmem, hle⟩ := hc hφ (n + 1)
  refine ⟨q, hdy, ?_, hle.trans_lt (zpow_lt_zpow_right₀ (by norm_num) (by omega))⟩
  rw [Code.eval_comp]; exact Part.mem_bind_iff.mpr ⟨n + 1, by simp, hmem⟩
/-- A real function $f : \mathbb{R} \to \mathbb{R}$ is oracle-computable at $x \in \mathbb{R}$
if some single-oracle program computes $f(x)$ from every dyadic oracle for $x$. -/
def IsOracleComputableAt (f : ℝ → ℝ) (x : ℝ) : Prop := ∃ c : Code, ComputesRealAt c x (f x)
/-- Definitional equality for `IsOracleComputableAt`. -/
theorem isOracleComputableAt_def (f : ℝ → ℝ) (x : ℝ) :
    IsOracleComputableAt f x = ∃ c : Code, ComputesRealAt c x (f x) := by rfl
@[simp, grind =] theorem isOracleComputableAt_iff {f : ℝ → ℝ} {x : ℝ} :
    IsOracleComputableAt f x ↔ ∃ c : Code, ComputesRealAt c x (f x) := Iff.rfl
/-- Strict (`< 2^{-n}`) and non-strict (`≤ 2^{-n}`) oracle computability at a point coincide. -/
theorem IsOracleComputableAt_iff_le {f : ℝ → ℝ} {x : ℝ} :
    IsOracleComputableAt f x ↔ ∃ c : Code, ComputesRealAtLe c x (f x) :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.to_le⟩, fun ⟨c, hc⟩ ↦ ⟨Code.comp c Code.succ, hc.comp_succ⟩⟩
/-- A real function $f : \mathbb{R} \to \mathbb{R}$ is uniformly oracle-computable on
$S \subseteq \mathbb{R}$ if a single program computes $f(x)$ at every $x \in S$. -/
def IsOracleComputableOn (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∃ c : Code, ∀ x ∈ S, ComputesRealAt c x (f x)
/-- Definitional equality for `IsOracleComputableOn`. -/
theorem isOracleComputableOn_def (f : ℝ → ℝ) (S : Set ℝ) :
    IsOracleComputableOn f S = ∃ c : Code, ∀ x ∈ S, ComputesRealAt c x (f x) := by rfl
@[simp, grind =] theorem isOracleComputableOn_iff {f : ℝ → ℝ} {S : Set ℝ} :
    IsOracleComputableOn f S ↔ ∃ c : Code, ∀ x ∈ S, ComputesRealAt c x (f x) := Iff.rfl
/-- Strict and non-strict uniform oracle computability on $S$ coincide. -/
theorem isOracleComputableOn_iff_le {f : ℝ → ℝ} {S : Set ℝ} :
    IsOracleComputableOn f S ↔ ∃ c : Code, ∀ x ∈ S, ComputesRealAtLe c x (f x) :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun x hx ↦ (hc x hx).to_le⟩,
    fun ⟨c, hc⟩ ↦ ⟨Code.comp c Code.succ, fun x hx ↦ (hc x hx).comp_succ⟩⟩
/-- Uniform oracle computability on `{x}` coincides with pointwise oracle computability at `x`. -/
@[grind =] theorem isOracleComputableOn_singleton_iff {f : ℝ → ℝ} {x : ℝ} :
    IsOracleComputableOn f {x} ↔ IsOracleComputableAt f x := by simp
/-- Uniform oracle computability is antitone in the domain `S`. -/
theorem IsOracleComputableOn.mono {f : ℝ → ℝ} {S T : Set ℝ} (hf : IsOracleComputableOn f S)
    (hTS : T ⊆ S) : IsOracleComputableOn f T := let ⟨c, hc⟩ := hf; ⟨c, fun x hx ↦ hc x (hTS hx)⟩
/-- Uniform oracle computability on `S` implies pointwise oracle computability at `x ∈ S`. -/
theorem IsOracleComputableOn.isOracleComputableAt {f : ℝ → ℝ} {S : Set ℝ}
    (hf : IsOracleComputableOn f S) {x : ℝ} (hx : x ∈ S) : IsOracleComputableAt f x :=
  let ⟨c, hc⟩ := hf; ⟨c, hc x hx⟩
/-- A real $x \in \mathbb{R}$ is oracle-computable (dyadic-computable) if some computable sequence
of dyadic rationals $f : \mathbb{N} \to \mathbb{Q}$ satisfies $|f(n) - x| < 2^{-n}$ for all $n$. -/
def IsOracleComputableReal (x : ℝ) : Prop :=
  ∃ f : ℕ → ℚ, Computable f ∧ (∀ n : ℕ, IsDyadicRat (f n)) ∧
    ∀ n : ℕ, |(f n : ℝ) - x| < (2 : ℝ) ^ (-(n : ℤ))
/-- Definitional equality for `IsOracleComputableReal`. -/
theorem isOracleComputableReal_def (x : ℝ) : IsOracleComputableReal x =
    (∃ f : ℕ → ℚ, Computable f ∧ (∀ n : ℕ, IsDyadicRat (f n)) ∧
      ∀ n : ℕ, |(f n : ℝ) - x| < (2 : ℝ) ^ (-(n : ℤ))) := by rfl
@[simp, grind =] theorem isOracleComputableReal_iff {x : ℝ} : IsOracleComputableReal x ↔
    ∃ f : ℕ → ℚ, Computable f ∧ (∀ n : ℕ, IsDyadicRat (f n)) ∧
      ∀ n : ℕ, |(f n : ℝ) - x| < (2 : ℝ) ^ (-(n : ℤ)) := Iff.rfl
private lemma roundDyadic_cauchy_err {p : ℕ → ℕ} {x : ℝ} (hxp : x ∈ cauchyRepReal p)
    (n s : ℕ) (hs : n + 2 ≤ s) :
    |(roundDyadic (Denumerable.ofNat ℚ (p (n + 2))) s : ℝ) - x| < (2 : ℝ) ^ (-(n : ℤ)) := by
  have h1 := (abs_roundDyadic_sub_le (Denumerable.ofNat ℚ (p (n + 2))) s).trans
    (zpow_le_zpow_right₀ (by norm_num) (by omega : -((s : ℤ) + 1) ≤ -(n : ℤ) - 3))
  have h2 : |(Denumerable.ofNat ℚ (p (n + 2)) : ℝ) - x| ≤ (2 : ℝ) ^ (-(n : ℤ) - 2) := by
    rw [abs_sub_comm]
    exact (abs_sub_ofNat_le_of_mem_cauchyRepReal hxp (n + 2)).trans_eq (by congr 1; omega)
  refine ((abs_sub_le _ _ _).trans (add_le_add h1 h2)).trans_lt ?_
  rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
  linarith [show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num, show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
/-- Dyadic-computable reals coincide with `cauchyRepReal.IsComputablePoint`. -/
theorem isOracleComputableReal_iff_isComputablePoint_cauchyRepReal {x : ℝ} :
    IsOracleComputableReal x ↔ cauchyRepReal.IsComputablePoint x := by
  rw [isOracleComputableReal_iff, Representation.isComputablePoint_iff]
  refine ⟨fun ⟨f, hf, _, hlt⟩ ↦ ⟨fun n ↦ encodeRatDen (f (n + 1)),
      Computable.encode.comp (hf.comp Computable.succ), mem_cauchyRepReal_of_abs_sub_le fun n ↦ by
        rw [ofNat_encodeRatDen, abs_sub_comm]
        simpa only [Nat.cast_add, Nat.cast_one] using (hlt (n + 1)).le⟩, fun ⟨p, hp, hxp⟩ ↦ ?_⟩
  have hn2 := Primrec.nat_add.to_comp.comp Computable.id (Computable.const 2)
  exact ⟨fun n ↦ roundDyadic (Denumerable.ofNat ℚ (p (n + 2))) (n + 2),
    computable_roundDyadic.comp ((Computable.ofNat ℚ).comp (hp.comp hn2)) hn2,
    fun _ ↦ isDyadicRat_dyadicRat _ _, fun n ↦ roundDyadic_cauchy_err hxp n (n + 2) le_rfl⟩

end OracleMachines

/-! ### Continuity and Cauchy-representation bridge -/

section ContinuityAndBridge

/-- Every function `f : ℝ → ℝ` that is uniformly oracle-computable on `S` is continuous on `S`. -/
theorem IsOracleComputableOn.continuousOn {f : ℝ → ℝ} {S : Set ℝ}
    (hf : IsOracleComputableOn f S) : ContinuousOn f S := by
  rw [Metric.continuousOn_iff]; obtain ⟨c, hc⟩ := hf; intro x hx ε hε
  obtain ⟨n, hn⟩ := (tendsto_two_zpow_neg.eventually (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨φ₀, hφ₀dy, hφ₀lt⟩ := exists_isDyadicOracle_half x
  have hφ₀ : IsDyadicOracle φ₀ x :=
    ⟨hφ₀dy, fun k ↦ (hφ₀lt k).trans (zpow_lt_zpow_right₀ (by norm_num) (by omega))⟩
  obtain ⟨q, -, hqmem, hqlt⟩ := hc x hx hφ₀ n
  have hdom : (Code.evalHalt (encodeRatOracle φ₀) c n).Dom :=
    Code.dom_evalHalt_iff.mpr (Part.dom_iff_mem.mpr ⟨Encodable.encode q, hqmem⟩)
  let d : Code.Halt := (Code.evalHalt (encodeRatOracle φ₀) c n).get hdom
  have hd_mem : d ∈ Code.evalHalt (encodeRatOracle φ₀) c n := Part.get_mem hdom
  have hd_out : d.output = Encodable.encode q := Part.mem_unique (Code.output_mem_eval hd_mem) hqmem
  refine ⟨(2 : ℝ) ^ (-((d.use : ℤ) + 1)), by positivity, fun x' hx' hdist ↦ ?_⟩
  obtain ⟨ψ, hψ⟩ := exists_isDyadicOracle x'
  let φ₁ : ℕ → ℚ := fun k ↦ if k < d.use then φ₀ k else ψ k
  have hφ₁ : IsDyadicOracle φ₁ x' := by
    refine ⟨fun k ↦ by dsimp only [φ₁]; split_ifs; exacts [hφ₀dy k, hψ.1 k], fun k ↦ ?_⟩
    dsimp only [φ₁]; split_ifs with hk
    · rw [Real.dist_eq, abs_sub_comm] at hdist
      have hbound := (abs_sub_le (φ₀ k : ℝ) x x').trans_lt (add_lt_add (hφ₀lt k) hdist)
      have hle2 : (2 : ℝ) ^ (-((d.use : ℤ) + 1)) ≤ (2 : ℝ) ^ (-((k : ℤ) + 1)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith [two_zpow_neg_eq_double k]
    · exact hψ.2 k
  have heqOn : Set.EqOn (encodeRatOracle φ₀ : ℕ →. ℕ) (encodeRatOracle φ₁ : ℕ →. ℕ)
      (Set.Iio d.use) := fun k hk ↦ by simp [φ₁, Set.mem_Iio.mp hk]
  have heval₁ := (Code.eval_eq_and_evalUse_eq_of_eqOn hd_mem heqOn).1
  obtain ⟨q', -, hq'mem, hq'lt⟩ := hc x' hx' hφ₁ n
  rw [heval₁, Part.mem_some_iff, hd_out] at hq'mem
  rw [Encodable.encode_injective hq'mem] at hq'lt; rw [Real.dist_eq]
  have htri := abs_sub_le (f x') (q : ℝ) (f x); rw [abs_sub_comm (f x') (q : ℝ)] at htri; linarith

private lemma isComputableMap_of_prefixConsistent_step {step : List ℕ → ℕ → Option ℕ}
    (hcomp : Computable₂ step) (hcons : IsPrefixConsistent step) {P : ℝ → Prop}
    (f : ℝ → ℝ) (hex : ∀ ⦃p : ℕ → ℕ⦄ ⦃x : ℝ⦄, x ∈ cauchyRepReal p → P x → ∀ m : ℕ,
      ∃ n q, step (prefixWord p n) m = some (encodeRatDen q) ∧
        |f x - (q : ℝ)| ≤ (2 : ℝ) ^ (-((m : ℤ) + 1))) :
    IsComputableMap (cauchyRepReal.subtype P) cauchyRepReal
      ((fun x : {x : ℝ // P x} ↦ f x.val) : {x : ℝ // P x} →. ℝ) := by
  refine isComputableMap_iff.mpr ⟨evalWordMachine (wordMachineOfStep step),
    isType2Computable_iff.mpr ⟨wordMachineOfStep step, computable_wordMachineOfStep hcomp,
      hcons.isPrefixMonotone_wordMachineOfStep, rfl⟩,
    isRealizer_lift_iff.mpr fun p x hxp ↦ ?_⟩
  rw [Representation.mem_subtype_iff] at hxp
  have hdom : ∀ m, ∃ n, (step (prefixWord p n) m).isSome := fun m ↦
    let ⟨n, _, hn, _⟩ := hex hxp x.property m; ⟨n, by simp [hn]⟩
  let qStream : ℕ → ℕ := fun m ↦
    (step (prefixWord p (Nat.find (hdom m))) m).get (Nat.find_spec (hdom m))
  have hspec_eq : ∀ m n q, step (prefixWord p n) m = some (encodeRatDen q) →
      qStream m = encodeRatDen q := fun m n q hn ↦ by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (Nat.find_spec (hdom m))
    have hc := isPrefixConsistent_iff.mp hcons
    have heq := hc (prefixWord_isPrefix_iff.mpr (le_max_left n (Nat.find (hdom m)))) hn
    have heq' := hc (prefixWord_isPrefix_iff.mpr (le_max_right n (Nat.find (hdom m)))) hb
    simp [qStream, hb, (Option.some.inj (heq.symm.trans heq')).symm]
  refine ⟨qStream, hcons.mem_evalWordMachine_wordMachineOfStep_iff.mpr fun m ↦ ?_,
    mem_cauchyRepReal_of_abs_sub_le fun m ↦ ?_⟩
  · obtain ⟨n, q, hn, -⟩ := hex hxp x.property m; exact ⟨n, by rwa [hspec_eq m n q hn]⟩
  · obtain ⟨n, q, hn, hle⟩ := hex hxp x.property m; rwa [hspec_eq m n q hn, ofNat_encodeRatDen]
private def dyadicPrefixList (w : List ℕ) : List ℕ :=
  (List.range (w.length - 2)).map fun z ↦
    Encodable.encode (roundDyadic (Denumerable.ofNat ℚ (w.getD (z + 2) 0)) (z + 3))
private lemma computable_dyadicPrefixList : Computable dyadicPrefixList :=
  (Computable.list_map (Primrec.list_range.to_comp.comp
      (Primrec.nat_sub.to_comp.comp Computable.list_length (Computable.const 2)))
    (computable_encodeRat_std.comp (computable_roundDyadic.comp
      ((Computable.ofNat ℚ).comp ((Primrec.list_getD (0 : ℕ)).to_comp.comp
        Computable.fst (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 2))))
      (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 3)))).to₂).of_eq fun _ ↦ rfl

/-- Every uniformly oracle-computable function on `S` is
`(cauchyRepReal.subtype (· ∈ S), cauchyRepReal)`-computable. -/
theorem isOracleComputableOn_to_isComputableMap_cauchyRepReal {f : ℝ → ℝ} {S : Set ℝ}
    (hf : IsOracleComputableOn f S) :
    IsComputableMap (cauchyRepReal.subtype (· ∈ S)) cauchyRepReal
      ((fun x : S ↦ f x.val) : S →. ℝ) := by
  obtain ⟨c, hc⟩ := hf
  let step : List ℕ → ℕ → Option ℕ := fun w m ↦
    (Code.evaln (fun z ↦ (dyadicPrefixList w)[z]?) (w.length - 2) c (m + 2)).map
      fun d ↦ encodeRatDen (decodeRatStd d.output)
  have hevn : Computable fun wm : List ℕ × ℕ ↦
      Code.evaln (fun z ↦ (dyadicPrefixList wm.1)[z]?) (wm.1.length - 2) c (wm.2 + 2) :=
    Code.primrec_evaln_list.to_comp.comp ((computable_dyadicPrefixList.comp Computable.fst).pair
      ((Primrec.nat_sub.to_comp.comp (Computable.list_length.comp Computable.fst)
        (Computable.const 2)).pair ((Computable.const c).pair
          (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 2)))))
  have hout : Computable₂ fun (_ : List ℕ × ℕ) (d : Code.Halt) ↦
      encodeRatDen (decodeRatStd d.output) := (Computable.encode.comp
    (computable_decodeRatStd.comp (Code.Halt.primrec_output.to_comp.comp Computable.snd))).to₂
  have hcons : IsPrefixConsistent step := isPrefixConsistent_iff.mpr fun u v huv m b hb ↦ by
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hb
    have huse := Code.evaln_use_le hd
    have hagree : ∀ z < d.use, ∀ y,
        (dyadicPrefixList u)[z]? = some y → (dyadicPrefixList v)[z]? = some y := fun z hz y hy ↦ by
      have hzu : z < (dyadicPrefixList u).length := by
        simpa [dyadicPrefixList] using hz.trans_le huse
      have hzv : z < (dyadicPrefixList v).length := by
        simpa [dyadicPrefixList] using
          (hz.trans_le huse).trans_le (Nat.sub_le_sub_right huv.length_le 2)
      rw [List.getElem?_eq_getElem hzu, Option.some.injEq] at hy
      rw [List.getElem?_eq_getElem hzv, Option.some.injEq, ← hy]
      simp only [dyadicPrefixList, List.getElem_map, List.getElem_range]
      rw [getD_eq_of_isPrefix huv (by have := hz.trans_le huse; omega)]
    simp [step, Code.evaln_mono (Nat.sub_le_sub_right huv.length_le 2)
      (Code.evaln_eq_some_of_forall_lt_use hd hagree)]
  refine isComputableMap_of_prefixConsistent_step (Computable.option_map hevn hout).to₂
    hcons f fun p x hxp hxS m ↦ ?_
  let φ : ℕ → ℚ := fun z ↦ roundDyadic (Denumerable.ofNat ℚ (p (z + 2))) (z + 3)
  have hφ : IsDyadicOracle φ x := ⟨fun _ ↦ isDyadicRat_dyadicRat _ _,
    fun z ↦ roundDyadic_cauchy_err hxp z (z + 3) (by omega)⟩
  obtain ⟨q, -, hqmem, hqlt⟩ := hc x hxS hφ (m + 2)
  obtain ⟨k, d, hd, hdout⟩ := Code.mem_eval_iff_exists_evaln_range_map.mp hqmem
  have hpref_eq : dyadicPrefixList (prefixWord p (k + 2)) =
      (List.range k).map (encodeRatOracle φ) :=
    List.ext_getElem (by simp [dyadicPrefixList]) fun i hi _ ↦ by
      have hik : i < k := by simpa [dyadicPrefixList] using hi
      simp only [dyadicPrefixList, List.getElem_map, List.getElem_range, encodeRatOracle_apply, φ]
      rw [getD_prefixWord p (by omega : i + 2 < k + 2) 0]
  refine ⟨k + 2, q, ?_, ?_⟩
  · dsimp only [step]; simp only [length_prefixWord, Nat.add_sub_cancel, hpref_eq]
    rw [hd, Option.map_some, hdout, decodeRatStd_encode]
  · rw [abs_sub_comm]; exact (hqlt.trans (zpow_lt_zpow_right₀ (by norm_num) (by omega))).le

private lemma eval_comp_eq_some {O : ℕ →. ℕ} {cf cg : Code} {x y z : ℕ}
    (hg : Code.eval O cg x = Part.some y) (hf : Code.eval O cf y = Part.some z) :
    Code.eval O (Code.comp cf cg) x = Part.some z := by
  rw [Code.eval_comp]; exact Part.bind_eq_some_iff.mpr ⟨y, hg, hf⟩
private lemma eval_pair_eq_some {O : ℕ →. ℕ} {cf cg : Code} {x y z : ℕ}
    (hf : Code.eval O cf x = Part.some y) (hg : Code.eval O cg x = Part.some z) :
    Code.eval O (Code.pair cf cg) x = Part.some (Nat.pair y z) :=
  Part.eq_some_iff.mpr (Code.mem_eval_pair.mpr ⟨y, Part.eq_some_iff.mp hf, z,
    Part.eq_some_iff.mp hg, rfl⟩)
private lemma eval_left_pair (O : ℕ →. ℕ) (a b : ℕ) :
    Code.eval O Code.left (Nat.pair a b) = Part.some a := by simp
private lemma eval_right_pair (O : ℕ →. ℕ) (a b : ℕ) :
    Code.eval O Code.right (Nat.pair a b) = Part.some b := by simp
private lemma exists_code_of_computable {f : ℕ → ℕ} (hf : Computable f) :
    ∃ c : Code, ∀ O x, Code.eval O c x = Part.some (f x) := by
  obtain ⟨c, hc⟩ := Code.exists_forall_eval_eq_of_partrec (Partrec.nat_iff.mp hf.partrec)
  exact ⟨c, fun O x ↦ by rw [hc O]; rfl⟩
private lemma exists_code_answers_shift :
    ∃ c : Code, ∀ (O : ℕ → ℕ) a k, Code.eval (O : ℕ →. ℕ) c (Nat.pair a k) =
      Part.some (Encodable.encode
        ((List.range k).map fun m ↦ encodeRatDen (decodeRatStd (O (m + 1))))) := by
  obtain ⟨c0, hc0⟩ := exists_code_of_computable (Computable.const (Encodable.encode ([] : List ℕ)))
  obtain ⟨cs, hcs⟩ := exists_code_of_computable (Computable.encode.comp (Computable.list_append.comp
    ((Computable.ofNat (List ℕ)).comp (Computable.fst.comp Computable.unpair))
    (Computable.list_cons.comp (Computable.encode.comp (computable_decodeRatStd.comp
      (Computable.snd.comp Computable.unpair))) (Computable.const []))))
  refine ⟨Code.prec c0 (Code.comp cs (Code.pair (Code.comp Code.right Code.right)
      (Code.comp Code.oracle (Code.comp Code.succ (Code.comp Code.left Code.right))))),
    fun O a k ↦ ?_⟩
  induction k with
  | zero => rw [Code.eval_prec_zero, hc0]; rfl
  | succ k ih =>
    let lk := Encodable.encode ((List.range k).map fun m ↦ encodeRatDen (decodeRatStd (O (m + 1))))
    rw [Code.eval_prec_succ]; refine Part.bind_eq_some_iff.mpr ⟨lk, ih, ?_⟩
    have h1 := eval_comp_eq_some (eval_right_pair (O : ℕ →. ℕ) a (Nat.pair k lk))
      (eval_right_pair _ k lk)
    have horc : Code.eval (O : ℕ →. ℕ) Code.oracle (k + 1) = Part.some (O (k + 1)) := by simp
    have h2 := eval_comp_eq_some (eval_comp_eq_some
      (eval_comp_eq_some (eval_right_pair (O : ℕ →. ℕ) a (Nat.pair k lk)) (eval_left_pair _ k lk))
      (Code.eval_succ k)) horc
    refine eval_comp_eq_some (eval_pair_eq_some h1 h2) ?_
    rw [hcs, List.range_succ, List.map_append, List.map_singleton]
    simp only [lk, Nat.unpair_pair, Denumerable.ofNat_encode]

/-- Every `(cauchyRepReal.subtype (· ∈ S), cauchyRepReal)`-computable map on `S` is uniformly
oracle-computable on `S`. -/
theorem isComputableMap_cauchyRepReal_to_isOracleComputableOn {f : ℝ → ℝ} {S : Set ℝ}
    (hf : IsComputableMap (cauchyRepReal.subtype (· ∈ S)) cauchyRepReal
      ((fun x : S ↦ f x.val) : S →. ℝ)) : IsOracleComputableOn f S := by
  obtain ⟨F, hF, hreal⟩ := isComputableMap_iff.mp hf
  obtain ⟨ψ, hψcomp, hψmono, rfl⟩ := isType2Computable_iff.mp hF
  obtain ⟨ca, hca⟩ := exists_code_answers_shift
  have hψu := hψcomp.comp ((Computable.ofNat (List ℕ)).comp (Computable.snd.comp Computable.unpair))
  have hn2 := Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.unpair)
    (Computable.const 2)
  obtain ⟨ct, hct⟩ := exists_code_of_computable (Computable.cond
    (Primrec.nat_lt.decide.to_comp.comp hn2 (Computable.list_length.comp hψu))
    (Computable.const (0 : ℕ)) (Computable.const 1))
  obtain ⟨cr, hcr⟩ := exists_code_of_computable (computable_encodeRat_std.comp
    (computable_roundDyadic.comp
      ((Computable.ofNat ℚ).comp ((Primrec.list_getD (0 : ℕ)).to_comp.comp hψu hn2)) hn2))
  let idCode : Code := Code.pair Code.left Code.right
  let t : Code := Code.comp ct (Code.pair Code.left ca)
  let kSearch : Code := Code.comp (Code.rfind' t) (Code.pair idCode Code.zero)
  let r : Code := Code.comp cr (Code.pair Code.left ca)
  refine ⟨Code.comp r (Code.pair idCode kSearch), fun x hxS φ hφ n ↦ ?_⟩
  let p : ℕ → ℕ := fun m ↦ encodeRatDen (φ (m + 1))
  have hxp : x ∈ cauchyRepReal p := mem_cauchyRepReal_of_abs_sub_le fun m ↦ by
    rw [ofNat_encodeRatDen, abs_sub_comm]
    simpa only [Nat.cast_add, Nat.cast_one] using (hφ.2 (m + 1)).le
  obtain ⟨qStream, hqS, hfq⟩ := isRealizer_lift_iff.mp hreal
    (Representation.mem_subtype_iff.mpr hxp : (⟨x, hxS⟩ : S) ∈ cauchyRepReal.subtype (· ∈ S) p)
  obtain ⟨hdom, hcyl⟩ := hψmono.mem_evalWordMachine_iff.mp hqS
  have heq_prefix : ∀ k : ℕ,
      (List.range k).map (fun m ↦ encodeRatDen (decodeRatStd (encodeRatOracle φ (m + 1)))) =
      prefixWord p k := fun k ↦ List.ext_getElem (by simp) fun i _ _ ↦ by
    simp [p, decodeRatStd_encode]
  have hca_p : ∀ k : ℕ, Code.eval (encodeRatOracle φ : ℕ →. ℕ) ca (Nat.pair n k) =
      Part.some (Encodable.encode (prefixWord p k)) := fun k ↦ by rw [hca, heq_prefix]
  have ht_eval : ∀ k : ℕ, Code.eval (encodeRatOracle φ : ℕ →. ℕ) t (Nat.pair n k) =
      Part.some (bif decide (n + 2 < (ψ (prefixWord p k)).length) then 0 else 1) := fun k ↦ by
    refine eval_comp_eq_some (eval_pair_eq_some (eval_left_pair _ n k) (hca_p k)) ?_
    rw [hct]; simp only [Nat.unpair_pair, Denumerable.ofNat_encode]
  have hexk : ∃ k : ℕ, n + 2 < (ψ (prefixWord p k)).length := hdom (n + 2)
  let k₀ := Nat.find hexk; have hk₀_len : n + 2 < (ψ (prefixWord p k₀)).length := Nat.find_spec hexk
  have hid : Code.eval (encodeRatOracle φ : ℕ →. ℕ) idCode n = Part.some n := by
    simpa only [Nat.pair_unpair] using
      eval_pair_eq_some (Code.eval_left (O := encodeRatOracle φ) n) (Code.eval_right n)
  have hkSearch : Code.eval (encodeRatOracle φ : ℕ →. ℕ) kSearch n = Part.some k₀ := by
    refine eval_comp_eq_some (eval_pair_eq_some hid (Code.eval_zero n)) (Part.eq_some_iff.mpr ?_)
    rw [Code.eval_rfind', Part.mem_map_iff]
    exact ⟨k₀, Nat.mem_rfind.mpr ⟨by simp [ht_eval k₀, hk₀_len],
      fun {i} hi ↦ by simp [ht_eval i, Nat.find_min hexk hi]⟩, Nat.add_zero k₀⟩
  have hgetD_eq : (ψ (prefixWord p k₀)).getD (n + 2) 0 = qStream (n + 2) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk₀_len, Option.getD_some]
    exact (PiNat.mem_wordCylinder_iff.mp (hcyl k₀) (n + 2) hk₀_len).symm
  let d : ℚ := roundDyadic (Denumerable.ofNat ℚ (qStream (n + 2))) (n + 2)
  refine ⟨d, isDyadicRat_dyadicRat _ _, Part.eq_some_iff.mp ?_,
    roundDyadic_cauchy_err hfq n (n + 2) le_rfl⟩
  refine eval_comp_eq_some (eval_pair_eq_some hid hkSearch)
    (eval_comp_eq_some (eval_pair_eq_some (eval_left_pair _ n k₀) (hca_p k₀)) ?_)
  rw [hcr]; simp only [Nat.unpair_pair, Denumerable.ofNat_encode, hgetD_eq, d]

/-- A function `f : ℝ → ℝ` is uniformly oracle-computable on `S` iff its restriction to `S`
is `(cauchyRepReal.subtype (· ∈ S), cauchyRepReal)`-computable. -/
theorem isOracleComputableOn_iff_isComputableMap_cauchyRepReal {f : ℝ → ℝ} {S : Set ℝ} :
    IsOracleComputableOn f S ↔ IsComputableMap (cauchyRepReal.subtype (· ∈ S)) cauchyRepReal
      ((fun x : S ↦ f x.val) : S →. ℝ) :=
  ⟨isOracleComputableOn_to_isComputableMap_cauchyRepReal,
    isComputableMap_cauchyRepReal_to_isOracleComputableOn⟩

/-- Pointwise oracle computability preserves dyadic-computable reals. -/
theorem IsOracleComputableAt.isOracleComputableReal_apply {f : ℝ → ℝ} {x : ℝ}
    (hf : IsOracleComputableAt f x) (hx : IsOracleComputableReal x) :
    IsOracleComputableReal (f x) := by
  have hmap := isOracleComputableOn_to_isComputableMap_cauchyRepReal
    (isOracleComputableOn_singleton_iff.mpr hf)
  obtain ⟨p, hp, hxp⟩ := Representation.isComputablePoint_iff.mp
    (isOracleComputableReal_iff_isComputablePoint_cauchyRepReal.mp hx)
  have hx' : (cauchyRepReal.subtype (· ∈ ({x} : Set ℝ))).IsComputablePoint ⟨x, rfl⟩ :=
    Representation.isComputablePoint_iff.mpr ⟨p, hp, Representation.mem_subtype_iff.mpr hxp⟩
  exact isOracleComputableReal_iff_isComputablePoint_cauchyRepReal.mpr
    (hmap.isComputablePoint_apply hx')

/-- Uniform oracle computability preserves `cauchyRepReal.IsComputablePoint`. -/
theorem IsOracleComputableOn.isComputablePoint_apply {f : ℝ → ℝ} {S : Set ℝ}
    (hf : IsOracleComputableOn f S) {x : ℝ} (hxS : x ∈ S)
    (hx : cauchyRepReal.IsComputablePoint x) : cauchyRepReal.IsComputablePoint (f x) :=
  isOracleComputableReal_iff_isComputablePoint_cauchyRepReal.mp
    ((hf.isOracleComputableAt hxS).isOracleComputableReal_apply
      (isOracleComputableReal_iff_isComputablePoint_cauchyRepReal.mpr hx))

end ContinuityAndBridge

/-! ### Computable real analytic functions, closure laws, and witnesses -/

section ClosureAndWitnesses

/-- Real absolute value $x \mapsto |x|$ is `(cauchyRepReal, cauchyRepReal)`-computable. -/
theorem isComputableMap_realAbs :
    IsComputableMap cauchyRepReal cauchyRepReal ((abs : ℝ → ℝ) : ℝ →. ℝ) := by
  let val : List ℕ → ℕ → ℚ := fun w m ↦ |Denumerable.ofNat ℚ (w.getD (m + 1) 0)|
  let Φ : (ℕ → ℕ) → ℕ → ℕ := fun p m ↦ encodeRatDen |Denumerable.ofNat ℚ (p (m + 1))|
  have hval : Computable₂ val := (computable_rat_abs.comp ((Computable.ofNat ℚ).comp
    ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst
      (Computable.succ.comp Computable.snd)))).to₂
  have hF : IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (Φ p)) :=
    IsType2Computable.of_req_out (req := fun _ m ↦ m + 2) (out := fun w m ↦ encodeRatDen (val w m))
      (Computable.succ.comp (Computable.succ.comp Computable.snd)).to₂
      (Computable.encode.comp hval).to₂ (fun _ _ _ _ _ ↦ rfl)
      (fun _ _ _ huv hle ↦ by dsimp only [val]; rw [getD_eq_of_isPrefix huv (by omega)])
      (fun p m ↦ ⟨m + 2, le_rfl, by dsimp only [val, Φ]; rw [getD_prefixWord p (by omega) 0]⟩)
  refine isComputableMap_iff.mpr ⟨fun p ↦ Part.some (Φ p), hF,
    isRealizer_lift_iff.mpr fun p x hxp ↦
      ⟨Φ p, Part.mem_some _, mem_cauchyRepReal_of_abs_sub_le fun m ↦ ?_⟩⟩
  rw [ofNat_encodeRatDen, Rat.cast_abs]
  simpa only [Nat.cast_add, Nat.cast_one] using
    (abs_abs_sub_abs_le_abs_sub x _).trans (abs_sub_ofNat_le_of_mem_cauchyRepReal hxp (m + 1))

private lemma isComputableMap_of_guard_req_approx {P : ℝ → Prop} {f : ℝ → ℝ}
    {guard : ℚ → ℕ → Bool} {req : ℚ → ℕ → ℕ → ℕ} {approx : ℚ → ℚ → ℚ → ℕ → ℕ → ℚ}
    (hguard : Computable₂ guard) (hreq : Computable fun p : ℚ × ℕ × ℕ ↦ req p.1 p.2.1 p.2.2)
    (happrox : Computable fun p : ℚ × ℚ × ℚ × ℕ × ℕ ↦
      approx p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (hex_guard : ∀ ⦃p : ℕ → ℕ⦄ ⦃x : ℝ⦄, x ∈ cauchyRepReal p → P x →
      ∃ k, guard (Denumerable.ofNat ℚ (p k)) k = true)
    (herr : ∀ ⦃p : ℕ → ℕ⦄ ⦃x : ℝ⦄, x ∈ cauchyRepReal p → P x →
      ∀ ⦃k₀ : ℕ⦄, guard (Denumerable.ofNat ℚ (p k₀)) k₀ = true →
      ∀ m, |f x - (approx (Denumerable.ofNat ℚ (p 0)) (Denumerable.ofNat ℚ (p k₀))
        (Denumerable.ofNat ℚ (p (req (Denumerable.ofNat ℚ (p 0)) k₀ m))) k₀ m : ℝ)| ≤
        (2 : ℝ) ^ (-((m : ℤ) + 1))) :
    IsComputableMap (cauchyRepReal.subtype P) cauchyRepReal
      ((fun x : {x : ℝ // P x} ↦ f x.val) : {x : ℝ // P x} →. ℝ) := by
  let pBool : List ℕ → ℕ → Bool := fun w k ↦ guard (Denumerable.ofNat ℚ (w.getD k 0)) k
  let gPred : List ℕ → ℕ → Prop := fun w k ↦ pBool w k = true
  let findK : List ℕ → Option ℕ := Nat.boundedMinOpt List.length gPred
  let step : List ℕ → ℕ → Option ℕ := fun w m ↦
    (findK w).bind fun k₀ ↦
      let q0 := Denumerable.ofNat ℚ (w.getD 0 0); let j := req q0 k₀ m
      if max k₀ j < w.length then
        some (encodeRatDen (approx q0 (Denumerable.ofNat ℚ (w.getD k₀ 0))
          (Denumerable.ofNat ℚ (w.getD j 0)) k₀ m))
      else none
  have hfindK : Computable findK := by
    have hpBool : Computable₂ pBool := (hguard.comp ((Computable.ofNat ℚ).comp
      ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst Computable.snd)) Computable.snd).to₂
    have hbs := Computable.list_map (Primrec.list_range.to_comp.comp Computable.list_length) hpBool
    have hidx : Computable fun w : List ℕ ↦ (List.range w.length).findIdx (pBool w) :=
      ((Primrec.list_findIdx (α := List Bool) (β := Bool) Primrec.id Primrec.snd.to₂).to_comp.comp
        hbs).of_eq fun w ↦ by dsimp only [Function.comp_apply, id]; rw [List.findIdx_map]; rfl
    refine (Computable.list_getElem?.comp (Primrec.list_range.to_comp.comp Computable.list_length)
      hidx).of_eq fun w ↦ ?_
    dsimp only [findK]; rw [Nat.boundedMinOpt_def, ← List.find?_eq_getElem?_findIdx]; congr 1
  have hstep_comp : Computable₂ step := by
    let P := (List ℕ × ℕ) × ℕ
    have hw : Computable fun p : P ↦ p.1.1 := Computable.fst.comp Computable.fst
    have hm : Computable fun p : P ↦ p.1.2 := Computable.snd.comp Computable.fst
    have hk0 : Computable fun p : P ↦ p.2 := Computable.snd
    have hq0 := (Computable.ofNat ℚ).comp
      ((Primrec.list_getD (0 : ℕ)).to_comp.comp hw (Computable.const 0))
    have hj := hreq.comp (hq0.pair (hk0.pair hm))
    have hcond := Primrec.nat_lt.decide.to_comp.comp
      (Primrec.nat_max.to_comp.comp hk0 hj) (Computable.list_length.comp hw)
    have hqk0 := (Computable.ofNat ℚ).comp ((Primrec.list_getD (0 : ℕ)).to_comp.comp hw hk0)
    have hqj := (Computable.ofNat ℚ).comp ((Primrec.list_getD (0 : ℕ)).to_comp.comp hw hj)
    have hval := Primrec.option_some.to_comp.comp (Computable.encode.comp
      (happrox.comp (hq0.pair (hqk0.pair (hqj.pair (hk0.pair hm))))))
    refine Computable₂.mk ((Computable.option_bind (hfindK.comp Computable.fst)
      (Computable.cond hcond hval (Computable.const none)).to₂).of_eq fun wm : List ℕ × ℕ ↦ ?_)
    dsimp only [step, Function.comp_apply]; congr 1; funext k₀
    split_ifs with h <;> simp only [h, decide_true, decide_false, Bool.cond_true, Bool.cond_false]
  have hfindK_pref : ∀ {u v : List ℕ} {k₀ : ℕ}, u <+: v → findK u = some k₀ →
      findK v = some k₀ := fun huv hfu ↦ by
    obtain ⟨hlt, hgk, hmin⟩ := (Nat.boundedMinOpt_eq_some_iff List.length gPred _ _).mp hfu
    exact (Nat.boundedMinOpt_eq_some_iff List.length gPred _ _).mpr ⟨hlt.trans_le huv.length_le,
      by dsimp only [gPred, pBool] at hgk ⊢; rwa [getD_eq_of_isPrefix huv hlt],
      fun z hz ↦ by
        dsimp only [gPred, pBool]; rw [getD_eq_of_isPrefix huv (hz.trans hlt)]; exact hmin z hz⟩
  have hcons : IsPrefixConsistent step := isPrefixConsistent_iff.mpr fun u v huv m b hb ↦ by
    obtain ⟨k₀, hfk, hbody⟩ := Option.bind_eq_some_iff.mp hb
    have hk₀_lt : k₀ < u.length := ((Nat.boundedMinOpt_eq_some_iff List.length gPred u k₀).mp hfk).1
    dsimp only at hbody; split_ifs at hbody with hmax
    have h0 : 0 < u.length := (Nat.zero_le k₀).trans_lt hk₀_lt
    have hj_lt : req (Denumerable.ofNat ℚ (u.getD 0 0)) k₀ m < u.length :=
      (le_max_right _ _).trans_lt hmax
    dsimp only [step]; rw [hfindK_pref huv hfk]; dsimp only [Option.bind]
    rw [getD_eq_of_isPrefix huv h0,
      ite_eq_left_iff.mpr fun h ↦ absurd (hmax.trans_le huv.length_le) h,
      getD_eq_of_isPrefix huv hk₀_lt, getD_eq_of_isPrefix huv hj_lt, hbody]
  refine isComputableMap_of_prefixConsistent_step hstep_comp hcons f fun p x hxp hPx m ↦ ?_
  let hg := hex_guard hxp hPx; let k₀ := Nat.find hg
  let j := req (Denumerable.ofNat ℚ (p 0)) k₀ m; let N := max k₀ j + 1
  have hfk : findK (prefixWord p N) = some k₀ :=
    (Nat.boundedMinOpt_eq_some_iff List.length gPred (prefixWord p N) k₀).mpr
      ⟨by simp only [length_prefixWord]; omega,
        by dsimp only [gPred, pBool]; rw [getD_prefixWord p (by omega) 0]; exact Nat.find_spec hg,
        fun z hz ↦ by
          dsimp only [gPred, pBool]; rw [getD_prefixWord p (by omega) 0]; exact Nat.find_min hg hz⟩
  refine ⟨N, approx (Denumerable.ofNat ℚ (p 0)) (Denumerable.ofNat ℚ (p k₀))
      (Denumerable.ofNat ℚ (p j)) k₀ m, ?_, herr hxp hPx (Nat.find_spec hg) m⟩
  dsimp only [step]; rw [hfk]; dsimp only [Option.bind]
  rw [getD_prefixWord p (show 0 < N by omega) 0,
    ite_eq_left_iff.mpr fun h ↦ absurd (by simp only [length_prefixWord]; omega) h,
    getD_prefixWord p (show k₀ < N by omega) 0, getD_prefixWord p (show j < N by omega) 0]

/-- Real inversion $x \mapsto x^{-1}$ on $\{x \in \mathbb{R} \mid x \ne 0\}$ is
`(cauchyRepReal.subtype (· ≠ 0), cauchyRepReal)`-computable. -/
theorem isComputableMap_realInv :
    IsComputableMap (cauchyRepReal.subtype (· ≠ (0 : ℝ))) cauchyRepReal
      ((fun x : {x : ℝ // x ≠ 0} ↦ (x.val⁻¹ : ℝ)) : {x : ℝ // x ≠ 0} →. ℝ) := by
  refine isComputableMap_of_guard_req_approx
    (guard := fun q k ↦ decide (2 * (2 : ℚ) ^ (-(k : ℤ)) < |q|))
    (req := fun _ k₀ m ↦ m + 2 * k₀ + 2) (approx := fun _ _ qj _ _ ↦ qj⁻¹)
    (computable_decide_rat_lt (computable_rat_mul.comp (Computable.const 2)
      (computable_rat_zpow.comp (Computable.const 2)
        (primrec_int_neg.to_comp.comp (primrec_int_ofNat.to_comp.comp Computable.snd))))
      (computable_rat_abs.comp Computable.fst)).to₂
    (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) (Computable.fst.comp Computable.snd)))
      (Computable.const 2))
    (computable_rat_inv.comp (Computable.fst.comp (Computable.snd.comp Computable.snd)))
    (fun p x hxp hx0 ↦ ?_) (fun p x hxp hx0 k₀ hk₀ m ↦ ?_)
  · obtain ⟨k, hk⟩ := (tendsto_two_zpow_neg.eventually
      (gt_mem_nhds (by positivity : 0 < |x| / 3))).exists
    refine ⟨k, decide_eq_true_eq.mpr ?_⟩; rw [← Rat.cast_lt (K := ℝ)]; push_cast
    linarith [abs_sub_ofNat_le_of_mem_cauchyRepReal hxp k,
      abs_le_abs_sub_add x (Denumerable.ofNat ℚ (p k))]
  · let j := m + 2 * k₀ + 2
    have hk₀' : 2 * (2 : ℝ) ^ (-(k₀ : ℤ)) < |(Denumerable.ofNat ℚ (p k₀) : ℝ)| := by
      have h := decide_eq_true_eq.mp hk₀; rw [← Rat.cast_lt (K := ℝ)] at h; push_cast at h; exact h
    have hx_lb : (2 : ℝ) ^ (-(k₀ : ℤ)) < |x| := by
      have htri := abs_le_abs_sub_add (Denumerable.ofNat ℚ (p k₀) : ℝ) x
      rw [abs_sub_comm] at htri; linarith [abs_sub_ofNat_le_of_mem_cauchyRepReal hxp k₀]
    have hjm_le : (2 : ℝ) ^ (-(j : ℤ)) ≤ (2 : ℝ) ^ (-((k₀ : ℤ) + 1)) :=
      zpow_le_zpow_right₀ (by norm_num) (by dsimp only [j]; push_cast; omega)
    have hqj_err := abs_sub_ofNat_le_of_mem_cauchyRepReal hxp j
    have hqj_lb : (2 : ℝ) ^ (-((k₀ : ℤ) + 1)) < |(Denumerable.ofNat ℚ (p j) : ℝ)| := by
      linarith [abs_le_abs_sub_add x (Denumerable.ofNat ℚ (p j)), two_zpow_neg_eq_double k₀]
    have hqj_ne : (Denumerable.ofNat ℚ (p j) : ℝ) ≠ 0 :=
      abs_pos.mp ((by positivity : (0 : ℝ) < (2 : ℝ) ^ (-((k₀ : ℤ) + 1))).trans hqj_lb)
    push_cast; rw [inv_sub_inv hx0 hqj_ne, abs_div, abs_mul, abs_sub_comm]
    have hden_lb := mul_le_mul hx_lb.le hqj_lb.le (by positivity) (by positivity)
    refine (div_le_div₀ (by positivity) hqj_err (by positivity) hden_lb).trans_eq ?_
    rw [← zpow_add₀ (by norm_num), ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; dsimp only [j]; push_cast; omega

private def expPoly (q : ℚ) (N : ℕ) : ℚ := ∑ i ∈ Finset.range N, q ^ i / (i.factorial : ℚ)
private lemma computable_expPoly : Computable₂ expPoly :=
  (computable_rat_sum_range Computable.snd (computable_rat_div.comp
    (computable_rat_pow.comp (Computable.fst.comp Computable.fst) Computable.snd)
    (computable_rat_ofNat.comp (Primrec.nat_factorial.to_comp.comp Computable.snd))).to₂).to₂
private lemma two_pow_le_factorial {n : ℕ} (hn : 4 ≤ n) : 2 ^ n ≤ n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k _ ih => rw [pow_succ', Nat.factorial_succ]; nlinarith
private lemma exp_pow_poly_err {x : ℝ} {r : ℚ} {L m : ℕ} (hL : 2 ≤ L) (hx : |x| ≤ (L : ℝ))
    (hr : |(r : ℝ)| ≤ 1)
    (hyr : |x / (L : ℝ) - (r : ℝ)| ≤ (2 : ℝ) ^ (-((m + 3 * L + 5 : ℕ) : ℤ))) :
    |Real.exp x - ((expPoly r (m + 3 * L + 5) ^ L : ℚ) : ℝ)| ≤ (2 : ℝ) ^ (-((m : ℤ) + 1)) := by
  set N := m + 3 * L + 5; set y : ℝ := x / (L : ℝ)
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have hy1 : |y| ≤ 1 := by rw [abs_div, abs_of_pos hLpos]; exact div_le_one_of_le₀ hx hLpos.le
  have hexp_diff : |Real.exp y - Real.exp (r : ℝ)| ≤ 8 * (2 : ℝ) ^ (-(N : ℤ)) := by
    have hd1 : |y - (r : ℝ)| ≤ 1 := hyr.trans (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
    rw [show Real.exp y - Real.exp (r : ℝ) = Real.exp (r : ℝ) * (Real.exp (y - r) - 1) by
      rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf, abs_mul, abs_of_pos (Real.exp_pos _)]
    have her : Real.exp (r : ℝ) ≤ 4 := (Real.exp_monotone ((le_abs_self _).trans hr)).trans
      (Real.exp_one_lt_d9.le.trans (by norm_num))
    have hbd := (Real.abs_exp_sub_one_le hd1).trans (mul_le_mul_of_nonneg_left hyr zero_le_two)
    exact (mul_le_mul her hbd (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hrem : |Real.exp (r : ℝ) - (expPoly r N : ℝ)| ≤ 2 * (2 : ℝ) ^ (-(N : ℤ)) := by
    rw [show (expPoly r N : ℝ) = ∑ i ∈ Finset.range N, (r : ℝ) ^ i / (i.factorial : ℝ) by
      push_cast [expPoly]; rfl]
    refine (Real.exp_bound hr (show 0 < N by omega)).trans ?_
    have hfac : (2 : ℝ) ^ N ≤ (N.factorial : ℝ) := by exact_mod_cast two_pow_le_factorial (by omega)
    have hN1 : ((N.succ : ℝ) / ((N.factorial : ℝ) * (N : ℝ))) ≤ 2 / (2 : ℝ) ^ N := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hNpos : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      have hNs : (N.succ : ℝ) ≤ 2 * (N : ℝ) := by push_cast; linarith
      nlinarith [mul_le_mul_of_nonneg_right hfac (by positivity : (0 : ℝ) ≤ N)]
    exact (mul_le_mul (pow_le_one₀ (abs_nonneg _) hr) hN1 (by positivity) zero_le_one).trans_eq
      (by rw [one_mul, zpow_neg, zpow_natCast, div_eq_mul_inv])
  have hbase_err : |Real.exp y - (expPoly r N : ℝ)| ≤ 10 * (2 : ℝ) ^ (-(N : ℤ)) := by
    linarith [abs_sub_le (Real.exp y) (Real.exp (r : ℝ)) (expPoly r N)]
  have hpow_lip : ∀ u v : ℝ, |u| ≤ 4 → |v| ≤ 4 → ∀ k : ℕ,
      |u ^ k - v ^ k| ≤ (k : ℝ) * (4 : ℝ) ^ k * |u - v| := fun u v hu hv k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hvk := (abs_pow v k).trans_le (pow_le_pow_left₀ (abs_nonneg _) hv k)
      have h1 : |u * (u ^ k - v ^ k)| ≤ 4 * ((k : ℝ) * (4 : ℝ) ^ k * |u - v|) := by
        rw [abs_mul]; exact mul_le_mul hu ih (abs_nonneg _) (by positivity)
      have h2 : |v ^ k * (u - v)| ≤ (4 : ℝ) ^ k * |u - v| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hvk (abs_nonneg _)
      rw [show u ^ (k + 1) - v ^ (k + 1) = u * (u ^ k - v ^ k) + v ^ k * (u - v) by ring]
      refine ((abs_add_le _ _).trans (add_le_add h1 h2)).trans ?_
      push_cast; rw [pow_succ]; nlinarith [show (0 : ℝ) ≤ (4 : ℝ) ^ k * |u - v| by positivity]
  have hey3 : Real.exp y ≤ 3 := (Real.exp_monotone ((le_abs_self y).trans hy1)).trans
    (Real.exp_one_lt_d9.le.trans (by norm_num))
  have hey4 : |Real.exp y| ≤ 4 := by rw [abs_of_pos (Real.exp_pos y)]; linarith
  have hep4 : |(expPoly r N : ℝ)| ≤ 4 := by
    have hN4 : (2 : ℝ) ^ (-(N : ℤ)) ≤ 1 / 16 :=
      (zpow_le_zpow_right₀ (by norm_num) (by omega : -(N : ℤ) ≤ -4)).trans_eq (by norm_num)
    have htri := abs_le_abs_sub_add (expPoly r N : ℝ) (Real.exp y)
    rw [abs_sub_comm, abs_of_pos (Real.exp_pos y)] at htri; linarith
  push_cast; rw [show Real.exp x = (Real.exp y) ^ L by
    rw [← Real.exp_natCast_mul]; congr 1; dsimp only [y]; field_simp [hLpos.ne']]
  have hprod : (L : ℝ) * (4 : ℝ) ^ L ≤ (2 : ℝ) ^ (3 * L) := by
    have hL2 : (L : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast Nat.lt_two_pow_self.le
    rw [show (4 : ℝ) ^ L = (2 : ℝ) ^ (2 * L) by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul],
      show 3 * L = L + 2 * L by omega, pow_add]
    exact mul_le_mul_of_nonneg_right hL2 (by positivity)
  calc |(Real.exp y) ^ L - (expPoly r N : ℝ) ^ L|
      ≤ (L : ℝ) * (4 : ℝ) ^ L * |Real.exp y - (expPoly r N : ℝ)| := hpow_lip _ _ hey4 hep4 L
    _ ≤ (2 : ℝ) ^ (3 * L) * (16 * (2 : ℝ) ^ (-(N : ℤ))) :=
        mul_le_mul hprod (hbase_err.trans (by gcongr; norm_num)) (abs_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ (-((m : ℤ) + 1)) := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℤ) by norm_num, ← mul_assoc, ← zpow_natCast,
          ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]; congr 1; omega

/-- The exponential function `Real.exp` is `(cauchyRepReal, cauchyRepReal)`-computable on `ℝ`. -/
theorem isComputableMap_realExp :
    IsComputableMap cauchyRepReal cauchyRepReal ((Real.exp : ℝ → ℝ) : ℝ →. ℝ) := by
  have hsub : IsComputableMap (cauchyRepReal.subtype fun _ : ℝ ↦ True) cauchyRepReal
      ((fun x : {x : ℝ // True} ↦ Real.exp x.val) : {x : ℝ // True} →. ℝ) := by
    refine isComputableMap_of_guard_req_approx
      (guard := fun _ _ ↦ true) (req := fun q0 _ m ↦ m + 3 * (q0.num.natAbs + 2) + 5)
      (approx := fun q0 _ qj _ m ↦
        let L := q0.num.natAbs + 2; (expPoly (qj / (L : ℚ)) (m + 3 * L + 5)) ^ L)
      (Computable.const true).to₂
      (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
        (Computable.snd.comp Computable.snd) (Primrec.nat_mul.to_comp.comp (Computable.const 3)
          (Primrec.nat_add.to_comp.comp (primrec_int_natAbs.to_comp.comp
            (computable_rat_num.comp Computable.fst)) (Computable.const 2)))) (Computable.const 5))
      (by
        let Q := ℚ × ℚ × ℚ × ℕ × ℕ
        have hq0 : Computable fun p : Q ↦ p.1 := Computable.fst
        have hqj : Computable fun p : Q ↦ p.2.2.1 :=
          Computable.fst.comp (Computable.snd.comp Computable.snd)
        have hm : Computable fun p : Q ↦ p.2.2.2.2 :=
          Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
        have hL := Primrec.nat_add.to_comp.comp
          (primrec_int_natAbs.to_comp.comp (computable_rat_num.comp hq0)) (Computable.const 2)
        have hN := Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp hm
          (Primrec.nat_mul.to_comp.comp (Computable.const 3) hL)) (Computable.const 5)
        exact computable_rat_pow.comp (computable_expPoly.comp
          (computable_rat_div.comp hqj (computable_rat_ofNat.comp hL)) hN) hL)
      (fun _ _ _ _ ↦ ⟨0, rfl⟩) fun p x hxp _ k₀ _ m ↦ ?_
    set q0 := Denumerable.ofNat ℚ (p 0); set L := q0.num.natAbs + 2
    set N := m + 3 * L + 5; set qN := Denumerable.ofNat ℚ (p N)
    have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
    have hx0 : |x - (q0 : ℝ)| ≤ 1 := by
      simpa only [Nat.cast_zero, neg_zero, zpow_zero] using
        abs_sub_ofNat_le_of_mem_cauchyRepReal hxp 0
    have hq0N : |(q0 : ℝ) - (qN : ℝ)| ≤ 1 := by
      simpa only [Nat.cast_zero, neg_zero, zpow_zero] using
        (isRapidCauchyRat_iff.mp (mem_cauchyRepReal_iff.mp hxp).1) (Nat.zero_le N)
    have hLcast : (L : ℝ) = (q0.num.natAbs : ℝ) + 2 := by push_cast [L]; ring
    have hx_le : |x| ≤ (L : ℝ) := by linarith [abs_le_abs_sub_add x q0, rat_abs_le_natAbs_num q0]
    have hqN_le : |(qN : ℝ)| ≤ (L : ℝ) := by
      have htri := abs_le_abs_sub_add (qN : ℝ) q0
      rw [abs_sub_comm] at hq0N; linarith [rat_abs_le_natAbs_num q0]
    have hr1 : |((qN / (L : ℚ) : ℚ) : ℝ)| ≤ 1 := by
      push_cast; rw [abs_div, abs_of_pos hLpos]; exact div_le_one_of_le₀ hqN_le hLpos.le
    have hyr : |x / (L : ℝ) - ((qN / (L : ℚ) : ℚ) : ℝ)| ≤ (2 : ℝ) ^ (-(N : ℤ)) := by
      rw [show x / (L : ℝ) - ((qN / (L : ℚ) : ℚ) : ℝ) = (x - (qN : ℝ)) / (L : ℝ) by push_cast; ring,
        abs_div, abs_of_pos hLpos]
      exact (div_le_self (abs_nonneg _) (by exact_mod_cast (show 1 ≤ L by omega))).trans
        (abs_sub_ofNat_le_of_mem_cauchyRepReal hxp N)
    exact exp_pow_poly_err (by omega) hx_le hr1 hyr
  have hlift : IsComputableMap cauchyRepReal (cauchyRepReal.subtype fun _ : ℝ ↦ True)
      ((fun x : ℝ ↦ (⟨x, trivial⟩ : {x : ℝ // True})) : ℝ →. {x : ℝ // True}) :=
    isComputableMap_iff.mpr ⟨PFun.id (ℕ → ℕ), IsType2Computable.id,
      isRealizer_lift_iff.mpr fun p _ hxp ↦
        ⟨p, Part.mem_some p, Representation.mem_subtype_iff.mpr hxp⟩⟩
  exact hsub.comp_total hlift

private def logOddPoly (t : ℚ) (N : ℕ) : ℚ :=
  2 * ∑ i ∈ Finset.range N, t ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℚ)
private lemma computable_logOddPoly : Computable₂ logOddPoly := by
  have h2i1 : Computable fun p : (ℚ × ℕ) × ℕ ↦ 2 * p.2 + 1 :=
    Primrec.succ.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.snd)
  exact (computable_rat_mul.comp (Computable.const 2)
    (computable_rat_sum_range Computable.snd (computable_rat_div.comp
      (computable_rat_pow.comp (Computable.fst.comp Computable.fst) h2i1)
      (computable_rat_ofNat.comp h2i1)).to₂)).to₂
private lemma abs_log_sub_log_le {x y c : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / c := by
  have hxp : 0 < x := hc.trans_le hx; have hyp : 0 < y := hc.trans_le hy
  rcases le_total x y with hxy | hyx
  · have h := Real.log_le_sub_one_of_pos (div_pos hyp hxp)
    rw [Real.log_div hyp.ne' hxp.ne', show y / x - 1 = (y - x) / x by field_simp [hxp.ne']] at h
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hxp hxy)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact h.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hc hx)
  · have h := Real.log_le_sub_one_of_pos (div_pos hxp hyp)
    rw [Real.log_div hxp.ne' hyp.ne', show x / y - 1 = (x - y) / y by field_simp [hyp.ne']] at h
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hyp hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact h.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hyx) hc hy)
private lemma log_odd_poly_err {q : ℚ} {D m : ℕ} (hD : 2 ≤ D) (hq1 : 1 / (D : ℝ) ≤ (q : ℝ))
    (hq2 : (q : ℝ) ≤ (D : ℝ)) :
    |Real.log (q : ℝ) - (logOddPoly ((q - 1) / (q + 1)) (D * (m + D + 4)) : ℝ)| ≤
      (2 : ℝ) ^ (-((m : ℤ) + 2)) := by
  set N := D * (m + D + 4); set t : ℚ := (q - 1) / (q + 1)
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  have hq_pos : (0 : ℝ) < (q : ℝ) := (one_div_pos.mpr hDpos).trans_le hq1
  have hqp1_pos : (0 : ℝ) < (q : ℝ) + 1 := by linarith
  have ht_cast : (t : ℝ) = ((q : ℝ) - 1) / ((q : ℝ) + 1) := by push_cast [t]; rfl
  have ht_lt1 : |(t : ℝ)| < 1 := by
    rw [ht_cast, abs_div, abs_of_pos hqp1_pos, div_lt_one hqp1_pos, abs_lt]
    constructor <;> linarith
  have h1_sub_t : 1 / (D : ℝ) ≤ 1 - |(t : ℝ)| := by
    have hqD : 1 ≤ (q : ℝ) * (D : ℝ) := (div_le_iff₀ hDpos).mp hq1
    have hD2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    rw [ht_cast, abs_div, abs_of_pos hqp1_pos, le_sub_iff_add_le, ← le_sub_iff_add_le',
      div_le_iff₀ hqp1_pos, show 1 - 1 / (D : ℝ) = ((D : ℝ) - 1) / (D : ℝ) by field_simp,
      div_mul_eq_mul_div, le_div_iff₀ hDpos]
    rcases le_or_gt 1 (q : ℝ) with h1q | hq1'
    · rw [abs_of_nonneg (sub_nonneg.mpr h1q)]; nlinarith
    · rw [abs_of_neg (sub_neg.mpr hq1')]; nlinarith
  have hlog_eq : Real.log (q : ℝ) = 2 * (1 / 2 * Real.log ((1 + (t : ℝ)) / (1 - (t : ℝ)))) := by
    rw [show (1 + (t : ℝ)) / (1 - (t : ℝ)) = (q : ℝ) by
      rw [ht_cast]; field_simp [hqp1_pos.ne']; ring]; ring
  rw [hlog_eq, show (logOddPoly t N : ℝ) =
      2 * ∑ i ∈ Finset.range N, (t : ℝ) ^ (2 * i + 1) / (2 * (i : ℝ) + 1) by
        push_cast [logOddPoly]; rfl, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1mt2 : (D : ℝ)⁻¹ ≤ 1 - (t : ℝ) ^ 2 := by
    rw [← one_div, show 1 - (t : ℝ) ^ 2 = (1 - |(t : ℝ)|) * (1 + |(t : ℝ)|) by rw [← sq_abs]; ring]
    nlinarith [abs_nonneg (t : ℝ)]
  have htD : |(t : ℝ)| ^ D ≤ 1 / 2 := by
    have ht_le : |(t : ℝ)| ≤ (D : ℝ) / ((D : ℝ) + 1) := by
      refine (show |(t : ℝ)| ≤ ((D : ℝ) - 1) / (D : ℝ) by
        rw [sub_div, div_self hDpos.ne']; linarith).trans ?_
      rw [div_le_div_iff₀ hDpos (by positivity)]; nlinarith
    have hbern : (2 : ℝ) ≤ (1 + 1 / (D : ℝ)) ^ D := by
      have hb := one_add_mul_le_pow (by linarith [one_div_pos.mpr hDpos] : (-2 : ℝ) ≤ 1 / D) D
      rw [mul_one_div_cancel hDpos.ne'] at hb; linarith
    have hrec : ((D : ℝ) / ((D : ℝ) + 1)) ^ D = ((1 + 1 / (D : ℝ)) ^ D)⁻¹ := by
      rw [← inv_pow]; congr 1; field_simp
    exact (pow_le_pow_left₀ (abs_nonneg _) ht_le D).trans
      (hrec ▸ (one_div (2 : ℝ)) ▸ inv_anti₀ (by positivity) hbern)
  have hpow_t : |(t : ℝ)| ^ (2 * N + 1) ≤ (2 : ℝ) ^ (-(2 * (m + D + 4) : ℤ)) := by
    have h2N : D * (2 * (m + D + 4)) ≤ 2 * N + 1 := by
      have : D * (2 * (m + D + 4)) = 2 * N := by dsimp only [N]; ring
      omega
    calc |(t : ℝ)| ^ (2 * N + 1)
        ≤ |(t : ℝ)| ^ (D * (2 * (m + D + 4))) := pow_le_pow_of_le_one (abs_nonneg _) ht_lt1.le h2N
      _ = (|(t : ℝ)| ^ D) ^ (2 * (m + D + 4)) := pow_mul _ _ _
      _ ≤ (1 / 2 : ℝ) ^ (2 * (m + D + 4)) := pow_le_pow_left₀ (by positivity) htD _
      _ = (2 : ℝ) ^ (-(2 * (m + D + 4) : ℤ)) := by
          rw [one_div, inv_pow, ← zpow_natCast, ← zpow_neg]; push_cast; rfl
  have hD_pow : (D : ℝ) ≤ (2 : ℝ) ^ D := by exact_mod_cast Nat.lt_two_pow_self.le
  have hdiv_le : |(t : ℝ)| ^ (2 * N + 1) / (1 - (t : ℝ) ^ 2) ≤
      (D : ℝ) * (2 : ℝ) ^ (-(2 * (m + D + 4) : ℤ)) := by
    have h := div_le_div₀ (by positivity) hpow_t (inv_pos.mpr hDpos) h1mt2
    rw [div_inv_eq_mul, mul_comm _ (D : ℝ)] at h; exact h
  have h2ser : 2 * |1 / 2 * Real.log ((1 + (t : ℝ)) / (1 - (t : ℝ))) -
      ∑ i ∈ Finset.range N, (t : ℝ) ^ (2 * i + 1) / (2 * (i : ℝ) + 1)| ≤
      2 * ((2 : ℝ) ^ D * (2 : ℝ) ^ (-(2 * (m + D + 4) : ℤ))) := by
    have h1 := (Real.sum_range_sub_log_div_le ht_lt1 N).trans hdiv_le
    have h2 := mul_le_mul_of_nonneg_right hD_pow
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(2 * (m + D + 4) : ℤ)))
    linarith
  refine h2ser.trans ?_
  rw [show (2 : ℝ) * ((2 : ℝ) ^ D * (2 : ℝ) ^ (-(2 * (m + D + 4) : ℤ))) =
      (2 : ℝ) ^ (1 : ℤ) * ((2 : ℝ) ^ (D : ℤ) * (2 : ℝ) ^ (-(2 * (m + D + 4) : ℤ))) by
        rw [zpow_one, zpow_natCast], ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- The natural logarithm `Real.log` on `(0, ∞)` is
`(cauchyRepReal.subtype (· ∈ Set.Ioi 0), cauchyRepReal)`-computable. -/
theorem isComputableMap_realLog_Ioi :
    IsComputableMap (cauchyRepReal.subtype (· ∈ Set.Ioi (0 : ℝ))) cauchyRepReal
      ((fun x : Set.Ioi (0 : ℝ) ↦ Real.log x.val) : Set.Ioi (0 : ℝ) →. ℝ) := by
  let DNat : ℚ → ℕ → ℕ := fun q0 k₀ ↦ q0.num.natAbs + 2 ^ (k₀ + 1) + 4
  let NTerms : ℚ → ℕ → ℕ → ℕ := fun q0 k₀ m ↦ DNat q0 k₀ * (m + DNat q0 k₀ + 4)
  refine isComputableMap_of_guard_req_approx
    (guard := fun q k ↦ decide (2 * (2 : ℚ) ^ (-(k : ℤ)) < q)) (req := fun _ k₀ m ↦ m + k₀ + 3)
    (approx := fun q0 _ qj k₀ m ↦ logOddPoly ((qj - 1) / (qj + 1)) (NTerms q0 k₀ m))
    (computable_decide_rat_lt (computable_rat_mul.comp (Computable.const 2)
      (computable_rat_zpow.comp (Computable.const 2)
        (primrec_int_neg.to_comp.comp (primrec_int_ofNat.to_comp.comp Computable.snd))))
      Computable.fst).to₂
    (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
      (Computable.snd.comp Computable.snd) (Computable.fst.comp Computable.snd))
      (Computable.const 3))
    (by
      let Q := ℚ × ℚ × ℚ × ℕ × ℕ
      have hq0 : Computable fun p : Q ↦ p.1 := Computable.fst
      have hqj : Computable fun p : Q ↦ p.2.2.1 :=
        Computable.fst.comp (Computable.snd.comp Computable.snd)
      have hk0 : Computable fun p : Q ↦ p.2.2.2.1 :=
        Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
      have hm : Computable fun p : Q ↦ p.2.2.2.2 :=
        Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
      have hD := Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
        (primrec_int_natAbs.to_comp.comp (computable_rat_num.comp hq0))
        (Primrec.nat_pow.to_comp.comp (Computable.const 2) (Computable.succ.comp hk0)))
        (Computable.const 4)
      have hN := Primrec.nat_mul.to_comp.comp hD
        (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp hm hD) (Computable.const 4))
      exact computable_logOddPoly.comp
        (computable_rat_div.comp (computable_rat_sub.comp hqj (Computable.const 1))
          (computable_rat_add.comp hqj (Computable.const 1))) hN)
    (fun p x hxp hxpos ↦ ?_) (fun p x hxp _ k₀ hk₀ m ↦ ?_)
  · have hx0 : 0 < x := hxpos
    obtain ⟨k, hk⟩ := (tendsto_two_zpow_neg.eventually
      (gt_mem_nhds (by positivity : 0 < x / 3))).exists
    refine ⟨k, decide_eq_true_eq.mpr ?_⟩; rw [← Rat.cast_lt (K := ℝ)]; push_cast
    linarith [(abs_le.mp (abs_sub_ofNat_le_of_mem_cauchyRepReal hxp k)).2]
  · let j := m + k₀ + 3
    set q0 := Denumerable.ofNat ℚ (p 0); set qj := Denumerable.ofNat ℚ (p j); set D := DNat q0 k₀
    have hk₀' : 2 * (2 : ℝ) ^ (-(k₀ : ℤ)) < (Denumerable.ofNat ℚ (p k₀) : ℝ) := by
      have h := decide_eq_true_eq.mp hk₀; rw [← Rat.cast_lt (K := ℝ)] at h; push_cast at h; exact h
    have hx_lb : (2 : ℝ) ^ (-(k₀ : ℤ)) < x := by
      linarith [(abs_le.mp (abs_sub_ofNat_le_of_mem_cauchyRepReal hxp k₀)).1]
    have hqj_err := abs_sub_ofNat_le_of_mem_cauchyRepReal hxp j
    have hjm_le : (2 : ℝ) ^ (-(j : ℤ)) ≤ (2 : ℝ) ^ (-((k₀ : ℤ) + 1)) :=
      zpow_le_zpow_right₀ (by norm_num) (by dsimp only [j]; push_cast; omega)
    have hqj_lb : (2 : ℝ) ^ (-((k₀ : ℤ) + 1)) < (qj : ℝ) := by
      linarith [(abs_le.mp hqj_err).2, two_zpow_neg_eq_double k₀]
    have hlog_lip : |Real.log x - Real.log (qj : ℝ)| ≤ (2 : ℝ) ^ (-((m : ℤ) + 2)) := by
      have hc : (0 : ℝ) < (2 : ℝ) ^ (-((k₀ : ℤ) + 1)) := by positivity
      refine ((abs_log_sub_log_le hc (by linarith [two_zpow_neg_eq_double k₀]) hqj_lb.le).trans
        (div_le_div_of_nonneg_right hqj_err hc.le)).trans_eq ?_
      rw [← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; dsimp only [j]; push_cast; omega
    have hD_ge2 : 2 ≤ D := by dsimp only [D, DNat]; exact le_add_left (by decide : 2 ≤ 4)
    have hqj_ub : (qj : ℝ) ≤ (D : ℝ) := by
      have hq0j : |(q0 : ℝ) - (qj : ℝ)| ≤ 1 := by
        simpa only [Nat.cast_zero, neg_zero, zpow_zero] using
          (isRapidCauchyRat_iff.mp (mem_cauchyRepReal_iff.mp hxp).1) (Nat.zero_le j)
      have htri := abs_le_abs_sub_add (qj : ℝ) q0; rw [abs_sub_comm] at hq0j
      have hDcast : (D : ℝ) = (q0.num.natAbs : ℝ) + (2 : ℝ) ^ (k₀ + 1) + 4 := by
        dsimp only [D, DNat]; push_cast; ring
      linarith [le_abs_self (qj : ℝ), rat_abs_le_natAbs_num q0,
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k₀ + 1))]
    have hqj_invD : 1 / (D : ℝ) ≤ (qj : ℝ) := by
      have h2k : (2 : ℝ) ^ (k₀ + 1) ≤ (D : ℝ) := by
        exact_mod_cast ((Nat.le_add_left _ _).trans (Nat.le_add_right _ 4) : 2 ^ (k₀ + 1) ≤ D)
      refine (show 1 / (D : ℝ) ≤ (2 : ℝ) ^ (-((k₀ : ℤ) + 1)) from ?_).trans hqj_lb.le
      rw [zpow_neg, show (k₀ : ℤ) + 1 = ((k₀ + 1 : ℕ) : ℤ) by omega, zpow_natCast, one_div]
      exact inv_anti₀ (by positivity) h2k
    have hrem := log_odd_poly_err hD_ge2 hqj_invD hqj_ub (m := m)
    have htri := abs_sub_le (Real.log x) (Real.log (qj : ℝ))
      (logOddPoly ((qj - 1) / (qj + 1)) (NTerms q0 k₀ m) : ℝ)
    have h2m : (2 : ℝ) ^ (-((m : ℤ) + 1)) = 2 * (2 : ℝ) ^ (-((m : ℤ) + 2)) := by
      rw [two_zpow_neg_eq_double]; congr 2
    dsimp only [D, NTerms] at hrem htri ⊢; linarith

/-- Fractional part `Int.fract` on $\mathbb{R} \setminus \mathbb{Z}$ is
`(cauchyRepReal.subtype (fun x ↦ ∀ k : ℤ, x ≠ k), cauchyRepReal)`-computable. -/
theorem isComputableMap_fract :
    IsComputableMap (cauchyRepReal.subtype fun x : ℝ ↦ ∀ k : ℤ, x ≠ k) cauchyRepReal
      ((fun x : {x : ℝ // ∀ k : ℤ, x ≠ k} ↦ (Int.fract x.val : ℝ)) :
        {x : ℝ // ∀ k : ℤ, x ≠ k} →. ℝ) := by
  let gFract : ℚ → ℕ → Bool := fun q k ↦
    decide ((2 : ℚ) ^ (-(k : ℤ)) < q - ⌊q⌋ ∧ q - ⌊q⌋ < 1 - (2 : ℚ) ^ (-(k : ℤ)))
  refine isComputableMap_of_guard_req_approx
    (guard := gFract) (req := fun _ _ m ↦ m + 1) (approx := fun _ qk qj _ _ ↦ qj - ⌊qk⌋)
    (by
      have h2k := computable_rat_zpow.comp (Computable.const 2) (primrec_int_neg.to_comp.comp
        (primrec_int_ofNat.to_comp.comp (Computable.snd (α := ℚ) (β := ℕ))))
      have hfr := computable_rat_sub.comp (Computable.fst (α := ℚ) (β := ℕ))
        (computable_rat_ofInt.comp (computable_rat_floor.comp (Computable.fst (α := ℚ) (β := ℕ))))
      exact Computable₂.mk ((Primrec.and.to_comp.comp (computable_decide_rat_lt h2k hfr)
        (computable_decide_rat_lt hfr (computable_rat_sub.comp (Computable.const 1) h2k))).of_eq
          fun p : ℚ × ℕ ↦ (Bool.decide_and _ _).symm))
    (Computable.succ.comp (Computable.snd.comp Computable.snd))
    (computable_rat_sub.comp
      (Computable.fst.comp (Computable.snd.comp (Computable.snd (α := ℚ) (β := ℚ × ℚ × ℕ × ℕ))))
      (computable_rat_ofInt.comp (computable_rat_floor.comp
        (Computable.fst.comp (Computable.snd (α := ℚ) (β := ℚ × ℚ × ℕ × ℕ))))))
    (fun p x hxp hnotZ ↦ ?_) (fun p x hxp _ k₀ hk₀ m ↦ ?_)
  · have hfr := Int.floor_add_fract x
    have hf0 : 0 < Int.fract x :=
      lt_of_le_of_ne (Int.fract_nonneg x) fun h ↦ hnotZ ⌊x⌋ (by linarith)
    have hf1 : Int.fract x < 1 := Int.fract_lt_one x
    obtain ⟨k, hk⟩ := (tendsto_two_zpow_neg.eventually
      (gt_mem_nhds (div_pos (lt_min hf0 (sub_pos.mpr hf1)) (by norm_num : (0 : ℝ) < 3)))).exists
    have hk1 := hk.trans_le (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    have hk2 := hk.trans_le (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
    have herr := abs_sub_ofNat_le_of_mem_cauchyRepReal hxp k; set qk := Denumerable.ofNat ℚ (p k)
    have hfl_eq : (⌊qk⌋ : ℤ) = ⌊x⌋ := Int.floor_eq_iff.mpr
      ⟨by rw [← Rat.cast_le (K := ℝ)]; push_cast; linarith [(abs_le.mp herr).2],
       by rw [← Rat.cast_lt (K := ℝ)]; push_cast; linarith [(abs_le.mp herr).1]⟩
    refine ⟨k, decide_eq_true_eq.mpr ⟨?_, ?_⟩⟩ <;> rw [← Rat.cast_lt (K := ℝ)] <;> push_cast <;>
      rw [hfl_eq]
    · linarith [(abs_le.mp herr).2]
    · linarith [(abs_le.mp herr).1]
  · set qk₀ := Denumerable.ofNat ℚ (p k₀); set qj := Denumerable.ofNat ℚ (p (m + 1))
    obtain ⟨hlo, hhi⟩ := decide_eq_true_eq.mp hk₀
    have hlo' : (2 : ℝ) ^ (-(k₀ : ℤ)) < (qk₀ : ℝ) - (⌊qk₀⌋ : ℝ) := by
      rw [← Rat.cast_lt (K := ℝ)] at hlo; push_cast at hlo; exact hlo
    have hhi' : (qk₀ : ℝ) - (⌊qk₀⌋ : ℝ) < 1 - (2 : ℝ) ^ (-(k₀ : ℤ)) := by
      rw [← Rat.cast_lt (K := ℝ)] at hhi; push_cast at hhi; exact hhi
    have herr0 := abs_sub_ofNat_le_of_mem_cauchyRepReal hxp k₀
    have hfl_x : ⌊x⌋ = ⌊qk₀⌋ := Int.floor_eq_iff.mpr
      ⟨by linarith [(abs_le.mp herr0).1], by linarith [(abs_le.mp herr0).2]⟩
    push_cast; rw [show Int.fract x - ((qj : ℝ) - (⌊qk₀⌋ : ℝ)) = x - (qj : ℝ) by
      rw [Int.fract, hfl_x]; ring]
    simpa only [Nat.cast_add, Nat.cast_one] using abs_sub_ofNat_le_of_mem_cauchyRepReal hxp (m + 1)

/-- Every rational `q : ℚ` is an oracle-computable real number. -/
theorem isOracleComputableReal_rat (q : ℚ) : IsOracleComputableReal (q : ℝ) :=
  isOracleComputableReal_iff_isComputablePoint_cauchyRepReal.mpr
    (isComputablePoint_cauchyRepReal_rat q)
/-- Zero is an oracle-computable real number. -/
theorem isOracleComputableReal_zero : IsOracleComputableReal 0 := by
  simpa only [Rat.cast_zero] using isOracleComputableReal_rat 0
/-- One is an oracle-computable real number. -/
theorem isOracleComputableReal_one : IsOracleComputableReal 1 := by
  simpa only [Rat.cast_one] using isOracleComputableReal_rat 1
private lemma at_of_on {f g : ℝ → ℝ} {x : ℝ}
    (h : IsOracleComputableOn f {x} → IsOracleComputableOn g {x})
    (hf : IsOracleComputableAt f x) : IsOracleComputableAt g x :=
  isOracleComputableOn_singleton_iff.mp (h (isOracleComputableOn_singleton_iff.mpr hf))
private lemma at_of_on₂ {f₁ f₂ g : ℝ → ℝ} {x : ℝ}
    (h : IsOracleComputableOn f₁ {x} → IsOracleComputableOn f₂ {x} → IsOracleComputableOn g {x})
    (h₁ : IsOracleComputableAt f₁ x) (h₂ : IsOracleComputableAt f₂ x) : IsOracleComputableAt g x :=
  isOracleComputableOn_singleton_iff.mp
    (h (isOracleComputableOn_singleton_iff.mpr h₁) (isOracleComputableOn_singleton_iff.mpr h₂))

/-- Constant map `fun _ ↦ c` for oracle-computable `c` is uniformly oracle-computable on `S`. -/
theorem isOracleComputableOn_const {c : ℝ} (hc : IsOracleComputableReal c) (S : Set ℝ) :
    IsOracleComputableOn (fun _ ↦ c) S :=
  isOracleComputableOn_iff_isComputableMap_cauchyRepReal.mpr
    (IsComputableMap.const _ (isOracleComputableReal_iff_isComputablePoint_cauchyRepReal.mp hc))
/-- Constant map `fun _ ↦ c` for oracle-computable `c` is oracle-computable at `x`. -/
theorem isOracleComputableAt_const {c : ℝ} (hc : IsOracleComputableReal c) (x : ℝ) :
    IsOracleComputableAt (fun _ ↦ c) x :=
  (isOracleComputableOn_const hc {x}).isOracleComputableAt rfl
/-- The identity function is uniformly oracle-computable on any `S : Set ℝ`. -/
theorem isOracleComputableOn_id (S : Set ℝ) : IsOracleComputableOn id S :=
  isOracleComputableOn_iff_isComputableMap_cauchyRepReal.mpr
    (isComputableMap_subtypeVal cauchyRepReal (· ∈ S))
/-- The identity function is oracle-computable at every `x : ℝ`. -/
theorem isOracleComputableAt_id (x : ℝ) : IsOracleComputableAt id x :=
  (isOracleComputableOn_id {x}).isOracleComputableAt rfl
/-- Uniformly oracle-computable functions are closed under composition. -/
theorem IsOracleComputableOn.comp {f g : ℝ → ℝ} {S T : Set ℝ}
    (hg : IsOracleComputableOn g T) (hf : IsOracleComputableOn f S) (hST : Set.MapsTo f S T) :
    IsOracleComputableOn (g ∘ f) S := by
  rw [isOracleComputableOn_iff_isComputableMap_cauchyRepReal]
  obtain ⟨F, hF, hrF⟩ := isComputableMap_iff.mp
    (isOracleComputableOn_iff_isComputableMap_cauchyRepReal.mp hf)
  have hflift : IsComputableMap (cauchyRepReal.subtype (· ∈ S)) (cauchyRepReal.subtype (· ∈ T))
      ((fun x : S ↦ (⟨f x.val, hST x.property⟩ : T)) : S →. T) :=
    isComputableMap_iff.mpr ⟨F, hF, isRealizer_lift_iff.mpr fun p x hxp ↦
      let ⟨q, hqp, hfq⟩ := isRealizer_lift_iff.mp hrF hxp
      ⟨q, hqp, Representation.mem_subtype_iff.mpr hfq⟩⟩
  exact (isOracleComputableOn_iff_isComputableMap_cauchyRepReal.mp hg).comp_total hflift
/-- Pointwise oracle-computable functions are closed under composition. -/
theorem IsOracleComputableAt.comp {f g : ℝ → ℝ} {x : ℝ}
    (hg : IsOracleComputableAt g (f x)) (hf : IsOracleComputableAt f x) :
    IsOracleComputableAt (g ∘ f) x :=
  at_of_on (fun hf' ↦ (isOracleComputableOn_singleton_iff.mpr hg).comp hf' fun _ h ↦ congrArg f h)
    hf

private lemma isOracleComputableOn_unaryOp {op : ℝ → ℝ}
    (hop : IsComputableMap cauchyRepReal cauchyRepReal (op : ℝ →. ℝ)) {f : ℝ → ℝ} {S : Set ℝ}
    (hf : IsOracleComputableOn f S) : IsOracleComputableOn (fun x ↦ op (f x)) S :=
  (isOracleComputableOn_iff_isComputableMap_cauchyRepReal.mpr
    (hop.comp_total (isComputableMap_subtypeVal cauchyRepReal (· ∈ Set.univ)))).comp
    hf (Set.mapsTo_univ _ _)
private lemma isOracleComputableOn_binOp {op : ℝ → ℝ → ℝ}
    (hop : IsComputableMap (cauchyRepReal.prod cauchyRepReal) cauchyRepReal
      ((fun xy : ℝ × ℝ ↦ op xy.1 xy.2) : ℝ × ℝ →. ℝ))
    {f g : ℝ → ℝ} {S : Set ℝ} (hf : IsOracleComputableOn f S) (hg : IsOracleComputableOn g S) :
    IsOracleComputableOn (fun x ↦ op (f x) (g x)) S :=
  isOracleComputableOn_iff_isComputableMap_cauchyRepReal.mpr
    (hop.comp_total ((isOracleComputableOn_iff_isComputableMap_cauchyRepReal.mp hf).prodMk_total
      (isOracleComputableOn_iff_isComputableMap_cauchyRepReal.mp hg)))

/-- Uniformly oracle-computable functions on `S` are closed under negation. -/
theorem IsOracleComputableOn.neg {f : ℝ → ℝ} {S : Set ℝ} (hf : IsOracleComputableOn f S) :
    IsOracleComputableOn (fun x ↦ -f x) S := isOracleComputableOn_unaryOp isComputableMap_realNeg hf
/-- Pointwise oracle-computable functions are closed under negation. -/
theorem IsOracleComputableAt.neg {f : ℝ → ℝ} {x : ℝ} (hf : IsOracleComputableAt f x) :
    IsOracleComputableAt (fun y ↦ -f y) x := at_of_on IsOracleComputableOn.neg hf
/-- Uniformly oracle-computable functions on `S` are closed under absolute value. -/
theorem IsOracleComputableOn.abs {f : ℝ → ℝ} {S : Set ℝ} (hf : IsOracleComputableOn f S) :
    IsOracleComputableOn (fun x ↦ |f x|) S :=
  isOracleComputableOn_unaryOp isComputableMap_realAbs hf
/-- Pointwise oracle-computable functions are closed under absolute value. -/
theorem IsOracleComputableAt.abs {f : ℝ → ℝ} {x : ℝ} (hf : IsOracleComputableAt f x) :
    IsOracleComputableAt (fun y ↦ |f y|) x := at_of_on IsOracleComputableOn.abs hf
/-- Uniformly oracle-computable functions on `S` are closed under addition. -/
theorem IsOracleComputableOn.add {f g : ℝ → ℝ} {S : Set ℝ} (hf : IsOracleComputableOn f S)
    (hg : IsOracleComputableOn g S) : IsOracleComputableOn (fun x ↦ f x + g x) S :=
  isOracleComputableOn_binOp isComputableMap_realAdd hf hg
/-- Pointwise oracle-computable functions are closed under addition. -/
theorem IsOracleComputableAt.add {f g : ℝ → ℝ} {x : ℝ} (hf : IsOracleComputableAt f x)
    (hg : IsOracleComputableAt g x) : IsOracleComputableAt (fun y ↦ f y + g y) x :=
  at_of_on₂ IsOracleComputableOn.add hf hg
/-- Uniformly oracle-computable functions on `S` are closed under subtraction. -/
theorem IsOracleComputableOn.sub {f g : ℝ → ℝ} {S : Set ℝ} (hf : IsOracleComputableOn f S)
    (hg : IsOracleComputableOn g S) : IsOracleComputableOn (fun x ↦ f x - g x) S :=
  isOracleComputableOn_binOp isComputableMap_realSub hf hg
/-- Pointwise oracle-computable functions are closed under subtraction. -/
theorem IsOracleComputableAt.sub {f g : ℝ → ℝ} {x : ℝ} (hf : IsOracleComputableAt f x)
    (hg : IsOracleComputableAt g x) : IsOracleComputableAt (fun y ↦ f y - g y) x :=
  at_of_on₂ IsOracleComputableOn.sub hf hg
/-- Uniformly oracle-computable functions on `S` are closed under multiplication. -/
theorem IsOracleComputableOn.mul {f g : ℝ → ℝ} {S : Set ℝ} (hf : IsOracleComputableOn f S)
    (hg : IsOracleComputableOn g S) : IsOracleComputableOn (fun x ↦ f x * g x) S :=
  isOracleComputableOn_binOp isComputableMap_realMul hf hg
/-- Pointwise oracle-computable functions are closed under multiplication. -/
theorem IsOracleComputableAt.mul {f g : ℝ → ℝ} {x : ℝ} (hf : IsOracleComputableAt f x)
    (hg : IsOracleComputableAt g x) : IsOracleComputableAt (fun y ↦ f y * g y) x :=
  at_of_on₂ IsOracleComputableOn.mul hf hg
/-- Uniformly oracle-computable functions on `S` are closed under inversion away from `0`. -/
theorem IsOracleComputableOn.inv {f : ℝ → ℝ} {S : Set ℝ} (hf : IsOracleComputableOn f S)
    (hne : ∀ x ∈ S, f x ≠ 0) : IsOracleComputableOn (fun x ↦ (f x)⁻¹) S :=
  (isOracleComputableOn_iff_isComputableMap_cauchyRepReal (S := {x : ℝ | x ≠ 0}).mpr
    isComputableMap_realInv).comp hf fun x hx ↦ hne x hx
/-- Pointwise oracle-computable functions are closed under inversion away from `0`. -/
theorem IsOracleComputableAt.inv {f : ℝ → ℝ} {x : ℝ} (hf : IsOracleComputableAt f x)
    (hne : f x ≠ 0) : IsOracleComputableAt (fun y ↦ (f y)⁻¹) x :=
  at_of_on (fun hf' ↦ hf'.inv fun _ hy ↦ hy.symm ▸ hne) hf
/-- Uniformly oracle-computable functions on `S` are closed under division away from `0`. -/
theorem IsOracleComputableOn.div {f g : ℝ → ℝ} {S : Set ℝ} (hf : IsOracleComputableOn f S)
    (hg : IsOracleComputableOn g S) (hne : ∀ x ∈ S, g x ≠ 0) :
    IsOracleComputableOn (fun x ↦ f x / g x) S := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hne)
/-- Pointwise oracle-computable functions are closed under division away from `0`. -/
theorem IsOracleComputableAt.div {f g : ℝ → ℝ} {x : ℝ} (hf : IsOracleComputableAt f x)
    (hg : IsOracleComputableAt g x) (hne : g x ≠ 0) :
    IsOracleComputableAt (fun y ↦ f y / g y) x :=
  at_of_on₂ (fun hf' hg' ↦ hf'.div hg' fun _ hy ↦ hy.symm ▸ hne) hf hg
/-- Uniformly oracle-computable functions on `S` are closed under finite `Finset.sum`. -/
theorem IsOracleComputableOn.sum {ι : Type*} (I : Finset ι) {F : ι → ℝ → ℝ} {S : Set ℝ}
    (hF : ∀ i ∈ I, IsOracleComputableOn (F i) S) :
    IsOracleComputableOn (fun x ↦ ∑ i ∈ I, F i x) S := by
  classical
  induction I using Finset.induction with
  | empty =>
    simpa only [Finset.sum_empty] using isOracleComputableOn_const isOracleComputableReal_zero S
  | insert a J ha ih =>
    simpa only [Finset.sum_insert ha] using
      (hF a (Finset.mem_insert_self a J)).add (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
/-- Pointwise oracle-computable functions are closed under finite `Finset.sum`. -/
theorem IsOracleComputableAt.sum {ι : Type*} (I : Finset ι) {F : ι → ℝ → ℝ} {x : ℝ}
    (hF : ∀ i ∈ I, IsOracleComputableAt (F i) x) :
    IsOracleComputableAt (fun y ↦ ∑ i ∈ I, F i y) x :=
  isOracleComputableOn_singleton_iff.mp
    (IsOracleComputableOn.sum I fun i hi ↦ isOracleComputableOn_singleton_iff.mpr (hF i hi))
/-- Uniformly oracle-computable functions on `S` are closed under finite `Finset.prod`. -/
theorem IsOracleComputableOn.prod {ι : Type*} (I : Finset ι) {F : ι → ℝ → ℝ} {S : Set ℝ}
    (hF : ∀ i ∈ I, IsOracleComputableOn (F i) S) :
    IsOracleComputableOn (fun x ↦ ∏ i ∈ I, F i x) S := by
  classical
  induction I using Finset.induction with
  | empty =>
    simpa only [Finset.prod_empty] using isOracleComputableOn_const isOracleComputableReal_one S
  | insert a J ha ih =>
    simpa only [Finset.prod_insert ha] using
      (hF a (Finset.mem_insert_self a J)).mul (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
/-- Pointwise oracle-computable functions are closed under finite `Finset.prod`. -/
theorem IsOracleComputableAt.prod {ι : Type*} (I : Finset ι) {F : ι → ℝ → ℝ} {x : ℝ}
    (hF : ∀ i ∈ I, IsOracleComputableAt (F i) x) :
    IsOracleComputableAt (fun y ↦ ∏ i ∈ I, F i y) x :=
  isOracleComputableOn_singleton_iff.mp
    (IsOracleComputableOn.prod I fun i hi ↦ isOracleComputableOn_singleton_iff.mpr (hF i hi))
/-- Uniformly oracle-computable functions on `S` are closed under natural powers `n : ℕ`. -/
theorem IsOracleComputableOn.pow {f : ℝ → ℝ} {S : Set ℝ} (hf : IsOracleComputableOn f S) (n : ℕ) :
    IsOracleComputableOn (fun x ↦ f x ^ n) S := by
  induction n with
  | zero => simpa only [pow_zero] using isOracleComputableOn_const isOracleComputableReal_one S
  | succ k ih => simpa only [pow_succ] using ih.mul hf
/-- Pointwise oracle-computable functions are closed under natural powers `n : ℕ`. -/
theorem IsOracleComputableAt.pow {f : ℝ → ℝ} {x : ℝ} (hf : IsOracleComputableAt f x) (n : ℕ) :
    IsOracleComputableAt (fun y ↦ f y ^ n) x := at_of_on (·.pow n) hf
/-- Uniformly oracle-computable functions on `S` are closed under integer powers `k : ℤ`. -/
theorem IsOracleComputableOn.zpow {f : ℝ → ℝ} {S : Set ℝ} (hf : IsOracleComputableOn f S) (k : ℤ)
    (hne : k < 0 → ∀ x ∈ S, f x ≠ 0) : IsOracleComputableOn (fun x ↦ f x ^ k) S := by
  cases k with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hf.pow n
  | negSucc n =>
    simpa only [zpow_negSucc] using
      (hf.pow (n + 1)).inv fun x hx ↦ pow_ne_zero _ (hne (by omega) x hx)
/-- Pointwise oracle-computable functions are closed under integer powers `k : ℤ`. -/
theorem IsOracleComputableAt.zpow {f : ℝ → ℝ} {x : ℝ} (hf : IsOracleComputableAt f x) (k : ℤ)
    (hne : k < 0 → f x ≠ 0) : IsOracleComputableAt (fun y ↦ f y ^ k) x :=
  at_of_on (fun hf' ↦ hf'.zpow k fun hk _ hy ↦ hy.symm ▸ hne hk) hf
/-- `Real.exp` is uniformly oracle-computable on any `S : Set ℝ`. -/
theorem isOracleComputableOn_realExp (S : Set ℝ) : IsOracleComputableOn Real.exp S :=
  isOracleComputableOn_iff_isComputableMap_cauchyRepReal.mpr
    (isComputableMap_realExp.comp_total (isComputableMap_subtypeVal cauchyRepReal (· ∈ S)))
/-- Uniformly oracle-computable functions on `S` are closed under `Real.exp`. -/
theorem IsOracleComputableOn.exp {f : ℝ → ℝ} {S : Set ℝ} (hf : IsOracleComputableOn f S) :
    IsOracleComputableOn (fun x ↦ Real.exp (f x)) S :=
  isOracleComputableOn_unaryOp isComputableMap_realExp hf
/-- Pointwise oracle-computable functions are closed under `Real.exp`. -/
theorem IsOracleComputableAt.exp {f : ℝ → ℝ} {x : ℝ} (hf : IsOracleComputableAt f x) :
    IsOracleComputableAt (fun y ↦ Real.exp (f y)) x := at_of_on IsOracleComputableOn.exp hf
/-- `Real.log` is uniformly oracle-computable on `Set.Ioi 0`. -/
theorem isOracleComputableOn_realLog_Ioi : IsOracleComputableOn Real.log (Set.Ioi 0) :=
  isOracleComputableOn_iff_isComputableMap_cauchyRepReal.mpr isComputableMap_realLog_Ioi
/-- Uniformly oracle-computable positive functions on `S` are closed under `Real.log`. -/
theorem IsOracleComputableOn.log {f : ℝ → ℝ} {S : Set ℝ} (hf : IsOracleComputableOn f S)
    (hpos : ∀ x ∈ S, 0 < f x) : IsOracleComputableOn (fun x ↦ Real.log (f x)) S :=
  isOracleComputableOn_realLog_Ioi.comp hf fun x hx ↦ hpos x hx
/-- Pointwise oracle-computable positive functions are closed under `Real.log`. -/
theorem IsOracleComputableAt.log {f : ℝ → ℝ} {x : ℝ} (hf : IsOracleComputableAt f x)
    (hpos : 0 < f x) : IsOracleComputableAt (fun y ↦ Real.log (f y)) x :=
  at_of_on (fun hf' ↦ hf'.log fun _ hy ↦ hy.symm ▸ hpos) hf
/-- Positive uniformly oracle-computable functions are closed under `rpow` by computable `ν`. -/
theorem IsOracleComputableOn.rpow {f : ℝ → ℝ} {S : Set ℝ} {ν : ℝ} (hf : IsOracleComputableOn f S)
    (hpos : ∀ x ∈ S, 0 < f x) (hν : IsOracleComputableReal ν) :
    IsOracleComputableOn (fun x ↦ f x ^ ν) S := by
  obtain ⟨c, hc⟩ := ((hf.log hpos).mul (isOracleComputableOn_const hν S)).exp
  refine ⟨c, fun x hx ↦ ?_⟩; dsimp only; rw [Real.rpow_def_of_pos (hpos x hx)]; exact hc x hx
/-- `fun x ↦ x ^ ν` is uniformly oracle-computable on `Set.Ioi 0` for any oracle-computable `ν`. -/
theorem isOracleComputableOn_rpow_Ioi {ν : ℝ} (hν : IsOracleComputableReal ν) :
    IsOracleComputableOn (fun x ↦ x ^ ν) (Set.Ioi 0) :=
  (isOracleComputableOn_id (Set.Ioi 0)).rpow (fun _ hx ↦ hx) hν
/-- Positive pointwise oracle-computable functions are closed under `rpow` by computable `ν`. -/
theorem IsOracleComputableAt.rpow {f : ℝ → ℝ} {x ν : ℝ} (hf : IsOracleComputableAt f x)
    (hpos : 0 < f x) (hν : IsOracleComputableReal ν) :
    IsOracleComputableAt (fun y ↦ f y ^ ν) x :=
  at_of_on (fun hf' ↦ hf'.rpow (fun _ hy ↦ hy.symm ▸ hpos) hν) hf
/-- Real integer floor `fun x ↦ (⌊x⌋ : ℝ)` is uniformly oracle-computable away from `ℤ`. -/
theorem isOracleComputableOn_intFloor_compl :
    IsOracleComputableOn (fun x ↦ (⌊x⌋ : ℝ)) {x : ℝ | ∀ k : ℤ, x ≠ k} := by
  have hsub := (isOracleComputableOn_id {x : ℝ | ∀ k : ℤ, x ≠ k}).sub
    (isOracleComputableOn_iff_isComputableMap_cauchyRepReal (S := {x : ℝ | ∀ k : ℤ, x ≠ k}).mpr
      isComputableMap_fract)
  have heq : (fun x : ℝ ↦ id x - Int.fract x) = fun x ↦ (⌊x⌋ : ℝ) :=
    funext fun x ↦ by dsimp only [id]; linarith [Int.floor_add_fract x]
  rwa [heq] at hsub
/-- Pointwise oracle computability of `fun y ↦ (⌊y⌋ : ℝ)` when `∀ k : ℤ, x ≠ k`. -/
theorem isOracleComputableAt_intFloor_compl {x : ℝ} (hx : ∀ k : ℤ, x ≠ k) :
    IsOracleComputableAt (fun y ↦ (⌊y⌋ : ℝ)) x :=
  isOracleComputableOn_intFloor_compl.isOracleComputableAt hx
/-- `fun x ↦ Int.fract (1 / x)` is uniformly oracle-computable on `{x | ∃ k : ℤ, 1 / x = k}ᶜ`. -/
theorem isOracleComputableOn_fract_one_div :
    IsOracleComputableOn (fun x ↦ Int.fract (1 / x)) {x : ℝ | ∃ k : ℤ, 1 / x = k}ᶜ := by
  have hrec : IsOracleComputableOn (fun x ↦ 1 / x) {x : ℝ | ∃ k : ℤ, 1 / x = k}ᶜ :=
    (isOracleComputableOn_const isOracleComputableReal_one _).div (isOracleComputableOn_id _)
      fun x hx h0 ↦ hx ⟨0, by simp [h0]⟩
  exact (isOracleComputableOn_iff_isComputableMap_cauchyRepReal (S := {x : ℝ | ∀ k : ℤ, x ≠ k}).mpr
    isComputableMap_fract).comp hrec fun x hx k hk ↦ hx ⟨k, hk⟩
/-- Pointwise oracle computability of `fun x ↦ Int.fract (1 / x)` when `∀ k : ℤ, 1 / x ≠ k`. -/
theorem isOracleComputableAt_fract_one_div {x : ℝ} (hx : ∀ k : ℤ, 1 / x ≠ k) :
    IsOracleComputableAt (fun y ↦ Int.fract (1 / y)) x :=
  isOracleComputableOn_fract_one_div.isOracleComputableAt fun ⟨k, hk⟩ ↦ hx k hk
/-- Positive non-vacuity witness for `IsOracleComputableReal`. -/
theorem exists_isOracleComputableReal : ∃ x : ℝ, IsOracleComputableReal x :=
  ⟨0, isOracleComputableReal_zero⟩
/-- Negative non-tautology witness for `IsOracleComputableReal`. -/
theorem exists_not_isOracleComputableReal : ∃ x : ℝ, ¬ IsOracleComputableReal x :=
  let ⟨x, hx⟩ := exists_not_isComputablePoint_cauchyRepReal
  ⟨x, fun h ↦ hx (isOracleComputableReal_iff_isComputablePoint_cauchyRepReal.mp h)⟩
/-- Positive non-vacuity witness for `IsOracleComputableAt`. -/
theorem exists_isOracleComputableAt : ∃ (f : ℝ → ℝ) (x : ℝ), IsOracleComputableAt f x :=
  ⟨id, 0, isOracleComputableAt_id 0⟩
/-- Negative non-tautology witness for `IsOracleComputableAt`. -/
theorem exists_not_isOracleComputableAt : ∃ (f : ℝ → ℝ) (x : ℝ), ¬ IsOracleComputableAt f x :=
  let ⟨y, hy⟩ := exists_not_isOracleComputableReal
  ⟨fun _ ↦ y, 0, fun hf ↦ hy (hf.isOracleComputableReal_apply isOracleComputableReal_zero)⟩
/-- Positive non-vacuity witness for `IsOracleComputableOn`. -/
theorem exists_isOracleComputableOn : ∃ (f : ℝ → ℝ) (S : Set ℝ), IsOracleComputableOn f S :=
  ⟨id, Set.univ, isOracleComputableOn_id Set.univ⟩
/-- Negative non-tautology witness: the indicator of `{0}` is not uniformly oracle-computable. -/
theorem exists_not_isOracleComputableOn :
    ∃ (f : ℝ → ℝ) (S : Set ℝ), S.Nonempty ∧ ¬ IsOracleComputableOn f S := by
  refine ⟨fun x ↦ if x = 0 then 1 else 0, Set.univ, Set.univ_nonempty, fun hf ↦ ?_⟩
  obtain ⟨δ, hδ, hlt⟩ := Metric.continuousOn_iff.mp hf.continuousOn 0 trivial (1 / 2) (by norm_num)
  have h := hlt (δ / 2) trivial (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
  simp [Real.dist_eq, (half_pos hδ).ne'] at h; linarith

end ClosureAndWitnesses

end Computability
