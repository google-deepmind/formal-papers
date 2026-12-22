/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Real.RadixDiagonal
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Radix Block Grouping, Prefix Cylinders, and Lebesgue Cylinder Measures

This module develops the finite-block encoding, digit-grouping identities, and Lebesgue measure
formulas for prefix cylinders in base-`r` positional expansions on `[0, 1)`:

1. **Big-endian block encoding (`Fin`)**: `Fin.radixBlockToNat` evaluates length-`k` digit tuples
   `w : Fin k → Fin r` in big-endian base-`r` order, yielding an explicit bijection
   `Fin.radixBlockEquiv r k : (Fin k → Fin r) ≃ Fin (r ^ k)` for `[NeZero r]`, together with the
   exact binomial cardinality formula `Fin.card_filter_count_eq` for length-`n` words with `p`
   occurrences of a digit `b`.
2. **Block grouping and shifted greedy digits (`Real`)**: `Real.blockDigits` groups base-`r`
   streams into base-`r ^ k` digits, preserving `Real.ofDigits` (`Real.ofDigits_blockDigits`) and
   `Real.IsProperDigits` (`Real.IsProperDigits.blockDigits`) and identifying the base-`r ^ k` greedy
   digits of `Int.fract ((r : ℝ) ^ m * α)` with shifted `k`-blocks of `digits (Int.fract α) r`
   (`Real.digits_fract_pow_mul`, `Real.digits_fract_pow_mul_pow`).
3. **Radix prefix cylinders and Lebesgue measures (`Real`)**: `Real.radixCylinder` isolates the
   `r`-adic half-open subinterval
   `[Fin.radixBlockToNat w / r ^ n, (Fin.radixBlockToNat w + 1) / r ^ n)`
   (`Real.radixCylinder_eq_Ico`), establishing Borel measurability, pairwise disjointness, partition
   of `[0, 1)`, cylinder measure `r⁻ⁿ`, and the exact binomial Lebesgue measure
   `Real.volume_Ico_digit_count_eq` of digit-count level sets.

## Main declarations

* `Fin.radixBlockToNat`, `Fin.radixBlockToNat_lt`, `Fin.radixBlockToNat_injective`,
  `Fin.radixBlockEquiv`, `Fin.card_filter_count_eq`.
* `Real.blockDigits`, `Real.blockDigits_shift`, `Real.ofDigits_blockDigits`,
  `Real.IsProperDigits.blockDigits`, `Real.digits_fract_pow_mul`, `Real.digits_fract_pow_mul_pow`.
* `Real.radixCylinder`, `Real.radixCylinder_eq_Ico`, `Real.measurableSet_radixCylinder`,
  `Real.pairwiseDisjoint_radixCylinder`, `Real.iUnion_radixCylinder_eq_Ico`,
  `Real.volume_radixCylinder`, `Real.measurableSet_Ico_digit_count_eq`,
  `Real.volume_Ico_digit_count_eq`.

## References

* Edmund Weitz, *Hausdorff's forgotten proof that almost all numbers are normal*,
  arXiv:2102.00493 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Fin

section BlockEncoding

/-- Big-endian base-`r` natural-number evaluation of a length-`k` digit word `w : Fin k → Fin r`:
`∑ i : Fin k, (w i : ℕ) * r ^ (k - 1 - (i : ℕ))`. -/
def radixBlockToNat {r k : ℕ} (w : Fin k → Fin r) : ℕ :=
  ∑ i : Fin k, (w i : ℕ) * r ^ (k - 1 - (i : ℕ))

/-- Definitional expansion of `Fin.radixBlockToNat`. -/
theorem radixBlockToNat_def {r k : ℕ} (w : Fin k → Fin r) :
    radixBlockToNat w = ∑ i : Fin k, (w i : ℕ) * r ^ (k - 1 - (i : ℕ)) :=
  rfl

/-- Big-endian evaluation of the empty digit word is `0`. -/
@[simp, grind =]
theorem radixBlockToNat_zero {r : ℕ} (w : Fin 0 → Fin r) : radixBlockToNat w = 0 := by
  simp [radixBlockToNat_def]

/-- Right-append step recurrence for `Fin.radixBlockToNat`: splitting off `w (Fin.last k)`
yields `r * radixBlockToNat (fun i : Fin k ↦ w i.castSucc) + (w (Fin.last k) : ℕ)`. -/
theorem radixBlockToNat_succ {r k : ℕ} (w : Fin (k + 1) → Fin r) :
    radixBlockToNat w =
      r * radixBlockToNat (fun i : Fin k ↦ w i.castSucc) + (w (Fin.last k) : ℕ) := by
  rw [radixBlockToNat_def, radixBlockToNat_def, Fin.sum_univ_castSucc, Finset.mul_sum]
  simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, Fin.val_castSucc]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hk : (i : ℕ) < k := i.isLt
  rw [show k - (i : ℕ) = (k - 1 - (i : ℕ)) + 1 by omega, pow_succ]
  ring

/-- Left-cons step recurrence for `Fin.radixBlockToNat`: splitting off the leading digit `w 0`
yields `(w 0 : ℕ) * r ^ k + radixBlockToNat (fun i : Fin k ↦ w i.succ)`. -/
theorem radixBlockToNat_succ_zero {r k : ℕ} (w : Fin (k + 1) → Fin r) :
    radixBlockToNat w = (w 0 : ℕ) * r ^ k + radixBlockToNat (fun i : Fin k ↦ w i.succ) := by
  rw [radixBlockToNat_def, radixBlockToNat_def, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.val_succ]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show k - ((i : ℕ) + 1) = k - 1 - (i : ℕ) by omega]

/-- The big-endian evaluation of any `w : Fin k → Fin r` is strictly less than `r ^ k`. -/
theorem radixBlockToNat_lt {r k : ℕ} (w : Fin k → Fin r) :
    radixBlockToNat w < r ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [radixBlockToNat_succ, pow_succ']
    have hp : radixBlockToNat (fun i : Fin k ↦ w i.castSucc) + 1 ≤ r ^ k := ih _
    have hd : (w (Fin.last k) : ℕ) < r := (w (Fin.last k)).isLt
    have hmul : r * (radixBlockToNat (fun i : Fin k ↦ w i.castSucc) + 1) ≤ r * r ^ k :=
      Nat.mul_le_mul_left r hp
    nlinarith

/-- Big-endian evaluation `Fin.radixBlockToNat` is injective on `Fin k → Fin r`. -/
theorem radixBlockToNat_injective {r k : ℕ} :
    Function.Injective (radixBlockToNat (r := r) (k := k)) := by
  induction k with
  | zero =>
    intro w₁ w₂ _
    ext i
    exact Fin.elim0 i
  | succ k ih =>
    intro w₁ w₂ h
    have hr : 0 < r := Fin.pos (w₁ 0)
    rw [radixBlockToNat_succ, radixBlockToNat_succ] at h
    have hlast : (w₁ (Fin.last k) : ℕ) = (w₂ (Fin.last k) : ℕ) := by
      have hmod := congrArg (· % r) h
      rwa [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (w₁ (Fin.last k)).isLt,
        Nat.mod_eq_of_lt (w₂ (Fin.last k)).isLt] at hmod
    have hpref : radixBlockToNat (fun i : Fin k ↦ w₁ i.castSucc) =
        radixBlockToNat (fun i : Fin k ↦ w₂ i.castSucc) :=
      Nat.eq_of_mul_eq_mul_left hr (by omega)
    have hcast : ∀ i : Fin k, w₁ i.castSucc = w₂ i.castSucc := congrFun (ih hpref)
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · exact hlast
    · exact congrArg Fin.val (hcast j)

private lemma radixBlockToNat_decode_eq {r : ℕ} [NeZero r] :
    ∀ (k m : ℕ), m < r ^ k →
      radixBlockToNat (fun i : Fin k ↦
        (⟨m / r ^ (k - 1 - (i : ℕ)) % r, Nat.mod_lt _ (NeZero.pos r)⟩ : Fin r)) = m
  | 0, m, hm => by simp at hm; simp [hm]
  | k + 1, m, hm => by
    have hr : 0 < r := NeZero.pos r
    rw [radixBlockToNat_succ]
    have hq : m / r < r ^ k := by
      rw [Nat.div_lt_iff_lt_mul hr]
      simpa [pow_succ] using hm
    have hpref : (fun i : Fin k ↦
        (⟨m / r ^ (k - (i : ℕ)) % r, Nat.mod_lt _ hr⟩ : Fin r)) =
        (fun i : Fin k ↦
          (⟨(m / r) / r ^ (k - 1 - (i : ℕ)) % r, Nat.mod_lt _ hr⟩ : Fin r)) := by
      ext i
      have hi : (i : ℕ) < k := i.isLt
      rw [show k - (i : ℕ) = 1 + (k - 1 - (i : ℕ)) by omega, pow_add, pow_one,
        Nat.div_div_eq_div_mul]
    have hih := radixBlockToNat_decode_eq k (m / r) hq
    have hcast : radixBlockToNat (fun i : Fin k ↦
        (⟨m / r ^ (k - (i.castSucc : ℕ)) % r, Nat.mod_lt _ hr⟩ : Fin r)) = m / r := by
      simpa only [Fin.val_castSucc, hpref] using hih
    simp only [Nat.add_sub_cancel, Fin.val_last, Nat.sub_self, pow_zero, Nat.div_one]
    rw [hcast, Nat.div_add_mod]

/-- Canonical big-endian bijection `(Fin k → Fin r) ≃ Fin (r ^ k)` for `[NeZero r]`. -/
def radixBlockEquiv (r : ℕ) [NeZero r] (k : ℕ) : (Fin k → Fin r) ≃ Fin (r ^ k) where
  toFun w := ⟨radixBlockToNat w, radixBlockToNat_lt w⟩
  invFun m i := ⟨(m : ℕ) / r ^ (k - 1 - (i : ℕ)) % r, Nat.mod_lt _ (NeZero.pos r)⟩
  left_inv w := by
    apply radixBlockToNat_injective
    exact radixBlockToNat_decode_eq k (radixBlockToNat w) (radixBlockToNat_lt w)
  right_inv m := by
    apply Fin.ext
    exact radixBlockToNat_decode_eq k (m : ℕ) m.isLt

/-- Definitional expansion of `Fin.radixBlockEquiv`. -/
theorem radixBlockEquiv_def (r : ℕ) [NeZero r] (k : ℕ) :
    radixBlockEquiv r k =
      { toFun := fun w ↦ ⟨radixBlockToNat w, radixBlockToNat_lt w⟩
        invFun := fun m i ↦ ⟨(m : ℕ) / r ^ (k - 1 - (i : ℕ)) % r, Nat.mod_lt _ (NeZero.pos r)⟩
        left_inv := (radixBlockEquiv r k).left_inv
        right_inv := (radixBlockEquiv r k).right_inv } :=
  rfl

/-- Forward application of `Fin.radixBlockEquiv`. -/
theorem radixBlockEquiv_apply (r : ℕ) [NeZero r] (k : ℕ) (w : Fin k → Fin r) :
    radixBlockEquiv r k w = ⟨radixBlockToNat w, radixBlockToNat_lt w⟩ :=
  rfl

/-- Natural-number value of `Fin.radixBlockEquiv r k w`. -/
@[simp, grind =]
theorem val_radixBlockEquiv_apply (r : ℕ) [NeZero r] (k : ℕ) (w : Fin k → Fin r) :
    (radixBlockEquiv r k w : ℕ) = radixBlockToNat w :=
  rfl

/-- Inverse coordinate evaluation for `(Fin.radixBlockEquiv r k).symm`: the `i`-th digit of `m` is
`(m : ℕ) / r ^ (k - 1 - (i : ℕ)) % r`. -/
@[simp, grind =]
theorem radixBlockEquiv_symm_apply (r : ℕ) [NeZero r] (k : ℕ) (m : Fin (r ^ k)) (i : Fin k) :
    ((radixBlockEquiv r k).symm m i : ℕ) = (m : ℕ) / r ^ (k - 1 - (i : ℕ)) % r :=
  rfl

private def consWordEquiv (r n : ℕ) :
    (Fin (n + 1) → Fin r) ≃ Fin r × (Fin n → Fin r) where
  toFun w := (w 0, fun i ↦ w i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv w := by
    ext i
    refine Fin.cases rfl (fun _ ↦ rfl) i
  right_inv p := by
    ext
    · rfl
    · simp

private lemma card_filter_count_eq_mul_pow {r : ℕ} (b : Fin r) :
    ∀ (n p : ℕ),
      (Finset.univ.filter (fun w : Fin n → Fin r ↦
        (Finset.univ.filter (fun i : Fin n ↦ w i = b)).card = p)).card * (r - 1) ^ p =
        n.choose p * (r - 1) ^ n
  | 0, 0 => by simp
  | 0, p + 1 => by
    simp
  | n + 1, p => by
    let cnt : ∀ m : ℕ, (Fin m → Fin r) → ℕ := fun m w ↦
      (Finset.univ.filter (fun i : Fin m ↦ w i = b)).card
    let S₀ : Finset (Fin n → Fin r) := Finset.univ.filter (fun w' ↦ cnt n w' + 1 = p)
    let S₁ : Finset (Fin n → Fin r) := Finset.univ.filter (fun w' ↦ cnt n w' = p)
    have hcnt : ∀ w : Fin (n + 1) → Fin r,
        cnt (n + 1) w = (if w 0 = b then 1 else 0) + cnt n (fun i ↦ w i.succ) := fun w ↦ by
      simp only [cnt, Finset.card_filter, Fin.sum_univ_succ]
    have himg : (Finset.univ.filter (fun w : Fin (n + 1) → Fin r ↦ cnt (n + 1) w = p)).map
        (consWordEquiv r n).toEmbedding =
        ({b} ×ˢ S₀) ∪ ((Finset.univ.erase b) ×ˢ S₁) := by
      ext ⟨d, w'⟩
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply, Finset.mem_union, Finset.mem_product, Finset.mem_singleton,
        Finset.mem_erase, S₀, S₁]
      constructor
      · rintro ⟨w, hw, hdw⟩
        have hd : w 0 = d := congrArg Prod.fst hdw
        have hw' : (fun i : Fin n ↦ w i.succ) = w' := congrArg Prod.snd hdw
        rw [hcnt w, hd, hw'] at hw
        by_cases hdb : d = b
        · left; refine ⟨hdb, ?_⟩; simpa [hdb, add_comm] using hw
        · right; refine ⟨⟨hdb, trivial⟩, ?_⟩; simpa [hdb] using hw
      · rintro (⟨rfl, hw'⟩ | ⟨⟨hdb, _⟩, hw'⟩)
        · refine ⟨Fin.cons d w', ?_, Prod.ext rfl (by ext i; rfl)⟩
          rw [hcnt]; simpa [add_comm] using hw'
        · refine ⟨Fin.cons d w', ?_, Prod.ext rfl (by ext i; rfl)⟩
          rw [hcnt]; simpa [hdb] using hw'
    have hdisj : Disjoint ({b} ×ˢ S₀) ((Finset.univ.erase b) ×ˢ S₁) := by
      rw [Finset.disjoint_left]
      rintro ⟨d, w'⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_erase] at h1 h2
      exact h2.1.1 h1.1
    have hcard_eq : (Finset.univ.filter (fun w : Fin (n + 1) → Fin r ↦ cnt (n + 1) w = p)).card =
        S₀.card + (r - 1) * S₁.card := by
      rw [← Finset.card_map (consWordEquiv r n).toEmbedding, himg,
        Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
        Finset.card_singleton, one_mul, Finset.card_erase_of_mem (Finset.mem_univ b),
        Finset.card_univ, Fintype.card_fin]
    cases p with
    | zero =>
      have hS₀ : S₀ = ∅ := by
        ext w'
        simp [S₀]
      rw [hcard_eq, hS₀, Finset.card_empty, zero_add, pow_zero, mul_one]
      have hih := card_filter_count_eq_mul_pow b n 0
      simp only [S₁, cnt]
      simp only [pow_zero, mul_one, Nat.choose_zero_right, one_mul] at hih
      rw [mul_comm (r - 1), hih, Nat.choose_zero_right, one_mul, pow_succ', mul_comm]
    | succ q =>
      have hS₀ : S₀ = Finset.univ.filter (fun w' : Fin n → Fin r ↦ cnt n w' = q) := by
        ext w'
        simp [S₀]
      rw [hcard_eq, hS₀]
      have hih0 := card_filter_count_eq_mul_pow b n q
      have hih1 := card_filter_count_eq_mul_pow b n (q + 1)
      change S₀.card * (r - 1) ^ q = n.choose q * (r - 1) ^ n at hih0
      change S₁.card * (r - 1) ^ (q + 1) = n.choose (q + 1) * (r - 1) ^ n at hih1
      calc
        (S₀.card + (r - 1) * S₁.card) * (r - 1) ^ (q + 1)
          = (S₀.card * (r - 1) ^ q) * (r - 1) + (S₁.card * (r - 1) ^ (q + 1)) * (r - 1) := by
              rw [pow_succ]; ring
        _ = (n.choose q * (r - 1) ^ n) * (r - 1) +
              (n.choose (q + 1) * (r - 1) ^ n) * (r - 1) := by rw [hih0, hih1]
        _ = (n.choose q + n.choose (q + 1)) * (r - 1) ^ (n + 1) := by
              rw [pow_succ']; ring
        _ = (n + 1).choose (q + 1) * (r - 1) ^ (n + 1) := by rw [Nat.choose_succ_succ']

/-- Exact binomial count of length-`n` words over `Fin r` (`1 < r`) containing digit `b`
precisely `p` times: `n.choose p * (r - 1) ^ (n - p)`. -/
theorem card_filter_count_eq {r : ℕ} (hr : 1 < r) (b : Fin r) (n p : ℕ) :
    (Finset.univ.filter (fun w : Fin n → Fin r ↦
      (Finset.univ.filter (fun i : Fin n ↦ w i = b)).card = p)).card =
      n.choose p * (r - 1) ^ (n - p) := by
  have hpos : 0 < (r - 1) ^ p := Nat.pow_pos (Nat.sub_pos_of_lt hr)
  have hmul := card_filter_count_eq_mul_pow b n p
  by_cases hpn : p ≤ n
  · refine Nat.eq_of_mul_eq_mul_right hpos ?_
    calc
      (Finset.univ.filter (fun w : Fin n → Fin r ↦
          (Finset.univ.filter (fun i : Fin n ↦ w i = b)).card = p)).card * (r - 1) ^ p
        = n.choose p * (r - 1) ^ n := hmul
      _ = n.choose p * ((r - 1) ^ (n - p) * (r - 1) ^ p) := by
          rw [← pow_add, Nat.sub_add_cancel hpn]
      _ = n.choose p * (r - 1) ^ (n - p) * (r - 1) ^ p := by ring
  · have hlt : n < p := Nat.lt_of_not_ge hpn
    rw [Nat.choose_eq_zero_of_lt hlt, zero_mul] at hmul ⊢
    exact (Nat.mul_eq_zero.mp hmul).resolve_right hpos.ne'

end BlockEncoding

end Fin

namespace Real

section BlockDigits

/-- Groups a base-`r` digit sequence `a : ℕ → Fin r` into consecutive `k`-digit blocks encoded as
a base-`r ^ k` digit sequence `ℕ → Fin (r ^ k)`. -/
def blockDigits {r : ℕ} [NeZero r] (k : ℕ) (a : ℕ → Fin r) : ℕ → Fin (r ^ k) :=
  fun j ↦ Fin.radixBlockEquiv r k (fun t : Fin k ↦ a (j * k + (t : ℕ)))

/-- Definitional expansion of `Real.blockDigits`. -/
theorem blockDigits_def {r : ℕ} [NeZero r] (k : ℕ) (a : ℕ → Fin r) :
    blockDigits k a = fun j ↦ Fin.radixBlockEquiv r k (fun t : Fin k ↦ a (j * k + (t : ℕ))) :=
  rfl

/-- Pointwise evaluation of `Real.blockDigits`. -/
@[simp, grind =]
theorem blockDigits_apply {r : ℕ} [NeZero r] (k : ℕ) (a : ℕ → Fin r) (j : ℕ) :
    blockDigits k a j = Fin.radixBlockEquiv r k (fun t : Fin k ↦ a (j * k + (t : ℕ))) :=
  rfl

/-- Natural-number value of the `j`-th grouped digit `blockDigits k a j`. -/
@[simp, grind =]
theorem val_blockDigits_apply {r : ℕ} [NeZero r] (k : ℕ) (a : ℕ → Fin r) (j : ℕ) :
    (blockDigits k a j : ℕ) = Fin.radixBlockToNat (fun t : Fin k ↦ a (j * k + (t : ℕ))) :=
  rfl

/-- Shifting a base-`r` digit sequence by a block multiple `m * k` shifts its `k`-block grouping by
`m`. -/
theorem blockDigits_shift {r : ℕ} [NeZero r] (k m : ℕ) (a : ℕ → Fin r) :
    blockDigits k (fun i ↦ a (i + m * k)) = fun j ↦ blockDigits k a (j + m) := by
  ext j
  simp only [val_blockDigits_apply]
  congr 1
  ext t
  rw [show j * k + (t : ℕ) + m * k = (j + m) * k + (t : ℕ) by ring]

private lemma ofDigitsTerm_blockDigits_eq {r k : ℕ} [NeZero r] (a : ℕ → Fin r) (j : ℕ) :
    ofDigitsTerm (blockDigits k a) j = ∑ t : Fin k, ofDigitsTerm a (j * k + (t : ℕ)) := by
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  simp only [ofDigitsTerm, val_blockDigits_apply, Fin.radixBlockToNat_def, Nat.cast_sum,
    Nat.cast_mul, Nat.cast_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have ht : (t : ℕ) < k := t.isLt
  have hexp : k * (j + 1) = (k - 1 - (t : ℕ)) + (j * k + (t : ℕ) + 1) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm k j]
    omega
  rw [mul_assoc, ← pow_mul, hexp, pow_add]
  field_simp [hr_ne]

private lemma sum_ofDigitsTerm_blockDigits {r k : ℕ} [NeZero r] (a : ℕ → Fin r) (N : ℕ) :
    ∑ j ∈ Finset.range N, ofDigitsTerm (blockDigits k a) j =
      ∑ i ∈ Finset.range (N * k), ofDigitsTerm a i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, ofDigitsTerm_blockDigits_eq,
      Fin.sum_univ_eq_sum_range (fun t ↦ ofDigitsTerm a (N * k + t)),
      Nat.succ_mul, Finset.sum_range_add]

/-- For `r > 1` and `k > 0`, grouping a digit sequence into `k`-blocks preserves the radix series
evaluation: `ofDigits (blockDigits k a) = ofDigits a`. -/
theorem ofDigits_blockDigits {r k : ℕ} [NeZero r] (hr : 1 < r) (hk : 0 < k) (a : ℕ → Fin r) :
    ofDigits (blockDigits k a) = ofDigits a := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (NeZero.pos r)
  have hinv_lt : (r : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hr)
  have hbound : ∀ N : ℕ, |ofDigits (blockDigits k a) - ofDigits a| ≤ ((r : ℝ)⁻¹) ^ N := fun N ↦ by
    have h1 := ofDigits_eq_sum_add_ofDigits (blockDigits k a) N
    have h2 := ofDigits_eq_sum_add_ofDigits a (N * k)
    rw [sum_ofDigitsTerm_blockDigits] at h1
    set S := ∑ i ∈ Finset.range (N * k), ofDigitsTerm a i
    have hrem1 : 0 ≤ (((r ^ k : ℕ) : ℝ) ^ N)⁻¹ *
        ofDigits (fun j ↦ blockDigits k a (j + N)) :=
      mul_nonneg (by positivity) (ofDigits_nonneg _)
    have hrem1' : (((r ^ k : ℕ) : ℝ) ^ N)⁻¹ * ofDigits (fun j ↦ blockDigits k a (j + N)) ≤
        ((r : ℝ)⁻¹) ^ N := by
      calc
        (((r ^ k : ℕ) : ℝ) ^ N)⁻¹ * ofDigits (fun j ↦ blockDigits k a (j + N))
          ≤ (((r ^ k : ℕ) : ℝ) ^ N)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left (ofDigits_le_one _) (by positivity)
        _ = ((r : ℝ)⁻¹) ^ (k * N) := by rw [mul_one, Nat.cast_pow, ← pow_mul, inv_pow]
        _ ≤ ((r : ℝ)⁻¹) ^ N :=
          pow_le_pow_of_le_one (by positivity) hinv_lt.le (Nat.le_mul_of_pos_left N hk)
    have hrem2 : 0 ≤ ((r : ℝ) ^ (N * k))⁻¹ * ofDigits (fun i ↦ a (i + N * k)) :=
      mul_nonneg (by positivity) (ofDigits_nonneg _)
    have hrem2' : ((r : ℝ) ^ (N * k))⁻¹ * ofDigits (fun i ↦ a (i + N * k)) ≤ ((r : ℝ)⁻¹) ^ N := by
      calc
        ((r : ℝ) ^ (N * k))⁻¹ * ofDigits (fun i ↦ a (i + N * k))
          ≤ ((r : ℝ) ^ (N * k))⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left (ofDigits_le_one _) (by positivity)
        _ = ((r : ℝ)⁻¹) ^ (N * k) := by rw [mul_one, inv_pow]
        _ ≤ ((r : ℝ)⁻¹) ^ N :=
          pow_le_pow_of_le_one (by positivity) hinv_lt.le (Nat.le_mul_of_pos_right N hk)
    rw [abs_le]
    constructor <;> linarith
  have htend : Filter.Tendsto (fun N : ℕ ↦ ((r : ℝ)⁻¹) ^ N) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hinv_lt
  have hle0 : |ofDigits (blockDigits k a) - ofDigits a| ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds htend hbound
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

/-- For `r > 1` and `k > 0`, grouping a proper base-`r` digit sequence into `k`-blocks yields a
proper base-`r ^ k` digit sequence. -/
theorem IsProperDigits.blockDigits {r k : ℕ} [NeZero r] (hr : 1 < r) (hk : 0 < k)
    {a : ℕ → Fin r} (ha : IsProperDigits a) : IsProperDigits (Real.blockDigits k a) := by
  by_contra himp
  obtain ⟨N, hN⟩ := not_isProperDigits_iff.mp himp
  have hrk : 1 < r ^ k := Nat.one_lt_pow hk.ne' hr
  have h1 : ofDigits (fun j ↦ Real.blockDigits k a (j + N)) = 1 :=
    (ofDigits_eq_one_iff hrk).mpr fun j ↦ hN (j + N) (Nat.le_add_left N j)
  rw [← blockDigits_shift k N a, ofDigits_blockDigits hr hk] at h1
  have hlt : ofDigits (fun i ↦ a (i + N * k)) < 1 :=
    ((isProperDigits_shift_iff.mpr ha).ofDigits_mem_Ico hr).2
  linarith

/-- Shifting by `r ^ m` before taking the fractional part shifts greedy base-`r` digits by `m`:
`digits (Int.fract ((r : ℝ) ^ m * α)) r i = digits (Int.fract α) r (i + m)`. -/
theorem digits_fract_pow_mul {r : ℕ} [NeZero r] (hr : 1 < r) (α : ℝ) (m i : ℕ) :
    digits (Int.fract ((r : ℝ) ^ m * α)) r i = digits (Int.fract α) r (i + m) := by
  have hfract : Int.fract ((r : ℝ) ^ m * α) = Int.fract ((r : ℝ) ^ m * Int.fract α) := by
    conv_lhs => rw [← Int.floor_add_fract α, mul_add]
    have hint : (r : ℝ) ^ m * (⌊α⌋ : ℝ) = (((r : ℤ) ^ m * ⌊α⌋ : ℤ) : ℝ) := by push_cast; ring
    rw [hint, Int.fract_intCast_add]
  rw [hfract]
  exact (digits_add hr ⟨Int.fract_nonneg α, Int.fract_lt_one α⟩ i m).symm

/-- For `r > 1` and `k > 0`, the `j`-th greedy base-`r ^ k` digit of `Int.fract ((r : ℝ) ^ m * α)`
is the big-endian encoding of the `k`-block of `digits (Int.fract α) r` starting at `j * k + m`. -/
theorem digits_fract_pow_mul_pow {r k : ℕ} [NeZero r] (hr : 1 < r) (hk : 0 < k) (α : ℝ)
    (m j : ℕ) :
    digits (Int.fract ((r : ℝ) ^ m * α)) (r ^ k) j =
      Fin.radixBlockEquiv r k (fun t : Fin k ↦ digits (Int.fract α) r (j * k + m + (t : ℕ))) := by
  set x : ℝ := Int.fract ((r : ℝ) ^ m * α)
  have hx : x ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hprop_x : IsProperDigits (digits x r) := isProperDigits_digits hr hx
  have hprop_blk : IsProperDigits (blockDigits k (digits x r)) := hprop_x.blockDigits hr hk
  have hof_blk : ofDigits (blockDigits k (digits x r)) = x := by
    rw [ofDigits_blockDigits hr hk, ofDigits_digits hr hx]
  have hdig : digits x (r ^ k) = blockDigits k (digits x r) := by
    simpa only [hof_blk] using
      digits_ofDigits_of_isProperDigits (Nat.one_lt_pow hk.ne' hr) hprop_blk
  have hj := congrFun hdig j
  rw [hj, blockDigits_apply]
  congr 1
  ext t
  rw [digits_fract_pow_mul hr α m (j * k + (t : ℕ)), Nat.add_right_comm]

end BlockDigits

section Cylinders

/-- The base-`r` prefix cylinder of all `α ∈ [0, 1)` whose first `n` greedy base-`r` digits match
`w : Fin n → Fin r`. -/
def radixCylinder (r : ℕ) [NeZero r] {n : ℕ} (w : Fin n → Fin r) : Set ℝ :=
  {α ∈ Set.Ico (0 : ℝ) 1 | ∀ i : Fin n, digits α r (i : ℕ) = w i}

/-- Definitional expansion of `Real.radixCylinder`. -/
theorem radixCylinder_def (r : ℕ) [NeZero r] {n : ℕ} (w : Fin n → Fin r) :
    radixCylinder r w = {α ∈ Set.Ico (0 : ℝ) 1 | ∀ i : Fin n, digits α r (i : ℕ) = w i} :=
  rfl

/-- Membership characterization for `Real.radixCylinder`. -/
@[simp, grind =]
theorem mem_radixCylinder_iff {r : ℕ} [NeZero r] {n : ℕ} {w : Fin n → Fin r} {α : ℝ} :
    α ∈ radixCylinder r w ↔ α ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ i : Fin n, digits α r (i : ℕ) = w i :=
  Iff.rfl

/-- Every prefix cylinder `Real.radixCylinder r w` is contained in `[0, 1)`. -/
theorem radixCylinder_subset_Ico (r : ℕ) [NeZero r] {n : ℕ} (w : Fin n → Fin r) :
    radixCylinder r w ⊆ Set.Ico (0 : ℝ) 1 := fun _ h ↦ h.1

/-- The empty-prefix cylinder `radixCylinder r w` (`n = 0`) equals `[0, 1)`. -/
@[simp]
theorem radixCylinder_zero (r : ℕ) [NeZero r] (w : Fin 0 → Fin r) :
    radixCylinder r w = Set.Ico (0 : ℝ) 1 := by
  ext α
  simp

private lemma floor_pow_mul_eq_radixBlockToNat {r : ℕ} [NeZero r] {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
    ⌊(r : ℝ) ^ n * α⌋₊ = Fin.radixBlockToNat (fun i : Fin n ↦ digits α r (i : ℕ)) := by
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have hsum := ofDigits_digits_sum_eq (b := r) hα n
  have hlhs : (r : ℝ) ^ n * ∑ i ∈ Finset.range n, ofDigitsTerm (digits α r) i =
      (Fin.radixBlockToNat (fun i : Fin n ↦ digits α r (i : ℕ)) : ℝ) := by
    rw [Finset.mul_sum, Fin.radixBlockToNat_def, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (i : ℕ) < n := i.isLt
    simp only [ofDigitsTerm, Nat.cast_pow, Nat.cast_mul]
    have hpow : (r : ℝ) ^ n = (r : ℝ) ^ (n - 1 - (i : ℕ)) * (r : ℝ) ^ ((i : ℕ) + 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow, mul_assoc, mul_left_comm ((r : ℝ) ^ ((i : ℕ) + 1)),
      mul_inv_cancel₀ (pow_ne_zero _ hr_ne), mul_one, mul_comm]
  rw [hlhs] at hsum
  exact Nat.cast_injective hsum.symm

/-- Every base-`r` prefix cylinder `Real.radixCylinder r w` equals the half-open `r`-adic interval
`[Fin.radixBlockToNat w / r ^ n, (Fin.radixBlockToNat w + 1) / r ^ n)`. -/
theorem radixCylinder_eq_Ico (r : ℕ) [NeZero r] {n : ℕ} (w : Fin n → Fin r) :
    radixCylinder r w =
      Set.Ico ((Fin.radixBlockToNat w : ℝ) / (r : ℝ) ^ n)
        (((Fin.radixBlockToNat w : ℝ) + 1) / (r : ℝ) ^ n) := by
  set m : ℕ := Fin.radixBlockToNat w
  have hm_lt : m < r ^ n := Fin.radixBlockToNat_lt w
  have hm_succ_le : m + 1 ≤ r ^ n := hm_lt
  have hP_pos : (0 : ℝ) < (r : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (NeZero.pos r)) n
  ext α
  simp only [mem_radixCylinder_iff, Set.mem_Ico]
  constructor
  · rintro ⟨hα, hw⟩
    have hfl : ⌊(r : ℝ) ^ n * α⌋₊ = m := by
      rw [floor_pow_mul_eq_radixBlockToNat hα n]
      exact congrArg Fin.radixBlockToNat (funext hw)
    have h0 : 0 ≤ (r : ℝ) ^ n * α := mul_nonneg hP_pos.le hα.1
    have hbounds := (Nat.floor_eq_iff h0).mp hfl
    rw [div_le_iff₀' hP_pos, lt_div_iff₀' hP_pos]
    exact ⟨hbounds.1, by exact_mod_cast hbounds.2⟩
  · rintro ⟨hlo, hhi⟩
    have h0_le_m : (0 : ℝ) ≤ (m : ℝ) / (r : ℝ) ^ n := by positivity
    have hm_le_one : ((m : ℝ) + 1) / (r : ℝ) ^ n ≤ 1 := by
      rw [div_le_one hP_pos]
      exact_mod_cast hm_succ_le
    have hα : α ∈ Set.Ico (0 : ℝ) 1 := ⟨h0_le_m.trans hlo, hhi.trans_le hm_le_one⟩
    have hmul_lo : (m : ℝ) ≤ (r : ℝ) ^ n * α := (div_le_iff₀' hP_pos).mp hlo
    have hmul_hi : (r : ℝ) ^ n * α < (m : ℝ) + 1 := (lt_div_iff₀' hP_pos).mp hhi
    have hfl : ⌊(r : ℝ) ^ n * α⌋₊ = m :=
      (Nat.floor_eq_iff (mul_nonneg hP_pos.le hα.1)).mpr ⟨hmul_lo, by exact_mod_cast hmul_hi⟩
    rw [floor_pow_mul_eq_radixBlockToNat hα n] at hfl
    exact ⟨hα, fun i ↦ congrFun (Fin.radixBlockToNat_injective hfl) i⟩

/-- Every base-`r` prefix cylinder is Borel measurable. -/
theorem measurableSet_radixCylinder (r : ℕ) [NeZero r] {n : ℕ} (w : Fin n → Fin r) :
    MeasurableSet (radixCylinder r w) := by
  rw [radixCylinder_eq_Ico]
  exact measurableSet_Ico

/-- Prefix cylinders of length `n` indexed by distinct words `w₁ ≠ w₂` are pairwise disjoint. -/
theorem pairwiseDisjoint_radixCylinder (r : ℕ) [NeZero r] (n : ℕ) :
    (Set.univ : Set (Fin n → Fin r)).PairwiseDisjoint (radixCylinder r) := by
  intro w₁ _ w₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro α h1 h2
  apply hne
  ext i
  exact congrArg Fin.val
    (((mem_radixCylinder_iff.mp h1).2 i).symm.trans ((mem_radixCylinder_iff.mp h2).2 i))

/-- The prefix cylinders of length `n` partition `[0, 1)`. -/
theorem iUnion_radixCylinder_eq_Ico (r : ℕ) [NeZero r] (n : ℕ) :
    (⋃ w : Fin n → Fin r, radixCylinder r w) = Set.Ico (0 : ℝ) 1 := by
  ext α
  simp only [Set.mem_iUnion, mem_radixCylinder_iff]
  exact ⟨fun ⟨_, hα, _⟩ ↦ hα, fun hα ↦ ⟨fun i ↦ digits α r (i : ℕ), hα, fun _ ↦ rfl⟩⟩

/-- The Lebesgue measure of every base-`r` prefix cylinder of length `n` is `1 / r ^ n`. -/
@[simp]
theorem volume_radixCylinder (r : ℕ) [NeZero r] {n : ℕ} (w : Fin n → Fin r) :
    MeasureTheory.volume (radixCylinder r w) = ENNReal.ofReal (1 / (r : ℝ) ^ n) := by
  rw [radixCylinder_eq_Ico, Real.volume_Ico]
  congr 1
  ring

private lemma Ico_digit_count_eq_biUnion (r : ℕ) [NeZero r] (b : Fin r) (n p : ℕ) :
    {α ∈ Set.Ico (0 : ℝ) 1 | ((Finset.range n).filter (fun i ↦ digits α r i = b)).card = p} =
      ⋃ w ∈ Finset.univ.filter (fun w : Fin n → Fin r ↦
        (Finset.univ.filter (fun i : Fin n ↦ w i = b)).card = p), radixCylinder r w := by
  have hcard : ∀ α : ℝ,
      ((Finset.range n).filter (fun i ↦ digits α r i = b)).card =
        (Finset.univ.filter (fun i : Fin n ↦ digits α r (i : ℕ) = b)).card := fun α ↦ by
    rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩]
    congr 1
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Finset.mem_range]
    exact ⟨fun ⟨hx, hdig⟩ ↦ ⟨⟨x, hx⟩, hdig, rfl⟩,
      fun ⟨i, hi, hix⟩ ↦ by subst hix; exact ⟨i.isLt, hi⟩⟩
  ext α
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_radixCylinder_iff]
  constructor
  · rintro ⟨hα, hcnt⟩
    refine ⟨fun i : Fin n ↦ digits α r (i : ℕ), ?_, hα, fun _ ↦ rfl⟩
    simpa [hcard α] using hcnt
  · rintro ⟨w, hw, hα, hdig⟩
    refine ⟨hα, ?_⟩
    rw [hcard α]
    simpa only [hdig] using hw

/-- For every `b : Fin r` and `n, p : ℕ`, the digit-count level set
`{α ∈ [0, 1) | ((Finset.range n).filter (fun i ↦ digits α r i = b)).card = p}` is Borel
measurable. -/
theorem measurableSet_Ico_digit_count_eq {r : ℕ} [NeZero r] (b : Fin r) (n p : ℕ) :
    MeasurableSet
      {α ∈ Set.Ico (0 : ℝ) 1 | ((Finset.range n).filter (fun i ↦ digits α r i = b)).card = p} := by
  rw [Ico_digit_count_eq_biUnion]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) fun w _ ↦ measurableSet_radixCylinder r w

/-- For `1 < r`, the Lebesgue measure of the digit-count level set
`{α ∈ [0, 1) | ((Finset.range n).filter (fun i ↦ digits α r i = b)).card = p}` is
`n.choose p * (r - 1) ^ (n - p) / r ^ n`. -/
theorem volume_Ico_digit_count_eq {r : ℕ} [NeZero r] (hr : 1 < r) (b : Fin r) (n p : ℕ) :
    MeasureTheory.volume
        {α ∈ Set.Ico (0 : ℝ) 1 | ((Finset.range n).filter (fun i ↦ digits α r i = b)).card = p} =
      ENNReal.ofReal ((n.choose p : ℝ) * ((r : ℝ) - 1) ^ (n - p) / (r : ℝ) ^ n) := by
  let S : Finset (Fin n → Fin r) := Finset.univ.filter (fun w : Fin n → Fin r ↦
    (Finset.univ.filter (fun i : Fin n ↦ w i = b)).card = p)
  rw [Ico_digit_count_eq_biUnion, MeasureTheory.measure_biUnion_finset
    ((pairwiseDisjoint_radixCylinder r n).subset (Set.subset_univ _))
    (fun w _ ↦ measurableSet_radixCylinder r w)]
  simp only [volume_radixCylinder, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  change (S.card : ℝ) * (1 / (r : ℝ) ^ n) = _
  rw [Fin.card_filter_count_eq hr b n p, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hr.le,
    Nat.cast_one]
  ring

end Cylinders

section Witnesses

/-- Benchmark check: big-endian decimal encoding of `![1, 4, 1]` evaluates to `141`. -/
theorem radixBlockToNat_benchmark_dec :
    Fin.radixBlockToNat (![1, 4, 1] : Fin 3 → Fin 10) = 141 := by
  decide

/-- Benchmark check: the base-`10` prefix cylinder for `![1, 4, 1]` equals
`[141 / 1000, 142 / 1000)`. -/
theorem radixCylinder_benchmark_dec :
    radixCylinder 10 (![1, 4, 1] : Fin 3 → Fin 10) =
      Set.Ico (141 / 1000 : ℝ) (142 / 1000) := by
  rw [radixCylinder_eq_Ico, radixBlockToNat_benchmark_dec]
  norm_num

/-- Benchmark check: the Lebesgue measure of `radixCylinder 10 ![1, 4, 1]` is `1 / 1000`. -/
theorem volume_radixCylinder_benchmark_dec :
    MeasureTheory.volume (radixCylinder 10 (![1, 4, 1] : Fin 3 → Fin 10)) =
      ENNReal.ofReal (1 / 1000) := by
  rw [volume_radixCylinder]
  norm_num

/-- Separation benchmark: greedy binary digits place `1 / 2` in `radixCylinder 2 ![1, 0]` and
exclude it from `radixCylinder 2 ![0, 1]`. -/
theorem half_mem_radixCylinder_binary :
    (1 / 2 : ℝ) ∈ radixCylinder 2 (![1, 0] : Fin 2 → Fin 2) ∧
      (1 / 2 : ℝ) ∉ radixCylinder 2 (![0, 1] : Fin 2 → Fin 2) := by
  have h1 : radixCylinder 2 (![1, 0] : Fin 2 → Fin 2) = Set.Ico (1 / 2 : ℝ) (3 / 4) := by
    rw [radixCylinder_eq_Ico]
    have hval : Fin.radixBlockToNat (![1, 0] : Fin 2 → Fin 2) = 2 := by decide
    rw [hval]
    norm_num
  have h2 : radixCylinder 2 (![0, 1] : Fin 2 → Fin 2) = Set.Ico (1 / 4 : ℝ) (1 / 2) := by
    rw [radixCylinder_eq_Ico]
    have hval : Fin.radixBlockToNat (![0, 1] : Fin 2 → Fin 2) = 1 := by decide
    rw [hval]
    norm_num
  rw [h1, h2]
  constructor <;> norm_num

/-- Binomial measure benchmark: in base `2` at horizon `n = 2`, the set of reals in `[0, 1)` with
exactly `1` occurrence of digit `1` has Lebesgue measure `1 / 2`. -/
theorem volume_Ico_digit_count_eq_binary_two :
    MeasureTheory.volume
        {α ∈ Set.Ico (0 : ℝ) 1 | ((Finset.range 2).filter (fun i ↦ digits α 2 i = 1)).card = 1} =
      ENNReal.ofReal (1 / 2) := by
  rw [volume_Ico_digit_count_eq one_lt_two (1 : Fin 2) 2 1]
  norm_num

end Witnesses

end Real
