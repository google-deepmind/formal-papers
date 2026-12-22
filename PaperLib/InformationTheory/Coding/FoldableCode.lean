/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.RelaxedLocalDecoder

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multilinear Extensions and Field-Agnostic Foldable Linear Codes

Under standard Lean axioms, this module develops:

1. **Multilinear extension and folding on binary hypercubes (`mleEval`, `eqVec`, `foldMsg`)**:
   explicit recursive multilinear evaluation on `Fin (2 ^ μ) → F`, indicator basis `eqVec`,
   tensor factorization along `Fin (2 ^ μ₁) × Fin (2 ^ μ₂)`, and equivalence between repeated
   message folding `foldMsgSeq` and multilinear evaluation `mleEval`.
2. **Foldable linear codes (`PaperLib.Coding.FoldableCode`)**: over fields `F` with `(2 : F) ≠ 0`,
   recursive doubling `E_{i+1}(m_L ‖ m_R) = (E_i(m_L) + t_i ⊙ E_i(m_R), E_i(m_L) - t_i ⊙ E_i(m_R))`
   of block length `c * 2 ^ i`, with the exact folding homomorphism
   `foldCode i α (encode (i + 1) m) = encode i (foldMsg α m)`.
3. **Existence & distance (`exists_good_foldableCode`, `FoldableCode.injective_encode_of_relDist`,
   `FoldableCode.le_encodingRelDist`)**: for finite `F` (`(2 : F) ≠ 0`, `600 * (μ + 1) ^ 2 ≤ |F|`),
   `c = 8 * (μ + 1)` yields `(3 / 4)`-distance codes at `i ≤ μ`; for `c ≥ 1` and general `δ`,
   distance `≥ δ` implies `δ ≤ encodingRelDist` (and injectivity when `δ > 0`).
4. **Folding proximity (`card_bad_fold_le_of_relDist`, `card_bad_fold_le`)**: for `c ≥ 1` and
   `3 * γ ≤ δ` (`γ > 0`), via correlated agreement within one-third of the minimum distance, at
   most `⌈γ * c * 2 ^ i⌉₊` challenges `α ∈ F` (`(2 : F) ≠ 0`, finite `F`) drop distance to `C_i`
   below `min (relHammingDistSet w C_{i+1}) γ` (`c * 2 ^ i / 8 + 1` when `δ = 3 / 4`).

## Main definitions

* `PaperLib.Coding.eqVec`, `PaperLib.Coding.mleEval`, `PaperLib.Coding.foldMsg`,
  `PaperLib.Coding.bitVec`: multilinear extension basis, evaluation, and folding on `Fin (2 ^ μ)`.
* `PaperLib.Coding.FoldableCode`: foldable linear code specified by nonzero `diag`.
* `PaperLib.Coding.FoldableCode.encode`, `PaperLib.Coding.FoldableCode.foldCode`: recursive linear
  encoding and level-wise folding operator.

## Main results

* `PaperLib.Coding.mleEval_succ`, `PaperLib.Coding.mleEval_bitVec`, `PaperLib.Coding.eqVec_append`,
  `PaperLib.Coding.foldMsgSeq_eq_mleEval`: multilinear evaluation and folding identities.
* `PaperLib.Coding.FoldableCode.foldCode_encode`: exact folding homomorphism.
* `PaperLib.Coding.exists_good_foldableCode`: `(3 / 4)`-distance foldable codes (`c = 8 * (μ + 1)`)
  for finite `F` with `(2 : F) ≠ 0` and `600 * (μ + 1) ^ 2 ≤ |F|`.
* `PaperLib.Coding.FoldableCode.injective_encode_of_relDist`,
  `PaperLib.Coding.FoldableCode.le_encodingRelDist`: injectivity and `δ ≤ encodingRelDist`.
* `PaperLib.Coding.card_bad_fold_le_of_relDist`, `PaperLib.Coding.card_bad_fold_le`: general and
  `(3 / 4)`-specialized one-step folding proximity preservation bounds.

## References

* H. Zeilberger, B. Chen, and B. Fisch, *BaseFold: Efficient Field-Agnostic Polynomial Commitment
  Schemes from Foldable Codes*, Advances in Cryptology – CRYPTO 2024, Springer.
* S. Ames, C. Hazay, Y. Ishai, and M. Venkitasubramaniam, *Ligero: Lightweight sublinear arguments
  without a trusted setup*, Proceedings of CCS 2017, ACM, 2087–2104,
  `doi:10.1145/3133956.3134104`.
* D. A. Spielman, *Linear-time encodable and decodable error-correcting codes*, IEEE Transactions
  on Information Theory **42**(6) (1996), 1723–1731, `doi:10.1109/18.556668`.

## Tags

coding theory, BaseFold, foldable codes, multilinear extension, proximity gaps
-/

public section

open scoped BigOperators

namespace PaperLib.Coding

universe u

/-! ### 1. Multilinear Extensions and Folding on `Fin (2 ^ μ)` -/

section Multilinear
variable {F : Type u} [CommRing F]

/-- Left half of a length-`2 ^ (μ + 1)` vector. -/
@[expose]
def splitLeft {μ : ℕ} (v : Fin (2 ^ (μ + 1)) → F) : Fin (2 ^ μ) → F :=
  fun i ↦ v ⟨i.val, by have := pow_succ 2 μ; omega⟩

/-- Right half of a length-`2 ^ (μ + 1)` vector. -/
@[expose]
def splitRight {μ : ℕ} (v : Fin (2 ^ (μ + 1)) → F) : Fin (2 ^ μ) → F :=
  fun i ↦ v ⟨2 ^ μ + i.val, by have := pow_succ 2 μ; omega⟩
omit [CommRing F] in
/-- Coordinate access on `splitLeft`. -/
theorem splitLeft_apply {μ : ℕ} (v : Fin (2 ^ (μ + 1)) → F) (i : Fin (2 ^ μ)) :
    splitLeft v i = v ⟨i.val, by have := pow_succ 2 μ; omega⟩ := rfl
omit [CommRing F] in
/-- Coordinate access on `splitRight`. -/
theorem splitRight_apply {μ : ℕ} (v : Fin (2 ^ (μ + 1)) → F) (i : Fin (2 ^ μ)) :
    splitRight v i = v ⟨2 ^ μ + i.val, by have := pow_succ 2 μ; omega⟩ := rfl
/-- Concatenate two length-`2 ^ μ` vectors into a length-`2 ^ (μ + 1)` vector. -/
@[expose] def joinHalves {μ : ℕ} (u v : Fin (2 ^ μ) → F) : Fin (2 ^ (μ + 1)) → F :=
  fun idx ↦ if h : idx.val < 2 ^ μ then u ⟨idx.val, h⟩
    else v ⟨idx.val - 2 ^ μ, by have := pow_succ 2 μ; have := idx.isLt; omega⟩
omit [CommRing F] in
@[simp] theorem joinHalves_of_lt {μ : ℕ} (u v : Fin (2 ^ μ) → F) (idx : Fin (2 ^ (μ + 1)))
    (h : idx.val < 2 ^ μ) : joinHalves u v idx = u ⟨idx.val, h⟩ := by simp [joinHalves, h]
omit [CommRing F] in
@[simp] theorem joinHalves_of_ge {μ : ℕ} (u v : Fin (2 ^ μ) → F) (idx : Fin (2 ^ (μ + 1)))
    (h : ¬ idx.val < 2 ^ μ) :
    joinHalves u v idx = v ⟨idx.val - 2 ^ μ, by have := pow_succ 2 μ; have := idx.isLt; omega⟩ := by
  simp [joinHalves, h]
omit [CommRing F] in
@[simp] theorem joinHalves_zero {μ : ℕ} [Zero F] :
    joinHalves (0 : Fin (2 ^ μ) → F) (0 : Fin (2 ^ μ) → F) = 0 := by
  funext idx; by_cases h : idx.val < 2 ^ μ <;> simp [h]
omit [CommRing F] in
@[simp]
theorem splitLeft_joinHalves {μ : ℕ} (u v : Fin (2 ^ μ) → F) :
    splitLeft (joinHalves u v) = u := by
  funext i
  simp [splitLeft, joinHalves]
omit [CommRing F] in
@[simp]
theorem splitRight_joinHalves {μ : ℕ} (u v : Fin (2 ^ μ) → F) :
    splitRight (joinHalves u v) = v := by
  funext i
  have hnot : ¬ (2 ^ μ + i.val < 2 ^ μ) := by omega
  simp [splitRight, joinHalves, hnot]
omit [CommRing F] in
@[simp]
theorem joinHalves_split {μ : ℕ} (v : Fin (2 ^ (μ + 1)) → F) :
    joinHalves (splitLeft v) (splitRight v) = v := by
  funext idx
  by_cases h : idx.val < 2 ^ μ
  · simp [joinHalves, splitLeft, h]
  · simp only [joinHalves, splitRight, h, ↓reduceDIte]
    congr 1; ext; dsimp; omega

/-- Multilinear fold of a message vector along its most significant coordinate at challenge `α`. -/
@[expose]
def foldMsg {μ : ℕ} (α : F) (v : Fin (2 ^ (μ + 1)) → F) : Fin (2 ^ μ) → F :=
  fun i ↦ (1 - α) * splitLeft v i + α * splitRight v i

/-- Coordinate evaluation of `foldMsg`. -/
theorem foldMsg_apply {μ : ℕ} (α : F) (v : Fin (2 ^ (μ + 1)) → F) (i : Fin (2 ^ μ)) :
    foldMsg α v i = (1 - α) * splitLeft v i + α * splitRight v i := rfl
@[simp] theorem foldMsg_zero {μ : ℕ} (v : Fin (2 ^ (μ + 1)) → F) :
    foldMsg (0 : F) v = splitLeft v := by funext i; simp [foldMsg]
@[simp] theorem foldMsg_one {μ : ℕ} (v : Fin (2 ^ (μ + 1)) → F) :
    foldMsg (1 : F) v = splitRight v := by funext i; simp [foldMsg]
@[simp] theorem foldMsg_add {μ : ℕ} (α : F) (u v : Fin (2 ^ (μ + 1)) → F) :
    foldMsg α (u + v) = foldMsg α u + foldMsg α v := by
  funext i; simp only [foldMsg, splitLeft, splitRight, Pi.add_apply]; ring
@[simp] theorem foldMsg_smul {μ : ℕ} (α c : F) (v : Fin (2 ^ (μ + 1)) → F) :
    foldMsg α (c • v) = c • foldMsg α v := by
  funext i; simp only [foldMsg, splitLeft, splitRight, Pi.smul_apply, smul_eq_mul]; ring
/-- Multilinear indicator basis vector `eq(z, ·) : Fin (2 ^ μ) → F` (MSB-first bit ordering). -/
@[expose] def eqVec : {μ : ℕ} → (Fin μ → F) → Fin (2 ^ μ) → F
  | 0, _, _ => 1
  | μ + 1, z, idx =>
    if h : idx.val < 2 ^ μ then (1 - z 0) * eqVec (z ∘ Fin.succ) ⟨idx.val, h⟩
    else z 0 * eqVec (z ∘ Fin.succ)
      ⟨idx.val - 2 ^ μ, by have := pow_succ 2 μ; have := idx.isLt; omega⟩
@[simp] theorem eqVec_zero (z : Fin 0 → F) (idx : Fin (2 ^ 0)) : eqVec z idx = 1 := rfl
@[simp] theorem eqVec_succ_of_lt {μ : ℕ} (z : Fin (μ + 1) → F) (idx : Fin (2 ^ (μ + 1)))
    (h : idx.val < 2 ^ μ) : eqVec z idx = (1 - z 0) * eqVec (z ∘ Fin.succ) ⟨idx.val, h⟩ := by
  simp [eqVec, h]
@[simp] theorem eqVec_succ_of_ge {μ : ℕ} (z : Fin (μ + 1) → F) (idx : Fin (2 ^ (μ + 1)))
    (h : ¬ idx.val < 2 ^ μ) : eqVec z idx = z 0 * eqVec (z ∘ Fin.succ)
      ⟨idx.val - 2 ^ μ, by have := pow_succ 2 μ; have := idx.isLt; omega⟩ := by simp [eqVec, h]
theorem eqVec_succ_eq {μ : ℕ} (z : Fin (μ + 1) → F) (idx : Fin (2 ^ (μ + 1))) :
    eqVec z idx = if h : idx.val < 2 ^ μ then (1 - z 0) * eqVec (z ∘ Fin.succ) ⟨idx.val, h⟩
      else z 0 * eqVec (z ∘ Fin.succ)
        ⟨idx.val - 2 ^ μ, by have := pow_succ 2 μ; have := idx.isLt; omega⟩ := rfl
/-- Multilinear extension evaluation `ṽ(z) = ∑ i, v i * eqVec z i`. -/
@[expose] def mleEval {μ : ℕ} (v : Fin (2 ^ μ) → F) (z : Fin μ → F) : F :=
  ∑ i : Fin (2 ^ μ), v i * eqVec z i
theorem mleEval_eq_sum {μ : ℕ} (v : Fin (2 ^ μ) → F) (z : Fin μ → F) :
    mleEval v z = ∑ i : Fin (2 ^ μ), v i * eqVec z i := rfl
@[simp] theorem mleEval_zero_vec {μ : ℕ} (z : Fin μ → F) :
    mleEval (0 : Fin (2 ^ μ) → F) z = 0 := by simp [mleEval]
@[simp]
theorem mleEval_zero (v : Fin (2 ^ 0) → F) (z : Fin 0 → F) :
    mleEval v z = v 0 := by
  simp [mleEval, eqVec]
private lemma sum_fin_pow_succ {μ : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Fin (2 ^ (μ + 1)) → M) :
    (∑ idx : Fin (2 ^ (μ + 1)), f idx) =
      (∑ i : Fin (2 ^ μ), f ⟨i.val, by have := pow_succ 2 μ; omega⟩) +
      (∑ i : Fin (2 ^ μ), f ⟨2 ^ μ + i.val, by have := pow_succ 2 μ; omega⟩) := by
  have h2 : 2 ^ (μ + 1) = 2 ^ μ + 2 ^ μ := by rw [pow_succ]; omega
  have heq : (∑ idx : Fin (2 ^ (μ + 1)), f idx) =
      ∑ idx : Fin (2 ^ μ + 2 ^ μ), f (Fin.cast h2.symm idx) :=
    Fintype.sum_equiv (Fin.castOrderIso h2).toEquiv _ _ fun _ ↦ rfl
  rw [heq, Fin.sum_univ_add]
  congr 1

/-- Folding identity for `mleEval`: evaluating `v` at `z` equals evaluating `foldMsg (z 0) v` at
`z ∘ Fin.succ`. -/
theorem mleEval_succ {μ : ℕ} (v : Fin (2 ^ (μ + 1)) → F) (z : Fin (μ + 1) → F) :
    mleEval v z = mleEval (foldMsg (z 0) v) (z ∘ Fin.succ) := by
  unfold mleEval; rw [sum_fin_pow_succ]
  have hL : ∀ i : Fin (2 ^ μ),
      v ⟨i.val, by have := pow_succ 2 μ; omega⟩ * eqVec z ⟨i.val, by have := pow_succ 2 μ; omega⟩ =
        (1 - z 0) * splitLeft v i * eqVec (z ∘ Fin.succ) i := by
    intro i; simp only [eqVec, i.isLt, ↓reduceDIte, splitLeft]; ring
  have hR : ∀ i : Fin (2 ^ μ),
      v ⟨2 ^ μ + i.val, by have := pow_succ 2 μ; omega⟩ *
          eqVec z ⟨2 ^ μ + i.val, by have := pow_succ 2 μ; omega⟩ =
        z 0 * splitRight v i * eqVec (z ∘ Fin.succ) i := by
    intro i
    have hnot : ¬ (2 ^ μ + i.val < 2 ^ μ) := by omega
    simp only [eqVec, hnot, ↓reduceDIte, splitRight]
    have hsub : (⟨2 ^ μ + i.val - 2 ^ μ, by omega⟩ : Fin (2 ^ μ)) = i := by ext; simp
    rw [hsub]; ring
  simp_rw [hL, hR, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [foldMsg]; ring
theorem mleEval_add {μ : ℕ} (u v : Fin (2 ^ μ) → F) (z : Fin μ → F) :
    mleEval (u + v) z = mleEval u z + mleEval v z := by
  simp only [mleEval, Pi.add_apply, add_mul, Finset.sum_add_distrib]
theorem mleEval_smul {μ : ℕ} (c : F) (v : Fin (2 ^ μ) → F) (z : Fin μ → F) :
    mleEval (c • v) z = c * mleEval v z := by
  simp only [mleEval, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
theorem mleEval_sum {μ : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin (2 ^ μ) → F) (z : Fin μ → F) :
    mleEval (fun i ↦ ∑ a ∈ s, f a i) z = ∑ a ∈ s, mleEval (f a) z := by
  simp only [mleEval, Finset.sum_mul]; exact Finset.sum_comm

/-- MSB-first binary coordinates of `idx : Fin (2 ^ μ)` embedded in `F`. -/
@[expose]
def bitVec {μ : ℕ} (idx : Fin (2 ^ μ)) : Fin μ → F :=
  fun k ↦ if (idx.val / 2 ^ (μ - 1 - k.val)) % 2 = 1 then 1 else 0
private lemma bitVec_zero_eq {μ : ℕ} (idx : Fin (2 ^ (μ + 1))) :
    bitVec (F := F) idx 0 = if idx.val < 2 ^ μ then 0 else 1 := by
  have hlt : idx.val < 2 ^ μ * 2 := by simpa [pow_succ] using idx.isLt
  simp only [bitVec, Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel]
  by_cases h : idx.val < 2 ^ μ
  · simp only [h, ↓reduceIte, Nat.div_eq_of_lt h, Nat.zero_mod, zero_ne_one]
  · simp only [h, ↓reduceIte]
    have hdiv : idx.val / 2 ^ μ = 1 := by
      have hpos : 0 < 2 ^ μ := Nat.pos_of_ne_zero (by positivity)
      have hge : 1 ≤ idx.val / 2 ^ μ := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
      have hlt2 : idx.val / 2 ^ μ < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
      omega
    simp [hdiv]
private lemma bitVec_succ_of_lt {μ : ℕ} (idx : Fin (2 ^ (μ + 1))) (h : idx.val < 2 ^ μ) :
    bitVec (F := F) idx ∘ Fin.succ = bitVec (F := F) ⟨idx.val, h⟩ := by
  funext k
  have hsub : μ - (k.val + 1) = μ - 1 - k.val := by omega
  simp [bitVec, hsub]
private lemma bitVec_succ_of_ge {μ : ℕ} (idx : Fin (2 ^ (μ + 1))) (h : ¬ idx.val < 2 ^ μ) :
    bitVec (F := F) idx ∘ Fin.succ =
      bitVec (F := F) ⟨idx.val - 2 ^ μ, by have := pow_succ 2 μ; have := idx.isLt; omega⟩ := by
  funext k
  have hsub : μ - (k.val + 1) = μ - 1 - k.val := by omega
  simp only [Function.comp_apply, bitVec, Fin.val_succ, Nat.add_sub_cancel, hsub]
  have hk_lt : k.val < μ := k.isLt
  have hexp : 2 ^ μ = 2 ^ (μ - 1 - k.val) * (2 * 2 ^ k.val) := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  have hval : idx.val = (idx.val - 2 ^ μ) + 2 ^ (μ - 1 - k.val) * (2 * 2 ^ k.val) := by
    rw [← hexp]; omega
  have hpos : 0 < 2 ^ (μ - 1 - k.val) := Nat.pos_of_ne_zero (by positivity)
  have hdiv : idx.val / 2 ^ (μ - 1 - k.val) =
      (idx.val - 2 ^ μ) / 2 ^ (μ - 1 - k.val) + 2 * 2 ^ k.val := by
    conv_lhs => rw [hval]
    exact Nat.add_mul_div_left _ _ hpos
  rw [hdiv, Nat.add_mul_mod_self_left]

/-- On Boolean hypercube points `bitVec idx`, `eqVec` is the Kronecker delta. -/
theorem eqVec_bitVec : ∀ {μ : ℕ} (idx j : Fin (2 ^ μ)),
    eqVec (bitVec (F := F) idx) j = if idx = j then 1 else 0
  | 0, idx, j => by
    have h : idx = j := Fin.ext (by have := idx.isLt; have := j.isLt; omega)
    simp [eqVec, h]
  | μ + 1, idx, j => by
    have h0 := bitVec_zero_eq (F := F) idx
    by_cases hi : idx.val < 2 ^ μ <;> by_cases hj : j.val < 2 ^ μ
    · simp only [eqVec, hj, ↓reduceDIte, h0, hi, ↓reduceIte, sub_zero, one_mul,
        bitVec_succ_of_lt idx hi, eqVec_bitVec]
      by_cases hEq : idx = j
      · subst hEq; simp
      · have hne : (⟨idx.val, hi⟩ : Fin (2 ^ μ)) ≠ ⟨j.val, hj⟩ := fun h ↦
          hEq (Fin.ext (congrArg (Fin.val (n := 2 ^ μ)) h))
        simp [hEq, hne]
    · simp only [eqVec, hj, ↓reduceDIte, h0, hi, ↓reduceIte, zero_mul]
      have hne : idx ≠ j := fun h ↦ hj (h ▸ hi); simp [hne]
    · simp only [eqVec, hj, ↓reduceDIte, h0, hi, ↓reduceIte, sub_self, zero_mul]
      have hne : idx ≠ j := fun h ↦ hi (h.symm ▸ hj); simp [hne]
    · simp only [eqVec, hj, ↓reduceDIte, h0, hi, ↓reduceIte, one_mul,
        bitVec_succ_of_ge idx hi, eqVec_bitVec]
      by_cases hEq : idx = j
      · subst hEq; simp
      · have hne : (⟨idx.val - 2 ^ μ, by have := pow_succ 2 μ; have := idx.isLt; omega⟩ :
            Fin (2 ^ μ)) ≠
            ⟨j.val - 2 ^ μ, by have := pow_succ 2 μ; have := j.isLt; omega⟩ := by
          intro h
          have hv := congrArg (Fin.val (n := 2 ^ μ)) h
          dsimp at hv; exact hEq (Fin.ext (by omega))
        simp [hEq, hne]

/-- Evaluating `mleEval v` at `bitVec idx` recovers `v idx`. -/
theorem mleEval_bitVec {μ : ℕ} (v : Fin (2 ^ μ) → F) (idx : Fin (2 ^ μ)) :
    mleEval v (bitVec idx) = v idx := by
  simp [mleEval, eqVec_bitVec]

/-- Tensor factorization of `eqVec` along `Fin (2 ^ μ₁) × Fin (2 ^ μ₂)`. -/
theorem eqVec_append : ∀ {μ₁ μ₂ : ℕ} (a : Fin μ₁ → F) (b : Fin μ₂ → F)
    (i : Fin (2 ^ μ₁)) (j : Fin (2 ^ μ₂)),
    eqVec (Fin.append a b)
        (Fin.cast (pow_add 2 μ₁ μ₂).symm (finProdFinEquiv (i, j))) =
      eqVec a i * eqVec b j
  | 0, μ₂, a, b, i, j => by
    have hi : i = ⟨0, by simp⟩ := Fin.ext (by have := i.isLt; omega)
    subst hi
    have hEq : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (z : Fin m₁ → F) (idx : Fin (2 ^ m₁)),
        eqVec (z ∘ Fin.cast h.symm) (Fin.cast (congrArg (2 ^ ·) h) idx) = eqVec z idx := by
      rintro m₁ _ rfl z idx; rfl
    have hidx : Fin.cast (pow_add 2 0 μ₂).symm (finProdFinEquiv ((⟨0, by simp⟩ : Fin (2 ^ 0)), j)) =
        Fin.cast (congrArg (2 ^ ·) (Nat.zero_add μ₂).symm) j := by
      ext; simp [finProdFinEquiv]
    rw [hidx, eqVec, one_mul]
    have h1 := hEq (Nat.zero_add μ₂).symm b j
    convert h1 using 2
    funext k
    have hk : k = Fin.natAdd 0 (Fin.cast (Nat.zero_add μ₂) k) := by ext; simp
    conv_lhs => rw [hk]
    rw [Fin.append_right]; rfl
  | μ₁ + 1, μ₂, a, b, i, j => by
    have hcast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (z : Fin n₁ → F) (idx : Fin (2 ^ n₁)),
        eqVec (z ∘ Fin.cast h.symm) (Fin.cast (congrArg (2 ^ ·) h) idx) = eqVec z idx := by
      rintro n₁ _ rfl z idx; rfl
    have hadd : (μ₁ + 1) + μ₂ = (μ₁ + μ₂) + 1 := by omega
    have hsucc : (Fin.append a b ∘ Fin.cast hadd.symm) ∘ Fin.succ =
        Fin.append (a ∘ Fin.succ) b := by
      funext k
      simp only [Function.comp_apply]
      refine Fin.addCases (fun r ↦ ?_) (fun s ↦ ?_) k
      · have h1 : Fin.cast hadd.symm (Fin.castAdd μ₂ r).succ = Fin.castAdd μ₂ r.succ := by
          ext; simp
        rw [h1, Fin.append_left, Fin.append_left]; rfl
      · have h2 : Fin.cast hadd.symm (Fin.natAdd μ₁ s).succ = Fin.natAdd (μ₁ + 1) s := by
          ext; simp; omega
        rw [h2, Fin.append_right, Fin.append_right]
    have hzero : (Fin.append a b ∘ Fin.cast hadd.symm) 0 = a 0 := by
      have h0 : Fin.cast hadd.symm (0 : Fin ((μ₁ + μ₂) + 1)) =
          Fin.castAdd μ₂ (0 : Fin (μ₁ + 1)) := by
        ext; simp
      simp [h0, Fin.append_left]
    have hidx_val : (finProdFinEquiv (i, j)).val = i.val * 2 ^ μ₂ + j.val := by
      simp [finProdFinEquiv]; ring
    have hrew := hcast hadd (Fin.append a b)
      (Fin.cast (pow_add 2 (μ₁ + 1) μ₂).symm (finProdFinEquiv (i, j)))
    rw [← hrew]
    by_cases hi : i.val < 2 ^ μ₁
    · have hlt : (Fin.cast (congrArg (2 ^ ·) hadd)
          (Fin.cast (pow_add 2 (μ₁ + 1) μ₂).symm (finProdFinEquiv (i, j)))).val <
          2 ^ (μ₁ + μ₂) := by
        simp only [Fin.val_cast, hidx_val, pow_add]
        have hj := j.isLt
        nlinarith
      simp only [eqVec, hlt, ↓reduceDIte, hi, hzero, hsucc]; rw [mul_assoc]
      congr 1
      have hsub : (⟨(Fin.cast (congrArg (2 ^ ·) hadd)
            (Fin.cast (pow_add 2 (μ₁ + 1) μ₂).symm (finProdFinEquiv (i, j)))).val, hlt⟩ :
            Fin (2 ^ (μ₁ + μ₂))) =
          Fin.cast (pow_add 2 μ₁ μ₂).symm (finProdFinEquiv (⟨i.val, hi⟩, j)) := by
        ext; simp [finProdFinEquiv]
      rw [hsub]; exact eqVec_append (a ∘ Fin.succ) b ⟨i.val, hi⟩ j
    · have hnot : ¬ ((Fin.cast (congrArg (2 ^ ·) hadd)
          (Fin.cast (pow_add 2 (μ₁ + 1) μ₂).symm (finProdFinEquiv (i, j)))).val <
          2 ^ (μ₁ + μ₂)) := by
        simp only [Fin.val_cast, hidx_val, pow_add]
        have hi' : 2 ^ μ₁ ≤ i.val := Nat.le_of_not_lt hi
        have hmul : 2 ^ μ₁ * 2 ^ μ₂ ≤ i.val * 2 ^ μ₂ := Nat.mul_le_mul_right _ hi'; omega
      simp only [eqVec, hnot, ↓reduceDIte, hi, hzero, hsucc]; rw [mul_assoc]
      congr 1
      have hi_sub : i.val - 2 ^ μ₁ < 2 ^ μ₁ := by
        have := pow_succ 2 μ₁; have := i.isLt; omega
      have hsub_lt : (Fin.cast (congrArg (2 ^ ·) hadd)
            (Fin.cast (pow_add 2 (μ₁ + 1) μ₂).symm (finProdFinEquiv (i, j)))).val -
            2 ^ (μ₁ + μ₂) < 2 ^ (μ₁ + μ₂) := by
        have hlt_tot : (finProdFinEquiv (i, j)).val < 2 ^ (μ₁ + μ₂) * 2 := by
          have := (finProdFinEquiv (i, j)).isLt
          have h1 : 2 ^ (μ₁ + 1) * 2 ^ μ₂ = 2 ^ (μ₁ + μ₂) * 2 := by
            rw [pow_succ, pow_add]; ring
          omega
        simp only [Fin.val_cast]; omega
      have hsub : (⟨(Fin.cast (congrArg (2 ^ ·) hadd)
            (Fin.cast (pow_add 2 (μ₁ + 1) μ₂).symm (finProdFinEquiv (i, j)))).val -
            2 ^ (μ₁ + μ₂), hsub_lt⟩ : Fin (2 ^ (μ₁ + μ₂))) =
          Fin.cast (pow_add 2 μ₁ μ₂).symm (finProdFinEquiv (⟨i.val - 2 ^ μ₁, hi_sub⟩, j)) := by
        ext
        have hfin : (finProdFinEquiv ((⟨i.val - 2 ^ μ₁, hi_sub⟩ : Fin (2 ^ μ₁)), j)).val =
            (i.val - 2 ^ μ₁) * 2 ^ μ₂ + j.val := by
          simp [finProdFinEquiv]; ring
        simp only [Fin.val_cast, hidx_val, hfin, pow_add]
        have hi' : 2 ^ μ₁ ≤ i.val := Nat.le_of_not_lt hi
        have hmul : (i.val - 2 ^ μ₁) * 2 ^ μ₂ = i.val * 2 ^ μ₂ - 2 ^ μ₁ * 2 ^ μ₂ :=
          Nat.sub_mul i.val (2 ^ μ₁) (2 ^ μ₂)
        have hle : 2 ^ μ₁ * 2 ^ μ₂ ≤ i.val * 2 ^ μ₂ := Nat.mul_le_mul_right _ hi'; omega
      rw [hsub]; exact eqVec_append (a ∘ Fin.succ) b ⟨i.val - 2 ^ μ₁, hi_sub⟩ j

/-- Repeatedly fold a length-`2 ^ μ` vector along `β : Fin μ → F` down to a single scalar. -/
@[expose]
def foldMsgSeq : {μ : ℕ} → (Fin (2 ^ μ) → F) → (Fin μ → F) → F
  | 0, v, _ => v 0
  | _ + 1, v, β => foldMsgSeq (foldMsg (β 0) v) (β ∘ Fin.succ)

/-- Repeated folding computes exact multilinear evaluation. -/
theorem foldMsgSeq_eq_mleEval : ∀ {μ : ℕ} (v : Fin (2 ^ μ) → F) (β : Fin μ → F),
    foldMsgSeq v β = mleEval v β
  | 0, v, β => by simp [foldMsgSeq]
  | _ + 1, v, β => by
    rw [foldMsgSeq, foldMsgSeq_eq_mleEval, ← mleEval_succ]
end Multilinear

/-! ### 2. Foldable Linear Codes and Exact Folding Homomorphism -/

/-- A `μ`-level foldable linear code of base expansion `c` over a field `F`, specified by nonzero
diagonal multipliers `diag i : Fin (c * 2 ^ i) → F` for each doubling step `i < μ`. -/
@[ext]
structure FoldableCode (F : Type u) [Field F] (c μ : ℕ) where
  /-- Nonzero diagonal multipliers at each doubling level `i < μ`. -/
  diag : (i : Fin μ) → Fin (c * 2 ^ i.val) → F
  /-- Every diagonal multiplier is nonzero. -/
  diag_ne_zero : ∀ (i : Fin μ) (j : Fin (c * 2 ^ i.val)), diag i j ≠ 0
namespace FoldableCode
section Basic
variable {F : Type u} [Field F] {c μ : ℕ}

/-- Join two vectors of length `c * 2 ^ i` into a vector of length `c * 2 ^ (i + 1)`. -/
@[expose]
def joinCode {i : ℕ} (u v : Fin (c * 2 ^ i) → F) : Fin (c * 2 ^ (i + 1)) → F :=
  fun idx ↦
    if h : idx.val < c * 2 ^ i then u ⟨idx.val, h⟩
    else v ⟨idx.val - c * 2 ^ i, by
      have hpow : c * 2 ^ (i + 1) = c * 2 ^ i + c * 2 ^ i := by rw [pow_succ]; ring
      have := idx.isLt; omega⟩

/-- Left half of a length-`c * 2 ^ (i + 1)` word. -/
@[expose]
def leftCode {i : ℕ} (w : Fin (c * 2 ^ (i + 1)) → F) : Fin (c * 2 ^ i) → F :=
  fun j ↦ w ⟨j.val, by
    have hpow : c * 2 ^ (i + 1) = c * 2 ^ i + c * 2 ^ i := by rw [pow_succ]; ring
    omega⟩

/-- Right half of a length-`c * 2 ^ (i + 1)` word. -/
@[expose]
def rightCode {i : ℕ} (w : Fin (c * 2 ^ (i + 1)) → F) : Fin (c * 2 ^ i) → F :=
  fun j ↦ w ⟨c * 2 ^ i + j.val, by
    have hpow : c * 2 ^ (i + 1) = c * 2 ^ i + c * 2 ^ i := by rw [pow_succ]; ring
    omega⟩
omit [Field F] in
@[simp]
theorem leftCode_joinCode {i : ℕ} (u v : Fin (c * 2 ^ i) → F) :
    leftCode (joinCode u v) = u := by
  funext j; simp [leftCode, joinCode]
omit [Field F] in
@[simp]
theorem rightCode_joinCode {i : ℕ} (u v : Fin (c * 2 ^ i) → F) :
    rightCode (joinCode u v) = v := by
  funext j
  have hnot : ¬ (c * 2 ^ i + j.val < c * 2 ^ i) := by omega
  simp [rightCode, joinCode, hnot]

/-- Recursive linear encoding map `E_i : (Fin (2 ^ i) → F) →ₗ[F] (Fin (c * 2 ^ i) → F)` for
`i ≤ μ`. -/
def encode (fc : FoldableCode F c μ) :
    (i : ℕ) → (hi : i ≤ μ) → (Fin (2 ^ i) → F) →ₗ[F] (Fin (c * 2 ^ i) → F)
  | 0, _ =>
    { toFun := fun m _ ↦ m 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  | i + 1, hi =>
    let Ei := fc.encode i (Nat.le_of_succ_le hi)
    let t := fc.diag ⟨i, hi⟩
    { toFun := fun m ↦
        let cL := Ei (splitLeft m)
        let cR := Ei (splitRight m)
        joinCode (fun j ↦ cL j + t j * cR j) (fun j ↦ cL j - t j * cR j)
      map_add' := fun m₁ m₂ ↦ by
        funext idx
        have hL : splitLeft (m₁ + m₂) = splitLeft m₁ + splitLeft m₂ := rfl
        have hR : splitRight (m₁ + m₂) = splitRight m₁ + splitRight m₂ := rfl
        simp only [joinCode, hL, hR, map_add, Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun a m ↦ by
        funext idx
        have hL : splitLeft (a • m) = a • splitLeft m := rfl
        have hR : splitRight (a • m) = a • splitRight m := rfl
        simp only [joinCode, hL, hR, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }

/-- Codeword submodule `C_i = range (fc.encode i hi)` at level `i ≤ μ`. -/
def codeSubmodule (fc : FoldableCode F c μ) (i : ℕ) (hi : i ≤ μ) :
    Submodule F (Fin (c * 2 ^ i) → F) :=
  LinearMap.range (fc.encode i hi)

/-- Level-`0` encoding is the length-`c` repetition code. -/
theorem encode_zero (fc : FoldableCode F c μ) (h0 : 0 ≤ μ) (m : Fin (2 ^ 0) → F)
    (idx : Fin (c * 2 ^ 0)) : fc.encode 0 h0 m idx = m 0 := by rfl

/-- Membership in `fc.codeSubmodule i hi` is equivalent to lying in the range of `fc.encode`. -/
theorem mem_codeSubmodule_iff (fc : FoldableCode F c μ) (i : ℕ) (hi : i ≤ μ)
    (w : Fin (c * 2 ^ i) → F) :
    w ∈ fc.codeSubmodule i hi ↔ ∃ m : Fin (2 ^ i) → F, fc.encode i hi m = w := by
  rfl

/-- Even half `(wL + wR) / 2` extracted from a level-`(i + 1)` word. -/
@[expose]
def evenPart {i : ℕ} (w : Fin (c * 2 ^ (i + 1)) → F) : Fin (c * 2 ^ i) → F :=
  fun j ↦ (2 : F)⁻¹ * (leftCode w j + rightCode w j)

/-- Odd half `(wL - wR) / (2 * diag i)` extracted from a level-`(i + 1)` word. -/
@[expose]
def oddPart (fc : FoldableCode F c μ) (i : Fin μ) (w : Fin (c * 2 ^ (i.val + 1)) → F) :
    Fin (c * 2 ^ i.val) → F :=
  fun j ↦ (2 * fc.diag i j)⁻¹ * (leftCode w j - rightCode w j)

/-- Level-`i` folding operator `(1 - α) * evenPart w + α * oddPart i w`. -/
@[expose]
def foldCode (fc : FoldableCode F c μ) (i : Fin μ) (α : F) (w : Fin (c * 2 ^ (i.val + 1)) → F) :
    Fin (c * 2 ^ i.val) → F :=
  fun j ↦ (1 - α) * evenPart w j + α * fc.oddPart i w j

/-- Coordinate formula for `foldCode` in terms of `w` at positions `j` and `c * 2^i + j`. -/
theorem foldCode_apply (fc : FoldableCode F c μ) (i : Fin μ) (α : F)
    (w : Fin (c * 2 ^ (i.val + 1)) → F) (j : Fin (c * 2 ^ i.val)) :
    fc.foldCode i α w j =
      (1 - α) * ((2 : F)⁻¹ *
        (w ⟨j.val, by rw [pow_succ, mul_two, mul_add]; omega⟩ +
         w ⟨c * 2 ^ i.val + j.val, by rw [pow_succ, mul_two, mul_add]; omega⟩)) +
      α * ((2 * fc.diag i j)⁻¹ *
        (w ⟨j.val, by rw [pow_succ, mul_two, mul_add]; omega⟩ -
         w ⟨c * 2 ^ i.val + j.val, by rw [pow_succ, mul_two, mul_add]; omega⟩)) := rfl
theorem foldCode_eq_affine (fc : FoldableCode F c μ) (i : Fin μ) (α : F)
    (w : Fin (c * 2 ^ (i.val + 1)) → F) :
    fc.foldCode i α w = evenPart w + α • (fc.oddPart i w - evenPart w) := by
  funext j
  simp only [foldCode, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

/-- **Exact folding homomorphism**: folding an encoded message `encode (i + 1) m` by `α` equals
encoding the folded message `foldMsg α m` at level `i`. -/
theorem foldCode_encode (fc : FoldableCode F c μ) (h2 : (2 : F) ≠ 0) (i : Fin μ) (α : F)
    (m : Fin (2 ^ (i.val + 1)) → F) :
    fc.foldCode i α (fc.encode (i.val + 1) i.isLt m) =
      fc.encode i.val (Nat.le_of_lt i.isLt) (foldMsg α m) := by
  have hev : evenPart (fc.encode (i.val + 1) i.isLt m) =
      fc.encode i.val (Nat.le_of_lt i.isLt) (splitLeft m) := by
    funext j
    simp only [evenPart, encode, LinearMap.coe_mk, AddHom.coe_mk, leftCode_joinCode,
      rightCode_joinCode]
    have hsum : (fc.encode i.val (Nat.le_of_lt i.isLt) (splitLeft m) j +
        fc.diag i j * fc.encode i.val (Nat.le_of_lt i.isLt) (splitRight m) j) +
        (fc.encode i.val (Nat.le_of_lt i.isLt) (splitLeft m) j -
        fc.diag i j * fc.encode i.val (Nat.le_of_lt i.isLt) (splitRight m) j) =
        2 * fc.encode i.val (Nat.le_of_lt i.isLt) (splitLeft m) j := by ring
    rw [hsum, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
  have hodd : fc.oddPart i (fc.encode (i.val + 1) i.isLt m) =
      fc.encode i.val (Nat.le_of_lt i.isLt) (splitRight m) := by
    funext j
    have h2t : 2 * fc.diag i j ≠ 0 := mul_ne_zero h2 (fc.diag_ne_zero i j)
    simp only [oddPart, encode, LinearMap.coe_mk, AddHom.coe_mk, leftCode_joinCode,
      rightCode_joinCode]
    have hdiff : (fc.encode i.val (Nat.le_of_lt i.isLt) (splitLeft m) j +
        fc.diag i j * fc.encode i.val (Nat.le_of_lt i.isLt) (splitRight m) j) -
        (fc.encode i.val (Nat.le_of_lt i.isLt) (splitLeft m) j -
        fc.diag i j * fc.encode i.val (Nat.le_of_lt i.isLt) (splitRight m) j) =
        (2 * fc.diag i j) * fc.encode i.val (Nat.le_of_lt i.isLt) (splitRight m) j := by ring
    rw [hdiff, ← mul_assoc, inv_mul_cancel₀ h2t, one_mul]
  have hfm : foldMsg α m = (1 - α) • splitLeft m + α • splitRight m := by
    funext j; simp [foldMsg]
  rw [hfm, map_add, map_smul, map_smul]
  funext j
  simp only [foldCode, hev, hodd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- Folding at most doubles relative Hamming distance. -/
theorem relHammingDist_foldCode_le [DecidableEq F] (fc : FoldableCode F c μ) (i : Fin μ) (α : F)
    (w₁ w₂ : Fin (c * 2 ^ (i.val + 1)) → F) :
    finRelHammingDist (fc.foldCode i α w₁) (fc.foldCode i α w₂) ≤ 2 * finRelHammingDist w₁ w₂ := by
  have hhd : hammingDist (fc.foldCode i α w₁) (fc.foldCode i α w₂) ≤ hammingDist w₁ w₂ := by
    let S := Finset.univ.filter fun j : Fin (c * 2 ^ i.val) ↦
      fc.foldCode i α w₁ j ≠ fc.foldCode i α w₂ j
    let SL := S.filter fun j ↦ leftCode w₁ j ≠ leftCode w₂ j
    let SR := (S \ SL).filter fun j ↦ rightCode w₁ j ≠ rightCode w₂ j
    have hcov : S ⊆ SL ∪ SR := by
      intro j hj
      by_cases hL : leftCode w₁ j ≠ leftCode w₂ j
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, hL⟩)
      · push Not at hL
        have hR : rightCode w₁ j ≠ rightCode w₂ j := by
          intro hR
          have hne := (Finset.mem_filter.mp hj).2
          exact hne (by simp [foldCode, evenPart, oddPart, hL, hR])
        exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hj, by simp [SL, hL]⟩, hR⟩)
    let embL : Fin (c * 2 ^ i.val) ↪ Fin (c * 2 ^ (i.val + 1)) :=
      ⟨fun j ↦ ⟨j.val, by
        have hpow : c * 2 ^ (i.val + 1) = c * 2 ^ i.val + c * 2 ^ i.val := by rw [pow_succ]; ring
        omega⟩,
       fun a b h ↦ Fin.ext (congrArg (Fin.val (n := c * 2 ^ (i.val + 1))) h)⟩
    let embR : Fin (c * 2 ^ i.val) ↪ Fin (c * 2 ^ (i.val + 1)) :=
      ⟨fun j ↦ ⟨c * 2 ^ i.val + j.val, by
        have hpow : c * 2 ^ (i.val + 1) = c * 2 ^ i.val + c * 2 ^ i.val := by rw [pow_succ]; ring
        omega⟩,
       fun a b h ↦ by
         have hv : c * 2 ^ i.val + a.val = c * 2 ^ i.val + b.val :=
           congrArg (Fin.val (n := c * 2 ^ (i.val + 1))) h
         exact Fin.ext (by omega)⟩
    have hdisj : Disjoint (SL.map embL) (SR.map embR) := by
      rw [Finset.disjoint_left]
      intro idx h1 h2
      rcases Finset.mem_map.mp h1 with ⟨a, _, rfl⟩
      rcases Finset.mem_map.mp h2 with ⟨b, _, hEq⟩
      have hv : c * 2 ^ i.val + b.val = a.val :=
        congrArg (Fin.val (n := c * 2 ^ (i.val + 1))) hEq
      omega
    have hsubL : SL.map embL ⊆ Finset.univ.filter fun idx ↦ w₁ idx ≠ w₂ idx := by
      intro idx hidx
      rcases Finset.mem_map.mp hidx with ⟨a, ha, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
    have hsubR : SR.map embR ⊆ Finset.univ.filter fun idx ↦ w₁ idx ≠ w₂ idx := by
      intro idx hidx
      rcases Finset.mem_map.mp hidx with ⟨b, hb, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩
    calc hammingDist (fc.foldCode i α w₁) (fc.foldCode i α w₂) = S.card := rfl
      _ ≤ (SL ∪ SR).card := Finset.card_le_card hcov
      _ ≤ SL.card + SR.card := Finset.card_union_le _ _
      _ = (SL.map embL).card + (SR.map embR).card := by simp
      _ = (SL.map embL ∪ SR.map embR).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ hammingDist w₁ w₂ := Finset.card_le_card (Finset.union_subset hsubL hsubR)
  rw [finRelHammingDist_eq_div, finRelHammingDist_eq_div]
  have hlen : ((c * 2 ^ (i.val + 1) : ℕ) : ℝ) = 2 * ((c * 2 ^ i.val : ℕ) : ℝ) := by
    rw [pow_succ]; push_cast; ring
  rw [hlen]
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  · have hpos : (0 : ℝ) < ((c * 2 ^ i.val : ℕ) : ℝ) := by positivity
    calc (hammingDist (fc.foldCode i α w₁) (fc.foldCode i α w₂) : ℝ) /
            ((c * 2 ^ i.val : ℕ) : ℝ)
        ≤ (hammingDist w₁ w₂ : ℝ) / ((c * 2 ^ i.val : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hhd) hpos.le
      _ = 2 * ((hammingDist w₁ w₂ : ℝ) / (2 * ((c * 2 ^ i.val : ℕ) : ℝ))) := by
          field_simp
end Basic
end FoldableCode

/-! ### 3. Probabilistic Existence of Good Foldable Codes Over Odd-Characteristic Fields -/

private lemma bf_two_pow_pred_le_factorial : ∀ k : ℕ, 1 ≤ k → 2 ^ (k - 1) ≤ k.factorial
  | 0, hk => by omega
  | 1, _ => by decide
  | k + 2, _ => by
    have ih := bf_two_pow_pred_le_factorial (k + 1) (by omega)
    have hsub : k + 2 - 1 = (k + 1 - 1) + 1 := by omega
    rw [hsub, pow_succ, Nat.factorial_succ]
    calc 2 ^ (k + 1 - 1) * 2 ≤ (k + 1).factorial * 2 := Nat.mul_le_mul_right 2 ih
      _ ≤ (k + 1).factorial * (k + 2) := Nat.mul_le_mul_left _ (by omega)
      _ = (k + 2) * (k + 1).factorial := Nat.mul_comm _ _
private lemma bf_sum_two_pow_sub_add_two (r : ℕ) :
    (∑ k ∈ Finset.Icc 1 r, 2 ^ (r + 1 - k)) + 2 = 2 * 2 ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hshift : ∑ k ∈ Finset.Icc 1 r, 2 ^ (r + 1 + 1 - k) =
        2 * ∑ k ∈ Finset.Icc 1 r, 2 ^ (r + 1 - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ r := (Finset.mem_Icc.mp hk).2
      rw [show r + 1 + 1 - k = (r + 1 - k) + 1 by omega, pow_succ, mul_comm]
    rw [show r + 1 + 1 - (r + 1) = 1 by omega, pow_one, hshift, pow_succ]; linarith
private lemma bf_choose_mul_pow_self_le (n r : ℕ) :
    Nat.choose n r * r ^ r ≤ (3 * n) ^ r := by
  have hfac_ch : Nat.choose n r * r.factorial ≤ n ^ r := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow n r
  have hrr : ∀ m : ℕ, m ^ m ≤ 3 ^ m * m.factorial := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · decide
      · have hstep : (m + 1) ^ m ≤ 3 * m ^ m := by
          have h2pos : 0 < 2 ^ m := Nat.pos_of_ne_zero (by positivity)
          suffices hmul : (m + 1) ^ m * 2 ^ m ≤ 3 * m ^ m * 2 ^ m from
            Nat.le_of_mul_le_mul_right hmul h2pos
          have hbin : (m + 1) ^ m = ∑ k ∈ Finset.range (m + 1), m ^ (m - k) * Nat.choose m k := by
            have h := add_pow 1 m m; rw [add_comm] at h; simpa [one_pow, one_mul] using h
          rw [hbin, Finset.sum_mul, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m)]
          have hIco : Finset.Ico 1 (m + 1) = Finset.Icc 1 m := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
          rw [hIco]
          have h0 : m ^ (m - 0) * Nat.choose m 0 * 2 ^ m = m ^ m * 2 ^ m := by simp
          rw [h0]
          have hterm : ∀ k ∈ Finset.Icc 1 m,
              m ^ (m - k) * Nat.choose m k * 2 ^ m ≤ m ^ m * 2 ^ (m + 1 - k) := by
            intro k hk
            obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
            have hch : Nat.choose m k * 2 ^ (k - 1) ≤ m ^ k := by
              have hf1 := bf_two_pow_pred_le_factorial k hk1
              have hf2 : Nat.choose m k * k.factorial ≤ m ^ k := by
                rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
                exact Nat.descFactorial_le_pow m k
              exact (Nat.mul_le_mul_left _ hf1).trans hf2
            have hp2 : 2 ^ m = 2 ^ (k - 1) * 2 ^ (m + 1 - k) := by
              rw [← pow_add]; congr 1; omega
            have hpm : m ^ (m - k) * m ^ k = m ^ m := by
              rw [← pow_add]; congr 1; omega
            calc m ^ (m - k) * Nat.choose m k * 2 ^ m
                = m ^ (m - k) * (Nat.choose m k * 2 ^ (k - 1)) * 2 ^ (m + 1 - k) := by
                  rw [hp2]; ring
              _ ≤ m ^ (m - k) * m ^ k * 2 ^ (m + 1 - k) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hch)
              _ = m ^ m * 2 ^ (m + 1 - k) := by rw [hpm]
          have hsum2 : ∑ k ∈ Finset.Icc 1 m, 2 ^ (m + 1 - k) ≤ 2 * 2 ^ m := by
            have := bf_sum_two_pow_sub_add_two m; omega
          calc m ^ m * 2 ^ m + ∑ k ∈ Finset.Icc 1 m, m ^ (m - k) * Nat.choose m k * 2 ^ m
              ≤ m ^ m * 2 ^ m + ∑ k ∈ Finset.Icc 1 m, m ^ m * 2 ^ (m + 1 - k) :=
                Nat.add_le_add_left (Finset.sum_le_sum hterm) _
            _ = m ^ m * 2 ^ m + m ^ m * ∑ k ∈ Finset.Icc 1 m, 2 ^ (m + 1 - k) := by
                rw [Finset.mul_sum]
            _ ≤ m ^ m * 2 ^ m + m ^ m * (2 * 2 ^ m) :=
                Nat.add_le_add_left (Nat.mul_le_mul_left _ hsum2) _
            _ = 3 * m ^ m * 2 ^ m := by ring
        calc (m + 1) ^ (m + 1) = (m + 1) * (m + 1) ^ m := by rw [pow_succ, mul_comm]
          _ ≤ (m + 1) * (3 * m ^ m) := Nat.mul_le_mul_left _ hstep
          _ ≤ (m + 1) * (3 * (3 ^ m * m.factorial)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)
          _ = 3 ^ (m + 1) * (m + 1).factorial := by
              rw [pow_succ, Nat.factorial_succ]; ring
  suffices hmul : (Nat.choose n r * r ^ r) * r.factorial ≤ (3 * n) ^ r * r.factorial from
    Nat.le_of_mul_le_mul_right hmul (Nat.factorial_pos r)
  calc (Nat.choose n r * r ^ r) * r.factorial
      = (Nat.choose n r * r.factorial) * r ^ r := by ring
    _ ≤ n ^ r * (3 ^ r * r.factorial) := Nat.mul_le_mul hfac_ch (hrr r)
    _ = (3 * n) ^ r * r.factorial := by rw [mul_pow]; ring
private lemma card_unit_maps_bad_subset {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (S : Finset (Fin n)) (a b : Fin n → F) :
    (Finset.univ.filter fun t : Fin n → Fˣ ↦
        ∀ j ∈ S, (t j : F) = a j ∨ (t j : F) = b j).card ≤
      2 ^ S.card * (Fintype.card Fˣ) ^ (n - S.card) := by
  classical
  let fiber (j : Fin n) : Finset Fˣ :=
    if j ∈ S then Finset.univ.filter fun u : Fˣ ↦ (u : F) = a j ∨ (u : F) = b j
    else Finset.univ
  have hsub : (Finset.univ.filter fun t : Fin n → Fˣ ↦
        ∀ j ∈ S, (t j : F) = a j ∨ (t j : F) = b j) ⊆ Fintype.piFinset fiber := by
    intro t ht; rw [Fintype.mem_piFinset]
    intro j
    by_cases hj : j ∈ S
    · simp only [fiber, hj, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Finset.mem_filter.mp ht).2 j hj
    · simp [fiber, hj]
  have hcard_le := (Finset.card_le_card hsub).trans_eq (Fintype.card_piFinset fiber)
  refine hcard_le.trans ?_
  have hfib_le : ∀ j : Fin n, (fiber j).card ≤ if j ∈ S then 2 else Fintype.card Fˣ := by
    intro j
    by_cases hj : j ∈ S
    · simp only [fiber, hj, ↓reduceIte]
      let target : Finset F := {a j, b j}
      have hinj : Function.Injective (Units.val : Fˣ → F) := Units.val_injective
      have himg : (Finset.univ.filter fun u : Fˣ ↦ (u : F) = a j ∨ (u : F) = b j).image
            Units.val ⊆ target := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
        rcases (Finset.mem_filter.mp hu).2 with h1 | h2
        · simp [target, h1]
        · simp [target, h2]
      calc (Finset.univ.filter fun u : Fˣ ↦ (u : F) = a j ∨ (u : F) = b j).card
          = ((Finset.univ.filter fun u : Fˣ ↦ (u : F) = a j ∨ (u : F) = b j).image
              Units.val).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ target.card := Finset.card_le_card himg
        _ ≤ 2 := Finset.card_le_two
    · simp [fiber, hj]
  calc ∏ j : Fin n, (fiber j).card
      ≤ ∏ j : Fin n, (if j ∈ S then 2 else Fintype.card Fˣ) :=
        Finset.prod_le_prod fun j _ ↦ hfib_le j
    _ = (∏ _j ∈ S, 2) * (∏ _j ∈ Sᶜ, Fintype.card Fˣ) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)]
        congr 1
        · refine Finset.prod_congr (by ext x; simp) fun j hj ↦ ?_
          simp [hj]
        · refine Finset.prod_congr (by ext x; simp) fun j hj ↦ ?_
          have hnot : j ∉ S := Finset.mem_compl.mp hj; simp [hnot]
    _ = 2 ^ S.card * (Fintype.card Fˣ) ^ (n - S.card) := by
        simp [Finset.card_compl]
private lemma exists_next_fold_diag {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {μ i : ℕ} (hi : i < μ)
    (hcard : 600 * (μ + 1) ^ 2 ≤ Fintype.card F)
    (Ei : (Fin (2 ^ i) → F) →ₗ[F] (Fin (8 * (μ + 1) * 2 ^ i) → F))
    (hdist : ∀ m : Fin (2 ^ i) → F, m ≠ 0 →
      (8 * (μ + 1) - 2 * i) * 2 ^ i ≤ hammingNorm (Ei m)) :
    ∃ t : Fin (8 * (μ + 1) * 2 ^ i) → Fˣ,
      ∀ m : Fin (2 ^ (i + 1)) → F, m ≠ 0 →
        (8 * (μ + 1) - 2 * (i + 1)) * 2 ^ (i + 1) ≤
          hammingNorm (FoldableCode.joinCode
            (fun j ↦ Ei (splitLeft m) j + (t j : F) * Ei (splitRight m) j)
            (fun j ↦ Ei (splitLeft m) j - (t j : F) * Ei (splitRight m) j)) := by
  classical
  let c := 8 * (μ + 1)
  let n := 8 * (μ + 1) * 2 ^ i
  let r := 4 * 2 ^ i
  let q := Fintype.card Fˣ
  have hq_eq : q = Fintype.card F - 1 := Fintype.card_units F
  have hF_ge : 600 ≤ Fintype.card F := le_trans (by nlinarith) hcard
  have hq_pos : 0 < q := by omega
  have hr_le_n : r ≤ n := by
    dsimp [r, n]; nlinarith [Nat.one_le_pow i 2 (by omega)]
  have hch_le : Nat.choose n r ≤ (6 * (μ + 1)) ^ r := by
    have hr_pos : 0 < r := by dsimp [r]; positivity
    have hn_eq : 3 * n = (6 * (μ + 1)) * r := by dsimp [n, r]; ring
    have h1 := bf_choose_mul_pow_self_le n r
    conv_rhs at h1 => rw [hn_eq, mul_pow]
    exact Nat.le_of_mul_le_mul_right h1 (pow_pos hr_pos r)
  let BadFor (mL mR : Fin (2 ^ i) → F) : Finset (Fin n → Fˣ) :=
    ((Finset.univ : Finset (Fin n)).powersetCard r).biUnion fun S ↦
      Finset.univ.filter fun t : Fin n → Fˣ ↦
        ∀ j ∈ S, (t j : F) = Ei mL j / Ei mR j ∨ (t j : F) = -(Ei mL j / Ei mR j)
  let BadAll : Finset (Fin n → Fˣ) :=
    (Finset.univ : Finset ((Fin (2 ^ i) → F) × (Fin (2 ^ i) → F))).biUnion fun p ↦
      BadFor p.1 p.2
  have hBadFor_le : ∀ mL mR, (BadFor mL mR).card ≤ Nat.choose n r * 2 ^ r * q ^ (n - r) := by
    intro mL mR
    calc (BadFor mL mR).card
        ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
            (Finset.univ.filter fun t : Fin n → Fˣ ↦
              ∀ j ∈ S, (t j : F) = Ei mL j / Ei mR j ∨
                (t j : F) = -(Ei mL j / Ei mR j)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, 2 ^ r * q ^ (n - r) := by
          refine Finset.sum_le_sum fun S hS ↦ ?_
          have hSc : S.card = r := (Finset.mem_powersetCard.mp hS).2
          simpa [hSc, q] using card_unit_maps_bad_subset S
            (fun j ↦ Ei mL j / Ei mR j) (fun j ↦ -(Ei mL j / Ei mR j))
      _ = Nat.choose n r * 2 ^ r * q ^ (n - r) := by
          simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]
          ring
  have hBadAll_le : BadAll.card ≤
      (Fintype.card F) ^ (2 * 2 ^ i) * (Nat.choose n r * 2 ^ r * q ^ (n - r)) := by
    calc BadAll.card
        ≤ ∑ p : (Fin (2 ^ i) → F) × (Fin (2 ^ i) → F), (BadFor p.1 p.2).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _p : (Fin (2 ^ i) → F) × (Fin (2 ^ i) → F),
            Nat.choose n r * 2 ^ r * q ^ (n - r) :=
          Finset.sum_le_sum fun p _ ↦ hBadFor_le p.1 p.2
      _ = (Fintype.card F) ^ (2 * 2 ^ i) * (Nat.choose n r * 2 ^ r * q ^ (n - r)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
            Fintype.card_fin, smul_eq_mul, ← pow_add, two_mul]
  have hbase_lt : Fintype.card F * (12 * (μ + 1)) ^ 2 < q ^ 2 := by
    have h2q : Fintype.card F ≤ 2 * q := by omega
    have h4 : 4 * (Fintype.card F * (12 * (μ + 1)) ^ 2) < 4 * q ^ 2 := by
      calc 4 * (Fintype.card F * (12 * (μ + 1)) ^ 2)
          = 576 * (μ + 1) ^ 2 * Fintype.card F := by ring
        _ < 600 * (μ + 1) ^ 2 * Fintype.card F := by
            have h1 : 0 < (μ + 1) ^ 2 * Fintype.card F := by positivity
            nlinarith
        _ ≤ Fintype.card F * Fintype.card F := Nat.mul_le_mul_right _ hcard
        _ ≤ (2 * q) * (2 * q) := Nat.mul_le_mul h2q h2q
        _ = 4 * q ^ 2 := by ring
    omega
  have hBadAll_lt : BadAll.card < q ^ n := by
    have hpow_lt : (Fintype.card F * (12 * (μ + 1)) ^ 2) ^ (2 * 2 ^ i) <
        (q ^ 2) ^ (2 * 2 ^ i) :=
      Nat.pow_lt_pow_left hbase_lt (by positivity)
    have hr_eq : 2 * (2 * 2 ^ i) = r := by dsimp [r]; ring
    have hq_split : q ^ r * q ^ (n - r) = q ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hr_le_n]
    have hstep_eq : (Fintype.card F) ^ (2 * 2 ^ i) *
          ((6 * (μ + 1)) ^ r * 2 ^ r * q ^ (n - r)) =
        (Fintype.card F * (12 * (μ + 1)) ^ 2) ^ (2 * 2 ^ i) * q ^ (n - r) := by
      have h12 : (6 * (μ + 1)) ^ r * 2 ^ r = ((12 * (μ + 1)) ^ 2) ^ (2 * 2 ^ i) := by
        rw [← mul_pow, show 6 * (μ + 1) * 2 = 12 * (μ + 1) by ring, ← hr_eq, pow_mul]
      rw [h12, ← mul_assoc, ← mul_pow]
    calc BadAll.card
        ≤ (Fintype.card F) ^ (2 * 2 ^ i) * (Nat.choose n r * 2 ^ r * q ^ (n - r)) := hBadAll_le
      _ ≤ (Fintype.card F) ^ (2 * 2 ^ i) * ((6 * (μ + 1)) ^ r * 2 ^ r * q ^ (n - r)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hch_le))
      _ = (Fintype.card F * (12 * (μ + 1)) ^ 2) ^ (2 * 2 ^ i) * q ^ (n - r) := hstep_eq
      _ < (q ^ 2) ^ (2 * 2 ^ i) * q ^ (n - r) :=
          Nat.mul_lt_mul_of_pos_right hpow_lt (pow_pos hq_pos _)
      _ = q ^ n := by rw [← pow_mul, hr_eq, hq_split]
  have huniv : (Finset.univ : Finset (Fin n → Fˣ)).card = q ^ n := by simp [q]
  have hne : (Finset.univ \ BadAll).Nonempty := Finset.ne_empty_iff_nonempty.mp fun hemp ↦ by
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
  obtain ⟨t, ht⟩ := hne; have ht_not_bad : t ∉ BadAll := (Finset.mem_sdiff.mp ht).2
  refine ⟨t, fun m hm ↦ ?_⟩
  let mL := splitLeft m; let mR := splitRight m; let cL := Ei mL; let cR := Ei mR
  let wL : Fin n → F := fun j ↦ cL j + (t j : F) * cR j
  let wR : Fin n → F := fun j ↦ cL j - (t j : F) * cR j
  have hhn_join : hammingNorm (FoldableCode.joinCode wL wR) =
      hammingNorm wL + hammingNorm wR := by
    have h2 : 8 * (μ + 1) * 2 ^ (i + 1) = n + n := by dsimp [n]; rw [pow_succ]; ring
    unfold hammingNorm; rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
    have heq : (∑ idx : Fin (8 * (μ + 1) * 2 ^ (i + 1)),
          if FoldableCode.joinCode wL wR idx ≠ 0 then 1 else 0) =
        ∑ idx : Fin (n + n),
          if FoldableCode.joinCode wL wR (Fin.cast h2.symm idx) ≠ 0 then 1 else 0 :=
      Fintype.sum_equiv (Fin.castOrderIso h2).toEquiv _ _ fun _ ↦ rfl
    rw [heq, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [FoldableCode.joinCode, n, j.isLt]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [FoldableCode.joinCode, n]
  change (8 * (μ + 1) - 2 * (i + 1)) * 2 ^ (i + 1) ≤ hammingNorm (FoldableCode.joinCode wL wR)
  rw [hhn_join]
  have hmono : (8 * (μ + 1) - 2 * (i + 1)) * 2 ^ (i + 1) ≤
      2 * ((8 * (μ + 1) - 2 * i) * 2 ^ i) := by
    calc (8 * (μ + 1) - 2 * (i + 1)) * 2 ^ (i + 1)
        = (8 * (μ + 1) - 2 * (i + 1)) * (2 ^ i * 2) := by rw [pow_succ]
      _ ≤ (8 * (μ + 1) - 2 * i) * (2 ^ i * 2) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * ((8 * (μ + 1) - 2 * i) * 2 ^ i) := by ring
  by_cases hmL : mL = 0
  · have hmR : mR ≠ 0 := by
      intro hR
      apply hm
      rw [← joinHalves_split m]
      change joinHalves mL mR = 0
      rw [hmL, hR]
      funext idx
      simp [joinHalves]
    have hcL0 : cL = 0 := by dsimp [cL]; rw [hmL, map_zero]
    have hwL : hammingNorm wL = hammingNorm cR := by
      unfold hammingNorm; congr 1; ext j; simp [wL, hcL0]
    have hwR : hammingNorm wR = hammingNorm cR := by
      unfold hammingNorm; congr 1; ext j; simp [wR, hcL0]
    have hd : (8 * (μ + 1) - 2 * i) * 2 ^ i ≤ hammingNorm cR := hdist mR hmR; rw [hwL, hwR]; omega
  · by_cases hmR : mR = 0
    · have hcR0 : cR = 0 := by dsimp [cR]; rw [hmR, map_zero]
      have hwL : hammingNorm wL = hammingNorm cL := by
        unfold hammingNorm; congr 1; ext j; simp [wL, hcR0]
      have hwR : hammingNorm wR = hammingNorm cL := by
        unfold hammingNorm; congr 1; ext j; simp [wR, hcR0]
      have hd : (8 * (μ + 1) - 2 * i) * 2 ^ i ≤ hammingNorm cL := hdist mL hmL
      rw [hwL, hwR]; omega
    · let suppL : Finset (Fin n) := Finset.univ.filter fun j ↦ cL j ≠ 0
      let Coll : Finset (Fin n) := suppL.filter fun j ↦
        (t j : F) = cL j / cR j ∨ (t j : F) = -(cL j / cR j)
      have hColl_lt : Coll.card < r := by
        by_contra hge
        push Not at hge
        obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hge
        have ht_in : t ∈ BadAll := by
          refine Finset.mem_biUnion.mpr ⟨(mL, mR), Finset.mem_univ _, ?_⟩
          refine Finset.mem_biUnion.mpr
            ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩, ?_⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ t, fun j hj ↦ ?_⟩
          exact (Finset.mem_filter.mp (hSsub hj)).2
        exact ht_not_bad ht_in
      have hpoint : ∀ j ∈ suppL,
          (if j ∈ Coll then 1 else 2) ≤
            (if wL j ≠ 0 then 1 else 0) + (if wR j ≠ 0 then 1 else 0) := by
        intro j hj
        have hcLj : cL j ≠ 0 := (Finset.mem_filter.mp hj).2
        by_cases hjC : j ∈ Coll
        · simp only [hjC, ↓reduceIte]
          by_contra h0
          have hwL0 : wL j = 0 := by by_contra h; simp [h] at h0
          have hwR0 : wR j = 0 := by by_contra h; simp [h] at h0
          have h2cL : (2 : F) * cL j = 0 := by linear_combination hwL0 + hwR0
          exact (mul_ne_zero h2 hcLj) h2cL
        · simp only [hjC, ↓reduceIte]
          have hnotC : ¬ ((t j : F) = cL j / cR j ∨ (t j : F) = -(cL j / cR j)) := by
            intro h; exact hjC (Finset.mem_filter.mpr ⟨hj, h⟩)
          have hwL_ne : wL j ≠ 0 := by
            intro h0
            by_cases hcRj : cR j = 0
            · exact hcLj (by simpa [wL, hcRj] using h0)
            · apply hnotC; right
              field_simp [hcRj]
              linear_combination h0
          have hwR_ne : wR j ≠ 0 := by
            intro h0
            by_cases hcRj : cR j = 0
            · exact hcLj (by simpa [wR, hcRj] using h0)
            · apply hnotC; left
              rw [eq_div_iff hcRj]
              linear_combination -h0
          simp [hwL_ne, hwR_ne]
      have hsum_le : 2 * suppL.card - Coll.card ≤ hammingNorm wL + hammingNorm wR := by
        have h1 : ∑ j ∈ suppL, (if j ∈ Coll then (1 : ℕ) else 2) = 2 * suppL.card - Coll.card := by
          have hsub : Coll ⊆ suppL := Finset.filter_subset _ _
          have hadd : ∑ j ∈ suppL, (if j ∈ Coll then (1 : ℕ) else 2) + Coll.card =
              2 * suppL.card := by
            have hcol : Coll.card = ∑ j ∈ suppL, (if j ∈ Coll then (1 : ℕ) else 0) := by
              rw [Finset.sum_boole, Nat.cast_id]
              congr 1; ext j; simp only [Finset.mem_filter]
              exact ⟨fun h ↦ ⟨hsub h, h⟩, fun h ↦ h.2⟩
            rw [hcol, ← Finset.sum_add_distrib]
            calc ∑ j ∈ suppL, ((if j ∈ Coll then 1 else 2) + if j ∈ Coll then 1 else 0)
                = ∑ _j ∈ suppL, 2 := Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> rfl
              _ = 2 * suppL.card := by simp [mul_comm]
          omega
        rw [← h1]
        calc ∑ j ∈ suppL, (if j ∈ Coll then (1 : ℕ) else 2)
            ≤ ∑ j ∈ suppL, ((if wL j ≠ 0 then 1 else 0) + (if wR j ≠ 0 then 1 else 0)) :=
              Finset.sum_le_sum hpoint
          _ ≤ ∑ j : Fin n, ((if wL j ≠ 0 then 1 else 0) + (if wR j ≠ 0 then 1 else 0)) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
          _ = hammingNorm wL + hammingNorm wR := by
              rw [Finset.sum_add_distrib]; simp [hammingNorm, Finset.card_filter]
      have hsuppL : (c - 2 * i) * 2 ^ i ≤ suppL.card := by
        simpa [c, suppL, hammingNorm, cL] using hdist mL hmL
      have hgoal : (c - 2 * (i + 1)) * 2 ^ (i + 1) + r ≤ 2 * ((c - 2 * i) * 2 ^ i) := by
        rw [pow_succ]; dsimp [c, r]
        have h1 : 2 * (i + 1) ≤ 8 * (μ + 1) := by omega
        have h2' : 2 * i ≤ 8 * (μ + 1) := by omega
        zify [h1, h2']
        ring_nf
        linarith
      change (c - 2 * (i + 1)) * 2 ^ (i + 1) ≤ hammingNorm wL + hammingNorm wR
      omega

/-- **Probabilistic existence of good foldable codes over arbitrary odd-characteristic fields**:
for every `μ : ℕ` and finite field `F` with `(2 : F) ≠ 0` and `600 * (μ + 1) ^ 2 ≤ Fintype.card F`,
there exists `fc : FoldableCode F (8 * (μ + 1)) μ` whose encoding at every level `i ≤ μ` has
relative minimum distance at least `3 / 4` (`3 * (8 * (μ + 1) * 2 ^ i) ≤ 4 * hammingNorm`). -/
theorem exists_good_foldableCode {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (μ : ℕ) (hcard : 600 * (μ + 1) ^ 2 ≤ Fintype.card F) :
    ∃ fc : FoldableCode F (8 * (μ + 1)) μ,
      ∀ (i : ℕ) (hi : i ≤ μ) (m : Fin (2 ^ i) → F), m ≠ 0 →
        3 * (8 * (μ + 1) * 2 ^ i) ≤ 4 * hammingNorm (fc.encode i hi m) := by
  let c := 8 * (μ + 1)
  have hbuild : ∀ k : ℕ, k ≤ μ →
      ∃ fc : FoldableCode F c k,
        ∀ (i : ℕ) (hi : i ≤ k) (m : Fin (2 ^ i) → F), m ≠ 0 →
          (c - 2 * i) * 2 ^ i ≤ hammingNorm (fc.encode i hi m) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩, fun i hi m hm ↦ ?_⟩
      have hi0 : i = 0 := by omega
      subst hi0
      have hm0 : m 0 ≠ 0 := fun h0 ↦ hm (funext fun x ↦ by
        have hx : x = 0 := Fin.ext (by have := x.isLt; omega)
        rw [hx]; exact h0)
      have hhn : hammingNorm ((⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩ : FoldableCode F c 0).encode 0
          le_rfl m) = c := by
        unfold hammingNorm
        have hfilt : (Finset.univ.filter fun _ : Fin (c * 2 ^ 0) ↦ m 0 ≠ 0) = Finset.univ := by
          ext j; simp [hm0]
        change (Finset.univ.filter fun _ : Fin (c * 2 ^ 0) ↦ m 0 ≠ 0).card = c
        rw [hfilt, Finset.card_fin, pow_zero, mul_one]
      rw [hhn]; simp
    | succ k ih =>
      intro hk
      obtain ⟨fc, hfc⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨t, ht⟩ := exists_next_fold_diag h2 (Nat.lt_of_succ_le hk) hcard
        (fc.encode k le_rfl) (hfc k le_rfl)
      let fc' : FoldableCode F c (k + 1) :=
        { diag := fun j ↦
            if hj : j.val < k then fc.diag ⟨j.val, hj⟩
            else fun idx ↦ (t (idx.cast (by congr 1; congr 1; omega)) : F)
          diag_ne_zero := fun j idx ↦ by
            by_cases hj : j.val < k
            · simp [hj, fc.diag_ne_zero]
            · simp [hj, Units.ne_zero] }
      have henc_agree : ∀ (i : ℕ) (hi : i ≤ k) (m : Fin (2 ^ i) → F),
          fc'.encode i (Nat.le_trans hi (Nat.le_succ k)) m = fc.encode i hi m := by
        intro i
        induction i with
        | zero => intro _ _; rfl
        | succ i ihi =>
          intro hi m
          funext idx
          have hdi : fc'.diag ⟨i, Nat.lt_of_succ_le (Nat.le_trans hi (Nat.le_succ k))⟩ =
              fc.diag ⟨i, Nat.lt_of_succ_le hi⟩ := by
            funext j; simp [fc', Nat.lt_of_succ_le hi]
          simp only [FoldableCode.encode, LinearMap.coe_mk, AddHom.coe_mk, hdi,
            ihi (Nat.le_of_succ_le hi)]
      refine ⟨fc', fun i hi m hm ↦ ?_⟩
      by_cases hik : i ≤ k
      · rw [henc_agree i hik m]
        exact hfc i hik m hm
      · have hieq : i = k + 1 := by omega
        subst hieq
        have henc_top : fc'.encode (k + 1) le_rfl m =
            FoldableCode.joinCode
              (fun j ↦ fc.encode k le_rfl (splitLeft m) j +
                (t j : F) * fc.encode k le_rfl (splitRight m) j)
              (fun j ↦ fc.encode k le_rfl (splitLeft m) j -
                (t j : F) * fc.encode k le_rfl (splitRight m) j) := by
          funext idx
          have hdt : fc'.diag ⟨k, Nat.lt_succ_self k⟩ = fun j ↦ (t j : F) := by
            funext j; simp [fc']
          simp only [FoldableCode.encode, LinearMap.coe_mk, AddHom.coe_mk, henc_agree k le_rfl, hdt]
        rw [henc_top]; exact ht m hm
  obtain ⟨fc, hfc⟩ := hbuild μ le_rfl
  refine ⟨fc, fun i hi m hm ↦ ?_⟩
  have h1 := hfc i hi m hm
  have h2' : 3 * c ≤ 4 * (c - 2 * i) := by dsimp [c]; omega
  calc 3 * (c * 2 ^ i) = (3 * c) * 2 ^ i := by ring
    _ ≤ (4 * (c - 2 * i)) * 2 ^ i := Nat.mul_le_mul_right _ h2'
    _ = 4 * ((c - 2 * i) * 2 ^ i) := by ring
    _ ≤ 4 * hammingNorm (fc.encode i hi m) := Nat.mul_le_mul_left 4 h1

/-- A foldable code of positive relative minimum distance `δ > 0` with `c ≥ 1` is injective at
every level `i ≤ μ`. -/
theorem FoldableCode.injective_encode_of_relDist {F : Type u} [Field F] [DecidableEq F]
    {c μ : ℕ} (hc : 1 ≤ c) (fc : FoldableCode F c μ) {δ : ℝ} (hδ : 0 < δ)
    (hdist : ∀ (i : ℕ) (hi : i ≤ μ) (m : Fin (2 ^ i) → F), m ≠ 0 →
      δ * ((c * 2 ^ i : ℕ) : ℝ) ≤ (hammingNorm (fc.encode i hi m) : ℝ))
    (i : ℕ) (hi : i ≤ μ) : Function.Injective (fc.encode i hi) := by
  intro m₁ m₂ hEq
  by_contra hne
  have hsub : m₁ - m₂ ≠ 0 := sub_ne_zero.mpr hne
  have h0 : fc.encode i hi (m₁ - m₂) = 0 := by rw [map_sub, hEq, sub_self]
  have hbound := hdist i hi (m₁ - m₂) hsub; rw [h0, hammingNorm_zero, Nat.cast_zero] at hbound
  have hpos : (0 : ℝ) < δ * ((c * 2 ^ i : ℕ) : ℝ) := by positivity
  linarith

/-- A foldable code with relative minimum distance at least `δ` at every level satisfies
`δ ≤ encodingRelDist (fc.encode i hi)` at every level `i ≤ μ`. -/
theorem FoldableCode.le_encodingRelDist {F : Type u} [Field F] [DecidableEq F]
    {c μ : ℕ} (hc : 1 ≤ c) (fc : FoldableCode F c μ) {δ : ℝ}
    (hdist : ∀ (i : ℕ) (hi : i ≤ μ) (m : Fin (2 ^ i) → F), m ≠ 0 →
      δ * ((c * 2 ^ i : ℕ) : ℝ) ≤ (hammingNorm (fc.encode i hi m) : ℝ))
    (i : ℕ) (hi : i ≤ μ) :
    δ ≤ encodingRelDist (fc.encode i hi) := by
  have hδ1 : δ ≤ 1 := by
    have hne1 : (fun _ : Fin (2 ^ 0) ↦ (1 : F)) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    have hbd := hdist 0 (Nat.zero_le μ) (fun _ ↦ 1) hne1
    have hle : (hammingNorm (fc.encode 0 (Nat.zero_le μ) (fun _ ↦ 1)) : ℝ) ≤
        ((c * 2 ^ 0 : ℕ) : ℝ) := by
      exact_mod_cast (by
        unfold hammingNorm
        exact (Finset.card_filter_le Finset.univ _).trans_eq (Fintype.card_fin _) :
        hammingNorm (fc.encode 0 (Nat.zero_le μ) (fun _ ↦ 1)) ≤ c * 2 ^ 0)
    have hpos0 : (0 : ℝ) < ((c * 2 ^ 0 : ℕ) : ℝ) := by positivity
    nlinarith
  refine le_codeMinRelDist_of_forall hδ1 ?_
  rintro cw ⟨m₁, rfl⟩ cw' ⟨m₂, rfl⟩ hne
  have hmne : m₁ - m₂ ≠ 0 := sub_ne_zero.mpr fun h ↦ hne (congrArg _ h)
  have hhd : hammingDist (fc.encode i hi m₁) (fc.encode i hi m₂) =
      hammingNorm (fc.encode i hi (m₁ - m₂)) := by
    unfold hammingDist hammingNorm; congr 1; ext j; simp [map_sub, sub_eq_zero]
  have hbound := hdist i hi (m₁ - m₂) hmne; rw [← hhd] at hbound; rw [finRelHammingDist_eq_div]
  have hpos : (0 : ℝ) < ((c * 2 ^ i : ℕ) : ℝ) := by positivity
  exact (le_div_iff₀ hpos).mpr hbound

/-- A `(3 / 4)`-distance foldable code is injective at every level `i ≤ μ`. -/
theorem FoldableCode.injective_encode_of_good {F : Type u} [Field F] [DecidableEq F]
    {c μ : ℕ} (hc : 1 ≤ c) (fc : FoldableCode F c μ)
    (hgood : ∀ (i : ℕ) (hi : i ≤ μ) (m : Fin (2 ^ i) → F), m ≠ 0 →
      3 * (c * 2 ^ i) ≤ 4 * hammingNorm (fc.encode i hi m))
    (i : ℕ) (hi : i ≤ μ) : Function.Injective (fc.encode i hi) :=
  fc.injective_encode_of_relDist hc (by norm_num : (0 : ℝ) < 3 / 4) (fun j hj m hm ↦ by
    have h : (3 : ℝ) * ((c * 2 ^ j : ℕ) : ℝ) ≤ 4 * (hammingNorm (fc.encode j hj m) : ℝ) := by
      exact_mod_cast hgood j hj m hm
    linarith) i hi

/-- A `(3 / 4)`-distance foldable code has `encodingRelDist ≥ 3 / 4` at every level `i ≤ μ`. -/
theorem FoldableCode.three_fourths_le_encodingRelDist {F : Type u} [Field F] [DecidableEq F]
    {c μ : ℕ} (hc : 1 ≤ c) (fc : FoldableCode F c μ)
    (hgood : ∀ (i : ℕ) (hi : i ≤ μ) (m : Fin (2 ^ i) → F), m ≠ 0 →
      3 * (c * 2 ^ i) ≤ 4 * hammingNorm (fc.encode i hi m))
    (i : ℕ) (hi : i ≤ μ) :
    (3 : ℝ) / 4 ≤ encodingRelDist (fc.encode i hi) :=
  fc.le_encodingRelDist hc (fun j hj m hm ↦ by
    have h : (3 : ℝ) * ((c * 2 ^ j : ℕ) : ℝ) ≤ 4 * (hammingNorm (fc.encode j hj m) : ℝ) := by
      exact_mod_cast hgood j hj m hm
    linarith) i hi

/-! ### 4. One-Step BaseFold Proximity Preservation -/

/-- **General one-step folding proximity preservation**: for any foldable code with `c ≥ 1` and
relative minimum distance at least `δ` at every level, and any proximity threshold `γ > 0` with
`3 * γ ≤ δ`, at any level `i : Fin μ` and for any word `w : Fin (c * 2 ^ (i + 1)) → F`, at most
`⌈γ * (c * 2 ^ i)⌉₊` scalars `α ∈ F` satisfy
`relHammingDistSet (foldCode i α w) C_i < min (relHammingDistSet w C_{i+1}) γ`. -/
private lemma exists_correlatedAgreement_of_three_mul_lt {F ι : Type*} [Field F] [Fintype ι]
    [DecidableEq F] {C : Submodule F (ι → F)} {e : ℕ}
    (hmin : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 3 * e < hammingDist x y)
    (u₀ u₁ : ι → F) (S : Finset F) (hS : e + 1 < S.card)
    (hclose : ∀ z ∈ S, ∃ c ∈ C, hammingDist (u₀ + z • u₁) c ≤ e) :
    ∃ D' : Finset ι, Fintype.card ι - e ≤ D'.card ∧
      ∃ v₀ ∈ C, ∃ v₁ ∈ C, ∀ i ∈ D', u₀ i = v₀ i ∧ u₁ i = v₁ i := by
  classical
  obtain ⟨z₀, hz₀, z₁, hz₁, hz_ne⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
  obtain ⟨c₀, hc₀, hd₀⟩ := hclose z₀ hz₀
  obtain ⟨c₁, hc₁, hd₁⟩ := hclose z₁ hz₁
  have hsub_ne : z₁ - z₀ ≠ 0 := sub_ne_zero.2 hz_ne.symm
  let v₁ : ι → F := (z₁ - z₀)⁻¹ • (c₁ - c₀)
  let v₀ : ι → F := c₀ - z₀ • v₁
  have hv₁ : v₁ ∈ C := C.smul_mem _ (C.sub_mem hc₁ hc₀)
  have hv₀ : v₀ ∈ C := C.sub_mem hc₀ (C.smul_mem _ hv₁)
  have hv_z₀ : v₀ + z₀ • v₁ = c₀ := sub_add_cancel c₀ (z₀ • v₁)
  have hv_z₁ : v₀ + z₁ • v₁ = c₁ := by
    have h1 : (z₁ - z₀) • v₁ = c₁ - c₀ := by
      dsimp only [v₁]; rw [smul_smul, mul_inv_cancel₀ hsub_ne, one_smul]
    calc v₀ + z₁ • v₁ = c₀ + (z₁ - z₀) • v₁ := by rw [sub_smul]; dsimp only [v₀]; abel
      _ = c₀ + (c₁ - c₀) := by rw [h1]
      _ = c₁ := add_sub_cancel c₀ c₁
  let η₀ : ι → F := u₀ - v₀
  let η₁ : ι → F := u₁ - v₁
  let B : Finset ι := Finset.univ.filter fun i ↦ η₀ i ≠ 0 ∨ η₁ i ≠ 0
  have hdiff (z : F) (i : ι) : (u₀ + z • u₁) i - (v₀ + z • v₁) i = η₀ i + z • η₁ i := by
    simp only [η₀, η₁, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_sub]; abel
  have hnot_mem {i : ι} {za zb : F} (hne : za ≠ zb) (ha : η₀ i + za • η₁ i = 0)
      (hb : η₀ i + zb • η₁ i = 0) : i ∉ B := by
    have hdiff_smul : (za - zb) • η₁ i = 0 := by
      rw [sub_smul]
      simpa only [add_sub_add_left_eq_sub] using (show (η₀ i + za • η₁ i) - (η₀ i + zb • η₁ i) = 0
        by rw [ha, hb, sub_self])
    have hη₁ : η₁ i = 0 := (smul_eq_zero.mp hdiff_smul).resolve_left (sub_ne_zero.2 hne)
    have hη₀ : η₀ i = 0 := by simpa only [hη₁, smul_zero, add_zero] using ha
    simp [B, hη₀, hη₁]
  have hB_sub : B ⊆ (Finset.univ.filter fun i ↦ (u₀ + z₀ • u₁) i ≠ c₀ i) ∪
      (Finset.univ.filter fun i ↦ (u₀ + z₁ • u₁) i ≠ c₁ i) := by
    intro i hi; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra! hboth
    exact hnot_mem hz_ne (by rw [← hdiff, hv_z₀, hboth.1, sub_self])
      (by rw [← hdiff, hv_z₁, hboth.2, sub_self]) hi
  have hB_le : B.card ≤ 2 * e := by
    have hcard := (Finset.card_le_card hB_sub).trans (Finset.card_union_le _ _)
    change B.card ≤ hammingDist (u₀ + z₀ • u₁) c₀ + hammingDist (u₀ + z₁ • u₁) c₁ at hcard; omega
  have hdist_v (z : F) (hz : z ∈ S) : hammingDist (u₀ + z • u₁) (v₀ + z • v₁) ≤ e := by
    obtain ⟨cz, hcz, hdz⟩ := hclose z hz
    have hle_B : hammingDist (u₀ + z • u₁) (v₀ + z • v₁) ≤ B.card :=
      Finset.card_le_card fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, B] at hi ⊢
        by_contra! h0
        exact hi (by rw [← sub_eq_zero, hdiff z i, h0.1, h0.2, smul_zero, add_zero])
    have htri := hammingDist_triangle cz (u₀ + z • u₁) (v₀ + z • v₁)
    rw [hammingDist_comm cz (u₀ + z • u₁)] at htri
    have hceq : cz = v₀ + z • v₁ := by
      by_contra hne
      have := hmin cz hcz (v₀ + z • v₁) (C.add_mem hv₀ (C.smul_mem z hv₁)) hne; omega
    rwa [← hceq]
  have hzero_ge (z : F) (hz : z ∈ S) :
      B.card - e ≤ (B.filter fun i ↦ η₀ i + z • η₁ i = 0).card := by
    have hpart := Finset.card_filter_add_card_filter_not (s := B) (fun i ↦ η₀ i + z • η₁ i = 0)
    have hle : (B.filter fun i ↦ ¬ (η₀ i + z • η₁ i = 0)).card ≤
        hammingDist (u₀ + z • u₁) (v₀ + z • v₁) :=
      Finset.card_le_card fun i hi ↦ Finset.mem_filter.2 ⟨Finset.mem_univ i, fun h ↦
        (Finset.mem_filter.1 hi).2 (by rw [← hdiff z i, h, sub_self])⟩
    have := hdist_v z hz; omega
  have hroot_le (i : ι) (hi : i ∈ B) :
      (S.filter fun z ↦ η₀ i + z • η₁ i = 0).card ≤ 1 :=
    Finset.card_le_one.2 fun za hza zb hzb ↦ of_not_not fun hne ↦
      hnot_mem hne (Finset.mem_filter.1 hza).2 (Finset.mem_filter.1 hzb).2 hi
  have hsum_bound : S.card * (B.card - e) ≤ B.card := by
    have h1 := Finset.card_nsmul_le_sum S _ _ hzero_ge
    have h2 := Finset.sum_le_card_nsmul B _ 1 hroot_le
    simp only [smul_eq_mul, mul_one, Finset.card_filter] at h1 h2
    exact h1.trans (Finset.sum_comm.trans_le h2)
  have hB_le_e : B.card ≤ e := by
    by_contra! hgt
    have hpos : 1 ≤ B.card - e := Nat.sub_pos_of_lt hgt
    nlinarith only [hS, hsum_bound, hpos, Nat.sub_add_cancel hgt.le]
  refine ⟨Bᶜ, by rw [Finset.card_compl]; omega, v₀, hv₀, v₁, hv₁, fun i hi ↦ ?_⟩
  simp only [B, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_or, ne_eq,
    not_not] at hi
  exact ⟨sub_eq_zero.1 hi.1, sub_eq_zero.1 hi.2⟩
theorem card_bad_fold_le_of_relDist {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {c μ : ℕ} (hc : 1 ≤ c) (fc : FoldableCode F c μ)
    {δ γ : ℝ} (hγ : 0 < γ) (h3γ : 3 * γ ≤ δ)
    (hdist : ∀ (j : ℕ) (hj : j ≤ μ) (m : Fin (2 ^ j) → F), m ≠ 0 →
      δ * ((c * 2 ^ j : ℕ) : ℝ) ≤ (hammingNorm (fc.encode j hj m) : ℝ))
    (i : Fin μ) (w : Fin (c * 2 ^ (i.val + 1)) → F) :
    (Finset.univ.filter fun α : F ↦
      relHammingDistSet (fc.foldCode i α w) (fc.codeSubmodule i.val (Nat.le_of_lt i.isLt) : Set _) <
        min (relHammingDistSet w (fc.codeSubmodule (i.val + 1) i.isLt : Set _)) γ).card ≤
      ⌈γ * ((c * 2 ^ i.val : ℕ) : ℝ)⌉₊ := by
  classical
  let ni := c * 2 ^ i.val
  let hiLe : i.val ≤ μ := Nat.le_of_lt i.isLt
  let Ci := fc.codeSubmodule i.val hiLe
  let Cnext := fc.codeSubmodule (i.val + 1) i.isLt
  have hni_pos_nat : 0 < ni := by positivity
  have hni_pos : (0 : ℝ) < (ni : ℝ) := by exact_mod_cast hni_pos_nat
  obtain ⟨cw0, hcw0_mem, hcw0_eq⟩ := exists_mem_relHammingDistSet_eq (u := w) ⟨0, Cnext.zero_mem⟩
  let D := hammingDist w cw0
  have hD_rel : relHammingDistSet w (Cnext : Set _) =
      (D : ℝ) / ((c * 2 ^ (i.val + 1) : ℕ) : ℝ) := by
    rw [← hcw0_eq]; rfl
  rcases Nat.eq_zero_or_pos D with hD0 | hDpos
  · have hfilt_empty : (Finset.univ.filter fun α : F ↦
        relHammingDistSet (fc.foldCode i α w) (Ci : Set _) <
          min (relHammingDistSet w (Cnext : Set _)) γ) = ∅ := by
      ext α
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_lt]
      have h0 : relHammingDistSet w (Cnext : Set _) = 0 := by rw [hD_rel, hD0]; simp
      rw [h0, min_eq_left hγ.le]
      obtain ⟨v, _, hv⟩ := exists_mem_relHammingDistSet_eq (u := fc.foldCode i α w) ⟨0, Ci.zero_mem⟩
      rw [← hv]; exact finRelHammingDist_nonneg _ _
    rw [hfilt_empty, Finset.card_empty]; exact Nat.zero_le _
  · have hceil_pos : 0 < ⌈γ * (ni : ℝ)⌉₊ := Nat.ceil_pos.mpr (mul_pos hγ hni_pos)
    let emax := ⌈γ * (ni : ℝ)⌉₊ - 1
    have hemax_lt : (emax : ℝ) < γ * (ni : ℝ) := Nat.lt_ceil.mp (Nat.sub_one_lt_of_lt hceil_pos)
    let e := min ((D - 1) / 2) emax
    have he_le : e ≤ emax := Nat.min_le_right _ _
    have h2e_lt_D : 2 * e < D := by have h1 : e ≤ (D - 1) / 2 := Nat.min_le_left _ _; omega
    have hmin_Ci : ∀ x ∈ Ci, ∀ y ∈ Ci, x ≠ y → 3 * e < hammingDist x y := by
      rintro _ ⟨mx, rfl⟩ _ ⟨my, rfl⟩ hxy
      have hne : mx - my ≠ 0 := sub_ne_zero.mpr fun h ↦ hxy (congrArg _ h)
      have hhd : hammingDist (fc.encode i.val hiLe mx) (fc.encode i.val hiLe my) =
          hammingNorm (fc.encode i.val hiLe (mx - my)) := by
        unfold hammingDist hammingNorm; congr 1; ext j; simp [map_sub, sub_eq_zero]
      have hbound := hdist i.val hiLe (mx - my) hne; rw [← hhd] at hbound
      have he_real : (e : ℝ) ≤ (emax : ℝ) := by exact_mod_cast he_le
      have hreal : ((3 * e : ℕ) : ℝ) < (hammingDist (fc.encode i.val hiLe mx)
          (fc.encode i.val hiLe my) : ℝ) := by
        push_cast; have := mul_le_mul_of_nonneg_right h3γ hni_pos.le; linarith
      exact_mod_cast hreal
    let S := Finset.univ.filter fun α : F ↦
      relHammingDistSet (fc.foldCode i α w) (Ci : Set _) <
        min (relHammingDistSet w (Cnext : Set _)) γ
    have hS_le : S.card ≤ e + 1 := by
      by_contra hgt
      push Not at hgt
      have hclose : ∀ α ∈ S, ∃ cw ∈ Ci, hammingDist (fc.foldCode i α w) cw ≤ e := by
        intro α hα
        have hlt := (Finset.mem_filter.mp hα).2
        obtain ⟨cw, hcw_mem, hcw_eq⟩ :=
          exists_mem_relHammingDistSet_eq (u := fc.foldCode i α w) ⟨0, Ci.zero_mem⟩
        refine ⟨cw, hcw_mem, ?_⟩
        rw [← hcw_eq] at hlt; rw [finRelHammingDist_eq_div] at hlt
        have hlt1 : (hammingDist (fc.foldCode i α w) cw : ℝ) / (ni : ℝ) <
            (D : ℝ) / (2 * (ni : ℝ)) := by
          have hlen2 : ((c * 2 ^ (i.val + 1) : ℕ) : ℝ) = 2 * (ni : ℝ) := by
            dsimp [ni]; rw [pow_succ]; push_cast; ring
          rw [hD_rel, hlen2] at hlt; exact lt_of_lt_of_le hlt (min_le_left _ _)
        have hlt2 : (hammingDist (fc.foldCode i α w) cw : ℝ) / (ni : ℝ) < γ :=
          lt_of_lt_of_le hlt (min_le_right _ _)
        have hhd1 : 2 * hammingDist (fc.foldCode i α w) cw < D := by
          have hmul : (hammingDist (fc.foldCode i α w) cw : ℝ) * 2 < (D : ℝ) := by
            rw [div_lt_div_iff₀ hni_pos (by positivity)] at hlt1
            nlinarith
          exact_mod_cast (show ((2 * hammingDist (fc.foldCode i α w) cw : ℕ) : ℝ) < (D : ℝ) by
            push_cast; linarith)
        have hhd2 : hammingDist (fc.foldCode i α w) cw ≤ emax := by
          have hlt_mul : (hammingDist (fc.foldCode i α w) cw : ℝ) < γ * (ni : ℝ) :=
            (div_lt_iff₀ hni_pos).mp hlt2
          have hlt_ceil : hammingDist (fc.foldCode i α w) cw < ⌈γ * (ni : ℝ)⌉₊ :=
            Nat.lt_ceil.mpr hlt_mul
          omega
        dsimp [e]; omega
      have hclose' : ∀ α ∈ S, ∃ cw ∈ Ci,
          hammingDist (FoldableCode.evenPart w + α • (fc.oddPart i w - FoldableCode.evenPart w))
            cw ≤ e := by
        intro α hα; rw [← fc.foldCode_eq_affine i α w]; exact hclose α hα
      obtain ⟨D', hD'_card, v₀, hv₀, v₁, hv₁, hag⟩ :=
        exists_correlatedAgreement_of_three_mul_lt hmin_Ci
          (FoldableCode.evenPart w) (fc.oddPart i w - FoldableCode.evenPart w) S hgt hclose'
      have hv₀' := hv₀
      obtain ⟨mL, hmL⟩ := hv₀'
      obtain ⟨mR, hmR⟩ := Ci.add_mem hv₀ hv₁
      let mFull : Fin (2 ^ (i.val + 1)) → F := joinHalves mL mR
      let cwFull : Fin (c * 2 ^ (i.val + 1)) → F := fc.encode (i.val + 1) i.isLt mFull
      have hcwFull_mem : cwFull ∈ Cnext := ⟨mFull, rfl⟩
      let embL : Fin ni ↪ Fin (c * 2 ^ (i.val + 1)) :=
        ⟨fun j ↦ ⟨j.val, by
            have hpow : c * 2 ^ (i.val + 1) = ni + ni := by dsimp [ni]; rw [pow_succ]; ring
            omega⟩,
          fun a b h ↦ Fin.ext (congrArg (Fin.val (n := c * 2 ^ (i.val + 1))) h)⟩
      let embR : Fin ni ↪ Fin (c * 2 ^ (i.val + 1)) :=
        ⟨fun j ↦ ⟨ni + j.val, by
            have hpow : c * 2 ^ (i.val + 1) = ni + ni := by dsimp [ni]; rw [pow_succ]; ring
            omega⟩,
          fun a b h ↦ by
            have hv : ni + a.val = ni + b.val :=
              congrArg (Fin.val (n := c * 2 ^ (i.val + 1))) h
            exact Fin.ext (by omega)⟩
      have hdisagree_sub : (Finset.univ.filter fun idx : Fin (c * 2 ^ (i.val + 1)) ↦
            w idx ≠ cwFull idx) ⊆ D'ᶜ.map embL ∪ D'ᶜ.map embR := by
        intro idx hidx
        have hne : w idx ≠ cwFull idx := (Finset.mem_filter.mp hidx).2
        by_cases hlt : idx.val < ni
        · refine Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨idx.val, hlt⟩, ?_, by ext; rfl⟩)
          rw [Finset.mem_compl]
          intro hmem
          obtain ⟨h0, h1⟩ := hag ⟨idx.val, hlt⟩ hmem
          have hev_eq : FoldableCode.evenPart w ⟨idx.val, hlt⟩ =
              fc.encode i.val hiLe mL ⟨idx.val, hlt⟩ :=
            h0.trans (congrFun hmL.symm _)
          have hodd_eq : fc.oddPart i w ⟨idx.val, hlt⟩ =
              fc.encode i.val hiLe mR ⟨idx.val, hlt⟩ := by
            have hsum : FoldableCode.evenPart w ⟨idx.val, hlt⟩ +
                (fc.oddPart i w - FoldableCode.evenPart w) ⟨idx.val, hlt⟩ =
                (v₀ + v₁) ⟨idx.val, hlt⟩ := by rw [Pi.add_apply, h0, h1]
            have hodd_lhs : FoldableCode.evenPart w ⟨idx.val, hlt⟩ +
                (fc.oddPart i w - FoldableCode.evenPart w) ⟨idx.val, hlt⟩ =
                fc.oddPart i w ⟨idx.val, hlt⟩ := by simp [Pi.sub_apply]
            rw [hodd_lhs] at hsum; exact hsum.trans (congrFun hmR.symm _)
          have hw_eq : w idx = FoldableCode.evenPart w ⟨idx.val, hlt⟩ +
              fc.diag i ⟨idx.val, hlt⟩ * fc.oddPart i w ⟨idx.val, hlt⟩ := by
            have ht_ne : fc.diag i ⟨idx.val, hlt⟩ ≠ 0 := fc.diag_ne_zero i _
            simp only [FoldableCode.evenPart, FoldableCode.oddPart, FoldableCode.leftCode,
              FoldableCode.rightCode]
            have hL : w ⟨idx.val, by
                have hpow : c * 2 ^ (i.val + 1) = c * 2 ^ i.val + c * 2 ^ i.val := by
                  rw [pow_succ]; ring
                omega⟩ = w idx := by congr 1
            rw [hL]
            field_simp [h2, ht_ne]
            ring
          have hcw_eq : cwFull idx = fc.encode i.val hiLe mL ⟨idx.val, hlt⟩ +
              fc.diag i ⟨idx.val, hlt⟩ * fc.encode i.val hiLe mR ⟨idx.val, hlt⟩ := by
            simp only [cwFull, mFull, FoldableCode.encode, LinearMap.coe_mk, AddHom.coe_mk,
              splitLeft_joinHalves, splitRight_joinHalves, FoldableCode.joinCode,
              show idx.val < c * 2 ^ i.val from hlt, ↓reduceDIte]
          exact hne (by rw [hw_eq, hev_eq, hodd_eq, hcw_eq])
        · have hj_lt : idx.val - ni < ni := by
            have hpow : c * 2 ^ (i.val + 1) = ni + ni := by dsimp [ni]; rw [pow_succ]; ring
            have := idx.isLt; omega
          refine Finset.mem_union_right _
            (Finset.mem_map.mpr
              ⟨⟨idx.val - ni, hj_lt⟩, ?_, by ext; change ni + (idx.val - ni) = idx.val; omega⟩)
          rw [Finset.mem_compl]
          intro hmem
          obtain ⟨h0, h1⟩ := hag ⟨idx.val - ni, hj_lt⟩ hmem
          have hev_eq : FoldableCode.evenPart w ⟨idx.val - ni, hj_lt⟩ =
              fc.encode i.val hiLe mL ⟨idx.val - ni, hj_lt⟩ :=
            h0.trans (congrFun hmL.symm _)
          have hodd_eq : fc.oddPart i w ⟨idx.val - ni, hj_lt⟩ =
              fc.encode i.val hiLe mR ⟨idx.val - ni, hj_lt⟩ := by
            have hsum : FoldableCode.evenPart w ⟨idx.val - ni, hj_lt⟩ +
                (fc.oddPart i w - FoldableCode.evenPart w) ⟨idx.val - ni, hj_lt⟩ =
                (v₀ + v₁) ⟨idx.val - ni, hj_lt⟩ := by rw [Pi.add_apply, h0, h1]
            have hodd_lhs : FoldableCode.evenPart w ⟨idx.val - ni, hj_lt⟩ +
                (fc.oddPart i w - FoldableCode.evenPart w) ⟨idx.val - ni, hj_lt⟩ =
                fc.oddPart i w ⟨idx.val - ni, hj_lt⟩ := by simp [Pi.sub_apply]
            rw [hodd_lhs] at hsum; exact hsum.trans (congrFun hmR.symm _)
          have hw_eq : w idx = FoldableCode.evenPart w ⟨idx.val - ni, hj_lt⟩ -
              fc.diag i ⟨idx.val - ni, hj_lt⟩ * fc.oddPart i w ⟨idx.val - ni, hj_lt⟩ := by
            have ht_ne : fc.diag i ⟨idx.val - ni, hj_lt⟩ ≠ 0 := fc.diag_ne_zero i _
            simp only [FoldableCode.evenPart, FoldableCode.oddPart, FoldableCode.leftCode,
              FoldableCode.rightCode]
            have hR : w ⟨c * 2 ^ i.val + (idx.val - ni), by
                have hpow : c * 2 ^ (i.val + 1) = ni + ni := by dsimp [ni]; rw [pow_succ]; ring
                dsimp [ni]; omega⟩ = w idx := by
              congr 1; ext; dsimp [ni]; omega
            rw [hR]
            field_simp [h2, ht_ne]
            ring
          have hcw_eq : cwFull idx = fc.encode i.val hiLe mL ⟨idx.val - ni, hj_lt⟩ -
              fc.diag i ⟨idx.val - ni, hj_lt⟩ * fc.encode i.val hiLe mR ⟨idx.val - ni, hj_lt⟩ := by
            simp only [cwFull, mFull, FoldableCode.encode, LinearMap.coe_mk, AddHom.coe_mk,
              splitLeft_joinHalves, splitRight_joinHalves, FoldableCode.joinCode,
              show ¬ (idx.val < c * 2 ^ i.val) from hlt, ↓reduceDIte]
            rfl
          exact hne (by rw [hw_eq, hev_eq, hodd_eq, hcw_eq])
      have hhd_le : hammingDist w cwFull ≤ 2 * e := by
        have hcompl : D'ᶜ.card ≤ e := by
          have := Finset.card_add_card_compl D'
          simp only [Fintype.card_fin] at this hD'_card; omega
        calc hammingDist w cwFull
            ≤ (D'ᶜ.map embL ∪ D'ᶜ.map embR).card := Finset.card_le_card hdisagree_sub
          _ ≤ (D'ᶜ.map embL).card + (D'ᶜ.map embR).card := Finset.card_union_le _ _
          _ = D'ᶜ.card + D'ᶜ.card := by simp
          _ ≤ 2 * e := by omega
      have hD_le : D ≤ hammingDist w cwFull := by
        have hle := relHammingDistSet_le_of_mem (u := w) hcwFull_mem
        rw [hD_rel] at hle; rw [finRelHammingDist_eq_div] at hle
        have hpos2 : (0 : ℝ) < ((c * 2 ^ (i.val + 1) : ℕ) : ℝ) := by positivity
        rw [div_le_div_iff_of_pos_right hpos2] at hle
        exact_mod_cast hle
      omega
    exact hS_le.trans ((Nat.add_le_add_right he_le 1).trans_eq (Nat.sub_add_cancel hceil_pos))

/-- **One-step folding proximity preservation**: for a `(3 / 4)`-distance foldable code with
`c ≥ 8`, at any level `i : Fin μ` and for any word `w : Fin (c * 2 ^ (i + 1)) → F`, at most
`c * 2 ^ i / 8 + 1` scalars `α ∈ F` satisfy
`relHammingDistSet (foldCode i α w) C_i < min (relHammingDistSet w C_{i+1}) (1 / 8)`. -/
theorem card_bad_fold_le {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {c μ : ℕ} (hc : 8 ≤ c) (fc : FoldableCode F c μ)
    (hgood : ∀ (j : ℕ) (hj : j ≤ μ) (m : Fin (2 ^ j) → F), m ≠ 0 →
      3 * (c * 2 ^ j) ≤ 4 * hammingNorm (fc.encode j hj m))
    (i : Fin μ) (w : Fin (c * 2 ^ (i.val + 1)) → F) :
    (Finset.univ.filter fun α : F ↦
      relHammingDistSet (fc.foldCode i α w) (fc.codeSubmodule i.val (Nat.le_of_lt i.isLt) : Set _) <
        min (relHammingDistSet w (fc.codeSubmodule (i.val + 1) i.isLt : Set _))
          ((1 : ℝ) / 8)).card ≤ c * 2 ^ i.val / 8 + 1 := by
  refine (card_bad_fold_le_of_relDist h2 (by omega) fc (δ := 3 / 4) (γ := 1 / 8)
    (by norm_num) (by norm_num) (fun j hj m hm ↦ by
      have h : (3 : ℝ) * ((c * 2 ^ j : ℕ) : ℝ) ≤ 4 * (hammingNorm (fc.encode j hj m) : ℝ) := by
        exact_mod_cast hgood j hj m hm
      linarith) i w).trans (Nat.ceil_le.mpr ?_)
  have hreal : ((c * 2 ^ i.val : ℕ) : ℝ) ≤ 8 * ((c * 2 ^ i.val / 8 + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : c * 2 ^ i.val ≤ 8 * (c * 2 ^ i.val / 8 + 1))
  linarith
end PaperLib.Coding
