module

public import PaperLib.InformationTheory.Coding.ReedMuller.MinimumWeight
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

/-!
# Binary Square-Free Monomials, Monomial Codes, and Decreasing Monomial Sets

This module develops binary square-free monomial evaluation `InformationTheory.monomialEval` and
multivariate polynomial representatives `InformationTheory.monomialMvPoly`, binary and subchannel
index
bijections `InformationTheory.monomialEquivFin` and `InformationTheory.subchannelIndexEquiv`, binary
monomial codes
`InformationTheory.monomialCode`, reliability partial orders (`InformationTheory.monomialWeakLE`,
`InformationTheory.monomialShiftLE`, `InformationTheory.monomialRelLE`), decreasing monomial sets
`InformationTheory.IsDecreasingMonomialSet`, the exact minimum Hamming distance formula
$d(C(I)) = 2^{m - \max_{S \in I} |S|}$ for nonempty decreasing monomial sets, and concrete
non-Reed–Muller witnesses in $m = 4$ variables.

## Main declarations

* `InformationTheory.monomialEval`, `InformationTheory.monomialEval_def`,
  `InformationTheory.monomialEval_apply`,
  `InformationTheory.monomialEval_empty`, `InformationTheory.monomialEval_insert`,
  `InformationTheory.monomialEval_union_inter`,
  `InformationTheory.monomialEval_eq_monomialFun`,
  `InformationTheory.monomialEval_eq_flatIndicator_coordOneFlat`.
* `InformationTheory.monomialMvPoly`, `InformationTheory.monomialMvPoly_def`,
  `InformationTheory.monomialMvPoly_mem_reducedMvPolySubmodule`,
  `InformationTheory.eval_monomialMvPoly`,
  `InformationTheory.totalDegree_monomialMvPoly`, `InformationTheory.monomialEquivReducedExponents`,
  `InformationTheory.monomialEquivReducedExponents_apply`,
  `InformationTheory.monomialEquivReducedExponents_symm_apply`.
* `InformationTheory.monomialToNat`, `InformationTheory.monomialToNat_def`,
  `InformationTheory.monomialToNat_val`,
  `InformationTheory.natToMonomial`, `InformationTheory.natToMonomial_def`,
  `InformationTheory.mem_natToMonomial_iff`,
  `InformationTheory.natToMonomial_monomialToNat`, `InformationTheory.monomialToNat_natToMonomial`,
  `InformationTheory.monomialEquivFin`, `InformationTheory.monomialEquivFin_apply`,
  `InformationTheory.monomialEquivFin_symm_apply`, `InformationTheory.subchannelIndex`,
  `InformationTheory.subchannelIndex_def`,
  `InformationTheory.subchannelIndex_val`, `InformationTheory.subchannelIndex_involutive`,
  `InformationTheory.subchannelIndex_injective`, `InformationTheory.subchannelIndexEquiv`,
  `InformationTheory.subchannelIndexEquiv_apply`,
  `InformationTheory.subchannelIndexEquiv_symm_apply`.
* `InformationTheory.monomialCode`, `InformationTheory.monomialCode_def`,
  `InformationTheory.linearIndependent_monomialEval`,
  `InformationTheory.monomialEval_mem_monomialCode_iff`, `InformationTheory.finrank_monomialCode`,
  `InformationTheory.natCard_monomialCode`, `InformationTheory.monomialCode_mono`,
  `InformationTheory.monomialCode_le_reedMullerCode`,
  `InformationTheory.monomialCode_filter_card_le_eq_reedMullerCode`.
* `InformationTheory.monomialWeakLE`, `InformationTheory.monomialWeakLE_def`,
  `InformationTheory.monomialWeakLE_iff`,
  `InformationTheory.monomialWeakLE_refl`, `InformationTheory.monomialWeakLE_antisymm`,
  `InformationTheory.monomialWeakLE_trans`.
* `InformationTheory.monomialShiftLE`, `InformationTheory.monomialShiftLE_def`,
  `InformationTheory.monomialShiftLE_iff_orderEmb`, `InformationTheory.monomialShiftLE_refl`,
  `InformationTheory.monomialShiftLE_antisymm`, `InformationTheory.monomialShiftLE_trans`,
  `InformationTheory.monomialShiftLE_sum_le`, `InformationTheory.monomialShiftLE_sum_lt`.
* `InformationTheory.monomialRelLE`, `InformationTheory.monomialRelLE_def`,
  `InformationTheory.monomialRelLE_refl`,
  `InformationTheory.monomialRelLE_antisymm`, `InformationTheory.monomialRelLE_trans`,
  `InformationTheory.monomialRelLE_of_subset`, `InformationTheory.monomialRelLE_of_monomialShiftLE`,
  `InformationTheory.monomialRelLE_card_le`,
  `InformationTheory.monomialRelLE_iff_monomialShiftLE_of_card_eq`.
* `InformationTheory.IsDecreasingMonomialSet`, `InformationTheory.isDecreasingMonomialSet_def`,
  `InformationTheory.isDecreasingMonomialSet_iff`,
  `InformationTheory.isDecreasingMonomialSet_filter_card_le`,
  `InformationTheory.lowPrefix_mem_of_isDecreasing`, `InformationTheory.hammingNorm_monomialEval`,
  `InformationTheory.hammingMinDist_monomialCode`.
* `InformationTheory.subchannelIndex_pair_zero_one_four`,
  `InformationTheory.exampleDecreasingSetFour`,
  `InformationTheory.isDecreasingMonomialSet_exampleDecreasingSetFour`,
  `InformationTheory.finrank_monomialCode_exampleDecreasingSetFour`,
  `InformationTheory.nontrivial_monomialCode_exampleDecreasingSetFour`,
  `InformationTheory.hammingMinDist_monomialCode_exampleDecreasingSetFour`,
  `InformationTheory.monomialCode_exampleDecreasingSetFour_ne_reedMullerCode`.

## References

* Mohammad Rowshan, Vlad-Florin Dragoi, *Towards Weight Distribution-Aware Polar Codes*,
  arXiv:2506.15467 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial Submodule TauCeti
open scoped BigOperators

namespace InformationTheory

/-! ### 1. Binary square-free monomials and evaluation -/

section SquareFreeMonomials

/-- Evaluation function $x \mapsto \prod_{j \in S} x_j$ on $\mathbb{F}_2^m$ of the binary
square-free monomial indexed by $S \subseteq \mathrm{Fin}\, m$. -/
def monomialEval {m : ℕ} (S : Finset (Fin m)) (x : Fin m → ZMod 2) : ZMod 2 :=
  ∏ j ∈ S, x j

/-- Definitional formula for `InformationTheory.monomialEval`. -/
theorem monomialEval_def {m : ℕ} (S : Finset (Fin m)) :
    monomialEval S = fun x ↦ ∏ j ∈ S, x j :=
  (rfl)

/-- Pointwise evaluation formula for `InformationTheory.monomialEval`. -/
@[simp, grind =]
theorem monomialEval_apply {m : ℕ} (S : Finset (Fin m)) (x : Fin m → ZMod 2) :
    monomialEval S x = ∏ j ∈ S, x j :=
  (rfl)

/-- The empty subset evaluates to the constant function `1`. -/
@[simp]
theorem monomialEval_empty {m : ℕ} :
    monomialEval (∅ : Finset (Fin m)) = 1 := by
  ext x
  simp

/-- Inserting a fresh variable `j ∉ S` multiplies the evaluation by `x j`. -/
theorem monomialEval_insert {m : ℕ} {j : Fin m} {S : Finset (Fin m)} (hj : j ∉ S)
    (x : Fin m → ZMod 2) :
    monomialEval (insert j S) x = x j * monomialEval S x := by
  simp [monomialEval_apply, Finset.prod_insert hj]

/-- Multiplicative union–intersection identity for `InformationTheory.monomialEval`. -/
theorem monomialEval_union_inter {m : ℕ} (S T : Finset (Fin m)) :
    monomialEval (S ∪ T) * monomialEval (S ∩ T) = monomialEval S * monomialEval T := by
  ext x
  simp only [Pi.mul_apply, monomialEval_apply]
  exact Finset.prod_union_inter

/-- Bridge between `InformationTheory.monomialEval` and `TauCeti.monomialFun` on binary indicator
exponents. -/
theorem monomialEval_eq_monomialFun {m : ℕ} (S : Finset (Fin m)) :
    monomialEval S = monomialFun (ZMod 2) (fun j ↦ if j ∈ S then 1 else 0) := by
  classical
  ext x
  have hprod : (∏ j : Fin m, x j ^ (if j ∈ S then 1 else 0)) =
      ∏ j : Fin m, if j ∈ S then x j else 1 :=
    Finset.prod_congr rfl fun j _ ↦ by split_ifs <;> simp
  rw [monomialEval_apply, monomialFun_apply, hprod, ← Finset.prod_filter]
  simp

/-- Every binary square-free monomial evaluation `monomialEval S` equals the indicator vector of
the coordinate-one flat `coordOneFlat S`. -/
theorem monomialEval_eq_flatIndicator_coordOneFlat {m : ℕ}
    (S : Finset (Fin m)) :
    monomialEval S =
      flatIndicator (ZMod 2) (coordOneFlat S : Set (Fin m → ZMod 2)) :=
  (monomialEval_eq_monomialFun S).trans (monomialFun_indicator_eq_flatIndicator_coordOneFlat S)

/-- Multivariate polynomial representative $\prod_{j \in S} X_j$ in
`MvPolynomial (Fin m) (ZMod 2)`. -/
def monomialMvPoly {m : ℕ} (S : Finset (Fin m)) : MvPolynomial (Fin m) (ZMod 2) :=
  ∏ j ∈ S, MvPolynomial.X j

/-- Definitional formula for `InformationTheory.monomialMvPoly`. -/
theorem monomialMvPoly_def {m : ℕ} (S : Finset (Fin m)) :
    monomialMvPoly S = ∏ j ∈ S, MvPolynomial.X j :=
  (rfl)

private lemma monomialMvPoly_eq_monomial {m : ℕ} (S : Finset (Fin m)) :
    monomialMvPoly S =
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun j ↦ if j ∈ S then 1 else 0) (1 : ZMod 2) := by
  classical
  rw [monomialMvPoly_def, MvPolynomial.monomial_eq, map_one, one_mul,
    Finsupp.prod_fintype _ (fun j e ↦ (MvPolynomial.X j : MvPolynomial (Fin m) (ZMod 2)) ^ e)
      (fun _ ↦ pow_zero _)]
  simp_rw [Finsupp.equivFunOnFinite_symm_apply_apply]
  have hprod :
      (∏ j : Fin m, (MvPolynomial.X j : MvPolynomial (Fin m) (ZMod 2)) ^
          (if j ∈ S then 1 else 0)) =
        ∏ j : Fin m, if j ∈ S then (MvPolynomial.X j : MvPolynomial (Fin m) (ZMod 2)) else 1 :=
    Finset.prod_congr rfl fun j _ ↦ by split_ifs <;> simp
  rw [hprod, ← Finset.prod_filter]
  simp

/-- Every square-free monomial polynomial `monomialMvPoly S` lies in
`reducedMvPolySubmodule (ZMod 2) m`. -/
theorem monomialMvPoly_mem_reducedMvPolySubmodule {m : ℕ} (S : Finset (Fin m)) :
    monomialMvPoly S ∈ reducedMvPolySubmodule (ZMod 2) m := by
  classical
  rw [monomialMvPoly_eq_monomial, mem_reducedMvPolySubmodule_iff]
  intro d hd j
  have hd_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
  subst hd_eq
  rw [Finsupp.equivFunOnFinite_symm_apply_apply, ZMod.card]
  split_ifs <;> decide

/-- Evaluating `monomialMvPoly S` at `x : Fin m → ZMod 2` yields `monomialEval S x`. -/
theorem eval_monomialMvPoly {m : ℕ} (S : Finset (Fin m)) (x : Fin m → ZMod 2) :
    MvPolynomial.eval x (monomialMvPoly S) = monomialEval S x := by
  simp [monomialMvPoly_def, monomialEval_apply]

/-- The total degree of `monomialMvPoly S` equals `#S`. -/
@[simp]
theorem totalDegree_monomialMvPoly {m : ℕ} (S : Finset (Fin m)) :
    (monomialMvPoly S).totalDegree = #S := by
  classical
  rw [monomialMvPoly_eq_monomial, MvPolynomial.totalDegree_monomial _ (by decide),
    Finsupp.sum_fintype _ (fun _ e ↦ e) (fun _ ↦ rfl)]
  simp

/-- Equivalence between `Finset (Fin m)` and binary reduced exponent tuples
`{i // i ∈ reducedExponents 2 m}`. -/
def monomialEquivReducedExponents (m : ℕ) :
    Finset (Fin m) ≃ {i // i ∈ reducedExponents 2 m} where
  toFun S := ⟨fun j ↦ if j ∈ S then 1 else 0,
    mem_reducedExponents_iff.mpr fun j ↦ by split_ifs <;> decide⟩
  invFun i := Finset.univ.filter fun j : Fin m ↦ i.val j = 1
  left_inv S := by ext j; simp
  right_inv i := by
    ext j
    have hj := mem_reducedExponents_iff.mp i.property j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h
    · exact h.symm
    · omega

/-- Forward evaluation of `InformationTheory.monomialEquivReducedExponents`. -/
@[simp]
theorem monomialEquivReducedExponents_apply (m : ℕ) (S : Finset (Fin m)) :
    (monomialEquivReducedExponents m S : Fin m → ℕ) = fun j ↦ if j ∈ S then 1 else 0 :=
  (rfl)

/-- Inverse evaluation of `InformationTheory.monomialEquivReducedExponents`. -/
@[simp]
theorem monomialEquivReducedExponents_symm_apply (m : ℕ)
    (i : {i // i ∈ reducedExponents 2 m}) :
    (monomialEquivReducedExponents m).symm i = Finset.univ.filter fun j : Fin m ↦ i.val j = 1 :=
  (rfl)

end SquareFreeMonomials

/-! ### 2. Binary representation and sub-channel index bijection -/

section BinaryAndSubchannelIndex

private lemma sum_two_pow_fin (m : ℕ) : ∑ j : Fin m, 2 ^ (j : ℕ) = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [ih, pow_succ]
    omega

/-- Binary integer encoding $S \mapsto \sum_{j \in S} 2^j \in \mathrm{Fin}(2^m)$. -/
def monomialToNat {m : ℕ} (S : Finset (Fin m)) : Fin (2 ^ m) :=
  ⟨∑ j ∈ S, 2 ^ (j : ℕ), by
    have hle : ∑ j ∈ S, 2 ^ (j : ℕ) ≤ ∑ j : Fin m, 2 ^ (j : ℕ) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [sum_two_pow_fin] at hle
    omega⟩

/-- Definitional formula for `InformationTheory.monomialToNat`. -/
theorem monomialToNat_def {m : ℕ} (S : Finset (Fin m)) :
    monomialToNat S = ⟨∑ j ∈ S, 2 ^ (j : ℕ), (monomialToNat S).isLt⟩ :=
  (rfl)

/-- Underlying natural number of `monomialToNat S`. -/
@[simp, grind =]
theorem monomialToNat_val {m : ℕ} (S : Finset (Fin m)) :
    (monomialToNat S).val = ∑ j ∈ S, 2 ^ (j : ℕ) :=
  (rfl)

/-- Decoding an index $i \in \mathrm{Fin}(2^m)$ to its binary support
$\{j \in \mathrm{Fin}\, m \mid \mathrm{testBit}(i, j)\}$. -/
def natToMonomial {m : ℕ} (i : Fin (2 ^ m)) : Finset (Fin m) :=
  Finset.univ.filter fun j : Fin m ↦ Nat.testBit i.val j.val

/-- Definitional formula for `InformationTheory.natToMonomial`. -/
theorem natToMonomial_def {m : ℕ} (i : Fin (2 ^ m)) :
    natToMonomial i = Finset.univ.filter fun j : Fin m ↦ Nat.testBit i.val j.val :=
  (rfl)

/-- Membership criterion for `InformationTheory.natToMonomial`. -/
@[simp, grind =]
theorem mem_natToMonomial_iff {m : ℕ} {i : Fin (2 ^ m)} {j : Fin m} :
    j ∈ natToMonomial i ↔ Nat.testBit i.val j.val = true := by
  simp [natToMonomial]

private lemma monomialToNat_val_succ {m : ℕ} (S : Finset (Fin (m + 1))) :
    (monomialToNat S).val =
      (if (0 : Fin (m + 1)) ∈ S then 1 else 0) +
        2 * (monomialToNat (Finset.univ.filter fun k : Fin m ↦ k.succ ∈ S)).val := by
  classical
  let S' : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ k.succ ∈ S
  have hf : S = Finset.univ.filter (· ∈ S) := by ext j; simp
  conv_lhs => rw [monomialToNat_val, hf, Finset.sum_filter, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ]
  congr 1
  have hf' : S' = Finset.univ.filter (· ∈ S') := by ext k; simp
  have hS' : (monomialToNat S').val =
      ∑ k : Fin m, if k.succ ∈ S then 2 ^ (k : ℕ) else 0 := by
    rw [monomialToNat_val, hf', Finset.sum_filter]
    simp [S']
  rw [hS', Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k.succ ∈ S <;> simp [hk, pow_succ, mul_comm]

/-- Decoding `monomialToNat S` recovers `S`. -/
@[simp]
theorem natToMonomial_monomialToNat :
    ∀ {m : ℕ} (S : Finset (Fin m)), natToMonomial (monomialToNat S) = S
  | 0, S => Subsingleton.elim _ _
  | m + 1, S => by
    let S' : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ k.succ ∈ S
    have ih := natToMonomial_monomialToNat S'
    have hval := monomialToNat_val_succ S
    let N : ℕ := (monomialToNat S').val
    ext j
    rw [mem_natToMonomial_iff]
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · rw [hval, Fin.val_zero, Nat.testBit_zero]
      by_cases h0 : (0 : Fin (m + 1)) ∈ S <;> simp [h0]
    · rw [hval, Fin.val_succ, Nat.testBit_succ]
      have hk_iff : k.succ ∈ S ↔ k ∈ S' := by simp [S']
      rw [hk_iff, ← ih, mem_natToMonomial_iff]
      have hdiv :
          ((if (0 : Fin (m + 1)) ∈ S then 1 else 0) + 2 * (monomialToNat S').val) / 2 =
            (monomialToNat S').val := by
        split_ifs <;> omega
      rw [hdiv]

/-- Encoding `natToMonomial i` recovers `i`. -/
@[simp]
theorem monomialToNat_natToMonomial :
    ∀ {m : ℕ} (i : Fin (2 ^ m)), monomialToNat (natToMonomial i) = i
  | 0, i => by
    ext
    have hi : i.val < 2 ^ 0 := i.isLt
    simp at hi; omega
  | m + 1, i => by
    let k : ℕ := i.val
    have hk : k < 2 ^ (m + 1) := i.isLt
    rw [pow_succ'] at hk
    let q : Fin (2 ^ m) := ⟨i.val / 2, Nat.div_lt_of_lt_mul hk⟩
    have ih := congrArg Fin.val (monomialToNat_natToMonomial q)
    dsimp [q] at ih
    ext
    rw [monomialToNat_val_succ]
    have h0 : (0 : Fin (m + 1)) ∈ natToMonomial i ↔ i.val % 2 = 1 := by
      rw [mem_natToMonomial_iff, Fin.val_zero, Nat.testBit_zero]; simp
    have hsub : (Finset.univ.filter fun k : Fin m ↦ k.succ ∈ natToMonomial i) =
        natToMonomial q := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_natToMonomial_iff,
        Fin.val_succ, q, Nat.testBit_succ]
    rw [hsub, ih]
    have hmod := Nat.mod_lt i.val (by omega : 0 < 2)
    have hdiv := Nat.div_add_mod i.val 2
    by_cases hmem : (0 : Fin (m + 1)) ∈ natToMonomial i
    · have hm1 : i.val % 2 = 1 := h0.mp hmem
      simp [hmem]; omega
    · have hm0 : i.val % 2 = 0 := by
        have hne : i.val % 2 ≠ 1 := fun h ↦ hmem (h0.mpr h)
        omega
      simp [hmem]; omega

/-- Binary-representation equivalence `Finset (Fin m) ≃ Fin (2 ^ m)`. -/
def monomialEquivFin (m : ℕ) : Finset (Fin m) ≃ Fin (2 ^ m) where
  toFun := monomialToNat
  invFun := natToMonomial
  left_inv := natToMonomial_monomialToNat
  right_inv := monomialToNat_natToMonomial

/-- Forward evaluation of `InformationTheory.monomialEquivFin`. -/
@[simp]
theorem monomialEquivFin_apply (m : ℕ) (S : Finset (Fin m)) :
    monomialEquivFin m S = monomialToNat S :=
  (rfl)

/-- Inverse evaluation of `InformationTheory.monomialEquivFin`. -/
@[simp]
theorem monomialEquivFin_symm_apply (m : ℕ) (i : Fin (2 ^ m)) :
    (monomialEquivFin m).symm i = natToMonomial i :=
  (rfl)

/-- Subchannel index $i(S) = 2^m - 1 - \sum_{j \in S} 2^j \in \mathrm{Fin}(2^m)$ associated to a
binary square-free monomial $S \subseteq \mathrm{Fin}\, m$. -/
def subchannelIndex {m : ℕ} (S : Finset (Fin m)) : Fin (2 ^ m) :=
  monomialEquivFin m (Finset.univ \ S)

/-- Definitional formula for `InformationTheory.subchannelIndex`. -/
theorem subchannelIndex_def {m : ℕ} (S : Finset (Fin m)) :
    subchannelIndex S = monomialEquivFin m (Finset.univ \ S) :=
  (rfl)

/-- Explicit natural-number formula `(subchannelIndex S).1 = 2 ^ m - 1 - (monomialToNat S).1`. -/
theorem subchannelIndex_val {m : ℕ} (S : Finset (Fin m)) :
    (subchannelIndex S).val = 2 ^ m - 1 - (monomialToNat S).val := by
  rw [subchannelIndex_def, monomialEquivFin_apply, monomialToNat_val, monomialToNat_val]
  have hsdiff := Finset.sum_sdiff (Finset.subset_univ S) (f := fun j : Fin m ↦ 2 ^ (j : ℕ))
  rw [sum_two_pow_fin] at hsdiff
  omega

/-- Subchannel index complementation `i ↦ subchannelIndex (natToMonomial i)` is involutive. -/
theorem subchannelIndex_involutive {m : ℕ} :
    Function.Involutive (fun i : Fin (2 ^ m) ↦ subchannelIndex (natToMonomial i)) := by
  intro i
  ext
  simp only [subchannelIndex_val, monomialToNat_natToMonomial]
  have hi : i.val < 2 ^ m := i.isLt
  omega

/-- `InformationTheory.subchannelIndex` is injective on `Finset (Fin m)`. -/
theorem subchannelIndex_injective {m : ℕ} :
    Function.Injective (subchannelIndex (m := m)) := by
  intro S T hST
  have hdiff : Finset.univ \ S = Finset.univ \ T := (monomialEquivFin m).injective hST
  simpa using congrArg (fun U : Finset (Fin m) ↦ Finset.univ \ U) hdiff

/-- Subchannel-index bijection `Finset (Fin m) ≃ Fin (2 ^ m)`. -/
def subchannelIndexEquiv (m : ℕ) : Finset (Fin m) ≃ Fin (2 ^ m) where
  toFun := subchannelIndex
  invFun i := Finset.univ \ natToMonomial i
  left_inv S := by simp [subchannelIndex]
  right_inv i := by simp [subchannelIndex]

/-- Forward evaluation of `InformationTheory.subchannelIndexEquiv`. -/
@[simp]
theorem subchannelIndexEquiv_apply (m : ℕ) (S : Finset (Fin m)) :
    subchannelIndexEquiv m S = subchannelIndex S :=
  (rfl)

/-- Inverse evaluation of `InformationTheory.subchannelIndexEquiv`. -/
@[simp]
theorem subchannelIndexEquiv_symm_apply (m : ℕ) (i : Fin (2 ^ m)) :
    (subchannelIndexEquiv m).symm i = Finset.univ \ natToMonomial i :=
  (rfl)

end BinaryAndSubchannelIndex

/-! ### 3. Binary monomial codes -/

section MonomialCodes

/-- The binary **monomial code** $C(I) \subseteq \mathbb{F}_2^{\mathbb{F}_2^m}$ generated by a
finite family $I \subseteq \mathcal{P}(\mathrm{Fin}\, m)$ of square-free monomials. -/
def monomialCode {m : ℕ} (I : Finset (Finset (Fin m))) :
    LinearCode (ZMod 2) (Fin m → ZMod 2) :=
  Submodule.span (ZMod 2)
    ((monomialEval : Finset (Fin m) → (Fin m → ZMod 2) → ZMod 2) ''
      (I : Set (Finset (Fin m))))

/-- Definitional formula for `InformationTheory.monomialCode`. -/
theorem monomialCode_def {m : ℕ} (I : Finset (Finset (Fin m))) :
    monomialCode I =
      Submodule.span (ZMod 2)
        ((monomialEval : Finset (Fin m) → (Fin m → ZMod 2) → ZMod 2) ''
          (I : Set (Finset (Fin m)))) :=
  (rfl)

/-- The square-free monomial evaluation functions `monomialEval S` (`S : Finset (Fin m)`) are
$\mathbb{F}_2$-linearly independent. -/
theorem linearIndependent_monomialEval (m : ℕ) :
    LinearIndependent (ZMod 2)
      (monomialEval : Finset (Fin m) → (Fin m → ZMod 2) → ZMod 2) := by
  let e : Finset (Fin m) ≃ {i // i ∈ reducedExponents (Fintype.card (ZMod 2)) m} :=
    (monomialEquivReducedExponents m).trans
      (Equiv.subtypeEquivRight fun i ↦ by rw [ZMod.card 2])
  have hcomp : (monomialEval : Finset (Fin m) → (Fin m → ZMod 2) → ZMod 2) =
      (monomialFunBasis (ZMod 2) m) ∘ e := by
    ext S x
    rw [Function.comp_apply, monomialFunBasis_apply, monomialEval_eq_monomialFun]
    rfl
  rw [hcomp]
  exact (monomialFunBasis (ZMod 2) m).linearIndependent.comp e e.injective

private def monomialCodeBasis {m : ℕ} (I : Finset (Finset (Fin m))) :
    Module.Basis {S // S ∈ I} (ZMod 2) (monomialCode I) := by
  have hli : LinearIndependent (ZMod 2) (fun S : {S // S ∈ I} ↦ monomialEval S.val) :=
    (linearIndependent_monomialEval m).comp Subtype.val Subtype.val_injective
  have hspan : Submodule.span (ZMod 2) (Set.range fun S : {S // S ∈ I} ↦ monomialEval S.val) =
      monomialCode I := by
    rw [monomialCode_def]
    congr 1
    ext g
    simp
  exact (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan)

/-- A square-free monomial `monomialEval S` belongs to `monomialCode I` if and only if
`S ∈ I`. -/
@[simp, grind =]
theorem monomialEval_mem_monomialCode_iff {m : ℕ} {I : Finset (Finset (Fin m))}
    {S : Finset (Fin m)} :
    monomialEval S ∈ monomialCode I ↔ S ∈ I := by
  classical
  refine ⟨fun hmem ↦ ?_, fun hS ↦ ?_⟩
  · rw [monomialCode_def, Finsupp.mem_span_image_iff_linearCombination] at hmem
    rcases hmem with ⟨c, hc_supp, hc_eq⟩
    have hc_eq' : c = Finsupp.single S 1 :=
      (linearIndependent_monomialEval m) (by simpa using hc_eq)
    have hS_supp : S ∈ c.support := by simp [hc_eq']
    exact hc_supp hS_supp
  · rw [monomialCode_def]
    exact Submodule.subset_span ⟨S, hS, rfl⟩

/-- Dimension of `monomialCode I` over `ZMod 2`: `Module.finrank (ZMod 2) (monomialCode I) = #I`. -/
@[simp]
theorem finrank_monomialCode {m : ℕ} (I : Finset (Finset (Fin m))) :
    Module.finrank (ZMod 2) (monomialCode I) = #I := by
  rw [Module.finrank_eq_card_basis (monomialCodeBasis I), Fintype.card_coe]

/-- Cardinality of `monomialCode I`: `Nat.card (monomialCode I) = 2 ^ #I`. -/
@[simp]
theorem natCard_monomialCode {m : ℕ} (I : Finset (Finset (Fin m))) :
    Nat.card (monomialCode I) = 2 ^ #I := by
  rw [Nat.card_congr (monomialCodeBasis I).equivFun.toEquiv, Nat.card_fun, Nat.card_zmod,
    Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Monotonicity of `monomialCode` under inclusion of monomial sets. -/
@[gcongr]
theorem monomialCode_mono {m : ℕ} {I J : Finset (Finset (Fin m))} (h : I ⊆ J) :
    monomialCode I ≤ monomialCode J := by
  rw [monomialCode_def, monomialCode_def]
  exact Submodule.span_mono (Set.image_mono h)

/-- Every monomial code whose generating sets all have cardinality at most `r` is contained in
`reedMullerCode (ZMod 2) (r : ℤ) m`. -/
theorem monomialCode_le_reedMullerCode {m r : ℕ} {I : Finset (Finset (Fin m))}
    (hI : ∀ S ∈ I, S.card ≤ r) :
    monomialCode I ≤ reedMullerCode (ZMod 2) (r : ℤ) m := by
  rw [monomialCode_def, Submodule.span_le]
  rintro _ ⟨S, hS, rfl⟩
  rw [monomialEval_eq_monomialFun]
  refine monomialFun_mem_reedMullerCode (ZMod 2) (monomialEquivReducedExponents m S).property ?_
  have hsum : (∑ j : Fin m, (if j ∈ S then (1 : ℕ) else 0)) = S.card := by
    rw [← Finset.sum_filter]; simp
  rw [← Nat.cast_sum, hsum]
  exact Int.ofNat_le.mpr (hI S hS)

/-- The binary Reed–Muller code $\mathcal{R}_2(r, m)$ coincides with the monomial code generated
by all subsets $S \subseteq \mathrm{Fin}\, m$ of cardinality at most `r`. -/
theorem monomialCode_filter_card_le_eq_reedMullerCode (m r : ℕ) :
    monomialCode (Finset.univ.filter fun S : Finset (Fin m) ↦ S.card ≤ r) =
      reedMullerCode (ZMod 2) (r : ℤ) m := by
  refine le_antisymm
    (monomialCode_le_reedMullerCode fun S hS ↦ (Finset.mem_filter.mp hS).2) ?_
  rw [reedMullerCode_def, Submodule.span_le]
  rintro _ ⟨i, hi, rfl⟩
  rcases mem_reducedExponentsLE_iff.mp hi with ⟨hlt, hisum⟩
  rw [ZMod.card] at hlt
  rw [← Nat.cast_sum] at hisum
  let S : Finset (Fin m) := (monomialEquivReducedExponents m).symm
    ⟨i, mem_reducedExponents_iff.mpr hlt⟩
  have hfun : monomialFun (ZMod 2) i = monomialEval S := by
    rw [monomialEval_eq_monomialFun]
    congr 1
    exact congrArg Subtype.val ((monomialEquivReducedExponents m).right_inv
      ⟨i, mem_reducedExponents_iff.mpr hlt⟩).symm
  rw [hfun, SetLike.mem_coe, monomialEval_mem_monomialCode_iff, Finset.mem_filter]
  refine ⟨Finset.mem_univ S, ?_⟩
  have hcard : S.card = ∑ j : Fin m, i j := by
    have hsum_eq : ∑ j : Fin m, (if j ∈ S then (1 : ℕ) else 0) = ∑ j : Fin m, i j :=
      Finset.sum_congr rfl fun j _ ↦ by
        have hj := hlt j
        simp only [S, monomialEquivReducedExponents_symm_apply, Finset.mem_filter,
          Finset.mem_univ, true_and]
        split_ifs with h <;> omega
    rw [← hsum_eq, ← Finset.sum_filter]; simp
  omega

end MonomialCodes

/-! ### 4. Reliability partial orders and decreasing monomial sets -/

section ReliabilityOrders

/-- Weak monomial order $f \preceq_{\mathrm{w}} g$ given by subset inclusion $f \subseteq g$. -/
def monomialWeakLE {m : ℕ} (f g : Finset (Fin m)) : Prop :=
  f ⊆ g

/-- Definitional formula for `InformationTheory.monomialWeakLE`. -/
theorem monomialWeakLE_def {m : ℕ} (f g : Finset (Fin m)) :
    monomialWeakLE f g = (f ⊆ g) :=
  (rfl)

/-- Equivalence between `monomialWeakLE f g` and `f ⊆ g`. -/
@[simp, grind =]
theorem monomialWeakLE_iff {m : ℕ} {f g : Finset (Fin m)} :
    monomialWeakLE f g ↔ f ⊆ g :=
  (Iff.rfl)

/-- Reflexivity of `InformationTheory.monomialWeakLE`. -/
theorem monomialWeakLE_refl {m : ℕ} (f : Finset (Fin m)) : monomialWeakLE f f :=
  Subset.rfl

/-- Antisymmetry of `InformationTheory.monomialWeakLE`. -/
theorem monomialWeakLE_antisymm {m : ℕ} {f g : Finset (Fin m)}
    (hfg : monomialWeakLE f g) (hgf : monomialWeakLE g f) : f = g :=
  Subset.antisymm hfg hgf

/-- Transitivity of `InformationTheory.monomialWeakLE`. -/
theorem monomialWeakLE_trans {m : ℕ} {f g h : Finset (Fin m)}
    (hfg : monomialWeakLE f g) (hgh : monomialWeakLE g h) : monomialWeakLE f h :=
  Subset.trans hfg hgh

/-- Equal-degree shift order $f \preceq_{\mathrm{sh}} g$: `#f = #g` and for every threshold
`t : Fin m`, `#(g.filter (· ≤ t)) ≤ #(f.filter (· ≤ t))`. -/
def monomialShiftLE {m : ℕ} (f g : Finset (Fin m)) : Prop :=
  f.card = g.card ∧ ∀ t : Fin m, (g.filter (· ≤ t)).card ≤ (f.filter (· ≤ t)).card

/-- Definitional formula for `InformationTheory.monomialShiftLE`. -/
theorem monomialShiftLE_def {m : ℕ} (f g : Finset (Fin m)) :
    monomialShiftLE f g =
      (f.card = g.card ∧ ∀ t : Fin m, (g.filter (· ≤ t)).card ≤ (f.filter (· ≤ t)).card) :=
  (rfl)

private lemma card_filter_lt_eq (m k : ℕ) :
    (Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < k).card = min k m := by
  have himg : (Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < k) =
      Finset.univ.image (Fin.castLE (Nat.min_le_right k m)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun hj ↦ ⟨⟨j.val, lt_min hj j.isLt⟩, rfl⟩, fun ⟨i, hi⟩ ↦ ?_⟩
    rw [← hi, Fin.val_castLE]
    exact lt_of_lt_of_le i.isLt (Nat.min_le_left k m)
  rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_univ,
    Fintype.card_fin]

private lemma card_filter_le_orderEmb {m n : ℕ} {s : Finset (Fin m)} (h : s.card = n)
    (t : Fin m) :
    (s.filter (· ≤ t)).card =
      (Finset.univ.filter fun k : Fin n ↦ s.orderEmbOfFin h k ≤ t).card := by
  have himg : s.filter (· ≤ t) =
      (Finset.univ.filter fun k : Fin n ↦ s.orderEmbOfFin h k ≤ t).image (s.orderEmbOfFin h) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hxs, hxt⟩ ↦ ?_, fun ⟨k, hkt, hkx⟩ ↦ hkx ▸ ⟨Finset.orderEmbOfFin_mem s h k, hkt⟩⟩
    have hmem : x ∈ Set.range (s.orderEmbOfFin h) := by rw [Finset.range_orderEmbOfFin]; exact hxs
    rcases hmem with ⟨k, rfl⟩
    exact ⟨k, hxt, rfl⟩
  rw [himg, Finset.card_image_of_injective _ (s.orderEmbOfFin h).injective]

private lemma card_filter_le_orderEmb_self {m n : ℕ} {s : Finset (Fin m)} (h : s.card = n)
    (k : Fin n) :
    (s.filter (· ≤ s.orderEmbOfFin h k)).card = k.val + 1 := by
  rw [card_filter_le_orderEmb h]
  have hfilt : (Finset.univ.filter fun k' : Fin n ↦ s.orderEmbOfFin h k' ≤ s.orderEmbOfFin h k) =
      Finset.univ.filter fun k' : Fin n ↦ (k' : ℕ) < k.val + 1 := by
    ext k'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, (s.orderEmbOfFin h).le_iff_le,
      Fin.le_def]
    exact Nat.lt_succ_iff.symm
  rw [hfilt, card_filter_lt_eq]
  omega

/-- Coordinatewise order-embedding characterization of `InformationTheory.monomialShiftLE`:
`monomialShiftLE f g` holds if and only if `#f = #g` and the `k`-th smallest element of `f` is
at most the `k`-th smallest element of `g` for every `k : Fin f.card`. -/
theorem monomialShiftLE_iff_orderEmb {m : ℕ} {f g : Finset (Fin m)} :
    monomialShiftLE f g ↔
      ∃ hcard : f.card = g.card,
        ∀ k : Fin f.card, f.orderEmbOfFin rfl k ≤ g.orderEmbOfFin hcard.symm k := by
  refine ⟨fun ⟨hcard, ht⟩ ↦ ⟨hcard, fun k ↦ ?_⟩, fun ⟨hcard, hk⟩ ↦ ⟨hcard, fun t ↦ ?_⟩⟩
  · by_contra hnot
    have hlt : g.orderEmbOfFin hcard.symm k < f.orderEmbOfFin rfl k := lt_of_not_ge hnot
    have hle_card := ht (g.orderEmbOfFin hcard.symm k)
    rw [card_filter_le_orderEmb_self hcard.symm k, card_filter_le_orderEmb rfl] at hle_card
    have hsub : (Finset.univ.filter fun k' : Fin f.card ↦
          f.orderEmbOfFin rfl k' ≤ g.orderEmbOfFin hcard.symm k) ⊆
        Finset.univ.filter fun k' : Fin f.card ↦ (k' : ℕ) < k.val := by
      intro k' hk'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk' ⊢
      exact (f.orderEmbOfFin rfl).lt_iff_lt.mp (lt_of_le_of_lt hk' hlt)
    have hbound := (Finset.card_le_card hsub).trans (card_filter_lt_eq f.card k.val).le
    omega
  · rw [card_filter_le_orderEmb hcard.symm t, card_filter_le_orderEmb rfl t]
    exact Finset.card_le_card fun k' hk' ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk' ⊢
      exact (hk k').trans hk'

/-- Reflexivity of `InformationTheory.monomialShiftLE`. -/
theorem monomialShiftLE_refl {m : ℕ} (f : Finset (Fin m)) : monomialShiftLE f f :=
  ⟨rfl, fun _ ↦ le_rfl⟩

/-- Transitivity of `InformationTheory.monomialShiftLE`. -/
theorem monomialShiftLE_trans {m : ℕ} {f g h : Finset (Fin m)}
    (hfg : monomialShiftLE f g) (hgh : monomialShiftLE g h) : monomialShiftLE f h :=
  ⟨hfg.1.trans hgh.1, fun t ↦ (hgh.2 t).trans (hfg.2 t)⟩

private lemma sum_orderEmbOfFin {m n : ℕ} (s : Finset (Fin m)) (h : s.card = n) :
    ∑ i ∈ s, (i : ℕ) = ∑ k : Fin n, (s.orderEmbOfFin h k : ℕ) := by
  rw [← Finset.sum_coe_sort s (fun i ↦ (i : ℕ))]
  exact (Fintype.sum_equiv (s.orderIsoOfFin h).toEquiv _ _ fun _ ↦ rfl).symm

/-- Monotonicity of coordinate sums under `InformationTheory.monomialShiftLE`. -/
theorem monomialShiftLE_sum_le {m : ℕ} {f g : Finset (Fin m)}
    (h : monomialShiftLE f g) :
    ∑ i ∈ f, (i : ℕ) ≤ ∑ j ∈ g, (j : ℕ) := by
  obtain ⟨hcard, hk⟩ := monomialShiftLE_iff_orderEmb.mp h
  rw [sum_orderEmbOfFin f rfl, sum_orderEmbOfFin g hcard.symm]
  exact Finset.sum_le_sum fun k _ ↦ hk k

/-- Strict monotonicity of coordinate sums under `InformationTheory.monomialShiftLE` for distinct
sets. -/
theorem monomialShiftLE_sum_lt {m : ℕ} {f g : Finset (Fin m)}
    (h : monomialShiftLE f g) (hne : f ≠ g) :
    ∑ i ∈ f, (i : ℕ) < ∑ j ∈ g, (j : ℕ) := by
  obtain ⟨hcard, hk⟩ := monomialShiftLE_iff_orderEmb.mp h
  rw [sum_orderEmbOfFin f rfl, sum_orderEmbOfFin g hcard.symm]
  have hex :
      ∃ k : Fin f.card, (f.orderEmbOfFin rfl k : ℕ) < (g.orderEmbOfFin hcard.symm k : ℕ) := by
    by_contra hall
    push Not at hall
    have heq_emb : ∀ k : Fin f.card, f.orderEmbOfFin rfl k = g.orderEmbOfFin hcard.symm k :=
      fun k ↦ le_antisymm (hk k) (hall k)
    apply hne
    ext x
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin f rfl,
      ← Finset.mem_coe, ← Finset.range_orderEmbOfFin g hcard.symm]
    simp only [Set.mem_range]
    exact exists_congr fun k ↦ by rw [heq_emb k]
  rcases hex with ⟨k₀, hk₀⟩
  exact Finset.sum_lt_sum (fun k _ ↦ hk k) ⟨k₀, Finset.mem_univ k₀, hk₀⟩

/-- Antisymmetry of `InformationTheory.monomialShiftLE`. -/
theorem monomialShiftLE_antisymm {m : ℕ} {f g : Finset (Fin m)}
    (hfg : monomialShiftLE f g) (hgf : monomialShiftLE g f) : f = g := by
  by_contra hne
  have h1 := monomialShiftLE_sum_lt hfg hne
  have h2 := monomialShiftLE_sum_lt hgf (Ne.symm hne)
  omega

/-- Combined reliability partial order $f \preceq g$ on square-free monomials: there exists
`gStar` such that $f \preceq_{\mathrm{sh}} g^*$ and $g^* \subseteq g$. -/
def monomialRelLE {m : ℕ} (f g : Finset (Fin m)) : Prop :=
  ∃ gStar : Finset (Fin m), monomialShiftLE f gStar ∧ gStar ⊆ g

/-- Definitional formula for `InformationTheory.monomialRelLE`. -/
theorem monomialRelLE_def {m : ℕ} (f g : Finset (Fin m)) :
    monomialRelLE f g = ∃ gStar : Finset (Fin m), monomialShiftLE f gStar ∧ gStar ⊆ g :=
  (rfl)

/-- Reflexivity of `InformationTheory.monomialRelLE`. -/
theorem monomialRelLE_refl {m : ℕ} (f : Finset (Fin m)) : monomialRelLE f f :=
  ⟨f, monomialShiftLE_refl f, Subset.rfl⟩

/-- Subset inclusion implies `InformationTheory.monomialRelLE`. -/
theorem monomialRelLE_of_subset {m : ℕ} {f g : Finset (Fin m)} (h : f ⊆ g) :
    monomialRelLE f g :=
  ⟨f, monomialShiftLE_refl f, h⟩

/-- The equal-degree shift order implies `InformationTheory.monomialRelLE`. -/
theorem monomialRelLE_of_monomialShiftLE {m : ℕ} {f g : Finset (Fin m)}
    (h : monomialShiftLE f g) : monomialRelLE f g :=
  ⟨g, h, Subset.rfl⟩

/-- Cardinality monotonicity under `InformationTheory.monomialRelLE`. -/
theorem monomialRelLE_card_le {m : ℕ} {f g : Finset (Fin m)} (h : monomialRelLE f g) :
    f.card ≤ g.card := by
  rcases h with ⟨gStar, hsh, hsub⟩
  exact hsh.1.symm ▸ Finset.card_le_card hsub

/-- On sets of equal cardinality, `InformationTheory.monomialRelLE` coincides with
`InformationTheory.monomialShiftLE`. -/
theorem monomialRelLE_iff_monomialShiftLE_of_card_eq {m : ℕ} {f g : Finset (Fin m)}
    (hcard : f.card = g.card) :
    monomialRelLE f g ↔ monomialShiftLE f g := by
  refine ⟨fun ⟨gStar, hsh, hsub⟩ ↦ ?_, monomialRelLE_of_monomialShiftLE⟩
  have hgStar_card : gStar.card = g.card := hsh.1.symm.trans hcard
  have heq : gStar = g := Finset.eq_of_subset_of_card_le hsub hgStar_card.ge
  exact heq ▸ hsh

/-- Antisymmetry of `InformationTheory.monomialRelLE`. -/
theorem monomialRelLE_antisymm {m : ℕ} {f g : Finset (Fin m)}
    (hfg : monomialRelLE f g) (hgf : monomialRelLE g f) : f = g := by
  have hcard : f.card = g.card :=
    le_antisymm (monomialRelLE_card_le hfg) (monomialRelLE_card_le hgf)
  exact monomialShiftLE_antisymm
    ((monomialRelLE_iff_monomialShiftLE_of_card_eq hcard).mp hfg)
    ((monomialRelLE_iff_monomialShiftLE_of_card_eq hcard.symm).mp hgf)

private lemma card_image_filter_le {m n : ℕ} (K : Finset (Fin n)) (φ : Fin n ↪o Fin m)
    (t : Fin m) :
    ((K.image φ).filter (· ≤ t)).card = (K.filter fun k ↦ φ k ≤ t).card := by
  have heq : (K.image φ).filter (· ≤ t) = (K.filter fun k ↦ φ k ≤ t).image φ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image]
    exact ⟨fun ⟨⟨k, hk, hky⟩, hyt⟩ ↦ ⟨k, ⟨hk, hky.symm ▸ hyt⟩, hky⟩,
      fun ⟨k, ⟨hk, hkt⟩, hky⟩ ↦ ⟨⟨k, hk, hky⟩, hky ▸ hkt⟩⟩
  rw [heq, Finset.card_image_of_injective _ φ.injective]

/-- Transitivity of `InformationTheory.monomialRelLE`. -/
theorem monomialRelLE_trans {m : ℕ} {f g h : Finset (Fin m)}
    (hfg : monomialRelLE f g) (hgh : monomialRelLE g h) : monomialRelLE f h := by
  rcases hfg with ⟨gStar, hfg_sh, hgStar_sub⟩
  rcases hgh with ⟨hStar, hgh_sh, hhStar_sub⟩
  obtain ⟨hcard, hk⟩ := monomialShiftLE_iff_orderEmb.mp hgh_sh
  let K : Finset (Fin g.card) :=
    Finset.univ.filter fun k : Fin g.card ↦ g.orderEmbOfFin rfl k ∈ gStar
  let hStar' : Finset (Fin m) := K.image (hStar.orderEmbOfFin hcard.symm)
  have hgStar_eq : gStar = K.image (g.orderEmbOfFin rfl) := by
    ext x
    simp only [K, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hx ↦ ?_, fun ⟨k, hk_mem, hkx⟩ ↦ hkx ▸ hk_mem⟩
    have hx' : x ∈ Set.range (g.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hgStar_sub hx
    rcases hx' with ⟨k, rfl⟩
    exact ⟨k, hx, rfl⟩
  have hsh' : monomialShiftLE gStar hStar' := by
    refine ⟨?_, fun t ↦ ?_⟩
    · rw [hgStar_eq, Finset.card_image_of_injective _ (g.orderEmbOfFin rfl).injective,
        Finset.card_image_of_injective _ (hStar.orderEmbOfFin hcard.symm).injective]
    · rw [hgStar_eq, card_image_filter_le K (hStar.orderEmbOfFin hcard.symm) t,
        card_image_filter_le K (g.orderEmbOfFin rfl) t]
      exact Finset.card_le_card fun k hk' ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hk').1, (hk k).trans (Finset.mem_filter.mp hk').2⟩
  have hhStar'_sub : hStar' ⊆ h := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
    exact hhStar_sub (Finset.orderEmbOfFin_mem hStar hcard.symm k)
  exact ⟨hStar', monomialShiftLE_trans hfg_sh hsh', hhStar'_sub⟩

/-- A family $I \subseteq \mathcal{P}(\mathrm{Fin}\, m)$ is a **decreasing monomial set** if it is
closed downward under `InformationTheory.monomialRelLE`: `f ∈ I → monomialRelLE g f → g ∈ I`. -/
def IsDecreasingMonomialSet {m : ℕ} (I : Finset (Finset (Fin m))) : Prop :=
  ∀ ⦃f g : Finset (Fin m)⦄, f ∈ I → monomialRelLE g f → g ∈ I

/-- Definitional formula for `InformationTheory.IsDecreasingMonomialSet`. -/
theorem isDecreasingMonomialSet_def {m : ℕ} (I : Finset (Finset (Fin m))) :
    IsDecreasingMonomialSet I =
      ∀ ⦃f g : Finset (Fin m)⦄, f ∈ I → monomialRelLE g f → g ∈ I :=
  (rfl)

/-- Characterization of `InformationTheory.IsDecreasingMonomialSet`. -/
theorem isDecreasingMonomialSet_iff {m : ℕ} {I : Finset (Finset (Fin m))} :
    IsDecreasingMonomialSet I ↔
      ∀ ⦃f g : Finset (Fin m)⦄, f ∈ I → monomialRelLE g f → g ∈ I :=
  (Iff.rfl)

/-- The Reed–Muller monomial family `{S : Finset (Fin m) | S.card ≤ r}` is a decreasing monomial
set. -/
theorem isDecreasingMonomialSet_filter_card_le (m r : ℕ) :
    IsDecreasingMonomialSet
      (Finset.univ.filter fun S : Finset (Fin m) ↦ S.card ≤ r) := by
  intro f g hf hgf
  rw [Finset.mem_filter] at hf ⊢
  exact ⟨Finset.mem_univ g, (monomialRelLE_card_le hgf).trans hf.2⟩

/-- In a decreasing monomial set `I`, every member `f ∈ I` dominates the low-index prefix
`Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < f.card)`, which therefore also belongs to `I`. -/
theorem lowPrefix_mem_of_isDecreasing {m : ℕ} {I : Finset (Finset (Fin m))}
    (hdec : IsDecreasingMonomialSet I) {f : Finset (Fin m)} (hf : f ∈ I) :
    Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < f.card) ∈ I := by
  let P : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < f.card
  have hf_le : f.card ≤ m := by simpa using Finset.card_le_univ f
  have hshift : monomialShiftLE P f := by
    refine ⟨by rw [card_filter_lt_eq, min_eq_left hf_le], fun t ↦ ?_⟩
    have hP_filt : P.filter (· ≤ t) =
        Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < min f.card (t.val + 1) := by
      ext j; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, lt_min_iff]
      omega
    have huniv_filt : (Finset.univ.filter (· ≤ t)).card = t.val + 1 := by
      have heq : Finset.univ.filter (· ≤ t) =
          Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < t.val + 1 := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
        exact Nat.lt_succ_iff.symm
      rw [heq, card_filter_lt_eq]; omega
    rw [hP_filt, card_filter_lt_eq, min_eq_left (by omega)]
    exact le_min (Finset.card_filter_le f _)
      ((Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ f))).trans_eq
        huniv_filt)
  exact hdec hf (monomialRelLE_of_monomialShiftLE hshift)

/-- The Hamming weight of `monomialEval S` in $\mathbb{F}_2^m$ equals `2 ^ (m - S.card)`. -/
@[simp]
theorem hammingNorm_monomialEval {m : ℕ} (S : Finset (Fin m)) :
    hammingNorm (monomialEval S) = 2 ^ (m - S.card) := by
  rw [monomialEval_eq_flatIndicator_coordOneFlat, hammingNorm_flatIndicator,
    ncard_affineSubspace_eq_pow_finrank_direction
      (coordOneFlat_def S ▸ coordAffineSubspace_nonempty S 1),
    finrank_direction_coordOneFlat]

/-- **Minimum Hamming distance of decreasing monomial codes**: if `I` is a nonempty decreasing
monomial set in `m` variables, then `monomialCode I` has minimum Hamming distance
`2 ^ (m - I.sup Finset.card)`. -/
theorem hammingMinDist_monomialCode {m : ℕ} {I : Finset (Finset (Fin m))}
    (hI : I.Nonempty) (hdec : IsDecreasingMonomialSet I) :
    Set.hammingMinDist (monomialCode I : Set ((Fin m → ZMod 2) → ZMod 2)) =
      2 ^ (m - I.sup Finset.card) := by
  let r : ℕ := I.sup Finset.card
  have hrm : r ≤ m := Finset.sup_le fun S _ ↦ by simpa using Finset.card_le_univ S
  have hsub_rm : monomialCode I ≤ reedMullerCode (ZMod 2) (r : ℤ) m :=
    monomialCode_le_reedMullerCode fun S hS ↦ Finset.le_sup hS
  obtain ⟨f, hf, hsup⟩ := Finset.exists_mem_eq_sup I hI Finset.card
  let P : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < f.card
  have hP_mem : P ∈ I := lowPrefix_mem_of_isDecreasing hdec hf
  have hw_mem : monomialEval P ∈ monomialCode I := monomialEval_mem_monomialCode_iff.mpr hP_mem
  have hP_card : P.card = r := by
    have hf_le : f.card ≤ m := by simpa using Finset.card_le_univ f
    rw [card_filter_lt_eq, min_eq_left hf_le, ← hsup]
  have hw_norm : hammingNorm (monomialEval P) = 2 ^ (m - r) := by
    rw [hammingNorm_monomialEval, hP_card]
  have hw0 : monomialEval P ≠ 0 := fun hzero ↦ by
    rw [hzero, hammingNorm_zero] at hw_norm
    exact (Nat.pos_iff_ne_zero.mp (by positivity : 0 < 2 ^ (m - r))) hw_norm.symm
  have hne_bot : (monomialCode I).toAddSubgroup ≠ ⊥ := fun hbot ↦ by
    have hmem' : monomialEval P ∈ (monomialCode I).toAddSubgroup := hw_mem
    rw [hbot, AddSubgroup.mem_bot] at hmem'
    exact hw0 hmem'
  refine le_antisymm ?_ ?_
  · rw [← hw_norm]
    exact Set.hammingMinDist_le_hammingNorm (monomialCode I).zero_mem hw_mem hw0
  · exact (Set.le_hammingMinDist_iff_hammingNorm hne_bot).mpr fun c hc hc0 ↦
      le_hammingNorm_of_mem_reedMullerCode_zmod_two hrm (hsub_rm hc) hc0

end ReliabilityOrders

/-! ### 5. Concrete non-degenerate witnesses -/

section ConcreteWitnesses

/-- Concrete subchannel-index witness in `m = 4` variables: `subchannelIndex {0, 1} = ⟨12, _⟩`. -/
theorem subchannelIndex_pair_zero_one_four :
    subchannelIndex ({0, 1} : Finset (Fin 4)) = ⟨12, by decide⟩ := by
  ext
  simp only [subchannelIndex_val, monomialToNat_val]
  decide

/-- A concrete `7`-element decreasing monomial set in `m = 4` variables of maximum degree `2`:
`{∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}}`. -/
def exampleDecreasingSetFour : Finset (Finset (Fin 4)) :=
  {∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}}

/-- `exampleDecreasingSetFour` is a decreasing monomial set. -/
theorem isDecreasingMonomialSet_exampleDecreasingSetFour :
    IsDecreasingMonomialSet exampleDecreasingSetFour := by
  intro f g hf hgf
  have hcard := monomialRelLE_card_le hgf
  have hf_card : f.card ≤ 2 := by fin_cases hf <;> decide
  have hg_card : g.card ≤ 2 := hcard.trans hf_card
  by_cases hg1 : g.card ≤ 1
  · have hsub : ∀ s : Finset (Fin 4), s.card ≤ 1 → s ∈ exampleDecreasingSetFour := by decide
    exact hsub g hg1
  · have hg2 : g.card = 2 := by omega
    have hf2 : f.card = 2 := by omega
    have hf_sum : ∑ i ∈ f, (i : ℕ) ≤ 2 := by
      fin_cases hf <;> simp at hf2 <;> decide
    have hsh : monomialShiftLE g f :=
      (monomialRelLE_iff_monomialShiftLE_of_card_eq (hg2.trans hf2.symm)).mp hgf
    have hsum_le : ∑ i ∈ g, (i : ℕ) ≤ 2 := (monomialShiftLE_sum_le hsh).trans hf_sum
    have hmem : ∀ s : Finset (Fin 4), s.card = 2 → (∑ i ∈ s, (i : ℕ)) ≤ 2 →
        s ∈ exampleDecreasingSetFour := by
      decide
    exact hmem g hg2 hsum_le

/-- The monomial code of `exampleDecreasingSetFour` has dimension `7`. -/
theorem finrank_monomialCode_exampleDecreasingSetFour :
    Module.finrank (ZMod 2) (monomialCode exampleDecreasingSetFour) = 7 := by
  rw [finrank_monomialCode]
  decide

/-- The monomial code of `exampleDecreasingSetFour` is `Nontrivial`. -/
theorem nontrivial_monomialCode_exampleDecreasingSetFour :
    Nontrivial (monomialCode exampleDecreasingSetFour) :=
  (Module.finrank_pos_iff (R := ZMod 2)).mp
    (by rw [finrank_monomialCode_exampleDecreasingSetFour]; omega)

/-- The monomial code of `exampleDecreasingSetFour` has minimum Hamming distance `4`. -/
theorem hammingMinDist_monomialCode_exampleDecreasingSetFour :
    Set.hammingMinDist
        (monomialCode exampleDecreasingSetFour : Set ((Fin 4 → ZMod 2) → ZMod 2)) = 4 := by
  have hne : exampleDecreasingSetFour.Nonempty := ⟨∅, by decide⟩
  rw [hammingMinDist_monomialCode hne isDecreasingMonomialSet_exampleDecreasingSetFour]
  have hsup : exampleDecreasingSetFour.sup Finset.card = 2 := by decide
  rw [hsup]
  decide

private lemma finrank_reedMullerCode_four_nat (r : ℕ) :
    Module.finrank (ZMod 2) (reedMullerCode (ZMod 2) (r : ℤ) 4) =
      #(Finset.univ.filter fun S : Finset (Fin 4) ↦ S.card ≤ r) := by
  rw [← monomialCode_filter_card_le_eq_reedMullerCode 4 r, finrank_monomialCode]

/-- The monomial code of `exampleDecreasingSetFour` is not equal to any binary Reed–Muller code
$\mathcal{R}_2(r, 4)$. -/
theorem monomialCode_exampleDecreasingSetFour_ne_reedMullerCode :
    ∀ r : ℤ, monomialCode exampleDecreasingSetFour ≠ reedMullerCode (ZMod 2) r 4 := by
  intro r heq
  have hdim : Module.finrank (ZMod 2) (monomialCode exampleDecreasingSetFour) =
      Module.finrank (ZMod 2) (reedMullerCode (ZMod 2) r 4) := by
    rw [heq]
  rw [finrank_monomialCode_exampleDecreasingSetFour] at hdim
  rcases le_or_gt r 1 with hr1 | hr2
  · have hle := Submodule.finrank_mono
      (reedMullerCode_mono (ZMod 2) (by omega : r ≤ ((1 : ℕ) : ℤ)) 4)
    have hrm1 : Module.finrank (ZMod 2) (reedMullerCode (ZMod 2) ((1 : ℕ) : ℤ) 4) = 5 := by
      rw [finrank_reedMullerCode_four_nat 1]; decide
    omega
  · have hle := Submodule.finrank_mono
      (reedMullerCode_mono (ZMod 2) (by omega : ((2 : ℕ) : ℤ) ≤ r) 4)
    have hrm2 : Module.finrank (ZMod 2) (reedMullerCode (ZMod 2) ((2 : ℕ) : ℤ) 4) = 11 := by
      rw [finrank_reedMullerCode_four_nat 2]; decide
    omega

end ConcreteWitnesses

end InformationTheory
