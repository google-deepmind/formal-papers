module

public import PaperLib.NumberTheory.FunctionField.PolyArith
public import TauCeti.FieldTheory.GaloisGroups.Discriminant.Basic
public import TauCeti.FieldTheory.GaloisGroups.Symmetric.Basic

import Mathlib.Tactic.NormNum.IsSquare

/-!
# Alternating Galois Group Containment and Monic Coefficient Polynomials

This module develops paper-independent algebraic infrastructure for monic polynomials specified
by coefficient sequences or finite coefficient tuples together with the alternating-group Galois
containment predicate `Polynomial.ContainsAlternatingGaloisGroup`, proved strictly under standard
Lean axioms:

1. **Monic polynomials from coefficient sequences (`Polynomial.monicOfCoeffs`) and finite tuples
   (`Polynomial.monicOfFinCoeffs`)**: constructs `X ^ n + ∑ k < n, C (c k) * X ^ k` over any
   semiring `R` with `@[simp, grind =]` API for coefficients, monicity, degree, base change,
   extensionality, and membership in `Polynomial.monicPolysOfNatDegree`.
2. **Alternating-group containment (`Polynomial.ContainsAlternatingGaloisGroup`)**: built directly
   on `Polynomial.HasFullSymmetricGaloisGroup` and the discriminant test
   `Polynomial.Separable.isSquare_discr_iff_range_le_alternatingGroup`. Proves the characteristic
   `≠ 2` bridge `hasFullSymmetricGaloisGroup_of_containsAlternating_of_not_isSquare_discr`,
   the converse `not_isSquare_discr_of_hasFullSymmetricGaloisGroup` for degrees `n ≥ 2`, the
   modular discriminant reduction `isSquare_discr_map_zmod_of_isSquare`, and the integral union
   reduction `not_containsAlternating_or_isSquare_discr_of_not_hasFullSymmetric`.
3. **Concrete rational witnesses**: verifies that `X ^ 2 - 2 : ℚ[X]` satisfies
   `ContainsAlternatingGaloisGroup`, `¬ IsSquare discr`, and `HasFullSymmetricGaloisGroup`, while
   `X ^ 2 - 1 : ℚ[X]` has square discriminant and fails `HasFullSymmetricGaloisGroup`.

## Main declarations

* `Polynomial.monicOfCoeffs`, `Polynomial.monicOfCoeffs_def`, `Polynomial.monicOfCoeffs_zero`,
  `Polynomial.coeff_monicOfCoeffs`, `Polynomial.monicOfCoeffs_monic`,
  `Polynomial.natDegree_monicOfCoeffs`, `Polynomial.monicOfCoeffs_map`,
  `Polynomial.monicOfCoeffs_eq_iff`, `Polynomial.monicOfCoeffs_mem_monicPolysOfNatDegree`.
* `Polynomial.monicOfFinCoeffs`, `Polynomial.monicOfFinCoeffs_def`,
  `Polynomial.monicOfFinCoeffs_eq_monicOfCoeffs`, `Polynomial.coeff_monicOfFinCoeffs`,
  `Polynomial.monicOfFinCoeffs_monic`, `Polynomial.natDegree_monicOfFinCoeffs`,
  `Polynomial.monicOfFinCoeffs_map`.
* `Polynomial.ContainsAlternatingGaloisGroup`, `Polynomial.containsAlternatingGaloisGroup_def`,
  `Polynomial.ContainsAlternatingGaloisGroup.separable`,
  `Polynomial.ContainsAlternatingGaloisGroup.alternatingGroup_le`,
  `Polynomial.HasFullSymmetricGaloisGroup.containsAlternatingGaloisGroup`,
  `Polynomial.hasFullSymmetricGaloisGroup_of_containsAlternating_of_not_isSquare_discr`,
  `Polynomial.not_isSquare_discr_of_hasFullSymmetricGaloisGroup`,
  `Polynomial.isSquare_discr_map_zmod_of_isSquare`,
  `Polynomial.not_containsAlternating_or_isSquare_discr_of_not_hasFullSymmetric`.
* `Polynomial.not_isSquare_discr_X_sq_sub_two`,
  `Polynomial.containsAlternatingGaloisGroup_X_sq_sub_two`,
  `Polynomial.hasFullSymmetricGaloisGroup_X_sq_sub_two`,
  `Polynomial.isSquare_discr_X_sq_sub_one`,
  `Polynomial.not_hasFullSymmetricGaloisGroup_X_sq_sub_one`.

## References

* Lior Bary-Soroker, Noam Goldgraber, *Full Galois groups of polynomials with slowly growing
  coefficients*, arXiv:2404.13559 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial

namespace Polynomial

/-! ### 1. Monic Polynomials from Coefficient Sequences and Finite Tuples -/

section MonicOfCoeffs

variable {R S : Type*} [Semiring R] [Semiring S]

/-- The monic polynomial `X ^ n + ∑ k < n, C (c k) * X ^ k` of degree `n` determined by the
first `n` entries of a coefficient sequence `c : ℕ → R`. -/
noncomputable def monicOfCoeffs (n : ℕ) (c : ℕ → R) : R[X] :=
  X ^ n + ∑ k ∈ Finset.range n, C (c k) * X ^ k

/-- Definitional unfolding of `Polynomial.monicOfCoeffs`. -/
theorem monicOfCoeffs_def (n : ℕ) (c : ℕ → R) :
    monicOfCoeffs n c = X ^ n + ∑ k ∈ Finset.range n, C (c k) * X ^ k := by
  unfold monicOfCoeffs; rfl

/-- Evaluating `monicOfCoeffs` at degree `0` gives the constant polynomial `1`. -/
@[simp, grind =]
theorem monicOfCoeffs_zero (c : ℕ → R) : monicOfCoeffs 0 c = 1 := by
  simp [monicOfCoeffs_def]

/-- The `k`-th coefficient of `monicOfCoeffs n c` is `c k` for `k < n`, `1` for `k = n`,
and `0` for `k > n`. -/
@[simp, grind =]
theorem coeff_monicOfCoeffs (n : ℕ) (c : ℕ → R) (k : ℕ) :
    (monicOfCoeffs n c).coeff k = if k < n then c k else if k = n then 1 else 0 := by
  rw [monicOfCoeffs_def, coeff_add, coeff_X_pow]
  have hcoeff_sum : ∀ s : Finset ℕ,
      (∑ i ∈ s, C (c i) * X ^ i).coeff k = ∑ i ∈ s, (C (c i) * X ^ i).coeff k := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, coeff_add, ih]
  have hsum : (∑ i ∈ Finset.range n, C (c i) * X ^ i).coeff k = if k < n then c k else 0 := by
    rw [hcoeff_sum]
    simp only [coeff_C_mul_X_pow]
    by_cases hk : k < n
    · rw [ite_eq_left hk, Finset.sum_eq_single k]
      · simp
      · intro b _ hbk
        simp [Ne.symm hbk]
      · intro hkn
        exact absurd (Finset.mem_range.mpr hk) hkn
    · rw [ite_eq_right hk]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hne : k ≠ b := by
        have := Finset.mem_range.mp hb
        omega
      simp [hne]
  rw [hsum]
  by_cases hkn : k < n
  · have hne : k ≠ n := Nat.ne_of_lt hkn
    simp [hkn, hne]
  · by_cases heq : k = n
    · simp [heq]
    · simp [hkn, heq]

/-- For every semiring `R`, `monicOfCoeffs n c` is monic. -/
@[simp]
theorem monicOfCoeffs_monic (n : ℕ) (c : ℕ → R) : (monicOfCoeffs n c).Monic := by
  nontriviality R
  rw [monicOfCoeffs_def]
  refine (monic_X_pow n).add_of_left ?_
  rw [degree_X_pow]
  refine (degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun k hk ↦ ?_
  exact (degree_C_mul_X_pow_le k (c k)).trans_lt (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hk))

/-- Over a nontrivial semiring, `monicOfCoeffs n c` has `natDegree` equal to `n`. -/
@[simp, grind =]
theorem natDegree_monicOfCoeffs [Nontrivial R] (n : ℕ) (c : ℕ → R) :
    (monicOfCoeffs n c).natDegree = n := by
  rw [monicOfCoeffs_def]
  have hlt : (∑ k ∈ Finset.range n, C (c k) * X ^ k).degree < (X ^ n : R[X]).degree := by
    rw [degree_X_pow]
    refine (degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun k hk ↦ ?_
    exact (degree_C_mul_X_pow_le k (c k)).trans_lt (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hk))
  rw [natDegree_eq_of_degree_eq (degree_add_eq_left_of_degree_lt hlt), natDegree_X_pow]

/-- Base change along a ring homomorphism acts coefficientwise on `monicOfCoeffs`. -/
@[simp, grind =]
theorem monicOfCoeffs_map (φ : R →+* S) (n : ℕ) (c : ℕ → R) :
    (monicOfCoeffs n c).map φ = monicOfCoeffs n (fun k ↦ φ (c k)) := by
  simp [monicOfCoeffs_def, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]

/-- Two `monicOfCoeffs n` polynomials over a semiring are equal iff their coefficient sequences
agree on all indices strictly below `n`. -/
@[simp, grind =]
theorem monicOfCoeffs_eq_iff (n : ℕ) (c d : ℕ → R) :
    monicOfCoeffs n c = monicOfCoeffs n d ↔ ∀ k < n, c k = d k := by
  constructor
  · intro h k hk
    have hc := congrArg (fun p : R[X] ↦ p.coeff k) h
    simpa [coeff_monicOfCoeffs, hk] using hc
  · intro h
    ext k
    simp only [coeff_monicOfCoeffs]
    split_ifs with hk
    · exact h k hk
    · rfl
    · rfl

/-- Over a finite field `F`, `monicOfCoeffs n c` lies in `Polynomial.monicPolysOfNatDegree F n`. -/
theorem monicOfCoeffs_mem_monicPolysOfNatDegree {F : Type*} [Field F] [Finite F]
    (n : ℕ) (c : ℕ → F) :
    monicOfCoeffs n c ∈ monicPolysOfNatDegree F n := by
  rw [mem_monicPolysOfNatDegree]
  exact ⟨monicOfCoeffs_monic n c, natDegree_monicOfCoeffs n c⟩

/-- The monic polynomial `X ^ n + ∑ i : Fin n, C (c i) * X ^ (i : ℕ)` built from a finite
coefficient tuple `c : Fin n → R`. -/
noncomputable def monicOfFinCoeffs (n : ℕ) (c : Fin n → R) : R[X] :=
  monicOfCoeffs n (fun k ↦ if h : k < n then c ⟨k, h⟩ else 0)

/-- Definitional unfolding of `Polynomial.monicOfFinCoeffs`. -/
theorem monicOfFinCoeffs_def (n : ℕ) (c : Fin n → R) :
    monicOfFinCoeffs n c = monicOfCoeffs n (fun k ↦ if h : k < n then c ⟨k, h⟩ else 0) := by
  unfold monicOfFinCoeffs; rfl

/-- Agreement of `monicOfFinCoeffs` with `monicOfCoeffs` applied to any sequence extending `c`. -/
theorem monicOfFinCoeffs_eq_monicOfCoeffs (n : ℕ) (c : ℕ → R) :
    monicOfFinCoeffs n (fun i : Fin n ↦ c i) = monicOfCoeffs n c := by
  rw [monicOfFinCoeffs_def, monicOfCoeffs_eq_iff]
  intro k hk
  simp [hk]

/-- Coefficients of `monicOfFinCoeffs n c`. -/
@[simp, grind =]
theorem coeff_monicOfFinCoeffs (n : ℕ) (c : Fin n → R) (k : ℕ) :
    (monicOfFinCoeffs n c).coeff k =
      if h : k < n then c ⟨k, h⟩ else if k = n then 1 else 0 := by
  rw [monicOfFinCoeffs_def, coeff_monicOfCoeffs]
  by_cases h : k < n <;> simp [h]

/-- `monicOfFinCoeffs n c` is monic over any semiring `R`. -/
@[simp]
theorem monicOfFinCoeffs_monic (n : ℕ) (c : Fin n → R) : (monicOfFinCoeffs n c).Monic :=
  monicOfCoeffs_monic n _

/-- Over a nontrivial semiring `R`, `monicOfFinCoeffs n c` has `natDegree` equal to `n`. -/
@[simp, grind =]
theorem natDegree_monicOfFinCoeffs [Nontrivial R] (n : ℕ) (c : Fin n → R) :
    (monicOfFinCoeffs n c).natDegree = n :=
  natDegree_monicOfCoeffs n _

/-- Base change acts coefficientwise on `monicOfFinCoeffs`. -/
@[simp, grind =]
theorem monicOfFinCoeffs_map (φ : R →+* S) (n : ℕ) (c : Fin n → R) :
    (monicOfFinCoeffs n c).map φ = monicOfFinCoeffs n (fun i ↦ φ (c i)) := by
  rw [monicOfFinCoeffs_def, monicOfCoeffs_map, monicOfFinCoeffs_def, monicOfCoeffs_eq_iff]
  intro k hk
  simp [hk]

end MonicOfCoeffs

/-! ### 2. Alternating-or-Symmetric Galois Group Predicate and Discriminant Bridge -/

section GaloisBridge

variable {F : Type*} [Field F] {f : F[X]}

local instance instFactSplitsSplittingFieldAlternating (f : F[X]) :
    Fact ((f.map (algebraMap F f.SplittingField)).Splits) :=
  ⟨IsSplittingField.splits f.SplittingField f⟩

/-- A polynomial `f : F[X]` contains the alternating group in its Galois group if it is
separable and the image of `Gal.galActionHom f f.SplittingField` contains the alternating group
on the roots of `f` in `f.SplittingField`. -/
def ContainsAlternatingGaloisGroup (f : F[X]) : Prop :=
  f.Separable ∧
    let _ := Classical.decEq (f.rootSet f.SplittingField)
    alternatingGroup (f.rootSet f.SplittingField) ≤
      (Gal.galActionHom f f.SplittingField).range

/-- Definitional unfolding of `ContainsAlternatingGaloisGroup`. -/
theorem containsAlternatingGaloisGroup_def (f : F[X]) :
    ContainsAlternatingGaloisGroup f ↔
      f.Separable ∧
        let _ := Classical.decEq (f.rootSet f.SplittingField)
        alternatingGroup (f.rootSet f.SplittingField) ≤
          (Gal.galActionHom f f.SplittingField).range := by
  unfold ContainsAlternatingGaloisGroup; exact Iff.rfl

/-- A polynomial whose Galois group contains the alternating group is separable. -/
theorem ContainsAlternatingGaloisGroup.separable (hf : ContainsAlternatingGaloisGroup f) :
    f.Separable := by
  exact (containsAlternatingGaloisGroup_def f).mp hf |>.1

/-- The root-action range of a polynomial with `ContainsAlternatingGaloisGroup` contains the
alternating group on its splitting-field roots. -/
theorem ContainsAlternatingGaloisGroup.alternatingGroup_le
    (hf : ContainsAlternatingGaloisGroup f) :
    let _ := Classical.decEq (f.rootSet f.SplittingField)
    alternatingGroup (f.rootSet f.SplittingField) ≤
      (Gal.galActionHom f f.SplittingField).range := by
  exact (containsAlternatingGaloisGroup_def f).mp hf |>.2

/-- A polynomial with full symmetric Galois group automatically satisfies
`ContainsAlternatingGaloisGroup`. -/
theorem HasFullSymmetricGaloisGroup.containsAlternatingGaloisGroup
    (hf : HasFullSymmetricGaloisGroup f) :
    ContainsAlternatingGaloisGroup f := by
  rw [containsAlternatingGaloisGroup_def]
  refine ⟨hf.separable, fun σ _ ↦ ?_⟩
  exact hf.surjective_galActionHom σ

/-- **Algebraic Galois–discriminant bridge.** Over a field of characteristic different from `2`,
if the Galois group of `f` contains the alternating group and the discriminant of `f` is not a
square, then `f` has full symmetric Galois group. -/
theorem hasFullSymmetricGaloisGroup_of_containsAlternating_of_not_isSquare_discr
    (hchar : ringChar F ≠ 2) (hA : ContainsAlternatingGaloisGroup f)
    (hnsq : ¬ IsSquare f.discr) :
    HasFullSymmetricGaloisGroup f := by
  classical
  have hsep : f.Separable := hA.separable
  have : IsGalois F f.SplittingField := IsGalois.of_separable_splitting_field hsep
  have hnotle : ¬ (Gal.galActionHom f f.SplittingField).range ≤
      alternatingGroup (f.rootSet f.SplittingField) :=
    (hsep.isSquare_discr_iff_range_le_alternatingGroup (E := f.SplittingField) hchar).not.mp hnsq
  rw [not_le_iff_exists_mem_notMem] at hnotle
  obtain ⟨τ, hτH, hτnotA⟩ := hnotle
  have hsignτ : Equiv.Perm.sign τ = -1 := by
    rw [Equiv.Perm.mem_alternatingGroup] at hτnotA
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | h1
    · exact absurd h1 hτnotA
    · exact h1
  refine HasFullSymmetricGaloisGroup.mk hsep fun σ ↦ ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ
  · refine hA.alternatingGroup_le ?_
    convert Equiv.Perm.mem_alternatingGroup.mpr hσ
  · have hprod : Equiv.Perm.sign (τ⁻¹ * σ) = 1 := by
      rw [map_mul, map_inv, hsignτ, hσ]
      decide
    have hmemA :
        (let _ := Classical.decEq (f.rootSet f.SplittingField)
        (τ⁻¹ * σ) ∈ alternatingGroup (f.rootSet f.SplittingField)) := by
      convert Equiv.Perm.mem_alternatingGroup.mpr hprod
    have hmem : τ * (τ⁻¹ * σ) ∈ (Gal.galActionHom f f.SplittingField).range :=
      Subgroup.mul_mem _ hτH (hA.alternatingGroup_le hmemA)
    rw [mul_inv_cancel_left] at hmem
    exact hmem

/-- **Converse of the Galois–discriminant bridge.** Over a field of characteristic different from
`2`, a polynomial of degree at least `2` with full symmetric Galois group has non-square
discriminant. -/
theorem not_isSquare_discr_of_hasFullSymmetricGaloisGroup
    (hchar : ringChar F ≠ 2) (hdeg : 2 ≤ f.natDegree)
    (hf : HasFullSymmetricGaloisGroup f) :
    ¬ IsSquare f.discr := by
  classical
  have hsep : f.Separable := hf.separable
  have : IsGalois F f.SplittingField := IsGalois.of_separable_splitting_field hsep
  rw [hsep.isSquare_discr_iff_range_le_alternatingGroup (E := f.SplittingField) hchar]
  intro hle
  have hcard : 2 ≤ Fintype.card (f.rootSet f.SplittingField) := by
    rw [card_rootSet_eq_natDegree hsep (IsSplittingField.splits f.SplittingField f)]
    exact hdeg
  obtain ⟨x, y, hxy⟩ :=
    Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card (f.rootSet f.SplittingField))
  have hswap_mem : Equiv.swap x y ∈ (Gal.galActionHom f f.SplittingField).range :=
    hf.surjective_galActionHom (Equiv.swap x y)
  have hsign := Equiv.Perm.mem_alternatingGroup.mp (hle hswap_mem)
  rw [Equiv.Perm.sign_swap hxy] at hsign
  exact absurd hsign (by decide)

/-- If a monic integral polynomial has square discriminant in `ℤ`, then its reduction modulo any
modulus `p` has square discriminant in `ZMod p`. -/
theorem isSquare_discr_map_zmod_of_isSquare {f : ℤ[X]} (hf : f.Monic) (p : ℕ)
    (hsq : IsSquare f.discr) :
    IsSquare (f.map (Int.castRingHom (ZMod p))).discr := by
  rw [hf.discr_map]
  exact hsq.map (Int.castRingHom (ZMod p))

/-- **Union-bound reduction for integral polynomials.** For any `f : ℤ[X]`, if `f` mapped to
`ℚ[X]` does not have full symmetric Galois group, then either its Galois group fails to contain
the alternating group or `f.discr` is a square in `ℤ`. -/
theorem not_containsAlternating_or_isSquare_discr_of_not_hasFullSymmetric (f : ℤ[X])
    (hnot : ¬ HasFullSymmetricGaloisGroup (f.map (Int.castRingHom ℚ))) :
    ¬ ContainsAlternatingGaloisGroup (f.map (Int.castRingHom ℚ)) ∨ IsSquare f.discr := by
  by_cases hA : ContainsAlternatingGaloisGroup (f.map (Int.castRingHom ℚ))
  · right
    rw [← isSquare_discr_map_rat_iff f]
    by_contra hnsq
    exact hnot (hasFullSymmetricGaloisGroup_of_containsAlternating_of_not_isSquare_discr
      (by simp) hA hnsq)
  · exact Or.inl hA

end GaloisBridge

/-! ### 3. Concrete Algebraic Witnesses -/

section ConcreteWitnesses

private lemma natDegree_X_sq_sub_C_rat (c : ℚ) : (X ^ 2 - C c : ℚ[X]).natDegree = 2 := by
  have hlt : (C c : ℚ[X]).degree < (X ^ 2 : ℚ[X]).degree := by
    rw [degree_X_pow]
    exact degree_C_le.trans_lt (by decide)
  rw [sub_eq_add_neg]
  have hlt' : (-C c : ℚ[X]).degree < (X ^ 2 : ℚ[X]).degree := by
    rw [degree_neg]
    exact hlt
  rw [natDegree_add_eq_left_of_degree_lt hlt', natDegree_X_pow]

private lemma separable_X_sq_sub_C_rat {c : ℚ} (hc : c ≠ 0) :
    (X ^ 2 - C c : ℚ[X]).Separable :=
  separable_X_pow_sub_C c (by norm_num) hc

/-- The discriminant of `X ^ 2 - 2 : ℚ[X]` (`= 8`) is not a square in `ℚ`. -/
theorem not_isSquare_discr_X_sq_sub_two :
    ¬ IsSquare (X ^ 2 - 2 : ℚ[X]).discr := by
  have h2 : (X ^ 2 - 2 : ℚ[X]) = X ^ 2 - C 2 := by rw [C_ofNat]
  rw [h2, discr_X_pow_sub_C]
  rintro ⟨r, hr⟩
  have hsq2 : IsSquare (2 : ℚ) := ⟨r / 2, by
    have : r * r = 8 := by norm_num at hr; linarith
    linarith⟩
  exact absurd hsq2 (by norm_num)

/-- The polynomial `X ^ 2 - 2 : ℚ[X]` satisfies `ContainsAlternatingGaloisGroup`. -/
theorem containsAlternatingGaloisGroup_X_sq_sub_two :
    ContainsAlternatingGaloisGroup (X ^ 2 - 2 : ℚ[X]) := by
  classical
  have h2 : (X ^ 2 - 2 : ℚ[X]) = X ^ 2 - C 2 := by rw [C_ofNat]
  have hsep : (X ^ 2 - 2 : ℚ[X]).Separable := h2 ▸ separable_X_sq_sub_C_rat (by norm_num)
  have hdeg : (X ^ 2 - 2 : ℚ[X]).natDegree = 2 := h2 ▸ natDegree_X_sq_sub_C_rat 2
  have hcard : Nat.card ((X ^ 2 - 2 : ℚ[X]).rootSet (X ^ 2 - 2 : ℚ[X]).SplittingField) ≤ 2 := by
    rw [Nat.card_eq_fintype_card,
      card_rootSet_eq_natDegree hsep (IsSplittingField.splits _ _), hdeg]
  rw [containsAlternatingGaloisGroup_def]
  refine ⟨hsep, ?_⟩
  dsimp only
  rw [@alternatingGroup.eq_bot_of_card_le_two _ _ (Classical.decEq _) hcard]
  exact bot_le

/-- Concrete positive witness: `X ^ 2 - 2 : ℚ[X]` has full symmetric Galois group, proved via
`hasFullSymmetricGaloisGroup_of_containsAlternating_of_not_isSquare_discr`. -/
theorem hasFullSymmetricGaloisGroup_X_sq_sub_two :
    HasFullSymmetricGaloisGroup (X ^ 2 - 2 : ℚ[X]) :=
  hasFullSymmetricGaloisGroup_of_containsAlternating_of_not_isSquare_discr
    (by simp) containsAlternatingGaloisGroup_X_sq_sub_two not_isSquare_discr_X_sq_sub_two

/-- The discriminant of `X ^ 2 - 1 : ℚ[X]` is a square (`4 = 2 ^ 2`). -/
theorem isSquare_discr_X_sq_sub_one :
    IsSquare (X ^ 2 - 1 : ℚ[X]).discr := by
  have h1 : (X ^ 2 - 1 : ℚ[X]) = X ^ 2 - C 1 := by simp
  rw [h1, discr_X_pow_sub_C]
  exact ⟨2, by norm_num⟩

/-- Concrete negative witness: `X ^ 2 - 1 : ℚ[X]` does not have full symmetric Galois group. -/
theorem not_hasFullSymmetricGaloisGroup_X_sq_sub_one :
    ¬ HasFullSymmetricGaloisGroup (X ^ 2 - 1 : ℚ[X]) := by
  intro h
  have h1 : (X ^ 2 - 1 : ℚ[X]) = X ^ 2 - C 1 := by simp
  have hdeg : 2 ≤ (X ^ 2 - 1 : ℚ[X]).natDegree := by
    rw [h1, natDegree_X_sq_sub_C_rat]
  exact not_isSquare_discr_of_hasFullSymmetricGaloisGroup (by simp) hdeg h
    isSquare_discr_X_sq_sub_one

end ConcreteWitnesses

end Polynomial
