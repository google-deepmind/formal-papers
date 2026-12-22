/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.FieldTheory.FunctionField.GoppaCode
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import TauCeti.Algebra.Polynomial.AdditivePolynomial
public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.GeometricDegree
public import TauCeti.FieldTheory.FunctionField.Place.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Eisenstein
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.RatFunc.IntermediateField
import TauCeti.FieldTheory.ArtinSchreier.Additive
import TauCeti.FieldTheory.Finite.PowAddSelf
import TauCeti.FieldTheory.FunctionField.ArtinSchreier.Additive.Basic
import TauCeti.FieldTheory.FunctionField.Place.ConstantField
import TauCeti.FieldTheory.FunctionField.Place.Extension.ArtinSchreier.Additive
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Eisenstein
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import TauCeti.FieldTheory.FunctionField.Place.Map
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# The Second Garcia–Stichtenoth Tower

We construct the second Garcia–Stichtenoth Artin–Schreier tower `F_n = K(x_0, ..., x_n)` inside
`AlgebraicClosure (RatFunc K)` over a finite field `K` of cardinality `r ^ 2`, governed by
`x_{n+1} ^ r + x_{n+1} = x_n ^ r / (x_n ^ (r - 1) + 1)`. The descended tower `D_n = k(x_0, ...,
x_n)` over any subfield `k ⊆ K` is constructed in
`PaperLib.FieldTheory.FunctionField.GarciaStichtenothDescent`.

## Main declarations

* `FunctionField.GarciaStichtenoth.traceKernel`, `FunctionField.GarciaStichtenoth.card_traceKernel`,
  `FunctionField.GarciaStichtenoth.additivePolynomial_traceKernel`: trace-zero kernel of
  `X ^ r + X` over `K` (`|K| = r ^ 2`).
* `FunctionField.GarciaStichtenoth.Ambient`, `FunctionField.GarciaStichtenoth.towerGen`,
  `FunctionField.GarciaStichtenoth.fullField`, `FunctionField.GarciaStichtenoth.gen`,
  `FunctionField.GarciaStichtenoth.fullFieldAlgebra`: ambient closure, tower generators, and
  tower fields `F_n`.
* `FunctionField.GarciaStichtenoth.fullField_isFunctionField`,
  `FunctionField.GarciaStichtenoth.fullField_isIntegrallyClosedIn`,
  `FunctionField.GarciaStichtenoth.fullFieldInftyPlace`,
  `FunctionField.GarciaStichtenoth.fullField_succ_finrank`,
  `FunctionField.GarciaStichtenoth.fullField_finrank_over_base`,
  `FunctionField.GarciaStichtenoth.minpoly_gen_succ`,
  `FunctionField.GarciaStichtenoth.isTotallyRamified_fullFieldInftyPlace_succ`,
  `FunctionField.GarciaStichtenoth.ord_fullFieldInftyPlace_gen`: function-field structure,
  constant-field closedness, degrees `[F_{n+1} : F_n] = r`, minimal polynomials, and total
  ramification of the infinite place `P_∞`.
-/

public section

open Polynomial
open scoped IntermediateField

namespace FunctionField.GarciaStichtenoth

universe u

section FiniteTraceKernel

/-- If `|K| = r ^ 2` for a finite field `K`, then `2 ≤ r`. -/
theorem two_le_of_card_eq_sq {K : Type u} [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) : 2 ≤ r := by
  have h1 : 1 < Fintype.card K := Fintype.one_lt_card
  rw [hr] at h1
  rcases r with _ | _ | r
  · simp at h1
  · simp at h1
  · omega

/-- If `|K| = r ^ 2` for a finite field `K`, then `r = p ^ m` for a prime `p = char K` and
`0 < m`. -/
theorem exists_charP_prime_pow_of_card_eq_sq {K : Type u} [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) :
    ∃ p m : ℕ, p.Prime ∧ CharP K p ∧ 0 < m ∧ r = p ^ m := by
  obtain ⟨p, hchar, n, hp, hcard⟩ := FiniteField.card' (K := K)
  rw [hr] at hcard
  have hdvd : r ∣ p ^ (n : ℕ) := by
    rw [← hcard]
    exact dvd_pow_self r (by omega)
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hm0 : 0 < m := by
    by_contra! hm0
    have hr1 : r = 1 := by simp [hm, Nat.le_zero.mp hm0]
    have h2 := two_le_of_card_eq_sq hr
    omega
  exact ⟨p, m, hp, hchar, hm0, hm⟩

/-- If `|K| = r ^ 2` for a finite field `K`, then `(r : K) = 0`. -/
theorem natCast_eq_zero_of_card_eq_sq {K : Type u} [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) : (r : K) = 0 := by
  obtain ⟨p, m, -, hchar, hm0, rfl⟩ := exists_charP_prime_pow_of_card_eq_sq hr
  have hp0 : (p : K) = 0 := CharP.cast_eq_zero K p
  obtain ⟨t, ht⟩ := dvd_pow_self p hm0.ne'
  rw [ht, Nat.cast_mul, hp0, zero_mul]

/-- The additive kernel `{c : K | c ^ r + c = 0}` when `|K| = r ^ 2`. -/
noncomputable def traceKernel (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) : AddSubgroup K where
  carrier := {c : K | c ^ r + c = 0}
  zero_mem' := by
    have h2 := two_le_of_card_eq_sq hr
    simp [zero_pow (by omega : r ≠ 0)]
  add_mem' {a b} ha hb := by
    obtain ⟨p, m, hp, hchar, -, hr_eq⟩ := exists_charP_prime_pow_of_card_eq_sq hr
    have : ExpChar K p := ExpChar.prime hp
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [hr_eq, add_pow_expChar_pow, ← hr_eq]
    linear_combination ha + hb
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    have hne : (-a) ^ r + -a = -(a ^ r + a) + (if Even r then 2 * a ^ r else 0) := by
      rcases Nat.even_or_odd r with he | ho
      · simp [he, he.neg_pow]; ring
      · have hne' : ¬Even r := Nat.not_even_iff_odd.mpr ho
        simp [hne', ho.neg_pow]; ring
    rw [hne, ha, neg_zero, zero_add]
    split_ifs with he
    · obtain ⟨p, m, hp, hchar, -, hr_eq⟩ := exists_charP_prime_pow_of_card_eq_sq hr
      have h2dvd : 2 ∣ p ^ m := even_iff_two_dvd.mp (hr_eq ▸ he)
      have hp2 : p = 2 :=
        (hp.dvd_iff_eq Nat.prime_two.ne_one).mp (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd)
      have : CharP K 2 := hp2 ▸ hchar
      have h20 : (2 : K) = 0 := CharP.cast_eq_zero K 2
      simp [h20]
    · rfl

@[simp]
theorem mem_traceKernel_iff {K : Type u} [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) (c : K) :
    c ∈ traceKernel K hr ↔ c ^ r + c = 0 := Iff.rfl

/-- The additive kernel `{c : K | c ^ r + c = 0}` has cardinality `r`. -/
theorem card_traceKernel {K : Type u} [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) [Fintype (traceKernel K hr)] :
    Fintype.card (traceKernel K hr) = r := by
  obtain ⟨p, m, hp, hchar, -, hr_eq⟩ := exists_charP_prime_pow_of_card_eq_sq hr
  have : ExpChar K p := ExpChar.prime hp
  have hK : Nat.card K = (p ^ m) ^ 2 := by rw [Nat.card_eq_fintype_card, hr, hr_eq]
  have h0 : (0 : K) ^ p ^ m = 0 := zero_pow (pow_pos (expChar_pos K p) m).ne'
  have hcard := TauCeti.FiniteField.natCard_pow_add_self_eq (pow_ne_zero m hp.ne_zero) hK h0
  rw [← hr_eq] at hcard
  rw [← Nat.card_eq_fintype_card]
  convert hcard using 1
  exact Nat.card_congr (Equiv.subtypeEquivRight fun c ↦ by simp [mem_traceKernel_iff])

/-- The additive polynomial of `traceKernel K hr` is `X ^ r + X`. -/
theorem additivePolynomial_traceKernel {K : Type u} [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) [Fintype (traceKernel K hr)] :
    (traceKernel K hr).additivePolynomial = X ^ r + X := by
  have h2 := two_le_of_card_eq_sq hr
  have hdegX : (X : K[X]).degree < (X ^ r : K[X]).degree := by
    rw [degree_X, degree_X_pow]
    exact_mod_cast (by omega : 1 < r)
  have hmon : (X ^ r + X : K[X]).Monic := (monic_X_pow r).add_of_left hdegX
  have hnatdeg : (X ^ r + X : K[X]).natDegree = r := by
    rw [natDegree_add_eq_left_of_degree_lt hdegX, natDegree_X_pow]
  have hdeg_lt : ((traceKernel K hr).additivePolynomial - (X ^ r + X)).degree <
      ((Finset.univ : Finset (traceKernel K hr)).card : WithBot ℕ) := by
    rw [Finset.card_univ, card_traceKernel hr]
    refine (degree_sub_lt_left ?_ (AddSubgroup.monic_additivePolynomial _).ne_zero
      ?_).trans_le ?_
    · rw [degree_eq_natDegree (AddSubgroup.monic_additivePolynomial _).ne_zero,
        degree_eq_natDegree hmon.ne_zero, AddSubgroup.natDegree_additivePolynomial,
        card_traceKernel hr, hnatdeg]
    · rw [(AddSubgroup.monic_additivePolynomial _).leadingCoeff, hmon.leadingCoeff]
    · rw [degree_eq_natDegree (AddSubgroup.monic_additivePolynomial _).ne_zero,
        AddSubgroup.natDegree_additivePolynomial, card_traceKernel hr]
  refine Polynomial.eq_of_degree_sub_lt_of_eval_index_eq (s := Finset.univ)
    (v := ((↑) : traceKernel K hr → K)) Subtype.val_injective.injOn hdeg_lt fun c _ ↦ ?_
  have h0 := AddSubgroup.aeval_additivePolynomial_algebraMap (A := K) (traceKernel K hr) c.property
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h0
  change aeval (c : K) (traceKernel K hr).additivePolynomial = aeval (c : K) (X ^ r + X)
  rw [h0]
  simp only [map_add, map_pow, aeval_X]
  exact ((mem_traceKernel_iff hr c.val).mp c.property).symm

end FiniteTraceKernel

section FullTower

/-- Ambient algebraic closure of `K(X)` containing the entire Garcia–Stichtenoth tower. -/
abbrev Ambient (K : Type u) [Field K] : Type u := AlgebraicClosure (RatFunc K)

/-- Recursive generators `x_n` of the second Garcia–Stichtenoth tower in `Ambient K`. -/
noncomputable def towerGen (K : Type u) [Field K] (r : ℕ) : ℕ → Ambient K
  | 0 => algebraMap (RatFunc K) (Ambient K) RatFunc.X
  | n + 1 =>
    let x := towerGen K r n
    let f : (Ambient K)[X] := X ^ r + X - C (x ^ r / (x ^ (r - 1) + 1))
    if hf : f.degree = 0 then 0 else Classical.choose (IsAlgClosed.exists_root f hf)

/-- Definitional formula for `towerGen` at index `0`. -/
@[simp]
theorem towerGen_zero (K : Type u) [Field K] (r : ℕ) :
    towerGen K r 0 = algebraMap (RatFunc K) (Ambient K) RatFunc.X := by
  rw [towerGen]

private theorem degree_X_pow_add_X_sub_C {F : Type*} [Field F] {r : ℕ} (hr : 2 ≤ r) (u : F) :
    (X ^ r + X - C u : F[X]).degree = r := by
  have h1 : (X - C u : F[X]).degree < (X ^ r : F[X]).degree := by
    have hle : (X - C u : F[X]).degree ≤ 1 :=
      (degree_sub_le _ _).trans (max_le degree_X_le (degree_C_le.trans (by simp)))
    have hgt : (1 : WithBot ℕ) < r := by exact_mod_cast (by omega : 1 < r)
    rw [degree_X_pow]
    exact hle.trans_lt hgt
  rw [sub_eq_add_neg, add_assoc, ← sub_eq_add_neg,
    degree_add_eq_left_of_degree_lt h1, degree_X_pow]

/-- Defining equation `x_{n+1} ^ r + x_{n+1} = x_n ^ r / (x_n ^ (r - 1) + 1)` when `2 ≤ r`. -/
theorem towerGen_succ_eq (K : Type u) [Field K] {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    towerGen K r (n + 1) ^ r + towerGen K r (n + 1) =
      towerGen K r n ^ r / (towerGen K r n ^ (r - 1) + 1) := by
  let x := towerGen K r n
  let u := x ^ r / (x ^ (r - 1) + 1)
  let f : (Ambient K)[X] := X ^ r + X - C u
  have hf : f.degree ≠ 0 := by
    rw [degree_X_pow_add_X_sub_C hr u]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hroot : f.IsRoot (towerGen K r (n + 1)) := by
    have hdef : towerGen K r (n + 1) =
        if h : f.degree = 0 then 0 else Classical.choose (IsAlgClosed.exists_root f h) := by
      rw [towerGen]
    rw [hdef]
    split_ifs with h
    · exact absurd h hf
    · exact Classical.choose_spec (IsAlgClosed.exists_root f hf)
  simpa [f, Polynomial.IsRoot, sub_eq_zero] using hroot

/-- For `2 ≤ r`, the denominator `towerGen K r n ^ (r - 1) + 1` vanishes iff `towerGen` is
algebraic; hence under transcendence it is nonzero. -/
private theorem pow_sub_one_add_one_ne_zero_of_transcendental {K : Type u} [Field K] {r : ℕ}
    (hr : 2 ≤ r) {x : Ambient K} (hx : Transcendental K x) : x ^ (r - 1) + 1 ≠ 0 := by
  intro hzero
  have hdeg : (1 : K[X]).degree < (X ^ (r - 1) : K[X]).degree := by
    rw [degree_one, degree_X_pow]
    exact_mod_cast (by omega : 0 < r - 1)
  have hpoly : (X ^ (r - 1) + 1 : K[X]) ≠ 0 := by
    refine ne_zero_of_natDegree_gt (n := 0) ?_
    rw [natDegree_add_eq_left_of_degree_lt hdeg, natDegree_X_pow]
    omega
  exact hx ⟨X ^ (r - 1) + 1, hpoly, by simpa using hzero⟩

/-- Every generator `towerGen K r n` is transcendental over `K` whenever `2 ≤ r`. -/
theorem towerGen_transcendental (K : Type u) [Field K] {r : ℕ} (hr : 2 ≤ r) :
    ∀ n : ℕ, Transcendental K (towerGen K r n)
  | 0 => by
    rw [towerGen_zero]
    have hK : algebraMap (RatFunc K) (Ambient K) RatFunc.X =
        (IsScalarTower.toAlgHom K (RatFunc K) (Ambient K)) RatFunc.X := rfl
    rw [hK]
    exact (transcendental_algebraMap_iff
      (FaithfulSMul.algebraMap_injective (RatFunc K) (Ambient K))).mpr
        RatFunc.transcendental_X
  | n + 1 => by
    have hx := towerGen_transcendental K hr n
    set x := towerGen K r n
    set y := towerGen K r (n + 1)
    have hden := pow_sub_one_add_one_ne_zero_of_transcendental hr hx
    have hmul : (y ^ r + y) * (x ^ (r - 1) + 1) = x ^ r := by
      rw [towerGen_succ_eq K hr n, div_mul_cancel₀ _ hden]
    intro hy
    have hmem : y ^ r + y ∈ K⟮y⟯ :=
      K⟮y⟯.add_mem (pow_mem (IntermediateField.mem_adjoin_simple_self K y) r)
        (IntermediateField.mem_adjoin_simple_self K y)
    let Q : K⟮y⟯[X] := C ⟨y ^ r + y, hmem⟩ * (X ^ (r - 1) + 1) - X ^ r
    have hQne : Q ≠ 0 := by
      intro hQ0
      have hcoeff := congrArg (fun p : K⟮y⟯[X] ↦ p.coeff r) hQ0
      simp only [Q, coeff_sub, coeff_C_mul, coeff_add, coeff_X_pow, coeff_one,
        coeff_zero] at hcoeff
      have hr1 : r ≠ r - 1 := by omega
      have hr0 : r ≠ 0 := by omega
      simp only [hr1, ↓reduceIte, hr0, add_zero, mul_zero, zero_sub, neg_eq_zero,
        one_ne_zero] at hcoeff
    have hQroot : aeval x Q = 0 := by
      simp only [Q, map_sub, map_mul, map_add, aeval_C, aeval_X, map_pow, map_one,
        IntermediateField.algebraMap_apply]
      rw [sub_eq_zero]
      exact hmul
    have hx_alg_over : IsAlgebraic K⟮y⟯ x := ⟨Q, hQne, hQroot⟩
    have : Algebra.IsAlgebraic K K⟮y⟯ := IntermediateField.isAlgebraic_adjoin_simple hy.isIntegral
    exact hx (hx_alg_over.restrictScalars K)

/-- For `2 ≤ r`, the denominator `towerGen K r n ^ (r - 1) + 1` never vanishes. -/
theorem towerGen_pow_sub_one_add_one_ne_zero (K : Type u) [Field K] {r : ℕ} (hr : 2 ≤ r)
    (n : ℕ) : towerGen K r n ^ (r - 1) + 1 ≠ 0 :=
  pow_sub_one_add_one_ne_zero_of_transcendental hr (towerGen_transcendental K hr n)

/-- The `n`-th field `F_n = K(x_0, ..., x_n)` in the full Garcia–Stichtenoth tower. -/
noncomputable def fullField (K : Type u) [Field K] (r n : ℕ) :
    IntermediateField K (Ambient K) :=
  IntermediateField.adjoin K (towerGen K r '' Set.Iic n)

/-- Definitional formula for `fullField`. -/
theorem fullField_def (K : Type u) [Field K] (r n : ℕ) :
    fullField K r n = IntermediateField.adjoin K (towerGen K r '' Set.Iic n) := by
  rw [fullField]

/-- At level `0`, `fullField K r 0 = K(x_0)`. -/
theorem fullField_zero_eq_adjoin (K : Type u) [Field K] (r : ℕ) :
    fullField K r 0 = K⟮towerGen K r 0⟯ := by
  rw [fullField_def]
  have hIic : Set.Iic (0 : ℕ) = {0} := by
    ext i
    simp
  rw [hIic, Set.image_singleton]

/-- Successive fields in the Garcia–Stichtenoth tower form an ascending chain. -/
theorem fullField_le_succ (K : Type u) [Field K] (r n : ℕ) :
    fullField K r n ≤ fullField K r (n + 1) := by
  rw [fullField_def, fullField_def, IntermediateField.adjoin_le_iff]
  rintro _ ⟨i, hi, rfl⟩
  exact IntermediateField.subset_adjoin K _ ⟨i, Nat.le_succ_of_le hi, rfl⟩

/-- Monotonicity of `fullField` with respect to `m ≤ n`. -/
theorem fullField_mono (K : Type u) [Field K] (r : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    fullField K r m ≤ fullField K r n := by
  rw [fullField_def, fullField_def, IntermediateField.adjoin_le_iff]
  rintro _ ⟨i, hi, rfl⟩
  exact IntermediateField.subset_adjoin K _ ⟨i, le_trans hi hmn, rfl⟩

/-- Canonical `K`-algebra structure between levels `m ≤ n` of the full tower. -/
@[instance_reducible]
noncomputable def fullFieldAlgebra {K : Type u} [Field K] {r m n : ℕ} (hmn : m ≤ n) :
    Algebra (fullField K r m) (fullField K r n) :=
  (IntermediateField.inclusion (fullField_mono K r hmn)).toAlgebra

/-- Scalar tower `K → fullField K r m → fullField K r n` for `m ≤ n`. -/
theorem fullField_isScalarTower {K : Type u} [Field K] {r m n : ℕ} (hmn : m ≤ n) :
    let _ := fullFieldAlgebra (K := K) (r := r) hmn
    IsScalarTower K (fullField K r m) (fullField K r n) := by
  let _ := fullFieldAlgebra (K := K) (r := r) hmn
  exact .of_algebraMap_eq fun c ↦
    ((IntermediateField.inclusion (fullField_mono K r hmn)).commutes c).symm

/-- Scalar tower `fullField K r m → fullField K r n → Ambient K` for `m ≤ n`. -/
theorem fullField_isScalarTower_ambient {K : Type u} [Field K] {r m n : ℕ} (hmn : m ≤ n) :
    let _ := fullFieldAlgebra (K := K) (r := r) hmn
    IsScalarTower (fullField K r m) (fullField K r n) (Ambient K) := by
  let _ := fullFieldAlgebra (K := K) (r := r) hmn
  exact .of_algebraMap_eq fun x ↦ rfl

/-- The `j`-th canonical generator `x_j` viewed as an element of `fullField K r n`. -/
noncomputable def gen (K : Type u) [Field K] (r n : ℕ) (j : Fin (n + 1)) : fullField K r n :=
  ⟨towerGen K r j.val, by
    rw [fullField_def]
    exact IntermediateField.subset_adjoin K _ ⟨j.val, Nat.le_of_lt_succ j.isLt, rfl⟩⟩

@[simp]
theorem coe_gen (K : Type u) [Field K] (r n : ℕ) (j : Fin (n + 1)) :
    (gen K r n j : Ambient K) = towerGen K r j.val := by
  rw [gen]

@[simp]
theorem gen_castSucc (K : Type u) [Field K] {r m n : ℕ} (hmn : m ≤ n) (j : Fin (m + 1)) :
    let _ := fullFieldAlgebra (K := K) (r := r) hmn
    algebraMap (fullField K r m) (fullField K r n) (gen K r m j) =
      gen K r n (Fin.castLE (Nat.succ_le_succ hmn) j) := by
  let _ := fullFieldAlgebra (K := K) (r := r) hmn
  apply Subtype.ext
  change (IntermediateField.inclusion (fullField_mono K r hmn) (gen K r m j) : Ambient K) = _
  simp [coe_gen]

/-- Tower recursion relation satisfied by `gen K r n` inside `fullField K r (n + 1)`. -/
theorem gen_succ_eq (K : Type u) [Field K] {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
    gen K r (n + 1) (Fin.last (n + 1)) ^ r + gen K r (n + 1) (Fin.last (n + 1)) =
      algebraMap (fullField K r n) (fullField K r (n + 1))
        (gen K r n (Fin.last n) ^ r / (gen K r n (Fin.last n) ^ (r - 1) + 1)) := by
  let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
  apply Subtype.ext
  have h1 : (algebraMap (fullField K r n) (fullField K r (n + 1))
      (gen K r n (Fin.last n) ^ r / (gen K r n (Fin.last n) ^ (r - 1) + 1)) : Ambient K) =
      towerGen K r n ^ r / (towerGen K r n ^ (r - 1) + 1) := by
    change (IntermediateField.inclusion (fullField_mono K r (Nat.le_succ n))
      (gen K r n (Fin.last n) ^ r / (gen K r n (Fin.last n) ^ (r - 1) + 1)) : Ambient K) = _
    simp [coe_gen]
  rw [h1]
  simpa [coe_gen] using towerGen_succ_eq K hr n

/-- `fullField K r (n + 1)` is generated over `fullField K r n` by
`gen K r (n + 1) (Fin.last (n + 1))`. -/
theorem adjoin_gen_eq_top (K : Type u) [Field K] (r n : ℕ) :
    let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
    (fullField K r n)⟮gen K r (n + 1) (Fin.last (n + 1))⟯ = ⊤ := by
  let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
  have _ := fullField_isScalarTower (K := K) (r := r) (Nat.le_succ n)
  rw [eq_top_iff]
  rintro ⟨z, hz⟩ -
  let E : IntermediateField K (Ambient K) :=
    ((fullField K r n)⟮gen K r (n + 1) (Fin.last (n + 1))⟯.restrictScalars K).map
      (fullField K r (n + 1)).val
  have hle : fullField K r (n + 1) ≤ E := by
    rw [fullField_def, IntermediateField.adjoin_le_iff]
    rintro x ⟨i, hi, rfl⟩
    rcases Nat.lt_or_eq_of_le (Set.mem_Iic.mp hi) with hlt | rfl
    · have hi' : i ≤ n := Nat.lt_succ_iff.mp hlt
      refine ⟨algebraMap (fullField K r n) (fullField K r (n + 1))
        (gen K r n ⟨i, Nat.lt_succ_of_le hi'⟩),
        (IntermediateField.mem_restrictScalars K).mpr
          (IntermediateField.algebraMap_mem _ _), rfl⟩
    · refine ⟨gen K r (n + 1) (Fin.last (n + 1)),
        (IntermediateField.mem_restrictScalars K).mpr
          (IntermediateField.mem_adjoin_simple_self _ _), rfl⟩
  obtain ⟨w, hw, hwz⟩ := hle hz
  have hweq : w = ⟨z, hz⟩ := Subtype.ext hwz
  exact hweq ▸ hw

end FullTower

section FullTowerProps

private theorem towerGen_zero_transcendental (K : Type u) [Field K] (r : ℕ) :
    Transcendental K (towerGen K r 0) := by
  rw [towerGen_zero]
  have hK : algebraMap (RatFunc K) (Ambient K) RatFunc.X =
      (IsScalarTower.toAlgHom K (RatFunc K) (Ambient K)) RatFunc.X := rfl
  rw [hK]
  exact (transcendental_algebraMap_iff
    (FaithfulSMul.algebraMap_injective (RatFunc K) (Ambient K))).mpr
    RatFunc.transcendental_X

/-- At level `0`, `fullField K r 0 = K(x_0)` is `K`-isomorphic to `RatFunc K`. -/
noncomputable def fullFieldZeroEquivRatFunc (K : Type u) [Field K] (r : ℕ) :
    fullField K r 0 ≃ₐ[K] RatFunc K :=
  (IntermediateField.equivOfEq (fullField_zero_eq_adjoin K r)).trans
    (RatFunc.algEquivOfTranscendental (towerGen K r 0)
      (towerGen_zero_transcendental K r)).symm

@[simp]
theorem fullFieldZeroEquivRatFunc_gen (K : Type u) [Field K] (r : ℕ) :
    fullFieldZeroEquivRatFunc K r (gen K r 0 0) = RatFunc.X := by
  have hgen : IntermediateField.equivOfEq (fullField_zero_eq_adjoin K r) (gen K r 0 0) =
      IntermediateField.AdjoinSimple.gen K (towerGen K r 0) :=
    Subtype.ext rfl
  rw [fullFieldZeroEquivRatFunc, AlgEquiv.trans_apply, hgen,
    RatFunc.algEquivOfTranscendental_symm_gen]

@[simp]
theorem fullFieldZeroEquivRatFunc_symm_X (K : Type u) [Field K] (r : ℕ) :
    (fullFieldZeroEquivRatFunc K r).symm RatFunc.X = gen K r 0 0 := by
  rw [← fullFieldZeroEquivRatFunc_gen K r, AlgEquiv.symm_apply_apply]

/-- The image of `traceKernel K hr` inside `fullField K r n`. -/
noncomputable def fullFieldTraceKernel (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) (n : ℕ) : AddSubgroup (fullField K r n) :=
  (traceKernel K hr).map (algebraMap K (fullField K r n)).toAddMonoidHom

/-- Equivalence between `traceKernel K hr` and its image `fullFieldTraceKernel K hr n`. -/
noncomputable def fullFieldTraceKernelEquiv (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) (n : ℕ) :
    traceKernel K hr ≃ fullFieldTraceKernel K hr n where
  toFun c := ⟨algebraMap K (fullField K r n) c.val, ⟨c.val, c.property, rfl⟩⟩
  invFun x := ⟨Classical.choose x.property, (Classical.choose_spec x.property).1⟩
  left_inv c := by
    apply Subtype.ext
    exact (RingHom.injective (algebraMap K (fullField K r n)))
      (Classical.choose_spec (⟨c.val, c.property, rfl⟩ :
        ∃ a ∈ traceKernel K hr, algebraMap K (fullField K r n) a =
          algebraMap K (fullField K r n) c.val)).2
  right_inv x := by
    apply Subtype.ext
    exact (Classical.choose_spec x.property).2

theorem card_fullFieldTraceKernel (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) (n : ℕ) [Fintype (fullFieldTraceKernel K hr n)] :
    Fintype.card (fullFieldTraceKernel K hr n) = r := by
  classical
  rw [Fintype.card_congr (fullFieldTraceKernelEquiv K hr n).symm, card_traceKernel hr]

theorem additivePolynomial_fullFieldTraceKernel (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) (n : ℕ) [Fintype (fullFieldTraceKernel K hr n)] :
    (fullFieldTraceKernel K hr n).additivePolynomial = X ^ r + X := by
  classical
  rw [AddSubgroup.additivePolynomial_eq_prod]
  rw [← Fintype.prod_equiv (fullFieldTraceKernelEquiv K hr n)
    (fun c : traceKernel K hr ↦ X - C (algebraMap K (fullField K r n) c.val))
    (fun v : fullFieldTraceKernel K hr n ↦ X - C (v : fullField K r n))
    fun c ↦ rfl]
  have hprod : ∏ c : traceKernel K hr, (X - C (algebraMap K (fullField K r n) c.val)) =
      (∏ c : traceKernel K hr, (X - C (c : K))).map (algebraMap K (fullField K r n)) := by
    rw [Polynomial.map_prod]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    simp [Polynomial.map_sub]
  rw [hprod, ← AddSubgroup.additivePolynomial_eq_prod, additivePolynomial_traceKernel hr]
  simp [Polynomial.map_add, Polynomial.map_pow]

theorem isAlgebraic_fullFieldTraceKernel (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) (n : ℕ) :
    ∀ c ∈ fullFieldTraceKernel K hr n, IsAlgebraic K c := by
  rintro _ ⟨a, -, rfl⟩
  exact isAlgebraic_algebraMap a

private theorem aeval_additivePolynomial_fullFieldTraceKernel (K : Type u) [Field K] [Fintype K]
    {r : ℕ} (hr : Fintype.card K = r ^ 2) (n : ℕ) [Fintype (fullFieldTraceKernel K hr n)] :
    let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
    aeval (gen K r (n + 1) (Fin.last (n + 1))) (fullFieldTraceKernel K hr n).additivePolynomial =
      algebraMap (fullField K r n) (fullField K r (n + 1))
        (gen K r n (Fin.last n) ^ r / (gen K r n (Fin.last n) ^ (r - 1) + 1)) := by
  dsimp only
  let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
  rw [additivePolynomial_fullFieldTraceKernel K hr n, map_add, map_pow, aeval_X]
  exact gen_succ_eq K (two_le_of_card_eq_sq hr) n

/-- Each step `F_{n+1} / F_n` is finite-dimensional. -/
theorem fullField_finiteDimensional_succ (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) (n : ℕ) :
    let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
    FiniteDimensional (fullField K r n) (fullField K r (n + 1)) := by
  classical
  dsimp only
  let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
  let V := fullFieldTraceKernel K hr n
  let _ : Fintype V := Fintype.ofEquiv _ (fullFieldTraceKernelEquiv K hr n)
  have hy := aeval_additivePolynomial_fullFieldTraceKernel K hr n
  dsimp only at hy
  exact V.finiteDimensional_of_aeval_additivePolynomial_eq hy (adjoin_gen_eq_top K r n)

private theorem fullField_isIntegral_succ (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) (n : ℕ) :
    let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
    Algebra.IsIntegral (fullField K r n) (fullField K r (n + 1)) := by
  dsimp only
  let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
  have : FiniteDimensional (fullField K r n) (fullField K r (n + 1)) :=
    fullField_finiteDimensional_succ K hr n
  infer_instance

private theorem fullField_inductive_zero (K : Type u) [Field K] {r : ℕ} :
    TauCeti.IsFunctionField K (fullField K r 0) ∧
    IsIntegrallyClosedIn K (fullField K r 0) ∧
    (∃ P : TauCeti.Place K (fullField K r 0), P.degree = 1 ∧
      P.ord (gen K r 0 (Fin.last 0)) = -1 ∧
      P.ord (gen K r 0 0) = -(r ^ 0 : ℤ)) ∧
    (∀ P Q : TauCeti.Place K (fullField K r 0),
      P.ord (gen K r 0 0) < 0 → Q.ord (gen K r 0 0) < 0 → P = Q) := by
  let e := fullFieldZeroEquivRatFunc K r
  let P₀ : TauCeti.Place K (fullField K r 0) := (TauCeti.Place.infty K).map e.symm
  have htr0 : Transcendental K (gen K r 0 0) := by
    have hinj := FaithfulSMul.algebraMap_injective (fullField K r 0) (Ambient K)
    rw [← transcendental_algebraMap_iff hinj]
    exact towerGen_zero_transcendental K r
  have hadj0 : K⟮gen K r 0 0⟯ = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨z, hz⟩ -
    let E : IntermediateField K (Ambient K) :=
      (K⟮gen K r 0 0⟯.restrictScalars K).map (fullField K r 0).val
    have hle : fullField K r 0 ≤ E := by
      rw [fullField_zero_eq_adjoin, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      refine ⟨gen K r 0 0, ?_, rfl⟩
      exact (IntermediateField.mem_restrictScalars K).mpr
        (IntermediateField.mem_adjoin_simple_self K _)
    obtain ⟨w, hw, hwz⟩ := hle hz
    exact (Subtype.ext hwz : w = ⟨z, hz⟩) ▸ hw
  have hfg0 : (⊤ : Submodule K⟮gen K r 0 0⟯ (fullField K r 0)).FG := by
    refine ⟨{(1 : fullField K r 0)}, eq_top_iff.mpr fun z _ ↦ ?_⟩
    rw [Finset.coe_singleton, Submodule.mem_span_singleton]
    let z' : K⟮gen K r 0 0⟯ := ⟨z, hadj0 ▸ IntermediateField.mem_top⟩
    refine ⟨z', ?_⟩
    simp [z', Algebra.smul_def, mul_one]
  have : FiniteDimensional K⟮gen K r 0 0⟯ (fullField K r 0) := Module.finite_def.mpr hfg0
  have hFF0 : TauCeti.IsFunctionField K (fullField K r 0) :=
    TauCeti.IsFunctionField.of_finiteDimensional_adjoin htr0
  have hdegP0 : P₀.degree = 1 := by
    dsimp only [P₀]
    rw [TauCeti.Place.degree_map, TauCeti.Place.degree_infty]
  have hex0 : IsIntegrallyClosedIn K (fullField K r 0) :=
    TauCeti.Place.isIntegrallyClosedIn_of_degree_eq_one P₀ hdegP0
  have hordP0 : P₀.ord (gen K r 0 0) = -1 := by
    dsimp only [P₀]
    rw [TauCeti.Place.ord_map, AlgEquiv.symm_symm, fullFieldZeroEquivRatFunc_gen,
      TauCeti.Place.ord_infty, RatFunc.intDegree_X]
  refine ⟨hFF0, hex0, ⟨P₀, hdegP0, hordP0, by simpa using hordP0⟩, fun P Q hP hQ ↦ ?_⟩
  have hPe : P.map e = TauCeti.Place.infty K := by
    rw [← TauCeti.Place.one_lt_valuation_X_iff_eq_infty, ← fullFieldZeroEquivRatFunc_gen K r,
      TauCeti.Place.valuation_map_apply, TauCeti.Place.valuation_eq_exp_neg_ord]
    · exact (WithZero.one_lt_exp_iff).mpr (by omega)
    · intro h0
      simp [h0, TauCeti.Place.ord_zero] at hP
  have hQe : Q.map e = TauCeti.Place.infty K := by
    rw [← TauCeti.Place.one_lt_valuation_X_iff_eq_infty, ← fullFieldZeroEquivRatFunc_gen K r,
      TauCeti.Place.valuation_map_apply, TauCeti.Place.valuation_eq_exp_neg_ord]
    · exact (WithZero.one_lt_exp_iff).mpr (by omega)
    · intro h0
      simp [h0, TauCeti.Place.ord_zero] at hQ
  calc
    P = (P.map e).map e.symm := (TauCeti.Place.map_map_symm (e := e.symm) P).symm
    _ = (Q.map e).map e.symm := by rw [hPe, hQe]
    _ = Q := TauCeti.Place.map_map_symm (e := e.symm) Q

private theorem ord_restrict_lt_zero_of_ord_algebraMap_lt_zero {k F F' : Type*}
    [Field k] [Field F] [Field F'] [Algebra k F] [Algebra F F'] [Algebra k F']
    [IsScalarTower k F F'] [Algebra.IsIntegral F F']
    (P' : TauCeti.Place k F') {x : F} (hx : P'.ord (algebraMap F F' x) < 0) :
    (P'.restrict k F).ord x < 0 := by
  have hmul := TauCeti.Place.ord_algebraMap_restrict k F P' x
  have hram : (0 : ℤ) < TauCeti.Place.ramificationIdx F P' :=
    mod_cast TauCeti.Place.ramificationIdx_pos F P'
  by_contra! hle
  have hnonneg : (0 : ℤ) ≤ (TauCeti.Place.ramificationIdx F P' : ℤ) * (P'.restrict k F).ord x :=
    mul_nonneg hram.le hle
  rw [← hmul] at hnonneg
  exact hx.not_ge hnonneg

private theorem fullField_inductive_succ_step (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) (n : ℕ)
    (hF : TauCeti.IsFunctionField K (fullField K r n))
    (hex : IsIntegrallyClosedIn K (fullField K r n))
    (P : TauCeti.Place K (fullField K r n)) (hPdeg : P.degree = 1)
    (hPx : P.ord (gen K r n (Fin.last n)) = -1)
    (hPx0 : P.ord (gen K r n 0) = -(r ^ n : ℤ)) :
    let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
    let _ := fullField_isScalarTower (K := K) (r := r) (Nat.le_succ n)
    let _ := fullField_isIntegral_succ K hr n
    TauCeti.IsFunctionField K (fullField K r (n + 1)) ∧
    IsIntegrallyClosedIn K (fullField K r (n + 1)) ∧
    ∃ P' : TauCeti.Place K (fullField K r (n + 1)),
      P'.degree = 1 ∧
      P'.ord (gen K r (n + 1) (Fin.last (n + 1))) = -1 ∧
      P'.ord (gen K r (n + 1) 0) = -(r ^ (n + 1) : ℤ) ∧
      P'.IsTotallyRamified (fullField K r n) ∧
      P'.restrict K (fullField K r n) = P := by
  classical
  dsimp only
  have hr2 := two_le_of_card_eq_sq hr
  let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
  have : IsScalarTower K (fullField K r n) (fullField K r (n + 1)) :=
    fullField_isScalarTower (Nat.le_succ n)
  set x := gen K r n (Fin.last n)
  set y := gen K r (n + 1) (Fin.last (n + 1))
  set u : fullField K r n := x ^ r / (x ^ (r - 1) + 1)
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [x, h0, TauCeti.Place.ord_zero] at hPx
  have hden0 : x ^ (r - 1) + 1 ≠ 0 := by
    intro h0
    have := congrArg (fun a : fullField K r n ↦ (a : Ambient K)) h0
    have heq : towerGen K r n ^ (r - 1) + 1 = 0 := by simpa [x, coe_gen] using this
    exact towerGen_pow_sub_one_add_one_ne_zero K hr2 n heq
  have hord_den : P.ord (x ^ (r - 1) + 1) = -((r - 1 : ℕ) : ℤ) := by
    have h1 : P.ord (x ^ (r - 1)) = -((r - 1 : ℕ) : ℤ) := by rw [P.ord_pow, hPx]; ring
    have hne : P.ord (x ^ (r - 1)) ≠ P.ord (1 : fullField K r n) := by
      rw [h1, P.ord_one]; omega
    rw [P.ord_add_eq_min_of_ord_ne (pow_ne_zero _ hx0) one_ne_zero hne, h1, P.ord_one]
    omega
  have hord_u : P.ord u = -1 := by
    rw [P.ord_div (pow_ne_zero r hx0) hden0, P.ord_pow, hPx, hord_den]
    omega
  set V := fullFieldTraceKernel K hr n
  let _ : Fintype V := Fintype.ofEquiv _ (fullFieldTraceKernelEquiv K hr n)
  have hV : ∀ c ∈ V, IsAlgebraic K c := isAlgebraic_fullFieldTraceKernel K hr n
  have hgen : (fullField K r n)⟮y⟯ = ⊤ := adjoin_gen_eq_top K r n
  have hy : aeval y V.additivePolynomial =
      algebraMap (fullField K r n) (fullField K r (n + 1)) u := by
    rw [additivePolynomial_fullFieldTraceKernel K hr n, map_add, map_pow, aeval_X]
    exact gen_succ_eq K hr2 n
  have hcardV : Fintype.card V = r := card_fullFieldTraceKernel K hr n
  have haev0 : aeval (0 : fullField K r n) V.additivePolynomial = 0 := by
    rw [additivePolynomial_fullFieldTraceKernel K hr n, map_add, map_pow, aeval_X,
      zero_pow (by omega : r ≠ 0), add_zero]
  have hpole : ∃ w : fullField K r n, P.ord (u - aeval w V.additivePolynomial) < 0 ∧
      Int.gcd (Fintype.card V) (P.ord (u - aeval w V.additivePolynomial)) = 1 :=
    ⟨0, by simp [haev0, hord_u], by rw [haev0, sub_zero, hord_u, hcardV]; simp⟩
  have : FiniteDimensional (fullField K r n) (fullField K r (n + 1)) :=
    fullField_finiteDimensional_succ K hr n
  have : Algebra.IsIntegral (fullField K r n) (fullField K r (n + 1)) :=
    fullField_isIntegral_succ K hr n
  have hF' : TauCeti.IsFunctionField K (fullField K r (n + 1)) := hF.finite_extension
  have hex' : IsIntegrallyClosedIn K (fullField K r (n + 1)) :=
    TauCeti.isIntegrallyClosedIn_of_exists_reduced_additivePolynomial_pole V hF hex hV hgen hy
      P hpole
  obtain ⟨P', hP'res⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional hF hF' P
  dsimp only at hP'res
  have hu' : (P'.restrict K (fullField K r n)).ord u < 0 := by rw [hP'res, hord_u]; omega
  have hcop' : Int.gcd (Fintype.card V) ((P'.restrict K (fullField K r n)).ord u) = 1 := by
    rw [hP'res, hord_u, hcardV]; simp
  have htot : P'.IsTotallyRamified (fullField K r n) :=
    TauCeti.Place.isTotallyRamified_of_aeval_additivePolynomial_eq_of_gcd_ord_eq_one K
      (fullField K r n) V hV hgen hy hu' hcop'
  have hram : TauCeti.Place.ramificationIdx (fullField K r n) P' = r :=
    (TauCeti.Place.ramificationIdx_eq_card_of_aeval_additivePolynomial_eq_of_gcd_ord_eq_one
      K (fullField K r n) V hV hgen hy hu' hcop').trans hcardV
  have hP'y : P'.ord y = -1 := by
    rw [TauCeti.Place.ord_eq_of_aeval_additivePolynomial_eq_of_gcd_ord_eq_one K (fullField K r n)
      V hV hgen hy hu' hcop', hP'res, hord_u]
  have hP'deg : P'.degree = 1 := by
    have hmul := TauCeti.Place.finrank_mul_degree_eq_relativeDegree_mul_degree_restrict K
      (fullField K r n) P'
    have hrel := TauCeti.Place.relativeDegree_eq_one_of_isTotallyRamified
      (k := K) (F := fullField K r n) htot
    rw [hrel, hP'res, hPdeg, Module.finrank_self, one_mul, one_mul] at hmul
    exact hmul
  have h0eq : gen K r (n + 1) 0 =
      algebraMap (fullField K r n) (fullField K r (n + 1)) (gen K r n 0) := by
    simp [gen_castSucc]
  have hP'0 : P'.ord (gen K r (n + 1) 0) = -(r ^ (n + 1) : ℤ) := by
    rw [h0eq, TauCeti.Place.ord_algebraMap_restrict K (fullField K r n) P', hram, hP'res, hPx0,
      pow_succ]
    ring
  exact ⟨hF', hex', P', hP'deg, hP'y, hP'0, htot, hP'res⟩

private theorem fullField_inductive_succ (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) (n : ℕ)
    (ih : TauCeti.IsFunctionField K (fullField K r n) ∧
      IsIntegrallyClosedIn K (fullField K r n) ∧
      (∃ P : TauCeti.Place K (fullField K r n), P.degree = 1 ∧
        P.ord (gen K r n (Fin.last n)) = -1 ∧
        P.ord (gen K r n 0) = -(r ^ n : ℤ)) ∧
      (∀ P Q : TauCeti.Place K (fullField K r n),
        P.ord (gen K r n 0) < 0 → Q.ord (gen K r n 0) < 0 → P = Q)) :
    TauCeti.IsFunctionField K (fullField K r (n + 1)) ∧
    IsIntegrallyClosedIn K (fullField K r (n + 1)) ∧
    (∃ P : TauCeti.Place K (fullField K r (n + 1)), P.degree = 1 ∧
      P.ord (gen K r (n + 1) (Fin.last (n + 1))) = -1 ∧
      P.ord (gen K r (n + 1) 0) = -(r ^ (n + 1) : ℤ)) ∧
    (∀ P Q : TauCeti.Place K (fullField K r (n + 1)),
      P.ord (gen K r (n + 1) 0) < 0 → Q.ord (gen K r (n + 1) 0) < 0 → P = Q) := by
  obtain ⟨hF, hex, ⟨P, hPdeg, hPx, hPx0⟩, huniq⟩ := ih
  have hr2 := two_le_of_card_eq_sq hr
  let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
  have : IsScalarTower K (fullField K r n) (fullField K r (n + 1)) :=
    fullField_isScalarTower (Nat.le_succ n)
  have : FiniteDimensional (fullField K r n) (fullField K r (n + 1)) :=
    fullField_finiteDimensional_succ K hr n
  have : Algebra.IsIntegral (fullField K r n) (fullField K r (n + 1)) :=
    fullField_isIntegral_succ K hr n
  have hstep := fullField_inductive_succ_step K hr n hF hex P hPdeg hPx hPx0
  dsimp only at hstep
  obtain ⟨hF', hex', P', hP'deg, hP'y, hP'0, htot, hP'res⟩ := hstep
  refine ⟨hF', hex', ⟨P', hP'deg, hP'y, hP'0⟩, fun Q₁ Q₂ hQ₁ hQ₂ ↦ ?_⟩
  have hP0_neg : P.ord (gen K r n 0) < 0 := by
    rw [hPx0]
    have : (0 : ℤ) < (r ^ n : ℤ) := by exact_mod_cast pow_pos (by omega : 0 < r) n
    omega
  have h0eq : gen K r (n + 1) 0 =
      algebraMap (fullField K r n) (fullField K r (n + 1)) (gen K r n 0) := by
    simp [gen_castSucc]
  have hres1 : Q₁.restrict K (fullField K r n) = P :=
    huniq _ P (ord_restrict_lt_zero_of_ord_algebraMap_lt_zero Q₁ (h0eq ▸ hQ₁)) hP0_neg
  have hres2 : Q₂.restrict K (fullField K r n) = P :=
    huniq _ P (ord_restrict_lt_zero_of_ord_algebraMap_lt_zero Q₂ (h0eq ▸ hQ₂)) hP0_neg
  exact (TauCeti.Place.eq_of_isTotallyRamified (k := K) (F := fullField K r n) htot
    (hres1.trans hP'res.symm)).trans
    (TauCeti.Place.eq_of_isTotallyRamified (k := K) (F := fullField K r n) htot
      (hres2.trans hP'res.symm)).symm

private theorem fullField_inductive (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) :
    ∀ n : ℕ,
      TauCeti.IsFunctionField K (fullField K r n) ∧
      IsIntegrallyClosedIn K (fullField K r n) ∧
      (∃ P : TauCeti.Place K (fullField K r n), P.degree = 1 ∧
        P.ord (gen K r n (Fin.last n)) = -1 ∧
        P.ord (gen K r n 0) = -(r ^ n : ℤ)) ∧
      (∀ P Q : TauCeti.Place K (fullField K r n),
        P.ord (gen K r n 0) < 0 → Q.ord (gen K r n 0) < 0 → P = Q)
  | 0 => fullField_inductive_zero K
  | n + 1 => fullField_inductive_succ K hr n (fullField_inductive K hr n)

/-- Every level `fullField K r n` is a function field over `K`. -/
theorem fullField_isFunctionField (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) (n : ℕ) :
    TauCeti.IsFunctionField K (fullField K r n) :=
  (fullField_inductive K hr n).1

/-- `K` is algebraically closed in every level `fullField K r n`. -/
theorem fullField_isIntegrallyClosedIn (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) (n : ℕ) :
    IsIntegrallyClosedIn K (fullField K r n) :=
  (fullField_inductive K hr n).2.1

/-- The unique infinite place `P_∞` of `fullField K r n` (the pole of `x_0`). -/
noncomputable def fullFieldInftyPlace (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) (n : ℕ) : TauCeti.Place K (fullField K r n) :=
  Classical.choose (fullField_inductive K hr n).2.2.1

/-- `fullFieldInftyPlace` is a rational place of degree `1`. -/
theorem degree_fullFieldInftyPlace (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) (n : ℕ) :
    (fullFieldInftyPlace K hr n).degree = 1 :=
  (Classical.choose_spec (fullField_inductive K hr n).2.2.1).1

/-- The top generator `x_n` has a simple pole at `fullFieldInftyPlace K hr n`. -/
theorem ord_fullFieldInftyPlace_gen_last (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) (n : ℕ) :
    (fullFieldInftyPlace K hr n).ord (gen K r n (Fin.last n)) = -1 :=
  (Classical.choose_spec (fullField_inductive K hr n).2.2.1).2.1

/-- The initial generator `x_0` has order `-(r ^ n)` at `fullFieldInftyPlace K hr n`. -/
theorem ord_fullFieldInftyPlace_gen_zero (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) (n : ℕ) :
    (fullFieldInftyPlace K hr n).ord (gen K r n 0) = -(r ^ n : ℤ) :=
  (Classical.choose_spec (fullField_inductive K hr n).2.2.1).2.2

/-- A place of `fullField K r n` equals `fullFieldInftyPlace K hr n` iff `x_0` has a pole
there. -/
theorem eq_fullFieldInftyPlace_iff_ord_gen_zero_neg (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) (n : ℕ) (P : TauCeti.Place K (fullField K r n)) :
    P = fullFieldInftyPlace K hr n ↔ P.ord (gen K r n 0) < 0 := by
  have hr2 := two_le_of_card_eq_sq hr
  have hneg : (fullFieldInftyPlace K hr n).ord (gen K r n 0) < 0 := by
    rw [ord_fullFieldInftyPlace_gen_zero K hr n]
    have : (0 : ℤ) < (r ^ n : ℤ) := by exact_mod_cast pow_pos (by omega : 0 < r) n
    omega
  refine ⟨fun h ↦ h ▸ hneg, fun hP ↦ ?_⟩
  exact (fullField_inductive K hr n).2.2.2 P (fullFieldInftyPlace K hr n) hP hneg

private theorem fullFieldInftyPlace_pole_step (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) (n : ℕ) :
    let P := fullFieldInftyPlace K hr n
    P.ord (gen K r n (Fin.last n) ^ r / (gen K r n (Fin.last n) ^ (r - 1) + 1)) = -1 := by
  dsimp only
  have hr2 := two_le_of_card_eq_sq hr
  set P := fullFieldInftyPlace K hr n
  set x := gen K r n (Fin.last n)
  have hPx : P.ord x = -1 := ord_fullFieldInftyPlace_gen_last K hr n
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [x, h0, TauCeti.Place.ord_zero] at hPx
  have hden0 : x ^ (r - 1) + 1 ≠ 0 := by
    intro h0
    have := congrArg (fun a : fullField K r n ↦ (a : Ambient K)) h0
    have heq : towerGen K r n ^ (r - 1) + 1 = 0 := by simpa [x, coe_gen] using this
    exact towerGen_pow_sub_one_add_one_ne_zero K hr2 n heq
  have h1 : P.ord (x ^ (r - 1)) = -((r - 1 : ℕ) : ℤ) := by
    rw [P.ord_pow, hPx]; ring
  have hne : P.ord (x ^ (r - 1)) ≠ P.ord (1 : fullField K r n) := by
    rw [h1, P.ord_one]; omega
  have hden : P.ord (x ^ (r - 1) + 1) = -((r - 1 : ℕ) : ℤ) := by
    rw [P.ord_add_eq_min_of_ord_ne (pow_ne_zero _ hx0) one_ne_zero hne, h1, P.ord_one]
    omega
  rw [P.ord_div (pow_ne_zero r hx0) hden0, P.ord_pow, hPx, hden]
  omega

/-- Each step `F_{n+1} / F_n` is Galois and hence separable. -/
theorem fullField_isSeparable_succ (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) (n : ℕ) :
    let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
    Algebra.IsSeparable (fullField K r n) (fullField K r (n + 1)) := by
  classical
  dsimp only
  let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
  let V := fullFieldTraceKernel K hr n
  let _ : Fintype V := Fintype.ofEquiv _ (fullFieldTraceKernelEquiv K hr n)
  have hy := aeval_additivePolynomial_fullFieldTraceKernel K hr n
  dsimp only at hy
  have := V.isGalois_of_aeval_additivePolynomial_eq hy (adjoin_gen_eq_top K r n)
  exact inferInstance

/-- Each step in the Garcia–Stichtenoth tower has degree `[F_{n+1} : F_n] = r`. -/
theorem fullField_succ_finrank (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) (n : ℕ) :
    let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
    Module.finrank (fullField K r n) (fullField K r (n + 1)) = r := by
  classical
  dsimp only
  have hr2 := two_le_of_card_eq_sq hr
  let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
  have : IsScalarTower K (fullField K r n) (fullField K r (n + 1)) :=
    fullField_isScalarTower (Nat.le_succ n)
  let V := fullFieldTraceKernel K hr n
  let _ : Fintype V := Fintype.ofEquiv _ (fullFieldTraceKernelEquiv K hr n)
  have hy := aeval_additivePolynomial_fullFieldTraceKernel K hr n
  dsimp only at hy
  have hord := fullFieldInftyPlace_pole_step K hr n
  have hcardV : Fintype.card V = r := card_fullFieldTraceKernel K hr n
  have haev0 : aeval (0 : fullField K r n) V.additivePolynomial = 0 := by
    rw [additivePolynomial_fullFieldTraceKernel K hr n, map_add, map_pow, aeval_X,
      zero_pow (by omega : r ≠ 0), add_zero]
  have hpole : ∃ w : fullField K r n,
      (fullFieldInftyPlace K hr n).ord
        ((gen K r n (Fin.last n) ^ r / (gen K r n (Fin.last n) ^ (r - 1) + 1)) -
          aeval w V.additivePolynomial) < 0 ∧
      Int.gcd (Fintype.card V) ((fullFieldInftyPlace K hr n).ord
        ((gen K r n (Fin.last n) ^ r / (gen K r n (Fin.last n) ^ (r - 1) + 1)) -
          aeval w V.additivePolynomial)) = 1 :=
    ⟨0, by rw [haev0, sub_zero, hord]; omega, by rw [haev0, sub_zero, hord, hcardV]; simp⟩
  exact (TauCeti.finrank_eq_card_of_exists_reduced_additivePolynomial_pole V
    (fullField_isFunctionField K hr n) (isAlgebraic_fullFieldTraceKernel K hr n)
    (adjoin_gen_eq_top K r n) hy (fullFieldInftyPlace K hr n) hpole).trans hcardV

/-- Every extension `F_n / F_m` (`m ≤ n`) in the tower is finite-dimensional. -/
theorem fullField_finiteDimensional_mono (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) {m n : ℕ} (hmn : m ≤ n) :
    let _ := fullFieldAlgebra (K := K) (r := r) hmn
    FiniteDimensional (fullField K r m) (fullField K r n) := by
  induction hmn with
  | refl =>
    dsimp only
    let _ := fullFieldAlgebra (K := K) (r := r) (le_refl m)
    have hfg : (⊤ : Submodule (fullField K r m) (fullField K r m)).FG := by
      refine ⟨{(1 : fullField K r m)}, eq_top_iff.mpr fun x _ ↦ ?_⟩
      rw [Finset.coe_singleton, Submodule.mem_span_singleton]
      refine ⟨x, ?_⟩
      change algebraMap (fullField K r m) (fullField K r m) x * 1 = x
      rw [mul_one]
      exact Subtype.ext rfl
    exact Module.finite_def.mpr hfg
  | @step k hk ih =>
    dsimp only
    let _ := fullFieldAlgebra (K := K) (r := r) hk
    let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ k)
    let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ_of_le hk)
    have : FiniteDimensional (fullField K r m) (fullField K r k) := ih
    have : FiniteDimensional (fullField K r k) (fullField K r (k + 1)) :=
      fullField_finiteDimensional_succ K hr k
    have : IsScalarTower (fullField K r m) (fullField K r k) (fullField K r (k + 1)) :=
      .of_algebraMap_eq fun x ↦ Subtype.ext rfl
    exact Module.Finite.trans (fullField K r k) (fullField K r (k + 1))

/-- Every extension `F_n / F_m` (`m ≤ n`) in the tower is integral. -/
theorem fullField_isIntegral_mono (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) {m n : ℕ} (hmn : m ≤ n) :
    let _ := fullFieldAlgebra (K := K) (r := r) hmn
    Algebra.IsIntegral (fullField K r m) (fullField K r n) := by
  dsimp only
  let _ := fullFieldAlgebra (K := K) (r := r) hmn
  have : FiniteDimensional (fullField K r m) (fullField K r n) :=
    fullField_finiteDimensional_mono K hr hmn
  infer_instance

/-- The degree of `F_n` over `F_0 = K(x_0)` is `[F_n : F_0] = r ^ n`. -/
theorem fullField_finrank_over_base (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) :
    ∀ n : ℕ,
      let _ := fullFieldAlgebra (K := K) (r := r) (Nat.zero_le n)
      Module.finrank (fullField K r 0) (fullField K r n) = r ^ n
  | 0 => by
    dsimp only
    let _ := fullFieldAlgebra (K := K) (r := r) (Nat.zero_le 0)
    have h1 : ∀ x : fullField K r 0, algebraMap (fullField K r 0) (fullField K r 0) x = x :=
      fun x ↦ Subtype.ext rfl
    rw [pow_zero]
    refine (@finrank_eq_one_iff_of_ne_zero' (fullField K r 0) (fullField K r 0) _ _
      Algebra.toModule (1 : fullField K r 0) one_ne_zero).mpr fun w ↦ ⟨w, ?_⟩
    change algebraMap (fullField K r 0) (fullField K r 0) w * 1 = w
    rw [h1 w, mul_one]
  | n + 1 => by
    dsimp only
    let _ := fullFieldAlgebra (K := K) (r := r) (Nat.zero_le n)
    let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
    let _ := fullFieldAlgebra (K := K) (r := r) (Nat.zero_le (n + 1))
    have : IsScalarTower (fullField K r 0) (fullField K r n) (fullField K r (n + 1)) :=
      .of_algebraMap_eq fun x ↦ Subtype.ext rfl
    have : FiniteDimensional (fullField K r 0) (fullField K r n) :=
      fullField_finiteDimensional_mono K hr (Nat.zero_le n)
    have : FiniteDimensional (fullField K r n) (fullField K r (n + 1)) :=
      fullField_finiteDimensional_succ K hr n
    have : Module.Free (fullField K r 0) (fullField K r n) :=
      @Module.Free.of_divisionRing (fullField K r 0) (fullField K r n) _ _ Algebra.toModule
    have : Module.Free (fullField K r n) (fullField K r (n + 1)) :=
      @Module.Free.of_divisionRing (fullField K r n) (fullField K r (n + 1)) _ _ Algebra.toModule
    have hn : Module.finrank (fullField K r 0) (fullField K r n) = r ^ n :=
      fullField_finrank_over_base K hr n
    have hs : Module.finrank (fullField K r n) (fullField K r (n + 1)) = r :=
      fullField_succ_finrank K hr n
    rw [← Module.finrank_mul_finrank (fullField K r 0) (fullField K r n) (fullField K r (n + 1)),
      hn, hs, pow_succ]

/-- The minimal polynomial of `x_{n+1}` over `F_n` is
`X ^ r + X - C (x_n ^ r / (x_n ^ (r - 1) + 1))`. -/
theorem minpoly_gen_succ (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) (n : ℕ) :
    let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
    minpoly (fullField K r n) (gen K r (n + 1) (Fin.last (n + 1))) =
      X ^ r + X - C (gen K r n (Fin.last n) ^ r / (gen K r n (Fin.last n) ^ (r - 1) + 1)) := by
  dsimp only
  have hr2 := two_le_of_card_eq_sq hr
  let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
  let y := gen K r (n + 1) (Fin.last (n + 1))
  let u : fullField K r n :=
    gen K r n (Fin.last n) ^ r / (gen K r n (Fin.last n) ^ (r - 1) + 1)
  let f : (fullField K r n)[X] := X ^ r + X - C u
  have hdeg1 : (X - C u : (fullField K r n)[X]).degree < (X ^ r : (fullField K r n)[X]).degree := by
    have hle : (X - C u : (fullField K r n)[X]).degree ≤ 1 :=
      (degree_sub_le _ _).trans (max_le degree_X_le (degree_C_le.trans (by simp)))
    have hgt : (1 : WithBot ℕ) < r := by exact_mod_cast (by omega : 1 < r)
    rw [degree_X_pow]
    exact hle.trans_lt hgt
  have hf_mon : f.Monic := by
    rw [show f = X ^ r + (X - C u) by ring]
    exact (monic_X_pow r).add_of_left hdeg1
  have hf_deg : f.natDegree = r := by
    rw [show f = X ^ r + (X - C u) by ring, natDegree_add_eq_left_of_degree_lt hdeg1,
      natDegree_X_pow]
  have hf_root : aeval y f = 0 := by
    simp only [f, map_sub, map_add, map_pow, aeval_X, aeval_C, sub_eq_zero]
    exact gen_succ_eq K hr2 n
  have : FiniteDimensional (fullField K r n) (fullField K r (n + 1)) :=
    fullField_finiteDimensional_succ K hr n
  have hint : IsIntegral (fullField K r n) y := Algebra.IsIntegral.isIntegral y
  have hmin_mon : (minpoly (fullField K r n) y).Monic := minpoly.monic hint
  have hmin_dvd : minpoly (fullField K r n) y ∣ f := minpoly.dvd _ y hf_root
  have hmin_deg : (minpoly (fullField K r n) y).natDegree = r := by
    rw [← IntermediateField.adjoin.finrank hint, adjoin_gen_eq_top K r n,
      IntermediateField.finrank_top']
    exact fullField_succ_finrank K hr n
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmin_mon hf_mon hmin_dvd
    (by rw [hf_deg, hmin_deg])).symm

/-- `fullFieldInftyPlace K hr n` restricts to `fullFieldInftyPlace K hr m` whenever `m ≤ n`. -/
theorem restrict_fullFieldInftyPlace (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) {m n : ℕ} (hmn : m ≤ n) :
    let _ := fullFieldAlgebra (K := K) (r := r) hmn
    let _ := fullField_isScalarTower (K := K) (r := r) hmn
    let _ := fullField_isIntegral_mono K hr hmn
    (fullFieldInftyPlace K hr n).restrict K (fullField K r m) =
      fullFieldInftyPlace K hr m := by
  dsimp only
  let _ := fullFieldAlgebra (K := K) (r := r) hmn
  have : Algebra.IsIntegral (fullField K r m) (fullField K r n) :=
    fullField_isIntegral_mono K hr hmn
  have : IsScalarTower K (fullField K r m) (fullField K r n) := fullField_isScalarTower hmn
  rw [eq_fullFieldInftyPlace_iff_ord_gen_zero_neg K hr m]
  have h0eq : gen K r n 0 = algebraMap (fullField K r m) (fullField K r n) (gen K r m 0) := by
    simp [gen_castSucc]
  have hmul := TauCeti.Place.ord_algebraMap_restrict K (fullField K r m)
    (fullFieldInftyPlace K hr n) (gen K r m 0)
  rw [← h0eq, ord_fullFieldInftyPlace_gen_zero K hr n] at hmul
  have hram : (0 : ℤ) < TauCeti.Place.ramificationIdx (fullField K r m)
      (fullFieldInftyPlace K hr n) :=
    mod_cast TauCeti.Place.ramificationIdx_pos (fullField K r m) (fullFieldInftyPlace K hr n)
  have hrpos : (0 : ℤ) < (r ^ n : ℤ) := by
    have := two_le_of_card_eq_sq hr
    exact_mod_cast pow_pos (by omega : 0 < r) n
  by_contra! hle
  have hnonneg : (0 : ℤ) ≤
      (TauCeti.Place.ramificationIdx (fullField K r m) (fullFieldInftyPlace K hr n) : ℤ) *
        ((fullFieldInftyPlace K hr n).restrict K (fullField K r m)).ord (gen K r m 0) :=
    mul_nonneg hram.le hle
  omega

/-- `fullFieldInftyPlace K hr (n + 1)` is totally ramified over `fullField K r n`. -/
theorem isTotallyRamified_fullFieldInftyPlace_succ (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) (n : ℕ) :
    let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
    let _ := fullField_isIntegral_mono K hr (Nat.le_succ n)
    (fullFieldInftyPlace K hr (n + 1)).IsTotallyRamified (fullField K r n) := by
  classical
  dsimp only
  let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
  have : Algebra.IsIntegral (fullField K r n) (fullField K r (n + 1)) :=
    fullField_isIntegral_mono K hr (Nat.le_succ n)
  have : IsScalarTower K (fullField K r n) (fullField K r (n + 1)) :=
    fullField_isScalarTower (Nat.le_succ n)
  let V := fullFieldTraceKernel K hr n
  let _ : Fintype V := Fintype.ofEquiv _ (fullFieldTraceKernelEquiv K hr n)
  have hy := aeval_additivePolynomial_fullFieldTraceKernel K hr n
  dsimp only at hy
  have hres : (fullFieldInftyPlace K hr (n + 1)).restrict K (fullField K r n) =
      fullFieldInftyPlace K hr n := restrict_fullFieldInftyPlace K hr (Nat.le_succ n)
  have hord : ((fullFieldInftyPlace K hr (n + 1)).restrict K (fullField K r n)).ord
      (gen K r n (Fin.last n) ^ r / (gen K r n (Fin.last n) ^ (r - 1) + 1)) = -1 := by
    rw [hres]
    exact fullFieldInftyPlace_pole_step K hr n
  exact TauCeti.Place.isTotallyRamified_of_aeval_additivePolynomial_eq_of_gcd_ord_eq_one
    K (fullField K r n) V (isAlgebraic_fullFieldTraceKernel K hr n) (adjoin_gen_eq_top K r n) hy
    (by rw [hord]; omega) (by rw [hord]; simp)

/-- At `fullFieldInftyPlace K hr n`, the `j`-th generator `x_j` has order `-(r ^ (n - j))`. -/
theorem ord_fullFieldInftyPlace_gen (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) {n : ℕ} (j : Fin (n + 1)) :
    (fullFieldInftyPlace K hr n).ord (gen K r n j) = -(r ^ (n - j.val) : ℤ) := by
  have hjle : j.val ≤ n := Nat.le_of_lt_succ j.isLt
  have hind : ∀ k : ℕ, (hk : j.val ≤ k) →
      (fullFieldInftyPlace K hr k).ord (gen K r k ⟨j.val, Nat.lt_succ_of_le hk⟩) =
        -(r ^ (k - j.val) : ℤ) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      have hlast : (⟨j.val, Nat.lt_succ_of_le (le_refl j.val)⟩ : Fin (j.val + 1)) =
        Fin.last j.val :=
        Fin.ext rfl
      rw [hlast, Nat.sub_self, pow_zero]
      exact ord_fullFieldInftyPlace_gen_last K hr j.val
    | @succ m hm ih =>
      let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ m)
      have : Algebra.IsIntegral (fullField K r m) (fullField K r (m + 1)) :=
        fullField_isIntegral_mono K hr (Nat.le_succ m)
      have : IsScalarTower K (fullField K r m) (fullField K r (m + 1)) :=
        fullField_isScalarTower (Nat.le_succ m)
      have htot : (fullFieldInftyPlace K hr (m + 1)).IsTotallyRamified (fullField K r m) :=
        isTotallyRamified_fullFieldInftyPlace_succ K hr m
      have hram : TauCeti.Place.ramificationIdx (fullField K r m)
          (fullFieldInftyPlace K hr (m + 1)) = r := by
        rw [TauCeti.Place.isTotallyRamified_iff] at htot
        rw [htot]
        exact fullField_succ_finrank K hr m
      have hcast : gen K r (m + 1) ⟨j.val, Nat.lt_succ_of_le (Nat.le_succ_of_le hm)⟩ =
          algebraMap (fullField K r m) (fullField K r (m + 1))
            (gen K r m ⟨j.val, Nat.lt_succ_of_le hm⟩) := by
        simp [gen_castSucc]
      have hres : (fullFieldInftyPlace K hr (m + 1)).restrict K (fullField K r m) =
          fullFieldInftyPlace K hr m := restrict_fullFieldInftyPlace K hr (Nat.le_succ m)
      rw [hcast, TauCeti.Place.ord_algebraMap_restrict K (fullField K r m)
        (fullFieldInftyPlace K hr (m + 1)), hram, hres, ih, Nat.succ_sub hm, pow_succ]
      ring
  exact hind n hjle

end FullTowerProps

end FunctionField.GarciaStichtenoth
