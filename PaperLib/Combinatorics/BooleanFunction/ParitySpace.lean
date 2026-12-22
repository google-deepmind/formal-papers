/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Density
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parity-Vector Spaces and Dual `𝔽₂`-Linear Transformations on the Boolean Cube

This module develops the foundational Boolean-cube Walsh–Fourier analysis, multilinear polynomial
degree, and `𝔽₂`-linear algebra of parity characters on finite Boolean cubes `ι → Bool`:
identifying subsets `S : Finset ι` with indicator vectors `parityVec S : ι → ZMod 2`,
defining parity spans `paritySpan` and parity dimensions `parityDim`, and constructing dual
(transpose) `𝔽₂`-linear transformations together with their action on Walsh–Fourier coefficients and
`𝔽₂`-polynomial degree.

## Main definitions

* `PaperLib.BooleanFunction.BitString`, `PaperLib.BooleanFunction.fstBits`,
  `PaperLib.BooleanFunction.sndBits`: fixed-length bit strings and half-word projections.
* `PaperLib.BooleanFunction.bitVal`, `PaperLib.BooleanFunction.signVal`,
  `PaperLib.BooleanFunction.parityOn`: `0`/`1` ring embeddings, `±1` real sign embeddings, and
  subset parity on Boolean cubes.
* `PaperLib.BooleanFunction.chi`, `PaperLib.BooleanFunction.fourierCoeff`: Walsh characters and
  Walsh–Fourier coefficients on finite Boolean cubes.
* `PaperLib.BooleanFunction.monomial`, `PaperLib.BooleanFunction.lowDegree`,
  `PaperLib.BooleanFunction.totalDegree`: multilinear monomials, low-degree function subspaces, and
  algebraic total degree over a commutative ring.
* `PaperLib.BooleanFunction.parityVec`, `PaperLib.BooleanFunction.parityVecEquiv`: identification of
  `Finset ι` with `ι → ZMod 2` sending symmetric difference to addition.
* `PaperLib.BooleanFunction.boolToZModVal`, `PaperLib.BooleanFunction.zmodToBoolVal`,
  `PaperLib.BooleanFunction.bitStringZModEquiv`: coordinatewise correspondence between `ι → Bool`
  and `ι → ZMod 2`.
* `PaperLib.BooleanFunction.applyF2Linear`, `PaperLib.BooleanFunction.transposeF2Linear`,
  `PaperLib.BooleanFunction.transposeF2Equiv`, `PaperLib.BooleanFunction.dualParitySet`,
  `PaperLib.BooleanFunction.applyF2Equiv`: Boolean action and dot-product adjoint of `𝔽₂`-linear
  maps.
* `PaperLib.BooleanFunction.paritySpan`, `PaperLib.BooleanFunction.parityDim`: `𝔽₂`-linear span and
  dimension of a family of character indices.

## Main results

* `PaperLib.BooleanFunction.sum_fourierCoeff_mul_chi`,
  `PaperLib.BooleanFunction.expect_mul_eq_sum_fourierCoeff_mul`,
  `PaperLib.BooleanFunction.expect_sq_eq_sum_fourierCoeff_sq`: Walsh–Fourier inversion, Plancherel,
  and Parseval identities.
* `PaperLib.BooleanFunction.one_le_dens_mul_card_fourierCoeff_ne_zero`: the uncertainty principle on
  the Boolean cube.
* `PaperLib.BooleanFunction.abs_fourierCoeff_signVal_dotProduct_fstBits_sndBits`: flat Fourier
  spectrum of the mod-2 inner product function.
* `PaperLib.BooleanFunction.totalDegree_le_iff_mem_lowDegree`: characterization of algebraic total
  degree via low-degree subspaces.
* `PaperLib.BooleanFunction.fourierCoeff_comp_applyF2Linear`: Walsh–Fourier pullback formula along
  an arbitrary `𝔽₂`-linear map.
* `PaperLib.BooleanFunction.mem_lowDegree_comp_applyF2Linear`: pullback along an `𝔽₂`-linear map
  does not increase `𝔽₂`-polynomial degree.
* `PaperLib.BooleanFunction.exists_basis_subset_of_parityDim`: extraction of a linearly independent
  spanning subfamily of cardinality `parityDim`.
* `PaperLib.BooleanFunction.exists_linearEquiv_extending_finset`: extension of any linearly
  independent family of parities to an `𝔽₂`-linear automorphism of `ι → ZMod 2`.

## References

* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014,
  ISBN 978-1-107-03832-5.
* Sourav Chakraborty, Nikhil S. Mande, Rajat Mittal, Tulasimohan Molli, Manaswi Paraashar, et
  al., *Tight Chang's-lemma-type bounds for Boolean functions*, arXiv:2012.02335 (2020) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.BooleanFunction

open Finset
open scoped BigOperators

variable {ι κ : Type*}

/-! ### Bit strings, `0`/`1` and `±1` embeddings, and parity -/

/-- A string of `n` bits, indexed by its coordinates. -/
abbrev BitString (n : ℕ) : Type := Fin n → Bool

/-- The first `a` bits of an `(a + b)`-bit word. -/
@[expose]
def fstBits {a b : ℕ} (x : BitString (a + b)) : BitString a :=
  ((Fin.appendEquiv a b).symm x).1

/-- The last `b` bits of an `(a + b)`-bit word. -/
@[expose]
def sndBits {a b : ℕ} (x : BitString (a + b)) : BitString b :=
  ((Fin.appendEquiv a b).symm x).2

@[simp] private theorem fstBits_append {a b : ℕ} (u : BitString a) (v : BitString b) :
    fstBits (Fin.append u v) = u :=
  funext fun i ↦ Fin.append_left u v i

@[simp] private theorem sndBits_append {a b : ℕ} (u : BitString a) (v : BitString b) :
    sndBits (Fin.append u v) = v :=
  funext fun i ↦ Fin.append_right u v i

/-- A bit read as `0` or `1` in a commutative ring `R`. -/
@[expose]
def bitVal (R : Type*) [CommRing R] (b : Bool) : R :=
  if b then 1 else 0

/-- The bit `true` reads as `1`. -/
@[simp] theorem bitVal_true {R : Type*} [CommRing R] : bitVal R true = 1 := rfl

/-- The bit `false` reads as `0`. -/
@[simp] theorem bitVal_false {R : Type*} [CommRing R] : bitVal R false = 0 := rfl

/-- A bit read as a real sign: `false ↦ 1` and `true ↦ -1`. -/
@[expose]
def signVal (b : Bool) : ℝ :=
  if b then -1 else 1

/-- The bit `false` reads as the sign `1`. -/
@[simp] theorem signVal_false : signVal false = 1 := rfl

/-- The bit `true` reads as the sign `-1`. -/
@[simp] theorem signVal_true : signVal true = -1 := rfl

/-- Negating a bit negates its sign. -/
@[simp] theorem signVal_not (b : Bool) : signVal (!b) = -signVal b := by
  cases b <;> simp

/-- A sign squares to one. -/
theorem signVal_mul_self (b : Bool) : signVal b * signVal b = 1 := by
  cases b <;> simp

/-- A sign has absolute value one. -/
@[simp] theorem abs_signVal (b : Bool) : |signVal b| = 1 := by
  cases b <;> simp

/-- The sign of an exclusive or is the product of the signs. -/
@[simp] theorem signVal_xor (a b : Bool) : signVal (a ^^ b) = signVal a * signVal b := by
  cases a <;> cases b <;> simp

private theorem signVal_eq_neg_one_pow (b : Bool) : signVal b = (-1) ^ b.toNat := by
  cases b <;> simp

private theorem neg_one_pow_toNat_xor {R : Type*} [CommRing R] (a b : Bool) :
    (-1 : R) ^ (a ^^ b).toNat = (-1) ^ a.toNat * (-1) ^ b.toNat := by
  cases a <;> cases b <;> simp

/-- The real sign of a bit is `1 - 2 * bitVal ℝ b`. -/
theorem signVal_eq_one_sub_two_mul_bitVal (b : Bool) : signVal b = 1 - 2 * bitVal ℝ b := by
  cases b <;> norm_num

private theorem signVal_sum {α : Type*} (s : Finset α) (f : α → Bool) :
    signVal (∑ i ∈ s, f i) = ∏ i ∈ s, signVal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Bool.zero_eq_false]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, Bool.add_eq_xor, signVal_xor, ih]

/-- The parity of the bits of `x` in `s`: whether an odd number of them are true. -/
@[expose]
def parityOn (s : Finset ι) (x : ι → Bool) : Bool :=
  decide (#{i ∈ s | x i = true} % 2 = 1)

private theorem natCast_bool (k : ℕ) : (k : Bool) = decide (k % 2 = 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.cast_succ, ih, Bool.add_eq_xor]
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;>
      simp [h, Nat.succ_mod_two_eq_one_iff, Bool.one_eq_true]

/-- The parity on `s` is the sum of the bits in the Boolean ring `Bool`. -/
theorem parityOn_eq_sum (s : Finset ι) (x : ι → Bool) : parityOn s x = ∑ i ∈ s, x i := by
  have h (b : Bool) : b = if b = true then 1 else 0 := by cases b <;> rfl
  rw [sum_congr rfl fun i _ ↦ h (x i), sum_boole, natCast_bool]
  rfl

/-- The parity on the empty set is `false`. -/
@[simp] theorem parityOn_empty (x : ι → Bool) : parityOn ∅ x = false := by
  rw [parityOn_eq_sum, sum_empty]; rfl

/-- The parity on a singleton `{i}` is the bit `x i`. -/
@[simp] theorem parityOn_singleton (i : ι) (x : ι → Bool) : parityOn {i} x = x i := by
  rw [parityOn_eq_sum, sum_singleton]

/-- Adding a new position `i ∉ s` exclusive-ors `x i` into the parity. -/
theorem parityOn_insert [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∉ s) (x : ι → Bool) :
    parityOn (insert i s) x = (x i ^^ parityOn s x) := by
  simp only [parityOn_eq_sum]
  exact sum_insert hi

/-- The parity on a symmetric difference is the exclusive or of the parities. -/
theorem parityOn_symmDiff [DecidableEq ι] (s t : Finset ι) (x : ι → Bool) :
    parityOn (symmDiff s t) x = (parityOn s x ^^ parityOn t x) := by
  have hsdiff := sum_sdiff (f := x) (inter_subset_union : s ∩ t ⊆ s ∪ t)
  have hunion := sum_union_inter (s₁ := s) (s₂ := t) (f := x)
  rw [symmDiff_eq_sup_sdiff_inf, parityOn_eq_sum, parityOn_eq_sum, parityOn_eq_sum,
    ← Bool.add_eq_xor, ← hunion, ← hsdiff, add_assoc, BooleanRing.add_self, add_zero]

/-- Parities are additive under coordinatewise exclusive or. -/
theorem parityOn_add (S : Finset ι) (x y : ι → Bool) :
    parityOn S (x + y) = (parityOn S x ^^ parityOn S y) := by
  simp only [parityOn_eq_sum]
  exact sum_add_distrib

/-! ### Walsh characters and Fourier analysis on the Boolean cube -/

/-- The Walsh character of a set `S` of coordinates with values in a commutative ring `R`:
`χ_S(x) = ∏ i ∈ S, (-1) ^ (x i).toNat`. -/
@[expose]
def chi (R : Type*) [CommRing R] (S : Finset ι) (x : ι → Bool) : R :=
  ∏ i ∈ S, (-1) ^ (x i).toNat

/-- The character of the empty set is the constant `1`. -/
@[simp] theorem chi_empty {R : Type*} [CommRing R] (x : ι → Bool) : chi R ∅ x = 1 :=
  prod_empty

private def chiChar (R : Type*) [CommRing R] (S : Finset ι) : AddChar (ι → Bool) R where
  toFun := chi R S
  map_zero_eq_one' := prod_eq_one fun _ _ ↦ by simp [Bool.zero_eq_false]
  map_add_eq_mul' x y := by
    simp only [chi, Pi.add_apply, Bool.add_eq_xor, neg_one_pow_toNat_xor, prod_mul_distrib]

/-- Characters are multiplicative in the Boolean input. -/
theorem chi_add {R : Type*} [CommRing R] (S : Finset ι) (x y : ι → Bool) :
    chi R S (x + y) = chi R S x * chi R S y :=
  (chiChar R S).map_add_eq_mul x y

/-- Every character evaluates to `1` at the all-`false` string. -/
@[simp] theorem chi_zero {R : Type*} [CommRing R] (S : Finset ι) : chi R S 0 = 1 :=
  (chiChar R S).map_zero_eq_one

/-- Every character squares to `1`. -/
theorem chi_mul_self {R : Type*} [CommRing R] (S : Finset ι) (x : ι → Bool) :
    chi R S x * chi R S x = 1 := by
  rw [chi, ← prod_mul_distrib]
  exact prod_eq_one fun i _ ↦ by cases x i <;> simp

/-- Characters multiply via symmetric difference of index sets. -/
theorem chi_mul_chi {R : Type*} [CommRing R] [DecidableEq ι] (S T : Finset ι) (x : ι → Bool) :
    chi R S x * chi R T x = chi R (symmDiff S T) x := by
  have h {A U : Finset ι} (hAU : A ⊆ U) :
      chi R A x = ∏ i ∈ U, if i ∈ A then (-1) ^ (x i).toNat else 1 := by
    rw [prod_ite_mem, inter_eq_right.2 hAU, chi]
  rw [h subset_union_left, h subset_union_right, h (symmDiff_le_sup (α := Finset ι)),
    ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT, mem_symmDiff, ← pow_add]

/-- The real character of `S` is the real sign of the parity of the bits in `S`. -/
theorem chi_eq_signVal_parityOn (S : Finset ι) (x : ι → Bool) :
    chi ℝ S x = signVal (parityOn S x) := by
  classical
  rw [signVal_eq_neg_one_pow]
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [chi, prod_insert hi, ← chi, ih, parityOn_insert hi, neg_one_pow_toNat_xor]

/-- A real character has absolute value `1`. -/
@[simp] theorem abs_chi (T : Finset ι) (x : ι → Bool) : |chi ℝ T x| = 1 := by
  rw [chi_eq_signVal_parityOn, abs_signVal]

/-- A linear combination of real characters is bounded by the `ℓ₁` norm of its weights. -/
theorem abs_sum_mul_chi_le (s : Finset (Finset ι)) (c : Finset ι → ℝ) (x : ι → Bool) :
    |∑ S ∈ s, c S * chi ℝ S x| ≤ ∑ S ∈ s, |c S| :=
  (abs_sum_le_sum_abs _ _).trans_eq (by simp only [abs_mul, abs_chi, mul_one])

private theorem chiChar_eq_zero_iff {S : Finset ι} : chiChar ℝ S = 0 ↔ S = ∅ := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact AddChar.ext _ _ chi_empty⟩
  by_contra hS
  obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.1 hS
  have h' := DFunLike.congr_fun h (Function.update (0 : ι → Bool) i true)
  change chi ℝ S (Function.update (0 : ι → Bool) i true) = 1 at h'
  have hval : chi ℝ S (Function.update (0 : ι → Bool) i true) = -1 := by
    rw [chi, ← mul_prod_erase S _ hi, Function.update_self]
    have hrest : ∏ j ∈ S.erase i, (-1 : ℝ) ^ (Function.update (0 : ι → Bool) i true j).toNat = 1 :=
      prod_eq_one fun j hj ↦ by
        rw [Function.update_of_ne (ne_of_mem_erase hj)]; simp [Bool.zero_eq_false]
    rw [hrest]; norm_num
  linarith

private theorem sum_chi_mul_chi [Fintype ι] (x y : ι → Bool) :
    ∑ S, chi ℝ S x * chi ℝ S y = if x = y then 2 ^ Fintype.card ι else 0 := by
  classical
  have h (i : ι) :
      1 + (-1 : ℝ) ^ (x i).toNat * (-1) ^ (y i).toNat = if x i = y i then 2 else 0 := by
    cases x i <;> cases y i <;> norm_num
  have hpow : ∑ S ∈ (univ : Finset ι).powerset, chi ℝ S x * chi ℝ S y =
      if ∀ i ∈ (univ : Finset ι), x i = y i then 2 ^ Fintype.card ι else 0 := by
    simp only [chi, ← prod_mul_distrib]
    rw [← prod_one_add, prod_congr rfl fun i _ ↦ h i, prod_ite_zero, prod_const, card_univ]
    convert rfl
  rw [← powerset_univ, hpow]
  simp only [mem_univ, forall_const, ← funext_iff]

private theorem coe_chiChar (R : Type*) [CommRing R] (S : Finset ι) :
    ⇑(chiChar R S) = chi R S :=
  rfl

/-- The characters of nonempty sets sum to zero. -/
theorem sum_chi [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    ∑ x, chi ℝ S x = if S = ∅ then 2 ^ Fintype.card ι else 0 := by
  rw [← coe_chiChar, AddChar.sum_eq_ite]
  simp [chiChar_eq_zero_iff]

/-- The characters of nonempty sets have expectation zero. -/
theorem expect_chi [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    𝔼 x, chi ℝ S x = if S = ∅ then 1 else 0 := by
  rw [← coe_chiChar, AddChar.expect_eq_ite]
  simp [chiChar_eq_zero_iff]

/-- Walsh characters are orthonormal under uniform expectation. -/
theorem expect_chi_mul_chi [Fintype ι] [DecidableEq ι] (S T : Finset ι) :
    𝔼 x, chi ℝ S x * chi ℝ T x = if S = T then 1 else 0 := by
  simp only [chi_mul_chi, expect_chi, ← bot_eq_empty, symmDiff_eq_bot]

/-- The Walsh–Fourier coefficient `f̂(S) = 𝔼 x, f x * χ_S(x)` of `f : (ι → Bool) → ℝ`. -/
@[expose]
noncomputable def fourierCoeff [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ)
    (S : Finset ι) : ℝ :=
  𝔼 x, f x * chi ℝ S x

/-- Normalized sum formula for `fourierCoeff f S`. -/
theorem fourierCoeff_eq_sum [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) (S : Finset ι) :
    fourierCoeff f S = (∑ x, f x * chi ℝ S x) / 2 ^ Fintype.card ι := by
  simp [fourierCoeff, expect_eq_sum_div_card]

/-- Fourier coefficients are additive. -/
theorem fourierCoeff_add [Fintype ι] [DecidableEq ι] (f g : (ι → Bool) → ℝ) (S : Finset ι) :
    fourierCoeff (fun x ↦ f x + g x) S = fourierCoeff f S + fourierCoeff g S := by
  simp only [fourierCoeff, add_mul, expect_add_distrib]

/-- Fourier coefficients commute with subtraction. -/
theorem fourierCoeff_sub [Fintype ι] [DecidableEq ι] (f g : (ι → Bool) → ℝ) (S : Finset ι) :
    fourierCoeff (fun x ↦ f x - g x) S = fourierCoeff f S - fourierCoeff g S := by
  simp only [fourierCoeff, sub_mul, expect_sub_distrib]

/-- Fourier coefficients commute with scalar multiplication. -/
theorem fourierCoeff_const_mul [Fintype ι] [DecidableEq ι] (c : ℝ) (f : (ι → Bool) → ℝ)
    (S : Finset ι) :
    fourierCoeff (fun x ↦ c * f x) S = c * fourierCoeff f S := by
  simp only [fourierCoeff, mul_assoc, mul_expect]

/-- Fourier coefficients commute with finite linear combinations. -/
theorem fourierCoeff_sum_mul [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α]
    (c : α → ℝ) (f : α → (ι → Bool) → ℝ) (S : Finset ι) :
    fourierCoeff (fun x ↦ ∑ i, c i * f i x) S = ∑ i, c i * fourierCoeff (f i) S := by
  simp only [fourierCoeff, sum_mul, mul_assoc]
  rw [expect_sum_comm]
  simp only [← mul_expect]

/-- Multiplying by a character shifts Fourier coefficients by symmetric difference. -/
theorem fourierCoeff_chi_mul [Fintype ι] [DecidableEq ι] (T : Finset ι) (f : (ι → Bool) → ℝ)
    (S : Finset ι) :
    fourierCoeff (fun x ↦ chi ℝ T x * f x) S = fourierCoeff f (symmDiff T S) := by
  simp only [fourierCoeff, ← chi_mul_chi, mul_comm (chi ℝ T _), mul_assoc]

/-- Fourier coefficients of a translate `x ↦ g (x + y)`. -/
theorem fourierCoeff_comp_add [Fintype ι] [DecidableEq ι] (g : (ι → Bool) → ℝ) (y : ι → Bool)
    (S : Finset ι) :
    fourierCoeff (fun x ↦ g (x + y)) S = chi ℝ S y * fourierCoeff g S := by
  rw [fourierCoeff, fourierCoeff, mul_expect]
  refine Fintype.expect_equiv (Equiv.addRight y) _ _ fun x ↦ ?_
  rw [Equiv.coe_addRight, chi_add]
  linear_combination (-(g (x + y) * chi ℝ S x)) * chi_mul_self (R := ℝ) S y

/-- Fourier coefficients of a constant function. -/
theorem fourierCoeff_const [Fintype ι] [DecidableEq ι] (c : ℝ) (S : Finset ι) :
    fourierCoeff (fun _ ↦ c) S = if S = ∅ then c else 0 := by
  simp only [fourierCoeff, ← mul_expect, expect_chi, mul_ite, mul_one, mul_zero]

/-- Fourier coefficients of the point indicator `x ↦ if x = a then 1 else 0`. -/
theorem fourierCoeff_ite_eq [Fintype ι] [DecidableEq ι] (a : ι → Bool) (S : Finset ι) :
    fourierCoeff (fun x ↦ if x = a then (1 : ℝ) else 0) S = chi ℝ S a / 2 ^ Fintype.card ι := by
  rw [fourierCoeff_eq_sum]
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]

/-- Fourier coefficients of the signed point indicator `x ↦ signVal (decide (x = a))`. -/
theorem fourierCoeff_signVal_decide_eq [Fintype ι] [DecidableEq ι] (a : ι → Bool) (S : Finset ι) :
    fourierCoeff (fun x ↦ signVal (decide (x = a))) S =
      (if S = ∅ then 1 else 0) - 2 * (chi ℝ S a / 2 ^ Fintype.card ι) := by
  have h : (fun x ↦ signVal (decide (x = a))) =
      fun x ↦ (1 : ℝ) - 2 * (if x = a then 1 else 0) := by
    funext x; by_cases hx : x = a <;> norm_num [hx]
  rw [h, fourierCoeff_sub, fourierCoeff_const_mul, fourierCoeff_const, fourierCoeff_ite_eq]

/-- Orthonormality of Walsh characters expressed via `fourierCoeff`. -/
@[simp] theorem fourierCoeff_chi [Fintype ι] [DecidableEq ι] (S T : Finset ι) :
    fourierCoeff (chi ℝ S) T = if S = T then 1 else 0 :=
  expect_chi_mul_chi S T

/-- Fourier coefficients of a signed parity character. -/
theorem fourierCoeff_signVal_parityOn [Fintype ι] [DecidableEq ι] (S U : Finset ι) :
    fourierCoeff (fun x ↦ signVal (parityOn S x)) U = if U = S then 1 else 0 := by
  have h : (fun x ↦ signVal (parityOn S x)) = chi ℝ S :=
    funext fun x ↦ (chi_eq_signVal_parityOn S x).symm
  rw [h, fourierCoeff_chi]
  exact if_congr eq_comm rfl rfl

/-- Relabelling coordinates relabels Fourier coefficients. -/
theorem fourierCoeff_comp_arrowCongr [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (g : (κ → Bool) → ℝ) (S : Finset ι) :
    fourierCoeff (fun y : ι → Bool ↦ g fun j ↦ y (e.symm j)) S =
      fourierCoeff g (S.map e.toEmbedding) := by
  refine Fintype.expect_equiv (e.arrowCongr (Equiv.refl Bool)) _ _ fun x ↦
    congrArg (_ * ·) ?_
  simp [chi]

/-- The empty Fourier coefficient is the uniform expectation. -/
@[simp] theorem fourierCoeff_empty [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) :
    fourierCoeff f ∅ = 𝔼 x, f x := by
  simp [fourierCoeff]

/-- Every Fourier coefficient is bounded by the `L¹` expectation `𝔼 |f|`. -/
theorem abs_fourierCoeff_le_expect_abs [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ)
    (S : Finset ι) :
    |fourierCoeff f S| ≤ 𝔼 x, |f x| :=
  (abs_expect_le _ _).trans_eq (by simp only [abs_mul, abs_chi, mul_one])

/-- **Walsh–Fourier inversion**: every real function equals its Fourier expansion. -/
theorem sum_fourierCoeff_mul_chi [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    ∑ S, fourierCoeff f S * chi ℝ S x = f x := by
  simp only [fourierCoeff_eq_sum, div_mul_eq_mul_div, sum_mul, ← sum_div]
  rw [sum_comm]
  simp only [mul_assoc, ← mul_sum, sum_chi_mul_chi, mul_ite, mul_zero, sum_ite_eq', mem_univ,
    ite_true]
  field_simp

/-- **Plancherel's identity**: `𝔼 x, f x * g x = ∑ S, f̂(S) * ĝ(S)`. -/
theorem expect_mul_eq_sum_fourierCoeff_mul [Fintype ι] [DecidableEq ι] (f g : (ι → Bool) → ℝ) :
    𝔼 x, f x * g x = ∑ S, fourierCoeff f S * fourierCoeff g S := by
  have h (x : ι → Bool) : f x * g x = ∑ S, fourierCoeff g S * (f x * chi ℝ S x) := by
    conv_lhs => rw [← sum_fourierCoeff_mul_chi g x]
    rw [mul_sum]
    exact sum_congr rfl fun S _ ↦ mul_left_comm _ _ _
  simp only [h]
  rw [expect_sum_comm]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [← mul_expect, mul_comm]
  rfl

/-- **Parseval's identity**: `𝔼 x, f x ^ 2 = ∑ S, f̂(S) ^ 2`. -/
theorem expect_sq_eq_sum_fourierCoeff_sq [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) :
    𝔼 x, f x ^ 2 = ∑ S, fourierCoeff f S ^ 2 := by
  simpa only [sq] using expect_mul_eq_sum_fourierCoeff_mul f f

/-- Every Boolean function read as signs has spectral norm at least `1`. -/
theorem one_le_sum_abs_fourierCoeff_signVal [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool) :
    1 ≤ ∑ S, |fourierCoeff (fun x ↦ signVal (f x)) S| := by
  have hparseval : ∑ S, fourierCoeff (fun x ↦ signVal (f x)) S ^ 2 = 1 := by
    rw [← expect_sq_eq_sum_fourierCoeff_sq]
    simp only [sq, signVal_mul_self]
    exact expect_const univ_nonempty 1
  rw [← hparseval]
  refine sum_le_sum fun S _ ↦ ?_
  rw [← sq_abs, sq]
  have hle : |fourierCoeff (fun x ↦ signVal (f x)) S| ≤ 1 :=
    (abs_fourierCoeff_le_expect_abs _ S).trans_eq (by simp [expect_const univ_nonempty])
  exact mul_le_of_le_one_left (abs_nonneg _) hle

/-- On a nonempty set `S`, the `0`/`1`-valued Fourier coefficient is `-1/2` times the `±1`-valued
Fourier coefficient. -/
theorem fourierCoeff_bitVal_of_nonempty [Fintype ι] [DecidableEq ι] (F : (ι → Bool) → Bool)
    {S : Finset ι} (hS : S.Nonempty) :
    fourierCoeff (fun x ↦ bitVal ℝ (F x)) S = -fourierCoeff (fun x ↦ signVal (F x)) S / 2 := by
  have h : (fun x ↦ bitVal ℝ (F x)) = fun x ↦ (1 / 2 : ℝ) - 1 / 2 * signVal (F x) := by
    funext x; rw [signVal_eq_one_sub_two_mul_bitVal]; ring
  rw [h, fourierCoeff_sub (fun _ ↦ (1 / 2 : ℝ)) fun x ↦ 1 / 2 * signVal (F x),
    fourierCoeff_const, fourierCoeff_const_mul]
  simp only [hS.ne_empty, ↓reduceIte]
  ring

/-- **Uncertainty principle** on the Boolean cube: any nonzero real function satisfies
`1 ≤ dens {x | f x ≠ 0} * #{S | f̂(S) ≠ 0}`. -/
theorem one_le_dens_mul_card_fourierCoeff_ne_zero [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} (hf : f ≠ 0) :
    1 ≤ (dens {x | f x ≠ 0} : ℝ) * #{S : Finset ι | fourierCoeff f S ≠ 0} := by
  set G := ({x | f x ≠ 0} : Finset (ι → Bool))
  set F := ({S | fourierCoeff f S ≠ 0} : Finset (Finset ι))
  obtain ⟨x₀, -, hx₀⟩ := univ.exists_max_image (fun x ↦ |f x|) univ_nonempty
  set M := |f x₀|
  have hM : 0 < M := by
    obtain ⟨y, hy⟩ := Function.ne_iff.1 hf
    exact (abs_pos.2 hy).trans_le (hx₀ y (mem_univ y))
  have hcoeff (S : Finset ι) : |fourierCoeff f S| ≤ dens G * M := by
    calc |fourierCoeff f S| ≤ 𝔼 x, |f x| := abs_fourierCoeff_le_expect_abs f S
      _ = (∑ x ∈ G, |f x|) / Fintype.card (ι → Bool) := by
          rw [Fintype.expect_eq_sum_div_card, sum_filter_of_ne fun x _ h ↦ abs_ne_zero.1 h]
      _ ≤ (∑ _x ∈ G, M) / Fintype.card (ι → Bool) := by
          gcongr with x
          exact hx₀ x (mem_univ x)
      _ = dens G * M := by rw [sum_const, nsmul_eq_mul, nnratCast_dens, div_mul_eq_mul_div]
  have hinv : 1 * M ≤ (dens G * #F) * M := by
    calc 1 * M = |∑ S ∈ F, fourierCoeff f S * chi ℝ S x₀| := by
          rw [one_mul, sum_filter_of_ne fun S _ h ↦ left_ne_zero_of_mul h,
            sum_fourierCoeff_mul_chi]
      _ ≤ ∑ S ∈ F, |fourierCoeff f S| := abs_sum_mul_chi_le F _ x₀
      _ ≤ ∑ _S ∈ F, dens G * M := sum_le_sum fun S _ ↦ hcoeff S
      _ = (dens G * #F) * M := by rw [sum_const, nsmul_eq_mul]; ring
  exact le_of_mul_le_mul_right hinv hM

private theorem expect_prod_bool_pi [Fintype ι] [DecidableEq ι] (g : ι → Bool → ℝ) :
    (𝔼 x : ι → Bool, ∏ i, g i (x i)) = ∏ i, 𝔼 b : Bool, g i b := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow,
    Nat.cast_ofNat]
  have hprod : (∏ i : ι, 𝔼 b : Bool, g i b) =
      (∏ i : ι, ∑ b : Bool, g i b) / (2 : ℝ) ^ Fintype.card ι := by
    simp only [Fintype.expect_eq_sum_div_card, Fintype.card_bool, Nat.cast_ofNat,
      prod_div_distrib, prod_const, card_univ]
  rw [hprod, Fintype.prod_sum]

/-- All Fourier coefficients of the sign of the `n`-pair inner product have magnitude `2⁻ⁿ`. -/
theorem abs_fourierCoeff_signVal_dotProduct_fstBits_sndBits {n : ℕ} (S : Finset (Fin (n + n))) :
    |fourierCoeff (fun z : BitString (n + n) ↦ signVal (fstBits z ⬝ᵥ sndBits z)) S| =
      1 / (2 : ℝ) ^ n := by
  let a : BitString n := fun i ↦ decide (Fin.castAdd n i ∈ S)
  let b : BitString n := fun i ↦ decide (Fin.natAdd n i ∈ S)
  have hchi (x y : BitString n) :
      chi ℝ S (Fin.append x y) = signVal (a ⬝ᵥ x) * signVal (b ⬝ᵥ y) := by
    have hdot : (fun j : Fin (n + n) ↦ decide (j ∈ S)) ⬝ᵥ Fin.append x y =
        parityOn S (Fin.append x y) := by
      rw [parityOn_eq_sum, dotProduct]
      have hterm (j : Fin (n + n)) : decide (j ∈ S) * Fin.append x y j =
          if j ∈ S then Fin.append x y j else 0 := by
        by_cases hj : j ∈ S <;> simp [hj, Bool.mul_eq_and, Bool.zero_eq_false]
      simp_rw [hterm, sum_ite_mem, univ_inter]
    rw [chi_eq_signVal_parityOn, ← hdot, dotProduct, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Bool.add_eq_xor, signVal_xor, dotProduct, a, b]
  have hfc : fourierCoeff (fun z : BitString (n + n) ↦ signVal (fstBits z ⬝ᵥ sndBits z)) S =
      signVal (a ⬝ᵥ b) / (2 : ℝ) ^ n := by
    rw [fourierCoeff]
    have happ : (𝔼 z : BitString (n + n), signVal (fstBits z ⬝ᵥ sndBits z) * chi ℝ S z) =
        𝔼 x : BitString n, 𝔼 y : BitString n,
          signVal (x ⬝ᵥ y) * (signVal (a ⬝ᵥ x) * signVal (b ⬝ᵥ y)) := by
      have hsum : (∑ z : BitString (n + n), signVal (fstBits z ⬝ᵥ sndBits z) * chi ℝ S z) =
          ∑ x : BitString n, ∑ y : BitString n,
            signVal (x ⬝ᵥ y) * (signVal (a ⬝ᵥ x) * signVal (b ⬝ᵥ y)) := by
        rw [← Fintype.sum_prod_type (f := fun p : BitString n × BitString n ↦
          signVal (p.1 ⬝ᵥ p.2) * (signVal (a ⬝ᵥ p.1) * signVal (b ⬝ᵥ p.2)))]
        exact (Fintype.sum_equiv (Fin.appendEquiv n n) _ _ fun p ↦ by
          change _ = signVal (fstBits (Fin.append p.1 p.2) ⬝ᵥ sndBits (Fin.append p.1 p.2)) *
            chi ℝ S (Fin.append p.1 p.2)
          rw [fstBits_append, sndBits_append, hchi]).symm
      rw [Fintype.expect_eq_sum_div_card, hsum]
      simp only [Fintype.expect_eq_sum_div_card, sum_div, div_div, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [happ]
    have hinner (x : BitString n) :
        (𝔼 y : BitString n, signVal (x ⬝ᵥ y) * (signVal (a ⬝ᵥ x) * signVal (b ⬝ᵥ y))) =
          ∏ i : Fin n, 𝔼 v : Bool,
            signVal (x i * v) * (signVal (a i * x i) * signVal (b i * v)) := by
      rw [← expect_prod_bool_pi]
      refine Finset.expect_congr rfl fun y _ ↦ ?_
      simp only [dotProduct, signVal_sum, ← prod_mul_distrib]
    simp_rw [hinner]
    rw [expect_prod_bool_pi (fun i u ↦
      𝔼 v : Bool, signVal (u * v) * (signVal (a i * u) * signVal (b i * v)))]
    have hcoord (i : Fin n) :
        (𝔼 u : Bool, 𝔼 v : Bool,
          signVal (u * v) * (signVal (a i * u) * signVal (b i * v))) =
          signVal (a i * b i) / 2 := by
      simp only [expect_eq_sum_div_card, card_univ, Fintype.sum_bool, Fintype.card_bool,
        Nat.cast_ofNat]
      cases a i <;> cases b i <;> norm_num [Bool.mul_eq_and]
    simp only [hcoord, prod_div_distrib, prod_const, card_univ, Fintype.card_fin, dotProduct,
      signVal_sum]
  rw [hfc, abs_div, abs_signVal, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]

/-! ### Multilinear monomials, low-degree spaces, and algebraic total degree -/

/-- The multilinear monomial of a set `S` of coordinates, read in a commutative ring `R`. -/
@[expose]
def monomial (R : Type*) [CommRing R] (S : Finset ι) (x : ι → Bool) : R :=
  ∏ i ∈ S, bitVal R (x i)

/-- The `R`-submodule of functions `(ι → Bool) → R` of multilinear degree at most `D`. -/
@[expose]
def lowDegree (R : Type*) [CommRing R] (ι : Type*) (D : ℕ) : Submodule R ((ι → Bool) → R) :=
  Submodule.span R (monomial R '' {S | #S ≤ D})

/-- Evaluation of a multilinear monomial: `1` when all bits in `S` are `true`, `0` otherwise. -/
theorem monomial_apply {R : Type*} [CommRing R] (S : Finset ι) (x : ι → Bool) :
    monomial R S x = if ∀ i ∈ S, x i = true then 1 else 0 := by
  unfold monomial bitVal
  rw [prod_boole]

/-- The product of two monomials is the monomial of their union. -/
theorem monomial_mul {R : Type*} [CommRing R] [DecidableEq ι] (S T : Finset ι) :
    monomial R S * monomial R T = monomial R (S ∪ T) := by
  funext x
  simp only [Pi.mul_apply, monomial_apply, mem_union, or_imp, forall_and]
  split_ifs <;> simp_all

/-- The empty monomial is the constant function `1`. -/
@[simp] theorem monomial_empty {R : Type*} [CommRing R] : monomial R (∅ : Finset ι) = 1 :=
  funext fun _ ↦ by simp [monomial]

/-- The singleton monomial `{i}` is the coordinate function `x ↦ bitVal R (x i)`. -/
theorem monomial_singleton {R : Type*} [CommRing R] (i : ι) :
    monomial R {i} = fun x ↦ bitVal R (x i) :=
  funext fun _ ↦ by simp [monomial]

/-- Every monomial of at most `D` coordinates lies in `lowDegree R ι D`. -/
theorem monomial_mem_lowDegree {R : Type*} [CommRing R] {S : Finset ι} {D : ℕ} (hS : #S ≤ D) :
    monomial R S ∈ lowDegree R ι D :=
  Submodule.subset_span ⟨S, hS, rfl⟩

/-- Monotonicity of `lowDegree R ι D` in the degree bound `D`. -/
theorem lowDegree_mono {R : Type*} [CommRing R] {D E : ℕ} (hDE : D ≤ E) :
    lowDegree R ι D ≤ lowDegree R ι E :=
  Submodule.span_mono (Set.image_mono fun _ hS ↦ le_trans hS hDE)

/-- The constant function `1` lies in `lowDegree R ι D`. -/
theorem one_mem_lowDegree {R : Type*} [CommRing R] (D : ℕ) :
    (1 : (ι → Bool) → R) ∈ lowDegree R ι D :=
  monomial_empty (R := R) (ι := ι) ▸ monomial_mem_lowDegree (Nat.zero_le D)

/-- Every coordinate bit `x ↦ bitVal R (x i)` lies in `lowDegree R ι 1`. -/
theorem bitVal_mem_lowDegree {R : Type*} [CommRing R] (i : ι) :
    (fun x : ι → Bool ↦ bitVal R (x i)) ∈ lowDegree R ι 1 :=
  monomial_singleton (R := R) i ▸ monomial_mem_lowDegree (by simp)

/-- Degrees add under multiplication. -/
theorem mul_mem_lowDegree {R : Type*} [CommRing R] {a b : ℕ} {f g : (ι → Bool) → R}
    (hf : f ∈ lowDegree R ι a) (hg : g ∈ lowDegree R ι b) : f * g ∈ lowDegree R ι (a + b) := by
  classical
  have hle : lowDegree R ι a * lowDegree R ι b ≤ lowDegree R ι (a + b) := by
    rw [lowDegree, lowDegree, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨S, hS, rfl⟩, _, ⟨T, hT, rfl⟩, rfl⟩
    change monomial R S * monomial R T ∈ lowDegree R ι (a + b)
    rw [monomial_mul]
    exact monomial_mem_lowDegree ((card_union_le S T).trans (Nat.add_le_add hS hT))
  exact hle (Submodule.mul_mem_mul hf hg)

/-- A finite product of functions of degree at most `a` has degree at most `#s * a`. -/
theorem prod_mem_lowDegree {R : Type*} [CommRing R] {α : Type*} (s : Finset α) {a : ℕ}
    {f : α → (ι → Bool) → R} (hf : ∀ i ∈ s, f i ∈ lowDegree R ι a) :
    ∏ i ∈ s, f i ∈ lowDegree R ι (#s * a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_lowDegree (R := R) (ι := ι) 0
  | insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm]
    exact mul_mem_lowDegree (hf i (mem_insert_self i s))
      (ih fun j hj ↦ hf j (mem_insert_of_mem hj))

/-- A finite sum of functions of degree at most `a` has degree at most `a`. -/
theorem sum_mem_lowDegree {R : Type*} [CommRing R] {α : Type*} (s : Finset α) {a : ℕ}
    {f : α → (ι → Bool) → R} (hf : ∀ i ∈ s, f i ∈ lowDegree R ι a) :
    ∑ i ∈ s, f i ∈ lowDegree R ι a :=
  Submodule.sum_mem _ hf

/-- Every function on a finite Boolean cube has degree at most the number of coordinates. -/
theorem mem_lowDegree_self {R : Type*} [CommRing R] [Fintype ι] (f : (ι → Bool) → R) :
    f ∈ lowDegree R ι (Fintype.card ι) := by
  classical
  have hδ (a : ι → Bool) : (fun x : ι → Bool ↦ ∏ i, if a i then bitVal R (x i)
      else 1 - bitVal R (x i)) ∈ lowDegree R ι (Fintype.card ι) := by
    simpa [card_univ, Finset.prod_fn] using prod_mem_lowDegree (R := R) (ι := ι) (a := 1) univ
      (f := fun i x ↦ if a i then bitVal R (x i) else 1 - bitVal R (x i)) fun i _ ↦ by
        split_ifs
        · exact bitVal_mem_lowDegree i
        · exact Submodule.sub_mem _ (one_mem_lowDegree 1) (bitVal_mem_lowDegree i)
  have hf : f = ∑ a, f a • fun x : ι → Bool ↦ ∏ i, if a i then bitVal R (x i)
      else 1 - bitVal R (x i) := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single x]
    · rw [Finset.prod_eq_one fun i _ ↦ by cases x i <;> simp [bitVal], mul_one]
    · intro a _ hax
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hax
      rw [Finset.prod_eq_zero (mem_univ i)
        (by cases ha : a i <;> cases hx : x i <;> simp_all [bitVal]), mul_zero]
    · simp
  rw [hf]
  exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (hδ a)

/-- The algebraic total degree of a function `f : (ι → Bool) → R` on the Boolean cube. -/
@[expose]
noncomputable def totalDegree {R : Type*} [CommRing R] (f : (ι → Bool) → R) : ℕ :=
  sInf {D | f ∈ lowDegree R ι D}

/-- Membership in `lowDegree R ι D` bounds `totalDegree f` above by `D`. -/
theorem totalDegree_le_of_mem_lowDegree {R : Type*} [CommRing R] {f : (ι → Bool) → R} {D : ℕ}
    (h : f ∈ lowDegree R ι D) : totalDegree f ≤ D :=
  Nat.sInf_le h

/-- Over finitely many coordinates, `f` lies in `lowDegree R ι (totalDegree f)`. -/
theorem mem_lowDegree_totalDegree {R : Type*} [CommRing R] [Finite ι] (f : (ι → Bool) → R) :
    f ∈ lowDegree R ι (totalDegree f) :=
  have := Fintype.ofFinite ι
  Nat.sInf_mem (s := {D | f ∈ lowDegree R ι D}) ⟨_, mem_lowDegree_self f⟩

/-- Over finitely many coordinates, `totalDegree f ≤ D` iff `f ∈ lowDegree R ι D`. -/
theorem totalDegree_le_iff_mem_lowDegree {R : Type*} [CommRing R] [Finite ι]
    {f : (ι → Bool) → R} {D : ℕ} : totalDegree f ≤ D ↔ f ∈ lowDegree R ι D :=
  ⟨fun h ↦ lowDegree_mono h (mem_lowDegree_totalDegree f), totalDegree_le_of_mem_lowDegree⟩

/-! ### Parity-vector spaces and `𝔽₂`-linear transformations -/

/-- Every element of `ZMod 2` is either `0` or `1`. -/
theorem ZMod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Characteristic vector in `ι → ZMod 2` of a character index `S : Finset ι`. -/
@[expose]
def parityVec [DecidableEq ι] (S : Finset ι) : ι → ZMod 2 :=
  fun i ↦ if i ∈ S then 1 else 0

/-- The empty character has zero parity vector. -/
@[simp]
theorem parityVec_empty [DecidableEq ι] : parityVec (∅ : Finset ι) = 0 := by
  ext i
  simp [parityVec]

/-- Coordinate evaluation of `parityVec S`. -/
theorem parityVec_apply [DecidableEq ι] (S : Finset ι) (i : ι) :
    parityVec S i = if i ∈ S then 1 else 0 :=
  rfl

/-- Coordinate evaluation of `parityVec S` at a member of `S`. -/
theorem parityVec_of_mem [DecidableEq ι] {S : Finset ι} {i : ι} (hi : i ∈ S) :
    parityVec S i = 1 := by
  simp [parityVec, hi]

/-- Coordinate evaluation of `parityVec S` outside `S`. -/
theorem parityVec_of_notMem [DecidableEq ι] {S : Finset ι} {i : ι} (hi : i ∉ S) :
    parityVec S i = 0 := by
  simp [parityVec, hi]

/-- The singleton `{i}` maps to the standard basis vector `Pi.single i 1`. -/
theorem parityVec_singleton [DecidableEq ι] (i : ι) :
    parityVec ({i} : Finset ι) = Pi.single i 1 := by
  ext j
  simp [parityVec, Pi.single_apply, eq_comm]

/-- Standard-basis expansion of any vector `v : ι → ZMod 2` in singleton parities. -/
theorem sum_smul_parityVec_singleton [Fintype ι] [DecidableEq ι] (v : ι → ZMod 2) :
    ∑ i : ι, v i • parityVec ({i} : Finset ι) = v := by
  ext j; simp [parityVec]

/-- Mapping a character index along an injective embedding decomposes into singletons. -/
theorem parityVec_map [DecidableEq ι] (f : κ ↪ ι) (V : Finset κ) :
    parityVec (V.map f) = ∑ a ∈ V, parityVec ({f a} : Finset ι) := by
  classical
  ext i
  simp only [parityVec, Finset.sum_apply, mem_map, mem_singleton]
  by_cases hex : ∃ a ∈ V, f a = i
  · obtain ⟨a, ha, rfl⟩ := hex
    rw [ite_eq_left ⟨a, ha, rfl⟩]
    symm
    refine (sum_eq_single a (fun a' _ hne ↦ ite_eq_right fun h ↦ hne (f.injective h.symm))
      (fun hn ↦ (hn ha).elim)).trans (ite_eq_left rfl)
  · rw [ite_eq_right hex]
    exact (sum_eq_zero fun a ha ↦ ite_eq_right fun h ↦ hex ⟨a, ha, h.symm⟩).symm

/-- Symmetric difference of finite sets maps to addition in `ι → ZMod 2`. -/
@[simp]
theorem parityVec_symmDiff [DecidableEq ι] (S T : Finset ι) :
    parityVec (symmDiff S T) = parityVec S + parityVec T := by
  ext i
  simp only [parityVec, mem_symmDiff, Pi.add_apply]
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T
  · simp only [hS, hT, not_true_eq_false, and_false, or_self, ↓reduceIte]; decide
  · simp [hS, hT]
  · simp [hS, hT]
  · simp [hS, hT]

/-- Injective identification of `Finset ι` inside `ι → ZMod 2`. -/
theorem parityVec_injective [DecidableEq ι] : Function.Injective (parityVec (ι := ι)) := by
  intro S T h
  ext i
  have hi := congr_fun h i
  simp only [parityVec] at hi
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp_all

/-- Equivalence between character indices `Finset ι` and vectors in `ι → ZMod 2`. -/
@[expose]
def parityVecEquiv [Fintype ι] [DecidableEq ι] : Finset ι ≃ (ι → ZMod 2) where
  toFun := parityVec
  invFun v := {i : ι | v i ≠ 0}
  left_inv S := by
    ext i
    simp [parityVec]
  right_inv v := by
    ext i
    simp only [parityVec, mem_filter, mem_univ, true_and]
    rcases ZMod2_eq_zero_or_one (v i) with h0 | h1
    · simp [h0]
    · simp [h1]

/-- Forward action of `parityVecEquiv` is `parityVec`. -/
@[simp]
theorem parityVecEquiv_apply [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    parityVecEquiv S = parityVec S := by
  rfl

/-- Inverse action of `parityVecEquiv` is the support filter `{i | v i ≠ 0}`. -/
@[simp]
theorem parityVecEquiv_symm_apply [Fintype ι] [DecidableEq ι] (v : ι → ZMod 2) :
    parityVecEquiv.symm v = {i : ι | v i ≠ 0} := by
  ext i
  simp [parityVecEquiv]

/-- `parityVec S = 0` iff `S = ∅`. -/
@[simp]
theorem parityVec_eq_zero_iff [DecidableEq ι] {S : Finset ι} :
    parityVec S = 0 ↔ S = ∅ := by
  rw [← parityVec_empty]
  exact parityVec_injective.eq_iff

/-- The zero vector corresponds to the empty set under `parityVecEquiv.symm`. -/
@[simp]
theorem parityVecEquiv_symm_zero [Fintype ι] [DecidableEq ι] :
    (parityVecEquiv (ι := ι)).symm 0 = ∅ := by
  apply parityVecEquiv.injective
  simp

/-- Addition in `ι → ZMod 2` corresponds to symmetric difference under `parityVecEquiv.symm`. -/
@[simp]
theorem parityVecEquiv_symm_add [Fintype ι] [DecidableEq ι] (u v : ι → ZMod 2) :
    parityVecEquiv.symm (u + v) = symmDiff (parityVecEquiv.symm u) (parityVecEquiv.symm v) := by
  apply parityVecEquiv.injective
  rw [Equiv.apply_symm_apply, parityVecEquiv_apply, parityVec_symmDiff, ← parityVecEquiv_apply,
    ← parityVecEquiv_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Convert a Boolean bit to `ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
@[expose]
def boolToZModVal (b : Bool) : ZMod 2 :=
  if b then 1 else 0

/-- Convert a `ZMod 2` scalar to `Bool` (`0 ↦ false`, `1 ↦ true`). -/
@[expose]
def zmodToBoolVal (a : ZMod 2) : Bool :=
  a != 0

/-- `false` maps to `0 : ZMod 2`. -/
@[simp]
theorem boolToZModVal_false : boolToZModVal false = 0 := by rfl

/-- `true` maps to `1 : ZMod 2`. -/
@[simp]
theorem boolToZModVal_true : boolToZModVal true = 1 := by rfl

/-- `0 : ZMod 2` maps to `false`. -/
@[simp]
theorem zmodToBoolVal_zero : zmodToBoolVal 0 = false := by rfl

/-- `1 : ZMod 2` maps to `true`. -/
@[simp]
theorem zmodToBoolVal_one : zmodToBoolVal 1 = true := by rfl

/-- `zmodToBoolVal` is a left inverse to `boolToZModVal`. -/
@[simp]
theorem zmodToBoolVal_boolToZModVal (b : Bool) : zmodToBoolVal (boolToZModVal b) = b := by
  cases b <;> rfl

/-- `boolToZModVal` is a left inverse to `zmodToBoolVal`. -/
@[simp]
theorem boolToZModVal_zmodToBoolVal (a : ZMod 2) : boolToZModVal (zmodToBoolVal a) = a := by
  rcases ZMod2_eq_zero_or_one a with rfl | rfl <;> rfl

/-- Boolean `xor` maps to addition in `ZMod 2`. -/
@[simp]
theorem boolToZModVal_xor (a b : Bool) :
    boolToZModVal (a ^^ b) = boolToZModVal a + boolToZModVal b := by
  cases a <;> cases b <;> decide

/-- Addition in `ZMod 2` maps to Boolean `xor`. -/
@[simp]
theorem zmodToBoolVal_add (a b : ZMod 2) :
    zmodToBoolVal (a + b) = (zmodToBoolVal a ^^ zmodToBoolVal b) := by
  rcases ZMod2_eq_zero_or_one a with rfl | rfl <;>
    rcases ZMod2_eq_zero_or_one b with rfl | rfl <;> decide

/-- `boolToZModVal` agrees with `bitVal (ZMod 2)`. -/
theorem boolToZModVal_eq_bitVal (b : Bool) : boolToZModVal b = bitVal (ZMod 2) b := by
  cases b <;> simp [bitVal]

/-- Coordinatewise equivalence between Boolean strings `ι → Bool` and `ι → ZMod 2`. -/
@[expose]
def bitStringZModEquiv : (ι → Bool) ≃ (ι → ZMod 2) where
  toFun x i := boolToZModVal (x i)
  invFun v i := zmodToBoolVal (v i)
  left_inv x := by ext i; simp
  right_inv v := by ext i; simp

/-- Coordinate evaluation of `bitStringZModEquiv`. -/
@[simp]
theorem bitStringZModEquiv_apply (x : ι → Bool) (i : ι) :
    bitStringZModEquiv x i = boolToZModVal (x i) := by
  rfl

/-- Coordinate evaluation of `bitStringZModEquiv.symm`. -/
@[simp]
theorem bitStringZModEquiv_symm_apply (v : ι → ZMod 2) (i : ι) :
    bitStringZModEquiv.symm v i = zmodToBoolVal (v i) := by
  rfl

/-- `parityOn S x` maps under `boolToZModVal` to the `𝔽₂` sum `∑ i ∈ S, xᵢ`. -/
theorem boolToZModVal_parityOn (S : Finset ι) (x : ι → Bool) :
    boolToZModVal (parityOn S x) = ∑ i ∈ S, boolToZModVal (x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [parityOn_insert ha, boolToZModVal_xor, ih, sum_insert ha]

/-- `parityOn S x` equals the `𝔽₂` inner product `⟨parityVec S, x⟩`. -/
theorem boolToZModVal_parityOn_eq_dot [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (x : ι → Bool) :
    boolToZModVal (parityOn S x) = ∑ i : ι, parityVec S i * bitStringZModEquiv x i := by
  rw [boolToZModVal_parityOn]
  simp [parityVec]

/-- Action of an `𝔽₂`-linear map `A : (κ → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2)` on Boolean strings. -/
@[expose]
def applyF2Linear (A : (κ → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2)) (y : κ → Bool) : ι → Bool :=
  bitStringZModEquiv.symm (A (bitStringZModEquiv y))

/-- Coordinate evaluation of `applyF2Linear`. -/
theorem applyF2Linear_apply (A : (κ → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2)) (y : κ → Bool) (i : ι) :
    applyF2Linear A y i = zmodToBoolVal (A (bitStringZModEquiv y) i) := by
  rfl

/-- Composition law for `applyF2Linear`. -/
theorem applyF2Linear_comp {μ : Type*}
    (A : (κ → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2))
    (B : (μ → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) (z : μ → Bool) :
    applyF2Linear A (applyF2Linear B z) = applyF2Linear (A.comp B) z := by
  simp [applyF2Linear]

/-- Identity law for `applyF2Linear`. -/
@[simp]
theorem applyF2Linear_id (x : ι → Bool) :
    applyF2Linear (LinearMap.id : (ι → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2)) x = x := by
  simp [applyF2Linear]

/-- Dual (transpose) `𝔽₂`-linear map `(ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)` with respect to the
standard coordinate dot product. -/
@[expose]
def transposeF2Linear [Fintype ι] [DecidableEq κ]
    (A : (κ → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2)) :
    (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2) where
  toFun w j := ∑ i : ι, w i * A (Pi.single j 1) i
  map_add' w₁ w₂ := by
    ext j
    simp only [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' c w := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, mul_sum]

/-- Coordinate evaluation of `transposeF2Linear`. -/
theorem transposeF2Linear_apply [Fintype ι] [DecidableEq κ]
    (A : (κ → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2)) (w : ι → ZMod 2) (j : κ) :
    transposeF2Linear A w j = ∑ i : ι, w i * A (Pi.single j 1) i := by
  rfl

/-- Dual action of an `𝔽₂`-linear map on character indices, satisfying
`χ_S(applyF2Linear A y) = χ_{dualParitySet A S}(y)`. -/
@[expose]
def dualParitySet [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : (κ → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2)) (S : Finset ι) : Finset κ :=
  parityVecEquiv.symm (transposeF2Linear A (parityVec S))

/-- The dual of the empty character is empty. -/
@[simp]
theorem dualParitySet_empty [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : (κ → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2)) :
    dualParitySet A ∅ = ∅ := by
  simp [dualParitySet]

/-- Parity vector of `dualParitySet A S` equals `transposeF2Linear A (parityVec S)`. -/
@[simp]
theorem parityVec_dualParitySet [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : (κ → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2)) (S : Finset ι) :
    parityVec (dualParitySet A S) = transposeF2Linear A (parityVec S) :=
  parityVecEquiv.apply_symm_apply _

/-- Dot-product adjointness for `transposeF2Linear`. -/
theorem dot_applyF2Linear [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : (κ → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2)) (w : ι → ZMod 2) (v : κ → ZMod 2) :
    ∑ i : ι, w i * A v i = ∑ j : κ, transposeF2Linear A w j * v j := by
  have hv : v = ∑ j : κ, v j • Pi.single j (1 : ZMod 2) := by
    ext j'
    simp [Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  simp only [transposeF2Linear, LinearMap.coe_mk, AddHom.coe_mk, map_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_
  ring

/-- Double transpose is the identity. -/
@[simp]
theorem transposeF2Linear_transposeF2Linear [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (A : (κ → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2)) :
    transposeF2Linear (transposeF2Linear A) = A := by
  apply LinearMap.ext
  intro v
  have hv : v = ∑ j : κ, v j • Pi.single j (1 : ZMod 2) := by
    ext j'; simp [Pi.single_apply]
  rw [hv, map_sum, map_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_smul]
  congr 1
  ext i
  simp only [transposeF2Linear, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sum_eq_single j (fun j' _ hne ↦ by simp [Pi.single_apply, hne]) (by simp)]
  simp only [Pi.single_eq_same, one_mul]
  rw [sum_eq_single i (fun i' _ hne ↦ by simp [hne]) (by simp)]
  simp

/-- Contravariance of `transposeF2Linear` under composition. -/
theorem transposeF2Linear_comp [Fintype ι] [Fintype κ] [DecidableEq κ]
    {μ : Type*} [DecidableEq μ]
    (A : (κ → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2))
    (B : (μ → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) :
    transposeF2Linear (A.comp B) = (transposeF2Linear B).comp (transposeF2Linear A) := by
  apply LinearMap.ext
  intro w
  ext m
  rw [LinearMap.comp_apply, transposeF2Linear_apply, LinearMap.comp_apply,
    dot_applyF2Linear A w (B (Pi.single m 1)), transposeF2Linear_apply]

/-- Transpose of an `𝔽₂`-linear equivalence `(κ → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2)`. -/
@[expose]
def transposeF2Equiv [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (B : (κ → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2)) :
    (ι → ZMod 2) ≃ₗ[ZMod 2] (κ → ZMod 2) :=
  LinearEquiv.ofLinearMap (transposeF2Linear B.toLinearMap) (transposeF2Linear B.symm.toLinearMap)
    (by
      rw [← transposeF2Linear_comp]
      apply LinearMap.ext; intro v; ext k
      simp [transposeF2Linear, Pi.single_apply])
    (by
      rw [← transposeF2Linear_comp]
      apply LinearMap.ext; intro w; ext i
      simp [transposeF2Linear, Pi.single_apply])

/-- Underlying linear map of `transposeF2Equiv B` is `transposeF2Linear B.toLinearMap`. -/
@[simp]
theorem transposeF2Equiv_toLinearMap [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (B : (κ → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2)) :
    (transposeF2Equiv B).toLinearMap = transposeF2Linear B.toLinearMap := by
  rfl

/-- Inverse of `transposeF2Equiv B` is `transposeF2Equiv B.symm`. -/
@[simp]
theorem transposeF2Equiv_symm [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (B : (κ → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2)) :
    (transposeF2Equiv B).symm = transposeF2Equiv B.symm := by
  ext w j
  rfl

/-- Parity commutes with `applyF2Linear` via `dualParitySet`. -/
theorem parityOn_applyF2Linear [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : (κ → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2)) (S : Finset ι) (y : κ → Bool) :
    parityOn S (applyF2Linear A y) = parityOn (dualParitySet A S) y := by
  have hinj : Function.Injective boolToZModVal := fun a b h ↦ by
    simpa using congr_arg zmodToBoolVal h
  apply hinj
  rw [boolToZModVal_parityOn_eq_dot, boolToZModVal_parityOn_eq_dot]
  have h1 : bitStringZModEquiv (applyF2Linear A y) = A (bitStringZModEquiv y) :=
    bitStringZModEquiv.apply_symm_apply _
  have h2 : parityVec (dualParitySet A S) = transposeF2Linear A (parityVec S) :=
    parityVecEquiv.apply_symm_apply _
  rw [h1, h2]
  exact dot_applyF2Linear A (parityVec S) (bitStringZModEquiv y)

/-- Walsh characters pull back along `applyF2Linear` via `dualParitySet`. -/
theorem chi_applyF2Linear [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : (κ → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2)) (S : Finset ι) (y : κ → Bool) :
    chi ℝ S (applyF2Linear A y) = chi ℝ (dualParitySet A S) y := by
  rw [chi_eq_signVal_parityOn, chi_eq_signVal_parityOn, parityOn_applyF2Linear]

/-- Fourier coefficients of a pullback `f ∘ applyF2Linear A` sum the fibers of
`dualParitySet A`. -/
theorem fourierCoeff_comp_applyF2Linear [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : (κ → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2)) (f : (ι → Bool) → ℝ) (U : Finset κ) :
    fourierCoeff (fun y ↦ f (applyF2Linear A y)) U =
      ∑ S : Finset ι with dualParitySet A S = U, fourierCoeff f S := by
  have hexp : (fun y : κ → Bool ↦ f (applyF2Linear A y)) =
      fun y ↦ ∑ S : Finset ι, fourierCoeff f S * chi ℝ (dualParitySet A S) y := by
    ext y
    rw [← sum_fourierCoeff_mul_chi f (applyF2Linear A y)]
    simp_rw [chi_applyF2Linear]
  rw [hexp, fourierCoeff_sum_mul]
  simp_rw [fourierCoeff_chi, mul_ite, mul_one, mul_zero, sum_filter]

/-- `applyF2Linear` gives an equivalence of Boolean cubes for every `𝔽₂`-linear equivalence. -/
@[expose]
def applyF2Equiv (e : (κ → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2)) : (κ → Bool) ≃ (ι → Bool) :=
  bitStringZModEquiv.trans (e.toEquiv.trans bitStringZModEquiv.symm)

/-- Forward action of `applyF2Equiv` agrees with `applyF2Linear`. -/
theorem applyF2Equiv_apply (e : (κ → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2)) (y : κ → Bool) :
    applyF2Equiv e y = applyF2Linear e.toLinearMap y := by
  rfl

/-- Pullback along any `𝔽₂`-linear map does not increase `𝔽₂`-degree. -/
theorem mem_lowDegree_comp_applyF2Linear [Finite κ]
    (A : (κ → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2)) {D : ℕ}
    {p : (ι → Bool) → ZMod 2} (hp : p ∈ lowDegree (ZMod 2) ι D) :
    (fun y ↦ p (applyF2Linear A y)) ∈ lowDegree (ZMod 2) κ D := by
  classical
  cases nonempty_fintype κ
  have hcoord : ∀ i : ι, (fun y : κ → Bool ↦ bitVal (ZMod 2) (applyF2Linear A y i)) ∈
      lowDegree (ZMod 2) κ 1 := by
    intro i
    have hfun : (fun y : κ → Bool ↦ bitVal (ZMod 2) (applyF2Linear A y i)) =
        ∑ j : κ, A (Pi.single j 1) i • (fun y : κ → Bool ↦ bitVal (ZMod 2) (y j)) := by
      ext y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← boolToZModVal_eq_bitVal,
        applyF2Linear, bitStringZModEquiv_symm_apply, boolToZModVal_zmodToBoolVal]
      have hy : bitStringZModEquiv y =
          ∑ j : κ, bitStringZModEquiv y j • Pi.single j (1 : ZMod 2) := by
        ext j'
        simp [Pi.single_apply]
      conv_lhs => rw [hy, map_sum]
      simp [map_smul, Finset.sum_apply, smul_eq_mul, mul_comm]
    rw [hfun]
    exact sum_mem_lowDegree univ fun j _ ↦
      Submodule.smul_mem (lowDegree (ZMod 2) κ 1) (A (Pi.single j 1) i)
        (bitVal_mem_lowDegree (R := ZMod 2) j)
  have hmono : ∀ S : Finset ι, #S ≤ D →
      (fun y : κ → Bool ↦ monomial (ZMod 2) S (applyF2Linear A y)) ∈ lowDegree (ZMod 2) κ D := by
    intro S hS
    have hprod : (fun y : κ → Bool ↦ monomial (ZMod 2) S (applyF2Linear A y)) =
        ∏ i ∈ S, fun y : κ → Bool ↦ bitVal (ZMod 2) (applyF2Linear A y i) := by
      ext y
      rw [Finset.prod_apply, monomial_apply]
      by_cases hall : ∀ i ∈ S, applyF2Linear A y i = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
        symm
        exact prod_eq_one fun i hi ↦ by rw [hall i hi]; rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hall)]
        push Not at hall
        obtain ⟨i, hi, hne⟩ := hall
        have hfalse : applyF2Linear A y i = false := Bool.eq_false_iff.2 hne
        symm
        exact prod_eq_zero hi (by rw [hfalse]; rfl)
    rw [hprod]
    have hmono' : lowDegree (ZMod 2) κ #S ≤ lowDegree (ZMod 2) κ D := lowDegree_mono hS
    apply hmono'
    have hpm := prod_mem_lowDegree S fun i _ ↦ hcoord i
    rwa [mul_one] at hpm
  refine Submodule.span_induction ?_ (Submodule.zero_mem _)
    (fun _ _ _ _ hf hg ↦ Submodule.add_mem _ hf hg)
    (fun c _ _ hf ↦ Submodule.smul_mem _ c hf) hp
  rintro _ ⟨S, hS, rfl⟩
  exact hmono S hS

/-- The `𝔽₂`-linear subspace of `ι → ZMod 2` spanned by a collection of character indices. -/
@[expose]
def paritySpan [DecidableEq ι] (𝒮 : Set (Finset ι)) : Submodule (ZMod 2) (ι → ZMod 2) :=
  Submodule.span (ZMod 2) (parityVec '' 𝒮)

/-- The `𝔽₂`-dimension of the span of a finite family of character indices. -/
@[expose]
noncomputable def parityDim [DecidableEq ι] (𝒮 : Finset (Finset ι)) : ℕ :=
  Module.finrank (ZMod 2) (paritySpan (𝒮 : Set (Finset ι)))

/-- The parity span of the empty family is trivial. -/
@[simp]
theorem paritySpan_empty [DecidableEq ι] : paritySpan (∅ : Set (Finset ι)) = ⊥ := by
  simp [paritySpan]

/-- The parity dimension of the empty family is `0`. -/
@[simp]
theorem parityDim_empty [DecidableEq ι] : parityDim (∅ : Finset (Finset ι)) = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [parityDim, coe_empty, paritySpan_empty, finrank_bot]

/-- The parity dimension of `{∅}` is `0`. -/
@[simp]
theorem parityDim_singleton_empty [DecidableEq ι] :
    parityDim ({∅} : Finset (Finset ι)) = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hbot : paritySpan (({∅} : Finset (Finset ι)) : Set (Finset ι)) = ⊥ := by
    rw [paritySpan, Submodule.span_eq_bot]
    rintro _ ⟨S, hS, rfl⟩
    rw [show S = ∅ by simpa using hS, parityVec_empty]
  rw [parityDim, hbot, finrank_bot]

/-- Monotonicity of `paritySpan`. -/
@[gcongr]
theorem paritySpan_mono [DecidableEq ι] {𝒮 𝒯 : Set (Finset ι)} (h : 𝒮 ⊆ 𝒯) :
    paritySpan 𝒮 ≤ paritySpan 𝒯 :=
  Submodule.span_mono (Set.image_mono h)

/-- Monotonicity of `parityDim`. -/
@[gcongr]
theorem parityDim_mono [Finite ι] [DecidableEq ι] {𝒮 𝒯 : Finset (Finset ι)} (h : 𝒮 ⊆ 𝒯) :
    parityDim 𝒮 ≤ parityDim 𝒯 := by
  cases nonempty_fintype ι
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Submodule.finrank_mono (paritySpan_mono h)

/-- Every member of `𝒮` has its parity vector in `paritySpan 𝒮`. -/
theorem mem_paritySpan_of_mem [DecidableEq ι] {𝒮 : Set (Finset ι)} {S : Finset ι} (hS : S ∈ 𝒮) :
    parityVec S ∈ paritySpan 𝒮 :=
  Submodule.subset_span ⟨S, hS, rfl⟩

/-- Inserting `∅` leaves `paritySpan` unchanged. -/
theorem paritySpan_insert_empty [DecidableEq ι] (𝒮 : Set (Finset ι)) :
    paritySpan (insert ∅ 𝒮) = paritySpan 𝒮 := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨S, rfl | hS, rfl⟩
    · simp
    · exact mem_paritySpan_of_mem hS
  · exact paritySpan_mono (Set.subset_insert _ _)

/-- Removing `∅` leaves `paritySpan` unchanged. -/
theorem paritySpan_diff_singleton_empty [DecidableEq ι] (𝒮 : Set (Finset ι)) :
    paritySpan (𝒮 \ {∅}) = paritySpan 𝒮 := by
  apply le_antisymm (paritySpan_mono Set.sdiff_subset)
  refine Submodule.span_le.2 ?_
  rintro _ ⟨S, hS, rfl⟩
  by_cases h0 : S = ∅
  · subst h0; simp
  · exact mem_paritySpan_of_mem ⟨hS, h0⟩

/-- `parityDim 𝒮 = 0` iff `𝒮 ⊆ {∅}`. -/
theorem parityDim_eq_zero_iff [Finite ι] [DecidableEq ι] {𝒮 : Finset (Finset ι)} :
    parityDim 𝒮 = 0 ↔ 𝒮 ⊆ {∅} := by
  cases nonempty_fintype ι
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [parityDim, Submodule.finrank_eq_zero, paritySpan, Submodule.span_eq_bot]
  constructor
  · intro h S hS
    rw [mem_singleton, ← parityVec_eq_zero_iff]
    exact h _ ⟨S, hS, rfl⟩
  · rintro h _ ⟨S, hS, rfl⟩
    rw [mem_singleton.1 (h hS), parityVec_empty]

/-- `parityDim 𝒮` never exceeds the ambient dimension `|ι|`. -/
theorem parityDim_le_card_type [Fintype ι] [DecidableEq ι] (𝒮 : Finset (Finset ι)) :
    parityDim 𝒮 ≤ Fintype.card ι := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (Submodule.finrank_le _).trans_eq (Module.finrank_pi (ZMod 2))

/-- The full family `univ : Finset (Finset ι)` has parity span `⊤`. -/
@[simp]
theorem paritySpan_univ [Finite ι] [DecidableEq ι] :
    paritySpan (Set.univ : Set (Finset ι)) = ⊤ := by
  cases nonempty_fintype ι
  rw [eq_top_iff]
  intro v _
  exact Submodule.subset_span ⟨parityVecEquiv.symm v, Set.mem_univ _,
    parityVecEquiv.apply_symm_apply v⟩

/-- The full family `univ : Finset (Finset ι)` has parity dimension `|ι|`. -/
@[simp]
theorem parityDim_univ [Fintype ι] [DecidableEq ι] :
    parityDim (univ : Finset (Finset ι)) = Fintype.card ι := by
  rw [parityDim, coe_univ, paritySpan_univ, finrank_top, Module.finrank_pi]

/-- Linear equivalence invariance of `parityDim` when `L` maps generators of `𝒮` onto `𝒯`. -/
theorem parityDim_congr_equiv [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) {𝒮 : Finset (Finset ι)} {𝒯 : Finset (Finset κ)}
    (h : ∀ S : Finset ι, S ∈ 𝒮 ↔ S.map e.toEmbedding ∈ 𝒯) :
    parityDim 𝒮 = parityDim 𝒯 := by
  let L : (ι → ZMod 2) ≃ₗ[ZMod 2] (κ → ZMod 2) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm
  have hL : ∀ S : Finset ι, L (parityVec S) = parityVec (S.map e.toEmbedding) := by
    intro S; ext j; simp [L, parityVec]
  have hmap : Submodule.map L.toLinearMap (paritySpan (𝒮 : Set (Finset ι))) =
      paritySpan (𝒯 : Set (Finset κ)) := by
    rw [paritySpan, paritySpan, Submodule.map_span]
    congr 1; ext w; constructor
    · rintro ⟨_, ⟨S, hS, rfl⟩, rfl⟩
      exact ⟨S.map e.toEmbedding, (h S).1 hS, (hL S).symm⟩
    · rintro ⟨T, hT, rfl⟩
      let S : Finset ι := T.map e.symm.toEmbedding
      have hST : S.map e.toEmbedding = T := by ext j; simp [S]
      exact ⟨parityVec S, ⟨S, (h S).2 (hST.symm ▸ hT), rfl⟩, (hL S).trans (congrArg parityVec hST)⟩
  rw [parityDim, parityDim, ← hmap]
  exact (LinearEquiv.finrank_map_eq L _).symm

/-- `Module.finrank (ZMod 2) (paritySpan 𝒮)` equals `parityDim 𝒮`. -/
theorem finrank_paritySpan [DecidableEq ι] (𝒮 : Finset (Finset ι)) :
    Module.finrank (ZMod 2) (paritySpan (𝒮 : Set (Finset ι))) = parityDim 𝒮 := by
  rfl

/-- Elimination principle for membership in `paritySpan 𝒮`. -/
theorem paritySpan_le [DecidableEq ι] {𝒮 : Set (Finset ι)}
    {W : Submodule (ZMod 2) (ι → ZMod 2)} :
    paritySpan 𝒮 ≤ W ↔ ∀ S ∈ 𝒮, parityVec S ∈ W := by
  rw [paritySpan, Submodule.span_le, Set.image_subset_iff]; rfl

/-- A family `𝒮` has cardinality at most `2 ^ parityDim 𝒮`. -/
theorem card_le_two_pow_parityDim [Finite ι] [DecidableEq ι] (𝒮 : Finset (Finset ι)) :
    #𝒮 ≤ 2 ^ parityDim 𝒮 := by
  classical
  cases nonempty_fintype ι
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let W := paritySpan (𝒮 : Set (Finset ι))
  have hinj : Function.Injective (fun S : 𝒮 ↦ (⟨parityVec S.val,
    mem_paritySpan_of_mem S.property⟩ : W)) :=
    fun a b h ↦ Subtype.ext (parityVec_injective (congr_arg Subtype.val h))
  have hcard : Fintype.card 𝒮 ≤ Fintype.card W := Fintype.card_le_of_injective _ hinj
  let b := Module.Basis.ofVectorSpace (ZMod 2) W
  have hW : Fintype.card W = 2 ^ Module.finrank (ZMod 2) W := by
    rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, ZMod.card,
      ← Module.finrank_eq_card_basis b]
  rw [Fintype.card_coe, hW] at hcard
  exact hcard

/-- Every finite family `𝒮` of character indices contains a subset `ℬ ⊆ 𝒮` of cardinality
`parityDim 𝒮` whose characteristic vectors form a basis of `paritySpan 𝒮`. -/
theorem exists_basis_subset_of_parityDim [DecidableEq ι]
    (𝒮 : Finset (Finset ι)) :
    ∃ ℬ : Finset (Finset ι),
      ℬ ⊆ 𝒮 ∧
      #ℬ = parityDim 𝒮 ∧
      paritySpan (ℬ : Set (Finset ι)) = paritySpan (𝒮 : Set (Finset ι)) ∧
      LinearIndependent (ZMod 2) (fun S : ℬ ↦ parityVec S.val) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨I, hI_sub, hI_span, hI_li⟩ :=
    exists_linearIndependent (ZMod 2) (parityVec '' (𝒮 : Set (Finset ι)))
  let ℬ : Finset (Finset ι) := {S ∈ 𝒮 | parityVec S ∈ I}
  have hℬ_sub : ℬ ⊆ 𝒮 := filter_subset _ _
  have hℬ_img : parityVec '' (ℬ : Set (Finset ι)) = I := by
    ext v
    constructor
    · rintro ⟨S, hS, rfl⟩
      exact (mem_filter.1 hS).2
    · intro hv
      obtain ⟨S, hS, rfl⟩ := hI_sub hv
      exact ⟨S, mem_filter.2 ⟨hS, hv⟩, rfl⟩
  have hspan : paritySpan (ℬ : Set (Finset ι)) = paritySpan (𝒮 : Set (Finset ι)) := by
    simp only [paritySpan, hℬ_img, hI_span]
  have hli : LinearIndependent (ZMod 2) (fun S : ℬ ↦ parityVec S.val) := by
    let φ : ℬ → I := fun S ↦ ⟨parityVec S.val, (mem_filter.1 S.property).2⟩
    have hinj : Function.Injective φ :=
      fun a b h ↦ Subtype.ext (parityVec_injective (congr_arg Subtype.val h))
    exact hI_li.comp φ hinj
  have hcard : #ℬ = parityDim 𝒮 := by
    have hfr := Module.finrank_eq_card_basis (Module.Basis.span hli)
    have hrange : Set.range (fun S : ℬ ↦ parityVec S.val) = parityVec '' (ℬ : Set (Finset ι)) := by
      ext v; simp
    rw [hrange, Fintype.card_coe] at hfr
    change #ℬ = Module.finrank (ZMod 2) (paritySpan (𝒮 : Set (Finset ι)))
    rw [← hspan]
    exact hfr.symm
  exact ⟨ℬ, hℬ_sub, hcard, hspan, hli⟩

/-- `parityDim 𝒮` never exceeds `#𝒮`. -/
theorem parityDim_le_card [DecidableEq ι] (𝒮 : Finset (Finset ι)) :
    parityDim 𝒮 ≤ #𝒮 := by
  obtain ⟨ℬ, hsub, hcard, _, _⟩ := exists_basis_subset_of_parityDim 𝒮
  rw [← hcard]
  exact card_le_card hsub

/-- A linearly independent family `ℬ` with `paritySpan ℬ = paritySpan 𝒮` has `#ℬ = parityDim 𝒮`. -/
theorem parityDim_eq_card_of_basis [DecidableEq ι]
    {𝒮 ℬ : Finset (Finset ι)}
    (hspan : paritySpan (ℬ : Set (Finset ι)) = paritySpan (𝒮 : Set (Finset ι)))
    (hli : LinearIndependent (ZMod 2) (fun S : ℬ ↦ parityVec S.val)) :
    parityDim 𝒮 = #ℬ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfr := Module.finrank_eq_card_basis (Module.Basis.span hli)
  have hrange : Set.range (fun S : ℬ ↦ parityVec S.val) = parityVec '' (ℬ : Set (Finset ι)) := by
    ext v; simp
  rw [hrange, Fintype.card_coe] at hfr
  change Module.finrank (ZMod 2) (paritySpan (𝒮 : Set (Finset ι))) = #ℬ
  rw [← hspan]
  exact hfr

/-- A linearly independent family of parities cannot contain `∅`. -/
theorem empty_notMem_of_linearIndependent [DecidableEq ι] {ℬ : Finset (Finset ι)}
    (hli : LinearIndependent (ZMod 2) (fun S : ℬ ↦ parityVec S.val)) :
    ∅ ∉ ℬ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro h0
  have hne := hli.ne_zero ⟨∅, h0⟩
  simp at hne

/-- Any linearly independent family `ℬ` of character indices extends to an `𝔽₂`-linear automorphism
`B` of `ι → ZMod 2` sending singleton coordinates `{emb S}` to `S` and remaining singletons outside
`paritySpan ℬ`. -/
theorem exists_linearEquiv_extending_finset [Finite ι] [DecidableEq ι]
    {ℬ : Finset (Finset ι)}
    (hli : LinearIndependent (ZMod 2) (fun S : ℬ ↦ parityVec S.val)) :
    ∃ (B : (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2)) (emb : ℬ ↪ ι),
      (∀ S : ℬ, B (parityVec {emb S}) = parityVec S.val) ∧
      (∀ i : ι, i ∉ Set.range emb → B (parityVec {i}) ∉ paritySpan (ℬ : Set (Finset ι))) := by
  classical
  cases nonempty_fintype ι
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let s : Set (ι → ZMod 2) := parityVec '' (ℬ : Set (Finset ι))
  let e : ℬ ≃ s := Equiv.ofBijective
    (fun S : ℬ ↦ (⟨parityVec S.val, ⟨S.val, S.property, rfl⟩⟩ : s))
    ⟨fun a b h ↦ Subtype.ext (parityVec_injective (congr_arg Subtype.val h)),
     fun ⟨_, S, hS, hv⟩ ↦ ⟨⟨S, hS⟩, Subtype.ext hv⟩⟩
  have hs_li : LinearIndepOn (ZMod 2) id s := by
    change LinearIndependent (ZMod 2) (fun x : s ↦ x.val)
    refine (linearIndependent_equiv e).1 ?_
    exact hli
  let bExt := Module.Basis.extend hs_li
  have hcard : Fintype.card (hs_li.extend (Set.subset_univ s)) = Fintype.card ι := by
    have h1 := Module.finrank_eq_card_basis bExt
    rw [Module.finrank_pi (ZMod 2)] at h1
    exact h1.symm
  let idxEquiv : hs_li.extend (Set.subset_univ s) ≃ ι := Fintype.equivOfCardEq hcard
  let stdBasis : Module.Basis ι (ZMod 2) (ι → ZMod 2) := Pi.basisFun (ZMod 2) ι
  let bReindex : Module.Basis ι (ZMod 2) (ι → ZMod 2) := bExt.reindex idxEquiv
  let B : (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2) := stdBasis.equiv bReindex (Equiv.refl ι)
  have hsub : s ⊆ hs_li.extend (Set.subset_univ s) := hs_li.subset_extend (Set.subset_univ s)
  let emb : ℬ ↪ ι :=
    { toFun := fun S ↦ idxEquiv ⟨parityVec S.val, hsub ⟨S.val, S.property, rfl⟩⟩
      inj' := fun _ _ h ↦
        Subtype.ext (parityVec_injective (congr_arg Subtype.val (idxEquiv.injective h))) }
  refine ⟨B, emb, ?_, ?_⟩
  · intro S
    have hemb : emb S = idxEquiv ⟨parityVec S.val, hsub ⟨S.val, S.property, rfl⟩⟩ := rfl
    rw [parityVec_singleton]
    have hstd : Pi.single (emb S) (1 : ZMod 2) = stdBasis (emb S) := by simp [stdBasis]
    rw [hstd]
    simp [B, bReindex, bExt, hemb]
  · intro i hi hmem
    have hstd : parityVec ({i} : Finset ι) = stdBasis i := by
      rw [parityVec_singleton]; simp [stdBasis]
    let j0 : hs_li.extend (Set.subset_univ s) := idxEquiv.symm i
    have hBi : B (parityVec {i}) = j0.val := by
      rw [hstd]
      simp [B, bReindex, bExt, j0]
    rw [hBi] at hmem
    have hnotins : j0.val ∉ s := by
      rintro ⟨S, hS, heq⟩
      apply hi
      refine ⟨⟨S, hS⟩, ?_⟩
      have hsub_eq : (⟨parityVec S, hsub ⟨S, hS, rfl⟩⟩ : hs_li.extend (Set.subset_univ s)) = j0 :=
        Subtype.ext heq
      change idxEquiv ⟨parityVec S, hsub ⟨S, hS, rfl⟩⟩ = i
      rw [hsub_eq]
      exact idxEquiv.apply_symm_apply i
    have hspan_sub : paritySpan (ℬ : Set (Finset ι)) ≤
        Submodule.span (ZMod 2) (bExt '' (Set.univ \ {j0})) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨S, hS, rfl⟩
      apply Submodule.subset_span
      refine ⟨⟨parityVec S, hsub ⟨S, hS, rfl⟩⟩, ⟨Set.mem_univ _, ?_⟩, by simp [bExt]⟩
      intro heq
      apply hnotins
      have hv : j0.val = parityVec S := congr_arg Subtype.val (Set.mem_singleton_iff.1 heq).symm
      rw [hv]
      exact ⟨S, hS, rfl⟩
    have hj0_not := (linearIndependent_iff_notMem_span.1 bExt.linearIndependent) j0
    apply hj0_not
    have hb0 : bExt j0 = j0.val := by simp [bExt]
    rw [hb0]
    exact hspan_sub hmem

end PaperLib.BooleanFunction
