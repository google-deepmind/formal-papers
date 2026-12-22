/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.Analysis.Polynomial.L1Norm
public import TauCeti.NumberTheory.Height.ProjectiveTuple

import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.NumberTheory.Height.FiniteOrder
import TauCeti.NumberTheory.Height.Kronecker
import TauCeti.NumberTheory.NumberField.AdjoinPair

/-!
# Laurent Polynomial Projective Height, Lenstra's Gap Theorem, and Liouville Evaluation Bounds

Field evaluation and absolute projective Weil height of Laurent polynomials, Lenstra's exponent-gap
vanishing criterion at nonzero algebraic numbers of infinite multiplicative order, and
Waldschmidt's Liouville lower bound for nonzero complex algebraic evaluations of integer
polynomials together with fixed-height sharpness witnesses.

## Main declarations

* `LaurentPolynomial.evalField`, `LaurentPolynomial.evalField_def`,
  `LaurentPolynomial.evalField_mul`, `LaurentPolynomial.evalField_toLaurent`,
  `LaurentPolynomial.evalField_map_toLaurent_eq_aeval`: evaluation of `f : F[T;T⁻¹]` at arbitrary
  field elements `β : F`, agreeing with `Polynomial.eval` on `Polynomial.toLaurent` and preserving
  products when `β ≠ 0`.
* `LaurentPolynomial.absProjectiveHeight`, `LaurentPolynomial.absProjectiveHeight_def`,
  `LaurentPolynomial.absProjectiveHeight_mul_T`, `LaurentPolynomial.absProjectiveHeight_C_mul`,
  `LaurentPolynomial.absProjectiveHeight_toLaurent`,
  `LaurentPolynomial.absProjectiveHeight_map_intCast_le`: absolute projective Weil height of a
  Laurent polynomial over a characteristic-zero field, invariant under monomial shifts `T m`,
  nonzero algebraic scalars, and field embeddings.
* `LaurentPolynomial.evalField_eq_zero_of_gap_mul`,
  `LaurentPolynomial.evalField_eq_zero_of_gap`,
  `LaurentPolynomial.exists_isOfFinOrder_evalField_eq_zero_ne_zero`,
  `LaurentPolynomial.exists_gap_eq_evalField_eq_zero_ne_zero`: Lenstra's multiplicative and
  logarithmic Laurent polynomial gap theorems, together with root-of-unity and threshold-equality
  sharpness counterexamples over `ℚ`.
* `Polynomial.l1Length`, `Polynomial.cast_l1Length`,
  `Polynomial.norm_aeval_ge_of_ne_zero`,
  `Polynomial.norm_aeval_gt_inv_mahler_pow_of_one_lt_norm`: integer polynomial coefficient length
  and Waldschmidt's sharp Liouville lower bounds in terms of the Mahler measure
  `NumberField.absMulHeight₁ β ^ (minpoly ℚ β).natDegree`.
* `Polynomial.fixedHeightFourPoly`, `Polynomial.fixedHeightFourRealRoot`,
  `Polynomial.fixedHeightFourAlg`, `Polynomial.absMulHeight₁_fixedHeightFourAlg`,
  `Polynomial.not_exists_height_only_liouville_lower_bound`: explicit algebraic family `β_n ∈ ℂ`
  with constant Weil height `NumberField.absMulHeight₁ β_n = 4` and `‖β_n‖ < (1 / 2) ^ (n - 1)`,
  proving that no function of `absMulHeight₁ β` alone can replace `absMulHeight₁ β ^ D` in
  Liouville evaluation lower bounds.

## References

* Pavol Kebis, Florian Luca, Joel Ouaknine, Andrew Scoones, James Worrell, *Transcendence for
  Pisot Morphic Words over an Algebraic Base*, arXiv:2405.05279 (2024) (source licensed under CC
  BY 4.0).
-/

public section

open Finset Height IntermediateField Module NumberField Polynomial
open scoped LaurentPolynomial

namespace LaurentPolynomial

/-! ### Field evaluation of Laurent polynomials -/

section EvalField

variable {F : Type*} [Field F]

/-- Evaluate a Laurent polynomial `f : F[T;T⁻¹]` at a field element `β : F` via
`∑ n ∈ f.coeff.support, f.coeff n * β ^ n` using field integer powers `β ^ n`. -/
noncomputable def evalField (f : F[T;T⁻¹]) (β : F) : F :=
  f.coeff.sum fun n c ↦ c * β ^ n

/-- Unfolding formula for `LaurentPolynomial.evalField`. -/
theorem evalField_def (f : F[T;T⁻¹]) (β : F) :
    f.evalField β = f.coeff.sum fun n c ↦ c * β ^ n := by rfl

/-- Explicit support-sum formula for `LaurentPolynomial.evalField`. -/
theorem evalField_eq_sum_support (f : F[T;T⁻¹]) (β : F) :
    f.evalField β = ∑ n ∈ f.coeff.support, f.coeff n * β ^ n := by rfl

/-- Sum formula for `LaurentPolynomial.evalField` over any finite superset of `f.coeff.support`. -/
theorem evalField_eq_sum_of_support_subset (f : F[T;T⁻¹]) (β : F) {s : Finset ℤ}
    (hs : f.coeff.support ⊆ s) :
    f.evalField β = ∑ n ∈ s, f.coeff n * β ^ n :=
  Finsupp.sum_of_support_subset f.coeff hs _ fun _ _ ↦ zero_mul _

@[simp, grind =] theorem evalField_zero (β : F) : (0 : F[T;T⁻¹]).evalField β = 0 := by
  simp [evalField_def]

theorem evalField_single (n : ℤ) (c β : F) :
    evalField (AddMonoidAlgebra.single n c) β = c * β ^ n := by
  simp [evalField_def, -single_eq_C_mul_T]

@[grind =] theorem evalField_C_mul_T (c : F) (n : ℤ) (β : F) :
    (C c * T n).evalField β = c * β ^ n := by rw [← single_eq_C_mul_T, evalField_single]

@[simp, grind =] theorem evalField_C (c β : F) : (C c).evalField β = c := by
  rw [← single_eq_C, evalField_single, zpow_zero, mul_one]

@[simp, grind =] theorem evalField_T (n : ℤ) (β : F) : (T n : F[T;T⁻¹]).evalField β = β ^ n := by
  rw [T, evalField_single, one_mul]

@[simp, grind =] theorem evalField_one (β : F) : (1 : F[T;T⁻¹]).evalField β = 1 := by
  rw [← T_zero (R := F), evalField_T, zpow_zero]

@[simp, grind =] theorem evalField_add (f g : F[T;T⁻¹]) (β : F) :
    (f + g).evalField β = f.evalField β + g.evalField β := by
  simp [evalField_def, Finsupp.sum_add_index, add_mul]

@[simp, grind =] theorem evalField_neg (f : F[T;T⁻¹]) (β : F) :
    (-f).evalField β = -f.evalField β := by
  simp [evalField_def, Finsupp.sum_neg_index]

@[simp, grind =] theorem evalField_sub (f g : F[T;T⁻¹]) (β : F) :
    (f - g).evalField β = f.evalField β - g.evalField β := by
  rw [sub_eq_add_neg, evalField_add, evalField_neg, sub_eq_add_neg]

theorem evalField_sum {ι : Type*} (s : Finset ι) (f : ι → F[T;T⁻¹]) (β : F) :
    (∑ i ∈ s, f i).evalField β = ∑ i ∈ s, (f i).evalField β := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, evalField_add, ih, Finset.sum_insert hi]

theorem evalField_smul (c : F) (f : F[T;T⁻¹]) (β : F) :
    (c • f).evalField β = c * f.evalField β := by
  rw [evalField_def, evalField_def, AddMonoidAlgebra.coeff_smul,
    Finsupp.sum_smul_index (fun _ ↦ zero_mul _), Finsupp.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

@[simp, grind =]
theorem evalField_C_mul (c : F) (f : F[T;T⁻¹]) (β : F) :
    (C c * f).evalField β = c * f.evalField β := by
  rw [← smul_eq_C_mul, evalField_smul]

/-- At any nonzero `β : F`, `evalField` coincides with `LaurentPolynomial.eval₂` at the unit
`Units.mk0 β hβ`. -/
theorem evalField_eq_eval₂ (f : F[T;T⁻¹]) {β : F} (hβ : β ≠ 0) :
    f.evalField β = eval₂ (RingHom.id F) (Units.mk0 β hβ) f := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T n c => simp [Units.val_zpow_eq_zpow_val]

/-- For `β ≠ 0`, `LaurentPolynomial.evalField` is multiplicative. -/
theorem evalField_mul (f g : F[T;T⁻¹]) {β : F} (hβ : β ≠ 0) :
    (f * g).evalField β = f.evalField β * g.evalField β := by
  simp [evalField_eq_eval₂ _ hβ]

/-- For `β ≠ 0`, `LaurentPolynomial.evalField` preserves natural powers. -/
theorem evalField_pow (f : F[T;T⁻¹]) (n : ℕ) {β : F} (hβ : β ≠ 0) :
    (f ^ n).evalField β = f.evalField β ^ n := by
  simp [evalField_eq_eval₂ _ hβ]

private lemma mapRingHom_toLaurent {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (p : R[X]) :
    AddMonoidAlgebra.mapRingHom ℤ φ p.toLaurent = (p.map φ).toLaurent := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n r =>
    rw [Polynomial.toLaurent_C_mul_T, ← single_eq_C_mul_T, AddMonoidAlgebra.mapRingHom_single,
      single_eq_C_mul_T, Polynomial.map_monomial, Polynomial.toLaurent_C_mul_T]

/-- Evaluating `p.toLaurent` at any `β : F` (including `β = 0`) agrees with `Polynomial.eval`. -/
@[simp, grind =]
theorem evalField_toLaurent (p : F[X]) (β : F) :
    p.toLaurent.evalField β = p.eval β := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c => simp

/-- Field homomorphisms commute with `LaurentPolynomial.evalField`. -/
theorem evalField_mapRingHom {F' : Type*} [Field F'] (φ : F →+* F') (f : F[T;T⁻¹]) (β : F) :
    evalField (AddMonoidAlgebra.mapRingHom ℤ φ f) (φ β) = φ (f.evalField β) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, evalField_add, evalField_add, map_add, hp, hq]
  | C_mul_T n c =>
    rw [← single_eq_C_mul_T, AddMonoidAlgebra.mapRingHom_single, evalField_single,
      evalField_single, map_mul, map_zpow₀]

/-- Evaluating `(p.map (algebraMap R F)).toLaurent` at `β : F` equals `Polynomial.aeval β p`. -/
theorem evalField_map_toLaurent_eq_aeval {R : Type*} [CommSemiring R] [Algebra R F]
    (p : R[X]) (β : F) :
    (p.map (algebraMap R F)).toLaurent.evalField β = Polynomial.aeval β p := by
  rw [evalField_toLaurent, Polynomial.eval_map_algebraMap]

/-- Variant of `evalField_map_toLaurent_eq_aeval` written via `AddMonoidAlgebra.mapRingHom`. -/
theorem evalField_mapRingHom_toLaurent_eq_aeval {R : Type*} [CommSemiring R] [Algebra R F]
    (p : R[X]) (β : F) :
    evalField (AddMonoidAlgebra.mapRingHom ℤ (algebraMap R F) p.toLaurent) β =
      Polynomial.aeval β p := by
  rw [mapRingHom_toLaurent, evalField_map_toLaurent_eq_aeval]

end EvalField

/-! ### Absolute projective Weil height of Laurent polynomials -/

section AbsProjectiveHeight

variable {F : Type*} [Field F] [CharZero F]

/-- The **absolute projective Weil height** of a Laurent polynomial `f : F[T;T⁻¹]` over a field of
characteristic zero, defined as the absolute projective tuple height of its nonzero coefficients
`(f.coeff n)_{n ∈ f.coeff.support}`. The zero polynomial and every single monomial have height
`1`. -/
noncomputable def absProjectiveHeight (f : F[T;T⁻¹]) : ℝ :=
  TauCeti.absoluteProjectiveTupleHeight (fun n : f.coeff.support ↦ f.coeff n.val)

/-- Unfolding formula for `LaurentPolynomial.absProjectiveHeight`. -/
theorem absProjectiveHeight_def (f : F[T;T⁻¹]) :
    f.absProjectiveHeight =
      TauCeti.absoluteProjectiveTupleHeight (fun n : f.coeff.support ↦ f.coeff n.val) := by
  rfl

private lemma absProjectiveHeight_of_support_card_le_one {f : F[T;T⁻¹]}
    (hf : f.coeff.support.card ≤ 1) : f.absProjectiveHeight = 1 := by
  have : Subsingleton f.coeff.support := by
    rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_coe]
    exact hf
  exact TauCeti.absoluteProjectiveTupleHeight_eq_one_of_subsingleton _

@[simp, grind =]
theorem absProjectiveHeight_zero : (0 : F[T;T⁻¹]).absProjectiveHeight = 1 :=
  absProjectiveHeight_of_support_card_le_one (by simp)

/-- The absolute projective Weil height of any Laurent polynomial is at least `1`. -/
theorem one_le_absProjectiveHeight (f : F[T;T⁻¹]) : 1 ≤ f.absProjectiveHeight :=
  TauCeti.one_le_absoluteProjectiveTupleHeight _

/-- The absolute projective Weil height of any Laurent polynomial is strictly positive. -/
theorem absProjectiveHeight_pos (f : F[T;T⁻¹]) : 0 < f.absProjectiveHeight :=
  TauCeti.absoluteProjectiveTupleHeight_pos _

theorem absProjectiveHeight_single (n : ℤ) (c : F) :
    absProjectiveHeight (AddMonoidAlgebra.single n c) = 1 :=
  absProjectiveHeight_of_support_card_le_one
    ((Finset.card_le_card Finsupp.support_single_subset).trans (by simp))

@[grind =]
theorem absProjectiveHeight_C_mul_T (c : F) (n : ℤ) : (C c * T n).absProjectiveHeight = 1 := by
  rw [← single_eq_C_mul_T, absProjectiveHeight_single]

@[simp, grind =]
theorem absProjectiveHeight_C (c : F) : (C c).absProjectiveHeight = 1 := by
  rw [← single_eq_C, absProjectiveHeight_single]

@[simp, grind =]
theorem absProjectiveHeight_T (n : ℤ) : (T n : F[T;T⁻¹]).absProjectiveHeight = 1 :=
  absProjectiveHeight_single n 1

@[simp, grind =]
theorem absProjectiveHeight_one : (1 : F[T;T⁻¹]).absProjectiveHeight = 1 := by
  rw [← T_zero (R := F), absProjectiveHeight_T]

/-- Scaling by a nonzero `ℚ`-algebraic scalar preserves `absProjectiveHeight`. -/
theorem absProjectiveHeight_smul {c : F} (hc : c ≠ 0) (hcalg : IsAlgebraic ℚ c) (f : F[T;T⁻¹]) :
    (c • f).absProjectiveHeight = f.absProjectiveHeight := by
  have hsupp : (c • f).coeff.support = f.coeff.support := by
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.support_smul_eq hc]
  let e : (c • f).coeff.support ≃ f.coeff.support :=
    { toFun := fun n ↦ ⟨n.val, hsupp ▸ n.property⟩
      invFun := fun n ↦ ⟨n.val, hsupp.symm ▸ n.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcomp : (fun n : (c • f).coeff.support ↦ (c • f).coeff n.val) =
      (c • fun n : f.coeff.support ↦ f.coeff n.val) ∘ e := by
    ext n; rfl
  rw [absProjectiveHeight_def, absProjectiveHeight_def, hcomp,
    TauCeti.absoluteProjectiveTupleHeight_comp_equiv,
    TauCeti.absoluteProjectiveTupleHeight_smul _ hc hcalg]

/-- Multiplying by a nonzero `ℚ`-algebraic constant polynomial preserves `absProjectiveHeight`. -/
theorem absProjectiveHeight_C_mul {c : F} (hc : c ≠ 0) (hcalg : IsAlgebraic ℚ c) (f : F[T;T⁻¹]) :
    (C c * f).absProjectiveHeight = f.absProjectiveHeight := by
  rw [← smul_eq_C_mul, absProjectiveHeight_smul hc hcalg]

@[simp, grind =]
theorem absProjectiveHeight_neg (f : F[T;T⁻¹]) :
    (-f).absProjectiveHeight = f.absProjectiveHeight := by
  have hneg : -f = (-1 : F) • f := by rw [neg_one_smul]
  rw [hneg, absProjectiveHeight_smul (neg_ne_zero.mpr one_ne_zero)
    (by simpa using isAlgebraic_intCast (R := ℚ) (A := F) (-1))]

/-- Shifting exponents by `T m` preserves `LaurentPolynomial.absProjectiveHeight`. -/
@[simp, grind =]
theorem absProjectiveHeight_mul_T (f : F[T;T⁻¹]) (m : ℤ) :
    (f * T m).absProjectiveHeight = f.absProjectiveHeight := by
  have hsupp : (f * T m).coeff.support = f.coeff.support.map (addRightEmbedding m) := by
    rw [T]
    exact AddMonoidAlgebra.support_coeff_mul_single f (1 : F) (by simp) m
  let e : f.coeff.support ≃ (f * T m).coeff.support :=
    { toFun := fun n ↦ ⟨n.val + m, by
        rw [hsupp]
        exact Finset.mem_map.mpr ⟨n.val, n.property, rfl⟩⟩
      invFun := fun k ↦ ⟨k.val - m, by
        have hk : k.val ∈ f.coeff.support.map (addRightEmbedding m) := hsupp ▸ k.property
        obtain ⟨a, ha, heq⟩ := Finset.mem_map.mp hk
        have hak : a + m = k.val := heq
        simpa [← hak] using ha⟩
      left_inv := fun n ↦ Subtype.ext (add_sub_cancel_right n.val m)
      right_inv := fun k ↦ Subtype.ext (sub_add_cancel k.val m) }
  have hcomp : (fun k : (f * T m).coeff.support ↦ (f * T m).coeff k.val) ∘ e =
      fun n : f.coeff.support ↦ f.coeff n.val := by
    ext n
    change (f * AddMonoidAlgebra.single m 1).coeff (n.val + m) = f.coeff n.val
    rw [AddMonoidAlgebra.coeff_mul_single_add, mul_one]
  rw [absProjectiveHeight_def, absProjectiveHeight_def, ← hcomp,
    TauCeti.absoluteProjectiveTupleHeight_comp_equiv]

@[grind =]
theorem absProjectiveHeight_T_mul (m : ℤ) (f : F[T;T⁻¹]) :
    (T m * f).absProjectiveHeight = f.absProjectiveHeight := by
  rw [T_mul, absProjectiveHeight_mul_T]

/-- Field homomorphisms preserve `LaurentPolynomial.absProjectiveHeight`. -/
@[simp]
theorem absProjectiveHeight_mapRingHom {F' : Type*} [Field F'] [CharZero F']
    (φ : F →+* F') (f : F[T;T⁻¹]) :
    absProjectiveHeight (AddMonoidAlgebra.mapRingHom ℤ φ f) = f.absProjectiveHeight := by
  have hsupp : (AddMonoidAlgebra.mapRingHom ℤ φ f).coeff.support = f.coeff.support := by
    ext n
    simp [Finsupp.mem_support_iff]
  let e : (AddMonoidAlgebra.mapRingHom ℤ φ f).coeff.support ≃ f.coeff.support :=
    { toFun := fun n ↦ ⟨n.val, hsupp ▸ n.property⟩
      invFun := fun n ↦ ⟨n.val, hsupp.symm ▸ n.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcomp : (fun n : (AddMonoidAlgebra.mapRingHom ℤ φ f).coeff.support ↦
      (AddMonoidAlgebra.mapRingHom ℤ φ f).coeff n.val) =
      (φ ∘ fun n : f.coeff.support ↦ f.coeff n.val) ∘ e := by
    ext n; simp [e]
  rw [absProjectiveHeight_def, absProjectiveHeight_def, hcomp,
    TauCeti.absoluteProjectiveTupleHeight_comp_equiv, TauCeti.absoluteProjectiveTupleHeight_comp]

/-- The projective height of `p.toLaurent` equals the projective tuple height of the nonzero
coefficients of `p`. -/
theorem absProjectiveHeight_toLaurent (p : F[X]) :
    p.toLaurent.absProjectiveHeight =
      TauCeti.absoluteProjectiveTupleHeight (fun k : p.support ↦ p.coeff k.val) := by
  have hsupp := support_coeff_toLaurent p
  let e : p.support ≃ p.toLaurent.coeff.support :=
    { toFun := fun k ↦ ⟨k.val, by
        rw [hsupp]
        exact Finset.mem_map.mpr ⟨k.val, k.property, rfl⟩⟩
      invFun := fun n ↦ by
        refine ⟨n.val.toNat, ?_⟩
        have hn : n.val ∈ p.support.map Nat.castEmbedding := hsupp ▸ n.property
        obtain ⟨k, hk, heq⟩ := Finset.mem_map.mp hn
        have hnk : (k : ℤ) = n.val := heq
        simpa [← hnk] using hk
      left_inv := fun k ↦ Subtype.ext (Int.toNat_natCast k.val)
      right_inv := fun n ↦ by
        apply Subtype.ext
        have hn : n.val ∈ p.support.map Nat.castEmbedding := hsupp ▸ n.property
        obtain ⟨k, _, heq⟩ := Finset.mem_map.mp hn
        have hnk : (k : ℤ) = n.val := heq
        simp [← hnk] }
  have hcomp : (fun n : p.toLaurent.coeff.support ↦ p.toLaurent.coeff n.val) ∘ e =
      fun k : p.support ↦ p.coeff k.val := by
    have hcoeff (q : F[X]) (m : ℕ) : q.toLaurent.coeff (m : ℤ) = q.coeff m := by
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ h₁ h₂ =>
        rw [map_add, AddMonoidAlgebra.coeff_add, add_apply, h₁, h₂, Polynomial.coeff_add]
      | monomial i a =>
        rw [Polynomial.toLaurent_C_mul_T, ← single_eq_C_mul_T]
        change Finsupp.single (i : ℤ) a (m : ℤ) = _
        rw [Finsupp.single_apply, Polynomial.coeff_monomial]
        simp [Finsupp.single_apply]
    ext k
    exact hcoeff p k.val
  rw [absProjectiveHeight_def, ← TauCeti.absoluteProjectiveTupleHeight_comp_equiv e, hcomp]

end AbsProjectiveHeight

/-- If an integer Laurent polynomial `f : ℤ[T;T⁻¹]` has coefficients bounded in absolute value by
`B ≥ 1`, then its image in any characteristic-zero field `F` has projective Weil height at most
`B`. -/
theorem absProjectiveHeight_map_intCast_le (F : Type*) [Field F] [CharZero F]
    (f : ℤ[T;T⁻¹]) {B : ℝ} (hB₁ : 1 ≤ B)
    (hB : ∀ n ∈ f.coeff.support, |(f.coeff n : ℝ)| ≤ B) :
    absProjectiveHeight (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom F) f) ≤ B := by
  have hcomp : Int.castRingHom F = (algebraMap ℚ F).comp (Int.castRingHom ℚ) :=
    RingHom.ext_int _ _
  have hmap : AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom F) f =
      AddMonoidAlgebra.mapRingHom ℤ (algebraMap ℚ F)
        (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) f) := by
    ext n; simp [hcomp]
  rw [hmap, absProjectiveHeight_mapRingHom]
  rcases eq_or_ne f 0 with rfl | hf
  · simpa using hB₁
  set fQ : ℚ[T;T⁻¹] := AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) f
  have hsupp : fQ.coeff.support = f.coeff.support := by
    ext n; simp [fQ, Finsupp.mem_support_iff]
  obtain ⟨n₀, hn₀⟩ := Finsupp.support_nonempty_iff.mpr (mt AddMonoidAlgebra.coeff_inj.mp hf)
  let y : fQ.coeff.support → 𝓞 ℚ := fun n ↦ (f.coeff n.val : 𝓞 ℚ)
  have hy_ne : y ≠ 0 := by
    intro hy0
    have h0 : ((f.coeff n₀ : 𝓞 ℚ) : ℚ) = ((0 : 𝓞 ℚ) : ℚ) :=
      congrArg (fun z : 𝓞 ℚ ↦ (z : ℚ)) (congrFun hy0 ⟨n₀, hsupp ▸ hn₀⟩)
    exact Finsupp.mem_support_iff.mp hn₀ (by exact_mod_cast h0)
  have hcoe : (fun n : fQ.coeff.support ↦ fQ.coeff n.val) = fun n ↦ (y n : ℚ) := by
    ext n; simp [fQ, y]
  rw [absProjectiveHeight_def, hcoe]
  refine TauCeti.absoluteProjectiveTupleHeight_le_of_forall_le hy_ne fun n w ↦ ?_
  rw [← w.norm_embedding_eq, show ((y n : ℚ) : ℚ) = (f.coeff n.val : ℚ) by simp [y],
    map_intCast, Complex.norm_intCast]
  exact hB n.val (hsupp ▸ n.property)

/-! ### Lenstra's Laurent polynomial gap theorem and sharpness witnesses -/

section GapTheorem

private lemma nonarch_sum_le {R : Type*} [AddCommMonoid R] (w : R → ℝ)
    (h0 : w 0 = 0) (hadd : IsNonarchimedean w) {ι : Type*} (s : Finset ι) (t : ι → R)
    {B : ℝ} (hB0 : 0 ≤ B) (ht : ∀ i ∈ s, w (t i) ≤ B) :
    w (∑ i ∈ s, t i) ≤ B := by
  classical
  induction s using Finset.induction with
  | empty => simpa [h0] using hB0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hadd _ _).trans (max_le (ht i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ ht j (Finset.mem_insert_of_mem hj)))

private lemma abv_zpow_le_of_le_one {K : Type*} [Field K] (u : AbsoluteValue K ℝ)
    {b : K} (hb0 : b ≠ 0) (hub : u b ≤ 1) {d₁ n : ℤ} (hdn : d₁ ≤ n) :
    u (b ^ n) ≤ u (b ^ d₁) := by
  have heq : b ^ n = b ^ d₁ * b ^ (n - d₁).toNat := by
    rw [← zpow_natCast, ← zpow_add₀ hb0]
    congr 1
    omega
  rw [heq, map_mul, map_pow]
  exact mul_le_of_le_one_right (u.nonneg _) (pow_le_one₀ (u.nonneg b) hub)

private lemma abv_zpow_mul_pow_le_of_one_le {K : Type*} [Field K] (u : AbsoluteValue K ℝ)
    {b : K} (hb0 : b ≠ 0) (hub : 1 ≤ u b) {d₀ d₁ n : ℤ} (hd : d₀ < d₁) (hnd : n ≤ d₀) :
    u (b ^ n) * u b ^ (d₁ - d₀).toNat ≤ u (b ^ d₁) := by
  set m : ℕ := (d₁ - d₀).toNat
  have hm : (m : ℤ) = d₁ - d₀ := Int.toNat_of_nonneg (by omega)
  have h1 : u (b ^ n) * u b ^ m = u (b ^ (n + m)) := by
    rw [← map_pow, ← zpow_natCast, ← map_mul, ← zpow_add₀ hb0]
  have heq : b ^ d₁ = b ^ (n + m) * b ^ (d₁ - (n + m)).toNat := by
    rw [← zpow_natCast, ← zpow_add₀ hb0]
    congr 1
    omega
  rw [h1, heq, map_mul, map_pow]
  exact le_mul_of_one_le_right (u.nonneg _) (one_le_pow₀ hub)

/-- **Lenstra's Laurent polynomial gap theorem (multiplicative form).**
Let `β` be a nonzero `ℚ`-algebraic element of a characteristic-zero field `F`, and suppose
`f = g + h` in `F[T;T⁻¹]` has `ℚ`-algebraic coefficients, at most `k + 1` nonzero terms, `g`
supported on exponents `≤ d₀`, and `h` supported on exponents `≥ d₁` with `d₀ < d₁`. If
`(k : ℝ) * f.absProjectiveHeight < NumberField.absMulHeight₁ β ^ (d₁ - d₀)` and
`f.evalField β = 0`, then both `g.evalField β = 0` and `h.evalField β = 0`. -/
theorem evalField_eq_zero_of_gap_mul {F : Type*} [Field F] [CharZero F] {β : F}
    (hβ_alg : IsAlgebraic ℚ β) (hβ_ne : β ≠ 0) {f g h : F[T;T⁻¹]} (hf_eq : f = g + h)
    (hf_alg : ∀ n ∈ f.coeff.support, IsAlgebraic ℚ (f.coeff n)) {d₀ d₁ : ℤ} (hd : d₀ < d₁)
    (hg_supp : ∀ n ∈ g.coeff.support, n ≤ d₀) (hh_supp : ∀ n ∈ h.coeff.support, d₁ ≤ n)
    {k : ℕ} (hcard : f.coeff.support.card ≤ k + 1)
    (hgap : (k : ℝ) * f.absProjectiveHeight < NumberField.absMulHeight₁ β ^ (d₁ - d₀))
    (hf_eval : f.evalField β = 0) :
    g.evalField β = 0 ∧ h.evalField β = 0 := by
  have hsum_eval : g.evalField β + h.evalField β = 0 := by
    rw [← evalField_add, ← hf_eq, hf_eval]
  suffices hg0 : g.evalField β = 0 by
    exact ⟨hg0, by simpa [hg0] using hsum_eval⟩
  by_contra hg_ne
  have hh_eval : h.evalField β = -g.evalField β := eq_neg_of_add_eq_zero_right hsum_eval
  have hh_ne : h.evalField β ≠ 0 := by
    rw [hh_eval]
    exact neg_ne_zero.mpr hg_ne
  have hg_poly_ne : g ≠ 0 := by rintro rfl; exact hg_ne (evalField_zero β)
  have hh_poly_ne : h ≠ 0 := by rintro rfl; exact hh_ne (evalField_zero β)
  have hg_nonempty : g.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (mt AddMonoidAlgebra.coeff_inj.mp hg_poly_ne)
  have hh_nonempty : h.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (mt AddMonoidAlgebra.coeff_inj.mp hh_poly_ne)
  have hdisj : Disjoint g.coeff.support h.coeff.support :=
    Finset.disjoint_left.mpr fun n hng hnh ↦ by
      have := hg_supp n hng; have := hh_supp n hnh; omega
  have hf_supp : f.coeff.support = g.coeff.support ∪ h.coeff.support := by
    rw [hf_eq, AddMonoidAlgebra.coeff_add, Finsupp.support_add_eq hdisj]
  have hcard_eq : f.coeff.support.card = g.coeff.support.card + h.coeff.support.card := by
    rw [hf_supp, Finset.card_union_of_disjoint hdisj]
  have hg_card_pos : 1 ≤ g.coeff.support.card := hg_nonempty.card_pos
  have hh_card_pos : 1 ≤ h.coeff.support.card := hh_nonempty.card_pos
  have hg_card : g.coeff.support.card ≤ k := by omega
  have hh_card : h.coeff.support.card ≤ k := by omega
  have hfg_coeff {n : ℤ} (hn : n ∈ g.coeff.support) : f.coeff n = g.coeff n := by
    have hnh : h.coeff n = 0 :=
      Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj hn)
    rw [hf_eq, AddMonoidAlgebra.coeff_add, add_apply, hnh, add_zero]
  have hfh_coeff {n : ℤ} (hn : n ∈ h.coeff.support) : f.coeff n = h.coeff n := by
    have hng : g.coeff n = 0 :=
      Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj hn)
    rw [hf_eq, AddMonoidAlgebra.coeff_add, add_apply, hng, zero_add]
  -- Lift `β` and the nonzero coefficients of `f` to a common number field `K ⊆ F`.
  let z : Option f.coeff.support → F := fun o ↦ o.elim β fun n ↦ f.coeff n.val
  obtain ⟨K, _, y, hy⟩ := TauCeti.exists_numberField_comp (x := z) (by
    rintro (_ | n)
    exacts [hβ_alg, hf_alg n.val n.property])
  set b : K := y none
  set c : f.coeff.support → K := fun n ↦ y (some n)
  have hb_map : algebraMap K F b = β := congrFun hy none
  have hc_map (n : f.coeff.support) : algebraMap K F (c n) = f.coeff n.val :=
    congrFun hy (some n)
  have hb0 : b ≠ 0 := by
    rintro hb
    exact hβ_ne (by rw [← hb_map, hb, map_zero])
  have hc_each (n : f.coeff.support) : c n ≠ 0 := by
    rintro hcn
    exact Finsupp.mem_support_iff.mp n.property (by rw [← hc_map n, hcn, map_zero])
  obtain ⟨n₀, hn₀⟩ := hg_nonempty
  have : Nonempty f.coeff.support := ⟨⟨n₀, hf_supp ▸ Finset.mem_union_left _ hn₀⟩⟩
  have hc0 : c ≠ 0 := fun h0 ↦ hc_each Classical.ofNonempty (congrFun h0 _)
  let γK : K := ∑ n ∈ g.coeff.support.attach,
    c ⟨n.val, hf_supp ▸ Finset.mem_union_left _ n.property⟩ * b ^ n.val
  let ηK : K := ∑ n ∈ h.coeff.support.attach,
    c ⟨n.val, hf_supp ▸ Finset.mem_union_right _ n.property⟩ * b ^ n.val
  have hγK_map : algebraMap K F γK = g.evalField β := by
    rw [evalField_eq_sum_support, ← Finset.sum_attach g.coeff.support, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_mul, hc_map, map_zpow₀, hb_map, hfg_coeff n.property]
  have hηK_map : algebraMap K F ηK = h.evalField β := by
    rw [evalField_eq_sum_support, ← Finset.sum_attach h.coeff.support, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_mul, hc_map, map_zpow₀, hb_map, hfh_coeff n.property]
  have hγK_ne : γK ≠ 0 := by
    rintro h0
    exact hg_ne (by rw [← hγK_map, h0, map_zero])
  have hηK_eq : ηK = -γK := (algebraMap K F).injective <| by
    rw [hηK_map, map_neg, hγK_map, hh_eval]
  set m : ℕ := (d₁ - d₀).toNat
  have hm_cast : (m : ℤ) = d₁ - d₀ := Int.toNat_of_nonneg (by omega)
  have hb_d1 : b ^ d₁ ≠ 0 := zpow_ne_zero d₁ hb0
  -- Archimedean place bound.
  have harch (v : InfinitePlace K) :
      v γK * max (v b) 1 ^ m ≤ (k : ℝ) * (⨆ i, v (c i)) * v (b ^ d₁) := by
    have hsup_nonneg : 0 ≤ ⨆ i, v (c i) := Real.iSup_nonneg_of_nonnegHomClass v c
    by_cases hvb : v b ≤ 1
    · have hv_eq : v γK = v ηK := by
        rw [hηK_eq]
        exact (v.val.map_neg γK).symm
      rw [max_eq_right hvb, one_pow, mul_one, hv_eq]
      calc v ηK
          ≤ ∑ n ∈ h.coeff.support.attach,
              v (c ⟨n.val, hf_supp ▸ Finset.mem_union_right _ n.property⟩ * b ^ n.val) :=
            v.val.sum_le _ _
        _ ≤ ∑ _n ∈ h.coeff.support.attach, (⨆ i, v (c i)) * v (b ^ d₁) := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            rw [map_mul]
            exact mul_le_mul (Finite.le_ciSup (fun i ↦ v (c i)) _)
              (abv_zpow_le_of_le_one v.val hb0 hvb (hh_supp n.val n.property))
              (apply_nonneg v _) hsup_nonneg
        _ = (h.coeff.support.card : ℝ) * ((⨆ i, v (c i)) * v (b ^ d₁)) := by
            simp
        _ ≤ (k : ℝ) * (⨆ i, v (c i)) * v (b ^ d₁) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh_card)
              (mul_nonneg hsup_nonneg (apply_nonneg v _))
    · have hvb' : 1 ≤ v b := (not_le.mp hvb).le
      rw [max_eq_left hvb']
      calc v γK * v b ^ m
          ≤ (∑ n ∈ g.coeff.support.attach,
              v (c ⟨n.val, hf_supp ▸ Finset.mem_union_left _ n.property⟩ * b ^ n.val)) * v b ^ m :=
            mul_le_mul_of_nonneg_right (v.val.sum_le _ _) (pow_nonneg (apply_nonneg v b) m)
        _ = ∑ n ∈ g.coeff.support.attach,
              v (c ⟨n.val,
                hf_supp ▸ Finset.mem_union_left _ n.property⟩) * (v (b ^ n.val) * v b ^ m) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [map_mul, mul_assoc]
        _ ≤ ∑ _n ∈ g.coeff.support.attach, (⨆ i, v (c i)) * v (b ^ d₁) := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            exact mul_le_mul (Finite.le_ciSup (fun i ↦ v (c i)) _)
              (abv_zpow_mul_pow_le_of_one_le v.val hb0 hvb' hd (hg_supp n.val n.property))
              (mul_nonneg (apply_nonneg v _) (pow_nonneg (apply_nonneg v b) m)) hsup_nonneg
        _ = (g.coeff.support.card : ℝ) * ((⨆ i, v (c i)) * v (b ^ d₁)) := by
            simp
        _ ≤ (k : ℝ) * (⨆ i, v (c i)) * v (b ^ d₁) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hg_card)
              (mul_nonneg hsup_nonneg (apply_nonneg v _))
  -- Nonarchimedean place bound (ultrametricity avoids the factor `k`).
  have hnonarch (w : FinitePlace K) :
      w γK * max (w b) 1 ^ m ≤ (⨆ i, w (c i)) * w (b ^ d₁) := by
    have hsup_nonneg : 0 ≤ ⨆ i, w (c i) := Real.iSup_nonneg_of_nonnegHomClass w c
    have hB0 : 0 ≤ (⨆ i, w (c i)) * w (b ^ d₁) := mul_nonneg hsup_nonneg (apply_nonneg w _)
    by_cases hwb : w b ≤ 1
    · have hw_eq : w γK = w ηK := by
        rw [hηK_eq]
        exact (w.val.map_neg γK).symm
      rw [max_eq_right hwb, one_pow, mul_one, hw_eq]
      refine nonarch_sum_le w (map_zero w) w.add_le _ _ hB0 fun n _ ↦ ?_
      rw [map_mul]
      exact mul_le_mul (Finite.le_ciSup (fun i ↦ w (c i)) _)
        (abv_zpow_le_of_le_one w.val hb0 hwb (hh_supp n.val n.property))
        (apply_nonneg w _) hsup_nonneg
    · have hwb' : 1 ≤ w b := (not_le.mp hwb).le
      rw [max_eq_left hwb']
      have hw_inv : 0 ≤ w b ^ m := pow_nonneg (apply_nonneg w b) m
      have hγ_sum : γK * b ^ (m : ℤ) = ∑ n ∈ g.coeff.support.attach,
          c ⟨n.val, hf_supp ▸ Finset.mem_union_left _ n.property⟩ * (b ^ n.val * b ^ (m : ℤ)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
      have hlhs : w γK * w b ^ m = w (γK * b ^ (m : ℤ)) := by
        rw [map_mul, zpow_natCast, map_pow]
      rw [hlhs, hγ_sum]
      refine nonarch_sum_le w (map_zero w) w.add_le _ _ hB0 fun n _ ↦ ?_
      rw [map_mul, map_mul, zpow_natCast, map_pow]
      exact mul_le_mul (Finite.le_ciSup (fun i ↦ w (c i)) _)
        (abv_zpow_mul_pow_le_of_one_le w.val hb0 hwb' hd (hg_supp n.val n.property))
        (mul_nonneg (apply_nonneg w _) hw_inv) hsup_nonneg
  -- Multiply over all infinite and finite places of `K`.
  set D := finrank ℚ K
  have hD_pos : 0 < D := finrank_pos
  have harch_prod :
      (∏ v : InfinitePlace K, v γK ^ v.mult) * (∏ v : InfinitePlace K, max (v b) 1 ^ v.mult) ^ m ≤
        (k : ℝ) ^ D * (∏ v : InfinitePlace K, (⨆ i, v (c i)) ^ v.mult) *
          ∏ v : InfinitePlace K, v (b ^ d₁) ^ v.mult := by
    have h1 : (∏ v : InfinitePlace K, v γK ^ v.mult) *
        (∏ v : InfinitePlace K, max (v b) 1 ^ v.mult) ^ m =
        ∏ v : InfinitePlace K, (v γK * max (v b) 1 ^ m) ^ v.mult := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun v _ ↦ by rw [mul_pow, pow_right_comm]
    have h2 : (k : ℝ) ^ D * (∏ v : InfinitePlace K, (⨆ i, v (c i)) ^ v.mult) *
        (∏ v : InfinitePlace K, v (b ^ d₁) ^ v.mult) =
        ∏ v : InfinitePlace K, ((k : ℝ) * (⨆ i, v (c i)) * v (b ^ d₁)) ^ v.mult := by
      have hkD : (k : ℝ) ^ D = ∏ v : InfinitePlace K, (k : ℝ) ^ v.mult := by
        rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
      rw [hkD, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun v _ ↦ by rw [mul_pow, mul_pow]
    rw [h1, h2]
    exact Finset.prod_le_prod₀
      (fun v _ ↦ pow_nonneg (mul_nonneg (apply_nonneg v _) (pow_nonneg (by positivity) m)) _)
      fun v _ ↦ pow_le_pow_left₀ (mul_nonneg (apply_nonneg v _) (pow_nonneg (by positivity) m))
        (harch v) _
  have hf1 : (fun w : FinitePlace K ↦ w γK).HasFiniteMulSupport :=
    FinitePlace.hasFiniteMulSupport hγK_ne
  have hf2 : (fun w : FinitePlace K ↦ max (w b) 1).HasFiniteMulSupport :=
    (FinitePlace.hasFiniteMulSupport hb0).max Function.hasFiniteMulSupport_one
  have hf3 : (fun w : FinitePlace K ↦ ⨆ i, w (c i)).HasFiniteMulSupport :=
    .iSup fun i ↦ FinitePlace.hasFiniteMulSupport (hc_each i)
  have hf4 : (fun w : FinitePlace K ↦ w (b ^ d₁)).HasFiniteMulSupport :=
    FinitePlace.hasFiniteMulSupport hb_d1
  have hnonarch_prod :
      (∏ᶠ w : FinitePlace K, w γK) * (∏ᶠ w : FinitePlace K, max (w b) 1) ^ m ≤
        (∏ᶠ w : FinitePlace K, ⨆ i, w (c i)) * ∏ᶠ w : FinitePlace K, w (b ^ d₁) := by
    classical
    let S : Finset (FinitePlace K) :=
      (hf1.toFinset ∪ hf2.toFinset) ∪ (hf3.toFinset ∪ hf4.toFinset)
    rw [finprod_eq_prod_of_mulSupport_subset _ (fun w hw ↦
        Finset.mem_union_left _ (Finset.mem_union_left _ (hf1.mem_toFinset.mpr hw))),
      finprod_eq_prod_of_mulSupport_subset _ (fun w hw ↦
        Finset.mem_union_left _ (Finset.mem_union_right _ (hf2.mem_toFinset.mpr hw))),
      finprod_eq_prod_of_mulSupport_subset _ (fun w hw ↦
        Finset.mem_union_right _ (Finset.mem_union_left _ (hf3.mem_toFinset.mpr hw))),
      finprod_eq_prod_of_mulSupport_subset _ (fun w hw ↦
        Finset.mem_union_right _ (Finset.mem_union_right _ (hf4.mem_toFinset.mpr hw))),
      ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀
      (fun w _ ↦ mul_nonneg (apply_nonneg w _) (pow_nonneg (by positivity) m))
      fun w _ ↦ hnonarch w
  have hnonarch_nonneg : 0 ≤ (∏ᶠ w : FinitePlace K, w γK) *
      (∏ᶠ w : FinitePlace K, max (w b) 1) ^ m :=
    mul_nonneg (finprod_nonneg fun w ↦ apply_nonneg w _)
      (pow_nonneg (finprod_nonneg fun _ ↦ by positivity) _)
  have harch_rhs_nonneg : 0 ≤ (k : ℝ) ^ D * (∏ v : InfinitePlace K, (⨆ i, v (c i)) ^ v.mult) *
      ∏ v : InfinitePlace K, v (b ^ d₁) ^ v.mult :=
    mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg k) D)
      (Finset.prod_nonneg fun v _ ↦ pow_nonneg (Real.iSup_nonneg_of_nonnegHomClass v c) _))
      (Finset.prod_nonneg fun v _ ↦ pow_nonneg (apply_nonneg v _) _)
  have hglobal := mul_le_mul harch_prod hnonarch_prod hnonarch_nonneg harch_rhs_nonneg
  have hglobal_lhs :
      ((∏ v : InfinitePlace K, v γK ^ v.mult) * (∏ v : InfinitePlace K, max (v b) 1 ^ v.mult) ^ m) *
        ((∏ᶠ w : FinitePlace K, w γK) * (∏ᶠ w : FinitePlace K, max (w b) 1) ^ m) =
      mulHeight₁ b ^ m := by
    calc _ = ((∏ v : InfinitePlace K, v γK ^ v.mult) * ∏ᶠ w : FinitePlace K, w γK) *
          (((∏ v : InfinitePlace K, max (v b) 1 ^ v.mult) *
            ∏ᶠ w : FinitePlace K, max (w b) 1) ^ m) := by
          rw [mul_pow]; ring
      _ = mulHeight₁ b ^ m := by
          rw [NumberField.prod_abs_eq_one hγK_ne, one_mul, ← NumberField.mulHeight₁_eq]
  have hglobal_rhs :
      ((k : ℝ) ^ D * (∏ v : InfinitePlace K, (⨆ i, v (c i)) ^ v.mult) *
        ∏ v : InfinitePlace K, v (b ^ d₁) ^ v.mult) *
        ((∏ᶠ w : FinitePlace K, ⨆ i, w (c i)) * ∏ᶠ w : FinitePlace K, w (b ^ d₁)) =
      (k : ℝ) ^ D * mulHeight c := by
    calc _ = (k : ℝ) ^ D *
          (((∏ v : InfinitePlace K, (⨆ i, v (c i)) ^ v.mult) *
            ∏ᶠ w : FinitePlace K, ⨆ i, w (c i)) *
          ((∏ v : InfinitePlace K, v (b ^ d₁) ^ v.mult) *
            ∏ᶠ w : FinitePlace K, w (b ^ d₁))) := by ring
      _ = (k : ℝ) ^ D * mulHeight c := by
          rw [NumberField.prod_abs_eq_one hb_d1, mul_one, ← NumberField.mulHeight_eq hc0]
  rw [hglobal_lhs, hglobal_rhs] at hglobal
  -- Convert relative heights in `K` to absolute heights in `F`.
  have hb_abs : absMulHeight₁ β ^ D = mulHeight₁ b := by
    rw [← hb_map, absMulHeight₁_map, absMulHeight₁_eq_rpow,
      Real.rpow_inv_natCast_pow (mulHeight₁_nonneg b) hD_pos.ne']
  have hc_abs : f.absProjectiveHeight ^ D = mulHeight c := by
    have hcomp_c : (fun n : f.coeff.support ↦ f.coeff n.val) = algebraMap K F ∘ c :=
      funext fun n ↦ (hc_map n).symm
    rw [absProjectiveHeight_def, hcomp_c, TauCeti.absoluteProjectiveTupleHeight_comp,
      TauCeti.absoluteProjectiveTupleHeight_eq,
      Real.rpow_inv_natCast_pow (mulHeight_pos c).le hD_pos.ne']
  have hpowD : (absMulHeight₁ β ^ m) ^ D ≤ ((k : ℝ) * f.absProjectiveHeight) ^ D := by
    rw [pow_right_comm, hb_abs, mul_pow, hc_abs]
    exact hglobal
  have hle : absMulHeight₁ β ^ (d₁ - d₀) ≤ (k : ℝ) * f.absProjectiveHeight := by
    rw [← hm_cast, zpow_natCast]
    exact (pow_le_pow_iff_left₀ (pow_nonneg (zero_le_one.trans (one_le_absMulHeight₁ β)) m)
      (mul_nonneg (Nat.cast_nonneg k) (absProjectiveHeight_pos f).le) hD_pos.ne').mp hpowD
  exact hgap.not_ge hle

/-- **Lenstra's Laurent polynomial gap theorem (logarithmic form).**
Let `β` be a nonzero `ℚ`-algebraic element of infinite multiplicative order in a characteristic-zero
field `F` (so `1 < NumberField.absMulHeight₁ β` and `0 < Real.log (NumberField.absMulHeight₁ β)`),
and suppose `f = g + h` in `F[T;T⁻¹]` has `ℚ`-algebraic coefficients, at most `k + 1` nonzero terms
with `1 ≤ k`, `g` supported on `≤ d₀`, and `h` supported on `≥ d₁` with `d₀ < d₁`. If
`(Real.log k + Real.log f.absProjectiveHeight) / Real.log (NumberField.absMulHeight₁ β) < d₁ - d₀`
and `f.evalField β = 0`, then `g.evalField β = 0` and `h.evalField β = 0`. -/
theorem evalField_eq_zero_of_gap {F : Type*} [Field F] [CharZero F] {β : F}
    (hβ_alg : IsAlgebraic ℚ β) (hβ_ne : β ≠ 0) (hβ_fin : ¬IsOfFinOrder β)
    {f g h : F[T;T⁻¹]} (hf_eq : f = g + h)
    (hf_alg : ∀ n ∈ f.coeff.support, IsAlgebraic ℚ (f.coeff n)) {d₀ d₁ : ℤ} (hd : d₀ < d₁)
    (hg_supp : ∀ n ∈ g.coeff.support, n ≤ d₀) (hh_supp : ∀ n ∈ h.coeff.support, d₁ ≤ n)
    {k : ℕ} (hk : 1 ≤ k) (hcard : f.coeff.support.card ≤ k + 1)
    (hgap : (Real.log k + Real.log f.absProjectiveHeight) /
      Real.log (NumberField.absMulHeight₁ β) < (d₁ - d₀ : ℤ))
    (hf_eval : f.evalField β = 0) :
    g.evalField β = 0 ∧ h.evalField β = 0 := by
  have hH_gt : 1 < absMulHeight₁ β := one_lt_absMulHeight₁ hβ_alg.isIntegral hβ_ne hβ_fin
  have hlog_pos : 0 < Real.log (absMulHeight₁ β) := Real.log_pos hH_gt
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hgap_log : Real.log ((k : ℝ) * f.absProjectiveHeight) <
      Real.log (absMulHeight₁ β ^ (d₁ - d₀)) := by
    rw [Real.log_mul hk_pos.ne' (absProjectiveHeight_pos f).ne', Real.log_zpow]
    exact (div_lt_iff₀ hlog_pos).mp hgap
  have hgap_mul : (k : ℝ) * f.absProjectiveHeight < absMulHeight₁ β ^ (d₁ - d₀) :=
    (Real.log_lt_log_iff (mul_pos hk_pos (absProjectiveHeight_pos f))
      (zpow_pos (zero_lt_one.trans hH_gt) _)).mp hgap_log
  exact evalField_eq_zero_of_gap_mul hβ_alg hβ_ne hf_eq hf_alg hd hg_supp hh_supp hcard
    hgap_mul hf_eval

/-- **Root-of-unity sharpness for Lenstra's gap theorem.**
At `β = -1 ∈ ℚ` (which has finite multiplicative order `2`), for every `m : ℕ` the decomposition
`f = 1 + T (2 * m + 1)` has `k = 1` (`f.coeff.support.card = 2`), projective Weil height `1`,
arbitrarily large exponent gap `(2 * m + 1) - 0`, and `f.evalField (-1) = 0`, yet its low- and
high-degree parts evaluate to `1 ≠ 0` and `-1 ≠ 0`. -/
theorem exists_isOfFinOrder_evalField_eq_zero_ne_zero (m : ℕ) :
    let β : ℚ := -1
    let g : ℚ[T;T⁻¹] := 1
    let h : ℚ[T;T⁻¹] := T (2 * (m : ℤ) + 1)
    let f : ℚ[T;T⁻¹] := g + h
    IsOfFinOrder β ∧
      (∀ n ∈ g.coeff.support, n ≤ 0) ∧
      (∀ n ∈ h.coeff.support, 2 * (m : ℤ) + 1 ≤ n) ∧
      f.coeff.support.card = 2 ∧
      f.absProjectiveHeight = 1 ∧
      f.evalField β = 0 ∧
      g.evalField β ≠ 0 ∧
      h.evalField β ≠ 0 := by
  dsimp only
  have hfin : IsOfFinOrder (-1 : ℚ) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, by norm_num⟩
  have hg_supp_eq : (1 : ℚ[T;T⁻¹]).coeff.support = {0} := by
    rw [← T_zero (R := ℚ), ← one_mul (T 0), ← map_one C]
    exact support_coeff_C_mul_T_of_ne_zero one_ne_zero 0
  have hh_supp_eq : (T (2 * (m : ℤ) + 1) : ℚ[T;T⁻¹]).coeff.support = {2 * (m : ℤ) + 1} := by
    rw [← one_mul (T _), ← map_one C]
    exact support_coeff_C_mul_T_of_ne_zero one_ne_zero _
  have h0_ne : (0 : ℤ) ≠ 2 * (m : ℤ) + 1 := by omega
  have hdisj : Disjoint (1 : ℚ[T;T⁻¹]).coeff.support
      (T (2 * (m : ℤ) + 1) : ℚ[T;T⁻¹]).coeff.support := by
    rw [hg_supp_eq, hh_supp_eq]
    exact Finset.disjoint_singleton.mpr h0_ne
  have hf_supp : ((1 : ℚ[T;T⁻¹]) + T (2 * (m : ℤ) + 1)).coeff.support = {0, 2 * (m : ℤ) + 1} := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.support_add_eq hdisj, hg_supp_eq, hh_supp_eq]
    rfl
  have hf_height : ((1 : ℚ[T;T⁻¹]) + T (2 * (m : ℤ) + 1)).absProjectiveHeight = 1 := by
    rw [absProjectiveHeight_def]
    refine TauCeti.absoluteProjectiveTupleHeight_eq_one_of_forall_eq_zero_or_isOfFinOrder fun n ↦ ?_
    right
    have hn_mem : n.val ∈ ({0, 2 * (m : ℤ) + 1} : Finset ℤ) := hf_supp ▸ n.property
    have hn : n.val = 0 ∨ n.val = 2 * (m : ℤ) + 1 := by simpa using hn_mem
    have hcoeff (x : ℤ) (hx : x = 0 ∨ x = 2 * (m : ℤ) + 1) :
        ((1 : ℚ[T;T⁻¹]) + T (2 * (m : ℤ) + 1)).coeff x = 1 := by
      rw [AddMonoidAlgebra.coeff_add, add_apply]
      change (Finsupp.single (0 : ℤ) (1 : ℚ)) x +
        (Finsupp.single (2 * (m : ℤ) + 1) (1 : ℚ)) x = 1
      rcases hx with rfl | rfl <;>
        simp [h0_ne, h0_ne.symm]
    rw [hcoeff n.val hn]
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1, one_pos, one_pow 1⟩
  have hh_eval : (T (2 * (m : ℤ) + 1) : ℚ[T;T⁻¹]).evalField (-1) = -1 := by
    rw [evalField_T, zpow_add₀ (by norm_num), zpow_one,
      show (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      Even.neg_one_pow ⟨m, by ring⟩, one_mul]
  refine ⟨hfin, ?_, ?_, ?_, hf_height, ?_, ?_, ?_⟩
  · intro n hn; rw [hg_supp_eq, Finset.mem_singleton] at hn; omega
  · intro n hn; rw [hh_supp_eq, Finset.mem_singleton] at hn; omega
  · rw [hf_supp, Finset.card_pair h0_ne]
  · rw [evalField_add, evalField_one, hh_eval, add_neg_cancel]
  · rw [evalField_one]; exact one_ne_zero
  · rw [hh_eval]; norm_num

/-- **Threshold sharpness for Lenstra's gap theorem.**
At `β = 2 ∈ ℚ` (which has infinite multiplicative order and `NumberField.absMulHeight₁ 2 = 2`),
the Laurent polynomial `f = C 2 - T 1` (`g = C 2`, `h = -T 1`, `d₀ = 0`, `d₁ = 1`, `k = 1`) has
`f.coeff.support.card = 2` and `f.absProjectiveHeight = 2`, achieving equality
`(1 : ℝ) * f.absProjectiveHeight = NumberField.absMulHeight₁ β ^ (1 - 0)` in the gap bound while
`f.evalField 2 = 0`, `g.evalField 2 = 2 ≠ 0`, and `h.evalField 2 = -2 ≠ 0`. -/
theorem exists_gap_eq_evalField_eq_zero_ne_zero :
    let β : ℚ := 2
    let g : ℚ[T;T⁻¹] := C 2
    let h : ℚ[T;T⁻¹] := -T 1
    let f : ℚ[T;T⁻¹] := g + h
    ¬IsOfFinOrder β ∧
      (∀ n ∈ g.coeff.support, n ≤ 0) ∧
      (∀ n ∈ h.coeff.support, 1 ≤ n) ∧
      f.coeff.support.card = 2 ∧
      f.absProjectiveHeight = 2 ∧
      NumberField.absMulHeight₁ β = 2 ∧
      (1 : ℝ) * f.absProjectiveHeight = NumberField.absMulHeight₁ β ^ ((1 : ℤ) - 0) ∧
      (Real.log (1 : ℕ) + Real.log f.absProjectiveHeight) /
        Real.log (NumberField.absMulHeight₁ β) = ((1 : ℤ) - 0 : ℤ) ∧
      f.evalField β = 0 ∧
      g.evalField β ≠ 0 ∧
      h.evalField β ≠ 0 := by
  dsimp only
  have hfin : ¬IsOfFinOrder (2 : ℚ) := by
    rw [isOfFinOrder_iff_pow_eq_one]
    rintro ⟨n, hn, hpow⟩
    exact (one_lt_pow₀ (by norm_num : (1 : ℚ) < 2) hn.ne').ne' hpow
  have hg_supp_eq : (C (2 : ℚ)).coeff.support = {0} := by
    rw [← mul_one (C (2 : ℚ)), ← T_zero]
    exact support_coeff_C_mul_T_of_ne_zero (by norm_num) 0
  have hh_supp_eq : (-T 1 : ℚ[T;T⁻¹]).coeff.support = {1} := by
    have hnegT : (-T 1 : ℚ[T;T⁻¹]) = C (-1 : ℚ) * T 1 := by simp
    rw [hnegT]
    exact support_coeff_C_mul_T_of_ne_zero (by norm_num) 1
  have hdisj : Disjoint (C (2 : ℚ)).coeff.support (-T 1 : ℚ[T;T⁻¹]).coeff.support := by
    rw [hg_supp_eq, hh_supp_eq]; decide
  have hf_supp : (C (2 : ℚ) + -T 1).coeff.support = {0, 1} := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.support_add_eq hdisj, hg_supp_eq, hh_supp_eq]
    rfl
  have hf_height : (C (2 : ℚ) + -T 1).absProjectiveHeight = 2 := by
    let e : Fin 2 ≃ (C (2 : ℚ) + -T 1).coeff.support :=
      { toFun := fun i ↦
          if i = 0 then ⟨0, hf_supp ▸ by simp⟩ else ⟨1, hf_supp ▸ by simp⟩
        invFun := fun n ↦ if n.val = 0 then 0 else 1
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun n ↦ by
          have hn_mem : n.val ∈ ({0, 1} : Finset ℤ) := hf_supp ▸ n.property
          have hn : n.val = 0 ∨ n.val = 1 := by simpa using hn_mem
          rcases hn with h0 | h1
          · apply Subtype.ext; simp [h0]
          · apply Subtype.ext; simp [h1] }
    have hcomp : ((fun n : (C (2 : ℚ) + -T 1).coeff.support ↦ (C (2 : ℚ) + -T 1).coeff n.val) ∘ e) =
        ((↑) : ℤ → ℚ) ∘ ![(2 : ℤ), -1] := by
      ext i
      fin_cases i
      · change (C (2 : ℚ) + -T 1).coeff 0 = 2
        simp
      · change (C (2 : ℚ) + -T 1).coeff 1 = -1
        simp
    rw [absProjectiveHeight_def, ← TauCeti.absoluteProjectiveTupleHeight_comp_equiv e, hcomp,
      TauCeti.absoluteProjectiveTupleHeight_eq, Module.finrank_self,
      Rat.mulHeight_eq_max_abs_of_gcd_eq_one (by decide),
      le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> simp) (Finite.le_ciSup_of_le 0 le_rfl)]
    norm_num
  have hβ_height : NumberField.absMulHeight₁ (2 : ℚ) = 2 := by
    exact_mod_cast NumberField.absMulHeight₁_natCast (F := ℚ) 2
  refine ⟨hfin, ?_, ?_, ?_, hf_height, hβ_height, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn; rw [hg_supp_eq, Finset.mem_singleton] at hn; omega
  · intro n hn; rw [hh_supp_eq, Finset.mem_singleton] at hn; omega
  · rw [hf_supp]; decide
  · rw [hf_height, hβ_height]; norm_num
  · rw [hf_height, hβ_height]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    simp [hlog2]
  · simp
  · simp
  · simp

end GapTheorem

end LaurentPolynomial

namespace Polynomial

/-! ### Integer polynomial coefficient length and Waldschmidt's Liouville lower bound -/

section LiouvilleLowerBound

/-- The **coefficient `ℓ¹`-length** of an integer polynomial `f : ℤ[X]`, defined as the natural
number sum `∑ i ∈ f.support, (f.coeff i).natAbs`. -/
def l1Length (f : ℤ[X]) : ℕ :=
  ∑ i ∈ f.support, (f.coeff i).natAbs

/-- Unfolding formula for `Polynomial.l1Length`. -/
theorem l1Length_def (f : ℤ[X]) :
    f.l1Length = ∑ i ∈ f.support, (f.coeff i).natAbs := by
  rfl

/-- Sum formula for `Polynomial.l1Length` over any finite superset of `f.support`. -/
theorem l1Length_eq_sum_of_support_subset (f : ℤ[X]) {s : Finset ℕ} (hs : f.support ⊆ s) :
    f.l1Length = ∑ i ∈ s, (f.coeff i).natAbs := by
  rw [l1Length_def]
  exact Finset.sum_subset hs fun i _ hi ↦ by rw [notMem_support_iff.mp hi, Int.natAbs_zero]

@[simp, grind =]
theorem l1Length_zero : (0 : ℤ[X]).l1Length = 0 := by
  simp [l1Length_def]

@[grind =]
theorem l1Length_C (a : ℤ) : (C a).l1Length = a.natAbs := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [l1Length_def, support_C ha, Finset.sum_singleton, coeff_C_zero]

@[simp, grind =]
theorem l1Length_intCast (a : ℤ) : (a : ℤ[X]).l1Length = a.natAbs := by
  rw [← C_eq_intCast, l1Length_C, Int.cast_id]

@[simp, grind =]
theorem l1Length_monomial (n : ℕ) (a : ℤ) : (monomial n a).l1Length = a.natAbs := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [l1Length_def, support_monomial n ha, Finset.sum_singleton, coeff_monomial_same]

@[simp, grind =]
theorem l1Length_one : (1 : ℤ[X]).l1Length = 1 := by
  rw [← C_1, l1Length_C, Int.natAbs_one]

@[simp, grind =]
theorem l1Length_X : (X : ℤ[X]).l1Length = 1 := by
  rw [← monomial_one_one_eq_X, l1Length_monomial, Int.natAbs_one]

@[simp, grind =]
theorem l1Length_X_pow (n : ℕ) : (X ^ n : ℤ[X]).l1Length = 1 := by
  rw [← monomial_one_right_eq_X_pow, l1Length_monomial, Int.natAbs_one]

@[simp, grind =]
theorem l1Length_neg (f : ℤ[X]) : (-f).l1Length = f.l1Length := by
  simp [l1Length_def]

@[simp]
theorem l1Length_eq_zero_iff (f : ℤ[X]) : f.l1Length = 0 ↔ f = 0 := by
  rw [l1Length_def, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    ext i
    by_cases hi : i ∈ f.support
    · exact Int.natAbs_eq_zero.mp (h i hi)
    · exact notMem_support_iff.mp hi
  · rintro rfl i hi
    simp at hi

/-- Every nonzero integer polynomial has strictly positive coefficient length. -/
theorem l1Length_pos_of_ne_zero {f : ℤ[X]} (hf : f ≠ 0) : 0 < f.l1Length :=
  Nat.pos_of_ne_zero (mt f.l1Length_eq_zero_iff.mp hf)

/-- Every nonzero integer polynomial has coefficient length at least `1`. -/
theorem one_le_l1Length_of_ne_zero {f : ℤ[X]} (hf : f ≠ 0) : 1 ≤ f.l1Length :=
  l1Length_pos_of_ne_zero hf

/-- Over `ℝ`, `f.l1Length` is the sum of the real absolute values of the nonzero coefficients of
`f`. -/
theorem cast_l1Length (f : ℤ[X]) :
    (f.l1Length : ℝ) = ∑ i ∈ f.support, |(f.coeff i : ℝ)| := by
  rw [l1Length_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

/-- Mapping an integer polynomial into `ℂ` turns `Polynomial.l1Length` into `Polynomial.l1Norm`. -/
theorem l1Norm_map_intCast_complex (f : ℤ[X]) :
    (f.map (Int.castRingHom ℂ)).l1Norm = (f.l1Length : ℝ) := by
  rw [l1Norm_eq_sum_of_support_subset _ (support_map_subset _ f), cast_l1Length]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_map, eq_intCast, Complex.norm_intCast]

/-- **Waldschmidt's polynomial evaluation Liouville lower bound.**
For any `ℚ`-algebraic complex number `β : ℂ` of degree `D = (minpoly ℚ β).natDegree`, any degree
bound `d : ℕ`, and any integer polynomial `f : ℤ[X]` with `f.natDegree ≤ d` and
`Polynomial.aeval β f ≠ 0`,
`max ‖β‖ 1 ^ d / ((absMulHeight₁ β ^ D) ^ d * (f.l1Length : ℝ) ^ (D - 1)) ≤ ‖aeval β f‖`. -/
theorem norm_aeval_ge_of_ne_zero {β : ℂ} (hβ : IsAlgebraic ℚ β) {d : ℕ} {f : ℤ[X]}
    (hd : f.natDegree ≤ d) (hne : Polynomial.aeval β f ≠ 0) :
    max ‖β‖ 1 ^ d /
        ((NumberField.absMulHeight₁ β ^ (minpoly ℚ β).natDegree) ^ d *
          (f.l1Length : ℝ) ^ ((minpoly ℚ β).natDegree - 1)) ≤
      ‖Polynomial.aeval β f‖ := by
  classical
  have hf_ne : f ≠ 0 := by rintro rfl; exact hne (map_zero _)
  have hL_pos : (0 : ℝ) < f.l1Length := by exact_mod_cast l1Length_pos_of_ne_zero hf_ne
  have hβ_int : IsIntegral ℚ β := hβ.isIntegral
  let K : IntermediateField ℚ ℂ := ℚ⟮β⟯
  have : FiniteDimensional ℚ K := adjoin.finiteDimensional hβ_int
  have : NumberField K := {}
  set D := (minpoly ℚ β).natDegree
  have hD_finrank : finrank ℚ K = D := adjoin.finrank hβ_int
  have hD_pos : 0 < D := hD_finrank ▸ finrank_pos
  set b : K := AdjoinSimple.gen ℚ β
  have hb_coe : algebraMap K ℂ b = β := AdjoinSimple.algebraMap_gen ℚ β
  set y : K := Polynomial.aeval b f
  have hφ_aeval (φ : K →+* ℂ) : φ y = (f.map (Int.castRingHom ℂ)).eval (φ b) := by
    dsimp only [y]
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval_map,
      RingHom.ext_int (φ.comp (algebraMap ℤ K)) (Int.castRingHom ℂ)]
  have hy_coe : algebraMap K ℂ y = Polynomial.aeval β f := by
    rw [hφ_aeval (algebraMap K ℂ), hb_coe, Polynomial.eval_map, Polynomial.aeval_def,
      RingHom.ext_int (Int.castRingHom ℂ) (algebraMap ℤ ℂ)]
  have hy_ne : y ≠ 0 := by
    rintro hy0
    exact hne (by rw [← hy_coe, hy0, map_zero])
  -- Archimedean bound at every infinite place `v` of `K`.
  have harch (v : InfinitePlace K) : v y ≤ (f.l1Length : ℝ) * max (v b) 1 ^ d := by
    rw [← v.norm_embedding_eq y, ← v.norm_embedding_eq b, hφ_aeval v.embedding]
    calc ‖(f.map (Int.castRingHom ℂ)).eval (v.embedding b)‖
        ≤ (f.map (Int.castRingHom ℂ)).l1Norm *
            max 1 ‖v.embedding b‖ ^ (f.map (Int.castRingHom ℂ)).natDegree :=
          norm_eval_le_l1Norm_mul _ _
      _ ≤ (f.l1Length : ℝ) * max ‖v.embedding b‖ 1 ^ d := by
          rw [l1Norm_map_intCast_complex, max_comm]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (le_max_right _ _) (natDegree_map_le.trans hd)) hL_pos.le
  -- Nonarchimedean bound at every finite place `w` of `K`.
  have hnonarch (w : FinitePlace K) : w y ≤ max (w b) 1 ^ d := by
    have hy_sum : y = ∑ i ∈ f.support, (f.coeff i : K) * b ^ i := by
      dsimp only [y]
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [eq_intCast]
    rw [hy_sum]
    refine LaurentPolynomial.nonarch_sum_le w (map_zero w) w.add_le _ _ (by positivity)
      fun i hi ↦ ?_
    have hw_int : w (f.coeff i : K) ≤ 1 := by
      rw [show (f.coeff i : K) = ((f.coeff i : 𝓞 K) : K) by simp,
        ← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one K w.maximalIdeal (f.coeff i : 𝓞 K)
    have hw_pow : w (b ^ i) ≤ max (w b) 1 ^ d := by
      rw [map_pow]
      exact (pow_le_pow_left₀ (apply_nonneg w b) (le_max_left _ _) i).trans
        (pow_le_pow_right₀ (le_max_right _ _) ((le_natDegree_of_mem_supp i hi).trans hd))
    rw [map_mul]
    exact (mul_le_mul hw_int hw_pow (apply_nonneg w _) zero_le_one).trans_eq (one_mul _)
  -- Isolate one copy of `v₀ y = ‖aeval β f‖` at the canonical infinite place `v₀`.
  let v₀ : InfinitePlace K := InfinitePlace.mk (algebraMap K ℂ)
  have hv₀_y : v₀ y = ‖Polynomial.aeval β f‖ := by simp [v₀, hy_coe]
  have hv₀_b : v₀ b = ‖β‖ := by simp [v₀, hb_coe]
  have hv₀_mult : 1 ≤ v₀.mult := Nat.one_le_iff_ne_zero.mpr v₀.mult_ne_zero
  have hmult_sum : (v₀.mult - 1) + ∑ v ∈ (Finset.univ : Finset (InfinitePlace K)).erase v₀,
      v.mult = D - 1 := by
    have htot : v₀.mult + ∑ v ∈ (Finset.univ : Finset (InfinitePlace K)).erase v₀, v.mult = D := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ v₀), InfinitePlace.sum_mult_eq, hD_finrank]
    omega
  have hv₀_factor :
      max (v₀ b) 1 ^ d * v₀ y ^ (v₀.mult - 1) ≤
        (f.l1Length : ℝ) ^ (v₀.mult - 1) * (max (v₀ b) 1 ^ v₀.mult) ^ d := by
    calc max (v₀ b) 1 ^ d * v₀ y ^ (v₀.mult - 1)
        ≤ max (v₀ b) 1 ^ d * ((f.l1Length : ℝ) * max (v₀ b) 1 ^ d) ^ (v₀.mult - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (apply_nonneg v₀ y) (harch v₀) _)
            (by positivity)
      _ = (f.l1Length : ℝ) ^ (v₀.mult - 1) * (max (v₀ b) 1 ^ d *
            (max (v₀ b) 1 ^ d) ^ (v₀.mult - 1)) := by
          rw [mul_pow]; ring
      _ = (f.l1Length : ℝ) ^ (v₀.mult - 1) * (max (v₀ b) 1 ^ v₀.mult) ^ d := by
          rw [mul_pow_sub_one v₀.mult_ne_zero, pow_right_comm]
  have herase_prod :
      ∏ v ∈ (Finset.univ : Finset (InfinitePlace K)).erase v₀, v y ^ v.mult ≤
        (f.l1Length : ℝ) ^ (∑ v ∈ (Finset.univ : Finset (InfinitePlace K)).erase v₀, v.mult) *
          (∏ v ∈ (Finset.univ : Finset (InfinitePlace K)).erase v₀, max (v b) 1 ^ v.mult) ^ d := by
    calc ∏ v ∈ (Finset.univ : Finset (InfinitePlace K)).erase v₀, v y ^ v.mult
        ≤ ∏ v ∈ (Finset.univ : Finset (InfinitePlace K)).erase v₀,
            ((f.l1Length : ℝ) * max (v b) 1 ^ d) ^ v.mult :=
          Finset.prod_le_prod₀ (fun v _ ↦ pow_nonneg (apply_nonneg v y) _)
            fun v _ ↦ pow_le_pow_left₀ (apply_nonneg v y) (harch v) _
      _ = (f.l1Length : ℝ) ^ (∑ v ∈ (Finset.univ : Finset (InfinitePlace K)).erase v₀, v.mult) *
            (∏ v ∈ (Finset.univ : Finset (InfinitePlace K)).erase v₀,
              max (v b) 1 ^ v.mult) ^ d := by
          rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun v _ ↦ by rw [mul_pow, pow_right_comm]
  have harch_prod :
      max (v₀ b) 1 ^ d * (∏ v : InfinitePlace K, v y ^ v.mult) ≤
        v₀ y * ((f.l1Length : ℝ) ^ (D - 1) *
          (∏ v : InfinitePlace K, max (v b) 1 ^ v.mult) ^ d) := by
    have hsplit_y : ∏ v : InfinitePlace K, v y ^ v.mult =
        v₀ y * (v₀ y ^ (v₀.mult - 1) *
          ∏ v ∈ (Finset.univ : Finset (InfinitePlace K)).erase v₀, v y ^ v.mult) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀), ← mul_assoc,
        mul_pow_sub_one v₀.mult_ne_zero]
    have hsplit_b : ∏ v : InfinitePlace K, max (v b) 1 ^ v.mult =
        max (v₀ b) 1 ^ v₀.mult *
          ∏ v ∈ (Finset.univ : Finset (InfinitePlace K)).erase v₀, max (v b) 1 ^ v.mult :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀)).symm
    have hcomb := mul_le_mul hv₀_factor herase_prod
      (Finset.prod_nonneg fun v _ ↦ pow_nonneg (apply_nonneg v y) _) (by positivity)
    calc max (v₀ b) 1 ^ d * (∏ v : InfinitePlace K, v y ^ v.mult)
        = v₀ y * ((max (v₀ b) 1 ^ d * v₀ y ^ (v₀.mult - 1)) *
            ∏ v ∈ (Finset.univ : Finset (InfinitePlace K)).erase v₀, v y ^ v.mult) := by
          rw [hsplit_y]; ring
      _ ≤ v₀ y * (((f.l1Length : ℝ) ^ (v₀.mult - 1) * (max (v₀ b) 1 ^ v₀.mult) ^ d) *
            ((f.l1Length : ℝ) ^ (∑ v ∈ (Finset.univ : Finset (InfinitePlace K)).erase v₀, v.mult) *
              (∏ v ∈ (Finset.univ : Finset (InfinitePlace K)).erase v₀,
                max (v b) 1 ^ v.mult) ^ d)) :=
          mul_le_mul_of_nonneg_left hcomb (apply_nonneg v₀ y)
      _ = v₀ y * ((f.l1Length : ℝ) ^ (D - 1) *
            (∏ v : InfinitePlace K, max (v b) 1 ^ v.mult) ^ d) := by
          rw [hsplit_b, mul_pow]
          have hpowL : (f.l1Length : ℝ) ^ (v₀.mult - 1) *
              (f.l1Length : ℝ) ^ (∑ v ∈ (Finset.univ : Finset (InfinitePlace K)).erase v₀, v.mult) =
              (f.l1Length : ℝ) ^ (D - 1) := by
            rw [← pow_add, hmult_sum]
          calc _ = v₀ y * (((f.l1Length : ℝ) ^ (v₀.mult - 1) *
                (f.l1Length : ℝ) ^
                  (∑ v ∈ (Finset.univ : Finset (InfinitePlace K)).erase v₀, v.mult)) *
                ((max (v₀ b) 1 ^ v₀.mult) ^ d *
                  (∏ v ∈ (Finset.univ : Finset (InfinitePlace K)).erase v₀,
                    max (v b) 1 ^ v.mult) ^ d)) := by ring
            _ = _ := by rw [hpowL]
  have hf_y : (fun w : FinitePlace K ↦ w y).HasFiniteMulSupport :=
    FinitePlace.hasFiniteMulSupport hy_ne
  have hf_b : (fun w : FinitePlace K ↦ max (w b) 1).HasFiniteMulSupport := by
    rcases eq_or_ne b 0 with hb0 | hb0
    · simp [hb0, Function.HasFiniteMulSupport]
    · exact (FinitePlace.hasFiniteMulSupport hb0).max Function.hasFiniteMulSupport_one
  have hnonarch_prod :
      ∏ᶠ w : FinitePlace K, w y ≤ (∏ᶠ w : FinitePlace K, max (w b) 1) ^ d := by
    let S : Finset (FinitePlace K) := hf_y.toFinset ∪ hf_b.toFinset
    rw [finprod_eq_prod_of_mulSupport_subset _
        (fun w hw ↦ Finset.mem_union_left _ (hf_y.mem_toFinset.mpr hw)),
      finprod_eq_prod_of_mulSupport_subset _
        (fun w hw ↦ Finset.mem_union_right _ (hf_b.mem_toFinset.mpr hw)),
      ← Finset.prod_pow]
    exact Finset.prod_le_prod₀ (fun w _ ↦ apply_nonneg w y) fun w _ ↦ hnonarch w
  have hglobal := mul_le_mul harch_prod hnonarch_prod
    (finprod_nonneg fun w ↦ apply_nonneg w y)
    (mul_nonneg (apply_nonneg v₀ y) (mul_nonneg (by positivity)
      (pow_nonneg (Finset.prod_nonneg fun v _ ↦ pow_nonneg (by positivity) _) _)))
  have hglobal_lhs :
      (max (v₀ b) 1 ^ d * ∏ v : InfinitePlace K, v y ^ v.mult) * ∏ᶠ w : FinitePlace K, w y =
        max ‖β‖ 1 ^ d := by
    rw [mul_assoc, NumberField.prod_abs_eq_one hy_ne, mul_one, hv₀_b]
  have hglobal_rhs :
      (v₀ y * ((f.l1Length : ℝ) ^ (D - 1) * (∏ v : InfinitePlace K, max (v b) 1 ^ v.mult) ^ d)) *
        (∏ᶠ w : FinitePlace K, max (w b) 1) ^ d =
      ‖Polynomial.aeval β f‖ * (mulHeight₁ b ^ d * (f.l1Length : ℝ) ^ (D - 1)) := by
    calc _ = v₀ y * ((((∏ v : InfinitePlace K, max (v b) 1 ^ v.mult) *
          ∏ᶠ w : FinitePlace K, max (w b) 1) ^ d) * (f.l1Length : ℝ) ^ (D - 1)) := by
          rw [mul_pow]; ring
      _ = ‖Polynomial.aeval β f‖ * (mulHeight₁ b ^ d * (f.l1Length : ℝ) ^ (D - 1)) := by
          rw [hv₀_y, ← NumberField.mulHeight₁_eq]
  rw [hglobal_lhs, hglobal_rhs] at hglobal
  have hb_abs : absMulHeight₁ β ^ D = mulHeight₁ b := by
    rw [← hb_coe, absMulHeight₁_map, absMulHeight₁_eq_rpow, hD_finrank,
      Real.rpow_inv_natCast_pow (mulHeight₁_nonneg b) hD_pos.ne']
  rw [← hb_abs] at hglobal
  have hdenom_pos : 0 < (absMulHeight₁ β ^ D) ^ d * (f.l1Length : ℝ) ^ (D - 1) :=
    mul_pos (pow_pos (pow_pos (zero_lt_one.trans_le (one_le_absMulHeight₁ β)) D) d)
      (pow_pos hL_pos _)
  exact (div_le_iff₀ hdenom_pos).mpr (by linarith)

/-- **Strict Mahler-power Liouville lower bound outside the unit disk.**
When `1 < ‖β‖` and `1 ≤ d`, any integer polynomial `f : ℤ[X]` with `f.natDegree ≤ d` and
`Polynomial.aeval β f ≠ 0` satisfies the strict inequality
`1 / ((NumberField.absMulHeight₁ β ^ D) ^ d * (f.l1Length : ℝ) ^ D) < ‖Polynomial.aeval β f‖`,
where `D = (minpoly ℚ β).natDegree`. -/
theorem norm_aeval_gt_inv_mahler_pow_of_one_lt_norm {β : ℂ} (hβ : IsAlgebraic ℚ β)
    (hβ_norm : 1 < ‖β‖) {d : ℕ} (hd1 : 1 ≤ d) {f : ℤ[X]} (hd : f.natDegree ≤ d)
    (hne : Polynomial.aeval β f ≠ 0) :
    1 / ((NumberField.absMulHeight₁ β ^ (minpoly ℚ β).natDegree) ^ d *
        (f.l1Length : ℝ) ^ (minpoly ℚ β).natDegree) <
      ‖Polynomial.aeval β f‖ := by
  set D := (minpoly ℚ β).natDegree
  have hf_ne : f ≠ 0 := by rintro rfl; exact hne (map_zero _)
  have hL1 : (1 : ℝ) ≤ f.l1Length := by exact_mod_cast one_le_l1Length_of_ne_zero hf_ne
  have hL_pos : (0 : ℝ) < f.l1Length := zero_lt_one.trans_le hL1
  have hHD_pos : 0 < (NumberField.absMulHeight₁ β ^ D) ^ d :=
    pow_pos (pow_pos (zero_lt_one.trans_le (one_le_absMulHeight₁ β)) D) d
  have hmax_gt : 1 < max ‖β‖ 1 ^ d := by
    rw [max_eq_left hβ_norm.le]
    exact one_lt_pow₀ hβ_norm (Nat.one_le_iff_ne_zero.mp hd1)
  have hpow_le : (f.l1Length : ℝ) ^ (D - 1) ≤ (f.l1Length : ℝ) ^ D :=
    pow_le_pow_right₀ hL1 (Nat.sub_le D 1)
  calc 1 / ((NumberField.absMulHeight₁ β ^ D) ^ d * (f.l1Length : ℝ) ^ D)
      ≤ 1 / ((NumberField.absMulHeight₁ β ^ D) ^ d * (f.l1Length : ℝ) ^ (D - 1)) :=
        one_div_le_one_div_of_le (mul_pos hHD_pos (pow_pos hL_pos _))
          (mul_le_mul_of_nonneg_left hpow_le hHD_pos.le)
    _ < max ‖β‖ 1 ^ d / ((NumberField.absMulHeight₁ β ^ D) ^ d * (f.l1Length : ℝ) ^ (D - 1)) :=
        div_lt_div_of_pos_right hmax_gt (mul_pos hHD_pos (pow_pos hL_pos _))
    _ ≤ ‖Polynomial.aeval β f‖ := norm_aeval_ge_of_ne_zero hβ hd hne

end LiouvilleLowerBound

/-! ### Fixed-height `absMulHeight₁ = 4` algebraic family and failure of height-only constants -/

section FixedHeightFourFamily

/-- The monic integer trinomial `Q_n(Y) = Y ^ n - 2 ^ (n - 2) * Y + 1 : ℤ[X]`, whose positive real
root near `2 ^ (-(n - 2))` yields an algebraic number `β_n = α_n / 4` of constant absolute Weil
height `4` and arbitrarily small norm. -/
noncomputable def fixedHeightFourPoly (n : ℕ) : ℤ[X] :=
  X ^ n - C ((2 : ℤ) ^ (n - 2)) * X + 1

/-- Unfolding formula for `Polynomial.fixedHeightFourPoly`. -/
theorem fixedHeightFourPoly_def (n : ℕ) :
    fixedHeightFourPoly n = X ^ n - C ((2 : ℤ) ^ (n - 2)) * X + 1 := by
  rfl

@[simp]
theorem aeval_fixedHeightFourPoly {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    Polynomial.aeval x (fixedHeightFourPoly n) = x ^ n - (2 : R) ^ (n - 2) * x + 1 := by
  simp [fixedHeightFourPoly, map_ofNat]

/-- For `3 ≤ n`, `fixedHeightFourPoly n` is monic. -/
theorem monic_fixedHeightFourPoly {n : ℕ} (hn : 3 ≤ n) : (fixedHeightFourPoly n).Monic := by
  rw [fixedHeightFourPoly_def, sub_eq_add_neg, add_assoc]
  have hdeg : (-(C ((2 : ℤ) ^ (n - 2)) * X) + 1).natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
    rw [natDegree_neg]
    exact natDegree_mul_le.trans (by simp)
  have hlt : (-(C ((2 : ℤ) ^ (n - 2)) * X) + 1).degree < ((n : ℕ) : WithBot ℕ) := by
    have h1 : ((1 : ℕ) : WithBot ℕ) < ((n : ℕ) : WithBot ℕ) :=
      WithBot.coe_lt_coe.mpr (by omega : 1 < n)
    exact lt_of_le_of_lt (degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hdeg)) h1
  exact monic_X_pow_add hlt

/-- Every `fixedHeightFourPoly n` with `3 ≤ n` has a real root strictly between `0` and
`(1 / 2) ^ (n - 3)`. -/
theorem exists_real_root_fixedHeightFourPoly {n : ℕ} (hn : 3 ≤ n) :
    ∃ α ∈ Set.Ioo (0 : ℝ) ((1 / 2 : ℝ) ^ (n - 3)),
      Polynomial.aeval α (fixedHeightFourPoly n) = 0 := by
  let g : ℝ → ℝ := fun x ↦ x ^ n - (2 : ℝ) ^ (n - 2) * x + 1
  have hg_cont : Continuous g :=
    ((continuous_pow n).sub (continuous_const.mul continuous_id)).add continuous_const
  have hg0 : g 0 = 1 := by simp [g, zero_pow (by omega : n ≠ 0)]
  rcases eq_or_lt_of_le hn with rfl | hn4
  · have hmem : (0 : ℝ) ∈ Set.Icc (g (3 / 4)) (g 0) := by
      constructor <;> norm_num [g]
    obtain ⟨α, hα_Icc, hα_eq⟩ :=
      intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 3 / 4) hg_cont.continuousOn hmem
    have hα_pos : 0 < α := lt_of_le_of_ne hα_Icc.1 (by rintro rfl; linarith)
    have hα_lt : α < (1 / 2 : ℝ) ^ (3 - 3) := by linarith [hα_Icc.2]
    exact ⟨α, ⟨hα_pos, hα_lt⟩, by simpa [g] using hα_eq⟩
  · set u : ℝ := (1 / 2 : ℝ) ^ (n - 3)
    have hu_pos : 0 < u := by positivity
    have hu_lt_one : u < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have h2u : (2 : ℝ) ^ (n - 2) * u = 2 := by
      have hsub : n - 2 = (n - 3) + 1 := by omega
      rw [hsub, pow_succ', mul_assoc, ← mul_pow]
      norm_num
    have hgu_lt : g u < 0 := by
      have hun : u ^ n < 1 := pow_lt_one₀ hu_pos.le hu_lt_one (by omega)
      dsimp only [g]
      linarith
    have hmem : (0 : ℝ) ∈ Set.Icc (g u) (g 0) := ⟨hgu_lt.le, by linarith⟩
    obtain ⟨α, hα_Icc, hα_eq⟩ :=
      intermediate_value_Icc' hu_pos.le hg_cont.continuousOn hmem
    have hα_pos : 0 < α := lt_of_le_of_ne hα_Icc.1 (by rintro rfl; linarith)
    have hα_lt : α < u := lt_of_le_of_ne hα_Icc.2 (by rintro rfl; linarith)
    exact ⟨α, ⟨hα_pos, hα_lt⟩, by simpa [g] using hα_eq⟩

/-- Every complex root of `fixedHeightFourPoly n` (`3 ≤ n`) has norm strictly less than `2`. -/
theorem norm_lt_two_of_aeval_fixedHeightFourPoly_eq_zero {n : ℕ} (hn : 3 ≤ n) {z : ℂ}
    (hz : Polynomial.aeval z (fixedHeightFourPoly n) = 0) : ‖z‖ < 2 := by
  by_contra hge
  have hz_ge : 2 ≤ ‖z‖ := not_lt.mp hge
  have hzn : z ^ n = (2 : ℂ) ^ (n - 2) * z - 1 := by
    rw [aeval_fixedHeightFourPoly] at hz
    linear_combination hz
  have hnorm_le : ‖z‖ ^ n ≤ (2 : ℝ) ^ (n - 2) * ‖z‖ + 1 := by
    calc ‖z‖ ^ n = ‖z ^ n‖ := (norm_pow z n).symm
      _ = ‖(2 : ℂ) ^ (n - 2) * z - 1‖ := by rw [hzn]
      _ ≤ ‖(2 : ℂ) ^ (n - 2) * z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = (2 : ℝ) ^ (n - 2) * ‖z‖ + 1 := by simp
  have hpow2_ge : (2 : ℝ) ≤ (2 : ℝ) ^ (n - 2) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ n - 2)
  have hprod_gt_one : 1 < (2 : ℝ) ^ (n - 2) * ‖z‖ := by nlinarith
  have hstep1 : (2 : ℝ) ^ (n - 2) * ‖z‖ + 1 < (2 : ℝ) ^ (n - 1) * ‖z‖ := by
    have hsub : n - 1 = (n - 2) + 1 := by omega
    rw [hsub, pow_succ]
    linarith
  have hstep2 : (2 : ℝ) ^ (n - 1) * ‖z‖ ≤ ‖z‖ ^ n := by
    have hpow_z : (2 : ℝ) ^ (n - 1) ≤ ‖z‖ ^ (n - 1) :=
      pow_le_pow_left₀ (by norm_num) hz_ge (n - 1)
    have hn_eq : (n - 1) + 1 = n := by omega
    calc (2 : ℝ) ^ (n - 1) * ‖z‖
        ≤ ‖z‖ ^ (n - 1) * ‖z‖ := mul_le_mul_of_nonneg_right hpow_z (by positivity)
      _ = ‖z‖ ^ n := by rw [← pow_succ, hn_eq]
  linarith

/-- Chosen positive real root `α_n ∈ (0, (1 / 2) ^ (n - 3))` of `fixedHeightFourPoly n` for
`3 ≤ n` (and `0` for `n < 3`). -/
noncomputable def fixedHeightFourRealRoot (n : ℕ) : ℝ :=
  if hn : 3 ≤ n then (exists_real_root_fixedHeightFourPoly hn).choose else 0

theorem fixedHeightFourRealRoot_mem_Ioo {n : ℕ} (hn : 3 ≤ n) :
    fixedHeightFourRealRoot n ∈ Set.Ioo (0 : ℝ) ((1 / 2 : ℝ) ^ (n - 3)) := by
  rw [fixedHeightFourRealRoot, dite_eq_left_of_eq_true (eq_true hn)]
  exact (exists_real_root_fixedHeightFourPoly hn).choose_spec.1

theorem aeval_fixedHeightFourRealRoot {n : ℕ} (hn : 3 ≤ n) :
    Polynomial.aeval (fixedHeightFourRealRoot n) (fixedHeightFourPoly n) = 0 := by
  rw [fixedHeightFourRealRoot, dite_eq_left_of_eq_true (eq_true hn)]
  exact (exists_real_root_fixedHeightFourPoly hn).choose_spec.2

/-- The complex algebraic number `β_n = α_n / 4 ∈ ℂ`, which for every `3 ≤ n` satisfies
`IsAlgebraic ℚ β_n`, `β_n ≠ 0`, `‖β_n‖ < (1 / 2) ^ (n - 1)`, and
`NumberField.absMulHeight₁ β_n = 4`. -/
noncomputable def fixedHeightFourAlg (n : ℕ) : ℂ :=
  ((fixedHeightFourRealRoot n / 4 : ℝ) : ℂ)

/-- Unfolding formula for `Polynomial.fixedHeightFourAlg`. -/
theorem fixedHeightFourAlg_def (n : ℕ) :
    fixedHeightFourAlg n = ((fixedHeightFourRealRoot n / 4 : ℝ) : ℂ) := by
  rfl

theorem fixedHeightFourAlg_ne_zero {n : ℕ} (hn : 3 ≤ n) : fixedHeightFourAlg n ≠ 0 := by
  have hpos : 0 < fixedHeightFourRealRoot n := (fixedHeightFourRealRoot_mem_Ioo hn).1
  rw [fixedHeightFourAlg_def, Complex.ofReal_ne_zero]
  positivity

theorem norm_fixedHeightFourAlg_lt {n : ℕ} (hn : 3 ≤ n) :
    ‖fixedHeightFourAlg n‖ < (1 / 2 : ℝ) ^ (n - 1) := by
  obtain ⟨hpos, hlt⟩ := fixedHeightFourRealRoot_mem_Ioo hn
  rw [fixedHeightFourAlg_def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hexp : n - 1 = (n - 3) + 2 := by omega
  calc fixedHeightFourRealRoot n / 4
      < (1 / 2 : ℝ) ^ (n - 3) / 4 := div_lt_div_of_pos_right hlt (by norm_num)
    _ = (1 / 2 : ℝ) ^ (n - 3) * (1 / 2 : ℝ) ^ 2 := by ring
    _ = (1 / 2 : ℝ) ^ (n - 1) := by rw [← pow_add, hexp]

private lemma aeval_complex_fixedHeightFourRealRoot {n : ℕ} (hn : 3 ≤ n) :
    Polynomial.aeval (fixedHeightFourRealRoot n : ℂ) (fixedHeightFourPoly n) = 0 := by
  have h := congrArg (Complex.ofRealHom : ℝ →+* ℂ) (aeval_fixedHeightFourRealRoot hn)
  simpa using h

private lemma isIntegral_rat_complex_fixedHeightFourRealRoot {n : ℕ} (hn : 3 ≤ n) :
    IsIntegral ℚ (fixedHeightFourRealRoot n : ℂ) := by
  refine ⟨(fixedHeightFourPoly n).map (Int.castRingHom ℚ),
    (monic_fixedHeightFourPoly hn).map (Int.castRingHom ℚ), ?_⟩
  rw [Polynomial.eval₂_map, Subsingleton.elim
    ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (algebraMap ℤ ℂ), ← Polynomial.aeval_def]
  exact aeval_complex_fixedHeightFourRealRoot hn

theorem isAlgebraic_fixedHeightFourAlg {n : ℕ} (hn : 3 ≤ n) :
    IsAlgebraic ℚ (fixedHeightFourAlg n) := by
  have h1 : IsIntegral ℚ (fixedHeightFourRealRoot n : ℂ) :=
    isIntegral_rat_complex_fixedHeightFourRealRoot hn
  have h2 : IsIntegral ℚ ((1 / 4 : ℚ) : ℂ) := isIntegral_algebraMap
  have hprod : fixedHeightFourAlg n = (fixedHeightFourRealRoot n : ℂ) * ((1 / 4 : ℚ) : ℂ) := by
    rw [fixedHeightFourAlg_def]; push_cast; ring
  rw [hprod]
  exact (h1.mul h2).isAlgebraic

/-- Every `fixedHeightFourAlg n` (`3 ≤ n`) has exact absolute multiplicative Weil height `4`. -/
theorem absMulHeight₁_fixedHeightFourAlg {n : ℕ} (hn : 3 ≤ n) :
    NumberField.absMulHeight₁ (fixedHeightFourAlg n) = 4 := by
  set aC : ℂ := (fixedHeightFourRealRoot n : ℂ)
  have haC_int : IsIntegral ℚ aC := isIntegral_rat_complex_fixedHeightFourRealRoot hn
  let K : IntermediateField ℚ ℂ := ℚ⟮aC⟯
  have : FiniteDimensional ℚ K := adjoin.finiteDimensional haC_int
  have : NumberField K := {}
  set aK : K := AdjoinSimple.gen ℚ aC
  have haK_coe : algebraMap K ℂ aK = aC := AdjoinSimple.algebraMap_gen ℚ aC
  have hβ_coe : algebraMap K ℂ (aK / 4) = fixedHeightFourAlg n := by
    rw [map_div₀, haK_coe, map_ofNat, fixedHeightFourAlg_def]; push_cast; rfl
  have haK_root : Polynomial.aeval aK (fixedHeightFourPoly n) = 0 := by
    apply (algebraMap K ℂ).injective
    rw [map_zero, aeval_fixedHeightFourPoly, map_add, map_sub, map_pow, map_mul, map_pow,
      map_ofNat, map_one, haK_coe, ← aeval_fixedHeightFourPoly]
    exact aeval_complex_fixedHeightFourRealRoot hn
  have h4_inf (v : InfinitePlace K) : v (4 : K) = 4 := by
    rw [← v.norm_embedding_eq, map_ofNat]; norm_num
  -- Every infinite place maps `aK` to a complex root of norm `< 2`, so `v (aK / 4) ≤ 1`.
  have hinf_one (v : InfinitePlace K) : max (v (aK / 4)) 1 = 1 := by
    have hv_root : Polynomial.aeval (v.embedding aK) (fixedHeightFourPoly n) = 0 := by
      simpa [aeval_fixedHeightFourPoly, map_ofNat] using congrArg v.embedding haK_root
    have hv_lt : v aK < 2 := by
      rw [← v.norm_embedding_eq]
      exact norm_lt_two_of_aeval_fixedHeightFourPoly_eq_zero hn hv_root
    exact max_eq_right (by rw [map_div₀, h4_inf v]; linarith)
  -- `aK` is an algebraic unit in `𝓞 K`, since `aK * (2 ^ (n - 2) - aK ^ (n - 1)) = 1`.
  have haK_intZ : IsIntegral ℤ aK :=
    ⟨fixedHeightFourPoly n, monic_fixedHeightFourPoly hn, by rwa [← Polynomial.aeval_def]⟩
  set uK : K := (2 : K) ^ (n - 2) - aK ^ (n - 1)
  have huK_intZ : IsIntegral ℤ uK :=
    ((isIntegral_intCast (R := ℤ) (B := K) 2).pow (n - 2)).sub (haK_intZ.pow (n - 1))
  have haK_mul_uK : aK * uK = 1 := by
    have hpow : aK * aK ^ (n - 1) = aK ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
    have hrel : aK ^ n - (2 : K) ^ (n - 2) * aK + 1 = 0 := by
      simpa [aeval_fixedHeightFourPoly] using haK_root
    dsimp only [uK]
    calc aK * ((2 : K) ^ (n - 2) - aK ^ (n - 1))
        = (2 : K) ^ (n - 2) * aK - aK * aK ^ (n - 1) := by ring
      _ = (2 : K) ^ (n - 2) * aK - aK ^ n := by rw [hpow]
      _ = 1 := by linear_combination -hrel
  have hfin_eq (w : FinitePlace K) : max (w (aK / 4)) 1 = (w (4 : K))⁻¹ := by
    have hwa_le : w aK ≤ 1 := by
      rw [show aK = ((⟨aK, haK_intZ⟩ : 𝓞 K) : K) from rfl, ← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one K w.maximalIdeal ⟨aK, haK_intZ⟩
    have hwu_le : w uK ≤ 1 := by
      rw [show uK = ((⟨uK, huK_intZ⟩ : 𝓞 K) : K) from rfl, ← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one K w.maximalIdeal ⟨uK, huK_intZ⟩
    have hprod_one : w aK * w uK = 1 := by rw [← map_mul, haK_mul_uK, map_one]
    have hwa_one : w aK = 1 := le_antisymm hwa_le
      (hprod_one.symm.trans_le (mul_le_of_le_one_right (apply_nonneg w aK) hwu_le))
    have h4_intZ : IsIntegral ℤ (4 : K) := by
      simpa using isIntegral_intCast (R := ℤ) (B := K) 4
    have hw4_le : w (4 : K) ≤ 1 := by
      rw [show (4 : K) = ((⟨4, h4_intZ⟩ : 𝓞 K) : K) from rfl, ← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one K w.maximalIdeal ⟨4, h4_intZ⟩
    rw [map_div₀, hwa_one, one_div]
    exact max_eq_left ((one_le_inv₀ (w.val.pos (by norm_num))).mpr hw4_le)
  have hfinprod_four : (∏ᶠ w : FinitePlace K, w (4 : K))⁻¹ = (4 : ℝ) ^ finrank ℚ K := by
    rw [← eq_inv_of_mul_eq_one_left (NumberField.prod_abs_eq_one (by norm_num : (4 : K) ≠ 0))]
    simp [h4_inf, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hmulHeight : mulHeight₁ (aK / 4) = (4 : ℝ) ^ finrank ℚ K := by
    rw [NumberField.mulHeight₁_eq]
    have hinf_prod : (∏ v : InfinitePlace K, max (v (aK / 4)) 1 ^ v.mult) = 1 :=
      Finset.prod_eq_one fun v _ ↦ by rw [hinf_one v, one_pow]
    have hfin_prod : (∏ᶠ w : FinitePlace K, max (w (aK / 4)) 1) = (4 : ℝ) ^ finrank ℚ K := by
      simp_rw [hfin_eq, finprod_inv_distrib, hfinprod_four]
    rw [hinf_prod, hfin_prod, one_mul]
  rw [← hβ_coe, absMulHeight₁_map, absMulHeight₁_eq_rpow, hmulHeight]
  exact Real.pow_rpow_inv_natCast (by norm_num) finrank_pos.ne'

/-- **No height-only constant can replace the Mahler measure in Liouville evaluation bounds.**
There is no positive function `c : ℝ → ℝ` of `NumberField.absMulHeight₁ β` alone such that
`1 / (c (absMulHeight₁ β) ^ d * (f.l1Length : ℝ) ^ (minpoly ℚ β).natDegree) ≤ ‖aeval β f‖`
for all `ℚ`-algebraic `β : ℂ`, degrees `d`, and integer polynomials `f` of degree `≤ d` with
`aeval β f ≠ 0`: evaluating at `f = X`, `d = 1`, and `β = fixedHeightFourAlg n`
(`absMulHeight₁ = 4`, `X.l1Length = 1`) makes the left-hand side `(c 4)⁻¹ > 0` while `‖β_n‖ → 0`. -/
theorem not_exists_height_only_liouville_lower_bound :
    ¬∃ c : ℝ → ℝ, (∀ H, 0 < c H) ∧
      ∀ (β : ℂ), IsAlgebraic ℚ β → ∀ (d : ℕ) (f : ℤ[X]),
        f.natDegree ≤ d → Polynomial.aeval β f ≠ 0 →
          1 / (c (NumberField.absMulHeight₁ β) ^ d *
            (f.l1Length : ℝ) ^ (minpoly ℚ β).natDegree) ≤
            ‖Polynomial.aeval β f‖ := by
  rintro ⟨c, hc_pos, hbound⟩
  have hc4_pos : 0 < c 4 := hc_pos 4
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos zero_lt_one hc4_pos)
    (by norm_num : (1 / 2 : ℝ) < 1)
  set n : ℕ := m + 3
  have hn : 3 ≤ n := by omega
  have hle := hbound (fixedHeightFourAlg n) (isAlgebraic_fixedHeightFourAlg hn) 1 X
    natDegree_X_le (by simpa using fixedHeightFourAlg_ne_zero hn)
  rw [absMulHeight₁_fixedHeightFourAlg hn, pow_one, l1Length_X, Nat.cast_one, one_pow, mul_one,
    aeval_X] at hle
  have hnorm_lt : ‖fixedHeightFourAlg n‖ < 1 / c 4 := by
    calc ‖fixedHeightFourAlg n‖
        < (1 / 2 : ℝ) ^ (n - 1) := norm_fixedHeightFourAlg_lt hn
      _ ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ < 1 / c 4 := hm
  exact hnorm_lt.not_ge hle

end FixedHeightFourFamily

end Polynomial
