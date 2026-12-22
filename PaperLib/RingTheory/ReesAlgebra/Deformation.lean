/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.ReesAlgebra.AssociatedGraded
public import PaperLib.RingTheory.ReesAlgebra.Extended

import TauCeti.Algebra.Polynomial.Laurent.Polynomial
import TauCeti.Algebra.Polynomial.Laurent.Symmetric

/-!
# Universal `T⁻¹`-Deformation of the Extended Rees Algebra

For an ideal `I` of a commutative semiring (or commutative ring) `R`, the extended Rees algebra
`extendedReesAlgebra I = R[I T, T⁻¹]` with inverse deformation parameter `u := invParam I = T⁻¹`
organizes the `I`-adic filtration and degeneration to `I.AssociatedGraded = gr_I(R)` into a
one-parameter family:

1. Multiplication by `u` is regular on `extendedReesAlgebra I`, membership in `(u)^k` is
   characterized coefficientwise by `coeff (m - k) ∈ I ^ m` for all `m : ℕ`, and contracting
   `(u)^k` along `algebraMap R (extendedReesAlgebra I)` recovers `I ^ k`.
2. Over a commutative ring `R`, sending negative powers of `T` to `0` and `a Tⁿ` (`n : ℕ`) to its
   degree-`n` class in `I.AssociatedGraded` defines a surjective `R`-algebra homomorphism
   `extendedReesAlgebra.toAssociatedGraded I` with kernel `(u)`, inducing the special-fiber
   isomorphism `(extendedReesAlgebra I ⧸ (u)) ≃ₐ[R] I.AssociatedGraded`.
3. Over a commutative ring `R`, evaluation at `T = 1` defines a surjective `R`-algebra homomorphism
   `extendedReesAlgebra.evalOne I : extendedReesAlgebra I →ₐ[R] R` with kernel `(u - 1)`, inducing
   the generic-fiber isomorphism `(extendedReesAlgebra I ⧸ (u - 1)) ≃ₐ[R] R`.
4. Inverting `u` exhibits `R[T;T⁻¹]` as `IsLocalization.Away (invParam I) R[T;T⁻¹]`.

## Main declarations

* `extendedReesAlgebra.isRegular_invParam`, `extendedReesAlgebra.isSMulRegular_invParam`,
  `extendedReesAlgebra.mem_span_invParam_pow_iff`,
  `extendedReesAlgebra.mem_span_pow_invParam_iff`, `extendedReesAlgebra.mem_span_invParam_iff`,
  `extendedReesAlgebra.algebraMap_mem_span_invParam_pow_iff`,
  `extendedReesAlgebra.comap_algebraMap_span_invParam_pow`: regularity of `T⁻¹`, exact coefficient
  characterization of `(T⁻¹)^k`, and scalar contraction `(T⁻¹)^k ∩ R = I^k`.
* `extendedReesAlgebra.isLocalization_away_invParam`: `R[T;T⁻¹]` is the localization of
  `extendedReesAlgebra I` away from `invParam I`.
* `extendedReesAlgebra.toAssociatedGraded`, `extendedReesAlgebra.toAssociatedGraded_toExtended`,
  `extendedReesAlgebra.toAssociatedGraded_comp_toExtended`,
  `extendedReesAlgebra.toAssociatedGraded_surjective`,
  `extendedReesAlgebra.ker_toAssociatedGraded`,
  `extendedReesAlgebra.quotientInvParamEquivAssociatedGraded`: special fiber `gr_I(R)` at `T⁻¹ = 0`.
* `extendedReesAlgebra.evalOne`, `extendedReesAlgebra.evalOne_toExtended`,
  `extendedReesAlgebra.evalOne_comp_toExtended`, `extendedReesAlgebra.evalOne_surjective`,
  `extendedReesAlgebra.ker_evalOne`, `extendedReesAlgebra.quotientInvParamSubOneEquiv`: generic
  fiber `R` at `T = 1`, together with concrete `ℤ` deformation witnesses at `I = Ideal.span {2}`.
-/

public section

open Polynomial DirectSum
open scoped DirectSum LaurentPolynomial

noncomputable section

/-! ### Regularity, powers of `(T⁻¹)`, scalar contraction, and localization -/

section InvParamPowersAndLocalization

namespace extendedReesAlgebra

variable {R : Type*} [CommSemiring R]

/-- Multiplication by the inverse deformation parameter `invParam I = T⁻¹` is regular (both left-
and right-regular) on `extendedReesAlgebra I`. -/
theorem isRegular_invParam (I : Ideal R) : IsRegular (invParam I) := by
  refine ⟨fun f g h ↦ Subtype.ext ?_, fun f g h ↦ Subtype.ext ?_⟩
  · have hcoe := congrArg Subtype.val h
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, coe_invParam] at hcoe
    exact (LaurentPolynomial.isUnit_T (-1)).mul_right_inj.mp hcoe
  · have hcoe := congrArg Subtype.val h
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, coe_invParam] at hcoe
    exact (LaurentPolynomial.isUnit_T (-1)).mul_left_inj.mp hcoe

/-- Scalar multiplication by `invParam I = T⁻¹` on `extendedReesAlgebra I` is injective. -/
theorem isSMulRegular_invParam (I : Ideal R) :
    IsSMulRegular (extendedReesAlgebra I) (invParam I) := (isRegular_invParam I).left

/-- Exact coefficient characterization of powers of `(T⁻¹)` in `extendedReesAlgebra I`: for every
`k : ℕ` and `f : extendedReesAlgebra I`, `f ∈ Ideal.span {invParam I} ^ k` iff
`(f : R[T;T⁻¹]).coeff (m - k) ∈ I ^ m` for every `m : ℕ`. -/
theorem mem_span_invParam_pow_iff {I : Ideal R} (k : ℕ) (f : extendedReesAlgebra I) :
    f ∈ Ideal.span {invParam I} ^ k ↔
      ∀ m : ℕ, (f : R[T;T⁻¹]).coeff ((m : ℤ) - k) ∈ I ^ m := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  refine ⟨?_, fun hf ↦ ?_⟩
  · rintro ⟨g, rfl⟩ m
    have hcoeff : ((invParam I ^ k * g : extendedReesAlgebra I) : R[T;T⁻¹]).coeff ((m : ℤ) - k) =
        (g : R[T;T⁻¹]).coeff (m : ℤ) := by
      rw [Subalgebra.coe_mul, coe_invParam_pow, LaurentPolynomial.T_mul, LaurentPolynomial.T,
        AddMonoidAlgebra.coeff_mul_single_apply, mul_one]
      congr 1; omega
    rw [hcoeff]
    exact mem_extendedReesAlgebra_iff_nat.mp g.property m
  · have hg : (f : R[T;T⁻¹]) * LaurentPolynomial.T (k : ℤ) ∈ extendedReesAlgebra I := by
      rw [mem_extendedReesAlgebra_iff_nat]
      intro m
      rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_mul_single_apply, mul_one]
      exact hf m
    refine ⟨⟨(f : R[T;T⁻¹]) * LaurentPolynomial.T (k : ℤ), hg⟩, Subtype.ext ?_⟩
    rw [Subalgebra.coe_mul, coe_invParam_pow, LaurentPolynomial.T_mul,
      LaurentPolynomial.mul_T_assoc, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]

/-- Coefficient characterization of the principal ideal generated by `invParam I ^ k = T⁻ᵏ` in
`extendedReesAlgebra I`. -/
theorem mem_span_pow_invParam_iff {I : Ideal R} (k : ℕ) (f : extendedReesAlgebra I) :
    f ∈ Ideal.span {invParam I ^ k} ↔
      ∀ m : ℕ, (f : R[T;T⁻¹]).coeff ((m : ℤ) - k) ∈ I ^ m := by
  rw [← Ideal.span_singleton_pow, mem_span_invParam_pow_iff]

/-- Specialization at `k = 1`: `f ∈ Ideal.span {invParam I}` iff
`(f : R[T;T⁻¹]).coeff n ∈ I ^ (n + 1)` for every `n : ℕ`. -/
theorem mem_span_invParam_iff {I : Ideal R} (f : extendedReesAlgebra I) :
    f ∈ Ideal.span {invParam I} ↔
      ∀ n : ℕ, (f : R[T;T⁻¹]).coeff (n : ℤ) ∈ I ^ (n + 1) := by
  rw [← pow_one (Ideal.span {invParam I}), mem_span_invParam_pow_iff]
  refine ⟨fun h n ↦ by simpa using h (n + 1), fun h m ↦ ?_⟩
  cases m with
  | zero => simp
  | succ n => simpa using h n

/-- Scalar contraction of `(T⁻¹)^k`: a constant `r : R` lies in `Ideal.span {invParam I} ^ k` inside
`extendedReesAlgebra I` if and only if `r ∈ I ^ k`. -/
theorem algebraMap_mem_span_invParam_pow_iff {I : Ideal R} (k : ℕ) (r : R) :
    algebraMap R (extendedReesAlgebra I) r ∈ Ideal.span {invParam I} ^ k ↔ r ∈ I ^ k := by
  rw [mem_span_invParam_pow_iff]
  refine ⟨fun h ↦ ?_, fun hr m ↦ ?_⟩
  · have hk := h k
    rwa [Subalgebra.coe_algebraMap, ← LaurentPolynomial.C_eq_algebraMap, LaurentPolynomial.C_apply,
      sub_self, ite_eq_left_iff.mpr fun h0 ↦ absurd rfl h0] at hk
  · rw [Subalgebra.coe_algebraMap, ← LaurentPolynomial.C_eq_algebraMap, LaurentPolynomial.C_apply]
    split_ifs with hmk
    · exact (show m = k by omega) ▸ hr
    · exact zero_mem _

/-- Pulling back `Ideal.span {invParam I} ^ k` along `algebraMap R (extendedReesAlgebra I)` recovers
`I ^ k`. -/
@[simp]
theorem comap_algebraMap_span_invParam_pow (I : Ideal R) (k : ℕ) :
    (Ideal.span {invParam I} ^ k).comap (algebraMap R (extendedReesAlgebra I)) = I ^ k := by
  ext r; exact algebraMap_mem_span_invParam_pow_iff k r

/-- Inverting `invParam I = T⁻¹` in `extendedReesAlgebra I` exhibits the ambient Laurent polynomial
algebra `R[T;T⁻¹]` as the localization of `extendedReesAlgebra I` away from `invParam I`. -/
theorem isLocalization_away_invParam (I : Ideal R) :
    IsLocalization.Away (invParam I) R[T;T⁻¹] := by
  have hu : IsUnit (algebraMap (extendedReesAlgebra I) R[T;T⁻¹] (invParam I)) := by
    rw [algebraMap_apply, coe_invParam]
    exact LaurentPolynomial.isUnit_T (-1)
  refine IsLocalization.Away.mk (invParam I) hu (fun s ↦ ?_)
    (fun a b hab ↦ ⟨0, by rw [Subtype.ext hab]⟩)
  obtain ⟨n, p, hp⟩ := (LaurentPolynomial.invert s).exists_T_pow
  have hmem : LaurentPolynomial.invert (Polynomial.toLaurent p) ∈ extendedReesAlgebra I := by
    rw [mem_extendedReesAlgebra_iff_nat]
    intro m
    cases m with
    | zero => simp
    | succ k =>
      rw [LaurentPolynomial.invert_apply, TauCeti.exists_toLaurent_eq_iff.mp ⟨p, rfl⟩ _ (by omega)]
      exact zero_mem _
  refine ⟨n, ⟨LaurentPolynomial.invert (Polynomial.toLaurent p), hmem⟩, ?_⟩
  have hinv := congrArg (LaurentPolynomial.invert (R := R)) hp
  rw [map_mul, LaurentPolynomial.involutive_invert s, LaurentPolynomial.invert_T] at hinv
  rw [algebraMap_apply, algebraMap_apply, coe_invParam, LaurentPolynomial.T_pow, mul_neg_one]
  exact hinv.symm

end extendedReesAlgebra

end InvParamPowersAndLocalization

/-! ### Special fiber `gr_I(R)` at `T⁻¹ = 0` and generic fiber `R` at `T = 1` -/

section SpecialAndGenericFibers

namespace extendedReesAlgebra

variable {R : Type*} [CommRing R]

private def toAssociatedGradedFun (I : Ideal R) (f : extendedReesAlgebra I) : I.AssociatedGraded :=
  ∑ n ∈ (LaurentPolynomial.trunc (f : R[T;T⁻¹])).support,
    Ideal.AssociatedGraded.mk I n
      ⟨(f : R[T;T⁻¹]).coeff (n : ℤ), mem_extendedReesAlgebra_iff_nat.mp f.property n⟩

private lemma toAssociatedGradedFun_eq_sum_of_subset {I : Ideal R} (f : extendedReesAlgebra I)
    {s : Finset ℕ} (hs : (LaurentPolynomial.trunc (f : R[T;T⁻¹])).support ⊆ s) :
    toAssociatedGradedFun I f =
      ∑ n ∈ s, Ideal.AssociatedGraded.mk I n
        ⟨(f : R[T;T⁻¹]).coeff (n : ℤ), mem_extendedReesAlgebra_iff_nat.mp f.property n⟩ := by
  refine Finset.sum_subset hs fun n _ hn ↦ ?_
  have h0 : (f : R[T;T⁻¹]).coeff (n : ℤ) = 0 := by
    rw [← LaurentPolynomial.coeff_trunc]; exact Polynomial.notMem_support_iff.mp hn
  have hsub : (⟨(f : R[T;T⁻¹]).coeff (n : ℤ), mem_extendedReesAlgebra_iff_nat.mp f.property n⟩ :
      ↥(I ^ n)) = 0 := Subtype.ext h0
  rw [hsub, map_zero]

private lemma toAssociatedGradedFun_add (I : Ideal R) (f g : extendedReesAlgebra I) :
    toAssociatedGradedFun I (f + g) =
      toAssociatedGradedFun I f + toAssociatedGradedFun I g := by
  classical
  let s := (LaurentPolynomial.trunc (f : R[T;T⁻¹])).support ∪
    (LaurentPolynomial.trunc (g : R[T;T⁻¹])).support
  have hfg : (LaurentPolynomial.trunc ((f + g : extendedReesAlgebra I) : R[T;T⁻¹])).support ⊆ s :=
    by rw [Subalgebra.coe_add, map_add]; exact Polynomial.support_add
  rw [toAssociatedGradedFun_eq_sum_of_subset (f + g) hfg,
    toAssociatedGradedFun_eq_sum_of_subset f Finset.subset_union_left,
    toAssociatedGradedFun_eq_sum_of_subset g Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hadd : (⟨((f + g : extendedReesAlgebra I) : R[T;T⁻¹]).coeff (n : ℤ),
      mem_extendedReesAlgebra_iff_nat.mp (f + g).property n⟩ : ↥(I ^ n)) =
    ⟨(f : R[T;T⁻¹]).coeff (n : ℤ), mem_extendedReesAlgebra_iff_nat.mp f.property n⟩ +
      ⟨(g : R[T;T⁻¹]).coeff (n : ℤ), mem_extendedReesAlgebra_iff_nat.mp g.property n⟩ := by
    apply Subtype.ext
    change ((f + g : extendedReesAlgebra I) : R[T;T⁻¹]).coeff (n : ℤ) =
      (f : R[T;T⁻¹]).coeff (n : ℤ) + (g : R[T;T⁻¹]).coeff (n : ℤ)
    rw [Subalgebra.coe_add, AddMonoidAlgebra.coeff_add, _root_.add_apply]
  rw [hadd, map_add]

private lemma toAssociatedGradedFun_single_natCast (I : Ideal R) (n : ℕ) {a : R}
    (ha : a ∈ I.extendedReesPiece n) :
    toAssociatedGradedFun I (single ha) =
      Ideal.AssociatedGraded.mk I n ⟨a, Ideal.mem_pow_of_mem_extendedReesPiece_natCast ha⟩ := by
  rw [toAssociatedGradedFun_eq_sum_of_subset (single ha) (s := {n})]
  · rw [Finset.sum_singleton]
    congr 1
    apply Subtype.ext
    change (single ha : R[T;T⁻¹]).coeff (n : ℤ) = a
    rw [coeff_single, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · intro m hm
    rw [Polynomial.mem_support_iff, LaurentPolynomial.coeff_trunc, coeff_single] at hm
    split_ifs at hm with hnm
    · exact Finset.mem_singleton.mpr (Nat.cast_injective hnm.symm)
    · exact False.elim (hm rfl)

private lemma toAssociatedGradedFun_single_of_neg (I : Ideal R) {n : ℤ} (hn : n < 0) {a : R}
    (ha : a ∈ I.extendedReesPiece n) :
    toAssociatedGradedFun I (single ha) = 0 := by
  rw [toAssociatedGradedFun_eq_sum_of_subset (single ha) (s := ∅)]
  · simp
  · intro m hm
    rw [Polynomial.mem_support_iff, LaurentPolynomial.coeff_trunc, coeff_single,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)] at hm
    exact False.elim (hm rfl)

private lemma toAssociatedGradedFun_single_of_neg_mul (I : Ideal R) {i j : ℤ} (hi : i < 0)
    {a b : R} (ha : a ∈ I.extendedReesPiece i) (hb : b ∈ I.extendedReesPiece j) :
    toAssociatedGradedFun I (single ha * single hb) = 0 := by
  rw [single_mul_single]
  by_cases hij : 0 ≤ i + j
  · have hj : 0 ≤ j := by omega
    lift j to ℕ using hj
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hij
    have hk_mem : a * b ∈ I.extendedReesPiece (k : ℤ) := hk ▸ SetLike.mul_mem_graded ha hb
    rw [single_congr hk (SetLike.mul_mem_graded ha hb) hk_mem,
      toAssociatedGradedFun_single_natCast, Ideal.AssociatedGraded.mk_eq_zero_iff]
    exact Ideal.pow_le_pow_right (by omega : k + 1 ≤ j)
      (Ideal.mul_mem_left _ a (Ideal.mem_pow_of_mem_extendedReesPiece_natCast hb))
  · exact toAssociatedGradedFun_single_of_neg I (lt_of_not_ge hij) _

private lemma toAssociatedGradedFun_single_mul_single (I : Ideal R) {i j : ℤ} {a b : R}
    (ha : a ∈ I.extendedReesPiece i) (hb : b ∈ I.extendedReesPiece j) :
    toAssociatedGradedFun I (single ha * single hb) =
      toAssociatedGradedFun I (single ha) * toAssociatedGradedFun I (single hb) := by
  by_cases hi : 0 ≤ i
  · by_cases hj : 0 ≤ j
    · lift i to ℕ using hi; lift j to ℕ using hj
      have hab : a * b ∈ I.extendedReesPiece ((i + j : ℕ) : ℤ) := SetLike.mul_mem_graded ha hb
      have hsingle : single ha * single hb = single hab := single_mul_single ha hb
      rw [hsingle, toAssociatedGradedFun_single_natCast, toAssociatedGradedFun_single_natCast,
        toAssociatedGradedFun_single_natCast, Ideal.AssociatedGraded.mk_mul_mk]
    · rw [mul_comm (single ha) (single hb),
        toAssociatedGradedFun_single_of_neg_mul I (lt_of_not_ge hj) hb ha,
        toAssociatedGradedFun_single_of_neg I (lt_of_not_ge hj), mul_zero]
  · rw [toAssociatedGradedFun_single_of_neg_mul I (lt_of_not_ge hi) ha hb,
      toAssociatedGradedFun_single_of_neg I (lt_of_not_ge hi), zero_mul]

/-- The special-fiber `R`-algebra homomorphism `extendedReesAlgebra I →ₐ[R] I.AssociatedGraded`
sending negative powers of `T` to `0` and `a Tⁿ` (`n : ℕ`, `a ∈ I ^ n`) to its degree-`n` class
`Ideal.AssociatedGraded.mk I n ⟨a, ha⟩`. -/
def toAssociatedGraded (I : Ideal R) : extendedReesAlgebra I →ₐ[R] I.AssociatedGraded :=
  let φ : extendedReesAlgebra I →+ I.AssociatedGraded :=
    { toFun := toAssociatedGradedFun I
      map_zero' := by simp [toAssociatedGradedFun]
      map_add' := toAssociatedGradedFun_add I }
  { toFun := φ
    map_one' := by
      have h1 : (1 : extendedReesAlgebra I) =
          single (n := (0 : ℕ)) (by simp : (1 : R) ∈ I.extendedReesPiece (0 : ℕ)) :=
        Subtype.ext (by simp)
      change toAssociatedGradedFun I 1 = 1
      rw [h1, toAssociatedGradedFun_single_natCast, Ideal.AssociatedGraded.mk_zero_one]
    map_mul' f g := by
      change φ (f * g) = φ f * φ g
      rw [as_sum_support f, as_sum_support g, Finset.sum_mul]
      simp_rw [Finset.mul_sum, map_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      exact toAssociatedGradedFun_single_mul_single I (coeff_mem f i) (coeff_mem g j)
    map_zero' := φ.map_zero
    map_add' := φ.map_add
    commutes' r := by
      have hr : algebraMap R (extendedReesAlgebra I) r =
          single (n := (0 : ℕ)) (by simp : r ∈ I.extendedReesPiece (0 : ℕ)) := by
        apply Subtype.ext
        rw [Subalgebra.coe_algebraMap, coe_single, Nat.cast_zero, LaurentPolynomial.T_zero,
          mul_one, LaurentPolynomial.C_eq_algebraMap]
      change toAssociatedGradedFun I (algebraMap R (extendedReesAlgebra I) r) =
        algebraMap R I.AssociatedGraded r
      rw [hr, toAssociatedGradedFun_single_natCast, Ideal.AssociatedGraded.mk_zero] }

/-- Definitional support-sum formula for `extendedReesAlgebra.toAssociatedGraded`. -/
lemma toAssociatedGraded_def (I : Ideal R) (f : extendedReesAlgebra I) :
    toAssociatedGraded I f =
      ∑ n ∈ (LaurentPolynomial.trunc (f : R[T;T⁻¹])).support,
        Ideal.AssociatedGraded.mk I n
          ⟨(f : R[T;T⁻¹]).coeff (n : ℤ), mem_extendedReesAlgebra_iff_nat.mp f.property n⟩ := (rfl)

@[simp]
theorem toAssociatedGraded_single_natCast {I : Ideal R} {n : ℕ} {a : R}
    (ha : a ∈ I.extendedReesPiece n) :
    toAssociatedGraded I (single ha) =
      Ideal.AssociatedGraded.mk I n ⟨a, Ideal.mem_pow_of_mem_extendedReesPiece_natCast ha⟩ :=
  toAssociatedGradedFun_single_natCast I n ha

@[simp]
theorem toAssociatedGraded_single_of_neg {I : Ideal R} {n : ℤ} {a : R} (hn : n < 0)
    (ha : a ∈ I.extendedReesPiece n) :
    toAssociatedGraded I (single ha) = 0 :=
  toAssociatedGradedFun_single_of_neg I hn ha

@[simp]
theorem toAssociatedGraded_monomialDegreeOne {I : Ideal R} {a : R} (ha : a ∈ I) :
    toAssociatedGraded I (monomialDegreeOne ha) =
      Ideal.AssociatedGraded.mk I 1 ⟨a, by rwa [pow_one]⟩ := by
  have ha1 : a ∈ I.extendedReesPiece (1 : ℕ) :=
    Ideal.mem_extendedReesPiece_natCast (by rwa [pow_one])
  have heq : monomialDegreeOne ha = single ha1 :=
    Subtype.ext (by rw [coe_monomialDegreeOne, coe_single, Nat.cast_one])
  rw [heq, toAssociatedGraded_single_natCast]

@[simp]
theorem toAssociatedGraded_invParam (I : Ideal R) : toAssociatedGraded I (invParam I) = 0 := by
  have hinv : invParam I = single (n := -1) (a := 1) (by simp) := Subtype.ext (by simp)
  rw [hinv]
  exact toAssociatedGraded_single_of_neg (by omega) _

/-- Compatibility of `extendedReesAlgebra.toAssociatedGraded I` with the ordinary Rees projection
`reesAlgebra.toAssociatedGraded I` along `reesAlgebra.toExtended I`. -/
@[simp, grind =]
theorem toAssociatedGraded_toExtended (I : Ideal R) (f : reesAlgebra I) :
    toAssociatedGraded I (reesAlgebra.toExtended I f) = reesAlgebra.toAssociatedGraded I f := by
  rw [toAssociatedGraded_def, reesAlgebra.toAssociatedGraded_eq_sum_support]
  have htrunc : LaurentPolynomial.trunc ((reesAlgebra.toExtended I f : extendedReesAlgebra I) :
      R[T;T⁻¹]) = (f : R[X]) := by
    rw [reesAlgebra.coe_toExtended_apply, Polynomial.trunc_toLaurent]
  refine Finset.sum_congr (congrArg Polynomial.support htrunc) fun n _ ↦ ?_
  congr 1
  exact Subtype.ext (reesAlgebra.coeff_toExtended_natCast I f n)

/-- Restricting `extendedReesAlgebra.toAssociatedGraded I` along `reesAlgebra.toExtended I`
recovers `reesAlgebra.toAssociatedGraded I`. -/
@[simp]
theorem toAssociatedGraded_comp_toExtended (I : Ideal R) :
    (toAssociatedGraded I).comp (reesAlgebra.toExtended I) = reesAlgebra.toAssociatedGraded I :=
  AlgHom.ext (toAssociatedGraded_toExtended I)

/-- The special-fiber projection `extendedReesAlgebra.toAssociatedGraded I` onto
`I.AssociatedGraded` is surjective. -/
theorem toAssociatedGraded_surjective (I : Ideal R) :
    Function.Surjective (extendedReesAlgebra.toAssociatedGraded I) :=
  Function.Surjective.of_comp (g := reesAlgebra.toExtended I) <| by
    simpa only [← AlgHom.coe_comp, toAssociatedGraded_comp_toExtended] using
      reesAlgebra.toAssociatedGraded_surjective I

/-- The kernel of `toAssociatedGraded I` is the principal ideal generated by `invParam I = T⁻¹`. -/
theorem ker_toAssociatedGraded (I : Ideal R) :
    RingHom.ker (toAssociatedGraded I : extendedReesAlgebra I →+* I.AssociatedGraded) =
      Ideal.span {invParam I} := by
  ext f
  rw [RingHom.mem_ker, AlgHom.coe_toRingHom, mem_span_invParam_iff]
  refine ⟨fun hf n ↦ ?_, fun hf ↦ ?_⟩
  · have hn := congrArg (fun x : I.AssociatedGraded ↦ x n) hf
    rw [toAssociatedGraded_def, DFinsupp.finsetSum_apply, DFinsupp.zero_apply] at hn
    simp_rw [Ideal.AssociatedGraded.mk_apply, DirectSum.of_apply] at hn
    rw [Finset.sum_dite_eq'] at hn
    split_ifs at hn with hmem
    · exact (Ideal.gradedPiece_mk_eq_zero_iff _).mp hn
    · have h0 : (f : R[T;T⁻¹]).coeff (n : ℤ) = 0 := by
        rw [← LaurentPolynomial.coeff_trunc]; exact Polynomial.notMem_support_iff.mp hmem
      rw [h0]; exact zero_mem _
  · rw [toAssociatedGraded_def]
    exact Finset.sum_eq_zero fun n _ ↦ (Ideal.AssociatedGraded.mk_eq_zero_iff _).mpr (hf n)

/-- Canonical `R`-algebra isomorphism `(extendedReesAlgebra I ⧸ (T⁻¹)) ≃ₐ[R] I.AssociatedGraded`
identifying the special fiber at `T⁻¹ = 0` with the associated graded ring `gr_I(R)`. -/
def quotientInvParamEquivAssociatedGraded (I : Ideal R) :
    (extendedReesAlgebra I ⧸ Ideal.span {invParam I}) ≃ₐ[R] I.AssociatedGraded :=
  (Ideal.quotientEquivAlgOfEq R (ker_toAssociatedGraded I).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (toAssociatedGraded_surjective I))

@[simp]
theorem quotientInvParamEquivAssociatedGraded_mk (I : Ideal R) (f : extendedReesAlgebra I) :
    quotientInvParamEquivAssociatedGraded I (Ideal.Quotient.mk _ f) = toAssociatedGraded I f :=
  (rfl)

@[simp]
theorem quotientInvParamEquivAssociatedGraded_symm_mk (I : Ideal R) {n : ℕ} (a : ↥(I ^ n)) :
    (quotientInvParamEquivAssociatedGraded I).symm (Ideal.AssociatedGraded.mk I n a) =
      Ideal.Quotient.mk _ (single (Ideal.mem_extendedReesPiece_natCast a.property)) := by
  rw [AlgEquiv.symm_apply_eq, quotientInvParamEquivAssociatedGraded_mk,
    toAssociatedGraded_single_natCast]

/-- Evaluation at `T = 1` (`u = 1`) as an `R`-algebra homomorphism
`extendedReesAlgebra I →ₐ[R] R`. -/
def evalOne (I : Ideal R) : extendedReesAlgebra I →ₐ[R] R :=
  ({ toRingHom := LaurentPolynomial.eval₂ (RingHom.id R) 1
     commutes' := fun r ↦ by simp [← LaurentPolynomial.C_eq_algebraMap] } : R[T;T⁻¹] →ₐ[R] R).comp
    (extendedReesAlgebra I).val

/-- Evaluation at `T = 1` sums all Laurent coefficients of `f : extendedReesAlgebra I`. -/
lemma evalOne_def (I : Ideal R) (f : extendedReesAlgebra I) :
    evalOne I f = ∑ n ∈ (f : R[T;T⁻¹]).coeff.support, (f : R[T;T⁻¹]).coeff n := by
  change LaurentPolynomial.eval₂ (RingHom.id R) 1 (f : R[T;T⁻¹]) = _
  have h := LaurentPolynomial.eval₂_eq_smeval (R := R) (S := R) (f : R[T;T⁻¹]) 1
  rw [Algebra.algebraMap_self] at h
  rw [h, LaurentPolynomial.smeval_eq_sum]
  simp [Finsupp.sum]

@[simp]
theorem evalOne_single {I : Ideal R} {n : ℤ} {a : R} (ha : a ∈ I.extendedReesPiece n) :
    evalOne I (single ha) = a := by
  change LaurentPolynomial.eval₂ (RingHom.id R) 1 (single ha : R[T;T⁻¹]) = a
  simp

@[simp]
theorem evalOne_monomialDegreeOne {I : Ideal R} {a : R} (ha : a ∈ I) :
    extendedReesAlgebra.evalOne I (extendedReesAlgebra.monomialDegreeOne ha) = a := by
  change LaurentPolynomial.eval₂ (RingHom.id R) 1 (monomialDegreeOne ha : R[T;T⁻¹]) = a
  simp

@[simp]
theorem evalOne_invParam (I : Ideal R) : evalOne I (invParam I) = 1 := by
  change LaurentPolynomial.eval₂ (RingHom.id R) 1 (invParam I : R[T;T⁻¹]) = 1
  simp

/-- Evaluation at `T = 1` fixes constants `algebraMap R (extendedReesAlgebra I) r`. -/
@[grind =]
theorem evalOne_algebraMap (I : Ideal R) (r : R) :
    evalOne I (algebraMap R (extendedReesAlgebra I) r) = r := (evalOne I).commutes r

/-- Compatibility of `extendedReesAlgebra.evalOne I` with `reesAlgebra.evalOne I` along
`reesAlgebra.toExtended I`. -/
@[simp, grind =]
theorem evalOne_toExtended (I : Ideal R) (f : reesAlgebra I) :
    evalOne I (reesAlgebra.toExtended I f) = reesAlgebra.evalOne I f := by
  rw [reesAlgebra.evalOne_apply]
  change LaurentPolynomial.eval₂ (RingHom.id R) 1 (reesAlgebra.toExtended I f : R[T;T⁻¹]) =
    (f : R[X]).eval 1
  rw [reesAlgebra.coe_toExtended_apply]
  induction (f : R[X]) using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.eval_add]
  | monomial n a => simp [Polynomial.toLaurent_C_mul_T]

/-- Restricting `extendedReesAlgebra.evalOne I` along `reesAlgebra.toExtended I` recovers
`reesAlgebra.evalOne I`. -/
@[simp]
theorem evalOne_comp_toExtended (I : Ideal R) :
    (evalOne I).comp (reesAlgebra.toExtended I) = reesAlgebra.evalOne I :=
  AlgHom.ext (evalOne_toExtended I)

/-- Evaluation at `T = 1` on `extendedReesAlgebra I` is surjective. -/
theorem evalOne_surjective (I : Ideal R) :
    Function.Surjective (extendedReesAlgebra.evalOne I) :=
  fun r ↦ ⟨algebraMap R (extendedReesAlgebra I) r, evalOne_algebraMap I r⟩

private lemma single_natCast_sub_algebraMap_mem_span_invParam_sub_one {I : Ideal R} (n : ℕ) {a : R}
    (ha : a ∈ I ^ n) :
    single (Ideal.mem_extendedReesPiece_natCast ha) -
        algebraMap R (extendedReesAlgebra I) a ∈ Ideal.span {invParam I - 1} := by
  induction n generalizing a with
  | zero =>
    have h0 : single (Ideal.mem_extendedReesPiece_natCast ha) =
        algebraMap R (extendedReesAlgebra I) a := by
      apply Subtype.ext
      rw [coe_single, Nat.cast_zero, LaurentPolynomial.T_zero, mul_one,
        LaurentPolynomial.C_eq_algebraMap, Subalgebra.coe_algebraMap]
    rw [h0, sub_self]; exact zero_mem _
  | succ k ih =>
    have hak : a ∈ I ^ k := Ideal.pow_le_pow_right (Nat.le_succ k) ha
    let sk : extendedReesAlgebra I := single (Ideal.mem_extendedReesPiece_natCast hak)
    let sk1 : extendedReesAlgebra I := single (Ideal.mem_extendedReesPiece_natCast ha)
    have hstep : sk - sk1 = (invParam I - 1) * sk1 := by
      apply Subtype.ext
      rw [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_sub, coe_single (I := I),
        coe_single (I := I), coe_invParam, OneMemClass.coe_one, sub_mul, one_mul,
        LaurentPolynomial.T_mul, LaurentPolynomial.mul_T_assoc]
      have hexp : ((k + 1 : ℕ) : ℤ) + -1 = (k : ℤ) := by omega
      rw [hexp]
    have hmem : sk1 - sk ∈ Ideal.span {invParam I - 1} := by
      rw [← neg_sub sk sk1, hstep]
      exact neg_mem (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
    have hsum := add_mem hmem (ih hak)
    rwa [sub_add_sub_cancel] at hsum

private lemma single_sub_algebraMap_mem_span_invParam_sub_one {I : Ideal R} {n : ℤ} {a : R}
    (ha : a ∈ I.extendedReesPiece n) :
    single ha - algebraMap R (extendedReesAlgebra I) a ∈ Ideal.span {invParam I - 1} := by
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn
    have hcongr : single ha =
        single (Ideal.mem_extendedReesPiece_natCast
          (Ideal.mem_pow_of_mem_extendedReesPiece_natCast ha)) :=
      single_congr rfl ha _
    rw [hcongr]
    exact single_natCast_sub_algebraMap_mem_span_invParam_sub_one n
      (Ideal.mem_pow_of_mem_extendedReesPiece_natCast ha)
  · obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat (le_of_not_ge hn)
    have hrewrite : single ha - algebraMap R (extendedReesAlgebra I) a =
        algebraMap R (extendedReesAlgebra I) a * (invParam I ^ m - 1) := by
      apply Subtype.ext
      rw [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_sub, coe_single,
        Subalgebra.coe_algebraMap, coe_invParam_pow, OneMemClass.coe_one, mul_sub, mul_one,
        LaurentPolynomial.C_eq_algebraMap]
    rw [hrewrite, ← geom_sum_mul (invParam I) m]
    exact Ideal.mul_mem_left _ _
      (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

/-- The kernel of evaluation at `T = 1` on `extendedReesAlgebra I` is the principal ideal
generated by `invParam I - 1 = T⁻¹ - 1`. -/
theorem ker_evalOne (I : Ideal R) :
    RingHom.ker (evalOne I : extendedReesAlgebra I →+* R) =
      Ideal.span {invParam I - 1} := by
  refine le_antisymm (fun f hf ↦ ?_) (Ideal.span_le.mpr ?_)
  · rw [RingHom.mem_ker, AlgHom.coe_toRingHom] at hf
    have hdecomp : f - algebraMap R (extendedReesAlgebra I) (evalOne I f) =
        ∑ n ∈ (f : R[T;T⁻¹]).coeff.support,
          (single (coeff_mem f n) -
            algebraMap R (extendedReesAlgebra I) ((f : R[T;T⁻¹]).coeff n)) :=
      by
        conv_lhs => rw [as_sum_support f]
        rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun n _ ↦ by rw [evalOne_single]
    have hmem : f - algebraMap R (extendedReesAlgebra I) (evalOne I f) ∈
        Ideal.span {invParam I - 1} := by
      rw [hdecomp]
      exact Ideal.sum_mem _ fun n _ ↦
        single_sub_algebraMap_mem_span_invParam_sub_one (coeff_mem f n)
    simpa [hf] using hmem
  · rintro g (rfl : g = invParam I - 1)
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.coe_toRingHom, map_sub, evalOne_invParam,
      map_one, sub_self]

/-- Canonical `R`-algebra isomorphism `(extendedReesAlgebra I ⧸ (T⁻¹ - 1)) ≃ₐ[R] R` identifying the
generic fiber at `T⁻¹ = 1` with the base ring `R`. -/
def quotientInvParamSubOneEquiv (I : Ideal R) :
    (extendedReesAlgebra I ⧸ Ideal.span {invParam I - 1}) ≃ₐ[R] R :=
  (Ideal.quotientEquivAlgOfEq R (ker_evalOne I).symm).trans
    (Ideal.quotientKerAlgEquivOfRightInverse (evalOne_algebraMap I))

@[simp]
theorem quotientInvParamSubOneEquiv_mk (I : Ideal R) (f : extendedReesAlgebra I) :
    quotientInvParamSubOneEquiv I (Ideal.Quotient.mk _ f) = evalOne I f := (rfl)

@[simp]
theorem quotientInvParamSubOneEquiv_symm_apply (I : Ideal R) (r : R) :
    (quotientInvParamSubOneEquiv I).symm r =
      Ideal.Quotient.mk _ (algebraMap R (extendedReesAlgebra I) r) := (rfl)

end extendedReesAlgebra

end SpecialAndGenericFibers

/-! ### Concrete `[Nontrivial]` deformation witnesses over `ℤ` at `I = Ideal.span {(2 : ℤ)}` -/

section ConcreteIntDeformationWitnesses

namespace extendedReesAlgebra

/-- Over `ℤ` at `I = Ideal.span {(2 : ℤ)}`, the scalar `2` lies in `(T⁻¹)`, whereas the degree-one
generator `2 T` does not (so its class in `gr_{(2)}(ℤ)` is nonzero). -/
theorem two_mem_and_monomialDegreeOne_notMem_span_invParam_span_two_int :
    algebraMap ℤ (extendedReesAlgebra (Ideal.span {(2 : ℤ)})) 2 ∈
        Ideal.span {invParam (Ideal.span {(2 : ℤ)})} ∧
      monomialDegreeOne (Ideal.mem_span_singleton_self (2 : ℤ)) ∉
        Ideal.span {invParam (Ideal.span {(2 : ℤ)})} := by
  refine ⟨?_, ?_⟩
  · rw [← pow_one (Ideal.span {invParam (Ideal.span {(2 : ℤ)})}),
      algebraMap_mem_span_invParam_pow_iff, pow_one]
    exact Ideal.mem_span_singleton_self (2 : ℤ)
  · rw [mem_span_invParam_iff]
    intro h
    have h1 := h 1
    simp only [Nat.cast_one, coe_monomialDegreeOne, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] at h1
    omega

/-- Over `ℤ` at `I = Ideal.span {(2 : ℤ)}`, both fiber quotients modulo `(T⁻¹)` and `(T⁻¹ - 1)` are
nontrivial rings. -/
theorem nontrivial_fiber_quotients_span_two_int :
    let I0 : Ideal ℤ := Ideal.span {(2 : ℤ)}
    Nontrivial (extendedReesAlgebra I0 ⧸ Ideal.span {invParam I0}) ∧
      Nontrivial (extendedReesAlgebra I0 ⧸ Ideal.span {invParam I0 - 1}) := by
  intro I0
  refine ⟨Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ ?_,
    (quotientInvParamSubOneEquiv I0).toEquiv.nontrivial⟩
  have h1 : (1 : extendedReesAlgebra I0) ∈ Ideal.span {invParam I0} := htop ▸ Submodule.mem_top
  rw [← map_one (algebraMap ℤ (extendedReesAlgebra I0)),
    ← pow_one (Ideal.span {invParam I0}), algebraMap_mem_span_invParam_pow_iff, pow_one,
    Ideal.mem_span_singleton] at h1
  omega

/-- Concrete deformation evaluation witness on `ℤ` at `I = Ideal.span {(2 : ℤ)}`: the element
`T⁻¹ + 2 T` evaluates to `3` in the generic fiber `ℤ` at `T = 1` and projects to the nonzero
degree-one generator `mk 1 2` in the special fiber `gr_{(2)}(ℤ)` at `T⁻¹ = 0`. -/
theorem evalOne_and_toAssociatedGraded_witness_span_two_int :
    let I0 : Ideal ℤ := Ideal.span {(2 : ℤ)}
    let f : extendedReesAlgebra I0 :=
      invParam I0 + monomialDegreeOne (Ideal.mem_span_singleton_self (2 : ℤ))
    evalOne I0 f = 3 ∧ toAssociatedGraded I0 f ≠ 0 := by
  intro I0 f
  refine ⟨by simp [f], ?_⟩
  rw [map_add, toAssociatedGraded_invParam, zero_add]
  intro h0
  have hker : monomialDegreeOne (Ideal.mem_span_singleton_self (2 : ℤ)) ∈
      RingHom.ker (toAssociatedGraded I0 : extendedReesAlgebra I0 →+* I0.AssociatedGraded) := h0
  rw [ker_toAssociatedGraded] at hker
  exact two_mem_and_monomialDegreeOne_notMem_span_invParam_span_two_int.2 hker

end extendedReesAlgebra

end ConcreteIntDeformationWitnesses

end
