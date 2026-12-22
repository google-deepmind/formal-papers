module

public import PaperLib.NumberTheory.QuadraticOrder.NormOneEllipse
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import TauCeti.NumberTheory.NumberField.Quadratic.ClassNumber
public import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Basic

import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.NumberTheory.NumberField.ClassNumber.SmallDiscriminant
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Norm.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.Inert
import TauCeti.NumberTheory.NumberField.Quadratic.Norm
import TauCeti.NumberTheory.NumberField.Quadratic.RingOfIntegers
import TauCeti.NumberTheory.NumberField.Quadratic.Splitting
import TauCeti.NumberTheory.NumberField.Quadratic.Units

/-!
# Split Odd Primes, Prime Generators, and Ideal Factorization in Imaginary Quadratic Orders

For a positive squarefree integer $D \equiv 1, 2 \pmod 4$ such that every element of the class
group $\mathrm{Cl}(\mathcal{O}_{\mathbb{Q}(\sqrt{-D})})$ has order dividing $2$, this module
identifies $\mathcal{O}_{\mathbb{Q}(\sqrt{-D})} = \mathbb{Z}[\sqrt{-D}]$, characterizes its unit
group, proves existence and uniqueness of canonical prime-denominator solutions to
$a^2 + D b^2 = p^2$ at split odd primes $\bigl(\frac{-D}{p}\bigr) = 1$, and constructs the
canonical prime generators $\zeta_p \in G_D(\mathbb{Q})$ together with their prime ideal
factorizations.

## Main declarations

* `QuadraticAlgebra.sqrtNegNat`, `QuadraticAlgebra.intOfCoords`: the integral generator
  $\sqrt{-D} \in \mathcal{O}_{\mathbb{Q}(\sqrt{-D})}$ and $\mathbb{Z}[\sqrt{-D}]$ coordinates.
* `QuadraticAlgebra.classGroup_sq_eq_one_of_classNumber_le_two`,
  `QuadraticAlgebra.units_eq_one_or_neg_one_of_one_lt`, `QuadraticAlgebra.units_eq_of_one`:
  elementary-$2$ class group condition and unit group identification.
* `QuadraticAlgebra.IsSplitOddPrime`, `QuadraticAlgebra.IsCanonPrimeSolution`: split odd primes
  and canonical prime-denominator solutions.
* `QuadraticAlgebra.existsUnique_canonPrimeSolution`: existence and uniqueness of prime solutions.
* `QuadraticAlgebra.splitPrimeGen`, `QuadraticAlgebra.splitPrimeIdeal`: canonical prime
  generators and split prime ideals $\mathfrak{p}_p$ with $(a_p + b_p\sqrt{-D})=\mathfrak{p}_p^2$.

## References

* Thomas Jaklitsch, Thomas C. Martinez, Steven J. Miller, Sagnik Mukherjee, *Class Numbers and
  Pell's Equation $x^2 + 105y^2 = z^2$*, arXiv:2203.16709 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Polynomial NumberField
open scoped NumberField QuadraticAlgebra nonZeroDivisors

namespace QuadraticAlgebra

/-- For `D ≠ 0`, `-(D : ℚ)` is negative and hence not a rational square. -/
local instance instFactNotIsSquareNegNatCastRatNormOneSplitting (D : ℕ) [NeZero D] :
    Fact (¬ IsSquare (-(D : ℚ))) :=
  ⟨not_isSquare_of_neg (by simp [NeZero.pos D])⟩

/-- `-1 : ℚ` is not a rational square. -/
local instance instFactNotIsSquareNegOneRatNormOneSplitting : Fact (¬ IsSquare (-1 : ℚ)) :=
  ⟨by norm_num⟩

/-! ### Integral structure and units of `ℚ(√(-D))` -/

section FieldModel
/-- The integral element `θ = √(-D)` in `𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)`. -/
noncomputable def sqrtNegNat (D : ℕ) [NeZero D] : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0) :=
  ⟨ω, ⟨X ^ 2 - C (-(D : ℤ)), monic_X_pow_sub_C _ two_ne_zero, by
    have hω : (ω : QuadraticAlgebra ℚ (-(D : ℚ)) 0) ^ 2 =
        -(D : QuadraticAlgebra ℚ (-(D : ℚ)) 0) := by ext <;> simp [sq]
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, algebraMap_int_eq, eq_intCast,
      Int.cast_neg, Int.cast_natCast, hω, sub_self]⟩⟩

@[simp] theorem coe_sqrtNegNat (D : ℕ) [NeZero D] :
    ((sqrtNegNat D : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) :
      QuadraticAlgebra ℚ (-(D : ℚ)) 0) = ω := rfl

/-- `sqrtNegNat D` generates `QuadraticAlgebra ℚ (-(D : ℚ)) 0` over `ℚ`. -/
theorem adjoin_sqrtNegNat (D : ℕ) [NeZero D] :
    Algebra.adjoin ℚ {((sqrtNegNat D : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) :
      QuadraticAlgebra ℚ (-(D : ℚ)) 0)} = ⊤ := by
  simpa only [coe_sqrtNegNat] using adjoin_omega_eq_top

/-- The minimal polynomial of `sqrtNegNat D` over `ℤ` is `X ^ 2 - C (-(D : ℤ))`. -/
theorem minpoly_sqrtNegNat (D : ℕ) [NeZero D] :
    minpoly ℤ (sqrtNegNat D) = X ^ 2 - C (-(D : ℤ)) := by
  have hint : IsIntegral ℤ (sqrtNegNat D) := RingOfIntegers.isIntegral _
  have hroot : aeval (sqrtNegNat D) (X ^ 2 - C (-(D : ℤ))) = 0 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))
      (QuadraticAlgebra ℚ (-(D : ℚ)) 0)
    rw [map_zero, ← aeval_algebraMap_apply, map_sub, map_pow, aeval_X, aeval_C,
      algebraMap_int_eq, eq_intCast, Int.cast_neg, Int.cast_natCast,
      ← RingOfIntegers.coe_eq_algebraMap, coe_sqrtNegNat]
    ext <;> simp [sq]
  have hnotmem : sqrtNegNat D ∉ (algebraMap ℤ (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))).range := by
    rintro ⟨n, hn⟩
    have hc := congrArg (algebraMap (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))
      (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) hn
    rw [← IsScalarTower.algebraMap_apply, algebraMap_int_eq, eq_intCast,
      ← RingOfIntegers.coe_eq_algebraMap, coe_sqrtNegNat] at hc
    have him := congrArg im hc
    simp at him
  have h2le : 2 ≤ (minpoly ℤ (sqrtNegNat D)).natDegree :=
    (minpoly.two_le_natDegree_iff hint).mpr hnotmem
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
    (monic_X_pow_sub_C _ two_ne_zero) (minpoly.isIntegrallyClosed_dvd hint hroot)
    (by rw [natDegree_X_pow_sub_C]; exact h2le)).symm

/-- The algebraic integer `a + b √(-D)` in `𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)`. -/
noncomputable def intOfCoords (D : ℕ) [NeZero D] (a b : ℤ) :
    𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0) :=
  (a : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) +
    (b : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) * sqrtNegNat D

@[simp] theorem coe_intOfCoords (D : ℕ) [NeZero D] (a b : ℤ) :
    ((intOfCoords D a b : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) :
      QuadraticAlgebra ℚ (-(D : ℚ)) 0) = ⟨a, b⟩ := by
  simp only [intOfCoords, map_add, map_mul, map_intCast]
  rw [← RingOfIntegers.coe_eq_algebraMap, coe_sqrtNegNat]; ext <;> simp

theorem intOfCoords_injective (D : ℕ) [NeZero D] {a₁ b₁ a₂ b₂ : ℤ}
    (h : intOfCoords D a₁ b₁ = intOfCoords D a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hc := congrArg (fun x : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0) ↦
    (x : QuadraticAlgebra ℚ (-(D : ℚ)) 0)) h
  rw [coe_intOfCoords, coe_intOfCoords] at hc
  simpa only [mk.injEq, Int.cast_inj] using hc

@[simp] theorem neg_intOfCoords (D : ℕ) [NeZero D] (a b : ℤ) :
    -intOfCoords D a b = intOfCoords D (-a) (-b) :=
  RingOfIntegers.coe_injective (by
    rw [map_neg, ← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap,
      coe_intOfCoords, coe_intOfCoords]; ext <;> simp)

@[simp] theorem sqrtNegNat_one_mul_intOfCoords (a b : ℤ) :
    sqrtNegNat 1 * intOfCoords 1 a b = intOfCoords 1 (-b) a :=
  RingOfIntegers.coe_injective (by
    rw [map_mul, ← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap,
      ← RingOfIntegers.coe_eq_algebraMap, coe_sqrtNegNat, coe_intOfCoords, coe_intOfCoords]
    ext <;> simp)

@[simp] theorem intOfCoords_zero_zero (D : ℕ) [NeZero D] : intOfCoords D 0 0 = 0 :=
  RingOfIntegers.coe_injective (by
    rw [← RingOfIntegers.coe_eq_algebraMap, coe_intOfCoords, map_zero]; ext <;> simp)

@[simp] theorem intOfCoords_one_zero (D : ℕ) [NeZero D] : intOfCoords D 1 0 = 1 :=
  RingOfIntegers.coe_injective (by
    rw [← RingOfIntegers.coe_eq_algebraMap, coe_intOfCoords, map_one]; ext <;> simp)

@[simp]
theorem ringOfIntegersQuadraticConj_intOfCoords (D : ℕ) [NeZero D] (a b : ℤ) :
    ringOfIntegersQuadraticConj (minpoly_sqrtNegNat D) (adjoin_sqrtNegNat D)
      (intOfCoords D a b) = intOfCoords D a (-b) := by
  apply RingOfIntegers.coe_injective
  rw [← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap,
    coe_ringOfIntegersQuadraticConj, coe_intOfCoords, coe_intOfCoords]
  have hcoe : (⟨(a : ℚ), (b : ℚ)⟩ : QuadraticAlgebra ℚ (-(D : ℚ)) 0) =
      algebraMap ℚ _ (a : ℚ) + algebraMap ℚ _ (b : ℚ) *
        ((sqrtNegNat D : 𝓞 _) : QuadraticAlgebra ℚ (-(D : ℚ)) 0) := by
    ext <;> simp
  rw [hcoe, map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, quadraticConj_gen]
  ext <;> simp

theorem intOfCoords_mul_self_conj (D : ℕ) [NeZero D] (a b : ℤ) :
    intOfCoords D a b *
      ringOfIntegersQuadraticConj (minpoly_sqrtNegNat D) (adjoin_sqrtNegNat D)
        (intOfCoords D a b) = ((a ^ 2 + (D : ℤ) * b ^ 2 : ℤ) : 𝓞 _) := by
  apply RingOfIntegers.coe_injective
  rw [map_mul, ← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap,
    ringOfIntegersQuadraticConj_intOfCoords, coe_intOfCoords, coe_intOfCoords, map_intCast]
  ext <;> simp [sq] <;> ring

theorem absNorm_span_intOfCoords (D : ℕ) [NeZero D] (a b : ℤ) :
    Ideal.absNorm (Ideal.span {intOfCoords D a b}) = (a ^ 2 + (D : ℤ) * b ^ 2).natAbs := by
  rw [Ideal.absNorm_span_singleton]
  have hnorm : (Algebra.norm ℤ (intOfCoords D a b) : ℚ) =
      ((a ^ 2 + (D : ℤ) * b ^ 2 : ℤ) : ℚ) := by
    rw [Algebra.coe_norm_int]
    have hcoe : (intOfCoords D a b : QuadraticAlgebra ℚ (-(D : ℚ)) 0) =
        ((a : ℚ) : QuadraticAlgebra ℚ (-(D : ℚ)) 0) +
          ((b : ℚ) : QuadraticAlgebra ℚ (-(D : ℚ)) 0) *
            ((sqrtNegNat D : 𝓞 _) : QuadraticAlgebra ℚ (-(D : ℚ)) 0) := by ext <;> simp
    rw [hcoe, norm_add_mul_gen (minpoly_sqrtNegNat D) (adjoin_sqrtNegNat D)]; push_cast; ring
  have hZ : Algebra.norm ℤ (intOfCoords D a b) = a ^ 2 + (D : ℤ) * b ^ 2 := by exact_mod_cast hnorm
  rw [hZ]

/-- Every algebraic integer of `ℚ(√(-D))` lies in `ℤ[√(-D)]` when `Squarefree D` and
`D % 4 = 1 ∨ D % 4 = 2`. -/
theorem exists_intOfCoords (D : ℕ) [NeZero D] (hsf : Squarefree D)
    (hmod : D % 4 = 1 ∨ D % 4 = 2) (z : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) :
    ∃ a b : ℤ, z = intOfCoords D a b := by
  have hsf' : Squarefree (-(D : ℤ)) :=
    (@Int.squarefree_natAbs (-(D : ℤ))).mp (by simpa using hsf)
  have htop := adjoin_gen_eq_top_of_mod_four_ne_one (minpoly_sqrtNegNat D)
    (adjoin_sqrtNegNat D) hsf' (by omega)
  have hz : z ∈ Algebra.adjoin ℤ {sqrtNegNat D} := htop ▸ Algebra.mem_top
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨rfl⟩; exact ⟨0, 1, by simp [intOfCoords]⟩
  · intro r; exact ⟨r, 0, by simp [intOfCoords]⟩
  · rintro _ _ _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    exact ⟨a₁ + a₂, b₁ + b₂, RingOfIntegers.coe_injective (by
      rw [map_add, ← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap,
        ← RingOfIntegers.coe_eq_algebraMap, coe_intOfCoords, coe_intOfCoords, coe_intOfCoords]
      ext <;> simp)⟩
  · rintro _ _ _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    exact ⟨a₁ * a₂ - (D : ℤ) * b₁ * b₂, a₁ * b₂ + a₂ * b₁, RingOfIntegers.coe_injective (by
      rw [map_mul, ← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap,
        ← RingOfIntegers.coe_eq_algebraMap, coe_intOfCoords, coe_intOfCoords, coe_intOfCoords]
      ext <;> simp <;> ring)⟩

/-- Divisibility by a rational integer `c : ℕ` in `𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)`. -/
theorem natCast_dvd_intOfCoords_iff (D : ℕ) [NeZero D] (hsf : Squarefree D)
    (hmod : D % 4 = 1 ∨ D % 4 = 2) {c : ℕ} {a b : ℤ} :
    (c : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) ∣ intOfCoords D a b ↔
      (c : ℤ) ∣ a ∧ (c : ℤ) ∣ b := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨u, v, rfl⟩ := exists_intOfCoords D hsf hmod w
    have hcoe := congrArg (fun x : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0) ↦
      (x : QuadraticAlgebra ℚ (-(D : ℚ)) 0)) hw
    simp only [map_mul, map_natCast] at hcoe
    rw [← RingOfIntegers.coe_eq_algebraMap, coe_intOfCoords, coe_intOfCoords] at hcoe
    have hre := congrArg re hcoe
    have him := congrArg im hcoe
    simp only [re_mul, re_natCast, im_natCast, zero_mul, mul_zero, im_mul, add_zero] at hre him
    exact ⟨⟨u, by exact_mod_cast hre⟩, ⟨v, by exact_mod_cast him⟩⟩
  · rintro ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩
    refine ⟨intOfCoords D u v, RingOfIntegers.coe_injective ?_⟩
    simp only [map_mul, map_natCast]
    rw [← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap,
      coe_intOfCoords, coe_intOfCoords]
    ext <;> simp

/-- Every element of a class group of order `≤ 2` has square `1`. -/
theorem classGroup_sq_eq_one_of_classNumber_le_two {K : Type*} [Field K] [NumberField K]
    (hcn : NumberField.classNumber K ≤ 2) (x : ClassGroup (𝓞 K)) : x ^ 2 = 1 := by
  rw [NumberField.classNumber] at hcn
  have hpos : 0 < Fintype.card (ClassGroup (𝓞 K)) := Fintype.card_pos
  have hle : Fintype.card (ClassGroup (𝓞 K)) = 1 ∨
      Fintype.card (ClassGroup (𝓞 K)) = 2 := by omega
  rcases hle with h1 | h2
  · have : Subsingleton (ClassGroup (𝓞 K)) := Fintype.card_le_one_iff_subsingleton.mp h1.le
    rw [Subsingleton.elim x 1, one_pow]
  · rw [← h2]; exact pow_card_eq_one

/-- For `1 < D`, `Squarefree D`, `D % 4 = 1 ∨ D % 4 = 2`, the only units of `𝓞 K` are `±1`. -/
theorem units_eq_one_or_neg_one_of_one_lt (D : ℕ) [NeZero D] (hD : 1 < D)
    (hsf : Squarefree D) (hmod : D % 4 = 1 ∨ D % 4 = 2)
    (u : (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))ˣ) : u = 1 ∨ u = -1 := by
  have hK : Module.finrank ℚ (QuadraticAlgebra ℚ (-(D : ℚ)) 0) = 2 := finrank_eq_two _ _
  have : IsTotallyComplex (QuadraticAlgebra ℚ (-(D : ℚ)) 0) :=
    isTotallyComplex_of_minpoly_eq_X_sq_sub_C_of_neg (minpoly_sqrtNegNat D)
      (by simp [NeZero.pos D])
  have hsfZ : Squarefree (-(D : ℤ)) :=
    (@Int.squarefree_natAbs (-(D : ℤ))).mp (by simpa using hsf)
  have hdisc : NumberField.discr (QuadraticAlgebra ℚ (-(D : ℚ)) 0) = 4 * (-(D : ℤ)) :=
    NumberField.discr_eq_four_mul_of_mod_four_ne_one (minpoly_sqrtNegNat D) (adjoin_sqrtNegNat D)
      hsfZ (by omega)
  exact TauCeti.NumberField.Units.eq_one_or_neg_one_of_isTotallyComplex hK
    (by omega) (by omega) u

/-- The units of `ℤ[i]` (`D = 1`) are `1`, `-1`, `i`, `-i`. -/
theorem units_eq_of_one (u : (𝓞 (QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0))ˣ) :
    u = 1 ∨ u = -1 ∨ (u : 𝓞 _) = sqrtNegNat 1 ∨ (u : 𝓞 _) = -sqrtNegNat 1 := by
  obtain ⟨x, y, hxy⟩ := exists_intOfCoords 1 squarefree_one (Or.inl rfl) (u : 𝓞 _)
  have hnorm : (x ^ 2 + ((1 : ℕ) : ℤ) * y ^ 2).natAbs = 1 := by
    rw [← absNorm_span_intOfCoords 1 x y, ← hxy]
    have hunit : Ideal.span {(u : 𝓞 (QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0))} = ⊤ :=
      Ideal.span_singleton_eq_top.mpr u.isUnit
    rw [hunit, Ideal.absNorm_top]
  have hnorm' : (x ^ 2 + y ^ 2).natAbs = 1 := by simpa using hnorm
  have hsq : x.natAbs ^ 2 + y.natAbs ^ 2 = 1 := by
    have hZ : x ^ 2 + y ^ 2 = 1 := by
      have hpos : 0 ≤ x ^ 2 + y ^ 2 := by positivity
      have h1 := Int.natAbs_of_nonneg hpos
      rw [hnorm'] at h1
      exact_mod_cast h1.symm
    have h1 : (x.natAbs : ℤ) ^ 2 + (y.natAbs : ℤ) ^ 2 = 1 := by
      rw [Int.natAbs_sq, Int.natAbs_sq]; exact hZ
    exact_mod_cast h1
  have hcases : (x.natAbs = 1 ∧ y.natAbs = 0) ∨ (x.natAbs = 0 ∧ y.natAbs = 1) := by
    have hx : x.natAbs ≤ 1 := by nlinarith
    have hy : y.natAbs ≤ 1 := by nlinarith
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx with h0 | h1 <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hy with k0 | k1
    · exfalso; rw [h0, k0] at hsq; norm_num at hsq
    · exact Or.inr ⟨h0, k1⟩
    · exact Or.inl ⟨h1, k0⟩
    · exfalso; rw [h1, k1] at hsq; norm_num at hsq
  rcases hcases with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hy0 := Int.natAbs_eq_zero.mp hy
    rcases Int.natAbs_eq_iff.mp hx with hx1 | hx1
    · left; apply Units.ext; apply RingOfIntegers.coe_injective
      rw [hxy, hx1, hy0, ← RingOfIntegers.coe_eq_algebraMap, coe_intOfCoords]; simp
    · right; left; apply Units.ext; apply RingOfIntegers.coe_injective
      rw [hxy, hx1, hy0, Units.val_neg, Units.val_one, map_neg, map_one,
        ← RingOfIntegers.coe_eq_algebraMap, coe_intOfCoords]
      ext <;> simp
  · have hx0 := Int.natAbs_eq_zero.mp hx
    rcases Int.natAbs_eq_iff.mp hy with hy1 | hy1
    · right; right; left; apply RingOfIntegers.coe_injective
      rw [hxy, hx0, hy1, ← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap,
        coe_intOfCoords, coe_sqrtNegNat]; ext <;> simp
    · right; right; right; apply RingOfIntegers.coe_injective
      rw [hxy, hx0, hy1, map_neg, ← RingOfIntegers.coe_eq_algebraMap,
        ← RingOfIntegers.coe_eq_algebraMap, coe_intOfCoords, coe_sqrtNegNat]; ext <;> simp


end FieldModel
/-! ### Split odd primes and canonical prime solutions -/

section PrimeSolutions

/-- An odd prime `p` splits in `ℚ(√(-D))` iff `p ≠ 2` and `jacobiSym (-(D : ℤ)) p = 1`. -/
def IsSplitOddPrime (D p : ℕ) : Prop := p.Prime ∧ p ≠ 2 ∧ jacobiSym (-(D : ℤ)) p = 1

@[simp, grind =] theorem isSplitOddPrime_iff {D p : ℕ} :
    IsSplitOddPrime D p ↔ p.Prime ∧ p ≠ 2 ∧ jacobiSym (-(D : ℤ)) p = 1 := Iff.rfl

/-- Bridge from `IsSplitOddPrime D p` to `legendreSym p (-(D : ℤ)) = 1`. -/
theorem IsSplitOddPrime.legendreSym_eq_one {D p : ℕ} [Fact p.Prime] (hp : IsSplitOddPrime D p) :
    legendreSym p (-(D : ℤ)) = 1 := by rw [jacobiSym.legendreSym.to_jacobiSym]; exact hp.2.2

/-- Canonical prime-denominator solution predicate (`a ≤ b` enforced when `D = 1`). -/
def IsCanonPrimeSolution (D a b p : ℕ) : Prop :=
  IsNormalizedPellSolution D a b p ∧ (D = 1 → a ≤ b)

@[simp, grind =] theorem isCanonPrimeSolution_iff {D a b p : ℕ} :
    IsCanonPrimeSolution D a b p ↔ IsNormalizedPellSolution D a b p ∧ (D = 1 → a ≤ b) := Iff.rfl

private theorem exists_split_prime_pair (D : ℕ) [NeZero D] (p : ℕ) (hp : IsSplitOddPrime D p) :
    ∃ 𝔭 : Ideal (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)),
      𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ 𝔭.LiesOver (Ideal.span {(p : ℤ)}) ∧ Ideal.absNorm 𝔭 = p ∧
        Ideal.map (ringOfIntegersQuadraticConj (minpoly_sqrtNegNat D) (adjoin_sqrtNegNat D)) 𝔭 ≠ 𝔭 ∧
        𝔭 * Ideal.map
          (ringOfIntegersQuadraticConj (minpoly_sqrtNegNat D) (adjoin_sqrtNegNat D)) 𝔭 =
          Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))} := by
  have : Fact p.Prime := ⟨hp.1⟩
  have hleg : legendreSym p (-(D : ℤ)) = 1 := hp.legendreSym_eq_one
  obtain ⟨𝔭, h𝔭p, h𝔭lo, h𝔭norm⟩ := exists_isPrime_and_absNorm_eq_of_legendreSym_eq_one
    (minpoly_sqrtNegNat D) (adjoin_sqrtNegNat D) hp.2.1 hleg
  have h𝔭ne : 𝔭 ≠ ⊥ := fun hbot ↦ hp.1.ne_zero (by simpa [hbot] using h𝔭norm.symm)
  have hcop : ¬ (p : ℤ) ∣ -(D : ℤ) := fun hdvd ↦ by
    have h0 := (legendreSym.eq_zero_iff p (-(D : ℤ))).mpr
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd)
    exact one_ne_zero (hleg.symm.trans h0)
  have hsplit := (ncard_primesOver_quadratic_iff (minpoly_sqrtNegNat D) (adjoin_sqrtNegNat D)
    hp.2.1 hcop).mpr hleg
  have hK : Module.finrank ℚ (QuadraticAlgebra ℚ (-(D : ℚ)) 0) = 2 := finrank_eq_two _ _
  have hne_map : Ideal.map
      (ringOfIntegersQuadraticConj (minpoly_sqrtNegNat D) (adjoin_sqrtNegNat D)) 𝔭 ≠ 𝔭 := by
    intro hfix
    have hs := primesOver_eq_singleton_of_map_eq_self hK hp.1
      (quadraticConj_ne_one (minpoly_sqrtNegNat D) (adjoin_sqrtNegNat D))
      (coe_ringOfIntegersQuadraticConj (minpoly_sqrtNegNat D) (adjoin_sqrtNegNat D)) 𝔭 hfix
    rw [hs, Set.ncard_singleton, hK] at hsplit
    exact absurd hsplit (by decide)
  have hmul : 𝔭 * Ideal.map
      (ringOfIntegersQuadraticConj (minpoly_sqrtNegNat D) (adjoin_sqrtNegNat D)) 𝔭 =
      Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))} := by
    rw [mul_map_ringOfIntegersQuadraticConj_eq_map_relNorm, Ideal.relNorm_int, h𝔭norm,
      Ideal.map_span, Set.image_singleton]
    norm_num
  exact ⟨𝔭, h𝔭p, h𝔭ne, h𝔭lo, h𝔭norm, hne_map, hmul⟩

private theorem prime_dvd_span_intOfCoords_dichotomy {D p : ℕ} [NeZero D]
    (hsf : Squarefree D) (hmod : D % 4 = 1 ∨ D % 4 = 2)
    {𝔭 : Ideal (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))}
    (h𝔭p : 𝔭.IsPrime) (h𝔭ne : 𝔭 ≠ ⊥) (h𝔭norm : Ideal.absNorm 𝔭 = p) (hp : p.Prime)
    (h𝔭ne_map : Ideal.map (ringOfIntegersQuadraticConj (minpoly_sqrtNegNat D)
      (adjoin_sqrtNegNat D)) 𝔭 ≠ 𝔭)
    (hmul : 𝔭 * Ideal.map (ringOfIntegersQuadraticConj (minpoly_sqrtNegNat D)
      (adjoin_sqrtNegNat D)) 𝔭 = Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))})
    {a b : ℕ} (hsol : IsNormalizedPellSolution D a b p) :
    Ideal.span {intOfCoords D a b} = 𝔭 ^ 2 ∨
      Ideal.span {intOfCoords D a b} =
        (Ideal.map (ringOfIntegersQuadraticConj (minpoly_sqrtNegNat D)
          (adjoin_sqrtNegNat D)) 𝔭) ^ 2 := by
  classical
  set R := 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)
  set σ := ringOfIntegersQuadraticConj (minpoly_sqrtNegNat D) (adjoin_sqrtNegNat D)
  set I : Ideal R := Ideal.span {intOfCoords D a b}
  have hI_prod : I * Ideal.map (σ : R →+* R) I = (𝔭 * Ideal.map (σ : R →+* R) 𝔭) ^ 2 := by
    rw [hmul, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_mul_span_singleton,
      RingHom.coe_coe]
    dsimp only [σ]
    rw [intOfCoords_mul_self_conj]
    have heq : ((a : ℤ) ^ 2 + (D : ℤ) * (b : ℤ) ^ 2) = (p : ℤ) ^ 2 := by
      exact_mod_cast hsol.2.2.2.1
    rw [heq, Ideal.span_singleton_pow]; congr 1; norm_cast
  have hInorm : Ideal.absNorm I = p ^ 2 := by
    rw [absNorm_span_intOfCoords]; exact_mod_cast hsol.2.2.2.1
  have hI_ne : I ≠ ⊥ := fun h0 ↦ pow_ne_zero 2 hp.ne_zero (by simpa [h0] using hInorm.symm)
  have h𝔭_prime : Prime 𝔭 := Ideal.prime_of_isPrime h𝔭ne h𝔭p
  have hσ𝔭_prime : Prime (Ideal.map (σ : R →+* R) 𝔭) := by
    rw [← RingEquiv.toRingHom_eq_coe]
    exact Ideal.map_prime_of_equiv σ h𝔭_prime h𝔭ne
  have hσ𝔭_norm : Ideal.absNorm (Ideal.map (σ : R →+* R) 𝔭) = p := by
    have hm := congrArg Ideal.absNorm hmul
    rw [map_mul, h𝔭norm, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank,
      finrank_eq_two, sq] at hm
    exact Nat.mul_left_cancel hp.pos hm
  have hnot_both : ¬ (𝔭 ∣ I ∧ Ideal.map (σ : R →+* R) 𝔭 ∣ I) := by
    rintro ⟨hd1, hd2⟩
    have h1m : 𝔭.IsMaximal := h𝔭p.isMaximal h𝔭ne
    have hσ0 : Ideal.map (σ : R →+* R) 𝔭 ≠ ⊥ := hσ𝔭_prime.ne_zero
    have h2m : (Ideal.map (σ : R →+* R) 𝔭).IsMaximal :=
      (Ideal.isPrime_of_prime hσ𝔭_prime).isMaximal hσ0
    have hcop := Ideal.isCoprime_of_isMaximal (fun h ↦ h𝔭ne_map h.symm)
    have hdvd : Ideal.span {(p : R)} ∣ I :=
      hmul ▸ hcop.mul_dvd hd1 hd2
    rw [Ideal.span_singleton_dvd_span_singleton_iff_dvd, natCast_dvd_intOfCoords_iff D hsf hmod]
      at hdvd
    exact hp.not_dvd_one (hsol.coprime ▸
      Nat.dvd_gcd (Int.natCast_dvd_natCast.mp hdvd.1) (Int.natCast_dvd_natCast.mp hdvd.2))
  set n₁ := Multiset.count 𝔭 (UniqueFactorizationMonoid.normalizedFactors I)
  set n₂ := Multiset.count (Ideal.map (σ : R →+* R) 𝔭)
    (UniqueFactorizationMonoid.normalizedFactors I)
  have hfac_eq : UniqueFactorizationMonoid.normalizedFactors I =
      Multiset.replicate n₁ 𝔭 + Multiset.replicate n₂ (Ideal.map (σ : R →+* R) 𝔭) := by
    ext Q
    rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
    by_cases hQ1 : Q = 𝔭
    · subst hQ1; simp [n₁, h𝔭ne_map]
    · by_cases hQ2 : Q = Ideal.map (σ : R →+* R) 𝔭
      · subst hQ2; simp [n₂, h𝔭ne_map.symm]
      · simp only [Ne.symm hQ1, Ne.symm hQ2, ↓reduceIte, add_zero]
        refine Multiset.count_eq_zero.mpr fun hmem ↦ ?_
        have hdvdQ : Q ∣ 𝔭 ^ 2 * (Ideal.map (σ : R →+* R) 𝔭) ^ 2 := by
          rw [← mul_pow, ← hI_prod]
          exact dvd_trans (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem)
            (dvd_mul_right _ _)
        have hQp := UniqueFactorizationMonoid.prime_of_normalized_factor Q hmem
        rcases hQp.dvd_mul.mp hdvdQ with h1 | h2
        · exact hQ1 (associated_iff_eq.mp (hQp.associated_of_dvd h𝔭_prime (hQp.dvd_of_dvd_pow h1)))
        · exact hQ2 (associated_iff_eq.mp
            (hQp.associated_of_dvd hσ𝔭_prime (hQp.dvd_of_dvd_pow h2)))
  have hI_eq : I = 𝔭 ^ n₁ * (Ideal.map (σ : R →+* R) 𝔭) ^ n₂ := by
    rw [← Ideal.prod_normalizedFactors_eq_self hI_ne, hfac_eq, Multiset.prod_add,
      Multiset.prod_replicate, Multiset.prod_replicate]
  have hnorm_pow : p ^ 2 = p ^ (n₁ + n₂) := by
    have hn := congrArg Ideal.absNorm hI_eq
    rw [hInorm, map_mul, map_pow, map_pow, h𝔭norm, hσ𝔭_norm, ← pow_add] at hn
    exact hn
  have hsum : n₁ + n₂ = 2 := (Nat.pow_right_injective hp.two_le) hnorm_pow.symm
  have hzero : n₁ = 0 ∨ n₂ = 0 := by
    by_contra hpos
    push Not at hpos
    exact hnot_both
      ⟨UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors
        (Multiset.count_pos.mp (Nat.pos_of_ne_zero hpos.1)),
       UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors
        (Multiset.count_pos.mp (Nat.pos_of_ne_zero hpos.2))⟩
  rcases hzero with h0 | h0
  · right; rw [h0, zero_add] at hsum; rw [hI_eq, h0, hsum, pow_zero, one_mul]
  · left; rw [h0, add_zero] at hsum; rw [hI_eq, h0, hsum, pow_zero, mul_one]

/-- Existence and uniqueness of the canonical prime-denominator solution `(a, b, p)` when
`IsSplitOddPrime D p` and `Cl(𝓞 K)` is elementary 2-abelian. -/
theorem existsUnique_canonPrimeSolution {D p : ℕ} [NeZero D] (hsf : Squarefree D)
    (hmod : D % 4 = 1 ∨ D % 4 = 2)
    (hCl : ∀ x : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)), x ^ 2 = 1)
    (hp : IsSplitOddPrime D p) :
    ∃! ab : ℕ × ℕ, IsCanonPrimeSolution D ab.1 ab.2 p := by
  obtain ⟨𝔭, h𝔭p, h𝔭ne, -, h𝔭norm, h𝔭ne_map, hmul⟩ := exists_split_prime_pair D p hp
  set σ := ringOfIntegersQuadraticConj (minpoly_sqrtNegNat D) (adjoin_sqrtNegNat D)
  have hsq_princ : (𝔭 ^ 2).IsPrincipal := by
    rw [← ClassGroup.mk0_eq_one_iff (pow_mem (mem_nonZeroDivisors_iff_ne_zero.mpr h𝔭ne) 2)]
    have hpow : (⟨𝔭 ^ 2, pow_mem (mem_nonZeroDivisors_iff_ne_zero.mpr h𝔭ne) 2⟩ :
        (Ideal (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)))⁰) =
        ⟨𝔭, mem_nonZeroDivisors_iff_ne_zero.mpr h𝔭ne⟩ ^ 2 := rfl
    rw [hpow, map_pow]
    exact hCl (ClassGroup.mk0 ⟨𝔭, mem_nonZeroDivisors_iff_ne_zero.mpr h𝔭ne⟩)
  obtain ⟨α, hα'⟩ := hsq_princ.principal
  have hα : 𝔭 ^ 2 = Ideal.span {α} := hα'
  obtain ⟨a, b, rfl⟩ := exists_intOfCoords D hsf hmod α
  have hnorm_eq : (a ^ 2 + (D : ℤ) * b ^ 2).natAbs = p ^ 2 := by
    rw [← absNorm_span_intOfCoords, ← hα, map_pow, h𝔭norm]
  have hsq_nat : a.natAbs ^ 2 + D * b.natAbs ^ 2 = p ^ 2 := by
    have hZ : a ^ 2 + (D : ℤ) * b ^ 2 = (p : ℤ) ^ 2 := by
      have := Int.natAbs_of_nonneg (by positivity : 0 ≤ a ^ 2 + (D : ℤ) * b ^ 2)
      rw [hnorm_eq] at this; exact_mod_cast this.symm
    have h1 : (a.natAbs : ℤ) ^ 2 + (D : ℤ) * (b.natAbs : ℤ) ^ 2 = (p : ℤ) ^ 2 := by
      rw [Int.natAbs_sq, Int.natAbs_sq]; exact hZ
    exact_mod_cast h1
  have hb0 : b.natAbs ≠ 0 := by
    intro hb
    have ha_p : a.natAbs = p := Nat.pow_left_injective two_ne_zero (by simpa [hb] using hsq_nat)
    have hspan_p : Ideal.span {intOfCoords D a b} =
        Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))} := by
      have hbZ : b = 0 := Int.natAbs_eq_zero.mp hb
      rcases Int.natAbs_eq_natAbs_iff.mp (ha_p.trans (Int.natAbs_natCast p).symm) with h1 | h1
      · simp [intOfCoords, hbZ, h1]
      · rw [show intOfCoords D a b = -((p : 𝓞 _) : _) by
          apply RingOfIntegers.coe_injective
          simp [coe_intOfCoords, hbZ, h1], Ideal.span_singleton_neg]
    have h2 : 𝔭 * 𝔭 = 𝔭 * Ideal.map σ 𝔭 := by rw [← sq, hα, hspan_p, hmul]
    exact h𝔭ne_map (mul_left_cancel₀ h𝔭ne h2).symm
  have ha0 : a.natAbs ≠ 0 := by
    intro ha
    have hDb : D * b.natAbs ^ 2 = p ^ 2 := by simpa [ha] using hsq_nat
    by_cases hD1 : D = 1
    · subst hD1
      have hb_p : b.natAbs = p := Nat.pow_left_injective two_ne_zero (by simpa using hDb)
      have haZ : a = 0 := Int.natAbs_eq_zero.mp ha
      have hunit : intOfCoords 1 a b = (b : 𝓞 _) * sqrtNegNat 1 := by
        apply RingOfIntegers.coe_injective
        rw [map_mul, map_intCast, ← RingOfIntegers.coe_eq_algebraMap,
          ← RingOfIntegers.coe_eq_algebraMap, coe_intOfCoords, coe_sqrtNegNat, haZ]
        ext <;> simp
      have hu : IsUnit (sqrtNegNat 1) := IsUnit.of_mul_eq_one (-sqrtNegNat 1)
        (RingOfIntegers.coe_injective (by
          rw [map_mul, map_neg, map_one, ← RingOfIntegers.coe_eq_algebraMap, coe_sqrtNegNat]
          ext <;> simp))
      have hspan_p : Ideal.span {intOfCoords 1 a b} =
          Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0))} := by
        rw [hunit, Ideal.span_singleton_mul_right_unit hu]
        rcases Int.natAbs_eq_natAbs_iff.mp (hb_p.trans (Int.natAbs_natCast p).symm) with h1 | h1
        · simp [h1]
        · rw [h1, Int.cast_neg, Ideal.span_singleton_neg]; simp
      have h2 : 𝔭 * 𝔭 = 𝔭 * Ideal.map σ 𝔭 := by rw [← sq, hα, hspan_p, hmul]
      exact h𝔭ne_map (mul_left_cancel₀ h𝔭ne h2).symm
    · have hb_dvd : b.natAbs ∣ p :=
        (Nat.pow_dvd_pow_iff two_ne_zero).mp ⟨D, by rw [← hDb, mul_comm]⟩
      rcases (Nat.dvd_prime hp.1).mp hb_dvd with hb1 | hbp
      · rw [hb1, one_pow, mul_one] at hDb
        exact hp.1.not_isUnit (hsf p ⟨1, by rw [hDb, sq, mul_one]⟩)
      · have hDb' : D * p ^ 2 = 1 * p ^ 2 := by rw [hbp] at hDb; simpa using hDb
        exact hD1 (Nat.mul_right_cancel (pow_pos hp.1.pos 2) hDb')
  have hcop : Nat.Coprime a.natAbs b.natAbs := by
    by_contra hnc
    set g := Nat.gcd a.natAbs b.natAbs
    have hg0 : g ≠ 0 := fun hz ↦ by
      have hga := Nat.gcd_dvd_left a.natAbs b.natAbs
      change g ∣ a.natAbs at hga
      rw [hz, zero_dvd_iff] at hga; exact ha0 hga
    let q := g.minFac
    have hq : q.Prime := Nat.minFac_prime (by have : g ≠ 1 := hnc; omega)
    have hqa : q ∣ a.natAbs := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_left _ _)
    have hqb : q ∣ b.natAbs := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_right _ _)
    have hq_dvd_p : q ∣ p := (Nat.pow_dvd_pow_iff two_ne_zero).mp (by
      rw [← hsq_nat]
      exact dvd_add (pow_dvd_pow_of_dvd hqa 2)
        (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hqb 2) D))
    have hqp : q = p := ((Nat.dvd_prime hp.1).mp hq_dvd_p).resolve_left hq.ne_one
    subst hqp
    have hle : 𝔭 ^ 2 ≤ 𝔭 * Ideal.map σ 𝔭 := by
      rw [hmul, hα, Ideal.span_singleton_le_span_singleton, natCast_dvd_intOfCoords_iff D hsf hmod]
      exact ⟨Int.natCast_dvd.mpr hqa, Int.natCast_dvd.mpr hqb⟩
    have hσ_dvd : Ideal.map σ 𝔭 ∣ 𝔭 :=
      (mul_dvd_mul_iff_left h𝔭ne).mp (by rw [← sq]; exact Ideal.dvd_iff_le.mpr hle)
    have hσ_prime : Prime (Ideal.map (σ : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0) →+*
        𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) 𝔭) := by
      rw [← RingEquiv.toRingHom_eq_coe]
      exact Ideal.map_prime_of_equiv σ (Ideal.prime_of_isPrime h𝔭ne h𝔭p) h𝔭ne
    exact h𝔭ne_map (associated_iff_eq.mp (hσ_prime.associated_of_dvd
      (Ideal.prime_of_isPrime h𝔭ne h𝔭p) hσ_dvd))
  have hsol_orig : IsNormalizedPellSolution D a.natAbs b.natAbs p := by
    rw [isNormalizedPellSolution_iff, gcd_eq_one_iff_coprime_of_sq_add_mul_sq hsq_nat]
    exact ⟨Nat.pos_of_ne_zero ha0, Nat.pos_of_ne_zero hb0, hp.1.pos, hsq_nat, hcop⟩
  let a₀ := if D = 1 ∧ b.natAbs < a.natAbs then b.natAbs else a.natAbs
  let b₀ := if D = 1 ∧ b.natAbs < a.natAbs then a.natAbs else b.natAbs
  have hcanon : IsCanonPrimeSolution D a₀ b₀ p := by
    rw [isCanonPrimeSolution_iff]
    dsimp only [a₀, b₀]
    split_ifs with hswap
    · have hsq_swap : b.natAbs ^ 2 + 1 * a.natAbs ^ 2 = p ^ 2 := by
        rw [one_mul, add_comm]; simpa [hswap.1] using hsol_orig.2.2.2.1
      rw [hswap.1]
      refine ⟨⟨hsol_orig.2.1, hsol_orig.1, hsol_orig.2.2.1, hsq_swap, ?_⟩, fun _ ↦ hswap.2.le⟩
      rw [gcd_eq_one_iff_coprime_of_sq_add_mul_sq hsq_swap]
      exact hcop.symm
    · exact ⟨hsol_orig, fun hD1 ↦ by push Not at hswap; exact hswap hD1⟩
  refine ⟨(a₀, b₀), hcanon, ?_⟩
  rintro ⟨a₁, b₁⟩ h₁
  have pick_sign : ∀ x y : ℕ, IsNormalizedPellSolution D x y p →
      ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ Ideal.span {intOfCoords D x (s * y)} = 𝔭 ^ 2 := by
    intro x y hxy
    rcases prime_dvd_span_intOfCoords_dichotomy hsf hmod h𝔭p h𝔭ne h𝔭norm hp.1 h𝔭ne_map hmul hxy
      with hL | hR
    · exact ⟨1, Or.inl rfl, by simpa using hL⟩
    · refine ⟨-1, Or.inr rfl, ?_⟩
      let R := 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)
      have hmap : Ideal.span {intOfCoords D x (-1 * y)} =
          Ideal.map (σ : R →+* R) (Ideal.span {intOfCoords D x y}) := by
        rw [Ideal.map_span, Set.image_singleton, RingHom.coe_coe]
        dsimp only [σ]
        rw [ringOfIntegersQuadraticConj_intOfCoords, neg_one_mul]
      have hinv : Ideal.map (σ : R →+* R) (Ideal.map (σ : R →+* R) 𝔭) = 𝔭 := by
        rw [Ideal.map_map,
          show (σ : R →+* R).comp (σ : R →+* R) = RingHom.id _ from
            RingHom.ext (fun x ↦ ringOfIntegersQuadraticConj_involutive
              (minpoly_sqrtNegNat D) (adjoin_sqrtNegNat D) x), Ideal.map_id]
      rw [hmap, hR, Ideal.map_pow]
      exact congrArg (· ^ 2) hinv
  obtain ⟨s₁, hs₁, hsp₁⟩ := pick_sign a₁ b₁ h₁.1
  obtain ⟨s₀, hs₀, hsp₀⟩ := pick_sign a₀ b₀ hcanon.1
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp (hsp₁.trans hsp₀.symm)
  suffices hpair : (a₁ = a₀ ∧ b₁ = b₀) ∨ (D = 1 ∧ a₁ = b₀ ∧ b₁ = a₀) by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨hD1, rfl, rfl⟩
    · rfl
    · have h1le : b₀ ≤ a₀ := h₁.2 hD1
      have h0le : a₀ ≤ b₀ := hcanon.2 hD1
      have h_eq : a₀ = b₀ := le_antisymm h0le h1le
      exact Prod.ext h_eq.symm h_eq
  have abs_s : ∀ s : ℤ, ∀ y : ℕ, (s = 1 ∨ s = -1) → (s * (y : ℤ)).natAbs = y := by
    rintro s y (rfl | rfl) <;> simp
  by_cases hD1 : D = 1
  · subst hD1
    rcases units_eq_of_one u with rfl | rfl | hu_i | hu_ni
    · rw [Units.val_one, mul_one] at hu
      obtain ⟨ha, hb⟩ := intOfCoords_injective 1 hu
      exact Or.inl ⟨by exact_mod_cast ha, by
        have := congrArg Int.natAbs hb; rwa [abs_s s₁ b₁ hs₁, abs_s s₀ b₀ hs₀] at this⟩
    · rw [Units.val_neg, Units.val_one, mul_neg, mul_one, neg_intOfCoords] at hu
      obtain ⟨ha, hb⟩ := intOfCoords_injective 1 hu
      have ha' := congrArg Int.natAbs ha; have hb' := congrArg Int.natAbs hb
      rw [Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_natCast] at ha'
      rw [Int.natAbs_neg, abs_s s₁ b₁ hs₁, abs_s s₀ b₀ hs₀] at hb'
      exact Or.inl ⟨ha', hb'⟩
    · rw [hu_i, mul_comm _ (sqrtNegNat 1), sqrtNegNat_one_mul_intOfCoords] at hu
      obtain ⟨ha, hb⟩ := intOfCoords_injective 1 hu
      have ha' := congrArg Int.natAbs ha; have hb' := congrArg Int.natAbs hb
      rw [Int.natAbs_neg, abs_s s₁ b₁ hs₁, Int.natAbs_natCast] at ha'
      rw [abs_s s₀ b₀ hs₀, Int.natAbs_natCast] at hb'
      exact Or.inr ⟨rfl, hb', ha'⟩
    · rw [hu_ni, mul_neg, mul_comm _ (sqrtNegNat 1), sqrtNegNat_one_mul_intOfCoords,
        neg_intOfCoords, neg_neg] at hu
      obtain ⟨ha, hb⟩ := intOfCoords_injective 1 hu
      have ha' := congrArg Int.natAbs ha; have hb' := congrArg Int.natAbs hb
      rw [abs_s s₁ b₁ hs₁, Int.natAbs_natCast] at ha'
      rw [Int.natAbs_neg, abs_s s₀ b₀ hs₀, Int.natAbs_natCast] at hb'
      exact Or.inr ⟨rfl, hb', ha'⟩
  · have hDgt : 1 < D := by have := NeZero.pos D; omega
    rcases units_eq_one_or_neg_one_of_one_lt D hDgt hsf hmod u with rfl | rfl
    · rw [Units.val_one, mul_one] at hu
      obtain ⟨ha, hb⟩ := intOfCoords_injective D hu
      exact Or.inl ⟨by exact_mod_cast ha, by
        have := congrArg Int.natAbs hb; rwa [abs_s s₁ b₁ hs₁, abs_s s₀ b₀ hs₀] at this⟩
    · rw [Units.val_neg, Units.val_one, mul_neg, mul_one, neg_intOfCoords] at hu
      obtain ⟨ha, hb⟩ := intOfCoords_injective D hu
      have ha' := congrArg Int.natAbs ha; have hb' := congrArg Int.natAbs hb
      rw [Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_natCast] at ha'
      rw [Int.natAbs_neg, abs_s s₁ b₁ hs₁, abs_s s₀ b₀ hs₀] at hb'
      exact Or.inl ⟨ha', hb'⟩


end PrimeSolutions
/-! ### Prime generators, ideal valuation homomorphism, and group decomposition -/

section GroupDecomposition

variable {D : ℕ} [NeZero D] (hsf : Squarefree D) (hmod : D % 4 = 1 ∨ D % 4 = 2)
  (hCl : ∀ x : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)), x ^ 2 = 1)

/-- The canonical pair `(a_p, b_p)` solving `a_p^2 + D b_p^2 = p^2` at a split odd prime `p`. -/
noncomputable def canonPrimeSol (p : {p : ℕ // IsSplitOddPrime D p}) : ℕ × ℕ :=
  Classical.choose (existsUnique_canonPrimeSolution hsf hmod hCl p.property).exists

theorem canonPrimeSol_spec (p : {p : ℕ // IsSplitOddPrime D p}) :
    IsCanonPrimeSolution D (canonPrimeSol hsf hmod hCl p).1
      (canonPrimeSol hsf hmod hCl p).2 p.val :=
  Classical.choose_spec (existsUnique_canonPrimeSolution hsf hmod hCl p.property).exists

/-- The canonical prime generator `ζ_p = (a_p + b_p √(-D)) / p` in `G_D(ℚ)`. -/
noncomputable def splitPrimeGen (p : {p : ℕ // IsSplitOddPrime D p}) :
    unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0) :=
  ofPellSolution D (canonPrimeSol hsf hmod hCl p).1 (canonPrimeSol hsf hmod hCl p).2 p.val
    (canonPrimeSol_spec hsf hmod hCl p).1

@[simp] theorem reducedDenom_splitPrimeGen (p : {p : ℕ // IsSplitOddPrime D p}) :
    reducedDenom (splitPrimeGen hsf hmod hCl p : QuadraticAlgebra ℚ (-(D : ℚ)) 0) = p.val := by
  simp [splitPrimeGen]

@[simp] theorem reducedRe_splitPrimeGen (p : {p : ℕ // IsSplitOddPrime D p}) :
    reducedRe (splitPrimeGen hsf hmod hCl p : QuadraticAlgebra ℚ (-(D : ℚ)) 0) =
      (canonPrimeSol hsf hmod hCl p).1 := by simp [splitPrimeGen]

@[simp] theorem reducedIm_splitPrimeGen (p : {p : ℕ // IsSplitOddPrime D p}) :
    reducedIm (splitPrimeGen hsf hmod hCl p : QuadraticAlgebra ℚ (-(D : ℚ)) 0) =
      (canonPrimeSol hsf hmod hCl p).2 := by simp [splitPrimeGen]

theorem exists_splitPrimeIdeal_data (p : {p : ℕ // IsSplitOddPrime D p}) :
    ∃ 𝔭 : Ideal (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)),
      𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ 𝔭.LiesOver (Ideal.span {(p.val : ℤ)}) ∧ Ideal.absNorm 𝔭 = p.val ∧
        Ideal.map (ringOfIntegersQuadraticConj (minpoly_sqrtNegNat D) (adjoin_sqrtNegNat D)) 𝔭 ≠ 𝔭 ∧
        𝔭 * Ideal.map
          (ringOfIntegersQuadraticConj (minpoly_sqrtNegNat D) (adjoin_sqrtNegNat D)) 𝔭 =
          Ideal.span {(p.val : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))} ∧
        Ideal.span (Set.singleton (intOfCoords D (canonPrimeSol hsf hmod hCl p).1
          (canonPrimeSol hsf hmod hCl p).2)) = 𝔭 ^ 2 := by
  obtain ⟨𝔭, h𝔭p, h𝔭ne, h𝔭lo, h𝔭norm, hne_map, hmul⟩ := exists_split_prime_pair D p.val p.property
  set σ := ringOfIntegersQuadraticConj (minpoly_sqrtNegNat D) (adjoin_sqrtNegNat D)
  rcases prime_dvd_span_intOfCoords_dichotomy hsf hmod h𝔭p h𝔭ne h𝔭norm p.property.1 hne_map hmul
      (canonPrimeSol_spec hsf hmod hCl p).1 with hL | hR
  · exact ⟨𝔭, h𝔭p, h𝔭ne, h𝔭lo, h𝔭norm, hne_map, hmul, hL⟩
  · let R := 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)
    have hσ_ne : Ideal.map (σ : R →+* R) 𝔭 ≠ ⊥ := by
      rw [ne_eq, Ideal.map_eq_bot_iff_of_injective σ.injective]
      exact h𝔭ne
    have hσ_lo : (Ideal.map (σ : R →+* R) 𝔭).LiesOver (Ideal.span {(p.val : ℤ)}) :=
      Ideal.LiesOver.of_eq_map_equiv (Ideal.span {(p.val : ℤ)}) σ.toIntAlgEquiv rfl
    have hσ_norm : Ideal.absNorm (Ideal.map (σ : R →+* R) 𝔭) = p.val := by
      have hm := congrArg Ideal.absNorm hmul
      rw [map_mul, h𝔭norm, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank,
        finrank_eq_two, sq] at hm
      exact Nat.mul_left_cancel p.property.1.pos hm
    have hinv : Ideal.map (σ : R →+* R) (Ideal.map (σ : R →+* R) 𝔭) = 𝔭 := by
      rw [Ideal.map_map,
        show (σ : R →+* R).comp (σ : R →+* R) = RingHom.id _ from
          RingHom.ext (fun x ↦ ringOfIntegersQuadraticConj_involutive
            (minpoly_sqrtNegNat D) (adjoin_sqrtNegNat D) x), Ideal.map_id]
    exact ⟨Ideal.map (σ : R →+* R) 𝔭, inferInstance, hσ_ne, hσ_lo, hσ_norm,
      by rw [hinv]; exact hne_map.symm, by rw [hinv, mul_comm]; exact hmul, hR⟩

/-- The chosen prime ideal `𝔭_p` above `p` satisfying `span {a_p + b_p √(-D)} = 𝔭_p ^ 2`. -/
noncomputable def splitPrimeIdeal (p : {p : ℕ // IsSplitOddPrime D p}) :
    Ideal (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) :=
  Classical.choose (exists_splitPrimeIdeal_data hsf hmod hCl p)

theorem splitPrimeIdeal_isPrime (p : {p : ℕ // IsSplitOddPrime D p}) :
    (splitPrimeIdeal hsf hmod hCl p).IsPrime :=
  (Classical.choose_spec (exists_splitPrimeIdeal_data hsf hmod hCl p)).1

theorem splitPrimeIdeal_ne_bot (p : {p : ℕ // IsSplitOddPrime D p}) :
    splitPrimeIdeal hsf hmod hCl p ≠ ⊥ :=
  (Classical.choose_spec (exists_splitPrimeIdeal_data hsf hmod hCl p)).2.1

theorem splitPrimeIdeal_liesOver (p : {p : ℕ // IsSplitOddPrime D p}) :
    (splitPrimeIdeal hsf hmod hCl p).LiesOver (Ideal.span {(p.val : ℤ)}) :=
  (Classical.choose_spec (exists_splitPrimeIdeal_data hsf hmod hCl p)).2.2.1

@[simp] theorem absNorm_splitPrimeIdeal (p : {p : ℕ // IsSplitOddPrime D p}) :
    Ideal.absNorm (splitPrimeIdeal hsf hmod hCl p) = p.val :=
  (Classical.choose_spec (exists_splitPrimeIdeal_data hsf hmod hCl p)).2.2.2.1

theorem map_conj_splitPrimeIdeal_ne (p : {p : ℕ // IsSplitOddPrime D p}) :
    Ideal.map (ringOfIntegersQuadraticConj (minpoly_sqrtNegNat D) (adjoin_sqrtNegNat D))
      (splitPrimeIdeal hsf hmod hCl p) ≠ splitPrimeIdeal hsf hmod hCl p :=
  (Classical.choose_spec (exists_splitPrimeIdeal_data hsf hmod hCl p)).2.2.2.2.1

theorem splitPrimeIdeal_mul_map_conj (p : {p : ℕ // IsSplitOddPrime D p}) :
    splitPrimeIdeal hsf hmod hCl p *
      Ideal.map (ringOfIntegersQuadraticConj (minpoly_sqrtNegNat D) (adjoin_sqrtNegNat D))
        (splitPrimeIdeal hsf hmod hCl p) =
      Ideal.span {(p.val : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))} :=
  (Classical.choose_spec (exists_splitPrimeIdeal_data hsf hmod hCl p)).2.2.2.2.2.1

theorem span_canonPrimeSol_eq_sq (p : {p : ℕ // IsSplitOddPrime D p}) :
    Ideal.span (Set.singleton (intOfCoords D (canonPrimeSol hsf hmod hCl p).1
      (canonPrimeSol hsf hmod hCl p).2)) = (splitPrimeIdeal hsf hmod hCl p) ^ 2 :=
  (Classical.choose_spec (exists_splitPrimeIdeal_data hsf hmod hCl p)).2.2.2.2.2.2

theorem splitPrimeIdeal_injective :
    Function.Injective (splitPrimeIdeal hsf hmod hCl) := fun p q hpq ↦ by
  apply Subtype.ext; simpa using congrArg Ideal.absNorm hpq

theorem splitPrimeIdeal_ne_map_conj_any (p q : {p : ℕ // IsSplitOddPrime D p}) :
    splitPrimeIdeal hsf hmod hCl p ≠
      Ideal.map (ringOfIntegersQuadraticConj (minpoly_sqrtNegNat D) (adjoin_sqrtNegNat D))
        (splitPrimeIdeal hsf hmod hCl q) := by
  intro heq
  have hpq : p = q := by
    apply Subtype.ext
    have hn := congrArg Ideal.absNorm heq
    have hm := congrArg Ideal.absNorm (splitPrimeIdeal_mul_map_conj hsf hmod hCl q)
    rw [map_mul, absNorm_splitPrimeIdeal, Ideal.absNorm_span_natCast,
      NumberField.RingOfIntegers.rank, finrank_eq_two, sq] at hm
    have hq_norm := Nat.mul_left_cancel q.property.1.pos hm
    rwa [absNorm_splitPrimeIdeal, hq_norm] at hn
  subst hpq
  exact (map_conj_splitPrimeIdeal_ne hsf hmod hCl p) heq.symm


end GroupDecomposition
end QuadraticAlgebra
