/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Ideal.TrivSqZeroExt.IdealStructure
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.SetTheory.Cardinal.Basic

import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Ideal Lattice Classification, Countability, and Idealization Separation over DVRs

For a commutative ring `R`, this module first establishes the canonical `R`-linear isomorphism
`R ≃ₗ[R] Ideal.span {x}` and homomorphism evaluation equivalence
`(Ideal.span {x} →ₗ[R] M) ≃ₗ[R] M` for any non-zero-divisor `x ∈ nonZeroDivisors R` and `R`-module
`M`.

Specializing to a discrete valuation ring `R` with maximal ideal `IsLocalRing.maximalIdeal R` and
residue field `IsLocalRing.ResidueField R`, it then proves:
- Every power `IsLocalRing.maximalIdeal R ^ n` (`n : ℕ`) is nonzero, the map
  `n ↦ IsLocalRing.maximalIdeal R ^ n` is injective, and every nonzero ideal of `R` equals
  `IsLocalRing.maximalIdeal R ^ n` for a unique `n : ℕ`.
- The poset `{I : Ideal R // I ≠ ⊥}` of nonzero ideals of `R` ordered by inclusion is order
  isomorphic to `ℕᵒᵈ` (`PaperLib.IsDiscreteValuationRing.nonzeroIdealOrderIsoNatDual`).
- Both `Ideal R` and `{I : Ideal R // I ≠ ⊥}` are countably infinite of cardinality `ℵ₀`, and
  `IsLocalRing.maximalIdeal R →ₗ[R] IsLocalRing.ResidueField R` is `R`-linearly isomorphic to
  `IsLocalRing.ResidueField R` (`PaperLib.IsDiscreteValuationRing.homMaximalIdealResidueEquiv`).
- For the trivial square-zero extension `TrivSqZeroExt R R`, the family
  `CommRing.annihilatingNonzeroProperIdeals (TrivSqZeroExt R R)` has cardinality `ℵ₀`; when
  `IsLocalRing.ResidueField R` is uncountable (`ℵ₀ < #(IsLocalRing.ResidueField R)`),
  `#(CommRing.annihilatingNonzeroProperIdeals (TrivSqZeroExt R R)) <
    #(CommRing.nonzeroProperIdeals (TrivSqZeroExt R R))`, so `TrivSqZeroExt R R` fails
  `CommRing.BehboodiRakeeiProperty`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Ideal.spanSingletonLinearEquiv`, `PaperLib.Ideal.spanSingletonHomEquiv`: `R`-module
  isomorphism `R ≃ₗ[R] Ideal.span {x}` and evaluation equivalence `(Ideal.span {x} →ₗ[R] M) ≃ₗ[R] M`
  for `x ∈ nonZeroDivisors R`.
- `PaperLib.IsDiscreteValuationRing.nonzeroIdealOrderIsoNatDual`: order isomorphism
  `{I : Ideal R // I ≠ ⊥} ≃o ℕᵒᵈ` for a discrete valuation ring `R`.
- `PaperLib.IsDiscreteValuationRing.instCountableIdeal`,
  `PaperLib.IsDiscreteValuationRing.instCountableNonzeroIdeal`,
  `PaperLib.IsDiscreteValuationRing.instInfiniteNonzeroIdeal`,
  `PaperLib.IsDiscreteValuationRing.instInfiniteIdeal`: countability and infinitude scoped
  instances on `Ideal R` and `{I : Ideal R // I ≠ ⊥}`.
- `PaperLib.IsDiscreteValuationRing.homMaximalIdealResidueEquiv`: `R`-linear equivalence
  `(IsLocalRing.maximalIdeal R →ₗ[R] IsLocalRing.ResidueField R) ≃ₗ[R]
    IsLocalRing.ResidueField R`.

## Main results

- `PaperLib.IsDiscreteValuationRing.maximalIdeal_pow_ne_bot`,
  `PaperLib.IsDiscreteValuationRing.maximalIdeal_pow_injective`,
  `PaperLib.IsDiscreteValuationRing.nonzeroIdeal_eq_maximalIdeal_pow`: classification of nonzero
  ideals of a discrete valuation ring as powers of `IsLocalRing.maximalIdeal R`.
- `PaperLib.IsDiscreteValuationRing.card_nonzeroIdeal`,
  `PaperLib.IsDiscreteValuationRing.card_ideal`: `ℵ₀` cardinality of `{I : Ideal R // I ≠ ⊥}` and
  `Ideal R`.
- `PaperLib.IsDiscreteValuationRing.card_annihilatingNonzeroProperIdeals_trivSqZeroExt`,
  `PaperLib.IsDiscreteValuationRing.card_annihilating_lt_card_nonzeroProperIdeals_trivSqZeroExt`,
  `PaperLib.IsDiscreteValuationRing.not_behboodiRakeeiProperty_trivSqZeroExt`: cardinality
  separation and refutation of `CommRing.BehboodiRakeeiProperty` for `TrivSqZeroExt R R` when
  `IsLocalRing.ResidueField R` is uncountable.

## References

- M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Addison-Wesley, 1969,
  Chapter 9 (Discrete valuation rings).
- H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1987,
  ISBN 978-0-521-36764-6, doi:10.1017/cbo9781139171762.
- D. D. Anderson and M. Winders, *Idealization of a module*, J. Commutative Algebra 1 (2009),
  no. 1, 3–56, doi:10.1216/jca-2009-1-1-3.
* Reza Nikandish, *Ideal Structures in Idealizations and Cardinalities of Annihilating Ideals*,
  arXiv:2609.25157 (2026) (source licensed under CC BY 4.0).
-/

public section

universe u v

open Cardinal

namespace PaperLib

namespace Ideal

section PrincipalIdeal

/-- For a non-zero-divisor `x` in a commutative ring `R`, multiplication by `x` induces an
`R`-linear isomorphism `R ≃ₗ[R] Ideal.span {x}`. -/
@[expose] noncomputable def spanSingletonLinearEquiv {R : Type u} [CommRing R] {x : R}
    (hx : x ∈ nonZeroDivisors R) : R ≃ₗ[R] Ideal.span {x} :=
  LinearEquiv.ofBijective
    ((LinearMap.toSpanSingleton R R x).codRestrict (Ideal.span {x})
      fun r ↦ Ideal.mul_mem_left _ r (Ideal.subset_span rfl))
    ⟨fun r₁ r₂ h ↦ by
      have h' : r₁ * x = r₂ * x := congrArg Subtype.val h
      rw [← sub_eq_zero, ← sub_mul, mul_right_mem_nonZeroDivisors_eq_zero_iff hx,
        sub_eq_zero] at h'
      exact h',
     fun ⟨_, hy⟩ ↦ by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hy
      exact ⟨r, Subtype.ext (mul_comm r x)⟩⟩

/-- Definitional unfolding of `Ideal.spanSingletonLinearEquiv`. -/
theorem spanSingletonLinearEquiv_def {R : Type u} [CommRing R] {x : R}
    (hx : x ∈ nonZeroDivisors R) :
    (spanSingletonLinearEquiv hx : R →ₗ[R] Ideal.span {x}) =
      (LinearMap.toSpanSingleton R R x).codRestrict (Ideal.span {x})
        fun r ↦ Ideal.mul_mem_left _ r (Ideal.subset_span rfl) :=
  rfl

/-- Applying `Ideal.spanSingletonLinearEquiv` to `r : R` yields `⟨r * x, _⟩`. -/
@[simp, grind =]
theorem spanSingletonLinearEquiv_apply {R : Type u} [CommRing R] {x : R}
    (hx : x ∈ nonZeroDivisors R) (r : R) :
    spanSingletonLinearEquiv hx r = ⟨r * x, Ideal.mul_mem_left _ r (Ideal.subset_span rfl)⟩ :=
  rfl

/-- Applying `(Ideal.spanSingletonLinearEquiv hx).symm` to `⟨r * x, hr⟩` recovers `r`. -/
@[simp, grind =]
theorem spanSingletonLinearEquiv_symm_mul {R : Type u} [CommRing R] {x : R}
    (hx : x ∈ nonZeroDivisors R) (r : R) (hr : r * x ∈ Ideal.span {x}) :
    (spanSingletonLinearEquiv hx).symm ⟨r * x, hr⟩ = r := by
  have h : (⟨r * x, hr⟩ : Ideal.span {x}) = spanSingletonLinearEquiv hx r :=
    Subtype.ext rfl
  rw [h, LinearEquiv.symm_apply_apply]

/-- For a non-zero-divisor `x` in a commutative ring `R` and an `R`-module `M`, evaluation at the
generator `x` induces an `R`-linear isomorphism `(Ideal.span {x} →ₗ[R] M) ≃ₗ[R] M`. -/
@[expose] noncomputable def spanSingletonHomEquiv {R : Type u} [CommRing R] {M : Type v}
    [AddCommGroup M] [Module R M] {x : R} (hx : x ∈ nonZeroDivisors R) :
    (Ideal.span {x} →ₗ[R] M) ≃ₗ[R] M :=
  ((spanSingletonLinearEquiv hx).symm.congrLeft M R).trans (LinearMap.ringLmapEquivSelf R R M)

/-- Definitional unfolding of `Ideal.spanSingletonHomEquiv`. -/
theorem spanSingletonHomEquiv_def {R : Type u} [CommRing R] {M : Type v}
    [AddCommGroup M] [Module R M] {x : R} (hx : x ∈ nonZeroDivisors R) :
    spanSingletonHomEquiv (M := M) hx =
      ((spanSingletonLinearEquiv hx).symm.congrLeft M R).trans
        (LinearMap.ringLmapEquivSelf R R M) :=
  rfl

/-- Applying `Ideal.spanSingletonHomEquiv` evaluates a linear map `φ : Ideal.span {x} →ₗ[R] M` at
the generator `⟨x, Submodule.mem_span_singleton_self x⟩`. -/
@[simp, grind =]
theorem spanSingletonHomEquiv_apply {R : Type u} [CommRing R] {M : Type v}
    [AddCommGroup M] [Module R M] {x : R} (hx : x ∈ nonZeroDivisors R)
    (φ : Ideal.span {x} →ₗ[R] M) :
    spanSingletonHomEquiv hx φ = φ ⟨x, Submodule.mem_span_singleton_self x⟩ := by
  change φ ((spanSingletonLinearEquiv hx).symm.symm 1) = φ ⟨x, Submodule.mem_span_singleton_self x⟩
  rw [LinearEquiv.symm_symm]
  exact congrArg φ (Subtype.ext (one_mul x))

/-- Applying `(PaperLib.Ideal.spanSingletonHomEquiv hx).symm` to `m : M` yields the linear map
sending `y : Ideal.span {x}` to `(PaperLib.Ideal.spanSingletonLinearEquiv hx).symm y • m`. -/
@[simp, grind =]
theorem spanSingletonHomEquiv_symm_apply {R : Type u} [CommRing R] {M : Type v}
    [AddCommGroup M] [Module R M] {x : R} (hx : x ∈ nonZeroDivisors R)
    (m : M) (y : Ideal.span {x}) :
    (spanSingletonHomEquiv hx).symm m y = (spanSingletonLinearEquiv hx).symm y • m :=
  rfl

end PrincipalIdeal

end Ideal

namespace IsDiscreteValuationRing

open _root_.IsDiscreteValuationRing

section IdealClassification

/-- Every power of the maximal ideal of a discrete valuation ring is nonzero. -/
theorem maximalIdeal_pow_ne_bot (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (n : ℕ) :
    IsLocalRing.maximalIdeal R ^ n ≠ ⊥ := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible R
  rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, ne_eq, Ideal.span_singleton_eq_bot]
  exact pow_ne_zero n hϖ.ne_zero

/-- The map `n ↦ IsLocalRing.maximalIdeal R ^ n` on a discrete valuation ring is injective. -/
theorem maximalIdeal_pow_injective (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] :
    Function.Injective (fun n : ℕ ↦ IsLocalRing.maximalIdeal R ^ n) := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible R
  have hle : ∀ {a b : ℕ}, IsLocalRing.maximalIdeal R ^ a = IsLocalRing.maximalIdeal R ^ b →
      b ≤ a := by
    intro a b hab
    have hmem : ϖ ^ a ∈ IsLocalRing.maximalIdeal R ^ b :=
      hab ▸ Ideal.pow_mem_pow ((IsLocalRing.mem_maximalIdeal ϖ).mpr hϖ.not_isUnit) a
    have hval := TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal.mp hmem
    rw [hϖ.addVal_pow] at hval
    exact Nat.cast_le.mp hval
  intro m n h
  exact le_antisymm (hle h.symm) (hle h)

/-- Every nonzero ideal of a discrete valuation ring is a power of `IsLocalRing.maximalIdeal R`. -/
theorem nonzeroIdeal_eq_maximalIdeal_pow {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {I : Ideal R} (hI : I ≠ ⊥) :
    ∃ n : ℕ, I = IsLocalRing.maximalIdeal R ^ n := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible R
  obtain ⟨n, hn⟩ := ideal_eq_span_pow_irreducible hI hϖ
  exact ⟨n, by rw [hn, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]⟩

private lemma ofDual_idealOrderIsoENat_ne_top {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {I : Ideal R} (hI : I ≠ ⊥) :
    OrderDual.ofDual (idealOrderIsoENat R I) ≠ ⊤ := by
  rw [idealOrderIsoENat_apply, OrderDual.ofDual_toDual, ne_eq, addVal_eq_top_iff,
    ← Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero]
  exact hI

/-- Order isomorphism between the poset `{I : Ideal R // I ≠ ⊥}` of nonzero ideals of a discrete
valuation ring `R` (ordered by inclusion) and `ℕᵒᵈ`, sending `IsLocalRing.maximalIdeal R ^ n` to
`OrderDual.toDual n`. -/
@[expose] noncomputable def nonzeroIdealOrderIsoNatDual (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] : {I : Ideal R // I ≠ ⊥} ≃o ℕᵒᵈ where
  toFun I := OrderDual.toDual (ENat.toNat (OrderDual.ofDual (idealOrderIsoENat R I.val)))
  invFun n := ⟨IsLocalRing.maximalIdeal R ^ OrderDual.ofDual n,
    maximalIdeal_pow_ne_bot R (OrderDual.ofDual n)⟩
  left_inv I := by
    apply Subtype.ext
    have hcoe : ((ENat.toNat (OrderDual.ofDual (idealOrderIsoENat R I.val)) : ℕ) : ℕ∞) =
        OrderDual.ofDual (idealOrderIsoENat R I.val) :=
      ENat.natCast_toNat (ofDual_idealOrderIsoENat_ne_top I.property)
    have hdual : OrderDual.toDual
        ((ENat.toNat (OrderDual.ofDual (idealOrderIsoENat R I.val)) : ℕ) : ℕ∞) =
        idealOrderIsoENat R I.val :=
      OrderDual.ofDual.injective (by simpa using hcoe)
    calc IsLocalRing.maximalIdeal R ^ ENat.toNat (OrderDual.ofDual (idealOrderIsoENat R I.val))
        = (idealOrderIsoENat R).symm (OrderDual.toDual
            ((ENat.toNat (OrderDual.ofDual (idealOrderIsoENat R I.val)) : ℕ) : ℕ∞)) :=
          (idealOrderIsoENat_symm_apply_coe R _).symm
      _ = (idealOrderIsoENat R).symm (idealOrderIsoENat R I.val) := by rw [hdual]
      _ = I.val := (idealOrderIsoENat R).symm_apply_apply I.val
  right_inv n := by
    let k : ℕ := OrderDual.ofDual n
    have hpow : IsLocalRing.maximalIdeal R ^ k =
        (idealOrderIsoENat R).symm (OrderDual.toDual (k : ℕ∞)) :=
      (idealOrderIsoENat_symm_apply_coe R k).symm
    dsimp only
    rw [show OrderDual.ofDual n = k from rfl, hpow,
      (idealOrderIsoENat R).apply_symm_apply (OrderDual.toDual (k : ℕ∞))]
    simp [k]
  map_rel_iff' {I J} := by
    have hI : ((ENat.toNat (OrderDual.ofDual (idealOrderIsoENat R I.val)) : ℕ) : ℕ∞) =
        OrderDual.ofDual (idealOrderIsoENat R I.val) :=
      ENat.natCast_toNat (ofDual_idealOrderIsoENat_ne_top I.property)
    have hJ : ((ENat.toNat (OrderDual.ofDual (idealOrderIsoENat R J.val)) : ℕ) : ℕ∞) =
        OrderDual.ofDual (idealOrderIsoENat R J.val) :=
      ENat.natCast_toNat (ofDual_idealOrderIsoENat_ne_top J.property)
    change ENat.toNat (OrderDual.ofDual (idealOrderIsoENat R J.val)) ≤
        ENat.toNat (OrderDual.ofDual (idealOrderIsoENat R I.val)) ↔
      I ≤ J
    rw [← Nat.cast_le (α := ℕ∞), hI, hJ]
    exact (idealOrderIsoENat R).map_rel_iff

/-- Definitional unfolding of `PaperLib.IsDiscreteValuationRing.nonzeroIdealOrderIsoNatDual`. -/
theorem nonzeroIdealOrderIsoNatDual_def (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (I : {I : Ideal R // I ≠ ⊥}) :
    nonzeroIdealOrderIsoNatDual R I =
      OrderDual.toDual (ENat.toNat (OrderDual.ofDual (idealOrderIsoENat R I.val))) :=
  rfl

/-- Applying `(PaperLib.IsDiscreteValuationRing.nonzeroIdealOrderIsoNatDual R).symm` to `n : ℕᵒᵈ`
returns the nonzero ideal `IsLocalRing.maximalIdeal R ^ OrderDual.ofDual n`. -/
@[simp, grind =]
theorem nonzeroIdealOrderIsoNatDual_symm_apply (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (n : ℕᵒᵈ) :
    (nonzeroIdealOrderIsoNatDual R).symm n =
      ⟨IsLocalRing.maximalIdeal R ^ OrderDual.ofDual n,
        maximalIdeal_pow_ne_bot R (OrderDual.ofDual n)⟩ :=
  rfl

/-- The lattice of ideals of a discrete valuation ring is countable. -/
noncomputable scoped instance instCountableIdeal (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] : Countable (Ideal R) :=
  Countable.of_equiv ℕ∞ (OrderDual.toDual.trans (idealOrderIsoENat R).symm.toEquiv)

/-- The poset of nonzero ideals of a discrete valuation ring is countable. -/
noncomputable scoped instance instCountableNonzeroIdeal (R : Type u) [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] : Countable {I : Ideal R // I ≠ ⊥} :=
  Countable.of_equiv ℕ (OrderDual.toDual.trans (nonzeroIdealOrderIsoNatDual R).symm.toEquiv)

/-- A discrete valuation ring has infinitely many nonzero ideals. -/
noncomputable scoped instance instInfiniteNonzeroIdeal (R : Type u) [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] : Infinite {I : Ideal R // I ≠ ⊥} :=
  Infinite.of_injective
    (fun n : ℕ ↦ ⟨IsLocalRing.maximalIdeal R ^ n, maximalIdeal_pow_ne_bot R n⟩)
    fun _ _ h ↦ maximalIdeal_pow_injective R (Subtype.ext_iff.mp h)

/-- A discrete valuation ring has infinitely many ideals. -/
noncomputable scoped instance instInfiniteIdeal (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] : Infinite (Ideal R) :=
  Infinite.of_injective (fun n : ℕ ↦ IsLocalRing.maximalIdeal R ^ n)
    (maximalIdeal_pow_injective R)

/-- The set of nonzero ideals of a discrete valuation ring has cardinality `ℵ₀`. -/
theorem card_nonzeroIdeal (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] : #{I : Ideal R // I ≠ ⊥} = ℵ₀ := by
  let := instCountableNonzeroIdeal R
  exact Cardinal.mk_eq_aleph0 {I : Ideal R // I ≠ ⊥}

/-- The set of all ideals of a discrete valuation ring has cardinality `ℵ₀`. -/
theorem card_ideal (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] : #(Ideal R) = ℵ₀ := by
  let := instCountableIdeal R
  exact Cardinal.mk_eq_aleph0 (Ideal R)

/-- For a discrete valuation ring `R` with residue field `k = IsLocalRing.ResidueField R`, the
`R`-module `IsLocalRing.maximalIdeal R →ₗ[R] k` is `R`-linearly isomorphic to `k`. -/
@[expose] noncomputable def homMaximalIdealResidueEquiv (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] :
    (IsLocalRing.maximalIdeal R →ₗ[R] IsLocalRing.ResidueField R) ≃ₗ[R]
      IsLocalRing.ResidueField R :=
  let ϖ : R := Classical.choose (exists_irreducible R)
  have hϖ : Irreducible ϖ := Classical.choose_spec (exists_irreducible R)
  ((LinearEquiv.ofEq (IsLocalRing.maximalIdeal R) (Ideal.span {ϖ})
      hϖ.maximalIdeal_eq).congrLeft (IsLocalRing.ResidueField R) R).trans
    (Ideal.spanSingletonHomEquiv (mem_nonZeroDivisors_iff_ne_zero.mpr hϖ.ne_zero))

/-- Definitional unfolding of `PaperLib.IsDiscreteValuationRing.homMaximalIdealResidueEquiv`. -/
theorem homMaximalIdealResidueEquiv_def (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] :
    homMaximalIdealResidueEquiv R =
      let ϖ : R := Classical.choose (exists_irreducible R)
      have hϖ : Irreducible ϖ := Classical.choose_spec (exists_irreducible R)
      ((LinearEquiv.ofEq (IsLocalRing.maximalIdeal R) (Ideal.span {ϖ})
          hϖ.maximalIdeal_eq).congrLeft (IsLocalRing.ResidueField R) R).trans
        (Ideal.spanSingletonHomEquiv (mem_nonZeroDivisors_iff_ne_zero.mpr hϖ.ne_zero)) :=
  rfl

end IdealClassification

section IdealizationSeparation

private def quotientMaximalIdealEquivResidueField (R : Type u) [CommRing R] [IsLocalRing R] :
    (R ⧸ IsLocalRing.maximalIdeal R) ≃ₗ[R] IsLocalRing.ResidueField R where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- For any discrete valuation ring `R`, the set
`CommRing.annihilatingNonzeroProperIdeals (TrivSqZeroExt R R)` of nonzero proper ideals with
nonzero annihilator in the trivial square-zero extension `TrivSqZeroExt R R` has cardinality
`ℵ₀`. -/
theorem card_annihilatingNonzeroProperIdeals_trivSqZeroExt (R : Type u) [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] :
    #(CommRing.annihilatingNonzeroProperIdeals (TrivSqZeroExt R R)) = ℵ₀ :=
  (TrivSqZeroExt.card_annihilatingNonzeroProperIdeals' (D := R) (M := R)).trans
    (card_nonzeroIdeal R)

/-- For any discrete valuation ring `R` whose residue field `IsLocalRing.ResidueField R` is
uncountable (`ℵ₀ < #(IsLocalRing.ResidueField R)`), the trivial square-zero extension
`TrivSqZeroExt R R` has strictly fewer nonzero proper ideals with nonzero annihilator than total
nonzero proper ideals. -/
theorem card_annihilating_lt_card_nonzeroProperIdeals_trivSqZeroExt (R : Type u) [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] (hres : ℵ₀ < #(IsLocalRing.ResidueField R)) :
    #(CommRing.annihilatingNonzeroProperIdeals (TrivSqZeroExt R R)) <
      #(CommRing.nonzeroProperIdeals (TrivSqZeroExt R R)) := by
  refine TrivSqZeroExt.card_annihilating_lt_card_nonzeroProperIdeals'
    (IsLocalRing.maximalIdeal R) (IsLocalRing.maximalIdeal R) (not_a_field R)
    (IsLocalRing.maximalIdeal.isMaximal R).ne_top
    (fun _ hd m ↦ (IsLocalRing.maximalIdeal R).mul_mem_right m hd) ?_
  let e : (IsLocalRing.maximalIdeal R →ₗ[R] (R ⧸ IsLocalRing.maximalIdeal R)) ≃ₗ[R]
      IsLocalRing.ResidueField R :=
    ((quotientMaximalIdealEquivResidueField R).congrRight).trans (homMaximalIdealResidueEquiv R)
  calc #{N' : Submodule R R // N' ≠ ⊥}
      = ℵ₀ := card_nonzeroIdeal R
    _ < #(IsLocalRing.ResidueField R) := hres
    _ = #(IsLocalRing.maximalIdeal R →ₗ[R] (R ⧸ IsLocalRing.maximalIdeal R)) :=
        (Cardinal.mk_congr e).symm

/-- For any discrete valuation ring `R` with uncountable residue field
(`ℵ₀ < #(IsLocalRing.ResidueField R)`), the trivial square-zero extension `TrivSqZeroExt R R`
is a non-domain violating `CommRing.BehboodiRakeeiProperty`. -/
theorem not_behboodiRakeeiProperty_trivSqZeroExt (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (hres : ℵ₀ < #(IsLocalRing.ResidueField R)) :
    ¬ CommRing.BehboodiRakeeiProperty (TrivSqZeroExt R R) := by
  intro hBR
  have hnotdom : ¬ IsDomain (TrivSqZeroExt R R) := by
    intro hdom
    have hmul : (_root_.TrivSqZeroExt.inr (1 : R)) * (_root_.TrivSqZeroExt.inr (1 : R)) =
        (0 : TrivSqZeroExt R R) := by
      ext <;> simp
    have hzero : (_root_.TrivSqZeroExt.inr (1 : R)) = 0 := mul_self_eq_zero.mp hmul
    exact one_ne_zero (congrArg (_root_.TrivSqZeroExt.snd : TrivSqZeroExt R R → R) hzero)
  exact (ne_of_lt (card_annihilating_lt_card_nonzeroProperIdeals_trivSqZeroExt R hres))
    (hBR hnotdom)

end IdealizationSeparation

end IsDiscreteValuationRing

end PaperLib
