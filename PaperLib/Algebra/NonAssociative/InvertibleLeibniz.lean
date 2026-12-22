module

public import PaperLib.Algebra.NonAssociative.BracketLeibnizDerivation
public import PaperLib.Algebra.NonAssoc.Malcev.Basic
public import PaperLib.Algebra.Lie.InvertibleDerivation
public import Mathlib.Algebra.Jordan.Basic

import PaperLib.Algebra.Jordan.AlbertNilpotency
import PaperLib.Algebra.Lie.InvertibleLeibnizNilpotency
import PaperLib.Algebra.NonAssociative.LeibnizJordanChevalley
import PaperLib.Algebra.NonAssociative.MalcevInvertibleLeibniz
import PaperLib.Algebra.NonAssociative.MinusOneOne

/-!
# Characterization of Nilpotency by Invertible Leibniz Derivations

This module establishes the characteristic-zero invertible Leibniz-derivation nilpotency
characterizations of Moens (2013) for Lie algebras and Kaygorodov–Popov (2016) for commutative
Jordan, `(-1, 1)`-, and Malcev algebras, combining them with the forward nilpotency implications
from `PaperLib.Algebra.NonAssociative.BracketLeibnizDerivation`, Jacobson's 1955 theorem for
`TauCeti.derivationLieAlgebra`, and characteristic-`2` sharpness witnesses:

1. **Unconditional nilpotency characterizations under standard Lean axioms**:
   - `LieAlgebra.isNilpotent_of_exists_isUnit_leibnizDer` and
     `LieAlgebra.isNilpotent_iff_exists_isUnit_leibnizDer` (Moens 2013, proved via
     `PaperLib.Algebra.Lie.InvertibleLeibnizNilpotency`).
   - `MalcevAlgebra.isNilpotent_of_exists_isUnit_leftLeibnizDer` and
     `MalcevAlgebra.isNilpotent_iff_exists_isUnit_leftLeibnizDer` (Kaygorodov–Popov 2016,
     proved via `PaperLib.Algebra.NonAssociative.MalcevInvertibleLeibniz`).
   - `CommJordan.isNilpotent_of_exists_isUnit_leftLeibnizDer` and
     `CommJordan.isNilpotent_iff_exists_isUnit_leftLeibnizDer` (Kaygorodov–Popov 2016, proved via
     `PaperLib.Algebra.NonAssociative.LeibnizJordanChevalley` and
     `PaperLib.Algebra.Jordan.AlbertNilpotency`).
   - `NonAssocRing.isNilpotent_of_exists_isUnit_leftLeibnizDer_of_isMinusOneOne` and
     `NonAssocRing.isNilpotent_iff_exists_isUnit_leftLeibnizDer_of_isMinusOneOne`
     (Kaygorodov–Popov 2016, proved via `PaperLib.Algebra.NonAssociative.MinusOneOne`).
2. **Jacobson's theorem and characteristic-`2` sharpness under standard Lean axioms**:
   - `LieAlgebra.isNilpotent_of_exists_isUnit_derivationLieAlgebra`: Jacobson's 1955 theorem
     for `TauCeti.derivationLieAlgebra K (CommutatorRing L)`.
   - `LieAlgebra.charTwoNonNilp_exists_isUnit_leibnizDer_and_not_isNilpotent`: characteristic-`2`
     sharpness witness showing `CharZero K` is necessary for Lie algebras.
   - `MalcevAlgebra.charTwoNonNilp_exists_isUnit_leftLeibnizDer_and_not_isNilpotent`:
     characteristic-`2` sharpness witness showing `CharZero K` is necessary for Malcev algebras.
   - `NonAssocRing.zmod2_jordan_minusOneOne_sharpness`: characteristic-`2` sharpness witness
     showing `CharZero K` is necessary for commutative Jordan and `(-1, 1)`-algebras.

## Main declarations

* `LieAlgebra.isNilpotent_of_exists_isUnit_leibnizDer`
* `LieAlgebra.isNilpotent_iff_exists_isUnit_leibnizDer`
* `MalcevAlgebra.isNilpotent_of_exists_isUnit_leftLeibnizDer`
* `MalcevAlgebra.isNilpotent_iff_exists_isUnit_leftLeibnizDer`
* `CommJordan.isNilpotent_of_exists_isUnit_leftLeibnizDer`
* `CommJordan.isNilpotent_iff_exists_isUnit_leftLeibnizDer`
* `NonAssocRing.isNilpotent_of_exists_isUnit_leftLeibnizDer_of_isMinusOneOne`
* `NonAssocRing.isNilpotent_iff_exists_isUnit_leftLeibnizDer_of_isMinusOneOne`
* `LieAlgebra.isNilpotent_of_exists_isUnit_derivationLieAlgebra`
* `LieAlgebra.charTwoNonNilp_exists_isUnit_leibnizDer_and_not_isNilpotent`
* `MalcevAlgebra.charTwoNonNilp_exists_isUnit_leftLeibnizDer_and_not_isNilpotent`
* `NonAssocRing.zmod2_jordan_minusOneOne_sharpness`
-/

public section

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Moens' Theorem and Characteristic-Zero Equivalence for Lie Algebras -/

namespace LieAlgebra

/-- **Moens (2013)**: every finite-dimensional Lie algebra over a field of characteristic zero
that admits an invertible Leibniz derivation on `CommutatorRing L` is nilpotent.

Reference: W. A. Moens, *A characterisation of nilpotent Lie algebras by invertible
Leibniz-derivations*, Comm. Algebra 41 (2013), no. 7, 2427–2440. -/
theorem isNilpotent_of_exists_isUnit_leibnizDer
    {K : Type u} {L : Type v} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    (h : ∃ D ∈ NonAssocRing.leibnizDerSet K (CommutatorRing L), IsUnit D) :
    LieRing.IsNilpotent L :=
  PaperLib.LieAlgebra.isNilpotent_of_exists_isUnit_leibnizDer h

/-- **Moens' characterization of nilpotent Lie algebras (2013)**: a finite-dimensional Lie
algebra over a field of characteristic zero is nilpotent if and only if it admits an invertible
Leibniz derivation on `CommutatorRing L`. -/
theorem isNilpotent_iff_exists_isUnit_leibnizDer
    {K : Type u} {L : Type v} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] :
    LieRing.IsNilpotent L ↔
      ∃ D ∈ NonAssocRing.leibnizDerSet K (CommutatorRing L), IsUnit D :=
  ⟨NonAssocRing.exists_isUnit_leibnizDer_of_lie_isNilpotent,
    isNilpotent_of_exists_isUnit_leibnizDer⟩

end LieAlgebra

/-! ### 2. Kaygorodov–Popov Theorems for Malcev, Commutative Jordan, and `(-1, 1)`-Algebras -/

namespace MalcevAlgebra

/-- **Kaygorodov–Popov (2016), Malcev case**: every finite-dimensional Malcev algebra over a
field of characteristic zero that admits an invertible left Leibniz derivation on
`MalcevBracketRing M` is nilpotent.

Reference: I. Kaygorodov and Yu. Popov, *A characterization of nilpotent nonassociative algebras
by invertible Leibniz-derivations*, J. Algebra 456 (2016), 323–347. -/
theorem isNilpotent_of_exists_isUnit_leftLeibnizDer
    {K : Type u} {M : Type v} [Field K] [CharZero K]
    [MalcevRing M] [MalcevAlgebra K M] [FiniteDimensional K M]
    (h : ∃ D ∈ NonAssocRing.leftLeibnizDerSet K (MalcevBracketRing M), IsUnit D) :
    NonAssocAlgebra.IsNilpotent K (MalcevBracketRing M) :=
  PaperLib.MalcevAlgebra.isNilpotent_of_exists_isUnit_leftLeibnizDer h

/-- **Kaygorodov–Popov characterization (2016), Malcev case**: a finite-dimensional Malcev
algebra over a field of characteristic zero is nilpotent if and only if it admits an invertible
left Leibniz derivation on `MalcevBracketRing M`. -/
theorem isNilpotent_iff_exists_isUnit_leftLeibnizDer
    {K : Type u} {M : Type v} [Field K] [CharZero K]
    [MalcevRing M] [MalcevAlgebra K M] [FiniteDimensional K M] :
    NonAssocAlgebra.IsNilpotent K (MalcevBracketRing M) ↔
      ∃ D ∈ NonAssocRing.leftLeibnizDerSet K (MalcevBracketRing M), IsUnit D :=
  ⟨NonAssocRing.exists_isUnit_leftLeibnizDer_of_isNilpotent,
    isNilpotent_of_exists_isUnit_leftLeibnizDer⟩

end MalcevAlgebra

namespace CommJordan

/-- **Kaygorodov–Popov (2016), commutative Jordan case**: every finite-dimensional commutative
Jordan algebra over a field of characteristic zero that admits an invertible left Leibniz
derivation is nilpotent.

Reference: I. Kaygorodov and Yu. Popov, *A characterization of nilpotent nonassociative algebras
by invertible Leibniz-derivations*, J. Algebra 456 (2016), 323–347. -/
theorem isNilpotent_of_exists_isUnit_leftLeibnizDer
    {K : Type u} {J : Type v} [Field K] [CharZero K]
    [NonUnitalNonAssocCommRing J] [Module K J]
    [SMulCommClass K J J] [IsScalarTower K J J]
    [IsCommJordan J] [FiniteDimensional K J]
    (h : ∃ D ∈ NonAssocRing.leftLeibnizDerSet K J, IsUnit D) :
    NonAssocAlgebra.IsNilpotent K J :=
  PaperLib.CommJordan.isNilpotent_of_forall_trace_mulLeft_eq_zero
    (PaperLib.NonAssocRing.trace_mulLeft_eq_zero_of_exists_isUnit_leftLeibnizDer h)

/-- **Kaygorodov–Popov characterization (2016), commutative Jordan case**: a finite-dimensional
commutative Jordan algebra over a field of characteristic zero is nilpotent if and only if it
admits an invertible left Leibniz derivation. -/
theorem isNilpotent_iff_exists_isUnit_leftLeibnizDer
    {K : Type u} {J : Type v} [Field K] [CharZero K]
    [NonUnitalNonAssocCommRing J] [Module K J]
    [SMulCommClass K J J] [IsScalarTower K J J]
    [IsCommJordan J] [FiniteDimensional K J] :
    NonAssocAlgebra.IsNilpotent K J ↔
      ∃ D ∈ NonAssocRing.leftLeibnizDerSet K J, IsUnit D :=
  ⟨NonAssocRing.exists_isUnit_leftLeibnizDer_of_isNilpotent,
    isNilpotent_of_exists_isUnit_leftLeibnizDer⟩

end CommJordan

namespace NonAssocRing

/-- **Kaygorodov–Popov (2016), `(-1, 1)` case**: every finite-dimensional `(-1, 1)`-algebra over
a field of characteristic zero that admits an invertible left Leibniz derivation is nilpotent.

Reference: I. Kaygorodov and Yu. Popov, *A characterization of nilpotent nonassociative algebras
by invertible Leibniz-derivations*, J. Algebra 456 (2016), 323–347. -/
theorem isNilpotent_of_exists_isUnit_leftLeibnizDer_of_isMinusOneOne
    {K : Type u} {A : Type v} [Field K] [CharZero K]
    [NonUnitalNonAssocRing A] [Module K A]
    [SMulCommClass K A A] [IsScalarTower K A A]
    [FiniteDimensional K A] (hA : NonAssocRing.IsMinusOneOne A)
    (h : ∃ D ∈ NonAssocRing.leftLeibnizDerSet K A, IsUnit D) :
    NonAssocAlgebra.IsNilpotent K A :=
  PaperLib.NonAssocRing.isNilpotent_of_exists_isUnit_leftLeibnizDer_of_isMinusOneOne hA h

/-- **Kaygorodov–Popov characterization (2016), `(-1, 1)` case**: a finite-dimensional
`(-1, 1)`-algebra over a field of characteristic zero is nilpotent if and only if it admits an
invertible left Leibniz derivation. -/
theorem isNilpotent_iff_exists_isUnit_leftLeibnizDer_of_isMinusOneOne
    {K : Type u} {A : Type v} [Field K] [CharZero K]
    [NonUnitalNonAssocRing A] [Module K A]
    [SMulCommClass K A A] [IsScalarTower K A A]
    [FiniteDimensional K A] (hA : NonAssocRing.IsMinusOneOne A) :
    NonAssocAlgebra.IsNilpotent K A ↔
      ∃ D ∈ NonAssocRing.leftLeibnizDerSet K A, IsUnit D :=
  ⟨NonAssocRing.exists_isUnit_leftLeibnizDer_of_isNilpotent,
    isNilpotent_of_exists_isUnit_leftLeibnizDer_of_isMinusOneOne hA⟩

end NonAssocRing

/-! ### 3. Unconditional Theorems Under Standard Lean Axioms -/

namespace LieAlgebra

/-- **Jacobson (1955) for `TauCeti.derivationLieAlgebra`**: every finite-dimensional Lie algebra
`L` over a characteristic-zero field `K` admitting an invertible derivation in
`TauCeti.derivationLieAlgebra K (CommutatorRing L)` is nilpotent.

Reference: N. Jacobson, *A note on automorphisms and derivations of Lie algebras*,
Proc. Amer. Math. Soc. 6 (1955), 281–283. -/
theorem isNilpotent_of_exists_isUnit_derivationLieAlgebra
    {K : Type u} {L : Type v} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    (h : ∃ D ∈ TauCeti.derivationLieAlgebra K (CommutatorRing L), IsUnit D) :
    LieRing.IsNilpotent L := by
  obtain ⟨D, hD_mem, hD_unit⟩ := h
  obtain ⟨u, rfl⟩ := hD_unit
  let D_sub : TauCeti.derivationLieAlgebra K (CommutatorRing L) := ⟨↑u, hD_mem⟩
  let D_lie : LieDerivation K L L :=
    TauCeti.derivationLieAlgebraCommutatorRingEquivLieDerivation D_sub
  have hD_bij : Function.Bijective D_lie := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun x : L ↦
        ((u⁻¹ : (Module.End K (CommutatorRing L))ˣ) : Module.End K (CommutatorRing L)) x,
        fun x ↦ ?_, fun x ↦ ?_⟩
    · have h1 : D_lie x = (u : Module.End K (CommutatorRing L)) x :=
        TauCeti.derivationLieAlgebraCommutatorRingEquivLieDerivation_apply D_sub x
      have hmul :
          ((u⁻¹ : (Module.End K (CommutatorRing L))ˣ) : Module.End K (CommutatorRing L)) *
            (u : Module.End K (CommutatorRing L)) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have h2 := LinearMap.congr_fun hmul x
      exact (congrArg
        ((u⁻¹ : (Module.End K (CommutatorRing L))ˣ) : Module.End K (CommutatorRing L)) h1).trans
        h2
    · have h1 : D_lie
          (((u⁻¹ : (Module.End K (CommutatorRing L))ˣ) : Module.End K (CommutatorRing L)) x) =
          (u : Module.End K (CommutatorRing L))
            (((u⁻¹ : (Module.End K (CommutatorRing L))ˣ) : Module.End K (CommutatorRing L)) x) :=
        TauCeti.derivationLieAlgebraCommutatorRingEquivLieDerivation_apply D_sub _
      have hmul :
          (u : Module.End K (CommutatorRing L)) *
            ((u⁻¹ : (Module.End K (CommutatorRing L))ˣ) : Module.End K (CommutatorRing L)) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have h2 := LinearMap.congr_fun hmul x
      exact h1.trans h2
  exact isNilpotent_of_bijective_lieDerivation D_lie hD_bij

/-- Characteristic-`2` sharpness witness for Moens' theorem: `LieAlgebra.CharTwoNonNilp` over
`ZMod 2` admits an invertible order-`2` Leibniz derivation on `CommutatorRing CharTwoNonNilp`
yet is not nilpotent, showing `CharZero K` is necessary. -/
theorem charTwoNonNilp_exists_isUnit_leibnizDer_and_not_isNilpotent :
    (∃ D ∈ NonAssocRing.leibnizDerSet (ZMod 2) (CommutatorRing CharTwoNonNilp), IsUnit D) ∧
      ¬ LieRing.IsNilpotent CharTwoNonNilp := by
  let D_sub : TauCeti.derivationLieAlgebra (ZMod 2) (CommutatorRing CharTwoNonNilp) :=
    TauCeti.derivationLieAlgebraCommutatorRingEquivLieDerivation.symm charTwoNonNilpDeriv
  have hD_mem :
      D_sub.val ∈ NonAssocRing.leibnizDerSet (ZMod 2) (CommutatorRing CharTwoNonNilp) := by
    refine (NonAssocRing.mem_leibnizDerSet_iff).mpr ⟨2, le_rfl, ?_⟩
    rw [NonAssocRing.leibnizDerSubmodule_two_eq_derivation]
    exact D_sub.property
  have hD_bij :
      Function.Bijective (D_sub.val : Module.End (ZMod 2) (CommutatorRing CharTwoNonNilp)) := by
    have h_eq : (D_sub.val : CommutatorRing CharTwoNonNilp → CommutatorRing CharTwoNonNilp) =
        (charTwoNonNilpDeriv : CharTwoNonNilp → CharTwoNonNilp) := by
      ext x
      exact TauCeti.derivationLieAlgebraCommutatorRingEquivLieDerivation_symm_apply
        charTwoNonNilpDeriv x
    rw [h_eq]
    exact bijective_charTwoNonNilpDeriv
  let e := LinearEquiv.ofBijective D_sub.val hD_bij
  refine ⟨⟨D_sub.val, hD_mem,
    ⟨⟨D_sub.val, e.symm.toLinearMap, LinearMap.ext e.apply_symm_apply,
      LinearMap.ext e.symm_apply_apply⟩, rfl⟩⟩, not_isNilpotent_charTwoNonNilp⟩

end LieAlgebra

namespace MalcevAlgebra

section CharTwoMalcev

/-- Local `MalcevRing` instance viewing `LieAlgebra.CharTwoNonNilp` as a Malcev ring. -/
local instance instMalcevRingCharTwoNonNilp : MalcevRing LieAlgebra.CharTwoNonNilp :=
  LieRing.toMalcevRing LieAlgebra.CharTwoNonNilp

/-- Local `MalcevAlgebra` instance viewing `LieAlgebra.CharTwoNonNilp` over `ZMod 2`. -/
local instance instMalcevAlgebraCharTwoNonNilp :
    MalcevAlgebra (ZMod 2) LieAlgebra.CharTwoNonNilp :=
  LieAlgebra.toMalcevAlgebra (ZMod 2) LieAlgebra.CharTwoNonNilp

private theorem charTwoNonNilp_e0_mem_lowerPower :
    ∀ k : ℕ, 1 ≤ k →
      MalcevBracketRing.of LieAlgebra.CharTwoNonNilp.e₀ ∈
        NonAssocAlgebra.lowerPower (ZMod 2) (MalcevBracketRing LieAlgebra.CharTwoNonNilp) k
  | 0, hk => by omega
  | 1, _ => by
    rw [NonAssocAlgebra.lowerPower_one]
    exact Submodule.mem_top
  | k + 2, _ => by
    have ih := charTwoNonNilp_e0_mem_lowerPower (k + 1) (by omega)
    have hmem := NonAssocAlgebra.mul_mem_lowerPower (R := ZMod 2)
      (A := MalcevBracketRing LieAlgebra.CharTwoNonNilp)
      (i := 1) (j := k + 1) (by omega) (by omega)
      (x := MalcevBracketRing.of LieAlgebra.CharTwoNonNilp.e₂)
      (y := MalcevBracketRing.of LieAlgebra.CharTwoNonNilp.e₀)
      (by rw [NonAssocAlgebra.lowerPower_one]; exact Submodule.mem_top) ih
    rw [← MalcevBracketRing.of_lie, LieAlgebra.CharTwoNonNilp.lie_e₂_e₀,
      show 1 + (k + 1) = k + 2 by omega] at hmem
    exact hmem

/-- Characteristic-`2` sharpness witness for the Malcev case of Kaygorodov–Popov's theorem:
viewing `LieAlgebra.CharTwoNonNilp` as a Malcev algebra over `ZMod 2`, it admits an invertible
order-`2` left Leibniz derivation on `MalcevBracketRing` yet is not nilpotent. -/
theorem charTwoNonNilp_exists_isUnit_leftLeibnizDer_and_not_isNilpotent :
    (∃ D ∈ NonAssocRing.leftLeibnizDerSet (ZMod 2)
        (MalcevBracketRing LieAlgebra.CharTwoNonNilp), IsUnit D) ∧
      ¬ NonAssocAlgebra.IsNilpotent (ZMod 2) (MalcevBracketRing LieAlgebra.CharTwoNonNilp) := by
  let D : Module.End (ZMod 2) (MalcevBracketRing LieAlgebra.CharTwoNonNilp) :=
    { toFun := fun x ↦
        MalcevBracketRing.of (LieAlgebra.charTwoNonNilpDeriv (MalcevBracketRing.toMalcev x))
      map_add' := fun x y ↦ LieAlgebra.charTwoNonNilpDeriv.map_add x y
      map_smul' := fun r x ↦ LieAlgebra.charTwoNonNilpDeriv.map_smul r x }
  have hD_der : D ∈ TauCeti.derivationLieAlgebra (ZMod 2)
      (MalcevBracketRing LieAlgebra.CharTwoNonNilp) := by
    rw [TauCeti.mem_derivationLieAlgebra]
    intro x y
    change MalcevBracketRing.of
        (LieAlgebra.charTwoNonNilpDeriv ⁅MalcevBracketRing.toMalcev x,
          MalcevBracketRing.toMalcev y⁆) =
      MalcevBracketRing.of
        ⁅LieAlgebra.charTwoNonNilpDeriv (MalcevBracketRing.toMalcev x),
          MalcevBracketRing.toMalcev y⁆ +
      MalcevBracketRing.of
        ⁅MalcevBracketRing.toMalcev x,
          LieAlgebra.charTwoNonNilpDeriv (MalcevBracketRing.toMalcev y)⁆
    exact congrArg MalcevBracketRing.of
      ((LieAlgebra.charTwoNonNilpDeriv.apply_lie_eq_add
        (MalcevBracketRing.toMalcev x) (MalcevBracketRing.toMalcev y)).trans (add_comm _ _))
  have hD_mem : D ∈ NonAssocRing.leftLeibnizDerSet (ZMod 2)
      (MalcevBracketRing LieAlgebra.CharTwoNonNilp) := by
    refine (NonAssocRing.mem_leftLeibnizDerSet_iff).mpr ⟨2, le_rfl, ?_⟩
    rw [NonAssocRing.leftLeibnizDerSubmodule_two_eq_derivation]
    exact hD_der
  have hD_bij : Function.Bijective D := LieAlgebra.bijective_charTwoNonNilpDeriv
  let e := LinearEquiv.ofBijective D hD_bij
  have hD_unit : IsUnit D :=
    ⟨⟨D, e.symm.toLinearMap, LinearMap.ext e.apply_symm_apply,
      LinearMap.ext e.symm_apply_apply⟩, rfl⟩
  refine ⟨⟨D, hD_mem, hD_unit⟩, ?_⟩
  rintro ⟨k, hk, hbot⟩
  have hmem : MalcevBracketRing.of LieAlgebra.CharTwoNonNilp.e₀ ∈
      (⊥ : Submodule (ZMod 2) (MalcevBracketRing LieAlgebra.CharTwoNonNilp)) :=
    hbot ▸ charTwoNonNilp_e0_mem_lowerPower k hk
  rw [Submodule.mem_bot] at hmem
  exact LieAlgebra.CharTwoNonNilp.e₀_ne_zero hmem

end CharTwoMalcev

end MalcevAlgebra

namespace NonAssocRing

/-- Characteristic-`2` sharpness witness for the commutative Jordan and `(-1, 1)` cases of
Kaygorodov–Popov's theorem: over `ZMod 2`, the algebra `ZMod 2` is commutative Jordan and
`(-1, 1)`, admits an invertible left Leibniz derivation (`LinearMap.id` of order `3`), and is
not nilpotent. -/
theorem zmod2_jordan_minusOneOne_sharpness :
    IsCommJordan (ZMod 2) ∧
      IsMinusOneOne (ZMod 2) ∧
      (∃ D ∈ leftLeibnizDerSet (ZMod 2) (ZMod 2), IsUnit D) ∧
      ¬ NonAssocAlgebra.IsNilpotent (ZMod 2) (ZMod 2) := by
  obtain ⟨hj, hm, hid, hunit, hnotnilp⟩ := zmod2_leftLeibnizDerSet_witness
  exact ⟨hj, hm, ⟨LinearMap.id, hid, hunit⟩, hnotnilp⟩

end NonAssocRing

end
