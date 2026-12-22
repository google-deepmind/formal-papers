module

public import PaperLib.RingTheory.Noncommutative.TriangularRing.Defs

import Mathlib.Tactic.NoncommRing

/-!
# Jordan Derivations and Generalized Derivations on Non-Unital Triangular Rings

This module develops Jordan derivation identities, (Jordan) two-sided generalized derivations, and
the Fošner--Jing theorem on non-unital associative rings and formal triangular rings, building
directly on `PaperLib.AddMonoidHom.IsRingDerivation`,
`PaperLib.AddMonoidHom.IsJordanDerivation`, and `PaperLib.AddMonoidHom.conj` from
`PaperLib.RingTheory.Derivation.JordanDerivation.Defs` together with the non-unital
triangular ring and centralizer infrastructure in
`PaperLib.RingTheory.Noncommutative.TriangularRing.Defs`:

- **Jordan derivation identities**: equivalence `PaperLib.Ring.isJordanDerivation_iff_jordanMul`
  with the linearized Jordan product law in 2-torsion-free rings, Herstein's triple-product
  identity `PaperLib.Ring.isJordanDerivation_map_mul_mul`
  (`Δ (x * y * x) = Δ x * y * x + x * Δ y * x + x * y * Δ x`), and commutative-ring rigidity
  `PaperLib.Ring.isDerivation_of_isJordanDerivation_comm`.
- **Generalized derivations (`PaperLib.Ring.IsTwoSidedGenDeriv`,
  `PaperLib.Ring.IsJordanTwoSidedGenDeriv`, `PaperLib.Ring.IsJordanGenDeriv`)**: definitions and
  centralizer-difference bridges showing that `Φ - Δ` is a Jordan (two-sided) centralizer whenever
  `Φ` is a Jordan (two-sided) generalized derivation associated with `Δ`, reconstruction from a
  centralizer difference and a derivation, commutative-ring rigidity
  `PaperLib.Ring.isTwoSidedGenDeriv_of_isJordanTwoSidedGenDeriv_comm`, and `RingEquiv`
  conjugation transport via `PaperLib.AddMonoidHom.conj`.
- **Fošner--Jing theorem without unity
  (`PaperLib.FormalTriangular.isDerivation_of_isJordanDerivation`)**: every Jordan derivation on a
  2-torsion-free non-unital triangular ring `_root_.FormalTriangular A B M` (where `A`, `B` satisfy
  Condition (P) and `M` is a faithful nondegenerate `(A, B)`-bimodule) is a ring derivation.

## Main definitions

- `PaperLib.Ring.IsTwoSidedGenDeriv`, `PaperLib.Ring.IsJordanTwoSidedGenDeriv`,
  `PaperLib.Ring.IsJordanGenDeriv`.

## Main results

- `PaperLib.Ring.isJordanDerivation_iff_jordanMul`, `PaperLib.Ring.isJordanDerivation_map_mul_mul`:
  linearized Jordan identity and Herstein's triple-product identity in 2-torsion-free rings.
- `PaperLib.Ring.IsJordanTwoSidedGenDeriv.sub_isJordanTwoSidedCentralizer`,
  `PaperLib.Ring.IsJordanGenDeriv.sub_isJordanCentralizer`,
  `PaperLib.Ring.IsTwoSidedGenDeriv.of_sub_isCentralizer`: centralizer-difference bridges.
- `PaperLib.Ring.isDerivation_of_isJordanDerivation_comm`,
  `PaperLib.Ring.isTwoSidedGenDeriv_of_isJordanTwoSidedGenDeriv_comm`: commutative-ring rigidity.
- `PaperLib.Ring.isTwoSidedGenDeriv_conj_iff`,
  `PaperLib.Ring.isJordanTwoSidedGenDeriv_conj_iff`: ring-isomorphism conjugation transport.
- `PaperLib.FormalTriangular.isDerivation_of_isJordanDerivation`: Fošner--Jing theorem on
  non-unital formal triangular rings.

## References

- B. Zalar, *On centralizers of semiprime rings*, Comment. Math. Univ. Carolin. **32** (1991),
  609–614.
- M. Brešar, *Introduction to Noncommutative Algebra*, Springer, Cham, 2014,
  DOI: `10.1007/978-3-319-08693-4`.
- T. Y. Lam, *A First Course in Noncommutative Rings*, Springer, New York, 2001,
  DOI: `10.1007/978-1-4419-8616-0`.
- I. N. Herstein, *Jordan Derivations of Prime Rings*, Proc. Amer. Math. Soc. (1957),
  DOI: `10.1090/s0002-9939-1957-0095864-2`.
- J. M. Cusack, *Jordan Derivations on Rings*, Proc. Amer. Math. Soc. (1975),
  DOI: `10.1090/s0002-9939-1975-0399182-5`.
- M. Brešar, *Jordan Derivations on Semiprime Rings*, Proc. Amer. Math. Soc. (1988),
  DOI: `10.1090/s0002-9939-1988-0929422-1`.
- J.-H. Zhang and W.-Y. Yu, *Jordan derivations of triangular algebras*, Linear Algebra Appl.
  (2006), DOI: `10.1016/j.laa.2006.04.015`.
* Amin Hosseini, others, *Characterization of Jordan centralizers and Jordan two-sided
  centralizers on triangular rings without assuming unity*, arXiv:2105.06450 (2021) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open MulOpposite

namespace Ring

/-! ### 1. Two-sided generalized derivations and Jordan derivation identities -/

section GenDerivDefs

variable {R : Type*} [NonUnitalNonAssocSemiring R]

/-- An additive endomorphism `Φ : R →+ R` is a *two-sided generalized derivation* associated with
`Δ : R →+ R` if `Φ (x * y) = Φ x * y + x * Δ y` and `Φ (x * y) = x * Φ y + Δ x * y` for all
`x, y : R`. -/
@[expose] def IsTwoSidedGenDeriv (Φ Δ : R →+ R) : Prop :=
  (∀ x y : R, Φ (x * y) = Φ x * y + x * Δ y) ∧ (∀ x y : R, Φ (x * y) = x * Φ y + Δ x * y)

/-- An additive endomorphism `Φ : R →+ R` is a *Jordan two-sided generalized derivation*
associated with `Δ : R →+ R` if `Φ (x * x) = Φ x * x + x * Δ x` and
`Φ (x * x) = x * Φ x + Δ x * x` for all `x : R`. -/
@[expose] def IsJordanTwoSidedGenDeriv (Φ Δ : R →+ R) : Prop :=
  ∀ x : R, Φ (x * x) = Φ x * x + x * Δ x ∧ Φ (x * x) = x * Φ x + Δ x * x

/-- An additive endomorphism `Φ : R →+ R` is a *Jordan generalized derivation* associated with
`Δ : R →+ R` if `Φ (x * y + y * x) = Φ x * y + y * Φ x + (x * Δ y + Δ y * x)` for all
`x, y : R`. -/
@[expose] def IsJordanGenDeriv (Φ Δ : R →+ R) : Prop :=
  ∀ x y : R, Φ (x * y + y * x) = Φ x * y + y * Φ x + (x * Δ y + Δ y * x)

/-- The zero endomorphism is a two-sided generalized derivation associated with `0`. -/
@[simp]
theorem isTwoSidedGenDeriv_zero : IsTwoSidedGenDeriv (0 : R →+ R) 0 :=
  ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- The zero endomorphism is a Jordan two-sided generalized derivation associated with `0`. -/
@[simp]
theorem isJordanTwoSidedGenDeriv_zero : IsJordanTwoSidedGenDeriv (0 : R →+ R) 0 :=
  fun _ ↦ ⟨by simp, by simp⟩

/-- The zero endomorphism is a Jordan generalized derivation associated with `0`. -/
@[simp]
theorem isJordanGenDeriv_zero : IsJordanGenDeriv (0 : R →+ R) 0 := fun _ _ ↦ by simp

end GenDerivDefs

section JordanDerivationIdentities

section NonAssoc

variable {R : Type*} [NonUnitalNonAssocRing R]

/-- In a 2-torsion-free ring, `Δ` is a Jordan derivation iff it satisfies the linearized Jordan
product law `Δ (x * y + y * x) = Δ x * y + y * Δ x + (x * Δ y + Δ y * x)`. -/
theorem isJordanDerivation_iff_jordanMul [IsTwoTorsionFree R] {Δ : R →+ R} :
    AddMonoidHom.IsJordanDerivation Δ ↔
      ∀ x y : R, Δ (x * y + y * x) = Δ x * y + y * Δ x + (x * Δ y + Δ y * x) := by
  refine ⟨fun h x y ↦ ?_, fun h x ↦ ?_⟩
  · rw [h.map_mul_add_mul x y]
    abel
  · apply eq_of_two_nsmul_eq
    have hxx := h x x
    rw [← two_nsmul (x * x), map_nsmul] at hxx
    rw [hxx, two_nsmul]
    abel

/-- Difference bridge for Jordan two-sided generalized derivations: `Φ - Δ` is a Jordan
two-sided centralizer whenever `Φ` is a Jordan two-sided generalized derivation associated with a
Jordan derivation `Δ`. -/
theorem IsJordanTwoSidedGenDeriv.sub_isJordanTwoSidedCentralizer {Φ Δ : R →+ R}
    (hΦ : IsJordanTwoSidedGenDeriv Φ Δ) (hΔ : AddMonoidHom.IsJordanDerivation Δ) :
    IsJordanTwoSidedCentralizer (Φ - Δ) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · simp only [AddMonoidHom.sub_apply, (hΦ x).1, hΔ x, sub_mul]
    abel
  · simp only [AddMonoidHom.sub_apply, (hΦ x).2, hΔ x, mul_sub]
    abel

/-- Difference bridge for Jordan generalized derivations: `Φ - Δ` is a Jordan centralizer
whenever `Φ` is a Jordan generalized derivation associated with a Jordan derivation `Δ`. -/
theorem IsJordanGenDeriv.sub_isJordanCentralizer {Φ Δ : R →+ R}
    (hΦ : IsJordanGenDeriv Φ Δ) (hΔ : AddMonoidHom.IsJordanDerivation Δ) :
    IsJordanCentralizer (Φ - Δ) := by
  rw [isJordanCentralizer_iff_left]
  intro x y
  simp only [AddMonoidHom.sub_apply, hΦ x y, hΔ.map_mul_add_mul x y, sub_mul, mul_sub]
  abel

/-- Reconstruction bridge: if `Φ - Δ` is a centralizer and `Δ` is a ring derivation, then `Φ` is a
two-sided generalized derivation associated with `Δ`. -/
theorem IsTwoSidedGenDeriv.of_sub_isCentralizer {Φ Δ : R →+ R}
    (hΨ : IsCentralizer (Φ - Δ)) (hΔ : AddMonoidHom.IsRingDerivation Δ) :
    IsTwoSidedGenDeriv Φ Δ := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · have hL := hΨ.1 x y
    simp only [AddMonoidHom.sub_apply, sub_mul, sub_eq_iff_eq_add] at hL
    rw [hL, hΔ x y]
    abel
  · have hR := hΨ.2 x y
    simp only [AddMonoidHom.sub_apply, mul_sub, sub_eq_iff_eq_add] at hR
    rw [hR, hΔ x y]
    abel

end NonAssoc

section Assoc

variable {R : Type*} [NonUnitalRing R]

/-- **Herstein's triple-product identity for Jordan derivations**: in a 2-torsion-free associative
ring `R`, every Jordan derivation `Δ` satisfies
`Δ (x * y * x) = Δ x * y * x + x * Δ y * x + x * y * Δ x` for all `x, y : R`. -/
theorem isJordanDerivation_map_mul_mul [IsTwoTorsionFree R] {Δ : R →+ R}
    (hΔ : AddMonoidHom.IsJordanDerivation Δ) (x y : R) :
    Δ (x * y * x) = Δ x * y * x + x * Δ y * x + x * y * Δ x := by
  have h1 := hΔ.map_mul_add_mul x (x * y + y * x)
  have hlhs : Δ (x * (x * y + y * x) + (x * y + y * x) * x) =
      (Δ x * x * y + x * Δ x * y + y * Δ x * x + y * x * Δ x +
        (x * x * Δ y + Δ y * x * x)) + 2 • Δ (x * y * x) := by
    have hmul : x * (x * y + y * x) + (x * y + y * x) * x =
        (x * x * y + y * (x * x)) + 2 • (x * y * x) := by
      rw [two_nsmul]
      noncomm_ring
    rw [hmul, map_add, hΔ.map_mul_add_mul (x * x) y, hΔ x, map_nsmul]
    simp only [add_mul, mul_add, mul_assoc]
    abel
  have hrhs : Δ x * (x * y + y * x) + x * Δ (x * y + y * x) +
      Δ (x * y + y * x) * x + (x * y + y * x) * Δ x =
      (Δ x * x * y + x * Δ x * y + y * Δ x * x + y * x * Δ x +
        (x * x * Δ y + Δ y * x * x)) + 2 • (Δ x * y * x + x * Δ y * x + x * y * Δ x) := by
    rw [hΔ.map_mul_add_mul x y, two_nsmul]
    noncomm_ring
  rw [hlhs, hrhs] at h1
  exact eq_of_two_nsmul_eq (add_left_cancel h1)

end Assoc

end JordanDerivationIdentities

section CommutativeAndTransport

/-- In a 2-torsion-free commutative ring, every Jordan derivation is a ring derivation. -/
theorem isDerivation_of_isJordanDerivation_comm {R : Type*} [NonUnitalCommRing R]
    [IsTwoTorsionFree R] {Δ : R →+ R} (hΔ : AddMonoidHom.IsJordanDerivation Δ) :
    AddMonoidHom.IsRingDerivation Δ := by
  intro x y
  apply eq_of_two_nsmul_eq
  have hJ := hΔ.map_mul_add_mul x y
  rw [mul_comm y x, mul_comm (Δ y) x, mul_comm y (Δ x), ← two_nsmul (x * y), map_nsmul] at hJ
  rw [hJ]
  simp only [two_nsmul]
  abel

/-- In a 2-torsion-free commutative unital ring, every Jordan two-sided generalized derivation
associated with a Jordan derivation `Δ` is a two-sided generalized derivation associated with
`Δ`. -/
theorem isTwoSidedGenDeriv_of_isJordanTwoSidedGenDeriv_comm {R : Type*} [CommRing R]
    [IsTwoTorsionFree R] {Φ Δ : R →+ R} (hΦ : IsJordanTwoSidedGenDeriv Φ Δ)
    (hΔ : AddMonoidHom.IsJordanDerivation Δ) : IsTwoSidedGenDeriv Φ Δ := by
  have hL : AddMonoidHom.IsLeftCentralizer (Φ - Δ) :=
    (hΦ.sub_isJordanTwoSidedCentralizer hΔ).1.isLeftCentralizer_of_ring
  have hR : AddMonoidHom.IsRightCentralizer (Φ - Δ) := fun x y ↦ by
    rw [mul_comm x y, hL y x, mul_comm]
  exact IsTwoSidedGenDeriv.of_sub_isCentralizer ⟨hL, hR⟩
    (isDerivation_of_isJordanDerivation_comm hΔ)

section RingEquivTransport

variable {R S : Type*} [NonUnitalNonAssocSemiring R] [NonUnitalNonAssocSemiring S]

/-- Conjugation along `e : R ≃+* S` preserves and reflects `IsTwoSidedGenDeriv`. -/
theorem isTwoSidedGenDeriv_conj_iff (e : R ≃+* S) {Φ Δ : R →+ R} :
    IsTwoSidedGenDeriv (AddMonoidHom.conj e.toAddEquiv Φ) (AddMonoidHom.conj e.toAddEquiv Δ) ↔
      IsTwoSidedGenDeriv Φ Δ := by
  refine ⟨fun ⟨hL, hR⟩ ↦ ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩,
    fun ⟨hL, hR⟩ ↦ ⟨fun s₁ s₂ ↦ ?_, fun s₁ s₂ ↦ ?_⟩⟩
  · apply e.injective
    simpa [AddMonoidHom.conj_apply, map_mul, map_add] using hL (e x) (e y)
  · apply e.injective
    simpa [AddMonoidHom.conj_apply, map_mul, map_add] using hR (e x) (e y)
  · change e (Φ (e.symm (s₁ * s₂))) = e (Φ (e.symm s₁)) * s₂ + s₁ * e (Δ (e.symm s₂))
    rw [map_mul, hL, map_add, map_mul, map_mul, e.apply_symm_apply, e.apply_symm_apply]
  · change e (Φ (e.symm (s₁ * s₂))) = s₁ * e (Φ (e.symm s₂)) + e (Δ (e.symm s₁)) * s₂
    rw [map_mul, hR, map_add, map_mul, map_mul, e.apply_symm_apply, e.apply_symm_apply]

/-- Conjugation along `e : R ≃+* S` preserves and reflects `IsJordanTwoSidedGenDeriv`. -/
theorem isJordanTwoSidedGenDeriv_conj_iff (e : R ≃+* S) {Φ Δ : R →+ R} :
    IsJordanTwoSidedGenDeriv (AddMonoidHom.conj e.toAddEquiv Φ)
      (AddMonoidHom.conj e.toAddEquiv Δ) ↔ IsJordanTwoSidedGenDeriv Φ Δ := by
  refine ⟨fun h x ↦ ⟨?_, ?_⟩, fun h s ↦ ⟨?_, ?_⟩⟩
  · apply e.injective
    simpa [AddMonoidHom.conj_apply, map_mul, map_add] using (h (e x)).1
  · apply e.injective
    simpa [AddMonoidHom.conj_apply, map_mul, map_add] using (h (e x)).2
  · change e (Φ (e.symm (s * s))) = e (Φ (e.symm s)) * s + s * e (Δ (e.symm s))
    rw [map_mul, (h (e.symm s)).1, map_add, map_mul, map_mul, e.apply_symm_apply]
  · change e (Φ (e.symm (s * s))) = s * e (Φ (e.symm s)) + e (Δ (e.symm s)) * s
    rw [map_mul, (h (e.symm s)).2, map_add, map_mul, map_mul, e.apply_symm_apply]

end RingEquivTransport

end CommutativeAndTransport

end Ring

/-! ### 2. Fošner–Jing theorem on non-unital triangular rings -/

namespace FormalTriangular

open _root_.FormalTriangular

section FosnerJingCorners

variable {A B M : Type*} [NonUnitalRing A] [NonUnitalRing B] [AddCommGroup M]
  [IsTwoTorsionFree A] [IsTwoTorsionFree B] [IsTwoTorsionFree M]
  [SMul A M] [SMul Bᵐᵒᵖ M] [IsNonUnitalModule A M] [IsNonUnitalModule Bᵐᵒᵖ M]
  [SMulCommClass A Bᵐᵒᵖ M]

private lemma jderiv_diagLeft_snd [Ring.IsConditionP B]
    {Δ : _root_.FormalTriangular A B M →+ _root_.FormalTriangular A B M}
    (hΔ : AddMonoidHom.IsJordanDerivation Δ) (a : A) :
    (Δ (diagLeft A B M a)).snd = 0 := by
  refine Ring.eq_zero_of_forall_mul_mul_eq_zero fun b ↦ ?_
  have htriple :=
    congrArg snd (Ring.isJordanDerivation_map_mul_mul hΔ (diagRight A B M b) (diagLeft A B M a))
  have hzero : diagRight A B M b * diagLeft A B M a * diagRight A B M b = 0 := by
    rw [diagRight_mul_diagLeft (IsNonUnitalModule.smul_zero) (IsNonUnitalModule.smul_zero),
      zero_mul]
  rw [hzero, map_zero, zero_snd] at htriple
  simpa [IsNonUnitalModule.smul_zero, IsNonUnitalModule.zero_smul] using htriple.symm

private lemma jderiv_diagRight_fst [Ring.IsConditionP A]
    {Δ : _root_.FormalTriangular A B M →+ _root_.FormalTriangular A B M}
    (hΔ : AddMonoidHom.IsJordanDerivation Δ) (b : B) :
    (Δ (diagRight A B M b)).fst = 0 := by
  refine Ring.eq_zero_of_forall_mul_mul_eq_zero fun a ↦ ?_
  have htriple :=
    congrArg fst (Ring.isJordanDerivation_map_mul_mul hΔ (diagLeft A B M a) (diagRight A B M b))
  have hzero : diagLeft A B M a * diagRight A B M b * diagLeft A B M a = 0 := by
    rw [diagLeft_mul_diagRight (IsNonUnitalModule.smul_zero) (IsNonUnitalModule.smul_zero),
      zero_mul]
  rw [hzero, map_zero, zero_fst] at htriple
  simpa [IsNonUnitalModule.smul_zero, IsNonUnitalModule.zero_smul] using htriple.symm

private lemma jderiv_offDiagMk_fst [Ring.IsConditionP A]
    {Δ : _root_.FormalTriangular A B M →+ _root_.FormalTriangular A B M}
    (hΔ : AddMonoidHom.IsJordanDerivation Δ) (m : M) :
    (Δ (offDiagMk A B M m)).fst = 0 := by
  refine Ring.eq_zero_of_forall_mul_mul_eq_zero fun a ↦ ?_
  have htriple :=
    congrArg fst (Ring.isJordanDerivation_map_mul_mul hΔ (diagLeft A B M a) (offDiagMk A B M m))
  have hzero : diagLeft A B M a * offDiagMk A B M m * diagLeft A B M a = 0 := by
    rw [diagLeft_mul_offDiagMk (IsNonUnitalModule.zero_smul),
      offDiagMk_mul_diagLeft (IsNonUnitalModule.zero_smul) (IsNonUnitalModule.zero_smul)]
  rw [hzero, map_zero, zero_fst] at htriple
  simpa using htriple.symm

private lemma jderiv_offDiagMk_snd [Ring.IsConditionP B]
    {Δ : _root_.FormalTriangular A B M →+ _root_.FormalTriangular A B M}
    (hΔ : AddMonoidHom.IsJordanDerivation Δ) (m : M) :
    (Δ (offDiagMk A B M m)).snd = 0 := by
  refine Ring.eq_zero_of_forall_mul_mul_eq_zero fun b ↦ ?_
  have htriple :=
    congrArg snd (Ring.isJordanDerivation_map_mul_mul hΔ (diagRight A B M b) (offDiagMk A B M m))
  have hzero : diagRight A B M b * offDiagMk A B M m * diagRight A B M b = 0 := by
    rw [diagRight_mul_offDiagMk (IsNonUnitalModule.zero_smul) (IsNonUnitalModule.zero_smul),
      zero_mul]
  rw [hzero, map_zero, zero_snd] at htriple
  simpa using htriple.symm

private lemma jderiv_diagLeft_diagRight [Ring.IsConditionP A] [Ring.IsConditionP B]
    {Δ : _root_.FormalTriangular A B M →+ _root_.FormalTriangular A B M}
    (hΔ : AddMonoidHom.IsJordanDerivation Δ) (a : A) (b : B) :
    Δ (diagLeft A B M a * diagRight A B M b) =
      Δ (diagLeft A B M a) * diagRight A B M b + diagLeft A B M a * Δ (diagRight A B M b) := by
  have hJ := (Ring.isJordanDerivation_iff_jordanMul.mp hΔ) (diagLeft A B M a) (diagRight A B M b)
  have h01 : diagLeft A B M a * diagRight A B M b = 0 :=
    diagLeft_mul_diagRight IsNonUnitalModule.smul_zero IsNonUnitalModule.smul_zero a b
  have h02 : diagRight A B M b * diagLeft A B M a = 0 :=
    diagRight_mul_diagLeft IsNonUnitalModule.smul_zero IsNonUnitalModule.smul_zero b a
  have h03 : Δ (diagRight A B M b) * diagLeft A B M a = 0 := by
    ext <;> simp [jderiv_diagRight_fst hΔ b, IsNonUnitalModule.zero_smul]
  have h04 : diagRight A B M b * Δ (diagLeft A B M a) = 0 := by
    ext <;> simp [jderiv_diagLeft_snd hΔ a, IsNonUnitalModule.zero_smul]
  rw [h01, h02, add_zero, map_zero, h03, h04, add_zero, add_zero] at hJ
  rw [h01, map_zero]
  exact hJ

private lemma jderiv_diagRight_diagLeft [Ring.IsConditionP A] [Ring.IsConditionP B]
    {Δ : _root_.FormalTriangular A B M →+ _root_.FormalTriangular A B M}
    (hΔ : AddMonoidHom.IsJordanDerivation Δ) (b : B) (a : A) :
    Δ (diagRight A B M b * diagLeft A B M a) =
      Δ (diagRight A B M b) * diagLeft A B M a + diagRight A B M b * Δ (diagLeft A B M a) := by
  have h01 : diagRight A B M b * diagLeft A B M a = 0 :=
    diagRight_mul_diagLeft IsNonUnitalModule.smul_zero IsNonUnitalModule.smul_zero b a
  have h02 : Δ (diagRight A B M b) * diagLeft A B M a = 0 := by
    ext <;> simp [jderiv_diagRight_fst hΔ b, IsNonUnitalModule.zero_smul]
  have h03 : diagRight A B M b * Δ (diagLeft A B M a) = 0 := by
    ext <;> simp [jderiv_diagLeft_snd hΔ a, IsNonUnitalModule.zero_smul]
  rw [h01, map_zero, h02, h03, add_zero]

private lemma jderiv_offDiagMk_diagLeft [Ring.IsConditionP A] [Ring.IsConditionP B]
    {Δ : _root_.FormalTriangular A B M →+ _root_.FormalTriangular A B M}
    (hΔ : AddMonoidHom.IsJordanDerivation Δ) (m : M) (a : A) :
    Δ (offDiagMk A B M m * diagLeft A B M a) =
      Δ (offDiagMk A B M m) * diagLeft A B M a + offDiagMk A B M m * Δ (diagLeft A B M a) := by
  have h01 : offDiagMk A B M m * diagLeft A B M a = 0 :=
    offDiagMk_mul_diagLeft IsNonUnitalModule.zero_smul IsNonUnitalModule.zero_smul m a
  have h02 : Δ (offDiagMk A B M m) * diagLeft A B M a = 0 := by
    ext <;> simp [jderiv_offDiagMk_fst hΔ m, IsNonUnitalModule.zero_smul]
  have h03 : offDiagMk A B M m * Δ (diagLeft A B M a) = 0 := by
    ext <;> simp [jderiv_diagLeft_snd hΔ a, IsNonUnitalModule.zero_smul]
  rw [h01, map_zero, h02, h03, add_zero]

private lemma jderiv_diagLeft_offDiagMk [Ring.IsConditionP A] [Ring.IsConditionP B]
    {Δ : _root_.FormalTriangular A B M →+ _root_.FormalTriangular A B M}
    (hΔ : AddMonoidHom.IsJordanDerivation Δ) (a : A) (m : M) :
    Δ (diagLeft A B M a * offDiagMk A B M m) =
      Δ (diagLeft A B M a) * offDiagMk A B M m + diagLeft A B M a * Δ (offDiagMk A B M m) := by
  have hJ := (Ring.isJordanDerivation_iff_jordanMul.mp hΔ) (diagLeft A B M a) (offDiagMk A B M m)
  rw [map_add, jderiv_offDiagMk_diagLeft hΔ m a] at hJ
  have hadd :
      (Δ (diagLeft A B M a) * offDiagMk A B M m + offDiagMk A B M m * Δ (diagLeft A B M a)) +
        (diagLeft A B M a * Δ (offDiagMk A B M m) +
          Δ (offDiagMk A B M m) * diagLeft A B M a) =
      (Δ (diagLeft A B M a) * offDiagMk A B M m + diagLeft A B M a * Δ (offDiagMk A B M m)) +
        (Δ (offDiagMk A B M m) * diagLeft A B M a +
          offDiagMk A B M m * Δ (diagLeft A B M a)) := by
    abel
  rw [hadd] at hJ
  exact add_right_cancel hJ

private lemma jderiv_diagRight_offDiagMk [Ring.IsConditionP A] [Ring.IsConditionP B]
    {Δ : _root_.FormalTriangular A B M →+ _root_.FormalTriangular A B M}
    (hΔ : AddMonoidHom.IsJordanDerivation Δ) (b : B) (m : M) :
    Δ (diagRight A B M b * offDiagMk A B M m) =
      Δ (diagRight A B M b) * offDiagMk A B M m + diagRight A B M b * Δ (offDiagMk A B M m) := by
  have h01 : diagRight A B M b * offDiagMk A B M m = 0 :=
    diagRight_mul_offDiagMk IsNonUnitalModule.zero_smul IsNonUnitalModule.zero_smul b m
  have h02 : Δ (diagRight A B M b) * offDiagMk A B M m = 0 := by
    ext <;> simp [jderiv_diagRight_fst hΔ b, IsNonUnitalModule.zero_smul]
  have h03 : diagRight A B M b * Δ (offDiagMk A B M m) = 0 := by
    ext <;> simp [jderiv_offDiagMk_snd hΔ m, IsNonUnitalModule.zero_smul]
  rw [h01, map_zero, h02, h03, add_zero]

private lemma jderiv_offDiagMk_diagRight [Ring.IsConditionP A] [Ring.IsConditionP B]
    {Δ : _root_.FormalTriangular A B M →+ _root_.FormalTriangular A B M}
    (hΔ : AddMonoidHom.IsJordanDerivation Δ) (m : M) (b : B) :
    Δ (offDiagMk A B M m * diagRight A B M b) =
      Δ (offDiagMk A B M m) * diagRight A B M b + offDiagMk A B M m * Δ (diagRight A B M b) := by
  have hJ := (Ring.isJordanDerivation_iff_jordanMul.mp hΔ) (offDiagMk A B M m) (diagRight A B M b)
  rw [map_add, jderiv_diagRight_offDiagMk hΔ b m] at hJ
  have hadd :
      (Δ (offDiagMk A B M m) * diagRight A B M b +
          diagRight A B M b * Δ (offDiagMk A B M m)) +
        (offDiagMk A B M m * Δ (diagRight A B M b) +
          Δ (diagRight A B M b) * offDiagMk A B M m) =
      (Δ (offDiagMk A B M m) * diagRight A B M b +
          offDiagMk A B M m * Δ (diagRight A B M b)) +
        (Δ (diagRight A B M b) * offDiagMk A B M m +
          diagRight A B M b * Δ (offDiagMk A B M m)) := by
    abel
  rw [hadd] at hJ
  exact add_right_cancel hJ

private lemma jderiv_offDiagMk_offDiagMk [Ring.IsConditionP A] [Ring.IsConditionP B]
    {Δ : _root_.FormalTriangular A B M →+ _root_.FormalTriangular A B M}
    (hΔ : AddMonoidHom.IsJordanDerivation Δ) (m₁ m₂ : M) :
    Δ (offDiagMk A B M m₁ * offDiagMk A B M m₂) =
      Δ (offDiagMk A B M m₁) * offDiagMk A B M m₂ +
        offDiagMk A B M m₁ * Δ (offDiagMk A B M m₂) := by
  have h01 : offDiagMk A B M m₁ * offDiagMk A B M m₂ = 0 :=
    offDiagMk_mul_offDiagMk IsNonUnitalModule.zero_smul IsNonUnitalModule.zero_smul m₁ m₂
  have h02 : Δ (offDiagMk A B M m₁) * offDiagMk A B M m₂ = 0 := by
    ext <;> simp [jderiv_offDiagMk_fst hΔ m₁, IsNonUnitalModule.zero_smul]
  have h03 : offDiagMk A B M m₁ * Δ (offDiagMk A B M m₂) = 0 := by
    ext <;> simp [jderiv_offDiagMk_snd hΔ m₂, IsNonUnitalModule.zero_smul]
  rw [h01, map_zero, h02, h03, add_zero]

end FosnerJingCorners

section FosnerJing

variable {A B M : Type*} [NonUnitalRing A] [NonUnitalRing B] [AddCommGroup M]
  [IsTwoTorsionFree A] [IsTwoTorsionFree B] [IsTwoTorsionFree M]
  [Ring.IsConditionP A] [Ring.IsConditionP B]
  [SMul A M] [SMul Bᵐᵒᵖ M] [IsNonUnitalModule A M] [IsNonUnitalModule Bᵐᵒᵖ M]
  [SMulCommClass A Bᵐᵒᵖ M]
  [FaithfulSMul A M] [FaithfulSMul Bᵐᵒᵖ M]
  [IsNondegenerateSMul A M] [IsNondegenerateSMul Bᵐᵒᵖ M]

omit [FaithfulSMul Bᵐᵒᵖ M] [IsNondegenerateSMul A M] in
private lemma jderiv_diagLeft_diagLeft
    {Δ : _root_.FormalTriangular A B M →+ _root_.FormalTriangular A B M}
    (hΔ : AddMonoidHom.IsJordanDerivation Δ) (a₁ a₂ : A) :
    Δ (diagLeft A B M a₁ * diagLeft A B M a₂) =
      Δ (diagLeft A B M a₁) * diagLeft A B M a₂ + diagLeft A B M a₁ * Δ (diagLeft A B M a₂) := by
  rw [← sub_eq_zero]
  set D : _root_.FormalTriangular A B M :=
    Δ (diagLeft A B M a₁ * diagLeft A B M a₂) -
      (Δ (diagLeft A B M a₁) * diagLeft A B M a₂ + diagLeft A B M a₁ * Δ (diagLeft A B M a₂))
  have hmulLL : diagLeft A B M a₁ * diagLeft A B M a₂ = diagLeft A B M (a₁ * a₂) :=
    diagLeft_mul_diagLeft (A := A) (B := B) (M := M)
      IsNonUnitalModule.smul_zero IsNonUnitalModule.zero_smul a₁ a₂
  have hDsnd : D.snd = 0 := by
    simp [D, hmulLL, jderiv_diagLeft_snd hΔ]
  have hDfst : D.fst = 0 := by
    refine eq_zero_of_forall_smul_eq_zero_left (R := A) (M := M) fun m ↦ ?_
    have h1 := jderiv_diagLeft_offDiagMk hΔ (a₁ * a₂) m
    have h2 : Δ (diagLeft A B M a₁ * (diagLeft A B M a₂ * offDiagMk A B M m)) =
        (Δ (diagLeft A B M a₁) * diagLeft A B M a₂ + diagLeft A B M a₁ * Δ (diagLeft A B M a₂)) *
          offDiagMk A B M m +
        (diagLeft A B M a₁ * diagLeft A B M a₂) * Δ (offDiagMk A B M m) := by
      rw [diagLeft_mul_offDiagMk (A := A) (B := B) (M := M) IsNonUnitalModule.zero_smul]
      rw [jderiv_diagLeft_offDiagMk hΔ a₁ (a₂ • m)]
      rw [← diagLeft_mul_offDiagMk (A := A) (B := B) (M := M) IsNonUnitalModule.zero_smul a₂ m]
      rw [jderiv_diagLeft_offDiagMk hΔ a₂ m]
      noncomm_ring
    rw [← mul_assoc, hmulLL] at h2
    have hmul : D * offDiagMk A B M m = 0 := by
      have heq := h1.symm.trans h2
      have hsub : (Δ (diagLeft A B M (a₁ * a₂)) -
          (Δ (diagLeft A B M a₁) * diagLeft A B M a₂ +
            diagLeft A B M a₁ * Δ (diagLeft A B M a₂))) * offDiagMk A B M m = 0 := by
        rw [sub_mul, sub_eq_zero]
        exact add_right_cancel heq
      simpa [D, hmulLL] using hsub
    simpa [IsNonUnitalModule.zero_smul] using congrArg offDiag hmul
  have hDoff : D.offDiag = 0 := by
    refine eq_zero_of_forall_smul_eq_zero (A := Bᵐᵒᵖ) fun b ↦ ?_
    obtain ⟨b, rfl⟩ := op_surjective b
    have hrel : ∀ a : A, op b • (Δ (diagLeft A B M a)).offDiag =
        -(a • (Δ (diagRight A B M b)).offDiag) := by
      intro a
      have hlr := congrArg offDiag (jderiv_diagLeft_diagRight hΔ a b)
      have h0 : diagLeft A B M a * diagRight A B M b = 0 :=
        diagLeft_mul_diagRight IsNonUnitalModule.smul_zero IsNonUnitalModule.smul_zero a b
      rw [h0, map_zero, zero_offDiag] at hlr
      simp only [add_offDiag, mul_offDiag, diagRight_offDiag, diagRight_snd,
        diagLeft_fst, diagLeft_offDiag, IsNonUnitalModule.smul_zero, zero_add, add_zero] at hlr
      exact eq_neg_of_add_eq_zero_left hlr.symm
    have h12 : (Δ (diagLeft A B M a₁ * diagLeft A B M a₂)).offDiag =
        (Δ (diagLeft A B M (a₁ * a₂))).offDiag := by
      rw [hmulLL]
    have hprod : (Δ (diagLeft A B M a₁) * diagLeft A B M a₂ +
        diagLeft A B M a₁ * Δ (diagLeft A B M a₂)).offDiag =
        a₁ • (Δ (diagLeft A B M a₂)).offDiag := by
      simp [IsNonUnitalModule.smul_zero, IsNonUnitalModule.zero_smul]
    rw [sub_offDiag, h12, hprod, sub_eq_add_neg, IsNonUnitalModule.smul_add, smul_neg_nu,
      hrel (a₁ * a₂), ← smul_comm a₁ (op b), hrel a₂, smul_neg_nu, neg_neg,
      IsNonUnitalModule.mul_smul, neg_add_cancel]
  exact _root_.FormalTriangular.ext hDfst hDoff hDsnd

omit [FaithfulSMul A M] [IsNondegenerateSMul Bᵐᵒᵖ M] in
private lemma jderiv_diagRight_diagRight
    {Δ : _root_.FormalTriangular A B M →+ _root_.FormalTriangular A B M}
    (hΔ : AddMonoidHom.IsJordanDerivation Δ) (b₁ b₂ : B) :
    Δ (diagRight A B M b₁ * diagRight A B M b₂) =
      Δ (diagRight A B M b₁) * diagRight A B M b₂ +
        diagRight A B M b₁ * Δ (diagRight A B M b₂) := by
  rw [← sub_eq_zero]
  set E : _root_.FormalTriangular A B M :=
    Δ (diagRight A B M b₁ * diagRight A B M b₂) -
      (Δ (diagRight A B M b₁) * diagRight A B M b₂ +
        diagRight A B M b₁ * Δ (diagRight A B M b₂))
  have hmulRR : diagRight A B M b₁ * diagRight A B M b₂ = diagRight A B M (b₁ * b₂) :=
    diagRight_mul_diagRight (A := A) (B := B) (M := M)
      IsNonUnitalModule.zero_smul IsNonUnitalModule.smul_zero b₁ b₂
  have hEfst : E.fst = 0 := by
    simp [E, hmulRR, jderiv_diagRight_fst hΔ]
  have hEsnd : E.snd = 0 := by
    have hop : op E.snd = 0 := by
      refine eq_zero_of_forall_smul_eq_zero_left (R := Bᵐᵒᵖ) (M := M) fun m ↦ ?_
      have h1 := jderiv_offDiagMk_diagRight hΔ m (b₁ * b₂)
      have h2 : Δ ((offDiagMk A B M m * diagRight A B M b₁) * diagRight A B M b₂) =
          Δ (offDiagMk A B M m) * (diagRight A B M b₁ * diagRight A B M b₂) +
          offDiagMk A B M m *
            (Δ (diagRight A B M b₁) * diagRight A B M b₂ +
              diagRight A B M b₁ * Δ (diagRight A B M b₂)) := by
        rw [offDiagMk_mul_diagRight (A := A) (B := B) (M := M) IsNonUnitalModule.zero_smul]
        rw [jderiv_offDiagMk_diagRight hΔ (op b₁ • m) b₂]
        rw [← offDiagMk_mul_diagRight (A := A) (B := B) (M := M) IsNonUnitalModule.zero_smul m b₁]
        rw [jderiv_offDiagMk_diagRight hΔ m b₁]
        noncomm_ring
      rw [mul_assoc, hmulRR] at h2
      have hmul : offDiagMk A B M m * E = 0 := by
        have heq := h1.symm.trans h2
        have hsub : offDiagMk A B M m * (Δ (diagRight A B M (b₁ * b₂)) -
            (Δ (diagRight A B M b₁) * diagRight A B M b₂ +
              diagRight A B M b₁ * Δ (diagRight A B M b₂))) = 0 := by
          rw [mul_sub, sub_eq_zero]
          exact add_left_cancel heq
        simpa [E, hmulRR] using hsub
      have hoff : (offDiagMk A B M m * E).offDiag = 0 := congrArg offDiag hmul
      simpa [IsNonUnitalModule.zero_smul] using hoff
    exact op_injective hop
  have hEoff : E.offDiag = 0 := by
    refine eq_zero_of_forall_smul_eq_zero (A := A) fun a ↦ ?_
    have hrel : ∀ b : B, a • (Δ (diagRight A B M b)).offDiag =
        -(op b • (Δ (diagLeft A B M a)).offDiag) := by
      intro b
      have hlr := congrArg offDiag (jderiv_diagLeft_diagRight hΔ a b)
      have h0 : diagLeft A B M a * diagRight A B M b = 0 :=
        diagLeft_mul_diagRight IsNonUnitalModule.smul_zero IsNonUnitalModule.smul_zero a b
      rw [h0, map_zero, zero_offDiag] at hlr
      simp only [add_offDiag, mul_offDiag, diagRight_offDiag, diagRight_snd,
        diagLeft_fst, diagLeft_offDiag, IsNonUnitalModule.smul_zero, zero_add, add_zero] at hlr
      exact eq_neg_of_add_eq_zero_right hlr.symm
    have h12 : (Δ (diagRight A B M b₁ * diagRight A B M b₂)).offDiag =
        (Δ (diagRight A B M (b₁ * b₂))).offDiag := by
      rw [hmulRR]
    have hprod : (Δ (diagRight A B M b₁) * diagRight A B M b₂ +
        diagRight A B M b₁ * Δ (diagRight A B M b₂)).offDiag =
        op b₂ • (Δ (diagRight A B M b₁)).offDiag := by
      simp [IsNonUnitalModule.smul_zero, IsNonUnitalModule.zero_smul]
    rw [sub_offDiag, h12, hprod, sub_eq_add_neg, IsNonUnitalModule.smul_add, smul_neg_nu,
      hrel (b₁ * b₂), smul_comm a (op b₂), hrel b₁, smul_neg_nu, neg_neg,
      ← IsNonUnitalModule.mul_smul, ← op_mul, neg_add_cancel]
  exact _root_.FormalTriangular.ext hEfst hEoff hEsnd

/-- **Fošner--Jing theorem on non-unital triangular rings** (Fošner--Jing's non-unital triangular
extension of J.-H. Zhang and W.-Y. Yu, *Jordan derivations of triangular algebras*, Linear Algebra
Appl. 2006, DOI: `10.1016/j.laa.2006.04.015`): over 2-torsion-free associative rings `A` and `B`
satisfying Condition (P) and a 2-torsion-free faithful nondegenerate `(A, B)`-bimodule `M`, every
Jordan derivation on `_root_.FormalTriangular A B M` is a ring derivation. -/
theorem isDerivation_of_isJordanDerivation
    {Δ : _root_.FormalTriangular A B M →+ _root_.FormalTriangular A B M}
    (hΔ : AddMonoidHom.IsJordanDerivation Δ) : AddMonoidHom.IsRingDerivation Δ := by
  intro x y
  rw [eq_diagLeft_add_offDiagMk_add_diagRight x, eq_diagLeft_add_offDiagMk_add_diagRight y]
  simp only [add_mul, mul_add, map_add,
    jderiv_diagLeft_diagLeft hΔ, jderiv_diagLeft_offDiagMk hΔ, jderiv_diagLeft_diagRight hΔ,
    jderiv_offDiagMk_diagLeft hΔ, jderiv_offDiagMk_offDiagMk hΔ, jderiv_offDiagMk_diagRight hΔ,
    jderiv_diagRight_diagLeft hΔ, jderiv_diagRight_offDiagMk hΔ, jderiv_diagRight_diagRight hΔ]
  abel

end FosnerJing

end FormalTriangular

end PaperLib
