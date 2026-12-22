module

public import PaperLib.RingTheory.Artinian.StronglyPiRegular
public import PaperLib.RingTheory.Idempotents.CleanExchange
public import PaperLib.RingTheory.Semisimple.Homological

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.Tactic.NoncommRing
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Strongly Regular, Unit-Regular, $\pi$-Regular, and Semiregular Rings

Building on `Ring.IsVonNeumannRegular` (`PaperLib.Topology.Separation.PSpace`, re-exported in
`PaperLib.RingTheory.Semisimple.Homological`), Peirce shears and Nicholson exchange rings
(`PaperLib.RingTheory.Idempotents.{CentralBoolean,CleanExchange}`), strongly $\pi$-regular
rings (`PaperLib.RingTheory.Artinian.StronglyPiRegular`), and the noncommutative reduced
hierarchy (`PaperLib.RingTheory.Nilpotent.ReducedHierarchy`), this module develops the four
classical generalizations and refinements of von Neumann regularity over arbitrary associative
unital rings:

1. **Strongly regular rings (`PaperLib.Ring.IsStronglyRegular`)**: Forsythe–McCoy and
   Arens–Kaplansky characterizations (`PaperLib.Ring.IsStronglyRegular.toIsReduced`,
   `PaperLib.Ring.IsStronglyRegular.toIsVonNeumannRegular`, `PaperLib.Ring.isStronglyRegular_tfae`),
   commuting generalized inverses (`PaperLib.Ring.IsStronglyRegular.exists_commute_mul_self`), and
   division-ring and Boolean-ring instances.
2. **Unit-regular rings (`PaperLib.Ring.IsUnitRegular`)**: Ehrlich's unit-times-idempotent
   factorization (`PaperLib.Ring.isUnitRegular_iff_exists_isUnit_mul_isIdempotentElem`,
   `PaperLib.Ring.isUnitRegular_iff_exists_isIdempotentElem_mul_isUnit`), Dedekind finiteness,
   strong-to-unit subsumption (`PaperLib.Ring.IsStronglyRegular.toIsUnitRegular`), and
   unit-regularity of finite-dimensional vector-space endomorphism rings
   (`PaperLib.Ring.instIsUnitRegularModuleEnd`), matrix rings over division rings
   (`PaperLib.Matrix.instIsUnitRegular`), and arbitrary semisimple rings
   (`PaperLib.IsSemisimpleRing.isUnitRegular`).
3. **$\pi$-regular rings (`PaperLib.Ring.IsPiRegular`)**: positive-exponent guard `1 ≤ n`,
   subsumption of von Neumann regular and strongly $\pi$-regular rings
   (`PaperLib.Ring.IsVonNeumannRegular.toIsPiRegular`,
   `PaperLib.IsStronglyPiRegular.toIsPiRegular`),
   strong $\pi$-regularity of strongly regular rings
   (`PaperLib.Ring.IsStronglyRegular.toIsStronglyPiRegular`), and collapse of reduced $\pi$-regular
   rings to strongly regular rings (`PaperLib.Ring.IsPiRegular.toIsStronglyRegular_of_isReduced`,
   `PaperLib.Ring.isStronglyRegular_tfae_of_isReduced`).
4. **Von Neumann regular exchange property and Nicholson semiregular rings
   (`PaperLib.Ring.IsSemiRegular`)**: the right Peirce-shear exchange theorem
   (`PaperLib.Ring.IsVonNeumannRegular.toIsExchangeRing`), semiregular rings
   (`PaperLib.Ring.IsSemiRegular`, `PaperLib.Ring.isSemiRegular_iff`), subsumption of von Neumann
   regular and semiperfect rings (`PaperLib.Ring.IsVonNeumannRegular.toIsSemiRegular`,
   `PaperLib.IsSemiperfectRing.toIsSemiRegular`), and the semiregular-to-exchange implication
   (`PaperLib.Ring.IsSemiRegular.toIsExchangeRing`).
5. **Permanence and separating nontrivial witnesses**: isomorphism, opposite-ring, direct-product,
   quotient, and idempotent-corner permanence across the hierarchy, together with concrete
   separations on `Matrix (Fin 2) (Fin 2) ℚ`, `ZMod 4`, `ℕ → ℚ`, and `ℤ`.

## Main definitions

- `PaperLib.Ring.IsStronglyRegular`, `PaperLib.Ring.isStronglyRegular_iff`: strongly regular rings
  (`∀ a : R, ∃ x : R, a = a ^ 2 * x`).
- `PaperLib.Ring.IsUnitRegular`, `PaperLib.Ring.isUnitRegular_iff`: unit-regular rings
  (`∀ a : R, ∃ u : Rˣ, a * u * a = a`).
- `PaperLib.Ring.IsPiRegular`, `PaperLib.Ring.isPiRegular_iff`: $\pi$-regular rings
  (`∀ a : R, ∃ n ≥ 1, ∃ x : R, a ^ n * x * a ^ n = a ^ n`).
- `PaperLib.Ring.IsSemiRegular`, `PaperLib.Ring.isSemiRegular_iff`: semiregular rings (von Neumann
  regular quotient `R ⧸ Ring.jacobson R` with idempotent lifting).

## Main results

- `PaperLib.Ring.IsStronglyRegular.toIsReduced`,
  `PaperLib.Ring.IsStronglyRegular.toIsVonNeumannRegular`, `PaperLib.Ring.isStronglyRegular_tfae`,
  `PaperLib.Ring.isStronglyRegular_iff_isVonNeumannRegular_and_isReduced`,
  `PaperLib.Ring.isStronglyRegular_iff_isVonNeumannRegular_and_isIdempotentCentral`,
  `PaperLib.Ring.IsStronglyRegular.exists_commute_mul_self`,
  `PaperLib.DivisionRing.instIsStronglyRegular`, `PaperLib.BooleanRing.instIsStronglyRegular`.
- `PaperLib.Ring.IsUnitRegular.toIsVonNeumannRegular`,
  `PaperLib.Ring.IsUnitRegular.isDedekindFiniteMonoid`,
  `PaperLib.Ring.isUnitRegular_iff_exists_isUnit_mul_isIdempotentElem`,
  `PaperLib.Ring.isUnitRegular_iff_exists_isIdempotentElem_mul_isUnit`,
  `PaperLib.Ring.IsStronglyRegular.toIsUnitRegular`, `PaperLib.Ring.instIsUnitRegularModuleEnd`,
  `PaperLib.Matrix.instIsUnitRegular`, `PaperLib.IsSemisimpleRing.isUnitRegular`.
- `PaperLib.Ring.IsVonNeumannRegular.toIsPiRegular`, `PaperLib.IsStronglyPiRegular.toIsPiRegular`,
  `PaperLib.Ring.IsStronglyRegular.toIsStronglyPiRegular`,
  `PaperLib.Ring.IsPiRegular.toIsStronglyRegular_of_isReduced`,
  `PaperLib.Ring.isStronglyRegular_tfae_of_isReduced`.
- `PaperLib.Ring.IsVonNeumannRegular.toIsExchangeRing`,
  `PaperLib.Ring.IsVonNeumannRegular.toIsSemiRegular`, `PaperLib.IsSemiperfectRing.toIsSemiRegular`,
  `PaperLib.Ring.IsSemiRegular.toIsExchangeRing`.
- `PaperLib.RingEquiv.isStronglyRegular_iff`, `PaperLib.RingEquiv.isUnitRegular_iff`,
  `PaperLib.RingEquiv.isPiRegular_iff`, `PaperLib.RingEquiv.isSemiRegular_iff`,
  `PaperLib.Ring.IsVonNeumannRegular.of_surjective`,
  `PaperLib.Ring.IsStronglyRegular.of_surjective`,
  `PaperLib.Ring.IsPiRegular.of_surjective`, `PaperLib.MulOpposite.isVonNeumannRegular_iff`,
  `PaperLib.MulOpposite.isStronglyRegular_iff`, `PaperLib.MulOpposite.isUnitRegular_iff`,
  `PaperLib.MulOpposite.isPiRegular_iff`, `PaperLib.Prod.isVonNeumannRegular_iff`,
  `PaperLib.Prod.isStronglyRegular_iff`, `PaperLib.Prod.isUnitRegular_iff`,
  `PaperLib.Pi.isVonNeumannRegular_iff`, `PaperLib.Pi.isStronglyRegular_iff`,
  `PaperLib.Pi.isUnitRegular_iff`, `PaperLib.IsIdempotentElem.isVonNeumannRegular_corner`,
  `PaperLib.IsIdempotentElem.isStronglyRegular_corner`,
  `PaperLib.IsIdempotentElem.isPiRegular_corner`.
- `PaperLib.Matrix.isUnitRegular_fin_two_rat`, `PaperLib.Matrix.not_isStronglyRegular_fin_two_rat`,
  `PaperLib.Matrix.isUnitRegular_and_not_isStronglyRegular_fin_two_rat`,
  `PaperLib.Ring.isSemiRegular_zmod_four`,
  `PaperLib.Ring.isSemiRegular_and_not_isVonNeumannRegular_zmod_four`,
  `PaperLib.Ring.isPiRegular_zmod_four`,
  `PaperLib.Ring.isPiRegular_and_not_isVonNeumannRegular_zmod_four`,
  `PaperLib.Ring.not_isSemiperfectRing_nat_fun_rat_vnr`,
  `PaperLib.Ring.isSemiRegular_and_not_isSemiperfectRing_nat_fun_rat_vnr`,
  `PaperLib.Int.not_isSemiRegular`, `PaperLib.Int.not_isPiRegular`,
  `PaperLib.Int.not_isUnitRegular`, `PaperLib.Int.not_isStronglyRegular`.

## Implementation notes

All four core ring classes are `Prop`-valued, so plain `public section` suffices.

## References

- T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics **189**, Springer,
  New York, 1999, DOI `10.1007/978-1-4612-0525-8`.
- K. R. Goodearl, *Von Neumann Regular Rings*, Monographs and Studies in Mathematics **4**, Pitman,
  London, 1979.
- C. Faith, *Lectures on Injective Modules and Quotient Rings*, Lecture Notes in Mathematics
  **49**, Springer-Verlag, Berlin, 1967, DOI `10.1007/bfb0074319`.
- W. K. Nicholson, *Lifting idempotents and exchange rings*, *Trans. Amer. Math. Soc.* **229**
  (1977), 269–278, DOI `10.1090/s0002-9947-1977-0439876-2`.
- K. Koh, *On von Neumann regular rings*, *Canad. Math. Bull.* **17** (1974), 527–529,
  DOI `10.4153/cmb-1974-055-1`.
- Y. Zhou, *Generalizations of perfect, semiperfect, and semiregular rings*, *Algebra Colloq.*
  **7** (2000), no. 3, 305–318, DOI `10.1007/s10011-000-0305-9`.
* Peter Danchev, Arash Javan, Omid Hasanzadeh, Mina Doostalizadeh, Ahmad Moussavi, *Rings such
  that, for each unit $u$, $u^n-1$ belongs to the $\Delta(R)$*, arXiv:2411.09416 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Ring

namespace PaperLib

namespace Ring

/-! ### 1. Definitions and Basic Equivalence Characterizations -/

section Defs
variable {R : Type*} [Ring R]

variable (R) in
/-- A ring `R` is *strongly regular* (Arens–Kaplansky) if for every `a : R` there exists `x : R`
such that `a = a ^ 2 * x`. -/
class IsStronglyRegular : Prop where
  /-- Every element `a : R` factors on the right of its square (`a = a ^ 2 * x`). -/
  exists_sq_mul : ∀ a : R, ∃ x : R, a = a ^ 2 * x

/-- Unfolding equivalence for `PaperLib.Ring.IsStronglyRegular`. -/
@[grind =] theorem isStronglyRegular_iff : IsStronglyRegular R ↔ ∀ a : R, ∃ x : R, a = a ^ 2 * x :=
  ⟨fun h ↦ h.exists_sq_mul, fun h ↦ ⟨h⟩⟩

variable (R) in
/-- A ring `R` is *unit-regular* (Ehrlich) if for every `a : R` there exists a two-sided unit
`u : Rˣ` such that `a * (u : R) * a = a`. -/
class IsUnitRegular : Prop where
  /-- Every element `a : R` admits a unit inner inverse `u : Rˣ` with `a * u * a = a`. -/
  exists_unit_mul_self : ∀ a : R, ∃ u : Rˣ, a * (u : R) * a = a

/-- Unfolding equivalence for `PaperLib.Ring.IsUnitRegular`. -/
@[grind =] theorem isUnitRegular_iff : IsUnitRegular R ↔ ∀ a : R, ∃ u : Rˣ, a * (u : R) * a = a :=
  ⟨fun h ↦ h.exists_unit_mul_self, fun h ↦ ⟨h⟩⟩

variable (R) in
/-- A ring `R` is *$\pi$-regular* (McCoy) if for every `a : R` there exist a positive exponent
`n ≥ 1` and `x : R` such that `a ^ n * x * a ^ n = a ^ n`. -/
class IsPiRegular : Prop where
  /-- Every element admits a positive power that is von Neumann regular. -/
  exists_pow_mul_self : ∀ a : R, ∃ n ≥ 1, ∃ x : R, a ^ n * x * a ^ n = a ^ n

/-- Unfolding equivalence for `PaperLib.Ring.IsPiRegular`. -/
@[grind =]
theorem isPiRegular_iff : IsPiRegular R ↔ ∀ a : R, ∃ n ≥ 1, ∃ x : R, a ^ n * x * a ^ n = a ^ n :=
  ⟨fun h ↦ h.exists_pow_mul_self, fun h ↦ ⟨h⟩⟩

variable (R) in
/-- A ring `R` is *semiregular* (Nicholson) if its Jacobson radical quotient `R ⧸ Ring.jacobson R`
is von Neumann regular and every idempotent of `R ⧸ Ring.jacobson R` lifts to an idempotent of
`R`. -/
class IsSemiRegular : Prop where
  /-- The radical quotient `R ⧸ Ring.jacobson R` is von Neumann regular. -/
  isVonNeumannRegular_quotient : IsVonNeumannRegular (R ⧸ jacobson R)
  /-- Every idempotent of `R ⧸ Ring.jacobson R` lifts to an idempotent of `R`. -/
  exists_isIdempotentElem_eq :
    ∀ e : R ⧸ jacobson R, IsIdempotentElem e →
      ∃ f : R, IsIdempotentElem f ∧ Ideal.Quotient.mk (jacobson R) f = e

attribute [instance] IsSemiRegular.isVonNeumannRegular_quotient

/-- Unfolding equivalence for `PaperLib.Ring.IsSemiRegular`. -/
@[grind =] theorem isSemiRegular_iff :
    IsSemiRegular R ↔ IsVonNeumannRegular (R ⧸ jacobson R) ∧
      ∀ e : R ⧸ jacobson R, IsIdempotentElem e →
        ∃ f : R, IsIdempotentElem f ∧ Ideal.Quotient.mk (jacobson R) f = e :=
  ⟨fun h ↦ ⟨h.isVonNeumannRegular_quotient, h.exists_isIdempotentElem_eq⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩
end Defs

/-! ### 2. Strongly Regular Rings: Forsythe–McCoy and Arens–Kaplansky Theory -/

section StronglyRegular

variable {R : Type*} [Ring R]

private lemma eq_pow_succ_mul_pow_of_eq_sq_mul {a x : R} (hax : a = a ^ 2 * x) :
    ∀ k : ℕ, a = a ^ (k + 1) * x ^ k
  | 0 => by simp
  | k + 1 => by
    calc
      a = (a ^ k * a) * x ^ k := by rw [← pow_succ, ← eq_pow_succ_mul_pow_of_eq_sq_mul hax k]
      _ = (a ^ k * a * a) * (x * x ^ k) := by nth_rw 2 [hax]; rw [sq]; simp only [mul_assoc]
      _ = a ^ (k + 2) * x ^ (k + 1) := by rw [← pow_succ, ← pow_succ, ← pow_succ']

private lemma eq_pow_mul_pow_succ_of_eq_mul_sq {a x : R} (hax : a = x * a ^ 2) :
    ∀ k : ℕ, a = x ^ k * a ^ (k + 1)
  | 0 => by simp
  | k + 1 => by
    calc
      a = x ^ k * (a * a ^ k) := by rw [← pow_succ', ← eq_pow_mul_pow_succ_of_eq_mul_sq hax k]
      _ = (x ^ k * x) * (a * (a * a ^ k)) := by nth_rw 1 [hax]; rw [sq]; simp only [mul_assoc]
      _ = x ^ (k + 1) * a ^ (k + 2) := by rw [← pow_succ, ← pow_succ', ← pow_succ']

/-- Every strongly regular ring is reduced (`IsReduced R`). -/
scoped instance (priority := 100) IsStronglyRegular.toIsReduced [IsStronglyRegular R] :
    IsReduced R where
  eq_zero a := by
    rintro ⟨n, han⟩
    cases n with
    | zero =>
      rw [pow_zero] at han
      rw [← mul_one a, han, mul_zero]
    | succ k =>
      obtain ⟨x, hx⟩ := IsStronglyRegular.exists_sq_mul a
      rw [eq_pow_succ_mul_pow_of_eq_sq_mul hx k, han, zero_mul]

/-- **Forsythe–McCoy theorem**: every strongly regular ring is von Neumann regular. -/
instance (priority := 100) IsStronglyRegular.toIsVonNeumannRegular [IsStronglyRegular R] :
    IsVonNeumannRegular R where
  exists_mul_self a := by
    obtain ⟨x, hx⟩ := IsStronglyRegular.exists_sq_mul a
    have hright : a * (1 - a * x) = 0 := by
      rw [mul_sub, mul_one, ← mul_assoc, ← sq, ← hx, sub_self]
    have hleft : (1 - a * x) * a = 0 := IsReversible.mul_zero_comm hright
    rw [sub_mul, one_mul, sub_eq_zero] at hleft
    exact ⟨x, hleft.symm⟩

private lemma exists_commute_of_vnr_of_idempotentCentral [IsVonNeumannRegular R]
    [IsIdempotentCentral R] (a : R) :
    ∃ y : R, Commute a y ∧ a * y * a = a ∧ a = a ^ 2 * y ∧ a = y * a ^ 2 := by
  obtain ⟨x, hx⟩ := IsVonNeumannRegular.exists_mul_self a
  have he : IsIdempotentElem (a * x) := by
    rw [IsIdempotentElem, ← mul_assoc, hx]
  have hf : IsIdempotentElem (x * a) := by
    rw [IsIdempotentElem, mul_assoc x a (x * a), ← mul_assoc a x a, hx]
  have hea : (a * x) * a = a := hx
  have hae : a * (a * x) = a :=
    (IsIdempotentCentral.commute_of_isIdempotentElem he a).symm.eq.trans hea
  have haf : a * (x * a) = a := (mul_assoc a x a).symm.trans hx
  have hfa : (x * a) * a = a :=
    (IsIdempotentCentral.commute_of_isIdempotentElem hf a).eq.trans haf
  have hfe_e : (x * a) * (a * x) = a * x := by rw [← mul_assoc, hfa]
  have hfe_f : (x * a) * (a * x) = x * a := by rw [mul_assoc x a (a * x), hae]
  have hef_eq : a * x = x * a := hfe_e.symm.trans hfe_f
  let y : R := x * a * x
  have hay_eq : a * y = a * x := by dsimp [y]; rw [← mul_assoc, ← mul_assoc, hx]
  have hya_eq : y * a = x * a := by dsimp [y]; rw [mul_assoc x a x, mul_assoc x, hx]
  have hcomm : Commute a y := hay_eq.trans (hef_eq.trans hya_eq.symm)
  refine ⟨y, hcomm, ?_, ?_, ?_⟩
  · rw [hay_eq, hea]
  · rw [sq, mul_assoc, hay_eq, hae]
  · rw [sq, ← mul_assoc, hya_eq, hfa]

private lemma isReduced_of_forall_exists_mul_sq (h : ∀ a : R, ∃ x : R, a = x * a ^ 2) :
    IsReduced R where
  eq_zero a := by
    rintro ⟨n, han⟩
    cases n with
    | zero =>
      rw [pow_zero] at han
      rw [← mul_one a, han, mul_zero]
    | succ k =>
      obtain ⟨x, hx⟩ := h a
      rw [eq_pow_mul_pow_succ_of_eq_mul_sq hx k, han, mul_zero]

variable (R) in
/-- **Arens–Kaplansky four-way characterization of strongly regular rings**:
(1) `R` is strongly regular (`∀ a, ∃ x, a = a ^ 2 * x`);
(2) `R` is von Neumann regular and reduced;
(3) `R` is von Neumann regular and abelian (`Ring.IsIdempotentCentral R`);
(4) `∀ a : R, ∃ x : R, a = x * a ^ 2`. -/
theorem isStronglyRegular_tfae :
    List.TFAE
      [IsStronglyRegular R, IsVonNeumannRegular R ∧ IsReduced R,
        IsVonNeumannRegular R ∧ IsIdempotentCentral R, ∀ a : R, ∃ x : R, a = x * a ^ 2] := by
  tfae_have 1 → 2 := fun _ ↦ ⟨inferInstance, IsStronglyRegular.toIsReduced⟩
  tfae_have 2 → 3 := fun ⟨hvnr, hred⟩ ↦ let _ := hred; ⟨hvnr, inferInstance⟩
  tfae_have 3 → 4 := fun ⟨hvnr, hab⟩ a ↦ by
    let _ := hvnr; let _ := hab
    obtain ⟨y, _, _, _, hy⟩ := exists_commute_of_vnr_of_idempotentCentral a
    exact ⟨y, hy⟩
  tfae_have 4 → 1 := fun h ↦ by
    have _ : IsReduced R := isReduced_of_forall_exists_mul_sq h
    have _ : IsVonNeumannRegular R := ⟨fun a ↦ by
      obtain ⟨x, hx⟩ := h a
      have hleft : (1 - x * a) * a = 0 := by rw [sub_mul, one_mul, mul_assoc, ← sq, ← hx, sub_self]
      have hright : a * (1 - x * a) = 0 := IsReversible.mul_zero_comm hleft
      rw [mul_sub, mul_one, ← mul_assoc, sub_eq_zero] at hright
      exact ⟨x, hright.symm⟩⟩
    refine ⟨fun a ↦ ?_⟩
    obtain ⟨y, _, _, ha, _⟩ := exists_commute_of_vnr_of_idempotentCentral a
    exact ⟨y, ha⟩
  tfae_finish

/-- A ring `R` is strongly regular if and only if `R` is von Neumann regular and reduced. -/
theorem isStronglyRegular_iff_isVonNeumannRegular_and_isReduced :
    IsStronglyRegular R ↔ IsVonNeumannRegular R ∧ IsReduced R :=
  (isStronglyRegular_tfae R).out 1 2

/-- A ring `R` is strongly regular if and only if `R` is von Neumann regular and abelian. -/
theorem isStronglyRegular_iff_isVonNeumannRegular_and_isIdempotentCentral :
    IsStronglyRegular R ↔ IsVonNeumannRegular R ∧ IsIdempotentCentral R :=
  (isStronglyRegular_tfae R).out 1 3

/-- In any strongly regular ring `R`, every element `a : R` admits a generalized inverse `y : R`
commuting with `a` such that `a * y * a = a` and `a = a ^ 2 * y`. -/
theorem IsStronglyRegular.exists_commute_mul_self [IsStronglyRegular R] (a : R) :
    ∃ y : R, Commute a y ∧ a * y * a = a ∧ a = a ^ 2 * y := by
  obtain ⟨y, hcomm, haya, ha2y, _⟩ := exists_commute_of_vnr_of_idempotentCentral a
  exact ⟨y, hcomm, haya, ha2y⟩

end StronglyRegular

end Ring

namespace DivisionRing

/-- Every division ring is strongly regular (`a = a ^ 2 * a⁻¹`). -/
instance (priority := 100) instIsStronglyRegular {D : Type*} [DivisionRing D] :
    Ring.IsStronglyRegular D :=
  Ring.isStronglyRegular_iff_isVonNeumannRegular_and_isReduced.mpr ⟨inferInstance, inferInstance⟩

end DivisionRing

namespace BooleanRing

/-- Every Boolean ring is strongly regular (`a = a ^ 2 * 1`). -/
instance (priority := 100) instIsStronglyRegular {B : Type*} [BooleanRing B] :
    Ring.IsStronglyRegular B where
  exists_sq_mul a := ⟨1, by rw [mul_one, sq, BooleanRing.mul_self]⟩

end BooleanRing

namespace Ring

/-! ### 3. Unit-Regular Rings, Ehrlich Factorization, and Matrix / Semisimple Instances -/

section UnitRegular

variable {R : Type*} [Ring R]

/-- Every unit-regular ring is von Neumann regular. -/
instance (priority := 100) IsUnitRegular.toIsVonNeumannRegular [IsUnitRegular R] :
    IsVonNeumannRegular R where
  exists_mul_self a := by
    obtain ⟨u, hu⟩ := IsUnitRegular.exists_unit_mul_self a
    exact ⟨(u : R), hu⟩

variable (R) in
/-- Every unit-regular ring is Dedekind-finite (`x * y = 1 → y * x = 1`). -/
theorem IsUnitRegular.isDedekindFiniteMonoid [IsUnitRegular R] :
    IsDedekindFiniteMonoid R where
  mul_eq_one_symm {x y} hxy := by
    obtain ⟨u, hu⟩ := IsUnitRegular.exists_unit_mul_self y
    have huy : (u : R) * y = 1 := by
      calc
        (u : R) * y = (x * y) * (u : R) * y := by rw [hxy, one_mul]
        _ = x * (y * (u : R) * y) := by simp only [mul_assoc]
        _ = 1 := by rw [hu, hxy]
    have hy_eq : y = ↑u⁻¹ := by
      calc
        y = ↑u⁻¹ * ((u : R) * y) := by rw [← mul_assoc, u.inv_mul, one_mul]
        _ = ↑u⁻¹ := by rw [huy, mul_one]
    have hx_eq : x = (u : R) := by
      calc
        x = x * (y * (u : R)) := by rw [hy_eq, u.inv_mul, mul_one]
        _ = (u : R) := by rw [← mul_assoc, hxy, one_mul]
    rw [hy_eq, hx_eq, u.inv_mul]

/-- **Ehrlich's left unit-idempotent factorization**: a ring `R` is unit-regular if and only if
every `a : R` factors as `a = u * e` for a unit `u : R` (`IsUnit u`) and an idempotent `e : R`. -/
theorem isUnitRegular_iff_exists_isUnit_mul_isIdempotentElem :
    IsUnitRegular R ↔ ∀ a : R, ∃ u e : R, IsUnit u ∧ IsIdempotentElem e ∧ a = u * e := by
  rw [isUnitRegular_iff]
  refine ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨v, hv⟩ := h a
    refine ⟨↑v⁻¹, (v : R) * a, v⁻¹.isUnit, ?_, ?_⟩
    · rw [IsIdempotentElem, mul_assoc (v : R) a ((v : R) * a), ← mul_assoc a (v : R) a, hv]
    · rw [← mul_assoc, v.inv_mul, one_mul]
  · obtain ⟨u₀, e, hu₀, he, rfl⟩ := h a
    obtain ⟨u, rfl⟩ := hu₀
    refine ⟨u⁻¹, ?_⟩
    calc
      (u : R) * e * ↑u⁻¹ * ((u : R) * e)
          = (u : R) * (e * (↑u⁻¹ * (u : R)) * e) := by simp only [mul_assoc]
      _ = (u : R) * e := by rw [u.inv_mul, mul_one, he.eq]

/-- Right idempotent-unit factorization of `PaperLib.Ring.IsUnitRegular`: `R` is unit-regular if
and only if every `a : R` factors as `a = e * u` for an idempotent `e : R` and a unit `u : R`. -/
theorem isUnitRegular_iff_exists_isIdempotentElem_mul_isUnit :
    IsUnitRegular R ↔ ∀ a : R, ∃ e u : R, IsIdempotentElem e ∧ IsUnit u ∧ a = e * u := by
  rw [isUnitRegular_iff]
  refine ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨v, hv⟩ := h a
    refine ⟨a * (v : R), ↑v⁻¹, ?_, v⁻¹.isUnit, ?_⟩
    · rw [IsIdempotentElem, ← mul_assoc, hv]
    · rw [mul_assoc, v.mul_inv, mul_one]
  · obtain ⟨e, u₀, he, hu₀, rfl⟩ := h a
    obtain ⟨u, rfl⟩ := hu₀
    refine ⟨u⁻¹, ?_⟩
    calc
      e * (u : R) * ↑u⁻¹ * (e * (u : R))
          = e * ((u : R) * ↑u⁻¹) * e * (u : R) := by simp only [mul_assoc]
      _ = e * (u : R) := by rw [u.mul_inv, mul_one, he.eq]

/-- Every strongly regular ring is unit-regular. -/
instance (priority := 100) IsStronglyRegular.toIsUnitRegular [IsStronglyRegular R] :
    IsUnitRegular R where
  exists_unit_mul_self a := by
    obtain ⟨y, hcomm, haya, ha2y⟩ := IsStronglyRegular.exists_commute_mul_self a
    let e : R := a * y
    have he : IsIdempotentElem e := by
      dsimp [e]; rw [IsIdempotentElem, ← mul_assoc, haya]
    have hae : a * e = a := by dsimp [e]; rw [← mul_assoc, ← sq, ← ha2y]
    have hea : e * a = a := haya
    let z : R := y * e
    have hze : z * e = z := by dsimp [z]; rw [mul_assoc, he.eq]
    have hez : e * z = z := by
      have hey : e * y = y * e := (hcomm.mul_left (Commute.refl y)).eq
      dsimp [z]; rw [← mul_assoc e y e, hey, mul_assoc, he.eq]
    have haz : a * z = e := by dsimp [z]; rw [← mul_assoc a y e]; exact he.eq
    have hza : z * a = e := by dsimp [z, e]; rw [mul_assoc, haya, hcomm.symm.eq]
    have ha1e : a * (1 - e) = 0 := by rw [mul_sub, mul_one, hae, sub_self]
    have h1ea : (1 - e) * a = 0 := by rw [sub_mul, one_mul, hea, sub_self]
    have hz1e : z * (1 - e) = 0 := by rw [mul_sub, mul_one, hze, sub_self]
    have h1ez : (1 - e) * z = 0 := by rw [sub_mul, one_mul, hez, sub_self]
    have h1 : (z + (1 - e)) * (a + (1 - e)) = 1 := by
      rw [add_mul, mul_add, mul_add, hza, hz1e, h1ea, he.one_sub.eq, add_zero, zero_add,
        add_sub_cancel]
    have h2 : (a + (1 - e)) * (z + (1 - e)) = 1 := by
      rw [add_mul, mul_add, mul_add, haz, ha1e, h1ez, he.one_sub.eq, add_zero, zero_add,
        add_sub_cancel]
    let u : Rˣ := ⟨z + (1 - e), a + (1 - e), h1, h2⟩
    refine ⟨u, ?_⟩
    change a * (z + (1 - e)) * a = a
    rw [mul_add, haz, ha1e, add_zero, hea]

/-- For any division ring `K` and finite-dimensional left `K`-vector space `V`, the endomorphism
ring `Module.End K V` is unit-regular. -/
instance instIsUnitRegularModuleEnd {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] : IsUnitRegular (Module.End K V) where
  exists_unit_mul_self f := by
    obtain ⟨C₁, hC₁⟩ := Submodule.exists_isCompl (LinearMap.ker f)
    obtain ⟨C₂, hC₂⟩ := Submodule.exists_isCompl (LinearMap.range f)
    have hinj : Function.Injective (f.domRestrict C₁) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro c hc
      have hmem : (c : V) ∈ LinearMap.ker f ⊓ C₁ := ⟨hc, c.property⟩
      rw [hC₁.disjoint.eq_bot, Submodule.mem_bot] at hmem
      exact Subtype.ext hmem
    have hsurj : Function.Surjective (LinearMap.codRestrict (LinearMap.range f) (f.domRestrict C₁)
        fun c ↦ ⟨c.val, rfl⟩) := by
      rintro ⟨_, v, rfl⟩
      let p := (Submodule.prodEquivOfIsCompl C₁ (LinearMap.ker f) hC₁.symm).symm v
      have hp : (p.1 : V) + (p.2 : V) = v :=
        (Submodule.prodEquivOfIsCompl C₁ (LinearMap.ker f) hC₁.symm).apply_symm_apply v
      refine ⟨p.1, Subtype.ext ?_⟩
      change f p.1 = f v
      rw [← hp, map_add, p.2.property, add_zero]
    let φ₁ : C₁ ≃ₗ[K] LinearMap.range f :=
      LinearEquiv.ofBijective
        (LinearMap.codRestrict (LinearMap.range f) (f.domRestrict C₁) fun c ↦ ⟨c.val, rfl⟩)
        ⟨fun a b hab ↦ hinj (congrArg Subtype.val hab), hsurj⟩
    have hfin : Module.finrank K C₂ = Module.finrank K (LinearMap.ker f) :=
      Nat.add_left_cancel
        ((Submodule.finrank_add_eq_of_isCompl hC₂).trans f.finrank_range_add_finrank_ker.symm)
    let φ₂ : C₂ ≃ₗ[K] LinearMap.ker f := LinearEquiv.ofFinrankEq C₂ (LinearMap.ker f) hfin
    let g : V ≃ₗ[K] V :=
      (Submodule.prodEquivOfIsCompl (LinearMap.range f) C₂ hC₂).symm.trans
        ((φ₁.symm.prodCongr φ₂).trans
          (Submodule.prodEquivOfIsCompl C₁ (LinearMap.ker f) hC₁.symm))
    let u : (Module.End K V)ˣ :=
      ⟨g.toLinearMap, g.symm.toLinearMap, LinearMap.ext g.right_inv, LinearMap.ext g.left_inv⟩
    refine ⟨u, LinearMap.ext fun v ↦ ?_⟩
    let p := (Submodule.prodEquivOfIsCompl C₁ (LinearMap.ker f) hC₁.symm).symm v
    have hp : (p.1 : V) + (p.2 : V) = v :=
      (Submodule.prodEquivOfIsCompl C₁ (LinearMap.ker f) hC₁.symm).apply_symm_apply v
    have hfv : f v = f p.1 := by rw [← hp, map_add, p.2.property, add_zero]
    have hg_c : g (f p.1) = (p.1 : V) := by
      have h_im : (f p.1 : V) = (φ₁ p.1 : V) := rfl
      rw [h_im]; simp [g]
    change f (g (f v)) = f v
    rw [hfv, hg_c]

end UnitRegular

/-! ### 4. $\pi$-Regular Rings, Strongly $\pi$-Regular Subsumption, and Reduced Collapse -/

section PiRegular

variable {R : Type*} [Ring R]

/-- Every von Neumann regular ring is $\pi$-regular (at exponent `n = 1`). -/
instance (priority := 100) IsVonNeumannRegular.toIsPiRegular [IsVonNeumannRegular R] :
    IsPiRegular R where
  exists_pow_mul_self a := by
    obtain ⟨x, hx⟩ := IsVonNeumannRegular.exists_mul_self a
    exact ⟨1, le_rfl, x, by simpa only [pow_one] using hx⟩

end PiRegular

end Ring

namespace IsStronglyPiRegular

/-- Every strongly $\pi$-regular ring is $\pi$-regular. -/
instance (priority := 100) toIsPiRegular {R : Type*} [Ring R] [IsStronglyPiRegular R] :
    Ring.IsPiRegular R where
  exists_pow_mul_self a := by
    obtain ⟨n, hn, c, hac, ha⟩ := IsStronglyPiRegular.exists_commute_pow_eq_pow_succ_mul a
    refine ⟨n, hn, c ^ n, ?_⟩
    have h2n : a ^ n = a ^ (n + n) * c ^ n := pow_eq_pow_add_mul_pow ha n
    rw [pow_add, mul_assoc, ((hac.pow_left n).pow_right n).eq, ← mul_assoc] at h2n
    exact h2n.symm

end IsStronglyPiRegular

namespace Ring

section PiRegular

variable {R : Type*} [Ring R]

/-- Every strongly regular ring is strongly $\pi$-regular (at exponent `n = 1`). -/
instance (priority := 100) IsStronglyRegular.toIsStronglyPiRegular [IsStronglyRegular R] :
    IsStronglyPiRegular R where
  exists_commute_pow_eq_mul_pow_succ a := by
    obtain ⟨y, hay, _, ha⟩ := IsStronglyRegular.exists_commute_mul_self a
    exact ⟨1, le_rfl, y, hay, by rw [pow_one, ← (hay.pow_left 2).eq, ← ha]⟩

private lemma isIdempotentElem_pow_of_pos {e : R} (he : IsIdempotentElem e) :
    ∀ {n : ℕ}, 1 ≤ n → e ^ n = e
  | 0, hn => absurd hn (by decide)
  | 1, _ => pow_one e
  | k + 2, _ => by rw [pow_succ, isIdempotentElem_pow_of_pos he (Nat.le_add_left 1 k), he.eq]

/-- Every reduced $\pi$-regular ring is strongly regular. -/
theorem IsPiRegular.toIsStronglyRegular_of_isReduced [IsPiRegular R] [IsReduced R] :
    IsStronglyRegular R where
  exists_sq_mul a := by
    obtain ⟨n, hn, x, hx⟩ := IsPiRegular.exists_pow_mul_self a
    let e : R := a ^ n * x
    have he : IsIdempotentElem e := by
      dsimp [e]; rw [IsIdempotentElem, ← mul_assoc, hx]
    have hcomm_e : Commute e (a ^ n) :=
      IsIdempotentCentral.commute_of_isIdempotentElem he (a ^ n)
    have hcomm_1e : Commute a (1 - e) :=
      (IsIdempotentCentral.commute_of_isIdempotentElem he.one_sub a).symm
    have han_e : a ^ n * e = a ^ n := hcomm_e.symm.eq.trans hx
    have han_1e : a ^ n * (1 - e) = 0 := by rw [mul_sub, mul_one, han_e, sub_self]
    have hpow_nil : (a * (1 - e)) ^ n = 0 := by
      rw [hcomm_1e.mul_pow, isIdempotentElem_pow_of_pos he.one_sub hn, han_1e]
    have ha1e : a * (1 - e) = 0 := IsReduced.eq_zero _ ⟨n, hpow_nil⟩
    have hae : a = a * e := sub_eq_zero.mp (by simpa only [mul_sub, mul_one] using ha1e)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    refine ⟨a ^ k * x, ?_⟩
    calc
      a = a * (a ^ (k + 1) * x) := hae
      _ = a * ((a * a ^ k) * x) := by rw [pow_succ']
      _ = a ^ 2 * (a ^ k * x) := by rw [sq]; simp only [mul_assoc]

variable (R) in
/-- Over a reduced ring `R`, strong regularity, unit-regularity, von Neumann regularity, strong
$\pi$-regularity, and $\pi$-regularity all coincide. -/
theorem isStronglyRegular_tfae_of_isReduced [IsReduced R] :
    List.TFAE
      [IsStronglyRegular R, IsUnitRegular R, IsVonNeumannRegular R,
        IsStronglyPiRegular R, IsPiRegular R] := by
  tfae_have 1 → 2 := fun _ ↦ inferInstance
  tfae_have 2 → 3 := fun _ ↦ inferInstance
  tfae_have 3 → 5 := fun _ ↦ inferInstance
  tfae_have 1 → 4 := fun _ ↦ inferInstance
  tfae_have 4 → 5 := fun _ ↦ inferInstance
  tfae_have 5 → 1 := fun h ↦ @IsPiRegular.toIsStronglyRegular_of_isReduced R _ h _
  tfae_finish
end PiRegular

/-! ### 5. Peirce-Shear Exchange Theorem and Nicholson's Semiregular Rings -/

section ExchangeAndSemiRegular

variable {R : Type*} [Ring R]

/-- **Von Neumann regular exchange theorem**: every von Neumann regular ring `R` is an exchange
ring, witnessed for `a * x * a = a` by `f = x * a` and the right Peirce shear
`e = IsIdempotentElem.rightShear f a`. -/
instance (priority := 100) IsVonNeumannRegular.toIsExchangeRing [IsVonNeumannRegular R] :
    IsExchangeRing R where
  isExchangeElem a := by
    obtain ⟨x, hx⟩ := IsVonNeumannRegular.exists_mul_self a
    let f : R := x * a
    have hf : IsIdempotentElem f := by
      dsimp [f]; rw [IsIdempotentElem, mul_assoc x a (x * a), ← mul_assoc a x a, hx]
    let e : R := IsIdempotentElem.rightShear f a
    have he : IsIdempotentElem e := hf.isIdempotentElem_rightShear a
    have haf : a * f = a := (mul_assoc a x a).symm.trans hx
    have he_mem : e ∈ (Ideal.span {a} : Ideal R) :=
      Ideal.mem_span_singleton'.mpr ⟨e * x, by
        rw [mul_assoc]; exact hf.rightShear_mul a⟩
    have h1e_eq : (1 - f) * (1 - a) = 1 - e := by
      dsimp [e]
      rw [IsIdempotentElem.rightShear_def, mul_assoc (1 - f) a f, haf]
      noncomm_ring
    exact ⟨e, he, he_mem, Ideal.mem_span_singleton'.mpr ⟨1 - f, h1e_eq⟩⟩

/-- Every quotient of a von Neumann regular ring along a surjective ring homomorphism is von
Neumann regular. -/
theorem IsVonNeumannRegular.of_surjective {S : Type*} [Ring S] [IsVonNeumannRegular R]
    (φ : R →+* S) (hφ : Function.Surjective φ) : IsVonNeumannRegular S where
  exists_mul_self b := by
    obtain ⟨a, rfl⟩ := hφ b
    obtain ⟨x, hx⟩ := IsVonNeumannRegular.exists_mul_self a
    exact ⟨φ x, by rw [← map_mul, ← map_mul, hx]⟩

/-- Every von Neumann regular ring is semiregular. -/
instance (priority := 100) IsVonNeumannRegular.toIsSemiRegular [IsVonNeumannRegular R] :
    IsSemiRegular R where
  isVonNeumannRegular_quotient :=
    IsVonNeumannRegular.of_surjective (Ideal.Quotient.mk (jacobson R)) Ideal.Quotient.mk_surjective
  exists_isIdempotentElem_eq _ he :=
    IsExchangeRing.exists_isIdempotentElem_mk_eq (jacobson R) he

end ExchangeAndSemiRegular

end Ring

namespace IsSemiperfectRing

/-- Every semiperfect ring (`TauCeti.IsSemiperfectRing R`) is semiregular. -/
instance (priority := 100) toIsSemiRegular {R : Type*} [Ring R] [TauCeti.IsSemiperfectRing R] :
    Ring.IsSemiRegular R where
  isVonNeumannRegular_quotient := inferInstance
  exists_isIdempotentElem_eq := TauCeti.IsSemiperfectRing.exists_isIdempotentElem_eq

end IsSemiperfectRing

namespace Ring

section ExchangeAndSemiRegular

variable {R : Type*} [Ring R]

/-- **Nicholson's semiregular exchange theorem**: every semiregular ring is an exchange ring. -/
instance (priority := 100) IsSemiRegular.toIsExchangeRing [IsSemiRegular R] : IsExchangeRing R :=
  (isExchangeRing_iff_quotient_of_le_jacobson (jacobson R) le_rfl).mpr
    ⟨inferInstance, IsSemiRegular.exists_isIdempotentElem_eq⟩

end ExchangeAndSemiRegular

/-! ### 6. Isomorphism, Opposite, Product, Quotient, Corner, and Matrix Permanence -/

private lemma map_mem_jacobson_ringEquiv {A B : Type*} [Ring A] [Ring B] (e : A ≃+* B) {a : A}
    (ha : a ∈ jacobson A) : e a ∈ jacobson B := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left] at ha ⊢
  intro y
  have hu := (ha (e.symm y)).map e
  rwa [map_add, map_one, map_mul, e.apply_symm_apply] at hu

/-- Surjective ring homomorphisms preserve `PaperLib.Ring.IsStronglyRegular`. -/
theorem IsStronglyRegular.of_surjective {R S : Type*} [Ring R] [Ring S] [IsStronglyRegular R]
    (φ : R →+* S) (hφ : Function.Surjective φ) : IsStronglyRegular S where
  exists_sq_mul b := by
    obtain ⟨a, rfl⟩ := hφ b
    obtain ⟨x, hx⟩ := IsStronglyRegular.exists_sq_mul a
    exact ⟨φ x, by rw [← map_pow, ← map_mul, ← hx]⟩

/-- Surjective ring homomorphisms preserve `PaperLib.Ring.IsPiRegular`. -/
theorem IsPiRegular.of_surjective {R S : Type*} [Ring R] [Ring S] [IsPiRegular R]
    (φ : R →+* S) (hφ : Function.Surjective φ) : IsPiRegular S where
  exists_pow_mul_self b := by
    obtain ⟨a, rfl⟩ := hφ b
    obtain ⟨n, hn, x, hx⟩ := IsPiRegular.exists_pow_mul_self a
    exact ⟨n, hn, φ x, by rw [← map_pow, ← map_mul, ← map_mul, hx]⟩

private lemma isSemiRegular_of_ringEquiv {A B : Type*} [Ring A] [Ring B] (σ : A ≃+* B)
    (hA : IsSemiRegular A) : IsSemiRegular B := by
  let _ := hA
  have hker : RingHom.ker ((Ideal.Quotient.mk (jacobson B)).comp σ.toRingHom) = jacobson A := by
    ext a
    simp only [RingHom.mem_ker, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨fun h ↦ by simpa only [σ.symm_apply_apply] using map_mem_jacobson_ringEquiv σ.symm h,
      map_mem_jacobson_ringEquiv σ⟩
  have hsurj : Function.Surjective ((Ideal.Quotient.mk (jacobson B)).comp σ.toRingHom) :=
    Ideal.Quotient.mk_surjective.comp σ.surjective
  let qEquiv : A ⧸ jacobson A ≃+* B ⧸ jacobson B :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  refine ⟨qEquiv.isVonNeumannRegular_iff.mp inferInstance, fun ebar hebar ↦ ?_⟩
  obtain ⟨fA, hfA, hmkA⟩ :=
    IsSemiRegular.exists_isIdempotentElem_eq (qEquiv.symm ebar) (hebar.map qEquiv.symm)
  refine ⟨σ fA, hfA.map σ, ?_⟩
  have hq : qEquiv (Ideal.Quotient.mk (jacobson A) fA) = Ideal.Quotient.mk (jacobson B) (σ fA) :=
    rfl
  rw [← hq, hmkA, qEquiv.apply_symm_apply]

section MulOppAndProdAndPiInstances

variable {R S : Type*} [Ring R] [Ring S]

/-- Opposite rings of von Neumann regular rings are von Neumann regular. -/
instance instIsVonNeumannRegularMulOpposite [IsVonNeumannRegular R] :
    IsVonNeumannRegular Rᵐᵒᵖ where
  exists_mul_self a := by
    obtain ⟨x, hx⟩ := IsVonNeumannRegular.exists_mul_self a.unop
    exact ⟨MulOpposite.op x, MulOpposite.unop_injective (by simpa [mul_assoc] using hx)⟩

/-- Opposite rings of strongly regular rings are strongly regular. -/
instance instIsStronglyRegularMulOpposite [IsStronglyRegular R] : IsStronglyRegular Rᵐᵒᵖ where
  exists_sq_mul a := by
    obtain ⟨y, hcomm, -, hsq⟩ := IsStronglyRegular.exists_commute_mul_self a.unop
    refine ⟨MulOpposite.op y, MulOpposite.unop_injective ?_⟩
    simpa [sq, mul_assoc, ← hcomm.eq] using hsq

/-- Opposite rings of unit-regular rings are unit-regular. -/
instance instIsUnitRegularMulOpposite [IsUnitRegular R] : IsUnitRegular Rᵐᵒᵖ where
  exists_unit_mul_self a := by
    obtain ⟨u, hu⟩ := IsUnitRegular.exists_unit_mul_self a.unop
    let uOp : (Rᵐᵒᵖ)ˣ :=
      ⟨MulOpposite.op (u : R), MulOpposite.op ↑u⁻¹,
        MulOpposite.unop_injective u.inv_mul, MulOpposite.unop_injective u.mul_inv⟩
    exact ⟨uOp, MulOpposite.unop_injective (by simpa [uOp, mul_assoc] using hu)⟩

/-- Opposite rings of $\pi$-regular rings are $\pi$-regular. -/
instance instIsPiRegularMulOpposite [IsPiRegular R] : IsPiRegular Rᵐᵒᵖ where
  exists_pow_mul_self a := by
    obtain ⟨n, hn, x, hx⟩ := IsPiRegular.exists_pow_mul_self a.unop
    refine ⟨n, hn, MulOpposite.op x, MulOpposite.unop_injective ?_⟩
    simpa [MulOpposite.unop_pow, mul_assoc] using hx

/-- Binary products of von Neumann regular rings are von Neumann regular. -/
instance instIsVonNeumannRegularProd [IsVonNeumannRegular R] [IsVonNeumannRegular S] :
    IsVonNeumannRegular (R × S) where
  exists_mul_self p := by
    obtain ⟨x, hx⟩ := IsVonNeumannRegular.exists_mul_self p.1
    obtain ⟨y, hy⟩ := IsVonNeumannRegular.exists_mul_self p.2
    exact ⟨(x, y), Prod.ext hx hy⟩

/-- Binary products of strongly regular rings are strongly regular. -/
instance instIsStronglyRegularProd [IsStronglyRegular R] [IsStronglyRegular S] :
    IsStronglyRegular (R × S) where
  exists_sq_mul p := by
    obtain ⟨x, hx⟩ := IsStronglyRegular.exists_sq_mul p.1
    obtain ⟨y, hy⟩ := IsStronglyRegular.exists_sq_mul p.2
    exact ⟨(x, y), Prod.ext hx hy⟩

/-- Arbitrary direct products of strongly regular rings are strongly regular. -/
instance instIsStronglyRegularPi {ι : Type*} {A : ι → Type*} [∀ i, Ring (A i)]
    [∀ i, IsStronglyRegular (A i)] : IsStronglyRegular (∀ i, A i) where
  exists_sq_mul f := by
    choose x hx using fun i ↦ IsStronglyRegular.exists_sq_mul (f i)
    exact ⟨x, funext hx⟩

/-- Binary products of unit-regular rings are unit-regular. -/
instance instIsUnitRegularProd [IsUnitRegular R] [IsUnitRegular S] : IsUnitRegular (R × S) where
  exists_unit_mul_self p := by
    obtain ⟨u₁, hu₁⟩ := IsUnitRegular.exists_unit_mul_self p.1
    obtain ⟨u₂, hu₂⟩ := IsUnitRegular.exists_unit_mul_self p.2
    exact ⟨MulEquiv.prodUnits.symm (u₁, u₂), Prod.ext hu₁ hu₂⟩

/-- Arbitrary direct products of unit-regular rings are unit-regular. -/
instance instIsUnitRegularPi {ι : Type*} {A : ι → Type*} [∀ i, Ring (A i)]
    [∀ i, IsUnitRegular (A i)] : IsUnitRegular (∀ i, A i) where
  exists_unit_mul_self f := by
    choose u hu using fun i ↦ IsUnitRegular.exists_unit_mul_self (f i)
    let uPi : (∀ i, A i)ˣ :=
      ⟨fun i ↦ (u i : A i), fun i ↦ ↑(u i)⁻¹,
        funext fun i ↦ (u i).mul_inv, funext fun i ↦ (u i).inv_mul⟩
    exact ⟨uPi, funext hu⟩

end MulOppAndProdAndPiInstances

private lemma corner_val_pow_of_pos {R : Type*} [Ring R] {e : R} (he : IsIdempotentElem e)
    (c : he.Corner) : ∀ {n : ℕ}, 1 ≤ n → (c ^ n).val = c.val ^ n
  | 0, hn => absurd hn (by decide)
  | 1, _ => by rw [pow_one, pow_one]
  | k + 2, _ => by
    have hk := corner_val_pow_of_pos he c (Nat.le_add_left 1 k)
    calc
      (c ^ (k + 2)).val = (c ^ (k + 1) * c).val := by rw [pow_succ]
      _ = (c ^ (k + 1)).val * c.val := rfl
      _ = c.val ^ (k + 2) := by rw [hk, ← pow_succ]

end Ring

namespace RingEquiv

variable {R S : Type*} [Ring R] [Ring S]

/-- Ring isomorphisms preserve and reflect `PaperLib.Ring.IsStronglyRegular`. -/
theorem isStronglyRegular_iff (e : R ≃+* S) :
    Ring.IsStronglyRegular R ↔ Ring.IsStronglyRegular S := by
  simp only [Ring.isStronglyRegular_iff]
  refine ⟨fun h b ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h (e.symm b)
    exact ⟨e x, by rw [← e.apply_symm_apply b, ← map_pow, ← map_mul, ← hx, e.apply_symm_apply]⟩
  · obtain ⟨y, hy⟩ := h (e a)
    exact ⟨e.symm y,
      by rw [← e.symm_apply_apply a, ← map_pow, ← map_mul, ← hy, e.symm_apply_apply]⟩

/-- Ring isomorphisms preserve and reflect `PaperLib.Ring.IsUnitRegular`. -/
theorem isUnitRegular_iff (e : R ≃+* S) :
    Ring.IsUnitRegular R ↔ Ring.IsUnitRegular S := by
  simp only [Ring.isUnitRegular_iff]
  refine ⟨fun h b ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨u, hu⟩ := h (e.symm b)
    refine ⟨Units.map e.toMonoidHom u, ?_⟩
    change b * e u * b = b
    rw [← e.apply_symm_apply b, ← map_mul, ← map_mul, hu, e.apply_symm_apply]
  · obtain ⟨v, hv⟩ := h (e a)
    refine ⟨Units.map e.symm.toMonoidHom v, ?_⟩
    change a * e.symm v * a = a
    rw [← e.symm_apply_apply a, ← map_mul, ← map_mul, hv, e.symm_apply_apply]

/-- Ring isomorphisms preserve and reflect `PaperLib.Ring.IsPiRegular`. -/
theorem isPiRegular_iff (e : R ≃+* S) :
    Ring.IsPiRegular R ↔ Ring.IsPiRegular S := by
  simp only [Ring.isPiRegular_iff]
  refine ⟨fun h b ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨n, hn, x, hx⟩ := h (e.symm b)
    refine ⟨n, hn, e x, ?_⟩
    rw [← e.apply_symm_apply b, ← map_pow, ← map_mul, ← map_mul, hx, map_pow, e.apply_symm_apply]
  · obtain ⟨n, hn, y, hy⟩ := h (e a)
    refine ⟨n, hn, e.symm y, ?_⟩
    rw [← e.symm_apply_apply a, ← map_pow, ← map_mul, ← map_mul, hy, map_pow, e.symm_apply_apply]

/-- Ring isomorphisms preserve and reflect `PaperLib.Ring.IsSemiRegular`. -/
theorem isSemiRegular_iff (e : R ≃+* S) :
    Ring.IsSemiRegular R ↔ Ring.IsSemiRegular S :=
  ⟨Ring.isSemiRegular_of_ringEquiv e, Ring.isSemiRegular_of_ringEquiv e.symm⟩

end RingEquiv

namespace MulOpposite

variable {R : Type*} [Ring R]

/-- `Rᵐᵒᵖ` is von Neumann regular if and only if `R` is von Neumann regular. -/
theorem isVonNeumannRegular_iff :
    Ring.IsVonNeumannRegular Rᵐᵒᵖ ↔ Ring.IsVonNeumannRegular R :=
  ⟨fun h ↦ ⟨fun a ↦ by
    obtain ⟨x, hx⟩ := h.exists_mul_self (MulOpposite.op a)
    exact ⟨x.unop, by simpa [mul_assoc] using congrArg MulOpposite.unop hx⟩⟩,
    fun _ ↦ inferInstance⟩

/-- `Rᵐᵒᵖ` is strongly regular if and only if `R` is strongly regular. -/
theorem isStronglyRegular_iff :
    Ring.IsStronglyRegular Rᵐᵒᵖ ↔ Ring.IsStronglyRegular R := by
  rw [Ring.isStronglyRegular_iff_isVonNeumannRegular_and_isIdempotentCentral,
    Ring.isStronglyRegular_iff_isVonNeumannRegular_and_isIdempotentCentral,
    isVonNeumannRegular_iff, MulOpposite.isIdempotentCentral_iff]

/-- `Rᵐᵒᵖ` is unit-regular if and only if `R` is unit-regular. -/
theorem isUnitRegular_iff :
    Ring.IsUnitRegular Rᵐᵒᵖ ↔ Ring.IsUnitRegular R :=
  ⟨fun h ↦ ⟨fun a ↦ by
    obtain ⟨u, hu⟩ := h.exists_unit_mul_self (MulOpposite.op a)
    let uUnop : Rˣ :=
      ⟨(u : Rᵐᵒᵖ).unop, (↑u⁻¹ : Rᵐᵒᵖ).unop,
        congrArg MulOpposite.unop u.inv_mul, congrArg MulOpposite.unop u.mul_inv⟩
    exact ⟨uUnop, by simpa [uUnop, mul_assoc] using congrArg MulOpposite.unop hu⟩⟩,
    fun _ ↦ inferInstance⟩

/-- `Rᵐᵒᵖ` is $\pi$-regular if and only if `R` is $\pi$-regular. -/
theorem isPiRegular_iff : Ring.IsPiRegular Rᵐᵒᵖ ↔ Ring.IsPiRegular R :=
  ⟨fun h ↦ ⟨fun a ↦ by
    obtain ⟨n, hn, x, hx⟩ := h.exists_pow_mul_self (MulOpposite.op a)
    exact ⟨n, hn, x.unop,
      by simpa [MulOpposite.unop_pow, mul_assoc] using congrArg MulOpposite.unop hx⟩⟩,
    fun _ ↦ inferInstance⟩

end MulOpposite

namespace Prod

variable {R S : Type*} [Ring R] [Ring S]

/-- `R × S` is von Neumann regular if and only if both `R` and `S` are von Neumann regular. -/
@[grind =]
theorem isVonNeumannRegular_iff :
    Ring.IsVonNeumannRegular (R × S) ↔ Ring.IsVonNeumannRegular R ∧ Ring.IsVonNeumannRegular S :=
  ⟨fun h ↦
    ⟨@Ring.IsVonNeumannRegular.of_surjective (R × S) _ R _ h (RingHom.fst R S)
        Prod.fst_surjective,
      @Ring.IsVonNeumannRegular.of_surjective (R × S) _ S _ h (RingHom.snd R S)
        Prod.snd_surjective⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

/-- `R × S` is strongly regular if and only if both `R` and `S` are strongly regular. -/
@[grind =]
theorem isStronglyRegular_iff :
    Ring.IsStronglyRegular (R × S) ↔ Ring.IsStronglyRegular R ∧ Ring.IsStronglyRegular S := by
  rw [Ring.isStronglyRegular_iff_isVonNeumannRegular_and_isIdempotentCentral,
    Ring.isStronglyRegular_iff_isVonNeumannRegular_and_isIdempotentCentral (R := R),
    Ring.isStronglyRegular_iff_isVonNeumannRegular_and_isIdempotentCentral (R := S),
    isVonNeumannRegular_iff, Prod.isIdempotentCentral_iff]
  tauto

/-- `R × S` is unit-regular if and only if both `R` and `S` are unit-regular. -/
@[grind =]
theorem isUnitRegular_iff :
    Ring.IsUnitRegular (R × S) ↔ Ring.IsUnitRegular R ∧ Ring.IsUnitRegular S := by
  refine ⟨fun h ↦ ⟨⟨fun a ↦ ?_⟩, ⟨fun b ↦ ?_⟩⟩, fun ⟨_, _⟩ ↦ inferInstance⟩
  · obtain ⟨u, hu⟩ := h.exists_unit_mul_self (a, 0)
    exact ⟨(MulEquiv.prodUnits u).1, congrArg Prod.fst hu⟩
  · obtain ⟨u, hu⟩ := h.exists_unit_mul_self (0, b)
    exact ⟨(MulEquiv.prodUnits u).2, congrArg Prod.snd hu⟩

end Prod

namespace Pi

/-- `∀ i, A i` is von Neumann regular if and only if every factor `A i` is von Neumann regular. -/
theorem isVonNeumannRegular_iff {ι : Type*} {A : ι → Type*} [∀ i, Ring (A i)] :
    Ring.IsVonNeumannRegular (∀ i, A i) ↔ ∀ i, Ring.IsVonNeumannRegular (A i) :=
  ⟨fun h i ↦ @Ring.IsVonNeumannRegular.of_surjective (∀ j, A j) _ (A i) _ h
      (Pi.evalRingHom A i) (Function.surjective_eval i),
    fun _ ↦ inferInstance⟩

/-- `∀ i, A i` is strongly regular if and only if every factor `A i` is strongly regular. -/
theorem isStronglyRegular_iff {ι : Type*} {A : ι → Type*} [∀ i, Ring (A i)] :
    Ring.IsStronglyRegular (∀ i, A i) ↔ ∀ i, Ring.IsStronglyRegular (A i) :=
  ⟨fun h i ↦
    let _ := h
    Ring.IsStronglyRegular.of_surjective (Pi.evalRingHom A i) (Function.surjective_eval i),
    fun _ ↦ inferInstance⟩

/-- `∀ i, A i` is unit-regular if and only if every factor `A i` is unit-regular. -/
theorem isUnitRegular_iff {ι : Type*} {A : ι → Type*} [∀ i, Ring (A i)] :
    Ring.IsUnitRegular (∀ i, A i) ↔ ∀ i, Ring.IsUnitRegular (A i) := by
  classical
  refine ⟨fun h i ↦ ⟨fun a ↦ ?_⟩, fun _ ↦ inferInstance⟩
  obtain ⟨u, hu⟩ := h.exists_unit_mul_self (Pi.single i a)
  let ui : (A i)ˣ :=
    ⟨(u : ∀ j, A j) i, (↑u⁻¹ : ∀ j, A j) i,
      congrFun u.mul_inv i, congrFun u.inv_mul i⟩
  exact ⟨ui, by simpa using congrFun hu i⟩

end Pi

namespace IsIdempotentElem

variable {R : Type*} [Ring R]

/-- Every idempotent corner `he.Corner` (`e R e`) of a von Neumann regular ring `R` is von Neumann
regular. -/
instance isVonNeumannRegular_corner [Ring.IsVonNeumannRegular R] {e : R}
    (he : IsIdempotentElem e) : Ring.IsVonNeumannRegular he.Corner where
  exists_mul_self c := by
    obtain ⟨x, hx⟩ := Ring.IsVonNeumannRegular.exists_mul_self c.val
    refine ⟨he.compress x, Subtype.ext ?_⟩
    simp only [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.val_compress]
    calc
      c.val * (e * x * e) * c.val = (c.val * e) * x * (e * c.val) := by simp only [mul_assoc]
      _ = c.val := by rw [he.corner_val_mul, he.mul_corner_val, hx]

/-- Every idempotent corner `he.Corner` (`e R e`) of a strongly regular ring `R` is strongly
regular. -/
instance isStronglyRegular_corner [Ring.IsStronglyRegular R] {e : R}
    (he : IsIdempotentElem e) : Ring.IsStronglyRegular he.Corner where
  exists_sq_mul c := by
    obtain ⟨x, hx⟩ := Ring.IsStronglyRegular.exists_sq_mul c.val
    refine ⟨he.compress x, Subtype.ext ?_⟩
    simp only [sq, IsIdempotentElem.Corner.val_mul, IsIdempotentElem.val_compress]
    calc
      c.val = c.val * e := (he.corner_val_mul c).symm
      _ = (c.val ^ 2 * x) * e := by rw [← hx]
      _ = c.val * (c.val * (x * e)) := by rw [sq]; simp only [mul_assoc]
      _ = c.val * ((c.val * e) * (x * e)) := by rw [he.corner_val_mul]
      _ = c.val * c.val * (e * x * e) := by simp only [mul_assoc]

/-- Every idempotent corner `he.Corner` (`e R e`) of a $\pi$-regular ring `R` is $\pi$-regular. -/
instance isPiRegular_corner [Ring.IsPiRegular R] {e : R}
    (he : IsIdempotentElem e) : Ring.IsPiRegular he.Corner where
  exists_pow_mul_self c := by
    obtain ⟨n, hn, x, hx⟩ := Ring.IsPiRegular.exists_pow_mul_self c.val
    refine ⟨n, hn, he.compress x, Subtype.ext ?_⟩
    simp only [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.val_compress,
      Ring.corner_val_pow_of_pos he c hn]
    have hc_pow : (c ^ n).val = c.val ^ n := Ring.corner_val_pow_of_pos he c hn
    have hright : c.val ^ n * e = c.val ^ n := by rw [← hc_pow, he.corner_val_mul]
    have hleft : e * c.val ^ n = c.val ^ n := by rw [← hc_pow, he.mul_corner_val]
    calc
      c.val ^ n * (e * x * e) * c.val ^ n = (c.val ^ n * e) * x * (e * c.val ^ n) := by
        simp only [mul_assoc]
      _ = c.val ^ n := by rw [hright, hleft, hx]

end IsIdempotentElem

/-! ### 7. Matrix Rings over Division Rings, Semisimple Rings, and Separating Witnesses -/

namespace Matrix
/-- For any finite index type `ι` (`[Fintype ι] [DecidableEq ι]`) and division ring `D`, the full
matrix ring `Matrix ι ι D` is unit-regular. -/
instance instIsUnitRegular {ι D : Type*} [Fintype ι] [DecidableEq ι] [DivisionRing D] :
    Ring.IsUnitRegular (Matrix ι ι D) :=
  (RingEquiv.isUnitRegular_iff
    (matrixRingEquivEndVecMulOpposite (ι := ι) (A := D))).mpr inferInstance

/-- The `2 × 2` rational matrix ring `Matrix (Fin 2) (Fin 2) ℚ` is unit-regular. -/
theorem isUnitRegular_fin_two_rat : Ring.IsUnitRegular (Matrix (Fin 2) (Fin 2) ℚ) := inferInstance

/-- The `2 × 2` rational matrix ring `Matrix (Fin 2) (Fin 2) ℚ` is not strongly regular (since it
has nonzero nilpotents). -/
theorem not_isStronglyRegular_fin_two_rat : ¬ Ring.IsStronglyRegular (Matrix (Fin 2) (Fin 2) ℚ) :=
  fun h ↦ Matrix.not_isReduced_fin_two_rat h.toIsReduced

/-- Nontrivial separation of unit-regularity from strong regularity on
`Matrix (Fin 2) (Fin 2) ℚ`. -/
theorem isUnitRegular_and_not_isStronglyRegular_fin_two_rat :
    Ring.IsUnitRegular (Matrix (Fin 2) (Fin 2) ℚ) ∧
      ¬ Ring.IsStronglyRegular (Matrix (Fin 2) (Fin 2) ℚ) :=
  ⟨isUnitRegular_fin_two_rat, not_isStronglyRegular_fin_two_rat⟩
end Matrix

namespace IsSemisimpleRing
/-- **Unit-regularity of semisimple rings**: every semisimple ring `R` is unit-regular (via the
Artin–Wedderburn isomorphism to a finite product of matrix rings over division rings). -/
theorem isUnitRegular (R : Type*) [Ring R] [IsSemisimpleRing R] :
    Ring.IsUnitRegular R := by
  obtain ⟨n, D, d, hD, _, ⟨e⟩⟩ := IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing R
  exact (RingEquiv.isUnitRegular_iff e).mpr inferInstance
end IsSemisimpleRing

namespace Ring
/-- The finite ring `ZMod 4` is semiregular. -/
theorem isSemiRegular_zmod_four : IsSemiRegular (ZMod 4) := inferInstance

/-- Nontrivial separation of semiregularity from von Neumann regularity on `ZMod 4`. -/
theorem isSemiRegular_and_not_isVonNeumannRegular_zmod_four :
    IsSemiRegular (ZMod 4) ∧ ¬ IsVonNeumannRegular (ZMod 4) :=
  ⟨isSemiRegular_zmod_four, not_isVonNeumannRegular_zmod_four⟩

/-- The finite ring `ZMod 4` is $\pi$-regular. -/
theorem isPiRegular_zmod_four : IsPiRegular (ZMod 4) := inferInstance

/-- Nontrivial separation of $\pi$-regularity from von Neumann regularity on `ZMod 4`. -/
theorem isPiRegular_and_not_isVonNeumannRegular_zmod_four :
    IsPiRegular (ZMod 4) ∧ ¬ IsVonNeumannRegular (ZMod 4) :=
  ⟨isPiRegular_zmod_four, not_isVonNeumannRegular_zmod_four⟩

/-- The countable product ring `ℕ → ℚ` is not semiperfect. -/
theorem not_isSemiperfectRing_nat_fun_rat_vnr : ¬ TauCeti.IsSemiperfectRing (ℕ → ℚ) :=
  fun hsp ↦ not_isSemisimpleRing_nat_fun_rat
    ((isSemisimpleRing_iff_isSemiperfectRing_and_jacobson_eq_bot (ℕ → ℚ)).mpr
      ⟨hsp, jacobson_nat_fun_rat_eq_bot⟩)

/-- Nontrivial separation of semiregularity (and strong regularity) from semiperfectness on
`ℕ → ℚ`. -/
theorem isSemiRegular_and_not_isSemiperfectRing_nat_fun_rat_vnr :
    IsSemiRegular (ℕ → ℚ) ∧ ¬ TauCeti.IsSemiperfectRing (ℕ → ℚ) :=
  ⟨inferInstance, not_isSemiperfectRing_nat_fun_rat_vnr⟩
end Ring

namespace Int
/-- The ring of integers `ℤ` is not semiregular (since `ℤ` is not an exchange ring). -/
theorem not_isSemiRegular : ¬ Ring.IsSemiRegular ℤ :=
  fun h ↦ Int.not_isExchangeRing h.toIsExchangeRing

/-- The ring of integers `ℤ` is not $\pi$-regular (since `ℤ` is reduced without being von Neumann
regular). -/
theorem not_isPiRegular : ¬ Ring.IsPiRegular ℤ :=
  fun h ↦ Int.not_isVonNeumannRegular (@Ring.IsPiRegular.toIsStronglyRegular_of_isReduced ℤ _ h
    inferInstance).toIsVonNeumannRegular

/-- The ring of integers `ℤ` is not unit-regular. -/
theorem not_isUnitRegular : ¬ Ring.IsUnitRegular ℤ :=
  fun h ↦ Int.not_isVonNeumannRegular h.toIsVonNeumannRegular

/-- The ring of integers `ℤ` is not strongly regular. -/
theorem not_isStronglyRegular : ¬ Ring.IsStronglyRegular ℤ :=
  fun h ↦ Int.not_isVonNeumannRegular h.toIsVonNeumannRegular
end Int

end PaperLib
