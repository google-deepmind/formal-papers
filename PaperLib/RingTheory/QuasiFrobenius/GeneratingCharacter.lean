module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Generating Characters of Finite Frobenius Rings

An additive character `χ : AddChar R Circle` on an associative unital ring `R` is a
**generating character** (`Ring.IsGeneratingCharacter χ`) if the left-multiplication shift map
`a ↦ (x ↦ χ (a * x))` is a bijection `R → AddChar R Circle`. A ring `R` is a **finite Frobenius
ring** (`Ring.IsFrobeniusRing R`) if `R` is finite and admits a generating character.

This characterization, due to Wood and Honold in coding theory over finite rings, avoids
commutativity assumptions throughout: every statement here works over arbitrary (possibly
non-commutative) rings `[Ring R]`. Over a finite ring, surjectivity of left-multiplication shifts
together with finite-abelian character separation forces right-multiplication separation as well,
and yields full character orthogonality sums on both sides.

All results in this module are proved under the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `AddChar.leftMulShift`, `AddChar.leftMulShift_def`, `AddChar.leftMulShift_apply`,
  `AddChar.leftMulShift_zero`, `AddChar.leftMulShift_one`, `AddChar.leftMulShift_add`,
  `AddChar.leftMulShift_leftMulShift`, `AddChar.leftMulShift_neg`: left-multiplication shifts on
  `AddChar R Circle`.
* `Ring.IsGeneratingCharacter`, `Ring.isGeneratingCharacter_def`, `Ring.isGeneratingCharacter_iff`,
  `Ring.IsGeneratingCharacter.existsUnique_leftMulShift`: generating characters on arbitrary rings.
* `Ring.IsFrobeniusRing`, `Ring.isFrobeniusRing_def`, `Ring.isFrobeniusRing_iff`,
  `Ring.IsFrobeniusRing.finite`, `Ring.IsFrobeniusRing.exists_isGeneratingCharacter`: finite
  Frobenius rings via generating characters.
* `Ring.IsGeneratingCharacter.sum_leftMul_eq_zero`,
  `Ring.IsGeneratingCharacter.sum_leftMul_eq_ite`, `AddChar.exists_ne_one_of_ne_zero`,
  `AddChar.forall_eq_one_iff`, `Ring.IsGeneratingCharacter.eq_zero_of_forall_left_mul_eq_one`,
  `Ring.IsGeneratingCharacter.sum_rightMul_eq_zero`,
  `Ring.IsGeneratingCharacter.sum_rightMul_eq_ite`: character orthogonality and two-sided
  separation over possibly non-commutative finite rings.
* `RingEquiv.isGeneratingCharacter_comp`, `RingEquiv.isGeneratingCharacter_comp_iff`,
  `RingEquiv.isFrobeniusRing`, `RingEquiv.isFrobeniusRing_iff`: invariance under ring isomorphisms.
* `ZMod.isGeneratingCharacter_toCircle`, `ZMod.isFrobeniusRing`,
  `FiniteField.traceCircleChar`, `FiniteField.traceCircleChar_def`,
  `FiniteField.traceCircleChar_apply`, `FiniteField.isGeneratingCharacter_traceCircle`,
  `FiniteField.isFrobeniusRing`, `Matrix.traceCircleChar`, `Matrix.traceCircleChar_def`,
  `Matrix.traceCircleChar_apply`, `Matrix.isGeneratingCharacter_traceCircleChar`,
  `Ring.IsFrobeniusRing.matrix`, `Matrix.isFrobeniusRing`: canonical finite Frobenius rings.
* `Ring.isFrobeniusRing_zmod_four`, `Ring.isFrobeniusRing_galoisField_two_two`,
  `Ring.isFrobeniusRing_matrix_fin_two_zmod_two`, `Ring.not_isFrobeniusRing_int`,
  `Ring.not_isFrobeniusRing_trivSqZeroExt`: nontrivial commutative, non-commutative, and negative
  witnesses.

## References

* Simeon Ball, Robin Simoens, *Large sets of mutually orthogonal quantum Latin squares*,
  arXiv:2607.12933 (2026) (source licensed under CC BY 4.0).
-/

public section

/-! ### Left multiplicative shifts on circle-valued additive characters -/

namespace AddChar

section LeftMulShift

variable {R : Type*}

/-- The left multiplicative shift of a circle-valued additive character `χ` by `a : R`,
sending `x` to `χ (a * x)`. -/
noncomputable def leftMulShift [NonUnitalNonAssocSemiring R] (χ : AddChar R Circle) (a : R) :
    AddChar R Circle :=
  χ.compAddMonoidHom (AddMonoidHom.mulLeft a)

/-- Definitional expansion of `AddChar.leftMulShift`. -/
theorem leftMulShift_def [NonUnitalNonAssocSemiring R] (χ : AddChar R Circle) :
    χ.leftMulShift = fun a ↦ χ.compAddMonoidHom (AddMonoidHom.mulLeft a) := by
  rfl

/-- Evaluation of `AddChar.leftMulShift`. -/
@[simp, grind =]
theorem leftMulShift_apply [NonUnitalNonAssocSemiring R] (χ : AddChar R Circle) (a x : R) :
    χ.leftMulShift a x = χ (a * x) := by
  rfl

/-- Shifting by `0` produces the trivial character. -/
@[simp]
theorem leftMulShift_zero [NonUnitalNonAssocSemiring R] (χ : AddChar R Circle) :
    χ.leftMulShift 0 = 1 := by
  ext1 x
  simp

/-- Shifting by `1` leaves a character unchanged. -/
@[simp]
theorem leftMulShift_one [NonAssocSemiring R] (χ : AddChar R Circle) :
    χ.leftMulShift 1 = χ := by
  ext1 x
  simp

/-- Left multiplicative shifts turn ring addition into pointwise multiplication of characters. -/
theorem leftMulShift_add [NonUnitalNonAssocSemiring R] (χ : AddChar R Circle) (a b : R) :
    χ.leftMulShift (a + b) = χ.leftMulShift a * χ.leftMulShift b := by
  ext1 x
  simp [add_mul, map_add_eq_mul]

/-- Iterated left multiplicative shifts multiply their parameters. -/
theorem leftMulShift_leftMulShift [NonUnitalSemiring R] (χ : AddChar R Circle) (a b : R) :
    (χ.leftMulShift a).leftMulShift b = χ.leftMulShift (a * b) := by
  ext1 x
  simp [mul_assoc]

/-- Negating the shift parameter inverts the shifted character. -/
theorem leftMulShift_neg [NonUnitalNonAssocRing R] (χ : AddChar R Circle) (a : R) :
    χ.leftMulShift (-a) = (χ.leftMulShift a)⁻¹ := by
  ext1 x
  simp [neg_mul, map_neg_eq_inv]

end LeftMulShift

section FiniteSeparation

open scoped DirectSum

/-- Characters into the complex unit circle separate nonzero elements of every finite abelian
group. -/
theorem exists_ne_one_of_ne_zero {A : Type*} [AddCommGroup A] [Finite A] {a : A} (ha : a ≠ 0) :
    ∃ ψ : AddChar A Circle, ψ a ≠ 1 := by
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' A
  have hea : e a ≠ 0 := by
    intro h0
    exact ha (e.injective (h0.trans (map_zero e).symm))
  have hex : ∃ i : ι, (e a) i ≠ 0 := by
    by_contra! hzero
    exact hea (DirectSum.ext fun i ↦ hzero i)
  obtain ⟨i, hi⟩ := hex
  have hni : NeZero (n i) := ⟨by have := hn i; omega⟩
  let proj : (⨁ j, ZMod (n j)) →+ ZMod (n i) :=
    { toFun := fun x ↦ x i
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  refine ⟨ZMod.toCircle.compAddMonoidHom (proj.comp e.toAddMonoidHom), fun h1 ↦ hi ?_⟩
  apply ZMod.injective_toCircle (N := n i)
  exact h1.trans ZMod.toCircle.map_zero_eq_one.symm

/-- An element of a finite abelian group lies in the kernel of every circle-valued character if
and only if it is zero. -/
theorem forall_eq_one_iff {A : Type*} [AddCommGroup A] [Finite A] {a : A} :
    (∀ ψ : AddChar A Circle, ψ a = 1) ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun ha ψ ↦ by rw [ha, map_zero_eq_one]⟩
  by_contra ha
  obtain ⟨ψ, hψ⟩ := exists_ne_one_of_ne_zero ha
  exact hψ (h ψ)

end FiniteSeparation

end AddChar

/-! ### Generating characters, Frobenius rings, orthogonality, and non-commutative separation -/

namespace Ring

section CoreDefs

/-- An additive character `χ : AddChar R Circle` on a ring `R` is a **generating character**
if the left-multiplication shift map `a ↦ (x ↦ χ (a * x))` is a bijection `R → AddChar R Circle`. -/
def IsGeneratingCharacter {R : Type*} [Ring R] (χ : AddChar R Circle) : Prop :=
  Function.Bijective (AddChar.leftMulShift χ)

/-- Definitional expansion of `Ring.IsGeneratingCharacter`. -/
theorem isGeneratingCharacter_def {R : Type*} [Ring R] :
    (IsGeneratingCharacter : AddChar R Circle → Prop) =
      fun χ ↦ Function.Bijective (AddChar.leftMulShift χ) := by
  rfl

/-- Characterization of `Ring.IsGeneratingCharacter` as bijectivity of `AddChar.leftMulShift`. -/
@[simp, grind =]
theorem isGeneratingCharacter_iff {R : Type*} [Ring R] (χ : AddChar R Circle) :
    IsGeneratingCharacter χ ↔ Function.Bijective (AddChar.leftMulShift χ) :=
  Iff.rfl

/-- A ring `R` is a **finite Frobenius ring** if it is finite and admits a generating character
`χ : AddChar R Circle`. -/
def IsFrobeniusRing (R : Type*) [Ring R] : Prop :=
  Finite R ∧ ∃ χ : AddChar R Circle, IsGeneratingCharacter χ

/-- Definitional expansion of `Ring.IsFrobeniusRing`. -/
theorem isFrobeniusRing_def (R : Type*) [Ring R] :
    IsFrobeniusRing R = (Finite R ∧ ∃ χ : AddChar R Circle, IsGeneratingCharacter χ) := by
  rfl

/-- Characterization of `Ring.IsFrobeniusRing`. -/
@[simp, grind =]
theorem isFrobeniusRing_iff (R : Type*) [Ring R] :
    IsFrobeniusRing R ↔ Finite R ∧ ∃ χ : AddChar R Circle, IsGeneratingCharacter χ :=
  Iff.rfl

end CoreDefs

section GeneratingCharacterAPI

variable {R : Type*} [Ring R] {χ : AddChar R Circle}

/-- A generating character has a bijective left-multiplication shift map. -/
theorem IsGeneratingCharacter.bijective (hχ : IsGeneratingCharacter χ) :
    Function.Bijective (AddChar.leftMulShift χ) := hχ

/-- A generating character has an injective left-multiplication shift map. -/
theorem IsGeneratingCharacter.injective (hχ : IsGeneratingCharacter χ) :
    Function.Injective (AddChar.leftMulShift χ) := hχ.1

/-- A generating character has a surjective left-multiplication shift map. -/
theorem IsGeneratingCharacter.surjective (hχ : IsGeneratingCharacter χ) :
    Function.Surjective (AddChar.leftMulShift χ) := hχ.2

/-- Every circle-valued additive character of `R` is uniquely realized as `χ.leftMulShift a`
when `χ` is a generating character. -/
theorem IsGeneratingCharacter.existsUnique_leftMulShift (hχ : IsGeneratingCharacter χ)
    (ψ : AddChar R Circle) : ∃! a : R, χ.leftMulShift a = ψ :=
  hχ.bijective.existsUnique ψ

/-- A generating character takes a nontrivial shift on every nonzero element. -/
theorem IsGeneratingCharacter.leftMulShift_ne_one_of_ne_zero (hχ : IsGeneratingCharacter χ)
    {a : R} (ha : a ≠ 0) : χ.leftMulShift a ≠ 1 := by
  intro h1
  apply ha
  apply hχ.injective
  rw [h1, AddChar.leftMulShift_zero]

/-- If `χ` is generating and `χ (a * x) = 1` for all `x : R`, then `a = 0`. -/
theorem IsGeneratingCharacter.eq_zero_of_forall_mul_eq_one (hχ : IsGeneratingCharacter χ)
    {a : R} (ha : ∀ x : R, χ (a * x) = 1) : a = 0 := by
  apply hχ.injective
  ext1 x
  simp [ha x]

/-- Any finite Frobenius ring is finite. -/
theorem IsFrobeniusRing.finite (hR : IsFrobeniusRing R) : Finite R := hR.1

/-- Any finite Frobenius ring admits a generating character. -/
theorem IsFrobeniusRing.exists_isGeneratingCharacter (hR : IsFrobeniusRing R) :
    ∃ χ : AddChar R Circle, IsGeneratingCharacter χ := hR.2

end GeneratingCharacterAPI

section OrthogonalityAndSeparation

/-- **Left-multiplication character orthogonality**: for a generating character `χ` of a finite
(possibly non-commutative) ring `R` and any nonzero `a : R`, the sum `∑ x : R, (χ (a * x) : ℂ)`
vanishes. -/
theorem IsGeneratingCharacter.sum_leftMul_eq_zero {R : Type*} [Ring R] [Fintype R]
    {χ : AddChar R Circle} (hχ : IsGeneratingCharacter χ) {a : R} (ha : a ≠ 0) :
    ∑ x : R, (χ (a * x) : ℂ) = 0 := by
  let ψ : AddChar R ℂ := Circle.coeHom.compAddChar (χ.leftMulShift a)
  have hψ : ψ ≠ 1 := by
    intro h1
    apply hχ.leftMulShift_ne_one_of_ne_zero ha
    ext1 x
    have hx : (χ.leftMulShift a x : ℂ) = (1 : ℂ) := DFunLike.congr_fun h1 x
    exact Circle.coe_inj.mp hx
  exact AddChar.sum_eq_zero_of_ne_one hψ

/-- **Normal-form left-multiplication orthogonality**: for a generating character `χ` of a finite
ring `R`, `∑ x : R, (χ (a * x) : ℂ)` equals `#R` when `a = 0` and `0` otherwise. -/
theorem IsGeneratingCharacter.sum_leftMul_eq_ite {R : Type*} [Ring R] [Fintype R] [DecidableEq R]
    {χ : AddChar R Circle} (hχ : IsGeneratingCharacter χ) (a : R) :
    ∑ x : R, (χ (a * x) : ℂ) = if a = 0 then (Fintype.card R : ℂ) else 0 := by
  split_ifs with ha
  · simp [ha]
  · exact hχ.sum_leftMul_eq_zero ha

/-- **Right-multiplication separation in possibly non-commutative finite Frobenius rings**: if `χ`
is a generating character of a finite ring `R` and `χ (i * z) = 1` for every `i : R`, then
`z = 0`. -/
theorem IsGeneratingCharacter.eq_zero_of_forall_left_mul_eq_one {R : Type*} [Ring R] [Finite R]
    {χ : AddChar R Circle} (hχ : IsGeneratingCharacter χ) {z : R}
    (hz : ∀ i : R, χ (i * z) = 1) : z = 0 := by
  by_contra hz0
  obtain ⟨ψ, hψ⟩ := AddChar.exists_ne_one_of_ne_zero hz0
  obtain ⟨i, hi⟩ := hχ.surjective ψ
  apply hψ
  calc ψ z = χ.leftMulShift i z := by rw [hi]
    _ = χ (i * z) := by rw [AddChar.leftMulShift_apply]
    _ = 1 := hz i

/-- **Right-multiplication character orthogonality**: for a generating character `χ` of a finite
(possibly non-commutative) ring `R` and any nonzero `a : R`, the sum `∑ x : R, (χ (x * a) : ℂ)`
vanishes. -/
theorem IsGeneratingCharacter.sum_rightMul_eq_zero {R : Type*} [Ring R] [Fintype R]
    {χ : AddChar R Circle} (hχ : IsGeneratingCharacter χ) {a : R} (ha : a ≠ 0) :
    ∑ x : R, (χ (x * a) : ℂ) = 0 := by
  let φ : AddChar R Circle := χ.compAddMonoidHom (AddMonoidHom.mulRight a)
  let ψ : AddChar R ℂ := Circle.coeHom.compAddChar φ
  have hψ : ψ ≠ 1 := by
    intro h1
    apply ha
    apply hχ.eq_zero_of_forall_left_mul_eq_one
    intro i
    have hi : (χ (i * a) : ℂ) = (1 : ℂ) := DFunLike.congr_fun h1 i
    exact Circle.coe_inj.mp hi
  exact AddChar.sum_eq_zero_of_ne_one hψ

/-- **Normal-form right-multiplication orthogonality**: for a generating character `χ` of a finite
ring `R`, `∑ x : R, (χ (x * a) : ℂ)` equals `#R` when `a = 0` and `0` otherwise. -/
theorem IsGeneratingCharacter.sum_rightMul_eq_ite {R : Type*} [Ring R] [Fintype R]
    [DecidableEq R] {χ : AddChar R Circle} (hχ : IsGeneratingCharacter χ) (a : R) :
    ∑ x : R, (χ (x * a) : ℂ) = if a = 0 then (Fintype.card R : ℂ) else 0 := by
  split_ifs with ha
  · simp [ha]
  · exact hχ.sum_rightMul_eq_zero ha

end OrthogonalityAndSeparation

end Ring

/-! ### Invariance under ring isomorphisms -/

namespace RingEquiv

section Invariance

variable {R S : Type*} [Ring R] [Ring S]

private theorem leftMulShift_comp_eq (e : R ≃+* S) (χ : AddChar S Circle) :
    (χ.compAddMonoidHom e.toAddMonoidHom).leftMulShift =
      fun a ↦ (χ.leftMulShift (e a)).compAddMonoidHom e.toAddMonoidHom := by
  funext a
  ext1 x
  simp

/-- Precomposing a generating character with a ring isomorphism yields a generating character. -/
theorem isGeneratingCharacter_comp (e : R ≃+* S) {χ : AddChar S Circle}
    (hχ : Ring.IsGeneratingCharacter χ) :
    Ring.IsGeneratingCharacter (χ.compAddMonoidHom e.toAddMonoidHom) := by
  rw [Ring.isGeneratingCharacter_iff, leftMulShift_comp_eq]
  have hpre : Function.Bijective
      (fun ψ : AddChar S Circle ↦ ψ.compAddMonoidHom e.toAddMonoidHom) :=
    Function.bijective_iff_has_inverse.mpr
      ⟨fun φ ↦ φ.compAddMonoidHom e.symm.toAddMonoidHom,
        fun ψ ↦ by ext1 s; simp, fun φ ↦ by ext1 r; simp⟩
  exact hpre.comp (hχ.bijective.comp e.bijective)

/-- Precomposition along a ring isomorphism preserves and reflects the generating character
property. -/
theorem isGeneratingCharacter_comp_iff (e : R ≃+* S) (χ : AddChar S Circle) :
    Ring.IsGeneratingCharacter (χ.compAddMonoidHom e.toAddMonoidHom) ↔
      Ring.IsGeneratingCharacter χ := by
  refine ⟨fun h ↦ ?_, fun h ↦ e.isGeneratingCharacter_comp h⟩
  have h1 : χ = (χ.compAddMonoidHom e.toAddMonoidHom).compAddMonoidHom e.symm.toAddMonoidHom := by
    ext1 s
    simp
  rw [h1]
  exact e.symm.isGeneratingCharacter_comp h

/-- Being a finite Frobenius ring transfers forward along a ring isomorphism. -/
theorem isFrobeniusRing (e : R ≃+* S) (hR : Ring.IsFrobeniusRing R) : Ring.IsFrobeniusRing S := by
  have : Finite R := hR.finite
  refine ⟨Finite.of_equiv R e.toEquiv, ?_⟩
  obtain ⟨χ, hχ⟩ := hR.exists_isGeneratingCharacter
  exact ⟨χ.compAddMonoidHom e.symm.toAddMonoidHom, e.symm.isGeneratingCharacter_comp hχ⟩

/-- Being a finite Frobenius ring is invariant under ring isomorphism. -/
theorem isFrobeniusRing_iff (e : R ≃+* S) :
    Ring.IsFrobeniusRing R ↔ Ring.IsFrobeniusRing S :=
  ⟨e.isFrobeniusRing, e.symm.isFrobeniusRing⟩

end Invariance

end RingEquiv

/-! ### Canonical finite Frobenius rings: `ZMod n`, finite fields, and matrix rings -/

namespace ZMod

/-- The canonical character `ZMod.toCircle` is a generating character of `ZMod n` for every
nonzero `n : ℕ`. -/
theorem isGeneratingCharacter_toCircle (n : ℕ) [NeZero n] :
    Ring.IsGeneratingCharacter (ZMod.toCircle (N := n)) := by
  refine ⟨fun a b hab ↦ ?_, fun ψ ↦ ?_⟩
  · apply ZMod.injective_toCircle (N := n)
    simpa using DFunLike.congr_fun hab 1
  · have hpow : (ψ 1) ^ n = 1 := by
      rw [← ψ.map_nsmul_eq_pow n 1, nsmul_eq_mul, mul_one, ZMod.natCast_self, ψ.map_zero_eq_one]
    let u : rootsOfUnity n Circle := ⟨toUnits (ψ 1), by
      rw [mem_rootsOfUnity']
      simpa using hpow⟩
    obtain ⟨a, ha⟩ := (bijective_rootsOfUnityAddChar n).2 u
    have ha1 : ZMod.toCircle a = ψ 1 := by
      simpa [u] using congrArg (fun w : rootsOfUnity n Circle ↦ ((w : Circleˣ) : Circle)) ha
    refine ⟨a, ?_⟩
    ext1 x
    have hx : x = x.val • (1 : ZMod n) := by
      rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    conv_lhs => rw [hx]
    conv_rhs => rw [hx]
    rw [AddChar.leftMulShift_apply, mul_smul_comm, mul_one, AddChar.map_nsmul_eq_pow, ha1,
      ← ψ.map_nsmul_eq_pow]

/-- Every nonzero residue ring `ZMod n` is a finite Frobenius ring. -/
theorem isFrobeniusRing (n : ℕ) [NeZero n] : Ring.IsFrobeniusRing (ZMod n) :=
  ⟨inferInstance, ZMod.toCircle, isGeneratingCharacter_toCircle n⟩

end ZMod

namespace FiniteField

/-- The canonical trace circle character on a finite field `F`, defined as
`x ↦ ZMod.toCircle (Algebra.trace (ZMod (ringChar F)) F x)`. -/
noncomputable def traceCircleChar (F : Type*) [Field F] [Finite F] : AddChar F Circle :=
  let : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
  let : NeZero (ringChar F) := ⟨CharP.ringChar_ne_zero_of_finite F⟩
  ZMod.toCircle.compAddMonoidHom (Algebra.trace (ZMod (ringChar F)) F).toAddMonoidHom

/-- Definitional expansion of `FiniteField.traceCircleChar`. -/
theorem traceCircleChar_def (F : Type*) [Field F] [Finite F] :
    traceCircleChar F =
      AddChar.compAddMonoidHom
        (@ZMod.toCircle (ringChar F) ⟨CharP.ringChar_ne_zero_of_finite F⟩)
        (@Algebra.trace (ZMod (ringChar F)) F _ _
          (ZMod.algebra F (ringChar F))).toAddMonoidHom := by
  rfl

/-- Evaluation of `FiniteField.traceCircleChar` via the canonical `ZMod (ringChar F)`-algebra
structure. -/
@[simp, grind =]
theorem traceCircleChar_apply (F : Type*) [Field F] [Finite F] (x : F) :
    traceCircleChar F x =
      @ZMod.toCircle (ringChar F) ⟨CharP.ringChar_ne_zero_of_finite F⟩
        (@Algebra.trace (ZMod (ringChar F)) F _ _ (ZMod.algebra F (ringChar F)) x) := by
  rfl

/-- Evaluation of `FiniteField.traceCircleChar` with explicit `[Algebra (ZMod (ringChar F)) F]`
and `[NeZero (ringChar F)]` instances in scope. -/
theorem traceCircleChar_apply_of_algebra (F : Type*) [Field F] [Finite F]
    [hAlg : Algebra (ZMod (ringChar F)) F] [hp : NeZero (ringChar F)] (x : F) :
    traceCircleChar F x = ZMod.toCircle (Algebra.trace (ZMod (ringChar F)) F x) := by
  obtain rfl : hAlg = ZMod.algebra F (ringChar F) := Subsingleton.elim _ _
  obtain rfl : hp = ⟨CharP.ringChar_ne_zero_of_finite F⟩ := Subsingleton.elim _ _
  rfl

/-- The trace circle character `FiniteField.traceCircleChar F` is a generating character of any
finite field `F`. -/
theorem isGeneratingCharacter_traceCircle (F : Type*) [Field F] [Finite F] :
    Ring.IsGeneratingCharacter (traceCircleChar F) := by
  have hp : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  have : NeZero (ringChar F) := ⟨hp.out.ne_zero⟩
  let : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
  let e : ZMod (ringChar F) ≃ rootsOfUnity (ringChar F) Circle :=
    Equiv.ofBijective (ZMod.rootsOfUnityAddChar (ringChar F))
      (bijective_rootsOfUnityAddChar (ringChar F))
  refine ⟨fun a b hab ↦ ?_, fun ψ ↦ ?_⟩
  · by_contra hne
    obtain ⟨y, hy⟩ := FiniteField.trace_to_zmod_nondegenerate F (sub_ne_zero.mpr hne)
    apply hy
    apply ZMod.injective_toCircle (N := ringChar F)
    have hxy := DFunLike.congr_fun hab y
    rw [AddChar.leftMulShift_apply, AddChar.leftMulShift_apply,
      traceCircleChar_apply_of_algebra, traceCircleChar_apply_of_algebra] at hxy
    have hsub :
        ZMod.toCircle (Algebra.trace (ZMod (ringChar F)) F ((a - b) * y)) =
          ZMod.toCircle (Algebra.trace (ZMod (ringChar F)) F (a * y)) *
            (ZMod.toCircle (Algebra.trace (ZMod (ringChar F)) F (b * y)))⁻¹ := by
      rw [sub_mul, map_sub, AddChar.map_sub_eq_div, div_eq_mul_inv]
    rw [hsub, hxy, mul_inv_cancel, ZMod.toCircle.map_zero_eq_one]
  · have hpow : ∀ x : F, (ψ x) ^ ringChar F = 1 := fun x ↦ by
      rw [← ψ.map_nsmul_eq_pow (ringChar F) x, nsmul_eq_mul, ringChar.Nat.cast_ringChar,
        zero_mul, ψ.map_zero_eq_one]
    let u : F → rootsOfUnity (ringChar F) Circle := fun x ↦ ⟨toUnits (ψ x), by
      rw [mem_rootsOfUnity']
      simpa using hpow x⟩
    let g : F → ZMod (ringChar F) := fun x ↦ e.symm (u x)
    have hg : ∀ x : F, ZMod.toCircle (g x) = ψ x := fun x ↦ by
      have h1 : ZMod.rootsOfUnityAddChar (ringChar F) (e.symm (u x)) = u x :=
        e.apply_symm_apply (u x)
      simpa [g, u] using congrArg (fun w : rootsOfUnity (ringChar F) Circle ↦
        ((w : Circleˣ) : Circle)) h1
    let f : F →ₗ[ZMod (ringChar F)] ZMod (ringChar F) :=
      { toFun := g
        map_add' := fun x y ↦ by
          apply ZMod.injective_toCircle (N := ringChar F)
          rw [hg (x + y), ψ.map_add_eq_mul, ZMod.toCircle.map_add_eq_mul, hg x, hg y]
        map_smul' := fun c x ↦ by
          obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective c
          apply ZMod.injective_toCircle (N := ringChar F)
          rw [Nat.cast_smul_eq_nsmul, hg (k • x), ψ.map_nsmul_eq_pow, RingHom.id_apply,
            smul_eq_mul, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, hg x] }
    have hnd : (Algebra.traceForm (ZMod (ringChar F)) F).Nondegenerate :=
      traceForm_nondegenerate (ZMod (ringChar F)) F
    let a : F := ((Algebra.traceForm (ZMod (ringChar F)) F).toDual hnd).symm f
    refine ⟨a, ?_⟩
    ext1 x
    rw [AddChar.leftMulShift_apply, traceCircleChar_apply_of_algebra]
    have hax : Algebra.trace (ZMod (ringChar F)) F (a * x) = f x := by
      rw [← Algebra.traceForm_apply]
      exact LinearMap.BilinForm.apply_toDual_symm_apply f x
    rw [hax]
    exact hg x

/-- Every finite field is a finite Frobenius ring. -/
theorem isFrobeniusRing (F : Type*) [Field F] [Finite F] : Ring.IsFrobeniusRing F :=
  ⟨inferInstance, traceCircleChar F, isGeneratingCharacter_traceCircle F⟩

end FiniteField

namespace Matrix

section TraceCircleChar

variable {k R : Type*} [Fintype k]

/-- The additive character on `Matrix k k R` obtained by composing a circle-valued character `χ`
on `R` with the matrix trace. -/
noncomputable def traceCircleChar [AddCommMonoid R] (χ : AddChar R Circle) :
    AddChar (Matrix k k R) Circle :=
  χ.compAddMonoidHom (Matrix.traceAddMonoidHom k R)

/-- Definitional expansion of `Matrix.traceCircleChar`. -/
theorem traceCircleChar_def [AddCommMonoid R] (χ : AddChar R Circle) :
    traceCircleChar (k := k) χ = χ.compAddMonoidHom (Matrix.traceAddMonoidHom k R) := by
  rfl

/-- Evaluation of `Matrix.traceCircleChar`. -/
@[simp, grind =]
theorem traceCircleChar_apply [AddCommMonoid R] (χ : AddChar R Circle) (A : Matrix k k R) :
    traceCircleChar χ A = χ (Matrix.trace A) := by
  rfl

private theorem addChar_map_sum {ι A : Type*} [AddCommMonoid A]
    (ψ : AddChar A Circle) (s : Finset ι) (f : ι → A) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ψ.map_add_eq_mul, ih]

/-- If `χ` is a generating character of a (possibly non-commutative) ring `R`, then
`Matrix.traceCircleChar χ` is a generating character of the matrix ring `Matrix k k R`. -/
theorem isGeneratingCharacter_traceCircleChar [DecidableEq k] [Ring R]
    {χ : AddChar R Circle} (hχ : Ring.IsGeneratingCharacter χ) :
    Ring.IsGeneratingCharacter (traceCircleChar (k := k) χ) := by
  refine ⟨fun A B hAB ↦ ?_, fun ψ ↦ ?_⟩
  · ext i j
    apply hχ.injective
    ext1 r
    have h := DFunLike.congr_fun hAB (Matrix.single j i r)
    simpa [Matrix.trace_mul_single, smul_eq_mul] using h
  · choose A hA using fun i j ↦
      hχ.surjective (ψ.compAddMonoidHom (Matrix.singleAddMonoidHom j i))
    refine ⟨Matrix.of A, ?_⟩
    ext1 X
    conv_rhs => rw [matrix_eq_sum_single X]
    simp only [AddChar.leftMulShift_apply, traceCircleChar_apply, Matrix.trace,
      Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
    rw [addChar_map_sum, addChar_map_sum]
    simp_rw [addChar_map_sum]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    have hji := DFunLike.congr_fun (hA j i) (X i j)
    simpa using hji

end TraceCircleChar

end Matrix

namespace Ring

/-- Matrix rings over a finite Frobenius ring are finite Frobenius rings. -/
theorem IsFrobeniusRing.matrix {k R : Type*} [Fintype k] [DecidableEq k] [Ring R]
    (hR : IsFrobeniusRing R) : IsFrobeniusRing (Matrix k k R) := by
  have : Finite R := hR.finite
  obtain ⟨χ, hχ⟩ := hR.exists_isGeneratingCharacter
  exact ⟨inferInstance, Matrix.traceCircleChar χ,
    Matrix.isGeneratingCharacter_traceCircleChar hχ⟩

end Ring

namespace Matrix

/-- Every square matrix ring over a finite field is a finite Frobenius ring. -/
theorem isFrobeniusRing {k F : Type*} [Fintype k] [DecidableEq k] [Field F] [Finite F] :
    Ring.IsFrobeniusRing (Matrix k k F) :=
  (FiniteField.isFrobeniusRing F).matrix

end Matrix

/-! ### Nontrivial commutative, non-commutative, and negative witnesses -/

namespace Ring

/-- **Commutative non-domain witness (`ZMod 4`)**: `ZMod 4` is a finite Frobenius ring with
generating character `ZMod.toCircle` that is not an integral domain. -/
theorem isFrobeniusRing_zmod_four :
    IsFrobeniusRing (ZMod 4) ∧
      IsGeneratingCharacter (ZMod.toCircle (N := 4)) ∧
      ¬ IsDomain (ZMod 4) := by
  refine ⟨ZMod.isFrobeniusRing 4, ZMod.isGeneratingCharacter_toCircle 4, fun hdom ↦ ?_⟩
  have h0 : (2 : ZMod 4) * 2 = 0 := by decide
  have h2 : (2 : ZMod 4) = 0 := (mul_self_eq_zero.mp h0)
  exact (by decide : (2 : ZMod 4) ≠ 0) h2

/-- **Non-prime finite field witness (`GaloisField 2 2`)**: the four-element field `GaloisField 2 2`
is a finite Frobenius ring with generating character `FiniteField.traceCircleChar`. -/
theorem isFrobeniusRing_galoisField_two_two :
    IsFrobeniusRing (GaloisField 2 2) ∧
      IsGeneratingCharacter (FiniteField.traceCircleChar (GaloisField 2 2)) ∧
      Nat.card (GaloisField 2 2) = 4 :=
  ⟨FiniteField.isFrobeniusRing (GaloisField 2 2),
    FiniteField.isGeneratingCharacter_traceCircle (GaloisField 2 2),
    by simpa using GaloisField.card 2 2 (by decide)⟩

/-- **Non-commutative witness (`Matrix (Fin 2) (Fin 2) (ZMod 2)`)**: the `2 × 2` matrix ring
over `ZMod 2` is a non-commutative finite Frobenius ring with generating character
`Matrix.traceCircleChar (ZMod.toCircle (N := 2))`. -/
theorem isFrobeniusRing_matrix_fin_two_zmod_two :
    IsFrobeniusRing (Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧
      IsGeneratingCharacter
        (Matrix.traceCircleChar (k := Fin 2) (ZMod.toCircle (N := 2))) ∧
      ∃ A B : Matrix (Fin 2) (Fin 2) (ZMod 2), A * B ≠ B * A := by
  refine ⟨Matrix.isFrobeniusRing,
    Matrix.isGeneratingCharacter_traceCircleChar (ZMod.isGeneratingCharacter_toCircle 2), ?_⟩
  refine ⟨Matrix.single 0 1 1, Matrix.single 1 1 1, ?_⟩
  intro heq
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) ↦ M 0 1) heq
  simp [Matrix.mul_apply, Matrix.single] at h01

/-- **Negative non-finite witness (`ℤ`)**: the ring of integers is not a finite Frobenius ring. -/
theorem not_isFrobeniusRing_int : ¬ IsFrobeniusRing ℤ := by
  intro h
  exact absurd h.finite (not_finite_iff_infinite.mpr inferInstance)

/-- **Negative finite commutative witness (`TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2)`)**:
this eight-element commutative local ring is finite yet admits no generating character, hence is
not a finite Frobenius ring. -/
theorem not_isFrobeniusRing_trivSqZeroExt :
    Finite (TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2)) ∧
      ¬ IsFrobeniusRing (TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2)) := by
  have hfin : Finite (TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2)) :=
    Finite.of_equiv (ZMod 2 × (ZMod 2 × ZMod 2))
      { toFun := fun x ↦ (x.1, x.2)
        invFun := fun x ↦ (x.1, x.2)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  refine ⟨hfin, fun hFrob ↦ ?_⟩
  obtain ⟨χ, hχ⟩ := hFrob.exists_isGeneratingCharacter
  let e1 : TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2) := TrivSqZeroExt.inr (1, 0)
  let e2 : TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2) := TrivSqZeroExt.inr (0, 1)
  have hsq : ∀ z : TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2),
      z + z = 0 → χ z = 1 ∨ χ z = -1 := fun z hz ↦ by
    have h2 : (χ z) ^ 2 = 1 := by
      calc (χ z) ^ 2 = χ (2 • z) := (χ.map_nsmul_eq_pow 2 z).symm
        _ = χ (z + z) := by rw [two_nsmul]
        _ = 1 := by rw [hz, χ.map_zero_eq_one]
    have h2c : (χ z : ℂ) ^ 2 = 1 := by
      exact_mod_cast congrArg (fun w : Circle ↦ (w : ℂ)) h2
    rcases sq_eq_one_iff.mp h2c with h1 | hm1
    · left; exact Subtype.ext h1
    · right; exact Subtype.ext hm1
  have hadd : ∀ v : ZMod 2 × ZMod 2,
      TrivSqZeroExt.inr (R := ZMod 2) v + TrivSqZeroExt.inr v = 0 := fun v ↦ by
    have hv : v + v = 0 := by ext <;> simp [CharTwo.add_self_eq_zero]
    rw [← TrivSqZeroExt.inr_add, hv, TrivSqZeroExt.inr_zero]
  have hmul_inr : ∀ (v : ZMod 2 × ZMod 2)
      (r : TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2)),
      r * TrivSqZeroExt.inr v = 0 ∨ r * TrivSqZeroExt.inr v = TrivSqZeroExt.inr v :=
    fun v r ↦ by
      have hmul : r * TrivSqZeroExt.inr v = TrivSqZeroExt.inr (r.fst • v) := by
        calc r * TrivSqZeroExt.inr v
            = (TrivSqZeroExt.inl r.fst + TrivSqZeroExt.inr r.snd) *
                TrivSqZeroExt.inr v := by rw [TrivSqZeroExt.inl_fst_add_inr_snd_eq]
          _ = TrivSqZeroExt.inl r.fst * TrivSqZeroExt.inr v +
                TrivSqZeroExt.inr r.snd * TrivSqZeroExt.inr v := add_mul _ _ _
          _ = TrivSqZeroExt.inr (r.fst • v) := by
                rw [TrivSqZeroExt.inl_mul_inr, TrivSqZeroExt.inr_mul_inr, add_zero]
      rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) r.fst with hr0 | hr1
      · left; rw [hmul, hr0, zero_smul, TrivSqZeroExt.inr_zero]
      · right; rw [hmul, hr1, one_smul]
  have he12 : e1 + e2 = TrivSqZeroExt.inr (1, 1) := by
    dsimp only [e1, e2]
    rw [← TrivSqZeroExt.inr_add]
    rfl
  have hzero_of_one : ∀ (v : ZMod 2 × ZMod 2),
      χ (TrivSqZeroExt.inr v) = 1 → v = 0 := by
    intro v hv
    have hall : ∀ r : TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2),
        χ (r * TrivSqZeroExt.inr v) = 1 := fun r ↦ by
      rcases hmul_inr v r with h0 | h1
      · rw [h0, χ.map_zero_eq_one]
      · rw [h1, hv]
    have hz : (TrivSqZeroExt.inr (R := ZMod 2) v) = 0 :=
      hχ.eq_zero_of_forall_left_mul_eq_one hall
    exact congrArg TrivSqZeroExt.snd hz
  rcases hsq e1 (hadd (1, 0)) with h1 | hm1
  · have h0 := hzero_of_one (1, 0) h1
    simp at h0
  · rcases hsq e2 (hadd (0, 1)) with h2 | hm2
    · have h0 := hzero_of_one (0, 1) h2
      simp at h0
    · have h12 : χ (TrivSqZeroExt.inr (1, 1)) = 1 := by
        rw [← he12, χ.map_add_eq_mul, hm1, hm2]
        norm_num
      have h0 := hzero_of_one (1, 1) h12
      simp at h0

end Ring

end
