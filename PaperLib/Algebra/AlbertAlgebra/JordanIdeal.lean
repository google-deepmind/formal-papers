module

public import PaperLib.Algebra.NonAssociative.Alternative
public import PaperLib.Algebra.NonAssociative.Jordan.Basic
public import PaperLib.Algebra.NonAssociative.Jordan.Peirce
public import PaperLib.Algebra.NonAssociative.Jordan.SpinFactor
public import TauCeti.Algebra.AlbertAlgebra.Basic
public import TauCeti.Algebra.AlbertAlgebra.Compact

import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.AlbertAlgebra.Jordan
import TauCeti.Data.Fin.Basic

/-!
# Jordan Ideals, Simplicity, Centrality, and Real-Form Separation of Albert Algebras

Ideal classification, simplicity over fields, centrality, and real-form separation for
`27`-dimensional `3 × 3` Hermitian octonion Jordan algebras:

1. **Jordan ideals (`CommJordan`)**: over any semiring `R` and non-unital nonassociative
   `R`-algebra `J`, `CommJordan.IsJordanIdeal` characterizes `R`-submodules absorbing left
   multiplication by `J`, closed under `⊥`, `⊤`, joins/meets, arbitrary suprema/infima, and
   `CommJordan.quadOp`, bundled into the complete lattice `CommJordan.JordanIdeal R J`.
2. **Peirce extraction, ideal lattice, simplicity, and centrality**: over commutative rings with
   `Invertible (2 : R)`, Peirce operators extract diagonal and off-diagonal coordinates in
   `TauCeti.AlbertAlgebra R` and `TauCeti.CompactAlbertAlgebra R`, yielding
   `TauCeti.AlbertAlgebra.idealOrderIso : Ideal R ≃o CommJordan.JordanIdeal R (AlbertAlgebra R)`,
   simplicity of `AlbertAlgebra K` over fields and `CompactAlbertAlgebra K` over linearly ordered
   fields, proper ideals over `R × R`, and scalar characterizations of `nucleus` and `assocCenter`.
3. **Nilpotents and real-form separation**: `TauCeti.AlbertAlgebra.nilpotentWitness R` is nonzero
   of square zero over nontrivial rings, refuting `IsFormallyReal (AlbertAlgebra R)` and
   obstructing injective `AlbertAlgebra R →ₙ+* CompactAlbertAlgebra R` over ordered rings.

## Main declarations

- `CommJordan`: `IsJordanIdeal`, `isJordanIdeal_iff`, `JordanIdeal`
- `TauCeti.AlbertAlgebra`: `idealMap`, `idealComap`, `idealOrderIso`,
  `quadOp_diagIdempotent_apply`, `four_smul_diagIdempotent_mul_mul_eq_offDiagSingle`,
  `eq_bot_or_eq_top_of_isJordanIdeal`, `instIsSimpleOrderJordanIdeal`,
  `mem_nucleus_iff_exists_eq_smul_one`, `mem_assocCenter_iff_exists_eq_smul_one`,
  `nilpotentWitness`, `not_isFormallyReal`, `not_injective_nonUnitalRingHom_compactAlbertAlgebra`,
  `isEmpty_ringEquiv_compactAlbertAlgebra`
- `TauCeti.CompactAlbertAlgebra`: `quadOp_diagIdempotent_apply`,
  `four_smul_diagIdempotent_mul_mul_eq_offDiagSingle`, `eq_bot_or_eq_top_of_isJordanIdeal`,
  `instIsSimpleOrderJordanIdeal`, `mem_nucleus_iff_exists_eq_smul_one`,
  `mem_assocCenter_iff_exists_eq_smul_one`

## References

* A. L. Agore, G. Militaru, *Unified products for Jordan algebras. Applications*,
  arXiv:2107.04970 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Quaternion

namespace CommJordan

/-! ### 1. Jordan ideals and complete lattice structure -/

/-- A submodule `I` of a non-unital nonassociative `R`-algebra `J` is a *Jordan ideal* if it
absorbs left multiplication by arbitrary elements of `J`. -/
def IsJordanIdeal {R J : Type*} [Semiring R] [NonUnitalNonAssocSemiring J] [Module R J]
    (I : Submodule R J) : Prop :=
  ∀ (x : J) {y : J}, y ∈ I → x * y ∈ I

/-- Predicate definition of `CommJordan.IsJordanIdeal`. -/
theorem isJordanIdeal_def {R J : Type*} [Semiring R] [NonUnitalNonAssocSemiring J] [Module R J]
    (I : Submodule R J) : IsJordanIdeal I = ∀ (x : J) {y : J}, y ∈ I → x * y ∈ I := by rfl

/-- Characterization of `CommJordan.IsJordanIdeal` by left multiplication absorption. -/
@[grind =]
theorem isJordanIdeal_iff {R J : Type*} [Semiring R] [NonUnitalNonAssocSemiring J] [Module R J]
    {I : Submodule R J} : IsJordanIdeal I ↔ ∀ (x : J) {y : J}, y ∈ I → x * y ∈ I := Iff.rfl

section JordanIdealClosure

variable {R J : Type*} [Semiring R] [NonUnitalNonAssocSemiring J] [Module R J]

/-- Left multiplication absorption for a Jordan ideal. -/
theorem IsJordanIdeal.mul_mem_left {I : Submodule R J} (hI : IsJordanIdeal I) (x : J) {y : J}
    (hy : y ∈ I) : x * y ∈ I := hI x hy

/-- The zero submodule `⊥` is a Jordan ideal. -/
theorem isJordanIdeal_bot : IsJordanIdeal (⊥ : Submodule R J) := by simp [isJordanIdeal_iff]

/-- The improper submodule `⊤` is a Jordan ideal. -/
theorem isJordanIdeal_top : IsJordanIdeal (⊤ : Submodule R J) := by simp [isJordanIdeal_iff]

/-- Binary supremum of two Jordan ideals is a Jordan ideal. -/
theorem IsJordanIdeal.sup {I K : Submodule R J} (hI : IsJordanIdeal I) (hK : IsJordanIdeal K) :
    IsJordanIdeal (I ⊔ K) := fun x _ hy ↦ by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hy
  exact mul_add x u v ▸ Submodule.add_mem_sup (hI x hu) (hK x hv)

/-- Binary infimum of two Jordan ideals is a Jordan ideal. -/
theorem IsJordanIdeal.inf {I K : Submodule R J} (hI : IsJordanIdeal I) (hK : IsJordanIdeal K) :
    IsJordanIdeal (I ⊓ K) := fun x _ hy ↦ ⟨hI x hy.1, hK x hy.2⟩

/-- Indexed supremum of Jordan ideals is a Jordan ideal. -/
theorem isJordanIdeal_iSup {ι : Sort*} {f : ι → Submodule R J}
    (hf : ∀ i, IsJordanIdeal (f i)) : IsJordanIdeal (⨆ i, f i) := fun x _ hy ↦
  Submodule.iSup_induction f (motive := fun z ↦ x * z ∈ ⨆ i, f i) hy
    (fun i _ hz ↦ Submodule.mem_iSup_of_mem i (hf i x hz))
    (by rw [mul_zero]; exact zero_mem _)
    (fun _ _ hu hv ↦ by rw [mul_add]; exact add_mem hu hv)

/-- Arbitrary set supremum of Jordan ideals is a Jordan ideal. -/
theorem isJordanIdeal_sSup {S : Set (Submodule R J)} (hS : ∀ I ∈ S, IsJordanIdeal I) :
    IsJordanIdeal (sSup S) :=
  sSup_eq_iSup' S ▸ isJordanIdeal_iSup fun I ↦ hS I.val I.property

/-- Arbitrary set infimum of Jordan ideals is a Jordan ideal. -/
theorem isJordanIdeal_sInf {S : Set (Submodule R J)} (hS : ∀ I ∈ S, IsJordanIdeal I) :
    IsJordanIdeal (sInf S) := fun x _ hy ↦
  Submodule.mem_sInf.mpr fun I hI ↦ hS I hI x (Submodule.mem_sInf.mp hy I hI)

/-- Indexed infimum of Jordan ideals is a Jordan ideal. -/
theorem isJordanIdeal_iInf {ι : Sort*} {f : ι → Submodule R J}
    (hf : ∀ i, IsJordanIdeal (f i)) : IsJordanIdeal (⨅ i, f i) :=
  isJordanIdeal_sInf (by rintro _ ⟨i, rfl⟩; exact hf i)

end JordanIdealClosure

/-- Right multiplication absorption for a Jordan ideal in a commutative nonassociative semiring. -/
theorem IsJordanIdeal.mul_mem_right {R J : Type*} [Semiring R] [NonUnitalNonAssocCommSemiring J]
    [Module R J] {I : Submodule R J} (hI : IsJordanIdeal I) {x : J} (hx : x ∈ I) (y : J) :
    x * y ∈ I :=
  mul_comm x y ▸ hI y hx

/-- A Jordan ideal in a commutative nonassociative algebra is stable under `CommJordan.quadOp`. -/
theorem IsJordanIdeal.quadOp_mem {R J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J]
    [Module R J] [SMulCommClass R J J] {I : Submodule R J} (hI : IsJordanIdeal I) (x : J) {y : J}
    (hy : y ∈ I) : quadOp R x y ∈ I := by
  rw [quadOp_apply]
  exact I.sub_mem (I.smul_mem 2 (hI x (hI x hy))) (hI (x * x) hy)

/-- Bundled complete lattice of Jordan ideals `{I : Submodule R J // IsJordanIdeal I}` of a
non-unital nonassociative `R`-algebra `J`. -/
@[expose]
def JordanIdeal (R J : Type*) [Semiring R] [NonUnitalNonAssocSemiring J] [Module R J] : Type _ :=
  { I : Submodule R J // IsJordanIdeal I }

namespace JordanIdeal

section Lattice

variable {R J : Type*} [Semiring R] [NonUnitalNonAssocSemiring J] [Module R J]

/-- Underlying-set membership on `CommJordan.JordanIdeal R J`. -/
instance instSetLike : SetLike (JordanIdeal R J) J where
  coe I := I.val
  coe_injective _ _ h := Subtype.ext (SetLike.coe_injective h)

/-- Additive submonoid membership class on `CommJordan.JordanIdeal R J`. -/
instance instAddSubmonoidClass : AddSubmonoidClass (JordanIdeal R J) J where
  add_mem {I} := I.val.add_mem
  zero_mem I := I.val.zero_mem

/-- Scalar-multiplication membership class on `CommJordan.JordanIdeal R J`. -/
instance instSMulMemClass : SMulMemClass (JordanIdeal R J) R J where
  smul_mem {I} r _ hx := I.val.smul_mem r hx

/-- Two Jordan ideals are equal if and only if they contain the same elements. -/
@[ext] theorem ext {I K : JordanIdeal R J} (h : ∀ x : J, x ∈ I ↔ x ∈ K) : I = K := SetLike.ext h

/-- The underlying `R`-submodule of a bundled `JordanIdeal` satisfies `IsJordanIdeal`. -/
theorem isJordanIdeal (I : JordanIdeal R J) : IsJordanIdeal I.val := I.property

/-- Left multiplication absorption for a bundled `JordanIdeal`. -/
theorem mul_mem_left (I : JordanIdeal R J) (x : J) {y : J} (hy : y ∈ I) : x * y ∈ I :=
    I.property x hy

/-- Inclusion partial order on `CommJordan.JordanIdeal R J`. -/
instance instPartialOrder : PartialOrder (JordanIdeal R J) :=
  PartialOrder.ofSetLike (JordanIdeal R J)

/-- Zero ideal `⊥` in `CommJordan.JordanIdeal R J`. -/
instance instBot : Bot (JordanIdeal R J) := ⟨⟨⊥, isJordanIdeal_bot⟩⟩

/-- Improper ideal `⊤` in `CommJordan.JordanIdeal R J`. -/
instance instTop : Top (JordanIdeal R J) := ⟨⟨⊤, isJordanIdeal_top⟩⟩

/-- Default inhabited instance `⊥` on `CommJordan.JordanIdeal R J`. -/
instance instInhabited : Inhabited (JordanIdeal R J) := ⟨⊥⟩

/-- Binary join `I ⊔ K` of two Jordan ideals. -/
instance instMax : Max (JordanIdeal R J) := ⟨fun I K ↦ ⟨I.val ⊔ K.val, I.property.sup K.property⟩⟩

/-- Binary meet `I ⊓ K` of two Jordan ideals. -/
instance instMin : Min (JordanIdeal R J) := ⟨fun I K ↦ ⟨I.val ⊓ K.val, I.property.inf K.property⟩⟩

/-- Arbitrary supremum `sSup S` of a set of Jordan ideals. -/
instance instSupSet : SupSet (JordanIdeal R J) :=
  ⟨fun S ↦ ⟨⨆ I ∈ S, I.val, isJordanIdeal_iSup fun I ↦ isJordanIdeal_iSup fun _ ↦ I.property⟩⟩

/-- Arbitrary infimum `sInf S` of a set of Jordan ideals. -/
instance instInfSet : InfSet (JordanIdeal R J) :=
  ⟨fun S ↦ ⟨⨅ I ∈ S, I.val, isJordanIdeal_iInf fun I ↦ isJordanIdeal_iInf fun _ ↦ I.property⟩⟩

/-- Membership in the underlying `R`-submodule coincides with membership in `I`. -/
@[simp, grind =] theorem mem_val {I : JordanIdeal R J} {x : J} : x ∈ I.val ↔ x ∈ I := Iff.rfl

/-- Underlying submodule of the zero Jordan ideal `⊥`. -/
@[simp, grind =] theorem val_bot : (⊥ : JordanIdeal R J).val = ⊥ := rfl

/-- Underlying submodule of the improper Jordan ideal `⊤`. -/
@[simp, grind =] theorem val_top : (⊤ : JordanIdeal R J).val = ⊤ := rfl

/-- Underlying submodule of the binary join `I ⊔ K` of two Jordan ideals. -/
@[simp, grind =] theorem val_sup (I K : JordanIdeal R J) : (I ⊔ K).val = I.val ⊔ K.val := rfl

/-- Underlying submodule of the binary meet `I ⊓ K` of two Jordan ideals. -/
@[simp, grind =] theorem val_inf (I K : JordanIdeal R J) : (I ⊓ K).val = I.val ⊓ K.val := rfl

/-- Underlying submodule of the supremum `sSup S` of a set of Jordan ideals. -/
@[simp, grind =] theorem val_sSup (S : Set (JordanIdeal R J)) : (sSup S).val = ⨆ I ∈ S, I.val := rfl

/-- Underlying submodule of the infimum `sInf S` of a set of Jordan ideals. -/
@[simp, grind =] theorem val_sInf (S : Set (JordanIdeal R J)) : (sInf S).val = ⨅ I ∈ S, I.val := rfl

/-- Order comparison on `JordanIdeal R J` agrees with inclusion of underlying submodules. -/
@[simp, grind =] theorem val_le_val {I K : JordanIdeal R J} : I.val ≤ K.val ↔ I ≤ K := Iff.rfl

/-- Two Jordan ideals are equal if and only if their underlying submodules are equal. -/
@[simp, grind =] theorem val_inj {I K : JordanIdeal R J} : I.val = K.val ↔ I = K := Subtype.coe_inj

/-- Bounded order structure on `CommJordan.JordanIdeal R J`. -/
instance instBoundedOrder : BoundedOrder (JordanIdeal R J) :=
  BoundedOrder.lift Subtype.val (fun _ _ ↦ id) val_top val_bot

/-- Complete lattice structure on `CommJordan.JordanIdeal R J`. -/
instance instCompleteLattice : CompleteLattice (JordanIdeal R J) :=
  Subtype.coe_injective.completeLattice Subtype.val .rfl .rfl val_sup val_inf
    val_sSup val_sInf val_top val_bot

/-- Underlying submodule of an indexed supremum `⨆ i, f i` of Jordan ideals. -/
@[simp, grind =] theorem val_iSup {ι : Sort*} (f : ι → JordanIdeal R J) :
    (⨆ i, f i).val = ⨆ i, (f i).val := by
  change (sSup (Set.range f)).val = ⨆ i, (f i).val; rw [val_sSup, iSup_range]

/-- Underlying submodule of an indexed infimum `⨅ i, f i` of Jordan ideals. -/
@[simp, grind =] theorem val_iInf {ι : Sort*} (f : ι → JordanIdeal R J) :
    (⨅ i, f i).val = ⨅ i, (f i).val := by
  change (sInf (Set.range f)).val = ⨅ i, (f i).val; rw [val_sInf, iInf_range]

/-- The zero Jordan ideal `⊥` contains only `0`. -/
@[simp] theorem mem_bot {x : J} : x ∈ (⊥ : JordanIdeal R J) ↔ x = 0 := Submodule.mem_bot R

/-- Every element belongs to the improper Jordan ideal `⊤`. -/
@[simp] theorem mem_top (x : J) : x ∈ (⊤ : JordanIdeal R J) := Submodule.mem_top

end Lattice

/-- Right multiplication absorption for a bundled `JordanIdeal` in a commutative algebra. -/
theorem mul_mem_right {R J : Type*} [Semiring R] [NonUnitalNonAssocCommSemiring J] [Module R J]
    (I : JordanIdeal R J) {x : J} (hx : x ∈ I) (y : J) : x * y ∈ I :=
  I.property.mul_mem_right hx y

/-- Stability of a bundled `JordanIdeal` under `CommJordan.quadOp`. -/
theorem quadOp_mem {R J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J] [Module R J]
    [SMulCommClass R J J] (I : JordanIdeal R J) (x : J) {y : J} (hy : y ∈ I) :
    quadOp R x y ∈ I :=
  I.property.quadOp_mem x hy

/-- Over a nontrivial unital algebra, `⊥ ≠ ⊤` in `CommJordan.JordanIdeal R J`. -/
instance instNontrivial {R J : Type*} [Semiring R] [NonAssocSemiring J] [Module R J]
    [Nontrivial J] : Nontrivial (JordanIdeal R J) :=
  ⟨⟨⊥, ⊤, fun h ↦ one_ne_zero (α := J) (mem_bot.mp (h ▸ mem_top 1))⟩⟩

end JordanIdeal

end CommJordan

/-! ### 2. Split Albert algebra: Peirce extraction, ideal lattice, simplicity, centrality, and
real-form separation -/

namespace TauCeti

private lemma four_mul_invOf_two_mul_invOf_two {R : Type*} [CommRing R] [Invertible (2 : R)] :
    (4 : R) * ⅟(2 : R) * ⅟(2 : R) = 1 := by
  rw [(by norm_num : (4 : R) = 2 * 2), mul_assoc (2 : R) 2, mul_invOf_self, mul_one, mul_invOf_self]

private lemma eq_zero_of_invOf_two_mul_smul_eq {R M : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup M] [Module R M] {u : M} (hu : (⅟(2 : R) * ⅟(2 : R)) • u = ⅟(2 : R) • u) :
    u = 0 := by
  have hmul4 := congrArg ((4 : R) • ·) hu
  have h4_inv : (4 : R) * (⅟(2 : R) * ⅟(2 : R)) = 1 := by
    rw [← mul_assoc, four_mul_invOf_two_mul_invOf_two]
  have h4_half : (4 : R) * ⅟(2 : R) = 2 := by
    rw [(by norm_num : (4 : R) = 2 * 2), mul_assoc, mul_invOf_self, mul_one]
  rw [smul_smul, h4_inv, one_smul, smul_smul, h4_half, two_smul] at hmul4
  linear_combination (norm := abel) -hmul4

private lemma eq_of_invOf_two_mul_add_eq {R : Type*} [CommRing R] [Invertible (2 : R)] {a b : R}
    (h : ⅟(2 : R) * (a + b) = a) : a = b := by
  have h2 := congrArg ((2 : R) * ·) h
  rw [← mul_assoc, mul_invOf_self, one_mul] at h2
  linear_combination -h2

namespace AlbertAlgebra

/-- Over any nontrivial type with zero, `TauCeti.AlbertAlgebra R` is nontrivial. -/
instance instNontrivial {R : Type*} [Zero R] [Nontrivial R] : Nontrivial (AlbertAlgebra R) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne R
  exact ⟨⟨⟨fun _ ↦ x, 0⟩, ⟨fun _ ↦ y, 0⟩,
    fun h ↦ hxy (congrFun (congrArg AlbertAlgebra.diag h) 0)⟩⟩

/-- Over any nontrivial commutative ring `R` with `Invertible (2 : R)`, the Jordan multiplication on
`TauCeti.AlbertAlgebra R` is non-degenerate (`1 * 1 = 1 ≠ 0`). -/
theorem exists_mul_ne_zero (R : Type*) [CommRing R] [Nontrivial R] [Invertible (2 : R)] :
    ∃ X Y : AlbertAlgebra R, X * Y ≠ 0 :=
  ⟨1, 1, by rw [mul_one]; exact one_ne_zero⟩

section OctonionIdealHelpers

open Matrix

variable {R : Type*} [CommRing R]

private abbrev OctonionMem (𝔞 : Ideal R) (z : Octonion R) : Prop :=
  z.a ∈ 𝔞 ∧ z.b ∈ 𝔞 ∧ (∀ k, z.v k ∈ 𝔞) ∧ ∀ k, z.w k ∈ 𝔞

private lemma octonion_decomp (z : Octonion R) :
    z = z.a • ⟨1, 0, 0, 0⟩ + z.b • ⟨0, 1, 0, 0⟩ +
      (∑ k : Fin 3, z.v k • ⟨0, 0, Pi.single k 1, 0⟩) +
      ∑ k : Fin 3, z.w k • ⟨0, 0, 0, Pi.single k 1⟩ := by
  refine Octonion.ext (by simp [Fin.sum_univ_three]) (by simp [Fin.sum_univ_three])
    (funext fun m ↦ ?_) (funext fun m ↦ ?_)
  · fin_cases m <;> simp [Fin.sum_univ_three]
  · fin_cases m <;> simp [Fin.sum_univ_three]

private lemma dotProduct_mem_ideal_right {𝔞 : Ideal R} (u w : Fin 3 → R) (hw : ∀ k, w k ∈ 𝔞) :
    u ⬝ᵥ w ∈ 𝔞 :=
  vec3_dotProduct u w ▸ 𝔞.add_mem (𝔞.add_mem (𝔞.mul_mem_left _ (hw 0)) (𝔞.mul_mem_left _ (hw 1)))
    (𝔞.mul_mem_left _ (hw 2))

private lemma dotProduct_mem_ideal_left {𝔞 : Ideal R} (u w : Fin 3 → R) (hu : ∀ k, u k ∈ 𝔞) :
    u ⬝ᵥ w ∈ 𝔞 :=
  vec3_dotProduct u w ▸ 𝔞.add_mem (𝔞.add_mem (𝔞.mul_mem_right _ (hu 0)) (𝔞.mul_mem_right _ (hu 1)))
    (𝔞.mul_mem_right _ (hu 2))

private lemma cross_mem_ideal_right {𝔞 : Ideal R} (u w : Fin 3 → R) (hw : ∀ k, w k ∈ 𝔞)
    (k : Fin 3) : (u ⨯₃ w) k ∈ 𝔞 := by
  fin_cases k <;> rw [cross_apply]
  · exact 𝔞.sub_mem (𝔞.mul_mem_left _ (hw 2)) (𝔞.mul_mem_left _ (hw 1))
  · exact 𝔞.sub_mem (𝔞.mul_mem_left _ (hw 0)) (𝔞.mul_mem_left _ (hw 2))
  · exact 𝔞.sub_mem (𝔞.mul_mem_left _ (hw 1)) (𝔞.mul_mem_left _ (hw 0))

private lemma polar_mem_ideal {𝔞 : Ideal R} {x y : Octonion R} (hy : OctonionMem 𝔞 y) :
    QuadraticMap.polar (Octonion.normQuadraticForm R) x y ∈ 𝔞 := by
  rw [Octonion.polar_normQuadraticForm]
  exact 𝔞.sub_mem (𝔞.sub_mem (𝔞.add_mem (𝔞.mul_mem_left x.a hy.2.1) (𝔞.mul_mem_right x.b hy.1))
    (dotProduct_mem_ideal_right x.v y.w hy.2.2.2)) (dotProduct_mem_ideal_left y.v x.w hy.2.2.1)

private lemma octonion_add_coords_mem_ideal {𝔞 : Ideal R} {x y : Octonion R}
    (hx : OctonionMem 𝔞 x) (hy : OctonionMem 𝔞 y) : OctonionMem 𝔞 (x + y) :=
  ⟨𝔞.add_mem hx.1 hy.1, 𝔞.add_mem hx.2.1 hy.2.1,
    fun k ↦ 𝔞.add_mem (hx.2.2.1 k) (hy.2.2.1 k), fun k ↦ 𝔞.add_mem (hx.2.2.2 k) (hy.2.2.2 k)⟩

private lemma octonion_smul_coords_mem_ideal {𝔞 : Ideal R} (r : R) {y : Octonion R}
    (hy : OctonionMem 𝔞 y) : OctonionMem 𝔞 (r • y) :=
  ⟨𝔞.mul_mem_left r hy.1, 𝔞.mul_mem_left r hy.2.1,
    fun k ↦ 𝔞.mul_mem_left r (hy.2.2.1 k), fun k ↦ 𝔞.mul_mem_left r (hy.2.2.2 k)⟩

private lemma octonion_smul_coords_mem_ideal_of_mem {𝔞 : Ideal R} {r : R} (hr : r ∈ 𝔞)
    (x : Octonion R) : OctonionMem 𝔞 (r • x) :=
  ⟨𝔞.mul_mem_right x.a hr, 𝔞.mul_mem_right x.b hr,
    fun k ↦ 𝔞.mul_mem_right (x.v k) hr, fun k ↦ 𝔞.mul_mem_right (x.w k) hr⟩

private lemma octonion_mul_coords_mem_ideal_right {𝔞 : Ideal R} (x : Octonion R) {y : Octonion R}
    (hy : OctonionMem 𝔞 y) : OctonionMem 𝔞 (x * y) := by
  refine ⟨Octonion.mul_a x y ▸ 𝔞.add_mem (𝔞.mul_mem_left _ hy.1)
      (dotProduct_mem_ideal_right _ _ hy.2.2.2),
    Octonion.mul_b x y ▸ 𝔞.add_mem (𝔞.mul_mem_left _ hy.2.1)
      (dotProduct_mem_ideal_right _ _ hy.2.2.1), fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [Octonion.mul_v, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul]
    exact 𝔞.sub_mem (𝔞.add_mem (𝔞.mul_mem_left _ (hy.2.2.1 k)) (𝔞.mul_mem_right _ hy.2.1))
      (cross_mem_ideal_right _ _ hy.2.2.2 k)
  · rw [Octonion.mul_w, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul]
    exact 𝔞.add_mem (𝔞.add_mem (𝔞.mul_mem_right _ hy.1) (𝔞.mul_mem_left _ (hy.2.2.2 k)))
      (cross_mem_ideal_right _ _ hy.2.2.1 k)

private lemma octonion_conj_coords_mem_ideal {𝔞 : Ideal R} {z : Octonion R}
    (hz : OctonionMem 𝔞 z) : OctonionMem 𝔞 (Octonion.conj z) :=
  ⟨by rw [Octonion.conj_a]; exact hz.2.1, by rw [Octonion.conj_b]; exact hz.1,
    fun k ↦ by rw [Octonion.conj_v, Pi.neg_apply]; exact 𝔞.neg_mem (hz.2.2.1 k),
    fun k ↦ by rw [Octonion.conj_w, Pi.neg_apply]; exact 𝔞.neg_mem (hz.2.2.2 k)⟩

private lemma octonion_mul_coords_mem_ideal_left {𝔞 : Ideal R} {x : Octonion R} (y : Octonion R)
    (hx : OctonionMem 𝔞 x) : OctonionMem 𝔞 (x * y) := by
  have h := octonion_conj_coords_mem_ideal
    (octonion_mul_coords_mem_ideal_right (Octonion.conj y) (octonion_conj_coords_mem_ideal hx))
  rwa [← Octonion.conj_mul, Octonion.conj_conj] at h

end OctonionIdealHelpers

section PeirceAndIdeals

open Matrix

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

/-- McCrimmon's quadratic operator `U_{E_i}` at the `i`-th diagonal idempotent extracts the `i`-th
diagonal coordinate of any Hermitian split-octonion matrix `X : AlbertAlgebra R`. -/
theorem quadOp_diagIdempotent_apply (i : Fin 3) (X : AlbertAlgebra R) :
    CommJordan.quadOp R (diagIdempotent R i) X = X.diag i • diagIdempotent R i := by
  have h2 : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self 2
  rw [CommJordan.quadOp_apply, diagIdempotent_mul_diagIdempotent,
    ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  refine AlbertAlgebra.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
  · fin_cases i <;> fin_cases k <;> simp [two_mul]
  · fin_cases i <;> fin_cases k <;> simp [smul_smul, ← mul_assoc, h2]

/-- Iterated Peirce multiplication by `E_{j + 1}` and `E_{j + 2}` isolates the `j`-th off-diagonal
octonion slot of `X : AlbertAlgebra R`. -/
theorem four_smul_diagIdempotent_mul_mul_eq_offDiagSingle (j : Fin 3) (X : AlbertAlgebra R) :
    (4 : R) • (diagIdempotent R (j + 1) * (diagIdempotent R (j + 2) * X)) =
      offDiagSingle j (X.offDiag j) := by
  refine AlbertAlgebra.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
  · fin_cases j <;> fin_cases k <;> simp
  · fin_cases j <;> fin_cases k <;> simp [smul_smul, ← mul_assoc, four_mul_invOf_two_mul_invOf_two]

/-- Coordinatewise scalar extension `𝔞 ↦ 𝔞 · H₃(𝕆)` mapping an ideal `𝔞 : Ideal R` to the Jordan
ideal of matrices in `AlbertAlgebra R` whose `27` scalar coordinates all lie in `𝔞`. -/
def idealMap (𝔞 : Ideal R) : CommJordan.JordanIdeal R (AlbertAlgebra R) :=
  ⟨{ carrier := { X : AlbertAlgebra R |
        (∀ i, X.diag i ∈ 𝔞) ∧
          ∀ j, (X.offDiag j).a ∈ 𝔞 ∧ (X.offDiag j).b ∈ 𝔞 ∧
            (∀ k, (X.offDiag j).v k ∈ 𝔞) ∧ ∀ k, (X.offDiag j).w k ∈ 𝔞 }
     add_mem' := fun hX hY ↦
       ⟨fun i ↦ 𝔞.add_mem (hX.1 i) (hY.1 i),
        fun j ↦ octonion_add_coords_mem_ideal (hX.2 j) (hY.2 j)⟩
     zero_mem' := ⟨fun _ ↦ 𝔞.zero_mem, fun _ ↦
       ⟨𝔞.zero_mem, 𝔞.zero_mem, fun _ ↦ 𝔞.zero_mem, fun _ ↦ 𝔞.zero_mem⟩⟩
     smul_mem' := fun r _ hX ↦
       ⟨fun i ↦ 𝔞.mul_mem_left r (hX.1 i), fun j ↦ octonion_smul_coords_mem_ideal r (hX.2 j)⟩ },
   fun X {Y} hY ↦ ⟨fun i ↦ by
     rw [mul_diag, Octonion.associated_normQuadraticForm_apply,
       Octonion.associated_normQuadraticForm_apply, Octonion.trace_mul_conj,
       Octonion.trace_mul_conj]
     exact 𝔞.add_mem (𝔞.add_mem (𝔞.mul_mem_left (X.diag i) (hY.1 i))
       (𝔞.mul_mem_left ⅟(2 : R) (polar_mem_ideal (hY.2 (i + 1)))))
       (𝔞.mul_mem_left ⅟(2 : R) (polar_mem_ideal (hY.2 (i + 2)))),
     fun i ↦ by
       rw [mul_offDiag]
       exact octonion_add_coords_mem_ideal
         (octonion_smul_coords_mem_ideal ⅟(2 : R)
           (octonion_add_coords_mem_ideal
             (octonion_smul_coords_mem_ideal (X.diag (i + 1) + X.diag (i + 2)) (hY.2 i))
             (octonion_smul_coords_mem_ideal_of_mem (𝔞.add_mem (hY.1 (i + 1)) (hY.1 (i + 2)))
               (X.offDiag i))))
         (octonion_conj_coords_mem_ideal
           (octonion_smul_coords_mem_ideal ⅟(2 : R)
             (octonion_add_coords_mem_ideal
               (octonion_mul_coords_mem_ideal_right (X.offDiag (i + 1)) (hY.2 (i + 2)))
               (octonion_mul_coords_mem_ideal_left (X.offDiag (i + 2)) (hY.2 (i + 1))))))⟩⟩

/-- Underlying set characterization of `TauCeti.AlbertAlgebra.idealMap`. -/
theorem idealMap_def (𝔞 : Ideal R) :
    (idealMap 𝔞 : Set (AlbertAlgebra R)) =
      { X : AlbertAlgebra R |
        (∀ i, X.diag i ∈ 𝔞) ∧
          ∀ j, (X.offDiag j).a ∈ 𝔞 ∧ (X.offDiag j).b ∈ 𝔞 ∧
            (∀ k, (X.offDiag j).v k ∈ 𝔞) ∧ ∀ k, (X.offDiag j).w k ∈ 𝔞 } := by rfl

/-- Membership in `TauCeti.AlbertAlgebra.idealMap 𝔞` holds iff all `27` coordinates lie in `𝔞`. -/
@[grind =]
theorem mem_idealMap_iff {𝔞 : Ideal R} {X : AlbertAlgebra R} :
    X ∈ idealMap 𝔞 ↔
      (∀ i, X.diag i ∈ 𝔞) ∧
        ∀ j, (X.offDiag j).a ∈ 𝔞 ∧ (X.offDiag j).b ∈ 𝔞 ∧
          (∀ k, (X.offDiag j).v k ∈ 𝔞) ∧ ∀ k, (X.offDiag j).w k ∈ 𝔞 := Iff.rfl

/-- Scalar contraction `I ↦ {r ∈ R | r • 1 ∈ I}` mapping a Jordan ideal of `AlbertAlgebra R` to an
ideal of `R`. -/
def idealComap (I : CommJordan.JordanIdeal R (AlbertAlgebra R)) : Ideal R where
  carrier := { r : R | r • (1 : AlbertAlgebra R) ∈ I }
  add_mem' {r s} hr hs := by
    change (r + s) • (1 : AlbertAlgebra R) ∈ I.val; rw [add_smul]; exact I.val.add_mem hr hs
  zero_mem' := by change (0 : R) •
      (1 : AlbertAlgebra R) ∈ I.val; rw [zero_smul]; exact I.val.zero_mem
  smul_mem' r {s} hs := by
    change (r • s) • (1 : AlbertAlgebra R) ∈ I.val
    rw [smul_eq_mul, mul_smul]; exact I.val.smul_mem r hs

/-- Underlying set characterization of `TauCeti.AlbertAlgebra.idealComap`. -/
theorem idealComap_def (I : CommJordan.JordanIdeal R (AlbertAlgebra R)) :
    (idealComap I : Set R) = { r : R | r • (1 : AlbertAlgebra R) ∈ I } := by rfl

/-- Membership in `TauCeti.AlbertAlgebra.idealComap I` holds iff `r • 1 ∈ I`. -/
@[simp, grind =]
theorem mem_idealComap_iff {I : CommJordan.JordanIdeal R (AlbertAlgebra R)} {r : R} :
    r ∈ idealComap I ↔ r • (1 : AlbertAlgebra R) ∈ I := Iff.rfl

private lemma smul_diagIdempotent_step {I : CommJordan.JordanIdeal R (AlbertAlgebra R)}
    (r : R) (m : Fin 3) (hm : r • diagIdempotent R m ∈ I.val) :
    r • diagIdempotent R (m + 1) ∈ I.val := by
  have hm_ne : m ≠ m + 2 := by fin_cases m <;> decide
  have h1 : QuadraticMap.associated (Octonion.normQuadraticForm R) (1 : Octonion R) 1 = 1 := by
    rw [QuadraticMap.associated_eq_self_apply, Octonion.normQuadraticForm_apply, Octonion.norm_one]
  have h2r : (2 : R) * r * ⅟(2 : R) = r := by rw [mul_right_comm, mul_invOf_self, one_mul]
  have hprod : (2 : R) • (offDiagSingle (m + 2) 1 *
      ((r • diagIdempotent R m) * offDiagSingle (m + 2) 1)) =
      r • diagIdempotent R m + r • diagIdempotent R (m + 1) := by
    rw [smul_mul_assoc, diagIdempotent_mul_offDiagSingle,
      ite_eq_right_iff.mpr fun h ↦ (hm_ne h).elim, mul_smul_comm, mul_smul_comm, smul_smul,
      smul_smul, h2r, offDiagSingle_mul_offDiagSingle, h1, one_smul, add_two_add_one_fin_three,
      add_two_add_two_fin_three, smul_add]
  have hsum_mem : r • diagIdempotent R m + r • diagIdempotent R (m + 1) ∈ I.val := by
    rw [← hprod]
    exact I.val.smul_mem 2 (I.property (offDiagSingle (m + 2) 1)
      (mul_comm (r • diagIdempotent R m) _ ▸ I.property (offDiagSingle (m + 2) 1) hm))
  simpa only [add_sub_cancel_left] using I.val.sub_mem hsum_mem hm

private lemma smul_one_mem_of_diag_mem {I : CommJordan.JordanIdeal R (AlbertAlgebra R)}
    {X : AlbertAlgebra R} (hX : X ∈ I) (i : Fin 3) : X.diag i • (1 : AlbertAlgebra R) ∈ I := by
  have hi : X.diag i • diagIdempotent R i ∈ I.val :=
    quadOp_diagIdempotent_apply i X ▸ I.property.quadOp_mem (diagIdempotent R i) hX
  have hi1 := smul_diagIdempotent_step (X.diag i) i hi
  have hi2 : X.diag i • diagIdempotent R (i + 2) ∈ I.val :=
    add_one_add_one_fin_three i ▸ smul_diagIdempotent_step (X.diag i) (i + 1) hi1
  have hsum : ∑ m : Fin 3, X.diag i • diagIdempotent R m ∈ I.val := by
    rw [sum_fin_three_rotate _ i]; exact I.val.add_mem (I.val.add_mem hi hi1) hi2
  rwa [← Finset.smul_sum, sum_diagIdempotent] at hsum

private lemma polar_mem_idealComap_of_mem {I : CommJordan.JordanIdeal R (AlbertAlgebra R)}
    {X : AlbertAlgebra R} (hX : X ∈ I) (j : Fin 3) (y : Octonion R) :
    QuadraticMap.polar (Octonion.normQuadraticForm R) (X.offDiag j) y ∈ idealComap I := by
  have hslot : offDiagSingle j (X.offDiag j) ∈ I.val :=
    four_smul_diagIdempotent_mul_mul_eq_offDiagSingle j X ▸
      I.val.smul_mem 4 (I.property (diagIdempotent R (j + 1)) (I.property (diagIdempotent R (j +
          2)) hX))
  have hprod : (2 : R) • (offDiagSingle j y * offDiagSingle j (X.offDiag j)) ∈ I.val :=
    I.val.smul_mem 2 (I.property (offDiagSingle j y) hslot)
  have htwo_assoc : (2 : R) *
      QuadraticMap.associated (Octonion.normQuadraticForm R) y (X.offDiag j) =
      QuadraticMap.polar (Octonion.normQuadraticForm R) (X.offDiag j) y := by
    rw [Octonion.associated_normQuadraticForm_apply, Octonion.trace_mul_conj, ← mul_assoc,
      mul_invOf_self, one_mul, QuadraticMap.polar_comm]
  rw [offDiagSingle_mul_offDiagSingle, smul_smul, htwo_assoc] at hprod
  have hd : (QuadraticMap.polar (Octonion.normQuadraticForm R) (X.offDiag j) y •
      (diagIdempotent R (j + 1) + diagIdempotent R (j + 2))).diag (j + 1) =
      QuadraticMap.polar (Octonion.normQuadraticForm R) (X.offDiag j) y := by
    fin_cases j <;> simp
  exact hd ▸ smul_one_mem_of_diag_mem hprod (j + 1)

/-- Every Jordan ideal of `AlbertAlgebra R` equals the scalar extension of its contraction. -/
@[simp]
theorem idealMap_idealComap (I : CommJordan.JordanIdeal R (AlbertAlgebra R)) :
    idealMap (idealComap I) = I := by
  ext X
  refine ⟨fun hX ↦ ?_, fun hX ↦
    ⟨fun i ↦ smul_one_mem_of_diag_mem hX i, fun j ↦ ⟨?_, ?_, fun k ↦ ?_, fun k ↦ ?_⟩⟩⟩
  · change X ∈ I.val
    rw [eq_sum_smul_diagIdempotent_add_sum_offDiagSingle X]
    refine I.val.add_mem (I.val.sum_mem fun i _ ↦ ?_) (I.val.sum_mem fun j _ ↦ ?_)
    · have hmul := I.property (diagIdempotent R i) (hX.1 i)
      rwa [mul_smul_comm, mul_one] at hmul
    · have hslot_smul : ∀ (r : R) (y : Octonion R), r ∈ idealComap I →
          offDiagSingle j (r • y) ∈ I.val := fun r y hr ↦ by
        rw [offDiagSingle_smul]
        have hmul := I.property (offDiagSingle j y) hr
        rwa [mul_smul_comm, mul_one] at hmul
      rw [octonion_decomp (X.offDiag j), offDiagSingle_add, offDiagSingle_add, offDiagSingle_add]
      refine I.val.add_mem (I.val.add_mem (I.val.add_mem (hslot_smul _ _ (hX.2 j).1)
        (hslot_smul _ _ (hX.2 j).2.1)) ?_) ?_
      · rw [Fin.sum_univ_three, offDiagSingle_add, offDiagSingle_add]
        exact I.val.add_mem (I.val.add_mem (hslot_smul _ _ ((hX.2 j).2.2.1 0))
          (hslot_smul _ _ ((hX.2 j).2.2.1 1))) (hslot_smul _ _ ((hX.2 j).2.2.1 2))
      · rw [Fin.sum_univ_three, offDiagSingle_add, offDiagSingle_add]
        exact I.val.add_mem (I.val.add_mem (hslot_smul _ _ ((hX.2 j).2.2.2 0))
          (hslot_smul _ _ ((hX.2 j).2.2.2 1))) (hslot_smul _ _ ((hX.2 j).2.2.2 2))
  · have h := polar_mem_idealComap_of_mem hX j ⟨0, 1, 0, 0⟩
    rwa [Octonion.polar_normQuadraticForm, mul_one, zero_mul, add_zero, zero_dotProduct,
      dotProduct_zero, sub_zero, sub_zero] at h
  · have h := polar_mem_idealComap_of_mem hX j ⟨1, 0, 0, 0⟩
    rwa [Octonion.polar_normQuadraticForm, mul_zero, one_mul, zero_add, zero_dotProduct,
      dotProduct_zero, sub_zero, sub_zero] at h
  · simpa [Octonion.polar_normQuadraticForm] using
      polar_mem_idealComap_of_mem hX j ⟨0, 0, 0, -Pi.single k 1⟩
  · simpa [Octonion.polar_normQuadraticForm] using
      polar_mem_idealComap_of_mem hX j ⟨0, 0, -Pi.single k 1, 0⟩

/-- Scalar contraction of `idealMap 𝔞` recovers the base ideal `𝔞`. -/
@[simp]
theorem idealComap_idealMap (𝔞 : Ideal R) : idealComap (idealMap 𝔞) = 𝔞 := by
  ext r
  exact ⟨fun hr ↦ by simpa using hr.1 0, fun hr ↦ ⟨fun _ ↦ by simpa using hr,
    fun _ ↦ ⟨by simp, by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩⟩⟩

/-- **Complete Jordan ideal classification for `TauCeti.AlbertAlgebra R`**: over any commutative
ring `R` in which `2` is invertible, scalar extension `idealMap` and scalar contraction
`idealComap` form an order isomorphism between `Ideal R` and
`CommJordan.JordanIdeal R (AlbertAlgebra R)`. -/
def idealOrderIso : Ideal R ≃o CommJordan.JordanIdeal R (AlbertAlgebra R) where
  toFun := idealMap
  invFun := idealComap
  left_inv := idealComap_idealMap
  right_inv := idealMap_idealComap
  map_rel_iff' {𝔞 𝔟} :=
    ⟨fun h r hr ↦ by
      have hr' : r • (1 : AlbertAlgebra R) ∈ idealMap 𝔞 := by
        rwa [← mem_idealComap_iff, idealComap_idealMap]
      simpa using (h hr').1 0,
     fun h _ hX ↦ ⟨fun i ↦ h (hX.1 i), fun j ↦
       ⟨h (hX.2 j).1, h (hX.2 j).2.1,
        fun k ↦ h ((hX.2 j).2.2.1 k), fun k ↦ h ((hX.2 j).2.2.2 k)⟩⟩⟩

/-- Forward evaluation of `TauCeti.AlbertAlgebra.idealOrderIso`. -/
@[simp] theorem idealOrderIso_apply (𝔞 : Ideal R) : idealOrderIso 𝔞 = idealMap 𝔞 := by rfl

/-- Inverse evaluation of `TauCeti.AlbertAlgebra.idealOrderIso`. -/
@[simp] theorem idealOrderIso_symm_apply (I : CommJordan.JordanIdeal R (AlbertAlgebra R)) :
    idealOrderIso.symm I = idealComap I := by rfl

/-- Scalar extension `idealMap` sends `⊥` to `⊥`. -/
@[simp] theorem idealMap_bot : idealMap (⊥ : Ideal R) = ⊥ := idealOrderIso.map_bot

/-- Scalar extension `idealMap` sends `⊤` to `⊤`. -/
@[simp] theorem idealMap_top : idealMap (⊤ : Ideal R) = ⊤ := idealOrderIso.map_top

end PeirceAndIdeals

/-- **Simplicity of the split Albert algebra over fields**: over any field `K` with
`Invertible (2 : K)`, every Jordan ideal `I : Submodule K (AlbertAlgebra K)` satisfies
`I = ⊥ ∨ I = ⊤`. -/
theorem eq_bot_or_eq_top_of_isJordanIdeal {K : Type*} [Field K] [Invertible (2 : K)]
    {I : Submodule K (AlbertAlgebra K)} (hI : CommJordan.IsJordanIdeal I) :
    I = ⊥ ∨ I = ⊤ := by
  let J_I : CommJordan.JordanIdeal K (AlbertAlgebra K) := ⟨I, hI⟩
  rcases Ideal.eq_bot_or_top (idealComap J_I) with hbot | htop
  · have h := congrArg Subtype.val (idealMap_idealComap J_I)
    rw [hbot, idealMap_bot, CommJordan.JordanIdeal.val_bot] at h
    exact Or.inl h.symm
  · have h := congrArg Subtype.val (idealMap_idealComap J_I)
    rw [htop, idealMap_top, CommJordan.JordanIdeal.val_top] at h
    exact Or.inr h.symm

/-- Over any field `K` with `Invertible (2 : K)`, the lattice of Jordan ideals of
`AlbertAlgebra K` is a simple order (`⊥ ≠ ⊤` and every Jordan ideal is `⊥` or `⊤`). -/
instance instIsSimpleOrderJordanIdeal (K : Type*) [Field K] [Invertible (2 : K)] :
    IsSimpleOrder (CommJordan.JordanIdeal K (AlbertAlgebra K)) where
  eq_bot_or_eq_top I := (eq_bot_or_eq_top_of_isJordanIdeal I.property).imp
    CommJordan.JordanIdeal.val_inj.mp CommJordan.JordanIdeal.val_inj.mp

/-- Invertibility of `2` in a product semiring `R × S` when `2` is invertible in each factor. -/
scoped instance instInvertibleTwoProd {R S : Type*} [Semiring R] [Semiring S] [Invertible (2 : R)]
    [Invertible (2 : S)] : Invertible (2 : R × S) where
  invOf := (⅟(2 : R), ⅟(2 : S))
  invOf_mul_self := by ext <;> simp
  mul_invOf_self := by ext <;> simp

/-- Non-vacuity witness over a non-field product ring: for any nontrivial commutative ring `R`
with `Invertible (2 : R)` (e.g. `R = ℚ`), `AlbertAlgebra (R × R)` possesses a proper nontrivial
Jordan ideal strictly between `⊥` and `⊤`. -/
theorem exists_ne_bot_and_ne_top_jordanIdeal_prod (R : Type*) [CommRing R] [Nontrivial R]
    [Invertible (2 : R)] :
    ∃ I : CommJordan.JordanIdeal (R × R) (AlbertAlgebra (R × R)), I ≠ ⊥ ∧ I ≠ ⊤ := by
  let 𝔞 : Ideal (R × R) := Ideal.span {(1, 0)}
  have h𝔞_bot : 𝔞 ≠ ⊥ := fun h ↦ by
    have hmem : ((1 : R), (0 : R)) ∈ (⊥ : Ideal (R × R)) := h ▸ Ideal.mem_span_singleton_self _
    exact one_ne_zero (congrArg Prod.fst (Ideal.mem_bot.mp hmem))
  have h𝔞_top : 𝔞 ≠ ⊤ := fun h ↦ by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (h ▸ Submodule.mem_top : ((0 : R), (1 : R)) ∈ 𝔞)
    have h2 := congrArg Prod.snd hc
    simp only [Prod.snd_mul, zero_mul] at h2
    exact one_ne_zero h2
  exact ⟨idealOrderIso 𝔞,
    fun h ↦ h𝔞_bot (idealOrderIso.injective (h.trans idealOrderIso.map_bot.symm)),
    fun h ↦ h𝔞_top (idealOrderIso.injective (h.trans idealOrderIso.map_top.symm))⟩

/-- Negative witness for `CommJordan.IsJordanIdeal`: over any nontrivial commutative ring `R` with
`Invertible (2 : R)`, the scalar line `Submodule.span R {(1 : AlbertAlgebra R)}` is an
`R`-submodule that is not a Jordan ideal. -/
theorem exists_not_isJordanIdeal (R : Type*) [CommRing R] [Nontrivial R] [Invertible (2 : R)] :
    ∃ I : Submodule R (AlbertAlgebra R), ¬ CommJordan.IsJordanIdeal I := by
  refine ⟨Submodule.span R {(1 : AlbertAlgebra R)}, fun hI ↦ ?_⟩
  have hmem : diagIdempotent R 0 * (1 : AlbertAlgebra R) ∈
      Submodule.span R {(1 : AlbertAlgebra R)} :=
    hI (diagIdempotent R 0) (Submodule.mem_span_singleton_self _)
  rw [mul_one, Submodule.mem_span_singleton] at hmem
  obtain ⟨r, hr⟩ := hmem
  have h0 := congrArg (fun X : AlbertAlgebra R ↦ X.diag 0) hr
  have h1 := congrArg (fun X : AlbertAlgebra R ↦ X.diag 1) hr
  simp only [smul_diag, one_diag, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
    diagIdempotent_diag, Pi.single_eq_same] at h0
  have h10 : (diagIdempotent R 0).diag 1 = 0 := by simp
  simp only [smul_diag, one_diag, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, h10] at h1
  exact one_ne_zero (h0.symm.trans h1)

section Centrality

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

/-- **Nucleus of the split Albert algebra**: over any commutative ring `R` in which `2` is
invertible, an element `X : AlbertAlgebra R` belongs to `NonAssocRing.nucleus (AlbertAlgebra R)` if
and only if `X` is a scalar multiple `r • 1` of the identity matrix. -/
theorem mem_nucleus_iff_exists_eq_smul_one {X : AlbertAlgebra R} :
    X ∈ NonAssocRing.nucleus (AlbertAlgebra R) ↔ ∃ r : R, X = r • 1 := by
  refine ⟨fun hX ↦ ?_,
    fun ⟨r, hr⟩ ↦ hr ▸ NonAssocRing.smul_mem_nucleus r NonAssocRing.one_mem_nucleus⟩
  have hl := NonAssocRing.mem_leftNucleus_iff_mul_assoc.mp (NonAssocRing.nucleus_le_leftNucleus hX)
  have hoff : ∀ j : Fin 3, X.offDiag j = 0 := fun j ↦ by
    have hj := congrArg (fun Z : AlbertAlgebra R ↦ Z.offDiag j)
      (hl (diagIdempotent R (j + 1)) (diagIdempotent R (j + 1)))
    have hj1 : (X * diagIdempotent R (j + 1) * diagIdempotent R (j + 1)).offDiag j =
        (⅟(2 : R) * ⅟(2 : R)) • X.offDiag j := by fin_cases j <;> simp [smul_smul]
    have hj2 : (X * (diagIdempotent R (j + 1) * diagIdempotent R (j + 1))).offDiag j =
        ⅟(2 : R) • X.offDiag j := by fin_cases j <;> simp
    exact eq_zero_of_invOf_two_mul_smul_eq (hj1 ▸ hj2 ▸ hj)
  have hstep : ∀ j : Fin 3, X.diag (j + 1) = X.diag (j + 2) := fun j ↦ by
    have h1 : QuadraticMap.associated (Octonion.normQuadraticForm R) (1 : Octonion R) 1 = 1 := by
      rw [QuadraticMap.associated_eq_self_apply, Octonion.normQuadraticForm_apply,
        Octonion.norm_one]
    have heq := congrArg (fun Z : AlbertAlgebra R ↦ Z.diag (j + 1))
      (hl (offDiagSingle j 1) (offDiagSingle j 1))
    have hL : (X * offDiagSingle j 1 * offDiagSingle j 1).diag (j + 1) =
        ⅟(2 : R) * (X.diag (j + 1) + X.diag (j + 2)) := by fin_cases j <;> simp [hoff, h1]
    have hR : (X * (offDiagSingle j 1 * offDiagSingle j 1)).diag (j + 1) = X.diag (j + 1) := by
      fin_cases j <;> simp [hoff, h1]
    exact eq_of_invOf_two_mul_add_eq (hL ▸ hR ▸ heq)
  have hd1 : X.diag 1 = X.diag 0 := (hstep 2).symm
  have hd2 : X.diag 2 = X.diag 0 := (hstep 0).symm.trans hd1
  refine ⟨X.diag 0, AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)⟩
  · fin_cases i <;> simp [hd1, hd2]
  · simp [hoff j]

/-- **Center of the split Albert algebra**: over any commutative ring `R` in which `2` is
invertible, `X ∈ NonAssocRing.assocCenter (AlbertAlgebra R)` if and only if `∃ r : R, X = r • 1`. -/
theorem mem_assocCenter_iff_exists_eq_smul_one {X : AlbertAlgebra R} :
    X ∈ NonAssocRing.assocCenter (AlbertAlgebra R) ↔ ∃ r : R, X = r • 1 := by
  rw [NonAssocRing.mem_assocCenter_iff, mem_nucleus_iff_exists_eq_smul_one]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun Y ↦ mul_comm X Y⟩⟩

end Centrality

/-- Explicit off-diagonal isotropic Zorn element `offDiagSingle 0 ⟨1, 0, 0, 0⟩` of
`TauCeti.AlbertAlgebra R`, whose octonion entry has norm `1 * 0 - 0 = 0`. -/
def nilpotentWitness (R : Type*) [Zero R] [One R] : AlbertAlgebra R :=
  offDiagSingle 0 ⟨1, 0, 0, 0⟩

/-- Definition of `TauCeti.AlbertAlgebra.nilpotentWitness`. -/
theorem nilpotentWitness_def (R : Type*) [Zero R] [One R] :
    nilpotentWitness R = offDiagSingle 0 ⟨1, 0, 0, 0⟩ := by rfl

/-- Diagonal coordinates of `TauCeti.AlbertAlgebra.nilpotentWitness R` vanish. -/
@[simp, grind =]
theorem nilpotentWitness_diag {R : Type*} [Zero R] [One R] : (nilpotentWitness R).diag = 0 := by
  rw [nilpotentWitness_def, offDiagSingle_diag]

/-- Off-diagonal coordinates of `TauCeti.AlbertAlgebra.nilpotentWitness R`. -/
@[simp, grind =]
theorem nilpotentWitness_offDiag {R : Type*} [Zero R] [One R] :
    (nilpotentWitness R).offDiag = Pi.single 0 ⟨1, 0, 0, 0⟩ := by
  rw [nilpotentWitness_def, offDiagSingle_offDiag]

/-- Over any nontrivial semiring `R`, `nilpotentWitness R` is nonzero. -/
theorem nilpotentWitness_ne_zero (R : Type*) [Semiring R] [Nontrivial R] :
    nilpotentWitness R ≠ 0 := fun h ↦ by
  have ha := congrArg (fun X : AlbertAlgebra R ↦ (X.offDiag 0).a) h
  simp only [nilpotentWitness_offDiag, Pi.single_eq_same, zero_offDiag, Pi.zero_apply,
    Octonion.zero_a] at ha
  exact one_ne_zero ha

/-- Over any commutative ring `R` with `Invertible (2 : R)`, the Jordan square of
`nilpotentWitness R` vanishes. -/
@[simp, grind =]
theorem nilpotentWitness_mul_self (R : Type*) [CommRing R] [Invertible (2 : R)] :
    nilpotentWitness R * nilpotentWitness R = 0 := by
  rw [nilpotentWitness_def, offDiagSingle_mul_offDiagSingle]
  have hnorm : QuadraticMap.associated (Octonion.normQuadraticForm R)
      (⟨1, 0, 0, 0⟩ : Octonion R) ⟨1, 0, 0, 0⟩ = 0 := by
    rw [QuadraticMap.associated_eq_self_apply, Octonion.normQuadraticForm_apply, Octonion.norm_def]
    simp
  rw [hnorm, zero_smul]

/-- **The split Albert algebra is never formally real**: over any nontrivial commutative ring `R`
with `Invertible (2 : R)`, `¬ IsFormallyReal (AlbertAlgebra R)`. -/
theorem not_isFormallyReal (R : Type*) [CommRing R] [Nontrivial R] [Invertible (2 : R)] :
    ¬ IsFormallyReal (AlbertAlgebra R) := fun hfr ↦
  hfr.not_isSumNonzeroSq_zero
    (nilpotentWitness_mul_self R ▸ IsSumNonzeroSq.sq (nilpotentWitness_ne_zero R))

/-- **Real-form separation**: over any strict linearly ordered commutative ring `R` with
`Invertible (2 : R)`, no non-unital ring homomorphism from `AlbertAlgebra R` into the formally real
`CompactAlbertAlgebra R` is injective. -/
theorem not_injective_nonUnitalRingHom_compactAlbertAlgebra {R : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [Invertible (2 : R)]
    (f : AlbertAlgebra R →ₙ+* CompactAlbertAlgebra R) : ¬ Function.Injective f := fun hf ↦ by
  have h0 : f (nilpotentWitness R) ≠ 0 := fun h ↦
    nilpotentWitness_ne_zero R (hf (by rw [h, map_zero]))
  have hsq : f (nilpotentWitness R) * f (nilpotentWitness R) = 0 := by
    rw [← map_mul, nilpotentWitness_mul_self, map_zero]
  exact IsFormallyReal.not_isSumNonzeroSq_zero (hsq ▸ IsSumNonzeroSq.sq h0)

/-- Over any strict linearly ordered commutative ring `R` with `Invertible (2 : R)`, the split
Albert algebra `AlbertAlgebra R` and the compact Albert algebra `CompactAlbertAlgebra R` are
non-isomorphic as rings. -/
theorem isEmpty_ringEquiv_compactAlbertAlgebra (R : Type*)
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [Invertible (2 : R)] :
    IsEmpty (AlbertAlgebra R ≃+* CompactAlbertAlgebra R) :=
  ⟨fun e ↦ not_injective_nonUnitalRingHom_compactAlbertAlgebra e.toRingHom.toNonUnitalRingHom
    e.injective⟩

end AlbertAlgebra

/-! ### 3. Compact Albert algebra: Peirce extraction, centrality, and simplicity -/

namespace CompactAlbertAlgebra

/-- Over any nontrivial commutative ring `R`, `TauCeti.CompactAlbertAlgebra R` is nontrivial. -/
instance instNontrivial {R : Type*} [CommRing R] [Nontrivial R] :
    Nontrivial (CompactAlbertAlgebra R) :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrFun (congrArg CompactAlbertAlgebra.diag h) 0)⟩⟩

/-- Over any nontrivial commutative ring `R` with `Invertible (2 : R)`, the Jordan multiplication on
`TauCeti.CompactAlbertAlgebra R` is non-degenerate (`1 * 1 = 1 ≠ 0`). -/
theorem exists_mul_ne_zero (R : Type*) [CommRing R] [Nontrivial R] [Invertible (2 : R)] :
    ∃ X Y : CompactAlbertAlgebra R, X * Y ≠ 0 :=
  ⟨1, 1, by rw [mul_one]; exact one_ne_zero⟩

section PeirceAndCentrality

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

/-- McCrimmon's quadratic operator `U_{E_i}` at the `i`-th diagonal idempotent extracts the `i`-th
diagonal coordinate of any Hermitian octonion matrix `X : CompactAlbertAlgebra R`. -/
theorem quadOp_diagIdempotent_apply (i : Fin 3) (X : CompactAlbertAlgebra R) :
    CommJordan.quadOp R (diagIdempotent R i) X = X.diag i • diagIdempotent R i := by
  have h2 : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self 2
  rw [CommJordan.quadOp_apply, diagIdempotent_mul_diagIdempotent,
    ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  refine CompactAlbertAlgebra.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
  · fin_cases i <;> fin_cases k <;> simp [two_mul]
  · fin_cases i <;> fin_cases k <;> simp [smul_smul, ← mul_assoc, h2]

/-- Iterated Peirce multiplication by `E_{j + 1}` and `E_{j + 2}` isolates the `j`-th off-diagonal
octonion slot of `X : CompactAlbertAlgebra R`. -/
theorem four_smul_diagIdempotent_mul_mul_eq_offDiagSingle (j : Fin 3)
    (X : CompactAlbertAlgebra R) :
    (4 : R) • (diagIdempotent R (j + 1) * (diagIdempotent R (j + 2) * X)) =
      offDiagSingle j (X.offDiag j) := by
  refine CompactAlbertAlgebra.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
  · fin_cases j <;> fin_cases k <;> simp
  · fin_cases j <;> fin_cases k <;> simp [smul_smul, ← mul_assoc, four_mul_invOf_two_mul_invOf_two]

/-- **Nucleus of the compact Albert algebra**: over any commutative ring `R` in which `2` is
invertible, `X ∈ NonAssocRing.nucleus (CompactAlbertAlgebra R)` if and only if
`∃ r : R, X = r • 1`. -/
theorem mem_nucleus_iff_exists_eq_smul_one {X : CompactAlbertAlgebra R} :
    X ∈ NonAssocRing.nucleus (CompactAlbertAlgebra R) ↔ ∃ r : R, X = r • 1 := by
  refine ⟨fun hX ↦ ?_,
    fun ⟨r, hr⟩ ↦ hr ▸ NonAssocRing.smul_mem_nucleus r NonAssocRing.one_mem_nucleus⟩
  have hl := NonAssocRing.mem_leftNucleus_iff_mul_assoc.mp (NonAssocRing.nucleus_le_leftNucleus hX)
  have hoff : ∀ j : Fin 3, X.offDiag j = 0 := fun j ↦ by
    have hj := congrArg (fun Z : CompactAlbertAlgebra R ↦ Z.offDiag j)
      (hl (diagIdempotent R (j + 1)) (diagIdempotent R (j + 1)))
    have hj1 : (X * diagIdempotent R (j + 1) * diagIdempotent R (j + 1)).offDiag j =
        (⅟(2 : R) * ⅟(2 : R)) • X.offDiag j := by fin_cases j <;> simp [smul_smul]
    have hj2 : (X * (diagIdempotent R (j + 1) * diagIdempotent R (j + 1))).offDiag j =
        ⅟(2 : R) • X.offDiag j := by fin_cases j <;> simp
    exact eq_zero_of_invOf_two_mul_smul_eq (hj1 ▸ hj2 ▸ hj)
  have hstep : ∀ j : Fin 3, X.diag (j + 1) = X.diag (j + 2) := fun j ↦ by
    have heq := congrArg (fun Z : CompactAlbertAlgebra R ↦ Z.diag (j + 1))
      (hl (offDiagSingle j 1) (offDiagSingle j 1))
    have h2_inv : ∀ s : R, ⅟(2 : R) * (⅟(2 : R) * (s * 2)) = ⅟(2 : R) * s := fun s ↦ by
      rw [mul_comm s 2, ← mul_assoc ⅟(2 : R) 2 s, invOf_mul_self, one_mul]
    have hL : (X * offDiagSingle j 1 * offDiagSingle j 1).diag (j + 1) =
        ⅟(2 : R) * (X.diag (j + 1) + X.diag (j + 2)) := by fin_cases j <;> simp [hoff, h2_inv]
    have hR : (X * (offDiagSingle j 1 * offDiagSingle j 1)).diag (j + 1) = X.diag (j + 1) := by
      fin_cases j <;> simp [hoff]
    exact eq_of_invOf_two_mul_add_eq (hL ▸ hR ▸ heq)
  have hd1 : X.diag 1 = X.diag 0 := (hstep 2).symm
  have hd2 : X.diag 2 = X.diag 0 := (hstep 0).symm.trans hd1
  refine ⟨X.diag 0, CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)⟩
  · fin_cases i <;> simp [hd1, hd2]
  · simp [hoff j]

/-- **Center of the compact Albert algebra**: over any commutative ring `R` in which `2` is
invertible, `X ∈ NonAssocRing.assocCenter (CompactAlbertAlgebra R)` if and only if
`∃ r : R, X = r • 1`. -/
theorem mem_assocCenter_iff_exists_eq_smul_one {X : CompactAlbertAlgebra R} :
    X ∈ NonAssocRing.assocCenter (CompactAlbertAlgebra R) ↔ ∃ r : R, X = r • 1 := by
  rw [NonAssocRing.mem_assocCenter_iff, mem_nucleus_iff_exists_eq_smul_one]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun Y ↦ mul_comm X Y⟩⟩

end PeirceAndCentrality

private lemma diagIdempotent_mem_of_mem {K : Type*} [Field K] [Invertible (2 : K)]
    {I : Submodule K (CompactAlbertAlgebra K)} (hI : CommJordan.IsJordanIdeal I)
    (m : Fin 3) (hm : diagIdempotent K m ∈ I) : diagIdempotent K (m + 1) ∈ I := by
  have hm_ne : m ≠ m + 2 := by fin_cases m <;> decide
  have hprod : (2 : K) • (offDiagSingle (m + 2) 1 *
      (diagIdempotent K m * offDiagSingle (m + 2) 1)) =
      diagIdempotent K m + diagIdempotent K (m + 1) := by
    rw [diagIdempotent_mul_offDiagSingle, ite_eq_right_iff.mpr fun h ↦ (hm_ne h).elim,
      mul_smul_comm, smul_smul, mul_invOf_self, one_smul, offDiagSingle_mul_offDiagSingle,
      star_one, mul_one, CayleyDickson.trace_one, invOf_mul_self, one_smul,
      add_two_add_one_fin_three, add_two_add_two_fin_three]
  have hsum : diagIdempotent K m + diagIdempotent K (m + 1) ∈ I :=
    hprod ▸ I.smul_mem 2 (hI (offDiagSingle (m + 2) 1)
      (mul_comm (diagIdempotent K m) _ ▸ hI (offDiagSingle (m + 2) 1) hm))
  simpa only [add_sub_cancel_left] using I.sub_mem hsum hm

private lemma one_mem_of_diagIdempotent_mem {K : Type*} [Field K] [Invertible (2 : K)]
    {I : Submodule K (CompactAlbertAlgebra K)} (hI : CommJordan.IsJordanIdeal I)
    (i : Fin 3) (hi : diagIdempotent K i ∈ I) : (1 : CompactAlbertAlgebra K) ∈ I := by
  have hi1 := diagIdempotent_mem_of_mem hI i hi
  have hi2 : diagIdempotent K (i + 2) ∈ I :=
    add_one_add_one_fin_three i ▸ diagIdempotent_mem_of_mem hI (i + 1) hi1
  have hsum : ∑ m : Fin 3, diagIdempotent K m ∈ I := by
    rw [sum_fin_three_rotate _ i]; exact I.add_mem (I.add_mem hi hi1) hi2
  rwa [sum_diagIdempotent] at hsum

/-- **Simplicity of the compact Albert algebra over linearly ordered fields**: over any linearly
ordered field `K` (equipped with `Invertible (2 : K)`), every Jordan ideal
`I : Submodule K (CompactAlbertAlgebra K)` satisfies `I = ⊥ ∨ I = ⊤`. -/
theorem eq_bot_or_eq_top_of_isJordanIdeal {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Invertible (2 : K)]
    {I : Submodule K (CompactAlbertAlgebra K)} (hI : CommJordan.IsJordanIdeal I) :
    I = ⊥ ∨ I = ⊤ := by
  rcases eq_or_ne I ⊥ with rfl | hbot
  · exact Or.inl rfl
  · right
    rw [Submodule.ne_bot_iff] at hbot; obtain ⟨X, hXI, hX0⟩ := hbot
    suffices h1 : (1 : CompactAlbertAlgebra K) ∈ I from
      eq_top_iff.mpr fun Y _ ↦ by simpa only [mul_one] using hI Y h1
    by_cases hdiag : ∀ i : Fin 3, X.diag i = 0
    · have hoff : ∃ j : Fin 3, X.offDiag j ≠ 0 := by
        by_contra! hall; exact hX0 (CompactAlbertAlgebra.ext (funext hdiag) (funext hall))
      obtain ⟨j, hj⟩ := hoff
      have hnorm : CayleyDickson.normSq (X.offDiag j) ≠ 0 := CayleyDickson.normSq_ne_zero.mpr hj
      have hslot : offDiagSingle j (X.offDiag j) ∈ I :=
        four_smul_diagIdempotent_mul_mul_eq_offDiagSingle j X ▸
          I.smul_mem 4 (hI (diagIdempotent K (j + 1)) (hI (diagIdempotent K (j + 2)) hXI))
      have hsq : offDiagSingle j (X.offDiag j) * offDiagSingle j (X.offDiag j) ∈ I :=
        hI (offDiagSingle j (X.offDiag j)) hslot
      rw [offDiagSingle_mul_offDiagSingle, CayleyDickson.trace_mul_star_self, ← mul_assoc,
        invOf_mul_self, one_mul] at hsq
      have hsum_idemp : diagIdempotent K (j + 1) + diagIdempotent K (j + 2) ∈ I := by
        simpa only [smul_smul, inv_mul_cancel₀ hnorm, one_smul] using
          I.smul_mem (CayleyDickson.normSq (X.offDiag j))⁻¹ hsq
      have hne : j + 1 ≠ j + 2 := by fin_cases j <;> decide
      have hj1 : diagIdempotent K (j + 1) ∈ I := by
        simpa [mul_add, hne] using hI (diagIdempotent K (j + 1)) hsum_idemp
      exact one_mem_of_diagIdempotent_mem hI (j + 1) hj1
    · push Not at hdiag
      obtain ⟨i, hi⟩ := hdiag
      have hidemp : diagIdempotent K i ∈ I := by
        simpa only [smul_smul, inv_mul_cancel₀ hi, one_smul] using I.smul_mem (X.diag i)⁻¹
          (quadOp_diagIdempotent_apply i X ▸ hI.quadOp_mem _ hXI : X.diag i • _ ∈ I)
      exact one_mem_of_diagIdempotent_mem hI i hidemp

/-- Over any linearly ordered field `K` (with `Invertible (2 : K)`), the lattice of Jordan ideals
of `CompactAlbertAlgebra K` is a simple order (`⊥ ≠ ⊤` and every Jordan ideal is `⊥` or `⊤`). -/
instance instIsSimpleOrderJordanIdeal (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Invertible (2 : K)] :
    IsSimpleOrder (CommJordan.JordanIdeal K (CompactAlbertAlgebra K)) where
  eq_bot_or_eq_top I := (eq_bot_or_eq_top_of_isJordanIdeal I.property).imp
    CommJordan.JordanIdeal.val_inj.mp CommJordan.JordanIdeal.val_inj.mp

end CompactAlbertAlgebra

end TauCeti

end
