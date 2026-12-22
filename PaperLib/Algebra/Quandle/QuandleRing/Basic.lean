module

public import PaperLib.Algebra.Quandle.Composition
public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic

import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Quandle Rings and Shelf Algebras

This module constructs the shelf and quandle ring `PaperLib.QuandleRing k S` over a semiring `k`
and a shelf `S`, aligned with the right-action convention of Bardakov--Passi--Singh and
Elhamdadi--Nunez--Singh: writing `e_x = PaperLib.QuandleRing.of k x`, the product of basis elements
is `e_x * e_y = e_{y ◃ x}`, where `y ◃ x` is `Mathlib`'s left-action shelf operation
`Shelf.act y x`. Under this convention, right multiplication by `e_y` on a rack ring
`PaperLib.QuandleRing k R` coincides with the algebra automorphism induced by `Rack.innerAut y`.

## Main definitions

- `PaperLib.Shelf.RightMagma`, `PaperLib.Shelf.RightMagma.equiv`,
  `PaperLib.Shelf.RightMagma.instMul`, `PaperLib.ShelfHom.toRightMulHom`,
  `PaperLib.ShelfEquiv.toRightMulEquiv`: right-action magma wrapper on a shelf with
  `⟨x⟩ * ⟨y⟩ = ⟨y ◃ x⟩` and functorial conversion of shelf homomorphisms and equivalences.
- `PaperLib.QuandleRing`, `PaperLib.QuandleRing.single`, `PaperLib.QuandleRing.of`,
  `PaperLib.QuandleRing.coeff`, `PaperLib.QuandleRing.support`, `PaperLib.QuandleRing.basis`,
  `PaperLib.QuandleRing.lift`, `PaperLib.QuandleRing.map`, `PaperLib.QuandleRing.mapEquiv`,
  `PaperLib.QuandleRing.augmentation`: core algebra carrier, coordinates, basis, universal
  property, functoriality, and augmentation homomorphism.

## Main results

- `PaperLib.QuandleRing.ext`, `PaperLib.QuandleRing.induction_on`,
  `PaperLib.QuandleRing.instModuleFree`, `PaperLib.QuandleRing.instModuleFinite`,
  `PaperLib.QuandleRing.finrank_eq_card`: extensionality, induction, freeness, finiteness, and rank.
- `PaperLib.QuandleRing.single_mul_single`, `PaperLib.QuandleRing.of_mul_of`,
  `PaperLib.QuandleRing.of_injective`, `PaperLib.QuandleRing.of_mul_self`,
  `PaperLib.QuandleRing.isIdempotentElem_of`, `PaperLib.QuandleRing.coeff_mul`,
  `PaperLib.QuandleRing.coeff_mul_single`, `PaperLib.QuandleRing.coeff_mul_of`,
  `PaperLib.QuandleRing.coeff_mul_eq_sum_support`, `PaperLib.QuandleRing.coeff_mul_eq_sum_univ`:
  multiplication identities and rack convolution formulas.
- `PaperLib.QuandleRing.map_innerAut_eq_mul_of`, `PaperLib.QuandleRing.mapEquiv_innerAut_apply`,
  `PaperLib.QuandleRing.map_innerAut_symm_mul_of`, `PaperLib.QuandleRing.mul_of_map_innerAut_symm`,
  `PaperLib.QuandleRing.algHom_ext`, `PaperLib.QuandleRing.map_injective`: right-multiplication
  automorphisms and faithfulness on shelf morphisms.
- `PaperLib.QuandleRing.augmentation_eq_sum_support`,
  `PaperLib.QuandleRing.augmentation_eq_sum_univ`,
  `PaperLib.QuandleRing.augmentation_eq_zero_or_one_of_isIdempotentElem`: augmentation formulas and
  idempotent augmentation dichotomy over integral domains.
- `PaperLib.QuandleRing.mul_eq_augmentation_smul`,
  `PaperLib.QuandleRing.isAssociative_iff_isTrivial`, `PaperLib.QuandleRing.isCommutative_iff`,
  `PaperLib.QuandleRing.mul_medial_of_medial`, `PaperLib.QuandleRing.isMedial_iff`,
  `PaperLib.QuandleRing.isMedial_iff_isAbelian`: exact characterizations of associativity,
  commutativity, and mediality for quandle rings.

## References

- V. G. Bardakov, I. B. S. Passi, and M. Singh, *Quandle rings*, Journal of Algebra and Its
  Applications **18** (2019), no. 8, 1950157, DOI `10.1142/S0219498819501573`.
- M. Elhamdadi and S. Nelson, *Quandles: An Introduction to the Algebra of Knots*, Student
  Mathematical Library **74**, American Mathematical Society, Providence, RI, 2015,
  DOI `10.1090/stml/074`.
- I. B. S. Passi, *Group Rings and Their Augmentation Ideals*, Lecture Notes in Mathematics **715**,
  Springer-Verlag, Berlin, 1979, DOI `10.1007/BFb0067186`.
* Saikat Panja, Sachchidanand Prasad, *Counterexample to a conjecture about dihedral quandle*,
  arXiv:2205.15024 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Quandles NonUnitalAlgEquiv

namespace PaperLib

/-! ### Right-Action Magma Wrapper for Shelves -/

namespace Shelf

/-- Type wrapper equipping a shelf `S` with the right-action magma multiplication
`⟨x⟩ * ⟨y⟩ = ⟨y ◃ x⟩`, matching the right-distributive convention `(x * y) * z = (x * z) * (y * z)`
used in the quandle ring literature. -/
@[ext]
structure RightMagma (S : Type*) where
  /-- Wraps an element of `S` into `Shelf.RightMagma S`. -/
  ofVal ::
  /-- Extracts the underlying element of `S`. -/
  val : S

namespace RightMagma

section Carrier
variable {S : Type*}

/-- Extracting `.val` after `Shelf.RightMagma.ofVal` recovers `x`. -/
@[simp] theorem val_ofVal (x : S) : (ofVal x).val = x := rfl

/-- Wrapping `x.val` via `Shelf.RightMagma.ofVal` recovers `x`. -/
@[simp] theorem ofVal_val (x : RightMagma S) : ofVal x.val = x := rfl

/-- Canonical bijection between `Shelf.RightMagma S` and `S`. -/
@[expose] def equiv (S : Type*) : RightMagma S ≃ S := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `Shelf.RightMagma.equiv S`. -/
@[simp, grind =] theorem equiv_apply (x : RightMagma S) : equiv S x = x.val := rfl

/-- Evaluation of `(Shelf.RightMagma.equiv S).symm`. -/
@[simp, grind =] theorem equiv_symm_apply (x : S) : (equiv S).symm x = ofVal x := rfl

/-- `Shelf.RightMagma S` carries a canonical `Fintype` structure whenever `S` does. -/
instance instFintype [Fintype S] : Fintype (RightMagma S) :=
  Fintype.ofEquiv S (equiv S).symm

/-- `Shelf.RightMagma S` is finite whenever `S` is finite. -/
instance instFinite [Finite S] : Finite (RightMagma S) :=
  Finite.of_equiv S (equiv S).symm

/-- `Shelf.RightMagma S` inherits decidable equality from `S`. -/
instance instDecidableEq [DecidableEq S] : DecidableEq (RightMagma S) :=
  (equiv S).decidableEq

/-- `Shelf.RightMagma S` is nonempty whenever `S` is nonempty. -/
instance instNonempty [h : Nonempty S] : Nonempty (RightMagma S) := h.map ofVal

/-- `Shelf.RightMagma S` is nontrivial whenever `S` is nontrivial. -/
instance instNontrivial [Nontrivial S] : Nontrivial (RightMagma S) :=
  (equiv S).symm.injective.nontrivial

/-- `Shelf.RightMagma S` is a subsingleton whenever `S` is a subsingleton. -/
instance instSubsingleton [Subsingleton S] : Subsingleton (RightMagma S) :=
  (equiv S).injective.subsingleton

/-- `Shelf.RightMagma S` is inhabited whenever `S` is inhabited. -/
instance instInhabited [Inhabited S] : Inhabited (RightMagma S) := ⟨ofVal default⟩

end Carrier

section Mul
variable {S : Type*} [Shelf S]

/-- Right-action magma multiplication `x * y = ⟨y.val ◃ x.val⟩` on `Shelf.RightMagma S`. -/
instance instMul : Mul (RightMagma S) where
  mul x y := ofVal (y.val ◃ x.val)

/-- Underlying shelf element of a product `x * y` in `Shelf.RightMagma S`. -/
@[simp, grind =] theorem val_mul (x y : RightMagma S) : (x * y).val = y.val ◃ x.val := rfl

/-- Multiplication of wrapped elements in `Shelf.RightMagma S`: `ofVal x * ofVal y = ofVal (y ◃ x)`.
-/
@[simp, grind =] theorem ofVal_mul_ofVal (x y : S) : ofVal x * ofVal y = ofVal (y ◃ x) := rfl

end Mul

end RightMagma
end Shelf

namespace ShelfHom
section RightMagma
variable {S₁ S₂ S₃ : Type*} [Shelf S₁] [Shelf S₂] [Shelf S₃]

/-- Converts a shelf homomorphism `f : S₁ →◃ S₂` into a magma homomorphism
`Shelf.RightMagma S₁ →ₙ* Shelf.RightMagma S₂`. -/
def toRightMulHom (f : S₁ →◃ S₂) : Shelf.RightMagma S₁ →ₙ* Shelf.RightMagma S₂ where
  toFun x := Shelf.RightMagma.ofVal (f x.val)
  map_mul' _ _ := Shelf.RightMagma.ext f.map_act

/-- Evaluation of `PaperLib.ShelfHom.toRightMulHom f`. -/
@[simp, grind =] theorem toRightMulHom_apply (f : S₁ →◃ S₂) (x : Shelf.RightMagma S₁) :
    toRightMulHom f x = Shelf.RightMagma.ofVal (f x.val) := by rfl

/-- `PaperLib.ShelfHom.toRightMulHom` preserves the identity shelf homomorphism. -/
@[simp] theorem toRightMulHom_id :
    toRightMulHom (_root_.ShelfHom.id S₁) = MulHom.id (Shelf.RightMagma S₁) := by
  ext x; rfl

/-- `PaperLib.ShelfHom.toRightMulHom` preserves composition of shelf homomorphisms. -/
theorem toRightMulHom_comp (g : S₂ →◃ S₃) (f : S₁ →◃ S₂) :
    toRightMulHom (g.comp f) = (toRightMulHom g).comp (toRightMulHom f) := by
  ext x; rfl

end RightMagma
end ShelfHom

namespace ShelfEquiv
section RightMagma
variable {S₁ S₂ S₃ : Type*} [Shelf S₁] [Shelf S₂] [Shelf S₃]

/-- Converts a shelf equivalence `e : S₁ ≃◃ S₂` into a magma isomorphism
`Shelf.RightMagma S₁ ≃* Shelf.RightMagma S₂`. -/
def toRightMulEquiv (e : S₁ ≃◃ S₂) : Shelf.RightMagma S₁ ≃* Shelf.RightMagma S₂ where
  toFun x := Shelf.RightMagma.ofVal (e x.val)
  invFun y := Shelf.RightMagma.ofVal (e.symm y.val)
  left_inv x := Shelf.RightMagma.ext (e.symm_apply_apply x.val)
  right_inv y := Shelf.RightMagma.ext (e.apply_symm_apply y.val)
  map_mul' _ _ := Shelf.RightMagma.ext (e.map_act _ _)

/-- Evaluation of `PaperLib.ShelfEquiv.toRightMulEquiv e`. -/
@[simp, grind =] theorem toRightMulEquiv_apply (e : S₁ ≃◃ S₂) (x : Shelf.RightMagma S₁) :
    toRightMulEquiv e x = Shelf.RightMagma.ofVal (e x.val) := by rfl

/-- Evaluation of `(PaperLib.ShelfEquiv.toRightMulEquiv e).symm`. -/
@[simp, grind =] theorem toRightMulEquiv_symm_apply (e : S₁ ≃◃ S₂) (y : Shelf.RightMagma S₂) :
    (toRightMulEquiv e).symm y = Shelf.RightMagma.ofVal (e.symm y.val) := by rfl

end RightMagma
end ShelfEquiv

/-! ### Quandle Rings: Carrier, Coordinates, Basis, and Multiplication -/

/-- The shelf / quandle ring `PaperLib.QuandleRing k S` over a semiring `k` and a type `S`
(equipped with the right-action multiplication `e_x * e_y = e_{y ◃ x}` whenever `[Shelf S]`),
defined as the monoid algebra `MonoidAlgebra k (PaperLib.Shelf.RightMagma S)`. -/
abbrev QuandleRing (k S : Type*) [Semiring k] : Type _ :=
  MonoidAlgebra k (Shelf.RightMagma S)

namespace QuandleRing

section Semiring
variable {k S : Type*} [Semiring k]

/-- Basis multiple `r · e_x` in `QuandleRing k S`. -/
noncomputable def single (x : S) (r : k) : QuandleRing k S :=
  MonoidAlgebra.single (Shelf.RightMagma.ofVal x) r

/-- Definitional unfolding of `QuandleRing.single`. -/
theorem single_def (x : S) (r : k) :
    single x r = MonoidAlgebra.single (Shelf.RightMagma.ofVal x) r := by rfl

variable (k) in
/-- Canonical basis element `e_x = single x 1` in `QuandleRing k S`. -/
noncomputable def of (x : S) : QuandleRing k S := single x 1

/-- Definitional unfolding of `QuandleRing.of`. -/
theorem of_def (x : S) : of k x = single x (1 : k) := by rfl

/-- Coefficient of `u : QuandleRing k S` at `x : S`. -/
def coeff (u : QuandleRing k S) (x : S) : k :=
  MonoidAlgebra.coeff u (Shelf.RightMagma.ofVal x)

/-- Definitional unfolding of `QuandleRing.coeff`. -/
theorem coeff_def (u : QuandleRing k S) (x : S) :
    coeff u x = MonoidAlgebra.coeff u (Shelf.RightMagma.ofVal x) := by rfl

/-- Finite support of `u : QuandleRing k S` as a `Finset S`. -/
noncomputable def support (u : QuandleRing k S) : Finset S :=
  (MonoidAlgebra.coeff u).support.map (Shelf.RightMagma.equiv S).toEmbedding

/-- Definitional unfolding of `QuandleRing.support`. -/
theorem support_def (u : QuandleRing k S) :
    support u = (MonoidAlgebra.coeff u).support.map (Shelf.RightMagma.equiv S).toEmbedding := by
  rfl

/-- Two elements of `QuandleRing k S` are equal iff all their coefficients at elements of `S`
agree. -/
@[ext]
theorem ext {u v : QuandleRing k S} (h : ∀ x : S, coeff u x = coeff v x) : u = v := by
  apply MonoidAlgebra.ext
  ext m
  exact h m.val

/-- Coefficient of `0` at `x` is `0`. -/
@[simp, grind =] theorem coeff_zero (x : S) : coeff (0 : QuandleRing k S) x = 0 := by rfl

/-- Coefficient of a sum is the sum of coefficients. -/
@[simp, grind =] theorem coeff_add (u v : QuandleRing k S) (x : S) :
    coeff (u + v) x = coeff u x + coeff v x := by rfl

/-- Coefficient of a scalar multiple is the scalar multiple of the coefficient. -/
@[simp, grind =] theorem coeff_smul (r : k) (u : QuandleRing k S) (x : S) :
    coeff (r • u) x = r * coeff u x := by rfl

/-- Coefficient of a finite sum is the sum of the coefficients. -/
@[simp] theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → QuandleRing k S) (x : S) :
    coeff (∑ i ∈ s, f i) x = ∑ i ∈ s, coeff (f i) x := by
  rw [coeff_def, MonoidAlgebra.coeff_sum]
  exact map_sum (FunLike.evalAddMonoidHom _ (Shelf.RightMagma.ofVal x))
    (fun i ↦ MonoidAlgebra.coeff (f i)) s

/-- Evaluation of `coeff (single x r) y` using decidable equality on `x = y`. -/
theorem coeff_single_apply (x y : S) (r : k) [Decidable (x = y)] :
    coeff (single x r) y = if x = y then r else 0 := by
  rw [coeff_def, single_def, MonoidAlgebra.coeff_single]
  by_cases h : x = y
  · subst h; simp
  · simp [h]

/-- Coefficient of `single x r` at `x` is `r`. -/
@[simp, grind =] theorem coeff_single_self (x : S) (r : k) : coeff (single x r) x = r := by
  classical simp [coeff_single_apply]

/-- Coefficient of `single x r` at `y ≠ x` is `0`. -/
theorem coeff_single_of_ne {x y : S} (h : x ≠ y) (r : k) : coeff (single x r) y = 0 := by
  classical simp [coeff_single_apply, h]

/-- Coefficient of `of k x` at `x` is `1`. -/
@[simp, grind =] theorem coeff_of_self (x : S) : coeff (of k x) x = 1 :=
  coeff_single_self x 1

/-- Coefficient of `of k x` at `y ≠ x` is `0`. -/
theorem coeff_of_of_ne {x y : S} (h : x ≠ y) : coeff (of k x) y = 0 :=
  coeff_single_of_ne h 1

/-- `single x 0 = 0`. -/
@[simp, grind =] theorem single_zero (x : S) : (single x 0 : QuandleRing k S) = 0 :=
  MonoidAlgebra.single_zero _

/-- Additivity of `single x` in the scalar argument. -/
@[simp, grind =] theorem single_add (x : S) (r₁ r₂ : k) :
    single x (r₁ + r₂) = single x r₁ + single x r₂ :=
  MonoidAlgebra.single_add _ r₁ r₂

/-- Scalar multiplication on `single x r`. -/
@[simp, grind =] theorem smul_single (a : k) (x : S) (r : k) :
    a • single x r = single x (a * r) :=
  MonoidAlgebra.smul_single' a _ r

/-- `single x r` expressed as a scalar multiple of the basis element `of k x`. -/
theorem single_eq_smul_of (x : S) (r : k) : single x r = r • of k x := by
  rw [of_def, smul_single, mul_one]

/-- `single x r = 0` iff `r = 0`. -/
@[simp, grind =] theorem single_eq_zero {x : S} {r : k} :
    (single x r : QuandleRing k S) = 0 ↔ r = 0 :=
  MonoidAlgebra.single_eq_zero

/-- `single x r ≠ 0` iff `r ≠ 0`. -/
theorem single_ne_zero {x : S} {r : k} :
    (single x r : QuandleRing k S) ≠ 0 ↔ r ≠ 0 :=
  MonoidAlgebra.single_ne_zero

/-- Membership in `QuandleRing.support u` is equivalent to having a nonzero coefficient. -/
@[simp, grind =] theorem mem_support_iff {u : QuandleRing k S} {x : S} :
    x ∈ support u ↔ coeff u x ≠ 0 := by
  rw [support_def, Finset.mem_map]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact Finsupp.mem_support_iff.mp hm
  · intro hx
    exact ⟨Shelf.RightMagma.ofVal x, Finsupp.mem_support_iff.mpr hx, rfl⟩

/-- The support of `0` is empty. -/
@[simp] theorem support_zero : support (0 : QuandleRing k S) = ∅ := by
  ext x; simp

/-- The support of `single x r` is contained in `{x}`. -/
theorem support_single_subset (x : S) (r : k) : support (single x r) ⊆ {x} := by
  intro y hy
  rw [mem_support_iff] at hy
  rw [Finset.mem_singleton]
  by_contra hne
  exact hy (coeff_single_of_ne (Ne.symm hne) r)

/-- For `r ≠ 0`, the support of `single x r` is `{x}`. -/
theorem support_single_ne_zero (x : S) {r : k} (hr : r ≠ 0) : support (single x r) = {x} := by
  ext y
  rw [mem_support_iff, Finset.mem_singleton]
  by_cases h : y = x
  · subst h; simp [hr]
  · simp [h, coeff_single_of_ne (Ne.symm h)]

/-- Over a nontrivial semiring, the support of `of k x` is `{x}`. -/
@[simp] theorem support_of [Nontrivial k] (x : S) : support (of k x) = {x} :=
  support_single_ne_zero x one_ne_zero

/-- Every element of `QuandleRing k S` equals the sum of `single x (coeff u x)` over its support. -/
theorem sum_support_single (u : QuandleRing k S) :
    ∑ x ∈ support u, single x (coeff u x) = u := by
  classical
  ext y
  rw [coeff_sum]
  by_cases hy : y ∈ support u
  · rw [Finset.sum_eq_single y]
    · exact coeff_single_self y (coeff u y)
    · intro x _ hxy
      exact coeff_single_of_ne hxy (coeff u x)
    · intro hnot
      exact (hnot hy).elim
  · rw [Finset.sum_eq_zero]
    · exact (not_not.mp (mt mem_support_iff.mpr hy)).symm
    · intro x hx
      have hxy : x ≠ y := fun h ↦ hy (h ▸ hx)
      exact coeff_single_of_ne hxy (coeff u x)

/-- Every element of `QuandleRing k S` equals `∑ x ∈ support u, coeff u x • of k x`. -/
theorem sum_support_smul_of (u : QuandleRing k S) :
    ∑ x ∈ support u, coeff u x • of k x = u := by
  simpa only [← single_eq_smul_of] using sum_support_single u

/-- Over a finite shelf, every element of `QuandleRing k S` equals `∑ x : S, single x (coeff u x)`.
-/
theorem sum_univ_single [Fintype S] (u : QuandleRing k S) :
    ∑ x : S, single x (coeff u x) = u := by
  conv_rhs => rw [← sum_support_single u]
  symm
  refine Finset.sum_subset (Finset.subset_univ (support u)) fun x _ hx ↦ ?_
  have h0 : coeff u x = 0 := not_not.mp (mt mem_support_iff.mpr hx)
  rw [h0, single_zero]

/-- Over a finite shelf, every element of `QuandleRing k S` equals
`∑ x : S, coeff u x • of k x`. -/
theorem sum_univ_smul_of [Fintype S] (u : QuandleRing k S) :
    ∑ x : S, coeff u x • of k x = u := by
  simpa only [← single_eq_smul_of] using sum_univ_single u

/-- Linear induction principle on `QuandleRing k S` via `0`, `+`, and `single x r`. -/
@[elab_as_elim]
theorem induction_on {motive : QuandleRing k S → Prop} (u : QuandleRing k S)
    (zero : motive 0)
    (add : ∀ u v : QuandleRing k S, motive u → motive v → motive (u + v))
    (single : ∀ (x : S) (r : k), motive (single x r)) : motive u :=
  MonoidAlgebra.induction_linear u zero add (fun m r ↦ single m.val r)

variable (k S) in
/-- Standard `k`-basis `{e_x | x : S}` of `QuandleRing k S`. -/
noncomputable def basis : Module.Basis S k (QuandleRing k S) :=
  (MonoidAlgebra.basis (Shelf.RightMagma S) k).reindex (Shelf.RightMagma.equiv S)

/-- Evaluation of `QuandleRing.basis k S` at `x : S` yields `of k x`. -/
@[simp, grind =] theorem basis_apply (x : S) : basis k S x = of k x := by
  simp [basis, of_def, single_def]

/-- Coordinate representation of `u` in `QuandleRing.basis k S` is `coeff u x`. -/
@[simp, grind =] theorem basis_repr_apply (u : QuandleRing k S) (x : S) :
    (basis k S).repr u x = coeff u x := by
  simp [basis, MonoidAlgebra.basis, coeff_def]

/-- `QuandleRing k S` is a free `k`-module. -/
instance instModuleFree : Module.Free k (QuandleRing k S) :=
  Module.Free.of_basis (basis k S)

/-- `QuandleRing k S` is a finitely generated `k`-module whenever `S` is finite. -/
instance instModuleFinite [Finite S] : Module.Finite k (QuandleRing k S) :=
  Module.Finite.of_basis (basis k S)

/-- Over a semiring satisfying the strong rank condition, the rank of `QuandleRing k S` for a
finite shelf `S` equals `Fintype.card S`. -/
theorem finrank_eq_card [Fintype S] [StrongRankCondition k] :
    Module.finrank k (QuandleRing k S) = Fintype.card S :=
  Module.finrank_eq_card_basis (basis k S)

/-- Over a nontrivial semiring, the basis embedding `x ↦ of k x` is injective. -/
theorem of_injective [Nontrivial k] : Function.Injective (of k : S → QuandleRing k S) := by
  intro x y h
  by_contra hne
  have h1 : coeff (of k x) x = coeff (of k y) x := congrArg (fun u ↦ coeff u x) h
  rw [coeff_of_self, coeff_of_of_ne (Ne.symm hne)] at h1
  exact one_ne_zero h1

/-- Over a nontrivial semiring, `of k x = of k y` iff `x = y`. -/
@[simp] theorem of_inj [Nontrivial k] {x y : S} : of k x = of k y ↔ x = y :=
  of_injective.eq_iff

/-- Over a nontrivial semiring, every basis element `of k x` is nonzero. -/
theorem of_ne_zero [Nontrivial k] (x : S) : of k x ≠ 0 := by
  rw [of_def, single_ne_zero]
  exact one_ne_zero

end Semiring

section Shelf
variable {k S : Type*} [Semiring k] [Shelf S]

/-- Product of two basis multiples in `QuandleRing k S`:
`single x a * single y b = single (y ◃ x) (a * b)`. -/
@[simp, grind =] theorem single_mul_single (x y : S) (a b : k) :
    single x a * single y b = single (y ◃ x) (a * b) := by
  simpa only [single_def, Shelf.RightMagma.ofVal_mul_ofVal] using
    MonoidAlgebra.single_mul_single (Shelf.RightMagma.ofVal x) (Shelf.RightMagma.ofVal y) a b

/-- Product of two canonical basis elements in `QuandleRing k S`:
`of k x * of k y = of k (y ◃ x)`. -/
@[simp, grind =] theorem of_mul_of (x y : S) :
    of k x * of k y = of k (y ◃ x) := by
  rw [of_def, of_def, of_def, single_mul_single, one_mul]

/-- Coefficient convolution formula in `QuandleRing k S` over supports of `u` and `v`. -/
theorem coeff_mul_eq_sum_support_shelf [DecidableEq S] (u v : QuandleRing k S) (z : S) :
    coeff (u * v) z =
      ∑ x ∈ support u, ∑ y ∈ support v, if y ◃ x = z then coeff u x * coeff v y else 0 := by
  conv_lhs => rw [← sum_support_single u, ← sum_support_single v]
  rw [Finset.sum_mul, coeff_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum, coeff_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [single_mul_single, coeff_single_apply]

/-- Coefficient convolution formula in `QuandleRing k S` over a finite shelf `S`. -/
theorem coeff_mul [Fintype S] [DecidableEq S] (u v : QuandleRing k S) (z : S) :
    coeff (u * v) z =
      ∑ x : S, ∑ y : S, if y ◃ x = z then coeff u x * coeff v y else 0 := by
  conv_lhs => rw [← sum_univ_single u, ← sum_univ_single v]
  rw [Finset.sum_mul, coeff_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum, coeff_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [single_mul_single, coeff_single_apply]

end Shelf

section Ring
variable {k S : Type*} [Ring k]

/-- Coefficient of `-u` at `x` is `-coeff u x`. -/
@[simp, grind =] theorem coeff_neg (u : QuandleRing k S) (x : S) :
    coeff (-u) x = -coeff u x := by rfl

/-- Coefficient of `u - v` at `x` is `coeff u x - coeff v x`. -/
@[simp, grind =] theorem coeff_sub (u v : QuandleRing k S) (x : S) :
    coeff (u - v) x = coeff u x - coeff v x := by rfl

end Ring

section Rack
variable {k R : Type*} [Semiring k] [Rack R]

/-- Coefficient formula for right multiplication by `single y b` in a rack ring `QuandleRing k R`.
-/
@[simp, grind =] theorem coeff_mul_single (u : QuandleRing k R) (y : R) (b : k) (z : R) :
    coeff (u * single y b) z = coeff u (y ◃⁻¹ z) * b := by
  rw [coeff_def, single_def]
  refine MonoidAlgebra.coeff_mul_single_eq_coeff_mul (Shelf.RightMagma.ofVal (y ◃⁻¹ z))
    fun m _ ↦ ?_
  constructor
  · intro h
    have hval : y ◃ m.val = z := congrArg Shelf.RightMagma.val h
    exact Shelf.RightMagma.ext <| by rw [← hval, Rack.invAct_act_eq]
  · intro h
    rw [h]
    exact Shelf.RightMagma.ext (Rack.act_invAct_eq y z)

/-- Coefficient formula for right multiplication by a basis element `of k y` in a rack ring. -/
@[simp, grind =] theorem coeff_mul_of (u : QuandleRing k R) (y z : R) :
    coeff (u * of k y) z = coeff u (y ◃⁻¹ z) := by
  rw [of_def, coeff_mul_single, mul_one]

/-- Coefficient convolution formula in a rack ring `QuandleRing k R` summed over `support v`. -/
theorem coeff_mul_eq_sum_support (u v : QuandleRing k R) (z : R) :
    coeff (u * v) z = ∑ y ∈ support v, coeff u (y ◃⁻¹ z) * coeff v y := by
  conv_lhs => rw [← sum_support_single v]
  rw [Finset.mul_sum, coeff_sum]
  exact Finset.sum_congr rfl fun y _ ↦ coeff_mul_single u y (coeff v y) z

/-- Coefficient convolution formula in a finite rack ring `QuandleRing k R` summed over `R`. -/
theorem coeff_mul_eq_sum_univ [Fintype R] (u v : QuandleRing k R) (z : R) :
    coeff (u * v) z = ∑ y : R, coeff u (y ◃⁻¹ z) * coeff v y := by
  conv_lhs => rw [← sum_univ_single v]
  rw [Finset.mul_sum, coeff_sum]
  exact Finset.sum_congr rfl fun y _ ↦ coeff_mul_single u y (coeff v y) z

end Rack

section Quandle
variable {k Q : Type*} [Semiring k] [Quandle Q]

/-- Every basis element `of k x` in a quandle ring is idempotent (`e_x * e_x = e_x`). -/
@[grind =] theorem of_mul_self (x : Q) : of k x * of k x = of k x := by
  rw [of_mul_of, Quandle.fix]

/-- Every basis element `of k x` in a quandle ring satisfies `IsIdempotentElem`. -/
theorem isIdempotentElem_of (x : Q) : IsIdempotentElem (of k x) :=
  of_mul_self x

end Quandle

/-! ### Functoriality, Universal Property, and Inner Automorphisms -/

section UniversalProperty
variable {k S A : Type*} [Semiring k] [Shelf S] [NonUnitalNonAssocSemiring A]

/-- Two non-unital `k`-algebra homomorphisms out of `QuandleRing k S` agree iff they agree on all
basis elements `of k x`. -/
theorem algHom_ext [DistribMulAction k A] {φ₁ φ₂ : QuandleRing k S →ₙₐ[k] A}
    (h : ∀ x : S, φ₁ (of k x) = φ₂ (of k x)) : φ₁ = φ₂ :=
  MonoidAlgebra.nonUnitalAlgHom_ext k fun m ↦ h m.val

variable (k) in
/-- Universal property of `QuandleRing k S`: non-unital `k`-algebra homomorphisms
`QuandleRing k S →ₙₐ[k] A` correspond bijectively to maps `g : S → A` satisfying
`g (y ◃ x) = g x * g y`. -/
noncomputable def lift [Module k A] [IsScalarTower k A A] [SMulCommClass k A A] :
    {g : S → A // ∀ x y : S, g (y ◃ x) = g x * g y} ≃ (QuandleRing k S →ₙₐ[k] A) where
  toFun g := MonoidAlgebra.liftMagma k
    ({ toFun := fun m ↦ g.val m.val
       map_mul' := fun m₁ m₂ ↦ g.property m₁.val m₂.val } : Shelf.RightMagma S →ₙ* A)
  invFun φ := ⟨fun x ↦ φ (of k x), fun x y ↦ by dsimp only; rw [← of_mul_of, map_mul]⟩
  left_inv g := by
    apply Subtype.ext
    funext x
    change MonoidAlgebra.liftMagma k
      ({ toFun := fun m ↦ g.val m.val
         map_mul' := fun m₁ m₂ ↦ g.property m₁.val m₂.val } : Shelf.RightMagma S →ₙ* A)
      (MonoidAlgebra.single (Shelf.RightMagma.ofVal x) 1) = g.val x
    simp
  right_inv φ := by
    apply algHom_ext
    intro x
    change MonoidAlgebra.liftMagma k
      ({ toFun := fun m ↦ φ (of k m.val)
         map_mul' := fun m₁ m₂ ↦ by
           rw [Shelf.RightMagma.val_mul, ← of_mul_of, map_mul] } : Shelf.RightMagma S →ₙ* A)
      (MonoidAlgebra.single (Shelf.RightMagma.ofVal x) 1) = φ (of k x)
    simp

/-- Evaluation of `QuandleRing.lift k g` on a basis element `of k x`. -/
@[simp, grind =] theorem lift_of [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    (g : {g : S → A // ∀ x y : S, g (y ◃ x) = g x * g y}) (x : S) :
    lift k g (of k x) = g.val x := by
  change MonoidAlgebra.liftMagma k
    ({ toFun := fun m ↦ g.val m.val
       map_mul' := fun m₁ m₂ ↦ g.property m₁.val m₂.val } : Shelf.RightMagma S →ₙ* A)
    (MonoidAlgebra.single (Shelf.RightMagma.ofVal x) 1) = g.val x
  simp

/-- Evaluation of `QuandleRing.lift k g` on a basis multiple `single x r`. -/
@[simp, grind =] theorem lift_single [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    (g : {g : S → A // ∀ x y : S, g (y ◃ x) = g x * g y}) (x : S) (r : k) :
    lift k g (single x r) = r • g.val x := by
  rw [single_eq_smul_of, map_smul, lift_of]

/-- Evaluation of `(QuandleRing.lift k).symm φ` at `x : S`. -/
@[simp, grind =] theorem lift_symm_apply [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    (φ : QuandleRing k S →ₙₐ[k] A) (x : S) :
    ((lift k).symm φ).val x = φ (of k x) := by rfl

end UniversalProperty

section Functoriality
variable {k S₁ S₂ S₃ : Type*} [CommSemiring k] [Shelf S₁] [Shelf S₂] [Shelf S₃]

variable (k) in
/-- Non-unital `k`-algebra homomorphism `QuandleRing k S₁ →ₙₐ[k] QuandleRing k S₂` induced by a
shelf homomorphism `f : S₁ →◃ S₂`. -/
noncomputable def map (f : S₁ →◃ S₂) : QuandleRing k S₁ →ₙₐ[k] QuandleRing k S₂ :=
  MonoidAlgebra.mapDomainNonUnitalAlgHom k k (ShelfHom.toRightMulHom f)

/-- Definitional unfolding of `QuandleRing.map`. -/
theorem map_def (f : S₁ →◃ S₂) :
    map k f = MonoidAlgebra.mapDomainNonUnitalAlgHom k k (ShelfHom.toRightMulHom f) := by rfl

/-- Evaluation of `QuandleRing.map k f` on `single x r`. -/
@[simp, grind =] theorem map_single (f : S₁ →◃ S₂) (x : S₁) (r : k) :
    map k f (single x r) = single (f x) r :=
  MonoidAlgebra.mapDomain_single

/-- Evaluation of `QuandleRing.map k f` on `of k x`. -/
@[simp, grind =] theorem map_of (f : S₁ →◃ S₂) (x : S₁) :
    map k f (of k x) = of k (f x) :=
  map_single f x 1

/-- `QuandleRing.map k` preserves the identity shelf homomorphism. -/
@[simp] theorem map_id :
    map k (_root_.ShelfHom.id S₁) = NonUnitalAlgHom.id k (QuandleRing k S₁) := by
  apply algHom_ext
  intro x
  simp

/-- `QuandleRing.map k` preserves composition of shelf homomorphisms. -/
theorem map_comp (g : S₂ →◃ S₃) (f : S₁ →◃ S₂) :
    map k (g.comp f) = (map k g).comp (map k f) := by
  apply algHom_ext
  intro x
  simp

/-- For an injective shelf homomorphism `f`, `coeff (map k f u) (f x) = coeff u x`. -/
theorem coeff_map_of_injective {f : S₁ →◃ S₂} (hf : Function.Injective f)
    (u : QuandleRing k S₁) (x : S₁) :
    coeff (map k f u) (f x) = coeff u x := by
  have hfinj : Function.Injective (ShelfHom.toRightMulHom f) := fun a b h ↦
    Shelf.RightMagma.ext (hf (congrArg Shelf.RightMagma.val h))
  change Finsupp.mapDomain (ShelfHom.toRightMulHom f) (MonoidAlgebra.coeff u)
      (ShelfHom.toRightMulHom f (Shelf.RightMagma.ofVal x)) =
    MonoidAlgebra.coeff u (Shelf.RightMagma.ofVal x)
  exact Finsupp.mapDomain_apply_of_injective hfinj (MonoidAlgebra.coeff u)
    (Shelf.RightMagma.ofVal x)

/-- `QuandleRing.map k f` is injective whenever `f` is injective. -/
theorem map_injective_of_injective {f : S₁ →◃ S₂} (hf : Function.Injective f) :
    Function.Injective (map k f) := by
  have hfinj : Function.Injective (ShelfHom.toRightMulHom f) := fun a b h ↦
    Shelf.RightMagma.ext (hf (congrArg Shelf.RightMagma.val h))
  exact MonoidAlgebra.mapDomain_injective hfinj

/-- `QuandleRing.map k f` is surjective whenever `f` is surjective. -/
theorem map_surjective_of_surjective {f : S₁ →◃ S₂} (hf : Function.Surjective f) :
    Function.Surjective (map k f) := by
  intro v
  induction v using induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add v₁ v₂ ih₁ ih₂ =>
    obtain ⟨u₁, rfl⟩ := ih₁
    obtain ⟨u₂, rfl⟩ := ih₂
    exact ⟨u₁ + u₂, map_add _ u₁ u₂⟩
  | single y r =>
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨single x r, map_single f x r⟩

variable (k) in
/-- Non-unital `k`-algebra equivalence `QuandleRing k S₁ ≃ₙₐ[k] QuandleRing k S₂` induced by a
shelf equivalence `e : S₁ ≃◃ S₂`. -/
noncomputable def mapEquiv (e : S₁ ≃◃ S₂) : QuandleRing k S₁ ≃ₙₐ[k] QuandleRing k S₂ where
  toFun := map k e.toShelfHom
  invFun := map k e.symm.toShelfHom
  left_inv u := by
    have h : (map k e.symm.toShelfHom).comp (map k e.toShelfHom) =
        NonUnitalAlgHom.id k (QuandleRing k S₁) := by
      rw [← map_comp]
      have hid : e.symm.toShelfHom.comp e.toShelfHom = ShelfHom.id S₁ := by ext x; simp
      rw [hid, map_id]
    exact DFunLike.congr_fun h u
  right_inv v := by
    have h : (map k e.toShelfHom).comp (map k e.symm.toShelfHom) =
        NonUnitalAlgHom.id k (QuandleRing k S₂) := by
      rw [← map_comp]
      have hid : e.toShelfHom.comp e.symm.toShelfHom = ShelfHom.id S₂ := by ext x; simp
      rw [hid, map_id]
    exact DFunLike.congr_fun h v
  map_mul' := map_mul (map k e.toShelfHom)
  map_add' := map_add (map k e.toShelfHom)
  map_smul' := map_smul (map k e.toShelfHom)

/-- Evaluation of `QuandleRing.mapEquiv k e` on `single x r`. -/
@[simp, grind =] theorem mapEquiv_single (e : S₁ ≃◃ S₂) (x : S₁) (r : k) :
    mapEquiv k e (single x r) = single (e x) r :=
  map_single e.toShelfHom x r

/-- Evaluation of `QuandleRing.mapEquiv k e` on `of k x`. -/
@[simp, grind =] theorem mapEquiv_of (e : S₁ ≃◃ S₂) (x : S₁) :
    mapEquiv k e (of k x) = of k (e x) :=
  map_of e.toShelfHom x

/-- Underlying `NonUnitalAlgHom` of `QuandleRing.mapEquiv k e` is `map k e.toShelfHom`. -/
@[simp] theorem toNonUnitalAlgHom_mapEquiv (e : S₁ ≃◃ S₂) :
    (mapEquiv k e).toNonUnitalAlgHom = map k e.toShelfHom := by
  apply algHom_ext
  intro x
  simp [NonUnitalAlgEquiv.toNonUnitalAlgHom_apply]

/-- Inverse of `QuandleRing.mapEquiv k e` is `QuandleRing.mapEquiv k e.symm`. -/
@[simp] theorem mapEquiv_symm (e : S₁ ≃◃ S₂) :
    (mapEquiv k e).symm = mapEquiv k e.symm := by rfl

/-- `QuandleRing.mapEquiv k` preserves `ShelfEquiv.refl`. -/
@[simp] theorem mapEquiv_refl :
    mapEquiv k (ShelfEquiv.refl S₁) = NonUnitalAlgEquiv.refl k (QuandleRing k S₁) := by
  ext u x
  have h : mapEquiv k (ShelfEquiv.refl S₁) u = u := by
    change map k (ShelfEquiv.refl S₁).toShelfHom u = u
    simp
  simp [h]

/-- `QuandleRing.mapEquiv k` preserves composition `ShelfEquiv.trans`. -/
theorem mapEquiv_trans (e₁ : S₁ ≃◃ S₂) (e₂ : S₂ ≃◃ S₃) :
    mapEquiv k (e₁.trans e₂) = (mapEquiv k e₁).trans (mapEquiv k e₂) := by
  apply NonUnitalAlgEquiv.ext
  intro u
  change map k (e₁.trans e₂).toShelfHom u = map k e₂.toShelfHom (map k e₁.toShelfHom u)
  rw [ShelfEquiv.toShelfHom_trans, map_comp]
  rfl

/-- Coefficient transformation under `QuandleRing.mapEquiv k e`. -/
@[simp, grind =] theorem coeff_mapEquiv (e : S₁ ≃◃ S₂) (u : QuandleRing k S₁) (y : S₂) :
    coeff (mapEquiv k e u) y = coeff u (e.symm y) := by
  change coeff (map k e.toShelfHom u) y = coeff u (e.symm y)
  have h := coeff_map_of_injective (k := k) (f := e.toShelfHom) e.injective u (e.symm y)
  simpa only [ShelfEquiv.coe_toShelfHom, e.apply_symm_apply] using h

variable (k) in
/-- Over a nontrivial commutative semiring, the functor `QuandleRing.map k` is faithful on shelf
homomorphisms. -/
theorem map_injective [Nontrivial k] :
    Function.Injective (map k : (S₁ →◃ S₂) → (QuandleRing k S₁ →ₙₐ[k] QuandleRing k S₂)) := by
  intro f g hfg
  ext x
  have hx : map k f (of k x) = map k g (of k x) := DFunLike.congr_fun hfg (of k x)
  rw [map_of, map_of] at hx
  exact of_injective hx

end Functoriality

section RackInnerAut
variable (k : Type*) [CommSemiring k] {R : Type*} [Rack R]

/-- On a rack ring `QuandleRing k R`, the algebra endomorphism induced by the inner automorphism
`Rack.innerAut y` coincides with right multiplication by `of k y`. -/
theorem map_innerAut_eq_mul_of (y : R) (u : QuandleRing k R) :
    map k (Rack.innerAut y).toShelfHom u = u * of k y := by
  induction u using induction_on with
  | zero => simp
  | add u₁ u₂ ih₁ ih₂ => rw [map_add, add_mul, ih₁, ih₂]
  | single x r =>
    rw [map_single, single_eq_smul_of, single_eq_smul_of, smul_mul_assoc, of_mul_of]
    rfl

/-- On a rack ring `QuandleRing k R`, the algebra automorphism `mapEquiv k (Rack.innerAut y)` acts
by right multiplication by `of k y`. -/
theorem mapEquiv_innerAut_apply (y : R) (u : QuandleRing k R) :
    mapEquiv k (Rack.innerAut y) u = u * of k y :=
  map_innerAut_eq_mul_of k y u

/-- `mapEquiv k (Rack.innerAut y).symm` is a left inverse to right multiplication by `of k y`. -/
@[simp] theorem mapEquiv_innerAut_symm_mul_of (y : R) (u : QuandleRing k R) :
    mapEquiv k (Rack.innerAut y).symm (u * of k y) = u := by
  rw [← mapEquiv_innerAut_apply, ← mapEquiv_symm, NonUnitalAlgEquiv.symm_apply_apply]

/-- `mapEquiv k (Rack.innerAut y).symm` is a right inverse to right multiplication by `of k y`. -/
@[simp] theorem mul_of_mapEquiv_innerAut_symm (y : R) (u : QuandleRing k R) :
    mapEquiv k (Rack.innerAut y).symm u * of k y = u := by
  rw [← mapEquiv_innerAut_apply, ← mapEquiv_symm, NonUnitalAlgEquiv.apply_symm_apply]

/-- `map k (Rack.innerAut y).symm.toShelfHom` is a left inverse to right multiplication by `of k y`.
-/
theorem map_innerAut_symm_mul_of (y : R) (u : QuandleRing k R) :
    map k (Rack.innerAut y).symm.toShelfHom (u * of k y) = u :=
  mapEquiv_innerAut_symm_mul_of k y u

/-- `map k (Rack.innerAut y).symm.toShelfHom` is a right inverse to right multiplication by
`of k y`. -/
theorem mul_of_map_innerAut_symm (y : R) (u : QuandleRing k R) :
    map k (Rack.innerAut y).symm.toShelfHom u * of k y = u :=
  mul_of_mapEquiv_innerAut_symm k y u

/-- Right multiplication by `of k y` distributes over multiplication in a rack ring:
`(u * v) * of k y = (u * of k y) * (v * of k y)`. -/
theorem mul_mul_of_right (u v : QuandleRing k R) (y : R) :
    (u * v) * of k y = (u * of k y) * (v * of k y) := by
  rw [← map_innerAut_eq_mul_of k y, map_mul, map_innerAut_eq_mul_of,
    map_innerAut_eq_mul_of]

end RackInnerAut

/-! ### Augmentation Homomorphism -/

section Augmentation
variable (k S : Type*) [CommSemiring k] [Shelf S]

/-- The augmentation homomorphism `QuandleRing k S →ₙₐ[k] k` sending each basis element `of k x`
to `1 : k`. -/
noncomputable def augmentation : QuandleRing k S →ₙₐ[k] k :=
  lift k ⟨fun _ ↦ (1 : k), fun _ _ ↦ (mul_one (1 : k)).symm⟩

/-- Definitional unfolding of `QuandleRing.augmentation`. -/
theorem augmentation_def :
    augmentation k S = lift k ⟨fun _ ↦ (1 : k), fun _ _ ↦ (mul_one (1 : k)).symm⟩ := by rfl

variable {k S}

/-- Augmentation evaluates to `1` on every basis element `of k x`. -/
@[simp, grind =] theorem augmentation_of (x : S) : augmentation k S (of k x) = 1 :=
  lift_of ⟨fun _ ↦ (1 : k), fun _ _ ↦ (mul_one (1 : k)).symm⟩ x

/-- Augmentation evaluates to `r` on `single x r`. -/
@[simp, grind =] theorem augmentation_single (x : S) (r : k) :
    augmentation k S (single x r) = r := by
  rw [single_eq_smul_of, map_smul, augmentation_of, smul_eq_mul, mul_one]

/-- Augmentation commutes with `QuandleRing.map k f`. -/
theorem augmentation_comp_map {S₁ S₂ : Type*} [Shelf S₁] [Shelf S₂] (f : S₁ →◃ S₂) :
    (augmentation k S₂).comp (map k f) = augmentation k S₁ := by
  apply algHom_ext
  intro x
  simp

/-- Augmentation is preserved by `QuandleRing.map k f`. -/
@[simp, grind =] theorem augmentation_map {S₁ S₂ : Type*} [Shelf S₁] [Shelf S₂]
    (f : S₁ →◃ S₂) (u : QuandleRing k S₁) :
    augmentation k S₂ (map k f u) = augmentation k S₁ u :=
  DFunLike.congr_fun (augmentation_comp_map f) u

/-- Augmentation of `u` equals the sum of its coefficients over `support u`. -/
theorem augmentation_eq_sum_support (u : QuandleRing k S) :
    augmentation k S u = ∑ x ∈ support u, coeff u x := by
  conv_lhs => rw [← sum_support_single u]
  rw [map_sum]
  exact Finset.sum_congr rfl fun x _ ↦ augmentation_single x (coeff u x)

/-- Over a finite shelf, augmentation of `u` equals the sum of all its coefficients. -/
theorem augmentation_eq_sum_univ [Fintype S] (u : QuandleRing k S) :
    augmentation k S u = ∑ x : S, coeff u x := by
  conv_lhs => rw [← sum_univ_single u]
  rw [map_sum]
  exact Finset.sum_congr rfl fun x _ ↦ augmentation_single x (coeff u x)

end Augmentation

section AugmentationDomain
variable {k S : Type*} [CommRing k] [IsDomain k] [Shelf S]

/-- Over an integral domain `k`, every idempotent element of `QuandleRing k S` has augmentation
`0` or `1`. -/
theorem augmentation_eq_zero_or_one_of_isIdempotentElem {u : QuandleRing k S}
    (hu : IsIdempotentElem u) :
    augmentation k S u = 0 ∨ augmentation k S u = 1 := by
  have hsq : augmentation k S u * augmentation k S u = augmentation k S u := by
    rw [← map_mul, hu.eq]
  have hfac : augmentation k S u * (augmentation k S u - 1) = 0 := by
    rw [mul_sub, mul_one, hsq, sub_self]
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

end AugmentationDomain

/-! ### Algebraic Properties: Associativity, Commutativity, and Mediality -/

section AlgebraicProperties
variable {k S : Type*} [CommSemiring k] [Shelf S]

/-- In the shelf ring of a trivial shelf (`x ◃ y = y`), multiplication collapses to scalar
multiplication by the augmentation of the right factor: `u * v = augmentation k S v • u`. -/
theorem mul_eq_augmentation_smul (h : Shelf.IsTrivial S) (u v : QuandleRing k S) :
    u * v = augmentation k S v • u := by
  induction v using induction_on with
  | zero => simp
  | add v₁ v₂ ih₁ ih₂ => rw [mul_add, map_add, add_smul, ih₁, ih₂]
  | single y b =>
    induction u using induction_on with
    | zero => simp
    | add u₁ u₂ ih₁ ih₂ => rw [add_mul, smul_add, ih₁, ih₂]
    | single x a =>
      rw [single_mul_single, h y x, augmentation_single, smul_single, mul_comm]

/-- The shelf ring of a trivial shelf is associative. -/
theorem mul_assoc_of_isTrivial (h : Shelf.IsTrivial S) (u v w : QuandleRing k S) :
    (u * v) * w = u * (v * w) := by
  rw [mul_eq_augmentation_smul h u v, mul_eq_augmentation_smul h (augmentation k S v • u) w,
    mul_eq_augmentation_smul h v w, mul_eq_augmentation_smul h u (augmentation k S w • v),
    map_smul, smul_eq_mul, smul_smul]

/-- Over a nontrivial commutative semiring, the quandle ring `QuandleRing k Q` of a quandle `Q` is
associative iff `Q` is a trivial quandle. -/
theorem isAssociative_iff_isTrivial [Nontrivial k] {Q : Type*} [Quandle Q] :
    (∀ u v w : QuandleRing k Q, (u * v) * w = u * (v * w)) ↔ Shelf.IsTrivial Q := by
  refine ⟨fun hassoc x y ↦ ?_, fun h ↦ mul_assoc_of_isTrivial h⟩
  have hbasis := hassoc (of k y) (of k x) (of k x)
  simp only [of_mul_of, Quandle.fix, of_inj] at hbasis
  exact (Rack.left_cancel x).mp hbasis

/-- The shelf ring of a commutative shelf over a commutative semiring is commutative. -/
theorem mul_comm_of_isCommutative (h : Shelf.IsCommutative S) (u v : QuandleRing k S) :
    u * v = v * u := by
  induction u using induction_on with
  | zero => simp
  | add u₁ u₂ ih₁ ih₂ => rw [add_mul, mul_add, ih₁, ih₂]
  | single x a =>
    induction v using induction_on with
    | zero => simp
    | add v₁ v₂ ih₁ ih₂ => rw [mul_add, add_mul, ih₁, ih₂]
    | single y b =>
      rw [single_mul_single, single_mul_single, h y x, mul_comm a b]

/-- Over a nontrivial commutative semiring, `QuandleRing k S` is commutative iff `S` is a
commutative shelf. -/
theorem isCommutative_iff [Nontrivial k] :
    (∀ u v : QuandleRing k S, u * v = v * u) ↔ Shelf.IsCommutative S := by
  refine ⟨fun hcomm x y ↦ ?_, fun h ↦ mul_comm_of_isCommutative h⟩
  have hxy := hcomm (of k y) (of k x)
  simpa only [of_mul_of, of_inj] using hxy

/-- If a shelf `S` satisfies the medial identity `(x ◃ y) ◃ (z ◃ w) = (x ◃ z) ◃ (y ◃ w)`, then
`QuandleRing k S` is medial: `(u * v) * (w * z) = (u * w) * (v * z)`. -/
theorem mul_medial_of_medial
    (h : ∀ x y z w : S, (x ◃ y) ◃ z ◃ w = (x ◃ z) ◃ y ◃ w)
    (u v w z : QuandleRing k S) :
    (u * v) * (w * z) = (u * w) * (v * z) := by
  induction u using induction_on with
  | zero => simp
  | add u₁ u₂ ih₁ ih₂ => simp only [add_mul, ih₁, ih₂]
  | single a r₁ =>
    induction v using induction_on with
    | zero => simp
    | add v₁ v₂ ih₁ ih₂ => simp only [mul_add, add_mul, ih₁, ih₂]
    | single b r₂ =>
      induction w using induction_on with
      | zero => simp
      | add w₁ w₂ ih₁ ih₂ => simp only [mul_add, add_mul, ih₁, ih₂]
      | single c r₃ =>
        induction z using induction_on with
        | zero => simp
        | add z₁ z₂ ih₁ ih₂ => simp only [mul_add, ih₁, ih₂]
        | single d r₄ =>
          simp only [single_mul_single, h d c b a, mul_mul_mul_comm r₁ r₂ r₃ r₄]

/-- Over a nontrivial commutative semiring, `QuandleRing k S` is medial iff `S` satisfies the
medial identity `(x ◃ y) ◃ (z ◃ w) = (x ◃ z) ◃ (y ◃ w)`. -/
theorem isMedial_iff [Nontrivial k] :
    (∀ u v w z : QuandleRing k S, (u * v) * (w * z) = (u * w) * (v * z)) ↔
      ∀ x y z w : S, (x ◃ y) ◃ z ◃ w = (x ◃ z) ◃ y ◃ w := by
  refine ⟨fun hmed x y z w ↦ ?_, fun h ↦ mul_medial_of_medial h⟩
  have hbasis := hmed (of k w) (of k z) (of k y) (of k x)
  simpa only [of_mul_of, of_inj] using hbasis

/-- Over a nontrivial commutative semiring, the rack ring `QuandleRing k R` is medial iff `R` is
medial (`Rack.IsAbelian R`). -/
theorem isMedial_iff_isAbelian [Nontrivial k] {R : Type*} [Rack R] :
    (∀ u v w z : QuandleRing k R, (u * v) * (w * z) = (u * w) * (v * z)) ↔ Rack.IsAbelian R :=
  isMedial_iff

end AlgebraicProperties

/-! ### Nontrivial Witnesses -/

section Witnesses

private theorem witness_trivial_bool :
    Nontrivial (QuandleRing ℚ (Shelf.Trivial Bool)) ∧
    (∀ u v w : QuandleRing ℚ (Shelf.Trivial Bool), (u * v) * w = u * (v * w)) ∧
    ¬ (∀ u v : QuandleRing ℚ (Shelf.Trivial Bool), u * v = v * u) ∧
    (∀ u v w z : QuandleRing ℚ (Shelf.Trivial Bool), (u * v) * (w * z) = (u * w) * (v * z)) :=
  ⟨inferInstance,
    isAssociative_iff_isTrivial.mpr (Shelf.Trivial.isTrivial Bool),
    fun h ↦ Shelf.not_isCommutative_trivial_of_nontrivial (isCommutative_iff.mp h),
    isMedial_iff_isAbelian.mpr (Shelf.Trivial.isTrivial Bool).isAbelian⟩

private theorem witness_dihedral_three :
    Nontrivial (QuandleRing ℚ (Quandle.Dihedral 3)) ∧
    ¬ (∀ u v w : QuandleRing ℚ (Quandle.Dihedral 3), (u * v) * w = u * (v * w)) ∧
    (∀ u v : QuandleRing ℚ (Quandle.Dihedral 3), u * v = v * u) ∧
    (∀ u v w z : QuandleRing ℚ (Quandle.Dihedral 3), (u * v) * (w * z) = (u * w) * (v * z)) := by
  refine ⟨inferInstance, fun h ↦ ?_,
    isCommutative_iff.mpr Quandle.isCommutative_dihedral_three,
    isMedial_iff_isAbelian.mpr (Quandle.isAbelian_dihedral 3)⟩
  have htriv : Shelf.IsTrivial (Quandle.Dihedral 3) := isAssociative_iff_isTrivial.mp h
  have h01 := congrArg Quandle.Dihedral.toZMod
    (htriv (Quandle.Dihedral.ofZMod 0) (Quandle.Dihedral.ofZMod 1))
  simp only [Quandle.Dihedral.toZMod_act, Quandle.Dihedral.toZMod_ofZMod] at h01
  exact absurd h01 (by decide)

private theorem witness_conj_perm_fin3 :
    Nontrivial (QuandleRing ℚ (Quandle.Conj (Equiv.Perm (Fin 3)))) ∧
    ¬ (∀ u v w : QuandleRing ℚ (Quandle.Conj (Equiv.Perm (Fin 3))), (u * v) * w = u * (v * w)) ∧
    ¬ (∀ u v : QuandleRing ℚ (Quandle.Conj (Equiv.Perm (Fin 3))), u * v = v * u) ∧
    ¬ (∀ u v w z : QuandleRing ℚ (Quandle.Conj (Equiv.Perm (Fin 3))),
      (u * v) * (w * z) = (u * w) * (v * z)) := by
  have hnotab : ¬ Rack.IsAbelian (Quandle.Conj (Equiv.Perm (Fin 3))) :=
    Quandle.not_isAbelian_conj_perm_fin3
  refine ⟨inferInstance, fun h ↦ hnotab (isAssociative_iff_isTrivial.mp h).isAbelian,
    fun h ↦ ?_, fun h ↦ hnotab (isMedial_iff_isAbelian.mp h)⟩
  have hcomm : Shelf.IsCommutative (Quandle.Conj (Equiv.Perm (Fin 3))) := isCommutative_iff.mp h
  have hlat : Shelf.IsLatin (Quandle.Conj (Equiv.Perm (Fin 3))) := hcomm.isLatin
  exact Quandle.not_isConnected_conj_perm_fin3 hlat.isConnected

end Witnesses

end QuandleRing

end PaperLib
