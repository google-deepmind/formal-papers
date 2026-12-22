module

public import PaperLib.Algebra.Superalgebra.Hom
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct

/-!
# Graded Ring and Algebra Equivalences

This module develops bundled graded semiring equivalences (`GradedRingEquiv`, written
`𝒜 ≃+*ᵍ ℬ`), bundled graded `R`-algebra equivalences (`GradedAlgEquiv`, written `𝒜 ≃ₐᵍ[R] ℬ`),
automatic inverse homogeneity for internal gradings, componentwise additive/linear/degree-zero
isomorphisms, and scalar extension along commutative `R`-algebras:

1. **Automatic inverse homogeneity**: any semiring equivalence `e : A ≃+* B` or `R`-algebra
   equivalence `e : A ≃ₐ[R] B` between internally `ι`-graded rings or `R`-algebras that maps `𝒜 i`
   into `ℬ i` for every `i : ι` automatically maps `ℬ i` into `𝒜 i` along `e.symm`, so
   `e x ∈ ℬ i ↔ x ∈ 𝒜 i`.
2. **Bundled `GradedRingEquiv` (`𝒜 ≃+*ᵍ ℬ`) and `GradedAlgEquiv` (`𝒜 ≃ₐᵍ[R] ℬ`)**: `EquivLike`,
   `FunLike`, `GradedEquivLike`, `GradedFunLike`, `RingEquivClass` / `AlgEquivClass`, `refl`,
   `symm`, `trans`, automorphism `Group` instances on `𝒜 ≃+*ᵍ 𝒜` and `𝒜 ≃ₐᵍ[R] 𝒜`, constructors
   `ofGraded` and `ofBijective`, componentwise equivalences `gradedAddEquiv`, `gradedZeroRingEquiv`,
   `gradedLinearEquiv`, and `gradedZeroAlgEquiv` (bridged to
   `PaperLib.GradedAlgHom.gradeZeroAlgHom`),
   intertwining with `DirectSum.decomposeRingEquiv` and `DirectSum.decomposeAlgEquiv`, and
   tensor-product base change `GradedAlgEquiv.baseChange`.

## Main declarations

- `RingEquiv.symm_map_mem_of_graded`, `RingEquiv.map_mem_iff_of_graded`,
  `AlgEquiv.symm_map_mem_of_graded`, `AlgEquiv.map_mem_iff_of_graded`: automatic inverse
  homogeneity for internal gradings.
- `GradedRingEquiv`, `GradedRingEquiv.ofGraded`, `GradedRingEquiv.ofBijective`,
  `GradedRingEquiv.gradedAddEquiv`, `GradedRingEquiv.gradedZeroRingEquiv`: bundled graded semiring
  equivalences and component isomorphisms.
- `GradedAlgEquiv`, `GradedAlgEquiv.ofBijective`, `GradedAlgEquiv.gradedLinearEquiv`,
  `GradedAlgEquiv.gradedZeroAlgEquiv`, `GradedAlgEquiv.baseChange`: bundled graded `R`-algebra
  equivalences, component isomorphisms, and scalar extension.

## References

* Laia Amorós, Oleksandra Gasanova, Laura Jakobsson, *A machine learning approach to commutative
  algebra: Distinguishing table vs non-table ideals*, arXiv:2109.11417 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped GradedAlgebra

/-! ### Automatic inverse homogeneity for internal gradings -/

section AutomaticInverseHomogeneity

section RingEquiv
variable {ι A B σ τ : Type*} [DecidableEq ι] [AddMonoid ι]
  [Semiring A] [Semiring B] [SetLike σ A] [SetLike τ B]
  [AddSubmonoidClass σ A] [AddSubmonoidClass τ B]
  (𝒜 : ι → σ) (ℬ : ι → τ) [GradedRing 𝒜] [GradedRing ℬ]

/-- If a semiring equivalence `e : A ≃+* B` between internally `ι`-graded semirings maps `𝒜 i` into
`ℬ i` for every `i : ι`, then its inverse `e.symm` automatically maps `ℬ i` into `𝒜 i` for every
`i : ι`. -/
theorem RingEquiv.symm_map_mem_of_graded (e : A ≃+* B)
    (he : ∀ ⦃i : ι⦄ ⦃x : A⦄, x ∈ 𝒜 i → e x ∈ ℬ i) {i : ι} {y : B} (hy : y ∈ ℬ i) :
    e.symm y ∈ 𝒜 i := by
  let f : 𝒜 →+*ᵍ ℬ := { toRingHom := e.toRingHom, map_mem := fun hx ↦ he hx }
  have hdecomp : f (DirectSum.decompose 𝒜 (e.symm y) i) = f (e.symm y) := by
    rw [f.map_directSumDecompose]
    change (DirectSum.decompose ℬ (e (e.symm y)) i : B) = e (e.symm y)
    rw [e.apply_symm_apply, DirectSum.decompose_of_mem_same ℬ hy]
  have heq : (DirectSum.decompose 𝒜 (e.symm y) i : A) = e.symm y := e.injective hdecomp
  exact heq ▸ SetLike.coe_mem _

/-- A forward grade-preserving semiring equivalence `e : A ≃+* B` between internally `ι`-graded
semirings satisfies `e x ∈ ℬ i ↔ x ∈ 𝒜 i` for all `x : A` and `i : ι`. -/
theorem RingEquiv.map_mem_iff_of_graded (e : A ≃+* B)
    (he : ∀ ⦃i : ι⦄ ⦃x : A⦄, x ∈ 𝒜 i → e x ∈ ℬ i) {i : ι} {x : A} :
    e x ∈ ℬ i ↔ x ∈ 𝒜 i :=
  ⟨fun hx ↦ e.symm_apply_apply x ▸ e.symm_map_mem_of_graded 𝒜 ℬ he hx, fun hx ↦ he hx⟩

end RingEquiv

section AlgEquiv
variable {ι R A B : Type*} [DecidableEq ι] [AddMonoid ι]
  [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]
  (𝒜 : ι → Submodule R A) (ℬ : ι → Submodule R B) [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

/-- If an `R`-algebra equivalence `e : A ≃ₐ[R] B` between internally `ι`-graded `R`-algebras maps
`𝒜 i` into `ℬ i` for every `i : ι`, then its inverse `e.symm` automatically maps `ℬ i` into `𝒜 i`
for every `i : ι`. -/
theorem AlgEquiv.symm_map_mem_of_graded (e : A ≃ₐ[R] B)
    (he : ∀ ⦃i : ι⦄ ⦃x : A⦄, x ∈ 𝒜 i → e x ∈ ℬ i) {i : ι} {y : B} (hy : y ∈ ℬ i) :
    e.symm y ∈ 𝒜 i :=
  e.toRingEquiv.symm_map_mem_of_graded 𝒜 ℬ he hy

/-- A forward grade-preserving `R`-algebra equivalence `e : A ≃ₐ[R] B` between internally
`ι`-graded `R`-algebras satisfies `e x ∈ ℬ i ↔ x ∈ 𝒜 i` for all `x : A` and `i : ι`. -/
theorem AlgEquiv.map_mem_iff_of_graded (e : A ≃ₐ[R] B)
    (he : ∀ ⦃i : ι⦄ ⦃x : A⦄, x ∈ 𝒜 i → e x ∈ ℬ i) {i : ι} {x : A} :
    e x ∈ ℬ i ↔ x ∈ 𝒜 i :=
  e.toRingEquiv.map_mem_iff_of_graded 𝒜 ℬ he

end AlgEquiv

end AutomaticInverseHomogeneity

/-! ### Bundled graded semiring equivalences (`GradedRingEquiv`) -/

section GradedRingEquivSection

section SetLike
variable {ι A B C σ τ ψ : Type*}
  [Semiring A] [Semiring B] [Semiring C]
  [SetLike σ A] [SetLike τ B] [SetLike ψ C]

/-- Bundled graded (semi)ring equivalences between indexed `SetLike` families `𝒜` and `ℬ`,
denoted `𝒜 ≃+*ᵍ ℬ`. -/
structure GradedRingEquiv (𝒜 : ι → σ) (ℬ : ι → τ) extends A ≃+* B, 𝒜 →+*ᵍ ℬ where
  /-- The inverse map sends each component `ℬ i` into `𝒜 i`. -/
  protected inv_map_mem {i : ι} {y : B} : y ∈ ℬ i → invFun y ∈ 𝒜 i

/-- Reinterpret a graded (semi)ring equivalence as a graded (semi)ring homomorphism. -/
add_decl_doc GradedRingEquiv.toGradedRingHom

@[inherit_doc]
scoped[GradedAlgebra] notation:25 𝒜 " ≃+*ᵍ " ℬ => GradedRingEquiv 𝒜 ℬ

namespace GradedRingEquiv

variable {𝒜 : ι → σ} {ℬ : ι → τ} {𝒞 : ι → ψ}

/-- Equivalence-like structure on `𝒜 ≃+*ᵍ ℬ`. -/
instance instEquivLike : EquivLike (𝒜 ≃+*ᵍ ℬ) A B where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e f h₁ _ := by
    rcases e with ⟨⟨⟨_, _, _, _⟩, _, _⟩, _, _, _, _⟩
    rcases f with ⟨⟨⟨_, _, _, _⟩, _, _⟩, _, _, _, _⟩
    congr

/-- Function-like structure on `𝒜 ≃+*ᵍ ℬ`. -/
instance instFunLike : FunLike (𝒜 ≃+*ᵍ ℬ) A B where
  coe := DFunLike.coe
  coe_injective := DFunLike.coe_injective

/-- Semiring equivalence class instance on `𝒜 ≃+*ᵍ ℬ`. -/
instance instRingEquivClass : RingEquivClass (𝒜 ≃+*ᵍ ℬ) A B where
  map_add e := e.map_add'
  map_mul e := e.map_mul'

/-- Graded equivalence class instance on `𝒜 ≃+*ᵍ ℬ` (which also supplies `GradedFunLike`). -/
instance instGradedEquivLike : GradedEquivLike (𝒜 ≃+*ᵍ ℬ) 𝒜 ℬ where
  map_mem_iff e {_ x} := ⟨fun hx ↦ e.left_inv x ▸ e.inv_map_mem hx, fun hx ↦ e.map_mem hx⟩

attribute [coe] GradedRingEquiv.toRingEquiv

/-- Coercion from `𝒜 ≃+*ᵍ ℬ` to `A ≃+* B`. -/
instance instCoeOutRingEquiv : CoeOut (𝒜 ≃+*ᵍ ℬ) (A ≃+* B) := ⟨toRingEquiv⟩

/-- Coercing `e.toRingEquiv` to a function agrees with coercing `e`. -/
@[simp] theorem coe_toRingEquiv (e : 𝒜 ≃+*ᵍ ℬ) : ⇑e.toRingEquiv = e := rfl

/-- Coercing `e.toGradedRingHom` to a function agrees with coercing `e`. -/
@[simp] theorem coe_toGradedRingHom (e : 𝒜 ≃+*ᵍ ℬ) : ⇑e.toGradedRingHom = e := rfl

/-- Applying `e.toGradedRingHom` agrees with applying `e`. -/
@[simp] theorem toGradedRingHom_apply (e : 𝒜 ≃+*ᵍ ℬ) (x : A) : e.toGradedRingHom x = e x := rfl

/-- The underlying `RingHom` of `e.toGradedRingHom` agrees with that of `e.toRingEquiv`. -/
@[simp] theorem toRingHom_toGradedRingHom (e : 𝒜 ≃+*ᵍ ℬ) :
    e.toGradedRingHom.toRingHom = e.toRingEquiv.toRingHom := rfl

/-- Two graded semiring equivalences are equal if they agree pointwise. -/
@[ext] theorem ext {e f : 𝒜 ≃+*ᵍ ℬ} (h : ∀ x, e x = f x) : e = f := DFunLike.ext e f h

/-- Forgetting the grading to `A ≃+* B` is injective. -/
theorem toRingEquiv_injective : Function.Injective (toRingEquiv : (𝒜 ≃+*ᵍ ℬ) → A ≃+* B) :=
  fun _ _ h ↦ ext <| RingEquiv.congr_fun h

/-- Forgetting the inverse to `𝒜 →+*ᵍ ℬ` is injective. -/
theorem toGradedRingHom_injective :
    Function.Injective (toGradedRingHom : (𝒜 ≃+*ᵍ ℬ) → 𝒜 →+*ᵍ ℬ) :=
  fun _ _ h ↦ ext <| GradedRingHom.congr_fun h

/-- A graded semiring equivalence maps `x` into `ℬ i` if and only if `x ∈ 𝒜 i`. -/
@[simp] theorem map_mem_iff (e : 𝒜 ≃+*ᵍ ℬ) {i : ι} {x : A} : e x ∈ ℬ i ↔ x ∈ 𝒜 i :=
  Graded.map_mem_iff e

variable (𝒜) in
/-- Identity graded semiring equivalence on `𝒜`. -/
@[refl]
def refl : 𝒜 ≃+*ᵍ 𝒜 :=
  { RingEquiv.refl A, GradedRingHom.id 𝒜 with inv_map_mem := fun h ↦ h }

/-- Unfolding lemma for `GradedRingEquiv.refl`. -/
theorem refl_def :
    GradedRingEquiv.refl 𝒜 =
      { RingEquiv.refl A, GradedRingHom.id 𝒜 with inv_map_mem := fun h ↦ h } := rfl

/-- The identity graded semiring equivalence acts as the identity on elements. -/
@[simp, grind =] theorem refl_apply (x : A) : GradedRingEquiv.refl 𝒜 x = x := rfl

/-- The coerced function of `GradedRingEquiv.refl 𝒜` is `id`. -/
@[simp] theorem coe_refl : ⇑(GradedRingEquiv.refl 𝒜) = _root_.id := rfl

/-- The underlying `RingEquiv` of `GradedRingEquiv.refl 𝒜` is `RingEquiv.refl A`. -/
@[simp] theorem refl_toRingEquiv : (GradedRingEquiv.refl 𝒜).toRingEquiv = RingEquiv.refl A := rfl

/-- The underlying `GradedRingHom` of `GradedRingEquiv.refl 𝒜` is `GradedRingHom.id 𝒜`. -/
@[simp] theorem refl_toGradedRingHom :
    (GradedRingEquiv.refl 𝒜).toGradedRingHom = GradedRingHom.id 𝒜 := rfl

/-- Inverse graded semiring equivalence `ℬ ≃+*ᵍ 𝒜` of `e : 𝒜 ≃+*ᵍ ℬ`. -/
@[symm]
def symm (e : 𝒜 ≃+*ᵍ ℬ) : ℬ ≃+*ᵍ 𝒜 :=
  { e.toRingEquiv.symm, e.toRingEquiv.symm.toRingHom with
    map_mem := fun h ↦ e.inv_map_mem h
    inv_map_mem := fun h ↦ e.map_mem h }

/-- Unfolding lemma for `GradedRingEquiv.symm`. -/
theorem symm_def (e : 𝒜 ≃+*ᵍ ℬ) :
    GradedRingEquiv.symm e =
      { e.toRingEquiv.symm, e.toRingEquiv.symm.toRingHom with
        map_mem := fun h ↦ e.inv_map_mem h
        inv_map_mem := fun h ↦ e.map_mem h } := rfl

/-- The inverse graded semiring homomorphism `ℬ →+*ᵍ 𝒜` associated with `e : 𝒜 ≃+*ᵍ ℬ`. -/
def symmToGradedRingHom (e : 𝒜 ≃+*ᵍ ℬ) : ℬ →+*ᵍ 𝒜 :=
  (GradedRingEquiv.symm e).toGradedRingHom

/-- Unfolding lemma for `GradedRingEquiv.symmToGradedRingHom`. -/
theorem symmToGradedRingHom_def (e : 𝒜 ≃+*ᵍ ℬ) :
    e.symmToGradedRingHom = (GradedRingEquiv.symm e).toGradedRingHom := rfl

/-- Applying `e.symmToGradedRingHom` agrees with applying `e.symm`. -/
@[simp, grind =] theorem symmToGradedRingHom_apply (e : 𝒜 ≃+*ᵍ ℬ) (y : B) :
    e.symmToGradedRingHom y = GradedRingEquiv.symm e y := rfl

/-- The underlying `RingEquiv` of `e.symm` is `e.toRingEquiv.symm`. -/
@[simp] theorem symm_toRingEquiv (e : 𝒜 ≃+*ᵍ ℬ) :
    (GradedRingEquiv.symm e).toRingEquiv = e.toRingEquiv.symm := rfl

/-- Coercing `e.toRingEquiv.symm` to a function agrees with coercing `e.symm`. -/
@[simp] theorem coe_symm_toRingEquiv (e : 𝒜 ≃+*ᵍ ℬ) :
    ⇑e.toRingEquiv.symm = ⇑(GradedRingEquiv.symm e) := rfl

/-- Taking the inverse of a graded semiring equivalence twice returns the original equivalence. -/
@[simp, grind =] theorem symm_symm (e : 𝒜 ≃+*ᵍ ℬ) :
    GradedRingEquiv.symm (GradedRingEquiv.symm e) = e := rfl

/-- Applying `e` after `e.symm` yields the identity on `B`. -/
@[simp, grind =] theorem apply_symm_apply (e : 𝒜 ≃+*ᵍ ℬ) (y : B) :
    e (GradedRingEquiv.symm e y) = y := e.toRingEquiv.apply_symm_apply y

/-- Applying `e.symm` after `e` yields the identity on `A`. -/
@[simp, grind =] theorem symm_apply_apply (e : 𝒜 ≃+*ᵍ ℬ) (x : A) :
    GradedRingEquiv.symm e (e x) = x := e.toRingEquiv.symm_apply_apply x

/-- The inverse of the identity graded semiring equivalence is itself. -/
@[simp] theorem symm_refl :
    GradedRingEquiv.symm (GradedRingEquiv.refl 𝒜) = GradedRingEquiv.refl 𝒜 := rfl

/-- Composition `e₁.trans e₂ : 𝒜 ≃+*ᵍ 𝒞` of graded semiring equivalences (`x ↦ e₂ (e₁ x)`). -/
@[trans]
def trans (e₁ : 𝒜 ≃+*ᵍ ℬ) (e₂ : ℬ ≃+*ᵍ 𝒞) : 𝒜 ≃+*ᵍ 𝒞 :=
  { e₁.toRingEquiv.trans e₂.toRingEquiv, e₂.toGradedRingHom.comp e₁.toGradedRingHom with
    inv_map_mem := fun h ↦ e₁.inv_map_mem (e₂.inv_map_mem h) }

/-- Unfolding lemma for `GradedRingEquiv.trans`. -/
theorem trans_def (e₁ : 𝒜 ≃+*ᵍ ℬ) (e₂ : ℬ ≃+*ᵍ 𝒞) :
    GradedRingEquiv.trans e₁ e₂ =
      { e₁.toRingEquiv.trans e₂.toRingEquiv, e₂.toGradedRingHom.comp e₁.toGradedRingHom with
        inv_map_mem := fun h ↦ e₁.inv_map_mem (e₂.inv_map_mem h) } := rfl

/-- Applying the composition `e₁.trans e₂` evaluates `e₂ (e₁ x)`. -/
@[simp, grind =] theorem trans_apply (e₁ : 𝒜 ≃+*ᵍ ℬ) (e₂ : ℬ ≃+*ᵍ 𝒞) (x : A) :
    GradedRingEquiv.trans e₁ e₂ x = e₂ (e₁ x) := rfl

/-- Coercing `e₁.trans e₂` to a function gives `e₂ ∘ e₁`. -/
@[simp] theorem coe_trans (e₁ : 𝒜 ≃+*ᵍ ℬ) (e₂ : ℬ ≃+*ᵍ 𝒞) :
    ⇑(GradedRingEquiv.trans e₁ e₂) = e₂ ∘ e₁ := rfl

/-- The underlying `RingEquiv` of `e₁.trans e₂` is `e₁.toRingEquiv.trans e₂.toRingEquiv`. -/
@[simp] theorem trans_toRingEquiv (e₁ : 𝒜 ≃+*ᵍ ℬ) (e₂ : ℬ ≃+*ᵍ 𝒞) :
    (GradedRingEquiv.trans e₁ e₂).toRingEquiv = e₁.toRingEquiv.trans e₂.toRingEquiv := rfl

/-- The underlying `GradedRingHom` of `e₁.trans e₂` is
`e₂.toGradedRingHom.comp e₁.toGradedRingHom`. -/
@[simp] theorem trans_toGradedRingHom (e₁ : 𝒜 ≃+*ᵍ ℬ) (e₂ : ℬ ≃+*ᵍ 𝒞) :
    (GradedRingEquiv.trans e₁ e₂).toGradedRingHom =
      e₂.toGradedRingHom.comp e₁.toGradedRingHom := rfl

/-- Composing the identity equivalence on the left with `e` yields `e`. -/
@[simp] theorem refl_trans (e : 𝒜 ≃+*ᵍ ℬ) :
    GradedRingEquiv.trans (GradedRingEquiv.refl 𝒜) e = e := ext fun _ ↦ rfl

/-- Composing `e` on the right with the identity equivalence yields `e`. -/
@[simp] theorem trans_refl (e : 𝒜 ≃+*ᵍ ℬ) :
    GradedRingEquiv.trans e (GradedRingEquiv.refl ℬ) = e := ext fun _ ↦ rfl

/-- Applying the inverse of `e₁.trans e₂` evaluates `e₁.symm (e₂.symm z)`. -/
@[simp, grind =] theorem symm_trans_apply (e₁ : 𝒜 ≃+*ᵍ ℬ) (e₂ : ℬ ≃+*ᵍ 𝒞) (z : C) :
    GradedRingEquiv.symm (GradedRingEquiv.trans e₁ e₂) z =
      GradedRingEquiv.symm e₁ (GradedRingEquiv.symm e₂ z) := rfl

/-- The inverse of `e₁.trans e₂` is `e₂.symm.trans e₁.symm`. -/
@[simp] theorem symm_trans (e₁ : 𝒜 ≃+*ᵍ ℬ) (e₂ : ℬ ≃+*ᵍ 𝒞) :
    GradedRingEquiv.symm (GradedRingEquiv.trans e₁ e₂) =
      GradedRingEquiv.trans (GradedRingEquiv.symm e₂) (GradedRingEquiv.symm e₁) := rfl

/-- Composing `e` with `e.symm` yields the identity equivalence on `𝒜`. -/
@[simp] theorem self_trans_symm (e : 𝒜 ≃+*ᵍ ℬ) :
    GradedRingEquiv.trans e (GradedRingEquiv.symm e) = GradedRingEquiv.refl 𝒜 :=
  ext fun x ↦ symm_apply_apply e x

/-- Composing `e.symm` with `e` yields the identity equivalence on `ℬ`. -/
@[simp] theorem symm_trans_self (e : 𝒜 ≃+*ᵍ ℬ) :
    GradedRingEquiv.trans (GradedRingEquiv.symm e) e = GradedRingEquiv.refl ℬ :=
  ext fun y ↦ apply_symm_apply e y

/-- Composing `e.toGradedRingHom` with `e.symmToGradedRingHom` yields the identity on `ℬ`. -/
@[simp] theorem toGradedRingHom_comp_symm (e : 𝒜 ≃+*ᵍ ℬ) :
    e.toGradedRingHom.comp e.symmToGradedRingHom = GradedRingHom.id ℬ :=
  GradedRingHom.ext fun y ↦ apply_symm_apply e y

/-- Composing `e.symmToGradedRingHom` with `e.toGradedRingHom` yields the identity on `𝒜`. -/
@[simp] theorem symm_comp_toGradedRingHom (e : 𝒜 ≃+*ᵍ ℬ) :
    e.symmToGradedRingHom.comp e.toGradedRingHom = GradedRingHom.id 𝒜 :=
  GradedRingHom.ext fun x ↦ symm_apply_apply e x

/-- Automorphism group structure on `𝒜 ≃+*ᵍ 𝒜` with multiplication `(e₁ * e₂) x = e₁ (e₂ x)`. -/
instance instGroup : Group (𝒜 ≃+*ᵍ 𝒜) where
  mul e₁ e₂ := GradedRingEquiv.trans e₂ e₁
  one := GradedRingEquiv.refl 𝒜
  inv := GradedRingEquiv.symm
  mul_assoc _ _ _ := rfl
  one_mul _ := ext fun _ ↦ rfl
  mul_one _ := ext fun _ ↦ rfl
  inv_mul_cancel e := ext fun x ↦ symm_apply_apply e x

/-- The identity element of `𝒜 ≃+*ᵍ 𝒜` is `GradedRingEquiv.refl 𝒜`. -/
theorem one_def : (1 : 𝒜 ≃+*ᵍ 𝒜) = GradedRingEquiv.refl 𝒜 := rfl

/-- Multiplication in `𝒜 ≃+*ᵍ 𝒜` is reverse composition `GradedRingEquiv.trans e₂ e₁`. -/
theorem mul_def (e₁ e₂ : 𝒜 ≃+*ᵍ 𝒜) : e₁ * e₂ = GradedRingEquiv.trans e₂ e₁ := rfl

/-- Inversion in `𝒜 ≃+*ᵍ 𝒜` is `GradedRingEquiv.symm`. -/
theorem inv_def (e : 𝒜 ≃+*ᵍ 𝒜) : e⁻¹ = GradedRingEquiv.symm e := rfl

/-- The identity automorphism acts as the identity on elements of `A`. -/
@[simp, grind =] theorem one_apply (x : A) : (1 : 𝒜 ≃+*ᵍ 𝒜) x = x := rfl

/-- Product of automorphisms acts by composition `(e₁ * e₂) x = e₁ (e₂ x)`. -/
@[simp, grind =] theorem mul_apply (e₁ e₂ : 𝒜 ≃+*ᵍ 𝒜) (x : A) : (e₁ * e₂) x = e₁ (e₂ x) := rfl

/-- Inverse automorphism acts as `GradedRingEquiv.symm`. -/
@[simp, grind =] theorem inv_apply (e : 𝒜 ≃+*ᵍ 𝒜) (x : A) :
    e⁻¹ x = GradedRingEquiv.symm e x := rfl

/-- Additive isomorphism `↥(𝒜 i) ≃+ ↥(ℬ i)` induced on the `i`-th component by `e : 𝒜 ≃+*ᵍ ℬ`. -/
def gradedAddEquiv [AddSubmonoidClass σ A] [AddSubmonoidClass τ B]
    (e : 𝒜 ≃+*ᵍ ℬ) (i : ι) : ↥(𝒜 i) ≃+ ↥(ℬ i) where
  __ := e.toGradedRingHom.gradedAddHom i
  invFun := (GradedRingEquiv.symm e).toGradedRingHom.gradedAddHom i
  left_inv x := Subtype.ext (symm_apply_apply e x.val)
  right_inv y := Subtype.ext (apply_symm_apply e y.val)

/-- Unfolding lemma for `GradedRingEquiv.gradedAddEquiv`. -/
theorem gradedAddEquiv_def [AddSubmonoidClass σ A] [AddSubmonoidClass τ B]
    (e : 𝒜 ≃+*ᵍ ℬ) (i : ι) :
    e.gradedAddEquiv i =
      { e.toGradedRingHom.gradedAddHom i with
        invFun := (GradedRingEquiv.symm e).toGradedRingHom.gradedAddHom i
        left_inv := fun x ↦ Subtype.ext (symm_apply_apply e x.val)
        right_inv := fun y ↦ Subtype.ext (apply_symm_apply e y.val) } := rfl

/-- Coercing `e.gradedAddEquiv i x` to `B` agrees with applying `e` to `x`. -/
@[simp, grind =] theorem coe_gradedAddEquiv_apply [AddSubmonoidClass σ A] [AddSubmonoidClass τ B]
    (e : 𝒜 ≃+*ᵍ ℬ) (i : ι) (x : ↥(𝒜 i)) : (e.gradedAddEquiv i x : B) = e x := rfl

/-- Coercing `(e.gradedAddEquiv i).symm y` to `A` agrees with applying `e.symm` to `y`. -/
@[simp, grind =] theorem coe_gradedAddEquiv_symm_apply [AddSubmonoidClass σ A]
    [AddSubmonoidClass τ B] (e : 𝒜 ≃+*ᵍ ℬ) (i : ι) (y : ↥(ℬ i)) :
    ((e.gradedAddEquiv i).symm y : A) = GradedRingEquiv.symm e y := rfl

/-- The inverse of `e.gradedAddEquiv i` is `e.symm.gradedAddEquiv i`. -/
@[simp] theorem gradedAddEquiv_symm [AddSubmonoidClass σ A] [AddSubmonoidClass τ B]
    (e : 𝒜 ≃+*ᵍ ℬ) (i : ι) :
    (e.gradedAddEquiv i).symm = (GradedRingEquiv.symm e).gradedAddEquiv i := rfl

/-- The identity equivalence induces the identity `AddEquiv` on every component `𝒜 i`. -/
@[simp] theorem gradedAddEquiv_refl [AddSubmonoidClass σ A] (i : ι) :
    (GradedRingEquiv.refl 𝒜).gradedAddEquiv i = AddEquiv.refl ↥(𝒜 i) := AddEquiv.ext fun _ ↦ rfl

/-- `gradedAddEquiv` preserves composition of graded semiring equivalences. -/
@[simp] theorem gradedAddEquiv_trans [AddSubmonoidClass σ A] [AddSubmonoidClass τ B]
    [AddSubmonoidClass ψ C] (e₁ : 𝒜 ≃+*ᵍ ℬ) (e₂ : ℬ ≃+*ᵍ 𝒞) (i : ι) :
    (GradedRingEquiv.trans e₁ e₂).gradedAddEquiv i =
      (e₁.gradedAddEquiv i).trans (e₂.gradedAddEquiv i) := AddEquiv.ext fun _ ↦ rfl

/-- Semiring isomorphism `↥(𝒜 0) ≃+* ↥(ℬ 0)` induced on degree `0` by `e : 𝒜 ≃+*ᵍ ℬ`. -/
def gradedZeroRingEquiv [AddSubmonoidClass σ A] [AddSubmonoidClass τ B] [AddMonoid ι]
    [SetLike.GradedMonoid 𝒜] [SetLike.GradedMonoid ℬ] (e : 𝒜 ≃+*ᵍ ℬ) : ↥(𝒜 0) ≃+* ↥(ℬ 0) :=
  { e.gradedAddEquiv 0, e.toGradedRingHom.gradedZeroRingHom with }

/-- Unfolding lemma for `GradedRingEquiv.gradedZeroRingEquiv`. -/
theorem gradedZeroRingEquiv_def [AddSubmonoidClass σ A] [AddSubmonoidClass τ B] [AddMonoid ι]
    [SetLike.GradedMonoid 𝒜] [SetLike.GradedMonoid ℬ] (e : 𝒜 ≃+*ᵍ ℬ) :
    e.gradedZeroRingEquiv =
      { e.gradedAddEquiv 0, e.toGradedRingHom.gradedZeroRingHom with } := rfl

/-- Coercing `e.gradedZeroRingEquiv x` to `B` agrees with applying `e` to `x`. -/
@[simp, grind =] theorem coe_gradedZeroRingEquiv_apply [AddSubmonoidClass σ A]
    [AddSubmonoidClass τ B] [AddMonoid ι] [SetLike.GradedMonoid 𝒜] [SetLike.GradedMonoid ℬ]
    (e : 𝒜 ≃+*ᵍ ℬ) (x : ↥(𝒜 0)) : (e.gradedZeroRingEquiv x : B) = e x := rfl

/-- Coercing `e.gradedZeroRingEquiv.symm y` to `A` agrees with applying `e.symm` to `y`. -/
@[simp, grind =] theorem coe_gradedZeroRingEquiv_symm_apply [AddSubmonoidClass σ A]
    [AddSubmonoidClass τ B] [AddMonoid ι] [SetLike.GradedMonoid 𝒜] [SetLike.GradedMonoid ℬ]
    (e : 𝒜 ≃+*ᵍ ℬ) (y : ↥(ℬ 0)) :
    (e.gradedZeroRingEquiv.symm y : A) = GradedRingEquiv.symm e y := rfl

/-- The underlying `RingHom` of `e.gradedZeroRingEquiv` is `e.toGradedRingHom.gradedZeroRingHom`. -/
@[simp] theorem toRingHom_gradedZeroRingEquiv [AddSubmonoidClass σ A] [AddSubmonoidClass τ B]
    [AddMonoid ι] [SetLike.GradedMonoid 𝒜] [SetLike.GradedMonoid ℬ] (e : 𝒜 ≃+*ᵍ ℬ) :
    (e.gradedZeroRingEquiv : ↥(𝒜 0) →+* ↥(ℬ 0)) = e.toGradedRingHom.gradedZeroRingHom := rfl

/-- The inverse of `e.gradedZeroRingEquiv` is `e.symm.gradedZeroRingEquiv`. -/
@[simp] theorem gradedZeroRingEquiv_symm [AddSubmonoidClass σ A] [AddSubmonoidClass τ B]
    [AddMonoid ι] [SetLike.GradedMonoid 𝒜] [SetLike.GradedMonoid ℬ] (e : 𝒜 ≃+*ᵍ ℬ) :
    e.gradedZeroRingEquiv.symm = (GradedRingEquiv.symm e).gradedZeroRingEquiv := rfl

/-- The identity equivalence induces the identity `RingEquiv` on the degree-`0` subsemiring. -/
@[simp] theorem gradedZeroRingEquiv_refl [AddSubmonoidClass σ A] [AddMonoid ι]
    [SetLike.GradedMonoid 𝒜] :
    (GradedRingEquiv.refl 𝒜).gradedZeroRingEquiv = RingEquiv.refl ↥(𝒜 0) :=
  RingEquiv.ext fun _ ↦ rfl

/-- `gradedZeroRingEquiv` preserves composition of graded semiring equivalences. -/
@[simp] theorem gradedZeroRingEquiv_trans [AddSubmonoidClass σ A] [AddSubmonoidClass τ B]
    [AddSubmonoidClass ψ C] [AddMonoid ι] [SetLike.GradedMonoid 𝒜] [SetLike.GradedMonoid ℬ]
    [SetLike.GradedMonoid 𝒞] (e₁ : 𝒜 ≃+*ᵍ ℬ) (e₂ : ℬ ≃+*ᵍ 𝒞) :
    (GradedRingEquiv.trans e₁ e₂).gradedZeroRingEquiv =
      e₁.gradedZeroRingEquiv.trans e₂.gradedZeroRingEquiv := RingEquiv.ext fun _ ↦ rfl

end GradedRingEquiv

end SetLike

section InternalGradedRing
variable {ι A B σ τ : Type*} [DecidableEq ι] [AddMonoid ι]
  [Semiring A] [Semiring B] [SetLike σ A] [SetLike τ B]
  [AddSubmonoidClass σ A] [AddSubmonoidClass τ B]
  {𝒜 : ι → σ} {ℬ : ι → τ} [GradedRing 𝒜] [GradedRing ℬ]

namespace GradedRingEquiv

/-- Upgrade a forward grade-preserving `RingEquiv` between internally `ι`-graded semirings to a
`GradedRingEquiv`, using automatic inverse homogeneity (`RingEquiv.symm_map_mem_of_graded`). -/
def ofGraded (e : A ≃+* B) (he : ∀ ⦃i : ι⦄ ⦃x : A⦄, x ∈ 𝒜 i → e x ∈ ℬ i) : 𝒜 ≃+*ᵍ ℬ :=
  { e, e.toRingHom with
    map_mem := fun h ↦ he h
    inv_map_mem := fun h ↦ e.symm_map_mem_of_graded 𝒜 ℬ he h }

/-- Unfolding lemma for `GradedRingEquiv.ofGraded`. -/
theorem ofGraded_def (e : A ≃+* B) (he : ∀ ⦃i : ι⦄ ⦃x : A⦄, x ∈ 𝒜 i → e x ∈ ℬ i) :
    ofGraded e he =
      { e, e.toRingHom with
        map_mem := fun h ↦ he h
        inv_map_mem := fun h ↦ e.symm_map_mem_of_graded 𝒜 ℬ he h } := rfl

/-- Applying `GradedRingEquiv.ofGraded e he` agrees with applying `e`. -/
@[simp, grind =] theorem ofGraded_apply (e : A ≃+* B)
    (he : ∀ ⦃i : ι⦄ ⦃x : A⦄, x ∈ 𝒜 i → e x ∈ ℬ i) (x : A) :
    (ofGraded e he : 𝒜 ≃+*ᵍ ℬ) x = e x := rfl

/-- Applying the inverse of `GradedRingEquiv.ofGraded e he` agrees with applying `e.symm`. -/
@[simp, grind =] theorem ofGraded_symm_apply (e : A ≃+* B)
    (he : ∀ ⦃i : ι⦄ ⦃x : A⦄, x ∈ 𝒜 i → e x ∈ ℬ i) (y : B) :
    GradedRingEquiv.symm (ofGraded e he : 𝒜 ≃+*ᵍ ℬ) y = e.symm y := rfl

/-- The underlying `RingEquiv` of `GradedRingEquiv.ofGraded e he` is `e`. -/
@[simp] theorem ofGraded_toRingEquiv (e : A ≃+* B)
    (he : ∀ ⦃i : ι⦄ ⦃x : A⦄, x ∈ 𝒜 i → e x ∈ ℬ i) :
    (ofGraded e he : 𝒜 ≃+*ᵍ ℬ).toRingEquiv = e := rfl

/-- Construct a `GradedRingEquiv` from a bijective `GradedRingHom` between internally `ι`-graded
semirings. -/
noncomputable def ofBijective (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Bijective f) : 𝒜 ≃+*ᵍ ℬ :=
  ofGraded (RingEquiv.ofBijective f.toRingHom hf) fun {_ _} hx ↦ f.map_mem hx

/-- Unfolding lemma for `GradedRingEquiv.ofBijective`. -/
theorem ofBijective_def (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Bijective f) :
    ofBijective f hf =
      ofGraded (RingEquiv.ofBijective f.toRingHom hf) (fun {_ _} hx ↦ f.map_mem hx) := rfl

/-- Applying `GradedRingEquiv.ofBijective f hf` agrees with applying `f`. -/
@[simp, grind =] theorem ofBijective_apply (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Bijective f) (x : A) :
    ofBijective f hf x = f x := rfl

/-- The underlying `GradedRingHom` of `GradedRingEquiv.ofBijective f hf` is `f`. -/
@[simp] theorem ofBijective_toGradedRingHom (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Bijective f) :
    (ofBijective f hf).toGradedRingHom = f := GradedRingHom.ext fun _ ↦ rfl

/-- Applying the inverse of `GradedRingEquiv.ofBijective f hf` to `f x` returns `x`. -/
@[simp, grind =] theorem ofBijective_symm_apply_apply (f : 𝒜 →+*ᵍ ℬ)
    (hf : Function.Bijective f) (x : A) :
    GradedRingEquiv.symm (ofBijective f hf) (f x) = x := symm_apply_apply (ofBijective f hf) x

/-- A graded semiring equivalence commutes with internal direct-sum projections. -/
@[simp, grind =] theorem map_directSumDecompose (e : 𝒜 ≃+*ᵍ ℬ) (x : A) (i : ι) :
    e (DirectSum.decompose 𝒜 x i) = DirectSum.decompose ℬ (e x) i :=
  _root_.map_directSumDecompose 𝒜 ℬ e

/-- The inverse of a graded semiring equivalence commutes with internal direct-sum projections. -/
@[grind =] theorem symm_map_directSumDecompose (e : 𝒜 ≃+*ᵍ ℬ) (y : B) (i : ι) :
    GradedRingEquiv.symm e (DirectSum.decompose ℬ y i) =
      DirectSum.decompose 𝒜 (GradedRingEquiv.symm e y) i :=
  map_directSumDecompose (GradedRingEquiv.symm e) y i

/-- Componentwise evaluation of `DirectSum.decompose ℬ (e x)` via `e.gradedAddEquiv`. -/
theorem decompose_apply (e : 𝒜 ≃+*ᵍ ℬ) (x : A) (i : ι) :
    DirectSum.decompose ℬ (e x) i = e.gradedAddEquiv i (DirectSum.decompose 𝒜 x i) :=
  Subtype.ext (e.map_directSumDecompose x i).symm

/-- `e` intertwines `DirectSum.decomposeRingEquiv 𝒜` and `DirectSum.decomposeRingEquiv ℬ` via
`DirectSum.map`. -/
theorem decomposeRingEquiv_apply (e : 𝒜 ≃+*ᵍ ℬ) (x : A) :
    DirectSum.decomposeRingEquiv ℬ (e x) =
      DirectSum.map (fun i ↦ (e.gradedAddEquiv i).toAddMonoidHom)
        (DirectSum.decomposeRingEquiv 𝒜 x) :=
  DirectSum.decompose_map 𝒜 ℬ e

end GradedRingEquiv

end InternalGradedRing

end GradedRingEquivSection

/-! ### Bundled graded `R`-algebra equivalences (`GradedAlgEquiv`) -/

/-- An `R`-linear equivalence of internally `ι`-graded `R`-algebras, denoted `𝒜 ≃ₐᵍ[R] ℬ`.
By `AlgEquiv.symm_map_mem_of_graded`, forward grade preservation automatically implies inverse
grade preservation. -/
structure GradedAlgEquiv (R : Type*) {A B ι : Type*}
    [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]
    [DecidableEq ι] [AddMonoid ι]
    (𝒜 : ι → Submodule R A) (ℬ : ι → Submodule R B) [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    extends A ≃ₐ[R] B, 𝒜 →ₐᵍ[R] ℬ

/-- Reinterpret a graded `R`-algebra equivalence as a graded `R`-algebra homomorphism. -/
add_decl_doc GradedAlgEquiv.toGradedAlgHom

@[inherit_doc]
scoped[GradedAlgebra] notation:25 𝒜 " ≃ₐᵍ[" R "] " ℬ => GradedAlgEquiv R 𝒜 ℬ

namespace GradedAlgEquiv

section Basic
variable {R A B C ι : Type*}
  [CommSemiring R] [Semiring A] [Semiring B] [Semiring C]
  [Algebra R A] [Algebra R B] [Algebra R C]
  [DecidableEq ι] [AddMonoid ι]
  {𝒜 : ι → Submodule R A} {ℬ : ι → Submodule R B} {𝒞 : ι → Submodule R C}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒞]

/-- Equivalence-like structure on `𝒜 ≃ₐᵍ[R] ℬ`. -/
instance instEquivLike : EquivLike (𝒜 ≃ₐᵍ[R] ℬ) A B where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e f h₁ _ := by
    rcases e with ⟨⟨⟨_, _, _, _⟩, _, _, _⟩, _, _, _⟩
    rcases f with ⟨⟨⟨_, _, _, _⟩, _, _, _⟩, _, _, _⟩
    congr

/-- Function-like structure on `𝒜 ≃ₐᵍ[R] ℬ`. -/
instance instFunLike : FunLike (𝒜 ≃ₐᵍ[R] ℬ) A B where
  coe := DFunLike.coe
  coe_injective := DFunLike.coe_injective

/-- `R`-algebra equivalence class instance on `𝒜 ≃ₐᵍ[R] ℬ`. -/
instance instAlgEquivClass : AlgEquivClass (𝒜 ≃ₐᵍ[R] ℬ) R A B where
  map_add e := e.map_add'
  map_mul e := e.map_mul'
  map_smulₛₗ e := e.map_smul'

/-- Graded equivalence class instance on `𝒜 ≃ₐᵍ[R] ℬ` (which also supplies `GradedFunLike`). -/
instance instGradedEquivLike : GradedEquivLike (𝒜 ≃ₐᵍ[R] ℬ) 𝒜 ℬ where
  map_mem_iff e := e.toAlgEquiv.map_mem_iff_of_graded 𝒜 ℬ fun {_ _} hx ↦ e.map_mem hx

attribute [coe] GradedAlgEquiv.toAlgEquiv

/-- Coercion from `𝒜 ≃ₐᵍ[R] ℬ` to `A ≃ₐ[R] B`. -/
instance instCoeOutAlgEquiv : CoeOut (𝒜 ≃ₐᵍ[R] ℬ) (A ≃ₐ[R] B) := ⟨toAlgEquiv⟩

/-- Reinterpret a graded `R`-algebra equivalence `e : 𝒜 ≃ₐᵍ[R] ℬ` as a `GradedRingEquiv`. -/
def toGradedRingEquiv (e : 𝒜 ≃ₐᵍ[R] ℬ) : 𝒜 ≃+*ᵍ ℬ :=
  GradedRingEquiv.ofGraded e.toAlgEquiv.toRingEquiv fun {_ _} hx ↦ e.map_mem hx

/-- Unfolding lemma for `GradedAlgEquiv.toGradedRingEquiv`. -/
theorem toGradedRingEquiv_def (e : 𝒜 ≃ₐᵍ[R] ℬ) :
    e.toGradedRingEquiv =
      GradedRingEquiv.ofGraded e.toAlgEquiv.toRingEquiv (fun {_ _} hx ↦ e.map_mem hx) := rfl

/-- Coercing `e.toAlgEquiv` to a function agrees with coercing `e`. -/
@[simp] theorem coe_toAlgEquiv (e : 𝒜 ≃ₐᵍ[R] ℬ) : ⇑e.toAlgEquiv = e := rfl

/-- Coercing `e.toGradedAlgHom` to a function agrees with coercing `e`. -/
@[simp] theorem coe_toGradedAlgHom (e : 𝒜 ≃ₐᵍ[R] ℬ) : ⇑e.toGradedAlgHom = e := rfl

/-- Applying `e.toGradedAlgHom` agrees with applying `e`. -/
@[simp] theorem toGradedAlgHom_apply (e : 𝒜 ≃ₐᵍ[R] ℬ) (x : A) : e.toGradedAlgHom x = e x := rfl

/-- Coercing `e.toGradedRingEquiv` to a function agrees with coercing `e`. -/
@[simp] theorem coe_toGradedRingEquiv (e : 𝒜 ≃ₐᵍ[R] ℬ) : ⇑e.toGradedRingEquiv = e := rfl

/-- Applying `e.toGradedRingEquiv` agrees with applying `e`. -/
@[simp] theorem toGradedRingEquiv_apply (e : 𝒜 ≃ₐᵍ[R] ℬ) (x : A) :
    e.toGradedRingEquiv x = e x := rfl

/-- The underlying `GradedRingHom` of `e.toGradedRingEquiv` agrees with that of
`e.toGradedAlgHom`. -/
@[simp] theorem toGradedRingEquiv_toGradedRingHom (e : 𝒜 ≃ₐᵍ[R] ℬ) :
    e.toGradedRingEquiv.toGradedRingHom = e.toGradedAlgHom.toGradedRingHom := rfl

/-- Two graded `R`-algebra equivalences are equal if they agree pointwise. -/
@[ext] theorem ext {e f : 𝒜 ≃ₐᵍ[R] ℬ} (h : ∀ x, e x = f x) : e = f := DFunLike.ext e f h

/-- Forgetting the grading to `A ≃ₐ[R] B` is injective. -/
theorem toAlgEquiv_injective : Function.Injective (toAlgEquiv : (𝒜 ≃ₐᵍ[R] ℬ) → A ≃ₐ[R] B) :=
  fun _ _ h ↦ ext <| AlgEquiv.congr_fun h

/-- Forgetting the inverse to `𝒜 →ₐᵍ[R] ℬ` is injective. -/
theorem toGradedAlgHom_injective :
    Function.Injective (toGradedAlgHom : (𝒜 ≃ₐᵍ[R] ℬ) → 𝒜 →ₐᵍ[R] ℬ) :=
  fun _ _ h ↦ ext <| GradedAlgHom.congr_fun h

/-- A graded `R`-algebra equivalence maps `x` into `ℬ i` if and only if `x ∈ 𝒜 i`. -/
@[simp] theorem map_mem_iff (e : 𝒜 ≃ₐᵍ[R] ℬ) {i : ι} {x : A} : e x ∈ ℬ i ↔ x ∈ 𝒜 i :=
  Graded.map_mem_iff e

/-- The inverse of a graded `R`-algebra equivalence maps `ℬ i` into `𝒜 i`. -/
theorem symm_map_mem (e : 𝒜 ≃ₐᵍ[R] ℬ) {i : ι} {y : B} (hy : y ∈ ℬ i) :
    e.toAlgEquiv.symm y ∈ 𝒜 i :=
  e.toAlgEquiv.symm_map_mem_of_graded 𝒜 ℬ (fun {_ _} hx ↦ e.map_mem hx) hy

variable (R 𝒜) in
/-- Identity graded `R`-algebra equivalence on `𝒜`. -/
@[refl]
def refl : 𝒜 ≃ₐᵍ[R] 𝒜 :=
  { AlgEquiv.refl (R := R) (A₁ := A), GradedAlgHom.id R 𝒜 with }

/-- Unfolding lemma for `GradedAlgEquiv.refl`. -/
theorem refl_def :
    GradedAlgEquiv.refl R 𝒜 =
      { AlgEquiv.refl (R := R) (A₁ := A), GradedAlgHom.id R 𝒜 with } := rfl

/-- The identity graded `R`-algebra equivalence acts as the identity on elements. -/
@[simp, grind =] theorem refl_apply (x : A) : GradedAlgEquiv.refl R 𝒜 x = x := rfl

/-- The coerced function of `GradedAlgEquiv.refl R 𝒜` is `id`. -/
@[simp] theorem coe_refl : ⇑(GradedAlgEquiv.refl R 𝒜) = _root_.id := rfl

/-- The underlying `AlgEquiv` of `GradedAlgEquiv.refl R 𝒜` is `AlgEquiv.refl`. -/
@[simp] theorem refl_toAlgEquiv :
    (GradedAlgEquiv.refl R 𝒜).toAlgEquiv = AlgEquiv.refl (R := R) (A₁ := A) := rfl

/-- The underlying `GradedAlgHom` of `GradedAlgEquiv.refl R 𝒜` is `GradedAlgHom.id R 𝒜`. -/
@[simp] theorem refl_toGradedAlgHom :
    (GradedAlgEquiv.refl R 𝒜).toGradedAlgHom = GradedAlgHom.id R 𝒜 := rfl

/-- The underlying `GradedRingEquiv` of `GradedAlgEquiv.refl R 𝒜` is `GradedRingEquiv.refl 𝒜`. -/
@[simp] theorem refl_toGradedRingEquiv :
    (GradedAlgEquiv.refl R 𝒜).toGradedRingEquiv = GradedRingEquiv.refl 𝒜 := rfl

/-- Inverse graded `R`-algebra equivalence `ℬ ≃ₐᵍ[R] 𝒜` of `e : 𝒜 ≃ₐᵍ[R] ℬ`. -/
@[symm]
def symm (e : 𝒜 ≃ₐᵍ[R] ℬ) : ℬ ≃ₐᵍ[R] 𝒜 :=
  { e.toAlgEquiv.symm, e.toAlgEquiv.symm.toAlgHom with map_mem := fun h ↦ e.symm_map_mem h }

/-- Unfolding lemma for `GradedAlgEquiv.symm`. -/
theorem symm_def (e : 𝒜 ≃ₐᵍ[R] ℬ) :
    GradedAlgEquiv.symm e =
      { e.toAlgEquiv.symm, e.toAlgEquiv.symm.toAlgHom with
        map_mem := fun h ↦ e.symm_map_mem h } := rfl

/-- The inverse graded `R`-algebra homomorphism `ℬ →ₐᵍ[R] 𝒜` associated with `e : 𝒜 ≃ₐᵍ[R] ℬ`. -/
def symmToGradedAlgHom (e : 𝒜 ≃ₐᵍ[R] ℬ) : ℬ →ₐᵍ[R] 𝒜 :=
  (GradedAlgEquiv.symm e).toGradedAlgHom

/-- Unfolding lemma for `GradedAlgEquiv.symmToGradedAlgHom`. -/
theorem symmToGradedAlgHom_def (e : 𝒜 ≃ₐᵍ[R] ℬ) :
    e.symmToGradedAlgHom = (GradedAlgEquiv.symm e).toGradedAlgHom := rfl

/-- Applying `e.symmToGradedAlgHom` agrees with applying `e.symm`. -/
@[simp, grind =] theorem symmToGradedAlgHom_apply (e : 𝒜 ≃ₐᵍ[R] ℬ) (y : B) :
    e.symmToGradedAlgHom y = GradedAlgEquiv.symm e y := rfl

/-- The underlying `AlgEquiv` of `e.symm` is `e.toAlgEquiv.symm`. -/
@[simp] theorem symm_toAlgEquiv (e : 𝒜 ≃ₐᵍ[R] ℬ) :
    (GradedAlgEquiv.symm e).toAlgEquiv = e.toAlgEquiv.symm := rfl

/-- Coercing `e.toAlgEquiv.symm` to a function agrees with coercing `e.symm`. -/
@[simp] theorem coe_symm_toAlgEquiv (e : 𝒜 ≃ₐᵍ[R] ℬ) :
    ⇑e.toAlgEquiv.symm = ⇑(GradedAlgEquiv.symm e) := rfl

/-- The underlying `GradedRingEquiv` of `e.symm` is `e.toGradedRingEquiv.symm`. -/
@[simp] theorem symm_toGradedRingEquiv (e : 𝒜 ≃ₐᵍ[R] ℬ) :
    (GradedAlgEquiv.symm e).toGradedRingEquiv = GradedRingEquiv.symm e.toGradedRingEquiv := rfl

/-- Taking the inverse of a graded `R`-algebra equivalence twice returns `e`. -/
@[simp, grind =] theorem symm_symm (e : 𝒜 ≃ₐᵍ[R] ℬ) :
    GradedAlgEquiv.symm (GradedAlgEquiv.symm e) = e := rfl

/-- Applying `e` after `e.symm` yields the identity on `B`. -/
@[simp, grind =] theorem apply_symm_apply (e : 𝒜 ≃ₐᵍ[R] ℬ) (y : B) :
    e (GradedAlgEquiv.symm e y) = y := e.toAlgEquiv.apply_symm_apply y

/-- Applying `e.symm` after `e` yields the identity on `A`. -/
@[simp, grind =] theorem symm_apply_apply (e : 𝒜 ≃ₐᵍ[R] ℬ) (x : A) :
    GradedAlgEquiv.symm e (e x) = x := e.toAlgEquiv.symm_apply_apply x

/-- The inverse of the identity graded `R`-algebra equivalence is itself. -/
@[simp] theorem symm_refl :
    GradedAlgEquiv.symm (GradedAlgEquiv.refl R 𝒜) = GradedAlgEquiv.refl R 𝒜 := rfl

/-- Composition `e₁.trans e₂ : 𝒜 ≃ₐᵍ[R] 𝒞` of graded `R`-algebra equivalences. -/
@[trans]
def trans (e₁ : 𝒜 ≃ₐᵍ[R] ℬ) (e₂ : ℬ ≃ₐᵍ[R] 𝒞) : 𝒜 ≃ₐᵍ[R] 𝒞 :=
  { e₁.toAlgEquiv.trans e₂.toAlgEquiv, e₂.toGradedAlgHom.comp e₁.toGradedAlgHom with }

/-- Unfolding lemma for `GradedAlgEquiv.trans`. -/
theorem trans_def (e₁ : 𝒜 ≃ₐᵍ[R] ℬ) (e₂ : ℬ ≃ₐᵍ[R] 𝒞) :
    GradedAlgEquiv.trans e₁ e₂ =
      { e₁.toAlgEquiv.trans e₂.toAlgEquiv, e₂.toGradedAlgHom.comp e₁.toGradedAlgHom with } := rfl

/-- Applying the composition `e₁.trans e₂` evaluates `e₂ (e₁ x)`. -/
@[simp, grind =] theorem trans_apply (e₁ : 𝒜 ≃ₐᵍ[R] ℬ) (e₂ : ℬ ≃ₐᵍ[R] 𝒞) (x : A) :
    GradedAlgEquiv.trans e₁ e₂ x = e₂ (e₁ x) := rfl

/-- Coercing `e₁.trans e₂` to a function gives `e₂ ∘ e₁`. -/
@[simp] theorem coe_trans (e₁ : 𝒜 ≃ₐᵍ[R] ℬ) (e₂ : ℬ ≃ₐᵍ[R] 𝒞) :
    ⇑(GradedAlgEquiv.trans e₁ e₂) = e₂ ∘ e₁ := rfl

/-- The underlying `AlgEquiv` of `e₁.trans e₂` is `e₁.toAlgEquiv.trans e₂.toAlgEquiv`. -/
@[simp] theorem trans_toAlgEquiv (e₁ : 𝒜 ≃ₐᵍ[R] ℬ) (e₂ : ℬ ≃ₐᵍ[R] 𝒞) :
    (GradedAlgEquiv.trans e₁ e₂).toAlgEquiv = e₁.toAlgEquiv.trans e₂.toAlgEquiv := rfl

/-- The underlying `GradedAlgHom` of `e₁.trans e₂` is `e₂.toGradedAlgHom.comp e₁.toGradedAlgHom`. -/
@[simp] theorem trans_toGradedAlgHom (e₁ : 𝒜 ≃ₐᵍ[R] ℬ) (e₂ : ℬ ≃ₐᵍ[R] 𝒞) :
    (GradedAlgEquiv.trans e₁ e₂).toGradedAlgHom = e₂.toGradedAlgHom.comp e₁.toGradedAlgHom := rfl

/-- The underlying `GradedRingEquiv` of `e₁.trans e₂` is the composition of underlying
`GradedRingEquiv`s. -/
@[simp] theorem trans_toGradedRingEquiv (e₁ : 𝒜 ≃ₐᵍ[R] ℬ) (e₂ : ℬ ≃ₐᵍ[R] 𝒞) :
    (GradedAlgEquiv.trans e₁ e₂).toGradedRingEquiv =
      GradedRingEquiv.trans e₁.toGradedRingEquiv e₂.toGradedRingEquiv := rfl

/-- Composing the identity equivalence on the left with `e` yields `e`. -/
@[simp] theorem refl_trans (e : 𝒜 ≃ₐᵍ[R] ℬ) :
    GradedAlgEquiv.trans (GradedAlgEquiv.refl R 𝒜) e = e := ext fun _ ↦ rfl

/-- Composing `e` on the right with the identity equivalence yields `e`. -/
@[simp] theorem trans_refl (e : 𝒜 ≃ₐᵍ[R] ℬ) :
    GradedAlgEquiv.trans e (GradedAlgEquiv.refl R ℬ) = e := ext fun _ ↦ rfl

/-- Applying the inverse of `e₁.trans e₂` evaluates `e₁.symm (e₂.symm z)`. -/
@[simp, grind =] theorem symm_trans_apply (e₁ : 𝒜 ≃ₐᵍ[R] ℬ) (e₂ : ℬ ≃ₐᵍ[R] 𝒞) (z : C) :
    GradedAlgEquiv.symm (GradedAlgEquiv.trans e₁ e₂) z =
      GradedAlgEquiv.symm e₁ (GradedAlgEquiv.symm e₂ z) := rfl

/-- The inverse of `e₁.trans e₂` is `e₂.symm.trans e₁.symm`. -/
@[simp] theorem symm_trans (e₁ : 𝒜 ≃ₐᵍ[R] ℬ) (e₂ : ℬ ≃ₐᵍ[R] 𝒞) :
    GradedAlgEquiv.symm (GradedAlgEquiv.trans e₁ e₂) =
      GradedAlgEquiv.trans (GradedAlgEquiv.symm e₂) (GradedAlgEquiv.symm e₁) := rfl

/-- Composing `e` with `e.symm` yields the identity equivalence on `𝒜`. -/
@[simp] theorem self_trans_symm (e : 𝒜 ≃ₐᵍ[R] ℬ) :
    GradedAlgEquiv.trans e (GradedAlgEquiv.symm e) = GradedAlgEquiv.refl R 𝒜 :=
  ext fun x ↦ symm_apply_apply e x

/-- Composing `e.symm` with `e` yields the identity equivalence on `ℬ`. -/
@[simp] theorem symm_trans_self (e : 𝒜 ≃ₐᵍ[R] ℬ) :
    GradedAlgEquiv.trans (GradedAlgEquiv.symm e) e = GradedAlgEquiv.refl R ℬ :=
  ext fun y ↦ apply_symm_apply e y

/-- Composing `e.toGradedAlgHom` with `e.symmToGradedAlgHom` yields the identity on `ℬ`. -/
@[simp] theorem toGradedAlgHom_comp_symm (e : 𝒜 ≃ₐᵍ[R] ℬ) :
    e.toGradedAlgHom.comp e.symmToGradedAlgHom = GradedAlgHom.id R ℬ :=
  GradedAlgHom.ext fun y ↦ apply_symm_apply e y

/-- Composing `e.symmToGradedAlgHom` with `e.toGradedAlgHom` yields the identity on `𝒜`. -/
@[simp] theorem symm_comp_toGradedAlgHom (e : 𝒜 ≃ₐᵍ[R] ℬ) :
    e.symmToGradedAlgHom.comp e.toGradedAlgHom = GradedAlgHom.id R 𝒜 :=
  GradedAlgHom.ext fun x ↦ symm_apply_apply e x

/-- Automorphism group structure on `𝒜 ≃ₐᵍ[R] 𝒜` with multiplication `(e₁ * e₂) x = e₁ (e₂ x)`. -/
instance instGroup : Group (𝒜 ≃ₐᵍ[R] 𝒜) where
  mul e₁ e₂ := GradedAlgEquiv.trans e₂ e₁
  one := GradedAlgEquiv.refl R 𝒜
  inv := GradedAlgEquiv.symm
  mul_assoc _ _ _ := rfl
  one_mul _ := ext fun _ ↦ rfl
  mul_one _ := ext fun _ ↦ rfl
  inv_mul_cancel e := ext fun x ↦ symm_apply_apply e x

/-- The identity element of `𝒜 ≃ₐᵍ[R] 𝒜` is `GradedAlgEquiv.refl R 𝒜`. -/
theorem one_def : (1 : 𝒜 ≃ₐᵍ[R] 𝒜) = GradedAlgEquiv.refl R 𝒜 := rfl

/-- Multiplication in `𝒜 ≃ₐᵍ[R] 𝒜` is reverse composition `GradedAlgEquiv.trans e₂ e₁`. -/
theorem mul_def (e₁ e₂ : 𝒜 ≃ₐᵍ[R] 𝒜) : e₁ * e₂ = GradedAlgEquiv.trans e₂ e₁ := rfl

/-- Inversion in `𝒜 ≃ₐᵍ[R] 𝒜` is `GradedAlgEquiv.symm`. -/
theorem inv_def (e : 𝒜 ≃ₐᵍ[R] 𝒜) : e⁻¹ = GradedAlgEquiv.symm e := rfl

/-- The identity automorphism acts as the identity on elements of `A`. -/
@[simp, grind =] theorem one_apply (x : A) : (1 : 𝒜 ≃ₐᵍ[R] 𝒜) x = x := rfl

/-- Product of automorphisms acts by composition `(e₁ * e₂) x = e₁ (e₂ x)`. -/
@[simp, grind =] theorem mul_apply (e₁ e₂ : 𝒜 ≃ₐᵍ[R] 𝒜) (x : A) : (e₁ * e₂) x = e₁ (e₂ x) := rfl

/-- Inverse automorphism acts as `GradedAlgEquiv.symm`. -/
@[simp, grind =] theorem inv_apply (e : 𝒜 ≃ₐᵍ[R] 𝒜) (x : A) :
    e⁻¹ x = GradedAlgEquiv.symm e x := rfl

/-- Construct a `GradedAlgEquiv` from a bijective `GradedAlgHom`. -/
noncomputable def ofBijective (f : 𝒜 →ₐᵍ[R] ℬ) (hf : Function.Bijective f) : 𝒜 ≃ₐᵍ[R] ℬ :=
  { AlgEquiv.ofBijective f.toAlgHom hf, f with }

/-- Unfolding lemma for `GradedAlgEquiv.ofBijective`. -/
theorem ofBijective_def (f : 𝒜 →ₐᵍ[R] ℬ) (hf : Function.Bijective f) :
    ofBijective f hf = { AlgEquiv.ofBijective f.toAlgHom hf, f with } := rfl

/-- Applying `GradedAlgEquiv.ofBijective f hf` agrees with applying `f`. -/
@[simp, grind =] theorem ofBijective_apply (f : 𝒜 →ₐᵍ[R] ℬ) (hf : Function.Bijective f) (x : A) :
    ofBijective f hf x = f x := rfl

/-- The underlying `GradedAlgHom` of `GradedAlgEquiv.ofBijective f hf` is `f`. -/
@[simp] theorem ofBijective_toGradedAlgHom (f : 𝒜 →ₐᵍ[R] ℬ) (hf : Function.Bijective f) :
    (ofBijective f hf).toGradedAlgHom = f := GradedAlgHom.ext fun _ ↦ rfl

/-- Applying the inverse of `GradedAlgEquiv.ofBijective f hf` to `f x` returns `x`. -/
@[simp, grind =] theorem ofBijective_symm_apply_apply (f : 𝒜 →ₐᵍ[R] ℬ)
    (hf : Function.Bijective f) (x : A) :
    GradedAlgEquiv.symm (ofBijective f hf) (f x) = x := symm_apply_apply (ofBijective f hf) x

/-- `R`-linear equivalence `↥(𝒜 i) ≃ₗ[R] ↥(ℬ i)` induced on the `i`-th homogeneous submodule by
`e : 𝒜 ≃ₐᵍ[R] ℬ`. -/
def gradedLinearEquiv (e : 𝒜 ≃ₐᵍ[R] ℬ) (i : ι) : ↥(𝒜 i) ≃ₗ[R] ↥(ℬ i) where
  __ := e.toGradedRingEquiv.gradedAddEquiv i
  map_smul' r x := Subtype.ext (map_smul e.toAlgEquiv r x.val)

/-- Unfolding lemma for `GradedAlgEquiv.gradedLinearEquiv`. -/
theorem gradedLinearEquiv_def (e : 𝒜 ≃ₐᵍ[R] ℬ) (i : ι) :
    e.gradedLinearEquiv i =
      { e.toGradedRingEquiv.gradedAddEquiv i with
        map_smul' := fun r x ↦ Subtype.ext (map_smul e.toAlgEquiv r x.val) } := rfl

/-- Coercing `e.gradedLinearEquiv i x` to `B` agrees with applying `e` to `x`. -/
@[simp, grind =] theorem coe_gradedLinearEquiv_apply (e : 𝒜 ≃ₐᵍ[R] ℬ) (i : ι) (x : ↥(𝒜 i)) :
    (e.gradedLinearEquiv i x : B) = e x := rfl

/-- Coercing `(e.gradedLinearEquiv i).symm y` to `A` agrees with applying `e.symm` to `y`. -/
@[simp, grind =] theorem coe_gradedLinearEquiv_symm_apply (e : 𝒜 ≃ₐᵍ[R] ℬ) (i : ι) (y : ↥(ℬ i)) :
    ((e.gradedLinearEquiv i).symm y : A) = GradedAlgEquiv.symm e y := rfl

/-- The underlying `AddEquiv` of `e.gradedLinearEquiv i` is
`e.toGradedRingEquiv.gradedAddEquiv i`. -/
@[simp] theorem gradedLinearEquiv_toAddEquiv (e : 𝒜 ≃ₐᵍ[R] ℬ) (i : ι) :
    (e.gradedLinearEquiv i).toAddEquiv = e.toGradedRingEquiv.gradedAddEquiv i := rfl

/-- The inverse of `e.gradedLinearEquiv i` is `e.symm.gradedLinearEquiv i`. -/
@[simp] theorem gradedLinearEquiv_symm (e : 𝒜 ≃ₐᵍ[R] ℬ) (i : ι) :
    (e.gradedLinearEquiv i).symm = (GradedAlgEquiv.symm e).gradedLinearEquiv i := rfl

/-- The identity equivalence induces the identity `LinearEquiv` on every component `𝒜 i`. -/
@[simp] theorem gradedLinearEquiv_refl (i : ι) :
    (GradedAlgEquiv.refl R 𝒜).gradedLinearEquiv i = LinearEquiv.refl R ↥(𝒜 i) :=
  LinearEquiv.ext fun _ ↦ rfl

/-- `gradedLinearEquiv` preserves composition of graded `R`-algebra equivalences. -/
@[simp] theorem gradedLinearEquiv_trans (e₁ : 𝒜 ≃ₐᵍ[R] ℬ) (e₂ : ℬ ≃ₐᵍ[R] 𝒞) (i : ι) :
    (GradedAlgEquiv.trans e₁ e₂).gradedLinearEquiv i =
      (e₁.gradedLinearEquiv i).trans (e₂.gradedLinearEquiv i) := LinearEquiv.ext fun _ ↦ rfl

/-- `R`-algebra isomorphism `↥(𝒜 0) ≃ₐ[R] ↥(ℬ 0)` induced on degree-`0` subalgebras by
`e : 𝒜 ≃ₐᵍ[R] ℬ`, constructed from `PaperLib.GradedAlgHom.gradeZeroAlgHom`. -/
def gradedZeroAlgEquiv (e : 𝒜 ≃ₐᵍ[R] ℬ) : ↥(𝒜 0) ≃ₐ[R] ↥(ℬ 0) :=
  AlgEquiv.ofAlgHom (PaperLib.GradedAlgHom.gradeZeroAlgHom e.toGradedAlgHom)
    (PaperLib.GradedAlgHom.gradeZeroAlgHom e.symmToGradedAlgHom)
    (by rw [← PaperLib.GradedAlgHom.gradeZeroAlgHom_comp, toGradedAlgHom_comp_symm,
          PaperLib.GradedAlgHom.gradeZeroAlgHom_id])
    (by rw [← PaperLib.GradedAlgHom.gradeZeroAlgHom_comp, symm_comp_toGradedAlgHom,
          PaperLib.GradedAlgHom.gradeZeroAlgHom_id])

/-- Unfolding lemma for `GradedAlgEquiv.gradedZeroAlgEquiv`. -/
theorem gradedZeroAlgEquiv_def (e : 𝒜 ≃ₐᵍ[R] ℬ) :
    e.gradedZeroAlgEquiv =
      AlgEquiv.ofAlgHom (PaperLib.GradedAlgHom.gradeZeroAlgHom e.toGradedAlgHom)
        (PaperLib.GradedAlgHom.gradeZeroAlgHom e.symmToGradedAlgHom)
        (by rw [← PaperLib.GradedAlgHom.gradeZeroAlgHom_comp, toGradedAlgHom_comp_symm,
              PaperLib.GradedAlgHom.gradeZeroAlgHom_id])
        (by rw [← PaperLib.GradedAlgHom.gradeZeroAlgHom_comp, symm_comp_toGradedAlgHom,
              PaperLib.GradedAlgHom.gradeZeroAlgHom_id]) := rfl

/-- The underlying `AlgHom` of `e.gradedZeroAlgEquiv` is
`PaperLib.GradedAlgHom.gradeZeroAlgHom e.toGradedAlgHom`. -/
@[simp] theorem toAlgHom_gradedZeroAlgEquiv (e : 𝒜 ≃ₐᵍ[R] ℬ) :
    e.gradedZeroAlgEquiv.toAlgHom =
      PaperLib.GradedAlgHom.gradeZeroAlgHom e.toGradedAlgHom := rfl

/-- Coercing `e.gradedZeroAlgEquiv x` to `B` agrees with applying `e` to `x`. -/
@[simp, grind =] theorem coe_gradedZeroAlgEquiv_apply (e : 𝒜 ≃ₐᵍ[R] ℬ) (x : ↥(𝒜 0)) :
    (e.gradedZeroAlgEquiv x : B) = e x := rfl

/-- Coercing `e.gradedZeroAlgEquiv.symm y` to `A` agrees with applying `e.symm` to `y`. -/
@[simp, grind =] theorem coe_gradedZeroAlgEquiv_symm_apply (e : 𝒜 ≃ₐᵍ[R] ℬ) (y : ↥(ℬ 0)) :
    (e.gradedZeroAlgEquiv.symm y : A) = GradedAlgEquiv.symm e y := rfl

/-- The underlying `RingEquiv` of `e.gradedZeroAlgEquiv` is
`e.toGradedRingEquiv.gradedZeroRingEquiv`. -/
@[simp] theorem toRingEquiv_gradedZeroAlgEquiv (e : 𝒜 ≃ₐᵍ[R] ℬ) :
    e.gradedZeroAlgEquiv.toRingEquiv = e.toGradedRingEquiv.gradedZeroRingEquiv :=
  RingEquiv.ext fun _ ↦ rfl

/-- The inverse of `e.gradedZeroAlgEquiv` is `e.symm.gradedZeroAlgEquiv`. -/
@[simp] theorem gradedZeroAlgEquiv_symm (e : 𝒜 ≃ₐᵍ[R] ℬ) :
    e.gradedZeroAlgEquiv.symm = (GradedAlgEquiv.symm e).gradedZeroAlgEquiv :=
  AlgEquiv.ext fun _ ↦ rfl

/-- The identity equivalence induces the identity `AlgEquiv` on the degree-`0` subalgebra. -/
@[simp] theorem gradedZeroAlgEquiv_refl :
    (GradedAlgEquiv.refl R 𝒜).gradedZeroAlgEquiv = AlgEquiv.refl (R := R) (A₁ := ↥(𝒜 0)) :=
  AlgEquiv.ext fun _ ↦ rfl

/-- `gradedZeroAlgEquiv` preserves composition of graded `R`-algebra equivalences. -/
@[simp] theorem gradedZeroAlgEquiv_trans (e₁ : 𝒜 ≃ₐᵍ[R] ℬ) (e₂ : ℬ ≃ₐᵍ[R] 𝒞) :
    (GradedAlgEquiv.trans e₁ e₂).gradedZeroAlgEquiv =
      e₁.gradedZeroAlgEquiv.trans e₂.gradedZeroAlgEquiv := AlgEquiv.ext fun _ ↦ rfl

/-- A graded `R`-algebra equivalence commutes with internal direct-sum projections. -/
@[simp, grind =] theorem map_directSumDecompose (e : 𝒜 ≃ₐᵍ[R] ℬ) (x : A) (i : ι) :
    e (DirectSum.decompose 𝒜 x i) = DirectSum.decompose ℬ (e x) i :=
  _root_.map_directSumDecompose 𝒜 ℬ e

/-- The inverse of a graded `R`-algebra equivalence commutes with internal direct-sum
projections. -/
@[grind =] theorem symm_map_directSumDecompose (e : 𝒜 ≃ₐᵍ[R] ℬ) (y : B) (i : ι) :
    GradedAlgEquiv.symm e (DirectSum.decompose ℬ y i) =
      DirectSum.decompose 𝒜 (GradedAlgEquiv.symm e y) i :=
  map_directSumDecompose (GradedAlgEquiv.symm e) y i

/-- Componentwise evaluation of `DirectSum.decompose ℬ (e x)` via `e.gradedLinearEquiv`. -/
theorem decompose_apply (e : 𝒜 ≃ₐᵍ[R] ℬ) (x : A) (i : ι) :
    DirectSum.decompose ℬ (e x) i = e.gradedLinearEquiv i (DirectSum.decompose 𝒜 x i) :=
  Subtype.ext (e.map_directSumDecompose x i).symm

/-- `e` intertwines `DirectSum.decomposeAlgEquiv 𝒜` and `DirectSum.decomposeAlgEquiv ℬ` via
`DirectSum.lmap`. -/
theorem decomposeAlgEquiv_apply (e : 𝒜 ≃ₐᵍ[R] ℬ) (x : A) :
    DirectSum.decomposeAlgEquiv ℬ (e x) =
      DirectSum.lmap (fun i ↦ (e.gradedLinearEquiv i).toLinearMap)
        (DirectSum.decomposeAlgEquiv 𝒜 x) := by
  ext i
  rw [DirectSum.decomposeAlgEquiv_apply, DirectSum.decomposeAlgEquiv_apply, DirectSum.lmap_apply,
    LinearEquiv.coe_toLinearMap, coe_gradedLinearEquiv_apply, map_directSumDecompose]

end Basic

section BaseChange
open TensorProduct Submodule

variable {R A B C ι : Type*} (S : Type*)
  [CommSemiring R] [CommSemiring S] [Algebra R S]
  [DecidableEq ι] [AddMonoid ι]
  [Semiring A] [Semiring B] [Semiring C]
  [Algebra R A] [Algebra R B] [Algebra R C]
  {𝒜 : ι → Submodule R A} {ℬ : ι → Submodule R B} {𝒞 : ι → Submodule R C}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒞]

/-- Scalar extension of a graded `R`-algebra homomorphism `f : 𝒜 →ₐᵍ[R] ℬ` along a commutative
`R`-algebra `S`, giving a graded `S`-algebra homomorphism `S ⊗[R] A → S ⊗[R] B`. -/
def _root_.GradedAlgHom.baseChange (f : 𝒜 →ₐᵍ[R] ℬ) :
    (fun i ↦ (𝒜 i).baseChange S) →ₐᵍ[S] (fun i ↦ (ℬ i).baseChange S) :=
  GradedAlgHom.liftEquiv 𝒜 (fun i ↦ (ℬ i).baseChange S)
    ((GradedAlgHom.includeRight S ℬ).comp f)

/-- Unfolding lemma for `GradedAlgHom.baseChange`. -/
theorem _root_.GradedAlgHom.baseChange_def (f : 𝒜 →ₐᵍ[R] ℬ) :
    f.baseChange S =
      GradedAlgHom.liftEquiv 𝒜 (fun i ↦ (ℬ i).baseChange S)
        ((GradedAlgHom.includeRight S ℬ).comp f) := rfl

/-- Evaluation of `GradedAlgHom.baseChange` on pure tensors `s ⊗ₜ[R] x`. -/
@[simp, grind =]
theorem _root_.GradedAlgHom.baseChange_tmul (f : 𝒜 →ₐᵍ[R] ℬ) (s : S) (x : A) :
    f.baseChange S (s ⊗ₜ[R] x) = s ⊗ₜ[R] f x := by
  change GradedAlgHom.liftEquiv 𝒜 (fun i ↦ (ℬ i).baseChange S)
    ((GradedAlgHom.includeRight S ℬ).comp f) (s ⊗ₜ[R] x) = s ⊗ₜ[R] f x
  rw [GradedAlgHom.liftEquiv_tmul, GradedAlgHom.comp_apply, GradedAlgHom.includeRight_apply,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Scalar extension preserves the identity graded `R`-algebra homomorphism. -/
@[simp]
theorem _root_.GradedAlgHom.baseChange_id :
    (GradedAlgHom.id R 𝒜).baseChange S =
      GradedAlgHom.id S (fun i ↦ (𝒜 i).baseChange S) := by
  apply GradedAlgHom.coe_toAlgHom_injective
  apply Algebra.TensorProduct.ext'
  intro s x
  exact GradedAlgHom.baseChange_tmul S (GradedAlgHom.id R 𝒜) s x

/-- Scalar extension preserves composition of graded `R`-algebra homomorphisms. -/
@[simp]
theorem _root_.GradedAlgHom.baseChange_comp (g : ℬ →ₐᵍ[R] 𝒞) (f : 𝒜 →ₐᵍ[R] ℬ) :
    (g.baseChange S).comp (f.baseChange S) = (g.comp f).baseChange S := by
  apply GradedAlgHom.coe_toAlgHom_injective
  apply Algebra.TensorProduct.ext'
  intro s x
  change g.baseChange S (f.baseChange S (s ⊗ₜ[R] x)) = (g.comp f).baseChange S (s ⊗ₜ[R] x)
  rw [GradedAlgHom.baseChange_tmul, GradedAlgHom.baseChange_tmul, GradedAlgHom.baseChange_tmul,
    GradedAlgHom.comp_apply]

/-- Scalar extension of a graded `R`-algebra equivalence `e : 𝒜 ≃ₐᵍ[R] ℬ` along a commutative
`R`-algebra `S`, yielding a graded `S`-algebra equivalence between
`fun i ↦ (𝒜 i).baseChange S` and `fun i ↦ (ℬ i).baseChange S`. -/
def baseChange (e : 𝒜 ≃ₐᵍ[R] ℬ) :
    (fun i ↦ (𝒜 i).baseChange S) ≃ₐᵍ[S] (fun i ↦ (ℬ i).baseChange S) :=
  { AlgEquiv.ofAlgHom (e.toGradedAlgHom.baseChange S).toAlgHom
      (e.symmToGradedAlgHom.baseChange S).toAlgHom
      (by rw [← GradedAlgHom.comp_toAlgHom, GradedAlgHom.baseChange_comp,
            toGradedAlgHom_comp_symm, GradedAlgHom.baseChange_id, GradedAlgHom.id_toAlgHom])
      (by rw [← GradedAlgHom.comp_toAlgHom, GradedAlgHom.baseChange_comp,
            symm_comp_toGradedAlgHom, GradedAlgHom.baseChange_id, GradedAlgHom.id_toAlgHom]),
    e.toGradedAlgHom.baseChange S with }

/-- Unfolding lemma for `GradedAlgEquiv.baseChange`. -/
theorem baseChange_def (e : 𝒜 ≃ₐᵍ[R] ℬ) :
    e.baseChange S =
      { AlgEquiv.ofAlgHom (e.toGradedAlgHom.baseChange S).toAlgHom
          (e.symmToGradedAlgHom.baseChange S).toAlgHom
          (by rw [← GradedAlgHom.comp_toAlgHom, GradedAlgHom.baseChange_comp,
                toGradedAlgHom_comp_symm, GradedAlgHom.baseChange_id, GradedAlgHom.id_toAlgHom])
          (by rw [← GradedAlgHom.comp_toAlgHom, GradedAlgHom.baseChange_comp,
                symm_comp_toGradedAlgHom, GradedAlgHom.baseChange_id, GradedAlgHom.id_toAlgHom]),
        e.toGradedAlgHom.baseChange S with } := rfl

/-- The underlying `GradedAlgHom` of `e.baseChange S` is `e.toGradedAlgHom.baseChange S`. -/
@[simp] theorem baseChange_toGradedAlgHom (e : 𝒜 ≃ₐᵍ[R] ℬ) :
    (e.baseChange S).toGradedAlgHom = e.toGradedAlgHom.baseChange S := rfl

/-- Evaluation of `e.baseChange S` on pure tensors `s ⊗ₜ[R] x`. -/
@[simp, grind =] theorem baseChange_tmul (e : 𝒜 ≃ₐᵍ[R] ℬ) (s : S) (x : A) :
    e.baseChange S (s ⊗ₜ[R] x) = s ⊗ₜ[R] e x := by
  change (e.toGradedAlgHom.baseChange S) (s ⊗ₜ[R] x) = s ⊗ₜ[R] (e.toGradedAlgHom x)
  exact GradedAlgHom.baseChange_tmul S e.toGradedAlgHom s x

/-- Scalar extension commutes with inversion of graded `R`-algebra equivalences. -/
@[simp] theorem baseChange_symm (e : 𝒜 ≃ₐᵍ[R] ℬ) :
    GradedAlgEquiv.symm (e.baseChange S) = (GradedAlgEquiv.symm e).baseChange S := by
  apply toAlgEquiv_injective
  apply AlgEquiv.coe_toAlgHom_injective
  exact rfl

/-- Evaluation of `(e.baseChange S).symm` on pure tensors. -/
@[grind =] theorem baseChange_symm_tmul (e : 𝒜 ≃ₐᵍ[R] ℬ) (s : S) (y : B) :
    GradedAlgEquiv.symm (e.baseChange S) (s ⊗ₜ[R] y) = s ⊗ₜ[R] GradedAlgEquiv.symm e y := by
  rw [baseChange_symm, baseChange_tmul]

/-- Scalar extension preserves the identity graded `R`-algebra equivalence. -/
@[simp] theorem baseChange_refl :
    (GradedAlgEquiv.refl R 𝒜).baseChange S =
      GradedAlgEquiv.refl S (fun i ↦ (𝒜 i).baseChange S) :=
  toGradedAlgHom_injective (GradedAlgHom.baseChange_id S)

/-- Scalar extension preserves composition of graded `R`-algebra equivalences. -/
@[simp] theorem baseChange_trans (e₁ : 𝒜 ≃ₐᵍ[R] ℬ) (e₂ : ℬ ≃ₐᵍ[R] 𝒞) :
    (GradedAlgEquiv.trans e₁ e₂).baseChange S =
      GradedAlgEquiv.trans (e₁.baseChange S) (e₂.baseChange S) :=
  toGradedAlgHom_injective (GradedAlgHom.baseChange_comp S e₂.toGradedAlgHom e₁.toGradedAlgHom).symm

end BaseChange

end GradedAlgEquiv
