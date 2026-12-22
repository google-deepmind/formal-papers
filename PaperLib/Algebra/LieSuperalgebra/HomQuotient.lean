module

public import PaperLib.Algebra.LieSuperalgebra.Morphism
public import PaperLib.Algebra.LieSuperalgebra.LocalMaps
public import TauCeti.LinearAlgebra.Graded.Prod

/-!
# Lie Superalgebra Quotients, Direct Products, Capability, and Epicenter

Foundational quotient, direct-product, and central-extension theory for Lie superalgebras over
commutative rings built on canonical `LieSuperalgebra.Hom` and `LieSuperalgebra.Equiv` from
`PaperLib.Algebra.LieSuperalgebra.Morphism` and graded ideals / quotient Lie superalgebras
(`quotientLieSuperalgebra`) from `PaperLib.Algebra.LieSuperalgebra.LocalMaps`: morphism
extensions (`Hom.rangeRestrict`, `Equiv.ofHom`), quotient universal property (`mkQ`,
`quotientLift`, `quotientKerEquivRange`, `quotientEquivOfSurjective`), binary direct products
(`TauCeti.Graded.prod`, `prod`), nilpotency of class two (`IsNilpotentOfClassAtMostTwo`,
`IsNilpotentOfClassTwo`), central extensions (`IsCentralExtension`), capability (`IsCapable`),
and the epicenter (`epicenter`) characterized both as the intersection of projected centers over
all central extensions and as the least graded ideal whose quotient is capable.

## Main declarations

- `LieSuperalgebra.Hom.isHomogeneous`, `LieSuperalgebra.Hom.bracket_mem_rangeSubmodule`,
  `LieSuperalgebra.Hom.rangeRestrict`, `LieSuperalgebra.Equiv.ofHom`,
  `LieSuperalgebra.Equiv.bijective`, `LieSuperalgebra.Equiv.injective`,
  `LieSuperalgebra.Equiv.surjective`: extensions of `Hom` and `Equiv`.
- `LieSuperalgebra.IsGradedIdeal.inf`, `LieSuperalgebra.isGradedIdeal_iInf`,
  `LieSuperalgebra.isGradedIdeal_sInf`, `LieSuperalgebra.Hom.isGradedIdeal_kerSubmodule`,
  `LieSuperalgebra.mkQ`, `LieSuperalgebra.quotientLift`, `LieSuperalgebra.quotientKerEquivRange`,
  `LieSuperalgebra.quotientEquivOfSurjective`: graded ideal lattice closure, quotient projections,
  and the First Isomorphism Theorem.
- `LieSuperalgebra.decompositionDirectProdGrading`,
  `LieSuperalgebra.prod`, `LieSuperalgebra.inl`, `LieSuperalgebra.inr`, `LieSuperalgebra.fst`,
  `LieSuperalgebra.snd`: binary direct product of Lie superalgebras over `TauCeti.Graded.prod`.
- `LieSuperalgebra.IsAbelian`, `LieSuperalgebra.IsNilpotentOfClassAtMostTwo`,
  `LieSuperalgebra.IsNilpotentOfClassTwo`: abelian and class-two nilpotent Lie superalgebras.
- `LieSuperalgebra.IsCentralExtension`, `LieSuperalgebra.IsCapable`,
  `LieSuperalgebra.epicenter`, `LieSuperalgebra.isCapable_quotient_epicenter`,
  `LieSuperalgebra.epicenter_le_of_isCapable_quotient`,
  `LieSuperalgebra.isLeast_isCapable_quotient`,
  `LieSuperalgebra.epicenter_eq_sInf_isCapable_quotient`,
  `LieSuperalgebra.isCapable_iff_epicenter_eq_bot`: central extensions, capability, and the
  epicenter characterization theorems.

## References

* Ibrahem Yakzan Hasan, Rudra Narayan Padhan, *Finite-dimensional nilpotent Lie superalgebras of
  class two and skew-supersymmetric bilinear maps*, arXiv:2303.15088 (2023) (source licensed
  under CC0 1.0).
-/

public section

namespace LieSuperalgebra

open Superalgebra

private lemma bracket_eq_zero_of_mem_center_right {R L : Type*} [CommRing R] [AddCommGroup L]
    [_root_.Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra R ℒ] (x : L) {y : L} (hy : y ∈ centerSubmodule ℒ) : bracket ℒ x y = 0 := by
  have hhom : ∀ {i j : ZMod 2} {a b : L},
      a ∈ ℒ i → b ∈ ℒ j → b ∈ centerSubmodule ℒ → bracket ℒ a b = 0 :=
    fun {i j a b} ha hb hbZ ↦ by
      rw [bracket_skew ha hb, (mem_centerSubmodule_iff ℒ).mp hbZ a, smul_zero, neg_zero]
  rw [← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y]
  simp only [map_add, LinearMap.add_apply]
  rw [hhom (proj_mem ℒ 0 x) (proj_mem ℒ 0 y) (isGradedSubmodule_centerSubmodule ℒ 0 y hy),
      hhom (proj_mem ℒ 0 x) (proj_mem ℒ 1 y) (isGradedSubmodule_centerSubmodule ℒ 1 y hy),
      hhom (proj_mem ℒ 1 x) (proj_mem ℒ 0 y) (isGradedSubmodule_centerSubmodule ℒ 0 y hy),
      hhom (proj_mem ℒ 1 x) (proj_mem ℒ 1 y) (isGradedSubmodule_centerSubmodule ℒ 1 y hy)]
  simp

/-! ### Lie superalgebra morphism and equivalence extensions -/

/-- Helper turning a degree-`0` (`i + 0`) grading-preservation proof into `Hom.map_mem'`. -/
theorem map_mem_of_add_zero {R L₁ L₂ : Type*} [CommRing R] [AddCommGroup L₁] [_root_.Module R L₁]
    [AddCommGroup L₂] [_root_.Module R L₂]
    {ℒ₁ : ZMod 2 → Submodule R L₁} {ℒ₂ : ZMod 2 → Submodule R L₂} {g : L₁ → L₂}
    (h : ∀ i x, x ∈ ℒ₁ i → g x ∈ ℒ₂ (i + 0)) :
    ∀ ⦃i : ZMod 2⦄ ⦃x : L₁⦄, x ∈ ℒ₁ i → g x ∈ ℒ₂ i :=
  fun _ _ hx ↦ by simpa only [add_zero] using h _ _ hx

section HomBasic
variable {R L₁ L₂ L₃ : Type*} [CommRing R]
  [AddCommGroup L₁] [_root_.Module R L₁] [AddCommGroup L₂] [_root_.Module R L₂]
  [AddCommGroup L₃] [_root_.Module R L₃]
variable {ℒ₁ : ZMod 2 → Submodule R L₁} {ℒ₂ : ZMod 2 → Submodule R L₂}
  {ℒ₃ : ZMod 2 → Submodule R L₃}
variable [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂] [DirectSum.Decomposition ℒ₃]
variable [LieSuperalgebra R ℒ₁] [LieSuperalgebra R ℒ₂] [LieSuperalgebra R ℒ₃]

/-- Coercion of `f.toLinearMap` agrees with `f`. -/
@[simp, grind =] theorem Hom.toLinearMap_apply (f : Hom R ℒ₁ ℒ₂) (x : L₁) : f.toLinearMap x = f x :=
  rfl

/-- The underlying linear map of a Lie superalgebra homomorphism is homogeneous of degree `0`. -/
theorem Hom.isHomogeneous (f : Hom R ℒ₁ ℒ₂) :
    LinearMap.IsHomogeneous f.toLinearMap ℒ₁ ℒ₂ 0 :=
  LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
    simpa only [add_zero, Hom.toLinearMap_apply] using f.map_mem hx

/-- A Lie superalgebra homomorphism maps each homogeneous piece `ℒ₁ i` into `ℒ₂ i`. -/
theorem Hom.map_mem_grading (f : Hom R ℒ₁ ℒ₂) {i : ZMod 2} {x : L₁} (hx : x ∈ ℒ₁ i) :
    f x ∈ ℒ₂ i := f.map_mem hx

/-- A Lie superalgebra homomorphism commutes with homogeneous projections. -/
theorem Hom.proj_map (f : Hom R ℒ₁ ℒ₂) (i : ZMod 2) (x : L₁) :
    proj ℒ₂ i (f x) = f (proj ℒ₁ i x) := (f.map_proj i x).symm

/-- Definitional unfolding of `(Hom.id R ℒ).toLinearMap`. -/
theorem Hom.toLinearMap_id : (Hom.id R ℒ₁).toLinearMap = LinearMap.id := by rfl

/-- Definitional unfolding of `(g.comp f).toLinearMap`. -/
theorem Hom.toLinearMap_comp (g : Hom R ℒ₂ ℒ₃) (f : Hom R ℒ₁ ℒ₂) :
    (g.comp f).toLinearMap = g.toLinearMap.comp f.toLinearMap := by rfl

/-- The image of a Lie superalgebra homomorphism is closed under the superbracket. -/
theorem Hom.bracket_mem_rangeSubmodule (f : Hom R ℒ₁ ℒ₂) :
    ∀ y₁ ∈ f.rangeSubmodule, ∀ y₂ ∈ f.rangeSubmodule, bracket ℒ₂ y₁ y₂ ∈ f.rangeSubmodule := by
  rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩; exact ⟨bracket ℒ₁ x₁ x₂, f.map_bracket x₁ x₂⟩

/-- Codomain restriction of a Lie superalgebra homomorphism to its graded image. -/
def Hom.rangeRestrict (f : Hom R ℒ₁ ℒ₂) :
    let _ := decompositionSubGrading ℒ₂ f.isGradedSubmodule_rangeSubmodule
    let _ := subalgebra ℒ₂ f.isGradedSubmodule_rangeSubmodule f.bracket_mem_rangeSubmodule
    Hom R ℒ₁ (subGrading ℒ₂ f.rangeSubmodule) :=
  let _ := decompositionSubGrading ℒ₂ f.isGradedSubmodule_rangeSubmodule
  let _ := subalgebra ℒ₂ f.isGradedSubmodule_rangeSubmodule f.bracket_mem_rangeSubmodule
  { toLinearMap := f.toLinearMap.rangeRestrict
    map_mem' := LieSuperalgebra.map_mem_of_add_zero fun _ _ hx ↦ by
      rw [add_zero]; exact f.map_mem_grading hx
    map_bracket' := fun x y ↦ Subtype.ext (f.map_bracket x y) }

/-- Coercion of `f.rangeRestrict x` equals `f x`. -/
@[simp] theorem Hom.coe_rangeRestrict_apply (f : Hom R ℒ₁ ℒ₂) (x : L₁) :
    let _ := decompositionSubGrading ℒ₂ f.isGradedSubmodule_rangeSubmodule
    let _ := subalgebra ℒ₂ f.isGradedSubmodule_rangeSubmodule f.bracket_mem_rangeSubmodule
    ((f.rangeRestrict x : ↥f.rangeSubmodule) : L₂) = f x := by rfl

end HomBasic

section EquivHelpers
variable {R L₁ L₂ : Type*} [CommRing R]
  [AddCommGroup L₁] [_root_.Module R L₁] [AddCommGroup L₂] [_root_.Module R L₂]
variable {ℒ₁ : ZMod 2 → Submodule R L₁} {ℒ₂ : ZMod 2 → Submodule R L₂}
variable [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
variable [LieSuperalgebra R ℒ₁] [LieSuperalgebra R ℒ₂]

/-- Construct a Lie superalgebra equivalence from mutually inverse homomorphisms. -/
def Equiv.ofHom (toHom : Hom R ℒ₁ ℒ₂) (invHom : Hom R ℒ₂ ℒ₁)
    (left_inv : ∀ x : L₁, invHom (toHom x) = x) (right_inv : ∀ y : L₂, toHom (invHom y) = y) :
    Equiv R ℒ₁ ℒ₂ where
  toFun := toHom
  invFun := invHom
  left_inv := left_inv
  right_inv := right_inv
  map_add' := toHom.map_add'
  map_smul' := toHom.map_smul'
  map_mem' := toHom.map_mem'
  map_bracket' := toHom.map_bracket'

/-- Evaluation of `Equiv.ofHom`. -/
@[simp, grind =] theorem Equiv.ofHom_apply (toHom : Hom R ℒ₁ ℒ₂) (invHom : Hom R ℒ₂ ℒ₁)
    (left_inv : ∀ x : L₁, invHom (toHom x) = x) (right_inv : ∀ y : L₂, toHom (invHom y) = y)
    (x : L₁) :
    Equiv.ofHom toHom invHom left_inv right_inv x = toHom x := by rfl

/-- Inverse evaluation of `Equiv.ofHom`. -/
@[simp, grind =] theorem Equiv.ofHom_symm_apply (toHom : Hom R ℒ₁ ℒ₂) (invHom : Hom R ℒ₂ ℒ₁)
    (left_inv : ∀ x : L₁, invHom (toHom x) = x) (right_inv : ∀ y : L₂, toHom (invHom y) = y)
    (y : L₂) :
    (Equiv.ofHom toHom invHom left_inv right_inv).symm y = invHom y := by rfl

/-- Every Lie superalgebra equivalence is bijective. -/
theorem Equiv.bijective (e : Equiv R ℒ₁ ℒ₂) : Function.Bijective e := EquivLike.bijective e

/-- Every Lie superalgebra equivalence is injective. -/
theorem Equiv.injective (e : Equiv R ℒ₁ ℒ₂) : Function.Injective e := EquivLike.injective e

/-- Every Lie superalgebra equivalence is surjective. -/
theorem Equiv.surjective (e : Equiv R ℒ₁ ℒ₂) : Function.Surjective e := EquivLike.surjective e

end EquivHelpers

/-! ### Graded ideals and quotient Lie superalgebras -/

section GradedIdeal
variable {R L : Type*} [CommRing R] [AddCommGroup L] [_root_.Module R L]
variable {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- Intersection of two graded ideals is a graded ideal. -/
theorem IsGradedIdeal.inf {I J : Submodule R L}
    (hI : IsGradedIdeal ℒ I) (hJ : IsGradedIdeal ℒ J) : IsGradedIdeal ℒ (I ⊓ J) :=
  (isGradedIdeal_iff ℒ).mpr
    ⟨fun i x hx ↦ ⟨hI.isGradedSubmodule i x hx.1, hJ.isGradedSubmodule i x hx.2⟩,
     fun _ hx y ↦ ⟨hI.bracket_mem_left hx.1 y, hJ.bracket_mem_left hx.2 y⟩⟩

variable (ℒ)

/-- Indexed infimum of graded ideals is a graded ideal. -/
theorem isGradedIdeal_iInf {ι : Sort*} {S : ι → Submodule R L}
    (hS : ∀ i, IsGradedIdeal ℒ (S i)) : IsGradedIdeal ℒ (⨅ i, S i) :=
  (isGradedIdeal_iff ℒ).mpr
    ⟨fun d x hx ↦ (Submodule.mem_iInf _).mpr fun i ↦
        (hS i).isGradedSubmodule d x ((Submodule.mem_iInf _).mp hx i),
     fun _ hx y ↦ (Submodule.mem_iInf _).mpr fun i ↦
        (hS i).bracket_mem_left ((Submodule.mem_iInf _).mp hx i) y⟩

/-- Infimum of a set of graded ideals is a graded ideal. -/
theorem isGradedIdeal_sInf {𝒮 : Set (Submodule R L)}
    (h𝒮 : ∀ I ∈ 𝒮, IsGradedIdeal ℒ I) : IsGradedIdeal ℒ (sInf 𝒮) := by
  rw [sInf_eq_iInf]
  exact isGradedIdeal_iInf ℒ fun I ↦ isGradedIdeal_iInf ℒ fun hI ↦ h𝒮 I hI

end GradedIdeal

/-- The kernel of any Lie superalgebra homomorphism is a graded ideal of the domain. -/
theorem Hom.isGradedIdeal_kerSubmodule {R L₁ L₂ : Type*} [CommRing R]
    [AddCommGroup L₁] [_root_.Module R L₁] [AddCommGroup L₂] [_root_.Module R L₂]
    {ℒ₁ : ZMod 2 → Submodule R L₁} {ℒ₂ : ZMod 2 → Submodule R L₂}
    [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [LieSuperalgebra R ℒ₁] [LieSuperalgebra R ℒ₂] (f : Hom R ℒ₁ ℒ₂) :
    IsGradedIdeal ℒ₁ f.kerSubmodule :=
  (isGradedIdeal_iff ℒ₁).mpr
    ⟨f.isGradedSubmodule_kerSubmodule, fun _ hx _ ↦ f.bracket_mem_kerSubmodule hx⟩

section Quotient
variable {R L : Type*} [CommRing R] [AddCommGroup L] [_root_.Module R L]

/-- The quotient image of a homogeneous element `x ∈ ℒ i` lies in `quotientGrading ℒ I i`. -/
theorem mkQ_mem_quotientGrading (ℒ : ZMod 2 → Submodule R L) (I : Submodule R L)
    {i : ZMod 2} {x : L} (hx : x ∈ ℒ i) : I.mkQ x ∈ quotientGrading ℒ I i :=
  mem_quotientGrading_mk ℒ hx

/-- Homogeneous projection on `quotientGrading ℒ I` commutes with `Submodule.Quotient.mk`. -/
theorem proj_quotientGrading_mkQ (ℒ : ZMod 2 → Submodule R L)
    [DirectSum.Decomposition ℒ] {I : Submodule R L} (hI : IsGradedSubmodule ℒ I)
    (i : ZMod 2) (x : L) :
    let _ := decompositionQuotientGrading ℒ hI
    proj (quotientGrading ℒ I) i (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (proj ℒ i x) := by
  let _ := decompositionQuotientGrading ℒ hI
  exact coe_proj_quotientGrading ℒ i x

variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- The canonical quotient homomorphism `L → L ⧸ I` for a graded ideal `I`. -/
def mkQ {I : Submodule R L} (hI : IsGradedIdeal ℒ I) :
    let _ := decompositionQuotientGrading ℒ hI.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hI
    Hom R ℒ (quotientGrading ℒ I) :=
  let _ := decompositionQuotientGrading ℒ hI.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ hI
  { toLinearMap := I.mkQ
    map_mem' := LieSuperalgebra.map_mem_of_add_zero fun _ _ hx ↦ by
      rw [add_zero]; exact mkQ_mem_quotientGrading ℒ I hx
    map_bracket' := fun x y ↦ (quotientLieSuperalgebra_bracket_mk ℒ hI x y).symm }

/-- Evaluation of `mkQ ℒ hI`. -/
@[simp] theorem mkQ_apply {I : Submodule R L} (hI : IsGradedIdeal ℒ I) (x : L) :
    let _ := decompositionQuotientGrading ℒ hI.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hI
    mkQ ℒ hI x = I.mkQ x := by rfl

/-- The canonical quotient homomorphism `mkQ ℒ hI` is surjective. -/
theorem mkQ_surjective {I : Submodule R L} (hI : IsGradedIdeal ℒ I) :
    let _ := decompositionQuotientGrading ℒ hI.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hI
    Function.Surjective (mkQ ℒ hI) :=
  Submodule.mkQ_surjective I

/-- The kernel of `mkQ ℒ hI` equals `I`. -/
@[simp] theorem kerSubmodule_mkQ {I : Submodule R L} (hI : IsGradedIdeal ℒ I) :
    let _ := decompositionQuotientGrading ℒ hI.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hI
    (mkQ ℒ hI).kerSubmodule = I :=
  Submodule.ker_mkQ I

end Quotient

section QuotientUniversal
variable {R L₁ L₂ : Type*} [CommRing R] [AddCommGroup L₁] [_root_.Module R L₁]
  [AddCommGroup L₂] [_root_.Module R L₂]
variable {ℒ₁ : ZMod 2 → Submodule R L₁} {ℒ₂ : ZMod 2 → Submodule R L₂}
variable [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
variable [LieSuperalgebra R ℒ₁] [LieSuperalgebra R ℒ₂]

/-- Universal property of the quotient Lie superalgebra: a homomorphism `f : Hom R ℒ₁ ℒ₂`
vanishing on a graded ideal `I` descends uniquely to `Hom R (quotientGrading ℒ₁ I) ℒ₂`. -/
def quotientLift {I : Submodule R L₁} (hI : IsGradedIdeal ℒ₁ I) (f : Hom R ℒ₁ ℒ₂)
    (hf : I ≤ f.kerSubmodule) :
    let _ := decompositionQuotientGrading ℒ₁ hI.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ₁ hI
    Hom R (quotientGrading ℒ₁ I) ℒ₂ :=
  let _ := decompositionQuotientGrading ℒ₁ hI.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ₁ hI
  { toLinearMap := I.liftQ f.toLinearMap hf
    map_mem' := LieSuperalgebra.map_mem_of_add_zero <| by
      rintro i _ h
      obtain ⟨x, hx, rfl⟩ := (mem_quotientGrading_iff).mp h
      rw [add_zero]
      exact f.map_mem_grading hx
    map_bracket' := fun q₁ q₂ ↦
      Submodule.Quotient.induction_on I q₁ fun x ↦
        Submodule.Quotient.induction_on I q₂ fun y ↦ by
          change I.liftQ f.toLinearMap hf ((quotientLieSuperalgebra ℒ₁ hI).bracket
            (Submodule.Quotient.mk x) (Submodule.Quotient.mk y)) = bracket ℒ₂ (f x) (f y)
          rw [quotientLieSuperalgebra_bracket_mk]
          exact f.map_bracket x y }

/-- Evaluation of `quotientLift` on cosets `Submodule.Quotient.mk x`. -/
@[simp] theorem quotientLift_mkQ {I : Submodule R L₁} (hI : IsGradedIdeal ℒ₁ I)
    (f : Hom R ℒ₁ ℒ₂) (hf : I ≤ f.kerSubmodule) (x : L₁) :
    let _ := decompositionQuotientGrading ℒ₁ hI.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ₁ hI
    quotientLift hI f hf (Submodule.Quotient.mk x) = f x := by rfl

/-- Factorization `quotientLift hI f hf ∘ mkQ ℒ₁ hI = f`. -/
theorem quotientLift_comp_mkQ {I : Submodule R L₁} (hI : IsGradedIdeal ℒ₁ I)
    (f : Hom R ℒ₁ ℒ₂) (hf : I ≤ f.kerSubmodule) :
    let _ := decompositionQuotientGrading ℒ₁ hI.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ₁ hI
    (quotientLift hI f hf).comp (mkQ ℒ₁ hI) = f :=
  Hom.ext fun _ ↦ by rfl

/-- **First Isomorphism Theorem** for Lie superalgebras:
`L₁ ⧸ f.kerSubmodule ≃ₗₛ[R] f.rangeSubmodule`. -/
noncomputable def quotientKerEquivRange (f : Hom R ℒ₁ ℒ₂) :
    let _ := decompositionQuotientGrading ℒ₁ f.isGradedIdeal_kerSubmodule.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ₁ f.isGradedIdeal_kerSubmodule
    let _ := decompositionSubGrading ℒ₂ f.isGradedSubmodule_rangeSubmodule
    let _ := subalgebra ℒ₂ f.isGradedSubmodule_rangeSubmodule f.bracket_mem_rangeSubmodule
    Equiv R (quotientGrading ℒ₁ f.kerSubmodule) (subGrading ℒ₂ f.rangeSubmodule) :=
  let _ := decompositionQuotientGrading ℒ₁ f.isGradedIdeal_kerSubmodule.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ₁ f.isGradedIdeal_kerSubmodule
  let _ := decompositionSubGrading ℒ₂ f.isGradedSubmodule_rangeSubmodule
  let _ := subalgebra ℒ₂ f.isGradedSubmodule_rangeSubmodule f.bracket_mem_rangeSubmodule
  Equiv.ofBijective
    (quotientLift f.isGradedIdeal_kerSubmodule f.rangeRestrict (fun _ hx ↦ Subtype.ext hx))
    ⟨fun q₁ q₂ ↦ Submodule.Quotient.induction_on f.kerSubmodule q₁ fun x₁ ↦
        Submodule.Quotient.induction_on f.kerSubmodule q₂ fun x₂ h ↦
          (Submodule.Quotient.eq f.kerSubmodule).mpr <|
            (f.mem_kerSubmodule_iff).mpr <| by
              rw [map_sub, sub_eq_zero]
              exact congrArg Subtype.val h,
     fun ⟨_, x, hx⟩ ↦ ⟨Submodule.Quotient.mk x, Subtype.ext hx⟩⟩

/-- A surjective Lie superalgebra homomorphism `f : Hom R ℒ₁ ℒ₂` induces an equivalence
`L₁ ⧸ f.kerSubmodule ≃ₗₛ[R] L₂`. -/
noncomputable def quotientEquivOfSurjective (f : Hom R ℒ₁ ℒ₂) (hf : Function.Surjective f) :
    let _ := decompositionQuotientGrading ℒ₁ f.isGradedIdeal_kerSubmodule.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ₁ f.isGradedIdeal_kerSubmodule
    Equiv R (quotientGrading ℒ₁ f.kerSubmodule) ℒ₂ :=
  let _ := decompositionQuotientGrading ℒ₁ f.isGradedIdeal_kerSubmodule.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ₁ f.isGradedIdeal_kerSubmodule
  Equiv.ofBijective (quotientLift f.isGradedIdeal_kerSubmodule f le_rfl)
    ⟨fun q₁ q₂ ↦ Submodule.Quotient.induction_on f.kerSubmodule q₁ fun x₁ ↦
        Submodule.Quotient.induction_on f.kerSubmodule q₂ fun x₂ h ↦
          (Submodule.Quotient.eq f.kerSubmodule).mpr <|
            (f.mem_kerSubmodule_iff).mpr <| by rw [map_sub, sub_eq_zero]; exact h,
     fun y ↦ let ⟨x, hx⟩ := hf y; ⟨Submodule.Quotient.mk x, hx⟩⟩

end QuotientUniversal

/-! ### Binary direct products, abelian, and class-two nilpotent Lie superalgebras -/

section DirectProduct
variable {R L₁ L₂ : Type*} [CommRing R] [AddCommGroup L₁] [_root_.Module R L₁]
  [AddCommGroup L₂] [_root_.Module R L₂]

/-- Computable internal `ZMod 2`-decomposition on `L₁ × L₂` along `TauCeti.Graded.prod ℒ₁ ℒ₂`. -/
@[instance_reducible] def decompositionDirectProdGrading
    (ℒ₁ : ZMod 2 → Submodule R L₁) (ℒ₂ : ZMod 2 → Submodule R L₂)
    [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂] :
    DirectSum.Decomposition (TauCeti.Graded.prod ℒ₁ ℒ₂) :=
  let p (i : ZMod 2) : (L₁ × L₂) →ₗ[R] ↥(TauCeti.Graded.prod ℒ₁ ℒ₂ i) :=
    { toFun := fun x ↦ ⟨(proj ℒ₁ i x.1, proj ℒ₂ i x.2),
        TauCeti.Graded.mem_prod.mpr ⟨proj_mem ℒ₁ i x.1, proj_mem ℒ₂ i x.2⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _))
      map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext (map_smul _ _ _) (map_smul _ _ _)) }
  DirectSum.Decomposition.ofLinearMap (TauCeti.Graded.prod ℒ₁ ℒ₂)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(TauCeti.Graded.prod ℒ₁ ℒ₂ i)) 0).comp (p 0) +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(TauCeti.Graded.prod ℒ₁ ℒ₂ i)) 1).comp (p 1))
    (LinearMap.ext fun x ↦ by
      simp only [p, LinearMap.comp_apply, LinearMap.add_apply, map_add,
        DirectSum.coeLinearMap_lof, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
      exact Prod.ext (proj_zero_add_proj_one ℒ₁ x.1) (proj_zero_add_proj_one ℒ₂ x.2))
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      have hy := TauCeti.Graded.mem_prod.mp y.property
      rcases eq_zero_or_eq_one i with rfl | rfl
      · have h0 : p 0 y.val = y :=
          Subtype.ext (Prod.ext (proj_of_mem_same ℒ₁ hy.1) (proj_of_mem_same ℒ₂ hy.2))
        have h1 : p 1 y.val = 0 := Subtype.ext (Prod.ext
          (proj_of_mem_ne ℒ₁ hy.1 (by decide)) (proj_of_mem_ne ℒ₂ hy.2 (by decide)))
        rw [h0, h1, map_zero, add_zero]
      · have h0 : p 0 y.val = 0 := Subtype.ext (Prod.ext
          (proj_of_mem_ne ℒ₁ hy.1 (by decide)) (proj_of_mem_ne ℒ₂ hy.2 (by decide)))
        have h1 : p 1 y.val = y :=
          Subtype.ext (Prod.ext (proj_of_mem_same ℒ₁ hy.1) (proj_of_mem_same ℒ₂ hy.2))
        rw [h0, h1, map_zero, zero_add])

variable (ℒ₁ : ZMod 2 → Submodule R L₁) (ℒ₂ : ZMod 2 → Submodule R L₂)
variable [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
variable [LieSuperalgebra R ℒ₁] [LieSuperalgebra R ℒ₂]

/-- The direct product Lie superalgebra structure on `(L₁ × L₂, TauCeti.Graded.prod ℒ₁ ℒ₂)`. -/
@[instance_reducible] def prod :
    let _ := decompositionDirectProdGrading ℒ₁ ℒ₂
    LieSuperalgebra R (TauCeti.Graded.prod ℒ₁ ℒ₂) :=
  let _ := decompositionDirectProdGrading ℒ₁ ℒ₂
  { bracket := LinearMap.mk₂ R (fun x y ↦ (bracket ℒ₁ x.1 y.1, bracket ℒ₂ x.2 y.2))
      (fun _ _ _ ↦ Prod.ext (by simp) (by simp))
      (fun _ _ _ ↦ Prod.ext (by simp) (by simp))
      (fun _ _ _ ↦ Prod.ext (by simp) (by simp))
      (fun _ _ _ ↦ Prod.ext (by simp) (by simp))
    bracket_mem_grading := fun {_ _ _ _} hx hy ↦
      TauCeti.Graded.mem_prod.mpr
        ⟨bracket_mem_grading (TauCeti.Graded.mem_prod.mp hx).1 (TauCeti.Graded.mem_prod.mp hy).1,
         bracket_mem_grading (TauCeti.Graded.mem_prod.mp hx).2 (TauCeti.Graded.mem_prod.mp hy).2⟩
    bracket_skew := fun {_ _ _ _} hx hy ↦
      Prod.ext (bracket_skew (TauCeti.Graded.mem_prod.mp hx).1 (TauCeti.Graded.mem_prod.mp hy).1)
        (bracket_skew (TauCeti.Graded.mem_prod.mp hx).2 (TauCeti.Graded.mem_prod.mp hy).2)
    bracket_jacobi := fun {_ _ _ _} z hx hy ↦
      Prod.ext
        (bracket_jacobi z.1 (TauCeti.Graded.mem_prod.mp hx).1 (TauCeti.Graded.mem_prod.mp hy).1)
        (bracket_jacobi z.2 (TauCeti.Graded.mem_prod.mp hx).2 (TauCeti.Graded.mem_prod.mp hy).2) }

/-- Evaluation of the direct product superbracket. -/
@[simp] theorem prod_bracket_apply (x y : L₁ × L₂) :
    let _ := decompositionDirectProdGrading ℒ₁ ℒ₂
    (prod ℒ₁ ℒ₂).bracket x y = (bracket ℒ₁ x.1 y.1, bracket ℒ₂ x.2 y.2) := by rfl

/-- Left canonical inclusion `L₁ → L₁ × L₂` as a Lie superalgebra homomorphism. -/
def inl :
    let _ := decompositionDirectProdGrading ℒ₁ ℒ₂; let _ := prod ℒ₁ ℒ₂
    Hom R ℒ₁ (TauCeti.Graded.prod ℒ₁ ℒ₂) :=
  let _ := decompositionDirectProdGrading ℒ₁ ℒ₂; let _ := prod ℒ₁ ℒ₂
  { toLinearMap := LinearMap.inl R L₁ L₂
    map_mem' := LieSuperalgebra.map_mem_of_add_zero
      (LinearMap.isHomogeneous_def.mp (LinearMap.isHomogeneous_inl ℒ₁ ℒ₂))
    map_bracket' := fun _ _ ↦ Prod.ext rfl (by simp) }

/-- Right canonical inclusion `L₂ → L₁ × L₂` as a Lie superalgebra homomorphism. -/
def inr :
    let _ := decompositionDirectProdGrading ℒ₁ ℒ₂; let _ := prod ℒ₁ ℒ₂
    Hom R ℒ₂ (TauCeti.Graded.prod ℒ₁ ℒ₂) :=
  let _ := decompositionDirectProdGrading ℒ₁ ℒ₂; let _ := prod ℒ₁ ℒ₂
  { toLinearMap := LinearMap.inr R L₁ L₂
    map_mem' := LieSuperalgebra.map_mem_of_add_zero
      (LinearMap.isHomogeneous_def.mp (LinearMap.isHomogeneous_inr ℒ₁ ℒ₂))
    map_bracket' := fun _ _ ↦ Prod.ext (by simp) rfl }

/-- First canonical projection `L₁ × L₂ → L₁` as a Lie superalgebra homomorphism. -/
def fst :
    let _ := decompositionDirectProdGrading ℒ₁ ℒ₂; let _ := prod ℒ₁ ℒ₂
    Hom R (TauCeti.Graded.prod ℒ₁ ℒ₂) ℒ₁ :=
  let _ := decompositionDirectProdGrading ℒ₁ ℒ₂; let _ := prod ℒ₁ ℒ₂
  { toLinearMap := LinearMap.fst R L₁ L₂
    map_mem' := LieSuperalgebra.map_mem_of_add_zero
      (LinearMap.isHomogeneous_def.mp (LinearMap.isHomogeneous_fst ℒ₁ ℒ₂))
    map_bracket' := fun _ _ ↦ rfl }

/-- Second canonical projection `L₁ × L₂ → L₂` as a Lie superalgebra homomorphism. -/
def snd :
    let _ := decompositionDirectProdGrading ℒ₁ ℒ₂; let _ := prod ℒ₁ ℒ₂
    Hom R (TauCeti.Graded.prod ℒ₁ ℒ₂) ℒ₂ :=
  let _ := decompositionDirectProdGrading ℒ₁ ℒ₂; let _ := prod ℒ₁ ℒ₂
  { toLinearMap := LinearMap.snd R L₁ L₂
    map_mem' := LieSuperalgebra.map_mem_of_add_zero
      (LinearMap.isHomogeneous_def.mp (LinearMap.isHomogeneous_snd ℒ₁ ℒ₂))
    map_bracket' := fun _ _ ↦ rfl }

/-- Evaluation of `inl`. -/
@[simp] theorem inl_apply (x : L₁) :
    let _ := decompositionDirectProdGrading ℒ₁ ℒ₂; let _ := prod ℒ₁ ℒ₂
    inl ℒ₁ ℒ₂ x = (x, 0) := by rfl

/-- Evaluation of `inr`. -/
@[simp] theorem inr_apply (y : L₂) :
    let _ := decompositionDirectProdGrading ℒ₁ ℒ₂; let _ := prod ℒ₁ ℒ₂
    inr ℒ₁ ℒ₂ y = (0, y) := by rfl

/-- Evaluation of `fst`. -/
@[simp] theorem fst_apply (p : L₁ × L₂) :
    let _ := decompositionDirectProdGrading ℒ₁ ℒ₂; let _ := prod ℒ₁ ℒ₂
    fst ℒ₁ ℒ₂ p = p.1 := by rfl

/-- Evaluation of `snd`. -/
@[simp] theorem snd_apply (p : L₁ × L₂) :
    let _ := decompositionDirectProdGrading ℒ₁ ℒ₂; let _ := prod ℒ₁ ℒ₂
    snd ℒ₁ ℒ₂ p = p.2 := by rfl

end DirectProduct

section Nilpotency
variable {R L : Type*} [CommRing R] [AddCommGroup L] [_root_.Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- A Lie superalgebra `(L, ℒ)` is abelian if its derived submodule `[L, L]` is trivial. -/
def IsAbelian : Prop := derivedSubmodule ℒ = ⊥

/-- Definitional unfolding of `IsAbelian ℒ`. -/
theorem isAbelian_def : IsAbelian ℒ = (derivedSubmodule ℒ = ⊥) := by rfl

/-- A Lie superalgebra is abelian iff all superbrackets vanish identically. -/
@[simp, grind =] theorem isAbelian_iff : IsAbelian ℒ ↔ ∀ x y : L, bracket ℒ x y = 0 := by
  rw [isAbelian_def, ← le_bot_iff, derivedSubmodule_le_iff]; simp only [Submodule.mem_bot]

/-- A Lie superalgebra `(L, ℒ)` is nilpotent of class at most two if `[x, [y, z]] = 0` for all
`x, y, z ∈ L`. -/
def IsNilpotentOfClassAtMostTwo : Prop := ∀ x y z : L, bracket ℒ x (bracket ℒ y z) = 0

/-- Definitional unfolding of `IsNilpotentOfClassAtMostTwo ℒ`. -/
theorem isNilpotentOfClassAtMostTwo_def :
    IsNilpotentOfClassAtMostTwo ℒ = (∀ x y z : L, bracket ℒ x (bracket ℒ y z) = 0) := by rfl

/-- A Lie superalgebra is nilpotent of class at most two iff `[L, L] ≤ Z(L)`. -/
@[simp, grind =] theorem isNilpotentOfClassAtMostTwo_iff_derivedSubmodule_le_center :
    IsNilpotentOfClassAtMostTwo ℒ ↔ derivedSubmodule ℒ ≤ centerSubmodule ℒ := by
  rw [isNilpotentOfClassAtMostTwo_def, derivedSubmodule_le_iff]
  refine ⟨fun h y z ↦ (mem_centerSubmodule_iff ℒ).mpr fun x ↦ ?_, fun h x y z ↦ ?_⟩
  · have hhom : ∀ {i j k : ZMod 2} {a b c : L},
        a ∈ ℒ i → b ∈ ℒ j → c ∈ ℒ k → bracket ℒ (bracket ℒ a b) c = 0 :=
      fun {i j k a b c} ha hb hc ↦ by
        rw [bracket_skew (bracket_mem_grading ha hb) hc, h c a b, smul_zero, neg_zero]
    rw [← proj_zero_add_proj_one ℒ y, ← proj_zero_add_proj_one ℒ z, ← proj_zero_add_proj_one ℒ x]
    simp only [map_add, LinearMap.add_apply]
    rw [hhom (proj_mem ℒ 0 y) (proj_mem ℒ 0 z) (proj_mem ℒ 0 x),
        hhom (proj_mem ℒ 1 y) (proj_mem ℒ 0 z) (proj_mem ℒ 0 x),
        hhom (proj_mem ℒ 0 y) (proj_mem ℒ 1 z) (proj_mem ℒ 0 x),
        hhom (proj_mem ℒ 1 y) (proj_mem ℒ 1 z) (proj_mem ℒ 0 x),
        hhom (proj_mem ℒ 0 y) (proj_mem ℒ 0 z) (proj_mem ℒ 1 x),
        hhom (proj_mem ℒ 1 y) (proj_mem ℒ 0 z) (proj_mem ℒ 1 x),
        hhom (proj_mem ℒ 0 y) (proj_mem ℒ 1 z) (proj_mem ℒ 1 x),
        hhom (proj_mem ℒ 1 y) (proj_mem ℒ 1 z) (proj_mem ℒ 1 x)]
    simp
  · exact bracket_eq_zero_of_mem_center_right ℒ x (h y z)

/-- A Lie superalgebra `(L, ℒ)` is nilpotent of class two if `[L, L] ≠ ⊥` and `[L, L] ≤ Z(L)`. -/
def IsNilpotentOfClassTwo : Prop := ¬ IsAbelian ℒ ∧ IsNilpotentOfClassAtMostTwo ℒ

/-- Definitional unfolding of `IsNilpotentOfClassTwo ℒ`. -/
theorem isNilpotentOfClassTwo_def :
    IsNilpotentOfClassTwo ℒ = (¬ IsAbelian ℒ ∧ IsNilpotentOfClassAtMostTwo ℒ) := by rfl

/-- A Lie superalgebra is nilpotent of class two iff `[L, L] ≠ ⊥` and `[L, L] ≤ Z(L)`. -/
@[simp, grind =] theorem isNilpotentOfClassTwo_iff :
    IsNilpotentOfClassTwo ℒ ↔ derivedSubmodule ℒ ≠ ⊥ ∧ derivedSubmodule ℒ ≤ centerSubmodule ℒ := by
  rw [isNilpotentOfClassTwo_def, isAbelian_def,
    isNilpotentOfClassAtMostTwo_iff_derivedSubmodule_le_center]

end Nilpotency

/-! ### Central extensions, capability, and the epicenter -/

section CentralExtension
variable {R E L : Type*} [CommRing R] [AddCommGroup E] [_root_.Module R E]
  [AddCommGroup L] [_root_.Module R L]
variable {ℰ : ZMod 2 → Submodule R E} {ℒ : ZMod 2 → Submodule R L}
variable [DirectSum.Decomposition ℰ] [DirectSum.Decomposition ℒ]
variable [LieSuperalgebra R ℰ] [LieSuperalgebra R ℒ]

/-- A central extension of a Lie superalgebra `(L, ℒ)` is a surjective Lie superalgebra
homomorphism `p : Hom R ℰ ℒ` whose kernel is contained in the center `Z(E)`. -/
structure IsCentralExtension (p : Hom R ℰ ℒ) : Prop where
  /-- The projection `p` is surjective. -/
  surjective : Function.Surjective p
  /-- The kernel of `p` lies in `centerSubmodule ℰ`. -/
  ker_le_center : p.kerSubmodule ≤ centerSubmodule ℰ

end CentralExtension

/-- The identity homomorphism `Hom.id R ℒ` is a central extension. -/
theorem isCentralExtension_id {R L : Type*} [CommRing R] [AddCommGroup L] [_root_.Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] :
    IsCentralExtension (Hom.id R ℒ) where
  surjective := Function.surjective_id
  ker_le_center _ hx := by
    rw [Hom.mem_kerSubmodule_iff, Hom.id_apply] at hx; rw [hx]; exact zero_mem _

section CentralExtensionProps
variable {R E L : Type*} [CommRing R] [AddCommGroup E] [_root_.Module R E]
  [AddCommGroup L] [_root_.Module R L]
variable {ℰ : ZMod 2 → Submodule R E} {ℒ : ZMod 2 → Submodule R L}
variable [DirectSum.Decomposition ℰ] [DirectSum.Decomposition ℒ]
variable [LieSuperalgebra R ℰ] [LieSuperalgebra R ℒ]

/-- For a central extension `p : Hom R ℰ ℒ`, the image `(centerSubmodule ℰ).map p.toLinearMap`
is a graded ideal of `(L, ℒ)`. -/
theorem IsCentralExtension.isGradedIdeal_map_center {p : Hom R ℰ ℒ} (hp : IsCentralExtension p) :
    IsGradedIdeal ℒ ((centerSubmodule ℰ).map p.toLinearMap) :=
  (isGradedIdeal_iff ℒ).mpr ⟨by
    rintro i _ ⟨z, hz, rfl⟩
    exact ⟨proj ℰ i z, isGradedSubmodule_centerSubmodule ℰ i z hz, (p.proj_map i z).symm⟩, by
    rintro _ ⟨z, hz, rfl⟩ y
    rcases hp.surjective y with ⟨e, rfl⟩
    rw [Hom.toLinearMap_apply, ← p.map_bracket, (mem_centerSubmodule_iff ℰ).mp hz e, map_zero]
    exact zero_mem _⟩

/-- For a central extension `p : Hom R ℰ ℒ`, `p z ∈ p(Z(E))` iff `z ∈ Z(E)`. -/
theorem IsCentralExtension.mem_map_center_iff {p : Hom R ℰ ℒ} (hp : IsCentralExtension p) {z : E} :
    p z ∈ (centerSubmodule ℰ).map p.toLinearMap ↔ z ∈ centerSubmodule ℰ := by
  refine ⟨?_, fun hz ↦ ⟨z, hz, rfl⟩⟩
  rintro ⟨c, hc, hcz⟩
  rw [Hom.toLinearMap_apply] at hcz
  have hdiff : z - c ∈ p.kerSubmodule := by
    rw [Hom.mem_kerSubmodule_iff, map_sub, hcz, sub_self]
  simpa only [sub_add_cancel] using add_mem (hp.ker_le_center hdiff) hc

/-- For any central extension `p : Hom R ℰ ℒ`, `E ⧸ Z(E)` is equivalent to `L ⧸ p(Z(E))`. -/
noncomputable def IsCentralExtension.quotientCenterEquiv {p : Hom R ℰ ℒ}
    (hp : IsCentralExtension p) :
    let _ := decompositionQuotientGrading ℰ (isGradedIdeal_centerSubmodule ℰ).isGradedSubmodule
    let _ := quotientLieSuperalgebra ℰ (isGradedIdeal_centerSubmodule ℰ)
    let _ := decompositionQuotientGrading ℒ hp.isGradedIdeal_map_center.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hp.isGradedIdeal_map_center
    Equiv R (quotientGrading ℰ (centerSubmodule ℰ))
      (quotientGrading ℒ ((centerSubmodule ℰ).map p.toLinearMap)) := by
  let _ := decompositionQuotientGrading ℰ (isGradedIdeal_centerSubmodule ℰ).isGradedSubmodule
  let _ := quotientLieSuperalgebra ℰ (isGradedIdeal_centerSubmodule ℰ)
  let _ := decompositionQuotientGrading ℒ hp.isGradedIdeal_map_center.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ hp.isGradedIdeal_map_center
  let q := (mkQ ℒ hp.isGradedIdeal_map_center).comp p
  have hker : q.kerSubmodule = centerSubmodule ℰ := by
    ext z
    rw [Hom.mem_kerSubmodule_iff, Hom.comp_apply, mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, hp.mem_map_center_iff]
  refine Equiv.ofBijective (quotientLift (isGradedIdeal_centerSubmodule ℰ) q (by rw [hker]))
    ⟨fun u₁ u₂ ↦ Submodule.Quotient.induction_on (centerSubmodule ℰ) u₁ fun x₁ ↦
      Submodule.Quotient.induction_on (centerSubmodule ℰ) u₂ fun x₂ h ↦
        (Submodule.Quotient.eq (centerSubmodule ℰ)).mpr <| by
          rw [← hker, Hom.mem_kerSubmodule_iff, map_sub, sub_eq_zero]; exact h,
     fun v ↦ ?_⟩
  rcases mkQ_surjective ℒ hp.isGradedIdeal_map_center v with ⟨l, rfl⟩
  rcases hp.surjective l with ⟨x, rfl⟩
  exact ⟨Submodule.Quotient.mk x, rfl⟩

end CentralExtensionProps

section CapabilityAndEpicenter
universe u
variable {R : Type*} [CommRing R]

/-- A Lie superalgebra `(L, ℒ)` over `R` is capable (in universe `u`) if there exists a Lie
superalgebra `(H, ℋ)` in `Type u` such that `(L, ℒ)` is equivalent to `H ⧸ Z(H)`. -/
def IsCapable {L : Type*} [AddCommGroup L] [_root_.Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] : Prop :=
  ∃ (H : Type u) (_ : AddCommGroup H) (_ : _root_.Module R H)
    (ℋ : ZMod 2 → Submodule R H) (_ : DirectSum.Decomposition ℋ) (_ : LieSuperalgebra R ℋ),
    Nonempty (
      let _ := decompositionQuotientGrading ℋ (isGradedIdeal_centerSubmodule ℋ).isGradedSubmodule
      let _ := quotientLieSuperalgebra ℋ (isGradedIdeal_centerSubmodule ℋ)
      Equiv R ℒ (quotientGrading ℋ (centerSubmodule ℋ)))

/-- Definitional unfolding of `IsCapable.{u} ℒ`. -/
theorem isCapable_def {L : Type*} [AddCommGroup L] [_root_.Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] :
    IsCapable.{u} ℒ =
      ∃ (H : Type u) (_ : AddCommGroup H) (_ : _root_.Module R H)
        (ℋ : ZMod 2 → Submodule R H) (_ : DirectSum.Decomposition ℋ) (_ : LieSuperalgebra R ℋ),
        Nonempty (
          let _ := decompositionQuotientGrading ℋ
            (isGradedIdeal_centerSubmodule ℋ).isGradedSubmodule
          let _ := quotientLieSuperalgebra ℋ (isGradedIdeal_centerSubmodule ℋ)
          Equiv R ℒ (quotientGrading ℋ (centerSubmodule ℋ))) := by rfl

/-- Capability is preserved under Lie superalgebra equivalences. -/
theorem IsCapable.of_equiv {L₁ L₂ : Type*} [AddCommGroup L₁] [_root_.Module R L₁]
    [AddCommGroup L₂] [_root_.Module R L₂]
    {ℒ₁ : ZMod 2 → Submodule R L₁} {ℒ₂ : ZMod 2 → Submodule R L₂}
    [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [LieSuperalgebra R ℒ₁] [LieSuperalgebra R ℒ₂]
    (e : Equiv R ℒ₁ ℒ₂) (h : IsCapable.{u} ℒ₁) : IsCapable.{u} ℒ₂ := by
  rcases h with ⟨H, _, _, ℋ, _, _, ⟨e₁⟩⟩
  refine ⟨H, inferInstance, inferInstance, ℋ, inferInstance, inferInstance, ?_⟩
  let _ := decompositionQuotientGrading ℋ (isGradedIdeal_centerSubmodule ℋ).isGradedSubmodule
  let _ := quotientLieSuperalgebra ℋ (isGradedIdeal_centerSubmodule ℋ)
  exact ⟨e.symm.trans e₁⟩

/-- Equivalent Lie superalgebras have equivalent capability. -/
theorem Equiv.isCapable_iff {L₁ L₂ : Type*} [AddCommGroup L₁] [_root_.Module R L₁]
    [AddCommGroup L₂] [_root_.Module R L₂]
    {ℒ₁ : ZMod 2 → Submodule R L₁} {ℒ₂ : ZMod 2 → Submodule R L₂}
    [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [LieSuperalgebra R ℒ₁] [LieSuperalgebra R ℒ₂]
    (e : Equiv R ℒ₁ ℒ₂) : IsCapable.{u} ℒ₁ ↔ IsCapable.{u} ℒ₂ :=
  ⟨IsCapable.of_equiv e, IsCapable.of_equiv e.symm⟩

/-- If `p : Hom R ℰ ℒ` is a central extension in `Type u` with `p(Z(E)) = ⊥`, then `(L, ℒ)` is
capable in universe `u`. -/
theorem IsCapable.of_isCentralExtension_center_eq_bot {E : Type u} {L : Type*}
    [AddCommGroup E] [_root_.Module R E] [AddCommGroup L] [_root_.Module R L]
    {ℰ : ZMod 2 → Submodule R E} {ℒ : ZMod 2 → Submodule R L}
    [DirectSum.Decomposition ℰ] [DirectSum.Decomposition ℒ]
    [LieSuperalgebra R ℰ] [LieSuperalgebra R ℒ]
    {p : Hom R ℰ ℒ} (hp : IsCentralExtension p)
    (hbot : (centerSubmodule ℰ).map p.toLinearMap = ⊥) : IsCapable.{u} ℒ := by
  let _ := decompositionQuotientGrading ℰ (isGradedIdeal_centerSubmodule ℰ).isGradedSubmodule
  let _ := quotientLieSuperalgebra ℰ (isGradedIdeal_centerSubmodule ℰ)
  let _ := decompositionQuotientGrading ℒ hp.isGradedIdeal_map_center.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ hp.isGradedIdeal_map_center
  let eBot : Equiv R ℒ (quotientGrading ℒ ((centerSubmodule ℰ).map p.toLinearMap)) :=
    Equiv.ofHom (mkQ ℒ hp.isGradedIdeal_map_center)
      (quotientLift hp.isGradedIdeal_map_center (Hom.id R ℒ) (by rw [hbot]; exact bot_le))
      (fun _ ↦ rfl)
      (fun q ↦ Submodule.Quotient.induction_on
        ((centerSubmodule ℰ).map p.toLinearMap) q fun _ ↦ rfl)
  refine ⟨E, inferInstance, inferInstance, ℰ, inferInstance, inferInstance, ?_⟩
  let _ := decompositionQuotientGrading ℰ (isGradedIdeal_centerSubmodule ℰ).isGradedSubmodule
  let _ := quotientLieSuperalgebra ℰ (isGradedIdeal_centerSubmodule ℰ)
  exact ⟨eBot.trans hp.quotientCenterEquiv.symm⟩

/-- The **epicenter** `Z^*(L)` of a Lie superalgebra `(L, ℒ)` (`L : Type u`): the intersection
of `p(Z(E))` over all central extensions `p : Hom R ℰ ℒ` in `Type u`. -/
def epicenter {L : Type u} [AddCommGroup L] [_root_.Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] :
    Submodule R L :=
  ⨅ (E : Type u) (_ : AddCommGroup E) (_ : _root_.Module R E)
    (ℰ : ZMod 2 → Submodule R E) (_ : DirectSum.Decomposition ℰ) (_ : LieSuperalgebra R ℰ)
    (p : Hom R ℰ ℒ) (_ : IsCentralExtension p),
    (centerSubmodule ℰ).map p.toLinearMap

/-- Definitional unfolding of `epicenter.{u} ℒ`. -/
theorem epicenter_def {L : Type u} [AddCommGroup L] [_root_.Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] :
    epicenter.{u} ℒ =
      ⨅ (E : Type u) (_ : AddCommGroup E) (_ : _root_.Module R E)
        (ℰ : ZMod 2 → Submodule R E) (_ : DirectSum.Decomposition ℰ) (_ : LieSuperalgebra R ℰ)
        (p : Hom R ℰ ℒ) (_ : IsCentralExtension p),
        (centerSubmodule ℰ).map p.toLinearMap := by rfl

/-- Membership characterization of `epicenter.{u} ℒ`. -/
theorem mem_epicenter_iff {L : Type u} [AddCommGroup L] [_root_.Module R L]
    {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] {x : L} :
    x ∈ epicenter.{u} ℒ ↔
      ∀ (E : Type u) [AddCommGroup E] [_root_.Module R E]
        (ℰ : ZMod 2 → Submodule R E) [DirectSum.Decomposition ℰ] [LieSuperalgebra R ℰ]
        (p : Hom R ℰ ℒ), IsCentralExtension p → x ∈ (centerSubmodule ℰ).map p.toLinearMap := by
  simp only [epicenter_def, Submodule.mem_iInf]

/-- For every central extension `p : Hom R ℰ ℒ` in `Type u`, `epicenter.{u} ℒ ≤ p(Z(E))`. -/
theorem epicenter_le_map_center {E L : Type u} [AddCommGroup E] [_root_.Module R E]
    [AddCommGroup L] [_root_.Module R L]
    {ℰ : ZMod 2 → Submodule R E} {ℒ : ZMod 2 → Submodule R L}
    [DirectSum.Decomposition ℰ] [DirectSum.Decomposition ℒ]
    [LieSuperalgebra R ℰ] [LieSuperalgebra R ℒ]
    {p : Hom R ℰ ℒ} (hp : IsCentralExtension p) :
    epicenter.{u} ℒ ≤ (centerSubmodule ℰ).map p.toLinearMap :=
  fun _ hx ↦ mem_epicenter_iff.mp hx E ℰ p hp

/-- The epicenter `Z^*(L)` is contained in the center `Z(L)`. -/
theorem epicenter_le_centerSubmodule {L : Type u} [AddCommGroup L] [_root_.Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] :
    epicenter.{u} ℒ ≤ centerSubmodule ℒ := by
  have h := epicenter_le_map_center (isCentralExtension_id ℒ)
  simpa only [Hom.toLinearMap_id, Submodule.map_id] using h

/-- The epicenter `Z^*(L)` is a graded ideal of `(L, ℒ)`. -/
theorem isGradedIdeal_epicenter {L : Type u} [AddCommGroup L] [_root_.Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] :
    IsGradedIdeal ℒ (epicenter.{u} ℒ) :=
  isGradedIdeal_iInf ℒ fun _ ↦ isGradedIdeal_iInf ℒ fun _ ↦ isGradedIdeal_iInf ℒ fun _ ↦
    isGradedIdeal_iInf ℒ fun _ ↦ isGradedIdeal_iInf ℒ fun _ ↦ isGradedIdeal_iInf ℒ fun _ ↦
      isGradedIdeal_iInf ℒ fun _ ↦ isGradedIdeal_iInf ℒ fun hp ↦ hp.isGradedIdeal_map_center

private def piGrading {ι : Type*} {E : ι → Type*}
    [∀ i, AddCommMonoid (E i)] [∀ i, _root_.Module R (E i)]
    (ℰ : ∀ i, ZMod 2 → Submodule R (E i)) (d : ZMod 2) : Submodule R (∀ i, E i) where
  carrier := {f | ∀ i, f i ∈ ℰ i d}
  zero_mem' _ := zero_mem _
  add_mem' hf hg i := add_mem (hf i) (hg i)
  smul_mem' r _ hf i := Submodule.smul_mem _ r (hf i)

@[instance_reducible] private def decompositionPiGrading {ι : Type*} {E : ι → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, _root_.Module R (E i)]
    (ℰ : ∀ i, ZMod 2 → Submodule R (E i)) [∀ i, DirectSum.Decomposition (ℰ i)] :
    DirectSum.Decomposition (piGrading ℰ) :=
  let p (d : ZMod 2) : (∀ i, E i) →ₗ[R] ↥(piGrading ℰ d) :=
    { toFun := fun f ↦ ⟨fun i ↦ proj (ℰ i) d (f i), fun i ↦ proj_mem (ℰ i) d (f i)⟩
      map_add' := fun _ _ ↦ Subtype.ext (funext fun i ↦ map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (funext fun i ↦ map_smul _ _ _) }
  DirectSum.Decomposition.ofLinearMap (piGrading ℰ)
    ((DirectSum.lof R (ZMod 2) (fun d ↦ ↥(piGrading ℰ d)) 0).comp (p 0) +
      (DirectSum.lof R (ZMod 2) (fun d ↦ ↥(piGrading ℰ d)) 1).comp (p 1))
    (LinearMap.ext fun f ↦ funext fun i ↦ by
      simp only [p, LinearMap.comp_apply, LinearMap.add_apply, map_add,
        DirectSum.coeLinearMap_lof, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
      exact proj_zero_add_proj_one (ℰ i) (f i))
    (DirectSum.linearMap_ext R fun d ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one d with rfl | rfl
      · have h0 : p 0 y.val = y :=
          Subtype.ext (funext fun i ↦ proj_of_mem_same (ℰ i) (y.property i))
        have h1 : p 1 y.val = 0 :=
          Subtype.ext (funext fun i ↦ proj_of_mem_ne (ℰ i) (y.property i) (by decide))
        rw [h0, h1, map_zero, add_zero]
      · have h0 : p 0 y.val = 0 :=
          Subtype.ext (funext fun i ↦ proj_of_mem_ne (ℰ i) (y.property i) (by decide))
        have h1 : p 1 y.val = y :=
            Subtype.ext (funext fun i ↦ proj_of_mem_same (ℰ i) (y.property i))
        rw [h0, h1, map_zero, zero_add])

@[instance_reducible] private def piLieSuperalgebra {ι : Type*} {E : ι → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, _root_.Module R (E i)]
    (ℰ : ∀ i, ZMod 2 → Submodule R (E i)) [∀ i, DirectSum.Decomposition (ℰ i)]
    [∀ i, LieSuperalgebra R (ℰ i)] :
    let _ := decompositionPiGrading ℰ
    LieSuperalgebra R (piGrading ℰ) :=
  let _ := decompositionPiGrading ℰ
  { bracket := LinearMap.mk₂ R (fun f g i ↦ bracket (ℰ i) (f i) (g i))
      (fun _ _ _ ↦ funext fun i ↦ by simp) (fun _ _ _ ↦ funext fun i ↦ by simp)
      (fun _ _ _ ↦ funext fun i ↦ by simp) (fun _ _ _ ↦ funext fun i ↦ by simp)
    bracket_mem_grading := fun {_ _ _ _} hf hg i ↦ bracket_mem_grading (hf i) (hg i)
    bracket_skew := fun {_ _ _ _} hf hg ↦ funext fun i ↦ bracket_skew (hf i) (hg i)
    bracket_jacobi := fun {_ _ _ _} z hf hg ↦ funext fun i ↦
      bracket_jacobi (z i) (hf i) (hg i) }

private structure CentralExtObj (L : Type u) [AddCommGroup L] [_root_.Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] where
  carrier : Type u
  addCommGroup : AddCommGroup carrier
  module : _root_.Module R carrier
  grading : ZMod 2 → Submodule R carrier
  decomposition : DirectSum.Decomposition grading
  lieSuperalgebra : LieSuperalgebra R grading
  proj : Hom R grading ℒ
  isCentral : IsCentralExtension proj

/-- **Quotient Capability Necessity**: if `I` is a graded ideal of `(L, ℒ)` (`L : Type u`)
such that `L ⧸ I` is capable in universe `u`, then `epicenter.{u} ℒ ≤ I`. -/
theorem epicenter_le_of_isCapable_quotient {L : Type u} [AddCommGroup L] [_root_.Module R L]
    {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {I : Submodule R L} (hI : IsGradedIdeal ℒ I)
    (hcap :
      let _ := decompositionQuotientGrading ℒ hI.isGradedSubmodule
      let _ := quotientLieSuperalgebra ℒ hI
      IsCapable.{u} (quotientGrading ℒ I)) :
    epicenter.{u} ℒ ≤ I := by
  let _ := decompositionQuotientGrading ℒ hI.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ hI
  rcases hcap with ⟨H, _, _, ℋ, _, _, ⟨e⟩⟩
  let _ := decompositionQuotientGrading ℋ (isGradedIdeal_centerSubmodule ℋ).isGradedSubmodule
  let _ := quotientLieSuperalgebra ℋ (isGradedIdeal_centerSubmodule ℋ)
  let _ := decompositionDirectProdGrading ℒ ℋ
  let _ := prod ℒ ℋ
  let f₁ : Hom R (TauCeti.Graded.prod ℒ ℋ) (quotientGrading ℋ (centerSubmodule ℋ)) :=
    (e.toHom.comp (mkQ ℒ hI)).comp (fst ℒ ℋ)
  let f₂ : Hom R (TauCeti.Graded.prod ℒ ℋ) (quotientGrading ℋ (centerSubmodule ℋ)) :=
    (mkQ ℋ (isGradedIdeal_centerSubmodule ℋ)).comp (snd ℒ ℋ)
  let P : Submodule R (L × H) := f₁.toLinearMap.eqLocus f₂.toLinearMap
  have hP_graded : IsGradedSubmodule (TauCeti.Graded.prod ℒ ℋ) P := fun i x hx ↦ by
    change f₁ (proj (TauCeti.Graded.prod ℒ ℋ) i x) = f₂ (proj (TauCeti.Graded.prod ℒ ℋ) i x)
    rw [← f₁.proj_map i x, ← f₂.proj_map i x, show f₁ x = f₂ x from hx]
  have hP_br : ∀ x ∈ P, ∀ y ∈ P, (prod ℒ ℋ).bracket x y ∈ P := fun x hx y hy ↦ by
    change f₁ ((prod ℒ ℋ).bracket x y) = f₂ ((prod ℒ ℋ).bracket x y)
    rw [f₁.map_bracket, f₂.map_bracket, show f₁ x = f₂ x from hx, show f₁ y = f₂ y from hy]
  let _ := decompositionSubGrading (TauCeti.Graded.prod ℒ ℋ) hP_graded
  let _ := subalgebra (TauCeti.Graded.prod ℒ ℋ) hP_graded hP_br
  let p₁ : Hom R (subGrading (TauCeti.Graded.prod ℒ ℋ) P) ℒ :=
    { toLinearMap := (fst ℒ ℋ).toLinearMap.comp P.subtype
      map_mem' := LieSuperalgebra.map_mem_of_add_zero fun _ _ hx ↦ by
        rw [add_zero]; exact (TauCeti.Graded.mem_prod.mp hx).1
      map_bracket' := fun _ _ ↦ rfl }
  have hp₁ : IsCentralExtension p₁ := by
    refine ⟨fun l ↦ ?_, fun z hz ↦ ?_⟩
    · rcases mkQ_surjective ℋ (isGradedIdeal_centerSubmodule ℋ) (e (mkQ ℒ hI l)) with ⟨h, hh⟩
      exact ⟨⟨(l, h), hh.symm⟩, rfl⟩
    · have hz1 : z.val.1 = 0 := hz
      have hqh : mkQ ℋ (isGradedIdeal_centerSubmodule ℋ) z.val.2 = 0 := by
        have hzP : e.toHom (mkQ ℒ hI z.val.1) =
            mkQ ℋ (isGradedIdeal_centerSubmodule ℋ) z.val.2 := z.property
        rw [hz1, map_zero, map_zero] at hzP; exact hzP.symm
      have hz2 : z.val.2 ∈ centerSubmodule ℋ := by
        rw [mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hqh; exact hqh
      refine (mem_centerSubmodule_iff _).mpr fun w ↦ Subtype.ext (Prod.ext ?_ ?_)
      · change bracket ℒ z.val.1 w.val.1 = 0; rw [hz1, map_zero, LinearMap.zero_apply]
      · exact (mem_centerSubmodule_iff ℋ).mp hz2 w.val.2
  refine (epicenter_le_map_center hp₁).trans ?_
  rintro _ ⟨z, hz, rfl⟩
  have hz2 : z.val.2 ∈ centerSubmodule ℋ := (mem_centerSubmodule_iff ℋ).mpr fun h ↦ by
    rcases mkQ_surjective ℒ hI (e.symm (mkQ ℋ (isGradedIdeal_centerSubmodule ℋ) h)) with ⟨l, hl⟩
    have hmem : (l, h) ∈ P := by
      change e (mkQ ℒ hI l) = mkQ ℋ (isGradedIdeal_centerSubmodule ℋ) h
      rw [hl, e.apply_symm_apply]
    exact congrArg (fun u : ↥P ↦ u.val.2) ((mem_centerSubmodule_iff _).mp hz ⟨(l, h), hmem⟩)
  have hqh : mkQ ℋ (isGradedIdeal_centerSubmodule ℋ) z.val.2 = 0 := by
    rw [mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hz2
  have hql : mkQ ℒ hI z.val.1 = 0 := e.injective <| by
    have hzP : e (mkQ ℒ hI z.val.1) = mkQ ℋ (isGradedIdeal_centerSubmodule ℋ) z.val.2 := z.property
    rw [hzP, hqh, map_zero]
  rw [mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hql
  exact hql

/-- **Quotient Capability Sufficiency**: for every Lie superalgebra `(L, ℒ)` (`L : Type u`),
the quotient `L ⧸ epicenter.{u} ℒ` is capable in universe `u`. -/
theorem isCapable_quotient_epicenter {L : Type u} [AddCommGroup L] [_root_.Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] :
    let _ := decompositionQuotientGrading ℒ (isGradedIdeal_epicenter ℒ).isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ (isGradedIdeal_epicenter ℒ)
    IsCapable.{u} (quotientGrading ℒ (epicenter.{u} ℒ)) := by
  classical
  let _ := decompositionQuotientGrading ℒ (isGradedIdeal_epicenter ℒ).isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ (isGradedIdeal_epicenter ℒ)
  let ι : Type u := Unit ⊕ {x : L // x ∉ epicenter.{u} ℒ}
  have hex : ∀ i : ι, ∃ obj : CentralExtObj.{u} L ℒ,
      ∀ x (hx : x ∉ epicenter.{u} ℒ), i = Sum.inr ⟨x, hx⟩ →
        let _ := obj.addCommGroup; let _ := obj.module
        let _ := obj.decomposition; let _ := obj.lieSuperalgebra
        x ∉ (centerSubmodule obj.grading).map obj.proj.toLinearMap := by
    rintro (_ | ⟨x, hx⟩)
    · exact ⟨⟨L, inferInstance, inferInstance, ℒ, inferInstance, inferInstance,
        Hom.id R ℒ, isCentralExtension_id ℒ⟩, fun _ _ h ↦ by cases h⟩
    · have hnot : ¬ ∀ (E : Type u) [AddCommGroup E] [_root_.Module R E]
          (ℰ : ZMod 2 → Submodule R E) [DirectSum.Decomposition ℰ] [LieSuperalgebra R ℰ]
          (p : Hom R ℰ ℒ), IsCentralExtension p →
            x ∈ (centerSubmodule ℰ).map p.toLinearMap := by
        rwa [mem_epicenter_iff] at hx
      push Not at hnot
      rcases hnot with ⟨E, _, _, ℰ, _, _, p, hp, hxE⟩
      exact ⟨⟨E, inferInstance, inferInstance, ℰ, inferInstance, inferInstance, p, hp⟩,
        fun y _ hy ↦ by cases hy; exact hxE⟩
  choose obj hobj using hex
  let E_fam (i : ι) : Type u := (obj i).carrier
  let (i : ι) : AddCommGroup (E_fam i) := (obj i).addCommGroup
  let (i : ι) : _root_.Module R (E_fam i) := (obj i).module
  let ℰ_fam (i : ι) : ZMod 2 → Submodule R (E_fam i) := (obj i).grading
  let (i : ι) : DirectSum.Decomposition (ℰ_fam i) := (obj i).decomposition
  let (i : ι) : LieSuperalgebra R (ℰ_fam i) := (obj i).lieSuperalgebra
  let _ := decompositionPiGrading ℰ_fam
  let _ := piLieSuperalgebra ℰ_fam
  have hproj_pi : ∀ (d : ZMod 2) (f : ∀ i, E_fam i) (i : ι),
      proj (piGrading ℰ_fam) d f i = proj (ℰ_fam i) d (f i) := by
    intro d f i
    have hsum : proj (piGrading ℰ_fam) 0 f i + proj (piGrading ℰ_fam) 1 f i =
        proj (ℰ_fam i) 0 (f i) + proj (ℰ_fam i) 1 (f i) := by
      change (proj (piGrading ℰ_fam) 0 f + proj (piGrading ℰ_fam) 1 f) i = _
      rw [proj_zero_add_proj_one, proj_zero_add_proj_one]
    have h0 : proj (piGrading ℰ_fam) 0 f i ∈ ℰ_fam i 0 := (proj_mem (piGrading ℰ_fam) 0 f) i
    have h1 : proj (piGrading ℰ_fam) 1 f i ∈ ℰ_fam i 1 := (proj_mem (piGrading ℰ_fam) 1 f) i
    have hcongr := congrArg (proj (ℰ_fam i) d) hsum
    rw [map_add, map_add] at hcongr
    rcases eq_zero_or_eq_one d with rfl | rfl
    · rw [proj_of_mem_same _ h0, proj_of_mem_ne _ h1 (by decide), add_zero,
        proj_proj_self, proj_proj_of_ne _ (by decide), add_zero] at hcongr
      exact hcongr
    · rw [proj_of_mem_ne _ h0 (by decide), proj_of_mem_same _ h1, zero_add,
        proj_proj_of_ne _ (by decide), proj_proj_self, zero_add] at hcongr
      exact hcongr
  let H : Submodule R (∀ i : ι, E_fam i) :=
    { carrier := {f | ∀ i j : ι, (obj i).proj (f i) = (obj j).proj (f j)}
      zero_mem' := fun _ _ ↦ by simp
      add_mem' := fun hf hg i j ↦ by simp [hf i j, hg i j]
      smul_mem' := fun r _ hf i j ↦ by simp [hf i j] }
  have hH_graded : IsGradedSubmodule (piGrading ℰ_fam) H := fun d f hf i j ↦ by
    rw [hproj_pi, hproj_pi, ← (obj i).proj.proj_map d (f i), ← (obj j).proj.proj_map d (f j),
      hf i j]
  have hH_br : ∀ f ∈ H, ∀ g ∈ H, (piLieSuperalgebra ℰ_fam).bracket f g ∈ H :=
    fun f hf g hg i j ↦ by
      change (obj i).proj (bracket (ℰ_fam i) (f i) (g i)) =
        (obj j).proj (bracket (ℰ_fam j) (f j) (g j))
      rw [(obj i).proj.map_bracket, (obj j).proj.map_bracket, hf i j, hg i j]
  let _ := decompositionSubGrading (piGrading ℰ_fam) hH_graded
  let _ := subalgebra (piGrading ℰ_fam) hH_graded hH_br
  let π : Hom R (subGrading (piGrading ℰ_fam) H) ℒ :=
    { toLinearMap :=
        { toFun := fun f ↦ (obj (Sum.inl ())).proj (f.val (Sum.inl ()))
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
      map_mem' := LieSuperalgebra.map_mem_of_add_zero fun _ _ hf ↦ by
        rw [add_zero]; exact (obj (Sum.inl ())).proj.map_mem_grading (hf (Sum.inl ()))
      map_bracket' := fun _ _ ↦ (obj (Sum.inl ())).proj.map_bracket _ _ }
  have hπ_eq : ∀ (f : ↥H) (i : ι), π f = (obj i).proj (f.val i) :=
      fun f i ↦ f.property (Sum.inl ()) i
  have hπ_surj : Function.Surjective π := fun l ↦ by
    have hpre : ∀ i : ι, ∃ e : E_fam i, (obj i).proj e = l := fun i ↦ (obj i).isCentral.surjective l
    choose e he using hpre
    exact ⟨⟨e, fun i j ↦ (he i).trans (he j).symm⟩, he (Sum.inl ())⟩
  have hπ_ker : π.kerSubmodule ≤ centerSubmodule (subGrading (piGrading ℰ_fam) H) := by
    intro f hf
    rw [Hom.mem_kerSubmodule_iff] at hf
    refine (mem_centerSubmodule_iff _).mpr fun g ↦ Subtype.ext (funext fun i ↦ ?_)
    have hfi : f.val i ∈ (obj i).proj.kerSubmodule := by
      rw [Hom.mem_kerSubmodule_iff, ← hπ_eq f i]; exact hf
    exact (mem_centerSubmodule_iff (ℰ_fam i)).mp ((obj i).isCentral.ker_le_center hfi) (g.val i)
  have hπ_central : IsCentralExtension π := ⟨hπ_surj, hπ_ker⟩
  have hcenter_eq :
      (centerSubmodule (subGrading (piGrading ℰ_fam) H)).map π.toLinearMap = epicenter.{u} ℒ := by
    refine le_antisymm ?_ (epicenter_le_map_center hπ_central)
    rintro _ ⟨f, hf, rfl⟩
    by_contra hl
    have hmem_z : f.val (Sum.inr ⟨π f, hl⟩) ∈ centerSubmodule (ℰ_fam (Sum.inr ⟨π f, hl⟩)) := by
      refine (mem_centerSubmodule_iff _).mpr fun y ↦ ?_
      have hy : ∀ j : ι, ∃ e : E_fam j, (obj j).proj e = (obj (Sum.inr ⟨π f, hl⟩)).proj y :=
        fun j ↦ (obj j).isCentral.surjective _
      choose g hg using hy
      let g' : ∀ j : ι, E_fam j := fun j ↦
        if hj : j = Sum.inr ⟨π f, hl⟩ then hj ▸ y else g j
      have hg'_mem : g' ∈ H := fun i j ↦ by
        have hgi : (obj i).proj (g' i) = (obj (Sum.inr ⟨π f, hl⟩)).proj y := by
          dsimp only [g']; split_ifs with h1; · cases h1; rfl
          · exact hg i
        have hgj : (obj j).proj (g' j) = (obj (Sum.inr ⟨π f, hl⟩)).proj y := by
          dsimp only [g']; split_ifs with h2; · cases h2; rfl
          · exact hg j
        exact hgi.trans hgj.symm
      have hbr0 : (subalgebra (piGrading ℰ_fam) hH_graded hH_br).bracket f ⟨g', hg'_mem⟩ = 0 :=
        (mem_centerSubmodule_iff _).mp hf ⟨g', hg'_mem⟩
      have hcoord := congrFun (congrArg Subtype.val hbr0) (Sum.inr ⟨π f, hl⟩)
      have hg'_at : g' (Sum.inr ⟨π f, hl⟩) = y := by simp [g']
      change bracket (ℰ_fam (Sum.inr ⟨π f, hl⟩)) (f.val (Sum.inr ⟨π f, hl⟩))
        (g' (Sum.inr ⟨π f, hl⟩)) = 0 at hcoord
      rwa [hg'_at] at hcoord
    exact hobj (Sum.inr ⟨π f, hl⟩) (π f) hl rfl
      ⟨f.val (Sum.inr ⟨π f, hl⟩), hmem_z, (hπ_eq f (Sum.inr ⟨π f, hl⟩)).symm⟩
  let _ := decompositionQuotientGrading (subGrading (piGrading ℰ_fam) H)
    (isGradedIdeal_centerSubmodule _).isGradedSubmodule
  let _ := quotientLieSuperalgebra (subGrading (piGrading ℰ_fam) H)
    (isGradedIdeal_centerSubmodule _)
  let _ := decompositionQuotientGrading ℒ hπ_central.isGradedIdeal_map_center.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ hπ_central.isGradedIdeal_map_center
  let eShift : Equiv R (quotientGrading ℒ ((centerSubmodule (subGrading (piGrading ℰ_fam) H)).map
      π.toLinearMap)) (quotientGrading ℒ (epicenter.{u} ℒ)) :=
    Equiv.ofHom
      (quotientLift hπ_central.isGradedIdeal_map_center
        (mkQ ℒ (isGradedIdeal_epicenter ℒ)) (by rw [hcenter_eq, kerSubmodule_mkQ]))
      (quotientLift (isGradedIdeal_epicenter ℒ)
        (mkQ ℒ hπ_central.isGradedIdeal_map_center) (by rw [← hcenter_eq, kerSubmodule_mkQ]))
      (fun q ↦ Submodule.Quotient.induction_on _ q fun _ ↦ rfl)
      (fun q ↦ Submodule.Quotient.induction_on _ q fun _ ↦ rfl)
  refine ⟨↥H, inferInstance, inferInstance, subGrading (piGrading ℰ_fam) H,
    inferInstance, inferInstance, ?_⟩
  let _ := decompositionQuotientGrading (subGrading (piGrading ℰ_fam) H)
    (isGradedIdeal_centerSubmodule _).isGradedSubmodule
  let _ := quotientLieSuperalgebra (subGrading (piGrading ℰ_fam) H)
    (isGradedIdeal_centerSubmodule _)
  exact ⟨(hπ_central.quotientCenterEquiv.trans eShift).symm⟩

/-- **Least Capable-Quotient Characterization**: `epicenter.{u} ℒ` is the least graded ideal `I`
of `(L, ℒ)` whose quotient `L ⧸ I` is capable in universe `u`. -/
theorem isLeast_isCapable_quotient {L : Type u} [AddCommGroup L] [_root_.Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] :
    IsLeast {I : Submodule R L | ∃ hI : IsGradedIdeal ℒ I,
      let _ := decompositionQuotientGrading ℒ hI.isGradedSubmodule
      let _ := quotientLieSuperalgebra ℒ hI
      IsCapable.{u} (quotientGrading ℒ I)} (epicenter.{u} ℒ) :=
  ⟨⟨isGradedIdeal_epicenter ℒ, isCapable_quotient_epicenter ℒ⟩,
   fun _ ⟨hI, hcap⟩ ↦ epicenter_le_of_isCapable_quotient hI hcap⟩

/-- The epicenter `Z^*(L)` equals the intersection of all graded ideals `I` of `(L, ℒ)` whose
quotient `L ⧸ I` is capable in universe `u`. -/
theorem epicenter_eq_sInf_isCapable_quotient {L : Type u} [AddCommGroup L] [_root_.Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] :
    epicenter.{u} ℒ =
      sInf {I : Submodule R L | ∃ hI : IsGradedIdeal ℒ I,
        let _ := decompositionQuotientGrading ℒ hI.isGradedSubmodule
        let _ := quotientLieSuperalgebra ℒ hI
        IsCapable.{u} (quotientGrading ℒ I)} :=
  le_antisymm
    (le_sInf fun _ ⟨hI, hcap⟩ ↦ epicenter_le_of_isCapable_quotient hI hcap)
    (sInf_le ⟨isGradedIdeal_epicenter ℒ, isCapable_quotient_epicenter ℒ⟩)

/-- **Capability Criterion**: a Lie superalgebra `(L, ℒ)` (`L : Type u`) is capable in universe
`u` if and only if its epicenter `epicenter.{u} ℒ` is trivial. -/
theorem isCapable_iff_epicenter_eq_bot {L : Type u} [AddCommGroup L] [_root_.Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] :
    IsCapable.{u} ℒ ↔ epicenter.{u} ℒ = ⊥ := by
  let _ := decompositionQuotientGrading ℒ (isGradedIdeal_bot ℒ).isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ (isGradedIdeal_bot ℒ)
  let eBot : Equiv R ℒ (quotientGrading ℒ (⊥ : Submodule R L)) :=
    Equiv.ofHom (mkQ ℒ (isGradedIdeal_bot ℒ))
      (quotientLift (isGradedIdeal_bot ℒ) (Hom.id R ℒ) (by simp))
      (fun _ ↦ rfl)
      (fun q ↦ Submodule.Quotient.induction_on (⊥ : Submodule R L) q fun _ ↦ rfl)
  refine ⟨fun hcap ↦ ?_, fun hbot ↦ ?_⟩
  · exact le_bot_iff.mp (epicenter_le_of_isCapable_quotient (isGradedIdeal_bot ℒ)
      ((eBot.isCapable_iff).mp hcap))
  · have hcap_epi := isCapable_quotient_epicenter ℒ
    let _ := decompositionQuotientGrading ℒ (isGradedIdeal_epicenter ℒ).isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ (isGradedIdeal_epicenter ℒ)
    let eEq : Equiv R (quotientGrading ℒ (epicenter.{u} ℒ))
        (quotientGrading ℒ (⊥ : Submodule R L)) :=
      Equiv.ofHom
        (quotientLift (isGradedIdeal_epicenter ℒ) (mkQ ℒ (isGradedIdeal_bot ℒ))
          (by rw [hbot, kerSubmodule_mkQ]))
        (quotientLift (isGradedIdeal_bot ℒ) (mkQ ℒ (isGradedIdeal_epicenter ℒ)) (by simp))
        (fun q ↦ Submodule.Quotient.induction_on (epicenter.{u} ℒ) q fun _ ↦ rfl)
        (fun q ↦ Submodule.Quotient.induction_on (⊥ : Submodule R L) q fun _ ↦ rfl)
    exact (eBot.isCapable_iff).mpr ((eEq.isCapable_iff).mp hcap_epi)

end CapabilityAndEpicenter

end LieSuperalgebra
