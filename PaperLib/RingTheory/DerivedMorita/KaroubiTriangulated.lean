module

public import Mathlib.CategoryTheory.Idempotents.FunctorExtension
public import Mathlib.CategoryTheory.Triangulated.Generators
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import TauCeti.CategoryTheory.Linear.Karoubi

import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Shift.Adjunction
import Mathlib.CategoryTheory.Yoneda

/-!
# Balmer–Schlichting Karoubi Equivalence of Triangulated Categories

We prove two general results on triangulated categories and idempotent completion:

1. **Balmer–Schlichting retract theorem for distinguished triangles**: in any pretriangulated
   category, a retract of a distinguished triangle is distinguished (`distinguished_of_retract`).
2. **Triangulated equivalence from a span of dense fully faithful functors**: given a span of
   fully faithful `R`-linear triangulated functors `F₁ : 𝒯 ⥤ 𝒟₁` and `F₂ : 𝒯 ⥤ 𝒟₂` from a
   pretriangulated category `𝒯` into idempotent-complete `R`-linear triangulated categories
   `𝒟₁, 𝒟₂` with binary biproducts, such that `F₁.obj g` and `F₂.obj g` are classical triangulated
   generators of `𝒟₁` and `𝒟₂`, the Karoubi extensions yield an `R`-linear triangulated
   equivalence `𝒟₁ ≌ 𝒟₂` (`karoubiSpanEquivalence`).

## Main declarations

* `TauCeti.distinguished_of_retract`: a retract of a distinguished triangle is distinguished.
* `TauCeti.retractClosure_isTriangulated`: the retract closure of a triangulated subcategory in an
  idempotent-complete pretriangulated category with binary biproducts is triangulated.
* `TauCeti.karoubiSpanEquivalence`: the `R`-linear triangulated equivalence `𝒟₁ ≌ 𝒟₂` induced by
  a span of fully faithful `R`-linear triangulated functors hitting classical generators.

## References

* Yanbo Li, Zeren Zheng, *Derivations and Hochschild cohomology of zigzag algebras*,
  arXiv:2303.00349 (2023) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Idempotents ZeroObject

namespace TauCeti

/-! ### 1. Retracts of Distinguished Triangles -/

section RetractDistinguished

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Balmer–Schlichting retract theorem for distinguished triangles**: in any pretriangulated
category, a retract of a distinguished triangle is distinguished. -/
theorem distinguished_of_retract {T U : Triangle C} (r : Retract T U) (hU : U ∈ distTriang C) :
    T ∈ distTriang C := by
  obtain ⟨Z, f₂, f₃, hT'⟩ := distinguished_cocone_triangle T.mor₁
  let T' : Triangle C := Triangle.mk T.mor₁ f₂ f₃
  change T' ∈ distTriang C at hT'
  let ψ : T' ⟶ U :=
    completeDistinguishedTriangleMorphism T' U hT' hU r.i.hom₁ r.i.hom₂ r.i.comm₁
  let φ : T' ⟶ T := ψ ≫ r.r
  have hret₁ : r.i.hom₁ ≫ r.r.hom₁ = 𝟙 T.obj₁ := congrArg TriangleMorphism.hom₁ r.retract
  have hret₂ : r.i.hom₂ ≫ r.r.hom₂ = 𝟙 T.obj₂ := congrArg TriangleMorphism.hom₂ r.retract
  have hret₃ : r.i.hom₃ ≫ r.r.hom₃ = 𝟙 T.obj₃ := congrArg TriangleMorphism.hom₃ r.retract
  have h₁ : φ.hom₁ = 𝟙 T.obj₁ := hret₁
  have h₂ : φ.hom₂ = 𝟙 T.obj₂ := hret₂
  have hiso₁ : IsIso φ.hom₁ := by
    rw [h₁]
    exact IsIso.id T.obj₁
  have hiso₂ : IsIso φ.hom₂ := by
    rw [h₂]
    exact IsIso.id T.obj₂
  suffices hiso₃ : IsIso φ.hom₃ by
    have : IsIso φ := Triangle.isIso_of_isIsos φ hiso₁ hiso₂ hiso₃
    exact isomorphic_distinguished _ hT' _ (asIso φ).symm
  refine isIso_of_yoneda_map_bijective φ.hom₃ fun A ↦ ⟨?_, ?_⟩
  · suffices Mono φ.hom₃ by
      intro a₁ a₂ ha
      simpa only [← cancel_mono φ.hom₃] using ha
    rw [Preadditive.mono_iff_cancel_zero]
    intro A f hf
    have hf' : f ≫ T'.mor₃ = 0 := by
      have : IsIso (φ.hom₁⟦(1 : ℤ)⟧') := Functor.map_isIso _ _
      rw [← cancel_mono (φ.hom₁⟦(1 : ℤ)⟧'), zero_comp, Category.assoc, φ.comm₃, reassoc_of% hf,
        zero_comp]
    obtain ⟨g, hg⟩ := T'.coyoneda_exact₃ hT' f hf'
    have hgT : g ≫ T.mor₂ = 0 := by
      have hcomp : g ≫ T'.mor₂ ≫ φ.hom₃ = 0 := by
        rw [← reassoc_of% hg, hf]
      rw [φ.comm₂] at hcomp
      change g ≫ φ.hom₂ ≫ T.mor₂ = 0 at hcomp
      rw [h₂] at hcomp
      have hid : 𝟙 T.obj₂ ≫ T.mor₂ = T.mor₂ := Category.id_comp T.mor₂
      rw [hid] at hcomp
      exact hcomp
    have hgU : (g ≫ r.i.hom₂) ≫ U.mor₂ = 0 := by
      rw [Category.assoc, ← r.i.comm₂, reassoc_of% hgT, zero_comp]
    obtain ⟨α, hα⟩ := U.coyoneda_exact₂ hU (g ≫ r.i.hom₂) hgU
    have hg_fac : g = (α ≫ r.r.hom₁) ≫ T'.mor₁ := by
      change g = (α ≫ r.r.hom₁) ≫ T.mor₁
      calc
        g = g ≫ 𝟙 T.obj₂ := (Category.comp_id g).symm
        _ = g ≫ r.i.hom₂ ≫ r.r.hom₂ := by rw [hret₂]
        _ = (g ≫ r.i.hom₂) ≫ r.r.hom₂ := by rw [Category.assoc]
        _ = (α ≫ U.mor₁) ≫ r.r.hom₂ := by rw [hα]
        _ = α ≫ U.mor₁ ≫ r.r.hom₂ := by rw [Category.assoc]
        _ = α ≫ r.r.hom₁ ≫ T.mor₁ := by rw [r.r.comm₁]
        _ = (α ≫ r.r.hom₁) ≫ T.mor₁ := by rw [Category.assoc]
    rw [hg, hg_fac, Category.assoc, comp_distTriang_mor_zero₁₂ _ hT', comp_zero]
  · intro a
    have hzero₃₁ : T.mor₃ ≫ T.mor₁⟦(1 : ℤ)⟧' = 0 := by
      calc
        T.mor₃ ≫ T.mor₁⟦(1 : ℤ)⟧'
          = (T.mor₃ ≫ (r.i.hom₁ ≫ r.r.hom₁)⟦(1 : ℤ)⟧') ≫ T.mor₁⟦(1 : ℤ)⟧' := by
              rw [hret₁, (shiftFunctor C (1 : ℤ)).map_id, Category.comp_id]
        _ = (T.mor₃ ≫ r.i.hom₁⟦(1 : ℤ)⟧') ≫ (r.r.hom₁ ≫ T.mor₁)⟦(1 : ℤ)⟧' := by
              simp only [(shiftFunctor C (1 : ℤ)).map_comp, Category.assoc]
        _ = (r.i.hom₃ ≫ U.mor₃) ≫ (U.mor₁ ≫ r.r.hom₂)⟦(1 : ℤ)⟧' := by
              rw [r.i.comm₃, r.r.comm₁]
        _ = r.i.hom₃ ≫ (U.mor₃ ≫ U.mor₁⟦(1 : ℤ)⟧') ≫ r.r.hom₂⟦(1 : ℤ)⟧' := by
              simp only [(shiftFunctor C (1 : ℤ)).map_comp, Category.assoc]
        _ = 0 := by
              rw [comp_distTriang_mor_zero₃₁ _ hU, zero_comp, comp_zero]
    obtain ⟨a', ha'⟩ := T'.coyoneda_exact₁ hT' (a ≫ T.mor₃) (by
      change (a ≫ T.mor₃) ≫ T.mor₁⟦(1 : ℤ)⟧' = 0
      rw [Category.assoc, hzero₃₁, comp_zero])
    have ha'_φ : a' ≫ φ.hom₃ ≫ T.mor₃ = a ≫ T.mor₃ := by
      have hc : φ.hom₃ ≫ T.mor₃ = T'.mor₃ ≫ φ.hom₁⟦(1 : ℤ)⟧' := φ.comm₃.symm
      rw [hc]
      change a' ≫ T'.mor₃ ≫ φ.hom₁⟦(1 : ℤ)⟧' = a ≫ T.mor₃
      rw [h₁]
      have hid : (𝟙 T.obj₁)⟦(1 : ℤ)⟧' = 𝟙 (T.obj₁⟦(1 : ℤ)⟧) :=
        (shiftFunctor C (1 : ℤ)).map_id T.obj₁
      rw [hid]
      have htid : T'.mor₃ ≫ 𝟙 (T.obj₁⟦(1 : ℤ)⟧) = T'.mor₃ := Category.comp_id _
      rw [htid, ← ha']
    have hdU : ((a - a' ≫ φ.hom₃) ≫ r.i.hom₃) ≫ U.mor₃ = 0 := by
      rw [Category.assoc, ← r.i.comm₃, Preadditive.sub_comp, Category.assoc,
        reassoc_of% ha'_φ, sub_self]
    obtain ⟨b, hb⟩ := U.coyoneda_exact₃ hU ((a - a' ≫ φ.hom₃) ≫ r.i.hom₃) hdU
    have hbT : a - a' ≫ φ.hom₃ = (b ≫ r.r.hom₂) ≫ T.mor₂ := by
      calc
        a - a' ≫ φ.hom₃ = (a - a' ≫ φ.hom₃) ≫ 𝟙 T.obj₃ := (Category.comp_id _).symm
        _ = ((a - a' ≫ φ.hom₃) ≫ r.i.hom₃) ≫ r.r.hom₃ := by rw [Category.assoc, hret₃]
        _ = (b ≫ U.mor₂) ≫ r.r.hom₃ := by rw [hb]
        _ = (b ≫ r.r.hom₂) ≫ T.mor₂ := by rw [Category.assoc, r.r.comm₂, Category.assoc]
    refine ⟨a' + (b ≫ r.r.hom₂) ≫ T'.mor₂, ?_⟩
    dsimp only
    rw [Preadditive.add_comp, Category.assoc, φ.comm₂]
    change a' ≫ φ.hom₃ + (b ≫ r.r.hom₂) ≫ φ.hom₂ ≫ T.mor₂ = a
    rw [h₂, Category.id_comp, ← hbT, add_sub_cancel]

end RetractDistinguished

/-! ### 2. Binary Biproducts of Triangles and Retract Closure of Triangulated Subcategories -/

section BiproductTriangles

variable {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ]
  [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Canonical isomorphism `X ⊞ 0 ≅ X` in a category with binary biproducts and a zero object. -/
private noncomputable def biprodZeroRightIso [HasBinaryBiproducts D] (X : D) : X ⊞ 0 ≅ X where
  hom := biprod.fst
  inv := biprod.inl
  hom_inv_id := by
    apply biprod.hom_ext'
    · simp
    · apply IsZero.eq_of_src (isZero_zero D)
  inv_hom_id := by simp

omit [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] in
/-- In a preadditive idempotent-complete category with binary biproducts, every retract has a
direct-sum complement. -/
theorem exists_biprod_iso_of_retract [HasBinaryBiproducts D] [IsIdempotentComplete D]
    {X U : D} (r : Retract X U) : ∃ X' : D, Nonempty (X ⊞ X' ≅ U) := by
  let p : U ⟶ U := 𝟙 U - r.r ≫ r.i
  have hp : p ≫ p = p := by
    simp only [p, Preadditive.comp_sub, Preadditive.sub_comp, Category.id_comp, Category.comp_id,
      Category.assoc, r.retract_assoc]
    abel
  obtain ⟨X', i', r', hr', hp'⟩ := IsIdempotentComplete.idempotents_split U p hp
  have hir' : r.i ≫ r' = 0 := by
    have h1 : r.i ≫ p = 0 := by
      simp [p, Preadditive.comp_sub, r.retract_assoc]
    have h2 : r.i ≫ r' ≫ i' = 0 := by rw [hp', h1]
    calc
      r.i ≫ r' = (r.i ≫ r' ≫ i') ≫ r' := by
        rw [Category.assoc, Category.assoc, hr', Category.comp_id]
      _ = 0 := by rw [h2, zero_comp]
  have hi'r : i' ≫ r.r = 0 := by
    have h1 : p ≫ r.r = 0 := by
      simp [p, Preadditive.sub_comp, Category.assoc, r.retract]
    have h2 : r' ≫ i' ≫ r.r = 0 := by rw [← Category.assoc, hp', h1]
    calc
      i' ≫ r.r = i' ≫ (r' ≫ i' ≫ r.r) := by
        rw [← Category.assoc, ← Category.assoc, hr', Category.id_comp]
      _ = 0 := by rw [h2, comp_zero]
  refine ⟨X', ⟨{
    hom := biprod.desc r.i i'
    inv := biprod.lift r.r r'
    hom_inv_id := by
      apply biprod.hom_ext'
      · apply biprod.hom_ext <;> simp [r.retract, hir']
      · apply biprod.hom_ext <;> simp [hr', hi'r]
    inv_hom_id := by
      rw [biprod.lift_desc, hp']
      simp [p] }⟩⟩

omit [HasZeroObject D] [Pretriangulated D] in
/-- Every additive shift functor preserves binary biproducts. -/
private theorem preservesBinaryBiproducts_shiftOne :
    PreservesBinaryBiproducts (shiftFunctor D (1 : ℤ)) :=
  preservesBinaryBiproducts_of_preservesBinaryProducts (shiftFunctor D (1 : ℤ))

/-- Direct sum of two triangles `T₁, T₂` in a preadditive category with binary biproducts and
additive shift. -/
noncomputable def biprodTriangle [HasBinaryBiproducts D] (T₁ T₂ : Triangle D) : Triangle D :=
  have := preservesBinaryBiproducts_shiftOne (D := D)
  Triangle.mk (biprod.map T₁.mor₁ T₂.mor₁) (biprod.map T₁.mor₂ T₂.mor₂)
    (biprod.map T₁.mor₃ T₂.mor₃ ≫ ((shiftFunctor D (1 : ℤ)).mapBiprod T₁.obj₁ T₂.obj₁).inv)

omit [HasZeroObject D] [Pretriangulated D] in
@[simp] theorem biprodTriangle_obj₁ [HasBinaryBiproducts D] (T₁ T₂ : Triangle D) :
    (biprodTriangle T₁ T₂).obj₁ = (T₁.obj₁ ⊞ T₂.obj₁) := by rfl

omit [HasZeroObject D] [Pretriangulated D] in
@[simp] theorem biprodTriangle_obj₂ [HasBinaryBiproducts D] (T₁ T₂ : Triangle D) :
    (biprodTriangle T₁ T₂).obj₂ = (T₁.obj₂ ⊞ T₂.obj₂) := by rfl

omit [HasZeroObject D] [Pretriangulated D] in
@[simp] theorem biprodTriangle_obj₃ [HasBinaryBiproducts D] (T₁ T₂ : Triangle D) :
    (biprodTriangle T₁ T₂).obj₃ = (T₁.obj₃ ⊞ T₂.obj₃) := by rfl

/-- The left summand `T₁` is a retract of `biprodTriangle T₁ T₂`. -/
noncomputable def retractLeftBiprodTriangle [HasBinaryBiproducts D] (T₁ T₂ : Triangle D) :
    Retract T₁ (biprodTriangle T₁ T₂) :=
  have := preservesBinaryBiproducts_shiftOne (D := D)
  { i :=
      { hom₁ := biprod.inl
        hom₂ := biprod.inl
        hom₃ := biprod.inl
        comm₁ := by simp [biprodTriangle]
        comm₂ := by simp [biprodTriangle]
        comm₃ := by
          dsimp [biprodTriangle]
          rw [biprod.inl_map_assoc]
          have hinl : biprod.inl ≫ ((shiftFunctor D (1 : ℤ)).mapBiprod T₁.obj₁ T₂.obj₁).inv =
              (biprod.inl : T₁.obj₁ ⟶ T₁.obj₁ ⊞ T₂.obj₁)⟦(1 : ℤ)⟧' := by
            rw [Iso.comp_inv_eq]
            simp only [Functor.mapBiprod_hom]
            apply biprod.hom_ext <;> simp [← Functor.map_comp]
          rw [hinl] }
    r :=
      { hom₁ := biprod.fst
        hom₂ := biprod.fst
        hom₃ := biprod.fst
        comm₁ := by simp [biprodTriangle]
        comm₂ := by simp [biprodTriangle]
        comm₃ := by
          dsimp [biprodTriangle]
          have hfst : ((shiftFunctor D (1 : ℤ)).mapBiprod T₁.obj₁ T₂.obj₁).inv ≫
              (biprod.fst : T₁.obj₁ ⊞ T₂.obj₁ ⟶ T₁.obj₁)⟦(1 : ℤ)⟧' = biprod.fst := by
            rw [Iso.inv_comp_eq]
            simp only [Functor.mapBiprod_hom, biprod.lift_fst]
          rw [Category.assoc, hfst, biprod.map_fst] }
    retract := by
      ext <;> exact biprod.inl_fst }

/-- The direct sum `biprodTriangle T₁ T₂` of two distinguished triangles is distinguished. -/
theorem biprodTriangle_distinguished [HasBinaryBiproducts D] {T₁ T₂ : Triangle D}
    (h₁ : T₁ ∈ distTriang D) (h₂ : T₂ ∈ distTriang D) :
    biprodTriangle T₁ T₂ ∈ distTriang D := by
  have := preservesBinaryBiproducts_shiftOne (D := D)
  let fam : Bool → Triangle D := fun b ↦ if b then T₁ else T₂
  have hfam : ∀ b : Bool, fam b ∈ distTriang D := fun b ↦ by cases b <;> assumption
  have hprod : productTriangle fam ∈ distTriang D := productTriangle_distinguished fam hfam
  let isoFam : ∀ (f : Bool → D), f true ⊞ f false ≅ ∏ᶜ f := fun f ↦
    { hom := Pi.lift fun b ↦ match b with | true => biprod.fst | false => biprod.snd
      inv := biprod.lift (Pi.π f true) (Pi.π f false)
      hom_inv_id := by
        apply biprod.hom_ext <;> simp
      inv_hom_id := by
        apply Limits.Pi.hom_ext
        rintro (_ | _) <;> simp }
  refine isomorphic_distinguished _ hprod _
    (Triangle.isoMk _ _ (isoFam fun b ↦ (fam b).obj₁) (isoFam fun b ↦ (fam b).obj₂)
      (isoFam fun b ↦ (fam b).obj₃) ?_ ?_ ?_)
  · apply Limits.Pi.hom_ext
    rintro (_ | _) <;> simp [isoFam, biprodTriangle, productTriangle, fam]
  · apply Limits.Pi.hom_ext
    rintro (_ | _) <;> simp [isoFam, biprodTriangle, productTriangle, fam]
  · dsimp [biprodTriangle, productTriangle, isoFam]
    rw [← cancel_mono (Limits.piComparison (shiftFunctor D (1 : ℤ)) (fun b : Bool ↦ (fam b).obj₁)),
      Category.assoc, Category.assoc, Category.assoc, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id]
    apply Limits.Pi.hom_ext
    intro b
    cases b with
    | false =>
      rw [Category.assoc, Category.assoc, Category.assoc, Limits.piComparison_comp_π,
        ← (shiftFunctor D (1 : ℤ)).map_comp, Limits.limit.lift_π]
      dsimp only [Fan.mk_π_app]
      have hsnd : ((shiftFunctor D (1 : ℤ)).mapBiprod T₁.obj₁ T₂.obj₁).inv ≫
          (biprod.snd : T₁.obj₁ ⊞ T₂.obj₁ ⟶ T₂.obj₁)⟦(1 : ℤ)⟧' = biprod.snd := by
        rw [Iso.inv_comp_eq]
        simp only [Functor.mapBiprod_hom, biprod.lift_snd]
      change biprod.map T₁.mor₃ T₂.mor₃ ≫
        (((shiftFunctor D (1 : ℤ)).mapBiprod T₁.obj₁ T₂.obj₁).inv ≫
          (biprod.snd : T₁.obj₁ ⊞ T₂.obj₁ ⟶ T₂.obj₁)⟦(1 : ℤ)⟧') = _
      rw [hsnd, biprod.map_snd, Category.assoc, Limits.Pi.map_π, Limits.limit.lift_π_assoc]
      rfl
    | true =>
      rw [Category.assoc, Category.assoc, Category.assoc, Limits.piComparison_comp_π,
        ← (shiftFunctor D (1 : ℤ)).map_comp, Limits.limit.lift_π]
      dsimp only [Fan.mk_π_app]
      have hfst : ((shiftFunctor D (1 : ℤ)).mapBiprod T₁.obj₁ T₂.obj₁).inv ≫
          (biprod.fst : T₁.obj₁ ⊞ T₂.obj₁ ⟶ T₁.obj₁)⟦(1 : ℤ)⟧' = biprod.fst := by
        rw [Iso.inv_comp_eq]
        simp only [Functor.mapBiprod_hom, biprod.lift_fst]
      change biprod.map T₁.mor₃ T₂.mor₃ ≫
        (((shiftFunctor D (1 : ℤ)).mapBiprod T₁.obj₁ T₂.obj₁).inv ≫
          (biprod.fst : T₁.obj₁ ⊞ T₂.obj₁ ⟶ T₁.obj₁)⟦(1 : ℤ)⟧') = _
      rw [hfst, biprod.map_fst, Category.assoc, Limits.Pi.map_π, Limits.limit.lift_π_assoc]
      rfl

/-- The retract closure of a triangulated subcategory in an idempotent-complete pretriangulated
category with binary biproducts is triangulated. -/
theorem retractClosure_isTriangulated [HasBinaryBiproducts D] [IsIdempotentComplete D]
    (S : ObjectProperty D) [S.IsTriangulated] [S.IsClosedUnderIsomorphisms] :
    S.retractClosure.IsTriangulated := by
  have hZero : S.retractClosure.ContainsZero :=
    ⟨0, isZero_zero D, ObjectProperty.le_retractClosure S 0 (S.prop_zero)⟩
  have hShift : S.retractClosure.IsStableUnderShift ℤ :=
    { isStableUnderShiftBy n :=
        { le_shift := by
            rintro X ⟨Y, hY, ⟨r⟩⟩
            exact ⟨Y⟦n⟧, S.le_shift n Y hY, ⟨r.map (shiftFunctor D n)⟩⟩ } }
  have hClosed₃ : S.retractClosure.IsTriangulatedClosed₃ :=
    ObjectProperty.IsTriangulatedClosed₃.mk' (by
      rintro T hT ⟨U, hU, ⟨r₁⟩⟩ ⟨V, hV, ⟨r₂⟩⟩
      obtain ⟨X', ⟨e₁⟩⟩ := exists_biprod_iso_of_retract r₁
      obtain ⟨Y', ⟨e₂⟩⟩ := exists_biprod_iso_of_retract r₂
      let T₂ : Triangle D := (contractibleTriangle X').rotate
      let T₃ : Triangle D := Triangle.mk (0 : (0 : D) ⟶ Y') (𝟙 Y') 0
      have hT₂ : T₂ ∈ distTriang D :=
        rot_of_distTriang _ (contractible_distinguished X')
      have hT₃ : T₃ ∈ distTriang D := contractible_distinguished₁ Y'
      let Tbig : Triangle D := biprodTriangle (biprodTriangle T T₂) T₃
      have hTbig : Tbig ∈ distTriang D :=
        biprodTriangle_distinguished (biprodTriangle_distinguished hT hT₂) hT₃
      have h1 : S Tbig.obj₁ := by
        refine S.prop_of_iso ?_ hU
        exact e₁.symm ≪≫ (biprodZeroRightIso (T.obj₁ ⊞ X')).symm
      have h2 : S Tbig.obj₂ := by
        refine S.prop_of_iso ?_ hV
        exact e₂.symm ≪≫ biprod.mapIso (biprodZeroRightIso T.obj₂).symm (Iso.refl Y')
      have h3 : S Tbig.obj₃ := S.ext_of_isTriangulatedClosed₃ Tbig hTbig h1 h2
      have hret : Retract T.obj₃ Tbig.obj₃ :=
        ((retractLeftBiprodTriangle T T₂).trans
          (retractLeftBiprodTriangle (biprodTriangle T T₂) T₃)).map Triangle.π₃
      exact ⟨Tbig.obj₃, h3, ⟨hret⟩⟩)
  have hClosed₂ : S.retractClosure.IsTriangulatedClosed₂ :=
    ObjectProperty.IsTriangulatedClosed₂.of_isTriangulatedClosed₃
  exact
    { exists_zero := hZero.exists_zero
      isStableUnderShiftBy := hShift.isStableUnderShiftBy
      ext₂' := hClosed₂.ext₂' }

/-- If `F : 𝒯 ⥤ 𝒟` is full, shift-commuting, triangulated, and hits a classical triangulated
generator `F.obj g` of an idempotent-complete triangulated category `𝒟` with binary biproducts,
then every object of `𝒟` is a retract of `F.obj X` for some `X : 𝒯`. -/
theorem exists_retract_of_full_triangulated_generator
    {𝒯 : Type*} [Category* 𝒯] [HasZeroObject 𝒯] [HasShift 𝒯 ℤ]
    [Preadditive 𝒯] [∀ n : ℤ, (shiftFunctor 𝒯 n).Additive] [Pretriangulated 𝒯]
    [HasBinaryBiproducts D] [IsIdempotentComplete D]
    (F : 𝒯 ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] [F.Full]
    (g : 𝒯) (hg : (ObjectProperty.singleton (F.obj g)).IsClassicalTriangulatedGenerator)
    (Y : D) : ∃ X : 𝒯, Nonempty (Retract Y (F.obj X)) := by
  have : F.essImage.retractClosure.IsTriangulated :=
    retractClosure_isTriangulated F.essImage
  have hle : (ObjectProperty.singleton (F.obj g)).triangEnvelope ≤ F.essImage.retractClosure := by
    rw [ObjectProperty.triangEnvelope_le_iff]
    intro Z hZ
    rw [ObjectProperty.singleton_iff] at hZ
    subst hZ
    exact ObjectProperty.le_retractClosure _ _ (F.obj_mem_essImage g)
  have hY : F.essImage.retractClosure Y := by
    apply hle
    rw [ObjectProperty.isClassicalTriangulatedGenerator_iff] at hg
    rw [hg]
    trivial
  obtain ⟨W, ⟨X, ⟨e⟩⟩, ⟨r⟩⟩ := hY
  exact ⟨X, ⟨r.trans e.symm.retract⟩⟩

end BiproductTriangles

/-! ### 3. Shift Structure on `Karoubi` and `CommShift` / Linearity on `functorExtension` -/

private theorem karoubi_eqToHom_f {C : Type*} [Category* C] {P Q : Karoubi C} (h : P = Q) :
    (eqToHom h).f = eqToHom (congrArg Karoubi.X h) ≫ Q.p := by
  subst h
  simp

private theorem shift_p_eqToHom {C : Type*} [Category* C] [HasShift C ℤ]
    (P : Karoubi C) {m n : ℤ} (h : m = n) :
    P.p⟦m⟧' ≫ eqToHom (by rw [h]) = eqToHom (by rw [h]) ≫ P.p⟦n⟧' := by
  subst h
  simp

/-- Shift structure core on `Karoubi C`, acting on `(X, p)` as `(X⟦n⟧, p⟦n⟧')`. -/
@[expose] def karoubiShiftMkCore {C : Type*} [Category* C] [HasShift C ℤ] :
    ShiftMkCore (Karoubi C) ℤ where
  F n :=
    { obj := fun P ↦ ⟨P.X⟦n⟧, P.p⟦n⟧', by rw [← (shiftFunctor C n).map_comp, P.idem]⟩
      map := fun {P Q} f ↦ ⟨f.f⟦n⟧', by
        dsimp only
        rw [← (shiftFunctor C n).map_comp, ← (shiftFunctor C n).map_comp, f.comm]⟩
      map_id := fun P ↦ by ext; rfl
      map_comp := fun f g ↦ by ext; exact (shiftFunctor C n).map_comp f.f g.f }
  zero :=
    NatIso.ofComponents
      (fun P ↦
        have hnat := (shiftFunctorZero C ℤ).hom.naturality P.p
        have hnat_inv := (shiftFunctorZero C ℤ).inv.naturality P.p
        { hom :=
            { f := P.p⟦(0 : ℤ)⟧' ≫ (shiftFunctorZero C ℤ).hom.app P.X
              comm := by
                dsimp at hnat ⊢
                rw [← Category.assoc, ← Category.assoc, ← (shiftFunctor C (0 : ℤ)).map_comp,
                  P.idem, Category.assoc, ← hnat, ← Category.assoc,
                  ← (shiftFunctor C (0 : ℤ)).map_comp, P.idem] }
          inv :=
            { f := (shiftFunctorZero C ℤ).inv.app P.X ≫ P.p⟦(0 : ℤ)⟧'
              comm := by
                dsimp at hnat_inv ⊢
                rw [Category.assoc, ← (shiftFunctor C (0 : ℤ)).map_comp, P.idem,
                  ← Category.assoc, hnat_inv, Category.assoc,
                  ← (shiftFunctor C (0 : ℤ)).map_comp, P.idem] }
          hom_inv_id := by
            ext
            dsimp
            rw [Category.assoc, ← Category.assoc ((shiftFunctorZero C ℤ).hom.app P.X),
              Iso.hom_inv_id_app, Category.id_comp, ← (shiftFunctor C (0 : ℤ)).map_comp, P.idem]
          inv_hom_id := by
            ext
            dsimp at hnat ⊢
            rw [Category.assoc, ← Category.assoc (P.p⟦(0 : ℤ)⟧'),
              ← (shiftFunctor C (0 : ℤ)).map_comp, P.idem, hnat, ← Category.assoc,
              Iso.inv_hom_id_app]
            exact Category.id_comp P.p })
      (fun {P Q} f ↦ by
        ext
        have hnat := (shiftFunctorZero C ℤ).hom.naturality f.f
        dsimp at hnat ⊢
        rw [Category.assoc, ← hnat, ← (shiftFunctor C (0 : ℤ)).map_comp_assoc, Karoubi.comp_p,
          ← (shiftFunctor C (0 : ℤ)).map_comp_assoc, Karoubi.p_comp])
  add a b :=
    NatIso.ofComponents
      (fun P ↦
        have hnat := (shiftFunctorAdd C a b).hom.naturality P.p
        have hnat_inv := (shiftFunctorAdd C a b).inv.naturality P.p
        { hom :=
            { f := P.p⟦a + b⟧' ≫ (shiftFunctorAdd C a b).hom.app P.X
              comm := by
                dsimp at hnat ⊢
                rw [← Category.assoc, ← Category.assoc, ← (shiftFunctor C (a + b)).map_comp,
                  P.idem, Category.assoc, ← hnat, ← Category.assoc,
                  ← (shiftFunctor C (a + b)).map_comp, P.idem] }
          inv :=
            { f := (shiftFunctorAdd C a b).inv.app P.X ≫ P.p⟦a + b⟧'
              comm := by
                dsimp at hnat_inv ⊢
                rw [Category.assoc, ← (shiftFunctor C (a + b)).map_comp, P.idem,
                  ← Category.assoc, hnat_inv, Category.assoc,
                  ← (shiftFunctor C (a + b)).map_comp, P.idem] }
          hom_inv_id := by
            ext
            dsimp
            rw [Category.assoc, ← Category.assoc ((shiftFunctorAdd C a b).hom.app P.X),
              Iso.hom_inv_id_app, Category.id_comp, ← (shiftFunctor C (a + b)).map_comp, P.idem]
          inv_hom_id := by
            ext
            dsimp at hnat ⊢
            rw [Category.assoc, ← Category.assoc (P.p⟦a + b⟧'),
              ← (shiftFunctor C (a + b)).map_comp, P.idem, hnat, ← Category.assoc,
              Iso.inv_hom_id_app]
            exact Category.id_comp _ })
      (fun {P Q} f ↦ by
        ext
        have hnat := (shiftFunctorAdd C a b).hom.naturality f.f
        dsimp at hnat ⊢
        rw [Category.assoc, ← hnat, ← (shiftFunctor C (a + b)).map_comp_assoc, Karoubi.comp_p,
          ← (shiftFunctor C (a + b)).map_comp_assoc, Karoubi.p_comp])
  assoc_hom_app m₁ m₂ m₃ P := by
    ext
    dsimp
    have h := shiftFunctorAdd_assoc_hom_app m₁ m₂ m₃ P.X
    have hnat := (shiftFunctorAdd C (m₁ + m₂) m₃).hom.naturality P.p
    have hnat3 := (shiftFunctorAdd C m₁ (m₂ + m₃)).hom.naturality P.p
    dsimp at h hnat hnat3
    have hcomm := shift_p_eqToHom P (add_assoc m₁ m₂ m₃)
    rw [karoubi_eqToHom_f]
    dsimp only
    simp only [Category.assoc, (shiftFunctor C m₃).map_comp]
    rw [reassoc_of% hnat, ← (shiftFunctor C m₃).map_comp_assoc,
      ← (shiftFunctor C (m₁ + m₂)).map_comp, P.idem, ← reassoc_of% hnat, h]
    simp only [shiftFunctorAdd', Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app,
      Category.assoc]
    rw [reassoc_of% hcomm, ← (shiftFunctor C (m₁ + (m₂ + m₃))).map_comp_assoc, P.idem,
      reassoc_of% hnat3, reassoc_of% hnat3, ← (shiftFunctor C (m₂ + m₃)).map_comp_assoc,
      ← (shiftFunctor C m₁).map_comp, P.idem]
  zero_add_hom_app n P := by
    ext
    dsimp
    have h := shiftFunctorAdd_zero_add_hom_app n P.X
    have hnat0 := (shiftFunctorZero C ℤ).inv.naturality P.p
    dsimp at h hnat0
    have hcomm := shift_p_eqToHom P (zero_add n)
    rw [karoubi_eqToHom_f]
    dsimp only
    simp only [Category.assoc]
    calc
      P.p⟦0 + n⟧' ≫ (shiftFunctorAdd C 0 n).hom.app P.X
        = P.p⟦0 + n⟧' ≫ eqToHom (by simp [zero_add]) ≫
            ((shiftFunctorZero C ℤ).inv.app P.X)⟦n⟧' := by rw [h]
      _ = eqToHom (by simp [zero_add]) ≫ P.p⟦n⟧' ≫
            ((shiftFunctorZero C ℤ).inv.app P.X)⟦n⟧' := by rw [reassoc_of% hcomm]
      _ = eqToHom (by simp [zero_add]) ≫
            ((shiftFunctorZero C ℤ).inv.app P.X ≫ P.p⟦(0 : ℤ)⟧')⟦n⟧' := by
            rw [← (shiftFunctor C n).map_comp, hnat0]
      _ = eqToHom (by simp [zero_add]) ≫
            (((shiftFunctorZero C ℤ).inv.app P.X ≫ P.p⟦(0 : ℤ)⟧') ≫ P.p⟦(0 : ℤ)⟧')⟦n⟧' := by
            rw [Category.assoc, ← (shiftFunctor C (0 : ℤ)).map_comp, P.idem]
      _ = eqToHom (by simp [zero_add]) ≫
            ((P.p ≫ (shiftFunctorZero C ℤ).inv.app P.X) ≫ P.p⟦(0 : ℤ)⟧')⟦n⟧' := by rw [← hnat0]
      _ = eqToHom (by simp [zero_add]) ≫ P.p⟦n⟧' ≫
            ((shiftFunctorZero C ℤ).inv.app P.X)⟦n⟧' ≫ (P.p⟦(0 : ℤ)⟧')⟦n⟧' := by
            simp only [(shiftFunctor C n).map_comp, Category.assoc]
      _ = eqToHom (by simp [zero_add]) ≫ P.p⟦n⟧' ≫
            ((shiftFunctorZero C ℤ).inv.app P.X ≫ P.p⟦(0 : ℤ)⟧')⟦n⟧' := by
            simp only [(shiftFunctor C n).map_comp]
  add_zero_hom_app n P := by
    ext
    dsimp
    have h := shiftFunctorAdd_add_zero_hom_app n P.X
    have hnat0 := (shiftFunctorZero C ℤ).inv.naturality (P.p⟦n⟧')
    dsimp at h hnat0
    have hcomm := shift_p_eqToHom P (add_zero n)
    rw [karoubi_eqToHom_f]
    dsimp only
    simp only [Category.assoc]
    calc
      P.p⟦n + 0⟧' ≫ (shiftFunctorAdd C n 0).hom.app P.X
        = P.p⟦n + 0⟧' ≫ eqToHom (by simp [add_zero]) ≫
            (shiftFunctorZero C ℤ).inv.app (P.X⟦n⟧) := by rw [h]
      _ = eqToHom (by simp [add_zero]) ≫ P.p⟦n⟧' ≫
            (shiftFunctorZero C ℤ).inv.app (P.X⟦n⟧) := by rw [reassoc_of% hcomm]
      _ = eqToHom (by simp [add_zero]) ≫ (shiftFunctorZero C ℤ).inv.app (P.X⟦n⟧) ≫
            (P.p⟦n⟧')⟦(0 : ℤ)⟧' := by rw [hnat0]
      _ = eqToHom (by simp [add_zero]) ≫ (shiftFunctorZero C ℤ).inv.app (P.X⟦n⟧) ≫
            (P.p⟦n⟧')⟦(0 : ℤ)⟧' ≫ (P.p⟦n⟧')⟦(0 : ℤ)⟧' := by
            rw [← (shiftFunctor C (0 : ℤ)).map_comp, ← (shiftFunctor C n).map_comp, P.idem]
      _ = eqToHom (by simp [add_zero]) ≫ P.p⟦n⟧' ≫ (shiftFunctorZero C ℤ).inv.app (P.X⟦n⟧) ≫
            (P.p⟦n⟧')⟦(0 : ℤ)⟧' := by rw [reassoc_of% hnat0]

/-- `Karoubi C` carries the induced `ℤ`-shift `(X, p)⟦n⟧ = (X⟦n⟧, p⟦n⟧')`. -/
local instance instHasShiftKaroubi {C : Type*} [Category* C] [HasShift C ℤ] :
    HasShift (Karoubi C) ℤ :=
  hasShiftMk (Karoubi C) ℤ karoubiShiftMkCore

/-- `toKaroubi C` strictly commutes with `ℤ`-shifts. -/
local instance instCommShiftToKaroubi {C : Type*} [Category* C] [HasShift C ℤ] :
    (toKaroubi C).CommShift ℤ where
  commShiftIso n :=
    NatIso.ofComponents
      (fun X ↦
        { hom := ⟨𝟙 (X⟦n⟧), by
            change 𝟙 (X⟦n⟧) ≫ 𝟙 (X⟦n⟧) ≫ (𝟙 X)⟦n⟧' = 𝟙 (X⟦n⟧)
            simp⟩
          inv := ⟨𝟙 (X⟦n⟧), by
            change (𝟙 X)⟦n⟧' ≫ 𝟙 (X⟦n⟧) ≫ 𝟙 (X⟦n⟧) = 𝟙 (X⟦n⟧)
            simp⟩
          hom_inv_id := by
            ext
            change 𝟙 (X⟦n⟧) ≫ 𝟙 (X⟦n⟧) = 𝟙 (X⟦n⟧)
            simp
          inv_hom_id := by
            ext
            change 𝟙 (X⟦n⟧) ≫ 𝟙 (X⟦n⟧) = (𝟙 X)⟦n⟧'
            simp })
      (fun {X Y} f ↦ by
        ext
        change f⟦n⟧' ≫ 𝟙 (Y⟦n⟧) = 𝟙 (X⟦n⟧) ≫ f⟦n⟧'
        simp)
  commShiftIso_zero := by
    apply Iso.ext
    ext X
    rw [Functor.CommShift.isoZero_hom_app]
    change 𝟙 (X⟦(0 : ℤ)⟧) =
      (shiftFunctorZero C ℤ).hom.app X ≫
        ((shiftFunctorZero C ℤ).inv.app X ≫ (𝟙 X)⟦(0 : ℤ)⟧')
    simp
  commShiftIso_add a b := by
    apply Iso.ext
    ext X
    rw [Functor.CommShift.isoAdd_hom_app]
    change 𝟙 (X⟦a + b⟧) =
      (shiftFunctorAdd C a b).hom.app X ≫ 𝟙 ((X⟦a⟧)⟦b⟧) ≫ (𝟙 (X⟦a⟧))⟦b⟧' ≫
        ((shiftFunctorAdd C a b).inv.app X ≫ (𝟙 X)⟦a + b⟧')
    simp

section KaroubiShift

variable {C : Type*} [Category* C] [HasShift C ℤ]
variable {D : Type*} [Category* D] [HasShift D ℤ] [IsIdempotentComplete D]

/-- Canonical natural isomorphism `toKaroubi C ⋙ (functorExtension C D).obj F ≅ F`. -/
noncomputable def functorExtensionCompToKaroubiIso (F : C ⥤ D) :
    toKaroubi C ⋙ (functorExtension C D).obj F ≅ F :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((functorExtension₂CompWhiskeringLeftToKaroubiIso C D).app F) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft F (toKaroubiEquivalence D).unitIso.symm ≪≫
    F.rightUnitor

/-- Any shift-commuting functor `F : C ⥤ D` into an idempotent-complete category extends to a
shift-commuting functor `(functorExtension C D).obj F : Karoubi C ⥤ D`. -/
@[instance_reducible]
noncomputable def commShiftFunctorExtension (F : C ⥤ D) [F.CommShift ℤ] :
    ((functorExtension C D).obj F).CommShift ℤ := by
  let Ftilde : Karoubi C ⥤ D := (functorExtension C D).obj F
  let e : toKaroubi C ⋙ Ftilde ≅ F := functorExtensionCompToKaroubiIso F
  let W := (Functor.whiskeringLeft C (Karoubi C) D).obj (toKaroubi C)
  let hW : W.FullyFaithful := whiskeringLeftObjToKaroubiFullyFaithful
  let θ : ∀ n : ℤ, W.obj (shiftFunctor (Karoubi C) n ⋙ Ftilde) ≅
      W.obj (Ftilde ⋙ shiftFunctor D n) := fun n ↦
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ((toKaroubi C).commShiftIso n).symm Ftilde ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (shiftFunctor C n) e ≪≫
      F.commShiftIso n ≪≫
      Functor.isoWhiskerRight e.symm (shiftFunctor D n) ≪≫
      Functor.associator _ _ _
  refine
    { commShiftIso := fun n ↦ hW.preimageIso (θ n)
      commShiftIso_zero := by
        apply Iso.ext
        apply hW.map_injective
        ext X
        have hnat : (hW.preimageIso (θ 0)).hom.app ((toKaroubi C).obj X) = (θ 0).hom.app X :=
          congrArg (fun τ ↦ τ.app X) (hW.map_preimage (θ 0).hom)
        dsimp only [W, Functor.whiskeringLeft_obj_obj, Functor.whiskeringLeft_obj_map,
          Functor.whiskerLeft_app]
        rw [hnat, Functor.CommShift.isoZero_hom_app]
        have hF0 := NatTrans.congr_app (congrArg Iso.hom (F.commShiftIso_zero ℤ)) X
        have hK0 := NatTrans.congr_app (congrArg Iso.hom ((toKaroubi C).commShiftIso_zero ℤ)) X
        rw [Functor.CommShift.isoZero_hom_app] at hF0 hK0
        have hK0_inv : (((toKaroubi C).commShiftIso (0 : ℤ)).inv.app X) =
            (shiftFunctorZero (Karoubi C) ℤ).hom.app ((toKaroubi C).obj X) ≫
              (toKaroubi C).map ((shiftFunctorZero C ℤ).inv.app X) := by
          rw [← cancel_epi (((toKaroubi C).commShiftIso (0 : ℤ)).hom.app X), Iso.hom_inv_id_app,
            hK0]
          simp only [Category.assoc, Iso.inv_hom_id_app_assoc, ← Functor.map_comp,
            Iso.hom_inv_id_app]
          exact ((toKaroubi C).map_id (X⟦(0 : ℤ)⟧)).symm
        have hK0' : Ftilde.map (((toKaroubi C).commShiftIso (0 : ℤ)).inv.app X) =
            Ftilde.map ((shiftFunctorZero (Karoubi C) ℤ).hom.app ((toKaroubi C).obj X)) ≫
              Ftilde.map ((toKaroubi C).map ((shiftFunctorZero C ℤ).inv.app X)) := by
          rw [← Ftilde.map_comp, hK0_inv]
        dsimp [θ]
        simp only [Category.id_comp, Category.comp_id]
        refine (Category.id_comp _).trans ?_
        rw [hK0', Category.assoc]
        have he_nat := e.hom.naturality ((shiftFunctorZero C ℤ).inv.app X)
        dsimp at he_nat
        rw [reassoc_of% he_nat, hF0]
        have h0 : F.map ((shiftFunctorZero C ℤ).inv.app X) ≫
            F.map ((shiftFunctorZero C ℤ).hom.app X) = 𝟙 (F.obj X) := by
          rw [← F.map_comp, Iso.inv_hom_id_app, F.map_id]
          rfl
        rw [Category.assoc, reassoc_of% h0]
        have hzi := (shiftFunctorZero D ℤ).inv.naturality (e.inv.app X)
        dsimp at hzi
        rw [← hzi, ← Category.assoc (e.hom.app X), Iso.hom_inv_id_app, Category.id_comp]
      commShiftIso_add := fun a b ↦ by
        apply Iso.ext
        apply hW.map_injective
        ext X
        have hnat_ab : (hW.preimageIso (θ (a + b))).hom.app ((toKaroubi C).obj X) =
            (θ (a + b)).hom.app X :=
          congrArg (fun τ ↦ τ.app X) (hW.map_preimage (θ (a + b)).hom)
        have hnat_a : (hW.preimageIso (θ a)).hom.app ((toKaroubi C).obj X) = (θ a).hom.app X :=
          congrArg (fun τ ↦ τ.app X) (hW.map_preimage (θ a).hom)
        have hnat_b : (hW.preimageIso (θ b)).hom.app ((toKaroubi C).obj (X⟦a⟧)) =
            (θ b).hom.app (X⟦a⟧) :=
          congrArg (fun τ ↦ τ.app (X⟦a⟧)) (hW.map_preimage (θ b).hom)
        dsimp only [W, Functor.whiskeringLeft_obj_obj, Functor.whiskeringLeft_obj_map,
          Functor.whiskerLeft_app]
        rw [hnat_ab, Functor.CommShift.isoAdd_hom_app]
        have hFab := NatTrans.congr_app (congrArg Iso.hom (F.commShiftIso_add a b)) X
        have hKab := NatTrans.congr_app (congrArg Iso.hom ((toKaroubi C).commShiftIso_add a b)) X
        rw [Functor.CommShift.isoAdd_hom_app] at hFab hKab
        have hKab_inv : (((toKaroubi C).commShiftIso (a + b)).inv.app X) =
            (shiftFunctorAdd (Karoubi C) a b).hom.app ((toKaroubi C).obj X) ≫
              (((toKaroubi C).commShiftIso a).inv.app X)⟦b⟧' ≫
              ((toKaroubi C).commShiftIso b).inv.app (X⟦a⟧) ≫
              (toKaroubi C).map ((shiftFunctorAdd C a b).inv.app X) := by
          rw [← cancel_epi (((toKaroubi C).commShiftIso (a + b)).hom.app X), Iso.hom_inv_id_app,
            hKab]
          simp only [Functor.comp_obj, Category.assoc, Iso.inv_hom_id_app_assoc,
            ← (shiftFunctor (Karoubi C) b).map_comp_assoc, Iso.hom_inv_id_app,
            (shiftFunctor (Karoubi C) b).map_id, Category.id_comp, Iso.hom_inv_id_app_assoc,
            ← Functor.map_comp]
          exact ((toKaroubi C).map_id (X⟦a + b⟧)).symm
        have hFb_nat :
            Ftilde.map ((((toKaroubi C).commShiftIso a).inv.app X)⟦b⟧') ≫
              (hW.preimageIso (θ b)).hom.app ((toKaroubi C).obj (X⟦a⟧)) =
            (hW.preimageIso (θ b)).hom.app (((toKaroubi C).obj X)⟦a⟧) ≫
              (Ftilde.map (((toKaroubi C).commShiftIso a).inv.app X))⟦b⟧' :=
          (hW.preimageIso (θ b)).hom.naturality (((toKaroubi C).commShiftIso a).inv.app X)
        have hnat_b' :
            (hW.preimageIso (θ b)).hom.app ((toKaroubi C).obj (X⟦a⟧)) =
              Ftilde.map (((toKaroubi C).commShiftIso b).inv.app (X⟦a⟧)) ≫
                e.hom.app ((X⟦a⟧)⟦b⟧) ≫ (F.commShiftIso b).hom.app (X⟦a⟧) ≫
                (e.inv.app (X⟦a⟧))⟦b⟧' := by
          dsimp [θ] at hnat_b
          simp only [Category.id_comp, Category.comp_id] at hnat_b
          exact hnat_b.trans (Category.id_comp _)
        have hnat_a' :
            (hW.preimageIso (θ a)).hom.app ((toKaroubi C).obj X) =
              Ftilde.map (((toKaroubi C).commShiftIso a).inv.app X) ≫
                e.hom.app (X⟦a⟧) ≫ (F.commShiftIso a).hom.app X ≫ (e.inv.app X)⟦a⟧' := by
          dsimp [θ] at hnat_a
          simp only [Category.id_comp, Category.comp_id] at hnat_a
          exact hnat_a.trans (Category.id_comp _)
        dsimp [θ]
        simp only [Category.id_comp, Category.comp_id]
        refine (Category.id_comp _).trans ?_
        rw [hnat_a', hKab_inv, Ftilde.map_comp, Ftilde.map_comp, Ftilde.map_comp]
        simp only [Category.assoc]
        have he_nat := e.hom.naturality ((shiftFunctorAdd C a b).inv.app X)
        dsimp at he_nat
        rw [reassoc_of% he_nat, hFab]
        have hadd_inv : F.map ((shiftFunctorAdd C a b).inv.app X) ≫
            F.map ((shiftFunctorAdd C a b).hom.app X) = 𝟙 _ := by
          rw [← F.map_comp, Iso.inv_hom_id_app, F.map_id]
        rw [Category.assoc, reassoc_of% hadd_inv]
        simp only [Category.assoc]
        have haddD_nat := (shiftFunctorAdd D a b).inv.naturality (e.inv.app X)
        dsimp at haddD_nat
        rw [← haddD_nat]
        simp only [Functor.map_comp, Category.assoc]
        have hstep :
            Ftilde.map ((((toKaroubi C).commShiftIso a).inv.app X)⟦b⟧') ≫
              Ftilde.map (((toKaroubi C).commShiftIso b).inv.app (X⟦a⟧)) ≫
              e.hom.app ((X⟦a⟧)⟦b⟧) ≫ (F.commShiftIso b).hom.app (X⟦a⟧) ≫
              (e.inv.app (X⟦a⟧))⟦b⟧' =
            (hW.preimageIso (θ b)).hom.app (((toKaroubi C).obj X)⟦a⟧) ≫
              (Ftilde.map (((toKaroubi C).commShiftIso a).inv.app X))⟦b⟧' := by
          rw [← hnat_b', hFb_nat]
        have hcancel :
            (e.inv.app (X⟦a⟧))⟦b⟧' ≫ (e.hom.app (X⟦a⟧))⟦b⟧' = 𝟙 _ := by
          rw [← (shiftFunctor D b).map_comp, Iso.inv_hom_id_app, (shiftFunctor D b).map_id]
        calc
          Ftilde.map ((shiftFunctorAdd (Karoubi C) a b).hom.app ((toKaroubi C).obj X)) ≫
              Ftilde.map ((((toKaroubi C).commShiftIso a).inv.app X)⟦b⟧') ≫
              Ftilde.map (((toKaroubi C).commShiftIso b).inv.app (X⟦a⟧)) ≫
              e.hom.app ((X⟦a⟧)⟦b⟧) ≫ (F.commShiftIso b).hom.app (X⟦a⟧) ≫
              ((F.commShiftIso a).hom.app X)⟦b⟧' ≫
              ((e.inv.app X)⟦a⟧')⟦b⟧' ≫
              (shiftFunctorAdd D a b).inv.app (Ftilde.obj ((toKaroubi C).obj X))
            = Ftilde.map ((shiftFunctorAdd (Karoubi C) a b).hom.app ((toKaroubi C).obj X)) ≫
                (Ftilde.map ((((toKaroubi C).commShiftIso a).inv.app X)⟦b⟧') ≫
                  Ftilde.map (((toKaroubi C).commShiftIso b).inv.app (X⟦a⟧)) ≫
                  e.hom.app ((X⟦a⟧)⟦b⟧) ≫ (F.commShiftIso b).hom.app (X⟦a⟧) ≫
                  (e.inv.app (X⟦a⟧))⟦b⟧') ≫
                (e.hom.app (X⟦a⟧))⟦b⟧' ≫
                ((F.commShiftIso a).hom.app X)⟦b⟧' ≫
                ((e.inv.app X)⟦a⟧')⟦b⟧' ≫
                (shiftFunctorAdd D a b).inv.app (Ftilde.obj ((toKaroubi C).obj X)) := by
                simp only [Category.assoc, reassoc_of% hcancel]
          _ = _ := by
                rw [hstep]
                simp only [Category.assoc]
                rfl }

end KaroubiShift

/-- Local `CommShift` instance on the Karoubi extension of a shift-commuting functor. -/
noncomputable local instance instCommShiftFunctorExtension {C D : Type*} [Category* C]
    [HasShift C ℤ] [Category* D] [HasShift D ℤ] [IsIdempotentComplete D] (F : C ⥤ D)
    [F.CommShift ℤ] : ((functorExtension C D).obj F).CommShift ℤ :=
  commShiftFunctorExtension F

section KaroubiShiftProps

variable {C : Type*} [Category* C] [HasShift C ℤ]
variable {D : Type*} [Category* D] [HasShift D ℤ] [IsIdempotentComplete D]

/-- With `commShiftFunctorExtension`, `functorExtensionCompToKaroubiIso F` commutes with shifts. -/
theorem natTransCommShift_functorExtensionCompToKaroubiIso (F : C ⥤ D) [F.CommShift ℤ] :
    NatTrans.CommShift (functorExtensionCompToKaroubiIso F).hom ℤ := by
  refine ⟨fun n ↦ ?_⟩
  ext X
  let W := (Functor.whiskeringLeft C (Karoubi C) D).obj (toKaroubi C)
  let hW : W.FullyFaithful := whiskeringLeftObjToKaroubiFullyFaithful
  dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
  rw [Functor.commShiftIso_comp_hom_app]
  have hnat :
      (((functorExtension C D).obj F).commShiftIso n).hom.app ((toKaroubi C).obj X) =
        ((functorExtension C D).obj F).map (((toKaroubi C).commShiftIso n).inv.app X) ≫
          (functorExtensionCompToKaroubiIso F).hom.app (X⟦n⟧) ≫
          (F.commShiftIso n).hom.app X ≫
          ((functorExtensionCompToKaroubiIso F).inv.app X)⟦n⟧' := by
    have h := congrArg (fun τ ↦ τ.app X)
      (hW.map_preimage
        (((Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight ((toKaroubi C).commShiftIso n).symm
            ((functorExtension C D).obj F) ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (shiftFunctor C n) (functorExtensionCompToKaroubiIso F) ≪≫
          F.commShiftIso n ≪≫
          Functor.isoWhiskerRight (functorExtensionCompToKaroubiIso F).symm (shiftFunctor D n) ≪≫
          Functor.associator _ _ _).hom))
    change (((functorExtension C D).obj F).commShiftIso n).hom.app ((toKaroubi C).obj X) = _ at h
    simp only [Functor.comp_obj, NatTrans.comp_app, Iso.trans_hom, Iso.symm_hom,
      Functor.associator_hom_app, Functor.associator_inv_app, Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Category.id_comp, Category.comp_id] at h
    exact h.trans (Category.id_comp _)
  rw [Category.assoc, hnat, ← Category.assoc (((functorExtension C D).obj F).map _),
    ← ((functorExtension C D).obj F).map_comp_assoc, Iso.hom_inv_id_app]
  simp only [Functor.comp_obj, Category.assoc, ← (shiftFunctor D n).map_comp,
    Iso.inv_hom_id_app, (shiftFunctor D n).map_id, Category.comp_id]
  rw [((functorExtension C D).obj F).map_id, Category.id_comp]

omit [HasShift C ℤ] [HasShift D ℤ] in
/-- If `F : C ⥤ D` is full, faithful, and every object of `D` is a retract of some `F.obj X`,
then `(functorExtension C D).obj F : Karoubi C ⥤ D` is an equivalence. -/
theorem isEquivalence_functorExtension (F : C ⥤ D) [F.Full] [F.Faithful]
    (hRet : ∀ Y : D, ∃ X : C, Nonempty (Retract Y (F.obj X))) :
    ((functorExtension C D).obj F).IsEquivalence := by
  have hFull₂ : ((functorExtension₂ C D).obj F).Full :=
    { map_surjective := fun {P Q} g ↦ by
        let gf : F.obj P.X ⟶ F.obj Q.X := g.f
        refine ⟨⟨F.preimage gf, ?_⟩, ?_⟩
        · apply F.map_injective
          rw [F.map_comp, F.map_comp, F.map_preimage]
          exact g.comm
        · ext
          exact F.map_preimage gf }
  have hFaith₂ : ((functorExtension₂ C D).obj F).Faithful :=
    { map_injective := fun {P Q} f₁ f₂ h ↦ by
        ext
        exact F.map_injective (congrArg Karoubi.Hom.f h) }
  have hEss₂ : ((functorExtension₂ C D).obj F).EssSurj :=
    { mem_essImage := fun Q ↦ by
        let Y : D := (toKaroubi D).objPreimage Q
        let eY : (toKaroubi D).obj Y ≅ Q := (toKaroubi D).objObjPreimageIso Q
        obtain ⟨X, ⟨r⟩⟩ := hRet Y
        let e : F.obj X ⟶ F.obj X := r.r ≫ r.i
        have he : e ≫ e = e := by simp [e, Category.assoc, r.retract_assoc]
        let p : X ⟶ X := F.preimage e
        have hp : p ≫ p = p := F.map_injective (by simp [p, he])
        let P : Karoubi C := ⟨X, p, hp⟩
        refine ⟨P, ⟨?_ ≪≫ eY⟩⟩
        exact
          { hom := ⟨r.r, by
              change F.map p ≫ r.r ≫ 𝟙 Y = r.r
              simp [p, e, Category.assoc]⟩
            inv := ⟨r.i, by
              change 𝟙 Y ≫ r.i ≫ F.map p = r.i
              simp [p, e, r.retract_assoc]⟩
            hom_inv_id := by
              ext
              change r.r ≫ r.i = F.map p
              simp [p, e]
            inv_hom_id := by
              ext
              exact r.retract } }
  have : ((functorExtension₂ C D).obj F).IsEquivalence := {}
  change ((functorExtension₂ C D).obj F ⋙ (toKaroubiEquivalence D).inverse).IsEquivalence
  infer_instance

end KaroubiShiftProps

/-! ### 4. Triangulated `R`-Linear Equivalence from a Dense Fully Faithful Span -/

section SpanEquivalence

variable (R : Type*) [CommRing R]
variable {𝒯 : Type*} [Category* 𝒯] [HasZeroObject 𝒯] [Preadditive 𝒯] [Linear R 𝒯]
  [HasShift 𝒯 ℤ] [∀ n : ℤ, (shiftFunctor 𝒯 n).Additive] [Pretriangulated 𝒯]
variable {𝒟₁ : Type*} [Category* 𝒟₁] [HasZeroObject 𝒟₁] [Preadditive 𝒟₁] [Linear R 𝒟₁]
  [HasBinaryBiproducts 𝒟₁] [IsIdempotentComplete 𝒟₁]
  [HasShift 𝒟₁ ℤ] [∀ n : ℤ, (shiftFunctor 𝒟₁ n).Additive] [Pretriangulated 𝒟₁] [IsTriangulated 𝒟₁]
variable {𝒟₂ : Type*} [Category* 𝒟₂] [HasZeroObject 𝒟₂] [Preadditive 𝒟₂] [Linear R 𝒟₂]
  [HasBinaryBiproducts 𝒟₂] [IsIdempotentComplete 𝒟₂]
  [HasShift 𝒟₂ ℤ] [∀ n : ℤ, (shiftFunctor 𝒟₂ n).Additive] [Pretriangulated 𝒟₂] [IsTriangulated 𝒟₂]

/-- The inverse of an `R`-linear equivalence is `R`-linear. -/
theorem linear_of_equivalence_inverse {A B : Type*} [Category* A] [Category* B]
    [Preadditive A] [Preadditive B] [Linear R A] [Linear R B]
    (e : A ≌ B) [e.functor.Linear R] : e.inverse.Linear R where
  map_smul {X Y} f r := by
    apply e.functor.map_injective
    have h1 := e.counitIso.hom.naturality (r • f)
    have h2 := e.counitIso.hom.naturality f
    dsimp only [Functor.comp_map, Functor.id_map] at h1 h2
    rw [← cancel_mono (e.counitIso.hom.app Y)]
    calc
      e.functor.map (e.inverse.map (r • f)) ≫ e.counitIso.hom.app Y
        = e.counitIso.hom.app X ≫ (r • f) := h1
      _ = r • (e.counitIso.hom.app X ≫ f) := by rw [Linear.comp_smul]
      _ = r • (e.functor.map (e.inverse.map f) ≫ e.counitIso.hom.app Y) := by rw [← h2]
      _ = (r • e.functor.map (e.inverse.map f)) ≫ e.counitIso.hom.app Y := by rw [Linear.smul_comp]
      _ = e.functor.map (r • e.inverse.map f) ≫ e.counitIso.hom.app Y := by
          rw [e.functor.map_smul]

/-- The Karoubi extension `(functorExtension A B).obj F` of an `R`-linear functor is `R`-linear. -/
theorem linear_functorExtension {A B : Type*} [Category* A] [Category* B]
    [Preadditive A] [Preadditive B] [Linear R A] [Linear R B] [IsIdempotentComplete B]
    (F : A ⥤ B) [F.Linear R] : ((functorExtension A B).obj F).Linear R := by
  have : ((functorExtension₂ A B).obj F).Linear R := inferInstance
  have : (toKaroubiEquivalence B).functor.Linear R :=
    inferInstanceAs ((toKaroubi B).Linear R)
  have : (toKaroubiEquivalence B).inverse.Linear R :=
    linear_of_equivalence_inverse R (toKaroubiEquivalence B)
  change ((functorExtension₂ A B).obj F ⋙ (toKaroubiEquivalence B).inverse).Linear R
  infer_instance

/-- Helper assembling the `R`-linear triangulated equivalence `𝒟₁ ≌ 𝒟₂` once the Karoubi
equivalences `E₁, E₂` and their `CommShift` structures are supplied as typeclass instances. -/
private noncomputable def karoubiSpanEquivalenceAux2
    (F₁ : 𝒯 ⥤ 𝒟₁) [F₁.Full] [Functor.CommShift F₁ ℤ] [F₁.IsTriangulated]
    (F₂ : 𝒯 ⥤ 𝒟₂) [Functor.CommShift F₂ ℤ] [F₂.IsTriangulated]
    (hRet₁ : ∀ Y : 𝒟₁, ∃ X : 𝒯, Nonempty (Retract Y (F₁.obj X)))
    (E₁ : Karoubi 𝒯 ≌ 𝒟₁) (E₂ : Karoubi 𝒯 ≌ 𝒟₂)
    [Functor.Linear R E₁.functor] [Functor.Linear R E₂.functor]
    [Functor.CommShift E₁.functor ℤ] [Functor.CommShift E₂.functor ℤ]
    [hCSInv : Functor.CommShift E₁.inverse ℤ] [hCSE₁ : Equivalence.CommShift E₁ ℤ]
    (e₁ : toKaroubi 𝒯 ⋙ E₁.functor ≅ F₁) (e₂ : toKaroubi 𝒯 ⋙ E₂.functor ≅ F₂)
    [NatTrans.CommShift e₁.hom ℤ] [NatTrans.CommShift e₂.hom ℤ] :
    Σ' (eqv : 𝒟₁ ≌ 𝒟₂) (_ : eqv.functor.CommShift ℤ),
      eqv.functor.IsTriangulated ∧ eqv.functor.Linear R := by
  let E : 𝒟₁ ≌ 𝒟₂ := E₁.symm.trans E₂
  have : E₁.inverse.Linear R := linear_of_equivalence_inverse R E₁
  have hLinE : E.functor.Linear R := by
    change (E₁.inverse ⋙ E₂.functor).Linear R
    infer_instance
  have : NatTrans.CommShift e₁.inv ℤ := inferInstance
  have : NatTrans.CommShift E₁.unitIso.hom ℤ := inferInstanceAs (NatTrans.CommShift E₁.unit ℤ)
  have : NatTrans.CommShift E₁.unitIso.inv ℤ := inferInstance
  let eComp : F₁ ⋙ E.functor ≅ F₂ :=
    Functor.isoWhiskerRight e₁.symm E.functor ≪≫
      Functor.associator (toKaroubi 𝒯) E₁.functor (E₁.inverse ⋙ E₂.functor) ≪≫
      Functor.isoWhiskerLeft (toKaroubi 𝒯)
        ((Functor.associator E₁.functor E₁.inverse E₂.functor).symm ≪≫
          Functor.isoWhiskerRight E₁.unitIso.symm E₂.functor ≪≫ E₂.functor.leftUnitor) ≪≫
      e₂
  have : NatTrans.CommShift eComp.hom ℤ := by
    dsimp only [eComp, Iso.trans_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
      Iso.symm_hom]
    infer_instance
  have hTriE : E.functor.IsTriangulated :=
    { map_distinguished := fun T hT ↦ by
        obtain ⟨U₁, ⟨r₁⟩⟩ := hRet₁ T.obj₁
        obtain ⟨U₂, ⟨r₂⟩⟩ := hRet₁ T.obj₂
        obtain ⟨X', ⟨iso₁⟩⟩ := exists_biprod_iso_of_retract r₁
        obtain ⟨Y', ⟨iso₂⟩⟩ := exists_biprod_iso_of_retract r₂
        let T₂ : Triangle 𝒟₁ := (contractibleTriangle X').rotate
        let T₃ : Triangle 𝒟₁ := Triangle.mk (0 : (0 : 𝒟₁) ⟶ Y') (𝟙 Y') 0
        have hT₂ : T₂ ∈ distTriang 𝒟₁ :=
          rot_of_distTriang _ (contractible_distinguished X')
        have hT₃ : T₃ ∈ distTriang 𝒟₁ := contractible_distinguished₁ Y'
        let Tbig : Triangle 𝒟₁ := biprodTriangle (biprodTriangle T T₂) T₃
        have hTbig : Tbig ∈ distTriang 𝒟₁ :=
          biprodTriangle_distinguished (biprodTriangle_distinguished hT hT₂) hT₃
        let eBig₁ : F₁.obj U₁ ≅ Tbig.obj₁ :=
          iso₁.symm ≪≫ (biprodZeroRightIso (T.obj₁ ⊞ X')).symm
        let eBig₂ : F₁.obj U₂ ≅ Tbig.obj₂ :=
          iso₂.symm ≪≫ biprod.mapIso (biprodZeroRightIso T.obj₂).symm (Iso.refl Y')
        obtain ⟨u, hu⟩ := F₁.map_surjective (eBig₁.hom ≫ Tbig.mor₁ ≫ eBig₂.inv)
        obtain ⟨W, g₂, g₃, hTu⟩ := distinguished_cocone_triangle u
        let T_𝒯 : Triangle 𝒯 := Triangle.mk u g₂ g₃
        change T_𝒯 ∈ distTriang 𝒯 at hTu
        have hIsoBig : F₁.mapTriangle.obj T_𝒯 ≅ Tbig :=
          isoTriangleOfIso₁₂ (F₁.mapTriangle.obj T_𝒯) Tbig
            (F₁.map_distinguished T_𝒯 hTu) hTbig eBig₁ eBig₂ (by simp [T_𝒯, hu])
        have hRetBig : Retract T Tbig :=
          (retractLeftBiprodTriangle T T₂).trans
            (retractLeftBiprodTriangle (biprodTriangle T T₂) T₃)
        have hRetE : Retract (E.functor.mapTriangle.obj T) (F₂.mapTriangle.obj T_𝒯) :=
          ((hRetBig.trans hIsoBig.symm.retract).map E.functor.mapTriangle).trans
            (((Functor.mapTriangleCompIso F₁ E.functor).symm.app T_𝒯 ≪≫
              (Functor.mapTriangleIso eComp).app T_𝒯).retract)
        exact distinguished_of_retract hRetE (F₂.map_distinguished T_𝒯 hTu) }
  exact ⟨E, inferInstance, hTriE, hLinE⟩

private noncomputable def karoubiSpanEquivalenceAux1
    (F₁ : 𝒯 ⥤ 𝒟₁) [F₁.Full] [Functor.CommShift F₁ ℤ] [F₁.IsTriangulated]
    (F₂ : 𝒯 ⥤ 𝒟₂) [Functor.CommShift F₂ ℤ] [F₂.IsTriangulated]
    (hRet₁ : ∀ Y : 𝒟₁, ∃ X : 𝒯, Nonempty (Retract Y (F₁.obj X)))
    (E₁ : Karoubi 𝒯 ≌ 𝒟₁) (E₂ : Karoubi 𝒯 ≌ 𝒟₂)
    [hLin₁ : Functor.Linear R E₁.functor] [hLin₂ : Functor.Linear R E₂.functor]
    [hCS₁ : Functor.CommShift E₁.functor ℤ] [hCS₂ : Functor.CommShift E₂.functor ℤ]
    (e₁ : toKaroubi 𝒯 ⋙ E₁.functor ≅ F₁) (e₂ : toKaroubi 𝒯 ⋙ E₂.functor ≅ F₂)
    [hNT₁ : NatTrans.CommShift e₁.hom ℤ] [hNT₂ : NatTrans.CommShift e₂.hom ℤ] :
    Σ' (eqv : 𝒟₁ ≌ 𝒟₂) (_ : eqv.functor.CommShift ℤ),
      eqv.functor.IsTriangulated ∧ eqv.functor.Linear R :=
  karoubiSpanEquivalenceAux2 R F₁ F₂ hRet₁ E₁ E₂
    (hCSInv := E₁.commShiftInverse ℤ) (hCSE₁ := E₁.commShift_of_functor ℤ) e₁ e₂

/-- Given a span of fully faithful `R`-linear triangulated functors `F₁ : 𝒯 ⥤ 𝒟₁` and
`F₂ : 𝒯 ⥤ 𝒟₂` into idempotent-complete `R`-linear triangulated categories with binary biproducts,
such that `F₁.obj g` and `F₂.obj g` are classical triangulated generators, the Karoubi extensions
produce an `R`-linear triangulated equivalence `𝒟₁ ≌ 𝒟₂`. -/
noncomputable def karoubiSpanEquivalence
    (F₁ : 𝒯 ⥤ 𝒟₁) [F₁.Full] [F₁.Faithful] [Functor.Linear R F₁] [Functor.CommShift F₁ ℤ]
    [F₁.IsTriangulated]
    (F₂ : 𝒯 ⥤ 𝒟₂) [F₂.Full] [F₂.Faithful] [Functor.Linear R F₂] [Functor.CommShift F₂ ℤ]
    [F₂.IsTriangulated]
    (g : 𝒯)
    (hg₁ : (ObjectProperty.singleton (F₁.obj g)).IsClassicalTriangulatedGenerator)
    (hg₂ : (ObjectProperty.singleton (F₂.obj g)).IsClassicalTriangulatedGenerator) :
    Σ' (eqv : 𝒟₁ ≌ 𝒟₂) (_ : eqv.functor.CommShift ℤ),
      eqv.functor.IsTriangulated ∧ eqv.functor.Linear R :=
  have hRet₁ : ∀ Y : 𝒟₁, ∃ X : 𝒯, Nonempty (Retract Y (F₁.obj X)) :=
    exists_retract_of_full_triangulated_generator F₁ g hg₁
  have hRet₂ : ∀ Y : 𝒟₂, ∃ X : 𝒯, Nonempty (Retract Y (F₂.obj X)) :=
    exists_retract_of_full_triangulated_generator F₂ g hg₂
  have _ : ((functorExtension 𝒯 𝒟₁).obj F₁).IsEquivalence :=
    isEquivalence_functorExtension F₁ hRet₁
  have _ : ((functorExtension 𝒯 𝒟₂).obj F₂).IsEquivalence :=
    isEquivalence_functorExtension F₂ hRet₂
  karoubiSpanEquivalenceAux1 R F₁ F₂ hRet₁
    ((functorExtension 𝒯 𝒟₁).obj F₁).asEquivalence
    ((functorExtension 𝒯 𝒟₂).obj F₂).asEquivalence
    (hLin₁ := linear_functorExtension R F₁)
    (hLin₂ := linear_functorExtension R F₂)
    (hCS₁ := commShiftFunctorExtension F₁)
    (hCS₂ := commShiftFunctorExtension F₂)
    (functorExtensionCompToKaroubiIso F₁)
    (functorExtensionCompToKaroubiIso F₂)
    (hNT₁ := natTransCommShift_functorExtensionCompToKaroubiIso F₁)
    (hNT₂ := natTransCommShift_functorExtensionCompToKaroubiIso F₂)

end SpanEquivalence

end TauCeti
