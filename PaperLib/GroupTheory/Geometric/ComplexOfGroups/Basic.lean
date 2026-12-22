module

public import PaperLib.GroupTheory.Geometric.ComplexOfGroups.Scwol
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.SingleObj

/-!
# Complexes of Groups and Bridson--Haefliger Categories

This module formalizes Bridson--Haefliger complexes of groups over a scwol, morphisms and
isomorphisms of complexes of groups, the Bridson--Haefliger (B.H.) category `CΛ`, the
canonical bijection between morphisms of complexes of groups and functors between their
B.H. categories, the complex of groups `Θ(G)` over the trivial scwol, and the identifications
of local full subcategories `S_σ` with `CΘ(Aut(σ))`, `CΘ(G_σ)`, and `SingleObj G_σ`.

## Main declarations

- `GeometricGroupTheory.ComplexOfGroups`: a complex of groups over a scwol `X`.
- `GeometricGroupTheory.ComplexOfGroups.Hom`, `GeometricGroupTheory.ComplexOfGroups.Iso`:
  morphisms and isomorphisms of complexes of groups.
- `GeometricGroupTheory.ComplexOfGroups.Hom.IsInjectiveOnLocalGroups`: injectivity on local groups.
- `GeometricGroupTheory.ComplexOfGroups.BHCategory`: the Bridson--Haefliger category `CΛ`.
- `GeometricGroupTheory.ComplexOfGroups.homEquivBHFunctor`: bijection between morphisms
  `Λ → Λ'` and functors `CΛ ⥤ CΛ'`.
- `GeometricGroupTheory.ComplexOfGroups.ofGroup`: the complex of groups `Θ(G)` over the
  trivial scwol.
- `GeometricGroupTheory.ComplexOfGroups.bhToHat`,
  `GeometricGroupTheory.ComplexOfGroups.bhOfGroupEquivSingleObj`: isomorphism
  `CΘ(G) ≃ SingleObj G`.
- `GeometricGroupTheory.ComplexOfGroups.localSubcategory`,
  `GeometricGroupTheory.ComplexOfGroups.localSubcategoryToBHLocal`,
  `GeometricGroupTheory.ComplexOfGroups.localSubcategoryEquivSingleObj`: the full
  subcategory `S_σ` over `σ` and its identifications with `CΘ(Aut(σ))`, `CΘ(G_σ)`, and
  `SingleObj G_σ`.

## References

* Joshua L. Faber, *Sheaves over complexes of groups and developability*, arXiv:2202.05899
  (2022) (source licensed under CC BY 4.0).
-/

universe u v w u' v' w'

open CategoryTheory

namespace GeometricGroupTheory

public section

/-- A complex of groups `Λ = (X, G_σ, ψ_a, g_{a,b})` over a scwol `X`, normalized on identity
arrows so that `ψ_{𝟙 σ} = id` and `g_{𝟙 τ, a} = g_{a, 𝟙 σ} = 1`. -/
structure ComplexOfGroups (X : Type u) [Category.{v} X] [IsScwol X] where
  /-- The local group `G_σ` at each object `σ` of `X`. -/
  localGroup : X → Type w
  /-- Group structure on each local group `G_σ`. -/
  instGroup : ∀ σ : X, Group (localGroup σ)
  /-- Structure homomorphism `ψ_a : G_{i(a)} →* G_{t(a)}` attached to each arrow `a : σ ⟶ τ`. -/
  hom : ∀ {σ τ : X}, (σ ⟶ τ) → (localGroup σ →* localGroup τ)
  /-- Every structure homomorphism `ψ_a` is injective. -/
  hom_injective : ∀ {σ τ : X} (a : σ ⟶ τ), Function.Injective (hom a)
  /-- Normalization on identity arrows: `ψ_{𝟙 σ} = id`. -/
  hom_id : ∀ σ : X, hom (𝟙 σ) = MonoidHom.id (localGroup σ)
  /-- Twisting element `g_{a,b} ∈ G_{t(a)}` for composable arrows `b : σ ⟶ τ`, `a : τ ⟶ ρ`. -/
  twist : ∀ {σ τ ρ : X}, (τ ⟶ ρ) → (σ ⟶ τ) → localGroup ρ
  /-- Left unit normalization for twisting elements: `g_{𝟙 τ, a} = 1`. -/
  twist_id_left : ∀ {σ τ : X} (a : σ ⟶ τ), twist (𝟙 τ) a = 1
  /-- Right unit normalization for twisting elements: `g_{a, 𝟙 σ} = 1`. -/
  twist_id_right : ∀ {σ τ : X} (a : σ ⟶ τ), twist a (𝟙 σ) = 1
  /-- Conjugation compatibility: `Ad(g_{a,b})(ψ_{b ≫ a}(g)) = ψ_a(ψ_b(g))`. -/
  hom_comp : ∀ {σ τ ρ : X} (a : τ ⟶ ρ) (b : σ ⟶ τ) (g : localGroup σ),
    twist a b * hom (b ≫ a) g * (twist a b)⁻¹ = hom a (hom b g)
  /-- Cocycle condition: `ψ_a(g_{b,c}) g_{a, c ≫ b} = g_{a,b} g_{b ≫ a, c}`. -/
  cocycle : ∀ {σ τ ρ η : X} (a : ρ ⟶ η) (b : τ ⟶ ρ) (c : σ ⟶ τ),
    hom a (twist b c) * twist a (c ≫ b) = twist a b * twist (b ≫ a) c

attribute [instance] ComplexOfGroups.instGroup

namespace ComplexOfGroups

variable {X : Type u} [Category.{v} X] [IsScwol X]
variable {Y : Type u'} [Category.{v'} Y] [IsScwol Y]

@[simp]
theorem hom_id_apply (Λ : ComplexOfGroups.{u, v, w} X) (σ : X) (g : Λ.localGroup σ) :
    Λ.hom (𝟙 σ) g = g := by
  rw [Λ.hom_id σ]
  rfl

theorem twist_mul_hom_comp (Λ : ComplexOfGroups.{u, v, w} X) {σ τ ρ : X}
    (a : τ ⟶ ρ) (b : σ ⟶ τ) (g : Λ.localGroup σ) :
    Λ.twist a b * Λ.hom (b ≫ a) g = Λ.hom a (Λ.hom b g) * Λ.twist a b := by
  have h := Λ.hom_comp a b g
  calc
    Λ.twist a b * Λ.hom (b ≫ a) g
        = (Λ.twist a b * Λ.hom (b ≫ a) g * (Λ.twist a b)⁻¹) * Λ.twist a b := by
          simp [mul_assoc]
    _ = Λ.hom a (Λ.hom b g) * Λ.twist a b := by rw [h]

/-! ### Morphisms and isomorphisms of complexes of groups -/

/-- A (possibly degenerate) morphism `φ = (f, φ_σ, φ(a)) : Λ → Λ'` of complexes of groups
over a functor `f : X ⥤ Y` of scwols (Bridson--Haefliger III.C.2.4). -/
structure Hom (Λ : ComplexOfGroups.{u, v, w} X) (Λ' : ComplexOfGroups.{u', v', w'} Y) where
  /-- Underlying morphism (functor) of scwols `f : X ⥤ Y`. -/
  scwolFunctor : X ⥤ Y
  /-- Local group homomorphism `φ_σ : G_σ →* G'_{f(σ)}`. -/
  localHom : ∀ σ : X, Λ.localGroup σ →* Λ'.localGroup (scwolFunctor.obj σ)
  /-- Arrow element `φ(a) ∈ G'_{t(f(a))}` for each arrow `a : σ ⟶ τ`. -/
  elem : ∀ {σ τ : X}, (σ ⟶ τ) → Λ'.localGroup (scwolFunctor.obj τ)
  /-- Conjugation compatibility: `Ad(φ(a))(ψ'_{f(a)}(φ_{i(a)}(g))) = φ_{t(a)}(ψ_a(g))`. -/
  ad_eq : ∀ {σ τ : X} (a : σ ⟶ τ) (g : Λ.localGroup σ),
    elem a * Λ'.hom (scwolFunctor.map a) (localHom σ g) * (elem a)⁻¹ =
      localHom τ (Λ.hom a g)
  /-- Composition compatibility:
  `φ_{t(a)}(g_{a,b}) φ(b ≫ a) = φ(a) ψ'_{f(a)}(φ(b)) g'_{f(a), f(b)}`. -/
  comp_eq : ∀ {σ τ ρ : X} (a : τ ⟶ ρ) (b : σ ⟶ τ),
    localHom ρ (Λ.twist a b) * elem (b ≫ a) =
      elem a * Λ'.hom (scwolFunctor.map a) (elem b) *
        Λ'.twist (scwolFunctor.map a) (scwolFunctor.map b)

namespace Hom

variable {Λ : ComplexOfGroups.{u, v, w} X} {Λ' : ComplexOfGroups.{u', v', w'} Y}

/-- Every morphism of complexes of groups automatically sends identity arrows to `1`. -/
@[simp]
theorem elem_id (φ : Λ.Hom Λ') (σ : X) : φ.elem (𝟙 σ) = 1 := by
  have h := φ.comp_eq (𝟙 σ) (𝟙 σ)
  rw [Category.comp_id, Λ.twist_id_left, map_one, one_mul,
    φ.scwolFunctor.map_id, Λ'.hom_id_apply, Λ'.twist_id_left, mul_one] at h
  simpa [mul_assoc] using congrArg (· * (φ.elem (𝟙 σ))⁻¹) h.symm

theorem elem_mul_hom_localHom (φ : Λ.Hom Λ') {σ τ : X} (a : σ ⟶ τ) (g : Λ.localGroup σ) :
    φ.elem a * Λ'.hom (φ.scwolFunctor.map a) (φ.localHom σ g) =
      φ.localHom τ (Λ.hom a g) * φ.elem a := by
  have h := φ.ad_eq a g
  calc
    φ.elem a * Λ'.hom (φ.scwolFunctor.map a) (φ.localHom σ g)
        = (φ.elem a * Λ'.hom (φ.scwolFunctor.map a) (φ.localHom σ g) * (φ.elem a)⁻¹) *
            φ.elem a := by simp [mul_assoc]
    _ = φ.localHom τ (Λ.hom a g) * φ.elem a := by rw [h]

/-- A morphism of complexes of groups is injective on local groups if every local homomorphism
`φ_σ` is injective. -/
def IsInjectiveOnLocalGroups (φ : Λ.Hom Λ') : Prop :=
  ∀ σ : X, Function.Injective (φ.localHom σ)

theorem isInjectiveOnLocalGroups_iff (φ : Λ.Hom Λ') :
    φ.IsInjectiveOnLocalGroups ↔ ∀ σ : X, Function.Injective (φ.localHom σ) :=
  Iff.rfl

/-- Extensionality for morphisms of complexes of groups with equal underlying scwol functors. -/
theorem ext {φ ψ : Λ.Hom Λ'}
    (hf : φ.scwolFunctor = ψ.scwolFunctor)
    (hl : ∀ σ : X, ∀ g : Λ.localGroup σ,
      HEq (φ.localHom σ g) (ψ.localHom σ g))
    (he : ∀ {σ τ : X} (a : σ ⟶ τ), HEq (φ.elem a) (ψ.elem a)) : φ = ψ := by
  cases φ with
  | mk f₁ l₁ e₁ _ _ =>
    cases ψ with
    | mk f₂ l₂ e₂ _ _ =>
      dsimp only at hf hl he
      subst hf
      have hl' : l₁ = l₂ := by
        funext σ
        ext g
        exact eq_of_heq (hl σ g)
      have he' : @e₁ = @e₂ := by
        funext σ τ a
        exact eq_of_heq (he a)
      subst hl'
      subst he'
      rfl

/-- Identity morphism of a complex of groups. -/
@[expose]
def id (Λ : ComplexOfGroups.{u, v, w} X) : Λ.Hom Λ where
  scwolFunctor := 𝟭 X
  localHom σ := MonoidHom.id (Λ.localGroup σ)
  elem _ := 1
  ad_eq _ _ := by simp
  comp_eq _ _ := by simp

/-- Composition of morphisms of complexes of groups. -/
@[expose]
def comp {Z : Type*} [Category Z] [IsScwol Z] {Λ'' : ComplexOfGroups Z}
    (φ : Λ.Hom Λ') (ψ : Λ'.Hom Λ'') : Λ.Hom Λ'' where
  scwolFunctor := φ.scwolFunctor ⋙ ψ.scwolFunctor
  localHom σ := (ψ.localHom (φ.scwolFunctor.obj σ)).comp (φ.localHom σ)
  elem a := ψ.localHom _ (φ.elem a) * ψ.elem (φ.scwolFunctor.map a)
  ad_eq {σ τ} a g := by
    have hψ := ψ.ad_eq (φ.scwolFunctor.map a) (φ.localHom σ g)
    have hφ := φ.ad_eq a g
    calc
      (ψ.localHom (φ.scwolFunctor.obj τ) (φ.elem a) * ψ.elem (φ.scwolFunctor.map a)) *
          Λ''.hom (ψ.scwolFunctor.map (φ.scwolFunctor.map a))
            (ψ.localHom (φ.scwolFunctor.obj σ) (φ.localHom σ g)) *
          (ψ.localHom (φ.scwolFunctor.obj τ) (φ.elem a) * ψ.elem (φ.scwolFunctor.map a))⁻¹
          = ψ.localHom _ (φ.elem a) *
              (ψ.elem (φ.scwolFunctor.map a) *
                Λ''.hom (ψ.scwolFunctor.map (φ.scwolFunctor.map a))
                  (ψ.localHom (φ.scwolFunctor.obj σ) (φ.localHom σ g)) *
                (ψ.elem (φ.scwolFunctor.map a))⁻¹) *
              (ψ.localHom _ (φ.elem a))⁻¹ := by
            simp [mul_assoc]
      _ = ψ.localHom _ (φ.elem a) *
            ψ.localHom _ (Λ'.hom (φ.scwolFunctor.map a) (φ.localHom σ g)) *
            (ψ.localHom _ (φ.elem a))⁻¹ := by rw [hψ]
      _ = ψ.localHom _ (φ.elem a * Λ'.hom (φ.scwolFunctor.map a) (φ.localHom σ g) *
            (φ.elem a)⁻¹) := by simp [map_mul, map_inv]
      _ = ψ.localHom _ (φ.localHom τ (Λ.hom a g)) := by rw [hφ]
  comp_eq {σ τ ρ} a b := by
    have hφ := φ.comp_eq a b
    have hψ_comp := ψ.comp_eq (φ.scwolFunctor.map a) (φ.scwolFunctor.map b)
    have hψ_ad := ψ.elem_mul_hom_localHom (φ.scwolFunctor.map a) (φ.elem b)
    dsimp only [Functor.comp_obj, Functor.comp_map, MonoidHom.comp_apply]
    calc
      ψ.localHom (φ.scwolFunctor.obj ρ) (φ.localHom ρ (Λ.twist a b)) *
          (ψ.localHom (φ.scwolFunctor.obj ρ) (φ.elem (b ≫ a)) *
            ψ.elem (φ.scwolFunctor.map (b ≫ a)))
          = ψ.localHom _ (φ.localHom ρ (Λ.twist a b) * φ.elem (b ≫ a)) *
              ψ.elem (φ.scwolFunctor.map b ≫ φ.scwolFunctor.map a) := by
            rw [← mul_assoc, ← map_mul, φ.scwolFunctor.map_comp]
      _ = ψ.localHom _ (φ.elem a * Λ'.hom (φ.scwolFunctor.map a) (φ.elem b) *
            Λ'.twist (φ.scwolFunctor.map a) (φ.scwolFunctor.map b)) *
            ψ.elem (φ.scwolFunctor.map b ≫ φ.scwolFunctor.map a) := by rw [hφ]
      _ = ψ.localHom _ (φ.elem a) *
            ψ.localHom _ (Λ'.hom (φ.scwolFunctor.map a) (φ.elem b)) *
            (ψ.localHom _ (Λ'.twist (φ.scwolFunctor.map a) (φ.scwolFunctor.map b)) *
              ψ.elem (φ.scwolFunctor.map b ≫ φ.scwolFunctor.map a)) := by
            simp [map_mul, mul_assoc]
      _ = ψ.localHom _ (φ.elem a) *
            ψ.localHom _ (Λ'.hom (φ.scwolFunctor.map a) (φ.elem b)) *
            (ψ.elem (φ.scwolFunctor.map a) *
              Λ''.hom (ψ.scwolFunctor.map (φ.scwolFunctor.map a)) (ψ.elem (φ.scwolFunctor.map b)) *
              Λ''.twist (ψ.scwolFunctor.map (φ.scwolFunctor.map a))
                (ψ.scwolFunctor.map (φ.scwolFunctor.map b))) := by rw [hψ_comp]
      _ = ψ.localHom _ (φ.elem a) *
            (ψ.localHom _ (Λ'.hom (φ.scwolFunctor.map a) (φ.elem b)) *
              ψ.elem (φ.scwolFunctor.map a)) *
            Λ''.hom (ψ.scwolFunctor.map (φ.scwolFunctor.map a)) (ψ.elem (φ.scwolFunctor.map b)) *
            Λ''.twist (ψ.scwolFunctor.map (φ.scwolFunctor.map a))
              (ψ.scwolFunctor.map (φ.scwolFunctor.map b)) := by simp [mul_assoc]
      _ = ψ.localHom _ (φ.elem a) *
            (ψ.elem (φ.scwolFunctor.map a) *
              Λ''.hom (ψ.scwolFunctor.map (φ.scwolFunctor.map a))
                (ψ.localHom (φ.scwolFunctor.obj τ) (φ.elem b))) *
            Λ''.hom (ψ.scwolFunctor.map (φ.scwolFunctor.map a)) (ψ.elem (φ.scwolFunctor.map b)) *
            Λ''.twist (ψ.scwolFunctor.map (φ.scwolFunctor.map a))
              (ψ.scwolFunctor.map (φ.scwolFunctor.map b)) := by rw [← hψ_ad]
      _ = ψ.localHom _ (φ.elem a) * ψ.elem (φ.scwolFunctor.map a) *
            Λ''.hom (ψ.scwolFunctor.map (φ.scwolFunctor.map a))
              (ψ.localHom _ (φ.elem b) * ψ.elem (φ.scwolFunctor.map b)) *
            Λ''.twist (ψ.scwolFunctor.map (φ.scwolFunctor.map a))
              (ψ.scwolFunctor.map (φ.scwolFunctor.map b)) := by
            simp [map_mul, mul_assoc]

@[simp]
theorem id_scwolFunctor (Λ : ComplexOfGroups.{u, v, w} X) :
    (id Λ).scwolFunctor = 𝟭 X := by
  dsimp only [id]

@[simp]
theorem id_localHom (Λ : ComplexOfGroups.{u, v, w} X) (σ : X) :
    (id Λ).localHom σ = MonoidHom.id (Λ.localGroup σ) := by
  dsimp only [id]

@[simp]
theorem id_elem (Λ : ComplexOfGroups.{u, v, w} X) {σ τ : X} (a : σ ⟶ τ) :
    (id Λ).elem a = 1 := by
  dsimp only [id]; rfl

@[simp]
theorem comp_scwolFunctor {Z : Type*} [Category Z] [IsScwol Z] {Λ'' : ComplexOfGroups Z}
    (φ : Λ.Hom Λ') (ψ : Λ'.Hom Λ'') :
    (φ.comp ψ).scwolFunctor = φ.scwolFunctor ⋙ ψ.scwolFunctor := by
  dsimp only [comp]

@[simp]
theorem comp_localHom {Z : Type*} [Category Z] [IsScwol Z] {Λ'' : ComplexOfGroups Z}
    (φ : Λ.Hom Λ') (ψ : Λ'.Hom Λ'') (σ : X) :
    (φ.comp ψ).localHom σ = (ψ.localHom (φ.scwolFunctor.obj σ)).comp (φ.localHom σ) := by
  dsimp only [comp]

@[simp]
theorem comp_elem {Z : Type*} [Category Z] [IsScwol Z] {Λ'' : ComplexOfGroups Z}
    (φ : Λ.Hom Λ') (ψ : Λ'.Hom Λ'') {σ τ : X} (a : σ ⟶ τ) :
    (φ.comp ψ).elem a = ψ.localHom _ (φ.elem a) * ψ.elem (φ.scwolFunctor.map a) := by
  dsimp only [comp]

/-- Composition with an injective-on-local-groups morphism preserves injectivity on local groups. -/
theorem IsInjectiveOnLocalGroups.comp {Z : Type*} [Category Z] [IsScwol Z]
    {Λ'' : ComplexOfGroups Z} {φ : Λ.Hom Λ'} {ψ : Λ'.Hom Λ''}
    (hφ : φ.IsInjectiveOnLocalGroups) (hψ : ψ.IsInjectiveOnLocalGroups) :
    (φ.comp ψ).IsInjectiveOnLocalGroups :=
  fun σ => (hψ (φ.scwolFunctor.obj σ)).comp (hφ σ)

end Hom

/-- An isomorphism between two complexes of groups consists of mutually inverse morphisms. -/
structure Iso (Λ : ComplexOfGroups.{u, v, w} X) (Λ' : ComplexOfGroups.{u', v', w'} Y) where
  /-- Forward morphism `Λ → Λ'`. -/
  hom : Λ.Hom Λ'
  /-- Inverse morphism `Λ' → Λ`. -/
  inv : Λ'.Hom Λ
  /-- `hom ∘ inv = id`. -/
  hom_inv_id : hom.comp inv = Hom.id Λ
  /-- `inv ∘ hom = id`. -/
  inv_hom_id : inv.comp hom = Hom.id Λ'

namespace Iso

/-- Reflexivity of isomorphism of complexes of groups. -/
def refl (Λ : ComplexOfGroups.{u, v, w} X) : Λ.Iso Λ where
  hom := Hom.id Λ
  inv := Hom.id Λ
  hom_inv_id := Hom.ext (by rfl) (fun _ _ => HEq.rfl) (fun _ => by simp [Hom.comp, Hom.id])
  inv_hom_id := Hom.ext (by rfl) (fun _ _ => HEq.rfl) (fun _ => by simp [Hom.comp, Hom.id])

/-- Symmetry of isomorphism of complexes of groups. -/
def symm {Λ : ComplexOfGroups.{u, v, w} X} {Λ' : ComplexOfGroups.{u', v', w'} Y}
    (e : Λ.Iso Λ') : Λ'.Iso Λ where
  hom := e.inv
  inv := e.hom
  hom_inv_id := e.inv_hom_id
  inv_hom_id := e.hom_inv_id

/-- The forward morphism of an isomorphism of complexes of groups is injective on local groups. -/
theorem hom_isInjectiveOnLocalGroups {Λ : ComplexOfGroups.{u, v, w} X}
    {Λ' : ComplexOfGroups.{u', v', w'} Y} (e : Λ.Iso Λ') :
    e.hom.IsInjectiveOnLocalGroups := by
  intro σ g₁ g₂ h
  have h1 : HEq ((e.hom.comp e.inv).localHom σ g₁) g₁ := by
    rw [e.hom_inv_id]; rfl
  have h2 : HEq ((e.hom.comp e.inv).localHom σ g₂) g₂ := by
    rw [e.hom_inv_id]; rfl
  have h12 : (e.hom.comp e.inv).localHom σ g₁ = (e.hom.comp e.inv).localHom σ g₂ :=
    congrArg (e.inv.localHom (e.hom.scwolFunctor.obj σ)) h
  exact eq_of_heq (h1.symm.trans (h12 ▸ h2))

end Iso

/-! ### The Bridson--Haefliger category `CΛ` -/

/-- Objects of the Bridson--Haefliger (B.H.) category `CΛ` associated to a complex of groups `Λ`. -/
structure BHCategory (Λ : ComplexOfGroups.{u, v, w} X) where
  /-- Underlying object of the base scwol `X`. -/
  obj : X

/-- Morphisms in the B.H. category `CΛ`: pairs `(a, g)` where `a : σ ⟶ τ` is an arrow in `X`
and `g ∈ G_τ = G_{t(a)}`. -/
structure BHHom {Λ : ComplexOfGroups.{u, v, w} X} (σ τ : BHCategory Λ) where
  /-- Underlying scwol arrow `a : σ.obj ⟶ τ.obj`. -/
  arrow : σ.obj ⟶ τ.obj
  /-- Local group element `g ∈ G_{τ.obj}`. -/
  elem : Λ.localGroup τ.obj

namespace BHHom

variable {Λ : ComplexOfGroups.{u, v, w} X}

@[ext]
theorem ext {σ τ : BHCategory Λ} {f₁ f₂ : BHHom σ τ}
    (ha : f₁.arrow = f₂.arrow) (hg : f₁.elem = f₂.elem) : f₁ = f₂ := by
  cases f₁; cases f₂; simp_all

end BHHom

instance instCategoryBHCategory (Λ : ComplexOfGroups.{u, v, w} X) :
    Category.{max v w} (BHCategory Λ) where
  Hom σ τ := BHHom σ τ
  id σ := ⟨𝟙 σ.obj, 1⟩
  comp f g := ⟨f.arrow ≫ g.arrow, g.elem * Λ.hom g.arrow f.elem * Λ.twist g.arrow f.arrow⟩
  id_comp f := by
    apply BHHom.ext
    · exact Category.id_comp f.arrow
    · simp [Λ.twist_id_right]
  comp_id f := by
    apply BHHom.ext
    · exact Category.comp_id f.arrow
    · simp [Λ.twist_id_left]
  assoc f g h := by
    apply BHHom.ext
    · exact Category.assoc f.arrow g.arrow h.arrow
    · change (h.elem * Λ.hom h.arrow (g.elem * Λ.hom g.arrow f.elem * Λ.twist g.arrow f.arrow) *
          Λ.twist h.arrow (f.arrow ≫ g.arrow)) =
        ((h.elem * Λ.hom h.arrow g.elem * Λ.twist h.arrow g.arrow) *
          Λ.hom (g.arrow ≫ h.arrow) f.elem *
          Λ.twist (g.arrow ≫ h.arrow) f.arrow)
      simp only [map_mul, mul_assoc]
      rw [Λ.cocycle h.arrow g.arrow f.arrow]
      have htw := Λ.twist_mul_hom_comp h.arrow g.arrow f.elem
      calc
        h.elem * (Λ.hom h.arrow g.elem * (Λ.hom h.arrow (Λ.hom g.arrow f.elem) *
            (Λ.twist h.arrow g.arrow * Λ.twist (g.arrow ≫ h.arrow) f.arrow)))
            = h.elem * (Λ.hom h.arrow g.elem *
                ((Λ.hom h.arrow (Λ.hom g.arrow f.elem) * Λ.twist h.arrow g.arrow) *
                  Λ.twist (g.arrow ≫ h.arrow) f.arrow)) := by simp [mul_assoc]
        _ = h.elem * (Λ.hom h.arrow g.elem *
                ((Λ.twist h.arrow g.arrow * Λ.hom (g.arrow ≫ h.arrow) f.elem) *
                  Λ.twist (g.arrow ≫ h.arrow) f.arrow)) := by rw [← htw]
        _ = h.elem * (Λ.hom h.arrow g.elem * (Λ.twist h.arrow g.arrow *
              (Λ.hom (g.arrow ≫ h.arrow) f.elem * Λ.twist (g.arrow ≫ h.arrow) f.arrow))) := by
            simp [mul_assoc]

namespace BHCategory

variable {Λ : ComplexOfGroups.{u, v, w} X}

@[simp]
theorem id_arrow (σ : BHCategory Λ) : (𝟙 σ : σ ⟶ σ).arrow = 𝟙 σ.obj := rfl

@[simp]
theorem id_elem (σ : BHCategory Λ) : (𝟙 σ : σ ⟶ σ).elem = 1 := rfl

@[simp]
theorem comp_arrow {σ τ ρ : BHCategory Λ} (f : σ ⟶ τ) (g : τ ⟶ ρ) :
    (f ≫ g).arrow = f.arrow ≫ g.arrow := rfl

@[simp]
theorem comp_elem {σ τ ρ : BHCategory Λ} (f : σ ⟶ τ) (g : τ ⟶ ρ) :
    (f ≫ g).elem = g.elem * Λ.hom g.arrow f.elem * Λ.twist g.arrow f.arrow := rfl

/-- Construct a morphism `(a, g) : mk σ ⟶ mk τ` in `CΛ` from a scwol arrow `a : σ ⟶ τ`
and a local group element `g ∈ G_τ`. -/
def mkHom {σ τ : X} (a : σ ⟶ τ) (g : Λ.localGroup τ) :
    (mk σ : BHCategory Λ) ⟶ mk τ :=
  ⟨a, g⟩

@[simp]
theorem mkHom_arrow {σ τ : X} (a : σ ⟶ τ) (g : Λ.localGroup τ) :
    (mkHom (Λ := Λ) a g).arrow = a := by
  dsimp only [mkHom]

@[simp]
theorem mkHom_elem {σ τ : X} (a : σ ⟶ τ) (g : Λ.localGroup τ) :
    (mkHom (Λ := Λ) a g).elem = g := by
  dsimp only [mkHom]

/-- Every morphism `f : σ ⟶ τ` in `CΛ` equals `mkHom f.arrow f.elem`. -/
theorem hom_eq_mkHom {σ τ : BHCategory Λ} (f : σ ⟶ τ) :
    f = mkHom f.arrow f.elem := by
  cases σ; cases τ
  apply BHHom.ext <;> simp

/-- Embed a local group element `g ∈ G_σ` as the endomorphism `(g, 𝟙_σ)` in `CΛ`. -/
def localHom (σ : X) (g : Λ.localGroup σ) : (mk σ : BHCategory Λ) ⟶ mk σ :=
  ⟨𝟙 σ, g⟩

@[simp]
theorem localHom_arrow (σ : X) (g : Λ.localGroup σ) :
    (localHom (Λ := Λ) σ g).arrow = 𝟙 σ := by
  dsimp only [localHom]

@[simp]
theorem localHom_elem (σ : X) (g : Λ.localGroup σ) :
    (localHom (Λ := Λ) σ g).elem = g := by
  dsimp only [localHom]

/-- Embed a scwol arrow `a : σ ⟶ τ` as the morphism `(1, a)` in `CΛ`. -/
def arrowHom {σ τ : X} (a : σ ⟶ τ) : (mk σ : BHCategory Λ) ⟶ mk τ :=
  ⟨a, 1⟩

@[simp]
theorem arrowHom_arrow {σ τ : X} (a : σ ⟶ τ) :
    (arrowHom (Λ := Λ) a).arrow = a := by
  dsimp only [arrowHom]

@[simp]
theorem arrowHom_elem {σ τ : X} (a : σ ⟶ τ) :
    (arrowHom (Λ := Λ) a).elem = 1 := by
  dsimp only [arrowHom]

@[simp]
theorem arrowHom_id (σ : X) :
    arrowHom (Λ := Λ) (𝟙 σ) = 𝟙 (mk σ) := by
  apply BHHom.ext <;> simp

@[simp]
theorem localHom_one (σ : X) : localHom (Λ := Λ) σ 1 = 𝟙 (mk σ) := by
  apply BHHom.ext <;> simp

@[simp]
theorem localHom_mul (σ : X) (g h : Λ.localGroup σ) :
    localHom (Λ := Λ) σ h ≫ localHom σ g = localHom σ (g * h) := by
  apply BHHom.ext
  · simp [localHom]
  · simp [localHom, Λ.twist_id_left]

/-- Every morphism `(g, a)` in `CΛ` factors as `(1, a) ≫ (g, 𝟙_{t(a)})`. -/
theorem hom_eq_arrowHom_comp_localHom {σ τ : X} (f : (mk σ : BHCategory Λ) ⟶ mk τ) :
    f = arrowHom f.arrow ≫ localHom τ f.elem := by
  apply BHHom.ext
  · simp [arrowHom, localHom]
  · simp [arrowHom, localHom, Λ.twist_id_left]

/-- Fundamental commutation relation in `CΛ`:
`(g, 𝟙_{i(a)}) ≫ (1, a) = (1, a) ≫ (ψ_a(g), 𝟙_{t(a)})`. -/
theorem localHom_comp_arrowHom {σ τ : X} (a : σ ⟶ τ) (g : Λ.localGroup σ) :
    localHom (Λ := Λ) σ g ≫ arrowHom a = arrowHom a ≫ localHom τ (Λ.hom a g) := by
  apply BHHom.ext
  · simp [localHom, arrowHom]
  · simp [localHom, arrowHom, Λ.twist_id_left, Λ.twist_id_right]

/-- Fundamental composition relation for unit arrows in `CΛ`:
`(1, b) ≫ (1, a) = (1, b ≫ a) ≫ (g_{a,b}, 𝟙_{t(a)})`. -/
theorem arrowHom_comp_arrowHom {σ τ ρ : X} (b : σ ⟶ τ) (a : τ ⟶ ρ) :
    arrowHom (Λ := Λ) b ≫ arrowHom a = arrowHom (b ≫ a) ≫ localHom ρ (Λ.twist a b) := by
  apply BHHom.ext
  · simp [arrowHom, localHom]
  · simp [arrowHom, localHom, Λ.twist_id_left]

/-- Every endomorphism of `σ` in `CΛ` has the form `localHom σ g` for a unique `g ∈ G_σ`. -/
theorem end_eq_localHom {σ : X} (f : (mk σ : BHCategory Λ) ⟶ mk σ) :
    f = localHom σ f.elem := by
  apply BHHom.ext
  · exact IsScwol.hom_self_eq_id f.arrow
  · simp [localHom]

end BHCategory

/-! ### Bijection between morphisms of complexes of groups and functors between B.H. categories -/

/-- The functor `CΛ ⥤ CΛ'` induced by a morphism `φ : Λ → Λ'` of complexes of groups
(Bridson--Haefliger III.C.2.8). -/
@[expose]
def Hom.toBHFunctor {Λ : ComplexOfGroups.{u, v, w} X} {Λ' : ComplexOfGroups.{u', v', w'} Y}
    (φ : Λ.Hom Λ') : BHCategory Λ ⥤ BHCategory Λ' where
  obj σ := BHCategory.mk (φ.scwolFunctor.obj σ.obj)
  map f := ⟨φ.scwolFunctor.map f.arrow, φ.localHom _ f.elem * φ.elem f.arrow⟩
  map_id σ := by
    apply BHHom.ext
    · exact φ.scwolFunctor.map_id σ.obj
    · simp
  map_comp {σ τ ρ} f g := by
    apply BHHom.ext
    · exact φ.scwolFunctor.map_comp f.arrow g.arrow
    · dsimp only [BHCategory.comp_arrow, BHCategory.comp_elem]
      have had := φ.elem_mul_hom_localHom g.arrow f.elem
      have hcomp := φ.comp_eq g.arrow f.arrow
      calc
        φ.localHom ρ.obj (g.elem * Λ.hom g.arrow f.elem * Λ.twist g.arrow f.arrow) *
            φ.elem (f.arrow ≫ g.arrow)
            = φ.localHom ρ.obj g.elem * φ.localHom ρ.obj (Λ.hom g.arrow f.elem) *
                (φ.localHom ρ.obj (Λ.twist g.arrow f.arrow) * φ.elem (f.arrow ≫ g.arrow)) := by
              simp [map_mul, mul_assoc]
        _ = φ.localHom ρ.obj g.elem * φ.localHom ρ.obj (Λ.hom g.arrow f.elem) *
              (φ.elem g.arrow * Λ'.hom (φ.scwolFunctor.map g.arrow) (φ.elem f.arrow) *
                Λ'.twist (φ.scwolFunctor.map g.arrow) (φ.scwolFunctor.map f.arrow)) := by
              rw [hcomp]
        _ = φ.localHom ρ.obj g.elem *
              (φ.localHom ρ.obj (Λ.hom g.arrow f.elem) * φ.elem g.arrow) *
              Λ'.hom (φ.scwolFunctor.map g.arrow) (φ.elem f.arrow) *
              Λ'.twist (φ.scwolFunctor.map g.arrow) (φ.scwolFunctor.map f.arrow) := by
              simp [mul_assoc]
        _ = φ.localHom ρ.obj g.elem *
              (φ.elem g.arrow * Λ'.hom (φ.scwolFunctor.map g.arrow) (φ.localHom τ.obj f.elem)) *
              Λ'.hom (φ.scwolFunctor.map g.arrow) (φ.elem f.arrow) *
              Λ'.twist (φ.scwolFunctor.map g.arrow) (φ.scwolFunctor.map f.arrow) := by
              rw [← had]
        _ = φ.localHom ρ.obj g.elem * φ.elem g.arrow *
              Λ'.hom (φ.scwolFunctor.map g.arrow) (φ.localHom τ.obj f.elem * φ.elem f.arrow) *
              Λ'.twist (φ.scwolFunctor.map g.arrow) (φ.scwolFunctor.map f.arrow) := by
              simp [map_mul, mul_assoc]

@[simp]
theorem Hom.toBHFunctor_obj {Λ : ComplexOfGroups.{u, v, w} X}
    {Λ' : ComplexOfGroups.{u', v', w'} Y} (φ : Λ.Hom Λ') (σ : BHCategory Λ) :
    (φ.toBHFunctor.obj σ).obj = φ.scwolFunctor.obj σ.obj := rfl

@[simp]
theorem Hom.toBHFunctor_map_arrow {Λ : ComplexOfGroups.{u, v, w} X}
    {Λ' : ComplexOfGroups.{u', v', w'} Y} (φ : Λ.Hom Λ') {σ τ : BHCategory Λ} (f : σ ⟶ τ) :
    (φ.toBHFunctor.map f).arrow = φ.scwolFunctor.map f.arrow := rfl

@[simp]
theorem Hom.toBHFunctor_map_elem {Λ : ComplexOfGroups.{u, v, w} X}
    {Λ' : ComplexOfGroups.{u', v', w'} Y} (φ : Λ.Hom Λ') {σ τ : BHCategory Λ} (f : σ ⟶ τ) :
    (φ.toBHFunctor.map f).elem = φ.localHom τ.obj f.elem * φ.elem f.arrow := rfl

@[simp]
theorem Hom.toBHFunctor_id (Λ : ComplexOfGroups.{u, v, w} X) :
    (Hom.id Λ).toBHFunctor = 𝟭 (BHCategory Λ) := by
  refine CategoryTheory.Functor.hext (fun σ => by cases σ; rfl) (fun σ τ f => ?_)
  refine heq_of_eq ?_
  apply BHHom.ext
  · dsimp only [Hom.toBHFunctor, Hom.id]
    simp
  · dsimp only [Hom.toBHFunctor, Hom.id]
    simp

@[simp]
theorem Hom.toBHFunctor_comp {Z : Type*} [Category Z] [IsScwol Z] {Λ'' : ComplexOfGroups Z}
    {Λ : ComplexOfGroups.{u, v, w} X} {Λ' : ComplexOfGroups.{u', v', w'} Y}
    (φ : Λ.Hom Λ') (ψ : Λ'.Hom Λ'') :
    (φ.comp ψ).toBHFunctor = φ.toBHFunctor ⋙ ψ.toBHFunctor := by
  refine CategoryTheory.Functor.hext (fun σ => rfl) (fun σ τ f => ?_)
  refine heq_of_eq ?_
  apply BHHom.ext
  · dsimp only [Hom.toBHFunctor, Hom.comp]
    simp
  · dsimp only [Hom.toBHFunctor, Hom.comp]
    simp [map_mul, mul_assoc]

/-- The morphism of complexes of groups `Λ → Λ'` induced by a functor `F : CΛ ⥤ CΛ'`
(Bridson--Haefliger III.C.2.8). -/
@[expose]
def bhFunctorToHom {Λ : ComplexOfGroups.{u, v, w} X} {Λ' : ComplexOfGroups.{u', v', w'} Y}
    (F : BHCategory Λ ⥤ BHCategory Λ') : Λ.Hom Λ' where
  scwolFunctor :=
    { obj := fun σ => (F.obj (BHCategory.mk σ)).obj
      map := fun a => (F.map (BHCategory.arrowHom a)).arrow
      map_id := fun σ => by
        have h : BHCategory.arrowHom (Λ := Λ) (𝟙 σ) = 𝟙 (BHCategory.mk σ) :=
          BHCategory.arrowHom_id σ
        rw [h, F.map_id]
        rfl
      map_comp := fun {σ τ ρ} b a => by
        have h1 := congrArg BHHom.arrow (F.map_comp (BHCategory.arrowHom b) (BHCategory.arrowHom a))
        rw [BHCategory.arrowHom_comp_arrowHom b a, F.map_comp] at h1
        dsimp only [BHCategory.comp_arrow] at h1
        have h2 : (F.map (BHCategory.localHom ρ (Λ.twist a b))).arrow =
            𝟙 (F.obj (BHCategory.mk ρ)).obj :=
          IsScwol.hom_self_eq_id _
        rw [h2, Category.comp_id] at h1
        exact h1 }
  localHom := fun σ =>
    { toFun := fun g => (F.map (BHCategory.localHom σ g)).elem
      map_one' := by
        have h : BHCategory.localHom (Λ := Λ) σ 1 = 𝟙 (BHCategory.mk σ) :=
          BHCategory.localHom_one σ
        rw [h, F.map_id]
        rfl
      map_mul' := fun g h => by
        have hcomp := congrArg BHHom.elem
          (F.map_comp (BHCategory.localHom σ h) (BHCategory.localHom σ g))
        rw [BHCategory.localHom_mul] at hcomp
        dsimp only [BHCategory.comp_elem] at hcomp
        have ha : (F.map (BHCategory.localHom σ g)).arrow = 𝟙 _ := IsScwol.hom_self_eq_id _
        have hb : (F.map (BHCategory.localHom σ h)).arrow = 𝟙 _ := IsScwol.hom_self_eq_id _
        rw [ha, hb, Λ'.hom_id_apply, Λ'.twist_id_left, mul_one] at hcomp
        exact hcomp }
  elem := fun a => (F.map (BHCategory.arrowHom a)).elem
  ad_eq := fun {σ τ} a g => by
    have hrel := congrArg (fun k => (F.map k).elem) (BHCategory.localHom_comp_arrowHom a g)
    rw [F.map_comp, F.map_comp] at hrel
    dsimp only [BHCategory.comp_elem] at hrel
    have h1 : (F.map (BHCategory.localHom τ (Λ.hom a g))).arrow = 𝟙 _ := IsScwol.hom_self_eq_id _
    have h2 : (F.map (BHCategory.localHom σ g)).arrow = 𝟙 _ := IsScwol.hom_self_eq_id _
    rw [h1, Λ'.hom_id_apply, Λ'.twist_id_left, mul_one,
      h2, Λ'.twist_id_right, mul_one] at hrel
    calc
      (F.map (BHCategory.arrowHom a)).elem *
          Λ'.hom (F.map (BHCategory.arrowHom a)).arrow (F.map (BHCategory.localHom σ g)).elem *
          ((F.map (BHCategory.arrowHom a)).elem)⁻¹
          = (F.map (BHCategory.localHom τ (Λ.hom a g))).elem *
              (F.map (BHCategory.arrowHom a)).elem *
              ((F.map (BHCategory.arrowHom a)).elem)⁻¹ := by rw [hrel]
      _ = (F.map (BHCategory.localHom τ (Λ.hom a g))).elem := by simp [mul_assoc]
  comp_eq := fun {σ τ ρ} a b => by
    have hrel := congrArg (fun k => (F.map k).elem) (BHCategory.arrowHom_comp_arrowHom b a)
    rw [F.map_comp, F.map_comp] at hrel
    dsimp only [BHCategory.comp_elem] at hrel
    have h1 : (F.map (BHCategory.localHom ρ (Λ.twist a b))).arrow = 𝟙 _ := IsScwol.hom_self_eq_id _
    rw [h1, Λ'.hom_id_apply, Λ'.twist_id_left, mul_one] at hrel
    exact hrel.symm

@[simp]
theorem bhFunctorToHom_scwolFunctor_obj {Λ : ComplexOfGroups.{u, v, w} X}
    {Λ' : ComplexOfGroups.{u', v', w'} Y} (F : BHCategory Λ ⥤ BHCategory Λ') (σ : X) :
    (bhFunctorToHom F).scwolFunctor.obj σ = (F.obj (BHCategory.mk σ)).obj := by
  dsimp only [bhFunctorToHom]

@[simp]
theorem bhFunctorToHom_scwolFunctor_map {Λ : ComplexOfGroups.{u, v, w} X}
    {Λ' : ComplexOfGroups.{u', v', w'} Y} (F : BHCategory Λ ⥤ BHCategory Λ')
    {σ τ : X} (a : σ ⟶ τ) :
    (bhFunctorToHom F).scwolFunctor.map a = (F.map (BHCategory.arrowHom a)).arrow := by
  dsimp only [bhFunctorToHom]

@[simp]
theorem bhFunctorToHom_localHom {Λ : ComplexOfGroups.{u, v, w} X}
    {Λ' : ComplexOfGroups.{u', v', w'} Y} (F : BHCategory Λ ⥤ BHCategory Λ')
    (σ : X) (g : Λ.localGroup σ) :
    (bhFunctorToHom F).localHom σ g = (F.map (BHCategory.localHom σ g)).elem := by
  dsimp only [bhFunctorToHom]; rfl

@[simp]
theorem bhFunctorToHom_elem {Λ : ComplexOfGroups.{u, v, w} X}
    {Λ' : ComplexOfGroups.{u', v', w'} Y} (F : BHCategory Λ ⥤ BHCategory Λ')
    {σ τ : X} (a : σ ⟶ τ) :
    (bhFunctorToHom F).elem a = (F.map (BHCategory.arrowHom a)).elem := by
  dsimp only [bhFunctorToHom]

/-- Canonical bijection between morphisms of complexes of groups `Λ → Λ'` and functors
`CΛ ⥤ CΛ'` between their Bridson--Haefliger categories (Bridson--Haefliger III.C.2.8). -/
def homEquivBHFunctor (Λ : ComplexOfGroups.{u, v, w} X) (Λ' : ComplexOfGroups.{u', v', w'} Y) :
    Λ.Hom Λ' ≃ (BHCategory Λ ⥤ BHCategory Λ') where
  toFun := Hom.toBHFunctor
  invFun := bhFunctorToHom
  left_inv φ := by
    apply Hom.ext
    · refine CategoryTheory.Functor.hext (fun _ => rfl) (fun σ τ a => ?_)
      refine heq_of_eq ?_
      simp [bhFunctorToHom, Hom.toBHFunctor, BHCategory.arrowHom]
    · intro σ g
      change HEq (φ.localHom σ g * φ.elem (𝟙 σ)) (φ.localHom σ g)
      simp
    · intro σ τ a
      change HEq (φ.localHom τ 1 * φ.elem a) (φ.elem a)
      simp
  right_inv F := by
    refine CategoryTheory.Functor.hext (fun σ => by cases σ; rfl) (fun σ τ f => ?_)
    cases σ with
    | mk s =>
      cases τ with
      | mk t =>
        refine heq_of_eq ?_
        have hdecomp := BHCategory.hom_eq_arrowHom_comp_localHom f
        have hf : F.map f =
            F.map (BHCategory.arrowHom f.arrow) ≫ F.map (BHCategory.localHom t f.elem) := by
          conv_lhs => rw [hdecomp]
          exact F.map_comp _ _
        have h1 : (F.map (BHCategory.localHom t f.elem)).arrow = 𝟙 _ :=
          IsScwol.hom_self_eq_id _
        apply BHHom.ext
        · have ha := congrArg BHHom.arrow hf
          dsimp only [BHCategory.comp_arrow] at ha
          rw [h1, Category.comp_id] at ha
          dsimp only [Hom.toBHFunctor, bhFunctorToHom]
          exact ha.symm
        · have he := congrArg BHHom.elem hf
          dsimp only [BHCategory.comp_elem] at he
          rw [h1, Λ'.hom_id_apply, Λ'.twist_id_left, mul_one] at he
          dsimp only [Hom.toBHFunctor, bhFunctorToHom]
          exact he.symm

@[simp]
theorem homEquivBHFunctor_apply {Λ : ComplexOfGroups.{u, v, w} X}
    {Λ' : ComplexOfGroups.{u', v', w'} Y} (φ : Λ.Hom Λ') :
    homEquivBHFunctor Λ Λ' φ = φ.toBHFunctor := by
  dsimp only [homEquivBHFunctor]; rfl

@[simp]
theorem homEquivBHFunctor_symm_apply {Λ : ComplexOfGroups.{u, v, w} X}
    {Λ' : ComplexOfGroups.{u', v', w'} Y} (F : BHCategory Λ ⥤ BHCategory Λ') :
    (homEquivBHFunctor Λ Λ').symm F = bhFunctorToHom F := by
  dsimp only [homEquivBHFunctor, Equiv.symm]; rfl

/-! ### The complex of groups `Θ(G)` and the B.H.-to-hat isomorphism -/

/-- The unique complex of groups `Θ(G)` over the trivial scwol with local group `G`. -/
@[expose]
def ofGroup (G : Type w) [Group G] : ComplexOfGroups.{u, u, w} TrivialScwol.{u} where
  localGroup _ := G
  instGroup _ := inferInstance
  hom _ := MonoidHom.id G
  hom_injective _ := Function.injective_id
  hom_id _ := rfl
  twist _ _ := 1
  twist_id_left _ := rfl
  twist_id_right _ := rfl
  hom_comp _ _ _ := by simp
  cocycle _ _ _ := by simp

/-- Simplified constructor for a morphism `Λ → Θ(G)` of complexes of groups into a group `G`
(Bridson--Haefliger III.C.2.5). -/
def ofGroupHomMk {Λ : ComplexOfGroups.{u, v, w} X} {G : Type w'} [Group G]
    (localHom : ∀ σ : X, Λ.localGroup σ →* G)
    (elem : ∀ {σ τ : X}, (σ ⟶ τ) → G)
    (ad_eq : ∀ {σ τ : X} (a : σ ⟶ τ) (g : Λ.localGroup σ),
      elem a * localHom σ g * (elem a)⁻¹ = localHom τ (Λ.hom a g))
    (comp_eq : ∀ {σ τ ρ : X} (a : τ ⟶ ρ) (b : σ ⟶ τ),
      localHom ρ (Λ.twist a b) * elem (b ≫ a) = elem a * elem b) :
    Λ.Hom (ofGroup.{u'} G) where
  scwolFunctor :=
    { obj := fun _ => TrivialScwol.pt
      map := fun _ => 𝟙 TrivialScwol.pt
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  localHom := localHom
  elem := elem
  ad_eq := ad_eq
  comp_eq := fun a b => by
    change localHom _ (Λ.twist a b) * elem (b ≫ a) = elem a * elem b * 1
    rw [mul_one]
    exact comp_eq a b

@[simp]
theorem ofGroupHomMk_localHom {Λ : ComplexOfGroups.{u, v, w} X} {G : Type w'} [Group G]
    (localHom : ∀ σ : X, Λ.localGroup σ →* G) (elem : ∀ {σ τ : X}, (σ ⟶ τ) → G)
    (ad_eq : ∀ {σ τ : X} (a : σ ⟶ τ) (g : Λ.localGroup σ),
      elem a * localHom σ g * (elem a)⁻¹ = localHom τ (Λ.hom a g))
    (comp_eq : ∀ {σ τ ρ : X} (a : τ ⟶ ρ) (b : σ ⟶ τ),
      localHom ρ (Λ.twist a b) * elem (b ≫ a) = elem a * elem b) (σ : X) :
    (ofGroupHomMk.{u, v, w, u', w'} localHom elem ad_eq comp_eq).localHom σ = localHom σ := by
  dsimp only [ofGroupHomMk]

@[simp]
theorem ofGroupHomMk_elem {Λ : ComplexOfGroups.{u, v, w} X} {G : Type w'} [Group G]
    (localHom : ∀ σ : X, Λ.localGroup σ →* G) (elem : ∀ {σ τ : X}, (σ ⟶ τ) → G)
    (ad_eq : ∀ {σ τ : X} (a : σ ⟶ τ) (g : Λ.localGroup σ),
      elem a * localHom σ g * (elem a)⁻¹ = localHom τ (Λ.hom a g))
    (comp_eq : ∀ {σ τ ρ : X} (a : τ ⟶ ρ) (b : σ ⟶ τ),
      localHom ρ (Λ.twist a b) * elem (b ≫ a) = elem a * elem b)
    {σ τ : X} (a : σ ⟶ τ) :
    (ofGroupHomMk.{u, v, w, u', w'} localHom elem ad_eq comp_eq).elem a = elem a := by
  dsimp only [ofGroupHomMk]

/-- The B.H.-to-hat functor `ψ_G : CΘ(G) ⥤ SingleObj G` sending `(g, 𝟙)` to `g`. -/
def bhToHat (G : Type w) [Group G] : BHCategory (ofGroup.{u} G) ⥤ SingleObj G where
  obj _ := SingleObj.star G
  map f := f.elem
  map_id _ := rfl
  map_comp f g := by
    let ge : G := g.elem
    let fe : G := f.elem
    change ge * fe * 1 = ge * fe
    rw [mul_one]

@[simp]
theorem bhToHat_map {G : Type w} [Group G] {σ τ : BHCategory (ofGroup.{u} G)} (f : σ ⟶ τ) :
    (bhToHat.{u, w} G).map f = (f.elem : G) := by
  simp [bhToHat]
  rfl

@[simp]
theorem bhToHat_obj {G : Type w} [Group G] (σ : BHCategory (ofGroup.{u} G)) :
    (bhToHat.{u, w} G).obj σ = SingleObj.star G := by
  dsimp only [bhToHat]

/-- The inverse functor `SingleObj G ⥤ CΘ(G)` sending `g` to `(g, 𝟙)`. -/
def hatToBH (G : Type w) [Group G] : SingleObj G ⥤ BHCategory (ofGroup.{u} G) where
  obj _ := BHCategory.mk TrivialScwol.pt
  map g := ⟨𝟙 TrivialScwol.pt, g⟩
  map_id _ := rfl
  map_comp f g := by
    apply BHHom.ext
    · simp
    · change (g : G) * (f : G) = (g : G) * (f : G) * 1
      rw [mul_one]

@[simp]
theorem hatToBH_obj {G : Type w} [Group G] (x : SingleObj G) :
    (hatToBH.{u, w} G).obj x = BHCategory.mk TrivialScwol.pt := by
  dsimp only [hatToBH]

@[simp]
theorem hatToBH_map_arrow {G : Type w} [Group G] {x y : SingleObj G} (g : x ⟶ y) :
    ((hatToBH.{u, w} G).map g).arrow = 𝟙 TrivialScwol.pt := by
  dsimp only [hatToBH]

@[simp]
theorem hatToBH_map_elem {G : Type w} [Group G] {x y : SingleObj G} (g : x ⟶ y) :
    (((hatToBH.{u, w} G).map g).elem : G) = g := by
  dsimp only [hatToBH]

/-- Strict left inverse: `bhToHat G ⋙ hatToBH G = 𝟭 (BHCategory (ofGroup G))`. -/
theorem bhToHat_comp_hatToBH (G : Type w) [Group G] :
    bhToHat.{u, w} G ⋙ hatToBH.{u, w} G = 𝟭 (BHCategory (ofGroup.{u} G)) := by
  refine CategoryTheory.Functor.hext (fun σ => ?_) (fun σ τ f => ?_)
  · cases σ with
    | mk s =>
      rw [TrivialScwol.eq_pt s]
      rfl
  · cases σ with
    | mk s =>
      cases τ with
      | mk t =>
        have hs := TrivialScwol.eq_pt s
        have ht := TrivialScwol.eq_pt t
        subst hs; subst ht
        refine heq_of_eq ?_
        apply BHHom.ext
        · exact (IsScwol.hom_self_eq_id f.arrow).symm
        · dsimp only [Functor.comp_map, Functor.id_map, bhToHat, hatToBH]

/-- Strict right inverse: `hatToBH G ⋙ bhToHat G = 𝟭 (SingleObj G)`. -/
theorem hatToBH_comp_bhToHat (G : Type w) [Group G] :
    hatToBH.{u, w} G ⋙ bhToHat.{u, w} G = 𝟭 (SingleObj G) := by
  refine CategoryTheory.Functor.hext (fun x => by cases x; rfl) (fun x y f => ?_)
  cases x; cases y
  refine heq_of_eq ?_
  simp [bhToHat, hatToBH]

/-- Equivalence (in fact, strict isomorphism) of categories `CΘ(G) ≌ SingleObj G`. -/
def bhOfGroupEquivSingleObj (G : Type w) [Group G] :
    BHCategory (ofGroup.{u} G) ≌ SingleObj G :=
  CategoryTheory.Equivalence.mk
    (bhToHat G)
    (hatToBH G)
    (eqToIso (bhToHat_comp_hatToBH.{u, w} G).symm)
    (eqToIso (hatToBH_comp_bhToHat.{u, w} G))

/-- A group homomorphism `φ : G →* H` induces a morphism `Θ(G) → Θ(H)` of complexes of groups. -/
def ofGroupMap {G : Type w} {H : Type w'} [Group G] [Group H] (φ : G →* H) :
    (ofGroup.{u} G).Hom (ofGroup.{u'} H) :=
  ofGroupHomMk (fun _ => φ) (fun _ => 1)
    (fun _ g => by
      dsimp only [ofGroup, MonoidHom.id_apply]
      change (1 : H) * φ g * (1 : H)⁻¹ = φ g
      simp)
    (fun _ _ => by change φ 1 * 1 = 1 * 1; simp)

@[simp]
theorem ofGroupMap_scwolFunctor_obj {G : Type w} {H : Type w'} [Group G] [Group H] (φ : G →* H)
    (σ : TrivialScwol.{u}) :
    (ofGroupMap.{u, w, u', w'} φ).scwolFunctor.obj σ = TrivialScwol.pt := by
  dsimp only [ofGroupMap, ofGroupHomMk]

@[simp]
theorem ofGroupMap_localHom {G : Type w} {H : Type w'} [Group G] [Group H] (φ : G →* H)
    (σ : TrivialScwol.{u}) (g : (ofGroup.{u} G).localGroup σ) :
    ((ofGroupMap.{u, w, u', w'} φ).localHom σ g : H) = φ g := by
  dsimp only [ofGroupMap, ofGroupHomMk]; rfl

@[simp]
theorem ofGroupMap_elem {G : Type w} {H : Type w'} [Group G] [Group H] (φ : G →* H)
    {σ τ : TrivialScwol.{u}} (a : σ ⟶ τ) :
    ((ofGroupMap.{u, w, u', w'} φ).elem a : H) = 1 := by
  dsimp only [ofGroupMap, ofGroupHomMk]; rfl

@[simp]
theorem ofGroupMap_toBHFunctor_comp_bhToHat {G : Type w} {H : Type w'} [Group G] [Group H]
    (φ : G →* H) :
    (ofGroupMap.{u, w, u', w'} φ).toBHFunctor ⋙ bhToHat.{u', w'} H =
      bhToHat.{u, w} G ⋙ SingleObj.mapHom G H φ := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) (fun σ τ f => ?_)
  refine heq_of_eq ?_
  dsimp only [Functor.comp_map, ofGroupMap, ofGroupHomMk, Hom.toBHFunctor,
    bhToHat, SingleObj.mapHom]
  change φ (f.elem : G) * (1 : H) = φ (f.elem : G)
  rw [mul_one]

/-! ### Local full subcategories `S_σ` and their canonical identifications -/

/-- The full subcategory `S_σ ⊆ CΛ` over an object `σ ∈ Obj(X)`. -/
abbrev localSubcategory (Λ : ComplexOfGroups.{u, v, w} X) (σ : X) : Type u :=
  ObjectProperty.FullSubcategory (fun τ : BHCategory Λ => τ.obj = σ)

/-- The canonical object of `S_σ`. -/
@[expose]
def localSubcategoryObj (Λ : ComplexOfGroups.{u, v, w} X) (σ : X) :
    localSubcategory Λ σ :=
  ⟨BHCategory.mk σ, rfl⟩

/-- Inclusion functor `i_σ : S_σ ⥤ CΛ`. -/
@[expose]
def localSubcategoryIncl (Λ : ComplexOfGroups.{u, v, w} X) (σ : X) :
    localSubcategory Λ σ ⥤ BHCategory Λ :=
  ObjectProperty.ι (fun τ : BHCategory Λ => τ.obj = σ)

@[simp]
theorem localSubcategoryIncl_obj (Λ : ComplexOfGroups.{u, v, w} X) (σ : X)
    (x : localSubcategory Λ σ) : (localSubcategoryIncl Λ σ).obj x = x.obj := by
  dsimp only [localSubcategoryIncl]; rfl

@[simp]
theorem localSubcategoryIncl_map (Λ : ComplexOfGroups.{u, v, w} X) (σ : X)
    {x y : localSubcategory Λ σ} (f : x ⟶ y) :
    (localSubcategoryIncl Λ σ).map f = f.hom := by
  dsimp only [localSubcategoryIncl]; rfl

/-- Group isomorphism `Aut_{CΛ}(σ) ≃* G_σ` between the automorphism group of `σ` in `CΛ`
and the local group `G_σ`. -/
def localAutEquivLocalGroup (Λ : ComplexOfGroups.{u, v, w} X) (σ : X) :
    Aut (BHCategory.mk σ : BHCategory Λ) ≃* Λ.localGroup σ where
  toFun e := e.asIso.hom.elem
  invFun g :=
    { asIso :=
        { hom := BHCategory.localHom σ g
          inv := BHCategory.localHom σ g⁻¹
          hom_inv_id := by
            rw [BHCategory.localHom_mul, inv_mul_cancel, BHCategory.localHom_one]
          inv_hom_id := by
            rw [BHCategory.localHom_mul, mul_inv_cancel, BHCategory.localHom_one] } }
  left_inv e := by
    ext : 1
    apply Iso.ext
    exact (BHCategory.end_eq_localHom e.asIso.hom).symm
  right_inv _ := rfl
  map_mul' e₁ e₂ := by
    have h1 := BHCategory.end_eq_localHom e₁.asIso.hom
    have h2 := BHCategory.end_eq_localHom e₂.asIso.hom
    change (e₂.asIso.hom ≫ e₁.asIso.hom).elem = e₁.asIso.hom.elem * e₂.asIso.hom.elem
    rw [h1, h2, BHCategory.localHom_mul]
    rfl

@[simp]
theorem localAutEquivLocalGroup_apply (Λ : ComplexOfGroups.{u, v, w} X) (σ : X)
    (e : Aut (BHCategory.mk σ : BHCategory Λ)) :
    localAutEquivLocalGroup Λ σ e = e.asIso.hom.elem := by
  dsimp only [localAutEquivLocalGroup, MulEquiv.coe_mk, Equiv.coe_fn_mk]; rfl

@[simp]
theorem localAutEquivLocalGroup_symm_apply_hom (Λ : ComplexOfGroups.{u, v, w} X) (σ : X)
    (g : Λ.localGroup σ) :
    ((localAutEquivLocalGroup Λ σ).symm g).asIso.hom = BHCategory.localHom σ g := by
  dsimp only [localAutEquivLocalGroup, MulEquiv.symm, MulEquiv.coe_mk, Equiv.coe_fn_symm_mk]; rfl

/-- The full-subcategory-to-B.H.-category functor `Υ_{S_σ} : S_σ ⥤ CΘ(G_σ)`. -/
@[expose]
def localSubcategoryToBHLocal (Λ : ComplexOfGroups.{u, v, w} X) (σ : X) :
    localSubcategory Λ σ ⥤ BHCategory (ofGroup.{u'} (Λ.localGroup σ)) where
  obj _ := BHCategory.mk TrivialScwol.pt
  map {x y} f := ⟨𝟙 TrivialScwol.pt, Eq.mp (congrArg Λ.localGroup y.property) f.hom.elem⟩
  map_id x := by
    cases x with
    | mk obj prop =>
      cases obj with
      | mk s =>
        dsimp only at prop
        subst prop
        rfl
  map_comp {x y z} f g := by
    cases x with
    | mk ox px =>
      cases y with
      | mk oy py =>
        cases z with
        | mk oz pz =>
          cases ox; cases oy; cases oz
          dsimp only at px py pz
          subst px; subst py; subst pz
          apply BHHom.ext
          · simp
          · have hf := BHCategory.end_eq_localHom f.hom
            have hg := BHCategory.end_eq_localHom g.hom
            change (f.hom ≫ g.hom).elem = g.hom.elem * f.hom.elem * 1
            rw [hf, hg, BHCategory.localHom_mul, mul_one]
            rfl

@[simp]
theorem localSubcategoryToBHLocal_obj (Λ : ComplexOfGroups.{u, v, w} X) (σ : X)
    (x : localSubcategory Λ σ) :
    (localSubcategoryToBHLocal.{u, v, w, u'} Λ σ).obj x = BHCategory.mk TrivialScwol.pt := by
  dsimp only [localSubcategoryToBHLocal]

@[simp]
theorem localSubcategoryToBHLocal_map_arrow (Λ : ComplexOfGroups.{u, v, w} X) (σ : X)
    {x y : localSubcategory Λ σ} (f : x ⟶ y) :
    ((localSubcategoryToBHLocal.{u, v, w, u'} Λ σ).map f).arrow = 𝟙 TrivialScwol.pt := by
  dsimp only [localSubcategoryToBHLocal]

theorem localSubcategoryToBHLocal_map_elem_cast (Λ : ComplexOfGroups.{u, v, w} X) (σ : X)
    {x y : localSubcategory Λ σ} (f : x ⟶ y) :
    (((localSubcategoryToBHLocal.{u, v, w, u'} Λ σ).map f).elem : Λ.localGroup σ) =
      Eq.mp (congrArg Λ.localGroup y.property) f.hom.elem := by
  dsimp only [localSubcategoryToBHLocal]; rfl

@[simp]
theorem localSubcategoryToBHLocal_map_elem (Λ : ComplexOfGroups.{u, v, w} X) (σ : X)
    (f : localSubcategoryObj Λ σ ⟶ localSubcategoryObj Λ σ) :
    ((localSubcategoryToBHLocal.{u, v, w, u'} Λ σ).map f).elem = f.hom.elem := by
  dsimp only [localSubcategoryToBHLocal, localSubcategoryObj]; rfl

/-- Inverse functor `CΘ(G_σ) ⥤ S_σ`. -/
def bhLocalToLocalSubcategory (Λ : ComplexOfGroups.{u, v, w} X) (σ : X) :
    BHCategory (ofGroup.{u'} (Λ.localGroup σ)) ⥤ localSubcategory Λ σ where
  obj _ := localSubcategoryObj Λ σ
  map f := ObjectProperty.homMk (BHCategory.localHom σ f.elem)
  map_id _ := rfl
  map_comp f g := by
    ext : 1
    apply BHHom.ext
    · change 𝟙 σ = 𝟙 σ ≫ 𝟙 σ
      simp
    · let ge : Λ.localGroup σ := g.elem
      let fe : Λ.localGroup σ := f.elem
      change (ge * fe * 1 : Λ.localGroup σ) = (BHCategory.localHom σ fe ≫
        BHCategory.localHom σ ge).elem
      rw [mul_one, BHCategory.localHom_mul]
      rfl

/-- Strict left inverse:
`localSubcategoryToBHLocal Λ σ ⋙ bhLocalToLocalSubcategory Λ σ = 𝟭 S_σ`. -/
theorem localSubcategoryToBHLocal_comp_inv (Λ : ComplexOfGroups.{u, v, w} X) (σ : X) :
    (localSubcategoryToBHLocal.{u, v, w, u'} Λ σ) ⋙
      (bhLocalToLocalSubcategory.{u, v, w, u'} Λ σ) = 𝟭 (localSubcategory Λ σ) := by
  refine CategoryTheory.Functor.hext (fun x => ?_) (fun x y f => ?_)
  · cases x with
    | mk obj prop =>
      cases obj with
      | mk s =>
        dsimp only at prop
        subst prop
        rfl
  · cases x with
    | mk ox px =>
      cases y with
      | mk oy py =>
        cases ox; cases oy
        dsimp only at px py
        subst px; subst py
        refine heq_of_eq ?_
        ext : 1
        dsimp only [Functor.comp_map, Functor.id_map,
          localSubcategoryToBHLocal, bhLocalToLocalSubcategory]
        exact (BHCategory.end_eq_localHom f.hom).symm

/-- Strict right inverse:
`bhLocalToLocalSubcategory Λ σ ⋙ localSubcategoryToBHLocal Λ σ = 𝟭 CΘ(G_σ)`. -/
theorem inv_comp_localSubcategoryToBHLocal (Λ : ComplexOfGroups.{u, v, w} X) (σ : X) :
    (bhLocalToLocalSubcategory.{u, v, w, u'} Λ σ) ⋙
      (localSubcategoryToBHLocal.{u, v, w, u'} Λ σ) =
      𝟭 (BHCategory (ofGroup.{u'} (Λ.localGroup σ))) := by
  refine CategoryTheory.Functor.hext (fun x => ?_) (fun x y f => ?_)
  · cases x with
    | mk s =>
      rw [TrivialScwol.eq_pt s]
      rfl
  · cases x with
    | mk s =>
      cases y with
      | mk t =>
        have hs := TrivialScwol.eq_pt s
        have ht := TrivialScwol.eq_pt t
        subst hs; subst ht
        refine heq_of_eq ?_
        apply BHHom.ext
        · exact (IsScwol.hom_self_eq_id f.arrow).symm
        · dsimp only [Functor.comp_map, Functor.id_map,
            localSubcategoryToBHLocal, bhLocalToLocalSubcategory, BHCategory.localHom]
          rfl

/-- Equivalence (in fact, strict isomorphism) `S_σ ≌ CΘ(G_σ)`. -/
def localSubcategoryEquivBHLocal (Λ : ComplexOfGroups.{u, v, w} X) (σ : X) :
    localSubcategory Λ σ ≌ BHCategory (ofGroup.{u'} (Λ.localGroup σ)) :=
  CategoryTheory.Equivalence.mk
    (localSubcategoryToBHLocal.{u, v, w, u'} Λ σ)
    (bhLocalToLocalSubcategory.{u, v, w, u'} Λ σ)
    (eqToIso (localSubcategoryToBHLocal_comp_inv.{u, v, w, u'} Λ σ).symm)
    (eqToIso (inv_comp_localSubcategoryToBHLocal.{u, v, w, u'} Λ σ))

/-- Equivalence `S_σ ≌ SingleObj G_σ`. -/
def localSubcategoryEquivSingleObj (Λ : ComplexOfGroups.{u, v, w} X) (σ : X) :
    localSubcategory Λ σ ≌ SingleObj (Λ.localGroup σ) :=
  (localSubcategoryEquivBHLocal.{u, v, w, u} Λ σ).trans
    (bhOfGroupEquivSingleObj.{u} (Λ.localGroup σ))

/-- Equivalence `CΘ(Aut_{CΛ}(σ)) ≌ CΘ(G_σ)`. -/
def bhAutEquivBHLocal (Λ : ComplexOfGroups.{u, v, w} X) (σ : X) :
    BHCategory (ofGroup.{u'} (Aut (BHCategory.mk σ : BHCategory Λ))) ≌
      BHCategory (ofGroup.{u'} (Λ.localGroup σ)) :=
  (bhOfGroupEquivSingleObj.{u'} _).trans
    (((localAutEquivLocalGroup Λ σ).toSingleObjEquiv).trans
      (bhOfGroupEquivSingleObj.{u'} _).symm)

/-- Equivalence `S_σ ≌ CΘ(Aut_{CΛ}(σ))`. -/
def localSubcategoryEquivBHAut (Λ : ComplexOfGroups.{u, v, w} X) (σ : X) :
    localSubcategory Λ σ ≌
      BHCategory (ofGroup.{u'} (Aut (BHCategory.mk σ : BHCategory Λ))) :=
  (localSubcategoryEquivBHLocal.{u, v, w, u'} Λ σ).trans (bhAutEquivBHLocal.{u, v, w, u'} Λ σ).symm

end ComplexOfGroups

end

end GeometricGroupTheory
