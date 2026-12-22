module

public import PaperLib.GroupTheory.Semigroup.GreenRelations
public import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# Nambooripad's Normal Categories, Cones, and Cone Regular Semigroups

Foundational theory of categories with subobjects, normal categories, cones, canonical
factorizations, the regular semigroup of cones, Green's relations and Rees idempotent order on
cones, inclusion-preserving functors, normal category isomorphisms, and concrete `[Nontrivial]`
witnesses:

1. **Categories with subobjects** (`Semigroup.SubobjectCategory`): partial order `subLE` on objects,
   monic inclusion morphisms `incl`, `IsInclusion`, `IsRetraction`, and `HasNormalFactorization`.
2. **Cones** (`Semigroup.Cone`): compatible families `app : ∀ c, c ⟶ vertex` admitting an
   isomorphism component, with `Cone.ext_of_vertex_eq` and `Cone.ext_iff` avoiding `HEq`.
3. **Normal categories and canonical factorizations** (`Semigroup.NormalCategory`): split
   inclusions, normal factorizations, idempotent cone existence, canonical epi-inclusion
   factorizations `epiPart f ≫ incl (im_subLE f) = f`, uniqueness, and Nambooripad's
   epi-component calculus.
4. **Cone regular semigroups** (`Semigroup.instSemigroupCone`): composition with epimorphisms
   `Cone.compEpi`, cone multiplication `γ * δ := γ.compEpi (epiPart (δ.app γ.vertex))`,
   idempotent characterization `isIdempotentElem_cone_iff`, regularity `isRegular_cone` with
   explicit inverse `isSemigroupInverse_compEpi_inv`, Green's relations `cone_greenLLE_iff`,
   `cone_greenL_iff`, `cone_greenRLE_iff`, `cone_greenR_iff`, and Rees natural idempotent order
   `cone_idempotent_naturalLE_iff`.
5. **Inclusion-preserving functors and normal category isomorphisms**
   (`Semigroup.IsInclusionPreserving`, `Semigroup.NormalCatIso`): preservation of retractions,
   normal factorizations, epi-components, cones, and induced `coneMulEquiv : Cone C ≃* Cone D`.
6. **Concrete `[Nontrivial]` witnesses**: `Codiscrete α` (`Nontrivial (Cone (Codiscrete Bool))`),
   `isEmpty_normalCategory_discrete_bool` showing `Discrete Bool` admits no `NormalCategory`
   instance, and the nonempty powerset category `NonemptySubCat α` with separation witnesses on
   `Bool` and `Fin 3`.

## Main declarations

- `Semigroup.SubobjectCategory`, `Semigroup.IsInclusion`, `Semigroup.IsRetraction`,
  `Semigroup.HasNormalFactorization`.
- `Semigroup.Cone`, `Semigroup.Cone.ext_of_vertex_eq`, `Semigroup.Cone.ext_iff`.
- `Semigroup.NormalCategory`, `Semigroup.im`, `Semigroup.im_subLE`, `Semigroup.epiPart`,
  `Semigroup.epiPart_comp_incl`, `Semigroup.epi_epiPart`, `Semigroup.im_eq_of_epi_comp_incl`,
  `Semigroup.epiPart_eq_of_epi_comp_incl`, `Semigroup.im_of_epi`, `Semigroup.epiPart_of_epi`,
  `Semigroup.im_comp_eq`, `Semigroup.epiPart_comp_eq`, `Semigroup.isIso_epiPart_of_mono`,
  `Semigroup.exists_isIso_comp_incl_of_mono`, `Semigroup.im_incl`, `Semigroup.epiPart_incl`.
- `Semigroup.Cone.compEpi`, `Semigroup.Cone.compEpi_compEpi`, `Semigroup.instSemigroupCone`,
  `Semigroup.isIdempotentElem_cone_iff`, `Semigroup.isSemigroupInverse_compEpi_inv`,
  `Semigroup.isRegular_cone`, `Semigroup.cone_greenLLE_iff`, `Semigroup.cone_greenL_iff`,
  `Semigroup.cone_greenRLE_iff`, `Semigroup.cone_greenR_iff`,
  `Semigroup.cone_idempotent_naturalLE_iff`.
- `Semigroup.IsInclusionPreserving`, `Semigroup.IsInclusionPreserving.preserves_retraction`,
  `Semigroup.IsInclusionPreserving.preserves_normal_fac`,
  `Semigroup.IsInclusionPreserving.preserves_epiPart`, `Semigroup.IsInclusionPreserving.mapCone`,
  `Semigroup.NormalCatIso`, `Semigroup.NormalCatIso.refl`, `Semigroup.NormalCatIso.symm`,
  `Semigroup.NormalCatIso.trans`, `Semigroup.NormalCatIso.coneMulEquiv`.
- `Semigroup.instNormalCategoryCodiscrete`, `Semigroup.instNontrivialConeCodiscrete`,
  `Semigroup.isEmpty_normalCategory_discrete_bool`, `Semigroup.NonemptySubCat`,
  `Semigroup.instNormalCategoryNonemptySubCat`, `Semigroup.instNontrivialConeNonemptySubCatBool`.

## References

* C S Preenu, A R Rajan, K S Zeenath, *Partial Order in the Normal Category Arising from Normal
  Bands*, arXiv:2105.01135 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Semigroup

open CategoryTheory

universe u v u₁ v₁ u₂ v₂ u₃ v₃

section SubobjectCategorySection

/-- A category equipped with a partial order `subLE` on objects and canonical monic inclusion
morphisms `incl`, closed under right-factorization against inclusions. -/
class SubobjectCategory (C : Type u) [Category.{v} C] where
  /-- Inclusion partial order $a \le b$ on objects of $C$. -/
  subLE : C → C → Prop
  /-- Reflexivity of `subLE`. -/
  subLE_refl : ∀ a : C, subLE a a
  /-- Transitivity of `subLE`. -/
  subLE_trans : ∀ {a b c : C}, subLE a b → subLE b c → subLE a c
  /-- Antisymmetry of `subLE`. -/
  subLE_antisymm : ∀ {a b : C}, subLE a b → subLE b a → a = b
  /-- Canonical inclusion morphism $j(a, b) : a \to b$ for $a \le b$. -/
  incl : ∀ {a b : C}, subLE a b → (a ⟶ b)
  /-- The self-inclusion $j(a, a)$ is the identity morphism $\mathbb{1}_a$. -/
  incl_refl : ∀ a : C, incl (subLE_refl a) = 𝟙 a
  /-- Composition of inclusions is an inclusion: $j(a, b) \gg j(b, c) = j(a, c)$. -/
  incl_comp : ∀ {a b c : C} (hab : subLE a b) (hbc : subLE b c),
    incl hab ≫ incl hbc = incl (subLE_trans hab hbc)
  /-- Every inclusion morphism is a monomorphism. -/
  mono_incl : ∀ {a b : C} (h : subLE a b), Mono (incl h)
  /-- Factorization against inclusions: $k \gg j(c, b) = j(a, b)$ implies $a \le c$ and
  $k = j(a, c)$. -/
  incl_of_comp : ∀ {a b c : C} (hab : subLE a b) (hcb : subLE c b) (k : a ⟶ c),
    k ≫ incl hcb = incl hab → ∃ hac : subLE a c, k = incl hac

export SubobjectCategory (subLE subLE_refl subLE_trans subLE_antisymm incl incl_refl incl_comp
  mono_incl incl_of_comp)

attribute [instance] SubobjectCategory.mono_incl

section SubobjectAPI

variable {C : Type u} [Category.{v} C] [SubobjectCategory C]

/-- Any self-inclusion `incl h : a ⟶ a` is the identity morphism. -/
@[simp]
theorem incl_self {a : C} (h : subLE a a) : incl h = 𝟙 a :=
  SubobjectCategory.incl_refl a

attribute [reassoc (attr := simp)] SubobjectCategory.incl_comp

/-- Transporting an inclusion along object equalities yields an inclusion. -/
theorem eqToHom_comp_incl_comp_eqToHom {a a' b b' : C} (ha : a' = a) (hb : b = b')
    (h : subLE a b) :
    ∃ h' : subLE a' b', eqToHom ha ≫ incl h ≫ eqToHom hb = incl h' := by
  subst ha; subst hb; exact ⟨h, by simp⟩

/-- If an inclusion `incl h : a ⟶ b` is an isomorphism, then `a = b`. -/
theorem eq_of_isIso_incl {a b : C} (h : subLE a b) [IsIso (incl h)] : a = b := by
  have hk : inv (incl h) ≫ incl h = incl (subLE_refl b) := by simp
  obtain ⟨hba, -⟩ := incl_of_comp (subLE_refl b) h (inv (incl h)) hk
  exact subLE_antisymm h hba

/-- A morphism $f : a \to b$ is an *inclusion* if it equals `incl h` for some `h : subLE a b`. -/
def IsInclusion {a b : C} (f : a ⟶ b) : Prop := ∃ h : subLE a b, f = incl h

/-- Definitional unfolding of `Semigroup.IsInclusion`. -/
lemma isInclusion_def {a b : C} (f : a ⟶ b) :
    IsInclusion f = ∃ h : subLE a b, f = incl h := rfl

/-- Simp characterization of `Semigroup.IsInclusion`. -/
@[simp, grind =]
theorem isInclusion_iff {a b : C} {f : a ⟶ b} :
    IsInclusion f ↔ ∃ h : subLE a b, f = incl h := Iff.rfl

/-- Every canonical inclusion `incl h` satisfies `IsInclusion`. -/
theorem isInclusion_incl {a b : C} (h : subLE a b) : IsInclusion (incl h) := ⟨h, rfl⟩

/-- Identity morphisms are inclusions. -/
theorem isInclusion_id (a : C) : IsInclusion (𝟙 a) :=
  ⟨subLE_refl a, (incl_refl a).symm⟩

/-- Composition of inclusions is an inclusion. -/
theorem IsInclusion.comp {a b c : C} {f : a ⟶ b} {g : b ⟶ c}
    (hf : IsInclusion f) (hg : IsInclusion g) : IsInclusion (f ≫ g) := by
  rcases hf with ⟨hab, rfl⟩; rcases hg with ⟨hbc, rfl⟩
  exact ⟨subLE_trans hab hbc, incl_comp hab hbc⟩

/-- Every inclusion morphism is a monomorphism. -/
theorem IsInclusion.mono {a b : C} {f : a ⟶ b} (hf : IsInclusion f) : Mono f := by
  rcases hf with ⟨h, rfl⟩; infer_instance

/-- If `k ≫ g = f` with `IsInclusion f` and `IsInclusion g`, then `IsInclusion k`. -/
theorem IsInclusion.of_comp_right {a b c : C} {k : a ⟶ c} {g : c ⟶ b} {f : a ⟶ b}
    (hf : IsInclusion f) (hg : IsInclusion g) (hcomp : k ≫ g = f) : IsInclusion k := by
  rcases hf with ⟨hab, rfl⟩; rcases hg with ⟨hcb, rfl⟩
  exact incl_of_comp hab hcb k hcomp

/-- A morphism $q : a \to b$ is a *retraction* if there exists $h : b \le a$ such that
$j(b, a) \gg q = \mathbb{1}_b$. -/
def IsRetraction {a b : C} (q : a ⟶ b) : Prop := ∃ h : subLE b a, incl h ≫ q = 𝟙 b

/-- Definitional unfolding of `Semigroup.IsRetraction`. -/
lemma isRetraction_def {a b : C} (q : a ⟶ b) :
    IsRetraction q = ∃ h : subLE b a, incl h ≫ q = 𝟙 b := rfl

/-- Simp characterization of `Semigroup.IsRetraction`. -/
@[simp, grind =]
theorem isRetraction_iff {a b : C} {q : a ⟶ b} :
    IsRetraction q ↔ ∃ h : subLE b a, incl h ≫ q = 𝟙 b := Iff.rfl

/-- Identity morphisms are retractions. -/
theorem isRetraction_id (a : C) : IsRetraction (𝟙 a) :=
  ⟨subLE_refl a, by simp⟩

/-- Composition of retractions is a retraction. -/
theorem IsRetraction.comp {a b c : C} {q₁ : a ⟶ b} {q₂ : b ⟶ c}
    (h₁ : IsRetraction q₁) (h₂ : IsRetraction q₂) : IsRetraction (q₁ ≫ q₂) := by
  rcases h₁ with ⟨hba, hq₁⟩; rcases h₂ with ⟨hcb, hq₂⟩
  refine ⟨subLE_trans hcb hba, ?_⟩
  rw [← incl_comp hcb hba, Category.assoc, ← Category.assoc (incl hba), hq₁, Category.id_comp, hq₂]

/-- Every retraction is a split epimorphism. -/
theorem IsRetraction.isSplitEpi {a b : C} {q : a ⟶ b} (hq : IsRetraction q) : IsSplitEpi q :=
  let ⟨h, hspec⟩ := hq
  IsSplitEpi.mk' ⟨incl h, hspec⟩

/-- Every retraction is an epimorphism. -/
theorem IsRetraction.epi {a b : C} {q : a ⟶ b} (hq : IsRetraction q) : Epi q :=
  let _ : IsSplitEpi q := hq.isSplitEpi
  inferInstance

/-- A morphism $f : a \to b$ *has a normal factorization* if $f = q \gg u \gg j(d, b)$ for a
retraction $q : a \to c$, an isomorphism $u : c \to d$, and an inclusion $j(d, b) : d \to b$. -/
def HasNormalFactorization {a b : C} (f : a ⟶ b) : Prop :=
  ∃ (c d : C) (q : a ⟶ c) (u : c ⟶ d) (hdb : subLE d b),
    IsRetraction q ∧ IsIso u ∧ f = q ≫ u ≫ incl hdb

/-- Definitional unfolding of `Semigroup.HasNormalFactorization`. -/
lemma hasNormalFactorization_def {a b : C} (f : a ⟶ b) :
    HasNormalFactorization f =
      ∃ (c d : C) (q : a ⟶ c) (u : c ⟶ d) (hdb : subLE d b),
        IsRetraction q ∧ IsIso u ∧ f = q ≫ u ≫ incl hdb := rfl

/-- Simp characterization of `Semigroup.HasNormalFactorization`. -/
@[simp, grind =]
theorem hasNormalFactorization_iff {a b : C} {f : a ⟶ b} :
    HasNormalFactorization f ↔
      ∃ (c d : C) (q : a ⟶ c) (u : c ⟶ d) (hdb : subLE d b),
        IsRetraction q ∧ IsIso u ∧ f = q ≫ u ≫ incl hdb := Iff.rfl

end SubobjectAPI

end SubobjectCategorySection

section ConeSection

/-- A *cone* in a category with subobjects $C$ with vertex $z_\gamma \in C$ is a family of
morphisms $\gamma(c) : c \to z_\gamma$ natural with respect to inclusions and admitting at least one
isomorphism component. -/
structure Cone (C : Type u) [Category.{v} C] [SubobjectCategory C] where
  /-- The vertex $z_\gamma \in C$ of the cone. -/
  vertex : C
  /-- Component morphism $\gamma(c) : c \to z_\gamma$ for each object $c \in C$. -/
  app : ∀ c : C, c ⟶ vertex
  /-- Naturality along inclusions: $j(a, b) \gg \gamma(b) = \gamma(a)$ whenever $a \le b$. -/
  naturality' : ∀ {a b : C} (h : subLE a b), incl h ≫ app b = app a
  /-- Existence of at least one object $c \in C$ at which $\gamma(c)$ is an isomorphism. -/
  exists_isIso' : ∃ c : C, IsIso (app c)

variable {C : Type u} [Category.{v} C] [SubobjectCategory C]

/-- Naturality of a cone with respect to inclusions. -/
@[reassoc (attr := simp)]
theorem Cone.naturality (γ : Cone C) {a b : C} (h : subLE a b) :
    incl h ≫ γ.app b = γ.app a :=
  γ.naturality' h

/-- Every cone admits an object at which its component is an isomorphism. -/
theorem Cone.exists_isIso (γ : Cone C) : ∃ c : C, IsIso (γ.app c) :=
  γ.exists_isIso'

/-- Extensionality for `Cone C` via vertex equality and `eqToHom` transport, avoiding `HEq`. -/
@[ext (iff := false)]
theorem Cone.ext_of_vertex_eq {γ₁ γ₂ : Cone C} (hv : γ₁.vertex = γ₂.vertex)
    (happ : ∀ c : C, γ₁.app c ≫ eqToHom hv = γ₂.app c) : γ₁ = γ₂ := by
  cases γ₁ with | mk v₁ a₁ n₁ e₁ =>
  cases γ₂ with | mk v₂ a₂ n₂ e₂ =>
  dsimp at hv happ
  subst hv
  congr 1
  funext c
  simpa using happ c

/-- Extensionality equivalence for `Cone C` avoiding `HEq`. -/
theorem Cone.ext_iff {γ₁ γ₂ : Cone C} :
    γ₁ = γ₂ ↔
      ∃ hv : γ₁.vertex = γ₂.vertex, ∀ c : C, γ₁.app c ≫ eqToHom hv = γ₂.app c :=
  ⟨fun h ↦ h ▸ ⟨rfl, fun _ ↦ by simp⟩, fun ⟨hv, happ⟩ ↦ Cone.ext_of_vertex_eq hv happ⟩

/-- Left cancellation across all components of a cone: if $\gamma(c) \gg f = \gamma(c) \gg g$ for
all $c \in C$, then $f = g$. -/
theorem Cone.cancel_app_left (γ : Cone C) {z' : C} {f g : γ.vertex ⟶ z'}
    (h : ∀ c : C, γ.app c ≫ f = γ.app c ≫ g) : f = g := by
  obtain ⟨c, hc⟩ := γ.exists_isIso
  exact (cancel_epi (γ.app c)).mp (h c)

end ConeSection

section NormalCategorySection

/-- A *normal category* is a category with subobjects in which every inclusion splits, every
morphism admits a normal factorization, and every object is the vertex of an idempotent cone. -/
class NormalCategory (C : Type u) [Category.{v} C] extends SubobjectCategory C where
  /-- Every inclusion morphism $j(a, b)$ admits a retraction $q : b \to a$. -/
  split_incl : ∀ {a b : C} (h : subLE a b), ∃ q : b ⟶ a, incl h ≫ q = 𝟙 a
  /-- Every morphism admits a normal factorization $f = q \gg u \gg j$. -/
  has_normal_fac : ∀ {a b : C} (f : a ⟶ b), HasNormalFactorization f
  /-- Every object $c \in C$ is the vertex of an idempotent cone $\varepsilon$. -/
  exists_idempotent_cone : ∀ c : C, ∃ ε : Cone C, ε.vertex = c ∧ ε.app ε.vertex = 𝟙 ε.vertex

export NormalCategory (split_incl has_normal_fac exists_idempotent_cone)

section CanonicalFactorization

variable {C : Type u} [Category.{v} C] [NormalCategory C]

/-- Every inclusion in a normal category is a split monomorphism. -/
instance isSplitMono_incl {a b : C} (h : subLE a b) : IsSplitMono (incl h) :=
  let ⟨q, hq⟩ := split_incl h
  IsSplitMono.mk' ⟨q, hq⟩

/-- Every epimorphic inclusion in a normal category is an isomorphism. -/
theorem isIso_incl_of_epi {a b : C} (h : subLE a b) [Epi (incl h)] : IsIso (incl h) :=
  isIso_of_epi_of_isSplitMono (incl h)

/-- Existence of a canonical epi-inclusion factorization for every morphism in a normal
category. -/
theorem exists_canonical_fac {a b : C} (f : a ⟶ b) :
    ∃ d : C, ∃ hdb : subLE d b, ∃ p : a ⟶ d, Epi p ∧ p ≫ incl hdb = f := by
  obtain ⟨c, d, q, u, hdb, hq, hu, rfl⟩ := has_normal_fac f
  have _ : Epi q := hq.epi
  exact ⟨d, hdb, q ≫ u, inferInstance, Category.assoc q u (incl hdb)⟩

/-- Uniqueness of canonical epi-inclusion factorizations in a normal category. -/
theorem eq_of_epi_comp_incl {a b d₁ d₂ : C}
    (p₁ : a ⟶ d₁) [Epi p₁] (h₁ : subLE d₁ b)
    (p₂ : a ⟶ d₂) [Epi p₂] (h₂ : subLE d₂ b)
    (heq : p₁ ≫ incl h₁ = p₂ ≫ incl h₂) :
    ∃ hd : d₁ = d₂, p₁ ≫ eqToHom hd = p₂ := by
  obtain ⟨q₁, hq₁⟩ := split_incl h₁
  obtain ⟨q₂, hq₂⟩ := split_incl h₂
  have h12_comp : (incl h₁ ≫ q₂) ≫ incl h₂ = incl h₁ := by
    apply (cancel_epi p₁).mp
    calc p₁ ≫ (incl h₁ ≫ q₂) ≫ incl h₂
        = (p₁ ≫ incl h₁) ≫ q₂ ≫ incl h₂ := by simp only [Category.assoc]
      _ = (p₂ ≫ incl h₂) ≫ q₂ ≫ incl h₂ := by rw [heq]
      _ = p₂ ≫ (incl h₂ ≫ q₂) ≫ incl h₂ := by simp only [Category.assoc]
      _ = p₂ ≫ incl h₂ := by rw [hq₂, Category.id_comp]
      _ = p₁ ≫ incl h₁ := heq.symm
  have h21_comp : (incl h₂ ≫ q₁) ≫ incl h₁ = incl h₂ := by
    apply (cancel_epi p₂).mp
    calc p₂ ≫ (incl h₂ ≫ q₁) ≫ incl h₁
        = (p₂ ≫ incl h₂) ≫ q₁ ≫ incl h₁ := by simp only [Category.assoc]
      _ = (p₁ ≫ incl h₁) ≫ q₁ ≫ incl h₁ := by rw [heq]
      _ = p₁ ≫ (incl h₁ ≫ q₁) ≫ incl h₁ := by simp only [Category.assoc]
      _ = p₁ ≫ incl h₁ := by rw [hq₁, Category.id_comp]
      _ = p₂ ≫ incl h₂ := heq
  obtain ⟨h12, -⟩ := incl_of_comp h₁ h₂ (incl h₁ ≫ q₂) h12_comp
  obtain ⟨h21, -⟩ := incl_of_comp h₂ h₁ (incl h₂ ≫ q₁) h21_comp
  have hd : d₁ = d₂ := subLE_antisymm h12 h21
  refine ⟨hd, (comp_eqToHom_iff hd p₁ p₂).mpr ?_⟩
  apply (cancel_mono (incl h₁)).mp
  have hincl : eqToHom hd.symm ≫ incl h₁ = incl h₂ := by cases hd; simp
  rw [heq, Category.assoc, hincl]

/-- The unique image object $\mathrm{im}(f)$ in the canonical factorization of $f : a \to b$. -/
noncomputable def im {a b : C} (f : a ⟶ b) : C :=
  Classical.choose (exists_canonical_fac f)

/-- The image of $f : a \to b$ satisfies `subLE (im f) b`. -/
theorem im_subLE {a b : C} (f : a ⟶ b) : subLE (im f) b :=
  (Classical.choose_spec (exists_canonical_fac f)).1

/-- The canonical epimorphic component $f^\circ : a \to \mathrm{im}(f)$ of $f : a \to b$. -/
noncomputable def epiPart {a b : C} (f : a ⟶ b) : a ⟶ im f :=
  Classical.choose (Classical.choose_spec (exists_canonical_fac f)).2

/-- The epimorphic component $f^\circ$ is an epimorphism. -/
instance epi_epiPart {a b : C} (f : a ⟶ b) : Epi (epiPart f) :=
  (Classical.choose_spec (Classical.choose_spec (exists_canonical_fac f)).2).1

/-- Canonical factorization identity: $f^\circ \gg j(\mathrm{im}(f), b) = f$. -/
@[reassoc (attr := simp)]
theorem epiPart_comp_incl {a b : C} (f : a ⟶ b) :
    epiPart f ≫ incl (im_subLE f) = f :=
  (Classical.choose_spec (Classical.choose_spec (exists_canonical_fac f)).2).2

/-- Uniqueness of the image object in any epi-inclusion factorization $f = p \gg j(d, b)$. -/
theorem im_eq_of_epi_comp_incl {a b d : C} {f : a ⟶ b}
    (p : a ⟶ d) [Epi p] (hdb : subLE d b) (hfac : p ≫ incl hdb = f) :
    im f = d :=
  (eq_of_epi_comp_incl (epiPart f) (im_subLE f) p hdb
    ((epiPart_comp_incl f).trans hfac.symm)).1

/-- Uniqueness of the epimorphic component in any epi-inclusion factorization
$f = p \gg j(d, b)$. -/
theorem epiPart_eq_of_epi_comp_incl {a b d : C} {f : a ⟶ b}
    (p : a ⟶ d) [Epi p] (hdb : subLE d b) (hfac : p ≫ incl hdb = f) :
    epiPart f ≫ eqToHom (im_eq_of_epi_comp_incl p hdb hfac) = p :=
  (eq_of_epi_comp_incl (epiPart f) (im_subLE f) p hdb
    ((epiPart_comp_incl f).trans hfac.symm)).2

/-- For an epimorphism $p : a \to b$, $\mathrm{im}(p) = b$. -/
@[simp]
theorem im_of_epi {a b : C} (p : a ⟶ b) [Epi p] : im p = b :=
  im_eq_of_epi_comp_incl p (subLE_refl b) (by simp)

/-- For an epimorphism $p : a \to b$, $p^\circ \gg \mathrm{eqToHom} = p$. -/
theorem epiPart_of_epi {a b : C} (p : a ⟶ b) [Epi p] :
    epiPart p ≫ eqToHom (im_of_epi p) = p :=
  epiPart_eq_of_epi_comp_incl p (subLE_refl b) (by simp)

/-- Image object of a composition:
$\mathrm{im}(f \gg g) = \mathrm{im}(j(\mathrm{im}(f), b) \gg g)$. -/
theorem im_comp_eq {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    im (f ≫ g) = im (incl (im_subLE f) ≫ g) := by
  have hfac : (epiPart f ≫ epiPart (incl (im_subLE f) ≫ g)) ≫
      incl (im_subLE (incl (im_subLE f) ≫ g)) = f ≫ g := by
    rw [Category.assoc, epiPart_comp_incl, ← Category.assoc, epiPart_comp_incl]
  exact im_eq_of_epi_comp_incl _ _ hfac

/-- Nambooripad's epi-component composition law:
$(f \gg g)^\circ = f^\circ \gg (j(\mathrm{im}(f), b) \gg g)^\circ$ (up to `eqToHom`). -/
theorem epiPart_comp_eq {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    epiPart (f ≫ g) ≫ eqToHom (im_comp_eq f g) =
      epiPart f ≫ epiPart (incl (im_subLE f) ≫ g) := by
  have hfac : (epiPart f ≫ epiPart (incl (im_subLE f) ≫ g)) ≫
      incl (im_subLE (incl (im_subLE f) ≫ g)) = f ≫ g := by
    rw [Category.assoc, epiPart_comp_incl, ← Category.assoc, epiPart_comp_incl]
  exact epiPart_eq_of_epi_comp_incl _ _ hfac

/-- When $f : a \to b$ is an epimorphism, $\mathrm{im}(f \gg g) = \mathrm{im}(g)$. -/
theorem im_epi_comp {a b c : C} (f : a ⟶ b) [Epi f] (g : b ⟶ c) :
    im (f ≫ g) = im g :=
  im_eq_of_epi_comp_incl (f ≫ epiPart g) (im_subLE g) (by rw [Category.assoc, epiPart_comp_incl])

/-- When $f : a \to b$ is an epimorphism, $(f \gg g)^\circ \gg \mathrm{eqToHom} = f \gg g^\circ$. -/
theorem epiPart_epi_comp {a b c : C} (f : a ⟶ b) [Epi f] (g : b ⟶ c) :
    epiPart (f ≫ g) ≫ eqToHom (im_epi_comp f g) = f ≫ epiPart g :=
  epiPart_eq_of_epi_comp_incl (f ≫ epiPart g) (im_subLE g)
    (by rw [Category.assoc, epiPart_comp_incl])

/-- Every epimorphic component `epiPart f` is a split epimorphism. -/
instance isSplitEpi_epiPart {a b : C} (f : a ⟶ b) : IsSplitEpi (epiPart f) := by
  obtain ⟨c, d, q, u, hdb, hq, hu, rfl⟩ := has_normal_fac f
  have _ : Epi q := hq.epi
  have hd : im (q ≫ u ≫ incl hdb) = d :=
    im_eq_of_epi_comp_incl (q ≫ u) hdb (Category.assoc q u (incl hdb))
  have hfac : epiPart (q ≫ u ≫ incl hdb) = (q ≫ u) ≫ eqToHom hd.symm :=
    (comp_eqToHom_iff hd _ _).mp
      (epiPart_eq_of_epi_comp_incl (q ≫ u) hdb (Category.assoc q u (incl hdb)))
  have _ : IsSplitEpi q := hq.isSplitEpi
  have _ : IsSplitEpi (q ≫ u) := inferInstance
  rw [hfac]
  infer_instance

/-- If $m : a \to b$ is a monomorphism, then its epimorphic component $m^\circ$ is an
isomorphism. -/
theorem isIso_epiPart_of_mono {a b : C} (m : a ⟶ b) [Mono m] : IsIso (epiPart m) := by
  have _ : Mono (epiPart m) := mono_of_mono_fac (epiPart_comp_incl m)
  exact isIso_of_mono_of_isSplitEpi (epiPart m)

/-- Every monomorphism $m : a \to b$ in a normal category factors as
$m = u \gg j(\mathrm{im}(m), b)$ with $u$ an isomorphism. -/
theorem exists_isIso_comp_incl_of_mono {a b : C} (m : a ⟶ b) [Mono m] :
    ∃ u : a ⟶ im m, IsIso u ∧ m = u ≫ incl (im_subLE m) :=
  ⟨epiPart m, isIso_epiPart_of_mono m, (epiPart_comp_incl m).symm⟩

/-- Every normal category is balanced: any morphism that is both epic and monic is an
isomorphism. -/
theorem isIso_of_epi_of_mono {a b : C} (f : a ⟶ b) [Epi f] [Mono f] : IsIso f := by
  have _ : IsIso (epiPart f) := isIso_epiPart_of_mono f
  rw [← epiPart_of_epi f]
  infer_instance

/-- The image of an inclusion `incl h : a ⟶ b` is `a`. -/
@[simp]
theorem im_incl {a b : C} (h : subLE a b) : im (incl h) = a :=
  im_eq_of_epi_comp_incl (𝟙 a) h (Category.id_comp (incl h))

/-- The epimorphic component of an inclusion `incl h : a ⟶ b` is `eqToHom (im_incl h).symm`. -/
theorem epiPart_incl {a b : C} (h : subLE a b) :
    epiPart (incl h) = eqToHom (im_incl h).symm := by
  have h0 := epiPart_eq_of_epi_comp_incl (𝟙 a) h (Category.id_comp (incl h))
  exact (comp_eqToHom_iff (im_incl h) (epiPart (incl h)) (𝟙 a)).mp h0 |>.trans
    (Category.id_comp _)

end CanonicalFactorization

end NormalCategorySection

section ConeSemigroupSection

variable {C : Type u} [Category.{v} C] [NormalCategory C]

private lemma cone_app_congr {γ : Cone C} {a b : C} (h : a = b) :
    γ.app a = eqToHom h ≫ γ.app b := by
  subst h; simp

private lemma cone_app_vertex_eq {μ : Cone C} (hμid : μ.app μ.vertex = 𝟙 μ.vertex)
    {v : C} (hv : μ.vertex = v) : μ.app v = eqToHom hv.symm := by
  subst hv; exact hμid

private lemma incl_eq_eqToHom {a b : C} (h : subLE a b) (heq : a = b) :
    incl h = eqToHom heq := by
  subst heq; simp

private lemma incl_congr_left {a a' b : C} (ha : a = a') (h : subLE a b) (h' : subLE a' b) :
    incl h = eqToHom ha ≫ incl h' := by
  subst ha; simp

private lemma epiPart_comp_eqToHom_of_im_eq {a b : C} (f : a ⟶ b) (h : im f = b) :
    epiPart f ≫ eqToHom h = f := by
  rw [← incl_eq_eqToHom (im_subLE f) h, epiPart_comp_incl]

/-- Post-composition of a cone $\gamma$ with an epimorphism $f : z_\gamma \to z'$. -/
def Cone.compEpi (γ : Cone C) {z' : C} (f : γ.vertex ⟶ z') [Epi f] : Cone C where
  vertex := z'
  app c := γ.app c ≫ f
  naturality' h := by rw [← Category.assoc, γ.naturality h]
  exists_isIso' := by
    obtain ⟨c, hc⟩ := γ.exists_isIso
    obtain ⟨e, d', q, u, hdb, ⟨hez, hq⟩, hu, hfac⟩ := has_normal_fac f
    have _ : Epi (incl hdb) := by
      have hfac' : (q ≫ u) ≫ incl hdb = f := by rw [Category.assoc, ← hfac]
      exact epi_of_epi_fac hfac'
    have _ : IsIso (incl hdb) := isIso_incl_of_epi hdb
    let m : e ⟶ c := incl hez ≫ inv (γ.app c)
    have _ : Mono m := mono_comp _ _
    have _ : IsIso (epiPart m) := isIso_epiPart_of_mono m
    refine ⟨im m, ?_⟩
    have happ : γ.app (im m) = inv (epiPart m) ≫ incl hez := by
      rw [← γ.naturality (im_subLE m), IsIso.eq_inv_comp, epiPart_comp_incl_assoc m]
      simp [m]
    have hcomp : γ.app (im m) ≫ f = inv (epiPart m) ≫ u ≫ incl hdb := by
      rw [happ, hfac, Category.assoc, ← Category.assoc (incl hez) q, hq, Category.id_comp]
    rw [hcomp]
    infer_instance

/-- Vertex of `Cone.compEpi`. -/
@[simp]
theorem Cone.compEpi_vertex (γ : Cone C) {z' : C} (f : γ.vertex ⟶ z') [Epi f] :
    (γ.compEpi f).vertex = z' := rfl

/-- Component evaluation of `Cone.compEpi`. -/
@[simp]
theorem Cone.compEpi_app (γ : Cone C) {z' : C} (f : γ.vertex ⟶ z') [Epi f] (c : C) :
    (γ.compEpi f).app c = γ.app c ≫ f := rfl

/-- Post-composing a cone with the identity morphism returns the same cone. -/
@[simp]
theorem Cone.compEpi_id (γ : Cone C) : γ.compEpi (𝟙 γ.vertex) = γ :=
  Cone.ext_of_vertex_eq rfl fun c ↦ by simp

/-- Post-composition of cones with epimorphisms is associative. -/
@[simp]
theorem Cone.compEpi_compEpi (γ : Cone C) {z' z'' : C}
    (f : γ.vertex ⟶ z') (g : z' ⟶ z'') [Epi f] [hg : Epi g] :
    @Cone.compEpi _ _ _ (γ.compEpi f) z'' g hg = γ.compEpi (f ≫ g) :=
  Cone.ext_of_vertex_eq rfl fun c ↦ by
    change ((γ.app c ≫ f) ≫ g) ≫ eqToHom rfl = γ.app c ≫ f ≫ g
    simp [Category.assoc]

/-- Transporting `Cone.compEpi` along an equality of codomains. -/
theorem Cone.compEpi_eqToHom (γ : Cone C) {z' z'' : C} (h : z' = z'')
    (f : γ.vertex ⟶ z') [Epi f] :
    @Cone.compEpi _ _ _ (γ.compEpi f) z'' (eqToHom h)
        (inferInstanceAs (Epi (eqToHom h))) =
      γ.compEpi (f ≫ eqToHom h) :=
  Cone.compEpi_compEpi γ f (eqToHom h)

/-- Left cancellation for `Cone.compEpi`: $\gamma * f = \gamma * g$ implies
$f \gg \mathrm{eqToHom} = g$. -/
theorem Cone.eq_of_compEpi_eq {γ : Cone C} {z₁ z₂ : C}
    {f : γ.vertex ⟶ z₁} {g : γ.vertex ⟶ z₂} [Epi f] [Epi g]
    (h : γ.compEpi f = γ.compEpi g) :
    ∃ hz : z₁ = z₂, f ≫ eqToHom hz = g := by
  obtain ⟨hv, happ⟩ := Cone.ext_iff.mp h
  exact ⟨hv, γ.cancel_app_left fun c ↦ by simpa [Category.assoc] using happ c⟩

private lemma epiPart_comp_epiPart_cone {γ δ η : Cone C} :
    ∃ hv : im (η.app (im (δ.app γ.vertex))) = im (δ.app γ.vertex ≫ epiPart (η.app δ.vertex)),
      epiPart (δ.app γ.vertex) ≫ epiPart (η.app (im (δ.app γ.vertex))) ≫ eqToHom hv =
        epiPart (δ.app γ.vertex ≫ epiPart (η.app δ.vertex)) := by
  set f := δ.app γ.vertex
  set g := epiPart (η.app δ.vertex)
  have him_nat : incl (im_subLE f) ≫ η.app δ.vertex = η.app (im f) :=
    η.naturality (im_subLE f)
  have hfac_eta : epiPart (incl (im_subLE f) ≫ g) ≫
      incl (subLE_trans (im_subLE (incl (im_subLE f) ≫ g)) (im_subLE (η.app δ.vertex))) =
      η.app (im f) := by
    rw [← incl_comp (im_subLE (incl (im_subLE f) ≫ g)) (im_subLE (η.app δ.vertex)),
      ← Category.assoc, epiPart_comp_incl, Category.assoc, epiPart_comp_incl, him_nat]
  have him_mid : im (η.app (im f)) = im (incl (im_subLE f) ≫ g) :=
    im_eq_of_epi_comp_incl _ _ hfac_eta
  have him_eq : im (η.app (im f)) = im (f ≫ g) :=
    him_mid.trans (im_comp_eq f g).symm
  refine ⟨him_eq, ?_⟩
  have h1 := epiPart_comp_eq f g
  have h2 := epiPart_eq_of_epi_comp_incl _ _ hfac_eta
  have h2' : epiPart (η.app (im f)) ≫ eqToHom him_mid = epiPart (incl (im_subLE f) ≫ g) := h2
  have h1' : epiPart f ≫ epiPart (incl (im_subLE f) ≫ g) ≫ eqToHom (im_comp_eq f g).symm =
      epiPart (f ≫ g) := by
    rw [← Category.assoc, ← h1, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  calc epiPart f ≫ epiPart (η.app (im f)) ≫ eqToHom him_eq
      = epiPart f ≫ (epiPart (η.app (im f)) ≫ eqToHom him_mid) ≫
          eqToHom (im_comp_eq f g).symm := by
        simp only [Category.assoc, eqToHom_trans]
    _ = epiPart f ≫ epiPart (incl (im_subLE f) ≫ g) ≫ eqToHom (im_comp_eq f g).symm := by
        rw [h2']
    _ = epiPart (f ≫ g) := h1'

/-- The *cone semigroup* on a normal category $C$ under $\gamma \cdot \delta = \gamma *
(\delta(z_\gamma))^\circ$. -/
noncomputable instance instSemigroupCone : Semigroup (Cone C) where
  mul γ δ := γ.compEpi (epiPart (δ.app γ.vertex))
  mul_assoc γ δ η := by
    obtain ⟨hv, hepi⟩ := epiPart_comp_epiPart_cone (γ := γ) (δ := δ) (η := η)
    refine Cone.ext_of_vertex_eq hv fun c ↦ ?_
    change ((γ.app c ≫ epiPart (δ.app γ.vertex)) ≫
        epiPart (η.app (im (δ.app γ.vertex)))) ≫ eqToHom hv =
      γ.app c ≫ epiPart (δ.app γ.vertex ≫ epiPart (η.app δ.vertex))
    rw [Category.assoc, Category.assoc, hepi]

/-- Vertex of a product of cones: $z_{\gamma \cdot \delta} = \mathrm{im}(\delta(z_\gamma))$. -/
@[simp]
theorem cone_mul_vertex (γ δ : Cone C) : (γ * δ).vertex = im (δ.app γ.vertex) := rfl

/-- Component formula for a product of cones: $(\gamma \cdot \delta)(c) = \gamma(c) \gg
(\delta(z_\gamma))^\circ$. -/
@[simp]
theorem cone_mul_app (γ δ : Cone C) (c : C) :
    (γ * δ).app c = γ.app c ≫ epiPart (δ.app γ.vertex) := rfl

/-- Characterization of idempotent cones: $\mu^2 = \mu \iff \mu(z_\mu) = \mathbb{1}_{z_\mu}$. -/
theorem isIdempotentElem_cone_iff {μ : Cone C} :
    IsIdempotentElem μ ↔ μ.app μ.vertex = 𝟙 μ.vertex := by
  constructor
  · intro h
    obtain ⟨hv, happ⟩ := Cone.ext_iff.mp h
    have hv' : im (μ.app μ.vertex) = μ.vertex := hv
    have hepi : epiPart (μ.app μ.vertex) ≫ eqToHom hv' = 𝟙 μ.vertex :=
      μ.cancel_app_left fun c ↦ by simpa [Category.assoc] using happ c
    rw [← epiPart_comp_eqToHom_of_im_eq (μ.app μ.vertex) hv', hepi]
  · intro h
    have _ : Epi (μ.app μ.vertex) := by rw [h]; infer_instance
    have hv : im (μ.app μ.vertex) = μ.vertex := im_of_epi (μ.app μ.vertex)
    refine Cone.ext_of_vertex_eq hv fun c ↦ ?_
    have hepi : epiPart (μ.app μ.vertex) ≫ eqToHom hv = 𝟙 μ.vertex :=
      (epiPart_of_epi (μ.app μ.vertex)).trans h
    simp [Category.assoc, hepi]

/-- Explicit semigroup inverse of a cone $\gamma$: if $\mu$ is an idempotent cone with vertex
$z_\gamma$ and $\gamma(d)$ is an isomorphism, then $\chi = \mu * \gamma(d)^{-1}$ is a semigroup
inverse of $\gamma$. -/
theorem isSemigroupInverse_compEpi_inv {γ μ : Cone C} {d : C}
    (hμv : μ.vertex = γ.vertex) (hμid : μ.app μ.vertex = 𝟙 μ.vertex)
    [IsIso (γ.app d)] :
    IsSemigroupInverse γ (μ.compEpi (eqToHom hμv ≫ inv (γ.app d))) := by
  let f : μ.vertex ⟶ d := eqToHom hμv ≫ inv (γ.app d)
  let χ : Cone C := μ.compEpi f
  have hχγ_v : im (γ.app d) = μ.vertex := (im_of_epi (γ.app d)).trans hμv.symm
  have hχγ_eq : χ * γ = μ := Cone.ext_of_vertex_eq hχγ_v fun c ↦ by
    have happ_epi : epiPart (γ.app d) ≫ eqToHom (im_of_epi (γ.app d)) = γ.app d :=
      epiPart_of_epi (γ.app d)
    simp only [cone_mul_app, Cone.compEpi_app, Cone.compEpi_vertex, χ, f]
    calc ((μ.app c ≫ eqToHom hμv ≫ inv (γ.app d)) ≫ epiPart (γ.app d)) ≫
          eqToHom hχγ_v
        = μ.app c ≫ eqToHom hμv ≫ inv (γ.app d) ≫
            (epiPart (γ.app d) ≫ eqToHom (im_of_epi (γ.app d))) ≫ eqToHom hμv.symm := by
          simp only [Category.assoc, eqToHom_trans]
      _ = μ.app c ≫ eqToHom hμv ≫ inv (γ.app d) ≫ γ.app d ≫ eqToHom hμv.symm := by
            rw [happ_epi]
      _ = μ.app c := by simp
  have hχapp : χ.app γ.vertex = inv (γ.app d) := by
    have hμapp : μ.app γ.vertex = eqToHom hμv.symm := cone_app_vertex_eq hμid hμv
    simp [χ, f, hμapp]
  have hγχ_v : im (χ.app γ.vertex) = d := by
    have _ : Epi (inv (γ.app d)) := inferInstance
    rw [hχapp]; exact im_of_epi (inv (γ.app d))
  have hγχ_epi : epiPart (χ.app γ.vertex) ≫ eqToHom hγχ_v = inv (γ.app d) :=
    (epiPart_comp_eqToHom_of_im_eq (χ.app γ.vertex) hγχ_v).trans hχapp
  have hγχγ_v : im (γ.app (im (χ.app γ.vertex))) = γ.vertex := by
    rw [cone_app_congr hγχ_v, im_epi_comp, im_of_epi]
  have hγχγ : γ * χ * γ = γ := Cone.ext_of_vertex_eq hγχγ_v fun c ↦ by
    have happ_congr : γ.app (im (χ.app γ.vertex)) = eqToHom hγχ_v ≫ γ.app d :=
      cone_app_congr hγχ_v
    have h1 : epiPart (γ.app (im (χ.app γ.vertex))) ≫ eqToHom hγχγ_v =
        eqToHom hγχ_v ≫ γ.app d := by
      rw [epiPart_comp_eqToHom_of_im_eq (γ.app (im (χ.app γ.vertex))) hγχγ_v, happ_congr]
    have hcomp : epiPart (χ.app γ.vertex) ≫ epiPart (γ.app (im (χ.app γ.vertex))) ≫
        eqToHom hγχγ_v = 𝟙 γ.vertex := by
      rw [h1, ← Category.assoc, hγχ_epi, IsIso.inv_hom_id]
    change ((γ.app c ≫ epiPart (χ.app γ.vertex)) ≫
        epiPart (γ.app (im (χ.app γ.vertex)))) ≫ eqToHom hγχγ_v = γ.app c
    rw [Category.assoc, Category.assoc, hcomp, Category.comp_id]
  have hχμ : χ.app μ.vertex = f := by
    have hμapp : μ.app μ.vertex = 𝟙 μ.vertex := hμid
    simp [χ, hμapp]
  have him_χμ : im (χ.app μ.vertex) = d := by
    have _ : Epi f := inferInstance
    rw [hχμ]; exact im_of_epi f
  have hμχ : μ * χ = χ := Cone.ext_of_vertex_eq him_χμ fun c ↦ by
    have hepi_μ : epiPart (χ.app μ.vertex) ≫ eqToHom him_χμ = f :=
      (epiPart_comp_eqToHom_of_im_eq (χ.app μ.vertex) him_χμ).trans hχμ
    change (μ.app c ≫ epiPart (χ.app μ.vertex)) ≫ eqToHom him_χμ = μ.app c ≫ f
    rw [Category.assoc, hepi_μ]
  exact isSemigroupInverse_iff.mpr ⟨hγχγ, by rw [hχγ_eq, hμχ]⟩

/-- The cone semigroup `Cone C` of any normal category $C$ is regular. -/
theorem isRegular_cone : Semigroup.IsRegular (Cone C) := by
  intro γ
  obtain ⟨μ, hμv, hμid⟩ := exists_idempotent_cone γ.vertex
  obtain ⟨d, hd⟩ := γ.exists_isIso
  have _ := hd
  have hinv := isSemigroupInverse_compEpi_inv (d := d) hμv hμid
  exact hinv.isInnerInverse_left.isVonNeumannRegularElem

/-- Green's $\mathcal{L}$-preorder on `Cone C`: $\gamma \le_{\mathcal{L}} \delta \iff
z_\gamma \le z_\delta$. -/
theorem cone_greenLLE_iff {γ δ : Cone C} :
    GreenLLE γ δ ↔ subLE γ.vertex δ.vertex := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := greenLLE_iff.mp h
    cases u with
    | one =>
      have hEq : δ = γ := WithOne.coe_inj.mp ((one_mul _).symm.trans hu)
      rw [hEq]; exact subLE_refl _
    | coe η =>
      have hEq : η * δ = γ := WithOne.coe_inj.mp ((WithOne.coe_mul η δ).trans hu)
      rw [← hEq, cone_mul_vertex]
      exact im_subLE _
  · intro hsub
    obtain ⟨d, hd⟩ := δ.exists_isIso
    let m : γ.vertex ⟶ d := incl hsub ≫ inv (δ.app d)
    have _ : Mono m := mono_comp _ _
    have _ : IsIso (epiPart m) := isIso_epiPart_of_mono m
    let η : Cone C := γ.compEpi (epiPart m)
    have hδ_nat : δ.app (im m) = inv (epiPart m) ≫ incl hsub := by
      have hm : m ≫ δ.app d = incl hsub := by simp [m]
      rw [← δ.naturality (im_subLE m), IsIso.eq_inv_comp, ← Category.assoc, epiPart_comp_incl m,
        hm]
    have him : im (δ.app (im m)) = γ.vertex :=
      im_eq_of_epi_comp_incl (inv (epiPart m)) hsub hδ_nat.symm
    have hepi : epiPart (δ.app (im m)) ≫ eqToHom him = inv (epiPart m) :=
      epiPart_eq_of_epi_comp_incl (inv (epiPart m)) hsub hδ_nat.symm
    have hmul : η * δ = γ := Cone.ext_of_vertex_eq him fun c ↦ by
      simp [η, Category.assoc, hepi]
    exact hmul ▸ greenLLE_mul_left η δ

/-- Green's $\mathcal{L}$-equivalence on `Cone C`: $\gamma \mathrel{\mathcal{L}} \delta \iff
z_\gamma = z_\delta$. -/
theorem cone_greenL_iff {γ δ : Cone C} :
    GreenL γ δ ↔ γ.vertex = δ.vertex := by
  rw [greenL_iff, cone_greenLLE_iff, cone_greenLLE_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ subLE_antisymm h1 h2, fun h ↦ h ▸ ⟨subLE_refl _, subLE_refl _⟩⟩

/-- Green's $\mathcal{R}$-preorder on `Cone C`: $\gamma \le_{\mathcal{R}} \delta \iff
\exists f : z_\delta \to z_\gamma,\, \mathrm{Epi}(f) \land \gamma = \delta * f$. -/
theorem cone_greenRLE_iff {γ δ : Cone C} :
    GreenRLE γ δ ↔ ∃ (f : δ.vertex ⟶ γ.vertex) (_ : Epi f), γ = δ.compEpi f := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := greenRLE_iff.mp h
    cases u with
    | one =>
      have hEq : δ = γ := WithOne.coe_inj.mp ((mul_one _).symm.trans hu)
      subst hEq
      exact ⟨𝟙 _, inferInstance, (Cone.compEpi_id _).symm⟩
    | coe η =>
      have hEq : δ * η = γ := WithOne.coe_inj.mp ((WithOne.coe_mul δ η).trans hu)
      have hv : im (η.app δ.vertex) = γ.vertex := congrArg Cone.vertex hEq
      have hgoal : δ * η = δ.compEpi (epiPart (η.app δ.vertex) ≫ eqToHom hv) :=
        Cone.ext_of_vertex_eq hv fun c ↦ by simp [Category.assoc]
      exact ⟨epiPart (η.app δ.vertex) ≫ eqToHom hv, inferInstance, hEq.symm.trans hgoal⟩
  · rintro ⟨f, _, hγ⟩
    obtain ⟨μ, hμv, hμid⟩ := exists_idempotent_cone δ.vertex
    let η : Cone C := μ.compEpi (eqToHom hμv ≫ f)
    have hη_app : η.app δ.vertex = f := by
      have hμapp : μ.app δ.vertex = eqToHom hμv.symm := cone_app_vertex_eq hμid hμv
      simp [η, hμapp]
    have him : im (η.app δ.vertex) = γ.vertex := by rw [hη_app]; exact im_of_epi f
    have hmul : δ * η = δ.compEpi f := Cone.ext_of_vertex_eq him fun c ↦ by
      have h0 : epiPart (η.app δ.vertex) ≫ eqToHom him = f :=
        (epiPart_comp_eqToHom_of_im_eq (η.app δ.vertex) him).trans hη_app
      change (δ.app c ≫ epiPart (η.app δ.vertex)) ≫ eqToHom him = δ.app c ≫ f
      rw [Category.assoc, h0]
    rw [hγ, ← hmul]
    exact greenRLE_mul_right δ η

/-- When $\delta$ is idempotent, $\gamma \le_{\mathcal{R}} \delta$ iff $\gamma(z_\delta)$ is an
epimorphism satisfying $\gamma = \delta * \gamma(z_\delta)$. -/
theorem cone_greenRLE_of_isIdempotentElem {γ δ : Cone C} (hδ : IsIdempotentElem δ) :
    GreenRLE γ δ ↔
      ∃ h : Epi (γ.app δ.vertex),
        γ = let _ : Epi (γ.app δ.vertex) := h; δ.compEpi (γ.app δ.vertex) := by
  rw [cone_greenRLE_iff]
  have hδid : δ.app δ.vertex = 𝟙 δ.vertex := isIdempotentElem_cone_iff.mp hδ
  constructor
  · rintro ⟨f, hf, hγ⟩
    have happ_c : ∀ c : C, γ.app c = δ.app c ≫ f := fun c ↦ by
      simpa using (Cone.ext_iff.mp hγ).2 c
    have happ : γ.app δ.vertex = f := by
      rw [happ_c δ.vertex, hδid, Category.id_comp]
    have hEpi : Epi (γ.app δ.vertex) := by rw [happ]; infer_instance
    refine ⟨hEpi, Cone.ext_of_vertex_eq rfl fun c ↦ ?_⟩
    simp [happ_c c, happ]
  · rintro ⟨hEpi, hEq⟩
    exact ⟨γ.app δ.vertex, hEpi, hEq⟩

/-- Green's $\mathcal{R}$-equivalence on `Cone C`: $\gamma \mathrel{\mathcal{R}} \delta \iff
\exists h : z_\delta \to z_\gamma,\, \mathrm{IsIso}(h) \land \gamma = \delta * h$. -/
theorem cone_greenR_iff {γ δ : Cone C} :
    GreenR γ δ ↔
      ∃ (h : δ.vertex ⟶ γ.vertex) (hh : IsIso h),
        γ = let _ : IsIso h := hh; δ.compEpi h := by
  constructor
  · intro hR
    obtain ⟨f, hf, hγ⟩ := cone_greenRLE_iff.mp hR.1
    obtain ⟨g, hg, hδ⟩ := cone_greenRLE_iff.mp hR.2
    have hγ_app : ∀ c : C, γ.app c = δ.app c ≫ f := fun c ↦ by
      have := (Cone.ext_iff.mp hγ).2 c
      simpa using this
    have hδ_app : ∀ c : C, δ.app c = γ.app c ≫ g := fun c ↦ by
      have := (Cone.ext_iff.mp hδ).2 c
      simpa using this
    have hfg : f ≫ g = 𝟙 δ.vertex := (δ.cancel_app_left fun c ↦ by
      rw [Category.comp_id, ← Category.assoc, ← hγ_app c, ← hδ_app c]).symm
    have hgf : g ≫ f = 𝟙 γ.vertex := (γ.cancel_app_left fun c ↦ by
      rw [Category.comp_id, ← Category.assoc, ← hδ_app c, ← hγ_app c]).symm
    exact ⟨f, ⟨⟨g, hfg, hgf⟩⟩, hγ⟩
  · intro hR
    rcases hR with ⟨h, hIso, hγ⟩
    have _ : IsIso h := hIso
    have hEpi : Epi h := inferInstance
    have hEpiInv : Epi (@inv _ _ _ _ h hIso) := inferInstance
    have h1 : GreenRLE (@Cone.compEpi _ _ _ δ _ h hEpi) δ :=
      cone_greenRLE_iff.mpr ⟨h, hEpi, rfl⟩
    have hid : @Cone.compEpi _ _ _ δ _ (h ≫ @inv _ _ _ _ h hIso) inferInstance = δ :=
      Cone.ext_of_vertex_eq rfl fun c ↦ by simp
    have h2 : GreenRLE δ (@Cone.compEpi _ _ _ δ _ h hEpi) :=
      cone_greenRLE_iff.mpr ⟨@inv _ _ _ _ h hIso, hEpiInv,
        ((Cone.compEpi_compEpi δ h (@inv _ _ _ _ h hIso)).trans hid).symm⟩
    rw [← hγ] at h1 h2
    exact ⟨h1, h2⟩

/-- Rees natural partial order on idempotent cones: for idempotent cones $\mu, \nu$,
$\nu \le_{\mathcal{E}} \mu$ iff $\nu(z_\mu)$ is a retraction with $\nu = \mu * \nu(z_\mu)$. -/
theorem cone_idempotent_naturalLE_iff {μ ν : Cone C}
    (hμ : IsIdempotentElem μ) (hν : IsIdempotentElem ν) :
    ν * μ = ν ∧ μ * ν = ν ↔
      ∃ h : IsRetraction (ν.app μ.vertex),
        ν = let _ : Epi (ν.app μ.vertex) := h.epi; μ.compEpi (ν.app μ.vertex) := by
  have hμid : μ.app μ.vertex = 𝟙 μ.vertex := isIdempotentElem_cone_iff.mp hμ
  have hνid : ν.app ν.vertex = 𝟙 ν.vertex := isIdempotentElem_cone_iff.mp hν
  constructor
  · rintro ⟨hνμ, hμν⟩
    have hL : GreenLLE ν μ := hνμ ▸ greenLLE_mul_left ν μ
    have hsub : subLE ν.vertex μ.vertex := cone_greenLLE_iff.mp hL
    have hret : IsRetraction (ν.app μ.vertex) := ⟨hsub, by rw [ν.naturality hsub, hνid]⟩
    have hR : GreenRLE ν μ := hμν ▸ greenRLE_mul_right μ ν
    obtain ⟨_, hcomp⟩ := (cone_greenRLE_of_isIdempotentElem hμ).mp hR
    exact ⟨hret, hcomp⟩
  · rintro ⟨hret, hcomp⟩
    have hEpi : Epi (ν.app μ.vertex) := hret.epi
    obtain ⟨hsub, _⟩ := hret
    have hμα : μ.app ν.vertex = incl hsub := by
      rw [← μ.naturality hsub, hμid, Category.comp_id]
    have him₁ : im (μ.app ν.vertex) = ν.vertex := by rw [hμα]; exact im_incl hsub
    have hνμ : ν * μ = ν := Cone.ext_of_vertex_eq him₁ fun c ↦ by
      have hincl := incl_congr_left him₁ (im_subLE (μ.app ν.vertex)) hsub
      have h0 : (epiPart (μ.app ν.vertex) ≫ eqToHom him₁) ≫ incl hsub = incl hsub := by
        rw [Category.assoc, ← hincl, epiPart_comp_incl, hμα]
      have hepi : epiPart (μ.app ν.vertex) ≫ eqToHom him₁ = 𝟙 ν.vertex :=
        (cancel_mono (incl hsub)).mp (by rw [Category.id_comp]; exact h0)
      change (ν.app c ≫ epiPart (μ.app ν.vertex)) ≫ eqToHom him₁ = ν.app c
      rw [Category.assoc, hepi, Category.comp_id]
    have him₂ : im (ν.app μ.vertex) = ν.vertex := im_of_epi (ν.app μ.vertex)
    have hμν : μ * ν = ν := Cone.ext_of_vertex_eq him₂ fun c ↦ by
      have hepi : epiPart (ν.app μ.vertex) ≫ eqToHom him₂ = ν.app μ.vertex :=
        epiPart_of_epi (ν.app μ.vertex)
      have happ_c : ν.app c = μ.app c ≫ ν.app μ.vertex := by
        simpa using (Cone.ext_iff.mp hcomp).2 c
      change (μ.app c ≫ epiPart (ν.app μ.vertex)) ≫ eqToHom him₂ = ν.app c
      rw [Category.assoc, hepi, ← happ_c]
    exact ⟨hνμ, hμν⟩

end ConeSemigroupSection

section FunctorsAndIsoSection

/-- A functor $F : C \to D$ between categories with subobjects is *inclusion-preserving* if it maps
every inclusion morphism in $C$ to an inclusion morphism in $D$. -/
class IsInclusionPreserving {C : Type u₁} [Category.{v₁} C] [SubobjectCategory C]
    {D : Type u₂} [Category.{v₂} D] [SubobjectCategory D] (F : C ⥤ D) : Prop where
  /-- Every inclusion `incl h` is mapped by `F` to an inclusion in `D`. -/
  map_incl : ∀ {a b : C} (h : subLE a b), IsInclusion (F.map (incl h))

/-- The identity functor is inclusion-preserving. -/
instance instIsInclusionPreservingId (C : Type u₁) [Category.{v₁} C] [SubobjectCategory C] :
    IsInclusionPreserving (𝟭 C) where
  map_incl h := ⟨h, rfl⟩

private lemma map_eqToHom' {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    (F : C ⥤ D) {a b : C} (h : a = b) :
    F.map (eqToHom h) = eqToHom (congrArg F.obj h) := by
  subst h; simp

private lemma app_eqToHom_comp {C : Type u₁} [Category.{v₁} C] [SubobjectCategory C]
    (γ : Cone C) {a b : C} (h : a = b) :
    γ.app a = eqToHom h ≫ γ.app b := by
  subst h; simp

section IsInclusionPreservingAPI

variable {C : Type u₁} [Category.{v₁} C] [SubobjectCategory C]
  {D : Type u₂} [Category.{v₂} D] [SubobjectCategory D]

/-- Simp characterization of `Semigroup.IsInclusionPreserving`. -/
@[simp, grind =]
theorem isInclusionPreserving_iff (F : C ⥤ D) :
    IsInclusionPreserving F ↔ ∀ {a b : C} (h : subLE a b), IsInclusion (F.map (incl h)) :=
  ⟨fun h ↦ h.map_incl, fun h ↦ ⟨h⟩⟩

/-- Composition of inclusion-preserving functors is inclusion-preserving. -/
instance instIsInclusionPreservingComp {E : Type u₃} [Category.{v₃} E] [SubobjectCategory E]
    (F : C ⥤ D) (G : D ⥤ E) [hF : IsInclusionPreserving F] [hG : IsInclusionPreserving G] :
    IsInclusionPreserving (F ⋙ G) where
  map_incl h := by
    obtain ⟨h', hh'⟩ := hF.map_incl h
    simp only [Functor.comp_map, hh']
    exact hG.map_incl h'

/-- An inclusion-preserving functor preserves `subLE`. -/
theorem IsInclusionPreserving.map_subLE {F : C ⥤ D} (hF : IsInclusionPreserving F)
    {a b : C} (h : subLE a b) : subLE (F.obj a) (F.obj b) :=
  (hF.map_incl h).choose

/-- An inclusion-preserving functor sends `incl h` to `incl (hF.map_subLE h)`. -/
theorem IsInclusionPreserving.map_incl_eq {F : C ⥤ D} (hF : IsInclusionPreserving F)
    {a b : C} (h : subLE a b) : F.map (incl h) = incl (hF.map_subLE h) :=
  (hF.map_incl h).choose_spec

/-- An inclusion-preserving functor preserves retractions. -/
theorem IsInclusionPreserving.preserves_retraction {F : C ⥤ D} (hF : IsInclusionPreserving F)
    {a b : C} {q : a ⟶ b} (hq : IsRetraction q) : IsRetraction (F.map q) := by
  rcases hq with ⟨h, hspec⟩
  refine ⟨hF.map_subLE h, ?_⟩
  rw [← hF.map_incl_eq h, ← F.map_comp, hspec, F.map_id]

/-- An inclusion-preserving functor preserves normal factorizations. -/
theorem IsInclusionPreserving.preserves_normal_fac {F : C ⥤ D} (hF : IsInclusionPreserving F)
    {a b : C} {f : a ⟶ b} (hf : HasNormalFactorization f) :
    HasNormalFactorization (F.map f) := by
  rcases hf with ⟨c, d, q, u, hdb, hq, hu, rfl⟩
  refine ⟨F.obj c, F.obj d, F.map q, F.map u, hF.map_subLE hdb,
    hF.preserves_retraction hq, inferInstance, ?_⟩
  rw [F.map_comp, F.map_comp, hF.map_incl_eq hdb]

/-- Pushforward of a cone along an inclusion-preserving functor that is bijective on objects and
reflects `subLE`. -/
noncomputable def IsInclusionPreserving.mapCone (F : C ⥤ D) (hF : IsInclusionPreserving F)
    (hbij : Function.Bijective F.obj)
    (hsub : ∀ {a b : C}, subLE (F.obj a) (F.obj b) → subLE a b)
    (γ : Cone C) : Cone D :=
  let G : D → C := Function.surjInv hbij.2
  have hFG : ∀ d : D, F.obj (G d) = d := Function.surjInv_eq hbij.2
  have hGF : ∀ c : C, G (F.obj c) = c := fun c ↦ hbij.1 (hFG (F.obj c))
  { vertex := F.obj γ.vertex
    app d := eqToHom (hFG d).symm ≫ F.map (γ.app (G d))
    naturality' {d₁ d₂} h_d := by
      have h_subF : subLE (F.obj (G d₁)) (F.obj (G d₂)) := by
        rw [hFG d₁, hFG d₂]; exact h_d
      have h_c : subLE (G d₁) (G d₂) := hsub h_subF
      have hincl : incl h_d = eqToHom (hFG d₁).symm ≫ F.map (incl h_c) ≫ eqToHom (hFG d₂) := by
        rw [hF.map_incl_eq h_c]
        obtain ⟨h', hh'⟩ := eqToHom_comp_incl_comp_eqToHom (hFG d₁).symm (hFG d₂)
          (hF.map_subLE h_c)
        exact hh'.symm
      rw [hincl, Category.assoc, Category.assoc, ← Category.assoc (eqToHom (hFG d₂)),
        eqToHom_trans, eqToHom_refl, Category.id_comp, ← F.map_comp, γ.naturality h_c]
    exists_isIso' := by
      obtain ⟨c, hc⟩ := γ.exists_isIso
      refine ⟨F.obj c, ?_⟩
      have h_iso_eq : eqToHom (hFG (F.obj c)).symm ≫ F.map (γ.app (G (F.obj c))) =
          F.map (γ.app c) := by
        rw [app_eqToHom_comp γ (hGF c), F.map_comp, ← Category.assoc, map_eqToHom',
          eqToHom_trans, eqToHom_refl, Category.id_comp]
      rw [h_iso_eq]
      infer_instance }

end IsInclusionPreservingAPI

/-- Between normal categories, an inclusion-preserving functor preserves image objects. -/
theorem IsInclusionPreserving.preserves_im {C : Type u₁} [Category.{v₁} C] [NormalCategory C]
    {D : Type u₂} [Category.{v₂} D] [NormalCategory D]
    {F : C ⥤ D} (hF : IsInclusionPreserving F) {a b : C} (f : a ⟶ b) :
    im (F.map f) = F.obj (im f) := by
  have hfac : F.map (epiPart f) ≫ incl (hF.map_subLE (im_subLE f)) = F.map f := by
    rw [← hF.map_incl_eq (im_subLE f), ← F.map_comp, epiPart_comp_incl]
  exact im_eq_of_epi_comp_incl (F.map (epiPart f)) (hF.map_subLE (im_subLE f)) hfac

/-- Between normal categories, an inclusion-preserving functor preserves epimorphic components. -/
theorem IsInclusionPreserving.preserves_epiPart {C : Type u₁} [Category.{v₁} C] [NormalCategory C]
    {D : Type u₂} [Category.{v₂} D] [NormalCategory D]
    {F : C ⥤ D} (hF : IsInclusionPreserving F) {a b : C} (f : a ⟶ b) :
    epiPart (F.map f) ≫ eqToHom (hF.preserves_im f) = F.map (epiPart f) := by
  have hfac : F.map (epiPart f) ≫ incl (hF.map_subLE (im_subLE f)) = F.map f := by
    rw [← hF.map_incl_eq (im_subLE f), ← F.map_comp, epiPart_comp_incl]
  exact epiPart_eq_of_epi_comp_incl (F.map (epiPart f)) (hF.map_subLE (im_subLE f)) hfac

/-- An isomorphism of categories with subobjects (and in particular normal categories): a pair of
strictly inverse inclusion-preserving functors. -/
structure NormalCatIso (C : Type u₁) (D : Type u₂)
    [Category.{v₁} C] [Category.{v₂} D] [SubobjectCategory C] [SubobjectCategory D] where
  /-- Forward functor $C \to D$. -/
  functor : C ⥤ D
  /-- Inverse functor $D \to C$. -/
  inverse : D ⥤ C
  /-- Object round-trip $G(F(c)) = c$. -/
  inv_obj_functor : ∀ c : C, inverse.obj (functor.obj c) = c
  /-- Object round-trip $F(G(d)) = d$. -/
  functor_obj_inv : ∀ d : D, functor.obj (inverse.obj d) = d
  /-- Morphism round-trip on $C$. -/
  inv_map_functor : ∀ {a b : C} (f : a ⟶ b),
    eqToHom (inv_obj_functor a).symm ≫ inverse.map (functor.map f) ≫
      eqToHom (inv_obj_functor b) = f
  /-- Morphism round-trip on $D$. -/
  functor_map_inv : ∀ {a b : D} (f : a ⟶ b),
    eqToHom (functor_obj_inv a).symm ≫ functor.map (inverse.map f) ≫
      eqToHom (functor_obj_inv b) = f
  /-- Forward functor preserves inclusions. -/
  isInclusionPreserving_functor : IsInclusionPreserving functor
  /-- Inverse functor preserves inclusions. -/
  isInclusionPreserving_inverse : IsInclusionPreserving inverse

attribute [instance] NormalCatIso.isInclusionPreserving_functor
attribute [instance] NormalCatIso.isInclusionPreserving_inverse

namespace NormalCatIso

/-- Reflexivity of `NormalCatIso`. -/
def refl (C : Type u₁) [Category.{v₁} C] [SubobjectCategory C] : NormalCatIso C C where
  functor := 𝟭 C
  inverse := 𝟭 C
  inv_obj_functor _ := rfl
  functor_obj_inv _ := rfl
  inv_map_functor _ := by simp
  functor_map_inv _ := by simp
  isInclusionPreserving_functor := inferInstance
  isInclusionPreserving_inverse := inferInstance

/-- Symmetry of `NormalCatIso`. -/
def symm {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] [SubobjectCategory C] [SubobjectCategory D]
    (e : NormalCatIso C D) : NormalCatIso D C where
  functor := e.inverse
  inverse := e.functor
  inv_obj_functor := e.functor_obj_inv
  functor_obj_inv := e.inv_obj_functor
  inv_map_functor := e.functor_map_inv
  functor_map_inv := e.inv_map_functor
  isInclusionPreserving_functor := e.isInclusionPreserving_inverse
  isInclusionPreserving_inverse := e.isInclusionPreserving_functor

/-- Transitivity of `NormalCatIso`. -/
def trans {C : Type u₁} {D : Type u₂} {E : Type u₃}
    [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E]
    [SubobjectCategory C] [SubobjectCategory D] [SubobjectCategory E]
    (e₁ : NormalCatIso C D) (e₂ : NormalCatIso D E) : NormalCatIso C E where
  functor := e₁.functor ⋙ e₂.functor
  inverse := e₂.inverse ⋙ e₁.inverse
  inv_obj_functor c := by
    simp only [Functor.comp_obj, e₂.inv_obj_functor, e₁.inv_obj_functor]
  functor_obj_inv e := by
    simp only [Functor.comp_obj, e₁.functor_obj_inv, e₂.functor_obj_inv]
  inv_map_functor {a b} f := by
    simp only [Functor.comp_map]
    have h2 := e₂.inv_map_functor (e₁.functor.map f)
    have h1 := e₁.inv_map_functor f
    have hmid :
        e₁.inverse.map (eqToHom (e₂.inv_obj_functor (e₁.functor.obj a)).symm ≫
          e₂.inverse.map (e₂.functor.map (e₁.functor.map f)) ≫
          eqToHom (e₂.inv_obj_functor (e₁.functor.obj b))) =
        eqToHom (congrArg e₁.inverse.obj (e₂.inv_obj_functor (e₁.functor.obj a)).symm) ≫
          e₁.inverse.map (e₂.inverse.map (e₂.functor.map (e₁.functor.map f))) ≫
          eqToHom (congrArg e₁.inverse.obj (e₂.inv_obj_functor (e₁.functor.obj b))) := by
      simp only [Functor.map_comp, map_eqToHom']
    calc eqToHom _ ≫ e₁.inverse.map (e₂.inverse.map (e₂.functor.map (e₁.functor.map f))) ≫
          eqToHom _
        = eqToHom (e₁.inv_obj_functor a).symm ≫
            (eqToHom (congrArg e₁.inverse.obj (e₂.inv_obj_functor (e₁.functor.obj a)).symm) ≫
              e₁.inverse.map (e₂.inverse.map (e₂.functor.map (e₁.functor.map f))) ≫
              eqToHom (congrArg e₁.inverse.obj (e₂.inv_obj_functor (e₁.functor.obj b)))) ≫
            eqToHom (e₁.inv_obj_functor b) := by
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
      _ = eqToHom (e₁.inv_obj_functor a).symm ≫
            e₁.inverse.map (eqToHom (e₂.inv_obj_functor (e₁.functor.obj a)).symm ≫
              e₂.inverse.map (e₂.functor.map (e₁.functor.map f)) ≫
              eqToHom (e₂.inv_obj_functor (e₁.functor.obj b))) ≫
            eqToHom (e₁.inv_obj_functor b) := by rw [← hmid]
      _ = eqToHom (e₁.inv_obj_functor a).symm ≫ e₁.inverse.map (e₁.functor.map f) ≫
            eqToHom (e₁.inv_obj_functor b) := by rw [h2]
      _ = f := h1
  functor_map_inv {a b} f := by
    simp only [Functor.comp_map]
    have h1 := e₁.functor_map_inv (e₂.inverse.map f)
    have h2 := e₂.functor_map_inv f
    have hmid :
        e₂.functor.map (eqToHom (e₁.functor_obj_inv (e₂.inverse.obj a)).symm ≫
          e₁.functor.map (e₁.inverse.map (e₂.inverse.map f)) ≫
          eqToHom (e₁.functor_obj_inv (e₂.inverse.obj b))) =
        eqToHom (congrArg e₂.functor.obj (e₁.functor_obj_inv (e₂.inverse.obj a)).symm) ≫
          e₂.functor.map (e₁.functor.map (e₁.inverse.map (e₂.inverse.map f))) ≫
          eqToHom (congrArg e₂.functor.obj (e₁.functor_obj_inv (e₂.inverse.obj b))) := by
      simp only [Functor.map_comp, map_eqToHom']
    calc eqToHom _ ≫ e₂.functor.map (e₁.functor.map (e₁.inverse.map (e₂.inverse.map f))) ≫
          eqToHom _
        = eqToHom (e₂.functor_obj_inv a).symm ≫
            (eqToHom (congrArg e₂.functor.obj (e₁.functor_obj_inv (e₂.inverse.obj a)).symm) ≫
              e₂.functor.map (e₁.functor.map (e₁.inverse.map (e₂.inverse.map f))) ≫
              eqToHom (congrArg e₂.functor.obj (e₁.functor_obj_inv (e₂.inverse.obj b)))) ≫
            eqToHom (e₂.functor_obj_inv b) := by
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
      _ = eqToHom (e₂.functor_obj_inv a).symm ≫
            e₂.functor.map (eqToHom (e₁.functor_obj_inv (e₂.inverse.obj a)).symm ≫
              e₁.functor.map (e₁.inverse.map (e₂.inverse.map f)) ≫
              eqToHom (e₁.functor_obj_inv (e₂.inverse.obj b))) ≫
            eqToHom (e₂.functor_obj_inv b) := by rw [← hmid]
      _ = eqToHom (e₂.functor_obj_inv a).symm ≫ e₂.functor.map (e₂.inverse.map f) ≫
            eqToHom (e₂.functor_obj_inv b) := by rw [h1]
      _ = f := h2
  isInclusionPreserving_functor := inferInstance
  isInclusionPreserving_inverse := inferInstance

section ConeEquiv

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [SubobjectCategory C] [SubobjectCategory D]

/-- A normal category isomorphism preserves and reflects `subLE`. -/
theorem subLE_iff (e : NormalCatIso C D) {a b : C} :
    subLE (e.functor.obj a) (e.functor.obj b) ↔ subLE a b := by
  constructor
  · intro h
    have h' := e.isInclusionPreserving_inverse.map_subLE h
    rwa [e.inv_obj_functor a, e.inv_obj_functor b] at h'
  · exact e.isInclusionPreserving_functor.map_subLE

/-- Bijectivity of `e.functor.obj` for a normal category isomorphism `e`. -/
theorem bijective_obj (e : NormalCatIso C D) : Function.Bijective e.functor.obj :=
  ⟨fun a b hab ↦ by rw [← e.inv_obj_functor a, ← e.inv_obj_functor b, hab],
   fun d ↦ ⟨e.inverse.obj d, e.functor_obj_inv d⟩⟩

/-- Transport a cone along a normal category isomorphism `e : NormalCatIso C D`. -/
def mapCone (e : NormalCatIso C D) (γ : Cone C) : Cone D where
  vertex := e.functor.obj γ.vertex
  app d := eqToHom (e.functor_obj_inv d).symm ≫ e.functor.map (γ.app (e.inverse.obj d))
  naturality' {d₁ d₂} h_d := by
    have h_c : subLE (e.inverse.obj d₁) (e.inverse.obj d₂) :=
      e.isInclusionPreserving_inverse.map_subLE h_d
    have hincl : incl h_d =
        eqToHom (e.functor_obj_inv d₁).symm ≫ e.functor.map (incl h_c) ≫
          eqToHom (e.functor_obj_inv d₂) := by
      rw [← e.functor_map_inv (incl h_d), e.isInclusionPreserving_inverse.map_incl_eq h_d]
    rw [hincl, Category.assoc, Category.assoc, ← Category.assoc (eqToHom (e.functor_obj_inv d₂)),
      eqToHom_trans, eqToHom_refl, Category.id_comp, ← e.functor.map_comp, γ.naturality h_c]
  exists_isIso' := by
    obtain ⟨c, hc⟩ := γ.exists_isIso
    refine ⟨e.functor.obj c, ?_⟩
    have happ : eqToHom (e.functor_obj_inv (e.functor.obj c)).symm ≫
        e.functor.map (γ.app (e.inverse.obj (e.functor.obj c))) = e.functor.map (γ.app c) := by
      rw [app_eqToHom_comp γ (e.inv_obj_functor c), e.functor.map_comp, ← Category.assoc,
        map_eqToHom', eqToHom_trans, eqToHom_refl, Category.id_comp]
    rw [happ]
    infer_instance

/-- Vertex of a transported cone `e.mapCone γ`. -/
@[simp, grind =]
theorem mapCone_vertex (e : NormalCatIso C D) (γ : Cone C) :
    (e.mapCone γ).vertex = e.functor.obj γ.vertex := rfl

/-- Component of a transported cone `e.mapCone γ` at `d : D`. -/
@[simp, grind =]
theorem mapCone_app (e : NormalCatIso C D) (γ : Cone C) (d : D) :
    (e.mapCone γ).app d =
      eqToHom (e.functor_obj_inv d).symm ≫ e.functor.map (γ.app (e.inverse.obj d)) := rfl

/-- Left inverse law for `NormalCatIso.mapCone`. -/
@[simp]
theorem symm_mapCone_mapCone (e : NormalCatIso C D) (γ : Cone C) :
    e.symm.mapCone (e.mapCone γ) = γ := by
  refine Cone.ext_of_vertex_eq (e.inv_obj_functor γ.vertex) fun c ↦ ?_
  simp only [mapCone, symm]
  rw [app_eqToHom_comp γ (e.inv_obj_functor c), e.functor.map_comp, ← Category.assoc,
    map_eqToHom', eqToHom_trans, eqToHom_refl, Category.id_comp, Category.assoc,
    e.inv_map_functor]

/-- Right inverse law for `NormalCatIso.mapCone`. -/
@[simp]
theorem mapCone_symm_mapCone (e : NormalCatIso C D) (δ : Cone D) :
    e.mapCone (e.symm.mapCone δ) = δ :=
  e.symm.symm_mapCone_mapCone δ

end ConeEquiv

private lemma im_eq_of_eq {C : Type u₁} [Category.{v₁} C] [NormalCategory C]
    {a b : C} {f g : a ⟶ b} (h : f = g) : im f = im g := by
  subst h; rfl

private lemma epiPart_eq_of_eq {C : Type u₁} [Category.{v₁} C] [NormalCategory C]
    {a b : C} {f g : a ⟶ b} (h : f = g) :
    epiPart f ≫ eqToHom (im_eq_of_eq h) = epiPart g := by
  subst h; simp

section NormalConeEquiv

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [NormalCategory C] [NormalCategory D]

/-- An isomorphism of normal categories induces a semigroup isomorphism between their cone
semigroups. -/
noncomputable def coneMulEquiv (e : NormalCatIso C D) : Cone C ≃* Cone D where
  toFun := e.mapCone
  invFun := e.symm.mapCone
  left_inv := e.symm_mapCone_mapCone
  right_inv := e.mapCone_symm_mapCone
  map_mul' γ δ := by
    have hδ_app : (e.mapCone δ).app (e.functor.obj γ.vertex) = e.functor.map (δ.app γ.vertex) := by
      simp only [mapCone]
      rw [app_eqToHom_comp δ (e.inv_obj_functor γ.vertex), e.functor.map_comp, ← Category.assoc,
        map_eqToHom', eqToHom_trans, eqToHom_refl, Category.id_comp]
    have him : e.functor.obj (im (δ.app γ.vertex)) =
        im ((e.mapCone δ).app (e.functor.obj γ.vertex)) :=
      (e.isInclusionPreserving_functor.preserves_im (δ.app γ.vertex)).symm.trans
        (im_eq_of_eq hδ_app.symm)
    refine Cone.ext_of_vertex_eq him fun d ↦ ?_
    have hepi' : e.functor.map (epiPart (δ.app γ.vertex)) ≫ eqToHom him =
        epiPart ((e.mapCone δ).app (e.functor.obj γ.vertex)) := by
      have h0 := e.isInclusionPreserving_functor.preserves_epiPart (δ.app γ.vertex)
      have h1 := epiPart_eq_of_eq hδ_app.symm
      rw [← h0, Category.assoc, eqToHom_trans]
      exact h1
    change (eqToHom (e.functor_obj_inv d).symm ≫
        e.functor.map (γ.app (e.inverse.obj d) ≫ epiPart (δ.app γ.vertex))) ≫ eqToHom him =
      (eqToHom (e.functor_obj_inv d).symm ≫ e.functor.map (γ.app (e.inverse.obj d))) ≫
        epiPart ((e.mapCone δ).app (e.functor.obj γ.vertex))
    rw [e.functor.map_comp, Category.assoc, Category.assoc, hepi', Category.assoc]

/-- Forward application formula for `NormalCatIso.coneMulEquiv`. -/
@[simp]
theorem coneMulEquiv_apply (e : NormalCatIso C D) (γ : Cone C) :
    e.coneMulEquiv γ = e.mapCone γ := rfl

/-- Inverse application formula for `NormalCatIso.coneMulEquiv`. -/
@[simp]
theorem coneMulEquiv_symm_apply (e : NormalCatIso C D) (δ : Cone D) :
    e.coneMulEquiv.symm δ = e.symm.mapCone δ := rfl

end NormalConeEquiv

end NormalCatIso

end FunctorsAndIsoSection

section Witnesses

/-- Every codiscrete category `Codiscrete α` has a canonical `SubobjectCategory` instance with
discrete inclusion order `subLE := (· = ·)`. -/
instance instSubobjectCategoryCodiscrete (α : Type u) : SubobjectCategory (Codiscrete α) where
  subLE a b := a = b
  subLE_refl _ := rfl
  subLE_trans h1 h2 := h1.trans h2
  subLE_antisymm h1 _ := h1
  incl h := eqToHom h
  incl_refl a := eqToHom_refl a rfl
  incl_comp _ _ := eqToHom_trans _ _
  mono_incl h := by cases h; infer_instance
  incl_of_comp hab hcb _ _ :=
    let hac : _ = _ := hab.trans hcb.symm
    ⟨hac, Subsingleton.elim _ _⟩

/-- Every codiscrete category `Codiscrete α` is a normal category. -/
instance instNormalCategoryCodiscrete (α : Type u) : NormalCategory (Codiscrete α) where
  toSubobjectCategory := instSubobjectCategoryCodiscrete α
  split_incl h := ⟨eqToHom h.symm, rfl⟩
  has_normal_fac {a b} f :=
    ⟨a, b, 𝟙 a, f, rfl, ⟨rfl, rfl⟩,
      ⟨⟨(Codiscrete.iso a b).inv, rfl, rfl⟩⟩, rfl⟩
  exists_idempotent_cone c :=
    ⟨{ vertex := c
       app _ := ⟨⟩
       naturality' _ := rfl
       exists_isIso' := ⟨c, ⟨⟨⟨⟩, rfl, rfl⟩⟩⟩ }, rfl, rfl⟩

/-- When `α` is nontrivial, the cone semigroup `Cone (Codiscrete α)` is nontrivial. -/
instance instNontrivialConeCodiscrete (α : Type u) [Nontrivial α] :
    Nontrivial (Cone (Codiscrete α)) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  obtain ⟨μa, hμa, _⟩ := exists_idempotent_cone (Codiscrete.mk a)
  obtain ⟨μb, hμb, _⟩ := exists_idempotent_cone (Codiscrete.mk b)
  refine ⟨⟨μa, μb, fun hEq ↦ hab ?_⟩⟩
  have hv : Codiscrete.mk a = Codiscrete.mk b :=
    hμa.symm.trans ((congrArg Cone.vertex hEq).trans hμb)
  exact congrArg Codiscrete.as hv

/-- `Discrete Bool` admits no `NormalCategory` instance: in a discrete category with distinct
objects, there is no morphism `Discrete.mk true ⟶ Discrete.mk false` for an idempotent cone. -/
theorem isEmpty_normalCategory_discrete_bool : IsEmpty (NormalCategory (Discrete Bool)) :=
  ⟨fun hN ↦ by
    let _ := hN
    obtain ⟨ε, hεv, _⟩ := exists_idempotent_cone (Discrete.mk false)
    have hhom : Discrete.mk true ⟶ Discrete.mk false := hεv ▸ ε.app (Discrete.mk true)
    exact Bool.noConfusion (Discrete.eq_of_hom hhom)⟩

/-- Nambooripad's full powerset category of nonempty subsets of `α`. -/
abbrev NonemptySubCat (α : Type u) :=
  InducedCategory (Type u) (fun s : { s : Set α // s.Nonempty } ↦ (s.val : Type u))

/-- The nonempty powerset category `NonemptySubCat α` is a category with subobjects under
subset inclusion. -/
instance instSubobjectCategoryNonemptySubCat (α : Type u) :
    SubobjectCategory (NonemptySubCat α) where
  subLE s t := s.val ⊆ t.val
  subLE_refl _ := Set.Subset.rfl
  subLE_trans h1 h2 := Set.Subset.trans h1 h2
  subLE_antisymm h1 h2 := Subtype.ext (Set.Subset.antisymm h1 h2)
  incl h := InducedCategory.homMk (TypeCat.ofHom fun x ↦ ⟨x.val, h x.property⟩)
  incl_refl _ := rfl
  incl_comp _ _ := rfl
  mono_incl _ := ⟨fun {z} g₁ g₂ hEq ↦ by
    ext x
    simpa using congrArg (fun k ↦ (k.hom x).val) hEq⟩
  incl_of_comp {a b c} hab hcb k hEq := by
    have hac : a.val ⊆ c.val := fun x hx ↦ by
      have hx_eq : (k.hom ⟨x, hx⟩).val = x := by
        simpa using congrArg (fun m ↦ (m.hom ⟨x, hx⟩).val) hEq
      rw [← hx_eq]
      exact (k.hom ⟨x, hx⟩).property
    refine ⟨hac, ?_⟩
    ext x
    simpa using congrArg (fun m ↦ (m.hom x).val) hEq

/-- The nonempty powerset category `NonemptySubCat α` is a normal category. -/
noncomputable instance instNormalCategoryNonemptySubCat (α : Type u) :
    NormalCategory (NonemptySubCat α) where
  toSubobjectCategory := instSubobjectCategoryNonemptySubCat α
  split_incl {a b} _ := by
    classical
    refine ⟨InducedCategory.homMk (TypeCat.ofHom fun y ↦
      if hy : y.val ∈ a.val then ⟨y.val, hy⟩ else ⟨a.property.some, a.property.some_mem⟩), ?_⟩
    ext x
    change (if hy : x.val ∈ a.val then (⟨x.val, hy⟩ : a.val) else ⟨a.property.some,
      a.property.some_mem⟩).val = x.val
    simp [x.property]
  has_normal_fac {a b} f := by
    classical
    let imSet : Set α := Set.range (fun x : a.val ↦ (f.hom x).val)
    have himNE : imSet.Nonempty := ⟨(f.hom ⟨a.property.some, a.property.some_mem⟩).val, ⟨_, rfl⟩⟩
    let d : NonemptySubCat α := ⟨imSet, himNE⟩
    let pre : d.val → a.val := fun y ↦ Classical.choose y.property
    have hpre : ∀ y : d.val, (f.hom (pre y)).val = y.val := fun y ↦ Classical.choose_spec y.property
    let coimSet : Set α := Set.range (fun y : d.val ↦ (pre y).val)
    have hcoimNE : coimSet.Nonempty := ⟨(pre ⟨_, himNE.some_mem⟩).val, ⟨_, rfl⟩⟩
    let c : NonemptySubCat α := ⟨coimSet, hcoimNE⟩
    have hca : c.val ⊆ a.val := by rintro _ ⟨y, rfl⟩; exact (pre y).property
    have hdb : d.val ⊆ b.val := by rintro _ ⟨x, rfl⟩; exact (f.hom x).property
    let q : a ⟶ c := InducedCategory.homMk (TypeCat.ofHom fun x ↦
      ⟨(pre ⟨(f.hom x).val, ⟨x, rfl⟩⟩).val, ⟨_, rfl⟩⟩)
    have hq_ret : IsRetraction q := ⟨hca, by
      ext z
      rcases z with ⟨_, y, rfl⟩
      have hy_eq : (⟨(f.hom (pre y)).val, ⟨pre y, rfl⟩⟩ : d.val) = y := Subtype.ext (hpre y)
      exact congrArg (fun w : d.val ↦ (pre w).val) hy_eq⟩
    let u : c ⟶ d := InducedCategory.homMk (TypeCat.ofHom fun z ↦
      ⟨(f.hom ⟨z.val, hca z.property⟩).val, ⟨_, rfl⟩⟩)
    let uInv : d ⟶ c := InducedCategory.homMk (TypeCat.ofHom fun y ↦ ⟨(pre y).val, ⟨y, rfl⟩⟩)
    have hu_iso : IsIso u := ⟨⟨uInv, by
      ext z
      rcases z with ⟨_, y, rfl⟩
      exact congrArg (fun w : d.val ↦ (pre w).val) (Subtype.ext (hpre y)), by
      ext y
      exact hpre y⟩⟩
    refine ⟨c, d, q, u, hdb, hq_ret, hu_iso, ?_⟩
    ext x
    exact (hpre ⟨(f.hom x).val, ⟨x, rfl⟩⟩).symm
  exists_idempotent_cone c := by
    classical
    refine ⟨{
      vertex := c
      app d := InducedCategory.homMk (TypeCat.ofHom fun x ↦
        if hx : x.val ∈ c.val then ⟨x.val, hx⟩ else ⟨c.property.some, c.property.some_mem⟩)
      naturality' _ := rfl
      exists_isIso' := ⟨c, ⟨⟨𝟙 c,
        by ext x; simp,
        by ext x; simp⟩⟩⟩ },
      rfl, by ext x; simp⟩

/-- `Cone (NonemptySubCat Bool)` is nontrivial. -/
instance instNontrivialConeNonemptySubCatBool : Nontrivial (Cone (NonemptySubCat Bool)) := by
  let sF : NonemptySubCat Bool := ⟨{false}, ⟨false, rfl⟩⟩
  let sT : NonemptySubCat Bool := ⟨{true}, ⟨true, rfl⟩⟩
  obtain ⟨μF, hμF, _⟩ := exists_idempotent_cone sF
  obtain ⟨μT, hμT, _⟩ := exists_idempotent_cone sT
  refine ⟨⟨μF, μT, fun hEq ↦ ?_⟩⟩
  have hv : sF = sT := hμF.symm.trans ((congrArg Cone.vertex hEq).trans hμT)
  have hmem : true ∈ ({false} : Set Bool) := by
    have : sF.val = sT.val := congrArg Subtype.val hv
    change true ∈ sF.val
    rw [this]
    exact rfl
  exact Bool.noConfusion hmem

/-- On `NonemptySubCat (Fin 3)`, there exist a non-idempotent cone, a non-inclusion retraction, and
a non-retraction inclusion, as well as a cone $\gamma$ satisfying $\gamma \le_{\mathcal{R}} \gamma$
while $\gamma(z_\gamma)$ fails to be an epimorphism. -/
theorem exists_cone_greenRLE_self_not_epi_app :
    ∃ γ : Cone (NonemptySubCat (Fin 3)),
      ¬ IsIdempotentElem γ ∧ GreenRLE γ γ ∧ ¬ Epi (γ.app γ.vertex) := by
  let z : NonemptySubCat (Fin 3) := ⟨{0, 1}, ⟨0, Or.inl rfl⟩⟩
  let c : NonemptySubCat (Fin 3) := ⟨{0, 2}, ⟨0, Or.inl rfl⟩⟩
  let α : Fin 3 → z.val := fun
    | 0 => ⟨0, Or.inl rfl⟩
    | 1 => ⟨0, Or.inl rfl⟩
    | 2 => ⟨1, Or.inr rfl⟩
  let invMap : z.val → c.val := fun x ↦
    if x.val = 0 then ⟨0, Or.inl rfl⟩ else ⟨2, Or.inr rfl⟩
  let γ : Cone (NonemptySubCat (Fin 3)) :=
    { vertex := z
      app d := InducedCategory.homMk (TypeCat.ofHom fun x ↦ α x.val)
      naturality' _ := by ext x; rfl
      exists_isIso' := ⟨c, ⟨⟨InducedCategory.homMk (TypeCat.ofHom invMap), by
        ext x
        rcases x with ⟨i, hi⟩
        fin_cases i
        · simp [α, invMap]
        · exact False.elim (by simp [c] at hi)
        · simp [α, invMap], by
        ext x
        rcases x with ⟨i, hi⟩
        fin_cases i
        · simp [α, invMap]
        · simp [α, invMap]
        · exact False.elim (by simp [z] at hi)⟩⟩⟩ }
  refine ⟨γ, ?_, GreenRLE.refl γ, ?_⟩
  · intro hid
    have happ := isIdempotentElem_cone_iff.mp hid
    have h01 := congrArg (fun k ↦ (k.hom ⟨1, Or.inr rfl⟩).val) happ
    simp [γ, α] at h01
  · intro hEpi
    let g₁ : z ⟶ z := InducedCategory.homMk (TypeCat.ofHom fun _ ↦ ⟨0, Or.inl rfl⟩)
    let g₂ : z ⟶ z := InducedCategory.homMk (TypeCat.ofHom fun x ↦ x)
    have hcomp : γ.app z ≫ g₁ = γ.app z ≫ g₂ := by
      ext x
      rcases x with ⟨i, hi⟩
      fin_cases i
      · simp [γ, α, g₁, g₂]
      · simp [γ, α, g₁, g₂]
      · exact False.elim (by simp [z] at hi)
    have hg : g₁ = g₂ := (cancel_epi (γ.app z)).mp hcomp
    have h01 := congrArg (fun k ↦ (k.hom ⟨1, Or.inr rfl⟩).val) hg
    simp [g₁, g₂] at h01

/-- Concrete separation witness on `NonemptySubCat Bool`: there exist a morphism that is a
retraction but not an inclusion and a morphism that is an inclusion but not a retraction. -/
theorem exists_retraction_not_inclusion_and_inclusion_not_retraction :
    ∃ (a b : NonemptySubCat Bool) (q : a ⟶ b) (j : b ⟶ a),
      IsRetraction q ∧ ¬ IsInclusion q ∧ IsInclusion j ∧ ¬ IsRetraction j := by
  let a : NonemptySubCat Bool := ⟨Set.univ, ⟨false, Set.mem_univ _⟩⟩
  let b : NonemptySubCat Bool := ⟨{false}, ⟨false, rfl⟩⟩
  let hba : subLE b a := fun _ _ ↦ Set.mem_univ _
  let q : a ⟶ b := InducedCategory.homMk (TypeCat.ofHom fun _ ↦ ⟨false, rfl⟩)
  let j : b ⟶ a := incl hba
  refine ⟨a, b, q, j, ⟨hba, by ext x; exact x.property.symm⟩, ?_, isInclusion_incl _, ?_⟩
  · rintro ⟨h, _⟩
    exact Bool.noConfusion (h (Set.mem_univ true)).symm
  · rintro ⟨h, _⟩
    exact Bool.noConfusion (h (Set.mem_univ true)).symm

end Witnesses

end Semigroup
