/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Semigroup.CrossConnection

/-!
# Nambooripad's General Cross-Connections, Local Isomorphisms, and Linked Cones

General abstract theory of K. S. S. Nambooripad's cross-connections between arbitrary normal
categories $C$ and $D$, formalized unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Subobject cones (`Semigroup.PreCone`)**: compatible families $\gamma(c) : c \to z_\gamma$ along
   inclusions in any `SubobjectCategory C`, together with the normality condition
   (`Semigroup.PreCone.IsNormal`) embedding `Semigroup.Cone C`.
2. **Principal ideals (`Semigroup.PrincipalIdeal`)**: the full subcategory $\langle c \rangle$ of
   objects below $c$ under `Semigroup.subLE`, inheriting `SubobjectCategory` and `NormalCategory`.
3. **Local isomorphisms (`Semigroup.IsLocalIso`)**: fully faithful, inclusion-preserving functors
   restricting on every principal ideal $\langle c \rangle$ to a `NormalCatIso` onto
   $\langle F(c) \rangle$.
4. **$\mathcal{M}$-sets and cross-connections (`Semigroup.Cone.mSet`,
   `Semigroup.NormalDual.mSet`, `Semigroup.IsCrossConnection`)**: isomorphism loci
   $\{c \in C \mid \mathrm{IsIso}(\varepsilon(c))\}$ (invariant under Green's
   $\mathcal{R}$-equivalence of idempotent generators) and Nambooripad cross-connections
   $(\mathscr{D}, \mathscr{C}; \Gamma)$.
5. **Cross-connection bifunctors, dualities, and linked cones
   (`Semigroup.crossConnectionBifunctor`, `Semigroup.dualCrossConnectionBifunctor`,
   `Semigroup.LinkedCones`, `Semigroup.IsCrossConnectionDuality`)**: the bifunctors $\Gamma(-, -)$
   and $\Delta(-, -)$, associated natural isomorphisms $\chi$, and the linked-cone subset of
   $\widehat{C} \times \widehat{D}^{\mathrm{op}}$.
6. **Concrete nontrivial and negative witnesses**: `gammaFunctor (Equiv.Perm (Fin 3))` is a
   cross-connection, whereas the constant functor into `NormalDual (NonemptySubCat Bool)` fails
   both `IsLocalIso` and $\mathcal{M}$-set covering.

## Main definitions

- `Semigroup.PreCone`, `Semigroup.PreCone.IsNormal`, `Semigroup.Cone.toPreCone`,
  `Semigroup.PreCone.toCone`: general subobject cones, normality, and conversions with
  `Semigroup.Cone`.
- `Semigroup.PrincipalIdeal`, `Semigroup.PrincipalIdeal.instCategory`,
  `Semigroup.PrincipalIdeal.instSubobjectCategory`,
  `Semigroup.PrincipalIdeal.instNormalCategory`, `Semigroup.PrincipalIdeal.forget`: principal ideal
  subcategories $\langle c \rangle$, their inherited normal-category structure, and forgetful
  embedding.
- `Semigroup.IsLocalIso`, `Semigroup.IsLocalIso.restrictFunctor`,
  `Semigroup.IsLocalIso.principalIdealIso`: local isomorphisms between categories with subobjects
  and induced `NormalCatIso` on principal ideals.
- `Semigroup.Cone.mSet`, `Semigroup.NormalDual.mSet`, `Semigroup.IsCrossConnection`:
  $\mathcal{M}$-sets of normal cones and $H$-functors, and Nambooripad cross-connections.
- `Semigroup.crossConnectionBifunctor`, `Semigroup.dualCrossConnectionBifunctor`,
  `Semigroup.LinkedCones`, `Semigroup.IsCrossConnectionDuality`,
  `Semigroup.instIsRegularSemigroupProdMulOpposite`: cross-connection bifunctors, linked cones,
  and cross-connection dualities.

## Main results

- `Semigroup.PreCone.toCone_toPreCone`, `Semigroup.PreCone.toPreCone_toCone`: round-trip
  identities between `Semigroup.Cone` and normal `Semigroup.PreCone`s.
- `Semigroup.isLocalIso_iff`, `Semigroup.IsLocalIso.of_reflect_subLE`,
  `Semigroup.IsLocalIso.of_normalCatIso`: characterizations and constructors for local
  isomorphisms.
- `Semigroup.Cone.mSet_nonempty`, `Semigroup.Cone.mSet_eq_of_greenR`,
  `Semigroup.NormalDual.mSet_mkObj`, `Semigroup.NormalDual.mem_mSet_mkObj_iff`,
  `Semigroup.isCrossConnection_iff`: nonemptiness and $\mathcal{R}$-invariance of
  $\mathcal{M}$-sets and characterization of `Semigroup.IsCrossConnection`.
- `Semigroup.isCrossConnection_gammaFunctor_perm_fin3`,
  `Semigroup.not_isCrossConnection_const_nonemptySubCat_bool`: concrete nontrivial positive and
  negative cross-connection witnesses.

## References

* K. S. S. Nambooripad, *Theory of Cross-Connections* (1994), Publication No. 28,
  Centre for Mathematical Sciences, Trivandrum, Sections I.3, III.4, and IV.1–IV.2.
* A. Anju, P. G. Romeo, *Cross-connections of the normed algebra of finite rank bounded
  operators on a Hilbert space*, arXiv:2606.17796 (2026) (source licensed under CC BY 4.0).

## Tags

normal category, cross-connection, local isomorphism, principal ideal, linked cones,
M-set, Nambooripad
-/

public section

namespace Semigroup

open CategoryTheory

universe u v u₁ v₁ u₂ v₂

/-! ### 1. Subobject Cones and Normality -/

section PreCones

/-- A cone in a category with subobjects $C$ with vertex $d \in C$: a family of morphisms
$\gamma(c) : c \to d$ compatible with inclusions (`incl h ≫ app b = app a`). -/
structure PreCone (C : Type u) [Category.{v} C] [SubobjectCategory C] where
  /-- The vertex $z_\gamma \in C$ of the cone. -/
  vertex : C
  /-- Component morphism $\gamma(c) : c \to z_\gamma$ for each object $c \in C$. -/
  app : ∀ c : C, c ⟶ vertex
  /-- Compatibility with inclusions: $j(a, b) \gg \gamma(b) = \gamma(a)$ whenever $a \le b$. -/
  naturality' : ∀ {a b : C} (h : subLE a b), incl h ≫ app b = app a

variable {C : Type u} [Category.{v} C] [SubobjectCategory C]

/-- Inclusion compatibility for `PreCone`. -/
@[reassoc (attr := simp)]
theorem PreCone.naturality (γ : PreCone C) {a b : C} (h : subLE a b) :
    incl h ≫ γ.app b = γ.app a :=
  γ.naturality' h

/-- Extensionality for `PreCone C` via vertex equality and `eqToHom` transport. -/
@[ext (iff := false)]
theorem PreCone.ext_of_vertex_eq {γ₁ γ₂ : PreCone C} (hv : γ₁.vertex = γ₂.vertex)
    (happ : ∀ c : C, γ₁.app c ≫ eqToHom hv = γ₂.app c) : γ₁ = γ₂ := by
  cases γ₁ with | mk v₁ a₁ n₁ =>
  cases γ₂ with | mk v₂ a₂ n₂ =>
  dsimp at hv happ
  subst hv
  congr 1
  funext c
  simpa using happ c

/-- A `PreCone C` is *normal* when at least one component $\gamma(c)$ is an isomorphism. -/
@[expose] def PreCone.IsNormal (γ : PreCone C) : Prop :=
  ∃ c : C, IsIso (γ.app c)

/-- Definitional unfolding of `PreCone.IsNormal`. -/
lemma PreCone.isNormal_def (γ : PreCone C) :
    γ.IsNormal = ∃ c : C, IsIso (γ.app c) := rfl

/-- Simp characterization of `PreCone.IsNormal`. -/
@[simp, grind =]
theorem PreCone.isNormal_iff (γ : PreCone C) :
    γ.IsNormal ↔ ∃ c : C, IsIso (γ.app c) := Iff.rfl

/-- Forget normality to view a normal cone `Cone C` as a `PreCone C`. -/
@[expose] def Cone.toPreCone (γ : Cone C) : PreCone C where
  vertex := γ.vertex
  app := γ.app
  naturality' := γ.naturality'

/-- Vertex projection of `Cone.toPreCone`. -/
@[simp, grind =]
theorem Cone.toPreCone_vertex (γ : Cone C) : γ.toPreCone.vertex = γ.vertex := rfl

/-- Component projection of `Cone.toPreCone`. -/
@[simp, grind =]
theorem Cone.toPreCone_app (γ : Cone C) (c : C) : γ.toPreCone.app c = γ.app c := rfl

/-- Every normal cone satisfies `PreCone.IsNormal` on its underlying `PreCone`. -/
theorem Cone.isNormal_toPreCone (γ : Cone C) : γ.toPreCone.IsNormal :=
  γ.exists_isIso

/-- Upgrade a `PreCone C` with `PreCone.IsNormal` to a normal cone `Cone C`. -/
@[expose] def PreCone.toCone (γ : PreCone C) (hγ : γ.IsNormal) : Cone C where
  vertex := γ.vertex
  app := γ.app
  naturality' := γ.naturality'
  exists_isIso' := hγ

/-- Vertex projection of `PreCone.toCone`. -/
@[simp, grind =]
theorem PreCone.toCone_vertex (γ : PreCone C) (hγ : γ.IsNormal) :
    (γ.toCone hγ).vertex = γ.vertex := rfl

/-- Component projection of `PreCone.toCone`. -/
@[simp, grind =]
theorem PreCone.toCone_app (γ : PreCone C) (hγ : γ.IsNormal) (c : C) :
    (γ.toCone hγ).app c = γ.app c := rfl

/-- Converting a `Cone C` to a `PreCone C` and back yields the original cone. -/
@[simp]
theorem PreCone.toCone_toPreCone (γ : Cone C) :
    γ.toPreCone.toCone γ.isNormal_toPreCone = γ := by
  refine Cone.ext_of_vertex_eq rfl fun c ↦ by simp

/-- Converting a normal `PreCone C` to a `Cone C` and back yields the original precone. -/
@[simp]
theorem PreCone.toPreCone_toCone (γ : PreCone C) (hγ : γ.IsNormal) :
    (γ.toCone hγ).toPreCone = γ := by
  refine PreCone.ext_of_vertex_eq rfl fun c ↦ by simp

end PreCones

/-! ### 2. Principal Ideals $\langle c \rangle$ and Local Isomorphisms -/

section PrincipalIdealSection

/-- Objects of the principal ideal $\langle c \rangle$ generated by $c \in C$: subobjects $x \le c$
under `Semigroup.subLE`. -/
@[ext]
structure PrincipalIdeal {C : Type u} [Category.{v} C] [SubobjectCategory C] (c : C) where
  /-- Underlying object in $C$. -/
  obj : C
  /-- Witness that `obj` lies below `c` under `subLE`. -/
  le : subLE obj c

namespace PrincipalIdeal

section SubobjectInstance

variable {C : Type u} [Category.{v} C] [SubobjectCategory C]

/-- Morphisms in `PrincipalIdeal c` are morphisms between the underlying objects in $C$. -/
instance instCategory {c : C} : Category.{v} (PrincipalIdeal c) where
  Hom x y := x.obj ⟶ y.obj
  id x := 𝟙 x.obj
  comp f g := f ≫ g

/-- Identity morphism in `PrincipalIdeal c` equals the underlying identity in $C$. -/
@[simp, grind =]
theorem id_def {c : C} (x : PrincipalIdeal c) : (𝟙 x : x.obj ⟶ x.obj) = 𝟙 x.obj := rfl

/-- Composition in `PrincipalIdeal c` equals composition in $C$. -/
@[simp, grind =]
theorem comp_def {c : C} {x y z : PrincipalIdeal c} (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g : x.obj ⟶ z.obj) = (f : x.obj ⟶ y.obj) ≫ (g : y.obj ⟶ z.obj) := rfl

private lemma eqToHom_val {c : C} {x y : PrincipalIdeal c} (h : x = y) :
    (eqToHom h : x ⟶ y) = eqToHom (congrArg PrincipalIdeal.obj h) := by
  subst h; rfl

/-- Canonical `SubobjectCategory` structure on `PrincipalIdeal c` inherited from `C`. -/
instance instSubobjectCategory {c : C} : SubobjectCategory (PrincipalIdeal c) where
  subLE x y := subLE x.obj y.obj
  subLE_refl x := subLE_refl x.obj
  subLE_trans h₁ h₂ := subLE_trans h₁ h₂
  subLE_antisymm h₁ h₂ := PrincipalIdeal.ext (subLE_antisymm h₁ h₂)
  incl h := incl (C := C) h
  incl_refl x := incl_refl (C := C) x.obj
  incl_comp h₁ h₂ := incl_comp (C := C) h₁ h₂
  mono_incl h := ⟨fun {_} _ _ hg ↦ (cancel_mono (incl (C := C) h)).mp hg⟩
  incl_of_comp hab hcb k hk := incl_of_comp (C := C) hab hcb k hk

/-- Subobject order in `PrincipalIdeal c` coincides with `subLE` on underlying objects in $C$. -/
@[simp, grind =]
theorem subLE_iff {c : C} {x y : PrincipalIdeal c} :
    subLE x y ↔ subLE x.obj y.obj := Iff.rfl

/-- Inclusion morphism in `PrincipalIdeal c` coincides with the underlying inclusion in $C$. -/
@[simp, grind =]
theorem incl_def {c : C} {x y : PrincipalIdeal c} (h : subLE x y) :
    (incl h : x ⟶ y) = incl (show subLE x.obj y.obj from h) := rfl

/-- Inclusion functor $\langle c \rangle \hookrightarrow C$. -/
@[expose] def forget (c : C) : PrincipalIdeal c ⥤ C where
  obj x := x.obj
  map f := f

/-- Object action of `PrincipalIdeal.forget`. -/
@[simp, grind =]
theorem forget_obj (c : C) (x : PrincipalIdeal c) : (forget c).obj x = x.obj := rfl

/-- Morphism action of `PrincipalIdeal.forget`. -/
@[simp, grind =]
theorem forget_map (c : C) {x y : PrincipalIdeal c} (f : x ⟶ y) :
    (forget c).map f = f := rfl

instance instIsInclusionPreservingForget (c : C) : IsInclusionPreserving (forget c) where
  map_incl h := ⟨h, rfl⟩

instance instFullForget (c : C) : (forget c).Full where
  map_surjective f := ⟨f, rfl⟩

instance instFaithfulForget (c : C) : (forget c).Faithful where
  map_injective h := h

end SubobjectInstance

section NormalInstance

variable {C : Type u} [Category.{v} C] [NormalCategory C]

private lemma cone_app_congr' (γ : Cone C) {a b : C} (h : a = b) :
    γ.app a = eqToHom h ≫ γ.app b := by
  subst h; simp

/-- Every principal ideal $\langle c \rangle$ of a normal category $C$ is itself a normal
category. -/
noncomputable instance instNormalCategory (c : C) : NormalCategory (PrincipalIdeal c) where
  toSubobjectCategory := instSubobjectCategory
  split_incl h := split_incl (C := C) h
  has_normal_fac {x y} f := by
    obtain ⟨e, d, q, u, hdy, ⟨hex, hq⟩, hu, hfac⟩ := has_normal_fac (C := C) f
    refine ⟨⟨e, subLE_trans hex x.le⟩, ⟨d, subLE_trans hdy y.le⟩,
      q, u, hdy, ⟨hex, hq⟩, ⟨⟨@inv C _ e d u hu, @IsIso.hom_inv_id C _ e d u hu,
        @IsIso.inv_hom_id C _ e d u hu⟩⟩, hfac⟩
  exists_idempotent_cone x := by
    obtain ⟨ε, hεv, hεid⟩ := exists_idempotent_cone x.obj
    have happ_id : ε.app x.obj ≫ eqToHom hεv = 𝟙 x.obj := by
      rw [cone_app_congr' ε hεv.symm, hεid, Category.comp_id, eqToHom_trans, eqToHom_refl]
    have hiso_val : IsIso (ε.app x.obj ≫ eqToHom hεv) := by
      rw [happ_id]; infer_instance
    let γ : Cone (PrincipalIdeal c) :=
      { vertex := x
        app := fun y ↦ @CategoryStruct.comp C _ y.obj ε.vertex x.obj (ε.app y.obj) (eqToHom hεv)
        naturality' := fun {a b} h ↦ by
          change incl (C := C) h ≫ ε.app b.obj ≫ eqToHom hεv = ε.app a.obj ≫ eqToHom hεv
          rw [← Category.assoc, ε.naturality h]
        exists_isIso' := ⟨x, ⟨⟨@inv C _ x.obj x.obj _ hiso_val,
          @IsIso.hom_inv_id C _ x.obj x.obj _ hiso_val,
          @IsIso.inv_hom_id C _ x.obj x.obj _ hiso_val⟩⟩⟩ }
    exact ⟨γ, rfl, happ_id⟩

end NormalInstance

end PrincipalIdeal

end PrincipalIdealSection

/-! ### 3. Local Isomorphisms -/

section LocalIsomorphism

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [SubobjectCategory C] [SubobjectCategory D]

private lemma map_eqToHom_local {A B : Type*} [Category A] [Category B]
    (F : A ⥤ B) {a b : A} (h : a = b) :
    F.map (eqToHom h) = eqToHom (congrArg F.obj h) := by
  subst h; simp

private lemma eqToHom_conj_cancel {A : Type*} [Category A] {a a' b b' : A}
    (ha : a' = a) (ha' : a = a') (hb : b' = b) (hb' : b = b') (m : a' ⟶ b') :
    eqToHom ha ≫ (eqToHom ha' ≫ m ≫ eqToHom hb) ≫ eqToHom hb' = m := by
  subst ha; subst hb; simp

/-- An inclusion-preserving functor $F : C \to D$ is a *local isomorphism* if it is fully
faithful and its restriction to every principal ideal $\langle c \rangle$ is an isomorphism of
categories with subobjects onto $\langle F(c) \rangle$. -/
class IsLocalIso (F : C ⥤ D) : Prop where
  /-- $F$ preserves inclusions. -/
  isInclusionPreserving : IsInclusionPreserving F
  /-- $F$ is full. -/
  full : F.Full
  /-- $F$ is faithful. -/
  faithful : F.Faithful
  /-- Every subobject $d \le F(c)$ is of the form $F(c')$ for some $c' \le c$. -/
  surj_principalIdeal : ∀ c : C, ∀ d : D, subLE d (F.obj c) → ∃ c' : C, subLE c' c ∧ F.obj c' = d
  /-- $F$ reflects the subobject order within each principal ideal $\langle c \rangle$. -/
  reflect_subLE_principalIdeal : ∀ {c a b : C}, subLE a c → subLE b c →
    subLE (F.obj a) (F.obj b) → subLE a b

attribute [instance] IsLocalIso.isInclusionPreserving IsLocalIso.full IsLocalIso.faithful

/-- Restrict an inclusion-preserving functor `F : C ⥤ D` to a principal ideal
`PrincipalIdeal c ⥤ PrincipalIdeal (F.obj c)`. -/
@[expose] def IsLocalIso.restrictFunctor (F : C ⥤ D) [hF : IsInclusionPreserving F]
    (c : C) : PrincipalIdeal c ⥤ PrincipalIdeal (F.obj c) where
  obj x := ⟨F.obj x.obj, hF.map_subLE x.le⟩
  map f := F.map f
  map_id x := F.map_id x.obj
  map_comp f g := F.map_comp f g

/-- Object action of `IsLocalIso.restrictFunctor`. -/
@[simp, grind =]
theorem IsLocalIso.restrictFunctor_obj (F : C ⥤ D) [hF : IsInclusionPreserving F]
    (c : C) (x : PrincipalIdeal c) :
    (IsLocalIso.restrictFunctor F c).obj x = ⟨F.obj x.obj, hF.map_subLE x.le⟩ := rfl

/-- Morphism action of `IsLocalIso.restrictFunctor`. -/
@[simp, grind =]
theorem IsLocalIso.restrictFunctor_map (F : C ⥤ D) [IsInclusionPreserving F]
    (c : C) {x y : PrincipalIdeal c} (f : x ⟶ y) :
    (IsLocalIso.restrictFunctor F c).map f = F.map f := rfl

/-- Characterization of `Semigroup.IsLocalIso`. -/
theorem isLocalIso_iff (F : C ⥤ D) :
    IsLocalIso F ↔
      IsInclusionPreserving F ∧ F.Full ∧ F.Faithful ∧
        (∀ c : C, ∀ d : D, subLE d (F.obj c) → ∃ c' : C, subLE c' c ∧ F.obj c' = d) ∧
        (∀ {c a b : C}, subLE a c → subLE b c → subLE (F.obj a) (F.obj b) → subLE a b) :=
  ⟨fun h ↦ ⟨h.isInclusionPreserving, h.full, h.faithful, h.surj_principalIdeal,
      h.reflect_subLE_principalIdeal⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Helper constructor for `IsLocalIso` when `F` globally reflects `subLE` on objects. -/
theorem IsLocalIso.of_reflect_subLE {F : C ⥤ D} (hF : IsInclusionPreserving F)
    (hFull : F.Full) (hFaith : F.Faithful)
    (hsurj : ∀ c : C, ∀ d : D, subLE d (F.obj c) → ∃ c' : C, subLE c' c ∧ F.obj c' = d)
    (hrefl : ∀ {a b : C}, subLE (F.obj a) (F.obj b) → subLE a b) : IsLocalIso F where
  isInclusionPreserving := hF
  full := hFull
  faithful := hFaith
  surj_principalIdeal := hsurj
  reflect_subLE_principalIdeal _ _ := hrefl

/-- Every `NormalCatIso` has an inclusion-preserving, locally isomorphic forward functor. -/
theorem IsLocalIso.of_normalCatIso (e : NormalCatIso C D) : IsLocalIso e.functor where
  isInclusionPreserving := e.isInclusionPreserving_functor
  full :=
    { map_surjective := fun {a b} g ↦
        ⟨eqToHom (e.inv_obj_functor a).symm ≫ e.inverse.map g ≫ eqToHom (e.inv_obj_functor b), by
          simp only [Functor.map_comp, map_eqToHom_local]
          have ha : congrArg e.functor.obj (e.inv_obj_functor a).symm =
              (e.functor_obj_inv (e.functor.obj a)).symm := Subsingleton.elim _ _
          have hb : congrArg e.functor.obj (e.inv_obj_functor b) =
              e.functor_obj_inv (e.functor.obj b) := Subsingleton.elim _ _
          rw [ha, hb]
          exact e.functor_map_inv g⟩ }
  faithful :=
    { map_injective := fun {a b} f₁ f₂ hf ↦ by
        rw [← e.inv_map_functor f₁, ← e.inv_map_functor f₂, hf] }
  surj_principalIdeal c d hd :=
    ⟨e.inverse.obj d, by
      have h := e.isInclusionPreserving_inverse.map_subLE hd
      rwa [e.inv_obj_functor c] at h, e.functor_obj_inv d⟩
  reflect_subLE_principalIdeal _ _ h := e.subLE_iff.mp h

/-- For a local isomorphism `F : C ⥤ D` and object `c : C`, the restriction `F|_{⟨c⟩}` forms a
`NormalCatIso (PrincipalIdeal c) (PrincipalIdeal (F.obj c))`. -/
noncomputable def IsLocalIso.principalIdealIso {F : C ⥤ D} (hF : IsLocalIso F) (c : C) :
    NormalCatIso (PrincipalIdeal c) (PrincipalIdeal (F.obj c)) :=
  have hF_incl := hF.isInclusionPreserving
  have hF_full := hF.full
  have hF_faithful := hF.faithful
  let preObj : PrincipalIdeal (F.obj c) → PrincipalIdeal c := fun y ↦
    ⟨Classical.choose (hF.surj_principalIdeal c y.obj y.le),
      (Classical.choose_spec (hF.surj_principalIdeal c y.obj y.le)).1⟩
  let hObj : ∀ y : PrincipalIdeal (F.obj c), F.obj (preObj y).obj = y.obj := fun y ↦
    (Classical.choose_spec (hF.surj_principalIdeal c y.obj y.le)).2
  let invObj : ∀ x : PrincipalIdeal c,
      preObj ((IsLocalIso.restrictFunctor F c).obj x) = x := fun x ↦ by
    have hsub : F.obj (preObj ((IsLocalIso.restrictFunctor F c).obj x)).obj = F.obj x.obj :=
      hObj _
    exact PrincipalIdeal.ext (subLE_antisymm
      (hF.reflect_subLE_principalIdeal (preObj _).le x.le (by rw [hsub]; exact subLE_refl _))
      (hF.reflect_subLE_principalIdeal x.le (preObj _).le (by rw [hsub]; exact subLE_refl _)))
  { functor := IsLocalIso.restrictFunctor F c
    inverse :=
      { obj := preObj
        map := fun {y₁ y₂} g ↦
          F.preimage (eqToHom (hObj y₁) ≫ g ≫ eqToHom (hObj y₂).symm)
        map_id := fun y ↦ F.map_injective (by simp)
        map_comp := fun {y₁ y₂ y₃} g₁ g₂ ↦ F.map_injective (by
          have h1 : eqToHom (hObj y₁) ≫
              (@CategoryStruct.comp D _ y₁.obj y₂.obj y₃.obj g₁ g₂) ≫ eqToHom (hObj y₃).symm =
              (eqToHom (hObj y₁) ≫ g₁ ≫ eqToHom (hObj y₂).symm) ≫
                (eqToHom (hObj y₂) ≫ g₂ ≫ eqToHom (hObj y₃).symm) := by
            simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          have h2 : F.map (@CategoryStruct.comp (PrincipalIdeal c) _ _ _ _
              (F.preimage (eqToHom (hObj y₁) ≫ g₁ ≫ eqToHom (hObj y₂).symm))
              (F.preimage (eqToHom (hObj y₂) ≫ g₂ ≫ eqToHom (hObj y₃).symm))) =
              F.map (F.preimage (eqToHom (hObj y₁) ≫ g₁ ≫ eqToHom (hObj y₂).symm)) ≫
              F.map (F.preimage (eqToHom (hObj y₂) ≫ g₂ ≫ eqToHom (hObj y₃).symm)) :=
            F.map_comp _ _
          calc F.map (F.preimage (eqToHom (hObj y₁) ≫
                (@CategoryStruct.comp D _ y₁.obj y₂.obj y₃.obj g₁ g₂) ≫ eqToHom (hObj y₃).symm))
              = eqToHom (hObj y₁) ≫ (@CategoryStruct.comp D _ y₁.obj y₂.obj y₃.obj g₁ g₂) ≫
                  eqToHom (hObj y₃).symm := F.map_preimage _
            _ = (eqToHom (hObj y₁) ≫ g₁ ≫ eqToHom (hObj y₂).symm) ≫
                  (eqToHom (hObj y₂) ≫ g₂ ≫ eqToHom (hObj y₃).symm) := h1
            _ = F.map (F.preimage _) ≫ F.map (F.preimage _) := by
                  simp only [Functor.map_preimage]
            _ = _ := h2.symm) }
    inv_obj_functor := invObj
    functor_obj_inv := fun y ↦ PrincipalIdeal.ext (hObj y)
    inv_map_functor := fun {a b} f ↦ F.map_injective (by
      have ha_eq := PrincipalIdeal.eqToHom_val (invObj a).symm
      have hb_eq := PrincipalIdeal.eqToHom_val (invObj b)
      change F.map (@CategoryStruct.comp C _ a.obj (preObj ((restrictFunctor F c).obj a)).obj b.obj
          (eqToHom (invObj a).symm : a ⟶ preObj ((restrictFunctor F c).obj a))
          (@CategoryStruct.comp C _ (preObj ((restrictFunctor F c).obj a)).obj
            (preObj ((restrictFunctor F c).obj b)).obj b.obj
            (F.preimage (eqToHom (hObj ((restrictFunctor F c).obj a)) ≫ F.map f ≫
              eqToHom (hObj ((restrictFunctor F c).obj b)).symm))
            (eqToHom (invObj b) : preObj ((restrictFunctor F c).obj b) ⟶ b))) = F.map f
      rw [ha_eq, hb_eq, Functor.map_comp, Functor.map_comp, Functor.map_preimage,
        map_eqToHom_local, map_eqToHom_local]
      exact eqToHom_conj_cancel _ _ _ _ (F.map f))
    functor_map_inv := fun {a b} g ↦ by
      have ha_obj : ((restrictFunctor F c).obj (preObj a)) = a := PrincipalIdeal.ext (hObj a)
      have hb_obj : ((restrictFunctor F c).obj (preObj b)) = b := PrincipalIdeal.ext (hObj b)
      have ha_eq := PrincipalIdeal.eqToHom_val ha_obj.symm
      have hb_eq := PrincipalIdeal.eqToHom_val hb_obj
      change @CategoryStruct.comp D _ a.obj ((restrictFunctor F c).obj (preObj a)).obj b.obj
          (eqToHom ha_obj.symm : a ⟶ (restrictFunctor F c).obj (preObj a))
          (@CategoryStruct.comp D _ ((restrictFunctor F c).obj (preObj a)).obj
            ((restrictFunctor F c).obj (preObj b)).obj b.obj
            (F.map (F.preimage (eqToHom (hObj a) ≫ g ≫ eqToHom (hObj b).symm)))
            (eqToHom hb_obj : (restrictFunctor F c).obj (preObj b) ⟶ b)) = g
      rw [ha_eq, hb_eq, Functor.map_preimage]
      exact eqToHom_conj_cancel (A := D) _ _ _ _ (g : a.obj ⟶ b.obj)
    isInclusionPreserving_functor := ⟨fun {a b} h ↦ by
      have h' : subLE a.obj b.obj := h
      exact ⟨hF.isInclusionPreserving.map_subLE h', hF.isInclusionPreserving.map_incl_eq h'⟩⟩
    isInclusionPreserving_inverse := ⟨fun {y₁ y₂} hy ↦ by
      have hy' : subLE y₁.obj y₂.obj := hy
      have hsub : subLE (preObj y₁).obj (preObj y₂).obj :=
        hF.reflect_subLE_principalIdeal (preObj y₁).le (preObj y₂).le
          (by rw [hObj y₁, hObj y₂]; exact hy')
      refine ⟨hsub, F.map_injective (by
        change F.map (F.preimage (eqToHom (hObj y₁) ≫ incl hy' ≫ eqToHom (hObj y₂).symm)) =
          F.map (incl hsub)
        rw [Functor.map_preimage, hF.isInclusionPreserving.map_incl_eq hsub]
        obtain ⟨h', hh'⟩ := eqToHom_comp_incl_comp_eqToHom (hObj y₁) (hObj y₂).symm hy'
        rw [hh'])⟩⟩ }

end LocalIsomorphism

/-! ### 4. $\mathcal{M}$-Sets and Cross-Connections -/

section CrossConnectionDefs

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [NormalCategory C] [NormalCategory D]

/-- The $\mathcal{M}$-set $\mathcal{M}\gamma = \{c \in C \mid \mathrm{IsIso}(\gamma(c))\}$ of a
normal cone $\gamma \in \widehat{C}$. -/
def Cone.mSet (γ : Cone C) : Set C :=
  {c : C | IsIso (γ.app c)}

/-- Characterization of membership in `Cone.mSet`. -/
@[simp, grind =]
theorem Cone.mem_mSet_iff (γ : Cone C) {c : C} : c ∈ γ.mSet ↔ IsIso (γ.app c) := Iff.rfl

/-- Every normal cone has a nonempty $\mathcal{M}$-set. -/
theorem Cone.mSet_nonempty (γ : Cone C) : γ.mSet.Nonempty :=
  γ.exists_isIso

/-- $\mathcal{R}$-equivalent cones have equal $\mathcal{M}$-sets. -/
theorem Cone.mSet_eq_of_greenR {γ δ : Cone C} (hR : GreenR γ δ) : γ.mSet = δ.mSet := by
  obtain ⟨h, hh, hEq⟩ := cone_greenR_iff.mp hR
  rw [hEq]
  ext c
  have hiso_h : IsIso h := hh
  simp only [Cone.mem_mSet_iff, Cone.compEpi_app]
  refine ⟨fun hcomp ↦ ?_, fun hd ↦ @IsIso.comp_isIso _ _ _ _ _ (δ.app c) h hd hh⟩
  have hiso_comp : IsIso (δ.app c ≫ h) := hcomp
  refine ⟨⟨h ≫ inv (δ.app c ≫ h), by rw [← Category.assoc, IsIso.hom_inv_id], ?_⟩⟩
  calc (h ≫ inv (δ.app c ≫ h)) ≫ δ.app c
      = (h ≫ inv (δ.app c ≫ h)) ≫ (δ.app c ≫ h) ≫ inv h := by
        rw [Category.assoc (δ.app c), IsIso.hom_inv_id h, Category.comp_id]
    _ = h ≫ (inv (δ.app c ≫ h) ≫ (δ.app c ≫ h)) ≫ inv h := by
        simp only [Category.assoc]
    _ = h ≫ inv h := by rw [IsIso.inv_hom_id, Category.id_comp]
    _ = 𝟙 δ.vertex := IsIso.hom_inv_id h

/-- The $\mathcal{M}$-set $\mathcal{M}H(\varepsilon; -) =
\{c \in C \mid \mathrm{IsIso}(\varepsilon(c))\}$ of an object in $N^* C$. -/
noncomputable def NormalDual.mSet (F : NormalDual C) : Set C :=
  F.gen.mSet

/-- Characterization of `NormalDual.mSet` on `NormalDual.mkObj hε`. -/
@[simp, grind =]
theorem NormalDual.mSet_mkObj {ε : Cone C} (hε : IsIdempotentElem ε) :
    (NormalDual.mkObj hε).mSet = ε.mSet := by
  have hR : GreenR (NormalDual.mkObj hε).gen ε :=
    (NormalDual.mkObj_eq_mkObj_iff (NormalDual.mkObj hε).isIdempotentElem_gen hε).mp
      (NormalDual.mkObj_gen _)
  exact Cone.mSet_eq_of_greenR hR

/-- Characterization of membership in `(NormalDual.mkObj hε).mSet`. -/
theorem NormalDual.mem_mSet_mkObj_iff {ε : Cone C} (hε : IsIdempotentElem ε) {c : C} :
    c ∈ (NormalDual.mkObj hε).mSet ↔ IsIso (ε.app c) := by
  rw [NormalDual.mSet_mkObj hε, Cone.mem_mSet_iff]

/-- A functor $\Gamma : D \to N^* C$ is a *cross-connection* from $D$ to $C$ if $\Gamma$ is a
local isomorphism and every object $c \in C$ lies in $\mathcal{M}\Gamma(d)$ for some $d \in D$. -/
class IsCrossConnection (Γ : D ⥤ NormalDual C) : Prop where
  /-- $\Gamma$ is a local isomorphism. -/
  isLocalIso : IsLocalIso Γ
  /-- Every object $c \in C$ is covered by $\mathcal{M}\Gamma(d)$ for some $d \in D$. -/
  exists_mem_mSet : ∀ c : C, ∃ d : D, c ∈ (Γ.obj d).mSet

attribute [instance] IsCrossConnection.isLocalIso

/-- Characterization of `Semigroup.IsCrossConnection`. -/
theorem isCrossConnection_iff (Γ : D ⥤ NormalDual C) :
    IsCrossConnection Γ ↔ IsLocalIso Γ ∧ ∀ c : C, ∃ d : D, c ∈ (Γ.obj d).mSet :=
  ⟨fun h ↦ ⟨h.isLocalIso, h.exists_mem_mSet⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

end CrossConnectionDefs

/-! ### 5. Cross-Connection Bifunctors, Dualities, and Linked Cones -/

section Bifunctors

section LeftBifunctor

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [NormalCategory C]

/-- The bifunctor $\Gamma(-, -) : C \times D \to \mathbf{Type}$ associated to a functor
$\Gamma : D \to N^* C$, sending $(c, d) \mapsto \Gamma(d)(c) \subseteq \widehat{C}$. -/
@[expose] noncomputable def crossConnectionBifunctor (Γ : D ⥤ NormalDual C) :
    C × D ⥤ Type (max u₁ v₁) where
  obj p := ↥((Γ.obj p.2).carrier p.1)
  map {p q} f := TypeCat.ofHom fun x ↦
    ((Γ.map f.2).app q.1) (((Γ.obj p.2).toFunctor.map f.1) x)
  map_id p := by
    apply ConcreteCategory.hom_ext
    intro x
    change (((Γ.map (𝟙 p.2)).app p.1) (((Γ.obj p.2).toFunctor.map (𝟙 p.1)) x)) = x
    rw [Γ.map_id, (Γ.obj p.2).toFunctor.map_id]
    rfl
  map_comp {p q r} f g := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    have hnat_eval := congrArg (fun φ : (Γ.obj p.2).toFunctor.obj q.1 ⟶
        (Γ.obj q.2).toFunctor.obj r.1 ↦
      ((φ (((Γ.obj p.2).toFunctor.map f.1) x)).val : Cone C)) ((Γ.map f.2).naturality g.1)
    change ((Γ.map (f.2 ≫ g.2)).app r.1 (((Γ.obj p.2).toFunctor.map (f.1 ≫ g.1)) x)).val =
      ((Γ.map g.2).app r.1 (((Γ.obj q.2).toFunctor.map g.1)
        ((Γ.map f.2).app q.1 (((Γ.obj p.2).toFunctor.map f.1) x)))).val
    rw [Γ.map_comp, (Γ.obj p.2).toFunctor.map_comp]
    change ((Γ.map g.2).app r.1 ((Γ.map f.2).app r.1
        (((Γ.obj p.2).toFunctor.map g.1) (((Γ.obj p.2).toFunctor.map f.1) x)))).val = _
    have hnat' : (((Γ.map f.2).app r.1) (((Γ.obj p.2).toFunctor.map g.1)
          (((Γ.obj p.2).toFunctor.map f.1) x))) =
        ((Γ.obj q.2).toFunctor.map g.1) (((Γ.map f.2).app q.1)
          (((Γ.obj p.2).toFunctor.map f.1) x)) :=
      Subtype.ext hnat_eval
    rw [hnat']

/-- Object action of `Semigroup.crossConnectionBifunctor`. -/
@[grind =]
theorem crossConnectionBifunctor_obj (Γ : D ⥤ NormalDual C) (p : C × D) :
    (crossConnectionBifunctor Γ).obj p = ↥((Γ.obj p.2).carrier p.1) := rfl

/-- Coercion of the morphism action of `Semigroup.crossConnectionBifunctor`. -/
@[simp, grind =]
theorem crossConnectionBifunctor_map_coe (Γ : D ⥤ NormalDual C) {p q : C × D}
    (f : p ⟶ q) (x : (Γ.obj p.2).carrier p.1) :
    ((crossConnectionBifunctor Γ).map f x).val =
      (((Γ.map f.2).app q.1) (((Γ.obj p.2).toFunctor.map f.1) x)).val := rfl

end LeftBifunctor

section RightBifunctor

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [NormalCategory D]

/-- The dual bifunctor $\Delta(-, -) : C \times D \to \mathbf{Type}$ associated to a functor
$\Delta : C \to N^* D$, sending $(c, d) \mapsto \Delta(c)(d) \subseteq \widehat{D}$. -/
@[expose] noncomputable def dualCrossConnectionBifunctor (Δ : C ⥤ NormalDual D) :
    C × D ⥤ Type (max u₂ v₂) where
  obj p := ↥((Δ.obj p.1).carrier p.2)
  map {p q} f := TypeCat.ofHom fun y ↦
    ((Δ.map f.1).app q.2) (((Δ.obj p.1).toFunctor.map f.2) y)
  map_id p := by
    apply ConcreteCategory.hom_ext
    intro y
    change (((Δ.map (𝟙 p.1)).app p.2) (((Δ.obj p.1).toFunctor.map (𝟙 p.2)) y)) = y
    rw [Δ.map_id, (Δ.obj p.1).toFunctor.map_id]
    rfl
  map_comp {p q r} f g := by
    apply ConcreteCategory.hom_ext
    intro y
    apply Subtype.ext
    have hnat_eval := congrArg (fun φ : (Δ.obj p.1).toFunctor.obj q.2 ⟶
        (Δ.obj q.1).toFunctor.obj r.2 ↦
      ((φ (((Δ.obj p.1).toFunctor.map f.2) y)).val : Cone D)) ((Δ.map f.1).naturality g.2)
    change ((Δ.map (f.1 ≫ g.1)).app r.2 (((Δ.obj p.1).toFunctor.map (f.2 ≫ g.2)) y)).val =
      ((Δ.map g.1).app r.2 (((Δ.obj q.1).toFunctor.map g.2)
        ((Δ.map f.1).app q.2 (((Δ.obj p.1).toFunctor.map f.2) y)))).val
    rw [Δ.map_comp, (Δ.obj p.1).toFunctor.map_comp]
    change ((Δ.map g.1).app r.2 ((Δ.map f.1).app r.2
        (((Δ.obj p.1).toFunctor.map g.2) (((Δ.obj p.1).toFunctor.map f.2) y)))).val = _
    have hnat' : (((Δ.map f.1).app r.2) (((Δ.obj p.1).toFunctor.map g.2)
          (((Δ.obj p.1).toFunctor.map f.2) y))) =
        ((Δ.obj q.1).toFunctor.map g.2) (((Δ.map f.1).app q.2)
          (((Δ.obj p.1).toFunctor.map f.2) y)) :=
      Subtype.ext hnat_eval
    rw [hnat']

/-- Object action of `Semigroup.dualCrossConnectionBifunctor`. -/
@[grind =]
theorem dualCrossConnectionBifunctor_obj (Δ : C ⥤ NormalDual D) (p : C × D) :
    (dualCrossConnectionBifunctor Δ).obj p = ↥((Δ.obj p.1).carrier p.2) := rfl

/-- Coercion of the morphism action of `Semigroup.dualCrossConnectionBifunctor`. -/
@[simp, grind =]
theorem dualCrossConnectionBifunctor_map_coe (Δ : C ⥤ NormalDual D) {p q : C × D}
    (f : p ⟶ q) (y : (Δ.obj p.1).carrier p.2) :
    ((dualCrossConnectionBifunctor Δ).map f y).val =
      (((Δ.map f.1).app q.2) (((Δ.obj p.1).toFunctor.map f.2) y)).val := rfl

end RightBifunctor

section LinkedConesAndDuality

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [NormalCategory C] [NormalCategory D]

/-- The product semigroup $\widehat{C} \times \widehat{D}^{\mathrm{op}}$ of normal cones is
von Neumann regular. -/
noncomputable instance instIsRegularSemigroupProdMulOpposite :
    IsRegularSemigroup (Cone C × (Cone D)ᵐᵒᵖ) where
  isRegular p := by
    obtain ⟨γ', hγ'⟩ := isRegular_cone (C := C) p.1
    obtain ⟨δ', hδ'⟩ := isRegular_cone (C := D) p.2.unop
    refine ⟨(γ', MulOpposite.op δ'), Prod.ext hγ' ?_⟩
    apply MulOpposite.unop_injective
    simp only [Prod.snd_mul, MulOpposite.unop_mul, MulOpposite.unop_op]
    rw [← mul_assoc]
    exact hδ'

section SameUniverseDuality

variable {C' : Type u₁} {D' : Type u₁} [Category.{v₁} C'] [Category.{v₁} D']
  [NormalCategory C'] [NormalCategory D']

/-- The set of pairs of linked cones $\tilde{S}\Gamma \subseteq \widehat{C'} \times
(\widehat{D'})^{\mathrm{op}}$ induced by a natural isomorphism
$\chi : \Gamma(-, -) \cong \Delta(-, -)$. -/
def LinkedCones {Γ : D' ⥤ NormalDual C'} {Δ : C' ⥤ NormalDual D'}
    (χ : crossConnectionBifunctor Γ ≅ dualCrossConnectionBifunctor Δ) :
    Set (Cone C' × (Cone D')ᵐᵒᵖ) :=
  {p | ∃ (c : C') (d : D') (hc : p.1 ∈ (Γ.obj d).carrier c),
    (χ.hom.app (c, d) ⟨p.1, hc⟩).val = p.2.unop}

/-- Characterization of membership in `Semigroup.LinkedCones`. -/
@[simp, grind =]
theorem mem_linkedCones_iff {Γ : D' ⥤ NormalDual C'} {Δ : C' ⥤ NormalDual D'}
    (χ : crossConnectionBifunctor Γ ≅ dualCrossConnectionBifunctor Δ)
    {p : Cone C' × (Cone D')ᵐᵒᵖ} :
    p ∈ LinkedCones χ ↔
      ∃ (c : C') (d : D') (hc : p.1 ∈ (Γ.obj d).carrier c),
        (χ.hom.app (c, d) ⟨p.1, hc⟩).val = p.2.unop :=
  Iff.rfl

/-- A cross-connection $\Delta : C' \to N^* D'$ together with a natural isomorphism
$\chi : \Gamma(-, -) \cong \Delta(-, -)$ constitutes a *cross-connection duality* for $\Gamma$
when both functors are cross-connections, share dual $\mathcal{M}$-sets
($c \in \mathcal{M}\Gamma(d) \iff d \in \mathcal{M}\Delta(c)$), and their linked cones form a
regular subsemigroup of $\widehat{C'} \times (\widehat{D'})^{\mathrm{op}}$. -/
structure IsCrossConnectionDuality (Γ : D' ⥤ NormalDual C') (Δ : C' ⥤ NormalDual D')
    (χ : crossConnectionBifunctor Γ ≅ dualCrossConnectionBifunctor Δ) : Prop where
  /-- $\Gamma$ is a cross-connection. -/
  isCrossConnection_left : IsCrossConnection Γ
  /-- $\Delta$ is a cross-connection. -/
  isCrossConnection_right : IsCrossConnection Δ
  /-- $\mathcal{M}$-set reciprocity:
  $c \in \mathcal{M}\Gamma(d) \iff d \in \mathcal{M}\Delta(c)$. -/
  mSet_iff : ∀ (c : C') (d : D'), c ∈ (Γ.obj d).mSet ↔ d ∈ (Δ.obj c).mSet
  /-- Multiplicative closure of linked cones in
  $\widehat{C'} \times (\widehat{D'})^{\mathrm{op}}$. -/
  mul_mem : ∀ {p q : Cone C' × (Cone D')ᵐᵒᵖ},
    p ∈ LinkedCones χ → q ∈ LinkedCones χ → p * q ∈ LinkedCones χ
  /-- Regular inverse closure of linked cones. -/
  exists_inv_mem : ∀ {p : Cone C' × (Cone D')ᵐᵒᵖ},
    p ∈ LinkedCones χ → ∃ q ∈ LinkedCones χ, IsInnerInverse p q

end SameUniverseDuality

end LinkedConesAndDuality

end Bifunctors

/-! ### 6. Concrete Nontrivial and Negative Witnesses -/

section Witnesses

private theorem isCrossConnection_of_normalCatIso {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] [NormalCategory C] [NormalCategory D]
    (e : NormalCatIso D (NormalDual C)) : IsCrossConnection e.functor where
  isLocalIso := IsLocalIso.of_normalCatIso e
  exists_mem_mSet c := by
    obtain ⟨ε, hεv, hεid⟩ := exists_idempotent_cone c
    have hε : IsIdempotentElem ε := isIdempotentElem_cone_iff.mpr hεid
    refine ⟨e.inverse.obj (NormalDual.mkObj hε), ?_⟩
    rw [e.functor_obj_inv, NormalDual.mem_mSet_mkObj_iff hε]
    have happ : ε.app c = eqToHom hεv.symm := by
      have h0 : ε.app c = eqToHom hεv.symm ≫ ε.app ε.vertex := by
        cases hεv; simp
      rw [h0, hεid, Category.comp_id]
    rw [happ]
    infer_instance

/-- Positive witness: `gammaFunctor (Equiv.Perm (Fin 3))` is a nontrivial Nambooripad
cross-connection from `RightIdealCat (Equiv.Perm (Fin 3))` to
`NormalDual (LeftIdealCat (Equiv.Perm (Fin 3)))`. -/
theorem isCrossConnection_gammaFunctor_perm_fin3 :
    IsCrossConnection (gammaFunctor (Equiv.Perm (Fin 3))) ∧
      Nontrivial (Equiv.Perm (Fin 3)) := by
  let hbij := (principalConeMulEquiv (Equiv.Perm (Fin 3))).bijective
  change IsCrossConnection (gammaFunctor (Equiv.Perm (Fin 3))) ∧ _
  refine ⟨?_, inferInstance⟩
  rw [← gammaNormalCatIsoOfBijective_functor (Equiv.Perm (Fin 3)) hbij]
  exact isCrossConnection_of_normalCatIso
    (gammaNormalCatIsoOfBijective (Equiv.Perm (Fin 3)) hbij)

/-- Negative witness: the constant functor into `NormalDual (NonemptySubCat Bool)` fails to be
a cross-connection (it is neither faithful nor surjective on $\mathcal{M}$-sets). -/
theorem not_isCrossConnection_const_nonemptySubCat_bool :
    ∃ (F : NonemptySubCat Bool ⥤ NormalDual (NonemptySubCat Bool)),
      ¬ IsCrossConnection F := by
  let sF : NonemptySubCat Bool := ⟨{false}, ⟨false, rfl⟩⟩
  let sU : NonemptySubCat Bool := ⟨Set.univ, ⟨false, Set.mem_univ _⟩⟩
  obtain ⟨εF, hεFv, hεFid⟩ := exists_idempotent_cone sF
  have hF : IsIdempotentElem εF := isIdempotentElem_cone_iff.mpr hεFid
  refine ⟨(Functor.const (NonemptySubCat Bool)).obj (NormalDual.mkObj hF), fun hcc ↦ ?_⟩
  obtain ⟨d, hd⟩ := hcc.exists_mem_mSet sU
  change sU ∈ (NormalDual.mkObj hF).mSet at hd
  rw [NormalDual.mem_mSet_mkObj_iff hF] at hd
  have hiso_sU : IsIso (εF.app sU) := hd
  let k : sU ⟶ sF := εF.app sU ≫ eqToHom hεFv
  have hk_iso : IsIso k := inferInstance
  have h1 : (k.hom ⟨false, Set.mem_univ _⟩).val = false := (k.hom ⟨false, Set.mem_univ _⟩).property
  have h2 : (k.hom ⟨true, Set.mem_univ _⟩).val = false := (k.hom ⟨true, Set.mem_univ _⟩).property
  have hkk : k.hom ⟨false, Set.mem_univ _⟩ = k.hom ⟨true, Set.mem_univ _⟩ :=
    Subtype.ext (h1.trans h2.symm)
  have heq : (k ≫ inv k).hom ⟨false, Set.mem_univ _⟩ =
      (k ≫ inv k).hom ⟨true, Set.mem_univ _⟩ := by
    change (inv k).hom (k.hom ⟨false, Set.mem_univ _⟩) =
      (inv k).hom (k.hom ⟨true, Set.mem_univ _⟩)
    rw [hkk]
  rw [IsIso.hom_inv_id] at heq
  exact Bool.noConfusion (congrArg Subtype.val heq)

end Witnesses

end Semigroup
