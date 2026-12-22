module

public import PaperLib.GroupTheory.Semigroup.NormalCategory
public import Mathlib.CategoryTheory.Endomorphism

/-!
# Bounded-Above Normal Categories and Cone Monoids

Theory of bounded-above normal categories (`Semigroup.IsBoundedAboveNormalCategory`) and the
resulting regular monoid structure on their cones:

1. **Bounded-above normal categories** (`Semigroup.IsBoundedAboveNormalCategory`): existence of a
   largest object under `Semigroup.subLE`.
2. **Explicit largest-object API** (`Semigroup.topIdempotentCone`, `Semigroup.coneOfTopHom`,
   `Semigroup.coneMulEquivEndOp`): given any largest object $k$, $\gamma(k)$ is epic, the
   inclusion cone `topIdempotentCone hk` is a two-sided identity for cone multiplication, and
   `Cone C ≃* (CategoryTheory.End k)ᵐᵒᵖ`.
3. **Canonical top object and cone monoid** (`Semigroup.topObj`, `Semigroup.instMonoidCone`,
   `Semigroup.coneMonoidMulEquivEndOp`): unique top object `topObj C`, the regular monoid
   `Monoid (Cone C)` (regular via `Semigroup.isRegular_cone`), and the monoid isomorphism
   `Cone C ≃* (CategoryTheory.End (topObj C))ᵐᵒᵖ`.
4. **Invariance under `NormalCatIso`** (`Semigroup.NormalCatIso.isBoundedAboveNormalCategory_iff`,
   `Semigroup.NormalCatIso.functor_obj_topObj`, `Semigroup.NormalCatIso.mapCone_one`).
5. **Concrete `[Nontrivial]` witnesses**: `NonemptySubCat X` (`[Nonempty X]`) is bounded above
   with `(topObj (NonemptySubCat X)).1 = Set.univ`, whereas `Codiscrete Bool` is not bounded above.

## Main declarations

- `Semigroup.IsBoundedAboveNormalCategory`, `Semigroup.isBoundedAboveNormalCategory_iff`.
- `Semigroup.epi_app_of_forall_subLE`, `Semigroup.topIdempotentCone`,
  `Semigroup.topIdempotentCone_def`, `Semigroup.topIdempotentCone_vertex`,
  `Semigroup.topIdempotentCone_app`, `Semigroup.isIdempotentElem_topIdempotentCone`,
  `Semigroup.topIdempotentCone_mul`, `Semigroup.mul_topIdempotentCone`,
  `Semigroup.coneOfTopHom`, `Semigroup.coneOfTopHom_def`, `Semigroup.coneOfTopHom_vertex`,
  `Semigroup.coneOfTopHom_app`, `Semigroup.coneMulEquivEndOp`,
  `Semigroup.coneMulEquivEndOp_apply_unop_asHom`, `Semigroup.coneMulEquivEndOp_symm_apply`.
- `Semigroup.topObj`, `Semigroup.subLE_topObj`, `Semigroup.subLE_topObj_iff`,
  `Semigroup.topObj_eq_of_forall_subLE`, `Semigroup.topObj_subLE_iff`,
  `Semigroup.instMonoidCone`, `Semigroup.one_cone_def`, `Semigroup.one_cone_vertex`,
  `Semigroup.one_cone_app`, `Semigroup.coneMonoidMulEquivEndOp`.
- `Semigroup.NormalCatIso.isBoundedAboveNormalCategory_iff`,
  `Semigroup.NormalCatIso.functor_obj_topObj`, `Semigroup.NormalCatIso.mapCone_one`.
- `Semigroup.instIsBoundedAboveNormalCategoryNonemptySubCat`, `Semigroup.topObj_nonemptySubCat`,
  `Semigroup.not_isBoundedAboveNormalCategory_codiscrete_bool`.

## References

* P. A. Azeef Muhammed, Gracinda M. S. Gomes, *Left reductive regular semigroups*,
  arXiv:2501.06676 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Semigroup

open CategoryTheory

universe u v u₁ v₁ u₂ v₂

section BoundedAboveNormalCategory

/-- A normal category $C$ is *bounded above* if it has a largest object under `Semigroup.subLE`. -/
class IsBoundedAboveNormalCategory (C : Type u) [Category.{v} C] [NormalCategory C] : Prop where
  /-- Existence of an object dominating every object of $C$ under `Semigroup.subLE`. -/
  exists_top : ∃ d : C, ∀ c : C, subLE c d

/-- Simp characterization of `Semigroup.IsBoundedAboveNormalCategory`. -/
@[simp, grind =]
theorem isBoundedAboveNormalCategory_iff (C : Type u) [Category.{v} C] [NormalCategory C] :
    IsBoundedAboveNormalCategory C ↔ ∃ d : C, ∀ c : C, subLE c d :=
  ⟨fun h ↦ h.exists_top, fun h ↦ ⟨h⟩⟩

section LargestObjectAPI

variable {C : Type u} [Category.{v} C] [NormalCategory C]

/-- Given $k \in C$ dominating every object of $C$ under `Semigroup.subLE`, every cone component
$\gamma(k)$ is an epimorphism. -/
theorem epi_app_of_forall_subLE (γ : Cone C) {k : C} (hk : ∀ c : C, subLE c k) :
    Epi (γ.app k) := by
  obtain ⟨c, hc⟩ := γ.exists_isIso
  have : Epi (γ.app c) := inferInstance
  exact epi_of_epi_fac (γ.naturality (hk c))

/-- Canonical idempotent cone at a largest object $k \in C$, with components $j(c, k)$. -/
def topIdempotentCone {k : C} (hk : ∀ c : C, subLE c k) : Cone C where
  vertex := k
  app c := incl (hk c)
  naturality' h := incl_comp h _
  exists_isIso' := ⟨k, by rw [incl_self]; infer_instance⟩

/-- Definitional unfolding of `Semigroup.topIdempotentCone`. -/
lemma topIdempotentCone_def {k : C} (hk : ∀ c : C, subLE c k) :
    topIdempotentCone hk =
      ⟨k, fun c ↦ incl (hk c), fun h ↦ incl_comp h _,
        ⟨k, by rw [incl_self]; infer_instance⟩⟩ :=
  rfl

@[simp, grind =]
theorem topIdempotentCone_vertex {k : C} (hk : ∀ c : C, subLE c k) :
    (topIdempotentCone hk).vertex = k := rfl

@[simp, grind =]
theorem topIdempotentCone_app {k : C} (hk : ∀ c : C, subLE c k) (c : C) :
    (topIdempotentCone hk).app c = incl (hk c) := rfl

/-- The largest-object cone `topIdempotentCone hk` is an idempotent in `Cone C`. -/
theorem isIdempotentElem_topIdempotentCone {k : C} (hk : ∀ c : C, subLE c k) :
    IsIdempotentElem (topIdempotentCone hk) :=
  isIdempotentElem_cone_iff.mpr (incl_self (hk k))

/-- Left identity law for `topIdempotentCone hk` in `Cone C`. -/
@[simp]
theorem topIdempotentCone_mul {k : C} (hk : ∀ c : C, subLE c k) (γ : Cone C) :
    topIdempotentCone hk * γ = γ := by
  have : Epi (γ.app k) := epi_app_of_forall_subLE γ hk
  have hv : im (γ.app k) = γ.vertex := im_of_epi (γ.app k)
  refine Cone.ext_of_vertex_eq hv fun c ↦ ?_
  change (incl (hk c) ≫ epiPart (γ.app k)) ≫ eqToHom hv = γ.app c
  rw [Category.assoc, epiPart_of_epi (γ.app k), γ.naturality (hk c)]

/-- Right identity law for `topIdempotentCone hk` in `Cone C`. -/
@[simp]
theorem mul_topIdempotentCone {k : C} (hk : ∀ c : C, subLE c k) (γ : Cone C) :
    γ * topIdempotentCone hk = γ := by
  have hv : im (incl (hk γ.vertex)) = γ.vertex := im_incl (hk γ.vertex)
  refine Cone.ext_of_vertex_eq hv fun c ↦ ?_
  change (γ.app c ≫ epiPart (incl (hk γ.vertex))) ≫ eqToHom hv = γ.app c
  rw [epiPart_incl (hk γ.vertex), Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- Cone associated to $f : k \to k$ at a largest object $k$, with components
$j(c, k) \gg f^\circ$. -/
noncomputable def coneOfTopHom {k : C} (hk : ∀ c : C, subLE c k) (f : k ⟶ k) : Cone C where
  vertex := im f
  app c := incl (hk c) ≫ epiPart f
  naturality' h := by rw [← Category.assoc, incl_comp]
  exists_isIso' := by
    obtain ⟨c, d, q, u, hdi, ⟨hck, hq⟩, hu, hfac⟩ := has_normal_fac (epiPart f)
    have hfac' : (q ≫ u) ≫ incl hdi = epiPart f := by rw [Category.assoc, ← hfac]
    have : Epi (incl hdi) := epi_of_epi_fac hfac'
    have : IsIso (incl hdi) := isIso_incl_of_epi hdi
    have hEq : incl (hk c) ≫ epiPart f = u ≫ incl hdi := by
      rw [Subsingleton.elim (hk c) hck, hfac, ← Category.assoc (incl hck) q, hq, Category.id_comp]
    exact ⟨c, hEq ▸ inferInstance⟩

/-- Definitional unfolding of `Semigroup.coneOfTopHom`. -/
lemma coneOfTopHom_def {k : C} (hk : ∀ c : C, subLE c k) (f : k ⟶ k) :
    coneOfTopHom hk f =
      ⟨im f, fun c ↦ incl (hk c) ≫ epiPart f,
        fun h ↦ by rw [← Category.assoc, incl_comp], (coneOfTopHom hk f).exists_isIso'⟩ :=
  rfl

@[simp, grind =]
theorem coneOfTopHom_vertex {k : C} (hk : ∀ c : C, subLE c k) (f : k ⟶ k) :
    (coneOfTopHom hk f).vertex = im f := rfl

@[simp, grind =]
theorem coneOfTopHom_app {k : C} (hk : ∀ c : C, subLE c k) (f : k ⟶ k) (c : C) :
    (coneOfTopHom hk f).app c = incl (hk c) ≫ epiPart f := rfl

/-- Semigroup isomorphism $\widehat{C} \simeq^* (\mathrm{End}_C(k))^{\mathrm{op}}$ for any normal
category $C$ with largest object $k$, sending $\gamma \mapsto \gamma(k) \gg j(z_\gamma, k)$. -/
noncomputable def coneMulEquivEndOp {k : C} (hk : ∀ c : C, subLE c k) :
    Cone C ≃* (CategoryTheory.End k)ᵐᵒᵖ where
  toFun γ := MulOpposite.op (CategoryTheory.End.of (γ.app k ≫ incl (hk γ.vertex)))
  invFun a := coneOfTopHom hk a.unop.asHom
  left_inv γ := by
    let f : k ⟶ k := γ.app k ≫ incl (hk γ.vertex)
    have : Epi (γ.app k) := epi_app_of_forall_subLE γ hk
    have hv : im f = γ.vertex := im_eq_of_epi_comp_incl (γ.app k) (hk γ.vertex) rfl
    refine Cone.ext_of_vertex_eq hv fun c ↦ ?_
    change (incl (hk c) ≫ epiPart f) ≫ eqToHom hv = γ.app c
    rw [Category.assoc, epiPart_eq_of_epi_comp_incl (γ.app k) (hk γ.vertex) rfl,
      γ.naturality (hk c)]
  right_inv a := MulOpposite.unop_injective <| CategoryTheory.End.ext <| by
    change (incl (hk k) ≫ epiPart a.unop.asHom) ≫ incl (hk (im a.unop.asHom)) = a.unop.asHom
    rw [incl_self (hk k), Category.id_comp,
      Subsingleton.elim (hk (im a.unop.asHom)) (im_subLE a.unop.asHom), epiPart_comp_incl]
  map_mul' γ₁ γ₂ := MulOpposite.unop_injective <| CategoryTheory.End.ext <| by
    change (γ₁.app k ≫ epiPart (γ₂.app γ₁.vertex)) ≫
        incl (hk (im (γ₂.app γ₁.vertex))) =
      (γ₁.app k ≫ incl (hk γ₁.vertex)) ≫ γ₂.app k ≫ incl (hk γ₂.vertex)
    rw [← incl_comp (im_subLE (γ₂.app γ₁.vertex)) (hk γ₂.vertex), Category.assoc,
      ← Category.assoc (epiPart (γ₂.app γ₁.vertex)), epiPart_comp_incl, Category.assoc,
      ← Category.assoc (incl (hk γ₁.vertex)) (γ₂.app k), γ₂.naturality (hk γ₁.vertex)]

@[simp]
theorem coneMulEquivEndOp_apply_unop_asHom
    {k : C} (hk : ∀ c : C, subLE c k) (γ : Cone C) :
    (coneMulEquivEndOp hk γ).unop.asHom = γ.app k ≫ incl (hk γ.vertex) := rfl

@[simp]
theorem coneMulEquivEndOp_symm_apply
    {k : C} (hk : ∀ c : C, subLE c k) (a : (CategoryTheory.End k)ᵐᵒᵖ) :
    (coneMulEquivEndOp hk).symm a = coneOfTopHom hk a.unop.asHom := rfl

end LargestObjectAPI

section TopObjectAPI

/-- The unique largest object of a bounded-above normal category `C` under `Semigroup.subLE`. -/
noncomputable def topObj (C : Type u) [Category.{v} C] [NormalCategory C]
    [IsBoundedAboveNormalCategory C] : C :=
  (IsBoundedAboveNormalCategory.exists_top (C := C)).choose

variable {C : Type u} [Category.{v} C] [NormalCategory C] [IsBoundedAboveNormalCategory C]

/-- Every object of a bounded-above normal category `C` lies below `topObj C` under
`Semigroup.subLE`. -/
theorem subLE_topObj (c : C) : subLE c (topObj C) :=
  (IsBoundedAboveNormalCategory.exists_top (C := C)).choose_spec c

@[simp, grind =]
theorem subLE_topObj_iff (c : C) : subLE c (topObj C) ↔ True :=
  iff_true_intro (subLE_topObj c)

/-- Uniqueness of `topObj C` as the largest object under `Semigroup.subLE`. -/
theorem topObj_eq_of_forall_subLE {d : C} (hd : ∀ c : C, subLE c d) : topObj C = d :=
  subLE_antisymm (hd (topObj C)) (subLE_topObj d)

@[simp]
theorem topObj_subLE_iff {d : C} : subLE (topObj C) d ↔ d = topObj C :=
  ⟨fun h ↦ subLE_antisymm (subLE_topObj d) h, fun h ↦ h ▸ subLE_refl (topObj C)⟩

/-- When `C` is a bounded-above normal category, `Cone C` forms a monoid with identity
`topIdempotentCone (subLE_topObj (C := C))`. -/
noncomputable instance instMonoidCone : Monoid (Cone C) where
  toSemigroup := Semigroup.instSemigroupCone
  one := topIdempotentCone (subLE_topObj (C := C))
  one_mul := topIdempotentCone_mul (subLE_topObj (C := C))
  mul_one := mul_topIdempotentCone (subLE_topObj (C := C))

/-- Definitional unfolding of `(1 : Cone C)`. -/
lemma one_cone_def :
    (1 : Cone C) = topIdempotentCone (subLE_topObj (C := C)) := rfl

@[simp, grind =]
theorem one_cone_vertex : (1 : Cone C).vertex = topObj C := rfl

@[simp, grind =]
theorem one_cone_app (c : C) : (1 : Cone C).app c = incl (subLE_topObj c) := rfl

/-- Monoid isomorphism $\widehat{C} \simeq^* (\mathrm{End}_C(\top))^{\mathrm{op}}$ for any
bounded-above normal category $C$. -/
noncomputable def coneMonoidMulEquivEndOp :
    Cone C ≃* (CategoryTheory.End (topObj C))ᵐᵒᵖ :=
  coneMulEquivEndOp (subLE_topObj (C := C))

/-- Definitional unfolding of `Semigroup.coneMonoidMulEquivEndOp`. -/
lemma coneMonoidMulEquivEndOp_def :
    coneMonoidMulEquivEndOp (C := C) = coneMulEquivEndOp (subLE_topObj (C := C)) := rfl

@[simp]
theorem coneMonoidMulEquivEndOp_apply_unop_asHom (γ : Cone C) :
    (coneMonoidMulEquivEndOp γ).unop.asHom = γ.app (topObj C) ≫ incl (subLE_topObj γ.vertex) :=
  rfl

@[simp]
theorem coneMonoidMulEquivEndOp_symm_apply (a : (CategoryTheory.End (topObj C))ᵐᵒᵖ) :
    (coneMonoidMulEquivEndOp (C := C)).symm a =
      coneOfTopHom (subLE_topObj (C := C)) a.unop.asHom :=
  rfl

end TopObjectAPI

section NormalCatIsoTransfer

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [NormalCategory C] [NormalCategory D]

/-- Boundedness above of normal categories is invariant under `NormalCatIso`. -/
theorem NormalCatIso.isBoundedAboveNormalCategory_iff (e : NormalCatIso C D) :
    IsBoundedAboveNormalCategory C ↔ IsBoundedAboveNormalCategory D := by
  constructor
  · rintro ⟨⟨k, hk⟩⟩
    refine ⟨e.functor.obj k, fun d ↦ ?_⟩
    rw [← e.functor_obj_inv d]
    exact e.isInclusionPreserving_functor.map_subLE (hk (e.inverse.obj d))
  · rintro ⟨⟨k, hk⟩⟩
    refine ⟨e.inverse.obj k, fun c ↦ ?_⟩
    rw [← e.inv_obj_functor c]
    exact e.isInclusionPreserving_inverse.map_subLE (hk (e.functor.obj c))

/-- A normal category isomorphism between bounded-above normal categories maps `topObj C` to
`topObj D`. -/
theorem NormalCatIso.functor_obj_topObj (e : NormalCatIso C D)
    [IsBoundedAboveNormalCategory C] [IsBoundedAboveNormalCategory D] :
    e.functor.obj (topObj C) = topObj D :=
  (topObj_eq_of_forall_subLE fun d ↦ by
    rw [← e.functor_obj_inv d]
    exact e.isInclusionPreserving_functor.map_subLE (subLE_topObj (e.inverse.obj d))).symm

/-- A normal category isomorphism between bounded-above normal categories preserves the identity
cone `(1 : Cone C)`. -/
theorem NormalCatIso.mapCone_one (e : NormalCatIso C D)
    [IsBoundedAboveNormalCategory C] [IsBoundedAboveNormalCategory D] :
    e.mapCone (1 : Cone C) = (1 : Cone D) :=
  (e.coneMulEquiv_apply (1 : Cone C)).symm.trans e.coneMulEquiv.map_one

end NormalCatIsoTransfer

section Witnesses

/-- Positive `[Nontrivial]` witness: `NonemptySubCat X` is a bounded-above normal category for any
nonempty type `X`. -/
instance instIsBoundedAboveNormalCategoryNonemptySubCat (X : Type u) [Nonempty X] :
    IsBoundedAboveNormalCategory (NonemptySubCat X) where
  exists_top := ⟨⟨Set.univ, Set.univ_nonempty⟩, fun _ _ _ ↦ Set.mem_univ _⟩

/-- The largest object of `NonemptySubCat X` has underlying set `Set.univ`. -/
@[simp]
theorem topObj_nonemptySubCat (X : Type u) [Nonempty X] :
    (topObj (NonemptySubCat X)).val = Set.univ := by
  have h : topObj (NonemptySubCat X) = (⟨Set.univ, Set.univ_nonempty⟩ : NonemptySubCat X) :=
    topObj_eq_of_forall_subLE fun _ _ _ ↦ Set.mem_univ _
  exact congrArg Subtype.val h

/-- Negative `[Nontrivial]` witness: `Codiscrete Bool` is a normal category (with nontrivial cone
semigroup) that is not bounded above. -/
theorem not_isBoundedAboveNormalCategory_codiscrete_bool :
    ¬ IsBoundedAboveNormalCategory (Codiscrete Bool) := by
  rintro ⟨⟨d, hd⟩⟩
  exact Bool.noConfusion (congrArg Codiscrete.as
    ((hd (Codiscrete.mk true)).trans (hd (Codiscrete.mk false)).symm))

end Witnesses

end BoundedAboveNormalCategory

end Semigroup
