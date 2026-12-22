module

public import PaperLib.Topology.Algebra.Group.RaikovCompletion
public import PaperLib.Topology.ContinuousMap.PointwiseConvergence
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.RepresentationTheory.Compact.PeterWeyl

/-!
# Pointwise Character Groups and Comfort–Ross Duality

For a topological group $G$, the **pointwise character group** $G^\dagger$ is the subgroup of
continuous homomorphisms $G \to \mathbb{T}$ endowed with the topology of pointwise convergence
inherited from $C_p(G, \mathbb{T}) \subseteq \mathbb{T}^G$. The Comfort–Ross duality theorem (1964)
establishes that a Hausdorff abelian topological group $G$ is precompact if and only if the
canonical evaluation map $G \to (G^\dagger)^\dagger$ is a topological group isomorphism.

## Main declarations

* `TopologicalGroup.PointwiseCharacterGroup`, `TopologicalGroup.evalCharacterHom`,
  `TopologicalGroup.instIsPrecompactPointwiseCharacterGroup`,
  `TopologicalGroup.PointwiseCharacterGroup.toContinuousMonoidHom`,
  `TopologicalGroup.PointwiseCharacterGroup.ofContinuousMonoidHom`,
  `TopologicalGroup.PointwiseCharacterGroup.precomp`,
  `TopologicalGroup.PointwiseCharacterGroup.congr` (and additive counterparts in
  `TopologicalAddGroup`).
* `TopologicalAddGroup.unitAddCircleEquivAdditiveCircle`,
  `TopologicalAddGroup.pointwiseAddCharacterGroupEquiv`: canonical topological additive group
  isomorphism $\mathbb{R} / \mathbb{Z} \simeqₜ+ \mathrm{Additive}(\mathbb{T})$ and induced
  transport between additive and multiplicative pointwise character groups.
* `TopologicalGroup.exists_character_apply_ne_of_compactSpace`,
  `TopologicalGroup.exists_character_apply_ne_of_isPrecompact`,
  `TopologicalGroup.isEmbedding_evalCharacterHom_of_isPrecompact`: Peter–Weyl character separation
  for compact and precompact Hausdorff abelian groups and the embedding property of canonical
  evaluation.
* `TopologicalGroup.exists_monomial_eq_of_isClosed_subgroup_fin_circle`: every continuous character
  on a closed subgroup of $\mathbb{T}^n$ is the restriction of a monomial character
  $z \mapsto \prod_i z_i^{k_i}$.
* `TopologicalGroup.surjective_evalCharacterHom`, `TopologicalGroup.comfortRossEquiv`,
  `TopologicalGroup.isPrecompact_iff_isEmbedding_evalCharacterHom`,
  `TopologicalGroup.isPrecompact_iff_isHomeomorph_evalCharacterHom`: surjectivity of canonical
  evaluation and the Comfort–Ross duality theorem, with additive counterparts
  `TopologicalAddGroup.surjective_evalAddCharacterHom`, `TopologicalAddGroup.comfortRossAddEquiv`,
  `TopologicalAddGroup.exists_addCharacter_apply_ne_of_isPrecompact`,
  `TopologicalAddGroup.isEmbedding_evalAddCharacterHom_of_isPrecompact`,
  `TopologicalAddGroup.isPrecompact_iff_isEmbedding_evalAddCharacterHom`, and
  `TopologicalAddGroup.isPrecompact_iff_isHomeomorph_evalAddCharacterHom`.
* Concrete positive and negative witnesses on `Circle`, `UnitAddCircle`, `ZMod 2`, `ℝ`, and
  `Multiplicative ℤ`.
-/

@[expose] public section

noncomputable section

open Filter Function Set Topology
open scoped InnerProductSpace Real

/-! ### Pointwise Character Groups, Permanence, and Functoriality -/

namespace TopologicalGroup

/-- The **pointwise character group** $G^\dagger$ of a topological group $G$: the subgroup of
continuous homomorphisms $G \to \mathbb{T}$ equipped with the topology of pointwise convergence. -/
abbrev PointwiseCharacterGroup (G : Type*) [Group G] [TopologicalSpace G] :=
  PointwiseContinuousMap.homSubgroup G Circle

namespace PointwiseCharacterGroup

variable {G H K : Type*} [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H] [Group K] [TopologicalSpace K]

/-- Reinterpret a pointwise character as a bundled `ContinuousMonoidHom G Circle`. -/
def toContinuousMonoidHom (χ : PointwiseCharacterGroup G) : G →ₜ* Circle where
  toFun := χ.val
  map_one' := χ.property.1
  map_mul' := χ.property.2
  continuous_toFun := χ.val.continuous

@[simp, grind =]
theorem toContinuousMonoidHom_apply (χ : PointwiseCharacterGroup G) (g : G) :
    toContinuousMonoidHom χ g = χ.val g := rfl

/-- Bundle a `ContinuousMonoidHom G Circle` as an element of `PointwiseCharacterGroup G`. -/
def ofContinuousMonoidHom (χ : G →ₜ* Circle) : PointwiseCharacterGroup G :=
  ⟨PointwiseContinuousMap.ofContinuousMap χ.toContinuousMap, ⟨map_one χ, map_mul χ⟩⟩

@[simp, grind =]
theorem ofContinuousMonoidHom_apply (χ : G →ₜ* Circle) (g : G) :
    (ofContinuousMonoidHom χ).val g = χ g := rfl

@[simp]
theorem ofContinuousMonoidHom_toContinuousMonoidHom (χ : PointwiseCharacterGroup G) :
    ofContinuousMonoidHom (toContinuousMonoidHom χ) = χ :=
  Subtype.ext (PointwiseContinuousMap.ext fun _ ↦ rfl)

@[simp]
theorem toContinuousMonoidHom_ofContinuousMonoidHom (χ : G →ₜ* Circle) :
    toContinuousMonoidHom (ofContinuousMonoidHom χ) = χ :=
  ContinuousMonoidHom.ext fun _ ↦ rfl

/-- Contravariant functorial action of `f : G →ₜ* H` on pointwise character groups. -/
def precomp (f : G →ₜ* H) : PointwiseCharacterGroup H →ₜ* PointwiseCharacterGroup G where
  toFun χ :=
    ⟨PointwiseContinuousMap.precompHom f.toContinuousMap χ.val,
      ⟨by simp [χ.property.1], fun x y ↦ by simp [map_mul, χ.property.2]⟩⟩
  map_one' := Subtype.ext (PointwiseContinuousMap.ext fun _ ↦ rfl)
  map_mul' _ _ := Subtype.ext (PointwiseContinuousMap.ext fun _ ↦ rfl)
  continuous_toFun :=
    ((PointwiseContinuousMap.precompHom f.toContinuousMap).continuous_toFun.comp
      continuous_subtypeVal).subtype_mk _

@[simp, grind =]
theorem precomp_apply (f : G →ₜ* H) (χ : PointwiseCharacterGroup H) (g : G) :
    (precomp f χ).val g = χ.val (f g) := rfl

@[simp]
theorem precomp_id :
    precomp (ContinuousMonoidHom.id G) = ContinuousMonoidHom.id (PointwiseCharacterGroup G) := by
  ext _ _; rfl

@[simp]
theorem precomp_comp (g : H →ₜ* K) (f : G →ₜ* H) :
    precomp (g.comp f) = (precomp f).comp (precomp g) := by
  ext _ _; rfl

/-- Functorial isomorphism `PointwiseCharacterGroup G ≃ₜ* PointwiseCharacterGroup H` induced by
`e : G ≃ₜ* H` via precomposition with `e.symm`. -/
def congr (e : G ≃ₜ* H) : PointwiseCharacterGroup G ≃ₜ* PointwiseCharacterGroup H :=
  PointwiseContinuousMap.homSubgroupCongrLeft e

@[simp, grind =]
theorem congr_apply (e : G ≃ₜ* H) (χ : PointwiseCharacterGroup G) (h : H) :
    (congr e χ).val h = χ.val (e.symm h) := rfl

@[simp, grind =]
theorem congr_symm_apply (e : G ≃ₜ* H) (χ : PointwiseCharacterGroup H) (g : G) :
    ((congr e).symm χ).val g = χ.val (e g) := rfl

@[simp]
theorem congr_refl :
    congr (ContinuousMulEquiv.refl G) = ContinuousMulEquiv.refl (PointwiseCharacterGroup G) := by
  ext _ _; rfl

@[simp]
theorem congr_trans (e₁ : G ≃ₜ* H) (e₂ : H ≃ₜ* K) :
    congr (e₁.trans e₂) = (congr e₁).trans (congr e₂) := by
  ext _ _; rfl

end PointwiseCharacterGroup

/-- Every pointwise character group $G^\dagger$ is precompact, as a topological subgroup of the
compact product group $G \to \mathbb{T}$. -/
instance instIsPrecompactPointwiseCharacterGroup (G : Type*) [Group G] [TopologicalSpace G] :
    IsPrecompact (PointwiseCharacterGroup G) :=
  IsPrecompact.of_isInducing
    ({ toFun := fun (χ : PointwiseCharacterGroup G) g ↦ χ.val g
       map_one' := rfl
       map_mul' := fun _ _ ↦ rfl } : PointwiseCharacterGroup G →* (G → Circle))
    (PointwiseContinuousMap.isInducing_coeFn.comp IsInducing.subtypeVal)
    (IsPrecompact.of_compactSpace (G → Circle))

variable (G : Type*) [Group G] [TopologicalSpace G] in
/-- The canonical evaluation homomorphism $G \toₜ* (G^\dagger)^\dagger$ sending $g \in G$ to
point evaluation $\chi \mapsto \chi(g)$. -/
def evalCharacterHom : G →ₜ* PointwiseCharacterGroup (PointwiseCharacterGroup G) where
  toFun g :=
    ⟨PointwiseContinuousMap.ofContinuousMap
        ⟨fun χ ↦ χ.val g,
          (PointwiseContinuousMap.continuous_eval_const g).comp continuous_subtypeVal⟩,
      ⟨rfl, fun _ _ ↦ rfl⟩⟩
  map_one' := Subtype.ext (PointwiseContinuousMap.ext fun χ ↦ χ.property.1)
  map_mul' g₁ g₂ := Subtype.ext (PointwiseContinuousMap.ext fun χ ↦ χ.property.2 g₁ g₂)
  continuous_toFun :=
    (PointwiseContinuousMap.continuous_iff_forall_eval.mpr fun χ ↦ χ.val.continuous).subtype_mk _

@[simp, grind =]
theorem evalCharacterHom_apply {G : Type*} [Group G] [TopologicalSpace G]
    (g : G) (χ : PointwiseCharacterGroup G) :
    (evalCharacterHom G g).val χ = χ.val g := rfl

end TopologicalGroup

/-! ### Additive Pointwise Character Groups and Circle Transport -/

namespace TopologicalAddGroup

/-- The **additive pointwise character group** $A^\dagger$ of a topological additive group $A$: the
additive subgroup of continuous homomorphisms $A \to \mathbb{R}/\mathbb{Z}$ with the topology of
pointwise convergence. -/
abbrev PointwiseAddCharacterGroup (A : Type*) [AddGroup A] [TopologicalSpace A] :=
  PointwiseContinuousMap.addHomSubgroup A (AddCircle (1 : ℝ))

namespace PointwiseAddCharacterGroup

variable {A B C : Type*} [AddGroup A] [TopologicalSpace A]
  [AddGroup B] [TopologicalSpace B] [AddGroup C] [TopologicalSpace C]

/-- Reinterpret an additive pointwise character as a bundled `ContinuousAddMonoidHom`. -/
def toContinuousAddMonoidHom (χ : PointwiseAddCharacterGroup A) : A →ₜ+ AddCircle (1 : ℝ) where
  toFun := χ.val
  map_zero' := χ.property.1
  map_add' := χ.property.2
  continuous_toFun := χ.val.continuous

@[simp, grind =]
theorem toContinuousAddMonoidHom_apply (χ : PointwiseAddCharacterGroup A) (a : A) :
    toContinuousAddMonoidHom χ a = χ.val a := rfl

/-- Bundle a `ContinuousAddMonoidHom A (AddCircle 1)` as a `PointwiseAddCharacterGroup A`. -/
def ofContinuousAddMonoidHom (χ : A →ₜ+ AddCircle (1 : ℝ)) : PointwiseAddCharacterGroup A :=
  ⟨PointwiseContinuousMap.ofContinuousMap χ.toContinuousMap, ⟨map_zero χ, map_add χ⟩⟩

@[simp, grind =]
theorem ofContinuousAddMonoidHom_apply (χ : A →ₜ+ AddCircle (1 : ℝ)) (a : A) :
    (ofContinuousAddMonoidHom χ).val a = χ a := rfl

@[simp]
theorem ofContinuousAddMonoidHom_toContinuousAddMonoidHom (χ : PointwiseAddCharacterGroup A) :
    ofContinuousAddMonoidHom (toContinuousAddMonoidHom χ) = χ :=
  Subtype.ext (PointwiseContinuousMap.ext fun _ ↦ rfl)

@[simp]
theorem toContinuousAddMonoidHom_ofContinuousAddMonoidHom (χ : A →ₜ+ AddCircle (1 : ℝ)) :
    toContinuousAddMonoidHom (ofContinuousAddMonoidHom χ) = χ :=
  ContinuousAddMonoidHom.ext fun _ ↦ rfl

/-- Contravariant functorial action of `f : A →ₜ+ B` on additive pointwise character groups. -/
def precomp (f : A →ₜ+ B) : PointwiseAddCharacterGroup B →ₜ+ PointwiseAddCharacterGroup A where
  toFun χ :=
    ⟨PointwiseContinuousMap.precompAddHom f.toContinuousMap χ.val,
      ⟨by simp [χ.property.1], fun x y ↦ by simp [map_add, χ.property.2]⟩⟩
  map_zero' := Subtype.ext (PointwiseContinuousMap.ext fun _ ↦ rfl)
  map_add' _ _ := Subtype.ext (PointwiseContinuousMap.ext fun _ ↦ rfl)
  continuous_toFun :=
    ((PointwiseContinuousMap.precompAddHom f.toContinuousMap).continuous_toFun.comp
      continuous_subtypeVal).subtype_mk _

@[simp, grind =]
theorem precomp_apply (f : A →ₜ+ B) (χ : PointwiseAddCharacterGroup B) (a : A) :
    (precomp f χ).val a = χ.val (f a) := rfl

@[simp]
theorem precomp_id :
    precomp (ContinuousAddMonoidHom.id A) =
      ContinuousAddMonoidHom.id (PointwiseAddCharacterGroup A) := by
  ext _ _; rfl

@[simp]
theorem precomp_comp (g : B →ₜ+ C) (f : A →ₜ+ B) :
    precomp (g.comp f) = (precomp f).comp (precomp g) := by
  ext _ _; rfl

/-- Functorial isomorphism `PointwiseAddCharacterGroup A ≃ₜ+ PointwiseAddCharacterGroup B`
induced by `e : A ≃ₜ+ B`. -/
def congr (e : A ≃ₜ+ B) : PointwiseAddCharacterGroup A ≃ₜ+ PointwiseAddCharacterGroup B :=
  PointwiseContinuousMap.addHomSubgroupCongrLeft e

@[simp, grind =]
theorem congr_apply (e : A ≃ₜ+ B) (χ : PointwiseAddCharacterGroup A) (b : B) :
    (congr e χ).val b = χ.val (e.symm b) := rfl

@[simp, grind =]
theorem congr_symm_apply (e : A ≃ₜ+ B) (χ : PointwiseAddCharacterGroup B) (a : A) :
    ((congr e).symm χ).val a = χ.val (e a) := rfl

@[simp]
theorem congr_refl :
    congr (ContinuousAddEquiv.refl A) =
      ContinuousAddEquiv.refl (PointwiseAddCharacterGroup A) := by
  ext _ _; rfl

@[simp]
theorem congr_trans (e₁ : A ≃ₜ+ B) (e₂ : B ≃ₜ+ C) :
    congr (e₁.trans e₂) = (congr e₁).trans (congr e₂) := by
  ext _ _; rfl

end PointwiseAddCharacterGroup

/-- Every additive pointwise character group $A^\dagger$ is precompact, as a topological subgroup
of the compact product group $A \to \mathbb{R}/\mathbb{Z}$. -/
instance instIsPrecompactPointwiseAddCharacterGroup (A : Type*) [AddGroup A] [TopologicalSpace A] :
    IsPrecompact (PointwiseAddCharacterGroup A) :=
  IsPrecompact.of_isInducing
    ({ toFun := fun (χ : PointwiseAddCharacterGroup A) a ↦ χ.val a
       map_zero' := rfl
       map_add' := fun _ _ ↦ rfl } : PointwiseAddCharacterGroup A →+ (A → AddCircle (1 : ℝ)))
    (PointwiseContinuousMap.isInducing_coeFn.comp IsInducing.subtypeVal)
    (IsPrecompact.of_compactSpace (A → AddCircle (1 : ℝ)))

variable (A : Type*) [AddGroup A] [TopologicalSpace A] in
/-- The canonical additive evaluation homomorphism $A \toₜ+ (A^\dagger)^\dagger$ sending $a \in A$
to point evaluation $\chi \mapsto \chi(a)$. -/
def evalAddCharacterHom : A →ₜ+ PointwiseAddCharacterGroup (PointwiseAddCharacterGroup A) where
  toFun a :=
    ⟨PointwiseContinuousMap.ofContinuousMap
        ⟨fun χ ↦ χ.val a,
          (PointwiseContinuousMap.continuous_eval_const a).comp continuous_subtypeVal⟩,
      ⟨rfl, fun _ _ ↦ rfl⟩⟩
  map_zero' := Subtype.ext (PointwiseContinuousMap.ext fun χ ↦ χ.property.1)
  map_add' a₁ a₂ := Subtype.ext (PointwiseContinuousMap.ext fun χ ↦ χ.property.2 a₁ a₂)
  continuous_toFun :=
    (PointwiseContinuousMap.continuous_iff_forall_eval.mpr fun χ ↦ χ.val.continuous).subtype_mk _

@[simp, grind =]
theorem evalAddCharacterHom_apply {A : Type*} [AddGroup A] [TopologicalSpace A]
    (a : A) (χ : PointwiseAddCharacterGroup A) :
    (evalAddCharacterHom A a).val χ = χ.val a := rfl

/-- Canonical topological additive group isomorphism $\mathbb{R}/\mathbb{Z} \simeqₜ+
\mathrm{Additive}(\mathbb{T})$ induced by $x \mapsto e^{2\pi i x}$. -/
def unitAddCircleEquivAdditiveCircle : AddCircle (1 : ℝ) ≃ₜ+ Additive Circle where
  toFun x := Additive.ofMul (AddCircle.homeomorphCircle one_ne_zero x)
  invFun z := (AddCircle.homeomorphCircle one_ne_zero).symm (Additive.toMul z)
  left_inv x := (AddCircle.homeomorphCircle one_ne_zero).symm_apply_apply x
  right_inv z := (AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply (Additive.toMul z)
  map_add' x y := by
    change Additive.ofMul (AddCircle.homeomorphCircle one_ne_zero (x + y)) =
      Additive.ofMul (AddCircle.homeomorphCircle one_ne_zero x *
        AddCircle.homeomorphCircle one_ne_zero y)
    simp only [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add]
  continuous_toFun := (AddCircle.homeomorphCircle one_ne_zero).continuous
  continuous_invFun := (AddCircle.homeomorphCircle one_ne_zero).symm.continuous

@[simp, grind =]
theorem unitAddCircleEquivAdditiveCircle_apply (x : AddCircle (1 : ℝ)) :
    Additive.toMul (unitAddCircleEquivAdditiveCircle x) = AddCircle.toCircle x :=
  AddCircle.homeomorphCircle_apply one_ne_zero x

@[simp, grind =]
theorem unitAddCircleEquivAdditiveCircle_symm_apply (z : Additive Circle) :
    unitAddCircleEquivAdditiveCircle.symm z =
      (AddCircle.homeomorphCircle one_ne_zero).symm (Additive.toMul z) := rfl

variable (A : Type*) [AddGroup A] [TopologicalSpace A] in
/-- Canonical topological additive group isomorphism between `PointwiseAddCharacterGroup A` and
`Additive (TopologicalGroup.PointwiseCharacterGroup (Multiplicative A))`. -/
def pointwiseAddCharacterGroupEquiv :
    PointwiseAddCharacterGroup A ≃ₜ+
      Additive (TopologicalGroup.PointwiseCharacterGroup (Multiplicative A)) where
  toFun χ := Additive.ofMul
    ⟨PointwiseContinuousMap.ofContinuousMap
        ⟨fun x ↦ Additive.toMul (unitAddCircleEquivAdditiveCircle (χ.val (Multiplicative.toAdd x))),
          (AddCircle.homeomorphCircle one_ne_zero).continuous.comp
            (χ.val.continuous.comp continuous_toAdd)⟩,
      ⟨by
        change Additive.toMul (unitAddCircleEquivAdditiveCircle (χ.val 0)) = 1
        rw [χ.property.1, unitAddCircleEquivAdditiveCircle_apply, AddCircle.toCircle_zero],
      fun x y ↦ by
        change Additive.toMul (unitAddCircleEquivAdditiveCircle
            (χ.val (Multiplicative.toAdd x + Multiplicative.toAdd y))) =
          Additive.toMul (unitAddCircleEquivAdditiveCircle (χ.val (Multiplicative.toAdd x))) *
            Additive.toMul (unitAddCircleEquivAdditiveCircle (χ.val (Multiplicative.toAdd y)))
        rw [χ.property.2, unitAddCircleEquivAdditiveCircle_apply,
            unitAddCircleEquivAdditiveCircle_apply,
          unitAddCircleEquivAdditiveCircle_apply, AddCircle.toCircle_add]⟩⟩
  invFun ψ :=
    ⟨PointwiseContinuousMap.ofContinuousMap
        ⟨fun a ↦ unitAddCircleEquivAdditiveCircle.symm
            (Additive.ofMul ((Additive.toMul ψ).val (Multiplicative.ofAdd a))),
          (AddCircle.homeomorphCircle one_ne_zero).symm.continuous.comp
            ((Additive.toMul ψ).val.continuous.comp continuous_ofAdd)⟩,
      ⟨by
        change unitAddCircleEquivAdditiveCircle.symm (Additive.ofMul ((Additive.toMul ψ).val 1)) = 0
        rw [(Additive.toMul ψ).property.1]
        exact map_zero unitAddCircleEquivAdditiveCircle.symm,
      fun a b ↦ by
        change unitAddCircleEquivAdditiveCircle.symm
          (Additive.ofMul ((Additive.toMul ψ).val
            (Multiplicative.ofAdd a * Multiplicative.ofAdd b))) = _
        rw [(Additive.toMul ψ).property.2]
        exact map_add unitAddCircleEquivAdditiveCircle.symm _ _⟩⟩
  left_inv χ := Subtype.ext <| PointwiseContinuousMap.ext fun a ↦
    unitAddCircleEquivAdditiveCircle.symm_apply_apply (χ.val a)
  right_inv ψ := Additive.toMul.injective <| Subtype.ext <| PointwiseContinuousMap.ext fun x ↦ by
    change Additive.toMul (unitAddCircleEquivAdditiveCircle
      (unitAddCircleEquivAdditiveCircle.symm (Additive.ofMul ((Additive.toMul ψ).val x)))) = _
    rw [unitAddCircleEquivAdditiveCircle.apply_symm_apply]; rfl
  map_add' χ₁ χ₂ := Additive.toMul.injective <| Subtype.ext <| PointwiseContinuousMap.ext fun x ↦ by
    change Additive.toMul (unitAddCircleEquivAdditiveCircle
      (χ₁.val (Multiplicative.toAdd x) + χ₂.val (Multiplicative.toAdd x))) = _
    rw [map_add]; rfl
  continuous_toFun := continuous_ofMul.comp <|
    (PointwiseContinuousMap.continuous_iff_forall_eval.mpr fun x ↦
      (AddCircle.homeomorphCircle one_ne_zero).continuous.comp
        ((PointwiseContinuousMap.continuous_eval_const (Multiplicative.toAdd x)).comp
          continuous_subtypeVal)).subtype_mk _
  continuous_invFun :=
    (PointwiseContinuousMap.continuous_iff_forall_eval.mpr fun a ↦
      (AddCircle.homeomorphCircle one_ne_zero).symm.continuous.comp
        ((PointwiseContinuousMap.continuous_eval_const (Multiplicative.ofAdd a)).comp
          (continuous_subtypeVal.comp continuous_toMul))).subtype_mk _

@[simp, grind =]
theorem pointwiseAddCharacterGroupEquiv_apply {A : Type*} [AddGroup A] [TopologicalSpace A]
    (χ : PointwiseAddCharacterGroup A) (x : Multiplicative A) :
    (Additive.toMul (pointwiseAddCharacterGroupEquiv A χ)).val x =
      AddCircle.toCircle (χ.val (Multiplicative.toAdd x)) :=
  AddCircle.homeomorphCircle_apply one_ne_zero (χ.val (Multiplicative.toAdd x))

@[simp, grind =]
theorem pointwiseAddCharacterGroupEquiv_symm_apply {A : Type*} [AddGroup A] [TopologicalSpace A]
    (ψ : Additive (TopologicalGroup.PointwiseCharacterGroup (Multiplicative A))) (a : A) :
    ((pointwiseAddCharacterGroupEquiv A).symm ψ).val a =
      unitAddCircleEquivAdditiveCircle.symm
        (Additive.ofMul ((Additive.toMul ψ).val (Multiplicative.ofAdd a))) := rfl

end TopologicalAddGroup

/-! ### Peter–Weyl Character Separation for Compact and Precompact Abelian Groups -/

namespace TopologicalGroup

private lemma exists_irrepModel_apply_ne {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [T1Space K] {g₀ : K} (hg₀ : g₀ ≠ 1) :
    ∃ i : TauCeti.IrrepClass ℂ K, i.model.rep g₀ ≠ 1 := by
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  obtain ⟨u, hu1, hug₀, -⟩ := exists_continuous_zero_one_of_isClosed (X := K)
    isClosed_singleton isClosed_singleton (Set.disjoint_singleton.2 hg₀.symm)
  let f : C(K, ℂ) := ⟨fun k ↦ ((u k : ℝ) : ℂ), Complex.continuous_ofReal.comp u.continuous⟩
  let f' : C(K, ℂ) := ⟨fun k ↦ f (g₀ * k), f.continuous.comp (continuous_const.mul continuous_id)⟩
  have hff'_ne : f ≠ f' := fun h ↦ by
    have h1 : f 1 = f' 1 := congrFun (congrArg DFunLike.coe h) 1
    have hf1 : f 1 = 0 := by simp [f, hu1 rfl]
    have hf'1 : f' 1 = 1 := by simp [f', f, hug₀ rfl]
    rw [hf1, hf'1] at h1; exact zero_ne_one h1
  let F := ContinuousMap.toLp 2 (TauCeti.haarProb K) ℂ f
  let F' := ContinuousMap.toLp 2 (TauCeti.haarProb K) ℂ f'
  have hFF'_ne : F ≠ F' := fun h ↦ hff'_ne <| ContinuousMap.ext <| congrFun <|
    (f.continuous.ae_eq_iff_eq (TauCeti.haarProb K) f'.continuous).mp <| by
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (TauCeti.haarProb K) f,
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (TauCeti.haarProb K) f'] with k hk hk'
      rw [← hk, ← hk']; change (F : K → ℂ) k = (F' : K → ℂ) k; rw [h]
  by_contra hall
  push Not at hall
  apply hFF'_ne
  apply (TauCeti.stdPeterWeylBasis ℂ K).repr.injective
  ext z
  rw [TauCeti.stdPeterWeylBasis_repr_apply, TauCeti.stdPeterWeylBasis_repr_apply,
    TauCeti.peterWeylCoeff_def, TauCeti.peterWeylCoeff_def]
  let w : K → ℂ := fun k ↦ (starRingEnd ℂ)
    ((Real.sqrt z.1.model.dim : ℂ) *
      ContRepresentation.matrixCoeff z.1.model.rep z.1.model.continuous_rep
        (z.1.model.basis z.2.1) (z.1.model.basis z.2.2) k)
  have h1 : ∫ k : K, w k * F k ∂TauCeti.haarProb K = ∫ k : K, w k * f k ∂TauCeti.haarProb K :=
    MeasureTheory.integral_congr_ae <| by
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (TauCeti.haarProb K) f]
        with k hk; rw [hk]
  have h2 : ∫ k : K, w k * F' k ∂TauCeti.haarProb K =
      ∫ k : K, w k * f (g₀ * k) ∂TauCeti.haarProb K :=
    MeasureTheory.integral_congr_ae <| by
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (TauCeti.haarProb K) f']
        with k hk; rw [hk]; rfl
  change ∫ k : K, w k * F k ∂TauCeti.haarProb K = ∫ k : K, w k * F' k ∂TauCeti.haarProb K
  rw [h1, h2, ← MeasureTheory.integral_mul_left_eq_self
    (fun k : K ↦ w k * f (g₀ * k)) (μ := TauCeti.haarProb K) g₀⁻¹]
  congr 1; funext k
  have hrep_inv : z.1.model.rep (g₀⁻¹ * k) = z.1.model.rep k := by
    have hmul : z.1.model.rep g₀ * z.1.model.rep g₀⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel, map_one]
    have hinv : z.1.model.rep g₀⁻¹ = 1 := by rw [hall z.1, one_mul] at hmul; exact hmul
    rw [map_mul, hinv, one_mul]
  simp only [w, ContRepresentation.matrixCoeff_apply, hrep_inv, mul_inv_cancel_left]

/-- **Character separation for compact Hausdorff abelian groups** (via Peter–Weyl and Schur's
lemma): distinct elements of a compact $T_1$ abelian topological group are separated by a
continuous circle-valued character. -/
theorem exists_character_apply_ne_of_compactSpace {K : Type*} [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [T1Space K] {x y : K} (hxy : x ≠ y) :
    ∃ χ : K →ₜ* Circle, χ x ≠ χ y := by
  have hg₀ : y * x⁻¹ ≠ 1 := fun h ↦ hxy (mul_inv_eq_one.mp h).symm
  obtain ⟨i, hi⟩ := exists_irrepModel_apply_ne hg₀
  set m := i.model
  have hrep_ne : m.rep x ≠ m.rep y := fun hcon ↦ hi <| by
    rw [map_mul, ← hcon, ← map_mul, mul_inv_cancel, map_one]
  let e₀ : EuclideanSpace ℂ (Fin m.dim) := m.basis ⟨0, m.dim_pos⟩
  have he₀_norm : ‖e₀‖ = 1 := m.basis.orthonormal.1 ⟨0, m.dim_pos⟩
  let c : K → ℂ := fun k ↦ ⟪e₀, m.rep k e₀⟫_ℂ
  have hscalar : ∀ k : K, m.rep k = c k • ContinuousLinearMap.id ℂ _ := fun k ↦ by
    let T : ContIntertwiningMap m.rep m.rep :=
      { toContinuousLinearMap := m.rep k
        isIntertwining' := fun h ↦ ContinuousLinearMap.ext fun z ↦ by
          change m.rep k (m.rep h z) = m.rep h (m.rep k z)
          rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
            mul_comm k h, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] }
    obtain ⟨c₀, hc₀⟩ := m.rep.exists_eq_smul_one_of_isIrreducible m.isIrreducible T
    have hT : m.rep k = c₀ • ContinuousLinearMap.id ℂ _ := ContinuousLinearMap.ext fun z ↦ by
      have hz := congrArg (fun (φ : ContIntertwiningMap m.rep m.rep) ↦ φ z) hc₀
      change T z = (c₀ • ContinuousLinearMap.id ℂ _) z
      simpa [smul_apply, one_apply_eq_self] using hz
    have hck : c k = c₀ := by simp [c, hT, inner_smul_right, he₀_norm]
    rwa [hck]
  have hnorm : ∀ k : K, ‖c k‖ = 1 := fun k ↦ by
    have h1 : ‖m.rep k e₀‖ = 1 := by rw [m.isUnitary.norm_map, he₀_norm]
    rwa [hscalar k, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      norm_smul, he₀_norm, mul_one] at h1
  let χ : K →ₜ* Circle :=
    { toFun := fun k ↦ ⟨c k, mem_sphere_zero_iff_norm.mpr (hnorm k)⟩
      map_one' := Circle.ext <| by simp [c, he₀_norm]
      map_mul' := fun k₁ k₂ ↦ Circle.ext <| by
        change ⟪e₀, m.rep (k₁ * k₂) e₀⟫_ℂ = c k₁ * c k₂
        rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          hscalar k₂, hscalar k₁]
        simp [inner_smul_right, he₀_norm, mul_comm]
      continuous_toFun := Continuous.subtype_mk
        (continuous_const.inner ((ContinuousLinearMap.apply ℂ _ e₀).continuous.comp
          m.continuous_rep)) _ }
  refine ⟨χ, fun hχ ↦ hrep_ne ?_⟩
  have hceq : c x = c y := congrArg Subtype.val hχ
  rw [hscalar x, hscalar y, hceq]

/-- **Character separation for precompact Hausdorff abelian groups**: distinct elements are
separated by a continuous circle-valued character, obtained by extending to the compact Raïkov
completion. -/
theorem exists_character_apply_ne_of_isPrecompact {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [IsPrecompact G] {x y : G} (hxy : x ≠ y) :
    ∃ χ : G →ₜ* Circle, χ x ≠ χ y := by
  obtain ⟨χ, hχ⟩ := exists_character_apply_ne_of_compactSpace
    (fun h ↦ hxy (RaikovCompletion.coeHom_injective G h))
  exact ⟨χ.comp (RaikovCompletion.coeHom G), hχ⟩

/-- For a precompact Hausdorff abelian topological group $G$, the canonical evaluation homomorphism
`evalCharacterHom G : G →ₜ* (G†)†` is a topological embedding. -/
theorem isEmbedding_evalCharacterHom_of_isPrecompact (G : Type*) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [IsPrecompact G] :
    IsEmbedding (evalCharacterHom G) := by
  let K := RaikovCompletion G
  let evalPiK : K → (PointwiseCharacterGroup K → Circle) := fun k χ ↦ χ.val k
  have hevalPiK_emb : IsEmbedding evalPiK :=
    ((continuous_pi fun χ ↦ χ.val.continuous).isClosedEmbedding fun k₁ k₂ h ↦ by
      by_contra hne
      obtain ⟨χ, hχ⟩ := exists_character_apply_ne_of_compactSpace hne
      exact hχ (congrFun h (PointwiseCharacterGroup.ofContinuousMonoidHom χ))).isEmbedding
  let res : PointwiseCharacterGroup K → PointwiseCharacterGroup G :=
    PointwiseCharacterGroup.precomp (RaikovCompletion.coeHom G)
  have hres_bij : Bijective res :=
    ⟨fun χ₁ χ₂ h ↦ Subtype.ext <| PointwiseContinuousMap.ext <| congrFun <|
        RaikovCompletion.ext χ₁.val.continuous χ₂.val.continuous fun g ↦
          DFunLike.congr_fun (congrArg Subtype.val h) g,
     fun χ ↦ ⟨PointwiseCharacterGroup.ofContinuousMonoidHom
        (RaikovCompletion.extend (PointwiseCharacterGroup.toContinuousMonoidHom χ)),
        Subtype.ext <| PointwiseContinuousMap.ext fun g ↦
          RaikovCompletion.extend_coeHom (PointwiseCharacterGroup.toContinuousMonoidHom χ) g⟩⟩
  let eRes : PointwiseCharacterGroup K ≃ PointwiseCharacterGroup G := Equiv.ofBijective res hres_bij
  let hPi := Homeomorph.piCongrLeft (Y := fun _ ↦ Circle) eRes
  let evalPiG : G → (PointwiseCharacterGroup G → Circle) := fun g χ ↦ χ.val g
  have hcomp_eq : evalPiG = hPi ∘ evalPiK ∘ RaikovCompletion.coeHom G := by
    funext g χ
    change χ.val g = (hPi (evalPiK (RaikovCompletion.coeHom G g))) χ
    have hspec : eRes (eRes.symm χ) = χ := eRes.apply_symm_apply χ
    have hval := Homeomorph.piCongrLeft_apply_apply (Y := fun _ ↦ Circle) eRes
      (evalPiK (RaikovCompletion.coeHom G g)) (eRes.symm χ)
    rw [hspec] at hval; rw [hval]
    change χ.val g = (res (eRes.symm χ)).val g
    rw [show res (eRes.symm χ) = eRes (eRes.symm χ) from rfl, hspec]
  have hevalPiG_emb : IsEmbedding evalPiG :=
    hcomp_eq ▸ hPi.isEmbedding.comp (hevalPiK_emb.comp (RaikovCompletion.isEmbedding_coeHom G))
  let ι : PointwiseCharacterGroup (PointwiseCharacterGroup G) →
      (PointwiseCharacterGroup G → Circle) := fun Φ χ ↦ Φ.val χ
  have hι_cont : Continuous ι :=
    PointwiseContinuousMap.continuous_coeFn.comp continuous_subtypeVal
  have hfac : ι ∘ evalCharacterHom G = evalPiG := rfl
  refine ⟨IsInducing.of_comp (map_continuous (evalCharacterHom G)) hι_cont
    (hfac.symm ▸ hevalPiG_emb.isInducing), (hfac.symm ▸ hevalPiG_emb.injective).of_comp⟩

end TopologicalGroup

/-! ### Closed-Subgroup Character Extension in $\mathbb{T}^n$ -/

namespace TopologicalGroup

private def finCircleMonomial {n : ℕ} (H : Subgroup (Fin n → Circle)) (k : Fin n → ℤ) :
    C(H, ℂ) where
  toFun z := ((∏ i : Fin n, (z.val i) ^ (k i) : Circle) : ℂ)
  continuous_toFun := by
    refine continuous_subtypeVal.comp ?_
    classical
    have hprod : ∀ s : Finset (Fin n), Continuous (fun z : H ↦ ∏ i ∈ s, (z.val i) ^ (k i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact ((continuous_zpow (k a)).comp ((continuous_apply a).comp continuous_subtypeVal)).mul
          ih
    exact hprod Finset.univ

private lemma finCircleMonomial_zero {n : ℕ} (H : Subgroup (Fin n → Circle)) :
    finCircleMonomial H 0 = 1 := by
  ext z; simp [finCircleMonomial]

private lemma finCircleMonomial_add {n : ℕ} (H : Subgroup (Fin n → Circle)) (k₁ k₂ : Fin n → ℤ) :
    finCircleMonomial H (k₁ + k₂) = finCircleMonomial H k₁ * finCircleMonomial H k₂ := by
  ext z; simp [finCircleMonomial, zpow_add, Finset.prod_mul_distrib]

private lemma finCircleMonomial_neg {n : ℕ} (H : Subgroup (Fin n → Circle)) (k : Fin n → ℤ) :
    finCircleMonomial H (-k) = star (finCircleMonomial H k) := by
  ext z
  change ((∏ i : Fin n, (z.val i) ^ (-k i) : Circle) : ℂ) =
    star ((∏ i : Fin n, (z.val i) ^ (k i) : Circle) : ℂ)
  rw [Complex.star_def, ← Circle.coe_inv_eq_conj]
  exact congrArg (fun u : Circle ↦ (u : ℂ)) <| by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ zpow_neg (z.val i) (k i)

/-- **Character extension for closed subgroups of finite tori**: every continuous character on a
closed subgroup $H \le \mathbb{T}^n$ is the restriction of a monomial character
$z \mapsto \prod_i z_i^{k_i}$ for some $k \in \mathbb{Z}^n$. -/
theorem exists_monomial_eq_of_isClosed_subgroup_fin_circle {n : ℕ}
    (H : Subgroup (Fin n → Circle)) (hH : IsClosed (H : Set (Fin n → Circle)))
    (ψ : H →ₜ* Circle) :
    ∃ k : Fin n → ℤ, ∀ z : H, ψ z = ∏ i : Fin n, (z.val i) ^ (k i) := by
  have _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  let mon : (Fin n → ℤ) → C(H, ℂ) := finCircleMonomial H
  let A : StarSubalgebra ℂ C(H, ℂ) :=
    { toSubalgebra := Algebra.adjoin ℂ (Set.range mon)
      star_mem' := by
        change Algebra.adjoin ℂ (Set.range mon) ≤ star (Algebra.adjoin ℂ (Set.range mon))
        refine Algebra.adjoin_le ?_
        rintro - ⟨k, rfl⟩
        exact Algebra.subset_adjoin ⟨-k, finCircleMonomial_neg H k⟩ }
  have hA_span : Subalgebra.toSubmodule A.toSubalgebra = Submodule.span ℂ (Set.range mon) := by
    apply Algebra.adjoin_eq_span_of_subset
    refine Subset.trans ?_ Submodule.subset_span
    intro x hx
    refine Submonoid.closure_induction (fun _ ↦ id) ⟨0, finCircleMonomial_zero H⟩ ?_ hx
    rintro - - - - ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
    exact ⟨k₁ + k₂, finCircleMonomial_add H k₁ k₂⟩
  have hA_sep : A.SeparatesPoints := by
    classical
    intro z₁ z₂ hne
    have hex : ∃ i : Fin n, z₁.val i ≠ z₂.val i := by
      by_contra hall; push Not at hall; exact hne (Subtype.ext (funext hall))
    rcases hex with ⟨i, hi⟩
    let k : Fin n → ℤ := Pi.single i (1 : ℤ)
    refine ⟨_, ⟨mon k, Algebra.subset_adjoin ⟨k, rfl⟩, rfl⟩, ?_⟩
    dsimp only [mon, finCircleMonomial, ContinuousMap.coe_mk]
    have hprod : ∀ z : H, (∏ j : Fin n, (z.val j) ^ (k j)) = z.val i := fun z ↦ by
      rw [Finset.prod_eq_single i]
      · simp [k]
      · intro j _ hji; simp [k, Pi.single_eq_of_ne hji]
      · intro hi'; exact (hi' (Finset.mem_univ i)).elim
    rw [hprod z₁, hprod z₂]
    exact fun h ↦ hi (Circle.coe_injective h)
  have hA_dense : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hA_sep
  by_contra hno
  push Not at hno
  let _ : MeasurableSpace H := borel H
  have _ : BorelSpace H := ⟨rfl⟩
  let μ : MeasureTheory.Measure H := TauCeti.haarProb H
  have hcont_mul : ∀ g : C(H, ℂ),
      MeasureTheory.Integrable (fun z : H ↦ star (ψ z : ℂ) * g z) μ := fun g ↦
    ((continuous_star.comp (continuous_subtypeVal.comp (map_continuous ψ))).mul
      g.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have horth_mon : ∀ k : Fin n → ℤ, ∫ z : H, star (ψ z : ℂ) * mon k z ∂μ = 0 := fun k ↦ by
    rcases hno k with ⟨z₀, hz₀⟩
    let φ : H →* Circle :=
      { toFun := fun z ↦ (ψ z)⁻¹ * ∏ i : Fin n, (z.val i) ^ (k i)
        map_one' := by simp
        map_mul' := fun a b ↦ by
          simp only [map_mul, mul_inv, Subgroup.coe_mul, Pi.mul_apply, mul_zpow,
            Finset.prod_mul_distrib]
          exact mul_mul_mul_comm _ _ _ _ }
    have hφ_eq : ∀ z : H, star (ψ z : ℂ) * mon k z = (φ z : ℂ) := fun z ↦ by
      change star (ψ z : ℂ) * ((∏ i : Fin n, (z.val i) ^ (k i) : Circle) : ℂ) =
        (((ψ z)⁻¹ * ∏ i : Fin n, (z.val i) ^ (k i) : Circle) : ℂ)
      rw [Circle.coe_mul, Complex.star_def, ← Circle.coe_inv_eq_conj]
    have hφz₀ : (φ z₀ : ℂ) ≠ 1 := fun h1 ↦ hz₀ (inv_mul_eq_one.mp (Circle.coe_eq_one.mp h1))
    have hinv := MeasureTheory.integral_mul_left_eq_self (fun z : H ↦ (φ z : ℂ)) (μ := μ) z₀
    have hshift : (∫ z : H, (φ (z₀ * z) : ℂ) ∂μ) = (φ z₀ : ℂ) * ∫ z : H, (φ z : ℂ) ∂μ := by
      simp_rw [map_mul, Circle.coe_mul]
      exact MeasureTheory.integral_const_mul (φ z₀ : ℂ) (fun z : H ↦ (φ z : ℂ))
    have hmul : ((φ z₀ : ℂ) - 1) * ∫ z : H, (φ z : ℂ) ∂μ = 0 := by
      linear_combination hshift.symm.trans hinv
    simp_rw [hφ_eq]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hφz₀)
  have horth_span : ∀ f ∈ Submodule.span ℂ (Set.range mon),
      ∫ z : H, star (ψ z : ℂ) * f z ∂μ = 0 := fun f hf ↦ by
    induction hf using Submodule.span_induction with
    | mem x hx => rcases hx with ⟨k, rfl⟩; exact horth_mon k
    | zero => simp
    | add x y _ _ hx hy =>
      simp_rw [add_apply, mul_add]
      rw [MeasureTheory.integral_add (hcont_mul x) (hcont_mul y), hx, hy, add_zero]
    | smul c x _ hx =>
      simp_rw [smul_apply, smul_eq_mul, mul_left_comm (star (ψ _ : ℂ)) c]
      rw [MeasureTheory.integral_const_mul, hx, mul_zero]
  let ψC : C(H, ℂ) := ⟨fun z ↦ (ψ z : ℂ), continuous_subtypeVal.comp (map_continuous ψ)⟩
  have hmem_cl : ψC ∈ closure (A : Set C(H, ℂ)) := by
    have htop : ψC ∈ A.topologicalClosure := hA_dense ▸ StarSubalgebra.mem_top
    rwa [← SetLike.mem_coe, StarSubalgebra.topologicalClosure_coe] at htop
  obtain ⟨f, hfA, hdist⟩ := Metric.mem_closure_iff.mp hmem_cl (1 / 2) (by norm_num)
  rw [dist_eq_norm] at hdist
  have hone : ∫ z : H, star (ψ z : ℂ) * ψC z ∂μ = 1 := by
    have hpt : ∀ z : H, star (ψ z : ℂ) * ψC z = (1 : ℂ) := fun z ↦ by
      change star (ψ z : ℂ) * (ψ z : ℂ) = 1
      rw [Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv,
        inv_mul_cancel₀ (Circle.coe_ne_zero _)]
    simp_rw [hpt]; simp [MeasureTheory.integral_const, μ]
  have hdiff : ∫ z : H, star (ψ z : ℂ) * (ψC z - f z) ∂μ = 1 := by
    simp_rw [mul_sub]
    rw [MeasureTheory.integral_sub (hcont_mul ψC) (hcont_mul f), hone,
      horth_span f (hA_span ▸ hfA), sub_zero]
  have hle : (1 : ℝ) ≤ ‖ψC - f‖ := by
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := by norm_num
      _ = ‖∫ z : H, star (ψ z : ℂ) * (ψC z - f z) ∂μ‖ := by rw [hdiff]
      _ ≤ ∫ z : H, ‖star (ψ z : ℂ) * (ψC z - f z)‖ ∂μ :=
        MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ _z : H, ‖ψC - f‖ ∂μ := by
        refine MeasureTheory.integral_mono
          ((((continuous_star.comp (continuous_subtypeVal.comp (map_continuous ψ))).mul
            (ψC - f).continuous).norm).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
          (MeasureTheory.integrable_const _) fun z ↦ ?_
        rw [norm_mul, norm_star, Circle.norm_coe, one_mul]
        exact (ψC - f).norm_coe_le_norm z
      _ = ‖ψC - f‖ := by simp [MeasureTheory.integral_const, μ]
  linarith

/-! ### Comfort–Ross Duality Theorem (1964) -/

private lemma centeredArc_sq_mem {z : Circle} {s : ℝ} (hz : z ∈ Circle.centeredArc s) :
    z ^ 2 ∈ Circle.centeredArc (2 * s) := by
  rcases hz with ⟨t, ht, rfl⟩
  refine ⟨2 * t, ?_, by rw [← Circle.exp_natCast_mul]; norm_cast⟩
  change |2 * t| < 2 * s
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
  exact mul_lt_mul_of_pos_left ht (by positivity)

private lemma centeredArc_halving {G : Type*} [Group G] [TopologicalSpace G] {n : ℕ}
    {g : Fin n → G} {r : ℝ} (hr : 0 < r) (Φ : PointwiseCharacterGroup (PointwiseCharacterGroup G))
    (hbase : ∀ χ : PointwiseCharacterGroup G,
      (∀ i : Fin n, χ.val (g i) ∈ Circle.centeredArc r) → Φ.val χ ∈ Circle.centeredArc (π / 2)) :
    ∀ (m : ℕ) (χ : PointwiseCharacterGroup G),
      (∀ i : Fin n, χ.val (g i) ∈ Circle.centeredArc (r / 2 ^ m)) →
      Φ.val χ ∈ Circle.centeredArc (π / 2 ^ (m + 1)) := by
  intro m
  induction m with
  | zero => intro χ hχ; simpa using hbase χ (by simpa using hχ)
  | succ m ih =>
    intro χ hχ
    have hhalf_le : r / 2 ^ (m + 1) ≤ r / 2 ^ m :=
      div_le_div_of_nonneg_left hr.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ m))
    have h1 : Φ.val χ ∈ Circle.centeredArc (π / 2) :=
      Circle.centeredArc_mono (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
        (by simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
          (Nat.succ_le_succ (Nat.zero_le m)))))
        (ih χ fun i ↦ Circle.centeredArc_mono hhalf_le (hχ i))
    have h2 : (Φ.val χ) ^ 2 ∈ Circle.centeredArc (π / 2 ^ (m + 1)) := by
      have hsq : Φ.val (χ ^ 2) = (Φ.val χ) ^ 2 := by rw [sq, sq, Φ.property.2]
      rw [← hsq]
      refine ih (χ ^ 2) fun i ↦ ?_
      have hchi : (χ ^ 2).val (g i) = (χ.val (g i)) ^ 2 := by simp [sq]
      rw [hchi, show r / 2 ^ m = 2 * (r / 2 ^ (m + 1)) by rw [pow_succ]; ring]
      exact centeredArc_sq_mem (hχ i)
    have hdiv := Circle.mem_centeredArc_div (n := 2) (s := π / 2 ^ (m + 1))
      (div_le_self Real.pi_pos.le (one_le_pow₀ (by norm_num))) (by simpa using h1) h2
    simpa [div_div, ← pow_succ] using hdiv

private lemma exists_extension_to_topologicalClosure {n : ℕ} (S : Subgroup (Fin n → Circle))
    (ψ : S →ₜ* Circle) :
    ∃ ψExt : S.topologicalClosure →ₜ* Circle,
      ∀ z : S, ψExt ⟨z.val, Subgroup.le_topologicalClosure _ z.property⟩ = ψ z := by
  let H := S.topologicalClosure
  have _ : CompactSpace H :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_topologicalClosure S).isCompact
  let ι : S →ₜ* H :=
    { toFun := fun z ↦ ⟨z.val, Subgroup.le_topologicalClosure _ z.property⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_subtypeVal.subtype_mk _ }
  have hι_ind : IsInducing ι :=
    IsInducing.of_comp (map_continuous ι) continuous_subtypeVal IsInducing.subtypeVal
  have hι_dense : DenseRange ι := fun y ↦ by
    rw [mem_closure_iff_nhds]
    intro V hV
    rw [nhds_induced] at hV
    rcases mem_comap.mp hV with ⟨W, hW_nhds, hW_sub⟩
    rcases mem_closure_iff_nhds.mp y.property W hW_nhds with ⟨z, hzW, hzS⟩
    exact ⟨⟨z, Subgroup.le_topologicalClosure _ hzS⟩, hW_sub hzW, ⟨⟨z, hzS⟩, rfl⟩⟩
  let eComp : RaikovCompletion S ≃ₜ* H := RaikovCompletion.equivOfDenseInducing ι hι_ind hι_dense
  refine ⟨(RaikovCompletion.extend ψ).comp eComp.symm.toContinuousMonoidHom, fun z ↦ ?_⟩
  change RaikovCompletion.extend ψ (eComp.symm (ι z)) = ψ z
  rw [RaikovCompletion.equivOfDenseInducing_symm_apply, RaikovCompletion.extend_coeHom]

/-- Every pointwise-continuous character on $G^\dagger$ is evaluation at an element of $G$: the
canonical homomorphism `evalCharacterHom G : G →ₜ* (G†)†` is surjective for every group $G$ with
any topology. -/
theorem surjective_evalCharacterHom (G : Type*) [Group G] [TopologicalSpace G] :
    Surjective (evalCharacterHom G) := by
  intro Φ
  have hU_mem : Circle.centeredArc (π / 2) ∈ 𝓝 (1 : Circle) :=
    (Circle.isOpen_centeredArc (π / 2)).mem_nhds ⟨0, by simp [Real.pi_pos], Circle.exp_zero⟩
  have hpre : (fun χ : PointwiseCharacterGroup G ↦ Φ.val χ) ⁻¹' Circle.centeredArc (π / 2) ∈
      𝓝 (1 : PointwiseCharacterGroup G) :=
    Φ.val.continuous.continuousAt.preimage_mem_nhds (by simpa [Φ.property.1] using hU_mem)
  have hind : IsInducing (fun χ : PointwiseCharacterGroup G ↦ (χ.val : G → Circle)) :=
    PointwiseContinuousMap.isInducing_coeFn.comp IsInducing.subtypeVal
  rw [hind.nhds_eq_comap] at hpre
  rcases mem_comap.mp hpre with ⟨W, hW_nhds, hW_sub⟩
  rw [nhds_pi, Filter.mem_pi] at hW_nhds
  rcases hW_nhds with ⟨I, hI_fin, t, ht_nhds, ht_sub⟩
  let F : Finset G := hI_fin.toFinset
  rcases Circle.hasBasis_centeredArc_div_two_pow.mem_iff.mp
    ((Filter.biInter_finset_mem F).mpr fun g _ ↦ ht_nhds g) with ⟨N, -, hN_sub⟩
  let r : ℝ := π / 2 ^ (N + 1)
  have hr_pos : 0 < r := by positivity
  let eF : Fin F.card ≃ F := F.equivFin.symm
  let g : Fin F.card → G := fun i ↦ (eF i).val
  have hbase : ∀ χ : PointwiseCharacterGroup G,
      (∀ i : Fin F.card, χ.val (g i) ∈ Circle.centeredArc r) →
      Φ.val χ ∈ Circle.centeredArc (π / 2) := fun χ hχ ↦ hW_sub <| ht_sub fun x hxI ↦ by
    have hxF : x ∈ F := hI_fin.mem_toFinset.mpr hxI
    let i : Fin F.card := eF.symm ⟨x, hxF⟩
    have hgi : g i = x := congrArg Subtype.val (eF.apply_symm_apply ⟨x, hxF⟩)
    exact Set.mem_iInter₂.mp (hN_sub (hgi ▸ hχ i)) x hxF
  have hstep := centeredArc_halving hr_pos Φ hbase
  let E : PointwiseCharacterGroup G →* (Fin F.card → Circle) :=
    { toFun := fun χ i ↦ χ.val (g i), map_one' := funext fun _ ↦ rfl,
      map_mul' := fun _ _ ↦ funext fun _ ↦ rfl }
  have hker : ∀ χ : PointwiseCharacterGroup G, E χ = 1 → Φ.val χ = 1 := fun χ hE ↦
    Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun k _ ↦ by
      have hpow : Φ.val (χ ^ k) = (Φ.val χ) ^ k :=
        map_pow (PointwiseCharacterGroup.toContinuousMonoidHom Φ) χ k
      rw [← hpow]
      refine hbase (χ ^ k) fun i ↦ ?_
      have hi : (χ ^ k).val (g i) = 1 := by
        have := congrFun hE i; change χ.val (g i) = 1 at this; simp [this]
      exact hi ▸ ⟨0, by simpa using hr_pos, Circle.exp_zero⟩
  have hwell : ∀ χ₁ χ₂ : PointwiseCharacterGroup G, E χ₁ = E χ₂ → Φ.val χ₁ = Φ.val χ₂ :=
    fun χ₁ χ₂ hEq ↦ eq_of_mul_inv_eq_one <| by
      have h2 := hker (χ₁ * χ₂⁻¹) (by rw [map_mul, map_inv, hEq, mul_inv_cancel])
      simpa [map_mul, map_inv] using
        (map_mul (PointwiseCharacterGroup.toContinuousMonoidHom Φ) χ₁ χ₂⁻¹).symm.trans h2
  let ψFun : E.range → Circle := fun z ↦ Φ.val z.property.choose
  have hψ_apply : ∀ χ : PointwiseCharacterGroup G, ψFun ⟨E χ, ⟨χ, rfl⟩⟩ = Φ.val χ := fun χ ↦
    hwell _ χ (⟨χ, rfl⟩ : E χ ∈ E.range).choose_spec
  let ψHom : E.range →* Circle :=
    { toFun := ψFun
      map_one' := by
        rw [show (1 : E.range) = ⟨E 1, ⟨1, rfl⟩⟩ from Subtype.ext (map_one E).symm,
          hψ_apply 1, Φ.property.1]
      map_mul' := fun ⟨_, ⟨χ₁, rfl⟩⟩ ⟨_, ⟨χ₂, rfl⟩⟩ ↦ by
        rw [show (⟨E χ₁, ⟨χ₁, rfl⟩⟩ : E.range) * ⟨E χ₂, ⟨χ₂, rfl⟩⟩ =
            ⟨E (χ₁ * χ₂), ⟨χ₁ * χ₂, rfl⟩⟩ from Subtype.ext (map_mul E χ₁ χ₂).symm,
          hψ_apply, hψ_apply, hψ_apply, Φ.property.2] }
  have hψ_cont : Continuous ψHom := continuous_of_continuousAt_one ψHom <| by
    rw [ContinuousAt, map_one, Circle.hasBasis_centeredArc_div_two_pow.tendsto_right_iff]
    intro m _
    have hU_mem : (Set.univ.pi fun _ : Fin F.card ↦ Circle.centeredArc (r / 2 ^ m)) ∈
        𝓝 (1 : Fin F.card → Circle) :=
      (isOpen_set_pi Set.finite_univ fun _ _ ↦ Circle.isOpen_centeredArc _).mem_nhds
        fun _ _ ↦ ⟨0, by rw [Set.mem_ofPred_eq, abs_zero]; positivity, Circle.exp_zero⟩
    refine Filter.mem_of_superset (continuous_subtypeVal.continuousAt.preimage_mem_nhds hU_mem) ?_
    rintro ⟨_, ⟨χ, rfl⟩⟩ hmem
    change ψFun ⟨E χ, ⟨χ, rfl⟩⟩ ∈ Circle.centeredArc (π / 2 ^ (m + 1))
    rw [hψ_apply]; exact hstep m χ fun i ↦ hmem i trivial
  obtain ⟨ψExt, hψExt⟩ := exists_extension_to_topologicalClosure E.range ⟨ψHom, hψ_cont⟩
  obtain ⟨k, hk⟩ := exists_monomial_eq_of_isClosed_subgroup_fin_circle
    E.range.topologicalClosure (Subgroup.isClosed_topologicalClosure _) ψExt
  refine ⟨(List.ofFn fun i : Fin F.card ↦ g i ^ k i).prod,
    Subtype.ext (PointwiseContinuousMap.ext fun χ ↦ ?_)⟩
  change χ.val (List.ofFn fun i : Fin F.card ↦ g i ^ k i).prod = Φ.val χ
  have hχx : χ.val (List.ofFn fun i : Fin F.card ↦ g i ^ k i).prod =
      ∏ i : Fin F.card, (χ.val (g i)) ^ (k i) := by
    change PointwiseCharacterGroup.toContinuousMonoidHom χ
      (List.ofFn fun i : Fin F.card ↦ g i ^ k i).prod = _
    rw [map_list_prod, List.map_ofFn]
    simp only [Function.comp_def, map_zpow]
    exact Fin.prod_ofFn _
  rw [hχx, ← hψ_apply χ]
  change (∏ i : Fin F.card, (χ.val (g i)) ^ (k i)) = (⟨ψHom, hψ_cont⟩ : E.range →ₜ* Circle)
    ⟨E χ, ⟨χ, rfl⟩⟩
  rw [← hψExt ⟨E χ, ⟨χ, rfl⟩⟩, hk ⟨E χ, Subgroup.le_topologicalClosure _ ⟨χ, rfl⟩⟩]
  rfl

variable (G : Type*) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [IsPrecompact G] in
/-- **Comfort–Ross Duality Theorem (1964)**: every precompact Hausdorff abelian topological group
$G$ is canonically topologically isomorphic to its double pointwise character group
$(G^\dagger)^\dagger$ via point evaluation. -/
def comfortRossEquiv : G ≃ₜ* PointwiseCharacterGroup (PointwiseCharacterGroup G) :=
  { (isEmbedding_evalCharacterHom_of_isPrecompact G).toHomeomorphOfSurjective
      (surjective_evalCharacterHom G) with
    map_mul' := map_mul (evalCharacterHom G) }

@[simp, grind =]
theorem comfortRossEquiv_apply {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [IsPrecompact G] (g : G) :
    comfortRossEquiv G g = evalCharacterHom G g := rfl

variable (G : Type*) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] in
/-- **Comfort–Ross precompactness criterion (embedding form)**: a Hausdorff abelian topological
group $G$ is precompact if and only if `evalCharacterHom G` is a topological embedding. -/
theorem isPrecompact_iff_isEmbedding_evalCharacterHom :
    IsPrecompact G ↔ IsEmbedding (evalCharacterHom G) :=
  ⟨fun _ ↦ isEmbedding_evalCharacterHom_of_isPrecompact G,
   fun h ↦ IsPrecompact.of_isInducing (evalCharacterHom G) h.isInducing inferInstance⟩

variable (G : Type*) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] in
/-- **Comfort–Ross precompactness criterion (homeomorphism form)**: a Hausdorff abelian topological
group $G$ is precompact if and only if `evalCharacterHom G` is a homeomorphism (equivalently, a
topological group isomorphism). -/
theorem isPrecompact_iff_isHomeomorph_evalCharacterHom :
    IsPrecompact G ↔ IsHomeomorph (evalCharacterHom G) := by
  rw [isHomeomorph_iff_isEmbedding_surjective,
    and_iff_left (surjective_evalCharacterHom G),
    isPrecompact_iff_isEmbedding_evalCharacterHom]

end TopologicalGroup

/-! ### Additive Comfort–Ross Duality -/

namespace TopologicalAddGroup

private def doubleDualEquiv (A : Type*) [AddGroup A] [TopologicalSpace A] :
    PointwiseAddCharacterGroup (PointwiseAddCharacterGroup A) ≃ₜ+
      Additive (TopologicalGroup.PointwiseCharacterGroup
        (TopologicalGroup.PointwiseCharacterGroup (Multiplicative A))) :=
  let e₁ : Multiplicative (PointwiseAddCharacterGroup A) ≃ₜ*
      TopologicalGroup.PointwiseCharacterGroup (Multiplicative A) :=
    { toFun := fun x ↦ Additive.toMul (pointwiseAddCharacterGroupEquiv A (Multiplicative.toAdd x))
      invFun := fun y ↦ Multiplicative.ofAdd
        ((pointwiseAddCharacterGroupEquiv A).symm (Additive.ofMul y))
      left_inv := fun x ↦ by simp
      right_inv := fun y ↦ by simp
      map_mul' := fun x y ↦ by
        change Additive.toMul (pointwiseAddCharacterGroupEquiv A
          (Multiplicative.toAdd x + Multiplicative.toAdd y)) = _
        rw [map_add]; rfl
      continuous_toFun := continuous_toMul.comp
        ((pointwiseAddCharacterGroupEquiv A).continuous_toFun.comp continuous_toAdd)
      continuous_invFun := continuous_ofAdd.comp
        ((pointwiseAddCharacterGroupEquiv A).continuous_invFun.comp continuous_ofMul) }
  let e₂ : Additive (TopologicalGroup.PointwiseCharacterGroup
        (Multiplicative (PointwiseAddCharacterGroup A))) ≃ₜ+
      Additive (TopologicalGroup.PointwiseCharacterGroup
        (TopologicalGroup.PointwiseCharacterGroup (Multiplicative A))) :=
    { toFun := fun x ↦ Additive.ofMul
        (TopologicalGroup.PointwiseCharacterGroup.congr e₁ (Additive.toMul x))
      invFun := fun y ↦ Additive.ofMul
        ((TopologicalGroup.PointwiseCharacterGroup.congr e₁).symm (Additive.toMul y))
      left_inv := fun x ↦ by simp
      right_inv := fun y ↦ by simp
      map_add' := fun x y ↦ by
        change Additive.ofMul (TopologicalGroup.PointwiseCharacterGroup.congr e₁
          (Additive.toMul x * Additive.toMul y)) = _
        rw [map_mul]; rfl
      continuous_toFun := continuous_ofMul.comp
        ((TopologicalGroup.PointwiseCharacterGroup.congr e₁).continuous_toFun.comp
          continuous_toMul)
      continuous_invFun := continuous_ofMul.comp
        ((TopologicalGroup.PointwiseCharacterGroup.congr e₁).continuous_invFun.comp
          continuous_toMul) }
  (pointwiseAddCharacterGroupEquiv (PointwiseAddCharacterGroup A)).trans e₂

private lemma doubleDualEquiv_evalAddCharacterHom {A : Type*} [AddGroup A] [TopologicalSpace A]
    (a : A) :
    doubleDualEquiv A (evalAddCharacterHom A a) =
      Additive.ofMul (TopologicalGroup.evalCharacterHom (Multiplicative A)
        (Multiplicative.ofAdd a)) := by
  apply Additive.toMul.injective
  refine Subtype.ext (PointwiseContinuousMap.ext fun χ ↦ ?_)
  dsimp [doubleDualEquiv]
  rw [pointwiseAddCharacterGroupEquiv_apply, evalAddCharacterHom_apply]
  change AddCircle.toCircle
    ((AddCircle.homeomorphCircle one_ne_zero).symm (χ.val (Multiplicative.ofAdd a))) =
    χ.val (Multiplicative.ofAdd a)
  rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
  exact (AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply _

private lemma isPrecompact_multiplicative {A : Type*} [AddGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [hA : IsPrecompact A] :
    TopologicalGroup.IsPrecompact (Multiplicative A) := by
  rw [TopologicalGroup.isPrecompact_iff]
  intro U hU; rcases (isPrecompact_iff A).mp hA U hU with ⟨F, hF⟩; exact ⟨F, hF⟩

private lemma t2Space_multiplicative {A : Type*} [TopologicalSpace A] [T2Space A] :
    T2Space (Multiplicative A) := inferInstanceAs (T2Space A)

/-- **Additive character separation for precompact Hausdorff abelian groups**: distinct elements are
separated by a continuous $\mathbb{R}/\mathbb{Z}$-valued additive character. -/
theorem exists_addCharacter_apply_ne_of_isPrecompact {A : Type*} [AddCommGroup A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] [T2Space A] [IsPrecompact A]
    {x y : A} (hxy : x ≠ y) :
    ∃ χ : A →ₜ+ AddCircle (1 : ℝ), χ x ≠ χ y := by
  have _ : TopologicalGroup.IsPrecompact (Multiplicative A) := isPrecompact_multiplicative
  have _ : T2Space (Multiplicative A) := t2Space_multiplicative
  obtain ⟨χ, hχ⟩ := TopologicalGroup.exists_character_apply_ne_of_isPrecompact
    (x := Multiplicative.ofAdd x) (y := Multiplicative.ofAdd y) (by simpa using hxy)
  let ψ : PointwiseAddCharacterGroup A :=
    (pointwiseAddCharacterGroupEquiv A).symm
      (Additive.ofMul (TopologicalGroup.PointwiseCharacterGroup.ofContinuousMonoidHom χ))
  refine ⟨PointwiseAddCharacterGroup.toContinuousAddMonoidHom ψ, fun h ↦ hχ ?_⟩
  have h' : unitAddCircleEquivAdditiveCircle.symm (Additive.ofMul (χ (Multiplicative.ofAdd x))) =
      unitAddCircleEquivAdditiveCircle.symm (Additive.ofMul (χ (Multiplicative.ofAdd y))) := h
  exact congrArg Additive.toMul (unitAddCircleEquivAdditiveCircle.symm.injective h')

/-- Every pointwise-continuous additive character on $A^\dagger$ is evaluation at an element of
$A$: `evalAddCharacterHom A` is surjective for every additive group $A$ with any topology. -/
theorem surjective_evalAddCharacterHom (A : Type*) [AddGroup A] [TopologicalSpace A] :
    Surjective (evalAddCharacterHom A) := fun Φ ↦ by
  obtain ⟨x, hx⟩ := TopologicalGroup.surjective_evalCharacterHom (Multiplicative A)
    (Additive.toMul (doubleDualEquiv A Φ))
  refine ⟨Multiplicative.toAdd x, (doubleDualEquiv A).injective ?_⟩
  rw [doubleDualEquiv_evalAddCharacterHom]
  exact Additive.toMul.injective hx

/-- For a precompact Hausdorff abelian topological additive group $A$, `evalAddCharacterHom A` is
a topological embedding. -/
theorem isEmbedding_evalAddCharacterHom_of_isPrecompact (A : Type*) [AddCommGroup A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] [T2Space A] [IsPrecompact A] :
    IsEmbedding (evalAddCharacterHom A) := by
  have _ : TopologicalGroup.IsPrecompact (Multiplicative A) := isPrecompact_multiplicative
  have _ : T2Space (Multiplicative A) := t2Space_multiplicative
  have hcomp : (doubleDualEquiv A) ∘ evalAddCharacterHom A =
      fun a ↦ Additive.ofMul (TopologicalGroup.evalCharacterHom (Multiplicative A)
        (Multiplicative.ofAdd a)) := funext doubleDualEquiv_evalAddCharacterHom
  exact (doubleDualEquiv A).toHomeomorph.comp_isEmbedding_iff.mp <| hcomp ▸
    TopologicalGroup.isEmbedding_evalCharacterHom_of_isPrecompact (Multiplicative A)

variable (A : Type*) [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [T2Space A] [IsPrecompact A] in
/-- **Additive Comfort–Ross Duality Theorem (1964)**: every precompact Hausdorff abelian
topological additive group $A$ is canonically topologically isomorphic to its double additive
pointwise character group $(A^\dagger)^\dagger$ via point evaluation. -/
def comfortRossAddEquiv :
    A ≃ₜ+ PointwiseAddCharacterGroup (PointwiseAddCharacterGroup A) :=
  { (isEmbedding_evalAddCharacterHom_of_isPrecompact A).toHomeomorphOfSurjective
      (surjective_evalAddCharacterHom A) with
    map_add' := map_add (evalAddCharacterHom A) }

@[simp, grind =]
theorem comfortRossAddEquiv_apply {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [T2Space A] [IsPrecompact A] (a : A) :
    comfortRossAddEquiv A a = evalAddCharacterHom A a := rfl

variable (A : Type*) [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [T2Space A] in
/-- **Additive Comfort–Ross precompactness criterion (embedding form)**: a Hausdorff abelian
topological additive group $A$ is precompact iff `evalAddCharacterHom A` is a topological
embedding. -/
theorem isPrecompact_iff_isEmbedding_evalAddCharacterHom :
    IsPrecompact A ↔ IsEmbedding (evalAddCharacterHom A) :=
  ⟨fun _ ↦ isEmbedding_evalAddCharacterHom_of_isPrecompact A,
   fun h ↦ IsPrecompact.of_isInducing (evalAddCharacterHom A) h.isInducing inferInstance⟩

variable (A : Type*) [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [T2Space A] in
/-- **Additive Comfort–Ross precompactness criterion (homeomorphism form)**: a Hausdorff abelian
topological additive group $A$ is precompact iff `evalAddCharacterHom A` is a homeomorphism. -/
theorem isPrecompact_iff_isHomeomorph_evalAddCharacterHom :
    IsPrecompact A ↔ IsHomeomorph (evalAddCharacterHom A) := by
  rw [isHomeomorph_iff_isEmbedding_surjective,
    and_iff_left (surjective_evalAddCharacterHom A),
    isPrecompact_iff_isEmbedding_evalAddCharacterHom]

end TopologicalAddGroup

/-! ### Nontrivial Positive and Negative Witnesses -/

namespace TopologicalGroup

/-- Positive witness: `Circle` is a nontrivial compact (hence precompact) Hausdorff abelian group,
so `evalCharacterHom Circle` is a homeomorphism. -/
theorem isHomeomorph_evalCharacterHom_circle :
    IsHomeomorph (evalCharacterHom Circle) :=
  (isPrecompact_iff_isHomeomorph_evalCharacterHom Circle).mp isPrecompact_circle

/-- Negative witness: discrete `Multiplicative ℤ` is not precompact, so
`evalCharacterHom (Multiplicative ℤ)` is not a topological embedding. -/
theorem not_isEmbedding_evalCharacterHom_multiplicative_int :
    ¬ IsEmbedding (evalCharacterHom (Multiplicative ℤ)) :=
  fun h ↦ not_isPrecompact_multiplicative_int
    ((isPrecompact_iff_isEmbedding_evalCharacterHom (Multiplicative ℤ)).mpr h)

end TopologicalGroup

namespace TopologicalAddGroup

/-- Positive witness: `UnitAddCircle` is a nontrivial compact Hausdorff abelian additive group, so
`evalAddCharacterHom UnitAddCircle` is a homeomorphism. -/
theorem isHomeomorph_evalAddCharacterHom_unitAddCircle :
    IsHomeomorph (evalAddCharacterHom UnitAddCircle) :=
  (isPrecompact_iff_isHomeomorph_evalAddCharacterHom UnitAddCircle).mp isPrecompact_unitAddCircle

/-- Positive witness: the nontrivial finite discrete group `ZMod 2` is precompact, so
`evalAddCharacterHom (ZMod 2)` is a homeomorphism. -/
theorem isHomeomorph_evalAddCharacterHom_zmod_two :
    IsHomeomorph (evalAddCharacterHom (ZMod 2)) :=
  (isPrecompact_iff_isHomeomorph_evalAddCharacterHom (ZMod 2)).mp (IsPrecompact.of_finite (ZMod 2))

/-- Negative witness: `(ℝ, +)` is not precompact, so `evalAddCharacterHom ℝ` is not a topological
embedding. -/
theorem not_isEmbedding_evalAddCharacterHom_real :
    ¬ IsEmbedding (evalAddCharacterHom ℝ) :=
  fun h ↦ not_isPrecompact_real ((isPrecompact_iff_isEmbedding_evalAddCharacterHom ℝ).mpr h)

/-- Negative witness: `(ℝ, +)` is not precompact, so `evalAddCharacterHom ℝ` is not a
homeomorphism. -/
theorem not_isHomeomorph_evalAddCharacterHom_real :
    ¬ IsHomeomorph (evalAddCharacterHom ℝ) :=
  fun h ↦ not_isPrecompact_real ((isPrecompact_iff_isHomeomorph_evalAddCharacterHom ℝ).mpr h)

end TopologicalAddGroup

end
