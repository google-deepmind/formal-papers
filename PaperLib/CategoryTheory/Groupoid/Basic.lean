module

public import PaperLib.AlgebraicTopology.FundamentalGroup.FundamentalGroupoid.ConnectedComponents
public import PaperLib.AlgebraicTopology.FundamentalGroup.FundamentalGroupoid.Coproduct
public import PaperLib.CategoryTheory.Adjunction.Codiscrete
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.Data.ZMod.Basic
public import TauCeti.CategoryTheory.Groupoid.SingleObj

/-!
# Vertex Group Comparisons, Two-Sided Hom-Bitorsors, and Skeletal Component Decompositions

This module reconciles the three canonical group laws attached to each vertex of a groupoid,
develops the two-sided hom-bitorsor structure on hom-sets, characterizes preconnected, connected,
thin, skeletal, and discrete groupoids, and constructs the skeletal component decomposition of an
arbitrary groupoid:

1. **Vertex group comparisons, conjugation transport, and abelian isotropy**
: at each object `x` of a groupoid `G`, we construct
   the canonical multiplicative equivalences `Groupoid.autMulEquivEnd x: Aut x ≃* End x`,
   `Groupoid.endMulEquivVertexGroupOp x: End x ≃* (x ⟶ x)ᵐᵒᵖ`, and
   `Groupoid.autMulEquivVertexGroupOp x: Aut x ≃* (x ⟶ x)ᵐᵒᵖ`, together with the conjugation
   isomorphism `Groupoid.endConjOfHom f: End x ≃* End y` along `f: x ⟶ y`, its functoriality laws,
   its compatibility with `Groupoid.vertexGroupIsomOfMap` and `Aut.autMulEquivOfIso`, and the exact
   characterization `Groupoid.forall_comm_vertexGroup_iff` of vertexwise commutativity by arrow
   independence of conjugation (with `[Nontrivial]` witnesses on `SingleObj (Multiplicative ℤ)` and
   `SingleObj (Equiv.Perm (Fin 3))`).
2. **Two-sided hom-bitorsor structure and equicardinality**:
   for any category `C`, the left `(End x)ᵐᵒᵖ`-action by precomposition and right `End y`-action by
   postcomposition on `x ⟶ y` commute (`End.instSMulCommClassLeftRight`). In a groupoid `G`, we
   complement `TauCeti`'s right torsor `End.torsorRight` with left division `End.sdivLeft` and left
   torsor `End.torsorLeft`, construct explicit equivariant bijections `Groupoid.homEquivEndLeft f₀`
   and `Groupoid.homEquivEndRight f₀` for any `f₀: x ⟶ y`, prove their conjugation intertwining
   identity `Groupoid.homEquivEndLeft_eq_homEquivEndRight_endConjOfHom`, and establish `Cardinal.mk`
   and `Nat.card` equicardinality across `x ⟶ y`, `x ⟶ x`, `End x`, `Aut x`, `y ⟶ y`, `End y`, and
   `Aut y` whenever `Nonempty (x ⟶ y)`.
3. **Connectedness, skeletality, discreteness, and skeletal component decomposition**
: we characterize preconnected groupoids via nonempty
   hom-sets and object isomorphisms, establish the five-way `List.TFAE` characterization
   `Groupoid.isConnected_tfae` of connected groupoids bridging directly to
   `TauCeti.Groupoid.singleObjEquivalence`,
   prove `Skeletal G ↔ Groupoid.IsTotallyDisconnected G` and the equivalence between
   `Quiver.IsThin G ∧ Skeletal G`, `IsDiscrete G`, and invertibility of
   `Groupoid.fromDiscrete G: Discrete G ⥤ G` in `Grpd` (with `[Nontrivial]` separation witnesses on
   `Discrete Bool`, `Codiscrete Bool`, and `SingleObj (Multiplicative (ZMod 2))`), and construct the
   explicit skeletal component equivalence
   `(Σ c: ConnectedComponents G, SingleObj (End (rep c).obj)) ≌ G`.

## Main declarations

* `CategoryTheory.Groupoid.autMulEquivEnd`, `CategoryTheory.Groupoid.endMulEquivVertexGroupOp`,
  `CategoryTheory.Groupoid.autMulEquivVertexGroupOp`: canonical multiplicative equivalences among
  `Aut x`, `End x`, and `(x ⟶ x)ᵐᵒᵖ`.
* `CategoryTheory.Groupoid.endConjOfHom`, `CategoryTheory.Groupoid.endConjOfHom_id`,
  `CategoryTheory.Groupoid.endConjOfHom_comp`, `CategoryTheory.Groupoid.endConjOfHom_inv`,
  `CategoryTheory.Groupoid.endMulEquivVertexGroupOp_endConjOfHom`,
  `CategoryTheory.Groupoid.autMulEquivEnd_autMulEquivOfIso`,
  `CategoryTheory.Groupoid.forall_comm_vertexGroup_iff`: conjugation transport on `End` and exact
  abelian-isotropy characterization, with `[Nontrivial]` positive and negative witnesses
  `CategoryTheory.Groupoid.comm_vertexGroup_singleObj_int` and
  `CategoryTheory.Groupoid.not_forall_comm_vertexGroup_singleObj_perm_fin_three`.
* `CategoryTheory.End.instSMulCommClassLeftRight`, `CategoryTheory.End.sdivLeft`,
  `CategoryTheory.End.torsorLeft`: commuting left/right endomorphism actions and left torsor
  structure on nonempty groupoid hom-sets.
* `CategoryTheory.Groupoid.homEquivEndLeft`, `CategoryTheory.Groupoid.homEquivEndRight`,
  `CategoryTheory.Groupoid.homEquivEndLeft_eq_homEquivEndRight_endConjOfHom`,
  `CategoryTheory.Groupoid.cardinal_mk_hom_eq_of_nonempty`,
  `CategoryTheory.Groupoid.natCard_hom_eq_of_nonempty`: explicit equivariant hom-set
  trivializations, conjugation intertwining, and `Cardinal.mk`/`Nat.card` equicardinality.
* `CategoryTheory.Groupoid.isPreconnected_iff_forall_nonempty_hom`,
  `CategoryTheory.Groupoid.isPreconnected_iff_forall_isIsomorphic`,
  `CategoryTheory.Groupoid.isConnected_tfae`: characterizations of preconnected and connected
  groupoids.
* `CategoryTheory.Groupoid.skeletal_iff_isTotallyDisconnected`,
  `CategoryTheory.Groupoid.isThin_and_skeletal_iff_isDiscrete`,
  `CategoryTheory.Groupoid.fromDiscrete`,
  `CategoryTheory.Groupoid.isEquivalence_fromDiscrete_iff`,
  `CategoryTheory.Groupoid.isIso_grpd_fromDiscrete_iff`,
  `CategoryTheory.Codiscrete.instGroupoid`: characterizations of skeletal and discrete groupoids and
  `[Nontrivial]` separation witnesses on `Discrete Bool`, `Codiscrete Bool`, and
  `SingleObj (Multiplicative (ZMod 2))`.
* `CategoryTheory.Groupoid.skeletalComponentFunctor`,
  `CategoryTheory.Groupoid.skeletalComponentEquivalenceOfRep`,
  `CategoryTheory.Groupoid.skeletalComponentEquivalence`,
  `CategoryTheory.Groupoid.skeletal_sigma_singleObj_end`,
  `CategoryTheory.Groupoid.isTotallyDisconnected_sigma_singleObj_end`: skeletal component
  decomposition `(Σ c: ConnectedComponents G, SingleObj (End (rep c).obj)) ≌ G`.
-/

@[expose] public section

namespace CategoryTheory

universe v u

/-! ### 1. Vertex Group Comparisons, Conjugation Transport, and Abelian Isotropy -/

namespace Groupoid

section VertexComparisons

variable {G : Type u} [Groupoid.{v} G]

/-- At any object `x` of a groupoid `G`, sending an automorphism `σ : Aut x` to its forward
morphism `.of σ.asIso.hom` defines a canonical multiplicative equivalence `Aut x ≃* End x`, with
inverse sending `r : End x` to `.of ((Groupoid.isoEquivHom x x).symm r.asHom)`. -/
def autMulEquivEnd (x : G) : Aut x ≃* End x where
  toFun σ := .of σ.asIso.hom
  invFun r := .of ((isoEquivHom x x).symm r.asHom)
  left_inv σ := by ext; rfl
  right_inv r := by ext; rfl
  map_mul' _ _ := by ext; rfl

theorem autMulEquivEnd_def (x : G) :
    autMulEquivEnd x =
      { toFun := fun σ ↦ .of σ.asIso.hom
        invFun := fun r ↦ .of ((isoEquivHom x x).symm r.asHom)
        left_inv := fun _ ↦ by ext; rfl
        right_inv := fun _ ↦ by ext; rfl
        map_mul' := fun _ _ ↦ by ext; rfl } := rfl

@[simp, grind =]
theorem autMulEquivEnd_apply (x : G) (σ : Aut x) :
    autMulEquivEnd x σ = .of σ.asIso.hom := rfl

@[simp, grind =]
theorem autMulEquivEnd_symm_apply (x : G) (r : End x) :
    (autMulEquivEnd x).symm r = .of ((isoEquivHom x x).symm r.asHom) := rfl

/-- Coercing `autMulEquivEnd x` to a `MonoidHom` recovers `Aut.toEnd`. -/
@[simp, grind =]
theorem coe_toMonoidHom_autMulEquivEnd (x : G) :
    (autMulEquivEnd x : Aut x →* End x) = Aut.toEnd := rfl

/-- At any object `x` of a groupoid `G`, sending `r : End x` to `MulOpposite.op r.asHom` defines a
canonical multiplicative equivalence `End x ≃* (x ⟶ x)ᵐᵒᵖ` reconciling functional multiplication on
`End x` with diagrammatic multiplication on the vertex group `x ⟶ x`. -/
def endMulEquivVertexGroupOp (x : G) : End x ≃* (x ⟶ x)ᵐᵒᵖ where
  toFun r := MulOpposite.op r.asHom
  invFun γ := .of γ.unop
  left_inv r := by ext; rfl
  right_inv γ := MulOpposite.unop_injective rfl
  map_mul' _ _ := MulOpposite.unop_injective rfl

theorem endMulEquivVertexGroupOp_def (x : G) :
    endMulEquivVertexGroupOp x =
      { toFun := fun r ↦ MulOpposite.op r.asHom
        invFun := fun γ ↦ .of γ.unop
        left_inv := fun _ ↦ by ext; rfl
        right_inv := fun _ ↦ MulOpposite.unop_injective rfl
        map_mul' := fun _ _ ↦ MulOpposite.unop_injective rfl } := rfl

@[simp, grind =]
theorem endMulEquivVertexGroupOp_apply (x : G) (r : End x) :
    endMulEquivVertexGroupOp x r = MulOpposite.op r.asHom := rfl

@[simp, grind =]
theorem endMulEquivVertexGroupOp_symm_apply (x : G) (γ : (x ⟶ x)ᵐᵒᵖ) :
    (endMulEquivVertexGroupOp x).symm γ = .of γ.unop := rfl

/-- At any object `x` of a groupoid `G`, composing `autMulEquivEnd x` with
`endMulEquivVertexGroupOp x` yields a canonical multiplicative equivalence
`Aut x ≃* (x ⟶ x)ᵐᵒᵖ` sending `σ` to `MulOpposite.op σ.asIso.hom`. -/
def autMulEquivVertexGroupOp (x : G) : Aut x ≃* (x ⟶ x)ᵐᵒᵖ :=
  (autMulEquivEnd x).trans (endMulEquivVertexGroupOp x)

theorem autMulEquivVertexGroupOp_def (x : G) :
    autMulEquivVertexGroupOp x = (autMulEquivEnd x).trans (endMulEquivVertexGroupOp x) := rfl

@[simp, grind =]
theorem autMulEquivVertexGroupOp_apply (x : G) (σ : Aut x) :
    autMulEquivVertexGroupOp x σ = MulOpposite.op σ.asIso.hom := rfl

@[simp, grind =]
theorem autMulEquivVertexGroupOp_symm_apply (x : G) (γ : (x ⟶ x)ᵐᵒᵖ) :
    (autMulEquivVertexGroupOp x).symm γ = .of ((isoEquivHom x x).symm γ.unop) := rfl

/-- Triangle compatibility among `autMulEquivEnd`, `endMulEquivVertexGroupOp`, and
`autMulEquivVertexGroupOp`. -/
theorem autMulEquivEnd_trans_endMulEquivVertexGroupOp (x : G) :
    (autMulEquivEnd x).trans (endMulEquivVertexGroupOp x) = autMulEquivVertexGroupOp x := rfl

/-- Conjugation by a morphism `f : x ⟶ y` in a groupoid `G` defines a multiplicative equivalence
`End x ≃* End y` sending `r` to `.of (Groupoid.inv f ≫ r.asHom ≫ f)` with inverse sending `s` to
`.of (f ≫ s.asHom ≫ Groupoid.inv f)`. -/
def endConjOfHom {x y : G} (f : x ⟶ y) : End x ≃* End y where
  toFun r := .of (Groupoid.inv f ≫ r.asHom ≫ f)
  invFun s := .of (f ≫ s.asHom ≫ Groupoid.inv f)
  left_inv r := by ext; simp
  right_inv s := by ext; simp
  map_mul' _ _ := by ext; simp

theorem endConjOfHom_def {x y : G} (f : x ⟶ y) :
    endConjOfHom f =
      { toFun := fun r ↦ .of (Groupoid.inv f ≫ r.asHom ≫ f)
        invFun := fun s ↦ .of (f ≫ s.asHom ≫ Groupoid.inv f)
        left_inv := fun _ ↦ by ext; simp
        right_inv := fun _ ↦ by ext; simp
        map_mul' := fun _ _ ↦ by ext; simp } := rfl

@[simp, grind =]
theorem endConjOfHom_apply {x y : G} (f : x ⟶ y) (r : End x) :
    endConjOfHom f r = .of (CategoryTheory.inv f ≫ r.asHom ≫ f) := by
  ext; simp [endConjOfHom]

@[simp, grind =]
theorem endConjOfHom_symm_apply {x y : G} (f : x ⟶ y) (s : End y) :
    (endConjOfHom f).symm s = .of (f ≫ s.asHom ≫ CategoryTheory.inv f) := by
  ext; simp [endConjOfHom]

/-- Conjugation on `End x` by the identity morphism `𝟙 x` is the identity isomorphism. -/
@[simp, grind =]
theorem endConjOfHom_id (x : G) : endConjOfHom (𝟙 x) = MulEquiv.refl (End x) := by
  ext; simp

/-- Conjugation on `End` is functorial under diagrammatic composition:
`endConjOfHom (f ≫ g) = (endConjOfHom f).trans (endConjOfHom g)`. -/
@[simp, grind =]
theorem endConjOfHom_comp {x y z : G} (f : x ⟶ y) (g : y ⟶ z) :
    endConjOfHom (f ≫ g) = (endConjOfHom f).trans (endConjOfHom g) := by
  ext; simp

/-- Conjugation on `End` by `CategoryTheory.inv f` is the inverse of `endConjOfHom f`. -/
@[simp, grind =]
theorem endConjOfHom_inv {x y : G} (f : x ⟶ y) :
    endConjOfHom (CategoryTheory.inv f) = (endConjOfHom f).symm := by
  ext; simp

/-- Conjugation on `End` by `Groupoid.inv f` is the inverse of `endConjOfHom f`. -/
@[grind =]
theorem endConjOfHom_groupoidInv {x y : G} (f : x ⟶ y) :
    endConjOfHom (Groupoid.inv f) = (endConjOfHom f).symm := by
  rw [inv_eq_inv, endConjOfHom_inv]

/-- `endMulEquivVertexGroupOp` intertwines `endConjOfHom f` with the opposite of vertex-group
conjugation `vertexGroupIsomOfMap f`. -/
theorem endMulEquivVertexGroupOp_endConjOfHom {x y : G} (f : x ⟶ y) (r : End x) :
    endMulEquivVertexGroupOp y (endConjOfHom f r) =
      (vertexGroupIsomOfMap f).op (endMulEquivVertexGroupOp x r) := by
  apply MulOpposite.unop_injective
  simp

/-- Bundled multiplicative-equivalence compatibility between `endConjOfHom f` and
`(vertexGroupIsomOfMap f).op`. -/
theorem endConjOfHom_trans_endMulEquivVertexGroupOp {x y : G} (f : x ⟶ y) :
    (endConjOfHom f).trans (endMulEquivVertexGroupOp y) =
      (endMulEquivVertexGroupOp x).trans (vertexGroupIsomOfMap f).op :=
  MulEquiv.ext fun r ↦ endMulEquivVertexGroupOp_endConjOfHom f r

/-- `autMulEquivEnd` intertwines automorphism transport `Aut.autMulEquivOfIso` along
`(isoEquivHom x y).symm f` with `endConjOfHom f`. -/
theorem autMulEquivEnd_autMulEquivOfIso {x y : G} (f : x ⟶ y) (σ : Aut x) :
    autMulEquivEnd y (Aut.autMulEquivOfIso ((isoEquivHom x y).symm f) σ) =
      endConjOfHom f (autMulEquivEnd x σ) := by
  ext; simp

/-- Bundled multiplicative-equivalence compatibility between `Aut.autMulEquivOfIso` and
`endConjOfHom`. -/
theorem autMulEquivOfIso_trans_autMulEquivEnd {x y : G} (f : x ⟶ y) :
    (Aut.autMulEquivOfIso ((isoEquivHom x y).symm f)).trans (autMulEquivEnd y) =
      (autMulEquivEnd x).trans (endConjOfHom f) := by
  ext σ
  exact congrArg End.asHom (autMulEquivEnd_autMulEquivOfIso f σ)

/-- Every vertex group `x ⟶ x` of a groupoid `G` is commutative if and only if for all objects
`x, y : G` and parallel morphisms `f, g : x ⟶ y`, the conjugation isomorphisms
`vertexGroupIsomOfMap f` and `vertexGroupIsomOfMap g` coincide. -/
theorem forall_comm_vertexGroup_iff :
    (∀ (x : G) (γ δ : x ⟶ x), γ * δ = δ * γ) ↔
      ∀ {x y : G} (f g : x ⟶ y), vertexGroupIsomOfMap f = vertexGroupIsomOfMap g := by
  constructor
  · intro hcomm x y f g
    ext γ
    simp only [vertexGroupIsomOfMap_apply, inv_eq_inv]
    have hc : γ ≫ (f ≫ CategoryTheory.inv g) = (f ≫ CategoryTheory.inv g) ≫ γ :=
      hcomm x γ (f ≫ CategoryTheory.inv g)
    calc
      CategoryTheory.inv f ≫ γ ≫ f
        = CategoryTheory.inv f ≫ (γ ≫ (f ≫ CategoryTheory.inv g)) ≫ g := by simp
      _ = CategoryTheory.inv f ≫ ((f ≫ CategoryTheory.inv g) ≫ γ) ≫ g := by rw [hc]
      _ = CategoryTheory.inv g ≫ γ ≫ g := by simp
  · intro heq x γ δ
    have h1 := MulEquiv.congr_fun (heq δ (𝟙 x)) γ
    simp only [vertexGroupIsomOfMap_apply, inv_eq_inv, IsIso.inv_id, Category.id_comp,
      Category.comp_id] at h1
    calc
      γ * δ = δ ≫ CategoryTheory.inv δ ≫ γ ≫ δ := by simp [vertexGroup_mul]
      _ = δ * γ := by rw [h1]; rfl

end VertexComparisons

section AbelianIsotropyWitnesses

/-- Positive `[Nontrivial]` witness on `SingleObj (Multiplicative ℤ)`: every vertex group of the
classifying groupoid of `ℤ` is commutative. -/
theorem comm_vertexGroup_singleObj_int (x : SingleObj (Multiplicative ℤ)) (γ δ : x ⟶ x) :
    γ * δ = δ * γ := by
  rw [vertexGroup_mul, vertexGroup_mul, SingleObj.comp_as_mul, SingleObj.comp_as_mul]
  exact mul_comm (G := Multiplicative ℤ) δ γ

/-- Positive `[Nontrivial]` witness on `SingleObj (Multiplicative ℤ)`: vertex-group conjugation is
independent of the chosen morphism between any two objects. -/
theorem vertexGroupIsomOfMap_eq_singleObj_int {x y : SingleObj (Multiplicative ℤ)} (f g : x ⟶ y) :
    vertexGroupIsomOfMap f = vertexGroupIsomOfMap g :=
  forall_comm_vertexGroup_iff.mp comm_vertexGroup_singleObj_int f g

/-- Negative `[Nontrivial]` witness on `SingleObj (Equiv.Perm (Fin 3))`: the vertex group of the
classifying groupoid of `S_3` is noncommutative (`swap 0 1` and `swap 1 2` do not commute). -/
theorem not_forall_comm_vertexGroup_singleObj_perm_fin_three :
    ¬ ∀ (x : SingleObj (Equiv.Perm (Fin 3))) (γ δ : x ⟶ x), γ * δ = δ * γ := by
  intro h
  let α : SingleObj.star (Equiv.Perm (Fin 3)) ⟶ SingleObj.star (Equiv.Perm (Fin 3)) :=
    Equiv.swap (0 : Fin 3) 1
  let β : SingleObj.star (Equiv.Perm (Fin 3)) ⟶ SingleObj.star (Equiv.Perm (Fin 3)) :=
    Equiv.swap (1 : Fin 3) 2
  have h12 : α * β = β * α := h (SingleObj.star _) α β
  rw [vertexGroup_mul, vertexGroup_mul, SingleObj.comp_as_mul, SingleObj.comp_as_mul] at h12
  have heval : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) 0 =
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) 0 :=
    Equiv.Perm.ext_iff.mp h12 0
  revert heval
  decide

/-- Negative `[Nontrivial]` witness on `SingleObj (Equiv.Perm (Fin 3))`: conjugation between vertex
groups depends nontrivially on the chosen arrow. -/
theorem exists_vertexGroupIsomOfMap_ne_singleObj_perm_fin_three :
    ∃ (x y : SingleObj (Equiv.Perm (Fin 3))) (f g : x ⟶ y),
      vertexGroupIsomOfMap f ≠ vertexGroupIsomOfMap g := by
  by_contra hall
  push Not at hall
  exact not_forall_comm_vertexGroup_singleObj_perm_fin_three
    (forall_comm_vertexGroup_iff.mpr fun {x y} f g ↦ hall x y f g)

end AbelianIsotropyWitnesses

end Groupoid

/-! ### 2. Two-Sided Hom-Bitorsor Structure and Equicardinality -/

namespace End

/-- In any category `C`, the left `(End x)ᵐᵒᵖ`-action by precomposition (`γ • f = γ.unop.asHom ≫ f`)
and the right `End y`-action by postcomposition (`r • f = f ≫ r.asHom`) on `x ⟶ y` commute by
categorical associativity. -/
instance instSMulCommClassLeftRight {C : Type u} [Category.{v} C] {x y : C} :
    SMulCommClass (End x)ᵐᵒᵖ (End y) (x ⟶ y) where
  smul_comm γ r f := (Category.assoc γ.unop.asHom f r.asHom).symm

/-- Left torsor division on a hom-set `x ⟶ y` in a groupoid `G` under `(End x)ᵐᵒᵖ`, sending
`f, g : x ⟶ y` to `MulOpposite.op (.of (f ≫ Groupoid.inv g))` so that `(f /ₛ g) • g = f`. Defined
as an `@[instance_reducible] def` to avoid an `outParam` `SDiv ?G (x ⟶ y)` diamond with `TauCeti`'s
right division `End.sdivRight`. -/
@[instance_reducible]
def sdivLeft {G : Type u} [Groupoid.{v} G] {x y : G} : SDiv (End x)ᵐᵒᵖ (x ⟶ y) where
  sdiv f g := MulOpposite.op (.of (f ≫ Groupoid.inv g))

theorem sdivLeft_def {G : Type u} [Groupoid.{v} G] {x y : G} :
    (sdivLeft (x := x) (y := y)).sdiv = fun f g ↦ MulOpposite.op (.of (f ≫ Groupoid.inv g)) := rfl

@[simp, grind =]
theorem sdivLeft_sdiv {G : Type u} [Groupoid.{v} G] {x y : G} (f g : x ⟶ y) :
    sdivLeft.sdiv f g = MulOpposite.op (.of (f ≫ CategoryTheory.inv g)) :=
  congrArg (fun h ↦ MulOpposite.op (End.of (f ≫ h))) (Groupoid.inv_eq_inv g)

/-- Underlying arrow of `End.sdivLeft.sdiv f g` in `x ⟶ x`. -/
@[grind =]
theorem sdivLeft_unop_asHom {G : Type u} [Groupoid.{v} G] {x y : G} (f g : x ⟶ y) :
    (sdivLeft.sdiv f g).unop.asHom = f ≫ CategoryTheory.inv g :=
  congrArg (f ≫ ·) (Groupoid.inv_eq_inv g)

/-- Whenever `x ⟶ y` is nonempty in a groupoid `G`, precomposition makes `x ⟶ y` a torsor under
`(End x)ᵐᵒᵖ` with division `End.sdivLeft`. Together with `End.torsorRight` and
`End.instSMulCommClassLeftRight`, this exhibits `x ⟶ y` as a two-sided `((End x)ᵐᵒᵖ, End y)`
bitorsor. -/
@[instance_reducible]
def torsorLeft {G : Type u} [Groupoid.{v} G] {x y : G} [Nonempty (x ⟶ y)] :
    Torsor (End x)ᵐᵒᵖ (x ⟶ y) where
  __ := sdivLeft
  sdiv_smul' f g := by
    change (f ≫ Groupoid.inv g) ≫ g = f
    simp
  smul_sdiv' γ g := by
    apply MulOpposite.unop_injective
    ext
    change (γ.unop.asHom ≫ g) ≫ Groupoid.inv g = γ.unop.asHom
    simp

end End

namespace Groupoid

section HomBitorsor

variable {G : Type u} [Groupoid.{v} G] {x y : G}

/-- Any chosen arrow `f₀ : x ⟶ y` in a groupoid induces an explicit `(End x)ᵐᵒᵖ`-equivariant
bijection `(End x)ᵐᵒᵖ ≃ (x ⟶ y)` sending `γ` to `γ.unop.asHom ≫ f₀` with inverse sending `f` to
`MulOpposite.op (.of (f ≫ Groupoid.inv f₀))`. -/
def homEquivEndLeft (f₀ : x ⟶ y) : (End x)ᵐᵒᵖ ≃ (x ⟶ y) where
  toFun γ := γ.unop.asHom ≫ f₀
  invFun f := MulOpposite.op (.of (f ≫ Groupoid.inv f₀))
  left_inv γ := by
    apply MulOpposite.unop_injective
    ext
    simp
  right_inv f := by simp

theorem homEquivEndLeft_def (f₀ : x ⟶ y) :
    homEquivEndLeft f₀ =
      { toFun := fun γ ↦ γ.unop.asHom ≫ f₀
        invFun := fun f ↦ MulOpposite.op (.of (f ≫ Groupoid.inv f₀))
        left_inv := fun _ ↦ by apply MulOpposite.unop_injective; ext; simp
        right_inv := fun _ ↦ by simp } := rfl

@[simp, grind =]
theorem homEquivEndLeft_apply (f₀ : x ⟶ y) (γ : (End x)ᵐᵒᵖ) :
    homEquivEndLeft f₀ γ = γ.unop.asHom ≫ f₀ := rfl

@[simp, grind =]
theorem homEquivEndLeft_symm_apply (f₀ f : x ⟶ y) :
    (homEquivEndLeft f₀).symm f = MulOpposite.op (.of (f ≫ CategoryTheory.inv f₀)) :=
  congrArg (fun h ↦ MulOpposite.op (End.of (f ≫ h))) (inv_eq_inv f₀)

/-- `homEquivEndLeft f₀` is equivariant for left multiplication in `(End x)ᵐᵒᵖ` and the left
precomposition action on `x ⟶ y`. -/
theorem homEquivEndLeft_smul (f₀ : x ⟶ y) (γ δ : (End x)ᵐᵒᵖ) :
    homEquivEndLeft f₀ (γ • δ) = γ • homEquivEndLeft f₀ δ :=
  Category.assoc γ.unop.asHom δ.unop.asHom f₀

/-- `homEquivEndLeft f₀` agrees with the torsor trivialization `Equiv.smulConst f₀` associated to
`End.torsorLeft`. -/
theorem homEquivEndLeft_eq_smulConst (f₀ : x ⟶ y) :
    homEquivEndLeft f₀ =
      @Equiv.smulConst (End x)ᵐᵒᵖ (x ⟶ y) _ (@End.torsorLeft _ _ _ _ ⟨f₀⟩) f₀ := rfl

/-- Any chosen arrow `f₀ : x ⟶ y` in a groupoid induces an explicit `End y`-equivariant bijection
`End y ≃ (x ⟶ y)` sending `r` to `f₀ ≫ r.asHom` with inverse sending `f` to
`.of (Groupoid.inv f₀ ≫ f)`. -/
def homEquivEndRight (f₀ : x ⟶ y) : End y ≃ (x ⟶ y) where
  toFun r := f₀ ≫ r.asHom
  invFun f := .of (Groupoid.inv f₀ ≫ f)
  left_inv r := by ext; simp
  right_inv f := by simp

theorem homEquivEndRight_def (f₀ : x ⟶ y) :
    homEquivEndRight f₀ =
      { toFun := fun r ↦ f₀ ≫ r.asHom
        invFun := fun f ↦ .of (Groupoid.inv f₀ ≫ f)
        left_inv := fun _ ↦ by ext; simp
        right_inv := fun _ ↦ by simp } := rfl

@[simp, grind =]
theorem homEquivEndRight_apply (f₀ : x ⟶ y) (r : End y) :
    homEquivEndRight f₀ r = f₀ ≫ r.asHom := rfl

@[simp, grind =]
theorem homEquivEndRight_symm_apply (f₀ f : x ⟶ y) :
    (homEquivEndRight f₀).symm f = .of (CategoryTheory.inv f₀ ≫ f) :=
  congrArg (fun h ↦ End.of (h ≫ f)) (inv_eq_inv f₀)

/-- `homEquivEndRight f₀` is equivariant for left multiplication in `End y` and the right
postcomposition action on `x ⟶ y`. -/
theorem homEquivEndRight_smul (f₀ : x ⟶ y) (r s : End y) :
    homEquivEndRight f₀ (r • s) = r • homEquivEndRight f₀ s :=
  (Category.assoc f₀ s.asHom r.asHom).symm

/-- Conjugation intertwining identity between left and right hom-set trivializations along
`f₀ : x ⟶ y`: `γ.unop.asHom ≫ f₀ = f₀ ≫ (endConjOfHom f₀ γ.unop).asHom`. -/
theorem homEquivEndLeft_eq_homEquivEndRight_endConjOfHom (f₀ : x ⟶ y) (γ : (End x)ᵐᵒᵖ) :
    homEquivEndLeft f₀ γ = homEquivEndRight f₀ (endConjOfHom f₀ γ.unop) := by
  simp

/-- At any vertex `x` of a groupoid, `Aut x` and `x ⟶ x` have the same `Cardinal.mk`. -/
@[simp, grind =]
theorem cardinal_mk_aut_eq (x : G) : Cardinal.mk (Aut x) = Cardinal.mk (x ⟶ x) :=
  Cardinal.mk_congr ((autMulEquivEnd x).toEquiv.trans End.homEquiv)

/-- At any vertex `x` of a groupoid, `End x` and `x ⟶ x` have the same `Cardinal.mk`. -/
@[simp, grind =]
theorem cardinal_mk_end_eq (x : G) : Cardinal.mk (End x) = Cardinal.mk (x ⟶ x) :=
  Cardinal.mk_congr End.homEquiv

/-- At any vertex `x` of a groupoid, `Aut x` and `x ⟶ x` have the same `Nat.card`. -/
@[simp, grind =]
theorem natCard_aut_eq (x : G) : Nat.card (Aut x) = Nat.card (x ⟶ x) :=
  Nat.card_congr ((autMulEquivEnd x).toEquiv.trans End.homEquiv)

/-- At any vertex `x` of a groupoid, `End x` and `x ⟶ x` have the same `Nat.card`. -/
@[simp, grind =]
theorem natCard_end_eq (x : G) : Nat.card (End x) = Nat.card (x ⟶ x) :=
  Nat.card_congr End.homEquiv

/-- Whenever `Nonempty (x ⟶ y)` in a groupoid `G`, the `Cardinal.mk` cardinalities of `x ⟶ y`,
`x ⟶ x`, `End x`, `Aut x`, `y ⟶ y`, `End y`, and `Aut y` all coincide. -/
theorem cardinal_mk_hom_eq_of_nonempty (hxy : Nonempty (x ⟶ y)) :
    Cardinal.mk (x ⟶ y) = Cardinal.mk (x ⟶ x) ∧
      Cardinal.mk (x ⟶ y) = Cardinal.mk (End x) ∧
      Cardinal.mk (x ⟶ y) = Cardinal.mk (Aut x) ∧
      Cardinal.mk (x ⟶ y) = Cardinal.mk (y ⟶ y) ∧
      Cardinal.mk (x ⟶ y) = Cardinal.mk (End y) ∧
      Cardinal.mk (x ⟶ y) = Cardinal.mk (Aut y) := by
  obtain ⟨f₀⟩ := hxy
  have hEx : Cardinal.mk (x ⟶ y) = Cardinal.mk (End x) :=
    Cardinal.mk_congr ((homEquivEndLeft f₀).symm.trans MulOpposite.opEquiv.symm)
  have hEy : Cardinal.mk (x ⟶ y) = Cardinal.mk (End y) :=
    Cardinal.mk_congr (homEquivEndRight f₀).symm
  exact ⟨hEx.trans (cardinal_mk_end_eq x), hEx,
    hEx.trans ((cardinal_mk_end_eq x).trans (cardinal_mk_aut_eq x).symm),
    hEy.trans (cardinal_mk_end_eq y), hEy,
    hEy.trans ((cardinal_mk_end_eq y).trans (cardinal_mk_aut_eq y).symm)⟩

/-- Whenever `Nonempty (x ⟶ y)` in a groupoid `G`, the `Nat.card` cardinalities of `x ⟶ y`,
`x ⟶ x`, `End x`, `Aut x`, `y ⟶ y`, `End y`, and `Aut y` all coincide. -/
theorem natCard_hom_eq_of_nonempty (hxy : Nonempty (x ⟶ y)) :
    Nat.card (x ⟶ y) = Nat.card (x ⟶ x) ∧
      Nat.card (x ⟶ y) = Nat.card (End x) ∧
      Nat.card (x ⟶ y) = Nat.card (Aut x) ∧
      Nat.card (x ⟶ y) = Nat.card (y ⟶ y) ∧
      Nat.card (x ⟶ y) = Nat.card (End y) ∧
      Nat.card (x ⟶ y) = Nat.card (Aut y) := by
  obtain ⟨f₀⟩ := hxy
  have hEx : Nat.card (x ⟶ y) = Nat.card (End x) :=
    Nat.card_congr ((homEquivEndLeft f₀).symm.trans MulOpposite.opEquiv.symm)
  have hEy : Nat.card (x ⟶ y) = Nat.card (End y) :=
    Nat.card_congr (homEquivEndRight f₀).symm
  exact ⟨hEx.trans (natCard_end_eq x), hEx,
    hEx.trans ((natCard_end_eq x).trans (natCard_aut_eq x).symm),
    hEy.trans (natCard_end_eq y), hEy,
    hEy.trans ((natCard_end_eq y).trans (natCard_aut_eq y).symm)⟩

end HomBitorsor

/-! ### 3. Connectedness, Skeletality, Discreteness, and Skeletal Component Decomposition -/

section ConnectedSkeletal

/-- A category `G` satisfying `[IsGroupoid G]` is preconnected if and only if every hom-set `x ⟶ y`
is nonempty. -/
theorem isPreconnected_iff_forall_nonempty_hom (G : Type u) [Category.{v} G] [IsGroupoid G] :
    IsPreconnected G ↔ ∀ x y : G, Nonempty (x ⟶ y) :=
  ⟨fun _ x y ↦
     PaperLib.CategoryTheory.Groupoid.zigzag_iff_nonempty_hom.mp (isPreconnected_zigzag x y),
   fun h ↦ zigzag_isPreconnected fun x y ↦
     PaperLib.CategoryTheory.Groupoid.zigzag_iff_nonempty_hom.mpr (h x y)⟩

/-- A category `G` satisfying `[IsGroupoid G]` is preconnected if and only if any two objects of
`G` are isomorphic. -/
theorem isPreconnected_iff_forall_isIsomorphic (G : Type u) [Category.{v} G] [IsGroupoid G] :
    IsPreconnected G ↔ ∀ x y : G, IsIsomorphic x y :=
  (isPreconnected_iff_forall_nonempty_hom G).trans <|
    forall₂_congr fun _ _ ↦ ⟨fun ⟨f⟩ ↦ ⟨asIso f⟩, fun ⟨e⟩ ↦ ⟨e.hom⟩⟩

/-- Five equivalent characterizations of connectedness for a groupoid `G`:
(1) `IsConnected G`;
(2) `ConnectedComponents G` has a unique element;
(3) the quotient `Quotient (isIsomorphicSetoid G)` of isomorphism classes has a unique element;
(4) there exists a basepoint `x₀ : G` admitting a morphism to every object `x : G`;
(5) `G` is equivalent to `SingleObj H` for some group `H` in the morphism universe `Type v`. -/
theorem isConnected_tfae (G : Type u) [Groupoid.{v} G] :
    List.TFAE
      [ IsConnected G,
        Nonempty (Unique (ConnectedComponents G)),
        Nonempty (Unique (_root_.Quotient (isIsomorphicSetoid G))),
        ∃ x₀ : G, ∀ x : G, Nonempty (x₀ ⟶ x),
        ∃ (H : Type v) (instH : Group H),
          Nonempty (@Equivalence (SingleObj H) G (@SingleObj.category H instH.toMonoid) _) ] := by
  tfae_have 1 → 2
  | hconn =>
    (PaperLib.CategoryTheory.isConnected_iff_nonempty_unique_connectedComponents G).mp hconn
  tfae_have 2 → 3
  | ⟨u⟩ => by
    obtain ⟨x₀, hx₀⟩ := _root_.Quotient.exists_rep u.default
    refine ⟨{ default := _root_.Quotient.mk (isIsomorphicSetoid G) x₀
              uniq := fun q ↦ ?_ }⟩
    obtain ⟨x, rfl⟩ := _root_.Quotient.exists_rep q
    have hzig : Zigzag x x₀ := _root_.Quotient.exact ((u.uniq _).trans hx₀.symm)
    obtain ⟨f⟩ := PaperLib.CategoryTheory.Groupoid.zigzag_iff_nonempty_hom.mp hzig
    exact _root_.Quotient.sound ⟨asIso f⟩
  tfae_have 3 → 4
  | ⟨u⟩ => by
    obtain ⟨x₀, _⟩ := _root_.Quotient.exists_rep u.default
    refine ⟨x₀, fun x ↦ ?_⟩
    have heq : _root_.Quotient.mk (isIsomorphicSetoid G) x₀ =
        _root_.Quotient.mk (isIsomorphicSetoid G) x := Subsingleton.elim _ _
    obtain ⟨e⟩ := _root_.Quotient.exact heq
    exact ⟨e.hom⟩
  tfae_have 4 → 5
  | ⟨x₀, hconn⟩ => ⟨End x₀, inferInstance, ⟨TauCeti.Groupoid.singleObjEquivalence x₀ hconn⟩⟩
  tfae_have 5 → 1
  | ⟨H, _, ⟨e⟩⟩ => by
    have : Nonempty (SingleObj H) := ⟨SingleObj.star H⟩
    have : Subsingleton (SingleObj H) := inferInstance
    have : IsConnected (SingleObj H) := inferInstance
    exact isConnected_of_equivalent e
  tfae_finish

/-- A groupoid `G` is `Skeletal` (isomorphic objects are equal) if and only if it is
`Groupoid.IsTotallyDisconnected` (every morphism `f : x ⟶ y` satisfies `x = y`). -/
theorem skeletal_iff_isTotallyDisconnected (G : Type u) [Groupoid.{v} G] :
    Skeletal G ↔ IsTotallyDisconnected G :=
  ⟨fun h _ _ f ↦ h ⟨(isoEquivHom _ _).symm f⟩, fun h _ _ ⟨e⟩ ↦ h _ _ e.hom⟩

/-- A groupoid `G` is both thin (`Quiver.IsThin G`) and skeletal (`Skeletal G`) if and only if `G`
is a discrete category (`IsDiscrete G`). -/
theorem isThin_and_skeletal_iff_isDiscrete (G : Type u) [Groupoid.{v} G] :
    (Quiver.IsThin G ∧ Skeletal G) ↔ IsDiscrete G :=
  ⟨fun ⟨hthin, hskel⟩ ↦
    { subsingleton := fun x y ↦ hthin x y
      eq_of_hom := fun f ↦ hskel ⟨(isoEquivHom _ _).symm f⟩ },
   fun h ↦ ⟨fun x y ↦ h.subsingleton x y, fun _ _ ⟨e⟩ ↦ h.eq_of_hom e.hom⟩⟩

/-- Canonical identity-on-objects functor `Discrete G ⥤ G` from the discrete groupoid on the
objects of `G` into `G`. -/
def fromDiscrete (G : Type u) [Groupoid.{v} G] : Discrete G ⥤ G :=
  Discrete.functor id

theorem fromDiscrete_def (G : Type u) [Groupoid.{v} G] :
    fromDiscrete G = Discrete.functor id := rfl

@[simp, grind =]
theorem fromDiscrete_obj (G : Type u) [Groupoid.{v} G] (x : Discrete G) :
    (fromDiscrete G).obj x = x.as := rfl

@[simp, grind =]
theorem fromDiscrete_map_id (G : Type u) [Groupoid.{v} G] (x : Discrete G) :
    (fromDiscrete G).map (𝟙 x) = 𝟙 x.as := rfl

/-- `fromDiscrete G : Discrete G ⥤ G` is always faithful. -/
instance instFaithfulFromDiscrete (G : Type u) [Groupoid.{v} G] : (fromDiscrete G).Faithful where
  map_injective _ := Subsingleton.elim _ _

/-- `fromDiscrete G : Discrete G ⥤ G` is always essentially surjective. -/
instance instEssSurjFromDiscrete (G : Type u) [Groupoid.{v} G] : (fromDiscrete G).EssSurj where
  mem_essImage x := ⟨⟨x⟩, ⟨Iso.refl x⟩⟩

/-- `fromDiscrete G : Discrete G ⥤ G` is an equivalence of categories if and only if `G` is both
thin and skeletal. -/
theorem isEquivalence_fromDiscrete_iff (G : Type u) [Groupoid.{v} G] :
    (fromDiscrete G).IsEquivalence ↔ Quiver.IsThin G ∧ Skeletal G := by
  constructor
  · intro heq
    have hthin : Quiver.IsThin G := fun x y ↦
      @Equiv.subsingleton _ _
        ((fromDiscrete G).asEquivalence.fullyFaithfulFunctor.homEquiv (X := ⟨x⟩) (Y := ⟨y⟩)).symm
        inferInstance
    have hskel : Skeletal G := fun x y ⟨e⟩ ↦ by
      obtain ⟨f, _⟩ := heq.full.map_surjective (X := ⟨x⟩) (Y := ⟨y⟩) e.hom
      exact Discrete.eq_of_hom f
    exact ⟨hthin, hskel⟩
  · rintro ⟨hthin, hskel⟩
    have hfull : (fromDiscrete G).Full :=
      { map_surjective := fun {x y} (f : x.as ⟶ y.as) ↦
          ⟨Discrete.eqToHom (hskel ⟨(isoEquivHom x.as y.as).symm f⟩),
            (hthin x.as y.as).elim _ _⟩ }
    exact { }

/-- For a small groupoid `G : Type u` (`[Groupoid.{u} G]`), the morphism
`Grpd.of (Discrete G) ⟶ Grpd.of G` in `Grpd` given by `fromDiscrete G` is an isomorphism in `Grpd`
if and only if `G` is both thin and skeletal. -/
theorem isIso_grpd_fromDiscrete_iff (G : Type u) [Groupoid.{u} G] :
    IsIso (X := Grpd.of (Discrete G)) (Y := Grpd.of G) (fromDiscrete G) ↔
      Quiver.IsThin G ∧ Skeletal G := by
  constructor
  · intro hiso
    let e : Grpd.of (Discrete G) ≅ Grpd.of G :=
      @asIso _ _ (Grpd.of (Discrete G)) (Grpd.of G) (fromDiscrete G) hiso
    have heqv : (fromDiscrete G).IsEquivalence :=
      (CategoryTheory.Equivalence.mk e.hom e.inv (eqToIso e.hom_inv_id.symm)
        (eqToIso e.inv_hom_id)).isEquivalence_functor
    exact (isEquivalence_fromDiscrete_iff G).mp heqv
  · rintro ⟨hthin, hskel⟩
    let invF : G ⥤ Discrete G :=
      { obj := Discrete.mk
        map := fun {x y} f ↦ Discrete.eqToHom (hskel ⟨(isoEquivHom x y).symm f⟩) }
    refine ⟨⟨invF, ?_, ?_⟩⟩
    · change fromDiscrete G ⋙ invF = 𝟭 (Discrete G)
      exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
    · change invF ⋙ fromDiscrete G = 𝟭 G
      exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun x y _ ↦ (hthin x y).elim _ _)

end ConnectedSkeletal

end Groupoid

/-! ### 4. Regime-Separation Witnesses and Skeletal Component Decomposition -/

/-- Canonical `Groupoid` structure on `Codiscrete X` complementing `TauCeti`'s
`Codiscrete.isGroupoid`, with `Groupoid.inv _ = ()`. -/
instance Codiscrete.instGroupoid (X : Type u) : Groupoid.{0} (Codiscrete X) where
  inv _ := ()

namespace Groupoid

section RegimeSeparationWitnesses

open scoped PaperLib.CategoryTheory.Codiscrete

/-- `[Nontrivial]` witness on `Discrete Bool`: `Discrete Bool` is simultaneously thin, skeletal,
and discrete, and `fromDiscrete (Discrete Bool)` is an isomorphism in `Grpd`. -/
theorem isDiscrete_discrete_bool :
    Quiver.IsThin (Discrete Bool) ∧ Skeletal (Discrete Bool) ∧ IsDiscrete (Discrete Bool) ∧
      IsIso (X := Grpd.of (Discrete (Discrete Bool))) (Y := Grpd.of (Discrete Bool))
        (fromDiscrete (Discrete Bool)) := by
  have hskel : Skeletal (Discrete Bool) := fun _ _ ⟨e⟩ ↦ Discrete.ext (Discrete.eq_of_hom e.hom)
  exact ⟨inferInstance, hskel, inferInstance,
    (isIso_grpd_fromDiscrete_iff (Discrete Bool)).mpr ⟨inferInstance, hskel⟩⟩

/-- `[Nontrivial]` witness on `Codiscrete Bool`: the pair groupoid on `Bool` is thin and connected,
but neither skeletal nor discrete. -/
theorem isThin_and_not_skeletal_codiscrete_bool :
    Quiver.IsThin (Codiscrete Bool) ∧ IsConnected (Codiscrete Bool) ∧
      ¬ Skeletal (Codiscrete Bool) ∧ ¬ IsDiscrete (Codiscrete Bool) := by
  have hnskel : ¬ Skeletal (Codiscrete Bool) := fun hskel ↦ by
    have heq : (Codiscrete.mk true : Codiscrete Bool) = Codiscrete.mk false :=
      hskel ⟨Codiscrete.iso _ _⟩
    cases heq
  exact ⟨inferInstance, inferInstance, hnskel, fun hdisc ↦
    hnskel ((isThin_and_skeletal_iff_isDiscrete (Codiscrete Bool)).mpr hdisc).2⟩

/-- `[Nontrivial]` witness on `SingleObj (Multiplicative (ZMod 2))`: the classifying groupoid of
`ℤ / 2ℤ` has a nontrivial morphism type and is skeletal and connected, but neither thin nor
discrete. -/
theorem skeletal_and_not_isThin_singleObj_zmod_two :
    Skeletal (SingleObj (Multiplicative (ZMod 2))) ∧
      IsConnected (SingleObj (Multiplicative (ZMod 2))) ∧
      ¬ Quiver.IsThin (SingleObj (Multiplicative (ZMod 2))) ∧
      ¬ IsDiscrete (SingleObj (Multiplicative (ZMod 2))) := by
  have hskel : Skeletal (SingleObj (Multiplicative (ZMod 2))) := fun x y _ ↦ Subsingleton.elim x y
  have hnthin : ¬ Quiver.IsThin (SingleObj (Multiplicative (ZMod 2))) := fun hthin ↦ by
    have hsub := hthin (SingleObj.star _) (SingleObj.star _)
    have h01 : (Multiplicative.ofAdd (0 : ZMod 2) :
        SingleObj.star (Multiplicative (ZMod 2)) ⟶ SingleObj.star _) =
        Multiplicative.ofAdd (1 : ZMod 2) := hsub.elim _ _
    have hne : (0 : ZMod 2) = 1 := Multiplicative.ofAdd.injective h01
    revert hne
    decide
  exact ⟨hskel, inferInstance, hnthin, fun hdisc ↦
    hnthin ((isThin_and_skeletal_iff_isDiscrete _).mpr hdisc).1⟩

end RegimeSeparationWitnesses

section SkeletalComponentDecomposition

open scoped PaperLib.CategoryTheory.Sigma

variable {G : Type u} [Groupoid.{v} G]

/-- Given a choice of representative `rep c : c.Component` for each connected component
`c : ConnectedComponents G`, summing `TauCeti.Groupoid.singleObjFunctor (rep c).obj` across `c`
defines a functor `(Σ c : ConnectedComponents G, SingleObj (End (rep c).obj)) ⥤ G`. -/
def skeletalComponentFunctor (rep : ∀ c : ConnectedComponents G, c.Component) :
    (Σ c : ConnectedComponents G, SingleObj (End (rep c).obj)) ⥤ G :=
  Sigma.desc fun c ↦ TauCeti.Groupoid.singleObjFunctor (rep c).obj

theorem skeletalComponentFunctor_def (rep : ∀ c : ConnectedComponents G, c.Component) :
    skeletalComponentFunctor rep =
      Sigma.desc fun c ↦ TauCeti.Groupoid.singleObjFunctor (rep c).obj := rfl

@[simp, grind =]
theorem skeletalComponentFunctor_obj (rep : ∀ c : ConnectedComponents G, c.Component)
    (c : ConnectedComponents G) (u : SingleObj (End (rep c).obj)) :
    (skeletalComponentFunctor rep).obj ⟨c, u⟩ = (rep c).obj := rfl

@[simp, grind =]
theorem skeletalComponentFunctor_map_mk (rep : ∀ c : ConnectedComponents G, c.Component)
    {c : ConnectedComponents G}
    (r : (SingleObj.star (End (rep c).obj) : SingleObj (End (rep c).obj)) ⟶
      SingleObj.star (End (rep c).obj)) :
    (skeletalComponentFunctor rep).map
        (Sigma.SigmaHom.mk (C := fun d ↦ SingleObj (End (rep d).obj)) (i := c) r) =
      r.asHom := rfl

/-- `skeletalComponentFunctor rep` is full on morphisms. -/
instance instFullSkeletalComponentFunctor (rep : ∀ c : ConnectedComponents G, c.Component) :
    (skeletalComponentFunctor rep).Full where
  map_surjective {u v} f := by
    rcases u with ⟨c₁, ⟨⟩⟩
    rcases v with ⟨c₂, ⟨⟩⟩
    have hc : c₁ = c₂ := by
      rw [← (rep c₁).property, ← (rep c₂).property]
      exact _root_.Quotient.sound' (Zigzag.of_hom f)
    subst hc
    exact ⟨Sigma.SigmaHom.mk (.of f), rfl⟩

/-- `skeletalComponentFunctor rep` is faithful on morphisms. -/
instance instFaithfulSkeletalComponentFunctor (rep : ∀ c : ConnectedComponents G, c.Component) :
    (skeletalComponentFunctor rep).Faithful where
  map_injective {_ _} f₁ f₂ h := by
    rcases f₁ with ⟨g₁⟩
    rcases f₂ with ⟨g₂⟩
    exact congrArg Sigma.SigmaHom.mk (End.ext h)

/-- `skeletalComponentFunctor rep` is essentially surjective on objects. -/
instance instEssSurjSkeletalComponentFunctor (rep : ∀ c : ConnectedComponents G, c.Component) :
    (skeletalComponentFunctor rep).EssSurj where
  mem_essImage x := by
    let c := ConnectedComponents.mk x
    have hzig : Zigzag (rep c).obj x := _root_.Quotient.exact' (rep c).property
    obtain ⟨f⟩ := PaperLib.CategoryTheory.Groupoid.zigzag_iff_nonempty_hom.mp hzig
    exact ⟨⟨c, SingleObj.star _⟩, ⟨(isoEquivHom _ _).symm f⟩⟩

/-- `skeletalComponentFunctor rep` is an equivalence of categories. -/
instance instIsEquivalenceSkeletalComponentFunctor
    (rep : ∀ c : ConnectedComponents G, c.Component) :
    (skeletalComponentFunctor rep).IsEquivalence where

/-- Explicit equivalence of groupoids
`(Σ c : ConnectedComponents G, SingleObj (End (rep c).obj)) ≌ G` associated to any choice of
component representatives `rep : ∀ c : ConnectedComponents G, c.Component`. -/
noncomputable def skeletalComponentEquivalenceOfRep
    (rep : ∀ c : ConnectedComponents G, c.Component) :
    (Σ c : ConnectedComponents G, SingleObj (End (rep c).obj)) ≌ G :=
  (skeletalComponentFunctor rep).asEquivalence

theorem skeletalComponentEquivalenceOfRep_def (rep : ∀ c : ConnectedComponents G, c.Component) :
    skeletalComponentEquivalenceOfRep rep = (skeletalComponentFunctor rep).asEquivalence := rfl

@[simp, grind =]
theorem skeletalComponentEquivalenceOfRep_functor
    (rep : ∀ c : ConnectedComponents G, c.Component) :
    (skeletalComponentEquivalenceOfRep rep).functor = skeletalComponentFunctor rep := rfl

/-- Canonical skeletal component decomposition of an arbitrary groupoid `G` using chosen
representatives `Classical.arbitrary c.Component` on each connected component `c`. -/
noncomputable def skeletalComponentEquivalence (G : Type u) [Groupoid.{v} G] :
    (Σ c : ConnectedComponents G,
      SingleObj (End (Classical.arbitrary c.Component).obj)) ≌ G :=
  skeletalComponentEquivalenceOfRep fun c ↦ Classical.arbitrary c.Component

theorem skeletalComponentEquivalence_def (G : Type u) [Groupoid.{v} G] :
    skeletalComponentEquivalence G =
      skeletalComponentEquivalenceOfRep fun c ↦ Classical.arbitrary c.Component := rfl

@[simp, grind =]
theorem skeletalComponentEquivalence_functor (G : Type u) [Groupoid.{v} G] :
    (skeletalComponentEquivalence G).functor =
      skeletalComponentFunctor fun c ↦ Classical.arbitrary c.Component := rfl

/-- For any indexed family of groups `c ↦ End (rep c).obj` over `ConnectedComponents G`, the
disjoint union `Σ c : ConnectedComponents G, SingleObj (End (rep c).obj)` is a skeletal groupoid. -/
theorem skeletal_sigma_singleObj_end (rep : ∀ c : ConnectedComponents G, c.Component) :
    Skeletal (Σ c : ConnectedComponents G, SingleObj (End (rep c).obj)) := by
  rintro ⟨c₁, ⟨⟩⟩ ⟨c₂, ⟨⟩⟩ ⟨e⟩
  have hf : (⟨c₁, SingleObj.star (End (rep c₁).obj)⟩ :
      Σ c : ConnectedComponents G, SingleObj (End (rep c).obj)) ⟶
      ⟨c₂, SingleObj.star (End (rep c₂).obj)⟩ := e.hom
  rcases hf with ⟨_⟩
  rfl

/-- For any choice of representatives `rep : ∀ c : ConnectedComponents G, c.Component`, the
disjoint union `Σ c : ConnectedComponents G, SingleObj (End (rep c).obj)` is totally disconnected.
-/
theorem isTotallyDisconnected_sigma_singleObj_end
    (rep : ∀ c : ConnectedComponents G, c.Component) :
    IsTotallyDisconnected (Σ c : ConnectedComponents G, SingleObj (End (rep c).obj)) :=
  (skeletal_iff_isTotallyDisconnected _).mp (skeletal_sigma_singleObj_end rep)

/-- `skeletalComponentFunctor rep` exhibits
`Σ c : ConnectedComponents G, SingleObj (End (rep c).obj)` as a skeleton (`IsSkeletonOf`) of `G`. -/
theorem isSkeletonOf_skeletalComponentFunctor (rep : ∀ c : ConnectedComponents G, c.Component) :
    IsSkeletonOf G (Σ c : ConnectedComponents G, SingleObj (End (rep c).obj))
      (skeletalComponentFunctor rep) where
  skel := skeletal_sigma_singleObj_end rep

end SkeletalComponentDecomposition

end Groupoid

end CategoryTheory
