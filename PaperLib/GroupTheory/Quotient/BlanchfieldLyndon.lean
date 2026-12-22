module

public import PaperLib.GroupTheory.FreeGroup.FoxCalculus
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Algebra.MonoidAlgebra.RelationModule.Basic

/-!
# The Blanchfield--Lyndon Isomorphism and Relation Module Criteria

This module connects the abelianized relation subgroup $R_{\mathrm{ab}} = R / [R, R]$ of a group
presentation `PresentedGroup S` (regarded as a left $\mathbb{Z}[G]$-module via conjugation) to the
Fox-derivative relation module
`TauCeti.MonoidAlgebra.relationModule ℤ (PresentedGroup S) PresentedGroup.of`,
and establishes algebraic criteria for cyclicity of the relation module and right-cancellation of
$(t - 1)$ in group rings `MonoidAlgebra R G`.

For any group homomorphism $\varphi : E \to G$, the additive abelianized kernel
`MonoidHom.RelationAbelianization φ := Additive (Abelianization φ.ker)` carries a canonical
left action of $E$ by conjugation. Whenever $\varphi$ is surjective (packaged via
`[Fact (Function.Surjective φ)]`, supplied automatically for `PresentedGroup.mk S`), this action
descends to a well-defined left action of $G$ and therefore equips
`MonoidHom.RelationAbelianization φ` with a left $\mathbb{Z}[G]$-module structure.

Specializing to a presentation `PresentedGroup S` on a finite generating type $\alpha$, the
projected Fox derivatives $w \mapsto (\pi_*(\partial w / \partial x_a))_{a \in \alpha}$ descend
from `ker (PresentedGroup.mk S)` to a left $\mathbb{Z}[G]$-linear isomorphism
`PresentedGroup.foxRelationModuleEquiv` onto
`TauCeti.MonoidAlgebra.relationModule ℤ (PresentedGroup S) PresentedGroup.of` (the
Blanchfield--Lyndon / Magnus--Fox theorem), proved directly via a Schreier section inverse.
From this isomorphism we deduce the equivalence of cyclicity (`Module.IsPrincipal`) between the
abelianized relation subgroup and the Fox relation module, prove that right multiplication by
`single t 1 - 1` on `MonoidAlgebra R G` is injective whenever `t : G` has infinite order
(`orderOf t = 0`), and show that for a two-generator family `g : α → G` (`Fintype.card α = 2`)
with `orderOf (g b) = 0`, projection onto the other coordinate `a ≠ b` is injective on
`TauCeti.MonoidAlgebra.relationModule R G g` and identifies it with a left ideal of `R[G]`.

## Main declarations

* `MonoidHom.RelationAbelianization`, `MonoidHom.RelationAbelianization.of`:
  the additive abelianized kernel `Additive (Abelianization φ.ker)` of a group homomorphism
  `φ : E →* G`, its canonical map `of : φ.ker → MonoidHom.RelationAbelianization φ`, and its
  conjugation `DistribMulAction G` and `Module (MonoidAlgebra ℤ G)` structures when
  `[Fact (Function.Surjective φ)]`.
* `PresentedGroup.RelationAbelianization`,
  `PresentedGroup.RelationAbelianization.single_one_smul_of`,
  `PresentedGroup.RelationAbelianization.span_relators_eq_top`:
  the left $\mathbb{Z}[G]$-module $R_{\mathrm{ab}}$ of a presentation `PresentedGroup S`,
  its conjugation action on relators, and generation by the images of `S`.
* `PresentedGroup.foxDerivVec`, `PresentedGroup.foxDerivVec_mem_relationModule`,
  `PresentedGroup.foxRelationModuleHom`, `PresentedGroup.foxRelationModuleEquiv`:
  the projected Fox derivative vector, its membership in the Fox relation module on
  `ker (PresentedGroup.mk S)`, and the Blanchfield--Lyndon $\mathbb{Z}[G]$-linear isomorphism
  `PresentedGroup.RelationAbelianization S ≃ₗ[MonoidAlgebra ℤ (PresentedGroup S)]
  TauCeti.MonoidAlgebra.relationModule ℤ (PresentedGroup S) PresentedGroup.of`.
* `PresentedGroup.isPrincipal_relationAbelianization_iff`,
  `PresentedGroup.isCyclic_relationAbelianization_iff`:
  equivalence of single-generator (`Module.IsPrincipal`) generation between the abelianized
  relation subgroup and the Fox relation module.
* `MonoidAlgebra.mul_single_sub_one_injective_of_orderOf_eq_zero`,
  `MonoidAlgebra.relationModuleProj`,
  `MonoidAlgebra.relationModule_proj_injective_of_orderOf_eq_zero`,
  `MonoidAlgebra.relationModuleProjEquivRange`,
  `MonoidAlgebra.isPrincipal_relationModule_iff_isPrincipal_range_proj`:
  injectivity of right multiplication by `single t 1 - 1` when `orderOf t = 0`, and coordinate
  projection injectivity, left-ideal isomorphism, and cyclicity transfer for two-generator
  relation modules.
* `PresentedGroup.nontrivial_relationAbelianization_commutator_finTwo`,
  `PresentedGroup.isPrincipal_relationAbelianization_commutator_finTwo`,
  `MonoidAlgebra.mul_single_sub_one_not_injective_zmodTwo`:
  concrete `[Nontrivial]` witnesses and a torsion sharpness counterexample.

## References

* Laurent Bartholdi, Martin R. Bridson, Roman Mikhailov, John Nicholson, *Two-generator
  presentations with a relation gap*, arXiv:2610.23637 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped commutatorElement

namespace MonoidHom

section RelationAbelianizationSec

variable {E G : Type*} [Group E] [Group G]

/-- The additive abelianized kernel `Additive (Abelianization φ.ker)` of a group homomorphism
`φ : E →* G`, carrying a left conjugation action of `G` and left `MonoidAlgebra ℤ G`-module
structure whenever `φ` is surjective. -/
@[expose, nolint unusedArguments]
def RelationAbelianization (φ : E →* G) : Type _ :=
  Additive (Group.Abelianization φ.ker)

namespace RelationAbelianization

/-- Definitional unfolding of `MonoidHom.RelationAbelianization`. -/
theorem carrier_def (φ : E →* G) :
    RelationAbelianization φ = Additive (Group.Abelianization φ.ker) := by rfl

/-- Additive commutative group structure on `MonoidHom.RelationAbelianization φ`. -/
instance instAddCommGroup (φ : E →* G) : AddCommGroup (RelationAbelianization φ) :=
  inferInstanceAs (AddCommGroup (Additive (Group.Abelianization φ.ker)))

/-- Canonical map sending an element of `φ.ker` to its additive abelianized class in
`MonoidHom.RelationAbelianization φ`. -/
def of (φ : E →* G) (x : φ.ker) : RelationAbelianization φ :=
  Additive.ofMul (Group.Abelianization.of x)

/-- Definitional unfolding of `MonoidHom.RelationAbelianization.of`. -/
theorem of_def (φ : E →* G) (x : φ.ker) :
    of φ x = Additive.ofMul (Group.Abelianization.of x) := by rfl

/-- `RelationAbelianization.of φ` sends products in `φ.ker` to sums. -/
@[simp, grind =]
theorem of_mul (φ : E →* G) (x y : φ.ker) :
    of φ (x * y) = of φ x + of φ y := by
  rw [of_def, of_def, of_def, map_mul, ofMul_mul]
  rfl

/-- `RelationAbelianization.of φ` sends `1 : φ.ker` to `0`. -/
@[simp, grind =]
theorem of_one (φ : E →* G) : of φ 1 = 0 := by
  rw [of_def, map_one, ofMul_one]
  rfl

/-- `RelationAbelianization.of φ` sends inverses in `φ.ker` to negatives. -/
@[simp, grind =]
theorem of_inv (φ : E →* G) (x : φ.ker) : of φ x⁻¹ = -of φ x := by
  rw [of_def, of_def, map_inv, ofMul_inv]
  rfl

/-- `RelationAbelianization.of φ` kills every commutator in `φ.ker`. -/
@[simp, grind =]
theorem of_commutator (φ : E →* G) (x y : φ.ker) : of φ ⁅x, y⁆ = 0 := by
  rw [commutatorElement_def, of_mul, of_mul, of_mul, of_inv, of_inv]
  abel

/-- Conjugation by an element of `φ.ker` acts trivially after abelianization. -/
@[grind =]
theorem of_conj_ker (φ : E →* G) (k x : φ.ker) : of φ (k * x * k⁻¹) = of φ x := by
  rw [of_mul, of_mul, of_inv]
  abel

/-- `RelationAbelianization.of φ` is surjective. -/
theorem of_surjective (φ : E →* G) : Function.Surjective (of φ) := by
  intro a
  change ∃ x : φ.ker, Additive.ofMul (Group.Abelianization.of x) = a
  obtain ⟨q, rfl⟩ : ∃ q : Group.Abelianization φ.ker, Additive.ofMul q = a :=
    ⟨Additive.toMul a, rfl⟩
  induction q using QuotientGroup.induction_on with
  | H x => exact ⟨x, rfl⟩

/-- Induction principle for `MonoidHom.RelationAbelianization φ`. -/
@[elab_as_elim, induction_eliminator]
theorem induction_on {φ : E →* G} {P : RelationAbelianization φ → Prop}
    (a : RelationAbelianization φ) (h : ∀ x : φ.ker, P (of φ x)) : P a := by
  obtain ⟨x, rfl⟩ := of_surjective φ a
  exact h x

/-- Universal lift of a map `f : φ.ker → A` to an additive homomorphism out of
`MonoidHom.RelationAbelianization φ` whenever `f` converts multiplication to addition. -/
def liftAdd {φ : E →* G} {A : Type*} [AddCommGroup A] (f : φ.ker → A)
    (hmul : ∀ x y : φ.ker, f (x * y) = f x + f y) :
    RelationAbelianization φ →+ A :=
  let fMul : φ.ker →* Multiplicative A :=
    { toFun := fun x ↦ Multiplicative.ofAdd (f x)
      map_one' := by
        have h1 := hmul 1 1
        rw [mul_one] at h1
        have hf1 : f 1 = 0 := left_eq_add.mp h1
        simp [hf1]
      map_mul' := fun x y ↦ by rw [hmul, ofAdd_add] }
  { toFun := fun a ↦ Multiplicative.toAdd (Group.Abelianization.lift fMul (Additive.toMul a))
    map_zero' := by change Multiplicative.toAdd (Group.Abelianization.lift fMul 1) = 0; simp
    map_add' := fun a b ↦ by
      change Multiplicative.toAdd
          (Group.Abelianization.lift fMul (Additive.toMul a * Additive.toMul b)) = _
      rw [map_mul, toAdd_mul] }

/-- Evaluating `RelationAbelianization.liftAdd` on `of φ x` recovers `f x`. -/
@[simp, grind =]
theorem liftAdd_of {φ : E →* G} {A : Type*} [AddCommGroup A] (f : φ.ker → A)
    (hmul : ∀ x y : φ.ker, f (x * y) = f x + f y) (x : φ.ker) :
    liftAdd f hmul (of φ x) = f x := by rfl

/-- Two additive homomorphisms out of `MonoidHom.RelationAbelianization φ` agree if they agree
on `of φ x` for all `x : φ.ker`. -/
@[ext]
theorem addMonoidHom_ext {φ : E →* G} {A : Type*} [AddCommGroup A]
    {f g : RelationAbelianization φ →+ A} (h : ∀ x : φ.ker, f (of φ x) = g (of φ x)) :
    f = g := by
  ext a
  induction a using induction_on with
  | h x => exact h x

private theorem conjNormal_abelianizationCongr_eq_of_map_eq (φ : E →* G) {e₁ e₂ : E}
    (h : φ e₁ = φ e₂) :
    (MulAut.conjNormal e₁ : φ.ker ≃* φ.ker).abelianizationCongr =
      (MulAut.conjNormal e₂ : φ.ker ≃* φ.ker).abelianizationCongr := by
  apply MulEquiv.toMonoidHom_injective
  apply Group.Abelianization.hom_ext
  ext x
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Group.abelianizationCongr_of]
  have hk : e₁ * e₂⁻¹ ∈ φ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
  let k : φ.ker := ⟨e₁ * e₂⁻¹, hk⟩
  have heq : MulAut.conjNormal e₁ x = k * MulAut.conjNormal e₂ x * k⁻¹ := by
    apply Subtype.ext
    simp [k, MulAut.conjNormal_apply, mul_assoc]
  rw [heq, map_mul, map_mul, map_inv, mul_comm (Group.Abelianization.of k), mul_assoc,
    mul_inv_cancel, mul_one]

private theorem conjNormal_abelianizationCongr_one (φ : E →* G) :
    (MulAut.conjNormal (1 : E) : φ.ker ≃* φ.ker).abelianizationCongr = MulEquiv.refl _ := by
  apply MulEquiv.toMonoidHom_injective
  apply Group.Abelianization.hom_ext
  ext x
  simp

private theorem conjNormal_abelianizationCongr_mul (φ : E →* G) (e₁ e₂ : E) :
    (MulAut.conjNormal (e₁ * e₂) : φ.ker ≃* φ.ker).abelianizationCongr =
      ((MulAut.conjNormal e₂ : φ.ker ≃* φ.ker).abelianizationCongr).trans
        (MulAut.conjNormal e₁ : φ.ker ≃* φ.ker).abelianizationCongr := by
  apply MulEquiv.toMonoidHom_injective
  apply Group.Abelianization.hom_ext
  ext x
  simp [map_mul]

section Surjective

variable (φ : E →* G) [Fact (Function.Surjective φ)]

/-- The canonical left conjugation action of `G` on `MonoidHom.RelationAbelianization φ` when
`φ : E →* G` is surjective. -/
noncomputable instance instDistribMulAction :
    DistribMulAction G (RelationAbelianization φ) where
  smul g a :=
    Additive.ofMul
      ((MulAut.conjNormal (Function.surjInv (Fact.out : Function.Surjective φ) g) :
        φ.ker ≃* φ.ker).abelianizationCongr (Additive.toMul a))
  one_smul a := by
    change Additive.ofMul
        ((MulAut.conjNormal (Function.surjInv (Fact.out : Function.Surjective φ) (1 : G)) :
          φ.ker ≃* φ.ker).abelianizationCongr (Additive.toMul a)) = a
    have h1 : φ (Function.surjInv (Fact.out : Function.Surjective φ) (1 : G)) = φ 1 := by
      rw [Function.surjInv_eq (Fact.out : Function.Surjective φ), map_one]
    rw [conjNormal_abelianizationCongr_eq_of_map_eq φ h1, conjNormal_abelianizationCongr_one]
    rfl
  mul_smul g₁ g₂ a := by
    change Additive.ofMul
        ((MulAut.conjNormal (Function.surjInv (Fact.out : Function.Surjective φ) (g₁ * g₂)) :
          φ.ker ≃* φ.ker).abelianizationCongr (Additive.toMul a)) =
      Additive.ofMul
        ((MulAut.conjNormal (Function.surjInv (Fact.out : Function.Surjective φ) g₁) :
          φ.ker ≃* φ.ker).abelianizationCongr
          ((MulAut.conjNormal (Function.surjInv (Fact.out : Function.Surjective φ) g₂) :
            φ.ker ≃* φ.ker).abelianizationCongr (Additive.toMul a)))
    have hm :
        φ (Function.surjInv (Fact.out : Function.Surjective φ) (g₁ * g₂)) =
          φ (Function.surjInv (Fact.out : Function.Surjective φ) g₁ *
            Function.surjInv (Fact.out : Function.Surjective φ) g₂) := by
      rw [map_mul, Function.surjInv_eq (Fact.out : Function.Surjective φ),
        Function.surjInv_eq (Fact.out : Function.Surjective φ),
        Function.surjInv_eq (Fact.out : Function.Surjective φ)]
    rw [conjNormal_abelianizationCongr_eq_of_map_eq φ hm, conjNormal_abelianizationCongr_mul]
    rfl
  smul_zero g := by
    change Additive.ofMul
        ((MulAut.conjNormal (Function.surjInv (Fact.out : Function.Surjective φ) g) :
          φ.ker ≃* φ.ker).abelianizationCongr 1) = 0
    rw [map_one, ofMul_one]
  smul_add g a b := by
    change Additive.ofMul
        ((MulAut.conjNormal (Function.surjInv (Fact.out : Function.Surjective φ) g) :
          φ.ker ≃* φ.ker).abelianizationCongr (Additive.toMul a * Additive.toMul b)) =
      Additive.ofMul
        ((MulAut.conjNormal (Function.surjInv (Fact.out : Function.Surjective φ) g) :
          φ.ker ≃* φ.ker).abelianizationCongr (Additive.toMul a)) +
        Additive.ofMul
          ((MulAut.conjNormal (Function.surjInv (Fact.out : Function.Surjective φ) g) :
            φ.ker ≃* φ.ker).abelianizationCongr (Additive.toMul b))
    rw [map_mul, ofMul_mul]

/-- The `G`-action on `MonoidHom.RelationAbelianization φ` evaluates on `φ e` and `of φ x` as
conjugation by `e`. -/
@[simp, grind =]
theorem smul_of (e : E) (x : φ.ker) :
    φ e • of φ x = of φ (MulAut.conjNormal e x) := by
  have hlift : φ (Function.surjInv (Fact.out : Function.Surjective φ) (φ e)) = φ e :=
    Function.surjInv_eq (Fact.out : Function.Surjective φ) (φ e)
  have hcongr := conjNormal_abelianizationCongr_eq_of_map_eq φ hlift
  change Additive.ofMul
      ((MulAut.conjNormal (Function.surjInv (Fact.out : Function.Surjective φ) (φ e)) :
        φ.ker ≃* φ.ker).abelianizationCongr (Group.Abelianization.of x)) =
    Additive.ofMul (Group.Abelianization.of (MulAut.conjNormal e x))
  rw [hcongr, Group.abelianizationCongr_of]

/-- The `ℤ`-linear `G`-representation underlying the `MonoidAlgebra ℤ G`-module structure on
`MonoidHom.RelationAbelianization φ`. -/
noncomputable def representation :
    Representation ℤ G (RelationAbelianization φ) :=
  Representation.ofDistribMulAction ℤ G (RelationAbelianization φ)

/-- The canonical left `MonoidAlgebra ℤ G`-module structure on
`MonoidHom.RelationAbelianization φ` induced by conjugation when `φ` is surjective. -/
noncomputable instance instModuleMonoidAlgebra :
    Module (MonoidAlgebra ℤ G) (RelationAbelianization φ) :=
  inferInstanceAs (Module (MonoidAlgebra ℤ G) (representation φ).asModule)

/-- Restriction of scalars from `MonoidAlgebra ℤ G` to `ℤ` recovers the intrinsic `ℤ`-module
structure on `MonoidHom.RelationAbelianization φ`. -/
noncomputable instance instIsScalarTowerInt :
    IsScalarTower ℤ (MonoidAlgebra ℤ G) (RelationAbelianization φ) :=
  inferInstanceAs (IsScalarTower ℤ (MonoidAlgebra ℤ G) (representation φ).asModule)

/-- Action of a monomial `MonoidAlgebra.single g c` on `MonoidHom.RelationAbelianization φ`. -/
@[simp, grind =]
theorem single_smul (g : G) (c : ℤ) (a : RelationAbelianization φ) :
    (MonoidAlgebra.single g c : MonoidAlgebra ℤ G) • a = c • (g • a) :=
  (representation φ).single_smul c g a

/-- Action of a group basis element `MonoidAlgebra.single (φ e) 1` on `of φ x` is conjugation by
`e`. -/
@[grind =]
theorem single_one_smul_of (e : E) (x : φ.ker) :
    (MonoidAlgebra.single (φ e) (1 : ℤ) : MonoidAlgebra ℤ G) • of φ x =
      of φ (MulAut.conjNormal e x) := by
  rw [single_smul, one_smul, smul_of]

/-- Action of `MonoidAlgebra.of ℤ G (φ e)` on `of φ x` is conjugation by `e`. -/
@[grind =]
theorem monoidAlgebraOf_smul_of (e : E) (x : φ.ker) :
    MonoidAlgebra.of ℤ G (φ e) • of φ x = of φ (MulAut.conjNormal e x) := by
  rw [MonoidAlgebra.of_apply, single_one_smul_of]

/-- Two `MonoidAlgebra ℤ G`-linear maps out of `MonoidHom.RelationAbelianization φ` agree if they
agree on `of φ x` for all `x : φ.ker`. -/
@[ext]
theorem linearMap_ext {M : Type*} [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M]
    {f g : RelationAbelianization φ →ₗ[MonoidAlgebra ℤ G] M}
    (h : ∀ x : φ.ker, f (of φ x) = g (of φ x)) : f = g := by
  apply LinearMap.toAddMonoidHom_injective
  exact addMonoidHom_ext h

end Surjective

end RelationAbelianization

end RelationAbelianizationSec

end MonoidHom

namespace PresentedGroup

section RelationAbelianizationSec

variable {α : Type*} (S : Set (FreeGroup α))

/-- Surjectivity of `PresentedGroup.mk S` registered as a `Fact` instance for
`MonoidHom.RelationAbelianization`. -/
instance instFactMkSurjective : Fact (Function.Surjective (PresentedGroup.mk S)) :=
  ⟨PresentedGroup.mk_surjective S⟩

/-- The abelianized relation subgroup $R_{\mathrm{ab}} = R / [R, R]$ of the presentation
`PresentedGroup S`, viewed as a left `MonoidAlgebra ℤ (PresentedGroup S)`-module via
conjugation. -/
abbrev RelationAbelianization (S : Set (FreeGroup α)) : Type _ :=
  MonoidHom.RelationAbelianization (PresentedGroup.mk S)

namespace RelationAbelianization

/-- The kernel of `PresentedGroup.mk S` equals `Subgroup.normalClosure S`. -/
theorem ker_mk : (PresentedGroup.mk S).ker = Subgroup.normalClosure S := by
  ext x
  exact PresentedGroup.mk_eq_one_iff

/-- Every relator `r ∈ S` lies in `(PresentedGroup.mk S).ker`. -/
theorem mem_ker_of_mem {S : Set (FreeGroup α)} {r : FreeGroup α} (hr : r ∈ S) :
    r ∈ (PresentedGroup.mk S).ker := by
  rw [MonoidHom.mem_ker]
  exact PresentedGroup.one_of_mem hr

/-- Canonical embedding of a relator `r ∈ S` into `PresentedGroup.RelationAbelianization S`. -/
def ofRelator {S : Set (FreeGroup α)} {r : FreeGroup α} (hr : r ∈ S) :
    RelationAbelianization S :=
  MonoidHom.RelationAbelianization.of (PresentedGroup.mk S) ⟨r, mem_ker_of_mem hr⟩

/-- Definitional unfolding of `PresentedGroup.RelationAbelianization.ofRelator`. -/
theorem ofRelator_def {S : Set (FreeGroup α)} {r : FreeGroup α} (hr : r ∈ S) :
    ofRelator hr =
      MonoidHom.RelationAbelianization.of (PresentedGroup.mk S) ⟨r, mem_ker_of_mem hr⟩ := by rfl

/-- Conjugation formula for `PresentedGroup.RelationAbelianization S`: left multiplication by
`single (mk S w) 1` conjugates `n ∈ ker (mk S)` by `w`. -/
@[grind =]
theorem single_one_smul_of {S : Set (FreeGroup α)} (w : FreeGroup α)
    (n : (PresentedGroup.mk S).ker) :
    (MonoidAlgebra.single (PresentedGroup.mk S w) (1 : ℤ) :
        MonoidAlgebra ℤ (PresentedGroup S)) •
      MonoidHom.RelationAbelianization.of (PresentedGroup.mk S) n =
      MonoidHom.RelationAbelianization.of (PresentedGroup.mk S)
        ⟨w * n * w⁻¹, (PresentedGroup.mk S).normal_ker.conj_mem n.val n.property w⟩ := by
  rw [MonoidHom.RelationAbelianization.single_one_smul_of]
  rfl

/-- The images of the defining relators `r ∈ S` span `PresentedGroup.RelationAbelianization S`
as a left `MonoidAlgebra ℤ (PresentedGroup S)`-module. -/
theorem span_relators_eq_top (S : Set (FreeGroup α)) :
    Submodule.span (MonoidAlgebra ℤ (PresentedGroup S))
        {x : RelationAbelianization S | ∃ (r : FreeGroup α) (hr : r ∈ S), x = ofRelator hr} =
      ⊤ := by
  rw [eq_top_iff]
  intro a _
  induction a using MonoidHom.RelationAbelianization.induction_on with
  | h n =>
    rcases n with ⟨u, hu⟩
    have hu' : u ∈ Subgroup.normalClosure S := (PresentedGroup.mk_eq_one_iff).mp hu
    rw [Subgroup.normalClosure] at hu'
    refine Subgroup.closure_induction
      (p := fun v hv ↦ MonoidHom.RelationAbelianization.of (PresentedGroup.mk S)
        ⟨v, (PresentedGroup.mk_eq_one_iff).mpr (Subgroup.closure_mono
          (by exact fun _ hx ↦ hx) hv)⟩ ∈
        Submodule.span (MonoidAlgebra ℤ (PresentedGroup S))
          {x : RelationAbelianization S | ∃ (r : FreeGroup α) (hr : r ∈ S), x = ofRelator hr})
      ?_ ?_ ?_ ?_ hu'
    · intro x hx
      rw [Group.mem_conjugatesOfSet_iff] at hx
      rcases hx with ⟨r, hr, hconj⟩
      rcases isConj_iff.mp hconj with ⟨w, rfl⟩
      have hmem : ofRelator hr ∈
          Submodule.span (MonoidAlgebra ℤ (PresentedGroup S))
            {x : RelationAbelianization S |
              ∃ (r : FreeGroup α) (hr : r ∈ S), x = ofRelator hr} :=
        Submodule.subset_span ⟨r, hr, rfl⟩
      have hsmul := Submodule.smul_mem _
        (MonoidAlgebra.single (PresentedGroup.mk S w) (1 : ℤ)) hmem
      rw [ofRelator_def, single_one_smul_of] at hsmul
      exact hsmul
    · change MonoidHom.RelationAbelianization.of (PresentedGroup.mk S) 1 ∈ _
      rw [MonoidHom.RelationAbelianization.of_one]
      exact Submodule.zero_mem _
    · intro x y hx hy ihx ihy
      have hsum := Submodule.add_mem _ ihx ihy
      rw [← MonoidHom.RelationAbelianization.of_mul] at hsum
      exact hsum
    · intro x hx ihx
      have hneg := Submodule.neg_mem _ ihx
      rw [← MonoidHom.RelationAbelianization.of_inv] at hneg
      exact hneg

end RelationAbelianization

end RelationAbelianizationSec

section BlanchfieldLyndon

variable {α : Type*} (S : Set (FreeGroup α))

/-- The projected Fox derivative vector `FreeGroup α → (α → MonoidAlgebra ℤ (PresentedGroup S))`,
sending a word `w` to `fun a ↦ π_* (∂w / ∂x_a)` where `π = PresentedGroup.mk S`. -/
noncomputable def foxDerivVec (w : FreeGroup α) :
    α → MonoidAlgebra ℤ (PresentedGroup S) :=
  fun a ↦ MonoidAlgebra.mapDomainRingHom ℤ (PresentedGroup.mk S) (FreeGroup.foxGroupDeriv a w)

/-- Definitional unfolding of `PresentedGroup.foxDerivVec`. -/
theorem foxDerivVec_def (w : FreeGroup α) :
    foxDerivVec S w =
      fun a ↦ MonoidAlgebra.mapDomainRingHom ℤ (PresentedGroup.mk S)
        (FreeGroup.foxGroupDeriv a w) := by rfl

/-- Coordinatewise evaluation of `PresentedGroup.foxDerivVec`. -/
@[simp, grind =]
theorem foxDerivVec_apply (w : FreeGroup α) (a : α) :
    foxDerivVec S w a =
      MonoidAlgebra.mapDomainRingHom ℤ (PresentedGroup.mk S)
        (FreeGroup.foxGroupDeriv a w) := by rfl

/-- `PresentedGroup.foxDerivVec` vanishes on `1`. -/
@[simp, grind =]
theorem foxDerivVec_one : foxDerivVec S 1 = 0 := by
  ext a
  simp [foxDerivVec_apply]

/-- `PresentedGroup.foxDerivVec` on a free generator `FreeGroup.of a` at coordinate `a` is `1`. -/
@[grind =]
theorem foxDerivVec_of_self (a : α) : foxDerivVec S (FreeGroup.of a) a = 1 := by
  simp [foxDerivVec_apply]

/-- `PresentedGroup.foxDerivVec` on a free generator `FreeGroup.of b` vanishes at `a ≠ b`. -/
@[grind =]
theorem foxDerivVec_of_ne {a b : α} (h : b ≠ a) : foxDerivVec S (FreeGroup.of b) a = 0 := by
  simp [foxDerivVec_apply, h]

/-- Cocycle rule for `PresentedGroup.foxDerivVec` on a product `u * v`. -/
@[simp, grind =]
theorem foxDerivVec_mul (u v : FreeGroup α) :
    foxDerivVec S (u * v) =
      foxDerivVec S u +
        (MonoidAlgebra.single (PresentedGroup.mk S u) (1 : ℤ) :
          MonoidAlgebra ℤ (PresentedGroup S)) • foxDerivVec S v := by
  ext a
  simp only [foxDerivVec_apply, FreeGroup.foxGroupDeriv_mul, map_add, map_mul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainRingHom_apply,
    MonoidAlgebra.mapDomain_single]

/-- Inverse rule for `PresentedGroup.foxDerivVec`. -/
@[simp, grind =]
theorem foxDerivVec_inv (w : FreeGroup α) :
    foxDerivVec S w⁻¹ =
      -((MonoidAlgebra.single (PresentedGroup.mk S w⁻¹) (1 : ℤ) :
          MonoidAlgebra ℤ (PresentedGroup S)) • foxDerivVec S w) := by
  ext a
  simp only [foxDerivVec_apply, FreeGroup.foxGroupDeriv_inv, map_mul, map_neg, Pi.neg_apply,
    Pi.smul_apply, smul_eq_mul, neg_mul, MonoidAlgebra.of_apply,
    MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]

/-- On `ker (PresentedGroup.mk S)`, `PresentedGroup.foxDerivVec` is additive. -/
theorem foxDerivVec_mul_of_mem_ker {u : FreeGroup α} (hu : u ∈ (PresentedGroup.mk S).ker)
    (v : FreeGroup α) :
    foxDerivVec S (u * v) = foxDerivVec S u + foxDerivVec S v := by
  rw [foxDerivVec_mul, MonoidHom.mem_ker.mp hu, ← MonoidAlgebra.one_def, one_smul]

/-- On `ker (PresentedGroup.mk S)`, `PresentedGroup.foxDerivVec` is equivariant under conjugation
by any word `w : FreeGroup α`. -/
theorem foxDerivVec_conj_of_mem_ker (w : FreeGroup α) {n : FreeGroup α}
    (hn : n ∈ (PresentedGroup.mk S).ker) :
    foxDerivVec S (w * n * w⁻¹) =
      (MonoidAlgebra.single (PresentedGroup.mk S w) (1 : ℤ) :
        MonoidAlgebra ℤ (PresentedGroup S)) • foxDerivVec S n := by
  ext a
  have hn' :
      MonoidAlgebra.mapDomainRingHom ℤ (PresentedGroup.mk S)
        (MonoidAlgebra.of ℤ (FreeGroup α) n) = 1 := by
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainRingHom_apply,
      MonoidAlgebra.mapDomain_single, MonoidHom.mem_ker.mp hn, ← MonoidAlgebra.one_def]
  rw [foxDerivVec_apply, FreeGroup.map_foxGroupDeriv_conj_of_map_eq_one _ a w n hn',
    Pi.smul_apply, smul_eq_mul, foxDerivVec_apply, MonoidAlgebra.of_apply,
    MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]

/-- Normalized set-theoretic section `s : PresentedGroup S → FreeGroup α` of `PresentedGroup.mk S`
satisfying `s 1 = 1` and `mk S (s g) = g`. -/
private noncomputable def normalizedSection (g : PresentedGroup S) : FreeGroup α :=
  by
    classical
    exact Function.update (Function.surjInv (PresentedGroup.mk_surjective S)) 1 1 g

private theorem normalizedSection_one : normalizedSection S 1 = 1 := by
  classical
  simp [normalizedSection]

private theorem mk_normalizedSection (g : PresentedGroup S) :
    PresentedGroup.mk S (normalizedSection S g) = g := by
  classical
  by_cases hg : g = 1
  · subst hg; simp [normalizedSection]
  · simp [normalizedSection, hg, Function.surjInv_eq (PresentedGroup.mk_surjective S)]

/-- The Schreier generator `s(g) * x_a * s(g * of a)⁻¹ ∈ ker (PresentedGroup.mk S)`. -/
private noncomputable def schreierGen (g : PresentedGroup S) (a : α) :
    (PresentedGroup.mk S).ker :=
  ⟨normalizedSection S g * FreeGroup.of a *
      (normalizedSection S (g * PresentedGroup.of a))⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, mk_normalizedSection, mk_normalizedSection]
    change g * PresentedGroup.of a * (g * PresentedGroup.of a)⁻¹ = 1
    exact mul_inv_cancel _⟩

/-- Auxiliary word-to-kernel element `w * (s (mk S w))⁻¹ ∈ ker (PresentedGroup.mk S)`. -/
private noncomputable def wordToKer (w : FreeGroup α) : (PresentedGroup.mk S).ker :=
  ⟨w * (normalizedSection S (PresentedGroup.mk S w))⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, mk_normalizedSection, mul_inv_cancel]⟩

private theorem foxDerivVec_schreierGen (g : PresentedGroup S) (a : α) :
    foxDerivVec S (schreierGen S g a).val =
      foxDerivVec S (normalizedSection S g) +
        (MonoidAlgebra.single g (1 : ℤ) : MonoidAlgebra ℤ (PresentedGroup S)) •
          foxDerivVec S (FreeGroup.of a) -
        foxDerivVec S (normalizedSection S (g * PresentedGroup.of a)) := by
  change foxDerivVec S
      (normalizedSection S g * FreeGroup.of a *
        (normalizedSection S (g * PresentedGroup.of a))⁻¹) = _
  rw [foxDerivVec_mul, foxDerivVec_mul, foxDerivVec_inv, mk_normalizedSection, map_mul,
    mk_normalizedSection, map_inv, mk_normalizedSection]
  have hcancel :
      (MonoidAlgebra.single (g * PresentedGroup.of a) (1 : ℤ) :
          MonoidAlgebra ℤ (PresentedGroup S)) •
        (-((MonoidAlgebra.single (g * PresentedGroup.of a)⁻¹ (1 : ℤ) :
            MonoidAlgebra ℤ (PresentedGroup S)) •
          foxDerivVec S (normalizedSection S (g * PresentedGroup.of a)))) =
        -foxDerivVec S (normalizedSection S (g * PresentedGroup.of a)) := by
    rw [smul_neg, ← mul_smul, MonoidAlgebra.single_mul_single, mul_inv_cancel, one_mul,
      ← MonoidAlgebra.one_def, one_smul]
  change foxDerivVec S (normalizedSection S g) +
      (MonoidAlgebra.single g (1 : ℤ) : MonoidAlgebra ℤ (PresentedGroup S)) •
        foxDerivVec S (FreeGroup.of a) +
      (MonoidAlgebra.single (g * PresentedGroup.of a) (1 : ℤ) :
          MonoidAlgebra ℤ (PresentedGroup S)) •
        (-((MonoidAlgebra.single (g * PresentedGroup.of a)⁻¹ (1 : ℤ) :
            MonoidAlgebra ℤ (PresentedGroup S)) •
          foxDerivVec S (normalizedSection S (g * PresentedGroup.of a)))) = _
  rw [hcancel, sub_eq_add_neg]

/-- Auxiliary `ℤ`-linear map `Φ : ℤ[G] →ₗ[ℤ] (α → ℤ[G])` sending `single g 1` to
`foxDerivVec S (normalizedSection S g)`. -/
private noncomputable def sectionDerivMap :
    MonoidAlgebra ℤ (PresentedGroup S) →ₗ[ℤ] (α → MonoidAlgebra ℤ (PresentedGroup S)) :=
  (MonoidAlgebra.basis (PresentedGroup S) ℤ).constr ℤ
    (fun g ↦ foxDerivVec S (normalizedSection S g))

private theorem sectionDerivMap_single_one (g : PresentedGroup S) :
    sectionDerivMap S (MonoidAlgebra.single g (1 : ℤ)) =
      foxDerivVec S (normalizedSection S g) := by
  rw [sectionDerivMap, ← MonoidAlgebra.basis_apply, Module.Basis.constr_basis]

private theorem single_smul_foxDerivVec_of_eq_piSingle [DecidableEq α]
    (g : PresentedGroup S) (a : α) :
    (MonoidAlgebra.single g (1 : ℤ) : MonoidAlgebra ℤ (PresentedGroup S)) •
        foxDerivVec S (FreeGroup.of a) =
      Pi.single a (MonoidAlgebra.single g (1 : ℤ)) := by
  funext b
  by_cases hba : b = a
  · subst hba
    simp
  · rw [Pi.smul_apply, foxDerivVec_of_ne S (Ne.symm hba), smul_zero, Pi.single_eq_of_ne hba]

section FiniteAlphabet

variable [Fintype α]

/-- For every relator word `n ∈ (PresentedGroup.mk S).ker`, `PresentedGroup.foxDerivVec S n`
belongs to `TauCeti.MonoidAlgebra.relationModule ℤ (PresentedGroup S) PresentedGroup.of`. -/
theorem foxDerivVec_mem_relationModule {n : FreeGroup α} (hn : n ∈ (PresentedGroup.mk S).ker) :
    foxDerivVec S n ∈
      TauCeti.MonoidAlgebra.relationModule ℤ (PresentedGroup S)
        (PresentedGroup.of : α → PresentedGroup S) := by
  rw [TauCeti.MonoidAlgebra.mem_relationModule_iff]
  have hn' :
      MonoidAlgebra.mapDomainRingHom ℤ (PresentedGroup.mk S)
        (MonoidAlgebra.of ℤ (FreeGroup α) n) = 1 := by
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainRingHom_apply,
      MonoidAlgebra.mapDomain_single, MonoidHom.mem_ker.mp hn, ← MonoidAlgebra.one_def]
  have hsum := FreeGroup.sum_map_foxGroupDeriv_mul_sub_one_eq_zero
    (MonoidAlgebra.mapDomainRingHom ℤ (PresentedGroup.mk S)) n hn'
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hsum
  simp only [foxDerivVec_apply, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainRingHom_apply,
    MonoidAlgebra.mapDomain_single, PresentedGroup.of]

/-- The canonical left `MonoidAlgebra ℤ (PresentedGroup S)`-linear homomorphism
`R_ab → TauCeti.MonoidAlgebra.relationModule ℤ (PresentedGroup S) PresentedGroup.of` induced by
projected Fox derivatives. -/
noncomputable def foxRelationModuleHom :
    RelationAbelianization S →ₗ[MonoidAlgebra ℤ (PresentedGroup S)]
      TauCeti.MonoidAlgebra.relationModule ℤ (PresentedGroup S)
        (PresentedGroup.of : α → PresentedGroup S) :=
  let toAdd :
      RelationAbelianization S →+
        TauCeti.MonoidAlgebra.relationModule ℤ (PresentedGroup S)
          (PresentedGroup.of : α → PresentedGroup S) :=
    MonoidHom.RelationAbelianization.liftAdd
      (fun n ↦ ⟨foxDerivVec S n.val, foxDerivVec_mem_relationModule S n.property⟩)
      (fun x y ↦ Subtype.ext (foxDerivVec_mul_of_mem_ker S x.property y.val))
  { toFun := toAdd
    map_add' := toAdd.map_add
    map_smul' := fun r x ↦ by
      induction r using MonoidAlgebra.induction_linear with
      | zero => simp
      | add r₁ r₂ hr₁ hr₂ =>
        simpa only [add_smul, map_add, RingHom.id_apply] using congrArg₂ (· + ·) hr₁ hr₂
      | single g c =>
        obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective S g
        induction x using MonoidHom.RelationAbelianization.induction_on with
        | h n =>
          have hsc :
              (MonoidAlgebra.single (PresentedGroup.mk S w) c :
                  MonoidAlgebra ℤ (PresentedGroup S)) =
                c • MonoidAlgebra.single (PresentedGroup.mk S w) (1 : ℤ) := by
            simp [MonoidAlgebra.smul_single]
          rw [hsc, RingHom.id_apply, smul_assoc, smul_assoc, map_zsmul]
          congr 1
          rw [RelationAbelianization.single_one_smul_of]
          apply Subtype.ext
          change foxDerivVec S (w * n.val * w⁻¹) =
            (MonoidAlgebra.single (PresentedGroup.mk S w) (1 : ℤ)) • foxDerivVec S n.val
          exact foxDerivVec_conj_of_mem_ker S w n.property }

/-- Evaluating `PresentedGroup.foxRelationModuleHom S` on the class of `n ∈ ker (mk S)` yields
`foxDerivVec S n`. -/
@[simp, grind =]
theorem coe_foxRelationModuleHom_of (n : (PresentedGroup.mk S).ker) :
    (foxRelationModuleHom S
        (MonoidHom.RelationAbelianization.of (PresentedGroup.mk S) n) :
        α → MonoidAlgebra ℤ (PresentedGroup S)) =
      foxDerivVec S n.val := by rfl

section SchreierInverse

/-- The `ℤ`-linear Schreier map `(α → MonoidAlgebra ℤ G) →ₗ[ℤ] RelationAbelianization S` sending
`single g 1` in coordinate `a` to the class of `schreierGen S g a`. -/
private noncomputable def schreierInvMap :
    (α → MonoidAlgebra ℤ (PresentedGroup S)) →ₗ[ℤ] RelationAbelianization S :=
  ∑ a : α,
    ((MonoidAlgebra.basis (PresentedGroup S) ℤ).constr ℤ
      (fun g ↦ MonoidHom.RelationAbelianization.of (PresentedGroup.mk S) (schreierGen S g a))) ∘ₗ
      LinearMap.proj a

private theorem schreierInvMap_apply_piSingle [DecidableEq α] (a : α) (g : PresentedGroup S) :
    schreierInvMap S
        (Pi.single a (MonoidAlgebra.single g (1 : ℤ) : MonoidAlgebra ℤ (PresentedGroup S))) =
      MonoidHom.RelationAbelianization.of (PresentedGroup.mk S) (schreierGen S g a) := by
  simp only [schreierInvMap, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]
  rw [Finset.sum_eq_single a]
  · rw [Pi.single_eq_same, ← MonoidAlgebra.basis_apply, Module.Basis.constr_basis]
  · intro b _ hba
    rw [Pi.single_eq_of_ne hba, map_zero]
  · intro ha
    exact (ha (Finset.mem_univ a)).elim

private theorem schreierInvMap_single_mul_foxDerivVec_of (g : PresentedGroup S) (a : α) :
    schreierInvMap S
        ((MonoidAlgebra.single g (1 : ℤ) : MonoidAlgebra ℤ (PresentedGroup S)) •
          foxDerivVec S (FreeGroup.of a)) =
      MonoidHom.RelationAbelianization.of (PresentedGroup.mk S) (schreierGen S g a) := by
  classical
  rw [single_smul_foxDerivVec_of_eq_piSingle, schreierInvMap_apply_piSingle]

private theorem schreierInvMap_single_smul_foxDerivVec (g : PresentedGroup S) (w : FreeGroup α) :
    schreierInvMap S
        ((MonoidAlgebra.single g (1 : ℤ) : MonoidAlgebra ℤ (PresentedGroup S)) •
          foxDerivVec S w) =
      MonoidHom.RelationAbelianization.of (PresentedGroup.mk S)
        ⟨normalizedSection S g * w *
            (normalizedSection S (g * PresentedGroup.mk S w))⁻¹, by
          rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, mk_normalizedSection,
            mk_normalizedSection, mul_inv_cancel]⟩ := by
  induction w using FreeGroup.induction_on generalizing g with
  | one =>
    rw [foxDerivVec_one, smul_zero, map_zero]
    have h1 :
        (⟨normalizedSection S g * 1 *
            (normalizedSection S (g * PresentedGroup.mk S 1))⁻¹, by
          rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, mk_normalizedSection,
            mk_normalizedSection, mul_inv_cancel]⟩ : (PresentedGroup.mk S).ker) = 1 := by
      apply Subtype.ext
      simp
    rw [h1, MonoidHom.RelationAbelianization.of_one]
  | of a =>
    exact schreierInvMap_single_mul_foxDerivVec_of S g a
  | inv_of a ih =>
    have h0 :
        (MonoidAlgebra.single g (1 : ℤ) : MonoidAlgebra ℤ (PresentedGroup S)) •
          foxDerivVec S (FreeGroup.of a)⁻¹ =
        -((MonoidAlgebra.single (g * (PresentedGroup.of a)⁻¹) (1 : ℤ) :
            MonoidAlgebra ℤ (PresentedGroup S)) •
          foxDerivVec S (FreeGroup.of a)) := by
      rw [foxDerivVec_inv, smul_neg, ← mul_smul, MonoidAlgebra.single_mul_single, one_mul,
        map_inv]
      rfl
    rw [h0, map_neg, ih (g * (PresentedGroup.of a)⁻¹),
      ← MonoidHom.RelationAbelianization.of_inv]
    congr 1
    apply Subtype.ext
    simp only [Subgroup.coe_inv, mul_inv_rev, inv_inv, map_inv, mul_assoc]
    have hcancel :
        g * ((PresentedGroup.of a : PresentedGroup S)⁻¹ * PresentedGroup.mk S (FreeGroup.of a)) =
          g := by
      change g * ((PresentedGroup.of a)⁻¹ * PresentedGroup.of a) = g
      rw [inv_mul_cancel, mul_one]
    rw [hcancel]
    rfl
  | mul u v ihu ihv =>
    have hmul :
        (MonoidAlgebra.single g (1 : ℤ) : MonoidAlgebra ℤ (PresentedGroup S)) •
          foxDerivVec S (u * v) =
        (MonoidAlgebra.single g (1 : ℤ) : MonoidAlgebra ℤ (PresentedGroup S)) •
            foxDerivVec S u +
          (MonoidAlgebra.single (g * PresentedGroup.mk S u) (1 : ℤ) :
              MonoidAlgebra ℤ (PresentedGroup S)) •
            foxDerivVec S v := by
      rw [foxDerivVec_mul, smul_add, ← mul_smul, MonoidAlgebra.single_mul_single, one_mul]
    rw [hmul, map_add, ihu g, ihv (g * PresentedGroup.mk S u),
      ← MonoidHom.RelationAbelianization.of_mul]
    congr 1
    apply Subtype.ext
    simp only [Subgroup.coe_mul, map_mul, mul_assoc]
    rw [inv_mul_cancel_left]

private theorem schreierInvMap_foxDerivVec (w : FreeGroup α) :
    schreierInvMap S (foxDerivVec S w) =
      MonoidHom.RelationAbelianization.of (PresentedGroup.mk S) (wordToKer S w) := by
  have h := schreierInvMap_single_smul_foxDerivVec S 1 w
  rw [← MonoidAlgebra.one_def, one_smul] at h
  rw [h]
  congr 1
  apply Subtype.ext
  change normalizedSection S 1 * w * (normalizedSection S (1 * PresentedGroup.mk S w))⁻¹ =
    w * (normalizedSection S (PresentedGroup.mk S w))⁻¹
  rw [normalizedSection_one, one_mul, one_mul]

private theorem schreierInvMap_foxDerivVec_of_mem_ker (n : (PresentedGroup.mk S).ker) :
    schreierInvMap S (foxDerivVec S n.val) =
      MonoidHom.RelationAbelianization.of (PresentedGroup.mk S) n := by
  rw [schreierInvMap_foxDerivVec]
  congr 1
  apply Subtype.ext
  change n.val * (normalizedSection S (PresentedGroup.mk S n.val))⁻¹ = n.val
  rw [MonoidHom.mem_ker.mp n.property, normalizedSection_one, inv_one, mul_one]

private theorem foxRelationModuleHom_schreierInvMap_apply
    (v : α → MonoidAlgebra ℤ (PresentedGroup S)) :
    (foxRelationModuleHom S (schreierInvMap S v) : α → MonoidAlgebra ℤ (PresentedGroup S)) =
      v - sectionDerivMap S
        (∑ a : α, v a * (MonoidAlgebra.single (PresentedGroup.of a) (1 : ℤ) - 1)) := by
  classical
  have hv : v = ∑ a : α, Pi.single a (v a) := by
    ext b
    simp [Finset.sum_apply, Pi.single_apply]
  have hsingle : ∀ (a : α) (f : MonoidAlgebra ℤ (PresentedGroup S)),
      (foxRelationModuleHom S (schreierInvMap S (Pi.single a f)) :
          α → MonoidAlgebra ℤ (PresentedGroup S)) =
        Pi.single a f -
          sectionDerivMap S (f * (MonoidAlgebra.single (PresentedGroup.of a) (1 : ℤ) - 1)) := by
    intro a f
    induction f using MonoidAlgebra.induction_linear with
    | zero => simp
    | add f₁ f₂ hf₁ hf₂ =>
      rw [Pi.single_add, map_add, map_add, Submodule.coe_add, hf₁, hf₂, add_mul, map_add]
      abel
    | single g c =>
      have hsc :
          (MonoidAlgebra.single g c : MonoidAlgebra ℤ (PresentedGroup S)) =
            c • MonoidAlgebra.single g (1 : ℤ) := by
        simp [MonoidAlgebra.smul_single]
      rw [hsc, Pi.single_smul, map_zsmul, map_zsmul, Submodule.coe_smul_of_tower,
        smul_mul_assoc, map_zsmul, ← smul_sub]
      congr 1
      rw [schreierInvMap_apply_piSingle, coe_foxRelationModuleHom_of, foxDerivVec_schreierGen,
        mul_sub, MonoidAlgebra.single_mul_single, one_mul, mul_one, map_sub,
        sectionDerivMap_single_one, sectionDerivMap_single_one,
        single_smul_foxDerivVec_of_eq_piSingle]
      abel
  conv_lhs => rw [hv]
  rw [map_sum, map_sum, Submodule.coe_sum]
  simp_rw [hsingle, Finset.sum_sub_distrib, ← map_sum, ← hv]

end SchreierInverse

/-- **Blanchfield--Lyndon / Magnus--Fox Isomorphism**: for a presentation `PresentedGroup S` on a
finite generating type `α`, projected Fox derivatives induce a canonical left
`MonoidAlgebra ℤ (PresentedGroup S)`-linear isomorphism from the abelianized relation subgroup
`PresentedGroup.RelationAbelianization S` onto
`TauCeti.MonoidAlgebra.relationModule ℤ (PresentedGroup S) PresentedGroup.of`. -/
noncomputable def foxRelationModuleEquiv :
    RelationAbelianization S ≃ₗ[MonoidAlgebra ℤ (PresentedGroup S)]
      TauCeti.MonoidAlgebra.relationModule ℤ (PresentedGroup S)
        (PresentedGroup.of : α → PresentedGroup S) :=
  LinearEquiv.ofBijective (foxRelationModuleHom S)
    ⟨by
        intro x y hxy
        have h1 : ∀ z : RelationAbelianization S,
            schreierInvMap S
                (foxRelationModuleHom S z : α → MonoidAlgebra ℤ (PresentedGroup S)) =
              z := by
          intro z
          induction z using MonoidHom.RelationAbelianization.induction_on with
          | h n => exact schreierInvMap_foxDerivVec_of_mem_ker S n
        rw [← h1 x, ← h1 y, hxy],
      by
        rintro ⟨v, hv⟩
        refine ⟨schreierInvMap S v, Subtype.ext ?_⟩
        rw [foxRelationModuleHom_schreierInvMap_apply,
          TauCeti.MonoidAlgebra.mem_relationModule_iff.mp hv, map_zero, sub_zero]⟩

/-- Definitional unfolding of `PresentedGroup.foxRelationModuleEquiv` to its underlying linear
map. -/
theorem foxRelationModuleEquiv_toLinearMap :
    (foxRelationModuleEquiv S).toLinearMap = foxRelationModuleHom S := by rfl

/-- Evaluating `PresentedGroup.foxRelationModuleEquiv S` on the class of `n ∈ ker (mk S)` yields
`foxDerivVec S n`. -/
@[simp, grind =]
theorem coe_foxRelationModuleEquiv_of (n : (PresentedGroup.mk S).ker) :
    (foxRelationModuleEquiv S
        (MonoidHom.RelationAbelianization.of (PresentedGroup.mk S) n) :
        α → MonoidAlgebra ℤ (PresentedGroup S)) =
      foxDerivVec S n.val := by rfl

/-- `PresentedGroup.RelationAbelianization S` is a principal (cyclic) left
`MonoidAlgebra ℤ (PresentedGroup S)`-module if and only if
`TauCeti.MonoidAlgebra.relationModule ℤ (PresentedGroup S) PresentedGroup.of` is. -/
theorem isPrincipal_relationAbelianization_iff :
    Module.IsPrincipal (MonoidAlgebra ℤ (PresentedGroup S)) (RelationAbelianization S) ↔
      Module.IsPrincipal (MonoidAlgebra ℤ (PresentedGroup S))
        (TauCeti.MonoidAlgebra.relationModule ℤ (PresentedGroup S)
          (PresentedGroup.of : α → PresentedGroup S)) :=
  (foxRelationModuleEquiv S).isPrincipal_iff

/-- Explicit single-generator form of cyclicity: `PresentedGroup.RelationAbelianization S` is
generated by a single element as a left `MonoidAlgebra ℤ (PresentedGroup S)`-module if and only
if `TauCeti.MonoidAlgebra.relationModule ℤ (PresentedGroup S) PresentedGroup.of` is. -/
theorem isCyclic_relationAbelianization_iff :
    (∃ x : RelationAbelianization S,
        Submodule.span (MonoidAlgebra ℤ (PresentedGroup S)) {x} = ⊤) ↔
      ∃ v : TauCeti.MonoidAlgebra.relationModule ℤ (PresentedGroup S)
          (PresentedGroup.of : α → PresentedGroup S),
        Submodule.span (MonoidAlgebra ℤ (PresentedGroup S)) {v} = ⊤ := by
  have h := isPrincipal_relationAbelianization_iff S
  simpa only [Module.isPrincipal_def, Submodule.isPrincipal_iff, eq_comm] using h

end FiniteAlphabet

end BlanchfieldLyndon

end PresentedGroup

namespace MonoidAlgebra

section RightCancellation

variable {R G : Type*} [Ring R] [Group G]

/-- If `t : G` has infinite order (`orderOf t = 0`), then right multiplication by
`single t 1 - 1` on `MonoidAlgebra R G` is injective. -/
theorem mul_single_sub_one_injective_of_orderOf_eq_zero {t : G} (ht : orderOf t = 0) :
    Function.Injective fun f : MonoidAlgebra R G ↦ f * (single t (1 : R) - 1) := by
  classical
  have hlin : ∀ f : MonoidAlgebra R G, f * (single t (1 : R) - 1) = 0 → f = 0 := by
    intro f hf
    have hcoeff : ∀ g : G, f.coeff (g * t⁻¹) = f.coeff g := by
      intro g
      have h0 := congrArg (fun u : MonoidAlgebra R G ↦ u.coeff g) hf
      rw [mul_sub, mul_one, coeff_sub, coeff_zero, FunLike.coe_sub, Pi.sub_apply,
        FunLike.coe_zero, Pi.zero_apply, sub_eq_zero, coeff_mul_single_apply, mul_one] at h0
      exact h0
    have hpow : ∀ (g : G) (n : ℕ), f.coeff (g * (t⁻¹) ^ n) = f.coeff g := by
      intro g n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ← mul_assoc, hcoeff, ih]
    ext g
    rw [coeff_zero, FunLike.coe_zero, Pi.zero_apply]
    by_contra hfg
    have hmem : ∀ n : ℕ, g * (t⁻¹) ^ n ∈ f.coeff.support := fun n ↦ by
      rw [Finsupp.mem_support_iff, hpow]
      exact hfg
    have hinj : Function.Injective (fun n : ℕ ↦ g * (t⁻¹) ^ n) := by
      intro n m hnm
      have hpow_eq : (t⁻¹) ^ n = (t⁻¹) ^ m := mul_left_cancel hnm
      have htinv : orderOf t⁻¹ = 0 := by rwa [orderOf_inv]
      exact (pow_inj_iff_of_orderOf_eq_zero htinv).mp hpow_eq
    have hinf : Set.Infinite (Set.range fun n : ℕ ↦ g * (t⁻¹) ^ n) :=
      Set.infinite_range_of_injective hinj
    have hsub : Set.range (fun n : ℕ ↦ g * (t⁻¹) ^ n) ⊆ (f.coeff.support : Set G) := by
      rintro _ ⟨n, rfl⟩
      exact hmem n
    exact hinf (f.coeff.support.finite_toSet.subset hsub)
  intro f₁ f₂ hEq
  dsimp only at hEq
  apply sub_eq_zero.mp
  apply hlin
  rw [sub_mul, hEq, sub_self]

/-- Variant of `MonoidAlgebra.mul_single_sub_one_injective_of_orderOf_eq_zero` phrased via
`¬ IsOfFinOrder t`. -/
theorem mul_single_sub_one_injective_of_not_isOfFinOrder {t : G} (ht : ¬ IsOfFinOrder t) :
    Function.Injective fun f : MonoidAlgebra R G ↦ f * (single t (1 : R) - 1) :=
  mul_single_sub_one_injective_of_orderOf_eq_zero (orderOf_eq_zero ht)

end RightCancellation

section TwoGeneratorProjection

variable {R G α : Type*} [Ring R] [Group G] [Fintype α]

/-- Left `MonoidAlgebra R G`-linear projection of `TauCeti.MonoidAlgebra.relationModule R G g`
onto coordinate `a : α`. -/
noncomputable def relationModuleProj (g : α → G) (a : α) :
    TauCeti.MonoidAlgebra.relationModule R G g →ₗ[MonoidAlgebra R G] MonoidAlgebra R G :=
  (LinearMap.proj (R := MonoidAlgebra R G) a).comp
    (TauCeti.MonoidAlgebra.relationModule R G g).subtype

/-- Definitional unfolding of `MonoidAlgebra.relationModuleProj`. -/
theorem relationModuleProj_def (g : α → G) (a : α) :
    relationModuleProj (R := R) g a =
      (LinearMap.proj (R := MonoidAlgebra R G) a).comp
        (TauCeti.MonoidAlgebra.relationModule R G g).subtype := by rfl

/-- Evaluating `MonoidAlgebra.relationModuleProj g a` on `v` returns `v.1 a`. -/
@[simp, grind =]
theorem relationModuleProj_apply (g : α → G) (a : α)
    (v : TauCeti.MonoidAlgebra.relationModule R G g) :
    relationModuleProj g a v = v.val a := by rfl

/-- For a two-element generating index type `α` (`Fintype.card α = 2`) with distinct indices
`a ≠ b`, if `g b` has infinite order (`orderOf (g b) = 0`), then projection onto coordinate `a` is
injective on `TauCeti.MonoidAlgebra.relationModule R G g`. -/
theorem relationModule_proj_injective_of_orderOf_eq_zero {g : α → G} {a b : α}
    (hcard : Fintype.card α = 2) (hab : a ≠ b) (hb : orderOf (g b) = 0) :
    Function.Injective (relationModuleProj (R := R) g a) := by
  classical
  have huniv : (Finset.univ : Finset α) = {a, b} := by
    apply (Finset.eq_univ_of_card ({a, b} : Finset α) _).symm
    rw [Finset.card_pair hab, hcard]
  intro v₁ v₂ hEq
  apply Subtype.ext
  have hEq' : v₁.val a = v₂.val a := hEq
  have hsum₁ := TauCeti.MonoidAlgebra.mem_relationModule_iff.mp v₁.property
  have hsum₂ := TauCeti.MonoidAlgebra.mem_relationModule_iff.mp v₂.property
  rw [huniv, Finset.sum_pair hab] at hsum₁ hsum₂
  have hb_mul :
      v₁.val b * (single (g b) (1 : R) - 1) = v₂.val b * (single (g b) (1 : R) - 1) := by
    have h1 := eq_neg_of_add_eq_zero_right hsum₁
    have h2 := eq_neg_of_add_eq_zero_right hsum₂
    rw [h1, h2, hEq']
  have hb_eq : v₁.val b = v₂.val b :=
    mul_single_sub_one_injective_of_orderOf_eq_zero hb hb_mul
  funext i
  have hi : i ∈ ({a, b} : Finset α) := huniv ▸ Finset.mem_univ i
  rw [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact hEq'
  · exact hb_eq

/-- Under the hypotheses of `MonoidAlgebra.relationModule_proj_injective_of_orderOf_eq_zero`,
`TauCeti.MonoidAlgebra.relationModule R G g` is left `MonoidAlgebra R G`-linearly isomorphic to
the left ideal `LinearMap.range (relationModuleProj g a)` in `MonoidAlgebra R G`. -/
noncomputable def relationModuleProjEquivRange {g : α → G} {a b : α}
    (hcard : Fintype.card α = 2) (hab : a ≠ b) (hb : orderOf (g b) = 0) :
    TauCeti.MonoidAlgebra.relationModule R G g ≃ₗ[MonoidAlgebra R G]
      LinearMap.range (relationModuleProj (R := R) g a) :=
  LinearEquiv.ofInjective (relationModuleProj (R := R) g a)
    (relationModule_proj_injective_of_orderOf_eq_zero hcard hab hb)

/-- Evaluating `MonoidAlgebra.relationModuleProjEquivRange` recovers `v.1 a`. -/
@[simp, grind =]
theorem coe_relationModuleProjEquivRange_apply {g : α → G} {a b : α}
    (hcard : Fintype.card α = 2) (hab : a ≠ b) (hb : orderOf (g b) = 0)
    (v : TauCeti.MonoidAlgebra.relationModule R G g) :
    (relationModuleProjEquivRange (R := R) hcard hab hb v : MonoidAlgebra R G) = v.val a := by rfl

/-- Under the hypotheses of `MonoidAlgebra.relationModule_proj_injective_of_orderOf_eq_zero`,
`TauCeti.MonoidAlgebra.relationModule R G g` is a principal (cyclic) left `MonoidAlgebra R G`-module
if and only if the projected left ideal `LinearMap.range (relationModuleProj g a)` is principal. -/
theorem isPrincipal_relationModule_iff_isPrincipal_range_proj {g : α → G} {a b : α}
    (hcard : Fintype.card α = 2) (hab : a ≠ b) (hb : orderOf (g b) = 0) :
    Module.IsPrincipal (MonoidAlgebra R G) (TauCeti.MonoidAlgebra.relationModule R G g) ↔
      (LinearMap.range (relationModuleProj (R := R) g a)).IsPrincipal :=
  (relationModuleProjEquivRange (R := R) hcard hab hb).isPrincipal_iff.trans
    Module.isPrincipal_submodule_iff

end TwoGeneratorProjection

end MonoidAlgebra

section NonVacuityWitnesses

namespace PresentedGroup

/-- Non-vacuity witness on `G = PresentedGroup {⁅x₀, x₁⁆}` (the free abelian group $\mathbb{Z}^2$):
the relation module `PresentedGroup.RelationAbelianization {⁅x₀, x₁⁆}` is nontrivial, witnessed by
the non-vanishing of the commutator relator image under `foxRelationModuleEquiv`. -/
theorem nontrivial_relationAbelianization_commutator_finTwo :
    Nontrivial (PresentedGroup.RelationAbelianization
      ({⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆} : Set (FreeGroup (Fin 2)))) := by
  let S : Set (FreeGroup (Fin 2)) := {⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆}
  let r : FreeGroup (Fin 2) := ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆
  let x : RelationAbelianization S :=
    RelationAbelianization.ofRelator (r := r) (Set.mem_singleton r)
  refine ⟨⟨x, 0, fun hx ↦ ?_⟩⟩
  have hfox := congrArg
    (fun v ↦ (foxRelationModuleEquiv S v : Fin 2 → MonoidAlgebra ℤ (PresentedGroup S)) 0) hx
  dsimp only [x] at hfox
  rw [map_zero, Submodule.coe_zero, Pi.zero_apply, RelationAbelianization.ofRelator_def,
    coe_foxRelationModuleEquiv_of, foxDerivVec_apply,
    FreeGroup.foxGroupDeriv_commutator_finTwo_zero, map_sub, map_one, MonoidAlgebra.of_apply,
    MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single] at hfox
  have h1 : PresentedGroup.mk S (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹) =
      PresentedGroup.of (1 : Fin 2) := by
    rw [map_mul, map_mul, map_inv]
    have hcomm : PresentedGroup.mk S r = 1 := PresentedGroup.one_of_mem (Set.mem_singleton r)
    dsimp only [r] at hcomm
    rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv] at hcomm
    have heq : (PresentedGroup.of (0 : Fin 2) : PresentedGroup S) * PresentedGroup.of 1 =
        PresentedGroup.of 1 * PresentedGroup.of 0 := by
      have h' := congrArg
        (· * (PresentedGroup.of (1 : Fin 2) : PresentedGroup S) * PresentedGroup.of 0) hcomm
      simpa [PresentedGroup.of, mul_assoc] using h'
    change (PresentedGroup.of (0 : Fin 2) : PresentedGroup S) * PresentedGroup.of 1 *
        (PresentedGroup.of 0)⁻¹ = _
    rw [heq, mul_inv_cancel_right]
  rw [h1, sub_eq_zero] at hfox
  have hne : (PresentedGroup.of (1 : Fin 2) : PresentedGroup S) ≠ 1 := by
    intro hof1
    let ρ : PresentedGroup S →* Multiplicative ℤ :=
      PresentedGroup.toGroup
        (f := fun i : Fin 2 ↦ if i = 1 then Multiplicative.ofAdd (1 : ℤ) else 1)
        (by
          intro w hw
          rcases Set.mem_singleton_iff.mp hw with rfl
          simp [commutatorElement_def])
    have hρ : ρ (PresentedGroup.of (1 : Fin 2)) = 1 := by
      rw [hof1, map_one]
    have hρ' : ρ (PresentedGroup.of (1 : Fin 2)) = Multiplicative.ofAdd (1 : ℤ) := by
      change PresentedGroup.toGroup _ (PresentedGroup.of (1 : Fin 2)) = _
      rw [PresentedGroup.toGroup.of]
      simp
    have h10 : (Multiplicative.ofAdd (1 : ℤ) : Multiplicative ℤ) = 1 := hρ'.symm.trans hρ
    exact one_ne_zero (ofAdd_eq_one.mp h10)
  have hcoeff := congrArg (fun u : MonoidAlgebra ℤ (PresentedGroup S) ↦ u.coeff 1) hfox
  rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm] at hcoeff
  omega

/-- Active cyclicity witness: the relation module of the one-relator presentation
`PresentedGroup {⁅x₀, x₁⁆}` is a principal (cyclic) left `MonoidAlgebra ℤ G`-module, and hence
so is `TauCeti.MonoidAlgebra.relationModule ℤ G PresentedGroup.of`. -/
theorem isPrincipal_relationAbelianization_commutator_finTwo :
    Module.IsPrincipal
      (MonoidAlgebra ℤ (PresentedGroup
        ({⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆} : Set (FreeGroup (Fin 2)))))
      (TauCeti.MonoidAlgebra.relationModule ℤ
        (PresentedGroup
          ({⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆} : Set (FreeGroup (Fin 2))))
        (PresentedGroup.of : Fin 2 → _)) := by
  let S : Set (FreeGroup (Fin 2)) := {⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆}
  let r : FreeGroup (Fin 2) := ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆
  rw [← isPrincipal_relationAbelianization_iff S, Module.isPrincipal_def, Submodule.isPrincipal_iff]
  refine ⟨RelationAbelianization.ofRelator (r := r) (Set.mem_singleton r), ?_⟩
  rw [eq_comm, ← RelationAbelianization.span_relators_eq_top S]
  congr 1
  ext y
  simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro rfl
    exact ⟨r, Set.mem_singleton r, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    rcases Set.mem_singleton_iff.mp hw with rfl
    rfl

end PresentedGroup

namespace MonoidAlgebra

/-- Sharpness witness for `MonoidAlgebra.mul_single_sub_one_injective_of_orderOf_eq_zero`: when
`t : Multiplicative (ZMod 2)` has finite order $2$, right multiplication by `single t 1 - 1` on
`MonoidAlgebra ℤ (Multiplicative (ZMod 2))` is not injective (killed by `1 + single t 1 ≠ 0`). -/
theorem mul_single_sub_one_not_injective_zmodTwo :
    ¬ Function.Injective
      (fun f : MonoidAlgebra ℤ (Multiplicative (ZMod 2)) ↦
        f * (single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℤ) - 1)) := by
  intro hinj
  let t : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have ht2 : t * t = 1 := by
    change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd 0
    decide
  let f : MonoidAlgebra ℤ (Multiplicative (ZMod 2)) := 1 + single t 1
  have hmul : f * (single t (1 : ℤ) - 1) = 0 * (single t (1 : ℤ) - 1) := by
    simp only [f, zero_mul, add_mul, one_mul, mul_sub, mul_one, single_mul_single, ht2,
      ← one_def]
    abel
  have hf0 : f = 0 := hinj hmul
  have h1ne : (1 : Multiplicative (ZMod 2)) ≠ t := by
    change Multiplicative.ofAdd (0 : ZMod 2) ≠ Multiplicative.ofAdd 1
    decide
  have hcoeff := congrArg (fun u : MonoidAlgebra ℤ (Multiplicative (ZMod 2)) ↦ u.coeff 1) hf0
  simp only [f, coeff_add, coeff_zero, one_def, coeff_single, FunLike.coe_add, Pi.add_apply,
    FunLike.coe_zero, Pi.zero_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h1ne,
    add_zero] at hcoeff
  omega

end MonoidAlgebra

end NonVacuityWitnesses
