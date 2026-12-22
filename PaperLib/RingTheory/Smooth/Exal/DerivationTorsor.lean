module

public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.Examples.RingTheory.Extension.SquareZero
public import TauCeti.RingTheory.Extension.SquareZero.Pullback
public import TauCeti.RingTheory.Extension.SquareZero.Pushout

import Mathlib.Algebra.Polynomial.Derivation

/-!
# Derivation Automorphisms and Torsor Structures on Splittings and Algebra Lifts

For a commutative `A`-algebra `B`, a `B`-module `M` carrying a compatible `A`-module structure
(`[IsScalarTower A B M]`), and a square-zero extension `E : SquareZeroExtension.{w} A B M`, this
module establishes the deformation-theoretic dictionary between `A`-derivations, extension
automorphisms, splittings, and algebra lifts along algebra towers:

1. **Automorphisms from derivations** (`autOfDerivation`, `isoOfDerivation`, `derivationOfEnd`,
   `derivationEquivEnd`, `derivationMulEquivAut`, `derivationAddEquivAut`): every
   `d : Derivation A B M` induces an automorphism `x ↦ x + E.ι (d (E.π x))` of `E`, and every
   endomorphism `φ : E ⟶ E` arises from a unique derivation characterized by
   `E.ι (derivationOfEnd φ (E.π x)) = φ.toAlgHom x - x`, identifying
   `Multiplicative (Derivation A B M) ≃* CategoryTheory.Aut E`.
2. **Torsor of splittings** (`Splitting.mapEquiv`, `Splitting.vadd`, `Splitting.vsub`,
   `Splitting.instAddTorsor`, `squareZeroSplittingEquiv`): `Derivation A B M` acts freely and
   transitively on `E.Splitting`,
   compatibly with morphisms (`Splitting.map_vadd`, `Splitting.vsub_map`) and module pushouts
   (`Splitting.pushout_vadd`, `Splitting.vsub_pushout`), trivializing
   `(squareZero A B M).Splitting`.
3. **Torsor of algebra lifts** (`Lift`, `splittingPullbackEquivLift`, `Lift.instAddTorsor`,
   `nonempty_lift_iff_morphismObstruction_eq_zero`): for a tower `A → T → B`, `A`-algebra lifts
   `Lift E T` correspond equivariantly to `(E.pullback T).Splitting`, form an `AddTorsor` under
   `Derivation A T M` when nonempty, and exist iff `E.morphismObstruction T = 0`.
4. **Non-vacuity and contrasting witnesses**: formal differentiation on `Polynomial ℤ` yields
   nontrivial splitting, lift, and automorphism torsors/groups on
   `squareZero ℤ (Polynomial ℤ) (Polynomial ℤ)`, whereas `zmodFour` has
   `Subsingleton (Derivation ℤ (ZMod 2) (ZMod 2))`, `Unique (zmodFour ⟶ zmodFour)`, and
   `IsEmpty zmodFour.Splitting`.

## Main definitions

- `PaperLib.SquareZeroExtension.autOfDerivation`, `PaperLib.SquareZeroExtension.isoOfDerivation`,
  `PaperLib.SquareZeroExtension.derivationOfEnd`, `PaperLib.SquareZeroExtension.derivationEquivEnd`,
  `PaperLib.SquareZeroExtension.derivationMulEquivAut`,
  `PaperLib.SquareZeroExtension.derivationAddEquivAut`
- `PaperLib.SquareZeroExtension.Splitting.mapEquiv`,
  `PaperLib.SquareZeroExtension.Splitting.vadd`, `PaperLib.SquareZeroExtension.Splitting.vsub`,
  `PaperLib.SquareZeroExtension.Splitting.instAddAction`,
  `PaperLib.SquareZeroExtension.Splitting.instAddTorsor`,
  `PaperLib.SquareZeroExtension.squareZeroSplittingEquiv`
- `PaperLib.SquareZeroExtension.Lift`, `PaperLib.SquareZeroExtension.splittingPullbackEquivLift`,
  `PaperLib.SquareZeroExtension.Lift.instAddAction`,
  `PaperLib.SquareZeroExtension.Lift.instAddTorsor`

## Main results

- `PaperLib.SquareZeroExtension.end_comm`, `PaperLib.SquareZeroExtension.aut_mul_comm`
- `PaperLib.SquareZeroExtension.autOfDerivation_injective`,
  `PaperLib.SquareZeroExtension.pullbackMap_autOfDerivation`,
  `PaperLib.SquareZeroExtension.pushoutMap_autOfDerivation`
- `PaperLib.SquareZeroExtension.Splitting.map_vadd`,
  `PaperLib.SquareZeroExtension.Splitting.vsub_map`,
  `PaperLib.SquareZeroExtension.Splitting.pushout_vadd`,
  `PaperLib.SquareZeroExtension.Splitting.vsub_pushout`
- `PaperLib.SquareZeroExtension.nonempty_lift_iff_morphismObstruction_eq_zero`
- `PaperLib.SquareZeroExtension.nontrivial_splitting_squareZero_int_polynomial`,
  `PaperLib.SquareZeroExtension.nontrivial_aut_squareZero_int_polynomial`,
  `PaperLib.SquareZeroExtension.subsingleton_derivation_int_zmodTwo`,
  `PaperLib.SquareZeroExtension.instUniqueHomZModFour`,
  `PaperLib.SquareZeroExtension.isEmpty_splitting_and_unique_hom_zmodFour`,
  `PaperLib.SquareZeroExtension.isEmpty_lift_zmodFour`

## References

- A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique : IV. Étude locale des
  schémas et des morphismes de schémas, Première partie*, Publ. Math. IHÉS 20 (1964),
  §18.4 and §20.1, DOI: 10.1007/bf02684747.
- L. Illusie, *Complexe Cotangent et Déformations I*, Lecture Notes in Math. 239,
  Springer-Verlag (1971), Chapter III, §1.2, DOI: 10.1007/bfb0059052.
- C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press (1994), §9.3, ISBN: 978-0-521-55987-4.
- D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in
  Mathematics 150, Springer (1995), §16.1–16.2, DOI: 10.1007/978-1-4612-5350-1.
-/

public section

universe w u v v' t t'

namespace PaperLib

open CategoryTheory TrivSqZeroExt TauCeti TauCeti.SquareZeroExtension

namespace SquareZeroExtension

/-! ### 1. Endomorphism commutativity and derivation automorphisms -/

section EndComm

variable {A : Type u} {B : Type v} {M : Type t} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module B M] {E : SquareZeroExtension.{w} A B M}

private noncomputable def endDiffRing (φ : E ⟶ E) (x : E.Ring) : M :=
  ((E.exact (φ.toAlgHom x - x)).1 (by rw [map_sub, Hom.π_toAlgHom, sub_self])).choose

private theorem ι_endDiffRing (φ : E ⟶ E) (x : E.Ring) :
    E.ι (endDiffRing φ x) = φ.toAlgHom x - x :=
  ((E.exact (φ.toAlgHom x - x)).1 (by rw [map_sub, Hom.π_toAlgHom, sub_self])).choose_spec

private theorem endDiffRing_eq_of_π_eq (φ : E ⟶ E) {x y : E.Ring} (h : E.π x = E.π y) :
    endDiffRing φ x = endDiffRing φ y := by
  apply E.ι_injective; rw [ι_endDiffRing, ι_endDiffRing]
  obtain ⟨m, hm⟩ := (E.exact (x - y)).1 (by rw [map_sub, h, sub_self])
  rw [sub_eq_iff_eq_add.1 hm.symm, map_add, Hom.toAlgHom_ι]; abel

/-- Any two endomorphisms of a square-zero extension commute under categorical composition. -/
theorem end_comm (φ ψ : E ⟶ E) : φ ≫ ψ = ψ ≫ φ := by
  ext x
  have hφ : φ.toAlgHom x = E.ι (endDiffRing φ x) + x :=
    sub_eq_iff_eq_add.1 (ι_endDiffRing φ x).symm
  have hψ : ψ.toAlgHom x = E.ι (endDiffRing ψ x) + x :=
    sub_eq_iff_eq_add.1 (ι_endDiffRing ψ x).symm
  have hψφ : ψ.toAlgHom (φ.toAlgHom x) = E.ι (endDiffRing φ x) + (E.ι (endDiffRing ψ x) + x) := by
    rw [hφ, map_add, Hom.toAlgHom_ι, hψ]
  have hφψ : φ.toAlgHom (ψ.toAlgHom x) = E.ι (endDiffRing ψ x) + (E.ι (endDiffRing φ x) + x) := by
    rw [hψ, map_add, Hom.toAlgHom_ι, hφ]
  rw [comp_toAlgHom, comp_toAlgHom, AlgHom.comp_apply, AlgHom.comp_apply, hψφ, hφψ]; abel

/-- Any two automorphisms in `CategoryTheory.Aut E` commute. -/
theorem aut_mul_comm (f g : Aut E) : f * g = g * f := by
  ext1; ext1; exact end_comm g.asIso.hom f.asIso.hom

end EndComm

section AutOfDerivation

variable {A : Type u} {B : Type v} {M : Type t} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module B M] [Module A M]

private def autAlgHom (E : SquareZeroExtension.{w} A B M) (d : Derivation A B M) :
    E.Ring →ₐ[A] E.Ring where
  toFun x := x + E.ι (d (E.π x))
  map_one' := by rw [map_one, Derivation.map_one_eq_zero, map_zero, add_zero]
  map_mul' x y := by
    simp only [map_mul, Derivation.leibniz, map_add, add_mul, mul_add, mul_ι, ι_mul, π_ι,
      zero_smul, map_zero, add_zero]; abel
  map_zero' := by rw [map_zero, map_zero, map_zero, add_zero]
  map_add' x y := by simp only [map_add]; abel
  commutes' a := by rw [E.π.commutes, Derivation.map_algebraMap, map_zero, add_zero]

/-- The automorphism `x ↦ x + E.ι (d (E.π x))` of `E` attached to `d : Derivation A B M`. -/
def autOfDerivation (E : SquareZeroExtension.{w} A B M) (d : Derivation A B M) : E ⟶ E where
  toAlgHom := autAlgHom E d
  π_toAlgHom x := by simp [autAlgHom]
  toAlgHom_ι m := by simp [autAlgHom]

/-- Function-level formula for the `A`-algebra map underlying `autOfDerivation`. -/
theorem autOfDerivation_def (E : SquareZeroExtension.{w} A B M) (d : Derivation A B M) :
    ⇑(autOfDerivation E d).toAlgHom = fun x ↦ x + E.ι (d (E.π x)) := (rfl)

/-- Pointwise evaluation formula for `(autOfDerivation E d).toAlgHom`. -/
@[simp, grind =] theorem autOfDerivation_toAlgHom_apply (E : SquareZeroExtension.{w} A B M)
    (d : Derivation A B M) (x : E.Ring) :
    (autOfDerivation E d).toAlgHom x = x + E.ι (d (E.π x)) := (rfl)

/-- The zero derivation induces the identity endomorphism of `E`. -/
@[simp, grind =] theorem autOfDerivation_zero (E : SquareZeroExtension.{w} A B M) :
    autOfDerivation E (0 : Derivation A B M) = 𝟙 E := by ext x; simp

/-- `autOfDerivation E` converts derivation addition into categorical composition. -/
@[simp, grind =] theorem autOfDerivation_add (E : SquareZeroExtension.{w} A B M)
    (d₁ d₂ : Derivation A B M) :
    autOfDerivation E (d₁ + d₂) = autOfDerivation E d₁ ≫ autOfDerivation E d₂ := by
  ext x
  simp only [autOfDerivation_toAlgHom_apply, add_apply, map_add, comp_toAlgHom,
    AlgHom.comp_apply, Hom.toAlgHom_ι]; abel

/-- `autOfDerivation E` converts derivation negation into categorical inverse. -/
@[simp, grind =] theorem autOfDerivation_neg (E : SquareZeroExtension.{w} A B M)
    (d : Derivation A B M) :
    autOfDerivation E (-d) = CategoryTheory.inv (autOfDerivation E d) := by
  symm; apply IsIso.inv_eq_of_hom_inv_id
  rw [← autOfDerivation_add, add_neg_cancel, autOfDerivation_zero]

/-- The map `autOfDerivation E` from `Derivation A B M` to `E ⟶ E` is injective. -/
theorem autOfDerivation_injective (E : SquareZeroExtension.{w} A B M) :
    Function.Injective (autOfDerivation E) := by
  intro d₁ d₂ h; ext b; obtain ⟨x, rfl⟩ := E.π_surjective b; apply E.ι_injective
  simpa using congrArg (fun φ ↦ φ.toAlgHom x) h

/-- Equality of derivation automorphisms `autOfDerivation E d₁ = autOfDerivation E d₂` holds if and
only if `d₁ = d₂`. -/
@[simp, grind =] theorem autOfDerivation_eq_iff (E : SquareZeroExtension.{w} A B M)
    {d₁ d₂ : Derivation A B M} :
    autOfDerivation E d₁ = autOfDerivation E d₂ ↔ d₁ = d₂ := (autOfDerivation_injective E).eq_iff

/-- Pulling back `autOfDerivation E d` along `T → B` yields the automorphism attached to
`d.compAlgebraMap T`. -/
@[simp, grind =] theorem pullbackMap_autOfDerivation (E : SquareZeroExtension.{w} A B M)
    (T : Type v') [CommRing T] [Algebra A T] [Algebra T B] [IsScalarTower A T B]
    [Module T M] [IsScalarTower T B M] (d : Derivation A B M) :
    pullbackMap T (autOfDerivation E d) =
      autOfDerivation (E.pullback T) (d.compAlgebraMap T) := by
  ext x
  · rw [AlgHom.pullbackFst_apply, AlgHom.pullbackFst_apply, pullbackFst_pullbackMap_apply,
      autOfDerivation_toAlgHom_apply, autOfDerivation_toAlgHom_apply, Subalgebra.coe_add,
      Prod.fst_add, ← AlgHom.pullbackFst_apply, ← AlgHom.pullbackFst_apply, pullbackFst_ι,
      Derivation.compAlgebraMap_apply, AlgHom.pullbackFst_apply, π_pullbackFst]
    rfl
  · change (E.pullback T).π ((pullbackMap T (autOfDerivation E d)).toAlgHom x) =
      (E.pullback T).π ((autOfDerivation (E.pullback T) (d.compAlgebraMap T)).toAlgHom x)
    rw [Hom.π_toAlgHom, Hom.π_toAlgHom]

/-- The categorical self-isomorphism `E ≅ E` attached to `d : Derivation A B M`, with inverse
`autOfDerivation E (-d)`. -/
def isoOfDerivation (E : SquareZeroExtension.{w} A B M) (d : Derivation A B M) : E ≅ E where
  hom := autOfDerivation E d
  inv := autOfDerivation E (-d)
  hom_inv_id := by rw [← autOfDerivation_add, add_neg_cancel, autOfDerivation_zero]
  inv_hom_id := by rw [← autOfDerivation_add, neg_add_cancel, autOfDerivation_zero]

/-- Explicit characterization of `isoOfDerivation` via `Groupoid.isoEquivHom`. -/
theorem isoOfDerivation_def (E : SquareZeroExtension.{w} A B M) (d : Derivation A B M) :
    (Groupoid.isoEquivHom E E) (isoOfDerivation E d) = autOfDerivation E d := (rfl)

/-- The forward morphism of `isoOfDerivation E d` is `autOfDerivation E d`. -/
@[simp, grind =] theorem isoOfDerivation_hom (E : SquareZeroExtension.{w} A B M)
    (d : Derivation A B M) : (isoOfDerivation E d).hom = autOfDerivation E d := (rfl)

/-- The inverse morphism of `isoOfDerivation E d` is `autOfDerivation E (-d)`. -/
@[simp, grind =] theorem isoOfDerivation_inv (E : SquareZeroExtension.{w} A B M)
    (d : Derivation A B M) : (isoOfDerivation E d).inv = autOfDerivation E (-d) := (rfl)

/-- The groupoid isomorphism corresponding to `autOfDerivation E d` is `isoOfDerivation E d`. -/
@[simp, grind =] theorem isoEquivHom_symm_autOfDerivation (E : SquareZeroExtension.{w} A B M)
    (d : Derivation A B M) :
    (Groupoid.isoEquivHom E E).symm (autOfDerivation E d) = isoOfDerivation E d := by ext1; simp

end AutOfDerivation

section DerivationOfEnd

variable {A : Type u} {B : Type v} {M : Type t} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module B M] [Module A M] [IsScalarTower A B M]

private noncomputable def endDiffLinearMap {E : SquareZeroExtension.{w} A B M} (φ : E ⟶ E) :
    B →ₗ[A] M where
  toFun b := endDiffRing φ (Function.surjInv E.π_surjective b)
  map_add' b₁ b₂ := by
    obtain ⟨x, rfl⟩ := E.π_surjective b₁; obtain ⟨y, rfl⟩ := E.π_surjective b₂
    rw [← map_add E.π x y,
      endDiffRing_eq_of_π_eq φ (Function.surjInv_eq E.π_surjective (E.π (x + y))),
      endDiffRing_eq_of_π_eq φ (Function.surjInv_eq E.π_surjective (E.π x)),
      endDiffRing_eq_of_π_eq φ (Function.surjInv_eq E.π_surjective (E.π y))]
    apply E.ι_injective; rw [map_add, ι_endDiffRing, ι_endDiffRing, ι_endDiffRing, map_add]; abel
  map_smul' a b := by
    obtain ⟨x, rfl⟩ := E.π_surjective b
    rw [RingHom.id_apply, ← map_smul E.π a x,
      endDiffRing_eq_of_π_eq φ (Function.surjInv_eq E.π_surjective (E.π (a • x))),
      endDiffRing_eq_of_π_eq φ (Function.surjInv_eq E.π_surjective (E.π x))]
    apply E.ι_injective
    rw [ι_endDiffRing, map_smul, ← smul_sub, ← algebraMap_smul B a (endDiffRing φ x),
      E.ι_algebraMap_smul, ι_endDiffRing]

/-- The `A`-derivation `B → M` associated to an endomorphism `φ : E ⟶ E` of a square-zero
extension, uniquely characterized by `E.ι (derivationOfEnd φ (E.π x)) = φ.toAlgHom x - x`. -/
noncomputable def derivationOfEnd {E : SquareZeroExtension.{w} A B M} (φ : E ⟶ E) :
    Derivation A B M :=
  Derivation.mk' (endDiffLinearMap φ) fun b₁ b₂ ↦ by
    obtain ⟨x, rfl⟩ := E.π_surjective b₁; obtain ⟨y, rfl⟩ := E.π_surjective b₂
    have hπ : ∀ z : E.Ring, endDiffLinearMap φ (E.π z) = endDiffRing φ z := fun z ↦
      endDiffRing_eq_of_π_eq φ (Function.surjInv_eq E.π_surjective (E.π z))
    rw [← map_mul E.π x y, hπ (x * y), hπ x, hπ y]; apply E.ι_injective
    rw [ι_endDiffRing, map_add, ← mul_ι, ← ι_mul, map_mul,
      sub_eq_iff_eq_add.1 (ι_endDiffRing φ x).symm,
      sub_eq_iff_eq_add.1 (ι_endDiffRing φ y).symm, add_mul, mul_add, mul_add, ι_mul_ι, zero_add]
    abel

/-- Defining kernel identity `E.ι (derivationOfEnd φ (E.π x)) = φ.toAlgHom x - x`. -/
@[simp, grind =] theorem ι_derivationOfEnd_π {E : SquareZeroExtension.{w} A B M} (φ : E ⟶ E)
    (x : E.Ring) : E.ι (derivationOfEnd φ (E.π x)) = φ.toAlgHom x - x := by
  change E.ι (endDiffRing φ (Function.surjInv E.π_surjective (E.π x))) = φ.toAlgHom x - x
  rw [endDiffRing_eq_of_π_eq φ (Function.surjInv_eq E.π_surjective (E.π x)), ι_endDiffRing]

/-- Explicit formula for `E.ι (derivationOfEnd φ b)` via `Function.surjInv E.π_surjective`. -/
theorem derivationOfEnd_def {E : SquareZeroExtension.{w} A B M} (φ : E ⟶ E) (b : B) :
    E.ι (derivationOfEnd φ b) =
      φ.toAlgHom (Function.surjInv E.π_surjective b) - Function.surjInv E.π_surjective b := by
  conv_lhs => rw [← Function.surjInv_eq E.π_surjective b]
  exact ι_derivationOfEnd_π φ _

/-- Uniqueness characterization of `derivationOfEnd φ` on elements of `E.Ring`. -/
theorem derivationOfEnd_eq_iff {E : SquareZeroExtension.{w} A B M} (φ : E ⟶ E)
    (d : Derivation A B M) :
    derivationOfEnd φ = d ↔ ∀ x : E.Ring, E.ι (d (E.π x)) = φ.toAlgHom x - x := by
  refine ⟨fun h x ↦ h ▸ ι_derivationOfEnd_π φ x, fun h ↦ ?_⟩
  ext b; obtain ⟨x, rfl⟩ := E.π_surjective b
  exact E.ι_injective ((ι_derivationOfEnd_π φ x).trans (h x).symm)

/-- The identity endomorphism corresponds to the zero derivation. -/
@[simp, grind =] theorem derivationOfEnd_id (E : SquareZeroExtension.{w} A B M) :
    derivationOfEnd (𝟙 E) = 0 := by
  ext b; obtain ⟨x, rfl⟩ := E.π_surjective b; apply E.ι_injective; simp

/-- Composition of extension endomorphisms corresponds to addition of derivations. -/
@[simp, grind =] theorem derivationOfEnd_comp {E : SquareZeroExtension.{w} A B M} (φ ψ : E ⟶ E) :
    derivationOfEnd (φ ≫ ψ) = derivationOfEnd φ + derivationOfEnd ψ := by
  ext b; obtain ⟨x, rfl⟩ := E.π_surjective b; apply E.ι_injective
  have h₁ := ι_derivationOfEnd_π (φ ≫ ψ) x
  have h₂ := ι_derivationOfEnd_π ψ (φ.toAlgHom x); rw [Hom.π_toAlgHom] at h₂
  rw [add_apply, map_add, h₁, comp_toAlgHom, AlgHom.comp_apply, ι_derivationOfEnd_π, h₂]; abel

/-- Categorical inverse of an endomorphism corresponds to negation of its derivation. -/
@[simp, grind =] theorem derivationOfEnd_inv {E : SquareZeroExtension.{w} A B M} (φ : E ⟶ E) :
    derivationOfEnd (CategoryTheory.inv φ) = -derivationOfEnd φ := by
  apply eq_neg_of_add_eq_zero_right
  rw [← derivationOfEnd_comp, IsIso.hom_inv_id, derivationOfEnd_id]

/-- `derivationOfEnd` is left-inverse to `autOfDerivation E`. -/
@[simp, grind =] theorem derivationOfEnd_autOfDerivation (E : SquareZeroExtension.{w} A B M)
    (d : Derivation A B M) : derivationOfEnd (autOfDerivation E d) = d := by
  ext b; obtain ⟨x, rfl⟩ := E.π_surjective b; apply E.ι_injective; simp

/-- `autOfDerivation E` is left-inverse to `derivationOfEnd`. -/
@[simp, grind =] theorem autOfDerivation_derivationOfEnd {E : SquareZeroExtension.{w} A B M}
    (φ : E ⟶ E) : autOfDerivation E (derivationOfEnd φ) = φ := by ext x; simp

/-- Bijection between `A`-derivations `B → M` and endomorphisms `E ⟶ E` of `E`. -/
noncomputable def derivationEquivEnd (E : SquareZeroExtension.{w} A B M) :
    Derivation A B M ≃ (E ⟶ E) where
  toFun := autOfDerivation E
  invFun := derivationOfEnd
  left_inv := derivationOfEnd_autOfDerivation E
  right_inv := autOfDerivation_derivationOfEnd

/-- Forward evaluation of `derivationEquivEnd` as `autOfDerivation`. -/
@[simp, grind =] theorem derivationEquivEnd_apply (E : SquareZeroExtension.{w} A B M)
    (d : Derivation A B M) : derivationEquivEnd E d = autOfDerivation E d := (rfl)

/-- Inverse evaluation of `derivationEquivEnd` as `derivationOfEnd`. -/
@[simp, grind =] theorem derivationEquivEnd_symm_apply (E : SquareZeroExtension.{w} A B M)
    (φ : E ⟶ E) : (derivationEquivEnd E).symm φ = derivationOfEnd φ := (rfl)

/-- Group isomorphism between `Multiplicative (Derivation A B M)` and `CategoryTheory.Aut E`. -/
noncomputable def derivationMulEquivAut (E : SquareZeroExtension.{w} A B M) :
    Multiplicative (Derivation A B M) ≃* Aut E where
  toFun d := Aut.of (isoOfDerivation E d.toAdd)
  invFun f := Multiplicative.ofAdd (derivationOfEnd f.asIso.hom)
  left_inv d := by simp
  right_inv f := by ext1; ext1; exact autOfDerivation_derivationOfEnd f.asIso.hom
  map_mul' d₁ d₂ := by
    ext1; ext1; simpa using end_comm (autOfDerivation E d₁.toAdd) (autOfDerivation E d₂.toAdd)

/-- Underlying self-isomorphism of `derivationMulEquivAut E d`. -/
@[simp, grind =] theorem derivationMulEquivAut_apply_asIso (E : SquareZeroExtension.{w} A B M)
    (d : Multiplicative (Derivation A B M)) :
    (derivationMulEquivAut E d).asIso = isoOfDerivation E d.toAdd := (rfl)

/-- Inverse evaluation of `derivationMulEquivAut`. -/
@[simp, grind =] theorem derivationMulEquivAut_symm_apply (E : SquareZeroExtension.{w} A B M)
    (f : Aut E) :
    (derivationMulEquivAut E).symm f = Multiplicative.ofAdd (derivationOfEnd f.asIso.hom) := (rfl)

/-- Additive isomorphism between `Derivation A B M` and `Additive (CategoryTheory.Aut E)`. -/
noncomputable def derivationAddEquivAut (E : SquareZeroExtension.{w} A B M) :
    Derivation A B M ≃+ Additive (Aut E) where
  toFun d := Additive.ofMul (Aut.of (isoOfDerivation E d))
  invFun f := derivationOfEnd f.toMul.asIso.hom
  left_inv d := by simp
  right_inv f := by ext1; ext1; ext1; exact autOfDerivation_derivationOfEnd f.toMul.asIso.hom
  map_add' d₁ d₂ := by
    rw [← ofMul_mul]; congr 1; ext1; ext1
    simpa using end_comm (autOfDerivation E d₁) (autOfDerivation E d₂)

/-- Underlying multiplicative automorphism of `derivationAddEquivAut E d`. -/
@[simp, grind =] theorem toMul_derivationAddEquivAut_apply (E : SquareZeroExtension.{w} A B M)
    (d : Derivation A B M) :
    (derivationAddEquivAut E d).toMul = Aut.of (isoOfDerivation E d) := (rfl)

/-- Inverse evaluation of `derivationAddEquivAut`. -/
@[simp, grind =] theorem derivationAddEquivAut_symm_apply (E : SquareZeroExtension.{w} A B M)
    (f : Additive (Aut E)) :
    (derivationAddEquivAut E).symm f = derivationOfEnd f.toMul.asIso.hom := (rfl)

/-- Pushing out `autOfDerivation E d` along `f : M →ₗ[B] N` yields the automorphism attached to
`f.compDer d`. -/
@[simp, grind =] theorem pushoutMap_autOfDerivation {N : Type t'} [AddCommGroup N] [Module B N]
    [Module A N] [IsScalarTower A B N] (E : SquareZeroExtension.{w} A B M) (f : M →ₗ[B] N)
    (d : Derivation A B M) :
    pushoutMap f (autOfDerivation E d) = autOfDerivation (E.pushout f) (f.compDer d) := by
  apply pushout_hom_ext; intro x; simp

end DerivationOfEnd

/-! ### 2. Torsor action of derivations on splittings -/

section SplittingAction

variable {A : Type u} {B : Type v} {M : Type t} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module B M] {E : SquareZeroExtension.{w} A B M}

private noncomputable def Splitting.vsubFun (s₁ s₂ : E.Splitting) (b : B) : M :=
  ((E.exact (s₁.toAlgHom b - s₂.toAlgHom b)).1 (by simp)).choose

private theorem Splitting.ι_vsubFun (s₁ s₂ : E.Splitting) (b : B) :
    E.ι (Splitting.vsubFun s₁ s₂ b) = s₁.toAlgHom b - s₂.toAlgHom b :=
  ((E.exact (s₁.toAlgHom b - s₂.toAlgHom b)).1 (by simp)).choose_spec

/-- Transporting a splitting along `𝟙 E` fixes it. -/
@[simp, grind =] theorem Splitting.map_id (s : E.Splitting) : s.map (𝟙 E) = s := by ext b; simp

/-- Functoriality of `Splitting.map` under categorical composition. -/
@[simp, grind =] theorem Splitting.map_comp {F G : SquareZeroExtension.{w} A B M}
    (φ : E ⟶ F) (ψ : F ⟶ G) (s : E.Splitting) : (s.map φ).map ψ = s.map (φ ≫ ψ) := by ext b; simp

/-- Bijection `E.Splitting ≃ F.Splitting` induced by a morphism `φ : E ⟶ F` of square-zero
extensions, with inverse `Splitting.map (inv φ)`. -/
noncomputable def Splitting.mapEquiv {F : SquareZeroExtension.{w} A B M} (φ : E ⟶ F) :
    E.Splitting ≃ F.Splitting where
  toFun := Splitting.map φ
  invFun := Splitting.map (CategoryTheory.inv φ)
  left_inv s := by rw [Splitting.map_comp, IsIso.hom_inv_id, Splitting.map_id]
  right_inv s := by rw [Splitting.map_comp, IsIso.inv_hom_id, Splitting.map_id]

/-- Explicit characterization of `Splitting.mapEquiv φ` as `Splitting.map φ`. -/
theorem Splitting.mapEquiv_def {F : SquareZeroExtension.{w} A B M} (φ : E ⟶ F) :
    ⇑(Splitting.mapEquiv φ) = Splitting.map φ := (rfl)

/-- Forward evaluation of `Splitting.mapEquiv φ` as `Splitting.map φ`. -/
@[simp, grind =] theorem Splitting.mapEquiv_apply {F : SquareZeroExtension.{w} A B M}
    (φ : E ⟶ F) (s : E.Splitting) : Splitting.mapEquiv φ s = s.map φ := (rfl)

/-- The inverse of `Splitting.mapEquiv φ` is `Splitting.mapEquiv (CategoryTheory.inv φ)`. -/
@[simp, grind =] theorem Splitting.mapEquiv_symm {F : SquareZeroExtension.{w} A B M}
    (φ : E ⟶ F) : (Splitting.mapEquiv φ).symm = Splitting.mapEquiv (CategoryTheory.inv φ) :=
  Equiv.ext fun _ ↦ rfl

variable [Module A M]

private def Splitting.vaddAlgHom (d : Derivation A B M) (s : E.Splitting) : B →ₐ[A] E.Ring where
  toFun b := s.toAlgHom b + E.ι (d b)
  map_one' := by rw [map_one, Derivation.map_one_eq_zero, map_zero, add_zero]
  map_mul' b₁ b₂ := by
    simp only [map_mul, Derivation.leibniz, map_add, add_mul, mul_add, mul_ι, ι_mul,
      Splitting.π_toAlgHom, π_ι, zero_smul, map_zero, add_zero]; abel
  map_zero' := by rw [map_zero, map_zero, map_zero, add_zero]
  map_add' b₁ b₂ := by simp only [map_add]; abel
  commutes' a := by rw [s.toAlgHom.commutes, Derivation.map_algebraMap, map_zero, add_zero]

/-- Translation of a splitting `s : E.Splitting` by `d : Derivation A B M`, sending `b` to
`s.toAlgHom b + E.ι (d b)`. -/
def Splitting.vadd (d : Derivation A B M) (s : E.Splitting) : E.Splitting where
  toAlgHom := Splitting.vaddAlgHom d s
  π_toAlgHom b := by simp [Splitting.vaddAlgHom]

/-- Derivations `Derivation A B M` act additively via `+ᵥ` on `E.Splitting`. -/
scoped instance Splitting.instVAdd : VAdd (Derivation A B M) E.Splitting := ⟨Splitting.vadd⟩

/-- Function-level formula for `(d +ᵥ s).toAlgHom`. -/
theorem Splitting.vadd_def (d : Derivation A B M) (s : E.Splitting) :
    ⇑(d +ᵥ s).toAlgHom = fun b ↦ s.toAlgHom b + E.ι (d b) := (rfl)

/-- Pointwise evaluation formula for `(d +ᵥ s).toAlgHom`. -/
@[simp, grind =] theorem Splitting.vadd_toAlgHom_apply (d : Derivation A B M) (s : E.Splitting)
    (b : B) : (d +ᵥ s).toAlgHom b = s.toAlgHom b + E.ι (d b) := (rfl)

/-- `Derivation A B M` acts on `E.Splitting` as an additive group action. -/
scoped instance Splitting.instAddAction : AddAction (Derivation A B M) E.Splitting where
  zero_vadd s := by ext b; simp
  add_vadd d₁ d₂ s := by ext b; simp only [Splitting.vadd_toAlgHom_apply, add_apply, map_add]; abel

/-- Acting on a splitting `s` by `autOfDerivation E d` equals translating `s` by `d`. -/
@[simp, grind =] theorem Splitting.map_autOfDerivation (d : Derivation A B M) (s : E.Splitting) :
    s.map (autOfDerivation E d) = d +ᵥ s := by ext b; simp

/-- Transporting a splitting along a morphism of extensions is equivariant for `+ᵥ`. -/
@[simp, grind =] theorem Splitting.map_vadd {F : SquareZeroExtension.{w} A B M} (φ : E ⟶ F)
    (d : Derivation A B M) (s : E.Splitting) : (d +ᵥ s).map φ = d +ᵥ s.map φ := by ext b; simp

/-- Translating a splitting `s` by `d` fixes `s` if and only if `d = 0`. -/
@[simp] theorem Splitting.vadd_eq_self_iff {d : Derivation A B M} {s : E.Splitting} :
    d +ᵥ s = s ↔ d = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, zero_vadd]⟩
  ext b; apply E.ι_injective; simpa using congrArg (fun t ↦ t.toAlgHom b) h

end SplittingAction

section SplittingTorsor

variable {A : Type u} {B : Type v} {M : Type t} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module B M] [Module A M] [IsScalarTower A B M]
  {E : SquareZeroExtension.{w} A B M}

/-- The difference derivation `s₁ - s₂ : Derivation A B M` of two splittings of `E`, uniquely
characterized by `E.ι ((Splitting.vsub s₁ s₂) b) = s₁.toAlgHom b - s₂.toAlgHom b`. -/
noncomputable def Splitting.vsub (s₁ s₂ : E.Splitting) : Derivation A B M :=
  Derivation.mk'
    { toFun := Splitting.vsubFun s₁ s₂
      map_add' b₁ b₂ := by
        apply E.ι_injective
        rw [map_add, Splitting.ι_vsubFun, Splitting.ι_vsubFun, Splitting.ι_vsubFun,
          map_add, map_add]; abel
      map_smul' a b := by
        apply E.ι_injective
        rw [RingHom.id_apply, ← algebraMap_smul B a (Splitting.vsubFun s₁ s₂ b),
          E.ι_algebraMap_smul, Splitting.ι_vsubFun, Splitting.ι_vsubFun, map_smul, map_smul,
          smul_sub] }
    fun b₁ b₂ ↦ by
      apply E.ι_injective; simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Splitting.ι_vsubFun, map_add, ← Splitting.π_toAlgHom s₂ b₁,
        ← Splitting.π_toAlgHom s₂ b₂, ← mul_ι, ← ι_mul, Splitting.π_toAlgHom,
        Splitting.π_toAlgHom, map_mul, map_mul,
        sub_eq_iff_eq_add.1 (Splitting.ι_vsubFun s₁ s₂ b₁).symm,
        sub_eq_iff_eq_add.1 (Splitting.ι_vsubFun s₁ s₂ b₂).symm, add_mul, mul_add, mul_add,
        ι_mul_ι, zero_add]; abel

/-- Torsor subtraction `-ᵥ` on `E.Splitting` valued in `Derivation A B M`. -/
noncomputable scoped instance Splitting.instVSub : VSub (Derivation A B M) E.Splitting :=
  ⟨Splitting.vsub⟩

/-- Explicit characterization of `s₁ -ᵥ s₂` as `Splitting.vsub s₁ s₂`. -/
theorem Splitting.vsub_def (s₁ s₂ : E.Splitting) : s₁ -ᵥ s₂ = Splitting.vsub s₁ s₂ := (rfl)

/-- Defining identity `E.ι ((s₁ -ᵥ s₂) b) = s₁.toAlgHom b - s₂.toAlgHom b`. -/
@[simp, grind =] theorem Splitting.ι_vsub_apply (s₁ s₂ : E.Splitting) (b : B) :
    E.ι ((s₁ -ᵥ s₂) b) = s₁.toAlgHom b - s₂.toAlgHom b := Splitting.ι_vsubFun s₁ s₂ b

/-- Uniqueness characterization of the difference derivation `s₁ -ᵥ s₂`. -/
theorem Splitting.vsub_eq_iff (s₁ s₂ : E.Splitting) (d : Derivation A B M) :
    s₁ -ᵥ s₂ = d ↔ ∀ b : B, E.ι (d b) = s₁.toAlgHom b - s₂.toAlgHom b := by
  refine ⟨fun h b ↦ h ▸ Splitting.ι_vsub_apply s₁ s₂ b, fun h ↦ ?_⟩
  ext b; exact E.ι_injective ((Splitting.ι_vsub_apply s₁ s₂ b).trans (h b).symm)

/-- Translating `s₂` by `s₁ -ᵥ s₂` recovers `s₁` (without assuming `Nonempty E.Splitting`). -/
theorem Splitting.vsub_vadd' (s₁ s₂ : E.Splitting) : (s₁ -ᵥ s₂) +ᵥ s₂ = s₁ := by ext b; simp

/-- Subtracting `s` from `d +ᵥ s` recovers `d` (without assuming `Nonempty E.Splitting`). -/
theorem Splitting.vadd_vsub' (d : Derivation A B M) (s : E.Splitting) : (d +ᵥ s) -ᵥ s = d := by
  ext b; apply E.ι_injective; simp

/-- Subtracting a splitting from itself yields the zero derivation. -/
theorem Splitting.vsub_self (s : E.Splitting) : s -ᵥ s = (0 : Derivation A B M) := by
  simpa using Splitting.vadd_vsub' (0 : Derivation A B M) s

/-- The difference derivation `s₁ -ᵥ s₂` vanishes if and only if `s₁ = s₂`. -/
@[simp] theorem Splitting.vsub_eq_zero_iff_eq {s₁ s₂ : E.Splitting} :
    s₁ -ᵥ s₂ = (0 : Derivation A B M) ↔ s₁ = s₂ :=
  ⟨fun h ↦ by rw [← Splitting.vsub_vadd' s₁ s₂, h, zero_vadd], fun h ↦ h ▸ Splitting.vsub_self s₁⟩

/-- When `E` splits, `E.Splitting` is an additive torsor under `Derivation A B M`. -/
noncomputable scoped instance Splitting.instAddTorsor [Nonempty E.Splitting] :
    AddTorsor (Derivation A B M) E.Splitting where
  nonempty := inferInstance
  vsub_vadd' := Splitting.vsub_vadd'
  vadd_vsub' := Splitting.vadd_vsub'

/-- Difference of splittings is preserved under morphisms of square-zero extensions. -/
@[simp, grind =] theorem Splitting.vsub_map {F : SquareZeroExtension.{w} A B M} (φ : E ⟶ F)
    (s₁ s₂ : E.Splitting) : s₁.map φ -ᵥ s₂.map φ = s₁ -ᵥ s₂ := by
  ext b; apply F.ι_injective
  rw [Splitting.ι_vsub_apply, ← φ.toAlgHom_ι, Splitting.ι_vsub_apply, map_sub,
    Splitting.map_toAlgHom, Splitting.map_toAlgHom, AlgHom.comp_apply, AlgHom.comp_apply]

/-- Pushout of splittings along `f : M →ₗ[B] N` is equivariant with respect to `f.compDer`. -/
@[simp, grind =] theorem Splitting.pushout_vadd {N : Type t'} [AddCommGroup N] [Module B N]
    [Module A N] [IsScalarTower A B N] (f : M →ₗ[B] N) (d : Derivation A B M) (s : E.Splitting) :
    (d +ᵥ s).pushout f = f.compDer d +ᵥ s.pushout f := by ext b; simp

/-- Difference of pushed-out splittings equals `f.compDer` applied to their difference. -/
@[simp, grind =] theorem Splitting.vsub_pushout {N : Type t'} [AddCommGroup N] [Module B N]
    [Module A N] [IsScalarTower A B N] (f : M →ₗ[B] N) (s₁ s₂ : E.Splitting) :
    s₁.pushout f -ᵥ s₂.pushout f = f.compDer (s₁ -ᵥ s₂) := by
  conv_lhs => rw [← Splitting.vsub_vadd' s₁ s₂, Splitting.pushout_vadd, Splitting.vadd_vsub']

end SplittingTorsor

open scoped PaperLib.SquareZeroExtension.Splitting

section TrivialExtensionTorsor

variable (A : Type u) (B : Type v) (M : Type t) [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module B M] [Module Bᵐᵒᵖ M] [IsCentralScalar B M]
  [Module A M] [IsScalarTower A B M] [IsScalarTower A Bᵐᵒᵖ M]

/-- The trivial square-zero extension always has a nonempty torsor of splittings. -/
scoped instance instNonemptySplittingSquareZero : Nonempty (squareZero A B M).Splitting :=
  ⟨squareZeroSplitting A B M⟩

/-- Canonical trivialization `Derivation A B M ≃ (squareZero A B M).Splitting` anchored at the
zero-section `squareZeroSplitting A B M`. -/
noncomputable def squareZeroSplittingEquiv :
    Derivation A B M ≃ (squareZero A B M).Splitting where
  toFun d := d +ᵥ squareZeroSplitting A B M
  invFun s := s -ᵥ squareZeroSplitting A B M
  left_inv d := Splitting.vadd_vsub' d (squareZeroSplitting A B M)
  right_inv s := Splitting.vsub_vadd' s (squareZeroSplitting A B M)

/-- Forward evaluation of `squareZeroSplittingEquiv` by translating `squareZeroSplitting`. -/
@[simp, grind =] theorem squareZeroSplittingEquiv_apply (d : Derivation A B M) :
    squareZeroSplittingEquiv A B M d = d +ᵥ squareZeroSplitting A B M := (rfl)

/-- Inverse evaluation of `squareZeroSplittingEquiv` as subtraction from
`squareZeroSplitting`. -/
@[simp, grind =] theorem squareZeroSplittingEquiv_symm_apply (s : (squareZero A B M).Splitting) :
    (squareZeroSplittingEquiv A B M).symm s = s -ᵥ squareZeroSplitting A B M := (rfl)

/-- Explicit `TrivSqZeroExt` coordinate formula for `squareZeroSplittingEquiv`. -/
theorem squareZeroSplittingEquiv_toAlgHom_apply (d : Derivation A B M) (b : B) :
    (squareZeroSplittingEquiv A B M d).toAlgHom b = inl b + inr (d b) := by
  rw [squareZeroSplittingEquiv_apply, Splitting.vadd_toAlgHom_apply,
    squareZeroSplitting_toAlgHom, squareZero_ι]; rfl

/-- Subtracting `squareZeroSplitting A B M` from `s` evaluates to `(s.toAlgHom b).snd`. -/
@[simp, grind =] theorem vsub_squareZeroSplitting_apply
    (s : (squareZero A B M).Splitting) (b : B) :
    (s -ᵥ squareZeroSplitting A B M) b = (s.toAlgHom b).snd := by
  have h : (inl b + inr ((s -ᵥ squareZeroSplitting A B M) b) : TrivSqZeroExt B M) =
      (s.toAlgHom b : TrivSqZeroExt B M) :=
    (squareZeroSplittingEquiv_toAlgHom_apply A B M (s -ᵥ squareZeroSplitting A B M) b).symm.trans
      (congrArg (fun t : (squareZero A B M).Splitting ↦ (t.toAlgHom b : TrivSqZeroExt B M))
        ((squareZeroSplittingEquiv A B M).apply_symm_apply s))
  simpa using congrArg snd h

/-- Explicit second-projection coordinate formula for `(squareZeroSplittingEquiv A B M).symm`. -/
@[grind =] theorem squareZeroSplittingEquiv_symm_apply_apply
    (s : (squareZero A B M).Splitting) (b : B) :
    (squareZeroSplittingEquiv A B M).symm s b = (s.toAlgHom b).snd :=
  vsub_squareZeroSplitting_apply A B M s b

end TrivialExtensionTorsor

/-! ### 3. Torsor of algebra lifts along an algebra tower -/

section LiftBasic

variable {A : Type u} {B : Type v} {M : Type t} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module B M]

/-- An `A`-algebra lift of `algebraMap T B : T → B` along a square-zero extension `E → B` for an
algebra tower `A → T → B`. -/
@[ext]
structure Lift (E : SquareZeroExtension.{w} A B M) (T : Type v')
    [CommRing T] [Algebra A T] [Algebra T B] where
  /-- The underlying `A`-algebra homomorphism `T →ₐ[A] E.Ring`. -/
  toAlgHom : T →ₐ[A] E.Ring
  /-- Compatibility with `E.π` and `algebraMap T B`. -/
  π_toAlgHom (t : T) : E.π (toAlgHom t) = algebraMap T B t

attribute [simp, grind =] Lift.π_toAlgHom

section Map

variable {E F : SquareZeroExtension.{w} A B M} {T : Type v'} [CommRing T] [Algebra A T]
  [Algebra T B]

private noncomputable def Lift.vsubFun (l₁ l₂ : Lift E T) (t : T) : M :=
  ((E.exact (l₁.toAlgHom t - l₂.toAlgHom t)).1 (by simp)).choose

private theorem Lift.ι_vsubFun (l₁ l₂ : Lift E T) (t : T) :
    E.ι (Lift.vsubFun l₁ l₂ t) = l₁.toAlgHom t - l₂.toAlgHom t :=
  ((E.exact (l₁.toAlgHom t - l₂.toAlgHom t)).1 (by simp)).choose_spec

/-- Composing `E.π` with `l.toAlgHom` recovers `IsScalarTower.toAlgHom A T B`. -/
@[simp, grind =] theorem Lift.π_comp_toAlgHom [IsScalarTower A T B] (l : Lift E T) :
    E.π.comp l.toAlgHom = IsScalarTower.toAlgHom A T B := by ext t; simp

/-- Transport an `A`-algebra lift along a morphism of square-zero extensions. -/
def Lift.map (φ : E ⟶ F) (l : Lift E T) : Lift F T where
  toAlgHom := φ.toAlgHom.comp l.toAlgHom
  π_toAlgHom t := by simp

/-- Explicit formula for `(l.map φ).toAlgHom`. -/
theorem Lift.map_def (φ : E ⟶ F) (l : Lift E T) :
    (l.map φ).toAlgHom = φ.toAlgHom.comp l.toAlgHom := (rfl)

/-- Pointwise evaluation formula for `(l.map φ).toAlgHom`. -/
@[simp, grind =] theorem Lift.map_toAlgHom_apply (φ : E ⟶ F) (l : Lift E T) (t : T) :
    (l.map φ).toAlgHom t = φ.toAlgHom (l.toAlgHom t) := (rfl)

end Map

/-- Equivalence between splittings of `E.pullback T` and `A`-algebra lifts `Lift E T` of `T → B`,
bridging `TauCeti.SquareZeroExtension.splittingPullbackEquiv`. -/
noncomputable def splittingPullbackEquivLift (E : SquareZeroExtension.{w} A B M) (T : Type v')
    [CommRing T] [Algebra A T] [Algebra T B] [IsScalarTower A T B]
    [Module T M] [IsScalarTower T B M] :
    (E.pullback T).Splitting ≃ Lift E T :=
  (E.splittingPullbackEquiv T).trans
    { toFun g := ⟨g.val, fun t ↦ by simpa using AlgHom.congr_fun g.property t⟩
      invFun l := ⟨l.toAlgHom, l.π_comp_toAlgHom⟩
      left_inv g := Subtype.ext rfl
      right_inv l := Lift.ext rfl }

/-- Underlying `A`-algebra map of `splittingPullbackEquivLift`. -/
theorem splittingPullbackEquivLift_def (E : SquareZeroExtension.{w} A B M) (T : Type v')
    [CommRing T] [Algebra A T] [Algebra T B] [IsScalarTower A T B]
    [Module T M] [IsScalarTower T B M] (s : (E.pullback T).Splitting) :
    (splittingPullbackEquivLift E T s).toAlgHom =
      (AlgHom.pullbackFst E.π (IsScalarTower.toAlgHom A T B)).comp s.toAlgHom := by
  simp [splittingPullbackEquivLift]

/-- Pointwise evaluation of `(splittingPullbackEquivLift E T s).toAlgHom`. -/
@[simp, grind =] theorem splittingPullbackEquivLift_toAlgHom_apply
    (E : SquareZeroExtension.{w} A B M) (T : Type v') [CommRing T] [Algebra A T] [Algebra T B]
    [IsScalarTower A T B] [Module T M] [IsScalarTower T B M] (s : (E.pullback T).Splitting)
    (t : T) :
    (splittingPullbackEquivLift E T s).toAlgHom t =
      AlgHom.pullbackFst E.π (IsScalarTower.toAlgHom A T B) (s.toAlgHom t) := by
  simp [splittingPullbackEquivLift]

/-- Evaluating `AlgHom.pullbackFst` on `(splittingPullbackEquivLift E T).symm l` recovers
`l.toAlgHom`. -/
@[simp, grind =] theorem pullbackFst_splittingPullbackEquivLift_symm_toAlgHom_apply
    (E : SquareZeroExtension.{w} A B M) (T : Type v') [CommRing T] [Algebra A T] [Algebra T B]
    [IsScalarTower A T B] [Module T M] [IsScalarTower T B M] (l : Lift E T) (t : T) :
    AlgHom.pullbackFst E.π (IsScalarTower.toAlgHom A T B)
        (((splittingPullbackEquivLift E T).symm l).toAlgHom t) = l.toAlgHom t := by
  simp [splittingPullbackEquivLift]

end LiftBasic

section LiftAction

variable {A : Type u} {B : Type v} {T : Type v'} {M : Type t}
  [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M] [Module B M]
  [CommRing T] [Algebra A T] [Algebra T B] [Module T M] [Module A M] [IsScalarTower T B M]
  {E : SquareZeroExtension.{w} A B M}

private def Lift.vaddAlgHom (d : Derivation A T M) (l : Lift E T) : T →ₐ[A] E.Ring where
  toFun t := l.toAlgHom t + E.ι (d t)
  map_one' := by rw [map_one, Derivation.map_one_eq_zero, map_zero, add_zero]
  map_mul' t₁ t₂ := by
    simp only [map_mul, Derivation.leibniz, map_add, add_mul, mul_add, mul_ι, ι_mul,
      Lift.π_toAlgHom, algebraMap_smul, π_ι, zero_smul, map_zero, add_zero]; abel
  map_zero' := by rw [map_zero, map_zero, map_zero, add_zero]
  map_add' t₁ t₂ := by simp only [map_add]; abel
  commutes' a := by rw [l.toAlgHom.commutes, Derivation.map_algebraMap, map_zero, add_zero]

/-- Translation of an `A`-algebra lift `l : Lift E T` by `d : Derivation A T M`, sending `t` to
`l.toAlgHom t + E.ι (d t)`. -/
def Lift.vadd (d : Derivation A T M) (l : Lift E T) : Lift E T where
  toAlgHom := Lift.vaddAlgHom d l
  π_toAlgHom t := by simp [Lift.vaddAlgHom]

namespace Lift

/-- Derivations `Derivation A T M` act additively via `+ᵥ` on `Lift E T`. -/
instance instVAdd : VAdd (Derivation A T M) (Lift E T) := ⟨vadd⟩

end Lift

/-- Function-level formula for `(d +ᵥ l).toAlgHom`. -/
theorem Lift.vadd_def (d : Derivation A T M) (l : Lift E T) :
    ⇑(d +ᵥ l).toAlgHom = fun t ↦ l.toAlgHom t + E.ι (d t) := (rfl)

/-- Pointwise evaluation formula for `(d +ᵥ l).toAlgHom`. -/
@[simp, grind =] theorem Lift.vadd_toAlgHom_apply (d : Derivation A T M) (l : Lift E T) (t : T) :
    (d +ᵥ l).toAlgHom t = l.toAlgHom t + E.ι (d t) := (rfl)

namespace Lift

/-- `Derivation A T M` acts on `Lift E T` as an additive group action. -/
instance instAddAction : AddAction (Derivation A T M) (Lift E T) where
  zero_vadd l := by ext t; simp
  add_vadd d₁ d₂ l := by ext t; simp only [vadd_toAlgHom_apply, add_apply, map_add]; abel

end Lift

/-- Transporting an algebra lift along a morphism of extensions is equivariant for `+ᵥ`. -/
@[simp, grind =] theorem Lift.map_vadd {F : SquareZeroExtension.{w} A B M} (φ : E ⟶ F)
    (d : Derivation A T M) (l : Lift E T) : (d +ᵥ l).map φ = d +ᵥ l.map φ := by ext t; simp

/-- Translating an algebra lift `l` by `d` fixes `l` if and only if `d = 0`. -/
@[simp] theorem Lift.vadd_eq_self_iff {d : Derivation A T M} {l : Lift E T} :
    d +ᵥ l = l ↔ d = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, zero_vadd]⟩
  ext t; apply E.ι_injective; simpa using congrArg (fun r ↦ r.toAlgHom t) h

/-- `splittingPullbackEquivLift` intertwines the `+ᵥ` actions of `Derivation A T M`. -/
@[simp, grind =] theorem splittingPullbackEquivLift_vadd [IsScalarTower A T B]
    (E : SquareZeroExtension.{w} A B M) (d : Derivation A T M)
    (s : (E.pullback T).Splitting) :
    splittingPullbackEquivLift E T (d +ᵥ s) = d +ᵥ splittingPullbackEquivLift E T s := by
  ext t
  simp only [splittingPullbackEquivLift_toAlgHom_apply, Lift.vadd_toAlgHom_apply]
  have h : (d +ᵥ s).toAlgHom t = s.toAlgHom t + (E.pullback T).ι (d t) := rfl
  rw [h, map_add, pullbackFst_ι]

/-- `(splittingPullbackEquivLift E T).symm` intertwines the `+ᵥ` actions of
`Derivation A T M`. -/
@[simp, grind =] theorem splittingPullbackEquivLift_symm_vadd [IsScalarTower A T B]
    (E : SquareZeroExtension.{w} A B M) (d : Derivation A T M) (l : Lift E T) :
    (splittingPullbackEquivLift E T).symm (d +ᵥ l) =
      d +ᵥ (splittingPullbackEquivLift E T).symm l := by
  apply (splittingPullbackEquivLift E T).injective; simp

end LiftAction

section LiftTorsor

variable {A : Type u} {B : Type v} {T : Type v'} {M : Type t}
  [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M] [Module B M]
  [CommRing T] [Algebra A T] [Algebra T B] [Module T M] [Module A M]
  [IsScalarTower T B M] [IsScalarTower A T M] {E : SquareZeroExtension.{w} A B M}

private theorem Lift.ι_smul_of_lift (l : Lift E T) (a : A) (m : M) :
    E.ι (a • m) = a • E.ι m := by
  rw [Algebra.smul_def, ← l.toAlgHom.commutes a, mul_ι, l.π_toAlgHom, algebraMap_smul,
    algebraMap_smul]

/-- The difference derivation `l₁ - l₂ : Derivation A T M` of two `A`-algebra lifts in `Lift E T`,
characterized by `E.ι ((Lift.vsub l₁ l₂) t) = l₁.toAlgHom t - l₂.toAlgHom t`. -/
noncomputable def Lift.vsub (l₁ l₂ : Lift E T) : Derivation A T M :=
  Derivation.mk'
    { toFun := Lift.vsubFun l₁ l₂
      map_add' t₁ t₂ := by
        apply E.ι_injective
        rw [map_add, Lift.ι_vsubFun, Lift.ι_vsubFun, Lift.ι_vsubFun, map_add, map_add]; abel
      map_smul' a t := by
        apply E.ι_injective
        rw [RingHom.id_apply, Lift.ι_smul_of_lift l₁, Lift.ι_vsubFun, Lift.ι_vsubFun,
          map_smul, map_smul, smul_sub] }
    fun t₁ t₂ ↦ by
      apply E.ι_injective; simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lift.ι_vsubFun, map_add, ← algebraMap_smul B t₁, ← algebraMap_smul B t₂,
        ← Lift.π_toAlgHom l₂ t₁, ← Lift.π_toAlgHom l₂ t₂, ← mul_ι, ← ι_mul, map_mul, map_mul,
        sub_eq_iff_eq_add.1 (Lift.ι_vsubFun l₁ l₂ t₁).symm,
        sub_eq_iff_eq_add.1 (Lift.ι_vsubFun l₁ l₂ t₂).symm, add_mul, mul_add, mul_add,
        ι_mul_ι, zero_add]; abel

namespace Lift

/-- Torsor subtraction `-ᵥ` on `Lift E T` valued in `Derivation A T M`. -/
noncomputable instance instVSub : VSub (Derivation A T M) (Lift E T) := ⟨vsub⟩

end Lift

/-- Explicit characterization of `l₁ -ᵥ l₂` as `Lift.vsub l₁ l₂`. -/
theorem Lift.vsub_def (l₁ l₂ : Lift E T) : l₁ -ᵥ l₂ = Lift.vsub l₁ l₂ := (rfl)

/-- Defining identity `E.ι ((l₁ -ᵥ l₂) t) = l₁.toAlgHom t - l₂.toAlgHom t`. -/
@[simp, grind =] theorem Lift.ι_vsub_apply (l₁ l₂ : Lift E T) (t : T) :
    E.ι ((l₁ -ᵥ l₂) t) = l₁.toAlgHom t - l₂.toAlgHom t := Lift.ι_vsubFun l₁ l₂ t

/-- Uniqueness characterization of the difference derivation `l₁ -ᵥ l₂`. -/
theorem Lift.vsub_eq_iff (l₁ l₂ : Lift E T) (d : Derivation A T M) :
    l₁ -ᵥ l₂ = d ↔ ∀ t : T, E.ι (d t) = l₁.toAlgHom t - l₂.toAlgHom t := by
  refine ⟨fun h t ↦ h ▸ Lift.ι_vsub_apply l₁ l₂ t, fun h ↦ ?_⟩
  ext t; exact E.ι_injective ((Lift.ι_vsub_apply l₁ l₂ t).trans (h t).symm)

/-- Translating `l₂` by `l₁ -ᵥ l₂` recovers `l₁` (without assuming `Nonempty (Lift E T)`). -/
theorem Lift.vsub_vadd' (l₁ l₂ : Lift E T) : (l₁ -ᵥ l₂) +ᵥ l₂ = l₁ := by ext t; simp

/-- Subtracting `l` from `d +ᵥ l` recovers `d` (without assuming `Nonempty (Lift E T)`). -/
theorem Lift.vadd_vsub' (d : Derivation A T M) (l : Lift E T) : (d +ᵥ l) -ᵥ l = d := by
  ext t; apply E.ι_injective; simp

/-- Subtracting an algebra lift from itself yields the zero derivation. -/
theorem Lift.vsub_self (l : Lift E T) : l -ᵥ l = (0 : Derivation A T M) := by
  simpa using Lift.vadd_vsub' (0 : Derivation A T M) l

/-- The difference derivation `l₁ -ᵥ l₂` vanishes if and only if `l₁ = l₂`. -/
@[simp] theorem Lift.vsub_eq_zero_iff_eq {l₁ l₂ : Lift E T} :
    l₁ -ᵥ l₂ = (0 : Derivation A T M) ↔ l₁ = l₂ :=
  ⟨fun h ↦ by rw [← Lift.vsub_vadd' l₁ l₂, h, zero_vadd], fun h ↦ h ▸ Lift.vsub_self l₁⟩

namespace Lift

/-- When a lift of `T → B` to `E` exists, `Lift E T` is an additive torsor under
`Derivation A T M`. -/
noncomputable instance instAddTorsor [Nonempty (Lift E T)] :
    AddTorsor (Derivation A T M) (Lift E T) where
  nonempty := inferInstance
  vsub_vadd' := vsub_vadd'
  vadd_vsub' := vadd_vsub'

end Lift

/-- Difference of algebra lifts is preserved under morphisms of square-zero extensions. -/
@[simp, grind =] theorem Lift.vsub_map {F : SquareZeroExtension.{w} A B M} (φ : E ⟶ F)
    (l₁ l₂ : Lift E T) : l₁.map φ -ᵥ l₂.map φ = l₁ -ᵥ l₂ := by
  ext t; apply F.ι_injective
  rw [Lift.ι_vsub_apply, ← φ.toAlgHom_ι, Lift.ι_vsub_apply, map_sub,
    Lift.map_toAlgHom_apply, Lift.map_toAlgHom_apply]

/-- `splittingPullbackEquivLift` preserves torsor differences `-ᵥ` in `Derivation A T M`. -/
@[simp, grind =] theorem splittingPullbackEquivLift_vsub [IsScalarTower A T B]
    (E : SquareZeroExtension.{w} A B M) (s₁ s₂ : (E.pullback T).Splitting) :
    splittingPullbackEquivLift E T s₁ -ᵥ splittingPullbackEquivLift E T s₂ = s₁ -ᵥ s₂ := by
  conv_lhs =>
    rw [← Splitting.vsub_vadd' s₁ s₂, splittingPullbackEquivLift_vadd, Lift.vadd_vsub']

/-- `(splittingPullbackEquivLift E T).symm` preserves torsor differences `-ᵥ` in
`Derivation A T M`. -/
@[simp, grind =] theorem splittingPullbackEquivLift_symm_vsub [IsScalarTower A T B]
    (E : SquareZeroExtension.{w} A B M) (l₁ l₂ : Lift E T) :
    (splittingPullbackEquivLift E T).symm l₁ -ᵥ (splittingPullbackEquivLift E T).symm l₂ =
      l₁ -ᵥ l₂ := by
  conv_lhs =>
    rw [← Lift.vsub_vadd' l₁ l₂, splittingPullbackEquivLift_symm_vadd, Splitting.vadd_vsub']

end LiftTorsor

section LiftObstruction

variable {A : Type u} {B : Type v} {M : Type t} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module B M]

/-- An algebra map `T → B` in a tower `A → T → B` admits an `A`-algebra lift to `E` if and only if
the pullback obstruction `E.morphismObstruction T` vanishes in `Exal A T M`. -/
theorem nonempty_lift_iff_morphismObstruction_eq_zero (E : SquareZeroExtension.{max v t} A B M)
    (T : Type v) [CommRing T] [Algebra A T] [Algebra T B] [IsScalarTower A T B]
    [Module T M] [IsScalarTower T B M] [Module Tᵐᵒᵖ M] [IsCentralScalar T M]
    [Module A M] [IsScalarTower A T M] [IsScalarTower A Tᵐᵒᵖ M] :
    Nonempty (Lift E T) ↔ E.morphismObstruction T = 0 := by
  rw [E.morphismObstruction_eq_zero_iff T]
  exact ⟨fun ⟨l⟩ ↦ ⟨l.toAlgHom, l.π_comp_toAlgHom⟩,
    fun ⟨g, hg⟩ ↦ ⟨⟨g, fun t ↦ by simpa using AlgHom.congr_fun hg t⟩⟩⟩

end LiftObstruction

/-! ### 4. Non-vacuity and contrasting witnesses -/

section PolynomialWitness

variable (R : Type u) [CommRing R] [Nontrivial R]

/-- Over any nontrivial commutative ring `R`, `Derivation R (Polynomial R) (Polynomial R)` is
nontrivial, witnessed by `Polynomial.derivative' ≠ 0`. -/
theorem nontrivial_derivation_polynomial :
    Nontrivial (Derivation R (Polynomial R) (Polynomial R)) := by
  refine ⟨⟨Polynomial.derivative' (R := R), 0, fun h ↦ ?_⟩⟩
  have hX := Derivation.congr_fun h Polynomial.X; simp at hX

/-- Over any nontrivial commutative ring `R`,
`(squareZero R (Polynomial R) (Polynomial R)).Splitting` has at least two distinct splittings. -/
theorem nontrivial_splitting_squareZero_polynomial :
    Nontrivial ((squareZero R (Polynomial R) (Polynomial R)).Splitting) := by
  have : Nontrivial (Derivation R (Polynomial R) (Polynomial R)) :=
    nontrivial_derivation_polynomial R
  exact (squareZeroSplittingEquiv R (Polynomial R) (Polynomial R)).injective.nontrivial

/-- Over any nontrivial commutative ring `R`,
`CategoryTheory.Aut (squareZero R (Polynomial R) (Polynomial R))` is nontrivial. -/
theorem nontrivial_aut_squareZero_polynomial :
    Nontrivial (Aut (squareZero R (Polynomial R) (Polynomial R))) := by
  have : Nontrivial (Derivation R (Polynomial R) (Polynomial R)) :=
    nontrivial_derivation_polynomial R
  exact (derivationMulEquivAut (squareZero R (Polynomial R) (Polynomial R))).injective.nontrivial

/-- Over any nontrivial commutative ring `R`,
`Lift (squareZero R (Polynomial R) (Polynomial R)) (Polynomial R)` is nontrivial. -/
theorem nontrivial_lift_squareZero_polynomial :
    Nontrivial (Lift (squareZero R (Polynomial R) (Polynomial R)) (Polynomial R)) := by
  have hne : (Polynomial.derivative' (R := R)) ≠ 0 := by
    intro h; have hX := Derivation.congr_fun h Polynomial.X; simp at hX
  let l₀ : Lift (squareZero R (Polynomial R) (Polynomial R)) (Polynomial R) :=
    ⟨(squareZeroSplitting R (Polynomial R) (Polynomial R)).toAlgHom,
      (squareZeroSplitting R (Polynomial R) (Polynomial R)).π_toAlgHom⟩
  refine ⟨⟨Polynomial.derivative' (R := R) +ᵥ l₀, l₀, ?_⟩⟩
  rwa [Ne, Lift.vadd_eq_self_iff]

/-- Positive witness over `ℤ`: `(squareZero ℤ (Polynomial ℤ) (Polynomial ℤ)).Splitting` is
nontrivial. -/
theorem nontrivial_splitting_squareZero_int_polynomial :
    Nontrivial ((squareZero ℤ (Polynomial ℤ) (Polynomial ℤ)).Splitting) :=
  nontrivial_splitting_squareZero_polynomial ℤ

/-- Positive witness over `ℤ`: `CategoryTheory.Aut (squareZero ℤ (Polynomial ℤ) (Polynomial ℤ))` is
nontrivial. -/
theorem nontrivial_aut_squareZero_int_polynomial :
    Nontrivial (Aut (squareZero ℤ (Polynomial ℤ) (Polynomial ℤ))) :=
  nontrivial_aut_squareZero_polynomial ℤ

/-- Positive witness over `ℤ`: `Lift (squareZero ℤ (Polynomial ℤ) (Polynomial ℤ)) (Polynomial ℤ)`
is nontrivial. -/
theorem nontrivial_lift_squareZero_int_polynomial :
    Nontrivial (Lift (squareZero ℤ (Polynomial ℤ) (Polynomial ℤ)) (Polynomial ℤ)) :=
  nontrivial_lift_squareZero_polynomial ℤ

end PolynomialWitness

section SurjectiveAndZModFourWitness

/-- Whenever `algebraMap A B` is surjective, every `A`-derivation `B → M` vanishes. -/
theorem subsingleton_derivation_of_surjective {A : Type u} {B : Type v} {M : Type t}
    [CommSemiring A] [CommSemiring B] [Algebra A B] [AddCommMonoid M] [Module B M] [Module A M]
    (hsurj : Function.Surjective (algebraMap A B)) :
    Subsingleton (Derivation A B M) := by
  refine ⟨fun d₁ d₂ ↦ ?_⟩
  ext b; obtain ⟨a, rfl⟩ := hsurj b
  rw [Derivation.map_algebraMap, Derivation.map_algebraMap]

/-- `ℤ`-derivations on `ZMod n` into any `ZMod n`-module form a subsingleton. -/
scoped instance instSubsingletonDerivationIntZMod (n : ℕ) (M : Type t) [AddCommGroup M]
    [Module (ZMod n) M] : Subsingleton (Derivation ℤ (ZMod n) M) :=
  subsingleton_derivation_of_surjective ZMod.intCast_surjective

/-- Concrete specialization: `Derivation ℤ (ZMod 2) (ZMod 2)` is a subsingleton. -/
theorem subsingleton_derivation_int_zmodTwo :
    Subsingleton (Derivation ℤ (ZMod 2) (ZMod 2)) := inferInstance

/-- Despite having no splittings (`isEmpty_splitting_zmodFour`), the nonsplit extension
`zmodFour : SquareZeroExtension.{0} ℤ (ZMod 2) (ZMod 2)` has a unique endomorphism `𝟙 zmodFour`. -/
noncomputable scoped instance instUniqueHomZModFour : Unique (zmodFour ⟶ zmodFour) where
  default := 𝟙 zmodFour
  uniq φ := by
    rw [← autOfDerivation_derivationOfEnd φ,
      Subsingleton.elim (derivationOfEnd φ) (0 : Derivation ℤ (ZMod 2) (ZMod 2)),
      autOfDerivation_zero]

/-- The automorphism group `CategoryTheory.Aut zmodFour` is trivial (`Unique`). -/
noncomputable scoped instance instUniqueAutZModFour : Unique (Aut zmodFour) where
  default := 1
  uniq f := by ext1; ext1; exact Subsingleton.elim f.asIso.hom (𝟙 zmodFour)

/-- Contrasting deformation witness on `zmodFour`: `zmodFour.Splitting` is empty while
`zmodFour ⟶ zmodFour` has a unique morphism. -/
theorem isEmpty_splitting_and_unique_hom_zmodFour :
    IsEmpty zmodFour.Splitting ∧ Nonempty (Unique (zmodFour ⟶ zmodFour)) :=
  ⟨isEmpty_splitting_zmodFour, ⟨inferInstance⟩⟩

/-- Negative `[Nontrivial]`-carrier witness for `SquareZeroExtension.Lift`: the nonsplit
extension `zmodFour : SquareZeroExtension.{0} ℤ (ZMod 2) (ZMod 2)` admits no `ℤ`-algebra lift of
the identity on `ZMod 2`. -/
theorem isEmpty_lift_zmodFour : IsEmpty (Lift zmodFour (ZMod 2)) :=
  ⟨fun l ↦ isEmpty_splitting_zmodFour.false ⟨l.toAlgHom, l.π_toAlgHom⟩⟩

end SurjectiveAndZModFourWitness

end SquareZeroExtension

end PaperLib
