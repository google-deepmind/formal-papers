module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Coalgebra.Primitive
public import Mathlib.RingTheory.Jacobson.Semiprimary
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.GroupLike
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic

/-!
# Pointed Primitive Coalgebras and Their Trivial Square-Zero Convolution Duals

This module constructs the canonical pointed primitive coalgebra `Coalgebra.PointedPrimitive R I`
over a commutative semiring `R` indexed by `I`, with basis `{g} ∪ {x_i | i ∈ I}`,
`Δ(g) = g ⊗ g`, `Δ(x_i) = x_i ⊗ g + g ⊗ x_i`, `ε(g) = 1`, and `ε(x_i) = 0`. Over a field `K`
with `I` infinite, it separates finite Loewy length / finite coradical filtration (`C = C₁`,
`J(C*)^2 = 0`, `C*` local semiprimary) from finite-dimensionality (`C`, `C*` infinite-dimensional,
`J(C*)` not finitely generated).

## Main declarations

- `Coalgebra.PointedPrimitive`, `toFinsuppLinearEquiv`, `basis`, `g`, `prim`, `coordPrim`:
  carrier wrapping `Option I →₀ R`, coordinate equivalence, canonical basis, and generators.
- `instCoalgebra`, `instIsCocomm`, `isGroupLikeElem_g`, `gGroupLike`, `isSkewPrimitiveElem_prim`:
  coassociative, counital, cocommutative coalgebra structure and generator classification.
- `convDualAlgEquivTrivSqZeroExt`, `evalGAlgHom`, `evalGAlgHom_surjective`: explicit isomorphism
  `TauCeti.ConvolutionDual R (PointedPrimitive R I) ≃ₐ[R] TrivSqZeroExt R (I → R)` and `g`-eval.
- `instIsLocalRingConvDual`, `jacobson_convDual_eq_ker_evalGAlgHom`, `jacobson_sq_eq_bot`,
  `quotientJacobsonAlgEquiv`, `isSemisimpleRing_quotient_jacobson_convDual`,
  `instIsSemiprimaryRingConvDual`: locality, square-zero Jacobson radical, and semisimple quotient.
- `subcoalgebraG`, `g_mem_of_ne_bot`, `subcoalgebraG_le_of_ne_bot`, `isAtom_subcoalgebraG`,
  `eq_subcoalgebraG_of_isAtom`: uniqueness of the atomic subcoalgebra `K · g`.
- `not_finite_of_infinite`, `not_finite_convDual_of_infinite`, `not_fg_jacobson_of_infinite`,
  `finite_iff_finite`, `finite_convDual_iff_finite`, `fg_jacobson_iff_finite`, `rat_nat_witness`,
  `rat_fin_one_witness`: finiteness criteria and concrete separation witnesses over `ℚ`.
-/

public section

open scoped TensorProduct

namespace Coalgebra

universe u v

/-- Dedicated carrier for the pointed primitive coalgebra
$C(R, I) = R \cdot g \oplus \bigoplus_{i \in I} R \cdot x_i$ over a commutative semiring `R`,
isolating $\Delta(g) = g \otimes g$, $\Delta(x_i) = x_i \otimes g + g \otimes x_i$,
$\varepsilon(g) = 1$, and $\varepsilon(x_i) = 0$ from `Finsupp.instCoalgebra` on `Option I →₀ R`. -/
@[ext]
structure PointedPrimitive (R : Type u) (I : Type v) [CommSemiring R] where
  ofFinsupp ::
  /-- Underlying finitely supported coefficient function `Option I →₀ R`. -/
  toFinsupp : Option I →₀ R

namespace PointedPrimitive

/-! ### 1. Module structure, coordinate equivalence, basis, and generators -/

section CommSemiring

variable {R : Type u} {I : Type v} [CommSemiring R]

/-- Zero element of `Coalgebra.PointedPrimitive R I`. -/
instance instZero : Zero (PointedPrimitive R I) := ⟨⟨0⟩⟩

/-- Addition on `Coalgebra.PointedPrimitive R I`. -/
noncomputable instance instAdd : Add (PointedPrimitive R I) :=
  ⟨fun x y ↦ ⟨x.toFinsupp + y.toFinsupp⟩⟩

/-- Scalar multiplication on `Coalgebra.PointedPrimitive R I`. -/
noncomputable instance instSMul {S : Type*} [SMulZeroClass S R] :
    SMul S (PointedPrimitive R I) := ⟨fun s x ↦ ⟨s • x.toFinsupp⟩⟩

@[simp] theorem toFinsupp_ofFinsupp (f : Option I →₀ R) :
    (ofFinsupp f : PointedPrimitive R I).toFinsupp = f := (rfl)

@[simp] theorem ofFinsupp_toFinsupp (x : PointedPrimitive R I) :
    ofFinsupp x.toFinsupp = x := (rfl)

@[simp, grind =] theorem zero_toFinsupp : (0 : PointedPrimitive R I).toFinsupp = 0 := (rfl)

@[simp, grind =] theorem add_toFinsupp (x y : PointedPrimitive R I) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := (rfl)

@[simp, grind =] theorem smul_toFinsupp {S : Type*} [SMulZeroClass S R] (s : S)
    (x : PointedPrimitive R I) : (s • x).toFinsupp = s • x.toFinsupp := (rfl)

/-- Additive commutative monoid structure on `Coalgebra.PointedPrimitive R I`. -/
noncomputable instance instAddCommMonoid : AddCommMonoid (PointedPrimitive R I) :=
  Function.Injective.addCommMonoid toFinsupp (fun _ _ ↦ PointedPrimitive.ext) rfl
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `Coalgebra.PointedPrimitive R I`. -/
noncomputable instance instModule : Module R (PointedPrimitive R I) :=
  Function.Injective.module R ⟨⟨toFinsupp, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ PointedPrimitive.ext) (fun _ _ ↦ rfl)

variable (R I) in
/-- Canonical `R`-linear equivalence `PointedPrimitive R I ≃ₗ[R] (Option I →₀ R)`. -/
noncomputable def toFinsuppLinearEquiv : PointedPrimitive R I ≃ₗ[R] (Option I →₀ R) where
  toFun := toFinsupp
  invFun := ofFinsupp
  map_add' _ _ := (rfl)
  map_smul' _ _ := (rfl)
  left_inv _ := (rfl)
  right_inv _ := (rfl)

@[simp, grind =] theorem toFinsuppLinearEquiv_apply (x : PointedPrimitive R I) :
    toFinsuppLinearEquiv R I x = x.toFinsupp := (rfl)

@[simp, grind =] theorem toFinsuppLinearEquiv_symm_apply (f : Option I →₀ R) :
    (toFinsuppLinearEquiv R I).symm f = ofFinsupp f := (rfl)

variable (R I) in
/-- Canonical `Option I`-indexed `R`-basis `{g} ∪ {prim i | i ∈ I}`. -/
noncomputable def basis : Module.Basis (Option I) R (PointedPrimitive R I) :=
  Finsupp.basisSingleOne.map (toFinsuppLinearEquiv R I).symm

theorem basis_def :
    basis R I = Finsupp.basisSingleOne.map (toFinsuppLinearEquiv R I).symm := (rfl)

@[simp, grind =] theorem basis_repr_apply (x : PointedPrimitive R I) (k : Option I) :
    (basis R I).repr x k = x.toFinsupp k := (rfl)

/-- `Coalgebra.PointedPrimitive R I` is a free `R`-module. -/
instance instModuleFree : Module.Free R (PointedPrimitive R I) := Module.Free.of_basis (basis R I)

/-- `Coalgebra.PointedPrimitive R I` is a finite `R`-module whenever `I` is finite. -/
instance instModuleFinite [Finite I] : Module.Finite R (PointedPrimitive R I) :=
  Module.Finite.of_basis (basis R I)

variable (R I) in
/-- Distinguished group-like basis generator `g := basis none`. -/
noncomputable def g : PointedPrimitive R I := basis R I none

variable (R) in
/-- Primitive basis generator `prim i := basis (some i)` indexed by `i : I`. -/
noncomputable def prim (i : I) : PointedPrimitive R I := basis R I (some i)

theorem g_def : g R I = basis R I none := (rfl)

theorem prim_def (i : I) : prim R i = basis R I (some i) := (rfl)

@[simp, grind =] theorem basis_none : basis R I none = g R I := (rfl)

@[simp, grind =] theorem basis_some (i : I) : basis R I (some i) = prim R i := (rfl)

@[simp, grind =] theorem toFinsupp_g : (g R I).toFinsupp = Finsupp.single none 1 := by
  simp [g_def, basis_def]

@[simp, grind =] theorem toFinsupp_prim (i : I) :
    (prim R i).toFinsupp = Finsupp.single (some i) 1 := by
  simp [prim_def, basis_def]

/-- Over any nontrivial commutative semiring `R`, `Coalgebra.PointedPrimitive R I` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (PointedPrimitive R I) :=
  ⟨⟨g R I, 0, fun h ↦ by
    simpa using congrArg (fun x : PointedPrimitive R I ↦ x.toFinsupp none) h⟩⟩

/-- Two `R`-linear maps out of `PointedPrimitive R I` coincide iff they agree on `g` and `prim`. -/
theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module R M]
    {f h : PointedPrimitive R I →ₗ[R] M}
    (hg : f (g R I) = h (g R I)) (hp : ∀ i : I, f (prim R i) = h (prim R i)) : f = h :=
  (basis R I).ext fun k ↦ Option.casesOn k hg hp

variable (R) in
/-- Coordinate `R`-linear functional extracting the `some i` coefficient. -/
noncomputable def coordPrim (i : I) : PointedPrimitive R I →ₗ[R] R :=
  FunLike.evalLinearMap R (Option I →₀ R) (some i) ∘ₗ (toFinsuppLinearEquiv R I).toLinearMap

@[simp, grind =] theorem coordPrim_apply (i : I) (x : PointedPrimitive R I) :
    coordPrim R i x = x.toFinsupp (some i) := (rfl)

end CommSemiring

section CommRing

variable {R : Type u} {I : Type v} [CommRing R]

/-- Negation on `Coalgebra.PointedPrimitive R I` over a commutative ring `R`. -/
noncomputable instance instNeg : Neg (PointedPrimitive R I) := ⟨fun x ↦ ⟨-x.toFinsupp⟩⟩

/-- Subtraction on `Coalgebra.PointedPrimitive R I` over a commutative ring `R`. -/
noncomputable instance instSub : Sub (PointedPrimitive R I) :=
  ⟨fun x y ↦ ⟨x.toFinsupp - y.toFinsupp⟩⟩

@[simp, grind =] theorem neg_toFinsupp (x : PointedPrimitive R I) :
    (-x).toFinsupp = -x.toFinsupp := (rfl)

@[simp, grind =] theorem sub_toFinsupp (x y : PointedPrimitive R I) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := (rfl)

/-- Additive commutative group structure on `Coalgebra.PointedPrimitive R I`. -/
noncomputable instance instAddCommGroup : AddCommGroup (PointedPrimitive R I) :=
  Function.Injective.addCommGroup toFinsupp (fun _ _ ↦ PointedPrimitive.ext) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

end CommRing

/-! ### 2. Coalgebra structure and cocommutativity -/

section Coalgebra

variable {R : Type u} {I : Type v} [CommSemiring R]

/-- `CoalgebraStruct` instance with `Δ(g) = g ⊗ g`, `Δ(prim i) = prim i ⊗ g + g ⊗ prim i`, and
`ε(x) = x.toFinsupp none`. -/
noncomputable instance instCoalgebraStruct : CoalgebraStruct R (PointedPrimitive R I) where
  comul := (basis R I).constr R
    (Option.elim' (g R I ⊗ₜ[R] g R I) fun i ↦ prim R i ⊗ₜ[R] g R I + g R I ⊗ₜ[R] prim R i)
  counit := FunLike.evalLinearMap R (Option I →₀ R) none ∘ₗ (toFinsuppLinearEquiv R I).toLinearMap

@[simp, grind =] theorem counit_apply (x : PointedPrimitive R I) :
    Coalgebra.counit (R := R) x = x.toFinsupp none := (rfl)

/-- The counit of `g R I` is `1`. -/
@[grind =] theorem counit_g : Coalgebra.counit (R := R) (g R I) = 1 := by simp

/-- The counit of every primitive generator `prim R i` is `0`. -/
@[grind =] theorem counit_prim (i : I) : Coalgebra.counit (R := R) (prim R i) = 0 := by simp

@[simp, grind =] theorem comul_g :
    Coalgebra.comul (R := R) (g R I) = g R I ⊗ₜ[R] g R I :=
  (basis R I).constr_basis R
    (Option.elim' (g R I ⊗ₜ[R] g R I) fun i ↦ prim R i ⊗ₜ[R] g R I + g R I ⊗ₜ[R] prim R i) none

@[simp, grind =] theorem comul_prim (i : I) :
    Coalgebra.comul (R := R) (prim R i) = prim R i ⊗ₜ[R] g R I + g R I ⊗ₜ[R] prim R i :=
  (basis R I).constr_basis R
    (Option.elim' (g R I ⊗ₜ[R] g R I) fun j ↦ prim R j ⊗ₜ[R] g R I + g R I ⊗ₜ[R] prim R j) (some i)

/-- Coassociative, counital `R`-coalgebra structure on `Coalgebra.PointedPrimitive R I`. -/
noncomputable instance instCoalgebra : Coalgebra R (PointedPrimitive R I) where
  coassoc := linearMap_ext (by simp) fun i ↦ by
    simp only [LinearMap.comp_apply, comul_prim, map_add, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, comul_g, _root_.TensorProduct.add_tmul,
      _root_.TensorProduct.tmul_add, LinearEquiv.coe_toLinearMap]
    exact add_assoc _ _ _
  rTensor_counit_comp_comul := linearMap_ext (by simp) fun _ ↦ by simp
  lTensor_counit_comp_comul := linearMap_ext (by simp) fun _ ↦ by simp

/-- `Coalgebra.PointedPrimitive R I` is cocommutative over any commutative semiring `R`. -/
instance instIsCocomm : Coalgebra.IsCocomm R (PointedPrimitive R I) where
  comm_comp_comul := linearMap_ext (by simp) fun i ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, comul_prim, map_add,
      _root_.TensorProduct.comm_tmul]
    exact add_comm _ _

/-- The generator `g R I` is group-like. -/
theorem isGroupLikeElem_g : IsGroupLikeElem R (g R I) := ⟨counit_g, comul_g⟩

variable (R I) in
/-- Bundled group-like element `g R I` in `GroupLike R (PointedPrimitive R I)`. -/
noncomputable def gGroupLike : GroupLike R (PointedPrimitive R I) := ⟨g R I, isGroupLikeElem_g⟩

@[simp, grind =] theorem val_gGroupLike : (gGroupLike R I : PointedPrimitive R I) = g R I := (rfl)

/-- Every generator `prim R i` is `(g, g)`-skew-primitive. -/
theorem isSkewPrimitiveElem_prim (i : I) :
    Coalgebra.IsSkewPrimitiveElem R (g R I) (g R I) (prim R i) :=
  ⟨counit_prim i, by rw [comul_prim, add_comm]⟩

/-- Contracting the left leg of `Δ(x)` against `coordPrim R i` gives
`x.toFinsupp (some i) • g R I`. -/
theorem lid_rTensor_coordPrim_comul (i : I) (x : PointedPrimitive R I) :
    _root_.TensorProduct.lid R (PointedPrimitive R I)
        ((coordPrim R i).rTensor (PointedPrimitive R I) (Coalgebra.comul (R := R) x)) =
      x.toFinsupp (some i) • g R I :=
  LinearMap.congr_fun (show
      (_root_.TensorProduct.lid R (PointedPrimitive R I)).toLinearMap ∘ₗ
          (coordPrim R i).rTensor (PointedPrimitive R I) ∘ₗ
          Coalgebra.comul (R := R) (A := PointedPrimitive R I) =
        LinearMap.toSpanSingleton R (PointedPrimitive R I) (g R I) ∘ₗ coordPrim R i from
    linearMap_ext (by simp) fun j ↦ by by_cases hji : j = i <;> simp [hji]) x

end Coalgebra

/-! ### 3. Explicit convolution dual isomorphism with `TrivSqZeroExt R (I → R)` -/

section ConvolutionDual

variable {R : Type u} {I : Type v} [CommSemiring R]

variable (R I) in
/-- Evaluation at `g R I` as an `R`-algebra homomorphism `C* →ₐ[R] R`. -/
noncomputable def evalGAlgHom :
    TauCeti.ConvolutionDual R (PointedPrimitive R I) →ₐ[R] R where
  toFun φ := φ.ofConv (g R I)
  map_one' := by simp
  map_mul' _ _ := by simp [LinearMap.convMul_apply]
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := by simp [LinearMap.convAlgebraMap_apply]

@[simp, grind =] theorem evalGAlgHom_apply
    (φ : TauCeti.ConvolutionDual R (PointedPrimitive R I)) :
    evalGAlgHom R I φ = φ.ofConv (g R I) := (rfl)

variable (R I) in
/-- `evalGAlgHom R I` is surjective, with section `algebraMap R _`. -/
theorem evalGAlgHom_surjective : Function.Surjective (evalGAlgHom R I) :=
  fun r ↦ ⟨algebraMap R _ r, AlgHom.commutes (evalGAlgHom R I) r⟩

variable (R I) in
private noncomputable def dualOfTrivSqZeroExt
    (z : TrivSqZeroExt R (I → R)) : TauCeti.ConvolutionDual R (PointedPrimitive R I) :=
  WithConv.toConv ((basis R I).constr R (Option.elim' z.fst z.snd))

private lemma dualOfTrivSqZeroExt_g (z : TrivSqZeroExt R (I → R)) :
    (dualOfTrivSqZeroExt R I z).ofConv (g R I) = z.fst :=
  (basis R I).constr_basis R (Option.elim' z.fst z.snd) none

private lemma dualOfTrivSqZeroExt_prim (z : TrivSqZeroExt R (I → R)) (i : I) :
    (dualOfTrivSqZeroExt R I z).ofConv (prim R i) = z.snd i :=
  (basis R I).constr_basis R (Option.elim' z.fst z.snd) (some i)

variable (R I) in
/-- Explicit `R`-algebra isomorphism `TauCeti.ConvolutionDual R (PointedPrimitive R I) ≃ₐ[R]
TrivSqZeroExt R (I → R)` sending `φ ↦ (φ(g), i ↦ φ(prim i))`. -/
noncomputable def convDualAlgEquivTrivSqZeroExt :
    TauCeti.ConvolutionDual R (PointedPrimitive R I) ≃ₐ[R] TrivSqZeroExt R (I → R) where
  toFun φ :=
    TrivSqZeroExt.inl (φ.ofConv (g R I)) + TrivSqZeroExt.inr (fun i ↦ φ.ofConv (prim R i))
  invFun := dualOfTrivSqZeroExt R I
  left_inv φ := WithConv.ofConv_injective <| linearMap_ext
    (by rw [dualOfTrivSqZeroExt_g]; simp) (fun i ↦ by rw [dualOfTrivSqZeroExt_prim]; simp)
  right_inv z := TrivSqZeroExt.ext (by simp [dualOfTrivSqZeroExt_g])
    (funext fun i ↦ by simp [dualOfTrivSqZeroExt_prim])
  map_mul' _ _ := TrivSqZeroExt.ext (by simp [LinearMap.convMul_apply])
    (funext fun _ ↦ by simp [LinearMap.convMul_apply, mul_comm, add_comm])
  map_add' _ _ := TrivSqZeroExt.ext (by simp) (funext fun _ ↦ by simp)
  map_smul' r φ := TrivSqZeroExt.ext (by simp) (funext fun i ↦ by simp)

theorem convDualAlgEquivTrivSqZeroExt_def
    (φ : TauCeti.ConvolutionDual R (PointedPrimitive R I)) :
    convDualAlgEquivTrivSqZeroExt R I φ =
      TrivSqZeroExt.inl (φ.ofConv (g R I)) + TrivSqZeroExt.inr (fun i ↦ φ.ofConv (prim R i)) :=
  (rfl)

@[simp, grind =] theorem fst_convDualAlgEquivTrivSqZeroExt
    (φ : TauCeti.ConvolutionDual R (PointedPrimitive R I)) :
    (convDualAlgEquivTrivSqZeroExt R I φ).fst = φ.ofConv (g R I) := by
  simp [convDualAlgEquivTrivSqZeroExt_def]

@[simp, grind =] theorem snd_convDualAlgEquivTrivSqZeroExt
    (φ : TauCeti.ConvolutionDual R (PointedPrimitive R I)) (i : I) :
    (convDualAlgEquivTrivSqZeroExt R I φ).snd i = φ.ofConv (prim R i) := by
  simp [convDualAlgEquivTrivSqZeroExt_def]

@[simp, grind =] theorem convDualAlgEquivTrivSqZeroExt_symm_apply_g
    (z : TrivSqZeroExt R (I → R)) :
    ((convDualAlgEquivTrivSqZeroExt R I).symm z).ofConv (g R I) = z.fst :=
  dualOfTrivSqZeroExt_g z

@[simp, grind =] theorem convDualAlgEquivTrivSqZeroExt_symm_apply_prim
    (z : TrivSqZeroExt R (I → R)) (i : I) :
    ((convDualAlgEquivTrivSqZeroExt R I).symm z).ofConv (prim R i) = z.snd i :=
  dualOfTrivSqZeroExt_prim z i

variable (R I) in
/-- Composing `TrivSqZeroExt.fstHom` with `convDualAlgEquivTrivSqZeroExt` gives `evalGAlgHom`. -/
theorem fstHom_comp_convDualAlgEquivTrivSqZeroExt :
    (TrivSqZeroExt.fstHom R R (I → R)).comp (convDualAlgEquivTrivSqZeroExt R I).toAlgHom =
      evalGAlgHom R I :=
  AlgHom.ext fun _ ↦ by simp

variable (R I) in
/-- The subcoalgebra `R · g` spanned by the group-like generator `g R I`. -/
noncomputable def subcoalgebraG : TauCeti.Subcoalgebra R (PointedPrimitive R I) :=
  TauCeti.Subcoalgebra.groupLikeSpan (gGroupLike R I)

@[simp, grind =] theorem subcoalgebraG_toSubmodule :
    (subcoalgebraG R I).toSubmodule = R ∙ g R I :=
  TauCeti.Subcoalgebra.groupLikeSpan_toSubmodule (gGroupLike R I)

@[simp, grind =] theorem mem_subcoalgebraG {x : PointedPrimitive R I} :
    x ∈ subcoalgebraG R I ↔ ∃ r : R, r • g R I = x :=
  TauCeti.Subcoalgebra.mem_groupLikeSpan

/-- The generator `g R I` belongs to `subcoalgebraG R I`. -/
theorem g_mem_subcoalgebraG : g R I ∈ subcoalgebraG R I :=
  TauCeti.Subcoalgebra.groupLike_mem_groupLikeSpan (gGroupLike R I)

/-- `subcoalgebraG R I ≤ D` if and only if `g R I ∈ D`. -/
theorem subcoalgebraG_le_iff {D : TauCeti.Subcoalgebra R (PointedPrimitive R I)} :
    subcoalgebraG R I ≤ D ↔ g R I ∈ D :=
  TauCeti.Subcoalgebra.groupLikeSpan_le

end ConvolutionDual

/-! ### 4. Field properties: local semiprimary dual, unique atomic subcoalgebra, and finiteness -/

section Field

variable {K : Type u} {I : Type v} [Field K]

/-- Over a field `K`, a functional in `C*` is a unit iff it does not vanish at `g K I`. -/
@[simp, grind =] theorem isUnit_convDual_iff
    {φ : TauCeti.ConvolutionDual K (PointedPrimitive K I)} :
    IsUnit φ ↔ φ.ofConv (g K I) ≠ 0 := by
  have hiff : IsUnit φ ↔ IsUnit (convDualAlgEquivTrivSqZeroExt K I φ) :=
    ⟨fun h ↦ h.map (convDualAlgEquivTrivSqZeroExt K I), fun h ↦ by
      simpa using h.map (convDualAlgEquivTrivSqZeroExt K I).symm⟩
  rw [hiff, TrivSqZeroExt.isUnit_iff_isUnit_fst, fst_convDualAlgEquivTrivSqZeroExt,
    isUnit_iff_ne_zero]

/-- Over a field `K`, `TauCeti.ConvolutionDual K (PointedPrimitive K I)` is a local ring. -/
instance instIsLocalRingConvDual :
    IsLocalRing (TauCeti.ConvolutionDual K (PointedPrimitive K I)) := by
  have : Nontrivial (TauCeti.ConvolutionDual K (PointedPrimitive K I)) :=
    (evalGAlgHom_surjective K I).nontrivial
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun φ ↦ ?_
  by_cases hφ : φ.ofConv (g K I) = 0
  · exact Or.inr (isUnit_convDual_iff.mpr (by simp [hφ]))
  · exact Or.inl (isUnit_convDual_iff.mpr hφ)

variable (K I) in
/-- Over a field `K`, `Ring.jacobson (C*) = RingHom.ker (evalGAlgHom K I)`. -/
theorem jacobson_convDual_eq_ker_evalGAlgHom :
    Ring.jacobson (TauCeti.ConvolutionDual K (PointedPrimitive K I)) =
      RingHom.ker (RingHomClass.toRingHom (evalGAlgHom K I)) :=
  (IsLocalRing.ringJacobson_eq_maximalIdeal _).trans
    (IsLocalRing.ker_eq_maximalIdeal (evalGAlgHom K I).toRingHom (evalGAlgHom_surjective K I)).symm

@[simp, grind =] theorem mem_jacobson_convDual_iff
    {φ : TauCeti.ConvolutionDual K (PointedPrimitive K I)} :
    φ ∈ Ring.jacobson (TauCeti.ConvolutionDual K (PointedPrimitive K I)) ↔
      φ.ofConv (g K I) = 0 := by
  rw [jacobson_convDual_eq_ker_evalGAlgHom, RingHom.mem_ker]
  exact Iff.rfl

variable (K I) in
/-- Over a field `K`, the Jacobson radical of `C*` has square zero (`J ^ 2 = ⊥`). -/
theorem jacobson_sq_eq_bot :
    Ring.jacobson (TauCeti.ConvolutionDual K (PointedPrimitive K I)) ^ 2 = ⊥ := by
  rw [pow_two, eq_bot_iff, Ideal.mul_le]
  intro φ hφ ψ hψ
  rw [Submodule.mem_bot]
  rw [mem_jacobson_convDual_iff] at hφ hψ
  exact WithConv.ofConv_injective <| linearMap_ext
    (by simp [LinearMap.convMul_apply, hφ, hψ]) fun _ ↦ by simp [LinearMap.convMul_apply, hφ, hψ]

variable (K I) in
/-- Canonical `K`-algebra isomorphism `C* ⧸ J(C*) ≃ₐ[K] K`. -/
noncomputable def quotientJacobsonAlgEquiv :
    (TauCeti.ConvolutionDual K (PointedPrimitive K I) ⧸
        Ring.jacobson (TauCeti.ConvolutionDual K (PointedPrimitive K I))) ≃ₐ[K] K :=
  (Ideal.quotientEquivAlgOfEq K (jacobson_convDual_eq_ker_evalGAlgHom K I)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (evalGAlgHom_surjective K I))

@[simp, grind =] theorem quotientJacobsonAlgEquiv_mk
    (φ : TauCeti.ConvolutionDual K (PointedPrimitive K I)) :
    quotientJacobsonAlgEquiv K I (Ideal.Quotient.mk _ φ) = φ.ofConv (g K I) := (rfl)

variable (K I) in
/-- Over a field `K`, `C* ⧸ J(C*)` is a semisimple ring (being isomorphic to `K`). -/
theorem isSemisimpleRing_quotient_jacobson_convDual :
    IsSemisimpleRing (TauCeti.ConvolutionDual K (PointedPrimitive K I) ⧸
      Ring.jacobson (TauCeti.ConvolutionDual K (PointedPrimitive K I))) :=
  (quotientJacobsonAlgEquiv K I).symm.toRingEquiv.isSemisimpleRing

/-- Over a field `K`, `TauCeti.ConvolutionDual K (PointedPrimitive K I)` is semiprimary. -/
instance instIsSemiprimaryRingConvDual :
    IsSemiprimaryRing (TauCeti.ConvolutionDual K (PointedPrimitive K I)) where
  isSemisimpleRing := isSemisimpleRing_quotient_jacobson_convDual K I
  isNilpotent := ⟨2, jacobson_sq_eq_bot K I⟩

private lemma lid_rTensor_comul_mem_subcoalgebra
    {D : TauCeti.Subcoalgebra K (PointedPrimitive K I)}
    {x : PointedPrimitive K I} (hx : x ∈ D) (f : Module.Dual K (PointedPrimitive K I)) :
    _root_.TensorProduct.lid K (PointedPrimitive K I)
      (f.rTensor (PointedPrimitive K I) (Coalgebra.comul (R := K) x)) ∈ D := by
  obtain ⟨t, ht⟩ := D.comul_mem hx
  rw [← ht]; clear ht
  induction t using _root_.TensorProduct.inductionOn with
  | tmul a b => simpa [_root_.TensorProduct.map_tmul] using
      SMulMemClass.smul_mem (f a.val) b.property
  | add _ _ h₁ h₂ => simpa only [map_add] using add_mem h₁ h₂

/-- Over a field `K`, every nonzero subcoalgebra of `PointedPrimitive K I` contains `g K I`. -/
theorem g_mem_of_ne_bot {D : TauCeti.Subcoalgebra K (PointedPrimitive K I)} (hD : D ≠ ⊥) :
    g K I ∈ D := by
  have hsub : D.toSubmodule ≠ ⊥ := fun h ↦ hD <| by
    ext x; rw [← TauCeti.Subcoalgebra.mem_toSubmodule, h, Submodule.mem_bot,
      TauCeti.Subcoalgebra.mem_bot]
  obtain ⟨x, hxD, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hsub
  have hxD' : x ∈ D := hxD
  by_cases hi : ∃ i : I, x.toFinsupp (some i) ≠ 0
  · obtain ⟨i, hxi⟩ := hi
    have hmul : x.toFinsupp (some i) • g K I ∈ D :=
      lid_rTensor_coordPrim_comul i x ▸ lid_rTensor_comul_mem_subcoalgebra hxD' (coordPrim K i)
    simpa [smul_smul, inv_mul_cancel₀ hxi] using
      SMulMemClass.smul_mem (x.toFinsupp (some i))⁻¹ hmul
  · push Not at hi
    have hx_eq : x = x.toFinsupp none • g K I := by
      ext k; cases k with | none => simp | some i => simp [hi i]
    have hxnone : x.toFinsupp none ≠ 0 := fun h0 ↦ hx0 (by rw [hx_eq, h0, zero_smul])
    have hmul : x.toFinsupp none • g K I ∈ D := hx_eq ▸ hxD'
    simpa [smul_smul, inv_mul_cancel₀ hxnone] using
      SMulMemClass.smul_mem (x.toFinsupp none)⁻¹ hmul

/-- Over a field `K`, every nonzero subcoalgebra of `PointedPrimitive K I` contains
`subcoalgebraG K I`. -/
theorem subcoalgebraG_le_of_ne_bot (D : TauCeti.Subcoalgebra K (PointedPrimitive K I))
    (hD : D ≠ ⊥) : subcoalgebraG K I ≤ D :=
  subcoalgebraG_le_iff.mpr (g_mem_of_ne_bot hD)

variable (K I) in
/-- Over a field `K`, `subcoalgebraG K I` is an atom in the subcoalgebra lattice. -/
theorem isAtom_subcoalgebraG : IsAtom (subcoalgebraG K I) := by
  rw [isAtom_iff_le_of_ge]
  refine ⟨fun hbot ↦ ?_, fun D hD _ ↦ subcoalgebraG_le_of_ne_bot D hD⟩
  have hg0 : g K I = 0 :=
    TauCeti.Subcoalgebra.mem_bot.mp (hbot ▸ (g_mem_subcoalgebraG : g K I ∈ subcoalgebraG K I))
  exact one_ne_zero (α := K)
    (by simpa using congrArg (fun x : PointedPrimitive K I ↦ x.toFinsupp none) hg0)

/-- Over a field `K`, `subcoalgebraG K I` is the unique atomic subcoalgebra. -/
theorem eq_subcoalgebraG_of_isAtom {D : TauCeti.Subcoalgebra K (PointedPrimitive K I)}
    (hD : IsAtom D) : D = subcoalgebraG K I :=
  ((hD.le_iff_eq (isAtom_subcoalgebraG K I).ne_bot).mp
    (subcoalgebraG_le_of_ne_bot D hD.ne_bot)).symm

/-- Multiplication on `Ring.jacobson (C*)` acts by scalar multiplication via `evalGAlgHom`. -/
theorem mul_eq_evalG_smul_of_mem_jacobson
    {φ ψ : TauCeti.ConvolutionDual K (PointedPrimitive K I)}
    (hψ : ψ ∈ Ring.jacobson (TauCeti.ConvolutionDual K (PointedPrimitive K I))) :
    φ * ψ = evalGAlgHom K I φ • ψ := by
  rw [mem_jacobson_convDual_iff] at hψ
  exact WithConv.ofConv_injective <| linearMap_ext (by simp [LinearMap.convMul_apply, hψ])
    fun _ ↦ by simp [LinearMap.convMul_apply, hψ]

variable (K I) in
/-- Canonical `K`-linear isomorphism identifying `J(C*)` with `I → K`. -/
noncomputable def jacobsonLinearEquivPi :
    (Ring.jacobson (TauCeti.ConvolutionDual K (PointedPrimitive K I))).restrictScalars K ≃ₗ[K]
      (I → K) where
  toFun ψ i := ψ.val.ofConv (prim K i)
  invFun v := ⟨(convDualAlgEquivTrivSqZeroExt K I).symm (TrivSqZeroExt.inr v),
    mem_jacobson_convDual_iff.mpr (by simp)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv ψ := Subtype.ext <| WithConv.ofConv_injective <| linearMap_ext
    (by simp [mem_jacobson_convDual_iff.mp ψ.property]) (fun _ ↦ by simp)
  right_inv _ := funext fun _ ↦ by simp

@[simp, grind =] theorem jacobsonLinearEquivPi_apply
    (ψ : (Ring.jacobson (TauCeti.ConvolutionDual K (PointedPrimitive K I))).restrictScalars K)
    (i : I) : jacobsonLinearEquivPi K I ψ i = ψ.val.ofConv (prim K i) := (rfl)

@[simp, grind =] theorem jacobsonLinearEquivPi_symm_apply_val (v : I → K) :
    ((jacobsonLinearEquivPi K I).symm v).val =
      (convDualAlgEquivTrivSqZeroExt K I).symm (TrivSqZeroExt.inr v) := (rfl)

private lemma not_finite_pi_of_infinite [Infinite I] : ¬ Module.Finite K (I → K) := by
  classical
  exact fun _ ↦ Module.Finite.not_linearIndependent_of_infinite
    (fun i : I ↦ Pi.single i (1 : K)) (Pi.linearIndependent_single_one I K)

variable (K I) in
/-- When `I` is infinite, `PointedPrimitive K I` is not finite-dimensional over `K`. -/
theorem not_finite_of_infinite [Infinite I] : ¬ Module.Finite K (PointedPrimitive K I) := by
  have : Infinite (Option I) := Infinite.of_injective Option.some (Option.some_injective I)
  exact Module.not_finite_of_infinite_basis (basis K I)

variable (K I) in
/-- When `I` is infinite, `TauCeti.ConvolutionDual K (PointedPrimitive K I)` is not
finite-dimensional over `K`. -/
theorem not_finite_convDual_of_infinite [Infinite I] :
    ¬ Module.Finite K (TauCeti.ConvolutionDual K (PointedPrimitive K I)) := fun _ ↦
  not_finite_pi_of_infinite <| Module.Finite.of_surjective
    ((TrivSqZeroExt.sndHom K (I → K)).comp (convDualAlgEquivTrivSqZeroExt K I).toLinearMap)
    ((TrivSqZeroExt.snd_surjective (R := K) (M := I → K)).comp
      (convDualAlgEquivTrivSqZeroExt K I).surjective)

variable (K I) in
/-- When `I` is infinite, `Ring.jacobson (C*)` is not finitely generated as an ideal. -/
theorem not_fg_jacobson_of_infinite [Infinite I] :
    ¬ (Ring.jacobson (TauCeti.ConvolutionDual K (PointedPrimitive K I))).FG := by
  intro ⟨s, hs⟩
  have hspanK :
      (Ring.jacobson (TauCeti.ConvolutionDual K (PointedPrimitive K I))).restrictScalars K =
        Submodule.span K (s : Set (TauCeti.ConvolutionDual K (PointedPrimitive K I))) := by
    refine le_antisymm (fun φ hφ ↦ ?_) (Submodule.span_le.mpr fun x hx ↦ hs ▸ Ideal.subset_span hx)
    refine Submodule.span_induction (p := fun x _ ↦
        x ∈ Submodule.span K (s : Set (TauCeti.ConvolutionDual K (PointedPrimitive K I))))
      (fun _ hx ↦ Submodule.subset_span hx) (zero_mem _) (fun _ _ _ _ hx hy ↦ add_mem hx hy)
      (fun a x hxJ hxK ↦ ?_) (hs.symm ▸ hφ)
    change a * x ∈ _
    rw [mul_eq_evalG_smul_of_mem_jacobson (hs ▸ hxJ)]
    exact Submodule.smul_mem _ (evalGAlgHom K I a) hxK
  have : Module.Finite K
      ((Ring.jacobson (TauCeti.ConvolutionDual K (PointedPrimitive K I))).restrictScalars K) :=
    Module.Finite.of_fg ⟨s, hspanK.symm⟩
  exact not_finite_pi_of_infinite (Module.Finite.equiv (jacobsonLinearEquivPi K I))

variable (K I) in
/-- `PointedPrimitive K I` is finite-dimensional over `K` iff `I` is finite. -/
theorem finite_iff_finite : Module.Finite K (PointedPrimitive K I) ↔ Finite I :=
  ⟨fun h ↦ not_infinite_iff_finite.mp fun _ ↦ not_finite_of_infinite K I h, fun _ ↦ inferInstance⟩

variable (K I) in
/-- `TauCeti.ConvolutionDual K (PointedPrimitive K I)` is finite-dimensional iff `I` is finite. -/
theorem finite_convDual_iff_finite :
    Module.Finite K (TauCeti.ConvolutionDual K (PointedPrimitive K I)) ↔ Finite I :=
  ⟨fun h ↦ not_infinite_iff_finite.mp fun _ ↦ not_finite_convDual_of_infinite K I h,
   fun _ ↦ inferInstance⟩

variable (K I) in
/-- `Ring.jacobson (C*)` is finitely generated as an ideal iff `I` is finite. -/
theorem fg_jacobson_iff_finite :
    (Ring.jacobson (TauCeti.ConvolutionDual K (PointedPrimitive K I))).FG ↔ Finite I :=
  ⟨fun h ↦ not_infinite_iff_finite.mp fun _ ↦ not_fg_jacobson_of_infinite K I h, fun _ ↦
    Submodule.FG.of_restrictScalars K <| Module.Finite.iff_fg.mp <|
      Module.Finite.equiv (jacobsonLinearEquivPi K I).symm⟩

end Field

/-! ### 5. Non-vacuity and separation witnesses over `ℚ` -/

section Witnesses

/-- Infinite-dimensional separation witness on `PointedPrimitive ℚ ℕ`. -/
theorem rat_nat_witness :
    IsLocalRing (TauCeti.ConvolutionDual ℚ (PointedPrimitive ℚ ℕ)) ∧
    Ring.jacobson (TauCeti.ConvolutionDual ℚ (PointedPrimitive ℚ ℕ)) ^ 2 = ⊥ ∧
    IsSemisimpleRing (TauCeti.ConvolutionDual ℚ (PointedPrimitive ℚ ℕ) ⧸
      Ring.jacobson (TauCeti.ConvolutionDual ℚ (PointedPrimitive ℚ ℕ))) ∧
    IsAtom (subcoalgebraG ℚ ℕ) ∧
    (∀ D : TauCeti.Subcoalgebra ℚ (PointedPrimitive ℚ ℕ), D ≠ ⊥ → subcoalgebraG ℚ ℕ ≤ D) ∧
    ¬ Module.Finite ℚ (PointedPrimitive ℚ ℕ) ∧
    ¬ Module.Finite ℚ (TauCeti.ConvolutionDual ℚ (PointedPrimitive ℚ ℕ)) ∧
    ¬ (Ring.jacobson (TauCeti.ConvolutionDual ℚ (PointedPrimitive ℚ ℕ))).FG :=
  ⟨inferInstance, jacobson_sq_eq_bot ℚ ℕ, isSemisimpleRing_quotient_jacobson_convDual ℚ ℕ,
    isAtom_subcoalgebraG ℚ ℕ, fun D hD ↦ subcoalgebraG_le_of_ne_bot D hD,
    not_finite_of_infinite ℚ ℕ, not_finite_convDual_of_infinite ℚ ℕ,
    not_fg_jacobson_of_infinite ℚ ℕ⟩

/-- Finite-dimensional `[Nontrivial]` witness on `PointedPrimitive ℚ (Fin 1)`. -/
theorem rat_fin_one_witness :
    Module.Finite ℚ (PointedPrimitive ℚ (Fin 1)) ∧
    Module.Finite ℚ (TauCeti.ConvolutionDual ℚ (PointedPrimitive ℚ (Fin 1))) ∧
    (Ring.jacobson (TauCeti.ConvolutionDual ℚ (PointedPrimitive ℚ (Fin 1)))).FG ∧
    prim ℚ (0 : Fin 1) ∉ subcoalgebraG ℚ (Fin 1) := by
  refine ⟨inferInstance, (finite_convDual_iff_finite ℚ (Fin 1)).mpr inferInstance,
    (fg_jacobson_iff_finite ℚ (Fin 1)).mpr inferInstance, fun hmem ↦ ?_⟩
  obtain ⟨r, hr⟩ := mem_subcoalgebraG.mp hmem
  simpa using congrArg (fun x : PointedPrimitive ℚ (Fin 1) ↦ x.toFinsupp (some (0 : Fin 1))) hr

end Witnesses

end PointedPrimitive

end Coalgebra
