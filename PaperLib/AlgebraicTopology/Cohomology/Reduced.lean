module

public import Mathlib.Topology.Category.TopCat.Sphere
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import TauCeti.AlgebraicTopology.Cohomology.Point
public import TauCeti.AlgebraicTopology.Singular.Reduced

import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic

/-!
# Degree-Zero Decomposition and Reduced Singular Cohomology

Let `C` be a `k`-linear abelian category with coproducts in universe `w`, and let `R` and `M` be
objects of `C`. For every space `X : TopCat.{w}`, the constant singular `0`-cocycles assemble into
a natural coaugmentation `TopCat.singularCohomology₀η : ModuleCat.of k (R ⟶ M) ⟶ H⁰(X; R, M)`.
Dualizing `TauCeti.reducedSingularHomologyFunctor`, reduced singular cohomology
`TopCat.reducedSingularCohomology X R k M n` is `cokernel (X.singularCohomology₀η R k M)` in degree
`0` and `X.singularCohomology R k M n` for `n ≥ 1`, with quotient projection
`TopCat.reducedSingularCohomologyπ` and pullback `TopCat.reducedSingularCohomologyMap`.

## Main declarations

- `TopCat.singularCohomology₀η`, `TopCat.reducedSingularCohomology`,
  `TopCat.reducedSingularCohomologyMap`, `TauCeti.reducedSingularCohomologyFunctor`,
  `TopCat.reducedSingularCohomologyπ`, `TauCeti.reducedSingularCohomologySuccIso`: coaugmentation,
  reduced singular cohomology, contravariant functor, epimorphic quotient projection, and
  positive-degree natural isomorphism.
- `TopCat.singularCohomology₀Eval`, `TopCat.singularCohomology₀Equiv`,
  `TopCat.singularCohomology₀ShortComplex`, `TopCat.exact_singularCohomology₀ShortComplex`,
  `TopCat.shortExact_singularCohomology₀ShortComplex`, `TopCat.singularCohomology₀Splitting`,
  `TopCat.singularCohomology₀SplitIso`, `TauCeti.reducedSingularCohomology₀Equiv`: point evaluation,
  `π₀`-product equivalence, basepoint splitting `H⁰(X) ≅ Hom(R, M) ⊞ H̃⁰(X)`, and reduced `π₀`
  product equivalence.
- `TauCeti.isZero_reducedSingularCohomology_zero`,
  `TauCeti.pathConnectedSpace_of_isZero_reducedSingularCohomology_zero`,
  `TauCeti.isZero_reducedSingularCohomology_of_contractibleSpace`,
  `TauCeti.isZero_reducedSingularCohomology_of_isEmpty`,
  `TopCat.Homotopy.congr_reducedSingularCohomologyMap`,
  `ContinuousMap.HomotopyEquiv.reducedSingularCohomologyIso`: path-connectedness characterization,
  contractible/empty vanishing, and homotopy invariance.
- `TauCeti.isIso_ofSubset_singularCohomologyπ_comp_reducedSingularCohomologyπ`,
  `TauCeti.reducedSingularCohomologyIsoOfSubsetSingleton`, `TopPair.reducedSingularCohomologyδ`,
  `TopPair.reducedSingularCohomology_exact_relative`,
  `TopPair.reducedSingularCohomology_exact_space`,
  `TopPair.reducedSingularCohomology_exact_subspace`, `TopPair.isIso_reducedSingularCohomologyδ`:
  contractible/singleton relative identification and reduced long exact cohomology sequence.
- `TauCeti.nontrivial_reducedSingularCohomology_sphere_zero_zero_int`,
  `TauCeti.isZero_reducedSingularCohomology_sphere_zero_one_int`,
  `TauCeti.isZero_reducedSingularCohomology_sphere_one_zero_int`,
  `TauCeti.nontrivial_reducedSingularCohomology_sphere_one_one_int`: integral `S⁰` and `S¹`
  witnesses in degrees `0` and `1`.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Opposite

universe w v u

/-! ### 1. Degree-zero coaugmentation and reduced singular cohomology -/

namespace TopCat
variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (X : TopCat.{w}) (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)

/-- **Degree-zero coaugmentation of singular cohomology**: sends `e : R ⟶ M` to the cohomology
class `[c_X(e)] ∈ H⁰(X; R, M)` of the constant singular `0`-cocycle taking value `e` on every
singular vertex of `X`. -/
def singularCohomology₀η : ModuleCat.of k (R ⟶ M) ⟶ X.singularCohomology R k M 0 :=
  ModuleCat.ofHom (TauCeti.ChainComplex.homologyClassOfComp k M
    ((toSSet.obj X).constCochain (𝟙 R))
    (by rw [CochainComplex.next ℕ 0]; exact (toSSet.obj X).d_comp_constCochain (𝟙 R)))

/-- Explicit definition of `TopCat.singularCohomology₀η`. -/
lemma singularCohomology₀η_def :
    X.singularCohomology₀η R k M =
      ModuleCat.ofHom (TauCeti.ChainComplex.homologyClassOfComp k M
        ((toSSet.obj X).constCochain (𝟙 R))
        (by rw [CochainComplex.next ℕ 0]; exact (toSSet.obj X).d_comp_constCochain (𝟙 R))) := (rfl)

/-- `singularCohomology₀η` sends `e : R ⟶ M` to `(homologyπ 0) (constSingularCocycle k e)`. -/
@[simp, grind =] lemma singularCohomology₀η_apply (e : R ⟶ M) :
    X.singularCohomology₀η R k M e =
      (X.singularCochainComplex R k M).homologyπ 0 (X.constSingularCocycle k e) := by
  refine TauCeti.ChainComplex.homologyClassOfComp_eq _ _ e _ ?_
  rw [iCycles_constSingularCocycle]
  refine SSet.chainComplex_hom_ext fun x ↦ ?_
  rw [SSet.ιChainComplex_constCochain, SSet.ιChainComplex_constCochain_assoc, Category.id_comp]

variable {X R k M} in
/-- **Naturality of the degree-zero coaugmentation** under continuous maps `f : X ⟶ Y`. -/
@[reassoc (attr := simp)] lemma singularCohomology₀η_naturality {X Y : TopCat.{w}} (f : X ⟶ Y) :
    Y.singularCohomology₀η R k M ≫ TopCat.singularCohomologyMap f 0 =
      X.singularCohomology₀η R k M := by
  refine ModuleCat.hom_ext (LinearMap.ext fun e ↦ ?_)
  change TopCat.singularCohomologyMap f 0 (Y.singularCohomology₀η R k M e) =
    X.singularCohomology₀η R k M e
  rw [singularCohomology₀η_apply, singularCohomology₀η_apply,
    singularCohomologyMap_homologyπ_constSingularCocycle]

/-- On a point `X`, `singularCohomology₀η` equals `(singularCohomologyPointZeroIso).inv`. -/
lemma singularCohomology₀η_point [Unique X] :
    X.singularCohomology₀η R k M = (TauCeti.singularCohomologyPointZeroIso R k M X).inv := by
  refine ModuleCat.hom_ext (LinearMap.ext fun e ↦ ?_)
  exact (X.singularCohomology₀η_apply R k M e).trans
    (TauCeti.singularCohomologyPointZeroIso_inv_apply R k M X e).symm

/-- `singularCohomology₀η` factors through `X ⟶ pt` and `(singularCohomologyPointZeroIso).inv`. -/
lemma singularCohomology₀η_eq_point_pullback :
    X.singularCohomology₀η R k M =
      (TauCeti.singularCohomologyPointZeroIso R k M (TopCat.of PUnit.{w + 1})).inv ≫
        TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.const X PUnit.unit)) 0 := by
  rw [← singularCohomology₀η_point, singularCohomology₀η_naturality]

/-- **Reduced singular cohomology** `H̃ⁿ(X; R, M)`: `cokernel (singularCohomology₀η)` in degree `0`
and ordinary singular cohomology `X.singularCohomology R k M n` in positive degrees `n + 1`. -/
@[expose] protected def reducedSingularCohomology : ℕ → ModuleCat.{v} k
  | 0 => cokernel (X.singularCohomology₀η R k M)
  | n + 1 => X.singularCohomology R k M (n + 1)

/-- In degree `0`, reduced singular cohomology is the cokernel of `TopCat.singularCohomology₀η`. -/
@[simp, grind =] lemma reducedSingularCohomology_zero :
    X.reducedSingularCohomology R k M 0 = cokernel (X.singularCohomology₀η R k M) := (rfl)

/-- In positive degrees `n + 1`, reduced singular cohomology coincides with ordinary singular
cohomology. -/
@[simp, grind =] lemma reducedSingularCohomology_succ (n : ℕ) :
    X.reducedSingularCohomology R k M (n + 1) = X.singularCohomology R k M (n + 1) := (rfl)

variable {X R k M} in
/-- **Functorial pullback on reduced singular cohomology** induced by `f : X ⟶ Y`. -/
@[expose] protected def reducedSingularCohomologyMap {X Y : TopCat.{w}} (f : X ⟶ Y) :
    (n : ℕ) → Y.reducedSingularCohomology R k M n ⟶ X.reducedSingularCohomology R k M n
  | 0 => cokernel.map (Y.singularCohomology₀η R k M) (X.singularCohomology₀η R k M)
      (𝟙 (ModuleCat.of k (R ⟶ M))) (TopCat.singularCohomologyMap f 0) (by simp)
  | n + 1 => TopCat.singularCohomologyMap f (n + 1)

variable {X R k M} in
/-- In degree `0`, `TopCat.reducedSingularCohomologyMap` is the induced cokernel morphism. -/
lemma reducedSingularCohomologyMap_zero {X Y : TopCat.{w}} (f : X ⟶ Y) :
    TopCat.reducedSingularCohomologyMap (R := R) (k := k) (M := M) f 0 =
      cokernel.map (Y.singularCohomology₀η R k M) (X.singularCohomology₀η R k M)
        (𝟙 (ModuleCat.of k (R ⟶ M))) (TopCat.singularCohomologyMap f 0) (by simp) := (rfl)

variable {X R k M} in
/-- In positive degrees `n + 1`, `TopCat.reducedSingularCohomologyMap` agrees with
`TopCat.singularCohomologyMap`. -/
@[simp, grind =] lemma reducedSingularCohomologyMap_succ {X Y : TopCat.{w}} (f : X ⟶ Y) (n : ℕ) :
    TopCat.reducedSingularCohomologyMap (R := R) (k := k) (M := M) f (n + 1) =
      TopCat.singularCohomologyMap f (n + 1) := (rfl)

/-- **Canonical quotient projection** `q_Xⁿ : Hⁿ(X; R, M) ⟶ H̃ⁿ(X; R, M)`: the cokernel projection
in degree `0` and the identity morphism in positive degrees `n + 1`. -/
@[expose] def reducedSingularCohomologyπ :
    (n : ℕ) → X.singularCohomology R k M n ⟶ X.reducedSingularCohomology R k M n
  | 0 => cokernel.π (X.singularCohomology₀η R k M)
  | n + 1 => 𝟙 (X.singularCohomology R k M (n + 1))

/-- In degree `0`, `TopCat.reducedSingularCohomologyπ` is the cokernel projection of
`TopCat.singularCohomology₀η`. -/
lemma reducedSingularCohomologyπ_zero :
    X.reducedSingularCohomologyπ R k M 0 = cokernel.π (X.singularCohomology₀η R k M) := (rfl)

/-- In positive degrees `n + 1`, `TopCat.reducedSingularCohomologyπ` is the identity morphism. -/
@[simp, grind =] lemma reducedSingularCohomologyπ_succ (n : ℕ) :
    X.reducedSingularCohomologyπ R k M (n + 1) = 𝟙 (X.singularCohomology R k M (n + 1)) := (rfl)

/-- `TopCat.reducedSingularCohomologyπ` is an epimorphism in every degree `n`. -/
instance epi_reducedSingularCohomologyπ (n : ℕ) :
    Epi (X.reducedSingularCohomologyπ R k M n) := by
  cases n with
  | zero => exact coequalizer.π_epi
  | succ n => exact inferInstanceAs (Epi (𝟙 (X.singularCohomology R k M (n + 1))))

/-- The reduced quotient projection in degree `0` annihilates `TopCat.singularCohomology₀η`. -/
@[reassoc (attr := simp)] lemma singularCohomology₀η_comp_reducedSingularCohomologyπ :
    X.singularCohomology₀η R k M ≫ X.reducedSingularCohomologyπ R k M 0 = 0 := cokernel.condition _

variable {X R k M} in
/-- **Naturality of `TopCat.reducedSingularCohomologyπ`**: `q_Xⁿ ∘ f^* = f̃^* ∘ q_Yⁿ`. -/
@[reassoc (attr := simp)]
lemma reducedSingularCohomologyπ_naturality {X Y : TopCat.{w}} (f : X ⟶ Y) (n : ℕ) :
    TopCat.singularCohomologyMap f n ≫ X.reducedSingularCohomologyπ R k M n =
      Y.reducedSingularCohomologyπ R k M n ≫ TopCat.reducedSingularCohomologyMap f n := by
  cases n with
  | zero => exact (cokernel.π_desc _ _ _).symm
  | succ n =>
    change TopCat.singularCohomologyMap f (n + 1) ≫ 𝟙 _ =
      𝟙 _ ≫ TopCat.singularCohomologyMap f (n + 1)
    rw [Category.comp_id, Category.id_comp]

/-- Functoriality on identities: `TopCat.reducedSingularCohomologyMap (𝟙 X) n = 𝟙 _`. -/
@[simp, grind =] lemma reducedSingularCohomologyMap_id (n : ℕ) :
    TopCat.reducedSingularCohomologyMap (R := R) (k := k) (M := M) (𝟙 X) n = 𝟙 _ := by
  rw [← cancel_epi (X.reducedSingularCohomologyπ R k M n),
    ← reducedSingularCohomologyπ_naturality, singularCohomologyMap_id, Category.id_comp,
    Category.comp_id]

variable {X R k M} in
/-- Contravariant functoriality of `TopCat.reducedSingularCohomologyMap` on compositions. -/
@[reassoc]
lemma reducedSingularCohomologyMap_comp {X Y Z : TopCat.{w}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    TopCat.reducedSingularCohomologyMap (R := R) (k := k) (M := M) (f ≫ g) n =
      TopCat.reducedSingularCohomologyMap g n ≫ TopCat.reducedSingularCohomologyMap f n := by
  rw [← cancel_epi (Z.reducedSingularCohomologyπ R k M n),
    ← reducedSingularCohomologyπ_naturality, singularCohomologyMap_comp, Category.assoc,
    reducedSingularCohomologyπ_naturality, reducedSingularCohomologyπ_naturality_assoc]
end TopCat

namespace TauCeti
variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)

/-- **Reduced singular cohomology in degree `n` as a contravariant functor**
`TopCat.{w}ᵒᵖ ⥤ ModuleCat.{v} k`. -/
@[expose, simps] def reducedSingularCohomologyFunctor (n : ℕ) : TopCat.{w}ᵒᵖ ⥤ ModuleCat.{v} k where
  obj X := X.unop.reducedSingularCohomology R k M n
  map f := TopCat.reducedSingularCohomologyMap f.unop n
  map_id X := X.unop.reducedSingularCohomologyMap_id R k M n
  map_comp f g := TopCat.reducedSingularCohomologyMap_comp g.unop f.unop n

/-- Natural transformation from ordinary to reduced singular cohomology functors in degree `n`. -/
@[expose, simps] def reducedSingularCohomologyπNatTrans (n : ℕ) :
    singularCohomologyFunctor R k M n ⟶ reducedSingularCohomologyFunctor R k M n where
  app X := X.unop.reducedSingularCohomologyπ R k M n
  naturality _ _ f := TopCat.reducedSingularCohomologyπ_naturality f.unop n

/-- **Natural isomorphism between ordinary and reduced singular cohomology in positive degrees**
`n + 1`. -/
@[expose, simps!] def reducedSingularCohomologySuccIso (n : ℕ) :
    singularCohomologyFunctor R k M (n + 1) ≅ reducedSingularCohomologyFunctor R k M (n + 1) :=
  NatIso.ofComponents (fun X ↦ Iso.refl (X.unop.singularCohomology R k M (n + 1))) fun f ↦ by
    change TopCat.singularCohomologyMap f.unop (n + 1) ≫ 𝟙 _ =
      𝟙 _ ≫ TopCat.singularCohomologyMap f.unop (n + 1)
    rw [Category.comp_id, Category.id_comp]
end TauCeti

/-! ### 2. Zeroth cohomology product structure, basepoint splitting, and homotopy invariance -/

namespace TopCat
variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (X : TopCat.{w}) (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)

/-- Evaluating the degree-zero Kronecker pairing of a `0`-cocycle `φ` at the vertex class
`singularHomology₀Section R x` recovers the vertex evaluation of `φ` at `x`. -/
@[simp, reassoc] lemma singularHomology₀Section_comp_singularKronecker_homologyπ_zero
    (x : X) (φ : (X.singularCochainComplex R k M).cycles 0) :
    TauCeti.singularHomology₀Section R x ≫
        X.singularKronecker k 0 ((X.singularCochainComplex R k M).homologyπ 0 φ) =
      (toSSet.obj X).ιChainComplex (toSSetObj₀Equiv.symm x) ≫
        (X.singularCochainComplex R k M).iCycles 0 φ := by
  refine (congrArg (· ≫ X.singularKronecker k 0 ((X.singularCochainComplex R k M).homologyπ 0 φ))
    ((TauCeti.singularHomology₀Section_def R x).trans
      (SSet.ιHomology₀_def R (toSSetObj₀Equiv.symm x)))).trans ?_
  exact ((Category.assoc _ _
    (X.singularKronecker k 0 ((X.singularCochainComplex R k M).homologyπ 0 φ) :
      ((toSSet.obj X).chainComplex R).homology 0 ⟶ M)).trans
    (congrArg (_ ≫ ·) (X.singularKronecker_homologyπ k 0 φ))).trans
    (HomologicalComplex.liftCycles_i_assoc _ _ _ _ _ _)

/-- **Point evaluation on degree-zero singular cohomology**: evaluates `α ∈ H⁰(X; R, M)` on the
homology class `TauCeti.singularHomology₀Section R x₀` of a chosen point `x₀ : X`. -/
def singularCohomology₀Eval (x₀ : X) :
    X.singularCohomology R k M 0 ⟶ ModuleCat.of k (R ⟶ M) :=
  ModuleCat.ofHom ((Linear.leftComp k M (TauCeti.singularHomology₀Section R x₀)).comp
    (X.singularKronecker k 0))

/-- Explicit definition of `TopCat.singularCohomology₀Eval`. -/
lemma singularCohomology₀Eval_def (x₀ : X) :
    X.singularCohomology₀Eval R k M x₀ =
      ModuleCat.ofHom ((Linear.leftComp k M (TauCeti.singularHomology₀Section R x₀)).comp
        (X.singularKronecker k 0)) := (rfl)

/-- Applying `TopCat.singularCohomology₀Eval` to `α ∈ H⁰(X; R, M)` pairs `α` with the vertex
homology class of `x₀`. -/
@[simp, grind =] lemma singularCohomology₀Eval_apply (x₀ : X) (α : X.singularCohomology R k M 0) :
    X.singularCohomology₀Eval R k M x₀ α =
      TauCeti.singularHomology₀Section R x₀ ≫ X.singularKronecker k 0 α := (rfl)

/-- Point evaluation at any `x₀ : X` is a left inverse to `TopCat.singularCohomology₀η`. -/
@[reassoc (attr := simp)] lemma singularCohomology₀η_comp_singularCohomology₀Eval (x₀ : X) :
    X.singularCohomology₀η R k M ≫ X.singularCohomology₀Eval R k M x₀ = 𝟙 _ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun e ↦ ?_)
  change X.singularCohomology₀Eval R k M x₀ (X.singularCohomology₀η R k M e) = e
  rw [singularCohomology₀Eval_apply, singularCohomology₀η_apply,
    singularHomology₀Section_comp_singularKronecker_homologyπ_zero,
    iCycles_constSingularCocycle, SSet.ιChainComplex_constCochain]

/-- On a nonempty space `X`, `TopCat.singularCohomology₀η` is a monomorphism. -/
instance mono_singularCohomology₀η [Nonempty X] :
    Mono (X.singularCohomology₀η R k M) :=
  let ⟨x₀⟩ := ‹Nonempty X›
  (IsSplitMono.mk' ⟨X.singularCohomology₀Eval R k M x₀,
    X.singularCohomology₀η_comp_singularCohomology₀Eval R k M x₀⟩).mono

variable {X R k M} in
/-- Naturality of point evaluation under continuous maps `f : X ⟶ Y`: evaluating `f^* α` at `x₀`
agrees with evaluating `α` at `f x₀`. -/
@[reassoc]
lemma singularCohomologyMap_comp_singularCohomology₀Eval {X Y : TopCat.{w}} (f : X ⟶ Y) (x₀ : X) :
    TopCat.singularCohomologyMap f 0 ≫ X.singularCohomology₀Eval R k M x₀ =
      Y.singularCohomology₀Eval R k M (f x₀) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun α ↦ ?_)
  change X.singularCohomology₀Eval R k M x₀ (TopCat.singularCohomologyMap f 0 α) =
    Y.singularCohomology₀Eval R k M (f x₀) α
  rw [singularCohomology₀Eval_apply, singularCohomology₀Eval_apply,
    singularKronecker_naturality, ← Category.assoc,
    TauCeti.singularHomology₀Section_naturality]

private def sigmaHomLinearEquiv {ι : Type w} :
    ((∐ fun _ : ι ↦ R) ⟶ M) ≃ₗ[k] (ι → (R ⟶ M)) where
  toFun g i := Sigma.ι (fun _ : ι ↦ R) i ≫ g
  map_add' _ _ := funext fun _ ↦ Preadditive.comp_add _ _ _ _ _ _
  map_smul' _ _ := funext fun _ ↦ Linear.comp_smul _ _ _ _ _ _
  invFun f := Sigma.desc f
  left_inv _ := Sigma.hom_ext _ _ fun i ↦ Sigma.ι_comp_desc _ i
  right_inv f := funext fun i ↦ Sigma.ι_comp_desc f i

/-- **Path-component product decomposition of zeroth singular cohomology**: evaluating cohomology
classes via `TopCat.singularKronecker` across `TopCat.singularHomology₀Iso` identifies
`H⁰(X; R, M)` `k`-linearly with `ZerothHomotopy X → (R ⟶ M)`. -/
def singularCohomology₀Equiv :
    X.singularCohomology R k M 0 ≃ₗ[k] (ZerothHomotopy X → (R ⟶ M)) :=
  (LinearEquiv.ofBijective (X.singularKronecker k 0)
    (X.singularKronecker_bijective_zero k)).trans
    ((Linear.homCongr k (X.singularHomology₀Iso R) (Iso.refl M)).trans
      (sigmaHomLinearEquiv R k M))

/-- At `ZerothHomotopy.mk x`, `singularCohomology₀Equiv` pairs `α` with `[x]`. -/
@[simp, grind =]
lemma singularCohomology₀Equiv_apply_mk (α : X.singularCohomology R k M 0) (x : X) :
    X.singularCohomology₀Equiv R k M α (ZerothHomotopy.mk x) =
      TauCeti.singularHomology₀Section R x ≫ X.singularKronecker k 0 α := by
  simp only [singularCohomology₀Equiv, LinearEquiv.trans_apply,
    LinearEquiv.ofBijective_apply, Linear.homCongr_apply, Iso.refl_hom, Category.comp_id]
  change Sigma.ι (fun _ : ZerothHomotopy X ↦ R) (ZerothHomotopy.mk x) ≫
    ((X.singularHomology₀Iso R).inv ≫ X.singularKronecker k 0 α) = _
  rw [← TauCeti.singularHomology₀Section_singularHomology₀Iso_hom,
    Category.assoc, Iso.hom_inv_id_assoc]

/-- `TopCat.singularCohomology₀Equiv` sends `singularCohomology₀η e` to the constant family `e`. -/
@[simp, grind =] lemma singularCohomology₀Equiv_singularCohomology₀η (e : R ⟶ M) :
    X.singularCohomology₀Equiv R k M (X.singularCohomology₀η R k M e) = fun _ ↦ e := by
  ext c
  induction c with
  | mk x =>
    rw [singularCohomology₀Equiv_apply_mk, ← singularCohomology₀Eval_apply]
    exact ConcreteCategory.congr_hom
      (X.singularCohomology₀η_comp_singularCohomology₀Eval R k M x) e

variable {X R k M} in
/-- **Naturality of `TopCat.singularCohomology₀Equiv`** along `f : X ⟶ Y`. -/
lemma singularCohomology₀Equiv_singularCohomologyMap {X Y : TopCat.{w}} (f : X ⟶ Y)
    (α : Y.singularCohomology R k M 0) (c : ZerothHomotopy X) :
    X.singularCohomology₀Equiv R k M (TopCat.singularCohomologyMap f 0 α) c =
      Y.singularCohomology₀Equiv R k M α
        (ZerothHomotopy.lift (fun x ↦ ZerothHomotopy.mk (f x))
          (fun _ _ γ ↦ ZerothHomotopy.sound (γ.map f.hom.continuous)) c) := by
  induction c with
  | mk x =>
    rw [ZerothHomotopy.lift_mk, singularCohomology₀Equiv_apply_mk,
      singularCohomology₀Equiv_apply_mk, singularKronecker_naturality, ← Category.assoc,
      TauCeti.singularHomology₀Section_naturality]

/-- The degree-zero coaugmentation short complex `Hom(R, M) ⟶ H⁰(X; R, M) ⟶ H̃⁰(X; R, M)`. -/
abbrev singularCohomology₀ShortComplex : ShortComplex (ModuleCat.{v} k) :=
  ShortComplex.mk (X.singularCohomology₀η R k M)
    (X.reducedSingularCohomologyπ R k M 0)
    (X.singularCohomology₀η_comp_reducedSingularCohomologyπ R k M)

/-- Explicit definition of `TopCat.singularCohomology₀ShortComplex`. -/
lemma singularCohomology₀ShortComplex_def :
    X.singularCohomology₀ShortComplex R k M =
      ShortComplex.mk (X.singularCohomology₀η R k M)
        (X.reducedSingularCohomologyπ R k M 0)
        (X.singularCohomology₀η_comp_reducedSingularCohomologyπ R k M) := (rfl)

/-- The coaugmentation short complex `Hom(R, M) ⟶ H⁰(X; R, M) ⟶ H̃⁰(X; R, M)` is exact. -/
lemma exact_singularCohomology₀ShortComplex :
    (X.singularCohomology₀ShortComplex R k M).Exact :=
  ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)

/-- On any nonempty space `X`, `Hom(R, M) ⟶ H⁰(X; R, M) ⟶ H̃⁰(X; R, M)` is short exact. -/
lemma shortExact_singularCohomology₀ShortComplex [Nonempty X] :
    (X.singularCohomology₀ShortComplex R k M).ShortExact where
  exact := X.exact_singularCohomology₀ShortComplex R k M

/-- **Basepoint splitting of zeroth singular cohomology** via `TopCat.singularCohomology₀Eval`. -/
def singularCohomology₀Splitting (x₀ : X) :
    (X.singularCohomology₀ShortComplex R k M).Splitting :=
  ShortComplex.Splitting.ofExactOfRetraction _ (X.exact_singularCohomology₀ShortComplex R k M)
    (X.singularCohomology₀Eval R k M x₀)
    (X.singularCohomology₀η_comp_singularCohomology₀Eval R k M x₀) inferInstance

/-- The retraction component of `TopCat.singularCohomology₀Splitting` is point evaluation at
`x₀`. -/
@[simp, grind =] lemma singularCohomology₀Splitting_r (x₀ : X) :
    (X.singularCohomology₀Splitting R k M x₀).r = X.singularCohomology₀Eval R k M x₀ := (rfl)

/-- **Basepoint biproduct decomposition**: `H⁰(X; R, M) ≅ Hom(R, M) ⊞ H̃⁰(X; R, M)`. -/
def singularCohomology₀SplitIso (x₀ : X) :
    X.singularCohomology R k M 0 ≅
      ModuleCat.of k (R ⟶ M) ⊞ X.reducedSingularCohomology R k M 0 :=
  (X.singularCohomology₀Splitting R k M x₀).isoBinaryBiproduct

/-- Explicit definition of `TopCat.singularCohomology₀SplitIso`. -/
lemma singularCohomology₀SplitIso_def (x₀ : X) :
    X.singularCohomology₀SplitIso R k M x₀ =
      (X.singularCohomology₀Splitting R k M x₀).isoBinaryBiproduct := (rfl)

/-- The first projection of `TopCat.singularCohomology₀SplitIso` is point evaluation at `x₀`. -/
@[reassoc (attr := simp)] lemma singularCohomology₀SplitIso_hom_fst (x₀ : X) :
    (X.singularCohomology₀SplitIso R k M x₀).hom ≫ biprod.fst =
      X.singularCohomology₀Eval R k M x₀ := biprod.lift_fst _ _

/-- The second projection of `TopCat.singularCohomology₀SplitIso` is the reduced quotient
projection `reducedSingularCohomologyπ`. -/
@[reassoc (attr := simp)] lemma singularCohomology₀SplitIso_hom_snd (x₀ : X) :
    (X.singularCohomology₀SplitIso R k M x₀).hom ≫ biprod.snd =
      X.reducedSingularCohomologyπ R k M 0 := biprod.lift_snd _ _

/-- The first summand inclusion of `(X.singularCohomology₀SplitIso R k M x₀).inv` is the
coaugmentation `singularCohomology₀η`. -/
@[reassoc (attr := simp)] lemma inl_singularCohomology₀SplitIso_inv (x₀ : X) :
    biprod.inl ≫ (X.singularCohomology₀SplitIso R k M x₀).inv =
      X.singularCohomology₀η R k M := biprod.inl_desc _ _

/-- The second summand inclusion of `(X.singularCohomology₀SplitIso R k M x₀).inv` vanishes under
point evaluation at `x₀`. -/
@[reassoc (attr := simp)] lemma inr_singularCohomology₀SplitIso_inv_comp_eval (x₀ : X) :
    biprod.inr ≫ (X.singularCohomology₀SplitIso R k M x₀).inv ≫
      X.singularCohomology₀Eval R k M x₀ = 0 := by
  rw [← X.singularCohomology₀SplitIso_hom_fst R k M x₀, Iso.inv_hom_id_assoc, biprod.inr_fst]

/-- The second summand inclusion of `(X.singularCohomology₀SplitIso R k M x₀).inv` is a right
inverse to `reducedSingularCohomologyπ`. -/
@[reassoc (attr := simp)] lemma inr_singularCohomology₀SplitIso_inv_comp_π (x₀ : X) :
    biprod.inr ≫ (X.singularCohomology₀SplitIso R k M x₀).inv ≫
      X.reducedSingularCohomologyπ R k M 0 = 𝟙 _ := by
  rw [← X.singularCohomology₀SplitIso_hom_snd R k M x₀, Iso.inv_hom_id_assoc, biprod.inr_snd]

private lemma singularCohomology₀SplitIso_hom_comp_inv_eq (x₀ : X) :
    (X.singularCohomology₀SplitIso R k M x₀).hom ≫
        (X.singularCohomology₀SplitIso R k M x₀).inv =
      X.singularCohomology₀Eval R k M x₀ ≫ X.singularCohomology₀η R k M +
        X.reducedSingularCohomologyπ R k M 0 ≫
          (biprod.inr ≫ (X.singularCohomology₀SplitIso R k M x₀).inv) := by
  calc (X.singularCohomology₀SplitIso R k M x₀).hom ≫
        (X.singularCohomology₀SplitIso R k M x₀).inv
      = (X.singularCohomology₀SplitIso R k M x₀).hom ≫
          (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫
            (X.singularCohomology₀SplitIso R k M x₀).inv := by rw [biprod.total, Category.id_comp]
    _ = ((X.singularCohomology₀SplitIso R k M x₀).hom ≫ biprod.fst) ≫
          (biprod.inl ≫ (X.singularCohomology₀SplitIso R k M x₀).inv) +
        ((X.singularCohomology₀SplitIso R k M x₀).hom ≫ biprod.snd) ≫
          (biprod.inr ≫ (X.singularCohomology₀SplitIso R k M x₀).inv) := by
        rw [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Category.assoc,
          Category.assoc, Category.assoc]
    _ = _ := by
        rw [singularCohomology₀SplitIso_hom_fst, inl_singularCohomology₀SplitIso_inv,
          singularCohomology₀SplitIso_hom_snd]

variable {X R k M} in
/-- **Pointed naturality of `TopCat.singularCohomology₀SplitIso`** under `f : X ⟶ Y`. -/
@[reassoc]
lemma singularCohomology₀SplitIso_hom_naturality {X Y : TopCat.{w}} (f : X ⟶ Y) (x₀ : X) :
    TopCat.singularCohomologyMap f 0 ≫ (X.singularCohomology₀SplitIso R k M x₀).hom =
      (Y.singularCohomology₀SplitIso R k M (f x₀)).hom ≫
        biprod.map (𝟙 _) (TopCat.reducedSingularCohomologyMap f 0) := by
  apply biprod.hom_ext
  · rw [Category.assoc, Category.assoc, singularCohomology₀SplitIso_hom_fst,
      biprod.map_fst, Category.comp_id, singularCohomology₀SplitIso_hom_fst,
      singularCohomologyMap_comp_singularCohomology₀Eval]
  · rw [Category.assoc, Category.assoc, singularCohomology₀SplitIso_hom_snd,
      biprod.map_snd, singularCohomology₀SplitIso_hom_snd_assoc,
      reducedSingularCohomologyπ_naturality]

/-- On a path-connected space `X`, `TopCat.singularCohomology₀η` is an isomorphism. -/
instance isIso_singularCohomology₀η [PathConnectedSpace X] :
    IsIso (X.singularCohomology₀η R k M) := by
  let x₀ : X := Classical.arbitrary X
  refine ⟨X.singularCohomology₀Eval R k M x₀,
    X.singularCohomology₀η_comp_singularCohomology₀Eval R k M x₀, ?_⟩
  refine ModuleCat.hom_ext (LinearMap.ext fun α ↦ ?_)
  apply (X.singularKronecker_bijective_zero k).1
  refine TauCeti.singularHomology₀_hom_ext R fun x ↦ ?_
  change TauCeti.singularHomology₀Section R x ≫ X.singularKronecker k 0
      (X.singularCohomology₀η R k M (X.singularCohomology₀Eval R k M x₀ α)) =
    TauCeti.singularHomology₀Section R x ≫ X.singularKronecker k 0 α
  rw [singularCohomology₀η_apply, singularHomology₀Section_comp_singularKronecker_homologyπ_zero,
    iCycles_constSingularCocycle, SSet.ιChainComplex_constCochain,
    singularCohomology₀Eval_apply,
    TauCeti.singularHomology₀Section_eq_of_pathConnectedSpace R x₀ x]
end TopCat

namespace TauCeti
variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  {X : TopCat.{w}} (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)

private def extendZeroByBasepoint (x₀ : X) :
    ({c : ZerothHomotopy X // c ≠ ZerothHomotopy.mk x₀} → (R ⟶ M)) →ₗ[k]
      (ZerothHomotopy X → (R ⟶ M)) where
  toFun f c :=
    have := Classical.decEq (ZerothHomotopy X)
    if hc : c = ZerothHomotopy.mk x₀ then 0 else f ⟨c, hc⟩
  map_add' _ _ := by classical ext c; by_cases hc : c = ZerothHomotopy.mk x₀ <;> simp [hc]
  map_smul' _ _ := by classical ext c; by_cases hc : c = ZerothHomotopy.mk x₀ <;> simp [hc]

/-- **Product decomposition of reduced zeroth singular cohomology**: a chosen basepoint `x₀ : X`
identifies `H̃⁰(X; R, M)` `k`-linearly with `{c : ZerothHomotopy X // c ≠ .mk x₀} → (R ⟶ M)`. -/
private lemma inr_splitIso_inv_π_apply (x₀ : X) (α : X.singularCohomology R k M 0) :
    (biprod.inr ≫ (X.singularCohomology₀SplitIso R k M x₀).inv)
      (X.reducedSingularCohomologyπ R k M 0 α) =
      α - X.singularCohomology₀η R k M (X.singularCohomology₀Eval R k M x₀ α) := by
  have hid := ConcreteCategory.congr_hom (X.singularCohomology₀SplitIso R k M x₀).hom_inv_id α
  rw [TopCat.singularCohomology₀SplitIso_hom_comp_inv_eq X R k M x₀] at hid
  exact eq_sub_of_add_eq' hid

/-- **Product decomposition of reduced zeroth singular cohomology**: a chosen basepoint `x₀ : X`
identifies `H̃⁰(X; R, M)` `k`-linearly with `{c : ZerothHomotopy X // c ≠ .mk x₀} → (R ⟶ M)`. -/
def reducedSingularCohomology₀Equiv (x₀ : X) :
    X.reducedSingularCohomology R k M 0 ≃ₗ[k]
      ({c : ZerothHomotopy X // c ≠ ZerothHomotopy.mk x₀} → (R ⟶ M)) :=
  let s := (biprod.inr ≫ (X.singularCohomology₀SplitIso R k M x₀).inv).hom
  LinearEquiv.ofLinearMap
    { toFun β c := X.singularCohomology₀Equiv R k M (s β) c.val
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
    ((X.reducedSingularCohomologyπ R k M 0).hom.comp
      ((X.singularCohomology₀Equiv R k M).symm.toLinearMap.comp (extendZeroByBasepoint R k M x₀)))
    (LinearMap.ext fun f ↦ by
      classical
      ext ⟨c, hc⟩
      let γ := (X.singularCohomology₀Equiv R k M).symm (extendZeroByBasepoint R k M x₀ f)
      have hγ : X.singularCohomology₀Eval R k M x₀ γ = 0 := by
        rw [TopCat.singularCohomology₀Eval_apply, ← TopCat.singularCohomology₀Equiv_apply_mk,
          LinearEquiv.apply_symm_apply]
        exact dite_eq_left rfl
      change X.singularCohomology₀Equiv R k M
        ((biprod.inr ≫ (X.singularCohomology₀SplitIso R k M x₀).inv)
          (X.reducedSingularCohomologyπ R k M 0 γ)) c = f ⟨c, hc⟩
      rw [inr_splitIso_inv_π_apply R k M x₀ γ, hγ, map_zero, sub_zero,
        LinearEquiv.apply_symm_apply]
      exact dite_eq_right hc)
    (LinearMap.ext fun β ↦ by
      classical
      have hβ : X.singularCohomology₀Equiv R k M (s β) (ZerothHomotopy.mk x₀) = 0 := by
        rw [TopCat.singularCohomology₀Equiv_apply_mk, ← TopCat.singularCohomology₀Eval_apply]
        exact ConcreteCategory.congr_hom
          (X.inr_singularCohomology₀SplitIso_inv_comp_eval R k M x₀) β
      have hfun : extendZeroByBasepoint R k M x₀
          (fun c ↦ X.singularCohomology₀Equiv R k M (s β) c.val) =
            X.singularCohomology₀Equiv R k M (s β) := by
        ext c
        by_cases hc : c = ZerothHomotopy.mk x₀
        · subst hc; exact (dite_eq_left rfl).trans hβ.symm
        · exact dite_eq_right hc
      change X.reducedSingularCohomologyπ R k M 0 ((X.singularCohomology₀Equiv R k M).symm
        (extendZeroByBasepoint R k M x₀ fun c ↦ X.singularCohomology₀Equiv R k M (s β) c.val)) = β
      rw [hfun, LinearEquiv.symm_apply_apply]
      exact ConcreteCategory.congr_hom (X.inr_singularCohomology₀SplitIso_inv_comp_π R k M x₀) β)

/-- On the reduced projection of `α ∈ H⁰(X; R, M)`, `reducedSingularCohomology₀Equiv` evaluates the
difference between `α` on path component `c` and `α` at the basepoint `x₀`. -/
@[simp, grind =] lemma reducedSingularCohomology₀Equiv_π_apply (x₀ : X)
    (α : X.singularCohomology R k M 0)
    (c : {c : ZerothHomotopy X // c ≠ ZerothHomotopy.mk x₀}) :
    reducedSingularCohomology₀Equiv R k M x₀ (X.reducedSingularCohomologyπ R k M 0 α) c =
      X.singularCohomology₀Equiv R k M α c.val - X.singularCohomology₀Eval R k M x₀ α := by
  change X.singularCohomology₀Equiv R k M
    ((biprod.inr ≫ (X.singularCohomology₀SplitIso R k M x₀).inv)
      (X.reducedSingularCohomologyπ R k M 0 α)) c.val = _
  rw [inr_splitIso_inv_π_apply R k M x₀ α, map_sub, Pi.sub_apply,
    TopCat.singularCohomology₀Equiv_singularCohomology₀η]

/-- **The reduced zeroth singular cohomology of a path-connected space vanishes.** -/
theorem isZero_reducedSingularCohomology_zero (X : TopCat.{w}) [PathConnectedSpace X] :
    IsZero (X.reducedSingularCohomology R k M 0) :=
  isZero_cokernel_of_epi (X.singularCohomology₀η R k M)

/-- **Path-connectedness criterion via reduced zeroth singular cohomology**: if `Y` is nonempty
and `H̃⁰(Y; K, K) = 0` over a nontrivial ring `K` (for any `k₀`-linear structure on `ModuleCat K`,
in particular `k₀ = ℤ` or commutative `k₀ = K`), then `Y` is path-connected. -/
theorem pathConnectedSpace_of_isZero_reducedSingularCohomology_zero
    {K : Type w} [Ring K] [Nontrivial K] {k₀ : Type*} [Ring k₀]
    [Linear k₀ (ModuleCat.{w} K)] {Y : TopCat.{w}} [Nonempty Y]
    (h : IsZero (Y.reducedSingularCohomology (ModuleCat.of K K) k₀ (ModuleCat.of K K) 0)) :
    PathConnectedSpace Y := by
  classical
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have hsub := (reducedSingularCohomology₀Equiv (ModuleCat.of K K) k₀ (ModuleCat.of K K)
    y₀).toEquiv.subsingleton_congr.mp (ModuleCat.subsingleton_of_isZero h)
  have hc : ∀ c : ZerothHomotopy Y, c = ZerothHomotopy.mk y₀ := fun c ↦ by_contra fun hc ↦ by
    have hf := congrFun (hsub.elim (fun _ ↦ 0)
      fun d ↦ if d = ⟨c, hc⟩ then 𝟙 (ModuleCat.of K K) else 0) ⟨c, hc⟩
    simp only [ite_true] at hf
    exact zero_ne_one (α := K) (ConcreteCategory.congr_hom hf (1 : K))
  exact pathConnectedSpace_iff_zerothHomotopy.2 ⟨⟨.mk y₀⟩, ⟨fun c d ↦ by rw [hc c, hc d]⟩⟩

/-- **The reduced singular cohomology of a contractible space vanishes in every degree.** -/
theorem isZero_reducedSingularCohomology_of_contractibleSpace (X : TopCat.{w})
    [ContractibleSpace X] (n : ℕ) :
    IsZero (X.reducedSingularCohomology R k M n) := by
  cases n with
  | zero => exact isZero_reducedSingularCohomology_zero R k M X
  | succ n => exact isZero_singularCohomology_of_contractibleSpace R k M X n.succ_ne_zero

/-- **The reduced singular cohomology of the empty space vanishes in every degree.** -/
theorem isZero_reducedSingularCohomology_of_isEmpty (X : TopCat.{w}) [IsEmpty X] (n : ℕ) :
    IsZero (X.reducedSingularCohomology R k M n) := by
  have h₀ := isZero_singularCohomology_of_isEmpty R k M X n
  rw [IsZero.iff_id_eq_zero, ← cancel_epi (X.reducedSingularCohomologyπ R k M n)]
  exact h₀.eq_of_src _ _
end TauCeti

namespace TopCat.Homotopy
variable {X Y : TopCat.{w}} {f g : X ⟶ Y} (H : Homotopy f g)
  {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)

include H in
/-- **Homotopy invariance of reduced singular cohomology** in every degree `n : ℕ`. -/
lemma congr_reducedSingularCohomologyMap (n : ℕ) :
    TopCat.reducedSingularCohomologyMap (R := R) (k := k) (M := M) f n =
      TopCat.reducedSingularCohomologyMap g n := by
  rw [← cancel_epi (Y.reducedSingularCohomologyπ R k M n),
    ← TopCat.reducedSingularCohomologyπ_naturality,
    ← TopCat.reducedSingularCohomologyπ_naturality,
    H.congr_singularCohomologyMap R k M n]
end TopCat.Homotopy

namespace ContinuousMap.HomotopyEquiv
variable {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  (e : ContinuousMap.HomotopyEquiv X Y)
  {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)

/-- **A homotopy equivalence induces an isomorphism on reduced singular cohomology** in every
degree `n : ℕ`. -/
def reducedSingularCohomologyIso (n : ℕ) :
    (TopCat.of Y).reducedSingularCohomology R k M n ≅
      (TopCat.of X).reducedSingularCohomology R k M n where
  hom := TopCat.reducedSingularCohomologyMap (TopCat.ofHom e.toFun) n
  inv := TopCat.reducedSingularCohomologyMap (TopCat.ofHom e.invFun) n
  hom_inv_id := by
    rw [← TopCat.reducedSingularCohomologyMap_comp, ← TopCat.reducedSingularCohomologyMap_id]
    exact TopCat.Homotopy.congr_reducedSingularCohomologyMap e.right_inv.some R k M n
  inv_hom_id := by
    rw [← TopCat.reducedSingularCohomologyMap_comp, ← TopCat.reducedSingularCohomologyMap_id]
    exact TopCat.Homotopy.congr_reducedSingularCohomologyMap e.left_inv.some R k M n

/-- The forward morphism of `reducedSingularCohomologyIso` is pullback along `e.toFun`. -/
@[simp, grind =] lemma reducedSingularCohomologyIso_hom (n : ℕ) :
    (e.reducedSingularCohomologyIso R k M n).hom =
      TopCat.reducedSingularCohomologyMap (TopCat.ofHom e.toFun) n := (rfl)

/-- The inverse morphism of `reducedSingularCohomologyIso` is pullback along `e.invFun`. -/
@[simp, grind =] lemma reducedSingularCohomologyIso_inv (n : ℕ) :
    (e.reducedSingularCohomologyIso R k M n).inv =
      TopCat.reducedSingularCohomologyMap (TopCat.ofHom e.invFun) n := (rfl)
end ContinuousMap.HomotopyEquiv

/-! ### 3. Reduced pair cohomology sequence and relative contractible / basepoint identification -/

namespace TopPair
open TauCeti

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (P : TopPair.{w}) (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)

/-- Evaluating a degree-zero relative cohomology class at any image point `P.map a₀` vanishes. -/
@[simp, reassoc] lemma singularCohomologyπ_comp_singularCohomology₀Eval (a₀ : P.snd) :
    P.singularCohomologyπ R k M 0 ≫ P.fst.singularCohomology₀Eval R k M (P.map a₀) = 0 := by
  rw [← TopCat.singularCohomologyMap_comp_singularCohomology₀Eval P.map a₀,
    P.singularCohomologyπ_comp_singularCohomologyMap_assoc, zero_comp]

/-- The degree-zero connecting morphism `δ⁰ : H⁰(A; R, M) ⟶ H¹(X, A; R, M)` annihilates
`TopCat.singularCohomology₀η`. -/
@[reassoc (attr := simp)]
lemma singularCohomology₀η_comp_singularCohomologyδ (m : ℕ) (hm : 0 + 1 = m := by lia) :
    P.snd.singularCohomology₀η R k M ≫ P.singularCohomologyδ R k M 0 m hm = 0 := by
  rw [← TopCat.singularCohomology₀η_naturality (R := R) (k := k) (M := M) P.map, Category.assoc,
    P.singularCohomologyMap_comp_singularCohomologyδ R k M 0 m hm, comp_zero]

/-- **Reduced coboundary morphism** `δ̃ⁿ : H̃ⁿ(A; R, M) ⟶ Hᵐ(X, A; R, M)` (`n + 1 = m`) of a
topological pair `P = (X, A)`. -/
def reducedSingularCohomologyδ (n m : ℕ) (h : n + 1 = m := by lia) :
    P.snd.reducedSingularCohomology R k M n ⟶ P.singularCohomology R k M m :=
  match n with
  | 0 => cokernel.desc (P.snd.singularCohomology₀η R k M)
      (P.singularCohomologyδ R k M 0 m h)
      (P.singularCohomology₀η_comp_singularCohomologyδ R k M m h)
  | n + 1 => P.singularCohomologyδ R k M (n + 1) m h

/-- `TopPair.reducedSingularCohomologyδ` factors `TopPair.singularCohomologyδ` through
`TopCat.reducedSingularCohomologyπ`. -/
@[reassoc (attr := simp)] lemma reducedSingularCohomologyπ_comp_reducedSingularCohomologyδ
    (n m : ℕ) (h : n + 1 = m := by lia) :
    P.snd.reducedSingularCohomologyπ R k M n ≫ P.reducedSingularCohomologyδ R k M n m h =
      P.singularCohomologyδ R k M n m h := by
  cases n with
  | zero => exact cokernel.π_desc _ _ _
  | succ n => exact Category.id_comp _

variable {P R k M} in
/-- **Naturality of `TopPair.reducedSingularCohomologyδ`** under pair maps `f : P ⟶ P'`. -/
@[reassoc] lemma reducedSingularCohomologyδ_naturality {P P' : TopPair.{w}}
    (f : P ⟶ P') (n m : ℕ) (h : n + 1 = m := by lia) :
    P'.reducedSingularCohomologyδ R k M n m h ≫ TopPair.singularCohomologyMap f m =
      TopCat.reducedSingularCohomologyMap (Hom.snd f) n ≫
        P.reducedSingularCohomologyδ R k M n m h := by
  rw [← cancel_epi (P'.snd.reducedSingularCohomologyπ R k M n),
    P'.reducedSingularCohomologyπ_comp_reducedSingularCohomologyδ_assoc R k M n m h,
    ← TopCat.reducedSingularCohomologyπ_naturality_assoc (R := R) (k := k) (M := M) (Hom.snd f) n,
    P.reducedSingularCohomologyπ_comp_reducedSingularCohomologyδ R k M n m h,
    P.singularCohomologyδ_naturality f n m h]

/-- When `P.snd` is nonempty, `H⁰(X, A; R, M) ⟶ H⁰(X; R, M) ⟶ H̃⁰(X; R, M)` is a monomorphism. -/
instance mono_singularCohomologyπ_comp_reducedSingularCohomologyπ_zero [Nonempty P.snd] :
    Mono (P.singularCohomologyπ R k M 0 ≫ P.fst.reducedSingularCohomologyπ R k M 0) := by
  obtain ⟨a₀⟩ := ‹Nonempty P.snd›
  rw [ModuleCat.mono_iff_injective]
  intro x y hxy
  have hdiff : P.fst.reducedSingularCohomologyπ R k M 0
      (P.singularCohomologyπ R k M 0 (x - y)) = 0 := by
    rw [map_sub, map_sub, sub_eq_zero]; exact hxy
  obtain ⟨e, he⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (P.fst.exact_singularCohomology₀ShortComplex R k M)
    (P.singularCohomologyπ R k M 0 (x - y)) hdiff
  have he0 : e = 0 :=
    (ConcreteCategory.congr_hom
      (P.fst.singularCohomology₀η_comp_singularCohomology₀Eval R k M (P.map a₀)) e).symm.trans
      ((congrArg (P.fst.singularCohomology₀Eval R k M (P.map a₀)) he).trans
        (ConcreteCategory.congr_hom
          (P.singularCohomologyπ_comp_singularCohomology₀Eval R k M a₀) (x - y)))
  subst he0
  rw [map_zero] at he
  exact sub_eq_zero.mp ((ModuleCat.mono_iff_injective (P.singularCohomologyπ R k M 0)).1
    inferInstance (he.symm.trans (map_zero _).symm))

/-- The composite of the relative-to-reduced map and pullback along `P.map` vanishes. -/
@[reassoc] lemma singularCohomologyπ_comp_reducedSingularCohomologyMap (n : ℕ) :
    (P.singularCohomologyπ R k M n ≫ P.fst.reducedSingularCohomologyπ R k M n) ≫
      TopCat.reducedSingularCohomologyMap P.map n = 0 := by
  rw [Category.assoc, ← TopCat.reducedSingularCohomologyπ_naturality,
    P.singularCohomologyπ_comp_singularCohomologyMap_assoc, zero_comp]

/-- Pulling back along `P.map` followed by the reduced connecting morphism `δ̃ⁿ` vanishes. -/
@[reassoc (attr := simp)] lemma reducedSingularCohomologyMap_comp_reducedSingularCohomologyδ
    (n m : ℕ) (h : n + 1 = m := by lia) :
    TopCat.reducedSingularCohomologyMap P.map n ≫
      P.reducedSingularCohomologyδ R k M n m h = 0 := by
  rw [← cancel_epi (P.fst.reducedSingularCohomologyπ R k M n), comp_zero,
    ← TopCat.reducedSingularCohomologyπ_naturality_assoc (R := R) (k := k) (M := M) P.map n,
    P.reducedSingularCohomologyπ_comp_reducedSingularCohomologyδ R k M n m h,
    P.singularCohomologyMap_comp_singularCohomologyδ R k M n m h]

/-- The reduced connecting morphism `δ̃ⁿ` followed by the relative-to-reduced map vanishes. -/
@[reassoc (attr := simp)] lemma reducedSingularCohomologyδ_comp_singularCohomologyπ
    (n m : ℕ) (h : n + 1 = m := by lia) :
    P.reducedSingularCohomologyδ R k M n m h ≫
      (P.singularCohomologyπ R k M m ≫ P.fst.reducedSingularCohomologyπ R k M m) = 0 := by
  rw [← cancel_epi (P.snd.reducedSingularCohomologyπ R k M n), comp_zero,
    P.reducedSingularCohomologyπ_comp_reducedSingularCohomologyδ_assoc R k M n m h]
  have hδ := (P.shortExact_singularCochainComplexShortComplex R k M).δ_comp n m (by simpa)
  exact (Category.assoc _ _ _).symm.trans ((hδ =≫ _).trans zero_comp)

/-- **Exactness of the reduced pair cohomology sequence at `Hᵐ(X, A; R, M)`** (`n + 1 = m`). -/
lemma reducedSingularCohomology_exact_relative (n m : ℕ) (h : n + 1 = m := by lia) :
    (ShortComplex.mk (P.reducedSingularCohomologyδ R k M n m h)
      (P.singularCohomologyπ R k M m ≫ P.fst.reducedSingularCohomologyπ R k M m)
      (P.reducedSingularCohomologyδ_comp_singularCohomologyπ R k M n m h)).Exact := by
  subst h
  rw [ShortComplex.moduleCat_exact_iff]
  intro y hy
  have hid : P.singularCohomologyπ R k M (n + 1) ≫
      P.fst.reducedSingularCohomologyπ R k M (n + 1) =
      P.singularCohomologyπ R k M (n + 1) :=
    Category.comp_id (P.singularCohomologyπ R k M (n + 1))
  obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (P.singularCohomology_exact_relative R k M n (n + 1) rfl) y
    ((ConcreteCategory.congr_hom hid.symm y).trans hy)
  exact ⟨P.snd.reducedSingularCohomologyπ R k M n z,
    (ConcreteCategory.congr_hom
      (P.reducedSingularCohomologyπ_comp_reducedSingularCohomologyδ R k M n (n + 1) rfl) z).trans
      hz⟩

/-- **Exactness of the reduced pair cohomology sequence at `H̃ⁿ(X; R, M)`.** -/
lemma reducedSingularCohomology_exact_space (n : ℕ) :
    (ShortComplex.mk (P.singularCohomologyπ R k M n ≫ P.fst.reducedSingularCohomologyπ R k M n)
      (TopCat.reducedSingularCohomologyMap P.map n)
      (P.singularCohomologyπ_comp_reducedSingularCohomologyMap R k M n)).Exact := by
  cases n with
  | zero =>
    rw [ShortComplex.moduleCat_exact_iff]
    intro β hβ
    obtain ⟨α, rfl⟩ := (ModuleCat.epi_iff_surjective
      (P.fst.reducedSingularCohomologyπ R k M 0)).1 inferInstance β
    have hmap : P.snd.reducedSingularCohomologyπ R k M 0
        (TopCat.singularCohomologyMap P.map 0 α) = 0 :=
      (ConcreteCategory.congr_hom
        (TopCat.reducedSingularCohomologyπ_naturality P.map (R := R) (k := k) (M := M) 0) α).trans
        hβ
    obtain ⟨e, he⟩ := (ShortComplex.moduleCat_exact_iff _).1
      (P.snd.exact_singularCohomology₀ShortComplex R k M)
      (TopCat.singularCohomologyMap P.map 0 α) hmap
    let α' : P.fst.singularCohomology R k M 0 := α - P.fst.singularCohomology₀η R k M e
    have hα'_map : TopCat.singularCohomologyMap P.map 0 α' = 0 := by
      rw [map_sub, ← he]
      exact sub_eq_zero.mpr (ConcreteCategory.congr_hom
        (TopCat.singularCohomology₀η_naturality P.map (R := R) (k := k) (M := M)) e).symm
    obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).1
      (P.singularCohomology_exact_space R k M 0) α' hα'_map
    refine ⟨x, ?_⟩
    change P.fst.reducedSingularCohomologyπ R k M 0 (P.singularCohomologyπ R k M 0 x) =
      P.fst.reducedSingularCohomologyπ R k M 0 α
    have hx' : P.singularCohomologyπ R k M 0 x = α' := hx
    have hkill : P.fst.reducedSingularCohomologyπ R k M 0
        (P.fst.singularCohomology₀η R k M e) = 0 :=
      ConcreteCategory.congr_hom
        (P.fst.singularCohomology₀η_comp_reducedSingularCohomologyπ R k M) e
    rw [hx', map_sub, hkill, sub_zero]
  | succ n =>
    rw [ShortComplex.moduleCat_exact_iff]
    intro y hy
    obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).1
      (P.singularCohomology_exact_space R k M (n + 1)) y hy
    have hid : P.singularCohomologyπ R k M (n + 1) ≫
        P.fst.reducedSingularCohomologyπ R k M (n + 1) =
        P.singularCohomologyπ R k M (n + 1) :=
      Category.comp_id (P.singularCohomologyπ R k M (n + 1))
    exact ⟨x, (ConcreteCategory.congr_hom hid x).trans hx⟩

/-- **Exactness of the reduced pair cohomology sequence at `H̃ⁿ(A; R, M)`** (`n + 1 = m`). -/
lemma reducedSingularCohomology_exact_subspace (n m : ℕ) (h : n + 1 = m := by lia) :
    (ShortComplex.mk (TopCat.reducedSingularCohomologyMap P.map n)
      (P.reducedSingularCohomologyδ R k M n m h)
      (P.reducedSingularCohomologyMap_comp_reducedSingularCohomologyδ R k M n m h)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro γ hγ
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective
    (P.snd.reducedSingularCohomologyπ R k M n)).1 inferInstance γ
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (P.singularCohomology_exact_subspace R k M n m h) z
    ((ConcreteCategory.congr_hom
      (P.reducedSingularCohomologyπ_comp_reducedSingularCohomologyδ R k M n m h) z).symm.trans hγ)
  exact ⟨P.fst.reducedSingularCohomologyπ R k M n y,
    (ConcreteCategory.congr_hom
      (TopCat.reducedSingularCohomologyπ_naturality P.map (R := R) (k := k) (M := M) n)
      y).symm.trans (congrArg (P.snd.reducedSingularCohomologyπ R k M n) hy)⟩

/-- **The reduced coboundary morphism is an isomorphism** when `H̃ⁿ(X)` and `H̃ᵐ(X)` vanish
(`n + 1 = m`). -/
theorem isIso_reducedSingularCohomologyδ {n m : ℕ} (h : n + 1 = m := by lia)
    (h₀ : IsZero (P.fst.reducedSingularCohomology R k M n))
    (h₁ : IsZero (P.fst.reducedSingularCohomology R k M m)) :
    IsIso (P.reducedSingularCohomologyδ R k M n m h) := by
  have : Mono (P.reducedSingularCohomologyδ R k M n m h) :=
    (P.reducedSingularCohomology_exact_subspace R k M n m h).mono_g (h₀.eq_of_src _ _)
  have : Epi (P.reducedSingularCohomologyδ R k M n m h) :=
    (P.reducedSingularCohomology_exact_relative R k M n m h).epi_f (h₁.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- When `P.snd` is nonempty and acyclic in degree `n` (and `n - 1`), `q_Xⁿ ∘ πⁿ` is an
isomorphism. -/
theorem isIso_singularCohomologyπ_comp_reducedπ_of_isZero [Nonempty P.snd] {n : ℕ}
    (hsub : IsZero (P.snd.reducedSingularCohomology R k M n))
    (hprev : ∀ m : ℕ, m + 1 = n → IsZero (P.snd.reducedSingularCohomology R k M m)) :
    IsIso (P.singularCohomologyπ R k M n ≫ P.fst.reducedSingularCohomologyπ R k M n) := by
  have : Epi (P.singularCohomologyπ R k M n ≫ P.fst.reducedSingularCohomologyπ R k M n) :=
    (P.reducedSingularCohomology_exact_space R k M n).epi_f (hsub.eq_of_tgt _ _)
  have : Mono (P.singularCohomologyπ R k M n ≫ P.fst.reducedSingularCohomologyπ R k M n) := by
    cases n with
    | zero => infer_instance
    | succ m =>
      exact (P.reducedSingularCohomology_exact_relative R k M m (m + 1) rfl).mono_g
        ((hprev m rfl).eq_of_src _ _)
  exact isIso_of_mono_of_epi _

/-- **Relative-to-reduced identification for a contractible subspace** in every degree `n : ℕ`. -/
instance isIso_singularCohomologyπ_comp_reducedπ_of_contractibleSpace
    [ContractibleSpace P.snd] (n : ℕ) :
    IsIso (P.singularCohomologyπ R k M n ≫ P.fst.reducedSingularCohomologyπ R k M n) :=
  P.isIso_singularCohomologyπ_comp_reducedπ_of_isZero R k M
    (isZero_reducedSingularCohomology_of_contractibleSpace R k M P.snd n)
    (fun m _ ↦ isZero_reducedSingularCohomology_of_contractibleSpace R k M P.snd m)

/-- In positive degrees `n + 1`, `P.singularCohomologyπ` is an isomorphism when `P.snd` is
contractible. -/
instance isIso_singularCohomologyπ_succ_of_contractibleSpace
    [ContractibleSpace P.snd] (n : ℕ) :
    IsIso (P.singularCohomologyπ R k M (n + 1)) := by
  have h := P.isIso_singularCohomologyπ_comp_reducedπ_of_contractibleSpace R k M (n + 1)
  have hid : P.singularCohomologyπ R k M (n + 1) ≫
      P.fst.reducedSingularCohomologyπ R k M (n + 1) =
      P.singularCohomologyπ R k M (n + 1) :=
    Category.comp_id (P.singularCohomologyπ R k M (n + 1))
  rwa [hid] at h
end TopPair

namespace TauCeti
variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)

/-- **Contractible subspace relative identification**: for any space `X : Type w` and any
contractible subspace `S : Set X`, `Hⁿ(X, S; R, M) ⟶ Hⁿ(X; R, M) ⟶ H̃ⁿ(X; R, M)` is an isomorphism
in every degree `n : ℕ`. -/
theorem isIso_ofSubset_singularCohomologyπ_comp_reducedSingularCohomologyπ
    {X : Type w} [TopologicalSpace X] (S : Set X) [ContractibleSpace S] (n : ℕ) :
    IsIso ((TopPair.ofSubset (X := TopCat.of X) S).singularCohomologyπ R k M n ≫
      (TopCat.of X).reducedSingularCohomologyπ R k M n) :=
  @TopPair.isIso_singularCohomologyπ_comp_reducedπ_of_contractibleSpace
    _ _ _ _ (TopPair.ofSubset (X := TopCat.of X) S) R k _ _ M
    (inferInstanceAs (ContractibleSpace S)) n

/-- **Basepoint relative identification of reduced singular cohomology**:
`Hⁿ(X, {x₀}; R, M) ≅ H̃ⁿ(X; R, M)` in every degree `n : ℕ` (including `n = 0`). -/
def reducedSingularCohomologyIsoOfSubsetSingleton
    {X : Type w} [TopologicalSpace X] (x₀ : X) (n : ℕ) :
    (TopPair.ofSubset ({x₀} : Set (TopCat.of X))).singularCohomology R k M n ≅
      (TopCat.of X).reducedSingularCohomology R k M n :=
  @asIso _ _ _ _ ((TopPair.ofSubset ({x₀} : Set (TopCat.of X))).singularCohomologyπ R k M n ≫
      (TopCat.of X).reducedSingularCohomologyπ R k M n)
    (isIso_ofSubset_singularCohomologyπ_comp_reducedSingularCohomologyπ R k M ({x₀} : Set X) n)

/-- Formula for `(TauCeti.reducedSingularCohomologyIsoOfSubsetSingleton).hom`. -/
theorem reducedSingularCohomologyIsoOfSubsetSingleton_hom
    {X : Type w} [TopologicalSpace X] (x₀ : X) (n : ℕ) :
    (reducedSingularCohomologyIsoOfSubsetSingleton R k M x₀ n).hom =
      (TopPair.ofSubset ({x₀} : Set (TopCat.of X))).singularCohomologyπ R k M n ≫
        (TopCat.of X).reducedSingularCohomologyπ R k M n := (rfl)

/-- **Pointed naturality of `TauCeti.reducedSingularCohomologyIsoOfSubsetSingleton`** along any
continuous map `f : C(X, Y)` carrying `x₀` to `y₀`. -/
@[reassoc] theorem reducedSingularCohomologyIsoOfSubsetSingleton_hom_naturality
    {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x₀ : X} {y₀ : Y} (hf : f x₀ = y₀) (n : ℕ) :
    TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (TopCat.ofHom f)
          (Set.mapsTo_singleton.2 (Set.mem_singleton_iff.2 hf))) n ≫
      (reducedSingularCohomologyIsoOfSubsetSingleton R k M x₀ n).hom =
    (reducedSingularCohomologyIsoOfSubsetSingleton R k M y₀ n).hom ≫
      TopCat.reducedSingularCohomologyMap (TopCat.ofHom f) n := by
  rw [reducedSingularCohomologyIsoOfSubsetSingleton_hom,
    reducedSingularCohomologyIsoOfSubsetSingleton_hom]
  have hπ := TopPair.singularCohomologyπ_naturality (R := R) (k := k) (M := M)
    (TopPair.ofSubsetMap (TopCat.ofHom f)
      (Set.mapsTo_singleton.2 (Set.mem_singleton_iff.2 hf))) n
  rw [TopPair.ofSubsetMap_fst] at hπ
  have hq := TopCat.reducedSingularCohomologyπ_naturality (R := R) (k := k) (M := M)
    (TopCat.ofHom f) n
  exact (Category.assoc _ _ ((TopCat.of X).reducedSingularCohomologyπ R k M n)).symm.trans
    (((hπ.symm =≫ ((TopCat.of X).reducedSingularCohomologyπ R k M n)).trans
      (Category.assoc _ _ _)).trans
      ((((TopPair.ofSubset ({y₀} : Set (TopCat.of Y))).singularCohomologyπ R k M n) ≫= hq).trans
        (Category.assoc _ _ _).symm))

/-! ### 4. Integral sphere witnesses in degrees `0` and `1` -/

/-- Over `ℤ`, `S⁰` has nontrivial reduced zeroth singular cohomology `H̃⁰(S⁰; ℤ) ≅ ℤ`. -/
theorem nontrivial_reducedSingularCohomology_sphere_zero_zero_int :
    Nontrivial ((TopCat.sphere.{0} 0).reducedSingularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 0) := by
  let p : Metric.sphere (0 : EuclideanSpace ℝ (ULift.{0} (Fin 1))) 1 :=
    ⟨EuclideanSpace.single (ULift.up 0) 1, by simp⟩
  let x₀ : TopCat.diskBoundary.{0} 1 := (diskBoundaryHomeomorph.{0} 1).symm p
  let x₁ : TopCat.diskBoundary.{0} 1 := (diskBoundaryHomeomorph.{0} 1).symm (-p)
  have hx : @ZerothHomotopy.mk (TopCat.sphere.{0} 0) _ x₁ ≠
      @ZerothHomotopy.mk (TopCat.sphere.{0} 0) _ x₀ := fun h ↦ by
    have hdb : ZerothHomotopy.mk x₁ = ZerothHomotopy.mk x₀ := h
    have h' := congrArg (diskBoundaryHomeomorph.{0} 1).zerothHomotopyCongr hdb
    rw [Homeomorph.zerothHomotopyCongr_mk, Homeomorph.zerothHomotopyCongr_mk,
      Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply] at h'
    exact zerothHomotopy_mk_neg_ne (finrank_euclideanSpace_ulift_fin 1) p h'
  let e := reducedSingularCohomology₀Equiv (X := TopCat.sphere.{0} 0)
    (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) x₀
  refine ⟨e.symm 0, e.symm (fun _ ↦ 𝟙 (ModuleCat.of ℤ ℤ)), fun h ↦ ?_⟩
  have h' := congrFun (e.symm.injective h) ⟨@ZerothHomotopy.mk (TopCat.sphere.{0} 0) _ x₁, hx⟩
  exact zero_ne_one (α := ℤ) (ConcreteCategory.congr_hom h' (1 : ℤ))

/-- Over `ℤ`, `S⁰` has vanishing reduced first singular cohomology `H̃¹(S⁰; ℤ) = 0`. -/
theorem isZero_reducedSingularCohomology_sphere_zero_one_int :
    IsZero ((TopCat.sphere.{0} 0).reducedSingularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 1) :=
  isZero_singularCohomology_topCatSphere_of_ne ℤ (ModuleCat.of ℤ ℤ) 0 0 (by omega)

/-- Over `ℤ`, `S¹` has vanishing reduced zeroth singular cohomology `H̃⁰(S¹; ℤ) = 0`. -/
theorem isZero_reducedSingularCohomology_sphere_one_zero_int :
    IsZero ((TopCat.sphere.{0} 1).reducedSingularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 0) :=
  isZero_reducedSingularCohomology_zero (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
    (TopCat.sphere.{0} 1)

/-- Over `ℤ`, `S¹` has nontrivial reduced first singular cohomology `H̃¹(S¹; ℤ) ≅ ℤ`. -/
theorem nontrivial_reducedSingularCohomology_sphere_one_one_int :
    Nontrivial ((TopCat.sphere.{0} 1).reducedSingularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 1) :=
  let e := singularCohomologyTopCatSphereEquiv ℤ (ModuleCat.of ℤ ℤ) 0
  ⟨e.symm (0 : ℤ), e.symm (1 : ℤ), fun h ↦ zero_ne_one (α := ℤ) (e.symm.injective h)⟩
end TauCeti
