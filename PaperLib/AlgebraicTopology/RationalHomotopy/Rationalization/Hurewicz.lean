module

public import Mathlib.Algebra.Category.ModuleCat.Descent
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients

public import Mathlib.RingTheory.Flat.Localization
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Naturality

/-!
# Flat Base Change on Singular Homology and Rationalized Hurewicz Maps

This module develops scalar extension of singular homology along
$\mathbb{Z} \hookrightarrow \mathbb{Q}$ and the resulting rationalized Hurewicz $\mathbb{Q}$-linear
maps and isomorphisms in all positive degrees, including degree one via the abelianized fundamental
group.

## Main declarations
- `ModuleCat.ofAddMonoidHomInt`, `ModuleCat.ofAddEquivInt`: promotion of additive homomorphisms and
  equivalences into objects of $\mathsf{Mod}_{\mathbb{Z}}$ to $\mathbb{Z}$-linear maps and
  equivalences.
- `TopCat.ratSingularHomologyNatIso`, `TopCat.ratTensorSingularHomologyEquiv`,
  `TopCat.ratTensorSingularHomologyEquiv_naturality`: natural flat scalar-extension isomorphism and
  $\mathbb{Q}$-linear equivalence
  $(\mathbb{Q} \otimes_{\mathbb{Z}} H_n(X; \mathbb{Z})) \simeq_{\mathbb{Q}} H_n(X; \mathbb{Q})$.
- `HomotopyGroup.hurewiczAbIntHom`, `HomotopyGroup.rationalHurewiczAbHom`,
  `HomotopyGroup.rationalHurewiczHom`, `HomotopyGroup.rationalHurewiczEquiv`: rationalized
  Hurewicz $\mathbb{Q}$-linear maps and the $\mathbb{Q}$-linear isomorphism
  $(\mathbb{Q} \otimes_{\mathbb{Z}} \pi_{n+2}(X, x)) \simeq_{\mathbb{Q}} H_{n+2}(X; \mathbb{Q})$
  for $(n + 1)$-connected spaces.
- `TauCeti.HurewiczOne.h₁SingularHomologyAddEquiv`,
  `TauCeti.HurewiczOne.hurewiczSingularHomologyOneAddEquiv`,
  `TauCeti.HurewiczOne.rationalHurewiczOneHom`, `TauCeti.HurewiczOne.rationalHurewiczOneEquiv`:
  degree-one rationalized Hurewicz $\mathbb{Q}$-linear map
  $(\mathbb{Q} \otimes_{\mathbb{Z}} \pi_1(X, x)^{\mathrm{ab}}) \to_{\mathbb{Q}} H_1(X; \mathbb{Q})$
  and its $\mathbb{Q}$-linear equivalence for path-connected spaces.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology
open scoped TensorProduct ChangeOfRings

/-! ### Flat Base Change on Singular Homology and Rationalized Hurewicz Maps -/

namespace ModuleCat

/-- Promotes an additive homomorphism from an additive commutative group $A$ into an object $M$ of
$\mathsf{Mod}_{\mathbb{Z}}$ to a $\mathbb{Z}$-linear map with respect to `M.isModule`. -/
def ofAddMonoidHomInt {A : Type*} [AddCommGroup A] (M : ModuleCat.{0} ℤ)
    (f : A →+ M) : A →ₗ[ℤ] M where
  toFun := f
  map_add' := f.map_add
  map_smul' r a := (map_zsmul f r a).trans (int_smul_eq_zsmul M.isModule r (f a)).symm

/-- Evaluation of `M.ofAddMonoidHomInt f` agrees with `f`. -/
@[simp, grind =]
lemma ofAddMonoidHomInt_apply {A : Type*} [AddCommGroup A] (M : ModuleCat.{0} ℤ)
    (f : A →+ M) (a : A) :
    M.ofAddMonoidHomInt f a = f a :=
  rfl

/-- Promotes an additive equivalence from an additive commutative group $A$ onto an object $M$ of
$\mathsf{Mod}_{\mathbb{Z}}$ to a $\mathbb{Z}$-linear equivalence with respect to `M.isModule`. -/
def ofAddEquivInt {A : Type*} [AddCommGroup A] (M : ModuleCat.{0} ℤ)
    (e : A ≃+ M) : A ≃ₗ[ℤ] M :=
  LinearEquiv.ofLinearMap
    (M.ofAddMonoidHomInt e.toAddMonoidHom)
    { toFun := e.symm
      map_add' := e.symm.map_add
      map_smul' := fun r m ↦ (congrArg e.symm (int_smul_eq_zsmul M.isModule r m)).trans
        (map_zsmul e.symm r m) }
    (LinearMap.ext e.apply_symm_apply)
    (LinearMap.ext e.symm_apply_apply)

/-- Evaluation of `M.ofAddEquivInt e` agrees with `e`. -/
@[simp, grind =]
lemma ofAddEquivInt_apply {A : Type*} [AddCommGroup A] (M : ModuleCat.{0} ℤ)
    (e : A ≃+ M) (a : A) :
    M.ofAddEquivInt e a = e a :=
  rfl

/-- The underlying `ℤ`-linear map of `M.ofAddEquivInt e` is `M.ofAddMonoidHomInt e.toAddMonoidHom`.
-/
@[simp]
lemma ofAddEquivInt_toLinearMap {A : Type*} [AddCommGroup A] (M : ModuleCat.{0} ℤ)
    (e : A ≃+ M) :
    (M.ofAddEquivInt e).toLinearMap = M.ofAddMonoidHomInt e.toAddMonoidHom :=
  rfl

end ModuleCat

namespace TopCat

/-- Natural isomorphism between the scalar extension of integral singular homology along
$\mathbb{Z} \hookrightarrow \mathbb{Q}$ and rational singular homology:
$\mathbb{Q} \otimes_{\mathbb{Z}} H_n(-; \mathbb{Z}) \cong H_n(-; \mathbb{Q})$ as functors
$\mathsf{Top} \to \mathsf{Mod}_{\mathbb{Q}}$. -/
def ratSingularHomologyNatIso (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ) ⋙
      ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℤ ℚ)) ≅
    (singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ) := by
  let E := ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℤ ℚ)
  have hflat : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    (RingHom.flat_algebraMap_iff.mpr hflat)
  have : E.PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels E
  let i₁ := E.singularHomologyFunctorObjCompIso (ModuleCat.of ℤ ℤ) n
  let i₂ : E.obj (ModuleCat.of ℤ ℤ) ≅ ModuleCat.of ℚ ℚ :=
    ModuleCat.extendScalarsAlgebraMapIso (ModuleCat.of ℤ ℤ) ≪≫
      (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ).toModuleIso
  exact i₁ ≪≫ (singularHomologyFunctor (ModuleCat.{0} ℚ) n).mapIso i₂

/-- Rational universal coefficient isomorphism on singular homology: for every space $X$ and degree
$n \in \mathbb{N}$, scalar extension along $\mathbb{Z} \hookrightarrow \mathbb{Q}$ induces a
canonical $\mathbb{Q}$-linear isomorphism
$\mathbb{Q} \otimes_{\mathbb{Z}} H_n(X; \mathbb{Z}) \simeq_{\mathbb{Q}} H_n(X; \mathbb{Q})$. -/
def ratTensorSingularHomologyEquiv (X : TopCat.{0}) (n : ℕ) :
    (ℚ ⊗[ℤ] (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj X)) ≃ₗ[ℚ]
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj X) :=
  ((ModuleCat.extendScalarsAlgebraMapIso
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj X)).symm ≪≫
    (ratSingularHomologyNatIso n).app X).toLinearEquiv

/-- Definitional expansion of `TopCat.ratTensorSingularHomologyEquiv`. -/
lemma ratTensorSingularHomologyEquiv_def (X : TopCat.{0}) (n : ℕ) :
    ratTensorSingularHomologyEquiv X n =
      ((ModuleCat.extendScalarsAlgebraMapIso
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj X)).symm ≪≫
        (ratSingularHomologyNatIso n).app X).toLinearEquiv :=
  rfl

/-- Naturality of the rational scalar-extension equivalence
$\mathbb{Q} \otimes_{\mathbb{Z}} H_n(X; \mathbb{Z}) \simeq_{\mathbb{Q}} H_n(X; \mathbb{Q})$ with
respect to continuous maps $f : X \longrightarrow Y$. -/
theorem ratTensorSingularHomologyEquiv_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (z : ℚ ⊗[ℤ] (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj X)) :
    (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).map f).hom
        (ratTensorSingularHomologyEquiv X n z) =
      ratTensorSingularHomologyEquiv Y n
        (LinearMap.baseChange ℚ
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
            (ModuleCat.of ℤ ℤ)).map f).hom z) := by
  let E := ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℤ ℚ)
  let HX := ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj X
  let HY := ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj Y
  let φ := ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map f
  have hnat := (ratSingularHomologyNatIso n).hom.naturality f
  have hcomm : (ModuleCat.extendScalarsAlgebraMapIso (S := ℚ) HX).inv ≫ E.map φ =
      ModuleCat.ofHom (LinearMap.baseChange ℚ φ.hom) ≫
        (ModuleCat.extendScalarsAlgebraMapIso (S := ℚ) HY).inv := by
    refine ModuleCat.hom_ext (LinearMap.ext fun w ↦ ?_)
    induction w using TensorProduct.inductionOn with
    | tmul q m =>
      change (E.map φ).hom ((ModuleCat.extendScalarsAlgebraMapIso (S := ℚ) HX).inv (q ⊗ₜ[ℤ] m)) =
        (ModuleCat.extendScalarsAlgebraMapIso (S := ℚ) HY).inv (q ⊗ₜ[ℤ] φ.hom m)
      rw [ModuleCat.extendScalarsAlgebraMapIso_inv_tmul,
        ModuleCat.extendScalarsAlgebraMapIso_inv_tmul]
      exact ModuleCat.ExtendScalars.map_tmul (algebraMap ℤ ℚ) φ q m
    | add x y hx hy =>
      rw [map_add, hx, hy, map_add]
  have hcomp := calc
    (ModuleCat.extendScalarsAlgebraMapIso (S := ℚ) HX).inv ≫
        (ratSingularHomologyNatIso n).hom.app X ≫
        ((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).map f
      = (ModuleCat.extendScalarsAlgebraMapIso (S := ℚ) HX).inv ≫ E.map φ ≫
          (ratSingularHomologyNatIso n).hom.app Y := by
        rw [← hnat]
        rfl
    _ = ModuleCat.ofHom (LinearMap.baseChange ℚ φ.hom) ≫
          (ModuleCat.extendScalarsAlgebraMapIso (S := ℚ) HY).inv ≫
          (ratSingularHomologyNatIso n).hom.app Y := by
        rw [← Category.assoc, hcomm, Category.assoc]
  exact congrArg (fun g ↦ g.hom z) hcomp

end TopCat

namespace HomotopyGroup

/-- The abelianized integral Hurewicz homomorphism
$\pi_{n+1}(X, x)^{\mathrm{ab}} \to H_{n+1}(X; \mathbb{Z})$ in all positive degrees $n + 1 \ge 1$,
induced from `HomotopyGroup.hurewiczIntHom` by the universal property of abelianization. -/
def hurewiczAbIntHom (X : Type) [TopologicalSpace X] (x : X) (n : ℕ) :
    Additive (Group.Abelianization (HomotopyGroup (Fin (n + 1)) X x)) →+
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of X)) :=
  MonoidHom.toAdditiveLeft (Group.Abelianization.lift {
    toFun := fun a ↦ Multiplicative.ofAdd (hurewiczIntHom X x n (Additive.ofMul a))
    map_one' := by simp
    map_mul' := fun a b ↦ by
      change Multiplicative.ofAdd (hurewiczIntHom X x n (Additive.ofMul a + Additive.ofMul b)) = _
      rw [map_add, ofAdd_add]
  })

/-- Evaluation of `hurewiczAbIntHom` on an abelianized homotopy class agrees with `hurewiczIntHom`.
-/
@[simp, grind =]
lemma hurewiczAbIntHom_ofMul_of (X : Type) [TopologicalSpace X] (x : X) (n : ℕ)
    (a : HomotopyGroup (Fin (n + 1)) X x) :
    hurewiczAbIntHom X x n (Additive.ofMul (Group.Abelianization.of a)) =
      hurewiczIntHom X x n (Additive.ofMul a) :=
  rfl

/-- The rationalized Hurewicz $\mathbb{Q}$-linear map across all positive degrees $n + 1 \ge 1$:
$h_{n+1}^{\mathbb{Q}, \mathrm{ab}} : \mathbb{Q} \otimes_{\mathbb{Z}}
\pi_{n+1}(X, x)^{\mathrm{ab}} \to_{\mathbb{Q}} H_{n+1}(X; \mathbb{Q})$. -/
def rationalHurewiczAbHom (X : Type) [TopologicalSpace X] (x : X) (n : ℕ) :
    (ℚ ⊗[ℤ] Additive (Group.Abelianization (HomotopyGroup (Fin (n + 1)) X x))) →ₗ[ℚ]
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) (n + 1)).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of X)) :=
  (TopCat.ratTensorSingularHomologyEquiv (TopCat.of X) (n + 1)).toLinearMap ∘ₗ
    LinearMap.baseChange ℚ
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of X)).ofAddMonoidHomInt (hurewiczAbIntHom X x n))

/-- Definitional expansion of `HomotopyGroup.rationalHurewiczAbHom`. -/
lemma rationalHurewiczAbHom_def (X : Type) [TopologicalSpace X] (x : X) (n : ℕ) :
    rationalHurewiczAbHom X x n =
      (TopCat.ratTensorSingularHomologyEquiv (TopCat.of X) (n + 1)).toLinearMap ∘ₗ
        LinearMap.baseChange ℚ
          ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj (ModuleCat.of ℤ ℤ)).obj
            (TopCat.of X)).ofAddMonoidHomInt (hurewiczAbIntHom X x n)) :=
  rfl

/-- Evaluation of `rationalHurewiczAbHom` on a pure tensor `q ⊗ₜ[ℤ] a`. -/
@[simp, grind =]
lemma rationalHurewiczAbHom_tmul (X : Type) [TopologicalSpace X] (x : X) (n : ℕ) (q : ℚ)
    (a : Additive (Group.Abelianization (HomotopyGroup (Fin (n + 1)) X x))) :
    rationalHurewiczAbHom X x n (q ⊗ₜ[ℤ] a) =
      TopCat.ratTensorSingularHomologyEquiv (TopCat.of X) (n + 1)
        (q ⊗ₜ[ℤ] hurewiczAbIntHom X x n a) := by
  rw [rationalHurewiczAbHom_def, LinearMap.comp_apply, LinearMap.baseChange_tmul,
    ModuleCat.ofAddMonoidHomInt_apply, LinearEquiv.coe_toLinearMap]

/-- Naturality of the unified rationalized Hurewicz $\mathbb{Q}$-linear map
$\mathbb{Q} \otimes_{\mathbb{Z}} \pi_{n+1}(X, x)^{\mathrm{ab}} \to_{\mathbb{Q}}
H_{n+1}(X; \mathbb{Q})$ under based continuous maps $f : (X, x) \to (Y, y)$. -/
theorem rationalHurewiczAbHom_naturality {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (f : C(X, Y)) (hf : f x = y) (n : ℕ) (q : ℚ)
    (a : HomotopyGroup (Fin (n + 1)) X x) :
    (((singularHomologyFunctor (ModuleCat.{0} ℚ) (n + 1)).obj (ModuleCat.of ℚ ℚ)).map
        (TopCat.ofHom f)).hom
        (rationalHurewiczAbHom X x n (q ⊗ₜ[ℤ] Additive.ofMul (Group.Abelianization.of a))) =
      rationalHurewiczAbHom Y y n
        (q ⊗ₜ[ℤ] Additive.ofMul (Group.Abelianization.of (HomotopyGroup.map f hf a))) := by
  rw [rationalHurewiczAbHom_tmul, hurewiczAbIntHom_ofMul_of,
    TopCat.ratTensorSingularHomologyEquiv_naturality, LinearMap.baseChange_tmul,
    ← hurewiczIntHom_map f hf a, ← hurewiczAbIntHom_ofMul_of, rationalHurewiczAbHom_tmul]

/-- The rationalized Hurewicz $\mathbb{Q}$-linear map in degrees $\ge 2$:
$h_{n+2}^{\mathbb{Q}} : \mathbb{Q} \otimes_{\mathbb{Z}} \pi_{n+2}(X, x) \to_{\mathbb{Q}}
H_{n+2}(X; \mathbb{Q})$, obtained by composing the rationalization of the integral Hurewicz
homomorphism with flat scalar extension on singular homology. -/
def rationalHurewiczHom (X : Type) [TopologicalSpace X] (x : X) (n : ℕ) :
    (ℚ ⊗[ℤ] Additive (HomotopyGroup (Fin (n + 2)) X x)) →ₗ[ℚ]
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) (n + 2)).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of X)) :=
  (TopCat.ratTensorSingularHomologyEquiv (TopCat.of X) (n + 2)).toLinearMap ∘ₗ
    LinearMap.baseChange ℚ
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of X)).ofAddMonoidHomInt (hurewiczIntHom X x (n + 1)))

/-- Definitional expansion of `HomotopyGroup.rationalHurewiczHom`. -/
lemma rationalHurewiczHom_def (X : Type) [TopologicalSpace X] (x : X) (n : ℕ) :
    rationalHurewiczHom X x n =
      (TopCat.ratTensorSingularHomologyEquiv (TopCat.of X) (n + 2)).toLinearMap ∘ₗ
        LinearMap.baseChange ℚ
          ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj (ModuleCat.of ℤ ℤ)).obj
            (TopCat.of X)).ofAddMonoidHomInt (hurewiczIntHom X x (n + 1))) :=
  rfl

/-- Evaluation of `rationalHurewiczHom` on a pure tensor `q ⊗ₜ[ℤ] a`. -/
@[simp, grind =]
lemma rationalHurewiczHom_tmul (X : Type) [TopologicalSpace X] (x : X) (n : ℕ) (q : ℚ)
    (a : Additive (HomotopyGroup (Fin (n + 2)) X x)) :
    rationalHurewiczHom X x n (q ⊗ₜ[ℤ] a) =
      TopCat.ratTensorSingularHomologyEquiv (TopCat.of X) (n + 2)
        (q ⊗ₜ[ℤ] hurewiczIntHom X x (n + 1) a) := by
  rw [rationalHurewiczHom_def, LinearMap.comp_apply, LinearMap.baseChange_tmul,
    ModuleCat.ofAddMonoidHomInt_apply, LinearEquiv.coe_toLinearMap]

/-- Naturality of the rationalized Hurewicz $\mathbb{Q}$-linear map under based continuous maps
$f : (X, x) \to (Y, y)$. -/
theorem rationalHurewiczHom_naturality {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (f : C(X, Y)) (hf : f x = y) (n : ℕ) (q : ℚ)
    (a : HomotopyGroup (Fin (n + 2)) X x) :
    (((singularHomologyFunctor (ModuleCat.{0} ℚ) (n + 2)).obj (ModuleCat.of ℚ ℚ)).map
        (TopCat.ofHom f)).hom (rationalHurewiczHom X x n (q ⊗ₜ[ℤ] Additive.ofMul a)) =
      rationalHurewiczHom Y y n (q ⊗ₜ[ℤ] Additive.ofMul (HomotopyGroup.map f hf a)) := by
  rw [rationalHurewiczHom_tmul, TopCat.ratTensorSingularHomologyEquiv_naturality,
    LinearMap.baseChange_tmul, ← hurewiczIntHom_map f hf a, rationalHurewiczHom_tmul]

/-- Rational Hurewicz isomorphism in degrees $\ge 2$: if $X$ is $(n + 1)$-connected at $x$
(meaning $\pi_k(X, x)$ is trivial for all $k < n + 2$), then the rationalized Hurewicz map is a
$\mathbb{Q}$-linear isomorphism
$\mathbb{Q} \otimes_{\mathbb{Z}} \pi_{n+2}(X, x) \simeq_{\mathbb{Q}} H_{n+2}(X; \mathbb{Q})$. -/
def rationalHurewiczEquiv {X : Type} [TopologicalSpace X] {x : X} {n : ℕ}
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x)) :
    (ℚ ⊗[ℤ] Additive (HomotopyGroup (Fin (n + 2)) X x)) ≃ₗ[ℚ]
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) (n + 2)).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of X)) :=
  LinearEquiv.baseChange ℤ ℚ _ _
    ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X)).ofAddEquivInt (hurewiczAddEquiv hX)) ≪≫ₗ
    TopCat.ratTensorSingularHomologyEquiv (TopCat.of X) (n + 2)

/-- Definitional expansion of `HomotopyGroup.rationalHurewiczEquiv`. -/
lemma rationalHurewiczEquiv_def {X : Type} [TopologicalSpace X] {x : X} {n : ℕ}
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x)) :
    rationalHurewiczEquiv hX =
      LinearEquiv.baseChange ℤ ℚ _ _
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj (ModuleCat.of ℤ ℤ)).obj
          (TopCat.of X)).ofAddEquivInt (hurewiczAddEquiv hX)) ≪≫ₗ
        TopCat.ratTensorSingularHomologyEquiv (TopCat.of X) (n + 2) :=
  rfl

/-- The underlying `ℚ`-linear map of `HomotopyGroup.rationalHurewiczEquiv` agrees with
`HomotopyGroup.rationalHurewiczHom`. -/
lemma rationalHurewiczEquiv_toLinearMap {X : Type} [TopologicalSpace X] {x : X} {n : ℕ}
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x)) :
    (rationalHurewiczEquiv hX).toLinearMap = rationalHurewiczHom X x n := by
  refine LinearMap.ext fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul q a =>
    rw [rationalHurewiczEquiv_def, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      LinearEquiv.baseChange_tmul, ModuleCat.ofAddEquivInt_apply, hurewiczAddEquiv_apply,
      hurewiczHom_apply, rationalHurewiczHom_tmul, hurewiczIntHom_apply]
  | add u v hu hv => rw [map_add, map_add, hu, hv]

/-- Evaluation of `rationalHurewiczEquiv hX` agrees with `rationalHurewiczHom X x n`. -/
@[simp, grind =]
lemma rationalHurewiczEquiv_apply {X : Type} [TopologicalSpace X] {x : X} {n : ℕ}
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x))
    (z : ℚ ⊗[ℤ] Additive (HomotopyGroup (Fin (n + 2)) X x)) :
    rationalHurewiczEquiv hX z = rationalHurewiczHom X x n z := by
  rw [← LinearEquiv.coe_toLinearMap, rationalHurewiczEquiv_toLinearMap]

end HomotopyGroup

namespace TauCeti.HurewiczOne

/-- Additive isomorphism between `TauCeti.HurewiczOne.H₁ ℤ X` and degree-one singular homology
$H_1(X; \mathbb{Z})$ written via `singularHomologyFunctor`. -/
def h₁SingularHomologyAddEquiv (X : TopCat.{0}) :
    H₁ ℤ X ≃+ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj X) :=
  H₁AddEquivHomology ℤ X

/-- Definitional expansion of `TauCeti.HurewiczOne.h₁SingularHomologyAddEquiv`. -/
lemma h₁SingularHomologyAddEquiv_def (X : TopCat.{0}) :
    h₁SingularHomologyAddEquiv X = H₁AddEquivHomology ℤ X :=
  rfl

/-- Evaluation of `h₁SingularHomologyAddEquiv X` agrees with `H₁AddEquivHomology ℤ X`. -/
@[grind =]
lemma h₁SingularHomologyAddEquiv_apply (X : TopCat.{0}) (c : H₁ ℤ X) :
    h₁SingularHomologyAddEquiv X c = H₁AddEquivHomology ℤ X c :=
  rfl

/-- Degree-one integral Hurewicz additive equivalence
$\pi_1(X, x)^{\mathrm{ab}} \simeq_+ H_1(X; \mathbb{Z})$ for path-connected spaces $X$, targeting
`singularHomologyFunctor`. -/
def hurewiczSingularHomologyOneAddEquiv (X : Type) [TopologicalSpace X]
    [PathConnectedSpace X] (x : X) :
    Additive (Group.Abelianization (FundamentalGroup X x)) ≃+
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of X)) :=
  (hurewiczAddEquiv (X := TopCat.of X) x (RingEquiv.refl ℤ)).trans
    (h₁SingularHomologyAddEquiv (TopCat.of X))

/-- Definitional expansion of `TauCeti.HurewiczOne.hurewiczSingularHomologyOneAddEquiv`. -/
lemma hurewiczSingularHomologyOneAddEquiv_def (X : Type) [TopologicalSpace X]
    [PathConnectedSpace X] (x : X) :
    hurewiczSingularHomologyOneAddEquiv X x =
      (hurewiczAddEquiv (X := TopCat.of X) x (RingEquiv.refl ℤ)).trans
        (h₁SingularHomologyAddEquiv (TopCat.of X)) :=
  rfl

/-- Evaluation of `hurewiczSingularHomologyOneAddEquiv X x` on an abelianized loop class. -/
@[simp, grind =]
lemma hurewiczSingularHomologyOneAddEquiv_apply (X : Type) [TopologicalSpace X]
    [PathConnectedSpace X] (x : X) (a : Additive (Group.Abelianization (FundamentalGroup X x))) :
    hurewiczSingularHomologyOneAddEquiv X x a =
      h₁SingularHomologyAddEquiv (TopCat.of X) (hurewiczAb ℤ (X := TopCat.of X) x a) := by
  rw [hurewiczSingularHomologyOneAddEquiv_def, AddEquiv.trans_apply, hurewiczAddEquiv_apply]

/-- The degree-one rationalized Hurewicz $\mathbb{Q}$-linear map
$h_1^{\mathbb{Q}} : \mathbb{Q} \otimes_{\mathbb{Z}} \pi_1(X, x)^{\mathrm{ab}} \to_{\mathbb{Q}}
H_1(X; \mathbb{Q})$, defined unconditionally on the abelianized fundamental group without assuming
path-connectedness of $X$. -/
def rationalHurewiczOneHom (X : Type) [TopologicalSpace X] (x : X) :
    (ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup X x))) →ₗ[ℚ]
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of X)) :=
  (TopCat.ratTensorSingularHomologyEquiv (TopCat.of X) 1).toLinearMap ∘ₗ
    LinearMap.baseChange ℚ
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of X)).ofAddMonoidHomInt
        ((h₁SingularHomologyAddEquiv (TopCat.of X)).toAddMonoidHom.comp
          (hurewiczAb ℤ (X := TopCat.of X) x)))

/-- Definitional expansion of `TauCeti.HurewiczOne.rationalHurewiczOneHom`. -/
lemma rationalHurewiczOneHom_def (X : Type) [TopologicalSpace X] (x : X) :
    rationalHurewiczOneHom X x =
      (TopCat.ratTensorSingularHomologyEquiv (TopCat.of X) 1).toLinearMap ∘ₗ
        LinearMap.baseChange ℚ
          ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
            (TopCat.of X)).ofAddMonoidHomInt
            ((h₁SingularHomologyAddEquiv (TopCat.of X)).toAddMonoidHom.comp
              (hurewiczAb ℤ (X := TopCat.of X) x))) :=
  rfl

/-- Evaluation of `rationalHurewiczOneHom X x` on a pure tensor `q ⊗ₜ[ℤ] a`. -/
@[simp, grind =]
lemma rationalHurewiczOneHom_tmul (X : Type) [TopologicalSpace X] (x : X) (q : ℚ)
    (a : Additive (Group.Abelianization (FundamentalGroup X x))) :
    rationalHurewiczOneHom X x (q ⊗ₜ[ℤ] a) =
      TopCat.ratTensorSingularHomologyEquiv (TopCat.of X) 1
        (q ⊗ₜ[ℤ] h₁SingularHomologyAddEquiv (TopCat.of X)
          (hurewiczAb ℤ (X := TopCat.of X) x a)) := by
  rw [rationalHurewiczOneHom_def, LinearMap.comp_apply, LinearMap.baseChange_tmul,
    ModuleCat.ofAddMonoidHomInt_apply, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    LinearEquiv.coe_toLinearMap]

/-- Naturality of the degree-one rationalized Hurewicz $\mathbb{Q}$-linear map under based
continuous maps $f : (X, x) \to (Y, y)$. -/
theorem rationalHurewiczOneHom_naturality {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (f : C(X, Y)) (hf : f x = y) (q : ℚ)
    (a : Additive (Group.Abelianization (FundamentalGroup X x))) :
    (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)).map
        (TopCat.ofHom f)).hom (rationalHurewiczOneHom X x (q ⊗ₜ[ℤ] a)) =
      rationalHurewiczOneHom Y y
        (q ⊗ₜ[ℤ] Additive.ofMul (Group.Abelianization.map (FundamentalGroup.mapOfEq f hf) a.toMul))
          := by
  subst hf
  rw [FundamentalGroup.mapOfEq_rfl, rationalHurewiczOneHom_tmul,
    TopCat.ratTensorSingularHomologyEquiv_naturality, LinearMap.baseChange_tmul,
    rationalHurewiczOneHom_tmul]
  congr 2
  exact homologyMap_H₁AddEquivHomology_hurewiczAb (X := TopCat.of X) (Y := TopCat.of Y)
    (TopCat.ofHom f) a

/-- Degree-one rational Hurewicz isomorphism: for a path-connected space $X$ and basepoint $x \in
X$, the degree-one rationalized Hurewicz map is a $\mathbb{Q}$-linear isomorphism
$\mathbb{Q} \otimes_{\mathbb{Z}} \pi_1(X, x)^{\mathrm{ab}} \simeq_{\mathbb{Q}}
H_1(X; \mathbb{Q})$. -/
def rationalHurewiczOneEquiv (X : Type) [TopologicalSpace X] [PathConnectedSpace X] (x : X) :
    (ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup X x))) ≃ₗ[ℚ]
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of X)) :=
  LinearEquiv.baseChange ℤ ℚ _ _
    ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X)).ofAddEquivInt (hurewiczSingularHomologyOneAddEquiv X x)) ≪≫ₗ
    TopCat.ratTensorSingularHomologyEquiv (TopCat.of X) 1

/-- Definitional expansion of `TauCeti.HurewiczOne.rationalHurewiczOneEquiv`. -/
lemma rationalHurewiczOneEquiv_def (X : Type) [TopologicalSpace X] [PathConnectedSpace X] (x : X) :
    rationalHurewiczOneEquiv X x =
      LinearEquiv.baseChange ℤ ℚ _ _
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
          (TopCat.of X)).ofAddEquivInt (hurewiczSingularHomologyOneAddEquiv X x)) ≪≫ₗ
        TopCat.ratTensorSingularHomologyEquiv (TopCat.of X) 1 :=
  rfl

/-- The underlying `ℚ`-linear map of `TauCeti.HurewiczOne.rationalHurewiczOneEquiv` agrees with
`TauCeti.HurewiczOne.rationalHurewiczOneHom`. -/
lemma rationalHurewiczOneEquiv_toLinearMap (X : Type) [TopologicalSpace X] [PathConnectedSpace X]
    (x : X) :
    (rationalHurewiczOneEquiv X x).toLinearMap = rationalHurewiczOneHom X x := by
  refine LinearMap.ext fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul q a =>
    rw [rationalHurewiczOneEquiv_def, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      LinearEquiv.baseChange_tmul, ModuleCat.ofAddEquivInt_apply,
      hurewiczSingularHomologyOneAddEquiv_apply, rationalHurewiczOneHom_tmul]
  | add u v hu hv => rw [map_add, map_add, hu, hv]

/-- Evaluation of `rationalHurewiczOneEquiv X x` agrees with `rationalHurewiczOneHom X x`. -/
@[simp, grind =]
lemma rationalHurewiczOneEquiv_apply (X : Type) [TopologicalSpace X] [PathConnectedSpace X]
    (x : X) (z : ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup X x))) :
    rationalHurewiczOneEquiv X x z = rationalHurewiczOneHom X x z := by
  rw [← LinearEquiv.coe_toLinearMap, rationalHurewiczOneEquiv_toLinearMap]

end TauCeti.HurewiczOne
