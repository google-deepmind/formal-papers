module

public import PaperLib.AlgebraicGeometry.Curves.FiniteMorphism
public import PaperLib.AlgebraicGeometry.RationalPoint.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.FieldTheory.Galois.Basic
public import TauCeti.AlgebraicGeometry.Curves.HomOfAlgHom

import PaperLib.AlgebraicGeometry.Variety.GeometricallyIntegral
import PaperLib.FieldTheory.Galois.MorseStability
import Mathlib.Basic.Countable.Defs
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.AntiEquivalence

/-!
# Galois Covers of Regular Proper Curves, Stability Domination, and Countable Representatives

A dominant morphism $f \colon X \to Y$ in `RegularProperCurveCat K` is a *Galois cover*
(`Hom.IsGaloisCover f`) if the induced function-field extension $K(X) / f^* K(Y)$ is Galois. By
the stability of fields theorem of Fried and Jarden (*Field Arithmetic*, 3rd ed., Springer, 2008,
Theorem 18.9.3), over any field $K$ of characteristic zero, every geometrically integral regular
proper curve $C$ over $K$ is dominated by a geometrically integral regular proper curve $C'$ over
$K$ that admits a Galois cover $\pi \colon C' \to \mathbb{P}^1_K$. Furthermore, when $K$ is
countable, the isomorphism classes of Galois covers $\pi \colon C \to \mathbb{P}^1_K$ with $C$
geometrically integral admit a countable sequence of representatives indexed by $\mathbb{N}$.

## Main declarations

- `TauCeti.AlgebraicGeometry.RegularProperCurveCat.isoOfFunctionFieldAlgEquiv`,
  `TauCeti.AlgebraicGeometry.RegularProperCurveCat.functionFieldAlgEquivOfIso`,
  `TauCeti.AlgebraicGeometry.RegularProperCurveCat`
  `.nonempty_iso_iff_nonempty_functionField_algEquiv`: contravariant equivalence between curve
  isomorphisms in `RegularProperCurveCat k` and `k`-algebra isomorphisms of function fields.
- `TauCeti.AlgebraicGeometry.RegularProperCurveCat.Hom.IsGaloisCover`,
  `isGaloisCover_def`, `isGaloisCover_iff`, `IsGaloisCover.isGalois`, `IsGaloisCover.normal`,
  `IsGaloisCover.isSeparable`, `isGaloisCover_id`, `IsGaloisCover.of_isIso`,
  `IsGaloisCover.of_comp_iso`, `isGaloisCover_of_degree_eq_one`: Galois covers of regular proper
  curves and their functorial API.
- `TauCeti.AlgebraicGeometry.RegularProperCurveCat.projectiveLineCurveFunctionFieldEquiv`,
  `TauCeti.AlgebraicGeometry.RegularProperCurveCat.geometricallyIntegral_projectiveLineCurve`,
  `TauCeti.AlgebraicGeometry.RegularProperCurveCat.normal_projectiveLineFrobeniusEndo`,
  `TauCeti.AlgebraicGeometry.RegularProperCurveCat.not_isGaloisCover_projectiveLineFrobeniusEndo`:
  `k`-algebra identification $k(\mathbb{P}^1_k) \simeq_k k(t)$, geometric integrality of
  $\mathbb{P}^1_k$, and positive-characteristic Frobenius sharpness (normal of degree $2$, yet
  not a Galois cover due to inseparability).
- `AlgebraicGeometry.exists_galoisCover_projectiveLine_dominating`: theorem
  (Fried–Jarden, *Field Arithmetic*, 3rd ed., Theorem 18.9.3) asserting domination of every
  geometrically integral curve over $K$ ($\mathrm{char}(K) = 0$) by a geometrically integral
  Galois cover of $\mathbb{P}^1_K$, proved unconditionally under standard Lean axioms.
- `AlgebraicGeometry.forall_curve_rationalPoint_of_forall_galoisCover_projectiveLine`,
  `AlgebraicGeometry.forall_curve_rationalPoint_iff_forall_galoisCover_projectiveLine`:
  reduction of $L$-rational points on all geometrically integral curves over $K$ to Galois covers
  of $\mathbb{P}^1_K$.
- `AlgebraicGeometry.exists_galoisCover_projectiveLine_self`,
  `AlgebraicGeometry.exists_ratFunc_adjoinRoot_algEquiv_of_isSeparable`,
  `AlgebraicGeometry.exists_countable_galoisCover_projectiveLine_representatives`,
  `AlgebraicGeometry.exists_nat_dominating_of_countable`: base-case, primitive-element
  `AdjoinRoot` model, countable representative sequence, and countable sequence domination theorem
  proved under standard Lean axioms.

## References

* Sara Checcoli, Arno Fehm, *On Widmer's criteria for the Northcott property*, arXiv:2401.03730
  (2024) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped PaperLib.AlgebraicGeometry.Curves

universe u

namespace TauCeti.AlgebraicGeometry.RegularProperCurveCat

section
variable {k : Type u} [Field k]

/-! ### 1. Function-field isomorphisms and Galois covers of regular proper curves -/

/-- Construct an isomorphism `X ≅ Y` in `RegularProperCurveCat k` contravariantly from a
`k`-algebra isomorphism `Y.toScheme.functionField ≃ₐ[k] X.toScheme.functionField`. -/
@[expose] noncomputable def isoOfFunctionFieldAlgEquiv {X Y : RegularProperCurveCat k}
    (e : Y.toScheme.functionField ≃ₐ[k] X.toScheme.functionField) : X ≅ Y where
  hom := homOfAlgHom e.toAlgHom
  inv := homOfAlgHom e.symm.toAlgHom
  hom_inv_id := by
    apply functionFieldAlgHom_injective
    dsimp only
    rw [PaperLib.AlgebraicGeometry.Curves.Hom.functionFieldAlgHom_comp,
      functionFieldAlgHom_homOfAlgHom, functionFieldAlgHom_homOfAlgHom,
      PaperLib.AlgebraicGeometry.Curves.Hom.functionFieldAlgHom_id]
    ext z
    exact e.apply_symm_apply z
  inv_hom_id := by
    apply functionFieldAlgHom_injective
    dsimp only
    rw [PaperLib.AlgebraicGeometry.Curves.Hom.functionFieldAlgHom_comp,
      functionFieldAlgHom_homOfAlgHom, functionFieldAlgHom_homOfAlgHom,
      PaperLib.AlgebraicGeometry.Curves.Hom.functionFieldAlgHom_id]
    ext z
    exact e.symm_apply_apply z

/-- Forward morphism of `isoOfFunctionFieldAlgEquiv e`. -/
@[simp, grind =]
theorem isoOfFunctionFieldAlgEquiv_hom {X Y : RegularProperCurveCat k}
    (e : Y.toScheme.functionField ≃ₐ[k] X.toScheme.functionField) :
    (isoOfFunctionFieldAlgEquiv e).hom = homOfAlgHom e.toAlgHom :=
  rfl

/-- Inverse morphism of `isoOfFunctionFieldAlgEquiv e`. -/
@[simp, grind =]
theorem isoOfFunctionFieldAlgEquiv_inv {X Y : RegularProperCurveCat k}
    (e : Y.toScheme.functionField ≃ₐ[k] X.toScheme.functionField) :
    (isoOfFunctionFieldAlgEquiv e).inv = homOfAlgHom e.symm.toAlgHom :=
  rfl

/-- Function-field `k`-algebra homomorphism induced by `(isoOfFunctionFieldAlgEquiv e).hom`. -/
@[grind =]
theorem functionFieldAlgHom_isoOfFunctionFieldAlgEquiv_hom {X Y : RegularProperCurveCat k}
    (e : Y.toScheme.functionField ≃ₐ[k] X.toScheme.functionField) :
    (isoOfFunctionFieldAlgEquiv e).hom.hom.functionFieldAlgHom k = e.toAlgHom :=
  functionFieldAlgHom_homOfAlgHom e.toAlgHom

/-- Extract the contravariant `k`-algebra isomorphism of function fields induced by an isomorphism
`X ≅ Y` in `RegularProperCurveCat k`. -/
noncomputable def functionFieldAlgEquivOfIso {X Y : RegularProperCurveCat k} (e : X ≅ Y) :
    Y.toScheme.functionField ≃ₐ[k] X.toScheme.functionField :=
  AlgEquiv.ofAlgHom (e.hom.hom.functionFieldAlgHom k) (e.inv.hom.functionFieldAlgHom k)
    (by
      rw [← PaperLib.AlgebraicGeometry.Curves.Hom.functionFieldAlgHom_comp,
        e.hom_inv_id, PaperLib.AlgebraicGeometry.Curves.Hom.functionFieldAlgHom_id])
    (by
      rw [← PaperLib.AlgebraicGeometry.Curves.Hom.functionFieldAlgHom_comp,
        e.inv_hom_id, PaperLib.AlgebraicGeometry.Curves.Hom.functionFieldAlgHom_id])

/-- Two regular proper curves over `k` are isomorphic in `RegularProperCurveCat k` if and only if
their function fields are isomorphic as `k`-algebras. -/
theorem nonempty_iso_iff_nonempty_functionField_algEquiv {X Y : RegularProperCurveCat k} :
    Nonempty (X ≅ Y) ↔ Nonempty (X.toScheme.functionField ≃ₐ[k] Y.toScheme.functionField) :=
  ⟨fun ⟨e⟩ ↦ ⟨(functionFieldAlgEquivOfIso e).symm⟩,
    fun ⟨e⟩ ↦ ⟨isoOfFunctionFieldAlgEquiv e.symm⟩⟩

namespace Hom

variable {X Y : RegularProperCurveCat k}

/-- A dominant morphism `f : X ⟶ Y` of regular proper curves over `k` is a *Galois cover* if the
function-field extension `k(X) / k(Y)` induced by `functionFieldAlgebra f` is Galois. -/
def IsGaloisCover (f : X ⟶ Y) : Prop :=
  @IsGalois Y.toScheme.functionField _ X.toScheme.functionField _
    (PaperLib.AlgebraicGeometry.Curves.Hom.functionFieldAlgebra f)

/-- Definitional equation for `Hom.IsGaloisCover`. -/
theorem isGaloisCover_def (f : X ⟶ Y) :
    f.IsGaloisCover =
      @IsGalois Y.toScheme.functionField _ X.toScheme.functionField _
        (PaperLib.AlgebraicGeometry.Curves.Hom.functionFieldAlgebra f) :=
  propext Iff.rfl

@[simp, grind =]
theorem isGaloisCover_iff (f : X ⟶ Y) :
    f.IsGaloisCover ↔
      @IsGalois Y.toScheme.functionField _ X.toScheme.functionField _
        (PaperLib.AlgebraicGeometry.Curves.Hom.functionFieldAlgebra f) :=
  Iff.rfl

/-- Unpacks `f.IsGaloisCover` into `IsGalois k(Y) k(X)` under `functionFieldAlgebra f`. -/
theorem IsGaloisCover.isGalois {f : X ⟶ Y} (hf : f.IsGaloisCover) :
    let := PaperLib.AlgebraicGeometry.Curves.Hom.functionFieldAlgebra f
    IsGalois Y.toScheme.functionField X.toScheme.functionField :=
  hf

/-- Every Galois cover of regular proper curves induces a normal function-field extension. -/
theorem IsGaloisCover.normal {f : X ⟶ Y} (hf : f.IsGaloisCover) :
    let := PaperLib.AlgebraicGeometry.Curves.Hom.functionFieldAlgebra f
    Normal Y.toScheme.functionField X.toScheme.functionField := by
  let := PaperLib.AlgebraicGeometry.Curves.Hom.functionFieldAlgebra f
  have := hf.isGalois
  exact IsGalois.to_normal

/-- Every Galois cover of regular proper curves is separable
(`PaperLib.AlgebraicGeometry.Curves.Hom.IsSeparable`). -/
theorem IsGaloisCover.isSeparable {f : X ⟶ Y} (hf : f.IsGaloisCover) :
    PaperLib.AlgebraicGeometry.Curves.Hom.IsSeparable f := by
  let := PaperLib.AlgebraicGeometry.Curves.Hom.functionFieldAlgebra f
  have := hf.isGalois
  exact (PaperLib.AlgebraicGeometry.Curves.Hom.isSeparable_iff_toAlgebra f).mpr
    IsGalois.to_isSeparable

/-- The identity morphism of any regular proper curve is a Galois cover. -/
theorem isGaloisCover_id (X : RegularProperCurveCat k) : (𝟙 X : X ⟶ X).IsGaloisCover := by
  rw [isGaloisCover_iff]
  have halg :
      PaperLib.AlgebraicGeometry.Curves.Hom.functionFieldAlgebra (𝟙 X : X ⟶ X) =
        Algebra.id X.toScheme.functionField := by
    rw [PaperLib.AlgebraicGeometry.Curves.Hom.functionFieldAlgebra_def,
      PaperLib.AlgebraicGeometry.Curves.Hom.functionFieldAlgHom_id]
    rfl
  rw [halg]
  infer_instance

/-- Every isomorphism in `RegularProperCurveCat k` is a Galois cover. -/
theorem IsGaloisCover.of_isIso (f : X ⟶ Y) [IsIso f] : f.IsGaloisCover := by
  let := PaperLib.AlgebraicGeometry.Curves.Hom.functionFieldAlgebra f
  rw [isGaloisCover_iff]
  have hsep : Algebra.IsSeparable Y.toScheme.functionField X.toScheme.functionField :=
    (PaperLib.AlgebraicGeometry.Curves.Hom.IsSeparable.of_isIso f).algebra_isSeparable
  let e : Y.toScheme.functionField ≃+* X.toScheme.functionField :=
    (functionFieldAlgEquivOfIso (asIso f)).toRingEquiv
  let e_alg : Y.toScheme.functionField ≃ₐ[Y.toScheme.functionField] X.toScheme.functionField :=
    AlgEquiv.ofCommutes e fun _ ↦ rfl
  have hnorm : Normal Y.toScheme.functionField X.toScheme.functionField :=
    Normal.of_algEquiv e_alg
  exact ⟨⟩

/-- Precomposing a Galois cover `f : X ⟶ Y` with a curve isomorphism `e : X' ≅ X` preserves the
Galois-cover property. -/
theorem IsGaloisCover.of_comp_iso {X' : RegularProperCurveCat k} (e : X' ≅ X) {f : X ⟶ Y}
    (hf : f.IsGaloisCover) : (e.hom ≫ f).IsGaloisCover := by
  let := PaperLib.AlgebraicGeometry.Curves.Hom.functionFieldAlgebra f
  let := PaperLib.AlgebraicGeometry.Curves.Hom.functionFieldAlgebra (e.hom ≫ f)
  rw [isGaloisCover_iff]
  have := hf.normal
  let φ : X.toScheme.functionField ≃ₐ[Y.toScheme.functionField] X'.toScheme.functionField :=
    AlgEquiv.ofCommutes (functionFieldAlgEquivOfIso e).toRingEquiv fun z ↦ by
      change (e.hom.hom.functionFieldAlgHom k) ((f.hom.functionFieldAlgHom k) z) =
        ((e.hom ≫ f).hom.functionFieldAlgHom k) z
      rw [PaperLib.AlgebraicGeometry.Curves.Hom.functionFieldAlgHom_comp, AlgHom.comp_apply]
  have hsep : Algebra.IsSeparable Y.toScheme.functionField X'.toScheme.functionField :=
    ((PaperLib.AlgebraicGeometry.Curves.Hom.IsSeparable.of_isIso e.hom).comp
      hf.isSeparable).algebra_isSeparable
  have hnorm : Normal Y.toScheme.functionField X'.toScheme.functionField :=
    Normal.of_algEquiv φ
  exact ⟨⟩

/-- Every degree-one morphism of regular proper curves is a Galois cover. -/
theorem isGaloisCover_of_degree_eq_one {f : X ⟶ Y}
    (hd : PaperLib.AlgebraicGeometry.Curves.Hom.degree f = 1) : f.IsGaloisCover := by
  have : IsIso f := (PaperLib.AlgebraicGeometry.Curves.Hom.isIso_iff_degree_eq_one f).mpr hd
  exact .of_isIso f

end Hom
end

/-- Canonical `k`-algebra isomorphism from the function field of `projectiveLineCurve k` to
`RatFunc k`. -/
noncomputable def projectiveLineCurveFunctionFieldEquiv (k : Type u) [Field k] :
    (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k).toScheme.functionField ≃ₐ[k]
      RatFunc k :=
  projectiveLine.functionFieldEquiv k

/-- Over any field `k`, the projective line `projectiveLineCurve k` is geometrically integral over
`Spec k` (since its function field is `k`-isomorphic to the regular extension `RatFunc k`). -/
theorem geometricallyIntegral_projectiveLineCurve (k : Type u) [Field k] :
    GeometricallyIntegral
      ((PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k).toScheme ↘ Spec (.of k)) := by
  rw [Scheme.geometricallyIntegral_iff_isRegularExtension_functionField k
    (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k).toScheme]
  exact (projectiveLineCurveFunctionFieldEquiv k).symm.isRegularExtension

/-- Positive-characteristic normality witness: the Frobenius endomorphism of `ℙ¹_{𝔽₂}` induces a
normal function-field extension (`X^2 - z^2 = (X - z)^2` splits linearly). -/
theorem normal_projectiveLineFrobeniusEndo :
    let := PaperLib.AlgebraicGeometry.Curves.Hom.functionFieldAlgebra
      PaperLib.AlgebraicGeometry.Curves.projectiveLineFrobeniusEndo
    Normal
      (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve (ZMod 2)).toScheme.functionField
      (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve (ZMod 2)).toScheme.functionField := by
  let F : Type :=
    (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve (ZMod 2)).toScheme.functionField
  let _ : Algebra F F :=
    PaperLib.AlgebraicGeometry.Curves.Hom.functionFieldAlgebra
      PaperLib.AlgebraicGeometry.Curves.projectiveLineFrobeniusEndo
  have hchar : CharP F 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
  have halg : ∀ z : F, algebraMap F F z = z ^ 2 := fun z ↦ by
    rw [PaperLib.AlgebraicGeometry.Curves.Hom.algebraMap_functionFieldAlgebra_apply]
    exact DFunLike.congr_fun
      (functionFieldAlgHom_homOfAlgHom
        PaperLib.AlgebraicGeometry.Curves.projectiveLineFrobeniusAlgHom) z
  have hp0 : ∀ z : F,
      Polynomial.aeval (R := F) (A := F) z (Polynomial.X ^ 2 - Polynomial.C z) = 0 := fun z ↦ by
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, halg, sub_self]
  have hint : Algebra.IsIntegral F F :=
    ⟨fun z ↦ ⟨Polynomial.X ^ 2 - Polynomial.C z, Polynomial.monic_X_pow_sub_C z two_ne_zero,
      hp0 z⟩⟩
  refine ⟨fun z ↦ ?_⟩
  have hdvd : minpoly F z ∣ Polynomial.X ^ 2 - Polynomial.C z := minpoly.dvd F z (hp0 z)
  have hmap : Polynomial.map (algebraMap F F) (Polynomial.X ^ 2 - Polynomial.C z) =
      (Polynomial.X - Polynomial.C z) ^ 2 := by
    have h2F : (2 : F) = 0 := (Nat.cast_two (R := F)).symm.trans (CharP.cast_eq_zero F 2)
    have h2poly : (2 : Polynomial F) = 0 := by
      calc (2 : Polynomial F) = Polynomial.C (2 : F) := by simp only [Polynomial.C_ofNat]
        _ = Polynomial.C 0 := congrArg Polynomial.C h2F
        _ = 0 := map_zero _
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      halg, map_pow]
    linear_combination (Polynomial.X * Polynomial.C z - Polynomial.C z ^ 2) * h2poly
  have hsplit_big : Polynomial.Splits
      (Polynomial.map (algebraMap F F) (Polynomial.X ^ 2 - Polynomial.C z)) := by
    rw [hmap]
    exact (Polynomial.Splits.X_sub_C z).pow 2
  exact hsplit_big.of_dvd (by
    rw [hmap]
    exact pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero z))
    (Polynomial.map_dvd (algebraMap F F) hdvd)

/-- Sharpness of separability / characteristic zero: the Frobenius endomorphism of `ℙ¹_{𝔽₂}` is a
normal finite cover of degree `2` that is *not* a Galois cover. -/
theorem not_isGaloisCover_projectiveLineFrobeniusEndo :
    ¬ PaperLib.AlgebraicGeometry.Curves.projectiveLineFrobeniusEndo.IsGaloisCover :=
  fun h ↦
    PaperLib.AlgebraicGeometry.Curves.not_isSeparable_projectiveLineFrobeniusEndo h.isSeparable

end TauCeti.AlgebraicGeometry.RegularProperCurveCat

namespace AlgebraicGeometry

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.RegularProperCurveCat

/-! ### 2. Fried–Jarden curve domination theorem and rational-point corollaries -/

private lemma exists_galoisCover_projectiveLine_of_functionField
    {K : Type u} [Field K] [CharZero K]
    (C : RegularProperCurveCat K)
    {M : Type u} [Field M] [Algebra K M] [Algebra (RatFunc K) M] [IsScalarTower K (RatFunc K) M]
    (hFM : TauCeti.IsFunctionField K M) (hexM : IsIntegrallyClosedIn K M)
    [FiniteDimensional (RatFunc K) M] [IsGalois (RatFunc K) M]
    (ιF : C.toScheme.functionField →ₐ[K] M) :
    ∃ (C' : RegularProperCurveCat K)
      (_ : GeometricallyIntegral (C'.toScheme ↘ Spec (.of K)))
      (_ : C' ⟶ C)
      (π : C' ⟶ PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K),
      π.IsGaloisCover := by
  let F_cat : TauCeti.FunctionFieldCat K := TauCeti.FunctionFieldCat.of M hFM
  let C' : RegularProperCurveCat K := (twoChartModelFunctor K).obj (Opposite.op F_cat)
  let eM : C'.toScheme.functionField ≃ₐ[K] M :=
    twoChartModel.functionFieldEquiv (transcendental_modelGenerator F_cat)
  have hGI : GeometricallyIntegral (C'.toScheme ↘ Spec (.of K)) := by
    rw [Scheme.geometricallyIntegral_iff_isRegularExtension_functionField K C'.toScheme,
      Algebra.isRegularExtension_iff_isIntegrallyClosedIn_of_perfectField]
    exact eM.symm.isIntegrallyClosedIn.mp hexM
  let p : C' ⟶ C := homOfAlgHom (eM.symm.toAlgHom.comp ιF)
  let eP1 :
      (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K).toScheme.functionField ≃ₐ[K]
        RatFunc K :=
    projectiveLineCurveFunctionFieldEquiv K
  let ιRF : RatFunc K →ₐ[K] M := IsScalarTower.toAlgHom K (RatFunc K) M
  let φ_π :
      (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K).toScheme.functionField →ₐ[K]
        C'.toScheme.functionField :=
    eM.symm.toAlgHom.comp (ιRF.comp eP1.toAlgHom)
  let π : C' ⟶ PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K := homOfAlgHom φ_π
  have hfun_π : π.hom.functionFieldAlgHom K = φ_π := functionFieldAlgHom_homOfAlgHom φ_π
  let _ :
      Algebra
        (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K).toScheme.functionField
        C'.toScheme.functionField :=
    PaperLib.AlgebraicGeometry.Curves.Hom.functionFieldAlgebra π
  let ψ_M :
      (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K).toScheme.functionField →ₐ[K] M :=
    ιRF.comp eP1.toAlgHom
  let algP1_M :
      Algebra
        (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K).toScheme.functionField M :=
    ψ_M.toRingHom.toAlgebra
  have hψ_symm : ∀ z : RatFunc K, ψ_M (eP1.symm z) = algebraMap (RatFunc K) M z := fun z ↦ by
    change ιRF (eP1 (eP1.symm z)) = algebraMap (RatFunc K) M z
    rw [eP1.apply_symm_apply]
    rfl
  have _ :
      @IsGalois
        (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K).toScheme.functionField
        _ M _ algP1_M := by
    let _ :
        Algebra
          (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K).toScheme.functionField M :=
      algP1_M
    have _ :
        CharZero
          (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K).toScheme.functionField :=
      charZero_of_injective_algebraMap
        (algebraMap K
          (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve
            K).toScheme.functionField).injective
    have _ :
        FiniteDimensional
          (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K).toScheme.functionField M :=
      Module.Finite.of_equiv_equiv eP1.symm.toRingEquiv (RingEquiv.refl M) (by
        ext z; exact hψ_symm z)
    have _ :
        Normal
          (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K).toScheme.functionField M := by
      refine ⟨fun x ↦ ?_⟩
      have hsplit_RF : Polynomial.Splits
          ((minpoly (RatFunc K) x).map (algebraMap (RatFunc K) M)) :=
        (inferInstance : Normal (RatFunc K) M).splits x
      have hdvd :
          minpoly
              (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K).toScheme.functionField x ∣
            (minpoly (RatFunc K) x).map eP1.symm.toRingHom := by
        refine minpoly.dvd _ x ?_
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        have hcomp_eq :
            ((algebraMap
              (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K).toScheme.functionField
              M).comp eP1.symm.toRingHom) = algebraMap (RatFunc K) M := by
          ext z; exact hψ_symm z
        rw [hcomp_eq, ← Polynomial.aeval_def]
        exact minpoly.aeval (RatFunc K) x
      have hmap_eq : ((minpoly (RatFunc K) x).map eP1.symm.toRingHom).map
          (algebraMap
            (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K).toScheme.functionField M) =
          (minpoly (RatFunc K) x).map (algebraMap (RatFunc K) M) := by
        rw [Polynomial.map_map]
        congr 1
        ext z; exact hψ_symm z
      have hne0 : ((minpoly (RatFunc K) x).map (algebraMap (RatFunc K) M)) ≠ 0 :=
        Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := RatFunc K) x))
      exact hsplit_RF.of_dvd (hmap_eq ▸ hne0)
        (hmap_eq ▸ Polynomial.map_dvd _ hdvd)
    exact {}
  let _ :
      Algebra
        (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K).toScheme.functionField M :=
    algP1_M
  let e_alg :
      M ≃ₐ[(PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K).toScheme.functionField]
        C'.toScheme.functionField :=
    AlgEquiv.ofCommutes eM.symm.toRingEquiv fun w ↦ by
      change eM.symm (ψ_M w) = algebraMap _ _ w
      rw [PaperLib.AlgebraicGeometry.Curves.Hom.algebraMap_functionFieldAlgebra_apply, hfun_π]
      rfl
  have hGal : π.IsGaloisCover := by
    rw [Hom.isGaloisCover_iff]
    exact IsGalois.of_algEquiv e_alg
  exact ⟨C', hGI, p, π, hGal⟩

/-- **Fried–Jarden Stability Domination by Galois Covers of `ℙ¹`** (M. D. Fried and M. Jarden,
*Field Arithmetic*, 3rd ed., Ergebnisse der Mathematik und ihrer Grenzgebiete 3. Folge, Vol. 11,
Springer, 2008, Theorem 18.9.3): over any field `K` of characteristic zero, every geometrically
integral regular proper curve `C` over `K` is dominated by a geometrically integral regular proper
curve `C'` over `K` admitting a Galois cover `π : C' ⟶ projectiveLineCurve K`. -/
theorem exists_galoisCover_projectiveLine_dominating
    (K : Type u) [Field K] [CharZero K]
    (C : RegularProperCurveCat K)
    [GeometricallyIntegral (C.toScheme ↘ Spec (.of K))] :
    ∃ (C' : RegularProperCurveCat K)
      (_ : GeometricallyIntegral (C'.toScheme ↘ Spec (.of K)))
      (_ : C' ⟶ C)
      (π : C' ⟶ PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K),
      π.IsGaloisCover := by
  have hF : TauCeti.IsFunctionField K C.toScheme.functionField :=
    Scheme.IsCurveOver.isFunctionField
  have hreg : Algebra.IsRegularExtension K C.toScheme.functionField :=
    (Scheme.geometricallyIntegral_iff_isRegularExtension_functionField K C.toScheme).mp
      inferInstance
  obtain ⟨M, instF, instAlgK, instAlgRF, instST, hFM, hexM, instFin, instGal, ⟨ιF⟩⟩ :=
    hF.exists_galois_functionField_dominating hreg.isIntegrallyClosedIn
  let _ := instF
  let _ := instAlgK
  let _ := instAlgRF
  let _ := instST
  let _ := instFin
  let _ := instGal
  exact exists_galoisCover_projectiveLine_of_functionField C hFM hexM ιF

/-- If `L` is an extension field of a characteristic-zero field `K` such that every geometrically
integral regular proper curve `C'` over `K` admitting a Galois cover `C' ⟶ ℙ¹_K` has an
`L`-rational point, then *every* geometrically integral regular proper curve `C` over `K` has an
`L`-rational point. -/
theorem forall_curve_rationalPoint_of_forall_galoisCover_projectiveLine
    {K L : Type u} [Field K] [CharZero K] [Field L] [Algebra K L]
    (hgal : ∀ (C' : RegularProperCurveCat K)
      [GeometricallyIntegral (C'.toScheme ↘ Spec (.of K))]
      (π : C' ⟶ PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K),
      π.IsGaloisCover → Nonempty ((C'.toScheme ↘ Spec (.of K)).RationalPoint L))
    (C : RegularProperCurveCat K)
    [GeometricallyIntegral (C.toScheme ↘ Spec (.of K))] :
    Nonempty ((C.toScheme ↘ Spec (.of K)).RationalPoint L) := by
  obtain ⟨C', hC', p, π, hπ⟩ := exists_galoisCover_projectiveLine_dominating K C
  obtain ⟨x⟩ := @hgal C' hC' π hπ
  exact ⟨Scheme.Hom.RationalPoint.map (comp_over p.hom (Spec (.of K))) x⟩

/-- Equivalence reducing `L`-rational points on all geometrically integral regular proper curves
over `K` (`CharZero K`) to Galois covers of `ℙ¹_K`. -/
theorem forall_curve_rationalPoint_iff_forall_galoisCover_projectiveLine
    {K L : Type u} [Field K] [CharZero K] [Field L] [Algebra K L] :
    (∀ (C : RegularProperCurveCat K)
      [GeometricallyIntegral (C.toScheme ↘ Spec (.of K))],
      Nonempty ((C.toScheme ↘ Spec (.of K)).RationalPoint L)) ↔
      (∀ (C' : RegularProperCurveCat K)
        [GeometricallyIntegral (C'.toScheme ↘ Spec (.of K))]
        (π : C' ⟶ PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K),
        π.IsGaloisCover → Nonempty ((C'.toScheme ↘ Spec (.of K)).RationalPoint L)) :=
  ⟨fun h C' _ _ _ ↦ h C', forall_curve_rationalPoint_of_forall_galoisCover_projectiveLine⟩

/-! ### 3. Base case, `AdjoinRoot` primitive-element model, and countable enumeration -/

/-- Unconditional base case under standard Lean axioms: `projectiveLineCurve K` is geometrically
integral over `K` and dominates itself via the Galois cover `𝟙 (projectiveLineCurve K)`. -/
theorem exists_galoisCover_projectiveLine_self (K : Type u) [Field K] :
    ∃ (C' : RegularProperCurveCat K)
      (_ : GeometricallyIntegral (C'.toScheme ↘ Spec (.of K)))
      (_ : C' ⟶ PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K)
      (π : C' ⟶ PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K),
      π.IsGaloisCover :=
  ⟨PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K,
    geometricallyIntegral_projectiveLineCurve K,
    𝟙 (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K),
    𝟙 (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K),
    Hom.isGaloisCover_id (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K)⟩

/-- Every separable cover `π : C ⟶ projectiveLineCurve K` realizes `K(C)` via the Primitive
Element Theorem as `AdjoinRoot P` for a monic irreducible separable polynomial
`P : Polynomial (RatFunc K)` of degree `degree π`, compatibly with
`π.hom.functionFieldAlgHom K`. -/
theorem exists_ratFunc_adjoinRoot_algEquiv_of_isSeparable
    {K : Type u} [Field K] {C : RegularProperCurveCat K}
    (π : C ⟶ PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K)
    (hπ : PaperLib.AlgebraicGeometry.Curves.Hom.IsSeparable π) :
    ∃ (P : Polynomial (RatFunc K)),
      P.Monic ∧ Irreducible P ∧ P.Separable ∧
      P.natDegree = PaperLib.AlgebraicGeometry.Curves.Hom.degree π ∧
      ∃ (ψ : AdjoinRoot P ≃ₐ[K] C.toScheme.functionField),
        ∀ z : RatFunc K,
          ψ (algebraMap (RatFunc K) (AdjoinRoot P) z) =
            (π.hom.functionFieldAlgHom K)
              ((projectiveLineCurveFunctionFieldEquiv K).symm z) := by
  let F₀ : Type u :=
    (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K).toScheme.functionField
  let F_C : Type u := C.toScheme.functionField
  let eP1 : F₀ ≃ₐ[K] RatFunc K := projectiveLineCurveFunctionFieldEquiv K
  let φ : RatFunc K →ₐ[K] F_C := (π.hom.functionFieldAlgHom K).comp eP1.symm.toAlgHom
  let _ : Algebra F₀ F_C := PaperLib.AlgebraicGeometry.Curves.Hom.functionFieldAlgebra π
  let _ : Algebra (RatFunc K) F_C := φ.toRingHom.toAlgebra
  have _ : IsScalarTower K (RatFunc K) F_C := .of_algebraMap_eq' φ.comp_algebraMap.symm
  have halg_comm : (algebraMap (RatFunc K) F_C).comp eP1.toRingHom = algebraMap F₀ F_C := by
    ext w
    change (π.hom.functionFieldAlgHom K) (eP1.symm (eP1 w)) = _
    rw [eP1.symm_apply_apply,
      PaperLib.AlgebraicGeometry.Curves.Hom.algebraMap_functionFieldAlgebra_apply]
  have hc : (algebraMap (RatFunc K) F_C).comp eP1.toRingEquiv.toRingHom =
      (RingEquiv.refl F_C).toRingHom.comp (algebraMap F₀ F_C) := by
    ext w
    exact DFunLike.congr_fun halg_comm w
  have _ : FiniteDimensional F₀ F_C :=
    PaperLib.AlgebraicGeometry.Curves.Hom.finiteDimensional_functionField π
  have _ : FiniteDimensional (RatFunc K) F_C :=
    Module.Finite.of_equiv_equiv eP1.toRingEquiv (RingEquiv.refl F_C) hc
  have _ : Algebra.IsSeparable F₀ F_C := hπ.algebra_isSeparable
  have _ : Algebra.IsSeparable (RatFunc K) F_C := by
    refine ⟨fun x ↦ ?_⟩
    let q : Polynomial F₀ := minpoly F₀ x
    have hq_sep : (q.map eP1.toRingHom).Separable :=
      Polynomial.Separable.map (Algebra.IsSeparable.isSeparable F₀ x)
    have hq_eval : Polynomial.aeval (R := RatFunc K) x (q.map eP1.toRingHom) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, halg_comm, ← Polynomial.aeval_def]
      exact minpoly.aeval F₀ x
    exact hq_sep.of_dvd (minpoly.dvd (RatFunc K) x hq_eval)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (F := RatFunc K) (E := F_C)
  let P : Polynomial (RatFunc K) := minpoly (RatFunc K) α
  have hint := Algebra.IsIntegral.isIntegral (R := RatFunc K) α
  have hmonic : P.Monic := minpoly.monic hint
  have hirr : Irreducible P := minpoly.irreducible hint
  have hPsep : P.Separable := Algebra.IsSeparable.isSeparable (RatFunc K) α
  let _ : Fact (Irreducible P) := ⟨hirr⟩
  let lift : AdjoinRoot P →ₐ[RatFunc K] F_C :=
    AdjoinRoot.liftAlgHom P (Algebra.ofId (RatFunc K) F_C) α (minpoly.aeval (RatFunc K) α)
  have hsurj : Function.Surjective lift := by
    rw [← AlgHom.fieldRange_eq_top]
    refine eq_top_iff.mpr (hα ▸ IntermediateField.adjoin_le_iff.mpr ?_)
    rw [Set.singleton_subset_iff]
    exact ⟨AdjoinRoot.root P, AdjoinRoot.liftAlgHom_root P _ α (minpoly.aeval (RatFunc K) α)⟩
  let ψ_RF : AdjoinRoot P ≃ₐ[RatFunc K] F_C :=
    AlgEquiv.ofBijective lift ⟨lift.injective, hsurj⟩
  have hdeg : P.natDegree = PaperLib.AlgebraicGeometry.Curves.Hom.degree π := by
    have hfr_eq : Module.finrank F₀ F_C = Module.finrank (RatFunc K) F_C :=
      congrArg Cardinal.toNat (Algebra.rank_eq_of_equiv_equiv eP1.toRingEquiv
        (RingEquiv.refl F_C) hc)
    rw [PaperLib.AlgebraicGeometry.Curves.Hom.degree_eq_finrank_toAlgebra, hfr_eq,
      ← ψ_RF.toLinearEquiv.finrank_eq, (AdjoinRoot.powerBasis hirr.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim]
  exact ⟨P, hmonic, hirr, hPsep, hdeg, ψ_RF.restrictScalars K, fun z ↦ ψ_RF.commutes z⟩

/-- Countability of `Polynomial R` whenever `R` is countable, via `List.ofFn` on coefficients. -/
private lemma countable_polynomial {R : Type*} [Semiring R] [Countable R] :
    Countable (Polynomial R) := by
  let encode : Polynomial R → List R :=
    fun p ↦ List.ofFn fun i : Fin (p.natDegree + 1) ↦ p.coeff i.val
  refine Function.Injective.countable (f := encode) fun p q hpq ↦ ?_
  have hd : p.natDegree = q.natDegree := by
    have hlen := congrArg List.length hpq
    simpa [encode] using hlen
  ext n
  by_cases hn : n < p.natDegree + 1
  · have hget := congrArg (fun l : List R ↦ l[n]?) hpq
    have hnp : n < (encode p).length := by simpa [encode] using hn
    have hnq : n < (encode q).length := by simpa [encode, ← hd] using hn
    rw [List.getElem?_eq_getElem hnp, List.getElem?_eq_getElem hnq] at hget
    have helem := Option.some.inj hget
    simpa only [encode, List.getElem_ofFn] using helem
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

/-- Countability of `RatFunc K` whenever `K` is countable. -/
private lemma countable_ratFunc (K : Type u) [Field K] [Countable K] :
    Countable (RatFunc K) := by
  have : Countable (Polynomial K) := countable_polynomial
  refine Function.Injective.countable (f := fun x : RatFunc K ↦ (x.num, x.denom)) fun x y hxy ↦ ?_
  have h1 : x.num = y.num := congrArg Prod.fst hxy
  have h2 : x.denom = y.denom := congrArg Prod.snd hxy
  rw [← RatFunc.num_div_denom x, ← RatFunc.num_div_denom y, h1, h2]

/-- **Countable sequence of Galois covers of `ℙ¹_K` up to isomorphism** (proved 100% under
standard Lean axioms): over any countable field `K`, there exists a sequence
`C_seq : ℕ → RegularProperCurveCat K` of geometrically integral regular proper curves over `K`
equipped with Galois covers `π_seq : ∀ n, C_seq n ⟶ projectiveLineCurve K` such that for *every*
geometrically integral `C : RegularProperCurveCat K` and every Galois cover
`π : C ⟶ projectiveLineCurve K`, there exists `n : ℕ` and an isomorphism `e : C_seq n ≅ C` in
`RegularProperCurveCat K` satisfying `e.hom ≫ π = π_seq n`. -/
theorem exists_countable_galoisCover_projectiveLine_representatives
    (K : Type u) [Field K] [Countable K] :
    ∃ (C_seq : ℕ → RegularProperCurveCat K)
      (_ : ∀ n, GeometricallyIntegral ((C_seq n).toScheme ↘ Spec (.of K)))
      (π_seq : ∀ n, C_seq n ⟶ PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K),
      (∀ n, (π_seq n).IsGaloisCover) ∧
      ∀ (C : RegularProperCurveCat K)
        [GeometricallyIntegral (C.toScheme ↘ Spec (.of K))]
        (π : C ⟶ PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K),
        π.IsGaloisCover →
        ∃ (n : ℕ) (e : C_seq n ≅ C), e.hom ≫ π = π_seq n := by
  classical
  have : Countable (RatFunc K) := countable_ratFunc K
  have : Countable (Polynomial (RatFunc K)) := countable_polynomial
  obtain ⟨enumP, henumP⟩ := exists_surjective_nat (Polynomial (RatFunc K))
  let eP1 :
      (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K).toScheme.functionField ≃ₐ[K]
        RatFunc K :=
    projectiveLineCurveFunctionFieldEquiv K
  let HasModel (P : Polynomial (RatFunc K)) : Prop :=
    ∃ (C : RegularProperCurveCat K)
      (_ : GeometricallyIntegral (C.toScheme ↘ Spec (.of K)))
      (π : C ⟶ PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K),
      π.IsGaloisCover ∧
      ∃ (ψ : AdjoinRoot P ≃ₐ[K] C.toScheme.functionField),
        ∀ z : RatFunc K,
          ψ (algebraMap (RatFunc K) (AdjoinRoot P) z) =
            (π.hom.functionFieldAlgHom K) (eP1.symm z)
  have hex_n : ∀ n : ℕ,
      ∃ (C₀ : RegularProperCurveCat K)
        (_ : GeometricallyIntegral (C₀.toScheme ↘ Spec (.of K)))
        (π₀ : C₀ ⟶ PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K),
        π₀.IsGaloisCover ∧
        (HasModel (enumP n) →
          ∃ (ψ₀ : AdjoinRoot (enumP n) ≃ₐ[K] C₀.toScheme.functionField),
            ∀ z : RatFunc K,
              ψ₀ (algebraMap (RatFunc K) (AdjoinRoot (enumP n)) z) =
                (π₀.hom.functionFieldAlgHom K) (eP1.symm z)) := fun n ↦ by
    by_cases h : HasModel (enumP n)
    · obtain ⟨C₀, hGI₀, π₀, hGal₀, ψ₀, hψ₀⟩ := h
      exact ⟨C₀, hGI₀, π₀, hGal₀, fun _ ↦ ⟨ψ₀, hψ₀⟩⟩
    · exact ⟨PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K,
        geometricallyIntegral_projectiveLineCurve K,
        𝟙 (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K),
        Hom.isGaloisCover_id (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K),
        fun h' ↦ absurd h' h⟩
  let C_seq : ℕ → RegularProperCurveCat K := fun n ↦ (hex_n n).choose
  have hGI_seq : ∀ n, GeometricallyIntegral ((C_seq n).toScheme ↘ Spec (.of K)) :=
    fun n ↦ (hex_n n).choose_spec.choose
  let π_seq : ∀ n, C_seq n ⟶ PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K :=
    fun n ↦ (hex_n n).choose_spec.choose_spec.choose
  have hGal_seq : ∀ n, (π_seq n).IsGaloisCover :=
    fun n ↦ (hex_n n).choose_spec.choose_spec.choose_spec.1
  have hmod_seq : ∀ n, HasModel (enumP n) →
      ∃ (ψ₀ : AdjoinRoot (enumP n) ≃ₐ[K] (C_seq n).toScheme.functionField),
        ∀ z : RatFunc K,
          ψ₀ (algebraMap (RatFunc K) (AdjoinRoot (enumP n)) z) =
            ((π_seq n).hom.functionFieldAlgHom K) (eP1.symm z) :=
    fun n ↦ (hex_n n).choose_spec.choose_spec.choose_spec.2
  refine ⟨C_seq, hGI_seq, π_seq, hGal_seq, ?_⟩
  intro C hC π hπ
  obtain ⟨P, -, -, -, -, ψC, hψC⟩ :=
    exists_ratFunc_adjoinRoot_algEquiv_of_isSeparable π hπ.isSeparable
  obtain ⟨n, hn⟩ := henumP P
  subst hn
  obtain ⟨ψ₀, hψ₀⟩ := hmod_seq n ⟨C, hC, π, hπ, ψC, hψC⟩
  let e : C_seq n ≅ C := isoOfFunctionFieldAlgEquiv (ψC.symm.trans ψ₀)
  refine ⟨n, e, ?_⟩
  apply functionFieldAlgHom_injective
  dsimp only
  rw [PaperLib.AlgebraicGeometry.Curves.Hom.functionFieldAlgHom_comp,
    functionFieldAlgHom_isoOfFunctionFieldAlgEquiv_hom]
  ext w
  let z : RatFunc K := eP1 w
  have hw : w = eP1.symm z := (eP1.symm_apply_apply w).symm
  rw [hw, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply,
    (ψC.symm_apply_eq).mpr (hψC z).symm, hψ₀ z]

/-- Over a countable field `K` of characteristic zero, the countable sequence of Galois covers
`(C_seq n)` dominates *every* geometrically integral regular proper curve over `K`. -/
theorem exists_nat_dominating_of_countable
    (K : Type u) [Field K] [CharZero K] [Countable K] :
    ∃ (C_seq : ℕ → RegularProperCurveCat K)
      (_ : ∀ n, GeometricallyIntegral ((C_seq n).toScheme ↘ Spec (.of K)))
      (π_seq : ∀ n, C_seq n ⟶ PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K),
      (∀ n, (π_seq n).IsGaloisCover) ∧
      ∀ (C : RegularProperCurveCat K)
        [GeometricallyIntegral (C.toScheme ↘ Spec (.of K))],
        ∃ n : ℕ, Nonempty (C_seq n ⟶ C) := by
  obtain ⟨C_seq, hGI, π_seq, hGal, hrep⟩ :=
    exists_countable_galoisCover_projectiveLine_representatives K
  refine ⟨C_seq, hGI, π_seq, hGal, fun C hC ↦ ?_⟩
  obtain ⟨C', hC', p, π, hπ⟩ := exists_galoisCover_projectiveLine_dominating K C
  obtain ⟨n, e, -⟩ := @hrep C' hC' π hπ
  exact ⟨n, ⟨e.hom ≫ p⟩⟩

end AlgebraicGeometry
