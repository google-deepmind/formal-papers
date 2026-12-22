module

public import Mathlib.Algebra.Category.ModuleCat.Localization
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.RingTheory.Depth.Basic

import Mathlib.Algebra.Category.ModuleCat.Ext.DimensionShifting
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.RingTheory.LocalProperties.ProjectiveDimension
import TauCeti.Algebra.Category.ModuleCat.Ext.Basic

/-!
# Localization of `Ext` and Local-Global Infimum Formulas for Relative Module Depth

Universe smallness for commutative monoid localizations, the canonical `Localization S`-linear
isomorphism commuting module localization with `Ext` for finitely generated source modules over
Noetherian rings, and local-to-global vanishing and infimum formulas for `ModuleCat.depth`.

## Main declarations
- `Localization.instSmall`, `ModuleCat.localizedModuleToExtLinearMap`,
  `ModuleCat.localizedModuleToExtLinearMap_mk`,
  `ModuleCat.localizedModuleToExtLinearMap_mkLinearMap`,
  `ModuleCat.bijective_localizedModuleToExtLinearMap`, `ModuleCat.localizedModuleExtLinearEquiv`,
  `ModuleCat.localizedModuleExtLinearEquiv_def`, `ModuleCat.localizedModuleExtLinearEquiv_mk`,
  `ModuleCat.localizedModuleExtLinearEquiv_mkLinearMap`,
  `ModuleCat.localizedModuleExtLinearEquiv_symm_mapExactFunctor`.
- `ModuleCat.subsingleton_ext_localizedModule_of_subsingleton`,
  `ModuleCat.subsingleton_ext_localizedModule_of_mem_annihilator_left`,
  `ModuleCat.nontrivial_ext_localizedModule_of_le_annihilator_left`,
  `ModuleCat.subsingleton_ext_iff_forall_maximal`, `ModuleCat.subsingleton_ext_iff_forall_prime`,
  `ModuleCat.depth_le_depth_localizedModule`, `ModuleCat.depth_eq_iInf_maximal`,
  `ModuleCat.depth_eq_iInf_prime`.
- `Ideal.instIsMaximalSpanTwoInt`, `Ideal.instIsMaximalSpanThreeInt`,
  `ModuleCat.subsingleton_ext_quotient_span_two_int_zero`,
  `ModuleCat.nontrivial_ext_quotient_span_two_int_one`, `ModuleCat.depth_quotient_span_two_int`,
  `ModuleCat.subsingleton_ext_localizedModule_quotient_span_two_primeCompl_three_int`,
  `ModuleCat.depth_localizedModule_quotient_span_two_primeCompl_three_int`,
  `ModuleCat.nontrivial_ext_localizedModule_quotient_span_two_primeCompl_two_int_one`,
  `ModuleCat.depth_localizedModule_quotient_span_two_primeCompl_two_int`.
-/

@[expose] public section
universe v u
open CategoryTheory Abelian

namespace Localization

/-- For any `v`-small commutative monoid `M` and submonoid `S`, `Localization S` is `v`-small. -/
instance instSmall {M : Type u} [CommMonoid M] [Small.{v} M] (S : Submonoid M) :
    Small.{v} (Localization S) :=
  small_of_surjective Localization.mkHom_surjective

end Localization

namespace ModuleCat
section LocalizationHelpers
variable {R : Type u} [CommRing R]

private lemma mk_inv_mul_algebraMap_right (S : Submonoid R) (c s t : S) :
    Localization.mk 1 (c * (s * t)) * algebraMap R (Localization S) c *
      algebraMap R (Localization S) t = Localization.mk 1 s := by
  rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
    Localization.mk_mul, Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp only [Submonoid.coe_one, Submonoid.coe_mul]; ring⟩

private lemma mk_inv_mul_algebraMap_left (S : Submonoid R) (c s t : S) :
    Localization.mk 1 (c * (s * t)) * algebraMap R (Localization S) c *
      algebraMap R (Localization S) s = Localization.mk 1 t := by
  rw [mul_comm s t]; exact mk_inv_mul_algebraMap_right S c t s

end LocalizationHelpers

section LocalizationExt
variable {R : Type u} [CommRing R] [Small.{v} R]

private lemma localizedModuleMap_smul_id (S : Submonoid R) (M : ModuleCat.{v} R) (r : R) :
    ModuleCat.localizedModuleMap S (r • 𝟙 M) =
      algebraMap R (Localization S) r • 𝟙 (M.localizedModule S) := by
  apply ModuleCat.hom_ext; apply LinearMap.restrictScalars_injective R
  apply IsLocalizedModule.linearMap_ext S (M.localizedModuleMkLinearMap S)
    (M.localizedModuleMkLinearMap S)
  ext m
  change (IsLocalizedModule.mapExtendScalars S (M.localizedModuleMkLinearMap S)
      (M.localizedModuleMkLinearMap S) (Localization S) (r • 𝟙 M).hom)
      (M.localizedModuleMkLinearMap S m) =
    (algebraMap R (Localization S) r • 𝟙 (M.localizedModule S)).hom
      (M.localizedModuleMkLinearMap S m)
  rw [IsLocalizedModule.mapExtendScalars_apply_apply]; simp [algebraMap_smul]

private lemma mapExactFunctor_localizedModuleFunctor_smul (S : Submonoid R)
    {N M : ModuleCat.{v} R} {i : ℕ} (r : R) (x : Ext N M i) :
    (r • x).mapExactFunctor (ModuleCat.localizedModuleFunctor.{v} S) =
      algebraMap R (Localization S) r •
        x.mapExactFunctor (ModuleCat.localizedModuleFunctor.{v} S) := by
  let F := ModuleCat.localizedModuleFunctor.{v} S
  have h1 : F.map (r • 𝟙 M) = algebraMap R (Localization S) r • 𝟙 (F.obj M) :=
    localizedModuleMap_smul_id S M r
  rw [Ext.smul_eq_comp_mk₀ x r, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, h1,
    ← Ext.smul_eq_comp_mk₀]

/-- The canonical `Localization S`-linear comparison map sending `x / s` in
`LocalizedModule S (Ext N M i)` to `(1 / s) • x.mapExactFunctor (localizedModuleFunctor S)`. -/
noncomputable def localizedModuleToExtLinearMap (S : Submonoid R) (N M : ModuleCat.{v} R) (i : ℕ) :
    LocalizedModule S (Ext N M i) →ₗ[Localization S]
      Ext ((ModuleCat.localizedModuleFunctor.{v} S).obj N)
        ((ModuleCat.localizedModuleFunctor.{v} S).obj M) i :=
  let F := ModuleCat.localizedModuleFunctor.{v} S
  { toFun p := p.liftOn (fun q ↦ Localization.mk 1 q.2 • q.1.mapExactFunctor F)
      fun ⟨x, s⟩ ⟨y, t⟩ ⟨c, hc⟩ ↦ by
        dsimp only at hc ⊢
        have hmap := congrArg (Ext.mapExactFunctor F) hc
        rw [Submonoid.smul_def, Submonoid.smul_def, Submonoid.smul_def, Submonoid.smul_def,
          mapExactFunctor_localizedModuleFunctor_smul, mapExactFunctor_localizedModuleFunctor_smul,
          mapExactFunctor_localizedModuleFunctor_smul,
          mapExactFunctor_localizedModuleFunctor_smul] at hmap
        have key := congrArg (Localization.mk 1 (c * (s * t)) • ·) hmap
        change Localization.mk 1 (c * (s * t)) • _ = Localization.mk 1 (c * (s * t)) • _ at key
        rwa [← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul,
          mk_inv_mul_algebraMap_right S c s t, mk_inv_mul_algebraMap_left S c s t] at key
    map_add' p q := by
      induction p using LocalizedModule.induction_on with | h x s => ?_
      induction q using LocalizedModule.induction_on with | h y t => ?_
      rw [LocalizedModule.mk_add_mk]
      change Localization.mk 1 (s * t) • ((t : R) • x + (s : R) • y).mapExactFunctor F =
        Localization.mk 1 s • x.mapExactFunctor F + Localization.mk 1 t • y.mapExactFunctor F
      rw [Ext.mapExactFunctor_add, smul_add, mapExactFunctor_localizedModuleFunctor_smul,
        mapExactFunctor_localizedModuleFunctor_smul, ← mul_smul, ← mul_smul]
      congr 2
      · simpa using mk_inv_mul_algebraMap_right S 1 s t
      · simpa using mk_inv_mul_algebraMap_left S 1 s t
    map_smul' a p := by
      induction p using LocalizedModule.induction_on with | h x s => ?_
      induction a using Localization.induction_on with | H r => ?_
      rcases r with ⟨r, u⟩
      rw [LocalizedModule.mk_smul_mk]
      change Localization.mk 1 (u * s) • (r • x).mapExactFunctor F =
        Localization.mk r u • (Localization.mk 1 s • x.mapExactFunctor F)
      rw [mapExactFunctor_localizedModuleFunctor_smul, ← mul_smul, ← mul_smul]
      congr 1
      rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, Localization.mk_mul,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp only [Submonoid.coe_one, Submonoid.coe_mul]; ring⟩ }

/-- Explicit evaluation of `ModuleCat.localizedModuleToExtLinearMap` on fractions. -/
@[simp, grind =]
theorem localizedModuleToExtLinearMap_mk (S : Submonoid R) (N M : ModuleCat.{v} R) (i : ℕ)
    (x : Ext N M i) (s : S) :
    localizedModuleToExtLinearMap S N M i (LocalizedModule.mk x s) =
      Localization.mk 1 s • x.mapExactFunctor (ModuleCat.localizedModuleFunctor.{v} S) := rfl

/-- Evaluating `ModuleCat.localizedModuleToExtLinearMap` along `LocalizedModule.mkLinearMap`
recovers `Ext.mapExactFunctor (ModuleCat.localizedModuleFunctor S)`. -/
@[grind =]
theorem localizedModuleToExtLinearMap_mkLinearMap (S : Submonoid R) (N M : ModuleCat.{v} R) (i : ℕ)
    (x : Ext N M i) :
    localizedModuleToExtLinearMap S N M i (LocalizedModule.mkLinearMap S (Ext N M i) x) =
      x.mapExactFunctor (ModuleCat.localizedModuleFunctor.{v} S) := by
  rw [LocalizedModule.mkLinearMap_apply, localizedModuleToExtLinearMap_mk,
    Localization.mk_one_eq_algebraMap, map_one, one_smul]

/-- Over a Noetherian ring `R`, for any finitely generated `R`-module `N` and arbitrary `R`-module
`M`, the comparison map `localizedModuleToExtLinearMap S N M i` is bijective in every degree `i`. -/
theorem bijective_localizedModuleToExtLinearMap [IsNoetherianRing R] (S : Submonoid R)
    (N M : ModuleCat.{v} R) [Module.Finite R N] (i : ℕ) :
    Function.Bijective (localizedModuleToExtLinearMap S N M i) := by
  let F := ModuleCat.localizedModuleFunctor.{v} S
  induction i generalizing N with
  | zero =>
    have : Module.FinitePresentation R N := Module.finitePresentation_of_finite R N
    let e₀ : Ext N M 0 ≃ₗ[R] (N →ₗ[R] M) := Ext.linearEquiv₀.trans ModuleCat.homLinearEquiv
    let eS : Ext (F.obj N) (F.obj M) 0 ≃ₗ[Localization S]
        (N.localizedModule S →ₗ[Localization S] M.localizedModule S) :=
      Ext.linearEquiv₀.trans ModuleCat.homLinearEquiv
    let locMap : (N →ₗ[R] M) →ₗ[R] (N.localizedModule S →ₗ[Localization S] M.localizedModule S) :=
      IsLocalizedModule.mapExtendScalars S (N.localizedModuleMkLinearMap S)
        (M.localizedModuleMkLinearMap S) (Localization S)
    let isoLoc : LocalizedModule S (N →ₗ[R] M) ≃ₗ[Localization S]
        (N.localizedModule S →ₗ[Localization S] M.localizedModule S) :=
      (IsLocalizedModule.iso S locMap).extendScalarsOfIsLocalization S (Localization S)
    let ψ₀ : LocalizedModule S (Ext N M 0) →ₗ[Localization S] Ext (F.obj N) (F.obj M) 0 :=
      localizedModuleToExtLinearMap S N M 0
    suffices hcomp :
        eS.toLinearMap ∘ₗ ψ₀ = isoLoc.toLinearMap ∘ₗ LocalizedModule.map S e₀.toLinearMap by
      have hbij : Function.Bijective (eS.toLinearMap ∘ₗ ψ₀) := hcomp ▸ isoLoc.bijective.comp
        (IsLocalizedModule.mapEquiv S (LocalizedModule.mkLinearMap S _)
          (LocalizedModule.mkLinearMap S _) (Localization S) e₀).bijective
      exact (Function.Bijective.of_comp_iff' eS.bijective _).mp hbij
    ext p m; induction p using LocalizedModule.induction_on with | h x s => ?_
    rcases (Ext.mk₀_bijective N M).2 x with ⟨f, rfl⟩
    have hmk : LocalizedModule.mk (e₀.toLinearMap (Ext.mk₀ f)) s =
        Localization.mk 1 s • LocalizedModule.mkLinearMap S (N →ₗ[R] M) (e₀ (Ext.mk₀ f)) := by
      rw [LinearEquiv.coe_toLinearMap, LocalizedModule.mkLinearMap_apply,
        LocalizedModule.mk_smul_mk,
        one_smul, mul_one]
    change eS (ψ₀ (LocalizedModule.mk (Ext.mk₀ f) s)) m =
      isoLoc (LocalizedModule.map S e₀.toLinearMap (LocalizedModule.mk (Ext.mk₀ f) s)) m
    rw [show ψ₀ (LocalizedModule.mk (Ext.mk₀ f) s) =
        Localization.mk 1 s • (Ext.mk₀ f).mapExactFunctor F from rfl,
      LocalizedModule.map_mk, hmk, map_smul, map_smul, Ext.mapExactFunctor_mk₀,
      LinearMap.smul_apply, LinearMap.smul_apply]
    congr 1
    have hf0 : Ext.linearEquiv₀ (R := R) (Ext.mk₀ f) = f :=
      (Ext.mk₀_bijective N M).1 (Ext.mk₀_linearEquiv₀_apply (R := R) (Ext.mk₀ f))
    have hfS : Ext.linearEquiv₀ (R := Localization S) (Ext.mk₀ (F.map f)) = F.map f :=
      (Ext.mk₀_bijective (F.obj N) (F.obj M)).1
        (Ext.mk₀_linearEquiv₀_apply (R := Localization S) (Ext.mk₀ (F.map f)))
    have heS : eS (Ext.mk₀ (F.map f)) = (ModuleCat.localizedModuleMap S f).hom := by
      change ModuleCat.homLinearEquiv (S := Localization S)
          (Ext.linearEquiv₀ (R := Localization S) (Ext.mk₀ (F.map f))) =
        (ModuleCat.localizedModuleMap S f).hom
      rw [hfS]; rfl
    have hiso : isoLoc (LocalizedModule.mkLinearMap S (N →ₗ[R] M) (e₀ (Ext.mk₀ f))) =
        locMap f.hom := by simp [isoLoc, e₀, hf0]
    rw [heS, hiso]; rfl
  | succ i ih =>
    obtain ⟨P, _, _, _, _, g, surjg⟩ := Module.exists_finite_presentation R N
    let T := g.shortComplexKer
    have hT : T.ShortExact := LinearMap.shortExact_shortComplexKer surjg
    have projP : Projective T.X₂ := ModuleCat.projective_of_categoryTheory_projective T.X₂
    let TS := T.map F
    have hTS : TS.ShortExact := hT.map_of_exact F
    have projPS : Projective TS.X₂ := F.projective_obj_of_projective projP
    let α : Ext T.X₂ M i →ₗ[R] Ext T.X₁ M i := Ext.precompOfLinear (Ext.mk₀ T.f) R M (zero_add i)
    let β : Ext T.X₁ M i →ₗ[R] Ext N M (i + 1) :=
      Ext.precompOfLinear hT.extClass R M (add_comm 1 i)
    have hαβ : Function.Exact α β := (ShortComplex.ab_exact_iff_function_exact _).mp
      (Ext.contravariant_sequence_exact₁' hT M i (i + 1) (add_comm 1 i))
    let f₁ := LocalizedModule.map S α; let f₂ := LocalizedModule.map S β
    have hf₁₂ : Function.Exact f₁ f₂ := IsLocalizedModule.map_exact S
      (LocalizedModule.mkLinearMap S _) (LocalizedModule.mkLinearMap S _)
      (LocalizedModule.mkLinearMap S _) α β hαβ
    let g₁ : Ext TS.X₂ (F.obj M) i →ₗ[Localization S] Ext TS.X₁ (F.obj M) i :=
      Ext.precompOfLinear (Ext.mk₀ TS.f) (Localization S) (F.obj M) (zero_add i)
    let g₂ : Ext TS.X₁ (F.obj M) i →ₗ[Localization S] Ext (F.obj N) (F.obj M) (i + 1) :=
      Ext.precompOfLinear hTS.extClass (Localization S) (F.obj M) (add_comm 1 i)
    have hg₁₂ : Function.Exact g₁ g₂ := (ShortComplex.ab_exact_iff_function_exact _).mp
      (Ext.contravariant_sequence_exact₁' hTS (F.obj M) i (i + 1) (add_comm 1 i))
    refine AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact
      f₁.toAddMonoidHom f₂.toAddMonoidHom g₁.toAddMonoidHom g₂.toAddMonoidHom
      (localizedModuleToExtLinearMap S T.X₂ M i).toAddMonoidHom
      (localizedModuleToExtLinearMap S T.X₁ M i).toAddMonoidHom
      (localizedModuleToExtLinearMap S N M (i + 1)).toAddMonoidHom ?_ ?_ hf₁₂ hg₁₂
      (ih T.X₂).surjective (ih T.X₁)
      (LocalizedModule.map_surjective S β (precomp_extClass_surjective_of_projective_X₂ M hT i))
      (precomp_extClass_surjective_of_projective_X₂ (F.obj M) hTS i)
    · refine AddMonoidHom.ext fun p ↦ ?_
      change g₁ (localizedModuleToExtLinearMap S T.X₂ M i p) =
        localizedModuleToExtLinearMap S T.X₁ M i (f₁ p)
      induction p using LocalizedModule.induction_on with | h x s => ?_
      rw [localizedModuleToExtLinearMap_mk, LocalizedModule.map_mk,
        localizedModuleToExtLinearMap_mk]
      change (Ext.mk₀ TS.f).comp (Localization.mk 1 s • x.mapExactFunctor F) (zero_add i) =
        Localization.mk 1 s • ((Ext.mk₀ T.f).comp x (zero_add i)).mapExactFunctor F
      rw [Ext.comp_smul, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]; rfl
    · refine AddMonoidHom.ext fun p ↦ ?_
      change g₂ (localizedModuleToExtLinearMap S T.X₁ M i p) =
        localizedModuleToExtLinearMap S N M (i + 1) (f₂ p)
      induction p using LocalizedModule.induction_on with | h x s => ?_
      rw [localizedModuleToExtLinearMap_mk, LocalizedModule.map_mk,
        localizedModuleToExtLinearMap_mk]
      change hTS.extClass.comp (Localization.mk 1 s • x.mapExactFunctor F) (add_comm 1 i) =
        Localization.mk 1 s • (hT.extClass.comp x (add_comm 1 i)).mapExactFunctor F
      rw [Ext.comp_smul, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]

/-- **Localization of `Ext` for finitely generated first argument.** Over a Noetherian ring `R`,
for finitely generated `N`, arbitrary `M`, multiplicative submonoid `S ≤ R`, and `i : ℕ`,
localization induces a `Localization S`-linear equivalence between `LocalizedModule S (Ext N M i)`
and `Ext ((localizedModuleFunctor S).obj N) ((localizedModuleFunctor S).obj M) i`. -/
noncomputable def localizedModuleExtLinearEquiv [IsNoetherianRing R] (S : Submonoid R)
    (N M : ModuleCat.{v} R) [Module.Finite R N] (i : ℕ) :
    LocalizedModule S (Ext N M i) ≃ₗ[Localization S]
      Ext ((ModuleCat.localizedModuleFunctor.{v} S).obj N)
        ((ModuleCat.localizedModuleFunctor.{v} S).obj M) i :=
  LinearEquiv.ofBijective (localizedModuleToExtLinearMap S N M i)
    (bijective_localizedModuleToExtLinearMap S N M i)

/-- Explicit underlying linear map of `ModuleCat.localizedModuleExtLinearEquiv`. -/
theorem localizedModuleExtLinearEquiv_def [IsNoetherianRing R] (S : Submonoid R)
    (N M : ModuleCat.{v} R) [Module.Finite R N] (i : ℕ) :
    (localizedModuleExtLinearEquiv S N M i).toLinearMap = localizedModuleToExtLinearMap S N M i :=
  rfl

/-- Explicit evaluation of `ModuleCat.localizedModuleExtLinearEquiv` on fractions. -/
@[simp, grind =]
theorem localizedModuleExtLinearEquiv_mk [IsNoetherianRing R] (S : Submonoid R)
    (N M : ModuleCat.{v} R) [Module.Finite R N] (i : ℕ) (x : Ext N M i) (s : S) :
    localizedModuleExtLinearEquiv S N M i (LocalizedModule.mk x s) =
      Localization.mk 1 s • x.mapExactFunctor (ModuleCat.localizedModuleFunctor.{v} S) := rfl

/-- Evaluating `ModuleCat.localizedModuleExtLinearEquiv` along `LocalizedModule.mkLinearMap`
recovers `Ext.mapExactFunctor (ModuleCat.localizedModuleFunctor S)`. -/
@[grind =]
theorem localizedModuleExtLinearEquiv_mkLinearMap [IsNoetherianRing R] (S : Submonoid R)
    (N M : ModuleCat.{v} R) [Module.Finite R N] (i : ℕ) (x : Ext N M i) :
    localizedModuleExtLinearEquiv S N M i (LocalizedModule.mkLinearMap S (Ext N M i) x) =
      x.mapExactFunctor (ModuleCat.localizedModuleFunctor.{v} S) :=
  localizedModuleToExtLinearMap_mkLinearMap S N M i x

/-- The inverse of `ModuleCat.localizedModuleExtLinearEquiv` sends
`x.mapExactFunctor (ModuleCat.localizedModuleFunctor S)` back to `LocalizedModule.mk x 1`. -/
@[simp, grind =]
theorem localizedModuleExtLinearEquiv_symm_mapExactFunctor [IsNoetherianRing R] (S : Submonoid R)
    (N M : ModuleCat.{v} R) [Module.Finite R N] (i : ℕ) (x : Ext N M i) :
    (localizedModuleExtLinearEquiv S N M i).symm
      (x.mapExactFunctor (ModuleCat.localizedModuleFunctor.{v} S)) = LocalizedModule.mk x 1 := by
  apply (localizedModuleExtLinearEquiv S N M i).injective
  rw [LinearEquiv.apply_symm_apply, ← LocalizedModule.mkLinearMap_apply]
  exact (localizedModuleToExtLinearMap_mkLinearMap S N M i x).symm

/-- Over a Noetherian ring `R`, for finite `N` and arbitrary `M`, vanishing of `Ext N M i` is
preserved under localization at any multiplicative submonoid `S`. -/
theorem subsingleton_ext_localizedModule_of_subsingleton [IsNoetherianRing R] (S : Submonoid R)
    {N M : ModuleCat.{v} R} [Module.Finite R N] {i : ℕ} (h : Subsingleton (Ext N M i)) :
    Subsingleton (Ext (N.localizedModule S) (M.localizedModule S) i) := by
  rw [← localizedModuleFunctor_obj, ← localizedModuleFunctor_obj]
  exact (localizedModuleExtLinearEquiv S N M i).symm.toEquiv.subsingleton

/-- Over a Noetherian ring `R`, for finite `N` and arbitrary `M`, if `S` meets
`Module.annihilator R N`, then `Ext (N.localizedModule S) (M.localizedModule S) i` vanishes. -/
theorem subsingleton_ext_localizedModule_of_mem_annihilator_left [IsNoetherianRing R]
    (S : Submonoid R) {N M : ModuleCat.{v} R} [Module.Finite R N] {r : R} (hrS : r ∈ S)
    (hrN : r ∈ Module.annihilator R N) (i : ℕ) :
    Subsingleton (Ext (N.localizedModule S) (M.localizedModule S) i) := by
  rw [← localizedModuleFunctor_obj, ← localizedModuleFunctor_obj]
  have : Subsingleton (LocalizedModule S (Ext N M i)) := subsingleton_of_forall_eq 0 fun p ↦ by
    induction p using LocalizedModule.induction_on with | h x s => ?_
    rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
    exact ⟨⟨r, hrS⟩, by simp only [Submonoid.smul_def, smul_zero, one_smul,
      Ext.smul_eq_zero_of_mem_annihilator_left hrN]⟩
  exact (localizedModuleExtLinearEquiv S N M i).symm.toEquiv.subsingleton

/-- Over a Noetherian ring `R`, if a maximal ideal `m` annihilates a finite `R`-module `N`, then
any nontrivial `Ext N M i` remains nontrivial after localizing at `m.primeCompl`. -/
theorem nontrivial_ext_localizedModule_of_le_annihilator_left [IsNoetherianRing R]
    {m : Ideal R} [hm_max : m.IsMaximal] {N M : ModuleCat.{v} R} [Module.Finite R N]
    (hm : m ≤ Module.annihilator R N) {i : ℕ} (h : Nontrivial (Ext N M i)) :
    Nontrivial (Ext (N.localizedModule m.primeCompl) (M.localizedModule m.primeCompl) i) := by
  rw [← localizedModuleFunctor_obj, ← localizedModuleFunctor_obj]
  obtain ⟨x, hx⟩ := exists_ne (0 : Ext N M i)
  have : Nontrivial (LocalizedModule m.primeCompl (Ext N M i)) :=
    ⟨⟨LocalizedModule.mk x 1, 0, fun h0 ↦ by
      rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at h0
      obtain ⟨u, hu⟩ := h0
      simp only [Submonoid.smul_def, one_smul, smul_zero] at hu
      have htop : m ⊔ Ideal.span {(u : R)} = ⊤ := by
        by_contra hne
        have hu_mem : (u : R) ∈ m ⊔ Ideal.span {(u : R)} :=
          Ideal.mem_sup_right (Ideal.mem_span_singleton_self (u : R))
        rw [← hm_max.eq_of_le hne le_sup_left] at hu_mem; exact u.property hu_mem
      obtain ⟨a, ham, b, hbu, hab⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : (1 : R) ∈ _)
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hbu
      have hx1 : x = (a + c * (u : R)) • x := by rw [hab, one_smul]
      rw [add_smul, mul_smul, hu, Ext.smul_eq_zero_of_mem_annihilator_left (hm ham),
        smul_zero, add_zero] at hx1
      exact hx hx1⟩⟩
  exact (localizedModuleExtLinearEquiv m.primeCompl N M i).symm.toEquiv.nontrivial

/-- Over a Noetherian ring `R`, for finite `N` and arbitrary `M`, `Ext N M i` vanishes if and only
if its localization at every maximal ideal `m ∈ MaximalSpectrum R` vanishes. -/
theorem subsingleton_ext_iff_forall_maximal [IsNoetherianRing R] (N M : ModuleCat.{v} R)
    [Module.Finite R N] (i : ℕ) :
    Subsingleton (Ext N M i) ↔
      ∀ m : MaximalSpectrum R, Subsingleton
        (Ext (N.localizedModule m.asIdeal.primeCompl) (M.localizedModule m.asIdeal.primeCompl) i) :=
  ⟨fun h m ↦ subsingleton_ext_localizedModule_of_subsingleton m.asIdeal.primeCompl h,
    fun h ↦ Module.subsingleton_of_localization_maximal (R := R)
      (fun p ↦ LocalizedModule p.primeCompl (Ext N M i))
      (fun p ↦ LocalizedModule.mkLinearMap p.primeCompl (Ext N M i)) fun p hp ↦ by
        have := h ⟨p, hp⟩
        rw [← localizedModuleFunctor_obj, ← localizedModuleFunctor_obj] at this
        exact (localizedModuleExtLinearEquiv p.primeCompl N M i).toEquiv.subsingleton⟩

/-- Over a Noetherian ring `R`, for finite `N` and arbitrary `M`, `Ext N M i` vanishes if and only
if its localization at every prime ideal `p ∈ PrimeSpectrum R` vanishes. -/
theorem subsingleton_ext_iff_forall_prime [IsNoetherianRing R] (N M : ModuleCat.{v} R)
    [Module.Finite R N] (i : ℕ) :
    Subsingleton (Ext N M i) ↔
      ∀ p : PrimeSpectrum R, Subsingleton
        (Ext (N.localizedModule p.asIdeal.primeCompl) (M.localizedModule p.asIdeal.primeCompl) i) :=
  ⟨fun h p ↦ subsingleton_ext_localizedModule_of_subsingleton p.asIdeal.primeCompl h,
    fun h ↦ (subsingleton_ext_iff_forall_maximal N M i).mpr fun m ↦
      h ⟨m.asIdeal, m.isMaximal.isPrime⟩⟩

/-- Over a Noetherian ring `R`, for finite `N` and arbitrary `M`, localization at any multiplicative
submonoid `S` cannot decrease relative depth. -/
theorem depth_le_depth_localizedModule [IsNoetherianRing R] (S : Submonoid R)
    (N M : ModuleCat.{v} R) [Module.Finite R N] :
    N.depth M ≤ (N.localizedModule S).depth (M.localizedModule S) :=
  le_sSup fun _ hi ↦ subsingleton_ext_localizedModule_of_subsingleton S
    (subsingleton_ext_of_lt_depth hi)

/-- Over a Noetherian ring `R`, for finite `N` and arbitrary `M`, `N.depth M` equals the infimum of
localized relative depths over all `m ∈ MaximalSpectrum R`. -/
theorem depth_eq_iInf_maximal [IsNoetherianRing R] (N M : ModuleCat.{v} R) [Module.Finite R N] :
    N.depth M = ⨅ m : MaximalSpectrum R,
      (N.localizedModule m.asIdeal.primeCompl).depth (M.localizedModule m.asIdeal.primeCompl) := by
  refine eq_of_forall_le_iff fun n ↦ ?_
  have hle {A : Type u} [CommRing A] [Small.{v} A] (X Y : ModuleCat.{v} A) :
      n ≤ X.depth Y ↔ ∀ i : ℕ, (i : ℕ∞) < n → Subsingleton (Ext X Y i) :=
    ⟨fun hn _ hi ↦ subsingleton_ext_of_lt_depth (hi.trans_le hn), fun hn ↦ le_sSup hn⟩
  simp_rw [le_iInf_iff, hle, subsingleton_ext_iff_forall_maximal]
  exact ⟨fun h m i hi ↦ h i hi m, fun h i hi m ↦ h m i hi⟩

/-- Over a Noetherian ring `R`, for finite `N` and arbitrary `M`, `N.depth M` equals the infimum of
localized relative depths over all `p ∈ PrimeSpectrum R`. -/
theorem depth_eq_iInf_prime [IsNoetherianRing R] (N M : ModuleCat.{v} R) [Module.Finite R N] :
    N.depth M = ⨅ p : PrimeSpectrum R,
      (N.localizedModule p.asIdeal.primeCompl).depth (M.localizedModule p.asIdeal.primeCompl) := by
  refine eq_of_forall_le_iff fun n ↦ ?_
  have hle {A : Type u} [CommRing A] [Small.{v} A] (X Y : ModuleCat.{v} A) :
      n ≤ X.depth Y ↔ ∀ i : ℕ, (i : ℕ∞) < n → Subsingleton (Ext X Y i) :=
    ⟨fun hn _ hi ↦ subsingleton_ext_of_lt_depth (hi.trans_le hn), fun hn ↦ le_sSup hn⟩
  simp_rw [le_iInf_iff, hle, subsingleton_ext_iff_forall_prime]
  exact ⟨fun h p i hi ↦ h i hi p, fun h i hi p ↦ h p i hi⟩

end LocalizationExt
end ModuleCat

namespace Ideal

/-- The principal ideal `(2)` in `ℤ` is maximal. -/
scoped instance instIsMaximalSpanTwoInt : (Ideal.span {(2 : ℤ)}).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨by rw [Ideal.mem_span_singleton]; omega, fun J x hIJ hx2 hxJ ↦ ?_⟩
  have hndvd : ¬ (2 : ℤ) ∣ x := by simpa only [Ideal.mem_span_singleton] using hx2
  exact (by omega : x - 2 * (x / 2) = 1) ▸
    J.sub_mem hxJ (hIJ (Ideal.mem_span_singleton.mpr (dvd_mul_right 2 (x / 2))))

/-- The principal ideal `(3)` in `ℤ` is maximal. -/
scoped instance instIsMaximalSpanThreeInt : (Ideal.span {(3 : ℤ)}).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨by rw [Ideal.mem_span_singleton]; omega, fun J x hIJ hx3 hxJ ↦ ?_⟩
  have hndvd : ¬ (3 : ℤ) ∣ x := by simpa only [Ideal.mem_span_singleton] using hx3
  rcases (by omega : x - 3 * (x / 3) = 1 ∨ 3 * (x / 3 + 1) - x = 1) with h1 | h2
  · exact h1 ▸ J.sub_mem hxJ (hIJ (Ideal.mem_span_singleton.mpr (dvd_mul_right 3 _)))
  · exact h2 ▸ J.sub_mem (hIJ (Ideal.mem_span_singleton.mpr (dvd_mul_right 3 _))) hxJ

end Ideal

namespace ModuleCat
section IntWitnesses
open scoped Ideal

private lemma span_two_le_annihilator_quotient_span_two_int :
    Ideal.span {(2 : ℤ)} ≤ Module.annihilator ℤ (ModuleCat.of ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)})) := by
  rw [Ideal.span_singleton_le_iff_mem, Module.mem_annihilator]
  intro q; induction q using Submodule.Quotient.induction_on with | H z => ?_
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero,
    Ideal.mem_span_singleton]
  exact dvd_mul_right 2 z

/-- Over `ℤ`, `Ext (ℤ ⧸ (2)) ℤ 0` vanishes because `ℤ` is `2`-torsion-free. -/
theorem subsingleton_ext_quotient_span_two_int_zero :
    Subsingleton (Ext (ModuleCat.of ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)})) (ModuleCat.of ℤ ℤ) 0) := by
  refine (Ext.linearEquiv₀ (R := ℤ).trans ModuleCat.homLinearEquiv).toEquiv.subsingleton_congr.mpr
    (subsingleton_of_forall_eq 0 fun f ↦ LinearMap.ext fun x ↦ ?_)
  induction x using Submodule.Quotient.induction_on with | H z => ?_
  have hmk : (2 : ℤ) • (Submodule.Quotient.mk z : ℤ ⧸ Ideal.span {(2 : ℤ)}) = 0 := by
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right 2 z))
  have h0 : (2 : ℤ) * (f (Submodule.Quotient.mk z) : ℤ) = 0 := by
    change (2 : ℤ) • f (Submodule.Quotient.mk z) = 0; rw [← map_smul, hmk, map_zero]
  exact (mul_eq_zero.mp h0).resolve_left (by decide)

/-- Over `ℤ`, `Ext (ℤ ⧸ (2)) ℤ 1` is nontrivial, witnessed by `0 → ℤ → ℤ → ℤ ⧸ (2) → 0`. -/
theorem nontrivial_ext_quotient_span_two_int_one :
    Nontrivial (Ext (ModuleCat.of ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)})) (ModuleCat.of ℤ ℤ) 1) := by
  let M : ModuleCat ℤ := ModuleCat.of ℤ ℤ
  let N : ModuleCat ℤ := ModuleCat.of ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)})
  let f : M ⟶ M := ModuleCat.ofHom (LinearMap.lsmul ℤ ℤ (2 : ℤ))
  let g : M ⟶ N := ModuleCat.ofHom (Ideal.span {(2 : ℤ)}).mkQ
  have hfg : f ≫ g = 0 := ModuleCat.hom_ext <| LinearMap.ext fun z ↦
    (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right 2 z))
  let T : ShortComplex (ModuleCat ℤ) := ShortComplex.mk f g hfg
  have hexact : T.Exact := T.moduleCat_exact_iff.mpr fun z hz ↦ by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero _).mp hz)
    exact ⟨c, rfl⟩
  have hT : T.ShortExact :=
    { exact := hexact
      mono_f := (ModuleCat.mono_iff_injective f).mpr (mul_right_injective₀ (by decide))
      epi_g := (ModuleCat.epi_iff_surjective g).mpr (Submodule.mkQ_surjective _) }
  refine ⟨⟨hT.extClass, 0, fun hext0 ↦ ?_⟩⟩
  have hzero : hT.extClass.comp (Ext.mk₀ (𝟙 M)) (add_zero 1) = 0 := by rw [hext0, Ext.zero_comp]
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hT M (Ext.mk₀ (𝟙 M)) (add_zero 1) hzero
  obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective M M).2 y
  rw [Ext.mk₀_comp_mk₀] at hy
  have hcomp : f ≫ φ = 𝟙 M := (Ext.mk₀_bijective M M).1 hy
  let k : ℤ := Hom.hom φ (1 : ℤ)
  have heval : 2 * k = 1 := calc
    2 * k = Hom.hom φ ((2 : ℤ) • (1 : ℤ)) := ((Hom.hom φ).map_smul (2 : ℤ) (1 : ℤ)).symm
    _ = Hom.hom (f ≫ φ) (1 : ℤ) := rfl
    _ = Hom.hom (𝟙 M) (1 : ℤ) := congrArg (fun ψ ↦ Hom.hom ψ (1 : ℤ)) hcomp
    _ = 1 := rfl
  omega

/-- Over `ℤ`, the relative module depth of `ℤ` with respect to `ℤ ⧸ (2)` equals `1`. -/
theorem depth_quotient_span_two_int :
    (ModuleCat.of ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)})).depth (ModuleCat.of ℤ ℤ) = 1 :=
  (depth_eq_iff _ _ 1).mpr ⟨nontrivial_ext_quotient_span_two_int_one, fun _ hi ↦
    Nat.lt_one_iff.mp hi ▸ subsingleton_ext_quotient_span_two_int_zero⟩

/-- Localizing `N = ℤ ⧸ (2)` and `M = ℤ` at `(3).primeCompl` kills `Ext` in every degree `i`. -/
theorem subsingleton_ext_localizedModule_quotient_span_two_primeCompl_three_int (i : ℕ) :
    Subsingleton (Ext ((ModuleCat.of ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)})).localizedModule
        (Ideal.span {(3 : ℤ)}).primeCompl)
      ((ModuleCat.of ℤ ℤ).localizedModule (Ideal.span {(3 : ℤ)}).primeCompl) i) :=
  subsingleton_ext_localizedModule_of_mem_annihilator_left (Ideal.span {(3 : ℤ)}).primeCompl
    (by rw [Ideal.mem_primeCompl_iff, Ideal.mem_span_singleton]; omega)
    (span_two_le_annihilator_quotient_span_two_int (Ideal.mem_span_singleton_self 2)) i

/-- Localizing `N = ℤ ⧸ (2)` and `M = ℤ` at `(3).primeCompl` raises relative depth to `⊤`. -/
theorem depth_localizedModule_quotient_span_two_primeCompl_three_int :
    ((ModuleCat.of ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)})).localizedModule
        (Ideal.span {(3 : ℤ)}).primeCompl).depth
      ((ModuleCat.of ℤ ℤ).localizedModule (Ideal.span {(3 : ℤ)}).primeCompl) = ⊤ :=
  (depth_eq_top_iff _ _).mpr
    subsingleton_ext_localizedModule_quotient_span_two_primeCompl_three_int

/-- Localizing `N = ℤ ⧸ (2)` and `M = ℤ` at `(2).primeCompl` preserves nontriviality of `Ext^1`. -/
theorem nontrivial_ext_localizedModule_quotient_span_two_primeCompl_two_int_one :
    Nontrivial (Ext ((ModuleCat.of ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)})).localizedModule
        (Ideal.span {(2 : ℤ)}).primeCompl)
      ((ModuleCat.of ℤ ℤ).localizedModule (Ideal.span {(2 : ℤ)}).primeCompl) 1) :=
  nontrivial_ext_localizedModule_of_le_annihilator_left
    span_two_le_annihilator_quotient_span_two_int nontrivial_ext_quotient_span_two_int_one

/-- Localizing `N = ℤ ⧸ (2)` and `M = ℤ` at `(2).primeCompl` preserves relative depth `1`. -/
theorem depth_localizedModule_quotient_span_two_primeCompl_two_int :
    ((ModuleCat.of ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)})).localizedModule
        (Ideal.span {(2 : ℤ)}).primeCompl).depth
      ((ModuleCat.of ℤ ℤ).localizedModule (Ideal.span {(2 : ℤ)}).primeCompl) = 1 :=
  (depth_eq_iff _ _ 1).mpr
    ⟨nontrivial_ext_localizedModule_quotient_span_two_primeCompl_two_int_one, fun _ hi ↦
      Nat.lt_one_iff.mp hi ▸ subsingleton_ext_localizedModule_of_subsingleton
        (Ideal.span {(2 : ℤ)}).primeCompl subsingleton_ext_quotient_span_two_int_zero⟩

end IntWitnesses
end ModuleCat
