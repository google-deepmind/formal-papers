module

public import PaperLib.RepresentationTheory.TauTilting.AnnihilatorQuotient

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Artinian.Ring
import TauCeti.Algebra.Category.ModuleCat.KrullSchmidt
import TauCeti.Algebra.Module.Projective.Schanuel
import TauCeti.RingTheory.KrullSchmidt.Indecomposable
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Annihilator Quotient Reduction for Minimal Left Approximations

Given a finite-dimensional `k`-algebra `Λ`, a finite-dimensional `Λ`-module `U` generating a
torsion class `W = Fac(U) = Fac(M)` with `M` basic and `Ext^1_Λ(M, W) = 0`, and minimal left
`W`-approximations `f_t : P_t ⟶ T_t` of the indecomposable projective `Λ`-modules, this module
passes to the faithful quotient algebra `Λ / ann_Λ(U)` to prove that the number of pairwise
non-isomorphic indecomposable summands `P₀ a` of `⨁_{T_t ≠ 0} P_t` is bounded above by
`numIndecSummands M`.

## Main declarations

* `ModuleCat.numIndecSummands_le_of_faithful_quotient`: bounds the number of pairwise
  non-isomorphic indecomposable projective summands with `T_t ≠ 0` by `numIndecSummands M` via the
  annihilator quotient algebra `Λ / ann_Λ(U)`.

## References

* Peigen Cao, *Modules determined by their Newton polytopes*, arXiv:2501.07310 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace ModuleCat

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti PaperLib.ModuleCat
open scoped ModuleCat ZeroObject

universe u

section FaithfulQuotientHelpers

attribute [local instance] ModuleCat.moduleOfAlgebraModule
  ModuleCat.isScalarTower_of_algebra_moduleCat

private lemma isSuperfluous_prod_fq {R : Type u} [Ring R] {A B : Type u}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {KA : Submodule R A} {KB : Submodule R B}
    (hA : TauCeti.IsSuperfluous KA) (hB : TauCeti.IsSuperfluous KB) :
    TauCeti.IsSuperfluous (KA.prod KB) := by
  rw [TauCeti.isSuperfluous_iff]; intro L hL
  have hprod : KA.prod KB = KA.map (LinearMap.inl R A B) ⊔ KB.map (LinearMap.inr R A B) := by
    ext ⟨a, b⟩
    simp only [Submodule.mem_prod, Submodule.mem_sup, Submodule.mem_map, LinearMap.inl_apply,
      LinearMap.inr_apply]
    refine ⟨fun ⟨ha, hb⟩ ↦ ⟨(a, 0), ⟨a, ha, rfl⟩, (0, b), ⟨b, hb, rfl⟩, by ext <;> simp⟩,
      fun ⟨_, ⟨a', ha', rfl⟩, _, ⟨b', hb', rfl⟩, h⟩ ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ : a' = a ∧ b' = b := by simpa using Prod.ext_iff.mp h
    exact ⟨ha', hb'⟩
  have hL1 : KA.map (LinearMap.inl R A B) ⊔ (KB.map (LinearMap.inr R A B) ⊔ L) = ⊤ := by
    rwa [← sup_assoc, ← hprod]
  exact (hB.map (LinearMap.inr R A B)).eq_top_of_sup_eq_top
    ((hA.map (LinearMap.inl R A B)).eq_top_of_sup_eq_top hL1)

/-- Along a short exact sequence `0 ⟶ P₀ ⟶ T ⟶ C ⟶ 0` of finitely generated modules over an
Artinian ring with `P₀` projective,
`deltaVector Pfam P₀ = deltaVector Pfam T - deltaVector Pfam C`. -/
private lemma deltaVector_eq_sub_of_shortExact_projective {R : Type u} [Ring R] [IsArtinianRing R]
    {n : ℕ} (Pfam : Fin n → ModuleCat.{u} R)
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
    [Module.Finite R S.X₁] [Module.Finite R S.X₂] [Module.Finite R S.X₃] [Projective S.X₁] :
    deltaVector Pfam S.X₁ = deltaVector Pfam S.X₂ - deltaVector Pfam S.X₃ := by
  classical
  have : Module.Projective R S.X₁ := ModuleCat.projective_of_module_projective S.X₁
  have : Module.FinitePresentation R S.X₂ := Module.finitePresentation_of_finite R S.X₂
  have : Module.FinitePresentation R S.X₃ := Module.finitePresentation_of_finite R S.X₃
  let presT := FiniteProjectivePresentation.minimal (M := S.X₂)
  let presC := FiniteProjectivePresentation.minimal (M := S.X₃)
  have hminT := FiniteProjectivePresentation.isMinimal_minimal (M := S.X₂)
  have hminC := FiniteProjectivePresentation.isMinimal_minimal (M := S.X₃)
  let _ : Module.Finite R presT.P₀ := presT.finite₀
  let _ : Module.Projective R presT.P₀ := presT.projective₀
  let _ : Module.Finite R presT.P₁ := presT.finite₁
  let _ : Module.Projective R presT.P₁ := presT.projective₁
  let _ : Module.Finite R presC.P₀ := presC.finite₀
  let _ : Module.Projective R presC.P₀ := presC.projective₀
  let _ : Module.Finite R presC.P₁ := presC.finite₁
  let _ : Module.Projective R presC.P₁ := presC.projective₁
  obtain ⟨liftC, hliftC⟩ := Module.projective_lifting_property S.g.hom presC.π
    ((ModuleCat.epi_iff_surjective S.g).mp hS.epi_g)
  let π' : (S.X₁ × presC.P₀) →ₗ[R] S.X₂ :=
    S.f.hom.comp (LinearMap.fst R S.X₁ presC.P₀) +
      liftC.comp (LinearMap.snd R S.X₁ presC.P₀)
  have hπ'_surj : Function.Surjective π' := fun t ↦ by
    obtain ⟨y, hy⟩ := presC.surjective (S.g.hom t)
    have hgt : S.g.hom (t - liftC y) = 0 := by
      rw [map_sub, ← LinearMap.comp_apply, hliftC, hy, sub_self]
    obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff S).mp hS.exact (t - liftC y) hgt
    refine ⟨(x, y), ?_⟩
    change S.f.hom x + liftC y = t
    rw [hx, sub_add_cancel]
  have hex_x : ∀ r : presC.P₁, ∃ x : S.X₁, S.f.hom x = - liftC (presC.p r) := fun r ↦ by
    have hmem : presC.p r ∈ LinearMap.ker presC.π :=
      (LinearMap.exact_iff.mp presC.exact) ▸ LinearMap.mem_range_self presC.p r
    have hgr : S.g.hom (- liftC (presC.p r)) = 0 := by
      rw [map_neg, ← LinearMap.comp_apply, hliftC, LinearMap.mem_ker.mp hmem, neg_zero]
    exact (ShortComplex.moduleCat_exact_iff S).mp hS.exact _ hgr
  choose xOf hxOf using hex_x
  have hf_inj : Function.Injective S.f.hom := (ModuleCat.mono_iff_injective S.f).mp hS.mono_f
  let xLin : presC.P₁ →ₗ[R] S.X₁ :=
    { toFun := xOf,
      map_add' := fun r₁ r₂ ↦ hf_inj <| by
        rw [map_add, hxOf, hxOf, hxOf, map_add, map_add, neg_add],
      map_smul' := fun c r ↦ hf_inj <| by
        rw [map_smul, hxOf, hxOf, map_smul, map_smul, smul_neg, RingHom.id_apply] }
  let g' : presC.P₁ →ₗ[R] LinearMap.ker π' :=
    { toFun := fun r ↦ ⟨(xLin r, presC.p r), by
        rw [LinearMap.mem_ker]
        change S.f.hom (xOf r) + liftC (presC.p r) = 0
        rw [hxOf r, neg_add_cancel]⟩,
      map_add' := fun r₁ r₂ ↦ Subtype.ext (Prod.ext (xLin.map_add r₁ r₂) (presC.p.map_add r₁ r₂)),
      map_smul' := fun c r ↦ Subtype.ext
        (Prod.ext (xLin.map_smul c r) (presC.p.map_smul c r)) }
  have hg'_surj : Function.Surjective g' := by
    rintro ⟨⟨x, y⟩, hxy⟩
    rw [LinearMap.mem_ker] at hxy
    change S.f.hom x + liftC y = 0 at hxy
    have hgy : presC.π y = 0 := by
      have h1 := congrArg S.g.hom hxy
      rw [map_add, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, S.zero, ModuleCat.hom_zero,
        LinearMap.zero_apply, zero_add, ← LinearMap.comp_apply, hliftC, map_zero] at h1
      exact h1
    have hy_rng : y ∈ LinearMap.range presC.p :=
      (LinearMap.exact_iff.mp presC.exact).symm ▸ (LinearMap.mem_ker.mpr hgy)
    obtain ⟨r, hr⟩ := hy_rng
    refine ⟨r, Subtype.ext (Prod.ext (hf_inj ?_) hr)⟩
    change S.f.hom (xOf r) = S.f.hom x
    rw [hxOf r, hr]
    exact (eq_neg_of_add_eq_zero_left hxy).symm
  have hg'_ker : LinearMap.ker g' = LinearMap.ker presC.p := by
    ext r; simp only [LinearMap.mem_ker, Subtype.ext_iff, Prod.ext_iff]
    refine ⟨fun h ↦ h.2, fun hr ↦ ⟨hf_inj ?_, hr⟩⟩
    change S.f.hom (xOf r) = S.f.hom 0
    rw [hxOf r, hr, map_zero, map_zero, neg_zero]
  have hg'_cov : TauCeti.IsProjectiveCover g' :=
    { projective := presC.projective₁,
      surjective := hg'_surj,
      isSuperfluous_ker := hg'_ker ▸ hminC.isSuperfluous_ker }
  obtain ⟨e₀, he₀⟩ := TauCeti.exists_linearEquiv_comp_fst_eq_comp_snd_comp
    (a := presT.π) (b := π')
    (by rw [LinearMap.range_eq_top.mpr presT.surjective, LinearMap.range_eq_top.mpr hπ'_surj])
  have hker_map :
      (LinearMap.ker (presT.π.comp (LinearMap.fst R presT.P₀ (S.X₁ × presC.P₀)))).map
        e₀.toLinearMap =
      LinearMap.ker (π'.comp (LinearMap.snd R presT.P₀ (S.X₁ × presC.P₀))) := by
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have h1 := LinearMap.congr_fun he₀ w
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h1
      rw [← h1, hw]
    · intro hv
      refine ⟨e₀.symm v, ?_, e₀.apply_symm_apply v⟩
      have h1 := LinearMap.congr_fun he₀ (e₀.symm v)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
          at h1
      rw [h1, hv]
  let eKerL : (LinearMap.ker presT.π × (S.X₁ × presC.P₀)) ≃ₗ[R]
      LinearMap.ker (presT.π.comp (LinearMap.fst R presT.P₀ (S.X₁ × presC.P₀))) :=
    { toFun := fun ⟨⟨u, hu⟩, v⟩ ↦ ⟨(u, v), hu⟩,
      invFun := fun ⟨⟨u, v⟩, huv⟩ ↦ ⟨⟨u, huv⟩, v⟩,
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl,
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl,
      map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  let eKerR : (presT.P₀ × LinearMap.ker π') ≃ₗ[R]
      LinearMap.ker (π'.comp (LinearMap.snd R presT.P₀ (S.X₁ × presC.P₀))) :=
    { toFun := fun ⟨u, ⟨v, hv⟩⟩ ↦ ⟨(u, v), hv⟩,
      invFun := fun ⟨⟨u, v⟩, huv⟩ ↦ ⟨u, ⟨v, huv⟩⟩,
      left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl,
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl,
      map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  let k₀ : (LinearMap.ker presT.π × (S.X₁ × presC.P₀)) ≃ₗ[R] (presT.P₀ × LinearMap.ker π') :=
    (eKerL.trans (e₀.ofSubmodules _ _ hker_map)).trans eKerR.symm
  let pT_cov : presT.P₁ →ₗ[R] LinearMap.ker presT.π :=
    presT.p.codRestrict (LinearMap.ker presT.π) fun r ↦ by
      have hmem : presT.p r ∈ LinearMap.ker presT.π :=
        (LinearMap.exact_iff.mp presT.exact) ▸ LinearMap.mem_range_self presT.p r
      exact LinearMap.mem_ker.mp hmem
  have hpT_surj : Function.Surjective pT_cov := by
    rintro ⟨y, hy⟩
    have hy_rng : y ∈ LinearMap.range presT.p :=
      (LinearMap.exact_iff.mp presT.exact).symm ▸ hy
    obtain ⟨r, hr⟩ := hy_rng
    exact ⟨r, Subtype.ext hr⟩
  have hpT_ker : LinearMap.ker pT_cov = LinearMap.ker presT.p := by
    ext r
    simp only [LinearMap.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero]
    rfl
  have hpT_cov : TauCeti.IsProjectiveCover pT_cov :=
    { projective := presT.projective₁,
      surjective := hpT_surj,
      isSuperfluous_ker := hpT_ker ▸ hminT.isSuperfluous_ker }
  let cov₁ : (presT.P₁ × (S.X₁ × presC.P₀)) →ₗ[R] (presT.P₀ × LinearMap.ker π') :=
    k₀.toLinearMap.comp (pT_cov.prodMap LinearMap.id)
  let cov₂ : (presT.P₀ × presC.P₁) →ₗ[R] (presT.P₀ × LinearMap.ker π') :=
    LinearMap.id.prodMap g'
  have hcov₁_ker : LinearMap.ker cov₁ = (LinearMap.ker pT_cov).prod ⊥ := by
    ext ⟨r, v⟩
    simp only [cov₁, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      EmbeddingLike.map_eq_zero_iff, LinearMap.prodMap_apply, LinearMap.id_coe, id_eq,
      Prod.mk_eq_zero, Submodule.mem_prod, Submodule.mem_bot]
  have hcov₂_ker : LinearMap.ker cov₂ = (⊥ : Submodule R presT.P₀).prod (LinearMap.ker g') := by
    ext ⟨u, r⟩
    simp only [cov₂, LinearMap.mem_ker, LinearMap.prodMap_apply, LinearMap.id_coe, id_eq,
      Prod.mk_eq_zero, Submodule.mem_prod, Submodule.mem_bot]
  have hcov₁ : TauCeti.IsProjectiveCover cov₁ :=
    { projective := inferInstance,
      surjective := k₀.surjective.comp (hpT_surj.prodMap Function.surjective_id),
      isSuperfluous_ker := hcov₁_ker ▸
        isSuperfluous_prod_fq hpT_cov.isSuperfluous_ker TauCeti.isSuperfluous_bot }
  have hcov₂ : TauCeti.IsProjectiveCover cov₂ :=
    { projective := inferInstance,
      surjective := Function.surjective_id.prodMap hg'_surj,
      isSuperfluous_ker := hcov₂_ker ▸
        isSuperfluous_prod_fq TauCeti.isSuperfluous_bot hg'_cov.isSuperfluous_ker }
  obtain ⟨eDom, _⟩ := hcov₁.exists_linearEquiv hcov₂
  let _ : IsNoetherian R presT.P₀ :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (TauCeti.isFiniteLength_of_finite R presT.P₀)).1
  let _ : IsArtinian R presT.P₀ :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (TauCeti.isFiniteLength_of_finite R presT.P₀)).2
  let _ : IsNoetherian R presT.P₁ :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (TauCeti.isFiniteLength_of_finite R presT.P₁)).1
  let _ : IsArtinian R presT.P₁ :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (TauCeti.isFiniteLength_of_finite R presT.P₁)).2
  let _ : IsNoetherian R presC.P₀ :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (TauCeti.isFiniteLength_of_finite R presC.P₀)).1
  let _ : IsArtinian R presC.P₀ :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (TauCeti.isFiniteLength_of_finite R presC.P₀)).2
  let _ : IsNoetherian R presC.P₁ :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (TauCeti.isFiniteLength_of_finite R presC.P₁)).1
  let _ : IsArtinian R presC.P₁ :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (TauCeti.isFiniteLength_of_finite R presC.P₁)).2
  let _ : IsNoetherian R S.X₁ :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (TauCeti.isFiniteLength_of_finite R S.X₁)).1
  let _ : IsArtinian R S.X₁ :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (TauCeti.isFiniteLength_of_finite R S.X₁)).2
  funext j
  have hmult := TauCeti.indecomposableMultiplicity_eq_of_linearEquiv (A := R) (N := Pfam j) eDom
  rw [TauCeti.indecomposableMultiplicity_prod, TauCeti.indecomposableMultiplicity_prod,
    TauCeti.indecomposableMultiplicity_prod] at hmult
  rw [deltaVector_projective Pfam S.X₁, Pi.sub_apply, deltaVector_def, deltaVector_def]
  change (TauCeti.indecomposableMultiplicity R S.X₁ (Pfam j) : ℤ) =
    ((TauCeti.indecomposableMultiplicity R presT.P₀ (Pfam j) : ℤ) -
      (TauCeti.indecomposableMultiplicity R presT.P₁ (Pfam j) : ℤ)) -
    ((TauCeti.indecomposableMultiplicity R presC.P₀ (Pfam j) : ℤ) -
      (TauCeti.indecomposableMultiplicity R presC.P₁ (Pfam j) : ℤ))
  omega

/-- Reducing a left `W`-approximation `f : P ⟶ T` with `P` projective and `T, coker f ∈ Fac(U)`
modulo `ann_Λ(U)` yields a short exact sequence `0 ⟶ P/ann(U)P ⟶ T ⟶ coker f ⟶ 0` in
`mod(AnnQuot U)`. -/
private lemma shortExact_annQuotMod_of_leftApprox {k : Type u} [Field k]
    {Λ : Type u} [Ring Λ] [Algebra k Λ]
    {W : ObjectProperty (ModuleCat.{u} Λ)}
    [W.IsClosedUnderQuotients]
    {U : ModuleCat.{u} Λ}
    (hWU : W U) (hW_eq_U : W = facClass k U)
    {P T : ModuleCat.{u} Λ} (f : P ⟶ T)
    [Projective P]
    (hWT : W T)
    (happrox : ∀ (Y : ModuleCat.{u} Λ), W Y → ∀ g : P ⟶ Y, ∃ h, f ≫ h = g) :
    let hTann : ∀ c ∈ annIdeal U, ∀ y : T, c • y = 0 :=
      ann_of_mem_facClass U T (hW_eq_U ▸ hWT)
    let hCann : ∀ c ∈ annIdeal U, ∀ y : (cokernel f : ModuleCat.{u} Λ), c • y = 0 :=
      ann_of_mem_facClass U (cokernel f) (hW_eq_U ▸ W.prop_of_epi (cokernel.π f) hWT)
    ∃ (fbar : annQuotMod U P ⟶ annModOf U T hTann)
      (pbar : annModOf U T hTann ⟶ annModOf U (cokernel f) hCann)
      (hfp : fbar ≫ pbar = 0),
      (ShortComplex.mk fbar pbar hfp).ShortExact := by
  classical
  dsimp only
  let Λbar := AnnQuot U
  let qΛ := annQuotHom U
  have hTann : ∀ c ∈ annIdeal U, ∀ y : T, c • y = 0 :=
    ann_of_mem_facClass U T (hW_eq_U ▸ hWT)
  have hCann : ∀ c ∈ annIdeal U, ∀ y : (cokernel f : ModuleCat.{u} Λ), c • y = 0 :=
    ann_of_mem_facClass U (cokernel f) (hW_eq_U ▸ W.prop_of_epi (cokernel.π f) hWT)
  let _ := instModuleAnnMod U T hTann
  let _ := instModuleAnnMod U (cokernel f) hCann
  let Pbar : ModuleCat.{u} Λbar := annQuotMod U P
  let Tbar : ModuleCat.{u} Λbar := annModOf U T hTann
  let Cbar : ModuleCat.{u} Λbar := annModOf U (cokernel f) hCann
  have hf_ker : quotByAnn U P ≤ LinearMap.ker f.hom := Submodule.span_le.mpr <| by
    rintro _ ⟨c, hc, y, rfl⟩
    refine LinearMap.mem_ker.mpr ?_
    rw [f.hom.map_smul]
    exact hTann c hc _
  let fbar : Pbar ⟶ Tbar := ModuleCat.ofHom
    { toFun := fun z ↦ ⟨Submodule.liftQ (quotByAnn U P) f.hom hf_ker z⟩,
      map_add' := fun z₁ z₂ ↦ AnnMod.ext (map_add _ z₁ z₂),
      map_smul' := fun (a : Λbar) z ↦ Quotient.inductionOn a fun c ↦
        Submodule.Quotient.induction_on (p := quotByAnn U P) z fun x ↦
          AnnMod.ext (f.hom.map_smul c x) }
  have hfbar_mono : Mono fbar := (ModuleCat.mono_iff_injective fbar).mpr fun z₁ z₂ hz ↦ by
    rw [← sub_eq_zero, ← (ConcreteCategory.hom fbar).map_sub] at hz
    rw [← sub_eq_zero]
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective (quotByAnn U P) (z₁ - z₂)
    rw [← hx] at hz ⊢
    apply (Submodule.Quotient.mk_eq_zero (quotByAnn U P)).mpr
    by_contra hx_not
    have hz_ne : (Submodule.Quotient.mk x : Pbar) ≠ 0 := by
      rwa [ne_eq, Submodule.Quotient.mk_eq_zero]
    have : Projective Pbar := projective_annQuotMod U P
    have : Module.Projective Λbar Pbar := ModuleCat.projective_of_module_projective Pbar
    obtain ⟨sOut, hpsOut⟩ := Module.Projective.out (R := Λbar) (P := Pbar)
    have hs_ne : sOut (Submodule.Quotient.mk x) ≠ 0 := fun h0 ↦ hz_ne <| by
      have h1 := hpsOut (Submodule.Quotient.mk x)
      rw [h0, map_zero] at h1
      exact h1.symm
    obtain ⟨i₀, hi₀⟩ := Finsupp.ne_iff.mp hs_ne
    let α : Pbar →ₗ[Λbar] Λbar := (FunLike.evalLinearMap Λbar (Pbar →₀ Λbar) i₀).comp sOut
    have hα_ne : α (Submodule.Quotient.mk x) ≠ 0 := hi₀
    obtain ⟨c, hc⟩ := annQuotHom_surjective U (α (Submodule.Quotient.mk x))
    have hc_not : c ∉ annIdeal U := fun hc_mem ↦
      hα_ne (hc.symm.trans ((annQuotHom_eq_zero_iff U c).mpr hc_mem))
    rw [mem_annIdeal_iff] at hc_not
    push Not at hc_not
    obtain ⟨u, hu⟩ := hc_not
    let actU : Λbar → U := fun a ↦ Quotient.liftOn' a (fun r ↦ r • u) fun r₁ r₂ hrel ↦ by
      have hdiff : r₁ - r₂ ∈ annIdeal U := (TwoSidedIdeal.rel_iff (annIdeal U) r₁ r₂).mp hrel
      rw [← sub_eq_zero, ← sub_smul]
      exact (mem_annIdeal_iff U (r₁ - r₂)).mp hdiff u
    have hactU_add : ∀ a₁ a₂ : Λbar, actU (a₁ + a₂) = actU a₁ + actU a₂ := fun a₁ a₂ ↦
      Quotient.inductionOn₂ a₁ a₂ fun r₁ r₂ ↦ add_smul r₁ r₂ u
    have hactU_smul : ∀ (r : Λ) (a : Λbar), actU (qΛ r • a) = r • actU a := fun r a ↦
      Quotient.inductionOn a fun s ↦ mul_smul r s u
    let g : P ⟶ U := ModuleCat.ofHom
      { toFun := fun y ↦ actU (α (Submodule.Quotient.mk y)),
        map_add' := fun y₁ y₂ ↦ by
          rw [Submodule.Quotient.mk_add (quotByAnn U P), map_add, hactU_add],
        map_smul' := fun r y ↦ by
          change actU (α (qΛ r • Submodule.Quotient.mk y)) = r • actU (α (Submodule.Quotient.mk y))
          rw [α.map_smul, hactU_smul] }
    obtain ⟨h, hh⟩ := happrox U hWU g
    have hgx0 : g.hom x = 0 := by
      have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hh) x
      have hfx0 : f.hom x = 0 := congrArg AnnMod.val hz
      change h.hom (f.hom x) = g.hom x at h1
      rw [hfx0, map_zero] at h1
      exact h1.symm
    have hgx_ne : g.hom x ≠ 0 := by
      change actU (α (Submodule.Quotient.mk x)) ≠ 0
      rw [← hc]
      exact hu
    exact hgx_ne hgx0
  let pbar : Tbar ⟶ Cbar := annHomOf U _ _ (cokernel.π f)
  have hfp : fbar ≫ pbar = 0 := by
    apply ModuleCat.hom_ext; refine LinearMap.ext fun z ↦ ?_
    refine Submodule.Quotient.induction_on (p := quotByAnn U P) z fun x ↦ ?_
    rw [ModuleCat.hom_comp, LinearMap.comp_apply]
    change (annHomOf U _ _ (cokernel.π f)).hom (fbar.hom (Submodule.Quotient.mk x)) = 0
    rw [annHomOf_apply]
    apply AnnMod.ext
    change (cokernel.π f).hom (f.hom x) = 0
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (cokernel.condition f)) x
  have : Epi pbar := (ModuleCat.epi_iff_surjective pbar).mpr fun ⟨y⟩ ↦ by
    obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective (cokernel.π f)).mp inferInstance y
    exact ⟨⟨x⟩, rfl⟩
  let Sbar : ShortComplex (ModuleCat.{u} Λbar) := ShortComplex.mk fbar pbar hfp
  let Scok : ShortComplex (ModuleCat.{u} Λ) :=
    ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  refine ⟨fbar, pbar, hfp, ShortComplex.ShortExact.mk' ?_ hfbar_mono inferInstance⟩
  rw [ShortComplex.moduleCat_exact_iff]; intro y hy
  obtain ⟨y₀⟩ := y
  obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff Scok).mp
    (ShortComplex.exact_cokernel f) y₀ (congrArg AnnMod.val hy)
  refine ⟨Submodule.Quotient.mk x, AnnMod.ext ?_⟩
  dsimp only [Sbar, Scok, fbar, ModuleCat.ofHom_hom, LinearMap.coe_mk, AddHom.coe_mk,
    Submodule.liftQ_apply] at hx ⊢
  exact hx

/-- If `Y ≅ biproduct F` for a finite family `F : Fin s → ModuleCat.{u} R`, then
`deltaVector Pfam Y` equals `∑ l : Fin s, deltaVector Pfam (F l)`. -/
private lemma deltaVector_eq_sum_of_iso_biproduct {R : Type u} [Ring R] [IsArtinianRing R]
    {n : ℕ} (Pfam : Fin n → ModuleCat.{u} R)
    {s : ℕ} (F : Fin s → ModuleCat.{u} R) (hFfin : ∀ l, Module.Finite R (F l))
    {Y : ModuleCat.{u} R} [Module.Finite R Y] (e : Y ≅ biproduct F) :
    deltaVector Pfam Y = ∑ l : Fin s, deltaVector Pfam (F l) := by
  let _ : Module.Finite R (biproduct F : ModuleCat.{u} R) :=
    Module.Finite.of_surjective (TauCeti.biproductDirectSumEquiv F).symm.toLinearMap
      (TauCeti.biproductDirectSumEquiv F).symm.surjective
  rw [deltaVector_of_iso Pfam e]
  induction s generalizing Y with
  | zero =>
    have h0 : biproduct F ≅ (0 : ModuleCat.{u} R) :=
      { hom := 0, inv := 0,
        hom_inv_id := by apply biproduct.hom_ext'; rintro ⟨i, hi⟩; omega,
        inv_hom_id := by simp }
    have : Subsingleton (0 : ModuleCat.{u} R) :=
      ModuleCat.isZero_iff_subsingleton.mp (isZero_zero _)
    have : Module.Finite R (0 : ModuleCat.{u} R) := inferInstance
    rw [deltaVector_of_iso Pfam h0, deltaVector_zero Pfam, Finset.univ_eq_empty, Finset.sum_empty]
  | succ s ih =>
    let F' : Fin s → ModuleCat.{u} R := fun i ↦ F i.castSucc
    let _ : Module.Finite R (biproduct F' : ModuleCat.{u} R) :=
      Module.Finite.of_surjective (TauCeti.biproductDirectSumEquiv F').symm.toLinearMap
        (TauCeti.biproductDirectSumEquiv F').symm.surjective
    let _ := hFfin (Fin.last s)
    let _ : Module.Finite R (biproduct F' ⊞ F (Fin.last s) : ModuleCat.{u} R) :=
      Module.Finite.of_surjective
        (ModuleCat.biprodIsoProd (biproduct F') (F (Fin.last s))).symm.toLinearEquiv.toLinearMap
        (ModuleCat.biprodIsoProd (biproduct F') (F (Fin.last s))).symm.toLinearEquiv.surjective
    let eSnoc : biproduct F ≅ (biproduct F' ⊞ F (Fin.last s)) :=
      { hom := biprod.lift (biproduct.lift fun i ↦ biproduct.π F i.castSucc)
          (biproduct.π F (Fin.last s))
        inv := biprod.desc (biproduct.desc fun i ↦ biproduct.ι F i.castSucc)
          (biproduct.ι F (Fin.last s))
        hom_inv_id := by
          apply biproduct.hom_ext'; intro a
          rw [Category.comp_id, biprod.lift_desc, Preadditive.comp_add]
          refine Fin.lastCases ?_ (fun i ↦ ?_) a
          · have h1 : biproduct.ι F (Fin.last s) ≫
                (biproduct.lift fun j : Fin s ↦ biproduct.π F j.castSucc) = 0 := by
              apply biproduct.hom_ext; intro j
              rw [Category.assoc, biproduct.lift_π,
                biproduct.ι_π_ne _ (Fin.castSucc_ne_last j).symm, zero_comp]
            rw [← Category.assoc, h1, zero_comp, zero_add, ← Category.assoc, biproduct.ι_π_self,
              Category.id_comp]
          · have h1 : biproduct.ι F i.castSucc ≫
                (biproduct.lift fun j : Fin s ↦ biproduct.π F j.castSucc) = biproduct.ι F' i := by
              apply biproduct.hom_ext; intro j
              rw [Category.assoc, biproduct.lift_π]
              by_cases hij : i = j
              · subst hij; rw [biproduct.ι_π_self, biproduct.ι_π_self]
              · rw [biproduct.ι_π_ne _ hij,
                  biproduct.ι_π_ne _ (fun h ↦ hij (Fin.castSucc_inj.mp h))]
            rw [← Category.assoc, h1, biproduct.ι_desc, ← Category.assoc,
              biproduct.ι_π_ne _ (Fin.castSucc_ne_last i), zero_comp, add_zero]
        inv_hom_id := by
          apply biprod.hom_ext'
          · apply biprod.hom_ext
            · simp only [Category.assoc, biprod.inl_desc_assoc, biprod.lift_fst]
              apply biproduct.hom_ext'; intro i
              apply biproduct.hom_ext; intro j
              simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp,
                biprod.inl_fst_assoc]
              by_cases hij : i = j
              · subst hij; rw [biproduct.ι_π_self, biproduct.ι_π_self]
              · rw [biproduct.ι_π_ne _ hij,
                  biproduct.ι_π_ne _ (fun h ↦ hij (Fin.castSucc_inj.mp h))]
            · simp only [Category.assoc, biprod.inl_desc_assoc, biprod.lift_snd]
              apply biproduct.hom_ext'; intro i
              simp [biproduct.ι_desc_assoc, biproduct.ι_π_ne _ (Fin.castSucc_ne_last i)]
          · apply biprod.hom_ext
            · simp only [Category.assoc, biprod.inr_desc_assoc, biprod.lift_fst]
              apply biproduct.hom_ext; intro i
              simp [biproduct.lift_π, biproduct.ι_π_ne _ (Fin.castSucc_ne_last i).symm]
            · simp }
    rw [deltaVector_of_iso Pfam eSnoc, deltaVector_biprod Pfam,
      ih F' (fun i ↦ hFfin i.castSucc) (Iso.refl (biproduct F')), Fin.sum_univ_castSucc]

/-- If `X ∈ add(Y)` and `Y ≅ biproduct F`, then the rational `deltaVector` of `X` lies in the
`ℚ`-span of the rational `deltaVector`s of `F l`. -/
private lemma ratDeltaVector_mem_span_of_additiveClosure {k : Type u} [Field k]
    {R : Type u} [Ring R] [IsArtinianRing R] [Algebra k R]
    {n : ℕ} (Pfam : Fin n → ModuleCat.{u} R)
    {s : ℕ} (F : Fin s → ModuleCat.{u} R) (hFind : ∀ l, Indecomposable (F l))
    (hFmod : ∀ l, Module.Finite R (F l))
    {X Y : ModuleCat.{u} R} [FiniteDimensional k X]
    [Module.Finite R X]
    (eY : Y ≅ biproduct F) (hadd : TauCeti.additiveClosure Y X) :
    (fun j : Fin n ↦ (deltaVector Pfam X j : ℚ)) ∈
      Submodule.span ℚ
        (Set.range fun l : Fin s ↦
          let _ := hFmod l
          fun j : Fin n ↦ (deltaVector Pfam (F l) j : ℚ)) := by
  classical
  let _ : IsArtinian R X := isArtinian_of_tower k inferInstance
  obtain ⟨d, ⟨r⟩⟩ := TauCeti.additiveClosure_iff.mp hadd
  obtain ⟨t, GX, hGXind, ⟨eX⟩⟩ := TauCeti.exists_indecomposable_iso_biproduct X
  have hGX_fin : ∀ a : Fin t, FiniteDimensional k (GX a) := fun a ↦
    have : Mono (biproduct.ι GX a ≫ eX.inv) :=
      ⟨fun _ _ h ↦ by simpa [Category.assoc] using congrArg (· ≫ eX.hom ≫ biproduct.π GX a) h⟩
    (finDimProp_iff k R (GX a)).mp
      ((finDimProp k R).prop_of_mono (biproduct.ι GX a ≫ eX.inv)
        ((finDimProp_iff k R X).mpr inferInstance))
  have hGX_mod : ∀ a : Fin t, Module.Finite R (GX a) := fun a ↦
    have := hGX_fin a; Module.Finite.of_restrictScalars_finite k R (GX a)
  let Fprod : Fin d × Fin s → ModuleCat.{u} R := fun p ↦ F p.2
  let eBip : biproduct (fun _ : Fin d ↦ Y) ≅ biproduct Fprod :=
    { hom := biproduct.lift fun p : Fin d × Fin s ↦
        biproduct.π (fun _ : Fin d ↦ Y) p.1 ≫ eY.hom ≫ biproduct.π F p.2
      inv := biproduct.desc (f := Fprod) fun p ↦
        biproduct.ι F p.2 ≫ eY.inv ≫ biproduct.ι (fun _ : Fin d ↦ Y) p.1
      hom_inv_id := by
        apply biproduct.hom_ext'; intro i
        have hi_hom : biproduct.ι (fun _ : Fin d ↦ Y) i ≫
            (biproduct.lift fun p : Fin d × Fin s ↦
              biproduct.π (fun _ : Fin d ↦ Y) p.1 ≫ eY.hom ≫ biproduct.π F p.2) =
            eY.hom ≫ biproduct.lift fun p : Fin d × Fin s ↦
              if p.1 = i then biproduct.π F p.2 else 0 := by
          apply biproduct.hom_ext; rintro ⟨i', l'⟩
          simp only [Category.assoc, biproduct.lift_π]
          by_cases hi : i = i'
          · subst hi; simp
          · have hne : i' ≠ i := Ne.symm hi
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, comp_zero, ← Category.assoc,
              biproduct.ι_π_ne _ hi, zero_comp]
        rw [← Category.assoc (biproduct.ι (fun _ : Fin d ↦ Y) i), hi_hom, Category.assoc]
        have h2 : (biproduct.lift fun p : Fin d × Fin s ↦
              if p.1 = i then biproduct.π F p.2 else 0) ≫
            (biproduct.desc (f := Fprod) fun p ↦
              biproduct.ι F p.2 ≫ eY.inv ≫ biproduct.ι (fun _ : Fin d ↦ Y) p.1) =
            eY.inv ≫ biproduct.ι (fun _ : Fin d ↦ Y) i := by
          apply biproduct.hom_ext'; intro l
          have h3 : biproduct.ι F l ≫
              (biproduct.lift fun p : Fin d × Fin s ↦
                if p.1 = i then biproduct.π F p.2 else 0) =
              biproduct.ι Fprod (i, l) := by
            apply biproduct.hom_ext; rintro ⟨i', l'⟩
            simp only [Category.assoc, biproduct.lift_π]
            by_cases hi : i = i'
            · subst hi; simp only [↓reduceIte]
              by_cases hl : l = l'
              · subst hl; rw [biproduct.ι_π_self, biproduct.ι_π_self]
              · have hne : (i, l) ≠ (i, l') := fun h ↦ hl (congrArg Prod.snd h)
                rw [biproduct.ι_π_ne _ hl, biproduct.ι_π_ne _ hne]
            · have hne' : i' ≠ i := Ne.symm hi
              have hne : (i, l) ≠ (i', l') := fun h ↦ hi (congrArg Prod.fst h)
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne', comp_zero, biproduct.ι_π_ne _ hne]
          rw [← Category.assoc, h3, biproduct.ι_desc]
        rw [h2, ← Category.assoc, eY.hom_inv_id, Category.id_comp, Category.comp_id]
      inv_hom_id := by
        apply biproduct.hom_ext'; rintro ⟨i, l⟩
        apply biproduct.hom_ext; rintro ⟨i', l'⟩
        simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π]
        by_cases hi : i = i'
        · subst hi; by_cases hl : l = l'
          · subst hl; simp [Fprod]
          · have hne : (i, l) ≠ (i, l') := fun h ↦ hl (congrArg Prod.snd h)
            simp [Fprod, biproduct.ι_π_ne _ hl, biproduct.ι_π_ne _ hne]
        · have hne : (i, l) ≠ (i', l') := fun h ↦ hi (congrArg Prod.fst h)
          rw [Category.id_comp,
            ← Category.assoc (biproduct.ι (fun _ : Fin d ↦ Y) i)
              (biproduct.π (fun _ : Fin d ↦ Y) i'),
            biproduct.ι_π_ne _ hi, biproduct.ι_π_ne _ hne]
          simp }
  let eFinF : biproduct Fprod ≅
      biproduct (fun m : Fin (Fintype.card (Fin d × Fin s)) ↦
        Fprod ((Fintype.equivFin (Fin d × Fin s)).symm m)) :=
    (biproduct.whiskerEquiv (Fintype.equivFin (Fin d × Fin s)).symm fun _ ↦ Iso.refl _).symm
  have hGX_to_F : ∀ a : Fin t, ∃ l : Fin s, Nonempty (GX a ≅ F l) := fun a ↦ by
    let _ := hGX_fin a
    let iA : GX a ⟶ biproduct (fun m : Fin (Fintype.card (Fin d × Fin s)) ↦
        Fprod ((Fintype.equivFin (Fin d × Fin s)).symm m)) :=
      biproduct.ι GX a ≫ eX.inv ≫ r.i ≫ eBip.hom ≫ eFinF.hom
    let rA : biproduct (fun m : Fin (Fintype.card (Fin d × Fin s)) ↦
        Fprod ((Fintype.equivFin (Fin d × Fin s)).symm m)) ⟶ GX a :=
      eFinF.inv ≫ eBip.inv ≫ r.r ≫ eX.hom ≫ biproduct.π GX a
    have hretA : iA ≫ rA = 𝟙 (GX a) := by
      dsimp only [iA, rA]
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
        ← Category.assoc eFinF.hom eFinF.inv, eFinF.hom_inv_id, Category.id_comp,
        ← Category.assoc eBip.hom eBip.inv, eBip.hom_inv_id, Category.id_comp,
        ← Category.assoc r.i r.r, r.retract, Category.id_comp,
        ← Category.assoc eX.inv eX.hom, eX.inv_hom_id, Category.id_comp, biproduct.ι_π_self]
    obtain ⟨m, ⟨em⟩⟩ := exists_iso_summand_of_retract_biproduct (k := k)
      (fun m ↦ hFind _) (hGXind a) iA rA hretA
    exact ⟨((Fintype.equivFin (Fin d × Fin s)).symm m).2, ⟨em⟩⟩
  have hX_sum := deltaVector_eq_sum_of_iso_biproduct Pfam GX hGX_mod eX
  have hvec_eq : (fun j : Fin n ↦ (deltaVector Pfam X j : ℚ)) =
      ∑ a : Fin t, (fun j : Fin n ↦ (deltaVector Pfam (GX a) j : ℚ)) := by
    funext j
    have hj := congrFun hX_sum j
    simp only [Finset.sum_apply] at hj ⊢
    exact_mod_cast hj
  rw [hvec_eq]
  refine Submodule.sum_mem _ fun a _ ↦ ?_
  obtain ⟨l, ⟨el⟩⟩ := hGX_to_F a
  let _ := hGX_mod a
  let _ := hFmod l
  have hdl : (fun j : Fin n ↦ (deltaVector Pfam (GX a) j : ℚ)) =
      (fun j : Fin n ↦ (deltaVector Pfam (F l) j : ℚ)) := by
    funext j; exact congrArg Int.cast (congrFun (deltaVector_of_iso Pfam el) j)
  rw [hdl]
  exact Submodule.subset_span ⟨l, rfl⟩

private lemma annModOf_mem_additiveClosure {Λ : Type u} [Ring Λ]
    (U M X : ModuleCat.{u} Λ)
    (hMann : ∀ c ∈ annIdeal U, ∀ y : M, c • y = 0)
    (hXann : ∀ c ∈ annIdeal U, ∀ y : X, c • y = 0)
    (hadd : TauCeti.additiveClosure M X) :
    TauCeti.additiveClosure (annModOf U M hMann) (annModOf U X hXann) := by
  obtain ⟨d, ⟨r⟩⟩ := TauCeti.additiveClosure_iff.mp hadd
  have hBigM_ann : ∀ c ∈ annIdeal U,
      ∀ w : (biproduct (fun _ : Fin d ↦ M) : ModuleCat.{u} Λ), c • w = 0 := fun c hc w ↦
    eq_zero_of_pi_eq_zero_ann (c • w) fun j ↦ by
      rw [(biproduct.π (fun _ : Fin d ↦ M) j).hom.map_smul]; exact hMann c hc _
  let eBigM := annHomOfBiproductIso U (fun _ : Fin d ↦ M) hBigM_ann (fun _ ↦ hMann)
  let iBar : annModOf U X hXann ⟶ biproduct (fun _ : Fin d ↦ annModOf U M hMann) :=
    annHomOf U hXann hBigM_ann r.i ≫ eBigM.hom
  let rBar : biproduct (fun _ : Fin d ↦ annModOf U M hMann) ⟶ annModOf U X hXann :=
    eBigM.inv ≫ annHomOf U hBigM_ann hXann r.r
  refine TauCeti.additiveClosure_iff.mpr ⟨d, ⟨({
    i := iBar, r := rBar,
    retract := by
      calc iBar ≫ rBar
          = annHomOf U hXann hBigM_ann r.i ≫ (eBigM.hom ≫ eBigM.inv) ≫
              annHomOf U hBigM_ann hXann r.r := by simp only [iBar, rBar, Category.assoc]
        _ = annHomOf U hXann hBigM_ann r.i ≫ annHomOf U hBigM_ann hXann r.r := by
              rw [eBigM.hom_inv_id, Category.id_comp]
        _ = 𝟙 (annModOf U X hXann) := by
              apply ModuleCat.hom_ext; ext ⟨y⟩; apply AnnMod.ext
              exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom r.retract) y } :
    Retract (annModOf U X hXann) (biproduct fun _ : Fin d ↦ annModOf U M hMann))⟩⟩

private lemma annQuotMod_mem_additiveClosure {Λ : Type u} [Ring Λ]
    (U : ModuleCat.{u} Λ) {ι : Type} [Finite ι] (F : ι → ModuleCat.{u} Λ)
    {Y : ModuleCat.{u} Λ} (hadd : TauCeti.additiveClosure (biproduct F) Y) :
    TauCeti.additiveClosure (biproduct (fun t : ι ↦ annQuotMod U (F t))) (annQuotMod U Y) := by
  classical
  let _ := Fintype.ofFinite ι
  let Λbar := AnnQuot U
  let qΛ := annQuotHom U
  obtain ⟨d, ⟨r⟩⟩ := TauCeti.additiveClosure_iff.mp hadd
  let Fbar : ι → ModuleCat.{u} Λbar := fun t ↦ annQuotMod U (F t)
  let bigFbar : ModuleCat.{u} Λbar := biproduct (fun _ : Fin d ↦ biproduct Fbar)
  let πBig : ((biproduct (fun _ : Fin d ↦ biproduct F) : ModuleCat.{u} Λ) : Type u) →
      (bigFbar : Type u) := fun w ↦
    ∑ j : Fin d, (biproduct.ι (fun _ : Fin d ↦ biproduct Fbar) j).hom
      (∑ t : ι, (biproduct.ι Fbar t).hom
        (Submodule.Quotient.mk ((biproduct.π F t).hom
          ((biproduct.π (fun _ : Fin d ↦ biproduct F) j).hom w))))
  have hπBig_add : ∀ w₁ w₂, πBig (w₁ + w₂) = πBig w₁ + πBig w₂ := fun w₁ w₂ ↦ by
    dsimp only [πBig]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← map_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← map_add, ← Submodule.Quotient.mk_add (quotByAnn U (F t)), ← map_add, ← map_add]
  have hπBig_sub : ∀ w₁ w₂, πBig (w₁ - w₂) = πBig w₁ - πBig w₂ := fun w₁ w₂ ↦ by
    rw [eq_sub_iff_add_eq, ← hπBig_add, sub_add_cancel]
  have hπBig_smul : ∀ (c : Λ) w, πBig (c • w) = qΛ c • πBig w := fun c w ↦ by
    dsimp only [πBig]; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← (biproduct.ι (fun _ : Fin d ↦ biproduct Fbar) j).hom.map_smul, Finset.smul_sum]
    congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← (biproduct.ι Fbar t).hom.map_smul,
      (biproduct.π (fun _ : Fin d ↦ biproduct F) j).hom.map_smul,
      (biproduct.π F t).hom.map_smul]
    rfl
  have hπBig_proj : ∀ w₀ (j : Fin d) (t : ι),
      (biproduct.π Fbar t).hom
        ((biproduct.π (fun _ : Fin d ↦ biproduct Fbar) j).hom (πBig w₀)) =
      Submodule.Quotient.mk ((biproduct.π F t).hom
        ((biproduct.π (fun _ : Fin d ↦ biproduct F) j).hom w₀)) := fun w₀ j t ↦ by
    dsimp only [πBig]
    have hproj1 : (biproduct.π (fun _ : Fin d ↦ biproduct Fbar) j).hom
        (∑ j' : Fin d, (biproduct.ι (fun _ : Fin d ↦ biproduct Fbar) j').hom
          (∑ t' : ι, (biproduct.ι Fbar t').hom
            (Submodule.Quotient.mk ((biproduct.π F t').hom
              ((biproduct.π (fun _ : Fin d ↦ biproduct F) j').hom w₀))))) =
        ∑ t' : ι, (biproduct.ι Fbar t').hom
          (Submodule.Quotient.mk ((biproduct.π F t').hom
            ((biproduct.π (fun _ : Fin d ↦ biproduct F) j).hom w₀))) := by
      rw [map_sum, Finset.sum_eq_single j]
      · rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, biproduct.ι_π_self,
          ModuleCat.hom_id, LinearMap.id_apply]
      · intro j' _ hj'
        rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, biproduct.ι_π_ne _ hj',
          ModuleCat.hom_zero, LinearMap.zero_apply]
      · intro hmem; exact (hmem (Finset.mem_univ j)).elim
    rw [hproj1, map_sum, Finset.sum_eq_single t]
    · rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, biproduct.ι_π_self,
        ModuleCat.hom_id, LinearMap.id_apply]
    · intro t' _ ht'
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, biproduct.ι_π_ne _ ht',
        ModuleCat.hom_zero, LinearMap.zero_apply]
    · intro hmem; exact (hmem (Finset.mem_univ t)).elim
  have hπBig_surj : Function.Surjective πBig := fun z ↦ by
    have hex : ∀ p : Fin d × ι, ∃ x : F p.2,
        Submodule.Quotient.mk x =
          (biproduct.π Fbar p.2).hom ((biproduct.π (fun _ : Fin d ↦ biproduct Fbar) p.1).hom z) :=
      fun p ↦ Submodule.Quotient.mk_surjective (quotByAnn U (F p.2)) _
    choose x hx using hex
    let w₀ : (biproduct (fun _ : Fin d ↦ biproduct F) : ModuleCat.{u} Λ) :=
      ∑ j : Fin d, (biproduct.ι (fun _ : Fin d ↦ biproduct F) j).hom
        (∑ t : ι, (biproduct.ι F t).hom (x (j, t)))
    refine ⟨w₀, sub_eq_zero.mp <| eq_zero_of_pi_eq_zero_ann (πBig w₀ - z) fun j ↦ ?_⟩
    rw [map_sub, sub_eq_zero]
    refine sub_eq_zero.mp <| eq_zero_of_pi_eq_zero_ann
      ((biproduct.π (fun _ : Fin d ↦ biproduct Fbar) j).hom (πBig w₀) -
       (biproduct.π (fun _ : Fin d ↦ biproduct Fbar) j).hom z) fun t ↦ ?_
    rw [map_sub, sub_eq_zero, hπBig_proj]
    dsimp only [w₀]
    have hproj1 : (biproduct.π (fun _ : Fin d ↦ biproduct F) j).hom
        (∑ j' : Fin d, (biproduct.ι (fun _ : Fin d ↦ biproduct F) j').hom
          (∑ t' : ι, (biproduct.ι F t').hom (x (j', t')))) =
        ∑ t' : ι, (biproduct.ι F t').hom (x (j, t')) := by
      rw [map_sum, Finset.sum_eq_single j]
      · rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, biproduct.ι_π_self,
          ModuleCat.hom_id, LinearMap.id_apply]
      · intro j' _ hj'
        rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, biproduct.ι_π_ne _ hj',
          ModuleCat.hom_zero, LinearMap.zero_apply]
      · intro hmem; exact (hmem (Finset.mem_univ j)).elim
    rw [hproj1, map_sum, Finset.sum_eq_single t]
    · rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, biproduct.ι_π_self,
        ModuleCat.hom_id, LinearMap.id_apply, hx (j, t)]
    · intro t' _ ht'
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, biproduct.ι_π_ne _ ht',
        ModuleCat.hom_zero, LinearMap.zero_apply]
    · intro hmem; exact (hmem (Finset.mem_univ t)).elim
  have hkerBig : ∀ y ∈ quotByAnn U Y, πBig (r.i.hom y) = 0 := fun y hy ↦ by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨c, hc, y', rfl⟩
      rw [r.i.hom.map_smul, hπBig_smul]
      refine eq_zero_of_pi_eq_zero_ann _ fun j ↦ ?_
      refine eq_zero_of_pi_eq_zero_ann _ fun t ↦ ?_
      rw [(biproduct.π (fun _ : Fin d ↦ biproduct Fbar) j).hom.map_smul,
        (biproduct.π Fbar t).hom.map_smul, hπBig_proj]
      change Submodule.Quotient.mk (c • _) = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨c, hc, _, rfl⟩)
    · rw [map_zero]
      have h0 := hπBig_sub 0 0
      rw [sub_self] at h0
      exact sub_eq_zero.mp (by simpa using h0)
    · intro a b _ _ ha hb
      rw [map_add, hπBig_add, ha, hb, add_zero]
    · intro c a _ ha
      rw [map_smul, hπBig_smul, ha, smul_zero]
  let iBar : annQuotMod U Y ⟶ bigFbar := ModuleCat.ofHom
    { toFun := Submodule.liftQ (quotByAnn U Y)
        { toFun := fun y ↦ πBig (r.i.hom y)
          map_add' := fun y₁ y₂ ↦ by rw [map_add, hπBig_add]
          map_smul' := fun c y ↦ by rw [r.i.hom.map_smul, hπBig_smul] }
        hkerBig,
      map_add' := fun z₁ z₂ ↦ map_add _ z₁ z₂,
      map_smul' := fun b z ↦ Quotient.inductionOn b fun c ↦
        Submodule.Quotient.induction_on (p := quotByAnn U Y) z fun y ↦ by
          change πBig (r.i.hom (c • y)) = qΛ c • πBig (r.i.hom y)
          rw [r.i.hom.map_smul, hπBig_smul] }
  have hr_ker : ∀ w : (biproduct (fun _ : Fin d ↦ biproduct F) : ModuleCat.{u} Λ),
      πBig w = 0 → r.r.hom w ∈ quotByAnn U Y := fun w hw ↦ by
    have hw' : ∀ (j : Fin d) (t : ι),
        (biproduct.π F t).hom
          ((biproduct.π (fun _ : Fin d ↦ biproduct F) j).hom w) ∈ quotByAnn U (F t) := fun j t ↦ by
      have hjt := congrArg (fun z ↦ (biproduct.π Fbar t).hom
        ((biproduct.π (fun _ : Fin d ↦ biproduct Fbar) j).hom z)) hw
      rw [hπBig_proj, map_zero, map_zero] at hjt
      exact (Submodule.Quotient.mk_eq_zero (quotByAnn U (F t))).mp hjt
    have hw_sum : w = ∑ j : Fin d,
        (biproduct.ι (fun _ : Fin d ↦ biproduct F) j).hom
          (∑ t : ι, (biproduct.ι F t).hom
            ((biproduct.π F t).hom
              ((biproduct.π (fun _ : Fin d ↦ biproduct F) j).hom w))) := by
      refine sub_eq_zero.mp <| eq_zero_of_pi_eq_zero_ann (w - ∑ j : Fin d,
        (biproduct.ι (fun _ : Fin d ↦ biproduct F) j).hom
          (∑ t : ι, (biproduct.ι F t).hom
            ((biproduct.π F t).hom
              ((biproduct.π (fun _ : Fin d ↦ biproduct F) j).hom w))))
        fun j ↦ ?_
      rw [map_sub, sub_eq_zero]
      refine sub_eq_zero.mp <| eq_zero_of_pi_eq_zero_ann
        ((biproduct.π (fun _ : Fin d ↦ biproduct F) j).hom w -
         (biproduct.π (fun _ : Fin d ↦ biproduct F) j).hom
          (∑ j' : Fin d, (biproduct.ι (fun _ : Fin d ↦ biproduct F) j').hom
            (∑ t : ι, (biproduct.ι F t).hom
              ((biproduct.π F t).hom
                ((biproduct.π (fun _ : Fin d ↦ biproduct F) j').hom w)))))
        fun t ↦ ?_
      rw [map_sub, sub_eq_zero]
      have hproj_j : (biproduct.π (fun _ : Fin d ↦ biproduct F) j).hom
          (∑ j' : Fin d, (biproduct.ι (fun _ : Fin d ↦ biproduct F) j').hom
            (∑ t' : ι, (biproduct.ι F t').hom
              ((biproduct.π F t').hom
                ((biproduct.π (fun _ : Fin d ↦ biproduct F) j').hom w)))) =
          ∑ t' : ι, (biproduct.ι F t').hom
            ((biproduct.π F t').hom
              ((biproduct.π (fun _ : Fin d ↦ biproduct F) j).hom w)) := by
        rw [map_sum, Finset.sum_eq_single j]
        · rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, biproduct.ι_π_self,
            ModuleCat.hom_id, LinearMap.id_apply]
        · intro j' _ hj'
          rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, biproduct.ι_π_ne _ hj',
            ModuleCat.hom_zero, LinearMap.zero_apply]
        · intro hmem; exact (hmem (Finset.mem_univ j)).elim
      rw [hproj_j, map_sum, Finset.sum_eq_single t]
      · have hιπ : (biproduct.π F t).hom ((biproduct.ι F t).hom
            ((biproduct.π F t).hom ((biproduct.π (fun _ : Fin d ↦ biproduct F) j).hom w))) =
            (biproduct.π F t).hom ((biproduct.π (fun _ : Fin d ↦ biproduct F) j).hom w) := by
          rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, biproduct.ι_π_self,
            ModuleCat.hom_id, LinearMap.id_apply]
        exact hιπ.symm
      · intro t' _ ht'
        rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, biproduct.ι_π_ne _ ht',
          ModuleCat.hom_zero, LinearMap.zero_apply]
      · intro hmem; exact (hmem (Finset.mem_univ t)).elim
    rw [hw_sum, map_sum]; refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [map_sum, map_sum]; refine Submodule.sum_mem _ fun t _ ↦ ?_
    let g_jt : (F t : Type u) →ₗ[Λ] (Y : Type u) :=
      (biproduct.ι F t ≫ biproduct.ι (fun _ : Fin d ↦ biproduct F) j ≫ r.r).hom
    have hmap : Submodule.map g_jt (quotByAnn U (F t)) ≤ quotByAnn U Y :=
      Submodule.map_le_iff_le_comap.mpr <| Submodule.span_le.mpr fun _ hx ↦ by
        rcases hx with ⟨c, hc, y, rfl⟩
        exact Submodule.subset_span ⟨c, hc, g_jt y, (g_jt.map_smul c y).symm⟩
    exact hmap (Submodule.mem_map_of_mem (hw' j t))
  let rBar : bigFbar ⟶ annQuotMod U Y := ModuleCat.ofHom
    { toFun := fun z ↦ Submodule.Quotient.mk (r.r.hom (Function.surjInv hπBig_surj z)),
      map_add' := fun z₁ z₂ ↦ by
        change Submodule.Quotient.mk (r.r.hom (Function.surjInv hπBig_surj (z₁ + z₂))) =
          Submodule.Quotient.mk (r.r.hom (Function.surjInv hπBig_surj z₁) +
            r.r.hom (Function.surjInv hπBig_surj z₂))
        apply (Submodule.Quotient.eq (quotByAnn U Y)).mpr
        rw [← map_add, ← map_sub]
        apply hr_ker
        rw [hπBig_sub, hπBig_add, Function.surjInv_eq hπBig_surj,
          Function.surjInv_eq hπBig_surj, Function.surjInv_eq hπBig_surj, sub_self],
      map_smul' := fun b z ↦ Quotient.inductionOn b fun c ↦ by
        apply (Submodule.Quotient.eq (quotByAnn U Y)).mpr
        change r.r.hom (Function.surjInv hπBig_surj (qΛ c • z)) -
          c • r.r.hom (Function.surjInv hπBig_surj z) ∈ quotByAnn U Y
        rw [← r.r.hom.map_smul, ← map_sub]
        apply hr_ker
        rw [hπBig_sub, hπBig_smul, Function.surjInv_eq hπBig_surj,
          Function.surjInv_eq hπBig_surj, sub_self] }
  have hretBar : iBar ≫ rBar = 𝟙 (annQuotMod U Y) := by
    apply ModuleCat.hom_ext; refine LinearMap.ext fun z ↦ ?_
    refine Submodule.Quotient.induction_on (p := quotByAnn U Y) z fun y ↦ ?_
    apply (Submodule.Quotient.eq (quotByAnn U Y)).mpr
    have hdiff : r.r.hom (Function.surjInv hπBig_surj (πBig (r.i.hom y))) - y =
        r.r.hom (Function.surjInv hπBig_surj (πBig (r.i.hom y)) - r.i.hom y) := by
      rw [map_sub, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, r.retract,
        ModuleCat.hom_id, LinearMap.id_apply]
    change r.r.hom (Function.surjInv hπBig_surj (πBig (r.i.hom y))) - y ∈ quotByAnn U Y
    rw [hdiff]
    apply hr_ker
    rw [hπBig_sub, Function.surjInv_eq hπBig_surj, sub_self]
  exact TauCeti.additiveClosure_iff.mpr ⟨d, ⟨{ i := iBar, r := rBar, retract := hretBar }⟩⟩

private lemma isBasicModule_and_numIndecSummands_annModOf {k : Type u} [Field k]
    {Λ : Type u} [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]
    (U M : ModuleCat.{u} Λ) [FiniteDimensional k M]
    (hMbasic : let : IsArtinian Λ M := isArtinian_of_tower k inferInstance
      IsBasic M)
    (hMann : ∀ c ∈ annIdeal U, ∀ y : M, c • y = 0) :
    (let : IsArtinian (AnnQuot U) (annModOf U M hMann) :=
        (have := finiteDimensional_annQuot (k := k) U;
        have := finiteDimensional_annModOf (k := k) U M hMann;
        isArtinian_of_tower k inferInstance);
      IsBasic (annModOf U M hMann)) ∧
    numIndecSummands (annModOf U M hMann) = numIndecSummands M := by
  let Λbar := AnnQuot U
  let qΛ := annQuotHom U
  have hΛbar_fin : FiniteDimensional k Λbar := finiteDimensional_annQuot (k := k) U
  let : IsNoetherian Λbar Λbar := isNoetherian_of_tower k inferInstance
  let : IsArtinian Λbar Λbar := isArtinian_of_tower k inferInstance
  let Mbar : ModuleCat.{u} Λbar := annModOf U M hMann
  have hMbar_fin : FiniteDimensional k Mbar := finiteDimensional_annModOf U M hMann
  let : IsNoetherian Λbar Mbar := isNoetherian_of_tower k inferInstance
  let : IsArtinian Λbar Mbar := isArtinian_of_tower k inferInstance
  obtain ⟨sM, FM, hFMind, hFMneq, ⟨eM⟩⟩ :=
    (isBasicModule_iff_exists_biproduct (k := k) M).mp hMbasic
  have hFMfin : ∀ j, FiniteDimensional k (FM j) := fun j ↦
    have : Mono (biproduct.ι FM j ≫ eM.inv) :=
      ⟨fun _ _ h ↦ by simpa [Category.assoc] using congrArg (· ≫ eM.hom ≫ biproduct.π FM j) h⟩
    (finDimProp_iff k Λ (FM j)).mp
      ((finDimProp k Λ).prop_of_mono (biproduct.ι FM j ≫ eM.inv)
        ((finDimProp_iff k Λ M).mpr inferInstance))
  have hFMann : ∀ j c (_ : c ∈ annIdeal U) (y : FM j), c • y = 0 := fun j c hc y ↦ by
    have h1 := hMann c hc ((biproduct.ι FM j ≫ eM.inv).hom y)
    rw [← (biproduct.ι FM j ≫ eM.inv).hom.map_smul] at h1
    exact (ModuleCat.mono_iff_injective (biproduct.ι FM j ≫ eM.inv)).mp inferInstance
      (h1.trans (map_zero _).symm)
  let FMbar : Fin sM → ModuleCat.{u} Λbar := fun j ↦ annModOf U (FM j) (hFMann j)
  have hFMbar_fin : ∀ j, FiniteDimensional k (FMbar j) := fun j ↦
    finiteDimensional_annModOf U (FM j) (hFMann j)
  have hFMbar_ind : ∀ j, Indecomposable (FMbar j) := fun j ↦ by
    refine ⟨fun hz ↦ (hFMind j).1 ?_, fun X Y e ↦ ?_⟩
    · rw [IsZero.iff_id_eq_zero]; apply ModuleCat.hom_ext; ext y
      have hsub := ModuleCat.isZero_iff_subsingleton.mp hz
      exact congrArg AnnMod.val (hsub.elim (⟨y⟩ : FMbar j) 0)
    · let hX : FM j ⟶ restrictQuotObj U X := ModuleCat.ofHom
        { toFun := fun y ↦ ⟨(e.hom ≫ biprod.fst).hom ⟨y⟩⟩,
          map_add' := fun y₁ y₂ ↦ congrArg RestrictQuot.mk
            ((e.hom ≫ biprod.fst).hom.map_add ⟨y₁⟩ ⟨y₂⟩),
          map_smul' := fun c y ↦ congrArg RestrictQuot.mk
            ((e.hom ≫ biprod.fst).hom.map_smul (qΛ c) ⟨y⟩) }
      let hY : FM j ⟶ restrictQuotObj U Y := ModuleCat.ofHom
        { toFun := fun y ↦ ⟨(e.hom ≫ biprod.snd).hom ⟨y⟩⟩,
          map_add' := fun y₁ y₂ ↦ congrArg RestrictQuot.mk
            ((e.hom ≫ biprod.snd).hom.map_add ⟨y₁⟩ ⟨y₂⟩),
          map_smul' := fun c y ↦ congrArg RestrictQuot.mk
            ((e.hom ≫ biprod.snd).hom.map_smul (qΛ c) ⟨y⟩) }
      let iX : restrictQuotObj U X ⟶ FM j := ModuleCat.ofHom
        { toFun := fun x ↦ ((biprod.inl ≫ e.inv).hom x.val).val,
          map_add' := fun x₁ x₂ ↦ congrArg AnnMod.val
            ((biprod.inl ≫ e.inv).hom.map_add x₁.val x₂.val),
          map_smul' := fun c x ↦ congrArg AnnMod.val
            ((biprod.inl ≫ e.inv).hom.map_smul (qΛ c) x.val) }
      let iY : restrictQuotObj U Y ⟶ FM j := ModuleCat.ofHom
        { toFun := fun y ↦ ((biprod.inr ≫ e.inv).hom y.val).val,
          map_add' := fun y₁ y₂ ↦ congrArg AnnMod.val
            ((biprod.inr ≫ e.inv).hom.map_add y₁.val y₂.val),
          map_smul' := fun c y ↦ congrArg AnnMod.val
            ((biprod.inr ≫ e.inv).hom.map_smul (qΛ c) y.val) }
      let e_Λ : FM j ≅ restrictQuotObj U X ⊞ restrictQuotObj U Y :=
        { hom := biprod.lift hX hY
          inv := biprod.desc iX iY
          hom_inv_id := by
            have htot_bar : (e.hom ≫ biprod.fst) ≫ (biprod.inl ≫ e.inv) +
                (e.hom ≫ biprod.snd) ≫ (biprod.inr ≫ e.inv) = 𝟙 (FMbar j) := by
              calc (e.hom ≫ biprod.fst) ≫ (biprod.inl ≫ e.inv) +
                      (e.hom ≫ biprod.snd) ≫ (biprod.inr ≫ e.inv)
                  = e.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ e.inv := by
                      simp only [Category.assoc, Preadditive.comp_add, Preadditive.add_comp]
                _ = e.hom ≫ 𝟙 (X ⊞ Y) ≫ e.inv := by rw [biprod.total]
                _ = 𝟙 (FMbar j) := by simp
            apply ModuleCat.hom_ext; ext y
            have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom htot_bar) (⟨y⟩ : FMbar j)
            rw [biprod.lift_desc, ModuleCat.hom_add, LinearMap.add_apply]
            exact congrArg AnnMod.val h1
          inv_hom_id := by
            apply biprod.hom_ext'
            · apply biprod.hom_ext
              · simp only [Category.assoc, biprod.inl_desc_assoc, biprod.lift_fst, biprod.inl_fst,
                  Category.id_comp]
                apply ModuleCat.hom_ext; ext x; apply RestrictQuot.ext
                have h1 : (biprod.inl ≫ e.inv) ≫ e.hom ≫ biprod.fst = 𝟙 X := by
                  rw [Category.assoc, Iso.inv_hom_id_assoc, biprod.inl_fst]
                exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1) x.val
              · simp only [Category.assoc, biprod.inl_desc_assoc, biprod.lift_snd, biprod.inl_snd,
                  Category.id_comp]
                apply ModuleCat.hom_ext; ext x; apply RestrictQuot.ext
                have h1 : (biprod.inl ≫ e.inv) ≫ e.hom ≫ biprod.snd = 0 := by
                  rw [Category.assoc, Iso.inv_hom_id_assoc, biprod.inl_snd]
                exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1) x.val
            · apply biprod.hom_ext
              · simp only [Category.assoc, biprod.inr_desc_assoc, biprod.lift_fst, biprod.inr_fst,
                  Category.id_comp]
                apply ModuleCat.hom_ext; ext y; apply RestrictQuot.ext
                have h1 : (biprod.inr ≫ e.inv) ≫ e.hom ≫ biprod.fst = 0 := by
                  rw [Category.assoc, Iso.inv_hom_id_assoc, biprod.inr_fst]
                exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1) y.val
              · simp only [Category.assoc, biprod.inr_desc_assoc, biprod.lift_snd, biprod.inr_snd,
                  Category.id_comp]
                apply ModuleCat.hom_ext; ext y; apply RestrictQuot.ext
                have h1 : (biprod.inr ≫ e.inv) ≫ e.hom ≫ biprod.snd = 𝟙 Y := by
                  rw [Category.assoc, Iso.inv_hom_id_assoc, biprod.inr_snd]
                exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1) y.val }
      rcases (hFMind j).2 (restrictQuotObj U X) (restrictQuotObj U Y) e_Λ with hX0 | hY0
      · left; rw [IsZero.iff_id_eq_zero]; apply ModuleCat.hom_ext; ext x
        have hsub := ModuleCat.isZero_iff_subsingleton.mp hX0
        exact congrArg RestrictQuot.val (hsub.elim (⟨x⟩ : restrictQuotObj U X) 0)
      · right; rw [IsZero.iff_id_eq_zero]; apply ModuleCat.hom_ext; ext y
        have hsub := ModuleCat.isZero_iff_subsingleton.mp hY0
        exact congrArg RestrictQuot.val (hsub.elim (⟨y⟩ : restrictQuotObj U Y) 0)
  have hFMbar_neq : ∀ j₁ j₂, j₁ ≠ j₂ → ¬ Nonempty (FMbar j₁ ≅ FMbar j₂) := fun j₁ j₂ hne ⟨e⟩ ↦
    hFMneq j₁ j₂ hne ⟨{
      hom := ModuleCat.ofHom
        { toFun := fun y ↦ (e.hom.hom ⟨y⟩).val,
          map_add' := fun y₁ y₂ ↦ congrArg AnnMod.val (e.hom.hom.map_add ⟨y₁⟩ ⟨y₂⟩),
          map_smul' := fun c y ↦ congrArg AnnMod.val (e.hom.hom.map_smul (qΛ c) ⟨y⟩) }
      inv := ModuleCat.ofHom
        { toFun := fun y ↦ (e.inv.hom ⟨y⟩).val,
          map_add' := fun y₁ y₂ ↦ congrArg AnnMod.val (e.inv.hom.map_add ⟨y₁⟩ ⟨y₂⟩),
          map_smul' := fun c y ↦ congrArg AnnMod.val (e.inv.hom.map_smul (qΛ c) ⟨y⟩) }
      hom_inv_id := ModuleCat.hom_ext <| LinearMap.ext fun y ↦
        congrArg AnnMod.val (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e.hom_inv_id) ⟨y⟩)
      inv_hom_id := ModuleCat.hom_ext <| LinearMap.ext fun y ↦
        congrArg AnnMod.val (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e.inv_hom_id) ⟨y⟩) }⟩
  have hBipFM_ann : ∀ c ∈ annIdeal U, ∀ w : (biproduct FM : ModuleCat.{u} Λ), c • w = 0 :=
    fun c hc w ↦ eq_zero_of_pi_eq_zero_ann (c • w) fun j ↦ by
      rw [(biproduct.π FM j).hom.map_smul]; exact hFMann j c hc _
  have heMbar_iso : Mbar ≅ biproduct FMbar :=
    { hom := annHomOf U hMann hBipFM_ann eM.hom ≫
        (annHomOfBiproductIso U FM hBipFM_ann hFMann).hom
      inv := (annHomOfBiproductIso U FM hBipFM_ann hFMann).inv ≫
        annHomOf U hBipFM_ann hMann eM.inv
      hom_inv_id := by
        calc (annHomOf U hMann hBipFM_ann eM.hom ≫
                (annHomOfBiproductIso U FM hBipFM_ann hFMann).hom) ≫
              ((annHomOfBiproductIso U FM hBipFM_ann hFMann).inv ≫
                annHomOf U hBipFM_ann hMann eM.inv)
            = annHomOf U hMann hBipFM_ann eM.hom ≫
                ((annHomOfBiproductIso U FM hBipFM_ann hFMann).hom ≫
                  (annHomOfBiproductIso U FM hBipFM_ann hFMann).inv) ≫
                    annHomOf U hBipFM_ann hMann eM.inv := by simp only [Category.assoc]
          _ = annHomOf U hMann hBipFM_ann eM.hom ≫ annHomOf U hBipFM_ann hMann eM.inv := by
                rw [Iso.hom_inv_id, Category.id_comp]
          _ = 𝟙 Mbar := by
                apply ModuleCat.hom_ext; ext ⟨y⟩; apply AnnMod.ext
                exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom eM.hom_inv_id) y
      inv_hom_id := by
        calc ((annHomOfBiproductIso U FM hBipFM_ann hFMann).inv ≫
                annHomOf U hBipFM_ann hMann eM.inv) ≫
              (annHomOf U hMann hBipFM_ann eM.hom ≫
                (annHomOfBiproductIso U FM hBipFM_ann hFMann).hom)
            = (annHomOfBiproductIso U FM hBipFM_ann hFMann).inv ≫
                (annHomOf U hBipFM_ann hMann eM.inv ≫
                  annHomOf U hMann hBipFM_ann eM.hom) ≫
                    (annHomOfBiproductIso U FM hBipFM_ann hFMann).hom := by
                simp only [Category.assoc]
          _ = 𝟙 (biproduct FMbar) := by
                have hid : annHomOf U hBipFM_ann hMann eM.inv ≫
                    annHomOf U hMann hBipFM_ann eM.hom =
                    𝟙 (annModOf U (biproduct FM) hBipFM_ann) := by
                  apply ModuleCat.hom_ext; ext ⟨y⟩; apply AnnMod.ext
                  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom eM.inv_hom_id) y
                rw [hid, Category.id_comp, Iso.inv_hom_id] }
  refine ⟨(isBasicModule_iff_exists_biproduct (k := k) Mbar).mpr
    ⟨sM, FMbar, hFMbar_ind, hFMbar_neq, ⟨heMbar_iso⟩⟩, ?_⟩
  rw [numIndecSummands_of_iso heMbar_iso, numIndecSummands_of_iso eM,
    numIndecSummands_biproduct_eq (k := k) FMbar hFMbar_fin hFMbar_ind hFMbar_neq,
    numIndecSummands_biproduct_eq (k := k) FM hFMfin hFMind hFMneq]

/-- **Annihilator quotient bound for minimal left approximations**
: if `W = Fac(U) = Fac(M)` with `M` basic and
`add(M) = add(U)`, and `f_t: P_t ⟶ T_t` are left `W`-approximations with `P_t` projective and
`T_t, coker(f_t) ∈ add(U)`, then the number `r` of pairwise non-isomorphic indecomposable summands
`P₀ a` of `⨁_{T_t ≠ 0} P_t` satisfies `r ≤ numIndecSummands M`. -/
theorem numIndecSummands_le_of_faithful_quotient {k : Type u} [Field k]
    {Λ : Type u} [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]
    {W : ObjectProperty (ModuleCat.{u} Λ)}
    [W.IsClosedUnderQuotients]
    {U M : ModuleCat.{u} Λ} [FiniteDimensional k M]
    (hWU : W U) (hW_eq_U : W = facClass k U) (hW_eq_M : W = facClass k M)
    (hMbasic : let : IsArtinian Λ M := isArtinian_of_tower k inferInstance
      IsBasic M)
    (hMadd : TauCeti.additiveClosure M = TauCeti.additiveClosure U)
    {m : ℕ} {P T : Fin m → ModuleCat.{u} Λ} (f : ∀ t, P t ⟶ T t)
    (hPfin : ∀ t, FiniteDimensional k (P t))
    (hPproj : ∀ t, Projective (P t))
    (hPind : ∀ t, Indecomposable (P t))
    (hWT : ∀ t, W (T t))
    (hT_add_U : ∀ t, TauCeti.additiveClosure U (T t))
    (hCok_add_U : ∀ t, TauCeti.additiveClosure U (cokernel (f t)))
    (happrox : ∀ (t : Fin m) (Y : ModuleCat.{u} Λ), W Y → ∀ g : P t ⟶ Y, ∃ h, f t ≫ h = g)
    {r : ℕ} {P₀ : Fin r → ModuleCat.{u} Λ}
    (hP₀fin : ∀ a, FiniteDimensional k (P₀ a)) (hP₀proj : ∀ a, Projective (P₀ a))
    (hP₀ind : ∀ a, Indecomposable (P₀ a))
    (hP₀neq : ∀ a b, a ≠ b → ¬ Nonempty (P₀ a ≅ P₀ b))
    (hP₀add_nz : ∀ a, TauCeti.additiveClosure
      (biproduct (fun t : {t : Fin m // ¬ IsZero (T t)} ↦ P t.val)) (P₀ a))
    (hP₀_homU : ∀ a, ¬ Subsingleton (P₀ a ⟶ U)) :
    r ≤ numIndecSummands M := by
  classical
  set Λbar := AnnQuot U
  let _ : Algebra k Λbar := instAlgebraAnnQuot U
  have hΛbar_fin : FiniteDimensional k Λbar := finiteDimensional_annQuot (k := k) U
  let _ : IsArtinianRing Λbar := IsArtinianRing.of_finite k Λbar
  let _ : IsNoetherian Λbar Λbar := isNoetherian_of_tower k inferInstance
  let _ : IsArtinian Λbar Λbar := isArtinian_of_tower k inferInstance
  have hWM : W M := by
    rw [hW_eq_M]
    have hMfin_prop : finDimProp k Λ M := (finDimProp_iff k Λ M).mpr ‹FiniteDimensional k M›
    exact ⟨⟨1, biproduct.π (fun _ : Fin 1 ↦ M) 0, inferInstance⟩, hMfin_prop⟩
  have hMann : ∀ c ∈ annIdeal U, ∀ y : M, c • y = 0 :=
    ann_of_mem_facClass U M (hW_eq_U ▸ hWM)
  let Mbar : ModuleCat.{u} Λbar := annModOf U M hMann
  have hMbar_fin : FiniteDimensional k Mbar := finiteDimensional_annModOf U M hMann
  let _ : Module.Finite Λbar Mbar := Module.Finite.of_restrictScalars_finite k Λbar Mbar
  let _ : IsNoetherian Λbar Mbar := isNoetherian_of_tower k inferInstance
  let _ : IsArtinian Λbar Mbar := isArtinian_of_tower k inferInstance
  obtain ⟨nbar, Pfam, _, _, hPfam_fin, hPfam_proj, hPfam_ind, hPfam_neq, hPfam_exh, _, _⟩ :=
    exists_exhaustive_indecProj_simple_family (k := k) (Λ := Λbar)
  have hPfam_mod : ∀ j, Module.Finite Λbar (Pfam j) := fun j ↦
    have := hPfam_fin j; Module.Finite.of_restrictScalars_finite k Λbar (Pfam j)
  have hPfam_mod_proj : ∀ j, Module.Projective Λbar (Pfam j) := fun j ↦
    have := hPfam_proj j; ModuleCat.projective_of_module_projective (Pfam j)
  obtain ⟨sM, FMbar, hFMbar_ind, ⟨eMbar⟩⟩ :=
    TauCeti.exists_indecomposable_iso_biproduct Mbar
  have hFMbar_fin : ∀ l, FiniteDimensional k (FMbar l) := fun l ↦
    have : Mono (biproduct.ι FMbar l ≫ eMbar.inv) :=
      ⟨fun _ _ h ↦ by
        simpa [Category.assoc] using congrArg (· ≫ eMbar.hom ≫ biproduct.π FMbar l) h⟩
    (finDimProp_iff k Λbar (FMbar l)).mp
      ((finDimProp k Λbar).prop_of_mono (biproduct.ι FMbar l ≫ eMbar.inv)
        ((finDimProp_iff k Λbar Mbar).mpr hMbar_fin))
  have hFMbar_mod : ∀ l, Module.Finite Λbar (FMbar l) := fun l ↦
    have := hFMbar_fin l; Module.Finite.of_restrictScalars_finite k Λbar (FMbar l)
  obtain ⟨hMbar_basic, hMbar_eq⟩ :=
    isBasicModule_and_numIndecSummands_annModOf (k := k) U M hMbasic hMann
  have hsM_eq : sM = numIndecSummands Mbar := by
    have hFMbar_neq : ∀ l₁ l₂, l₁ ≠ l₂ → ¬ Nonempty (FMbar l₁ ≅ FMbar l₂) := fun l₁ l₂ hne ⟨el⟩ ↦ by
      have hmul := Module.indecomposableMultiplicity_eq_natCard_of_directSum (A := Λbar) (M := Mbar)
        (N := FMbar l₁) (eMbar.toLinearEquiv.trans (TauCeti.biproductDirectSumEquiv FMbar))
        (fun l ↦ (TauCeti.indecomposable_iff_isIndecomposableModule (FMbar l)).mp (hFMbar_ind l))
      have hle1 : Nat.card {l : Fin sM // Nonempty ((FMbar l : Type u) ≃ₗ[Λbar] FMbar l₁)} ≤ 1 :=
        hmul ▸ hMbar_basic (FMbar l₁) (hFMbar_ind l₁)
      let x₁ : {l : Fin sM // Nonempty ((FMbar l : Type u) ≃ₗ[Λbar] FMbar l₁)} :=
        ⟨l₁, ⟨LinearEquiv.refl Λbar _⟩⟩
      let x₂ : {l : Fin sM // Nonempty ((FMbar l : Type u) ≃ₗ[Λbar] FMbar l₁)} :=
        ⟨l₂, ⟨el.symm.toLinearEquiv⟩⟩
      have hx : x₁ ≠ x₂ := fun h ↦ hne (congrArg Subtype.val h)
      have htwo : 2 ≤ Nat.card {l : Fin sM // Nonempty ((FMbar l : Type u) ≃ₗ[Λbar] FMbar l₁)} := by
        rw [Nat.card_eq_fintype_card, ← Finset.card_pair hx]
        exact Finset.card_le_univ ({x₁, x₂} : Finset _)
      omega
    rw [numIndecSummands_of_iso eMbar,
      numIndecSummands_biproduct_eq (k := k) FMbar hFMbar_fin hFMbar_ind hFMbar_neq]
  let V : Submodule ℚ (Fin nbar → ℚ) :=
    Submodule.span ℚ
      (Set.range fun l : Fin sM ↦
        let _ := hFMbar_mod l
        fun j : Fin nbar ↦ (deltaVector Pfam (FMbar l) j : ℚ))
  let I₀ := { t : Fin m // ¬ IsZero (T t) }
  let _ := Fintype.ofFinite I₀
  let PtBar : I₀ → ModuleCat.{u} Λbar := fun t ↦ annQuotMod U (P t.val)
  have hPtBar_fin : ∀ t : I₀, FiniteDimensional k (PtBar t) := fun t ↦
    have := hPfin t.val; finiteDimensional_annQuotMod U (P t.val)
  have hPtBar_mod : ∀ t : I₀, Module.Finite Λbar (PtBar t) := fun t ↦ by
    have hfin : FiniteDimensional k (PtBar t) := hPtBar_fin t
    have : IsScalarTower k Λbar (PtBar t) :=
      IsScalarTower.of_algebraMap_smul fun c z ↦
        Submodule.Quotient.induction_on (p := quotByAnn U (P t.val)) z fun x ↦ by
          change Submodule.Quotient.mk ((algebraMap k Λ c) • x) =
            Submodule.Quotient.mk (c • x)
          rw [algebraMap_smul]
    exact Module.Finite.of_restrictScalars_finite k Λbar (PtBar t)
  have hPtBar_in_V : ∀ t : I₀,
      (let _ := hPtBar_mod t
       fun j : Fin nbar ↦ (deltaVector Pfam (PtBar t) j : ℚ)) ∈ V := fun t ↦ by
    have : FiniteDimensional k (P t.val) := hPfin t.val
    have : Projective (P t.val) := hPproj t.val
    have : FiniteDimensional k (PtBar t) := hPtBar_fin t
    let _ := hPtBar_mod t
    have : Projective (PtBar t) := projective_annQuotMod U (P t.val)
    have hTann : ∀ c ∈ annIdeal U, ∀ y : T t.val, c • y = 0 :=
      ann_of_mem_facClass U (T t.val) (hW_eq_U ▸ hWT t.val)
    have hCann : ∀ c ∈ annIdeal U, ∀ y : (cokernel (f t.val) : ModuleCat.{u} Λ), c • y = 0 :=
      ann_of_mem_facClass U (cokernel (f t.val))
        (hW_eq_U ▸ W.prop_of_epi (cokernel.π (f t.val)) (hWT t.val))
    let Tbar_t : ModuleCat.{u} Λbar := annModOf U (T t.val) hTann
    let Cbar_t : ModuleCat.{u} Λbar := annModOf U (cokernel (f t.val)) hCann
    have : FiniteDimensional k Tbar_t :=
      have : FiniteDimensional k (T t.val) := (finDimProp_iff k Λ _).mpr ((hW_eq_U ▸ hWT t.val).2)
      finiteDimensional_annModOf U (T t.val) hTann
    have : FiniteDimensional k Cbar_t :=
      have : FiniteDimensional k (cokernel (f t.val) : ModuleCat.{u} Λ) :=
        (finDimProp_iff k Λ _).mp
          ((finDimProp k Λ).prop_of_epi (cokernel.π (f t.val)) ((hW_eq_U ▸ hWT t.val).2))
      finiteDimensional_annModOf U (cokernel (f t.val)) hCann
    have : Module.Finite Λbar Tbar_t := Module.Finite.of_restrictScalars_finite k Λbar Tbar_t
    have : Module.Finite Λbar Cbar_t := Module.Finite.of_restrictScalars_finite k Λbar Cbar_t
    obtain ⟨fbar_t, pbar_t, hfp_t, hSex_t⟩ :=
      shortExact_annQuotMod_of_leftApprox (k := k) hWU hW_eq_U (f t.val) (hWT t.val) (happrox t.val)
    have hdelta_t := deltaVector_eq_sub_of_shortExact_projective Pfam hSex_t
    have hTbar_add : TauCeti.additiveClosure Mbar Tbar_t :=
      annModOf_mem_additiveClosure U M (T t.val) hMann hTann (hMadd ▸ hT_add_U t.val)
    have hCbar_add : TauCeti.additiveClosure Mbar Cbar_t :=
      annModOf_mem_additiveClosure U M (cokernel (f t.val)) hMann hCann (hMadd ▸ hCok_add_U t.val)
    have hT_in_V : (fun j : Fin nbar ↦ (deltaVector Pfam Tbar_t j : ℚ)) ∈ V :=
      ratDeltaVector_mem_span_of_additiveClosure (k := k) Pfam FMbar hFMbar_ind hFMbar_mod
        eMbar hTbar_add
    have hC_in_V : (fun j : Fin nbar ↦ (deltaVector Pfam Cbar_t j : ℚ)) ∈ V :=
      ratDeltaVector_mem_span_of_additiveClosure (k := k) Pfam FMbar hFMbar_ind hFMbar_mod
        eMbar hCbar_add
    have hsub_eq : (fun j : Fin nbar ↦ (deltaVector Pfam (PtBar t) j : ℚ)) =
        (fun j : Fin nbar ↦ (deltaVector Pfam Tbar_t j : ℚ)) -
          (fun j : Fin nbar ↦ (deltaVector Pfam Cbar_t j : ℚ)) := by
      funext j
      have hj := congrFun hdelta_t j
      simp only [Pi.sub_apply] at hj ⊢
      exact_mod_cast hj
    rw [hsub_eq]
    exact V.sub_mem hT_in_V hC_in_V
  let Pbar : Fin r → ModuleCat.{u} Λbar := fun a ↦ annQuotMod U (P₀ a)
  have hPbar_fin : ∀ a, FiniteDimensional k (Pbar a) := fun a ↦
    have := hP₀fin a; finiteDimensional_annQuotMod U (P₀ a)
  have hPbar_mod : ∀ a, Module.Finite Λbar (Pbar a) := fun a ↦ by
    have hfin : FiniteDimensional k (Pbar a) := hPbar_fin a
    have : IsScalarTower k Λbar (Pbar a) :=
      IsScalarTower.of_algebraMap_smul fun c z ↦
        Submodule.Quotient.induction_on (p := quotByAnn U (P₀ a)) z fun x ↦ by
          change Submodule.Quotient.mk ((algebraMap k Λ c) • x) =
            Submodule.Quotient.mk (c • x)
          rw [algebraMap_smul]
    exact Module.Finite.of_restrictScalars_finite k Λbar (Pbar a)
  obtain ⟨hPbar_ind, hPbar_neq⟩ :=
    indecomposable_annQuotMod_family U P₀ hP₀fin hP₀proj hP₀ind hP₀neq hP₀_homU
  have hPtBar_or : ∀ t : I₀, IsZero (PtBar t) ∨ Indecomposable (PtBar t) := fun t ↦ by
    by_cases hhom : Subsingleton (P t.val ⟶ U)
    · left
      rw [ModuleCat.isZero_iff_subsingleton]
      refine ⟨fun z₁ z₂ ↦ ?_⟩
      rw [← sub_eq_zero]
      obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective (quotByAnn U (P t.val)) (z₁ - z₂)
      rw [← hx]
      apply (Submodule.Quotient.mk_eq_zero (quotByAnn U (P t.val))).mpr
      by_contra hx_not
      have hz_ne : (Submodule.Quotient.mk x : PtBar t) ≠ 0 := by
        rwa [ne_eq, Submodule.Quotient.mk_eq_zero]
      have : Projective (P t.val) := hPproj t.val
      have : Projective (PtBar t) := projective_annQuotMod U (P t.val)
      have : Module.Projective Λbar (PtBar t) := ModuleCat.projective_of_module_projective (PtBar t)
      obtain ⟨sOut, hpsOut⟩ := Module.Projective.out (R := Λbar) (P := PtBar t)
      have hs_ne : sOut (Submodule.Quotient.mk x) ≠ 0 := fun h0 ↦ hz_ne <| by
        have h1 := hpsOut (Submodule.Quotient.mk x)
        rw [h0, map_zero] at h1
        exact h1.symm
      obtain ⟨i₀, hi₀⟩ := Finsupp.ne_iff.mp hs_ne
      let α : PtBar t →ₗ[Λbar] Λbar :=
        (FunLike.evalLinearMap Λbar (PtBar t →₀ Λbar) i₀).comp sOut
      obtain ⟨c, hc⟩ := annQuotHom_surjective U (α (Submodule.Quotient.mk x))
      have hc_not : c ∉ annIdeal U := fun hc_mem ↦
        hi₀ (hc.symm.trans ((annQuotHom_eq_zero_iff U c).mpr hc_mem))
      rw [mem_annIdeal_iff] at hc_not; push Not at hc_not
      obtain ⟨u, hu⟩ := hc_not
      let actU : Λbar → U := fun a ↦ Quotient.liftOn' a (fun r ↦ r • u) fun r₁ r₂ hrel ↦ by
        have hdiff : r₁ - r₂ ∈ annIdeal U := (TwoSidedIdeal.rel_iff (annIdeal U) r₁ r₂).mp hrel
        rw [← sub_eq_zero, ← sub_smul]
        exact (mem_annIdeal_iff U (r₁ - r₂)).mp hdiff u
      have hactU_add : ∀ a₁ a₂ : Λbar, actU (a₁ + a₂) = actU a₁ + actU a₂ := fun a₁ a₂ ↦
        Quotient.inductionOn₂ a₁ a₂ fun r₁ r₂ ↦ add_smul r₁ r₂ u
      have hactU_smul : ∀ (r : Λ) (a : Λbar), actU (annQuotHom U r • a) = r • actU a := fun r a ↦
        Quotient.inductionOn a fun s ↦ mul_smul r s u
      let g : P t.val ⟶ U := ModuleCat.ofHom
        { toFun := fun y ↦ actU (α (Submodule.Quotient.mk y)),
          map_add' := fun y₁ y₂ ↦ by
            rw [Submodule.Quotient.mk_add (quotByAnn U (P t.val)), map_add, hactU_add],
          map_smul' := fun r y ↦ by
            change actU (α (annQuotHom U r • Submodule.Quotient.mk y)) =
              r • actU (α (Submodule.Quotient.mk y))
            rw [α.map_smul, hactU_smul] }
      have hg0 : g.hom x = 0 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hhom.elim g 0)) x
      have hg_ne : g.hom x ≠ 0 := by
        change actU (α (Submodule.Quotient.mk x)) ≠ 0; rw [← hc]; exact hu
      exact hg_ne hg0
    · right
      exact (indecomposable_annQuotMod_family U (fun _ : Fin 1 ↦ P t.val)
        (fun _ ↦ hPfin t.val) (fun _ ↦ hPproj t.val) (fun _ ↦ hPind t.val)
        (fun a b hab ↦ absurd (Fin.eq_zero a |>.trans (Fin.eq_zero b).symm) hab)
        (fun _ ↦ hhom)).1 0
  let Inz := { t : I₀ // ¬ IsZero (PtBar t) }
  let _ := Fintype.ofFinite Inz
  let Fnz : Fin (Fintype.card Inz) → ModuleCat.{u} Λbar :=
    fun s ↦ PtBar ((Fintype.equivFin Inz).symm s).val
  have hFnz_ind : ∀ s, Indecomposable (Fnz s) := fun s ↦
    (hPtBar_or ((Fintype.equivFin Inz).symm s).val).resolve_left
      ((Fintype.equivFin Inz).symm s).property
  have hFnz_fin : ∀ s, FiniteDimensional k (Fnz s) := fun s ↦
    hPtBar_fin ((Fintype.equivFin Inz).symm s).val
  have hFnz_mod : ∀ s, Module.Finite Λbar (Fnz s) := fun s ↦
    hPtBar_mod ((Fintype.equivFin Inz).symm s).val
  let ePtBar_nz : biproduct PtBar ≅ biproduct Fnz :=
    { hom := biproduct.lift fun s ↦ biproduct.π PtBar ((Fintype.equivFin Inz).symm s).val
      inv := biproduct.desc fun s ↦ biproduct.ι PtBar ((Fintype.equivFin Inz).symm s).val
      hom_inv_id := by
        have hιπ_eq : ∀ {x y : I₀} (h : x = y),
            biproduct.ι PtBar x ≫ biproduct.π PtBar y = eqToHom (congrArg PtBar h) := by
          rintro x y rfl; simp
        apply biproduct.hom_ext'; intro t
        apply biproduct.hom_ext; intro t'
        simp only [Category.assoc, Category.id_comp]
        by_cases ht : IsZero (PtBar t)
        · rw [ht.eq_of_src (biproduct.ι PtBar t) 0, zero_comp, zero_comp]
        · by_cases ht' : IsZero (PtBar t')
          · rw [ht'.eq_of_tgt (biproduct.ι PtBar t ≫ _ ≫ _ ≫ biproduct.π PtBar t') 0,
              ht'.eq_of_tgt (biproduct.ι PtBar t ≫ biproduct.π PtBar t') 0]
          · obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Fin (Fintype.card Inz),
                ((Fintype.equivFin Inz).symm s₀).val = t :=
              ⟨Fintype.equivFin Inz ⟨t, ht⟩,
                congrArg Subtype.val ((Fintype.equivFin Inz).symm_apply_apply ⟨t, ht⟩)⟩
            have h1 : biproduct.ι PtBar t ≫
                (biproduct.lift fun s ↦ biproduct.π PtBar ((Fintype.equivFin Inz).symm s).val) =
                eqToHom (congrArg PtBar hs₀.symm) ≫ biproduct.ι Fnz s₀ := by
              apply biproduct.hom_ext; intro s
              simp only [Category.assoc, biproduct.lift_π]
              by_cases hss : s = s₀
              · subst hss; rw [biproduct.ι_π_self, Category.comp_id]; exact hιπ_eq hs₀.symm
              · have hne : t ≠ ((Fintype.equivFin Inz).symm s).val := fun h ↦ hss <| by
                  apply (Fintype.equivFin Inz).symm.injective
                  exact Subtype.ext (h.symm.trans hs₀.symm)
                rw [biproduct.ι_π_ne _ hne, biproduct.ι_π_ne _ (Ne.symm hss), comp_zero]
            rw [← Category.assoc, h1, Category.assoc, biproduct.ι_desc_assoc]
            by_cases htt' : t = t'
            · subst htt'
              rw [hιπ_eq hs₀, eqToHom_trans, eqToHom_refl, biproduct.ι_π_self]
            · have hne' : ((Fintype.equivFin Inz).symm s₀).val ≠ t' := hs₀.symm ▸ htt'
              rw [biproduct.ι_π_ne _ hne', comp_zero, biproduct.ι_π_ne _ htt']
      inv_hom_id := by
        apply biproduct.hom_ext'; intro s
        apply biproduct.hom_ext; intro s'
        simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp]
        by_cases hss : s = s'
        · subst hss; rw [biproduct.ι_π_self, biproduct.ι_π_self]
        · have hne : ((Fintype.equivFin Inz).symm s).val ≠ ((Fintype.equivFin Inz).symm s').val :=
            fun h ↦ hss ((Fintype.equivFin Inz).symm.injective (Subtype.ext h))
          rw [biproduct.ι_π_ne _ hne, biproduct.ι_π_ne _ hss] }
  have hBipPtBar_fin : FiniteDimensional k (biproduct PtBar : ModuleCat.{u} Λbar) :=
    (finDimProp_iff k Λbar _).mp
      (prop_biproduct_finite PtBar fun t ↦ (finDimProp_iff k Λbar _).mpr (hPtBar_fin t))
  have hPbar_in_V : ∀ a : Fin r,
      (let _ := hPbar_mod a
       fun j : Fin nbar ↦ (deltaVector Pfam (Pbar a) j : ℚ)) ∈ V := fun a ↦ by
    let _ := hPbar_mod a
    have hPbar_add := annQuotMod_mem_additiveClosure U (fun t : I₀ ↦ P t.val) (hP₀add_nz a)
    have hspan := @ratDeltaVector_mem_span_of_additiveClosure k _ Λbar _ _ _ nbar Pfam
      (Fintype.card Inz) Fnz hFnz_ind hFnz_mod (Pbar a) (biproduct PtBar)
      (hPbar_fin a) (hPbar_mod a) ePtBar_nz hPbar_add
    have hle : Submodule.span ℚ
        (Set.range fun s : Fin (Fintype.card Inz) ↦
          let _ := hFnz_mod s
          fun j : Fin nbar ↦ (deltaVector Pfam (Fnz s) j : ℚ)) ≤ V :=
      Submodule.span_le.mpr (Set.range_subset_iff.mpr fun s ↦
        hPtBar_in_V ((Fintype.equivFin Inz).symm s).val)
    exact hle hspan
  have hex_idx : ∀ a : Fin r, ∃ j : Fin nbar, Nonempty (Pbar a ≅ Pfam j) := fun a ↦
    have : Projective (Pbar a) := have := hP₀proj a; projective_annQuotMod U (P₀ a)
    hPfam_exh (Pbar a) (hPbar_fin a) inferInstance (hPbar_ind a)
  choose idx hidx using hex_idx
  have hidx_inj : Function.Injective idx := fun a₁ a₂ heq ↦ by
    by_contra hne
    obtain ⟨e₁⟩ := hidx a₁
    obtain ⟨e₂⟩ := hidx a₂
    exact hPbar_neq a₁ a₂ hne ⟨e₁.trans ((heq ▸ e₂).symm)⟩
  let v : Fin r → V := fun a ↦
    ⟨let _ := hPbar_mod a
     fun j : Fin nbar ↦ (deltaVector Pfam (Pbar a) j : ℚ), hPbar_in_V a⟩
  have hv_eq : ∀ a : Fin r, (v a : Fin nbar → ℚ) = Pi.single (idx a) (1 : ℚ) := fun a ↦ by
    let _ := hPbar_mod a
    have h1 := deltaVector_of_iso Pfam (hidx a).some
    have h2 := deltaVector_indecProj Pfam hPfam_mod hPfam_mod_proj hPfam_ind hPfam_neq (idx a)
    funext j
    have hj := congrFun (h1.trans h2) j
    dsimp only [v]
    rw [hj, Pi.single_apply, Pi.single_apply]
    split_ifs <;> simp
  have hv_lin : LinearIndependent ℚ v := by
    refine LinearIndependent.of_comp V.subtype ?_
    rw [Fintype.linearIndependent_iff]; intro g hg a
    have hcoord := congrFun hg (idx a)
    simp only [Function.comp_apply, Submodule.coe_subtype, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply, hv_eq, Pi.single_apply] at hcoord
    rw [Finset.sum_eq_single a] at hcoord
    · simpa using hcoord
    · intro b _ hba
      have hne : idx a ≠ idx b := fun h ↦ hba (hidx_inj h).symm
      simp [hne]
    · intro hmem; exact (hmem (Finset.mem_univ a)).elim
  have hr_le_V : r ≤ Module.finrank ℚ V := by
    simpa using hv_lin.fintype_card_le_finrank
  have hV_le_sM : Module.finrank ℚ V ≤ sM := by
    let gen : Fin sM → (Fin nbar → ℚ) := fun l ↦
      let _ := hFMbar_mod l
      fun j : Fin nbar ↦ (deltaVector Pfam (FMbar l) j : ℚ)
    calc Module.finrank ℚ V
        = Module.finrank ℚ (Submodule.span ℚ (Set.range gen)) := rfl
      _ ≤ (Set.range gen).toFinset.card := finrank_span_le_card (Set.range gen)
      _ = (Finset.univ.image gen).card := by rw [Set.toFinset_range]
      _ ≤ Finset.univ.card := Finset.card_image_le
      _ = sM := Finset.card_fin sM
  change numIndecSummands Mbar = numIndecSummands M at hMbar_eq
  omega

end FaithfulQuotientHelpers

end ModuleCat
