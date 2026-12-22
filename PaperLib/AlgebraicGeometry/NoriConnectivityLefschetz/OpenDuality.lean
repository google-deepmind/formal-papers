/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.CompactMayerVietoris
public import Mathlib.Algebra.FiveLemma
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.DirectedUnion
public import TauCeti.AlgebraicTopology.Singular.DirectedUnion
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic
public import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Relative

/-!
# Poincaré Duality for Open Subsets of Euclidean Space

For any topological space `X` equipped with an open embedding `j : X ⟶ E` into a
finite-dimensional real normed vector space `E`, this module proves that the open Poincaré duality
morphism `openDualityMap hj p q hpq : H^p_c(X; ℚ) ⟶ H_q(X; ℚ)` (`p + q = Module.finrank ℝ E`) is
an isomorphism.

## Main declarations

* `AlgebraicGeometry.isIso_openDualityMap_of_range_eq`: transports `IsIso (openDualityMap ...)`
  between two open embeddings `jX : X ⟶ E` and `jY : Y ⟶ E` having the same range.
* `AlgebraicGeometry.isIso_openDualityMap`: open Poincaré duality `openDualityMap hj p q hpq`
  is an isomorphism for every open embedding `j : X ⟶ E` and `p + q = Module.finrank ℝ E`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology TopologicalSpace Topology Simplicial

namespace AlgebraicGeometry

variable {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Auxiliary Categorical and Chain-Level Helpers -/

section Helpers
private abbrev sChain (X : TopCat.{0}) : ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  (TopCat.toSSet.obj X).chainComplex ratMod

private abbrev subHom {X : TopCat.{0}} (S : Set X) : TopCat.of ↥S ⟶ X :=
  TopCat.ofHom (ContinuousMap.subtypeVal S)

private abbrev incHom {X : TopCat.{0}} {S T : Set X} (h : S ⊆ T) :
    TopCat.of ↥S ⟶ TopCat.of ↥T := TopCat.ofHom (ContinuousMap.inclusion h)

private abbrev sMap {Y X : TopCat.{0}} (f : Y ⟶ X) : sChain Y ⟶ sChain X :=
  SSet.chainComplexMap (TopCat.toSSet.map f) ratMod

private abbrev absCap (X : TopCat.{0}) (p q n : ℕ) (h : p + q = n) :=
  TauCeti.ChainComplex.capChain ℚ (X.alexanderWhitneyDiagonal (λ_ ratMod).inv)
    ((TopCat.toSSet.obj X).chainComplexPairing (λ_ ratMod).hom) p q n h

private lemma isOpenEmbedding_comp_hom {Y X Z : TopCat.{0}} {f : Y ⟶ X} {j : X ⟶ Z}
    (hf : IsOpenEmbedding f) (hj : IsOpenEmbedding j) : IsOpenEmbedding (f ≫ j) := by
  simpa using hj.comp hf

private lemma isIso_biprod_map {A B C D : ModuleCat.{0} ℚ} {f : A ⟶ C} {g : B ⟶ D}
    (hf : IsIso f) (hg : IsIso g) : IsIso (biprod.map f g) :=
  ⟨biprod.map (inv f) (inv g), by apply biprod.hom_ext <;> simp, by apply biprod.hom_ext <;> simp⟩

private lemma isIso_of_isColimit_natTrans {J : Type*} [Category J]
    {F₁ F₂ : J ⥤ ModuleCat.{0} ℚ} (α : F₁ ⟶ F₂) (hα : ∀ j, IsIso (α.app j))
    {c₁ : Cocone F₁} {c₂ : Cocone F₂} (hc₁ : IsColimit c₁) (hc₂ : IsColimit c₂)
    (φ : c₁.pt ⟶ c₂.pt) (hφ : ∀ j, c₁.ι.app j ≫ φ = α.app j ≫ c₂.ι.app j) : IsIso φ := by
  have : IsIso α := @NatIso.isIso_of_isIso_app _ _ _ _ _ _ α hα
  let eα := asIso α
  let invMap : c₂.pt ⟶ c₁.pt := hc₂.desc
    { pt := c₁.pt
      ι := { app s := eα.inv.app s ≫ c₁.ι.app s
             naturality s t f := ((reassoc_of% (NatTrans.naturality eα.inv f)) (c₁.ι.app t)).trans
               ((congrArg _ (c₁.w f)).trans (Category.comp_id _).symm) } }
  refine ⟨invMap, ?_, ?_⟩
  · refine hc₁.hom_ext fun s ↦ ?_
    rw [Category.comp_id, ← Category.assoc, hφ s, Category.assoc, hc₂.fac]
    change eα.hom.app s ≫ eα.inv.app s ≫ c₁.ι.app s = c₁.ι.app s
    rw [← Category.assoc, ← NatTrans.comp_app, eα.hom_inv_id, NatTrans.id_app, Category.id_comp]
  · refine hc₂.hom_ext fun s ↦ ?_
    rw [Category.comp_id, hc₂.fac_assoc, Category.assoc, hφ s, ← Category.assoc]
    change (eα.inv.app s ≫ eα.hom.app s) ≫ c₂.ι.app s = c₂.ι.app s
    rw [← NatTrans.comp_app, eα.inv_hom_id, NatTrans.id_app, Category.id_comp]

private lemma openDualityMap_congr {X : TopCat.{0}} {j₁ j₂ : X ⟶ TopCat.of E}
    (h : j₁ = j₂) (hj₁ : IsOpenEmbedding j₁) (hj₂ : IsOpenEmbedding j₂)
    (p q : ℕ) (hpq : p + q = Module.finrank ℝ E) :
    openDualityMap hj₁ p q hpq = openDualityMap hj₂ p q hpq := by subst h; rfl

private lemma ofSubsetMap_id_comp {Y : TopCat.{0}} {A B C : Set Y}
    (h₁ : Set.MapsTo (𝟙 Y) A B) (h₂ : Set.MapsTo (𝟙 Y) B C) :
    TopPair.ofSubsetMap (𝟙 Y) h₁ ≫ TopPair.ofSubsetMap (𝟙 Y) h₂ =
      TopPair.ofSubsetMap (𝟙 Y) (h₂.comp h₁) :=
  TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq h₁ h₂ (h₂.comp h₁) (Category.id_comp _)

private def pairIsoOfEq {Y : TopCat.{0}} {A B : Set Y} (h : A = B) :
    TopPair.ofSubset A ≅ TopPair.ofSubset B where
  hom := TopPair.ofSubsetMap (𝟙 Y) (mapsTo_id_of_subset h.subset)
  inv := TopPair.ofSubsetMap (𝟙 Y) (mapsTo_id_of_subset h.superset)
  hom_inv_id := (ofSubsetMap_id_comp _ _).trans (TopPair.ofSubsetMap_id _)
  inv_hom_id := (ofSubsetMap_id_comp _ _).trans (TopPair.ofSubsetMap_id _)

private lemma ssetChainComplexMap_comp {S₁ S₂ S₃ : SSet.{0}} (f : S₁ ⟶ S₂) (g : S₂ ⟶ S₃) :
    SSet.chainComplexMap (f ≫ g) ratMod =
      SSet.chainComplexMap f ratMod ≫ SSet.chainComplexMap g ratMod :=
  ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj ratMod).map_comp f g

private lemma ssetChainComplexMap_id (S : SSet.{0}) : SSet.chainComplexMap (𝟙 S) ratMod = 𝟙 _ :=
  ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj ratMod).map_id S

/-- Naturality of the absolute rational cap product on singular chains. -/
private lemma absCapChain_naturality {Y X : TopCat.{0}} (f : Y ⟶ X) (p q n : ℕ) (h : p + q = n)
    (φ : (sChain X).X p ⟶ ratMod) :
    absCap Y p q n h ((sMap f).f p ≫ φ) ≫ (sMap f).f q = (sMap f).f n ≫ absCap X p q n h φ :=
  TauCeti.ChainComplex.capChain_naturality _ _ _ _ _ _ _ _
    (TopCat.alexanderWhitneyDiagonal_naturality f (λ_ ratMod).inv)
    (SSet.chainComplexPairing_naturality (TopCat.toSSet.map f) (λ_ ratMod).hom).symm p q n h φ

/-- If a singular cochain `φ` on `X` vanishes on a subspace `S ⊆ X`, then capping any chain pushed
forward from a subset `T ⊆ S` with `φ` yields `0`. -/
private lemma absCapChain_map_eq_zero {X : TopCat.{0}} {T S : Set X} (hTS : T ⊆ S) (p q n : ℕ)
    (h : p + q = n) (φ : (sChain X).X p ⟶ ratMod) (hφ : (sMap (subHom S)).f p ≫ φ = 0)
    (c : (sChain (TopCat.of ↥T)).X n) :
    (absCap X p q n h φ) ((sMap (subHom T)).f n c) = 0 := by
  have hφT : (sMap (subHom T)).f p ≫ φ = 0 := by
    have hfac : incHom hTS ≫ subHom S = subHom T := rfl
    rw [← hfac, sMap, Functor.map_comp, ssetChainComplexMap_comp, HomologicalComplex.comp_f,
      Category.assoc, hφ, comp_zero]
  have hnat := ConcreteCategory.congr_hom (absCapChain_naturality (subHom T) p q n h φ) c
  simp only [ConcreteCategory.comp_apply] at hnat
  rw [← hnat, hφT, map_zero]; exact map_zero ((sMap (subHom T)).f q).hom

private lemma absCapChain_subtypeVal_apply {X : TopCat.{0}} {U : Set X} (p q n : ℕ) (h : p + q = n)
    (φ : (sChain X).X p ⟶ ratMod) (c : (sChain (TopCat.of ↥U)).X n) :
    (sMap (subHom U)).f q ((absCap (TopCat.of ↥U) p q n h ((sMap (subHom U)).f p ≫ φ)) c) =
      (absCap X p q n h φ) ((sMap (subHom U)).f n c) := by
  simpa only [ConcreteCategory.comp_apply] using
    ConcreteCategory.congr_hom (absCapChain_naturality (subHom U) p q n h φ) c

private lemma mono_interUVPairHom_chainComplexMap_f {X : TopCat.{0}} [T2Space X]
    {U V : Set X} (K : Compacts (TopCat.of ↥U)) (L : Compacts (TopCat.of ↥V)) (m : ℕ) :
    Mono ((TopPair.singularChainComplexMap (interUVPairHom K L) ratMod).f m) := by
  let P_UV := TopPair.ofSubset ((compactsInterUV K L : Set (TopCat.of ↥(U ∩ V)))ᶜ)
  let P_AuB := TopPair.ofSubset ((compactsImageSub K : Set X)ᶜ ∪ (compactsImageSub L : Set X)ᶜ)
  let fUV : TopCat.of ↥(U ∩ V) ⟶ X := subHom (U ∩ V)
  have hmono_fUV : Mono (TopCat.toSSet.map fUV) := Functor.map_mono _ _
  have hinj_fUV : Function.Injective
      ((TopCat.toSSet.map fUV).app (Opposite.op (SimplexCategory.mk m))) :=
    (CategoryTheory.mono_iff_injective _).1 inferInstance
  let r₀Fun (σ : (TopCat.toSSet.obj X) _⦋m⦌) : ratMod ⟶ (P_UV.singularChainComplex ratMod).X m :=
    @dite _ (∃ τ : (TopCat.toSSet.obj (TopCat.of ↥(U ∩ V))) _⦋m⦌,
        (TopCat.toSSet.map fUV).app _ τ = σ) (Classical.propDecidable _)
      (fun h ↦ (TopCat.toSSet.obj (TopCat.of ↥(U ∩ V))).ιChainComplex h.choose ≫
        (P_UV.singularChainComplexπ ratMod).f m) (fun _ ↦ 0)
  let r₀ : (sChain X).X m ⟶ (P_UV.singularChainComplex ratMod).X m :=
    Cofan.IsColimit.desc ((TopCat.toSSet.obj X).isColimitChainComplexXCofan ratMod m) r₀Fun
  have hr₀_ι (σ) : (TopCat.toSSet.obj X).ιChainComplex σ ≫ r₀ = r₀Fun σ :=
    ((TopCat.toSSet.obj X).isColimitChainComplexXCofan ratMod m).fac _ ⟨σ⟩
  have hr₀_zero : (SSet.chainComplexMap (TopPair.toSSetPair.obj P_AuB).hom ratMod).f m ≫
      r₀ = 0 := by
    refine SSet.chainComplex_hom_ext fun σ_sub ↦ ?_
    rw [comp_zero]
    change ((TopPair.toSSetPair.obj P_AuB).left.ιChainComplex σ_sub ≫
        (SSet.chainComplexMap (TopPair.toSSetPair.obj P_AuB).hom ratMod).f m) ≫ r₀ = 0
    rw [SSet.ι_chainComplexMap_f]
    let σX : (TopCat.toSSet.obj X) _⦋m⦌ := (TopPair.toSSetPair.obj P_AuB).hom.app _ σ_sub
    change (TopCat.toSSet.obj X).ιChainComplex σX ≫ r₀ = 0
    rw [hr₀_ι σX]
    by_cases h : ∃ τ : (TopCat.toSSet.obj (TopCat.of ↥(U ∩ V))) _⦋m⦌,
        (TopCat.toSSet.map fUV).app _ τ = σX
    · simp only [r₀Fun, h, ↓reduceDIte]
      let τ := h.choose
      have hτ : (TopCat.toSSet.map fUV).app _ τ = σX := h.choose_spec
      have hrange : Set.range ((TopCat.of ↥(U ∩ V)).toSSetObjEquiv _ τ) ⊆
          ((compactsInterUV K L : Set (TopCat.of ↥(U ∩ V)))ᶜ) := by
        rintro _ ⟨t, rfl⟩ hmemKL
        have hmem : X.toSSetObjEquiv _ σX t ∈
            ((compactsImageSub K : Set X)ᶜ ∪ (compactsImageSub L : Set X)ᶜ) :=
          ((TopCat.of ↥((compactsImageSub K : Set X)ᶜ ∪
            (compactsImageSub L : Set X)ᶜ)).toSSetObjEquiv _ σ_sub t).property
        have hval : ((TopCat.of ↥(U ∩ V)).toSSetObjEquiv _ τ t : X) =
            X.toSSetObjEquiv _ ((TopCat.toSSet.map fUV).app _ τ) t := rfl
        rw [← hτ, ← hval] at hmem
        have hKL := (mem_compactsInterUV K L _).1 hmemKL
        exact hmem.elim (fun h ↦ h hKL.1) (fun h ↦ h hKL.2)
      obtain ⟨τ', hτ'⟩ := (TopCat.mem_range_toSSet_subtypeVal_iff
        ((compactsInterUV K L : Set (TopCat.of ↥(U ∩ V)))ᶜ) _ τ).2 hrange
      have hcond := (TopPair.toSSetPair.obj P_UV).chainComplex_condition_f ratMod m
      let τ'_sub : (TopPair.toSSetPair.obj P_UV).left _⦋m⦌ := τ'
      have hτ'_eq : (TopPair.toSSetPair.obj P_UV).hom.app _ τ'_sub = τ := hτ'
      change (TopPair.toSSetPair.obj P_UV).right.ιChainComplex τ ≫
          (P_UV.singularChainComplexπ ratMod).f m = 0
      rw [← hτ'_eq, ← SSet.ι_chainComplexMap_f, Category.assoc, hcond, comp_zero]
    · simp only [r₀Fun, h, ↓reduceDIte]
  let rSpec := CokernelCofork.IsColimit.desc'
    ((TopPair.toSSetPair.obj P_AuB).isColimitCokernelCoforkChainComplexX ratMod m) r₀ hr₀_zero
  let r : (P_AuB.singularChainComplex ratMod).X m ⟶
      (P_UV.singularChainComplex ratMod).X m := rSpec.val
  have hcomp : (TopPair.singularChainComplexMap (interUVPairHom K L) ratMod).f m ≫ r = 𝟙 _ := by
    apply (cancel_epi ((P_UV.singularChainComplexπ ratMod).f m)).1
    rw [Category.comp_id, ← Category.assoc]
    have hnat : (P_UV.singularChainComplexπ ratMod).f m ≫
        (TopPair.singularChainComplexMap (interUVPairHom K L) ratMod).f m =
        (sMap fUV).f m ≫ (P_AuB.singularChainComplexπ ratMod).f m := by
      have h := congrArg (fun φ ↦ φ.f m)
        (SSetPair.chainComplexπ_naturality ratMod (TopPair.toSSetPair.map (interUVPairHom K L)))
      rw [TopPair.toSSetPair_map_right, interUVPairHom_fst] at h; exact h.symm
    refine ((congrArg (· ≫ r) hnat).trans ((Category.assoc _ _ _).trans
      (congrArg ((sMap fUV).f m ≫ ·) rSpec.property))).trans ?_
    refine SSet.chainComplex_hom_ext fun τ ↦ ?_
    change ((TopCat.toSSet.obj (TopCat.of ↥(U ∩ V))).ιChainComplex τ ≫ (sMap fUV).f m) ≫ r₀ =
      (TopCat.toSSet.obj (TopCat.of ↥(U ∩ V))).ιChainComplex τ ≫
        (P_UV.singularChainComplexπ ratMod).f m
    rw [SSet.ι_chainComplexMap_f, hr₀_ι]
    have hex : ∃ τ' : (TopCat.toSSet.obj (TopCat.of ↥(U ∩ V))) _⦋m⦌,
        (TopCat.toSSet.map fUV).app _ τ' = (TopCat.toSSet.map fUV).app _ τ := ⟨τ, rfl⟩
    simp only [r₀Fun, hex, ↓reduceDIte]; rw [hinj_fUV hex.choose_spec]
  exact mono_of_mono_fac hcomp

/-- Splitting an `n`-chain of `smallSingularSubcomplex ![W₀, W₁, W₂]` into chains in
`W₀, W₁, W₂`. -/
private lemma exists_split_three_small {X : TopCat.{0}} (W₀ W₁ W₂ : Set X) (n : ℕ)
    (w : ((X.smallSingularSubcomplex ![W₀, W₁, W₂] : SSet).chainComplex ratMod).X n) :
    ∃ (z₀ : (sChain (TopCat.of ↥W₀)).X n) (z₁ : (sChain (TopCat.of ↥W₁)).X n)
      (z₂ : (sChain (TopCat.of ↥W₂)).X n),
      (SSet.chainComplexMap (X.smallSingularSubcomplex ![W₀, W₁, W₂]).ι ratMod).f n w =
        (sMap (subHom W₀)).f n z₀ + (sMap (subHom W₁)).f n z₁ + (sMap (subHom W₂)).f n z₂ := by
  let W : Fin 3 → Set X := ![W₀, W₁, W₂]
  let S : SSet.{0} := X.smallSingularSubcomplex W
  let idx : S _⦋n⦌ → Fin 3 := fun σ ↦
    ((TopCat.mem_smallSingularSubcomplex_iff X W σ.val).1 σ.property).choose
  have hidx (σ : S _⦋n⦌) : Set.range (X.toSSetObjEquiv _ σ.val) ⊆ W (idx σ) :=
    ((TopCat.mem_smallSingularSubcomplex_iff X W σ.val).1 σ.property).choose_spec
  let mkP (k : Fin 3) (T : Set X) (hT : W k = T) :
      (S.chainComplex ratMod).X n ⟶ (sChain (TopCat.of ↥T)).X n :=
    Cofan.IsColimit.desc (S.isColimitChainComplexXCofan ratMod n) fun σ ↦
      if hk : idx σ = k then
        (TopCat.toSSet.obj (TopCat.of ↥T)).ιChainComplex
          (((TopCat.mem_range_toSSet_subtypeVal_iff T _ σ.val).2 (hT ▸ hk ▸ hidx σ)).choose)
      else 0
  have hmkP_ι (k : Fin 3) (T : Set X) (hT : W k = T) (σ : S _⦋n⦌) :
      S.ιChainComplex σ ≫ mkP k T hT = if hk : idx σ = k then
        (TopCat.toSSet.obj (TopCat.of ↥T)).ιChainComplex
          (((TopCat.mem_range_toSSet_subtypeVal_iff T _ σ.val).2 (hT ▸ hk ▸ hidx σ)).choose)
      else 0 := (S.isColimitChainComplexXCofan ratMod n).fac _ ⟨σ⟩
  let p₀ := mkP 0 W₀ (by simp [W]); let p₁ := mkP 1 W₁ (by simp [W])
  let p₂ := mkP 2 W₂ (by simp [W])
  have hsum : (SSet.chainComplexMap (X.smallSingularSubcomplex W).ι ratMod).f n =
      p₀ ≫ (sMap (subHom W₀)).f n + p₁ ≫ (sMap (subHom W₁)).f n +
        p₂ ≫ (sMap (subHom W₂)).f n := by
    refine SSet.chainComplex_hom_ext fun σ ↦ ?_
    rw [SSet.ι_chainComplexMap_f, Preadditive.comp_add, Preadditive.comp_add,
      ← Category.assoc, ← Category.assoc, ← Category.assoc,
      hmkP_ι 0 W₀ (by simp [W]), hmkP_ι 1 W₁ (by simp [W]), hmkP_ι 2 W₂ (by simp [W])]
    have hspec (k : Fin 3) (T : Set X) (hT : W k = T) (hk : idx σ = k) :
        (TopCat.toSSet.obj (TopCat.of ↥T)).ιChainComplex
            (((TopCat.mem_range_toSSet_subtypeVal_iff T _ σ.val).2 (hT ▸ hk ▸ hidx σ)).choose) ≫
          (sMap (subHom T)).f n = (TopCat.toSSet.obj X).ιChainComplex σ.val := by
      rw [SSet.ι_chainComplexMap_f]
      exact congrArg (TopCat.toSSet.obj X).ιChainComplex
        ((TopCat.mem_range_toSSet_subtypeVal_iff T _ σ.val).2 (hT ▸ hk ▸ hidx σ)).choose_spec
    have hfin3 (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hfin3 (idx σ) with h0 | h1 | h2
    · simp only [h0, ↓reduceDIte, Fin.isValue, Fin.reduceEq, zero_comp, add_zero]
      exact (hspec 0 W₀ (by simp [W]) h0).symm
    · simp only [h1, ↓reduceDIte, Fin.isValue, Fin.reduceEq, zero_comp, zero_add, add_zero]
      exact (hspec 1 W₁ (by simp [W]) h1).symm
    · simp only [h2, ↓reduceDIte, Fin.isValue, Fin.reduceEq, zero_comp, zero_add]
      exact (hspec 2 W₂ (by simp [W]) h2).symm
  refine ⟨p₀ w, p₁ w, p₂ w, ?_⟩
  simpa only [ModuleCat.hom_add, LinearMap.add_apply, ConcreteCategory.comp_apply] using
    ConcreteCategory.congr_hom hsum w

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Excision isomorphism in rational singular homology for `interUVPairHom K L`. -/
private lemma isIso_interUVPairHom_homology {X : TopCat.{0}} {j : X ⟶ TopCat.of E}
    (hj : IsOpenEmbedding j) {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (K : Compacts (TopCat.of ↥U)) (L : Compacts (TopCat.of ↥V)) (m : ℕ) :
    have : T2Space X := hj.isEmbedding.t2Space
    IsIso (TopPair.singularHomologyMap (interUVPairHom K L) ratMod m) := by
  have : T2Space X := hj.isEmbedding.t2Space
  let hjUV := isOpenEmbedding_comp_hom (isOpenEmbedding_subtypeVal_hom (hU.inter hV)) hj
  let mkIso {P Q : TopPair.{0}} (e : P ≅ Q) : IsIso (TopPair.singularHomologyMap e.hom ratMod m) :=
    ⟨TopPair.singularHomologyMap e.inv ratMod m,
      by rw [← TopPair.singularHomologyMap_comp, e.hom_inv_id, TopPair.singularHomologyMap_id],
      by rw [← TopPair.singularHomologyMap_comp, e.inv_hom_id, TopPair.singularHomologyMap_id]⟩
  let e := pairIsoOfEq (show ((compactsImageSub (compactsInterUV K L) : Set X)ᶜ) =
      ((compactsImageSub K : Set X)ᶜ ∪ (compactsImageSub L : Set X)ᶜ) by
    rw [coe_compactsInterUV_map K L, Set.compl_inter])
  dsimp only
  rw [interUVPairHom_eq_comp K L, TopPair.singularHomologyMap_comp]
  have hIsoE := mkIso e
  let K_UV := compactsInterUV K L
  let K_X := compactsImageSub K_UV
  have hmap_eq : K_UV.map (subHom (U ∩ V) ≫ j) (subHom (U ∩ V) ≫ j).hom.continuous =
      K_X.map j j.hom.continuous := by ext y; simp [K_X]
  let eE := pairIsoOfEq (Y := TopCat.of E) (congrArg (fun C : Compacts (TopCat.of E) ↦
    (C : Set (TopCat.of E))ᶜ) hmap_eq)
  let f1 := TopPair.ofSubsetMap (subHom (U ∩ V))
    (TopCat.mapsTo_compl_compacts_map Subtype.val_injective K_UV)
  let f2 := TopPair.ofSubsetMap j (TopCat.mapsTo_compl_compacts_map hj.injective K_X)
  let f12 := TopPair.ofSubsetMap (subHom (U ∩ V) ≫ j)
    (TopCat.mapsTo_compl_compacts_map hjUV.injective K_UV)
  have htri : f1 ≫ f2 = f12 ≫ eE.hom :=
    TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (by simp)
  have hIso1 : IsIso (TopPair.singularHomologyMap f12 ratMod m) := by
    rw [← openLocalHomologyIso_hom hjUV]; exact inferInstance
  have hIso2 : IsIso (TopPair.singularHomologyMap f2 ratMod m) := by
    rw [← openLocalHomologyIso_hom hj]; exact inferInstance
  have hIsoE' := mkIso eE
  have hIsoComp : IsIso (TopPair.singularHomologyMap f1 ratMod m ≫
      TopPair.singularHomologyMap f2 ratMod m) := by
    rw [← TopPair.singularHomologyMap_comp, htri, TopPair.singularHomologyMap_comp]; infer_instance
  have : IsIso (TopPair.singularHomologyMap f1 ratMod m) :=
    IsIso.of_isIso_comp_right _ (TopPair.singularHomologyMap f2 ratMod m)
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ this hIsoE

/-- Comparing the fundamental classes `openFundClass hjUV (compactsInterUV K L)` and
`openFundClass hj (compactsImageSub K ⊔ compactsImageSub L)` in `H_n(X, K_Xᶜ ∪ L_Xᶜ)`. -/
private lemma interUVPairHom_openFundClass_eq {X : TopCat.{0}} {j : X ⟶ TopCat.of E}
    (hj : IsOpenEmbedding j) {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (K : Compacts (TopCat.of ↥U)) (L : Compacts (TopCat.of ↥V)) :
    have : T2Space X := hj.isEmbedding.t2Space
    TopPair.singularHomologyMap (interUVPairHom K L) ratMod (Module.finrank ℝ E)
        (openFundClass (isOpenEmbedding_comp_hom (isOpenEmbedding_subtypeVal_hom (hU.inter hV)) hj)
          (compactsInterUV K L)) =
      TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (𝟙 X) (mapsTo_id_of_subset
          (show ((compactsImageSub K ⊔ compactsImageSub L : Compacts X) : Set X)ᶜ ⊆
              (compactsImageSub K : Set X)ᶜ ∪ (compactsImageSub L : Set X)ᶜ by
            rw [Compacts.coe_sup, Set.compl_union]
            exact Set.inter_subset_left.trans Set.subset_union_left)))
        ratMod (Module.finrank ℝ E)
        (openFundClass hj (compactsImageSub K ⊔ compactsImageSub L)) := by
  have : T2Space X := hj.isEmbedding.t2Space
  let hjUV := isOpenEmbedding_comp_hom (isOpenEmbedding_subtypeVal_hom (hU.inter hV)) hj
  have hle : compactsImageSub (compactsInterUV K L) ≤ compactsImageSub K ⊔ compactsImageSub L := by
    intro x hx; have hx' : x ∈ (compactsImageSub (compactsInterUV K L) : Set X) := hx
    rw [coe_compactsInterUV_map K L] at hx'; exact Or.inl hx'.1
  let e : TopPair.ofSubset ((compactsImageSub (compactsInterUV K L) : Set X)ᶜ) ⟶
      TopPair.ofSubset ((compactsImageSub K : Set X)ᶜ ∪ (compactsImageSub L : Set X)ᶜ) :=
    TopPair.ofSubsetMap (𝟙 X) (mapsTo_id_of_subset
      (by rw [coe_compactsInterUV_map, Set.compl_inter]))
  have h2 : TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl_compacts hle) ≫ e =
      TopPair.ofSubsetMap (𝟙 X) (mapsTo_id_of_subset
        (show ((compactsImageSub K ⊔ compactsImageSub L : Compacts X) : Set X)ᶜ ⊆
            (compactsImageSub K : Set X)ᶜ ∪ (compactsImageSub L : Set X)ᶜ by
          rw [Compacts.coe_sup, Set.compl_union]
          exact Set.inter_subset_left.trans Set.subset_union_left)) :=
    ofSubsetMap_id_comp _ _
  dsimp only
  rw [interUVPairHom_eq_comp K L, TopPair.singularHomologyMap_comp, ConcreteCategory.comp_apply,
    openFundClass_naturality (isOpenEmbedding_subtypeVal_hom (hU.inter hV)) hj hjUV
      (compactsInterUV K L),
    ← h2, TopPair.singularHomologyMap_comp, ConcreteCategory.comp_apply,
    openFundClass_restrict hj hle]

/-- Lifting a relative Mayer–Vietoris connecting morphism `relCochainMVδ hA hB` to absolute
singular cochains `φA, φB` on `X` vanishing on `A` and `B` respectively, with `φA - φB = φ_α` and
`d_X ≫ φA = d_X ≫ φB = φ_ζ`. -/
private lemma exists_cochain_lift_relCochainMVδ {X : TopCat.{0}} {A B : Set X}
    (hA : IsOpen A) (hB : IsOpen B) (p : ℕ)
    (α : (TopPair.ofSubset (A ∩ B)).singularCohomology ratMod ℚ ratMod p)
    (ζ : ((TopPair.ofSubset (A ∪ B)).singularCochainComplex ratMod ℚ ratMod).cycles (p + 1))
    (hζ : ((TopPair.ofSubset (A ∪ B)).singularCochainComplex ratMod ℚ ratMod).homologyπ (p + 1) ζ =
      relCochainMVδ hA hB p (p + 1) rfl α) :
    ∃ (α_cyc : ((TopPair.ofSubset (A ∩ B)).singularCochainComplex ratMod ℚ ratMod).cycles p)
      (φA φB : (sChain X).X p ⟶ ratMod),
      ((TopPair.ofSubset (A ∩ B)).singularCochainComplex ratMod ℚ ratMod).homologyπ p α_cyc = α ∧
      φA - φB = ((TopPair.ofSubset (A ∩ B)).singularChainComplexπ ratMod).f p ≫
        ((TopPair.ofSubset (A ∩ B)).singularCochainComplex ratMod ℚ ratMod).iCycles p α_cyc ∧
      (sChain X).d (p + 1) p ≫ φA =
        ((TopPair.ofSubset (A ∪ B)).singularChainComplexπ ratMod).f (p + 1) ≫
          ((TopPair.ofSubset (A ∪ B)).singularCochainComplex ratMod ℚ ratMod).iCycles (p + 1) ζ ∧
      (sChain X).d (p + 1) p ≫ φB =
        ((TopPair.ofSubset (A ∪ B)).singularChainComplexπ ratMod).f (p + 1) ≫
          ((TopPair.ofSubset (A ∪ B)).singularCochainComplex ratMod ℚ ratMod).iCycles (p + 1) ζ ∧
      (sMap (subHom A)).f p ≫ φA = 0 ∧ (sMap (subHom B)).f p ≫ φB = 0 := by
  let P_AB := TopPair.ofSubset (A ∩ B); let P_A := TopPair.ofSubset A
  let P_B := TopPair.ofSubset B; let P_AuB := TopPair.ofSubset (A ∪ B)
  let idPair {W₁ W₂ : Set X} (hW : W₁ ⊆ W₂) : TopPair.ofSubset W₁ ⟶ TopPair.ofSubset W₂ :=
    TopPair.ofSubsetMap (𝟙 X) (mapsTo_id_of_subset hW)
  let coMap {P Q : SSetPair.{0}} (f : P ⟶ Q) :=
    SSetPair.cochainComplexMap (R := ratMod) (k := ℚ) (M := ratMod) f
  have hmonoR :
      Mono (TopPair.toSSetPair.map (idPair (Set.inter_subset_left : A ∩ B ⊆ A))).right := by
    rw [TopPair.toSSetPair_map_right, TopPair.ofSubsetMap_fst]
    exact (TopCat.toSSet.map_id X).symm ▸ (inferInstance : Mono (𝟙 _))
  have hmonoL :
      Mono (TopPair.toSSetPair.map (idPair (Set.inter_subset_left : A ∩ B ⊆ A))).left := by
    let g := TopPair.toSSetPair.map (idPair (Set.inter_subset_left : A ∩ B ⊆ A))
    have hcomp : Mono (g.left ≫ (TopPair.toSSetPair.obj P_A).hom) := by
      change Mono ((𝟭 SSet).map g.left ≫ (TopPair.toSSetPair.obj P_A).hom)
      rw [g.w]; exact mono_comp _ _
    exact mono_of_mono g.left (TopPair.toSSetPair.obj P_A).hom
  have hS_co := SSetPair.shortExact_mayerVietorisCochainShortComplex ratMod ℚ ratMod
    (relMVIsPushoutLeft A B) (relMVIsPushoutRight A B)
  let ζ_small := HomologicalComplex.cyclesMap
    (coMap (TopCat.smallSingularSubcomplexPairToUnion A B)) (p + 1) ζ
  have hδ_co : (hS_co.δ p (p + 1) (by simp)).hom α =
      (((X.smallSingularSubcomplex ![A, B]).pair.chainComplex ratMod).linearYonedaObj ℚ
        ratMod).homologyπ (p + 1) ζ_small := by
    have hcomp := ConcreteCategory.congr_hom
      (relCochainMVδ_comp_smallPairToUnion hA hB p (p + 1) rfl) α
    rw [ConcreteCategory.comp_apply, ← hζ,
      HomologicalComplex.moduleCat_homologyMap_homologyπ] at hcomp
    exact (ConcreteCategory.congr_hom (SSetPair.mayerVietorisCochainδ_def ratMod ℚ ratMod
      (relMVIsPushoutLeft A B) (relMVIsPushoutRight A B) p (p + 1) rfl) α).symm.trans hcomp.symm
  obtain ⟨y₂, α_cyc, hy₂_d, hy₂_g, hα_cyc⟩ :=
    hS_co.moduleCat_exists_d_eq_of_δ_eq p (p + 1) (by simp) α ζ_small hδ_co
  let CA := P_A.singularCochainComplex ratMod ℚ ratMod
  let CB := P_B.singularCochainComplex ratMod ℚ ratMod
  let CSm := ((X.smallSingularSubcomplex ![A, B]).pair.chainComplex ratMod).linearYonedaObj ℚ ratMod
  let fA := coMap (relMVToSmallPair A B (i := 0) (Matrix.cons_val_zero A ![B]).superset)
  let fB := coMap (relMVToSmallPair A B (i := 1)
    ((Matrix.cons_val_one A ![B]).trans (Matrix.cons_val_zero B ![])).superset)
  let yA : (P_A.singularChainComplex ratMod).X p ⟶ ratMod := (biprod.fst : CA ⊞ CB ⟶ CA).f p y₂
  let yB : (P_B.singularChainComplex ratMod).X p ⟶ ratMod := (biprod.snd : CA ⊞ CB ⟶ CB).f p y₂
  let φζ : (P_AuB.singularChainComplex ratMod).X (p + 1) ⟶ ratMod :=
    (P_AuB.singularCochainComplex ratMod ℚ ratMod).iCycles (p + 1) ζ
  have hy₂_d' : ((CA ⊞ CB).d p (p + 1)) y₂ =
      (biprod.lift fA fB).f (p + 1) (CSm.iCycles (p + 1) ζ_small) := hy₂_d
  have hidR {W₁ W₂ : Set X} (hW : W₁ ⊆ W₂) :
      (TopPair.toSSetPair.map (idPair hW)).right = 𝟙 (TopCat.toSSet.obj X) := by
    rw [TopPair.toSSetPair_map_right, TopPair.ofSubsetMap_fst]; exact TopCat.toSSet.map_id X
  have hπ_id (W₁ W₂ : Set X) (hW : W₁ ⊆ W₂) (m : ℕ) :
      ((TopPair.ofSubset W₁).singularChainComplexπ ratMod).f m ≫
        (TopPair.singularChainComplexMap (idPair hW) ratMod).f m =
        ((TopPair.ofSubset W₂).singularChainComplexπ ratMod).f m := by
    have h := congrArg (fun φ ↦ φ.f m)
      (SSetPair.chainComplexπ_naturality ratMod (TopPair.toSSetPair.map (idPair hW)))
    have hr : (SSet.chainComplexMap (TopPair.toSSetPair.map (idPair hW)).right ratMod).f m =
        𝟙 ((sChain X).X m) :=
      (congrArg (fun g ↦ (SSet.chainComplexMap g ratMod).f m) (hidR hW)).trans
        (congrArg (fun φ ↦ φ.f m) (ssetChainComplexMap_id (TopCat.toSSet.obj X)))
    exact h.symm.trans ((congrArg (· ≫ _) hr).trans (Category.id_comp _))
  have hfac_small (W : Set X) (i : Fin 2) (hW : W ⊆ ![A, B] i) (hWU : W ⊆ A ∪ B) :
      relMVToSmallPair A B hW ≫ TopCat.smallSingularSubcomplexPairToUnion A B =
        TopPair.toSSetPair.map (idPair hWU) := by
    refine MorphismProperty.Arrow.Hom.ext ?_ ?_
    · have : Mono (TopCat.toSSet.map (subHom (A ∪ B))) := Functor.map_mono _ _
      apply (cancel_mono (TopCat.toSSet.map (subHom (A ∪ B)))).1
      have hL : (relMVToSmallPair A B hW ≫ TopCat.smallSingularSubcomplexPairToUnion A B).left ≫
          TopCat.toSSet.map (subHom (A ∪ B)) = TopCat.toSSet.map (subHom W) := by
        rw [MorphismProperty.Comma.comp_left, TopCat.smallSingularSubcomplexPairToUnion_left]
        exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          (TopCat.smallSingularSubcomplexToUnion_comp A B)).trans
          (TopCat.toSmallSingularSubcomplex_ι ![A, B] hW))
      have hR : (TopPair.toSSetPair.map (idPair hWU)).left ≫ TopCat.toSSet.map (subHom (A ∪ B)) =
          TopCat.toSSet.map (subHom W) :=
        ((TopPair.toSSetPair.map (idPair hWU)).w).trans
          ((congrArg (_ ≫ ·) (hidR hWU)).trans (Category.comp_id _))
      exact hL.trans hR.symm
    · rw [MorphismProperty.Comma.comp_right, TopCat.smallSingularSubcomplexPairToUnion_right]
      exact (Category.comp_id _).trans (hidR hWU).symm
  have hcomp_side (W : Set X) (i : Fin 2) (hW : W ⊆ ![A, B] i) (hWU : W ⊆ A ∪ B) :
      (coMap (relMVToSmallPair A B hW)).f (p + 1)
        ((coMap (TopCat.smallSingularSubcomplexPairToUnion A B)).f (p + 1)
          ((P_AuB.singularCochainComplex ratMod ℚ ratMod).iCycles (p + 1) ζ)) =
        (TopPair.singularChainComplexMap (idPair hWU) ratMod).f (p + 1) ≫ φζ := by
    have hcomp : coMap (TopCat.smallSingularSubcomplexPairToUnion A B) ≫
          coMap (relMVToSmallPair A B hW) = coMap (TopPair.toSSetPair.map (idPair hWU)) :=
      (SSetPair.cochainComplexMap_comp (R := ratMod) (k := ℚ) (M := ratMod)
        (relMVToSmallPair A B hW) (TopCat.smallSingularSubcomplexPairToUnion A B)).symm.trans
        (congrArg coMap (hfac_small W i hW hWU))
    exact ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.f (p + 1)) hcomp)
      ((P_AuB.singularCochainComplex ratMod ℚ ratMod).iCycles (p + 1) ζ)
  have hπ_d (W : Set X) (hWU : W ⊆ A ∪ B)
      (yW : ((TopPair.ofSubset W).singularChainComplex ratMod).X p ⟶ ratMod)
      (hdyW : ((TopPair.ofSubset W).singularChainComplex ratMod).d (p + 1) p ≫ yW =
        (TopPair.singularChainComplexMap (idPair hWU) ratMod).f (p + 1) ≫ φζ) :
      (sChain X).d (p + 1) p ≫ ((TopPair.ofSubset W).singularChainComplexπ ratMod).f p ≫ yW =
        (P_AuB.singularChainComplexπ ratMod).f (p + 1) ≫ φζ := by
    have hcommπ := ((TopPair.ofSubset W).singularChainComplexπ ratMod).comm (p + 1) p
    have hd_step : ((TopPair.ofSubset W).singularChainComplexπ ratMod).f (p + 1) ≫
        (((TopPair.ofSubset W).singularChainComplex ratMod).d (p + 1) p ≫ yW) =
        (P_AuB.singularChainComplexπ ratMod).f (p + 1) ≫ φζ := by
      rw [hdyW, ← Category.assoc, hπ_id W (A ∪ B) hWU (p + 1)]; rfl
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ yW) hcommπ.symm).trans
      ((Category.assoc _ _ _).trans hd_step))
  have hcy := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
    (coMap (TopCat.smallSingularSubcomplexPairToUnion A B)) (p + 1)) ζ
  let φA : (sChain X).X p ⟶ ratMod := (P_A.singularChainComplexπ ratMod).f p ≫ yA
  let φB : (sChain X).X p ⟶ ratMod := (P_B.singularChainComplexπ ratMod).f p ≫ yB
  refine ⟨α_cyc, φA, φB, hα_cyc, ?_, ?_, ?_, ?_, ?_⟩
  · let gA := coMap (TopPair.toSSetPair.map (idPair (Set.inter_subset_left : A ∩ B ⊆ A)))
    let gB := coMap (TopPair.toSSetPair.map (idPair (Set.inter_subset_right : A ∩ B ⊆ B)))
    have hdesc : biprod.desc gA (-gB) = biprod.fst ≫ gA - biprod.snd ≫ gB := by
      rw [← Category.id_comp (biprod.desc gA (-gB)), ← biprod.total, Preadditive.add_comp,
        Category.assoc, biprod.inl_desc, Category.assoc, biprod.inr_desc, Preadditive.comp_neg,
        sub_eq_add_neg]
    have hg_eq : (TopPair.singularChainComplexMap (idPair Set.inter_subset_left) ratMod).f p ≫ yA -
        (TopPair.singularChainComplexMap (idPair Set.inter_subset_right) ratMod).f p ≫ yB =
        (P_AB.singularCochainComplex ratMod ℚ ratMod).iCycles p α_cyc :=
      (ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.f p) hdesc) y₂).symm.trans hy₂_g
    have hstep : (P_AB.singularChainComplexπ ratMod).f p ≫
        ((TopPair.singularChainComplexMap (idPair Set.inter_subset_left) ratMod).f p ≫ yA -
          (TopPair.singularChainComplexMap (idPair Set.inter_subset_right) ratMod).f p ≫ yB) =
        φA - φB := by
      rw [Preadditive.comp_sub, ← Category.assoc, ← Category.assoc,
        hπ_id (A ∩ B) A Set.inter_subset_left p, hπ_id (A ∩ B) B Set.inter_subset_right p]; rfl
    exact hstep.symm.trans (congrArg _ hg_eq)
  · apply hπ_d A Set.subset_union_left yA
    have hfst_d := congrArg ((biprod.fst : CA ⊞ CB ⟶ CA).f (p + 1)) hy₂_d'
    have hcomm := ConcreteCategory.congr_hom ((biprod.fst : CA ⊞ CB ⟶ CA).comm p (p + 1)) y₂
    have hlift := ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.f (p + 1))
      (biprod.lift_fst fA fB)) (CSm.iCycles (p + 1) ζ_small)
    simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply] at hcomm hlift
    exact (hcomm.trans (hfst_d.trans hlift)).trans ((congrArg (fA.f (p + 1)) hcy).trans
      (hcomp_side A 0 (Matrix.cons_val_zero A ![B]).superset Set.subset_union_left))
  · apply hπ_d B Set.subset_union_right yB
    have hsnd_d := congrArg ((biprod.snd : CA ⊞ CB ⟶ CB).f (p + 1)) hy₂_d'
    have hcomm := ConcreteCategory.congr_hom ((biprod.snd : CA ⊞ CB ⟶ CB).comm p (p + 1)) y₂
    have hlift := ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.f (p + 1))
      (biprod.lift_snd fA fB)) (CSm.iCycles (p + 1) ζ_small)
    simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply] at hcomm hlift
    exact (hcomm.trans (hsnd_d.trans hlift)).trans ((congrArg (fB.f (p + 1)) hcy).trans
      (hcomp_side B 1 ((Matrix.cons_val_one A ![B]).trans
        (Matrix.cons_val_zero B ![])).superset Set.subset_union_right))
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ yA) ((TopPair.toSSetPair.obj P_A).chainComplex_condition_f ratMod p)).trans
        zero_comp)
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ yB) ((TopPair.toSSetPair.obj P_B).chainComplex_condition_f ratMod p)).trans
        zero_comp)

/-- Boundary calculation for one half of the Mayer–Vietoris lift of a capped cycle. -/
private lemma capChain_d_half {X : TopCat.{0}} {U W₀ W₁ W₂ A_side S_kill S_bd : Set X}
    (h0U : W₀ ⊆ U) (h1U : W₁ ⊆ U) (h0kill : W₀ ⊆ S_kill) (h2A : W₂ ⊆ A_side) (hbdA : S_bd ⊆ A_side)
    (p q' n : ℕ) (hn : p + (q' + 1) = n) (hn' : (p + 1) + q' = n)
    (φ : (sChain X).X p ⟶ ratMod) (φ_ζ : (sChain X).X (p + 1) ⟶ ratMod)
    (hdφ : (sChain X).d (p + 1) p ≫ φ = φ_ζ)
    (hφA : (sMap (subHom A_side)).f p ≫ φ = 0)
    (hφζ : (sMap (subHom S_kill)).f (p + 1) ≫ φ_ζ = 0)
    (z : (sChain X).X n) (z₀ : (sChain (TopCat.of ↥W₀)).X n)
    (z₁ : (sChain (TopCat.of ↥W₁)).X n) (z₂ : (sChain (TopCat.of ↥W₂)).X n)
    (hz : z = (sMap (subHom W₀)).f n z₀ + (sMap (subHom W₁)).f n z₁ + (sMap (subHom W₂)).f n z₂)
    (b : (sChain (TopCat.of ↥S_bd)).X (p + q'))
    (hb : (sMap (subHom S_bd)).f (p + q') b = (sChain X).d n (p + q') z) :
    (sChain (TopCat.of ↥U)).d (q' + 1) q'
      ((absCap (TopCat.of ↥U) p (q' + 1) n hn ((sMap (subHom U)).f p ≫ φ))
        ((sMap (incHom h0U)).f n z₀ + (sMap (incHom h1U)).f n z₁)) =
      (sMap (incHom h1U)).f q'
        ((-((-1 : ℤ) ^ p)) •
          (absCap (TopCat.of ↥W₁) (p + 1) q' n hn' ((sMap (subHom W₁)).f (p + 1) ≫ φ_ζ)) z₁) := by
  obtain rfl : n = p + q' + 1 := by omega
  let zU : (sChain (TopCat.of ↥U)).X (p + q' + 1) :=
    (sMap (incHom h0U)).f (p + q' + 1) z₀ + (sMap (incHom h1U)).f (p + q' + 1) z₁
  have hmono : Mono ((sMap (subHom U)).f q') := inferInstanceAs (Mono ((sMap (subHom U)).f q'))
  apply (ModuleCat.mono_iff_injective ((sMap (subHom U)).f q')).1 hmono
  have hcomm := ConcreteCategory.congr_hom ((sMap (subHom U)).comm (q' + 1) q')
    ((absCap (TopCat.of ↥U) p (q' + 1) (p + q' + 1) hn ((sMap (subHom U)).f p ≫ φ)) zU)
  simp only [ConcreteCategory.comp_apply] at hcomm
  change (sMap (subHom U)).f q'
      ((sChain (TopCat.of ↥U)).d (q' + 1) q'
        ((absCap (TopCat.of ↥U) p (q' + 1) (p + q' + 1) hn ((sMap (subHom U)).f p ≫ φ)) zU)) = _
  rw [← hcomm, absCapChain_subtypeVal_apply p (q' + 1) (p + q' + 1) hn φ zU]
  have hbound := ConcreteCategory.congr_hom
    (TauCeti.ChainComplex.capChain_comp_d (k := ℚ)
      (X.alexanderWhitneyDiagonal (λ_ ratMod).inv)
      ((TopCat.toSSet.obj X).chainComplexPairing (λ_ ratMod).hom) p q' (p + q') rfl φ)
    ((sMap (subHom U)).f (p + q' + 1) zU)
  simp only [ConcreteCategory.comp_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply,
    ModuleCat.hom_sub, LinearMap.sub_apply] at hbound
  rw [hbound, hdφ]
  have hzU_X : (sMap (subHom U)).f (p + q' + 1) zU =
      (sMap (subHom W₀)).f (p + q' + 1) z₀ + (sMap (subHom W₁)).f (p + q' + 1) z₁ := by
    simp only [zU, map_add, ← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f,
      sMap, ← Functor.map_comp]
    rfl
  have hdzU : (sChain X).d (p + q' + 1) (p + q') ((sMap (subHom U)).f (p + q' + 1) zU) =
      (sChain X).d (p + q' + 1) (p + q') z -
        (sMap (subHom W₂)).f (p + q') ((sChain (TopCat.of ↥W₂)).d (p + q' + 1) (p + q') z₂) := by
    have hsub : (sMap (subHom U)).f (p + q' + 1) zU = z - (sMap (subHom W₂)).f (p + q' + 1) z₂ := by
      rw [hzU_X, hz]; abel
    rw [hsub, map_sub]
    congr 1
    simpa only [ConcreteCategory.comp_apply] using
      ConcreteCategory.congr_hom ((sMap (subHom W₂)).comm (p + q' + 1) (p + q')) z₂
  have hterm1 : (absCap X p q' (p + q') rfl φ)
      ((sChain X).d (p + q' + 1) (p + q') ((sMap (subHom U)).f (p + q' + 1) zU)) = 0 := by
    rw [hdzU, map_sub, ← hb,
      absCapChain_map_eq_zero hbdA p q' (p + q') rfl φ hφA b,
      absCapChain_map_eq_zero h2A p q' (p + q') rfl φ hφA _, sub_self]
  have hterm2 : (absCap X (p + 1) q' (p + q' + 1) hn' φ_ζ) ((sMap (subHom U)).f (p + q' + 1) zU) =
      (sMap (subHom W₁)).f q'
        ((absCap (TopCat.of ↥W₁) (p + 1) q' (p + q' + 1) hn'
          ((sMap (subHom W₁)).f (p + 1) ≫ φ_ζ)) z₁) := by
    rw [hzU_X, map_add, absCapChain_map_eq_zero h0kill (p + 1) q' (p + q' + 1) hn' φ_ζ hφζ z₀,
      zero_add]
    exact (absCapChain_subtypeVal_apply (p + 1) q' (p + q' + 1) hn' φ_ζ z₁).symm
  rw [hterm1, hterm2, zero_sub, smul_neg, ← neg_smul, map_zsmul, map_zsmul]
  congr 1
  have hW₁_fac : (sMap (incHom h1U)).f q' ≫ (sMap (subHom U)).f q' = (sMap (subHom W₁)).f q' := by
    rw [← HomologicalComplex.comp_f, sMap, sMap, sMap, ← ssetChainComplexMap_comp,
      ← Functor.map_comp]; rfl
  exact (ConcreteCategory.congr_hom hW₁_fac _).symm

end Helpers

/-! ### Mayer–Vietoris Compatibility Squares -/

section MayerVietorisSquares

/-- The first Mayer–Vietoris square: `csMVToBiprod` commutes with `openDualityMap`. -/
@[reassoc]
private lemma csMVToBiprod_comp_openDualityMap {X : TopCat.{0}} {j : X ⟶ TopCat.of E}
    (hj : IsOpenEmbedding j) {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (p q : ℕ) (hpq : p + q = Module.finrank ℝ E) :
    have : T2Space X := hj.isEmbedding.t2Space
    have : T2Space (TopCat.of ↥U) := (isOpenEmbedding_subtypeVal_hom hU).isEmbedding.t2Space
    have : T2Space (TopCat.of ↥V) := (isOpenEmbedding_subtypeVal_hom hV).isEmbedding.t2Space
    csMVToBiprod hU hV p ≫
        biprod.map (openDualityMap (isOpenEmbedding_comp_hom (isOpenEmbedding_subtypeVal_hom hU) hj)
          p q hpq)
          (openDualityMap (isOpenEmbedding_comp_hom (isOpenEmbedding_subtypeVal_hom hV) hj)
            p q hpq) =
      openDualityMap (isOpenEmbedding_comp_hom (isOpenEmbedding_subtypeVal_hom (hU.inter hV)) hj)
          p q hpq ≫
        SSet.mayerVietorisToBiprod ratMod
          (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left)))
          (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right)))
          q := by
  have : T2Space X := hj.isEmbedding.t2Space
  have : T2Space (TopCat.of ↥U) := (isOpenEmbedding_subtypeVal_hom hU).isEmbedding.t2Space
  have : T2Space (TopCat.of ↥V) := (isOpenEmbedding_subtypeVal_hom hV).isEmbedding.t2Space
  let hjU := isOpenEmbedding_comp_hom (isOpenEmbedding_subtypeVal_hom hU) hj
  let hjV := isOpenEmbedding_comp_hom (isOpenEmbedding_subtypeVal_hom hV) hj
  let hjUV := isOpenEmbedding_comp_hom (isOpenEmbedding_subtypeVal_hom (hU.inter hV)) hj
  let mv := SSet.mayerVietorisToBiprod ratMod
    (TopCat.toSSet.map (incHom (Set.inter_subset_left (s := U) (t := V))))
    (TopCat.toSSet.map (incHom (Set.inter_subset_right (s := U) (t := V)))) q
  apply biprod.hom_ext
  · simp only [Category.assoc, biprod.map_fst, csMVToBiprod_fst_assoc]
    have hR := (Category.assoc (openDualityMap hjUV p q hpq) mv biprod.fst).trans
      (congrArg (_ ≫ ·) (SSet.mayerVietorisToBiprod_fst ratMod _ _ q))
    exact ((compactSupportCohomologyExtend_comp_openDualityMap
      (isOpenEmbedding_incl_inter_left (U := U) hV) hjU
      (isOpenEmbedding_comp_hom (isOpenEmbedding_incl_inter_left (U := U) hV) hjU) p q hpq).trans
      (congrArg (· ≫ _) (openDualityMap_congr (by ext x; rfl) _ hjUV p q hpq))).trans hR.symm
  · simp only [Category.assoc, biprod.map_snd, csMVToBiprod_snd_assoc, Preadditive.neg_comp]
    have hR := (Category.assoc (openDualityMap hjUV p q hpq) mv biprod.snd).trans
      ((congrArg (_ ≫ ·) (SSet.mayerVietorisToBiprod_snd ratMod _ _ q)).trans
        (Preadditive.comp_neg _ _))
    refine Eq.trans ?_ hR.symm
    congr 1
    let hR' := isOpenEmbedding_incl_inter_right (V := V) hU
    exact (compactSupportCohomologyExtend_comp_openDualityMap hR' hjV
      (isOpenEmbedding_comp_hom hR' hjV) p q hpq).trans
      (congrArg (· ≫ _) (openDualityMap_congr (by ext x; rfl) _ hjUV p q hpq))

/-- The second Mayer–Vietoris square: `csMVFromBiprod` commutes with `openDualityMap`. -/
@[reassoc]
private lemma csMVFromBiprod_comp_openDualityMap {X : TopCat.{0}} {j : X ⟶ TopCat.of E}
    (hj : IsOpenEmbedding j) {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (p q : ℕ) (hpq : p + q = Module.finrank ℝ E) :
    have : T2Space X := hj.isEmbedding.t2Space
    csMVFromBiprod hU hV p ≫ openDualityMap hj p q hpq =
      biprod.map (openDualityMap (isOpenEmbedding_comp_hom (isOpenEmbedding_subtypeVal_hom hU) hj)
          p q hpq)
          (openDualityMap (isOpenEmbedding_comp_hom (isOpenEmbedding_subtypeVal_hom hV) hj)
            p q hpq) ≫
        SSet.mayerVietorisFromBiprod ratMod
          (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
          (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V))) q := by
  have : T2Space X := hj.isEmbedding.t2Space
  let hjU := isOpenEmbedding_comp_hom (isOpenEmbedding_subtypeVal_hom hU) hj
  let hjV := isOpenEmbedding_comp_hom (isOpenEmbedding_subtypeVal_hom hV) hj
  let bm := biprod.map (openDualityMap hjU p q hpq) (openDualityMap hjV p q hpq)
  let mv := SSet.mayerVietorisFromBiprod ratMod
    (TopCat.toSSet.map (subHom U)) (TopCat.toSSet.map (subHom V)) q
  apply biprod.hom_ext'
  · rw [inl_csMVFromBiprod_assoc]
    have hR := (Category.assoc biprod.inl bm mv).symm.trans
      ((congrArg (· ≫ _) (biprod.inl_map _ _)).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (SSet.inl_mayerVietorisFromBiprod ratMod _ _ q))))
    exact (compactSupportCohomologyExtend_comp_openDualityMap
      (isOpenEmbedding_subtypeVal_hom hU) hj hjU p q hpq).trans hR.symm
  · rw [inr_csMVFromBiprod_assoc]
    have hR := (Category.assoc biprod.inr bm mv).symm.trans
      ((congrArg (· ≫ _) (biprod.inr_map _ _)).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (SSet.inr_mayerVietorisFromBiprod ratMod _ _ q))))
    exact (compactSupportCohomologyExtend_comp_openDualityMap
      (isOpenEmbedding_subtypeVal_hom hV) hj hjV p q hpq).trans hR.symm

/-- **Square 3 of Open Poincaré Duality**: for an open cover `U ∪ V = X`, the open Poincaré duality
morphism intertwines `csMVδ` with `TopCat.mayerVietorisδ`, up to the sign `-(-1)^p`. -/
private theorem openDualityMap_comp_mayerVietorisδ {X : TopCat.{0}} {j : X ⟶ TopCat.of E}
    (hj : IsOpenEmbedding j) {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (p p' q q' : ℕ) (hp : p + 1 = p') (hq : q' + 1 = q)
    (hpq : p + q = Module.finrank ℝ E) (hp'q' : p' + q' = Module.finrank ℝ E) :
    have : T2Space X := hj.isEmbedding.t2Space
    have : LocallyCompactSpace X := hj.locallyCompactSpace
    openDualityMap hj p q hpq ≫ TopCat.mayerVietorisδ ratMod hU hV hUV q q' hq =
      (-((-1 : ℤ) ^ p)) • (csMVδ hU hV hUV p p' hp ≫
        openDualityMap (isOpenEmbedding_comp_hom (isOpenEmbedding_subtypeVal_hom (hU.inter hV)) hj)
          p' q' hp'q') := by
  subst hp; subst hq
  have : T2Space X := hj.isEmbedding.t2Space; have : LocallyCompactSpace X := hj.locallyCompactSpace
  let hjUV := isOpenEmbedding_comp_hom (isOpenEmbedding_subtypeVal_hom (hU.inter hV)) hj
  let n : ℕ := Module.finrank ℝ E; have hn : p + (q' + 1) = n := hpq
  have hn' : (p + 1) + q' = n := hp'q'
  refine TopCat.compactSupportCohomology_hom_ext fun M ↦ ?_
  obtain ⟨K, L, hM⟩ := exists_compacts_union_subset hU hV hUV M
  rw [← TopCat.singularCohomologyMap_comp_compactSupportCohomologyι p hM]
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg
    (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
      (TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl_compacts hM)) p ≫ ·) ?_
  have hR : TopCat.compactSupportCohomologyι (R := ratMod) (k := ℚ) (M := ratMod) p
        (compactsImageSub K ⊔ compactsImageSub L) ≫
      ((-((-1 : ℤ) ^ p)) • (csMVδ hU hV hUV p (p + 1) rfl ≫
        openDualityMap hjUV (p + 1) q' hp'q')) =
      (-((-1 : ℤ) ^ p)) • (csMVδCompAux K L p (p + 1) rfl ≫
        openDualityMap hjUV (p + 1) q' hp'q') := by
    rw [Preadditive.comp_zsmul,
      compactSupportCohomologyι_comp_csMVδ_assoc hU hV hUV K L p (p + 1) rfl]
  refine ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (compactSupportCohomologyι_openDualityMap hj p (q' + 1) hpq _))).trans
    (Eq.trans ?_ hR.symm)
  refine ConcreteCategory.hom_ext _ _ fun α₀ ↦ ?_
  change TopCat.mayerVietorisδ ratMod hU hV hUV (q' + 1) q' rfl
      (openDualityComp hj p (q' + 1) hpq (compactsImageSub K ⊔ compactsImageSub L) α₀) =
    (-((-1 : ℤ) ^ p)) • ((csMVδCompAux K L p (p + 1) rfl ≫
      openDualityMap hjUV (p + 1) q' hp'q') α₀)
  rw [openDualityComp_apply]
  let A : Set X := (compactsImageSub K : Set X)ᶜ; let B : Set X := (compactsImageSub L : Set X)ᶜ
  have hA : IsOpen A := (compactsImageSub K).isCompact.isClosed.isOpen_compl
  have hB : IsOpen B := (compactsImageSub L).isCompact.isClosed.isOpen_compl
  let P_KL := TopPair.ofSubset ((compactsImageSub K ⊔ compactsImageSub L : Compacts X) : Set X)ᶜ
  let P_AB := TopPair.ofSubset (A ∩ B); let P_AuB := TopPair.ofSubset (A ∪ B)
  let P_UV := TopPair.ofSubset ((compactsInterUV K L : Set (TopCat.of ↥(U ∩ V)))ᶜ)
  let eAB : P_AB ≅ P_KL := pairIsoOfEq (by simp [A, B, Compacts.coe_sup])
  let α : P_AB.singularCohomology ratMod ℚ ratMod p := TopPair.singularCohomologyMap eAB.hom p α₀
  let μ_AB : ↥(P_AB.singularHomology ratMod n) :=
    TopPair.singularHomologyMap eAB.inv ratMod n
      (openFundClass hj (compactsImageSub K ⊔ compactsImageSub L))
  let μ_UV : ↥(P_UV.singularHomology ratMod n) := openFundClass hjUV (compactsInterUV K L)
  have hlhs_cap : (P_KL.singularCap ℚ (λ_ ratMod).inv (λ_ ratMod).hom p (q' + 1) n hn α₀)
      (openFundClass hj (compactsImageSub K ⊔ compactsImageSub L)) =
      (P_AB.singularCap ℚ (λ_ ratMod).inv (λ_ ratMod).hom p (q' + 1) n hn α) μ_AB := by
    have hnat := ConcreteCategory.congr_hom
      (TopPair.singularCap_naturality eAB.hom ℚ (λ_ ratMod).inv (λ_ ratMod).hom p (q' + 1) n hn α₀)
      μ_AB
    simp only [ConcreteCategory.comp_apply] at hnat
    have hid : ((singularHomologyFunctor (ModuleCat.{0} ℚ) (q' + 1)).obj ratMod).map
        (TopPair.Hom.fst eAB.hom)
        ((P_AB.singularCap ℚ (λ_ ratMod).inv (λ_ ratMod).hom p (q' + 1) n hn α) μ_AB) =
        (P_AB.singularCap ℚ (λ_ ratMod).inv (λ_ ratMod).hom p (q' + 1) n hn α) μ_AB :=
      ConcreteCategory.congr_hom
        ((congrArg ((singularHomologyFunctor (ModuleCat.{0} ℚ) (q' + 1)).obj ratMod).map
          (TopPair.ofSubsetMap_fst (𝟙 X) _)).trans
          (((singularHomologyFunctor (ModuleCat.{0} ℚ) (q' + 1)).obj ratMod).map_id X)) _
    have hμ : TopPair.singularHomologyMap eAB.hom ratMod n μ_AB =
        openFundClass hj (compactsImageSub K ⊔ compactsImageSub L) := by
      change (TopPair.singularHomologyMap eAB.inv ratMod n ≫
        TopPair.singularHomologyMap eAB.hom ratMod n) _ = _
      rw [← TopPair.singularHomologyMap_comp, eAB.inv_hom_id, TopPair.singularHomologyMap_id,
        ModuleCat.id_apply]
    exact ((congrArg _ hμ.symm).trans hnat.symm).trans hid
  have hrhs_cap : (csMVδCompAux K L p (p + 1) rfl ≫ openDualityMap hjUV (p + 1) q' hp'q') α₀ =
      (P_UV.singularCap ℚ (λ_ ratMod).inv (λ_ ratMod).hom (p + 1) q' n hn'
        (TopPair.singularCohomologyMap (interUVPairHom K L) (p + 1)
          (relCochainMVδ hA hB p (p + 1) rfl α))) μ_UV := by
    rw [csMVδCompAux_eq K L p (p + 1) rfl]
    simp only [Category.assoc, compactSupportCohomologyι_openDualityMap,
      ConcreteCategory.comp_apply]
    exact openDualityComp_apply hjUV (p + 1) q' hp'q' (compactsInterUV K L) _
  rw [hlhs_cap, hrhs_cap]
  -- Step 1: Lift `μ_AB` along the 3-open cover `W := ![U ∩ B, U ∩ V, V ∩ A]` and split `z`.
  let W : Fin 3 → Set X := ![U ∩ B, U ∩ V, V ∩ A]
  have hW_open : ∀ i : Fin 3, IsOpen (W i) := fun i ↦ by
    fin_cases i; exacts [hU.inter hB, hU.inter hV, hV.inter hA]
  have hW_cov : ⋃ i : Fin 3, W i = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx : x ∈ U ∪ V := by rw [hUV]; exact Set.mem_univ x
    by_cases hxU : x ∈ U
    · by_cases hxV : x ∈ V
      · exact ⟨1, hxU, hxV⟩
      · refine ⟨0, hxU, ?_⟩; rintro ⟨⟨v, hv⟩, -, rfl⟩; exact hxV hv
    · refine ⟨2, hx.resolve_left hxU, ?_⟩; rintro ⟨⟨u, hu⟩, -, rfl⟩; exact hxU hu
  let rW := (TopPair.toSSetPair.obj P_AB).restrictι (P_AB.smallSingularSubcomplex W)
  have hIsoW : IsIso (SSetPair.homologyMap rW ratMod n) :=
    TopPair.isIso_homologyMap_restrictι_smallSingularSubcomplex ratMod P_AB W hW_open hW_cov n
  let μ_W := (asIso (SSetPair.homologyMap rW ratMod n)).inv μ_AB
  obtain ⟨z_W, hz_W⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ n μ_W
  have hπW_epi : Epi ((((TopPair.toSSetPair.obj P_AB).restrict
      (P_AB.smallSingularSubcomplex W)).chainComplexπ ratMod).f n) := inferInstance
  obtain ⟨w, hw⟩ := (ModuleCat.epi_iff_surjective _).1 hπW_epi
    (((((TopPair.toSSetPair.obj P_AB).restrict
      (P_AB.smallSingularSubcomplex W)).chainComplex ratMod).iCycles n) z_W)
  let fW : ((TopPair.toSSetPair.obj P_AB).restrict (P_AB.smallSingularSubcomplex W)).right ⟶
      (X.smallSingularSubcomplex W : SSet) :=
    SSet.Subcomplex.homOfLE (P_AB.smallSingularSubcomplex_eq W).le
  let w' : ((X.smallSingularSubcomplex W : SSet).chainComplex ratMod).X n :=
    (SSet.chainComplexMap fW ratMod).f n w
  obtain ⟨z₀, z₁, z₂, hz_split⟩ := exists_split_three_small (U ∩ B) (U ∩ V) (V ∩ A) n w'
  let z : (sChain X).X n := (SSet.chainComplexMap (X.smallSingularSubcomplex W).ι ratMod).f n w'
  let z_rel : (P_AB.singularChainComplex ratMod).cycles n :=
    HomologicalComplex.cyclesMap (SSetPair.chainComplexMap rW ratMod) n z_W
  have hz_rel_i : (P_AB.singularChainComplex ratMod).iCycles n z_rel =
      (P_AB.singularChainComplexπ ratMod).f n z := by
    have h1 := ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (SSetPair.chainComplexMap rW ratMod) n) z_W
    have hz_eq : (SSet.chainComplexMap rW.right ratMod).f n w = z := by
      have hfW : fW ≫ (X.smallSingularSubcomplex W).ι = rW.right :=
        (SSet.Subcomplex.homOfLE_ι (P_AB.smallSingularSubcomplex_eq W).le).trans
          (SSetPair.restrictι_right _ _).symm
      have h : (SSet.chainComplexMap fW ratMod).f n ≫
          (SSet.chainComplexMap (X.smallSingularSubcomplex W).ι ratMod).f n =
          (SSet.chainComplexMap rW.right ratMod).f n :=
        (HomologicalComplex.comp_f _ _ n).symm.trans
          ((congrArg (fun φ ↦ φ.f n)
            (ssetChainComplexMap_comp fW (X.smallSingularSubcomplex W).ι)).symm.trans
            (congrArg (fun g ↦ (SSet.chainComplexMap g ratMod).f n) hfW))
      exact (ConcreteCategory.congr_hom h w).symm
    have hnat : (SSetPair.chainComplexMap rW ratMod).f n
        ((((TopPair.toSSetPair.obj P_AB).restrict
          (P_AB.smallSingularSubcomplex W)).chainComplexπ ratMod).f n w) =
        (P_AB.singularChainComplexπ ratMod).f n z :=
      (ConcreteCategory.congr_hom
        (congrArg (fun φ ↦ φ.f n) (SSetPair.chainComplexπ_naturality ratMod rW)) w).symm.trans
        (congrArg ((P_AB.singularChainComplexπ ratMod).f n) hz_eq)
    exact h1.trans ((congrArg _ hw.symm).trans hnat)
  have hz_rel_class : (P_AB.singularChainComplex ratMod).homologyπ n z_rel = μ_AB := by
    have h1 := ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality (SSetPair.chainComplexMap rW ratMod) n) z_W
    simp only [ConcreteCategory.comp_apply] at h1
    rw [← h1, hz_W]
    exact (asIso (SSetPair.homologyMap rW ratMod n)).inv_hom_id_apply μ_AB
  have hdz_AB : ∃ b_AB : (sChain (TopCat.of ↥(A ∩ B))).X (p + q'),
      (sMap (subHom (A ∩ B))).f (p + q') b_AB = (sChain X).d n (p + q') z := by
    have hS_AB := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).1
      ((TopPair.toSSetPair.obj P_AB).shortExact_chainComplexShortComplex ratMod) (p + q')
    have hπdz : (P_AB.singularChainComplexπ ratMod).f (p + q') ((sChain X).d n (p + q') z) = 0 := by
      have hcomm : (P_AB.singularChainComplexπ ratMod).f (p + q') ((sChain X).d n (p + q') z) =
          (P_AB.singularChainComplex ratMod).d n (p + q')
            ((P_AB.singularChainComplexπ ratMod).f n z) :=
        (ConcreteCategory.congr_hom ((P_AB.singularChainComplexπ ratMod).comm n (p + q')) z).symm
      exact hcomm.trans ((congrArg _ hz_rel_i.symm).trans
        ((P_AB.singularChainComplex ratMod).moduleCat_d_iCycles_apply n (p + q') z_rel))
    exact (ShortComplex.moduleCat_exact_iff _).1 hS_AB.exact _ hπdz
  obtain ⟨b_AB, hb_AB⟩ := hdz_AB
  -- Step 2: `π_{P_UV}(z₁)` is a cycle in `C_n(P_UV)` representing `μ_UV`.
  let inclAB_AuB : P_AB ⟶ P_AuB := TopPair.ofSubsetMap (𝟙 X)
    (mapsTo_id_of_subset (Set.inter_subset_left.trans Set.subset_union_left))
  have hπAuB_z1 : (TopPair.singularChainComplexMap (interUVPairHom K L) ratMod).f n
      ((P_UV.singularChainComplexπ ratMod).f n z₁) =
      (TopPair.singularChainComplexMap inclAB_AuB ratMod).f n
        ((P_AB.singularChainComplex ratMod).iCycles n z_rel) := by
    have hnat1 : (TopPair.singularChainComplexMap (interUVPairHom K L) ratMod).f n
          ((P_UV.singularChainComplexπ ratMod).f n z₁) =
        (P_AuB.singularChainComplexπ ratMod).f n
          ((SSet.chainComplexMap (TopPair.toSSetPair.map (interUVPairHom K L)).right ratMod).f n
            z₁) :=
      (ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.f n)
        (SSetPair.chainComplexπ_naturality ratMod
          (TopPair.toSSetPair.map (interUVPairHom K L)))) z₁).symm
    have hnat2 : (TopPair.singularChainComplexMap inclAB_AuB ratMod).f n
          ((P_AB.singularChainComplexπ ratMod).f n z) =
        (P_AuB.singularChainComplexπ ratMod).f n
          ((SSet.chainComplexMap (TopPair.toSSetPair.map inclAB_AuB).right ratMod).f n z) :=
      (ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.f n)
        (SSetPair.chainComplexπ_naturality ratMod (TopPair.toSSetPair.map inclAB_AuB))) z).symm
    rw [hnat1, hz_rel_i, hnat2]
    have hright_id : (SSet.chainComplexMap (TopPair.toSSetPair.map inclAB_AuB).right ratMod).f n z =
        z := by
      have h : (TopPair.toSSetPair.map inclAB_AuB).right = 𝟙 (TopCat.toSSet.obj X) := by
        rw [TopPair.toSSetPair_map_right, TopPair.ofSubsetMap_fst]; exact TopCat.toSSet.map_id X
      exact ConcreteCategory.congr_hom
        ((congrArg (fun g ↦ (SSet.chainComplexMap g ratMod).f n) h).trans
          (congrArg (fun φ ↦ φ.f n) (ssetChainComplexMap_id (TopCat.toSSet.obj X)))) z
    have hright_uv : (TopPair.toSSetPair.map (interUVPairHom K L)).right =
        TopCat.toSSet.map (subHom (U ∩ V)) := by
      rw [TopPair.toSSetPair_map_right, interUVPairHom_fst]
    rw [hright_id, hright_uv]
    let πn : (sChain X).X n ⟶ (P_AuB.singularChainComplex ratMod).X n :=
      (P_AuB.singularChainComplexπ ratMod).f n
    change πn ((sMap (subHom (U ∩ V))).f n z₁) = πn z
    rw [show z = _ from hz_split, map_add, map_add]
    have hkill (T : Set X) (hT : T ⊆ A ∪ B) (c : (sChain (TopCat.of ↥T)).X n) :
        πn ((sMap (subHom T)).f n c) = 0 := by
      have hfac : incHom hT ≫ subHom (A ∪ B) = subHom T := rfl
      rw [← hfac, sMap, Functor.map_comp, ssetChainComplexMap_comp, HomologicalComplex.comp_f,
        ConcreteCategory.comp_apply]
      have hcond := ConcreteCategory.congr_hom
        ((TopPair.toSSetPair.obj P_AuB).chainComplex_condition_f ratMod n)
        ((sMap (incHom hT)).f n c)
      exact hcond.trans (LinearMap.zero_apply _)
    rw [hkill (U ∩ B) (Set.inter_subset_right.trans Set.subset_union_right) z₀,
      hkill (V ∩ A) (Set.inter_subset_right.trans Set.subset_union_left) z₂, zero_add, add_zero]
  have hz1_d : (P_UV.singularChainComplex ratMod).d n ((ComplexShape.down ℕ).next n)
      ((P_UV.singularChainComplexπ ratMod).f n z₁) = 0 := by
    have : Mono ((TopPair.singularChainComplexMap (interUVPairHom K L) ratMod).f
        ((ComplexShape.down ℕ).next n)) := mono_interUVPairHom_chainComplexMap_f K L _
    apply (ModuleCat.mono_iff_injective _).1 this
    rw [map_zero]
    have hcomm := ConcreteCategory.congr_hom
      ((TopPair.singularChainComplexMap (interUVPairHom K L) ratMod).comm n
        ((ComplexShape.down ℕ).next n)) ((P_UV.singularChainComplexπ ratMod).f n z₁)
    simp only [ConcreteCategory.comp_apply] at hcomm
    rw [← hcomm, hπAuB_z1]
    have hcomm2 := ConcreteCategory.congr_hom
      ((TopPair.singularChainComplexMap inclAB_AuB ratMod).comm n
        ((ComplexShape.down ℕ).next n)) ((P_AB.singularChainComplex ratMod).iCycles n z_rel)
    simp only [ConcreteCategory.comp_apply] at hcomm2
    rw [hcomm2, (P_AB.singularChainComplex ratMod).moduleCat_d_iCycles_apply, map_zero]
  let z1_cyc : (P_UV.singularChainComplex ratMod).cycles n :=
    (P_UV.singularChainComplex ratMod).moduleCatCyclesMk
      ((P_UV.singularChainComplexπ ratMod).f n z₁) ((ComplexShape.down ℕ).next n) rfl hz1_d
  have hz1_cyc_i : (P_UV.singularChainComplex ratMod).iCycles n z1_cyc =
      (P_UV.singularChainComplexπ ratMod).f n z₁ :=
    HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ hz1_d
  have hz1_cyc_class : (P_UV.singularChainComplex ratMod).homologyπ n z1_cyc = μ_UV := by
    have : IsIso (TopPair.singularHomologyMap (interUVPairHom K L) ratMod n) :=
      isIso_interUVPairHom_homology hj hU hV K L n
    apply (ModuleCat.mono_iff_injective
      (TopPair.singularHomologyMap (interUVPairHom K L) ratMod n)).1 inferInstance
    have h1 : TopPair.singularHomologyMap (interUVPairHom K L) ratMod n
        ((P_UV.singularChainComplex ratMod).homologyπ n z1_cyc) =
        TopPair.singularHomologyMap inclAB_AuB ratMod n μ_AB := by
      rw [← hz_rel_class, TopPair.singularHomologyMap, TopPair.singularHomologyMap,
        HomologicalComplex.moduleCat_homologyMap_homologyπ,
        HomologicalComplex.moduleCat_homologyMap_homologyπ]
      congr 1
      apply HomologicalComplex.moduleCat_iCycles_injective
      have h1' := ConcreteCategory.congr_hom
        (HomologicalComplex.cyclesMap_i
          (TopPair.singularChainComplexMap (interUVPairHom K L) ratMod) n) z1_cyc
      have h2' := ConcreteCategory.congr_hom
        (HomologicalComplex.cyclesMap_i (TopPair.singularChainComplexMap inclAB_AuB ratMod) n) z_rel
      simp only [ConcreteCategory.comp_apply] at h1' h2'
      rw [h1', h2', hz1_cyc_i, hπAuB_z1]
    refine h1.trans ?_
    rw [interUVPairHom_openFundClass_eq hj hU hV K L]
    change (TopPair.singularHomologyMap eAB.inv ratMod n ≫
        TopPair.singularHomologyMap inclAB_AuB ratMod n) _ = _
    rw [← TopPair.singularHomologyMap_comp]
    exact ConcreteCategory.congr_hom
      (congrArg (fun f ↦ TopPair.singularHomologyMap f ratMod n) (ofSubsetMap_id_comp _ _)) _
  -- Step 3: Lift `α` and `ζ` to absolute cochains `φA, φB` on `X`.
  obtain ⟨ζ, hζ⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ (p + 1)
    (relCochainMVδ hA hB p (p + 1) rfl α)
  obtain ⟨α_cyc, φA, φB, hα_cyc, hφ_sub, hd_φA, hd_φB, hφA_zero, hφB_zero⟩ :=
    exists_cochain_lift_relCochainMVδ hA hB p α ζ hζ
  let φ_α : (sChain X).X p ⟶ ratMod :=
    (P_AB.singularChainComplexπ ratMod).f p ≫
      (P_AB.singularCochainComplex ratMod ℚ ratMod).iCycles p α_cyc
  let φ_ζ : (sChain X).X (p + 1) ⟶ ratMod :=
    (P_AuB.singularChainComplexπ ratMod).f (p + 1) ≫
      (P_AuB.singularCochainComplex ratMod ℚ ratMod).iCycles (p + 1) ζ
  have hφζ_zero : (sMap (subHom (A ∪ B))).f (p + 1) ≫ φ_ζ = 0 :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      ((TopPair.toSSetPair.obj P_AuB).chainComplex_condition_f ratMod (p + 1))).trans zero_comp)
  -- Step 4: Construct `(xU, xV) ∈ C_{q'+1}(U) ⊞ C_{q'+1}(V)` and evaluate `g(x₂)` and `∂(x₂)`.
  let zU : (sChain (TopCat.of ↥U)).X n :=
    (sMap (incHom (Set.inter_subset_left (s := U) (t := B)))).f n z₀ +
      (sMap (incHom (Set.inter_subset_left (s := U) (t := V)))).f n z₁
  let zV : (sChain (TopCat.of ↥V)).X n :=
    (sMap (incHom (Set.inter_subset_left (s := V) (t := A)))).f n z₂ +
      (sMap (incHom (Set.inter_subset_right (s := U) (t := V)))).f n z₁
  let xU : (sChain (TopCat.of ↥U)).X (q' + 1) :=
    (absCap (TopCat.of ↥U) p (q' + 1) n hn ((sMap (subHom U)).f p ≫ φA)) zU
  let xV : (sChain (TopCat.of ↥V)).X (q' + 1) :=
    -((absCap (TopCat.of ↥V) p (q' + 1) n hn ((sMap (subHom V)).f p ≫ φB)) zV)
  have hsum_xUxV : (sMap (subHom U)).f (q' + 1) xU + (sMap (subHom V)).f (q' + 1) xV =
      (absCap X p (q' + 1) n hn φ_α) z := by
    rw [map_neg, absCapChain_subtypeVal_apply p (q' + 1) n hn φA zU,
      absCapChain_subtypeVal_apply p (q' + 1) n hn φB zV]
    have hzU_X : (sMap (subHom U)).f n zU =
        (sMap (subHom (U ∩ B))).f n z₀ + (sMap (subHom (U ∩ V))).f n z₁ := by
      simp only [zU, map_add, ← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f, sMap,
        ← Functor.map_comp]; rfl
    have hzV_X : (sMap (subHom V)).f n zV =
        (sMap (subHom (V ∩ A))).f n z₂ + (sMap (subHom (U ∩ V))).f n z₁ := by
      simp only [zV, map_add, ← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f, sMap,
        ← Functor.map_comp]; rfl
    have hsub_app : (absCap X p (q' + 1) n hn φ_α) z =
        (absCap X p (q' + 1) n hn φA) z - (absCap X p (q' + 1) n hn φB) z := by
      rw [show φ_α = φA - φB from hφ_sub.symm, map_sub]; rfl
    rw [hzU_X, hzV_X, hsub_app, show z = _ from hz_split, map_add, map_add, map_add, map_add,
      map_add, map_add,
      absCapChain_map_eq_zero Set.inter_subset_right p (q' + 1) n hn φA hφA_zero z₂,
      absCapChain_map_eq_zero Set.inter_subset_right p (q' + 1) n hn φB hφB_zero z₀]
    abel
  let z1_cap : (sChain (TopCat.of ↥(U ∩ V))).X q' :=
    (absCap (TopCat.of ↥(U ∩ V)) (p + 1) q' n hn' ((sMap (subHom (U ∩ V))).f (p + 1) ≫ φ_ζ)) z₁
  have hdxU : (sChain (TopCat.of ↥U)).d (q' + 1) q' xU =
      (sMap (incHom (Set.inter_subset_left (s := U) (t := V)))).f q' ((-((-1 : ℤ) ^ p)) • z1_cap) :=
    capChain_d_half Set.inter_subset_left Set.inter_subset_left
      (Set.inter_subset_right.trans Set.subset_union_right)
      Set.inter_subset_right Set.inter_subset_left
      p q' n hn hn' φA φ_ζ hd_φA hφA_zero hφζ_zero z z₀ z₁ z₂ hz_split b_AB hb_AB
  have hdxV : (sChain (TopCat.of ↥V)).d (q' + 1) q' xV =
      -((sMap (incHom (Set.inter_subset_right (s := U) (t := V)))).f q'
        ((-((-1 : ℤ) ^ p)) • z1_cap)) := by
    rw [map_neg]; congr 1
    exact capChain_d_half Set.inter_subset_left Set.inter_subset_right
      (Set.inter_subset_right.trans Set.subset_union_left)
      Set.inter_subset_right Set.inter_subset_right
      p q' n hn hn' φB φ_ζ hd_φB hφB_zero hφζ_zero z z₂ z₁ z₀
      (hz_split.trans (by abel)) b_AB hb_AB
  -- Step 5: Assemble the connecting-map calculation via `moduleCat_δ_homologyπ`.
  let sqUV := TopCat.isPushout_toSSet_inter_smallSingularSubcomplex U V
  have hS_hom := SSet.shortExact_mayerVietorisShortComplex ratMod sqUV
  let x₂ : ((sChain (TopCat.of ↥U) ⊞ sChain (TopCat.of ↥V)).X (q' + 1)) :=
    ((biprod.inl : sChain (TopCat.of ↥U) ⟶ _ ⊞ sChain (TopCat.of ↥V)).f (q' + 1)) xU +
    ((biprod.inr : sChain (TopCat.of ↥V) ⟶ sChain (TopCat.of ↥U) ⊞ _).f (q' + 1)) xV
  let z₃_chain : ((X.smallSingularSubcomplex ![U, V] : SSet).chainComplex ratMod).X (q' + 1) :=
    (((sqUV.map ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj
      ratMod)).shortComplex.g).f (q' + 1)) x₂
  let z_cap : (sChain X).cycles (q' + 1) :=
    TauCeti.ChainComplex.capCycles ℚ (P_AB.alexanderWhitneyDiagonal (λ_ ratMod).inv)
      ((TopCat.toSSet.obj X).chainComplexPairing (λ_ ratMod).hom) p (q' + 1) n hn α_cyc z_rel
  have hz_cap_i : (sChain X).iCycles (q' + 1) z_cap = (absCap X p (q' + 1) n hn φ_α) z := by
    have h1 := ConcreteCategory.congr_hom (TauCeti.ChainComplex.capCycles_i
      (P_AB.alexanderWhitneyDiagonal (λ_ ratMod).inv)
      ((TopCat.toSSet.obj X).chainComplexPairing (λ_ ratMod).hom) p (q' + 1) n hn α_cyc) z_rel
    simp only [ConcreteCategory.comp_apply] at h1
    rw [h1, hz_rel_i]
    exact ConcreteCategory.congr_hom
      (TopPair.singularChainComplexπ_capChain_alexanderWhitneyDiagonal P_AB ℚ
        (λ_ ratMod).inv (λ_ ratMod).hom p (q' + 1) n hn
        ((P_AB.singularCochainComplex ratMod ℚ ratMod).iCycles p α_cyc)) z
  have hz₃_ι : (SSet.chainComplexMap (X.smallSingularSubcomplex ![U, V]).ι ratMod).f (q' + 1)
      z₃_chain = (sChain X).iCycles (q' + 1) z_cap := by
    rw [hz_cap_i, ← hsum_xUxV]
    change (SSet.chainComplexMap (X.smallSingularSubcomplex ![U, V]).ι ratMod).f (q' + 1)
      (((biprod.desc (SSet.chainComplexMap _ ratMod) (SSet.chainComplexMap _ ratMod)).f (q' + 1))
        x₂) = _
    simp only [x₂, map_add, ← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f,
      biprod.inl_desc, biprod.inr_desc, ← ssetChainComplexMap_comp,
      TopCat.toSmallSingularSubcomplex_ι]
  have hz₃_d : ((X.smallSingularSubcomplex ![U, V] : SSet).chainComplex ratMod).d (q' + 1) q'
      z₃_chain = 0 := by
    have : Mono ((SSet.chainComplexMap (X.smallSingularSubcomplex ![U, V]).ι ratMod).f q') :=
      inferInstanceAs (Mono ((SSet.chainComplexMap
        (X.smallSingularSubcomplex ![U, V]).ι ratMod).f q'))
    apply (ModuleCat.mono_iff_injective _).1 this
    rw [map_zero]
    have hc : (sChain X).d (q' + 1) q'
        ((SSet.chainComplexMap (X.smallSingularSubcomplex ![U, V]).ι ratMod).f (q' + 1) z₃_chain) =
        (SSet.chainComplexMap (X.smallSingularSubcomplex ![U, V]).ι ratMod).f q'
          (((X.smallSingularSubcomplex ![U, V] : SSet).chainComplex ratMod).d (q' + 1) q'
            z₃_chain) :=
      ConcreteCategory.congr_hom
        ((SSet.chainComplexMap (X.smallSingularSubcomplex ![U, V]).ι ratMod).comm (q' + 1) q')
        z₃_chain
    rw [← hc, hz₃_ι]
    exact (sChain X).moduleCat_d_iCycles_apply (q' + 1) q' z_cap
  let z₃ : ((X.smallSingularSubcomplex ![U, V] : SSet).chainComplex ratMod).cycles (q' + 1) :=
    ((X.smallSingularSubcomplex ![U, V] : SSet).chainComplex ratMod).moduleCatCyclesMk
      z₃_chain q' (ChainComplex.next_nat_succ q') hz₃_d
  have hz₃_i : ((X.smallSingularSubcomplex ![U, V] : SSet).chainComplex ratMod).iCycles
      (q' + 1) z₃ = z₃_chain := HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ hz₃_d
  have hz₃_class : SSet.homologyMap (X.smallSingularSubcomplex ![U, V]).ι ratMod (q' + 1)
      (((X.smallSingularSubcomplex ![U, V] : SSet).chainComplex ratMod).homologyπ (q' + 1) z₃) =
      (P_AB.singularCap ℚ (λ_ ratMod).inv (λ_ ratMod).hom p (q' + 1) n hn α) μ_AB := by
    rw [← hα_cyc, ← hz_rel_class]
    have hcap := ConcreteCategory.congr_hom (TopPair.singularCap_homologyπ P_AB ℚ
      (λ_ ratMod).inv (λ_ ratMod).hom p (q' + 1) n hn α_cyc) z_rel
    have hcyc : HomologicalComplex.cyclesMap
        (SSet.chainComplexMap (X.smallSingularSubcomplex ![U, V]).ι ratMod) (q' + 1) z₃ =
        z_cap := by
      apply HomologicalComplex.moduleCat_iCycles_injective
      have hcyi := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
        (SSet.chainComplexMap (X.smallSingularSubcomplex ![U, V]).ι ratMod) (q' + 1)) z₃
      simp only [ConcreteCategory.comp_apply] at hcyi
      rw [hcyi, hz₃_i, hz₃_ι]
    exact (HomologicalComplex.moduleCat_homologyMap_homologyπ _ (q' + 1) z₃).trans
      ((congrArg ((sChain X).homologyπ (q' + 1)) hcyc).trans hcap.symm)
  let ζ_UV : (P_UV.singularCochainComplex ratMod ℚ ratMod).cycles (p + 1) :=
    HomologicalComplex.cyclesMap (SSetPair.cochainComplexMap (R := ratMod) (k := ℚ) (M := ratMod)
      (TopPair.toSSetPair.map (interUVPairHom K L))) (p + 1) ζ
  let z1_cap_cyc : (sChain (TopCat.of ↥(U ∩ V))).cycles q' :=
    TauCeti.ChainComplex.capCycles ℚ (P_UV.alexanderWhitneyDiagonal (λ_ ratMod).inv)
      ((TopCat.toSSet.obj (TopCat.of ↥(U ∩ V))).chainComplexPairing (λ_ ratMod).hom)
      (p + 1) q' n hn' ζ_UV z1_cyc
  have hz1_cap_i : (sChain (TopCat.of ↥(U ∩ V))).iCycles q' z1_cap_cyc = z1_cap := by
    have h1 := ConcreteCategory.congr_hom (TauCeti.ChainComplex.capCycles_i
      (P_UV.alexanderWhitneyDiagonal (λ_ ratMod).inv)
      ((TopCat.toSSet.obj (TopCat.of ↥(U ∩ V))).chainComplexPairing (λ_ ratMod).hom)
      (p + 1) q' n hn' ζ_UV) z1_cyc
    simp only [ConcreteCategory.comp_apply] at h1
    rw [h1, hz1_cyc_i]
    have h2 : (TauCeti.ChainComplex.capChain ℚ (P_UV.alexanderWhitneyDiagonal (λ_ ratMod).inv)
          ((TopCat.toSSet.obj (TopCat.of ↥(U ∩ V))).chainComplexPairing (λ_ ratMod).hom)
          (p + 1) q' n hn' ((P_UV.singularCochainComplex ratMod ℚ ratMod).iCycles (p + 1) ζ_UV))
        ((P_UV.singularChainComplexπ ratMod).f n z₁) =
        (absCap (TopCat.of ↥(U ∩ V)) (p + 1) q' n hn'
          ((P_UV.singularChainComplexπ ratMod).f (p + 1) ≫
            (P_UV.singularCochainComplex ratMod ℚ ratMod).iCycles (p + 1) ζ_UV)) z₁ :=
      ConcreteCategory.congr_hom
        (TopPair.singularChainComplexπ_capChain_alexanderWhitneyDiagonal P_UV ℚ
          (λ_ ratMod).inv (λ_ ratMod).hom (p + 1) q' n hn'
          ((P_UV.singularCochainComplex ratMod ℚ ratMod).iCycles (p + 1) ζ_UV)) z₁
    refine h2.trans (ConcreteCategory.congr_hom (congrArg
      (absCap (TopCat.of ↥(U ∩ V)) (p + 1) q' n hn') ?_) z₁)
    have hcyUV : (P_UV.singularCochainComplex ratMod ℚ ratMod).iCycles (p + 1) ζ_UV =
        (TopPair.singularChainComplexMap (interUVPairHom K L) ratMod).f (p + 1) ≫
          (P_AuB.singularCochainComplex ratMod ℚ ratMod).iCycles (p + 1) ζ :=
      ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
        (SSetPair.cochainComplexMap (R := ratMod) (k := ℚ) (M := ratMod)
          (TopPair.toSSetPair.map (interUVPairHom K L))) (p + 1)) ζ
    have hnat := congrArg (fun φ ↦ φ.f (p + 1))
      (SSetPair.chainComplexπ_naturality ratMod (TopPair.toSSetPair.map (interUVPairHom K L)))
    rw [TopPair.toSSetPair_map_right, interUVPairHom_fst] at hnat
    exact (congrArg (_ ≫ ·) hcyUV).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) hnat.symm))
  have hz1_cap_class : (sChain (TopCat.of ↥(U ∩ V))).homologyπ q' z1_cap_cyc =
      (P_UV.singularCap ℚ (λ_ ratMod).inv (λ_ ratMod).hom (p + 1) q' n hn'
        (TopPair.singularCohomologyMap (interUVPairHom K L) (p + 1)
          (relCochainMVδ hA hB p (p + 1) rfl α))) μ_UV := by
    rw [← hz1_cyc_class, ← hζ, TopPair.singularCohomologyMap,
      HomologicalComplex.moduleCat_homologyMap_homologyπ]
    exact (ConcreteCategory.congr_hom
      (TopPair.singularCap_homologyπ P_UV ℚ (λ_ ratMod).inv (λ_ ratMod).hom (p + 1) q' n hn' ζ_UV)
      z1_cyc).symm
  let z1_cyc_s : (sqUV.map ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj
      ratMod)).shortComplex.X₁.cycles q' := (-((-1 : ℤ) ^ p)) • z1_cap_cyc
  have hz1_cyc_s_i : ((sqUV.map ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj
      ratMod)).shortComplex.X₁.iCycles q') z1_cyc_s = (-((-1 : ℤ) ^ p)) • z1_cap :=
    (map_zsmul ((sChain (TopCat.of ↥(U ∩ V))).iCycles q').hom (-((-1 : ℤ) ^ p)) z1_cap_cyc).trans
      (congrArg ((-((-1 : ℤ) ^ p)) • ·) hz1_cap_i)
  have hδ_hom := hS_hom.moduleCat_δ_homologyπ (q' + 1) q' rfl z₃ x₂ hz₃_i.symm z1_cyc_s (by
      rw [hz1_cyc_s_i]
      let CU := sChain (TopCat.of ↥U)
      let CV := sChain (TopCat.of ↥V)
      let fU := sMap (incHom (Set.inter_subset_left (s := U) (t := V)))
      let fV := sMap (incHom (Set.inter_subset_right (s := U) (t := V)))
      have htot := ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.f q')
        (biprod.total (X := CU) (Y := CV)))
      have hfst : ((biprod.fst : CU ⊞ CV ⟶ CU).f q')
          (((biprod.lift fU (-fV)).f q') ((-((-1 : ℤ) ^ p)) • z1_cap)) =
          ((biprod.fst : CU ⊞ CV ⟶ CU).f q') (((CU ⊞ CV).d (q' + 1) q') x₂) := by
        have hL := ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.f q')
          (biprod.lift_fst fU (-fV))) ((-((-1 : ℤ) ^ p)) • z1_cap)
        have hR := ConcreteCategory.congr_hom ((biprod.fst : CU ⊞ CV ⟶ CU).comm (q' + 1) q') x₂
        have hx₂ : ((biprod.fst : CU ⊞ CV ⟶ CU).f (q' + 1)) x₂ = xU := by
          have h1 := ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.f (q' + 1))
            (biprod.inl_fst (X := CU) (Y := CV))) xU
          have h2 := ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.f (q' + 1))
            (biprod.inr_fst (X := CU) (Y := CV))) xV
          exact (map_add _ _ _).trans ((congrArg₂ (· + ·) h1 h2).trans (add_zero xU))
        simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply] at hL hR
        rw [hL, ← hR, hx₂, hdxU]
      have hsnd : ((biprod.snd : CU ⊞ CV ⟶ CV).f q')
          (((biprod.lift fU (-fV)).f q') ((-((-1 : ℤ) ^ p)) • z1_cap)) =
          ((biprod.snd : CU ⊞ CV ⟶ CV).f q') (((CU ⊞ CV).d (q' + 1) q') x₂) := by
        have hL := ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.f q')
          (biprod.lift_snd fU (-fV))) ((-((-1 : ℤ) ^ p)) • z1_cap)
        have hR := ConcreteCategory.congr_hom ((biprod.snd : CU ⊞ CV ⟶ CV).comm (q' + 1) q') x₂
        have hx₂ : ((biprod.snd : CU ⊞ CV ⟶ CV).f (q' + 1)) x₂ = xV := by
          have h1 := ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.f (q' + 1))
            (biprod.inl_snd (X := CU) (Y := CV))) xU
          have h2 := ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.f (q' + 1))
            (biprod.inr_snd (X := CU) (Y := CV))) xV
          exact (map_add _ _ _).trans ((congrArg₂ (· + ·) h1 h2).trans (zero_add xV))
        simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply] at hL hR
        have hneg : ((-fV).f q') ((-((-1 : ℤ) ^ p)) • z1_cap) =
            -(fV.f q' ((-((-1 : ℤ) ^ p)) • z1_cap)) := rfl
        rw [hL, hneg, ← hR, hx₂, hdxV]
      have htot_app (v : (CU ⊞ CV).X q') :
          ((biprod.inl : CU ⟶ CU ⊞ CV).f q') (((biprod.fst : CU ⊞ CV ⟶ CU).f q') v) +
          ((biprod.inr : CV ⟶ CU ⊞ CV).f q') (((biprod.snd : CU ⊞ CV ⟶ CV).f q') v) = v :=
        htot v
      exact (htot_app _).symm.trans ((congrArg₂ (· + ·)
        (congrArg ((biprod.inl : CU ⟶ CU ⊞ CV).f q') hfst)
        (congrArg ((biprod.inr : CV ⟶ CU ⊞ CV).f q') hsnd)).trans (htot_app _)))
  rw [← hz₃_class, ← ConcreteCategory.comp_apply,
    TopCat.homologyMap_ι_comp_mayerVietorisδ ratMod hU hV hUV (q' + 1) q' rfl,
    SSet.mayerVietorisδ_def ratMod sqUV (q' + 1) q' rfl]
  exact hδ_hom.trans ((map_zsmul ((sChain (TopCat.of ↥(U ∩ V))).homologyπ q').hom (-((-1 : ℤ) ^ p))
    z1_cap_cyc).trans (congrArg ((-((-1 : ℤ) ^ p)) • ·) hz1_cap_class))

end MayerVietorisSquares

/-! ### Binary Gluing via Five Lemma and Right-Exact Four Lemma -/

section BinaryGluing

private lemma bijective_zsmul_sign {M N : ModuleCat.{0} ℚ} (f : M ⟶ N) (p : ℕ)
    (hf : Function.Bijective f.hom) : Function.Bijective (((-((-1 : ℤ) ^ p)) • f).hom) := by
  have hsq : (-((-1 : ℤ) ^ p)) * (-((-1 : ℤ) ^ p)) = 1 := by rw [neg_mul_neg, ← mul_pow]; simp
  refine ⟨fun x y hxy ↦ hf.1 ?_, fun y ↦ ?_⟩
  · have h' := congrArg (fun v : N ↦ (-((-1 : ℤ) ^ p)) • v) hxy
    simpa only [ModuleCat.hom_zsmul, LinearMap.smul_apply, smul_smul, hsq, one_smul] using h'
  · obtain ⟨x, hx⟩ := hf.2 ((-((-1 : ℤ) ^ p)) • y)
    refine ⟨x, ?_⟩
    simp only [ModuleCat.hom_zsmul, LinearMap.smul_apply, hx, smul_smul, hsq, one_smul]

/-- **Binary Mayer–Vietoris gluing for open Poincaré duality**: if `X = U ∪ V` is covered by two
open sets and `openDualityMap` is an iso on `U`, `V`, `U ∩ V` in all complementary degrees, then
it is an isomorphism on `X`. -/
private theorem isIso_openDualityMap_union {X : TopCat.{0}} {j : X ⟶ TopCat.of E}
    (hj : IsOpenEmbedding j) {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (hIsoU : ∀ p q (hpq : p + q = Module.finrank ℝ E), IsIso (openDualityMap
      (isOpenEmbedding_comp_hom (isOpenEmbedding_subtypeVal_hom hU) hj) p q hpq))
    (hIsoV : ∀ p q (hpq : p + q = Module.finrank ℝ E), IsIso (openDualityMap
      (isOpenEmbedding_comp_hom (isOpenEmbedding_subtypeVal_hom hV) hj) p q hpq))
    (hIsoUV : ∀ p q (hpq : p + q = Module.finrank ℝ E), IsIso (openDualityMap
      (isOpenEmbedding_comp_hom (isOpenEmbedding_subtypeVal_hom (hU.inter hV)) hj) p q hpq))
    (p q : ℕ) (hpq : p + q = Module.finrank ℝ E) :
    IsIso (openDualityMap hj p q hpq) := by
  have : T2Space X := hj.isEmbedding.t2Space; have : LocallyCompactSpace X := hj.locallyCompactSpace
  have : T2Space (TopCat.of ↥U) := (isOpenEmbedding_subtypeVal_hom hU).isEmbedding.t2Space
  have : T2Space (TopCat.of ↥V) := (isOpenEmbedding_subtypeVal_hom hV).isEmbedding.t2Space
  rw [ConcreteCategory.isIso_iff_bijective]
  let hjU := isOpenEmbedding_comp_hom (isOpenEmbedding_subtypeVal_hom hU) hj
  let hjV := isOpenEmbedding_comp_hom (isOpenEmbedding_subtypeVal_hom hV) hj
  let hjUV := isOpenEmbedding_comp_hom (isOpenEmbedding_subtypeVal_hom (hU.inter hV)) hj
  let toBip (m : ℕ) := SSet.mayerVietorisToBiprod ratMod
    (TopCat.toSSet.map (incHom (Set.inter_subset_left (s := U) (t := V))))
    (TopCat.toSSet.map (incHom (Set.inter_subset_right (s := U) (t := V)))) m
  let fromBip (m : ℕ) := SSet.mayerVietorisFromBiprod ratMod
    (TopCat.toSSet.map (subHom U)) (TopCat.toSSet.map (subHom V)) m
  let toEx := fun {S : ShortComplex (ModuleCat.{0} ℚ)} (hS : S.Exact) ↦
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 hS
  let toBij := fun {A B : ModuleCat.{0} ℚ} {f : A ⟶ B} (hf : IsIso f) ↦
    (ConcreteCategory.isIso_iff_bijective f).1 hf
  cases q with
  | zero =>
    have hsurjTop : Function.Surjective (csMVFromBiprod hU hV p).hom :=
      (ModuleCat.epi_iff_surjective _).1 ((csMV_exact₃ hU hV hUV p (p + 1) rfl).epi_f
        ((isZero_compactSupportCohomology_of_gt hjUV (by omega)).eq_of_tgt _ _))
    have hsurjBot : Function.Surjective (fromBip 0).hom :=
      (ModuleCat.epi_iff_surjective _).1 (TopCat.epi_mayerVietorisFromBiprod_zero ratMod hUV)
    exact LinearMap.bijective_of_surjective_of_bijective_of_right_exact
      (csMVToBiprod hU hV p).hom (csMVFromBiprod hU hV p).hom (toBip 0).hom (fromBip 0).hom
      (openDualityMap hjUV p 0 hpq).hom
      (biprod.map (openDualityMap hjU p 0 hpq) (openDualityMap hjV p 0 hpq)).hom
      (openDualityMap hj p 0 hpq).hom
      (by ext x; exact (ConcreteCategory.congr_hom
        (csMVToBiprod_comp_openDualityMap hj hU hV p 0 hpq) x).symm)
      (by ext x; exact (ConcreteCategory.congr_hom
        (csMVFromBiprod_comp_openDualityMap hj hU hV p 0 hpq) x).symm)
      (toEx (csMV_exact₂ hU hV hUV p)) (toEx (TopCat.mayerVietoris_exact₂ ratMod hU hV hUV 0))
      (toBij (hIsoUV p 0 hpq)).2 (toBij (isIso_biprod_map (hIsoU p 0 hpq) (hIsoV p 0 hpq)))
      hsurjTop hsurjBot
  | succ q' =>
    have hp'q' : (p + 1) + q' = Module.finrank ℝ E := by omega
    let s : ℤ := -((-1 : ℤ) ^ p)
    let i₁ := openDualityMap hjUV p (q' + 1) hpq
    let i₂ := biprod.map (openDualityMap hjU p (q' + 1) hpq) (openDualityMap hjV p (q' + 1) hpq)
    let i₃ := openDualityMap hj p (q' + 1) hpq
    let i₄ := s • openDualityMap hjUV (p + 1) q' hp'q'
    let i₅ := s • biprod.map (openDualityMap hjU (p + 1) q' hp'q')
      (openDualityMap hjV (p + 1) q' hp'q')
    have hc3 : (TopCat.mayerVietorisδ ratMod hU hV hUV (q' + 1) q' rfl).hom.comp i₃.hom =
        i₄.hom.comp (csMVδ hU hV hUV p (p + 1) rfl).hom := by
      have h3 := openDualityMap_comp_mayerVietorisδ hj hU hV hUV p (p + 1) (q' + 1) q' rfl rfl
        hpq hp'q'
      dsimp only at h3; rw [← Preadditive.comp_zsmul] at h3; ext x
      exact ConcreteCategory.congr_hom h3 x
    have hc4 : (toBip q').hom.comp i₄.hom = i₅.hom.comp (csMVToBiprod hU hV (p + 1)).hom := by
      have h4 := csMVToBiprod_comp_openDualityMap hj hU hV (p + 1) q' hp'q'
      dsimp only at h4; ext x
      let y : ↥((TopCat.toSSet.obj (TopCat.of ↥(U ∩ V))).homology ratMod q') :=
        openDualityMap hjUV (p + 1) q' hp'q' x
      exact (map_zsmul (toBip q').hom s y).trans
        (congrArg (s • ·) (ConcreteCategory.congr_hom h4 x).symm)
    exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (csMVToBiprod hU hV p).hom (csMVFromBiprod hU hV p).hom
      (csMVδ hU hV hUV p (p + 1) rfl).hom (csMVToBiprod hU hV (p + 1)).hom
      (toBip (q' + 1)).hom (fromBip (q' + 1)).hom
      (TopCat.mayerVietorisδ ratMod hU hV hUV (q' + 1) q' rfl).hom (toBip q').hom
      i₁.hom i₂.hom i₃.hom i₄.hom i₅.hom
      (by ext x; exact (ConcreteCategory.congr_hom
        (csMVToBiprod_comp_openDualityMap hj hU hV p (q' + 1) hpq) x).symm)
      (by ext x; exact (ConcreteCategory.congr_hom
        (csMVFromBiprod_comp_openDualityMap hj hU hV p (q' + 1) hpq) x).symm)
      hc3 hc4
      (toEx (csMV_exact₂ hU hV hUV p)) (toEx (csMV_exact₃ hU hV hUV p (p + 1) rfl))
      (toEx (csMV_exact₁ hU hV hUV p (p + 1) rfl))
      (toEx (TopCat.mayerVietoris_exact₂ ratMod hU hV hUV (q' + 1)))
      (toEx (TopCat.mayerVietoris_exact₃ ratMod hU hV hUV (q' + 1) q' rfl))
      (toEx (TopCat.mayerVietoris_exact₁ ratMod hU hV hUV (q' + 1) q' rfl))
      (toBij (hIsoUV p (q' + 1) hpq)).2
      (toBij (isIso_biprod_map (hIsoU p (q' + 1) hpq) (hIsoV p (q' + 1) hpq)))
      (bijective_zsmul_sign _ p (toBij (hIsoUV (p + 1) q' hp'q')))
      (bijective_zsmul_sign _ p
        (toBij (isIso_biprod_map (hIsoU (p + 1) q' hp'q') (hIsoV (p + 1) q' hp'q')))).1

end BinaryGluing

/-! ### Finite Unions of Convex Open Sets and General Open Poincaré Duality -/

section GeneralOpenDuality

/-- If `jX : X ⟶ E` and `jY : Y ⟶ E` are open embeddings into a finite-dimensional real normed
space `E` with `Set.range jX = Set.range jY`, and `openDualityMap hjX p q hpq` is an isomorphism
(`p + q = Module.finrank ℝ E`), then `openDualityMap hjY p q hpq` is also an isomorphism. -/
theorem isIso_openDualityMap_of_range_eq {X Y : TopCat.{0}} {jX : X ⟶ TopCat.of E}
    {jY : Y ⟶ TopCat.of E} (hjX : IsOpenEmbedding jX) (hjY : IsOpenEmbedding jY)
    (hrange : Set.range jX = Set.range jY) (p q : ℕ) (hpq : p + q = Module.finrank ℝ E)
    [IsIso (openDualityMap hjX p q hpq)] : IsIso (openDualityMap hjY p q hpq) := by
  have : T2Space X := hjX.isEmbedding.t2Space; have : T2Space Y := hjY.isEmbedding.t2Space
  let e : X ≃ₜ Y := hjX.isEmbedding.toHomeomorph.trans
    ((Homeomorph.setCongr hrange).trans hjY.isEmbedding.toHomeomorph.symm)
  let eTop : X ≅ Y := TopCat.isoOfHomeo e
  have he_comp : eTop.hom ≫ jY = jX := by
    ext x
    change jY (hjY.isEmbedding.toHomeomorph.symm ⟨jX x, hrange ▸ Set.mem_range_self x⟩) = jX x
    exact congrArg Subtype.val
      (hjY.isEmbedding.toHomeomorph.apply_symm_apply ⟨jX x, hrange ▸ Set.mem_range_self x⟩)
  have hfe : IsOpenEmbedding eTop.hom := e.isOpenEmbedding
  have hfe_inv : IsOpenEmbedding eTop.inv := e.symm.isOpenEmbedding
  let extH := TopCat.compactSupportCohomologyExtend (R := ratMod) (k := ℚ) (M := ratMod) hfe p
  have hIsoExt : IsIso extH := by
    refine ⟨TopCat.compactSupportCohomologyExtend hfe_inv p, ?_, ?_⟩
    · rw [← TopCat.compactSupportCohomologyExtend_comp hfe hfe_inv p (hfe_inv.comp hfe)]
      exact (TopCat.compactSupportCohomologyExtend_congr eTop.hom_inv_id _
        IsOpenEmbedding.id p).trans (TopCat.compactSupportCohomologyExtend_id p _)
    · rw [← TopCat.compactSupportCohomologyExtend_comp hfe_inv hfe p (hfe.comp hfe_inv)]
      exact (TopCat.compactSupportCohomologyExtend_congr eTop.inv_hom_id _
        IsOpenEmbedding.id p).trans (TopCat.compactSupportCohomologyExtend_id p _)
  have hnat := compactSupportCohomologyExtend_comp_openDualityMap hfe hjY
    (isOpenEmbedding_comp_hom hfe hjY) p q hpq
  have hEq := openDualityMap_congr he_comp (isOpenEmbedding_comp_hom hfe hjY) hjX p q hpq
  have hIsoH : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).map eTop.hom) :=
    Functor.map_isIso _ eTop.hom
  have hIsoRHS : IsIso (extH ≫ openDualityMap hjY p q hpq) := by rw [hnat, hEq]; infer_instance
  exact IsIso.of_isIso_comp_left extH _

/-- Open Poincaré duality holds on any finite union of open convex subsets of `E`. -/
private lemma isIso_openDualityMap_finset_convex_aux (m : ℕ) :
    ∀ (s : Finset (Set E)), s.card ≤ m →
      ∀ (hconv : ∀ U ∈ s, IsOpen U ∧ Convex ℝ U), ∀ (p q : ℕ) (hpq : p + q = Module.finrank ℝ E),
        IsIso (openDualityMap (isOpenEmbedding_subtypeVal_hom (X := TopCat.of E)
          (isOpen_biUnion fun U hU ↦ (hconv U hU).1)) p q hpq) := by
  induction m with
  | zero =>
    intro s hs hconv p q hpq
    obtain rfl : s = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hs)
    refine isIso_openDualityMap_of_convex _ ?_ p q hpq
    have hr : Set.range (subHom (X := TopCat.of E) (⋃ U ∈ (∅ : Finset (Set E)), U)) = ∅ := by
      ext y; simp
    rw [hr]; exact convex_empty
  | succ m ih =>
    intro s hs hconv p q hpq
    by_cases hempty : s = ∅
    · subst hempty; exact ih ∅ (Nat.zero_le m) hconv p q hpq
    · obtain ⟨U, hUs⟩ := Finset.ne_empty_iff_nonempty.1 hempty
      let t : Finset (Set E) := s.erase U
      have ht_card : t.card ≤ m := by
        dsimp only [t]; rw [Finset.card_erase_of_mem hUs]
        have := Finset.card_pos.2 ⟨U, hUs⟩; omega
      have ht_conv : ∀ V ∈ t, IsOpen V ∧ Convex ℝ V := fun V hV ↦
        hconv V (Finset.mem_of_mem_erase hV)
      have hU_open : IsOpen U := (hconv U hUs).1; have hU_conv : Convex ℝ U := (hconv U hUs).2
      let W : Set E := ⋃ V ∈ s, V; let W₁ : Set E := ⋃ V ∈ t, V
      have hW_open : IsOpen W := isOpen_biUnion fun V hV ↦ (hconv V hV).1
      have hW₁_open : IsOpen W₁ := isOpen_biUnion fun V hV ↦ (ht_conv V hV).1
      have hW_eq : W = U ∪ W₁ := by
        ext y; simp only [W, W₁, t, Set.mem_iUnion, Set.mem_union, Finset.mem_erase]
        refine ⟨fun ⟨V, hVs, hyV⟩ ↦ if h : V = U then Or.inl (h ▸ hyV)
            else Or.inr ⟨V, ⟨h, hVs⟩, hyV⟩,
          fun h ↦ h.elim (fun hyU ↦ ⟨U, hUs, hyU⟩) fun ⟨V, ⟨_, hVs⟩, hyV⟩ ↦ ⟨V, hVs, hyV⟩⟩
      let U' : Set (TopCat.of ↥W) := Subtype.val ⁻¹' U
      let V' : Set (TopCat.of ↥W) := Subtype.val ⁻¹' W₁
      have hU'V' : U' ∪ V' = Set.univ := by
        ext ⟨y, hyW⟩; simp only [U', V', Set.mem_union, Set.mem_preimage, Set.mem_univ, iff_true]
        rw [hW_eq] at hyW; exact hyW
      refine isIso_openDualityMap_union (isOpenEmbedding_subtypeVal_hom (X := TopCat.of E) hW_open)
        (hU_open.preimage continuous_subtypeVal) (hW₁_open.preimage continuous_subtypeVal) hU'V'
        ?_ ?_ ?_ p q hpq
      · intro p' q' hp'q'
        refine isIso_openDualityMap_of_convex _ ?_ p' q' hp'q'
        have hr : Set.range (subHom U' ≫ subHom (X := TopCat.of E) W) = U := by
          ext y; simp only [Set.mem_range, TopCat.hom_comp, ContinuousMap.coe_comp,
            Function.comp_apply]
          exact ⟨fun ⟨⟨⟨_, _⟩, hyU⟩, hy⟩ ↦ by cases hy; exact hyU,
            fun hyU ↦ ⟨⟨⟨y, hW_eq ▸ Or.inl hyU⟩, hyU⟩, rfl⟩⟩
        rw [hr]; exact hU_conv
      · intro p' q' hp'q'
        have := ih t ht_card ht_conv p' q' hp'q'
        refine isIso_openDualityMap_of_range_eq
          (isOpenEmbedding_subtypeVal_hom (X := TopCat.of E) hW₁_open) _ ?_ p' q' hp'q'
        ext y; simp only [Set.mem_range, TopCat.hom_comp, ContinuousMap.coe_comp,
          Function.comp_apply]
        exact ⟨fun ⟨⟨z, hz⟩, hzy⟩ ↦ by cases hzy; exact ⟨⟨⟨z, hW_eq ▸ Or.inr hz⟩, hz⟩, rfl⟩,
          fun ⟨⟨⟨z, _⟩, hz⟩, hzy⟩ ↦ by cases hzy; exact ⟨⟨z, hz⟩, rfl⟩⟩
      · intro p' q' hp'q'
        let tInt : Finset (Set E) := t.image (fun V ↦ U ∩ V)
        have htInt_conv : ∀ A ∈ tInt, IsOpen A ∧ Convex ℝ A := fun A hA ↦ by
          obtain ⟨V, hVt, rfl⟩ := Finset.mem_image.1 hA
          exact ⟨hU_open.inter (ht_conv V hVt).1, hU_conv.inter (ht_conv V hVt).2⟩
        have := ih tInt (Finset.card_image_le.trans ht_card) htInt_conv p' q' hp'q'
        refine isIso_openDualityMap_of_range_eq (isOpenEmbedding_subtypeVal_hom (X := TopCat.of E)
          (isOpen_biUnion fun A hA ↦ (htInt_conv A hA).1)) _ ?_ p' q' hp'q'
        ext y; refine ⟨?_, ?_⟩
        · rintro ⟨⟨z, hz⟩, rfl⟩
          obtain ⟨A, hAt, hzA⟩ := Set.mem_iUnion₂.1 hz
          obtain ⟨V, hVt, rfl⟩ := Finset.mem_image.1 hAt
          exact ⟨⟨⟨z, hW_eq ▸ Or.inl hzA.1⟩, hzA.1, Set.mem_biUnion hVt hzA.2⟩, rfl⟩
        · rintro ⟨⟨⟨z, _⟩, hzU, hzW₁⟩, rfl⟩
          obtain ⟨V, hVt, hzV⟩ := Set.mem_iUnion₂.1 hzW₁
          exact ⟨⟨z, Set.mem_iUnion₂.2 ⟨U ∩ V, Finset.mem_image_of_mem _ hVt, hzU, hzV⟩⟩, rfl⟩

/-- **Poincaré Duality for Open Subsets of Euclidean Space**: for any open embedding `j : X ⟶ E`
into a finite-dimensional real normed space `E` and `p + q = Module.finrank ℝ E`, the cap-product
morphism `openDualityMap hj p q hpq : H^p_c(X; ℚ) ⟶ H_q(X; ℚ)` is an isomorphism. -/
theorem isIso_openDualityMap {X : TopCat.{0}} {j : X ⟶ TopCat.of E}
    (hj : IsOpenEmbedding j) (p q : ℕ) (hpq : p + q = Module.finrank ℝ E) :
    IsIso (openDualityMap hj p q hpq) := by
  have : T2Space X := hj.isEmbedding.t2Space
  choose r hr_pos hr_sub using fun x : X ↦
    Metric.isOpen_iff.1 hj.isOpen_range (j x) (Set.mem_range_self x)
  let B : X → Opens X := fun x ↦
    ⟨j ⁻¹' Metric.ball (j x) (r x), Metric.isOpen_ball.preimage j.hom.continuous⟩
  let V : Finset X → Opens X := fun s ↦ ⨆ x ∈ s, B x
  have hV_mono : Monotone V := fun _ _ hst ↦ biSup_mono hst
  have hV_cov : ⨆ s : Finset X, V s = ⊤ := eq_top_iff.2 fun x _ ↦ Opens.mem_iSup.2
    ⟨{x}, (show V {x} = B x by simp [V]) ▸ Metric.mem_ball_self (hr_pos x)⟩
  have hIso_s (s : Finset X) :
      IsIso (openDualityMap (isOpenEmbedding_comp_hom (V s).isOpenEmbedding hj) p q hpq) := by
    let balls : Finset (Set E) := s.image (fun x ↦ Metric.ball (j x) (r x))
    have hballs : ∀ U ∈ balls, IsOpen U ∧ Convex ℝ U := fun U hU ↦ by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hU; exact ⟨Metric.isOpen_ball, convex_ball _ _⟩
    have := isIso_openDualityMap_finset_convex_aux balls.card balls le_rfl hballs p q hpq
    refine isIso_openDualityMap_of_range_eq (isOpenEmbedding_subtypeVal_hom (X := TopCat.of E)
      (isOpen_biUnion fun U hU ↦ (hballs U hU).1)) _ ?_ p q hpq
    ext y; refine ⟨?_, ?_⟩
    · rintro ⟨⟨z, hz⟩, rfl⟩
      obtain ⟨U, hUb, hzU⟩ := Set.mem_iUnion₂.1 hz; obtain ⟨x, hxs, rfl⟩ := Finset.mem_image.1 hUb
      obtain ⟨w, hw⟩ := hr_sub x hzU
      exact ⟨⟨w, Opens.mem_iSup.2 ⟨x, Opens.mem_iSup.2 ⟨hxs,
        show j w ∈ Metric.ball (j x) (r x) from hw.symm ▸ hzU⟩⟩⟩, hw⟩
    · rintro ⟨⟨w, hwV⟩, rfl⟩
      obtain ⟨x, hx⟩ := Opens.mem_iSup.1 hwV; obtain ⟨hxs, hw⟩ := Opens.mem_iSup.1 hx
      exact ⟨⟨j w, Set.mem_iUnion₂.2 ⟨Metric.ball (j x) (r x),
        Finset.mem_image_of_mem _ hxs, hw⟩⟩, rfl⟩
  let F₁ := hV_mono.functor ⋙ TopCat.compactSupportCohomologyOpens ratMod ℚ ratMod X p
  let F₂ := (hV_mono.functor ⋙ Opens.toTopCat X) ⋙
    (singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod
  let α : F₁ ⟶ F₂ :=
    { app s := openDualityMap (isOpenEmbedding_comp_hom (V s).isOpenEmbedding hj) p q hpq
      naturality s t f := by
        dsimp only [F₁, F₂, Functor.comp_map, TopCat.compactSupportCohomologyOpens_map]
        have hcomp_eq : (Opens.toTopCat X).map (homOfLE (hV_mono f.le)) ≫ ((V t).inclusion' ≫ j) =
            (V s).inclusion' ≫ j := by
          rw [← Category.assoc, Opens.toTopCat_map_comp_inclusion']
        exact (compactSupportCohomologyExtend_comp_openDualityMap
          (Opens.isOpenEmbedding_toTopCat_map (homOfLE (hV_mono f.le)))
          (isOpenEmbedding_comp_hom (V t).isOpenEmbedding hj)
          (isOpenEmbedding_comp_hom (Opens.isOpenEmbedding_toTopCat_map (homOfLE (hV_mono f.le)))
            (isOpenEmbedding_comp_hom (V t).isOpenEmbedding hj)) p q hpq).trans
          (congrArg (· ≫ _) (openDualityMap_congr hcomp_eq _ _ p q hpq)) }
  let c₁ := (TopCat.compactSupportCohomologyOpensCocone ratMod ℚ ratMod X p).whisker hV_mono.functor
  let cTop : Cocone (hV_mono.functor ⋙ Opens.toTopCat X) :=
    { pt := X
      ι := { app s := (V s).inclusion'
             naturality _ _ f := (Opens.toTopCat_map_comp_inclusion' (homOfLE (hV_mono f.le))).trans
               (Category.comp_id _).symm } }
  let hc₁ : IsColimit c₁ := TopCat.isColimitCompactSupportCohomologyOpensCocone hV_mono hV_cov p
  let hc₂ : IsColimit (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).mapCocone cTop) :=
    TauCeti.isColimitMapCoconeSingularHomology ratMod q cTop
      (fun s ↦ (V s).isOpenEmbedding.isEmbedding) (fun K hK ↦ by
        obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x ↦ (B x : Set X)) (fun x ↦ (B x).isOpen)
          (fun x _ ↦ Set.mem_iUnion.2 ⟨x, Metric.mem_ball_self (hr_pos x)⟩)
        refine ⟨s, fun x hxK ↦ ⟨⟨x, ?_⟩, rfl⟩⟩
        obtain ⟨y, hy⟩ := Set.mem_iUnion₂.1 (hs hxK)
        exact Opens.mem_iSup.2 ⟨y, Opens.mem_iSup.2 hy⟩)
  exact isIso_of_isColimit_natTrans α hIso_s hc₁ hc₂ (openDualityMap hj p q hpq) fun s ↦
    compactSupportCohomologyExtend_comp_openDualityMap (V s).isOpenEmbedding hj
      (isOpenEmbedding_comp_hom (V s).isOpenEmbedding hj) p q hpq

end GeneralOpenDuality

end AlgebraicGeometry
