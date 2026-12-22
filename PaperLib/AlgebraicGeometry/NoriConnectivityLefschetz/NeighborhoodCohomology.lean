/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.EuclideanFundClass
public import TauCeti.Topology.Category.TopTriple
public import TauCeti.AlgebraicTopology.Singular.Triple
public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.WithAlgebraicStructures
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.FiveLemma
import Mathlib.Topology.Compactness.Compact

/-!
# Neighborhood singular cohomology and triple long exact sequences

For a topological space `X` and subsets `A, B ⊆ X`, we define rational neighborhood cohomology
`nbhdCohomology X A B n := colim_{(U, V)} H^n(U, V; ℚ)` over open neighborhood pairs `(U, V)`
with `A ⊆ U`, `B ⊆ V`, and `V ⊆ U` ordered by reverse inclusion.

## Main declarations

* `AlgebraicGeometry.tripleCohomologyδ` and exactness/naturality of the rational cohomology long
  exact sequence of a topological triple `TauCeti.TopTriple`.
* `AlgebraicGeometry.OpenNhdPair` and `AlgebraicGeometry.nbhdCohomology`: neighborhood cohomology
  `ℋ^n(X; A, B)` with contravariant functoriality `nbhdCohomologyMap`, open-pair and
  open-embedding comparison isomorphisms, compact homotopy invariance, and retraction vanishing.
* `AlgebraicGeometry.nbhdTripleδ`, exactness/naturality of the neighborhood triple LES, and the
  Five Lemma `isIso_nbhdCohomologyMap_outer_of_total_inner`.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open TauCeti

namespace AlgebraicGeometry

/-! ### 1. Rational cohomology long exact sequence of a topological triple -/

/-- Every monomorphism of `ℚ`-vector spaces is a split monomorphism. -/
private lemma isSplitMono_of_mono_ratMod {M N : ModuleCat.{0} ℚ} (f : M ⟶ N) [Mono f] :
    IsSplitMono f := by
  have hinj : Function.Injective f.hom := (ModuleCat.mono_iff_injective f).1 inferInstance
  obtain ⟨g, hg⟩ := f.hom.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hinj)
  exact ⟨⟨ModuleCat.ofHom g, by ext x; exact LinearMap.congr_fun hg x⟩⟩

/-- The short complex `C*(X, A; ℚ) ⟶ C*(X, B; ℚ) ⟶ C*(A, B; ℚ)` of relative singular cochains
associated to a topological triple `T = (X, A, B)`. -/
abbrev tripleCochainShortComplex (T : TopTriple.{0}) :
    ShortComplex (CochainComplex (ModuleCat.{0} ℚ) ℕ) :=
  (T.singularChainComplexShortComplex ratMod).op.map
    (TauCeti.ChainComplex.linearYonedaFunctor ℚ ratMod)

/-- The relative singular cochain sequence of a topological triple over `ℚ` is short exact. -/
lemma shortExact_tripleCochainShortComplex (T : TopTriple.{0}) :
    (tripleCochainShortComplex T).ShortExact := by
  have hS := T.shortExact_singularChainComplexShortComplex ratMod
  have : ∀ i, IsSplitMono ((T.singularChainComplexShortComplex ratMod).f.f i) := fun i ↦ by
    have : Mono (T.singularChainComplexShortComplex ratMod).f := hS.mono_f
    have : Mono ((T.singularChainComplexShortComplex ratMod).f.f i) :=
      Functor.map_mono (HomologicalComplex.eval (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) i) _
    exact isSplitMono_of_mono_ratMod _
  exact TauCeti.ChainComplex.shortExact_map_linearYonedaFunctor ℚ ratMod hS

/-- The connecting morphism `H^n(A, B; ℚ) ⟶ H^m(X, A; ℚ)` (`n + 1 = m`) of a topological triple
`T = (X, A, B)`. -/
def tripleCohomologyδ (T : TopTriple.{0}) (n m : ℕ) (h : n + 1 = m := by lia) :
    (TopTriple.innerPair.obj T).singularCohomology ratMod ℚ ratMod n ⟶
      (TopTriple.outerPair.obj T).singularCohomology ratMod ℚ ratMod m :=
  (shortExact_tripleCochainShortComplex T).δ n m (by simpa)

/-- Definitional unfolding of `tripleCohomologyδ` as the short-exact connecting morphism. -/
lemma tripleCohomologyδ_eq (T : TopTriple.{0}) (n m : ℕ) (h : n + 1 = m := by lia) :
    tripleCohomologyδ T n m h =
      (shortExact_tripleCochainShortComplex T).δ n m (by simpa) := by rfl

/-- The composite `H^n(X, A; ℚ) ⟶ H^n(X, B; ℚ) ⟶ H^n(A, B; ℚ)` vanishes. -/
@[reassoc (attr := simp)]
lemma tripleCohomologyMap_totalToOuter_comp_innerToTotal (T : TopTriple.{0}) (n : ℕ) :
    TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
        (TopTriple.totalToOuter.app T) n ≫
      TopPair.singularCohomologyMap (TopTriple.innerToTotal.app T) n = 0 := by
  rw [← HomologicalComplex.homologyMap_comp]
  change HomologicalComplex.homologyMap ((tripleCochainShortComplex T).f ≫
    (tripleCochainShortComplex T).g) n = 0
  rw [(tripleCochainShortComplex T).zero, HomologicalComplex.homologyMap_zero]

/-- The composite `H^n(A, B; ℚ) ⟶ H^m(X, A; ℚ) ⟶ H^m(X, B; ℚ)` vanishes. -/
@[reassoc (attr := simp)]
lemma tripleCohomologyδ_comp (T : TopTriple.{0}) (n m : ℕ) (h : n + 1 = m := by lia) :
    tripleCohomologyδ T n m h ≫
      TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
        (TopTriple.totalToOuter.app T) m = 0 :=
  (shortExact_tripleCochainShortComplex T).δ_comp n m (by simpa)

/-- The composite `H^n(X, B; ℚ) ⟶ H^n(A, B; ℚ) ⟶ H^m(X, A; ℚ)` vanishes. -/
@[reassoc (attr := simp)]
lemma comp_tripleCohomologyδ (T : TopTriple.{0}) (n m : ℕ) (h : n + 1 = m := by lia) :
    TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
        (TopTriple.innerToTotal.app T) n ≫
      tripleCohomologyδ T n m h = 0 :=
  (shortExact_tripleCochainShortComplex T).comp_δ n m (by simpa)

/-- Exactness at `H^m(X, A; ℚ)` in the rational cohomology LES of a triple. -/
lemma tripleCohomology_exact_outer (T : TopTriple.{0}) (n m : ℕ) (h : n + 1 = m := by lia) :
    (ShortComplex.mk _ _ (tripleCohomologyδ_comp T n m h)).Exact :=
  (shortExact_tripleCochainShortComplex T).homology_exact₁ n m (by simpa)

/-- Exactness at `H^n(X, B; ℚ)` in the rational cohomology LES of a triple. -/
lemma tripleCohomology_exact_total (T : TopTriple.{0}) (n : ℕ) :
    (ShortComplex.mk _ _ (tripleCohomologyMap_totalToOuter_comp_innerToTotal T n)).Exact :=
  (shortExact_tripleCochainShortComplex T).homology_exact₂ n

/-- Exactness at `H^n(A, B; ℚ)` in the rational cohomology LES of a triple. -/
lemma tripleCohomology_exact_inner (T : TopTriple.{0}) (n m : ℕ) (h : n + 1 = m := by lia) :
    (ShortComplex.mk _ _ (comp_tripleCohomologyδ T n m h)).Exact :=
  (shortExact_tripleCochainShortComplex T).homology_exact₃ n m (by simpa)

/-- In degree `0`, `H^0(X, A; ℚ) ⟶ H^0(X, B; ℚ)` is a monomorphism. -/
lemma mono_tripleCohomologyMap_totalToOuter_zero (T : TopTriple.{0}) :
    Mono (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
      (TopTriple.totalToOuter.app T) 0) := by
  have : Mono (tripleCochainShortComplex T).f := (shortExact_tripleCochainShortComplex T).mono_f
  have : Mono ((tripleCochainShortComplex T).f.f 0) :=
    Functor.map_mono (HomologicalComplex.eval (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 0)
      (tripleCochainShortComplex T).f
  exact HomologicalComplex.mono_homologyMap_of_mono_of_not_rel (tripleCochainShortComplex T).f 0
    fun i h ↦ by rw [ComplexShape.up_Rel] at h; omega

/-- Naturality of the triple cohomology connecting morphism under morphisms of triples. -/
@[reassoc]
lemma tripleCohomologyδ_naturality {T T' : TopTriple.{0}} (φ : T ⟶ T') (n m : ℕ)
    (h : n + 1 = m := by lia) :
    tripleCohomologyδ T' n m h ≫
        TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
          (TopTriple.outerPair.map φ) m =
      TopPair.singularCohomologyMap (TopTriple.innerPair.map φ) n ≫
        tripleCohomologyδ T n m h := by
  let F : (ChainComplex (ModuleCat.{0} ℚ) ℕ)ᵒᵖ ⥤ CochainComplex (ModuleCat.{0} ℚ) ℕ :=
    TauCeti.ChainComplex.linearYonedaFunctor ℚ ratMod
  let ψ₀ : T.singularChainComplexShortComplex ratMod ⟶
      T'.singularChainComplexShortComplex ratMod :=
    { τ₁ := TopPair.singularChainComplexMap (TopTriple.innerPair.map φ) ratMod
      τ₂ := TopPair.singularChainComplexMap (TopTriple.totalPair.map φ) ratMod
      τ₃ := TopPair.singularChainComplexMap (TopTriple.outerPair.map φ) ratMod
      comm₁₂ := (Functor.whiskerRight TopTriple.innerToTotal
        (TopPair.toSSetPair ⋙ (SSetPair.chainComplexFunctor _).obj ratMod)).naturality φ
      comm₂₃ := (Functor.whiskerRight TopTriple.totalToOuter
        (TopPair.toSSetPair ⋙ (SSetPair.chainComplexFunctor _).obj ratMod)).naturality φ }
  let ψ : tripleCochainShortComplex T' ⟶ tripleCochainShortComplex T :=
    { τ₁ := F.map ψ₀.τ₃.op
      τ₂ := F.map ψ₀.τ₂.op
      τ₃ := F.map ψ₀.τ₁.op
      comm₁₂ := by
        change F.map ψ₀.τ₃.op ≫ F.map (T.singularChainComplexShortComplex ratMod).g.op =
          F.map (T'.singularChainComplexShortComplex ratMod).g.op ≫ F.map ψ₀.τ₂.op
        rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, ψ₀.comm₂₃]
      comm₂₃ := by
        change F.map ψ₀.τ₂.op ≫ F.map (T.singularChainComplexShortComplex ratMod).f.op =
          F.map (T'.singularChainComplexShortComplex ratMod).f.op ≫ F.map ψ₀.τ₁.op
        rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, ψ₀.comm₁₂] }
  exact HomologicalComplex.HomologySequence.δ_naturality ψ
    (shortExact_tripleCochainShortComplex T') (shortExact_tripleCochainShortComplex T)
    n m (by simpa)

/-- Underlying ambient-point evaluation of a composite of maps between inclusion pairs. -/
lemma topPair_ofInclusion_fst_comp_val {X Y Z : TopCat.{0}} {s t : Set X} {s' t' : Set Y}
    {s'' t'' : Set Z} {hst : s ⊆ t} {hst' : s' ⊆ t'} {hst'' : s'' ⊆ t''}
    (f : TopPair.ofInclusion hst ⟶ TopPair.ofInclusion hst')
    (g : TopPair.ofInclusion hst' ⟶ TopPair.ofInclusion hst'')
    (x : (TopPair.ofInclusion hst).fst) :
    (TopPair.Hom.fst (f ≫ g) x).val = (TopPair.Hom.fst g (TopPair.Hom.fst f x)).val := rfl

/-- Underlying ambient-point evaluation of `TopPair.ofInclusionMap` on the ambient subspace. -/
lemma ofInclusionMap_fst_val {X Y : TopCat.{0}} {s t : Set X} {s' t' : Set Y}
    (hst : s ⊆ t) (hst' : s' ⊆ t') (g : C(t, t'))
    (hg : ∀ x : t, (x : X) ∈ s → (g x : Y) ∈ s')
    (x : (TopPair.ofInclusion hst).fst) :
    (TopPair.Hom.fst (TopPair.ofInclusionMap hst hst' g hg) x).val = (g x).val :=
  congrArg Subtype.val (TopPair.ofInclusionMap_fst_apply g hg x)

/-- Extensionality for morphisms between inclusion pairs `TopPair.ofInclusion`: two morphisms agree
as soon as their ambient components agree at every point. -/
lemma topPair_ofInclusion_hom_ext {X Y : TopCat.{0}} {s t : Set X} {s' t' : Set Y}
    {hst : s ⊆ t} {hst' : s' ⊆ t'}
    {f g : TopPair.ofInclusion hst ⟶ TopPair.ofInclusion hst'}
    (hfst : ∀ x : (TopPair.ofInclusion hst).fst,
      (TopPair.Hom.fst f x).val = (TopPair.Hom.fst g x).val) : f = g := by
  ext x : 2
  · have hf := congrArg Subtype.val (TopPair.Hom.w_apply f x)
    have hg := congrArg Subtype.val (TopPair.Hom.w_apply g x)
    exact Subtype.ext (hf.trans ((hfst ⟨x.val, hst x.property⟩).trans hg.symm))
  · exact Subtype.ext (hfst x)

/-- A continuous map `f : X ⟶ Y` carrying `u ⊆ u'`, `t ⊆ t'`, `s ⊆ s'` induces a morphism of
inclusion triples `(u, t, s) ⟶ (u', t', s')`. -/
def ofInclusionsTripleMap {X Y : TopCat.{0}} {s t u : Set X} {s' t' u' : Set Y}
    (hst : s ⊆ t) (htu : t ⊆ u) (hst' : s' ⊆ t') (htu' : t' ⊆ u')
    (f : X ⟶ Y) (hfu : Set.MapsTo f u u') (hft : Set.MapsTo f t t') (hfs : Set.MapsTo f s s') :
    TopTriple.ofInclusions hst htu ⟶ TopTriple.ofInclusions hst' htu' :=
  ObjectProperty.homMk
    (ComposableArrows.homMk₂
      (TopCat.ofHom ⟨hfs.restrict, f.hom.continuous.restrict hfs⟩)
      (TopCat.ofHom ⟨hft.restrict, f.hom.continuous.restrict hft⟩)
      (TopCat.ofHom ⟨hfu.restrict, f.hom.continuous.restrict hfu⟩)
      (by ext x; rfl) (by ext x; rfl))

/-- Inner-pair action of `ofInclusionsTripleMap`. -/
@[simp]
lemma innerPair_map_ofInclusionsTripleMap {X Y : TopCat.{0}} {s t u : Set X} {s' t' u' : Set Y}
    (hst : s ⊆ t) (htu : t ⊆ u) (hst' : s' ⊆ t') (htu' : t' ⊆ u')
    (f : X ⟶ Y) (hfu : Set.MapsTo f u u') (hft : Set.MapsTo f t t') (hfs : Set.MapsTo f s s') :
    TopTriple.innerPair.map (ofInclusionsTripleMap hst htu hst' htu' f hfu hft hfs) =
      TopPair.ofInclusionMap hst hst' ⟨hft.restrict, f.hom.continuous.restrict hft⟩
        fun _ hx ↦ hfs hx :=
  TopPair.hom_ext_of_fst _ (by ext x; exact (TopPair.ofInclusionMap_fst_apply _ _ x).symm)

/-- Outer-pair action of `ofInclusionsTripleMap`. -/
@[simp]
lemma outerPair_map_ofInclusionsTripleMap {X Y : TopCat.{0}} {s t u : Set X} {s' t' u' : Set Y}
    (hst : s ⊆ t) (htu : t ⊆ u) (hst' : s' ⊆ t') (htu' : t' ⊆ u')
    (f : X ⟶ Y) (hfu : Set.MapsTo f u u') (hft : Set.MapsTo f t t') (hfs : Set.MapsTo f s s') :
    TopTriple.outerPair.map (ofInclusionsTripleMap hst htu hst' htu' f hfu hft hfs) =
      TopPair.ofInclusionMap htu htu' ⟨hfu.restrict, f.hom.continuous.restrict hfu⟩
        fun _ hx ↦ hft hx :=
  TopPair.hom_ext_of_fst _ (by ext x; exact (TopPair.ofInclusionMap_fst_apply _ _ x).symm)

/-- Total-pair action of `ofInclusionsTripleMap`. -/
@[simp]
lemma totalPair_map_ofInclusionsTripleMap {X Y : TopCat.{0}} {s t u : Set X} {s' t' u' : Set Y}
    (hst : s ⊆ t) (htu : t ⊆ u) (hst' : s' ⊆ t') (htu' : t' ⊆ u')
    (f : X ⟶ Y) (hfu : Set.MapsTo f u u') (hft : Set.MapsTo f t t') (hfs : Set.MapsTo f s s') :
    TopTriple.totalPair.map (ofInclusionsTripleMap hst htu hst' htu' f hfu hft hfs) =
      TopPair.ofInclusionMap (hst.trans htu) (hst'.trans htu')
        ⟨hfu.restrict, f.hom.continuous.restrict hfu⟩ fun _ hx ↦ hfs hx :=
  TopPair.hom_ext_of_fst _ (by ext x; exact (TopPair.ofInclusionMap_fst_apply _ _ x).symm)

/-- Triple connecting morphism `H^n(t, s; ℚ) ⟶ H^m(u, t; ℚ)` with explicit `TopPair.ofInclusion`
domain and codomain. -/
def inclusionsTripleδ {X : TopCat.{0}} {s t u : Set X} (hst : s ⊆ t) (htu : t ⊆ u)
    (n m : ℕ) (h : n + 1 = m := by lia) :
    (TopPair.ofInclusion hst).singularCohomology ratMod ℚ ratMod n ⟶
      (TopPair.ofInclusion htu).singularCohomology ratMod ℚ ratMod m :=
  tripleCohomologyδ (TopTriple.ofInclusions hst htu) n m h

/-- Definitional unfolding of `inclusionsTripleδ` as `tripleCohomologyδ` on `ofInclusions`. -/
lemma inclusionsTripleδ_eq {X : TopCat.{0}} {s t u : Set X} (hst : s ⊆ t) (htu : t ⊆ u)
    (n m : ℕ) (h : n + 1 = m := by lia) :
    inclusionsTripleδ hst htu n m h = tripleCohomologyδ (TopTriple.ofInclusions hst htu) n m h :=
  by rfl

/-- Naturality of `inclusionsTripleδ` for maps of inclusion triples. -/
@[reassoc]
lemma inclusionsTripleδ_naturality {X Y : TopCat.{0}} {s t u : Set X} {s' t' u' : Set Y}
    (hst : s ⊆ t) (htu : t ⊆ u) (hst' : s' ⊆ t') (htu' : t' ⊆ u')
    (f : X ⟶ Y) (hfu : Set.MapsTo f u u') (hft : Set.MapsTo f t t') (hfs : Set.MapsTo f s s')
    (n m : ℕ) (h : n + 1 = m := by lia) :
    inclusionsTripleδ hst' htu' n m h ≫
        TopPair.singularCohomologyMap (TopPair.ofInclusionMap htu htu'
          ⟨hfu.restrict, f.hom.continuous.restrict hfu⟩ fun _ hx ↦ hft hx) m =
      TopPair.singularCohomologyMap (TopPair.ofInclusionMap hst hst'
          ⟨hft.restrict, f.hom.continuous.restrict hft⟩ fun _ hx ↦ hfs hx) n ≫
        inclusionsTripleδ hst htu n m h := by
  have hnat := tripleCohomologyδ_naturality
    (ofInclusionsTripleMap hst htu hst' htu' f hfu hft hfs) n m h
  rwa [innerPair_map_ofInclusionsTripleMap, outerPair_map_ofInclusionsTripleMap] at hnat

/-- Naturality of `inclusionsTripleδ` for subset inclusions inside the same space `X`. -/
@[reassoc]
private lemma inclusionsTripleδ_naturality_subset {X : TopCat.{0}}
    {s t u s' t' u' : Set X} (hst : s ⊆ t) (htu : t ⊆ u) (hst' : s' ⊆ t') (htu' : t' ⊆ u')
    (hu : u ⊆ u') (ht : t ⊆ t') (hs : s ⊆ s') (n m : ℕ) (h : n + 1 = m := by lia) :
    inclusionsTripleδ hst' htu' n m h ≫
        TopPair.singularCohomologyMap
          (TopPair.ofInclusionMap htu htu' (ContinuousMap.inclusion hu)
            fun _ hx ↦ by simpa using ht hx) m =
      TopPair.singularCohomologyMap
          (TopPair.ofInclusionMap hst hst' (ContinuousMap.inclusion ht)
            fun _ hx ↦ by simpa using hs hx) n ≫
        inclusionsTripleδ hst htu n m h := by
  have hnat := inclusionsTripleδ_naturality hst htu hst' htu' (𝟙 X)
    (fun _ hx ↦ hu hx) (fun _ hx ↦ ht hx) (fun _ hx ↦ hs hx) n m h
  have h1 : TopPair.ofInclusionMap htu htu'
        ⟨(show Set.MapsTo (𝟙 X) u u' from fun _ hx ↦ hu hx).restrict,
          (𝟙 X : X ⟶ X).hom.continuous.restrict _⟩ (fun _ hx ↦ ht hx) =
      TopPair.ofInclusionMap htu htu' (ContinuousMap.inclusion hu)
        fun _ hx ↦ by simpa using ht hx :=
    topPair_ofInclusion_hom_ext fun _ ↦ by rw [ofInclusionMap_fst_val, ofInclusionMap_fst_val]; rfl
  have h2 : TopPair.ofInclusionMap hst hst'
        ⟨(show Set.MapsTo (𝟙 X) t t' from fun _ hx ↦ ht hx).restrict,
          (𝟙 X : X ⟶ X).hom.continuous.restrict _⟩ (fun _ hx ↦ hs hx) =
      TopPair.ofInclusionMap hst hst' (ContinuousMap.inclusion ht)
        fun _ hx ↦ by simpa using hs hx :=
    topPair_ofInclusion_hom_ext fun _ ↦ by rw [ofInclusionMap_fst_val, ofInclusionMap_fst_val]; rfl
  rwa [h1, h2] at hnat

private lemma innerToTotal_app_ofInclusions {X : TopCat.{0}} {s t u : Set X}
    (hst : s ⊆ t) (htu : t ⊆ u) :
    TopTriple.innerToTotal.app (TopTriple.ofInclusions hst htu) =
      TopPair.ofInclusionMap hst (hst.trans htu) (ContinuousMap.inclusion htu)
        fun _ hx ↦ by simpa using hx :=
  topPair_ofInclusion_hom_ext fun x ↦ by
    change (TopPair.Hom.fst (TopTriple.innerToTotal.app (TopTriple.ofInclusions hst htu)) x).val = _
    rw [TopTriple.innerToTotal_app_fst, ofInclusionMap_fst_val]; rfl

private lemma inclusionsTriple_comp {X : TopCat.{0}} {s t u : Set X}
    (hst : s ⊆ t) (htu : t ⊆ u) (n : ℕ) :
    TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
        (TopPair.ofInclusionMap (hst.trans htu) htu (ContinuousMap.id _) fun _ hx ↦ hst hx) n ≫
      TopPair.singularCohomologyMap (TopPair.ofInclusionMap hst (hst.trans htu)
        (ContinuousMap.inclusion htu) fun _ hx ↦ by simpa using hx) n = 0 := by
  have ht := tripleCohomologyMap_totalToOuter_comp_innerToTotal (TopTriple.ofInclusions hst htu) n
  rwa [TopTriple.totalToOuter_app_ofInclusions, innerToTotal_app_ofInclusions] at ht

private lemma inclusionsTripleδ_comp {X : TopCat.{0}} {s t u : Set X}
    (hst : s ⊆ t) (htu : t ⊆ u) (n m : ℕ) (h : n + 1 = m := by lia) :
    inclusionsTripleδ hst htu n m h ≫
      TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
        (TopPair.ofInclusionMap (hst.trans htu) htu (ContinuousMap.id _) fun _ hx ↦ hst hx) m =
      0 := by
  have ht := tripleCohomologyδ_comp (TopTriple.ofInclusions hst htu) n m h
  rwa [TopTriple.totalToOuter_app_ofInclusions] at ht

private lemma comp_inclusionsTripleδ {X : TopCat.{0}} {s t u : Set X}
    (hst : s ⊆ t) (htu : t ⊆ u) (n m : ℕ) (h : n + 1 = m := by lia) :
    TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
        (TopPair.ofInclusionMap hst (hst.trans htu)
          (ContinuousMap.inclusion htu) fun _ hx ↦ by simpa using hx) n ≫
      inclusionsTripleδ hst htu n m h = 0 := by
  have ht := comp_tripleCohomologyδ (TopTriple.ofInclusions hst htu) n m h
  rwa [innerToTotal_app_ofInclusions] at ht

private lemma singularCohomologyMap_congr_apply {P Q : TopPair.{0}} {f g : P ⟶ Q}
    (h : f = g) (n : ℕ) (x : Q.singularCohomology ratMod ℚ ratMod n) :
    TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod) f n x =
      TopPair.singularCohomologyMap g n x := by
  subst h; rfl

/-- Exactness of the inclusion-triple cohomology LES at `H^m(u, t; ℚ)`. -/
private lemma inclusionsTriple_exact_outer {X : TopCat.{0}} {s t u : Set X}
    (hst : s ⊆ t) (htu : t ⊆ u) (n m : ℕ) (h : n + 1 = m := by lia)
    (y : (TopPair.ofInclusion htu).singularCohomology ratMod ℚ ratMod m)
    (hy : TopPair.singularCohomologyMap
      (TopPair.ofInclusionMap (hst.trans htu) htu (ContinuousMap.id _) fun _ hx ↦ hst hx) m y =
        0) :
    ∃ z, inclusionsTripleδ hst htu n m h z = y := by
  have hEx := (ShortComplex.moduleCat_exact_iff _).1
    (tripleCohomology_exact_outer (TopTriple.ofInclusions hst htu) n m h) y
  exact hEx ((singularCohomologyMap_congr_apply
    (TopTriple.totalToOuter_app_ofInclusions hst htu) m y).trans hy)

/-- Exactness of the inclusion-triple cohomology LES at `H^n(u, s; ℚ)`. -/
private lemma inclusionsTriple_exact_total {X : TopCat.{0}} {s t u : Set X}
    (hst : s ⊆ t) (htu : t ⊆ u) (n : ℕ)
    (y : (TopPair.ofInclusion (hst.trans htu)).singularCohomology ratMod ℚ ratMod n)
    (hy : TopPair.singularCohomologyMap
      (TopPair.ofInclusionMap hst (hst.trans htu) (ContinuousMap.inclusion htu)
        fun _ hx ↦ by simpa using hx) n y = 0) :
    ∃ z, TopPair.singularCohomologyMap
      (TopPair.ofInclusionMap (hst.trans htu) htu (ContinuousMap.id _) fun _ hx ↦ hst hx) n z =
        y := by
  have hEx := (ShortComplex.moduleCat_exact_iff _).1
    (tripleCohomology_exact_total (TopTriple.ofInclusions hst htu) n) y
  obtain ⟨z, hz⟩ := hEx ((singularCohomologyMap_congr_apply
    (innerToTotal_app_ofInclusions hst htu) n y).trans hy)
  exact ⟨z, (singularCohomologyMap_congr_apply
    (TopTriple.totalToOuter_app_ofInclusions hst htu) n z).symm.trans hz⟩

/-- Exactness of the inclusion-triple cohomology LES at `H^n(t, s; ℚ)`. -/
private lemma inclusionsTriple_exact_inner {X : TopCat.{0}} {s t u : Set X}
    (hst : s ⊆ t) (htu : t ⊆ u) (n m : ℕ) (h : n + 1 = m := by lia)
    (y : (TopPair.ofInclusion hst).singularCohomology ratMod ℚ ratMod n)
    (hy : inclusionsTripleδ hst htu n m h y = 0) :
    ∃ z, TopPair.singularCohomologyMap
      (TopPair.ofInclusionMap hst (hst.trans htu) (ContinuousMap.inclusion htu)
        fun _ hx ↦ by simpa using hx) n z = y := by
  have hEx := (ShortComplex.moduleCat_exact_iff _).1
    (tripleCohomology_exact_inner (TopTriple.ofInclusions hst htu) n m h) y
  obtain ⟨z, hz⟩ := hEx hy
  exact ⟨z, (singularCohomologyMap_congr_apply
    (innerToTotal_app_ofInclusions hst htu) n z).symm.trans hz⟩

/-- Injectivity of `H^0(u, t; ℚ) ⟶ H^0(u, s; ℚ)` for nested subsets `s ⊆ t ⊆ u`. -/
private lemma injective_inclusionsTriple_zero {X : TopCat.{0}} {s t u : Set X}
    (hst : s ⊆ t) (htu : t ⊆ u) :
    Function.Injective (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
      (TopPair.ofInclusionMap (hst.trans htu) htu (ContinuousMap.id _) fun _ hx ↦ hst hx) 0) := by
  have hmono := (ModuleCat.mono_iff_injective _).1
    (mono_tripleCohomologyMap_totalToOuter_zero (TopTriple.ofInclusions hst htu))
  rwa [TopTriple.totalToOuter_app_ofInclusions] at hmono

/-! ### 2. Open neighborhood pairs and neighborhood cohomology -/

/-- An open neighborhood pair `(U, V)` of `(A, B)` in `X`, consisting of open sets `V ⊆ U` with
`A ⊆ U` and `B ⊆ V`. Ordered by reverse inclusion (`P ≤ Q ↔ Q.U ⊆ P.U ∧ Q.V ⊆ P.V`). -/
@[ext]
structure OpenNhdPair (X : TopCat.{0}) (A B : Set X) where
  /-- Open neighborhood of `A`. -/
  U : Set X
  /-- Open neighborhood of `B`, contained in `U`. -/
  V : Set X
  /-- Openness of `U`. -/
  isOpen_U : IsOpen U
  /-- Openness of `V`. -/
  isOpen_V : IsOpen V
  /-- Containment `A ⊆ U`. -/
  subset_U : A ⊆ U
  /-- Containment `B ⊆ V`. -/
  subset_V : B ⊆ V
  /-- Containment `V ⊆ U`. -/
  V_subset_U : V ⊆ U

namespace OpenNhdPair

variable {X Y : TopCat.{0}} {A B : Set X}

/-- Reverse-inclusion partial order on open neighborhood pairs of `(A, B)`. -/
instance instPartialOrder : PartialOrder (OpenNhdPair X A B) where
  le P Q := Q.U ⊆ P.U ∧ Q.V ⊆ P.V
  le_refl _ := ⟨Set.Subset.rfl, Set.Subset.rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩
  le_antisymm _ _ h₁ h₂ :=
    OpenNhdPair.ext (Set.Subset.antisymm h₂.1 h₁.1) (Set.Subset.antisymm h₂.2 h₁.2)

/-- Characterization of the reverse-inclusion order on `OpenNhdPair`. -/
lemma le_iff {P Q : OpenNhdPair X A B} : P ≤ Q ↔ Q.U ⊆ P.U ∧ Q.V ⊆ P.V := Iff.rfl

/-- Join-semilattice structure on `OpenNhdPair` given by pairwise intersection. -/
instance instSemilatticeSup : SemilatticeSup (OpenNhdPair X A B) where
  sup P Q := ⟨P.U ∩ Q.U, P.V ∩ Q.V, P.isOpen_U.inter Q.isOpen_U, P.isOpen_V.inter Q.isOpen_V,
    Set.subset_inter P.subset_U Q.subset_U, Set.subset_inter P.subset_V Q.subset_V,
    Set.inter_subset_inter P.V_subset_U Q.V_subset_U⟩
  le_sup_left _ _ := ⟨Set.inter_subset_left, Set.inter_subset_left⟩
  le_sup_right _ _ := ⟨Set.inter_subset_right, Set.inter_subset_right⟩
  sup_le _ _ _ h₁ h₂ := ⟨Set.subset_inter h₁.1 h₂.1, Set.subset_inter h₁.2 h₂.2⟩

/-- Bottom element `(univ, univ)` of `OpenNhdPair`. -/
instance instOrderBot : OrderBot (OpenNhdPair X A B) where
  bot := ⟨Set.univ, Set.univ, isOpen_univ, isOpen_univ,
    Set.subset_univ _, Set.subset_univ _, Set.Subset.rfl⟩
  bot_le _ := ⟨Set.subset_univ _, Set.subset_univ _⟩

/-- Ambient open neighborhood of a join `P ⊔ Q`. -/
@[simp] lemma sup_U (P Q : OpenNhdPair X A B) : (P ⊔ Q).U = P.U ∩ Q.U := rfl

/-- Subspace open neighborhood of a join `P ⊔ Q`. -/
@[simp] lemma sup_V (P Q : OpenNhdPair X A B) : (P ⊔ Q).V = P.V ∩ Q.V := rfl

/-- Ambient open neighborhood of `⊥`. -/
@[simp] lemma bot_U : (⊥ : OpenNhdPair X A B).U = Set.univ := rfl

/-- Subspace open neighborhood of `⊥`. -/
@[simp] lemma bot_V : (⊥ : OpenNhdPair X A B).V = Set.univ := rfl

/-- The inclusion map of pairs `(Q.U, Q.V) ⟶ (P.U, P.V)` for `P ≤ Q`. -/
def inclMap {P Q : OpenNhdPair X A B} (h : P ≤ Q) :
    TopPair.ofInclusion Q.V_subset_U ⟶ TopPair.ofInclusion P.V_subset_U :=
  TopPair.ofInclusionMap Q.V_subset_U P.V_subset_U (ContinuousMap.inclusion h.1)
    fun _ hx ↦ by simpa using h.2 hx

/-- Underlying ambient-point evaluation of `inclMap`. -/
@[simp]
lemma inclMap_fst_apply {P Q : OpenNhdPair X A B} (h : P ≤ Q)
    (x : (TopPair.ofInclusion Q.V_subset_U).fst) :
    (TopPair.Hom.fst (inclMap h) x).val = x.val :=
  congrArg Subtype.val (TopPair.ofInclusionMap_fst_apply _ _ x)

/-- Underlying subspace-point evaluation of `inclMap`. -/
@[simp]
lemma inclMap_snd_apply {P Q : OpenNhdPair X A B} (h : P ≤ Q) (x : ↥Q.V) :
    (TopPair.Hom.snd (inclMap h) x).val = x.val :=
  TopPair.ofInclusionMap_snd_apply _ _ x

/-- The inclusion map for `le_refl P` is the identity morphism. -/
@[simp]
lemma inclMap_id (P : OpenNhdPair X A B) : inclMap (le_refl P) = 𝟙 _ :=
  topPair_ofInclusion_hom_ext fun _ ↦ by rw [inclMap_fst_apply]; rfl

/-- Functorial composition of inclusion maps `inclMap`. -/
@[reassoc]
lemma inclMap_comp {P Q R : OpenNhdPair X A B} (h₁ : P ≤ Q) (h₂ : Q ≤ R) :
    inclMap h₂ ≫ inclMap h₁ = inclMap (h₁.trans h₂) :=
  topPair_ofInclusion_hom_ext fun _ ↦ by
    simp only [topPair_ofInclusion_fst_comp_val, inclMap_fst_apply]

/-- Pulling back an open neighborhood pair along a continuous map `f : X ⟶ Y`. -/
@[expose]
def comap {A' B' : Set Y} (f : X ⟶ Y) (hfA : Set.MapsTo f A A') (hfB : Set.MapsTo f B B')
    (Q : OpenNhdPair Y A' B') : OpenNhdPair X A B :=
  ⟨f ⁻¹' Q.U, f ⁻¹' Q.V, Q.isOpen_U.preimage f.hom.continuous, Q.isOpen_V.preimage f.hom.continuous,
    fun _ hx ↦ Q.subset_U (hfA hx), fun _ hx ↦ Q.subset_V (hfB hx), Set.preimage_mono Q.V_subset_U⟩

/-- Ambient open neighborhood of `Q.comap f hfA hfB`. -/
@[simp]
lemma comap_U {A' B' : Set Y} (f : X ⟶ Y) (hfA : Set.MapsTo f A A') (hfB : Set.MapsTo f B B')
    (Q : OpenNhdPair Y A' B') : (Q.comap f hfA hfB).U = f ⁻¹' Q.U := rfl

/-- Subspace open neighborhood of `Q.comap f hfA hfB`. -/
@[simp]
lemma comap_V {A' B' : Set Y} (f : X ⟶ Y) (hfA : Set.MapsTo f A A') (hfB : Set.MapsTo f B B')
    (Q : OpenNhdPair Y A' B') : (Q.comap f hfA hfB).V = f ⁻¹' Q.V := rfl

/-- The map of topological pairs `(f⁻¹(Q.U), f⁻¹(Q.V)) ⟶ (Q.U, Q.V)` induced by `f`. -/
def comapPair {A' B' : Set Y} (f : X ⟶ Y) (hfA : Set.MapsTo f A A') (hfB : Set.MapsTo f B B')
    (Q : OpenNhdPair Y A' B') :
    TopPair.ofInclusion (Q.comap f hfA hfB).V_subset_U ⟶ TopPair.ofInclusion Q.V_subset_U :=
  TopPair.ofInclusionMap (Q.comap f hfA hfB).V_subset_U Q.V_subset_U
    ⟨fun x ↦ ⟨f x.val, x.property⟩, by fun_prop⟩ fun _ hx ↦ hx

/-- Underlying ambient-point evaluation of `comapPair`. -/
@[simp]
lemma comapPair_fst_apply {A' B' : Set Y} (f : X ⟶ Y) (hfA : Set.MapsTo f A A')
    (hfB : Set.MapsTo f B B') (Q : OpenNhdPair Y A' B')
    (x : (TopPair.ofInclusion (Q.comap f hfA hfB).V_subset_U).fst) :
    (TopPair.Hom.fst (Q.comapPair f hfA hfB) x).val = f x.val :=
  congrArg Subtype.val (TopPair.ofInclusionMap_fst_apply _ _ x)

/-- Underlying subspace-point evaluation of `comapPair`. -/
@[simp]
lemma comapPair_snd_apply {A' B' : Set Y} (f : X ⟶ Y) (hfA : Set.MapsTo f A A')
    (hfB : Set.MapsTo f B B') (Q : OpenNhdPair Y A' B') (x : ↥(Q.comap f hfA hfB).V) :
    (TopPair.Hom.snd (Q.comapPair f hfA hfB) x).val = f x.val :=
  TopPair.ofInclusionMap_snd_apply _ _ x

/-- Monotonicity of `comap` in the reverse-inclusion order on `OpenNhdPair`. -/
lemma comap_mono {A' B' : Set Y} (f : X ⟶ Y) (hfA : Set.MapsTo f A A') (hfB : Set.MapsTo f B B')
    {Q R : OpenNhdPair Y A' B'} (h : Q ≤ R) : Q.comap f hfA hfB ≤ R.comap f hfA hfB :=
  ⟨Set.preimage_mono h.1, Set.preimage_mono h.2⟩

end OpenNhdPair

/-- The diagram `P ↦ (P.U, P.V)` as a functor `OpenNhdPair X A B ⥤ TopPairᵒᵖ`. -/
@[expose, simps]
def openNhdPairFunctor (X : TopCat.{0}) (A B : Set X) : OpenNhdPair X A B ⥤ TopPair.{0}ᵒᵖ where
  obj P := op (TopPair.ofInclusion P.V_subset_U)
  map h := (OpenNhdPair.inclMap h.le).op
  map_id P := Quiver.Hom.unop_inj (OpenNhdPair.inclMap_id P)
  map_comp f g := Quiver.Hom.unop_inj (OpenNhdPair.inclMap_comp f.le g.le).symm

/-- The filtered diagram `P ↦ H^n(P.U, P.V; ℚ)` over `OpenNhdPair X A B`. -/
abbrev nbhdCohomologyDiagram (X : TopCat.{0}) (A B : Set X) (n : ℕ) :
    OpenNhdPair X A B ⥤ ModuleCat.{0} ℚ :=
  openNhdPairFunctor X A B ⋙ TopPair.singularCohomologyFunctor ratMod ℚ ratMod n

/-- **Rational neighborhood cohomology** `ℋ^n(X; A, B) = colim_{(U, V)} H^n(U, V; ℚ)` of `(A, B)`
inside the ambient topological space `X`. -/
def nbhdCohomology (X : TopCat.{0}) (A B : Set X) (n : ℕ) : ModuleCat.{0} ℚ :=
  colimit (nbhdCohomologyDiagram X A B n)

/-- Canonical map `H^n(P.U, P.V; ℚ) ⟶ ℋ^n(X; A, B)` into neighborhood cohomology. -/
def nbhdCohomologyι {X : TopCat.{0}} {A B : Set X} (n : ℕ) (P : OpenNhdPair X A B) :
    (TopPair.ofInclusion P.V_subset_U).singularCohomology ratMod ℚ ratMod n ⟶
      nbhdCohomology X A B n :=
  colimit.ι (nbhdCohomologyDiagram X A B n) P

private lemma nbhdCohomologyι_def {X : TopCat.{0}} {A B : Set X} (n : ℕ) (P : OpenNhdPair X A B) :
    nbhdCohomologyι n P = colimit.ι (nbhdCohomologyDiagram X A B n) P := rfl

/-- Compatibility of `nbhdCohomologyι` with restriction along `P ≤ Q`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
lemma singularCohomologyMap_comp_nbhdCohomologyι {X : TopCat.{0}} {A B : Set X} (n : ℕ)
    {P Q : OpenNhdPair X A B} (h : P ≤ Q) :
    TopPair.singularCohomologyMap (OpenNhdPair.inclMap h) n ≫ nbhdCohomologyι n Q =
      nbhdCohomologyι n P :=
  colimit.w (nbhdCohomologyDiagram X A B n) (homOfLE h)

/-- Extensionality for morphisms out of `nbhdCohomology X A B n`. -/
@[ext]
lemma nbhdCohomology_hom_ext {X : TopCat.{0}} {A B : Set X} {n : ℕ} {N : ModuleCat.{0} ℚ}
    {f g : nbhdCohomology X A B n ⟶ N}
    (h : ∀ P : OpenNhdPair X A B, nbhdCohomologyι n P ≫ f = nbhdCohomologyι n P ≫ g) : f = g :=
  colimit.hom_ext h

/-- Descend a compatible family of maps `H^n(P.U, P.V; ℚ) ⟶ N` to `ℋ^n(X; A, B) ⟶ N`. -/
def nbhdCohomologyDesc {X : TopCat.{0}} {A B : Set X} {n : ℕ} {N : ModuleCat.{0} ℚ}
    (f : ∀ P : OpenNhdPair X A B,
      (TopPair.ofInclusion P.V_subset_U).singularCohomology ratMod ℚ ratMod n ⟶ N)
    (hf : ∀ (P Q : OpenNhdPair X A B) (h : P ≤ Q),
      TopPair.singularCohomologyMap (OpenNhdPair.inclMap h) n ≫ f Q = f P) :
    nbhdCohomology X A B n ⟶ N :=
  colimit.desc (nbhdCohomologyDiagram X A B n)
    ⟨N, ⟨f, fun P Q h ↦ (hf P Q h.le).trans (Category.comp_id (f P)).symm⟩⟩

/-- Evaluation of `nbhdCohomologyDesc` on `nbhdCohomologyι n P`. -/
@[reassoc (attr := simp)]
lemma nbhdCohomologyι_desc {X : TopCat.{0}} {A B : Set X} {n : ℕ} {N : ModuleCat.{0} ℚ}
    (f : ∀ P : OpenNhdPair X A B,
      (TopPair.ofInclusion P.V_subset_U).singularCohomology ratMod ℚ ratMod n ⟶ N)
    (hf : ∀ (P Q : OpenNhdPair X A B) (h : P ≤ Q),
      TopPair.singularCohomologyMap (OpenNhdPair.inclMap h) n ≫ f Q = f P)
    (P : OpenNhdPair X A B) :
    nbhdCohomologyι n P ≫ nbhdCohomologyDesc f hf = f P :=
  colimit.ι_desc _ P

/-- Every class in `ℋ^n(X; A, B)` comes from `H^n(P.U, P.V; ℚ)` for some `P ≥ P₀`. -/
lemma exists_nbhdCohomologyι_eq {X : TopCat.{0}} {A B : Set X} {n : ℕ}
    (x : nbhdCohomology X A B n) (P₀ : OpenNhdPair X A B) :
    ∃ (P : OpenNhdPair X A B) (_ : P₀ ≤ P)
      (y : (TopPair.ofInclusion P.V_subset_U).singularCohomology ratMod ℚ ratMod n),
        nbhdCohomologyι n P y = x := by
  obtain ⟨P, h, y, hy⟩ := Concrete.exists_hom_ι_eq_of_isColimit _ (colimit.isColimit _) x P₀
  exact ⟨P, h.le, y, by rw [nbhdCohomologyι_def]; exact hy⟩

/-- A class in `H^n(P.U, P.V; ℚ)` vanishes in `ℋ^n(X; A, B)` iff it vanishes on some `Q ≥ P`. -/
lemma nbhdCohomologyι_eq_zero_iff {X : TopCat.{0}} {A B : Set X} {n : ℕ}
    {P : OpenNhdPair X A B}
    (y : (TopPair.ofInclusion P.V_subset_U).singularCohomology ratMod ℚ ratMod n) :
    nbhdCohomologyι n P y = 0 ↔ ∃ (Q : OpenNhdPair X A B) (h : P ≤ Q),
      TopPair.singularCohomologyMap (OpenNhdPair.inclMap h) n y = 0 := by
  constructor
  · intro hy
    rw [nbhdCohomologyι_def] at hy
    obtain ⟨Q, i, hQ⟩ := Concrete.colimit_rep_eq_zero ℚ (nbhdCohomologyDiagram X A B n) P y hy
    exact ⟨Q, i.le, hQ⟩
  · rintro ⟨Q, h, hQ⟩
    rw [← singularCohomologyMap_comp_nbhdCohomologyι_apply n h, hQ, map_zero]

/-- Pullback `f^* : ℋ^n(Y; A', B') ⟶ ℋ^n(X; A, B)` along a continuous map `f : X ⟶ Y` carrying
`A` into `A'` and `B` into `B'`. -/
def nbhdCohomologyMap {X Y : TopCat.{0}} {A B : Set X} {A' B' : Set Y}
    (f : X ⟶ Y) (hfA : Set.MapsTo f A A') (hfB : Set.MapsTo f B B') (n : ℕ) :
    nbhdCohomology Y A' B' n ⟶ nbhdCohomology X A B n :=
  nbhdCohomologyDesc
    (fun Q ↦ TopPair.singularCohomologyMap (Q.comapPair f hfA hfB) n ≫
      nbhdCohomologyι n (Q.comap f hfA hfB))
    (fun Q R h ↦ by
      rw [← TopPair.singularCohomologyMap_comp_assoc]
      have hcomm : R.comapPair f hfA hfB ≫ OpenNhdPair.inclMap h =
          OpenNhdPair.inclMap (OpenNhdPair.comap_mono f hfA hfB h) ≫ Q.comapPair f hfA hfB :=
        topPair_ofInclusion_hom_ext fun _ ↦ by
          simp only [topPair_ofInclusion_fst_comp_val, OpenNhdPair.inclMap_fst_apply,
            OpenNhdPair.comapPair_fst_apply]
      rw [hcomm, TopPair.singularCohomologyMap_comp_assoc,
        singularCohomologyMap_comp_nbhdCohomologyι])

/-- Evaluation of `nbhdCohomologyMap` on `nbhdCohomologyι n Q`. -/
@[reassoc (attr := simp)]
lemma nbhdCohomologyι_map {X Y : TopCat.{0}} {A B : Set X} {A' B' : Set Y}
    (f : X ⟶ Y) (hfA : Set.MapsTo f A A') (hfB : Set.MapsTo f B B') (n : ℕ)
    (Q : OpenNhdPair Y A' B') :
    nbhdCohomologyι n Q ≫ nbhdCohomologyMap f hfA hfB n =
      TopPair.singularCohomologyMap (Q.comapPair f hfA hfB) n ≫
        nbhdCohomologyι n (Q.comap f hfA hfB) :=
  nbhdCohomologyι_desc _ _ Q

/-- Congruence of `nbhdCohomologyMap` for equal continuous maps. -/
lemma nbhdCohomologyMap_congr {X Y : TopCat.{0}} {A B : Set X} {A' B' : Set Y}
    {f g : X ⟶ Y} (hfg : f = g)
    (hfA : Set.MapsTo f A A') (hfB : Set.MapsTo f B B')
    (hgA : Set.MapsTo g A A') (hgB : Set.MapsTo g B B') (n : ℕ) :
    nbhdCohomologyMap f hfA hfB n = nbhdCohomologyMap g hgA hgB n := by
  subst hfg; rfl

/-- Functorial identity law for `nbhdCohomologyMap`. -/
@[simp]
lemma nbhdCohomologyMap_id (X : TopCat.{0}) (A B : Set X) (n : ℕ)
    (hA : Set.MapsTo (𝟙 X) A A := fun _ hx ↦ hx) (hB : Set.MapsTo (𝟙 X) B B := fun _ hx ↦ hx) :
    nbhdCohomologyMap (𝟙 X) hA hB n = 𝟙 _ := by
  refine nbhdCohomology_hom_ext fun Q ↦ ?_
  rw [nbhdCohomologyι_map, Category.comp_id]
  have hle : Q ≤ Q.comap (𝟙 X) hA hB := ⟨fun _ hx ↦ hx, fun _ hx ↦ hx⟩
  have hid : Q.comapPair (𝟙 X) hA hB = OpenNhdPair.inclMap hle :=
    topPair_ofInclusion_hom_ext fun _ ↦ by
      rw [OpenNhdPair.comapPair_fst_apply, OpenNhdPair.inclMap_fst_apply]; rfl
  rw [hid, singularCohomologyMap_comp_nbhdCohomologyι]

/-- Contravariant functorial composition law for `nbhdCohomologyMap`. -/
@[reassoc]
lemma nbhdCohomologyMap_comp {X Y Z : TopCat.{0}} {A B : Set X} {A' B' : Set Y} {A'' B'' : Set Z}
    (f : X ⟶ Y) (g : Y ⟶ Z) (hfA : Set.MapsTo f A A') (hfB : Set.MapsTo f B B')
    (hgA : Set.MapsTo g A' A'') (hgB : Set.MapsTo g B' B'') (n : ℕ) :
    nbhdCohomologyMap g hgA hgB n ≫ nbhdCohomologyMap f hfA hfB n =
      nbhdCohomologyMap (f ≫ g) (hgA.comp hfA) (hgB.comp hfB) n := by
  refine nbhdCohomology_hom_ext fun Q ↦ ?_
  rw [nbhdCohomologyι_map_assoc, nbhdCohomologyι_map, nbhdCohomologyι_map,
    ← TopPair.singularCohomologyMap_comp_assoc]
  have hle : Q.comap (f ≫ g) (hgA.comp hfA) (hgB.comp hfB) ≤
      (Q.comap g hgA hgB).comap f hfA hfB := ⟨fun _ hx ↦ hx, fun _ hx ↦ hx⟩
  have hcomp : (Q.comap g hgA hgB).comapPair f hfA hfB ≫ Q.comapPair g hgA hgB =
      OpenNhdPair.inclMap hle ≫ Q.comapPair (f ≫ g) (hgA.comp hfA) (hgB.comp hfB) :=
    topPair_ofInclusion_hom_ext fun _ ↦ by
      simp only [topPair_ofInclusion_fst_comp_val, OpenNhdPair.comapPair_fst_apply,
        OpenNhdPair.inclMap_fst_apply]; rfl
  rw [hcomp, TopPair.singularCohomologyMap_comp_assoc,
    singularCohomologyMap_comp_nbhdCohomologyι]

/-- Restriction map `ℋ^n(X; A', B') ⟶ ℋ^n(X; A, B)` for `A ⊆ A'` and `B ⊆ B'`. -/
def nbhdCohomologyRes {X : TopCat.{0}} {A B A' B' : Set X}
    (hA : A ⊆ A') (hB : B ⊆ B') (n : ℕ) :
    nbhdCohomology X A' B' n ⟶ nbhdCohomology X A B n :=
  nbhdCohomologyMap (𝟙 X) (show Set.MapsTo (𝟙 X) A A' from fun _ hx ↦ hA hx)
    (show Set.MapsTo (𝟙 X) B B' from fun _ hx ↦ hB hx) n

/-- Composition of two restriction maps `nbhdCohomologyRes`. -/
@[reassoc (attr := simp)]
lemma nbhdCohomologyRes_comp {X : TopCat.{0}} {A B A' B' A'' B'' : Set X}
    (hA' : A' ⊆ A'') (hB' : B' ⊆ B'') (hA : A ⊆ A') (hB : B ⊆ B') (n : ℕ) :
    nbhdCohomologyRes hA' hB' n ≫ nbhdCohomologyRes hA hB n =
      nbhdCohomologyRes (hA.trans hA') (hB.trans hB') n :=
  (nbhdCohomologyMap_comp (𝟙 X) (𝟙 X) _ _ _ _ n).trans
    (nbhdCohomologyMap_congr (Category.id_comp _) _ _ _ _ n)

/-- Postcomposing `nbhdCohomologyMap` with a restriction on the source space. -/
@[reassoc]
lemma nbhdCohomologyMap_comp_res {X Y : TopCat.{0}} {A B A₁ B₁ : Set X} {A' B' : Set Y}
    (f : X ⟶ Y) (hfA : Set.MapsTo f A₁ A') (hfB : Set.MapsTo f B₁ B')
    (hA : A ⊆ A₁) (hB : B ⊆ B₁) (n : ℕ) :
    nbhdCohomologyMap f hfA hfB n ≫ nbhdCohomologyRes hA hB n =
      nbhdCohomologyMap f (hfA.mono_left hA) (hfB.mono_left hB) n :=
  (nbhdCohomologyMap_comp (𝟙 X) f _ _ hfA hfB n).trans
    (nbhdCohomologyMap_congr (Category.id_comp f) _ _ _ _ n)

/-- Precomposing `nbhdCohomologyMap` with a restriction on the target space. -/
@[reassoc]
lemma nbhdCohomologyRes_comp_map {X Y : TopCat.{0}} {A B : Set X} {A' B' A₁' B₁' : Set Y}
    (hA' : A' ⊆ A₁') (hB' : B' ⊆ B₁')
    (f : X ⟶ Y) (hfA : Set.MapsTo f A A') (hfB : Set.MapsTo f B B') (n : ℕ) :
    nbhdCohomologyRes hA' hB' n ≫ nbhdCohomologyMap f hfA hfB n =
      nbhdCohomologyMap f (hfA.mono_right hA') (hfB.mono_right hB') n :=
  (nbhdCohomologyMap_comp f (𝟙 Y) hfA hfB _ _ n).trans
    (nbhdCohomologyMap_congr (Category.comp_id f) _ _ _ _ n)

/-- Restriction along reflexive inclusions is the identity. -/
@[simp]
lemma nbhdCohomologyRes_self {X : TopCat.{0}} (A B : Set X) (n : ℕ) :
    nbhdCohomologyRes (X := X) (Set.Subset.rfl : A ⊆ A) (Set.Subset.rfl : B ⊆ B) n = 𝟙 _ :=
  nbhdCohomologyMap_id X A B n

/-- Evaluating `nbhdCohomologyRes` on an open neighborhood pair `Q` of `(A', B')` viewed as an
open neighborhood pair of `(A, B)`. -/
@[reassoc (attr := simp)]
lemma nbhdCohomologyι_res {X : TopCat.{0}} {A B A' B' : Set X}
    (hA : A ⊆ A') (hB : B ⊆ B') (n : ℕ) (Q : OpenNhdPair X A' B') :
    nbhdCohomologyι n Q ≫ nbhdCohomologyRes hA hB n =
      nbhdCohomologyι n
        ⟨Q.U, Q.V, Q.isOpen_U, Q.isOpen_V, hA.trans Q.subset_U, hB.trans Q.subset_V,
          Q.V_subset_U⟩ := by
  rw [nbhdCohomologyRes, nbhdCohomologyι_map]
  let Q' : OpenNhdPair X A B :=
    ⟨Q.U, Q.V, Q.isOpen_U, Q.isOpen_V, hA.trans Q.subset_U, hB.trans Q.subset_V, Q.V_subset_U⟩
  have hle : Q' ≤ Q.comap (𝟙 X) (show Set.MapsTo (𝟙 X) A A' from fun _ hx ↦ hA hx)
      (show Set.MapsTo (𝟙 X) B B' from fun _ hx ↦ hB hx) :=
    ⟨fun _ hx ↦ hx, fun _ hx ↦ hx⟩
  have hEq : Q.comapPair (𝟙 X) (show Set.MapsTo (𝟙 X) A A' from fun _ hx ↦ hA hx)
      (show Set.MapsTo (𝟙 X) B B' from fun _ hx ↦ hB hx) = OpenNhdPair.inclMap hle :=
    topPair_ofInclusion_hom_ext fun _ ↦ by
      rw [OpenNhdPair.comapPair_fst_apply, OpenNhdPair.inclMap_fst_apply]; rfl
  rw [hEq, singularCohomologyMap_comp_nbhdCohomologyι]

/-- If `A` and `B` are open with `B ⊆ A`, `(A, B)` is terminal in `OpenNhdPair X A B`, so
`H^n(A, B; ℚ) ≅ ℋ^n(X; A, B)`. -/
def nbhdCohomologyIsoOfIsOpen {X : TopCat.{0}} {A B : Set X}
    (hA : IsOpen A) (hB : IsOpen B) (hBA : B ⊆ A) (n : ℕ) :
    (TopPair.ofInclusion hBA).singularCohomology ratMod ℚ ratMod n ≅
      nbhdCohomology X A B n :=
  let topP : OpenNhdPair X A B := ⟨A, B, hA, hB, Set.Subset.rfl, Set.Subset.rfl, hBA⟩
  have hterm : IsTerminal topP :=
    IsTerminal.ofUniqueHom (fun P ↦ homOfLE ⟨P.subset_U, P.subset_V⟩) fun _ _ ↦ rfl
  have : IsIso (nbhdCohomologyι n topP) := isIso_ι_of_isTerminal hterm _
  asIso (nbhdCohomologyι n topP)

/-- Forward morphism of `nbhdCohomologyIsoOfIsOpen` is `nbhdCohomologyι` at `(A, B)`. -/
@[simp]
lemma nbhdCohomologyIsoOfIsOpen_hom {X : TopCat.{0}} {A B : Set X}
    (hA : IsOpen A) (hB : IsOpen B) (hBA : B ⊆ A) (n : ℕ) :
    (nbhdCohomologyIsoOfIsOpen hA hB hBA n).hom =
      nbhdCohomologyι n ⟨A, B, hA, hB, Set.Subset.rfl, Set.Subset.rfl, hBA⟩ := by rfl

/-- For `A = B`, `ℋ^n(X; A, A)` is zero. -/
theorem isZero_nbhdCohomology_self (X : TopCat.{0}) (A : Set X) (n : ℕ) :
    IsZero (nbhdCohomology X A A n) := by
  rw [IsZero.iff_id_eq_zero]
  refine nbhdCohomology_hom_ext fun P ↦ ?_
  rw [Category.comp_id, comp_zero]
  let Q : OpenNhdPair X A A :=
    ⟨P.V, P.V, P.isOpen_V, P.isOpen_V, P.subset_V, P.subset_V, Set.Subset.rfl⟩
  have hPQ : P ≤ Q := ⟨P.V_subset_U, Set.Subset.rfl⟩
  rw [← singularCohomologyMap_comp_nbhdCohomologyι n hPQ]
  have h0 : IsZero ((TopPair.ofInclusion Q.V_subset_U).singularCohomology ratMod ℚ ratMod n) := by
    have heq : TopPair.ofInclusion Q.V_subset_U ≅ TopPair.ofSubset (X := TopCat.of ↥Q.U) Set.univ :=
      { hom := TopPair.ofHom (𝟙 _) (TopCat.ofHom ⟨fun x ↦ ⟨x, trivial⟩, by fun_prop⟩)
        inv := TopPair.ofHom (𝟙 _) (TopCat.ofHom ⟨fun x ↦ x.val, by fun_prop⟩)
        hom_inv_id := by ext : 2 <;> rfl
        inv_hom_id := by ext : 2 <;> rfl }
    have hiso : (TopPair.ofInclusion Q.V_subset_U).singularCohomology ratMod ℚ ratMod n ≅
        (TopPair.ofSubset (X := TopCat.of ↥Q.U) Set.univ).singularCohomology ratMod ℚ ratMod n :=
      (TopPair.singularCohomologyFunctor ratMod ℚ ratMod n).mapIso heq.symm.op
    have hZ : IsZero ((TopPair.ofSubset (X := TopCat.of ↥Q.U) Set.univ).singularCohomology
        ratMod ℚ ratMod n) := by
      have h0π : (TopPair.ofSubset (X := TopCat.of ↥Q.U) Set.univ).singularCohomologyπ
          ratMod ℚ ratMod n = 0 :=
        TopPair.singularCohomologyπ_ofSubset_univ (TopCat.of ↥Q.U) n
      have hmono : Mono ((TopPair.ofSubset (X := TopCat.of ↥Q.U) Set.univ).singularCohomologyπ
          ratMod ℚ ratMod n) := by
        cases n with
        | zero => infer_instance
        | succ m =>
          have : IsIso (TopPair.ofSubset (X := TopCat.of ↥Q.U) Set.univ).map :=
            ⟨TopCat.ofHom ⟨fun x ↦ ⟨x, trivial⟩, by fun_prop⟩, by ext x; rfl, by ext x; rfl⟩
          have : IsIso (TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
              (TopPair.ofSubset (X := TopCat.of ↥Q.U) Set.univ).map m) :=
            (TauCeti.singularCohomologyFunctor ratMod ℚ ratMod m).map_isIso
              (TopPair.ofSubset (X := TopCat.of ↥Q.U) Set.univ).map.op
          have hδ0 : (TopPair.ofSubset (X := TopCat.of ↥Q.U) Set.univ).singularCohomologyδ
              ratMod ℚ ratMod m (m + 1) = 0 :=
            (cancel_epi (TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
              (TopPair.ofSubset (X := TopCat.of ↥Q.U) Set.univ).map m)).1
              (by
                rw [TopPair.singularCohomologyMap_comp_singularCohomologyδ
                  (R := ratMod) (k := ℚ) (M := ratMod) (n := m) (m := m + 1) (h := rfl),
                  comp_zero])
          exact ((TopPair.ofSubset (X := TopCat.of ↥Q.U) Set.univ).singularCohomology_exact_relative
            ratMod ℚ ratMod m (m + 1)).mono_g hδ0
      rw [IsZero.iff_id_eq_zero]
      exact (cancel_mono ((TopPair.ofSubset (X := TopCat.of ↥Q.U) Set.univ).singularCohomologyπ
        ratMod ℚ ratMod n)).1 (by rw [Category.id_comp, zero_comp, h0π])
    exact hZ.of_iso hiso
  rw [h0.eq_of_tgt (TopPair.singularCohomologyMap (OpenNhdPair.inclMap hPQ) n) 0, zero_comp]

/-- An open embedding `j : X ⟶ Y` induces an isomorphism `ℋ^n(Y; j '' A, j '' B) ≅ ℋ^n(X; A, B)`. -/
theorem isIso_nbhdCohomologyMap_of_isOpenEmbedding {X Y : TopCat.{0}} {A B : Set X}
    (j : X ⟶ Y) (hj : Topology.IsOpenEmbedding j) (n : ℕ) :
    IsIso (nbhdCohomologyMap j (Set.mapsTo_image j A) (Set.mapsTo_image j B) n) := by
  let imgPair (P : OpenNhdPair X A B) : OpenNhdPair Y (j '' A) (j '' B) :=
    ⟨j '' P.U, j '' P.V, hj.isOpenMap _ P.isOpen_U, hj.isOpenMap _ P.isOpen_V,
      Set.image_mono P.subset_U, Set.image_mono P.subset_V, Set.image_mono P.V_subset_U⟩
  let pairMap (P : OpenNhdPair X A B) :
      TopPair.ofInclusion P.V_subset_U ⟶ TopPair.ofInclusion (imgPair P).V_subset_U :=
    TopPair.ofInclusionMap P.V_subset_U (imgPair P).V_subset_U
      ⟨fun x ↦ ⟨j x.val, Set.mem_image_of_mem j x.property⟩, by fun_prop⟩
      fun x hx ↦ Set.mem_image_of_mem j hx
  have hpairMap_fst : ∀ (P : OpenNhdPair X A B) (x : (TopPair.ofInclusion P.V_subset_U).fst),
      (TopPair.Hom.fst (pairMap P) x).val = j x.val := fun P x ↦
    congrArg Subtype.val (TopPair.ofInclusionMap_fst_apply _ _ x)
  have hpairMap_snd : ∀ (P : OpenNhdPair X A B) (x : ↥P.V),
      (TopPair.Hom.snd (pairMap P) x).val = j x.val := fun P x ↦
    TopPair.ofInclusionMap_snd_apply _ _ x
  let pairIso (P : OpenNhdPair X A B) :
      TopPair.ofInclusion P.V_subset_U ≅ TopPair.ofInclusion (imgPair P).V_subset_U := by
    have hU : IsIso (TopPair.Hom.fst (pairMap P)) := by
      have hbij : Function.Bijective (TopPair.Hom.fst (pairMap P)) :=
        ⟨fun x y h ↦ Subtype.ext (hj.injective
            (by rw [← hpairMap_fst P x, ← hpairMap_fst P y, h])),
         fun ⟨_, x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext ((hpairMap_fst P ⟨x, hx⟩).trans hy)⟩⟩
      have hemb : Topology.IsEmbedding (TopPair.Hom.fst (pairMap P)) := by
        have hcomp : Topology.IsEmbedding
            ((Subtype.val : ↥(imgPair P).U → Y) ∘ TopPair.Hom.fst (pairMap P)) := by
          rw [show ((Subtype.val : ↥(imgPair P).U → Y) ∘ TopPair.Hom.fst (pairMap P)) =
              (j : X → Y) ∘ (Subtype.val : ↥P.U → X) from funext (hpairMap_fst P)]
          exact hj.isEmbedding.comp Topology.IsEmbedding.subtypeVal
        exact Topology.IsEmbedding.subtypeVal.of_comp_iff.1 hcomp
      let e : (TopPair.ofInclusion P.V_subset_U).fst ≃ₜ
          (TopPair.ofInclusion (imgPair P).V_subset_U).fst :=
        Equiv.toHomeomorphOfIsInducing (Equiv.ofBijective _ hbij) hemb.isInducing
      have he_eq : (TopCat.isoOfHomeo e).hom = TopPair.Hom.fst (pairMap P) := by ext x; rfl
      rw [← he_eq]; exact (TopCat.isoOfHomeo e).isIso_hom
    have hV : Function.Surjective (TopPair.Hom.snd (pairMap P)) :=
      fun ⟨_, x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext ((hpairMap_snd P ⟨x, hx⟩).trans hy)⟩
    have : IsIso (pairMap P) := TopPair.isIso_of_isIso_fst_of_surjective_snd (pairMap P) hV
    exact asIso (pairMap P)
  have hpairIso_hom : ∀ P : OpenNhdPair X A B, (pairIso P).hom = pairMap P := fun _ ↦ rfl
  let invMap : nbhdCohomology X A B n ⟶ nbhdCohomology Y (j '' A) (j '' B) n :=
    nbhdCohomologyDesc
      (fun P ↦ TopPair.singularCohomologyMap (pairIso P).inv n ≫ nbhdCohomologyι n (imgPair P))
      (fun P Q h ↦ by
        have hle : imgPair P ≤ imgPair Q := ⟨Set.image_mono h.1, Set.image_mono h.2⟩
        have hsq : (pairIso Q).hom ≫ OpenNhdPair.inclMap hle =
            OpenNhdPair.inclMap h ≫ (pairIso P).hom :=
          topPair_ofInclusion_hom_ext fun x ↦ by
            simp only [topPair_ofInclusion_fst_comp_val, OpenNhdPair.inclMap_fst_apply,
              hpairIso_hom, hpairMap_fst]
        have hsq' : OpenNhdPair.inclMap hle ≫ (pairIso P).inv =
            (pairIso Q).inv ≫ OpenNhdPair.inclMap h := by
          rw [Iso.comp_inv_eq, Category.assoc, ← hsq, Iso.inv_hom_id_assoc]
        rw [← TopPair.singularCohomologyMap_comp_assoc, ← hsq',
          TopPair.singularCohomologyMap_comp_assoc, singularCohomologyMap_comp_nbhdCohomologyι])
  refine ⟨invMap, ?_, ?_⟩
  · refine nbhdCohomology_hom_ext fun Q ↦ ?_
    rw [nbhdCohomologyι_map_assoc, nbhdCohomologyι_desc]
    set P := Q.comap j (Set.mapsTo_image j A) (Set.mapsTo_image j B)
    have hle : Q ≤ imgPair P := ⟨Set.image_preimage_subset j Q.U, Set.image_preimage_subset j Q.V⟩
    have hfac : (pairIso P).hom ≫ OpenNhdPair.inclMap hle =
        Q.comapPair j (Set.mapsTo_image j A) (Set.mapsTo_image j B) :=
      topPair_ofInclusion_hom_ext fun x ↦ by
        simp only [topPair_ofInclusion_fst_comp_val, OpenNhdPair.inclMap_fst_apply,
          OpenNhdPair.comapPair_fst_apply, hpairIso_hom, hpairMap_fst]
    change TopPair.singularCohomologyMap (Q.comapPair _ _ _) n ≫
      TopPair.singularCohomologyMap (pairIso P).inv n ≫ nbhdCohomologyι n (imgPair P) = _
    rw [← hfac, TopPair.singularCohomologyMap_comp_assoc,
      ← TopPair.singularCohomologyMap_comp_assoc (f := (pairIso P).inv) (g := (pairIso P).hom),
      Iso.inv_hom_id, TopPair.singularCohomologyMap_id, Category.id_comp,
      singularCohomologyMap_comp_nbhdCohomologyι, Category.comp_id]
  · refine nbhdCohomology_hom_ext fun P ↦ ?_
    rw [nbhdCohomologyι_desc_assoc, Category.assoc, nbhdCohomologyι_map]
    have hle' : P ≤ (imgPair P).comap j (Set.mapsTo_image j A) (Set.mapsTo_image j B) :=
      ⟨fun _ ⟨_, hx, hEq⟩ ↦ hj.injective hEq ▸ hx, fun _ ⟨_, hx, hEq⟩ ↦ hj.injective hEq ▸ hx⟩
    have hfac : (imgPair P).comapPair j (Set.mapsTo_image j A) (Set.mapsTo_image j B) ≫
        (pairIso P).inv = OpenNhdPair.inclMap hle' := by
      rw [Iso.comp_inv_eq]
      exact topPair_ofInclusion_hom_ext fun x ↦ by
        simp only [topPair_ofInclusion_fst_comp_val, OpenNhdPair.comapPair_fst_apply,
          OpenNhdPair.inclMap_fst_apply, hpairIso_hom, hpairMap_fst]
    rw [← TopPair.singularCohomologyMap_comp_assoc, hfac,
      singularCohomologyMap_comp_nbhdCohomologyι, Category.comp_id]

/-- **Compact homotopy invariance of neighborhood cohomology**: if `A` and `B` are compact and
`H : f ~ g` keeps `A` in `A'` and `B` in `B'` at every time `t ∈ [0, 1]`, then `f^* = g^*`. -/
theorem nbhdCohomologyMap_eq_of_homotopy {X Y : TopCat.{0}} {A B : Set X} {A' B' : Set Y}
    (hA : IsCompact A) (hB : IsCompact B)
    {f g : X ⟶ Y} (H : f.hom.Homotopy g.hom)
    (hHA : ∀ t : unitInterval, Set.MapsTo (fun x ↦ H (t, x)) A A')
    (hHB : ∀ t : unitInterval, Set.MapsTo (fun x ↦ H (t, x)) B B') (n : ℕ) :
    nbhdCohomologyMap (A := A) (B := B) (A' := A') (B' := B') f
        (fun x hx ↦ H.apply_zero x ▸ show H (0, x) ∈ A' from hHA 0 hx)
        (fun x hx ↦ H.apply_zero x ▸ show H (0, x) ∈ B' from hHB 0 hx) n =
      nbhdCohomologyMap (A := A) (B := B) (A' := A') (B' := B') g
        (fun x hx ↦ H.apply_one x ▸ show H (1, x) ∈ A' from hHA 1 hx)
        (fun x hx ↦ H.apply_one x ▸ show H (1, x) ∈ B' from hHB 1 hx) n := by
  have hfA : Set.MapsTo f A A' := fun x hx ↦ H.apply_zero x ▸ show H (0, x) ∈ A' from hHA 0 hx
  have hfB : Set.MapsTo f B B' := fun x hx ↦ H.apply_zero x ▸ show H (0, x) ∈ B' from hHB 0 hx
  have hgA : Set.MapsTo g A A' := fun x hx ↦ H.apply_one x ▸ show H (1, x) ∈ A' from hHA 1 hx
  have hgB : Set.MapsTo g B B' := fun x hx ↦ H.apply_one x ▸ show H (1, x) ∈ B' from hHB 1 hx
  refine nbhdCohomology_hom_ext fun Q ↦ ?_
  change nbhdCohomologyι n Q ≫ nbhdCohomologyMap f hfA hfB n =
    nbhdCohomologyι n Q ≫ nbhdCohomologyMap g hgA hgB n
  rw [nbhdCohomologyι_map, nbhdCohomologyι_map]
  obtain ⟨_, U₀, _, hU₀_open, hI₀, hAU₀, hHU₀⟩ :=
    generalized_tube_lemma isCompact_univ hA (Q.isOpen_U.preimage H.continuous)
      (fun ⟨t, x⟩ ⟨_, hx⟩ ↦ Q.subset_U (hHA t hx))
  obtain ⟨_, V₀, _, hV₀_open, hI₁, hBV₀, hHV₀⟩ :=
    generalized_tube_lemma isCompact_univ hB (Q.isOpen_V.preimage H.continuous)
      (fun ⟨t, x⟩ ⟨_, hx⟩ ↦ Q.subset_V (hHB t hx))
  have hH_UV : ∀ (t : unitInterval) (x : X), x ∈ U₀ ∪ V₀ → H (t, x) ∈ Q.U := by
    rintro t x (hx | hx)
    · exact hHU₀ ⟨hI₀ trivial, hx⟩
    · exact Q.V_subset_U (hHV₀ ⟨hI₁ trivial, hx⟩)
  have hH_V : ∀ (t : unitInterval) (x : X), x ∈ V₀ → H (t, x) ∈ Q.V :=
    fun t x hx ↦ hHV₀ ⟨hI₁ trivial, hx⟩
  let P : OpenNhdPair X A B := ⟨U₀ ∪ V₀, V₀, hU₀_open.union hV₀_open, hV₀_open,
    hAU₀.trans Set.subset_union_left, hBV₀, Set.subset_union_right⟩
  have hf_le : Q.comap f hfA hfB ≤ P :=
    ⟨fun x hx ↦ show f x ∈ Q.U from H.apply_zero x ▸ hH_UV 0 x hx,
     fun x hx ↦ show f x ∈ Q.V from H.apply_zero x ▸ hH_V 0 x hx⟩
  have hg_le : Q.comap g hgA hgB ≤ P :=
    ⟨fun x hx ↦ show g x ∈ Q.U from H.apply_one x ▸ hH_UV 1 x hx,
     fun x hx ↦ show g x ∈ Q.V from H.apply_one x ▸ hH_V 1 x hx⟩
  rw [← singularCohomologyMap_comp_nbhdCohomologyι n hf_le,
    ← singularCohomologyMap_comp_nbhdCohomologyι n hg_le,
    ← TopPair.singularCohomologyMap_comp_assoc, ← TopPair.singularCohomologyMap_comp_assoc]
  congr 1
  let fP : C(↥P.U, ↥Q.U) := ⟨fun x ↦ ⟨f x.val, hf_le.1 x.property⟩, by fun_prop⟩
  let gP : C(↥P.U, ↥Q.U) := ⟨fun x ↦ ⟨g x.val, hg_le.1 x.property⟩, by fun_prop⟩
  let HP : fP.Homotopy gP :=
    { toFun := fun p ↦ ⟨H (p.1, p.2.val), hH_UV p.1 p.2.val p.2.property⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun x ↦ Subtype.ext (H.apply_zero x.val)
      map_one_left := fun x ↦ Subtype.ext (H.apply_one x.val) }
  have hHpair : TopPair.Homotopy
      (OpenNhdPair.inclMap hf_le ≫ Q.comapPair f hfA hfB)
      (OpenNhdPair.inclMap hg_le ≫ Q.comapPair g hgA hgB) := by
    have h1 : TopPair.ofInclusionMap P.V_subset_U Q.V_subset_U fP
        (fun x hx ↦ HP.apply_zero x ▸ hH_V 0 x.val hx) =
        OpenNhdPair.inclMap hf_le ≫ Q.comapPair f hfA hfB :=
      topPair_ofInclusion_hom_ext fun _ ↦ by
        simp only [topPair_ofInclusion_fst_comp_val, ofInclusionMap_fst_val,
          OpenNhdPair.comapPair_fst_apply, OpenNhdPair.inclMap_fst_apply]; rfl
    have h2 : TopPair.ofInclusionMap P.V_subset_U Q.V_subset_U gP
        (fun x hx ↦ HP.apply_one x ▸ hH_V 1 x.val hx) =
        OpenNhdPair.inclMap hg_le ≫ Q.comapPair g hgA hgB :=
      topPair_ofInclusion_hom_ext fun _ ↦ by
        simp only [topPair_ofInclusion_fst_comp_val, ofInclusionMap_fst_val,
          OpenNhdPair.comapPair_fst_apply, OpenNhdPair.inclMap_fst_apply]; rfl
    rw [← h1, ← h2]
    exact TopPair.ofInclusionHomotopy HP fun t x hx ↦ hH_V t x.val hx
  exact hHpair.congr_singularCohomologyMap ratMod ℚ ratMod n

/-- If `X` is a retract of `Y` via `i : X ⟶ Y` and `r : Y ⟶ X` (`i ≫ r = 𝟙 X`), then vanishing of
`ℋ^n(Y; i '' A, i '' B)` implies vanishing of `ℋ^n(X; A, B)`. -/
theorem isZero_nbhdCohomology_of_retract {X Y : TopCat.{0}} {A B : Set X}
    (i : X ⟶ Y) (r : Y ⟶ X) (hir : i ≫ r = 𝟙 X) (n : ℕ)
    (hY : IsZero (nbhdCohomology Y (i '' A) (i '' B) n)) :
    IsZero (nbhdCohomology X A B n) := by
  have hrA : Set.MapsTo r (i '' A) A := by
    rintro _ ⟨a, ha, rfl⟩
    simpa [← ConcreteCategory.comp_apply, hir] using ha
  have hrB : Set.MapsTo r (i '' B) B := by
    rintro _ ⟨b, hb, rfl⟩
    simpa [← ConcreteCategory.comp_apply, hir] using hb
  have hcomp : nbhdCohomologyMap r hrA hrB n ≫
      nbhdCohomologyMap i (Set.mapsTo_image i A) (Set.mapsTo_image i B) n = 𝟙 _ := by
    rw [nbhdCohomologyMap_comp,
      nbhdCohomologyMap_congr hir _ _ (fun _ hx ↦ hx) (fun _ hx ↦ hx), nbhdCohomologyMap_id]
  rw [IsZero.iff_id_eq_zero, ← hcomp, hY.eq_of_src (nbhdCohomologyMap i _ _ n) 0, comp_zero]

/-! ### 3. Neighborhood long exact sequence of a triple -/

section NbhdTriple

variable {X : TopCat.{0}} {A B C : Set X}

/-- The connecting morphism `ℋ^n(X; B, C) ⟶ ℋ^m(X; A, B)` (`n + 1 = m`) of a triple `(A, B, C)`. -/
def nbhdTripleδ (n m : ℕ) (h : n + 1 = m := by lia) :
    nbhdCohomology X B C n ⟶ nbhdCohomology X A B m :=
  nbhdCohomologyDesc
    (fun P ↦ inclusionsTripleδ P.V_subset_U (Set.subset_univ P.U) n m h ≫
      nbhdCohomologyι m ⟨Set.univ, P.U, isOpen_univ, P.isOpen_U, Set.subset_univ _,
        P.subset_U, Set.subset_univ _⟩)
    (fun P Q hPQ ↦ by
      have hnat := inclusionsTripleδ_naturality_subset Q.V_subset_U (Set.subset_univ Q.U)
        P.V_subset_U (Set.subset_univ P.U) Set.Subset.rfl hPQ.1 hPQ.2 n m h
      have hle : (⟨Set.univ, P.U, isOpen_univ, P.isOpen_U, Set.subset_univ _, P.subset_U,
          Set.subset_univ _⟩ : OpenNhdPair X A B) ≤
          ⟨Set.univ, Q.U, isOpen_univ, Q.isOpen_U, Set.subset_univ _, Q.subset_U,
            Set.subset_univ _⟩ := ⟨Set.Subset.rfl, hPQ.1⟩
      have hinner : TopPair.ofInclusionMap Q.V_subset_U P.V_subset_U
          (ContinuousMap.inclusion hPQ.1) (fun _ hx ↦ by simpa using hPQ.2 hx) =
          OpenNhdPair.inclMap hPQ :=
        topPair_ofInclusion_hom_ext fun _ ↦ by
          rw [ofInclusionMap_fst_val, OpenNhdPair.inclMap_fst_apply]; rfl
      have houter : TopPair.ofInclusionMap (Set.subset_univ Q.U) (Set.subset_univ P.U)
          (ContinuousMap.inclusion Set.Subset.rfl) (fun _ hx ↦ by simpa using hPQ.1 hx) =
          OpenNhdPair.inclMap hle :=
        topPair_ofInclusion_hom_ext fun _ ↦ by
          rw [ofInclusionMap_fst_val, OpenNhdPair.inclMap_fst_apply]; rfl
      rw [hinner, houter] at hnat
      rw [← Category.assoc, ← hnat, Category.assoc, singularCohomologyMap_comp_nbhdCohomologyι])

/-- Evaluation of `nbhdTripleδ` on `nbhdCohomologyι n P`. -/
@[reassoc (attr := simp)]
lemma nbhdCohomologyι_tripleδ {n m : ℕ} {h : n + 1 = m} (P : OpenNhdPair X B C) :
    nbhdCohomologyι n P ≫ nbhdTripleδ (A := A) (B := B) (C := C) n m h =
      inclusionsTripleδ P.V_subset_U (Set.subset_univ P.U) n m h ≫
        nbhdCohomologyι m ⟨Set.univ, P.U, isOpen_univ, P.isOpen_U, Set.subset_univ _,
          P.subset_U, Set.subset_univ _⟩ :=
  nbhdCohomologyι_desc _ _ P

/-- Compatibility of `nbhdTripleδ` with `inclusionsTripleδ` on any open neighborhood triple
`W ⊆ V ⊆ U` of `C ⊆ B ⊆ A`. -/
lemma inclusionsTripleδ_comp_nbhdCohomologyι {U V W : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hW : IsOpen W)
    (hAU : A ⊆ U) (hBV : B ⊆ V) (hCW : C ⊆ W) (hWV : W ⊆ V) (hVU : V ⊆ U)
    (n m : ℕ) (h : n + 1 = m := by lia) :
    inclusionsTripleδ hWV hVU n m h ≫
        nbhdCohomologyι m ⟨U, V, hU, hV, hAU, hBV, hVU⟩ =
      nbhdCohomologyι n ⟨V, W, hV, hW, hBV, hCW, hWV⟩ ≫ nbhdTripleδ n m h := by
  rw [nbhdCohomologyι_tripleδ]
  have hnat := inclusionsTripleδ_naturality_subset hWV hVU hWV (Set.subset_univ V)
    (Set.subset_univ U) Set.Subset.rfl Set.Subset.rfl n m h
  have hinner : TopPair.ofInclusionMap hWV hWV
      (ContinuousMap.inclusion Set.Subset.rfl) (fun _ hx ↦ by simpa using hx) = 𝟙 _ :=
    topPair_ofInclusion_hom_ext fun _ ↦ by rw [ofInclusionMap_fst_val]; rfl
  have hle : (⟨Set.univ, V, isOpen_univ, hV, Set.subset_univ _, hBV, Set.subset_univ _⟩ :
      OpenNhdPair X A B) ≤ ⟨U, V, hU, hV, hAU, hBV, hVU⟩ :=
    ⟨Set.subset_univ _, Set.Subset.rfl⟩
  have houter : TopPair.ofInclusionMap hVU (Set.subset_univ V)
      (ContinuousMap.inclusion (Set.subset_univ U)) (fun _ hx ↦ by simpa using hx) =
      OpenNhdPair.inclMap hle :=
    topPair_ofInclusion_hom_ext fun _ ↦ by
      rw [ofInclusionMap_fst_val, OpenNhdPair.inclMap_fst_apply]; rfl
  rw [hinner, houter, TopPair.singularCohomologyMap_id, Category.id_comp] at hnat
  rw [← hnat, Category.assoc, singularCohomologyMap_comp_nbhdCohomologyι]

/-- Naturality of `nbhdTripleδ` under continuous maps preserving the triple. -/
@[reassoc]
lemma nbhdTripleδ_naturality {Y : TopCat.{0}} {A' B' C' : Set Y}
    (f : X ⟶ Y) (hfA : Set.MapsTo f A A') (hfB : Set.MapsTo f B B') (hfC : Set.MapsTo f C C')
    (n m : ℕ) (h : n + 1 = m := by lia) :
    nbhdTripleδ (A := A') (B := B') (C := C') n m h ≫ nbhdCohomologyMap f hfA hfB m =
      nbhdCohomologyMap f hfB hfC n ≫ nbhdTripleδ (A := A) (B := B) (C := C) n m h := by
  refine nbhdCohomology_hom_ext fun Q ↦ ?_
  rw [nbhdCohomologyι_tripleδ_assoc, nbhdCohomologyι_map,
    nbhdCohomologyι_map_assoc, nbhdCohomologyι_tripleδ]
  have hnat := inclusionsTripleδ_naturality (Q.comap f hfB hfC).V_subset_U
    (Set.subset_univ (Q.comap f hfB hfC).U) Q.V_subset_U (Set.subset_univ Q.U)
    f (Set.mapsTo_univ _ _) (fun _ hx ↦ by simpa [OpenNhdPair.comap_U] using hx)
    (fun _ hx ↦ by simpa [OpenNhdPair.comap_V] using hx) n m h
  set Q₁ : OpenNhdPair Y A' B' := ⟨Set.univ, Q.U, isOpen_univ, Q.isOpen_U, Set.subset_univ _,
    Q.subset_U, Set.subset_univ _⟩
  set Q₂ : OpenNhdPair X A B := ⟨Set.univ, (Q.comap f hfB hfC).U, isOpen_univ,
    (Q.comap f hfB hfC).isOpen_U, Set.subset_univ _, (Q.comap f hfB hfC).subset_U,
    Set.subset_univ _⟩
  have hle : Q₁.comap f hfA hfB ≤ Q₂ := ⟨fun _ _ ↦ trivial, fun _ hx ↦ hx⟩
  have hinner : TopPair.ofInclusionMap (Q.comap f hfB hfC).V_subset_U Q.V_subset_U
      ⟨(show Set.MapsTo f (Q.comap f hfB hfC).U Q.U from
          fun _ hx ↦ by simpa [OpenNhdPair.comap_U] using hx).restrict,
        f.hom.continuous.restrict _⟩
      (fun _ hx ↦ by change f _ ∈ Q.V; simpa [OpenNhdPair.comap_V] using hx) =
        Q.comapPair f hfB hfC :=
    topPair_ofInclusion_hom_ext fun _ ↦ by
      rw [ofInclusionMap_fst_val, OpenNhdPair.comapPair_fst_apply]; rfl
  have houter : TopPair.ofInclusionMap (Set.subset_univ (Q.comap f hfB hfC).U)
      (Set.subset_univ Q.U)
      ⟨(Set.mapsTo_univ f Set.univ).restrict, f.hom.continuous.restrict _⟩
      (fun _ hx ↦ by simpa [OpenNhdPair.comap_U] using hx) =
      OpenNhdPair.inclMap hle ≫ Q₁.comapPair f hfA hfB :=
    topPair_ofInclusion_hom_ext fun _ ↦ by
      simp only [topPair_ofInclusion_fst_comp_val, ofInclusionMap_fst_val,
        OpenNhdPair.comapPair_fst_apply, OpenNhdPair.inclMap_fst_apply]; rfl
  rw [hinner, houter, TopPair.singularCohomologyMap_comp] at hnat
  rw [← singularCohomologyMap_comp_nbhdCohomologyι m hle, ← Category.assoc, ← Category.assoc,
    Category.assoc (inclusionsTripleδ _ _ n m h), hnat, Category.assoc]

/-- The composite `ℋ^n(X; A, B) ⟶ ℋ^n(X; A, C) ⟶ ℋ^n(X; B, C)` vanishes. -/
@[reassoc]
lemma nbhdTriple_res_comp (hBA : B ⊆ A) (hCB : C ⊆ B) (n : ℕ) :
    nbhdCohomologyRes Set.Subset.rfl hCB n ≫ nbhdCohomologyRes hBA Set.Subset.rfl n = 0 := by
  refine nbhdCohomology_hom_ext fun P ↦ ?_
  rw [nbhdCohomologyι_res_assoc, nbhdCohomologyι_res, comp_zero]
  let Q : OpenNhdPair X B C := ⟨P.U, P.V, P.isOpen_U, P.isOpen_V, hBA.trans P.subset_U,
    hCB.trans P.subset_V, P.V_subset_U⟩
  let R : OpenNhdPair X B C := ⟨P.V, P.V, P.isOpen_V, P.isOpen_V, P.subset_V,
    hCB.trans P.subset_V, Set.Subset.rfl⟩
  have hQR : Q ≤ R := ⟨P.V_subset_U, Set.Subset.rfl⟩
  change nbhdCohomologyι n Q = 0
  rw [← singularCohomologyMap_comp_nbhdCohomologyι n hQR]
  have h0 : TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
      (OpenNhdPair.inclMap hQR) n = 0 := by
    have ht := inclusionsTriple_comp (show P.V ⊆ P.V from Set.Subset.rfl) P.V_subset_U n
    have h1 : TopPair.ofInclusionMap (Set.Subset.rfl.trans P.V_subset_U) P.V_subset_U
        (ContinuousMap.id _) (fun _ hx ↦ hx) = 𝟙 _ :=
      TopPair.ofInclusionMap_id
    have h2 : TopPair.ofInclusionMap (Set.Subset.rfl : P.V ⊆ P.V)
        (Set.Subset.rfl.trans P.V_subset_U) (ContinuousMap.inclusion P.V_subset_U)
        (fun _ _ ↦ by simp) = OpenNhdPair.inclMap hQR :=
      topPair_ofInclusion_hom_ext fun _ ↦ by
        rw [ofInclusionMap_fst_val, OpenNhdPair.inclMap_fst_apply]; rfl
    rwa [h1, h2, TopPair.singularCohomologyMap_id, Category.id_comp] at ht
  rw [h0, zero_comp]

/-- The composite `ℋ^n(X; B, C) ⟶ ℋ^m(X; A, B) ⟶ ℋ^m(X; A, C)` vanishes. -/
@[reassoc (attr := simp)]
lemma nbhdTripleδ_comp (hCB : C ⊆ B) (n m : ℕ) (h : n + 1 = m := by lia) :
    nbhdTripleδ (A := A) (B := B) (C := C) n m h ≫ nbhdCohomologyRes Set.Subset.rfl hCB m = 0 := by
  refine nbhdCohomology_hom_ext fun P ↦ ?_
  rw [nbhdCohomologyι_tripleδ_assoc, nbhdCohomologyι_res, comp_zero]
  let Q₁ : OpenNhdPair X A C := ⟨Set.univ, P.U, isOpen_univ, P.isOpen_U, Set.subset_univ _,
    hCB.trans P.subset_U, Set.subset_univ _⟩
  let Q₂ : OpenNhdPair X A C := ⟨Set.univ, P.V, isOpen_univ, P.isOpen_V, Set.subset_univ _,
    P.subset_V, Set.subset_univ _⟩
  have hQ : Q₁ ≤ Q₂ := ⟨Set.Subset.rfl, P.V_subset_U⟩
  change inclusionsTripleδ P.V_subset_U (Set.subset_univ P.U) n m h ≫ nbhdCohomologyι m Q₁ = 0
  rw [← singularCohomologyMap_comp_nbhdCohomologyι m hQ]
  have h0 : inclusionsTripleδ P.V_subset_U (Set.subset_univ P.U) n m h ≫
      TopPair.singularCohomologyMap (OpenNhdPair.inclMap hQ) m = 0 := by
    have ht := inclusionsTripleδ_comp P.V_subset_U (Set.subset_univ P.U) n m h
    have hmap : TopPair.ofInclusionMap (P.V_subset_U.trans (Set.subset_univ P.U))
        (Set.subset_univ P.U) (ContinuousMap.id _) (fun _ hx ↦ P.V_subset_U hx) =
        OpenNhdPair.inclMap hQ :=
      topPair_ofInclusion_hom_ext fun _ ↦ by
        rw [ofInclusionMap_fst_val, OpenNhdPair.inclMap_fst_apply]; rfl
    rwa [hmap] at ht
  rw [← Category.assoc, h0, zero_comp]

/-- The composite `ℋ^n(X; A, C) ⟶ ℋ^n(X; B, C) ⟶ ℋ^m(X; A, B)` vanishes. -/
@[reassoc (attr := simp)]
lemma comp_nbhdTripleδ (hBA : B ⊆ A) (n m : ℕ) (h : n + 1 = m := by lia) :
    nbhdCohomologyRes hBA Set.Subset.rfl n ≫ nbhdTripleδ (A := A) (B := B) (C := C) n m h = 0 := by
  refine nbhdCohomology_hom_ext fun P ↦ ?_
  rw [nbhdCohomologyι_res_assoc, nbhdCohomologyι_tripleδ, comp_zero]
  let R : OpenNhdPair X A B := ⟨P.U, P.U, P.isOpen_U, P.isOpen_U, P.subset_U,
    hBA.trans P.subset_U, Set.Subset.rfl⟩
  have hle : (⟨Set.univ, P.U, isOpen_univ, P.isOpen_U, Set.subset_univ _,
      hBA.trans P.subset_U, Set.subset_univ _⟩ : OpenNhdPair X A B) ≤ R :=
    ⟨Set.subset_univ _, Set.Subset.rfl⟩
  rw [← singularCohomologyMap_comp_nbhdCohomologyι m hle]
  have hnat := inclusionsTripleδ_naturality_subset P.V_subset_U (Set.Subset.rfl : P.U ⊆ P.U)
    P.V_subset_U (Set.subset_univ P.U) (Set.subset_univ P.U) Set.Subset.rfl Set.Subset.rfl n m h
  have hinner : TopPair.ofInclusionMap P.V_subset_U P.V_subset_U
      (ContinuousMap.inclusion Set.Subset.rfl) (fun _ hx ↦ by simpa using hx) = 𝟙 _ :=
    topPair_ofInclusion_hom_ext fun _ ↦ by rw [ofInclusionMap_fst_val]; rfl
  have houter : TopPair.ofInclusionMap (Set.Subset.rfl : P.U ⊆ P.U) (Set.subset_univ P.U)
      (ContinuousMap.inclusion (Set.subset_univ P.U)) (fun _ _ ↦ by simp) =
      OpenNhdPair.inclMap hle :=
    topPair_ofInclusion_hom_ext fun _ ↦ by
      rw [ofInclusionMap_fst_val, OpenNhdPair.inclMap_fst_apply]; rfl
  rw [hinner, houter, TopPair.singularCohomologyMap_id, Category.id_comp] at hnat
  have h0 : inclusionsTripleδ P.V_subset_U (Set.Subset.rfl : P.U ⊆ P.U) n m h = 0 := by
    have ht := comp_inclusionsTripleδ P.V_subset_U (Set.Subset.rfl : P.U ⊆ P.U) n m h
    have hmap : TopPair.ofInclusionMap P.V_subset_U (P.V_subset_U.trans Set.Subset.rfl)
        (ContinuousMap.inclusion Set.Subset.rfl) (fun _ hx ↦ by simpa using hx) = 𝟙 _ :=
      topPair_ofInclusion_hom_ext fun _ ↦ by rw [ofInclusionMap_fst_val]; rfl
    rwa [hmap, TopPair.singularCohomologyMap_id, Category.id_comp] at ht
  rw [← Category.assoc, hnat, h0, zero_comp]

/-- Exactness of the neighborhood triple LES at `ℋ^m(X; A, B)`. -/
theorem nbhdTriple_exact_outer (hBA : B ⊆ A) (hCB : C ⊆ B) (n m : ℕ) (h : n + 1 = m := by lia) :
    (ShortComplex.mk _ _ (nbhdTripleδ_comp (A := A) hCB n m h)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  dsimp only [ShortComplex.mk] at hx ⊢
  obtain ⟨P, -, y, rfl⟩ := exists_nbhdCohomologyι_eq x ⊥
  rw [← ConcreteCategory.comp_apply, nbhdCohomologyι_res, nbhdCohomologyι_eq_zero_iff] at hx
  obtain ⟨Q, hPQ, hQ0⟩ := hx
  let U := Q.U
  let V := Q.U ∩ P.V
  let W := Q.V ∩ V
  have hWV : W ⊆ V := Set.inter_subset_right
  have hVU : V ⊆ U := Set.inter_subset_left
  have hAU : A ⊆ U := Q.subset_U
  have hBV : B ⊆ V := Set.subset_inter (hBA.trans Q.subset_U) P.subset_V
  have hCW : C ⊆ W := Set.subset_inter Q.subset_V (hCB.trans hBV)
  let P' : OpenNhdPair X A B := ⟨U, V, Q.isOpen_U, Q.isOpen_U.inter P.isOpen_V, hAU, hBV, hVU⟩
  have hPP' : P ≤ P' := ⟨hPQ.1, Set.inter_subset_right⟩
  let y' := TopPair.singularCohomologyMap (OpenNhdPair.inclMap hPP') m y
  have hkill : TopPair.singularCohomologyMap
      (TopPair.ofInclusionMap (hWV.trans hVU) hVU (ContinuousMap.id _) fun _ hx ↦ hWV hx) m y' =
      0 := by
    rw [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp]
    have hfac : TopPair.ofInclusionMap (hWV.trans hVU) hVU (ContinuousMap.id _)
          (fun _ hx ↦ hWV hx) ≫ OpenNhdPair.inclMap hPP' =
        TopPair.ofInclusionMap (hWV.trans hVU) Q.V_subset_U (ContinuousMap.id _)
          (fun _ hx ↦ hx.1) ≫ OpenNhdPair.inclMap hPQ :=
      topPair_ofInclusion_hom_ext fun x ↦ by
        simp only [topPair_ofInclusion_fst_comp_val, ofInclusionMap_fst_val,
          OpenNhdPair.inclMap_fst_apply]
        exact (congrArg Subtype.val (TopPair.ofInclusionMap_fst_apply _ _ x)).symm
    rw [hfac, TopPair.singularCohomologyMap_comp, ConcreteCategory.comp_apply, hQ0, map_zero]
  obtain ⟨z, hz⟩ := inclusionsTriple_exact_outer hWV hVU n m h y' hkill
  refine ⟨nbhdCohomologyι n ⟨V, W, Q.isOpen_U.inter P.isOpen_V,
      Q.isOpen_V.inter (Q.isOpen_U.inter P.isOpen_V), hBV, hCW, hWV⟩ z, ?_⟩
  rw [← ConcreteCategory.comp_apply,
    ← inclusionsTripleδ_comp_nbhdCohomologyι Q.isOpen_U (Q.isOpen_U.inter P.isOpen_V)
      (Q.isOpen_V.inter (Q.isOpen_U.inter P.isOpen_V)) hAU hBV hCW hWV hVU n m h,
    ConcreteCategory.comp_apply, hz, singularCohomologyMap_comp_nbhdCohomologyι_apply m hPP']

/-- Exactness of the neighborhood triple LES at `ℋ^n(X; A, C)`. -/
theorem nbhdTriple_exact_total (hBA : B ⊆ A) (hCB : C ⊆ B) (n : ℕ) :
    (ShortComplex.mk _ _ (nbhdTriple_res_comp hBA hCB n)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  dsimp only [ShortComplex.mk] at hx ⊢
  obtain ⟨P, -, y, rfl⟩ := exists_nbhdCohomologyι_eq x ⊥
  rw [← ConcreteCategory.comp_apply, nbhdCohomologyι_res, nbhdCohomologyι_eq_zero_iff] at hx
  obtain ⟨Q, hPQ, hQ0⟩ := hx
  let P' : OpenNhdPair X A C :=
    ⟨P.U, Q.V, P.isOpen_U, Q.isOpen_V, P.subset_U, Q.subset_V, Q.V_subset_U.trans hPQ.1⟩
  have hPP' : P ≤ P' := ⟨Set.Subset.rfl, hPQ.2⟩
  let y' := TopPair.singularCohomologyMap (OpenNhdPair.inclMap hPP') n y
  have hkill : TopPair.singularCohomologyMap
      (TopPair.ofInclusionMap Q.V_subset_U (Q.V_subset_U.trans hPQ.1)
        (ContinuousMap.inclusion hPQ.1) fun _ hx ↦ by simpa using hx) n y' = 0 := by
    rw [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp]
    have hfac : TopPair.ofInclusionMap Q.V_subset_U (Q.V_subset_U.trans hPQ.1)
          (ContinuousMap.inclusion hPQ.1) (fun _ hx ↦ by simpa using hx) ≫
          OpenNhdPair.inclMap hPP' =
        OpenNhdPair.inclMap hPQ :=
      topPair_ofInclusion_hom_ext fun _ ↦ by
        simp only [topPair_ofInclusion_fst_comp_val, ofInclusionMap_fst_val,
          OpenNhdPair.inclMap_fst_apply]
        rfl
    rw [hfac, hQ0]
  obtain ⟨z, hz⟩ := inclusionsTriple_exact_total Q.V_subset_U hPQ.1 n y' hkill
  refine ⟨nbhdCohomologyι n ⟨P.U, Q.U, P.isOpen_U, Q.isOpen_U, P.subset_U, Q.subset_U, hPQ.1⟩ z, ?_⟩
  rw [← ConcreteCategory.comp_apply, nbhdCohomologyι_res]
  let P₁ : OpenNhdPair X A C :=
    ⟨P.U, Q.U, P.isOpen_U, Q.isOpen_U, P.subset_U, hCB.trans Q.subset_U, hPQ.1⟩
  have hle : P₁ ≤ P' := ⟨Set.Subset.rfl, Q.V_subset_U⟩
  change nbhdCohomologyι n P₁ z = nbhdCohomologyι n P y
  rw [← singularCohomologyMap_comp_nbhdCohomologyι_apply n hle]
  have hmap : OpenNhdPair.inclMap hle =
      TopPair.ofInclusionMap (Q.V_subset_U.trans hPQ.1) hPQ.1 (ContinuousMap.id _)
        fun _ hx ↦ Q.V_subset_U hx :=
    topPair_ofInclusion_hom_ext fun _ ↦ by
      rw [OpenNhdPair.inclMap_fst_apply, ofInclusionMap_fst_val]; rfl
  rw [hmap, hz, singularCohomologyMap_comp_nbhdCohomologyι_apply n hPP']

/-- Exactness of the neighborhood triple LES at `ℋ^n(X; B, C)`. -/
theorem nbhdTriple_exact_inner (hBA : B ⊆ A) (hCB : C ⊆ B) (n m : ℕ) (h : n + 1 = m := by lia) :
    (ShortComplex.mk _ _ (comp_nbhdTripleδ (C := C) hBA n m h)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  dsimp only [ShortComplex.mk] at hx ⊢
  obtain ⟨P, -, y, rfl⟩ := exists_nbhdCohomologyι_eq x ⊥
  rw [← ConcreteCategory.comp_apply, nbhdCohomologyι_tripleδ,
    ConcreteCategory.comp_apply, nbhdCohomologyι_eq_zero_iff] at hx
  obtain ⟨Q, hQle, hQ0⟩ := hx
  let W := Q.V ∩ P.V
  have hWV : W ⊆ Q.V := Set.inter_subset_left
  have hCW : C ⊆ W := Set.subset_inter (hCB.trans Q.subset_V) P.subset_V
  let P' : OpenNhdPair X B C := ⟨Q.V, W, Q.isOpen_V, Q.isOpen_V.inter P.isOpen_V, Q.subset_V,
    hCW, hWV⟩
  have hPP' : P ≤ P' := ⟨hQle.2, Set.inter_subset_right⟩
  let y' := TopPair.singularCohomologyMap (OpenNhdPair.inclMap hPP') n y
  have hkill : inclusionsTripleδ hWV Q.V_subset_U n m h y' = 0 := by
    have hnat := ConcreteCategory.congr_hom
      (inclusionsTripleδ_naturality_subset hWV Q.V_subset_U P.V_subset_U (Set.subset_univ P.U)
        (Set.subset_univ Q.U) hQle.2 Set.inter_subset_right n m h) y
    have hinner : TopPair.ofInclusionMap hWV P.V_subset_U
        (ContinuousMap.inclusion hQle.2) (fun _ hx ↦ by simpa using Set.inter_subset_right hx) =
        OpenNhdPair.inclMap hPP' :=
      topPair_ofInclusion_hom_ext fun _ ↦ by
        rw [ofInclusionMap_fst_val, OpenNhdPair.inclMap_fst_apply]; rfl
    have houter : TopPair.ofInclusionMap Q.V_subset_U (Set.subset_univ P.U)
        (ContinuousMap.inclusion (Set.subset_univ Q.U)) (fun _ hx ↦ by simpa using hQle.2 hx) =
        OpenNhdPair.inclMap hQle :=
      topPair_ofInclusion_hom_ext fun _ ↦ by
        rw [ofInclusionMap_fst_val, OpenNhdPair.inclMap_fst_apply]; rfl
    rw [hinner, houter] at hnat
    simpa only [ConcreteCategory.comp_apply, hQ0] using hnat.symm
  obtain ⟨z, hz⟩ := inclusionsTriple_exact_inner hWV Q.V_subset_U n m h y' hkill
  refine ⟨nbhdCohomologyι n ⟨Q.U, W, Q.isOpen_U, Q.isOpen_V.inter P.isOpen_V, Q.subset_U, hCW,
      hWV.trans Q.V_subset_U⟩ z, ?_⟩
  rw [← ConcreteCategory.comp_apply, nbhdCohomologyι_res]
  let P₁ : OpenNhdPair X B C := ⟨Q.U, W, Q.isOpen_U, Q.isOpen_V.inter P.isOpen_V,
    hBA.trans Q.subset_U, hCW, hWV.trans Q.V_subset_U⟩
  have hle : P₁ ≤ P' := ⟨Q.V_subset_U, Set.Subset.rfl⟩
  change nbhdCohomologyι n P₁ z = nbhdCohomologyι n P y
  rw [← singularCohomologyMap_comp_nbhdCohomologyι_apply n hle]
  have hmap : OpenNhdPair.inclMap hle =
      TopPair.ofInclusionMap hWV (hWV.trans Q.V_subset_U)
        (ContinuousMap.inclusion Q.V_subset_U) fun _ hx ↦ by simpa using hx :=
    topPair_ofInclusion_hom_ext fun _ ↦ by
      rw [OpenNhdPair.inclMap_fst_apply, ofInclusionMap_fst_val]; rfl
  rw [hmap, hz, singularCohomologyMap_comp_nbhdCohomologyι_apply n hPP']

/-- In degree `0`, `ℋ^0(X; A, B) ⟶ ℋ^0(X; A, C)` is a monomorphism. -/
theorem mono_nbhdTriple_zero (hBA : B ⊆ A) (hCB : C ⊆ B) :
    Mono (nbhdCohomologyRes (X := X) (A := A) (A' := A) Set.Subset.rfl hCB 0) := by
  rw [ModuleCat.mono_iff_injective]
  intro x₁ x₂ hEq
  rw [← sub_eq_zero] at hEq ⊢
  rw [← map_sub] at hEq
  obtain ⟨P, -, y, hy⟩ := exists_nbhdCohomologyι_eq (x₁ - x₂) ⊥
  rw [← hy] at hEq ⊢
  rw [← ConcreteCategory.comp_apply, nbhdCohomologyι_res, nbhdCohomologyι_eq_zero_iff] at hEq
  obtain ⟨Q, hPQ, hQ0⟩ := hEq
  let U := Q.U
  let V := Q.U ∩ P.V
  let W := Q.V ∩ V
  have hWV : W ⊆ V := Set.inter_subset_right
  have hVU : V ⊆ U := Set.inter_subset_left
  let P' : OpenNhdPair X A B := ⟨U, V, Q.isOpen_U, Q.isOpen_U.inter P.isOpen_V, Q.subset_U,
    Set.subset_inter (hBA.trans Q.subset_U) P.subset_V, hVU⟩
  have hPP' : P ≤ P' := ⟨hPQ.1, Set.inter_subset_right⟩
  have hkill : TopPair.singularCohomologyMap
      (TopPair.ofInclusionMap (hWV.trans hVU) hVU (ContinuousMap.id _) fun _ hx ↦ hWV hx) 0
      (TopPair.singularCohomologyMap (OpenNhdPair.inclMap hPP') 0 y) = 0 := by
    rw [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp]
    have hfac : TopPair.ofInclusionMap (hWV.trans hVU) hVU (ContinuousMap.id _)
          (fun _ hx ↦ hWV hx) ≫ OpenNhdPair.inclMap hPP' =
        TopPair.ofInclusionMap (hWV.trans hVU) Q.V_subset_U (ContinuousMap.id _)
          (fun _ hx ↦ hx.1) ≫ OpenNhdPair.inclMap hPQ :=
      topPair_ofInclusion_hom_ext fun x ↦ by
        simp only [topPair_ofInclusion_fst_comp_val, ofInclusionMap_fst_val,
          OpenNhdPair.inclMap_fst_apply]
        exact (congrArg Subtype.val (TopPair.ofInclusionMap_fst_apply _ _ x)).symm
    rw [hfac, TopPair.singularCohomologyMap_comp, ConcreteCategory.comp_apply, hQ0, map_zero]
  have hy'0 : TopPair.singularCohomologyMap (OpenNhdPair.inclMap hPP') 0 y = 0 :=
    injective_inclusionsTriple_zero hWV hVU (hkill.trans (map_zero _).symm)
  rw [← singularCohomologyMap_comp_nbhdCohomologyι_apply 0 hPP', hy'0, map_zero]

/-- Vanishing passes from `(A, B)` and `(B, C)` to `(A, C)`. -/
theorem isZero_nbhdCohomology_total_of_isZero (hBA : B ⊆ A) (hCB : C ⊆ B) (n : ℕ)
    (hAB : IsZero (nbhdCohomology X A B n)) (hBC : IsZero (nbhdCohomology X B C n)) :
    IsZero (nbhdCohomology X A C n) :=
  (nbhdTriple_exact_total hBA hCB n).isZero_of_both_isZero hAB hBC

/-- If `ℋ^n(X; B, C) = 0` and `ℋ^{n-1}(X; B, C) = 0` (for `n > 0`), then
`ℋ^n(X; A, B) ⟶ ℋ^n(X; A, C)` is an isomorphism. -/
theorem isIso_nbhdCohomologyRes_of_isZero_inner (hBA : B ⊆ A) (hCB : C ⊆ B) (n : ℕ)
    (hn : IsZero (nbhdCohomology X B C n))
    (hm : ∀ m, m + 1 = n → IsZero (nbhdCohomology X B C m)) :
    IsIso (nbhdCohomologyRes (X := X) (A := A) (A' := A) Set.Subset.rfl hCB n) := by
  have : Epi (nbhdCohomologyRes (X := X) (A := A) (A' := A) Set.Subset.rfl hCB n) :=
    (nbhdTriple_exact_total hBA hCB n).epi_f (hn.eq_of_tgt _ _)
  have : Mono (nbhdCohomologyRes (X := X) (A := A) (A' := A) Set.Subset.rfl hCB n) := by
    cases n with
    | zero => exact mono_nbhdTriple_zero hBA hCB
    | succ m => exact (nbhdTriple_exact_outer hBA hCB m (m + 1)).mono_g ((hm m rfl).eq_of_src _ _)
  exact isIso_of_mono_of_epi _

/-- If `ℋ^n(X; A, B) = 0` and `ℋ^{n+1}(X; A, B) = 0`, then
`ℋ^n(X; A, C) ⟶ ℋ^n(X; B, C)` is an isomorphism. -/
theorem isIso_nbhdCohomologyRes_of_isZero_outer (hBA : B ⊆ A) (hCB : C ⊆ B) (n : ℕ)
    (hn : IsZero (nbhdCohomology X A B n)) (hn' : IsZero (nbhdCohomology X A B (n + 1))) :
    IsIso (nbhdCohomologyRes (X := X) (B := C) (B' := C) hBA Set.Subset.rfl n) := by
  have : Mono (nbhdCohomologyRes (X := X) (B := C) (B' := C) hBA Set.Subset.rfl n) :=
    (nbhdTriple_exact_total hBA hCB n).mono_g (hn.eq_of_src _ _)
  have : Epi (nbhdCohomologyRes (X := X) (B := C) (B' := C) hBA Set.Subset.rfl n) :=
    (nbhdTriple_exact_inner hBA hCB n (n + 1)).epi_f (hn'.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- If `ℋ^n(X; A, C) = 0` and `ℋ^m(X; A, C) = 0` (`n + 1 = m`), then
`nbhdTripleδ : ℋ^n(X; B, C) ⟶ ℋ^m(X; A, B)` is an isomorphism. -/
theorem isIso_nbhdTripleδ_of_isZero (hBA : B ⊆ A) (hCB : C ⊆ B) (n m : ℕ)
    (hn : IsZero (nbhdCohomology X A C n)) (hm : IsZero (nbhdCohomology X A C m))
    (h : n + 1 = m := by lia) :
    IsIso (nbhdTripleδ (X := X) (A := A) (B := B) (C := C) n m h) := by
  have : Mono (nbhdTripleδ (X := X) (A := A) (B := B) (C := C) n m h) :=
    (nbhdTriple_exact_inner hBA hCB n m h).mono_g (hn.eq_of_src _ _)
  have : Epi (nbhdTripleδ (X := X) (A := A) (B := B) (C := C) n m h) :=
    (nbhdTriple_exact_outer hBA hCB n m h).epi_f (hm.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- Five Lemma for neighborhood triples: if `f` induces isomorphisms on `(A, C)` and `(B, C)` in
every degree, it induces isomorphisms on `(A, B)` in every degree. -/
theorem isIso_nbhdCohomologyMap_outer_of_total_inner {Y : TopCat.{0}} {A' B' C' : Set Y}
    (hBA : B ⊆ A) (hCB : C ⊆ B) (hBA' : B' ⊆ A') (hCB' : C' ⊆ B')
    (f : X ⟶ Y) (hfA : Set.MapsTo f A A') (hfB : Set.MapsTo f B B') (hfC : Set.MapsTo f C C')
    (htot : ∀ n, IsIso (nbhdCohomologyMap f hfA hfC n))
    (hinn : ∀ n, IsIso (nbhdCohomologyMap f hfB hfC n)) (n : ℕ) :
    IsIso (nbhdCohomologyMap f hfA hfB n) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  have hcomm_res : ∀ k, (nbhdCohomologyRes Set.Subset.rfl hCB k).hom.comp
        (nbhdCohomologyMap f hfA hfB k).hom =
      (nbhdCohomologyMap f hfA hfC k).hom.comp (nbhdCohomologyRes Set.Subset.rfl hCB' k).hom :=
    fun k ↦ congrArg ModuleCat.Hom.hom
      ((nbhdCohomologyMap_comp_res f hfA hfB Set.Subset.rfl hCB k).trans
        (nbhdCohomologyRes_comp_map Set.Subset.rfl hCB' f hfA hfC k).symm)
  have hcomm_in : ∀ k, (nbhdCohomologyRes hBA Set.Subset.rfl k).hom.comp
        (nbhdCohomologyMap f hfA hfC k).hom =
      (nbhdCohomologyMap f hfB hfC k).hom.comp (nbhdCohomologyRes hBA' Set.Subset.rfl k).hom :=
    fun k ↦ congrArg ModuleCat.Hom.hom
      ((nbhdCohomologyMap_comp_res f hfA hfC hBA Set.Subset.rfl k).trans
        (nbhdCohomologyRes_comp_map hBA' Set.Subset.rfl f hfB hfC k).symm)
  cases n with
  | zero =>
    exact LinearMap.bijective_of_bijective_of_injective_of_left_exact
      (nbhdCohomologyRes Set.Subset.rfl hCB' 0).hom (nbhdCohomologyRes hBA' Set.Subset.rfl 0).hom
      (nbhdCohomologyRes Set.Subset.rfl hCB 0).hom (nbhdCohomologyRes hBA Set.Subset.rfl 0).hom
      (nbhdCohomologyMap f hfA hfB 0).hom (nbhdCohomologyMap f hfA hfC 0).hom
      (nbhdCohomologyMap f hfB hfC 0).hom (hcomm_res 0) (hcomm_in 0)
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        (nbhdTriple_exact_total hBA' hCB' 0))
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        (nbhdTriple_exact_total hBA hCB 0))
      ((ConcreteCategory.isIso_iff_bijective _).1 (htot 0))
      ((ConcreteCategory.isIso_iff_bijective _).1 (hinn 0)).1
      ((ModuleCat.mono_iff_injective _).1 (mono_nbhdTriple_zero hBA' hCB'))
      ((ModuleCat.mono_iff_injective _).1 (mono_nbhdTriple_zero hBA hCB))
  | succ m =>
    have hδ_comm : (nbhdTripleδ (A := A) (B := B) (C := C) m (m + 1)).hom.comp
          (nbhdCohomologyMap f hfB hfC m).hom =
        (nbhdCohomologyMap f hfA hfB (m + 1)).hom.comp
          (nbhdTripleδ (A := A') (B := B') (C := C') m (m + 1)).hom :=
      congrArg ModuleCat.Hom.hom (nbhdTripleδ_naturality f hfA hfB hfC m (m + 1)).symm
    exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (nbhdCohomologyRes hBA' Set.Subset.rfl m).hom
      (nbhdTripleδ (A := A') (B := B') (C := C') m (m + 1)).hom
      (nbhdCohomologyRes Set.Subset.rfl hCB' (m + 1)).hom
      (nbhdCohomologyRes hBA' Set.Subset.rfl (m + 1)).hom
      (nbhdCohomologyRes hBA Set.Subset.rfl m).hom
      (nbhdTripleδ (A := A) (B := B) (C := C) m (m + 1)).hom
      (nbhdCohomologyRes Set.Subset.rfl hCB (m + 1)).hom
      (nbhdCohomologyRes hBA Set.Subset.rfl (m + 1)).hom
      (nbhdCohomologyMap f hfA hfC m).hom (nbhdCohomologyMap f hfB hfC m).hom
      (nbhdCohomologyMap f hfA hfB (m + 1)).hom (nbhdCohomologyMap f hfA hfC (m + 1)).hom
      (nbhdCohomologyMap f hfB hfC (m + 1)).hom
      (hcomm_in m) hδ_comm (hcomm_res (m + 1)) (hcomm_in (m + 1))
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        (nbhdTriple_exact_inner hBA' hCB' m (m + 1)))
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        (nbhdTriple_exact_outer hBA' hCB' m (m + 1)))
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        (nbhdTriple_exact_total hBA' hCB' (m + 1)))
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        (nbhdTriple_exact_inner hBA hCB m (m + 1)))
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        (nbhdTriple_exact_outer hBA hCB m (m + 1)))
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        (nbhdTriple_exact_total hBA hCB (m + 1)))
      ((ConcreteCategory.isIso_iff_bijective _).1 (htot m)).2
      ((ConcreteCategory.isIso_iff_bijective _).1 (hinn m))
      ((ConcreteCategory.isIso_iff_bijective _).1 (htot (m + 1)))
      ((ConcreteCategory.isIso_iff_bijective _).1 (hinn (m + 1))).1

end NbhdTriple

end AlgebraicGeometry
