module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import TauCeti.AlgebraicTopology.Singular.Excision
public import TauCeti.AlgebraicTopology.Singular.ReducedRelative
public import TauCeti.Topology.WedgeSum

import TauCeti.AlgebraicTopology.Singular.Additivity
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

/-!
# Retract Splitting and Good Wedge-Sum Additivity in Singular Homology

This module establishes two structural decomposition theorems in singular homology with
coefficients in an object `R` of an abelian category `C` admitting coproducts:

1. **Pair retraction splitting**: if the subspace embedding `P.map : P.snd ⟶ P.fst` of a
   topological pair `P = (X, A)` admits a continuous retraction `r : P.fst ⟶ P.snd`
   (`P.map ≫ r = 𝟙 P.snd`), then in every degree `n : ℕ` the connecting morphism
   `∂_{n+1} : H_{n+1}(X, A; R) ⟶ H_n(A; R)` vanishes, the pair short complex
   `H_n(A; R) ⟶ H_n(X; R) ⟶ H_n(X, A; R)` admits an explicit `ShortComplex.Splitting` (hence is
   short exact), and `H_n(X; R) ≅ H_n(A; R) ⊞ H_n(X, A; R)`.
2. **Good wedge-sum additivity**: when `C` satisfies Grothendieck's axiom `AB4` and `(X j, x j)` is
   an indexed family of pointed spaces in which every singleton `{x j}` is closed and admits an
   open neighborhood `U j` that strong deformation retracts onto `{x j}`, the summand inclusions
   `TauCeti.WedgeSum.incl x j` assemble into a canonical isomorphism
   `(∐ j, H̃_n(X j; R)) ≅ H̃_n(⋁ j, X j; R)` in every degree `n : ℕ` (including `n = 0` and empty
   index types).

## Main declarations

- `TopPair.singularHomologyShortComplex`: the homology short complex
  `H_n(A; R) ⟶ H_n(X; R) ⟶ H_n(X, A; R)` of a topological pair `P = (X, A)`.
- `TopPair.singularHomologyδ_eq_zero_of_retraction`,
  `TopPair.reducedSingularHomologyδ_eq_zero_of_retraction`: vanishing of ordinary and reduced
  connecting morphisms for pairs admitting a continuous retraction.
- `TopPair.epi_singularHomologyπ_of_retraction`, `TopPair.singularHomologyRetractSplitting`,
  `TopPair.shortExact_singularHomologyShortComplex_of_retraction`,
  `TopPair.singularHomologyRetractIso`: epimorphy of `π_n`, canonical `ShortComplex.Splitting`,
  short exactness, and biproduct isomorphism `H_n(X; R) ≅ H_n(A; R) ⊞ H_n(X, A; R)`.
- `TauCeti.isIso_reducedSingularHomologyι_comp_ofSubset_π`: for any contractible subspace
  `S : Set Z`, the canonical composite `H̃_n(Z; R) ⟶ H_n(Z; R) ⟶ H_n(Z, S; R)` is an isomorphism
  in every degree `n : ℕ`.
- `TauCeti.reducedSingularHomologyIsoOfSubsetSingleton`: canonical isomorphism
  `H̃_n(Y; R) ≅ H_n(Y, {y₀}; R)` valid uniformly for all `n : ℕ` (including `n = 0`), natural in
  pointed continuous maps.
- `TauCeti.WedgeSum.sigmaBaseSet`, `TauCeti.WedgeSum.sigmaNbhdSet`,
  `TauCeti.WedgeSum.sigmaQuot`, `TauCeti.WedgeSum.isClosed_singleton_base`,
  `TauCeti.WedgeSum.sigmaBaseSetHomotopyEquivNbhdSet`,
  `TauCeti.WedgeSum.complSigmaBaseSetHomeomorph`,
  `TauCeti.WedgeSum.isIso_interPairMap_sigmaQuot`,
  `TauCeti.WedgeSum.sigmaPairToBaseSetPair`: shared topological excision and pair-additivity
  constructions on `Σ j, X j` and `WedgeSum x`.
- `TauCeti.WedgeSum.isIso_sigmaDesc_reducedSingularHomologyFunctor_map_incl`,
  `TauCeti.WedgeSum.reducedSingularHomologyIso`: good wedge-sum additivity isomorphism on reduced
  singular homology under `[AB4OfSize.{w} C]`.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Topology

universe w v u

namespace TopPair

section RetractSplitting

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (P : TopPair.{w}) (R : C)

/-- The singular homology short complex `H_n(A; R) ⟶ H_n(X; R) ⟶ H_n(X, A; R)` associated to a
topological pair `P = (X, A)` in degree `n`. -/
abbrev singularHomologyShortComplex (n : ℕ) : ShortComplex C :=
  ShortComplex.mk (SSet.homologyMap (TopCat.toSSet.map P.map) R n)
    (P.singularHomologyπ R n) (P.homologyMap_comp_singularHomologyπ R n)

/-- The pair singular homology short complex `H_n(A; R) ⟶ H_n(X; R) ⟶ H_n(X, A; R)` is exact in
every degree `n`. -/
theorem exact_singularHomologyShortComplex (n : ℕ) :
    (P.singularHomologyShortComplex R n).Exact :=
  P.singularHomology_exact_space R n

private lemma homologyMap_map_comp_retraction {r : P.fst ⟶ P.snd}
    (hr : P.map ≫ r = 𝟙 P.snd) (m : ℕ) :
    SSet.homologyMap (TopCat.toSSet.map P.map) R m ≫
        SSet.homologyMap (TopCat.toSSet.map r) R m = 𝟙 _ := by
  rw [← SSet.homologyMap_comp, ← Functor.map_comp, hr, CategoryTheory.Functor.map_id,
    SSet.homologyMap_id]

/-- **Vanishing of the pair connecting morphism under a retraction.** If `P.map ≫ r = 𝟙 P.snd`,
then the connecting morphism `∂_n : H_n(X, A; R) ⟶ H_m(A; R)` (`m + 1 = n`) vanishes. -/
theorem singularHomologyδ_eq_zero_of_retraction {r : P.fst ⟶ P.snd}
    (hr : P.map ≫ r = 𝟙 P.snd) (n m : ℕ) (hm : m + 1 = n := by lia) :
    P.singularHomologyδ R n m hm = 0 := by
  have hmono : Mono (SSet.homologyMap (TopCat.toSSet.map P.map) R m) :=
    (IsSplitMono.mk' ⟨SSet.homologyMap (TopCat.toSSet.map r) R m,
      homologyMap_map_comp_retraction P R hr m⟩).mono
  apply (cancel_mono (SSet.homologyMap (TopCat.toSSet.map P.map) R m)).1
  exact (P.singularHomologyδ_comp R n m hm).trans zero_comp.symm

/-- When `P.map ≫ r = 𝟙 P.snd`, the reduced connecting morphism
`H_{n+1}(X, A; R) ⟶ H̃_n(A; R)` also vanishes in every degree `n`. -/
theorem reducedSingularHomologyδ_eq_zero_of_retraction {r : P.fst ⟶ P.snd}
    (hr : P.map ≫ r = 𝟙 P.snd) (n : ℕ) :
    P.reducedSingularHomologyδ R n = 0 := by
  rw [← cancel_mono ((TauCeti.reducedSingularHomologyι R n).app P.snd), zero_comp,
    P.reducedSingularHomologyδ_comp_ι]
  exact P.singularHomologyδ_eq_zero_of_retraction R hr (n + 1) n rfl

/-- When `P.map ≫ r = 𝟙 P.snd`, the relative projection `π_n : H_n(X; R) ⟶ H_n(X, A; R)` is an
epimorphism in every degree `n`. -/
theorem epi_singularHomologyπ_of_retraction {r : P.fst ⟶ P.snd}
    (hr : P.map ≫ r = 𝟙 P.snd) (n : ℕ) :
    Epi (P.singularHomologyπ R n) := by
  cases n with
  | zero => infer_instance
  | succ m =>
    exact (P.singularHomology_exact_relative R (m + 1) m rfl).epi_f
      (P.singularHomologyδ_eq_zero_of_retraction R hr (m + 1) m rfl)

/-- **Pair retraction splitting.** A continuous retraction `r : P.fst ⟶ P.snd` of `P.map`
(`P.map ≫ r = 𝟙 P.snd`) induces a canonical `ShortComplex.Splitting` of
`P.singularHomologyShortComplex R n` (`0 ⟶ H_n(A; R) ⟶ H_n(X; R) ⟶ H_n(X, A; R) ⟶ 0`). -/
def singularHomologyRetractSplitting {r : P.fst ⟶ P.snd}
    (hr : P.map ≫ r = 𝟙 P.snd) (n : ℕ) :
    (P.singularHomologyShortComplex R n).Splitting :=
  ShortComplex.Splitting.ofExactOfRetraction
    (P.singularHomologyShortComplex R n)
    (P.exact_singularHomologyShortComplex R n)
    (SSet.homologyMap (TopCat.toSSet.map r) R n)
    (homologyMap_map_comp_retraction P R hr n)
    (P.epi_singularHomologyπ_of_retraction R hr n)

/-- The left retraction component of `TopPair.singularHomologyRetractSplitting` is `H_n(r; R)`. -/
@[simp]
theorem singularHomologyRetractSplitting_r {r : P.fst ⟶ P.snd}
    (hr : P.map ≫ r = 𝟙 P.snd) (n : ℕ) :
    (P.singularHomologyRetractSplitting R hr n).r =
      SSet.homologyMap (TopCat.toSSet.map r) R n :=
  (rfl)

/-- When `P.map` admits a continuous retraction `r`, the pair homology short complex
`H_n(A; R) ⟶ H_n(X; R) ⟶ H_n(X, A; R)` is short exact in every degree `n`. -/
theorem shortExact_singularHomologyShortComplex_of_retraction {r : P.fst ⟶ P.snd}
    (hr : P.map ≫ r = 𝟙 P.snd) (n : ℕ) :
    (P.singularHomologyShortComplex R n).ShortExact :=
  (P.singularHomologyRetractSplitting R hr n).shortExact

/-- **Biproduct decomposition of singular homology for a retract pair.** A continuous retraction
`r : P.fst ⟶ P.snd` (`P.map ≫ r = 𝟙 P.snd`) decomposes ambient singular homology as a direct sum
`H_n(X; R) ≅ H_n(A; R) ⊞ H_n(X, A; R)` in every degree `n`. -/
def singularHomologyRetractIso {r : P.fst ⟶ P.snd}
    (hr : P.map ≫ r = 𝟙 P.snd) (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor C n).obj R).obj P.fst ≅
      ((AlgebraicTopology.singularHomologyFunctor C n).obj R).obj P.snd ⊞
        P.singularHomology R n :=
  (P.singularHomologyRetractSplitting R hr n).isoBinaryBiproduct

/-- Explicit definition of `TopPair.singularHomologyRetractIso`. -/
theorem singularHomologyRetractIso_def {r : P.fst ⟶ P.snd}
    (hr : P.map ≫ r = 𝟙 P.snd) (n : ℕ) :
    P.singularHomologyRetractIso R hr n =
      (P.singularHomologyRetractSplitting R hr n).isoBinaryBiproduct :=
  (rfl)

/-- Projecting `TopPair.singularHomologyRetractIso` onto `H_n(A; R)` recovers `H_n(r; R)`. -/
@[reassoc (attr := simp)]
theorem singularHomologyRetractIso_hom_fst {r : P.fst ⟶ P.snd}
    (hr : P.map ≫ r = 𝟙 P.snd) (n : ℕ) :
    (P.singularHomologyRetractIso R hr n).hom ≫ biprod.fst =
      ((AlgebraicTopology.singularHomologyFunctor C n).obj R).map r :=
  biprod.lift_fst _ _

/-- Projecting `TopPair.singularHomologyRetractIso` onto `H_n(X, A; R)` recovers `π_n`. -/
@[reassoc (attr := simp)]
theorem singularHomologyRetractIso_hom_snd {r : P.fst ⟶ P.snd}
    (hr : P.map ≫ r = 𝟙 P.snd) (n : ℕ) :
    (P.singularHomologyRetractIso R hr n).hom ≫ biprod.snd = P.singularHomologyπ R n :=
  biprod.lift_snd _ _

/-- Including `H_n(A; R)` along `(TopPair.singularHomologyRetractIso).inv` recovers `H_n(i; R)`. -/
@[reassoc (attr := simp)]
theorem inl_singularHomologyRetractIso_inv {r : P.fst ⟶ P.snd}
    (hr : P.map ≫ r = 𝟙 P.snd) (n : ℕ) :
    biprod.inl ≫ (P.singularHomologyRetractIso R hr n).inv =
      ((AlgebraicTopology.singularHomologyFunctor C n).obj R).map P.map :=
  biprod.inl_desc _ _

end RetractSplitting

end TopPair

namespace TauCeti

section ReducedSingletonIso

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)

/-- **Reduced singular homology as relative homology modulo a contractible subspace.** For any
topological space `Z`, contractible subspace `S : Set Z`, and degree `n : ℕ` (including `n = 0`),
the canonical composite `H̃_n(Z; R) ⟶ H_n(Z; R) ⟶ H_n(Z, S; R)` is an isomorphism. -/
theorem isIso_reducedSingularHomologyι_comp_ofSubset_π
    {Z : Type w} [TopologicalSpace Z] (S : Set Z) [ContractibleSpace S] (n : ℕ) :
    IsIso ((reducedSingularHomologyι R n).app (TopCat.of Z) ≫
      (TopPair.ofSubset (X := TopCat.of Z) S).singularHomologyπ R n) := by
  let P : TopPair.{w} := TopPair.ofSubset (X := TopCat.of Z) S
  have hS : ContractibleSpace P.snd := ‹ContractibleSpace S›
  cases n with
  | zero =>
    obtain ⟨z₀⟩ := (inferInstance : Nonempty S)
    let splitIso := singularHomology₀SplitIso R (X := TopCat.of Z) z₀.val
    let π₀ : ((singularHomologyFunctor C 0).obj R).obj (TopCat.of Z) ⟶ P.singularHomology R 0 :=
      P.singularHomologyπ R 0
    let f_hom := (reducedSingularHomologyι R 0).app (TopCat.of Z) ≫ π₀
    have hsplit_π : splitIso.inv ≫ π₀ = biprod.fst ≫ f_hom := by
      apply biprod.hom_ext'
      · rw [biprod.inl_fst_assoc, ← Category.assoc, inl_singularHomology₀SplitIso_inv]
      · rw [biprod.inr_fst_assoc, zero_comp, ← Category.assoc, inr_singularHomology₀SplitIso_inv]
        exact P.singularHomology₀Section_comp_singularHomologyπ R z₀
    have hπ₀_epi : Epi π₀ := inferInstanceAs (Epi (P.singularHomologyπ R 0))
    have hepi : Epi (splitIso.inv ≫ π₀) := epi_comp splitIso.inv π₀
    rw [hsplit_π] at hepi
    have : Epi f_hom := epi_of_epi (biprod.fst (Y := R)) f_hom
    have : Mono f_hom := by
      let SC := ShortComplex.mk _ _ (P.homologyMap_comp_singularHomologyπ R 0)
      have hEx : SC.Exact := P.singularHomology_exact_space R 0
      have hzero_snd : IsZero ((reducedSingularHomologyFunctor R 0).obj P.snd) :=
        isZero_reducedSingularHomologyFunctor_of_contractibleSpace R P.snd 0
      have : Mono SC.f := P.map.mono_singularHomologyMap_of_isZero R hzero_snd
      rw [reducedSingularHomologyFunctor_zero_obj] at hzero_snd
      have : Mono (P.snd.singularHomology₀ε R) := Preadditive.mono_of_isZero_kernel _ hzero_snd
      apply Preadditive.mono_of_cancel_zero
      intro W α hα
      obtain ⟨β, hβ⟩ := hEx.lift' _ ((Category.assoc _ _ _).trans hα)
      have hε : (α ≫ (reducedSingularHomologyι R 0).app (TopCat.of Z)) ≫
          (TopCat.of Z).singularHomology₀ε R = 0 := by simp
      let β' : W ⟶ ((singularHomologyFunctor C 0).obj R).obj P.snd := β
      have hβ0 : β' = 0 := (cancel_mono (P.snd.singularHomology₀ε R)).1 <|
        ((congrArg (β' ≫ ·) (singularHomologyMap_singularHomology₀ε R P.map).symm).trans
          ((Category.assoc _ _ _).symm.trans ((hβ =≫ _).trans hε))).trans zero_comp.symm
      have hα_ι : α ≫ (reducedSingularHomologyι R 0).app (TopCat.of Z) = 0 :=
        hβ.symm.trans ((congrArg (· ≫ SC.f) hβ0).trans zero_comp)
      exact (cancel_mono ((reducedSingularHomologyι R 0).app (TopCat.of Z))).1
        (hα_ι.trans zero_comp.symm)
    exact isIso_of_mono_of_epi f_hom
  | succ m =>
    have h₁ : IsIso ((reducedSingularHomologyι R (m + 1)).app (TopCat.of Z)) := by
      rw [← reducedSingularHomologySuccIso_hom]
      infer_instance
    have h₂ : IsIso (P.singularHomologyπ R (m + 1)) :=
      @TopPair.isIso_singularHomologyπ_of_contractibleSpace _ _ _ _ P R hS m
    exact IsIso.comp_isIso' h₁ h₂

private lemma isIso_reducedSingularHomologyι_comp_singularHomologyπ_singleton
    {Y : Type w} [TopologicalSpace Y] (y₀ : Y) (n : ℕ) :
    IsIso ((reducedSingularHomologyι R n).app (TopCat.of Y) ≫
      (TopPair.ofSubset ({y₀} : Set (TopCat.of Y))).singularHomologyπ R n) :=
  isIso_reducedSingularHomologyι_comp_ofSubset_π R ({y₀} : Set Y) n

/-- **Reduced singular homology as relative homology modulo a basepoint.** For any topological
space `Y`, basepoint `y₀ : Y`, and degree `n : ℕ` (including `n = 0`), the canonical composite
`H̃_n(Y; R) ⟶ H_n(Y; R) ⟶ H_n(Y, {y₀}; R)` is an isomorphism. -/
def reducedSingularHomologyIsoOfSubsetSingleton {Y : Type w} [TopologicalSpace Y]
    (y₀ : Y) (n : ℕ) :
    (reducedSingularHomologyFunctor R n).obj (TopCat.of Y) ≅
      (TopPair.ofSubset ({y₀} : Set (TopCat.of Y))).singularHomology R n :=
  @asIso _ _ _ _
    ((reducedSingularHomologyι R n).app (TopCat.of Y) ≫
      (TopPair.ofSubset ({y₀} : Set (TopCat.of Y))).singularHomologyπ R n)
    (isIso_reducedSingularHomologyι_comp_singularHomologyπ_singleton R y₀ n)

/-- Formula for the forward morphism of `TauCeti.reducedSingularHomologyIsoOfSubsetSingleton`. -/
theorem reducedSingularHomologyIsoOfSubsetSingleton_hom {Y : Type w} [TopologicalSpace Y]
    (y₀ : Y) (n : ℕ) :
    (reducedSingularHomologyIsoOfSubsetSingleton R y₀ n).hom =
      (reducedSingularHomologyι R n).app (TopCat.of Y) ≫
        (TopPair.ofSubset ({y₀} : Set (TopCat.of Y))).singularHomologyπ R n :=
  (rfl)

/-- Naturality of `TauCeti.reducedSingularHomologyIsoOfSubsetSingleton` with respect to pointed
continuous maps `f : (Y, y₀) → (Z, z₀)`. -/
@[reassoc]
theorem reducedSingularHomologyIsoOfSubsetSingleton_hom_naturality
    {Y Z : Type w} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(Y, Z)) {y₀ : Y} {z₀ : Z} (hf : f y₀ = z₀) (n : ℕ) :
    (reducedSingularHomologyFunctor R n).map (TopCat.ofHom f) ≫
        (reducedSingularHomologyIsoOfSubsetSingleton R z₀ n).hom =
      (reducedSingularHomologyIsoOfSubsetSingleton R y₀ n).hom ≫
        TopPair.singularHomologyMap
          (TopPair.ofSubsetMap (TopCat.ofHom f)
            (Set.mapsTo_singleton.2 (Set.mem_singleton_iff.2 hf))) R n := by
  rw [reducedSingularHomologyIsoOfSubsetSingleton_hom,
    reducedSingularHomologyIsoOfSubsetSingleton_hom]
  have hι := (reducedSingularHomologyι R n).naturality (TopCat.ofHom f)
  have hπ := TopPair.singularHomologyπ_naturality
    (TopPair.ofSubsetMap (TopCat.ofHom f)
      (Set.mapsTo_singleton.2 (Set.mem_singleton_iff.2 hf))) R n
  rw [TopPair.ofSubsetMap_fst] at hπ
  refine (Category.assoc _ _ _).symm.trans ((hι =≫ _).trans ?_)
  exact (Category.assoc _ _ _).trans ((_ ≫= hπ).trans (Category.assoc _ _ _).symm)

end ReducedSingletonIso

namespace WedgeSum

section SetHelpers

variable {J : Type*} {X : J → Type*}

/-- The subset of the disjoint union `Σ j, X j` consisting of the basepoints `⟨j, x j⟩`. -/
def sigmaBaseSet (x : ∀ j, X j) : Set (Σ j, X j) :=
  {p | p.2 = x p.1}

/-- Explicit set-comprehension characterization of `TauCeti.WedgeSum.sigmaBaseSet`. -/
theorem sigmaBaseSet_def (x : ∀ j, X j) : sigmaBaseSet x = {p | p.2 = x p.1} := (rfl)

/-- A point `p : Σ j, X j` belongs to `sigmaBaseSet x` iff its coordinate equals the basepoint
`x p.1`. -/
@[simp, grind =]
theorem mem_sigmaBaseSet_iff {x : ∀ j, X j} {p : Σ j, X j} :
    p ∈ sigmaBaseSet x ↔ p.2 = x p.1 := Iff.rfl

/-- The subset of the disjoint union `Σ j, X j` cut out by a family of subsets `U j ⊆ X j`. -/
def sigmaNbhdSet (U : ∀ j, Set (X j)) : Set (Σ j, X j) :=
  {p | p.2 ∈ U p.1}

/-- Explicit set-comprehension characterization of `TauCeti.WedgeSum.sigmaNbhdSet`. -/
theorem sigmaNbhdSet_def (U : ∀ j, Set (X j)) : sigmaNbhdSet U = {p | p.2 ∈ U p.1} := (rfl)

/-- A point `p : Σ j, X j` belongs to `sigmaNbhdSet U` iff its coordinate lies in `U p.1`. -/
@[simp, grind =]
theorem mem_sigmaNbhdSet_iff {U : ∀ j, Set (X j)} {p : Σ j, X j} :
    p ∈ sigmaNbhdSet U ↔ p.2 ∈ U p.1 := Iff.rfl

/-- When `x j ∈ U j` for every `j`, the basepoint set `sigmaBaseSet x` lies in
`sigmaNbhdSet U`. -/
theorem sigmaBaseSet_subset_sigmaNbhdSet (x : ∀ j, X j) {U : ∀ j, Set (X j)}
    (hxU : ∀ j, x j ∈ U j) : sigmaBaseSet x ⊆ sigmaNbhdSet U :=
  fun p hp ↦ mem_sigmaNbhdSet_iff.2 (mem_sigmaBaseSet_iff.1 hp ▸ hxU p.1)

end SetHelpers

section TopologicalHelpers

variable {J : Type*} {X : J → Type*} [∀ j, TopologicalSpace (X j)] (x : ∀ j, X j)

/-- The canonical continuous quotient map `Σ j, X j → WedgeSum x` sending `⟨j, y⟩` to
`incl x j y`. -/
def sigmaQuot : C(Σ j, X j, WedgeSum x) :=
  ⟨fun p ↦ incl x p.1 p.2, continuous_sigma fun j ↦ (incl x j).continuous⟩

/-- Explicit formula for `TauCeti.WedgeSum.sigmaQuot`. -/
theorem sigmaQuot_def :
    sigmaQuot x = ⟨fun p ↦ incl x p.1 p.2, continuous_sigma fun j ↦ (incl x j).continuous⟩ :=
  (rfl)

/-- Evaluating `sigmaQuot x` at `p : Σ j, X j` gives the wedge inclusion `incl x p.1 p.2`. -/
@[simp, grind =]
theorem sigmaQuot_apply (p : Σ j, X j) : sigmaQuot x p = incl x p.1 p.2 := (rfl)

/-- The wedge quotient map sends the basepoint set `sigmaBaseSet x` into `{base x}`. -/
theorem mapsTo_sigmaQuot_sigmaBaseSet :
    Set.MapsTo (sigmaQuot x) (sigmaBaseSet x) ({base x} : Set (WedgeSum x)) :=
  fun _ hp ↦ by simp [mem_sigmaBaseSet_iff.1 hp]

/-- The wedge quotient map sends `sigmaNbhdSet U` into the open wedge neighborhood
`Set.range (subtypeVal hxU)`. -/
theorem mapsTo_sigmaQuot_sigmaNbhdSet {U : ∀ j, Set (X j)} (hxU : ∀ j, x j ∈ U j) :
    Set.MapsTo (sigmaQuot x) (sigmaNbhdSet U) (Set.range (subtypeVal hxU)) :=
  fun _ hp ↦ by simpa using (incl_mem_range_subtypeVal_iff hxU).2 (mem_sigmaNbhdSet_iff.1 hp)

/-- The wedge quotient map sends `(sigmaBaseSet x)ᶜ` into `({base x})ᶜ`. -/
theorem mapsTo_sigmaQuot_compl_sigmaBaseSet :
    Set.MapsTo (sigmaQuot x) (sigmaBaseSet x)ᶜ ({base x} : Set (WedgeSum x))ᶜ :=
  fun _ hp hinc ↦ hp (mem_sigmaBaseSet_iff.2 (incl_eq_base_iff.1 (by simpa using hinc)))

/-- The basepoint subset `sigmaBaseSet x ⊆ Σ j, X j` is closed whenever every singleton `{x j}` is
closed in `X j`. -/
theorem isClosed_sigmaBaseSet (hclosed : ∀ j, IsClosed ({x j} : Set (X j))) :
    IsClosed (sigmaBaseSet x) := by
  rw [isClosed_sigma_iff]
  intro j
  convert hclosed j using 1
  ext y
  simp

/-- The neighborhood subset `sigmaNbhdSet U ⊆ Σ j, X j` is open whenever every `U j` is open in
`X j`. -/
theorem isOpen_sigmaNbhdSet {U : ∀ j, Set (X j)} (hUo : ∀ j, IsOpen (U j)) :
    IsOpen (sigmaNbhdSet U) := by
  rw [isOpen_sigma_iff]
  intro j
  convert hUo j using 1
  ext y
  simp

/-- The singleton `{base x}` of the wedge point is closed in `WedgeSum x` whenever every basepoint
singleton `{x j}` is closed in `X j`. -/
theorem isClosed_singleton_base (hclosed : ∀ j, IsClosed ({x j} : Set (X j))) :
    IsClosed ({base x} : Set (WedgeSum x)) := by
  rw [isClosed_iff]
  intro j
  convert hclosed j using 1
  ext y
  simp

private lemma isOpen_sigma_fst_eq (j₀ : J) : IsOpen {p : Σ j, X j | p.1 = j₀} := by
  have heq : {p : Σ j, X j | p.1 = j₀} = Sigma.mk j₀ '' Set.univ := by
    ext ⟨j, y⟩
    simp [eq_comm]
  exact heq ▸ isOpenMap_sigmaMk _ isOpen_univ

/-- When every `U j` is a neighborhood of `x j` that strong deformation retracts onto `{x j}`, the
inclusion `sigmaBaseSet x ↪ sigmaNbhdSet U` is a homotopy equivalence. -/
def sigmaBaseSetHomotopyEquivNbhdSet {U : ∀ j, Set (X j)} (hxU : ∀ j, x j ∈ U j)
    (hU : ∀ j, Nonempty
      ((ContinuousMap.id (U j)).HomotopyRel (.const (U j) ⟨x j, hxU j⟩) {⟨x j, hxU j⟩})) :
    ContinuousMap.HomotopyEquiv ↥(sigmaBaseSet x) ↥(sigmaNbhdSet U) where
  toFun := ContinuousMap.inclusion (sigmaBaseSet_subset_sigmaNbhdSet x hxU)
  invFun :=
    ⟨fun p ↦ ⟨⟨p.val.1, x p.val.1⟩, mem_sigmaBaseSet_iff.2 rfl⟩,
      Continuous.subtype_mk
        (continuous_iff_continuousAt.2 fun p ↦ by
          have hloc : (fun q : ↥(sigmaNbhdSet U) ↦ (⟨q.val.1, x q.val.1⟩ : Σ j, X j)) =ᶠ[𝓝 p]
              fun _ ↦ ⟨p.val.1, x p.val.1⟩ := by
            have hopen : IsOpen {q : ↥(sigmaNbhdSet U) | q.val.1 = p.val.1} :=
              (isOpen_sigma_fst_eq p.val.1).preimage continuous_subtypeVal
            filter_upwards [hopen.mem_nhds rfl] with q hq
            exact congrArg (fun j ↦ (⟨j, x j⟩ : Σ j, X j)) hq
          exact continuousAt_const.congr hloc.symm) _⟩
  left_inv := by
    suffices hcomp : _ = ContinuousMap.id ↥(sigmaBaseSet x) from
      hcomp ▸ ContinuousMap.Homotopic.refl _
    refine ContinuousMap.ext fun z ↦ Subtype.ext ?_
    rcases z with ⟨⟨j, y⟩, hy⟩
    have hy' : y = x j := mem_sigmaBaseSet_iff.1 hy
    subst hy'
    rfl
  right_inv := by
    let H := fun j ↦ (hU j).some
    refine ⟨ContinuousMap.Homotopy.symm
      { toFun := fun tz ↦
          ⟨⟨tz.2.val.1, (H tz.2.val.1 (tz.1, ⟨tz.2.val.2,
            mem_sigmaNbhdSet_iff.1 tz.2.property⟩)).val⟩,
            mem_sigmaNbhdSet_iff.2
              (H tz.2.val.1 (tz.1, ⟨tz.2.val.2, mem_sigmaNbhdSet_iff.1 tz.2.property⟩)).property⟩
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          rw [continuous_iff_continuousAt]
          rintro ⟨t₀, ⟨⟨j₀, y₀⟩, hy₀⟩⟩
          let S₀ : Set (unitInterval × ↥(sigmaNbhdSet U)) := {tz | tz.2.val.1 = j₀}
          have hS₀ : IsOpen S₀ :=
            ((isOpen_sigma_fst_eq j₀).preimage continuous_subtypeVal).preimage continuous_snd
          let φ : S₀ → Σ j, X j := fun w ↦
            ⟨j₀, (H j₀ (w.val.1, ⟨w.property ▸ w.val.2.val.2, by
              rcases w with ⟨⟨t, ⟨⟨j, y⟩, hy⟩⟩, (hj : j = j₀)⟩
              subst hj
              exact mem_sigmaNbhdSet_iff.1 hy⟩)).val⟩
          have hφ : Continuous φ := by
            have harg : Continuous (fun w : S₀ ↦
                (w.val.1, (⟨w.property ▸ w.val.2.val.2, by
                  rcases w with ⟨⟨t, ⟨⟨j, y⟩, hy⟩⟩, (hj : j = j₀)⟩
                  subst hj
                  exact mem_sigmaNbhdSet_iff.1 hy⟩ : U j₀))) := by
              refine (continuous_fst.comp continuous_subtypeVal).prodMk
                (Continuous.subtype_mk ?_ _)
              let proj : {p : Σ j, X j // p.1 = j₀} → X j₀ := fun p ↦ p.property ▸ p.val.2
              have hproj : Continuous proj := by
                rw [continuous_def]
                intro O hO
                have h1 : IsOpen (Sigma.mk j₀ '' O : Set (Σ j, X j)) :=
                  isOpenMap_sigmaMk O hO
                convert h1.preimage continuous_subtypeVal using 1
                ext ⟨⟨j, y⟩, hj⟩
                subst hj
                simp [proj]
              exact hproj.comp (Continuous.subtype_mk
                (continuous_subtypeVal.comp (continuous_snd.comp continuous_subtypeVal))
                fun w : S₀ ↦ w.property)
            exact continuous_sigmaMk.comp
              (continuous_subtypeVal.comp ((H j₀).continuous.comp harg))
          have heq : (fun tz : unitInterval × ↥(sigmaNbhdSet U) ↦
              (⟨tz.2.val.1, (H tz.2.val.1
                (tz.1, ⟨tz.2.val.2, mem_sigmaNbhdSet_iff.1 tz.2.property⟩)).val⟩ : Σ j, X j)) ∘
                (Subtype.val : S₀ → _) = φ := by
            funext ⟨⟨t, ⟨⟨j, y⟩, hy⟩⟩, (hj : j = j₀)⟩
            subst hj
            rfl
          exact (hS₀.isOpenEmbedding_subtypeVal.continuousAt_iff
            (x := ⟨(t₀, ⟨⟨j₀, y₀⟩, hy₀⟩), rfl⟩)).mp (heq ▸ hφ.continuousAt)
        map_zero_left := fun ⟨⟨j, y⟩, hy⟩ ↦ Subtype.ext (Sigma.ext rfl (heq_of_eq <|
          congrArg Subtype.val ((H j).apply_zero ⟨y, mem_sigmaNbhdSet_iff.1 hy⟩)))
        map_one_left := fun ⟨⟨j, y⟩, hy⟩ ↦ Subtype.ext (Sigma.ext rfl (heq_of_eq <|
          congrArg Subtype.val ((H j).apply_one ⟨y, mem_sigmaNbhdSet_iff.1 hy⟩))) }⟩

/-- The forward map of `sigmaBaseSetHomotopyEquivNbhdSet` acts as the identity on underlying points
of `Σ j, X j`. -/
@[simp]
theorem sigmaBaseSetHomotopyEquivNbhdSet_toFun_val {U : ∀ j, Set (X j)} (hxU : ∀ j, x j ∈ U j)
    (hU : ∀ j, Nonempty
      ((ContinuousMap.id (U j)).HomotopyRel (.const (U j) ⟨x j, hxU j⟩) {⟨x j, hxU j⟩}))
    (p : ↥(sigmaBaseSet x)) :
    ((sigmaBaseSetHomotopyEquivNbhdSet x hxU hU).toFun p : Σ j, X j) = p.val :=
  (rfl)

private lemma exists_nonbase_preimage (w : ↥(({base x} : Set (WedgeSum x))ᶜ)) :
    ∃ p : Σ j, X j, p.2 ≠ x p.1 ∧ incl x p.1 p.2 = w.val := by
  rcases w with ⟨w, hw⟩
  induction w using ind with
  | base => exact (hw rfl).elim
  | incl j y =>
    refine ⟨⟨j, y⟩, fun (hy : y = x j) ↦ hw ?_, rfl⟩
    rw [Set.mem_singleton_iff, hy, incl_apply_self]

/-- When every singleton `{x j}` is closed in `X j`, the wedge quotient restricts to a
homeomorphism `(sigmaBaseSet x)ᶜ ≃ₜ ({base x})ᶜ`. -/
def complSigmaBaseSetHomeomorph (hclosed : ∀ j, IsClosed ({x j} : Set (X j))) :
    ↥((sigmaBaseSet x)ᶜ) ≃ₜ ↥(({base x} : Set (WedgeSum x))ᶜ) where
  toFun p := ⟨incl x p.val.1 p.val.2,
    fun h ↦ p.property (mem_sigmaBaseSet_iff.2 (incl_eq_base_iff.1 h))⟩
  invFun w := ⟨Classical.choose (exists_nonbase_preimage x w),
    fun h ↦ (Classical.choose_spec (exists_nonbase_preimage x w)).1 (mem_sigmaBaseSet_iff.1 h)⟩
  left_inv p := by
    have hspec := Classical.choose_spec (exists_nonbase_preimage x
      ⟨incl x p.val.1 p.val.2, fun h ↦ p.property (mem_sigmaBaseSet_iff.2 (incl_eq_base_iff.1 h))⟩)
    apply Subtype.ext
    rcases incl_eq_incl_iff.1 hspec.2 with ⟨hq, _⟩ | hqp
    · exact (hspec.1 hq).elim
    · exact hqp
  right_inv w := Subtype.ext (Classical.choose_spec (exists_nonbase_preimage x w)).2
  continuous_toFun :=
    ((sigmaQuot x).continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := by
    rw [continuous_def]
    intro O hO
    have hO_amb : IsOpen (Subtype.val '' O : Set (Σ j, X j)) :=
      (isClosed_sigmaBaseSet x hclosed).isOpen_compl.isOpenMap_subtypeVal O hO
    let S : Set (WedgeSum x) := (fun p : Σ j, X j ↦ incl x p.1 p.2) '' (Subtype.val '' O)
    have hS_open : IsOpen S := by
      rw [isOpen_iff]
      intro k
      have hpre : incl x k ⁻¹' S = Sigma.mk k ⁻¹' (Subtype.val '' O) := by
        ext y
        simp only [S, Set.mem_preimage, Set.mem_image]
        constructor
        · rintro ⟨p, ⟨⟨q, hq_ne⟩, hqO, rfl⟩, hinc⟩
          rcases incl_eq_incl_iff.1 hinc with ⟨hq_eq, _⟩ | hq_eq
          · exact (hq_ne (mem_sigmaBaseSet_iff.2 hq_eq)).elim
          · rw [← hq_eq]
            exact ⟨⟨q, hq_ne⟩, hqO, rfl⟩
        · rintro ⟨⟨q, hq_ne⟩, hqO, hqy⟩
          exact ⟨⟨k, y⟩, ⟨⟨q, hq_ne⟩, hqO, hqy⟩, rfl⟩
      rw [hpre]
      exact hO_amb.preimage continuous_sigmaMk
    convert hS_open.preimage (continuous_subtypeVal :
      Continuous (Subtype.val : ↥(({base x} : Set (WedgeSum x))ᶜ) → WedgeSum x)) using 1
    ext w
    let spec := Classical.choose_spec (exists_nonbase_preimage x w)
    change (⟨Classical.choose (exists_nonbase_preimage x w),
      fun h ↦ spec.1 (mem_sigmaBaseSet_iff.1 h)⟩ : ↥((sigmaBaseSet x)ᶜ)) ∈ O ↔ w.val ∈ S
    constructor
    · intro hwO
      exact ⟨_, ⟨_, hwO, rfl⟩, spec.2⟩
    · rintro ⟨_, ⟨q, hqO, rfl⟩, hinc⟩
      have hq_eq : q = ⟨Classical.choose (exists_nonbase_preimage x w),
          fun h ↦ spec.1 (mem_sigmaBaseSet_iff.1 h)⟩ := by
        apply Subtype.ext
        rcases incl_eq_incl_iff.1 (hinc.trans spec.2.symm) with ⟨hq0, _⟩ | hq1
        · exact (q.property (mem_sigmaBaseSet_iff.2 hq0)).elim
        · exact hq1
      exact hq_eq ▸ hqO

/-- On underlying points, `complSigmaBaseSetHomeomorph` sends `p` to `incl x p.1.1 p.1.2`. -/
@[simp]
theorem complSigmaBaseSetHomeomorph_apply_val (hclosed : ∀ j, IsClosed ({x j} : Set (X j)))
    (p : ↥((sigmaBaseSet x)ᶜ)) :
    (complSigmaBaseSetHomeomorph x hclosed p : WedgeSum x) = incl x p.val.1 p.val.2 :=
  (rfl)

end TopologicalHelpers

section TopPairHelpers

variable {J : Type w} {X : J → Type w} [∀ j, TopologicalSpace (X j)] (x : ∀ j, X j)

/-- Excising the closed basepoint sets turns the wedge quotient map `sigmaQuot x` into an
isomorphism of topological pairs
`((sigmaBaseSet x)ᶜ, (sigmaBaseSet x)ᶜ ∩ sigmaNbhdSet U) ⟶ (({base x})ᶜ, ({base x})ᶜ ∩ V)`. -/
theorem isIso_interPairMap_sigmaQuot
    (hclosed : ∀ j, IsClosed ({x j} : Set (X j)))
    {U : ∀ j, Set (X j)} (hxU : ∀ j, x j ∈ U j)
    (hqAc : Set.MapsTo (TopCat.ofHom (sigmaQuot x))
      ((sigmaBaseSet x : Set (TopCat.of (Σ j, X j)))ᶜ)
      (({base x} : Set (TopCat.of (WedgeSum x)))ᶜ) :=
      mapsTo_sigmaQuot_compl_sigmaBaseSet x)
    (hqU : Set.MapsTo (TopCat.ofHom (sigmaQuot x))
      (sigmaNbhdSet U : Set (TopCat.of (Σ j, X j)))
      (Set.range (subtypeVal hxU) : Set (TopCat.of (WedgeSum x))) :=
      mapsTo_sigmaQuot_sigmaNbhdSet x hxU) :
    IsIso (TopPair.interPairMap (TopCat.ofHom (sigmaQuot x)) hqAc hqU) := by
  let q_exc := TopPair.interPairMap (TopCat.ofHom (sigmaQuot x)) hqAc hqU
  have hq_exc_fst : TopPair.Hom.fst q_exc =
      (TopCat.isoOfHomeo (complSigmaBaseSetHomeomorph x hclosed)).hom := by
    ext p
    exact Subtype.ext (TopPair.interPairMap_fst_apply (TopCat.ofHom (sigmaQuot x)) hqAc hqU p)
  have : IsIso (TopPair.Hom.fst q_exc) := by
    rw [hq_exc_fst]
    infer_instance
  have hq_exc_surj : Function.Surjective (TopPair.Hom.snd q_exc) := by
    rintro ⟨⟨w, hwB⟩, hwV⟩
    obtain ⟨p, hp⟩ := (complSigmaBaseSetHomeomorph x hclosed).surjective ⟨w, hwB⟩
    have hpw : incl x p.val.1 p.val.2 = w := congrArg Subtype.val hp
    have hpU : p.val ∈ sigmaNbhdSet U :=
      mem_sigmaNbhdSet_iff.2 ((incl_mem_range_subtypeVal_iff hxU).1 (hpw ▸ hwV))
    refine ⟨⟨p, hpU⟩, Subtype.ext (Subtype.ext ?_)⟩
    exact (TopPair.interPairMap_snd_apply (TopCat.ofHom (sigmaQuot x)) hqAc hqU ⟨p, hpU⟩).trans
      hpw
  exact TopPair.isIso_of_isIso_fst_of_surjective_snd q_exc hq_exc_surj

/-- The `j`-th summand inclusion `TopCat.sigmaι` sends `{x j}` into `sigmaBaseSet x`. -/
theorem mapsTo_sigmaι_sigmaBaseSet (j : J) :
    Set.MapsTo (TopCat.sigmaι (fun k ↦ TopCat.of (X k)) j)
      ({x j} : Set (TopCat.of (X j))) (sigmaBaseSet x : Set (TopCat.of (Σ k, X k))) :=
  fun _ hy ↦ mem_sigmaBaseSet_iff.2 (Set.mem_singleton_iff.1 hy)

/-- The canonical isomorphism of topological pairs identifying the coproduct pair
`∐ j, (X j, {x j})` with `(Σ j, X j, sigmaBaseSet x)`. -/
def sigmaPairToBaseSetPair :
    TopPair.sigma (fun j ↦ TopPair.ofSubset ({x j} : Set (TopCat.of (X j)))) ⟶
      TopPair.ofSubset (X := TopCat.of (Σ j, X j)) (sigmaBaseSet x) :=
  TopPair.ofHom (𝟙 (TopCat.of (Σ j, X j)))
    (TopCat.ofHom ⟨fun p ↦ ⟨⟨p.1, p.2.val⟩, mem_sigmaBaseSet_iff.2 p.2.property⟩,
      Continuous.subtype_mk
        (continuous_sigma fun j ↦
          (continuous_sigmaMk (i := j) : Continuous (Sigma.mk j : X j → Σ j, X j)).comp
            continuous_subtypeVal) _⟩)
    (by
      ext ⟨j, ⟨y, hy⟩⟩
      rfl)

/-- On ambient points, `sigmaPairToBaseSetPair` is the identity on `Σ j, X j`. -/
@[simp]
theorem sigmaPairToBaseSetPair_fst_apply
    (p : (TopPair.sigma (fun j ↦ TopPair.ofSubset ({x j} : Set (TopCat.of (X j))))).fst) :
    TopPair.Hom.fst (sigmaPairToBaseSetPair x) p = p :=
  (rfl)

/-- The subspace component of `sigmaPairToBaseSetPair` sends `⟨j, ⟨y, hy⟩⟩` to `⟨j, y⟩` inside
`sigmaBaseSet x`. -/
@[simp]
theorem sigmaPairToBaseSetPair_snd_apply
    (p : (TopPair.sigma (fun j ↦ TopPair.ofSubset ({x j} : Set (TopCat.of (X j))))).snd) :
    (TopPair.Hom.snd (sigmaPairToBaseSetPair x) p).val = ⟨p.1, p.2.val⟩ :=
  (rfl)

/-- `sigmaPairToBaseSetPair x` is an isomorphism in `TopPair`. -/
theorem isIso_sigmaPairToBaseSetPair : IsIso (sigmaPairToBaseSetPair x) := by
  have : IsIso (TopPair.Hom.fst (sigmaPairToBaseSetPair x)) :=
    inferInstanceAs (IsIso (𝟙 (TopCat.of (Σ j, X j))))
  have hsurj : Function.Surjective (TopPair.Hom.snd (sigmaPairToBaseSetPair x)) :=
    fun ⟨⟨j, y⟩, hy⟩ ↦ ⟨⟨j, ⟨y, mem_sigmaBaseSet_iff.1 hy⟩⟩, rfl⟩
  exact TopPair.isIso_of_isIso_fst_of_surjective_snd (sigmaPairToBaseSetPair x) hsurj

/-- Composing the `j`-th coproduct inclusion into `TopPair.sigma` with `sigmaPairToBaseSetPair`
recovers the pair map `(X j, {x j}) ⟶ (Σ j, X j, sigmaBaseSet x)` induced by `TopCat.sigmaι`. -/
@[reassoc]
theorem sigmaι_comp_sigmaPairToBaseSetPair (j : J)
    (hmaps : Set.MapsTo (TopCat.sigmaι (fun k ↦ TopCat.of (X k)) j)
      ({x j} : Set (TopCat.of (X j))) (sigmaBaseSet x : Set (TopCat.of (Σ k, X k))) :=
      mapsTo_sigmaι_sigmaBaseSet x j) :
    TopPair.sigmaι (fun k ↦ TopPair.ofSubset ({x k} : Set (TopCat.of (X k)))) j ≫
        sigmaPairToBaseSetPair x =
      TopPair.ofSubsetMap (TopCat.sigmaι (fun k ↦ TopCat.of (X k)) j) hmaps := by
  apply TopPair.hom_ext_of_fst
  ext y
  simp only [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
    sigmaPairToBaseSetPair_fst_apply, TopPair.ofSubsetMap_fst_apply]
  rfl

end TopPairHelpers

section Additivity

variable {J : Type w} {X : J → Type w} [∀ j, TopologicalSpace (X j)] (x : ∀ j, X j)

private abbrev sigmaSpace (X : J → Type w) [∀ j, TopologicalSpace (X j)] : TopCat.{w} :=
  TopCat.of (Σ j, X j)

private abbrev wedgeQuotMap : sigmaSpace X ⟶ TopCat.of (WedgeSum x) :=
  TopCat.ofHom (sigmaQuot x)

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)

/-- Given an inclusion `B ⊆ N` of subsets of `Y : TopCat` that is a homotopy equivalence of
subspaces, the induced map `(Y, B) ⟶ (Y, N)` induces isomorphisms on relative homology. -/
private lemma isIso_singularHomologyMap_ofSubset_of_homotopyEquiv
    {Y : TopCat.{w}} {B N : Set Y} (hBN : Set.MapsTo (𝟙 Y) B N)
    (e : ContinuousMap.HomotopyEquiv ↥B ↥N)
    (he : ∀ b : ↥B, (e.toFun b : Y) = b.val) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 Y) hBN) R n) := by
  let f := TopPair.ofSubsetMap (𝟙 Y) hBN
  have hfst (k : ℕ) : IsIso (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst f)) R k) := by
    have hf1 : TopPair.Hom.fst f = 𝟙 Y := TopPair.ofSubsetMap_fst (𝟙 Y) hBN
    have hf_iso : IsIso (TopPair.Hom.fst f) := hf1 ▸ inferInstanceAs (IsIso (𝟙 Y))
    exact (((singularHomologyFunctor C k).obj R).map_isIso (TopPair.Hom.fst f) : _)
  have hsnd (k : ℕ) : IsIso (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd f)) R k) := by
    have hf2 : TopPair.Hom.snd f = (TopCat.ofHom e.toFun :
        (TopPair.ofSubset B).snd ⟶ (TopPair.ofSubset N).snd) := by
      ext b
      exact Subtype.ext ((TopPair.ofSubsetMap_snd_apply (𝟙 Y) hBN b).trans (he b).symm)
    have hiso : IsIso (((singularHomologyFunctor C k).obj R).map (TopCat.ofHom e.toFun)) := by
      rw [← e.singularHomologyIso_hom R k]
      infer_instance
    rw [hf2]
    exact hiso
  exact TopPair.isIso_singularHomologyMap_of_isIso R f n (hfst n) (hsnd n)
    (fun k _ ↦ hfst k) (fun k _ ↦ hsnd k)

/-- By excision off the closed basepoint sets, `wedgeQuotMap` induces isomorphisms
`H_n(Σ j, X j, Σ j, U j; R) ≅ H_n(WedgeSum x, ⋁ j, U j; R)`. -/
private lemma isIso_singularHomologyMap_wedgeQuot_nbhd
    (hclosed : ∀ j, IsClosed ({x j} : Set (X j)))
    {U : ∀ j, Set (X j)} (hUo : ∀ j, IsOpen (U j)) (hxU : ∀ j, x j ∈ U j) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap
      (TopPair.ofSubsetMap (wedgeQuotMap x) (B := sigmaNbhdSet U)
        (B' := (Set.range (subtypeVal hxU) : Set (TopCat.of (WedgeSum x))))
        (mapsTo_sigmaQuot_sigmaNbhdSet x hxU)) R n) := by
  let W : TopCat.{w} := TopCat.of (WedgeSum x)
  let Bw : Set W := ({base x} : Set (WedgeSum x))
  let Vw : Set W := Set.range (subtypeVal hxU)
  let As : Set (sigmaSpace X) := sigmaBaseSet x
  let Us : Set (sigmaSpace X) := sigmaNbhdSet U
  have hqU : Set.MapsTo (wedgeQuotMap x) Us Vw := mapsTo_sigmaQuot_sigmaNbhdSet x hxU
  have hqAc : Set.MapsTo (wedgeQuotMap x) Asᶜ Bwᶜ := mapsTo_sigmaQuot_compl_sigmaBaseSet x
  have hexc_SX : IsIso (TopPair.singularHomologyMap (TopPair.excisionMap Asᶜ Us) R n) :=
    TopPair.isIso_singularHomologyMap_excisionMap_compl R Us As
      ((isClosed_sigmaBaseSet x hclosed).closure_eq.trans_subset
        ((sigmaBaseSet_subset_sigmaNbhdSet x hxU).trans_eq
          (isOpen_sigmaNbhdSet hUo).interior_eq.symm)) n
  have hexc_W : IsIso (TopPair.singularHomologyMap (TopPair.excisionMap Bwᶜ Vw) R n) :=
    TopPair.isIso_singularHomologyMap_excisionMap_compl R Vw Bw
      ((isClosed_singleton_base x hclosed).closure_eq.trans_subset
        ((Set.singleton_subset_iff.2 (base_mem_range_subtypeVal hxU)).trans_eq
          ((isOpenEmbedding_subtypeVal_iff hxU).2 hUo).isOpen_range.interior_eq.symm)) n
  let q_exc := TopPair.interPairMap (wedgeQuotMap x) hqAc hqU
  have : IsIso q_exc := isIso_interPairMap_sigmaQuot x hclosed hxU hqAc hqU
  have hq_exc_H : IsIso (TopPair.singularHomologyMap q_exc R n) :=
    (TopPair.toSSetPair ⋙ SSetPair.homologyFunctor R n).map_isIso q_exc
  have hsq_exc := congrArg (TopPair.singularHomologyMap · R n)
    (TopPair.interPairMap_comp_excisionMap (wedgeQuotMap x) hqAc hqU)
  simp only [TopPair.singularHomologyMap_comp] at hsq_exc
  exact IsIso.of_isIso_fac_left hsq_exc.symm

/-- Combining excision and strong deformation invariance, `wedgeQuotMap` induces isomorphisms
`H_n(Σ j, X j, Σ j, {x j}; R) ≅ H_n(WedgeSum x, {base x}; R)`. -/
private lemma isIso_singularHomologyMap_wedgeQuot_base
    (hclosed : ∀ j, IsClosed ({x j} : Set (X j)))
    (U : ∀ j, Set (X j)) (hUo : ∀ j, IsOpen (U j)) (hxU : ∀ j, x j ∈ U j)
    (hU : ∀ j, Nonempty
      ((ContinuousMap.id (U j)).HomotopyRel (.const (U j) ⟨x j, hxU j⟩) {⟨x j, hxU j⟩}))
    (n : ℕ) :
    IsIso (TopPair.singularHomologyMap
      (TopPair.ofSubsetMap (wedgeQuotMap x) (B := (sigmaBaseSet x : Set (sigmaSpace X)))
        (B' := ({base x} : Set (TopCat.of (WedgeSum x))))
        (mapsTo_sigmaQuot_sigmaBaseSet x))
      R n) := by
  let W : TopCat.{w} := TopCat.of (WedgeSum x)
  let Bw : Set W := ({base x} : Set (WedgeSum x))
  let Vw : Set W := Set.range (subtypeVal hxU)
  let As : Set (sigmaSpace X) := sigmaBaseSet x
  let Us : Set (sigmaSpace X) := sigmaNbhdSet U
  have hqA : Set.MapsTo (wedgeQuotMap x) As Bw := mapsTo_sigmaQuot_sigmaBaseSet x
  have hqU : Set.MapsTo (wedgeQuotMap x) Us Vw := mapsTo_sigmaQuot_sigmaNbhdSet x hxU
  have hAU : Set.MapsTo (𝟙 (sigmaSpace X)) As Us :=
    fun _ hp ↦ sigmaBaseSet_subset_sigmaNbhdSet x hxU hp
  have hBV : Set.MapsTo (𝟙 W) Bw Vw :=
    fun _ hp ↦ (Set.mem_singleton_iff.1 hp).symm ▸ base_mem_range_subtypeVal hxU
  have hq_UV := isIso_singularHomologyMap_wedgeQuot_nbhd x R hclosed hUo hxU n
  have hinc_SX : IsIso (TopPair.singularHomologyMap
      (TopPair.ofSubsetMap (𝟙 (sigmaSpace X)) hAU) R n) :=
    isIso_singularHomologyMap_ofSubset_of_homotopyEquiv R hAU
      (sigmaBaseSetHomotopyEquivNbhdSet x hxU hU)
      (sigmaBaseSetHomotopyEquivNbhdSet_toFun_val x hxU hU) n
  have hW_contr : ContractibleSpace (WedgeSum fun j ↦ (⟨x j, hxU j⟩ : U j)) :=
    contractibleSpace hU
  have hV_contr : ContractibleSpace ↥Vw :=
    (isEmbedding_subtypeVal hxU).toHomeomorph.symm.contractibleSpace
  have hinc_W : IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 W) hBV) R n) := by
    have hα : IsIso ((reducedSingularHomologyι R n).app W ≫
        (TopPair.ofSubset Bw).singularHomologyπ R n) :=
      isIso_reducedSingularHomologyι_comp_ofSubset_π R ({base x} : Set (WedgeSum x)) n
    have hβ : IsIso ((reducedSingularHomologyι R n).app W ≫
        (TopPair.ofSubset Vw).singularHomologyπ R n) :=
      isIso_reducedSingularHomologyι_comp_ofSubset_π R (Set.range (subtypeVal hxU)) n
    have hfac : ((reducedSingularHomologyι R n).app W ≫
          (TopPair.ofSubset Bw).singularHomologyπ R n) ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 W) hBV) R n =
        (reducedSingularHomologyι R n).app W ≫ (TopPair.ofSubset Vw).singularHomologyπ R n :=
      (Category.assoc _ _ _).trans (congrArg _
        (TopPair.singularHomologyπ_comp_singularHomologyMap_ofSubsetMap_id R hBV n))
    exact IsIso.of_isIso_fac_left hfac
  have hsq : TopPair.ofSubsetMap (wedgeQuotMap x) hqA ≫ TopPair.ofSubsetMap (𝟙 W) hBV =
      TopPair.ofSubsetMap (𝟙 (sigmaSpace X)) hAU ≫ TopPair.ofSubsetMap (wedgeQuotMap x) hqU :=
    TopPair.ofSubsetMap_comp_ofSubsetMap_eq hqA hBV hAU hqU
      ((Category.comp_id (wedgeQuotMap x)).trans (Category.id_comp (wedgeQuotMap x)).symm)
  have hsq_H := congrArg (TopPair.singularHomologyMap · R n) hsq
  simp only [TopPair.singularHomologyMap_comp] at hsq_H
  exact IsIso.of_isIso_fac_right hsq_H

variable [AB4OfSize.{w} C]

/-- Pair additivity for `(Σ j, X j, Σ j, {x j})`. -/
private lemma isIso_sigmaDesc_pair_baseSet (n : ℕ) :
    IsIso (Sigma.desc fun j : J ↦
      TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (TopCat.sigmaι (fun j ↦ TopCat.of (X j)) j)
          (mapsTo_sigmaι_sigmaBaseSet x j)) R n) := by
  let P : J → TopPair.{w} := fun j ↦ TopPair.ofSubset ({x j} : Set (TopCat.of (X j)))
  let Bpair : TopPair.{w} := TopPair.ofSubset (X := sigmaSpace X) (sigmaBaseSet x)
  let pair_ι : ∀ j, P j ⟶ Bpair := fun j ↦
    TopPair.ofSubsetMap (TopCat.sigmaι (fun j ↦ TopCat.of (X j)) j)
      (mapsTo_sigmaι_sigmaBaseSet x j)
  have : IsIso (sigmaPairToBaseSetPair x) := isIso_sigmaPairToBaseSetPair x
  have hc : IsColimit (Cofan.mk Bpair pair_ι) :=
    IsColimit.ofIsoColimit (TopPair.sigmaCofanIsColimit P)
      (Cofan.ext (asIso (sigmaPairToBaseSetPair x)) fun j ↦
        sigmaι_comp_sigmaPairToBaseSetPair x j (mapsTo_sigmaι_sigmaBaseSet x j))
  have : HasExactColimitsOfShape (Discrete J) C := inferInstance
  let hcolim_pair := TopPair.isColimitCofanSingularHomologyOfIsColimit C R n hc
  let addIso : (∐ fun j : J ↦ (P j).singularHomology R n) ≅ Bpair.singularHomology R n :=
    colimit.isoColimitCocone ⟨_, hcolim_pair⟩
  have haddIso_hom : addIso.hom =
      Sigma.desc (fun j ↦ TopPair.singularHomologyMap (pair_ι j) R n) := by
    ext j
    simp [addIso]
  rw [← haddIso_hom]
  infer_instance

/-- **Good wedge-sum additivity in reduced singular homology.** Let `C` be an abelian category with
exact `w`-small coproducts (`[AB4OfSize.{w} C]`), and let `(X j, x j)` (`j : J`) be a family of
pointed topological spaces such that every singleton `{x j}` is closed in `X j` and admits an open
neighborhood `U j` that strong deformation retracts onto `{x j}`. Then in every degree `n : ℕ` the
morphism `(∐ j, H̃_n(X j; R)) ⟶ H̃_n(WedgeSum x; R)` assembled from `WedgeSum.incl x j` is an
isomorphism in `C`. -/
theorem isIso_sigmaDesc_reducedSingularHomologyFunctor_map_incl
    (hclosed : ∀ j, IsClosed ({x j} : Set (X j)))
    (U : ∀ j, Set (X j)) (hUo : ∀ j, IsOpen (U j)) (hxU : ∀ j, x j ∈ U j)
    (hU : ∀ j, Nonempty
      ((ContinuousMap.id (U j)).HomotopyRel (.const (U j) ⟨x j, hxU j⟩) {⟨x j, hxU j⟩}))
    (n : ℕ) :
    IsIso (Sigma.desc (fun j : J ↦
      (reducedSingularHomologyFunctor R n).map (TopCat.ofHom (incl x j)))) := by
  have hqA := mapsTo_sigmaQuot_sigmaBaseSet x
  have hmaps := mapsTo_sigmaι_sigmaBaseSet x
  have hq_AB_H := isIso_singularHomologyMap_wedgeQuot_base x R hclosed U hUo hxU hU n
  have hadd_H := isIso_sigmaDesc_pair_baseSet x R n
  let η : ∀ j, (reducedSingularHomologyFunctor R n).obj (TopCat.of (X j)) ≅
      (TopPair.ofSubset ({x j} : Set (TopCat.of (X j)))).singularHomology R n :=
    fun j ↦ reducedSingularHomologyIsoOfSubsetSingleton R (x j) n
  let ηW := reducedSingularHomologyIsoOfSubsetSingleton R (base x) n
  let F₁ : J → C := fun j ↦ (reducedSingularHomologyFunctor R n).obj (TopCat.of (X j))
  let F₂ : J → C := fun j ↦
    (TopPair.ofSubset ({x j} : Set (TopCat.of (X j)))).singularHomology R n
  let coprodη_hom : (∐ F₁) ⟶ (∐ F₂) := Sigma.desc fun j ↦ (η j).hom ≫ Sigma.ι F₂ j
  let coprodη_inv : (∐ F₂) ⟶ (∐ F₁) := Sigma.desc fun j ↦ (η j).inv ≫ Sigma.ι F₁ j
  have : IsIso coprodη_hom :=
    ⟨coprodη_inv, by ext j; simp [coprodη_hom, coprodη_inv],
      by ext j; simp [coprodη_hom, coprodη_inv]⟩
  have htotal : Sigma.desc (fun j : J ↦
        (reducedSingularHomologyFunctor R n).map (TopCat.ofHom (incl x j))) ≫ ηW.hom =
      coprodη_hom ≫
        Sigma.desc (fun j ↦ TopPair.singularHomologyMap
          (TopPair.ofSubsetMap (TopCat.sigmaι (fun j ↦ TopCat.of (X j)) j) (hmaps j)) R n) ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap (wedgeQuotMap x) hqA) R n := by
    ext j
    have h1 := colimit.ι_desc (Cofan.mk (∐ F₂) fun j ↦ (η j).hom ≫ Sigma.ι F₂ j) ⟨j⟩
    dsimp only [Discrete.functor_obj_eq_as, Cofan.mk_pt, Cofan.mk_ι_app] at h1
    simp only [colimit.ι_desc_assoc, Discrete.functor_obj_eq_as, Cofan.mk_pt, Cofan.mk_ι_app,
      coprodη_hom]
    rw [reassoc_of% h1]
    simp only [colimit.ι_desc_assoc, Discrete.functor_obj_eq_as, Cofan.mk_pt, Cofan.mk_ι_app, η]
    rw [reducedSingularHomologyIsoOfSubsetSingleton_hom_naturality R (incl x j)
      (incl_apply_self j) n, ← TopPair.singularHomologyMap_comp]
    congr 2
    apply TopPair.hom_ext_of_fst
    rw [TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst,
      TopPair.ofSubsetMap_fst]
    exact TopCat.ext fun _ ↦ rfl
  exact IsIso.of_isIso_fac_right htotal

/-- **Bundled good wedge-sum additivity isomorphism** on reduced singular homology:
`H̃_n(WedgeSum x; R) ≅ ∐ j, H̃_n(X j; R)`, whose inverse is assembled from the summand inclusions
`TauCeti.WedgeSum.incl x j`. -/
def reducedSingularHomologyIso
    (hclosed : ∀ j, IsClosed ({x j} : Set (X j)))
    (U : ∀ j, Set (X j)) (hUo : ∀ j, IsOpen (U j)) (hxU : ∀ j, x j ∈ U j)
    (hU : ∀ j, Nonempty
      ((ContinuousMap.id (U j)).HomotopyRel (.const (U j) ⟨x j, hxU j⟩) {⟨x j, hxU j⟩}))
    (n : ℕ) :
    (reducedSingularHomologyFunctor R n).obj (TopCat.of (WedgeSum x)) ≅
      ∐ fun j : J ↦ (reducedSingularHomologyFunctor R n).obj (TopCat.of (X j)) :=
  (@asIso _ _ _ _
    (Sigma.desc (fun j : J ↦
      (reducedSingularHomologyFunctor R n).map (TopCat.ofHom (incl x j))))
    (isIso_sigmaDesc_reducedSingularHomologyFunctor_map_incl x R hclosed U hUo hxU hU n)).symm

/-- The inverse of `TauCeti.WedgeSum.reducedSingularHomologyIso` is the coproduct map of
summand inclusions. -/
@[simp]
theorem reducedSingularHomologyIso_inv
    (hclosed : ∀ j, IsClosed ({x j} : Set (X j)))
    (U : ∀ j, Set (X j)) (hUo : ∀ j, IsOpen (U j)) (hxU : ∀ j, x j ∈ U j)
    (hU : ∀ j, Nonempty
      ((ContinuousMap.id (U j)).HomotopyRel (.const (U j) ⟨x j, hxU j⟩) {⟨x j, hxU j⟩}))
    (n : ℕ) :
    (reducedSingularHomologyIso x R hclosed U hUo hxU hU n).inv =
      Sigma.desc (fun j : J ↦
        (reducedSingularHomologyFunctor R n).map (TopCat.ofHom (incl x j))) := by
  have := isIso_sigmaDesc_reducedSingularHomologyFunctor_map_incl x R hclosed U hUo hxU hU n
  rw [reducedSingularHomologyIso, Iso.symm_inv]
  exact asIso_hom _

/-- Precomposing `(TauCeti.WedgeSum.reducedSingularHomologyIso).inv` with the `j`-th coproduct
injection recovers `H̃_n(incl x j; R)`. -/
@[reassoc]
theorem ι_reducedSingularHomologyIso_inv
    (hclosed : ∀ j, IsClosed ({x j} : Set (X j)))
    (U : ∀ j, Set (X j)) (hUo : ∀ j, IsOpen (U j)) (hxU : ∀ j, x j ∈ U j)
    (hU : ∀ j, Nonempty
      ((ContinuousMap.id (U j)).HomotopyRel (.const (U j) ⟨x j, hxU j⟩) {⟨x j, hxU j⟩}))
    (n : ℕ) (j : J) :
    Sigma.ι (fun j : J ↦ (reducedSingularHomologyFunctor R n).obj (TopCat.of (X j))) j ≫
        (reducedSingularHomologyIso x R hclosed U hUo hxU hU n).inv =
      (reducedSingularHomologyFunctor R n).map (TopCat.ofHom (incl x j)) := by
  rw [reducedSingularHomologyIso_inv, colimit.ι_desc, Cofan.mk_ι_app]

/-- Composing `H̃_n(incl x j; R)` with `(TauCeti.WedgeSum.reducedSingularHomologyIso).hom` gives
the `j`-th coproduct injection. -/
@[reassoc (attr := simp)]
theorem incl_reducedSingularHomologyIso_hom
    (hclosed : ∀ j, IsClosed ({x j} : Set (X j)))
    (U : ∀ j, Set (X j)) (hUo : ∀ j, IsOpen (U j)) (hxU : ∀ j, x j ∈ U j)
    (hU : ∀ j, Nonempty
      ((ContinuousMap.id (U j)).HomotopyRel (.const (U j) ⟨x j, hxU j⟩) {⟨x j, hxU j⟩}))
    (n : ℕ) (j : J) :
    (reducedSingularHomologyFunctor R n).map (TopCat.ofHom (incl x j)) ≫
        (reducedSingularHomologyIso x R hclosed U hUo hxU hU n).hom =
      Sigma.ι (fun j : J ↦ (reducedSingularHomologyFunctor R n).obj (TopCat.of (X j))) j := by
  rw [← Iso.eq_comp_inv, ι_reducedSingularHomologyIso_inv]

end Additivity

end WedgeSum

end TauCeti
