/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Duality.HurewiczWhitehead
public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Topology.Category.TopCat.Opens
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Naturality
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.OrderedChainComplex
public import TauCeti.AlgebraicTopology.Singular.Reduced

import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.TotalComplexSymmetry
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
import Mathlib.Order.RelClasses
import Mathlib.Topology.Homotopy.HomotopyGroup
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.Algebra.Homology.Embedding.ExtendHomology.Basic
import TauCeti.Algebra.Homology.HomologicalComplex.QuasiIso
import TauCeti.Algebra.Homology.TotalComplex.Basic
import TauCeti.AlgebraicTopology.Singular.Cech.Map
import TauCeti.AlgebraicTopology.Singular.Cech.OrderedQuasiIso
import TauCeti.AlgebraicTopology.Singular.Contractible

/-!
# The Natural Homological Nerve Theorem for `k`-Acyclic, `k`-Connected, and Good Open Covers

This module proves the natural homological nerve theorem over an arbitrary coefficient ring `R` for
`k`-acyclic, `k`-connected, acyclic, and good (contractible-intersection) open covers.

Given an open cover `U : ι → TopologicalSpace.Opens X` of `X` by nonempty open sets whose nonempty
finite intersections `U_s = ⋂ i ∈ s, U i` have vanishing reduced singular homology with
`R`-coefficients in degrees `q ≤ k` (in particular, `k`-connected or contractible intersections), we
construct a canonical isomorphism `H_n(|openCoverNerve U hU|; R) ≅ H_n(X; R)` for every `n ≤ k` via
the Čech–singular double complex zig-zag:
1. `TauCeti.cechTotalAugmentation` gives a quasi-isomorphism `Tot(C_*(U)) ⟶ C_*(X; R)`.
2. Degree-zero singular augmentation on each finite intersection induces a bicomplex morphism
   `C_*(U) ⟶ L` to the row-zero nerve bicomplex `L`, which induces isomorphisms on column homology
   in degrees `q ≤ k` by `k`-acyclicity and AB4 exactness of coproducts in `ModuleCat R`, hence
   induces isomorphisms on total homology in degrees `n ≤ k` by degree-bounded four-lemma induction
   along the row-zero short exact sequence of the transposed double complex.
3. `Tot(L)` is canonically isomorphic to `TauCeti.orderedSimplicialChainComplex`, whose homology
   identifies with the singular homology of the geometric realization via
   `TauCeti.orderedSimplicialHomologyIsoSingularHomology`.

Every arrow in the zig-zag is natural under continuous maps `f : X ⟶ Y` carrying `U i` into `V i`,
yielding exact naturality for `k`-acyclic, `k`-connected, acyclic, and good open covers, together
with order-free wrappers for `AbstractSimplicialComplex.nerve U hU` and unions `⋃ i, U i` in an
ambient space.

## Main declarations

- `AbstractSimplicialComplex.openCoverNerve`, `AbstractSimplicialComplex.openCoverNerveInclusion`:
  the nerve abstract simplicial complex of a family of nonempty open sets in `Opens X`.
- `AbstractSimplicialComplex.orderedSimplicialHomologyIsoSingularHomology_hom_naturality`:
  naturality of `TauCeti.orderedSimplicialHomologyIsoSingularHomology` under simplexwise strictly
  monotone simplicial maps.
- `AbstractSimplicialComplex.isNConnected_of_contractibleSpace`,
  `AbstractSimplicialComplex.isZero_reducedSingularHomology_of_isNConnected`:
  contractibility implies `k`-connectedness, and Hurewicz vanishing in reduced singular homology.
- `AbstractSimplicialComplex.nerveHomologyIsoOfKAcyclic`,
  `AbstractSimplicialComplex.nerveHomologyIsoOfKAcyclic_hom_naturality`,
  `AbstractSimplicialComplex.nerveHomologyIsoOfKConnected`,
  `AbstractSimplicialComplex.nerveHomologyIsoOfKConnected_hom_naturality`:
  the natural homological nerve theorems in degrees `n ≤ k` for `k`-acyclic and `k`-connected open
  covers.
- `AbstractSimplicialComplex.nerveHomologyIsoOfAcyclic`,
  `AbstractSimplicialComplex.nerveHomologyIsoOfAcyclic_hom_naturality`,
  `AbstractSimplicialComplex.nerveHomologyIso`,
  `AbstractSimplicialComplex.nerveHomologyIso_hom_naturality`:
  the natural homological nerve theorems in all degrees for acyclic and good open covers.
- `AbstractSimplicialComplex.isIso_singularHomology_map_nerveInclusion_of_isIso`,
  `AbstractSimplicialComplex.isIso_singularHomology_map_nerveInclusion_of_homotopyEquiv`:
  functorial isomorphism criteria for nerve inclusions.
- `AbstractSimplicialComplex.nerveHomologyIsoUnion`,
  `AbstractSimplicialComplex.nerveHomologyIsoUnion_hom_naturality`,
  `AbstractSimplicialComplex.isZero_singularHomology_nerve_of_isZero_union`:
  order-free nerve theorem and naturality for `AbstractSimplicialComplex.nerve` and unions of good
  open families in an ambient space.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicTopology
open scoped Finset Simplicial

universe u

namespace AbstractSimplicialComplex

/-! ### Nerves of open covers -/

section NerveDefs

variable {X Y : TopCat.{u}} {ι : Type u}

private lemma opens_finset_inf_mono {U : ι → Opens X} {τ σ : Finset ι} (hτσ : τ ⊆ σ) :
    ((σ.inf U : Opens X) : Set X) ⊆ ((τ.inf U : Opens X) : Set X) :=
  Finset.inf_mono (f := U) hτσ

private lemma opens_finset_inf_mapsTo {U : ι → Opens X} {V : ι → Opens Y} {f : X ⟶ Y}
    (hf : ∀ i, Set.MapsTo f (U i) (V i)) (s : Finset ι) :
    Set.MapsTo f ((s.inf U : Opens X) : Set X) ((s.inf V : Opens Y) : Set Y) := fun x hx ↦ by
  rw [Opens.coe_finset_inf] at hx ⊢
  simp only [Finset.inf_eq_iInf, Set.iInf_eq_iInter, Set.mem_iInter, Function.comp_apply] at hx ⊢
  exact fun i hi ↦ hf i (hx i hi)

/-- The nerve of a family `U : ι → Opens X` of nonempty open subsets: a finite set `σ` of indices
is a face if and only if `σ` is nonempty and the intersection `⋂ i ∈ σ, U i` is nonempty. -/
def openCoverNerve (U : ι → Opens X) (hU : ∀ i, ((U i : Opens X) : Set X).Nonempty) :
    AbstractSimplicialComplex ι where
  faces := {σ | σ.Nonempty ∧ ((σ.inf U : Opens X) : Set X).Nonempty}
  isRelLowerSet_faces := fun _ ⟨hσ, hne⟩ ↦
    ⟨hσ, fun _ hτσ hτ ↦ ⟨hτ, hne.mono (opens_finset_inf_mono hτσ)⟩⟩
  singleton_mem i := ⟨Finset.singleton_nonempty i, by simpa using hU i⟩

/-- Definitional unfolding of `AbstractSimplicialComplex.openCoverNerve`. -/
theorem openCoverNerve_def (U : ι → Opens X) (hU : ∀ i, ((U i : Opens X) : Set X).Nonempty) :
    (openCoverNerve U hU).faces = {σ | σ.Nonempty ∧ ((σ.inf U : Opens X) : Set X).Nonempty} := by
  rfl

@[simp]
theorem mem_openCoverNerve {U : ι → Opens X} {hU : ∀ i, ((U i : Opens X) : Set X).Nonempty}
    {σ : Finset ι} :
    σ ∈ openCoverNerve U hU ↔ σ.Nonempty ∧ ((σ.inf U : Opens X) : Set X).Nonempty :=
  Iff.rfl

/-- A map of spaces carrying each `U i` into `V i` induces an inclusion of nerves. -/
theorem openCoverNerve_le (U : ι → Opens X) (hU : ∀ i, ((U i : Opens X) : Set X).Nonempty)
    (V : ι → Opens Y) (hV : ∀ i, ((V i : Opens Y) : Set Y).Nonempty)
    (f : X ⟶ Y) (hf : ∀ i, Set.MapsTo f (U i) (V i)) :
    openCoverNerve U hU ≤ openCoverNerve V hV := fun σ hσ ↦
  let ⟨hneσ, x, hx⟩ := (mem_openCoverNerve (U := U) (hU := hU)).mp hσ
  (mem_openCoverNerve (U := V) (hU := hV)).mpr ⟨hneσ, f x, opens_finset_inf_mapsTo hf σ hx⟩

/-- The simplicial inclusion of nerves induced by a map of indexed open families. -/
def openCoverNerveInclusion [DecidableEq ι] (U : ι → Opens X)
    (hU : ∀ i, ((U i : Opens X) : Set X).Nonempty)
    (V : ι → Opens Y) (hV : ∀ i, ((V i : Opens Y) : Set Y).Nonempty)
    (f : X ⟶ Y) (hf : ∀ i, Set.MapsTo f (U i) (V i)) :
    PreAbstractSimplicialComplex.SimplicialMap
      (openCoverNerve U hU).toPreAbstractSimplicialComplex
      (openCoverNerve V hV).toPreAbstractSimplicialComplex :=
  PreAbstractSimplicialComplex.SimplicialMap.inclusion (openCoverNerve_le U hU V hV f hf)

@[simp]
theorem coe_openCoverNerveInclusion [DecidableEq ι] (U : ι → Opens X)
    (hU : ∀ i, ((U i : Opens X) : Set X).Nonempty)
    (V : ι → Opens Y) (hV : ∀ i, ((V i : Opens Y) : Set Y).Nonempty)
    (f : X ⟶ Y) (hf : ∀ i, Set.MapsTo f (U i) (V i)) :
    ⇑(openCoverNerveInclusion U hU V hV f hf) = id :=
  PreAbstractSimplicialComplex.SimplicialMap.coe_inclusion _

end NerveDefs

/-! ### Naturality of ordered simplicial homology versus singular homology -/

section SimplicialNaturality

/-- **Naturality of ordered simplicial homology with singular homology.** For a simplicial map `g`
that is strictly increasing on every cell, `TauCeti.orderedSimplicialHomologyIsoSingularHomology`
intertwines the induced map on ordered simplicial homology with the singular homology map of
`g.realizationMap`. -/
@[reassoc]
theorem orderedSimplicialHomologyIsoSingularHomology_hom_naturality
    {ι κ : Type u} [LinearOrder ι] [LinearOrder κ]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    (g : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (_hg : ∀ n (c : RealizationCell K n), StrictMonoOn g (↑c.val.val : Set ι))
    (R : Type u) [Ring R] (n : ℕ) :
    HomologicalComplex.homologyMap (TauCeti.orderedSimplicialChainComplexMap R g) n ≫
        (TauCeti.orderedSimplicialHomologyIsoSingularHomology L R n).hom =
      (TauCeti.orderedSimplicialHomologyIsoSingularHomology K R n).hom ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
          (TopCat.ofHom g.realizationMap) :=
  (g.isSimplicialApproximation_realizationMap_iff.mpr rfl
    : g.IsSimplicialApproximation g.realizationMap
  ).orderedSimplicialHomologyIsoSingularHomology_hom_naturality R n

end SimplicialNaturality

/-! ### The Čech–nerve double complex machinery -/

section NerveMachinery

variable {X Y : TopCat.{u}} {ι : Type u} (R : Type u) [Ring R]

private lemma isIso_homologyMap_of_quasiIso {K L : ChainComplex (ModuleCat.{u} R) ℕ}
    (φ : K ⟶ L) (h : QuasiIso φ) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap φ n) :=
  (quasiIsoAt_iff_isIso_homologyMap φ n).mp ((quasiIso_iff φ).mp h n)

/-- The indicator module functor on `(Finset ι)ᵒᵖ` sending `s` to `PLift (U_s ≠ ∅) →₀ R`. -/
private abbrev nerveConstFunctor (U : ι → Opens X) : (Finset ι)ᵒᵖ ⥤ ModuleCat.{u} R where
  obj s := ModuleCat.of R (PLift ((s.unop.inf U : Opens X) : Set X).Nonempty →₀ R)
  map f := ModuleCat.ofHom (Finsupp.lmapDomain R R
    fun h ↦ ⟨h.down.mono (opens_finset_inf_mono (leOfHom f.unop))⟩)
  map_id _ := ModuleCat.hom_ext (Finsupp.lhom_ext' fun _ ↦ LinearMap.ext_ring (by simp))
  map_comp _ _ := ModuleCat.hom_ext (Finsupp.lhom_ext' fun _ ↦ LinearMap.ext_ring (by simp))

/-- A cover map induces a natural transformation between indicator functors. -/
private def nerveConstMap (U : ι → Opens X) (V : ι → Opens Y) (f : X ⟶ Y)
    (hf : ∀ i, Set.MapsTo f (U i) (V i)) :
    nerveConstFunctor R U ⟶ nerveConstFunctor R V where
  app s := ModuleCat.ofHom (Finsupp.lmapDomain R R
    fun h : PLift ((s.unop.inf U : Opens X) : Set X).Nonempty ↦
      ⟨let ⟨x, hx⟩ := h.down; ⟨f x, opens_finset_inf_mapsTo hf s.unop hx⟩⟩)
  naturality _ _ _ := ModuleCat.hom_ext (Finsupp.lhom_ext' fun _ ↦ LinearMap.ext_ring (by simp))

/-- Degree-zero singular augmentation `C_0(U_s; R) ⟶ nerveConstFunctor R U (op s)`. -/
private def singularAugZero (U : ι → Opens X) (s : (Finset ι)ᵒᵖ) :
    ((TopCat.toSSet.obj ((Opens.toTopCat X).obj (s.unop.inf U))).chainComplex
        (ModuleCat.of R R)).X 0 ⟶
      (nerveConstFunctor R U).obj s :=
  Sigma.desc fun τ ↦
    ModuleCat.ofHom (Finsupp.lsingle (α := PLift ((s.unop.inf U : Opens X) : Set X).Nonempty)
      ⟨(⟨(TopCat.toSSetObj₀Equiv τ).val, (TopCat.toSSetObj₀Equiv τ).property⟩ :
        ((s.unop.inf U : Opens X) : Set X).Nonempty)⟩)

private lemma ι_singularAugZero (U : ι → Opens X) (s : (Finset ι)ᵒᵖ)
    (τ : (TopCat.toSSet.obj ((Opens.toTopCat X).obj (s.unop.inf U))) _⦋0⦌) :
    (TopCat.toSSet.obj ((Opens.toTopCat X).obj (s.unop.inf U))).ιChainComplex τ ≫
        singularAugZero R U s =
      ModuleCat.ofHom (Finsupp.lsingle (α := PLift ((s.unop.inf U : Opens X) : Set X).Nonempty)
        ⟨(⟨(TopCat.toSSetObj₀Equiv τ).val, (TopCat.toSSetObj₀Equiv τ).property⟩ :
          ((s.unop.inf U : Opens X) : Set X).Nonempty)⟩) :=
  Sigma.ι_comp_desc _ τ

private lemma singularAugZero_d_eq_zero (U : ι → Opens X) (s : (Finset ι)ᵒᵖ) :
    ((TauCeti.cechSingularChains U (ModuleCat.of R R)).obj s).d 1 0 ≫
        singularAugZero R U s = 0 := by
  change ((TopCat.toSSet.obj ((Opens.toTopCat X).obj (s.unop.inf U))).chainComplex
      (ModuleCat.of R R)).d 1 0 ≫ singularAugZero R U s = 0
  by_cases h : ((s.unop.inf U : Opens X) : Set X).Nonempty
  · have hfac : singularAugZero R U s =
        SSet.π₀.fromChainComplexXZero (TopCat.toSSet.obj ((Opens.toTopCat X).obj (s.unop.inf U)))
            (ModuleCat.of R R) ≫
        Sigma.desc (fun _ ↦ ModuleCat.ofHom
          (Finsupp.lsingle (α := PLift ((s.unop.inf U : Opens X) : Set X).Nonempty) ⟨h⟩)) := by
      apply SSet.chainComplex_hom_ext
      intro τ
      rw [ι_singularAugZero, SSet.π₀.comp_fromChainComplexXZero_assoc, Sigma.ι_comp_desc]
    rw [hfac, ← Category.assoc]
    exact (congrArg (· ≫ _) (SSet.π₀.d_fromChainComplexXZero _ (ModuleCat.of R R) 1)).trans
      zero_comp
  · have : IsEmpty (PLift ((s.unop.inf U : Opens X) : Set X).Nonempty) := ⟨fun p ↦ h p.down⟩
    exact (ModuleCat.isZero_iff_subsingleton.mpr inferInstance).eq_of_tgt _ _

/-- Natural transformation from `cechSingularChains` to the single-degree-zero indicator complex. -/
private def cechToNerveConst (U : ι → Opens X) :
    TauCeti.cechSingularChains U (ModuleCat.of R R) ⟶
      nerveConstFunctor R U ⋙ ChainComplex.single₀ (ModuleCat.{u} R) where
  app s := (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨singularAugZero R U s, singularAugZero_d_eq_zero R U s⟩
  naturality s t a := by
    refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
    rcases n with _ | n
    · simp only [HomologicalComplex.comp_f, Functor.comp_map, ChainComplex.single₀_map_f_zero]
      apply SSet.chainComplex_hom_ext
      intro τ
      let g : (Opens.toTopCat X).obj (s.unop.inf U) ⟶ (Opens.toTopCat X).obj (t.unop.inf U) :=
        (Opens.toTopCat X).map (homOfLE (Finset.inf_mono (leOfHom a.unop)))
      change (TopCat.toSSet.obj ((Opens.toTopCat X).obj (s.unop.inf U))).ιChainComplex τ ≫
          (SSet.chainComplexMap (TopCat.toSSet.map g) (ModuleCat.of R R)).f 0 ≫
            singularAugZero R U t =
        (TopCat.toSSet.obj ((Opens.toTopCat X).obj (s.unop.inf U))).ιChainComplex τ ≫
          singularAugZero R U s ≫ (nerveConstFunctor R U).map a
      rw [← Category.assoc, SSet.ι_chainComplexMap_f, ι_singularAugZero,
        ← Category.assoc, ι_singularAugZero]
      exact ModuleCat.hom_ext (LinearMap.ext_ring (by simp))
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0
        ((nerveConstFunctor R U).obj t) (n + 1) (Nat.succ_ne_zero n)).eq_of_tgt _ _

private lemma cechSingularChainsMap_comp_cechToNerveConst (U : ι → Opens X) (V : ι → Opens Y)
    (f : X ⟶ Y) (hf : ∀ i, Set.MapsTo f (U i) (V i)) :
    TauCeti.cechSingularChainsMap U V f hf (ModuleCat.of R R) ≫ cechToNerveConst R V =
      cechToNerveConst R U ≫
        Functor.whiskerRight (nerveConstMap R U V f hf)
          (ChainComplex.single₀ (ModuleCat.{u} R)) := by
  apply NatTrans.ext
  funext s
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  rcases n with _ | n
  · simp only [NatTrans.comp_app, Functor.whiskerRight_app, HomologicalComplex.comp_f,
      cechToNerveConst, ChainComplex.single₀_map_f_zero]
    have hmaps := opens_finset_inf_mapsTo hf s.unop
    let g : (Opens.toTopCat X).obj (s.unop.inf U) ⟶ (Opens.toTopCat Y).obj (s.unop.inf V) :=
      TopCat.ofHom ⟨hmaps.restrict f _ _, f.hom.continuous.continuousOn.mapsToRestrict hmaps⟩
    rw [TauCeti.cechSingularChainsMap_app_eq U V f hf (ModuleCat.of R R) s.unop g (by ext x; rfl)]
    apply SSet.chainComplex_hom_ext
    intro τ
    change (TopCat.toSSet.obj ((Opens.toTopCat X).obj (s.unop.inf U))).ιChainComplex τ ≫
        (SSet.chainComplexMap (TopCat.toSSet.map g) (ModuleCat.of R R)).f 0 ≫
          singularAugZero R V s =
      (TopCat.toSSet.obj ((Opens.toTopCat X).obj (s.unop.inf U))).ιChainComplex τ ≫
        singularAugZero R U s ≫ (nerveConstMap R U V f hf).app s
    rw [← Category.assoc, SSet.ι_chainComplexMap_f, ι_singularAugZero,
      ← Category.assoc, ι_singularAugZero]
    exact ModuleCat.hom_ext (LinearMap.ext_ring (by simp [nerveConstMap]))
  · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0
      ((nerveConstFunctor R V).obj s) (n + 1) (Nat.succ_ne_zero n)).eq_of_tgt _ _

private lemma isIso_homologyMap_cechToNerveConst_app (U : ι → Opens X) (s : Finset ι) (q : ℕ)
    (hacyc : ((s.inf U : Opens X) : Set X).Nonempty →
      IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) q).obj
        ((Opens.toTopCat X).obj (s.inf U)))) :
    IsIso (HomologicalComplex.homologyMap ((cechToNerveConst R U).app (op s)) q) := by
  by_cases hne : ((s.inf U : Opens X) : Set X).Nonempty
  · cases q with
    | zero =>
      let e : (nerveConstFunctor R U).obj (op s) ≅ ModuleCat.of R R :=
        (Finsupp.uniqueLinearEquiv R R (⟨hne⟩ : PLift _)).toModuleIso
      let φ : (TopCat.toSSet.obj ((Opens.toTopCat X).obj (s.inf U))).chainComplex
            (ModuleCat.of R R) ⟶
          (ChainComplex.single₀ (ModuleCat.{u} R)).obj ((nerveConstFunctor R U).obj (op s)) :=
        (cechToNerveConst R U).app (op s)
      have hcomp :
          HomologicalComplex.homologyMap φ 0 ≫
            (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0 _).hom ≫ e.hom =
          ((Opens.toTopCat X).obj (s.inf U)).singularHomology₀ε (ModuleCat.of R R) := by
        apply SSet.homology₀_hom_ext
        intro τ
        have hlift :
            SSet.ιHomology₀ (ModuleCat.of R R) τ ≫
              HomologicalComplex.homologyMap φ 0 ≫
              (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0 _).hom =
            (TopCat.toSSet.obj ((Opens.toTopCat X).obj (s.inf U))).ιChainComplex τ ≫
              φ.f 0 ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 _).hom := by
          rw [SSet.ιHomology₀_def, Category.assoc,
            HomologicalComplex.homologyπ_naturality_assoc,
            HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom,
            HomologicalComplex.liftCycles_comp_cyclesMap_assoc,
            HomologicalComplex.singleObjCyclesSelfIso_hom, HomologicalComplex.liftCycles_i_assoc]
          rfl
        have hf0 : φ.f 0 ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 _).hom =
            singularAugZero R U (op s) := by
          simp only [φ, cechToNerveConst, ChainComplex.single₀ObjXSelf, Iso.refl_hom]
          exact Category.comp_id _
        have hstep : (TopCat.toSSet.obj ((Opens.toTopCat X).obj (s.inf U))).ιChainComplex τ ≫
              singularAugZero R U (op s) ≫ e.hom = 𝟙 (ModuleCat.of R R) := by
          rw [← Category.assoc, ι_singularAugZero]
          exact ModuleCat.hom_ext (LinearMap.ext_ring (by simp [e]))
        exact ((Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ e.hom) hlift).trans <| (Category.assoc _ _ _).trans <|
            (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ e.hom) hf0))).trans hstep))).trans
          (SSet.ιHomology₀_homology₀ε (ModuleCat.of R R) τ).symm
      have : Mono (((Opens.toTopCat X).obj (s.inf U)).singularHomology₀ε (ModuleCat.of R R)) :=
        Preadditive.mono_of_isZero_kernel _
          (by simpa only [TauCeti.reducedSingularHomologyFunctor_zero_obj] using hacyc hne)
      obtain ⟨x, hx⟩ := hne
      have : Epi (((Opens.toTopCat X).obj (s.inf U)).singularHomology₀ε (ModuleCat.of R R)) :=
        SplitEpi.epi ⟨TauCeti.singularHomology₀Section (ModuleCat.of R R)
          (⟨x, hx⟩ : (Opens.toTopCat X).obj (s.inf U)),
          TauCeti.singularHomology₀Section_singularHomology₀ε _ _⟩
      have hisoε :
          IsIso (((Opens.toTopCat X).obj (s.inf U)).singularHomology₀ε (ModuleCat.of R R)) :=
        isIso_of_mono_of_epi _
      have : IsIso (HomologicalComplex.homologyMap φ 0 ≫
          ((HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0 _).hom ≫
            e.hom)) := by
        rw [hcomp]; exact hisoε
      exact IsIso.of_isIso_comp_right (HomologicalComplex.homologyMap φ 0)
        ((HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0 _).hom ≫ e.hom)
    | succ q =>
      have hsrc : IsZero (((TauCeti.cechSingularChains U (ModuleCat.of R R)).obj (op s)).homology
          (q + 1)) :=
        (hacyc hne).of_iso
          ((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of R R) q).app
            ((Opens.toTopCat X).obj (s.inf U))).symm
      have htgt : IsZero (((ChainComplex.single₀ (ModuleCat.{u} R)).obj
          ((nerveConstFunctor R U).obj (op s))).homology (q + 1)) :=
        HomologicalComplex.isZero_single_obj_homology _ 0 _ (q + 1) (Nat.succ_ne_zero q)
      exact ⟨0, hsrc.eq_of_src _ _, htgt.eq_of_src _ _⟩
  · have : IsEmpty ((Opens.toTopCat X).obj (s.inf U)) := ⟨fun x ↦ hne ⟨x.val, x.property⟩⟩
    have hsrc :
        IsZero (((TauCeti.cechSingularChains U (ModuleCat.of R R)).obj (op s)).homology q) :=
      TauCeti.isZero_singularHomology_of_isEmpty (ModuleCat.of R R)
        ((Opens.toTopCat X).obj (s.inf U)) q
    have : IsEmpty (PLift ((s.inf U : Opens X) : Set X).Nonempty) := ⟨fun p ↦ hne p.down⟩
    have hz : IsZero ((nerveConstFunctor R U).obj (op s)) :=
      ModuleCat.isZero_iff_subsingleton.mpr inferInstance
    have htgt : IsZero (((ChainComplex.single₀ (ModuleCat.{u} R)).obj
        ((nerveConstFunctor R U).obj (op s))).homology q) :=
      (ChainComplex.single₀ (ModuleCat.{u} R) ⋙
        HomologicalComplex.homologyFunctor _ _ q).map_isZero hz
    exact ⟨0, hsrc.eq_of_src _ _, htgt.eq_of_src _ _⟩

/-! ### Bicomplex comparison and row-zero identification -/

section OrderedMachinery

variable [LinearOrder ι]

/-- The row-zero nerve bicomplex `L = (nerveConstFunctor R U ⋙ single₀).orderedCechComplex`. -/
private abbrev nerveBicomplex (U : ι → Opens X) :
    HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  (nerveConstFunctor R U ⋙ ChainComplex.single₀ (ModuleCat.{u} R)).orderedCechComplex

/-- The bicomplex morphism `cechDoubleComplex U R ⟶ nerveBicomplex R U`. -/
private def cechToNerveBicomplex (U : ι → Opens X) :
    TauCeti.cechDoubleComplex U (ModuleCat.of R R) ⟶ nerveBicomplex R U where
  f p := TauCeti.cechDoubleComplexDesc U (ModuleCat.of R R) fun s ↦
    (cechToNerveConst R U).app (op s.val) ≫
      (nerveConstFunctor R U ⋙ ChainComplex.single₀ (ModuleCat.{u} R)).orderedCechComplexι s
  comm' := by
    rintro _ p rfl
    apply TauCeti.cechDoubleComplex_hom_ext
    intro s
    rw [TauCeti.ι_cechDoubleComplexDesc_assoc, Category.assoc,
      Functor.ι_orderedCechComplex_d, TauCeti.ι_cechDoubleComplex_d_assoc, Preadditive.comp_sum,
      Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.assoc,
      TauCeti.ι_cechDoubleComplexDesc]
    have hnat := (cechToNerveConst R U).naturality (homOfLE (s.val.erase_subset i.val)).op
    rw [← Category.assoc, ← hnat, Category.assoc]

/-- The bicomplex morphism on `nerveBicomplex` induced by a map of covers. -/
private def nerveBicomplexMap (U : ι → Opens X) (V : ι → Opens Y) (f : X ⟶ Y)
    (hf : ∀ i, Set.MapsTo f (U i) (V i)) :
    nerveBicomplex R U ⟶ nerveBicomplex R V :=
  NatTrans.orderedCechComplexMap
    (Functor.whiskerRight (nerveConstMap R U V f hf) (ChainComplex.single₀ (ModuleCat.{u} R)))

private lemma cechDoubleComplexMap_comp_cechToNerveBicomplex (U : ι → Opens X) (V : ι → Opens Y)
    (f : X ⟶ Y) (hf : ∀ i, Set.MapsTo f (U i) (V i)) :
    TauCeti.cechDoubleComplexMap U V f hf (ModuleCat.of R R) ≫ cechToNerveBicomplex R V =
      cechToNerveBicomplex R U ≫ nerveBicomplexMap R U V f hf := by
  refine HomologicalComplex.hom_ext _ _ fun p ↦ TauCeti.cechDoubleComplex_hom_ext U _ fun s ↦ ?_
  simp only [HomologicalComplex.comp_f, TauCeti.ι_cechDoubleComplexMap_f_assoc,
    cechToNerveBicomplex, nerveBicomplexMap, TauCeti.ι_cechDoubleComplexDesc,
    TauCeti.ι_cechDoubleComplexDesc_assoc, Category.assoc, NatTrans.ι_orderedCechComplexMap_f]
  have h := congrArg (fun η ↦ η.app (op s.val))
    (cechSingularChainsMap_comp_cechToNerveConst R U V f hf)
  simp only [NatTrans.comp_app] at h
  rw [← Category.assoc, h, Category.assoc]

private def rowZeroShortComplexMap
    {K L : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ)}
    (φ : K ⟶ L) :
    HomologicalComplex₂.rowZeroShortComplex K ⟶ HomologicalComplex₂.rowZeroShortComplex L where
  τ₁ := ((HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.down ℕ) 0).mapHomologicalComplex
    (ComplexShape.down ℕ)).map φ
  τ₂ := HomologicalComplex₂.total.map φ (ComplexShape.down ℕ)
  τ₃ := HomologicalComplex.extendMap
    (HomologicalComplex₂.total.map (HomologicalComplex₂.rowsSuccMap φ) (ComplexShape.down ℕ))
    (ComplexShape.embeddingDownNatAdd 1)
  comm₁₂ := HomologicalComplex.hom_ext _ _ fun n ↦ by
    simp only [HomologicalComplex.comp_f, HomologicalComplex₂.rowZeroι_f,
      Functor.mapHomologicalComplex_map_f, HomologicalComplex.eval_map]
    exact (HomologicalComplex₂.ιTotal_map K L φ (ComplexShape.down ℕ) n 0 n (by simp)).symm
  comm₂₃ := HomologicalComplex.hom_ext _ _ fun n ↦
      HomologicalComplex₂.total.hom_ext _ fun p q h ↦ by
    rcases q with _ | q
    · simp only [HomologicalComplex.comp_f, HomologicalComplex₂.ιTotal_map_assoc,
        HomologicalComplex₂.ιTotal_dropRowZero_f_zero,
        HomologicalComplex₂.ιTotal_dropRowZero_f_zero_assoc, zero_comp, comp_zero]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨p + q, by change p + (q + 1) = n at h; omega⟩
      simp only [HomologicalComplex.comp_f, HomologicalComplex₂.ιTotal_map_assoc,
        HomologicalComplex₂.ιTotal_dropRowZero_f_succ,
        HomologicalComplex₂.ιTotal_dropRowZero_f_succ_assoc]
      rw [HomologicalComplex.extendMap_f
        (HomologicalComplex₂.total.map (HomologicalComplex₂.rowsSuccMap φ) (ComplexShape.down ℕ))
        (ComplexShape.embeddingDownNatAdd 1) (ComplexShape.embeddingDownNatAdd_f 1 m),
        Iso.inv_hom_id_assoc]
      exact (HomologicalComplex₂.ιTotal_map_assoc (HomologicalComplex₂.rowsSucc K)
        (HomologicalComplex₂.rowsSucc L) (HomologicalComplex₂.rowsSuccMap φ)
        (ComplexShape.down ℕ) p q m
        (by change p + (q + 1) = m + 1 at h; change p + q = m; omega) _).symm

private lemma isIso_homologyMap_extendMap_of_isIso
    {A B : ChainComplex (ModuleCat.{u} R) ℕ} (ψ : A ⟶ B) (m : ℕ)
    (h : IsIso (HomologicalComplex.homologyMap ψ m)) :
    IsIso (HomologicalComplex.homologyMap
      (HomologicalComplex.extendMap ψ (ComplexShape.embeddingDownNatAdd 1)) (m + 1)) := by
  have : IsIso (HomologicalComplex.homologyMap
      (HomologicalComplex.extendMap ψ (ComplexShape.embeddingDownNatAdd 1)) (m + 1) ≫
      (B.extendHomologyIso (ComplexShape.embeddingDownNatAdd 1)
        (ComplexShape.embeddingDownNatAdd_f 1 m)).hom) := by
    rw [HomologicalComplex.extendHomologyIso_hom_naturality]; infer_instance
  exact IsIso.of_isIso_comp_right _
    (B.extendHomologyIso (ComplexShape.embeddingDownNatAdd 1)
      (ComplexShape.embeddingDownNatAdd_f 1 m)).hom

private lemma isIso_homologyMap_total_map_of_epi_and_prev {n : ℕ}
    {K L : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ)}
    (φ : K ⟶ L)
    (hEpi2 : Epi (HomologicalComplex.homologyMap
      (HomologicalComplex₂.total.map φ (ComplexShape.down ℕ)) n))
    (hEpiNext : Epi (HomologicalComplex.homologyMap
      (HomologicalComplex₂.total.map (HomologicalComplex₂.rowsSuccMap φ) (ComplexShape.down ℕ)) n))
    (hIso1 : IsIso (HomologicalComplex.homologyMap
      (((HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.down ℕ) 0).mapHomologicalComplex
        (ComplexShape.down ℕ)).map φ) n))
    (hIso3 : IsIso (HomologicalComplex.homologyMap (rowZeroShortComplexMap R φ).τ₃ n)) :
    IsIso (HomologicalComplex.homologyMap
      (HomologicalComplex₂.total.map φ (ComplexShape.down ℕ)) n) := by
  have hSK := HomologicalComplex₂.rowZeroShortComplex_shortExact K
  have hSL := HomologicalComplex₂.rowZeroShortComplex_shortExact L
  let Φ := rowZeroShortComplexMap R φ
  have hEpi3 : Epi (HomologicalComplex.homologyMap Φ.τ₃ (n + 1)) :=
    (HomologicalComplex.epi_homologyMap_extendMap_iff
      (HomologicalComplex₂.total.map (HomologicalComplex₂.rowsSuccMap φ) (ComplexShape.down ℕ))
      (ComplexShape.embeddingDownNatAdd_f 1 n)).mpr hEpiNext
  have hMono : Mono (HomologicalComplex.homologyMap Φ.τ₂ n) :=
    Abelian.mono_of_epi_of_mono_of_mono'' (by omega : 2 + 3 ≤ 5)
      (HomologicalComplex.HomologySequence.composableArrows₅_exact hSK (n + 1) n rfl)
      (HomologicalComplex.HomologySequence.composableArrows₅_exact hSL (n + 1) n rfl)
      (HomologicalComplex.HomologySequence.mapComposableArrows₅ Φ hSK hSL (n + 1) n rfl)
      2 3 4 5 rfl rfl rfl rfl hEpi3
      (@IsIso.mono_of_iso _ _ _ _ _ hIso1) (@IsIso.mono_of_iso _ _ _ _ _ hIso3)
  exact @isIso_of_mono_of_epi _ _ _ _ _ _ hMono hEpi2

private lemma isIso_homologyMap_total_map_of_rows_le (k : ℕ) :
    ∀ {K L : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ)}
      (φ : K ⟶ L),
      (∀ q : ℕ, ∀ m ≤ k, IsIso (HomologicalComplex.homologyMap
        (((HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.down ℕ) q).mapHomologicalComplex
          (ComplexShape.down ℕ)).map φ) m)) →
      ∀ m ≤ k, IsIso (HomologicalComplex.homologyMap
        (HomologicalComplex₂.total.map φ (ComplexShape.down ℕ)) m) := by
  have hne0 : ∀ j : ℕ, (ComplexShape.embeddingDownNatAdd 1).f j ≠ 0 := fun j hj ↦ by
    simp [ComplexShape.embeddingDownNatAdd_f] at hj
  induction k with
  | zero =>
    have hepi : ∀ {K L : HomologicalComplex₂ (ModuleCat.{u} R)
          (ComplexShape.down ℕ) (ComplexShape.down ℕ)} (φ : K ⟶ L),
        (∀ q : ℕ, IsIso (HomologicalComplex.homologyMap
          (((HomologicalComplex.eval (ModuleCat.{u} R)
            (ComplexShape.down ℕ) q).mapHomologicalComplex (ComplexShape.down ℕ)).map φ) 0)) →
        Epi (HomologicalComplex.homologyMap
          (HomologicalComplex₂.total.map φ (ComplexShape.down ℕ)) 0) := fun {K L} φ hφ ↦ by
      have hSL := HomologicalComplex₂.rowZeroShortComplex_shortExact L
      let Φ := rowZeroShortComplexMap R φ
      have hzero : IsZero ((HomologicalComplex₂.rowZeroShortComplex K).X₃.homology 0) :=
        ((HomologicalComplex₂.rowZeroShortComplex K).X₃.sc 0).isZero_homology_of_isZero_X₂
          (HomologicalComplex.isZero_extend_X _ _ 0 hne0)
      have hEpiG : Epi (HomologicalComplex.homologyMap
          (HomologicalComplex₂.rowZeroShortComplex K).g 0) := ⟨fun _ _ _ ↦ hzero.eq_of_src _ _⟩
      exact ShortComplex.epi_of_epi_of_epi_of_epi
        ((HomologicalComplex.homologyFunctor _ _ 0).mapShortComplex.map Φ)
        (hSL.homology_exact₂ 0) hEpiG (@IsIso.epi_of_iso _ _ _ _ _ (hφ 0))
        (@IsIso.epi_of_iso _ _ _ _ _
          (HomologicalComplex.isIso_homologyMap_extendMap_of_forall_ne
            (e := ComplexShape.embeddingDownNatAdd 1)
            (HomologicalComplex₂.total.map (HomologicalComplex₂.rowsSuccMap φ)
              (ComplexShape.down ℕ)) hne0))
    intro K L φ hφ m hm
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    exact isIso_homologyMap_total_map_of_epi_and_prev R φ
      (hepi φ (fun q ↦ hφ q 0 le_rfl))
      (hepi (HomologicalComplex₂.rowsSuccMap φ) (fun q ↦ hφ (q + 1) 0 le_rfl))
      (hφ 0 0 le_rfl) (HomologicalComplex.isIso_homologyMap_extendMap_of_forall_ne
        (e := ComplexShape.embeddingDownNatAdd 1)
        (HomologicalComplex₂.total.map (HomologicalComplex₂.rowsSuccMap φ)
          (ComplexShape.down ℕ)) hne0)
  | succ k ih =>
    have hepi : ∀ {K L : HomologicalComplex₂ (ModuleCat.{u} R)
          (ComplexShape.down ℕ) (ComplexShape.down ℕ)} (φ : K ⟶ L),
        (∀ q : ℕ, ∀ m ≤ k + 1, IsIso (HomologicalComplex.homologyMap
          (((HomologicalComplex.eval (ModuleCat.{u} R)
            (ComplexShape.down ℕ) q).mapHomologicalComplex (ComplexShape.down ℕ)).map φ) m)) →
        Epi (HomologicalComplex.homologyMap
          (HomologicalComplex₂.total.map φ (ComplexShape.down ℕ)) (k + 1)) := fun {K L} φ hφ ↦ by
      have hSK := HomologicalComplex₂.rowZeroShortComplex_shortExact K
      have hSL := HomologicalComplex₂.rowZeroShortComplex_shortExact L
      let Φ := rowZeroShortComplexMap R φ
      exact Abelian.epi_of_epi_of_epi_of_mono'' (by omega : 0 + 3 ≤ 5)
        (HomologicalComplex.HomologySequence.composableArrows₅_exact hSK (k + 1) k rfl)
        (HomologicalComplex.HomologySequence.composableArrows₅_exact hSL (k + 1) k rfl)
        (HomologicalComplex.HomologySequence.mapComposableArrows₅ Φ hSK hSL (k + 1) k rfl)
        0 1 2 3 rfl rfl rfl rfl (@IsIso.epi_of_iso _ _ _ _ _ (hφ 0 (k + 1) le_rfl))
        (@IsIso.epi_of_iso _ _ _ _ _ (isIso_homologyMap_extendMap_of_isIso R _ k
          (ih (HomologicalComplex₂.rowsSuccMap φ)
            (fun q m hm ↦ hφ (q + 1) m (by omega)) k le_rfl)))
        (@IsIso.mono_of_iso _ _ _ _ _ (hφ 0 k (Nat.le_succ k)))
    intro K L φ hφ m hm
    rcases Nat.lt_or_eq_of_le hm with hlt | rfl
    · exact ih φ (fun q j hj ↦ hφ q j (by omega)) m (Nat.lt_succ_iff.mp hlt)
    · exact isIso_homologyMap_total_map_of_epi_and_prev R φ
        (hepi φ hφ) (hepi (HomologicalComplex₂.rowsSuccMap φ) (fun q j hj ↦ hφ (q + 1) j hj))
        (hφ 0 (k + 1) le_rfl) (isIso_homologyMap_extendMap_of_isIso R _ k
          (ih (HomologicalComplex₂.rowsSuccMap φ)
            (fun q j hj ↦ hφ (q + 1) j (by omega)) k le_rfl))

private lemma isIso_homologyMap_cechToNerveBicomplex_f (U : ι → Opens X) (p q : ℕ)
    (hacyc : ∀ s : Finset ι, s.Nonempty → ((s.inf U : Opens X) : Set X).Nonempty →
      IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) q).obj
        ((Opens.toTopCat X).obj (s.inf U)))) :
    IsIso (HomologicalComplex.homologyMap ((cechToNerveBicomplex R U).f p) q) := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) q
  let hc1 := isColimitOfPreserves H (TauCeti.isColimitCechDoubleComplexCofan U (ModuleCat.of R R) p)
  let hc2 := isColimitOfPreserves H ((nerveConstFunctor R U ⋙
    ChainComplex.single₀ (ModuleCat.{u} R)).isColimitOrderedCechComplexCofan p)
  have hcomp (s : {s : Finset ι // #s = p + 1}) :
      IsIso (H.map ((cechToNerveConst R U).app (op s.val))) :=
    isIso_homologyMap_cechToNerveConst_app R U s.val q (fun hne ↦
      hacyc s.val (Finset.card_pos.mp (by rw [s.property]; omega)) hne)
  let cInv : Cocone (Discrete.functor (fun s : {s : Finset ι // #s = p + 1} ↦
      (nerveConstFunctor R U ⋙ ChainComplex.single₀ (ModuleCat.{u} R)).obj (op s.val)) ⋙ H) :=
    Cocone.mk (H.obj ((TauCeti.cechDoubleComplex U (ModuleCat.of R R)).X p))
      { app := fun ⟨s⟩ ↦ @CategoryTheory.inv _ _ _ _ _ (hcomp s) ≫
          H.map (TauCeti.cechDoubleComplexι U (ModuleCat.of R R) s)
        naturality := fun ⟨_⟩ ⟨_⟩ f ↦ by obtain rfl : _ = _ := Discrete.eq_of_hom f; simp }
  have hdesc (s : {s : Finset ι // #s = p + 1}) :
      H.map (TauCeti.cechDoubleComplexι U (ModuleCat.of R R) s) ≫
        H.map ((cechToNerveBicomplex R U).f p) =
      H.map ((cechToNerveConst R U).app (op s.val)) ≫
        H.map ((nerveConstFunctor R U ⋙
          ChainComplex.single₀ (ModuleCat.{u} R)).orderedCechComplexι s) := by
    rw [← H.map_comp, ← H.map_comp]
    exact congrArg H.map (TauCeti.ι_cechDoubleComplexDesc U (ModuleCat.of R R) _ s)
  refine ⟨⟨hc2.desc cInv, hc1.hom_ext fun ⟨s⟩ ↦ ?_, hc2.hom_ext fun ⟨s⟩ ↦ ?_⟩⟩
  · have hfac := hc2.fac cInv ⟨s⟩; have := hcomp s
    dsimp only [cInv, Functor.mapCocone_ι_app, Cofan.mk_ι_app] at hfac ⊢
    change H.map (TauCeti.cechDoubleComplexι U (ModuleCat.of R R) s) ≫
        H.map ((cechToNerveBicomplex R U).f p) ≫ hc2.desc cInv = _
    rw [← Category.assoc, hdesc s, Category.assoc, hfac, IsIso.hom_inv_id_assoc]
    exact (Category.comp_id _).symm
  · have hfac := hc2.fac cInv ⟨s⟩; have := hcomp s
    dsimp only [cInv, Functor.mapCocone_ι_app, Cofan.mk_ι_app] at hfac ⊢
    change (H.map _ ≫ hc2.desc cInv) ≫ H.map ((cechToNerveBicomplex R U).f p) = _
    rw [hfac, Category.assoc, hdesc s, IsIso.inv_hom_id_assoc]
    exact (Category.comp_id _).symm

private lemma isIso_homologyMap_total_map_cechToNerveBicomplex (U : ι → Opens X) (k : ℕ)
    (hacyc : ∀ s : Finset ι, s.Nonempty → ((s.inf U : Opens X) : Set X).Nonempty →
      ∀ q ≤ k, IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) q).obj
        ((Opens.toTopCat X).obj (s.inf U))))
    {n : ℕ} (hn : n ≤ k) :
    IsIso (HomologicalComplex.homologyMap
      (HomologicalComplex₂.total.map (cechToNerveBicomplex R U) (ComplexShape.down ℕ)) n) := by
  let ψ : (TauCeti.cechDoubleComplex U (ModuleCat.of R R)).flip ⟶ (nerveBicomplex R U).flip :=
    (HomologicalComplex₂.flipFunctor _ _ _).map (cechToNerveBicomplex R U)
  have hflip : IsIso (HomologicalComplex.homologyMap
      (HomologicalComplex₂.total.map ψ (ComplexShape.down ℕ)) n) :=
    isIso_homologyMap_total_map_of_rows_le R k ψ (fun p q hq ↦
      isIso_homologyMap_cechToNerveBicomplex_f R U p q (fun s hs hne ↦ hacyc s hs hne q hq)) n hn
  have hsq : HomologicalComplex.homologyMap ((TauCeti.cechDoubleComplex U
        (ModuleCat.of R R)).totalFlipIso (ComplexShape.down ℕ)).hom n ≫
      HomologicalComplex.homologyMap
        (HomologicalComplex₂.total.map (cechToNerveBicomplex R U) (ComplexShape.down ℕ)) n =
      HomologicalComplex.homologyMap (HomologicalComplex₂.total.map ψ (ComplexShape.down ℕ)) n ≫
      HomologicalComplex.homologyMap
        ((nerveBicomplex R U).totalFlipIso (ComplexShape.down ℕ)).hom n := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    exact congrArg (fun g ↦ HomologicalComplex.homologyMap g n)
      (HomologicalComplex₂.total_map_flip_totalFlipIso_hom
        (cechToNerveBicomplex R U) (ComplexShape.down ℕ)).symm
  have : IsIso (HomologicalComplex.homologyMap ((TauCeti.cechDoubleComplex U
        (ModuleCat.of R R)).totalFlipIso (ComplexShape.down ℕ)).hom n ≫
      HomologicalComplex.homologyMap
        (HomologicalComplex₂.total.map (cechToNerveBicomplex R U) (ComplexShape.down ℕ)) n) := by
    rw [hsq]; infer_instance
  exact IsIso.of_isIso_comp_left (HomologicalComplex.homologyMap
    ((TauCeti.cechDoubleComplex U (ModuleCat.of R R)).totalFlipIso (ComplexShape.down ℕ)).hom n) _

private def nerveRowZeroIso (U : ι → Opens X) :
    (nerveConstFunctor R U).orderedCechComplex ≅
      ((HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.down ℕ) 0).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj (nerveBicomplex R U) :=
  let S := nerveConstFunctor R U ⋙ ChainComplex.single₀ (ModuleCat.{u} R)
  HomologicalComplex.Hom.isoOfComponents
    (fun p ↦
      let hc := isColimitCofanMkObjOfIsColimit
        (HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.down ℕ) 0) _ _
        (S.isColimitOrderedCechComplexCofan p)
      let f_inv (s : {s : Finset ι // #s = p + 1}) :=
        (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0
          ((nerveConstFunctor R U).obj (op s.val))).hom ≫
          (nerveConstFunctor R U).orderedCechComplexι s
      { hom := (nerveConstFunctor R U).orderedCechComplexDesc fun s ↦
          (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0
            ((nerveConstFunctor R U).obj (op s.val))).inv ≫ (S.orderedCechComplexι s).f 0
        inv := Cofan.IsColimit.desc hc f_inv
        hom_inv_id := by
          refine Functor.orderedCechComplex_hom_ext _ fun s ↦ ?_
          have hfac := Cofan.IsColimit.fac hc f_inv s
          rw [cofan_mk_inj] at hfac
          rw [Functor.ι_orderedCechComplexDesc_assoc, Category.assoc]
          change _ ≫ ((HomologicalComplex.eval _ (ComplexShape.down ℕ) 0).map
            (S.orderedCechComplexι s) ≫ _) = _
          rw [hfac, Iso.inv_hom_id_assoc, Category.comp_id]
        inv_hom_id := by
          refine Cofan.IsColimit.hom_ext hc _ _ fun s ↦ ?_
          have hfac := Cofan.IsColimit.fac hc f_inv s
          rw [cofan_mk_inj] at hfac ⊢
          rw [reassoc_of% hfac]
          dsimp only [f_inv]
          rw [Category.assoc, Functor.ι_orderedCechComplexDesc, Iso.hom_inv_id_assoc]
          exact (Category.comp_id _).symm })
    (by
      rintro _ p rfl
      refine Functor.orderedCechComplex_hom_ext _ fun s ↦ ?_
      simp only [Functor.ι_orderedCechComplexDesc_assoc, Functor.ι_orderedCechComplex_d_assoc,
        Functor.mapHomologicalComplex_obj_d, HomologicalComplex.eval_map, Preadditive.sum_comp,
        Preadditive.zsmul_comp, Category.assoc]
      have hd : (S.orderedCechComplexι s).f 0 ≫ (S.orderedCechComplex.d (p + 1) p).f 0 =
          ∑ i : s.val, ((-1 : ℤ) ^ (s.val.filter (· < i.val)).card) •
            ((S.map (homOfLE (s.val.erase_subset i.val)).op).f 0 ≫
              (S.orderedCechComplexι
                ⟨s.val.erase i,
                  by rw [Finset.card_erase_of_mem i.property, s.property, Nat.add_sub_cancel]⟩).f
                      0) := by
        rw [← HomologicalComplex.comp_f, Functor.ι_orderedCechComplex_d]
        simp only [← HomologicalComplex.Hom.fAddMonoidHom_apply, map_sum, map_zsmul]
        simp only [HomologicalComplex.Hom.fAddMonoidHom_apply, HomologicalComplex.comp_f]
      rw [hd, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Preadditive.comp_zsmul, Functor.ι_orderedCechComplexDesc]
      dsimp only [S, Functor.comp_map]
      rw [HomologicalComplex.single_map_f_self, Category.assoc, Category.assoc,
        Iso.inv_hom_id_assoc])

private instance isIso_rowZeroι_nerveBicomplex (U : ι → Opens X) :
    IsIso (HomologicalComplex₂.rowZeroι (nerveBicomplex R U)) := by
  have hzero (p q : ℕ) : IsZero (((nerveBicomplex R U).X p).X (q + 1)) := by
    let S := nerveConstFunctor R U ⋙ ChainComplex.single₀ (ModuleCat.{u} R)
    let hc := isColimitCofanMkObjOfIsColimit
      (HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.down ℕ) (q + 1)) _ _
      (S.isColimitOrderedCechComplexCofan p)
    rw [IsZero.iff_id_eq_zero]
    refine Cofan.IsColimit.hom_ext hc _ _ fun s ↦ ?_
    exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0
      ((nerveConstFunctor R U).obj (op s.val)) (q + 1) (Nat.succ_ne_zero q)).eq_of_src _ _
  have (n : ℕ) : IsIso ((HomologicalComplex₂.rowZeroι (nerveBicomplex R U)).f n) := by
    refine ⟨(nerveBicomplex R U).totalDesc fun p q h ↦ match q, h with
      | 0, h => ((nerveBicomplex R U).XXIsoOfEq _ _ _ (by simpa using h) rfl).hom
      | _ + 1, _ => 0, ?_, ?_⟩
    · simp
    · refine HomologicalComplex₂.total.hom_ext _ fun p q h ↦ ?_
      rcases q with _ | q
      · obtain rfl : p = n := by simpa using h
        simp [HomologicalComplex₂.rowZeroι_f]
      · exact (hzero p q).eq_of_src _ _
  exact HomologicalComplex.Hom.isIso_of_components _

private def nerveBicomplexTotalIso (U : ι → Opens X) :
    (nerveConstFunctor R U).orderedCechComplex ≅
      (nerveBicomplex R U).total (ComplexShape.down ℕ) :=
  nerveRowZeroIso R U ≪≫ asIso (HomologicalComplex₂.rowZeroι (nerveBicomplex R U))

private lemma nerveBicomplexTotalIso_hom_naturality (U : ι → Opens X) (V : ι → Opens Y)
    (f : X ⟶ Y) (hf : ∀ i, Set.MapsTo f (U i) (V i)) :
    NatTrans.orderedCechComplexMap (nerveConstMap R U V f hf) ≫
        (nerveBicomplexTotalIso R V).hom =
      (nerveBicomplexTotalIso R U).hom ≫
        HomologicalComplex₂.total.map (nerveBicomplexMap R U V f hf) (ComplexShape.down ℕ) := by
  refine HomologicalComplex.hom_ext _ _ fun p ↦ Functor.orderedCechComplex_hom_ext _ fun s ↦ ?_
  simp only [nerveBicomplexTotalIso, Iso.trans_hom, asIso_hom, HomologicalComplex.comp_f,
    Category.assoc, HomologicalComplex₂.rowZeroι_f, HomologicalComplex₂.ιTotal_map]
  dsimp only [nerveRowZeroIso, HomologicalComplex.Hom.isoOfComponents_hom_f]
  rw [NatTrans.ι_orderedCechComplexMap_f_assoc, Functor.ι_orderedCechComplexDesc_assoc,
    Functor.ι_orderedCechComplexDesc_assoc, Category.assoc, Category.assoc]
  have hmap :
      ((nerveConstFunctor R U ⋙ ChainComplex.single₀ (ModuleCat.{u} R)).orderedCechComplexι s).f 0 ≫
        ((nerveBicomplexMap R U V f hf).f p).f 0 =
      ((ChainComplex.single₀ (ModuleCat.{u} R)).map ((nerveConstMap R U V f hf).app
          (op s.val))).f 0 ≫
        ((nerveConstFunctor R V ⋙
          ChainComplex.single₀ (ModuleCat.{u} R)).orderedCechComplexι s).f 0 := by
    rw [← HomologicalComplex.comp_f, nerveBicomplexMap, NatTrans.ι_orderedCechComplexMap_f]; rfl
  rw [reassoc_of% hmap, HomologicalComplex.single_map_f_self, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc]

/-! ### Identification with ordered simplicial chains -/

private lemma card_filter_lt_vertexEmbedding {K : AbstractSimplicialComplex ι} {n : ℕ}
    (c : RealizationCell K n) (j : Fin (n + 1)) :
    (c.val.val.filter (· < c.vertexEmbedding j)).card = (j : ℕ) := by
  have himg : c.val.val.filter (· < c.vertexEmbedding j) =
      (Finset.Iio j).image c.vertexEmbedding := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iio]
    exact ⟨fun ⟨hk, hlt⟩ ↦
        let ⟨i, _, hi⟩ := Finset.mem_image.mp (c.image_vertexEmbedding.symm ▸ hk)
        ⟨i, c.strictMono_vertexEmbedding.lt_iff_lt.mp (hi ▸ hlt), hi⟩,
      fun ⟨i, hi, hk⟩ ↦ hk ▸ ⟨c.vertexEmbedding_mem i, c.strictMono_vertexEmbedding hi⟩⟩
  rw [himg, Finset.card_image_of_injective _ c.vertexEmbedding.injective, Fin.card_Iio]

private def nerveOrderedCechIso (U : ι → Opens X)
    (hU : ∀ i, ((U i : Opens X) : Set X).Nonempty) :
    (nerveConstFunctor R U).orderedCechComplex ≅
      TauCeti.orderedSimplicialChainComplex (openCoverNerve U hU) R :=
  HomologicalComplex.Hom.isoOfComponents
    (fun p ↦
      let cellOf (s : {s : Finset ι // #s = p + 1})
          (h : PLift ((s.val.inf U : Opens X) : Set X).Nonempty) :
          RealizationCell (openCoverNerve U hU) p :=
        ⟨⟨s.val, (mem_openCoverNerve (U := U) (hU := hU)).mpr
          ⟨Finset.card_pos.mp (by rw [s.property]; omega), h.down⟩⟩, s.property⟩
      { hom := (nerveConstFunctor R U).orderedCechComplexDesc fun s ↦
          ModuleCat.ofHom (Finsupp.lmapDomain R R (cellOf s)) ≫
            eqToHom (TauCeti.orderedSimplicialChainComplex_X R p).symm
        inv := eqToHom (TauCeti.orderedSimplicialChainComplex_X R p) ≫
          ModuleCat.ofHom (Finsupp.linearCombination R fun c ↦
            ((nerveConstFunctor R U).orderedCechComplexι ⟨c.val.val, c.property⟩)
              (Finsupp.single (α := PLift ((c.val.val.inf U : Opens X) : Set X).Nonempty)
                ⟨((mem_openCoverNerve (U := U) (hU := hU)).mp c.val.property).2⟩ (1 : R)))
        hom_inv_id := by
          refine Functor.orderedCechComplex_hom_ext _ fun s ↦ ?_
          rw [Category.comp_id, Functor.ι_orderedCechComplexDesc_assoc, Category.assoc,
            eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          apply ModuleCat.hom_ext
          refine Finsupp.lhom_ext' fun h ↦ LinearMap.ext_ring ?_
          simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
            Finsupp.lsingle_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
            Finsupp.linearCombination_single, one_smul]
          rfl
        inv_hom_id := by
          rw [Category.assoc,
            ← cancel_epi (eqToHom (TauCeti.orderedSimplicialChainComplex_X R p).symm),
            eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id,
            ← cancel_mono (eqToHom (TauCeti.orderedSimplicialChainComplex_X R p))]
          simp only [Category.assoc, eqToHom_trans, eqToHom_refl]
          apply ModuleCat.hom_ext
          refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
          simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
            Finsupp.lsingle_apply, Finsupp.linearCombination_single, one_smul,
            ModuleCat.hom_id, LinearMap.id_apply]
          have hcomp := Functor.ι_orderedCechComplexDesc_assoc (nerveConstFunctor R U)
            (fun s : {s : Finset ι // #s = p + 1} ↦
              ModuleCat.ofHom (Finsupp.lmapDomain R R (cellOf s)) ≫
                eqToHom (TauCeti.orderedSimplicialChainComplex_X R p).symm)
            ⟨c.val.val, c.property⟩ (eqToHom (TauCeti.orderedSimplicialChainComplex_X R p))
          rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at hcomp
          exact (ConcreteCategory.congr_hom hcomp _).trans
            (by simp [Finsupp.lmapDomain_apply, cellOf]) })
    (by
      rintro _ p rfl
      refine Functor.orderedCechComplex_hom_ext _ fun s ↦ ?_
      rw [Functor.ι_orderedCechComplexDesc_assoc, Functor.ι_orderedCechComplex_d_assoc,
        TauCeti.orderedSimplicialChainComplex_d, Category.assoc, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp, Preadditive.sum_comp,
        ← cancel_mono (eqToHom (TauCeti.orderedSimplicialChainComplex_X R p))]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
        Preadditive.sum_comp, Preadditive.zsmul_comp, Functor.ι_orderedCechComplexDesc_assoc]
      apply ModuleCat.hom_ext
      refine Finsupp.lhom_ext' fun h ↦ LinearMap.ext_ring ?_
      let c : RealizationCell (openCoverNerve U hU) (p + 1) :=
        ⟨⟨s.val, (mem_openCoverNerve (U := U) (hU := hU)).mpr
          ⟨Finset.card_pos.mp (by rw [s.property]; omega), h.down⟩⟩, s.property⟩
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
        Finsupp.lsingle_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
        ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply]
      change TauCeti.OrderedSimplicialChain.boundary R p (Finsupp.single c (1 : R)) = _
      rw [TauCeti.OrderedSimplicialChain.boundary_single]
      let e : Fin (p + 2) ≃ s.val :=
        Equiv.ofBijective (fun j ↦ ⟨c.vertexEmbedding j, c.vertexEmbedding_mem j⟩)
          ⟨fun a b hab ↦ c.vertexEmbedding.injective (congrArg Subtype.val hab),
           fun ⟨k, hk⟩ ↦
             let ⟨j, _, hj⟩ := Finset.mem_image.mp (c.image_vertexEmbedding.symm ▸ hk)
             ⟨j, Subtype.ext hj⟩⟩
      symm
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcard : (s.val.filter (· < (e j).val)).card = (j : ℕ) :=
        card_filter_lt_vertexEmbedding c j
      rw [hcard, ← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one]
      congr 1
      change Finsupp.single _ (1 : R) = Finsupp.single _ (1 : R)
      congr 1
      exact RealizationCell.ext (c.face_val j).symm)

private lemma nerveOrderedCechIso_hom_naturality (U : ι → Opens X)
    (hU : ∀ i, ((U i : Opens X) : Set X).Nonempty) (V : ι → Opens Y)
    (hV : ∀ i, ((V i : Opens Y) : Set Y).Nonempty) (f : X ⟶ Y)
    (hf : ∀ i, Set.MapsTo f (U i) (V i)) :
    NatTrans.orderedCechComplexMap (nerveConstMap R U V f hf) ≫
        (nerveOrderedCechIso R V hV).hom =
      (nerveOrderedCechIso R U hU).hom ≫
        TauCeti.orderedSimplicialChainComplexMap R (openCoverNerveInclusion U hU V hV f hf) := by
  refine HomologicalComplex.hom_ext _ _ fun p ↦ Functor.orderedCechComplex_hom_ext _ fun s ↦ ?_
  simp only [HomologicalComplex.comp_f, TauCeti.orderedSimplicialChainComplexMap_f]
  dsimp only [nerveOrderedCechIso, HomologicalComplex.Hom.isoOfComponents_hom_f]
  rw [NatTrans.ι_orderedCechComplexMap_f_assoc, Functor.ι_orderedCechComplexDesc,
    Functor.ι_orderedCechComplexDesc_assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, ← cancel_mono (eqToHom (TauCeti.orderedSimplicialChainComplex_X R p))]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  apply ModuleCat.hom_ext
  refine Finsupp.lhom_ext' fun h ↦ LinearMap.ext_ring ?_
  dsimp only [nerveConstMap]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    Finsupp.lsingle_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  let c : RealizationCell (openCoverNerve U hU) p :=
    ⟨⟨s.val, (mem_openCoverNerve (U := U) (hU := hU)).mpr
      ⟨Finset.card_pos.mp (by rw [s.property]; omega), h.down⟩⟩, s.property⟩
  have hmono : StrictMonoOn (openCoverNerveInclusion U hU V hV f hf) (↑c.val.val : Set ι) :=
    fun _ _ _ _ hlt ↦ by simpa only [coe_openCoverNerveInclusion, id_eq] using hlt
  rw [TauCeti.OrderedSimplicialChain.map_single_of_strictMonoOn _ c hmono]
  congr 1
  refine RealizationCell.ext ?_
  rw [RealizationCell.map_face,
    TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply,
    coe_openCoverNerveInclusion, Finset.image_id]

end OrderedMachinery

end NerveMachinery

/-! ### The Natural Homological Nerve Theorem -/

section NerveTheorem

/-- Every contractible space is `k`-connected (`TopologicalSpace.IsNConnected`) for every
`k : ℕ`. -/
theorem isNConnected_of_contractibleSpace (k : ℕ) (Z : Type u) [TopologicalSpace Z]
    [ContractibleSpace Z] : TopologicalSpace.IsNConnected k Z :=
  TopologicalSpace.isNConnected_iff.mpr
    ⟨inferInstance, fun _ _ _ ↦ HomotopyGroup.subsingleton_of_contractibleSpace⟩

/-- **Hurewicz vanishing in reduced singular homology**: if `Z` is `k`-connected
(`TopologicalSpace.IsNConnected k Z`), then its reduced singular homology vanishes in all degrees
`q ≤ k` over any coefficient ring `R`. -/
theorem isZero_reducedSingularHomology_of_isNConnected {k : ℕ} {Z : Type u} [TopologicalSpace Z]
    (R : Type u) [Ring R] (hZ : TopologicalSpace.IsNConnected k Z) {q : ℕ} (hq : q ≤ k) :
    IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) q).obj (TopCat.of Z)) := by
  cases q with
  | zero =>
    have : PathConnectedSpace Z := hZ.pathConnectedSpace
    exact TauCeti.isZero_reducedSingularHomologyFunctor_zero _ (TopCat.of Z)
  | succ m =>
    exact (hZ.isZero_singularHomology R (Nat.succ_pos m) hq).of_iso
      ((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of R R) m).app _)

variable {X Y : TopCat.{u}} {ι : Type u} [LinearOrder ι]

/-- **The `k`-Acyclic Homological Nerve Theorem.** Let `U : ι → Opens X` be an open cover of `X`
by nonempty open sets whose nonempty finite intersections `U_s` have vanishing reduced singular
homology with coefficients in `R` in all degrees `q ≤ k`. Then `H_n(|openCoverNerve U hU|; R)` is
canonically isomorphic to `H_n(X; R)` for every `n ≤ k`. -/
def nerveHomologyIsoOfKAcyclic (R : Type u) [Ring R] (U : ι → Opens X)
    (hU : ∀ i, ((U i : Opens X) : Set X).Nonempty)
    (hcover : ⋃ i, (U i : Set X) = Set.univ) (k : ℕ)
    (hacyc : ∀ s : Finset ι, s.Nonempty → ((s.inf U : Opens X) : Set X).Nonempty →
      ∀ q ≤ k, IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) q).obj
        ((Opens.toTopCat X).obj (s.inf U))))
    {n : ℕ} (hn : n ≤ k) :
    ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj
        (TopCat.of (Realization (openCoverNerve U hU))) ≅
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj X :=
  let h1 := isIso_homologyMap_total_map_cechToNerveBicomplex R U k hacyc hn
  let h2 := isIso_homologyMap_of_quasiIso R _
    (TauCeti.quasiIso_cechTotalAugmentation U (ModuleCat.of R R) hcover) n
  (TauCeti.orderedSimplicialHomologyIsoSingularHomology (openCoverNerve U hU) R n).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso (nerveOrderedCechIso R U hU).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso (nerveBicomplexTotalIso R U) ≪≫
    (@asIso _ _ _ _ _ h1).symm ≪≫
    @asIso _ _ _ _ _ h2

/-- **Naturality of the `k`-acyclic homological nerve theorem.** A continuous map `f : X ⟶ Y`
carrying each `U i` into `V i` induces a commuting square between the nerve inclusion on singular
homology and `H_n(f; R)` for every `n ≤ k`. -/
@[reassoc]
theorem nerveHomologyIsoOfKAcyclic_hom_naturality (R : Type u) [Ring R]
    (U : ι → Opens X) (hU : ∀ i, ((U i : Opens X) : Set X).Nonempty)
    (hU_cover : ⋃ i, (U i : Set X) = Set.univ) (k : ℕ)
    (hU_acyc : ∀ s : Finset ι, s.Nonempty → ((s.inf U : Opens X) : Set X).Nonempty →
      ∀ q ≤ k, IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) q).obj
        ((Opens.toTopCat X).obj (s.inf U))))
    (V : ι → Opens Y) (hV : ∀ i, ((V i : Opens Y) : Set Y).Nonempty)
    (hV_cover : ⋃ i, (V i : Set Y) = Set.univ)
    (hV_acyc : ∀ s : Finset ι, s.Nonempty → ((s.inf V : Opens Y) : Set Y).Nonempty →
      ∀ q ≤ k, IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) q).obj
        ((Opens.toTopCat Y).obj (s.inf V))))
    (f : X ⟶ Y) (hf : ∀ i, Set.MapsTo f (U i) (V i)) {n : ℕ} (hn : n ≤ k) :
    ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
          (TopCat.ofHom (openCoverNerveInclusion U hU V hV f hf).realizationMap) ≫
        (nerveHomologyIsoOfKAcyclic R V hV hV_cover k hV_acyc hn).hom =
      (nerveHomologyIsoOfKAcyclic R U hU hU_cover k hU_acyc hn).hom ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map f := by
  have := isIso_homologyMap_total_map_cechToNerveBicomplex R U k hU_acyc hn
  have := isIso_homologyMap_total_map_cechToNerveBicomplex R V k hV_acyc hn
  have := isIso_homologyMap_of_quasiIso R _
    (TauCeti.quasiIso_cechTotalAugmentation U (ModuleCat.of R R) hU_cover) n
  have := isIso_homologyMap_of_quasiIso R _
    (TauCeti.quasiIso_cechTotalAugmentation V (ModuleCat.of R R) hV_cover) n
  have h1 :
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
            (TopCat.ofHom (openCoverNerveInclusion U hU V hV f hf).realizationMap) ≫
          (TauCeti.orderedSimplicialHomologyIsoSingularHomology (openCoverNerve V hV) R n).inv =
        (TauCeti.orderedSimplicialHomologyIsoSingularHomology (openCoverNerve U hU) R n).inv ≫
          HomologicalComplex.homologyMap
            (TauCeti.orderedSimplicialChainComplexMap R
              (openCoverNerveInclusion U hU V hV f hf)) n := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    let g := openCoverNerveInclusion U hU V hV f hf
    let hg : g.IsSimplicialApproximation g.realizationMap :=
      g.isSimplicialApproximation_realizationMap_iff.mpr rfl
    exact (hg.orderedSimplicialHomologyIsoSingularHomology_hom_naturality R n).symm
  have h2 :
      HomologicalComplex.homologyMap
            (TauCeti.orderedSimplicialChainComplexMap R
              (openCoverNerveInclusion U hU V hV f hf)) n ≫
          HomologicalComplex.homologyMap (nerveOrderedCechIso R V hV).inv n =
        HomologicalComplex.homologyMap (nerveOrderedCechIso R U hU).inv n ≫
          HomologicalComplex.homologyMap
            (NatTrans.orderedCechComplexMap (nerveConstMap R U V f hf)) n := by
    rw [← cancel_epi (HomologicalComplex.homologyMap (nerveOrderedCechIso R U hU).hom n),
      ← cancel_mono (HomologicalComplex.homologyMap (nerveOrderedCechIso R V hV).hom n)]
    simp only [Category.assoc, ← HomologicalComplex.homologyMap_comp,
      nerveOrderedCechIso_hom_naturality R U hU V hV f hf, Iso.hom_inv_id_assoc,
      Iso.inv_hom_id, Category.comp_id]
  have h3 :
      HomologicalComplex.homologyMap
            (NatTrans.orderedCechComplexMap (nerveConstMap R U V f hf)) n ≫
          HomologicalComplex.homologyMap (nerveBicomplexTotalIso R V).hom n =
        HomologicalComplex.homologyMap (nerveBicomplexTotalIso R U).hom n ≫
          HomologicalComplex.homologyMap
            (HomologicalComplex₂.total.map (nerveBicomplexMap R U V f hf)
              (ComplexShape.down ℕ)) n := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      nerveBicomplexTotalIso_hom_naturality R U V f hf]
  have htot :
      TauCeti.cechTotalMap U V f hf (ModuleCat.of R R) ≫
          HomologicalComplex₂.total.map (cechToNerveBicomplex R V) (ComplexShape.down ℕ) =
        HomologicalComplex₂.total.map (cechToNerveBicomplex R U) (ComplexShape.down ℕ) ≫
          HomologicalComplex₂.total.map (nerveBicomplexMap R U V f hf) (ComplexShape.down ℕ) := by
    refine HomologicalComplex.hom_ext _ _ fun m ↦ HomologicalComplex₂.total.hom_ext _ fun p q h ↦ ?_
    simp only [HomologicalComplex.comp_f, TauCeti.ιTotal_cechTotalMap_f_assoc,
      HomologicalComplex₂.ιTotal_map, HomologicalComplex₂.ιTotal_map_assoc]
    have hc := HomologicalComplex.congr_hom
      (HomologicalComplex.congr_hom (cechDoubleComplexMap_comp_cechToNerveBicomplex R U V f hf) p) q
    simp only [HomologicalComplex.comp_f] at hc
    rw [← Category.assoc, hc, Category.assoc]
  have h4 :
      HomologicalComplex.homologyMap
            (HomologicalComplex₂.total.map (nerveBicomplexMap R U V f hf)
              (ComplexShape.down ℕ)) n ≫
          (asIso (HomologicalComplex.homologyMap
            (HomologicalComplex₂.total.map (cechToNerveBicomplex R V)
              (ComplexShape.down ℕ)) n)).inv =
        (asIso (HomologicalComplex.homologyMap
            (HomologicalComplex₂.total.map (cechToNerveBicomplex R U)
              (ComplexShape.down ℕ)) n)).inv ≫
          HomologicalComplex.homologyMap (TauCeti.cechTotalMap U V f hf (ModuleCat.of R R)) n := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    simp only [asIso_hom, ← HomologicalComplex.homologyMap_comp, htot]
  have h5 := TauCeti.homologyMap_cechTotalMap_comp_cechTotalAugmentation U V f hf
    (ModuleCat.of R R) n
  change ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
          (TopCat.ofHom (openCoverNerveInclusion U hU V hV f hf).realizationMap) ≫
        (TauCeti.orderedSimplicialHomologyIsoSingularHomology (openCoverNerve V hV) R n).inv ≫
        HomologicalComplex.homologyMap (nerveOrderedCechIso R V hV).inv n ≫
        HomologicalComplex.homologyMap (nerveBicomplexTotalIso R V).hom n ≫
        (asIso (HomologicalComplex.homologyMap
          (HomologicalComplex₂.total.map (cechToNerveBicomplex R V)
            (ComplexShape.down ℕ)) n)).inv ≫
        HomologicalComplex.homologyMap (TauCeti.cechTotalAugmentation V (ModuleCat.of R R)) n =
      (TauCeti.orderedSimplicialHomologyIsoSingularHomology (openCoverNerve U hU) R n).inv ≫
        HomologicalComplex.homologyMap (nerveOrderedCechIso R U hU).inv n ≫
        HomologicalComplex.homologyMap (nerveBicomplexTotalIso R U).hom n ≫
        (asIso (HomologicalComplex.homologyMap
          (HomologicalComplex₂.total.map (cechToNerveBicomplex R U)
            (ComplexShape.down ℕ)) n)).inv ≫
        HomologicalComplex.homologyMap (TauCeti.cechTotalAugmentation U (ModuleCat.of R R)) n ≫
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map f
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, reassoc_of% h4, h5]
  rfl

/-- **The `k`-Connected Homological Nerve Theorem.** If `U : ι → Opens X` is an open cover of `X`
by nonempty open sets whose nonempty finite intersections are `k`-connected
(`TopologicalSpace.IsNConnected k`), then `H_n(|openCoverNerve U hU|; R) ≅ H_n(X; R)` for every
`n ≤ k`. -/
def nerveHomologyIsoOfKConnected (R : Type u) [Ring R] (U : ι → Opens X)
    (hU : ∀ i, ((U i : Opens X) : Set X).Nonempty)
    (hcover : ⋃ i, (U i : Set X) = Set.univ) (k : ℕ)
    (hconn : ∀ s : Finset ι, s.Nonempty → ((s.inf U : Opens X) : Set X).Nonempty →
      TopologicalSpace.IsNConnected k ↥((s.inf U : Opens X) : Set X))
    {n : ℕ} (hn : n ≤ k) :
    ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj
        (TopCat.of (Realization (openCoverNerve U hU))) ≅
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj X :=
  nerveHomologyIsoOfKAcyclic R U hU hcover k
    (fun s hs hne _ hq ↦ isZero_reducedSingularHomology_of_isNConnected R (hconn s hs hne) hq) hn

/-- **Naturality of the `k`-connected homological nerve theorem.** -/
@[reassoc]
theorem nerveHomologyIsoOfKConnected_hom_naturality (R : Type u) [Ring R]
    (U : ι → Opens X) (hU : ∀ i, ((U i : Opens X) : Set X).Nonempty)
    (hU_cover : ⋃ i, (U i : Set X) = Set.univ) (k : ℕ)
    (hU_conn : ∀ s : Finset ι, s.Nonempty → ((s.inf U : Opens X) : Set X).Nonempty →
      TopologicalSpace.IsNConnected k ↥((s.inf U : Opens X) : Set X))
    (V : ι → Opens Y) (hV : ∀ i, ((V i : Opens Y) : Set Y).Nonempty)
    (hV_cover : ⋃ i, (V i : Set Y) = Set.univ)
    (hV_conn : ∀ s : Finset ι, s.Nonempty → ((s.inf V : Opens Y) : Set Y).Nonempty →
      TopologicalSpace.IsNConnected k ↥((s.inf V : Opens Y) : Set Y))
    (f : X ⟶ Y) (hf : ∀ i, Set.MapsTo f (U i) (V i)) {n : ℕ} (hn : n ≤ k) :
    ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
          (TopCat.ofHom (openCoverNerveInclusion U hU V hV f hf).realizationMap) ≫
        (nerveHomologyIsoOfKConnected R V hV hV_cover k hV_conn hn).hom =
      (nerveHomologyIsoOfKConnected R U hU hU_cover k hU_conn hn).hom ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map f :=
  nerveHomologyIsoOfKAcyclic_hom_naturality R U hU hU_cover k _ V hV hV_cover _ f hf hn

/-- **The Homological Nerve Theorem for acyclic open covers.** Let `U : ι → Opens X` be an open
cover of `X` by nonempty open sets such that every nonempty finite intersection `U_s` has vanishing
reduced singular homology with coefficients in a ring `R`. Then the singular homology of the
geometric realization `|openCoverNerve U hU|` is canonically isomorphic to `H_n(X; R)`. -/
def nerveHomologyIsoOfAcyclic (R : Type u) [Ring R] (U : ι → Opens X)
    (hU : ∀ i, ((U i : Opens X) : Set X).Nonempty)
    (hcover : ⋃ i, (U i : Set X) = Set.univ)
    (hacyc : ∀ s : Finset ι, s.Nonempty → ((s.inf U : Opens X) : Set X).Nonempty →
      ∀ q, IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) q).obj
        ((Opens.toTopCat X).obj (s.inf U))))
    (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj
        (TopCat.of (Realization (openCoverNerve U hU))) ≅
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj X :=
  nerveHomologyIsoOfKAcyclic R U hU hcover n (fun s hs hne q _ ↦ hacyc s hs hne q) le_rfl

/-- **Naturality of the homological nerve theorem for acyclic open covers.** A continuous map
`f : X ⟶ Y` carrying each `U i` into `V i` induces a commuting square between the nerve inclusion
on singular homology and `H_n(f; R)`. -/
@[reassoc]
theorem nerveHomologyIsoOfAcyclic_hom_naturality (R : Type u) [Ring R]
    (U : ι → Opens X) (hU : ∀ i, ((U i : Opens X) : Set X).Nonempty)
    (hU_cover : ⋃ i, (U i : Set X) = Set.univ)
    (hU_acyc : ∀ s : Finset ι, s.Nonempty → ((s.inf U : Opens X) : Set X).Nonempty →
      ∀ q, IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) q).obj
        ((Opens.toTopCat X).obj (s.inf U))))
    (V : ι → Opens Y) (hV : ∀ i, ((V i : Opens Y) : Set Y).Nonempty)
    (hV_cover : ⋃ i, (V i : Set Y) = Set.univ)
    (hV_acyc : ∀ s : Finset ι, s.Nonempty → ((s.inf V : Opens Y) : Set Y).Nonempty →
      ∀ q, IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) q).obj
        ((Opens.toTopCat Y).obj (s.inf V))))
    (f : X ⟶ Y) (hf : ∀ i, Set.MapsTo f (U i) (V i)) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
          (TopCat.ofHom (openCoverNerveInclusion U hU V hV f hf).realizationMap) ≫
        (nerveHomologyIsoOfAcyclic R V hV hV_cover hV_acyc n).hom =
      (nerveHomologyIsoOfAcyclic R U hU hU_cover hU_acyc n).hom ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map f :=
  nerveHomologyIsoOfKAcyclic_hom_naturality R U hU hU_cover n _ V hV hV_cover _ f hf le_rfl

/-- **The Natural Homological Nerve Theorem for good open covers.** If `U : ι → Opens X` is an open
cover of `X` by nonempty open sets whose nonempty finite intersections are contractible, then for
every ring `R` and degree `n`, `H_n(|openCoverNerve U hU|; R) ≅ H_n(X; R)`. -/
def nerveHomologyIso (U : ι → Opens X) (hU : ∀ i, ((U i : Opens X) : Set X).Nonempty)
    (hcover : ⋃ i, (U i : Set X) = Set.univ)
    (hgood : ∀ s : Finset ι, s.Nonempty → ((s.inf U : Opens X) : Set X).Nonempty →
      ContractibleSpace ↥((s.inf U : Opens X) : Set X))
    (R : Type u) [Ring R] (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj
        (TopCat.of (Realization (openCoverNerve U hU))) ≅
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj X :=
  nerveHomologyIsoOfAcyclic R U hU hcover (fun s hs hne q ↦ by
    have : ContractibleSpace ((Opens.toTopCat X).obj (s.inf U)) := hgood s hs hne
    exact TauCeti.isZero_reducedSingularHomologyFunctor_of_contractibleSpace _ _ q) n

/-- **Naturality of the homological nerve theorem for good open covers.** -/
@[reassoc]
theorem nerveHomologyIso_hom_naturality
    (U : ι → Opens X) (hU : ∀ i, ((U i : Opens X) : Set X).Nonempty)
    (hU_cover : ⋃ i, (U i : Set X) = Set.univ)
    (hU_good : ∀ s : Finset ι, s.Nonempty → ((s.inf U : Opens X) : Set X).Nonempty →
      ContractibleSpace ↥((s.inf U : Opens X) : Set X))
    (V : ι → Opens Y) (hV : ∀ i, ((V i : Opens Y) : Set Y).Nonempty)
    (hV_cover : ⋃ i, (V i : Set Y) = Set.univ)
    (hV_good : ∀ s : Finset ι, s.Nonempty → ((s.inf V : Opens Y) : Set Y).Nonempty →
      ContractibleSpace ↥((s.inf V : Opens Y) : Set Y))
    (f : X ⟶ Y) (hf : ∀ i, Set.MapsTo f (U i) (V i)) (R : Type u) [Ring R] (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
          (TopCat.ofHom (openCoverNerveInclusion U hU V hV f hf).realizationMap) ≫
        (nerveHomologyIso V hV hV_cover hV_good R n).hom =
      (nerveHomologyIso U hU hU_cover hU_good R n).hom ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map f :=
  nerveHomologyIsoOfAcyclic_hom_naturality R U hU hU_cover _ V hV hV_cover _ f hf n

/-- If a map of spaces carrying a good open cover `U` into a good open cover `V` induces an
isomorphism on `H_n(-; R)`, then the induced nerve inclusion also induces an isomorphism on
`H_n(-; R)`. -/
theorem isIso_singularHomology_map_nerveInclusion_of_isIso
    (U : ι → Opens X) (hU : ∀ i, ((U i : Opens X) : Set X).Nonempty)
    (hU_cover : ⋃ i, (U i : Set X) = Set.univ)
    (hU_good : ∀ s : Finset ι, s.Nonempty → ((s.inf U : Opens X) : Set X).Nonempty →
      ContractibleSpace ↥((s.inf U : Opens X) : Set X))
    (V : ι → Opens Y) (hV : ∀ i, ((V i : Opens Y) : Set Y).Nonempty)
    (hV_cover : ⋃ i, (V i : Set Y) = Set.univ)
    (hV_good : ∀ s : Finset ι, s.Nonempty → ((s.inf V : Opens Y) : Set Y).Nonempty →
      ContractibleSpace ↥((s.inf V : Opens Y) : Set Y))
    (f : X ⟶ Y) (hf : ∀ i, Set.MapsTo f (U i) (V i)) (R : Type u) [Ring R] (n : ℕ)
    [IsIso (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map f)] :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
      (TopCat.ofHom (openCoverNerveInclusion U hU V hV f hf).realizationMap)) := by
  have hsq := nerveHomologyIso_hom_naturality U hU hU_cover hU_good V hV hV_cover hV_good f hf R n
  have hcomp : IsIso (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
        (TopCat.ofHom (openCoverNerveInclusion U hU V hV f hf).realizationMap) ≫
      (nerveHomologyIso V hV hV_cover hV_good R n).hom) := by
    rw [hsq]; infer_instance
  exact IsIso.of_isIso_comp_right _ (nerveHomologyIso V hV hV_cover hV_good R n).hom

/-- If a homotopy equivalence `e : X ≃ₕ Y` carries a good open cover `U` into a good open cover
`V`, then the induced nerve inclusion induces an isomorphism on `H_n(-; R)` in every degree `n`. -/
theorem isIso_singularHomology_map_nerveInclusion_of_homotopyEquiv
    (U : ι → Opens X) (hU : ∀ i, ((U i : Opens X) : Set X).Nonempty)
    (hU_cover : ⋃ i, (U i : Set X) = Set.univ)
    (hU_good : ∀ s : Finset ι, s.Nonempty → ((s.inf U : Opens X) : Set X).Nonempty →
      ContractibleSpace ↥((s.inf U : Opens X) : Set X))
    (V : ι → Opens Y) (hV : ∀ i, ((V i : Opens Y) : Set Y).Nonempty)
    (hV_cover : ⋃ i, (V i : Set Y) = Set.univ)
    (hV_good : ∀ s : Finset ι, s.Nonempty → ((s.inf V : Opens Y) : Set Y).Nonempty →
      ContractibleSpace ↥((s.inf V : Opens Y) : Set Y))
    (e : ContinuousMap.HomotopyEquiv X Y) (he : ∀ i, Set.MapsTo e (U i) (V i))
    (R : Type u) [Ring R] (n : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
      (TopCat.ofHom
        (openCoverNerveInclusion U hU V hV (TopCat.ofHom e.toFun) he).realizationMap)) := by
  have : IsIso (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
      (TopCat.ofHom e.toFun)) := by
    refine ⟨((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
        (TopCat.ofHom e.invFun), ?_, ?_⟩
    · rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id
        ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)) X]
      exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
        (f := TopCat.ofHom e.toFun ≫ TopCat.ofHom e.invFun) (g := 𝟙 X)
        e.left_inv.some (ModuleCat.of R R) n
    · rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id
        ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)) Y]
      exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
        (f := TopCat.ofHom e.invFun ≫ TopCat.ofHom e.toFun) (g := 𝟙 Y)
        e.right_inv.some (ModuleCat.of R R) n
  exact isIso_singularHomology_map_nerveInclusion_of_isIso U hU hU_cover hU_good
    V hV hV_cover hV_good (TopCat.ofHom e.toFun) he R n

end NerveTheorem

/-! ### Order-free nerve theorem for open families in an ambient topological space -/

section OpenFamilyUnion

@[instance_reducible]
private def canonicalLinearOrder (ι : Type u) : LinearOrder ι :=
  let : DecidableRel (WellOrderingRel (α := ι)) := Classical.decRel _
  linearOrderOfSTO WellOrderingRel

private def familyOpens {Z : Type u} [TopologicalSpace Z] {ι : Type u}
    (U : ι → Set Z) (hopen : ∀ i, IsOpen (U i)) : ι → Opens (TopCat.of ↥(⋃ i, U i)) :=
  fun i ↦ ⟨Subtype.val ⁻¹' U i, (hopen i).preimage continuous_subtypeVal⟩

private lemma familyOpens_nonempty {Z : Type u} [TopologicalSpace Z] {ι : Type u}
    (U : ι → Set Z) (hopen : ∀ i, IsOpen (U i)) (hU : ∀ i, (U i).Nonempty) (i : ι) :
    ((familyOpens U hopen i : Opens (TopCat.of ↥(⋃ i, U i))) : Set ↥(⋃ i, U i)).Nonempty :=
  let ⟨x, hx⟩ := hU i
  ⟨⟨x, Set.mem_iUnion.mpr ⟨i, hx⟩⟩, hx⟩

private lemma familyOpens_cover {Z : Type u} [TopologicalSpace Z] {ι : Type u}
    (U : ι → Set Z) (hopen : ∀ i, IsOpen (U i)) :
    ⋃ i, ((familyOpens U hopen i : Opens (TopCat.of ↥(⋃ i, U i))) : Set ↥(⋃ i, U i)) =
      Set.univ := by
  ext ⟨x, hx⟩
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  exact ⟨i, hi⟩

private lemma mem_familyOpens_finset_inf {Z : Type u} [TopologicalSpace Z] {ι : Type u}
    (U : ι → Set Z) (hopen : ∀ i, IsOpen (U i)) (s : Finset ι) (y : ↥(⋃ i, U i)) :
    y ∈ ((s.inf (familyOpens U hopen) : Opens (TopCat.of ↥(⋃ i, U i))) : Set ↥(⋃ i, U i)) ↔
      y.val ∈ ⋂ i ∈ s, U i := by
  rw [Opens.coe_finset_inf]
  simp only [Finset.inf_eq_iInf, Set.iInf_eq_iInter, Set.mem_iInter, Function.comp_apply,
    familyOpens, Opens.coe_mk, Set.mem_preimage]

private lemma nerve_eq_openCoverNerve {Z : Type u} [TopologicalSpace Z] {ι : Type u}
    (U : ι → Set Z) (hopen : ∀ i, IsOpen (U i)) (hU : ∀ i, (U i).Nonempty) :
    nerve U hU =
      openCoverNerve (familyOpens U hopen) (familyOpens_nonempty U hopen hU) := by
  ext σ
  change σ.Nonempty ∧ (⋂ i ∈ σ, U i).Nonempty ↔
    σ.Nonempty ∧ ((σ.inf (familyOpens U hopen) : Opens (TopCat.of ↥(⋃ i, U i))) :
      Set ↥(⋃ i, U i)).Nonempty
  constructor
  · rintro ⟨⟨i, hi⟩, x, hx⟩
    exact ⟨⟨i, hi⟩, ⟨x, Set.mem_iUnion.mpr ⟨i, (Set.mem_iInter₂.mp hx) i hi⟩⟩,
      (mem_familyOpens_finset_inf U hopen σ _).mpr hx⟩
  · rintro ⟨hσ, y, hy⟩
    exact ⟨hσ, y.val, (mem_familyOpens_finset_inf U hopen σ y).mp hy⟩

private lemma familyOpens_inf_contractible {Z : Type u} [TopologicalSpace Z] {ι : Type u}
    (U : ι → Set Z) (hopen : ∀ i, IsOpen (U i))
    (hgood : ∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ s, U i))
    (s : Finset ι) (hs : s.Nonempty)
    (hne : ((s.inf (familyOpens U hopen) : Opens (TopCat.of ↥(⋃ i, U i))) :
      Set ↥(⋃ i, U i)).Nonempty) :
    ContractibleSpace ↥((s.inf (familyOpens U hopen) : Opens (TopCat.of ↥(⋃ i, U i))) :
      Set ↥(⋃ i, U i)) := by
  have hne' : (⋂ i ∈ s, U i).Nonempty :=
    let ⟨y, hy⟩ := hne; ⟨y.val, (mem_familyOpens_finset_inf U hopen s y).mp hy⟩
  have : ContractibleSpace ↥(⋂ i ∈ s, U i) := hgood s hs hne'
  obtain ⟨i₀, hi₀⟩ := hs
  let e : ↥(⋂ i ∈ s, U i) ≃ₜ
      ↥((s.inf (familyOpens U hopen) : Opens (TopCat.of ↥(⋃ i, U i))) : Set ↥(⋃ i, U i)) :=
    { toFun := fun x ↦
        ⟨⟨x.val, Set.mem_iUnion.mpr ⟨i₀, (Set.mem_iInter₂.mp x.property) i₀ hi₀⟩⟩,
          (mem_familyOpens_finset_inf U hopen s _).mpr x.property⟩
      invFun := fun y ↦ ⟨y.val.val, (mem_familyOpens_finset_inf U hopen s y.val).mp y.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _ }
  exact e.symm.contractibleSpace

@[reassoc]
private lemma eqToHom_realizationMap_naturality {ι : Type u}
    {K₁ K₁' K₂ K₂' : AbstractSimplicialComplex ι}
    (h₁ : K₁ = K₁') (h₂ : K₂ = K₂') (h12 : K₁ ≤ K₂) (h12' : K₁' ≤ K₂')
    (R : Type u) [Ring R] (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
          (TopCat.ofHom ⟨AbstractSimplicialComplex.realizationMap h12,
            AbstractSimplicialComplex.continuous_realizationMap h12⟩) ≫
        eqToHom (congrArg (fun K ↦
          ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj
            (TopCat.of (Realization K))) h₂) =
      eqToHom (congrArg (fun K ↦
          ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj
            (TopCat.of (Realization K))) h₁) ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
          (TopCat.ofHom ⟨AbstractSimplicialComplex.realizationMap h12',
            AbstractSimplicialComplex.continuous_realizationMap h12'⟩) := by
  subst h₁; subst h₂; simp

/-- **The Homological Nerve Theorem for a union of open sets in an ambient space** (requiring no
`LinearOrder` on the index type `ι`). -/
def nerveHomologyIsoUnion {Z : Type u} [TopologicalSpace Z] {ι : Type u}
    (U : ι → Set Z) (hopen : ∀ i, IsOpen (U i)) (hU : ∀ i, (U i).Nonempty)
    (hgood : ∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ s, U i))
    (R : Type u) [Ring R] (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj
        (TopCat.of (Realization (nerve U hU))) ≅
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj
        (TopCat.of ↥(⋃ i, U i)) :=
  let : LinearOrder ι := canonicalLinearOrder ι
  eqToIso (congrArg (fun K ↦
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj
        (TopCat.of (Realization K)))
      (nerve_eq_openCoverNerve U hopen hU)) ≪≫
    nerveHomologyIso (familyOpens U hopen) (familyOpens_nonempty U hopen hU)
      (familyOpens_cover U hopen) (familyOpens_inf_contractible U hopen hgood) R n

/-- **Naturality of the union nerve isomorphism under pointwise inclusions `U i ⊆ V i`** (requiring
no `LinearOrder` on `ι`). -/
@[reassoc]
theorem nerveHomologyIsoUnion_hom_naturality {Z : Type u} [TopologicalSpace Z] {ι : Type u}
    (U : ι → Set Z) (hU_open : ∀ i, IsOpen (U i)) (hU : ∀ i, (U i).Nonempty)
    (hU_good : ∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ s, U i))
    (V : ι → Set Z) (hV_open : ∀ i, IsOpen (V i)) (hV : ∀ i, (V i).Nonempty)
    (hV_good : ∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, V i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ s, V i))
    (hUV : ∀ i, U i ⊆ V i) (R : Type u) [Ring R] (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
          (TopCat.ofHom ⟨AbstractSimplicialComplex.realizationMap (nerve_mono hU hV hUV),
            AbstractSimplicialComplex.continuous_realizationMap _⟩) ≫
        (nerveHomologyIsoUnion V hV_open hV hV_good R n).hom =
      (nerveHomologyIsoUnion U hU_open hU hU_good R n).hom ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
          (TopCat.ofHom ⟨Set.inclusion (Set.iUnion_mono hUV),
            continuous_inclusion (Set.iUnion_mono hUV)⟩) := by
  let : LinearOrder ι := canonicalLinearOrder ι
  let incTop : TopCat.of ↥(⋃ i, U i) ⟶ TopCat.of ↥(⋃ i, V i) :=
    TopCat.ofHom ⟨Set.inclusion (Set.iUnion_mono hUV), continuous_inclusion (Set.iUnion_mono hUV)⟩
  have hmaps : ∀ i, Set.MapsTo incTop (familyOpens U hU_open i) (familyOpens V hV_open i) :=
    fun i _ hx ↦ hUV i hx
  have hnat := nerveHomologyIso_hom_naturality
    (familyOpens U hU_open) (familyOpens_nonempty U hU_open hU) (familyOpens_cover U hU_open)
    (familyOpens_inf_contractible U hU_open hU_good)
    (familyOpens V hV_open) (familyOpens_nonempty V hV_open hV) (familyOpens_cover V hV_open)
    (familyOpens_inf_contractible V hV_open hV_good) incTop hmaps R n
  have hmap_eq :
      TopCat.ofHom (openCoverNerveInclusion (familyOpens U hU_open)
          (familyOpens_nonempty U hU_open hU) (familyOpens V hV_open)
          (familyOpens_nonempty V hV_open hV) incTop hmaps).realizationMap =
        TopCat.ofHom ⟨AbstractSimplicialComplex.realizationMap
            (openCoverNerve_le (familyOpens U hU_open) (familyOpens_nonempty U hU_open hU)
              (familyOpens V hV_open) (familyOpens_nonempty V hV_open hV) incTop hmaps),
          AbstractSimplicialComplex.continuous_realizationMap _⟩ :=
    TopCat.hom_ext (ContinuousMap.ext fun x ↦
      congrFun (PreAbstractSimplicialComplex.SimplicialMap.realizationMap_inclusion _) x)
  rw [hmap_eq] at hnat
  dsimp only [nerveHomologyIsoUnion, Iso.trans_hom, eqToIso.hom]
  rw [eqToHom_realizationMap_naturality_assoc
    (nerve_eq_openCoverNerve U hU_open hU)
    (nerve_eq_openCoverNerve V hV_open hV)
    (nerve_mono hU hV hUV)
    (openCoverNerve_le _ _ _ _ incTop hmaps) R n, hnat, Category.assoc]

/-- If the union `⋃ i, U i` of a good open family has vanishing `n`-th singular homology, then so
does the geometric realization of its nerve `|nerve U hU|`. -/
theorem isZero_singularHomology_nerve_of_isZero_union
    {Z : Type u} [TopologicalSpace Z] {ι : Type u}
    (U : ι → Set Z) (hopen : ∀ i, IsOpen (U i)) (hU : ∀ i, (U i).Nonempty)
    (hgood : ∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ s, U i))
    (R : Type u) [Ring R] (n : ℕ)
    (hzero : IsZero (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj
      (TopCat.of ↥(⋃ i, U i)))) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj
      (TopCat.of (Realization (nerve U hU)))) :=
  hzero.of_iso (nerveHomologyIsoUnion U hopen hU hgood R n)

end OpenFamilyUnion

end AbstractSimplicialComplex
