/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialSpace.Basic
public import PaperLib.CategoryTheory.HigherToposAlgebra.RealizationCW
public import Mathlib.Topology.CWComplex.Abstract.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Op
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Realization
public import TauCeti.Topology.CWComplex.Classical.FiniteCWType
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence

import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Ball
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence
import TauCeti.Topology.CWComplex.Abstract.Classical
import TauCeti.Topology.Homotopy.Extension.CWComplex

/-!
# CW-Complex Structure on Geometric Realizations of Simplicial Sets

Constructs the canonical categorical and classical CW-complex structures on `|X| = SSet.toTop.obj X`
for any `X : SSet.{u}`, relative CW structures for monomorphisms, finiteness bridges, horn
contractibility, realization of simplicial weak homotopy equivalences, and natural opposite
realization homeomorphisms `|X.op| ≃ₜ |X|` and `|nerve Cᵒᵖ| ≃ₜ |nerve C|`.

## Main declarations

* `SSet.stdSimplexToTopIsoDisk`, `SSet.boundaryToTopIsoDiskBoundary`,
  `SSet.boundaryToTopArrowIso`: identifies `(|Δ[n]|, |∂Δ[n]|)` with `(𝔻 n, ∂𝔻 n)`.
* `SSet.toTopRelativeCWComplexOfMono`, `SSet.toTopCWComplex`, `SSet.instT2SpaceToTop`,
  `SSet.toTopClassicalCWComplex`, `SSet.toTopClassicalCWComplexCellEquiv`, `SSet.instCWTypeToTop`:
  CW structures, Hausdorffness, and `TauCeti.CWType |X|`.
* `SSet.isClosedEmbedding_toTop_subcomplex_ι`,
  `SSet.hasHomotopyExtensionProperty_range_toTop_map_of_mono`: monomorphisms realize to closed
  cofibrations (re-exporting `SSet.isClosedEmbedding_toTop_map_of_mono` from
  `PaperLib.CategoryTheory.HigherToposAlgebra.RealizationCW`).
* `SSet.nonDegenerateSigmaEquivN`, `SSet.finite_iff_finite_sigma_nonDegenerate`,
  `SSet.finite_toTopClassicalCWComplex`, `SSet.instFiniteCWTypeToTop`: finite CW type for finite
  `X`.
* `SSet.instContractibleSpaceToTopHorn`, `SSet.isWeakHomotopyEquivalence_toTop_map`: horn
  contractibility and realization of weak homotopy equivalences (re-exporting
  `SSet.IsWeakHomotopyEquivalence.toTopHomotopyEquiv` from
  `TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Realization`).
* `SSet.toTopOpIso`, `SSet.opFunctorCompToTopIso`, `SSet.toTopOpHomeomorph`,
  `CategoryTheory.nerve.toTopOpIso`, `CategoryTheory.nerve.toTopOpHomeomorph`: natural opposite
  realization homeomorphisms.

## References

* Oren Ben-Bassat, *On a Conjecture of Fiedorowicz*, arXiv:2610.38760 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open CategoryTheory Limits Opposite Convexity Topology HomotopicalAlgebra
open scoped Simplicial ContinuousMap

universe u

namespace SSet

/-! ### 1. Realization of `(Δ[n], ∂Δ[n])` as `(𝔻 n, ∂𝔻 n)` -/

section SimplexDiskPair

private noncomputable def stdSimplexHomeomorphClosedBall (n : ℕ) :
    StdSimplex ℝ (Fin (n + 1)) ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  (AbstractSimplicialComplex.realizationTopHomeomorphStdSimplex (ι := Fin (n + 1))).symm.trans
    (AbstractSimplicialComplex.realizationTopHomeomorphClosedBall n)

private lemma norm_stdSimplexHomeomorphClosedBall_eq_one_iff (n : ℕ)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    ‖(stdSimplexHomeomorphClosedBall n w).val‖ = 1 ↔ ∃ j : Fin (n + 1), w.weights j = 0 := by
  rw [stdSimplexHomeomorphClosedBall, Homeomorph.trans_apply,
    AbstractSimplicialComplex.realizationTopHomeomorphClosedBall_norm_eq_one_iff,
    show ((AbstractSimplicialComplex.realizationTopHomeomorphStdSimplex
      (ι := Fin (n + 1))).symm w).val = w.weights from Finsupp.ext fun i ↦
      AbstractSimplicialComplex.realizationTopHomeomorphStdSimplex_symm_apply_val w i,
    ne_eq, Finset.eq_univ_iff_forall]
  simp [Finsupp.mem_support_iff]

/-- Canonical isomorphism `|Δ[n]| ≅ 𝔻 n` in `TopCat.{u}` identifying the geometric realization
of the standard `n`-simplex with the Euclidean `n`-disk. -/
noncomputable def stdSimplexToTopIsoDisk (n : ℕ) :
    |(Δ[n] : SSet.{u})| ≅ TopCat.disk.{u} n :=
  TopCat.isoOfHomeo <| (SimplexCategory.toTopHomeo ⦋n⦌).trans <|
    (stdSimplexHomeomorphClosedBall n).trans Homeomorph.ulift.symm

private lemma toTop_boundary_map_mem_sphere {n : ℕ} (z : |(∂Δ[n] : SSet.{u})|) :
    ((stdSimplexToTopIsoDisk.{u} n).hom (toTop.map ∂Δ[n].ι z)).down.val ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  obtain ⟨m, x, w, rfl⟩ := exists_toTopObjMk z
  rw [mem_sphere_zero_iff_norm]
  change ‖(stdSimplexHomeomorphClosedBall n
    (⦋n⦌.toTopHomeo (toTop.map ∂Δ[n].ι (toTopObjMk x w)))).val‖ = 1
  rw [norm_stdSimplexHomeomorphClosedBall_eq_one_iff, toTop_map_toTopObjMk]
  change ∃ j, (⦋n⦌.toTopHomeo (toTopObjMk x.val w)).weights j = 0
  rw [stdSimplex.toTopHomeo_toTopObjMk]
  obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range x.val).1 x.property
  refine ⟨j, ?_⟩
  rw [StdSimplex.weights_map_apply]
  exact Finset.sum_eq_zero fun a ha ↦ False.elim (hj ⟨a, (Finset.mem_filter.1 ha).2⟩)

private noncomputable def boundaryToDiskBoundary (n : ℕ) :
    |(∂Δ[n] : SSet.{u})| ⟶ TopCat.diskBoundary.{u} n :=
  TopCat.ofHom ⟨fun z ↦ ULift.up ⟨_, toTop_boundary_map_mem_sphere z⟩, by fun_prop⟩

private lemma boundaryToDiskBoundary_comp_incl (n : ℕ) :
    boundaryToDiskBoundary.{u} n ≫ TopCat.diskBoundaryInclusion n =
      toTop.map ∂Δ[n].ι ≫ (stdSimplexToTopIsoDisk n).hom := by
  ext z; exact ULift.ext (Subtype.ext rfl)

private lemma isIso_boundaryToDiskBoundary (n : ℕ) : IsIso (boundaryToDiskBoundary.{u} n) := by
  have hcomp := boundaryToDiskBoundary_comp_incl.{u} n
  have hce₁ : IsClosedEmbedding (toTop.{u}.map ∂Δ[n].ι ≫ (stdSimplexToTopIsoDisk.{u} n).hom) :=
    (TopCat.homeoOfIso (stdSimplexToTopIsoDisk.{u} n)).isClosedEmbedding.comp
      (isClosedEmbedding_toTop_map_of_mono ∂Δ[n].ι)
  have hce₂ : IsClosedEmbedding (TopCat.diskBoundaryInclusion.{u} n) :=
    TauCeti.TopCat.isClosedEmbedding_diskBoundaryInclusion n
  have hce : IsClosedEmbedding (boundaryToDiskBoundary.{u} n) :=
    (hce₂.of_comp_iff (f := boundaryToDiskBoundary.{u} n)).1 <| by
      convert hce₁ using 1; exact funext fun z ↦ ConcreteCategory.congr_hom hcomp z
  have hsurj : Function.Surjective (boundaryToDiskBoundary.{u} n) := by
    cases n with
    | zero =>
      intro s
      have h1 : ‖s.down.val‖ = 1 := mem_sphere_zero_iff_norm.1 s.down.property
      simp [Subsingleton.elim s.down.val 0] at h1
    | succ m =>
      intro s
      let w : StdSimplex ℝ (Fin (m + 2)) :=
        (stdSimplexHomeomorphClosedBall (m + 1)).symm
          ⟨s.down.val, Metric.sphere_subset_closedBall s.down.property⟩
      have hw : ∃ j : Fin (m + 2), w.weights j = 0 := by
        rw [← norm_stdSimplexHomeomorphClosedBall_eq_one_iff]
        simp [w, mem_sphere_zero_iff_norm.1 s.down.property]
      obtain ⟨j, hj⟩ := hw
      have hbij : Set.BijOn j.succAbove
          (j.succAbove ⁻¹' (w.weights.support : Set (Fin (m + 2)))) w.weights.support :=
        ⟨fun _ hx ↦ hx, (Fin.succAbove_right_injective (p := j)).injOn, fun k hk ↦ by
          obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq
            (show k ≠ j from fun hij ↦ Finsupp.mem_support_iff.1 hk (hij ▸ hj))
          exact ⟨i, by simpa [hi] using hk, hi⟩⟩
      let u : StdSimplex ℝ (Fin (m + 1)) := w.comap hbij
      refine ⟨toTopObjMk ((boundary.ι j).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋m⦌))) u, ?_⟩
      refine ULift.ext (Subtype.ext ?_)
      change (stdSimplexHomeomorphClosedBall (m + 1) (⦋m + 1⦌.toTopHomeo
        (toTop.map ∂Δ[m + 1].ι (toTopObjMk _ u)))).val = s.down.val
      rw [toTop_map_toTopObjMk, stdSimplex.toTopHomeo_toTopObjMk]
      have hmap : StdSimplex.map j.succAbove u = w := StdSimplex.map_comap w hbij
      change (stdSimplexHomeomorphClosedBall (m + 1) (StdSimplex.map j.succAbove u)).val =
          s.down.val
      rw [hmap]
      exact congrArg Subtype.val ((stdSimplexHomeomorphClosedBall (m + 1)).apply_symm_apply _)
  exact TopCat.isIso_of_bijective_of_isClosedMap _ ⟨hce.injective, hsurj⟩ hce.isClosedMap

/-- Canonical isomorphism `|∂Δ[n]| ≅ ∂𝔻 n` in `TopCat.{u}` identifying the geometric realization
of the boundary of the standard `n`-simplex with the unit `(n - 1)`-sphere. -/
noncomputable def boundaryToTopIsoDiskBoundary (n : ℕ) :
    |(∂Δ[n] : SSet.{u})| ≅ TopCat.diskBoundary.{u} n :=
  have := isIso_boundaryToDiskBoundary.{u} n
  asIso (boundaryToDiskBoundary.{u} n)

/-- The simplex-to-disk and boundary-to-sphere isomorphisms intertwine `|∂Δ[n].ι|` with
`TopCat.diskBoundaryInclusion n`. -/
@[reassoc]
lemma boundaryToTopIsoDiskBoundary_hom_comp (n : ℕ) :
    (boundaryToTopIsoDiskBoundary.{u} n).hom ≫ TopCat.diskBoundaryInclusion n =
      toTop.map ∂Δ[n].ι ≫ (stdSimplexToTopIsoDisk n).hom :=
  boundaryToDiskBoundary_comp_incl n

/-- Arrow isomorphism in `TopCat.{u}` identifying the geometric realization of the boundary
inclusion `∂Δ[n] ⟶ Δ[n]` with `TopCat.diskBoundaryInclusion n : ∂𝔻 n ⟶ 𝔻 n`. -/
noncomputable def boundaryToTopArrowIso (n : ℕ) :
    Arrow.mk (toTop.{u}.map ∂Δ[n].ι) ≅ Arrow.mk (TopCat.diskBoundaryInclusion.{u} n) :=
  Arrow.isoMk (boundaryToTopIsoDiskBoundary n) (stdSimplexToTopIsoDisk n)
    (boundaryToTopIsoDiskBoundary_hom_comp n)

end SimplexDiskPair

/-! ### 2. Categorical and Classical CW Structure on `|X|` and Relative CW Structure on `|i|` -/

section CWStructure

private noncomputable def attachCellsMap {C D : Type*} [Category C] [Category D]
    (L : C ⥤ D) [PreservesColimits L] {α : Type*} {A B : α → C} {g : ∀ a, A a ⟶ B a}
    {X₁ X₂ : C} {f : X₁ ⟶ X₂} (c : AttachCells g f) :
    AttachCells (fun a ↦ L.map (g a)) (L.map f) where
  ι := c.ι
  π := c.π
  cofan₁ := Cofan.mk (L.obj c.cofan₁.pt) (fun i ↦ L.map (c.cofan₁.inj i))
  cofan₂ := Cofan.mk (L.obj c.cofan₂.pt) (fun i ↦ L.map (c.cofan₂.inj i))
  isColimit₁ := isColimitCofanMkObjOfIsColimit L _ _ c.isColimit₁
  isColimit₂ := isColimitCofanMkObjOfIsColimit L _ _ c.isColimit₂
  m := L.map c.m
  hm i := by
    change L.map (c.cofan₁.inj i) ≫ L.map c.m = L.map (g (c.π i)) ≫ L.map (c.cofan₂.inj i)
    rw [← L.map_comp, ← L.map_comp, c.hm i]
  g₁ := L.map c.g₁
  g₂ := L.map c.g₂
  isPushout := c.isPushout.map L

/-- For any monomorphism `i : X ⟶ Y` of simplicial sets, its geometric realization
`|i| : |X| ⟶ |Y|` carries a canonical categorical relative CW-complex structure whose `n`-cells
are the nondegenerate `n`-simplices of `Y` outside the range of `i`. -/
noncomputable def toTopRelativeCWComplexOfMono {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] :
    TopCat.RelativeCWComplex (toTop.map i) :=
  let c := relativeCellComplexOfMono i
  { F := c.F ⋙ toTop.{u}
    isoBot := toTop.{u}.mapIso c.isoBot
    incl := Functor.whiskerRight c.incl toTop.{u} ≫ (Functor.constComp ℕ Y toTop.{u}).hom
    isColimit := isColimitOfPreserves toTop.{u} c.isColimit
    fac := by
      change toTop.map c.isoBot.inv ≫ toTop.map (c.incl.app ⊥) ≫ 𝟙 _ = toTop.map i
      rw [Category.comp_id, ← Functor.map_comp, c.fac]
    attachCells := fun n hn ↦
      (attachCellsMap toTop.{u} (c.attachCells n hn)).reindexCellTypes
        (TopCat.RelativeCWComplex.basicCell n) id (fun _ ↦ boundaryToTopArrowIso n) }

/-- Every simplicial set `X : SSet.{u}` has a canonical categorical CW-complex structure on its
geometric realization `|X|`, with `n`-cells indexed by the nondegenerate `n`-simplices of `X`. -/
noncomputable def toTopCWComplex (X : SSet.{u}) : TopCat.CWComplex |X| :=
  let c := toTopRelativeCWComplexOfMono (Subcomplex.ι (⊥ : X.Subcomplex))
  let e : toTop.{u}.obj ((⊥ : X.Subcomplex) : SSet.{u}) ≅ ⊥_ TopCat.{u} :=
    (Subcomplex.isInitialBot.isInitialObj toTop.{u}).uniqueUpToIso initialIsInitial
  { F := c.F
    isoBot := c.isoBot ≪≫ e
    incl := c.incl
    isColimit := c.isColimit
    fac := by rw [Iso.trans_inv, Category.assoc, c.fac]; exact initialIsInitial.hom_ext _ _
    attachCells := c.attachCells }

/-- The geometric realization `|X|` of any simplicial set `X : SSet.{u}` is Hausdorff. -/
instance instT2SpaceToTop (X : SSet.{u}) : T2Space |X| := (toTopCWComplex X).t2Space

/-- Classical relative CW structure on `|Y|` relative to `Set.range (toTop.map i)` induced by a
simplicial monomorphism `i : X ⟶ Y`. -/
@[instance_reducible]
noncomputable def toTopRelCWComplexOfMono {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] :
    Topology.RelCWComplex (Set.univ : Set |Y|) (Set.range (toTop.map i)) :=
  (toTopRelativeCWComplexOfMono i).toRelCWComplex

/-- Classical CW-complex structure on `Set.univ : Set |X|` for any simplicial set `X : SSet.{u}`,
with `n`-cells indexed by `X.nonDegenerate n`. -/
@[instance_reducible]
noncomputable def toTopClassicalCWComplex (X : SSet.{u}) :
    Topology.CWComplex (Set.univ : Set |X|) :=
  let _ := (toTopCWComplex X).toRelCWComplex
  have hD : Set.range (initial.to |X|) = ∅ := Set.range_eq_empty _
  { cell := Topology.RelCWComplex.cell (Set.univ : Set |X|)
    map := Topology.RelCWComplex.map
    source_eq := Topology.RelCWComplex.source_eq
    continuousOn := Topology.RelCWComplex.continuousOn
    continuousOn_symm := Topology.RelCWComplex.continuousOn_symm
    pairwiseDisjoint' := Topology.RelCWComplex.pairwiseDisjoint'
    mapsTo' n i := by simpa [hD] using Topology.RelCWComplex.mapsTo (C := (Set.univ : Set |X|)) n i
    closed' A hA h := Topology.RelCWComplex.closed' A hA ⟨h, by simp [hD]⟩
    union' := by simpa [hD] using Topology.RelCWComplex.union' (C := (Set.univ : Set |X|)) }

/-- The `n`-cells of `toTopClassicalCWComplex X` correspond bijectively to the nondegenerate
`n`-simplices `X.nonDegenerate n`. -/
noncomputable def toTopClassicalCWComplexCellEquiv (X : SSet.{u}) (n : ℕ) :
    let _ := toTopClassicalCWComplex X
    Topology.RelCWComplex.cell (Set.univ : Set |X|) n ≃ X.nonDegenerate n :=
  ((toTopCWComplex X).toRelCWComplexCellEquiv n).trans
    { toFun c := ⟨c.simplex, c.nonDegenerate⟩
      invFun x := { simplex := x.val, nonDegenerate := x.property, notMem := by simp }
      left_inv _ := rfl
      right_inv _ := rfl }

/-- The geometric realization `|X|` of any simplicial set `X : SSet.{u}` has CW type
(`TauCeti.CWType |X|`). -/
instance instCWTypeToTop (X : SSet.{u}) : TauCeti.CWType |X| := (toTopCWComplex X).cwType

/-- The geometric realization `|A.ι| : |A| ⟶ |X|` of any subcomplex inclusion is a closed
embedding. -/
theorem isClosedEmbedding_toTop_subcomplex_ι {X : SSet.{u}} (A : X.Subcomplex) :
    IsClosedEmbedding (toTop.map A.ι) :=
  isClosedEmbedding_toTop_map_of_mono A.ι

/-- The image of the geometric realization `|i| : |X| ⟶ |Y|` of any simplicial monomorphism
`i : X ⟶ Y` has the homotopy extension property in `|Y|`. -/
theorem hasHomotopyExtensionProperty_range_toTop_map_of_mono {X Y : SSet.{u}} (i : X ⟶ Y)
    [Mono i] : TauCeti.HasHomotopyExtensionProperty (Set.range (toTop.map i)) := by
  let _ := toTopRelCWComplexOfMono i
  have himg := (TauCeti.hasHomotopyExtensionProperty_base
    (C := (Set.univ : Set |Y|)) (D := Set.range (toTop.map i))).image (Homeomorph.Set.univ |Y|)
  rwa [show (Homeomorph.Set.univ |Y|) ''
      (Subtype.val ⁻¹' Set.range (toTop.map i) : Set (Set.univ : Set |Y|)) =
      Set.range (toTop.map i) by ext y; simp] at himg

/-- The image of the geometric realization `|A.ι| : |A| ⟶ |X|` of any subcomplex inclusion has the
homotopy extension property in `|X|`. -/
theorem hasHomotopyExtensionProperty_range_toTop_subcomplex_ι {X : SSet.{u}} (A : X.Subcomplex) :
    TauCeti.HasHomotopyExtensionProperty (Set.range (toTop.map A.ι)) :=
  hasHomotopyExtensionProperty_range_toTop_map_of_mono A.ι

/-- Canonical bijection between the sigma type `Σ n, X.nonDegenerate n` and Mathlib's `X.N` of
nondegenerate simplices of `X`. -/
@[expose]
def nonDegenerateSigmaEquivN (X : SSet.{u}) : (Σ n : ℕ, X.nonDegenerate n) ≃ X.N where
  toFun p := N.mk p.2.val p.2.property
  invFun s := ⟨s.dim, ⟨s.simplex, s.nonDegenerate⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
lemma nonDegenerateSigmaEquivN_apply (X : SSet.{u}) (n : ℕ) (x : X.nonDegenerate n) :
    nonDegenerateSigmaEquivN X ⟨n, x⟩ = N.mk x.val x.property := rfl

@[simp]
lemma nonDegenerateSigmaEquivN_symm_apply (X : SSet.{u}) (s : X.N) :
    (nonDegenerateSigmaEquivN X).symm s = ⟨s.dim, ⟨s.simplex, s.nonDegenerate⟩⟩ := rfl

/-- A simplicial set `X` satisfies `X.Finite` if and only if `Σ n, X.nonDegenerate n` is finite. -/
theorem finite_iff_finite_sigma_nonDegenerate (X : SSet.{u}) :
    X.Finite ↔ _root_.Finite (Σ n : ℕ, X.nonDegenerate n) :=
  ⟨fun _ ↦ _root_.Finite.of_equiv X.N (nonDegenerateSigmaEquivN X).symm,
    fun _ ↦ ⟨_root_.Finite.of_equiv (Σ n : ℕ, X.nonDegenerate n) (nonDegenerateSigmaEquivN X)⟩⟩

/-- For a finite simplicial set `X`, the induced classical CW structure on `|X|` is a finite CW
complex. -/
theorem finite_toTopClassicalCWComplex (X : SSet.{u}) [X.Finite] :
    let _ := toTopClassicalCWComplex X
    Topology.RelCWComplex.Finite (Set.univ : Set |X|) := by
  let _ := toTopClassicalCWComplex X
  obtain ⟨d, hd⟩ := X.hasDimensionLT_of_finite
  refine
    { eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨d, fun n hn ↦
        (toTopClassicalCWComplexCellEquiv X n).isEmpty_congr.2 ⟨fun ⟨y, hy⟩ ↦ by
          rwa [X.nonDegenerate_eq_empty_of_hasDimensionLT d n hn] at hy⟩⟩
      finite_cell := fun n ↦
        _root_.Finite.of_equiv (X.nonDegenerate n) (toTopClassicalCWComplexCellEquiv X n).symm }

/-- The geometric realization `|X|` of a finite simplicial set `[X.Finite]` has finite CW type
(`TauCeti.FiniteCWType |X|`). -/
instance instFiniteCWTypeToTop (X : SSet.{u}) [X.Finite] : TauCeti.FiniteCWType |X| :=
  let _ := toTopClassicalCWComplex X
  have := finite_toTopClassicalCWComplex X
  (Homeomorph.Set.univ |X|).symm.finiteCWType

/-- The geometric realization `|X|` of a simplicial set with finitely many nondegenerate simplices
`[Finite (Σ n, X.nonDegenerate n)]` has finite CW type (`TauCeti.FiniteCWType |X|`). -/
theorem finiteCWType_toTop_of_finite_sigma (X : SSet.{u})
    [_root_.Finite (Σ n : ℕ, X.nonDegenerate n)] : TauCeti.FiniteCWType |X| :=
  have : X.Finite := (finite_iff_finite_sigma_nonDegenerate X).2 inferInstance
  inferInstance

end CWStructure

/-! ### 3. Horn Contractibility and Realization of Weak Homotopy Equivalences -/

section HomotopyEquivalences

/-- The geometric realization `|Λ[n + 1, k]|` of every horn is contractible. -/
instance instContractibleSpaceToTopHorn (n : ℕ) (k : Fin (n + 2)) :
    ContractibleSpace |(Λ[n + 1, k] : SSet.{u})| :=
  have := anodyneExtensions.isWeakHomotopyEquivalence (anodyneExtensions.horn_ι (n := n + 1) k)
  (IsWeakHomotopyEquivalence.toTopHomotopyEquiv
    (Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι).contractibleSpace

/-- Every weak homotopy equivalence `f : X ⟶ Y` of simplicial sets realizes to a topological weak
homotopy equivalence `|f| : |X| → |Y|`. -/
theorem isWeakHomotopyEquivalence_toTop_map {X Y : SSet.{u}} (f : X ⟶ Y)
    [IsWeakHomotopyEquivalence f] : (toTop.map f).hom.IsWeakHomotopyEquivalence :=
  (modelCategoryQuillen.weakEquivalence_iff f).1
    (modelCategoryQuillen.weakEquivalence_of_isWeakHomotopyEquivalence f)

end HomotopyEquivalences

/-! ### 4. Opposite Realization and Nerve Opposite Homeomorphisms -/

section OppositeRealization

private def toSimplicialTopOpIso (X : SSet.{u}) :
    X.op ⋙ TopCat.discrete.{u} ≅
      _root_.SimplicialObject.opFunctor.obj (X ⋙ TopCat.discrete.{u}) :=
  NatIso.ofComponents (fun _ ↦ TopCat.isoOfHomeo (Homeomorph.refl _)) (fun _ ↦ by ext _; rfl)

/-- Canonical isomorphism `|X.op| ≅ |X|` in `TopCat.{u}` reversing barycentric coordinates on
every simplex, constructed from `SSet.toTopIsoGeometricRealization` and
`CategoryTheory.SimplicialObject.geometricRealization.opIso`. -/
noncomputable def toTopOpIso (X : SSet.{u}) : |X.op| ≅ |X| :=
  toTopIsoGeometricRealization X.op ≪≫
    SimplicialObject.geometricRealizationFunctor.mapIso (toSimplicialTopOpIso X) ≪≫
    SimplicialObject.geometricRealization.opIso (X ⋙ TopCat.discrete.{u}) ≪≫
    (toTopIsoGeometricRealization X).symm

/-- Action of `(toTopOpIso X).hom` on `toTopObjMk`: it reverses the barycentric coordinates. -/
@[simp]
theorem toTopOpIso_hom_toTopObjMk (X : SSet.{u}) {n : ℕ} (x : X.op _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    (toTopOpIso X).hom (toTopObjMk x w) =
      toTopObjMk (X.opObjEquiv x) (StdSimplex.map Fin.revPerm w) := by
  change (toTopIsoGeometricRealization X).inv
    ((SimplicialObject.geometricRealization.opIso (X ⋙ TopCat.discrete.{u})).hom
      ((SimplicialObject.geometricRealization.map (toSimplicialTopOpIso X).hom)
        ((toTopIsoGeometricRealization X.op).hom (toTopObjMk x w)))) = _
  rw [toTopIsoGeometricRealization_hom_toTopObjMk x w,
    SimplicialObject.geometricRealization.map_ι (toSimplicialTopOpIso X).hom n
      (x : (X.op ⋙ TopCat.discrete.{u}) _⦋n⦌) (ULift.up w),
    SimplicialObject.geometricRealization.opIso_hom_ι (X ⋙ TopCat.discrete.{u}) n
      ((toSimplicialTopOpIso X).hom.app (op ⦋n⦌) x) (ULift.up w)]
  exact toTopIsoGeometricRealization_inv_ι (X := X) (X.opObjEquiv x) _

/-- Action of `(toTopOpIso X).inv` on `toTopObjMk`: it reverses the barycentric coordinates. -/
@[simp]
theorem toTopOpIso_inv_toTopObjMk (X : SSet.{u}) {n : ℕ} (x : X _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    (toTopOpIso X).inv (toTopObjMk x w) =
      toTopObjMk (X.opObjEquiv.symm x) (StdSimplex.map Fin.revPerm w) := by
  change (toTopIsoGeometricRealization X.op).inv
    ((SimplicialObject.geometricRealization.map (toSimplicialTopOpIso X).inv)
      ((SimplicialObject.geometricRealization.opIso (X ⋙ TopCat.discrete.{u})).inv
        ((toTopIsoGeometricRealization X).hom (toTopObjMk x w)))) = _
  rw [toTopIsoGeometricRealization_hom_toTopObjMk x w,
    SimplicialObject.geometricRealization.opIso_inv_ι (X ⋙ TopCat.discrete.{u}) n
      (x : (X ⋙ TopCat.discrete.{u}) _⦋n⦌) (ULift.up w),
    SimplicialObject.geometricRealization.map_ι (toSimplicialTopOpIso X).inv n
      ((_root_.SimplicialObject.opObjIso (X := X ⋙ TopCat.discrete.{u}) (n := op ⦋n⦌)).inv x) _]
  exact toTopIsoGeometricRealization_inv_ι (X := X.op) (X.opObjEquiv.symm x) _

/-- Naturality of `toTopOpIso` with respect to simplicial maps `f : X ⟶ Y`. -/
@[reassoc]
theorem toTopOpIso_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    toTop.map (opFunctor.map f) ≫ (toTopOpIso Y).hom = (toTopOpIso X).hom ≫ toTop.map f :=
  toTop_hom_ext fun _ _ _ ↦ by
    simp only [ConcreteCategory.comp_apply, toTop_map_toTopObjMk, toTopOpIso_hom_toTopObjMk]; rfl

/-- Natural isomorphism `SSet.opFunctor ⋙ SSet.toTop ≅ SSet.toTop`. -/
@[expose]
noncomputable def opFunctorCompToTopIso : opFunctor.{u} ⋙ toTop.{u} ≅ toTop.{u} :=
  NatIso.ofComponents toTopOpIso fun f ↦ toTopOpIso_naturality f

@[simp]
lemma opFunctorCompToTopIso_hom_app (X : SSet.{u}) :
    opFunctorCompToTopIso.hom.app X = (toTopOpIso X).hom := rfl

@[simp]
lemma opFunctorCompToTopIso_inv_app (X : SSet.{u}) :
    opFunctorCompToTopIso.inv.app X = (toTopOpIso X).inv := rfl

/-- Canonical homeomorphism `|X.op| ≃ₜ |X|` reversing barycentric coordinates on every simplex. -/
@[expose]
noncomputable def toTopOpHomeomorph (X : SSet.{u}) : |X.op| ≃ₜ |X| :=
  TopCat.homeoOfIso (toTopOpIso X)

/-- Unfolding lemma for `toTopOpHomeomorph`. -/
lemma toTopOpHomeomorph_def (X : SSet.{u}) :
    toTopOpHomeomorph X = TopCat.homeoOfIso (toTopOpIso X) := rfl

@[simp]
theorem toTopOpHomeomorph_toTopObjMk (X : SSet.{u}) {n : ℕ} (x : X.op _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    toTopOpHomeomorph X (toTopObjMk x w) =
      toTopObjMk (X.opObjEquiv x) (StdSimplex.map Fin.revPerm w) :=
  toTopOpIso_hom_toTopObjMk X x w

@[simp]
theorem toTopOpHomeomorph_symm_toTopObjMk (X : SSet.{u}) {n : ℕ} (x : X _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    (toTopOpHomeomorph X).symm (toTopObjMk x w) =
      toTopObjMk (X.opObjEquiv.symm x) (StdSimplex.map Fin.revPerm w) :=
  toTopOpIso_inv_toTopObjMk X x w

/-- Naturality of `toTopOpHomeomorph` with respect to simplicial maps `f : X ⟶ Y`. -/
theorem toTopOpHomeomorph_naturality {X Y : SSet.{u}} (f : X ⟶ Y) (z : |X.op|) :
    toTopOpHomeomorph Y (toTop.map (opFunctor.map f) z) = toTop.map f (toTopOpHomeomorph X z) :=
  ConcreteCategory.congr_hom (toTopOpIso_naturality f) z

end OppositeRealization

/-! ### 5. Nontrivial Witnesses -/

section Witnesses

/-- Positive witness: `Δ[1]` has nontrivial vertices, is finite, and its geometric realization
has `TauCeti.FiniteCWType`. -/
theorem exists_nontrivial_finite_cwType :
    ∃ X : SSet.{u}, Nontrivial (X _⦋0⦌) ∧ X.Finite ∧ TauCeti.FiniteCWType |X| :=
  ⟨Δ[1], ⟨⟨stdSimplex.const 1 0 _, stdSimplex.const 1 1 _, fun h ↦ by
    have := congrArg (fun s ↦ s (0 : Fin 1)) h; simp at this⟩⟩, inferInstance, inferInstance⟩

/-- Negative finiteness witness: the discrete simplicial set on `ULift ℕ` has nontrivial vertices
and `TauCeti.CWType`, yet is not finite. -/
theorem exists_nontrivial_not_finite_cwType :
    ∃ X : SSet.{u}, Nontrivial (X _⦋0⦌) ∧ ¬ X.Finite ∧ TauCeti.CWType |X| := by
  let X : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} ℕ)
  refine ⟨X, ⟨⟨ULift.up 0, ULift.up 1, fun h ↦ Nat.zero_ne_one (congrArg ULift.down h)⟩⟩,
    fun hfin ↦ ?_, inferInstance⟩
  have : _root_.Finite ℕ := _root_.Finite.of_equiv (ULift.{u} ℕ) Equiv.ulift
    (h := _root_.Finite.of_equiv X.N (constNEquiv (ULift.{u} ℕ)) (h := hfin.finite))
  exact not_finite ℕ

end Witnesses

end SSet

namespace CategoryTheory.nerve

/-- Canonical isomorphism `|nerve Cᵒᵖ| ≅ |nerve C|` in `TopCat.{u}` identifying the geometric
realization of the nerve of `Cᵒᵖ` with that of `C`. -/
@[expose]
noncomputable def toTopOpIso (C : Type u) [SmallCategory C] :
    |(nerve Cᵒᵖ : SSet.{u})| ≅ |(nerve C : SSet.{u})| :=
  SSet.toTop.mapIso (opIso C) ≪≫ SSet.toTopOpIso (nerve C)

/-- Naturality of `CategoryTheory.nerve.toTopOpIso` with respect to functors `F : C ⥤ D`. -/
@[reassoc]
theorem toTopOpIso_naturality {C D : Type u} [SmallCategory C] [SmallCategory D] (F : C ⥤ D) :
    SSet.toTop.map (nerveMap F.op) ≫ (toTopOpIso D).hom =
      (toTopOpIso C).hom ≫ SSet.toTop.map (nerveMap F) := by
  dsimp only [toTopOpIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Functor.map_comp_assoc, opIso_hom_naturality, Functor.map_comp_assoc,
    SSet.toTopOpIso_naturality, Category.assoc]

/-- Canonical homeomorphism `|nerve Cᵒᵖ| ≃ₜ |nerve C|` identifying the geometric realization of
the nerve of the opposite category with that of `C`. -/
@[expose]
noncomputable def toTopOpHomeomorph (C : Type u) [SmallCategory C] :
    |(nerve Cᵒᵖ : SSet.{u})| ≃ₜ |(nerve C : SSet.{u})| :=
  TopCat.homeoOfIso (toTopOpIso C)

/-- Unfolding lemma for `CategoryTheory.nerve.toTopOpHomeomorph`. -/
lemma toTopOpHomeomorph_def (C : Type u) [SmallCategory C] :
    toTopOpHomeomorph C = TopCat.homeoOfIso (toTopOpIso C) := rfl

@[simp]
theorem toTopOpHomeomorph_toTopObjMk (C : Type u) [SmallCategory C] {n : ℕ}
    (G : (nerve Cᵒᵖ : SSet.{u}) _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))) :
    toTopOpHomeomorph C (SSet.toTopObjMk G w) =
      SSet.toTopObjMk ((nerve C).opObjEquiv ((opIso C).hom.app (op ⦋n⦌) G))
        (StdSimplex.map Fin.revPerm w) := by
  change (SSet.toTopOpIso (nerve C)).hom (SSet.toTop.map (opIso C).hom (SSet.toTopObjMk G w)) = _
  rw [SSet.toTop_map_toTopObjMk, SSet.toTopOpIso_hom_toTopObjMk]

@[simp]
theorem toTopOpHomeomorph_symm_toTopObjMk (C : Type u) [SmallCategory C] {n : ℕ}
    (F : (nerve C : SSet.{u}) _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))) :
    (toTopOpHomeomorph C).symm (SSet.toTopObjMk F w) =
      SSet.toTopObjMk ((opIso C).inv.app (op ⦋n⦌) ((nerve C).opObjEquiv.symm F))
        (StdSimplex.map Fin.revPerm w) := by
  change SSet.toTop.map (opIso C).inv ((SSet.toTopOpIso (nerve C)).inv (SSet.toTopObjMk F w)) = _
  rw [SSet.toTopOpIso_inv_toTopObjMk, SSet.toTop_map_toTopObjMk]

/-- Naturality of `CategoryTheory.nerve.toTopOpHomeomorph` with respect to functors `F : C ⥤ D`. -/
theorem toTopOpHomeomorph_naturality {C D : Type u} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) (z : |(nerve Cᵒᵖ : SSet.{u})|) :
    toTopOpHomeomorph D (SSet.toTop.map (nerveMap F.op) z) =
      SSet.toTop.map (nerveMap F) (toTopOpHomeomorph C z) :=
  ConcreteCategory.congr_hom (toTopOpIso_naturality F) z

end CategoryTheory.nerve
