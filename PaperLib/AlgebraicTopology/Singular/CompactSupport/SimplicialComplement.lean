/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Basic
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Extension
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic

import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Subcomplex
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.EulerCharacteristic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.NDRPair

/-!
# Compactly supported cohomology of complements of subcomplexes

Let `K : AbstractSimplicialComplex ι` have finitely many faces and let
`P : PreAbstractSimplicialComplex ι` be a precomplex (for instance, a subcomplex of `K`). The
polyhedron `A := {y : Realization K | y.1.support ∈ P}` is closed in the compact Hausdorff
realization `Realization K`, so its complement `U := {y : Realization K | y.1.support ∉ P}` is
open.

Pulling back the open-star control function along `barycentricSubdivisionRealizationHomeomorph K`
gives `K.openSimplicialNeighborhoodControl P : C(Realization K, unitInterval)`, which vanishes
precisely on `A` and is strictly less than `1` precisely on the open simplicial neighborhood
`K.openSimplicialNeighborhood P`. For every `ε ∈ (0, 1)`, the closed sublevel complement
`L_ε := {y | ε ≤ K.openSimplicialNeighborhoodControl P y}` is a compact subset of `U`, and these
compact sets are cofinal in `Compacts U`. On each complementary open neighborhood
`V_ε := {y | K.openSimplicialNeighborhoodControl P y < ε}`, the straight-line deformation
`K.openSimplicialNeighborhoodDeformation P` scales the control function by `(1 - t)`, hence
preserves `V_ε` and exhibits `A ↪ V_ε` as a homotopy equivalence. By homotopy invariance, the
long exact sequence of a pair, and excision along `U ↪ Realization K`, the canonical restriction
from `Hⁿ_c(U)` to `Hⁿ(Realization K, A)` is an isomorphism in every degree `n`.

Using the CW structure `realizationCWComplex K` and its subcomplex on `A`, together with the
universal coefficient theorem over a field `k`, we deduce that `Hⁿ_c(U; k)` is finite-dimensional
in every degree, vanishes in all sufficiently large degrees, and has Euler characteristic equal to
the alternating face count of `K` outside `P`. Passing to the induced complex on a precomplex `P`
extends these results to locally closed strata `{y | y.1.support ∈ P ∧ y.1.support ∉ Q}` and
yields scissor additivity for `Q ≤ P`.

## Main definitions

* `PaperLib.AbstractSimplicialComplex.complementInclusion`: the open inclusion of the complement
  `{y : Realization K | y.1.support ∉ P}` into `Realization K`.
* `PaperLib.AbstractSimplicialComplex.compactSupportCohomologyComplementMap` and
  `PaperLib.AbstractSimplicialComplex.compactSupportCohomologyComplementIso`: canonical comparison
  morphism and isomorphism `Hⁿ_c(U) ≅ Hⁿ(Realization K, A)`.

## Main results

* `PaperLib.AbstractSimplicialComplex.isClosed_setOf_support_mem_realization` and
  `PaperLib.AbstractSimplicialComplex.isOpen_setOf_support_notMem_realization`: closedness of the
  subpolyhedron and openness of its complement.
* `PaperLib.AbstractSimplicialComplex.isIso_compactSupportCohomologyComplementMap`: the comparison
  morphism `Hⁿ_c(U) ⟶ Hⁿ(Realization K, A)` is an isomorphism when `K` has finitely many faces.
* `PaperLib.AbstractSimplicialComplex.finite_compactSupportCohomology_complement`,
  `PaperLib.AbstractSimplicialComplex.eventually_isZero_compactSupportCohomology_complement`, and
  `PaperLib.AbstractSimplicialComplex.finsum_finrank_compactSupportCohomology_complement`:
  finiteness, high-degree vanishing, and Euler--Poincaré formula over a field.
* `PaperLib.AbstractSimplicialComplex.finsum_face_notMem_eq_add_of_le`,
  `PaperLib.AbstractSimplicialComplex.finite_compactSupportCohomology_diff`,
  `PaperLib.AbstractSimplicialComplex.eventually_isZero_compactSupportCohomology_diff`,
  `PaperLib.AbstractSimplicialComplex.finsum_finrank_compactSupportCohomology_diff`, and
  `PaperLib.AbstractSimplicialComplex.finsum_finrank_compactSupportCohomology_compl_eq_add_of_le`:
  locally closed stratum finiteness, vanishing, Euler--Poincaré formula, and scissor additivity
  for nested precomplexes `Q ≤ P`.

## References

* E. H. Spanier, *Algebraic Topology*, Springer, 1981 (repr. of 1966 ed.),
  DOI `10.1007/978-1-4684-9322-1`.
* B. Iversen, *Cohomology of Sheaves*, Springer, 1986, DOI `10.1007/978-3-642-82783-9`.
* J. Bochnak, M. Coste, and M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998,
  DOI `10.1007/978-3-662-03718-8`.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, ISBN `0-521-79540-0`.
* Trevor Hyde, *Euler characteristic of the space of real multivariate irreducible polynomials*,
  arXiv:2011.05572 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory Limits Set TopologicalSpace Topology TauCeti TauCeti.SetLike
open _root_.AbstractSimplicialComplex

namespace PaperLib.AbstractSimplicialComplex

universe v u

section Topology

variable {ι : Type v} (K : _root_.AbstractSimplicialComplex ι)
  (P : PreAbstractSimplicialComplex ι)

/-- The polyhedron of any precomplex is closed in the realization of `K`. -/
theorem isClosed_setOf_support_mem_realization :
    IsClosed {y : Realization K | y.val.support ∈ P} := by
  have heq : {y : Realization K | y.val.support ∈ P} =
      K.openSimplicialNeighborhoodControl P ⁻¹' {(0 : unitInterval)} := by
    ext y
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff,
      openSimplicialNeighborhoodControl_eq_zero_iff]
  rw [heq]
  exact isClosed_singleton.preimage (K.openSimplicialNeighborhoodControl P).continuous

/-- The complement of the polyhedron of any precomplex is open in the realization of `K`. -/
theorem isOpen_setOf_support_notMem_realization :
    IsOpen {y : Realization K | y.val.support ∉ P} :=
  (isClosed_setOf_support_mem_realization K P).isOpen_compl

/-- The open inclusion of the complement `{y : Realization K | y.1.support ∉ P}` into
`Realization K`. -/
@[expose]
def complementInclusion :
    TopCat.of ↥{y : Realization K | y.val.support ∉ P} ⟶ TopCat.of (Realization K) :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩

@[simp]
theorem complementInclusion_apply (y : TopCat.of ↥{y : Realization K | y.val.support ∉ P}) :
    complementInclusion K P y = y.val :=
  rfl

/-- The inclusion of the complement of a precomplex polyhedron is an open embedding. -/
theorem isOpenEmbedding_complementInclusion : IsOpenEmbedding (complementInclusion K P) :=
  (isOpen_setOf_support_notMem_realization K P).isOpenEmbedding_subtypeVal

/-- Extending a compact subset of `U` by `complementInclusion` stays disjoint from the removed
subpolyhedron. -/
theorem mapsTo_setOf_support_mem_compl_map
    (L : Compacts (TopCat.of ↥{y : Realization K | y.val.support ∉ P})) :
    Set.MapsTo (𝟙 (TopCat.of (Realization K))) {y : Realization K | y.val.support ∈ P}
      (L.map (complementInclusion K P) (complementInclusion K P).hom.continuous :
        Set (Realization K))ᶜ := by
  rintro y hy ⟨z, _, hz⟩
  have hzy : z.val = y := hz
  exact z.property (hzy ▸ hy)

private theorem compactSpace_realization_of_finite_face [Finite (Face K)] :
    CompactSpace (Realization K) :=
  K.compactSpace_realization_of_finite_faces (Set.finite_coe_iff.mp inferInstance)

private theorem openStarControl_openStarDeformation {κ : Type*}
    (L : _root_.AbstractSimplicialComplex κ) (s : Set κ) (t : unitInterval)
    (x : L.openStarRealizationSet s) :
    (L.openStarControl s (L.openStarDeformation s (t, x)) : ℝ) =
      (1 - (t : ℝ)) * (L.openStarControl s x.val : ℝ) := by
  classical
  let f : κ → ℝ → ℝ := fun v r => if v ∈ s then r else 0
  let m : Realization L → ℝ := fun z => z.val.sum f
  have hm (z : Realization L) : ∑ᶠ v ∈ s, z.val v = m z := by
    rw [TauCeti.finsum_mem_eq_sum_filter_of_support_subset _ s (Finsupp.fun_support_eq _).subset,
      Finset.sum_filter]
    rfl
  have hm_ret : m (L.openStarRetraction s x).val = 1 := by
    have hsupp : ((L.openStarRetraction s x).val.val.support : Set κ) ⊆ s :=
      (L.openStarRetraction s x).property
    dsimp only [m, f]
    rw [Finsupp.sum, Finset.sum_congr rfl fun v hv =>
      ite_eq_left_iff.2 fun h => absurd (hsupp (Finset.mem_coe.2 hv)) h]
    exact Realization.sum_eq_one L (L.openStarRetraction s x).val
  have hlin (a b : ℝ) (g₁ g₂ : κ →₀ ℝ) :
      (a • g₁ + b • g₂).sum f = a * g₁.sum f + b * g₂.sum f := by
    have hf0 (v : κ) : f v 0 = 0 := by simp [f]
    have hfadd (v : κ) (r₁ r₂ : ℝ) : f v (r₁ + r₂) = f v r₁ + f v r₂ := by
      dsimp only [f]; split_ifs <;> simp
    have hsmul (c : ℝ) (g : κ →₀ ℝ) : (c • g).sum f = c * g.sum f := by
      rw [Finsupp.sum_smul_index' hf0, Finsupp.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp only [f]; split_ifs <;> simp
    rw [Finsupp.sum_add_index' hf0 hfadd, hsmul, hsmul]
  have hm_def : m (L.openStarDeformation s (t, x)).val = (1 - (t : ℝ)) * m x.val + (t : ℝ) := by
    dsimp only [m]
    rw [L.openStarDeformation_apply_coe s t x, hlin]
    change (1 - (t : ℝ)) * m x.val + (t : ℝ) * m (L.openStarRetraction s x).val = _
    rw [hm_ret, mul_one]
  rw [coe_openStarControl_apply, coe_openStarControl_apply, hm, hm, hm_def]
  ring

private theorem openSimplicialNeighborhoodControl_openSimplicialNeighborhoodDeformation
    (t : unitInterval) (y : K.openSimplicialNeighborhood P) :
    (K.openSimplicialNeighborhoodControl P
        (K.openSimplicialNeighborhoodDeformation P (t, y)) : ℝ) =
      (1 - (t : ℝ)) * (K.openSimplicialNeighborhoodControl P y.val : ℝ) := by
  let K' := TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
    K.toPreAbstractSimplicialComplex
  let S : Set (Face K) := {σ : Face K | σ.val ∈ P}
  let x₀ := (barycentricSubdivisionRealizationHomeomorph K).symm y.val
  have hx₀ : x₀ ∈ K'.openStarRealizationSet S := by
    rw [← preimage_barycentricSubdivisionRealizationHomeomorph_openSimplicialNeighborhood K P,
      mem_preimage, Homeomorph.apply_symm_apply]
    exact y.property
  let x : K'.openStarRealizationSet S := ⟨x₀, hx₀⟩
  have hy : y = ⟨barycentricSubdivisionRealizationMap K x,
      (barycentricSubdivisionRealizationMap_mem_openSimplicialNeighborhood_iff K P x).2 x.property⟩
        := by
    apply Subtype.ext
    dsimp only
    rw [← barycentricSubdivisionRealizationHomeomorph_apply K x]
    exact (Homeomorph.apply_symm_apply _ y.val).symm
  have hdef : (K.openSimplicialNeighborhoodDeformation P (t, y) : Realization K) =
      barycentricSubdivisionRealizationHomeomorph K (K'.openStarDeformation S (t, x)) := by
    calc
      (K.openSimplicialNeighborhoodDeformation P (t, y) : Realization K)
          = (K.openSimplicialNeighborhoodDeformation P
              (t, ⟨barycentricSubdivisionRealizationMap K x,
                (barycentricSubdivisionRealizationMap_mem_openSimplicialNeighborhood_iff K P x).2
                  x.property⟩) : Realization K) := by rw [← hy]
      _ = barycentricSubdivisionRealizationMap K (K'.openStarDeformation S (t, x)) :=
          openSimplicialNeighborhoodDeformation_barycentricSubdivisionRealizationMap K P t x
      _ = barycentricSubdivisionRealizationHomeomorph K (K'.openStarDeformation S (t, x)) :=
          (barycentricSubdivisionRealizationHomeomorph_apply K _).symm
  rw [openSimplicialNeighborhoodControl_apply, hdef, Homeomorph.symm_apply_apply,
    openStarControl_openStarDeformation, openSimplicialNeighborhoodControl_apply]

private theorem openSimplicialNeighborhoodControl_openSimplicialNeighborhoodDeformation_le
    (t : unitInterval) (y : K.openSimplicialNeighborhood P) :
    (K.openSimplicialNeighborhoodControl P
        (K.openSimplicialNeighborhoodDeformation P (t, y)) : ℝ) ≤
      (K.openSimplicialNeighborhoodControl P y.val : ℝ) := by
  rw [openSimplicialNeighborhoodControl_openSimplicialNeighborhoodDeformation]
  exact mul_le_of_le_one_left (K.openSimplicialNeighborhoodControl P y.val).property.1
    (sub_le_self _ t.property.1)

private def sublevelSet (ε : ℝ) : Set (Realization K) :=
  {y : Realization K | ε ≤ (K.openSimplicialNeighborhoodControl P y : ℝ)}

private theorem isClosed_sublevelSet (ε : ℝ) : IsClosed (sublevelSet K P ε) :=
  isClosed_Ici.preimage
    (continuous_subtypeVal.comp (K.openSimplicialNeighborhoodControl P).continuous)

private theorem sublevelSet_subset_compl {ε : ℝ} (hε : 0 < ε) :
    sublevelSet K P ε ⊆ {y : Realization K | y.val.support ∉ P} := by
  intro y hy hmem
  have hzero : (K.openSimplicialNeighborhoodControl P y : ℝ) = 0 :=
    congrArg Subtype.val ((K.openSimplicialNeighborhoodControl_eq_zero_iff P).2 hmem)
  linarith [show ε ≤ (K.openSimplicialNeighborhoodControl P y : ℝ) from hy]

private def sublevelCompacts [Finite (Face K)] {ε : ℝ} (hε : 0 < ε) :
    Compacts (TopCat.of ↥{y : Realization K | y.val.support ∉ P}) :=
  ⟨Subtype.val ⁻¹' sublevelSet K P ε,
    let : CompactSpace (Realization K) := compactSpace_realization_of_finite_face K
    (isOpenEmbedding_complementInclusion K P).isInducing.isCompact_preimage'
      (isClosed_sublevelSet K P ε).isCompact
      ((Subtype.range_coe (s := {y : Realization K | y.val.support ∉ P})).symm ▸
        sublevelSet_subset_compl K P hε)⟩

private theorem coe_map_sublevelCompacts [Finite (Face K)] {ε : ℝ} (hε : 0 < ε) :
    ((sublevelCompacts K P hε).map (complementInclusion K P)
        (complementInclusion K P).hom.continuous : Set (Realization K)) = sublevelSet K P ε := by
  ext y
  simp only [Compacts.coe_map, mem_image]
  exact ⟨by rintro ⟨z, hz, rfl⟩; exact hz,
    fun hy => ⟨⟨y, sublevelSet_subset_compl K P hε hy⟩, hy, rfl⟩⟩

private theorem mem_compl_map_sublevelCompacts_iff [Finite (Face K)] {ε : ℝ} (hε : 0 < ε)
    {y : Realization K} :
    y ∈ ((sublevelCompacts K P hε).map (complementInclusion K P)
        (complementInclusion K P).hom.continuous : Set (Realization K))ᶜ ↔
      (K.openSimplicialNeighborhoodControl P y : ℝ) < ε := by
  rw [mem_compl_iff, coe_map_sublevelCompacts]
  exact not_le (α := ℝ)

private theorem sublevelCompacts_anti [Finite (Face K)] {ε₁ ε₂ : ℝ} (h₁ : 0 < ε₁) (h₂ : 0 < ε₂)
    (hle : ε₁ ≤ ε₂) : sublevelCompacts K P h₂ ≤ sublevelCompacts K P h₁ :=
  fun _ hy => hle.trans hy

private theorem exists_le_sublevelCompacts [Finite (Face K)]
    (C : Compacts (TopCat.of ↥{y : Realization K | y.val.support ∉ P})) :
    ∃ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 / 2 ∧ C ≤ sublevelCompacts K P hε := by
  let S : Set (Realization K) := Subtype.val '' (C : Set ↥{y : Realization K | y.val.support ∉ P})
  by_cases hne : S.Nonempty
  · have hSc : IsCompact S := C.isCompact.image continuous_subtypeVal
    have hcont : ContinuousOn (fun y : Realization K =>
        (K.openSimplicialNeighborhoodControl P y : ℝ)) S :=
      (continuous_subtypeVal.comp (K.openSimplicialNeighborhoodControl P).continuous).continuousOn
    obtain ⟨y₀, hy₀S, hy₀min⟩ := hSc.exists_isMinOn hne hcont
    have hy₀U : y₀.val.support ∉ P := by
      obtain ⟨z, _, rfl⟩ := hy₀S
      exact z.property
    have hpos : 0 < (K.openSimplicialNeighborhoodControl P y₀ : ℝ) := by
      refine lt_of_le_of_ne (K.openSimplicialNeighborhoodControl P y₀).property.1 ?_
      intro heq
      exact hy₀U ((K.openSimplicialNeighborhoodControl_eq_zero_iff P).1 (Subtype.ext heq.symm))
    let ε := min (1 / 2) (K.openSimplicialNeighborhoodControl P y₀ : ℝ)
    have hε : 0 < ε := lt_min (by norm_num) hpos
    refine ⟨ε, hε, min_le_left _ _, fun z hz => ?_⟩
    exact (min_le_right _ _).trans (hy₀min ⟨z, hz, rfl⟩)
  · refine ⟨1 / 2, by norm_num, le_rfl, fun z hz => ?_⟩
    exact False.elim (hne ⟨z.val, z, hz, rfl⟩)

private theorem mem_openSimplicialNeighborhood_of_mem_compl_sublevel [Finite (Face K)]
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {y : Realization K}
    (hy : y ∈ ((sublevelCompacts K P hε).map (complementInclusion K P)
        (complementInclusion K P).hom.continuous : Set (Realization K))ᶜ) :
    y ∈ K.openSimplicialNeighborhood P := by
  have hlt := (mem_compl_map_sublevelCompacts_iff K P hε).1 hy
  exact (K.openSimplicialNeighborhoodControl_lt_one_iff P).1
    (Subtype.coe_lt_coe.1 (hlt.trans hε1))

private def complementSublevelHomotopyEquiv [Finite (Face K)] {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1) :
    ContinuousMap.HomotopyEquiv ↥{y : Realization K | y.val.support ∈ P}
      ↥((sublevelCompacts K P hε).map (complementInclusion K P)
        (complementInclusion K P).hom.continuous : Set (Realization K))ᶜ :=
  let U := ((sublevelCompacts K P hε).map (complementInclusion K P)
    (complementInclusion K P).hom.continuous : Set (Realization K))ᶜ
  let hmem := mapsTo_setOf_support_mem_compl_map K P (sublevelCompacts K P hε)
  let ret : C(↥U, ↥{y : Realization K | y.val.support ∈ P}) :=
    { toFun y := K.openSimplicialNeighborhoodRetraction P
        ⟨y.val, mem_openSimplicialNeighborhood_of_mem_compl_sublevel K P hε hε1 y.property⟩
      continuous_toFun := by fun_prop }
  { toFun := ContinuousMap.inclusion hmem
    invFun := ret
    left_inv := by
      have hcomp : ret.comp (ContinuousMap.inclusion hmem) = ContinuousMap.id _ :=
        ContinuousMap.ext fun y =>
          Subtype.ext (congrArg Subtype.val (K.openSimplicialNeighborhoodRetraction_inclusion P y))
      rw [hcomp]
    right_inv := ⟨ContinuousMap.Homotopy.symm
      { toFun p := ⟨(K.openSimplicialNeighborhoodDeformation P
            (p.1, ⟨p.2.val, mem_openSimplicialNeighborhood_of_mem_compl_sublevel
              K P hε hε1 p.2.property⟩) : Realization K),
          (mem_compl_map_sublevelCompacts_iff K P hε).2
            ((openSimplicialNeighborhoodControl_openSimplicialNeighborhoodDeformation_le
              K P p.1 _).trans_lt ((mem_compl_map_sublevelCompacts_iff K P hε).1 p.2.property))⟩
        continuous_toFun := by fun_prop
        map_zero_left x := by
          apply Subtype.ext
          dsimp only [ContinuousMap.id_apply]
          exact congrArg (Subtype.val : ↥(K.openSimplicialNeighborhood P) → Realization K)
            ((K.openSimplicialNeighborhoodDeformation P).apply_zero
              ⟨x.val, mem_openSimplicialNeighborhood_of_mem_compl_sublevel K P hε hε1 x.property⟩)
        map_one_left x := by
          apply Subtype.ext
          dsimp only [ContinuousMap.comp_apply]
          exact congrArg (Subtype.val : ↥(K.openSimplicialNeighborhood P) → Realization K)
            ((K.openSimplicialNeighborhoodDeformation P).apply_one
              ⟨x.val,
                mem_openSimplicialNeighborhood_of_mem_compl_sublevel K P hε hε1 x.property⟩) }⟩ }

private theorem isIso_singularCohomologyMap_sublevel [Finite (Face K)]
    {C : Type u} [Category.{v} C] [HasCoproducts.{v} C] [Abelian C]
    (R : C) (k : Type v) [Ring k] [Linear k C] (M : C) (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopPair.ofSubsetMap (𝟙 (TopCat.of (Realization K)))
        (mapsTo_setOf_support_mem_compl_map K P (sublevelCompacts K P hε))) n) := by
  refine TopPair.isIso_singularCohomologyMap_of_forall_isIso _ (fun m => ?_) (fun m => ?_) n
  · rw [TopPair.ofSubsetMap_fst]
    change IsIso (TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
      (𝟙 (TopCat.of (Realization K))) m)
    rw [TopCat.singularCohomologyMap_id]
    infer_instance
  · have hsnd : TopPair.Hom.snd (TopPair.ofSubsetMap (𝟙 (TopCat.of (Realization K)))
        (mapsTo_setOf_support_mem_compl_map K P (sublevelCompacts K P hε))) =
        TopCat.ofHom (complementSublevelHomotopyEquiv K P hε hε1).toFun := by
      ext y
      exact Subtype.ext (TopPair.ofSubsetMap_snd_apply _ _ y)
    rw [hsnd]
    exact (complementSublevelHomotopyEquiv K P hε hε1).isIso_singularCohomologyMap R k M m

end Topology

section CompactSupportIso

variable {ι : Type v} (K : _root_.AbstractSimplicialComplex ι)
  (P : PreAbstractSimplicialComplex ι) {C : Type u} [Category.{v} C] [HasCoproducts.{v} C]
  [Abelian C] (R : C) (k : Type v) [Ring k] [Linear k C] (M : C)

/-- The canonical comparison morphism from the compactly supported cohomology of the complement
`U := {y : Realization K | y.1.support ∉ P}` to the relative cohomology of
`(Realization K, {y : Realization K | y.1.support ∈ P})`, obtained by extending compactly
supported classes by zero along the open inclusion `U ↪ Realization K` and restricting to the
subpolyhedron. -/
def compactSupportCohomologyComplementMap (n : ℕ) :
    (TopCat.of ↥{y : Realization K | y.val.support ∉ P}).compactSupportCohomology R k M n ⟶
      (TopPair.ofSubset (X := TopCat.of (Realization K))
        {y : Realization K | y.val.support ∈ P}).singularCohomology R k M n :=
  TopCat.compactSupportCohomologyDesc
    (fun L =>
      (TopCat.singularCohomologyComplCompactsMapIso R k M
          (isOpenEmbedding_complementInclusion K P) L n).inv ≫
        TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap (𝟙 (TopCat.of (Realization K)))
            (mapsTo_setOf_support_mem_compl_map K P L)) n)
    (fun L₁ L₂ h => by
      rw [TopCat.singularCohomologyComplCompactsMapIso_inv_naturality_assoc
        (isOpenEmbedding_complementInclusion K P) h n, ← TopPair.singularCohomologyMap_comp,
        TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _
          (mapsTo_setOf_support_mem_compl_map K P L₁) (Category.id_comp _)])

/-- Defining formula for
`PaperLib.AbstractSimplicialComplex.compactSupportCohomologyComplementMap`. -/
theorem compactSupportCohomologyComplementMap_def (n : ℕ) :
    compactSupportCohomologyComplementMap K P R k M n =
      TopCat.compactSupportCohomologyDesc
        (fun L =>
          (TopCat.singularCohomologyComplCompactsMapIso R k M
              (isOpenEmbedding_complementInclusion K P) L n).inv ≫
            TopPair.singularCohomologyMap
              (TopPair.ofSubsetMap (𝟙 (TopCat.of (Realization K)))
                (mapsTo_setOf_support_mem_compl_map K P L)) n)
        (fun L₁ L₂ h => by
          rw [TopCat.singularCohomologyComplCompactsMapIso_inv_naturality_assoc
            (isOpenEmbedding_complementInclusion K P) h n, ← TopPair.singularCohomologyMap_comp,
            TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _
              (mapsTo_setOf_support_mem_compl_map K P L₁) (Category.id_comp _)]) := by
  rfl

/-- On a class supported in a compact subset `L ⊆ U`, `compactSupportCohomologyComplementMap`
excises `L` into `Realization K` and restricts from `Realization K ∖ L` to the subpolyhedron. -/
@[reassoc (attr := simp)]
theorem compactSupportCohomologyι_comp_complementMap (n : ℕ)
    (L : Compacts (TopCat.of ↥{y : Realization K | y.val.support ∉ P})) :
    TopCat.compactSupportCohomologyι n L ≫
        compactSupportCohomologyComplementMap K P R k M n =
      (TopCat.singularCohomologyComplCompactsMapIso R k M
          (isOpenEmbedding_complementInclusion K P) L n).inv ≫
        TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap (𝟙 (TopCat.of (Realization K)))
            (mapsTo_setOf_support_mem_compl_map K P L)) n :=
  TopCat.compactSupportCohomologyι_desc _ _ L

/-- When `K` has finitely many faces, the comparison map
`compactSupportCohomologyComplementMap` is an isomorphism in every degree. -/
theorem isIso_compactSupportCohomologyComplementMap [Finite (Face K)] (n : ℕ) :
    IsIso (compactSupportCohomologyComplementMap K P R k M n) := by
  let hε₀ : (0 : ℝ) < 1 / 2 := by norm_num
  let hε₀1 : (1 / 2 : ℝ) < 1 := by norm_num
  let K₀ := sublevelCompacts K P hε₀
  let r₀ := TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
    (TopPair.ofSubsetMap (𝟙 (TopCat.of (Realization K)))
      (mapsTo_setOf_support_mem_compl_map K P K₀)) n
  have hr₀ : IsIso r₀ := isIso_singularCohomologyMap_sublevel K P R k M n hε₀ hε₀1
  let e₀ := TopCat.singularCohomologyComplCompactsMapIso R k M
    (isOpenEmbedding_complementInclusion K P) K₀ n
  let ψ : (TopPair.ofSubset (X := TopCat.of (Realization K))
      {y : Realization K | y.val.support ∈ P}).singularCohomology R k M n ⟶
      (TopCat.of ↥{y : Realization K | y.val.support ∉ P}).compactSupportCohomology R k M n :=
    inv r₀ ≫ e₀.hom ≫ TopCat.compactSupportCohomologyι n K₀
  refine ⟨ψ, ?_, ?_⟩
  · refine TopCat.compactSupportCohomology_hom_ext fun C => ?_
    obtain ⟨ε, hε, hεhalf, hCK⟩ := exists_le_sublevelCompacts K P C
    have hε1 : ε < 1 := lt_of_le_of_lt hεhalf (by norm_num)
    have hK₀K : K₀ ≤ sublevelCompacts K P hε :=
      sublevelCompacts_anti K P hε hε₀ hεhalf
    let Kε := sublevelCompacts K P hε
    let eε := TopCat.singularCohomologyComplCompactsMapIso R k M
      (isOpenEmbedding_complementInclusion K P) Kε n
    let rε := TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopPair.ofSubsetMap (𝟙 (TopCat.of (Realization K)))
        (mapsTo_setOf_support_mem_compl_map K P Kε)) n
    have hrε : IsIso rε := isIso_singularCohomologyMap_sublevel K P R k M n hε hε1
    let resX₀ε := TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopPair.ofSubsetMap (𝟙 (TopCat.of (Realization K)))
        (TopCat.mapsTo_id_compl_compacts
          (Compacts.map_mono (complementInclusion K P)
            (complementInclusion K P).hom.continuous hK₀K))) n
    have hfac : r₀ = resX₀ε ≫ rε := by
      rw [← TopPair.singularCohomologyMap_comp]
      exact congrArg (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) · n)
        (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _
          (mapsTo_setOf_support_mem_compl_map K P K₀) (Category.id_comp _)).symm
    have : IsIso (resX₀ε ≫ rε) := by rw [← hfac]; exact hr₀
    have hresX₀ε : IsIso resX₀ε := IsIso.of_isIso_comp_right resX₀ε rε
    have hinv : rε ≫ inv r₀ = inv resX₀ε := by
      rw [← Category.id_comp (rε ≫ inv r₀), ← IsIso.inv_hom_id resX₀ε,
        Category.assoc, ← Category.assoc resX₀ε, ← hfac, IsIso.hom_inv_id, Category.comp_id]
    have hnat_hom : resX₀ε ≫ eε.hom =
        e₀.hom ≫ TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap (𝟙 (TopCat.of ↥{y : Realization K | y.val.support ∉ P}))
            (TopCat.mapsTo_id_compl_compacts hK₀K)) n :=
      TopCat.singularCohomologyComplCompactsMapIso_hom_naturality
        (isOpenEmbedding_complementInclusion K P) hK₀K n
    let eC := TopCat.singularCohomologyComplCompactsMapIso R k M
      (isOpenEmbedding_complementInclusion K P) C n
    let rC := TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopPair.ofSubsetMap (𝟙 (TopCat.of (Realization K)))
        (mapsTo_setOf_support_mem_compl_map K P C)) n
    let resXCε := TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopPair.ofSubsetMap (𝟙 (TopCat.of (Realization K)))
        (TopCat.mapsTo_id_compl_compacts
          (Compacts.map_mono (complementInclusion K P)
            (complementInclusion K P).hom.continuous hCK))) n
    have hfacC : rC = resXCε ≫ rε := by
      rw [← TopPair.singularCohomologyMap_comp]
      exact congrArg (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) · n)
        (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _
          (mapsTo_setOf_support_mem_compl_map K P C) (Category.id_comp _)).symm
    have hnatC_hom : resXCε ≫ eε.hom =
        eC.hom ≫ TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap (𝟙 (TopCat.of ↥{y : Realization K | y.val.support ∉ P}))
            (TopCat.mapsTo_id_compl_compacts hCK)) n :=
      TopCat.singularCohomologyComplCompactsMapIso_hom_naturality
        (isOpenEmbedding_complementInclusion K P) hCK n
    rw [Category.comp_id, ← Category.assoc, compactSupportCohomologyι_comp_complementMap]
    change eC.inv ≫ rC ≫ ψ = TopCat.compactSupportCohomologyι n C
    dsimp only [ψ]
    rw [hfacC, Category.assoc resXCε, ← Category.assoc rε, hinv,
      ← TopCat.singularCohomologyMap_comp_compactSupportCohomologyι n hK₀K,
      ← Category.assoc e₀.hom, ← hnat_hom, ← Category.assoc (inv resX₀ε),
      IsIso.inv_hom_id_assoc, ← Category.assoc resXCε, hnatC_hom, Category.assoc eC.hom,
      TopCat.singularCohomologyMap_comp_compactSupportCohomologyι n hCK,
      ← Category.assoc eC.inv, eC.inv_hom_id, Category.id_comp]
  · dsimp only [ψ]
    rw [Category.assoc, Category.assoc, compactSupportCohomologyι_comp_complementMap,
      ← Category.assoc e₀.hom, e₀.hom_inv_id, Category.id_comp, IsIso.inv_hom_id]

/-- **Compactly supported cohomology of the complement of a subcomplex**: for any simplicial
complex `K` with finitely many faces and any precomplex `P`, the compactly supported cohomology of
`{y : Realization K | y.1.support ∉ P}` is canonically isomorphic in every degree to the relative
singular cohomology of `(Realization K, {y : Realization K | y.1.support ∈ P})`. -/
@[expose]
def compactSupportCohomologyComplementIso [Finite (Face K)] (n : ℕ) :
    (TopCat.of ↥{y : Realization K | y.val.support ∉ P}).compactSupportCohomology R k M n ≅
      (TopPair.ofSubset (X := TopCat.of (Realization K))
        {y : Realization K | y.val.support ∈ P}).singularCohomology R k M n :=
  @asIso _ _ _ _ _ (isIso_compactSupportCohomologyComplementMap K P R k M n)

@[simp]
theorem compactSupportCohomologyComplementIso_hom [Finite (Face K)] (n : ℕ) :
    (compactSupportCohomologyComplementIso K P R k M n).hom =
      compactSupportCohomologyComplementMap K P R k M n :=
  rfl

end CompactSupportIso

section CWSubcomplex

variable {ι : Type v} (K : _root_.AbstractSimplicialComplex ι)
  (P : PreAbstractSimplicialComplex ι)

private def subcomplexOfPrecomplex [LinearOrder ι] :
    let _ := realizationCWComplex K
    Topology.CWComplex.Subcomplex (Set.univ : Set (Realization K)) :=
  let _ := realizationCWComplex K
  Topology.CWComplex.Subcomplex.mk' (Set.univ : Set (Realization K))
    {y : Realization K | y.val.support ∈ P}
    (fun n => {c | (realizationCellEquiv K n c).val.val ∈ P})
    (by
      intro n c x hx
      rw [← (realizationCellEquiv K n).symm_apply_apply c.val,
        closedCell_realizationCellEquiv_symm] at hx
      exact P.isRelLowerSet_faces.mem_of_le c.property hx
        (K.isRelLowerSet_faces.prop_of_mem (support_mem K x)))
    (by
      ext y
      rw [mem_iUnion]
      constructor
      · rintro ⟨n, h⟩
        rw [mem_iUnion] at h
        obtain ⟨⟨c, hc⟩, hy⟩ := h
        have hc' : (realizationCellEquiv K n c).val.val ∈ P := hc
        have hy' : y ∈ RelCWComplex.openCell n
            ((realizationCellEquiv K n).symm (realizationCellEquiv K n c)) := by
          rwa [Equiv.symm_apply_apply]
        rw [openCell_realizationCellEquiv_symm] at hy'
        have hy'' : y.val.support = (realizationCellEquiv K n c).val.val := hy'
        change y.val.support ∈ P
        rw [hy'']
        exact hc'
      · intro hy
        have hK : y.val.support ∈ K := support_mem K y
        have hne : y.val.support.Nonempty := K.isRelLowerSet_faces.prop_of_mem hK
        let n := y.val.support.card - 1
        let d : RealizationCell K n := ⟨⟨y.val.support, hK⟩,
          (Nat.sub_add_cancel (Finset.card_pos.2 hne)).symm⟩
        refine ⟨n, mem_iUnion.2 ⟨⟨(realizationCellEquiv K n).symm d, ?_⟩, ?_⟩⟩
        · change (realizationCellEquiv K n ((realizationCellEquiv K n).symm d)).val.val ∈ P
          rw [Equiv.apply_symm_apply]
          exact hy
        · rw [openCell_realizationCellEquiv_symm]
          rfl)

private def subcomplexPairIso [LinearOrder ι] :
    let _ := realizationCWComplex K
    TopPair.ofInclusion (X := TopCat.of (Realization K))
        (subcomplexOfPrecomplex K P).subset_complex ≅
      TopPair.ofSubset (X := TopCat.of (Realization K))
        {y : Realization K | y.val.support ∈ P} where
  hom := TopPair.ofHom
    (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)
    (TopCat.ofHom ⟨fun y => ⟨y.val, y.property⟩, by fun_prop⟩)
  inv := TopPair.ofHom
    (TopCat.ofHom ⟨fun y => ⟨y, mem_univ y⟩, by fun_prop⟩)
    (TopCat.ofHom ⟨fun y => ⟨y.val, y.property⟩, by fun_prop⟩)
  hom_inv_id := by ext : 2 <;> rfl
  inv_hom_id := by ext : 2 <;> rfl

private theorem singularHomology_subcomplexPair_iso [LinearOrder ι]
    (k : Type v) [Field k] (n : ℕ) :
    let _ := realizationCWComplex K
    Nonempty ((TopPair.ofSubset (X := TopCat.of (Realization K))
        {y : Realization K | y.val.support ∈ P}).singularHomology (ModuleCat.of k k) n ≅
      (TopPair.ofInclusion (X := TopCat.of (Realization K))
        (subcomplexOfPrecomplex K P).subset_complex).singularHomology (ModuleCat.of k k) n) := by
  let _ := realizationCWComplex K
  let e := subcomplexPairIso K P
  have h1 : TopPair.singularHomologyMap e.inv (ModuleCat.of k k) n ≫
      TopPair.singularHomologyMap e.hom (ModuleCat.of k k) n = 𝟙 _ := by
    rw [← TopPair.singularHomologyMap_comp, e.inv_hom_id, TopPair.singularHomologyMap_id]
  have h2 : TopPair.singularHomologyMap e.hom (ModuleCat.of k k) n ≫
      TopPair.singularHomologyMap e.inv (ModuleCat.of k k) n = 𝟙 _ := by
    rw [← TopPair.singularHomologyMap_comp, e.hom_inv_id, TopPair.singularHomologyMap_id]
  have : IsIso (TopPair.singularHomologyMap e.inv (ModuleCat.of k k) n) :=
    ⟨TopPair.singularHomologyMap e.hom (ModuleCat.of k k) n, h1, h2⟩
  exact ⟨asIso (TopPair.singularHomologyMap e.inv (ModuleCat.of k k) n)⟩

/-- Over a field `k`, the compactly supported singular cohomology of the complement
`{y : Realization K | y.1.support ∉ P}` of a subcomplex of a finite simplicial complex `K` is
finite-dimensional in every degree `n`. -/
theorem finite_compactSupportCohomology_complement [Finite (Face K)] (k : Type v) [Field k]
    (n : ℕ) :
    Module.Finite k ((TopCat.of ↥{y : Realization K | y.val.support ∉ P}).compactSupportCohomology
      (ModuleCat.of k k) k (ModuleCat.of k k) n) := by
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  let _ := realizationCWComplex K
  have := finite_realizationCWComplex K
  let E := subcomplexOfPrecomplex K P
  have hfinH : Module.Finite k
      ((TopPair.ofInclusion (X := TopCat.of (Realization K)) E.subset_complex).singularHomology
        (ModuleCat.of k k) n : ModuleCat k) := by
    have h := @finite_singularHomology_complexBasePair (Realization K) _ _ (E : Set (Realization K))
      (Set.univ : Set (Realization K)) E.relCWComplex k _ (ModuleCat.of k k) _ _ n
      (E.finiteType_relCWComplex.finite_cell n)
    rwa [@complexBasePair_eq_ofInclusion (Realization K) _ _ (E : Set (Realization K))
      (Set.univ : Set (Realization K)) E.relCWComplex] at h
  obtain ⟨isoH⟩ := singularHomology_subcomplexPair_iso K P k n
  have hfinSub : Module.Finite k
      ((TopPair.ofSubset (X := TopCat.of (Realization K))
        {y : Realization K | y.val.support ∈ P}).singularHomology (ModuleCat.of k k) n :
        ModuleCat k) :=
    Module.Finite.equiv isoH.symm.toLinearEquiv
  have hfinCoh : Module.Finite k
      ((TopPair.ofSubset (X := TopCat.of (Realization K))
        {y : Realization K | y.val.support ∈ P}).singularCohomology
        (ModuleCat.of k k) k (ModuleCat.of k k) n) :=
    (TopPair.finite_singularCohomology_iff _ n).2 hfinSub
  exact Module.Finite.equiv
    (compactSupportCohomologyComplementIso K P (ModuleCat.of k k) k (ModuleCat.of k k)
      n).symm.toLinearEquiv

/-- Over a field `k`, the compactly supported singular cohomology of the complement
`{y : Realization K | y.1.support ∉ P}` of a subcomplex of a finite simplicial complex `K` vanishes
in all sufficiently large degrees. -/
theorem eventually_isZero_compactSupportCohomology_complement [Finite (Face K)] (k : Type v)
    [Field k] :
    ∀ᶠ n in Filter.atTop, Limits.IsZero
      ((TopCat.of ↥{y : Realization K | y.val.support ∉ P}).compactSupportCohomology
        (ModuleCat.of k k) k (ModuleCat.of k k) n) := by
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  let _ := realizationCWComplex K
  have := finite_realizationCWComplex K
  let E := subcomplexOfPrecomplex K P
  have hev := @eventually_isZero_singularHomology_complexBasePair (Realization K) _ _
    (E : Set (Realization K)) (Set.univ : Set (Realization K)) E.relCWComplex
    (ModuleCat.{v} k) _ _ _ _ (ModuleCat.of k k) E.finiteDimensional_relCWComplex
  rw [@complexBasePair_eq_ofInclusion (Realization K) _ _ (E : Set (Realization K))
    (Set.univ : Set (Realization K)) E.relCWComplex] at hev
  filter_upwards [hev] with n hn
  obtain ⟨isoH⟩ := singularHomology_subcomplexPair_iso K P k n
  have hn' : IsZero ((TopPair.ofSubset (X := TopCat.of (Realization K))
      {y : Realization K | y.val.support ∈ P}).singularHomology (ModuleCat.of k k) n) :=
    hn.of_iso isoH
  have hsub := ModuleCat.subsingleton_of_isZero hn'
  have hsubCoh := ((TopPair.ofSubset (X := TopCat.of (Realization K))
    {y : Realization K | y.val.support ∈ P}).singularCohomologyDualEquiv (k := k) n).subsingleton
  have hzCoh : IsZero ((TopPair.ofSubset (X := TopCat.of (Realization K))
      {y : Realization K | y.val.support ∈ P}).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k k) n) :=
    ModuleCat.isZero_of_subsingleton _
  exact hzCoh.of_iso
    (compactSupportCohomologyComplementIso K P (ModuleCat.of k k) k (ModuleCat.of k k) n)

private theorem finsum_card_compl_subcomplexOfPrecomplex [LinearOrder ι] [Finite (Face K)] :
    let _ := realizationCWComplex K
    ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * Nat.card ↥((subcomplexOfPrecomplex K P).I n)ᶜ =
      ∑ᶠ σ : {σ : Face K // σ.val ∉ P}, (-1 : ℤ) ^ (σ.val.val.card + 1) := by
  classical
  let _ := realizationCWComplex K
  have := finite_realizationCWComplex K
  have := Fintype.ofFinite (Face K)
  let E := subcomplexOfPrecomplex K P
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (Topology.RelCWComplex.FiniteDimensional.eventually_isEmpty_cell
      (C := (Set.univ : Set (Realization K))) (D := ∅))
  have hcompl : ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * Nat.card ↥(E.I n)ᶜ =
      ∑ n ∈ Finset.range N, (-1 : ℤ) ^ n * Nat.card ↥(E.I n)ᶜ :=
    finsum_eq_sum_of_support_subset _ fun n hn => by
      by_contra hn'
      have := hN n (by simpa using hn')
      have : IsEmpty ↥(E.I n)ᶜ := ⟨fun i => isEmptyElim i.val⟩
      exact (Function.mem_support.1 hn) (by rw [Nat.card_of_isEmpty, Nat.cast_zero, mul_zero])
  let B := N + Finset.univ.sup fun σ : Face K => σ.val.card
  have hcomplB : ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * Nat.card ↥(E.I n)ᶜ =
      ∑ n ∈ Finset.range B, (-1 : ℤ) ^ n * Nat.card ↥(E.I n)ᶜ := by
    rw [hcompl]
    refine Finset.sum_subset (Finset.range_mono (Nat.le_add_right _ _)) fun n _ hnN => ?_
    have := hN n (by simpa using hnN)
    have : IsEmpty ↥(E.I n)ᶜ := ⟨fun i => isEmptyElim i.val⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero, mul_zero]
  have hpos (σ : Face K) : 0 < σ.val.card := Finset.card_pos.mpr
    (K.isRelLowerSet_faces.prop_of_mem σ.property)
  rw [hcomplB, finsum_eq_sum_of_fintype,
    ← Finset.sum_fiberwise_of_maps_to (t := Finset.range B)
      (g := fun σ : {σ : Face K // σ.val ∉ P} => σ.val.val.card - 1) fun σ _ => by
      have := hpos σ.val
      have := Finset.le_sup (f := fun σ : Face K => σ.val.card) (Finset.mem_univ σ.val)
      exact Finset.mem_range.mpr (by omega)]
  refine Finset.sum_congr rfl fun n _ => ?_
  have heq_equiv : ↥(E.I n)ᶜ ≃
      ↥(Finset.univ.filter fun σ : {σ : Face K // σ.val ∉ P} => σ.val.val.card - 1 = n) :=
    { toFun c := ⟨⟨(realizationCellEquiv K n c.val).val, c.property⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          dsimp only
          have hcard : (realizationCellEquiv K n c.val).val.val.card = n + 1 :=
            (realizationCellEquiv K n c.val).property
          omega⟩⟩
      invFun σ := ⟨(realizationCellEquiv K n).symm
        ⟨σ.val.val, by
          have hσ := (Finset.mem_filter.1 σ.property).2
          have := hpos σ.val.val
          omega⟩, by
        change (realizationCellEquiv K n ((realizationCellEquiv K n).symm _)).val.val ∉ P
        rw [Equiv.apply_symm_apply]
        exact σ.val.property⟩
      left_inv c := Subtype.ext ((realizationCellEquiv K n).symm_apply_apply c.val)
      right_inv σ := Subtype.ext (Subtype.ext (by simp only [Equiv.apply_symm_apply])) }
  rw [Nat.card_congr heq_equiv, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.sum_congr rfl fun σ hσ => by
      have hσ' := (Finset.mem_filter.1 hσ).2
      have := hpos σ.val
      rw [show σ.val.val.card + 1 = n + 2 by omega, pow_add, show (-1 : ℤ) ^ 2 = 1 by norm_num,
        mul_one]]
  simp [mul_comm]

/-- **Euler--Poincaré for the compactly supported cohomology of a simplicial complement**: over
any field `k`, the alternating sum of the Betti numbers of `H^*_c(|K| \ |P|; k)` equals the
alternating count of the faces of `K` that do not lie in `P` (a face with `m + 1` vertices
contributing `(-1)^m = (-1)^{m + 2}`). -/
theorem finsum_finrank_compactSupportCohomology_complement [Finite (Face K)]
    (k : Type v) [Field k] :
    ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * Module.finrank k
        ((TopCat.of ↥{y : Realization K | y.val.support ∉ P}).compactSupportCohomology
          (ModuleCat.of k k) k (ModuleCat.of k k) i) =
      ∑ᶠ σ : {σ : Face K // σ.val ∉ P}, (-1 : ℤ) ^ (σ.val.val.card + 1) := by
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  let _ := realizationCWComplex K
  have := finite_realizationCWComplex K
  let E := subcomplexOfPrecomplex K P
  have h1 : ∀ i : ℕ, Module.finrank k
      ((TopCat.of ↥{y : Realization K | y.val.support ∉ P}).compactSupportCohomology
        (ModuleCat.of k k) k (ModuleCat.of k k) i) =
      Module.finrank k
        ((TopPair.ofInclusion (X := TopCat.of (Realization K)) E.subset_complex).singularHomology
          (ModuleCat.of k k) i : ModuleCat k) := by
    intro i
    obtain ⟨isoH⟩ := singularHomology_subcomplexPair_iso K P k i
    rw [(compactSupportCohomologyComplementIso K P (ModuleCat.of k k) k (ModuleCat.of k k)
        i).toLinearEquiv.finrank_eq,
      TopPair.finrank_singularCohomology, isoH.toLinearEquiv.finrank_eq]
  simp_rw [h1]
  rw [finsum_finrank_singularHomology_subcomplexPair (Set.univ : Set (Realization K))
    (ModuleCat.of k k) E, ModuleCat.finrank_of_self, Nat.cast_one, one_mul]
  exact finsum_card_compl_subcomplexOfPrecomplex K P

end CWSubcomplex

section Scissor

variable {ι : Type v} (K : _root_.AbstractSimplicialComplex ι)

/-- **Combinatorial scissor additivity**: for nested precomplexes `Q ≤ P`, the alternating face
count of `K` outside `Q` splits as the alternating face count of `K` in `P \ Q` plus the
alternating face count of `K` outside `P`. -/
theorem finsum_face_notMem_eq_add_of_le [Finite (Face K)] {Q P : PreAbstractSimplicialComplex ι}
    (hQP : Q ≤ P) :
    ∑ᶠ σ : {σ : Face K // σ.val ∉ Q}, (-1 : ℤ) ^ (σ.val.val.card + 1) =
      ∑ᶠ σ : {σ : Face K // σ.val ∈ P ∧ σ.val ∉ Q}, (-1 : ℤ) ^ (σ.val.val.card + 1) +
        ∑ᶠ σ : {σ : Face K // σ.val ∉ P}, (-1 : ℤ) ^ (σ.val.val.card + 1) := by
  classical
  let e : {σ : Face K // σ.val ∉ Q} ≃
      {σ : Face K // σ.val ∈ P ∧ σ.val ∉ Q} ⊕ {σ : Face K // σ.val ∉ P} :=
    { toFun σ := if h : σ.val.val ∈ P then Sum.inl ⟨σ.val, h, σ.property⟩ else Sum.inr ⟨σ.val, h⟩
      invFun
        | Sum.inl σ => ⟨σ.val, σ.property.2⟩
        | Sum.inr σ => ⟨σ.val, fun h => σ.property (hQP h)⟩
      left_inv σ := by by_cases h : σ.val.val ∈ P <;> simp [h]
      right_inv s := by
        rcases s with σ | σ
        · simp [σ.property.1]
        · simp [σ.property] }
  rw [← finsum_comp_equiv e.symm (f := fun σ : {σ : Face K // σ.val ∉ Q} =>
      (-1 : ℤ) ^ (σ.val.val.card + 1)),
    TauCeti.finsum_sum_type _ (Set.toFinite _) (Set.toFinite _)]
  refine congrArg₂ (· + ·) (finsum_congr fun _ => rfl) (finsum_congr fun _ => rfl)

attribute [local instance] Classical.decEq in
private def precomplexSubcomplex (K : _root_.AbstractSimplicialComplex ι)
    (P : PreAbstractSimplicialComplex ι) :
    _root_.AbstractSimplicialComplex
      {v : ι // ({v} : Finset ι) ∈ P ⊓ K.toPreAbstractSimplicialComplex} where
  faces := {σ | σ.image Subtype.val ∈ P ⊓ K.toPreAbstractSimplicialComplex}
  isRelLowerSet_faces := by
    intro σ hσ
    constructor
    · exact Finset.image_nonempty.mp
        ((P ⊓ K.toPreAbstractSimplicialComplex).isRelLowerSet_faces hσ).1
    · intro τ hτ hne
      exact ((P ⊓ K.toPreAbstractSimplicialComplex).isRelLowerSet_faces hσ).2
        (Finset.image_subset_image hτ) (Finset.image_nonempty.mpr hne)
  singleton_mem v := by simpa using v.property

attribute [local instance] Classical.decEq in
private def precomplexRestrict (P Q : PreAbstractSimplicialComplex ι)
    (K : _root_.AbstractSimplicialComplex ι) :
    PreAbstractSimplicialComplex
      {v : ι // ({v} : Finset ι) ∈ P ⊓ K.toPreAbstractSimplicialComplex} where
  faces := {σ | σ.image Subtype.val ∈ Q}
  isRelLowerSet_faces := by
    intro σ hσ
    constructor
    · exact Finset.image_nonempty.mp (Q.isRelLowerSet_faces hσ).1
    · intro τ hτ hne
      exact (Q.isRelLowerSet_faces hσ).2 (Finset.image_subset_image hτ)
        (Finset.image_nonempty.mpr hne)

private theorem precomplexSubcomplex_map (P : PreAbstractSimplicialComplex ι) :
    let _ := Classical.decEq ι
    (precomplexSubcomplex K P).toPreAbstractSimplicialComplex.map
        (Function.Embedding.subtype fun v : ι =>
          ({v} : Finset ι) ∈ P ⊓ K.toPreAbstractSimplicialComplex) =
      P ⊓ K.toPreAbstractSimplicialComplex := by
  classical
  let PK := P ⊓ K.toPreAbstractSimplicialComplex
  ext ρ
  change ρ ∈ (precomplexSubcomplex K P).toPreAbstractSimplicialComplex.map
      (Function.Embedding.subtype fun v : ι =>
        ({v} : Finset ι) ∈ P ⊓ K.toPreAbstractSimplicialComplex) ↔ ρ ∈ PK
  rw [PreAbstractSimplicialComplex.mem_map_iff]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact hσ
  · intro hρ
    have him : (ρ.preimage Subtype.val Subtype.val_injective.injOn).image Subtype.val = ρ :=
      (Finset.image_preimage Subtype.val ρ Subtype.val_injective.injOn).trans
        (Finset.filter_true_of_mem fun v hv => ⟨⟨v, PK.singleton_mem_of_mem hρ hv⟩, rfl⟩)
    refine ⟨ρ.preimage Subtype.val Subtype.val_injective.injOn, ?_, him⟩
    change (ρ.preimage Subtype.val Subtype.val_injective.injOn).image Subtype.val ∈ PK
    exact him.symm ▸ hρ

attribute [local instance] Classical.decEq in
private def precomplexRealizationHomeomorph (P : PreAbstractSimplicialComplex ι) :
    Realization (precomplexSubcomplex K P) ≃ₜ {y : Realization K // y.val.support ∈ P} :=
  let PK := P ⊓ K.toPreAbstractSimplicialComplex
  let f : {v : ι // ({v} : Finset ι) ∈ PK} ↪ ι := Function.Embedding.subtype _
  have e₁ :=
    (precomplexSubcomplex K P).toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph
    f (precomplexSubcomplex_map K P) rfl inf_le_right
  have e₂ : {y : Realization K // y.val.support ∈ PK} ≃ₜ
      {y : Realization K // y.val.support ∈ P} :=
    Homeomorph.setCongr (s := {y : Realization K | y.val.support ∈ PK})
      (t := {y : Realization K | y.val.support ∈ P})
      (Set.ext fun y : Realization K =>
        PreAbstractSimplicialComplex.mem_inf.trans (and_iff_left (support_mem K y)))
  e₁.trans e₂

private theorem precomplexRealizationHomeomorph_val (P : PreAbstractSimplicialComplex ι)
    (x : Realization (precomplexSubcomplex K P)) :
    (precomplexRealizationHomeomorph K P x).val.val = Finsupp.mapDomain Subtype.val x.val := by
  classical
  let f : {v : ι // ({v} : Finset ι) ∈ P ⊓ K.toPreAbstractSimplicialComplex} ↪ ι :=
    Function.Embedding.subtype _
  rw [precomplexRealizationHomeomorph, Homeomorph.trans_apply, Homeomorph.setCongr_apply]
  exact PreAbstractSimplicialComplex.realizationRelabelingHomeomorph_val _ f
    (precomplexSubcomplex_map K P) rfl inf_le_right x

private theorem precomplexRealizationHomeomorph_support_mem (P Q : PreAbstractSimplicialComplex ι)
    (x : Realization (precomplexSubcomplex K P)) :
    (precomplexRealizationHomeomorph K P x).val.val.support ∈ Q ↔
      x.val.support ∈ precomplexRestrict P Q K := by
  classical
  have hsupp : (precomplexRealizationHomeomorph K P x).val.val.support =
      x.val.support.image Subtype.val := by
    rw [precomplexRealizationHomeomorph_val,
      ← Finsupp.support_mapDomain_of_nonneg (fun _ => Realization.nonneg _ x _)]
  change (precomplexRealizationHomeomorph K P x).val.val.support ∈ Q ↔
    (x.val.support.image Subtype.val) ∈ Q
  rw [hsupp]

private def diffHomeomorph (P Q : PreAbstractSimplicialComplex ι) :
    ↥{x : Realization (precomplexSubcomplex K P) | x.val.support ∉ precomplexRestrict P Q K} ≃ₜ
      ↥{y : Realization K | y.val.support ∈ P ∧ y.val.support ∉ Q} :=
  let e := precomplexRealizationHomeomorph K P
  { toFun x := ⟨(e x.val).val, (e x.val).property, fun h =>
      x.property ((precomplexRealizationHomeomorph_support_mem K P Q x.val).1 h)⟩
    invFun y := ⟨e.symm ⟨y.val, y.property.1⟩, fun h => y.property.2 (by
      have hmem := (precomplexRealizationHomeomorph_support_mem K P Q
        (e.symm ⟨y.val, y.property.1⟩)).2 h
      rwa [e.apply_symm_apply] at hmem)⟩
    left_inv x := Subtype.ext (e.symm_apply_apply x.val)
    right_inv y := Subtype.ext
      (congrArg (fun z : {y : Realization K // y.val.support ∈ P} => z.val)
        (e.apply_symm_apply ⟨y.val, y.property.1⟩))
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

private theorem compactSupportCohomologyMap_congr {X Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {f g : TopCat.of X ⟶ TopCat.of Y} (h : f = g)
    (hf : IsProperMap f) (hg : IsProperMap g) {C : Type u} [Category.{v} C]
    [HasCoproducts.{v} C] [Abelian C] (R : C) (k : Type v) [Ring k] [Linear k C]
    (M : C) (n : ℕ) :
    TopCat.compactSupportCohomologyMap (R := R) (k := k) (M := M) f hf n =
      TopCat.compactSupportCohomologyMap (R := R) (k := k) (M := M) g hg n := by
  subst h
  rfl

private def compactSupportCohomologyIsoOfHomeomorph {X Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    {C : Type u} [Category.{v} C] [HasCoproducts.{v} C] [Abelian C]
    (R : C) (k : Type v) [Ring k] [Linear k C] (M : C) (n : ℕ) :
    (TopCat.of X).compactSupportCohomology R k M n ≅
      (TopCat.of Y).compactSupportCohomology R k M n where
  hom := TopCat.compactSupportCohomologyMap (TopCat.ofHom ⟨e.symm, e.symm.continuous⟩)
    e.symm.isProperMap n
  inv := TopCat.compactSupportCohomologyMap (TopCat.ofHom ⟨e, e.continuous⟩) e.isProperMap n
  hom_inv_id := by
    rw [← TopCat.compactSupportCohomologyMap_comp]
    have hcomp : TopCat.ofHom ⟨e, e.continuous⟩ ≫ TopCat.ofHom ⟨e.symm, e.symm.continuous⟩ =
        𝟙 (TopCat.of X) := by
      ext x
      exact e.symm_apply_apply x
    rw [compactSupportCohomologyMap_congr hcomp (e.symm.isProperMap.comp e.isProperMap)
      isProperMap_id R k M n]
    exact TopCat.compactSupportCohomologyMap_id n isProperMap_id
  inv_hom_id := by
    rw [← TopCat.compactSupportCohomologyMap_comp]
    have hcomp : TopCat.ofHom ⟨e.symm, e.symm.continuous⟩ ≫ TopCat.ofHom ⟨e, e.continuous⟩ =
        𝟙 (TopCat.of Y) := by
      ext y
      exact e.apply_symm_apply y
    rw [compactSupportCohomologyMap_congr hcomp (e.isProperMap.comp e.symm.isProperMap)
      isProperMap_id R k M n]
    exact TopCat.compactSupportCohomologyMap_id n isProperMap_id

private theorem finite_face_precomplexSubcomplex [Finite (Face K)]
    (P : PreAbstractSimplicialComplex ι) :
    Finite (Face (precomplexSubcomplex K P)) := by
  classical
  refine Finite.of_injective
    (fun σ : Face (precomplexSubcomplex K P) =>
      (⟨σ.val.image Subtype.val, (σ.property : _).2⟩ : Face K)) fun σ τ h => ?_
  apply Subtype.ext
  exact Finset.image_injective Subtype.val_injective (congrArg Subtype.val h)

private theorem finsum_face_precomplexRestrict
    (P Q : PreAbstractSimplicialComplex ι) :
    ∑ᶠ σ : {σ : Face (precomplexSubcomplex K P) // σ.val ∉ precomplexRestrict P Q K},
        (-1 : ℤ) ^ (σ.val.val.card + 1) =
      ∑ᶠ σ : {σ : Face K // σ.val ∈ P ∧ σ.val ∉ Q}, (-1 : ℤ) ^ (σ.val.val.card + 1) := by
  classical
  let e : {σ : Face (precomplexSubcomplex K P) // σ.val ∉ precomplexRestrict P Q K} ≃
      {σ : Face K // σ.val ∈ P ∧ σ.val ∉ Q} :=
    { toFun σ := ⟨⟨σ.val.val.image Subtype.val, (σ.val.property : _).2⟩, (σ.val.property : _).1,
      σ.property⟩
      invFun σ :=
        ⟨⟨σ.val.val.preimage Subtype.val Subtype.val_injective.injOn, by
          have him :
            (σ.val.val.preimage Subtype.val Subtype.val_injective.injOn).image Subtype.val =
              σ.val.val :=
            (Finset.image_preimage Subtype.val σ.val.val Subtype.val_injective.injOn).trans
              (Finset.filter_true_of_mem fun v hv =>
                ⟨⟨v, (P ⊓ K.toPreAbstractSimplicialComplex).singleton_mem_of_mem
                  ⟨σ.property.1, σ.val.property⟩ hv⟩, rfl⟩)
          change (σ.val.val.preimage Subtype.val Subtype.val_injective.injOn).image Subtype.val ∈
            P ⊓ K.toPreAbstractSimplicialComplex
          exact him.symm ▸ ⟨σ.property.1, σ.val.property⟩⟩, fun h => by
          have him :
            (σ.val.val.preimage Subtype.val Subtype.val_injective.injOn).image Subtype.val =
              σ.val.val :=
            (Finset.image_preimage Subtype.val σ.val.val Subtype.val_injective.injOn).trans
              (Finset.filter_true_of_mem fun v hv =>
                ⟨⟨v, (P ⊓ K.toPreAbstractSimplicialComplex).singleton_mem_of_mem
                  ⟨σ.property.1, σ.val.property⟩ hv⟩, rfl⟩)
          change
            (σ.val.val.preimage Subtype.val Subtype.val_injective.injOn).image Subtype.val ∈ Q at h
          exact σ.property.2 (him ▸ h)⟩
      left_inv σ := Subtype.ext (Subtype.ext (by
        ext v
        simp only [Finset.mem_preimage, Finset.mem_image, Subtype.val_injective.eq_iff,
          exists_eq_right]))
      right_inv σ := Subtype.ext (Subtype.ext
        ((Finset.image_preimage Subtype.val σ.val.val Subtype.val_injective.injOn).trans
          (Finset.filter_true_of_mem fun v hv =>
            ⟨⟨v, (P ⊓ K.toPreAbstractSimplicialComplex).singleton_mem_of_mem
              ⟨σ.property.1, σ.val.property⟩ hv⟩, rfl⟩))) }
  rw [← finsum_comp_equiv e.symm (f := fun σ :
      {σ : Face (precomplexSubcomplex K P) // σ.val ∉ precomplexRestrict P Q K} =>
        (-1 : ℤ) ^ (σ.val.val.card + 1))]
  refine finsum_congr fun σ => ?_
  have hcard : (e.symm σ).val.val.card = σ.val.val.card := by
    have he := congrArg (fun τ : {σ : Face K // σ.val ∈ P ∧ σ.val ∉ Q} => τ.val.val.card)
      (e.apply_symm_apply σ)
    simpa [e, Finset.card_image_of_injective _ Subtype.val_injective] using he
  rw [hcard]

/-- Over a field `k`, the compactly supported cohomology of the locally closed stratum
`{y : Realization K | y.1.support ∈ P ∧ y.1.support ∉ Q}` is finite-dimensional in every
degree. -/
theorem finite_compactSupportCohomology_diff [Finite (Face K)]
    (P Q : PreAbstractSimplicialComplex ι) (k : Type v) [Field k] (n : ℕ) :
    Module.Finite k
      ((TopCat.of
          ↥{y : Realization K | y.val.support ∈ P ∧ y.val.support ∉ Q}).compactSupportCohomology
        (ModuleCat.of k k) k (ModuleCat.of k k) n) := by
  have := finite_face_precomplexSubcomplex K P
  have := finite_compactSupportCohomology_complement (precomplexSubcomplex K P)
    (precomplexRestrict P Q K) k n
  exact Module.Finite.equiv
    (compactSupportCohomologyIsoOfHomeomorph (diffHomeomorph K P Q) (ModuleCat.of k k) k
      (ModuleCat.of k k) n).toLinearEquiv

/-- Over a field `k`, the compactly supported cohomology of the locally closed stratum
`{y : Realization K | y.1.support ∈ P ∧ y.1.support ∉ Q}` vanishes in all sufficiently large
degrees. -/
theorem eventually_isZero_compactSupportCohomology_diff [Finite (Face K)]
    (P Q : PreAbstractSimplicialComplex ι) (k : Type v) [Field k] :
    ∀ᶠ n in Filter.atTop, Limits.IsZero
      ((TopCat.of
          ↥{y : Realization K | y.val.support ∈ P ∧ y.val.support ∉ Q}).compactSupportCohomology
        (ModuleCat.of k k) k (ModuleCat.of k k) n) := by
  have := finite_face_precomplexSubcomplex K P
  filter_upwards [eventually_isZero_compactSupportCohomology_complement
    (precomplexSubcomplex K P) (precomplexRestrict P Q K) k] with n hn
  exact hn.of_iso (compactSupportCohomologyIsoOfHomeomorph (diffHomeomorph K P Q)
    (ModuleCat.of k k) k (ModuleCat.of k k) n).symm

/-- **Euler--Poincaré for a locally closed simplicial stratum**: over any field `k`, the
alternating sum of the Betti numbers of
`H^*_c({y : Realization K | y.1.support ∈ P ∧ y.1.support ∉ Q}; k)` equals the alternating count of
faces of `K` belonging to `P` and not to `Q`. -/
theorem finsum_finrank_compactSupportCohomology_diff [Finite (Face K)]
    (P Q : PreAbstractSimplicialComplex ι) (k : Type v) [Field k] :
    ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * Module.finrank k
        ((TopCat.of
            ↥{y : Realization K | y.val.support ∈ P ∧ y.val.support ∉ Q}).compactSupportCohomology
          (ModuleCat.of k k) k (ModuleCat.of k k) i) =
      ∑ᶠ σ : {σ : Face K // σ.val ∈ P ∧ σ.val ∉ Q}, (-1 : ℤ) ^ (σ.val.val.card + 1) := by
  have := finite_face_precomplexSubcomplex K P
  have hfin (i : ℕ) : Module.finrank k
      ((TopCat.of
          ↥{y : Realization K | y.val.support ∈ P ∧ y.val.support ∉ Q}).compactSupportCohomology
        (ModuleCat.of k k) k (ModuleCat.of k k) i) =
      Module.finrank k
        ((TopCat.of ↥{x : Realization (precomplexSubcomplex K P) |
            x.val.support ∉ precomplexRestrict P Q K}).compactSupportCohomology
          (ModuleCat.of k k) k (ModuleCat.of k k) i) :=
    (compactSupportCohomologyIsoOfHomeomorph (diffHomeomorph K P Q) (ModuleCat.of k k) k
      (ModuleCat.of k k) i).symm.toLinearEquiv.finrank_eq
  simp_rw [hfin]
  rw [finsum_finrank_compactSupportCohomology_complement (precomplexSubcomplex K P)
    (precomplexRestrict P Q K) k]
  exact finsum_face_precomplexRestrict K P Q

/-- **Scissor additivity for compactly supported Euler characteristic**: for nested precomplexes
`Q ≤ P`, the alternating sum of compactly supported Betti numbers of `|K| \ |Q|` equals that of
`|P| \ |Q|` plus that of `|K| \ |P|`. -/
theorem finsum_finrank_compactSupportCohomology_compl_eq_add_of_le [Finite (Face K)]
    {Q P : PreAbstractSimplicialComplex ι} (hQP : Q ≤ P) (k : Type v) [Field k] :
    ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * Module.finrank k
        ((TopCat.of ↥{y : Realization K | y.val.support ∉ Q}).compactSupportCohomology
          (ModuleCat.of k k) k (ModuleCat.of k k) i) =
      ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * Module.finrank k
          ((TopCat.of
              ↥{y : Realization K | y.val.support ∈ P ∧ y.val.support ∉ Q}).compactSupportCohomology
            (ModuleCat.of k k) k (ModuleCat.of k k) i) +
        ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * Module.finrank k
          ((TopCat.of ↥{y : Realization K | y.val.support ∉ P}).compactSupportCohomology
            (ModuleCat.of k k) k (ModuleCat.of k k) i) := by
  rw [finsum_finrank_compactSupportCohomology_complement K Q k,
    finsum_finrank_compactSupportCohomology_diff K P Q k,
    finsum_finrank_compactSupportCohomology_complement K P k]
  exact finsum_face_notMem_eq_add_of_le K hQP

end Scissor

end PaperLib.AbstractSimplicialComplex
