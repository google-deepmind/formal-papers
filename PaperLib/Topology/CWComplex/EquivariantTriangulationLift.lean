module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import PaperLib.RepresentationTheory.BurnsideRing.OrbitType
public import PaperLib.Topology.CWComplex.EquivariantSkeleton
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph

import PaperLib.Geometry.Manifold.CompactLieSlice.OrbitTypeFiniteness
import PaperLib.Topology.CWComplex.SimplexOrbitLift
import PaperLib.Topology.CWComplex.SliceCoveringHomotopy
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Skeleton
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Ball
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Realization
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Realization

/-!
# Barycentric Subdivision Carrier Property and Equivariant CW Skeleton Assembly

This module proves the maximum-chain carrier property of the first barycentric subdivision
homeomorphism, constructs the standard pair homeomorphism `(D^{k+1}, S^k) ≃ (Δ^{k+1}, ∂Δ^{k+1})`,
and assembles lifted monotone-orbit-type simplices on the first barycentric subdivision of an
orbit-stratified triangulation into a finite equivariant CW skeleton via pushouts in `TopCat`,
unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Topology.stdClosedBallHomeomorphStdSimplex`: pair homeomorphism from the unit closed
  Euclidean `(k + 1)`-ball `TopologicalSpace.EquivariantCW.StdClosedBall k` onto the standard
  `(k + 1)`-simplex `Convexity.StdSimplex ℝ (Fin (k + 2))`.

## Main results

* `PaperLib.Topology.support_barycentricSubdivisionRealizationHomeomorph`: the support of the image
  of a point under the barycentric subdivision homeomorphism equals the maximum face of its support
  chain.
* `PaperLib.Topology.stdClosedBallHomeomorphStdSimplex_mem_boundary_iff`: boundary characterization
  matching `‖u‖ = 1` on `D^{k+1}` with the vanishing of at least one barycentric coordinate on
  `Δ^{k+1}`.
* `PaperLib.Topology.exists_equivariantFiniteCWSkeleton_of_orbit_triangulation`: every compact
  smooth `G`-manifold whose orbit space admits a finite triangulation with subcomplex orbit-type
  strata admits a finite `G`-CW skeleton of some finite dimension `d`.

## References

* S. Illman, *The equivariant triangulation theorem for actions of compact Lie groups*,
  Mathematische Annalen **262** (1983), 487–501.
* S. Schwede, *Global Homotopy Theory*, New Mathematical Monographs **34**, Cambridge University
  Press, 2018.
* T. tom Dieck, *Transformation Groups*, De Gruyter Studies in Mathematics **8**, Walter de
  Gruyter, 1987.
* Aleksandar Miladinović, *$G\operatorname{-CGWH}$ spaces and their (homotopy) colimits*,
  arXiv:2508.19037 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory Convexity Filter Function Limits Set TopologicalSpace Topology
open scoped ContDiff Manifold

namespace PaperLib.Topology

universe u

/-! ### 1. Barycentric Subdivision Carrier Property -/

/-- For every point `x` in the realization of the first barycentric subdivision of an abstract
simplicial complex `K`, the support of `x` has a maximum face `σ` under inclusion, and `σ` equals
the support of `K.barycentricSubdivisionRealizationHomeomorph x`. -/
theorem support_barycentricSubdivisionRealizationHomeomorph
    {ι : Type*} (K : AbstractSimplicialComplex ι)
    (x : (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex).Realization) :
    ∃ σ ∈ x.val.support,
      σ.val = (K.barycentricSubdivisionRealizationHomeomorph x).val.support ∧
      ∀ τ ∈ x.val.support, τ.val ⊆ σ.val := by
  classical
  let K' :=
    TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K.toPreAbstractSimplicialComplex
  have hx_mem : x.val.support ∈ K' := K'.support_mem x
  have hne : x.val.support.Nonempty :=
    (TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp hx_mem).1
  obtain ⟨σ₀, hσ₀_mem, hσ₀_max⟩ :=
    Finset.exists_max_image x.val.support (fun τ ↦ τ.val.card) hne
  have hsub : ∀ τ ∈ x.val.support, τ.val ⊆ σ₀.val := fun τ hτ ↦ by
    rcases TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
        hx_mem hτ hσ₀_mem with h | h
    · exact h
    · rw [Finset.eq_of_subset_of_card_le h (hσ₀_max τ hτ)]
  refine ⟨σ₀, hσ₀_mem, ?_, hsub⟩
  ext v
  rw [Finsupp.mem_support_iff, K.barycentricSubdivisionRealizationHomeomorph_apply x,
    K.barycentricSubdivisionRealizationMap_val x,
    K.barycentricSubdivisionLinearMap_apply x.val v]
  have hterm_nonneg : ∀ τ ∈ x.val.support,
      0 ≤ x.val τ * if v ∈ τ.val then (τ.val.card : ℝ)⁻¹ else 0 := fun τ hτ ↦ by
    refine mul_nonneg (le_of_lt (AbstractSimplicialComplex.Realization.pos_of_mem_support K' x hτ))
      ?_
    split_ifs <;> positivity
  constructor
  · intro hv
    have hσ₀_ne : σ₀.val.Nonempty := (K.isRelLowerSet_faces σ₀.property).1
    have hpos : 0 < x.val σ₀ * if v ∈ σ₀.val then (σ₀.val.card : ℝ)⁻¹ else 0 := by
      simp only [hv, ↓reduceIte]
      exact mul_pos (AbstractSimplicialComplex.Realization.pos_of_mem_support K' x hσ₀_mem)
        (inv_pos.mpr (Nat.cast_pos.mpr hσ₀_ne.card_pos))
    have hsum_pos : 0 < ∑ τ ∈ x.val.support,
        x.val τ * if v ∈ τ.val then (τ.val.card : ℝ)⁻¹ else 0 :=
      lt_of_lt_of_le hpos (Finset.single_le_sum hterm_nonneg hσ₀_mem)
    exact ne_of_gt hsum_pos
  · intro hsum_ne
    by_contra hv
    apply hsum_ne
    refine Finset.sum_eq_zero fun τ hτ ↦ ?_
    have hvτ : v ∉ τ.val := fun h ↦ hv (hsub τ hτ h)
    simp [hvτ]

/-! ### 2. Standard Closed Ball to Standard Simplex Pair Homeomorphism -/

/-- Pair homeomorphism from the unit closed Euclidean `(k + 1)`-ball
`TopologicalSpace.EquivariantCW.StdClosedBall k` onto the standard `(k + 1)`-simplex
`Convexity.StdSimplex ℝ (Fin (k + 2))`. -/
def stdClosedBallHomeomorphStdSimplex (k : ℕ) :
    EquivariantCW.StdClosedBall k ≃ₜ StdSimplex ℝ (Fin (k + 2)) :=
  (AbstractSimplicialComplex.realizationTopHomeomorphClosedBall (k + 1)).symm.trans
    AbstractSimplicialComplex.realizationTopHomeomorphStdSimplex

/-- A point `u` of the unit closed `(k + 1)`-ball lies on the boundary sphere `‖u‖ = 1` if and only
if at least one barycentric coordinate of `stdClosedBallHomeomorphStdSimplex k u` vanishes. -/
theorem stdClosedBallHomeomorphStdSimplex_mem_boundary_iff (k : ℕ)
    (u : EquivariantCW.StdClosedBall k) :
    ‖(u : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 ↔
      ∃ i : Fin (k + 2), (stdClosedBallHomeomorphStdSimplex k u).weights i = 0 := by
  let x := (AbstractSimplicialComplex.realizationTopHomeomorphClosedBall (k + 1)).symm u
  have hx : AbstractSimplicialComplex.realizationTopHomeomorphClosedBall (k + 1) x = u :=
    (AbstractSimplicialComplex.realizationTopHomeomorphClosedBall (k + 1)).apply_symm_apply u
  have hnorm : ‖(u : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 ↔ x.val.support ≠ Finset.univ := by
    rw [← hx]
    exact AbstractSimplicialComplex.realizationTopHomeomorphClosedBall_norm_eq_one_iff (k + 1) x
  rw [hnorm]
  have hweights : ∀ i : Fin (k + 2), (stdClosedBallHomeomorphStdSimplex k u).weights i = x.val i :=
    fun i ↦ AbstractSimplicialComplex.realizationTopHomeomorphStdSimplex_apply x i
  simp_rw [hweights]
  constructor
  · intro hne
    by_contra hall
    push Not at hall
    apply hne
    ext i
    simp [Finsupp.mem_support_iff, hall i]
  · rintro ⟨i, hi⟩ heq
    have hmem : i ∈ x.val.support := heq.symm ▸ Finset.mem_univ i
    exact (Finsupp.mem_support_iff.mp hmem) hi

/-! ### 3. Ordered Chain Embeddings and Simplex Lifting on the Barycentric Subdivision -/

private lemma card_injOn_of_mem_barycentricSubdivision {m : ℕ}
    {K : AbstractSimplicialComplex (Fin m)}
    {Δ : Finset (TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex)}
    (hΔ : Δ ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex) :
    Set.InjOn (fun σ : TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex ↦ σ.val.card) Δ := by
  intro σ hσ τ hτ hcard
  rcases TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
      hΔ hσ hτ with h | h
  · exact Subtype.ext (Finset.eq_of_subset_of_card_le h (le_of_eq hcard.symm))
  · exact Subtype.ext (Finset.eq_of_subset_of_card_le h (le_of_eq hcard)).symm

private lemma mapDomain_emb_apply {α β : Type*} [Finite α]
    (v : α ↪ β) (w : α →₀ ℝ) (i : α) :
    (w.mapDomain v) (v i) = w i := by
  classical
  have := Fintype.ofFinite α
  rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  simp [Finsupp.single_apply, v.injective.eq_iff]

private def chainOrderEmb {m k : ℕ} {K : AbstractSimplicialComplex (Fin m)}
    {Δ : Finset (TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex)}
    (hΔ : Δ ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex)
    (hcard : Δ.card = k + 1) :
    Fin (k + 1) ↪ TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex := by
  classical
  let S : Finset ℕ := Δ.image (fun σ ↦ σ.val.card)
  have hS : S.card = k + 1 := by
    rw [Finset.card_image_of_injOn (card_injOn_of_mem_barycentricSubdivision hΔ), hcard]
  let e : Fin (k + 1) ≃o ↥S := S.orderIsoOfFin hS
  refine ⟨fun i ↦ (Finset.mem_image.mp (e i).property).choose, fun i j hij ↦ ?_⟩
  have hi := (Finset.mem_image.mp (e i).property).choose_spec.2
  have hj := (Finset.mem_image.mp (e j).property).choose_spec.2
  exact e.injective (Subtype.ext (hi.symm.trans ((congrArg (fun σ ↦ σ.val.card) hij).trans hj)))

private lemma chainOrderEmb_mem {m k : ℕ} {K : AbstractSimplicialComplex (Fin m)}
    {Δ : Finset (TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex)}
    (hΔ : Δ ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex)
    (hcard : Δ.card = k + 1) (i : Fin (k + 1)) :
    chainOrderEmb hΔ hcard i ∈ Δ := by
  classical
  let S : Finset ℕ := Δ.image (fun σ ↦ σ.val.card)
  have hS : S.card = k + 1 := by
    rw [Finset.card_image_of_injOn (card_injOn_of_mem_barycentricSubdivision hΔ), hcard]
  exact (Finset.mem_image.mp ((S.orderIsoOfFin hS) i).property).choose_spec.1

private lemma chainOrderEmb_image_univ {m k : ℕ} {K : AbstractSimplicialComplex (Fin m)}
    {Δ : Finset (TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex)}
    (hΔ : Δ ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex)
    (hcard : Δ.card = k + 1) :
    Finset.image (chainOrderEmb hΔ hcard) Finset.univ = Δ := by
  classical
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro σ hσ
    rcases Finset.mem_image.mp hσ with ⟨i, _, rfl⟩
    exact chainOrderEmb_mem hΔ hcard i
  · rw [Finset.card_image_of_injective _ (chainOrderEmb hΔ hcard).injective,
      Finset.card_univ, Fintype.card_fin, hcard]

private lemma chainOrderEmb_mono_iff {m k : ℕ} {K : AbstractSimplicialComplex (Fin m)}
    {Δ : Finset (TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex)}
    (hΔ : Δ ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex)
    (hcard : Δ.card = k + 1) (i j : Fin (k + 1)) :
    i ≤ j ↔ (chainOrderEmb hΔ hcard i).val ⊆ (chainOrderEmb hΔ hcard j).val := by
  classical
  let S : Finset ℕ := Δ.image (fun σ ↦ σ.val.card)
  have hS : S.card = k + 1 := by
    rw [Finset.card_image_of_injOn (card_injOn_of_mem_barycentricSubdivision hΔ), hcard]
  let e : Fin (k + 1) ≃o ↥S := S.orderIsoOfFin hS
  have hi_card : (chainOrderEmb hΔ hcard i).val.card = (e i).val :=
    (Finset.mem_image.mp (e i).property).choose_spec.2
  have hj_card : (chainOrderEmb hΔ hcard j).val.card = (e j).val :=
    (Finset.mem_image.mp (e j).property).choose_spec.2
  have hcard_le : i ≤ j ↔
    (chainOrderEmb hΔ hcard i).val.card ≤ (chainOrderEmb hΔ hcard j).val.card := by
    rw [hi_card, hj_card]
    exact e.le_iff_le.symm
  rw [hcard_le]
  constructor
  · intro hle
    rcases TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
        hΔ (chainOrderEmb_mem hΔ hcard i) (chainOrderEmb_mem hΔ hcard j) with h | h
    · exact h
    · rw [Finset.eq_of_subset_of_card_le h hle]
  · exact Finset.card_le_card

private def faceSubspaceHomeomorphStdSimplex {m k : ℕ} {K : AbstractSimplicialComplex (Fin m)}
    {Δ : Finset (TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex)}
    (hΔ : Δ ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex)
    (hcard : Δ.card = k + 1) :
    {x : (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex).Realization // x.val.support ⊆ Δ} ≃ₜ
      StdSimplex ℝ (Fin (k + 1)) := by
  classical
  let K' :=
    TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K.toPreAbstractSimplicialComplex
  let v := chainOrderEmb hΔ hcard
  have hv_img : Finset.image v Finset.univ = Δ := chainOrderEmb_image_univ hΔ hcard
  have : CompactSpace K'.Realization :=
    (AbstractSimplicialComplex.compactSpace_realization_iff_finite K').mpr inferInstance
  have hclosed : IsClosed {x : K'.Realization | x.val.support ⊆ Δ} := by
    have heq : {x : K'.Realization | x.val.support ⊆ Δ} =
        ⋂ σ ∈ ({σ | σ ∉ Δ} : Set (TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex)),
          {x : K'.Realization | x.val σ = 0} := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter]
      constructor
      · intro hsub σ hnot
        by_contra hne
        exact hnot (hsub (Finsupp.mem_support_iff.mpr hne))
      · intro hzero σ hmem
        by_contra hnot
        exact (Finsupp.mem_support_iff.mp hmem) (hzero σ hnot)
    rw [heq]
    refine isClosed_biInter fun σ _ ↦ isClosed_singleton.preimage ?_
    exact (continuous_apply σ).comp (AbstractSimplicialComplex.continuous_realization_coe K')
  have : CompactSpace {x : K'.Realization // x.val.support ⊆ Δ} :=
    isCompact_iff_compactSpace.mp hclosed.isCompact
  have : T2Space (StdSimplex ℝ (Fin (k + 1))) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (k + 1))).t2Space
  let toFun : {x : K'.Realization // x.val.support ⊆ Δ} → StdSimplex ℝ (Fin (k + 1)) :=
    fun x ↦
      { weights := Finsupp.equivFunOnFinite.symm (fun i ↦ x.val.val (v i))
        nonneg := fun i ↦ by
          rw [Finsupp.equivFunOnFinite_symm_apply_apply]
          exact AbstractSimplicialComplex.Realization.nonneg K' x.val (v i)
        total := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
          have hsum := AbstractSimplicialComplex.Realization.sum_eq_one K' x.val
          rw [Finsupp.sum] at hsum
          rw [← Finset.sum_image (fun i _ j _ hij ↦ v.injective hij), hv_img,
            ← Finset.sum_subset x.property (fun σ _ hnot ↦ Finsupp.notMem_support_iff.mp hnot)]
          exact hsum }
  let invFun : StdSimplex ℝ (Fin (k + 1)) → {x : K'.Realization // x.val.support ⊆ Δ} :=
    fun t ↦
      let w : TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex →₀ ℝ :=
        t.weights.mapDomain v
      have hw_apply : ∀ i, w (v i) = t.weights i :=
        fun i ↦ mapDomain_emb_apply v t.weights i
      have hw_supp : w.support = Finset.image v t.weights.support := by
        ext σ
        simp only [Finsupp.mem_support_iff, Finset.mem_image]
        constructor
        · intro hne
          by_cases hmem : σ ∈ Set.range v
          · rcases hmem with ⟨i, rfl⟩
            exact ⟨i, by rwa [hw_apply] at hne, rfl⟩
          · exact absurd (Finsupp.mapDomain_of_notMem_range t.weights σ hmem) hne
        · rintro ⟨i, hi, rfl⟩
          rwa [hw_apply]
      have hw_sub : w.support ⊆ Δ := by
        rw [hw_supp, ← hv_img]
        exact Finset.image_subset_image (Finset.subset_univ _)
      have hw_ne : w.support.Nonempty := by
        rw [hw_supp]
        exact t.support_weights_nonempty.image v
      have hw_mem : w ∈ K'.standardGeometricComplex.space := by
        rw [TauCeti.mem_standardGeometricComplex_space_iff]
        refine ⟨fun σ ↦ ?_, ?_, (K'.isRelLowerSet_faces hΔ).2 hw_sub hw_ne⟩
        · by_cases hmem : σ ∈ Set.range v
          · rcases hmem with ⟨i, rfl⟩
            rw [hw_apply]
            exact t.weights_nonneg i
          · rw [Finsupp.mapDomain_of_notMem_range t.weights σ hmem]
        · rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
          exact t.total
      ⟨⟨w, hw_mem⟩, hw_sub⟩
  let e : {x : K'.Realization // x.val.support ⊆ Δ} ≃ StdSimplex ℝ (Fin (k + 1)) :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun x ↦ by
        refine Subtype.ext (Subtype.ext (Finsupp.ext fun σ ↦ ?_))
        by_cases hmem : σ ∈ Set.range v
        · rcases hmem with ⟨i, rfl⟩
          change (toFun x).weights.mapDomain v (v i) = x.val.val (v i)
          rw [mapDomain_emb_apply v]
          exact Finsupp.equivFunOnFinite_symm_apply_apply _ i
        · change (toFun x).weights.mapDomain v σ = x.val.val σ
          rw [Finsupp.mapDomain_of_notMem_range _ σ hmem]
          have hnotΔ : σ ∉ Δ := by
            rw [← hv_img]
            intro h
            rcases Finset.mem_image.mp h with ⟨i, _, rfl⟩
            exact hmem ⟨i, rfl⟩
          exact (Finsupp.notMem_support_iff.mp fun hs ↦ hnotΔ (x.property hs)).symm
      right_inv := fun t ↦ by
        refine StdSimplex.ext (Finsupp.ext fun i ↦ ?_)
        change (Finsupp.equivFunOnFinite.symm fun j ↦ (t.weights.mapDomain v) (v j)) i =
          t.weights i
        rw [Finsupp.equivFunOnFinite_symm_apply_apply, mapDomain_emb_apply v] }
  have hcont : Continuous e := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (k + 1))).continuous_iff,
      continuous_pi_iff]
    intro i
    change Continuous fun x : {x : K'.Realization // x.val.support ⊆ Δ} ↦
      (Finsupp.equivFunOnFinite.symm fun j ↦ x.val.val (v j)) i
    simp_rw [Finsupp.equivFunOnFinite_symm_apply_apply]
    exact ((continuous_apply (v i)).comp
      (AbstractSimplicialComplex.continuous_realization_coe K')).comp continuous_subtypeVal
  exact hcont.homeoOfEquivCompactToT2

private def simplexToRealization {m k : ℕ} {K : AbstractSimplicialComplex (Fin m)}
    {Δ : Finset (TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex)}
    (hΔ : Δ ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex)
    (hcard : Δ.card = k + 1) (t : StdSimplex ℝ (Fin (k + 1))) :
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex).Realization :=
  ((faceSubspaceHomeomorphStdSimplex hΔ hcard).symm t).val

private lemma continuous_simplexToRealization {m k : ℕ} {K : AbstractSimplicialComplex (Fin m)}
    {Δ : Finset (TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex)}
    (hΔ : Δ ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex)
    (hcard : Δ.card = k + 1) :
    Continuous (simplexToRealization hΔ hcard) :=
  continuous_subtypeVal.comp (faceSubspaceHomeomorphStdSimplex hΔ hcard).symm.continuous

private lemma injective_simplexToRealization {m k : ℕ} {K : AbstractSimplicialComplex (Fin m)}
    {Δ : Finset (TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex)}
    (hΔ : Δ ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex)
    (hcard : Δ.card = k + 1) :
    Function.Injective (simplexToRealization hΔ hcard) :=
  Subtype.val_injective.comp (faceSubspaceHomeomorphStdSimplex hΔ hcard).symm.injective

private lemma faceSubspaceHomeomorphStdSimplex_apply_weights {m k : ℕ}
    {K : AbstractSimplicialComplex (Fin m)}
    {Δ : Finset (TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex)}
    (hΔ : Δ ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex)
    (hcard : Δ.card = k + 1)
    (x : {x : (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex).Realization // x.val.support ⊆ Δ})
    (i : Fin (k + 1)) :
    (faceSubspaceHomeomorphStdSimplex hΔ hcard x).weights i =
      x.val.val (chainOrderEmb hΔ hcard i) :=
  Finsupp.equivFunOnFinite_symm_apply_apply (fun j ↦ x.val.val (chainOrderEmb hΔ hcard j)) i

private lemma simplexToRealization_apply_emb {m k : ℕ} {K : AbstractSimplicialComplex (Fin m)}
    {Δ : Finset (TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex)}
    (hΔ : Δ ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex)
    (hcard : Δ.card = k + 1) (t : StdSimplex ℝ (Fin (k + 1))) (i : Fin (k + 1)) :
    (simplexToRealization hΔ hcard t).val (chainOrderEmb hΔ hcard i) = t.weights i := by
  rw [simplexToRealization, ← faceSubspaceHomeomorphStdSimplex_apply_weights hΔ hcard,
    (faceSubspaceHomeomorphStdSimplex hΔ hcard).apply_symm_apply]

private lemma support_simplexToRealization {m k : ℕ} {K : AbstractSimplicialComplex (Fin m)}
    {Δ : Finset (TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex)}
    (hΔ : Δ ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex)
    (hcard : Δ.card = k + 1) (t : StdSimplex ℝ (Fin (k + 1))) :
    (simplexToRealization hΔ hcard t).val.support =
      Finset.image (chainOrderEmb hΔ hcard) t.weights.support := by
  classical
  have hsub : (simplexToRealization hΔ hcard t).val.support ⊆ Δ :=
    ((faceSubspaceHomeomorphStdSimplex hΔ hcard).symm t).property
  ext σ
  simp only [Finsupp.mem_support_iff, Finset.mem_image]
  constructor
  · intro hne
    have hσΔ : σ ∈ Δ := hsub (Finsupp.mem_support_iff.mpr hne)
    rw [← chainOrderEmb_image_univ hΔ hcard] at hσΔ
    rcases Finset.mem_image.mp hσΔ with ⟨i, _, rfl⟩
    refine ⟨i, ?_, rfl⟩
    rwa [← simplexToRealization_apply_emb hΔ hcard t i]
  · rintro ⟨i, hi, rfl⟩
    rwa [simplexToRealization_apply_emb hΔ hcard t i]

private lemma support_barycentric_simplexToRealization {m k : ℕ}
    {K : AbstractSimplicialComplex (Fin m)}
    {Δ : Finset (TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex)}
    (hΔ : Δ ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex)
    (hcard : Δ.card = k + 1) (t : StdSimplex ℝ (Fin (k + 1))) :
    (K.barycentricSubdivisionRealizationHomeomorph (simplexToRealization hΔ hcard t)).val.support =
      (chainOrderEmb hΔ hcard (maxSupportIndex t)).val := by
  obtain ⟨σ, hσ_mem, hσ_eq, hσ_max⟩ :=
    support_barycentricSubdivisionRealizationHomeomorph K (simplexToRealization hΔ hcard t)
  rw [← hσ_eq]
  have hmax_mem : chainOrderEmb hΔ hcard (maxSupportIndex t) ∈
      (simplexToRealization hΔ hcard t).val.support := by
    rw [support_simplexToRealization hΔ hcard t]
    exact Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr (pos_apply_maxSupportIndex t).ne')
  have h1 : (chainOrderEmb hΔ hcard (maxSupportIndex t)).val ⊆ σ.val := hσ_max _ hmax_mem
  rw [support_simplexToRealization hΔ hcard t] at hσ_mem
  rcases Finset.mem_image.mp hσ_mem with ⟨i, hi, rfl⟩
  have hi_le : i ≤ maxSupportIndex t :=
    le_maxSupportIndex_of_pos (lt_of_le_of_ne (t.weights_nonneg i)
      (Finsupp.mem_support_iff.mp hi).symm)
  have h2 :
      (chainOrderEmb hΔ hcard i).val ⊆ (chainOrderEmb hΔ hcard (maxSupportIndex t)).val :=
    (chainOrderEmb_mono_iff hΔ hcard i (maxSupportIndex t)).mp hi_le
  exact Finset.Subset.antisymm h2 h1

/-! ### 4. Orbit-Type Monotonicity and Simplex Lifts from Subcomplex Strata -/

private lemma isSubconjugate_of_support_subset
    {G : Type u} [Group G]
    {M : Type u} [TopologicalSpace M] [MulAction G M]
    {m : ℕ} (K : AbstractSimplicialComplex (Fin m))
    (Φ : K.Realization ≃ₜ MulAction.orbitRel.Quotient G M)
    {r : ℕ} (K_rep : Fin r → Subgroup G)
    (hK_cov : ∀ x : M, ∃ j : Fin r, Subgroup.IsConjugate (MulAction.stabilizer G x) (K_rep j))
    (P : Fin r → PreAbstractSimplicialComplex (Fin m))
    (hP_le : ∀ j : Fin r, P j ≤ K.toPreAbstractSimplicialComplex)
    (hP_iff : ∀ (j : Fin r) (x : K.Realization),
      (∃ y : M, Quotient.mk (MulAction.orbitRel G M) y = Φ x ∧
        Subgroup.IsSubconjugate (K_rep j) (MulAction.stabilizer G y)) ↔
        x.val.support ∈ P j)
    {x₁ x₂ : K.Realization} (hsub : x₁.val.support ⊆ x₂.val.support)
    {y₁ y₂ : M}
    (hy₁ : Quotient.mk (MulAction.orbitRel G M) y₁ = Φ x₁)
    (hy₂ : Quotient.mk (MulAction.orbitRel G M) y₂ = Φ x₂) :
    Subgroup.IsSubconjugate (MulAction.stabilizer G y₂) (MulAction.stabilizer G y₁) := by
  obtain ⟨j₁, hj₁⟩ := hK_cov y₁
  obtain ⟨j₂, hj₂⟩ := hK_cov y₂
  have h1_mem_P : x₁.val.support ∈ P j₁ :=
    (hP_iff j₁ x₁).mp ⟨y₁, hy₁, (Subgroup.isConjugate_symm hj₁).isSubconjugate⟩
  have h1_ne : x₁.val.support.Nonempty := (K.isRelLowerSet_faces (hP_le j₁ h1_mem_P)).1
  have h2_mem : x₂.val.support ∈ P j₂ :=
    (hP_iff j₂ x₂).mp ⟨y₂, hy₂, (Subgroup.isConjugate_symm hj₂).isSubconjugate⟩
  have h1_mem : x₁.val.support ∈ P j₂ := ((P j₂).isRelLowerSet_faces h2_mem).2 hsub h1_ne
  obtain ⟨y₁', hy₁', hsub₁'⟩ := (hP_iff j₂ x₁).mpr h1_mem
  have hconj₁ : Subgroup.IsConjugate (MulAction.stabilizer G y₁') (MulAction.stabilizer G y₁) :=
    (hasSameOrbitType_mk_iff y₁' y₁).mp (by rw [hy₁', hy₁]; exact hasSameOrbitType_refl _)
  exact Subgroup.isSubconjugate_trans hj₂.isSubconjugate
    (Subgroup.isSubconjugate_trans hsub₁' hconj₁.isSubconjugate)

private lemma hasSameOrbitType_of_support_eq
    {G : Type u} [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G]
    {dG : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin dG)) G] [LieGroup (𝓡 dG) ∞ G]
    {M : Type u} [TopologicalSpace M] [MulAction G M]
    {m : ℕ} (K : AbstractSimplicialComplex (Fin m))
    (Φ : K.Realization ≃ₜ MulAction.orbitRel.Quotient G M)
    {r : ℕ} (K_rep : Fin r → Subgroup G)
    (hK_closed : ∀ j : Fin r, IsClosed (K_rep j : Set G))
    (hK_cov : ∀ x : M, ∃ j : Fin r, Subgroup.IsConjugate (MulAction.stabilizer G x) (K_rep j))
    (P : Fin r → PreAbstractSimplicialComplex (Fin m))
    (hP_le : ∀ j : Fin r, P j ≤ K.toPreAbstractSimplicialComplex)
    (hP_iff : ∀ (j : Fin r) (x : K.Realization),
      (∃ y : M, Quotient.mk (MulAction.orbitRel G M) y = Φ x ∧
        Subgroup.IsSubconjugate (K_rep j) (MulAction.stabilizer G y)) ↔
        x.val.support ∈ P j)
    {x₁ x₂ : K.Realization} (heq : x₁.val.support = x₂.val.support) :
    HasSameOrbitType G (Φ x₁) (Φ x₂) := by
  obtain ⟨y₁, hy₁⟩ := Quotient.exists_rep (Φ x₁)
  obtain ⟨y₂, hy₂⟩ := Quotient.exists_rep (Φ x₂)
  obtain ⟨j₁, hj₁⟩ := hK_cov y₁
  obtain ⟨j₂, hj₂⟩ := hK_cov y₂
  have h12 := isSubconjugate_of_support_subset K Φ K_rep hK_cov P hP_le hP_iff
    heq.symm.subset hy₂ hy₁
  have h21 := isSubconjugate_of_support_subset K Φ K_rep hK_cov P hP_le hP_iff
    heq.subset hy₁ hy₂
  have hK12 : Subgroup.IsSubconjugate (K_rep j₁) (K_rep j₂) :=
    Subgroup.isSubconjugate_trans (Subgroup.isConjugate_symm hj₁).isSubconjugate
      (Subgroup.isSubconjugate_trans h12 hj₂.isSubconjugate)
  have hK21 : Subgroup.IsSubconjugate (K_rep j₂) (K_rep j₁) :=
    Subgroup.isSubconjugate_trans (Subgroup.isConjugate_symm hj₂).isSubconjugate
      (Subgroup.isSubconjugate_trans h21 hj₁.isSubconjugate)
  have hKconj : Subgroup.IsConjugate (K_rep j₁) (K_rep j₂) :=
    PaperLib.Manifold.isConjugate_of_isSubconjugate_both
      ⟨inferInstance, dG, inferInstance, show LieGroup (𝓡 dG) ∞ G from inferInstance⟩
      (hK_closed j₁) (hK_closed j₂) hK12 hK21
  rw [← hy₁, ← hy₂, hasSameOrbitType_mk_iff]
  exact Subgroup.isConjugate_trans hj₁
    (Subgroup.isConjugate_trans hKconj (Subgroup.isConjugate_symm hj₂))

private lemma exists_chain_simplex_lift
    {G : Type u} [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G]
    {dG dM : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin dG)) G] [LieGroup (𝓡 dG) ∞ G]
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin dM)) M] [IsManifold (𝓡 dM) ∞ M]
    [MulAction G M] [ContMDiffSMul (𝓡 dG) (𝓡 dM) ∞ G M]
    {m k : ℕ} (K : AbstractSimplicialComplex (Fin m))
    (Φ : K.Realization ≃ₜ MulAction.orbitRel.Quotient G M)
    {r : ℕ} (K_rep : Fin r → Subgroup G)
    (hK_closed : ∀ j : Fin r, IsClosed (K_rep j : Set G))
    (hK_cov : ∀ x : M, ∃ j : Fin r, Subgroup.IsConjugate (MulAction.stabilizer G x) (K_rep j))
    (P : Fin r → PreAbstractSimplicialComplex (Fin m))
    (hP_le : ∀ j : Fin r, P j ≤ K.toPreAbstractSimplicialComplex)
    (hP_iff : ∀ (j : Fin r) (x : K.Realization),
      (∃ y : M, Quotient.mk (MulAction.orbitRel G M) y = Φ x ∧
        Subgroup.IsSubconjugate (K_rep j) (MulAction.stabilizer G y)) ↔
        x.val.support ∈ P j)
    {Δ : Finset (TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex)}
    (hΔ : Δ ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex)
    (hcard : Δ.card = k + 1) :
    ∃ (s : StdSimplex ℝ (Fin (k + 1)) → M) (L : Subgroup G),
      Continuous s ∧
      IsClosed (L : Set G) ∧
      (∀ t, Quotient.mk (MulAction.orbitRel G M) (s t) =
        Φ (K.barycentricSubdivisionRealizationHomeomorph (simplexToRealization hΔ hcard t))) ∧
      (∀ t, L ≤ MulAction.stabilizer G (s t)) ∧
      (∀ t, (∀ i : Fin (k + 1), t.weights i ≠ 0) → MulAction.stabilizer G (s t) = L) := by
  let f : StdSimplex ℝ (Fin (k + 1)) → MulAction.orbitRel.Quotient G M :=
    fun t ↦ Φ (K.barycentricSubdivisionRealizationHomeomorph (simplexToRealization hΔ hcard t))
  have hf_cont : Continuous f :=
    Φ.continuous.comp (K.barycentricSubdivisionRealizationHomeomorph.continuous.comp
      (continuous_simplexToRealization hΔ hcard))
  have hf_const : ∀ t₁ t₂ : StdSimplex ℝ (Fin (k + 1)),
      maxSupportIndex t₁ = maxSupportIndex t₂ → HasSameOrbitType G (f t₁) (f t₂) := by
    intro t₁ t₂ hmax
    refine hasSameOrbitType_of_support_eq (dG := dG) K Φ K_rep hK_closed hK_cov P hP_le hP_iff ?_
    rw [support_barycentric_simplexToRealization hΔ hcard t₁,
      support_barycentric_simplexToRealization hΔ hcard t₂, hmax]
  have hf_mono : ∀ (t₁ t₂ : StdSimplex ℝ (Fin (k + 1))),
      maxSupportIndex t₁ ≤ maxSupportIndex t₂ →
      ∀ (y₁ y₂ : M),
        Quotient.mk (MulAction.orbitRel G M) y₁ = f t₁ →
        Quotient.mk (MulAction.orbitRel G M) y₂ = f t₂ →
        Subgroup.IsSubconjugate (MulAction.stabilizer G y₂) (MulAction.stabilizer G y₁) := by
    intro t₁ t₂ hle y₁ y₂ hy₁ hy₂
    refine isSubconjugate_of_support_subset K Φ K_rep hK_cov P hP_le hP_iff ?_ hy₁ hy₂
    rw [support_barycentric_simplexToRealization hΔ hcard t₁,
      support_barycentric_simplexToRealization hΔ hcard t₂]
    exact (chainOrderEmb_mono_iff hΔ hcard _ _).mp hle
  obtain ⟨s, H, hs_cont, hs_lift, hH_closed, hH_anti, hs_stab⟩ :=
    exists_monotone_simplex_lift (d := dG) (n := dM) f hf_cont hf_const hf_mono
  refine ⟨s, H (Fin.last k), hs_cont, hH_closed (Fin.last k), hs_lift,
    fun t ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hs_stab t]
    exact hH_anti (Fin.le_last (maxSupportIndex t))
  · rw [hs_stab t]
    have hlast : maxSupportIndex t = Fin.last k := by
      refine le_antisymm (Fin.le_last _) ?_
      exact le_maxSupportIndex_of_pos
        (lt_of_le_of_ne (t.weights_nonneg (Fin.last k)) (ht (Fin.last k)).symm)
    rw [hlast]

/-! ### 5. Pushout Criterion and Equivariant Cell Maps -/

private lemma isPushout_of_compact_t2_sumElim {A XPrev B XNext : TopCat.{u}}
    [CompactSpace XPrev] [CompactSpace B] [T2Space XNext]
    (f : A ⟶ XPrev) (i : A ⟶ B) (inl : XPrev ⟶ XNext) (inr : B ⟶ XNext)
    (w : f ≫ inl = i ≫ inr)
    (hsurj : Surjective (Sum.elim (fun x : XPrev ↦ inl x) (fun b : B ↦ inr b)))
    (hinl : Function.Injective (fun x : XPrev ↦ inl x))
    (hrange : ∀ b : B, (∃ x : XPrev, inl x = inr b) → ∃ a : A, i a = b)
    (hfib : ∀ b₁ b₂ : B, inr b₁ = inr b₂ →
      b₁ = b₂ ∨ ∃ a₁ a₂ : A, i a₁ = b₁ ∧ i a₂ = b₂ ∧ f a₁ = f a₂) :
    IsPushout f i inl inr := by
  let q : XPrev ⊕ B → XNext := Sum.elim (fun x : XPrev ↦ inl x) (fun b : B ↦ inr b)
  have hq_cont : Continuous q := inl.hom.continuous.sumElim inr.hom.continuous
  have hq_quot : IsQuotientMap q := hq_cont.isClosedMap.isQuotientMap hq_cont hsurj
  have hcompat : ∀ (t : PushoutCocone f i) (z₁ z₂ : XPrev ⊕ B), q z₁ = q z₂ →
      Sum.elim (fun x : XPrev ↦ t.inl x) (fun b : B ↦ t.inr b) z₁ =
      Sum.elim (fun x : XPrev ↦ t.inl x) (fun b : B ↦ t.inr b) z₂ := by
    intro t z₁ z₂ hqeq
    rcases z₁ with x₁ | b₁ <;> rcases z₂ with x₂ | b₂
    · exact congrArg (fun x ↦ t.inl x) (hinl hqeq)
    · obtain ⟨a, rfl⟩ := hrange b₂ ⟨x₁, hqeq⟩
      have hx : inl x₁ = inl (f a) :=
        hqeq.trans (ConcreteCategory.congr_hom w a).symm
      rw [hinl hx]
      exact ConcreteCategory.congr_hom t.condition a
    · obtain ⟨a, rfl⟩ := hrange b₁ ⟨x₂, hqeq.symm⟩
      have hx : inl x₂ = inl (f a) :=
        hqeq.symm.trans (ConcreteCategory.congr_hom w a).symm
      rw [hinl hx]
      exact (ConcreteCategory.congr_hom t.condition a).symm
    · rcases hfib b₁ b₂ hqeq with rfl | ⟨a₁, a₂, rfl, rfl, hfa⟩
      · rfl
      · calc t.inr (i a₁) = t.inl (f a₁) := (ConcreteCategory.congr_hom t.condition a₁).symm
          _ = t.inl (f a₂) := congrArg (fun x ↦ t.inl x) hfa
          _ = t.inr (i a₂) := ConcreteCategory.congr_hom t.condition a₂
  let descFun : (t : PushoutCocone f i) → XNext → t.pt :=
    fun t y ↦ Sum.elim (fun x : XPrev ↦ t.inl x) (fun b : B ↦ t.inr b) (hsurj y).choose
  have hdesc_q : ∀ (t : PushoutCocone f i) (z : XPrev ⊕ B),
      descFun t (q z) = Sum.elim (fun x : XPrev ↦ t.inl x) (fun b : B ↦ t.inr b) z :=
    fun t z ↦ hcompat t _ z (hsurj (q z)).choose_spec
  let desc : (t : PushoutCocone f i) → (XNext ⟶ t.pt) := fun t ↦
    TopCat.ofHom ⟨descFun t, by
      rw [hq_quot.continuous_iff]
      have hcomp : descFun t ∘ q = Sum.elim (fun x : XPrev ↦ t.inl x) (fun b : B ↦ t.inr b) :=
        funext (hdesc_q t)
      rw [hcomp]
      exact t.inl.hom.continuous.sumElim t.inr.hom.continuous⟩
  have hcolim : IsColimit (PushoutCocone.mk inl inr w) :=
    PushoutCocone.IsColimit.mk w desc
      (fun t ↦ by ext x; exact hdesc_q t (Sum.inl x))
      (fun t ↦ by ext b; exact hdesc_q t (Sum.inr b))
      (fun t m hl hr ↦ by
        ext y
        obtain ⟨z, rfl⟩ := hsurj y
        change m (q z) = descFun t (q z)
        rw [hdesc_q t z]
        rcases z with x | b
        · exact ConcreteCategory.congr_hom hl x
        · exact ConcreteCategory.congr_hom hr b)
  exact IsPushout.of_isColimit hcolim

private def orbitCellMap {G M X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace M] [MulAction G M] [ContinuousSMul G M] [TopologicalSpace X]
    {L : Subgroup G} (c : X → M) (hc : Continuous c)
    (hstab : ∀ x, L ≤ MulAction.stabilizer G (c x)) :
    C((G ⧸ L) × X, M) where
  toFun p := Quotient.liftOn' p.1 (fun g ↦ g • c p.2) fun g₁ g₂ hrel ↦ by
    have hmem : g₁⁻¹ * g₂ ∈ L := QuotientGroup.leftRel_apply.mp hrel
    have hst : (g₁⁻¹ * g₂) • c p.2 = c p.2 := MulAction.mem_stabilizer_iff.mp (hstab p.2 hmem)
    calc g₁ • c p.2 = g₁ • ((g₁⁻¹ * g₂) • c p.2) := by rw [hst]
      _ = (g₁ * (g₁⁻¹ * g₂)) • c p.2 := (mul_smul _ _ _).symm
      _ = g₂ • c p.2 := by rw [mul_inv_cancel_left]
  continuous_toFun := by
    have hq : IsQuotientMap (Prod.map (QuotientGroup.mk : G → G ⧸ L) (id : X → X)) :=
      (QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).isQuotientMap
    rw [hq.continuous_iff]
    exact continuous_fst.smul (hc.comp continuous_snd)

private lemma orbitCellMap_mk {G M X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace M] [MulAction G M] [ContinuousSMul G M] [TopologicalSpace X]
    {L : Subgroup G} (c : X → M) (hc : Continuous c)
    (hstab : ∀ x, L ≤ MulAction.stabilizer G (c x)) (g : G) (x : X) :
    orbitCellMap c hc hstab (QuotientGroup.mk g, x) = g • c x :=
  rfl

private lemma orbitCellMap_smul {G M X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace M] [MulAction G M] [ContinuousSMul G M]
    [TopologicalSpace X] {L : Subgroup G} (c : X → M) (hc : Continuous c)
    (hstab : ∀ x, L ≤ MulAction.stabilizer G (c x)) (g : G) (p : (G ⧸ L) × X) :
    orbitCellMap c hc hstab (@SMul.smul G ((G ⧸ L) × X)
      (EquivariantCW.prodLeftMulAction G (G ⧸ L) X).toSMul g p) =
      g • orbitCellMap c hc hstab p := by
  rcases p with ⟨q, x⟩
  induction q using Quotient.ind with
  | _ g' =>
    change orbitCellMap c hc hstab (QuotientGroup.mk (g * g'), x) =
      g • orbitCellMap c hc hstab (QuotientGroup.mk g', x)
    rw [orbitCellMap_mk, orbitCellMap_mk, mul_smul]

/-! ### 6. Skeleton Subspaces and Inductive Construction -/

private def skelSet {G : Type u} [Group G] {M : Type u} [TopologicalSpace M] [MulAction G M]
    {m : ℕ} {K : AbstractSimplicialComplex (Fin m)}
    (Φ' : (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex).Realization ≃ₜ MulAction.orbitRel.Quotient G M)
    (k : ℕ) : Set M :=
  {y : M | (Φ'.symm (Quotient.mk (MulAction.orbitRel G M) y)).val.support.card ≤ k + 1}

private lemma isClosed_skelSet {G : Type u} [Group G] {M : Type u} [TopologicalSpace M]
    [MulAction G M] {m : ℕ} {K : AbstractSimplicialComplex (Fin m)}
    (Φ' : (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex).Realization ≃ₜ MulAction.orbitRel.Quotient G M)
    (k : ℕ) : IsClosed (skelSet Φ' k) := by
  let K' :=
    TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K.toPreAbstractSimplicialComplex
  exact (AbstractSimplicialComplex.isClosed_setOf_card_support_le K' k).preimage
    (Φ'.symm.continuous.comp continuous_quotient_mk')

private lemma smul_mem_skelSet {G : Type u} [Group G] {M : Type u} [TopologicalSpace M]
    [MulAction G M] {m : ℕ} {K : AbstractSimplicialComplex (Fin m)}
    (Φ' : (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex).Realization ≃ₜ MulAction.orbitRel.Quotient G M)
    (k : ℕ) (g : G) {y : M} (hy : y ∈ skelSet Φ' k) : g • y ∈ skelSet Φ' k := by
  have hq : Quotient.mk (MulAction.orbitRel G M) (g • y) =
      Quotient.mk (MulAction.orbitRel G M) y := Quotient.sound ⟨g, rfl⟩
  simpa [skelSet, hq] using hy

@[instance_reducible]
private def skelMulAction {G : Type u} [Group G] {M : Type u} [TopologicalSpace M] [MulAction G M]
    {m : ℕ} {K : AbstractSimplicialComplex (Fin m)}
    (Φ' : (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex).Realization ≃ₜ MulAction.orbitRel.Quotient G M)
    (k : ℕ) : MulAction G ↥(skelSet Φ' k) where
  smul g y := ⟨g • y.val, smul_mem_skelSet Φ' k g y.property⟩
  one_smul y := Subtype.ext (one_smul G y.val)
  mul_smul g₁ g₂ y := Subtype.ext (mul_smul g₁ g₂ y.val)

private lemma isTopologicalGroup_of_lieGroup {G : Type u} [Group G] [TopologicalSpace G]
    {dG : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin dG)) G] [LieGroup (𝓡 dG) ∞ G] :
    IsTopologicalGroup G := by
  have : ContinuousMul G := ⟨(ContMDiffMul.contMDiff_mul (I := 𝓡 dG) (n := ∞)).continuous⟩
  have : ContinuousInv G := ⟨(LieGroup.contMDiff_inv (I := 𝓡 dG) (n := ∞)).continuous⟩
  exact ⟨⟩

private lemma exists_zero_skeleton
    {G : Type u} [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G]
    {dG dM : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin dG)) G] [LieGroup (𝓡 dG) ∞ G]
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin dM)) M] [IsManifold (𝓡 dM) ∞ M]
    [MulAction G M] [ContMDiffSMul (𝓡 dG) (𝓡 dM) ∞ G M]
    {m : ℕ} (K : AbstractSimplicialComplex (Fin m))
    (Φ : K.Realization ≃ₜ MulAction.orbitRel.Quotient G M)
    {r : ℕ} (K_rep : Fin r → Subgroup G)
    (hK_closed : ∀ j : Fin r, IsClosed (K_rep j : Set G))
    (hK_cov : ∀ x : M, ∃ j : Fin r, Subgroup.IsConjugate (MulAction.stabilizer G x) (K_rep j))
    (P : Fin r → PreAbstractSimplicialComplex (Fin m))
    (hP_le : ∀ j : Fin r, P j ≤ K.toPreAbstractSimplicialComplex)
    (hP_iff : ∀ (j : Fin r) (x : K.Realization),
      (∃ y : M, Quotient.mk (MulAction.orbitRel G M) y = Φ x ∧
        Subgroup.IsSubconjugate (K_rep j) (MulAction.stabilizer G y)) ↔
        x.val.support ∈ P j) :
    let Φ' := K.barycentricSubdivisionRealizationHomeomorph.trans Φ
    let _ : MulAction G ↥(skelSet Φ' 0) := skelMulAction Φ' 0
    Nonempty (EquivariantFiniteCWSkeleton G 0 ↥(skelSet Φ' 0)) := by
  classical
  let K' :=
    TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K.toPreAbstractSimplicialComplex
  let Φ' := K.barycentricSubdivisionRealizationHomeomorph.trans Φ
  let _ : MulAction G ↥(skelSet Φ' 0) := skelMulAction Φ' 0
  have : IsTopologicalGroup G := isTopologicalGroup_of_lieGroup (dG := dG)
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := 𝓡 dG) (I' := 𝓡 dM) ∞
  let J₀ : Type u :=
    ULift.{u} {Δ : Finset (TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex) //
      Δ ∈ K' ∧ Δ.card = 1}
  have : Finite J₀ := inferInstance
  have hlift : ∀ j : J₀, ∃ (y : M) (L : Subgroup G),
      IsClosed (L : Set G) ∧
      Quotient.mk (MulAction.orbitRel G M) y =
        Φ' (simplexToRealization j.down.property.1 j.down.property.2 (StdSimplex.single 0)) ∧
      MulAction.stabilizer G y = L := fun j ↦ by
    obtain ⟨s, L, _, hL_closed, hs_lift, _, hs_stab⟩ :=
      exists_chain_simplex_lift (dG := dG) (dM := dM) K Φ K_rep hK_closed hK_cov P hP_le hP_iff
        j.down.property.1 j.down.property.2
    refine ⟨s (StdSimplex.single 0), L, hL_closed, hs_lift _, hs_stab _ fun i ↦ ?_⟩
    rw [Fin.eq_zero i]
    simp [StdSimplex.weights_single]
  let y₀ : J₀ → M := fun j ↦ (hlift j).choose
  let L₀ : J₀ → Subgroup G := fun j ↦ (hlift j).choose_spec.choose
  have hL₀_closed : ∀ j : J₀, IsClosed (L₀ j : Set G) :=
    fun j ↦ (hlift j).choose_spec.choose_spec.1
  have hy₀_lift : ∀ j : J₀, Quotient.mk (MulAction.orbitRel G M) (y₀ j) =
      Φ' (simplexToRealization j.down.property.1 j.down.property.2 (StdSimplex.single 0)) :=
    fun j ↦ (hlift j).choose_spec.choose_spec.2.1
  have hy₀_stab : ∀ j : J₀, MulAction.stabilizer G (y₀ j) = L₀ j :=
    fun j ↦ (hlift j).choose_spec.choose_spec.2.2
  have hx₀_supp : ∀ j : J₀,
      (simplexToRealization j.down.property.1 j.down.property.2
        (StdSimplex.single 0)).val.support = j.down.val := by
    intro j
    rw [support_simplexToRealization j.down.property.1 j.down.property.2]
    refine Eq.trans ?_ (chainOrderEmb_image_univ j.down.property.1 j.down.property.2)
    congr 1
    ext i
    simp [Fin.eq_zero i, StdSimplex.weights_single]
  have hy₀_mem : ∀ j : J₀, y₀ j ∈ skelSet Φ' 0 := fun j ↦ by
    change (Φ'.symm (Quotient.mk (MulAction.orbitRel G M) (y₀ j))).val.support.card ≤ 1
    rw [hy₀_lift j, Φ'.symm_apply_apply, hx₀_supp j, j.down.property.2]
  let f₀ : (Σ j : J₀, G ⧸ L₀ j) → ↥(skelSet Φ' 0) := fun ⟨j, q⟩ ↦
    ⟨Quotient.liftOn' q (fun g ↦ g • y₀ j) fun g₁ g₂ hrel ↦ by
      have hmem : g₁⁻¹ * g₂ ∈ L₀ j := QuotientGroup.leftRel_apply.mp hrel
      have hst : (g₁⁻¹ * g₂) • y₀ j = y₀ j :=
        MulAction.mem_stabilizer_iff.mp ((hy₀_stab j).symm ▸ hmem)
      calc g₁ • y₀ j = g₁ • ((g₁⁻¹ * g₂) • y₀ j) := by rw [hst]
        _ = (g₁ * (g₁⁻¹ * g₂)) • y₀ j := (mul_smul _ _ _).symm
        _ = g₂ • y₀ j := by rw [mul_inv_cancel_left],
      by
        induction q using Quotient.ind with
        | _ g => exact smul_mem_skelSet Φ' 0 g (hy₀_mem j)⟩
  have hf₀_cont : Continuous f₀ := by
    refine Continuous.subtype_mk (continuous_sigma_iff.mpr fun j ↦ ?_) _
    rw [(QuotientGroup.isOpenQuotientMap_mk (N := L₀ j)).isQuotientMap.continuous_iff]
    change Continuous fun g : G ↦ g • y₀ j
    exact continuous_id.smul continuous_const
  have hf₀_inj : Function.Injective f₀ := by
    rintro ⟨j₁, q₁⟩ ⟨j₂, q₂⟩ heq
    induction q₁ using Quotient.ind with
    | _ g₁ =>
      induction q₂ using Quotient.ind with
      | _ g₂ =>
        have hval : g₁ • y₀ j₁ = g₂ • y₀ j₂ := congrArg Subtype.val heq
        have hq : Quotient.mk (MulAction.orbitRel G M) (y₀ j₁) =
            Quotient.mk (MulAction.orbitRel G M) (y₀ j₂) := by
          calc Quotient.mk (MulAction.orbitRel G M) (y₀ j₁)
              = Quotient.mk (MulAction.orbitRel G M) (g₁ • y₀ j₁) :=
                (Quotient.sound (s := MulAction.orbitRel G M) ⟨g₁, rfl⟩).symm
            _ = Quotient.mk (MulAction.orbitRel G M) (g₂ • y₀ j₂) := congrArg _ hval
            _ = Quotient.mk (MulAction.orbitRel G M) (y₀ j₂) :=
                Quotient.sound (s := MulAction.orbitRel G M) ⟨g₂, rfl⟩
        rw [hy₀_lift j₁, hy₀_lift j₂] at hq
        have hx_eq := Φ'.injective hq
        have hΔ_eq : j₁.down.val = j₂.down.val := by
          rw [← hx₀_supp j₁, ← hx₀_supp j₂, hx_eq]
        have hj_eq : j₁ = j₂ := ULift.ext (Subtype.ext hΔ_eq)
        subst hj_eq
        refine Sigma.ext rfl (heq_of_eq ?_)
        change (QuotientGroup.mk g₁ : G ⧸ L₀ j₁) = QuotientGroup.mk g₂
        rw [QuotientGroup.eq, ← hy₀_stab j₁, MulAction.mem_stabilizer_iff, mul_smul, ← hval,
          inv_smul_smul]
  have hf₀_surj : Surjective f₀ := by
    rintro ⟨y, hy⟩
    let x := Φ'.symm (Quotient.mk (MulAction.orbitRel G M) y)
    have hx_ne : x.val.support.Nonempty := (K'.isRelLowerSet_faces (K'.support_mem x)).1
    have hx_card : x.val.support.card = 1 :=
      le_antisymm hy hx_ne.card_pos
    let j : J₀ := ULift.up ⟨x.val.support, K'.support_mem x, hx_card⟩
    have hx_eq :
        x = simplexToRealization j.down.property.1 j.down.property.2 (StdSimplex.single 0) := by
      have hsub1 : x.val.support ⊆ j.down.val := subset_rfl
      let e := faceSubspaceHomeomorphStdSimplex j.down.property.1 j.down.property.2
      have he_eq : e ⟨x, hsub1⟩ = StdSimplex.single 0 := by
        refine StdSimplex.ext (Finsupp.ext fun i ↦ ?_)
        rw [Fin.eq_zero i]
        have hsum := (e ⟨x, hsub1⟩).total_of_fintype
        simp [StdSimplex.weights_single] at hsum ⊢
      have := congrArg (fun z ↦ (e.symm z).val) he_eq
      simpa [simplexToRealization] using this
    have hq : Quotient.mk (MulAction.orbitRel G M) y =
        Quotient.mk (MulAction.orbitRel G M) (y₀ j) := by
      rw [hy₀_lift j, ← hx_eq, Φ'.apply_symm_apply]
    obtain ⟨g, hg⟩ := Quotient.exact hq
    refine ⟨⟨j, QuotientGroup.mk g⟩, Subtype.ext ?_⟩
    exact hg
  have : ∀ j : J₀, CompactSpace (G ⧸ L₀ j) := fun _ ↦ Quotient.compactSpace
  have : CompactSpace (Σ j : J₀, G ⧸ L₀ j) := inferInstance
  let e_inv : (Σ j : J₀, G ⧸ L₀ j) ≃ₜ ↥(skelSet Φ' 0) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f₀ ⟨hf₀_inj, hf₀_surj⟩) hf₀_cont
  have he_inv : ∀ p, e_inv p = f₀ p := fun _ ↦ rfl
  have hf₀_smul : ∀ (g : G) (p : Σ j : J₀, G ⧸ L₀ j),
      f₀ (@SMul.smul G (Σ j : J₀, G ⧸ L₀ j)
        (EquivariantCW.sigmaMulAction (fun j ↦ G ⧸ L₀ j)).toSMul g p) = g • f₀ p := by
    rintro g ⟨j, q⟩
    induction q using Quotient.ind with
    | _ g' =>
      refine Subtype.ext ?_
      change (g * g') • y₀ j = g • (g' • y₀ j)
      exact mul_smul g g' (y₀ j)
  have : ∀ j : J₀, IsClosed (L₀ j : Set G) := hL₀_closed
  refine ⟨EquivariantFiniteCWSkeleton.zero J₀ L₀ ↥(skelSet Φ' 0) e_inv.symm fun g y ↦ ?_⟩
  apply e_inv.injective
  rw [e_inv.apply_symm_apply, he_inv, hf₀_smul, ← he_inv, e_inv.apply_symm_apply]

private lemma exists_succ_skeleton
    {G : Type u} [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G]
    {dG dM : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin dG)) G] [LieGroup (𝓡 dG) ∞ G]
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin dM)) M] [IsManifold (𝓡 dM) ∞ M]
    [MulAction G M] [ContMDiffSMul (𝓡 dG) (𝓡 dM) ∞ G M]
    {m : ℕ} (K : AbstractSimplicialComplex (Fin m))
    (Φ : K.Realization ≃ₜ MulAction.orbitRel.Quotient G M)
    {r : ℕ} (K_rep : Fin r → Subgroup G)
    (hK_closed : ∀ j : Fin r, IsClosed (K_rep j : Set G))
    (hK_cov : ∀ x : M, ∃ j : Fin r, Subgroup.IsConjugate (MulAction.stabilizer G x) (K_rep j))
    (P : Fin r → PreAbstractSimplicialComplex (Fin m))
    (hP_le : ∀ j : Fin r, P j ≤ K.toPreAbstractSimplicialComplex)
    (hP_iff : ∀ (j : Fin r) (x : K.Realization),
      (∃ y : M, Quotient.mk (MulAction.orbitRel G M) y = Φ x ∧
        Subgroup.IsSubconjugate (K_rep j) (MulAction.stabilizer G y)) ↔
        x.val.support ∈ P j)
    (k : ℕ)
    (prev :
      let Φ' := K.barycentricSubdivisionRealizationHomeomorph.trans Φ
      let _ : MulAction G ↥(skelSet Φ' k) := skelMulAction Φ' k
      EquivariantFiniteCWSkeleton G k ↥(skelSet Φ' k)) :
    let Φ' := K.barycentricSubdivisionRealizationHomeomorph.trans Φ
    let _ : MulAction G ↥(skelSet Φ' (k + 1)) := skelMulAction Φ' (k + 1)
    Nonempty (EquivariantFiniteCWSkeleton G (k + 1) ↥(skelSet Φ' (k + 1))) := by
  classical
  let K' :=
    TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K.toPreAbstractSimplicialComplex
  let Φ' := K.barycentricSubdivisionRealizationHomeomorph.trans Φ
  let _ : MulAction G ↥(skelSet Φ' k) := skelMulAction Φ' k
  let _ : MulAction G ↥(skelSet Φ' (k + 1)) := skelMulAction Φ' (k + 1)
  have : IsTopologicalGroup G := isTopologicalGroup_of_lieGroup (dG := dG)
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := 𝓡 dG) (I' := 𝓡 dM) ∞
  let J : Type u :=
    ULift.{u} {Δ : Finset (TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex) //
      Δ ∈ K' ∧ Δ.card = k + 2}
  have : Finite J := inferInstance
  let η : EquivariantCW.StdClosedBall k ≃ₜ StdSimplex ℝ (Fin (k + 2)) :=
    stdClosedBallHomeomorphStdSimplex k
  have hlift : ∀ j : J, ∃ (s : StdSimplex ℝ (Fin (k + 2)) → M) (L : Subgroup G),
      Continuous s ∧
      IsClosed (L : Set G) ∧
      (∀ t, Quotient.mk (MulAction.orbitRel G M) (s t) =
        Φ' (simplexToRealization j.down.property.1 j.down.property.2 t)) ∧
      (∀ t, L ≤ MulAction.stabilizer G (s t)) ∧
      (∀ t, (∀ i : Fin (k + 2), t.weights i ≠ 0) → MulAction.stabilizer G (s t) = L) :=
    fun j ↦ exists_chain_simplex_lift (dG := dG) (dM := dM) K Φ K_rep hK_closed hK_cov P hP_le
      hP_iff j.down.property.1 j.down.property.2
  let s_cell : ∀ j : J, StdSimplex ℝ (Fin (k + 2)) → M := fun j ↦ (hlift j).choose
  let L : J → Subgroup G := fun j ↦ (hlift j).choose_spec.choose
  have hs_cont : ∀ j : J, Continuous (s_cell j) :=
    fun j ↦ (hlift j).choose_spec.choose_spec.1
  have hL_closed : ∀ j : J, IsClosed (L j : Set G) :=
    fun j ↦ (hlift j).choose_spec.choose_spec.2.1
  have hs_lift : ∀ (j : J) (t : StdSimplex ℝ (Fin (k + 2))),
      Quotient.mk (MulAction.orbitRel G M) (s_cell j t) =
        Φ' (simplexToRealization j.down.property.1 j.down.property.2 t) :=
    fun j ↦ (hlift j).choose_spec.choose_spec.2.2.1
  have hs_le : ∀ (j : J) (t : StdSimplex ℝ (Fin (k + 2))),
      L j ≤ MulAction.stabilizer G (s_cell j t) :=
    fun j ↦ (hlift j).choose_spec.choose_spec.2.2.2.1
  have hs_int : ∀ (j : J) (t : StdSimplex ℝ (Fin (k + 2))),
      (∀ i : Fin (k + 2), t.weights i ≠ 0) → MulAction.stabilizer G (s_cell j t) = L j :=
    fun j ↦ (hlift j).choose_spec.choose_spec.2.2.2.2
  let c : J → ULift.{u} (EquivariantCW.StdClosedBall k) → M :=
    fun j u ↦ s_cell j (η u.down)
  have hc_cont : ∀ j : J, Continuous (c j) :=
    fun j ↦ (hs_cont j).comp (η.continuous.comp Homeomorph.ulift.continuous)
  have hc_le : ∀ (j : J) (u : ULift.{u} (EquivariantCW.StdClosedBall k)),
      L j ≤ MulAction.stabilizer G (c j u) :=
    fun j u ↦ hs_le j (η u.down)
  have hc_mem_next : ∀ (j : J) (u : ULift.{u} (EquivariantCW.StdClosedBall k)),
      c j u ∈ skelSet Φ' (k + 1) := fun j u ↦ by
    change (Φ'.symm (Quotient.mk (MulAction.orbitRel G M) (s_cell j (η u.down)))).val.support.card
      ≤ k + 2
    rw [hs_lift j (η u.down), Φ'.symm_apply_apply]
    calc (simplexToRealization j.down.property.1 j.down.property.2 (η u.down)).val.support.card
        ≤ j.down.val.card := Finset.card_le_card
          ((faceSubspaceHomeomorphStdSimplex j.down.property.1 j.down.property.2).symm
            (η u.down)).property
      _ = k + 2 := j.down.property.2
  have hsupp_eq_iff : ∀ (j : J) (u : EquivariantCW.StdClosedBall k),
      (simplexToRealization j.down.property.1 j.down.property.2 (η u)).val.support = j.down.val ↔
        ‖(u : EuclideanSpace ℝ (Fin (k + 1)))‖ ≠ 1 := fun j u ↦ by
    rw [support_simplexToRealization j.down.property.1 j.down.property.2]
    have himg :
        Finset.image (chainOrderEmb j.down.property.1 j.down.property.2) Finset.univ = j.down.val :=
      chainOrderEmb_image_univ j.down.property.1 j.down.property.2
    have h1 :
        Finset.image (chainOrderEmb j.down.property.1 j.down.property.2) (η u).weights.support =
          j.down.val ↔ (η u).weights.support = Finset.univ := by
      constructor
      · intro h
        ext i
        simp only [Finset.mem_univ, iff_true]
        have hi : chainOrderEmb j.down.property.1 j.down.property.2 i ∈
            Finset.image (chainOrderEmb j.down.property.1 j.down.property.2)
              (η u).weights.support :=
          h.symm ▸ chainOrderEmb_mem j.down.property.1 j.down.property.2 i
        rcases Finset.mem_image.mp hi with ⟨i', hi', heq⟩
        rwa [← (chainOrderEmb j.down.property.1 j.down.property.2).injective heq]
      · intro h; rw [h, himg]
    rw [h1, ← not_iff_not, not_not, stdClosedBallHomeomorphStdSimplex_mem_boundary_iff k u]
    constructor
    · intro hne
      by_contra hall
      push Not at hall
      apply hne
      ext i
      simp only [Finset.mem_univ, iff_true, Finsupp.mem_support_iff]
      exact hall i
    · rintro ⟨i, hi⟩ heq
      have hmem : i ∈ (η u).weights.support := heq.symm ▸ Finset.mem_univ i
      exact (Finsupp.mem_support_iff.mp hmem) hi
  have hc_mem_prev_iff : ∀ (j : J) (u : EquivariantCW.StdClosedBall k),
      c j (ULift.up u) ∈ skelSet Φ' k ↔ ‖(u : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 := fun j u ↦ by
    change (Φ'.symm (Quotient.mk (MulAction.orbitRel G M) (s_cell j (η u)))).val.support.card ≤
      k + 1 ↔ ‖(u : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1
    rw [hs_lift j (η u), Φ'.symm_apply_apply]
    have hsub :
        (simplexToRealization j.down.property.1 j.down.property.2 (η u)).val.support ⊆
          j.down.val :=
      ((faceSubspaceHomeomorphStdSimplex j.down.property.1 j.down.property.2).symm (η u)).property
    constructor
    · intro hle
      by_contra hne
      have heq := (hsupp_eq_iff j u).mpr hne
      rw [heq, j.down.property.2] at hle
      omega
    · intro h1
      have hssub :
          (simplexToRealization j.down.property.1 j.down.property.2 (η u)).val.support ⊂
            j.down.val :=
        ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ (hsupp_eq_iff j u).mp heq h1⟩
      have hlt :
          (simplexToRealization j.down.property.1 j.down.property.2 (η u)).val.support.card <
            k + 2 :=
        lt_of_lt_of_eq (Finset.card_lt_card hssub) j.down.property.2
      omega
  let inlMap : EquivariantMap G ↥(skelSet Φ' k) ↥(skelSet Φ' (k + 1)) :=
    ⟨⟨fun y ↦ ⟨y.val, le_trans y.property (Nat.le_succ _)⟩,
      continuous_subtypeVal.subtype_mk _⟩, fun _ _ ↦ rfl⟩
  let actBallProd : ∀ j : J,
      MulAction G ((G ⧸ L j) × ULift.{u} (EquivariantCW.StdClosedBall k)) :=
    fun j ↦ EquivariantCW.prodLeftMulAction G (G ⧸ L j) _
  let actSphProd : ∀ j : J,
      MulAction G ((G ⧸ L j) × ULift.{u} (EquivariantCW.StdSphere k)) :=
    fun j ↦ EquivariantCW.prodLeftMulAction G (G ⧸ L j) _
  let inrFun : (Σ j : J, (G ⧸ L j) × ULift.{u} (EquivariantCW.StdClosedBall k)) →
      ↥(skelSet Φ' (k + 1)) :=
    fun ⟨j, p⟩ ↦ ⟨orbitCellMap (c j) (hc_cont j) (hc_le j) p, by
      rcases p with ⟨q, u⟩
      induction q using Quotient.ind with
      | _ g =>
        rw [orbitCellMap_mk]
        exact smul_mem_skelSet Φ' (k + 1) g (hc_mem_next j u)⟩
  let inrMap : @EquivariantMap G
      (Σ j : J, (G ⧸ L j) × ULift.{u} (EquivariantCW.StdClosedBall k))
      ↥(skelSet Φ' (k + 1)) _ _
      (@EquivariantCW.sigmaMulAction G _ J _ actBallProd).toSMul _ :=
    ⟨⟨inrFun, Continuous.subtype_mk (continuous_sigma_iff.mpr fun j ↦
        (orbitCellMap (c j) (hc_cont j) (hc_le j)).continuous) _⟩,
      by
        rintro g ⟨j, p⟩
        refine Subtype.ext ?_
        exact orbitCellMap_smul (c j) (hc_cont j) (hc_le j) g p⟩
  let attachFun : (Σ j : J, (G ⧸ L j) × ULift.{u} (EquivariantCW.StdSphere k)) →
      ↥(skelSet Φ' k) :=
    fun ⟨j, q, u⟩ ↦ ⟨orbitCellMap (c j) (hc_cont j) (hc_le j)
        (q, EquivariantCW.uliftSphereToBall.{u} k u), by
      induction q using Quotient.ind with
      | _ g =>
        rw [orbitCellMap_mk]
        refine smul_mem_skelSet Φ' k g ((hc_mem_prev_iff j _).mpr ?_)
        exact mem_sphere_zero_iff_norm.mp u.down.property⟩
  let attachMap : @EquivariantMap G
      (Σ j : J, (G ⧸ L j) × ULift.{u} (EquivariantCW.StdSphere k))
      ↥(skelSet Φ' k) _ _
      (@EquivariantCW.sigmaMulAction G _ J _ actSphProd).toSMul _ :=
    ⟨⟨attachFun, Continuous.subtype_mk (continuous_sigma_iff.mpr fun j ↦
        (orbitCellMap (c j) (hc_cont j) (hc_le j)).continuous.comp
          (continuous_id.prodMap (EquivariantCW.uliftSphereToBall.{u} k).continuous)) _⟩,
      by
        rintro g ⟨j, q, u⟩
        refine Subtype.ext ?_
        exact orbitCellMap_smul (c j) (hc_cont j) (hc_le j) g
          (q, EquivariantCW.uliftSphereToBall.{u} k u)⟩
  have : CompactSpace ↥(skelSet Φ' k) :=
    isCompact_iff_compactSpace.mp (isClosed_skelSet Φ' k).isCompact
  have : ∀ j : J, CompactSpace (G ⧸ L j) := fun _ ↦ Quotient.compactSpace
  have : CompactSpace (EquivariantCW.StdClosedBall k) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace (ULift.{u} (EquivariantCW.StdClosedBall k)) :=
    Homeomorph.ulift.symm.surjective.compactSpace Homeomorph.ulift.symm.continuous
  have : CompactSpace (Σ j : J, (G ⧸ L j) × ULift.{u} (EquivariantCW.StdClosedBall k)) :=
    inferInstance
  have hw :
      TopCat.ofHom (EquivariantCW.toCont attachMap) ≫ TopCat.ofHom (EquivariantCW.toCont inlMap) =
      TopCat.ofHom (EquivariantCW.cellBoundaryMap G L k) ≫
        TopCat.ofHom (EquivariantCW.toCont inrMap) := by
    ext ⟨j, q, u⟩
    rfl
  have hsurj : Surjective (Sum.elim (fun y ↦ inlMap y) (fun p ↦ inrMap p)) := by
    rintro ⟨y, hy⟩
    by_cases hyk : y ∈ skelSet Φ' k
    · exact ⟨Sum.inl ⟨y, hyk⟩, rfl⟩
    · let x := Φ'.symm (Quotient.mk (MulAction.orbitRel G M) y)
      have hx_card : x.val.support.card = k + 2 := by
        have h1 : x.val.support.card ≤ k + 2 := hy
        have h2 : ¬ x.val.support.card ≤ k + 1 := hyk
        omega
      let j : J := ULift.up ⟨x.val.support, K'.support_mem x, hx_card⟩
      let t : StdSimplex ℝ (Fin (k + 2)) :=
        faceSubspaceHomeomorphStdSimplex j.down.property.1 j.down.property.2 ⟨x, subset_rfl⟩
      have hx_eq : simplexToRealization j.down.property.1 j.down.property.2 t = x := by
        change ((faceSubspaceHomeomorphStdSimplex j.down.property.1 j.down.property.2).symm
          (faceSubspaceHomeomorphStdSimplex j.down.property.1 j.down.property.2
            ⟨x, subset_rfl⟩)).val = x
        rw [(faceSubspaceHomeomorphStdSimplex j.down.property.1 j.down.property.2).symm_apply_apply]
      let u := η.symm t
      have hq : Quotient.mk (MulAction.orbitRel G M) y =
          Quotient.mk (MulAction.orbitRel G M) (c j (ULift.up u)) := by
        change Quotient.mk (MulAction.orbitRel G M) y =
          Quotient.mk (MulAction.orbitRel G M) (s_cell j (η (η.symm t)))
        rw [η.apply_symm_apply, hs_lift j t, hx_eq, Φ'.apply_symm_apply]
      obtain ⟨g, hg⟩ := Quotient.exact hq
      refine ⟨Sum.inr ⟨j, QuotientGroup.mk g, ULift.up u⟩, Subtype.ext ?_⟩
      change orbitCellMap (c j) (hc_cont j) (hc_le j) (QuotientGroup.mk g, ULift.up u) = y
      rw [orbitCellMap_mk]
      exact hg
  have hinl : Function.Injective (fun y : ↥(skelSet Φ' k) ↦ inlMap y) :=
    fun _ _ h ↦ Subtype.ext (congrArg (fun z : ↥(skelSet Φ' (k + 1)) ↦ z.val) h)
  have hrange : ∀ p : Σ j : J, (G ⧸ L j) × ULift.{u} (EquivariantCW.StdClosedBall k),
      (∃ y : ↥(skelSet Φ' k), inlMap y = inrMap p) →
        ∃ a : Σ j : J, (G ⧸ L j) × ULift.{u} (EquivariantCW.StdSphere k),
          EquivariantCW.cellBoundaryMap G L k a = p := by
    rintro ⟨j, q, ⟨u⟩⟩ ⟨⟨y, hyk⟩, heq⟩
    induction q using Quotient.ind with
    | _ g =>
      have hval : y = g • c j (ULift.up u) := by
        have h := congrArg (fun z : ↥(skelSet Φ' (k + 1)) ↦ z.val) heq
        simpa [inlMap, inrMap, inrFun, orbitCellMap_mk] using h
      have hmem : c j (ULift.up u) ∈ skelSet Φ' k := by
        have := smul_mem_skelSet Φ' k g⁻¹ (hval ▸ hyk)
        simpa [inv_smul_smul] using this
      have hnorm : ‖(u : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 :=
        (hc_mem_prev_iff j u).mp hmem
      refine ⟨⟨j, QuotientGroup.mk g, ULift.up ⟨u.val, by simpa [Metric.mem_sphere] using hnorm⟩⟩,
        ?_⟩
      rfl
  have hfib : ∀ p₁ p₂ : Σ j : J, (G ⧸ L j) × ULift.{u} (EquivariantCW.StdClosedBall k),
      inrMap p₁ = inrMap p₂ →
        p₁ = p₂ ∨ ∃ a₁ a₂ : Σ j : J, (G ⧸ L j) × ULift.{u} (EquivariantCW.StdSphere k),
          EquivariantCW.cellBoundaryMap G L k a₁ = p₁ ∧
          EquivariantCW.cellBoundaryMap G L k a₂ = p₂ ∧
          attachMap a₁ = attachMap a₂ := by
    rintro ⟨j₁, q₁, ⟨u₁⟩⟩ ⟨j₂, q₂, ⟨u₂⟩⟩ heq
    induction q₁ using Quotient.ind with
    | _ g₁ =>
      induction q₂ using Quotient.ind with
      | _ g₂ =>
        have hval : g₁ • c j₁ (ULift.up u₁) = g₂ • c j₂ (ULift.up u₂) := by
          have h := congrArg (fun z : ↥(skelSet Φ' (k + 1)) ↦ z.val) heq
          simpa [inrMap, inrFun, orbitCellMap_mk] using h
        by_cases h1 : ‖(u₁ : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1
        · have hmem₁ : g₁ • c j₁ (ULift.up u₁) ∈ skelSet Φ' k :=
            smul_mem_skelSet Φ' k g₁ ((hc_mem_prev_iff j₁ u₁).mpr h1)
          have hmem₂ : c j₂ (ULift.up u₂) ∈ skelSet Φ' k := by
            have := smul_mem_skelSet Φ' k g₂⁻¹ (hval ▸ hmem₁)
            simpa [inv_smul_smul] using this
          have h2 : ‖(u₂ : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 :=
            (hc_mem_prev_iff j₂ u₂).mp hmem₂
          refine Or.inr ⟨⟨j₁, QuotientGroup.mk g₁,
              ULift.up ⟨u₁.val, mem_sphere_zero_iff_norm.mpr h1⟩⟩,
            ⟨j₂, QuotientGroup.mk g₂,
              ULift.up ⟨u₂.val, mem_sphere_zero_iff_norm.mpr h2⟩⟩,
            rfl, rfl, Subtype.ext ?_⟩
          exact hval
        · have h2 : ‖(u₂ : EuclideanSpace ℝ (Fin (k + 1)))‖ ≠ 1 := by
            intro h2eq
            have hmem₂ : g₂ • c j₂ (ULift.up u₂) ∈ skelSet Φ' k :=
              smul_mem_skelSet Φ' k g₂ ((hc_mem_prev_iff j₂ u₂).mpr h2eq)
            have hmem₁ : c j₁ (ULift.up u₁) ∈ skelSet Φ' k := by
              have := smul_mem_skelSet Φ' k g₁⁻¹ (hval.symm ▸ hmem₂)
              simpa [inv_smul_smul] using this
            exact h1 ((hc_mem_prev_iff j₁ u₁).mp hmem₁)
          refine Or.inl ?_
          have hq : Quotient.mk (MulAction.orbitRel G M) (c j₁ (ULift.up u₁)) =
              Quotient.mk (MulAction.orbitRel G M) (c j₂ (ULift.up u₂)) := by
            calc Quotient.mk (MulAction.orbitRel G M) (c j₁ (ULift.up u₁))
                = Quotient.mk (MulAction.orbitRel G M) (g₁ • c j₁ (ULift.up u₁)) :=
                  (Quotient.sound (s := MulAction.orbitRel G M) ⟨g₁, rfl⟩).symm
              _ = Quotient.mk (MulAction.orbitRel G M) (g₂ • c j₂ (ULift.up u₂)) :=
                  congrArg _ hval
              _ = Quotient.mk (MulAction.orbitRel G M) (c j₂ (ULift.up u₂)) :=
                  Quotient.sound (s := MulAction.orbitRel G M) ⟨g₂, rfl⟩
          change Quotient.mk (MulAction.orbitRel G M) (s_cell j₁ (η u₁)) =
            Quotient.mk (MulAction.orbitRel G M) (s_cell j₂ (η u₂)) at hq
          rw [hs_lift j₁ (η u₁), hs_lift j₂ (η u₂)] at hq
          have hx_eq := Φ'.injective hq
          have hΔ_eq : j₁.down.val = j₂.down.val := by
            rw [← (hsupp_eq_iff j₁ u₁).mpr h1, ← (hsupp_eq_iff j₂ u₂).mpr h2, hx_eq]
          have hj_eq : j₁ = j₂ := ULift.ext (Subtype.ext hΔ_eq)
          subst hj_eq
          have hu_eq : u₁ = u₂ :=
            η.injective
              (injective_simplexToRealization j₁.down.property.1 j₁.down.property.2 hx_eq)
          subst hu_eq
          refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ rfl))
          change (QuotientGroup.mk g₁ : G ⧸ L j₁) = QuotientGroup.mk g₂
          have hnz : ∀ i : Fin (k + 2), (η u₁).weights i ≠ 0 := by
            intro i hi
            exact h1 ((stdClosedBallHomeomorphStdSimplex_mem_boundary_iff k u₁).mpr ⟨i, hi⟩)
          rw [QuotientGroup.eq, ← hs_int j₁ (η u₁) hnz, MulAction.mem_stabilizer_iff, mul_smul]
          change g₁⁻¹ • (g₂ • c j₁ (ULift.up u₁)) = c j₁ (ULift.up u₁)
          rw [← hval, inv_smul_smul]
  have hpo := isPushout_of_compact_t2_sumElim
    (TopCat.ofHom (EquivariantCW.toCont attachMap))
    (TopCat.ofHom (EquivariantCW.cellBoundaryMap G L k))
    (TopCat.ofHom (EquivariantCW.toCont inlMap))
    (TopCat.ofHom (EquivariantCW.toCont inrMap))
    hw hsurj hinl hrange hfib
  have : ∀ j : J, IsClosed (L j : Set G) := hL_closed
  exact ⟨EquivariantFiniteCWSkeleton.succ prev J L ↥(skelSet Φ' (k + 1))
    attachMap inlMap inrMap hpo⟩

/-! ### 7. Main Assembly Theorem -/

/-- **Equivariant finite CW skeleton from an orbit-stratified triangulation.** Let `G` be a compact
Hausdorff finite-dimensional smooth real Lie group acting smoothly on a compact Hausdorff
boundaryless finite-dimensional smooth manifold `M`. If `M / G` admits a finite triangulation
`Φ : |K| ≃ₜ M / G` whose closed orbit-type strata `(M / G)_{(≥ K_j)}` pull back to subcomplexes
`P_j ≤ K` for finitely many closed representative subgroups `K_1, …, K_r`, then `M` admits a finite
`G`-CW skeleton of some finite dimension `d`. -/
theorem exists_equivariantFiniteCWSkeleton_of_orbit_triangulation
    {G : Type u} [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G]
    {dG dM : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin dG)) G] [LieGroup (𝓡 dG) ∞ G]
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin dM)) M] [IsManifold (𝓡 dM) ∞ M]
    [MulAction G M] [ContMDiffSMul (𝓡 dG) (𝓡 dM) ∞ G M]
    {m : ℕ} (K : AbstractSimplicialComplex (Fin m))
    (Φ : K.Realization ≃ₜ MulAction.orbitRel.Quotient G M)
    {r : ℕ} (K_rep : Fin r → Subgroup G)
    (hK_closed : ∀ j : Fin r, IsClosed (K_rep j : Set G))
    (hK_cov : ∀ x : M, ∃ j : Fin r, Subgroup.IsConjugate (MulAction.stabilizer G x) (K_rep j))
    (P : Fin r → PreAbstractSimplicialComplex (Fin m))
    (hP_le : ∀ j : Fin r, P j ≤ K.toPreAbstractSimplicialComplex)
    (hP_iff : ∀ (j : Fin r) (x : K.Realization),
      (∃ y : M, Quotient.mk (MulAction.orbitRel G M) y = Φ x ∧
        Subgroup.IsSubconjugate (K_rep j) (MulAction.stabilizer G y)) ↔
        x.val.support ∈ P j) :
    ∃ d : ℕ, Nonempty (EquivariantFiniteCWSkeleton G d M) := by
  let K' :=
    TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K.toPreAbstractSimplicialComplex
  let Φ' := K.barycentricSubdivisionRealizationHomeomorph.trans Φ
  have hskel : ∀ k : ℕ,
      let _ : MulAction G ↥(skelSet Φ' k) := skelMulAction Φ' k
      Nonempty (EquivariantFiniteCWSkeleton G k ↥(skelSet Φ' k)) := by
    intro k
    induction k with
    | zero =>
      exact exists_zero_skeleton (dG := dG) (dM := dM) K Φ K_rep hK_closed hK_cov P hP_le hP_iff
    | succ k ih =>
      obtain ⟨prev⟩ := ih
      exact exists_succ_skeleton (dG := dG) (dM := dM) K Φ K_rep hK_closed hK_cov P hP_le hP_iff
        k prev
  obtain ⟨sk_m⟩ := hskel m
  have hall : ∀ y : M, y ∈ skelSet Φ' m := fun y ↦ by
    change (Φ'.symm (Quotient.mk (MulAction.orbitRel G M) y)).val.support.card ≤ m + 1
    have hle_m : (Φ'.symm (Quotient.mk (MulAction.orbitRel G M) y)).val.support.card ≤ m :=
      TauCeti.PreAbstractSimplicialComplex.card_le_of_mem_barycentricSubdivision
        (fun σ _ ↦ by simpa [Fintype.card_fin] using Finset.card_le_univ σ)
        (K'.support_mem _)
    exact Nat.le_succ_of_le hle_m
  let _ : MulAction G ↥(skelSet Φ' m) := skelMulAction Φ' m
  let e_top : ↥(skelSet Φ' m) ≃ₜ M :=
    { toFun := Subtype.val
      invFun := fun y ↦ ⟨y, hall y⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtypeVal
      continuous_invFun := continuous_id.subtype_mk hall }
  exact ⟨m, ⟨sk_m.equivariantHomeomorph e_top fun _ _ ↦ rfl⟩⟩

end PaperLib.Topology
