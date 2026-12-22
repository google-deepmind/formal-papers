module

public import PaperLib.AlgebraicTopology.DiscreteMorse.Basic
public import PaperLib.AlgebraicTopology.DiscreteMorse.SphereWedge
public import PaperLib.AlgebraicTopology.SimplicialComplex.SphericalNeighborhood.Basic
public import Mathlib.Topology.CWComplex.Classical.Finite
public import Mathlib.Topology.Homotopy.Equiv

import PaperLib.AlgebraicTopology.DiscreteMorse.Filtration
import Mathlib.Data.Fintype.Card
import TauCeti.AlgebraicTopology.Disk
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Deformation
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Ball
import TauCeti.Topology.Category.TopCat.Pushout
import TauCeti.Topology.CWComplex.Classical.AdjunctionModel
import TauCeti.Topology.CWComplex.Classical.Disk
import TauCeti.Topology.CWComplex.Classical.Pushout
import TauCeti.Topology.Homotopy.DeformationRetract
import TauCeti.Topology.WedgeSum

/-!
# Fundamental Theorem of Discrete Morse Theory and Sphere-Wedge Corollary

Establishes the topological fundamental theorem of discrete Morse theory and its sphere-wedge
corollary for finite abstract simplicial precomplexes `K : PreAbstractSimplicialComplex ι` and
finite abstract simplicial complexes `A : AbstractSimplicialComplex ι`, strictly under standard Lean
axioms.

Given a gradient discrete vector field `V` on a finite precomplex `K`, induction along the
discrete Morse filtration `⊥ = F_0 ≤ F_1 ≤ ⋯ ≤ F_m = K` (`DiscreteVectorField.exists_filtration`)
produces a finite Hausdorff CW complex `W` homotopy equivalent to `K.Realization` whose `p`-cells
correspond bijectively to the critical `p`-simplices of `V` for every `p : ℕ`.
- Each collapse step `DiscreteMorseStep.collapse` corresponds to an elementary simplicial collapse
  `Knext ↘ Kprev`, which induces a strong deformation retraction (`ElementaryCollapsesTo`) and hence
  a homotopy equivalence `Kprev.Realization ≃ₕ Knext.Realization` preserving critical simplices.
- Each critical extension step `DiscreteMorseStep.critical` attaches a closed
  `(σ.card - 1)`-simplex to `Kprev.Realization` along its boundary sphere (by
  `CategoryTheory.IsPushout.of_isClosedEmbedding`), so cellular approximation
  (`ContinuousMap.HomotopyEquiv.exists_homotopyEquiv_sigmaDiskAdjunction`) extends the CW model by
  a single `(σ.card - 1)`-cell.

Combining this CW model with the CW-to-sphere-bouquet identification
(`Topology.CWComplex.subspaceHomeomorphSphereWedge` and `homeomorphSphereWedgeZero`), whenever the
critical simplices of `V` consist of one `0`-simplex and `k` simplices of dimension `d`,
`K.Realization` is homotopy equivalent to `TopCat.sphereBouquet k d`.

## Main declarations

- `PreAbstractSimplicialComplex.DiscreteVectorField.exists_cwComplex_homotopyEquiv`:
  **Fundamental theorem of discrete Morse theory** for finite simplicial precomplexes.
- `PreAbstractSimplicialComplex.DiscreteVectorField.exists_cwComplex_homotopyEquiv_abstract`:
  **Fundamental theorem of discrete Morse theory** for finite abstract simplicial complexes.
- `PreAbstractSimplicialComplex.DiscreteVectorField.exists_homotopyEquiv_sphereBouquet`:
  **Sphere-wedge corollary** for finite simplicial precomplexes.
- `PreAbstractSimplicialComplex.DiscreteVectorField.exists_homotopyEquiv_sphereBouquet_abstract`:
  **Sphere-wedge corollary** for finite abstract simplicial complexes.
- Concrete base-case and sharpness witnesses:
  `PreAbstractSimplicialComplex.DiscreteVectorField.triangleGradient_homotopyEquiv_sphereBouquet`,
  `PreAbstractSimplicialComplex.DiscreteVectorField.point_empty_homotopyEquiv_sphereBouquet`,
  `PreAbstractSimplicialComplex.DiscreteVectorField.triangleCyclic_no_empty_cw_model`.
-/

public section

noncomputable section

open CategoryTheory Limits Metric Set Topology Topology.RelCWComplex
open scoped ContinuousMap

namespace PreAbstractSimplicialComplex.DiscreteVectorField

universe u

/-! ### 1. Empty CW complex base case -/

section Helpers

@[instance_reducible]
private def emptyCWComplex : CWComplex (univ : Set PEmpty.{u + 1}) :=
  CWComplex.mkFinite (univ : Set PEmpty.{u + 1}) (fun _ ↦ PEmpty.{u + 1})
    (fun _ i ↦ PEmpty.elim i) (Filter.Eventually.of_forall fun _ ↦ inferInstance)
    (fun _ ↦ inferInstance) (fun _ i ↦ PEmpty.elim i) (fun _ i ↦ PEmpty.elim i)
    (fun _ i ↦ PEmpty.elim i) (by rintro ⟨_, i⟩; exact PEmpty.elim i)
    (fun _ i ↦ PEmpty.elim i) (by ext x; exact PEmpty.elim x)

private lemma finite_emptyCWComplex :
    let _ := emptyCWComplex.{u}
    RelCWComplex.Finite (univ : Set PEmpty.{u + 1}) :=
  CWComplex.finite_mkFinite (univ : Set PEmpty.{u + 1}) (fun _ ↦ PEmpty.{u + 1})
    (fun _ i ↦ PEmpty.elim i) (Filter.Eventually.of_forall fun _ ↦ inferInstance)
    (fun _ ↦ inferInstance) (fun _ i ↦ PEmpty.elim i) (fun _ i ↦ PEmpty.elim i)
    (fun _ i ↦ PEmpty.elim i) (by rintro ⟨_, i⟩; exact PEmpty.elim i)
    (fun _ i ↦ PEmpty.elim i) (by ext x; exact PEmpty.elim x)

end Helpers

/-! ### 2. Inductive extension along discrete Morse filtration steps -/

section StepExtension

private lemma homotopyEquiv_of_collapse {ι : Type u}
    {Kprev Knext : PreAbstractSimplicialComplex ι}
    (hcoll : ElementaryCollapsesTo Knext Kprev) :
    Nonempty (Kprev.Realization ≃ₕ Knext.Realization) := by
  obtain ⟨r, hr, ⟨H⟩⟩ := hcoll.exists_strong_deformation_retraction (le_top Knext)
  let S : Set Knext.Realization := {x | x.val.val.support ∈ Kprev}
  let e : S ≃ₜ Kprev.Realization :=
    { toFun := fun x ↦ ⟨x.val.val, x.property⟩
      invFun := fun y ↦ ⟨⟨y.val, hcoll.le y.property⟩, y.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun :=
        (continuous_subtypeVal.subtype_mk _).subtype_mk _ }
  let r' : C((univ : Set Knext.Realization), S) :=
    ⟨fun x ↦ r x.val, r.continuous.comp continuous_subtypeVal⟩
  let hr' : ∀ a : S, r' (ContinuousMap.inclusion (Set.subset_univ S) a) = a := fun a ↦ hr a
  let H' : ((ContinuousMap.inclusion (Set.subset_univ S)).comp r').Homotopy
      (ContinuousMap.id (univ : Set Knext.Realization)) :=
    { toFun := fun p ↦ ⟨H.toHomotopy.symm (p.1, p.2.val), Set.mem_univ _⟩
      continuous_toFun :=
        (H.toHomotopy.symm.continuous.comp
          (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
      map_zero_left := fun x ↦ Subtype.ext (H.toHomotopy.symm.apply_zero x.val)
      map_one_left := fun x ↦ Subtype.ext (H.toHomotopy.symm.apply_one x.val) }
  let heq : S ≃ₕ (univ : Set Knext.Realization) :=
    { toFun := ContinuousMap.inclusion (Set.subset_univ S)
      invFun := r'
      left_inv := by
        rw [show r'.comp (ContinuousMap.inclusion (Set.subset_univ S)) = ContinuousMap.id S from
          ContinuousMap.ext hr']
      right_inv := ⟨H'⟩ }
  exact ⟨e.symm.toHomotopyEquiv.trans (heq.trans (Homeomorph.Set.univ _).toHomotopyEquiv)⟩

private lemma isClosedEmbedding_inclusion_realization {ι : Type u}
    {Kprev Knext : PreAbstractSimplicialComplex ι} (hle : Kprev ≤ Knext) :
    IsClosedEmbedding (PreAbstractSimplicialComplex.inclusion hle) := by
  have hprev :
      IsClosedEmbedding (Subtype.val : Kprev.Realization →
        AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex ι)) :=
    (AbstractSimplicialComplex.isClosed_setOf_support_mem
      (le_top Kprev)).isClosedEmbedding_subtypeVal
  refine .of_continuous_injective_isClosedMap
    (PreAbstractSimplicialComplex.inclusion hle).continuous
    (fun a b h ↦ Subtype.ext (congrArg (fun y : Knext.Realization ↦ y.val) h)) fun A hA ↦ ?_
  have himg_closed :
      IsClosed ((Subtype.val : Kprev.Realization →
        AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex ι)) '' A) :=
    hprev.isClosedMap A hA
  have hpre :
      (Subtype.val : Knext.Realization →
        AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex ι)) ⁻¹'
          ((Subtype.val : Kprev.Realization →
            AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex ι)) '' A) =
        PreAbstractSimplicialComplex.inclusion hle '' A := by
    ext x
    constructor
    · rintro ⟨a, ha, haeq⟩
      exact ⟨a, ha, Subtype.ext haeq⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ha, rfl⟩
  rw [← hpre]
  exact himg_closed.preimage continuous_subtypeVal

private lemma discreteMorseStep_cw_step {ι : Type u} {K : PreAbstractSimplicialComplex ι}
    {V : DiscreteVectorField K} {Kprev Knext : PreAbstractSimplicialComplex ι}
    (hstep : DiscreteMorseStep V Kprev Knext)
    (W : Type u) [TopologicalSpace W] [T2Space W] [CWComplex (univ : Set W)]
    (hfinW : RelCWComplex.Finite (univ : Set W))
    (hW : Nonempty (W ≃ₕ Kprev.Realization))
    (hcells : ∀ p : ℕ, Nonempty (cell (univ : Set W) p ≃
      {σ : Finset ι // σ ∈ Kprev ∧ V.IsCritical σ ∧ σ.card = p + 1})) :
    ∃ (W' : Type u) (_ : TopologicalSpace W') (_ : T2Space W') (_ : CWComplex (univ : Set W'))
      (_ : RelCWComplex.Finite (univ : Set W')),
      Nonempty (W' ≃ₕ Knext.Realization) ∧
      ∀ p : ℕ, Nonempty (cell (univ : Set W') p ≃
        {σ : Finset ι // σ ∈ Knext ∧ V.IsCritical σ ∧ σ.card = p + 1}) := by
  classical
  have := hfinW
  obtain ⟨h⟩ := hW
  rcases hstep with ⟨σ, hcrit, hnotprev, hfaces, hmem⟩ | ⟨α, β, hpair, hcoll, hmem⟩
  · have hσ_mem : σ ∈ K := V.mem_of_isCritical hcrit
    have hσ_ne : σ.Nonempty := (K.isRelLowerSet_faces hσ_mem).1
    have hσ_pos : 0 < σ.card := Finset.card_pos.mpr hσ_ne
    let d : ℕ := σ.card - 1
    have hcard_eq : σ.card = d + 1 := (Nat.sub_add_cancel hσ_pos).symm
    let eσ : Fin (d + 1) ≃ σ := (σ.equivFinOfCardEq hcard_eq).symm
    let f : Fin (d + 1) ↪ ι := ⟨fun i ↦ (eσ i).val, fun a b hab ↦
      eσ.injective (Subtype.ext hab)⟩
    have hf_img : Finset.univ.image f = σ := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact (eσ i).property
      · intro hx
        refine ⟨eσ.symm ⟨x, hx⟩, ?_⟩
        change (eσ (eσ.symm ⟨x, hx⟩)).val = x
        rw [Equiv.apply_symm_apply]
    have hf_top : Finset.univ.image f ∈ (⊤ : AbstractSimplicialComplex ι) :=
      ⟨f 0, Finset.mem_image_of_mem f (Finset.mem_univ 0)⟩
    let castSub :
        {x : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex ι) //
          x.val.support ⊆ Finset.univ.image f} ≃ₜ
        {x : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex ι) //
          x.val.support ⊆ σ} :=
      { toFun := fun x ↦ ⟨x.val, hf_img ▸ x.property⟩
        invFun := fun x ↦ ⟨x.val, hf_img.symm ▸ x.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_subtypeVal.subtype_mk _
        continuous_invFun := continuous_subtypeVal.subtype_mk _ }
    let ballHomeo : closedBall (0 : Fin d → ℝ) 1 ≃ₜ
        {x : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex ι) //
          x.val.support ⊆ σ} :=
      (AbstractSimplicialComplex.simplexClosedBallHomeomorph
        (⊤ : AbstractSimplicialComplex ι) f hf_top).trans castSub
    let diskHomeo : TopCat.disk.{u} d ≃ₜ
        {x : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex ι) //
          x.val.support ⊆ σ} :=
      (TauCeti.diskHomeomorphClosedBall.{u} d).trans ballHomeo
    have hdisk_support_ne (z : TopCat.disk.{u} d) :
        (diskHomeo z).val.val.support ≠ σ ↔ z ∈ Set.range (TopCat.diskBoundaryInclusion.{u} d) := by
      have hsupp : (diskHomeo z).val.val.support =
          (AbstractSimplicialComplex.simplexClosedBallHomeomorph
            (⊤ : AbstractSimplicialComplex ι) f hf_top
            (TauCeti.diskHomeomorphClosedBall.{u} d z)).val.val.support := rfl
      rw [hsupp, ← hf_img,
        AbstractSimplicialComplex.simplexClosedBallHomeomorph_support_ne_iff
          (⊤ : AbstractSimplicialComplex ι) f hf_top (TauCeti.diskHomeomorphClosedBall.{u} d z),
        TauCeti.norm_diskHomeomorphClosedBall_eq_one_iff.{u} z]
    have hdisk_mem_prev (z : TopCat.disk.{u} d)
        (hz : z ∈ Set.range (TopCat.diskBoundaryInclusion.{u} d)) :
        (diskHomeo z).val.val.support ∈ Kprev := by
      have hne : (diskHomeo z).val.val.support ≠ σ := (hdisk_support_ne z).mpr hz
      have hsub : (diskHomeo z).val.val.support ⊆ σ := (diskHomeo z).property
      have hne_supp : (diskHomeo z).val.val.support.Nonempty := by
        by_contra hemp
        have hempeq : (diskHomeo z).val.val.support = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
        have hzero : (diskHomeo z).val.val = 0 := Finsupp.support_eq_empty.mp hempeq
        have hsum := AbstractSimplicialComplex.Realization.sum_eq_one
          (⊤ : AbstractSimplicialComplex ι) (diskHomeo z).val
        rw [hzero, Finsupp.sum_zero_index] at hsum
        norm_num at hsum
      exact hfaces _ hne_supp (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    have hdisk_mem_next (z : TopCat.disk.{u} d) :
        (diskHomeo z).val.val.support ∈ Knext := by
      by_cases hbd : z ∈ Set.range (TopCat.diskBoundaryInclusion.{u} d)
      · exact (hmem _).mpr (Or.inl (hdisk_mem_prev z hbd))
      · have heq : (diskHomeo z).val.val.support = σ := by
          by_contra hne
          exact hbd ((hdisk_support_ne z).mp hne)
        exact (hmem _).mpr (Or.inr heq)
    have hle : Kprev ≤ Knext := fun τ hτ ↦ (hmem τ).mpr (Or.inl hτ)
    let inclMap : TopCat.of Kprev.Realization ⟶ TopCat.of Knext.Realization :=
      TopCat.ofHom (PreAbstractSimplicialComplex.inclusion hle)
    let jMap : TopCat.disk.{u} d ⟶ TopCat.of Knext.Realization :=
      TopCat.ofHom ⟨fun z ↦ ⟨(diskHomeo z).val, hdisk_mem_next z⟩,
        (continuous_subtypeVal.comp diskHomeo.continuous).subtype_mk _⟩
    let aMap : TopCat.diskBoundary.{u} d ⟶ TopCat.of Kprev.Realization :=
      TopCat.ofHom ⟨fun s ↦
        ⟨(diskHomeo (TopCat.diskBoundaryInclusion.{u} d s)).val,
          hdisk_mem_prev _ ⟨s, rfl⟩⟩,
        (continuous_subtypeVal.comp
          (diskHomeo.continuous.comp
            (TopCat.diskBoundaryInclusion.{u} d).hom.continuous)).subtype_mk _⟩
    have hw_sq : ∀ _ : PUnit.{u + 1}, aMap ≫ inclMap =
        TopCat.diskBoundaryInclusion.{u} d ≫ jMap := fun _ ↦ by
      ext s
      rfl
    have hi_closed : IsClosedEmbedding inclMap :=
      isClosedEmbedding_inclusion_realization hle
    have hj_closed : ∀ _ : PUnit.{u + 1}, IsClosedEmbedding jMap := fun _ ↦ by
      have : CompactSpace (TopCat.disk.{u} d) := by
        have hc : CompactSpace (closedBall (0 : Fin d → ℝ) 1) :=
          isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
        exact (TauCeti.diskHomeomorphClosedBall.{u} d).symm.compactSpace
      refine jMap.hom.continuous.isClosedEmbedding fun z₁ z₂ hz ↦ ?_
      exact diskHomeo.injective (Subtype.ext (congrArg (fun x : Knext.Realization ↦ x.val) hz))
    have hcover : Set.range inclMap ∪ ⋃ _ : PUnit.{u + 1}, Set.range jMap = Set.univ := by
      refine Set.eq_univ_of_forall fun y ↦ ?_
      rcases (hmem y.val.val.support).mp y.property with hy | hy
      · exact Or.inl ⟨⟨y.val, hy⟩, rfl⟩
      · refine Or.inr (Set.mem_iUnion.mpr ⟨PUnit.unit, ?_⟩)
        let y' : {x : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex ι) //
            x.val.support ⊆ σ} := ⟨y.val, hy.le⟩
        refine ⟨diskHomeo.symm y', Subtype.ext ?_⟩
        change (diskHomeo (diskHomeo.symm y')).val = y.val
        rw [Homeomorph.apply_symm_apply]
    have hjj : Pairwise fun (_ _ : PUnit.{u + 1}) ↦
        Set.range jMap ∩ Set.range jMap ⊆ Set.range inclMap :=
      fun a b hab ↦ absurd (Subsingleton.elim a b) hab
    have hij : ∀ (_ : PUnit.{u + 1}) (x : Kprev.Realization) (z : TopCat.disk.{u} d),
        inclMap x = jMap z → ∃ s : TopCat.diskBoundary.{u} d,
          aMap s = x ∧ TopCat.diskBoundaryInclusion.{u} d s = z := by
      intro _ x z hxz
      have heq_val : x.val = (diskHomeo z).val := congrArg Subtype.val hxz
      have hne : (diskHomeo z).val.val.support ≠ σ := by
        intro heq
        apply hnotprev
        rw [← heq, ← heq_val]
        exact x.property
      obtain ⟨s, hs⟩ := (hdisk_support_ne z).mp hne
      refine ⟨s, Subtype.ext ?_, hs⟩
      change (diskHomeo (TopCat.diskBoundaryInclusion.{u} d s)).val = x.val
      rw [hs, heq_val]
    have hpo : IsPushout (Sigma.desc (fun _ : PUnit.{u + 1} ↦ aMap))
        (Limits.Sigma.map (fun _ : PUnit.{u + 1} ↦ TopCat.diskBoundaryInclusion.{u} d))
        inclMap (Sigma.desc (fun _ : PUnit.{u + 1} ↦ jMap)) :=
      CategoryTheory.IsPushout.of_isClosedEmbedding hw_sq hi_closed hj_closed hcover hjj hij
    let aFam : PUnit.{u + 1} → C(TopCat.diskBoundary.{u} d, Kprev.Realization) :=
      fun _ ↦ aMap.hom
    obtain ⟨b, hb, _, Φ, -⟩ :=
      ContinuousMap.HomotopyEquiv.exists_homotopyEquiv_sigmaDiskAdjunction
        (n := fun _ : PUnit.{u + 1} ↦ d) h aFam
    let _ := TauCeti.sigmaDiskRelCWComplex (fun _ : PUnit.{u + 1} ↦ d)
    let W' := TauCeti.relCWAdjunctionSpace
      (univ.sigma fun _ : PUnit.{u + 1} ↦ (univ : Set (TopCat.disk.{u} d)))
      (TauCeti.sigmaDiskAttachingMap b)
    let _ : CWComplex (univ : Set W') :=
      TauCeti.sigmaDiskAdjunctionCWComplex (fun _ : PUnit.{u + 1} ↦ d) b hb
    have hfinW' : RelCWComplex.Finite (univ : Set W') :=
      TauCeti.finite_sigmaDiskAdjunctionCWComplex (fun _ : PUnit.{u + 1} ↦ d) b hb
    have hIso := (TauCeti.sigmaDiskAdjunctionIsoPushout (fun _ : PUnit.{u + 1} ↦ aMap)).trans
      hpo.isoPushout.symm
    have hHomeo : TauCeti.relCWAdjunctionSpace
        (univ.sigma fun _ : PUnit.{u + 1} ↦ (univ : Set (TopCat.disk.{u} d)))
        (TauCeti.sigmaDiskAttachingMap aFam) ≃ₜ Knext.Realization :=
      TopCat.homeoOfIso hIso
    refine ⟨W', inferInstance, inferInstance, inferInstance, hfinW',
      ⟨Φ.trans hHomeo.toHomotopyEquiv⟩, fun p ↦ ?_⟩
    obtain ⟨ec⟩ := hcells p
    let cellEq : cell (univ : Set W') p ≃ cell (univ : Set W) p ⊕ {i : PUnit.{u + 1} // d = p} :=
      TauCeti.sigmaDiskAdjunctionCWComplexCellEquiv (fun _ : PUnit.{u + 1} ↦ d) b hb p
    by_cases hpd : p = d
    · let eadd : {i : PUnit.{u + 1} // d = p} ≃ Unit :=
        ⟨fun _ ↦ (), fun _ ↦ ⟨PUnit.unit, hpd.symm⟩, fun ⟨_, _⟩ ↦ rfl, fun () ↦ rfl⟩
      let ecrit : {τ : Finset ι // τ ∈ Kprev ∧ V.IsCritical τ ∧ τ.card = p + 1} ⊕ Unit ≃
          {τ : Finset ι // τ ∈ Knext ∧ V.IsCritical τ ∧ τ.card = p + 1} :=
        { toFun := fun s ↦ match s with
            | Sum.inl ⟨τ, hτp, hτc, hτcard⟩ => ⟨τ, (hmem τ).mpr (Or.inl hτp), hτc, hτcard⟩
            | Sum.inr () => ⟨σ, (hmem σ).mpr (Or.inr rfl), hcrit, hpd ▸ hcard_eq⟩
          invFun := fun ⟨τ, hτn, hτc, hτcard⟩ ↦
            if hτ : τ = σ then Sum.inr ()
            else Sum.inl ⟨τ, ((hmem τ).mp hτn).resolve_right hτ, hτc, hτcard⟩
          left_inv := fun s ↦ by
            rcases s with ⟨τ, hτp, hτc, hτcard⟩ | ⟨⟩
            · have hne : τ ≠ σ := fun heq ↦ hnotprev (heq ▸ hτp)
              simp [hne]
            · simp
          right_inv := fun ⟨τ, hτn, hτc, hτcard⟩ ↦ by
            by_cases hτ : τ = σ
            · subst hτ; simp
            · simp [hτ] }
      exact ⟨cellEq.trans ((Equiv.sumCongr ec eadd).trans ecrit)⟩
    · have hempty : IsEmpty {i : PUnit.{u + 1} // d = p} := ⟨fun x ↦ hpd x.property.symm⟩
      let ecrit : {τ : Finset ι // τ ∈ Kprev ∧ V.IsCritical τ ∧ τ.card = p + 1} ≃
          {τ : Finset ι // τ ∈ Knext ∧ V.IsCritical τ ∧ τ.card = p + 1} :=
        { toFun := fun ⟨τ, hτp, hτc, hτcard⟩ ↦
            ⟨τ, (hmem τ).mpr (Or.inl hτp), hτc, hτcard⟩
          invFun := fun ⟨τ, hτn, hτc, hτcard⟩ ↦
            ⟨τ, by
              rcases (hmem τ).mp hτn with hτp | rfl
              · exact hτp
              · exfalso; apply hpd; omega,
              hτc, hτcard⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact ⟨cellEq.trans ((Equiv.sumEmpty _ _).trans (ec.trans ecrit))⟩
  · obtain ⟨heq⟩ := homotopyEquiv_of_collapse hcoll
    refine ⟨W, ‹_›, ‹_›, ‹_›, ‹_›, ⟨h.trans heq⟩, fun p ↦ ?_⟩
    obtain ⟨ec⟩ := hcells p
    have hcrit_ab : ¬ V.IsCritical α ∧ ¬ V.IsCritical β :=
      not_isCritical_of_mem_restrictNonempty hpair
    let eeq : {σ : Finset ι // σ ∈ Kprev ∧ V.IsCritical σ ∧ σ.card = p + 1} ≃
        {σ : Finset ι // σ ∈ Knext ∧ V.IsCritical σ ∧ σ.card = p + 1} :=
      { toFun := fun ⟨τ, hτp, hτc, hτcard⟩ ↦
          ⟨τ, (hmem τ).mpr (Or.inl hτp), hτc, hτcard⟩
        invFun := fun ⟨τ, hτn, hτc, hτcard⟩ ↦
          ⟨τ, by
            rcases (hmem τ).mp hτn with hτp | rfl | rfl
            · exact hτp
            · exact absurd hτc hcrit_ab.1
            · exact absurd hτc hcrit_ab.2, hτc, hτcard⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact ⟨ec.trans eeq⟩

end StepExtension

/-! ### 3. Fundamental theorem of discrete Morse theory and sphere-wedge corollary -/

section MainTheorems

/-- **Fundamental theorem of discrete Morse theory (precomplex form)**: if `V` is a gradient
discrete vector field on a finite simplicial precomplex `K`, then `K.Realization` is homotopy
equivalent to a finite Hausdorff CW complex `W` whose `p`-cells are in bijection with the critical
`p`-simplices of `V` for every `p : ℕ`. -/
theorem exists_cwComplex_homotopyEquiv {ι : Type u} {K : PreAbstractSimplicialComplex ι}
    (hfin : K.faces.Finite) {V : DiscreteVectorField K} (hgrad : V.IsGradient) :
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CWComplex (univ : Set W))
      (_ : RelCWComplex.Finite (univ : Set W)),
      Nonempty (K.Realization ≃ₕ W) ∧
      ∀ p : ℕ, Nonempty (cell (univ : Set W) p ≃
        {σ : Finset ι // V.IsCritical σ ∧ σ.card = p + 1}) := by
  obtain ⟨m, F, hF0, hFm, hsteps⟩ := exists_filtration hfin hgrad
  have hind : ∀ t : Fin (m + 1),
      ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CWComplex (univ : Set W))
        (_ : RelCWComplex.Finite (univ : Set W)),
        Nonempty (W ≃ₕ (F t).Realization) ∧
        ∀ p : ℕ, Nonempty (cell (univ : Set W) p ≃
          {σ : Finset ι // σ ∈ F t ∧ V.IsCritical σ ∧ σ.card = p + 1}) := by
    intro t
    induction t using Fin.induction with
    | zero =>
      let _ : CWComplex (univ : Set PEmpty.{u + 1}) := emptyCWComplex.{u}
      have hfin0 : RelCWComplex.Finite (univ : Set PEmpty.{u + 1}) := finite_emptyCWComplex.{u}
      have hempty : IsEmpty (F 0).Realization := ⟨fun x ↦ by
        have hx : x.val.val.support ∈ (⊥ : PreAbstractSimplicialComplex ι) := hF0 ▸ x.property
        exact hx⟩
      let eh : PEmpty.{u + 1} ≃ₜ (F 0).Realization :=
        { toEquiv := Equiv.equivOfIsEmpty PEmpty.{u + 1} (F 0).Realization
          continuous_toFun := continuous_of_discreteTopology
          continuous_invFun := continuous_of_discreteTopology }
      refine ⟨PEmpty.{u + 1}, inferInstance, inferInstance, inferInstance, hfin0,
        ⟨eh.toHomotopyEquiv⟩, fun p ↦ ⟨?_⟩⟩
      have hemp_cell : IsEmpty (cell (univ : Set PEmpty.{u + 1}) p) :=
        ⟨fun x ↦ PEmpty.elim (show PEmpty.{u + 1} from x)⟩
      have hemp_crit : IsEmpty {σ : Finset ι // σ ∈ F 0 ∧ V.IsCritical σ ∧ σ.card = p + 1} :=
        ⟨fun x ↦ by
          have hx : x.val ∈ (⊥ : PreAbstractSimplicialComplex ι) := hF0 ▸ x.property.1
          exact hx⟩
      exact Equiv.equivOfIsEmpty _ _
    | succ i ih =>
      obtain ⟨W, _, _, _, hfinW, hW, hcells⟩ := ih
      exact discreteMorseStep_cw_step (hsteps i) W hfinW hW hcells
  obtain ⟨W, _, _, _, _, ⟨hW⟩, hcells⟩ := hind (Fin.last m)
  let hreal_homeo : K.Realization ≃ₜ (F (Fin.last m)).Realization :=
    { toFun := fun x ↦ ⟨x.val, hFm.symm ▸ x.property⟩
      invFun := fun x ↦ ⟨x.val, hFm ▸ x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtypeVal.subtype_mk _
      continuous_invFun := continuous_subtypeVal.subtype_mk _ }
  refine ⟨W, ‹_›, ‹_›, ‹_›, ‹_›, ⟨hreal_homeo.toHomotopyEquiv.trans hW.symm⟩, fun p ↦ ?_⟩
  obtain ⟨ec⟩ := hcells p
  let eK : {σ : Finset ι // σ ∈ F (Fin.last m) ∧ V.IsCritical σ ∧ σ.card = p + 1} ≃
      {σ : Finset ι // V.IsCritical σ ∧ σ.card = p + 1} :=
    { toFun := fun ⟨σ, _, h2, h3⟩ ↦ ⟨σ, h2, h3⟩
      invFun := fun ⟨σ, h2, h3⟩ ↦ ⟨σ, hFm ▸ V.mem_of_isCritical h2, h2, h3⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact ⟨ec.trans eK⟩

/-- **Fundamental theorem of discrete Morse theory (abstract simplicial complex form)**: if `V` is
a gradient discrete vector field on a finite abstract simplicial complex `A`, then
`AbstractSimplicialComplex.Realization A` is homotopy equivalent to a finite Hausdorff CW complex
`W` whose `p`-cells biject with the critical `p`-simplices of `V` for every `p : ℕ`. -/
theorem exists_cwComplex_homotopyEquiv_abstract {ι : Type u} (A : AbstractSimplicialComplex ι)
    (hfin : A.faces.Finite) {V : DiscreteVectorField A.toPreAbstractSimplicialComplex}
    (hgrad : V.IsGradient) :
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CWComplex (univ : Set W))
      (_ : RelCWComplex.Finite (univ : Set W)),
      Nonempty (AbstractSimplicialComplex.Realization A ≃ₕ W) ∧
      ∀ p : ℕ, Nonempty (cell (univ : Set W) p ≃
        {σ : Finset ι // V.IsCritical σ ∧ σ.card = p + 1}) := by
  obtain ⟨W, _, _, _, _, ⟨hW⟩, hcells⟩ := exists_cwComplex_homotopyEquiv hfin hgrad
  let eA := (PreAbstractSimplicialComplex.Realization.homeomorphAbstract A).symm.toHomotopyEquiv
  exact ⟨W, ‹_›, ‹_›, ‹_›, ‹_›, ⟨eA.trans hW⟩, hcells⟩

/-- **Sphere-wedge corollary of discrete Morse theory (precomplex form)**: if `V` is a gradient
discrete vector field on a finite simplicial precomplex `K` whose critical simplices consist of one
`0`-simplex and `k` simplices of dimension `d`, then `K.Realization` is homotopy equivalent to
`TopCat.sphereBouquet k d`. -/
theorem exists_homotopyEquiv_sphereBouquet {ι : Type u} {K : PreAbstractSimplicialComplex ι}
    (hfin : K.faces.Finite) {V : DiscreteVectorField K} (hgrad : V.IsGradient) (k d : ℕ)
    (hcard : ∀ p : ℕ, Nat.card {σ : Finset ι // V.IsCritical σ ∧ σ.card = p + 1} =
      (if p = 0 then 1 else 0) + if p = d then k else 0) :
    Nonempty (K.Realization ≃ₕ TopCat.sphereBouquet k d) := by
  classical
  obtain ⟨W, _, _, _, hfinW, ⟨hW⟩, hcells⟩ := exists_cwComplex_homotopyEquiv hfin hgrad
  have hcw_card : ∀ p : ℕ,
      Nat.card (cell (univ : Set W) p) = (if p = 0 then 1 else 0) + if p = d then k else 0 :=
    fun p ↦ by
      obtain ⟨e⟩ := hcells p
      rw [Nat.card_congr e, hcard p]
  obtain ⟨hbouq⟩ := Topology.CWComplex.exists_homeomorph_sphereBouquet_of_cell_card
    k d (fun p ↦ hfinW.finite_cell p) hcw_card
  exact ⟨hW.trans hbouq.toHomotopyEquiv⟩

/-- **Sphere-wedge corollary of discrete Morse theory (abstract simplicial complex form)**: if `V`
is a gradient discrete vector field on a finite abstract simplicial complex `A` whose critical
simplices consist of one `0`-simplex and `k` simplices of dimension `d`, then
`AbstractSimplicialComplex.Realization A` is homotopy equivalent to `TopCat.sphereBouquet k d`. -/
theorem exists_homotopyEquiv_sphereBouquet_abstract {ι : Type u} (A : AbstractSimplicialComplex ι)
    (hfin : A.faces.Finite) {V : DiscreteVectorField A.toPreAbstractSimplicialComplex}
    (hgrad : V.IsGradient) (k d : ℕ)
    (hcard : ∀ p : ℕ, Nat.card {σ : Finset ι // V.IsCritical σ ∧ σ.card = p + 1} =
      (if p = 0 then 1 else 0) + if p = d then k else 0) :
    Nonempty (AbstractSimplicialComplex.Realization A ≃ₕ TopCat.sphereBouquet k d) := by
  obtain ⟨h⟩ := exists_homotopyEquiv_sphereBouquet hfin hgrad k d hcard
  let eA := (PreAbstractSimplicialComplex.Realization.homeomorphAbstract A).symm.toHomotopyEquiv
  exact ⟨eA.trans h⟩

end MainTheorems

/-! ### 4. Base-case and sharpness witnesses -/

section Witnesses

/-- Base-case witness: applying the sphere-wedge corollary to `triangleGradient` on
`triangleBoundary` proves `triangleBoundary.Realization ≃ₕ TopCat.sphereBouquet 1 1`. -/
theorem triangleGradient_homotopyEquiv_sphereBouquet :
    Nonempty (triangleBoundary.Realization ≃ₕ TopCat.sphereBouquet 1 1) := by
  classical
  refine exists_homotopyEquiv_sphereBouquet (Set.toFinite _) isGradient_triangleGradient 1 1 ?_
  intro p
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have heq : Finset.univ.filter (fun σ : Finset (Fin 3) ↦
      triangleGradient.IsCritical σ ∧ σ.card = p + 1) =
      if p = 0 then {{0}} else if p = 1 then {{0, 2}} else ∅ := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isCritical_triangleGradient_iff]
    by_cases hp0 : p = 0
    · subst hp0
      simp only [↓reduceIte, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hcard⟩
        · rfl
        · have hc : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
          omega
      · rintro rfl
        exact ⟨Or.inl rfl, rfl⟩
    · by_cases hp1 : p = 1
      · subst hp1
        simp only [hp0, ↓reduceIte, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hcard⟩
          · have hc : ({0} : Finset (Fin 3)).card = 1 := by decide
            omega
          · rfl
        · rintro rfl
          exact ⟨Or.inr rfl, rfl⟩
      · simp only [hp0, ↓reduceIte, hp1, Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl) hcard
        · have hc : ({0} : Finset (Fin 3)).card = 1 := by decide
          omega
        · have hc : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
          omega
  rw [heq]
  by_cases hp0 : p = 0
  · subst hp0; simp
  · by_cases hp1 : p = 1
    · subst hp1; simp
    · simp [hp0, hp1]

/-- Base-case witness (`k = 0`): on the one-vertex complex `point (0 : Fin 1)` with the empty
vector field, `(point (0 : Fin 1)).Realization` is homotopy equivalent to `TopCat.sphereBouquet 0 1`
(a contractible one-point space). -/
theorem point_empty_homotopyEquiv_sphereBouquet :
    Nonempty ((point (0 : Fin 1)).Realization ≃ₕ TopCat.sphereBouquet 0 1) := by
  classical
  refine exists_homotopyEquiv_sphereBouquet (Set.toFinite _) (isGradient_empty _) 0 1 ?_
  intro p
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have heq : Finset.univ.filter (fun σ : Finset (Fin 1) ↦
      (DiscreteVectorField.empty (point (0 : Fin 1))).IsCritical σ ∧ σ.card = p + 1) =
      if p = 0 then {{0}} else ∅ := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isCritical_empty_iff, mem_point]
    by_cases hp0 : p = 0
    · subst hp0
      simp only [↓reduceIte, Finset.mem_singleton]
      exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, by simp [h]⟩⟩
    · simp only [hp0, ↓reduceIte, Finset.notMem_empty, iff_false, not_and]
      intro h hcard
      subst h
      have hc : ({0} : Finset (Fin 1)).card = 1 := by decide
      omega
  rw [heq]
  by_cases hp0 : p = 0
  · subst hp0; simp
  · simp [hp0]

/-- Sharpness witness: on `triangleBoundary`, the non-gradient field `triangleCyclic` has no
critical simplices in any dimension, yet `triangleBoundary.Realization` is nonempty and therefore
not homotopy equivalent to `PEmpty` (showing `V.IsGradient` cannot be dropped). -/
theorem triangleCyclic_no_empty_cw_model :
    (∀ σ : Finset (Fin 3), ¬ triangleCyclic.IsCritical σ) ∧
      ¬ Nonempty (triangleBoundary.Realization ≃ₕ PEmpty.{1}) := by
  constructor
  · intro σ hcrit
    have hmem : σ ∈ triangleBoundary := mem_of_isCritical hcrit
    obtain ⟨hne, hss⟩ := mem_triangleBoundary_iff.mp hmem
    have hnotpaired : ¬ triangleCyclic.IsPaired σ := by
      rcases (isCritical_def.mp hcrit).2 with hnotp | ⟨_, h0p⟩
      · exact hnotp
      · simp only [mem_triangleCyclic_iff, Prod.mk.injEq] at h0p
        rcases h0p with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
    rw [isPaired_def, isTail_def, isHead_def] at hnotpaired
    simp only [mem_triangleCyclic_iff, Prod.mk.injEq] at hnotpaired
    by_cases h0 : (0 : Fin 3) ∈ σ <;> by_cases h1 : (1 : Fin 3) ∈ σ <;>
      by_cases h2 : (2 : Fin 3) ∈ σ
    · exact hss.ne (by ext x; fin_cases x <;> simp [h0, h1, h2])
    · have hσ : σ = {0, 1} := by ext x; fin_cases x <;> simp [h0, h1, h2]
      exact hnotpaired (Or.inr ⟨{0}, Or.inl ⟨rfl, hσ⟩⟩)
    · have hσ : σ = {0, 2} := by ext x; fin_cases x <;> simp [h0, h1, h2]
      exact hnotpaired (Or.inr ⟨{2}, Or.inr (Or.inr ⟨rfl, hσ⟩)⟩)
    · have hσ : σ = {0} := by ext x; fin_cases x <;> simp [h0, h1, h2]
      exact hnotpaired (Or.inl ⟨{0, 1}, Or.inl ⟨hσ, rfl⟩⟩)
    · have hσ : σ = {1, 2} := by ext x; fin_cases x <;> simp [h0, h1, h2]
      exact hnotpaired (Or.inr ⟨{1}, Or.inr (Or.inl ⟨rfl, hσ⟩)⟩)
    · have hσ : σ = {1} := by ext x; fin_cases x <;> simp [h0, h1, h2]
      exact hnotpaired (Or.inl ⟨{1, 2}, Or.inr (Or.inl ⟨hσ, rfl⟩)⟩)
    · have hσ : σ = {2} := by ext x; fin_cases x <;> simp [h0, h1, h2]
      exact hnotpaired (Or.inl ⟨{0, 2}, Or.inr (Or.inr ⟨hσ, rfl⟩)⟩)
    · exact hne.ne_empty (by ext x; fin_cases x <;> simp [h0, h1, h2])
  · rintro ⟨heq⟩
    have hv :
        (AbstractSimplicialComplex.vertex (⊤ : AbstractSimplicialComplex (Fin 3)) 0).val.support ∈
          triangleBoundary := by
      rw [AbstractSimplicialComplex.support_vertex, mem_triangleBoundary_iff]
      decide
    exact (heq.toFun ⟨AbstractSimplicialComplex.vertex _ 0, hv⟩).elim

end Witnesses

end PreAbstractSimplicialComplex.DiscreteVectorField
