module

public import Mathlib.Topology.Covering.Quotient
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisVcd.CoveringCofinite
public import TauCeti.AlgebraicTopology.Cohomology.GroupCohomology
public import TauCeti.AlgebraicTopology.Cellular.Resolution

import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisVcd.CellularCohomology
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.Algebra.Category.ModuleCat.DirectedUnion
import TauCeti.Algebra.Homology.ShortComplex.Colimit
import TauCeti.AlgebraicTopology.Cellular.Boundary
import TauCeti.AlgebraicTopology.Cellular.Comparison
import TauCeti.AlgebraicTopology.Cellular.Permutation

/-!
# Compactly Supported Cohomology of a Free Covering CW Complex

For a finite CW complex `B` with a contractible regular covering `p : E → B` of a group `G`
(`IsQuotientCoveringMap p G`) and any commutative ring `R`, this module proves the canonical
isomorphism between the compactly supported singular cohomology of `E` and the group cohomology of
`G` with coefficients in the group ring `R[G]` (`Rep.free R G Unit`):

`H^i_c(E; R) ≅ H^i(G; R[G])`.

## Main results

- `IsQuotientCoveringMap.compactSupportCohomologyIsoGroupCohomologyFree`:
  `H^i_c(E; R) ≅ groupCohomology (Rep.free R G Unit) i` when `B` is a finite T2 CW complex and
  `E` is contractible.
-/

public section

noncomputable section

open CategoryTheory Limits Metric Opposite Set Topology Topology.RelCWComplex TauCeti

universe w

namespace IsQuotientCoveringMap

/-! ### 1. Relative cellular cochains on cofinite subcomplexes -/

section CellularCofinite

variable {E B : Type w} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
  {G : Type w} [Group G] [MulAction G E] (hG : IsQuotientCoveringMap p G)
  [T2Space B] [CWComplex (@Set.univ B)]
  (R : Type w) [CommRing R]

private abbrev preimageCW : CWComplex (p ⁻¹' (univ : Set B)) :=
  cwComplexPreimage (univ : Set B) hG.isCoveringMap

private abbrev preimageRelCW : RelCWComplex (p ⁻¹' (univ : Set B)) ∅ :=
  @CWComplex.instRelCWComplex E _ (p ⁻¹' (univ : Set B)) hG.preimageCW

private abbrev preimageChainComplex [T2Space E] : ChainComplex (ModuleCat.{w} R) ℕ :=
  let : CWComplex (p ⁻¹' (univ : Set B)) := hG.preimageCW
  cellularChainComplex (p ⁻¹' (univ : Set B)) (ModuleCat.of R R)

private lemma finiteDimensional_preimage [RelCWComplex.Finite (@Set.univ B)] :
    let : CWComplex (p ⁻¹' (univ : Set B)) := hG.preimageCW
    FiniteDimensional (p ⁻¹' (univ : Set B)) := by
  dsimp only
  let : CWComplex (p ⁻¹' (univ : Set B)) := hG.preimageCW
  refine @FiniteDimensional.mk E _ (p ⁻¹' (univ : Set B)) ∅ _ ?_
  filter_upwards [FiniteDimensional.eventually_isEmpty_cell (C := (univ : Set B)) (D := ∅)]
    with m _
  exact (cellPreimageEquiv (univ : Set B) hG.isCoveringMap m).isEmpty_congr.2 inferInstance

private def relCarrier (_Y : hG.CofiniteSubcomplex) : Set E :=
  p ⁻¹' (univ : Set B)

private lemma mem_relCarrier_iff (Y : hG.CofiniteSubcomplex) {x : E} :
    x ∈ relCarrier hG Y ↔ x ∈ p ⁻¹' (univ : Set B) := Iff.rfl

private instance relCarrierCW [T2Space E] (Y : hG.CofiniteSubcomplex) :
    RelCWComplex (relCarrier hG Y) (Y.sub : Set E) :=
  let : CWComplex (p ⁻¹' (univ : Set B)) := hG.preimageCW
  Y.sub.relCWComplex

private def relCarrierCellEquiv [T2Space E] (Y : hG.CofiniteSubcomplex) (n : ℕ) :
    let : RelCWComplex (relCarrier hG Y) (Y.sub : Set E) := relCarrierCW hG Y
    cell (C := relCarrier hG Y) (D := (Y.sub : Set E)) n ≃
      ↥(@RelCWComplex.Subcomplex.I E _ (p ⁻¹' (univ : Set B)) ∅ hG.preimageRelCW Y.sub n)ᶜ :=
  let : CWComplex (p ⁻¹' (univ : Set B)) := hG.preimageCW
  Y.sub.relCWComplexCellEquiv n

private lemma relCarrier_openCell [T2Space E] (Y : hG.CofiniteSubcomplex) (k : ℕ)
    (i : @cell E _ (relCarrier hG Y) (Y.sub : Set E) (relCarrierCW hG Y) k) :
    let : RelCWComplex (relCarrier hG Y) (Y.sub : Set E) := relCarrierCW hG Y
    let : CWComplex (p ⁻¹' (univ : Set B)) := hG.preimageCW
    openCell (C := relCarrier hG Y) (D := (Y.sub : Set E)) k i =
      openCell (C := p ⁻¹' (univ : Set B)) (D := ∅) k ((relCarrierCellEquiv hG Y k i).val) :=
  let : CWComplex (p ⁻¹' (univ : Set B)) := hG.preimageCW
  Y.sub.openCell_relCWComplex k i

private lemma relCarrier_map [T2Space E] (Y : hG.CofiniteSubcomplex) (n : ℕ)
    (i : @cell E _ (relCarrier hG Y) (Y.sub : Set E) (relCarrierCW hG Y) n) :
    let : RelCWComplex (relCarrier hG Y) (Y.sub : Set E) := relCarrierCW hG Y
    let : CWComplex (p ⁻¹' (univ : Set B)) := hG.preimageCW
    map (C := relCarrier hG Y) (D := (Y.sub : Set E)) n i =
      map (C := p ⁻¹' (univ : Set B)) (D := ∅) n ((relCarrierCellEquiv hG Y n i).val) :=
  let : CWComplex (p ⁻¹' (univ : Set B)) := hG.preimageCW
  Y.sub.map_relCWComplex n i

private lemma relCarrier_skeletonLT_zero [T2Space E] (Y : hG.CofiniteSubcomplex) :
    let : RelCWComplex (relCarrier hG Y) (Y.sub : Set E) := relCarrierCW hG Y
    (skeletonLT (relCarrier hG Y) (D := (Y.sub : Set E)) (0 : ℕ∞) : Set E) = (Y.sub : Set E) := by
  let : CWComplex (p ⁻¹' (univ : Set B)) := hG.preimageCW
  let : RelCWComplex (p ⁻¹' (univ : Set B)) (Y.sub : Set E) := Y.sub.relCWComplex
  exact RelCWComplex.skeletonLT_zero_eq_base (C := p ⁻¹' (univ : Set B)) (D := (Y.sub : Set E))

private lemma finiteDimensional_relCarrier [RelCWComplex.Finite (@Set.univ B)] [T2Space E]
    (Y : hG.CofiniteSubcomplex) :
    @FiniteDimensional E _ (relCarrier hG Y) (Y.sub : Set E) (relCarrierCW hG Y) := by
  let : CWComplex (p ⁻¹' (univ : Set B)) := hG.preimageCW
  have : FiniteDimensional (p ⁻¹' (univ : Set B)) := hG.finiteDimensional_preimage
  exact RelCWComplex.Subcomplex.finiteDimensional_relCWComplex Y.sub

attribute [irreducible] relCarrier

private abbrev relChainComplex [T2Space E] (Y : hG.CofiniteSubcomplex) :
    ChainComplex (ModuleCat.{w} R) ℕ :=
  cellularChainComplex (D := (Y.sub : Set E)) (relCarrier hG Y) (ModuleCat.of R R)

private def cochainEvalBasis {D : Set E} (C : Set E) [RelCWComplex C D] [T2Space E] (n : ℕ)
    (φ : ((cellularChainComplex C (ModuleCat.of R R)).linearYonedaObj R (ModuleCat.of R R)).X n)
    (c : cell C n) : R :=
  let φ' : (cellularChainComplex C (ModuleCat.of R R)).X n ⟶ ModuleCat.of R R := φ
  φ' (eqToHom (cellularChainComplex_X C (ModuleCat.of R R) n).symm (cellularChainBasis C R n c))

@[simp] private lemma cochainEvalBasis_zero {D : Set E} (C : Set E) [RelCWComplex C D]
    [T2Space E] (n : ℕ) (c : cell C n) : cochainEvalBasis R C n 0 c = 0 := rfl

@[simp] private lemma cochainEvalBasis_add {D : Set E} (C : Set E) [RelCWComplex C D]
    [T2Space E] (n : ℕ) (φ₁ φ₂ : ((cellularChainComplex C (ModuleCat.of R R)).linearYonedaObj
      R (ModuleCat.of R R)).X n) (c : cell C n) :
    cochainEvalBasis R C n (φ₁ + φ₂) c =
      cochainEvalBasis R C n φ₁ c + cochainEvalBasis R C n φ₂ c := rfl

@[simp] private lemma cochainEvalBasis_smul {D : Set E} (C : Set E) [RelCWComplex C D]
    [T2Space E] (n : ℕ) (r : R) (φ : ((cellularChainComplex C (ModuleCat.of R R)).linearYonedaObj
      R (ModuleCat.of R R)).X n) (c : cell C n) :
    cochainEvalBasis R C n (r • φ) c = r • cochainEvalBasis R C n φ c := rfl

private lemma cochainEvalBasis_ext {D : Set E} (C : Set E) [RelCWComplex C D] [T2Space E] (n : ℕ)
    {φ₁ φ₂ : ((cellularChainComplex C (ModuleCat.of R R)).linearYonedaObj
      R (ModuleCat.of R R)).X n}
    (h : ∀ c, cochainEvalBasis R C n φ₁ c = cochainEvalBasis R C n φ₂ c) : φ₁ = φ₂ := by
  let e := eqToIso (cellularChainComplex_X C (ModuleCat.of R R) n)
  let φ₁' : (cellularChainComplex C (ModuleCat.of R R)).X n ⟶ ModuleCat.of R R := φ₁
  let φ₂' : (cellularChainComplex C (ModuleCat.of R R)).X n ⟶ ModuleCat.of R R := φ₂
  apply (cancel_epi e.inv).1
  exact ModuleCat.hom_ext <| (cellularChainBasis C R n).ext fun c ↦ h c

private lemma isCellular_toRelCarrier [T2Space E] (Y : hG.CofiniteSubcomplex) :
    let : CWComplex (p ⁻¹' (univ : Set B)) := hG.preimageCW
    IsCellular (p ⁻¹' (univ : Set B)) (relCarrier hG Y)
      (TopCat.ofHom ⟨fun x ↦ ⟨x.val, (mem_relCarrier_iff hG Y).2 x.property⟩,
        continuous_subtypeVal.subtype_mk _⟩) := by
  dsimp only
  let : CWComplex (p ⁻¹' (univ : Set B)) := hG.preimageCW
  intro n x hx
  rw [Set.mem_ofPred_eq, RelCWComplex.mem_skeletonLT_iff] at hx ⊢
  rcases hx with hx0 | ⟨k, hk, c, hxc⟩
  · exact absurd hx0 (Set.notMem_empty _)
  · by_cases hc : c ∈ Y.sub.I k
    · exact Or.inl (Y.sub.openCell_subset_of_mem hc hxc)
    · refine Or.inr ⟨k, hk, (relCarrierCellEquiv hG Y k).symm ⟨c, hc⟩, ?_⟩
      change x.val ∈ _
      rw [relCarrier_openCell, Equiv.apply_symm_apply]
      exact hxc

private lemma isCellular_relCarrier_of_le [T2Space E] {Y₁ Y₂ : hG.CofiniteSubcomplex}
    (h : Y₁ ≤ Y₂) :
    IsCellular (D := (Y₂.sub : Set E)) (E := (Y₁.sub : Set E))
      (relCarrier hG Y₂) (relCarrier hG Y₁)
      (TopCat.ofHom ⟨fun x ↦ ⟨x.val, (mem_relCarrier_iff hG Y₁).2
          ((mem_relCarrier_iff hG Y₂).1 x.property)⟩,
        continuous_subtypeVal.subtype_mk _⟩) := by
  let : CWComplex (p ⁻¹' (univ : Set B)) := hG.preimageCW
  intro n x hx
  rw [Set.mem_ofPred_eq, RelCWComplex.mem_skeletonLT_iff] at hx ⊢
  rcases hx with hx2 | ⟨k, hk, c, hxc⟩
  · exact Or.inl (h hx2)
  · have hxc' : x.val ∈ openCell (C := p ⁻¹' (univ : Set B)) (D := ∅) k
        (relCarrierCellEquiv hG Y₂ k c).val :=
      by simpa only [relCarrier_openCell] using hxc
    by_cases hc : (relCarrierCellEquiv hG Y₂ k c).val ∈ Y₁.sub.I k
    · exact Or.inl (Y₁.sub.openCell_subset_of_mem hc hxc')
    · refine Or.inr ⟨k, hk, (relCarrierCellEquiv hG Y₁ k).symm
        ⟨(relCarrierCellEquiv hG Y₂ k c).val, hc⟩, ?_⟩
      change x.val ∈ _
      rw [relCarrier_openCell, Equiv.apply_symm_apply]
      exact hxc'

private def relComplexBasePairIso [T2Space E] (Y : hG.CofiniteSubcomplex) :
    complexBasePair (D := (Y.sub : Set E)) (relCarrier hG Y) ≅
      TopPair.ofSubset (X := TopCat.of E) (Y.sub : Set E) :=
  have hbase : (skeletonLT (relCarrier hG Y) (D := (Y.sub : Set E)) (0 : ℕ∞) : Set E) =
      (Y.sub : Set E) :=
    relCarrier_skeletonLT_zero hG Y
  let f : complexBasePair (D := (Y.sub : Set E)) (relCarrier hG Y) ⟶
      TopPair.ofSubset (X := TopCat.of E) (Y.sub : Set E) :=
    TopPair.ofHom (TopCat.ofHom ⟨fun x ↦ x.val, continuous_subtypeVal⟩)
      (TopCat.ofHom ⟨fun x ↦ ⟨x.val, hbase.subset x.property⟩, continuous_subtypeVal.subtype_mk _⟩)
      (by ext; rfl)
  let g : TopPair.ofSubset (X := TopCat.of E) (Y.sub : Set E) ⟶
      complexBasePair (D := (Y.sub : Set E)) (relCarrier hG Y) :=
    TopPair.ofHom (TopCat.ofHom ⟨fun x ↦ ⟨x, (mem_relCarrier_iff hG Y).2 trivial⟩,
        continuous_id.subtype_mk _⟩)
      (TopCat.ofHom ⟨fun x ↦ ⟨x.val, hbase.symm.subset x.property⟩,
          continuous_subtypeVal.subtype_mk _⟩)
      (by ext; rfl)
  ⟨f, g, by ext : 1 <;> ext <;> rfl, by ext : 1 <;> ext <;> rfl⟩

private lemma relComplexBasePairIso_hom_naturality [T2Space E] {Y₁ Y₂ : hG.CofiniteSubcomplex}
    (h : Y₁ ≤ Y₂) :
    complexBasePairMap (D := (Y₂.sub : Set E)) (E := (Y₁.sub : Set E))
        (relCarrier hG Y₂) (relCarrier hG Y₁)
        (isCellular_relCarrier_of_le hG h) ≫ (relComplexBasePairIso hG Y₁).hom =
      (relComplexBasePairIso hG Y₂).hom ≫
        TopPair.ofSubsetMap (𝟙 (TopCat.of E)) (mapsTo_id_cofiniteSubcomplex hG h) := by
  refine TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ ?_)
  rw [TopPair.Hom.fst_comp, complexBasePairMap_fst, TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst]
  rfl

private lemma isZero_singularHomology_selfPair (Z : TopCat.{w}) (k : ℕ) :
    IsZero ((TopPair.ofSubset (X := Z) (Set.univ : Set Z)).singularHomology
      (ModuleCat.of R R) k) := by
  let P := TopPair.ofSubset (X := Z) (Set.univ : Set Z)
  have : IsIso P.map :=
    ⟨⟨TopCat.ofHom ⟨fun z ↦ ⟨z, trivial⟩, continuous_id.subtype_mk _⟩,
      by ext; rfl, by ext; rfl⟩⟩
  have : IsIso (TopCat.toSSet.map P.map) := inferInstance
  have : IsIso (TopPair.toSSetPair.obj P).hom := this
  exact (HomologicalComplex.homologyFunctor (ModuleCat.{w} R) (ComplexShape.down ℕ) k).map_isZero
    (SSetPair.isZero_chainComplex _ (ModuleCat.of R R))

private lemma cellularChainGroupMap_toRelCarrier_of_notMem [T2Space E] (Y : hG.CofiniteSubcomplex)
    (n : ℕ) {c : @cell E _ (p ⁻¹' (univ : Set B)) ∅ hG.preimageRelCW n}
    (hc : c ∉ @RelCWComplex.Subcomplex.I E _ (p ⁻¹' (univ : Set B)) ∅ hG.preimageRelCW Y.sub n) :
    let : CWComplex (p ⁻¹' (univ : Set B)) := hG.preimageCW
    cellularChainGroupMap (D := ∅) (E := (Y.sub : Set E)) (p ⁻¹' (univ : Set B)) (relCarrier hG Y)
      (isCellular_toRelCarrier hG Y) (ModuleCat.of R R) n
      (cellularChainBasis (D := ∅) (p ⁻¹' (univ : Set B)) R n c) =
      cellularChainBasis (D := (Y.sub : Set E)) (relCarrier hG Y) R n
        ((relCarrierCellEquiv hG Y n).symm ⟨c, hc⟩) := by
  dsimp only
  let : CWComplex (p ⁻¹' (univ : Set B)) := hG.preimageCW
  refine cellularChainGroupMap_cellularChainBasis _ _ _ R fun x _ _ ↦ ?_
  dsimp only [TopCat.hom_ofHom, ContinuousMap.coe_mk]
  rw [relCarrier_map, Equiv.apply_symm_apply]

private lemma cellularChainGroupMap_toRelCarrier_of_mem [T2Space E] (Y : hG.CofiniteSubcomplex)
    (n : ℕ) {c : @cell E _ (p ⁻¹' (univ : Set B)) ∅ hG.preimageRelCW n}
    (hc : c ∈ @RelCWComplex.Subcomplex.I E _ (p ⁻¹' (univ : Set B)) ∅ hG.preimageRelCW Y.sub n) :
    let : CWComplex (p ⁻¹' (univ : Set B)) := hG.preimageCW
    cellularChainGroupMap (D := ∅) (E := (Y.sub : Set E)) (p ⁻¹' (univ : Set B)) (relCarrier hG Y)
      (isCellular_toRelCarrier hG Y) (ModuleCat.of R R) n
      (cellularChainBasis (D := ∅) (p ⁻¹' (univ : Set B)) R n c) = 0 := by
  dsimp only
  let : CWComplex (p ⁻¹' (univ : Set B)) := hG.preimageCW
  rw [cellularChainBasis_apply (D := ∅), ← ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply,
    ι_cellularChainGroupIso_inv_eq_singularHomologyMap_characteristicCellPairMap_assoc,
    cellularChainGroupMap_def, ← TopPair.singularHomologyMap_comp]
  let P_self := TopPair.ofSubset (X := TopCat.disk.{w} n) (Set.univ : Set _)
  let g₁ : diskBoundaryPair.{w} n ⟶ P_self :=
    TopPair.ofHom (𝟙 _)
      (TopCat.ofHom ⟨fun x ↦ ⟨TopCat.diskBoundaryInclusion n x, trivial⟩,
        (TopCat.diskBoundaryInclusion n).hom.continuous.subtype_mk _⟩)
      (by ext; rfl)
  let f₀ := TopPair.Hom.fst (characteristicCellPairMap (D := ∅) (p ⁻¹' (univ : Set B)) c ≫
    skeletonPairMap (D := ∅) (E := (Y.sub : Set E)) (p ⁻¹' (univ : Set B)) (relCarrier hG Y)
      (isCellular_toRelCarrier hG Y) n)
  have hf₀_mem : ∀ x : TopCat.disk.{w} n,
      (f₀ x).val ∈ skeletonLT (D := (Y.sub : Set E)) (relCarrier hG Y) (n : ℕ∞) := by
    intro x
    refine skeletonLT_mono (C := relCarrier hG Y) (D := (Y.sub : Set E))
      (by simp : (0 : ℕ∞) ≤ n) ?_
    rw [relCarrier_skeletonLT_zero hG Y]
    have hf₀_eq : (f₀ x).val = @map E _ (p ⁻¹' (univ : Set B)) ∅ hG.preimageRelCW n c
        ((EuclideanSpace.equiv (Fin n) ℝ).unitBallHomeomorph x.down) := by
      dsimp only [f₀]
      erw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply, skeletonPairMap_fst]
      refine (congrArg Subtype.val
        (skeletonMap_apply _ _ (isCellular_toRelCarrier hG Y) (n + 1) _)).trans ?_
      exact coe_characteristicCellPairMap_fst_apply (C := p ⁻¹' (univ : Set B)) (D := ∅) c x
    rw [hf₀_eq]
    refine Y.sub.closedCell_subset_of_mem hc ⟨_, ?_, rfl⟩
    exact (EuclideanSpace.equiv (Fin n) ℝ).image_unitBallHomeomorph_closedBall ▸
      Set.mem_image_of_mem _ x.down.property
  let φ_snd : TopCat.disk.{w} n ⟶
      (skeletonPair (D := (Y.sub : Set E)) (relCarrier hG Y) n).snd :=
    TopCat.ofHom ⟨fun x ↦ ⟨(f₀ x).val, hf₀_mem x⟩,
      (continuous_subtypeVal.comp f₀.hom.continuous).subtype_mk _⟩
  let g₂ : P_self ⟶ skeletonPair (D := (Y.sub : Set E)) (relCarrier hG Y) n :=
    TopPair.ofHom (φ_snd ≫ (skeletonPair (D := (Y.sub : Set E)) (relCarrier hG Y) n).map)
      (TopCat.ofHom ⟨fun x ↦ φ_snd x.val, φ_snd.hom.continuous.comp continuous_subtypeVal⟩)
      (by ext; rfl)
  have hfac : characteristicCellPairMap (D := ∅) (p ⁻¹' (univ : Set B)) c ≫
      skeletonPairMap (D := ∅) (E := (Y.sub : Set E)) (p ⁻¹' (univ : Set B)) (relCarrier hG Y)
        (isCellular_toRelCarrier hG Y) n = g₁ ≫ g₂ :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ Subtype.ext (by
      change (f₀ x).val =
        ((φ_snd ≫ (skeletonPair (D := (Y.sub : Set E)) (relCarrier hG Y) n).map) x).val
      rfl))
  rw [hfac, TopPair.singularHomologyMap_comp]
  have hz := isZero_singularHomology_selfPair R (TopCat.disk.{w} n) n
  have h0 : TopPair.singularHomologyMap g₁ (ModuleCat.of R R) n = 0 := hz.eq_of_tgt _ _
  simp only [h0, zero_comp, comp_zero, ModuleCat.hom_zero, LinearMap.zero_apply]

private def cofiniteCochainSubmodule [T2Space E] (Y : hG.CofiniteSubcomplex) (n : ℕ) :
    Submodule R (((hG.preimageChainComplex R).linearYonedaObj R (ModuleCat.of R R)).X n) :=
  let : CWComplex (p ⁻¹' (univ : Set B)) := hG.preimageCW
  { carrier := { φ | ∀ c ∈ Y.sub.I n, cochainEvalBasis R (p ⁻¹' (univ : Set B)) n φ c = 0 }
    zero_mem' := fun _ _ ↦ rfl
    add_mem' := fun h₁ h₂ c hc ↦ by simp only [cochainEvalBasis_add, h₁ c hc, h₂ c hc, add_zero]
    smul_mem' := fun r _ h c hc ↦ by simp only [cochainEvalBasis_smul, h c hc, smul_zero] }

private lemma cofiniteCochainSubmodule_mono [T2Space E] {Y₁ Y₂ : hG.CofiniteSubcomplex}
    (h : Y₁ ≤ Y₂) (n : ℕ) :
    cofiniteCochainSubmodule hG R Y₁ n ≤ cofiniteCochainSubmodule hG R Y₂ n := by
  let : CWComplex (p ⁻¹' (univ : Set B)) := hG.preimageCW
  exact fun φ hφ c hc ↦ hφ c (RelCWComplex.Subcomplex.le_iff_I_subset.1 h n hc)

private def cellularChainToRel [T2Space E] (Y : hG.CofiniteSubcomplex) :
    hG.preimageChainComplex R ⟶ hG.relChainComplex R Y :=
  let : CWComplex (p ⁻¹' (univ : Set B)) := hG.preimageCW
  cellularChainComplexMap (D := ∅) (E := (Y.sub : Set E)) (p ⁻¹' (univ : Set B))
    (relCarrier hG Y) (isCellular_toRelCarrier hG Y) (ModuleCat.of R R)

private def cellularCochainFromRel [T2Space E] (Y : hG.CofiniteSubcomplex) :
    ((hG.relChainComplex R Y).linearYonedaObj R (ModuleCat.of R R)) ⟶
      ((hG.preimageChainComplex R).linearYonedaObj R (ModuleCat.of R R)) :=
  (TauCeti.ChainComplex.linearYonedaFunctor R (ModuleCat.of R R)).map
    (Opposite.op (cellularChainToRel hG R Y))

private lemma cellularCochainFromRel_apply_basis [T2Space E] (Y : hG.CofiniteSubcomplex) (n : ℕ)
    (ψ : ((hG.relChainComplex R Y).linearYonedaObj R (ModuleCat.of R R)).X n)
    (c : @cell E _ (p ⁻¹' (univ : Set B)) ∅ hG.preimageRelCW n) :
    let : CWComplex (p ⁻¹' (univ : Set B)) := hG.preimageCW
    cochainEvalBasis R (D := ∅) (p ⁻¹' (univ : Set B)) n ((cellularCochainFromRel hG R Y).f n ψ) c =
      @dite _ (c ∈ Y.sub.I n) (Classical.propDecidable _) (fun _ ↦ 0)
        (fun hc ↦ cochainEvalBasis R (D := (Y.sub : Set E)) (relCarrier hG Y) n ψ
          ((relCarrierCellEquiv hG Y n).symm ⟨c, hc⟩)) := by
  classical
  dsimp only
  let : CWComplex (p ⁻¹' (univ : Set B)) := hG.preimageCW
  let ψ' : (cellularChainComplex (D := (Y.sub : Set E)) (relCarrier hG Y)
      (ModuleCat.of R R)).X n ⟶ ModuleCat.of R R := ψ
  change ψ' ((cellularChainToRel hG R Y).f n
    (eqToHom (cellularChainComplex_X (D := ∅) (p ⁻¹' (univ : Set B))
      (ModuleCat.of R R) n).symm (cellularChainBasis (D := ∅) (p ⁻¹' (univ : Set B)) R n c))) = _
  rw [cellularChainToRel, cellularChainComplexMap_f]
  simp only [← ConcreteCategory.comp_apply, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]
  split_ifs with hc
  · rw [ConcreteCategory.comp_apply, cellularChainGroupMap_toRelCarrier_of_mem hG R Y n hc,
      map_zero]
  · rw [ConcreteCategory.comp_apply, cellularChainGroupMap_toRelCarrier_of_notMem hG R Y n hc]
    rfl

private lemma mem_cofiniteCochainSubmodule_pullback [T2Space E] (Y : hG.CofiniteSubcomplex)
    (n : ℕ) (ψ : ((hG.relChainComplex R Y).linearYonedaObj R (ModuleCat.of R R)).X n) :
    ((cellularCochainFromRel hG R Y).f n ψ) ∈ cofiniteCochainSubmodule hG R Y n := by
  let : CWComplex (p ⁻¹' (univ : Set B)) := hG.preimageCW
  exact fun c hc ↦ by classical
    change cochainEvalBasis R (D := ∅) (p ⁻¹' (univ : Set B)) n _ c = 0
    rw [cellularCochainFromRel_apply_basis, dite_eq_left hc]

private def cofiniteCochainPullbackEquiv [T2Space E] (Y : hG.CofiniteSubcomplex) (n : ℕ) :
    ((hG.relChainComplex R Y).linearYonedaObj R (ModuleCat.of R R)).X n ≃ₗ[R]
      cofiniteCochainSubmodule hG R Y n :=
  let : CWComplex (p ⁻¹' (univ : Set B)) := hG.preimageCW
  let bY := cellularChainBasis (D := (Y.sub : Set E)) (relCarrier hG Y) R n
  LinearEquiv.ofBijective
    { toFun := fun ψ ↦ ⟨(cellularCochainFromRel hG R Y).f n ψ,
        mem_cofiniteCochainSubmodule_pullback hG R Y n ψ⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
    ⟨fun ψ₁ ψ₂ h ↦ cochainEvalBasis_ext R (D := (Y.sub : Set E)) (relCarrier hG Y) n fun c ↦ by
        have hv := congrArg (fun φ ↦ cochainEvalBasis R (D := ∅) (p ⁻¹' (univ : Set B)) n φ.val
          (relCarrierCellEquiv hG Y n c).val) h
        classical
        change cochainEvalBasis R (D := ∅) (p ⁻¹' (univ : Set B)) n
            ((cellularCochainFromRel hG R Y).f n ψ₁) (relCarrierCellEquiv hG Y n c).val =
          cochainEvalBasis R (D := ∅) (p ⁻¹' (univ : Set B)) n
            ((cellularCochainFromRel hG R Y).f n ψ₂) (relCarrierCellEquiv hG Y n c).val at hv
        rw [cellularCochainFromRel_apply_basis, cellularCochainFromRel_apply_basis,
          dite_eq_right (relCarrierCellEquiv hG Y n c).property,
          dite_eq_right (relCarrierCellEquiv hG Y n c).property,
          Equiv.symm_apply_apply] at hv
        exact hv,
      fun ⟨φ, hφ⟩ ↦ by
        let ψ₀ : ↥(cellularChainGroup (D := (Y.sub : Set E)) (relCarrier hG Y)
            (ModuleCat.of R R) n) →ₗ[R] R :=
          bY.constr R fun c ↦ cochainEvalBasis R (D := ∅) (p ⁻¹' (univ : Set B)) n φ
            (relCarrierCellEquiv hG Y n c).val
        let ψ : ((cellularChainComplex (D := (Y.sub : Set E)) (relCarrier hG Y)
            (ModuleCat.of R R)).linearYonedaObj R (ModuleCat.of R R)).X n :=
          eqToHom (cellularChainComplex_X (D := (Y.sub : Set E)) (relCarrier hG Y)
            (ModuleCat.of R R) n) ≫ ModuleCat.ofHom ψ₀
        refine ⟨ψ, Subtype.ext <| cochainEvalBasis_ext R (D := ∅) (p ⁻¹' (univ : Set B)) n
          fun c ↦ ?_⟩
        classical
        change cochainEvalBasis R (D := ∅) (p ⁻¹' (univ : Set B)) n
          ((cellularCochainFromRel hG R Y).f n ψ) c = _
        rw [cellularCochainFromRel_apply_basis]
        split_ifs with hc
        · exact (hφ c hc).symm
        · dsimp only [cochainEvalBasis, ψ]
          rw [← ConcreteCategory.comp_apply]
          erw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
          change ψ₀ (bY ((relCarrierCellEquiv hG Y n).symm ⟨c, hc⟩)) = _
          refine (bY.constr_basis R (fun d ↦ cochainEvalBasis R (D := ∅)
            (p ⁻¹' (univ : Set B)) n φ (relCarrierCellEquiv hG Y n d).val)
            ((relCarrierCellEquiv hG Y n).symm ⟨c, hc⟩)).trans ?_
          rw [Equiv.apply_symm_apply]
          rfl⟩

private lemma d_mem_cofiniteCochainSubmodule [T2Space E] (Y : hG.CofiniteSubcomplex) (n : ℕ)
    {φ : ((hG.preimageChainComplex R).linearYonedaObj R (ModuleCat.of R R)).X n}
    (hφ : φ ∈ cofiniteCochainSubmodule hG R Y n) :
    ((hG.preimageChainComplex R).linearYonedaObj R (ModuleCat.of R R)).d n (n + 1) φ ∈
      cofiniteCochainSubmodule hG R Y (n + 1) := by
  obtain ⟨ψ, hψ⟩ := (cofiniteCochainPullbackEquiv hG R Y n).surjective ⟨φ, hφ⟩
  have hφ_eq : φ = (cellularCochainFromRel hG R Y).f n ψ := congrArg Subtype.val hψ.symm
  rw [hφ_eq, ← ConcreteCategory.comp_apply]
  have hcomm := ConcreteCategory.congr_hom ((cellularCochainFromRel hG R Y).comm n (n + 1)) ψ
  change ((cellularCochainFromRel hG R Y).f n ≫
      ((hG.preimageChainComplex R).linearYonedaObj R (ModuleCat.of R R)).d n (n + 1)) ψ =
    (((hG.relChainComplex R Y).linearYonedaObj R (ModuleCat.of R R)).d n (n + 1) ≫
      (cellularCochainFromRel hG R Y).f (n + 1)) ψ at hcomm
  rw [hcomm, ConcreteCategory.comp_apply]
  exact mem_cofiniteCochainSubmodule_pullback hG R Y (n + 1) _

private def cofiniteCochainDiagram [T2Space E] (Y : hG.CofiniteSubcomplex) :
    CochainComplex (ModuleCat.{w} R) ℕ :=
  let K := (hG.preimageChainComplex R).linearYonedaObj R (ModuleCat.of R R)
  { X := fun n ↦ ModuleCat.of R (cofiniteCochainSubmodule hG R Y n)
    d := fun i j ↦ if h : i + 1 = j then
      ModuleCat.ofHom
        { toFun := fun φ ↦ ⟨K.d i j φ.val, by
            subst h; exact d_mem_cofiniteCochainSubmodule hG R Y i φ.property⟩
          map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
    else 0
    shape := fun _ _ hij ↦ by simp only [ComplexShape.up_Rel] at hij; exact dite_eq_right hij
    d_comp_d' := fun i _ _ hij hjk ↦ by
      simp only [ComplexShape.up_Rel] at hij hjk; subst hij hjk
      refine ModuleCat.hom_ext <| LinearMap.ext fun φ ↦ Subtype.ext ?_
      dsimp only
      rw [dite_eq_left rfl, dite_eq_left rfl]
      change K.d (i + 1) (i + 2) (K.d i (i + 1) φ.val) = 0
      rw [← ConcreteCategory.comp_apply, K.d_comp_d]
      rfl }

private def cofiniteCochainInclusion [T2Space E] {Y₁ Y₂ : hG.CofiniteSubcomplex} (h : Y₁ ≤ Y₂) :
    cofiniteCochainDiagram hG R Y₁ ⟶ cofiniteCochainDiagram hG R Y₂ where
  f n := ModuleCat.ofHom (Submodule.inclusion (cofiniteCochainSubmodule_mono hG R h n))
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij; subst hij
    ext φ; dsimp only [cofiniteCochainDiagram]
    rw [dite_eq_left rfl, dite_eq_left rfl]
    rfl

private def cofiniteSubcomplexFunctor [T2Space E] :
    hG.CofiniteSubcomplex ⥤ CochainComplex (ModuleCat.{w} R) ℕ where
  obj Y := cofiniteCochainDiagram hG R Y
  map h := cofiniteCochainInclusion hG R h.le
  map_id _ := HomologicalComplex.hom_ext _ _ fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl
  map_comp _ _ :=
    HomologicalComplex.hom_ext _ _ fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl

private def relCochainIsoCofinite [T2Space E] (Y : hG.CofiniteSubcomplex) :
    ((hG.relChainComplex R Y).linearYonedaObj R (ModuleCat.of R R)) ≅
      cofiniteCochainDiagram hG R Y :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (cofiniteCochainPullbackEquiv hG R Y n).toModuleIso)
    (fun i _ hij ↦ by
      simp only [ComplexShape.up_Rel] at hij; subst hij; ext ψ
      dsimp only [cofiniteCochainDiagram, cofiniteCochainPullbackEquiv]
      rw [dite_eq_left rfl]
      exact Subtype.ext (ConcreteCategory.congr_hom
        ((cellularCochainFromRel hG R Y).comm i (i + 1)) ψ))

private lemma relCochainIsoCofinite_naturality [T2Space E] {Y₁ Y₂ : hG.CofiniteSubcomplex}
    (h : Y₁ ≤ Y₂) :
    (TauCeti.ChainComplex.linearYonedaFunctor R (ModuleCat.of R R)).map
        (cellularChainComplexMap (D := (Y₂.sub : Set E)) (E := (Y₁.sub : Set E))
          (relCarrier hG Y₂) (relCarrier hG Y₁)
          (isCellular_relCarrier_of_le hG h) (ModuleCat.of R R)).op ≫
        (relCochainIsoCofinite hG R Y₂).hom =
      (relCochainIsoCofinite hG R Y₁).hom ≫ cofiniteCochainInclusion hG R h := by
  let : CWComplex (p ⁻¹' (univ : Set B)) := hG.preimageCW
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext <| LinearMap.ext fun ψ ↦
    Subtype.ext ?_
  have hcomp : cellularChainToRel hG R Y₁ =
      cellularChainToRel hG R Y₂ ≫
        cellularChainComplexMap (D := (Y₂.sub : Set E)) (E := (Y₁.sub : Set E))
          (relCarrier hG Y₂) (relCarrier hG Y₁) (isCellular_relCarrier_of_le hG h)
          (ModuleCat.of R R) := by
    dsimp only [cellularChainToRel]
    exact cellularChainComplexMap_comp (D := (∅ : Set E))
      (E := (Y₂.sub : Set E)) (F := (Y₁.sub : Set E)) (p ⁻¹' (univ : Set B))
      (relCarrier hG Y₂) (isCellular_toRelCarrier hG Y₂) (relCarrier hG Y₁)
      (isCellular_relCarrier_of_le hG h) (ModuleCat.of R R)
  have hfun := congrArg
    (fun g ↦ ((TauCeti.ChainComplex.linearYonedaFunctor R (ModuleCat.of R R)).map g.op).f n ψ)
    hcomp
  rw [op_comp, Functor.map_comp, HomologicalComplex.comp_f, ConcreteCategory.comp_apply] at hfun
  exact hfun.symm

end CellularCofinite

/-! ### 2. Compactly supported cochains and `Hom_G(C_*^{cell}(E), R[G])` -/

section EquivariantCochains

variable {E B : Type w} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
  {G : Type w} [Group G] [MulAction G E] (hG : IsQuotientCoveringMap p G)
  [T2Space B] [CWComplex (@Set.univ B)]
  (R : Type w) [CommRing R]

private instance instIsDirectedOrderCofiniteSubcomplex :
    IsDirectedOrder hG.CofiniteSubcomplex where
  directed Y₁ Y₂ := ⟨hG.cofiniteInter Y₁ Y₂,
    hG.left_le_cofiniteInter Y₁ Y₂, hG.right_le_cofiniteInter Y₁ Y₂⟩

private def finSupportCochainSubmodule [T2Space E] (n : ℕ) :
    Submodule R (((hG.preimageChainComplex R).linearYonedaObj R (ModuleCat.of R R)).X n) :=
  let : CWComplex (p ⁻¹' (univ : Set B)) := hG.preimageCW
  { carrier := { φ | {c : cell (p ⁻¹' (univ : Set B)) n |
      cochainEvalBasis R (p ⁻¹' (univ : Set B)) n φ c ≠ 0}.Finite }
    zero_mem' := by
      simp only [Set.mem_ofPred_eq, cochainEvalBasis_zero, ne_eq, not_true_eq_false,
        Set.ofPred_false, Set.finite_empty]
    add_mem' := fun {φ₁ φ₂} h₁ h₂ ↦ (h₁.union h₂).subset fun c hc ↦ by
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
      exact hc (by simp only [cochainEvalBasis_add, hnot.1, hnot.2, add_zero])
    smul_mem' := fun r {φ} h ↦ h.subset fun c hc h0 ↦
      hc (by simp only [cochainEvalBasis_smul, h0, smul_zero]) }

private lemma iSup_cofiniteCochainSubmodule [RelCWComplex.Finite (@Set.univ B)] [T2Space E]
    (n : ℕ) :
    ⨆ Y : hG.CofiniteSubcomplex, cofiniteCochainSubmodule hG R Y n =
      finSupportCochainSubmodule hG R n := by
  let : CWComplex (p ⁻¹' (univ : Set B)) := hG.preimageCW
  refine le_antisymm (iSup_le fun Y φ hφ ↦ (Y.finite_compl n).subset fun c hc hmem ↦
      hc (hφ c hmem)) ?_
  intro φ hφ
  let F : Set (cell (p ⁻¹' (univ : Set B)) n) :=
    {c | cochainEvalBasis R (p ⁻¹' (univ : Set B)) n φ c ≠ 0}
  have hF : F.Finite := hφ
  let K : Set E := ⋃ c ∈ F, closedCell (C := p ⁻¹' (univ : Set B)) n c
  have hK : IsCompact K := hF.isCompact_biUnion fun c _ ↦ isCompact_closedCell
  let Y := hG.cofiniteSubcomplexOfCompact ⟨K, hK⟩
  refine Submodule.mem_iSup_of_mem Y (show φ ∈ cofiniteCochainSubmodule hG R Y n from fun c hc ↦ ?_)
  by_contra hne
  obtain ⟨x, hx⟩ := openCell_nonempty (C := p ⁻¹' (univ : Set B)) n c
  exact hG.cofiniteSubcomplexOfCompact_subset_compl ⟨K, hK⟩ (Y.sub.openCell_subset_of_mem hc hx)
    (Set.mem_iUnion₂.mpr ⟨c, hne, openCell_subset_closedCell n c hx⟩)

private def finSupportCochainComplex [RelCWComplex.Finite (@Set.univ B)] [T2Space E] :
    CochainComplex (ModuleCat.{w} R) ℕ :=
  let : CWComplex (p ⁻¹' (univ : Set B)) := hG.preimageCW
  let K := (cellularChainComplex (p ⁻¹' (univ : Set B)) (ModuleCat.of R R)).linearYonedaObj
    R (ModuleCat.of R R)
  { X := fun n ↦ ModuleCat.of R (finSupportCochainSubmodule hG R n)
    d := fun i j ↦ if h : i + 1 = j then
      ModuleCat.ofHom
        { toFun := fun φ ↦ ⟨K.d i j φ.val, by
            subst h
            have hmem : φ.val ∈ ⨆ Y : hG.CofiniteSubcomplex, cofiniteCochainSubmodule hG R Y i :=
              (iSup_cofiniteCochainSubmodule hG R i).symm ▸ φ.property
            obtain ⟨Y, hY⟩ := Submodule.mem_iSup_of_directed _
              (fun Y₁ Y₂ ↦ ⟨hG.cofiniteInter Y₁ Y₂,
                cofiniteCochainSubmodule_mono hG R (hG.left_le_cofiniteInter Y₁ Y₂) i,
                cofiniteCochainSubmodule_mono hG R (hG.right_le_cofiniteInter Y₁ Y₂) i⟩) |>.mp hmem
            rw [← iSup_cofiniteCochainSubmodule hG R (i + 1)]
            exact Submodule.mem_iSup_of_mem Y (d_mem_cofiniteCochainSubmodule hG R Y i hY)⟩
          map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
    else 0
    shape := fun _ _ hij ↦ by simp only [ComplexShape.up_Rel] at hij; exact dite_eq_right hij
    d_comp_d' := fun i _ _ hij hjk ↦ by
      simp only [ComplexShape.up_Rel] at hij hjk; subst hij hjk
      refine ModuleCat.hom_ext <| LinearMap.ext fun φ ↦ Subtype.ext ?_
      dsimp only
      rw [dite_eq_left rfl, dite_eq_left rfl]
      change K.d (i + 1) (i + 2) (K.d i (i + 1) φ.val) = 0
      rw [← ConcreteCategory.comp_apply, K.d_comp_d]
      rfl }

private def colimitCofiniteCochainIsoFinSupport [RelCWComplex.Finite (@Set.univ B)] [T2Space E] :
    colimit (cofiniteSubcomplexFunctor hG R) ≅ finSupportCochainComplex hG R :=
  let hc : Cocone (cofiniteSubcomplexFunctor hG R) :=
    { pt := finSupportCochainComplex hG R
      ι :=
        { app := fun Y ↦
            { f := fun n ↦ ModuleCat.ofHom (Submodule.inclusion
                ((le_iSup (fun Y' ↦ cofiniteCochainSubmodule hG R Y' n) Y).trans
                  (iSup_cofiniteCochainSubmodule hG R n).le))
              comm' := fun i j hij ↦ by
                simp only [ComplexShape.up_Rel] at hij; subst hij
                dsimp only [cofiniteSubcomplexFunctor, cofiniteCochainDiagram,
                  finSupportCochainComplex, Functor.const_obj_obj]
                rw [dite_eq_left rfl, dite_eq_left rfl]
                exact ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ Subtype.ext rfl }
          naturality := fun _ _ _ ↦ HomologicalComplex.hom_ext _ _ fun _ ↦
            ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl } }
  have hisColim : IsColimit hc :=
    HomologicalComplex.isColimitOfEval (cofiniteSubcomplexFunctor hG R) hc fun n ↦ by
      let K := fun Y ↦ cofiniteCochainSubmodule hG R Y n
      have hK : Monotone K := fun _ _ h ↦ cofiniteCochainSubmodule_mono hG R h n
      let T := finSupportCochainSubmodule hG R n
      have hT : ⨆ Y, K Y = T := iSup_cofiniteCochainSubmodule hG R n
      let α : (cofiniteSubcomplexFunctor hG R ⋙
          HomologicalComplex.eval (ModuleCat.{w} R) (ComplexShape.up ℕ) n) ≅
          TauCeti.ModuleCat.submoduleFunctor K hK :=
        NatIso.ofComponents (fun Y ↦ by
          dsimp only [Functor.comp_obj, HomologicalComplex.eval_obj, cofiniteSubcomplexFunctor,
            cofiniteCochainDiagram]
          exact eqToIso (TauCeti.ModuleCat.submoduleFunctor_obj K hK Y).symm)
          (fun {Y₁ Y₂} f ↦ by
            dsimp only [Functor.comp_obj, Functor.comp_map, HomologicalComplex.eval_obj,
              HomologicalComplex.eval_map, cofiniteSubcomplexFunctor, cofiniteCochainDiagram,
              cofiniteCochainInclusion]
            have hm := TauCeti.ModuleCat.submoduleFunctor_map K hK f
            have hm' := congrArg
              (· ≫ eqToHom (TauCeti.ModuleCat.submoduleFunctor_obj K hK Y₂).symm) hm
            simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at hm'
            exact hm'.symm)
      refine IsColimit.ofIsoColimit ((IsColimit.precomposeHomEquiv α
        (TauCeti.ModuleCat.submoduleCocone K hK T hT)).symm
        (TauCeti.ModuleCat.submoduleCoconeIsColimit K hK T hT)) ?_
      refine Cocone.ext (eqToIso (TauCeti.ModuleCat.submoduleCocone_pt K hK T hT)) fun Y ↦ ?_
      change eqToHom (TauCeti.ModuleCat.submoduleFunctor_obj K hK Y).symm ≫
          (TauCeti.ModuleCat.submoduleCocone K hK T hT).ι.app Y ≫
        eqToHom (TauCeti.ModuleCat.submoduleCocone_pt K hK T hT) =
        ModuleCat.ofHom (Submodule.inclusion ((le_iSup K Y).trans hT.le))
      exact TauCeti.ModuleCat.submoduleCocone_ι_app K hK T hT Y
  (colimit.isColimit _).coconePointUniqueUpToIso hisColim

private def evalOneLinear : (Rep.free R G Unit).V →ₗ[R] R where
  toFun x := (x ()).coeff 1
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

private lemma free_rho_single_apply (g h : G) (a : MonoidAlgebra R G) :
    ((Rep.free R G Unit).ρ g (Finsupp.single () a) ()).coeff h = a.coeff (g⁻¹ * h) := by
  classical
  change (Representation.finsupp (Representation.leftRegular R G) Unit g
    (Finsupp.single () a) ()).coeff h = _
  rw [Representation.finsupp_single, Finsupp.single_eq_same]
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a₁ a₂ ha₁ ha₂ => simp [map_add, ha₁, ha₂]
  | single k r =>
    simp only [Representation.ofMulAction_single, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, smul_eq_mul, inv_mul_eq_iff_eq_mul]

private lemma evalOneLinear_rho (g : G) (x : (Rep.free R G Unit).V) :
    evalOneLinear (G := G) R ((Rep.free R G Unit).ρ g x) = (x ()).coeff g⁻¹ := by
  conv_lhs => rw [Finsupp.unique_single x]
  exact (free_rho_single_apply (R := R) g 1 (x ())).trans (by simp)

private lemma injective_smul_inv_cell (n : ℕ)
    (c : @cell E _ (p ⁻¹' (univ : Set B)) ∅ hG.preimageRelCW n) :
    let : CWComplex (p ⁻¹' (univ : Set B)) := hG.preimageCW
    let : MulAction G (cell (p ⁻¹' (univ : Set B)) n) := cellPreimageMulAction (univ : Set B) hG n
    Function.Injective (fun g : G ↦ g⁻¹ • c) := by
  dsimp only
  let : CWComplex (p ⁻¹' (univ : Set B)) := hG.preimageCW
  let : MulAction G (cell (p ⁻¹' (univ : Set B)) n) := cellPreimageMulAction (univ : Set B) hG n
  let : IsCancelSMul G (cell (p ⁻¹' (univ : Set B)) n) :=
    isCancelSMul_cellPreimage (univ : Set B) hG (n := n)
  intro g₁ g₂ h
  exact inv_injective (IsCancelSMul.right_cancel g₁⁻¹ g₂⁻¹ c h)

private lemma intertwining_evalOneLinear [T2Space E] (n : ℕ)
    (Ψ : Rep.of (cellularChainRepresentation (univ : Set B) hG R n) ⟶ Rep.free R G Unit)
    (g : G) (c : @cell E _ (p ⁻¹' (univ : Set B)) ∅ hG.preimageRelCW n) :
    let : CWComplex (p ⁻¹' (univ : Set B)) := hG.preimageCW
    let : MulAction G (cell (p ⁻¹' (univ : Set B)) n) := cellPreimageMulAction (univ : Set B) hG n
    evalOneLinear (G := G) R (Ψ.hom (cellularChainBasis (p ⁻¹' (univ : Set B)) R n (g • c))) =
      (Ψ.hom (cellularChainBasis (p ⁻¹' (univ : Set B)) R n c) ()).coeff g⁻¹ := by
  dsimp only
  let : CWComplex (p ⁻¹' (univ : Set B)) := hG.preimageCW
  let : MulAction G (cell (p ⁻¹' (univ : Set B)) n) := cellPreimageMulAction (univ : Set B) hG n
  rw [← cellularChainRepresentation_cellularChainBasis (univ : Set B) hG R g c]
  have hinter := LinearMap.congr_fun (Ψ.hom.isIntertwining' g)
    (cellularChainBasis (p ⁻¹' (univ : Set B)) R n c)
  change evalOneLinear (G := G) R
    ((Ψ.hom.toLinearMap.comp ((Rep.of (cellularChainRepresentation (univ : Set B) hG R n)).ρ g))
      (cellularChainBasis (p ⁻¹' (univ : Set B)) R n c)) = _
  rw [hinter, LinearMap.comp_apply]
  exact evalOneLinear_rho (R := R) g _

private def equivariantCochainToFun [RelCWComplex.Finite (@Set.univ B)] [T2Space E] (n : ℕ) :
    ((cellularChainComplexRep (univ : Set B) hG R).X n ⟶ Rep.free R G Unit) →ₗ[R]
      finSupportCochainSubmodule hG R n :=
  let : CWComplex (p ⁻¹' (univ : Set B)) := hG.preimageCW
  let : MulAction G (cell (p ⁻¹' (univ : Set B)) n) := cellPreimageMulAction (univ : Set B) hG n
  let b := cellularChainBasis (p ⁻¹' (univ : Set B)) R n
  let eRep : Rep.of (cellularChainRepresentation (univ : Set B) hG R n) ≅
      (cellularChainComplexRep (univ : Set B) hG R).X n :=
    eqToIso (cellularChainComplexRep_X (univ : Set B) hG R n).symm
  let eChain : (cellularChainComplex (p ⁻¹' (univ : Set B)) (ModuleCat.of R R)).X n ≅
      (cellularChainGroup (p ⁻¹' (univ : Set B)) (ModuleCat.of R R) n : ModuleCat.{w} R) :=
    eqToIso (cellularChainComplex_X (p ⁻¹' (univ : Set B)) (ModuleCat.of R R) n)
  let : _root_.Finite (cell (univ : Set B) n) :=
    RelCWComplex.FiniteType.finite_cell (C := (univ : Set B)) (D := ∅) n
  let s := fun i : cell (univ : Set B) n ↦
    (exists_cellPreimageEquiv_fst_eq (univ : Set B) hG.isCoveringMap hG.surjective
      (n := n) i).choose
  have hs : ∀ i : cell (univ : Set B) n,
      (cellPreimageEquiv (univ : Set B) hG.isCoveringMap n (s i)).1 = i := fun i ↦
    (exists_cellPreimageEquiv_fst_eq (univ : Set B) hG.isCoveringMap hG.surjective
      (n := n) i).choose_spec
  { toFun := fun Φ ↦
      ⟨eChain.hom ≫ ModuleCat.ofHom ((evalOneLinear (G := G) R).comp
          (eRep.hom ≫ Φ).hom.toLinearMap), by
        let Ψ := eRep.hom ≫ Φ
        let S_im := (Set.finite_univ : (Set.univ : Set (cell (univ : Set B) n)).Finite).sigma
          fun i _ ↦ (Ψ.hom (b (s i)) ()).coeff.support.finite_toSet
        refine (S_im.image fun p ↦ p.2⁻¹ • s p.1).subset fun c hc ↦ ?_
        let i := (cellPreimageEquiv (univ : Set B) hG.isCoveringMap n c).1
        obtain ⟨g, hg⟩ := (exists_smul_eq_iff_cellPreimageEquiv_fst_eq (univ : Set B) hG
          (s i) c).2 (hs i)
        refine ⟨⟨i, g⁻¹⟩, ⟨trivial, Finsupp.mem_support_iff.mpr fun h0 ↦ hc ?_⟩,
          by simpa only [inv_inv] using hg⟩
        change evalOneLinear (G := G) R (Ψ.hom (eChain.hom (eChain.inv (b c)))) = 0
        rw [eChain.inv_hom_id_apply, ← hg]
        exact (intertwining_evalOneLinear hG R n Ψ g (s i)).trans h0⟩
    map_add' := fun Φ₁ Φ₂ ↦ Subtype.ext <| cochainEvalBasis_ext R (p ⁻¹' (univ : Set B)) n
      fun c ↦ by
        change evalOneLinear (G := G) R
            ((eRep.hom ≫ (Φ₁ + Φ₂)).hom (eChain.hom (eChain.inv (b c)))) =
          evalOneLinear (G := G) R ((eRep.hom ≫ Φ₁).hom (eChain.hom (eChain.inv (b c)))) +
            evalOneLinear (G := G) R ((eRep.hom ≫ Φ₂).hom (eChain.hom (eChain.inv (b c))))
        simp only [Preadditive.comp_add]
        change evalOneLinear (G := G) R
          ((eRep.hom ≫ Φ₁).hom (eChain.hom (eChain.inv (b c))) +
            (eRep.hom ≫ Φ₂).hom (eChain.hom (eChain.inv (b c)))) = _
        rw [map_add]
    map_smul' := fun r Φ ↦ Subtype.ext <| cochainEvalBasis_ext R (p ⁻¹' (univ : Set B)) n
      fun c ↦ by
        simp only [RingHom.id_apply]
        change evalOneLinear (G := G) R
            ((eRep.hom ≫ (r • Φ)).hom (eChain.hom (eChain.inv (b c)))) =
          r • evalOneLinear (G := G) R ((eRep.hom ≫ Φ).hom (eChain.hom (eChain.inv (b c))))
        simp only [CategoryTheory.Linear.comp_smul]
        change evalOneLinear (G := G) R
          (r • (eRep.hom ≫ Φ).hom (eChain.hom (eChain.inv (b c)))) = _
        rw [map_smul] }

private def equivariantCochainComponentIso [RelCWComplex.Finite (@Set.univ B)] [T2Space E]
    (n : ℕ) :
    ((cellularChainComplexRep (univ : Set B) hG R).linearYonedaObj R (Rep.free R G Unit)).X n ≅
      (finSupportCochainComplex hG R).X n := by
  let : CWComplex (p ⁻¹' (univ : Set B)) := hG.preimageCW
  let : MulAction G (cell (p ⁻¹' (univ : Set B)) n) := cellPreimageMulAction (univ : Set B) hG n
  let b := cellularChainBasis (p ⁻¹' (univ : Set B)) R n
  let eRep : Rep.of (cellularChainRepresentation (univ : Set B) hG R n) ≅
      (cellularChainComplexRep (univ : Set B) hG R).X n :=
    eqToIso (cellularChainComplexRep_X (univ : Set B) hG R n).symm
  let eChain : (cellularChainComplex (p ⁻¹' (univ : Set B)) (ModuleCat.of R R)).X n ≅
      (cellularChainGroup (p ⁻¹' (univ : Set B)) (ModuleCat.of R R) n : ModuleCat.{w} R) :=
    eqToIso (cellularChainComplex_X (p ⁻¹' (univ : Set B)) (ModuleCat.of R R) n)
  refine LinearEquiv.toModuleIso (LinearEquiv.ofBijective (equivariantCochainToFun hG R n) ⟨?_, ?_⟩)
  · intro Φ₁ Φ₂ h
    apply (cancel_epi eRep.hom).1
    refine Rep.hom_ext <| Representation.IntertwiningMap.ext <| b.ext fun c ↦
      Finsupp.ext fun u ↦ ?_
    rcases u with ⟨⟩
    refine (show Function.Injective (MonoidAlgebra.coeff (R := R) (M := G)) from
      fun ⟨_⟩ ⟨_⟩ h ↦ congrArg _ h) (Finsupp.ext fun g ↦ ?_)
    have hval := congrArg (fun φ ↦ cochainEvalBasis R (p ⁻¹' (univ : Set B)) n φ.val (g⁻¹ • c)) h
    have heval : ∀ Φ : (cellularChainComplexRep (univ : Set B) hG R).X n ⟶ Rep.free R G Unit,
        cochainEvalBasis R (p ⁻¹' (univ : Set B)) n (equivariantCochainToFun hG R n Φ).val
            (g⁻¹ • c) =
          ((eRep.hom ≫ Φ).hom (b c) ()).coeff g := fun Φ ↦ by
      change evalOneLinear (G := G) R ((eRep.hom ≫ Φ).hom
        (eChain.hom (eChain.inv (b (g⁻¹ • c))))) = _
      rw [eChain.inv_hom_id_apply]
      simpa only [inv_inv] using intertwining_evalOneLinear hG R n (eRep.hom ≫ Φ) g⁻¹ c
    rw [heval Φ₁, heval Φ₂] at hval
    exact hval
  · rintro ⟨φ, hφ⟩
    have hφ' : {c : cell (p ⁻¹' (univ : Set B)) n |
        cochainEvalBasis R (p ⁻¹' (univ : Set B)) n φ c ≠ 0}.Finite := hφ
    let f_lin : (cellularChainGroup (p ⁻¹' (univ : Set B)) (ModuleCat.of R R) n :
        ModuleCat.{w} R) →ₗ[R] (Rep.free R G Unit).V :=
      b.constr R fun c ↦ Finsupp.single ()
        (MonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite
          (fun g : G ↦ cochainEvalBasis R (p ⁻¹' (univ : Set B)) n φ (g⁻¹ • c))
          (hφ'.preimage (injective_smul_inv_cell hG n c).injOn)))
    have hf_inter : ∀ g : G, f_lin.comp (cellularChainRepresentation (univ : Set B) hG R n g) =
        ((Rep.free R G Unit).ρ g).comp f_lin := fun g ↦ b.ext fun c ↦ by
      rw [LinearMap.comp_apply, cellularChainRepresentation_cellularChainBasis,
        LinearMap.comp_apply]
      change f_lin (b (g • c)) = (Rep.free R G Unit).ρ g (f_lin (b c))
      rw [b.constr_basis, b.constr_basis]
      refine Finsupp.ext fun u ↦ ?_
      rcases u with ⟨⟩
      refine (show Function.Injective (MonoidAlgebra.coeff (R := R) (M := G)) from
        fun ⟨_⟩ ⟨_⟩ h ↦ congrArg _ h) (Finsupp.ext fun h ↦ ?_)
      rw [free_rho_single_apply, Finsupp.single_eq_same]
      change cochainEvalBasis R (p ⁻¹' (univ : Set B)) n φ (h⁻¹ • g • c) =
        cochainEvalBasis R (p ⁻¹' (univ : Set B)) n φ ((g⁻¹ * h)⁻¹ • c)
      rw [← mul_smul, mul_inv_rev, inv_inv]
    refine ⟨eRep.inv ≫ Rep.ofHom ⟨f_lin, hf_inter⟩,
      Subtype.ext <| cochainEvalBasis_ext R (p ⁻¹' (univ : Set B)) n fun c ↦ ?_⟩
    change evalOneLinear (G := G) R ((eRep.hom ≫ eRep.inv ≫ Rep.ofHom ⟨f_lin, hf_inter⟩).hom
      (eChain.hom (eChain.inv (b c)))) = _
    rw [← Category.assoc, eRep.hom_inv_id, Category.id_comp, eChain.inv_hom_id_apply]
    change ((f_lin (b c)) ()).coeff 1 = _
    rw [b.constr_basis, Finsupp.single_eq_same]
    change cochainEvalBasis R (p ⁻¹' (univ : Set B)) n φ (1⁻¹ • c) = _
    rw [inv_one, one_smul]

private lemma equivariantCochainComponentIso_hom_apply [RelCWComplex.Finite (@Set.univ B)]
    [T2Space E] (n : ℕ)
    (Φ : ((cellularChainComplexRep (univ : Set B) hG R).linearYonedaObj
      R (Rep.free R G Unit)).X n) :
    let : CWComplex (p ⁻¹' (univ : Set B)) := hG.preimageCW
    ((equivariantCochainComponentIso hG R n).hom Φ).val =
      eqToHom (cellularChainComplex_X (p ⁻¹' (univ : Set B)) (ModuleCat.of R R) n) ≫
        ModuleCat.ofHom ((evalOneLinear (G := G) R).comp
          (eqToHom (cellularChainComplexRep_X (univ : Set B) hG R n).symm ≫
            Φ).hom.toLinearMap) := rfl

private def equivariantCochainIsoFinSupport [RelCWComplex.Finite (@Set.univ B)] [T2Space E] :
    ((cellularChainComplexRep (univ : Set B) hG R).linearYonedaObj R (Rep.free R G Unit)) ≅
      finSupportCochainComplex hG R := by
  let : CWComplex (p ⁻¹' (univ : Set B)) := hG.preimageCW
  refine HomologicalComplex.Hom.isoOfComponents (equivariantCochainComponentIso hG R)
    fun i j hij ↦ ?_
  simp only [ComplexShape.up_Rel] at hij; subst hij; ext Φ
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  dsimp only [finSupportCochainComplex]
  rw [dite_eq_left rfl]
  refine Subtype.ext ?_
  change ((cellularChainComplex (p ⁻¹' (univ : Set B)) (ModuleCat.of R R)).linearYonedaObj
      R (ModuleCat.of R R) |>.d i (i + 1)) ((equivariantCochainComponentIso hG R i).hom Φ).val =
    ((equivariantCochainComponentIso hG R (i + 1)).hom
      (((cellularChainComplexRep (univ : Set B) hG R).linearYonedaObj
        R (Rep.free R G Unit)).d i (i + 1) Φ)).val
  rw [equivariantCochainComponentIso_hom_apply, equivariantCochainComponentIso_hom_apply]
  refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦ ?_
  let x₀ : (cellularChainGroup (p ⁻¹' (univ : Set B)) (ModuleCat.of R R) (i + 1) :
      ModuleCat.{w} R) :=
    eqToHom (cellularChainComplex_X (p ⁻¹' (univ : Set B)) (ModuleCat.of R R) (i + 1)) x
  change evalOneLinear (G := G) R
      ((eqToHom (cellularChainComplexRep_X (univ : Set B) hG R i).symm ≫ Φ).hom
        (eqToHom (cellularChainComplex_X (p ⁻¹' (univ : Set B)) (ModuleCat.of R R) i)
          ((cellularChainComplex (p ⁻¹' (univ : Set B)) (ModuleCat.of R R)).d (i + 1) i x))) =
    evalOneLinear (G := G) R
      ((eqToHom (cellularChainComplexRep_X (univ : Set B) hG R (i + 1)).symm ≫
        (cellularChainComplexRep (univ : Set B) hG R).d (i + 1) i ≫ Φ).hom x₀)
  rw [cellularChainComplexRep_d, cellularChainComplex_d]
  have hL : (eqToHom (cellularChainComplex_X (p ⁻¹' (univ : Set B)) (ModuleCat.of R R) i)
      ((eqToHom (cellularChainComplex_X (p ⁻¹' (univ : Set B)) (ModuleCat.of R R) (i + 1)) ≫
        cellularDifferential (p ⁻¹' (univ : Set B)) (ModuleCat.of R R) i ≫
        eqToHom (cellularChainComplex_X (p ⁻¹' (univ : Set B))
          (ModuleCat.of R R) i).symm) x)) =
      cellularDifferential (p ⁻¹' (univ : Set B)) (ModuleCat.of R R) i x₀ := by
    rw [← ConcreteCategory.comp_apply, Category.assoc, Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.comp_id]
    rfl
  let Φ' : (cellularChainComplexRep (univ : Set B) hG R).X i ⟶ Rep.free R G Unit := Φ
  have hR : (eqToHom (cellularChainComplexRep_X (univ : Set B) hG R (i + 1)).symm ≫
      (eqToHom (cellularChainComplexRep_X (univ : Set B) hG R (i + 1)) ≫
        cellularDifferentialRep (univ : Set B) hG R i ≫
        eqToHom (cellularChainComplexRep_X (univ : Set B) hG R i).symm) ≫ Φ') =
      cellularDifferentialRep (univ : Set B) hG R i ≫
        (eqToHom (cellularChainComplexRep_X (univ : Set B) hG R i).symm ≫ Φ') := by
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [hL, hR]
  change evalOneLinear (G := G) R
      ((eqToHom (cellularChainComplexRep_X (univ : Set B) hG R i).symm ≫ Φ').hom
        ((cellularDifferential (p ⁻¹' (univ : Set B)) (ModuleCat.of R R) i) x₀)) =
    evalOneLinear (G := G) R
      ((eqToHom (cellularChainComplexRep_X (univ : Set B) hG R i).symm ≫ Φ').hom
        ((cellularDifferentialRep (univ : Set B) hG R i).hom x₀))
  congr 2
  exact LinearMap.congr_fun
    (cellularDifferentialRep_hom_toLinearMap (univ : Set B) hG R i).symm x₀

end EquivariantCochains

/-! ### 3. Main isomorphism `H^i_c(E; R) ≅ H^i(G; R[G])` -/

section MainIso

variable {E B : Type w} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
  {G : Type w} [Group G] [MulAction G E] (hG : IsQuotientCoveringMap p G)
  [T2Space B] [CWComplex (@Set.univ B)] [RelCWComplex.Finite (@Set.univ B)]
  (R : Type w) [CommRing R]

/-- **Compactly supported cohomology of a contractible free CW cover**:
`H^i_c(E; R) ≅ H^i(G; R[G])` for any finite T2 CW complex `B`, contractible `G`-covering
`p : E → B`, and commutative ring `R`. -/
def compactSupportCohomologyIsoGroupCohomologyFree [ContractibleSpace E] (i : ℕ) :
    (TopCat.of E).compactSupportCohomology (ModuleCat.of R R) R (ModuleCat.of R R) i ≅
      groupCohomology (Rep.free R G Unit) i := by
  let : CWComplex (p ⁻¹' (univ : Set B)) := hG.preimageCW
  have : T2Space E := hG.isCoveringMap.t2Space
  have : ContractibleSpace (p ⁻¹' (univ : Set B)) :=
    ((Homeomorph.setCongr (Set.preimage_univ (f := p))).trans
      (Homeomorph.Set.univ E)).contractibleSpace
  let natDiag : hG.cofiniteCohomologyDiagram R i ≅
      (cofiniteSubcomplexFunctor hG R ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{w} R) (ComplexShape.up ℕ) i) :=
    NatIso.ofComponents (fun Y ↦
      let : RelCWComplex (relCarrier hG Y) (Y.sub : Set E) := relCarrierCW hG Y
      have : FiniteDimensional (D := (Y.sub : Set E)) (relCarrier hG Y) :=
        finiteDimensional_relCarrier hG Y
      (TopPair.singularCohomologyFunctor (ModuleCat.of R R) R (ModuleCat.of R R) i).mapIso
          (relComplexBasePairIso hG Y).op ≪≫
        (cellularSingularCohomologyIso (D := (Y.sub : Set E)) (relCarrier hG Y)
          R (ModuleCat.of R R) i).symm ≪≫
        (HomologicalComplex.homologyFunctor (ModuleCat.{w} R) (ComplexShape.up ℕ) i).mapIso
          (relCochainIsoCofinite hG R Y))
      (fun {Y₁ Y₂} h ↦ by
        let : RelCWComplex (relCarrier hG Y₂) (Y₂.sub : Set E) := relCarrierCW hG Y₂
        let : RelCWComplex (relCarrier hG Y₁) (Y₁.sub : Set E) := relCarrierCW hG Y₁
        have : FiniteDimensional (D := (Y₁.sub : Set E)) (relCarrier hG Y₁) :=
          finiteDimensional_relCarrier hG Y₁
        have : FiniteDimensional (D := (Y₂.sub : Set E)) (relCarrier hG Y₂) :=
          finiteDimensional_relCarrier hG Y₂
        let hc12 := isCellular_relCarrier_of_le hG h.le
        let f12 := complexBasePairMap (D := (Y₂.sub : Set E)) (E := (Y₁.sub : Set E))
          (relCarrier hG Y₂) (relCarrier hG Y₁) hc12
        have h1 :
            TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
                (TopPair.ofSubsetMap (𝟙 (TopCat.of E)) (mapsTo_id_cofiniteSubcomplex hG h.le)) i ≫
              TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R)
                (M := ModuleCat.of R R) (relComplexBasePairIso hG Y₂).hom i =
            TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R)
              (M := ModuleCat.of R R) (relComplexBasePairIso hG Y₁).hom i ≫
              TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R)
                (M := ModuleCat.of R R) f12 i := by
          rw [← TopPair.singularCohomologyMap_comp, ← TopPair.singularCohomologyMap_comp,
            relComplexBasePairIso_hom_naturality hG h.le]
        let mapCochain :
            ((hG.relChainComplex R Y₁).linearYonedaObj R (ModuleCat.of R R)) ⟶
              ((hG.relChainComplex R Y₂).linearYonedaObj R (ModuleCat.of R R)) :=
          (TauCeti.ChainComplex.linearYonedaFunctor R (ModuleCat.of R R)).map
            (cellularChainComplexMap (D := (Y₂.sub : Set E)) (E := (Y₁.sub : Set E))
              (relCarrier hG Y₂) (relCarrier hG Y₁) hc12 (ModuleCat.of R R)).op
        have h2 :
            TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R)
                (M := ModuleCat.of R R) f12 i ≫
              (cellularSingularCohomologyIso (D := (Y₂.sub : Set E)) (relCarrier hG Y₂)
                R (ModuleCat.of R R) i).inv =
            (cellularSingularCohomologyIso (D := (Y₁.sub : Set E)) (relCarrier hG Y₁)
                R (ModuleCat.of R R) i).inv ≫
              HomologicalComplex.homologyMap mapCochain i := by
          have hnat := (cellularSingularCohomologyIso_hom_naturality
            (D := (Y₂.sub : Set E)) (E := (Y₁.sub : Set E))
            (relCarrier hG Y₂) R (ModuleCat.of R R) (relCarrier hG Y₁) hc12 i).symm
          change (cellularSingularCohomologyIso (D := (Y₁.sub : Set E)) (relCarrier hG Y₁)
                R (ModuleCat.of R R) i).hom ≫
              TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R)
                (M := ModuleCat.of R R) f12 i =
            HomologicalComplex.homologyMap mapCochain i ≫
              (cellularSingularCohomologyIso (D := (Y₂.sub : Set E)) (relCarrier hG Y₂)
                R (ModuleCat.of R R) i).hom at hnat
          rw [← Iso.eq_inv_comp, ← Category.assoc, ← Iso.comp_inv_eq] at hnat
          exact hnat
        have h3 :
            HomologicalComplex.homologyMap mapCochain i ≫
              HomologicalComplex.homologyMap (relCochainIsoCofinite hG R Y₂).hom i =
            HomologicalComplex.homologyMap (relCochainIsoCofinite hG R Y₁).hom i ≫
              HomologicalComplex.homologyMap (cofiniteCochainInclusion hG R h.le) i := by
          rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
          congr 1
          exact relCochainIsoCofinite_naturality hG R h.le
        dsimp only [cofiniteSubcomplexFunctor, Functor.comp_map, Functor.mapIso_hom,
          Iso.trans_hom, Iso.symm_hom, Iso.op_hom]
        change (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R)
              (M := ModuleCat.of R R)
              (TopPair.ofSubsetMap (𝟙 (TopCat.of E)) (mapsTo_id_cofiniteSubcomplex hG h.le)) i ≫
            TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R)
              (M := ModuleCat.of R R) (relComplexBasePairIso hG Y₂).hom i) ≫
            ((cellularSingularCohomologyIso (D := (Y₂.sub : Set E)) (relCarrier hG Y₂)
              R (ModuleCat.of R R) i).inv ≫
              HomologicalComplex.homologyMap (relCochainIsoCofinite hG R Y₂).hom i) =
          TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
            (relComplexBasePairIso hG Y₁).hom i ≫
            ((cellularSingularCohomologyIso (D := (Y₁.sub : Set E)) (relCarrier hG Y₁)
              R (ModuleCat.of R R) i).inv ≫
              HomologicalComplex.homologyMap (relCochainIsoCofinite hG R Y₁).hom i) ≫
            HomologicalComplex.homologyMap (cofiniteCochainInclusion hG R h.le) i
        rw [h1, Category.assoc,
          ← Category.assoc (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R)
            (M := ModuleCat.of R R) f12 i) _ _,
          h2, Category.assoc, h3]
        rw [← Category.assoc ((cellularSingularCohomologyIso (D := (Y₁.sub : Set E))
          (relCarrier hG Y₁) R (ModuleCat.of R R) i).inv) _ _])
  let e1 := hG.compactSupportCohomologyIsoColimitCofinite R i
  let e2 := HasColimit.isoOfNatIso natDiag
  let e3 := (preservesColimitIso (HomologicalComplex.homologyFunctor (ModuleCat.{w} R)
    (ComplexShape.up ℕ) i) (cofiniteSubcomplexFunctor hG R)).symm
  let e4 := (HomologicalComplex.homologyFunctor (ModuleCat.{w} R) (ComplexShape.up ℕ) i).mapIso
    (colimitCofiniteCochainIsoFinSupport hG R)
  let eRes : ((TauCeti.cellularResolution (univ : Set B) hG R).complex.linearYonedaObj
      R (Rep.free R G Unit)) ≅
      ((cellularChainComplexRep (univ : Set B) hG R).linearYonedaObj R (Rep.free R G Unit)) :=
    eqToIso (congrArg (fun C ↦ C.linearYonedaObj R (Rep.free R G Unit))
      (TauCeti.cellularResolution_complex (univ : Set B) hG R))
  let e5 := ((HomologicalComplex.homologyFunctor (ModuleCat.{w} R) (ComplexShape.up ℕ) i).mapIso
    (eRes ≪≫ equivariantCochainIsoFinSupport hG R)).symm
  let e6 := (groupCohomologyIso (Rep.free R G Unit) i
    (TauCeti.cellularResolution (univ : Set B) hG R)).symm
  exact e1 ≪≫ e2 ≪≫ e3 ≪≫ e4 ≪≫ e5 ≪≫ e6

end MainIso

end IsQuotientCoveringMap
