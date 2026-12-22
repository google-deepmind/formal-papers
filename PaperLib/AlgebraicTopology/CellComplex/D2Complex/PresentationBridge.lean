module

public import PaperLib.AlgebraicTopology.CellComplex.D2Complex.Basic
public import PaperLib.GroupTheory.Quotient.BlanchfieldLyndon
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.AlgebraicTopology.ClassifyingSpace.PresentationComplex

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.AlgebraicTopology.Cellular.EdgeIncidence
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Naturality
import TauCeti.Topology.Covering.Convex
import TauCeti.Topology.UnitInterval.OpenSquare

/-!
# Presentation 2-Complexes and Equivariant Cellular Chain Comparison with Relation Modules

This module develops reusable infrastructure connecting the cellular $2$-complex
`TauCeti.PresentationComplex R` of a group presentation $\langle S \mid R \rangle$ and the
equivariant cellular chain complex $C_*(\widetilde Y; \mathbb{Z})$ of its universal cover to the
algebraic relation module `PresentedGroup.RelationAbelianization R`:

1. **Cell counts, finiteness, and Euler characteristic**: for any finite generating alphabet `S`
   and finite relator set `R : Set (FreeGroup S)`, `TauCeti.PresentationComplex R` is a finite
   $2$-dimensional CW complex with $1$ $0$-cell, `Nat.card S` $1$-cells, `R.ncard` $2$-cells, and
   CW Euler characteristic $1 - |S| + |R|$.
2. **Canonical lifted $2$-cells and equivariant free basis of $C_2(\widetilde Y; \mathbb{Z})$**:
   each relator $r \in R$ lifts canonically to a $2$-cell in the universal cover, yielding an
   equivariant free basis `AlgebraicTopology.presentationTwoCellBasisElem R r` of
   `(TauCeti.universalCoverCellularChainComplexRep (TauCeti.PresentationComplex R)
     (TauCeti.PresentationComplex.basepoint R) ℤ).X 2` over $\mathbb{Z}[\pi_1(Y, y_0)]$,
   and a canonical `Rep` isomorphism `AlgebraicTopology.presentationC2IsoFree R` onto
   `Rep.free ℤ (FundamentalGroup (PresentationComplex R) (basepoint R)) R`.
3. **Equivariant comparison from $R_{\mathrm{ab}}$ to $C_1(\widetilde Y; \mathbb{Z})$**:
   lifting nullhomotopic relator loops from the $1$-skeleton into the universal cover induces a
   $\mathbb{Z}[G]$-equivariant additive homomorphism `AlgebraicTopology.presentationRelAbToC1 R` and
   a universal sign $\varepsilon_0 \in \{\pm 1\}$
   (`AlgebraicTopology.exists_presentationBoundarySign`) such that for every presentation $(S, R)$
   and every $r \in R$,
   $$\partial_2(\hat e_r) = \varepsilon_0 \cdot \iota_R([r]).$$
   In particular, any $\mathbb{Z}[G]$-linear relation among relator classes $[r]$ in
   `PresentedGroup.RelationAbelianization R` lifts directly to a cellular $2$-cycle in
   $\ker(\partial_2) \subseteq C_2(\widetilde Y; \mathbb{Z})$.

## Main declarations

* `AlgebraicTopology.card_cell_presentationComplex_zero`,
  `AlgebraicTopology.card_cell_presentationComplex_one`,
  `AlgebraicTopology.card_cell_presentationComplex_two`,
  `AlgebraicTopology.finite_cwComplex_presentationComplex`,
  `AlgebraicTopology.cwEulerChar_presentationComplex`: cell counts, finiteness, and Euler
  characteristic formula $1 - |S| + |R|$ for finite presentation $2$-complexes.
* `AlgebraicTopology.presentationC2IsoFree`,
  `AlgebraicTopology.presentationTwoCellBasisElem`,
  `AlgebraicTopology.presentationTwoCellBasisElem_def`,
  `AlgebraicTopology.presentationC2IsoFree_hom_presentationTwoCellBasisElem`,
  `AlgebraicTopology.presentationC2IsoFree_inv_single`: equivariant isomorphism between
  $C_2(\widetilde Y; \mathbb{Z})$ and `Rep.free ℤ (π₁(Y, y₀)) R`, and the canonical basis element
  for each relator $r \in R$.
* `AlgebraicTopology.presentationRelAbToC1`,
  `AlgebraicTopology.presentationRelAbToC1_smul_alg`,
  `AlgebraicTopology.exists_presentationBoundarySign`,
  `AlgebraicTopology.presentationBoundary_linearCombination_eq_zero`: equivariant homomorphism
  $R_{\mathrm{ab}} \to C_1(\widetilde Y; \mathbb{Z})$, universal orientation sign comparing
  $\partial_2$ with $\iota_R$, and the cellular $2$-cycle criterion from relation-module identities.
* `AlgebraicTopology.exists_nontrivial_presentationComplex_cwEulerChar`: concrete `[Nontrivial]`
  witness on the torus presentation $\langle a, b \mid [a, b] \rangle$ ($\chi = 0$).

## References

* Wajid Mannan, *Explicit generators for the relation module in the example of
  Gruenberg-Linnell*, arXiv:2308.12930 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits Metric Set TauCeti Topology Topology.RelCWComplex
  unitInterval
open scoped commutatorElement ContinuousMap

namespace AlgebraicTopology

/-! ### 1. Cell Counts, Finiteness, and Euler Characteristic of Presentation 2-Complexes -/

section FinitePresentationComplex

variable {S : Type} (R : Set (FreeGroup S))

/-- Every presentation $2$-complex has exactly one $0$-cell. -/
theorem card_cell_presentationComplex_zero :
    Nat.card (cell (univ : Set (PresentationComplex R)) 0) = 1 :=
  Nat.card_unique

/-- The number of $1$-cells of `TauCeti.PresentationComplex R` equals `Nat.card S`. -/
@[simp]
theorem card_cell_presentationComplex_one :
    Nat.card (cell (univ : Set (PresentationComplex R)) 1) = Nat.card S :=
  Nat.card_congr (PresentationComplex.cellOneEquiv R)

/-- The number of $2$-cells of `TauCeti.PresentationComplex R` equals `R.ncard` whenever `R` is
finite. -/
theorem card_cell_presentationComplex_two (hR : R.Finite) :
    Nat.card (cell (univ : Set (PresentationComplex R)) 2) = R.ncard := by
  have _ : _root_.Finite R := hR.to_subtype
  exact (Nat.card_congr (PresentationComplex.cellTwoEquiv R)).trans
    (Nat.card_coe_set_eq R)

/-- If the generator alphabet `S` and relator set `R` are finite, then
`TauCeti.PresentationComplex R` is a finite CW complex. -/
theorem finite_cwComplex_presentationComplex [_root_.Finite S] (hR : R.Finite) :
    RelCWComplex.Finite (univ : Set (PresentationComplex R)) := by
  have _ : _root_.Finite R := hR.to_subtype
  have _ : RelCWComplex.FiniteType (univ : Set (PresentationComplex R)) := by
    refine ⟨fun n ↦ ?_⟩
    match n with
    | 0 => exact inferInstance
    | 1 => exact Finite.of_equiv S (PresentationComplex.cellOneEquiv R).symm
    | 2 => exact Finite.of_equiv R (PresentationComplex.cellTwoEquiv R).symm
    | n + 3 =>
      have _ := PresentationComplex.isEmpty_cell R (n := n + 3) (by omega)
      exact inferInstance
  exact RelCWComplex.finite_of_finiteDimensional_finiteType
    (univ : Set (PresentationComplex R))

/-- The CW Euler characteristic of the finite presentation $2$-complex `PresentationComplex R` on
a finite alphabet `S` and finite relator set `R` is $1 - |S| + |R|$. -/
theorem cwEulerChar_presentationComplex [_root_.Finite S] (hR : R.Finite) :
    cwEulerChar (univ : Set (PresentationComplex R)) =
      1 - (Nat.card S : ℤ) + (R.ncard : ℤ) := by
  have _ : RelCWComplex.Finite (univ : Set (PresentationComplex R)) :=
    finite_cwComplex_presentationComplex R hR
  rw [cwEulerChar_eq_sum_range (univ : Set (PresentationComplex R)) (N := 3)
      (fun n hn ↦ PresentationComplex.isEmpty_cell R hn)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    card_cell_presentationComplex_zero, card_cell_presentationComplex_one,
    card_cell_presentationComplex_two R hR]
  ring

end FinitePresentationComplex

/-! ### 2. Universal Cover Lifting and Equivariant Relation-Module Comparison -/

section UniversalCoverRelationBridge

/-- The universal map $\partial D^2 \to S^1$ sending the edge $\{0\} \times I$ of the square around
`Circle.expLoop` and collapsing the other three edges of $I \times I$ to $1 \in S^1$. -/
private def universalBoundaryToCircle : TopCat.diskBoundary.{0} 2 ⟶ TopCat.of Circle :=
  TwoCellAttachment.attachingMap (fun _ : PUnit.{1} ↦ Circle.expLoop) PUnit.unit

private theorem universalBoundaryToCircle_eq (z : TopCat.diskBoundary.{0} 2) :
    let q : I × I := Homeomorph.piFinTwo (fun _ ↦ I)
      (diskHomeomorphCube 2 (TopCat.diskBoundaryInclusion 2 z))
    universalBoundaryToCircle z = if q.1 = 0 then unitToCircle q.2 else 1 := by
  intro q
  let γ : PUnit.{1} → Path (1 : Circle) 1 := fun _ ↦ Circle.expLoop
  apply TwoCellAttachment.incl_injective (γ := γ)
  rw [universalBoundaryToCircle, TwoCellAttachment.incl_attachingMap_apply,
    TwoCellAttachment.diskCell_apply]
  have hq : (diskHomeomorphCube 2 (TopCat.diskBoundaryInclusion 2 z) 0,
      diskHomeomorphCube 2 (TopCat.diskBoundaryInclusion 2 z) 1) = q := rfl
  rw [hq]
  have hmem : q ∉ Ioo (0 : I) 1 ×ˢ Ioo (0 : I) 1 :=
    (piFinTwo_diskHomeomorphCube_notMem_iff _).2 ⟨z, rfl⟩
  by_cases h0 : q.1 = 0
  · rw [ite_eq_left h0]
    rcases q with ⟨q1, q2⟩
    dsimp only at h0
    subst h0
    rw [TwoCellAttachment.cell_apply_zero]
    exact congrArg (TwoCellAttachment.incl γ) ((Circle.expLoop_apply q2).trans
      (unitToCircle_apply q2).symm)
  · rw [ite_eq_right h0]
    rcases q with ⟨q1, q2⟩
    dsimp only at h0
    rcases unitInterval.notMem_Ioo_prod_Ioo_iff.1 hmem with hq10 | hq11 | hq20 | hq21
    · exact absurd hq10 h0
    · dsimp only at hq11; subst hq11; exact TwoCellAttachment.cell_apply_one PUnit.unit q2
    · dsimp only at hq20; subst hq20; exact TwoCellAttachment.cell_source PUnit.unit q1
    · dsimp only at hq21; subst hq21; exact TwoCellAttachment.cell_target PUnit.unit q1

section PerPresentation

variable {S : Type} (R : Set (FreeGroup S))

private abbrev coverSet : Set (UniversalCover (PresentationComplex.basepoint R)) :=
  (UniversalCover.proj : UniversalCover (PresentationComplex.basepoint R) →
    PresentationComplex R) ⁻¹' univ

private abbrev coverQuo :
    IsQuotientCoveringMap
      (UniversalCover.proj : UniversalCover (PresentationComplex.basepoint R) →
        PresentationComplex R)
      (FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R)) :=
  isQuotientCoveringMap_universalCover_of_cwComplex_finiteDimensional
    (PresentationComplex.basepoint R)

private local instance instT2SpaceUniversalCoverPresentation :
    T2Space (UniversalCover (PresentationComplex.basepoint R)) :=
  (coverQuo R).isCoveringMap.t2Space

private local instance instCWComplexCoverSet : CWComplex (coverSet R) :=
  cwComplexPreimage _ (coverQuo R).isCoveringMap

private lemma incl_mem_skeletonLT_two (w : WedgeSum fun _ : S ↦ (1 : Circle)) :
    PresentationComplex.incl R w ∈
      (skeletonLT (univ : Set (PresentationComplex R)) ((2 : ℕ) : ℕ∞) :
        Set (PresentationComplex R)) := by
  have huniv : w ∈ (univ : Set (WedgeSum fun _ : S ↦ (1 : Circle))) := mem_univ w
  rw [← skeletonLT_eq_complex_of_isEmpty_cell
    (univ : Set (WedgeSum fun _ : S ↦ (1 : Circle))) 2
    (fun m hm ↦ WedgeSum.isEmpty_cell_circleCWComplex hm)] at huniv
  simp only [SetLike.mem_coe, CWComplex.mem_skeletonLT_iff] at huniv ⊢
  obtain ⟨m, hm, j, y, hy, rfl⟩ := huniv
  have hm_lt : m < 2 := by exact_mod_cast hm
  have hm_ne : m ≠ 2 := hm_lt.ne
  refine ⟨m, hm,
    (TwoCellAttachment.cwComplexCellEquiv _
      (fun _ h ↦ WedgeSum.isEmpty_cell_circleCWComplex h) hm_ne).symm j,
    y, hy, ?_⟩
  rw [TwoCellAttachment.coe_map_cwComplexCellEquiv_symm]
  rfl

private lemma mem_cover_skeletonLT_two_of_proj
    {e : UniversalCover (PresentationComplex.basepoint R)}
    (he : e.proj ∈
      (skeletonLT (univ : Set (PresentationComplex R)) ((2 : ℕ) : ℕ∞) :
        Set (PresentationComplex R))) :
    e ∈ (skeletonLT (coverSet R) ((2 : ℕ) : ℕ∞) :
      Set (UniversalCover (PresentationComplex.basepoint R))) := by
  have he_mem : e ∈ coverSet R := mem_univ e.proj
  rw [← union_iUnion_openCell_eq_complex (C := coverSet R)] at he_mem
  rcases he_mem with hbase | hcell
  · exact (skeletonLT (coverSet R) ((2 : ℕ) : ℕ∞)).base_subset hbase
  · obtain ⟨m, hm_cell⟩ := mem_iUnion.1 hcell
    obtain ⟨c, x, hx, hxe⟩ := mem_iUnion.1 hm_cell
    by_cases hm : m < 2
    · exact CWComplex.mem_skeletonLT_iff.2 ⟨m, by exact_mod_cast hm, c, x, hx, hxe⟩
    · exfalso
      have hproj : map m (cellPreimageEquiv _ (coverQuo R).isCoveringMap m c).1 x = e.proj := by
        rw [← apply_map_cellPreimageEquiv_symm _ (coverQuo R).isCoveringMap
          (cellPreimageEquiv _ (coverQuo R).isCoveringMap m c) (ball_subset_closedBall hx),
          Equiv.symm_apply_apply, hxe]
      have hopen : e.proj ∈ openCell (C := (univ : Set (PresentationComplex R))) m
          (cellPreimageEquiv _ (coverQuo R).isCoveringMap m c).1 :=
        ⟨x, hx, hproj⟩
      have hle : ((2 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := by exact_mod_cast Nat.le_of_not_lt hm
      exact (disjoint_skeletonLT_openCell hle).notMem_of_mem_left he hopen

private def basepointLiftSkeleton : skeletonObj (coverSet R) 2 :=
  ⟨(UniversalCover.basepointLift (PresentationComplex.basepoint R) :
      UniversalCover (PresentationComplex.basepoint R)),
    mem_cover_skeletonLT_two_of_proj R <| by
      rw [UniversalCover.proj_basepointLift]
      exact incl_mem_skeletonLT_two R (WedgeSum.base _)⟩

private def liftedKernelLoop (γ : Path (WedgeSum.base fun _ : S ↦ (1 : Circle))
    (WedgeSum.base fun _ : S ↦ (1 : Circle)))
    (hγ : PresentedGroup.mk R
      (WedgeSum.circleFundamentalGroupMulEquiv S
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) = 1) :
    Path (basepointLiftSkeleton R) (basepointLiftSkeleton R) :=
  let y₀ := PresentationComplex.basepoint R
  let e₀ : UniversalCover y₀ := UniversalCover.basepointLift y₀
  let δ : Path y₀ y₀ := γ.map (PresentationComplex.incl R).continuous
  let hδ0 : δ.toContinuousMap 0 = e₀.proj :=
    δ.source.trans (UniversalCover.proj_basepointLift y₀).symm
  let Γ : C(I, UniversalCover y₀) := (coverQuo R).isCoveringMap.liftPath δ.toContinuousMap e₀ hδ0
  have hΓ_proj : ∀ t : I, (Γ t).proj = PresentationComplex.incl R (γ t) := fun t ↦
    congr_fun ((coverQuo R).isCoveringMap.liftPath_lifts δ.toContinuousMap e₀ hδ0) t
  have hδ_class : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) = 1 := by
    apply (PresentationComplex.fundamentalGroupMulEquiv R).injective
    rw [map_one, ← FundamentalGroup.map_fromPath (PresentationComplex.incl R) _ γ,
      PresentationComplex.fundamentalGroupMulEquiv_map_incl]
    exact hγ
  have hΓ1 : Γ 1 = e₀ := by
    have hmon : ((coverQuo R).isCoveringMap.monodromy (Path.Homotopic.Quotient.mk δ)
        (UniversalCover.basepointLift y₀) : UniversalCover y₀) = Γ 1 :=
      (coverQuo R).isCoveringMap.monodromy_eq_apply_one
        ((coverQuo R).isCoveringMap.liftPath_lifts δ.toContinuousMap e₀ hδ0)
        ((coverQuo R).isCoveringMap.liftPath_zero δ.toContinuousMap e₀ hδ0)
    have hpath : (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)).toPath =
        Path.Homotopic.Quotient.mk δ := rfl
    rw [← hmon, ← hpath, hδ_class, UniversalCover.monodromy_basepointLift, inv_one, one_smul]
  { toFun := fun t ↦ ⟨Γ t, mem_cover_skeletonLT_two_of_proj R
        (by rw [hΓ_proj t]; exact incl_mem_skeletonLT_two R (γ t))⟩
    continuous_toFun := Γ.continuous.subtype_mk _
    source' := Subtype.ext ((coverQuo R).isCoveringMap.liftPath_zero δ.toContinuousMap e₀ hδ0)
    target' := Subtype.ext hΓ1 }

private lemma coe_liftedKernelLoop_apply
    (γ : Path (WedgeSum.base fun _ : S ↦ (1 : Circle))
      (WedgeSum.base fun _ : S ↦ (1 : Circle)))
    (hγ : PresentedGroup.mk R
      (WedgeSum.circleFundamentalGroupMulEquiv S
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) = 1) (t : I) :
    ((liftedKernelLoop R γ hγ t : skeletonObj (coverSet R) 2) :
      UniversalCover (PresentationComplex.basepoint R)) =
      (coverQuo R).isCoveringMap.liftPath
        (γ.map (PresentationComplex.incl R).continuous).toContinuousMap
        (UniversalCover.basepointLift (PresentationComplex.basepoint R))
        ((γ.map (PresentationComplex.incl R).continuous).source.trans
          (UniversalCover.proj_basepointLift (PresentationComplex.basepoint R)).symm) t := (rfl)

private lemma liftedKernelLoop_homotopic_of_homotopic
    {γ₁ γ₂ : Path (WedgeSum.base fun _ : S ↦ (1 : Circle))
      (WedgeSum.base fun _ : S ↦ (1 : Circle))}
    (h : γ₁.Homotopic γ₂)
    (hγ₁ : PresentedGroup.mk R
      (WedgeSum.circleFundamentalGroupMulEquiv S
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₁))) = 1) :
    (liftedKernelLoop R γ₁ hγ₁).Homotopic
      (liftedKernelLoop R γ₂ (by
        have hq : Path.Homotopic.Quotient.mk γ₁ = Path.Homotopic.Quotient.mk γ₂ :=
          Quotient.sound h
        rwa [← hq])) := by
  let y₀ := PresentationComplex.basepoint R
  let e₀ : UniversalCover y₀ := UniversalCover.basepointLift y₀
  obtain ⟨F⟩ := h
  let Fy : (γ₁.map (PresentationComplex.incl R).continuous).Homotopy
      (γ₂.map (PresentationComplex.incl R).continuous) :=
    F.map (PresentationComplex.incl R)
  let δ₁ := γ₁.map (PresentationComplex.incl R).continuous
  let δ₂ := γ₂.map (PresentationComplex.incl R).continuous
  have hδ₁0 : δ₁.toContinuousMap 0 = e₀.proj :=
    δ₁.source.trans (UniversalCover.proj_basepointLift y₀).symm
  have hδ₂0 : δ₂.toContinuousMap 0 = e₀.proj :=
    δ₂.source.trans (UniversalCover.proj_basepointLift y₀).symm
  let f₀' := (coverQuo R).isCoveringMap.liftPath δ₁.toContinuousMap e₀ hδ₁0
  let f₁' := (coverQuo R).isCoveringMap.liftPath δ₂.toContinuousMap e₀ hδ₂0
  have hF_0 : ∀ a : I, Fy (0, a) = (f₀' a).proj := fun a ↦
    (Fy.apply_zero a).trans
      (congr_fun ((coverQuo R).isCoveringMap.liftPath_lifts δ₁.toContinuousMap e₀ hδ₁0) a).symm
  let Hmap : C(I × I, UniversalCover y₀) :=
    (coverQuo R).isCoveringMap.liftHomotopy Fy.toContinuousMap f₀' hF_0
  have hH_lifts : ∀ q : I × I, (Hmap q).proj = Fy q := fun q ↦
    congr_fun ((coverQuo R).isCoveringMap.liftHomotopy_lifts Fy.toContinuousMap f₀' hF_0) q
  have hH_rel : ∀ s : I, ∀ t ∈ ({0, 1} : Set I), Hmap (s, t) = f₀' t := fun s t ht ↦ by
    have hconst := (coverQuo R).isCoveringMap.const_of_comp
      (g := fun u : I ↦ Hmap (u, t))
      (by fun_prop)
      (fun u v ↦ by
        change (Hmap (u, t)).proj = (Hmap (v, t)).proj
        rw [hH_lifts, hH_lifts]
        exact (Fy.prop u t ht).trans (Fy.prop v t ht).symm)
      s 0
    exact hconst.trans ((coverQuo R).isCoveringMap.liftHomotopy_zero Fy.toContinuousMap f₀' hF_0 t)
  have hH_one : ∀ t : I, Hmap (1, t) = f₁' t := fun t ↦ by
    refine congr_fun ((coverQuo R).isCoveringMap.eq_of_comp_eq
      (g₁ := fun a : I ↦ Hmap (1, a))
      (by fun_prop) f₁'.continuous ?_ (0 : I) ?_) t
    · funext a
      rw [Function.comp_apply, Function.comp_apply, hH_lifts, Fy.apply_one]
      exact (congr_fun
        ((coverQuo R).isCoveringMap.liftPath_lifts δ₂.toContinuousMap e₀ hδ₂0) a).symm
    · exact (hH_rel 1 0 (Or.inl rfl)).trans
        (((coverQuo R).isCoveringMap.liftPath_zero δ₁.toContinuousMap e₀ hδ₁0).trans
          ((coverQuo R).isCoveringMap.liftPath_zero δ₂.toContinuousMap e₀ hδ₂0).symm)
  have hH_mem : ∀ q : I × I,
      Hmap q ∈ (skeletonLT (coverSet R) ((2 : ℕ) : ℕ∞) : Set (UniversalCover y₀)) := fun q ↦ by
    apply mem_cover_skeletonLT_two_of_proj R
    rw [hH_lifts q]
    exact incl_mem_skeletonLT_two R (F q)
  have hf₀_0 : f₀' 0 = (basepointLiftSkeleton R : UniversalCover y₀) :=
    (coverQuo R).isCoveringMap.liftPath_zero δ₁.toContinuousMap e₀ hδ₁0
  have hf₀_1 : f₀' 1 = (basepointLiftSkeleton R : UniversalCover y₀) :=
    congrArg Subtype.val (liftedKernelLoop R γ₁ hγ₁).target
  refine ⟨{
    toFun := fun q ↦ ⟨Hmap q, hH_mem q⟩
    continuous_toFun := Hmap.continuous.subtype_mk _
    map_zero_left := fun t ↦ Subtype.ext
      ((coverQuo R).isCoveringMap.liftHomotopy_zero Fy.toContinuousMap f₀' hF_0 t)
    map_one_left := fun t ↦ Subtype.ext (hH_one t)
    prop' := fun s t ht ↦ by
      rcases ht with rfl | rfl
      · exact Subtype.ext ((hH_rel s 0 (Or.inl rfl)).trans
          (hf₀_0.trans (congrArg Subtype.val (liftedKernelLoop R γ₁ hγ₁).source).symm))
      · exact Subtype.ext ((hH_rel s 1 (Or.inr rfl)).trans
          (hf₀_1.trans (congrArg Subtype.val (liftedKernelLoop R γ₁ hγ₁).target).symm)) }⟩

private def kerToChainFun (x : (PresentedGroup.mk R).ker) :
    (cellularChainGroup (coverSet R) (ModuleCat.of ℤ ℤ) 1 : ModuleCat ℤ) :=
  let γ := PresentationComplex.attachingLoop x.val
  have hγ : PresentedGroup.mk R
      (WedgeSum.circleFundamentalGroupMulEquiv S
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) = 1 := by
    rw [PresentationComplex.circleFundamentalGroupMulEquiv_attachingLoop]
    exact x.property
  (skeletonPairπ (coverSet R) (ModuleCat.of ℤ ℤ) 1).hom
    (HurewiczOne.H₁AddEquivHomology ℤ (skeletonObj (coverSet R) 2)
      (HurewiczOne.loopClass ℤ (liftedKernelLoop R γ hγ)))

private lemma kerToChainFun_eq_of_loop (x : (PresentedGroup.mk R).ker)
    (γ : Path (WedgeSum.base fun _ : S ↦ (1 : Circle))
      (WedgeSum.base fun _ : S ↦ (1 : Circle)))
    (hw : WedgeSum.circleFundamentalGroupMulEquiv S
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = x.val) :
    kerToChainFun R x =
      (skeletonPairπ (coverSet R) (ModuleCat.of ℤ ℤ) 1).hom
        (HurewiczOne.H₁AddEquivHomology ℤ (skeletonObj (coverSet R) 2)
          (HurewiczOne.loopClass ℤ
            (liftedKernelLoop R γ (by rw [hw]; exact x.property)))) := by
  have hfrom : FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (PresentationComplex.attachingLoop x.val)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := by
    apply (WedgeSum.circleFundamentalGroupMulEquiv S).injective
    rw [PresentationComplex.circleFundamentalGroupMulEquiv_attachingLoop, hw]
  have hq : Path.Homotopic.Quotient.mk (PresentationComplex.attachingLoop x.val) =
      Path.Homotopic.Quotient.mk γ :=
    congrArg FundamentalGroup.toPath hfrom
  have hhom : (PresentationComplex.attachingLoop x.val).Homotopic γ := Quotient.exact hq
  have hlift := liftedKernelLoop_homotopic_of_homotopic R hhom
    (by rw [PresentationComplex.circleFundamentalGroupMulEquiv_attachingLoop]; exact x.property)
  have hclass : HurewiczOne.loopClass ℤ
      (liftedKernelLoop R (PresentationComplex.attachingLoop x.val) _) =
      HurewiczOne.loopClass ℤ (liftedKernelLoop R γ (by rw [hw]; exact x.property)) :=
    (HurewiczOne.loopClass_eq_iff _ _).2
      (HurewiczOne.pathChain_sub_mem_boundaries₁_of_homotopy ℤ hlift.some)
  dsimp only [kerToChainFun]
  rw [hclass]

private lemma kerToChainFun_mul (x₁ x₂ : (PresentedGroup.mk R).ker) :
    kerToChainFun R (x₁ * x₂) = kerToChainFun R x₁ + kerToChainFun R x₂ := by
  let γ₁ := PresentationComplex.attachingLoop x₁.val
  let γ₂ := PresentationComplex.attachingLoop x₂.val
  have hγ₁ : WedgeSum.circleFundamentalGroupMulEquiv S
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₁)) = x₁.val :=
    PresentationComplex.circleFundamentalGroupMulEquiv_attachingLoop x₁.val
  have hγ₂ : WedgeSum.circleFundamentalGroupMulEquiv S
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₂)) = x₂.val :=
    PresentationComplex.circleFundamentalGroupMulEquiv_attachingLoop x₂.val
  have hprod : WedgeSum.circleFundamentalGroupMulEquiv S
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ₂.trans γ₁))) =
        (x₁ * x₂).val := by
    have hmul : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ₂.trans γ₁)) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₁) *
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₂) :=
      End.ext rfl
    rw [hmul, map_mul, hγ₁, hγ₂]
    rfl
  rw [kerToChainFun_eq_of_loop R (x₁ * x₂) (γ₂.trans γ₁) hprod]
  let l₁ := liftedKernelLoop R γ₁ (by rw [hγ₁]; exact x₁.property)
  let l₂ := liftedKernelLoop R γ₂ (by rw [hγ₂]; exact x₂.property)
  let l₁₂ := liftedKernelLoop R (γ₂.trans γ₁) (by rw [hprod]; exact (x₁ * x₂).property)
  have hl_eq : ∀ t : I, l₁₂ t = (l₂.trans l₁) t := by
    intro t
    apply Subtype.ext
    let y₀ := PresentationComplex.basepoint R
    let e₀ : UniversalCover y₀ := UniversalCover.basepointLift y₀
    let δ₁ := γ₁.map (PresentationComplex.incl R).continuous
    let δ₂ := γ₂.map (PresentationComplex.incl R).continuous
    let δ₁₂ := (γ₂.trans γ₁).map (PresentationComplex.incl R).continuous
    have hδ₁0 : δ₁.toContinuousMap 0 = e₀.proj :=
      δ₁.source.trans (UniversalCover.proj_basepointLift y₀).symm
    have hδ₂0 : δ₂.toContinuousMap 0 = e₀.proj :=
      δ₂.source.trans (UniversalCover.proj_basepointLift y₀).symm
    have hδ₁₂0 : δ₁₂.toContinuousMap 0 = e₀.proj :=
      δ₁₂.source.trans (UniversalCover.proj_basepointLift y₀).symm
    have htrans : ((l₂.trans l₁).map continuous_subtypeVal).toContinuousMap =
        (coverQuo R).isCoveringMap.liftPath δ₁₂.toContinuousMap e₀ hδ₁₂0 := by
      rw [(coverQuo R).isCoveringMap.eq_liftPath_iff']
      refine ⟨?_, congrArg Subtype.val (l₂.trans l₁).source⟩
      ext s
      simp only [Function.comp_apply, Path.coe_toContinuousMap, Path.map_coe, Path.trans_apply, δ₁₂]
      split_ifs with hs
      · exact congr_fun ((coverQuo R).isCoveringMap.liftPath_lifts δ₂.toContinuousMap e₀ hδ₂0) _
      · exact congr_fun ((coverQuo R).isCoveringMap.liftPath_lifts δ₁.toContinuousMap e₀ hδ₁0) _
    exact (coe_liftedKernelLoop_apply R (γ₂.trans γ₁) _ t).trans
      (DFunLike.congr_fun htrans.symm t)
  have hloop : HurewiczOne.loopClass ℤ l₁₂ =
      HurewiczOne.loopClass ℤ l₁ + HurewiczOne.loopClass ℤ l₂ := by
    rw [HurewiczOne.loopClass_eq_of_apply_eq l₁₂ (l₂.trans l₁) hl_eq,
      HurewiczOne.loopClass_trans, add_comm]
  dsimp only [kerToChainFun, γ₁, γ₂]
  rw [hloop, map_add]
  exact LinearMap.map_add (skeletonPairπ (coverSet R) (ModuleCat.of ℤ ℤ) 1).hom _ _

private lemma loopClass_trans_trans_symm {Z : TopCat.{0}} {a b : Z} (p : Path a b) (l : Path b b) :
    HurewiczOne.loopClass ℤ (p.trans (l.trans p.symm)) = HurewiczOne.loopClass ℤ l := by
  refine (HurewiczOne.loopClass_eq_iff _ _).2 ?_
  have h₁ := HurewiczOne.pathChain_add_sub_trans_mem_boundaries₁ ℤ p (l.trans p.symm)
  have h₂ := HurewiczOne.pathChain_add_sub_trans_mem_boundaries₁ ℤ l p.symm
  have h₃ := HurewiczOne.pathChain_add_symm_mem_boundaries₁ ℤ p
  have hmem := add_mem (sub_mem (neg_mem h₁) h₂) h₃
  convert hmem using 1
  abel

private lemma kerToChainFun_conj (v : FreeGroup S) (x : (PresentedGroup.mk R).ker) :
    kerToChainFun R (MulAut.conjNormal v x) =
      cellularChainRepresentation (univ : Set (PresentationComplex R)) (coverQuo R) ℤ 1
        (PresentationComplex.fundamentalGroupHom R (PresentedGroup.mk R v))
        (kerToChainFun R x) := by
  let y₀ := PresentationComplex.basepoint R
  let e₀ : UniversalCover y₀ := UniversalCover.basepointLift y₀
  let g : FundamentalGroup (PresentationComplex R) y₀ :=
    PresentationComplex.fundamentalGroupHom R (PresentedGroup.mk R v)
  let γ_v := PresentationComplex.attachingLoop v
  let γ_x := PresentationComplex.attachingLoop x.val
  let γ_conj := γ_v.symm.trans (γ_x.trans γ_v)
  have hγ_v : WedgeSum.circleFundamentalGroupMulEquiv S
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ_v)) = v :=
    PresentationComplex.circleFundamentalGroupMulEquiv_attachingLoop v
  have hγ_x : WedgeSum.circleFundamentalGroupMulEquiv S
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ_x)) = x.val :=
    PresentationComplex.circleFundamentalGroupMulEquiv_attachingLoop x.val
  have hγ_conj : WedgeSum.circleFundamentalGroupMulEquiv S
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ_conj)) =
        (MulAut.conjNormal v x).val := by
    have hmul : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ_conj) =
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ_v) *
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ_x)) *
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ_v))⁻¹ := by
      have h1 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ_x.trans γ_v)) =
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ_v) *
            FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ_x) :=
        End.ext rfl
      have h2 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ_v.symm) =
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ_v))⁻¹ :=
        End.ext rfl
      have h3 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ_conj) =
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ_x.trans γ_v)) *
            FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ_v.symm) :=
        End.ext rfl
      rw [h3, h1, h2]
    rw [hmul, map_mul, map_mul, map_inv, hγ_v, hγ_x]
    rfl
  rw [kerToChainFun_eq_of_loop R (MulAut.conjNormal v x) γ_conj hγ_conj]
  let δ_v : Path y₀ y₀ := γ_v.map (PresentationComplex.incl R).continuous
  have hδ_v_class : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ_v.symm) = g⁻¹ := by
    have h1 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ_v) = g := by
      rw [← FundamentalGroup.map_fromPath (PresentationComplex.incl R) _ γ_v]
      dsimp only [g]
      rw [PresentationComplex.fundamentalGroupHom_mk, ← hγ_v, MulEquiv.symm_apply_apply]
    have hsymm : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ_v.symm) =
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ_v))⁻¹ :=
      End.ext rfl
    rw [hsymm, h1]
  have hδ_v0 : δ_v.symm.toContinuousMap 0 = e₀.proj :=
    δ_v.symm.source.trans (UniversalCover.proj_basepointLift y₀).symm
  let Γ_v : C(I, UniversalCover y₀) :=
    (coverQuo R).isCoveringMap.liftPath δ_v.symm.toContinuousMap e₀ hδ_v0
  have hΓ_v_proj : ∀ t : I, (Γ_v t).proj = PresentationComplex.incl R (γ_v.symm t) := fun t ↦
    congr_fun ((coverQuo R).isCoveringMap.liftPath_lifts δ_v.symm.toContinuousMap e₀ hδ_v0) t
  have hΓ_v1 : Γ_v 1 = g • e₀ := by
    have hmon : ((coverQuo R).isCoveringMap.monodromy (Path.Homotopic.Quotient.mk δ_v.symm)
        (UniversalCover.basepointLift y₀) : UniversalCover y₀) = Γ_v 1 :=
      (coverQuo R).isCoveringMap.monodromy_eq_apply_one
        ((coverQuo R).isCoveringMap.liftPath_lifts δ_v.symm.toContinuousMap e₀ hδ_v0)
        ((coverQuo R).isCoveringMap.liftPath_zero δ_v.symm.toContinuousMap e₀ hδ_v0)
    have hpath : (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ_v.symm)).toPath =
        Path.Homotopic.Quotient.mk δ_v.symm := rfl
    rw [← hmon, ← hpath, hδ_v_class, UniversalCover.monodromy_basepointLift, inv_inv]
  let smulSkel : skeletonObj (coverSet R) 2 ⟶ skeletonObj (coverSet R) 2 :=
    skeletonMap (coverSet R) (coverSet R)
      (isCellular_preimageSMul (univ : Set (PresentationComplex R)) (coverQuo R) g) 2
  have hsmul_val : ∀ q : skeletonObj (coverSet R) 2, (smulSkel q : UniversalCover y₀) = g • q.val :=
    fun q ↦ (congrArg Subtype.val (skeletonMap_apply (coverSet R) (coverSet R)
      (isCellular_preimageSMul (univ : Set (PresentationComplex R)) (coverQuo R) g) 2 q)).trans
      (coe_preimageSMul_apply (univ : Set (PresentationComplex R)) (coverQuo R) g _)
  let b_g : skeletonObj (coverSet R) 2 := smulSkel (basepointLiftSkeleton R)
  let p_v : Path (basepointLiftSkeleton R) b_g :=
    { toFun := fun t ↦ ⟨Γ_v t, mem_cover_skeletonLT_two_of_proj R
          (by rw [hΓ_v_proj t]; exact incl_mem_skeletonLT_two R (γ_v.symm t))⟩
      continuous_toFun := Γ_v.continuous.subtype_mk _
      source' := Subtype.ext
        ((coverQuo R).isCoveringMap.liftPath_zero δ_v.symm.toContinuousMap e₀ hδ_v0)
      target' := Subtype.ext (hΓ_v1.trans (hsmul_val (basepointLiftSkeleton R)).symm) }
  let l_x := liftedKernelLoop R γ_x (by rw [hγ_x]; exact x.property)
  let l_gx : Path b_g b_g := l_x.map smulSkel.hom.continuous
  let l_conj := liftedKernelLoop R γ_conj (by rw [hγ_conj]; exact (MulAut.conjNormal v x).property)
  have hl_conj_eq : ∀ t : I, l_conj t = (p_v.trans (l_gx.trans p_v.symm)) t := by
    intro t
    apply Subtype.ext
    let δ_conj := γ_conj.map (PresentationComplex.incl R).continuous
    have hδ_conj0 : δ_conj.toContinuousMap 0 = e₀.proj :=
      δ_conj.source.trans (UniversalCover.proj_basepointLift y₀).symm
    let δ_x := γ_x.map (PresentationComplex.incl R).continuous
    have hδ_x0 : δ_x.toContinuousMap 0 = e₀.proj :=
      δ_x.source.trans (UniversalCover.proj_basepointLift y₀).symm
    have htrans : ((p_v.trans (l_gx.trans p_v.symm)).map continuous_subtypeVal).toContinuousMap =
        (coverQuo R).isCoveringMap.liftPath δ_conj.toContinuousMap e₀ hδ_conj0 := by
      rw [(coverQuo R).isCoveringMap.eq_liftPath_iff']
      refine ⟨?_, congrArg Subtype.val (p_v.trans (l_gx.trans p_v.symm)).source⟩
      ext s
      change ((p_v.trans (l_gx.trans p_v.symm)) s).val.proj = PresentationComplex.incl R (γ_conj s)
      dsimp only [γ_conj]
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs with hs1
      · exact hΓ_v_proj _
      · rw [Path.trans_apply, Path.trans_apply]
        split_ifs with hs2
        · change (smulSkel (l_x _) : UniversalCover y₀).proj = _
          rw [hsmul_val, UniversalCover.proj_smul]
          exact congr_fun ((coverQuo R).isCoveringMap.liftPath_lifts δ_x.toContinuousMap e₀ hδ_x0) _
        · generalize (⟨2 * (2 * (s : ℝ) - 1) - 1, _⟩ : I) = u
          change (Γ_v (unitInterval.symm u)).proj = PresentationComplex.incl R (γ_v u)
          rw [hΓ_v_proj]
          exact congrArg (PresentationComplex.incl R) (by simp [Path.symm_apply])
    exact (coe_liftedKernelLoop_apply R γ_conj _ t).trans (DFunLike.congr_fun htrans.symm t)
  have hclass : HurewiczOne.loopClass ℤ l_conj = HurewiczOne.loopClass ℤ l_gx := by
    rw [HurewiczOne.loopClass_eq_of_apply_eq l_conj _ hl_conj_eq, loopClass_trans_trans_symm]
  rw [show liftedKernelLoop R γ_conj _ = l_conj from rfl, hclass]
  have hnat_loop :
      HurewiczOne.H₁AddEquivHomology ℤ (skeletonObj (coverSet R) 2)
          (HurewiczOne.loopClass ℤ l_gx) =
        (HomologicalComplex.homologyMap ((singularChains ℤ).map smulSkel) 1).hom
          (HurewiczOne.H₁AddEquivHomology ℤ (skeletonObj (coverSet R) 2)
            (HurewiczOne.loopClass ℤ l_x)) :=
    (HurewiczOne.homologyMap_H₁AddEquivHomology_loopClass smulSkel l_x).symm
  rw [hnat_loop]
  have hπ_mor := TopPair.singularHomologyπ_naturality
    (f := skeletonPairMap (coverSet R) (coverSet R)
      (isCellular_preimageSMul (univ : Set (PresentationComplex R)) (coverQuo R) g) 1)
    (R := ModuleCat.of ℤ ℤ) 1
  rw [skeletonPairMap_fst] at hπ_mor
  have hπ := ConcreteCategory.congr_hom hπ_mor
    (HurewiczOne.H₁AddEquivHomology ℤ (skeletonObj (coverSet R) 2) (HurewiczOne.loopClass ℤ l_x))
  rw [cellularChainRepresentation_apply, cellularChainGroupMap_def]
  exact hπ

private def relAbToChainAdd :
    PresentedGroup.RelationAbelianization R →+
      (cellularChainGroup (coverSet R) (ModuleCat.of ℤ ℤ) 1 : ModuleCat ℤ) :=
  MonoidHom.RelationAbelianization.liftAdd (kerToChainFun R) (kerToChainFun_mul R)

private lemma relAbToChainAdd_of (x : (PresentedGroup.mk R).ker) :
    relAbToChainAdd R (MonoidHom.RelationAbelianization.of (PresentedGroup.mk R) x) =
      kerToChainFun R x :=
  MonoidHom.RelationAbelianization.liftAdd_of _ _ x

private lemma relAbToChainAdd_smul_group (g : PresentedGroup R)
    (a : PresentedGroup.RelationAbelianization R) :
    relAbToChainAdd R (g • a) =
      cellularChainRepresentation (univ : Set (PresentationComplex R)) (coverQuo R) ℤ 1
        (PresentationComplex.fundamentalGroupHom R g) (relAbToChainAdd R a) := by
  obtain ⟨v, rfl⟩ := PresentedGroup.mk_surjective R g
  induction a using MonoidHom.RelationAbelianization.induction_on with
  | h x =>
    rw [MonoidHom.RelationAbelianization.smul_of, relAbToChainAdd_of, relAbToChainAdd_of]
    exact kerToChainFun_conj R v x

private lemma relAbToChainAdd_smul_alg (u : MonoidAlgebra ℤ (PresentedGroup R))
    (a : PresentedGroup.RelationAbelianization R) :
    relAbToChainAdd R (u • a) =
      ((cellularChainRepresentation (univ : Set (PresentationComplex R))
        (coverQuo R) ℤ 1).asAlgebraHom
        (MonoidAlgebra.mapDomainRingHom ℤ (PresentationComplex.fundamentalGroupHom R) u))
        (relAbToChainAdd R a) := by
  induction u using MonoidAlgebra.induction_on with
  | of g =>
    rw [MonoidAlgebra.of_apply, MonoidHom.RelationAbelianization.single_smul, one_smul,
      relAbToChainAdd_smul_group, MonoidAlgebra.mapDomainRingHom_apply,
      MonoidAlgebra.mapDomain_single, Representation.asAlgebraHom_single_one]
  | add u₁ u₂ hu₁ hu₂ =>
    rw [add_smul, map_add, hu₁, hu₂, map_add, map_add, LinearMap.add_apply]
  | smul r u hu =>
    rw [smul_assoc, map_zsmul, hu, map_zsmul, map_zsmul]
    rfl

private def liftedRelatorSquarePkg (r : R) :
    { F : C(I × I, UniversalCover (PresentationComplex.basepoint R)) //
      F (1, 0) = UniversalCover.basepointLift (PresentationComplex.basepoint R) ∧
      ∀ q : I × I, (F q).proj =
        TwoCellAttachment.cell (fun r : R ↦ PresentationComplex.attachingLoop r.val) r q } :=
  let y₀ := PresentationComplex.basepoint R
  let e₀ : UniversalCover y₀ := UniversalCover.basepointLift y₀
  let F_r : C(I × I, PresentationComplex R) :=
    TwoCellAttachment.cell (fun r : R ↦ PresentationComplex.attachingLoop r.val) r
  let box : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  let toProd : C(box, I × I) :=
      ⟨fun p ↦ (⟨p.val.1, p.property.1⟩, ⟨p.val.2, p.property.2⟩), by fun_prop⟩
  let fromProd : C(I × I, box) :=
      ⟨fun q ↦ ⟨(q.1.val, q.2.val), ⟨q.1.property, q.2.property⟩⟩, by fun_prop⟩
  let x10 : box := fromProd (1, 0)
  have h10 : e₀.proj = (F_r.comp toProd) x10 :=
    (UniversalCover.proj_basepointLift y₀).trans (TwoCellAttachment.cell_apply_one r 0).symm
  let hex := ((coverQuo R).isCoveringMap.existsUnique_continuousMap_lifts_of_convex
    ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)) (F_r.comp toProd) x10 e₀ h10).exists
  ⟨hex.choose.comp fromProd, hex.choose_spec.1, fun q ↦ congr_fun hex.choose_spec.2 (fromProd q)⟩

private def liftedRelatorSquare (r : R) :
    C(I × I, UniversalCover (PresentationComplex.basepoint R)) :=
  (liftedRelatorSquarePkg R r).val

private lemma liftedRelatorSquare_one_zero (r : R) :
    liftedRelatorSquare R r (1, 0) =
      UniversalCover.basepointLift (PresentationComplex.basepoint R) :=
  (liftedRelatorSquarePkg R r).property.1

private lemma proj_liftedRelatorSquare (r : R) (q : I × I) :
    (liftedRelatorSquare R r q).proj =
      TwoCellAttachment.cell (fun r : R ↦ PresentationComplex.attachingLoop r.val) r q :=
  (liftedRelatorSquarePkg R r).property.2 q

private lemma liftedRelatorSquare_apply_one (r : R) (t : I) :
    liftedRelatorSquare R r (1, t) =
      UniversalCover.basepointLift (PresentationComplex.basepoint R) := by
  refine ((coverQuo R).isCoveringMap.const_of_comp (g := fun u : I ↦ liftedRelatorSquare R r (1, u))
    (by fun_prop) (fun u v ↦ ?_) t 0).trans (liftedRelatorSquare_one_zero R r)
  rw [proj_liftedRelatorSquare, proj_liftedRelatorSquare,
    TwoCellAttachment.cell_apply_one, TwoCellAttachment.cell_apply_one]

private lemma liftedRelatorSquare_source (r : R) (s : I) :
    liftedRelatorSquare R r (s, 0) =
      UniversalCover.basepointLift (PresentationComplex.basepoint R) := by
  refine ((coverQuo R).isCoveringMap.const_of_comp (g := fun u : I ↦ liftedRelatorSquare R r (u, 0))
    (by fun_prop) (fun u v ↦ ?_) s 1).trans (liftedRelatorSquare_one_zero R r)
  rw [proj_liftedRelatorSquare, proj_liftedRelatorSquare,
    TwoCellAttachment.cell_source, TwoCellAttachment.cell_source]

private lemma liftedRelatorSquare_target (r : R) (s : I) :
    liftedRelatorSquare R r (s, 1) =
      UniversalCover.basepointLift (PresentationComplex.basepoint R) := by
  refine ((coverQuo R).isCoveringMap.const_of_comp (g := fun u : I ↦ liftedRelatorSquare R r (u, 1))
    (by fun_prop) (fun u v ↦ ?_) s 1).trans (liftedRelatorSquare_apply_one R r 1)
  rw [proj_liftedRelatorSquare, proj_liftedRelatorSquare,
    TwoCellAttachment.cell_target, TwoCellAttachment.cell_target]

private lemma liftedRelatorSquare_apply_zero (r : R) (t : I) :
    liftedRelatorSquare R r (0, t) =
      ((liftedKernelLoop R (PresentationComplex.attachingLoop r.val) (by
          rw [PresentationComplex.circleFundamentalGroupMulEquiv_attachingLoop]
          exact PresentedGroup.one_of_mem r.property) t : skeletonObj (coverSet R) 2) :
        UniversalCover (PresentationComplex.basepoint R)) := by
  let y₀ := PresentationComplex.basepoint R
  let e₀ : UniversalCover y₀ := UniversalCover.basepointLift y₀
  let δ := (PresentationComplex.attachingLoop r.val).map (PresentationComplex.incl R).continuous
  have hδ0 : δ.toContinuousMap 0 = e₀.proj :=
    δ.source.trans (UniversalCover.proj_basepointLift y₀).symm
  let g0 : C(I, UniversalCover y₀) := ⟨fun u ↦ liftedRelatorSquare R r (0, u), by fun_prop⟩
  have hg0 : g0 = (coverQuo R).isCoveringMap.liftPath δ.toContinuousMap e₀ hδ0 := by
    rw [(coverQuo R).isCoveringMap.eq_liftPath_iff']
    refine ⟨?_, liftedRelatorSquare_source R r 0⟩
    ext u
    change (liftedRelatorSquare R r (0, u)).proj = δ u
    rw [proj_liftedRelatorSquare, TwoCellAttachment.cell_apply_zero]
    rfl
  exact (DFunLike.congr_fun hg0 t).trans (coe_liftedKernelLoop_apply R _ _ t).symm

private def liftedRelatorCell (r : R) : cell (coverSet R) 2 :=
  let i₀ : cell (univ : Set (PresentationComplex R)) 2 :=
    (PresentationComplex.cellTwoEquiv R).symm r
  let z0 : closedBall (0 : Fin 2 → ℝ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  let q0 : I × I := Homeomorph.piFinTwo (fun _ ↦ I) ((cubeHomeomorphClosedBall (Fin 2)).symm z0)
  have hproj0 : liftedRelatorSquare R r q0 ∈ (UniversalCover.proj :
      UniversalCover (PresentationComplex.basepoint R) → _) ⁻¹' {map 2 i₀ 0} := by
    change (liftedRelatorSquare R r q0).proj = map 2 i₀ z0
    rw [proj_liftedRelatorSquare, PresentationComplex.map_cellTwoEquiv_symm,
      TwoCellAttachment.diskCell_apply, diskHomeomorphCube_apply, Homeomorph.apply_symm_apply]
    rfl
  (cellPreimageEquiv (univ : Set (PresentationComplex R)) (coverQuo R).isCoveringMap 2).symm
    ⟨i₀, ⟨liftedRelatorSquare R r q0, hproj0⟩⟩

private lemma cellPreimageEquiv_liftedRelatorCell_fst (r : R) :
    (cellPreimageEquiv (univ : Set (PresentationComplex R)) (coverQuo R).isCoveringMap 2
      (liftedRelatorCell R r)).1 = (PresentationComplex.cellTwoEquiv R).symm r := by
  unfold liftedRelatorCell; dsimp only; rw [Equiv.apply_symm_apply]

private lemma map_liftedRelatorCell (r : R) (y : closedBall (0 : Fin 2 → ℝ) 1) :
    map (C := coverSet R) 2 (liftedRelatorCell R r) y =
      liftedRelatorSquare R r
        (Homeomorph.piFinTwo (fun _ ↦ I) ((cubeHomeomorphClosedBall (Fin 2)).symm y)) := by
  have _ : PreconnectedSpace (closedBall (0 : Fin 2 → ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall 0 1).isPreconnected
  let z0 : closedBall (0 : Fin 2 → ℝ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  refine congr_fun ((coverQuo R).isCoveringMap.eq_of_comp_eq
    (g₁ := fun w : closedBall (0 : Fin 2 → ℝ) 1 ↦
      map (C := coverSet R) 2 (liftedRelatorCell R r) w)
    (g₂ := fun w : closedBall (0 : Fin 2 → ℝ) 1 ↦
      liftedRelatorSquare R r
        (Homeomorph.piFinTwo (fun _ ↦ I) ((cubeHomeomorphClosedBall (Fin 2)).symm w)))
    (continuous_map_closedBall (C := coverSet R) (liftedRelatorCell R r))
    (by fun_prop) ?_ z0 ?_) y
  · funext w
    have h1 : (map (C := coverSet R) 2 (liftedRelatorCell R r) w).proj =
        map 2 ((PresentationComplex.cellTwoEquiv R).symm r) w := by
      unfold liftedRelatorCell
      exact apply_map_cellPreimageEquiv_symm _ (coverQuo R).isCoveringMap _ w.property
    change (map (C := coverSet R) 2 (liftedRelatorCell R r) w).proj =
      (liftedRelatorSquare R r _).proj
    rw [h1, proj_liftedRelatorSquare, PresentationComplex.map_cellTwoEquiv_symm,
      TwoCellAttachment.diskCell_apply, diskHomeomorphCube_apply, Homeomorph.apply_symm_apply]
    rfl
  · change map (C := coverSet R) 2 (liftedRelatorCell R r) 0 = _
    unfold liftedRelatorCell
    exact map_cellPreimageEquiv_symm_zero _ (coverQuo R).isCoveringMap _

private lemma cellAttachingMap_liftedRelatorCell (r : R) :
    cellAttachingMap (C := coverSet R) (liftedRelatorCell R r) =
      universalBoundaryToCircle ≫
        TopCat.ofHom
          (liftedKernelLoop R (PresentationComplex.attachingLoop r.val) (by
            rw [PresentationComplex.circleFundamentalGroupMulEquiv_attachingLoop]
            exact PresentedGroup.one_of_mem r.property)).toCircle := by
  refine ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
  change (cellAttachingMap (C := coverSet R) (liftedRelatorCell R r) z :
    UniversalCover (PresentationComplex.basepoint R)) = _
  rw [coe_cellAttachingMap_apply, map_liftedRelatorCell, ← diskHomeomorphCube_apply]
  have hmem : Homeomorph.piFinTwo (fun _ ↦ I)
      (diskHomeomorphCube 2 (TopCat.diskBoundaryInclusion 2 z)) ∉ Ioo (0 : I) 1 ×ˢ Ioo (0 : I) 1 :=
    (piFinTwo_diskHomeomorphCube_notMem_iff _).2 ⟨z, rfl⟩
  have hub := universalBoundaryToCircle_eq z
  dsimp only at hub
  change liftedRelatorSquare R r
      (Homeomorph.piFinTwo (fun _ ↦ I) (diskHomeomorphCube 2 (TopCat.diskBoundaryInclusion 2 z))) =
    ((liftedKernelLoop R (PresentationComplex.attachingLoop r.val) _).toCircle
      (universalBoundaryToCircle z) : UniversalCover (PresentationComplex.basepoint R))
  rw [hub]
  generalize Homeomorph.piFinTwo (fun _ ↦ I)
      (diskHomeomorphCube 2 (TopCat.diskBoundaryInclusion 2 z)) = q at hmem ⊢
  rcases q with ⟨q1, q2⟩
  by_cases h0 : q1 = 0
  · subst h0
    rw [ite_eq_left rfl, Path.toCircle_unitToCircle]
    exact liftedRelatorSquare_apply_zero R r q2
  · rw [ite_eq_right h0, Path.toCircle_one]
    rcases unitInterval.notMem_Ioo_prod_Ioo_iff.1 hmem with hq10 | hq11 | hq20 | hq21
    · exact absurd hq10 h0
    · dsimp only at hq11; subst hq11; exact liftedRelatorSquare_apply_one R r q2
    · dsimp only at hq20; subst hq20; exact liftedRelatorSquare_source R r q1
    · dsimp only at hq21; subst hq21; exact liftedRelatorSquare_target R r q1

end PerPresentation

private theorem exists_universalBoundaryCoeff :
    ∃ c₀ : ℤ, ∀ {S : Type} (R : Set (FreeGroup S)) (r : R),
      let _ : CWComplex (coverSet R) := cwComplexPreimage _ (coverQuo R).isCoveringMap
      have _ : T2Space (UniversalCover (PresentationComplex.basepoint R)) :=
        (coverQuo R).isCoveringMap.t2Space
      (cellularDifferential (coverSet R) (ModuleCat.of ℤ ℤ) 1).hom
          (cellularChainBasis (coverSet R) ℤ 2 (liftedRelatorCell R r)) =
        c₀ • relAbToChainAdd R (PresentedGroup.RelationAbelianization.ofRelator r.property) := by
  let sphGen : ((singularChains ℤ).obj (TopCat.diskBoundary.{0} 2)).homology 1 :=
    (reducedSingularHomologyι (ModuleCat.of ℤ ℤ) 1).app (TopCat.diskBoundary.{0} 2)
      ((reducedSingularHomologyTopCatSphereIso (ModuleCat.of ℤ ℤ) 1).inv 1)
  let u₀ : ((singularChains ℤ).obj (TopCat.of Circle)).homology 1 :=
    (SSet.homologyMap (TopCat.toSSet.map universalBoundaryToCircle) (ModuleCat.of ℤ ℤ) 1).hom sphGen
  let a₀ : Additive (Group.Abelianization (FundamentalGroup Circle (1 : Circle))) :=
    (HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of Circle) (1 : Circle)
      (RingEquiv.refl ℤ)).symm u₀
  obtain ⟨g₀, hg₀⟩ := Quot.exists_rep a₀.toMul
  let c₀ : ℤ := Multiplicative.toAdd (Circle.fundamentalGroupMulEquiv (1 : Circle) g₀)
  have hg₀_eq : g₀ =
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Circle.expLoop)) ^ c₀ := by
    apply (Circle.fundamentalGroupMulEquiv (1 : Circle)).injective
    rw [map_zpow, Circle.fundamentalGroupMulEquiv_expLoop]
    change _ = Multiplicative.ofAdd (c₀ • (1 : ℤ))
    rw [zsmul_one]
    exact (ofAdd_toAdd _).symm
  have hu₀ : u₀ = c₀ • HurewiczOne.H₁AddEquivHomology ℤ (TopCat.of Circle)
      (HurewiczOne.loopClass ℤ Circle.expLoop) := by
    have ha₀ : u₀ = HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of Circle) (1 : Circle)
        (RingEquiv.refl ℤ) a₀ :=
      ((HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of Circle)
        (1 : Circle) (RingEquiv.refl ℤ)).apply_symm_apply u₀).symm
    have ha₀_mul : a₀ = c₀ • Additive.ofMul
        (Group.Abelianization.of (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk Circle.expLoop))) := by
      have hmk := hg₀
      rw [Group.Abelianization.mk_eq_of, hg₀_eq, map_zpow] at hmk
      rw [← ofMul_toMul a₀, ← hmk, ofMul_zpow]
    rw [ha₀, ha₀_mul, map_zsmul, HurewiczOne.hurewiczHomologyAddEquiv_ofMul_of_mk]
  refine ⟨c₀, fun {S} R r ↦ ?_⟩
  dsimp only
  let _ : CWComplex (coverSet R) := cwComplexPreimage _ (coverQuo R).isCoveringMap
  have _ : T2Space (UniversalCover (PresentationComplex.basepoint R)) :=
    (coverQuo R).isCoveringMap.t2Space
  let l := liftedKernelLoop R (PresentationComplex.attachingLoop r.val) (by
    rw [PresentationComplex.circleFundamentalGroupMulEquiv_attachingLoop]
    exact PresentedGroup.one_of_mem r.property)
  have hδ := skeletonPairδ_cellularChainBasis (coverSet R) ℤ 1 (liftedRelatorCell R r)
  have hdiff : (cellularDifferential (coverSet R) (ModuleCat.of ℤ ℤ) 1).hom
      (cellularChainBasis (coverSet R) ℤ 2 (liftedRelatorCell R r)) =
      (skeletonPairπ (coverSet R) (ModuleCat.of ℤ ℤ) 1).hom
        ((skeletonPairδ (coverSet R) (ModuleCat.of ℤ ℤ) 1).hom
          (cellularChainBasis (coverSet R) ℤ 2 (liftedRelatorCell R r))) := by
    rw [cellularDifferential_eq_skeletonPairδ_comp_skeletonPairπ]
    rfl
  rw [hdiff, hδ, cellAttachingMap_liftedRelatorCell, Functor.map_comp, SSet.homologyMap_comp]
  have hcomp :
      ((SSet.homologyMap (TopCat.toSSet.map universalBoundaryToCircle) (ModuleCat.of ℤ ℤ) 1 ≫
        SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom l.toCircle)) (ModuleCat.of ℤ ℤ) 1).hom
        sphGen) =
      (HomologicalComplex.homologyMap ((singularChains ℤ).map (TopCat.ofHom l.toCircle)) 1).hom
        u₀ := rfl
  rw [hcomp, hu₀, map_zsmul,
    HurewiczOne.homologyMap_H₁AddEquivHomology_loopClass (TopCat.ofHom l.toCircle) Circle.expLoop]
  have hexp_map : ∀ t : I, (Circle.expLoop.map l.toCircle.continuous) t = l t := fun t ↦ by
    change l.toCircle (Circle.expLoop t) = l t
    rw [Circle.expLoop_apply, l.toCircle_exp]
  rw [HurewiczOne.loopClass_eq_of_apply_eq _ l hexp_map]
  have hπ_zsmul :
      (skeletonPairπ (coverSet R) (ModuleCat.of ℤ ℤ) 1).hom
        (c₀ • HurewiczOne.H₁AddEquivHomology ℤ (skeletonObj (coverSet R) 2)
          (HurewiczOne.loopClass ℤ l)) =
      c₀ • (skeletonPairπ (coverSet R) (ModuleCat.of ℤ ℤ) 1).hom
        (HurewiczOne.H₁AddEquivHomology ℤ (skeletonObj (coverSet R) 2)
          (HurewiczOne.loopClass ℤ l)) :=
    map_zsmul (skeletonPairπ (coverSet R) (ModuleCat.of ℤ ℤ) 1).hom c₀ _
  exact hπ_zsmul.trans (by
    rw [PresentedGroup.RelationAbelianization.ofRelator_def, relAbToChainAdd_of]; rfl)

private theorem exists_universalBoundarySign :
    ∃ ε₀ : ℤˣ, ∀ {S : Type} (R : Set (FreeGroup S)) (r : R),
      let _ : CWComplex (coverSet R) := cwComplexPreimage _ (coverQuo R).isCoveringMap
      have _ : T2Space (UniversalCover (PresentationComplex.basepoint R)) :=
        (coverQuo R).isCoveringMap.t2Space
      (cellularDifferential (coverSet R) (ModuleCat.of ℤ ℤ) 1).hom
          (cellularChainBasis (coverSet R) ℤ 2 (liftedRelatorCell R r)) =
        (ε₀ : ℤ) • relAbToChainAdd R
            (PresentedGroup.RelationAbelianization.ofRelator r.property) := by
  obtain ⟨c₀, hc₀⟩ := exists_universalBoundaryCoeff
  let a₀ : FreeGroup PUnit.{1} := FreeGroup.of PUnit.unit
  let R₀ : Set (FreeGroup PUnit.{1}) := {a₀}
  let r₀ : R₀ := ⟨a₀, Set.mem_singleton a₀⟩
  have hsub_pres : Subsingleton (PresentedGroup R₀) := by
    refine ⟨fun x y ↦ ?_⟩
    have hone : ∀ g : PresentedGroup R₀, g = 1 := by
      intro g
      obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective R₀ g
      induction w using FreeGroup.induction_on with
      | one => exact map_one _
      | of u => cases u; exact PresentedGroup.one_of_mem (Set.mem_singleton a₀)
      | inv_of u ih => rw [map_inv, ih, inv_one]
      | mul w₁ w₂ ih₁ ih₂ => rw [map_mul, ih₁, ih₂, mul_one]
    exact (hone x).trans (hone y).symm
  have _ : Subsingleton
      (FundamentalGroup (PresentationComplex R₀) (PresentationComplex.basepoint R₀)) :=
    (PresentationComplex.fundamentalGroupMulEquiv R₀).subsingleton
  let _ : CWComplex (coverSet R₀) := cwComplexPreimage _ (coverQuo R₀).isCoveringMap
  have _ : T2Space (UniversalCover (PresentationComplex.basepoint R₀)) :=
    (coverQuo R₀).isCoveringMap.t2Space
  have hsub_fib : ∀ b : PresentationComplex R₀,
      Subsingleton ((UniversalCover.proj :
        UniversalCover (PresentationComplex.basepoint R₀) → PresentationComplex R₀) ⁻¹' {b}) := by
    intro b
    refine ⟨fun ⟨e, he⟩ ⟨e', he'⟩ ↦ Subtype.ext ?_⟩
    obtain ⟨g, hg⟩ := (coverQuo R₀).apply_eq_iff_mem_orbit.1 (he'.trans he.symm)
    have hsmul : g • e = e' := hg
    rw [Subsingleton.elim g 1, one_smul] at hsmul
    exact hsmul
  have hsub0 : Subsingleton (cell (coverSet R₀) 0) :=
    ⟨fun c₁ c₂ ↦ (cellPreimageEquiv (univ : Set (PresentationComplex R₀))
      (coverQuo R₀).isCoveringMap 0).injective <| by
      rcases cellPreimageEquiv _ (coverQuo R₀).isCoveringMap 0 c₁ with ⟨j₁, ej₁⟩
      rcases cellPreimageEquiv _ (coverQuo R₀).isCoveringMap 0 c₂ with ⟨j₂, ej₂⟩
      obtain rfl : j₁ = j₂ := Subsingleton.elim j₁ j₂
      exact Sigma.ext rfl (heq_of_eq ((hsub_fib _).elim ej₁ ej₂))⟩
  have hd0 : cellularDifferential (coverSet R₀) (ModuleCat.of ℤ ℤ) 0 = 0 := by
    rw [cellularDifferential_eq_zero_iff]
    intro i j
    rw [cellularIncidence_zero]
    have hmem_open : ∀ p : skeletonObj (coverSet R₀) 1,
        (p : UniversalCover (PresentationComplex.basepoint R₀)) ∈
          openCell (C := coverSet R₀) 0 i := by
      intro p
      have hp := p.property
      simp only [SetLike.mem_coe, CWComplex.mem_skeletonLT_iff] at hp
      obtain ⟨m, hm, i', x, hx, hxp⟩ := hp
      have hm0 : m = 0 := by
        have hm1 : m < 1 := by exact_mod_cast hm
        omega
      subst hm0
      rw [Subsingleton.elim i' i] at hxp
      exact ⟨x, hx, hxp⟩
    rw [ite_eq_left (hmem_open _), ite_eq_left (hmem_open _), sub_self]
  let K := cellularChainComplex (coverSet R₀) (ModuleCat.of ℤ ℤ)
  have hK_zero : IsZero (K.homology 1) := by
    let Y₀ := PresentationComplex R₀
    let y₀ := PresentationComplex.basepoint R₀
    have _ : SimplyConnectedSpace (UniversalCover y₀) := UniversalCover.simplyConnectedSpace y₀
    have hsub_fg : Subsingleton
        (FundamentalGroup (TopCat.of (UniversalCover y₀)) (UniversalCover.basepointLift y₀)) :=
      SimplyConnectedSpace.instSubsingletonFundamentalGroup (X := UniversalCover y₀)
        (UniversalCover.basepointLift y₀)
    have hsub_ab : Subsingleton (Additive (Group.Abelianization
        (FundamentalGroup (TopCat.of (UniversalCover y₀)) (UniversalCover.basepointLift y₀)))) :=
      ⟨fun a b ↦ by
        apply Additive.toMul.injective
        obtain ⟨ga, ha⟩ := Quot.exists_rep a.toMul
        obtain ⟨gb, hb⟩ := Quot.exists_rep b.toMul
        rw [Group.Abelianization.mk_eq_of] at ha hb
        rw [← ha, ← hb, hsub_fg.elim ga gb]⟩
    have hsub_sing : Subsingleton
        (((singularChains ℤ).obj (TopCat.of (UniversalCover y₀))).homology 1) :=
      (HurewiczOne.hurewiczHomologyAddEquiv
        (X := TopCat.of (UniversalCover y₀)) (UniversalCover.basepointLift y₀)
        (RingEquiv.refl ℤ)).symm.subsingleton
    have hzero_sing : IsZero
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
          (TopCat.of (UniversalCover y₀))) :=
      @ModuleCat.isZero_of_subsingleton _ _ _ hsub_sing
    have hzero_for : IsZero
        ((((forget₂ (Rep.{0} ℤ (FundamentalGroup Y₀ y₀))
          (ModuleCat.{0} ℤ)).mapHomologicalComplex _).obj
          (universalCoverCellularChainComplexRep Y₀ y₀ ℤ)).homology 1) :=
      hzero_sing.of_iso (universalCoverCellularSingularHomologyIso Y₀ y₀ ℤ 1)
    let isoK : (((forget₂ (Rep.{0} ℤ (FundamentalGroup Y₀ y₀))
          (ModuleCat.{0} ℤ)).mapHomologicalComplex _).obj
          (universalCoverCellularChainComplexRep Y₀ y₀ ℤ)).homology 1 ≅ K.homology 1 :=
      (HomologicalComplex.homologyFunctor _ _ 1).mapIso
        (eqToIso (congrArg
          (((forget₂ (Rep.{0} ℤ (FundamentalGroup Y₀ y₀))
            (ModuleCat.{0} ℤ)).mapHomologicalComplex _).obj)
          (universalCoverCellularChainComplexRep_def Y₀ y₀ ℤ)) ≪≫
          cellularChainComplexRepForget₂Iso (univ : Set Y₀) (coverQuo R₀) ℤ)
    exact hzero_for.of_iso isoK.symm
  have hexact : K.ExactAt 1 :=
    (HomologicalComplex.exactAt_iff_isZero_homology K 1).2 hK_zero
  have hd10 : K.d 1 0 = 0 := by rw [cellularChainComplex_d, hd0, zero_comp, comp_zero]
  let i₁ : cell (univ : Set (PresentationComplex R₀)) 1 :=
    (PresentationComplex.cellOneEquiv R₀).symm PUnit.unit
  obtain ⟨e₁, he₁⟩ := (coverQuo R₀).surjective (map 1 i₁ 0)
  let cLift1 : cell (coverSet R₀) 1 :=
    (cellPreimageEquiv (univ : Set (PresentationComplex R₀)) (coverQuo R₀).isCoveringMap 1).symm
      ⟨i₁, ⟨e₁, he₁⟩⟩
  let eqK1 := eqToIso (cellularChainComplex_X (coverSet R₀) (ModuleCat.of ℤ ℤ) 1)
  let eqK2 := eqToIso (cellularChainComplex_X (coverSet R₀) (ModuleCat.of ℤ ℤ) 2)
  let b₁ : K.X 1 := eqK1.inv.hom (cellularChainBasis (coverSet R₀) ℤ 1 cLift1)
  have hexact' : (ShortComplex.mk (K.d 2 1) (K.d 1 0) (K.d_comp_d 2 1 0)).Exact :=
    HomologicalComplex.exactAt_iff' K 2 1 0 (by simp) (by simp) |>.1 hexact
  have hb₁0 : (K.d 1 0).hom b₁ = 0 := by rw [hd10]; rfl
  obtain ⟨u₂, hu₂⟩ := ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hexact'
    b₁).1 hb₁0
  have huniq2 : ∀ c : cell (coverSet R₀) 2, c = liftedRelatorCell R₀ r₀ := by
    intro c
    apply (cellPreimageEquiv (univ : Set (PresentationComplex R₀))
      (coverQuo R₀).isCoveringMap 2).injective
    have hfst : (cellPreimageEquiv _ (coverQuo R₀).isCoveringMap 2 c).1 =
        (cellPreimageEquiv _ (coverQuo R₀).isCoveringMap 2 (liftedRelatorCell R₀ r₀)).1 := by
      apply (PresentationComplex.cellTwoEquiv R₀).injective; apply Subtype.ext
      have hc := ((PresentationComplex.cellTwoEquiv R₀)
        (cellPreimageEquiv _ (coverQuo R₀).isCoveringMap 2 c).1).property
      have hr := ((PresentationComplex.cellTwoEquiv R₀)
        (cellPreimageEquiv _ (coverQuo R₀).isCoveringMap 2 (liftedRelatorCell R₀ r₀)).1).property
      rw [Set.mem_singleton_iff] at hc hr; exact hc.trans hr.symm
    rcases hc' : cellPreimageEquiv _ (coverQuo R₀).isCoveringMap 2 c with ⟨j, ej⟩
    rcases hr' : cellPreimageEquiv _ (coverQuo R₀).isCoveringMap 2 (liftedRelatorCell R₀ r₀) with
      ⟨j', ej'⟩
    rw [hc', hr'] at hfst
    obtain rfl : j = j' := hfst
    exact Sigma.ext rfl (heq_of_eq ((hsub_fib _).elim ej ej'))
  let v₂ := eqK2.hom.hom u₂
  let m : ℤ := (cellularChainBasis (coverSet R₀) ℤ 2).repr v₂ (liftedRelatorCell R₀ r₀)
  have hv₂_eq : v₂ = m • cellularChainBasis (coverSet R₀) ℤ 2 (liftedRelatorCell R₀ r₀) := by
    apply (cellularChainBasis (coverSet R₀) ℤ 2).repr.injective; ext c
    rw [huniq2 c, map_zsmul, Module.Basis.repr_self, smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]
  have hd_eq : eqK1.hom.hom ((K.d 2 1).hom u₂) =
      (cellularDifferential (coverSet R₀) (ModuleCat.of ℤ ℤ) 1).hom v₂ := by
    have hcomp : K.d 2 1 ≫ eqK1.hom =
        eqK2.hom ≫ cellularDifferential (coverSet R₀) (ModuleCat.of ℤ ℤ) 1 := by
      dsimp only [K, eqK1, eqK2, eqToIso.hom]
      rw [cellularChainComplex_d, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.comp_id]
    exact congrArg (fun f ↦ f.hom u₂) hcomp
  have hb₁_eq : eqK1.hom.hom b₁ = cellularChainBasis (coverSet R₀) ℤ 1 cLift1 := by
    dsimp only [b₁]
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.inv_hom_id, ModuleCat.hom_id,
      LinearMap.id_apply]
  have hu₂' : (cellularDifferential (coverSet R₀) (ModuleCat.of ℤ ℤ) 1).hom v₂ =
      cellularChainBasis (coverSet R₀) ℤ 1 cLift1 := by rw [← hd_eq, hu₂, hb₁_eq]
  rw [hv₂_eq, map_zsmul, hc₀ R₀ r₀, smul_smul] at hu₂'
  let k : ℤ := (cellularChainBasis (coverSet R₀) ℤ 1).repr
    (relAbToChainAdd R₀ (PresentedGroup.RelationAbelianization.ofRelator r₀.property)) cLift1
  have hcoord := congrArg (fun v ↦ (cellularChainBasis (coverSet R₀) ℤ 1).repr v cLift1) hu₂'
  rw [map_zsmul, smul_apply, smul_eq_mul, Module.Basis.repr_self,
    Finsupp.single_eq_same] at hcoord
  have hunit : IsUnit c₀ := IsUnit.of_mul_eq_one (m * k) (by linear_combination hcoord)
  exact ⟨hunit.unit, fun {S} R r ↦ by rw [IsUnit.unit_spec]; exact hc₀ R r⟩

end UniversalCoverRelationBridge

/-! ### 3. Public API: Free Basis of $C_2(\widetilde Y)$ and Relation-Module Comparison -/

section PublicPresentationBridge

variable {S : Type} (R : Set (FreeGroup S))

private def chosenTwoCellLift :
    cell (univ : Set (PresentationComplex R)) 2 →
      let _ : CWComplex (coverSet R) := cwComplexPreimage _ (coverQuo R).isCoveringMap
      cell (coverSet R) 2 :=
  fun i ↦ liftedRelatorCell R (PresentationComplex.cellTwoEquiv R i)

private lemma chosenTwoCellLift_fst (i : cell (univ : Set (PresentationComplex R)) 2) :
    let _ : CWComplex (coverSet R) := cwComplexPreimage _ (coverQuo R).isCoveringMap
    (cellPreimageEquiv (univ : Set (PresentationComplex R)) (coverQuo R).isCoveringMap 2
      (chosenTwoCellLift R i)).1 = i := by
  rw [chosenTwoCellLift, cellPreimageEquiv_liftedRelatorCell_fst, Equiv.symm_apply_apply]

/-- Reindexing isomorphism `Rep.free ℤ G α ≅ Rep.free ℤ G β` induced by an equivalence
`e : α ≃ β`. -/
private def repFreeCongr {G α β : Type} [Group G] (e : α ≃ β) :
    Rep.free ℤ G α ≅ Rep.free ℤ G β where
  hom := Rep.freeLift ℤ G (Rep.free ℤ G β) fun a ↦ Finsupp.single (e a) (MonoidAlgebra.single 1 1)
  inv := Rep.freeLift ℤ G (Rep.free ℤ G α)
    fun b ↦ Finsupp.single (e.symm b) (MonoidAlgebra.single 1 1)
  hom_inv_id := by
    apply Rep.free_ext
    intro a
    simp [Rep.freeLift, Representation.freeLift_single_single]
  inv_hom_id := by
    apply Rep.free_ext
    intro b
    simp [Rep.freeLift, Representation.freeLift_single_single]

/-- Canonical $\mathbb{Z}[\pi_1(Y, y_0)]$-equivariant isomorphism identifying
$C_2(\widetilde Y; \mathbb{Z})$ with the free $\mathbb{Z}[\pi_1(Y, y_0)]$-module on the relator
set $R$. -/
def presentationC2IsoFree :
    (universalCoverCellularChainComplexRep (PresentationComplex R)
        (PresentationComplex.basepoint R) ℤ).X 2 ≅
      Rep.free ℤ (FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R)) R :=
  eqToIso (universalCoverCellularChainComplexRep_X (PresentationComplex R)
      (PresentationComplex.basepoint R) ℤ 2) ≪≫
    cellularChainRepIsoFree (univ : Set (PresentationComplex R)) (coverQuo R) ℤ
      (chosenTwoCellLift R) (chosenTwoCellLift_fst R) ≪≫
    repFreeCongr (PresentationComplex.cellTwoEquiv R)

/-- The canonical free $\mathbb{Z}[\pi_1(Y, y_0)]$-basis element $\hat e_r \in C_2(\widetilde Y;
\mathbb{Z})$ corresponding to a relator $r \in R$. -/
def presentationTwoCellBasisElem (r : R) :
    (universalCoverCellularChainComplexRep (PresentationComplex R)
        (PresentationComplex.basepoint R) ℤ).X 2 :=
  (presentationC2IsoFree R).inv.hom (Finsupp.single r (MonoidAlgebra.single 1 1))

/-- Definitional unfolding of `AlgebraicTopology.presentationTwoCellBasisElem`. -/
theorem presentationTwoCellBasisElem_def (r : R) :
    presentationTwoCellBasisElem R r =
      (presentationC2IsoFree R).inv.hom (Finsupp.single r (MonoidAlgebra.single 1 1)) := (rfl)

@[simp]
theorem presentationC2IsoFree_hom_presentationTwoCellBasisElem (r : R) :
    (presentationC2IsoFree R).hom.hom (presentationTwoCellBasisElem R r) =
      Finsupp.single r (MonoidAlgebra.single 1 1) := by
  rw [presentationTwoCellBasisElem_def]
  exact congrArg (fun f ↦ f.hom (Finsupp.single r (MonoidAlgebra.single 1 1)))
    (presentationC2IsoFree R).inv_hom_id

@[simp]
theorem presentationC2IsoFree_inv_single (r : R) :
    (presentationC2IsoFree R).inv.hom (Finsupp.single r (MonoidAlgebra.single 1 1)) =
      presentationTwoCellBasisElem R r := (rfl)

private lemma presentationTwoCellBasisElem_eq_basis (r : R) :
    let _ : CWComplex (coverSet R) := cwComplexPreimage _ (coverQuo R).isCoveringMap
    have _ : T2Space (UniversalCover (PresentationComplex.basepoint R)) :=
      (coverQuo R).isCoveringMap.t2Space
    ((eqToHom (universalCoverCellularChainComplexRep_X
        (PresentationComplex R) (PresentationComplex.basepoint R) ℤ 2)).hom
      (presentationTwoCellBasisElem R r) :
        (cellularChainGroup (coverSet R) (ModuleCat.of ℤ ℤ) 2 : ModuleCat ℤ)) =
      cellularChainBasis (coverSet R) ℤ 2 (liftedRelatorCell R r) := by
  let _ : CWComplex (coverSet R) := cwComplexPreimage _ (coverQuo R).isCoveringMap
  have _ : T2Space (UniversalCover (PresentationComplex.basepoint R)) :=
    (coverQuo R).isCoveringMap.t2Space
  let _ := cellPreimageMulAction (univ : Set (PresentationComplex R)) (coverQuo R) 2
  rw [presentationTwoCellBasisElem_def]
  dsimp only [presentationC2IsoFree, Iso.trans_inv, eqToIso.inv, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply]
  have hrep : (repFreeCongr (G := FundamentalGroup (PresentationComplex R)
      (PresentationComplex.basepoint R)) (PresentationComplex.cellTwoEquiv R)).inv.hom
      (Finsupp.single r (MonoidAlgebra.single 1 1)) =
      Finsupp.single ((PresentationComplex.cellTwoEquiv R).symm r)
        (MonoidAlgebra.single 1 1) := by
    simp [repFreeCongr, Rep.freeLift, Representation.freeLift_single_single]
  rw [hrep]
  have hcancel : ∀ v, (eqToHom (universalCoverCellularChainComplexRep_X
        (PresentationComplex R) (PresentationComplex.basepoint R) ℤ 2)).hom
      ((eqToHom (universalCoverCellularChainComplexRep_X
        (PresentationComplex R) (PresentationComplex.basepoint R) ℤ 2).symm).hom v) = v :=
    fun v ↦ by
      rw [← Representation.IntertwiningMap.comp_apply, ← Rep.hom_comp, eqToHom_trans,
        eqToHom_refl, Rep.hom_id, Representation.IntertwiningMap.id_apply]
  rw [hcancel, cellularChainRepIsoFree_inv_hom_single, one_smul]
  change cellularChainBasis (coverSet R) ℤ 2
    (liftedRelatorCell R (PresentationComplex.cellTwoEquiv R
      ((PresentationComplex.cellTwoEquiv R).symm r))) = _
  rw [Equiv.apply_symm_apply]

/-- The additive homomorphism from `PresentedGroup.RelationAbelianization R` into
$C_1(\widetilde Y; \mathbb{Z}) = (\mathrm{universalCoverCellularChainComplexRep}\, Y\, y_0\,
\mathbb{Z}).X\, 1$. -/
def presentationRelAbToC1 :
    PresentedGroup.RelationAbelianization R →+
      (universalCoverCellularChainComplexRep (PresentationComplex R)
        (PresentationComplex.basepoint R) ℤ).X 1 :=
  let _ : CWComplex (coverSet R) := cwComplexPreimage _ (coverQuo R).isCoveringMap
  have _ : T2Space (UniversalCover (PresentationComplex.basepoint R)) :=
    (coverQuo R).isCoveringMap.t2Space
  (eqToHom (universalCoverCellularChainComplexRep_X (PresentationComplex R)
      (PresentationComplex.basepoint R) ℤ 1).symm).hom.toLinearMap.toAddMonoidHom.comp
    (relAbToChainAdd R)

private lemma intertwiningMap_map_asAlgebraHom
    {G : Type} [Group G] {A B : Rep.{0} ℤ G} (f : A ⟶ B) (u : MonoidAlgebra ℤ G) (x : A) :
    f.hom ((A.ρ.asAlgebraHom u) x) = (B.ρ.asAlgebraHom u) (f.hom x) := by
  induction u using MonoidAlgebra.induction_on with
  | of g =>
    rw [Representation.asAlgebraHom_of, Representation.asAlgebraHom_of]
    exact LinearMap.congr_fun (f.hom.isIntertwining' g) x
  | add u₁ u₂ hu₁ hu₂ =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hu₁, hu₂]
  | smul c u hu =>
    rw [map_zsmul, map_zsmul, show (c • A.ρ.asAlgebraHom u) x = c • (A.ρ.asAlgebraHom u) x from rfl,
      show (c • B.ρ.asAlgebraHom u) (f.hom x) = c • (B.ρ.asAlgebraHom u) (f.hom x) from rfl,
      map_zsmul, hu]

/-- Equivariance of `AlgebraicTopology.presentationRelAbToC1` with respect to the integral group
ring $\mathbb{Z}[\mathrm{PresentedGroup}\,R]$ acting via
`PresentationComplex.fundamentalGroupHom R`. -/
theorem presentationRelAbToC1_smul_alg (u : MonoidAlgebra ℤ (PresentedGroup R))
    (a : PresentedGroup.RelationAbelianization R) :
    presentationRelAbToC1 R (u • a) =
      (((universalCoverCellularChainComplexRep (PresentationComplex R)
          (PresentationComplex.basepoint R) ℤ).X 1).ρ.asAlgebraHom
        (MonoidAlgebra.mapDomainRingHom ℤ (PresentationComplex.fundamentalGroupHom R) u))
        (presentationRelAbToC1 R a) := by
  let _ : CWComplex (coverSet R) := cwComplexPreimage _ (coverQuo R).isCoveringMap
  have _ : T2Space (UniversalCover (PresentationComplex.basepoint R)) :=
    (coverQuo R).isCoveringMap.t2Space
  let eq1 := eqToHom (universalCoverCellularChainComplexRep_X (PresentationComplex R)
      (PresentationComplex.basepoint R) ℤ 1).symm
  change eq1.hom (relAbToChainAdd R (u • a)) = _
  rw [relAbToChainAdd_smul_alg R u a]
  exact intertwiningMap_map_asAlgebraHom eq1 _ _

/-- **Universal sign comparing $\partial_2$ with `AlgebraicTopology.presentationRelAbToC1`**:
there exists $\varepsilon_0 \in \{\pm 1\}$ independent of $(S, R)$ such that for every relator
$r \in R$,
$$\partial_2(\hat e_r) = \varepsilon_0 \cdot \mathrm{presentationRelAbToC1}_R([r]).$$ -/
theorem exists_presentationBoundarySign :
    ∃ ε₀ : ℤˣ, ∀ {S' : Type} (R' : Set (FreeGroup S')) (r : R'),
      ((universalCoverCellularChainComplexRep (PresentationComplex R')
          (PresentationComplex.basepoint R') ℤ).d 2 1).hom
        (presentationTwoCellBasisElem R' r) =
      (ε₀ : ℤ) • presentationRelAbToC1 R'
        (PresentedGroup.RelationAbelianization.ofRelator r.property) := by
  obtain ⟨ε₀, hε₀⟩ := exists_universalBoundarySign
  refine ⟨ε₀, fun {S'} R' r ↦ ?_⟩
  let _ : CWComplex (coverSet R') := cwComplexPreimage _ (coverQuo R').isCoveringMap
  have _ : T2Space (UniversalCover (PresentationComplex.basepoint R')) :=
    (coverQuo R').isCoveringMap.t2Space
  let K := universalCoverCellularChainComplexRep (PresentationComplex R')
    (PresentationComplex.basepoint R') ℤ
  let eq1 := eqToIso (universalCoverCellularChainComplexRep_X (PresentationComplex R')
    (PresentationComplex.basepoint R') ℤ 1)
  let eq2 := eqToIso (universalCoverCellularChainComplexRep_X (PresentationComplex R')
    (PresentationComplex.basepoint R') ℤ 2)
  have hcomp : K.d 2 1 =
      eq2.hom ≫ cellularDifferentialRep (univ : Set (PresentationComplex R'))
        (coverQuo R') ℤ 1 ≫ eq1.inv :=
    universalCoverCellularChainComplexRep_d (PresentationComplex R')
      (PresentationComplex.basepoint R') ℤ 1
  have heval := congrArg (fun f ↦ f.hom (presentationTwoCellBasisElem R' r)) hcomp
  rw [heval]
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  change eq1.inv.hom ((cellularDifferentialRep (univ : Set (PresentationComplex R'))
      (coverQuo R') ℤ 1).hom.toLinearMap
    ((eqToHom (universalCoverCellularChainComplexRep_X (PresentationComplex R')
      (PresentationComplex.basepoint R') ℤ 2)).hom (presentationTwoCellBasisElem R' r))) = _
  rw [cellularDifferentialRep_hom_toLinearMap, presentationTwoCellBasisElem_eq_basis,
    hε₀ R' r, map_zsmul]
  rfl

/-- **Cellular $2$-cycle criterion from relation-module identities**: if a finite
$\mathbb{Z}[\mathrm{PresentedGroup}\,R]$-linear combination $\sum_{j \in s} u_j \cdot [r_j] = 0$
vanishes in `PresentedGroup.RelationAbelianization R`, then the corresponding linear combination
$\sum_{j \in s} \psi(u_j) \cdot \hat e_{r_j} \in C_2(\widetilde Y; \mathbb{Z})$ lies in
$\ker(\partial_2)$. -/
theorem presentationBoundary_linearCombination_eq_zero {ι : Type*} (s : Finset ι)
    (u : ι → MonoidAlgebra ℤ (PresentedGroup R)) (rel : ι → R)
    (hrel : ∑ j ∈ s, u j • PresentedGroup.RelationAbelianization.ofRelator (rel j).property = 0) :
    let K := universalCoverCellularChainComplexRep (PresentationComplex R)
      (PresentationComplex.basepoint R) ℤ
    let ψ := MonoidAlgebra.mapDomainRingHom ℤ (PresentationComplex.fundamentalGroupHom R)
    (K.d 2 1).hom
        (∑ j ∈ s, ((K.X 2).ρ.asAlgebraHom (ψ (u j)))
          (presentationTwoCellBasisElem R (rel j))) = 0 := by
  intro K ψ
  obtain ⟨ε₀, hε₀⟩ := exists_presentationBoundarySign
  rw [map_sum]
  have hterm : ∀ j ∈ s,
      (K.d 2 1).hom (((K.X 2).ρ.asAlgebraHom (ψ (u j))) (presentationTwoCellBasisElem R (rel j))) =
        presentationRelAbToC1 R
          ((ε₀ : ℤ) • (u j • PresentedGroup.RelationAbelianization.ofRelator (rel j).property)) :=
    fun j _ ↦ by
      rw [intertwiningMap_map_asAlgebraHom (K.d 2 1), hε₀ R (rel j), map_zsmul,
        ← presentationRelAbToC1_smul_alg R (u j), map_zsmul]
  rw [Finset.sum_congr rfl hterm, ← map_sum, ← Finset.smul_sum, hrel, smul_zero, map_zero]

end PublicPresentationBridge

/-! ### 4. Concrete `[Nontrivial]` Witness -/

section Witness

/-- Concrete `[Nontrivial]` witness for `AlgebraicTopology.cwEulerChar_presentationComplex`:
the torus presentation $\langle a, b \mid [a, b] \rangle$ yields a nontrivial finite $2$-complex
with CW Euler characteristic $1 - 2 + 1 = 0$. -/
theorem exists_nontrivial_presentationComplex_cwEulerChar :
    ∃ (R : Set (FreeGroup Bool)) (hR : R.Finite),
      Nontrivial (PresentationComplex R) ∧
      let _ := finite_cwComplex_presentationComplex R hR
      cwEulerChar (univ : Set (PresentationComplex R)) = 0 := by
  let R : Set (FreeGroup Bool) := {⁅FreeGroup.of false, FreeGroup.of true⁆}
  have hR : R.Finite := Set.finite_singleton _
  have _ : RelCWComplex.Finite (univ : Set (PresentationComplex R)) :=
    finite_cwComplex_presentationComplex R hR
  have hchi : cwEulerChar (univ : Set (PresentationComplex R)) = 0 := by
    rw [cwEulerChar_presentationComplex R hR, Nat.card_eq_fintype_card, Fintype.card_bool,
      Set.ncard_singleton]
    norm_num
  have hnt : Nontrivial (PresentationComplex R) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have _ : Subsingleton (FundamentalGroup (PresentationComplex R)
        (PresentationComplex.basepoint R)) := inferInstance
    have hsubG : Subsingleton (PresentedGroup R) :=
      (PresentationComplex.fundamentalGroupMulEquiv R).symm.toEquiv.subsingleton
    have heq : (PresentedGroup.of false : PresentedGroup R) = 1 := hsubG.elim _ _
    let f : PresentedGroup R →* Multiplicative ℤ :=
      PresentedGroup.toGroup (f := fun _ : Bool ↦ Multiplicative.ofAdd (1 : ℤ))
        (by
          rintro _ rfl
          simp [commutatorElement_def])
    have hf : f (PresentedGroup.of false) = f 1 := congrArg f heq
    rw [map_one] at hf
    simp [f] at hf
  exact ⟨R, hR, hnt, hchi⟩

end Witness

end AlgebraicTopology

end
