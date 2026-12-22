module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.PresentationComplex
public import TauCeti.AlgebraicTopology.UniversalCover.Action
public import TauCeti.Topology.CWComplex.Classical.Covering
public import TauCeti.Topology.CWComplex.Classical.DeltaGenerated
public import TauCeti.Topology.CWComplex.Classical.Skeleton.Neighborhood

import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.HomotopyEquiv

/-!
# Semilocal Simple Connectivity of Cell Attachments and Finite-Dimensional CW Complexes

This module proves that attaching a family of `n`-cells preserves semilocal simple connectivity and
derives semilocal simple connectivity, local path-connectedness, and universal-cover quotient
covering maps for finite-dimensional CW complexes, spaces of finite CW type, two-cell attachments,
and presentation complexes of group presentations:

1. **Skeletal step & finite-dimensional CW complexes**:
   - In any Hausdorff relative CW complex `(C, D)`, the open collar
     `skeletonOpenCollar C n := skeletonLT C (n + 1) \ ⋃ j, map n j '' closedBall 0 2⁻¹`
     is an open subset of `skeletonLT C (n + 1)` which strongly deformation retracts onto
     `skeletonLT C n` via `TauCeti.skeletonNeighborhoodHomotopy`
     (`TauCeti.skeletonOpenCollarHomotopyEquiv`).
   - Together with the open `n`-cells `openCell n j ≃ₜ ball (0 : Fin n → ℝ) 1` (each contractible,
     hence semilocally simply connected), this yields an open cover of `skeletonLT C (n + 1)` by
     semilocally simply connected subspaces whenever `skeletonLT C n` is semilocally simply
     connected (`TauCeti.SemilocallySimplyConnectedSpace.skeletonLT_succ`).
   - By induction on `n`, every finite skeleton `skeletonLT C n` of a relative CW complex over a
     semilocally simply connected base `D` is semilocally simply connected
     (`TauCeti.SemilocallySimplyConnectedSpace.skeletonLT_of_base`), and therefore every
     finite-dimensional relative CW complex over a semilocally simply connected base
     (`TauCeti.SemilocallySimplyConnectedSpace.of_relCWComplex_finiteDimensional`), every
     finite-dimensional classical CW complex
     (`TauCeti.instSemilocallySimplyConnectedSpaceCWComplex`,
     `TauCeti.instSemilocallySimplyConnectedSpaceOfCWComplexUniv`), and every space of finite CW
     type (`TauCeti.instSemilocallySimplyConnectedSpaceFiniteCWType`) is semilocally simply
     connected.
2. **Cell attachments & presentation complexes**:
   - Applying the skeletal step to
     `(cellAttachmentAttachCells φ).toRelativeCWComplex.toRelCWComplex` shows that attaching any
     family of `n`-cells along `φ : ι → (TopCat.diskBoundary n ⟶ X)` to a Hausdorff semilocally
     simply connected space `X` yields a semilocally simply connected space
     (`TauCeti.instSemilocallySimplyConnectedSpaceCellAttachment`), and similarly preserves
     `LocallyPathConnectedSpace` (`TauCeti.instLocallyPathConnectedSpaceCellAttachment`).
   - Transporting across `TauCeti.TwoCellAttachment.isoCellAttachment` gives
     `TauCeti.TwoCellAttachment.instSemilocallySimplyConnectedSpace` (and
     `TauCeti.TwoCellAttachment.instLocallyPathConnectedSpace`), and specializing to
     `PresentationComplex R` gives `TauCeti.PresentationComplex.instFiniteDimensional`,
     `TauCeti.PresentationComplex.instSemilocallySimplyConnectedSpace`, and
     `TauCeti.PresentationComplex.instLocallyPathConnectedSpace`.
3. **Universal cover and lifted CW structure bridge**:
   - Every path-connected finite-dimensional Hausdorff CW complex has a universal cover whose
     endpoint projection is a `IsQuotientCoveringMap` for `FundamentalGroup`
     (`TauCeti.isQuotientCoveringMap_universalCover_of_cwComplex_finiteDimensional`) and carries a
     lifted finite-dimensional CW structure
     (`TauCeti.cwComplexPreimage_universalCover_finiteDimensional`).
   - Every `PresentationComplex R` is path-connected, locally path-connected, and semilocally
     simply connected, so `PresentedGroup R` acts on
     `UniversalCover (PresentationComplex.basepoint R)` with `IsQuotientCoveringMap` endpoint
     projection (`TauCeti.PresentationComplex.isQuotientCoveringMap_universalCover`) and lifted
     2-dimensional CW structure (`TauCeti.PresentationComplex.cwComplexUniversalCover`).
4. **Concrete `[Nontrivial]` witnesses**:
   - The presentation complex `PresentationComplex ({FreeGroup.of () ^ 2} : Set (FreeGroup Unit))`
     of `ℤ / 2ℤ` is nontrivial, path-connected, locally path-connected, semilocally simply
     connected, and admits a nontrivial `PresentedGroup`-quotient universal covering map
     (`TauCeti.PresentationComplex.nontrivial_zmod2_witness`).

## Main declarations

* `TauCeti.skeletonOpenCollar`, `TauCeti.skeletonOpenCollar_def`,
  `TauCeti.mem_skeletonOpenCollar_iff`, `TauCeti.isOpen_skeletonOpenCollar`,
  `TauCeti.skeletonOpenCollarHomotopyEquiv`,
  `TauCeti.coe_skeletonOpenCollarHomotopyEquiv_apply`,
  `TauCeti.coe_skeletonOpenCollarHomotopyEquiv_symm_apply`: the open collar of `skeletonLT C n`
  inside `skeletonLT C (n + 1)` and its deformation retraction onto `skeletonLT C n`.
* `TauCeti.SemilocallySimplyConnectedSpace.skeletonLT_succ`: skeletal induction step for semilocal
  simple connectivity.
* `TauCeti.SemilocallySimplyConnectedSpace.skeletonLT_of_base`: every finite skeleton of a relative
  CW complex over a semilocally simply connected base is semilocally simply connected.
* `TauCeti.SemilocallySimplyConnectedSpace.of_relCWComplex_finiteDimensional`: finite-dimensional
  relative CW complexes over a semilocally simply connected base are semilocally simply connected.
* `TauCeti.instSemilocallySimplyConnectedSpaceCWComplex`,
  `TauCeti.instSemilocallySimplyConnectedSpaceOfCWComplexUniv`,
  `TauCeti.instSemilocallySimplyConnectedSpaceFiniteCWType`: typeclass instances for
  finite-dimensional CW complexes and spaces of finite CW type.
* `TauCeti.instSemilocallySimplyConnectedSpaceCellAttachment`,
  `TauCeti.instLocallyPathConnectedSpaceCellAttachment`: permanence of semilocal simple
  connectivity and local path-connectedness under `TauCeti.cellAttachment`.
* `TauCeti.TwoCellAttachment.instSemilocallySimplyConnectedSpace`,
  `TauCeti.TwoCellAttachment.instLocallyPathConnectedSpace`: permanence under
  `TauCeti.TwoCellAttachment`.
* `TauCeti.PresentationComplex.instFiniteDimensional`,
  `TauCeti.PresentationComplex.instSemilocallySimplyConnectedSpace`,
  `TauCeti.PresentationComplex.instLocallyPathConnectedSpace`,
  `TauCeti.PresentationComplex.instMulActionPresentedGroupUniversalCover`,
  `TauCeti.PresentationComplex.isQuotientCoveringMap_universalCover`,
  `TauCeti.PresentationComplex.cwComplexUniversalCover`: presentation-complex instances and
  universal-cover bridge.
* `TauCeti.isQuotientCoveringMap_universalCover_of_cwComplex_finiteDimensional`,
  `TauCeti.cwComplexPreimage_universalCover_finiteDimensional`: universal-cover bridge for
  path-connected finite-dimensional CW complexes.
* `TauCeti.PresentationComplex.nontrivial_zmod2_witness`: concrete `[Nontrivial]` witness.

## References

* Laurent Bartholdi, Martin R. Bridson, Roman Mikhailov, John Nicholson, *Two-generator
  presentations with a relation gap*, arXiv:2610.23637 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory Metric Set Topology Topology.RelCWComplex unitInterval
open scoped ContinuousMap

universe u

namespace TauCeti

/-! ### Skeletal Collar Homotopy Equivalence and Inductive Step -/

section SkeletalStep

variable {X : Type u} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]

/-- The open collar of `skeletonLT C n` inside `skeletonLT C (n + 1)`: the complement in
`skeletonLT C (n + 1)` of the closed inner cores `map n j '' closedBall 0 2⁻¹` of all `n`-cells. -/
@[expose]
def skeletonOpenCollar (n : ℕ) : Set (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) :=
  (Subtype.val ⁻¹' (⋃ j : cell C n, map n j '' closedBall 0 2⁻¹))ᶜ

/-- Defining equation of `skeletonOpenCollar`. -/
theorem skeletonOpenCollar_def (n : ℕ) :
    skeletonOpenCollar C n = (Subtype.val ⁻¹' (⋃ j : cell C n, map n j '' closedBall 0 2⁻¹))ᶜ :=
  rfl

/-- Membership in `skeletonOpenCollar C n`: the point does not lie in the closed ball of radius
`1 / 2` of any `n`-cell. -/
@[simp, grind =]
theorem mem_skeletonOpenCollar_iff {n : ℕ} {x : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)} :
    x ∈ skeletonOpenCollar C n ↔
      ∀ (j : cell C n) (y : Fin n → ℝ), ‖y‖ ≤ 2⁻¹ → map n j y ≠ (x : X) := by
  simp only [skeletonOpenCollar, mem_compl_iff, mem_preimage, mem_iUnion, mem_image,
    mem_closedBall_zero_iff, not_exists, not_and]

/-- `skeletonOpenCollar C n` is an open subset of `skeletonLT C (n + 1)`. -/
theorem isOpen_skeletonOpenCollar (n : ℕ) : IsOpen (skeletonOpenCollar C n) :=
  ((isClosed_iUnion_map_closedBall (C := C) n (r := 2⁻¹) (by norm_num)).preimage
    continuous_subtypeVal).isOpen_compl

/-- Every point of `skeletonOpenCollar C n` belongs to `TauCeti.skeletonNeighborhood C n`. -/
theorem skeletonOpenCollar_subset_skeletonNeighborhood {n : ℕ}
    {x : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)} (hx : x ∈ skeletonOpenCollar C n) :
    (x : X) ∈ skeletonNeighborhood C n :=
  mem_skeletonNeighborhood.mpr ⟨x.property,
    fun j y hy ↦ (mem_skeletonOpenCollar_iff C).mp hx j y hy.le⟩

/-- Every point of `skeletonLT C n` lies in `skeletonOpenCollar C n`. -/
theorem mem_skeletonOpenCollar_of_mem_skeletonLT {n : ℕ}
    {x : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)} (hx : (x : X) ∈ (skeletonLT C n : Set X)) :
    x ∈ skeletonOpenCollar C n := by
  refine (mem_skeletonOpenCollar_iff C).mpr fun j y hy hxy ↦ ?_
  exact map_notMem_skeletonLT j (hy.trans_lt (by norm_num)) (hxy ▸ hx)

/-- `TauCeti.skeletonNeighborhoodHomotopy C n` preserves the open collar `skeletonOpenCollar C n`
at every time `t : I`, because the radial push `TauCeti.radialPush 2⁻¹` never decreases norms. -/
theorem skeletonNeighborhoodHomotopy_mem_skeletonOpenCollar {n : ℕ} (t : I)
    {x : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)} (hx : x ∈ skeletonOpenCollar C n) :
    skeletonNeighborhoodHomotopy C n (t, x) ∈ skeletonOpenCollar C n := by
  obtain hx' | ⟨j, y, hy, hxy⟩ := mem_skeletonLT_succ_iff.mp x.property
  · rw [skeletonNeighborhoodHomotopy_apply_of_mem t x hx']
    exact hx
  have hy_gt : (2 : ℝ)⁻¹ < ‖y‖ := by
    by_contra hle
    exact (mem_skeletonOpenCollar_iff C).mp hx j y (not_lt.mp hle) hxy
  have hmap : (skeletonNeighborhoodHomotopy C n (t, x) : X) = map n j (radialPush 2⁻¹ t y) :=
    skeletonNeighborhoodHomotopy_map t j hy.le x hxy.symm
  have hz_gt : (2 : ℝ)⁻¹ < ‖radialPush 2⁻¹ t y‖ :=
    hy_gt.trans_le (norm_le_norm_radialPush (by norm_num) (by norm_num) t hy.le)
  rcases (norm_radialPush_le_one (r := 2⁻¹) t hy.le).lt_or_eq with hz1 | hz1
  · refine (mem_skeletonOpenCollar_iff C).mpr fun i w hw h ↦ ?_
    rw [hmap] at h
    obtain ⟨-, rfl⟩ := (map_eq_map_iff (hw.trans (by norm_num)) hz1).mp h
    linarith
  · refine mem_skeletonOpenCollar_of_mem_skeletonLT C ?_
    rw [hmap]
    exact cellFrontier_subset_skeletonLT n j ⟨_, mem_sphere_zero_iff_norm.mpr hz1, rfl⟩

/-- **Deformation retraction of the open collar onto the lower skeleton.** The open collar
`skeletonOpenCollar C n` in `skeletonLT C (n + 1)` is homotopy equivalent to `skeletonLT C n`, via
the inclusion and the endpoint of `TauCeti.skeletonNeighborhoodHomotopy C n`. -/
def skeletonOpenCollarHomotopyEquiv (n : ℕ) :
    (skeletonOpenCollar C n) ≃ₕ (skeletonLT C (n : ℕ∞) : Set X) where
  toFun :=
    ⟨fun x ↦ ⟨(skeletonNeighborhoodEndpoint C n x.val : X),
        skeletonNeighborhoodEndpoint_mem x.val
          (skeletonOpenCollar_subset_skeletonNeighborhood C x.property)⟩,
      (continuous_subtypeVal.comp
        ((skeletonNeighborhoodEndpoint C n).continuous.comp continuous_subtypeVal)).subtype_mk _⟩
  invFun :=
    ⟨fun x ↦ ⟨⟨x.val, skeletonLT_mono (by exact_mod_cast n.le_succ) x.property⟩,
        mem_skeletonOpenCollar_of_mem_skeletonLT C x.property⟩,
      ((continuous_subtypeVal.subtype_mk _).subtype_mk _)⟩
  left_inv :=
    ⟨(ContinuousMap.Homotopy.symm
      { toFun p := ⟨skeletonNeighborhoodHomotopy C n (p.1, p.2.val),
          skeletonNeighborhoodHomotopy_mem_skeletonOpenCollar C p.1 p.2.property⟩
        continuous_toFun :=
          ((skeletonNeighborhoodHomotopy C n).continuous.comp
            (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
        map_zero_left x := Subtype.ext ((skeletonNeighborhoodHomotopy C n).apply_zero x.val)
        map_one_left x := Subtype.ext (Subtype.ext <| by
          change (skeletonNeighborhoodHomotopy C n (1, x.val) : X) =
            (skeletonNeighborhoodEndpoint C n x.val : X)
          rw [(skeletonNeighborhoodHomotopy C n).apply_one]) })⟩
  right_inv := by
    have hcomp :
        (⟨fun x : skeletonOpenCollar C n ↦
          ⟨(skeletonNeighborhoodEndpoint C n x.val : X),
            skeletonNeighborhoodEndpoint_mem x.val
              (skeletonOpenCollar_subset_skeletonNeighborhood C x.property)⟩,
          (continuous_subtypeVal.comp
            ((skeletonNeighborhoodEndpoint C n).continuous.comp continuous_subtypeVal)).subtype_mk
            _⟩ : C(skeletonOpenCollar C n, (skeletonLT C (n : ℕ∞) : Set X))).comp
        ⟨fun x : (skeletonLT C (n : ℕ∞) : Set X) ↦
          ⟨⟨x.val, skeletonLT_mono (by exact_mod_cast n.le_succ) x.property⟩,
            mem_skeletonOpenCollar_of_mem_skeletonLT C x.property⟩,
          ((continuous_subtypeVal.subtype_mk _).subtype_mk _)⟩ =
        ContinuousMap.id _ := by
      refine ContinuousMap.ext fun x ↦ Subtype.ext ?_
      change (skeletonNeighborhoodEndpoint C n
        ⟨x.val, skeletonLT_mono (by exact_mod_cast n.le_succ) x.property⟩ : X) = x.val
      rw [skeletonNeighborhoodEndpoint_apply_of_mem _ x.property]
    rw [hcomp]

/-- The forward map of `skeletonOpenCollarHomotopyEquiv` evaluates the radial endpoint map. -/
@[grind =]
theorem coe_skeletonOpenCollarHomotopyEquiv_apply (n : ℕ) (x : skeletonOpenCollar C n) :
    ((skeletonOpenCollarHomotopyEquiv C n x : skeletonLT C (n : ℕ∞)) : X) =
      (skeletonNeighborhoodEndpoint C n x.val : X) := by
  rfl

/-- The homotopy inverse of `skeletonOpenCollarHomotopyEquiv` is the inclusion of `skeletonLT C n`
into the open collar. -/
@[grind =]
theorem coe_skeletonOpenCollarHomotopyEquiv_symm_apply (n : ℕ)
    (x : skeletonLT C (n : ℕ∞)) :
    ((((skeletonOpenCollarHomotopyEquiv C n).symm x).val : skeletonLT C ((n + 1 : ℕ) : ℕ∞)) :
      X) = x.val := by
  rfl

/-- Every open `n`-cell of a relative CW complex is semilocally simply connected as a subspace of
`skeletonLT C (n + 1)`, being homeomorphic to the contractible open unit ball in `Fin n → ℝ`. -/
private lemma semilocallySimplyConnectedSpace_preimage_openCell (n : ℕ) (j : cell C n) :
    SemilocallySimplyConnectedSpace
      (Subtype.val ⁻¹' openCell (C := C) n j : Set (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)) := by
  have hball_contract : ContractibleSpace (ball (0 : Fin n → ℝ) 1) :=
    (convex_ball (0 : Fin n → ℝ) 1).contractibleSpace ⟨0, mem_ball_self zero_lt_one⟩
  have hball_slsc : SemilocallySimplyConnectedSpace (ball (0 : Fin n → ℝ) 1) :=
    have := SimplyConnectedSpace.ofContractible (ball (0 : Fin n → ℝ) 1)
    inferInstance
  let e : (Subtype.val ⁻¹' openCell (C := C) n j :
      Set (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)) ≃ₜ openCell (C := C) n j :=
    { toFun x := ⟨x.val.val, x.property⟩
      invFun y := ⟨⟨y.val, openCell_subset_skeletonLT n j y.property⟩, y.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _ }
  exact (e.trans (openCellHomeomorph n j).symm).toHomotopyEquiv.semilocallySimplyConnectedSpace

private lemma semilocallySimplyConnectedSpace_of_isOpen_cover {Y : Type*} [TopologicalSpace Y]
    {α : Sort*} {U : α → Set Y} (hUo : ∀ a, IsOpen (U a)) (hcover : ∀ y : Y, ∃ a, y ∈ U a)
    (hU : ∀ a, SemilocallySimplyConnectedSpace (U a)) : SemilocallySimplyConnectedSpace Y :=
  ⟨fun y ↦ by
    obtain ⟨a, hya⟩ := hcover y
    obtain ⟨V, hVo, hyV, -, hVloop⟩ :=
      ((hU a).semilocallySimplyConnectedAt ⟨y, hya⟩)
        |>.exists_isOpen_mem_nhds_subset_loops_nullhomotopic Filter.univ_mem
    refine semilocallySimplyConnectedAt_def.mpr
      ⟨Subtype.val '' V, ((hUo a).isOpenMap_subtypeVal V hVo).mem_nhds ⟨⟨y, hya⟩, hyV, rfl⟩,
        fun δ hδ ↦ ?_⟩
    have hmem : ∀ t, δ t ∈ U a := fun t ↦ by
      obtain ⟨w, -, hw⟩ := hδ ⟨t, rfl⟩
      exact hw ▸ w.property
    let γ : Path (⟨y, hya⟩ : U a) ⟨y, hya⟩ :=
      { toFun := fun t ↦ ⟨δ t, hmem t⟩
        continuous_toFun := δ.continuous.subtype_mk hmem
        source' := Subtype.ext δ.source
        target' := Subtype.ext δ.target }
    have hγV : range γ ⊆ V := by
      rintro _ ⟨t, rfl⟩
      obtain ⟨w, hwV, hw⟩ := hδ ⟨t, rfl⟩
      exact (Subtype.ext hw.symm : γ t = w) ▸ hwV
    have hmap : γ.map continuous_subtypeVal = δ := by ext t; rfl
    rw [← hmap]
    exact (hVloop γ hγV).map ⟨Subtype.val, continuous_subtypeVal⟩⟩

/-- **Skeletal induction step for semilocal simple connectivity.** If the `(n - 1)`-skeleton
`skeletonLT C n` of a Hausdorff relative CW complex is semilocally simply connected, then so is the
`n`-skeleton `skeletonLT C (n + 1)`. -/
theorem SemilocallySimplyConnectedSpace.skeletonLT_succ {n : ℕ}
    [SemilocallySimplyConnectedSpace (skeletonLT C (n : ℕ∞) : Set X)] :
    SemilocallySimplyConnectedSpace (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) := by
  let U : Option (cell C n) → Set (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)
    | none => skeletonOpenCollar C n
    | some j => Subtype.val ⁻¹' openCell (C := C) n j
  refine semilocallySimplyConnectedSpace_of_isOpen_cover (U := U) ?_ ?_ ?_
  · rintro (_ | j)
    · exact isOpen_skeletonOpenCollar C n
    · exact isOpen_preimage_val_openCell n Subset.rfl j
  · intro x
    obtain hx | ⟨j, y, hy, hxy⟩ := mem_skeletonLT_succ_iff.mp x.property
    · exact ⟨none, mem_skeletonOpenCollar_of_mem_skeletonLT C hx⟩
    · exact ⟨some j, ⟨y, mem_ball_zero_iff.mpr hy, hxy⟩⟩
  · rintro (_ | j)
    · exact (skeletonOpenCollarHomotopyEquiv C n).semilocallySimplyConnectedSpace
    · exact semilocallySimplyConnectedSpace_preimage_openCell C n j

/-- **Every finite skeleton of a relative CW complex over a semilocally simply connected base is
semilocally simply connected.** -/
theorem SemilocallySimplyConnectedSpace.skeletonLT_of_base
    [SemilocallySimplyConnectedSpace D] (n : ℕ) :
    SemilocallySimplyConnectedSpace (skeletonLT C (n : ℕ∞) : Set X) := by
  induction n with
  | zero =>
    have h0 : (skeletonLT C ((0 : ℕ) : ℕ∞) : Set X) = D := by
      simp only [Nat.cast_zero, skeletonLT_zero_eq_base]
    exact (Homeomorph.setCongr h0).toHomotopyEquiv.semilocallySimplyConnectedSpace
  | succ k ih =>
    exact SemilocallySimplyConnectedSpace.skeletonLT_succ C

/-- **Every finite-dimensional relative CW complex over a semilocally simply connected base is
semilocally simply connected.** -/
theorem SemilocallySimplyConnectedSpace.of_relCWComplex_finiteDimensional
    [RelCWComplex.FiniteDimensional C] [SemilocallySimplyConnectedSpace D] :
    SemilocallySimplyConnectedSpace C := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := C) (D := D))
  have hEq : (skeletonLT C (N : ℕ∞) : Set X) = C :=
    skeletonLT_eq_complex_of_isEmpty_cell C N hN
  have := SemilocallySimplyConnectedSpace.skeletonLT_of_base C N
  exact (Homeomorph.setCongr hEq.symm).toHomotopyEquiv.semilocallySimplyConnectedSpace

end SkeletalStep

/-! ### Finite-Dimensional CW Complexes and Spaces of Finite CW Type -/

section FiniteDimensionalCW

variable {X : Type u} [TopologicalSpace X] [T2Space X]

/-- **Every finite-dimensional classical CW complex is semilocally simply connected.** -/
instance instSemilocallySimplyConnectedSpaceCWComplex (C : Set X) [CWComplex C]
    [RelCWComplex.FiniteDimensional C] : SemilocallySimplyConnectedSpace C := by
  have : DiscreteTopology (∅ : Set X) := inferInstance
  exact SemilocallySimplyConnectedSpace.of_relCWComplex_finiteDimensional C

/-- **Every Hausdorff space carrying a finite-dimensional CW structure on `Set.univ` is semilocally
simply connected.** -/
instance instSemilocallySimplyConnectedSpaceOfCWComplexUniv [CWComplex (@univ X)]
    [RelCWComplex.FiniteDimensional (@univ X)] : SemilocallySimplyConnectedSpace X :=
  (Homeomorph.Set.univ X).symm.toHomotopyEquiv.semilocallySimplyConnectedSpace

/-- **Every space of finite CW type is semilocally simply connected.** Since a space of finite CW
type is homotopy equivalent to a finite (hence finite-dimensional) CW complex, semilocal simple
connectivity transfers along the homotopy equivalence. -/
instance instSemilocallySimplyConnectedSpaceFiniteCWType {Y : Type u} [TopologicalSpace Y]
    [hY : FiniteCWType Y] : SemilocallySimplyConnectedSpace Y := by
  obtain ⟨Z, _, _, C, _, _, ⟨e⟩⟩ := hY.exists_homotopyEquiv
  exact e.semilocallySimplyConnectedSpace

end FiniteDimensionalCW

/-! ### Permanence Under Cell Attachment and Two-Cell Attachment -/

section CellAttachmentPermanence

variable {X : TopCat.{u}} {n : ℕ} {ι : Type u}

/-- **Attaching a family of `n`-cells preserves semilocal simple connectivity.** If `X` is a
Hausdorff semilocally simply connected space, then attaching any family of `n`-disks along
`φ : ι → (TopCat.diskBoundary n ⟶ X)` produces a semilocally simply connected space. -/
instance instSemilocallySimplyConnectedSpaceCellAttachment [T2Space X]
    [SemilocallySimplyConnectedSpace X] (φ : ι → (TopCat.diskBoundary n ⟶ X)) :
    SemilocallySimplyConnectedSpace (cellAttachment φ) := by
  let c := cellAttachmentAttachCells φ
  let _ : RelCWComplex (univ : Set (cellAttachment φ)) (range (cellAttachmentIncl φ)) :=
    c.toRelativeCWComplex.toRelCWComplex
  have hfin : RelCWComplex.FiniteDimensional (univ : Set (cellAttachment φ)) :=
    ⟨Filter.eventually_atTop.mpr ⟨n + 1, fun m hm ↦ c.isEmpty_cell_toRelCWComplex (by omega)⟩⟩
  have hbase : SemilocallySimplyConnectedSpace (range (cellAttachmentIncl φ)) :=
    (isClosedEmbedding_cellAttachmentIncl φ).isEmbedding.toHomeomorph.symm.toHomotopyEquiv
      |>.semilocallySimplyConnectedSpace
  have huniv : SemilocallySimplyConnectedSpace (univ : Set (cellAttachment φ)) :=
    SemilocallySimplyConnectedSpace.of_relCWComplex_finiteDimensional
      (univ : Set (cellAttachment φ))
  exact (Homeomorph.Set.univ (cellAttachment φ)).symm.toHomotopyEquiv
    |>.semilocallySimplyConnectedSpace

/-- **Attaching a family of `n`-cells preserves local path-connectedness.** If `X` is a Hausdorff
locally path-connected space, then `TauCeti.cellAttachment φ` is locally path-connected, as a
quotient of the disjoint union of `X` and the locally path-connected closed `n`-balls. -/
instance instLocallyPathConnectedSpaceCellAttachment [T2Space X] [LocallyPathConnectedSpace X]
    (φ : ι → (TopCat.diskBoundary n ⟶ X)) :
    LocallyPathConnectedSpace (cellAttachment φ) := by
  let c := cellAttachmentAttachCells φ
  let _ : RelCWComplex (univ : Set (cellAttachment φ)) (range (cellAttachmentIncl φ)) :=
    c.toRelativeCWComplex.toRelCWComplex
  have hrange : LocallyPathConnectedSpace (range (cellAttachmentIncl φ)) :=
    (isClosedEmbedding_cellAttachmentIncl φ).isEmbedding.toHomeomorph.locallyPathConnectedSpace
  have hball : ∀ m : Σ k, cell (univ : Set (cellAttachment φ)) k,
      LocallyPathConnectedSpace (closedBall (0 : Fin m.1 → ℝ) 1) :=
    fun _ ↦ inferInstance
  have huniv : LocallyPathConnectedSpace (univ : Set (cellAttachment φ)) :=
    (isQuotientMap_sumElim_base_map (C := (univ : Set (cellAttachment φ))))
      |>.locallyPathConnectedSpace
  exact (Homeomorph.Set.univ (cellAttachment φ)).locallyPathConnectedSpace

end CellAttachmentPermanence

section TwoCellAttachmentPermanence

variable {X : Type u} [TopologicalSpace X] {x : X} {ι : Type u} (γ : ι → Path x x)

/-- **Attaching 2-cells along loops preserves semilocal simple connectivity** for any Hausdorff
semilocally simply connected base space `X`. -/
instance TwoCellAttachment.instSemilocallySimplyConnectedSpace [T2Space X]
    [SemilocallySimplyConnectedSpace X] :
    SemilocallySimplyConnectedSpace (TwoCellAttachment γ) :=
  (TopCat.homeoOfIso (TwoCellAttachment.isoCellAttachment γ)).symm.toHomotopyEquiv
    |>.semilocallySimplyConnectedSpace

/-- **Attaching 2-cells along loops preserves local path-connectedness** (without even needing
`T2Space X`), since `TwoCellAttachment γ` is a quotient of `X ⊕ Σ _ : ι, I × I`. -/
instance TwoCellAttachment.instLocallyPathConnectedSpace [LocallyPathConnectedSpace X] :
    LocallyPathConnectedSpace (TwoCellAttachment γ) := by
  have hI : LocallyPathConnectedSpace I :=
    (IsQuotientMap.of_inverse continuous_subtypeVal
      (continuous_projIcc (a := (0 : ℝ)) (b := 1)) fun t ↦
        projIcc_of_mem zero_le_one t.property).locallyPathConnectedSpace
  exact (TwoCellAttachment.isQuotientMap_sumElim (γ := γ)).locallyPathConnectedSpace

end TwoCellAttachmentPermanence

/-! ### Presentation Complexes and Universal-Cover Bridges -/

section PresentationComplexInstances

variable {S : Type u} (R : Set (FreeGroup S))

/-- The CW structure on `PresentationComplex R` is finite-dimensional (of dimension at most `2`). -/
instance PresentationComplex.instFiniteDimensional :
    RelCWComplex.FiniteDimensional (univ : Set (PresentationComplex R)) where
  eventually_isEmpty_cell := Filter.eventually_atTop.mpr ⟨3, fun _ hn ↦
    PresentationComplex.isEmpty_cell R hn⟩

/-- **Every presentation complex is semilocally simply connected.** -/
instance PresentationComplex.instSemilocallySimplyConnectedSpace :
    SemilocallySimplyConnectedSpace (PresentationComplex R) :=
  inferInstance

/-- **Every presentation complex is locally path-connected**, since it is a Hausdorff CW complex
(hence delta-generated). -/
instance PresentationComplex.instLocallyPathConnectedSpace :
    LocallyPathConnectedSpace (PresentationComplex R) :=
  inferInstance

/-- The presented group `PresentedGroup R` acts on the universal cover of `PresentationComplex R`
through the canonical isomorphism `TauCeti.PresentationComplex.fundamentalGroupMulEquiv R`. -/
instance PresentationComplex.instMulActionPresentedGroupUniversalCover :
    MulAction (PresentedGroup R) (UniversalCover (PresentationComplex.basepoint R)) :=
  MulAction.compHom _ (PresentationComplex.fundamentalGroupMulEquiv R).symm.toMonoidHom

/-- An element of `PresentedGroup R` acts on `UniversalCover (PresentationComplex.basepoint R)` via
the loop class corresponding to it under `PresentationComplex.fundamentalGroupMulEquiv R`. -/
@[simp]
theorem PresentationComplex.universalCover_smul_def (g : PresentedGroup R)
    (x : UniversalCover (PresentationComplex.basepoint R)) :
    g • x = (PresentationComplex.fundamentalGroupMulEquiv R).symm g • x :=
  rfl

/-- **The presented group acts on the universal cover of the presentation complex as its deck
group**: the endpoint projection `UniversalCover (PresentationComplex.basepoint R) →
PresentationComplex R` is a quotient covering map for `PresentedGroup R`. -/
theorem PresentationComplex.isQuotientCoveringMap_universalCover :
    IsQuotientCoveringMap
      (UniversalCover.proj :
        UniversalCover (PresentationComplex.basepoint R) → PresentationComplex R)
      (PresentedGroup R) :=
  UniversalCover.isQuotientCoveringMap.of_smul_eq
    (PresentationComplex.fundamentalGroupMulEquiv R) fun {_ _} ↦ by
      rw [PresentationComplex.universalCover_smul_def, MulEquiv.symm_apply_apply]

/-- **The universal cover of a presentation complex carries a lifted CW structure** on `Set.univ`,
obtained by lifting the 2-dimensional CW structure of `PresentationComplex R` along the universal
covering map. -/
@[instance_reducible]
def PresentationComplex.cwComplexUniversalCover :
    CWComplex (univ : Set (UniversalCover (PresentationComplex.basepoint R))) :=
  cwComplexPreimage (univ : Set (PresentationComplex R))
    (PresentationComplex.isQuotientCoveringMap_universalCover R).isCoveringMap

/-- The lifted CW structure on the universal cover of a presentation complex has no cells of
dimension at least `3`. -/
theorem PresentationComplex.isEmpty_cell_cwComplexUniversalCover {n : ℕ} (hn : 3 ≤ n) :
    let _ := PresentationComplex.cwComplexUniversalCover R
    IsEmpty (cell (univ : Set (UniversalCover (PresentationComplex.basepoint R))) n) := by
  let _ := PresentationComplex.cwComplexUniversalCover R
  have hbase := PresentationComplex.isEmpty_cell R hn
  exact (cellPreimageEquiv (univ : Set (PresentationComplex R))
    (PresentationComplex.isQuotientCoveringMap_universalCover R).isCoveringMap n).isEmpty_congr.mpr
      inferInstance

/-- The lifted CW structure on the universal cover of a presentation complex is finite-dimensional
(of dimension at most `2`). -/
theorem PresentationComplex.finiteDimensional_cwComplexUniversalCover :
    let _ := PresentationComplex.cwComplexUniversalCover R
    RelCWComplex.FiniteDimensional
      (univ : Set (UniversalCover (PresentationComplex.basepoint R))) :=
  let _ := PresentationComplex.cwComplexUniversalCover R
  ⟨Filter.eventually_atTop.mpr ⟨3, fun _ hn ↦
    PresentationComplex.isEmpty_cell_cwComplexUniversalCover R hn⟩⟩

end PresentationComplexInstances

section UniversalCoverCWBridge

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (@univ X)]
  [RelCWComplex.FiniteDimensional (@univ X)]

/-- **Universal-cover quotient covering map for path-connected finite-dimensional CW complexes.**
For any path-connected Hausdorff space `X` carrying a finite-dimensional CW structure on `Set.univ`
and any basepoint `x₀ : X`, the endpoint projection `UniversalCover x₀ → X` is a quotient covering
map for `FundamentalGroup X x₀`. -/
theorem isQuotientCoveringMap_universalCover_of_cwComplex_finiteDimensional
    [PathConnectedSpace X] (x₀ : X) :
    IsQuotientCoveringMap (UniversalCover.proj : UniversalCover x₀ → X) (FundamentalGroup X x₀) :=
  UniversalCover.isQuotientCoveringMap

/-- **The universal cover of a finite-dimensional Hausdorff CW complex carries a lifted
finite-dimensional CW structure** on `Set.univ`. -/
theorem cwComplexPreimage_universalCover_finiteDimensional (x₀ : X) :
    let _ : CWComplex (univ : Set (UniversalCover x₀)) :=
      cwComplexPreimage (univ : Set X) (UniversalCover.isCoveringMap x₀)
    RelCWComplex.FiniteDimensional (univ : Set (UniversalCover x₀)) := by
  let _ : CWComplex (univ : Set (UniversalCover x₀)) :=
    cwComplexPreimage (univ : Set X) (UniversalCover.isCoveringMap x₀)
  refine ⟨(RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := (univ : Set X))
    (D := ∅)).mono fun n hn ↦ ?_⟩
  exact (cellPreimageEquiv (univ : Set X) (UniversalCover.isCoveringMap x₀) n).isEmpty_congr.mpr
    inferInstance

end UniversalCoverCWBridge

/-! ### Concrete `[Nontrivial]` Witness -/

section Witnesses

/-- Concrete `[Nontrivial]` witness: the presentation complex of `⟨a | a² = 1⟩` (whose fundamental
group is `ℤ / 2ℤ`) is nontrivial, path-connected, locally path-connected, semilocally simply
connected, finite-dimensional as a CW complex, and admits a nontrivial `PresentedGroup`-quotient
universal covering map. -/
theorem PresentationComplex.nontrivial_zmod2_witness :
    let R : Set (FreeGroup Unit) := {FreeGroup.of () ^ 2}
    Nontrivial (PresentationComplex R) ∧
      PathConnectedSpace (PresentationComplex R) ∧
      LocallyPathConnectedSpace (PresentationComplex R) ∧
      SemilocallySimplyConnectedSpace (PresentationComplex R) ∧
      RelCWComplex.FiniteDimensional (univ : Set (PresentationComplex R)) ∧
      Nontrivial (PresentedGroup R) ∧
      IsQuotientCoveringMap
        (UniversalCover.proj :
          UniversalCover (PresentationComplex.basepoint R) → PresentationComplex R)
        (PresentedGroup R) := by
  let R : Set (FreeGroup Unit) := {FreeGroup.of () ^ 2}
  have hne_pres : (PresentedGroup.of (rels := R) () : PresentedGroup R) ≠ 1 := by
    intro h
    let φ : PresentedGroup R →* Multiplicative (ZMod 2) :=
      PresentedGroup.toGroup (f := fun _ : Unit ↦ Multiplicative.ofAdd (1 : ZMod 2)) fun r hr ↦ by
        obtain rfl : r = FreeGroup.of () ^ 2 := mem_singleton_iff.mp hr
        simp only [map_pow, FreeGroup.lift_apply_of]
        change Multiplicative.ofAdd ((1 : ZMod 2) + (1 : ZMod 2) + 0) = Multiplicative.ofAdd 0
        decide
    have hφ := congrArg φ h
    simp only [φ, PresentedGroup.toGroup.of, map_one] at hφ
    have h10 : (1 : ZMod 2) = 0 := Multiplicative.ofAdd.injective hφ
    exact one_ne_zero h10
  have hnt_group : Nontrivial (PresentedGroup R) := ⟨⟨PresentedGroup.of (), 1, hne_pres⟩⟩
  have hnt_space : Nontrivial (PresentationComplex R) := by
    refine ⟨⟨PresentationComplex.incl R (WedgeSum.incl (fun _ : Unit ↦ (1 : Circle)) () (-1)),
      PresentationComplex.basepoint R, fun h ↦ ?_⟩⟩
    have h1 := TwoCellAttachment.incl_injective h
    have h2 : (-1 : Circle) = 1 := by
      have := congrArg (WedgeSum.proj (fun _ : Unit ↦ (1 : Circle)) ()) h1
      simpa using this
    exact Circle.neg_ne_self 1 h2
  exact ⟨hnt_space, inferInstance, inferInstance, inferInstance, inferInstance, hnt_group,
    PresentationComplex.isQuotientCoveringMap_universalCover R⟩

end Witnesses

end TauCeti
