/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.NerveTheorem
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Homotopy.Equiv

import PaperLib.AlgebraicTopology.SimplicialComplex.HomotopyNerve
import PaperLib.AlgebraicTopology.SimplicialComplex.OpenNerveHomotopy.OpenConvex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.EMetricSpace.Paracompact
import TauCeti.Topology.Circle.Degree
import TauCeti.Topology.Circle.Punctured

/-!
# General Paracompact Homotopy Nerve Theorem and Wrappers

Provides explicit `ContinuousMap.HomotopyEquiv` wrappers for Hatcher's Homotopy Nerve Theorem on
paracompact Hausdorff spaces (`PaperLib.AlgebraicTopology.SimplicialComplex.HomotopyNerve`),
including open-cover (`openCoverNerve`), order-free union, and whole-space forms, together with
private positive and negative domain witnesses in `ℝ`, `EuclideanSpace ℝ (Fin 2)`, and `Circle`.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `AbstractSimplicialComplex.openCoverNerveHomotopyEquiv`: explicit homotopy equivalence
  `Realization (openCoverNerve U hU) ≃ₕ X` for any good open cover of a paracompact Hausdorff
  space `X`.
- `AbstractSimplicialComplex.nerveUnionHomotopyEquiv`,
  `AbstractSimplicialComplex.nerveHomotopyEquivOfIUnionEqUniv`: order-free union and
  whole-space wrappers for `AbstractSimplicialComplex.nerve`.

## References

* Yuliy Baryshnikov, Joseph Root, *A Topological Proof of The Gibbard-Satterthwaite Theorem*,
  arXiv:2309.03123 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory ContinuousMap Metric Set TauCeti TauCeti.SetLike
open scoped Topology

namespace AbstractSimplicialComplex

universe u

section ParacompactTheorems

private def realizationHomotopyEquivOfEq {ι : Type u} {K₁ K₂ : AbstractSimplicialComplex ι}
    (h : K₁ = K₂) : ContinuousMap.HomotopyEquiv (Realization K₁) (Realization K₂) :=
  h ▸ ContinuousMap.HomotopyEquiv.refl _

/-- **The General Paracompact Hausdorff Homotopy Nerve Theorem.** For any open cover
`U : ι → TopologicalSpace.Opens X` of a paracompact Hausdorff space `X` by nonempty open sets
whose nonempty finite intersections `s.inf U` are contractible, `openCoverNerveHomotopyEquiv`
constructs an explicit homotopy equivalence `Realization (openCoverNerve U hU) ≃ₕ X`. -/
def openCoverNerveHomotopyEquiv {X : Type u} [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X] {ι : Type u} (U : ι → TopologicalSpace.Opens X)
    (hU : ∀ i, ((U i : TopologicalSpace.Opens X) : Set X).Nonempty)
    (hcover : ⋃ i, (U i : Set X) = Set.univ)
    (hgood : ∀ s : Finset ι, s.Nonempty →
      ((s.inf U : TopologicalSpace.Opens X) : Set X).Nonempty →
      ContractibleSpace ↥((s.inf U : TopologicalSpace.Opens X) : Set X)) :
    ContinuousMap.HomotopyEquiv (Realization (openCoverNerve (X := TopCat.of X) U hU)) X := by
  have hset (s : Finset ι) :
      ((s.inf U : TopologicalSpace.Opens X) : Set X) = ⋂ i ∈ s, (U i : Set X) := by
    rw [TopologicalSpace.Opens.coe_finset_inf]
    simp only [Finset.inf_eq_iInf, Set.iInf_eq_iInter, Function.comp_apply]
  have hEq : openCoverNerve (X := TopCat.of X) U hU = nerve (fun i ↦ (U i : Set X)) hU := by
    ext σ
    change σ ∈ openCoverNerve (X := TopCat.of X) U hU ↔ σ ∈ nerve (fun i ↦ (U i : Set X)) hU
    rw [mem_openCoverNerve, mem_nerve_iff, hset]
  have hgood' : ∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, (U i : Set X)).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ s, (U i : Set X)) := fun s hs hne ↦
    hset s ▸ hgood s hs ((hset s).symm ▸ hne)
  exact (realizationHomotopyEquivOfEq hEq).trans
    (nerveHomotopyEquiv_of_t2 (fun i ↦ (U i : Set X)) (fun i ↦ (U i).isOpen) hU hcover
      hgood').some.symm

/-- **Order-free union wrapper for the Paracompact Homotopy Nerve Theorem.** For any family
`U : ι → Set Z` of nonempty open subsets of a Hausdorff space `Z` such that `↥(⋃ i, U i)` is
paracompact and every nonempty finite intersection `⋂ i ∈ s, U i` is contractible,
`Realization (nerve U hU)` is homotopy equivalent to `↥(⋃ i, U i)`. -/
def nerveUnionHomotopyEquiv {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    {ι : Type u} (U : ι → Set Z) (hopen : ∀ i, IsOpen (U i)) (hU : ∀ i, (U i).Nonempty)
    [ParacompactSpace ↥(⋃ i, U i)]
    (hgood : ∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ s, U i)) :
    ContinuousMap.HomotopyEquiv (Realization (nerve U hU)) ↥(⋃ i, U i) := by
  let V : ι → TopologicalSpace.Opens (TopCat.of ↥(⋃ i, U i)) := fun i ↦
    ⟨Subtype.val ⁻¹' U i, (hopen i).preimage continuous_subtypeVal⟩
  have hV : ∀ i, ((V i : TopologicalSpace.Opens (TopCat.of ↥(⋃ i, U i))) :
      Set ↥(⋃ i, U i)).Nonempty := fun i ↦ by
    obtain ⟨z, hz⟩ := hU i
    exact ⟨⟨z, Set.mem_iUnion.mpr ⟨i, hz⟩⟩, hz⟩
  have hcover : ⋃ i, (V i : Set ↥(⋃ i, U i)) = Set.univ := by
    ext ⟨z, hz⟩
    simp only [Set.mem_iUnion, TopologicalSpace.Opens.coe_mk, Set.mem_preimage, Set.mem_univ,
      iff_true, V]
    exact Set.mem_iUnion.mp hz
  have hV_inf (s : Finset ι) (z : ↥(⋃ i, U i)) :
      z ∈ ((s.inf V : TopologicalSpace.Opens (TopCat.of ↥(⋃ i, U i))) :
        Set ↥(⋃ i, U i)) ↔ z.val ∈ ⋂ i ∈ s, U i := by
    rw [TopologicalSpace.Opens.coe_finset_inf]
    simp only [Finset.inf_eq_iInf, Set.iInf_eq_iInter, TopologicalSpace.Opens.coe_mk,
      Function.comp_apply, Set.mem_iInter, Set.mem_preimage, V]
  have hnerve : nerve U hU = openCoverNerve (X := TopCat.of ↥(⋃ i, U i)) V hV := by
    ext σ
    change σ ∈ nerve U hU ↔ σ ∈ openCoverNerve (X := TopCat.of ↥(⋃ i, U i)) V hV
    rw [mem_nerve_iff, mem_openCoverNerve]
    refine and_congr_right fun hne ↦ ⟨?_, ?_⟩
    · rintro ⟨z, hz⟩
      obtain ⟨i₀, hi₀⟩ := hne
      exact ⟨⟨z, Set.mem_iUnion.mpr ⟨i₀, Set.mem_iInter₂.mp hz i₀ hi₀⟩⟩,
        (hV_inf σ _).mpr hz⟩
    · rintro ⟨z, hz⟩
      exact ⟨z.val, (hV_inf σ z).mp hz⟩
  have hgoodV : ∀ s : Finset ι, s.Nonempty →
      ((s.inf V : TopologicalSpace.Opens (TopCat.of ↥(⋃ i, U i))) :
        Set ↥(⋃ i, U i)).Nonempty →
      ContractibleSpace ↥((s.inf V : TopologicalSpace.Opens (TopCat.of ↥(⋃ i, U i))) :
        Set ↥(⋃ i, U i)) := by
    intro s hs ⟨z, hz⟩
    have : ContractibleSpace ↥(⋂ i ∈ s, U i) := hgood s hs ⟨z.val, (hV_inf s z).mp hz⟩
    obtain ⟨i₀, hi₀⟩ := hs
    let e : ↥((s.inf V : TopologicalSpace.Opens (TopCat.of ↥(⋃ i, U i))) :
        Set ↥(⋃ i, U i)) ≃ₜ ↥(⋂ i ∈ s, U i) :=
      { toFun := fun q ↦ ⟨q.val.val, (hV_inf s q.val).mp q.property⟩
        invFun := fun q ↦
          ⟨⟨q.val, Set.mem_iUnion.mpr ⟨i₀, Set.mem_iInter₂.mp q.property i₀ hi₀⟩⟩,
            (hV_inf s _).mpr q.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun :=
          (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
        continuous_invFun :=
          ((continuous_subtypeVal.subtype_mk _).subtype_mk _) }
    exact e.contractibleSpace_iff.mpr this
  exact (realizationHomotopyEquivOfEq hnerve).trans
    (openCoverNerveHomotopyEquiv V hV hcover hgoodV)

/-- **Whole-space wrapper for the Paracompact Homotopy Nerve Theorem.** When `⋃ i, U i = Set.univ`
in a paracompact Hausdorff space `Z`, `Realization (nerve U hU)` is homotopy equivalent to `Z`. -/
def nerveHomotopyEquivOfIUnionEqUniv {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    [ParacompactSpace Z] {ι : Type u} (U : ι → Set Z) (hopen : ∀ i, IsOpen (U i))
    (hU : ∀ i, (U i).Nonempty) (hcover : ⋃ i, U i = Set.univ)
    (hgood : ∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ s, U i)) :
    ContinuousMap.HomotopyEquiv (Realization (nerve U hU)) Z := by
  let hUniv : ↥(⋃ i, U i) ≃ₜ Z :=
    (Homeomorph.setCongr hcover).trans (Homeomorph.Set.univ Z)
  have : ParacompactSpace ↥(⋃ i, U i) := hUniv.isClosedEmbedding.paracompactSpace
  exact (nerveUnionHomotopyEquiv U hopen hU hgood).trans hUniv.toHomotopyEquiv

@[simp]
theorem openCoverNerveHomotopyEquiv_symm_symm {X : Type u} [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X] {ι : Type u} (U : ι → TopologicalSpace.Opens X)
    (hU : ∀ i, ((U i : TopologicalSpace.Opens X) : Set X).Nonempty)
    (hcover : ⋃ i, (U i : Set X) = Set.univ)
    (hgood : ∀ s : Finset ι, s.Nonempty →
      ((s.inf U : TopologicalSpace.Opens X) : Set X).Nonempty →
      ContractibleSpace ↥((s.inf U : TopologicalSpace.Opens X) : Set X)) :
    (openCoverNerveHomotopyEquiv U hU hcover hgood).symm.symm =
      openCoverNerveHomotopyEquiv U hU hcover hgood := rfl

@[simp]
theorem nerveUnionHomotopyEquiv_symm_symm {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    {ι : Type u} (U : ι → Set Z) (hopen : ∀ i, IsOpen (U i)) (hU : ∀ i, (U i).Nonempty)
    [ParacompactSpace ↥(⋃ i, U i)]
    (hgood : ∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ s, U i)) :
    (nerveUnionHomotopyEquiv U hopen hU hgood).symm.symm =
      nerveUnionHomotopyEquiv U hopen hU hgood := rfl

@[simp]
theorem nerveHomotopyEquivOfIUnionEqUniv_apply {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    [ParacompactSpace Z] {ι : Type u} (U : ι → Set Z) (hopen : ∀ i, IsOpen (U i))
    (hU : ∀ i, (U i).Nonempty) (hcover : ⋃ i, U i = Set.univ)
    (hgood : ∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ s, U i))
    (y : Realization (nerve U hU)) :
    let : ParacompactSpace ↥(⋃ i, U i) :=
      ((Homeomorph.setCongr hcover).trans
        (Homeomorph.Set.univ Z)).isClosedEmbedding.paracompactSpace
    nerveHomotopyEquivOfIUnionEqUniv U hopen hU hcover hgood y =
      (nerveUnionHomotopyEquiv U hopen hU hgood y).val := by
  simp [nerveHomotopyEquivOfIUnionEqUniv]

end ParacompactTheorems

/-! ### Concrete Positive and Negative Domain Witnesses -/

section Witnesses

/-- **Positive domain witness (1D open convex cover & functoriality).** Two overlapping open
intervals `(-2, 1)` and `(-1, 2)` in `ℝ` form a nonempty open convex cover whose nerve has the edge
`{0, 1}`, yielding an explicit homotopy equivalence `↥(⋃ i, U i) ≃ₕ Realization (nerve U hU)`
and homotopy-commutative inclusion into `(-3, 1) ∪ (-1, 3)`. -/
private theorem real_openConvex_twoIntervals_witness :
    let U : Fin 2 → Set ℝ := fun i ↦ if i = 0 then Set.Ioo (-2) 1 else Set.Ioo (-1) 2
    let W : Fin 2 → Set ℝ := fun i ↦ if i = 0 then Set.Ioo (-3) 1 else Set.Ioo (-1) 3
    ∃ (hU : ∀ i, (U i).Nonempty) (hU_open : ∀ i, IsOpen (U i)) (_hU_conv : ∀ i, Convex ℝ (U i))
      (hW : ∀ i, (W i).Nonempty) (hW_open : ∀ i, IsOpen (W i)) (_hW_conv : ∀ i, Convex ℝ (W i))
      (hUW : ∀ i, U i ⊆ W i),
      ({0, 1} : Finset (Fin 2)) ∈ nerve U hU ∧
      Nonempty (ContinuousMap.HomotopyEquiv ↥(⋃ i, U i) (Realization (nerve U hU))) ∧
      ((nerveInclusion hU hW hUW).realizationMap.comp
          (PaperLib.AbstractSimplicialComplex.nerveOpenConvexMap U hU hU_open)).Homotopic
        ((PaperLib.AbstractSimplicialComplex.nerveOpenConvexMap W hW hW_open).comp
          (ContinuousMap.inclusion (Set.iUnion_mono hUW))) := by
  intro U W
  have hU : ∀ i, (U i).Nonempty := fun i ↦ by
    fin_cases i
    · exact ⟨0, by norm_num [U]⟩
    · exact ⟨0, by norm_num [U]⟩
  have hU_open : ∀ i, IsOpen (U i) := fun i ↦ by
    fin_cases i <;> exact isOpen_Ioo
  have hU_conv : ∀ i, Convex ℝ (U i) := fun i ↦ by
    fin_cases i <;> exact convex_Ioo _ _
  have hW : ∀ i, (W i).Nonempty := fun i ↦ by
    fin_cases i
    · exact ⟨0, by norm_num [W]⟩
    · exact ⟨0, by norm_num [W]⟩
  have hW_open : ∀ i, IsOpen (W i) := fun i ↦ by
    fin_cases i <;> exact isOpen_Ioo
  have hW_conv : ∀ i, Convex ℝ (W i) := fun i ↦ by
    fin_cases i <;> exact convex_Ioo _ _
  have hUW : ∀ i, U i ⊆ W i := fun i x hx ↦ by
    fin_cases i <;> simp only [U, W] at hx ⊢
    · exact ⟨by linarith [hx.1], hx.2⟩
    · exact ⟨hx.1, by linarith [hx.2]⟩
  refine ⟨hU, hU_open, hU_conv, hW, hW_open, hW_conv, hUW, ?_, ?_, ?_⟩
  · refine (mem_nerve_iff (U := U) (hU := hU)).mpr ⟨⟨0, by simp⟩, 0, ?_⟩
    simp [U]
  · exact ⟨PaperLib.AbstractSimplicialComplex.nerveOpenConvexHomotopyEquiv U hU hU_open hU_conv⟩
  · exact PaperLib.AbstractSimplicialComplex.nerve_openConvex_functorial
      hU hU_open hU_conv hW hW_open hW_conv hUW

/-- **Positive domain witness (2D three-ball nerve of `S¹` homotopy type).** Three open balls of
radius `6 / 5` in `EuclideanSpace ℝ (Fin 2)` centered at `(0, 0)`, `(2, 0)`, and `(1, 2)` have all
three pairwise intersections nonempty, an empty triple intersection, and contractible finite
intersections, so both the open convex nerve theorem and the paracompact union nerve theorem
yield `Realization (nerve B hB) ≃ₕ ↥(⋃ i, B i)`. -/
private theorem euclideanFinTwo_threeOpenBalls_witness :
    let c : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦
      if i = 0 then !₂[0, 0] else if i = 1 then !₂[2, 0] else !₂[1, 2]
    let B : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)) := fun i ↦ Metric.ball (c i) (6 / 5)
    ∃ (_hopen : ∀ i, IsOpen (B i)) (hB : ∀ i, (B i).Nonempty),
      ({0, 1} : Finset (Fin 3)) ∈ nerve B hB ∧
      ({0, 2} : Finset (Fin 3)) ∈ nerve B hB ∧
      ({1, 2} : Finset (Fin 3)) ∈ nerve B hB ∧
      ({0, 1, 2} : Finset (Fin 3)) ∉ nerve B hB ∧
      Nonempty (ContinuousMap.HomotopyEquiv (Realization (nerve B hB)) ↥(⋃ i, B i)) := by
  intro c B
  have hopen : ∀ i, IsOpen (B i) := fun _ ↦ Metric.isOpen_ball
  have hconv : ∀ i, Convex ℝ (B i) := fun _ ↦ convex_ball _ _
  have hB : ∀ i, (B i).Nonempty := fun i ↦ ⟨c i, Metric.mem_ball_self (by norm_num)⟩
  have hdist_lt (p q : EuclideanSpace ℝ (Fin 2))
      (hpq : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 < (6 / 5 : ℝ) ^ 2) :
      p ∈ Metric.ball q (6 / 5) := by
    rw [Metric.mem_ball]
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simpa [Real.dist_eq, sq_abs] using hpq
  have h01 : ({0, 1} : Finset (Fin 3)) ∈ nerve B hB := by
    refine (mem_nerve_iff (U := B) (hU := hB)).mpr ⟨⟨0, by simp⟩, !₂[1, 0], ?_⟩
    simp only [Set.mem_iInter, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, B, c]
    exact ⟨hdist_lt _ _ (by norm_num), hdist_lt _ _ (by norm_num)⟩
  have h02 : ({0, 2} : Finset (Fin 3)) ∈ nerve B hB := by
    refine (mem_nerve_iff (U := B) (hU := hB)).mpr ⟨⟨0, by simp⟩, !₂[1 / 2, 1], ?_⟩
    simp only [Set.mem_iInter, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, B, c]
    exact ⟨hdist_lt _ _ (by norm_num), hdist_lt _ _ (by norm_num)⟩
  have h12 : ({1, 2} : Finset (Fin 3)) ∈ nerve B hB := by
    refine (mem_nerve_iff (U := B) (hU := hB)).mpr ⟨⟨1, by simp⟩, !₂[3 / 2, 1], ?_⟩
    simp only [Set.mem_iInter, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, B, c]
    exact ⟨hdist_lt _ _ (by norm_num), hdist_lt _ _ (by norm_num)⟩
  have h012 : ({0, 1, 2} : Finset (Fin 3)) ∉ nerve B hB := by
    rw [mem_nerve_iff]
    rintro ⟨_, p, hp⟩
    simp only [Set.mem_iInter, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, B, c] at hp
    obtain ⟨hp0, hp1, hp2⟩ := hp
    have hp0' : dist p !₂[0, 0] ^ 2 < (6 / 5 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ (Metric.mem_ball.mp hp0) dist_nonneg (by norm_num : 2 ≠ 0)
    have hp1' : dist p !₂[2, 0] ^ 2 < (6 / 5 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ (Metric.mem_ball.mp hp1) dist_nonneg (by norm_num : 2 ≠ 0)
    have hp2' : dist p !₂[1, 2] ^ 2 < (6 / 5 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ (Metric.mem_ball.mp hp2) dist_nonneg (by norm_num : 2 ≠ 0)
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two] at hp0' hp1' hp2'
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.dist_eq, sq_abs] at hp0' hp1' hp2'
    have hy : (p 1) ^ 2 < 11 / 25 := by nlinarith [sq_nonneg (p 0 - 1)]
    have hy2 : (p 1 - 2) ^ 2 > 36 / 25 := by nlinarith [sq_nonneg (p 1 + 4 / 5)]
    linarith [sq_nonneg (p 0 - 1)]
  have hgood : ∀ s : Finset (Fin 3), s.Nonempty → (⋂ i ∈ s, B i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ s, B i) := by
    intro s _ ⟨p, hp⟩
    exact (convex_iInter₂ fun i _ ↦ hconv i).contractibleSpace ⟨p, hp⟩
  exact ⟨hopen, hB, h01, h02, h12, h012, ⟨nerveUnionHomotopyEquiv B hopen hB hgood⟩⟩

/-- **Negative domain witness (non-good cover of `Circle`).** Covering `Circle` by the two
contractible open arcs `Circle \ {1}` and `Circle \ {-1}` gives a contractible `1`-simplex nerve
whose intersection `{z : Circle | z ≠ 1 ∧ z ≠ -1}` is disconnected (hence not contractible), and
`Realization (openCoverNerve U hU)` is not homotopy equivalent to `Circle`. -/
private theorem circle_twoOpenArcs_not_good_witness :
    let U : Fin 2 → TopologicalSpace.Opens Circle := fun i ↦
      if i = 0 then ⟨{z : Circle | z ≠ 1}, isOpen_ne⟩
      else ⟨{z : Circle | z ≠ -1}, isOpen_ne⟩
    ∃ (hU : ∀ i, ((U i : TopologicalSpace.Opens Circle) : Set Circle).Nonempty),
      (⋃ i, (U i : Set Circle) = Set.univ) ∧
      (∀ i, ContractibleSpace ↥((U i : TopologicalSpace.Opens Circle) : Set Circle)) ∧
      ¬ ContractibleSpace
        ↥((({0, 1} : Finset (Fin 2)).inf U : TopologicalSpace.Opens Circle) : Set Circle) ∧
      IsEmpty (ContinuousMap.HomotopyEquiv
        (Realization (openCoverNerve (X := TopCat.of Circle) U hU)) Circle) := by
  intro U
  have hU : ∀ i, ((U i : TopologicalSpace.Opens Circle) : Set Circle).Nonempty := fun i ↦ by
    fin_cases i
    · exact ⟨-1, Circle.neg_ne_self 1⟩
    · exact ⟨1, (Circle.neg_ne_self 1).symm⟩
  have hcover : (⋃ i, (U i : Set Circle)) = Set.univ := by
    refine Set.eq_univ_of_forall fun z ↦ Set.mem_iUnion.mpr ?_
    by_cases hz : z = 1
    · exact ⟨1, by simp [U, hz, (Circle.neg_ne_self 1).symm]⟩
    · exact ⟨0, by simp [U, hz]⟩
  have hcontract_each :
      ∀ i, ContractibleSpace ↥((U i : TopologicalSpace.Opens Circle) : Set Circle) := by
    intro i
    fin_cases i
    · let e : ↥((U 0 : TopologicalSpace.Opens Circle) : Set Circle) ≃ₜ
          {z : Circle | z ≠ -1} :=
        { toFun := fun z ↦ ⟨-z.val, fun h ↦ z.property (by simpa using congrArg Neg.neg h)⟩
          invFun := fun z ↦ ⟨-z.val, fun h ↦ z.property (by simpa using congrArg Neg.neg h)⟩
          left_inv := fun z ↦ Subtype.ext (neg_neg z.val)
          right_inv := fun z ↦ Subtype.ext (neg_neg z.val)
          continuous_toFun :=
            (continuous_neg.comp continuous_subtypeVal).subtype_mk _
          continuous_invFun :=
            (continuous_neg.comp continuous_subtypeVal).subtype_mk _ }
      have h1 : ContractibleSpace {z : Circle | z ≠ -1} :=
        (contractible_iff_id_nullhomotopic {z : Circle | z ≠ -1}).mpr
          ⟨⟨1, (Circle.neg_ne_self 1).symm⟩, ⟨TauCeti.circleChordHomotopy.toHomotopy⟩⟩
      exact e.contractibleSpace_iff.mpr h1
    · exact (contractible_iff_id_nullhomotopic
          ↥((U 1 : TopologicalSpace.Opens Circle) : Set Circle)).mpr
        ⟨⟨1, (Circle.neg_ne_self 1).symm⟩, ⟨TauCeti.circleChordHomotopy.toHomotopy⟩⟩
  have hnot_contract_inter :
      ¬ ContractibleSpace
        ↥((({0, 1} : Finset (Fin 2)).inf U : TopologicalSpace.Opens Circle) : Set Circle) := by
    intro hc
    have hpre : PreconnectedSpace
        ↥((({0, 1} : Finset (Fin 2)).inf U : TopologicalSpace.Opens Circle) : Set Circle) :=
      inferInstance
    let S := ↥((({0, 1} : Finset (Fin 2)).inf U : TopologicalSpace.Opens Circle) : Set Circle)
    let Vpos : Set S := {z : S | 0 < (z.val : ℂ).im}
    let Vneg : Set S := {z : S | (z.val : ℂ).im < 0}
    have hVpos_open : IsOpen Vpos :=
      isOpen_Ioi.preimage (Complex.continuous_im.comp
        (continuous_subtypeVal.comp continuous_subtypeVal))
    have hVneg_open : IsOpen Vneg :=
      isOpen_Iio.preimage (Complex.continuous_im.comp
        (continuous_subtypeVal.comp continuous_subtypeVal))
    have hsub : (Set.univ : Set S) ⊆ Vpos ∪ Vneg := by
      rintro ⟨z, hz⟩ -
      change z ∈ ((({0, 1} : Finset (Fin 2)).inf U : TopologicalSpace.Opens Circle) : Set Circle)
        at hz
      rw [TopologicalSpace.Opens.coe_finset_inf] at hz
      simp only [Finset.inf_eq_iInf, Set.iInf_eq_iInter, Set.mem_iInter, Finset.mem_insert,
        Finset.mem_singleton, forall_eq_or_imp, forall_eq, U] at hz
      obtain ⟨hz1, hzn1⟩ := hz
      change z ≠ 1 at hz1
      change z ≠ -1 at hzn1
      have him0 : (z : ℂ).im ≠ 0 := by
        intro him
        have hre : (z : ℂ).re ^ 2 = 1 := by
          have hn := Circle.normSq_coe z
          rw [Complex.normSq_apply, him, mul_zero, add_zero, ← sq] at hn
          exact hn
        rcases sq_eq_one_iff.mp hre with hre1 | hre1
        · exact hz1 (Circle.ext (Complex.ext (by simpa using hre1) (by simpa using him)))
        · exact hzn1 (Circle.ext (Complex.ext (by simpa using hre1) (by simpa using him)))
      rcases lt_or_gt_of_ne him0 with hlt | hgt
      · exact Or.inr hlt
      · exact Or.inl hgt
    have hne1 : (Set.univ ∩ Vpos).Nonempty := by
      let zi : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
      have hzi : zi ∈ ((({0, 1} : Finset (Fin 2)).inf U : TopologicalSpace.Opens Circle) :
          Set Circle) := by
        rw [TopologicalSpace.Opens.coe_finset_inf]
        simp only [Finset.inf_eq_iInf, Set.iInf_eq_iInter, Set.mem_iInter, Finset.mem_insert,
          Finset.mem_singleton, forall_eq_or_imp, forall_eq, U]
        exact ⟨fun h ↦ by simpa [zi] using congrArg (fun w : Circle ↦ (w : ℂ).im) h,
          fun h ↦ by simpa [zi] using congrArg (fun w : Circle ↦ (w : ℂ).im) h⟩
      exact ⟨⟨zi, hzi⟩, Set.mem_univ _, by simp [Vpos, zi]⟩
    have hne2 : (Set.univ ∩ Vneg).Nonempty := by
      let zni : Circle := ⟨-Complex.I, mem_sphere_zero_iff_norm.mpr (by simp)⟩
      have hzni : zni ∈ ((({0, 1} : Finset (Fin 2)).inf U : TopologicalSpace.Opens Circle) :
          Set Circle) := by
        rw [TopologicalSpace.Opens.coe_finset_inf]
        simp only [Finset.inf_eq_iInf, Set.iInf_eq_iInter, Set.mem_iInter, Finset.mem_insert,
          Finset.mem_singleton, forall_eq_or_imp, forall_eq, U]
        exact ⟨fun h ↦ by simpa [zni] using congrArg (fun w : Circle ↦ (w : ℂ).im) h,
          fun h ↦ by simpa [zni] using congrArg (fun w : Circle ↦ (w : ℂ).im) h⟩
      exact ⟨⟨zni, hzni⟩, Set.mem_univ _, by simp [Vneg, zni]⟩
    obtain ⟨z, _, hz1, hz2⟩ :=
      hpre.isPreconnected_univ Vpos Vneg hVpos_open hVneg_open hsub hne1 hne2
    change 0 < (z.val : ℂ).im at hz1
    change (z.val : ℂ).im < 0 at hz2
    exact lt_asymm hz1 hz2
  have hnot_homotopyEquiv :
      IsEmpty (ContinuousMap.HomotopyEquiv
        (Realization (openCoverNerve (X := TopCat.of Circle) U hU)) Circle) := by
    refine ⟨fun e ↦ ?_⟩
    let K := openCoverNerve (X := TopCat.of Circle) U hU
    have hK_univ : (Finset.univ : Finset (Fin 2)) ∈ K := by
      let zi : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
      have hzi : zi ∈ (((Finset.univ : Finset (Fin 2)).inf U : TopologicalSpace.Opens Circle) :
          Set Circle) := by
        rw [TopologicalSpace.Opens.coe_finset_inf]
        simp only [Finset.inf_eq_iInf, Set.iInf_eq_iInter, Set.mem_iInter, Finset.mem_univ,
          forall_true_left]
        intro i
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, U, zi]
          exact fun h ↦ by simpa [zi] using congrArg (fun w : Circle ↦ (w : ℂ).im) h
        · simp only [Fin.mk_one, Fin.isValue, U, zi]
          exact fun h ↦ by simpa [zi] using congrArg (fun w : Circle ↦ (w : ℂ).im) h
      exact (mem_openCoverNerve (X := TopCat.of Circle) (U := U) (hU := hU)).mpr
        ⟨⟨0, Finset.mem_univ 0⟩, ⟨zi, hzi⟩⟩
    have hfin : K.faces.Finite := Set.toFinite K.faces
    let v₀ := vertex K (0 : Fin 2)
    let H_K : (ContinuousMap.id (Realization K)).Homotopy
        (ContinuousMap.const (Realization K) v₀) :=
      { toFun := fun p ↦ ⟨(1 - (p.1 : ℝ)) • p.2.val + (p.1 : ℝ) • v₀.val,
          PaperLib.AbstractSimplicialComplex.lineMap_realization_mem_of_subset K hK_univ
            (Finset.subset_univ _) (Finset.subset_univ _) p.1⟩
        continuous_toFun := PaperLib.AbstractSimplicialComplex.continuous_lineMap_realization hfin
          (ContinuousMap.id (Realization K)) (ContinuousMap.const (Realization K) v₀)
          continuous_id continuous_const _
        map_zero_left := fun _ ↦ Subtype.ext (by simp)
        map_one_left := fun _ ↦ Subtype.ext (by simp) }
    have hK_contract : ContractibleSpace (Realization K) :=
      (contractible_iff_id_nullhomotopic (Realization K)).mpr ⟨v₀, ⟨H_K⟩⟩
    have hC_contract : ContractibleSpace Circle := e.symm.contractibleSpace
    obtain ⟨c₀, ⟨H_C⟩⟩ := id_nullhomotopic Circle
    let F : C(unitInterval × unitInterval, Circle) :=
      H_C.toContinuousMap.comp
        ((ContinuousMap.id unitInterval).prodMap Circle.expLoop.toContinuousMap)
    have hdeg := Circle.degree_eq_of_homotopy Circle.expLoop (Path.refl c₀) F
      (fun t ↦ H_C.apply_zero (Circle.expLoop t))
      (fun t ↦ H_C.apply_one (Circle.expLoop t))
      (fun s ↦ by simp [F])
    rw [Circle.degree_expLoop, Circle.degree_refl] at hdeg
    exact one_ne_zero hdeg
  exact ⟨hU, hcover, hcontract_each, hnot_contract_inter, hnot_homotopyEquiv⟩

end Witnesses

end AbstractSimplicialComplex
