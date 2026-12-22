/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.CompactLimits
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Measure-Zero Hausdorff Limits and Empty-Interior Equivalence

This module establishes the measure-theoretic engine for Speissegger's frontier and complementation
arguments:

* **Zero-Measure Hausdorff Limit Theorem** (`Real.interior_eq_empty_of_zero_volume_hausdorffLimit`):
  if `F m ⊆ closedCube n` has `volume (F m) = 0`, uniformly bounded connected components on closed
  boxes, and `HausdorffLimit F A` with `A` closed, then `interior A = ∅`.
* **Empty-Interior / Zero-Volume Equivalence for `ℋ_n(D)`**
  (`Real.IsCompactLimit.interior_eq_empty_iff_volume_eq_zero`): a compact limit `A ∈ ℋ_n(D)` has
  `interior A = ∅` if and only if `volume A = 0`.
* Public definability helpers (`isDefinableFun_gramDet`, `isDefinableFun_fderiv_single_right`,
  `isDefinableFun_pullbackForm`) and Hausdorff limit helpers (`HausdorffLimit.of_monotone_iUnion`,
  `HausdorffLimit.frontier_subset_of_frontier_subset`).
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace Real

/-! ### 1. Fubini, Measurability, and 1D Component Helpers -/

private lemma piFinSuccAbove_last_symm {n : ℕ} (t : ℝ) (x : Fin n → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).symm (t, x) =
      Fin.snoc x t := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [MeasurableEquiv.piFinSuccAbove]
  · simp [MeasurableEquiv.piFinSuccAbove]

/-- Fubini null-slice lemma along the last coordinate: if `S ⊆ Fin (n + 1) → ℝ` has measure zero,
then for almost every `t : ℝ`, the horizontal slice `{x | Fin.snoc x t ∈ S}` has measure zero. -/
theorem measure_ae_null_snoc {n : ℕ} {S : Set (Fin (n + 1) → ℝ)} (hS : volume S = 0) :
    ∀ᵐ t : ℝ ∂volume, volume {x : Fin n → ℝ | Fin.snoc x t ∈ S} = 0 := by
  obtain ⟨T, hST, hTm, hT0⟩ := exists_measurable_superset_of_null hS
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
  have he : MeasurePreserving e.symm (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).symm
  have hprod0 : (volume.prod volume) (e.symm ⁻¹' T) = 0 := by
    rw [he.measure_preimage hTm.nullMeasurableSet, hT0]
  have hae := Measure.measure_ae_null_of_prod_null hprod0
  filter_upwards [hae] with t ht
  have hsub : {x : Fin n → ℝ | Fin.snoc x t ∈ S} ⊆ Prod.mk t ⁻¹' (e.symm ⁻¹' T) := fun x hx ↦ by
    change e.symm (t, x) ∈ T
    rw [piFinSuccAbove_last_symm]
    exact hST hx
  exact measure_mono_null hsub ht

/-- Fubini null-slice lemma along the first `n` coordinates: if `S ⊆ Fin (n + 1) → ℝ` has measure
zero, then for almost every `x : Fin n → ℝ`, `{t | Fin.snoc x t ∈ S}` has measure zero. -/
theorem measure_ae_null_init {n : ℕ} {S : Set (Fin (n + 1) → ℝ)} (hS : volume S = 0) :
    ∀ᵐ x : Fin n → ℝ ∂volume, volume {t : ℝ | Fin.snoc x t ∈ S} = 0 := by
  obtain ⟨T, hST, hTm, hT0⟩ := exists_measurable_superset_of_null hS
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
  have he : MeasurePreserving (e.symm ∘ Prod.swap) (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).symm.comp
      Measure.measurePreserving_swap
  have hprod0 : (volume.prod volume) ((e.symm ∘ Prod.swap) ⁻¹' T) = 0 := by
    rw [he.measure_preimage hTm.nullMeasurableSet, hT0]
  have hae := Measure.measure_ae_null_of_prod_null hprod0
  filter_upwards [hae] with x hx
  have hsub : {t : ℝ | Fin.snoc x t ∈ S} ⊆ Prod.mk x ⁻¹' ((e.symm ∘ Prod.swap) ⁻¹' T) :=
    fun t ht ↦ by
      change e.symm (t, x) ∈ T
      rw [piFinSuccAbove_last_symm]
      exact hST ht
  exact measure_mono_null hsub hx

/-- Converse Fubini null lemma on any coordinate `l : Fin (n + 1)` for a measurable set: if every
1D fiber `{t | Fin.insertNth l t x ∈ S}` has measure zero, then `volume S = 0`. -/
theorem measure_null_of_insertNth_null {n : ℕ} (l : Fin (n + 1)) {S : Set (Fin (n + 1) → ℝ)}
    (hSm : MeasurableSet S)
    (hfib : ∀ x : Fin n → ℝ, volume {t : ℝ | Fin.insertNth l t x ∈ S} = 0) :
    volume S = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) l
  have he : MeasurePreserving (e.symm ∘ Prod.swap) (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) l).symm.comp
      Measure.measurePreserving_swap
  rw [← he.measure_preimage hSm.nullMeasurableSet]
  have hmeas : MeasurableSet ((e.symm ∘ Prod.swap) ⁻¹' S) := hSm.preimage he.measurable
  rw [Measure.measure_prod_null hmeas]
  refine Eventually.of_forall fun x ↦ ?_
  have hEq : Prod.mk x ⁻¹' ((e.symm ∘ Prod.swap) ⁻¹' S) = {t : ℝ | Fin.insertNth l t x ∈ S} := by
    ext t; rfl
  change volume (Prod.mk x ⁻¹' ((e.symm ∘ Prod.swap) ⁻¹' S)) = 0
  rw [hEq]
  exact hfib x

/-- A set of Lebesgue measure zero in `Fin n → ℝ` has empty interior. -/
theorem interior_eq_empty_of_volume_eq_zero {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : volume S = 0) : interior S = ∅ :=
  Measure.interior_eq_empty_of_null hS

private lemma volume_pos_init_fibers_of_closed {n : ℕ} {A : Set (Fin (n + 1) → ℝ)}
    (hAcl : IsClosed A) (hvol : volume A ≠ 0) :
    volume {x : Fin n → ℝ | volume {t : ℝ | Fin.snoc x t ∈ A} ≠ 0} ≠ 0 := by
  intro h0
  apply hvol
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
  have he : MeasurePreserving (e.symm ∘ Prod.swap) (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).symm.comp
      Measure.measurePreserving_swap
  rw [← he.measure_preimage hAcl.measurableSet.nullMeasurableSet]
  have hmeas : MeasurableSet ((e.symm ∘ Prod.swap) ⁻¹' A) :=
    hAcl.measurableSet.preimage he.measurable
  rw [Measure.measure_prod_null hmeas]
  have hae : ∀ᵐ x : Fin n → ℝ ∂volume, x ∉ {x : Fin n → ℝ |
      volume {t : ℝ | Fin.snoc x t ∈ A} ≠ 0} := by
    rw [ae_iff]
    simpa only [mem_ofPred_eq, not_not] using h0
  filter_upwards [hae] with x hx
  have hx0 : volume {t : ℝ | Fin.snoc x t ∈ A} = 0 := not_not.mp hx
  have hEq : Prod.mk x ⁻¹' ((e.symm ∘ Prod.swap) ⁻¹' A) = {t : ℝ | Fin.snoc x t ∈ A} := by
    ext t
    change e.symm (t, x) ∈ A ↔ Fin.snoc x t ∈ A
    rw [piFinSuccAbove_last_symm]
  rw [hEq, hx0]; rfl

/-- A 1D set with finitely many connected components and empty interior is finite (with at most
`N` elements). -/
theorem finite_of_hasBoundedComponents_of_interior_eq_empty {N : ℕ} {S : Set ℝ}
    (hN : HasBoundedComponents N S) (hint : interior S = ∅) : S.Finite := by
  obtain ⟨T, hTcard, hThit⟩ := hN
  refine T.finite_toSet.subset fun x hx ↦ ?_
  obtain ⟨y, hyT, hycc⟩ := hThit.2 x hx
  have hxy : x = y := by
    by_contra hne
    have hconn : IsPreconnected (connectedComponentIn S x) := isPreconnected_connectedComponentIn
    have hxcc : x ∈ connectedComponentIn S x := mem_connectedComponentIn hx
    have hsub : connectedComponentIn S x ⊆ S := connectedComponentIn_subset S x
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hIcc : Icc x y ⊆ S := (hconn.Icc_subset hxcc hycc).trans hsub
      have hmid : (x + y) / 2 ∈ interior S :=
        interior_mono hIcc (by rw [interior_Icc]; exact ⟨by linarith, by linarith⟩)
      rw [hint] at hmid; exact hmid
    · have hIcc : Icc y x ⊆ S := (hconn.Icc_subset hycc hxcc).trans hsub
      have hmid : (y + x) / 2 ∈ interior S :=
        interior_mono hIcc (by rw [interior_Icc]; exact ⟨by linarith, by linarith⟩)
      rw [hint] at hmid; exact hmid
  exact hxy ▸ hyT

private lemma exists_rat_Icc_of_volume_ne_zero_of_hasBoundedComponents {N : ℕ} {S : Set ℝ}
    (hN : HasBoundedComponents N S) (hvol : volume S ≠ 0) :
    ∃ p q : ℚ, p < q ∧ Icc (p : ℝ) q ⊆ S := by
  have hint : (interior S).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    intro hemp
    have hfin := finite_of_hasBoundedComponents_of_interior_eq_empty hN hemp
    exact hvol (hfin.countable.measure_zero volume)
  obtain ⟨x, hx⟩ := hint
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  obtain ⟨p, hxp, hpx⟩ := exists_rat_btwn (show x - r < x by linarith)
  obtain ⟨q, hxq, hqx⟩ := exists_rat_btwn (show x < x + r by linarith)
  refine ⟨p, q, by exact_mod_cast hpx.trans hxq, fun t ht ↦ interior_subset (hball ?_)⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [ht.1, ht.2]

private lemma exists_nonempty_interior_of_open_subset_iUnion_closed {E : Type*} [TopologicalSpace E]
    {m : ℕ} {U : Set E} {F : Fin m → Set E}
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) (hF_cl : ∀ i, IsClosed (F i))
    (hcov : U ⊆ ⋃ i : Fin m, F i) :
    ∃ i : Fin m, (interior (F i)).Nonempty := by
  induction m generalizing U with
  | zero =>
    obtain ⟨x, hx⟩ := hU_ne
    obtain ⟨_, ⟨i, rfl⟩, _⟩ := hcov hx
    exact Fin.elim0 i
  | succ m ih =>
    by_cases hlast : (interior (F (Fin.last m))).Nonempty
    · exact ⟨Fin.last m, hlast⟩
    · have hU'_open : IsOpen (U \ F (Fin.last m)) :=
        hU_open.sdiff (hF_cl (Fin.last m))
      have hU'_ne : (U \ F (Fin.last m)).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
        exact hlast (hU_ne.mono (interior_maximal hemp hU_open))
      have hcov' : U \ F (Fin.last m) ⊆ ⋃ i : Fin m, F i.castSucc := by
        intro x ⟨hxU, hxnot⟩
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov hxU)
        refine Fin.lastCases (fun h ↦ (hxnot h).elim) (fun i h ↦ Set.mem_iUnion.mpr ⟨i, h⟩) j hj
      obtain ⟨i, hi⟩ := ih hU'_open hU'_ne (fun i ↦ hF_cl i.castSucc) hcov'
      exact ⟨i.castSucc, hi⟩

/-! ### 2. Hausdorff Limit Helpers and Zero-Measure Hausdorff Limit Theorem -/

/-- A monotone increasing sequence `F m ⊆ closedCube n` converges in Hausdorff distance to
`closure (⋃ m, F m)`. -/
theorem HausdorffLimit.of_monotone_iUnion {n : ℕ} {F : ℕ → Set (Fin n → ℝ)}
    (hsub : ∀ m, F m ⊆ closedCube n) (hmono : Monotone F) :
    HausdorffLimit F (closure (⋃ m, F m)) := by
  by_cases hemp : ⋃ m, F m = ∅
  · rw [hemp, closure_empty]
    intro ε _
    refine ⟨0, fun m _ ↦ ⟨fun x hx ↦ ?_, fun _ hy ↦ hy.elim⟩⟩
    have hxU : x ∈ ⋃ k, F k := Set.mem_iUnion.mpr ⟨m, hx⟩
    rw [hemp] at hxU
    exact hxU.elim
  · have hcl_sub : closure (⋃ m, F m) ⊆ closedCube n :=
      closure_minimal (Set.iUnion_subset hsub) (isClosed_closedCube n)
    have hcomp : IsCompact (closure (⋃ m, F m)) :=
      (isCompact_closedCube n).of_isClosed_subset isClosed_closure hcl_sub
    intro ε hε
    have hcov : closure (⋃ m, F m) ⊆ ⋃ x ∈ (⋃ m, F m), Metric.ball x (ε / 2) := by
      intro y hy
      obtain ⟨x, hxU, hxy⟩ := Metric.mem_closure_iff.mp hy (ε / 2) (half_pos hε)
      exact Set.mem_biUnion hxU hxy
    obtain ⟨s, hsU, hsfin, hscov⟩ := hcomp.elim_finite_subcover_image
      (fun x _ ↦ Metric.isOpen_ball) hcov
    let sf : Finset (Fin n → ℝ) := hsfin.toFinset
    have hchoose : ∀ x ∈ sf, ∃ k, x ∈ F k := fun x hx ↦
      Set.mem_iUnion.mp (hsU (hsfin.mem_toFinset.mp hx))
    classical
    choose idx hidx using hchoose
    let N : ℕ := sf.attach.sup fun x ↦ idx x.val x.property
    refine ⟨N, fun m hm ↦ ⟨fun x hx ↦ ⟨x, subset_closure (Set.mem_iUnion.mpr ⟨m, hx⟩),
      by simpa using hε⟩, fun y hy ↦ ?_⟩⟩
    obtain ⟨x, hxs, hxy⟩ := Set.mem_iUnion₂.mp (hscov hy)
    have hxsf : x ∈ sf := hsfin.mem_toFinset.mpr hxs
    have hxm : x ∈ F m :=
      hmono ((Finset.le_sup (f := fun z : {z // z ∈ sf} ↦ idx z.val z.property)
        (Finset.mem_attach sf ⟨x, hxsf⟩)).trans hm) (hidx x hxsf)
    exact ⟨x, hxm, (dist_comm x y ▸ Metric.mem_ball.mp hxy).trans (half_lt_self hε)⟩

/-- Segment-IVT transfer of frontiers under Hausdorff convergence: if `F m → A` (`A` closed),
`K m → Z` (`Z` closed), and `frontier (F m) ⊆ K m` for every `m`, then `frontier A ⊆ Z`. -/
theorem HausdorffLimit.frontier_subset_of_frontier_subset {n : ℕ}
    {F K : ℕ → Set (Fin n → ℝ)} {A Z : Set (Fin n → ℝ)}
    (hAcl : IsClosed A) (hFA : HausdorffLimit F A)
    (hZcl : IsClosed Z) (hKZ : HausdorffLimit K Z)
    (hfr : ∀ m, frontier (F m) ⊆ K m) :
    frontier A ⊆ Z := by
  intro x hx
  rw [← hZcl.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have hxA : x ∈ A := hAcl.closure_eq ▸ hx.1
  have hxAc : x ∈ closure Aᶜ := by rw [closure_compl]; exact hx.2
  obtain ⟨u, huAc, hxu⟩ := Metric.mem_closure_iff.mp hxAc (ε / 4) (by linarith)
  obtain ⟨δ, hδ, hball_u⟩ := Metric.isOpen_iff.mp hAcl.isOpen_compl u huAc
  let r : ℝ := min (ε / 4) (δ / 2)
  have hr : 0 < r := lt_min (by linarith) (by linarith)
  obtain ⟨N₁, hN₁⟩ := hFA r hr
  obtain ⟨N₂, hN₂⟩ := hKZ (ε / 4) (by linarith)
  let m := max N₁ N₂
  have hm₁ := hN₁ m (le_max_left N₁ N₂)
  have hm₂ := hN₂ m (le_max_right N₁ N₂)
  have hu_not : u ∉ F m := by
    intro huFm
    obtain ⟨a, haA, hua⟩ := hm₁.1 u huFm
    have ha_ball : a ∈ Metric.ball u δ := by
      rw [Metric.mem_ball, dist_comm]
      exact hua.trans_le ((min_le_right _ _).trans (by linarith))
    exact hball_u ha_ball haA
  obtain ⟨v, hvFm, hxv⟩ := hm₁.2 x hxA
  have hxv' : dist x v < ε / 4 := (dist_comm v x ▸ hxv).trans_le (min_le_left _ _)
  let γ : ℝ → Fin n → ℝ := fun t ↦ (1 - t) • u + t • v
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hγ0 : γ 0 = u := by simp [γ]
  have hγ1 : γ 1 = v := by simp [γ]
  let T : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∈ F m}
  have hT_ne : T.Nonempty := ⟨1, ⟨by norm_num, le_rfl⟩, hγ1.symm ▸ hvFm⟩
  have hT_bdd : BddBelow T := ⟨0, fun _ ht ↦ ht.1.1⟩
  let t₀ : ℝ := sInf T
  have ht₀_ge : 0 ≤ t₀ := le_csInf hT_ne fun _ ht ↦ ht.1.1
  have ht₀_le : t₀ ≤ 1 := csInf_le hT_bdd ⟨⟨by norm_num, le_rfl⟩, hγ1.symm ▸ hvFm⟩
  have hγt₀_cl : γ t₀ ∈ closure (F m) := by
    rw [Metric.mem_closure_iff]
    intro η hη
    obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.continuousAt_iff.mp hγ_cont.continuousAt η hη
    obtain ⟨t, htT, htt₀⟩ := exists_lt_of_csInf_lt hT_ne (show t₀ < t₀ + ρ by linarith)
    have ht_ge : t₀ ≤ t := csInf_le hT_bdd htT
    have hdt : dist t t₀ < ρ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht_ge)]; linarith
    exact ⟨γ t, htT.2, by simpa [dist_comm] using hρ_ball hdt⟩
  have hγt₀_clc : γ t₀ ∈ closure (F m)ᶜ := by
    by_cases ht0 : t₀ = 0
    · exact subset_closure (by simpa [ht0, hγ0] using hu_not)
    · have ht0_pos : 0 < t₀ := lt_of_le_of_ne ht₀_ge (Ne.symm ht0)
      rw [Metric.mem_closure_iff]
      intro η hη
      obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.continuousAt_iff.mp hγ_cont.continuousAt η hη
      let s : ℝ := max 0 (t₀ - ρ / 2)
      have hs_lt : s < t₀ := max_lt ht0_pos (by linarith)
      have hs_Icc : s ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, hs_lt.le.trans ht₀_le⟩
      have hs_not : γ s ∉ F m := fun hmem ↦ not_le_of_gt hs_lt (csInf_le hT_bdd ⟨hs_Icc, hmem⟩)
      have hds : dist s t₀ < ρ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs_lt.le)]
        have : t₀ - ρ / 2 ≤ s := le_max_right _ _
        linarith
      exact ⟨γ s, hs_not, by simpa [dist_comm] using hρ_ball hds⟩
  have hγt₀_K : γ t₀ ∈ K m := hfr m ⟨hγt₀_cl, by rw [closure_compl] at hγt₀_clc; exact hγt₀_clc⟩
  obtain ⟨z, hzZ, hγz⟩ := hm₂.1 (γ t₀) hγt₀_K
  have hxγ : dist x (γ t₀) < ε / 4 := by
    rw [dist_pi_lt_iff (by linarith)]
    intro i
    have h1 : |x i - u i| < ε / 4 := by
      simpa [Real.dist_eq] using (dist_le_pi_dist x u i).trans_lt hxu
    have h2 : |x i - v i| < ε / 4 := by
      simpa [Real.dist_eq] using (dist_le_pi_dist x v i).trans_lt hxv'
    rw [Real.dist_eq]
    have hcomb : x i - γ t₀ i = (1 - t₀) * (x i - u i) + t₀ * (x i - v i) := by
      simp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hcomb]
    calc |(1 - t₀) * (x i - u i) + t₀ * (x i - v i)|
        ≤ |(1 - t₀) * (x i - u i)| + |t₀ * (x i - v i)| := abs_add_le _ _
      _ = (1 - t₀) * |x i - u i| + t₀ * |x i - v i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht₀_ge]
      _ < (1 - t₀) * (ε / 4) + t₀ * (ε / 4) := by
          by_cases h0 : t₀ = 0
          · rw [h0]; linarith
          · by_cases h1' : t₀ = 1
            · rw [h1']; linarith
            · have hpos1 : 0 < 1 - t₀ := by
                exact sub_pos.mpr (lt_of_le_of_ne ht₀_le h1')
              have hpos2 : 0 < t₀ := lt_of_le_of_ne ht₀_ge (Ne.symm h0)
              nlinarith
      _ = ε / 4 := by ring
  exact ⟨z, hzZ, (dist_triangle x (γ t₀) z).trans_lt (by linarith)⟩

private lemma blaschke_selection_fin {n r : ℕ} (K : Fin r → ℕ → Set (Fin n → ℝ))
    (hsub : ∀ j m, K j m ⊆ closedCube n) :
    ∃ (φ : ℕ → ℕ) (B : Fin r → Set (Fin n → ℝ)),
      StrictMono φ ∧ (∀ j, B j ⊆ closedCube n) ∧ (∀ j, IsClosed (B j)) ∧
      ∀ j, HausdorffLimit (fun m ↦ K j (φ m)) (B j) := by
  induction r with
  | zero =>
    exact ⟨id, Fin.elim0, strictMono_id, fun j ↦ Fin.elim0 j,
      fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
  | succ r ih =>
    obtain ⟨φ₁, B₁, hφ₁, hB₁_sub, hB₁_cl, hB₁_lim⟩ :=
      ih (fun j ↦ K j.castSucc) (fun j m ↦ hsub j.castSucc m)
    obtain ⟨φ₂, B_last, hφ₂, hBl_sub, hBl_cl, hBl_lim⟩ :=
      blaschke_selection (fun m ↦ K (Fin.last r) (φ₁ m)) (fun m ↦ hsub (Fin.last r) (φ₁ m))
    refine ⟨φ₁ ∘ φ₂, Fin.snoc B₁ B_last, hφ₁.comp hφ₂,
      fun j ↦ Fin.lastCases (by simpa using hBl_sub) (fun i ↦ by simpa using hB₁_sub i) j,
      fun j ↦ Fin.lastCases (by simpa using hBl_cl) (fun i ↦ by simpa using hB₁_cl i) j,
      fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j⟩
    · simpa [Function.comp_def] using hBl_lim
    · simpa [Function.comp_def] using (hB₁_lim i).comp_strictMono hφ₂

/-- **Zero-Measure Hausdorff Limit Theorem**: if `F m ⊆ closedCube n` has measure zero and
uniformly bounded connected components on every closed box, and `HausdorffLimit F A` (`A` closed),
then `interior A = ∅`. -/
theorem interior_eq_empty_of_zero_volume_hausdorffLimit {n N : ℕ}
    {F : ℕ → Set (Fin n → ℝ)} {A : Set (Fin n → ℝ)}
    (hF_sub : ∀ m, F m ⊆ closedCube n) (hA_cl : IsClosed A) (hlim : HausdorffLimit F A)
    (hvol : ∀ m, volume (F m) = 0)
    (hbox : ∀ m (lo hi : Fin n → ℝ),
      HasBoundedComponents N (F m ∩ Set.pi Set.univ fun i ↦ Icc (lo i) (hi i))) :
    interior A = ∅ := by
  induction n generalizing N with
  | zero =>
    have hFemp : ∀ m, F m = ∅ := fun m ↦ by
      by_contra hne
      obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hne
      have huniv : F m = Set.univ :=
        Set.eq_univ_of_forall fun y ↦ (Subsingleton.elim x y) ▸ hx
      have hpos : (0 : ENNReal) < volume (Set.univ : Set (Fin 0 → ℝ)) :=
        isOpen_univ.measure_pos volume ⟨Fin.elim0, trivial⟩
      rw [← huniv, hvol m] at hpos
      exact lt_irrefl 0 hpos
    have hAemp : A = ∅ := by
      have h0 : HausdorffLimit F (∅ : Set (Fin 0 → ℝ)) := by
        intro ε _
        exact ⟨0, fun m _ ↦ ⟨fun x hx ↦ (hFemp m ▸ hx).elim, fun _ hy ↦ hy.elim⟩⟩
      exact HausdorffLimit.unique hA_cl isClosed_empty hlim h0
    rw [hAemp, interior_empty]
  | succ n ih =>
    by_contra hne
    obtain ⟨z₀, hz₀⟩ := Set.ne_empty_iff_nonempty.mp hne
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z₀ hz₀
    let a : Fin (n + 1) → ℝ := fun i ↦ z₀ i - ρ / 2
    let b : Fin (n + 1) → ℝ := fun i ↦ z₀ i + ρ / 2
    have hQsub : Set.pi Set.univ (fun i ↦ Icc (a i) (b i)) ⊆ A := by
      intro z hz
      refine interior_subset (hball ?_)
      rw [Metric.mem_ball, dist_pi_lt_iff hρ]
      intro i
      rw [Real.dist_eq, abs_lt]
      have hzi := hz i (Set.mem_univ i)
      simp only [a, b, mem_Icc] at hzi
      constructor <;> linarith [hzi.1, hzi.2]
    let Q' : Set (Fin n → ℝ) :=
      Set.pi Set.univ fun i : Fin n ↦ Ioo (a i.castSucc) (b i.castSucc)
    have hQ'_open : IsOpen Q' := by
      have hEq : Q' = ⋂ i : Fin n,
          (fun x : Fin n → ℝ ↦ x i) ⁻¹' Ioo (a i.castSucc) (b i.castSucc) := by
        ext x; simp [Q']
      rw [hEq]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (continuous_apply i)
    have hQ'_ne : Q'.Nonempty := ⟨Fin.init z₀, fun i _ ↦ by
      simp only [Fin.init, a, b, mem_Ioo]; constructor <;> linarith⟩
    -- Build `Good := {t | ∀ m, volume {x | Fin.snoc x t ∈ F m} = 0}` with null complement.
    let Good : Set ℝ := {t : ℝ | ∀ m : ℕ, volume {x : Fin n → ℝ | Fin.snoc x t ∈ F m} = 0}
    have hGood_compl : volume Goodᶜ = 0 := by
      have hEq : Goodᶜ = ⋃ m : ℕ, {t : ℝ | volume {x : Fin n → ℝ | Fin.snoc x t ∈ F m} ≠ 0} := by
        ext t; simp [Good]
      rw [hEq]
      refine measure_iUnion_null fun m ↦ ?_
      have hae := measure_ae_null_snoc (hvol m)
      rwa [ae_iff] at hae
    -- Partition `[a_last, b_last]` into `2N + 1` equal slots of width `w`.
    let aL : ℝ := a (Fin.last n)
    let bL : ℝ := b (Fin.last n)
    let w : ℝ := (bL - aL) / (2 * (N : ℝ) + 1)
    have hw_pos : 0 < w := div_pos (by simp only [aL, bL, a, b]; linarith) (by positivity)
    let c : Fin (N + 1) → ℝ := fun j ↦ aL + (2 * (j : ℝ)) * w
    let d : Fin (N + 1) → ℝ := fun j ↦ aL + (2 * (j : ℝ) + 1) * w
    have hcd_le : ∀ j : Fin (N + 1), aL ≤ c j ∧ d j ≤ bL := fun j ↦ by
      have hjle : (j : ℝ) ≤ N := Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)
      refine ⟨by simp only [c]; nlinarith, ?_⟩
      simp only [d, w]
      have hden : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
      have hfrac : (2 * (j : ℝ) + 1) / (2 * (N : ℝ) + 1) ≤ 1 :=
        (div_le_one hden).mpr (by linarith)
      have hpos : 0 < bL - aL := by simp only [aL, bL, a, b]; linarith
      have hmul : (2 * (j : ℝ) + 1) * ((bL - aL) / (2 * (N : ℝ) + 1)) ≤ bL - aL := by
        rw [mul_div_left_comm]
        nlinarith
      linarith
    have hgood_gap : ∀ j : Fin N, ∃ t ∈ Good, d j.castSucc < t ∧ t < c j.succ := fun j ↦ by
      have hlt : d j.castSucc < c j.succ := by
        simp only [c, d, Fin.val_castSucc, Fin.val_succ]; push_cast; linarith
      have hpos : (0 : ENNReal) < volume (Ioo (d j.castSucc) (c j.succ)) :=
        isOpen_Ioo.measure_pos volume ⟨(d j.castSucc + c j.succ) / 2, by linarith, by linarith⟩
      by_contra hno
      push Not at hno
      have hsub : Ioo (d j.castSucc) (c j.succ) ⊆ Goodᶜ := fun t ht htg ↦
        not_lt_of_ge (hno t htg ht.1) ht.2
      have hle : volume (Ioo (d j.castSucc) (c j.succ)) ≤ volume Goodᶜ := measure_mono hsub
      rw [hGood_compl] at hle
      exact not_lt_of_ge hle hpos
    choose t ht_good hdt htc using hgood_gap
    -- Extract a common Blaschke subsequence for the `N` slices at `t j`.
    let slice : Fin N → ℕ → Set (Fin n → ℝ) :=
      fun j m ↦ {x : Fin n → ℝ | Fin.snoc x (t j) ∈ F m}
    have hslice_sub : ∀ j m, slice j m ⊆ closedCube n := fun j m x hx ↦ by
      rw [mem_closedCube]
      intro i
      have hmem := (mem_closedCube.mp (hF_sub m hx)) i.castSucc
      simpa [Fin.snoc_castSucc] using hmem
    obtain ⟨φ, B, hφ, hB_sub, hB_cl, hB_lim⟩ := blaschke_selection_fin slice hslice_sub
    have hlim' : HausdorffLimit (fun m ↦ F (φ m)) A := hlim.comp_strictMono hφ
    -- Every `x' ∈ Q'` lies in `⋃ j : Fin N, B j`.
    have hQ'_cov : Q' ⊆ ⋃ j : Fin N, B j := by
      intro x' hx'
      by_contra hnot
      have hcl_U : IsClosed (⋃ j : Fin N, B j) := isClosed_iUnion_of_finite hB_cl
      obtain ⟨r₁, hr₁, hball_B⟩ := Metric.isOpen_iff.mp hcl_U.isOpen_compl x' hnot
      obtain ⟨r₂, hr₂, hball_Q'⟩ := Metric.isOpen_iff.mp hQ'_open x' hx'
      let r : ℝ := min (min (r₁ / 2) (r₂ / 2)) (w / 4)
      have hr : 0 < r := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
      let lo : Fin (n + 1) → ℝ := Fin.snoc (fun i ↦ x' i - r) (-1)
      let hi : Fin (n + 1) → ℝ := Fin.snoc (fun i ↦ x' i + r) 1
      obtain ⟨M₁, hM₁⟩ := hlim' (r / 2) (by linarith)
      have hM₂_all : ∀ j : Fin N, ∃ M, ∀ m ≥ M,
          ∀ x ∈ slice j (φ m), ∃ y ∈ B j, dist x y < r / 2 :=
        fun j ↦ by
          obtain ⟨M, hM⟩ := hB_lim j (r / 2) (by linarith)
          exact ⟨M, fun m hm ↦ (hM m hm).1⟩
      choose M₂ hM₂ using hM₂_all
      let m : ℕ := max M₁ (Finset.univ.sup M₂)
      have hm₁ := hM₁ m (le_max_left _ _)
      -- Find `N + 1` points `z j ∈ F (φ m) ∩ box` with last coordinate in `(c j, d j)`.
      have hz_ex : ∀ j : Fin (N + 1), ∃ z ∈ F (φ m) ∩
          Set.pi Set.univ (fun i ↦ Icc (lo i) (hi i)),
          c j < z (Fin.last n) ∧ z (Fin.last n) < d j := by
        intro j
        let mid : ℝ := (c j + d j) / 2
        have hmidA : Fin.snoc x' mid ∈ A := by
          refine hQsub fun i _ ↦ ?_
          refine Fin.lastCases ?_ (fun k ↦ ?_) i
          · simp only [Fin.snoc_last, mem_Icc, mid]
            have := hcd_le j
            have hcdj : c j < d j := by simp only [c, d]; linarith
            constructor <;> linarith
          · simp only [Fin.snoc_castSucc, mem_Icc]
            have hk := hx' k (Set.mem_univ k)
            exact ⟨hk.1.le, hk.2.le⟩
        obtain ⟨z, hzF, hdz⟩ := hm₁.2 (Fin.snoc x' mid) hmidA
        have hz_box : z ∈ Set.pi Set.univ (fun i ↦ Icc (lo i) (hi i)) := by
          intro i _
          refine Fin.lastCases ?_ (fun k ↦ ?_) i
          · simp only [lo, hi, Fin.snoc_last, mem_Icc]
            exact (mem_closedCube.mp (hF_sub (φ m) hzF)) (Fin.last n)
          · simp only [lo, hi, Fin.snoc_castSucc, mem_Icc]
            have hdk : |z k.castSucc - x' k| < r / 2 := by
              simpa [Real.dist_eq, Fin.snoc_castSucc] using
                (dist_le_pi_dist z (Fin.snoc x' mid) k.castSucc).trans_lt hdz
            rw [abs_lt] at hdk
            constructor <;> linarith
        have hdl : |z (Fin.last n) - mid| < r / 2 := by
          simpa [Real.dist_eq, Fin.snoc_last] using
            (dist_le_pi_dist z (Fin.snoc x' mid) (Fin.last n)).trans_lt hdz
        rw [abs_lt] at hdl
        have hrw : r ≤ w / 4 := min_le_right _ _
        have hcdw : d j - c j = w := by simp only [c, d]; ring
        dsimp only [mid] at hdl
        refine ⟨z, ⟨hzF, hz_box⟩, ?_, ?_⟩ <;> linarith
      choose z hz_mem hcz hdz using hz_ex
      -- Pigeonhole using `hbox (φ m) lo hi` (`HasBoundedComponents N`).
      obtain ⟨T, hTcard, hThit⟩ := hbox (φ m) lo hi
      have hhit_z : ∀ j : Fin (N + 1), ∃ s ∈ T,
          s ∈ connectedComponentIn
            (F (φ m) ∩ Set.pi Set.univ fun i ↦ Icc (lo i) (hi i)) (z j) :=
        fun j ↦ hThit.2 (z j) (hz_mem j)
      choose f hfT hfcc using hhit_z
      have hnot_inj : ¬ Function.Injective f := by
        intro hinj
        have hle : Fintype.card (Fin (N + 1)) ≤ T.card := by
          have hsub : (Finset.univ : Finset (Fin (N + 1))).image f ⊆ T :=
            Finset.image_subset_iff.mpr fun j _ ↦ hfT j
          have := Finset.card_le_card hsub
          rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ] at this
        simp only [Fintype.card_fin] at hle
        omega
      obtain ⟨j₁, j₂, hfeq, hjne⟩ := Function.not_injective_iff.mp hnot_inj
      wlog hlt : j₁ < j₂ generalizing j₁ j₂
      · exact this j₂ j₁ hfeq.symm hjne.symm (lt_of_le_of_ne (not_lt.mp hlt) hjne.symm)
      -- `z j₁` and `z j₂` lie in the same connected component `Γ`.
      let Sbox := F (φ m) ∩ Set.pi Set.univ fun i ↦ Icc (lo i) (hi i)
      have hcc_eq : connectedComponentIn Sbox (z j₁) = connectedComponentIn Sbox (z j₂) := by
        have h1 : connectedComponentIn Sbox (z j₁) = connectedComponentIn Sbox (f j₁) :=
          connectedComponentIn_eq (hfcc j₁)
        have h2 : connectedComponentIn Sbox (z j₂) = connectedComponentIn Sbox (f j₂) :=
          connectedComponentIn_eq (hfcc j₂)
        rw [h1, hfeq, ← h2]
      have hz2_cc : z j₂ ∈ connectedComponentIn Sbox (z j₁) :=
        hcc_eq ▸ mem_connectedComponentIn (hz_mem j₂)
      -- Apply 1D IVT on the last coordinate between `z j₁ (last)` and `z j₂ (last)`.
      let p : Fin N := ⟨j₁.val, by omega⟩
      have hp_cast : p.castSucc = j₁ := Fin.ext rfl
      have htp_gt : z j₁ (Fin.last n) < t p := (hdz j₁).trans (hp_cast ▸ hdt p)
      have htp_lt : t p < z j₂ (Fin.last n) := by
        have hps : p.succ ≤ j₂ := Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hlt)
        have hc_mono : c p.succ ≤ c j₂ := by
          simp only [c]
          have : (p.succ : ℝ) ≤ (j₂ : ℝ) := Nat.cast_le.mpr hps
          nlinarith
        exact (htc p).trans (hc_mono.trans_lt (hcz j₂))
      have hproj_conn : IsPreconnected
          ((fun w : Fin (n + 1) → ℝ ↦ w (Fin.last n)) '' connectedComponentIn Sbox (z j₁)) :=
        isPreconnected_connectedComponentIn.image _ (continuous_apply (Fin.last n)).continuousOn
      have htp_mem : t p ∈
          (fun w : Fin (n + 1) → ℝ ↦ w (Fin.last n)) '' connectedComponentIn Sbox (z j₁) :=
        hproj_conn.Icc_subset
          ⟨z j₁, mem_connectedComponentIn (hz_mem j₁), rfl⟩
          ⟨z j₂, hz2_cc, rfl⟩
          ⟨htp_gt.le, htp_lt.le⟩
      obtain ⟨w₀, hw₀_cc, hw₀_last⟩ := htp_mem
      have hw₀_box : w₀ ∈ Sbox := connectedComponentIn_subset Sbox (z j₁) hw₀_cc
      have hsnoc_w₀ : Fin.snoc (Fin.init w₀) (t p) = w₀ := by
        rw [← hw₀_last, Fin.snoc_init_self]
      have hinit_slice : Fin.init w₀ ∈ slice p (φ m) := by
        change Fin.snoc (Fin.init w₀) (t p) ∈ F (φ m)
        rw [hsnoc_w₀]
        exact hw₀_box.1
      have hinit_dist : dist (Fin.init w₀) x' ≤ r := by
        rw [dist_pi_le_iff hr.le]
        intro i
        have hwi := hw₀_box.2 i.castSucc (Set.mem_univ _)
        simp only [lo, hi, Fin.snoc_castSucc, mem_Icc] at hwi
        change |w₀ i.castSucc - x' i| ≤ r
        rw [abs_le]
        exact ⟨by linarith [hwi.1], by linarith [hwi.2]⟩
      have hm₂_p : M₂ p ≤ m :=
        (Finset.le_sup (f := M₂) (Finset.mem_univ p)).trans (le_max_right _ _)
      obtain ⟨y, hyBp, hdy⟩ := hM₂ p m hm₂_p (Fin.init w₀) hinit_slice
      have hy_ball : y ∈ Metric.ball x' r₁ := by
        rw [Metric.mem_ball, dist_comm]
        have hr₁_le : r ≤ r₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
        calc dist x' y ≤ dist x' (Fin.init w₀) + dist (Fin.init w₀) y := dist_triangle _ _ _
          _ ≤ r + r / 2 := by rw [dist_comm x']; linarith
          _ < r₁ := by linarith
      exact hball_B hy_ball (Set.mem_iUnion.mpr ⟨p, hyBp⟩)
    -- Apply IH to each slice `B j` (`j : Fin N`) and contradict Baire covering of open `Q'`.
    obtain ⟨p, hp_int⟩ := exists_nonempty_interior_of_open_subset_iUnion_closed
      hQ'_open hQ'_ne hB_cl hQ'_cov
    have hp_empty : interior (B p) = ∅ := by
      refine ih (N := N) (fun m ↦ hslice_sub p (φ m)) (hB_cl p) (hB_lim p)
        (fun m ↦ ht_good p (φ m)) (fun m lo' hi' ↦ ?_)
      let e : (Fin n → ℝ) → Fin (n + 1) → ℝ := fun x ↦ Fin.snoc x (t p)
      have he_cont : Continuous e := by
        refine continuous_pi fun i ↦ Fin.lastCases ?_ (fun k ↦ ?_) i
        · simpa [e] using continuous_const
        · simpa [e] using continuous_apply k
      let lo'' : Fin (n + 1) → ℝ := Fin.snoc lo' (t p)
      let hi'' : Fin (n + 1) → ℝ := Fin.snoc hi' (t p)
      have hEq : slice p (φ m) ∩ Set.pi Set.univ (fun i ↦ Icc (lo' i) (hi' i)) =
          Fin.init '' (F (φ m) ∩ Set.pi Set.univ (fun i ↦ Icc (lo'' i) (hi'' i))) := by
        ext x
        constructor
        · rintro ⟨hxF, hxbox⟩
          refine ⟨e x, ⟨hxF, fun i _ ↦ ?_⟩, by simp [e, Fin.init_snoc]⟩
          refine Fin.lastCases ?_ (fun k ↦ ?_) i
          · simp [e, lo'', hi'']
          · simpa [e, lo'', hi''] using hxbox k (Set.mem_univ k)
        · rintro ⟨z, ⟨hzF, hzbox⟩, rfl⟩
          have hz_last : z (Fin.last n) = t p := by
            have hl := hzbox (Fin.last n) (Set.mem_univ _)
            simp only [lo'', hi'', Fin.snoc_last, mem_Icc] at hl
            exact le_antisymm hl.2 hl.1
          refine ⟨by simpa [slice, ← hz_last, Fin.snoc_init_self] using hzF, fun k _ ↦ ?_⟩
          simpa [lo'', hi'', Fin.init, Fin.snoc_castSucc] using hzbox k.castSucc (Set.mem_univ _)
      rw [hEq]
      exact (hbox (φ m) lo'' hi'').image
        (continuous_pi fun k ↦ continuous_apply k.castSucc).continuousOn
    rw [hp_empty] at hp_int
    exact Set.not_nonempty_empty hp_int

/-! ### 3. Empty-Interior / Zero-Volume Equivalence for `ℋ_n(D)` -/

/-- A compact limit `A ∈ ℋ_n(D)` has empty interior if and only if it has Lebesgue measure zero. -/
theorem IsCompactLimit.interior_eq_empty_iff_volume_eq_zero {D : OMinimalStructure} {n : ℕ}
    {A : Set (Fin n → ℝ)} (hA : IsCompactLimit D A) :
    interior A = ∅ ↔ volume A = 0 := by
  refine ⟨?_, Measure.interior_eq_empty_of_null⟩
  contrapose!
  intro hvol
  induction n with
  | zero =>
    have hAne : A.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      exact hvol (by simp [hemp])
    obtain ⟨x, hx⟩ := hAne
    have huniv : A = Set.univ := Set.eq_univ_of_forall fun y ↦ (Subsingleton.elim x y) ▸ hx
    rw [huniv, interior_univ]
    exact ⟨Fin.elim0, trivial⟩
  | succ n ih =>
    -- Uniform 1D fiber component bound on `A` along the last coordinate.
    let eSnoc : Fin (n + 1) ≃ Fin (n + 1) := Equiv.refl _
    obtain ⟨N, hN⟩ := hA.uniform_fiber_components (p := n) (q := 1)
    have hfib_N : ∀ x : Fin n → ℝ, HasBoundedComponents N {t : ℝ | Fin.snoc x t ∈ A} := fun x ↦ by
      have hEq : {t : ℝ | Fin.snoc x t ∈ A} =
          (fun y : Fin 1 → ℝ ↦ y 0) '' {y : Fin 1 → ℝ | Fin.append x y ∈ A} := by
        ext t
        constructor
        · intro ht
          refine ⟨fun _ ↦ t, ?_, rfl⟩
          have happ : Fin.append x (fun _ : Fin 1 ↦ t) = Fin.snoc x t := by
            ext i
            refine Fin.lastCases ?_ (fun k ↦ ?_) i
            · rw [Fin.snoc_last, show Fin.last n = Fin.natAdd n 0 by ext; simp, Fin.append_right]
            · rw [Fin.snoc_castSucc, show k.castSucc = Fin.castAdd 1 k by ext; simp,
                Fin.append_left]
          change Fin.append x (fun _ : Fin 1 ↦ t) ∈ A
          rwa [happ]
        · rintro ⟨y, hy, rfl⟩
          have happ : Fin.snoc x (y 0) = Fin.append x y := by
            ext i
            refine Fin.lastCases ?_ (fun k ↦ ?_) i
            · rw [Fin.snoc_last, show Fin.last n = Fin.natAdd n 0 by ext; simp, Fin.append_right]
            · rw [Fin.snoc_castSucc, show k.castSucc = Fin.castAdd 1 k by ext; simp,
                Fin.append_left]
          change Fin.snoc x (y 0) ∈ A
          rwa [happ]
      rw [hEq]
      exact (hN x).image (continuous_apply 0).continuousOn
    have hpos_fib : volume {x : Fin n → ℝ | volume {t : ℝ | Fin.snoc x t ∈ A} ≠ 0} ≠ 0 :=
      volume_pos_init_fibers_of_closed hA.isClosed hvol
    -- Countable subadditivity over rational intervals `(p, q) ∈ ℚ × ℚ` (`p < q`).
    have hcov : {x : Fin n → ℝ | volume {t : ℝ | Fin.snoc x t ∈ A} ≠ 0} ⊆
        ⋃ pq : {pq : ℚ × ℚ // pq.1 < pq.2},
          {x : Fin n → ℝ | Icc (pq.val.1 : ℝ) (pq.val.2 : ℝ) ⊆ {t : ℝ | Fin.snoc x t ∈ A}} := by
      intro x hx
      obtain ⟨p, q, hpq, hIcc⟩ :=
        exists_rat_Icc_of_volume_ne_zero_of_hasBoundedComponents (hfib_N x) hx
      exact Set.mem_iUnion.mpr ⟨⟨(p, q), hpq⟩, hIcc⟩
    have hex_pq : ∃ pq : {pq : ℚ × ℚ // pq.1 < pq.2},
        volume {x : Fin n → ℝ |
          Icc (pq.val.1 : ℝ) (pq.val.2 : ℝ) ⊆ {t : ℝ | Fin.snoc x t ∈ A}} ≠ 0 := by
      by_contra hno
      push Not at hno
      exact hpos_fib (measure_mono_null hcov (measure_iUnion_null hno))
    obtain ⟨⟨⟨p, q⟩, hpq⟩, hBvol⟩ := hex_pq
    have hpq_r : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
    have hBne : {x : Fin n → ℝ | Icc (p : ℝ) (q : ℝ) ⊆ {t : ℝ | Fin.snoc x t ∈ A}}.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      exact hBvol (by simp [hemp])
    have hN_pos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
      obtain ⟨x, hx⟩ := hBne
      have hemp := (hasBoundedComponents_zero_iff).mp (hN0 ▸ hfib_N x)
      have hp_mem : (p : ℝ) ∈ {t : ℝ | Fin.snoc x t ∈ A} := hx ⟨le_rfl, hpq_r.le⟩
      rw [hemp] at hp_mem
      exact hp_mem
    -- Take `N + 1` equidistant points `r j ∈ [p, q]`; intersect the `N + 1` slices in `ℋ_n(D)`.
    let r : Fin (N + 1) → ℝ :=
      fun j ↦ (p : ℝ) + ((j : ℝ) / (N : ℝ)) * ((q : ℝ) - (p : ℝ))
    have hr_Icc : ∀ j : Fin (N + 1), r j ∈ Icc (p : ℝ) (q : ℝ) := fun j ↦ by
      have hN_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      have hj0 : (0 : ℝ) ≤ (j : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) hN_r.le
      have hj1 : (j : ℝ) / (N : ℝ) ≤ 1 :=
        (div_le_one hN_r).mpr (Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt))
      exact ⟨by simp only [r]; nlinarith, by simp only [r]; nlinarith⟩
    have hr_strict : StrictMono r := fun j₁ j₂ hlt ↦ by
      have hN_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      have hlt_r : (j₁ : ℝ) < (j₂ : ℝ) := Nat.cast_lt.mpr hlt
      have hdiv : (j₁ : ℝ) / (N : ℝ) < (j₂ : ℝ) / (N : ℝ) :=
        div_lt_div_of_pos_right hlt_r hN_r
      simp only [r]; nlinarith
    let Sslice : Fin (N + 1) → Set (Fin n → ℝ) :=
      fun j ↦ {x : Fin n → ℝ | Fin.snoc x (r j) ∈ A}
    have hSslice_cl : ∀ j : Fin (N + 1), IsCompactLimit D (Sslice j) := fun j ↦ by
      let H : Set (Fin (n + 1) → ℝ) := closedCube (n + 1) ∩ {z | z (Fin.last n) = r j}
      have hH_def : D.IsDefinable H :=
        (isDefinable_closedCube D (n + 1)).inter
          (OMinimalStructure.IsDefinable.coord_eq_const D (Fin.last n) (r j))
      have hH_cl : IsClosed H :=
        (isClosed_closedCube (n + 1)).inter
          (isClosed_eq (continuous_apply (Fin.last n)) continuous_const)
      have hH_lim : IsCompactLimit D H :=
        IsCompactLimit.definable_closed hH_def Set.inter_subset_left hH_cl
      have hEq : Sslice j = Fin.init '' (A ∩ H) := by
        ext x
        constructor
        · intro hx
          refine ⟨Fin.snoc x (r j), ⟨hx, hA.subset_closedCube hx, by simp⟩,
            by simp [Fin.init_snoc]⟩
        · rintro ⟨z, ⟨hzA, _, hzr⟩, rfl⟩
          change Fin.snoc (Fin.init z) (r j) ∈ A
          rwa [← hzr, Fin.snoc_init_self]
      rw [hEq]
      exact (hA.inter hH_lim).proj_init
    have hY_lim : ∀ m : ℕ, (hm : m + 1 ≤ N + 1) →
        IsCompactLimit D (⋂ j : Fin (m + 1), Sslice (Fin.castLE hm j)) := by
      intro m
      induction m with
      | zero =>
        intro hm
        have hEq0 : (⋂ j : Fin 1, Sslice (Fin.castLE hm j)) = Sslice ⟨0, hm⟩ := by
          ext x; simp [Fin.forall_fin_one]
        rw [hEq0]; exact hSslice_cl ⟨0, hm⟩
      | succ m ihm =>
        intro hm
        have hEqm : (⋂ j : Fin (m + 2), Sslice (Fin.castLE hm j)) =
            (⋂ j : Fin (m + 1), Sslice (Fin.castLE (Nat.le_of_succ_le hm) j)) ∩
              Sslice ⟨m + 1, hm⟩ := by
          ext x
          simp only [mem_iInter, mem_inter_iff]
          exact ⟨fun h ↦ ⟨fun j ↦ h j.castSucc, h (Fin.last (m + 1))⟩,
            fun ⟨h1, h2⟩ j ↦ Fin.lastCases h2 h1 j⟩
        rw [hEqm]
        exact (ihm (Nat.le_of_succ_le hm)).inter (hSslice_cl ⟨m + 1, hm⟩)
    let Y : Set (Fin n → ℝ) := ⋂ j : Fin (N + 1), Sslice j
    have hY_isLim : IsCompactLimit D Y := by
      have hEq : Y = ⋂ j : Fin (N + 1), Sslice (Fin.castLE le_rfl j) := rfl
      rw [hEq]
      exact hY_lim N le_rfl
    have hBY : {x : Fin n → ℝ | Icc (p : ℝ) (q : ℝ) ⊆ {t : ℝ | Fin.snoc x t ∈ A}} ⊆ Y :=
      fun x hx ↦ Set.mem_iInter.mpr fun j ↦ hx (hr_Icc j)
    have hYvol : volume Y ≠ 0 := fun h0 ↦ hBvol (measure_mono_null hBY h0)
    obtain ⟨x₀, hx₀⟩ := ih hY_isLim hYvol
    -- Cover open `interior Y` by `N` closed sets `F i := {x | [r i, r (i + 1)] ⊆ A_x}`.
    let F : Fin N → Set (Fin n → ℝ) := fun i ↦
      {x : Fin n → ℝ | Icc (r i.castSucc) (r i.succ) ⊆ {t : ℝ | Fin.snoc x t ∈ A}}
    have hF_cl : ∀ i : Fin N, IsClosed (F i) := fun i ↦ by
      have hEq : F i = ⋂ t ∈ Icc (r i.castSucc) (r i.succ),
          (fun x : Fin n → ℝ ↦ Fin.snoc x t) ⁻¹' A := by
        ext x; simp [F, Set.subset_def]
      rw [hEq]
      refine isClosed_biInter fun t _ ↦ hA.isClosed.preimage ?_
      refine continuous_pi fun k ↦ Fin.lastCases ?_ (fun j ↦ ?_) k
      · simpa using continuous_const
      · simpa using continuous_apply j
    have hU_cov : interior Y ⊆ ⋃ i : Fin N, F i := by
      intro x hx
      have hxY : x ∈ Y := interior_subset hx
      obtain ⟨T, hTcard, hThit⟩ := hfib_N x
      have hhit : ∀ j : Fin (N + 1), ∃ s ∈ T,
          s ∈ connectedComponentIn {t : ℝ | Fin.snoc x t ∈ A} (r j) :=
        fun j ↦ hThit.2 (r j) (Set.mem_iInter.mp hxY j)
      choose f hfT hfcc using hhit
      have hnot_inj : ¬ Function.Injective f := by
        intro hinj
        have hle : Fintype.card (Fin (N + 1)) ≤ T.card := by
          have hsub : (Finset.univ : Finset (Fin (N + 1))).image f ⊆ T :=
            Finset.image_subset_iff.mpr fun j _ ↦ hfT j
          have := Finset.card_le_card hsub
          rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ] at this
        simp only [Fintype.card_fin] at hle
        omega
      obtain ⟨j₁, j₂, hfeq, hjne⟩ := Function.not_injective_iff.mp hnot_inj
      wlog hlt : j₁ < j₂ generalizing j₁ j₂
      · exact this j₂ j₁ hfeq.symm hjne.symm (lt_of_le_of_ne (not_lt.mp hlt) hjne.symm)
      let i : Fin N := ⟨j₁.val, by omega⟩
      refine Set.mem_iUnion.mpr ⟨i, fun t ht ↦ ?_⟩
      have hcc_eq : connectedComponentIn {s : ℝ | Fin.snoc x s ∈ A} (r j₁) =
          connectedComponentIn {s : ℝ | Fin.snoc x s ∈ A} (r j₂) := by
        rw [connectedComponentIn_eq (hfcc j₁), hfeq, ← connectedComponentIn_eq (hfcc j₂)]
      have hr1_mem : r j₁ ∈ {s : ℝ | Fin.snoc x s ∈ A} := Set.mem_iInter.mp hxY j₁
      have hr2_mem : r j₂ ∈ {s : ℝ | Fin.snoc x s ∈ A} := Set.mem_iInter.mp hxY j₂
      have hr2_cc : r j₂ ∈ connectedComponentIn {s : ℝ | Fin.snoc x s ∈ A} (r j₁) :=
        hcc_eq ▸ mem_connectedComponentIn hr2_mem
      have hIcc : Icc (r j₁) (r j₂) ⊆ {s : ℝ | Fin.snoc x s ∈ A} :=
        (isPreconnected_connectedComponentIn.Icc_subset
          (mem_connectedComponentIn hr1_mem) hr2_cc).trans
          (connectedComponentIn_subset _ _)
      have hi1 : r i.castSucc = r j₁ := rfl
      have hi2 : r i.succ ≤ r j₂ := hr_strict.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hlt))
      exact hIcc ⟨hi1 ▸ ht.1, ht.2.trans hi2⟩
    obtain ⟨i, ⟨x₁, hx₁⟩⟩ := exists_nonempty_interior_of_open_subset_iUnion_closed
      isOpen_interior ⟨x₀, hx₀⟩ hF_cl hU_cov
    let W : Set (Fin (n + 1) → ℝ) :=
      {z | Fin.init z ∈ interior (F i) ∧ z (Fin.last n) ∈ Ioo (r i.castSucc) (r i.succ)}
    have hW_open : IsOpen W :=
      (isOpen_interior.preimage (continuous_pi fun k ↦ continuous_apply k.castSucc)).inter
        (isOpen_Ioo.preimage (continuous_apply (Fin.last n)))
    have hW_sub : W ⊆ A := fun z ⟨hz1, hz2⟩ ↦ by
      have hmem := interior_subset hz1 ⟨hz2.1.le, hz2.2.le⟩
      simpa [Fin.snoc_init_self] using hmem
    have hri_lt : r i.castSucc < r i.succ := hr_strict Fin.castSucc_lt_succ
    refine ⟨Fin.snoc x₁ ((r i.castSucc + r i.succ) / 2), interior_maximal hW_sub hW_open ?_⟩
    exact ⟨by simpa [Fin.init_snoc] using hx₁, by simp; constructor <;> linarith⟩

/-! ### 4. Public Definability Helpers for Gradients, Pullback Forms, and Gram Determinants -/

/-- Finite sum of `D`-definable functions is `D`-definable. -/
theorem isDefinableFun_finset_sum {D : OMinimalStructure} {ι : Type*} {n : ℕ}
    {U : Set (Fin n → ℝ)} (hU : D.IsDefinable U) (s : Finset ι)
    {f : ι → (Fin n → ℝ) → ℝ} (hf : ∀ i ∈ s, D.IsDefinableFun U (f i)) :
    D.IsDefinableFun U (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using OMinimalStructure.IsDefinableFun.const hU 0
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr fun x _ ↦ by simp [Finset.sum_insert ha]

/-- Finite product of `D`-definable functions is `D`-definable. -/
theorem isDefinableFun_finset_prod {D : OMinimalStructure} {ι : Type*} {n : ℕ}
    {U : Set (Fin n → ℝ)} (hU : D.IsDefinable U) (s : Finset ι)
    {f : ι → (Fin n → ℝ) → ℝ} (hf : ∀ i ∈ s, D.IsDefinableFun U (f i)) :
    D.IsDefinableFun U (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using OMinimalStructure.IsDefinableFun.const hU 1
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (h1.mul h2).congr fun x _ ↦ by simp [Finset.prod_insert ha]

/-- The Gram determinant of `r` `D`-definable vector fields is `D`-definable. -/
theorem isDefinableFun_gramDet {D : OMinimalStructure} {n r m : ℕ} {U : Set (Fin n → ℝ)}
    (hU : D.IsDefinable U) {v : Fin r → (Fin n → ℝ) → Fin m → ℝ}
    (hv : ∀ a i, D.IsDefinableFun U (fun x ↦ v a x i)) :
    D.IsDefinableFun U (fun x ↦ gramDet (fun a ↦ v a x)) := by
  have hM : ∀ a b : Fin r, D.IsDefinableFun U (fun x ↦ gramMatrix (fun c ↦ v c x) a b) :=
    fun a b ↦ isDefinableFun_finset_sum hU Finset.univ fun i _ ↦ (hv a i).mul (hv b i)
  have hterm : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin r))),
      D.IsDefinableFun U (fun x ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ a : Fin r, gramMatrix (fun c ↦ v c x) (σ a) a) :=
    fun σ _ ↦ (OMinimalStructure.IsDefinableFun.const hU _).mul
      (isDefinableFun_finset_prod hU Finset.univ fun a _ ↦ hM (σ a) a)
  exact (isDefinableFun_finset_sum hU Finset.univ hterm).congr fun x _ ↦ by
    change _ = (gramMatrix (fun c ↦ v c x)).det
    rw [Matrix.det_apply]
    apply Finset.sum_congr rfl; intro σ _
    simp [Units.smul_def, zsmul_eq_mul]

private lemma update_append_natAdd' {p m : ℕ} (z : Fin (p + m) → ℝ) (i : Fin m) (t : ℝ) :
    Function.update z (Fin.natAdd p i) t =
      Fin.append (OMinimalStructure.splitLeft (p := p) (n := m) z)
        (Function.update (OMinimalStructure.splitRight (p := p) (n := m) z) i t) := by
  ext k
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
  · have hne : Fin.castAdd m a ≠ Fin.natAdd p i := by
      intro h; have hv := congrArg Fin.val h; simp at hv; omega
    simp only [Function.update_of_ne hne, Fin.append_left]; rfl
  · by_cases hb : b = i
    · subst hb; simp [Fin.append_right]
    · have hne : Fin.natAdd p b ≠ Fin.natAdd p i := by
        intro h; apply hb; apply Fin.ext; have hv := congrArg Fin.val h; simp at hv; omega
      simp only [Function.update_of_ne hne, Function.update_of_ne hb, Fin.append_right]; rfl

private lemma hasDerivAt_update_coord {m : ℕ} (u : Fin m → ℝ) (i : Fin m) :
    HasDerivAt (fun t : ℝ ↦ Function.update u i t) (Pi.single i (1 : ℝ)) (u i) := by
  classical
  refine hasDerivAt_pi.mpr fun j ↦ ?_
  by_cases h : j = i
  · subst h; simpa using hasDerivAt_id' (u j)
  · simp only [Function.update_of_ne h, Pi.single_eq_of_ne h]
    exact hasDerivAt_const (u i) (u j)

/-- Fiber directional partial derivative `fderiv ℝ (f(w, ·)) u (e_i)` is `D`-definable on `V`. -/
theorem isDefinableFun_fderiv_single_right {D : OMinimalStructure} {p m : ℕ}
    {V : Set (Fin (p + m) → ℝ)} {f : (Fin (p + m) → ℝ) → ℝ}
    (hVo : ∀ w : Fin p → ℝ, IsOpen {u : Fin m → ℝ | Fin.append w u ∈ V})
    (hf : D.IsDefinableFun V f)
    (hfc : ∀ w : Fin p → ℝ, ContDiffOn ℝ 1 (fun u ↦ f (Fin.append w u))
      {u : Fin m → ℝ | Fin.append w u ∈ V})
    (i : Fin m) :
    D.IsDefinableFun V (fun z ↦
      fderiv ℝ (fun u ↦ f (Fin.append (OMinimalStructure.splitLeft (p := p) (n := m) z) u))
        (OMinimalStructure.splitRight (p := p) (n := m) z) (Pi.single i 1)) := by
  have hdiff : ∀ z ∈ V, DifferentiableAt ℝ
      (fun t : ℝ ↦ f (Function.update z (Fin.natAdd p i) t)) (z (Fin.natAdd p i)) := by
    intro z hz
    let w := OMinimalStructure.splitLeft (p := p) (n := m) z
    let u := OMinimalStructure.splitRight (p := p) (n := m) z
    have huV : u ∈ {u' : Fin m → ℝ | Fin.append w u' ∈ V} := by
      simpa [w, u, OMinimalStructure.append_splitLeft_splitRight] using hz
    have hd : DifferentiableAt ℝ (fun u' ↦ f (Fin.append w u')) (Function.update u i (u i)) := by
      rw [Function.update_eq_self]
      exact ((hfc w).contDiffAt ((hVo w).mem_nhds huV)).differentiableAt one_ne_zero
    have hEq : (fun t : ℝ ↦ f (Function.update z (Fin.natAdd p i) t)) =
        (fun t : ℝ ↦ f (Fin.append w (Function.update u i t))) :=
      funext fun t ↦ congrArg f (update_append_natAdd' z i t)
    rw [hEq]
    exact (hd.hasFDerivAt.comp_hasDerivAt (u i) (hasDerivAt_update_coord u i)).differentiableAt
  refine (hf.partialDeriv_right hVo i hdiff).congr fun z hz ↦ ?_
  let w := OMinimalStructure.splitLeft (p := p) (n := m) z
  let u := OMinimalStructure.splitRight (p := p) (n := m) z
  have huV : u ∈ {u' : Fin m → ℝ | Fin.append w u' ∈ V} := by
    simpa [w, u, OMinimalStructure.append_splitLeft_splitRight] using hz
  have hd : DifferentiableAt ℝ (fun u' ↦ f (Fin.append w u')) (Function.update u i (u i)) := by
    rw [Function.update_eq_self]
    exact ((hfc w).contDiffAt ((hVo w).mem_nhds huV)).differentiableAt one_ne_zero
  have hhd := hd.hasFDerivAt.comp_hasDerivAt (u i) (hasDerivAt_update_coord u i)
  have hEq : (fun t : ℝ ↦ f (Function.update z (Fin.natAdd p i) t)) =
      (fun t : ℝ ↦ f (Fin.append w (Function.update u i t))) :=
    funext fun t ↦ congrArg f (update_append_natAdd' z i t)
  change deriv (fun t : ℝ ↦ f (Function.update z (Fin.natAdd p i) t)) (z (Fin.natAdd p i)) = _
  rw [hEq]
  have hzi : z (Fin.natAdd p i) = u i := rfl
  rw [hzi]
  simpa [Function.comp_def, Function.update_eq_self, u] using hhd.deriv

/-- Fiberwise pullback 1-form `pullbackForm (Ψ(w, ·)) a u i` is `D`-definable on `V`. -/
theorem isDefinableFun_pullbackForm {D : OMinimalStructure} {p m n : ℕ}
    {V : Set (Fin (p + m) → ℝ)} {Ψ : (Fin (p + m) → ℝ) → Fin n → ℝ}
    {U : Set (Fin n → ℝ)} {a : (Fin n → ℝ) → Fin n → ℝ}
    (hVo : ∀ w : Fin p → ℝ, IsOpen {u : Fin m → ℝ | Fin.append w u ∈ V})
    (hΨ_def : D.IsDefinableMap V Ψ)
    (hΨ_cd : ∀ w : Fin p → ℝ, ContDiffOn ℝ 2 (fun u ↦ Ψ (Fin.append w u))
      {u : Fin m → ℝ | Fin.append w u ∈ V})
    (ha_def : D.IsDefinableMap U a)
    (hmaps : ∀ z ∈ V, Ψ z ∈ U) (i : Fin m) :
    D.IsDefinableFun V (fun z ↦
      pullbackForm (fun u ↦ Ψ (Fin.append (OMinimalStructure.splitLeft (p := p) (n := m) z) u)) a
        (OMinimalStructure.splitRight (p := p) (n := m) z) i) := by
  have hcomp : ∀ l : Fin n, D.IsDefinableFun V (fun z ↦ a (Ψ z) l) :=
    fun l ↦ (ha_def.2 l).comp_map hΨ_def hmaps
  have hfd : ∀ l : Fin n, D.IsDefinableFun V (fun z ↦
      fderiv ℝ (fun u ↦ Ψ (Fin.append (OMinimalStructure.splitLeft (p := p) (n := m) z) u))
        (OMinimalStructure.splitRight (p := p) (n := m) z) (Pi.single i 1) l) := by
    intro l
    have hfl_cd : ∀ w : Fin p → ℝ, ContDiffOn ℝ 1 (fun u ↦ Ψ (Fin.append w u) l)
        {u : Fin m → ℝ | Fin.append w u ∈ V} :=
      fun w ↦ contDiffOn_pi.mp ((hΨ_cd w).of_le (by norm_num)) l
    refine (isDefinableFun_fderiv_single_right hVo (hΨ_def.2 l) hfl_cd i).congr fun z hz ↦ ?_
    let w := OMinimalStructure.splitLeft (p := p) (n := m) z
    let u := OMinimalStructure.splitRight (p := p) (n := m) z
    have huV : u ∈ {u' : Fin m → ℝ | Fin.append w u' ∈ V} := by
      simpa [w, u, OMinimalStructure.append_splitLeft_splitRight] using hz
    have hd : DifferentiableAt ℝ (fun u' ↦ Ψ (Fin.append w u')) u :=
      (((hΨ_cd w).of_le (by norm_num)).contDiffAt ((hVo w).mem_nhds huV)).differentiableAt
        one_ne_zero
    have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
      l).hasFDerivAt.comp u hd.hasFDerivAt
    have hclm := congrArg (fun L ↦ L (Pi.single i (1 : ℝ))) hproj.fderiv
    simpa [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
      using hclm
  refine (isDefinableFun_finset_sum hΨ_def.1 Finset.univ fun l _ ↦
    (hcomp l).mul (hfd l)).congr fun z _ ↦ ?_
  simp only [pullbackForm_apply, OMinimalStructure.append_splitLeft_splitRight]


end Real
