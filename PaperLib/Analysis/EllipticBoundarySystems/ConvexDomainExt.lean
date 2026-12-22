/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetRegularity
public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Bounded Open Convex Domains and Orthogonal Polyhedral Boxes as Lipschitz Domains

This module bridges model-space Lipschitz domains in `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))`
with rigid boundary-graph Lipschitz domains in `EuclideanSpace ℝ (Fin d)`, deduces bounded
Lipschitz regularity for every bounded open convex set in $\mathbb{R}^d$ ($d > 0$), and establishes
convexity, connectedness, bounded Lipschitz regularity, and strictly positive $(d - 1)$-dimensional
face surface measures for orthogonal polyhedral boxes.

## Main declarations

* `MeasureTheory.IsBoundedLipschitzDomain.of_isLipschitzDomainWith`: converts a bounded domain
  whose image under an affine isometry onto `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))`
  satisfies `Set.IsLipschitzDomainWith L` into a `MeasureTheory.IsBoundedLipschitzDomain`.
* `Convex.isBoundedLipschitzDomain`: every bounded open convex subset of
  `EuclideanSpace ℝ (Fin d)` ($d > 0$) is a `MeasureTheory.IsBoundedLipschitzDomain`.
* `Convex.convex_euclideanUpperHalfSpace`: convexity of `MeasureTheory.euclideanUpperHalfSpace d`.
* `MeasureTheory.convex_polyhedronBox`, `MeasureTheory.isConnected_polyhedronBox`,
  `MeasureTheory.isBoundedLipschitzDomain_polyhedronBox`: convexity, connectedness (under
  `∀ i, a i < b i`), and bounded Lipschitz regularity (for `0 < d`) of `TauCeti.polyhedronBox a b`.
* `MeasureTheory.euclideanSurfaceMeasure_polyhedronBox_face_pos`,
  `MeasureTheory.euclideanSurfaceMeasure_polyhedronBox_frontier_pos`: strict positivity of
  `TauCeti.PDE.euclideanSurfaceMeasure` on every coordinate face and the full frontier of a
  nondegenerate orthogonal box.
* `MeasureTheory.polyhedronBox_eq_empty_of_le`,
  `MeasureTheory.not_isConnected_polyhedronBox_of_le`,
  `MeasureTheory.euclideanSurfaceMeasure_polyhedronBox_eq_zero_of_le`,
  `MeasureTheory.not_isBoundedLipschitzDomain_univ`,
  `MeasureTheory.euclideanUpperHalfSpace_open_convex_not_isBoundedLipschitzDomain`,
  `MeasureTheory.isBoundedLipschitzDomain_unitBox3`, `MeasureTheory.isConnected_unitBox3`,
  `MeasureTheory.euclideanSurfaceMeasure_unitBox3_face_pos`: concrete non-vacuity and
  sharpness witnesses.

## References

* Benedikt Klein, Mario Ohlberger, Thomas Schuster, *Adaptive Reduced-Basis Trust-Region Methods
  for Defect Identification in Elastic Materials*, arXiv:2605.19896 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Bornology Metric Set
open scoped NNReal

/-! ### 1. Model-Space Lipschitz Domains to Rigid Boundary-Graph Charts -/

section ModelToChart

/-- A bounded set `Ω ⊆ EuclideanSpace ℝ (Fin d)` ($d > 0$) whose image under a surjective affine
isometry `e` onto the model space `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))` is a uniform
`L`-Lipschitz domain satisfies `MeasureTheory.IsBoundedLipschitzDomain Ω`. -/
theorem IsBoundedLipschitzDomain.of_isLipschitzDomainWith {d : ℕ} (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hbdd : Bornology.IsBounded Ω)
    {e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {L : ℝ≥0} (hLD : (e '' Ω).IsLipschitzDomainWith L) :
    IsBoundedLipschitzDomain Ω := by
  rw [isBoundedLipschitzDomain_iff]
  refine ⟨hbdd, ?_⟩
  rcases (Set.isLipschitzDomainWith_image_iff e).mp hLD with ⟨hopen, hAt⟩
  rcases (frontier Ω).eq_empty_or_nonempty with hfr | hfr
  · refine ⟨1, 1, hasLipschitzBoundary_iff.mpr ⟨hd, zero_lt_one, zero_lt_one, hopen, fun z hz ↦ ?_⟩⟩
    rw [hfr] at hz
    exact absurd hz (notMem_empty z)
  · have hK : IsCompact (frontier Ω) :=
      isCompact_of_isClosed_isBounded isClosed_frontier
        (hbdd.closure.subset frontier_subset_closure)
    choose ei φi ai bi heix hcharti using
      fun x : frontier Ω ↦ (Set.isLipschitzDomainAtWith_iff ..).1 (hAt x.val x.property)
    have hcov_open : ∀ x : frontier Ω,
        IsOpen (ei x ⁻¹' TauCeti.normalCylinder (ai x / 2) (bi x / 2)) :=
      fun x ↦ (TauCeti.isOpen_normalCylinder _ _).preimage (ei x).continuous
    have hcov_mem : ∀ x ∈ frontier Ω,
        x ∈ ⋃ y : frontier Ω, ei y ⁻¹' TauCeti.normalCylinder (ai y / 2) (bi y / 2) := by
      intro x hx
      refine mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
      simp only [mem_preimage, heix ⟨x, hx⟩]
      exact TauCeti.zero_mem_normalCylinder
        (half_pos (hcharti ⟨x, hx⟩).toIsLipschitzChart.height_pos)
        (half_pos (hcharti ⟨x, hx⟩).toIsLipschitzChart.radius_pos)
    obtain ⟨t, ht_cov⟩ := hK.elim_finite_subcover
      (fun y : frontier Ω ↦ ei y ⁻¹' TauCeti.normalCylinder (ai y / 2) (bi y / 2))
      hcov_open hcov_mem
    have ht_ne : t.Nonempty := by
      obtain ⟨z₀, hz₀⟩ := hfr
      obtain ⟨y, hy_t, -⟩ := mem_iUnion₂.mp (ht_cov hz₀)
      exact ⟨y, hy_t⟩
    set a_min : ℝ := t.inf' ht_ne (fun y ↦ ai y / 2)
    set b_min : ℝ := t.inf' ht_ne (fun y ↦ bi y / 2)
    have ha_min_pos : 0 < a_min := (Finset.lt_inf'_iff ht_ne).mpr fun y _ ↦
      half_pos (hcharti y).toIsLipschitzChart.height_pos
    have hb_min_pos : 0 < b_min := (Finset.lt_inf'_iff ht_ne).mpr fun y _ ↦
      half_pos (hcharti y).toIsLipschitzChart.radius_pos
    set M : ℝ := max 1 (L : ℝ)
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 (L : ℝ))
    have hLM : (L : ℝ) ≤ M := le_max_right 1 (L : ℝ)
    set r₀ : ℝ := min b_min (a_min / (2 * M + 2))
    have hr₀_pos : 0 < r₀ := lt_min hb_min_pos (div_pos ha_min_pos (by positivity))
    refine ⟨r₀, M, hasLipschitzBoundary_iff.mpr ⟨hd, hr₀_pos, hM_pos, hopen, fun z hz ↦ ?_⟩⟩
    obtain ⟨y, hy_t, hzy⟩ := mem_iUnion₂.mp (ht_cov hz)
    have hzy_cyl : ei y z ∈ TauCeti.normalCylinder (ai y / 2) (bi y / 2) := hzy
    rw [TauCeti.mem_normalCylinder] at hzy_cyl
    have hpfst : |(ei y z).fst| < ai y / 2 := abs_lt.mpr ⟨hzy_cyl.1, hzy_cyl.2.1⟩
    have hpsnd : ‖(ei y z).snd‖ < bi y / 2 := hzy_cyl.2.2
    have hr₀_b : r₀ ≤ bi y / 2 := (min_le_left _ _).trans (Finset.inf'_le _ hy_t)
    have hr₀_a : (2 * M + 2) * r₀ ≤ ai y / 2 := by
      have hr₀_le : r₀ ≤ a_min / (2 * M + 2) := min_le_right _ _
      have hmul : (2 * M + 2) * r₀ ≤ a_min := by
        calc (2 * M + 2) * r₀ ≤ (2 * M + 2) * (a_min / (2 * M + 2)) := by gcongr
          _ = a_min := mul_div_cancel₀ _ (by positivity)
      exact hmul.trans (Finset.inf'_le _ hy_t)
    have hh'_pos : 0 < (2 * M + 2) * r₀ := by positivity
    have hcz := (hcharti y).toIsLipschitzChart.trans_constVAdd (ei y z) hh'_pos hr₀_pos
      (by linarith) (by linarith)
    set ez : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) :=
      (ei y).trans (AffineIsometryEquiv.constVAdd ℝ _ (-(ei y z)))
    set ψz : EuclideanSpace ℝ (Fin (d - 1)) → ℝ :=
      fun u ↦ φi y (u + (ei y z).snd) - (ei y z).fst
    have hez_z : ez z = 0 := by simp [ez]
    have hψz_zero : ψz 0 = 0 := by
      have hcz0 : ez z ∈ TauCeti.normalCylinder ((2 * M + 2) * r₀) r₀ := by
        rw [hez_z]
        exact TauCeti.zero_mem_normalCylinder hh'_pos hr₀_pos
      have hfst := hcz.fst_apply_eq_of_mem_frontier hz hcz0
      change (ez z).fst = ψz (ez z).snd at hfst
      simpa [hez_z] using hfst.symm
    have hψz_lip : ∀ a b : EuclideanSpace ℝ (Fin (d - 1)), |ψz a - ψz b| ≤ M * ‖a - b‖ := by
      intro a b
      have hdist : |ψz a - ψz b| ≤ (L : ℝ) * ‖a - b‖ := by
        simpa [Real.dist_eq, dist_eq_norm] using hcz.lipschitzWith.dist_le_mul a b
      exact hdist.trans (mul_le_mul_of_nonneg_right hLM (norm_nonneg _))
    let split := TauCeti.PDE.euclideanSplitEquiv hd
    let C : BoundaryGraphChart d :=
      { center := z
        rotation := ez.linearIsometryEquiv.trans split.symm
        profile := ψz }
    have hsplit_toCoord : ∀ x : EuclideanSpace ℝ (Fin d), split (C.toCoord x) = ez x := by
      intro x
      rw [BoundaryGraphChart.toCoord_apply]
      simp only [C, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
      rw [← vsub_eq_sub, ez.map_vsub, vsub_eq_sub, hez_z, sub_zero]
    have hcyl_iff : ∀ w : EuclideanSpace ℝ (Fin d),
        w ∈ boundaryCylinder d r₀ M ↔
          split w ∈ TauCeti.normalCylinder ((2 * M + 2) * r₀) r₀ := by
      intro w
      rw [mem_boundaryCylinder, TauCeti.mem_normalCylinder,
        TauCeti.PDE.fst_euclideanSplitEquiv, TauCeti.PDE.snd_euclideanSplitEquiv, abs_lt]
      tauto
    have himg_iff : ∀ (S : Set (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
        w ∈ C.toCoord '' S ↔ split w ∈ ez '' S := by
      intro S w
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, (hsplit_toCoord x).symm⟩
      · rintro ⟨x, hx, hxw⟩
        exact ⟨x, hx, split.injective ((hsplit_toCoord x).trans hxw)⟩
    refine ⟨C, rfl, hψz_zero, hψz_lip, ?_⟩
    rw [BoundaryGraphChart.matchesCylinder_iff]
    constructor
    · ext w
      simp only [mem_inter_iff, mem_ofPred_eq, himg_iff, hcyl_iff]
      have hsub := hcz.image_inter_normalCylinder
      have heqw : split w ∈ ez '' Ω ∩ TauCeti.normalCylinder ((2 * M + 2) * r₀) r₀ ↔
          split w ∈ {u | ψz u.snd < u.fst} ∩ TauCeti.normalCylinder ((2 * M + 2) * r₀) r₀ := by
        rw [hsub]
      dsimp only [split] at heqw ⊢
      simp only [mem_inter_iff, mem_ofPred_eq, TauCeti.PDE.fst_euclideanSplitEquiv,
        TauCeti.PDE.snd_euclideanSplitEquiv] at heqw
      rw [heqw]
      dsimp only [C]
      tauto
    · ext w
      simp only [mem_inter_iff, mem_ofPred_eq, himg_iff, hcyl_iff]
      have hsub := hcz.image_frontier_inter_normalCylinder
      have heqw :
          split w ∈ ez '' frontier Ω ∩ TauCeti.normalCylinder ((2 * M + 2) * r₀) r₀ ↔
            split w ∈ {u | u.fst = ψz u.snd} ∩
              TauCeti.normalCylinder ((2 * M + 2) * r₀) r₀ := by
        rw [hsub]
      dsimp only [split] at heqw ⊢
      simp only [mem_inter_iff, mem_ofPred_eq, TauCeti.PDE.fst_euclideanSplitEquiv,
        TauCeti.PDE.snd_euclideanSplitEquiv] at heqw
      rw [heqw]
      dsimp only [C]
      tauto

end ModelToChart

end MeasureTheory

namespace Convex

open Bornology Metric Set

/-! ### 2. Bounded Open Convex Domains and Half-Space Convexity -/

/-- Every bounded open convex subset `Ω ⊆ EuclideanSpace ℝ (Fin d)` ($d > 0$) is a
`MeasureTheory.IsBoundedLipschitzDomain`. -/
private theorem isBoundedLipschitzDomain {d : ℕ} (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hconv : Convex ℝ Ω) (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) :
    MeasureTheory.IsBoundedLipschitzDomain Ω := by
  let e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) :=
    (TauCeti.PDE.euclideanSplitEquiv hd).toAffineIsometryEquiv
  obtain ⟨_, hLD⟩ := hconv.exists_isLipschitzDomainWith_image_of_isBounded hopen hbdd e
  exact MeasureTheory.IsBoundedLipschitzDomain.of_isLipschitzDomainWith hd hbdd hLD

/-- The open upper half-space `MeasureTheory.euclideanUpperHalfSpace d` is convex for every
dimension `d`. -/
theorem convex_euclideanUpperHalfSpace (d : ℕ) :
    Convex ℝ (MeasureTheory.euclideanUpperHalfSpace d) := by
  intro x hx y hy c d₀ hc hd₀ hcd
  rw [MeasureTheory.mem_euclideanUpperHalfSpace] at hx hy ⊢
  by_cases hd : 0 < d
  · rw [MeasureTheory.verticalCoord_apply_of_pos hd] at hx hy ⊢
    change 0 < c * x ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ +
      d₀ * y ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
    rcases eq_or_lt_of_le hc with rfl | hcpos
    · rw [zero_add] at hcd
      rw [hcd, zero_mul, zero_add, one_mul]
      exact hy
    · nlinarith
  · simp [MeasureTheory.verticalCoord_def, hd] at hx

end Convex

namespace MeasureTheory

open Bornology Metric Set

/-! ### 3. Orthogonal Polyhedral Boxes: Geometry, Connectedness, and Face Measures -/

section PolyhedronBoxGeometry

/-- Every orthogonal polyhedral box `TauCeti.polyhedronBox a b` is convex. -/
theorem convex_polyhedronBox {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    Convex ℝ (TauCeti.polyhedronBox a b : Set (EuclideanSpace ℝ ι)) := by
  rw [TauCeti.coe_polyhedronBox]
  intro x hx y hy c d hc hd hcd m
  have hxm := hx m
  have hym := hy m
  change a m < c * x m + d * y m ∧ c * x m + d * y m < b m
  have hcm : c * a m ≤ c * x m := mul_le_mul_of_nonneg_left hxm.1.le hc
  have hdm : d * a m ≤ d * y m := mul_le_mul_of_nonneg_left hym.1.le hd
  have hcm' : c * x m ≤ c * b m := mul_le_mul_of_nonneg_left hxm.2.le hc
  have hdm' : d * y m ≤ d * b m := mul_le_mul_of_nonneg_left hym.2.le hd
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · rw [zero_add] at hcd
    rw [hcd, zero_mul, zero_add, one_mul]
    exact hym
  · constructor
    · calc a m = (c + d) * a m := by rw [hcd, one_mul]
        _ = c * a m + d * a m := add_mul c d (a m)
        _ < c * x m + d * y m := add_lt_add_of_lt_of_le
            (mul_lt_mul_of_pos_left hxm.1 hcpos) hdm
    · calc c * x m + d * y m < c * b m + d * b m := add_lt_add_of_lt_of_le
            (mul_lt_mul_of_pos_left hxm.2 hcpos) hdm'
        _ = (c + d) * b m := (add_mul c d (b m)).symm
        _ = b m := by rw [hcd, one_mul]

/-- When `a i < b i` for all coordinates `i`, `TauCeti.polyhedronBox a b` is connected. -/
theorem isConnected_polyhedronBox {ι : Type*} [Fintype ι] {a b : ι → ℝ}
    (hab : ∀ i, a i < b i) :
    IsConnected (TauCeti.polyhedronBox a b : Set (EuclideanSpace ℝ ι)) :=
  (convex_polyhedronBox a b).isConnected (TauCeti.nonempty_polyhedronBox hab)

/-- Every orthogonal polyhedral box `TauCeti.polyhedronBox a b` in `EuclideanSpace ℝ (Fin d)`
($d > 0$) is a `MeasureTheory.IsBoundedLipschitzDomain`. -/
theorem isBoundedLipschitzDomain_polyhedronBox {d : ℕ} (hd : 0 < d) (a b : Fin d → ℝ) :
    IsBoundedLipschitzDomain (TauCeti.polyhedronBox a b : Set (EuclideanSpace ℝ (Fin d))) :=
  (convex_polyhedronBox a b).isBoundedLipschitzDomain hd
    (TauCeti.polyhedronBox a b).isOpen (TauCeti.isBounded_polyhedronBox a b)

/-- If `b i ≤ a i` for some coordinate `i`, then `TauCeti.polyhedronBox a b` is empty. -/
theorem polyhedronBox_eq_empty_of_le {ι : Type*} [Fintype ι] {a b : ι → ℝ}
    (h : ∃ i, b i ≤ a i) :
    (TauCeti.polyhedronBox a b : Set (EuclideanSpace ℝ ι)) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  obtain ⟨i, hi⟩ := h
  intro x hx
  have hxi := (TauCeti.mem_polyhedronBox_iff.mp hx) i
  linarith

/-- If `b i ≤ a i` for some coordinate `i`, then `TauCeti.polyhedronBox a b` is not connected. -/
theorem not_isConnected_polyhedronBox_of_le {ι : Type*} [Fintype ι] {a b : ι → ℝ}
    (h : ∃ i, b i ≤ a i) :
    ¬ IsConnected (TauCeti.polyhedronBox a b : Set (EuclideanSpace ℝ ι)) := by
  intro hc
  rw [polyhedronBox_eq_empty_of_le h] at hc
  exact hc.nonempty.ne_empty rfl

/-- If `b i ≤ a i` for some coordinate `i`, then `TauCeti.PDE.euclideanSurfaceMeasure` of
`TauCeti.polyhedronBox a b` vanishes on every set. -/
theorem euclideanSurfaceMeasure_polyhedronBox_eq_zero_of_le {d : ℕ} {a b : Fin d → ℝ}
    (h : ∃ i, b i ≤ a i) (s : Set (EuclideanSpace ℝ (Fin d))) :
    TauCeti.PDE.euclideanSurfaceMeasure
      (TauCeti.polyhedronBox a b : Set (EuclideanSpace ℝ (Fin d))) s = 0 := by
  rw [TauCeti.PDE.euclideanSurfaceMeasure_def, polyhedronBox_eq_empty_of_le h, frontier_empty,
    Measure.restrict_empty, FunLike.coe_zero, Pi.zero_apply]

/-- For a nondegenerate orthogonal box `TauCeti.polyhedronBox a b` in `EuclideanSpace ℝ (Fin d)`
($d > 0$, `∀ i, a i < b i`), every boundary face `{x ∈ frontier (polyhedronBox a b) | x k = v}`
with `v = a k ∨ v = b k` has strictly positive $(d - 1)$-dimensional Euclidean surface measure. -/
theorem euclideanSurfaceMeasure_polyhedronBox_face_pos {d : ℕ} (hd : 0 < d)
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) (k : Fin d) {v : ℝ} (hv : v = a k ∨ v = b k) :
    0 < TauCeti.PDE.euclideanSurfaceMeasure
      (TauCeti.polyhedronBox a b : Set (EuclideanSpace ℝ (Fin d)))
      {x ∈ frontier (TauCeti.polyhedronBox a b : Set (EuclideanSpace ℝ (Fin d))) | x k = v} := by
  rcases Nat.exists_eq_succ_of_ne_zero hd.ne' with ⟨m, rfl⟩
  let a' : Fin m → ℝ := fun j ↦ a (k.succAbove j)
  let b' : Fin m → ℝ := fun j ↦ b (k.succAbove j)
  let S' : Set (EuclideanSpace ℝ (Fin m)) :=
    (TauCeti.polyhedronBox a' b' : Set (EuclideanSpace ℝ (Fin m)))
  let ins : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun y ↦ WithLp.toLp 2 (k.insertNth v y)
  have hins_iso : Isometry ins := by
    refine Isometry.of_dist_eq fun y₁ y₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succAbove _ k]
    have hk_zero : ‖(ins y₁ - ins y₂) k‖ ^ 2 = 0 := by
      simp [ins, PiLp.sub_apply, Fin.insertNth_apply_same]
    have hsucc : ∑ j : Fin m, ‖(ins y₁ - ins y₂) (k.succAbove j)‖ ^ 2 =
        ∑ j : Fin m, ‖y₁ j - y₂ j‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [ins, PiLp.sub_apply, Fin.insertNth_apply_succAbove]
    rw [hk_zero, zero_add, hsucc]
    rfl
  let F : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    {x ∈ frontier (TauCeti.polyhedronBox a b : Set (EuclideanSpace ℝ (Fin (m + 1)))) | x k = v}
  have himg_sub : ins '' S' ⊆ F := by
    rintro _ ⟨y, hy, rfl⟩
    have hy_coord : ∀ j : Fin m, a (k.succAbove j) < y j ∧ y j < b (k.succAbove j) :=
      TauCeti.mem_polyhedronBox_iff.mp hy
    have hxk : ins y k = v := by simp [ins, Fin.insertNth_apply_same]
    refine ⟨?_, hxk⟩
    rw [(TauCeti.polyhedronBox a b).isOpen.frontier_eq]
    refine ⟨?_, fun hmem ↦ ?_⟩
    · rw [Metric.mem_closure_iff]
      intro ε hε
      set δ : ℝ := min (ε / 2) ((b k - a k) / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr (hab k)))
      have hδ_half : δ ≤ (b k - a k) / 2 := min_le_right _ _
      have hδ_eps : δ ≤ ε / 2 := min_le_left _ _
      let t : ℝ := if v = a k then a k + δ else b k - δ
      have ht_bounds : a k < t ∧ t < b k := by
        rcases hv with rfl | rfl
        · simp only [t, ↓reduceIte]
          exact ⟨by linarith, by linarith⟩
        · have hne : b k ≠ a k := (hab k).ne'
          simp only [t, hne, ↓reduceIte]
          exact ⟨by linarith, by linarith⟩
      have htv : |v - t| = δ := by
        rcases hv with rfl | rfl
        · simp [t, abs_of_pos hδ_pos]
        · have hne : b k ≠ a k := (hab k).ne'
          simp [t, hne, abs_of_pos hδ_pos]
      let z : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (k.insertNth t y)
      refine ⟨z, ?_, ?_⟩
      · rw [SetLike.mem_coe, TauCeti.mem_polyhedronBox_iff]
        intro i
        by_cases hik : i = k
        · subst hik
          simpa [z, Fin.insertNth_apply_same] using ht_bounds
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
          simpa [z, Fin.insertNth_apply_succAbove] using hy_coord j
      · have hsq : ‖ins y - z‖ ^ 2 = δ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succAbove _ k]
          have hk_sub : ‖(ins y - z) k‖ ^ 2 = δ ^ 2 := by
            rw [PiLp.sub_apply]
            simp [ins, z, Fin.insertNth_apply_same, Real.norm_eq_abs, htv]
          have hsucc_sub : ∑ j : Fin m, ‖(ins y - z) (k.succAbove j)‖ ^ 2 = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by
              simp [ins, z, PiLp.sub_apply, Fin.insertNth_apply_succAbove]
          rw [hk_sub, hsucc_sub, add_zero]
        have hnorm : ‖ins y - z‖ = δ := by
          nlinarith [norm_nonneg (ins y - z), hδ_pos.le]
        rw [dist_eq_norm, hnorm]
        linarith
    · have hk_mem := (TauCeti.mem_polyhedronBox_iff.mp (SetLike.mem_coe.mp hmem)) k
      rw [hxk] at hk_mem
      rcases hv with rfl | rfl <;> linarith
  have hS'_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin m))) S' :=
    (TauCeti.polyhedronBox a' b').isOpen.measure_pos volume
      (TauCeti.nonempty_polyhedronBox fun j ↦ hab (k.succAbove j))
  have hμS'_pos : 0 < μHE[m] S' := by
    rwa [EuclideanSpace.euclideanHausdorffMeasure_eq_volume m]
  have himg_pos : 0 < μHE[m] (ins '' S') := by
    rwa [hins_iso.euclideanHausdorffMeasure_image S']
  have hF_meas : MeasurableSet F :=
    isClosed_frontier.measurableSet.inter
      ((isClosed_eq (PiLp.continuous_apply 2 _ k) continuous_const).measurableSet)
  rw [TauCeti.PDE.euclideanSurfaceMeasure_apply _ hF_meas, Nat.succ_sub_one]
  have hF_inter : F ∩ frontier (TauCeti.polyhedronBox a b : Set (EuclideanSpace ℝ (Fin (m + 1)))) =
      F := inter_eq_left.mpr fun _ hx ↦ hx.1
  rw [hF_inter]
  exact himg_pos.trans_le (measure_mono himg_sub)

/-- For a nondegenerate orthogonal box `TauCeti.polyhedronBox a b` in `EuclideanSpace ℝ (Fin d)`
($d > 0$, `∀ i, a i < b i`), the full $(d - 1)$-dimensional Euclidean frontier surface measure is
strictly positive. -/
theorem euclideanSurfaceMeasure_polyhedronBox_frontier_pos {d : ℕ} (hd : 0 < d)
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    0 < TauCeti.PDE.euclideanSurfaceMeasure
      (TauCeti.polyhedronBox a b : Set (EuclideanSpace ℝ (Fin d)))
      (frontier (TauCeti.polyhedronBox a b : Set (EuclideanSpace ℝ (Fin d)))) :=
  TauCeti.PDE.euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain
    (isBoundedLipschitzDomain_polyhedronBox hd a b) (TauCeti.nonempty_polyhedronBox hab)

end PolyhedronBoxGeometry

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive 3D non-vacuity witness: the open unit cube `(0, 1)³` in `EuclideanSpace ℝ (Fin 3)` is
a `MeasureTheory.IsBoundedLipschitzDomain`. -/
theorem isBoundedLipschitzDomain_unitBox3 :
    IsBoundedLipschitzDomain
      (TauCeti.polyhedronBox (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ : Fin 3 ↦ (1 : ℝ)) :
        Set (EuclideanSpace ℝ (Fin 3))) :=
  isBoundedLipschitzDomain_polyhedronBox (by omega) _ _

/-- Positive 3D non-vacuity witness: the open unit cube `(0, 1)³` in `EuclideanSpace ℝ (Fin 3)` is
connected. -/
theorem isConnected_unitBox3 :
    IsConnected
      (TauCeti.polyhedronBox (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ : Fin 3 ↦ (1 : ℝ)) :
        Set (EuclideanSpace ℝ (Fin 3))) :=
  isConnected_polyhedronBox fun _ ↦ zero_lt_one

/-- Positive 3D boundary witness: every coordinate face `{x ∈ ∂((0, 1)³) | x k = v}`
(`k : Fin 3`, `v = 0` or `v = 1`) of the 3D unit cube has strictly positive surface measure. -/
theorem euclideanSurfaceMeasure_unitBox3_face_pos (k : Fin 3) {v : ℝ} (hv : v = 0 ∨ v = 1) :
    0 < TauCeti.PDE.euclideanSurfaceMeasure
      (TauCeti.polyhedronBox (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ : Fin 3 ↦ (1 : ℝ)) :
        Set (EuclideanSpace ℝ (Fin 3)))
      {x ∈ frontier (TauCeti.polyhedronBox (fun _ : Fin 3 ↦ (0 : ℝ))
        (fun _ : Fin 3 ↦ (1 : ℝ)) : Set (EuclideanSpace ℝ (Fin 3))) | x k = v} :=
  euclideanSurfaceMeasure_polyhedronBox_face_pos (by omega) (fun _ ↦ zero_lt_one) k hv

/-- Negative witness: the whole ambient space `Set.univ ⊆ EuclideanSpace ℝ (Fin d)` is never a
`MeasureTheory.IsBoundedLipschitzDomain`. -/
theorem not_isBoundedLipschitzDomain_univ (d : ℕ) :
    ¬ IsBoundedLipschitzDomain (Set.univ : Set (EuclideanSpace ℝ (Fin d))) := by
  intro h
  rcases isBoundedLipschitzDomain_iff.mp h with ⟨hbdd, _, _, hL⟩
  rcases hasLipschitzBoundary_iff.mp hL with ⟨hd, _⟩
  exact not_isBounded_euclideanUpperHalfSpace hd (hbdd.subset (subset_univ _))

/-- Negative sharpness witness: for `0 < d`, the open upper half-space
`euclideanUpperHalfSpace d` is open, convex, and unbounded, hence not a
`MeasureTheory.IsBoundedLipschitzDomain`. -/
theorem euclideanUpperHalfSpace_open_convex_not_isBoundedLipschitzDomain {d : ℕ} (hd : 0 < d) :
    IsOpen (euclideanUpperHalfSpace d) ∧
      Convex ℝ (euclideanUpperHalfSpace d) ∧
      ¬ Bornology.IsBounded (euclideanUpperHalfSpace d) ∧
      ¬ IsBoundedLipschitzDomain (euclideanUpperHalfSpace d) :=
  ⟨isOpen_euclideanUpperHalfSpace d, Convex.convex_euclideanUpperHalfSpace d,
    not_isBounded_euclideanUpperHalfSpace hd,
    not_isBoundedLipschitzDomain_euclideanUpperHalfSpace d⟩

end Witnesses

end MeasureTheory

end
