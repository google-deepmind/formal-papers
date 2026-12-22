/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace
public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Basic

import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
import PaperLib.Analysis.EllipticBoundarySystems.BogovskiiStokes

/-!
# Convex Domains, Orthogonal Boxes, and Mixed-Outflow Stokes Inf--Sup Stability

This module establishes the two-way equivalence between uniform Euclidean boundary graph charts
(`MeasureTheory.IsBoundedLipschitzDomain`) and split-coordinate `TauCeti` Lipschitz domains
(`Set.IsLipschitzDomainWith`), deduces automatic bounded Lipschitz regularity of arbitrary bounded
open convex sets and orthogonal Cartesian boxes in `ℝ^d` (`0 < d`), and proves standard Lean axioms
Babuška--Brezzi divergence--pressure inf--sup stability on the full unconstrained space `L²(Ω)`
under a nonzero net outflow flux condition (contrasted with pure-Dirichlet clamping sharpness).

## Main declarations

* Split-coordinate Lipschitz equivalence:
  `TauCeti.PDE.isBoundedLipschitzDomain_of_isLipschitzDomainWith_image`,
  `TauCeti.PDE.isBoundedLipschitzDomain_iff_exists_isLipschitzDomainWith_image`.
* Convex domains & orthogonal open boxes:
  `TauCeti.PDE.isBoundedLipschitzDomain_of_convex`, `TauCeti.PDE.euclideanOpenBox`,
  `TauCeti.PDE.euclideanOpenBox_def`, `TauCeti.PDE.mem_euclideanOpenBox`,
  `TauCeti.PDE.isOpen_euclideanOpenBox`, `TauCeti.PDE.euclideanOpenBoxOpens`,
  `TauCeti.PDE.euclideanOpenBoxOpens_def`, `TauCeti.PDE.coe_euclideanOpenBoxOpens`,
  `TauCeti.PDE.convex_euclideanOpenBox`, `TauCeti.PDE.isBounded_euclideanOpenBox`,
  `TauCeti.PDE.nonempty_euclideanOpenBox`, `TauCeti.PDE.isConnected_euclideanOpenBox`,
  `TauCeti.PDE.isBoundedLipschitzDomain_euclideanOpenBox`,
  `TauCeti.PDE.isBoundedLipschitzDomain_coe_euclideanOpenBoxOpens`,
  `TauCeti.PDE.closure_euclideanOpenBox_eq`, `TauCeti.PDE.volume_real_euclideanOpenBox`,
  `TauCeti.PDE.volume_euclideanOpenBox`,
  `TauCeti.PDE.not_isBoundedLipschitzDomain_of_not_isBounded`,
  `TauCeti.PDE.convex_euclideanUpperHalfSpace`,
  `TauCeti.PDE.convex_isOpen_not_isBoundedLipschitzDomain_euclideanUpperHalfSpace`.
* Mixed-outflow full-`L²` divergence inf--sup stability & pure-Dirichlet sharpness:
  `TauCeti.PDE.mixedStokesPressureBilin`, `TauCeti.PDE.mixedStokesPressureBilin_def`,
  `TauCeti.PDE.mixedStokesPressureBilin_apply`, `TauCeti.PDE.satisfiesInfSupWith_mixedOutflow`,
  `TauCeti.PDE.satisfiesInfSupWith_mixedOutflow_euclideanOpenBox`,
  `TauCeti.PDE.not_satisfiesInfSupWith_mixedStokesPressureBilin_pureDirichlet`.

## References

* Leon Baeck, Sebastian Blauth, Christian Leithäuser, René Pinnau, Kevin Sturm, *Topology
  Optimization for Uniform Flow Distribution in Electrolysis Cells*, arXiv:2308.01826 (2023)
  (source licensed under CC BY 4.0).
-/

public section
noncomputable section

namespace TauCeti.PDE

open Bornology Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Section 1: Two-Way Split-Coordinate Lipschitz Domain Equivalence -/

section SplitEquivalence

variable {d : ℕ}

/-- Any bounded subset `Ω ⊆ ℝ^d` (`0 < d`) whose image under `euclideanSplitEquiv hd` satisfies
`Set.IsLipschitzDomainWith L` is a bounded Lipschitz domain with uniform boundary graph charts. -/
theorem isBoundedLipschitzDomain_of_isLipschitzDomainWith_image (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {L : ℝ≥0} (hbdd : Bornology.IsBounded Ω)
    (hLD : (euclideanSplitEquiv hd '' Ω).IsLipschitzDomainWith L) :
    IsBoundedLipschitzDomain Ω := by
  let g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) :=
    (euclideanSplitEquiv hd).toAffineIsometryEquiv
  have hLD' : (g '' Ω).IsLipschitzDomainWith L := hLD
  obtain ⟨hopen, hat⟩ := (Set.isLipschitzDomainWith_image_iff g).mp hLD'
  let M : ℝ := (L : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  have hLM : (L : ℝ) ≤ M := by dsimp only [M]; linarith
  rw [isBoundedLipschitzDomain_iff]
  refine ⟨hbdd, ?_⟩
  by_cases hfr : (frontier Ω).Nonempty
  · choose e φ a b hep hchart using fun p : frontier Ω ↦
      (Set.isLipschitzDomainAtWith_iff Ω L p.val).mp (hat p.val p.property)
    have ha_pos : ∀ p : frontier Ω, 0 < a p := fun p ↦ (hchart p).toIsLipschitzChart.height_pos
    have hb_pos : ∀ p : frontier Ω, 0 < b p := fun p ↦ (hchart p).toIsLipschitzChart.radius_pos
    let U : frontier Ω → Set (EuclideanSpace ℝ (Fin d)) :=
      fun p ↦ e p ⁻¹' TauCeti.normalCylinder (a p / 2) (b p / 2)
    have hU_open : ∀ p : frontier Ω, IsOpen (U p) := fun p ↦
      (TauCeti.isOpen_normalCylinder (a p / 2) (b p / 2)).preimage (e p).continuous
    have hK : IsCompact (frontier Ω) := isCompact_of_isClosed_isBounded isClosed_frontier
      (hbdd.closure.subset frontier_subset_closure)
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU_open fun z hz ↦
      mem_iUnion.mpr ⟨⟨z, hz⟩, by
        change e ⟨z, hz⟩ z ∈ TauCeti.normalCylinder (a ⟨z, hz⟩ / 2) (b ⟨z, hz⟩ / 2)
        rw [hep ⟨z, hz⟩]
        exact TauCeti.zero_mem_normalCylinder (half_pos (ha_pos _)) (half_pos (hb_pos _))⟩
    have ht_ne : t.Nonempty := by
      obtain ⟨z₀, hz₀⟩ := hfr
      obtain ⟨p₀, hp₀, _⟩ := mem_iUnion₂.mp (ht hz₀)
      exact ⟨p₀, hp₀⟩
    let rp : frontier Ω → ℝ := fun p ↦ min (b p / 2) (a p / (2 * (2 * M + 2)))
    have hrp_pos : ∀ p : frontier Ω, 0 < rp p := fun p ↦
      lt_min (half_pos (hb_pos p)) (div_pos (ha_pos p) (by positivity))
    let r₀ : ℝ := t.inf' ht_ne rp
    have hr₀_pos : 0 < r₀ := (Finset.lt_inf'_iff ht_ne).mpr fun p _ ↦ hrp_pos p
    refine ⟨r₀, M, hasLipschitzBoundary_iff.mpr ⟨hd, hr₀_pos, hM_pos, hopen, fun z hz ↦ ?_⟩⟩
    obtain ⟨p, hpt, hzU⟩ := mem_iUnion₂.mp (ht hz)
    have hr₀_le : r₀ ≤ rp p := Finset.inf'_le rp hpt
    have hr₀_b : r₀ ≤ b p / 2 := hr₀_le.trans (min_le_left _ _)
    have hr₀_a : (2 * M + 2) * r₀ ≤ a p / 2 := by
      have h1 : r₀ ≤ a p / (2 * (2 * M + 2)) := hr₀_le.trans (min_le_right _ _)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * M + 2)
      have hne : (2 * M + 2 : ℝ) ≠ 0 := by positivity
      calc (2 * M + 2) * r₀
          ≤ (2 * M + 2) * (a p / (2 * (2 * M + 2))) := h2
        _ = a p / 2 := by field_simp
    let w₀ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) := e p z
    have hw₀_half : w₀ ∈ TauCeti.normalCylinder (a p / 2) (b p / 2) := hzU
    have hw₀_full : w₀ ∈ TauCeti.normalCylinder (a p) (b p) :=
      TauCeti.normalCylinder_mono (half_le_self (ha_pos p).le) (half_le_self (hb_pos p).le)
        hw₀_half
    rw [TauCeti.mem_normalCylinder] at hw₀_half
    have hw₀_eq : w₀.fst = φ p w₀.snd :=
      (hchart p).toIsLipschitzChart.fst_apply_eq_of_mem_frontier hz hw₀_full
    let C : BoundaryGraphChart d :=
      { center := z
        rotation := (e p).linearIsometryEquiv.trans (euclideanSplitEquiv hd).symm
        profile := fun y' ↦ φ p (w₀.snd + y') - w₀.fst }
    have he_from : ∀ y : EuclideanSpace ℝ (Fin d),
        e p (C.fromCoord y) = w₀ + euclideanSplitEquiv hd y := fun y ↦ by
      have hvsub : e p (C.fromCoord y) - e p z =
          (e p).linearIsometryEquiv (C.fromCoord y - z) :=
        ((e p).map_vsub (C.fromCoord y) z).symm
      have hdiff : C.fromCoord y - z =
          (e p).linearIsometryEquiv.symm (euclideanSplitEquiv hd y) := by
        rw [BoundaryGraphChart.fromCoord_apply, add_sub_cancel_left]
        rfl
      rw [hdiff, LinearIsometryEquiv.apply_symm_apply] at hvsub
      exact sub_eq_iff_eq_add'.mp hvsub
    have hcyl_in : ∀ y ∈ boundaryCylinder d r₀ M,
        e p (C.fromCoord y) ∈ TauCeti.normalCylinder (a p) (b p) := fun y hy ↦ by
      obtain ⟨hty, hvy⟩ := mem_boundaryCylinder.mp hy
      rw [abs_lt] at hvy
      rw [he_from y, TauCeti.mem_normalCylinder, WithLp.add_fst, WithLp.add_snd,
        fst_euclideanSplitEquiv, snd_euclideanSplitEquiv]
      refine ⟨by linarith [hw₀_half.1], by linarith [hw₀_half.2.1], ?_⟩
      calc ‖w₀.snd + tangentialCoord y‖
          ≤ ‖w₀.snd‖ + ‖tangentialCoord y‖ := norm_add_le _ _
        _ < b p / 2 + b p / 2 := add_lt_add_of_lt_of_le hw₀_half.2.2 (hty.le.trans hr₀_b)
        _ = b p := add_halves (b p)
    refine ⟨C, rfl, by simp [C, hw₀_eq], fun y₁' y₂' ↦ ?_, ?_⟩
    · have hlip := (hchart p).lipschitzWith.dist_le_mul (w₀.snd + y₁') (w₀.snd + y₂')
      rw [Real.dist_eq, dist_eq_norm, add_sub_add_left_eq_sub] at hlip
      have hsub : C.profile y₁' - C.profile y₂' = φ p (w₀.snd + y₁') - φ p (w₀.snd + y₂') := by
        dsimp only [C]; ring
      rw [hsub]
      exact hlip.trans (mul_le_mul_of_nonneg_right hLM (norm_nonneg _))
    · rw [BoundaryGraphChart.matchesCylinder_iff]
      refine ⟨Set.ext fun y ↦ ?_, Set.ext fun y ↦ ?_⟩
      · simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq]
        refine ⟨fun ⟨hyΩ, hyC⟩ ↦ ⟨hyC, ?_⟩, fun ⟨hyC, hlt⟩ ↦ ⟨?_, hyC⟩⟩
        · have hm := ((hchart p).mem_iff (hcyl_in y hyC)).mp hyΩ
          rw [he_from y, WithLp.add_fst, WithLp.add_snd, fst_euclideanSplitEquiv,
            snd_euclideanSplitEquiv] at hm
          dsimp only [C]; linarith
        · refine ((hchart p).mem_iff (hcyl_in y hyC)).mpr ?_
          rw [he_from y, WithLp.add_fst, WithLp.add_snd, fst_euclideanSplitEquiv,
            snd_euclideanSplitEquiv]
          dsimp only [C] at hlt; linarith
      · simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq]
        refine ⟨fun ⟨hyfr, hyC⟩ ↦ ⟨hyC, ?_⟩, fun ⟨hyC, heq⟩ ↦ ⟨?_, hyC⟩⟩
        · have hm :=
            (hchart p).toIsLipschitzChart.fst_apply_eq_of_mem_frontier hyfr (hcyl_in y hyC)
          rw [he_from y, WithLp.add_fst, WithLp.add_snd, fst_euclideanSplitEquiv,
            snd_euclideanSplitEquiv] at hm
          dsimp only [C]; linarith
        · have hmem : e p (C.fromCoord y) ∈
              {x | x.fst = φ p x.snd} ∩ TauCeti.normalCylinder (a p) (b p) := by
            refine ⟨?_, hcyl_in y hyC⟩
            rw [mem_ofPred_eq, he_from y, WithLp.add_fst, WithLp.add_snd, fst_euclideanSplitEquiv,
              snd_euclideanSplitEquiv]
            dsimp only [C] at heq; linarith
          rw [← (hchart p).toIsLipschitzChart.image_frontier_inter_normalCylinder] at hmem
          exact (e p).injective.mem_set_image.mp hmem.1
  · rw [Set.not_nonempty_iff_eq_empty] at hfr
    exact ⟨1, M, hasLipschitzBoundary_iff.mpr
      ⟨hd, zero_lt_one, hM_pos, hopen, fun z hz ↦ by simp [hfr] at hz⟩⟩

/-- Two-way characterization: `Ω ⊆ ℝ^d` (`0 < d`) satisfies `IsBoundedLipschitzDomain Ω` if and
only if `Ω` is bounded and `euclideanSplitEquiv hd '' Ω` satisfies `Set.IsLipschitzDomainWith L`
for some `L : ℝ≥0`. -/
theorem isBoundedLipschitzDomain_iff_exists_isLipschitzDomainWith_image (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    IsBoundedLipschitzDomain Ω ↔
      Bornology.IsBounded Ω ∧ ∃ L : ℝ≥0, (euclideanSplitEquiv hd '' Ω).IsLipschitzDomainWith L :=
  ⟨fun h ↦ ⟨(isBoundedLipschitzDomain_iff.mp h).1,
      let ⟨_, hLD, _⟩ := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image h hd
      ⟨_, hLD⟩⟩,
    fun ⟨hbdd, _, hLD⟩ ↦ isBoundedLipschitzDomain_of_isLipschitzDomainWith_image hd hbdd hLD⟩

end SplitEquivalence

/-! ### Section 2: Convex Domains, Orthogonal Open Boxes, and Unbounded Sharpness -/

section ConvexAndBoxes

variable {d : ℕ}

/-- Every bounded open convex subset `Ω ⊆ ℝ^d` (`0 < d`) is a bounded Lipschitz domain. -/
theorem isBoundedLipschitzDomain_of_convex (hd : 0 < d) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ Ω) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) :
    IsBoundedLipschitzDomain Ω := by
  obtain ⟨L, hLD⟩ := hconv.exists_isLipschitzDomainWith_image_of_isBounded hopen hbdd
    (euclideanSplitEquiv hd).toAffineIsometryEquiv
  exact isBoundedLipschitzDomain_of_isLipschitzDomainWith_image hd hbdd hLD

/-- The open orthogonal Cartesian box
`Q(lo, hi) = {x ∈ ℝ^d | ∀ i, lo i < x i ∧ x i < hi i}`. -/
def euclideanOpenBox (lo hi : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, lo i < x i ∧ x i < hi i}

/-- Definitional unfolding of `euclideanOpenBox`. -/
theorem euclideanOpenBox_def (lo hi : EuclideanSpace ℝ (Fin d)) :
    euclideanOpenBox lo hi = {x | ∀ i, lo i < x i ∧ x i < hi i} := by rfl

/-- Coordinatewise membership characterization for `euclideanOpenBox`. -/
@[simp, grind =]
theorem mem_euclideanOpenBox {lo hi x : EuclideanSpace ℝ (Fin d)} :
    x ∈ euclideanOpenBox lo hi ↔ ∀ i, lo i < x i ∧ x i < hi i := by rfl

/-- Every orthogonal box `euclideanOpenBox lo hi` is open in `ℝ^d`. -/
theorem isOpen_euclideanOpenBox (lo hi : EuclideanSpace ℝ (Fin d)) :
    IsOpen (euclideanOpenBox lo hi) := by
  have heq : euclideanOpenBox lo hi =
      ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | lo i < x i} ∩ {x | x i < hi i} := by
    ext x; simp [euclideanOpenBox_def]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)).inter
      (isOpen_lt (PiLp.continuous_apply 2 _ i) continuous_const)

/-- `euclideanOpenBox lo hi` bundled as an `Opens (EuclideanSpace ℝ (Fin d))`. -/
def euclideanOpenBoxOpens (lo hi : EuclideanSpace ℝ (Fin d)) : Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨euclideanOpenBox lo hi, isOpen_euclideanOpenBox lo hi⟩

/-- Definitional unfolding of `euclideanOpenBoxOpens`. -/
theorem euclideanOpenBoxOpens_def (lo hi : EuclideanSpace ℝ (Fin d)) :
    euclideanOpenBoxOpens lo hi = ⟨euclideanOpenBox lo hi, isOpen_euclideanOpenBox lo hi⟩ := by rfl

/-- Coercing `euclideanOpenBoxOpens lo hi` to `Set` recovers `euclideanOpenBox lo hi`. -/
@[simp, grind =]
theorem coe_euclideanOpenBoxOpens (lo hi : EuclideanSpace ℝ (Fin d)) :
    (euclideanOpenBoxOpens lo hi : Set (EuclideanSpace ℝ (Fin d))) =
      euclideanOpenBox lo hi := by rfl

/-- Every orthogonal box `euclideanOpenBox lo hi` is convex. -/
theorem convex_euclideanOpenBox (lo hi : EuclideanSpace ℝ (Fin d)) :
    Convex ℝ (euclideanOpenBox lo hi) := by
  intro x hx y hy a b ha hb hab
  rw [mem_euclideanOpenBox] at hx hy ⊢
  intro i
  exact convex_Ioo (lo i) (hi i) (hx i) (hy i) ha hb hab

/-- Every orthogonal box `euclideanOpenBox lo hi` is metrically bounded. -/
theorem isBounded_euclideanOpenBox (lo hi : EuclideanSpace ℝ (Fin d)) :
    Bornology.IsBounded (euclideanOpenBox lo hi) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt d * (‖lo‖ + ‖hi‖), fun x hx ↦ ?_⟩
  rw [mem_euclideanOpenBox] at hx
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  have hcoord : ∀ i : Fin d, ‖x i‖ ^ 2 ≤ (‖lo‖ + ‖hi‖) ^ 2 := fun i ↦ by
    have hlo : -‖lo‖ ≤ lo i :=
      (neg_le_neg (PiLp.norm_apply_le lo i)).trans (neg_abs_le (lo i))
    have hhi : hi i ≤ ‖hi‖ := (le_abs_self (hi i)).trans (PiLp.norm_apply_le hi i)
    have habs : ‖x i‖ ≤ ‖lo‖ + ‖hi‖ := by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hx i).1, norm_nonneg hi], by linarith [(hx i).2, norm_nonneg lo]⟩
    exact pow_le_pow_left₀ (norm_nonneg _) habs 2
  simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i

/-- Whenever `lo i < hi i` for all `i`, `euclideanOpenBox lo hi` is nonempty (witnessed by its
midpoint). -/
theorem nonempty_euclideanOpenBox {lo hi : EuclideanSpace ℝ (Fin d)} (h : ∀ i, lo i < hi i) :
    (euclideanOpenBox lo hi).Nonempty := by
  refine ⟨(1 / 2 : ℝ) • (lo + hi), mem_euclideanOpenBox.mpr fun i ↦ ?_⟩
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  exact ⟨by linarith [h i], by linarith [h i]⟩

/-- Whenever `lo i < hi i` for all `i`, `euclideanOpenBox lo hi` is connected. -/
theorem isConnected_euclideanOpenBox {lo hi : EuclideanSpace ℝ (Fin d)} (h : ∀ i, lo i < hi i) :
    IsConnected (euclideanOpenBox lo hi) :=
  (convex_euclideanOpenBox lo hi).isConnected (nonempty_euclideanOpenBox h)

/-- For `0 < d`, every orthogonal box `euclideanOpenBox lo hi` is a bounded Lipschitz domain. -/
theorem isBoundedLipschitzDomain_euclideanOpenBox (hd : 0 < d) (lo hi : EuclideanSpace ℝ (Fin d)) :
    IsBoundedLipschitzDomain (euclideanOpenBox lo hi) :=
  isBoundedLipschitzDomain_of_convex hd (convex_euclideanOpenBox lo hi)
    (isOpen_euclideanOpenBox lo hi) (isBounded_euclideanOpenBox lo hi)

/-- For `0 < d`, the carrier of `euclideanOpenBoxOpens lo hi` is a bounded Lipschitz domain. -/
theorem isBoundedLipschitzDomain_coe_euclideanOpenBoxOpens (hd : 0 < d)
    (lo hi : EuclideanSpace ℝ (Fin d)) :
    IsBoundedLipschitzDomain (euclideanOpenBoxOpens lo hi : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [coe_euclideanOpenBoxOpens]
  exact isBoundedLipschitzDomain_euclideanOpenBox hd lo hi

/-- Whenever `lo i < hi i` for all `i`, the closure of `euclideanOpenBox lo hi` is the closed box
`{x | ∀ i, lo i ≤ x i ∧ x i ≤ hi i}`. -/
theorem closure_euclideanOpenBox_eq {lo hi : EuclideanSpace ℝ (Fin d)} (h : ∀ i, lo i < hi i) :
    closure (euclideanOpenBox lo hi) = {x | ∀ i, lo i ≤ x i ∧ x i ≤ hi i} := by
  have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin d) | ∀ i, lo i ≤ x i ∧ x i ≤ hi i} := by
    have heq : {x : EuclideanSpace ℝ (Fin d) | ∀ i, lo i ≤ x i ∧ x i ≤ hi i} =
        ⋂ i : Fin d, {x | lo i ≤ x i} ∩ {x | x i ≤ hi i} := by ext x; simp
    rw [heq]
    exact isClosed_iInter fun i ↦
      (isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)).inter
        (isClosed_le (PiLp.continuous_apply 2 _ i) continuous_const)
  refine Subset.antisymm
    (closure_minimal (fun x hx i ↦ ⟨(hx i).1.le, (hx i).2.le⟩) hclosed) fun x hx ↦ ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  let m : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • (lo + hi)
  have hm : ∀ i, lo i < m i ∧ m i < hi i := fun i ↦ by
    simp only [m, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    exact ⟨by linarith [h i], by linarith [h i]⟩
  let t : ℝ := min (1 / 2) (ε / (2 * (‖x - m‖ + 1)))
  have ht_pos : 0 < t := lt_min (by positivity) (div_pos hε (by positivity))
  have ht_lt : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨(1 - t) • x + t • m, mem_euclideanOpenBox.mpr fun i ↦ ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [(hx i).1, (hm i).1], by nlinarith [(hx i).2, (hm i).2]⟩
  · have hdiff : x - ((1 - t) • x + t • m) = t • (x - m) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hle : t ≤ ε / (2 * (‖x - m‖ + 1)) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ ‖x - m‖ + 1)
    have hne : (‖x - m‖ + 1 : ℝ) ≠ 0 := by positivity
    have hsimp : ε / (2 * (‖x - m‖ + 1)) * (‖x - m‖ + 1) = ε / 2 := by field_simp
    nlinarith [norm_nonneg (x - m)]

/-- Real-valued Lebesgue volume of `euclideanOpenBox lo hi` when `lo i ≤ hi i` for all `i`. -/
theorem volume_real_euclideanOpenBox {lo hi : EuclideanSpace ℝ (Fin d)} (h : ∀ i, lo i ≤ hi i) :
    volume.real (euclideanOpenBox lo hi) = ∏ i : Fin d, (hi i - lo i) := by
  have hpre : euclideanOpenBox lo hi =
      (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' (univ.pi fun i : Fin d ↦ Ioo (lo i) (hi i)) := by
    ext x; simp [euclideanOpenBox_def]
  have hvol :
      volume (euclideanOpenBox lo hi) = volume (univ.pi fun i : Fin d ↦ Ioo (lo i) (hi i)) := by
    rw [hpre]
    exact (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet
  rw [Measure.real_def, hvol]
  exact Real.volume_pi_Ioo_toReal h

/-- `ℝ≥0∞`-valued Lebesgue volume of `euclideanOpenBox lo hi` when `lo i ≤ hi i` for all `i`. -/
theorem volume_euclideanOpenBox {lo hi : EuclideanSpace ℝ (Fin d)} (h : ∀ i, lo i ≤ hi i) :
    volume (euclideanOpenBox lo hi) = ∏ i : Fin d, ENNReal.ofReal (hi i - lo i) := by
  rw [← ENNReal.ofReal_toReal (isBounded_euclideanOpenBox lo hi).measure_lt_top.ne,
    ← Measure.real_def, volume_real_euclideanOpenBox h,
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ sub_nonneg.mpr (h i)]

/-- No unbounded subset of `ℝ^d` is a bounded Lipschitz domain. -/
theorem not_isBoundedLipschitzDomain_of_not_isBounded {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (h : ¬ Bornology.IsBounded Ω) : ¬ IsBoundedLipschitzDomain Ω :=
  fun hΩ ↦ h (isBoundedLipschitzDomain_iff.mp hΩ).1

/-- The open Euclidean upper half-space `ℝ^d_+` is convex for every `d : ℕ`. -/
theorem convex_euclideanUpperHalfSpace (d : ℕ) : Convex ℝ (euclideanUpperHalfSpace d) := by
  intro x hx y hy a b ha hb hab
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rwa [Subsingleton.elim (a • x + b • y) x]
  · rw [mem_euclideanUpperHalfSpace, verticalCoord_apply_of_pos hd] at hx hy ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_mul, zero_add, show b = 1 by linarith, one_mul]; exact hy
    · nlinarith

/-- **Unbounded convex sharpness witness**: for every `0 < d`, `ℝ^d_+` is open and convex, yet
fails `IsBoundedLipschitzDomain` because it is unbounded. -/
theorem convex_isOpen_not_isBoundedLipschitzDomain_euclideanUpperHalfSpace (hd : 0 < d) :
    IsOpen (euclideanUpperHalfSpace d) ∧ Convex ℝ (euclideanUpperHalfSpace d) ∧
      ¬ IsBoundedLipschitzDomain (euclideanUpperHalfSpace d) :=
  ⟨isOpen_euclideanUpperHalfSpace d, convex_euclideanUpperHalfSpace d,
    not_isBoundedLipschitzDomain_of_not_isBounded (not_isBounded_euclideanUpperHalfSpace hd)⟩

end ConvexAndBoxes

/-! ### Section 3: Mixed-Outflow Full-`L²` Divergence Inf--Sup Stability and Sharpness -/

section MixedOutflowHelpers

private lemma inner_lpConstOne_eq_integral {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {S : Set E} [IsFiniteMeasure (μ.restrict S)] (f : Lp ℝ 2 (μ.restrict S)) :
    ⟪Lp.const 2 (μ.restrict S) (1 : ℝ), f⟫_ℝ = ∫ x in S, (f : E → ℝ) x ∂μ := by
  rw [L2.inner_def]
  exact integral_congr_ae <| (Lp.coeFn_const 2 (μ.restrict S) (1 : ℝ)).mono fun _ hx ↦ by
    dsimp only; rw [hx]; simp [RCLike.inner_apply]

private lemma satisfiesInfSupWith_of_rightInverseL {V Q : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup Q] [NormedSpace ℝ Q] {b : V →L[ℝ] Q →L[ℝ] ℝ}
    (R : Q →L[ℝ] V) (hR : ∀ q : Q, b (R q) q = ‖q‖ ^ 2) :
    b.flip.SatisfiesInfSupWith (‖R‖ + 1)⁻¹ := by
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
  refine ⟨by positivity, fun q ↦ ?_⟩
  by_cases hq : q = 0
  · subst hq; simp
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have h1 : ‖q‖ ^ 2 ≤ ‖b.flip q‖ * ‖R q‖ := by
    rw [← hR q, ← b.flip_apply]
    exact (le_abs_self _).trans ((b.flip q).le_opNorm (R q))
  have h2 : ‖R q‖ ≤ (‖R‖ + 1) * ‖q‖ :=
    (R.le_opNorm q).trans (mul_le_mul_of_nonneg_right (by linarith) hq_pos.le)
  have h3 : ‖q‖ ^ 2 ≤ ‖b.flip q‖ * ((‖R‖ + 1) * ‖q‖) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
  have hcancel : ‖q‖ ≤ (‖R‖ + 1) * ‖b.flip q‖ :=
    le_of_mul_le_mul_right (by simpa [sq, mul_assoc, mul_comm] using h3) hq_pos
  rwa [inv_mul_le_iff₀ (by positivity)]

private lemma norm_sq_lpConstOne {E : Type*} [MeasurableSpace E] {μ : Measure E} {S : Set E}
    [IsFiniteMeasure (μ.restrict S)] :
    ‖Lp.const 2 (μ.restrict S) (1 : ℝ)‖ ^ 2 = (μ S).toReal := by
  rw [← real_inner_self_eq_norm_sq, inner_lpConstOne_eq_integral,
    integral_congr_ae (Lp.coeFn_const 2 (μ.restrict S) (1 : ℝ))]
  simp [Measure.real_def]

private lemma satisfiesInfSupWith_of_outflow_abstract {V₀ V Q : Type*}
    [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] {Q₀ : Submodule ℝ Q} {b : V →L[ℝ] Q →L[ℝ] ℝ}
    (divV : V →L[ℝ] Q) (hb : ∀ v q, b v q = -⟪divV v, q⟫_ℝ) (incl : V₀ →L[ℝ] V) (B : Q₀ →L[ℝ] V₀)
    (hB : ∀ g : Q₀, divV (incl (B g)) = (g : Q)) (intL : Q →L[ℝ] ℝ)
    (hq₀ : ∀ q : Q, intL q = 0 → q ∈ Q₀) (w_out : V) (hw_out : intL (divV w_out) ≠ 0) :
    ∃ β : ℝ, b.flip.SatisfiesInfSupWith β := by
  let d_out : Q := divV w_out
  let I_out : ℝ := intL d_out
  have hI_ne : I_out ≠ 0 := hw_out
  let coeffL : Q →L[ℝ] ℝ := I_out⁻¹ • intL
  let projRawL : Q →L[ℝ] Q := ContinuousLinearMap.id ℝ Q - coeffL.smulRight d_out
  have hproj_mem : ∀ q : Q, projRawL q ∈ Q₀ := fun q ↦ hq₀ _ <| by
    simp only [projRawL, coeffL, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, map_sub, map_smul]
    change intL q - I_out⁻¹ * intL q * I_out = 0
    rw [mul_right_comm, inv_mul_cancel₀ hI_ne, one_mul, sub_self]
  let P₀ : Q →L[ℝ] Q₀ := projRawL.codRestrict Q₀ hproj_mem
  let R : Q →L[ℝ] V := -(incl.comp (B.comp P₀) + coeffL.smulRight w_out)
  refine ⟨(‖R‖ + 1)⁻¹, satisfiesInfSupWith_of_rightInverseL R fun q ↦ ?_⟩
  have hdiv_Rq : divV (R q) = -q := by
    simp only [R, neg_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, map_neg, map_add, map_smul, hB (P₀ q)]
    change -(projRawL q + coeffL q • d_out) = -q
    simp only [projRawL, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, sub_add_cancel]
  rw [hb (R q) q, hdiv_Rq, inner_neg_left, neg_neg, real_inner_self_eq_norm_sq]

private lemma neg_inner_eq_zero_of_inner_right_eq_zero {Q : Type*}
    [SeminormedAddCommGroup Q] [InnerProductSpace ℝ Q] {x q : Q} (h : ⟪q, x⟫_ℝ = 0) :
    -⟪x, q⟫_ℝ = 0 := by
  rw [real_inner_comm, h, neg_zero]

private lemma not_satisfiesInfSupWith_flip_of_annihilated {V Q : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup Q] [NormedSpace ℝ Q] {b : V →L[ℝ] Q →L[ℝ] ℝ} {q : Q}
    (hq : q ≠ 0) (hb : ∀ v : V, b v q = 0) (β : ℝ) :
    ¬ b.flip.SatisfiesInfSupWith β := by
  intro hβ
  have hzero : b.flip q = 0 := ContinuousLinearMap.ext fun v ↦ by
    rw [b.flip_apply, zero_apply, hb v]
  have hle := hβ.mul_norm_le q
  rw [hzero, norm_zero] at hle
  linarith [mul_pos hβ.pos (norm_pos_iff.mpr hq)]

end MixedOutflowHelpers

section MixedOutflowInfSup

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- The mixed-boundary Stokes divergence--pressure bilinear form
`b_{Γ_D}(v, q) = -⟪div v, q⟫` on `H¹_{Γ_D}(Ω; ℝ^d) × L²(Ω)` without a zero-mean constraint on
`q ∈ L²(Ω)`. -/
def mixedStokesPressureBilin (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) :
    MixedDirichletH1Vec hd hΩ ΓD →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] ℝ :=
  -(innerSL ℝ).bilinearComp (sobolevDivL.comp (mixedDirichletSubmodule hd hΩ ΓD).subtypeL)
    (ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))

/-- Definitional unfolding of `mixedStokesPressureBilin`. -/
theorem mixedStokesPressureBilin_def (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) :
    mixedStokesPressureBilin hd hΩ ΓD =
      -(innerSL ℝ).bilinearComp (sobolevDivL.comp (mixedDirichletSubmodule hd hΩ ΓD).subtypeL)
        (ContinuousLinearMap.id ℝ
          (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) := by rfl

/-- Pointwise evaluation of `mixedStokesPressureBilin`. -/
@[simp, grind =]
theorem mixedStokesPressureBilin_apply (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (v : MixedDirichletH1Vec hd hΩ ΓD)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    mixedStokesPressureBilin hd hΩ ΓD v q = -⟪sobolevDivL (v : SobolevH1Vec Ω), q⟫_ℝ := by
  simp only [mixedStokesPressureBilin, neg_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply]

/-- **Mixed-outflow Babuška--Brezzi inf--sup stability on full `L²(Ω)`**: on any connected bounded
Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`), whenever `H¹_{Γ_D}(Ω; ℝ^d)` contains a field `w_out` with
nonzero net divergence flux `∫_Ω div w_out ≠ 0`, `(mixedStokesPressureBilin hd hΩ ΓD).flip`
satisfies `SatisfiesInfSupWith β` on the full pressure space `L²(Ω)`. -/
theorem satisfiesInfSupWith_mixedOutflow (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hout : ∃ w_out : MixedDirichletH1Vec hd hΩ ΓD,
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (sobolevDivL (w_out : SobolevH1Vec Ω) : EuclideanSpace ℝ (Fin d) → ℝ) x ≠ 0) :
    ∃ β : ℝ, (mixedStokesPressureBilin hd hΩ ΓD).flip.SatisfiesInfSupWith β := by
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa using hfin⟩
  obtain ⟨w_out, hw_out⟩ := hout
  obtain ⟨B, hB_div, _⟩ := bogovskii_divergence_right_inverse hd hΩ hconn
  let divMixedL : MixedDirichletH1Vec hd hΩ ΓD →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    sobolevDivL.comp (mixedDirichletSubmodule hd hΩ ΓD).subtypeL
  let inclMixedL : SobolevH10Vec Ω →L[ℝ] MixedDirichletH1Vec hd hΩ ΓD :=
    sobolevH10VecInclL.codRestrict (mixedDirichletSubmodule hd hΩ ΓD)
      (sobolevH10VecInclL_mem_mixedDirichletSubmodule hd hΩ ΓD)
  let intL : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] ℝ :=
    innerSL ℝ (Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) (1 : ℝ))
  have hint_apply : ∀ q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      intL q = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (q : EuclideanSpace ℝ (Fin d) → ℝ) x := fun q ↦
    (innerSL_apply_apply ℝ _ q).trans (inner_lpConstOne_eq_integral q)
  refine satisfiesInfSupWith_of_outflow_abstract divMixedL
    (mixedStokesPressureBilin_apply hd hΩ ΓD) inclMixedL B
    (fun g ↦ (sobolevDivH10L_apply (B g)).symm.trans <|
      (coe_sobolevDivH10ZeroMeanL_apply hfin (B g)).symm.trans (congrArg Subtype.val (hB_div g)))
    intL (fun q hq0 ↦ (mem_l2ZeroMeanSubmodule_iff_of_measure_lt_top hfin q).mpr
      ((hint_apply q).symm.trans hq0))
    w_out ((hint_apply _).trans_ne hw_out)

/-- **Concrete inflow-clamped box witness**: on any nonempty open box `Q(lo, hi) ⊆ ℝ^d` (`0 < d`,
`∀ i, lo i < hi i`) clamped on the inflow hyperplane `Γ_in = {x | x 0 = lo 0}`,
`mixedStokesPressureBilin` satisfies full-`L²` inf--sup stability. -/
theorem satisfiesInfSupWith_mixedOutflow_euclideanOpenBox (hd : 0 < d)
    {lo hi : EuclideanSpace ℝ (Fin d)} (h : ∀ i, lo i < hi i) :
    ∃ β : ℝ, (mixedStokesPressureBilin (Ω := euclideanOpenBoxOpens lo hi) hd
      (isBoundedLipschitzDomain_coe_euclideanOpenBoxOpens hd lo hi)
      {x | x ⟨0, hd⟩ = lo ⟨0, hd⟩}).flip.SatisfiesInfSupWith β := by
  let U : Opens (EuclideanSpace ℝ (Fin d)) := euclideanOpenBoxOpens lo hi
  let hLip : IsBoundedLipschitzDomain (U : Set (EuclideanSpace ℝ (Fin d))) :=
    isBoundedLipschitzDomain_coe_euclideanOpenBoxOpens hd lo hi
  let i₀ : Fin d := ⟨0, hd⟩
  let Γ_in : Set (EuclideanSpace ℝ (Fin d)) := {x | x i₀ = lo i₀}
  have : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by rw [Measure.restrict_apply_univ,
          show (U : Set _) = euclideanOpenBox lo hi from coe_euclideanOpenBoxOpens _ _]
        exact (isBounded_euclideanOpenBox lo hi).measure_lt_top⟩
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ x i₀ - lo i₀
  have hf_cont : Continuous f := (PiLp.continuous_apply 2 _ i₀).sub continuous_const
  have hf_mem : MemLp f 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) := by
    refine MemLp.mono' (memLp_const (hi i₀ - lo i₀)) hf_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
    have hx' : x ∈ euclideanOpenBox lo hi := (coe_euclideanOpenBoxOpens lo hi) ▸ hx
    rw [mem_euclideanOpenBox] at hx'
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr (hx' i₀).1)]
    exact sub_le_sub_right (hx' i₀).2.le (lo i₀)
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  let gLp : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) := Lp.const 2 _ e₀
  have hfderiv : ∀ x : EuclideanSpace ℝ (Fin d), fderiv ℝ f x = innerSL ℝ e₀ := fun x ↦ by
    have h1 : fderiv ℝ f x =
        (EuclideanSpace.proj (𝕜 := ℝ) i₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i₀ :
        EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt.sub_const (lo i₀)).fderiv
    rw [h1]; ext v; change v i₀ = ⟪e₀, v⟫_ℝ; simp [e₀, EuclideanSpace.inner_single_left]
  let u₀ : W1p volume U 2 := W1p.mk (hf_mem.toLp f) gLp <| by
    have hloc : LocallyIntegrableOn (fderiv ℝ f) (U : Set _) volume := by
      rw [show fderiv ℝ f = fun _ ↦ innerSL ℝ e₀ from funext hfderiv]
      exact locallyIntegrableOn_const _
    refine ((hasWeakFDerivOn_of_differentiableOn (μ := volume) (Ω := U) hloc
      fun x _ ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i₀ :
        EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).differentiableAt.sub_const (lo i₀))).congr_ae
      hf_mem.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [Lp.coeFn_const 2
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) e₀] with x hx
    rw [hfderiv x, hx, Function.const_apply]
  have hu₀_val : (W1p.value u₀ : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))] f := by
    rw [show W1p.value u₀ = hf_mem.toLp f from W1p.value_mk _ _ _]
    exact hf_mem.coeFn_toLp
  have hu₀_grad : W1p.gradient u₀ = gLp := W1p.gradient_mk _ _ _
  let w : SobolevH1Vec U := WithLp.toLp 2 fun i : Fin d ↦ if i = i₀ then u₀ else 0
  have hw_mem : w ∈ mixedDirichletSubmodule hd hLip Γ_in := by
    rw [mem_mixedDirichletSubmodule_iff]
    refine PiLp.ext fun i ↦ ?_
    rw [vecPartialBoundaryTraceL_apply, PiLp.zero_apply]
    by_cases hi : i = i₀
    · subst hi
      have hwi : w i₀ = u₀ := by simp [w]
      rw [hwi]
      refine Lp.eq_zero_iff_ae_eq_zero.mpr ?_
      have htr := frontierTraceEuclidL_ae_eq_of_continuousOn hd hLip hf_cont.continuousOn hu₀_val
      have hmeas_Γ : MeasurableSet Γ_in :=
        (isClosed_eq (PiLp.continuous_apply 2 _ i₀) continuous_const).measurableSet
      filter_upwards [partialBoundaryTraceL_ae_eq hd hLip Γ_in u₀,
        ae_mono Measure.restrict_le_self htr, ae_restrict_mem hmeas_Γ] with x hx1 hx2 hxΓ
      rw [hx1, hx2, Pi.zero_apply]
      exact sub_eq_zero.mpr hxΓ
    · have hwi : w i = 0 := by simp [w, hi]
      rw [hwi, map_zero]
  have hU_conn : IsConnected (U : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [show (U : Set _) = euclideanOpenBox lo hi from coe_euclideanOpenBoxOpens lo hi]
    exact isConnected_euclideanOpenBox h
  refine satisfiesInfSupWith_mixedOutflow hd hLip hU_conn ⟨⟨w, hw_mem⟩, ?_⟩
  have hdiv_eq :
      sobolevDivL ((⟨w, hw_mem⟩ : MixedDirichletH1Vec hd hLip Γ_in) : SobolevH1Vec U) =
        w1pPartialDerivL i₀ u₀ := by
    change sobolevDivL w = w1pPartialDerivL i₀ u₀
    rw [sobolevDivL_apply]
    have hterm : ∀ i : Fin d, w1pPartialDerivL i (w i) =
        if i = i₀ then w1pPartialDerivL i₀ u₀ else 0 := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi; simp [w]
      · simp [w, hi]
    simp_rw [hterm]
    simp [Finset.mem_univ]
  have hae_one : (sobolevDivL ((⟨w, hw_mem⟩ : MixedDirichletH1Vec hd hLip Γ_in) :
      SobolevH1Vec U) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ (1 : ℝ) := by
    rw [hdiv_eq]
    filter_upwards [w1pPartialDerivL_apply_ae i₀ u₀,
      Lp.coeFn_const 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) e₀] with x hx1 hx2
    rw [hx1, hu₀_grad, hx2, Function.const_apply]
    simp [e₀]
  rw [integral_congr_ae hae_one, setIntegral_const, smul_eq_mul, mul_one,
    show (U : Set _) = euclideanOpenBox lo hi from coe_euclideanOpenBoxOpens lo hi,
    volume_real_euclideanOpenBox fun i ↦ (h i).le]
  exact (Finset.prod_pos fun i _ ↦ sub_pos.mpr (h i)).ne'

/-- **Sharpness under pure-Dirichlet clamping (`Γ_D = ∂Ω`)**: on any nonempty bounded Lipschitz
domain `Ω ⊆ ℝ^d` (`0 < d`), `(mixedStokesPressureBilin hd hΩ (frontier Ω)).flip` fails
`SatisfiesInfSupWith β` on `L²(Ω)` for every `β : ℝ`. -/
theorem not_satisfiesInfSupWith_mixedStokesPressureBilin_pureDirichlet (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (β : ℝ) :
    ¬ (mixedStokesPressureBilin hd hΩ
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))).flip.SatisfiesInfSupWith β := by
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
  have hvol_pos : 0 < volume (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    Ω.isOpen.measure_pos volume hne
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa using hfin⟩
  let q₁ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := Lp.const 2 _ (1 : ℝ)
  have hq₁_ne : q₁ ≠ 0 := fun h0 ↦ by
    have hsq := norm_sq_lpConstOne (μ := volume) (S := (Ω : Set (EuclideanSpace ℝ (Fin d))))
    rw [show Lp.const 2 _ (1 : ℝ) = q₁ from rfl, h0, norm_zero, zero_pow two_ne_zero] at hsq
    exact (ENNReal.toReal_pos hvol_pos.ne' hfin.ne).ne' hsq.symm
  refine not_satisfiesInfSupWith_flip_of_annihilated hq₁_ne (fun v ↦ ?_) β
  have hv_mem : (v : SobolevH1Vec Ω) ∈
      LinearMap.range (sobolevH10VecInclL (Ω := Ω)).toLinearMap := by
    rw [← mixedDirichletSubmodule_pureDirichlet_eq hd hΩ]; exact v.property
  obtain ⟨w, hw⟩ := LinearMap.mem_range.mp hv_mem
  have hw' : sobolevDivL (v : SobolevH1Vec Ω) = sobolevDivH10L w :=
    (congrArg sobolevDivL hw.symm).trans (sobolevDivH10L_apply w).symm
  exact (mixedStokesPressureBilin_apply hd hΩ _ v q₁).trans <|
    (congrArg (fun x ↦ -⟪x, q₁⟫_ℝ) hw').trans <|
      neg_inner_eq_zero_of_inner_right_eq_zero
        ((inner_lpConstOne_eq_integral _).trans (integral_sobolevDivH10L_eq_zero hfin w))

end MixedOutflowInfSup

end TauCeti.PDE
end
